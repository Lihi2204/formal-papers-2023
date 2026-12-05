module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, Péter Koltai,
"Coherent set identification via direct low rank maximum likelihood estimation",
arXiv:2308.07663 (v1), https://arxiv.org/abs/2308.07663.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2308_07663.ClassicalReduction
public import Papers.arxiv_2308_07663.FrobeniusKL

/-!
# Section 7 Periodic Perturbations and Example 20 (Three Coherent Sets)

This module formalizes Equation (35) and Example 20 (with Table 1 unperturbed values) from
Section 7 of `arXiv:2308.07663v1` (*Coherent set identification via direct low rank maximum
likelihood estimation* by Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, and Péter Koltai) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Periodic perturbation operator (Eq. (35))**: the cyclic integer window multiset
   `periodicShiftMultiset N ε x` and uniform pair-replacement count operator
   `periodicPerturbedCountMatrix N ε`, with total sample-size conservation
   `sampleSize (periodicPerturbedCountMatrix N ε) = (2 * ε + 1) ^ 2 * sampleSize N` and exact
   identity at `ε = 0`.
2. **Example 20 (three coherent sets, $100 \times 100$ model case & Table 1 unperturbed values)**:
   explicit $100 \times 100$ count matrix `modelCaseCountMatrix` with block weights $(8, 2, 5)$ on
   $E_1 = \{0, \dots, 24\}$, $E_2 = \{25, \dots, 49\}$, and $E_3 = \{50, \dots, 99\}$, total
   sample size $S = 25\,000$, uniform column sums $250$, uniform marginals $\hat{p}_j = \hat{q}_i =
   1/100$, exact recovery by both rank-$3$ SVD (`classicalReducedMatrix 3`) and default DBMR
   (`dbmrLambda N Γ₀ * Γ₀`), leading singular values $(1, 1, 3/5)$ and degree of coherence
   $\mathcal{C}_3 = 13/5$, and exact Table 1 ($\varepsilon = 0$) quantities
   $\|\widetilde{P} - \widetilde{\Lambda}\|_F^2 = 0$, $\kappa_q^{(2)} = 5/32$,
   $\kappa^{\mathrm{post}} = 1/2$, and $\hat{\ell}$.

## Source correspondence

- Equation (35) `\label{equ:perturbation_of_data}` (`bibliography.tex`, lines 1270–1276).
- Example 20 `\label{example:1_three_coherent_sets}` & Table 1 `\label{Tab:sv_model_case}`
  (`bibliography.tex`, lines 1390–1456).
-/

public section

namespace Papers.arxiv_2308_07663

open Function Matrix ProbabilityTheory Real BigOperators
open scoped Matrix.Norms.Frobenius

/-! ### 1. Equation (35): Periodic data perturbation operator -/

section PeriodicPerturbation

/-- Cyclic window `{ (x + d) mod N | d ∈ Icc (-ε) ε }` represented as a multiset of `Fin N`
elements of cardinality `2 * ε + 1`. -/
def periodicShiftMultiset (N : ℕ) [NeZero N] (ε : ℕ) (x : Fin N) : Multiset (Fin N) :=
  (Finset.Icc (-(ε : ℤ)) (ε : ℤ)).val.map fun d ↦
    ⟨Int.natMod ((x : ℤ) + d) N, Int.natMod_lt (NeZero.ne N)⟩

theorem periodicShiftMultiset_def (N : ℕ) [NeZero N] (ε : ℕ) (x : Fin N) :
    periodicShiftMultiset N ε x = (Finset.Icc (-(ε : ℤ)) (ε : ℤ)).val.map fun d ↦
      ⟨Int.natMod ((x : ℤ) + d) N, Int.natMod_lt (NeZero.ne N)⟩ := by
  unfold periodicShiftMultiset; rfl

/-- Cardinality of the symmetric cyclic window `{x - ε, ..., x + ε} mod N` is `2 * ε + 1`. -/
theorem card_periodicShiftMultiset (N : ℕ) [NeZero N] (ε : ℕ) (x : Fin N) :
    (periodicShiftMultiset N ε x).card = 2 * ε + 1 := by
  rw [periodicShiftMultiset_def, Multiset.card_map, Finset.card_val, Int.card_Icc]
  omega

/-- Periodically perturbed count matrix `(N^{(ε)})_{ij}` obtained by replacing every sample pair
`(x, y)` with all `(2ε + 1)^2` cyclic shifts `(x + δ_x mod n, y + δ_y mod m)` from Eq. (35). -/
noncomputable def periodicPerturbedCountMatrix {m n : ℕ} [NeZero m] [NeZero n]
    (N : Matrix (Fin m) (Fin n) ℝ) (ε : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∑ x : Fin n, ∑ y : Fin m,
      N y x * (((periodicShiftMultiset n ε x).count j : ℝ) *
        ((periodicShiftMultiset m ε y).count i : ℝ))

theorem periodicPerturbedCountMatrix_def {m n : ℕ} [NeZero m] [NeZero n]
    (N : Matrix (Fin m) (Fin n) ℝ) (ε : ℕ) :
    periodicPerturbedCountMatrix N ε = Matrix.of fun i j ↦
      ∑ x : Fin n, ∑ y : Fin m,
        N y x * (((periodicShiftMultiset n ε x).count j : ℝ) *
          ((periodicShiftMultiset m ε y).count i : ℝ)) := by
  unfold periodicPerturbedCountMatrix; rfl

theorem periodicPerturbedCountMatrix_apply {m n : ℕ} [NeZero m] [NeZero n]
    (N : Matrix (Fin m) (Fin n) ℝ) (ε : ℕ) (i : Fin m) (j : Fin n) :
    periodicPerturbedCountMatrix N ε i j =
      ∑ x : Fin n, ∑ y : Fin m,
        N y x * (((periodicShiftMultiset n ε x).count j : ℝ) *
          ((periodicShiftMultiset m ε y).count i : ℝ)) := by
  rw [periodicPerturbedCountMatrix_def, Matrix.of_apply]

private theorem sum_periodicShiftMultiset_count {K : ℕ} [NeZero K] (ε : ℕ) (x : Fin K) :
    ∑ u : Fin K, ((periodicShiftMultiset K ε x).count u : ℝ) = ((2 * ε + 1 : ℕ) : ℝ) := by
  have hsum : ∑ u : Fin K, (periodicShiftMultiset K ε x).count u =
      (periodicShiftMultiset K ε x).card := by
    rw [← Multiset.toFinset_sum_count_eq]
    exact (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦
      Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hu)).symm
  rw [← Nat.cast_sum, hsum, card_periodicShiftMultiset]

private theorem sum_four_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d
      = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Total sample count under the Eq. (35) periodic perturbation scales by `(2ε + 1)^2`. -/
theorem sampleSize_periodicPerturbedCountMatrix {m n : ℕ} [NeZero m] [NeZero n]
    (N : Matrix (Fin m) (Fin n) ℝ) (ε : ℕ) :
    sampleSize (periodicPerturbedCountMatrix N ε) = ((2 * ε + 1 : ℕ) : ℝ) ^ 2 * sampleSize N := by
  simp only [sampleSize_def, periodicPerturbedCountMatrix_apply]
  trans ∑ x : Fin n, ∑ y : Fin m, N y x *
      ((∑ j : Fin n, ((periodicShiftMultiset n ε x).count j : ℝ)) *
        (∑ i : Fin m, ((periodicShiftMultiset m ε y).count i : ℝ)))
  · rw [sum_four_swap]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
  · simp_rw [sum_periodicShiftMultiset_count]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    ring

/-- At perturbation radius `ε = 0`, `periodicPerturbedCountMatrix N 0 = N`. -/
theorem periodicPerturbedCountMatrix_zero {m n : ℕ} [NeZero m] [NeZero n]
    (N : Matrix (Fin m) (Fin n) ℝ) :
    periodicPerturbedCountMatrix N 0 = N := by
  have h0 : ∀ (K : ℕ) [NeZero K] (x u : Fin K),
      (periodicShiftMultiset K 0 x).count u = if x = u then 1 else 0 := by
    intro K _ x u
    have hset : Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = {0} := by decide
    rw [periodicShiftMultiset_def, hset, Finset.singleton_val, Multiset.map_singleton, add_zero]
    have hmod : (⟨Int.natMod (x : ℤ) K, Int.natMod_lt (NeZero.ne K)⟩ : Fin K) = x := by
      ext
      dsimp only
      rw [Int.natMod, Int.ofNat_mod_ofNat, Int.toNat_natCast, Nat.mod_eq_of_lt x.isLt]
    rw [hmod, Multiset.count_singleton]
    by_cases h : x = u
    · subst h; simp
    · simp [h, Ne.symm h]
  ext i j
  rw [periodicPerturbedCountMatrix_apply]
  simp only [h0, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end PeriodicPerturbation

/-! ### 2. Example 20: Three coherent sets (100 × 100 model case & Table 1 unperturbed values) -/

section Example20ModelCase

/-- Three-block cluster assignment `γ₀ : Fin 100 → Fin 3` for Example 20:
`E₁ = {0, ..., 24}`, `E₂ = {25, ..., 49}`, `E₃ = {50, ..., 99}`. -/
def modelCaseAssignment (j : Fin 100) : Fin 3 :=
  if j.val < 25 then 0 else if j.val < 50 then 1 else 2

theorem modelCaseAssignment_def :
    modelCaseAssignment =
      fun j : Fin 100 ↦ if j.val < 25 then 0 else if j.val < 50 then 1 else 2 := by
  unfold modelCaseAssignment; rfl

theorem modelCaseAssignment_apply (j : Fin 100) :
    modelCaseAssignment j = if j.val < 25 then 0 else if j.val < 50 then 1 else 2 := by
  rw [modelCaseAssignment_def]

/-- Default hard affiliation matrix `default-Γ ∈ {0, 1}^{3 × 100}` for Example 20. -/
def modelCaseDefaultGamma : Matrix (Fin 3) (Fin 100) ℝ :=
  affiliationOfAssignment modelCaseAssignment

theorem modelCaseDefaultGamma_def :
    modelCaseDefaultGamma = affiliationOfAssignment modelCaseAssignment := by
  unfold modelCaseDefaultGamma; rfl

theorem isHardAffiliation_modelCaseDefaultGamma :
    IsHardAffiliation modelCaseDefaultGamma := by
  rw [modelCaseDefaultGamma_def]
  exact isHardAffiliation_affiliationOfAssignment modelCaseAssignment

/-- Block-weight $3 \times 3$ matrix `[[8, 2, 0], [2, 8, 0], [0, 0, 5]]` for Example 20. -/
def modelCaseBlockWeight (a b : Fin 3) : ℝ :=
  if a = 2 ∨ b = 2 then (if a = 2 ∧ b = 2 then 5 else 0)
  else if a = b then 8 else 2

theorem modelCaseBlockWeight_def (a b : Fin 3) :
    modelCaseBlockWeight a b =
      if a = 2 ∨ b = 2 then (if a = 2 ∧ b = 2 then 5 else 0)
      else if a = b then 8 else 2 := by
  unfold modelCaseBlockWeight; rfl

/-- Unperturbed $100 \times 100$ count matrix `N` from Example 20 (`S = 25000`, uniform column
sums `250` and row sums `250`). -/
def modelCaseCountMatrix : Matrix (Fin 100) (Fin 100) ℝ :=
  Matrix.of fun i j ↦ modelCaseBlockWeight (modelCaseAssignment i) (modelCaseAssignment j)

theorem modelCaseCountMatrix_def :
    modelCaseCountMatrix = Matrix.of fun i j ↦
      modelCaseBlockWeight (modelCaseAssignment i) (modelCaseAssignment j) := by
  unfold modelCaseCountMatrix; rfl

theorem modelCaseCountMatrix_apply (i j : Fin 100) :
    modelCaseCountMatrix i j =
      modelCaseBlockWeight (modelCaseAssignment i) (modelCaseAssignment j) := by
  rw [modelCaseCountMatrix_def, Matrix.of_apply]

private theorem card_fiber_modelCase (a : Fin 3) :
    (Finset.univ.filter fun i : Fin 100 ↦ modelCaseAssignment i = a).card =
      if a = 2 then 50 else 25 := by
  fin_cases a <;> decide

private theorem modelCase_sum_weight_mul_card (b : Fin 3) :
    ∑ a : Fin 3, modelCaseBlockWeight a b *
      (if a = 2 then (50 : ℝ) else 25) = 250 := by
  fin_cases b <;> simp [Fin.sum_univ_three, modelCaseBlockWeight_def] <;> norm_num

/-- Every column sum of `modelCaseCountMatrix` equals `250`. -/
theorem colCount_modelCaseCountMatrix (j : Fin 100) :
    colCount modelCaseCountMatrix j = 250 := by
  rw [colCount_def]
  simp only [modelCaseCountMatrix_apply]
  have hpart : ∑ i : Fin 100, modelCaseBlockWeight (modelCaseAssignment i) (modelCaseAssignment j) =
      ∑ a : Fin 3, ∑ _i ∈ Finset.univ.filter (fun i : Fin 100 ↦ modelCaseAssignment i = a),
        modelCaseBlockWeight a (modelCaseAssignment j) := by
    rw [← Finset.sum_fiberwise Finset.univ modelCaseAssignment
      (fun i ↦ modelCaseBlockWeight (modelCaseAssignment i) (modelCaseAssignment j))]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hpart]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_comm _ (modelCaseBlockWeight _ _),
    card_fiber_modelCase]
  simpa only [apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_ofNat] using
    modelCase_sum_weight_mul_card (modelCaseAssignment j)

/-- Every row sum of `modelCaseCountMatrix` equals `250`. -/
theorem rowCount_modelCaseCountMatrix (i : Fin 100) :
    rowCount modelCaseCountMatrix i = 250 := by
  have hsym : ∀ u v : Fin 100, modelCaseCountMatrix u v = modelCaseCountMatrix v u := by
    intro u v
    simp only [modelCaseCountMatrix_apply, modelCaseBlockWeight_def]
    rcases eq_or_ne (modelCaseAssignment u) 2 with hu2 | hu2 <;>
      rcases eq_or_ne (modelCaseAssignment v) 2 with hv2 | hv2 <;>
      simp [hu2, hv2, eq_comm]
  rw [rowCount_def]
  simp_rw [hsym i]
  rw [← colCount_def]
  exact colCount_modelCaseCountMatrix i

/-- Total sample size of `modelCaseCountMatrix` is `S = 25000`. -/
theorem sampleSize_modelCaseCountMatrix : sampleSize modelCaseCountMatrix = 25000 := by
  rw [sampleSize_def, Finset.sum_comm (f := fun i j ↦ modelCaseCountMatrix i j)]
  simp only [← colCount_def, colCount_modelCaseCountMatrix, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  norm_num

/-- `modelCaseCountMatrix` is a strictly positive-marginal count matrix (`IsPosCountMatrix`). -/
theorem isPosCountMatrix_modelCaseCountMatrix : IsPosCountMatrix modelCaseCountMatrix := by
  rw [isPosCountMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [modelCaseCountMatrix_apply, modelCaseBlockWeight_def]
    split_ifs <;> norm_num
  · rw [rowCount_modelCaseCountMatrix]; norm_num
  · rw [colCount_modelCaseCountMatrix]; norm_num

/-- Uniform empirical input distribution `p̂_j = 1 / 100` for Example 20. -/
theorem empInputDist_modelCaseCountMatrix (j : Fin 100) :
    empInputDist modelCaseCountMatrix j = 1 / 100 := by
  rw [empInputDist_apply, colCount_modelCaseCountMatrix, sampleSize_modelCaseCountMatrix]
  norm_num

/-- Uniform empirical output distribution `q̂_i = 1 / 100` for Example 20. -/
theorem empOutputDist_modelCaseCountMatrix (i : Fin 100) :
    empOutputDist modelCaseCountMatrix i = 1 / 100 := by
  rw [empOutputDist_apply, rowCount_modelCaseCountMatrix, sampleSize_modelCaseCountMatrix]
  norm_num

/-- Entrywise formula for the unperturbed empirical transition matrix `P̂` of Example 20. -/
theorem empTransitionMatrix_modelCaseCountMatrix_apply (i j : Fin 100) :
    empTransitionMatrix modelCaseCountMatrix i j =
      modelCaseBlockWeight (modelCaseAssignment i) (modelCaseAssignment j) / 250 := by
  rw [empTransitionMatrix_apply, modelCaseCountMatrix_apply, colCount_modelCaseCountMatrix]

/-- Rescaled transition matrix `P̃` coincides with `P` for Example 20 since `p̂ = q̂ = 1/100`. -/
theorem rescaledTransitionMatrix_modelCaseCountMatrix (M : Matrix (Fin 100) (Fin 100) ℝ) :
    rescaledTransitionMatrix (empInputDist modelCaseCountMatrix)
      (empOutputDist modelCaseCountMatrix) M = M := by
  have hsqrt : √(1 / 100 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j
  rw [rescaledTransitionMatrix_apply, empInputDist_modelCaseCountMatrix j,
    empOutputDist_modelCaseCountMatrix i, mul_right_comm ((√(1 / 100 : ℝ))⁻¹),
    mul_comm (√(1 / 100 : ℝ))⁻¹, mul_inv_cancel₀ hsqrt, one_mul]

/-- Exact DBMR factor `λ = dbmrLambda N default-Γ` for Example 20:
`λ_{ik} = modelCaseBlockWeight (modelCaseAssignment i) k / 250`. -/
theorem dbmrLambda_modelCaseDefaultGamma_apply (i : Fin 100) (k : Fin 3) :
    dbmrLambda modelCaseCountMatrix modelCaseDefaultGamma i k =
      modelCaseBlockWeight (modelCaseAssignment i) k / 250 := by
  rw [dbmrLambda_apply]
  have hnum : ∑ j' : Fin 100, modelCaseDefaultGamma k j' * modelCaseCountMatrix i j' =
      modelCaseBlockWeight (modelCaseAssignment i) k *
        ((if k = 2 then 50 else 25 : ℕ) : ℝ) := by
    simp only [modelCaseDefaultGamma_def, affiliationOfAssignment_apply, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hcongr : ∑ j' ∈ Finset.univ.filter (fun j' : Fin 100 ↦ k = modelCaseAssignment j'),
        modelCaseCountMatrix i j' =
        ∑ _j' ∈ Finset.univ.filter (fun j' : Fin 100 ↦ k = modelCaseAssignment j'),
          modelCaseBlockWeight (modelCaseAssignment i) k := by
      refine Finset.sum_congr rfl fun j' hj' ↦ ?_
      rw [modelCaseCountMatrix_apply, ← (Finset.mem_filter.mp hj').2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    have hfilt_eq : (Finset.univ.filter fun j' : Fin 100 ↦ k = modelCaseAssignment j') =
        Finset.univ.filter fun j' : Fin 100 ↦ modelCaseAssignment j' = k :=
      Finset.filter_congr fun _ _ ↦ eq_comm
    rw [hfilt_eq, card_fiber_modelCase]
  have hden : ∑ i' : Fin 100, ∑ j' : Fin 100,
      modelCaseDefaultGamma k j' * modelCaseCountMatrix i' j' =
      250 * ((if k = 2 then 50 else 25 : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp only [modelCaseDefaultGamma_def, affiliationOfAssignment_apply, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter]
    have hcongr : ∑ x ∈ Finset.univ.filter (fun j' : Fin 100 ↦ k = modelCaseAssignment j'),
        ∑ i' : Fin 100, modelCaseCountMatrix i' x =
        ∑ _x ∈ Finset.univ.filter (fun j' : Fin 100 ↦ k = modelCaseAssignment j'),
          (250 : ℝ) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simpa only [← colCount_def] using colCount_modelCaseCountMatrix x
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    have hfilt_eq : (Finset.univ.filter fun j' : Fin 100 ↦ k = modelCaseAssignment j') =
        Finset.univ.filter fun j' : Fin 100 ↦ modelCaseAssignment j' = k :=
      Finset.filter_congr fun _ _ ↦ eq_comm
    rw [hfilt_eq, card_fiber_modelCase]
  have hcard_pos : ((if k = 2 then 50 else 25 : ℕ) : ℝ) ≠ 0 := by
    fin_cases k <;> norm_num
  rw [hnum, hden, mul_div_mul_right _ _ hcard_pos]

/-- Exact DBMR recovery for Example 20: `dbmrLambda N default-Γ * default-Γ = P̂`, so
`‖P̃ - Λ̃‖_F^2 = 0` and `κ^post = 1 / 2` (Table 1 unperturbed entry). -/
theorem dbmrLambda_mul_modelCaseDefaultGamma :
    dbmrLambda modelCaseCountMatrix modelCaseDefaultGamma * modelCaseDefaultGamma =
      empTransitionMatrix modelCaseCountMatrix := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (modelCaseAssignment j)]
  · rw [dbmrLambda_modelCaseDefaultGamma_apply, modelCaseDefaultGamma_def,
      affiliationOfAssignment_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one,
      empTransitionMatrix_modelCaseCountMatrix_apply]
  · intro k _ hkj
    rw [modelCaseDefaultGamma_def, affiliationOfAssignment_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hkj, mul_zero]
  · simp

/-- Exact rank of `rescaledTransitionMatrix` for Example 20 is `3`, and `classicalReducedMatrix 3`
recovers `P̂` identically. -/
theorem rank_and_classicalReducedMatrix_modelCaseCountMatrix :
    let N := modelCaseCountMatrix
    let p := empInputDist N
    let q := empOutputDist N
    let P := empTransitionMatrix N
    (rescaledTransitionMatrix p q P).rank = 3 ∧
      classicalReducedMatrix 3 p q P = P := by
  dsimp only
  set N := modelCaseCountMatrix
  set p := empInputDist N
  set q := empOutputDist N
  set P := empTransitionMatrix N
  have hN : IsPosCountMatrix N := isPosCountMatrix_modelCaseCountMatrix
  have hP_eq : P = (Matrix.of fun (i : Fin 100) (k : Fin 3) ↦
        modelCaseBlockWeight (modelCaseAssignment i) k / 250) * modelCaseDefaultGamma := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (modelCaseAssignment j)]
    · dsimp only [P, N]
      rw [Matrix.of_apply, modelCaseDefaultGamma_def, affiliationOfAssignment_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one,
        empTransitionMatrix_modelCaseCountMatrix_apply]
    · intro k _ hkj
      rw [modelCaseDefaultGamma_def, affiliationOfAssignment_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hkj, mul_zero]
    · simp
  have hrank_le : (rescaledTransitionMatrix p q P).rank ≤ 3 := by
    rw [rescaledTransitionMatrix_modelCaseCountMatrix, hP_eq]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  have hsub : 3 ≤ (P.submatrix ![⟨0, by decide⟩, ⟨25, by decide⟩, ⟨50, by decide⟩]
      ![⟨0, by decide⟩, ⟨25, by decide⟩, ⟨50, by decide⟩]).rank := by
    set S := P.submatrix ![⟨0, by decide⟩, ⟨25, by decide⟩, ⟨50, by decide⟩]
      ![⟨0, by decide⟩, ⟨25, by decide⟩, ⟨50, by decide⟩]
    have hdet_ne : S.det ≠ 0 := by
      have hmat : S = !![8 / 250, 2 / 250, 0; 2 / 250, 8 / 250, 0; 0, 0, 5 / 250] := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp only [S, Matrix.submatrix_apply, P, N,
            empTransitionMatrix_modelCaseCountMatrix_apply,
            modelCaseAssignment_apply, modelCaseBlockWeight_def, Matrix.of_apply] <;>
          norm_num
      rw [hmat, Matrix.det_fin_three]
      norm_num
    have hunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hdet_ne
    have hmul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hunit
    calc 3 = (1 : Matrix (Fin 3) (Fin 3) ℝ).rank := by simp [Matrix.rank_one]
      _ = (S⁻¹ * S).rank := by rw [hmul]
      _ ≤ S.rank := Matrix.rank_mul_le_right _ _
  have hrank_ge : 3 ≤ (rescaledTransitionMatrix p q P).rank := by
    rw [rescaledTransitionMatrix_modelCaseCountMatrix]
    exact hsub.trans (Matrix.rank_submatrix_le _ _ _)
  have hrank : (rescaledTransitionMatrix p q P).rank = 3 := le_antisymm hrank_le hrank_ge
  refine ⟨hrank, classicalReducedMatrix_eq_self_of_rank_le hN.isPosProbDist_empInputDist.pos
    hN.isPosProbDist_empOutputDist.pos hrank_le⟩

/-- Explicit singular values `(1, 1, 3/5)` and degree of coherence `C₃(p̂, P̂) = 13/5` for
Example 20 (Table 1 unperturbed row). -/
theorem singularValues_and_degreeOfCoherence_modelCaseCountMatrix :
    let N := modelCaseCountMatrix
    let p := empInputDist N
    let q := empOutputDist N
    let P := empTransitionMatrix N
    matrixSingularValues (rescaledTransitionMatrix p q P) 0 = 1 ∧
      matrixSingularValues (rescaledTransitionMatrix p q P) 1 = 1 ∧
      matrixSingularValues (rescaledTransitionMatrix p q P) 2 = 3 / 5 ∧
      degreeOfCoherence 3 p P = 13 / 5 := by
  dsimp only
  set N := modelCaseCountMatrix
  set p := empInputDist N
  set q := empOutputDist N
  set P := empTransitionMatrix N
  set M := rescaledTransitionMatrix p q P
  have hN : IsPosCountMatrix N := isPosCountMatrix_modelCaseCountMatrix
  have hM_eq : M = P := rescaledTransitionMatrix_modelCaseCountMatrix P
  have hσ0 : matrixSingularValues M 0 = 1 :=
    matrixSingularValues_rescaledTransitionMatrix_zero hN.isLeftStochastic_empTransitionMatrix
      hN.isPosProbDist_empInputDist.isProbDist hN.empTransitionMatrix_mulVec_empInputDist
      hN.isPosProbDist_empOutputDist.pos
  have hM_sq : ‖M‖ ^ 2 = 59 / 25 := by
    rw [frobenius_norm_sq_eq_sum, hM_eq]
    have hrow : ∀ i : Fin 100, ∑ j : Fin 100, P i j ^ 2 =
        if modelCaseAssignment i = 2 then 1 / 50 else 17 / 625 := by
      intro i
      simp only [P, N, empTransitionMatrix_modelCaseCountMatrix_apply]
      have hpart : ∑ j : Fin 100,
          (modelCaseBlockWeight (modelCaseAssignment i) (modelCaseAssignment j) / 250) ^ 2 =
          ∑ b : Fin 3, ((if b = 2 then 50 else 25 : ℕ) : ℝ) *
            (modelCaseBlockWeight (modelCaseAssignment i) b / 250) ^ 2 := by
        rw [← Finset.sum_fiberwise Finset.univ modelCaseAssignment]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hcon : ∑ x ∈ Finset.univ.filter (fun j : Fin 100 ↦ modelCaseAssignment j = b),
            (modelCaseBlockWeight (modelCaseAssignment i) (modelCaseAssignment x) / 250) ^ 2 =
            ∑ _x ∈ Finset.univ.filter (fun j : Fin 100 ↦ modelCaseAssignment j = b),
              (modelCaseBlockWeight (modelCaseAssignment i) b / 250) ^ 2 :=
          Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
        rw [hcon, Finset.sum_const, nsmul_eq_mul, card_fiber_modelCase]
      rw [hpart]
      generalize hi : modelCaseAssignment i = a
      fin_cases a <;> (simp [Fin.sum_univ_three, modelCaseBlockWeight_def]; norm_num)
    simp_rw [hrow]
    rw [← Finset.sum_fiberwise Finset.univ modelCaseAssignment]
    have hpart2 : ∀ a : Fin 3,
        ∑ x ∈ Finset.univ.filter (fun i : Fin 100 ↦ modelCaseAssignment i = a),
          (if modelCaseAssignment x = 2 then (1 / 50 : ℝ) else 17 / 625) =
        ((if a = 2 then 50 else 25 : ℕ) : ℝ) *
          (if a = 2 then (1 / 50 : ℝ) else 17 / 625) := by
      intro a
      have hcon : ∑ x ∈ Finset.univ.filter (fun i : Fin 100 ↦ modelCaseAssignment i = a),
          (if modelCaseAssignment x = 2 then (1 / 50 : ℝ) else 17 / 625) =
          ∑ _x ∈ Finset.univ.filter (fun i : Fin 100 ↦ modelCaseAssignment i = a),
            (if a = 2 then (1 / 50 : ℝ) else 17 / 625) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, card_fiber_modelCase]
    simp_rw [hpart2, Fin.sum_univ_three]
    norm_num
  -- Orthonormal vector `v₁` (`+1/10` on `E₁ ∪ E₂`, `-1/10` on `E₃`) with `M v₁ = v₁` and `v₁ ⊥ v₀`.
  have hσ1 : matrixSingularValues M 1 = 1 := by
    refine le_antisymm
      (matrixSingularValues_rescaledTransitionMatrix_le_one hN.isLeftStochastic_empTransitionMatrix
        hN.isPosProbDist_empInputDist.nonneg hN.empTransitionMatrix_mulVec_empInputDist
        hN.isPosProbDist_empOutputDist.pos 1) ?_
    let v₁ : EuclideanSpace ℝ (Fin 100) :=
      WithLp.toLp 2 fun j : Fin 100 ↦ if modelCaseAssignment j = 2 then -(1 / 10 : ℝ) else 1 / 10
    have hv₁_norm : ‖v₁‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg v₁) zero_le_one, one_pow, norm_toLp_two_sq]
      have hterm : ∀ j : Fin 100,
          |(if modelCaseAssignment j = 2 then -(1 / 10 : ℝ) else 1 / 10)| ^ 2 = 1 / 100 := by
        intro j; split_ifs <;> norm_num
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      norm_num
    have hMv₁ : (Matrix.toEuclideanLin M) v₁ = v₁ := by
      ext i
      rw [hM_eq, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
      dsimp only [v₁]
      simp only [P, N, empTransitionMatrix_modelCaseCountMatrix_apply]
      have hpart : ∑ j : Fin 100,
          (modelCaseBlockWeight (modelCaseAssignment i) (modelCaseAssignment j) / 250) *
            (if modelCaseAssignment j = 2 then -(1 / 10 : ℝ) else 1 / 10) =
          ∑ b : Fin 3, ((if b = 2 then 50 else 25 : ℕ) : ℝ) *
            ((modelCaseBlockWeight (modelCaseAssignment i) b / 250) *
              (if b = 2 then -(1 / 10 : ℝ) else 1 / 10)) := by
        rw [← Finset.sum_fiberwise Finset.univ modelCaseAssignment]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hcon : ∑ x ∈ Finset.univ.filter (fun j : Fin 100 ↦ modelCaseAssignment j = b),
            (modelCaseBlockWeight (modelCaseAssignment i) (modelCaseAssignment x) / 250) *
              (if modelCaseAssignment x = 2 then -(1 / 10 : ℝ) else 1 / 10) =
            ∑ _x ∈ Finset.univ.filter (fun j : Fin 100 ↦ modelCaseAssignment j = b),
              (modelCaseBlockWeight (modelCaseAssignment i) b / 250) *
                (if b = 2 then -(1 / 10 : ℝ) else 1 / 10) :=
          Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
        rw [hcon, Finset.sum_const, nsmul_eq_mul, card_fiber_modelCase]
      rw [hpart]
      generalize hi : modelCaseAssignment i = a
      fin_cases a <;> (simp [Fin.sum_univ_three, modelCaseBlockWeight_def]; norm_num)
    let v₀ : EuclideanSpace ℝ (Fin 100) :=
      WithLp.toLp 2 fun j : Fin 100 ↦ vecSqrt p j
    have hv₀_norm : ‖v₀‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg v₀) zero_le_one, one_pow, norm_toLp_two_sq]
      have hsum : ∑ j : Fin 100, |vecSqrt p j| ^ 2 = ∑ j : Fin 100, p j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [vecSqrt_apply, sq_abs, Real.sq_sqrt (hN.isPosProbDist_empInputDist.nonneg j)]
      rw [hsum, hN.isPosProbDist_empInputDist.sum_eq_one]
    have hMv₀ : (Matrix.toEuclideanLin M) v₀ = v₀ := by
      have hpq : q = p := by
        ext u
        dsimp only [q, p, N]
        rw [empOutputDist_modelCaseCountMatrix, empInputDist_modelCaseCountMatrix]
      have hmul := rescaledTransitionMatrix_mulVec_vecSqrt
        hN.isPosProbDist_empInputDist.nonneg hN.empTransitionMatrix_mulVec_empInputDist
        hN.isPosProbDist_empOutputDist.pos
      ext i
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      simpa only [M, v₀, WithLp.ofLp_toLp, p, q, N, hpq] using congr_fun hmul i
    have horth_in : inner ℝ v₀ v₁ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      dsimp only [v₀, v₁]
      simp only [vecSqrt_apply, p, N, empInputDist_modelCaseCountMatrix]
      have hpart : ∑ j : Fin 100,
          (if modelCaseAssignment j = 2 then -(1 / 10 : ℝ) else 1 / 10) * √(1 / 100 : ℝ) =
          ∑ b : Fin 3, ((if b = 2 then 50 else 25 : ℕ) : ℝ) *
            ((if b = 2 then -(1 / 10 : ℝ) else 1 / 10) * √(1 / 100 : ℝ)) := by
        rw [← Finset.sum_fiberwise Finset.univ modelCaseAssignment]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hcon : ∑ x ∈ Finset.univ.filter (fun j : Fin 100 ↦ modelCaseAssignment j = b),
            (if modelCaseAssignment x = 2 then -(1 / 10 : ℝ) else 1 / 10) * √(1 / 100 : ℝ) =
            ∑ _x ∈ Finset.univ.filter (fun j : Fin 100 ↦ modelCaseAssignment j = b),
              (if b = 2 then -(1 / 10 : ℝ) else 1 / 10) * √(1 / 100 : ℝ) :=
          Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
        rw [hcon, Finset.sum_const, nsmul_eq_mul, card_fiber_modelCase]
      rw [hpart, Fin.sum_univ_three]
      simp
      ring
    -- Use `sum_sq_norm_toEuclideanLin_orthonormal_le` on `[v₀, v₁]` to get `2 ≤ 1 + σ₁(M)^2`.
    have horth : Orthonormal ℝ ![v₀, v₁] := by
      rw [orthonormal_iff_ite]
      intro a b
      fin_cases a <;> fin_cases b
      · simp [hv₀_norm]
      · simpa using horth_in
      · simp [real_inner_comm, horth_in]
      · simp [hv₁_norm]
    have hky := sum_sq_norm_toEuclideanLin_orthonormal_le M horth
    rw [Fin.sum_univ_two, Finset.sum_range_succ, Finset.sum_range_one] at hky
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hMv₀, hMv₁, hv₀_norm, hv₁_norm, hσ0, one_pow] at hky
    have hsq1 : 1 ≤ (matrixSingularValues M 1) ^ 2 := by linarith
    nlinarith [matrixSingularValues_nonneg M 1]
  have hσ2 : matrixSingularValues M 2 = 3 / 5 := by
    have hsum := frobenius_norm_sq_eq_sum_range_sq_matrixSingularValues_of_rank_le M
      rank_and_classicalReducedMatrix_modelCaseCountMatrix.1.le
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hM_sq, hσ0, hσ1] at hsum
    have hsq : (matrixSingularValues M 2) ^ 2 = (3 / 5 : ℝ) ^ 2 := by linarith
    exact (sq_eq_sq₀ (matrixSingularValues_nonneg M 2) (by norm_num)).mp hsq
  have hC3 : degreeOfCoherence 3 p P = 13 / 5 := by
    rw [degreeOfCoherence_def, hN.empTransitionMatrix_mulVec_empInputDist]
    change ∑ i ∈ Finset.range 3, matrixSingularValues M i = 13 / 5
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hσ0, hσ1, hσ2]
    norm_num
  exact ⟨hσ0, hσ1, hσ2, hC3⟩

/-- Table 1 ($\varepsilon = 0$) unperturbed metrics for Example 20:
`‖P̃ - Λ̃‖_F^2 = 0`, `κ_q^(2) = 5 / 32`, `κ^post = 1 / 2`, bound right-hand side `= 0`,
and exact log-likelihood `ℓ̂ = 10000 * log(8/250) + 2500 * log(2/250) + 12500 * log(1/50)`. -/
theorem table1_unperturbed_modelCaseCountMatrix :
    let N := modelCaseCountMatrix
    let p := empInputDist N
    let q := empOutputDist N
    let P := empTransitionMatrix N
    let Γ := modelCaseDefaultGamma
    let lam := dbmrLambda N Γ
    let Λ := lam * Γ
    ‖rescaledTransitionMatrix p q P - rescaledTransitionMatrix p q Λ‖ ^ 2 = 0 ∧
      kappaPostTwoEReal q P Λ = ((5 / 32 : ℝ) : EReal) ∧
      kappaPost q P Λ = 1 / 2 ∧
      (kappaPost q P Λ * sampleSize N)⁻¹ *
        (dbmrObjectiveReal N P 1 - dbmrObjectiveReal N lam Γ) = 0 ∧
      dbmrObjectiveReal N lam Γ =
        10000 * Real.log (8 / 250) + 2500 * Real.log (2 / 250) + 12500 * Real.log (1 / 50) := by
  dsimp only
  set N := modelCaseCountMatrix
  set p := empInputDist N
  set q := empOutputDist N
  set P := empTransitionMatrix N
  set Γ := modelCaseDefaultGamma
  set lam := dbmrLambda N Γ
  set Λ := lam * Γ
  have hN : IsPosCountMatrix N := isPosCountMatrix_modelCaseCountMatrix
  have hΓ : IsHardAffiliation Γ := isHardAffiliation_modelCaseDefaultGamma
  have hΛ_eq : Λ = P := dbmrLambda_mul_modelCaseDefaultGamma
  have hzero := frobenius_norm_sub_and_dbmrObjectiveReal_sub_eq_zero_of_mul_eq hΓ hΛ_eq
  have hκ : kappaPost q P Λ = 1 / 2 := by
    rw [hΛ_eq]; exact kappaPost_self hN.isPosProbDist_empOutputDist P
  have hκ2 : kappaPostTwoEReal q P Λ = ((5 / 32 : ℝ) : EReal) := by
    rw [hΛ_eq, kappaPostTwoEReal_def]
    have hterm : ∀ j : Fin 100,
        (if pinskerAlpha (P.col j) (P.col j) = ⊤ then (⊥ : EReal)
        else (((qBalancedness q (P.col j) *
          (1 - (pinskerAlpha (P.col j) (P.col j)).toReal)) / 2 : ℝ) : EReal)) =
        (((if modelCaseAssignment j = 2 then (1 / 4 : ℝ) else 5 / 32 : ℝ) : ℝ) : EReal) := by
      intro j
      simp only [pinskerAlpha_self, ENNReal.zero_ne_top, ↓reduceIte, ENNReal.toReal_zero, sub_zero,
        mul_one]
      congr 1
      have hPcol_ne : P.col j ≠ 0 := fun h0 ↦ by
        have h1 : ∑ x : Fin 100, P.col j x = 1 :=
          (hN.isLeftStochastic_empTransitionMatrix.col_isProbDist j).sum_eq_one
        rw [h0] at h1
        simp at h1
      have hl1 : l1Norm (P.col j) = 1 := by
        have hcol_pd := hN.isLeftStochastic_empTransitionMatrix.col_isProbDist j
        rw [l1Norm_def]
        exact (Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hcol_pd.nonneg i)).trans
          hcol_pd.sum_eq_one
      rw [qBalancedness_of_ne_zero q hPcol_ne, hl1]
      have hqinf : qLinfNorm q (P.col j) =
          if modelCaseAssignment j = 2 then 2 else 16 / 5 := by
        rw [qLinfNorm_def]
        have hmem_le : ∀ i : Fin 100,
            |P.col j i| / q i ≤ if modelCaseAssignment j = 2 then 2 else 16 / 5 := by
          intro i
          dsimp only [P, q, N]
          rw [Matrix.col_apply, empTransitionMatrix_modelCaseCountMatrix_apply,
            empOutputDist_modelCaseCountMatrix,
            abs_of_nonneg (div_nonneg (by
              rw [modelCaseBlockWeight_def]; split_ifs <;> norm_num) (by norm_num))]
          generalize ha : modelCaseAssignment i = a
          generalize hb : modelCaseAssignment j = b
          fin_cases a <;> fin_cases b <;>
            (simp only [modelCaseBlockWeight_def]; norm_num)
        refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hmem_le i) ?_
        refine le_trans ?_ (Finset.le_sup' (fun i ↦ |P.col j i| / q i) (Finset.mem_univ j))
        dsimp only [P, q, N]
        rw [Matrix.col_apply, empTransitionMatrix_modelCaseCountMatrix_apply,
          empOutputDist_modelCaseCountMatrix,
          abs_of_nonneg (div_nonneg (by
            rw [modelCaseBlockWeight_def]; split_ifs <;> norm_num) (by norm_num))]
        generalize hb : modelCaseAssignment j = b
        fin_cases b <;>
          (simp only [modelCaseBlockWeight_def]; norm_num)
      rw [hqinf]
      split_ifs <;> norm_num
    simp_rw [hterm]
    refine le_antisymm ?_ ?_
    · refine (Finset.inf'_le _ (Finset.mem_univ ⟨0, by decide⟩)).trans ?_
      simp [modelCaseAssignment_apply]
    · refine Finset.le_inf' _ _ fun j _ ↦ ?_
      rw [EReal.coe_le_coe_iff]
      split_ifs <;> norm_num
  have hobj : dbmrObjectiveReal N lam Γ =
      10000 * Real.log (8 / 250) + 2500 * Real.log (2 / 250) + 12500 * Real.log (1 / 50) := by
    rw [dbmrObjectiveReal_eq_logLikelihoodReal_of_isHardAffiliation N lam hΓ, logLikelihoodReal_def,
      ← show Λ = lam * Γ from rfl, hΛ_eq, restrictedLogLikelihoodReal_def]
    have hPpos : ∀ i j : Fin 100,
        (if N i j = 0 then (0 : ℝ) else N i j * Real.log (P i j)) =
          if modelCaseAssignment i = 2 ∧ modelCaseAssignment j = 2 then 5 * Real.log (1 / 50)
          else if modelCaseAssignment i = 2 ∨ modelCaseAssignment j = 2 then 0
          else if modelCaseAssignment i = modelCaseAssignment j then 8 * Real.log (8 / 250)
          else 2 * Real.log (2 / 250) := by
      intro i j
      dsimp only [N, P]
      simp only [modelCaseCountMatrix_apply, empTransitionMatrix_modelCaseCountMatrix_apply,
        modelCaseBlockWeight_def]
      rcases eq_or_ne (modelCaseAssignment i) 2 with hi2 | hi2 <;>
        rcases eq_or_ne (modelCaseAssignment j) 2 with hj2 | hj2
      · simp only [hi2, hj2, ↓reduceIte, and_self]
        norm_num
      · simp [hi2, hj2]
      · simp [hi2, hj2]
      · by_cases hij : modelCaseAssignment i = modelCaseAssignment j <;>
          simp only [hi2, hj2, hij, ↓reduceIte, and_self, or_self, OfNat.ofNat_ne_zero]
    have hpart_i : ∀ f : Fin 3 → Fin 3 → ℝ,
        ∑ i : Fin 100, ∑ j : Fin 100, f (modelCaseAssignment i) (modelCaseAssignment j) =
          ∑ a : Fin 3, ∑ b : Fin 3,
            ((if a = 2 then 50 else 25 : ℕ) : ℝ) *
              ((if b = 2 then 50 else 25 : ℕ) : ℝ) * f a b := by
      intro f
      rw [← Finset.sum_fiberwise Finset.univ modelCaseAssignment]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hi_con : ∑ i ∈ Finset.univ.filter (fun i : Fin 100 ↦ modelCaseAssignment i = a),
          ∑ j : Fin 100, f (modelCaseAssignment i) (modelCaseAssignment j) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin 100 ↦ modelCaseAssignment i = a),
            ∑ b : Fin 3, ((if b = 2 then 50 else 25 : ℕ) : ℝ) * f a b := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2, ← Finset.sum_fiberwise Finset.univ modelCaseAssignment]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hj_con : ∑ j ∈ Finset.univ.filter (fun j : Fin 100 ↦ modelCaseAssignment j = b),
            f a (modelCaseAssignment j) =
            ∑ _j ∈ Finset.univ.filter (fun j : Fin 100 ↦ modelCaseAssignment j = b), f a b :=
          Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
        rw [hj_con, Finset.sum_const, card_fiber_modelCase, nsmul_eq_mul]
      rw [hi_con, Finset.sum_const, card_fiber_modelCase, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hPpos i j,
      hpart_i (fun a b ↦
        if a = 2 ∧ b = 2 then 5 * Real.log (1 / 50)
        else if a = 2 ∨ b = 2 then 0
        else if a = b then 8 * Real.log (8 / 250)
        else 2 * Real.log (2 / 250))]
    simp [Fin.sum_univ_three]
    ring
  refine ⟨hzero.1, hκ2, hκ, ?_, hobj⟩
  rw [hzero.2, mul_zero]

end Example20ModelCase

end Papers.arxiv_2308_07663
