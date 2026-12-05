module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caelan Atamanchuk, Luc Devroye, Massimo
   Vicenzo, "An Algorithm to Recover Shredded Random Matrices", arXiv:2310.16715,
   https://arxiv.org/abs/2310.16715, DOI: https://doi.org/10.1137/23m1615784. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16715.SingleBucketCollision

/-!
# Column-Weight Conditioning and Signature Collision Probability Bounds

Non-asymptotic bounds on pairwise and global position-subweight vector collisions
`posSubWeightVec n p (colVec M) r₁ = posSubWeightVec n p (colVec M) r₂`, following Section 4
(lines 572–589, Equation `\label{anp}`) of Atamanchuk, Devroye, and Vicenzo (*"An Algorithm to
Recover Shredded Random Matrices"*, `arXiv:2310.16715`).

Conditioning on the full column-weight tuple `weightTuple M` splits the matrix into independent
column-weight buckets `bucketOfTuple w k` (`k ∈ Fin (n + 1)`), where each bucket's columns are
uniformly distributed over `colOfWeight n k`. On the high-probability good weight tuples `goodW`
where every bucket in `weightWindow n p` has size at least `chernoffGamma * √(n / p)`,
independence across buckets multiplies the single-bucket collision bounds from
`SingleBucketCollision`; on the complement `badW`, Lemma `\label{chernoff}` bounds the total tail
probability via a union bound over `weightWindow n p`.

## Main declarations

* `Papers.arxiv_2310_16715.algCollisionConst`,
  `Papers.arxiv_2310_16715.algCollisionConst_def`,
  `Papers.arxiv_2310_16715.algCollisionConst_pos`: explicit collision constant `3 * √(2 / γ)`.
* `Papers.arxiv_2310_16715.measureReal_not_injective_le`: union bound for `¬ Function.Injective`
  over distinct coordinate pairs of a random `Fin n → α` vector.
* `Papers.arxiv_2310_16715.bernoulliMatrixMeasure_real_posSubWeightVec_eq_le`: pairwise
  collision bound for `posSubWeightVec n p (colVec M) r₁ = posSubWeightVec n p (colVec M) r₂`.
* `Papers.arxiv_2310_16715.bernoulliMatrixMeasure_real_not_injective_posSubWeightVec_le`:
  Equation `\label{anp}` union bound on `P(¬ Injective (posSubWeightVec n p (colVec M)))`.

## Source correspondence

* `main.tex` (`arXiv:2310.16715`), Section 4, proof of Theorem
  `\label{alg}` (lines 572–589, Equation `\label{anp}`): all declarations above.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_16715

open MeasureTheory ProbabilityTheory
open scoped Nat ProbabilityTheory unitInterval

/-! ### Constants and pairwise union-bound helper -/

section Helpers

/-- Explicit collision-probability constant `3 * √(2 / chernoffGamma)` appearing in the finite-`n`
signature collision bound for step one of the reconstruction algorithm. -/
noncomputable def algCollisionConst : ℝ :=
  3 * Real.sqrt (2 / chernoffGamma)

/-- Definitional unfolding of `algCollisionConst`. -/
theorem algCollisionConst_def :
    algCollisionConst = 3 * Real.sqrt (2 / chernoffGamma) := by
  rfl

/-- Positivity of `algCollisionConst`. -/
theorem algCollisionConst_pos : 0 < algCollisionConst := by
  rw [algCollisionConst_def]
  have hγ := chernoffGamma_pos
  positivity

/-- Lower bound `16 ≤ n * p` deduced from `32 ≤ chernoffGamma * √(n * p)`. -/
lemma mul_ge_16_of_chernoff_sqrt_ge {n : ℕ} {p : ℝ}
    (hnp : 32 ≤ chernoffGamma * Real.sqrt ((n : ℝ) * p)) : 16 ≤ (n : ℝ) * p := by
  have hγ_le : chernoffGamma ≤ 1 / 32 := by
    rw [chernoffGamma_def]
    have h1 : (1 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h2 : (1 : ℝ) ≤ Real.sqrt (3 * Real.pi) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h4 : (4 : ℝ) ≤ Real.sqrt ((n : ℝ) * p) := by
    nlinarith [chernoffGamma_pos, Real.sqrt_nonneg ((n : ℝ) * p)]
  have hpos : 0 ≤ (n : ℝ) * p := by
    by_contra h
    push Not at h
    rw [Real.sqrt_eq_zero_of_nonpos h.le] at h4
    linarith
  nlinarith [Real.sq_sqrt hpos]

/-- Generic union bound: if pairwise coincidences `f ω i = f ω j` (`i ≠ j`) occur with probability
at most `B`, then `P(¬ Function.Injective (f ω)) ≤ n ^ 2 * B`. -/
lemma measureReal_not_injective_le {Ω α : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (f : Ω → Fin n → α) {B : ℝ} (hB : 0 ≤ B)
    (hpair : ∀ i j : Fin n, i ≠ j → μ.real {ω | f ω i = f ω j} ≤ B) :
    μ.real {ω | ¬ Function.Injective (f ω)} ≤ (n : ℝ) ^ 2 * B := by
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun q ↦ q.1 ≠ q.2
  have hsub : {ω | ¬ Function.Injective (f ω)} ⊆
      ⋃ q ∈ pairs, {ω | f ω q.1 = f ω q.2} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Function.Injective] at hω
    push Not at hω
    rcases hω with ⟨i, j, heq, hne⟩
    exact Set.mem_iUnion₂.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, heq⟩
  have hcard : (pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hle : pairs.card ≤ n * n := by
      simpa [Fintype.card_prod, Fintype.card_fin] using
        Finset.card_le_card (Finset.filter_subset (fun q : Fin n × Fin n ↦ q.1 ≠ q.2) Finset.univ)
    simpa [sq] using (Nat.cast_le (α := ℝ).mpr hle)
  calc
    μ.real {ω | ¬ Function.Injective (f ω)}
      ≤ μ.real (⋃ q ∈ pairs, {ω | f ω q.1 = f ω q.2}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ q ∈ pairs, μ.real {ω | f ω q.1 = f ω q.2} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ pairs, B := Finset.sum_le_sum fun q hq ↦ hpair q.1 q.2 (Finset.mem_filter.mp hq).2
    _ = (pairs.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 2 * B := mul_le_mul_of_nonneg_right hcard hB

end Helpers

/-! ### Column-weight fiber decomposition and bucket collision product -/

section WeightFiberConditioning

private def weightTuple {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin 2)) : Fin n → Fin (n + 1) :=
  fun j ↦ ⟨binaryWeight (colVec M j), Nat.lt_succ_of_le (binaryWeight_le (colVec M j))⟩

private def weightFiber {n : ℕ} (w : Fin n → Fin (n + 1)) :
    Finset (Matrix (Fin n) (Fin n) (Fin 2)) :=
  Finset.univ.filter fun M ↦ weightTuple M = w

private def bucketOfTuple {n : ℕ} (w : Fin n → Fin (n + 1)) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ (w j).val = k

private lemma colWeightBucket_eq_bucketOfTuple {n : ℕ} {w : Fin n → Fin (n + 1)}
    {M : Matrix (Fin n) (Fin n) (Fin 2)} (hM : weightTuple M = w) (k : ℕ) :
    colWeightBucket (colVec M) k = bucketOfTuple w k := by
  ext j
  have hj : binaryWeight (colVec M j) = (w j).val := congrArg Fin.val (congrFun hM j)
  simp [mem_colWeightBucket_iff, bucketOfTuple, hj]

private noncomputable def colWeightProb (n : ℕ) (p : unitInterval)
    (w : Fin n → Fin (n + 1)) : ℝ :=
  ∏ j : Fin n, (p : ℝ) ^ (w j).val * (1 - (p : ℝ)) ^ (n - (w j).val)

private lemma bernoulliMatrixMeasure_real_weightFiber_filter {n : ℕ} (p : unitInterval)
    (w : Fin n → Fin (n + 1)) (P : Matrix (Fin n) (Fin n) (Fin 2) → Prop) [DecidablePred P] :
    (bernoulliMatrixMeasure n p).real (↑((weightFiber w).filter P) : Set _) =
      (((weightFiber w).filter P).card : ℝ) * colWeightProb n p w := by
  rw [bernoulliMatrixMeasure_real_eq_sum]
  trans ∑ M ∈ (weightFiber w).filter P, colWeightProb n p w
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext M; simp) fun M hM ↦ ?_
    rw [bernoulliMatrixMeasure_real_singleton_eq_prod_cols, colWeightProb]
    have hw := (Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).2
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show binaryWeight (colVec M j) = (w j).val from congrArg Fin.val (congrFun hw j)]
  · rw [Finset.sum_const, nsmul_eq_mul]

private lemma bucket_fun_congr {n : ℕ} {w : Fin n → Fin (n + 1)}
    (f : (k : Fin (n + 1)) → ↥(bucketOfTuple w k.val) → (Fin n → Fin 2))
    {k₁ k₂ : Fin (n + 1)} (hk : k₁ = k₂)
    {c₁ : ↥(bucketOfTuple w k₁.val)} {c₂ : ↥(bucketOfTuple w k₂.val)} (hc : c₁.1 = c₂.1) :
    f k₁ c₁ = f k₂ c₂ := by
  subst hk
  rw [Subtype.ext hc]

private def matrixToBuckets {n : ℕ} (w : Fin n → Fin (n + 1)) :
    Matrix (Fin n) (Fin n) (Fin 2) ≃
      ((k : Fin (n + 1)) → ↥(bucketOfTuple w k.val) → (Fin n → Fin 2)) where
  toFun M _ j := colVec M j.1
  invFun f := Matrix.of fun r c ↦ f (w c) ⟨c, by simp [bucketOfTuple]⟩ r
  left_inv _ := Matrix.ext fun _ _ ↦ by simp [colVec_apply]
  right_inv f := funext fun k ↦ funext fun ⟨c, hc⟩ ↦
    (show colVec (Matrix.of fun r c' ↦ f (w c') ⟨c', by simp [bucketOfTuple]⟩ r) c =
        f (w c) ⟨c, by simp [bucketOfTuple]⟩ from
      funext fun r ↦ by simp [colVec_apply]).trans
      (bucket_fun_congr f (Fin.ext (Finset.mem_filter.mp hc).2)
        (c₁ := ⟨c, by simp [bucketOfTuple]⟩) (c₂ := ⟨c, hc⟩) rfl)

private lemma matrixToBuckets_apply {n : ℕ} (w : Fin n → Fin (n + 1))
    (M : Matrix (Fin n) (Fin n) (Fin 2)) (k : Fin (n + 1))
    (j : ↥(bucketOfTuple w k.val)) :
    matrixToBuckets w M k j = colVec M j.1 := by rfl

private lemma mem_weightFiber_iff_matrixToBuckets {n : ℕ} {w : Fin n → Fin (n + 1)}
    {M : Matrix (Fin n) (Fin n) (Fin 2)} :
    M ∈ weightFiber w ↔
      matrixToBuckets w M ∈
        Fintype.piFinset fun k : Fin (n + 1) ↦ colsOnB (bucketOfTuple w k.val) k.val := by
  simp only [weightFiber, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
    colsOnB_def, colOfWeight_def, matrixToBuckets_apply]
  refine ⟨fun hM k j ↦ ?_, fun h ↦ funext fun j ↦ Fin.ext (h (w j) ⟨j, by simp [bucketOfTuple]⟩)⟩
  rw [show binaryWeight (colVec M j.1) = (w j.1).val from congrArg Fin.val (congrFun hM j.1)]
  exact (Finset.mem_filter.mp j.2).2

private lemma card_weightFiber_eq {n : ℕ} (w : Fin n → Fin (n + 1)) :
    (weightFiber w).card = ∏ k : Fin (n + 1), (n.choose k.val) ^ (bucketOfTuple w k.val).card := by
  have hcard := Finset.card_bij (fun M _ ↦ matrixToBuckets w M)
    (fun _ hM ↦ mem_weightFiber_iff_matrixToBuckets.mp hM)
    (fun _ _ _ _ h ↦ (matrixToBuckets w).injective h)
    (fun f hf ↦ ⟨(matrixToBuckets w).symm f,
      mem_weightFiber_iff_matrixToBuckets.mpr (by simpa using hf),
      (matrixToBuckets w).apply_symm_apply f⟩)
  rw [hcard, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun _ _ ↦ card_colsOnB _ _

private lemma card_weightFiber_filter_posSubWeightVec_eq {n : ℕ} (p : ℝ)
    (w : Fin n → Fin (n + 1)) (r₁ r₂ : Fin n) :
    ((weightFiber w).filter fun M ↦
        posSubWeightVec n p (colVec M) r₁ = posSubWeightVec n p (colVec M) r₂).card =
      ∏ k : Fin (n + 1),
        if k.val ∈ weightWindow n p
        then (collOnB (bucketOfTuple w k.val) k.val r₁ r₂).card
        else (n.choose k.val) ^ (bucketOfTuple w k.val).card := by
  let tgt := Fintype.piFinset fun k : Fin (n + 1) ↦
    if k.val ∈ weightWindow n p
    then collOnB (bucketOfTuple w k.val) k.val r₁ r₂
    else colsOnB (bucketOfTuple w k.val) k.val
  have hmem : ∀ M : Matrix (Fin n) (Fin n) (Fin 2),
      M ∈ (weightFiber w).filter (fun M ↦
          posSubWeightVec n p (colVec M) r₁ = posSubWeightVec n p (colVec M) r₂) ↔
        matrixToBuckets w M ∈ tgt := fun M ↦ by
    rw [Finset.mem_filter, mem_weightFiber_iff_matrixToBuckets]
    simp only [tgt, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hM_cols, hpos_eq⟩ k
      split_ifs with hk
      · rw [collOnB_def, Finset.mem_filter]
        refine ⟨hM_cols k, ?_⟩
        rw [mem_weightWindow_iff] at hk
        let t : Fin (weightWindowLen n p) :=
          ⟨k.val - ⌊(n : ℝ) * p⌋₊, by rw [weightWindowLen_def]; omega⟩
        have hval : weightWindowVal n p t = k.val := by
          rw [weightWindowVal_def]; dsimp only [t]; omega
        have hwf : weightTuple M = w := (Finset.mem_filter.mp
          (mem_weightFiber_iff_matrixToBuckets.mpr (Fintype.mem_piFinset.mpr hM_cols))).2
        have hsub := congrFun hpos_eq t
        simp only [posSubWeightVec_apply, hval, posSubWeight_def,
          colWeightBucket_eq_bucketOfTuple hwf] at hsub
        simp_rw [matrixToBuckets_apply]
        rw [Finset.sum_coe_sort (bucketOfTuple w k.val) (fun x ↦ (colVec M x r₁).val),
          Finset.sum_coe_sort (bucketOfTuple w k.val) (fun x ↦ (colVec M x r₂).val)]
        exact hsub
      · exact hM_cols k
    · intro h
      have hM_cols : ∀ k : Fin (n + 1),
          matrixToBuckets w M k ∈ colsOnB (bucketOfTuple w k.val) k.val := fun k ↦ by
        have hk := h k
        split_ifs at hk
        · rw [collOnB_def, Finset.mem_filter] at hk
          exact hk.1
        · exact hk
      have hwf : weightTuple M = w := (Finset.mem_filter.mp
        (mem_weightFiber_iff_matrixToBuckets.mpr (Fintype.mem_piFinset.mpr hM_cols))).2
      refine ⟨hM_cols, funext fun t ↦ ?_⟩
      simp only [posSubWeightVec_apply, posSubWeight_def, colWeightBucket_eq_bucketOfTuple hwf]
      by_cases hlt : weightWindowVal n p t < n + 1
      · let k : Fin (n + 1) := ⟨weightWindowVal n p t, hlt⟩
        have hk := h k
        simp only [weightWindowVal_mem_weightWindow n p t, ↓reduceIte, collOnB_def,
          Finset.mem_filter, k] at hk
        have heq : ∑ c : ↥(bucketOfTuple w k.val), (colVec M c.1 r₁).val =
            ∑ c : ↥(bucketOfTuple w k.val), (colVec M c.1 r₂).val := by
          simpa only [matrixToBuckets_apply] using hk.2
        rw [Finset.sum_coe_sort (bucketOfTuple w k.val) (fun x ↦ (colVec M x r₁).val),
          Finset.sum_coe_sort (bucketOfTuple w k.val) (fun x ↦ (colVec M x r₂).val)] at heq
        exact heq
      · have hempty : bucketOfTuple w (weightWindowVal n p t) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
            have := (Finset.mem_filter.mp hj).2
            have := (w j).isLt
            omega
        simp [hempty]
  have hcard :
      ((weightFiber w).filter fun M ↦
          posSubWeightVec n p (colVec M) r₁ = posSubWeightVec n p (colVec M) r₂).card = tgt.card :=
    Finset.card_bij (fun M _ ↦ matrixToBuckets w M) (fun _ hM ↦ (hmem _).mp hM)
      (fun _ _ _ _ h ↦ (matrixToBuckets w).injective h)
      (fun f hf ↦ ⟨(matrixToBuckets w).symm f,
        (hmem _).mpr (by simpa using hf), (matrixToBuckets w).apply_symm_apply f⟩)
  rw [hcard, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  split_ifs
  · rfl
  · exact card_colsOnB _ _

private lemma bernoulliMatrixMeasure_real_weightFiber_collision_le {n : ℕ} {p : unitInterval}
    {w : Fin n → Fin (n + 1)} {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂)
    (hp : (p : ℝ) ≤ 1 / 2) (hnp : 32 ≤ chernoffGamma * Real.sqrt ((n : ℝ) * p))
    (hgood : ∀ k ∈ weightWindow n (p : ℝ),
      chernoffGamma * Real.sqrt ((n : ℝ) / p) ≤ ((bucketOfTuple w k).card : ℝ)) :
    (bernoulliMatrixMeasure n p).real
        (↑((weightFiber w).filter fun M ↦
          posSubWeightVec n (p : ℝ) (colVec M) r₁ = posSubWeightVec n (p : ℝ) (colVec M) r₂) :
          Set _) ≤
      (algCollisionConst / ((n : ℝ) * p) ^ (1 / 4 : ℝ)) ^ (Real.sqrt ((n : ℝ) * p)) *
        (bernoulliMatrixMeasure n p).real (↑(weightFiber w) : Set _) := by
  have hγ := chernoffGamma_pos
  have hnp16 : 16 ≤ (n : ℝ) * p := mul_ge_16_of_chernoff_sqrt_ge hnp
  have hp_pos : 0 < (p : ℝ) := by
    by_contra h
    push Not at h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) h]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hn2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ (n : ℝ) by nlinarith)
  have hsqrt_div_mul : Real.sqrt ((n : ℝ) / p) * (p : ℝ) = Real.sqrt ((n : ℝ) * p) := by
    rw [Real.sqrt_div hn_pos.le, Real.sqrt_mul hn_pos.le]
    have hsp : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    field_simp [hsp]
    rw [Real.sq_sqrt hp_pos.le]
  set base : ℝ := algCollisionConst / ((n : ℝ) * p) ^ (1 / 4 : ℝ)
  have hbase_eq : 3 / Real.sqrt ((chernoffGamma / 2) * Real.sqrt ((n : ℝ) * p)) = base := by
    have hrpow : ((n : ℝ) * p) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt ((n : ℝ) * p)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [show base = algCollisionConst / ((n : ℝ) * p) ^ (1 / 4 : ℝ) from rfl,
      algCollisionConst_def, hrpow,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ chernoffGamma / 2),
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div hγ.le]
    have h1 : Real.sqrt chernoffGamma ≠ 0 := by positivity
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have h3 : Real.sqrt (Real.sqrt ((n : ℝ) * p)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))).ne'
    field_simp [h1, h2, h3]
  have hbase_pos : 0 < base :=
    div_pos algCollisionConst_pos (Real.rpow_pos_of_pos (by linarith) _)
  have hbase_le_one : base ≤ 1 := by
    rw [← hbase_eq, div_le_one (Real.sqrt_pos.mpr (by positivity))]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hwf_pos : (0 : ℝ) < ((weightFiber w).card : ℝ) := by
    rw [card_weightFiber_eq, Nat.cast_prod]
    exact Finset.prod_pos fun k _ ↦ by
      rw [Nat.cast_pow]
      exact pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt))) _
  let F (k : ℕ) : ℝ :=
    ((collOnB (bucketOfTuple w k) k r₁ r₂).card : ℝ) / ((n.choose k : ℝ) ^ (bucketOfTuple w k).card)
  have hratio_eq :
      (((weightFiber w).filter fun M ↦
          posSubWeightVec n (p : ℝ) (colVec M) r₁ = posSubWeightVec n (p : ℝ) (colVec M) r₂).card :
          ℝ) / ((weightFiber w).card : ℝ) =
        ∏ k ∈ weightWindow n (p : ℝ), F k := by
    rw [card_weightFiber_filter_posSubWeightVec_eq, card_weightFiber_eq,
      Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    trans ∏ k : Fin (n + 1), if k.val ∈ weightWindow n (p : ℝ) then F k.val else 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      split_ifs <;> push_cast
      · rfl
      · exact div_self (pow_ne_zero _
          (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt)).ne'))
    · rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      refine Finset.prod_nbij (fun k : Fin (n + 1) ↦ k.val)
        (fun _ hk ↦ (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
        (fun _ _ ↦ rfl)
      have hk' : k ∈ weightWindow n (p : ℝ) := Finset.mem_coe.mp hk
      have hkn : k < n := (diffProb_ge_half_mul_p hp hnp16 hk').2
      exact ⟨⟨k, by omega⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩), rfl⟩
  have hprod_le : ∏ k ∈ weightWindow n (p : ℝ), F k ≤ base ^ (Real.sqrt ((n : ℝ) * p)) := by
    have hfactor : ∀ k ∈ weightWindow n (p : ℝ), F k ≤ base := fun k hk ↦ by
      have ⟨hdp, hkn⟩ := diffProb_ge_half_mul_p hp hnp16 hk
      have hmp_ge : (chernoffGamma / 2) * Real.sqrt ((n : ℝ) * p) ≤
          ((bucketOfTuple w k).card : ℝ) * diffProb n k :=
        (show (chernoffGamma / 2) * Real.sqrt ((n : ℝ) * p) =
            (chernoffGamma * Real.sqrt ((n : ℝ) / p)) * ((1 / 2 : ℝ) * (p : ℝ)) by
          rw [← hsqrt_div_mul]; ring).trans_le
          (mul_le_mul (hgood k hk) hdp (by positivity) (Nat.cast_nonneg _))
      refine (card_collOnB_div_le (bucketOfTuple w k) hne hn2 hkn.le (by linarith)).trans ?_
      rw [← hbase_eq]
      exact div_le_div_of_nonneg_left (by norm_num)
        (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hmp_ge)
    have hle_pow :=
      (Finset.prod_le_prod₀
        (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
        hfactor).trans_eq (by rw [Finset.prod_const, weightWindow_card])
    refine hle_pow.trans ?_
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le_one ?_
    rw [weightWindowLen_def, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one (Real.sqrt ((n : ℝ) * p))).le
  have hwf_real := bernoulliMatrixMeasure_real_weightFiber_filter p w (fun _ ↦ True)
  simp only [Finset.filter_true] at hwf_real
  rw [bernoulliMatrixMeasure_real_weightFiber_filter, hwf_real]
  have hcard_le := (div_le_iff₀ hwf_pos).mp (hratio_eq.trans_le hprod_le)
  have hcwp : 0 ≤ colWeightProb n p w := Finset.prod_nonneg fun _ _ ↦
    mul_nonneg (pow_nonneg (unitInterval.nonneg p) _)
      (pow_nonneg (sub_nonneg.mpr (unitInterval.le_one p)) _)
  calc
    (((weightFiber w).filter _).card : ℝ) * colWeightProb n p w
      ≤ (base ^ (Real.sqrt ((n : ℝ) * p)) * ((weightFiber w).card : ℝ)) * colWeightProb n p w :=
        mul_le_mul_of_nonneg_right hcard_le hcwp
    _ = base ^ (Real.sqrt ((n : ℝ) * p)) * (((weightFiber w).card : ℝ) * colWeightProb n p w) := by
        ring

/-- Non-asymptotic upper bound on the probability that two distinct row positions `r₁ ≠ r₂` share
the same position sub-weight vector `posSubWeightVec n p (colVec M)` under
`bernoulliMatrixMeasure n p`, assuming `p ≤ 1 / 2` and `32 ≤ chernoffGamma * √(n * p)`. -/
theorem bernoulliMatrixMeasure_real_posSubWeightVec_eq_le {n : ℕ} {p : unitInterval}
    {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂)
    (hp : (p : ℝ) ≤ 1 / 2) (hnp : 32 ≤ chernoffGamma * Real.sqrt ((n : ℝ) * p)) :
    (bernoulliMatrixMeasure n p).real
        {M | posSubWeightVec n (p : ℝ) (colVec M) r₁ = posSubWeightVec n (p : ℝ) (colVec M) r₂} ≤
      (algCollisionConst / ((n : ℝ) * p) ^ (1 / 4 : ℝ)) ^ (Real.sqrt ((n : ℝ) * p)) +
        (Real.sqrt ((n : ℝ) * p) + 1) *
          Real.exp (-(1 / 6) * chernoffGamma * Real.sqrt ((n : ℝ) / p)) := by
  classical
  have hnp16 : 16 ≤ (n : ℝ) * p := mul_ge_16_of_chernoff_sqrt_ge hnp
  let μ := bernoulliMatrixMeasure n p
  let E : Set (Matrix (Fin n) (Fin n) (Fin 2)) :=
    {M | posSubWeightVec n (p : ℝ) (colVec M) r₁ = posSubWeightVec n (p : ℝ) (colVec M) r₂}
  let Ew (w : Fin n → Fin (n + 1)) : Set (Matrix (Fin n) (Fin n) (Fin 2)) :=
    ↑((weightFiber w).filter fun M ↦
      posSubWeightVec n (p : ℝ) (colVec M) r₁ = posSubWeightVec n (p : ℝ) (colVec M) r₂)
  let Fw (w : Fin n → Fin (n + 1)) : Set (Matrix (Fin n) (Fin n) (Fin 2)) := ↑(weightFiber w)
  let goodPred (w : Fin n → Fin (n + 1)) : Prop :=
    ∀ k ∈ weightWindow n (p : ℝ),
      chernoffGamma * Real.sqrt ((n : ℝ) / p) ≤ ((bucketOfTuple w k).card : ℝ)
  let goodW := Finset.univ.filter goodPred
  let badW := Finset.univ.filter fun w ↦ ¬ goodPred w
  have hdisjF : ∀ s : Finset (Fin n → Fin (n + 1)), (s : Set _).PairwiseDisjoint Fw :=
    fun _ _ _ _ _ hneW ↦ Set.disjoint_left.mpr fun M h1 h2 ↦ hneW <| by
      simp only [Fw, Finset.mem_coe, weightFiber, Finset.mem_filter] at h1 h2
      exact h1.2.symm.trans h2.2
  have hdisjE : ((Finset.univ : Finset (Fin n → Fin (n + 1))) : Set _).PairwiseDisjoint Ew :=
    fun _ _ _ _ hneW ↦ Set.disjoint_left.mpr fun M h1 h2 ↦ hneW <| by
      simp only [Ew, Finset.mem_coe, Finset.mem_filter, weightFiber] at h1 h2
      exact h1.1.2.symm.trans h2.1.2
  have hdecomp : E = ⋃ w ∈ (Finset.univ : Finset (Fin n → Fin (n + 1))), Ew w := by
    ext M
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Ew, E, Finset.mem_coe,
      Finset.mem_filter, weightFiber, Set.mem_ofPred_eq]
    exact ⟨fun hM ↦ ⟨weightTuple M, rfl, hM⟩, fun ⟨_, _, hM⟩ ↦ hM⟩
  have hsplit : μ.real E = (∑ w ∈ goodW, μ.real (Ew w)) + ∑ w ∈ badW, μ.real (Ew w) := by
    rw [hdecomp, measureReal_biUnion_finset hdisjE (fun _ _ ↦ .of_discrete)]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ goodPred fun w ↦ μ.real (Ew w)).symm
  set C : ℝ := (algCollisionConst / ((n : ℝ) * p) ^ (1 / 4 : ℝ)) ^ (Real.sqrt ((n : ℝ) * p))
  have hC_nn : 0 ≤ C :=
    Real.rpow_nonneg (div_nonneg algCollisionConst_pos.le (Real.rpow_nonneg (by linarith) _)) _
  have hgood_le : ∑ w ∈ goodW, μ.real (Ew w) ≤ C := calc
    ∑ w ∈ goodW, μ.real (Ew w)
      ≤ ∑ w ∈ goodW, C * μ.real (Fw w) := Finset.sum_le_sum fun w hw ↦
        bernoulliMatrixMeasure_real_weightFiber_collision_le hne hp hnp (Finset.mem_filter.mp hw).2
    _ = C * μ.real (⋃ w ∈ goodW, Fw w) := by
        rw [← Finset.mul_sum, measureReal_biUnion_finset (hdisjF goodW) (fun _ _ ↦ .of_discrete)]
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left measureReal_le_one hC_nn
    _ = C := mul_one C
  have hbad_sub :
      (⋃ w ∈ badW, Fw w) ⊆ ⋃ k ∈ weightWindow n (p : ℝ),
        {M | ((colWeightBucket (colVec M) k).card : ℝ) ≤
          chernoffGamma * Real.sqrt ((n : ℝ) / p)} := fun M hM ↦ by
    simp only [Set.mem_iUnion, Fw, Finset.mem_coe, weightFiber, Finset.mem_filter,
      Finset.mem_univ, true_and, badW, goodPred] at hM
    rcases hM with ⟨w, hnot, hwM⟩
    push Not at hnot
    rcases hnot with ⟨k, hk, hlt⟩
    refine Set.mem_iUnion₂.mpr ⟨k, hk, ?_⟩
    simp only [Set.mem_ofPred_eq, colWeightBucket_eq_bucketOfTuple hwM]
    exact hlt.le
  have hcard_le : ((weightWindow n (p : ℝ)).card : ℝ) ≤ Real.sqrt ((n : ℝ) * p) + 1 := by
    rw [weightWindow_card, weightWindowLen_def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (Real.sqrt_nonneg ((n : ℝ) * p))]
  have hbad_le : ∑ w ∈ badW, μ.real (Ew w) ≤
      (Real.sqrt ((n : ℝ) * p) + 1) *
        Real.exp (-(1 / 6) * chernoffGamma * Real.sqrt ((n : ℝ) / p)) := calc
    ∑ w ∈ badW, μ.real (Ew w)
      ≤ ∑ w ∈ badW, μ.real (Fw w) := Finset.sum_le_sum fun _ _ ↦
        measureReal_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) (measure_ne_top _ _)
    _ = μ.real (⋃ w ∈ badW, Fw w) :=
        (measureReal_biUnion_finset (hdisjF badW) (fun _ _ ↦ .of_discrete)).symm
    _ ≤ μ.real (⋃ k ∈ weightWindow n (p : ℝ),
          {M | ((colWeightBucket (colVec M) k).card : ℝ) ≤
            chernoffGamma * Real.sqrt ((n : ℝ) / p)}) :=
        measureReal_mono hbad_sub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ weightWindow n (p : ℝ),
          μ.real {M | ((colWeightBucket (colVec M) k).card : ℝ) ≤
            chernoffGamma * Real.sqrt ((n : ℝ) / p)} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ weightWindow n (p : ℝ),
          Real.exp (-(1 / 6) * chernoffGamma * Real.sqrt ((n : ℝ) / p)) :=
        Finset.sum_le_sum fun k hk ↦ by
          rw [mem_weightWindow_iff] at hk
          set i : ℕ := k - ⌊(n : ℝ) * p⌋₊
          rw [show k = ⌊(n : ℝ) * p⌋₊ + i by omega]
          exact bernoulliMatrixMeasure_real_card_colWeightBucket_le hp hnp16 (by omega)
    _ = ((weightWindow n (p : ℝ)).card : ℝ) *
          Real.exp (-(1 / 6) * chernoffGamma * Real.sqrt ((n : ℝ) / p)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.sqrt ((n : ℝ) * p) + 1) *
          Real.exp (-(1 / 6) * chernoffGamma * Real.sqrt ((n : ℝ) / p)) :=
        mul_le_mul_of_nonneg_right hcard_le (Real.exp_nonneg _)
  change μ.real E ≤ _
  linarith

/-- Non-asymptotic union bound on the probability that two distinct row positions share the same
position sub-weight vector `posSubWeightVec n p (colVec M)` under `bernoulliMatrixMeasure n p`,
assuming `p ≤ 1 / 2` and `32 ≤ chernoffGamma * √(n * p)` (Equation `\label{anp}`). -/
theorem bernoulliMatrixMeasure_real_not_injective_posSubWeightVec_le {n : ℕ} {p : unitInterval}
    (hp : (p : ℝ) ≤ 1 / 2) (hnp : 32 ≤ chernoffGamma * Real.sqrt ((n : ℝ) * p)) :
    (bernoulliMatrixMeasure n p).real
        {M | ¬ Function.Injective (posSubWeightVec n (p : ℝ) (colVec M))} ≤
      (n : ℝ) ^ 2 *
          (algCollisionConst / ((n : ℝ) * p) ^ (1 / 4 : ℝ)) ^ (Real.sqrt ((n : ℝ) * p)) +
        (n : ℝ) ^ 2 * (Real.sqrt ((n : ℝ) * p) + 1) *
          Real.exp (-(1 / 6) * chernoffGamma * Real.sqrt ((n : ℝ) / p)) := by
  have hnp16 := mul_ge_16_of_chernoff_sqrt_ge hnp
  have h1 : 0 ≤ (algCollisionConst / ((n : ℝ) * p) ^ (1 / 4 : ℝ)) ^ (Real.sqrt ((n : ℝ) * p)) :=
    Real.rpow_nonneg (div_nonneg algCollisionConst_pos.le
      (Real.rpow_nonneg (show 0 ≤ (n : ℝ) * p by linarith) (1 / 4 : ℝ))) _
  have h2 : 0 ≤ (Real.sqrt ((n : ℝ) * p) + 1) *
      Real.exp (-(1 / 6) * chernoffGamma * Real.sqrt ((n : ℝ) / p)) := by positivity
  refine (measureReal_not_injective_le
    (fun M ↦ posSubWeightVec n (p : ℝ) (colVec M)) (by linarith)
    (fun _ _ hne ↦ bernoulliMatrixMeasure_real_posSubWeightVec_eq_le hne hp hnp)).trans_eq ?_
  ring

end WeightFiberConditioning

end Papers.arxiv_2310_16715
