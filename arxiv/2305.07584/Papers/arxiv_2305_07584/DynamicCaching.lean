module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biqian Feng, Chenyuan Feng, Daquan Feng,
   Yongpeng Wu, Xiang-Gen Xia, "Proactive Content Caching Scheme in Urban Vehicular Networks",
   arXiv:2305.07584 (v1), https://arxiv.org/abs/2305.07584. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2305_07584.CachingGradients
public import Papers.arxiv_2305_07584.RecommendationSystem
public import Papers.arxiv_2305_07584.TrajectoryPrediction

/-!
# Dynamic Content Caching Pipeline and Greedy Binary Rounding

This module formalizes Section 6.3 (`Dynamic Content Caching`, Algorithm 2) of `arXiv:2305.07584v1`:

1. **RSU content popularity (`rsuContentPopularity`)**: matrix product `P = P₁ᵀ P₂` combining
   predicted vehicle residence times and content request probabilities, together with nonnegativity
   and exact cost factorization `expectedCachingCost_eq_sum_popularity`.
2. **Adaptive gradient iteration (`dynamicCachingGdStep`, `dynamicCachingGdIter`)**: parameterized
   gradient descent updates on `CachingJointSpace M R F`.
3. **Greedy descending binary rounding (`descendingOrderPerm`, `greedyPrefixWeight`,
   `greedyBinaryCache`, `greedyJointCacheRsu`, `greedyJointCacheMbs`)**: sorts continuous scores
   descendingly (matching Sigmoid order) and greedily selects binary decisions respecting every RSU
   and MBS capacity constraint (`greedyJointCache_isFeasibleBinaryCache`).
4. **End-to-end episode (`dynamicCachingEpisode`, `dynamicCachingEpisode_sound`)** and concrete
   non-vacuity witness (`exists_greedyBinaryCache_nontrivial`).

## Source correspondence

- `FINAL_VERSION.tex`: Section 6.3, Algorithm 2.

## Formalization Notes

- Algorithm 2 references `Eq. (38)` / `Algorithm 1` whose Step 11 applies a second `Sigmoid` to
  `r̂_{I,f}^v`; `dynamicCachingEpisode` uses `sasrecOutputProb` from Equation (18) directly.
-/

namespace Papers.arxiv_2305_07584

public section

noncomputable section

section DynamicCachingAlgorithm

/-- RSU content popularity matrix `P = P₁ᵀ P₂` combining predicted residence times and request
probabilities. -/
def rsuContentPopularity {V R F : ℕ} (resTime : Fin V → Fin R → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (r : Fin R) (f : Fin F) : ℝ :=
  ∑ v : Fin V, resTime v r * reqProb v f

theorem rsuContentPopularity_def {V R F : ℕ} (resTime : Fin V → Fin R → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (r : Fin R) (f : Fin F) :
    rsuContentPopularity resTime reqProb r f = ∑ v : Fin V, resTime v r * reqProb v f := by
  unfold rsuContentPopularity; rfl

/-- `rsuContentPopularity` equals entry `(r, f)` of the matrix product `P₁ᵀ * P₂`. -/
theorem rsuContentPopularity_eq_matrix_mul {V R F : ℕ} (resTime : Fin V → Fin R → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (r : Fin R) (f : Fin F) :
    rsuContentPopularity resTime reqProb r f =
      ((Matrix.of resTime).transpose * Matrix.of reqProb) r f := by
  rw [rsuContentPopularity_def, Matrix.mul_apply]; simp

/-- Nonnegativity of `rsuContentPopularity` under nonnegative residence times and probabilities.
-/
theorem rsuContentPopularity_nonneg {V R F : ℕ} {resTime : Fin V → Fin R → ℝ}
    {reqProb : Fin V → Fin F → ℝ} (hres : ∀ v r, 0 ≤ resTime v r)
    (hreq : ∀ v f, 0 ≤ reqProb v f) (r : Fin R) (f : Fin F) :
    0 ≤ rsuContentPopularity resTime reqProb r f := by
  rw [rsuContentPopularity_def]
  exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (hres v r) (hreq v f)

/-- Exact factorization of `expectedCachingCost` through `rsuContentPopularity`. -/
theorem expectedCachingCost_eq_sum_popularity {M R V F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ)
    (resTime : Fin V → Fin R → ℝ) (x : Fin R → Fin F → ℝ) (y : Fin M → Fin F → ℝ) :
    expectedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime x y =
      ∑ r : Fin R, ∑ f : Fin F,
        rsuContentPopularity resTime reqProb r f *
          retrievalDelayPoly localMbs τMR τMM τCM fileSize x y r f := by
  rw [expectedCachingCost_def]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  rw [rsuContentPopularity_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- Single adaptive gradient descent update on `z = (x̃, ỹ)` parameterized by `chooseBeta`. -/
def dynamicCachingGdStep {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (η : ℝ)
    (chooseBeta : CachingJointSpace M R F → ℝ) (z : CachingJointSpace M R F) :
    CachingJointSpace M R F :=
  z - η • penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS
    reqProb resTime (chooseBeta z) z

theorem dynamicCachingGdStep_def {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (η : ℝ)
    (chooseBeta : CachingJointSpace M R F → ℝ) (z : CachingJointSpace M R F) :
    dynamicCachingGdStep localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime
        η chooseBeta z =
      z - η • penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS
        reqProb resTime (chooseBeta z) z := by
  unfold dynamicCachingGdStep; rfl

/-- RSU coordinate update of `dynamicCachingGdStep`. -/
theorem dynamicCachingGdStep_rsu_apply {M R V F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (η : ℝ)
    (chooseBeta : CachingJointSpace M R F → ℝ) (z : CachingJointSpace M R F)
    (r : Fin R) (f : Fin F) :
    (dynamicCachingGdStep localMbs τMR τMM τCM fileSize capRSU capMBS
        reqProb resTime η chooseBeta z).ofLp.1 r f =
      z.ofLp.1 r f - η * penaltyObjectiveGradRsu localMbs τMR τMM τCM fileSize capRSU
        reqProb resTime (chooseBeta z) z r f := by
  rw [dynamicCachingGdStep_def]
  change z.ofLp.1 r f - η * (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS
    reqProb resTime (chooseBeta z) z).ofLp.1 r f = _
  rw [penaltyObjectiveGrad_fst]

/-- MBS coordinate update of `dynamicCachingGdStep`. -/
theorem dynamicCachingGdStep_mbs_apply {M R V F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (η : ℝ)
    (chooseBeta : CachingJointSpace M R F → ℝ) (z : CachingJointSpace M R F)
    (m : Fin M) (f : Fin F) :
    (dynamicCachingGdStep localMbs τMR τMM τCM fileSize capRSU capMBS
        reqProb resTime η chooseBeta z).ofLp.2 m f =
      z.ofLp.2 m f - η * penaltyObjectiveGradMbs localMbs τMR τMM τCM fileSize capMBS
        reqProb resTime (chooseBeta z) z m f := by
  rw [dynamicCachingGdStep_def]
  change z.ofLp.2 m f - η * (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS
    reqProb resTime (chooseBeta z) z).ofLp.2 m f = _
  rw [penaltyObjectiveGrad_snd]

/-- Iterated adaptive gradient descent trajectory `t ↦ z_t` starting from `z₀`. -/
def dynamicCachingGdIter {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (η : ℝ)
    (chooseBeta : CachingJointSpace M R F → ℝ) (z₀ : CachingJointSpace M R F) :
    ℕ → CachingJointSpace M R F
  | 0 => z₀
  | t + 1 => dynamicCachingGdStep localMbs τMR τMM τCM fileSize capRSU capMBS
      reqProb resTime η chooseBeta
      (dynamicCachingGdIter localMbs τMR τMM τCM fileSize capRSU capMBS
        reqProb resTime η chooseBeta z₀ t)

@[simp]
theorem dynamicCachingGdIter_zero {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (η : ℝ)
    (chooseBeta : CachingJointSpace M R F → ℝ) (z₀ : CachingJointSpace M R F) :
    dynamicCachingGdIter localMbs τMR τMM τCM fileSize capRSU capMBS
      reqProb resTime η chooseBeta z₀ 0 = z₀ := by
  unfold dynamicCachingGdIter; rfl

@[simp]
theorem dynamicCachingGdIter_succ {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (η : ℝ)
    (chooseBeta : CachingJointSpace M R F → ℝ) (z₀ : CachingJointSpace M R F) (t : ℕ) :
    dynamicCachingGdIter localMbs τMR τMM τCM fileSize capRSU capMBS
        reqProb resTime η chooseBeta z₀ (t + 1) =
      dynamicCachingGdStep localMbs τMR τMM τCM fileSize capRSU capMBS
        reqProb resTime η chooseBeta
        (dynamicCachingGdIter localMbs τMR τMM τCM fileSize capRSU capMBS
          reqProb resTime η chooseBeta z₀ t) := by
  rw [dynamicCachingGdIter]

/-- Permutation of `Fin F` sorting `scores` in descending order. -/
def descendingOrderPerm {F : ℕ} (scores : Fin F → ℝ) : Fin F ≃ Fin F :=
  Tuple.sortDesc scores

theorem descendingOrderPerm_def {F : ℕ} (scores : Fin F → ℝ) :
    descendingOrderPerm scores = Tuple.sortDesc scores := by unfold descendingOrderPerm; rfl

/-- `scores ∘ descendingOrderPerm scores` is antitone (non-increasing). -/
theorem antitone_comp_descendingOrderPerm {F : ℕ} (scores : Fin F → ℝ) :
    Antitone (scores ∘ descendingOrderPerm scores) :=
  Tuple.antitone_sortDesc scores

/-- Sigmoid-transformed scores preserve the exact descending sort order. -/
theorem antitone_sigmoid_comp_descendingOrderPerm {F : ℕ} (scores : Fin F → ℝ) :
    Antitone ((fun f ↦ Real.sigmoid (scores f)) ∘ descendingOrderPerm scores) :=
  fun _ _ hij ↦ Real.sigmoid_strictMono.monotone (antitone_comp_descendingOrderPerm scores hij)

/-- Cumulative storage weight selected during the first `k` steps of greedy caching under
permutation `perm : Fin F ≃ Fin F` and storage capacity `cap`. -/
def greedyPrefixWeight {F : ℕ} (fileSize : Fin F → ℝ) (cap : ℝ)
    (perm : Fin F ≃ Fin F) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    if hk : k < F then
      let w := greedyPrefixWeight fileSize cap perm k
      let s := fileSize (perm ⟨k, hk⟩)
      if w + s ≤ cap then w + s else w
    else
      greedyPrefixWeight fileSize cap perm k

@[simp]
theorem greedyPrefixWeight_zero {F : ℕ} (fileSize : Fin F → ℝ) (cap : ℝ) (perm : Fin F ≃ Fin F) :
    greedyPrefixWeight fileSize cap perm 0 = 0 := by unfold greedyPrefixWeight; rfl

theorem greedyPrefixWeight_succ_of_lt {F : ℕ} (fileSize : Fin F → ℝ) (cap : ℝ)
    (perm : Fin F ≃ Fin F) {k : ℕ} (hk : k < F) :
    greedyPrefixWeight fileSize cap perm (k + 1) =
      let w := greedyPrefixWeight fileSize cap perm k
      let s := fileSize (perm ⟨k, hk⟩)
      if w + s ≤ cap then w + s else w := by
  rw [greedyPrefixWeight]; split_ifs; rfl

/-- Greedy binary rounding decision for file `f` along ordering `perm`: selects `f` iff adding
`fileSize f` to the cumulative weight selected before `perm.symm f` does not exceed `cap`. -/
def greedyBinaryCache {F : ℕ} (fileSize : Fin F → ℝ) (cap : ℝ)
    (perm : Fin F ≃ Fin F) (f : Fin F) : ℝ :=
  if greedyPrefixWeight fileSize cap perm (perm.symm f).val + fileSize f ≤ cap then 1 else 0

theorem greedyBinaryCache_def {F : ℕ} (fileSize : Fin F → ℝ) (cap : ℝ)
    (perm : Fin F ≃ Fin F) (f : Fin F) :
    greedyBinaryCache fileSize cap perm f =
      if greedyPrefixWeight fileSize cap perm (perm.symm f).val + fileSize f ≤ cap then
        1
      else 0 := by
  unfold greedyBinaryCache; rfl

/-- Every entry of `greedyBinaryCache` belongs to `{0, 1}`. -/
theorem greedyBinaryCache_binary {F : ℕ} (fileSize : Fin F → ℝ) (cap : ℝ)
    (perm : Fin F ≃ Fin F) (f : Fin F) :
    greedyBinaryCache fileSize cap perm f = 0 ∨ greedyBinaryCache fileSize cap perm f = 1 := by
  rw [greedyBinaryCache_def]; split_ifs <;> simp

/-- When file sizes are nonnegative, `greedyPrefixWeight` is nonnegative at every step. -/
theorem greedyPrefixWeight_nonneg {F : ℕ} {fileSize : Fin F → ℝ}
    (hs : ∀ f, 0 ≤ fileSize f) (cap : ℝ) (perm : Fin F ≃ Fin F) :
    ∀ k : ℕ, 0 ≤ greedyPrefixWeight fileSize cap perm k
  | 0 => le_rfl
  | k + 1 => by
    have ih := greedyPrefixWeight_nonneg hs cap perm k
    by_cases hk : k < F
    · rw [greedyPrefixWeight_succ_of_lt fileSize cap perm hk]; dsimp only
      split_ifs
      · exact add_nonneg ih (hs _)
      · exact ih
    · rw [greedyPrefixWeight, dite_eq_right_iff.mpr fun h ↦ (hk h).elim]; exact ih

/-- Whenever `0 ≤ cap`, `greedyPrefixWeight` never exceeds `cap`. -/
theorem greedyPrefixWeight_le_cap {F : ℕ} (fileSize : Fin F → ℝ) {cap : ℝ}
    (hcap : 0 ≤ cap) (perm : Fin F ≃ Fin F) :
    ∀ k : ℕ, greedyPrefixWeight fileSize cap perm k ≤ cap
  | 0 => hcap
  | k + 1 => by
    have ih := greedyPrefixWeight_le_cap fileSize hcap perm k
    by_cases hk : k < F
    · rw [greedyPrefixWeight_succ_of_lt fileSize cap perm hk]; dsimp only
      split_ifs with hle
      · exact hle
      · exact ih
    · rw [greedyPrefixWeight, dite_eq_right_iff.mpr fun h ↦ (hk h).elim]; exact ih

/-- Exact summation representation of `greedyPrefixWeight` in terms of `greedyBinaryCache`. -/
theorem greedyPrefixWeight_eq_sum {F : ℕ} (fileSize : Fin F → ℝ) (cap : ℝ)
    (perm : Fin F ≃ Fin F) :
    ∀ k : ℕ, k ≤ F →
      greedyPrefixWeight fileSize cap perm k =
        ∑ j : Fin F,
          if j.val < k then greedyBinaryCache fileSize cap perm (perm j) * fileSize (perm j)
          else 0
  | 0, _ => by simp
  | k + 1, hk => by
    have hlt : k < F := Nat.lt_of_succ_le hk
    have ih := greedyPrefixWeight_eq_sum fileSize cap perm k hlt.le
    rw [greedyPrefixWeight_succ_of_lt fileSize cap perm hlt, ih]
    let kFin : Fin F := ⟨k, hlt⟩
    have hsplit : (∑ j : Fin F, if j.val < k + 1 then
          greedyBinaryCache fileSize cap perm (perm j) * fileSize (perm j) else 0) =
        (∑ j : Fin F, if j.val < k then
          greedyBinaryCache fileSize cap perm (perm j) * fileSize (perm j) else 0) +
          greedyBinaryCache fileSize cap perm (perm kFin) * fileSize (perm kFin) := by
      have hterm : ∀ j : Fin F,
          (if j.val < k + 1 then
            greedyBinaryCache fileSize cap perm (perm j) * fileSize (perm j) else 0) =
          (if j.val < k then
            greedyBinaryCache fileSize cap perm (perm j) * fileSize (perm j) else 0) +
          (if j = kFin then
            greedyBinaryCache fileSize cap perm (perm kFin) * fileSize (perm kFin) else 0) := by
        intro j
        by_cases hjlt : j.val < k
        · have hjne : j ≠ kFin := fun h ↦ by subst h; simp [kFin] at hjlt
          simp [hjlt, Nat.lt_succ_of_lt hjlt, hjne]
        · by_cases hjeq : j = kFin
          · subst hjeq; simp [kFin]
          · have hneq : j.val ≠ k := fun h ↦ hjeq (Fin.ext h)
            simp [hjlt, show ¬ j.val < k + 1 by omega, hjeq]
      simp_rw [hterm, Finset.sum_add_distrib]; simp
    rw [hsplit, greedyBinaryCache_def, Equiv.symm_apply_apply]
    simp only [kFin]; rw [← ih]; split_ifs <;> ring

/-- Total storage size of files selected by `greedyBinaryCache` never exceeds `cap` when
`0 ≤ cap`. -/
theorem sum_greedyBinaryCache_mul_le {F : ℕ} (fileSize : Fin F → ℝ) {cap : ℝ}
    (hcap : 0 ≤ cap) (perm : Fin F ≃ Fin F) :
    ∑ f : Fin F, greedyBinaryCache fileSize cap perm f * fileSize f ≤ cap := by
  have hreindex : (∑ f : Fin F, greedyBinaryCache fileSize cap perm f * fileSize f) =
      ∑ j : Fin F, greedyBinaryCache fileSize cap perm (perm j) * fileSize (perm j) :=
    (Equiv.sum_comp perm (fun f ↦ greedyBinaryCache fileSize cap perm f * fileSize f)).symm
  have hfull : (∑ j : Fin F, greedyBinaryCache fileSize cap perm (perm j) * fileSize (perm j)) =
      greedyPrefixWeight fileSize cap perm F := by
    rw [greedyPrefixWeight_eq_sum fileSize cap perm F le_rfl]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  rw [hreindex, hfull]; exact greedyPrefixWeight_le_cap fileSize hcap perm F

/-- RSU capacity constraint holds for `greedyBinaryCache` whenever `0 ≤ cap`. -/
theorem greedyBinaryCache_rsu_feasible {F : ℕ} (fileSize : Fin F → ℝ) {cap : ℝ}
    (hcap : 0 ≤ cap) (perm : Fin F ≃ Fin F) :
    rsuConstraint fileSize cap (WithLp.toLp 2 (greedyBinaryCache fileSize cap perm)) ≤ 0 := by
  rw [rsuConstraint_apply]; exact sub_nonpos.mpr (sum_greedyBinaryCache_mul_le fileSize hcap perm)

/-- MBS capacity constraint holds for `greedyBinaryCache` whenever `0 ≤ cap`. -/
theorem greedyBinaryCache_mbs_feasible {F : ℕ} (fileSize : Fin F → ℝ) {cap : ℝ}
    (hcap : 0 ≤ cap) (perm : Fin F ≃ Fin F) :
    mbsConstraint fileSize cap (WithLp.toLp 2 (greedyBinaryCache fileSize cap perm)) ≤ 0 := by
  rw [mbsConstraint_apply]; exact sub_nonpos.mpr (sum_greedyBinaryCache_mul_le fileSize hcap perm)

/-- Joint RSU greedy caching decisions rounded in descending order of `x̃_r`. -/
def greedyJointCacheRsu {M R F : ℕ} (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ)
    (z : CachingJointSpace M R F) (r : Fin R) (f : Fin F) : ℝ :=
  greedyBinaryCache fileSize (capRSU r) (descendingOrderPerm (z.ofLp.1 r)) f

/-- Joint MBS greedy caching decisions rounded in descending order of `ỹ_m`. -/
def greedyJointCacheMbs {M R F : ℕ} (fileSize : Fin F → ℝ) (capMBS : Fin M → ℝ)
    (z : CachingJointSpace M R F) (m : Fin M) (f : Fin F) : ℝ :=
  greedyBinaryCache fileSize (capMBS m) (descendingOrderPerm (z.ofLp.2 m)) f

theorem greedyJointCacheRsu_def {M R F : ℕ} (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ)
    (z : CachingJointSpace M R F) (r : Fin R) (f : Fin F) :
    greedyJointCacheRsu fileSize capRSU z r f =
      greedyBinaryCache fileSize (capRSU r) (descendingOrderPerm (z.ofLp.1 r)) f := by
  unfold greedyJointCacheRsu; rfl

theorem greedyJointCacheMbs_def {M R F : ℕ} (fileSize : Fin F → ℝ) (capMBS : Fin M → ℝ)
    (z : CachingJointSpace M R F) (m : Fin M) (f : Fin F) :
    greedyJointCacheMbs fileSize capMBS z m f =
      greedyBinaryCache fileSize (capMBS m) (descendingOrderPerm (z.ofLp.2 m)) f := by
  unfold greedyJointCacheMbs; rfl

/-- Joint greedy descending rounding produces a feasible binary caching solution whenever all RSU
and MBS capacities are nonnegative. -/
theorem greedyJointCache_isFeasibleBinaryCache {M R F : ℕ} (fileSize : Fin F → ℝ)
    {capRSU : Fin R → ℝ} {capMBS : Fin M → ℝ}
    (hR : ∀ r, 0 ≤ capRSU r) (hM : ∀ m, 0 ≤ capMBS m) (z : CachingJointSpace M R F) :
    IsFeasibleBinaryCache fileSize capRSU capMBS
      (greedyJointCacheRsu fileSize capRSU z) (greedyJointCacheMbs fileSize capMBS z) := by
  rw [isFeasibleBinaryCache_iff]
  refine ⟨fun r f ↦ greedyBinaryCache_binary _ _ _ _,
    fun m f ↦ greedyBinaryCache_binary _ _ _ _, fun r ↦ ?_, fun m ↦ ?_⟩
  · have hr : greedyJointCacheRsu fileSize capRSU z r =
        greedyBinaryCache fileSize (capRSU r) (descendingOrderPerm (z.ofLp.1 r)) :=
      funext (greedyJointCacheRsu_def fileSize capRSU z r)
    rw [hr]; exact greedyBinaryCache_rsu_feasible fileSize (hR r) _
  · have hm : greedyJointCacheMbs fileSize capMBS z m =
        greedyBinaryCache fileSize (capMBS m) (descendingOrderPerm (z.ofLp.2 m)) :=
      funext (greedyJointCacheMbs_def fileSize capMBS z m)
    rw [hm]; exact greedyBinaryCache_mbs_feasible fileSize (hM m) _

/-- Complete single-episode dynamic content caching pipeline combining LSTM residence-time
prediction, SASRec request prediction, RSU popularity, adaptive gradient descent, and greedy
descending binary rounding. -/
def dynamicCachingEpisode {M R V F dRsu dDaily dHid L N K dRec : ℕ}
    (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ)
    (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ) (lstm1 : NeuralNetwork.LstmCell dRsu dDaily)
    (lstm2 : NeuralNetwork.LstmCell (dDaily + dDaily) dHid)
    (lstm3 : NeuralNetwork.LstmCell dRsu dHid) (trajHead : NeuralNetwork.AffineLayer dHid R)
    (zHist : Fin V → Fin L → Fin N → Fin (R + 1)) (zIntra : Fin V → Fin N → Fin (R + 1))
    (εRec : ℝ) (recBlocks : List (SasrecBlock dRec))
    (itemEmbed : Fin (F + 1) → Fin dRec → ℝ) (posEmbed : Fin K → Fin dRec → ℝ)
    (reqHist : Fin V → Fin K → Fin (F + 1)) (queryStep : Fin K)
    (η : ℝ) (chooseBeta : CachingJointSpace M R F → ℝ)
    (z₀ : CachingJointSpace M R F) (numGdSteps : ℕ) :
    (Fin R → Fin F → ℝ) × (Fin R → Fin F → ℝ) × (Fin M → Fin F → ℝ) :=
  let p1 : Fin V → Fin R → ℝ := fun v ↦
    predictResidenceTime rsuEmbed lstm1 lstm2 lstm3 trajHead (zHist v) (zIntra v)
  let p2 : Fin V → Fin F → ℝ := fun v f ↦ sasrecOutputProb itemEmbed
    (sasrecStack εRec recBlocks (sasrecEmbed itemEmbed posEmbed (reqHist v)) queryStep) f
  let pop : Fin R → Fin F → ℝ := rsuContentPopularity p1 p2
  let zStar := dynamicCachingGdIter localMbs τMR τMM τCM fileSize capRSU capMBS
    p2 p1 η chooseBeta z₀ numGdSteps
  (pop, greedyJointCacheRsu fileSize capRSU zStar, greedyJointCacheMbs fileSize capMBS zStar)

theorem dynamicCachingEpisode_def {M R V F dRsu dDaily dHid L N K dRec : ℕ}
    (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ)
    (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ) (lstm1 : NeuralNetwork.LstmCell dRsu dDaily)
    (lstm2 : NeuralNetwork.LstmCell (dDaily + dDaily) dHid)
    (lstm3 : NeuralNetwork.LstmCell dRsu dHid) (trajHead : NeuralNetwork.AffineLayer dHid R)
    (zHist : Fin V → Fin L → Fin N → Fin (R + 1)) (zIntra : Fin V → Fin N → Fin (R + 1))
    (εRec : ℝ) (recBlocks : List (SasrecBlock dRec))
    (itemEmbed : Fin (F + 1) → Fin dRec → ℝ) (posEmbed : Fin K → Fin dRec → ℝ)
    (reqHist : Fin V → Fin K → Fin (F + 1)) (queryStep : Fin K)
    (η : ℝ) (chooseBeta : CachingJointSpace M R F → ℝ)
    (z₀ : CachingJointSpace M R F) (numGdSteps : ℕ) :
    dynamicCachingEpisode localMbs τMR τMM τCM fileSize capRSU capMBS rsuEmbed lstm1 lstm2
        lstm3 trajHead zHist zIntra εRec recBlocks itemEmbed posEmbed reqHist queryStep η
        chooseBeta z₀ numGdSteps =
      let p1 : Fin V → Fin R → ℝ := fun v ↦
        predictResidenceTime rsuEmbed lstm1 lstm2 lstm3 trajHead (zHist v) (zIntra v)
      let p2 : Fin V → Fin F → ℝ := fun v f ↦ sasrecOutputProb itemEmbed
        (sasrecStack εRec recBlocks (sasrecEmbed itemEmbed posEmbed (reqHist v)) queryStep) f
      let zStar := dynamicCachingGdIter localMbs τMR τMM τCM fileSize capRSU capMBS
        p2 p1 η chooseBeta z₀ numGdSteps
      (rsuContentPopularity p1 p2, greedyJointCacheRsu fileSize capRSU zStar,
        greedyJointCacheMbs fileSize capMBS zStar) := by
  unfold dynamicCachingEpisode; rfl

/-- `dynamicCachingEpisode` outputs nonnegative RSU content popularities and a feasible binary
caching placement. -/
theorem dynamicCachingEpisode_sound {M R V F dRsu dDaily dHid L N K dRec : ℕ}
    (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ)
    {capRSU : Fin R → ℝ} {capMBS : Fin M → ℝ} (hR : ∀ r, 0 ≤ capRSU r) (hM : ∀ m, 0 ≤ capMBS m)
    (rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ) (lstm1 : NeuralNetwork.LstmCell dRsu dDaily)
    (lstm2 : NeuralNetwork.LstmCell (dDaily + dDaily) dHid)
    (lstm3 : NeuralNetwork.LstmCell dRsu dHid) (trajHead : NeuralNetwork.AffineLayer dHid R)
    (zHist : Fin V → Fin L → Fin N → Fin (R + 1)) (zIntra : Fin V → Fin N → Fin (R + 1))
    (εRec : ℝ) (recBlocks : List (SasrecBlock dRec))
    (itemEmbed : Fin (F + 1) → Fin dRec → ℝ) (posEmbed : Fin K → Fin dRec → ℝ)
    (reqHist : Fin V → Fin K → Fin (F + 1)) (queryStep : Fin K)
    (η : ℝ) (chooseBeta : CachingJointSpace M R F → ℝ)
    (z₀ : CachingJointSpace M R F) (numGdSteps : ℕ) :
    let out := dynamicCachingEpisode localMbs τMR τMM τCM fileSize capRSU capMBS rsuEmbed
      lstm1 lstm2 lstm3 trajHead zHist zIntra εRec recBlocks itemEmbed posEmbed reqHist queryStep
      η chooseBeta z₀ numGdSteps
    (∀ r f, 0 ≤ out.1 r f) ∧
    IsFeasibleBinaryCache fileSize capRSU capMBS out.2.1 out.2.2 := by
  dsimp only; unfold dynamicCachingEpisode
  refine ⟨fun r f ↦ rsuContentPopularity_nonneg
    (fun v r' ↦ predictResidenceTime_nonneg rsuEmbed lstm1 lstm2 lstm3 trajHead _ _ r')
    (fun v f' ↦ (sasrecOutputProb_mem_Ioo itemEmbed _ f').1.le) r f,
    greedyJointCache_isFeasibleBinaryCache fileSize hR hM _⟩

/-- Non-vacuity witness for greedy descending binary rounding: on items of sizes `[2, 2, 1]`
with capacity `3` and relaxed scores `[10, 5, 1]`, items `0` and `2` are selected. -/
theorem exists_greedyBinaryCache_nontrivial :
    ∃ (fileSize scores : Fin 3 → ℝ) (cap : ℝ),
      (∀ f, 0 < fileSize f) ∧ 0 < cap ∧
      let perm := descendingOrderPerm scores
      let x := greedyBinaryCache fileSize cap perm
      x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 1 ∧ rsuConstraint fileSize cap (WithLp.toLp 2 x) = 0 := by
  let fileSize : Fin 3 → ℝ := ![2, 2, 1]
  let scores : Fin 3 → ℝ := ![10, 5, 1]
  let cap : ℝ := 3
  refine ⟨fileSize, scores, cap, fun f ↦ by fin_cases f <;> norm_num [fileSize],
    by norm_num, ?_⟩
  have hperm : descendingOrderPerm scores = Equiv.refl (Fin 3) := by
    rw [descendingOrderPerm_def]
    refine (Tuple.eq_sortDesc_iff (f := scores).mpr ⟨fun i j hij ↦ ?_, fun i j hij hle ↦ ?_⟩).symm
    · fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [scores]
    · fin_cases i <;> fin_cases j <;> simp_all [scores]
  have h0 : greedyPrefixWeight fileSize cap (Equiv.refl (Fin 3)) 0 = 0 :=
    greedyPrefixWeight_zero fileSize cap _
  have h1 : greedyPrefixWeight fileSize cap (Equiv.refl (Fin 3)) 1 = 2 := by
    rw [greedyPrefixWeight_succ_of_lt fileSize cap _ (by norm_num : 0 < 3), h0]
    norm_num [fileSize, cap]
  have h2 : greedyPrefixWeight fileSize cap (Equiv.refl (Fin 3)) 2 = 2 := by
    rw [greedyPrefixWeight_succ_of_lt fileSize cap _ (by norm_num : 1 < 3), h1]
    norm_num [fileSize, cap]
  have hx0 : greedyBinaryCache fileSize cap (Equiv.refl (Fin 3)) 0 = 1 := by
    rw [greedyBinaryCache_def]; simp [h0, fileSize, cap]; norm_num
  have hx1 : greedyBinaryCache fileSize cap (Equiv.refl (Fin 3)) 1 = 0 := by
    rw [greedyBinaryCache_def]; simp [h1, fileSize, cap]; norm_num
  have hx2 : greedyBinaryCache fileSize cap (Equiv.refl (Fin 3)) 2 = 1 := by
    rw [greedyBinaryCache_def]; simp [h2, fileSize, cap]; norm_num
  rw [hperm]
  refine ⟨hx0, hx1, hx2, ?_⟩
  rw [rsuConstraint_apply, Fin.sum_univ_three]
  change greedyBinaryCache fileSize cap (Equiv.refl (Fin 3)) 0 * fileSize 0 +
      greedyBinaryCache fileSize cap (Equiv.refl (Fin 3)) 1 * fileSize 1 +
      greedyBinaryCache fileSize cap (Equiv.refl (Fin 3)) 2 * fileSize 2 - cap = 0
  rw [hx0, hx1, hx2]; norm_num [fileSize, cap]

end DynamicCachingAlgorithm

end

end

end Papers.arxiv_2305_07584
