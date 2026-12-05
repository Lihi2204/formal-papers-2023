module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel Gibson, Geordie Williamson, Oded
   Yacobi, "4-Strand Burau is Unfaithful Modulo 5", arXiv:2310.02403,
   https://arxiv.org/abs/2310.02403v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joel Gibson, Geordie Williamson, and Oded
Yacobi, "4-strand Burau is unfaithful modulo 5", arXiv:2310.02403 (v1),
https://arxiv.org/abs/2310.02403v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2310_02403/README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Reservoir Sampling, Bucket Invariants, and Trajectory Inclusion Probabilities

Probabilistic algorithms, uniformity theorems, bucket invariants, and inclusion probability
formulas from Sections 4 and 6.2 of Joel Gibson, Geordie Williamson, and Oded Yacobi, *4-strand
Burau is unfaithful modulo 5* (`arXiv:2310.02403v1`), formalized over `PMF`, `Fin`, `Finset`, and
subtypes under standard Lean axioms.

## Main declarations

- **Uniform finite `PMF`**: `uniformFintypePMF`, `uniformFintypePMF_apply`.
- **Single-item reservoir ($k = 1$)**: `reservoirOneFin`, `reservoirOneFin_apply`,
  `reservoirOneFin_eq_uniformOfFintype`, `reservoirOneStream`,
  `reservoirOneStream_apply_of_injective`.
- **Multi-item reservoir ($k \ge 1$, Vitter's Algorithm R)**: `reservoirTupleStep`,
  `reservoirTuple`, `tupleToSubset`, `reservoirSubset`, `reservoirSubset_apply`,
  `reservoirSubset_eq_uniformOfFintype`, `reservoirStreamSubset`, `reservoirStreamSubset_apply`.
- **Full bucket reservoir & inclusion formulas**: `bucketReservoir`,
  `card_eq_min_of_mem_support_bucketReservoir`, `bucketInclusionProb`, `bucketInclusionProb_eq`,
  `toReal_bucketInclusionProb_eq`, `trajectoryBucketReservoir`, `trajectoryInclusionProb`,
  `trajectoryInclusionProb_eq_prod_bucketInclusionProb`, `trajectoryInclusionProb_eq`,
  `toReal_trajectoryInclusionProb_eq`, `trajectoryInclusionProb_sixteen_eq`.
- **Bucket statistic invariant & pseudocode indexing note**: `filteredBucketArrivals`,
  `filteredBucketReservoir`, `mem_filteredBucketReservoir_support_stat`,
  `bucketStepStat_mem_support`, `literalPseudocodeElseStep`, `literalPseudocodeSecondArrival`,
  `literalPseudocodeSecondArrival_eq_pure`, `literalPseudocodeSecondArrival_inclusion_one_ne_half`,
  `literalPseudocodeSecondArrival_ne_bucketReservoir`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.02403v1`):

- **Section 4, $k = 1$ reservoir** (`main.tex`, lines 744–751): `reservoirOneFin`,
  `reservoirOneFin_eq_uniformOfFintype`, `reservoirOneFin_apply`, `reservoirOneStream`,
  `reservoirOneStream_apply_of_injective`.
- **Section 4, $k \ge 1$ reservoir** (`main.tex`, lines 753–763): `reservoirTupleStep`,
  `reservoirTuple`, `reservoirSubset`, `reservoirSubset_eq_uniformOfFintype`,
  `reservoirSubset_apply`, `reservoirStreamSubset`, `reservoirStreamSubset_apply`.
- **Section 4, bucketed search** (`main.tex`, lines 726–729, 766–796): `bucketReservoir`,
  `card_eq_min_of_mem_support_bucketReservoir`, `filteredBucketReservoir`,
  `mem_filteredBucketReservoir_support_stat`, `card_le_of_mem_support_filteredBucketReservoir`,
  `bucketStepStat_mem_support`.
- **Section 6.2, trajectory inclusion** (`main.tex`, lines 935–944, `\eqref{eq:trajectory}`):
  `bucketInclusionProb`, `bucketInclusionProb_eq`, `toReal_bucketInclusionProb_eq`,
  `trajectoryBucketReservoir`, `trajectoryInclusionProb`,
  `trajectoryInclusionProb_eq_prod_bucketInclusionProb`, `trajectoryInclusionProb_eq`,
  `trajectoryInclusionProb_sixteen_eq`.

## Formalization Notes

- **Section 4 displayed pseudocode indexing (`main.tex`, lines 785–786, `arXiv:2310.02403v1`)**:
  In the `\Else` branch (`M ≥ k`), `j` is drawn from `{1, ..., N_m}` before `N_m := N_m + 1` on
  line 791 and tested via strict `j < k` rather than `1`-based `j ≤ k` (or `0`-based
  `j ∈ {0, ..., N_m}` with `j < k`). For `k = 1` on the second arrival (`M = 1`, `N_m = 1`),
  `{1, ..., N_m} = {1}` and `1 < 1` is false, yielding `PMF.pure {0}` and inclusion probability
  `0 ≠ 1 / 2` for the second arrival (`literalPseudocodeSecondArrival_eq_pure`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2310_02403

/-! ### Uniform Probability Mass Function on Finite Nonempty Types -/

section UniformFintype

/-- Uniform probability mass function on a finite nonempty type `α`, assigning mass `(|α|)⁻¹` to
each element. -/
def uniformFintypePMF (α : Type*) [Fintype α] (hα : Nonempty α := by infer_instance) : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero α _ hα))
      (ENNReal.natCast_ne_top _))

/-- Unfolding formula for `ProbabilityTheory.uniformFintypePMF`. -/
lemma uniformFintypePMF_def (α : Type*) [Fintype α] (hα : Nonempty α) :
    uniformFintypePMF α hα = PMF.ofFintype (fun _ ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero α _ hα))
        (ENNReal.natCast_ne_top _)) := rfl

@[simp, grind =]
lemma uniformFintypePMF_apply {α : Type*} [Fintype α] (hα : Nonempty α) (a : α) :
    uniformFintypePMF α hα a = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

@[simp]
lemma support_uniformFintypePMF {α : Type*} [Fintype α] (hα : Nonempty α) :
    (uniformFintypePMF α hα).support = Set.univ := by
  ext a; simp [ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]

/-- Real-valued point mass of `ProbabilityTheory.uniformFintypePMF` at `a : α`. -/
lemma toReal_uniformFintypePMF_apply {α : Type*} [Fintype α] (hα : Nonempty α) (a : α) :
    (uniformFintypePMF α hα a).toReal = (Fintype.card α : ℝ)⁻¹ := by
  rw [uniformFintypePMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

end UniformFintype

/-! ### Single-Item Reservoir Sampling ($k = 1$) -/

section SingleItem

/-- Step-by-step single-item reservoir sampling on `Fin N` (`0 < N`): item `0` is kept initially,
and upon the `(N + 1)`-th arrival `Fin.last N`, a uniform draw `j ∈ Fin (N + 1)` replaces the item
with `Fin.last N` if `j = Fin.last N` and retains `r.castSucc` otherwise. -/
def reservoirOneFin : (N : ℕ) → 0 < N → PMF (Fin N)
  | 0, hN => absurd hN (lt_irrefl 0)
  | 1, _ => PMF.pure 0
  | N + 2, _ =>
    (reservoirOneFin (N + 1) (Nat.succ_pos N)).bind fun r ↦
      (uniformFintypePMF (Fin (N + 2))).bind fun j ↦
        PMF.pure (if j = Fin.last (N + 1) then Fin.last (N + 1) else r.castSucc)

@[simp]
lemma reservoirOneFin_one (h1 : 0 < 1 := Nat.one_pos) : reservoirOneFin 1 h1 = PMF.pure 0 := rfl

/-- Recursive transition formula for `ProbabilityTheory.reservoirOneFin` when `0 < N`. -/
lemma reservoirOneFin_succ (N : ℕ) (hN : 0 < N) (hN1 : 0 < N + 1 := Nat.succ_pos N) :
    reservoirOneFin (N + 1) hN1 = (reservoirOneFin N hN).bind fun r ↦
      (uniformFintypePMF (Fin (N + 1))).bind fun j ↦
        PMF.pure (if j = Fin.last N then Fin.last N else r.castSucc) := by
  rcases N with _ | m; · exact absurd hN (lt_irrefl 0)
  rfl

/-- Single-item reservoir sampling on `Fin N` assigns probability `N⁻¹` to every `i : Fin N`. -/
@[simp, grind =]
theorem reservoirOneFin_apply (N : ℕ) (hN : 0 < N) (i : Fin N) :
    reservoirOneFin N hN i = (N : ℝ≥0∞)⁻¹ := by
  induction N with
  | zero => exact absurd hN (lt_irrefl 0)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [reservoirOneFin_one, Fin.eq_zero i, PMF.pure_apply_self]; simp
    · rw [reservoirOneFin_succ m hm hN, PMF.bind_apply, tsum_fintype]
      refine Fin.lastCases ?_ ?_ i
      · have hinner : ∀ r : Fin m, ((uniformFintypePMF (Fin (m + 1))).bind fun j ↦
            PMF.pure (if j = Fin.last m then Fin.last m else r.castSucc)) (Fin.last m) =
            ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun r ↦ by
          rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (Fin.last m)]
          · simp
          · intro j _ hj; simp [hj, (Fin.castSucc_ne_last r).symm]
          · simp
        simp_rw [hinner, ih hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm.ne')
            (ENNReal.natCast_ne_top m), one_mul]
      · intro i₀; rw [Finset.sum_eq_single i₀]
        · rw [ih hm i₀, PMF.bind_apply, tsum_fintype, Fin.sum_univ_castSucc]
          simp only [uniformFintypePMF_apply, Fintype.card_fin, ↓reduceIte, Fin.castSucc_ne_last,
            PMF.pure_apply_of_ne _ _ (Fin.castSucc_ne_last i₀), PMF.pure_apply_self, mul_zero,
            mul_one, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm.ne')
            (ENNReal.natCast_ne_top m), one_mul]
        · intro r _ hr; rw [PMF.bind_apply, tsum_fintype]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
          by_cases hj : j = Fin.last m <;> simp [hj, Fin.castSucc_ne_last, hr.symm]
        · simp

/-- Single-item reservoir sampling on `Fin N` equals the uniform `PMF` on `Fin N`. -/
theorem reservoirOneFin_eq_uniformOfFintype (N : ℕ) (hN : 0 < N) :
    reservoirOneFin N hN = uniformFintypePMF (Fin N) ⟨⟨0, hN⟩⟩ := by
  ext i; simp [reservoirOneFin_apply, Fintype.card_fin]

@[simp]
lemma support_reservoirOneFin (N : ℕ) (hN : 0 < N) :
    (reservoirOneFin N hN).support = Set.univ := by
  rw [reservoirOneFin_eq_uniformOfFintype, support_uniformFintypePMF]

/-- Pushforward of single-item reservoir sampling along an arrival stream `x : Fin N → X`. -/
def reservoirOneStream {X : Type*} {N : ℕ} (x : Fin N → X) (hN : 0 < N) : PMF X :=
  (reservoirOneFin N hN).map x

/-- Unfolding formula for `ProbabilityTheory.reservoirOneStream`. -/
lemma reservoirOneStream_def {X : Type*} {N : ℕ} (x : Fin N → X) (hN : 0 < N) :
    reservoirOneStream x hN = (reservoirOneFin N hN).map x := rfl

/-- For an injective stream `x : Fin N → X`, single-item reservoir sampling selects each item
`x i` with equal probability `N⁻¹`. -/
theorem reservoirOneStream_apply_of_injective {X : Type*} {N : ℕ} {x : Fin N → X}
    (hx : Function.Injective x) (hN : 0 < N) (i : Fin N) :
    reservoirOneStream x hN (x i) = (N : ℝ≥0∞)⁻¹ := by
  classical
  rw [reservoirOneStream_def, PMF.map_apply, tsum_fintype, Finset.sum_eq_single i]
  · simp [reservoirOneFin_apply]
  · intro j _ hj; have hne : x i ≠ x j := fun h ↦ hj (hx h).symm; simp [hne]
  · simp

/-- `ProbabilityTheory.reservoirOneStream` assigns zero probability outside `Set.range x`. -/
lemma reservoirOneStream_apply_of_notMem_range {X : Type*} {N : ℕ} (x : Fin N → X)
    (hN : 0 < N) {y : X} (hy : y ∉ Set.range x) : reservoirOneStream x hN y = 0 := by
  classical
  rw [reservoirOneStream_def, PMF.map_apply, tsum_fintype]
  exact Finset.sum_eq_zero fun i _ ↦ by have hne : y ≠ x i := fun h ↦ hy ⟨i, h.symm⟩; simp [hne]

end SingleItem

/-! ### Multi-Item Reservoir Sampling ($k \ge 1$, Vitter's Algorithm R) -/

section MultiItem

/-- Single-step update of a `k`-slot injective reservoir tuple `v : Fin k → Fin N` upon the arrival
of `Fin.last N : Fin (N + 1)` using uniform draw `j : Fin (N + 1)`: if `j.val < k`, slot
`⟨j.val, hj⟩` is replaced by `Fin.last N` and other slots cast via `Fin.castSucc`; otherwise all
slots cast via `Fin.castSucc`. -/
def reservoirTupleStep {k N : ℕ} (v : {v : Fin k → Fin N // Function.Injective v})
    (j : Fin (N + 1)) : {w : Fin k → Fin (N + 1) // Function.Injective w} :=
  if hj : j.val < k then
    ⟨fun q ↦ if q = ⟨j.val, hj⟩ then Fin.last N else (v.1 q).castSucc, fun q₁ q₂ hq ↦ by
      by_cases h₁ : q₁ = ⟨j.val, hj⟩ <;> by_cases h₂ : q₂ = ⟨j.val, hj⟩
      · exact h₁.trans h₂.symm
      · simp only [h₁, h₂, ↓reduceIte] at hq; exact absurd hq.symm (Fin.castSucc_ne_last _)
      · simp only [h₁, h₂, ↓reduceIte] at hq; exact absurd hq (Fin.castSucc_ne_last _)
      · simp only [h₁, h₂, ↓reduceIte, Fin.castSucc_inj] at hq; exact v.2 hq⟩
  else ⟨fun q ↦ (v.1 q).castSucc, (Fin.castSucc_injective N).comp v.2⟩

/-- Unfolding formula for `ProbabilityTheory.reservoirTupleStep`. -/
lemma reservoirTupleStep_def {k N : ℕ} (v : {v : Fin k → Fin N // Function.Injective v})
    (j : Fin (N + 1)) : (reservoirTupleStep v j).1 =
      if hj : j.val < k then fun q ↦ if q = ⟨j.val, hj⟩ then Fin.last N else (v.1 q).castSucc
      else fun q ↦ (v.1 q).castSucc := by unfold reservoirTupleStep; split_ifs <;> rfl

lemma reservoirTupleStep_apply_of_lt {k N : ℕ} (v : {v : Fin k → Fin N // Function.Injective v})
    {j : Fin (N + 1)} (hj : j.val < k) (q : Fin k) :
    (reservoirTupleStep v j).1 q =
      if q = ⟨j.val, hj⟩ then Fin.last N else (v.1 q).castSucc := by
  rw [reservoirTupleStep_def]; simp only [hj, ↓reduceDIte]

lemma reservoirTupleStep_apply_of_not_lt {k N : ℕ}
    (v : {v : Fin k → Fin N // Function.Injective v}) {j : Fin (N + 1)} (hj : ¬ j.val < k)
    (q : Fin k) : (reservoirTupleStep v j).1 q = (v.1 q).castSucc := by
  rw [reservoirTupleStep_def]; simp only [hj, ↓reduceDIte]

/-- Multi-item reservoir state distribution (Vitter's Algorithm R) on injective `k`-tuples in
`Fin N` (`0 < k`, `k ≤ N`): initialized at `N = k` via `id` and updated from `N` to `N + 1` by
drawing `j` uniformly from `Fin (N + 1)` and applying `ProbabilityTheory.reservoirTupleStep`. -/
def reservoirTuple (k : ℕ) :
    (N : ℕ) → 0 < k → k ≤ N → PMF {v : Fin k → Fin N // Function.Injective v}
  | 0, hk, hk0 => absurd (lt_of_lt_of_le hk hk0) (lt_irrefl 0)
  | N + 1, hk, hkN1 =>
    if hEq : N + 1 = k then PMF.pure ⟨Fin.cast hEq.symm, (Fin.castOrderIso hEq.symm).injective⟩
    else
      have hkN : k ≤ N := Nat.le_of_lt_succ (lt_of_le_of_ne hkN1 (Ne.symm hEq))
      (reservoirTuple k N hk hkN).bind fun v ↦
        (uniformFintypePMF (Fin (N + 1))).bind fun j ↦ PMF.pure (reservoirTupleStep v j)

@[simp]
lemma reservoirTuple_self (k : ℕ) (hk : 0 < k) (hkk : k ≤ k := le_refl k) :
    reservoirTuple k k hk hkk = PMF.pure ⟨id, Function.injective_id⟩ := by
  rcases k with _ | m; · exact absurd hk (lt_irrefl 0)
  simp [reservoirTuple]

/-- Inductive step (`N → N + 1` for `k ≤ N`) of `ProbabilityTheory.reservoirTuple`. -/
lemma reservoirTuple_succ (k N : ℕ) (hk : 0 < k) (hkN : k ≤ N)
    (hkN1 : k ≤ N + 1 := Nat.le_succ_of_le hkN) :
    reservoirTuple k (N + 1) hk hkN1 = (reservoirTuple k N hk hkN).bind fun v ↦
      (uniformFintypePMF (Fin (N + 1))).bind fun j ↦ PMF.pure (reservoirTupleStep v j) := by
  conv_lhs => unfold reservoirTuple
  have hne : ¬ N + 1 = k := by omega
  simp only [hne, ↓reduceDIte]

/-- Projection of an injective `k`-tuple `v : Fin k → Fin N` to its `k`-element image subset. -/
def tupleToSubset {k N : ℕ} (v : {v : Fin k → Fin N // Function.Injective v}) :
    {s : Finset (Fin N) // s.card = k} :=
  ⟨Finset.univ.image v.1, by rw [Finset.card_image_of_injective _ v.2, Finset.card_fin]⟩

/-- Unfolding formula for `ProbabilityTheory.tupleToSubset`. -/
lemma tupleToSubset_def {k N : ℕ} (v : {v : Fin k → Fin N // Function.Injective v}) :
    tupleToSubset v =
      ⟨Finset.univ.image v.1, by rw [Finset.card_image_of_injective _ v.2, Finset.card_fin]⟩ := rfl

@[simp, grind =]
lemma coe_tupleToSubset {k N : ℕ} (v : {v : Fin k → Fin N // Function.Injective v}) :
    (tupleToSubset v).1 = Finset.univ.image v.1 := rfl

/-- Multi-item reservoir subset distribution on `k`-subsets of `Fin N` (`0 < k`, `k ≤ N`), obtained
by projecting `ProbabilityTheory.reservoirTuple` along `ProbabilityTheory.tupleToSubset`. -/
def reservoirSubset (k N : ℕ) (hk : 0 < k) (hkN : k ≤ N) :
    PMF {s : Finset (Fin N) // s.card = k} :=
  (reservoirTuple k N hk hkN).map tupleToSubset

/-- Unfolding formula for `ProbabilityTheory.reservoirSubset`. -/
lemma reservoirSubset_def (k N : ℕ) (hk : 0 < k) (hkN : k ≤ N) :
    reservoirSubset k N hk hkN = (reservoirTuple k N hk hkN).map tupleToSubset := rfl

private lemma image_reservoirTupleStep_of_not_lt {k N : ℕ}
    (v : {v : Fin k → Fin N // Function.Injective v}) {j : Fin (N + 1)} (hj : ¬ j.val < k) :
    (tupleToSubset (reservoirTupleStep v j)).1 = (tupleToSubset v).1.map Fin.castSuccEmb := by
  ext x; simp only [coe_tupleToSubset, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
    Fin.castSuccEmb_apply, reservoirTupleStep_apply_of_not_lt v hj]; aesop

private lemma image_reservoirTupleStep_of_lt {k N : ℕ}
    (v : {v : Fin k → Fin N // Function.Injective v}) {j : Fin (N + 1)} (hj : j.val < k) :
    (tupleToSubset (reservoirTupleStep v j)).1 =
      insert (Fin.last N) (((tupleToSubset v).1.erase (v.1 ⟨j.val, hj⟩)).map Fin.castSuccEmb) := by
  ext x; simp only [coe_tupleToSubset, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_map, Finset.mem_erase, Fin.castSuccEmb_apply,
    reservoirTupleStep_apply_of_lt v hj]
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, ?_⟩
  · by_cases hqj : q = ⟨j.val, hj⟩
    · simp [← hq, hqj]
    · exact Or.inr ⟨v.1 q, ⟨fun hv ↦ hqj (v.2 hv), q, rfl⟩, by simpa [hqj] using hq⟩
  · rintro (rfl | ⟨a, ⟨hane, q, rfl⟩, rfl⟩)
    · exact ⟨⟨j.val, hj⟩, by simp⟩
    · have hq : q ≠ ⟨j.val, hj⟩ := fun h ↦ hane (congrArg v.1 h); exact ⟨q, by simp [hq]⟩

private lemma last_mem_tupleToSubset_reservoirTupleStep_iff {k N : ℕ}
    (v : {v : Fin k → Fin N // Function.Injective v}) (j : Fin (N + 1)) :
    Fin.last N ∈ (tupleToSubset (reservoirTupleStep v j)).1 ↔ j.val < k := by
  by_cases hj : j.val < k
  · rw [image_reservoirTupleStep_of_lt v hj]; simp [hj]
  · rw [image_reservoirTupleStep_of_not_lt v hj]; simp [hj, Fin.castSucc_ne_last]

private lemma preimage_castSucc_map_eq {N : ℕ} {t : Finset (Fin (N + 1))} (hlast : Fin.last N ∉ t) :
    (t.preimage Fin.castSucc (Fin.castSucc_injective N).injOn).map Fin.castSuccEmb = t := by
  ext x; simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
  refine ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hx ↦ ?_⟩
  cases x using Fin.lastCases; · exact False.elim (hlast hx)
  exact ⟨_, hx, rfl⟩

private lemma card_preimage_castSucc_of_notMem_last {N : ℕ} {t : Finset (Fin (N + 1))}
    (hlast : Fin.last N ∉ t) :
    (t.preimage Fin.castSucc (Fin.castSucc_injective N).injOn).card = t.card := by
  rw [← Finset.card_map Fin.castSuccEmb, preimage_castSucc_map_eq hlast]

private lemma eq_tupleToSubset_step_iff_of_mem_last {k N : ℕ}
    (v : {v : Fin k → Fin N // Function.Injective v})
    {t : {t : Finset (Fin (N + 1)) // t.card = k}} (hlast : Fin.last N ∈ t.1) (j : Fin (N + 1)) :
    t = tupleToSubset (reservoirTupleStep v j) ↔
      ∃ hj : j.val < k, (tupleToSubset v).1.erase (v.1 ⟨j.val, hj⟩) =
        (t.1.erase (Fin.last N)).preimage Fin.castSucc (Fin.castSucc_injective N).injOn := by
  set u := (t.1.erase (Fin.last N)).preimage Fin.castSucc (Fin.castSucc_injective N).injOn
  have hu_map : u.map Fin.castSuccEmb = t.1.erase (Fin.last N) :=
    preimage_castSucc_map_eq (Finset.notMem_erase _ _)
  refine ⟨fun hteq ↦ ?_, fun ⟨hj, herase⟩ ↦ Subtype.ext ?_⟩
  · have hj : j.val < k := (last_mem_tupleToSubset_reservoirTupleStep_iff v j).mp (hteq ▸ hlast)
    refine ⟨hj, Finset.map_injective Fin.castSuccEmb ?_⟩
    have hnot : Fin.last N ∉
        ((tupleToSubset v).1.erase (v.1 ⟨j.val, hj⟩)).map Fin.castSuccEmb := by
      simp [Fin.castSucc_ne_last]
    rw [hu_map, show t.1 = _ from hteq ▸ image_reservoirTupleStep_of_lt v hj,
      Finset.erase_insert hnot]
  · rw [image_reservoirTupleStep_of_lt v hj, herase, hu_map, Finset.insert_erase hlast]

private lemma map_tupleToSubset_reservoirTupleStep_apply {k N : ℕ} (hkN : k ≤ N)
    (v : {v : Fin k → Fin N // Function.Injective v})
    (t : {t : Finset (Fin (N + 1)) // t.card = k}) :
    ((uniformFintypePMF (Fin (N + 1))).map
      (fun j ↦ tupleToSubset (reservoirTupleStep v j))) t =
      if Fin.last N ∈ t.1 then
        if ((t.1.erase (Fin.last N)).preimage Fin.castSucc
            (Fin.castSucc_injective N).injOn) ⊆ (tupleToSubset v).1 then
          ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0
      else if t.1 = (tupleToSubset v).1.map Fin.castSuccEmb then
        ((N + 1 - k : ℕ) : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [uniformFintypePMF_apply, Fintype.card_fin]
  by_cases hlast : Fin.last N ∈ t.1
  · simp only [hlast, ↓reduceIte, eq_tupleToSubset_step_iff_of_mem_last v hlast]
    set u := (t.1.erase (Fin.last N)).preimage Fin.castSucc (Fin.castSucc_injective N).injOn
    have hu_card : u.card = k - 1 := by
      rw [card_preimage_castSucc_of_notMem_last (Finset.notMem_erase _ _),
        Finset.card_erase_of_mem hlast, t.2]
    by_cases hsub : u ⊆ (tupleToSubset v).1
    · simp only [hsub, ↓reduceIte]
      have hdiff_card : ((tupleToSubset v).1 \ u).card = 1 := by
        have hkpos : 0 < k := t.2 ▸ Finset.card_pos.mpr ⟨Fin.last N, hlast⟩
        rw [Finset.card_sdiff_of_subset hsub, (tupleToSubset v).2, hu_card]; omega
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hdiff_card
      obtain ⟨ha_s, ha_not_u⟩ := Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)
      obtain ⟨q₀, hq₀⟩ : ∃ q₀ : Fin k, v.1 q₀ = a := by simpa [coe_tupleToSubset] using ha_s
      let j₀ : Fin (N + 1) := ⟨q₀.val, lt_of_lt_of_le q₀.isLt (Nat.le_succ_of_le hkN)⟩
      have hs_erase : (tupleToSubset v).1.erase a = u := by
        ext x; simp only [Finset.mem_erase]
        exact ⟨fun ⟨hxne, hxs⟩ ↦ by_contra fun hxu ↦ hxne
            (Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_sdiff.mpr ⟨hxs, hxu⟩)),
          fun hxu ↦ ⟨fun hxa ↦ ha_not_u (hxa ▸ hxu), hsub hxu⟩⟩
      rw [Finset.sum_eq_single j₀]
      · have hex : ∃ hj : j₀.val < k, (tupleToSubset v).1.erase (v.1 ⟨j₀.val, hj⟩) = u :=
          ⟨q₀.isLt, by rw [show (⟨j₀.val, q₀.isLt⟩ : Fin k) = q₀ from Fin.ext rfl, hq₀, hs_erase]⟩
        simp only [hex, ↓reduceIte]
      · intro j _ hjne
        have hno : ¬ ∃ hj : j.val < k, (tupleToSubset v).1.erase (v.1 ⟨j.val, hj⟩) = u := by
          rintro ⟨hj, her⟩
          have hv_diff : v.1 ⟨j.val, hj⟩ ∈ (tupleToSubset v).1 \ u :=
            Finset.mem_sdiff.mpr ⟨by simp [coe_tupleToSubset], her ▸ Finset.notMem_erase _ _⟩
          rw [ha_eq, Finset.mem_singleton, ← hq₀] at hv_diff
          exact hjne (Fin.ext (congrArg (Fin.val (n := k)) (v.2 hv_diff)))
        simp only [hno, ↓reduceIte]
      · simp
    · simp only [hsub, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hno : ¬ ∃ hj : j.val < k, (tupleToSubset v).1.erase (v.1 ⟨j.val, hj⟩) = u :=
        fun ⟨_, her⟩ ↦ hsub (her ▸ Finset.erase_subset _ _)
      simp only [hno, ↓reduceIte]
  · simp only [hlast, ↓reduceIte]
    by_cases hmap : t.1 = (tupleToSubset v).1.map Fin.castSuccEmb
    · simp only [hmap, ↓reduceIte]
      have hcond : ∀ j : Fin (N + 1),
          (t = tupleToSubset (reservoirTupleStep v j)) ↔ ¬ j.val < k := fun j ↦
        ⟨fun hteq hj_lt ↦ hlast (hteq ▸
            (last_mem_tupleToSubset_reservoirTupleStep_iff v j).mpr hj_lt),
         fun hj_nlt ↦ Subtype.ext (hmap.trans (image_reservoirTupleStep_of_not_lt v hj_nlt).symm)⟩
      simp_rw [hcond, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1; norm_cast
      have hfilt : Finset.univ.filter (fun j : Fin (N + 1) ↦ ¬ j.val < k) =
          Finset.univ \ Finset.univ.map (Fin.castLEEmb (Nat.le_succ_of_le hkN)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_map, Fin.castLEEmb_apply]
        exact ⟨fun hj ⟨q, hq⟩ ↦ hj (by simp [← hq]), fun hj hlt ↦ hj ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩⟩
      rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    · simp only [hmap, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hneq : t ≠ tupleToSubset (reservoirTupleStep v j) := fun hteq ↦ by
        by_cases hj_lt : j.val < k
        · exact hlast (hteq ▸ (last_mem_tupleToSubset_reservoirTupleStep_iff v j).mpr hj_lt)
        · exact hmap (hteq ▸ image_reservoirTupleStep_of_not_lt v hj_lt)
      simp [hneq]

private lemma ennreal_inv_choose_step (N k : ℕ) (hkN : k ≤ N) :
    ((N.choose k : ℕ) : ℝ≥0∞)⁻¹ * (((N + 1 - k : ℕ) : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹) =
      (((N + 1).choose k : ℕ) : ℝ≥0∞)⁻¹ := by
  apply ENNReal.eq_inv_of_mul_eq_one_left
  have hnat : (N + 1).choose k * (N + 1 - k) = (N + 1) * N.choose k := by
    have h1 := Nat.add_one_mul_choose_eq N (N - k)
    rw [Nat.choose_symm hkN, show N - k + 1 = N + 1 - k by omega,
      Nat.choose_symm (by omega : k ≤ N + 1)] at h1
    exact h1.symm
  have hident : (((N + 1).choose k : ℕ) : ℝ≥0∞) * ((N + 1 - k : ℕ) : ℝ≥0∞) =
      ((N + 1 : ℕ) : ℝ≥0∞) * ((N.choose k : ℕ) : ℝ≥0∞) := by exact_mod_cast hnat
  have hc_ne0 : ((N.choose k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne'
  have hn1_ne0 : ((N + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  rw [show (((N.choose k : ℕ) : ℝ≥0∞)⁻¹ * (((N + 1 - k : ℕ) : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞)⁻¹)) *
      (((N + 1).choose k : ℕ) : ℝ≥0∞) =
    ((((N + 1).choose k : ℕ) : ℝ≥0∞) * ((N + 1 - k : ℕ) : ℝ≥0∞)) *
      (((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((N.choose k : ℕ) : ℝ≥0∞)⁻¹) by ring,
    hident, mul_mul_mul_comm, ENNReal.mul_inv_cancel hn1_ne0 (ENNReal.natCast_ne_top _),
    ENNReal.mul_inv_cancel hc_ne0 (ENNReal.natCast_ne_top _), one_mul]

/-- Every `k`-element subset of `Fin N` (`0 < k`, `k ≤ N`) has equal probability
`((N.choose k : ℕ) : ℝ≥0∞)⁻¹` under Vitter's multi-item reservoir algorithm. -/
@[simp, grind =]
theorem reservoirSubset_apply (k N : ℕ) (hk : 0 < k) (hkN : k ≤ N)
    (s : {s : Finset (Fin N) // s.card = k}) :
    reservoirSubset k N hk hkN s = ((N.choose k : ℕ) : ℝ≥0∞)⁻¹ := by
  induction N with
  | zero => exact absurd (lt_of_lt_of_le hk hkN) (lt_irrefl 0)
  | succ m ih =>
    rcases eq_or_lt_of_le hkN with hEq | hkm1
    · subst hEq; rw [reservoirSubset_def, reservoirTuple_self, PMF.pure_map]
      have hs_univ : s = tupleToSubset ⟨id, Function.injective_id⟩ := Subtype.ext <| by
        have hcard : s.1.card = (Finset.univ : Finset (Fin (m + 1))).card := by
          rw [s.2, Finset.card_univ, Fintype.card_fin]
        rw [Finset.eq_univ_of_card s.1 hcard, coe_tupleToSubset, Finset.image_id]
      rw [hs_univ, PMF.pure_apply_self, Nat.choose_self]; simp
    · have hkm : k ≤ m := Nat.le_of_lt_succ hkm1
      have hstep : reservoirSubset k (m + 1) hk hkN =
          (reservoirTuple k m hk hkm).bind fun v ↦ (uniformFintypePMF (Fin (m + 1))).map
            (fun j ↦ tupleToSubset (reservoirTupleStep v j)) := by
        rw [reservoirSubset_def, reservoirTuple_succ k m hk hkm hkN, PMF.map_bind]
        congr 1; ext v; rw [PMF.map_bind]; simp only [PMF.pure_map]; rfl
      let g : {u : Finset (Fin m) // u.card = k} → ℝ≥0∞ := fun w ↦
        if Fin.last m ∈ s.1 then
          if ((s.1.erase (Fin.last m)).preimage Fin.castSucc
              (Fin.castSucc_injective m).injOn) ⊆ w.1 then ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0
        else if s.1 = w.1.map Fin.castSuccEmb then
          ((m + 1 - k : ℕ) : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0
      have hfactor : reservoirSubset k (m + 1) hk hkN s =
          ∑ w : {u : Finset (Fin m) // u.card = k}, reservoirSubset k m hk hkm w * g w := by
        classical
        rw [hstep, PMF.bind_apply, tsum_fintype]
        simp_rw [map_tupleToSubset_reservoirTupleStep_apply hkm _ s]
        change (∑ v : {v : Fin k → Fin m // Function.Injective v},
          reservoirTuple k m hk hkm v * g (tupleToSubset v)) = _
        rw [← Finset.sum_fiberwise_of_maps_to (g := tupleToSubset)
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hgw : (∑ v ∈ Finset.univ.filter (fun v ↦ tupleToSubset v = w),
            reservoirTuple k m hk hkm v * g (tupleToSubset v)) =
            (∑ v ∈ Finset.univ.filter (fun v ↦ tupleToSubset v = w),
              reservoirTuple k m hk hkm v) * g w := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
        rw [hgw, reservoirSubset_def, PMF.map_apply, tsum_fintype, Finset.sum_filter]
        congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hvw : tupleToSubset v = w
        · simp [hvw]
        · simp [hvw, Ne.symm hvw]
      rw [hfactor]; simp_rw [ih hkm, ← Finset.mul_sum]
      suffices hsum : (∑ w : {u : Finset (Fin m) // u.card = k}, g w) =
          ((m + 1 - k : ℕ) : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ by
        rw [hsum]; exact ennreal_inv_choose_step m k hkm
      by_cases hlast : Fin.last m ∈ s.1
      · simp only [g, hlast, ↓reduceIte]
        set u := (s.1.erase (Fin.last m)).preimage Fin.castSucc (Fin.castSucc_injective m).injOn
        have hu_card : u.card = k - 1 := by
          rw [card_preimage_castSucc_of_notMem_last (Finset.notMem_erase _ _),
            Finset.card_erase_of_mem hlast, s.2]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; norm_cast
        have hbij : (Finset.univ.filter
            (fun w : {w : Finset (Fin m) // w.card = k} ↦ u ⊆ w.1)).card =
            (((Finset.univ : Finset (Fin m)).powersetCard k).filter (u ⊆ ·)).card :=
          Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ by simp_all [w.2])
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun b hb ↦ ⟨⟨b, (Finset.mem_powersetCard_univ.mp (Finset.mem_filter.mp hb).1)⟩,
              by simp [(Finset.mem_filter.mp hb).2], rfl⟩)
        rw [hbij, Finset.card_filter_powersetCard_subset u Finset.univ k (Finset.subset_univ u)
          (by omega), Finset.card_univ, Fintype.card_fin, hu_card,
          show k - (k - 1) = 1 by omega, show m - (k - 1) = m + 1 - k by omega,
          Nat.choose_one_right]
      · simp only [g, hlast, ↓reduceIte]
        let u₀ : Finset (Fin m) := s.1.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
        have hu₀_map : u₀.map Fin.castSuccEmb = s.1 := preimage_castSucc_map_eq hlast
        have hu₀_card : u₀.card = k := (card_preimage_castSucc_of_notMem_last hlast).trans s.2
        rw [Finset.sum_eq_single ⟨u₀, hu₀_card⟩]
        · simp [hu₀_map]
        · intro w _ hw
          have hne : s.1 ≠ w.1.map Fin.castSuccEmb := fun heq ↦ hw <| Subtype.ext <|
            Finset.map_injective Fin.castSuccEmb (hu₀_map.trans heq).symm
          simp [hne]
        · simp

/-- Existence of a `k`-element subset of `Fin N` whenever `k ≤ N`. -/
lemma nonempty_card_finset_fin {k N : ℕ} (hkN : k ≤ N) :
    Nonempty {s : Finset (Fin N) // s.card = k} := by
  obtain ⟨s, hs⟩ := (Finset.powersetCard_nonempty (n := k)
    (s := (Finset.univ : Finset (Fin N)))).mpr (by simpa using hkN)
  exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩⟩

/-- Vitter's uniformity theorem: `ProbabilityTheory.reservoirSubset k N hk hkN` equals the uniform
distribution on `{s : Finset (Fin N) // s.card = k}`. -/
theorem reservoirSubset_eq_uniformOfFintype (k N : ℕ) (hk : 0 < k) (hkN : k ≤ N) :
    reservoirSubset k N hk hkN =
      uniformFintypePMF {s : Finset (Fin N) // s.card = k} (nonempty_card_finset_fin hkN) := by
  ext s; simp [reservoirSubset_apply, Fintype.card_finset_len, Fintype.card_fin]

/-- Pushforward of `ProbabilityTheory.reservoirSubset` along an injective stream `x : Fin N → X`
to a probability mass function on `Finset X`. -/
def reservoirStreamSubset {X : Type*} {N : ℕ} (x : Fin N → X) (hx : Function.Injective x)
    (k : ℕ) (hk : 0 < k) (hkN : k ≤ N) : PMF (Finset X) :=
  (reservoirSubset k N hk hkN).map fun s ↦ s.1.map ⟨x, hx⟩

/-- Unfolding formula for `ProbabilityTheory.reservoirStreamSubset`. -/
lemma reservoirStreamSubset_def {X : Type*} {N : ℕ} (x : Fin N → X)
    (hx : Function.Injective x) (k : ℕ) (hk : 0 < k) (hkN : k ≤ N) :
    reservoirStreamSubset x hx k hk hkN =
      (reservoirSubset k N hk hkN).map fun s ↦ s.1.map ⟨x, hx⟩ := rfl

/-- Stream uniformity for Vitter's Algorithm R: for an injective stream `x : Fin N → X` and any
`k`-subset `s : Finset X` contained in `Set.range x`, `ProbabilityTheory.reservoirStreamSubset`
assigns `s` probability `((N.choose k : ℕ) : ℝ≥0∞)⁻¹`. -/
theorem reservoirStreamSubset_apply {X : Type*} {N : ℕ} {x : Fin N → X}
    (hx : Function.Injective x) (k : ℕ) (hk : 0 < k) (hkN : k ≤ N) {s : Finset X}
    (hs_range : (s : Set X) ⊆ Set.range x) (hs_card : s.card = k) :
    reservoirStreamSubset x hx k hk hkN s = ((N.choose k : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [reservoirStreamSubset_def, PMF.map_apply, tsum_fintype]
  let u₀ : Finset (Fin N) := s.preimage x hx.injOn
  have hu₀_map : u₀.map ⟨x, hx⟩ = s := by
    rw [Finset.map_eq_image]; exact (Finset.image_preimage x s hx.injOn).trans
      (Finset.filter_eq_self.mpr fun y hy ↦ hs_range hy)
  have hu₀_card : u₀.card = k := by rw [← Finset.card_map ⟨x, hx⟩, hu₀_map, hs_card]
  rw [Finset.sum_eq_single ⟨u₀, hu₀_card⟩]
  · simp [hu₀_map, reservoirSubset_apply]
  · intro w _ hw
    have hne : s ≠ w.1.map ⟨x, hx⟩ := fun heq ↦ hw <| Subtype.ext <|
      Finset.map_injective ⟨x, hx⟩ (hu₀_map.trans heq).symm
    simp [hne]
  · simp

/-- `ProbabilityTheory.reservoirStreamSubset` assigns probability `0` when `s.card ≠ k`. -/
lemma reservoirStreamSubset_apply_of_card_ne {X : Type*} {N : ℕ} {x : Fin N → X}
    (hx : Function.Injective x) (k : ℕ) (hk : 0 < k) (hkN : k ≤ N) {s : Finset X}
    (hs : s.card ≠ k) : reservoirStreamSubset x hx k hk hkN s = 0 := by
  classical
  rw [reservoirStreamSubset_def, PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have hne : s ≠ w.1.map ⟨x, hx⟩ := fun heq ↦ hs (heq ▸ (Finset.card_map ⟨x, hx⟩).trans w.2)
  simp [hne]

end MultiItem

/-! ### Full Bucket Reservoir & Marginal and Trajectory Inclusion Probabilities -/

section BucketAndTrajectory

/-- Full bucket reservoir distribution of capacity `k > 0` after `N > 0` candidate arrivals:
retains all `N` elements when `N < k` (`N`-item reservoir on `Fin N`), and runs Vitter's `k`-item
reservoir sampling when `k ≤ N`. -/
def bucketReservoir (k N : ℕ) (hk : 0 < k) (hN : 0 < N) : PMF (Finset (Fin N)) :=
  if hkN : k ≤ N then (reservoirSubset k N hk hkN).map Subtype.val
  else (reservoirSubset N N hN (le_refl N)).map Subtype.val

/-- Unfolding formula for `ProbabilityTheory.bucketReservoir`. -/
lemma bucketReservoir_def (k N : ℕ) (hk : 0 < k) (hN : 0 < N) :
    bucketReservoir k N hk hN = if hkN : k ≤ N then (reservoirSubset k N hk hkN).map Subtype.val
      else (reservoirSubset N N hN (le_refl N)).map Subtype.val := rfl

lemma bucketReservoir_of_lt {k N : ℕ} (hk : 0 < k) (hN : 0 < N) (hNk : N < k) :
    bucketReservoir k N hk hN = PMF.pure Finset.univ := by
  have hnot : ¬ k ≤ N := not_le_of_gt hNk
  rw [bucketReservoir_def]; simp only [hnot, ↓reduceDIte]
  rw [reservoirSubset_def, reservoirTuple_self, PMF.pure_map, PMF.pure_map]
  simp [coe_tupleToSubset]

lemma bucketReservoir_of_le {k N : ℕ} (hk : 0 < k) (hN : 0 < N) (hkN : k ≤ N) :
    bucketReservoir k N hk hN = (reservoirSubset k N hk hkN).map Subtype.val := by
  rw [bucketReservoir_def]; simp only [hkN, ↓reduceDIte]

/-- Every subset in the support of `bucketReservoir k N hk hN` has cardinality `min k N`. -/
theorem card_eq_min_of_mem_support_bucketReservoir {k N : ℕ} (hk : 0 < k) (hN : 0 < N)
    {s : Finset (Fin N)} (hs : s ∈ (bucketReservoir k N hk hN).support) : s.card = min k N := by
  by_cases hkN : k ≤ N
  · rw [bucketReservoir_of_le hk hN hkN, PMF.mem_support_map_iff] at hs
    rcases hs with ⟨t, _, rfl⟩; rw [t.2, Nat.min_eq_left hkN]
  · rw [bucketReservoir_of_lt hk hN (lt_of_not_ge hkN), PMF.mem_support_pure_iff] at hs
    rw [hs, Finset.card_univ, Fintype.card_fin, Nat.min_eq_right (lt_of_not_ge hkN).le]

/-- Probability that `i : Fin N` belongs to a random subset from `bucketReservoir k N hk hN`. -/
def bucketInclusionProb (k N : ℕ) (hk : 0 < k) (hN : 0 < N) (i : Fin N) : ℝ≥0∞ :=
  ∑' s : Finset (Fin N), if i ∈ s then bucketReservoir k N hk hN s else 0

/-- Unfolding formula for `ProbabilityTheory.bucketInclusionProb`. -/
lemma bucketInclusionProb_def (k N : ℕ) (hk : 0 < k) (hN : 0 < N) (i : Fin N) :
    bucketInclusionProb k N hk hN i =
      ∑' s : Finset (Fin N), if i ∈ s then bucketReservoir k N hk hN s else 0 := rfl

/-- `ProbabilityTheory.bucketInclusionProb` coincides with `PMF.toOuterMeasure` of `{s | i ∈ s}`. -/
lemma bucketInclusionProb_eq_toOuterMeasure (k N : ℕ) (hk : 0 < k) (hN : 0 < N) (i : Fin N) :
    bucketInclusionProb k N hk hN i =
      (bucketReservoir k N hk hN).toOuterMeasure {s : Finset (Fin N) | i ∈ s} := by
  rw [bucketInclusionProb_def, PMF.toOuterMeasure_apply]
  exact tsum_congr fun s ↦ by by_cases hi : i ∈ s <;> simp [hi]

/-- Marginal inclusion probability formula: `bucketInclusionProb k N hk hN i = k / max N k`. -/
@[simp, grind =]
theorem bucketInclusionProb_eq (k N : ℕ) (hk : 0 < k) (hN : 0 < N) (i : Fin N) :
    bucketInclusionProb k N hk hN i = (k : ℝ≥0∞) / (max N k : ℝ≥0∞) := by
  rw [bucketInclusionProb_def, tsum_fintype]
  by_cases hkN : k ≤ N
  · rw [bucketReservoir_of_le hk hN hkN, max_eq_left (Nat.cast_le.mpr hkN)]
    have hmap : ∀ s : Finset (Fin N), ((reservoirSubset k N hk hkN).map Subtype.val) s =
        if s.card = k then ((N.choose k : ℕ) : ℝ≥0∞)⁻¹ else 0 := fun s ↦ by
      rw [PMF.map_apply, tsum_fintype]
      by_cases hsc : s.card = k
      · simp only [hsc, ↓reduceIte]; rw [Finset.sum_eq_single ⟨s, hsc⟩]
        · simp [reservoirSubset_apply]
        · intro t _ ht; have hne : s ≠ t.1 := fun h ↦ ht (Subtype.ext h.symm); simp [hne]
        · simp
      · simp only [hsc, ↓reduceIte]
        exact Finset.sum_eq_zero fun t _ ↦ by
          have hne : s ≠ t.1 := fun h ↦ hsc (h ▸ t.2); simp [hne]
    have hite : ∀ s : Finset (Fin N),
        (if i ∈ s then if s.card = k then ((N.choose k : ℕ) : ℝ≥0∞)⁻¹ else 0 else 0) =
          if s ∈ ((Finset.univ : Finset (Fin N)).powersetCard k).filter ({i} ⊆ ·) then
            ((N.choose k : ℕ) : ℝ≥0∞)⁻¹ else 0 := fun s ↦ by
      simp only [Finset.mem_filter, Finset.mem_powersetCard_univ, Finset.singleton_subset_iff]
      by_cases hi : i ∈ s <;> by_cases hc : s.card = k <;> simp [hi, hc]
    simp_rw [hmap, hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, Finset.card_filter_powersetCard_subset {i} Finset.univ k
        (Finset.subset_univ _) (by rw [Finset.card_singleton]; exact Nat.succ_le_of_lt hk),
      Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
    have hident_enn : ((N : ℕ) : ℝ≥0∞) * (((N - 1).choose (k - 1) : ℕ) : ℝ≥0∞) =
        ((N.choose k : ℕ) : ℝ≥0∞) * (k : ℝ≥0∞) := by
      exact_mod_cast (by simpa [Nat.sub_add_cancel hN, Nat.sub_add_cancel hk] using
        Nat.add_one_mul_choose_eq (N - 1) (k - 1) : N * (N - 1).choose (k - 1) = N.choose k * k)
    have hN_ne0 : ((N : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hc_ne0 : ((N.choose k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne'
    apply (ENNReal.mul_right_inj hN_ne0 (ENNReal.natCast_ne_top N)).mp
    rw [← mul_assoc, hident_enn, mul_right_comm,
      ENNReal.mul_inv_cancel hc_ne0 (ENNReal.natCast_ne_top _), one_mul,
      ENNReal.mul_div_cancel hN_ne0 (ENNReal.natCast_ne_top N)]
  · have hNk : N < k := lt_of_not_ge hkN
    rw [bucketReservoir_of_lt hk hN hNk, max_eq_right (Nat.cast_le.mpr hNk.le),
      Finset.sum_eq_single Finset.univ]
    · simp only [Finset.mem_univ, ↓reduceIte, PMF.pure_apply_self]
      exact (ENNReal.div_self (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k)).symm
    · intro s _ hs; simp [PMF.pure_apply_of_ne _ _ hs]
    · simp

/-- Real-valued marginal inclusion probability formula:
`(bucketInclusionProb k N hk hN i).toReal = (k : ℝ) / (max N k : ℝ)`. -/
theorem toReal_bucketInclusionProb_eq (k N : ℕ) (hk : 0 < k) (hN : 0 < N) (i : Fin N) :
    (bucketInclusionProb k N hk hN i).toReal = (k : ℝ) / (max N k : ℝ) := by
  rcases le_total N k with hNk | hkN
  · rw [bucketInclusionProb_eq, max_eq_right (Nat.cast_le.mpr hNk),
      max_eq_right (Nat.cast_le.mpr hNk), ENNReal.toReal_div, ENNReal.toReal_natCast]
  · rw [bucketInclusionProb_eq, max_eq_left (Nat.cast_le.mpr hkN),
      max_eq_left (Nat.cast_le.mpr hkN), ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Independent product distribution of `L` bucket reservoirs of capacity `k > 0` with positive
arrival counts `r : Fin L → ℕ`, defined inductively over `L`. -/
def trajectoryBucketReservoir (k : ℕ) (hk : 0 < k) :
    {L : ℕ} → (r : Fin L → ℕ) → (∀ t, 0 < r t) → PMF (∀ t : Fin L, Finset (Fin (r t)))
  | 0, _, _ => PMF.pure fun t ↦ t.elim0
  | _ + 1, r, hr => (bucketReservoir k (r 0) hk (hr 0)).bind fun s₀ ↦
      (trajectoryBucketReservoir k hk (fun t ↦ r t.succ) (fun t ↦ hr t.succ)).map (Fin.cons s₀)

@[simp]
lemma trajectoryBucketReservoir_zero (k : ℕ) (hk : 0 < k) (r : Fin 0 → ℕ) (hr : ∀ t, 0 < r t) :
    trajectoryBucketReservoir k hk r hr = PMF.pure (fun t ↦ t.elim0) := rfl

lemma trajectoryBucketReservoir_succ (k : ℕ) (hk : 0 < k) {L : ℕ}
    (r : Fin (L + 1) → ℕ) (hr : ∀ t, 0 < r t) :
    trajectoryBucketReservoir k hk r hr = (bucketReservoir k (r 0) hk (hr 0)).bind fun s₀ ↦
      (trajectoryBucketReservoir k hk (fun t ↦ r t.succ) (fun t ↦ hr t.succ)).map (Fin.cons s₀) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.trajectoryBucketReservoir` as the product of the
coordinate bucket reservoir probabilities. -/
@[simp, grind =]
theorem trajectoryBucketReservoir_apply (k : ℕ) (hk : 0 < k) {L : ℕ}
    (r : Fin L → ℕ) (hr : ∀ t, 0 < r t) (S : ∀ t : Fin L, Finset (Fin (r t))) :
    trajectoryBucketReservoir k hk r hr S =
      ∏ t : Fin L, bucketReservoir k (r t) hk (hr t) (S t) := by
  induction L with
  | zero =>
    rw [trajectoryBucketReservoir_zero, Subsingleton.elim S (fun t ↦ t.elim0),
      PMF.pure_apply_self]; simp
  | succ L ih =>
    classical
    rw [trajectoryBucketReservoir_succ, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (S 0)]
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun (t : Fin L) ↦ S t.succ)]
      · have hcons : Fin.cons (S 0) (fun (t : Fin L) ↦ S t.succ) = S := Fin.cons_self_tail S
        simp only [hcons, ↓reduceIte, ih, Fin.prod_univ_succ]
      · intro S' _ hS'
        have hne : S ≠ Fin.cons (S 0) S' := fun h ↦ hS' (funext fun t ↦ by rw [h]; rfl)
        simp [hne]
      · simp
    · intro s₀ _ hs₀; rw [PMF.map_apply, tsum_fintype]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun S' _ ↦ ?_)
      have hne : S ≠ Fin.cons s₀ S' := fun h ↦ hs₀ <| by
        have h0 : S 0 = Fin.cons (α := fun i ↦ Finset (Fin (r i))) s₀ S' 0 := by rw [h]
        simpa using h0.symm
      simp [hne]
    · simp

/-- Probability that a target trajectory `β : ∀ t : Fin L, Fin (r t)` is retained across all `L`
buckets under `ProbabilityTheory.trajectoryBucketReservoir`. -/
def trajectoryInclusionProb (k : ℕ) (hk : 0 < k) {L : ℕ}
    (r : Fin L → ℕ) (hr : ∀ t, 0 < r t) (β : ∀ t : Fin L, Fin (r t)) : ℝ≥0∞ :=
  (trajectoryBucketReservoir k hk r hr).toOuterMeasure {S | ∀ t, β t ∈ S t}

/-- Unfolding formula for `ProbabilityTheory.trajectoryInclusionProb`. -/
lemma trajectoryInclusionProb_def (k : ℕ) (hk : 0 < k) {L : ℕ}
    (r : Fin L → ℕ) (hr : ∀ t, 0 < r t) (β : ∀ t : Fin L, Fin (r t)) :
    trajectoryInclusionProb k hk r hr β =
      (trajectoryBucketReservoir k hk r hr).toOuterMeasure {S | ∀ t, β t ∈ S t} := rfl

lemma trajectoryInclusionProb_eq_tsum (k : ℕ) (hk : 0 < k) {L : ℕ}
    (r : Fin L → ℕ) (hr : ∀ t, 0 < r t) (β : ∀ t : Fin L, Fin (r t)) :
    trajectoryInclusionProb k hk r hr β = ∑' S : (∀ t : Fin L, Finset (Fin (r t))),
      if (∀ t, β t ∈ S t) then trajectoryBucketReservoir k hk r hr S else 0 := by
  classical
  rw [trajectoryInclusionProb_def, PMF.toOuterMeasure_apply]
  exact tsum_congr fun S ↦ by by_cases h : ∀ t, β t ∈ S t <;> simp [h]

/-- Factorization of `ProbabilityTheory.trajectoryInclusionProb` into the product of marginal
bucket inclusion probabilities along `β`. -/
theorem trajectoryInclusionProb_eq_prod_bucketInclusionProb (k : ℕ) (hk : 0 < k) {L : ℕ}
    (r : Fin L → ℕ) (hr : ∀ t, 0 < r t) (β : ∀ t : Fin L, Fin (r t)) :
    trajectoryInclusionProb k hk r hr β =
      ∏ t : Fin L, bucketInclusionProb k (r t) hk (hr t) (β t) := by
  classical
  rw [trajectoryInclusionProb_eq_tsum, tsum_fintype]
  have hprod_ite : ∀ S : (∀ t : Fin L, Finset (Fin (r t))),
      (if (∀ t, β t ∈ S t) then ∏ t : Fin L, bucketReservoir k (r t) hk (hr t) (S t) else 0) =
        ∏ t : Fin L, (if β t ∈ S t then bucketReservoir k (r t) hk (hr t) (S t) else 0) :=
    fun S ↦ by
      split_ifs with hS
      · exact Finset.prod_congr rfl fun t _ ↦ by simp only [hS t, ↓reduceIte]
      · push Not at hS; obtain ⟨t₀, ht₀⟩ := hS
        exact (Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])).symm
  simp_rw [trajectoryBucketReservoir_apply, hprod_ite]
  rw [← Fintype.prod_sum (fun t (s : Finset (Fin (r t))) ↦
    if β t ∈ s then bucketReservoir k (r t) hk (hr t) s else 0)]
  exact Finset.prod_congr rfl fun t _ ↦ by rw [bucketInclusionProb_def, tsum_fintype]

/-- Trajectory inclusion probability formula:
`trajectoryInclusionProb k hk r hr β = ∏ t : Fin L, k / max (r t) k`. -/
@[simp, grind =]
theorem trajectoryInclusionProb_eq (k : ℕ) (hk : 0 < k) {L : ℕ}
    (r : Fin L → ℕ) (hr : ∀ t, 0 < r t) (β : ∀ t : Fin L, Fin (r t)) :
    trajectoryInclusionProb k hk r hr β = ∏ t : Fin L, (k : ℝ≥0∞) / (max (r t) k : ℝ≥0∞) := by
  rw [trajectoryInclusionProb_eq_prod_bucketInclusionProb]; simp only [bucketInclusionProb_eq]

/-- Real-valued trajectory inclusion probability formula:
`(trajectoryInclusionProb k hk r hr β).toReal = ∏ t : Fin L, (k : ℝ) / (max (r t) k : ℝ)`. -/
theorem toReal_trajectoryInclusionProb_eq (k : ℕ) (hk : 0 < k) {L : ℕ}
    (r : Fin L → ℕ) (hr : ∀ t, 0 < r t) (β : ∀ t : Fin L, Fin (r t)) :
    (trajectoryInclusionProb k hk r hr β).toReal = ∏ t : Fin L, (k : ℝ) / (max (r t) k : ℝ) := by
  rw [trajectoryInclusionProb_eq_prod_bucketInclusionProb, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun t _ ↦ toReal_bucketInclusionProb_eq k (r t) hk (hr t) (β t)

/-- Specialization of `trajectoryInclusionProb_eq` at trajectory length `L = 16`. -/
theorem trajectoryInclusionProb_sixteen_eq (k : ℕ) (hk : 0 < k)
    (r : Fin 16 → ℕ) (hr : ∀ t, 0 < r t) (β : ∀ t : Fin 16, Fin (r t)) :
    trajectoryInclusionProb k hk r hr β = ∏ t : Fin 16, (k : ℝ≥0∞) / (max (r t) k : ℝ≥0∞) :=
  trajectoryInclusionProb_eq k hk r hr β

/-- Real-valued specialization of `toReal_trajectoryInclusionProb_eq` at length `L = 16`. -/
theorem toReal_trajectoryInclusionProb_sixteen_eq (k : ℕ) (hk : 0 < k)
    (r : Fin 16 → ℕ) (hr : ∀ t, 0 < r t) (β : ∀ t : Fin 16, Fin (r t)) :
    (trajectoryInclusionProb k hk r hr β).toReal = ∏ t : Fin 16, (k : ℝ) / (max (r t) k : ℝ) :=
  toReal_trajectoryInclusionProb_eq k hk r hr β

end BucketAndTrajectory

/-! ### Bucket Statistic Invariant and Pseudocode Indexing Note -/

section BucketInvariantAndPseudocode

/-- Sublist of candidate elements routed to bucket `(ℓ, m)` by length statistic `lenStat` and
projective-length statistic `projStat`. -/
def filteredBucketArrivals {α : Type*} (lenStat projStat : α → ℕ) (ℓ m : ℕ) (cands : List α) :
    List α := cands.filter fun x ↦ decide (lenStat x = ℓ ∧ projStat x = m)

/-- Unfolding formula for `ProbabilityTheory.filteredBucketArrivals`. -/
lemma filteredBucketArrivals_def {α : Type*} (lenStat projStat : α → ℕ) (ℓ m : ℕ)
    (cands : List α) : filteredBucketArrivals lenStat projStat ℓ m cands =
      cands.filter (fun x ↦ decide (lenStat x = ℓ ∧ projStat x = m)) := rfl

@[simp, grind =]
lemma mem_filteredBucketArrivals_iff {α : Type*} (lenStat projStat : α → ℕ) (ℓ m : ℕ)
    (cands : List α) (x : α) : x ∈ filteredBucketArrivals lenStat projStat ℓ m cands ↔
      x ∈ cands ∧ (lenStat x = ℓ ∧ projStat x = m) := by simp [filteredBucketArrivals_def]

/-- Reservoir distribution on `Finset α` for bucket `(ℓ, m)` of capacity `k > 0` formed from an
arrival list `cands : List α` filtered by `lenStat x = ℓ ∧ projStat x = m`. -/
def filteredBucketReservoir {α : Type*} (lenStat projStat : α → ℕ) (k : ℕ) (hk : 0 < k)
    (ℓ m : ℕ) (cands : List α) : PMF (Finset α) :=
  let arr := filteredBucketArrivals lenStat projStat ℓ m cands
  if hL : 0 < arr.length then
    (bucketReservoir k arr.length hk hL).map fun s ↦ by
      classical exact s.image fun i : Fin arr.length ↦ arr[i]
  else PMF.pure ∅

/-- Unfolding formula for `ProbabilityTheory.filteredBucketReservoir`. -/
lemma filteredBucketReservoir_def {α : Type*} [DecidableEq α] (lenStat projStat : α → ℕ)
    (k : ℕ) (hk : 0 < k) (ℓ m : ℕ) (cands : List α) :
    filteredBucketReservoir lenStat projStat k hk ℓ m cands =
      let arr := filteredBucketArrivals lenStat projStat ℓ m cands
      if hL : 0 < arr.length then
        (bucketReservoir k arr.length hk hL).map fun s ↦ s.image fun i : Fin arr.length ↦ arr[i]
      else PMF.pure ∅ := by
  unfold filteredBucketReservoir; dsimp only; split_ifs with hL
  · congr 1; ext s x; simp [Finset.mem_image]
  · rfl

/-- Bucket statistic invariant: every element `x` in any subset `s` in the support of
`ProbabilityTheory.filteredBucketReservoir` for bucket `(ℓ, m)` satisfies
`lenStat x = ℓ ∧ projStat x = m`. -/
theorem mem_filteredBucketReservoir_support_stat {α : Type*} (lenStat projStat : α → ℕ)
    (k : ℕ) (hk : 0 < k) (ℓ m : ℕ) (cands : List α) {s : Finset α}
    (hs : s ∈ (filteredBucketReservoir lenStat projStat k hk ℓ m cands).support)
    {x : α} (hx : x ∈ s) : lenStat x = ℓ ∧ projStat x = m := by
  classical
  rw [filteredBucketReservoir_def] at hs; dsimp only at hs; split_ifs at hs with hL
  · rw [PMF.mem_support_map_iff] at hs; rcases hs with ⟨u, _, rfl⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ((mem_filteredBucketArrivals_iff lenStat projStat ℓ m cands _).mp (List.getElem_mem _)).2
  · rw [PMF.mem_support_pure_iff] at hs; subst hs; exact absurd hx (Finset.notMem_empty x)

/-- Every subset in the support of `ProbabilityTheory.filteredBucketReservoir` has cardinality at
most `k`. -/
theorem card_le_of_mem_support_filteredBucketReservoir {α : Type*} (lenStat projStat : α → ℕ)
    (k : ℕ) (hk : 0 < k) (ℓ m : ℕ) (cands : List α) {s : Finset α}
    (hs : s ∈ (filteredBucketReservoir lenStat projStat k hk ℓ m cands).support) : s.card ≤ k := by
  classical
  rw [filteredBucketReservoir_def] at hs; dsimp only at hs; split_ifs at hs with hL
  · rw [PMF.mem_support_map_iff] at hs; rcases hs with ⟨u, hu, rfl⟩
    exact Finset.card_image_le.trans
      ((card_eq_min_of_mem_support_bucketReservoir hk hL hu).le.trans (Nat.min_le_left k _))
  · rw [PMF.mem_support_pure_iff] at hs; subst hs; exact Nat.zero_le k

/-- Single-step bucket statistic preservation on `PMF (Finset α)` under candidate routing. -/
theorem bucketStepStat_mem_support {α : Type*} [DecidableEq α] (lenStat projStat : α → ℕ)
    (ℓ m : ℕ) (B : PMF (Finset α)) (hB : ∀ s ∈ B.support, ∀ x ∈ s, lenStat x = ℓ ∧ projStat x = m)
    (c : α) (step : Finset α → PMF (Finset α))
    (hstep : ∀ s t, t ∈ (step s).support → t ⊆ insert c s) {t : Finset α}
    (ht : t ∈ (if lenStat c = ℓ ∧ projStat c = m then B.bind step else B).support)
    {x : α} (hx : x ∈ t) : lenStat x = ℓ ∧ projStat x = m := by
  split_ifs at ht with hc
  · rw [PMF.mem_support_bind_iff] at ht; obtain ⟨s, hs, hts⟩ := ht
    rcases Finset.mem_insert.mp (hstep s t hts hx) with rfl | hxs; exacts [hc, hB s hs x hxs]
  · exact hB t ht x hx

/-- Literal `\Else` branch of the Section 4 displayed pseudocode (`M ≥ k`) before `N_m := N_m + 1`
(`1 ≤ N_m`): draws `j` uniformly from `{1, ..., N_m}`, replaces the `1`-based `j`-th slot `j - 1`
with `Fin.last N_m` if `j < k`, and discards `Fin.last N_m` otherwise. -/
def literalPseudocodeElseStep {k N_m : ℕ} (hNm : 1 ≤ N_m) (v : Fin k → Fin N_m) :
    PMF (Finset (Fin (N_m + 1))) :=
  (uniformFintypePMF {j : ℕ // j ∈ Finset.Icc 1 N_m}
    ⟨⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hNm⟩⟩⟩).map fun j ↦
    if j.1 < k then Finset.univ.image fun q : Fin k ↦
      if q.val = j.1 - 1 then Fin.last N_m else (v q).castSucc
    else (Finset.univ.image v).map Fin.castSuccEmb

/-- Unfolding formula for `ProbabilityTheory.literalPseudocodeElseStep`. -/
lemma literalPseudocodeElseStep_def {k N_m : ℕ} (hNm : 1 ≤ N_m) (v : Fin k → Fin N_m) :
    literalPseudocodeElseStep hNm v = (uniformFintypePMF {j : ℕ // j ∈ Finset.Icc 1 N_m}
        ⟨⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hNm⟩⟩⟩).map fun j ↦
      if j.1 < k then Finset.univ.image fun q : Fin k ↦
        if q.val = j.1 - 1 then Fin.last N_m else (v q).castSucc
      else (Finset.univ.image v).map Fin.castSuccEmb := rfl

/-- At capacity `k = 1`, `literalPseudocodeElseStep` never replaces `v 0` since `¬ (j < 1)`. -/
lemma literalPseudocodeElseStep_one_eq_pure {N_m : ℕ} (hNm : 1 ≤ N_m) (v : Fin 1 → Fin N_m) :
    literalPseudocodeElseStep hNm v = PMF.pure {(v 0).castSucc} := by
  rw [literalPseudocodeElseStep_def]
  have hconst : (fun j : {j : ℕ // j ∈ Finset.Icc 1 N_m} ↦
      if j.1 < 1 then Finset.univ.image fun q : Fin 1 ↦
        if q.val = j.1 - 1 then Fin.last N_m else (v q).castSucc
      else (Finset.univ.image v).map Fin.castSuccEmb) = Function.const _ {(v 0).castSucc} := by
    ext j x; simp [not_lt_of_ge (Finset.mem_Icc.mp j.2).1, Fin.eq_zero]
  rw [hconst, PMF.map_const]

/-- Literal Section 4 pseudocode distribution at `k = 1` upon the second arrival (`N_m = 1`). -/
def literalPseudocodeSecondArrival : PMF (Finset (Fin 2)) :=
  literalPseudocodeElseStep (le_refl 1) (fun _ : Fin 1 ↦ (0 : Fin 1))

/-- Unfolding formula for `ProbabilityTheory.literalPseudocodeSecondArrival`. -/
lemma literalPseudocodeSecondArrival_def : literalPseudocodeSecondArrival =
    literalPseudocodeElseStep (le_refl 1) (fun _ : Fin 1 ↦ (0 : Fin 1)) := rfl

/-- At `k = 1` on the second arrival, the literal pseudocode yields `PMF.pure {0}`. -/
@[simp]
theorem literalPseudocodeSecondArrival_eq_pure :
    literalPseudocodeSecondArrival = PMF.pure ({0} : Finset (Fin 2)) :=
  literalPseudocodeElseStep_one_eq_pure (le_refl 1) (fun _ ↦ 0)

/-- Under `ProbabilityTheory.literalPseudocodeSecondArrival`, the inclusion probability of the
second arrival `1 : Fin 2` is `0`. -/
theorem literalPseudocodeSecondArrival_inclusion_one_eq_zero :
    (∑' s : Finset (Fin 2),
      if (1 : Fin 2) ∈ s then literalPseudocodeSecondArrival s else 0) = 0 := by
  rw [literalPseudocodeSecondArrival_eq_pure, tsum_fintype]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases hs : s = ({0} : Finset (Fin 2))
  · subst hs; simp
  · simp [PMF.pure_apply_of_ne _ _ hs]

/-- At `k = 1` and `N = 2`, the inclusion probability `0` of `1 : Fin 2` under
`ProbabilityTheory.literalPseudocodeSecondArrival` differs from `bucketInclusionProb = 1 / 2`. -/
theorem literalPseudocodeSecondArrival_inclusion_one_ne_half :
    (∑' s : Finset (Fin 2), if (1 : Fin 2) ∈ s then literalPseudocodeSecondArrival s else 0) ≠
      bucketInclusionProb 1 2 zero_lt_one Nat.two_pos 1 ∧
      bucketInclusionProb 1 2 zero_lt_one Nat.two_pos 1 = (1 : ℝ≥0∞) / 2 := by
  have hbuk : bucketInclusionProb 1 2 zero_lt_one Nat.two_pos 1 = (1 : ℝ≥0∞) / 2 := by
    rw [bucketInclusionProb_eq]; norm_num
  refine ⟨?_, hbuk⟩
  rw [literalPseudocodeSecondArrival_inclusion_one_eq_zero, hbuk, one_div]
  exact (ENNReal.inv_ne_zero.mpr (by simp)).symm

/-- `ProbabilityTheory.literalPseudocodeSecondArrival` differs from `bucketReservoir 1 2`. -/
theorem literalPseudocodeSecondArrival_ne_bucketReservoir :
    literalPseudocodeSecondArrival ≠ bucketReservoir 1 2 zero_lt_one Nat.two_pos := by
  intro heq
  apply literalPseudocodeSecondArrival_inclusion_one_ne_half.1
  rw [heq, bucketInclusionProb_def]

end BucketInvariantAndPseudocode

end Papers.arxiv_2310_02403

end
