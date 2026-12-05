module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Valentin Promies, Erika
   Ábrahám, Paul Kobialka, "FMplex: A Novel Method for Solving Linear Real Arithmetic Problems",
   arXiv:2310.00995, https://arxiv.org/abs/2310.00995, DOI: https://doi.org/10.4204/EPTCS.390.2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00995.Defs
public import Papers.arxiv_2310_00995.Preliminaries
public import Papers.arxiv_2310_00995.VarElim
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# FMplex Satisfiability Algorithms, MUS Structure, and Non-Basis Correspondence

Formalizes Section 4 (definitions, Algorithms 1a and 1b, MUS properties, and Theorem 7) of
*FMplex: A Novel Method for Solving Linear Real Arithmetic Problems* (`arXiv:2310.00995`).

## Main definitions

- `branchChoices`, `branchChoicesWithIgnore`: **Definitions 5 and 6** (`main.tex:586-593,751-758`).
- `IsConflict`, `IsGlobalConflict`, `IsLocalConflict`, `rowSupport`: conflicts (`main.tex:605-610`).
- `IsMinimalUnsat`: minimal unsatisfiable subset (MUS) of constraints (`main.tex:610,684`).
- `BranchSelection`, `BranchStrategy`, `FMplexResult`: strategy-parameterized execution of
  **Algorithms 1a and 1b** (`fmplex1a`, `fmplex1b`, `main.tex:622-680`).
- `ValidState`: invariant bundle for intermediate calls, supporting Theorem 7, Theorem 6, Theorem 9,
  Theorem 10, and Theorem 11.

## Main results

- `exists_minimalUnsat`, `minimalUnsat_exists_pos_farkas`, `minimalUnsat_ker_unique`:
  existence and 1-dimensional left-kernel uniqueness for minimal unsatisfiable subsets.
- `basis_nonbasis_correspondence`: **Theorem 7** (`thm:basis-nonbasis-correspondence`,
  `main.tex:700-720`).
- `globalConflict_is_minimalUnsat`: every global conflict yields an MUS (`main.tex:610`).
-/

public section

namespace Papers.arxiv_2310_00995

open Matrix

/-! ### Branch Choices and Conflict Definitions (`main.tex:586-610,751-758`) -/

/-- Branch choices `branch_choices(A x ≤ b, I)` w.r.t. uneliminated variables `rem` and ignored
row indices `I` (**Definition 6**, `main.tex:751-758`). -/
def branchChoicesWithIgnore {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (rem : Finset (Fin n)) (I : Finset (Fin m)) :
    Set (Finset (Fin n × Option (Fin m))) :=
  { V | ∃ j ∈ rem,
      ((lowerBounds A j).Nonempty ∧ (upperBounds A j).Nonempty ∧
        (V = ((lowerBounds A j) \ I).image (fun i => (j, some i)) ∨
         V = ((upperBounds A j) \ I).image (fun i => (j, some i)))) ∨
      (¬ ((lowerBounds A j).Nonempty ∧ (upperBounds A j).Nonempty) ∧ V = {(j, none)}) }

/-- Branch choices `branch_choices(A x ≤ b)` for Algorithm 1a (**Definition 5**,
`main.tex:586-593`). -/
def branchChoices {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (rem : Finset (Fin n)) :
    Set (Finset (Fin n × Option (Fin m))) :=
  branchChoicesWithIgnore A rem ∅

/-- Support `{k | v k ≠ 0}` of a rational weight vector `v : Fin m₀ → ℚ`. -/
def rowSupport {m₀ : ℕ} (v : Fin m₀ → ℚ) : Finset (Fin m₀) :=
  Finset.univ.filter fun k => v k ≠ 0

/-- Membership in `rowSupport`. -/
@[simp]
theorem mem_rowSupport {m₀ : ℕ} {v : Fin m₀ → ℚ} {k : Fin m₀} :
    k ∈ rowSupport v ↔ v k ≠ 0 := by
  simp [rowSupport]

/-- A row `i` is a *conflict* in `A x ≤ b` if `A_i = 0` and `b_i < 0` (`main.tex:606`). -/
def IsConflict {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m) : Prop :=
  (∀ j : Fin n, A i j = 0) ∧ b i < 0

/-- A conflict `i` is *global* if `F_i ≥ 0` (`main.tex:607`). -/
def IsGlobalConflict {m m₀ n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (F : Matrix (Fin m) (Fin m₀) ℚ) (i : Fin m) : Prop :=
  IsConflict A b i ∧ ∀ k : Fin m₀, 0 ≤ F i k

/-- A conflict `i` is *local* if `F_i ≱ 0` (`main.tex:607`). -/
def IsLocalConflict {m m₀ n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (F : Matrix (Fin m) (Fin m₀) ℚ) (i : Fin m) : Prop :=
  IsConflict A b i ∧ ¬ (∀ k : Fin m₀, 0 ≤ F i k)

/-- Characterization of `IsConflict`. -/
theorem isConflict_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {i : Fin m} :
    IsConflict A b i ↔ (∀ j : Fin n, A i j = 0) ∧ b i < 0 := by
  rfl

/-- Characterization of `IsGlobalConflict`. -/
theorem isGlobalConflict_iff {m m₀ n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Matrix (Fin m) (Fin m₀) ℚ} {i : Fin m} :
    IsGlobalConflict A b F i ↔ IsConflict A b i ∧ ∀ k : Fin m₀, 0 ≤ F i k := by
  rfl

/-- Characterization of `IsLocalConflict`. -/
theorem isLocalConflict_iff {m m₀ n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Matrix (Fin m) (Fin m₀) ℚ} {i : Fin m} :
    IsLocalConflict A b F i ↔ IsConflict A b i ∧ ¬ (∀ k : Fin m₀, 0 ≤ F i k) := by
  rfl

/-- Computable decidability of `IsConflict`. -/
instance instDecidableIsConflict {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (i : Fin m) : Decidable (IsConflict A b i) :=
  decidable_of_iff
    ((∀ j ∈ (Finset.univ : Finset (Fin n)), A i j = 0) ∧ b i < 0)
    (by simp [isConflict_iff])

/-- Computable decidability of `IsGlobalConflict`. -/
instance instDecidableIsGlobalConflict {m m₀ n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (F : Matrix (Fin m) (Fin m₀) ℚ) (i : Fin m) : Decidable (IsGlobalConflict A b F i) :=
  decidable_of_iff
    (IsConflict A b i ∧ ∀ k ∈ (Finset.univ : Finset (Fin m₀)), 0 ≤ F i k)
    (by simp [isGlobalConflict_iff])

/-- Computable decidability of `IsLocalConflict`. -/
instance instDecidableIsLocalConflict {m m₀ n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (F : Matrix (Fin m) (Fin m₀) ℚ) (i : Fin m) : Decidable (IsLocalConflict A b F i) :=
  decidable_of_iff
    (IsConflict A b i ∧ ¬ ∀ k ∈ (Finset.univ : Finset (Fin m₀)), 0 ≤ F i k)
    (by simp [isLocalConflict_iff])

/-! ### Minimal Unsatisfiable Subsets (MUS) (`main.tex:610,684-685`) -/

/-- A subset `K ⊆ Fin m₀` is a *minimal unsatisfiable subset (MUS)* of `A₀ x ≤ b₀` if
`A₀[K] x ≤ b₀[K]` is unsatisfiable and every proper subset `K' ⊂ K` is satisfiable. -/
def IsMinimalUnsat {m₀ n : ℕ} (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ)
    (K : Finset (Fin m₀)) : Prop :=
  ¬ IsSatisfiable (subMatrix A₀ K) (subVec b₀ K) ∧
    ∀ K' ⊂ K, IsSatisfiable (subMatrix A₀ K') (subVec b₀ K')

/-- Characterization of `IsMinimalUnsat`. -/
theorem isMinimalUnsat_iff {m₀ n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ}
    {K : Finset (Fin m₀)} :
    IsMinimalUnsat A₀ b₀ K ↔
      ¬ IsSatisfiable (subMatrix A₀ K) (subVec b₀ K) ∧
        ∀ K' ⊂ K, IsSatisfiable (subMatrix A₀ K') (subVec b₀ K') := by
  rfl

/-- Helper: every unsatisfiable subset `S` contains a minimal unsatisfiable subset `K ⊆ S`. -/
private theorem exists_minimalUnsat_subset {m₀ n : ℕ} (A₀ : Matrix (Fin m₀) (Fin n) ℚ)
    (b₀ : Fin m₀ → ℚ) (S : Finset (Fin m₀))
    (hS : ¬ IsSatisfiable (subMatrix A₀ S) (subVec b₀ S)) :
    ∃ K ⊆ S, IsMinimalUnsat A₀ b₀ K := by
  by_cases hmin : ∀ K' ⊂ S, IsSatisfiable (subMatrix A₀ K') (subVec b₀ K')
  · exact ⟨S, Finset.Subset.refl _, isMinimalUnsat_iff.mpr ⟨hS, hmin⟩⟩
  · push Not at hmin
    obtain ⟨K', hK'ssub, hK'unsat⟩ := hmin
    have hlt : K'.card < S.card := Finset.card_lt_card hK'ssub
    obtain ⟨K, hKK', hKmus⟩ := exists_minimalUnsat_subset A₀ b₀ K' hK'unsat
    exact ⟨K, hKK'.trans hK'ssub.subset, hKmus⟩
termination_by S.card
decreasing_by exact hlt

/-- Every unsatisfiable system `A₀ x ≤ b₀` contains a minimal unsatisfiable subset `K`. -/
theorem exists_minimalUnsat {m₀ n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ}
    (hunsat : ¬ IsSatisfiable A₀ b₀) :
    ∃ K : Finset (Fin m₀), IsMinimalUnsat A₀ b₀ K := by
  have huniv : ¬ IsSatisfiable (subMatrix A₀ Finset.univ) (subVec b₀ Finset.univ) := by
    intro hsat
    obtain ⟨α, hα⟩ := isSatisfiable_iff.mp hsat
    refine hunsat (isSatisfiable_iff.mpr ⟨α, satisfiesReal_iff.mpr fun i => ?_⟩)
    exact (satisfiesReal_subMatrix_iff.mp hα) i (Finset.mem_univ i)
  obtain ⟨K, _, hK⟩ := exists_minimalUnsat_subset A₀ b₀ Finset.univ huniv
  exact ⟨K, hK⟩

/-- Helper: a nonnegative vector `z` supported on `S` with `z ᵥ* A₀ = 0` and `z ⬝ᵥ b₀ < 0`
witnesses unsatisfiability of `subMatrix A₀ S`. -/
private theorem not_satisfiable_subMatrix_of_farkas {m₀ n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ}
    {b₀ : Fin m₀ → ℚ} {S : Finset (Fin m₀)} {z : Fin m₀ → ℚ}
    (hz_nonneg : ∀ k, 0 ≤ z k) (hz_supp : ∀ k, z k ≠ 0 → k ∈ S)
    (hzA : z ᵥ* A₀ = 0) (hzb : z ⬝ᵥ b₀ < 0) :
    ¬ IsSatisfiable (subMatrix A₀ S) (subVec b₀ S) := by
  rw [farkas_lemma_unsat]
  refine ⟨fun i : S => z i.1, fun i => hz_nonneg i.1, ?_, ?_⟩
  · funext j
    have hj := congr_fun hzA j
    simp only [vecMul, dotProduct, Pi.zero_apply] at hj ⊢
    rw [← hj]
    calc ∑ i : S, z i.1 * subMatrix A₀ S i j
        = ∑ i ∈ S, z i * A₀ i j := by
          simp only [subMatrix_apply]
          exact Finset.sum_coe_sort S (fun i => z i * A₀ i j)
      _ = ∑ i : Fin m₀, z i * A₀ i j := by
          refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
          have hzi : z i = 0 := by_contra fun hne => hi (hz_supp i hne)
          rw [hzi, zero_mul]
  · calc (fun i : S => z i.1) ⬝ᵥ subVec b₀ S
        = ∑ i ∈ S, z i * b₀ i := by
          simp only [dotProduct, subVec_apply]
          exact Finset.sum_coe_sort S (fun i => z i * b₀ i)
      _ = z ⬝ᵥ b₀ := by
          refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
          have hzi : z i = 0 := by_contra fun hne => hi (hz_supp i hne)
          rw [hzi, zero_mul]
      _ < 0 := hzb

/-- Every MUS `K` admits a Farkas certificate `y ≥ 0` that is strictly positive precisely on `K`. -/
theorem minimalUnsat_exists_pos_farkas {m₀ n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ}
    {b₀ : Fin m₀ → ℚ} {K : Finset (Fin m₀)} (hK : IsMinimalUnsat A₀ b₀ K) :
    ∃ y : Fin m₀ → ℚ, (∀ k, 0 ≤ y k) ∧ (∀ k, 0 < y k ↔ k ∈ K) ∧
      y ᵥ* A₀ = 0 ∧ y ⬝ᵥ b₀ < 0 := by
  rcases isMinimalUnsat_iff.mp hK with ⟨hunsat, hmin⟩
  obtain ⟨yS, hyS_nonneg, hySA, hySb⟩ :=
    (farkas_lemma_unsat (subMatrix A₀ K) (subVec b₀ K)).mp hunsat
  let y : Fin m₀ → ℚ := fun k => if hk : k ∈ K then yS ⟨k, hk⟩ else 0
  have hy_nonneg : ∀ k, 0 ≤ y k := by
    intro k
    dsimp [y]
    split_ifs with hk
    · exact hyS_nonneg ⟨k, hk⟩
    · exact le_refl 0
  have hyA : y ᵥ* A₀ = 0 := by
    funext j
    have hj := congr_fun hySA j
    simp only [vecMul, dotProduct, Pi.zero_apply] at hj ⊢
    rw [← hj]
    calc ∑ i : Fin m₀, y i * A₀ i j
        = ∑ i ∈ K, y i * A₀ i j := by
          refine (Finset.sum_subset (Finset.subset_univ K) fun i _ hi => ?_).symm
          simp [y, hi]
      _ = ∑ i : K, yS i * subMatrix A₀ K i j := by
          rw [← Finset.sum_coe_sort K (fun i => y i * A₀ i j)]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [y, i.2]
  have hyb : y ⬝ᵥ b₀ < 0 := by
    have hdot : y ⬝ᵥ b₀ = yS ⬝ᵥ subVec b₀ K := by
      simp only [dotProduct]
      calc ∑ i : Fin m₀, y i * b₀ i
          = ∑ i ∈ K, y i * b₀ i := by
            refine (Finset.sum_subset (Finset.subset_univ K) fun i _ hi => ?_).symm
            simp [y, hi]
        _ = ∑ i : K, yS i * subVec b₀ K i := by
            rw [← Finset.sum_coe_sort K (fun i => y i * b₀ i)]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [y, i.2]
    linarith
  refine ⟨y, hy_nonneg, fun k => ?_, hyA, hyb⟩
  constructor
  · intro hpos
    by_contra hnot
    have : y k = 0 := by simp [y, hnot]
    linarith
  · intro hk
    rcases lt_or_eq_of_le (hy_nonneg k) with hpos | hzero
    · exact hpos
    · exfalso
      have hsub_unsat : ¬ IsSatisfiable (subMatrix A₀ (K.erase k)) (subVec b₀ (K.erase k)) :=
        not_satisfiable_subMatrix_of_farkas hy_nonneg
          (fun t ht => Finset.mem_erase.mpr ⟨fun htk => ht (htk ▸ hzero.symm),
            by_contra fun hnot => ht (by simp [y, hnot])⟩)
          hyA hyb
      exact hsub_unsat (hmin (K.erase k) (Finset.erase_ssubset hk))

/-- Helper for `minimalUnsat_ker_unique`: any vector `w` supported on a proper subset `K' ⊂ K`
with `w ᵥ* A₀ = 0` and `w ⬝ᵥ b₀ ≤ 0` must be zero. -/
private theorem minimalUnsat_eq_zero_of_proper_nonpos {m₀ n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ}
    {b₀ : Fin m₀ → ℚ} {K : Finset (Fin m₀)} (hK : IsMinimalUnsat A₀ b₀ K)
    {y : Fin m₀ → ℚ} (hy_nonneg : ∀ k, 0 ≤ y k) (hy_pos : ∀ k, 0 < y k ↔ k ∈ K)
    (hyA : y ᵥ* A₀ = 0) (hyb : y ⬝ᵥ b₀ < 0)
    {k₀ : Fin m₀} (hk₀ : k₀ ∈ K) {w : Fin m₀ → ℚ}
    (hw_supp : ∀ k, w k ≠ 0 → k ∈ K.erase k₀) (hwA : w ᵥ* A₀ = 0) (hwb : w ⬝ᵥ b₀ ≤ 0) :
    w = 0 := by
  by_contra hwne
  have hKmin := (isMinimalUnsat_iff.mp hK).2
  by_cases hneg : ∃ k : Fin m₀, w k < 0
  · let N : Finset (Fin m₀) := Finset.univ.filter fun k => w k < 0
    have hNne : N.Nonempty := by
      obtain ⟨k, hk⟩ := hneg
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    obtain ⟨kStar, hkStarN, hkStarMin⟩ :=
      Finset.exists_min_image N (fun k => y k / (-w k)) hNne
    have hwkStar : w kStar < 0 := (Finset.mem_filter.mp hkStarN).2
    have hkStarK : kStar ∈ K := (Finset.mem_erase.mp (hw_supp kStar (ne_of_lt hwkStar))).2
    have hykStar : 0 < y kStar := (hy_pos kStar).mpr hkStarK
    set t : ℚ := y kStar / (-w kStar)
    have ht_pos : 0 < t := div_pos hykStar (neg_pos.mpr hwkStar)
    set z : Fin m₀ → ℚ := y + t • w
    have hz_nonneg : ∀ k, 0 ≤ z k := by
      intro k
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hkK : k ∈ K
      · have hyk : 0 < y k := (hy_pos k).mpr hkK
        rcases le_or_gt 0 (w k) with hwk | hwk
        · linarith [mul_nonneg ht_pos.le hwk]
        · have hkN : k ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwk⟩
          have hmin := hkStarMin k hkN
          have hmul : t * (-w k) ≤ y k := (le_div_iff₀ (neg_pos.mpr hwk)).mp hmin
          linarith
      · have hwk0 : w k = 0 := by_contra fun hne => hkK (Finset.mem_erase.mp (hw_supp k hne)).2
        have hyk0 : y k = 0 := by
          rcases lt_or_eq_of_le (hy_nonneg k) with hp | hz
          · exact (hkK ((hy_pos k).mp hp)).elim
          · exact hz.symm
        simp [hwk0, hyk0]
    have hzkStar : z kStar = 0 := by
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
      have hmul : y kStar / (-w kStar) * (-w kStar) = y kStar :=
        div_mul_cancel₀ _ (neg_pos.mpr hwkStar).ne'
      linarith
    have hz_supp : ∀ k, z k ≠ 0 → k ∈ K.erase kStar := by
      intro k hk
      refine Finset.mem_erase.mpr ⟨fun heq => hk (heq ▸ hzkStar), ?_⟩
      by_contra hnot
      have hwk0 : w k = 0 := by_contra fun hne => hnot (Finset.mem_erase.mp (hw_supp k hne)).2
      have hyk0 : y k = 0 := by
        rcases lt_or_eq_of_le (hy_nonneg k) with hp | hz
        · exact (hnot ((hy_pos k).mp hp)).elim
        · exact hz.symm
      exact hk (by simp [z, hwk0, hyk0])
    have hzA : z ᵥ* A₀ = 0 := by simp [z, add_vecMul, smul_vecMul, hyA, hwA]
    have hzb : z ⬝ᵥ b₀ < 0 := by
      rw [show z ⬝ᵥ b₀ = y ⬝ᵥ b₀ + t * (w ⬝ᵥ b₀) by
        simp [z, add_dotProduct, smul_dotProduct, smul_eq_mul]]
      linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le hwb]
    exact not_satisfiable_subMatrix_of_farkas hz_nonneg hz_supp hzA hzb
      (hKmin (K.erase kStar) (Finset.erase_ssubset hkStarK))
  · push Not at hneg
    rcases lt_or_eq_of_le hwb with hlt | hzero
    · exact not_satisfiable_subMatrix_of_farkas hneg hw_supp hwA hlt
        (hKmin (K.erase k₀) (Finset.erase_ssubset hk₀))
    · have hpos_ex : ∃ k : Fin m₀, 0 < w k := by
        by_contra hall
        push Not at hall
        exact hwne (funext fun k => le_antisymm (hall k) (hneg k))
      let P : Finset (Fin m₀) := Finset.univ.filter fun k => 0 < w k
      have hPne : P.Nonempty := by
        obtain ⟨k, hk⟩ := hpos_ex
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      obtain ⟨kStar, hkStarP, hkStarMin⟩ :=
        Finset.exists_min_image P (fun k => y k / w k) hPne
      have hwkStar : 0 < w kStar := (Finset.mem_filter.mp hkStarP).2
      have hkStarK : kStar ∈ K := (Finset.mem_erase.mp (hw_supp kStar (ne_of_gt hwkStar))).2
      have hykStar : 0 < y kStar := (hy_pos kStar).mpr hkStarK
      set t : ℚ := y kStar / w kStar
      have ht_pos : 0 < t := div_pos hykStar hwkStar
      set z : Fin m₀ → ℚ := y - t • w
      have hz_nonneg : ∀ k, 0 ≤ z k := by
        intro k
        simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hkK : k ∈ K
        · have hyk : 0 < y k := (hy_pos k).mpr hkK
          rcases eq_or_lt_of_le (hneg k) with hwk0 | hwk
          · rw [← hwk0, mul_zero, sub_zero]; exact hyk.le
          · have hkP : k ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwk⟩
            have hmin := hkStarMin k hkP
            have hmul : t * w k ≤ y k := (le_div_iff₀ hwk).mp hmin
            linarith
        · have hwk0 : w k = 0 := by_contra fun hne => hkK (Finset.mem_erase.mp (hw_supp k hne)).2
          have hyk0 : y k = 0 := by
            rcases lt_or_eq_of_le (hy_nonneg k) with hp | hz
            · exact (hkK ((hy_pos k).mp hp)).elim
            · exact hz.symm
          simp [hwk0, hyk0]
      have hzkStar : z kStar = 0 := by
        simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]
        rw [div_mul_cancel₀ _ hwkStar.ne', sub_self]
      have hz_supp : ∀ k, z k ≠ 0 → k ∈ K.erase kStar := by
        intro k hk
        refine Finset.mem_erase.mpr ⟨fun heq => hk (heq ▸ hzkStar), ?_⟩
        by_contra hnot
        have hwk0 : w k = 0 := by_contra fun hne => hnot (Finset.mem_erase.mp (hw_supp k hne)).2
        have hyk0 : y k = 0 := by
          rcases lt_or_eq_of_le (hy_nonneg k) with hp | hz
          · exact (hnot ((hy_pos k).mp hp)).elim
          · exact hz.symm
        exact hk (by simp [z, hwk0, hyk0])
      have hzA : z ᵥ* A₀ = 0 := by simp [z, sub_vecMul, smul_vecMul, hyA, hwA]
      have hzb : z ⬝ᵥ b₀ < 0 := by
        rw [show z ⬝ᵥ b₀ = y ⬝ᵥ b₀ - t * (w ⬝ᵥ b₀) by
          simp [z, sub_dotProduct, smul_dotProduct, smul_eq_mul]]
        rw [hzero, mul_zero, sub_zero]
        exact hyb
      exact not_satisfiable_subMatrix_of_farkas hz_nonneg hz_supp hzA hzb
        (hKmin (K.erase kStar) (Finset.erase_ssubset hkStarK))

/-- **MUS Left-Kernel Uniqueness**: If `K` is an MUS of `A₀ x ≤ b₀` with positive Farkas
certificate `y`, then every left-kernel vector `u` of `A₀` supported on `K` is a scalar multiple
of `y`. -/
theorem minimalUnsat_ker_unique {m₀ n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ}
    {K : Finset (Fin m₀)} (hK : IsMinimalUnsat A₀ b₀ K)
    {y : Fin m₀ → ℚ} (hy_nonneg : ∀ k, 0 ≤ y k) (hy_pos : ∀ k, 0 < y k ↔ k ∈ K)
    (hyA : y ᵥ* A₀ = 0) (hyb : y ⬝ᵥ b₀ < 0)
    {u : Fin m₀ → ℚ} (hu_supp : ∀ k, u k ≠ 0 → k ∈ K) (huA : u ᵥ* A₀ = 0) :
    ∃ c : ℚ, u = c • y := by
  by_cases hu0 : u = 0
  · exact ⟨0, by simp [hu0]⟩
  · have hne_ex : ∃ k₀, u k₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu0 (funext hall)
    obtain ⟨k₀, hk₀u⟩ := hne_ex
    have hk₀ : k₀ ∈ K := hu_supp k₀ hk₀u
    have hyk₀ : 0 < y k₀ := (hy_pos k₀).mpr hk₀
    set c : ℚ := u k₀ / y k₀
    set w : Fin m₀ → ℚ := u - c • y
    have hwk₀ : w k₀ = 0 := by
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
      rw [div_mul_cancel₀ _ hyk₀.ne', sub_self]
    have hw_supp : ∀ k, w k ≠ 0 → k ∈ K.erase k₀ := by
      intro k hk
      refine Finset.mem_erase.mpr ⟨fun heq => hk (heq ▸ hwk₀), ?_⟩
      by_contra hnot
      have huk0 : u k = 0 := by_contra fun hne => hnot (hu_supp k hne)
      have hyk0 : y k = 0 := by
        rcases lt_or_eq_of_le (hy_nonneg k) with hp | hz
        · exact (hnot ((hy_pos k).mp hp)).elim
        · exact hz.symm
      exact hk (by simp [w, huk0, hyk0])
    have hwA : w ᵥ* A₀ = 0 := by simp [w, sub_vecMul, smul_vecMul, huA, hyA]
    have hw0 : w = 0 := by
      rcases le_or_gt (w ⬝ᵥ b₀) 0 with hle | hgt
      · exact minimalUnsat_eq_zero_of_proper_nonpos hK hy_nonneg hy_pos hyA hyb hk₀ hw_supp hwA hle
      · have hneg_w : -w = 0 :=
          minimalUnsat_eq_zero_of_proper_nonpos hK hy_nonneg hy_pos hyA hyb hk₀
            (fun k hk => hw_supp k (neg_ne_zero.mp hk))
            (by simp [neg_vecMul, hwA])
            (by rw [neg_dotProduct]; linarith)
        exact neg_eq_zero.mp hneg_w
    refine ⟨c, ?_⟩
    funext k
    have hk := congr_fun hw0 k
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
    linarith

/-- Corollary: any left-kernel vector `u` supported on an MUS `K` that has at least one strictly
positive entry is entrywise nonnegative and satisfies `u ⬝ᵥ b₀ < 0`. -/
theorem minimalUnsat_pos_and_neg_rhs {m₀ n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ}
    {K : Finset (Fin m₀)} (hK : IsMinimalUnsat A₀ b₀ K)
    {y : Fin m₀ → ℚ} (hy_nonneg : ∀ k, 0 ≤ y k) (hy_pos : ∀ k, 0 < y k ↔ k ∈ K)
    (hyA : y ᵥ* A₀ = 0) (hyb : y ⬝ᵥ b₀ < 0)
    {u : Fin m₀ → ℚ} (hu_supp : ∀ k, u k ≠ 0 → k ∈ K) (huA : u ᵥ* A₀ = 0)
    {k : Fin m₀} (huk : 0 < u k) :
    (∀ t, 0 ≤ u t) ∧ u ⬝ᵥ b₀ < 0 := by
  obtain ⟨c, hc⟩ := minimalUnsat_ker_unique hK hy_nonneg hy_pos hyA hyb hu_supp huA
  have hkK : k ∈ K := hu_supp k (ne_of_gt huk)
  have hyk : 0 < y k := (hy_pos k).mpr hkK
  have hc_pos : 0 < c := by
    have : c * y k = u k := by simp [hc]
    nlinarith
  refine ⟨fun t => ?_, ?_⟩
  · rw [hc, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc_pos.le (hy_nonneg t)
  · rw [hc, smul_dotProduct, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc_pos hyb

/-! ### Strategy-Parameterized Algorithms 1a and 1b (`main.tex:622-680`) -/

/-- Rational evaluation of the symbolic bound `bnd_j(a_i x ≤ b_i)` at `α : Fin n → ℚ`
(used in Algorithm 1, Line 661 to construct a rational solution `r ∈ ℚ`). -/
def boundValRat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) (i : Fin m) (α : Fin n → ℚ) : ℚ :=
  (∑ k ∈ Finset.univ.erase j, (-(A i k) / A i j) * α k) + b i / A i j

/-- Casting `boundValRat` to `ℝ` equals `boundVal`. -/
theorem boundValRat_cast {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) (i : Fin m) (α : Fin n → ℚ) :
    (boundValRat A b j i α : ℝ) = boundVal A b j i (fun k => (α k : ℝ)) := by
  rw [boundVal_eq]
  unfold boundValRat
  push_cast
  rfl

/-- Concrete rational witness `r ∈ ℚ` extending `α` at variable `j` after an unbounded step
(`main.tex`, Algorithm 1 Line 661). -/
def unboundedWitnessRat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) (α : Fin n → ℚ) : ℚ :=
  if hL : (lowerBounds A j).Nonempty then
    ((lowerBounds A j).image (fun l => boundValRat A b j l α)).max' (hL.image _)
  else if hU : (upperBounds A j).Nonempty then
    ((upperBounds A j).image (fun u => boundValRat A b j u α)).min' (hU.image _)
  else
    0

/-- Extending a rational solution of `P_{j,i}(A x ≤ b)` via `boundValRat` yields a rational
solution of `A x ≤ b`. -/
theorem update_boundValRat_satisfies {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} {i : Fin m} (hi : A i j ≠ 0) {α : Fin n → ℚ}
    (hα : SatisfiesRat (projMatrix A j i * A) (projMatrix A j i *ᵥ b) α) :
    SatisfiesRat A b (Function.update α j (boundValRat A b j i α)) := by
  have hreal : SatisfiesReal (projMatrix A j i * A) (projMatrix A j i *ᵥ b)
      (fun k => (α k : ℝ)) := satisfiesReal_of_satisfiesRat hα
  obtain ⟨r, hsat, htight⟩ := (restrictedProj_satisfies_iff hi _).mp hreal
  have hr : r = boundVal A b j i (fun k => (α k : ℝ)) := by
    have := (evalMat_eq_iff_eq_boundVal hi (Function.update (fun k => (α k : ℝ)) j r)).mp htight
    simpa using this
  rw [hr, ← boundValRat_cast] at hsat
  rw [satisfiesRat_iff]
  intro t
  have ht := satisfiesReal_iff.mp hsat t
  have hfun : Function.update (fun k => (α k : ℝ)) j (boundValRat A b j i α : ℝ) =
      fun k => (Function.update α j (boundValRat A b j i α) k : ℝ) := by
    funext k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Function.update_of_ne hkj]
  rw [hfun, evalMat_ratCast, evalRhs_apply] at ht
  exact Rat.cast_le.mp ht

/-- Extending a rational solution of `P_{j,⊥}(A x ≤ b)` via `unboundedWitnessRat` yields a
rational solution of `A x ≤ b`. -/
theorem update_unboundedWitnessRat_satisfies {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {b : Fin m → ℚ} {j : Fin n}
    (hunb : ¬ ((lowerBounds A j).Nonempty ∧ (upperBounds A j).Nonempty)) {α : Fin n → ℚ}
    (hα : SatisfiesRat (projMatrixUnbounded A j * A) (projMatrixUnbounded A j *ᵥ b) α) :
    SatisfiesRat A b (Function.update α j (unboundedWitnessRat A b j α)) := by
  have hreal : SatisfiesReal (projMatrixUnbounded A j * A) (projMatrixUnbounded A j *ᵥ b)
      (fun k => (α k : ℝ)) := satisfiesReal_of_satisfiesRat hα
  have hzero : ∀ t : Fin m, A t j = 0 → evalMat A (fun k => (α k : ℝ)) t ≤ evalRhs b t := by
    intro t ht
    obtain ⟨k, hk⟩ := exists_unboundedParentRow_eq ht
    have := (restrictedProjUnbounded_row_le_iff k (fun k => (α k : ℝ))).mp
      (satisfiesReal_iff.mp hreal k)
    rwa [hk] at this
  set r : ℚ := unboundedWitnessRat A b j α
  have hreal_upd : SatisfiesReal A b (Function.update (fun k => (α k : ℝ)) j (r : ℝ)) := by
    rw [satisfiesReal_iff]
    intro t
    rcases lt_trichotomy (A t j) 0 with hlt | heq | hgt
    · rw [evalMat_le_iff_boundVal_le hlt, boundVal_update_self, Function.update_self,
        ← boundValRat_cast]
      have hL : (lowerBounds A j).Nonempty := ⟨t, mem_lowerBounds.mpr hlt⟩
      have hr_eq : r = ((lowerBounds A j).image (fun l => boundValRat A b j l α)).max'
          (hL.image _) := by simp [r, unboundedWitnessRat, hL]
      rw [hr_eq]
      exact Rat.cast_le.mpr (Finset.le_max' _ _
        (Finset.mem_image_of_mem (fun l => boundValRat A b j l α) (mem_lowerBounds.mpr hlt)))
    · rw [evalMat_update_of_eq_zero _ heq]
      exact hzero t heq
    · rw [evalMat_le_iff_le_boundVal hgt, boundVal_update_self, Function.update_self,
        ← boundValRat_cast]
      have hU : (upperBounds A j).Nonempty := ⟨t, mem_upperBounds.mpr hgt⟩
      have hnotL : ¬ (lowerBounds A j).Nonempty := fun hL => hunb ⟨hL, hU⟩
      have hr_eq : r = ((upperBounds A j).image (fun u => boundValRat A b j u α)).min'
          (hU.image _) := by simp [r, unboundedWitnessRat, hnotL, hU]
      rw [hr_eq]
      exact Rat.cast_le.mpr (Finset.min'_le _ _
        (Finset.mem_image_of_mem (fun u => boundValRat A b j u α) (mem_upperBounds.mpr hgt)))
  rw [satisfiesRat_iff]
  intro t
  have ht := satisfiesReal_iff.mp hreal_upd t
  have hfun : Function.update (fun k => (α k : ℝ)) j (r : ℝ) =
      fun k => (Function.update α j r k : ℝ) := by
    funext k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Function.update_of_ne hkj]
  rw [hfun, evalMat_ratCast, evalRhs_apply] at ht
  exact Rat.cast_le.mp ht

/-- A valid choice of variable `j ∈ rem`, branching mode (`⊥`, lower, or upper), and iteration order
over the resulting branch set in `branchChoicesWithIgnore A rem I_cur` (`main.tex`, Algorithm 1
Lines 655–656). -/
structure BranchSelection {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (rem : Finset (Fin n)) (I_cur : Finset (Fin m)) where
  /-- Chosen uneliminated variable `x_j`. -/
  var : Fin n
  /-- `var` has not yet been eliminated. -/
  var_mem : var ∈ rem
  /-- `none` for unbounded (`⊥`), `some false` for lower bounds, `some true` for upper bounds. -/
  side : Option Bool
  /-- Boundedness matches `side`. -/
  side_valid : match side with
    | none => ¬ ((lowerBounds A var).Nonempty ∧ (upperBounds A var).Nonempty)
    | some _ => (lowerBounds A var).Nonempty ∧ (upperBounds A var).Nonempty
  /-- Ordered list of pivot rows for bounded branching (empty when `side = none`). -/
  order : List (Fin m)
  /-- No duplicate pivot rows. -/
  order_nodup : order.Nodup
  /-- Exact membership in the chosen branch set (`I⁻ \ I_cur` or `I⁺ \ I_cur`). -/
  order_mem : ∀ i : Fin m, i ∈ order ↔ match side with
    | none => False
    | some false => i ∈ lowerBounds A var \ I_cur
    | some true => i ∈ upperBounds A var \ I_cur

/-- Any `BranchSelection` represents an element of `branchChoicesWithIgnore A rem I_cur`. -/
theorem branchSelection_mem_choices {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {rem : Finset (Fin n)} {I_cur : Finset (Fin m)}
    (sel : BranchSelection A rem I_cur) :
    (match sel.side with
      | none => {(sel.var, none)}
      | some _ => sel.order.toFinset.image fun i => (sel.var, some i)) ∈
      branchChoicesWithIgnore A rem I_cur := by
  rcases sel with ⟨var, var_mem, side, side_valid, order, _, order_mem⟩
  refine ⟨var, var_mem, ?_⟩
  cases side with
  | none =>
    right
    exact ⟨side_valid, rfl⟩
  | some b =>
    left
    refine ⟨side_valid.1, side_valid.2, ?_⟩
    cases b with
    | false =>
      left
      apply congrArg (Finset.image fun i => (var, some i))
      ext i
      simpa using order_mem i
    | true =>
      right
      apply congrArg (Finset.image fun i => (var, some i))
      ext i
      simpa using order_mem i

/-- Every row `i ∈ sel.order` has nonzero coefficient `A i sel.var ≠ 0`. -/
theorem branchSelection_coeff_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {rem : Finset (Fin n)} {I_cur : Finset (Fin m)}
    (sel : BranchSelection A rem I_cur) {i : Fin m} (hi : i ∈ sel.order) :
    A i sel.var ≠ 0 := by
  rcases sel with ⟨var, _, side, _, order, _, order_mem⟩
  have hmem := (order_mem i).mp hi
  cases side with
  | none => exact hmem.elim
  | some b =>
    cases b with
    | false =>
      simp only [Finset.mem_sdiff, mem_lowerBounds] at hmem
      exact ne_of_lt hmem.1
    | true =>
      simp only [Finset.mem_sdiff, mem_upperBounds] at hmem
      exact ne_of_gt hmem.1

/-- Output of Algorithms 1a and 1b (`main.tex:638-639`). -/
inductive FMplexResult (m₀ n : ℕ) where
  /-- Satisfiable, returning a rational assignment `α : Fin n → ℚ`. -/
  | sat (α : Fin n → ℚ)
  /-- Globally unsatisfiable, returning conflicting input row indices `K ⊆ Fin m₀`. -/
  | unsat (K : Finset (Fin m₀))
  /-- Locally unsatisfiable sub-problem without a global conflict. -/
  | partialUnsat

/-- Branching strategy for Algorithms 1a and 1b: given any call state with `rem.Nonempty`, picks
a valid `BranchSelection`. -/
abbrev BranchStrategy (m₀ n : ℕ) : Type :=
  (m : ℕ) → (A : Matrix (Fin m) (Fin n) ℚ) → (b : Fin m → ℚ) →
    (F : Matrix (Fin m) (Fin m₀) ℚ) → (N I : Finset (Fin m₀)) →
    (rem : Finset (Fin n)) → (I_cur : Finset (Fin m)) →
    rem.Nonempty → BranchSelection A rem I_cur

/-- Default deterministic branching strategy (eliminates the smallest remaining variable,
branching on lower bounds in ascending index order when bounded). -/
def defaultBranchStrategy (m₀ n : ℕ) : BranchStrategy m₀ n :=
  fun _m A _b _F _N _I rem I_cur hrem =>
    let j := rem.min' hrem
    if hLU : (lowerBounds A j).Nonempty ∧ (upperBounds A j).Nonempty then
      { var := j
        var_mem := Finset.min'_mem rem hrem
        side := some false
        side_valid := hLU
        order := ((lowerBounds A j) \ I_cur).sort (· ≤ ·)
        order_nodup := Finset.sort_nodup _ _
        order_mem := fun i => Finset.mem_sort (· ≤ ·) }
    else
      { var := j
        var_mem := Finset.min'_mem rem hrem
        side := none
        side_valid := hLU
        order := []
        order_nodup := List.nodup_nil
        order_mem := fun _ => by simp }

/-- Computable global-conflict row finder (Line 644 of Algorithm 1). -/
def findGlobalConflict {m m₀ n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (F : Matrix (Fin m) (Fin m₀) ℚ) : Option (Fin m) :=
  (List.finRange m).find? fun i => decide (IsGlobalConflict A b F i)

/-- Characterization of `findGlobalConflict` returning `some i`. -/
theorem findGlobalConflict_eq_some {m m₀ n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Matrix (Fin m) (Fin m₀) ℚ} {i : Fin m}
    (h : findGlobalConflict A b F = some i) :
    IsGlobalConflict A b F i := by
  have hdec := List.find?_some h
  exact of_decide_eq_true hdec

/-- Characterization of `findGlobalConflict` returning `none`. -/
theorem findGlobalConflict_eq_none {m m₀ n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Matrix (Fin m) (Fin m₀) ℚ} (h : findGlobalConflict A b F = none) (i : Fin m) :
    ¬ IsGlobalConflict A b F i := by
  intro hg
  have hnone := List.find?_eq_none.mp h i (List.mem_finRange i)
  exact hnone (decide_eq_true hg)

/-- Computable trivial-satisfiability predicate (`A = 0 ∧ b ≥ 0`, Line 641 of Algorithm 1). -/
def IsTrivialSat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Prop :=
  (∀ i : Fin m, ∀ j : Fin n, A i j = 0) ∧ (∀ i : Fin m, 0 ≤ b i)

/-- Characterization of `IsTrivialSat`. -/
theorem isTrivialSat_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} :
    IsTrivialSat A b ↔ (∀ i : Fin m, ∀ j : Fin n, A i j = 0) ∧ (∀ i : Fin m, 0 ≤ b i) := by
  rfl

/-- Computable decidability of `IsTrivialSat`. -/
instance instDecidableIsTrivialSat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    Decidable (IsTrivialSat A b) :=
  decidable_of_iff
    (((List.finRange m).all fun i =>
        (List.finRange n).all fun j => decide (A i j = 0)) &&
      ((List.finRange m).all fun i => decide (0 ≤ b i)) = true)
    (by
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
        decide_eq_true_eq, isTrivialSat_iff])

/-- Auxiliary loop traversing a list of bounded branch pivots for Algorithm 1a. -/
def fmplex1aLoop {m₀ m n : ℕ} (step : Fin m → FMplexResult m₀ n)
    (update : Fin m → (Fin n → ℚ) → (Fin n → ℚ)) : List (Fin m) → FMplexResult m₀ n
  | [] => .partialUnsat
  | i :: rest =>
    match step i with
    | .unsat K => .unsat K
    | .sat α => .sat (update i α)
    | .partialUnsat => fmplex1aLoop step update rest

/-- `fmplex1aLoop` on an empty pivot list returns `.partialUnsat`. -/
@[simp]
theorem fmplex1aLoop_nil {m₀ m n : ℕ} (step : Fin m → FMplexResult m₀ n)
    (update : Fin m → (Fin n → ℚ) → (Fin n → ℚ)) :
    fmplex1aLoop step update [] = .partialUnsat := by rfl

/-- `fmplex1aLoop` unfolding on a nonempty pivot list. -/
theorem fmplex1aLoop_cons {m₀ m n : ℕ} (step : Fin m → FMplexResult m₀ n)
    (update : Fin m → (Fin n → ℚ) → (Fin n → ℚ)) (i : Fin m) (rest : List (Fin m)) :
    fmplex1aLoop step update (i :: rest) =
      match step i with
      | .unsat K => .unsat K
      | .sat α => .sat (update i α)
      | .partialUnsat => fmplex1aLoop step update rest := by rfl

/-- Auxiliary loop traversing a list of bounded branch pivots for Algorithm 1b, threading the
ignored-constraint set `I_acc`. -/
def fmplex1bLoop {m₀ m n : ℕ} (bmap : Fin m → Fin m₀)
    (step : Fin m → Finset (Fin m₀) → FMplexResult m₀ n)
    (update : Fin m → (Fin n → ℚ) → (Fin n → ℚ)) :
    List (Fin m) → Finset (Fin m₀) → FMplexResult m₀ n
  | [], _ => .partialUnsat
  | i :: rest, I_acc =>
    match step i I_acc with
    | .unsat K => .unsat K
    | .sat α => .sat (update i α)
    | .partialUnsat => fmplex1bLoop bmap step update rest (insert (bmap i) I_acc)

/-- `fmplex1bLoop` on an empty pivot list returns `.partialUnsat`. -/
@[simp]
theorem fmplex1bLoop_nil {m₀ m n : ℕ} (bmap : Fin m → Fin m₀)
    (step : Fin m → Finset (Fin m₀) → FMplexResult m₀ n)
    (update : Fin m → (Fin n → ℚ) → (Fin n → ℚ)) (I_acc : Finset (Fin m₀)) :
    fmplex1bLoop bmap step update [] I_acc = .partialUnsat := by rfl

/-- `fmplex1bLoop` unfolding on a nonempty pivot list. -/
theorem fmplex1bLoop_cons {m₀ m n : ℕ} (bmap : Fin m → Fin m₀)
    (step : Fin m → Finset (Fin m₀) → FMplexResult m₀ n)
    (update : Fin m → (Fin n → ℚ) → (Fin n → ℚ)) (i : Fin m) (rest : List (Fin m))
    (I_acc : Finset (Fin m₀)) :
    fmplex1bLoop bmap step update (i :: rest) I_acc =
      match step i I_acc with
      | .unsat K => .unsat K
      | .sat α => .sat (update i α)
      | .partialUnsat => fmplex1bLoop bmap step update rest (insert (bmap i) I_acc) := by rfl

/-- Recursive engine for **Algorithm 1a** (`algo:fmplex1`, `main.tex:622-680`, plain parts). -/
def fmplex1aRec {m₀ n : ℕ} (strat : BranchStrategy m₀ n) :
    (m : ℕ) → Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → Matrix (Fin m) (Fin m₀) ℚ →
    Finset (Fin n) → FMplexResult m₀ n
  | m, A, b, F, rem =>
    if IsTrivialSat A b then
      .sat (fun _ => 0)
    else
      match findGlobalConflict A b F with
      | some i => .unsat (rowSupport (F i))
      | none =>
        if hrem : rem.Nonempty then
          let sel := strat m A b F ∅ ∅ rem ∅ hrem
          let rem' := rem.erase sel.var
          match sel.side with
          | none =>
            match fmplex1aRec strat (noBounds A sel.var).card
                (projMatrixUnbounded A sel.var * A) (projMatrixUnbounded A sel.var *ᵥ b)
                (projMatrixUnbounded A sel.var * F) rem' with
            | .unsat K => .unsat K
            | .sat α => .sat (Function.update α sel.var (unboundedWitnessRat A b sel.var α))
            | .partialUnsat => .partialUnsat
          | some _ =>
            fmplex1aLoop
              (fun i => fmplex1aRec strat (m - 1)
                (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                (projMatrix A sel.var i * F) rem')
              (fun i α => Function.update α sel.var (boundValRat A b sel.var i α))
              sel.order
        else
          .partialUnsat
termination_by _ _ _ _ rem => rem.card
decreasing_by all_goals exact Finset.card_erase_lt_of_mem sel.var_mem

/-- Unfolding equation for `fmplex1aRec`. -/
theorem fmplex1aRec_eq {m₀ n : ℕ} (strat : BranchStrategy m₀ n) (m : ℕ)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (F : Matrix (Fin m) (Fin m₀) ℚ)
    (rem : Finset (Fin n)) :
    fmplex1aRec strat m A b F rem =
      if IsTrivialSat A b then
        .sat (fun _ => 0)
      else
        match findGlobalConflict A b F with
        | some i => .unsat (rowSupport (F i))
        | none =>
          if hrem : rem.Nonempty then
            let sel := strat m A b F ∅ ∅ rem ∅ hrem
            let rem' := rem.erase sel.var
            match sel.side with
            | none =>
              match fmplex1aRec strat (noBounds A sel.var).card
                  (projMatrixUnbounded A sel.var * A) (projMatrixUnbounded A sel.var *ᵥ b)
                  (projMatrixUnbounded A sel.var * F) rem' with
              | .unsat K => .unsat K
              | .sat α => .sat (Function.update α sel.var (unboundedWitnessRat A b sel.var α))
              | .partialUnsat => .partialUnsat
            | some _ =>
              fmplex1aLoop
                (fun i => fmplex1aRec strat (m - 1)
                  (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                  (projMatrix A sel.var i * F) rem')
                (fun i α => Function.update α sel.var (boundValRat A b sel.var i α))
                sel.order
          else
            .partialUnsat := by
  rw [fmplex1aRec]
  rfl

/-- Top-level call `FMplex(A₀ x ≤ b₀)` to **Algorithm 1a** (`main.tex:597`). -/
def fmplex1a {m₀ n : ℕ} (strat : BranchStrategy m₀ n) (A₀ : Matrix (Fin m₀) (Fin n) ℚ)
    (b₀ : Fin m₀ → ℚ) : FMplexResult m₀ n :=
  fmplex1aRec strat m₀ A₀ b₀ 1 Finset.univ

/-- Unfolding equation for `fmplex1a`. -/
theorem fmplex1a_eq {m₀ n : ℕ} (strat : BranchStrategy m₀ n) (A₀ : Matrix (Fin m₀) (Fin n) ℚ)
    (b₀ : Fin m₀ → ℚ) :
    fmplex1a strat A₀ b₀ = fmplex1aRec strat m₀ A₀ b₀ 1 Finset.univ := by rfl

/-- Recursive engine for **Algorithm 1b** (`algo:leaving-out-bounds`, `main.tex:622-680`,
plain + framed parts). Tracks `N`, `I`, and the basis map `bmap : Fin m → Fin m₀` matching
`B_{N,F}` (proved below to coincide with Theorem 7 Part 2). -/
def fmplex1bRec {m₀ n : ℕ} (strat : BranchStrategy m₀ n) :
    (m : ℕ) → Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → Matrix (Fin m) (Fin m₀) ℚ →
    Finset (Fin m₀) → Finset (Fin m₀) → (Fin m → Fin m₀) → Finset (Fin n) → FMplexResult m₀ n
  | m, A, b, F, N, I, bmap, rem =>
    if IsTrivialSat A b then
      .sat (fun _ => 0)
    else
      match findGlobalConflict A b F with
      | some i => .unsat (rowSupport (F i))
      | none =>
        if hrem : rem.Nonempty then
          let I_cur : Finset (Fin m) := Finset.univ.filter fun r => bmap r ∈ I
          let sel := strat m A b F N I rem I_cur hrem
          let rem' := rem.erase sel.var
          match sel.side with
          | none =>
            match fmplex1bRec strat (noBounds A sel.var).card
                (projMatrixUnbounded A sel.var * A) (projMatrixUnbounded A sel.var *ᵥ b)
                (projMatrixUnbounded A sel.var * F) N I
                (fun k => bmap (unboundedParentRow A sel.var k)) rem' with
            | .unsat K => .unsat K
            | .sat α => .sat (Function.update α sel.var (unboundedWitnessRat A b sel.var α))
            | .partialUnsat => .partialUnsat
          | some _ =>
            fmplex1bLoop bmap
              (fun i I_acc => fmplex1bRec strat (m - 1)
                (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                (projMatrix A sel.var i * F) (insert (bmap i) N) I_acc
                (fun k => bmap (projParentRow i k)) rem')
              (fun i α => Function.update α sel.var (boundValRat A b sel.var i α))
              sel.order I
        else
          .partialUnsat
termination_by _ _ _ _ _ _ _ rem => rem.card
decreasing_by all_goals exact Finset.card_erase_lt_of_mem sel.var_mem

/-- Unfolding equation for `fmplex1bRec`. -/
theorem fmplex1bRec_eq {m₀ n : ℕ} (strat : BranchStrategy m₀ n) (m : ℕ)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (F : Matrix (Fin m) (Fin m₀) ℚ)
    (N I : Finset (Fin m₀)) (bmap : Fin m → Fin m₀) (rem : Finset (Fin n)) :
    fmplex1bRec strat m A b F N I bmap rem =
      if IsTrivialSat A b then
        .sat (fun _ => 0)
      else
        match findGlobalConflict A b F with
        | some i => .unsat (rowSupport (F i))
        | none =>
          if hrem : rem.Nonempty then
            let I_cur : Finset (Fin m) := Finset.univ.filter fun r => bmap r ∈ I
            let sel := strat m A b F N I rem I_cur hrem
            let rem' := rem.erase sel.var
            match sel.side with
            | none =>
              match fmplex1bRec strat (noBounds A sel.var).card
                  (projMatrixUnbounded A sel.var * A) (projMatrixUnbounded A sel.var *ᵥ b)
                  (projMatrixUnbounded A sel.var * F) N I
                  (fun k => bmap (unboundedParentRow A sel.var k)) rem' with
              | .unsat K => .unsat K
              | .sat α => .sat (Function.update α sel.var (unboundedWitnessRat A b sel.var α))
              | .partialUnsat => .partialUnsat
            | some _ =>
              fmplex1bLoop bmap
                (fun i I_acc => fmplex1bRec strat (m - 1)
                  (projMatrix A sel.var i * A) (projMatrix A sel.var i *ᵥ b)
                  (projMatrix A sel.var i * F) (insert (bmap i) N) I_acc
                  (fun k => bmap (projParentRow i k)) rem')
                (fun i α => Function.update α sel.var (boundValRat A b sel.var i α))
                sel.order I
          else
            .partialUnsat := by
  rw [fmplex1bRec]
  rfl

/-- Top-level call `FMplex(A₀ x ≤ b₀)` to **Algorithm 1b** (`main.tex:622-680`). -/
def fmplex1b {m₀ n : ℕ} (strat : BranchStrategy m₀ n) (A₀ : Matrix (Fin m₀) (Fin n) ℚ)
    (b₀ : Fin m₀ → ℚ) : FMplexResult m₀ n :=
  fmplex1bRec strat m₀ A₀ b₀ 1 ∅ ∅ id Finset.univ

/-- Unfolding equation for `fmplex1b`. -/
theorem fmplex1b_eq {m₀ n : ℕ} (strat : BranchStrategy m₀ n) (A₀ : Matrix (Fin m₀) (Fin n) ℚ)
    (b₀ : Fin m₀ → ℚ) :
    fmplex1b strat A₀ b₀ = fmplex1bRec strat m₀ A₀ b₀ 1 ∅ ∅ id Finset.univ := by rfl

/-! ### Valid Call States & Theorem 7 (`thm:basis-nonbasis-correspondence`) -/

/-- Structural invariants satisfied by every call in the recursion tree of Algorithms 1a, 1b,
and 1c starting from root `(A₀, b₀, 1, ∅, id, univ)`. -/
structure ValidState {m₀ n : ℕ} (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ)
    {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (F : Matrix (Fin m) (Fin m₀) ℚ)
    (N : Finset (Fin m₀)) (bmap : Fin m → Fin m₀) (rem : Finset (Fin n)) : Prop where
  /-- `F A₀ = A`. -/
  mul_mat : F * A₀ = A
  /-- `F b₀ = b`. -/
  mul_rhs : F *ᵥ b₀ = b
  /-- Already-eliminated columns vanish identically in `A`. -/
  col_zero : ∀ j ∉ rem, ∀ r : Fin m, A r j = 0
  /-- `bmap` is injective (`B_{N,F}`). -/
  bmap_inj : Function.Injective bmap
  /-- `bmap` avoids the non-basis `N`. -/
  bmap_not_mem : ∀ r : Fin m, bmap r ∉ N
  /-- Positive diagonal entry `F_{r, bmap r} > 0`. -/
  comb_bmap_pos : ∀ r : Fin m, 0 < F r (bmap r)
  /-- Support of row `r` of `F` lies inside `N ∪ {bmap r}`. -/
  comb_supp : ∀ r : Fin m, ∀ t : Fin m₀, F r t ≠ 0 → t = bmap r ∨ t ∈ N
  /-- Exact solution projection invariant (strong form of Theorem 7 Part 1). -/
  sol_iff : ∀ α : Fin n → ℝ, SatisfiesReal A b α ↔
    ∃ β : Fin n → ℝ, (∀ k ∈ rem, β k = α k) ∧ SatisfiesReal A₀ b₀ β ∧ SatisfiesEqReal A₀ b₀ N β
  /-- Non-basis rows of `A₀` are linearly independent on the eliminated columns. -/
  nonBasis_indep : ∀ w : Fin m₀ → ℚ, (∀ k, w k ≠ 0 → k ∈ N) →
    (∀ j ∉ rem, (w ᵥ* A₀) j = 0) → w = 0

/-- Support outside `N` of row `r` in a `ValidState` is the singleton `{bmap r}`
(Theorem 7 Part 2, `main.tex:707-708`). -/
theorem ValidState.rowSupport_sdiff {m₀ m n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ}
    {b₀ : Fin m₀ → ℚ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Matrix (Fin m) (Fin m₀) ℚ} {N : Finset (Fin m₀)} {bmap : Fin m → Fin m₀}
    {rem : Finset (Fin n)} (h : ValidState A₀ b₀ A b F N bmap rem) (r : Fin m) :
    rowSupport (F r) \ N = {bmap r} := by
  ext t
  simp only [Finset.mem_sdiff, mem_rowSupport, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, hnotN⟩
    exact (h.comb_supp r t hne).resolve_right hnotN
  · rintro rfl
    exact ⟨(h.comb_bmap_pos r).ne', h.bmap_not_mem r⟩

/-- Key identity in a `ValidState`: whenever `β` satisfies `A₀[N] β = b₀[N]`, row `r` of
`A β - b` is a positive multiple `F_{r, bmap r}` of row `bmap r` of `A₀ β - b₀`. -/
theorem ValidState.evalMat_sub_eq_of_eq {m₀ m n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ}
    {b₀ : Fin m₀ → ℚ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Matrix (Fin m) (Fin m₀) ℚ} {N : Finset (Fin m₀)} {bmap : Fin m → Fin m₀}
    {rem : Finset (Fin n)} (h : ValidState A₀ b₀ A b F N bmap rem)
    {β : Fin n → ℝ} (hβ : SatisfiesEqReal A₀ b₀ N β) (r : Fin m) :
    evalMat A β r - evalRhs b r =
      (F r (bmap r) : ℝ) * (evalMat A₀ β (bmap r) - evalRhs b₀ (bmap r)) := by
  rw [← h.mul_mat, ← h.mul_rhs, evalMat_mul, evalRhs_mulVec]
  change (∑ t : Fin m₀, (F r t : ℝ) * evalMat A₀ β t) -
      (∑ t : Fin m₀, (F r t : ℝ) * evalRhs b₀ t) = _
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ t : Fin m₀,
      (F r t : ℝ) * evalMat A₀ β t - (F r t : ℝ) * evalRhs b₀ t =
        (F r t : ℝ) * (evalMat A₀ β t - evalRhs b₀ t) := fun t => by ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single (bmap r)]
  · intro t _ hne
    by_cases hFt : F r t = 0
    · simp [hFt]
    · have htN : t ∈ N := (h.comb_supp r t hFt).resolve_left hne
      rw [satisfiesEqReal_iff.mp hβ t htN, sub_self, mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- Helper: if two assignments agree on `rem`, they give the same `evalMat A` value. -/
theorem ValidState.evalMat_congr {m₀ m n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ}
    {b₀ : Fin m₀ → ℚ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Matrix (Fin m) (Fin m₀) ℚ} {N : Finset (Fin m₀)} {bmap : Fin m → Fin m₀}
    {rem : Finset (Fin n)} (h : ValidState A₀ b₀ A b F N bmap rem)
    {α β : Fin n → ℝ} (hagree : ∀ k ∈ rem, β k = α k) (r : Fin m) :
    evalMat A β r = evalMat A α r := by
  rw [evalMat_apply, evalMat_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ rem
  · rw [hagree k hk]
  · rw [h.col_zero k hk r]; simp

/-- Root state `(A₀, b₀, 1, ∅, id, univ)` is a `ValidState`. -/
theorem validState_root {m₀ n : ℕ} (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    ValidState A₀ b₀ A₀ b₀ 1 ∅ id Finset.univ where
  mul_mat := Matrix.one_mul A₀
  mul_rhs := Matrix.one_mulVec b₀
  col_zero := fun j hj => (hj (Finset.mem_univ j)).elim
  bmap_inj := Function.injective_id
  bmap_not_mem := fun _ => Finset.notMem_empty _
  comb_bmap_pos := fun r => by
    change 0 < (1 : Matrix (Fin m₀) (Fin m₀) ℚ) r r
    simp
  comb_supp := fun r t hne => by
    left
    by_contra hne'
    exact hne (Matrix.one_apply_ne' hne')
  sol_iff := fun α => by
    constructor
    · intro hα
      exact ⟨α, fun _ _ => rfl, hα,
        satisfiesEqReal_iff.mpr fun _ hi => (Finset.notMem_empty _ hi).elim⟩
    · rintro ⟨β, hagree, hβ, _⟩
      have heq : β = α := funext fun k => hagree k (Finset.mem_univ k)
      rwa [← heq]
  nonBasis_indep := fun w hw _ => funext fun k =>
    by_contra fun hne => Finset.notMem_empty k (hw k hne)

/-- Bounded step preserves `ValidState`. -/
theorem ValidState.step_bounded {m₀ m n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ}
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {F : Matrix (Fin m) (Fin m₀) ℚ}
    {N : Finset (Fin m₀)} {bmap : Fin m → Fin m₀} {rem : Finset (Fin n)}
    (h : ValidState A₀ b₀ A b F N bmap rem) {j : Fin n} (hj : j ∈ rem) {i : Fin m}
    (hi : A i j ≠ 0) :
    ValidState A₀ b₀ (projMatrix A j i * A) (projMatrix A j i *ᵥ b)
      (projMatrix A j i * F) (insert (bmap i) N) (fun k => bmap (projParentRow i k))
      (rem.erase j) where
  mul_mat := by rw [Matrix.mul_assoc, h.mul_mat]
  mul_rhs := by rw [← mulVec_mulVec, h.mul_rhs]
  col_zero := fun l hl k => by
    by_cases hlj : l = j
    · subst hlj
      exact projMatrix_mul_col_self hi k
    · have hl' : l ∉ rem := fun hmem => hl (Finset.mem_erase.mpr ⟨hlj, hmem⟩)
      exact projMatrix_mul_col_zero i (h.col_zero l hl') k
  bmap_inj := h.bmap_inj.comp (projParentRow_injective i)
  bmap_not_mem := fun k hmem => by
    rcases Finset.mem_insert.mp hmem with heq | hN
    · exact projParentRow_ne i k (h.bmap_inj heq)
    · exact h.bmap_not_mem (projParentRow i k) hN
  comb_bmap_pos := fun k => by
    set r := projParentRow i k
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · exact mul_pos (projMatrix_self_pos A j i k) (h.comb_bmap_pos r)
    · intro t _ htr
      by_cases hti : t = i
      · subst hti
        have hFi : F t (bmap r) = 0 := by
          by_contra hne
          rcases h.comb_supp t (bmap r) hne with heq | hN
          · exact htr (h.bmap_inj heq).symm
          · exact h.bmap_not_mem r hN
        rw [hFi, mul_zero]
      · rw [projMatrix_eq_zero_of_ne A j i k hti htr, zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  comb_supp := fun k t hne => by
    set r := projParentRow i k
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨htr, htN'⟩
    have hti : t ≠ bmap i := fun heq => htN' (Finset.mem_insert_self _ _ |> fun h0 => heq ▸ h0)
    have htN : t ∉ N := fun hmem => htN' (Finset.mem_insert_of_mem hmem)
    have hFi : F i t = 0 := by
      by_contra hFne
      rcases h.comb_supp i t hFne with heq | hmem
      · exact hti heq
      · exact htN hmem
    have hFr : F r t = 0 := by
      by_contra hFne
      rcases h.comb_supp r t hFne with heq | hmem
      · exact htr heq
      · exact htN hmem
    have hsum0 : (projMatrix A j i * F) k t = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hsi : s = i
      · subst hsi; rw [hFi, mul_zero]
      · by_cases hsr : s = r
        · subst hsr; rw [hFr, mul_zero]
        · rw [projMatrix_eq_zero_of_ne A j i k hsi hsr, zero_mul]
    exact hne hsum0
  sol_iff := fun α => by
    rw [restrictedProj_satisfies_iff hi α]
    constructor
    · rintro ⟨r, hsat, htight⟩
      obtain ⟨β, hagree, hβsat, hβeq⟩ := (h.sol_iff (Function.update α j r)).mp hsat
      refine ⟨β, fun k hk => ?_, hβsat, satisfiesEqReal_iff.mpr fun t ht => ?_⟩
      · have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        have hkrem : k ∈ rem := Finset.mem_of_mem_erase hk
        rw [hagree k hkrem, Function.update_of_ne hkj]
      · rcases Finset.mem_insert.mp ht with rfl | htN
        · have hAβ : evalMat A β i = evalRhs b i := by
            rw [h.evalMat_congr hagree i, htight]
          have hmagic := h.evalMat_sub_eq_of_eq hβeq i
          rw [hAβ, sub_self] at hmagic
          have hpos : (0 : ℝ) < (F i (bmap i) : ℝ) := Rat.cast_pos.mpr (h.comb_bmap_pos i)
          have hsub0 : evalMat A₀ β (bmap i) - evalRhs b₀ (bmap i) = 0 :=
            (mul_eq_zero.mp hmagic.symm).resolve_left hpos.ne'
          linarith
        · exact satisfiesEqReal_iff.mp hβeq t htN
    · rintro ⟨β, hagree, hβsat, hβeq'⟩
      have hβeq : SatisfiesEqReal A₀ b₀ N β :=
        satisfiesEqReal_iff.mpr fun t ht =>
          satisfiesEqReal_iff.mp hβeq' t (Finset.mem_insert_of_mem ht)
      have hagree_upd : ∀ k ∈ rem, β k = Function.update α j (β j) k := by
        intro k hk
        by_cases hkj : k = j
        · subst hkj; simp
        · rw [Function.update_of_ne hkj]
          exact hagree k (Finset.mem_erase.mpr ⟨hkj, hk⟩)
      have hsat_upd : SatisfiesReal A b (Function.update α j (β j)) :=
        (h.sol_iff _).mpr ⟨β, hagree_upd, hβsat, hβeq⟩
      refine ⟨β j, hsat_upd, ?_⟩
      rw [← h.evalMat_congr hagree_upd i]
      have hmagic := h.evalMat_sub_eq_of_eq hβeq i
      have hbi : evalMat A₀ β (bmap i) = evalRhs b₀ (bmap i) :=
        satisfiesEqReal_iff.mp hβeq' (bmap i) (Finset.mem_insert_self _ _)
      rw [hbi, sub_self, mul_zero] at hmagic
      linarith
  nonBasis_indep := fun w hw hw0 => by
    set c : ℚ := w (bmap i) / F i (bmap i)
    set w' : Fin m₀ → ℚ := w - c • F i
    have hw'bi : w' (bmap i) = 0 := by
      simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
      rw [div_mul_cancel₀ _ (h.comb_bmap_pos i).ne', sub_self]
    have hw'_supp : ∀ k, w' k ≠ 0 → k ∈ N := by
      intro k hk
      by_contra hnotN
      have hkbi : k ≠ bmap i := fun heq => hk (heq ▸ hw'bi)
      have hwk : w k = 0 := by
        by_contra hne
        rcases Finset.mem_insert.mp (hw k hne) with heq | hmem
        · exact hkbi heq
        · exact hnotN hmem
      have hFik : F i k = 0 := by
        by_contra hne
        rcases h.comb_supp i k hne with heq | hmem
        · exact hkbi heq
        · exact hnotN hmem
      exact hk (by simp [w', hwk, hFik])
    have hw'0 : ∀ l ∉ rem, (w' ᵥ* A₀) l = 0 := by
      intro l hl
      have hl' : l ∉ rem.erase j := fun hmem => hl (Finset.mem_of_mem_erase hmem)
      have hwl : (w ᵥ* A₀) l = 0 := hw0 l hl'
      have hFl : (F i ᵥ* A₀) l = A i l := by
        rw [← h.mul_mat]
        rfl
      have hAil : A i l = 0 := h.col_zero l hl i
      simp [w', sub_vecMul, smul_vecMul, hwl, hFl, hAil]
    have hw'eq : w' = 0 := h.nonBasis_indep w' hw'_supp hw'0
    have hw_eq : w = c • F i := by
      funext k
      have hk := congr_fun hw'eq k
      simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
      linarith
    have hwj : (w ᵥ* A₀) j = 0 := hw0 j (Finset.notMem_erase j rem)
    rw [hw_eq, smul_vecMul, Pi.smul_apply, smul_eq_mul] at hwj
    have hFij : (F i ᵥ* A₀) j = A i j := by
      rw [← h.mul_mat]
      rfl
    rw [hFij] at hwj
    have hc0 : c = 0 := (mul_eq_zero.mp hwj).resolve_right hi
    rw [hw_eq, hc0, zero_smul]

/-- Unbounded step preserves `ValidState`. -/
theorem ValidState.step_unbounded {m₀ m n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ}
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {F : Matrix (Fin m) (Fin m₀) ℚ}
    {N : Finset (Fin m₀)} {bmap : Fin m → Fin m₀} {rem : Finset (Fin n)}
    (h : ValidState A₀ b₀ A b F N bmap rem) {j : Fin n}
    (hunb : ¬ ((lowerBounds A j).Nonempty ∧ (upperBounds A j).Nonempty)) :
    ValidState A₀ b₀ (projMatrixUnbounded A j * A) (projMatrixUnbounded A j *ᵥ b)
      (projMatrixUnbounded A j * F) N (fun k => bmap (unboundedParentRow A j k))
      (rem.erase j) where
  mul_mat := by rw [Matrix.mul_assoc, h.mul_mat]
  mul_rhs := by rw [← mulVec_mulVec, h.mul_rhs]
  col_zero := fun l hl k => by
    by_cases hlj : l = j
    · rw [hlj]
      exact projMatrixUnbounded_mul_col_self A j k
    · have hl' : l ∉ rem := fun hmem => hl (Finset.mem_erase.mpr ⟨hlj, hmem⟩)
      exact projMatrixUnbounded_mul_col_zero (h.col_zero l hl') k
  bmap_inj := h.bmap_inj.comp (unboundedParentRow_injective A j)
  bmap_not_mem := fun k => h.bmap_not_mem (unboundedParentRow A j k)
  comb_bmap_pos := fun k => by
    have hrow : (projMatrixUnbounded A j * F) k = F (unboundedParentRow A j k) := by
      funext t
      change projMatrixUnbounded A j k ⬝ᵥ (fun r => F r t) = _
      rw [projMatrixUnbounded_row, single_dotProduct, one_mul]
    rw [hrow]
    exact h.comb_bmap_pos (unboundedParentRow A j k)
  comb_supp := fun k t hne => by
    have hrow : (projMatrixUnbounded A j * F) k = F (unboundedParentRow A j k) := by
      funext t'
      change projMatrixUnbounded A j k ⬝ᵥ (fun r => F r t') = _
      rw [projMatrixUnbounded_row, single_dotProduct, one_mul]
    rw [hrow] at hne
    exact h.comb_supp (unboundedParentRow A j k) t hne
  sol_iff := fun α => by
    rw [restrictedProjUnbounded_satisfies_iff hunb α]
    constructor
    · rintro ⟨r, hsat⟩
      obtain ⟨β, hagree, hβsat, hβeq⟩ := (h.sol_iff (Function.update α j r)).mp hsat
      refine ⟨β, fun k hk => ?_, hβsat, hβeq⟩
      rw [hagree k (Finset.mem_of_mem_erase hk), Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    · rintro ⟨β, hagree, hβsat, hβeq⟩
      refine ⟨β j, (h.sol_iff _).mpr ⟨β, fun k hk => ?_, hβsat, hβeq⟩⟩
      by_cases hkj : k = j
      · subst hkj; simp
      · rw [Function.update_of_ne hkj]
        exact hagree k (Finset.mem_erase.mpr ⟨hkj, hk⟩)
  nonBasis_indep := fun w hw hw0 =>
    h.nonBasis_indep w hw fun l hl => hw0 l fun hmem => hl (Finset.mem_of_mem_erase hmem)

/-- A global conflict row at any `ValidState` produces a minimal unsatisfiable subset of the
input system (`main.tex:610`). -/
theorem globalConflict_is_minimalUnsat {m₀ m n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ}
    {b₀ : Fin m₀ → ℚ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Matrix (Fin m) (Fin m₀) ℚ} {N : Finset (Fin m₀)} {bmap : Fin m → Fin m₀}
    {rem : Finset (Fin n)} (h : ValidState A₀ b₀ A b F N bmap rem) {i : Fin m}
    (hg : IsGlobalConflict A b F i) :
    IsMinimalUnsat A₀ b₀ (rowSupport (F i)) := by
  rcases isGlobalConflict_iff.mp hg with ⟨⟨hAi0, hbi⟩, hFi_nonneg⟩
  have hFiA : F i ᵥ* A₀ = 0 := by
    funext j
    have hmul : (F i ᵥ* A₀) j = (F * A₀) i j := rfl
    rw [hmul, h.mul_mat, hAi0 j]
    rfl
  have hFib : F i ⬝ᵥ b₀ < 0 := by
    have hmul : F i ⬝ᵥ b₀ = (F *ᵥ b₀) i := rfl
    rwa [hmul, h.mul_rhs]
  rw [isMinimalUnsat_iff]
  refine ⟨not_satisfiable_subMatrix_of_farkas hFi_nonneg (fun k hk => mem_rowSupport.mpr hk)
    hFiA hFib, fun K' hK' => ?_⟩
  by_contra hunsat'
  obtain ⟨uS, huS_nonneg, huSA, huSb⟩ :=
    (farkas_lemma_unsat (subMatrix A₀ K') (subVec b₀ K')).mp hunsat'
  let u : Fin m₀ → ℚ := fun k => if hk : k ∈ K' then uS ⟨k, hk⟩ else 0
  have hu_nonneg : ∀ k, 0 ≤ u k := fun k => by
    dsimp [u]
    split_ifs with hk
    · exact huS_nonneg ⟨k, hk⟩
    · exact le_refl 0
  have hu_supp : ∀ k, u k ≠ 0 → k ∈ K' := fun k hk => by
    by_contra hnot; exact hk (by simp [u, hnot])
  have huA : u ᵥ* A₀ = 0 := by
    funext j
    have hj := congr_fun huSA j
    simp only [vecMul, dotProduct, Pi.zero_apply] at hj ⊢
    rw [← hj]
    calc ∑ t : Fin m₀, u t * A₀ t j
        = ∑ t ∈ K', u t * A₀ t j := by
          refine (Finset.sum_subset (Finset.subset_univ K') fun t _ ht => ?_).symm
          simp [u, ht]
      _ = ∑ t : K', uS t * subMatrix A₀ K' t j := by
          rw [← Finset.sum_coe_sort K' (fun t => u t * A₀ t j)]
          refine Finset.sum_congr rfl fun t _ => by simp [u, t.2]
  have hub : u ⬝ᵥ b₀ < 0 := by
    have hdot : u ⬝ᵥ b₀ = uS ⬝ᵥ subVec b₀ K' := by
      simp only [dotProduct]
      calc ∑ t : Fin m₀, u t * b₀ t
          = ∑ t ∈ K', u t * b₀ t := by
            refine (Finset.sum_subset (Finset.subset_univ K') fun t _ ht => ?_).symm
            simp [u, ht]
        _ = ∑ t : K', uS t * subVec b₀ K' t := by
            rw [← Finset.sum_coe_sort K' (fun t => u t * b₀ t)]
            refine Finset.sum_congr rfl fun t _ => by simp [u, t.2]
    linarith
  set c : ℚ := u (bmap i) / F i (bmap i)
  set w : Fin m₀ → ℚ := u - c • F i
  have hw_bi : w (bmap i) = 0 := by
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
    rw [div_mul_cancel₀ _ (h.comb_bmap_pos i).ne', sub_self]
  have hw_supp : ∀ k, w k ≠ 0 → k ∈ N := by
    intro k hk
    by_contra hnotN
    have hkbi : k ≠ bmap i := fun heq => hk (heq ▸ hw_bi)
    have hFk : F i k = 0 := by
      by_contra hne
      rcases h.comb_supp i k hne with heq | hmem
      · exact hkbi heq
      · exact hnotN hmem
    have huk : u k = 0 := by
      by_contra hne
      have hk_in_supp : k ∈ rowSupport (F i) := hK'.subset (hu_supp k hne)
      exact mem_rowSupport.mp hk_in_supp hFk
    exact hk (by simp [w, huk, hFk])
  have hwA : w ᵥ* A₀ = 0 := by simp [w, sub_vecMul, smul_vecMul, huA, hFiA]
  have hw0 : w = 0 := h.nonBasis_indep w hw_supp (fun j _ => congr_fun hwA j)
  have hu_eq : u = c • F i := by
    funext k
    have hk := congr_fun hw0 k
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
    linarith
  have hc_pos : 0 < c := by
    rcases lt_or_eq_of_le (div_nonneg (hu_nonneg (bmap i)) (h.comb_bmap_pos i).le) with hp | hz
    · exact hp
    · exfalso
      have hc0 : c = 0 := hz.symm
      have : u = 0 := by rw [hu_eq, hc0, zero_smul]
      rw [this, zero_dotProduct] at hub
      exact lt_irrefl 0 hub
  have hsub_eq : rowSupport (F i) ⊆ K' := by
    intro k hk
    have hFk : F i k ≠ 0 := mem_rowSupport.mp hk
    have huk : u k ≠ 0 := by
      rw [hu_eq, Pi.smul_apply, smul_eq_mul]
      exact mul_ne_zero hc_pos.ne' hFk
    exact hu_supp k huk
  exact hK'.not_subset hsub_eq

/-! ### Recursion Tree of Algorithm 1a & Theorem 7 (`main.tex:700-720`) -/

/-- Exact calls in the recursion tree of `fmplex1a strat A₀ b₀`. -/
inductive InTree1a {m₀ n : ℕ} (strat : BranchStrategy m₀ n)
    (A₀ : Matrix (Fin m₀) (Fin n) ℚ) (b₀ : Fin m₀ → ℚ) :
    (m : ℕ) → Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → Matrix (Fin m) (Fin m₀) ℚ →
    Finset (Fin n) → Prop
  | root : InTree1a strat A₀ b₀ m₀ A₀ b₀ 1 Finset.univ
  | child_unbounded {m : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
      {F : Matrix (Fin m) (Fin m₀) ℚ} {rem : Finset (Fin n)}
      (hpar : InTree1a strat A₀ b₀ m A b F rem)
      (hnot_triv : ¬ ((∀ i j, A i j = 0) ∧ (∀ i, 0 ≤ b i)))
      (hnot_gc : findGlobalConflict A b F = none)
      (hrem : rem.Nonempty)
      (hside : (strat m A b F ∅ ∅ rem ∅ hrem).side = none) :
      InTree1a strat A₀ b₀ (noBounds A (strat m A b F ∅ ∅ rem ∅ hrem).var).card
        (projMatrixUnbounded A (strat m A b F ∅ ∅ rem ∅ hrem).var * A)
        (projMatrixUnbounded A (strat m A b F ∅ ∅ rem ∅ hrem).var *ᵥ b)
        (projMatrixUnbounded A (strat m A b F ∅ ∅ rem ∅ hrem).var * F)
        (rem.erase (strat m A b F ∅ ∅ rem ∅ hrem).var)
  | child_bounded {m : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
      {F : Matrix (Fin m) (Fin m₀) ℚ} {rem : Finset (Fin n)}
      (hpar : InTree1a strat A₀ b₀ m A b F rem)
      (hnot_triv : ¬ ((∀ i j, A i j = 0) ∧ (∀ i, 0 ≤ b i)))
      (hnot_gc : findGlobalConflict A b F = none)
      (hrem : rem.Nonempty)
      {sideb : Bool} (hside : (strat m A b F ∅ ∅ rem ∅ hrem).side = some sideb)
      {i : Fin m} (hi : i ∈ (strat m A b F ∅ ∅ rem ∅ hrem).order) :
      InTree1a strat A₀ b₀ (m - 1)
        (projMatrix A (strat m A b F ∅ ∅ rem ∅ hrem).var i * A)
        (projMatrix A (strat m A b F ∅ ∅ rem ∅ hrem).var i *ᵥ b)
        (projMatrix A (strat m A b F ∅ ∅ rem ∅ hrem).var i * F)
        (rem.erase (strat m A b F ∅ ∅ rem ∅ hrem).var)

/-- Every call in `InTree1a` admits a non-basis `N` and basis map `bmap` forming a `ValidState`. -/
theorem inTree1a_validState {m₀ m n : ℕ} {strat : BranchStrategy m₀ n}
    {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ}
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {F : Matrix (Fin m) (Fin m₀) ℚ}
    {rem : Finset (Fin n)} (h : InTree1a strat A₀ b₀ m A b F rem) :
    ∃ (N : Finset (Fin m₀)) (bmap : Fin m → Fin m₀), ValidState A₀ b₀ A b F N bmap rem := by
  induction h with
  | root => exact ⟨∅, id, validState_root A₀ b₀⟩
  | @child_unbounded m' A' b' F' rem' _ _ _ hrem hside ih =>
    obtain ⟨N, bmap, hv⟩ := ih
    let sel := strat m' A' b' F' ∅ ∅ rem' ∅ hrem
    have hunb : ¬ ((lowerBounds A' sel.var).Nonempty ∧ (upperBounds A' sel.var).Nonempty) := by
      have hsv := sel.side_valid
      simpa [sel, hside] using hsv
    exact ⟨N, fun k => bmap (unboundedParentRow A' sel.var k), hv.step_unbounded hunb⟩
  | @child_bounded m' A' b' F' rem' _ _ _ hrem _ _ i hi ih =>
    obtain ⟨N, bmap, hv⟩ := ih
    let sel := strat m' A' b' F' ∅ ∅ rem' ∅ hrem
    have hj := sel.var_mem
    have hne := branchSelection_coeff_ne_zero sel hi
    exact ⟨insert (bmap i) N, fun k => bmap (projParentRow i k), hv.step_bounded hj hne⟩

/-- **Theorem 7 (Basis–Non-Basis Correspondence)** (`thm:basis-nonbasis-correspondence`,
`main.tex:700-720`):
For every call `FMplex(A₀ x ≤ b₀; A x ≤ b, F)` in the recursion tree of `FMplex(A₀ x ≤ b₀)`
(Algorithm 1a), there exists a non-basis `N ⊆ Fin m₀` such that:
1. `A x ≤ b` is satisfiable iff `(A₀ x ≤ b₀) ∧ (A₀[N] x = b₀[N])` is satisfiable;
2. there exists an injective mapping `B : Fin m → Fin m₀` with
   `{B i} = {i' | F_{i, i'} ≠ 0} \ N` for every `i : Fin m`. -/
theorem basis_nonbasis_correspondence {m₀ m n : ℕ} {strat : BranchStrategy m₀ n}
    {A₀ : Matrix (Fin m₀) (Fin n) ℚ} {b₀ : Fin m₀ → ℚ}
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {F : Matrix (Fin m) (Fin m₀) ℚ}
    {rem : Finset (Fin n)} (hcall : InTree1a strat A₀ b₀ m A b F rem) :
    ∃ N : Finset (Fin m₀),
      (IsSatisfiable A b ↔
        ∃ α : Fin n → ℝ, SatisfiesReal A₀ b₀ α ∧ SatisfiesEqReal A₀ b₀ N α) ∧
      ∃ B : Fin m → Fin m₀, Function.Injective B ∧
        ∀ i : Fin m, rowSupport (F i) \ N = {B i} := by
  obtain ⟨N, bmap, hv⟩ := inTree1a_validState hcall
  refine ⟨N, ?_, bmap, hv.bmap_inj, hv.rowSupport_sdiff⟩
  rw [isSatisfiable_iff]
  constructor
  · rintro ⟨α, hα⟩
    obtain ⟨β, _, hβsat, hβeq⟩ := (hv.sol_iff α).mp hα
    exact ⟨β, hβsat, hβeq⟩
  · rintro ⟨β, hβsat, hβeq⟩
    exact ⟨β, (hv.sol_iff β).mpr ⟨β, fun _ _ => rfl, hβsat, hβeq⟩⟩

end Papers.arxiv_2310_00995
