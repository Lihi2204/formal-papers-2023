module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvári, "Covering shrinking
   polynomials by quasi progressions", arXiv:2302.00408, https://arxiv.org/abs/2302.00408, DOI:
   https://doi.org/10.1007/s11139-024-00997-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00408/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Covering Shrinking Polynomials by Quasi-Progressions: Definitions (`arXiv:2302.00408`)

This module introduces the foundational definitions and basic structural API for Sections 1–2 of
Norbert Hegyvári, *Covering shrinking polynomials by quasi progressions* (`arXiv:2302.00408`,
`main.tex`). All declarations live in `Papers.arxiv_2302_00408`.

## Main declarations

- **Squares and arithmetic progression coverings (Section 1)**:
  - `squaresUpTo`, `squaresUpTo_def`, `mem_squaresUpTo`, `mem_squaresUpTo_iff_isSquare`,
    `card_squaresUpTo`, `squaresUpTo_subset_Icc`, `squaresUpTo_zero`, `squaresUpTo_one`,
    `squaresUpTo_four`, `squaresUpTo_mono`
  - `arithProg`, `arithProg_def`, `mem_arithProg`, `card_arithProg_of_pos`, `arithProg_zero_len`,
    `arithProg_one_len`
  - `IsSquareArithProgCover`, `isSquareArithProgCover_interval`,
    `exists_isSquareArithProgCover_of_nonneg_step`, `erdosSquareCoverCost`,
    `erdosSquareCoverCost_eq_sInf_nonneg_step`, `exists_isSquareArithProgCover_eq_cost`,
    `erdosSquareCoverCost_pos`, `erdosSquareCoverCost_le_self`, `erdosSquareCoverCost_one`
- **Quasi-progressions and step-pair covers (Section 2)**:
  - `consecutiveGaps`, `consecutiveGaps_def`, `length_consecutiveGaps`, `consecutiveGaps_empty`,
    `consecutiveGaps_singleton`, `consecutiveGaps_pair`, `one_le_of_mem_consecutiveGaps`,
    `min'_add_sum_consecutiveGaps`, `card_sub_one_mul_le_max'_sub_min'`, `sort_toFinset_of_sorted`,
    `consecutiveGaps_toFinset_of_sorted`, `card_toFinset_of_sorted`
  - `IsQuasiProgOfOrder`, `IsStepPairQuasiProg`, `IsStepPairQuasiProg.isQuasiProgOfOrder_one`,
    `IsStepPairQuasiProg.isQuasiProgOfOrder_two`, `isStepPairQuasiProg_singleton`,
    `isStepPairQuasiProg_Icc`, `exists_isStepPairQuasiProg_iff_pos`
  - `IsBoundedStepPairQuasiProg`, `IsBoundedStepPairQuasiProg.mono`,
    `isBoundedStepPairQuasiProg_singleton`, `isBoundedStepPairQuasiProg_Icc`,
    `exists_isBoundedStepPairQuasiProg_iff_pos`,
    `IsBoundedStepPairQuasiProg.exists_arithProg_partition`
  - `IsQuasiProgSquareCover`, `quasiProgSquareCoverCost`,
    `quasiProgSquareCoverCost_le_erdosSquareCoverCost`, `quasiProgSquareCoverCost_eq_sInf_pos`

## Source correspondence

- `main.tex` Section 1 (lines 98–135): `squaresUpTo`, `arithProg`,
  `IsSquareArithProgCover`, `erdosSquareCoverCost`.
- `main.tex` Section 2 (lines 174–184): `consecutiveGaps`,
  `IsQuasiProgOfOrder`, `IsStepPairQuasiProg`, `IsBoundedStepPairQuasiProg`,
  `IsQuasiProgSquareCover`, `quasiProgSquareCoverCost`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00408

/-! ### Section 1: Squares and Arithmetic Progression Coverings -/


private lemma sInf_eq_of_cover_le {A B : Set ℕ} (hAB : A ⊆ B)
    (hnorm : ∀ S ∈ B, ∃ S' ∈ A, S' ≤ S) : sInf A = sInf B := by
  rcases Set.eq_empty_or_nonempty A with hA | hA
  · have hB : B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun S hS ↦ by
      obtain ⟨S', hS', _⟩ := hnorm S hS
      exact (Set.eq_empty_iff_forall_notMem.mp hA) S' hS'
    simp [hA, hB]
  · refine le_antisymm (le_csInf ?_ fun S hS ↦ ?_) (csInf_le_csInf (OrderBot.bddBelow B) hA hAB)
    · obtain ⟨S, hS⟩ := hA
      exact ⟨S, hAB hS⟩
    · obtain ⟨S', hS', hle⟩ := hnorm S hS
      exact (Nat.sInf_le hS').trans hle

/-- The finite set of positive squares up to $N$,
$\mathcal{Q}_N = \{1^2, 2^2, \dots, \lfloor\sqrt{N}\rfloor^2\}$. -/
def squaresUpTo (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N.sqrt).image (· ^ 2)

theorem squaresUpTo_def (N : ℕ) :
    squaresUpTo N = (Finset.Icc 1 N.sqrt).image (· ^ 2) :=
  rfl

@[simp, grind =]
theorem mem_squaresUpTo {N q : ℕ} :
    q ∈ squaresUpTo N ↔ ∃ n : ℕ, 1 ≤ n ∧ n ≤ N.sqrt ∧ n ^ 2 = q := by
  simp [squaresUpTo, and_assoc]

/-- Membership in `squaresUpTo N` is equivalent to being a positive square at most $N$. -/
theorem mem_squaresUpTo_iff_isSquare {N q : ℕ} :
    q ∈ squaresUpTo N ↔ 1 ≤ q ∧ q ≤ N ∧ IsSquare q := by
  rw [mem_squaresUpTo]
  constructor
  · rintro ⟨n, hn1, hn_le, rfl⟩
    exact ⟨Nat.one_le_pow 2 n hn1, Nat.le_sqrt'.mp hn_le, ⟨n, sq n⟩⟩
  · rintro ⟨hq1, hqN, ⟨n, rfl⟩⟩
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at hq1
      · exact hn
    refine ⟨n, hn1, Nat.le_sqrt'.mpr ?_, sq n⟩
    simpa [sq] using hqN

@[simp]
theorem card_squaresUpTo (N : ℕ) : (squaresUpTo N).card = N.sqrt := by
  rw [squaresUpTo, Finset.card_image_of_injective _ (Nat.pow_left_injective (by decide : 2 ≠ 0)),
    Nat.card_Icc]
  omega

/-- Every element of `squaresUpTo N` lies in `{1, ..., N}`. -/
theorem squaresUpTo_subset_Icc (N : ℕ) : squaresUpTo N ⊆ Finset.Icc 1 N := fun _ hq ↦
  let ⟨hq1, hqN, _⟩ := mem_squaresUpTo_iff_isSquare.mp hq
  Finset.mem_Icc.mpr ⟨hq1, hqN⟩

@[simp]
theorem squaresUpTo_zero : squaresUpTo 0 = ∅ := by simp [squaresUpTo]

@[simp]
theorem squaresUpTo_one : squaresUpTo 1 = {1} := by simp [squaresUpTo]

/-- Explicit enumeration $\mathcal{Q}_4 = \{1, 4\}$. -/
theorem squaresUpTo_four : squaresUpTo 4 = {1, 4} := by
  have h4 : Nat.sqrt 4 = 2 := (Nat.eq_sqrt'.mpr (by decide)).symm
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [squaresUpTo_def, h4, hIcc]
  simp

/-- Monotonicity of `squaresUpTo` in the cutoff $N$. -/
theorem squaresUpTo_mono {M N : ℕ} (hMN : M ≤ N) :
    squaresUpTo M ⊆ squaresUpTo N := fun _ hq ↦
  let ⟨n, hn1, hn_le, hsq⟩ := mem_squaresUpTo.mp hq
  mem_squaresUpTo.mpr ⟨n, hn1, hn_le.trans (Nat.sqrt_le_sqrt hMN), hsq⟩



/-- The $k$-term arithmetic progression $\{m j + r : 1 \le j \le k\} \subseteq \mathbb{Z}$. -/
def arithProg (m : ℕ) (r : ℤ) (k : ℕ) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) k).image (fun j ↦ (m : ℤ) * j + r)

theorem arithProg_def (m : ℕ) (r : ℤ) (k : ℕ) :
    arithProg m r k = (Finset.Icc (1 : ℤ) k).image (fun j ↦ (m : ℤ) * j + r) :=
  rfl

@[simp, grind =]
theorem mem_arithProg {m : ℕ} {r x : ℤ} {k : ℕ} :
    x ∈ arithProg m r k ↔ ∃ j : ℤ, 1 ≤ j ∧ j ≤ k ∧ (m : ℤ) * j + r = x := by
  simp [arithProg, and_assoc]

@[simp]
theorem card_arithProg_of_pos {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (k : ℕ) :
    (arithProg m r k).card = k := by
  have hm0 : (m : ℤ) ≠ 0 := by omega
  have hinj : Function.Injective (fun j : ℤ ↦ (m : ℤ) * j + r) := fun a b hab ↦
    mul_left_cancel₀ hm0 (add_right_cancel hab)
  rw [arithProg, Finset.card_image_of_injective _ hinj, Int.card_Icc]
  omega

@[simp]
theorem arithProg_zero_len (m : ℕ) (r : ℤ) : arithProg m r 0 = ∅ := by
  simp [arithProg]

/-- A length-$1$ arithmetic progression consists of a single element $\{m + r\}$. -/
theorem arithProg_one_len (m : ℕ) (r : ℤ) : arithProg m r 1 = {(m : ℤ) + r} := by
  simp [arithProg]



/-- A system of $T \ge 1$ arithmetic progressions
$\{m_i j + r_i\}_{j=1}^{k_i} \subseteq \{1, \dots, N\}$ with $m_i \ge 1$ and $k_i \ge 1$
whose union covers $\mathcal{Q}_N$. -/
def IsSquareArithProgCover (N T : ℕ) (m k : Fin T → ℕ) (r : Fin T → ℤ) : Prop :=
  1 ≤ T ∧ (∀ i, 1 ≤ m i) ∧ (∀ i, 1 ≤ k i) ∧
    (∀ i, arithProg (m i) (r i) (k i) ⊆ Finset.Icc (1 : ℤ) N) ∧
    ∀ q ∈ squaresUpTo N, ∃ i : Fin T, (q : ℤ) ∈ arithProg (m i) (r i) (k i)

theorem isSquareArithProgCover_def (N T : ℕ) (m k : Fin T → ℕ) (r : Fin T → ℤ) :
    IsSquareArithProgCover N T m k r ↔
      1 ≤ T ∧ (∀ i, 1 ≤ m i) ∧ (∀ i, 1 ≤ k i) ∧
        (∀ i, arithProg (m i) (r i) (k i) ⊆ Finset.Icc (1 : ℤ) N) ∧
        ∀ q ∈ squaresUpTo N, ∃ i : Fin T, (q : ℤ) ∈ arithProg (m i) (r i) (k i) :=
  Iff.rfl

@[simp, grind =]
theorem isSquareArithProgCover_iff {N T : ℕ} {m k : Fin T → ℕ} {r : Fin T → ℤ} :
    IsSquareArithProgCover N T m k r ↔
      1 ≤ T ∧ (∀ i, 1 ≤ m i) ∧ (∀ i, 1 ≤ k i) ∧
        (∀ i, arithProg (m i) (r i) (k i) ⊆ Finset.Icc (1 : ℤ) N) ∧
        ∀ q ∈ squaresUpTo N, ∃ i : Fin T, (q : ℤ) ∈ arithProg (m i) (r i) (k i) :=
  Iff.rfl

/-- For $N \ge 1$, the single interval $\{1, \dots, N\}$ covers $\mathcal{Q}_N$. -/
theorem isSquareArithProgCover_interval {N : ℕ} (hN : 1 ≤ N) :
    IsSquareArithProgCover N 1 (fun _ ↦ 1) (fun _ ↦ N) (fun _ ↦ 0) := by
  refine ⟨le_rfl, fun _ ↦ le_rfl, fun _ ↦ hN, ?_, ?_⟩
  · intro _ x hx
    simp only [mem_arithProg, Nat.cast_one, one_mul, add_zero] at hx
    rcases hx with ⟨j, hj1, hjN, rfl⟩
    exact Finset.mem_Icc.mpr ⟨hj1, hjN⟩
  · intro q hq
    have hq_mem := Finset.mem_Icc.mp (squaresUpTo_subset_Icc N hq)
    exact ⟨0, mem_arithProg.mpr
      ⟨q, by exact_mod_cast hq_mem.1, by exact_mod_cast hq_mem.2, by simp⟩⟩

/-- Allowing step size $m_i = 0$ can be normalized to $m'_i \ge 1$ without increasing lengths $k_i$
or altering coverage. -/
theorem exists_isSquareArithProgCover_of_nonneg_step {N T : ℕ} {m k : Fin T → ℕ} {r : Fin T → ℤ}
    (hT : 1 ≤ T) (hk : ∀ i, 1 ≤ k i)
    (hsub : ∀ i, arithProg (m i) (r i) (k i) ⊆ Finset.Icc (1 : ℤ) N)
    (hcov : ∀ q ∈ squaresUpTo N, ∃ i : Fin T, (q : ℤ) ∈ arithProg (m i) (r i) (k i)) :
    ∃ (m' k' : Fin T → ℕ) (r' : Fin T → ℤ),
      IsSquareArithProgCover N T m' k' r' ∧ (∀ i, k' i ≤ k i) ∧
        T * ∑ i : Fin T, k' i ≤ T * ∑ i : Fin T, k i := by
  let m' : Fin T → ℕ := fun i ↦ if m i = 0 then 1 else m i
  let k' : Fin T → ℕ := fun i ↦ if m i = 0 then 1 else k i
  let r' : Fin T → ℤ := fun i ↦ if m i = 0 then r i - 1 else r i
  have hprog_eq : ∀ i, arithProg (m' i) (r' i) (k' i) = arithProg (m i) (r i) (k i) := by
    intro i
    by_cases hm : m i = 0
    · simp only [m', k', r', hm, ↓reduceIte]
      ext x
      simp only [mem_arithProg, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, zero_add]
      constructor
      · rintro ⟨j, hj1, hjle, rfl⟩
        have hj_eq : j = 1 := by omega
        subst hj_eq
        exact ⟨1, le_rfl, by exact_mod_cast hk i, by ring⟩
      · rintro ⟨j, hj1, hjle, rfl⟩
        exact ⟨1, le_rfl, le_rfl, by ring⟩
    · simp [m', k', r', hm]
  have hk_le : ∀ i, k' i ≤ k i := fun i ↦ by
    by_cases hm : m i = 0 <;> simp [k', hm, hk i]
  refine ⟨m', k', r', ⟨hT, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun q hq ↦ ?_⟩, hk_le, ?_⟩
  · by_cases hm : m i = 0
    · simp [m', hm]
    · simp only [m', hm, ↓reduceIte]; exact Nat.pos_of_ne_zero hm
  · by_cases hm : m i = 0 <;> simp [k', hm, hk i]
  · simpa only [hprog_eq i] using hsub i
  · obtain ⟨i, hi⟩ := hcov q hq
    exact ⟨i, (hprog_eq i).symm ▸ hi⟩
  · exact Nat.mul_le_mul_left T (Finset.sum_le_sum fun i _ ↦ hk_le i)

/-- Erdős's covering quantity $F(\mathcal{Q}_N) = \min_{\{X_i\}, T} T \sum_{i=1}^T k_i$ over
arithmetic progression covers of $\mathcal{Q}_N$. -/
noncomputable def erdosSquareCoverCost (N : ℕ) : ℕ :=
  sInf {S : ℕ | ∃ (T : ℕ) (m k : Fin T → ℕ) (r : Fin T → ℤ),
    IsSquareArithProgCover N T m k r ∧ S = T * ∑ i : Fin T, k i}

theorem erdosSquareCoverCost_def (N : ℕ) :
    erdosSquareCoverCost N =
      sInf {S : ℕ | ∃ (T : ℕ) (m k : Fin T → ℕ) (r : Fin T → ℤ),
        IsSquareArithProgCover N T m k r ∧ S = T * ∑ i : Fin T, k i} :=
  rfl

/-- Allowing $m_i = 0$ in arithmetic progression covers of $\mathcal{Q}_N$ does not decrease
`erdosSquareCoverCost N`. -/
theorem erdosSquareCoverCost_eq_sInf_nonneg_step (N : ℕ) :
    erdosSquareCoverCost N =
      sInf {S : ℕ | ∃ (T : ℕ) (m k : Fin T → ℕ) (r : Fin T → ℤ),
        1 ≤ T ∧ (∀ i, 1 ≤ k i) ∧
          (∀ i, arithProg (m i) (r i) (k i) ⊆ Finset.Icc (1 : ℤ) N) ∧
          (∀ q ∈ squaresUpTo N, ∃ i : Fin T, (q : ℤ) ∈ arithProg (m i) (r i) (k i)) ∧
          S = T * ∑ i : Fin T, k i} := by
  rw [erdosSquareCoverCost_def]
  refine sInf_eq_of_cover_le
    (fun S ⟨T, m, k, r, ⟨hT, _, hk, hsub, hcov⟩, hS⟩ ↦ ⟨T, m, k, r, hT, hk, hsub, hcov, hS⟩)
    (fun S ⟨T, m, k, r, hT, hk, hsub, hcov, hS⟩ ↦ ?_)
  obtain ⟨m', k', r', hcov', _, hle⟩ :=
    exists_isSquareArithProgCover_of_nonneg_step hT hk hsub hcov
  exact ⟨T * ∑ i : Fin T, k' i, ⟨T, m', k', r', hcov', rfl⟩, hS ▸ hle⟩

/-- For $N \ge 1$, the minimum `erdosSquareCoverCost N` is attained by some arithmetic
progression cover. -/
theorem exists_isSquareArithProgCover_eq_cost {N : ℕ} (hN : 1 ≤ N) :
    ∃ (T : ℕ) (m k : Fin T → ℕ) (r : Fin T → ℤ),
      IsSquareArithProgCover N T m k r ∧
        erdosSquareCoverCost N = T * ∑ i : Fin T, k i := by
  have hne : {S : ℕ | ∃ (T : ℕ) (m k : Fin T → ℕ) (r : Fin T → ℤ),
      IsSquareArithProgCover N T m k r ∧ S = T * ∑ i : Fin T, k i}.Nonempty :=
    ⟨N, 1, (fun _ ↦ 1), (fun _ ↦ N), (fun _ ↦ 0), isSquareArithProgCover_interval hN, by simp⟩
  exact Nat.sInf_mem hne

/-- Any arithmetic progression cover of $\mathcal{Q}_N$ gives an upper bound on
`erdosSquareCoverCost N`. -/
theorem erdosSquareCoverCost_le_of_cover {N T : ℕ} {m k : Fin T → ℕ} {r : Fin T → ℤ}
    (h : IsSquareArithProgCover N T m k r) :
    erdosSquareCoverCost N ≤ T * ∑ i : Fin T, k i :=
  Nat.sInf_le ⟨T, m, k, r, h, rfl⟩

/-- Lower-bound characterization of `erdosSquareCoverCost N` for $N \ge 1$. -/
theorem le_erdosSquareCoverCost_iff {N B : ℕ} (hN : 1 ≤ N) :
    B ≤ erdosSquareCoverCost N ↔
      ∀ (T : ℕ) (m k : Fin T → ℕ) (r : Fin T → ℤ),
        IsSquareArithProgCover N T m k r → B ≤ T * ∑ i : Fin T, k i := by
  refine ⟨fun hB T m k r hcov ↦ hB.trans (erdosSquareCoverCost_le_of_cover hcov), fun h ↦ ?_⟩
  obtain ⟨T, m, k, r, hcov, hcost⟩ := exists_isSquareArithProgCover_eq_cost hN
  exact hcost ▸ h T m k r hcov

/-- For $N \ge 1$, `erdosSquareCoverCost N` is strictly positive. -/
theorem erdosSquareCoverCost_pos {N : ℕ} (hN : 1 ≤ N) : 0 < erdosSquareCoverCost N := by
  obtain ⟨T, m, k, r, hcov, hcost⟩ := exists_isSquareArithProgCover_eq_cost hN
  rw [hcost]
  have hT : 1 ≤ T := hcov.1
  have hk0 : 1 ≤ k ⟨0, hT⟩ := hcov.2.2.1 ⟨0, hT⟩
  have hsum : 1 ≤ ∑ i : Fin T, k i :=
    hk0.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hT⟩ : Fin T)))
  exact Nat.mul_pos hT hsum

/-- The interval cover gives $F(\mathcal{Q}_N) \le N$ for all $N$. -/
theorem erdosSquareCoverCost_le_self (N : ℕ) : erdosSquareCoverCost N ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [erdosSquareCoverCost_def]
    have hempty : {S : ℕ | ∃ (T : ℕ) (m k : Fin T → ℕ) (r : Fin T → ℤ),
        IsSquareArithProgCover 0 T m k r ∧ S = T * ∑ i : Fin T, k i} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro S ⟨T, m, k, r, ⟨hT, _, hk, hsub, _⟩, rfl⟩
      have hi : ((m ⟨0, hT⟩ : ℤ) * 1 + r ⟨0, hT⟩) ∈ arithProg (m ⟨0, hT⟩) (r ⟨0, hT⟩)
          (k ⟨0, hT⟩) :=
        mem_arithProg.mpr ⟨1, le_rfl, by exact_mod_cast hk ⟨0, hT⟩, rfl⟩
      have hmem := Finset.mem_Icc.mp (hsub ⟨0, hT⟩ hi)
      omega
    rw [hempty, Nat.sInf_empty]
  · simpa using erdosSquareCoverCost_le_of_cover (isSquareArithProgCover_interval hN)

@[simp]
theorem erdosSquareCoverCost_one : erdosSquareCoverCost 1 = 1 :=
  le_antisymm (erdosSquareCoverCost_le_self 1) (erdosSquareCoverCost_pos le_rfl)


/-! ### Section 2: Quasi-Progressions and Step-Pair Covers -/


/-- The list of consecutive differences $x_{i+1} - x_i$ of a finite set $X \subset \mathbb{N}$
arranged in strictly increasing order. -/
def consecutiveGaps (X : Finset ℕ) : List ℕ :=
  let s := X.sort (· ≤ ·)
  List.zipWith (fun a b ↦ b - a) s s.tail

theorem consecutiveGaps_def (X : Finset ℕ) :
    consecutiveGaps X = List.zipWith (fun a b ↦ b - a) (X.sort (· ≤ ·)) (X.sort (· ≤ ·)).tail :=
  rfl

@[simp]
theorem length_consecutiveGaps (X : Finset ℕ) : (consecutiveGaps X).length = X.card - 1 := by
  rw [consecutiveGaps_def, List.length_zipWith, List.length_tail, Finset.length_sort]
  omega

@[simp]
theorem consecutiveGaps_empty : consecutiveGaps (∅ : Finset ℕ) = [] := by
  simp [consecutiveGaps_def]

@[simp]
theorem consecutiveGaps_singleton (a : ℕ) : consecutiveGaps ({a} : Finset ℕ) = [] := by
  simp [consecutiveGaps_def]

/-- For $a < b$, the two-element set $\{a, b\}$ has the single consecutive gap $[b - a]$. -/
theorem consecutiveGaps_pair {a b : ℕ} (hab : a < b) :
    consecutiveGaps ({a, b} : Finset ℕ) = [b - a] := by
  have hsort : ({a, b} : Finset ℕ).sort (· ≤ ·) = [a, b] := by
    have hto : ([a, b] : List ℕ).toFinset = {a, b} := by ext x; simp
    rw [← hto]
    exact (List.toFinset_sort (· ≤ ·) (by simp [hab.ne])).mpr (by simp [hab.le])
  simp [consecutiveGaps_def, hsort]

private lemma mem_zipWith_sub_ge_one :
    ∀ (l : List ℕ) {g : ℕ}, l.SortedLT →
      g ∈ List.zipWith (fun a b ↦ b - a) l l.tail → 1 ≤ g
  | [], _, _, hg => by simp at hg
  | [_], _, _, hg => by simp at hg
  | a :: b :: t, g, hl, hg => by
    have hlt : a < b := (List.sortedLT_cons.mp hl).1 b (by simp)
    simp only [List.tail_cons, List.zipWith_cons_cons, List.mem_cons] at hg
    rcases hg with rfl | hg
    · omega
    · exact mem_zipWith_sub_ge_one (b :: t) (List.sortedLT_cons.mp hl).2 hg

/-- Every consecutive gap of a finite set of natural numbers is at least $1$. -/
theorem one_le_of_mem_consecutiveGaps {X : Finset ℕ} {g : ℕ} (hg : g ∈ consecutiveGaps X) :
    1 ≤ g := by
  rw [consecutiveGaps_def] at hg
  exact mem_zipWith_sub_ge_one (X.sort (· ≤ ·)) (X.sortedLT_sort) hg

private lemma head_add_sum_zipWith_sub_eq_getLast :
    ∀ (l : List ℕ) (hl : l ≠ []), l.Pairwise (· ≤ ·) →
      l.head hl + (List.zipWith (fun a b ↦ b - a) l l.tail).sum = l.getLast hl
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => by simp
  | a :: b :: t, _, hpair => by
    have hab : a ≤ b := (List.pairwise_cons.mp hpair).1 b (by simp)
    have ih := head_add_sum_zipWith_sub_eq_getLast (b :: t) (List.cons_ne_nil _ _)
      (List.pairwise_cons.mp hpair).2
    simp only [List.head_cons, List.tail_cons, List.zipWith_cons_cons, List.sum_cons,
      List.getLast_cons (List.cons_ne_nil b t)] at ih ⊢
    omega

/-- Telescoping identity: $\min X + \sum_i (x_{i+1} - x_i) = \max X$ for nonempty $X$. -/
theorem min'_add_sum_consecutiveGaps {X : Finset ℕ} (hX : X.Nonempty) :
    X.min' hX + (consecutiveGaps X).sum = X.max' hX := by
  have hs_ne : X.sort (· ≤ ·) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, Finset.length_sort]
    exact Finset.card_pos.mpr hX
  have htel := head_add_sum_zipWith_sub_eq_getLast (X.sort (· ≤ ·)) hs_ne (X.pairwise_sort (· ≤ ·))
  have hmin : (X.sort (· ≤ ·)).head hs_ne = X.min' hX := by
    rw [List.head_eq_getElem, Finset.min'_eq_sorted_zero]
  have hmax : (X.sort (· ≤ ·)).getLast hs_ne = X.max' hX := by
    rw [List.getLast_eq_getElem, Finset.max'_eq_sorted_last]
  rw [hmin, hmax] at htel
  simpa [consecutiveGaps_def] using htel

private lemma length_mul_le_sum_of_forall_le {D : ℕ} :
    ∀ l : List ℕ, (∀ g ∈ l, D ≤ g) → l.length * D ≤ l.sum
  | [], _ => by simp
  | g :: gs, hD => by
    have ih := length_mul_le_sum_of_forall_le gs (fun u hu ↦ hD u (by simp [hu]))
    have hg : D ≤ g := hD g (by simp)
    simp only [List.length_cons, List.sum_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- If every consecutive gap of nonempty $X$ is at least $D$, then
$(|X| - 1) D \le \max X - \min X$. -/
theorem card_sub_one_mul_le_max'_sub_min' {X : Finset ℕ} (hX : X.Nonempty) {D : ℕ}
    (hD : ∀ g ∈ consecutiveGaps X, D ≤ g) : (X.card - 1) * D ≤ X.max' hX - X.min' hX := by
  have hsum : (X.card - 1) * D ≤ (consecutiveGaps X).sum := by
    rw [← length_consecutiveGaps X]
    exact length_mul_le_sum_of_forall_le (consecutiveGaps X) hD
  have htel := min'_add_sum_consecutiveGaps hX
  omega

/-- A strictly increasing list `l` is recovered by sorting `l.toFinset`. -/
theorem sort_toFinset_of_sorted {l : List ℕ} (hl : l.SortedLT) :
    l.toFinset.sort (· ≤ ·) = l :=
  l.toFinset.sortedLT_sort.eq_of_mem_iff hl (by simp)

/-- The consecutive gaps of `l.toFinset` for a strictly increasing list `l` agree with
`List.zipWith (fun a b ↦ b - a) l l.tail`. -/
theorem consecutiveGaps_toFinset_of_sorted {l : List ℕ} (hl : l.SortedLT) :
    consecutiveGaps l.toFinset = List.zipWith (fun a b ↦ b - a) l l.tail := by
  rw [consecutiveGaps_def, sort_toFinset_of_sorted hl]

/-- For a strictly increasing list `l`, `l.toFinset` has cardinality `l.length`. -/
theorem card_toFinset_of_sorted {l : List ℕ} (hl : l.SortedLT) : l.toFinset.card = l.length :=
  List.toFinset_card_of_nodup hl.nodup

private lemma zipWith_sub_range' (a : ℕ) : ∀ m : ℕ,
    List.zipWith (fun x y ↦ y - x) (List.range' a (m + 1)) (List.range' a (m + 1)).tail =
      List.replicate m 1
  | 0 => by simp [List.range'_one]
  | m + 1 => by
    rw [List.range'_succ, List.range'_succ, List.tail_cons, List.zipWith_cons_cons]
    simp only [Nat.add_sub_cancel_left, List.replicate_succ, List.cons.injEq, true_and]
    exact zipWith_sub_range' (a + 1) m

private lemma consecutiveGaps_Icc {a b : ℕ} (hab : a ≤ b) :
    consecutiveGaps (Finset.Icc a b) = List.replicate (b - a) 1 := by
  let l := List.range' a ((b - a) + 1)
  have hl_sorted : l.SortedLT := List.sortedLT_range' a ((b - a) + 1) one_ne_zero
  have hl_fin : l.toFinset = Finset.Icc a b := by
    ext x
    simp only [l, List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]
    omega
  rw [← hl_fin, consecutiveGaps_toFinset_of_sorted hl_sorted]
  exact zipWith_sub_range' a (b - a)

/-- $X$ is a quasi-progression of order $d$ (`CP-d`) if $X \neq \emptyset$ and every pair of
consecutive differences satisfies $g_1 - g_2 \le d$. -/
def IsQuasiProgOfOrder (d : ℕ) (X : Finset ℕ) : Prop :=
  X.Nonempty ∧ ∀ g₁ ∈ consecutiveGaps X, ∀ g₂ ∈ consecutiveGaps X, g₁ ≤ g₂ + d

theorem isQuasiProgOfOrder_def (d : ℕ) (X : Finset ℕ) :
    IsQuasiProgOfOrder d X ↔
      X.Nonempty ∧ ∀ g₁ ∈ consecutiveGaps X, ∀ g₂ ∈ consecutiveGaps X, g₁ ≤ g₂ + d :=
  Iff.rfl

@[simp, grind =]
theorem isQuasiProgOfOrder_iff {d : ℕ} {X : Finset ℕ} :
    IsQuasiProgOfOrder d X ↔
      X.Nonempty ∧ ∀ g₁ ∈ consecutiveGaps X, ∀ g₂ ∈ consecutiveGaps X, g₁ ≤ g₂ + d :=
  Iff.rfl

/-- $X$ is a `CP-{D, D + 1}` step-pair quasi-progression if $X \neq \emptyset$ and all consecutive
differences lie in $\{D, D + 1\}$. -/
def IsStepPairQuasiProg (D : ℕ) (X : Finset ℕ) : Prop :=
  X.Nonempty ∧ ∀ g ∈ consecutiveGaps X, g = D ∨ g = D + 1

theorem isStepPairQuasiProg_def (D : ℕ) (X : Finset ℕ) :
    IsStepPairQuasiProg D X ↔
      X.Nonempty ∧ ∀ g ∈ consecutiveGaps X, g = D ∨ g = D + 1 :=
  Iff.rfl

@[simp, grind =]
theorem isStepPairQuasiProg_iff {D : ℕ} {X : Finset ℕ} :
    IsStepPairQuasiProg D X ↔
      X.Nonempty ∧ ∀ g ∈ consecutiveGaps X, g = D ∨ g = D + 1 :=
  Iff.rfl

/-- Every `CP-{D, D + 1}` quasi-progression is `CP-1`. -/
theorem IsStepPairQuasiProg.isQuasiProgOfOrder_one {D : ℕ} {X : Finset ℕ}
    (h : IsStepPairQuasiProg D X) : IsQuasiProgOfOrder 1 X := by
  refine ⟨h.1, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
  rcases h.2 g₁ hg₁ with rfl | rfl <;> rcases h.2 g₂ hg₂ with rfl | rfl <;> omega

/-- Every `CP-{D, D + 1}` quasi-progression is `CP-2`. -/
theorem IsStepPairQuasiProg.isQuasiProgOfOrder_two {D : ℕ} {X : Finset ℕ}
    (h : IsStepPairQuasiProg D X) : IsQuasiProgOfOrder 2 X := by
  obtain ⟨hne, hg⟩ := h.isQuasiProgOfOrder_one
  exact ⟨hne, fun g₁ hg₁ g₂ hg₂ ↦ (hg g₁ hg₁ g₂ hg₂).trans (by omega)⟩

/-- Every singleton $\{a\}$ is `CP-{D, D + 1}`. -/
theorem isStepPairQuasiProg_singleton (D a : ℕ) : IsStepPairQuasiProg D ({a} : Finset ℕ) := by
  simp [IsStepPairQuasiProg]

/-- Any nonempty integer interval $[a, b] \subseteq \mathbb{N}$ is `CP-{1, 2}`. -/
theorem isStepPairQuasiProg_Icc {a b : ℕ} (hab : a ≤ b) :
    IsStepPairQuasiProg 1 (Finset.Icc a b) := by
  refine ⟨⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩, fun g hg ↦ ?_⟩
  rw [consecutiveGaps_Icc hab, List.mem_replicate] at hg
  exact Or.inl hg.2

/-- Existence of a step parameter $D \ge 0$ for `IsStepPairQuasiProg` is equivalent to existence
of a positive step parameter $D \ge 1$. -/
theorem exists_isStepPairQuasiProg_iff_pos {X : Finset ℕ} :
    (∃ D : ℕ, IsStepPairQuasiProg D X) ↔ ∃ D : ℕ, 1 ≤ D ∧ IsStepPairQuasiProg D X := by
  refine ⟨?_, fun ⟨D, _, hD⟩ ↦ ⟨D, hD⟩⟩
  rintro ⟨D, hne, hgaps⟩
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact ⟨1, le_rfl, hne, fun g hg ↦
      Or.inl ((hgaps g hg).resolve_left (by have := one_le_of_mem_consecutiveGaps hg; omega))⟩
  · exact ⟨D, hD, hne, hgaps⟩

/-- $X$ is `CP-{D, (D + 1)_B}`, i.e. a `CP-{D, D + 1}` quasi-progression having at most $B$
consecutive differences equal to $D + 1$. -/
def IsBoundedStepPairQuasiProg (D : ℕ) (B : ℝ) (X : Finset ℕ) : Prop :=
  IsStepPairQuasiProg D X ∧ (((consecutiveGaps X).count (D + 1) : ℕ) : ℝ) ≤ B

theorem isBoundedStepPairQuasiProg_def (D : ℕ) (B : ℝ) (X : Finset ℕ) :
    IsBoundedStepPairQuasiProg D B X ↔
      IsStepPairQuasiProg D X ∧ (((consecutiveGaps X).count (D + 1) : ℕ) : ℝ) ≤ B :=
  Iff.rfl

@[simp, grind =]
theorem isBoundedStepPairQuasiProg_iff {D : ℕ} {B : ℝ} {X : Finset ℕ} :
    IsBoundedStepPairQuasiProg D B X ↔
      IsStepPairQuasiProg D X ∧ (((consecutiveGaps X).count (D + 1) : ℕ) : ℝ) ≤ B :=
  Iff.rfl

/-- Monotonicity of `IsBoundedStepPairQuasiProg` in the gap-count bound $B$. -/
theorem IsBoundedStepPairQuasiProg.mono {D : ℕ} {B₁ B₂ : ℝ} {X : Finset ℕ}
    (h : IsBoundedStepPairQuasiProg D B₁ X) (hB : B₁ ≤ B₂) :
    IsBoundedStepPairQuasiProg D B₂ X :=
  ⟨h.1, h.2.trans hB⟩

/-- Every singleton $\{a\}$ is `CP-{D, (D + 1)_B}` whenever $0 \le B$. -/
theorem isBoundedStepPairQuasiProg_singleton (D a : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    IsBoundedStepPairQuasiProg D B ({a} : Finset ℕ) := by
  simp [IsBoundedStepPairQuasiProg, hB]

/-- Any nonempty interval $[a, b]$ is `CP-{1, 2_B}` whenever $0 \le B$. -/
theorem isBoundedStepPairQuasiProg_Icc {a b : ℕ} (hab : a ≤ b) {B : ℝ} (hB : 0 ≤ B) :
    IsBoundedStepPairQuasiProg 1 B (Finset.Icc a b) := by
  refine ⟨isStepPairQuasiProg_Icc hab, ?_⟩
  have hcount : (consecutiveGaps (Finset.Icc a b)).count (1 + 1) = 0 := by
    rw [consecutiveGaps_Icc hab, List.count_eq_zero, List.mem_replicate]
    rintro ⟨_, h⟩; omega
  simp [hcount, hB]

/-- Existence of $D \ge 0$ for `IsBoundedStepPairQuasiProg` is equivalent to existence of
$D \ge 1$. -/
theorem exists_isBoundedStepPairQuasiProg_iff_pos {B : ℝ} {X : Finset ℕ} :
    (∃ D : ℕ, IsBoundedStepPairQuasiProg D B X) ↔
      ∃ D : ℕ, 1 ≤ D ∧ IsBoundedStepPairQuasiProg D B X := by
  refine ⟨?_, fun ⟨D, _, hD⟩ ↦ ⟨D, hD⟩⟩
  rintro ⟨D, ⟨hne, hgaps⟩, hcnt⟩
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · refine ⟨1, le_rfl, ⟨hne, fun g hg ↦
      Or.inl ((hgaps g hg).resolve_left (by have := one_le_of_mem_consecutiveGaps hg; omega))⟩, ?_⟩
    have hzero : (consecutiveGaps X).count (1 + 1) = 0 := List.count_eq_zero.mpr fun hm ↦ by
      have := one_le_of_mem_consecutiveGaps hm
      rcases hgaps (1 + 1) hm with _ | _ <;> omega
    simpa [hzero] using le_trans (Nat.cast_nonneg _) hcnt
  · exact ⟨D, hD, ⟨hne, hgaps⟩, hcnt⟩

private def splitConstGaps (D : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | [x] => [[x]]
  | x :: y :: xs =>
    let rest := splitConstGaps D (y :: xs)
    if y - x = D then
      match rest with
      | [] => [[x]]
      | hd :: tl => (x :: hd) :: tl
    else [x] :: rest

private lemma splitConstGaps_ne_nil (D : ℕ) :
    ∀ l : List ℕ, l ≠ [] → splitConstGaps D l ≠ []
  | [], hl => absurd rfl hl
  | [_], _ => by simp [splitConstGaps]
  | x :: y :: xs, _ => by
    simp only [splitConstGaps]
    split_ifs
    · cases splitConstGaps D (y :: xs) <;> simp
    · simp

private lemma splitConstGaps_flatten (D : ℕ) :
    ∀ l : List ℕ, (splitConstGaps D l).flatten = l
  | [] => rfl
  | [x] => rfl
  | x :: y :: xs => by
    have ih := splitConstGaps_flatten D (y :: xs)
    have hne := splitConstGaps_ne_nil D (y :: xs) (List.cons_ne_nil _ _)
    simp only [splitConstGaps]
    split_ifs
    · cases hrest : splitConstGaps D (y :: xs) with
      | nil => exact absurd hrest hne
      | cons hd tl =>
        rw [hrest] at ih
        simpa using ih
    · simpa using ih

private lemma mem_splitConstGaps_ne_nil (D : ℕ) :
    ∀ (l : List ℕ), ∀ c ∈ splitConstGaps D l, c ≠ []
  | [], c, hc => by simp [splitConstGaps] at hc
  | [x], c, hc => by
    simp only [splitConstGaps, List.mem_singleton] at hc
    subst hc
    exact List.cons_ne_nil _ _
  | x :: y :: xs, c, hc => by
    have ih := mem_splitConstGaps_ne_nil D (y :: xs)
    have hne := splitConstGaps_ne_nil D (y :: xs) (List.cons_ne_nil _ _)
    simp only [splitConstGaps] at hc
    split_ifs at hc
    · cases hrest : splitConstGaps D (y :: xs) with
      | nil => exact absurd hrest hne
      | cons hd tl =>
        rw [hrest, List.mem_cons] at hc
        rcases hc with rfl | hmem
        · exact List.cons_ne_nil _ _
        · exact ih c (hrest ▸ List.mem_cons_of_mem hd hmem)
    · rw [List.mem_cons] at hc
      rcases hc with rfl | hmem
      · exact List.cons_ne_nil _ _
      · exact ih c hmem

private lemma splitConstGaps_length (D : ℕ) :
    ∀ l : List ℕ, l ≠ [] →
      (∀ g ∈ List.zipWith (fun a b ↦ b - a) l l.tail, g = D ∨ g = D + 1) →
      (splitConstGaps D l).length =
        (List.zipWith (fun a b ↦ b - a) l l.tail).count (D + 1) + 1
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => by simp [splitConstGaps]
  | x :: y :: xs, _, hgaps => by
    have hrest_ne := splitConstGaps_ne_nil D (y :: xs) (List.cons_ne_nil _ _)
    have ih := splitConstGaps_length D (y :: xs) (List.cons_ne_nil _ _)
      (fun g hg ↦ hgaps g (by simpa [List.tail_cons, List.zipWith_cons_cons] using Or.inr hg))
    dsimp only [splitConstGaps]
    simp only [List.tail_cons, List.zipWith_cons_cons] at ih ⊢
    split_ifs with hyx
    · rw [List.count_cons_of_ne (by omega)]
      cases hrest : splitConstGaps D (y :: xs) with
      | nil => exact absurd hrest hrest_ne
      | cons hd tl => rw [hrest] at ih; simpa using ih
    · have hyx1 : y - x = D + 1 :=
        (hgaps (y - x) (by simp)).resolve_left hyx
      rw [hyx1, List.count_cons_self, List.length_cons, ih]

private lemma splitConstGaps_chunk_props (D : ℕ) :
    ∀ (l : List ℕ), l.SortedLT →
      ∀ c ∈ splitConstGaps D l,
        c.SortedLT ∧ ∀ g ∈ List.zipWith (fun a b ↦ b - a) c c.tail, g = D
  | [], _, c, hc => by simp [splitConstGaps] at hc
  | [x], _, c, hc => by
    simp only [splitConstGaps, List.mem_singleton] at hc
    subst hc
    exact ⟨List.sortedLT_iff_pairwise.mpr (List.pairwise_singleton _ x),
      fun g hg ↦ by simp at hg⟩
  | x :: y :: xs, hl_sorted, c, hc => by
    have hxs_sorted : (y :: xs).SortedLT := (List.sortedLT_cons.mp hl_sorted).2
    have ih := splitConstGaps_chunk_props D (y :: xs) hxs_sorted
    have hrest_ne := splitConstGaps_ne_nil D (y :: xs) (List.cons_ne_nil _ _)
    simp only [splitConstGaps] at hc
    split_ifs at hc with hyx
    · cases hrest : splitConstGaps D (y :: xs) with
      | nil => exact absurd hrest hrest_ne
      | cons hd tl =>
        have hhd_props := ih hd (hrest ▸ List.mem_cons_self)
        rw [hrest, List.mem_cons] at hc
        rcases hc with rfl | hmem
        · have hhd_ne : hd ≠ [] := mem_splitConstGaps_ne_nil D (y :: xs) hd
            (hrest ▸ List.mem_cons_self)
          have hflat := splitConstGaps_flatten D (y :: xs)
          rw [hrest, List.flatten_cons] at hflat
          cases hd with
          | nil => exact absurd rfl hhd_ne
          | cons z zs =>
            simp only [List.cons_append, List.cons.injEq] at hflat
            obtain ⟨rfl, hflat_tl⟩ := hflat
            have hsorted_xhd : (x :: z :: zs).SortedLT := by
              rw [List.sortedLT_cons]
              refine ⟨fun b hb ↦ ?_, hhd_props.1⟩
              rcases List.mem_cons.mp hb with rfl | hb_zs
              · exact (List.sortedLT_cons.mp hl_sorted).1 b List.mem_cons_self
              · exact (List.sortedLT_cons.mp hl_sorted).1 b
                  (List.mem_cons_of_mem _ (hflat_tl ▸ List.mem_append_left _ hb_zs))
            refine ⟨hsorted_xhd, fun g hg ↦ ?_⟩
            simp only [List.tail_cons, List.zipWith_cons_cons, List.mem_cons] at hg
            rcases hg with rfl | htail
            · exact hyx
            · exact hhd_props.2 g htail
        · exact ih c (hrest ▸ List.mem_cons_of_mem hd hmem)
    · rw [List.mem_cons] at hc
      rcases hc with rfl | hmem
      · exact ⟨List.sortedLT_iff_pairwise.mpr (List.pairwise_singleton _ x),
          fun g hg ↦ by simp at hg⟩
      · exact ih c hmem

private lemma mem_map_cast_iff_arithProg_of_const_gap (D : ℕ) :
    ∀ (h : ℕ) (t : List ℕ), (h :: t).SortedLT →
      (∀ g ∈ List.zipWith (fun a b ↦ b - a) (h :: t) t, g = D) →
      ∀ z : ℤ, z ∈ (h :: t).map (Nat.cast : ℕ → ℤ) ↔
        ∃ j : ℤ, 1 ≤ j ∧ j ≤ ((h :: t).length : ℤ) ∧ (D : ℤ) * j + ((h : ℤ) - D) = z
  | h, [], _, _, z => by
    simp only [List.map_cons, List.map_nil, List.mem_singleton, List.length_singleton,
      Nat.cast_one]
    constructor
    · rintro rfl
      exact ⟨1, le_rfl, le_rfl, by ring⟩
    · rintro ⟨j, hj1, hj2, rfl⟩
      have hj : j = 1 := by omega
      subst hj
      ring
  | h, y :: t', hsorted, hgaps, z => by
    have hlt : h < y := (List.sortedLT_cons.mp hsorted).1 y (by simp)
    have hgap0 : y - h = D := hgaps (y - h) (by simp)
    have hy_eq : (y : ℤ) = (h : ℤ) + D := by omega
    have ih := mem_map_cast_iff_arithProg_of_const_gap D y t'
      (List.sortedLT_cons.mp hsorted).2 (fun g hg ↦ hgaps g (by simp [hg])) z
    simp only [List.map_cons, List.mem_cons] at ih ⊢
    constructor
    · rintro (rfl | hz)
      · exact ⟨1, le_rfl, Nat.one_le_cast.mpr (by simp), by ring⟩
      · obtain ⟨j', hj1, hj2, rfl⟩ := ih.mp hz
        refine ⟨j' + 1, by omega, ?_, ?_⟩
        · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hj2 ⊢
          omega
        · rw [hy_eq]
          ring
    · rintro ⟨j, hj1, hj2, rfl⟩
      rcases eq_or_lt_of_le hj1 with rfl | hj_gt
      · exact Or.inl (by ring)
      · refine Or.inr (ih.mpr ⟨j - 1, by omega, ?_, ?_⟩)
        · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hj2 ⊢
          omega
        · rw [hy_eq]
          ring

private lemma pairwise_disjoint_toFinset_of_flatten_nodup :
    ∀ (L : List (List ℕ)), L.flatten.Nodup →
      ∀ (i j : Fin L.length), i ≠ j → Disjoint (L[i]).toFinset (L[j]).toFinset
  | [], _, i, _, _ => Fin.elim0 i
  | hd :: tl, hnd, i, j, hij => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j' =>
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, List.mem_toFinset] at hx1
        simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, List.mem_toFinset] at hx2
        exact hnd.2.2 x hx1 x (List.mem_flatten.mpr ⟨tl[j'], List.getElem_mem _, hx2⟩) rfl
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, List.mem_toFinset] at hx1
        simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, List.mem_toFinset] at hx2
        exact hnd.2.2 x hx2 x (List.mem_flatten.mpr ⟨tl[i'], List.getElem_mem _, hx1⟩) rfl
      | succ j' =>
        exact pairwise_disjoint_toFinset_of_flatten_nodup tl hnd.2.1 i' j'
          (fun h ↦ hij (congrArg Fin.succ h))

/-- **Block partition of a bounded step-pair quasi-progression**: every `CP-{D, (D + 1)_B}` set
$X \subset \mathbb{N}$ splits into $1 \le b \le \lfloor B \rfloor_+ + 1$ pairwise disjoint
nonempty blocks $Z_j$ whose $\mathbb{Z}$-casts equal `arithProg D (a j - D) (Z j).card`. -/
theorem IsBoundedStepPairQuasiProg.exists_arithProg_partition {D : ℕ} {B : ℝ} {X : Finset ℕ}
    (h : IsBoundedStepPairQuasiProg D B X) :
    ∃ (b : ℕ) (Z : Fin b → Finset ℕ) (a : Fin b → ℕ),
      1 ≤ b ∧ b ≤ ⌊B⌋₊ + 1 ∧ (∀ j, (Z j).Nonempty) ∧
        (∀ i j, i ≠ j → Disjoint (Z i) (Z j)) ∧
        Finset.univ.biUnion Z = X ∧
        ∀ j, (Z j).image (Nat.cast : ℕ → ℤ) = arithProg D ((a j : ℤ) - D) (Z j).card := by
  let s := X.sort (· ≤ ·)
  have hs_ne : s ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, Finset.length_sort]
    exact Finset.card_pos.mpr h.1.1
  have hs_sorted : s.SortedLT := X.sortedLT_sort
  let chunks := splitConstGaps D s
  let b := chunks.length
  have hb1 : 1 ≤ b := List.length_pos_iff_ne_nil.mpr (splitConstGaps_ne_nil D s hs_ne)
  have hcnt : (List.zipWith (fun a b ↦ b - a) s s.tail).count (D + 1) ≤ ⌊B⌋₊ :=
    Nat.le_floor h.2
  have hb2 : b ≤ ⌊B⌋₊ + 1 := by
    have hlen := splitConstGaps_length D s hs_ne h.1.2
    change chunks.length ≤ ⌊B⌋₊ + 1
    rw [hlen]
    omega
  have hmem_ne : ∀ j : Fin b, chunks[j] ≠ [] := fun j ↦
    mem_splitConstGaps_ne_nil D s chunks[j] (List.getElem_mem _)
  let Z : Fin b → Finset ℕ := fun j ↦ (chunks[j]).toFinset
  let a : Fin b → ℕ := fun j ↦ (chunks[j]).head?.getD 0
  have hflat : chunks.flatten = s := splitConstGaps_flatten D s
  refine ⟨b, Z, a, hb1, hb2, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hmem_ne j)
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  · exact pairwise_disjoint_toFinset_of_flatten_nodup chunks (hflat ▸ hs_sorted.nodup)
  · ext x
    simp only [Z, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
    have hrhs : x ∈ X.sort (· ≤ ·) ↔ ∃ c ∈ chunks, x ∈ c := by
      rw [← List.mem_flatten, show chunks.flatten = X.sort (· ≤ ·) from hflat]
    rw [← Finset.mem_sort (r := (· ≤ ·)), hrhs]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨chunks[j], List.getElem_mem _, hj⟩,
      fun ⟨c, hc, hx⟩ ↦ let ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc; ⟨⟨j, hj⟩, hcj ▸ hx⟩⟩
  · intro j
    obtain ⟨hc_sorted, hc_gaps⟩ :=
      splitConstGaps_chunk_props D s hs_sorted chunks[j] (List.getElem_mem _)
    have hcard : (Z j).card = (chunks[j]).length := card_toFinset_of_sorted hc_sorted
    rw [hcard]
    cases hch : chunks[j] with
    | nil => exact absurd hch (hmem_ne j)
    | cons hd tl =>
      have ha_eq : a j = hd := by simp only [a, hch, List.head?_cons, Option.getD_some]
      rw [ha_eq]
      rw [hch] at hc_sorted hc_gaps
      ext z
      rw [mem_arithProg, Finset.mem_image]
      simp only [Z, hch, List.mem_toFinset]
      have hmap : z ∈ (hd :: tl).map (Nat.cast : ℕ → ℤ) ↔
          ∃ x ∈ hd :: tl, (x : ℤ) = z := List.mem_map
      rw [← hmap]
      exact mem_map_cast_iff_arithProg_of_const_gap D hd tl hc_sorted hc_gaps z



/-- A system of $T \ge 1$ step-pair quasi-progressions $X_1, \dots, X_T \subseteq \{1, \dots, N\}$
whose union covers $\mathcal{Q}_N$. -/
def IsQuasiProgSquareCover (N T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ) : Prop :=
  1 ≤ T ∧ (∀ i, X i ⊆ Finset.Icc 1 N) ∧ (∀ i, IsStepPairQuasiProg (D i) (X i)) ∧
    ∀ q ∈ squaresUpTo N, ∃ i : Fin T, q ∈ X i

theorem isQuasiProgSquareCover_def (N T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ) :
    IsQuasiProgSquareCover N T D X ↔
      1 ≤ T ∧ (∀ i, X i ⊆ Finset.Icc 1 N) ∧ (∀ i, IsStepPairQuasiProg (D i) (X i)) ∧
        ∀ q ∈ squaresUpTo N, ∃ i : Fin T, q ∈ X i :=
  Iff.rfl

@[simp, grind =]
theorem isQuasiProgSquareCover_iff {N T : ℕ} {D : Fin T → ℕ} {X : Fin T → Finset ℕ} :
    IsQuasiProgSquareCover N T D X ↔
      1 ≤ T ∧ (∀ i, X i ⊆ Finset.Icc 1 N) ∧ (∀ i, IsStepPairQuasiProg (D i) (X i)) ∧
        ∀ q ∈ squaresUpTo N, ∃ i : Fin T, q ∈ X i :=
  Iff.rfl

/-- For $N \ge 1$, the single interval $\{1, \dots, N\}$ forms a quasi-progression cover of
$\mathcal{Q}_N$. -/
theorem isQuasiProgSquareCover_interval {N : ℕ} (hN : 1 ≤ N) :
    IsQuasiProgSquareCover N 1 (fun _ ↦ 1) (fun _ ↦ Finset.Icc 1 N) :=
  ⟨le_rfl, fun _ ↦ Finset.Subset.rfl, fun _ ↦ isStepPairQuasiProg_Icc hN,
    fun _ hq ↦ ⟨0, squaresUpTo_subset_Icc N hq⟩⟩

/-- Any quasi-progression square cover admits positive step parameters $D'_i \ge 1$ for the
same sets $X_i$. -/
theorem IsQuasiProgSquareCover.exists_pos_steps {N T : ℕ} {D : Fin T → ℕ} {X : Fin T → Finset ℕ}
    (h : IsQuasiProgSquareCover N T D X) :
    ∃ D' : Fin T → ℕ, (∀ i, 1 ≤ D' i) ∧ IsQuasiProgSquareCover N T D' X := by
  have hstep : ∀ i, ∃ d, 1 ≤ d ∧ IsStepPairQuasiProg d (X i) := fun i ↦
    exists_isStepPairQuasiProg_iff_pos.mp ⟨D i, h.2.2.1 i⟩
  choose D' hD1 hDX using hstep
  exact ⟨D', hD1, h.1, h.2.1, hDX, h.2.2.2⟩

/-- The quasi-progression covering quantity
$G(\mathcal{Q}_N) = \min_{\{D_i\}, T} T \sum_{i=1}^T |X_i|$. -/
noncomputable def quasiProgSquareCoverCost (N : ℕ) : ℕ :=
  sInf {S : ℕ | ∃ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
    IsQuasiProgSquareCover N T D X ∧ S = T * ∑ i : Fin T, (X i).card}

theorem quasiProgSquareCoverCost_def (N : ℕ) :
    quasiProgSquareCoverCost N =
      sInf {S : ℕ | ∃ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
        IsQuasiProgSquareCover N T D X ∧ S = T * ∑ i : Fin T, (X i).card} :=
  rfl

/-- For $N \ge 1$, the minimum `quasiProgSquareCoverCost N` is attained by some cover. -/
theorem exists_isQuasiProgSquareCover_eq_cost {N : ℕ} (hN : 1 ≤ N) :
    ∃ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
      IsQuasiProgSquareCover N T D X ∧
        quasiProgSquareCoverCost N = T * ∑ i : Fin T, (X i).card := by
  have hne : {S : ℕ | ∃ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
      IsQuasiProgSquareCover N T D X ∧ S = T * ∑ i : Fin T, (X i).card}.Nonempty :=
    ⟨N, 1, _, _, isQuasiProgSquareCover_interval hN, by simp⟩
  exact Nat.sInf_mem hne

/-- Any quasi-progression cover of $\mathcal{Q}_N$ gives an upper bound on
`quasiProgSquareCoverCost N`. -/
theorem quasiProgSquareCoverCost_le_of_cover {N T : ℕ} {D : Fin T → ℕ} {X : Fin T → Finset ℕ}
    (h : IsQuasiProgSquareCover N T D X) :
    quasiProgSquareCoverCost N ≤ T * ∑ i : Fin T, (X i).card :=
  Nat.sInf_le ⟨T, D, X, h, rfl⟩

/-- Lower-bound characterization of `quasiProgSquareCoverCost N` for $N \ge 1$. -/
theorem le_quasiProgSquareCoverCost_iff {N B : ℕ} (hN : 1 ≤ N) :
    B ≤ quasiProgSquareCoverCost N ↔
      ∀ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
        IsQuasiProgSquareCover N T D X → B ≤ T * ∑ i : Fin T, (X i).card := by
  refine ⟨fun hB T D X hcov ↦ hB.trans (quasiProgSquareCoverCost_le_of_cover hcov), fun h ↦ ?_⟩
  obtain ⟨T, D, X, hcov, hcost⟩ := exists_isQuasiProgSquareCover_eq_cost hN
  exact hcost ▸ h T D X hcov

/-- The interval cover gives $G(\mathcal{Q}_N) \le N$ for all $N$. -/
theorem quasiProgSquareCoverCost_le_self (N : ℕ) : quasiProgSquareCoverCost N ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [quasiProgSquareCoverCost_def]
    have hempty : {S : ℕ | ∃ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
        IsQuasiProgSquareCover 0 T D X ∧ S = T * ∑ i : Fin T, (X i).card} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro S ⟨T, D, X, ⟨hT, hsub, hqp, _⟩, rfl⟩
      obtain ⟨x, hx⟩ := (hqp ⟨0, hT⟩).1
      have hmem := Finset.mem_Icc.mp (hsub ⟨0, hT⟩ hx)
      omega
    rw [hempty, Nat.sInf_empty]
  · simpa using quasiProgSquareCoverCost_le_of_cover (isQuasiProgSquareCover_interval hN)

private lemma arithProg_toNat_sortedLT {N m : ℕ} (hm : 1 ≤ m) {r : ℤ} {k : ℕ}
    (hsub : arithProg m r k ⊆ Finset.Icc (1 : ℤ) N) :
    let l := (List.range k).map (fun j : ℕ ↦ ((m : ℤ) * ((j : ℤ) + 1) + r).toNat)
    l.SortedLT ∧ l.toFinset = (arithProg m r k).image Int.toNat ∧
      ∀ g ∈ List.zipWith (fun a b ↦ b - a) l l.tail, g = m := by
  intro l
  have hval_ge : ∀ j : ℕ, j < k → (1 : ℤ) ≤ (m : ℤ) * ((j : ℤ) + 1) + r := fun j hj ↦
    (Finset.mem_Icc.mp (hsub (mem_arithProg.mpr ⟨(j : ℤ) + 1, by omega, by omega, rfl⟩))).1
  have hstrict : l.SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [l, List.length_map, List.length_range] at hi hj
    simp only [l, List.getElem_map, List.getElem_range]
    have hi1 := hval_ge i hi
    have hj1 := hval_ge j hj
    have hlt_mul : (m : ℤ) * ((i : ℤ) + 1) < (m : ℤ) * ((j : ℤ) + 1) :=
      mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hto : l.toFinset = (arithProg m r k).image Int.toNat := by
    ext x
    simp only [l, List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_image,
      mem_arithProg]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, ⟨(j : ℤ) + 1, by omega, by omega, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨j, hj1, hj2, rfl⟩, rfl⟩
      refine ⟨(j - 1).toNat, by omega, ?_⟩
      have hj_eq : ((j - 1).toNat : ℤ) + 1 = j := by omega
      rw [hj_eq]
  have hgaps : ∀ g ∈ List.zipWith (fun a b ↦ b - a) l l.tail, g = m := by
    intro g hg
    obtain ⟨i, hi, hg_eq⟩ := List.mem_iff_getElem.mp hg
    rw [List.length_zipWith, List.length_tail] at hi
    rw [List.getElem_zipWith] at hg_eq
    simp only [l, List.length_map, List.length_range] at hi
    have hi_l : i < l.length := by simp [l]; omega
    have hi_t : i < l.tail.length := by simp [l]; omega
    have h1 := hval_ge i (by omega)
    have hstep : (m : ℤ) * (((i + 1 : ℕ) : ℤ) + 1) + r =
        ((m : ℤ) * ((i : ℤ) + 1) + r) + m := by push_cast; ring
    have hget1 : l[i]'hi_l = ((m : ℤ) * ((i : ℤ) + 1) + r).toNat := by simp [l]
    have hget2 : l.tail[i]'hi_t = (((m : ℤ) * ((i : ℤ) + 1) + r) + m).toNat := by
      rw [List.getElem_tail]
      simp only [l, List.getElem_map, List.getElem_range]
      rw [hstep]
    rw [← hg_eq, hget1, hget2]
    omega
  exact ⟨hstrict, hto, hgaps⟩

/-- Every arithmetic progression cover of $\mathcal{Q}_N$ induces a quasi-progression cover
of the same cost, so $G(\mathcal{Q}_N) \le F(\mathcal{Q}_N)$. -/
theorem quasiProgSquareCoverCost_le_erdosSquareCoverCost (N : ℕ) :
    quasiProgSquareCoverCost N ≤ erdosSquareCoverCost N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.le_trans (quasiProgSquareCoverCost_le_self 0) (Nat.zero_le _)
  · obtain ⟨T, m, k, r, hcov, hcost⟩ := exists_isSquareArithProgCover_eq_cost hN
    let X : Fin T → Finset ℕ := fun i ↦ (arithProg (m i) (r i) (k i)).image Int.toNat
    have hX_prop : ∀ i, X i ⊆ Finset.Icc 1 N ∧ IsStepPairQuasiProg (m i) (X i) ∧
        (X i).card = k i := by
      intro i
      obtain ⟨hsorted, hto, hgaps⟩ := arithProg_toNat_sortedLT (hcov.2.1 i) (hcov.2.2.2.1 i)
      have hsub : X i ⊆ Finset.Icc 1 N := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        have hymem := Finset.mem_Icc.mp (hcov.2.2.2.1 i hy)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hne : (X i).Nonempty := by
        have hy : ((m i : ℤ) * 1 + r i) ∈ arithProg (m i) (r i) (k i) :=
          mem_arithProg.mpr ⟨1, le_rfl, by exact_mod_cast hcov.2.2.1 i, rfl⟩
        exact ⟨_, Finset.mem_image_of_mem Int.toNat hy⟩
      have hqp : IsStepPairQuasiProg (m i) (X i) := by
        refine ⟨hne, fun g hg ↦ ?_⟩
        rw [show X i = _ from hto.symm, consecutiveGaps_toFinset_of_sorted hsorted] at hg
        exact Or.inl (hgaps g hg)
      have hcard : (X i).card = k i := by
        rw [show X i = _ from hto.symm, card_toFinset_of_sorted hsorted]
        simp
      exact ⟨hsub, hqp, hcard⟩
    have hqcov : IsQuasiProgSquareCover N T m X := by
      refine ⟨hcov.1, fun i ↦ (hX_prop i).1, fun i ↦ (hX_prop i).2.1, fun q hq ↦ ?_⟩
      obtain ⟨i, hi⟩ := hcov.2.2.2.2 q hq
      refine ⟨i, Finset.mem_image.mpr ⟨(q : ℤ), hi, Int.toNat_natCast q⟩⟩
    have hle := quasiProgSquareCoverCost_le_of_cover hqcov
    have hsum : ∑ i : Fin T, (X i).card = ∑ i : Fin T, k i :=
      Finset.sum_congr rfl fun i _ ↦ (hX_prop i).2.2
    rw [hcost, ← hsum]
    exact hle

/-- Restricting step parameters in `IsQuasiProgSquareCover` to $D_i \ge 1$ leaves the infimum
cost `quasiProgSquareCoverCost N` unchanged. -/
theorem quasiProgSquareCoverCost_eq_sInf_pos (N : ℕ) :
    quasiProgSquareCoverCost N =
      sInf {S : ℕ | ∃ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
        (∀ i, 1 ≤ D i) ∧ IsQuasiProgSquareCover N T D X ∧
          S = T * ∑ i : Fin T, (X i).card} := by
  rw [quasiProgSquareCoverCost_def]
  let S₁ : Set ℕ := {S : ℕ | ∃ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
    (∀ i, 1 ≤ D i) ∧ IsQuasiProgSquareCover N T D X ∧
      S = T * ∑ i : Fin T, (X i).card}
  let S₂ : Set ℕ := {S : ℕ | ∃ (T : ℕ) (D : Fin T → ℕ) (X : Fin T → Finset ℕ),
    IsQuasiProgSquareCover N T D X ∧ S = T * ∑ i : Fin T, (X i).card}
  change sInf S₂ = sInf S₁
  refine (sInf_eq_of_cover_le (A := S₁) (B := S₂) ?_ ?_).symm
  · rintro S ⟨T, D, X, _, hcov, hS⟩; exact ⟨T, D, X, hcov, hS⟩
  · rintro S ⟨T, D, X, hcov, hS⟩
    obtain ⟨D', hD', hcov'⟩ := hcov.exists_pos_steps
    exact ⟨T * ∑ i : Fin T, (X i).card, ⟨T, D', X, hD', hcov', rfl⟩, hS.ge⟩

end Papers.arxiv_2302_00408
