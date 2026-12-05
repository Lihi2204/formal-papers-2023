module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Davide Cenzato, Sung-Hwan
   Kim, Bojana Kodric, Riccardo Maso, Nicola Prezza, "Random Wheeler Automata",
   arXiv:2307.07267, https://arxiv.org/abs/2307.07267. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Core Definitions for Random Wheeler Automata

This module formalizes the foundational objects from Section 2 and Section 3 of Becker, Cenzato,
Kim, Kodric, Maso, and Prezza, *Random Wheeler Automata* (`arXiv:2307.07267`):

* Bit-vector and bit-matrix `L₁`/`L₁,₁` norms and `rank` operations (`bitNorm`, `bitRank`,
  `colNorm`, `matNorm`, `colPrefixSum`, `matRank`).
* Partial deterministic finite automata with states `Fin n` (source state `0`, corresponding to
  `1 ∈ [n]` in the paper) and totally ordered alphabet `Fin σ` (corresponding to `[σ]`).
* Wheeler DFAs (`WDFA n m σ` for `\mathcal{D}_{n, m, \sigma}`, `NonEffectiveWDFA n m σ` for
  `\hat{\mathcal{D}}_{n, m, \sigma}`, and `AllWDFA n σ` for `\mathcal{D}_{n, \sigma}`),
  together with a canonical embedding into `Cslib.Automata.NA`.
* The combinatorial representation sets `OutMatrix n σ m` (`\mathcal{O}_{n, \sigma, m}`),
  `InVec m n` (`\mathcal{I}_{m, n}`), `ValidInVec O` (`\mathcal{I}_O`), and `Signature n m σ`
  (`\mathcal{R}_{n, m, \sigma}`).
* The running example from Figures 1–2 of the paper (`n = 5`, `m = 6`, `σ = 2`) as an
  unconditional non-degenerate witness (`runningExampleWDFA`).
-/

public section

namespace Papers.arxiv_2307_07267

/-! ## Bit-vector and Bit-matrix Norms and Ranks -/

/-- The `L₁`-norm of a bit-vector `x : Fin k → Bool`, counting its `true` (`1`) entries. -/
@[expose]
def bitNorm {k : ℕ} (x : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ x i = true).card

/-- The prefix rank `rank(x, i)` counting `1`-bits among the first `i` entries of `x`
(indices `idx.val < i`, with `bitRank x 0 = 0`). -/
@[expose]
def bitRank {k : ℕ} (x : Fin k → Bool) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun idx : Fin k ↦ idx.val < i ∧ x idx = true).card

/-- The `L₁`-norm of column `j` of a bit-matrix `O : Matrix (Fin n) (Fin σ) Bool`. -/
@[expose]
def colNorm {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) (j : Fin σ) : ℕ :=
  bitNorm (fun u ↦ O u j)

/-- The `L₁,₁`-norm of a bit-matrix `O : Matrix (Fin n) (Fin σ) Bool`, counting its `1`-bits. -/
@[expose]
def matNorm {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin σ ↦ O p.1 p.2 = true).card

/-- The cumulative number of `1`-bits in columns strictly preceding column `j`. -/
@[expose]
def colPrefixSum {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) (j : Fin σ) : ℕ :=
  ∑ k ∈ Finset.univ.filter (· < j), colNorm O k

/-- The column-major matrix rank `rank(O, (u, j))`, equal to the number of `1`-bits in columns
`< j` plus the number of `1`-bits in column `j` at rows `≤ u`. -/
@[expose]
def matRank {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) (u : Fin n) (j : Fin σ) : ℕ :=
  colPrefixSum O j + bitRank (fun u' ↦ O u' j) (u.val + 1)

/-- Semantic characterization: `bitNorm x = S.card` whenever `x i = true ↔ i ∈ S`. -/
theorem bitNorm_eq_card_of_iff {k : ℕ} {x : Fin k → Bool} {S : Finset (Fin k)}
    (h : ∀ i : Fin k, x i = true ↔ i ∈ S) : bitNorm x = S.card := by
  unfold bitNorm
  congr 1
  ext i
  simp [h]

/-- The `L₁`-norm of the indicator bit-vector of `S : Finset (Fin k)` equals `S.card`. -/
theorem bitNorm_decide_mem {k : ℕ} (S : Finset (Fin k)) :
    bitNorm (fun i : Fin k ↦ decide (i ∈ S)) = S.card :=
  bitNorm_eq_card_of_iff fun i ↦ by simp

/-- Reindexing a bit-vector by an equivalence preserves its `L₁`-norm. -/
theorem bitNorm_comp_equiv {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) (x : Fin k₂ → Bool) :
    bitNorm (fun i ↦ x (e i)) = bitNorm x := by
  unfold bitNorm
  refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro _ _ _ _ h; exact e.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨e.symm j, by simp [hj], e.apply_symm_apply j⟩

/-- Partition identity: the number of `false` entries plus `bitNorm x` equals `k`. -/
theorem card_filter_false_add_bitNorm {k : ℕ} (x : Fin k → Bool) :
    (Finset.univ.filter fun i : Fin k ↦ x i = false).card + bitNorm x = k := by
  unfold bitNorm
  rw [← Finset.card_union_of_disjoint]
  · have huniv :
        (Finset.univ.filter fun i : Fin k ↦ x i = false) ∪
          (Finset.univ.filter fun i : Fin k ↦ x i = true) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases x i <;> simp
    rw [huniv, Finset.card_fin]
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2
    exact Bool.false_ne_true h2

/-- Semantic characterization: `bitRank x i = S.card` whenever `t ∈ S ↔ t.val < i ∧ x t = true`. -/
theorem bitRank_eq_card_of_iff {k : ℕ} {x : Fin k → Bool} {i : ℕ} {S : Finset (Fin k)}
    (h : ∀ t : Fin k, t ∈ S ↔ t.val < i ∧ x t = true) : bitRank x i = S.card := by
  unfold bitRank
  congr 1
  ext t
  simp [h]

/-- Prefix partition identity: `false` entries before `i` plus `bitRank x i` equals the prefix
count `#{t : Fin k | t.val < i}`. -/
theorem card_filter_lt_false_add_bitRank {k : ℕ} (x : Fin k → Bool) (i : ℕ) :
    (Finset.univ.filter fun t : Fin k ↦ t.val < i ∧ x t = false).card + bitRank x i =
      (Finset.univ.filter fun t : Fin k ↦ t.val < i).card := by
  unfold bitRank
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x t <;> simp
  · rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.2] at h2
    exact Bool.false_ne_true h2.2

/-- A column has positive `L₁`-norm iff it contains at least one `true` entry. -/
theorem colNorm_pos_iff {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) (j : Fin σ) :
    1 ≤ colNorm O j ↔ ∃ u : Fin n, O u j = true := by
  unfold colNorm bitNorm
  rw [Nat.succ_le_iff, Finset.card_pos]
  simp [Finset.Nonempty]

/-- A column has zero `L₁`-norm iff all its entries are `false`. -/
theorem colNorm_eq_zero_iff {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) (j : Fin σ) :
    colNorm O j = 0 ↔ ∀ u : Fin n, O u j = false := by
  unfold colNorm bitNorm
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- Semantic characterization: `matNorm O = S.card` whenever `O p.1 p.2 = true ↔ p ∈ S`. -/
theorem matNorm_eq_card_of_iff {n σ : ℕ} {O : Matrix (Fin n) (Fin σ) Bool}
    {S : Finset (Fin n × Fin σ)} (h : ∀ p : Fin n × Fin σ, O p.1 p.2 = true ↔ p ∈ S) :
    matNorm O = S.card := by
  unfold matNorm
  congr 1
  ext p
  simp [h]

/-- The `L₁,₁`-norm of the indicator matrix of `S : Finset (Fin n × Fin σ)` equals `S.card`. -/
theorem matNorm_decide_mem {n σ : ℕ} (S : Finset (Fin n × Fin σ)) :
    matNorm (fun (u : Fin n) (j : Fin σ) ↦ decide ((u, j) ∈ S)) = S.card :=
  matNorm_eq_card_of_iff fun p ↦ by simp

/-- Reshaping a bit-vector of length `n * σ` via any bijection `Fin n × Fin σ ≃ Fin (n * σ)`
preserves the total number of `1`-bits. -/
theorem matNorm_comp_equiv {n σ : ℕ} (e : Fin n × Fin σ ≃ Fin (n * σ)) (x : Fin (n * σ) → Bool) :
    matNorm (fun u j ↦ x (e (u, j))) = bitNorm x := by
  unfold matNorm bitNorm
  refine Finset.card_bij (fun p _ ↦ e p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro _ _ _ _ h; exact e.injective h
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine ⟨e.symm t, ?_, e.apply_symm_apply t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.eta, Equiv.apply_symm_apply]
    exact ht

/-- Column prefix sum equals the total number of `1`-bits in columns strictly preceding `j`. -/
theorem colPrefixSum_eq_card_lt {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) (j : Fin σ) :
    colPrefixSum O j =
      (Finset.univ.filter fun p : Fin n × Fin σ ↦ O p.1 p.2 = true ∧ p.2 < j).card := by
  unfold colPrefixSum colNorm bitNorm
  have hbi :
      (Finset.univ.filter fun p : Fin n × Fin σ ↦ O p.1 p.2 = true ∧ p.2 < j) =
        (Finset.univ.filter (· < j)).biUnion fun k : Fin σ ↦
          (Finset.univ.filter fun u : Fin n ↦ O u k = true).image fun u ↦ (u, k) := by
    ext ⟨u, k⟩
    simp [and_comm]
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1).symm
  · intro k₁ _ k₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro ⟨u, k⟩ h1 h2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨_, _, _, rfl⟩
    rcases h2 with ⟨_, _, _, hkeq⟩
    exact hne hkeq.symm

/-- Column prefix sum written with numeric index filter `k.val < j.val`. -/
theorem colPrefixSum_eq_sum_val_lt {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) (j : Fin σ) :
    colPrefixSum O j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin σ ↦ k.val < j.val), colNorm O k := by
  unfold colPrefixSum
  congr 1

@[simp]
theorem bitRank_zero {k : ℕ} (x : Fin k → Bool) : bitRank x 0 = 0 := by
  simp [bitRank]

theorem bitRank_eq_bitNorm {k : ℕ} (x : Fin k → Bool) {i : ℕ} (hi : k ≤ i) :
    bitRank x i = bitNorm x := by
  unfold bitRank bitNorm
  congr 1
  ext idx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro _
  exact lt_of_lt_of_le idx.isLt hi

theorem bitRank_succ {k : ℕ} (x : Fin k → Bool) {i : ℕ} (hi : i < k) :
    bitRank x (i + 1) = bitRank x i + if x ⟨i, hi⟩ = true then 1 else 0 := by
  unfold bitRank
  have hsplit :
      (Finset.univ.filter fun idx : Fin k ↦ idx.val < i + 1 ∧ x idx = true) =
        (Finset.univ.filter fun idx : Fin k ↦ idx.val < i ∧ x idx = true) ∪
          (if x ⟨i, hi⟩ = true then {⟨i, hi⟩} else ∅) := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    split_ifs with hx
    · simp only [Finset.mem_singleton, Fin.ext_iff]
      constructor
      · rintro ⟨hlt, hxi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inl ⟨h, hxi⟩
        · exact Or.inr h
      · rintro (⟨h, hxi⟩ | h)
        · exact ⟨Nat.lt_succ_of_lt h, hxi⟩
        · refine ⟨by omega, ?_⟩
          have : idx = ⟨i, hi⟩ := Fin.ext h
          simpa [this] using hx
    · simp only [Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨hlt, hxi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact ⟨h, hxi⟩
        · have : idx = ⟨i, hi⟩ := Fin.ext h
          exact False.elim (hx (by simpa [this] using hxi))
      · rintro ⟨h, hxi⟩
        exact ⟨Nat.lt_succ_of_lt h, hxi⟩
  have hdisj :
      Disjoint (Finset.univ.filter fun idx : Fin k ↦ idx.val < i ∧ x idx = true)
        (if x ⟨i, hi⟩ = true then {⟨i, hi⟩} else ∅) := by
    split_ifs
    · simp only [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h
      exact Nat.lt_irrefl i h.1
    · exact Finset.disjoint_empty_right _
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  split_ifs <;> simp

/-- Step formula for `matRank` at a `true` entry `(⟨k, hk⟩, j)`. -/
theorem matRank_of_true_eq_succ {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) {k : ℕ} (hk : k < n)
    (j : Fin σ) (hO : O ⟨k, hk⟩ j = true) :
    matRank O ⟨k, hk⟩ j = colPrefixSum O j + bitRank (fun u' ↦ O u' j) k + 1 := by
  unfold matRank
  have hstep := bitRank_succ (fun u' ↦ O u' j) hk
  simp only [hO, ↓reduceIte] at hstep
  dsimp only
  omega

theorem bitRank_mono {k : ℕ} (x : Fin k → Bool) {i j : ℕ} (hij : i ≤ j) :
    bitRank x i ≤ bitRank x j := by
  unfold bitRank
  refine Finset.card_le_card fun idx hidx ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
  exact ⟨lt_of_lt_of_le hidx.1 hij, hidx.2⟩

theorem bitRank_le_bitNorm {k : ℕ} (x : Fin k → Bool) (i : ℕ) :
    bitRank x i ≤ bitNorm x := by
  unfold bitRank bitNorm
  exact Finset.card_le_card fun idx hidx ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
    exact hidx.2

theorem bitRank_lt_of_true {k : ℕ} (x : Fin k → Bool) {i j : ℕ} {p : Fin k}
    (hip : i ≤ p.val) (hpj : p.val < j) (hp : x p = true) :
    bitRank x i < bitRank x j := by
  unfold bitRank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun idx hidx ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
    exact ⟨lt_trans hidx.1 (lt_of_le_of_lt hip hpj), hidx.2⟩
  · have hmem : p ∈ Finset.univ.filter fun idx : Fin k ↦ idx.val < j ∧ x idx = true := by
      simp [hpj, hp]
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    omega

theorem bitRank_pos_of_zero_true {k : ℕ} (x : Fin k → Bool) {i : ℕ} (hi : 0 < i)
    (hk : 0 < k) (h0 : x ⟨0, hk⟩ = true) :
    1 ≤ bitRank x i := by
  have h := bitRank_lt_of_true x (p := ⟨0, hk⟩) (Nat.zero_le 0) hi h0
  rw [bitRank_zero] at h
  exact h

theorem bitRank_le_self {k : ℕ} (x : Fin k → Bool) (i : ℕ) : bitRank x i ≤ i := by
  unfold bitRank
  have hsub : (Finset.univ.filter fun idx : Fin k ↦ idx.val < i ∧ x idx = true) ⊆
      Finset.univ.filter fun idx : Fin k ↦ idx.val < i :=
    fun idx hidx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      exact hidx.1
  calc
    (Finset.univ.filter fun idx : Fin k ↦ idx.val < i ∧ x idx = true).card
        ≤ (Finset.univ.filter fun idx : Fin k ↦ idx.val < i).card := Finset.card_le_card hsub
    _ ≤ (Finset.range i).card := by
      refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
      · intro idx hidx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr hidx)
      · intro a _ b _ hab
        exact Fin.ext hab
    _ = i := Finset.card_range i

theorem bitNorm_le {k : ℕ} (x : Fin k → Bool) : bitNorm x ≤ k := by
  simpa [bitNorm] using (Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun i ↦ x i = true))

theorem matNorm_eq_sum_colNorm {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) :
    matNorm O = ∑ j : Fin σ, colNorm O j := by
  unfold matNorm colNorm bitNorm
  have h1 :
      (Finset.univ.filter fun p : Fin n × Fin σ ↦ O p.1 p.2 = true) =
        Finset.univ.biUnion fun j : Fin σ ↦
          (Finset.univ.filter fun u : Fin n ↦ O u j = true).image fun u ↦ (u, j) := by
    ext ⟨u, j⟩
    simp
  rw [h1, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1
  · intro j₁ _ j₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro ⟨u, j⟩ h1 h2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨_, _, _, rfl⟩
    rcases h2 with ⟨_, _, _, hjeq⟩
    exact hne hjeq.symm

theorem matNorm_le {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) : matNorm O ≤ n * σ := by
  rw [matNorm_eq_sum_colNorm]
  calc
    ∑ j : Fin σ, colNorm O j ≤ ∑ _j : Fin σ, n :=
      Finset.sum_le_sum fun j _ ↦ bitNorm_le (fun u ↦ O u j)
    _ = n * σ := by simp [Nat.mul_comm]

theorem colPrefixSum_zero {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) (hσ : 0 < σ) :
    colPrefixSum O ⟨0, hσ⟩ = 0 := by
  unfold colPrefixSum
  have hempty : (Finset.univ.filter fun k : Fin σ ↦ k < ⟨0, hσ⟩) = ∅ := by
    ext k
    simp [Fin.lt_def]
  rw [hempty, Finset.sum_empty]

theorem colPrefixSum_add_colNorm_le {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) (j : Fin σ) :
    colPrefixSum O j + colNorm O j ≤ matNorm O := by
  rw [colPrefixSum, matNorm_eq_sum_colNorm, add_comm]
  have hmem : j ∉ Finset.univ.filter (· < j) := by simp
  rw [← Finset.sum_insert hmem]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem colPrefixSum_add_colNorm_le_of_lt {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool)
    {j₁ j₂ : Fin σ} (h : j₁ < j₂) :
    colPrefixSum O j₁ + colNorm O j₁ ≤ colPrefixSum O j₂ := by
  unfold colPrefixSum
  rw [add_comm]
  have hmem : j₁ ∉ Finset.univ.filter (· < j₁) := by simp
  rw [← Finset.sum_insert hmem]
  refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  rcases hk with rfl | hlt
  · exact h
  · exact lt_trans hlt h

theorem colPrefixSum_lt_of_lt {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool)
    {j₁ j₂ : Fin σ} (h : j₁ < j₂) (hpos : 1 ≤ colNorm O j₁) :
    colPrefixSum O j₁ < colPrefixSum O j₂ := by
  have hle := colPrefixSum_add_colNorm_le_of_lt O h
  omega

/-- Column-major matrix rank equals the cardinality of `1`-entries weakly preceding `(u, j)`
in column-major order `(j', u') ≤ (j, u)`. -/
theorem matRank_eq_card_lex {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) (u : Fin n) (j : Fin σ) :
    matRank O u j =
      (Finset.univ.filter fun p : Fin n × Fin σ ↦
        O p.1 p.2 = true ∧ (p.2 < j ∨ (p.2 = j ∧ p.1 ≤ u))).card := by
  unfold matRank colPrefixSum colNorm bitNorm bitRank
  set Slt : Finset (Fin n × Fin σ) :=
    Finset.univ.filter fun p : Fin n × Fin σ ↦ O p.1 p.2 = true ∧ p.2 < j
  set Seq : Finset (Fin n × Fin σ) :=
    Finset.univ.filter fun p : Fin n × Fin σ ↦ O p.1 p.2 = true ∧ p.2 = j ∧ p.1 ≤ u
  have hunion :
      (Finset.univ.filter fun p : Fin n × Fin σ ↦
        O p.1 p.2 = true ∧ (p.2 < j ∨ (p.2 = j ∧ p.1 ≤ u))) = Slt ∪ Seq := by
    ext p
    simp [Slt, Seq, and_or_left]
  have hdisj : Disjoint Slt Seq := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Slt, Seq, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact ne_of_lt h1.2 h2.2.1
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · have hSlt :
        Slt = (Finset.univ.filter (· < j)).biUnion fun k : Fin σ ↦
          (Finset.univ.filter fun u' : Fin n ↦ O u' k = true).image fun u' ↦ (u', k) := by
      ext ⟨u', k⟩
      simp [Slt, and_comm]
    rw [hSlt, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1).symm
    · intro k₁ _ k₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro ⟨u', k⟩ h1 h2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨_, _, _, rfl⟩
      rcases h2 with ⟨_, _, _, hkeq⟩
      exact hne hkeq.symm
  · have hSeq :
        Seq = (Finset.univ.filter fun u' : Fin n ↦ u'.val < u.val + 1 ∧ O u' j = true).image
          fun u' ↦ (u', j) := by
      ext ⟨u', k⟩
      simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hO, rfl, hle⟩
        exact ⟨u', ⟨Nat.lt_succ_of_le (Fin.le_def.mp hle), hO⟩, rfl, rfl⟩
      · rintro ⟨u₀, ⟨hlt, hO⟩, rfl, rfl⟩
        exact ⟨hO, rfl, Fin.le_def.mpr (Nat.lt_succ_iff.mp hlt)⟩
    rw [hSeq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1]

theorem matRank_pos {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) {u : Fin n} {j : Fin σ}
    (hO : O u j = true) :
    1 ≤ matRank O u j := by
  rw [matRank_eq_card_lex]
  exact Finset.card_pos.mpr ⟨(u, j), by simp [hO]⟩

theorem matRank_le_matNorm {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) (u : Fin n) (j : Fin σ) :
    matRank O u j ≤ matNorm O := by
  rw [matRank_eq_card_lex, matNorm]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.1

theorem colPrefixSum_lt_matRank {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool)
    {u : Fin n} {j : Fin σ} (hO : O u j = true) :
    colPrefixSum O j < matRank O u j := by
  unfold matRank
  have hpos : 0 < bitRank (fun u' ↦ O u' j) (u.val + 1) := by
    have := bitRank_lt_of_true (fun u' ↦ O u' j) (i := 0) (j := u.val + 1) (p := u)
      (Nat.zero_le _) (Nat.lt_succ_self _) hO
    simpa using this
  omega

theorem matRank_le_colPrefixSum_add {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool)
    (u : Fin n) (j : Fin σ) :
    matRank O u j ≤ colPrefixSum O j + colNorm O j := by
  unfold matRank colNorm
  exact Nat.add_le_add_left (bitRank_le_bitNorm _ _) _

theorem matRank_lt_of_col_lt {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool)
    {u₁ u₂ : Fin n} {j₁ j₂ : Fin σ} (h₂ : O u₂ j₂ = true) (hj : j₁ < j₂) :
    matRank O u₁ j₁ < matRank O u₂ j₂ := by
  calc
    matRank O u₁ j₁ ≤ colPrefixSum O j₁ + colNorm O j₁ := matRank_le_colPrefixSum_add O u₁ j₁
    _ ≤ colPrefixSum O j₂ := colPrefixSum_add_colNorm_le_of_lt O hj
    _ < matRank O u₂ j₂ := colPrefixSum_lt_matRank O h₂

theorem matRank_lt_of_row_lt {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool)
    {u₁ u₂ : Fin n} {j : Fin σ} (h₂ : O u₂ j = true) (hu : u₁ < u₂) :
    matRank O u₁ j < matRank O u₂ j := by
  unfold matRank
  have hlt : bitRank (fun u' ↦ O u' j) (u₁.val + 1) < bitRank (fun u' ↦ O u' j) (u₂.val + 1) :=
    bitRank_lt_of_true (fun u' ↦ O u' j) (p := u₂)
      (Nat.succ_le_of_lt (Fin.lt_def.mp hu)) (Nat.lt_succ_self _) h₂
  omega

/-- Column-major `matRank` gives a bijection between the `1`-entries of `O` and
`Fin (matNorm O)` (sending `(u, j)` to `matRank O u j - 1`). -/
@[expose]
noncomputable def nonzeroEntriesEquiv {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool) :
    { p : Fin n × Fin σ // O p.1 p.2 = true } ≃ Fin (matNorm O) := by
  refine Equiv.ofBijective
    (fun p ↦ ⟨matRank O p.1.1 p.1.2 - 1, ?_⟩) ?_
  · have hpos := matRank_pos O p.2
    have hle := matRank_le_matNorm O p.1.1 p.1.2
    omega
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro ⟨⟨u₁, j₁⟩, h₁⟩ ⟨⟨u₂, j₂⟩, h₂⟩ heq
      have hrank : matRank O u₁ j₁ = matRank O u₂ j₂ := by
        have hv : matRank O u₁ j₁ - 1 = matRank O u₂ j₂ - 1 := by
          exact congrArg Fin.val heq
        have hp1 : 1 ≤ matRank O u₁ j₁ := matRank_pos O h₁
        have hp2 : 1 ≤ matRank O u₂ j₂ := matRank_pos O h₂
        omega
      rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
      · exact False.elim (ne_of_lt (matRank_lt_of_col_lt O h₂ hj) hrank)
      · rcases lt_trichotomy u₁ u₂ with hu | rfl | hu
        · exact False.elim (ne_of_lt (matRank_lt_of_row_lt O h₂ hu) hrank)
        · rfl
        · exact False.elim (ne_of_gt (matRank_lt_of_row_lt O h₁ hu) hrank)
      · exact False.elim (ne_of_gt (matRank_lt_of_col_lt O h₁ hj) hrank)
    · rw [Fintype.card_fin, Fintype.card_subtype, matNorm]

@[simp]
theorem nonzeroEntriesEquiv_val {n σ : ℕ} (O : Matrix (Fin n) (Fin σ) Bool)
    (p : { p : Fin n × Fin σ // O p.1 p.2 = true }) :
    (nonzeroEntriesEquiv O p).val = matRank O p.1.1 p.1.2 - 1 :=
  rfl

/-! ## Partial DFAs and Wheeler DFAs (Definitions 1–3, Corollary 18, Theorem 15) -/

/-- Number of defined transitions in a partial transition function
`δ : Fin n → Fin σ → Option (Fin n)`. -/
@[expose]
def edgeCount {n σ : ℕ} (δ : Fin n → Fin σ → Option (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin σ ↦ (δ p.1 p.2).isSome).card

/-- Set of out-neighbors `δ^{out}(v)` of state `v` (Section 2). -/
@[expose]
def outNeighbors {n σ : ℕ} (δ : Fin n → Fin σ → Option (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun w ↦ ∃ j : Fin σ, δ v j = some w

/-- Set of in-neighbors `δ^{in}(v)` of state `v` (Section 2). -/
@[expose]
def inNeighbors {n σ : ℕ} (δ : Fin n → Fin σ → Option (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u ↦ ∃ j : Fin σ, δ u j = some v

/-- Set of incoming transitions `{(u, j) | δ(u, j) = v}` targeting state `v`. -/
@[expose]
def inEdges {n σ : ℕ} (δ : Fin n → Fin σ → Option (Fin n)) (v : Fin n) :
    Finset (Fin n × Fin σ) :=
  Finset.univ.filter fun p ↦ δ p.1 p.2 = some v

/-- In-degree of state `v`, counting incoming transitions targeting `v`. -/
@[expose]
def inDeg {n σ : ℕ} (δ : Fin n → Fin σ → Option (Fin n)) (v : Fin n) : ℕ :=
  (inEdges δ v).card

/-- The two Wheeler order axioms on a partial DFA transition function `δ` with canonical state
order `0 < 1 < ... < n - 1` and alphabet order `0 < 1 < ... < σ - 1` (Definition 2). -/
@[expose]
def IsWheelerTransition {n σ : ℕ} (δ : Fin n → Fin σ → Option (Fin n)) : Prop :=
  (∀ u v u' v' : Fin n, ∀ a a' : Fin σ,
    δ u a = some u' → δ v a' = some v' → a < a' → u' < v') ∧
  (∀ u v u' v' : Fin n, ∀ a : Fin σ,
    δ u a = some u' → δ v a = some v' → u' ≠ v' → u < v → u' < v')

instance instDecidableIsWheelerTransition {n σ : ℕ} (δ : Fin n → Fin σ → Option (Fin n)) :
    Decidable (IsWheelerTransition δ) := by
  unfold IsWheelerTransition
  infer_instance

/-- Wheeler axiom (i) implies input-consistency: all incoming transitions to a state carry the
same label (Section 2, after Definition 2). -/
theorem IsWheelerTransition.inputConsistent {n σ : ℕ} {δ : Fin n → Fin σ → Option (Fin n)}
    (hW : IsWheelerTransition δ) {u v w : Fin n} {a a' : Fin σ}
    (h₁ : δ u a = some w) (h₂ : δ v a' = some w) :
    a = a' := by
  rcases lt_trichotomy a a' with hlt | heq | hgt
  · exact False.elim (lt_irrefl w (hW.1 u v w w a a' h₁ h₂ hlt))
  · exact heq
  · exact False.elim (lt_irrefl w (hW.1 v u w w a' a h₂ h₁ hgt))

/-- Monotonicity form of Wheeler axiom (ii): for fixed label `a`, `u ≤ v` implies `u' ≤ v'`. -/
theorem IsWheelerTransition.wheeler_pred_le {n σ : ℕ} {δ : Fin n → Fin σ → Option (Fin n)}
    (hW : IsWheelerTransition δ) {u v u' v' : Fin n} {a : Fin σ}
    (h₁ : δ u a = some u') (h₂ : δ v a = some v') (huv : u ≤ v) :
    u' ≤ v' := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · rw [h₁] at h₂
    exact le_of_eq (Option.some.inj h₂)
  · by_cases heq : u' = v'
    · exact le_of_eq heq
    · exact le_of_lt (hW.2 u v u' v' a h₁ h₂ heq hlt)

/-- By input-consistency, `|δ^{in}(v)|` (number of in-neighbors) equals the number of incoming
transitions `inDeg δ v` for every Wheeler transition function. -/
theorem IsWheelerTransition.card_inNeighbors_eq_inDeg {n σ : ℕ}
    {δ : Fin n → Fin σ → Option (Fin n)} (hW : IsWheelerTransition δ) (v : Fin n) :
    (inNeighbors δ v).card = inDeg δ v := by
  unfold inNeighbors inDeg inEdges
  refine (Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨p.2, hp⟩
  · intro p₁ hp₁ p₂ hp₂ hfst
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have hj : p₁.2 = p₂.2 := hW.inputConsistent hp₁ hp₂
    exact Prod.ext hfst hj
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨j, hj⟩
    exact ⟨(u, j), by simp [hj], rfl⟩

/-- The sum of in-degrees over all states equals the total number of transitions. -/
theorem sum_inDeg_eq_edgeCount {n σ : ℕ} (δ : Fin n → Fin σ → Option (Fin n)) :
    ∑ v : Fin n, inDeg δ v = edgeCount δ := by
  unfold inDeg inEdges edgeCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp [Option.isSome_iff_exists]
  · intro v₁ _ v₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2
    exact hne (Option.some.inj h2)

/-- The `L₁,₁`-norm of the transition indicator matrix `(δ u j).isSome` equals `edgeCount δ`. -/
theorem matNorm_isSome_eq_edgeCount {n σ : ℕ} (δ : Fin n → Fin σ → Option (Fin n)) :
    matNorm (fun u j ↦ (δ u j).isSome) = edgeCount δ := rfl

/-- Semantic characterization: `edgeCount δ = S.card` whenever `(δ p.1 p.2).isSome = true ↔ p ∈ S`.
-/
theorem edgeCount_eq_card_of_iff {n σ : ℕ} {δ : Fin n → Fin σ → Option (Fin n)}
    {S : Finset (Fin n × Fin σ)}
    (h : ∀ p : Fin n × Fin σ, (δ p.1 p.2).isSome = true ↔ p ∈ S) :
    edgeCount δ = S.card := by
  unfold edgeCount
  congr 1
  ext p
  simp [h]

/-- Reindexing transitions along an alphabet embedding covering all active labels preserves
`edgeCount`. -/
theorem edgeCount_comp_emb {n σ k : ℕ} (δ : Fin n → Fin σ → Option (Fin n)) (emb : Fin k ↪ Fin σ)
    (hcover : ∀ u j, (δ u j).isSome = true → j ∈ Set.range emb) :
    edgeCount (fun u c ↦ δ u (emb c)) = edgeCount δ := by
  unfold edgeCount
  refine Finset.card_bij (fun p _ ↦ (p.1, emb p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro _ _ _ _ h
    exact Prod.ext (Prod.mk.inj h).1 (emb.injective (Prod.mk.inj h).2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hcover p.1 p.2 hp with ⟨c, hc⟩
    exact ⟨(p.1, c), by simp [hc, hp], Prod.ext rfl hc⟩

/-- Membership characterization for the set of incoming transitions `inEdges δ v`. -/
theorem mem_inEdges_iff {n σ : ℕ} (δ : Fin n → Fin σ → Option (Fin n)) (v : Fin n)
    (p : Fin n × Fin σ) : p ∈ inEdges δ v ↔ δ p.1 p.2 = some v := by
  unfold inEdges
  simp

/-- Summing `inDeg δ w` over a predicate `P` counts transitions whose target satisfies `P`. -/
theorem sum_inDeg_filter_eq_card {n σ : ℕ} (δ : Fin n → Fin σ → Option (Fin n))
    (P : Fin n → Prop) [DecidablePred P] :
    (∑ w ∈ Finset.univ.filter P, inDeg δ w) =
      (Finset.univ.filter fun p : Fin n × Fin σ ↦ ∃ w : Fin n, δ p.1 p.2 = some w ∧ P w).card := by
  unfold inDeg inEdges
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hPw, hp⟩; exact ⟨w, hp, hPw⟩
    · rintro ⟨w, hp, hPw⟩; exact ⟨w, hPw, hp⟩
  · intro w₁ _ w₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2
    exact hne (Option.some.inj h2)

/-- Adding `inDeg δ v` to the count of incoming transitions targeting `{w | 0 < w < v}` yields the
count of incoming transitions targeting `{w | 0 < w ≤ v}` (when `0 < v.val`). -/
theorem card_inEdges_lt_add_inDeg {n σ : ℕ} (δ : Fin n → Fin σ → Option (Fin n))
    {v : Fin n} (hv : 0 < v.val) :
    (Finset.univ.filter fun p : Fin n × Fin σ ↦
        ∃ w : Fin n, δ p.1 p.2 = some w ∧ 0 < w.val ∧ w < v).card + inDeg δ v =
      (Finset.univ.filter fun p : Fin n × Fin σ ↦
        ∃ w : Fin n, δ p.1 p.2 = some w ∧ 0 < w.val ∧ w ≤ v).card := by
  unfold inDeg inEdges
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨w, hp, hwpos, hwlt⟩ | hp)
      · exact ⟨w, hp, hwpos, le_of_lt hwlt⟩
      · exact ⟨v, hp, hv, le_refl v⟩
    · rintro ⟨w, hp, hwpos, hwle⟩
      rcases eq_or_lt_of_le hwle with rfl | hlt
      · exact Or.inr hp
      · exact Or.inl ⟨w, hp, hwpos, hlt⟩
  · rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨w, hp, _, hwlt⟩
    rw [h2] at hp
    exact ne_of_lt hwlt (Option.some.inj hp).symm

/-- A Wheeler DFA in `\mathcal{D}_{n, m, \sigma}` (Definitions 1–3): `n` states `Fin n` with
source state `0`, effective ordered alphabet `Fin σ`, `m` partial transitions, non-zero in-degree
precisely on non-source states `v > 0`, and Wheeler order `0 < 1 < ... < n - 1`. -/
@[ext]
structure WDFA (n m σ : ℕ) where
  /-- The partial transition function `δ : Fin n → Fin σ → Option (Fin n)`. -/
  δ : Fin n → Fin σ → Option (Fin n)
  /-- Exact number of defined transitions equals `m`. -/
  edgeCount_eq : edgeCount δ = m
  /-- Exactly the non-source states (`0 < v.val`) have non-zero in-degree. -/
  inDeg_pos_iff : ∀ v : Fin n, (∃ u : Fin n, ∃ j : Fin σ, δ u j = some v) ↔ 0 < v.val
  /-- The alphabet is effective: every letter labels at least one transition. -/
  effective : ∀ j : Fin σ, ∃ u v : Fin n, δ u j = some v
  /-- The canonical state order `0 < 1 < ... < n - 1` is a Wheeler order. -/
  wheeler : IsWheelerTransition δ

/-- Canonical embedding of a `WDFA` into `Cslib.Automata.NA`, viewing partial deterministic
transitions as a labeled transition relation with singleton start set `{0}`. -/
@[expose]
def WDFA.toCslibNA {n m σ : ℕ} (D : WDFA n m σ) : Cslib.Automata.NA (Fin n) (Fin σ) where
  Tr u j v := D.δ u j = some v
  start := {v | v.val = 0}

instance instDecidableEqWDFA {n m σ : ℕ} : DecidableEq (WDFA n m σ) :=
  Function.Injective.decidableEq fun _ _ h ↦ WDFA.ext h

instance instFintypeWDFA {n m σ : ℕ} : Fintype (WDFA n m σ) :=
  Fintype.ofEquiv
    { δ : Fin n → Fin σ → Option (Fin n) //
        edgeCount δ = m ∧
        (∀ v : Fin n, (∃ u : Fin n, ∃ j : Fin σ, δ u j = some v) ↔ 0 < v.val) ∧
        (∀ j : Fin σ, ∃ u v : Fin n, δ u j = some v) ∧
        IsWheelerTransition δ }
    { toFun := fun s ↦ ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2⟩
      invFun := fun D ↦ ⟨D.δ, D.edgeCount_eq, D.inDeg_pos_iff, D.effective, D.wheeler⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- For a `WDFA`, state `0` (source) has in-degree `0` and every non-source state has in-degree
at least `1`. -/
theorem WDFA.inDeg_eq_zero_of_source {n m σ : ℕ} (D : WDFA n m σ) {v : Fin n} (hv : v.val = 0) :
    inDeg D.δ v = 0 := by
  unfold inDeg inEdges
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have := (D.inDeg_pos_iff v).mp ⟨p.1, p.2, hp⟩
  omega

/-- Every non-source state of a `WDFA` has at least one incoming transition. -/
theorem WDFA.inDeg_pos_of_pos {n m σ : ℕ} (D : WDFA n m σ) {v : Fin n} (hv : 0 < v.val) :
    1 ≤ inDeg D.δ v := by
  rcases (D.inDeg_pos_iff v).mpr hv with ⟨u, j, huj⟩
  unfold inDeg inEdges
  exact Finset.card_pos.mpr ⟨(u, j), by simp [huj]⟩

/-- The sum of in-degrees over non-source states of a `WDFA` equals `m`. -/
theorem WDFA.sum_inDeg_pos_eq {n m σ : ℕ} (D : WDFA n m σ) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ 0 < v.val), inDeg D.δ v = m := by
  calc
    ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ 0 < v.val), inDeg D.δ v
        = ∑ v : Fin n, inDeg D.δ v := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hv
      exact D.inDeg_eq_zero_of_source hv
    _ = edgeCount D.δ := sum_inDeg_eq_edgeCount D.δ
    _ = m := D.edgeCount_eq

/-- Number of non-source states `{v : Fin n | 0 < v.val}` equals `n - 1`. -/
theorem card_pos_fin (n : ℕ) :
    (Finset.univ.filter (fun v : Fin n ↦ 0 < v.val)).card = n - 1 := by
  cases n with
  | zero => simp
  | succ k =>
    have h : (Finset.univ.filter (fun v : Fin (k + 1) ↦ 0 < v.val)) =
        Finset.univ.erase ⟨0, Nat.succ_pos k⟩ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
        Fin.ext_iff]
      omega
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

/-- Standing lower bound `n - 1 ≤ m` whenever `\mathcal{D}_{n, m, \sigma}` is nonempty
(Section 2, after Problem 4). -/
theorem WDFA.le_edgeCount {n m σ : ℕ} (D : WDFA n m σ) : n - 1 ≤ m := by
  rw [← D.sum_inDeg_pos_eq, ← card_pos_fin n]
  calc
    (Finset.univ.filter (fun v : Fin n ↦ 0 < v.val)).card
        = ∑ _v ∈ Finset.univ.filter (fun v : Fin n ↦ 0 < v.val), 1 := by simp
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ 0 < v.val), inDeg D.δ v :=
      Finset.sum_le_sum fun v hv ↦ D.inDeg_pos_of_pos (Finset.mem_filter.mp hv).2

/-- Standing upper bound `m ≤ n * σ` whenever `\mathcal{D}_{n, m, \sigma}` is nonempty. -/
theorem WDFA.edgeCount_le {n m σ : ℕ} (D : WDFA n m σ) : m ≤ n * σ := by
  rw [← D.edgeCount_eq, edgeCount]
  calc
    (Finset.univ.filter fun p : Fin n × Fin σ ↦ (D.δ p.1 p.2).isSome).card
        ≤ (Finset.univ : Finset (Fin n × Fin σ)).card := Finset.card_filter_le _ _
    _ = n * σ := by simp

/-- Standing alphabet bound `σ ≤ n - 1` whenever `\mathcal{D}_{n, m, \sigma}` is nonempty,
by input-consistency and effectiveness (Section 2, after Problem 4). -/
theorem WDFA.sigma_le {n m σ : ℕ} (D : WDFA n m σ) : σ ≤ n - 1 := by
  classical
  have hdest : ∀ j : Fin σ, ∃ v : Fin n, 0 < v.val ∧ ∃ u : Fin n, D.δ u j = some v := by
    intro j
    rcases D.effective j with ⟨u, v, huv⟩
    exact ⟨v, (D.inDeg_pos_iff v).mp ⟨u, j, huv⟩, u, huv⟩
  choose f hfpos hfedge using hdest
  have hinj : Function.Injective f := by
    intro j₁ j₂ heq
    rcases hfedge j₁ with ⟨u₁, h₁⟩
    rcases hfedge j₂ with ⟨u₂, h₂⟩
    rw [heq] at h₁
    exact D.wheeler.inputConsistent h₁ h₂
  have hcard :
      (Finset.univ : Finset (Fin σ)).card ≤
        (Finset.univ.filter (fun v : Fin n ↦ 0 < v.val)).card := by
    refine Finset.card_le_card_of_injOn f ?_ (fun _ _ _ _ h ↦ hinj h)
    intro j _
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfpos j⟩)
  rw [Finset.card_fin, card_pos_fin n] at hcard
  exact hcard

/-- A Wheeler DFA in `\hat{\mathcal{D}}_{n, m, \sigma}` (Corollary 18) whose alphabet `Fin σ` is
not required to be effective. -/
@[ext]
structure NonEffectiveWDFA (n m σ : ℕ) where
  /-- The partial transition function `δ : Fin n → Fin σ → Option (Fin n)`. -/
  δ : Fin n → Fin σ → Option (Fin n)
  /-- Exact number of defined transitions equals `m`. -/
  edgeCount_eq : edgeCount δ = m
  /-- Exactly the non-source states (`0 < v.val`) have non-zero in-degree. -/
  inDeg_pos_iff : ∀ v : Fin n, (∃ u : Fin n, ∃ j : Fin σ, δ u j = some v) ↔ 0 < v.val
  /-- The canonical state order `0 < 1 < ... < n - 1` is a Wheeler order. -/
  wheeler : IsWheelerTransition δ

instance instDecidableEqNonEffectiveWDFA {n m σ : ℕ} : DecidableEq (NonEffectiveWDFA n m σ) :=
  Function.Injective.decidableEq fun _ _ h ↦ NonEffectiveWDFA.ext h

instance instFintypeNonEffectiveWDFA {n m σ : ℕ} : Fintype (NonEffectiveWDFA n m σ) :=
  Fintype.ofEquiv
    { δ : Fin n → Fin σ → Option (Fin n) //
        edgeCount δ = m ∧
        (∀ v : Fin n, (∃ u : Fin n, ∃ j : Fin σ, δ u j = some v) ↔ 0 < v.val) ∧
        IsWheelerTransition δ }
    { toFun := fun s ↦ ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩
      invFun := fun D ↦ ⟨D.δ, D.edgeCount_eq, D.inDeg_pos_iff, D.wheeler⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- A Wheeler DFA in `\mathcal{D}_{n, \sigma} = \bigcup_m \mathcal{D}_{n, m, \sigma}`
(Section 5, Theorem 15) with `n` states, effective alphabet `Fin σ`, and arbitrary edge count. -/
@[ext]
structure AllWDFA (n σ : ℕ) where
  /-- The partial transition function `δ : Fin n → Fin σ → Option (Fin n)`. -/
  δ : Fin n → Fin σ → Option (Fin n)
  /-- Exactly the non-source states (`0 < v.val`) have non-zero in-degree. -/
  inDeg_pos_iff : ∀ v : Fin n, (∃ u : Fin n, ∃ j : Fin σ, δ u j = some v) ↔ 0 < v.val
  /-- The alphabet is effective: every letter labels at least one transition. -/
  effective : ∀ j : Fin σ, ∃ u v : Fin n, δ u j = some v
  /-- The canonical state order `0 < 1 < ... < n - 1` is a Wheeler order. -/
  wheeler : IsWheelerTransition δ

instance instDecidableEqAllWDFA {n σ : ℕ} : DecidableEq (AllWDFA n σ) :=
  Function.Injective.decidableEq fun _ _ h ↦ AllWDFA.ext h

instance instFintypeAllWDFA {n σ : ℕ} : Fintype (AllWDFA n σ) :=
  Fintype.ofEquiv
    { δ : Fin n → Fin σ → Option (Fin n) //
        (∀ v : Fin n, (∃ u : Fin n, ∃ j : Fin σ, δ u j = some v) ↔ 0 < v.val) ∧
        (∀ j : Fin σ, ∃ u v : Fin n, δ u j = some v) ∧
        IsWheelerTransition δ }
    { toFun := fun s ↦ ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩
      invFun := fun D ↦ ⟨D.δ, D.inDeg_pos_iff, D.effective, D.wheeler⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-! ## Combinatorial Representation Sets (Definitions 5–7) -/

/-- Out-transition bit-matrix set `\mathcal{O}_{n, \sigma, m}` (Definition 5): `n × σ` binary
matrices with `L₁,₁`-norm `m` and at least one `1`-bit in every column. -/
@[ext]
structure OutMatrix (n σ m : ℕ) where
  /-- The underlying `n × σ` binary matrix. -/
  val : Matrix (Fin n) (Fin σ) Bool
  /-- Total number of `1`-bits equals `m`. -/
  norm_eq : matNorm val = m
  /-- Every column contains at least one `1`-bit. -/
  colNorm_pos : ∀ j : Fin σ, 1 ≤ colNorm val j

instance instDecidableEqOutMatrix {n σ m : ℕ} : DecidableEq (OutMatrix n σ m) :=
  Function.Injective.decidableEq fun _ _ h ↦ OutMatrix.ext h

instance instFintypeOutMatrix {n σ m : ℕ} : Fintype (OutMatrix n σ m) :=
  Fintype.ofEquiv
    { O : Matrix (Fin n) (Fin σ) Bool // matNorm O = m ∧ ∀ j : Fin σ, 1 ≤ colNorm O j }
    { toFun := fun s ↦ ⟨s.1, s.2.1, s.2.2⟩
      invFun := fun O ↦ ⟨O.val, O.norm_eq, O.colNorm_pos⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- For `O ∈ \mathcal{O}_{n, \sigma, m}`, every column prefix sum `colPrefixSum O.val j` is
strictly less than `m`, so it indexes a valid position in `Fin m`. -/
theorem OutMatrix.colPrefixSum_lt {n σ m : ℕ} (O : OutMatrix n σ m) (j : Fin σ) :
    colPrefixSum O.val j < m := by
  have hle := colPrefixSum_add_colNorm_le O.val j
  have hpos := O.colNorm_pos j
  rw [O.norm_eq] at hle
  omega

/-- The starting index in `Fin m` of the transitions labeled `j` for `O ∈ \mathcal{O}_{n, σ, m}`,
corresponding to `1 + ∑_{k=1}^{j-1} ‖O_k‖` in 1-indexed paper notation. -/
@[expose]
def OutMatrix.colStart {n σ m : ℕ} (O : OutMatrix n σ m) (j : Fin σ) : Fin m :=
  ⟨colPrefixSum O.val j, O.colPrefixSum_lt j⟩

/-- The underlying natural-number index of `O.colStart j` is `colPrefixSum O.val j`. -/
theorem OutMatrix.colStart_val {n σ m : ℕ} (O : OutMatrix n σ m) (j : Fin σ) :
    (O.colStart j).val = colPrefixSum O.val j := rfl

/-- Column starting indices `O.colStart` are strictly increasing in `j`. -/
theorem OutMatrix.colStart_strictMono {n σ m : ℕ} (O : OutMatrix n σ m) :
    StrictMono O.colStart := by
  intro j₁ j₂ hj
  exact Fin.lt_def.mpr (colPrefixSum_lt_of_lt O.val hj (O.colNorm_pos j₁))

/-- In-transition bit-vector set `\mathcal{I}_{m, n}` (Definition 5): length-`m` binary vectors
with `n - 1` ones. -/
@[ext]
structure InVec (m n : ℕ) where
  /-- The underlying bit-vector of length `m`. -/
  val : Fin m → Bool
  /-- Number of `1`-bits equals `n - 1`. -/
  norm_eq : bitNorm val = n - 1

instance instDecidableEqInVec {m n : ℕ} : DecidableEq (InVec m n) :=
  Function.Injective.decidableEq fun _ _ h ↦ InVec.ext h

instance instFintypeInVec {m n : ℕ} : Fintype (InVec m n) :=
  Fintype.ofEquiv
    { I : Fin m → Bool // bitNorm I = n - 1 }
    { toFun := fun s ↦ ⟨s.1, s.2⟩
      invFun := fun I ↦ ⟨I.val, I.norm_eq⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Compatible in-transition vectors `\mathcal{I}_O` for a fixed `O ∈ \mathcal{O}_{n, \sigma, m}`
(Definition 6): vectors `I ∈ \mathcal{I}_{m, n}` having a `1`-bit at each column start
`O.colStart j`. -/
@[ext]
structure ValidInVec {n σ m : ℕ} (O : OutMatrix n σ m) where
  /-- The underlying bit-vector in `\mathcal{I}_{m, n}`. -/
  inVec : InVec m n
  /-- Every column start position carries a `1`-bit. -/
  bit_colStart : ∀ j : Fin σ, inVec.val (O.colStart j) = true

instance instDecidableEqValidInVec {n σ m : ℕ} {O : OutMatrix n σ m} :
    DecidableEq (ValidInVec O) :=
  Function.Injective.decidableEq fun _ _ h ↦ ValidInVec.ext h

instance instFintypeValidInVec {n σ m : ℕ} {O : OutMatrix n σ m} :
    Fintype (ValidInVec O) :=
  Fintype.ofEquiv
    { I : InVec m n // ∀ j : Fin σ, I.val (O.colStart j) = true }
    { toFun := fun s ↦ ⟨s.1, s.2⟩
      invFun := fun I ↦ ⟨I.inVec, I.bit_colStart⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The signature set `\mathcal{R}_{n, m, \sigma}` (Definition 7): pairs `(O, I)` with
`O ∈ \mathcal{O}_{n, \sigma, m}` and `I ∈ \mathcal{I}_O`. -/
@[ext]
structure Signature (n m σ : ℕ) where
  /-- Out-transition matrix `O ∈ \mathcal{O}_{n, \sigma, m}`. -/
  outMat : OutMatrix n σ m
  /-- In-transition vector `I ∈ \mathcal{I}_{m, n}`. -/
  inVec : InVec m n
  /-- Compatibility condition `I ∈ \mathcal{I}_O`. -/
  bit_colStart : ∀ j : Fin σ, inVec.val (outMat.colStart j) = true

instance instDecidableEqSignature {n m σ : ℕ} : DecidableEq (Signature n m σ) :=
  Function.Injective.decidableEq (f := fun s : Signature n m σ ↦ (s.outMat, s.inVec))
    fun _ _ h ↦ Signature.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Canonical equivalence `\mathcal{R}_{n, m, \sigma} ≃ Σ O ∈ \mathcal{O}_{n, σ, m}, \mathcal{I}_O`.
-/
@[expose]
def signatureEquivSigma (n m σ : ℕ) :
    Signature n m σ ≃ Σ O : OutMatrix n σ m, ValidInVec O where
  toFun s := ⟨s.outMat, ⟨s.inVec, s.bit_colStart⟩⟩
  invFun p := ⟨p.1, p.2.inVec, p.2.bit_colStart⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeSignature {n m σ : ℕ} : Fintype (Signature n m σ) :=
  Fintype.ofEquiv (Σ O : OutMatrix n σ m, ValidInVec O) (signatureEquivSigma n m σ).symm

/-- Non-emptiness of `OutMatrix n σ m` under the standing bounds `σ ≤ m ≤ n * σ`. -/
theorem nonempty_outMatrix {n σ m : ℕ} (hσm : σ ≤ m) (hm : m ≤ n * σ) :
    Nonempty (OutMatrix n σ m) := by
  classical
  cases σ with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    exact ⟨⟨fun _ j ↦ Fin.elim0 j, by simp [matNorm], fun j ↦ Fin.elim0 j⟩⟩
  | succ σ' =>
    have hn : 1 ≤ n := by
      by_contra h
      have hn0 : n = 0 := by omega
      subst hn0
      omega
    -- Put `1` in row `0` of every column (`σ` entries), plus `m - σ` additional entries.
    set row0 : Finset (Fin n × Fin (σ' + 1)) :=
      Finset.univ.filter fun p ↦ p.1.val = 0
    have hrow0_card : row0.card = σ' + 1 := by
      have heq : row0 = Finset.univ.image fun j : Fin (σ' + 1) ↦ ((⟨0, hn⟩ : Fin n), j) := by
        ext ⟨u, j⟩
        simp only [row0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · intro hu
          exact ⟨j, Fin.ext hu.symm, rfl⟩
        · rintro ⟨_, hu, _⟩
          simpa using congrArg Fin.val hu.symm
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_fin]
    have hrest_card : (m - (σ' + 1)) ≤ row0ᶜ.card := by
      rw [Finset.card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hrow0_card]
      omega
    rcases Finset.exists_subset_card_eq hrest_card with ⟨S, hSsub, hScard⟩
    have hdisj : Disjoint row0 S :=
      Disjoint.mono_right hSsub disjoint_compl_right
    set O : Matrix (Fin n) (Fin (σ' + 1)) Bool :=
      fun u j ↦ decide ((u, j) ∈ row0 ∪ S)
    refine ⟨⟨O, ?_, ?_⟩⟩
    · unfold matNorm
      have hfilt : (Finset.univ.filter fun p : Fin n × Fin (σ' + 1) ↦ O p.1 p.2 = true) =
          row0 ∪ S := by
        ext p
        simp [O]
      rw [hfilt, Finset.card_union_of_disjoint hdisj, hrow0_card, hScard]
      omega
    · intro j
      unfold colNorm bitNorm
      refine Finset.card_pos.mpr ⟨⟨0, hn⟩, ?_⟩
      simp [O, row0]

/-- Non-emptiness of `ValidInVec O` under the standing bounds `σ ≤ n - 1 ≤ m`. -/
theorem nonempty_validInVec {n σ m : ℕ} (O : OutMatrix n σ m)
    (hσ : σ ≤ n - 1) (hm : n - 1 ≤ m) :
    Nonempty (ValidInVec O) := by
  classical
  set forced : Finset (Fin m) := Finset.univ.image O.colStart
  have hforced_card : forced.card = σ := by
    rw [Finset.card_image_of_injective _ O.colStart_strictMono.injective, Finset.card_fin]
  have hcompl_card : n - 1 - σ ≤ forcedᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin, hforced_card]
    omega
  rcases Finset.exists_subset_card_eq hcompl_card with ⟨S, hSsub, hScard⟩
  have hdisj : Disjoint forced S := Disjoint.mono_right hSsub disjoint_compl_right
  set I : Fin m → Bool := fun k ↦ decide (k ∈ forced ∪ S)
  refine ⟨⟨⟨I, ?_⟩, ?_⟩⟩
  · unfold bitNorm
    have hfilt : (Finset.univ.filter fun k : Fin m ↦ I k = true) = forced ∪ S := by
      ext k
      simp [I]
    rw [hfilt, Finset.card_union_of_disjoint hdisj, hforced_card, hScard]
    omega
  · intro j
    simp [I, forced]

/-! ## Concrete Non-Degenerate Running Example (Figures 1–2) -/

/-- Transition function of the running example WDFA from Figure 1 (`n = 5`, `m = 6`, `σ = 2`),
translated from 1-indexed `[5], [2]` to 0-indexed `Fin 5, Fin 2`:
`(0, 1) ↦ 2`, `(1, 0) ↦ 1`, `(2, 1) ↦ 3`, `(3, 1) ↦ 3`, `(4, 0) ↦ 1`, `(4, 1) ↦ 4`. -/
@[expose]
def runningExampleDelta : Fin 5 → Fin 2 → Option (Fin 5)
  | ⟨0, _⟩, ⟨1, _⟩ => some ⟨2, by omega⟩
  | ⟨1, _⟩, ⟨0, _⟩ => some ⟨1, by omega⟩
  | ⟨2, _⟩, ⟨1, _⟩ => some ⟨3, by omega⟩
  | ⟨3, _⟩, ⟨1, _⟩ => some ⟨3, by omega⟩
  | ⟨4, _⟩, ⟨0, _⟩ => some ⟨1, by omega⟩
  | ⟨4, _⟩, ⟨1, _⟩ => some ⟨4, by omega⟩
  | _, _ => none

/-- The running example WDFA of Figure 1 (`n = 5`, `m = 6`, `σ = 2`), witnessing that
`WDFA 5 6 2` is inhabited by a concrete non-degenerate automaton with two connected components
and non-trivial multi-edge in-degrees. -/
@[expose]
def runningExampleWDFA : WDFA 5 6 2 where
  δ := runningExampleDelta
  edgeCount_eq := by decide
  inDeg_pos_iff := by decide
  effective := by decide
  wheeler := by decide

end Papers.arxiv_2307_07267
