module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Schlosser, Nicolas Allen Smoot,
   "A Finite-Bound Partition Equinumerosity Result Generalizing a Solution of a Problem Posed by
   Andrews and Deutsch", arXiv:2312.09973 (v1), https://arxiv.org/abs/2312.09973. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09973.Bijection

/-!
# Constructive Bijections for the Smoot–Yang and Andrews–Deutsch Theorems

This module formalizes under standard Lean axioms the direct constructive bijections for the
unbounded Smoot–Yang partition equinumerosity theorem and the Andrews–Deutsch problem from Section 1
of `arXiv:2312.09973v1`, together with large-bound agreement with `schlosserSmootEquiv` when
$n < m$:

1. **Smoot–Yang constructive bijection (`smootYangEquiv`)**:
   Constructs an explicit equivalence between `divisibleCountSet n k d` and
   `largestRepeatedSet n k d` for all `n, k : ℕ` and `1 ≤ d` (via `glaisherEquiv` at `k = 0` and
   conjugation of the $d$-divisible subpartition combined with `glaisherEquiv` on the
   $d$-indivisible subpartition for `1 ≤ k`), and deduces `smoot_yang_equinumerosity`.
2. **Andrews–Deutsch specialization (`andrewsDeutschEquiv`)**:
   Specializes `smootYangEquiv` at $d = 2$ to obtain the constructive bijection between partitions
   of $n$ with $k$ even parts and partitions of $n$ whose largest repeated part is $k$.
3. **Large-bound stabilization of the bijection (`schlosserSmootEquiv_eq_smootYangEquiv_of_lt`)**:
   Proves that whenever $1 \le k$, $1 \le d$, and $n < m$, the finite-bound bijection
   `schlosserSmootEquiv` agrees identically on underlying partitions with `smootYangEquiv`.

## Main declarations

- `Papers.arxiv_2312_09973.smootYangParts`,
  `Papers.arxiv_2312_09973.smootYangInvMuStarParts`,
  `Papers.arxiv_2312_09973.smootYangInvDeltaParts`,
  `Papers.arxiv_2312_09973.smootYangEquiv`,
  `Papers.arxiv_2312_09973.smootYangEquiv_parts`,
  `Papers.arxiv_2312_09973.smoot_yang_equinumerosity`: constructive bijection and equinumerosity
  for the Smoot–Yang theorem (`1 ≤ d`).
- `Papers.arxiv_2312_09973.andrewsDeutschEquiv`,
  `Papers.arxiv_2312_09973.andrews_deutsch_equinumerosity`: specialization at $d = 2$ to the
  Andrews–Deutsch problem.
- `Papers.arxiv_2312_09973.schlosserSmootEquiv_eq_smootYangEquiv_of_lt`: pointwise agreement of
  `schlosserSmootEquiv` with `smootYangEquiv` for $n < m$.

## Source correspondence

Source file: `main.tex` (`arXiv:2312.09973v1`):

- Section 1, Monthly Problem 11908 (`main.tex` lines 77–78):
  `andrewsDeutschEquiv`, `andrews_deutsch_equinumerosity`.
- Section 1, `\label{sythm}` and its constructive proof (`main.tex` lines 95–115):
  `smootYangParts`, `smootYangInvMuStarParts`, `smootYangInvDeltaParts`, `smootYangEquiv`,
  `smootYangEquiv_parts`, `smoot_yang_equinumerosity`.
- Section 2, reduction of `\label{stheorem}` to `\label{sythm}` for $m > n$ (`main.tex` line 134):
  `schlosserSmootEquiv_eq_smootYangEquiv_of_lt`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2312_09973

private theorem multiset_sum_finset_sum {α : Type*} (s : Finset α) (f : α → Multiset ℕ) :
    (∑ x ∈ s, f x).sum = ∑ x ∈ s, (f x).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem multiset_count_finset_sum {α : Type*} (s : Finset α) (f : α → Multiset ℕ)
    (i : ℕ) :
    (∑ x ∈ s, f x).count i = ∑ x ∈ s, (f x).count i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem count_sum_replicate_id (s : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (∑ i ∈ s, Multiset.replicate (f i) i).count x = if x ∈ s then f x else 0 := by
  rw [multiset_count_finset_sum]
  by_cases hx : x ∈ s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    calc
      ∑ i ∈ s, (Multiset.replicate (f i) i).count x
        = ∑ i ∈ s, if i = x then f i else 0 :=
          Finset.sum_congr rfl fun i _ ↦ Multiset.count_replicate _ _ _
      _ = f x := by simp [hx]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Multiset.count_replicate, ite_eq_right_iff]
    rintro rfl
    exact absurd hi hx

private theorem sum_sum_replicate_id (s : Finset ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ s, Multiset.replicate (f i) i).sum = ∑ i ∈ s, f i * i := by
  rw [multiset_sum_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Multiset.sum_replicate, smul_eq_mul]

private theorem mem_restricted_iff {n : ℕ} {P : ℕ → Prop} [DecidablePred P] {p : n.Partition} :
    p ∈ Nat.Partition.restricted n P ↔ ∀ i ∈ p.parts, P i := by
  simp [Nat.Partition.restricted]

private theorem mem_countRestricted_iff {n m : ℕ} {p : n.Partition} :
    p ∈ Nat.Partition.countRestricted n m ↔ ∀ i ∈ p.parts, p.parts.count i < m := by
  simp [Nat.Partition.countRestricted]

private theorem conjugate_parts_eq_of_parts_eq {n₁ n₂ : ℕ} {p₁ : n₁.Partition} {p₂ : n₂.Partition}
    (hparts : p₁.parts = p₂.parts) : p₁.conjugate.parts = p₂.conjugate.parts := by
  have hn : n₁ = n₂ := by rw [← p₁.parts_sum, hparts, p₂.parts_sum]
  subst hn; rw [Nat.Partition.ext hparts]

private theorem glaisherEquiv_parts_eq_of_parts_eq {n₁ n₂ d : ℕ} (hd : 1 ≤ d)
    {o₁ : {p : n₁.Partition // p ∈ Nat.Partition.restricted n₁ (¬ d ∣ ·)}}
    {o₂ : {p : n₂.Partition // p ∈ Nat.Partition.restricted n₂ (¬ d ∣ ·)}}
    (hparts : o₁.1.parts = o₂.1.parts) :
    (glaisherEquiv n₁ hd o₁).1.parts = (glaisherEquiv n₂ hd o₂).1.parts := by
  have hn : n₁ = n₂ := by rw [← o₁.1.parts_sum, hparts, o₂.1.parts_sum]
  subst hn; have ho : o₁ = o₂ := Subtype.ext (Nat.Partition.ext hparts); subst ho; rfl

private theorem glaisherEquiv_symm_parts_eq_of_parts_eq {n₁ n₂ d : ℕ} (hd : 1 ≤ d)
    {q₁ : {p : n₁.Partition // p ∈ Nat.Partition.countRestricted n₁ d}}
    {q₂ : {p : n₂.Partition // p ∈ Nat.Partition.countRestricted n₂ d}}
    (hparts : q₁.1.parts = q₂.1.parts) :
    ((glaisherEquiv n₁ hd).symm q₁).1.parts = ((glaisherEquiv n₂ hd).symm q₂).1.parts := by
  have hn : n₁ = n₂ := by rw [← q₁.1.parts_sum, hparts, q₂.1.parts_sum]
  subst hn; have hq : q₁ = q₂ := Subtype.ext (Nat.Partition.ext hparts); subst hq; rfl

/-! ### Direct Constructive Bijections for Smoot–Yang and Andrews–Deutsch -/

/-- The forward multiset $\kappa = \mu^\ast + \delta$ constructed from `p : n.Partition` in the
Smoot–Yang bijection. -/
def smootYangParts (d : ℕ) {n : ℕ} (p : n.Partition) : Multiset ℕ :=
  (divisibleSubpartition d p).conjugate.parts +
    nyirendaParts d ((p.parts.filter (¬ d ∣ ·)).sum + 1) (indivisibleSubpartition d p)

/-- Definitional unfolding of `smootYangParts`. -/
theorem smootYangParts_def (d : ℕ) {n : ℕ} (p : n.Partition) :
    smootYangParts d p =
      (divisibleSubpartition d p).conjugate.parts +
        nyirendaParts d ((p.parts.filter (¬ d ∣ ·)).sum + 1) (indivisibleSubpartition d p) :=
  rfl

/-- Inverse-reconstructed conjugate multiset $\mu^\ast$ from `κ : n.Partition` in the Smoot–Yang
bijection. -/
def smootYangInvMuStarParts (k d : ℕ) {n : ℕ} (κ : n.Partition) : Multiset ℕ :=
  ∑ i ∈ Finset.Icc 1 k, Multiset.replicate (d * (κ.parts.count i / d)) i

/-- Definitional unfolding of `smootYangInvMuStarParts`. -/
theorem smootYangInvMuStarParts_def (k d : ℕ) {n : ℕ} (κ : n.Partition) :
    smootYangInvMuStarParts k d κ =
      ∑ i ∈ Finset.Icc 1 k, Multiset.replicate (d * (κ.parts.count i / d)) i :=
  rfl

/-- Inverse-reconstructed bounded-multiplicity multiset $\delta$ from `κ : n.Partition` in the
Smoot–Yang bijection. -/
def smootYangInvDeltaParts (d : ℕ) {n : ℕ} (κ : n.Partition) : Multiset ℕ :=
  ∑ i ∈ κ.parts.toFinset, Multiset.replicate (κ.parts.count i % d) i

/-- Definitional unfolding of `smootYangInvDeltaParts`. -/
theorem smootYangInvDeltaParts_def (d : ℕ) {n : ℕ} (κ : n.Partition) :
    smootYangInvDeltaParts d κ =
      ∑ i ∈ κ.parts.toFinset, Multiset.replicate (κ.parts.count i % d) i :=
  rfl

private theorem pos_of_mem_smootYangInvMuStarParts {k d n : ℕ} {κ : n.Partition} {s : ℕ}
    (hs : s ∈ smootYangInvMuStarParts k d κ) : 0 < s := by
  rw [smootYangInvMuStarParts_def, ← Multiset.count_pos, count_sum_replicate_id] at hs
  split_ifs at hs with hmem
  · exact (Finset.mem_Icc.mp hmem).1
  · omega

private theorem pos_of_mem_smootYangInvDeltaParts {d n : ℕ} {κ : n.Partition} {s : ℕ}
    (hs : s ∈ smootYangInvDeltaParts d κ) : 0 < s := by
  rw [smootYangInvDeltaParts_def, ← Multiset.count_pos, count_sum_replicate_id] at hs
  split_ifs at hs with hmem
  · exact κ.parts_pos (Multiset.mem_toFinset.mp hmem)
  · omega

/-- Partition whose parts are `smootYangInvMuStarParts k d κ`. -/
def smootYangInvMuStarPartition (k d : ℕ) {n : ℕ} (κ : n.Partition) :
    (smootYangInvMuStarParts k d κ).sum.Partition where
  parts := smootYangInvMuStarParts k d κ
  parts_pos := by exact fun hs ↦ pos_of_mem_smootYangInvMuStarParts hs
  parts_sum := rfl

/-- Partition whose parts are `smootYangInvDeltaParts d κ`. -/
def smootYangInvDeltaPartition (d : ℕ) {n : ℕ} (κ : n.Partition) :
    (smootYangInvDeltaParts d κ).sum.Partition where
  parts := smootYangInvDeltaParts d κ
  parts_pos := by exact fun hs ↦ pos_of_mem_smootYangInvDeltaParts hs
  parts_sum := rfl

private theorem smootYangInvMuStarPartition_mem {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {κ : n.Partition} (hκ : κ ∈ largestRepeatedSet n k d) :
    smootYangInvMuStarPartition k d κ ∈
      conjugateMultSet (smootYangInvMuStarParts k d κ).sum k d := by
  rw [mem_largestRepeatedSet, largestRepeatedAtLeast_eq_iff_of_pos hd hk] at hκ
  rw [mem_conjugateMultSet]
  refine ⟨?_, fun s ↦ ?_⟩
  · rw [Nat.Partition.largestPart_eq_iff hk]
    refine ⟨?_, fun s hs ↦ ?_⟩
    · have hcnt : 0 < (smootYangInvMuStarParts k d κ).count k := by
        rw [smootYangInvMuStarParts_def, count_sum_replicate_id,
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) h]
        exact Nat.mul_pos hd (Nat.div_pos hκ.1 hd)
      exact Multiset.count_pos.mp hcnt
    · change s ∈ smootYangInvMuStarParts k d κ at hs
      rw [smootYangInvMuStarParts_def, ← Multiset.count_pos, count_sum_replicate_id] at hs
      split_ifs at hs with hmem
      · exact (Finset.mem_Icc.mp hmem).2
      · omega
  · change d ∣ (smootYangInvMuStarParts k d κ).count s
    rw [smootYangInvMuStarParts_def, count_sum_replicate_id]
    split_ifs
    · exact dvd_mul_right d _
    · exact dvd_zero d

private theorem smootYangInvDeltaPartition_mem {n d : ℕ} (hd : 1 ≤ d) (κ : n.Partition) :
    smootYangInvDeltaPartition d κ ∈
      Nat.Partition.countRestricted (smootYangInvDeltaParts d κ).sum d := by
  rw [mem_countRestricted_iff]
  intro i _
  change (smootYangInvDeltaParts d κ).count i < d
  rw [smootYangInvDeltaParts_def, count_sum_replicate_id]
  split_ifs
  · exact Nat.mod_lt _ hd
  · exact hd

private theorem sum_smootYangInv_eq {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {κ : n.Partition} (hκ : κ ∈ largestRepeatedSet n k d) :
    (smootYangInvMuStarParts k d κ).sum + (smootYangInvDeltaParts d κ).sum = n := by
  rw [mem_largestRepeatedSet, largestRepeatedAtLeast_eq_iff_of_pos hd hk] at hκ
  rw [smootYangInvMuStarParts_def, smootYangInvDeltaParts_def,
    sum_sum_replicate_id, sum_sum_replicate_id]
  have hmu_eq :
      ∑ i ∈ Finset.Icc 1 k, d * (κ.parts.count i / d) * i =
        ∑ i ∈ κ.parts.toFinset, d * (κ.parts.count i / d) * i := by
    calc
      ∑ i ∈ Finset.Icc 1 k, d * (κ.parts.count i / d) * i
        = ∑ i ∈ Finset.Icc 1 k ∩ κ.parts.toFinset, d * (κ.parts.count i / d) * i := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left fun i _ hi ↦ ?_
          have hnot : i ∉ κ.parts := fun hmem ↦
            hi (Finset.mem_inter.mpr ⟨‹_›, Multiset.mem_toFinset.mpr hmem⟩)
          rw [Multiset.count_eq_zero.mpr hnot, Nat.zero_div, mul_zero, zero_mul]
      _ = ∑ i ∈ κ.parts.toFinset, d * (κ.parts.count i / d) * i := by
          refine Finset.sum_subset Finset.inter_subset_right fun i hi1 hi2 ↦ ?_
          have hik : k < i := by
            have hpos := κ.parts_pos (Multiset.mem_toFinset.mp hi1)
            by_contra hle
            exact hi2 (Finset.mem_inter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hpos, Nat.le_of_not_gt hle⟩, hi1⟩)
          rw [Nat.div_eq_zero_iff.mpr (Or.inr (hκ.2 i hik)), mul_zero, zero_mul]
  rw [hmu_eq, ← Finset.sum_add_distrib]
  calc
    ∑ i ∈ κ.parts.toFinset, (d * (κ.parts.count i / d) * i + (κ.parts.count i % d) * i)
      = ∑ i ∈ κ.parts.toFinset, κ.parts.count i * i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc
          d * (κ.parts.count i / d) * i + (κ.parts.count i % d) * i
            = (d * (κ.parts.count i / d) + κ.parts.count i % d) * i := by ring
          _ = κ.parts.count i * i := by rw [Nat.div_add_mod]
    _ = ∑ i ∈ κ.parts.toFinset, κ.parts.count i • i := by simp [smul_eq_mul]
    _ = κ.parts.sum := (Finset.sum_multiset_count κ.parts).symm
    _ = n := κ.parts_sum

private theorem smootYangParts_pos {n d : ℕ} (hd : 1 ≤ d) (p : n.Partition) {s : ℕ}
    (hs : s ∈ smootYangParts d p) : 0 < s := by
  rw [smootYangParts_def, Multiset.mem_add] at hs
  rcases hs with h1 | h2
  · exact (divisibleSubpartition d p).conjugate.parts_pos h1
  · have ho := indivisibleSubpartition_mem_restricted d p
    have hmem : s ∈ (glaisherEquiv _ hd ⟨indivisibleSubpartition d p, ho⟩).1.parts := by
      rwa [glaisherEquiv_parts]
    exact (glaisherEquiv _ hd ⟨indivisibleSubpartition d p, ho⟩).1.parts_pos hmem

private theorem smootYangParts_sum {n d : ℕ} (hd : 1 ≤ d) (p : n.Partition) :
    (smootYangParts d p).sum = n := by
  have ho := indivisibleSubpartition_mem_restricted d p
  have h1 : (divisibleSubpartition d p).conjugate.parts.sum = (p.parts.filter (d ∣ ·)).sum :=
    (divisibleSubpartition d p).conjugate.parts_sum
  have h2 : (nyirendaParts d ((p.parts.filter (¬ d ∣ ·)).sum + 1)
      (indivisibleSubpartition d p)).sum = (p.parts.filter (¬ d ∣ ·)).sum := by
    rw [← glaisherEquiv_parts hd ⟨indivisibleSubpartition d p, ho⟩]
    exact (glaisherEquiv _ hd ⟨indivisibleSubpartition d p, ho⟩).1.parts_sum
  rw [smootYangParts_def, Multiset.sum_add, h1, h2]
  exact divisibleSubpartition_sum_add_indivisibleSubpartition_sum d p

private theorem smootYang_toFun_mem {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) {p : n.Partition}
    (hp : p ∈ divisibleCountSet n k d) :
    ({ parts := smootYangParts d p
       parts_pos := fun hs ↦ smootYangParts_pos hd p hs
       parts_sum := smootYangParts_sum hd p } : n.Partition) ∈ largestRepeatedSet n k d := by
  have hμ := divisibleSubpartition_mem_divisibleExactSet_of_mem_divisibleCountSet hp
  have ho := indivisibleSubpartition_mem_restricted d p
  have hν_mem : (divisibleSubpartition d p).conjugate ∈
      conjugateMultSet (p.parts.filter (d ∣ ·)).sum k d := by
    simpa only [divisibleConjugateEquiv_val] using
      (divisibleConjugateEquiv _ hk hd ⟨divisibleSubpartition d p, hμ⟩).2
  have hν_prop := count_mem_conjugateMultSet_properties hk hd hν_mem
  set δ := (glaisherEquiv _ hd ⟨indivisibleSubpartition d p, ho⟩).1
  have hδ_mem := mem_countRestricted_iff.mp
    (glaisherEquiv _ hd ⟨indivisibleSubpartition d p, ho⟩).2
  rw [mem_largestRepeatedSet, largestRepeatedAtLeast_eq_iff_of_pos hd hk]
  refine ⟨?_, fun i hki ↦ ?_⟩
  · change d ≤ (smootYangParts d p).count k
    rw [smootYangParts_def, Multiset.count_add]
    exact hν_prop.1.trans (Nat.le_add_right _ _)
  · change (smootYangParts d p).count i < d
    rw [smootYangParts_def, Multiset.count_add, hν_prop.2.2 i hki,
      zero_add, ← glaisherEquiv_parts hd ⟨indivisibleSubpartition d p, ho⟩]
    by_cases hi : i ∈ δ.parts
    · exact hδ_mem i hi
    · rw [Multiset.count_eq_zero.mpr hi]; exact hd

private theorem smootYangInv_parts_pos {n k d : ℕ} (hd : 1 ≤ d) (κ : n.Partition) {s : ℕ}
    (hs : s ∈ (smootYangInvMuStarPartition k d κ).conjugate.parts +
      ((glaisherEquiv _ hd).symm ⟨smootYangInvDeltaPartition d κ,
        smootYangInvDeltaPartition_mem hd κ⟩).1.parts) : 0 < s := by
  have hδ := smootYangInvDeltaPartition_mem hd κ
  set o_rec := ((glaisherEquiv _ hd).symm ⟨smootYangInvDeltaPartition d κ, hδ⟩).1
  exact (Multiset.mem_add.mp hs).elim
    (smootYangInvMuStarPartition k d κ).conjugate.parts_pos o_rec.parts_pos

private theorem smootYangInv_parts_sum {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) {κ : n.Partition}
    (hκ : κ ∈ largestRepeatedSet n k d) :
    ((smootYangInvMuStarPartition k d κ).conjugate.parts +
      ((glaisherEquiv _ hd).symm ⟨smootYangInvDeltaPartition d κ,
        smootYangInvDeltaPartition_mem hd κ⟩).1.parts).sum = n := by
  have hδ := smootYangInvDeltaPartition_mem hd κ
  set o_rec := ((glaisherEquiv _ hd).symm ⟨smootYangInvDeltaPartition d κ, hδ⟩).1
  have hμ_sum : (smootYangInvMuStarPartition k d κ).conjugate.parts.sum =
      (smootYangInvMuStarParts k d κ).sum :=
    (smootYangInvMuStarPartition k d κ).conjugate.parts_sum
  rw [Multiset.sum_add, hμ_sum, o_rec.parts_sum]
  exact sum_smootYangInv_eq hk hd hκ

private theorem smootYangInv_mem {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) {κ : n.Partition}
    (hκ : κ ∈ largestRepeatedSet n k d) :
    ({ parts := (smootYangInvMuStarPartition k d κ).conjugate.parts +
         ((glaisherEquiv _ hd).symm ⟨smootYangInvDeltaPartition d κ,
           smootYangInvDeltaPartition_mem hd κ⟩).1.parts
       parts_pos := fun hs ↦ smootYangInv_parts_pos hd κ hs
       parts_sum := smootYangInv_parts_sum hk hd hκ } : n.Partition) ∈ divisibleCountSet n k d := by
  have hμ := smootYangInvMuStarPartition_mem hk hd hκ
  have hδ := smootYangInvDeltaPartition_mem hd κ
  obtain ⟨hμ_card, hμ_dvd⟩ := mem_divisibleExactSet.mp
    ((divisibleConjugateEquiv _ hk hd).symm ⟨smootYangInvMuStarPartition k d κ, hμ⟩).2
  rw [divisibleConjugateEquiv_symm_val] at hμ_card hμ_dvd
  have ho_rest := mem_restricted_iff.mp
    ((glaisherEquiv _ hd).symm ⟨smootYangInvDeltaPartition d κ, hδ⟩).2
  rw [mem_divisibleCountSet, divisiblePartCount_def]
  change (((smootYangInvMuStarPartition k d κ).conjugate.parts +
    ((glaisherEquiv _ hd).symm ⟨smootYangInvDeltaPartition d κ, hδ⟩).1.parts).filter
      (d ∣ ·)).card = k
  rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hμ_dvd,
    Multiset.filter_eq_nil.mpr (fun j hj ↦ ho_rest j hj), add_zero]
  exact hμ_card

private theorem smootYang_left_inv_parts {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {p : n.Partition} (hp : p ∈ divisibleCountSet n k d)
    {κ : n.Partition} (hκ_parts : κ.parts = smootYangParts d p) :
    (smootYangInvMuStarPartition k d κ).conjugate.parts +
      ((glaisherEquiv _ hd).symm ⟨smootYangInvDeltaPartition d κ,
        smootYangInvDeltaPartition_mem hd κ⟩).1.parts = p.parts := by
  set μ := divisibleSubpartition d p
  set o := indivisibleSubpartition d p
  have hμ := divisibleSubpartition_mem_divisibleExactSet_of_mem_divisibleCountSet hp
  have ho := indivisibleSubpartition_mem_restricted d p
  have hν_mem : μ.conjugate ∈ conjugateMultSet (p.parts.filter (d ∣ ·)).sum k d := by
    simpa only [divisibleConjugateEquiv_val] using (divisibleConjugateEquiv _ hk hd ⟨μ, hμ⟩).2
  have hν_prop := count_mem_conjugateMultSet_properties hk hd hν_mem
  have hν_dvd := (mem_conjugateMultSet.mp hν_mem).2
  set δ := (glaisherEquiv _ hd ⟨o, ho⟩).1
  have hδ_mem := (glaisherEquiv _ hd ⟨o, ho⟩).2
  have hδ_lt : ∀ s, δ.parts.count s < d := fun s ↦ by
    by_cases hs : s ∈ δ.parts
    · exact mem_countRestricted_iff.mp hδ_mem s hs
    · rw [Multiset.count_eq_zero.mpr hs]; exact hd
  have hκ_split : κ.parts = μ.conjugate.parts + δ.parts := by
    rw [hκ_parts, smootYangParts_def, glaisherEquiv_parts]
  have hmu_eq : smootYangInvMuStarParts k d κ = μ.conjugate.parts := by
    apply Multiset.ext.mpr; intro s
    rw [smootYangInvMuStarParts_def, count_sum_replicate_id]
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · rw [μ.conjugate.count_parts_zero]; simp
    · by_cases hsk : s ≤ k
      · simp only [Finset.mem_Icc.mpr ⟨hs_pos, hsk⟩, ↓reduceIte, hκ_split, Multiset.count_add]
        obtain ⟨q, hq⟩ := hν_dvd s
        rw [hq, Nat.mul_add_div hd, Nat.div_eq_zero_iff.mpr (Or.inr (hδ_lt s)), add_zero]
      · simp only [show s ∉ Finset.Icc 1 k by rw [Finset.mem_Icc]; omega, ↓reduceIte]
        exact (hν_prop.2.2 s (Nat.lt_of_not_ge hsk)).symm
  have hdelta_eq : smootYangInvDeltaParts d κ = δ.parts := by
    apply Multiset.ext.mpr; intro s
    rw [smootYangInvDeltaParts_def, count_sum_replicate_id]
    by_cases hs : s ∈ κ.parts.toFinset
    · rw [ite_eq_left hs, hκ_split, Multiset.count_add]
      obtain ⟨q, hq⟩ := hν_dvd s
      rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (hδ_lt s)]
    · have hnot_mem : s ∉ δ.parts := fun hmem ↦
        hs (Multiset.mem_toFinset.mpr (hκ_split ▸ Multiset.mem_add.mpr (Or.inr hmem)))
      simp only [hs, ↓reduceIte, (Multiset.count_eq_zero.mpr hnot_mem).symm]
  have hconj : (smootYangInvMuStarPartition k d κ).conjugate.parts = μ.parts := by
    rw [conjugate_parts_eq_of_parts_eq hmu_eq, Nat.Partition.conjugate_conjugate]
  have hgl : ((glaisherEquiv _ hd).symm ⟨smootYangInvDeltaPartition d κ,
      smootYangInvDeltaPartition_mem hd κ⟩).1.parts = o.parts := by
    rw [glaisherEquiv_symm_parts_eq_of_parts_eq hd
      (q₁ := ⟨smootYangInvDeltaPartition d κ, smootYangInvDeltaPartition_mem hd κ⟩)
      (q₂ := ⟨δ, hδ_mem⟩) hdelta_eq]
    rw [Equiv.symm_apply_apply]
  rw [hconj, hgl]
  exact divisibleSubpartition_parts_add_indivisibleSubpartition_parts d p

private theorem smootYang_right_inv_parts {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {κ : n.Partition} (hκ : κ ∈ largestRepeatedSet n k d)
    {p : n.Partition}
    (hp_parts : p.parts = (smootYangInvMuStarPartition k d κ).conjugate.parts +
      ((glaisherEquiv _ hd).symm ⟨smootYangInvDeltaPartition d κ,
        smootYangInvDeltaPartition_mem hd κ⟩).1.parts) :
    smootYangParts d p = κ.parts := by
  have hκ_prop := (largestRepeatedAtLeast_eq_iff_of_pos hd hk κ).mp (mem_largestRepeatedSet.mp hκ)
  have hμ_mem := smootYangInvMuStarPartition_mem hk hd hκ
  have hδ_mem := smootYangInvDeltaPartition_mem hd κ
  set μ_rec := (smootYangInvMuStarPartition k d κ).conjugate
  set o_rec := ((glaisherEquiv _ hd).symm ⟨smootYangInvDeltaPartition d κ, hδ_mem⟩).1
  have hμ_exact : μ_rec ∈ divisibleExactSet (smootYangInvMuStarParts k d κ).sum k d := by
    simpa only [divisibleConjugateEquiv_symm_val] using
      ((divisibleConjugateEquiv _ hk hd).symm ⟨smootYangInvMuStarPartition k d κ, hμ_mem⟩).2
  have hμ_dvd := (mem_divisibleExactSet.mp hμ_exact).2
  have ho_rest := ((glaisherEquiv _ hd).symm ⟨smootYangInvDeltaPartition d κ, hδ_mem⟩).2
  have ho_ndvd := mem_restricted_iff.mp ho_rest
  have hp_split : p.parts = μ_rec.parts + o_rec.parts := hp_parts
  have hdiv_parts : (divisibleSubpartition d p).parts = μ_rec.parts := by
    rw [divisibleSubpartition_parts, hp_split, Multiset.filter_add,
      Multiset.filter_eq_self.mpr hμ_dvd,
      Multiset.filter_eq_nil.mpr (fun j hj ↦ ho_ndvd j hj), add_zero]
  have hindiv_parts : (indivisibleSubpartition d p).parts = o_rec.parts := by
    rw [indivisibleSubpartition_parts, hp_split, Multiset.filter_add,
      Multiset.filter_eq_nil.mpr (fun a ha hnot ↦ hnot (hμ_dvd a ha)),
      Multiset.filter_eq_self.mpr ho_ndvd, zero_add]
  have hconj_eq : (divisibleSubpartition d p).conjugate.parts = smootYangInvMuStarParts k d κ := by
    rw [conjugate_parts_eq_of_parts_eq hdiv_parts, Nat.Partition.conjugate_conjugate]; rfl
  have hgl_eq : nyirendaParts d ((p.parts.filter (¬ d ∣ ·)).sum + 1)
      (indivisibleSubpartition d p) = smootYangInvDeltaParts d κ := by
    have h1 := glaisherEquiv_parts_eq_of_parts_eq hd
      (o₁ := ⟨indivisibleSubpartition d p, indivisibleSubpartition_mem_restricted d p⟩)
      (o₂ := ⟨o_rec, ho_rest⟩) hindiv_parts
    rw [glaisherEquiv_parts, glaisherEquiv_parts] at h1
    rw [h1]
    have hrt : ((glaisherEquiv _ hd)
        ((glaisherEquiv _ hd).symm ⟨smootYangInvDeltaPartition d κ, hδ_mem⟩)).1.parts =
        smootYangInvDeltaParts d κ := by
      rw [Equiv.apply_symm_apply]; rfl
    simpa only [glaisherEquiv_parts] using hrt
  rw [smootYangParts_def, hconj_eq, hgl_eq]
  apply Multiset.ext.mpr; intro s
  rw [Multiset.count_add, smootYangInvMuStarParts_def, smootYangInvDeltaParts_def,
    count_sum_replicate_id, count_sum_replicate_id]
  by_cases hs : s ∈ κ.parts.toFinset
  · have hs_pos : 1 ≤ s := κ.parts_pos (Multiset.mem_toFinset.mp hs)
    simp only [hs, ↓reduceIte]
    by_cases hsk : s ≤ k
    · simp only [Finset.mem_Icc.mpr ⟨hs_pos, hsk⟩, ↓reduceIte, Nat.div_add_mod]
    · simp only [show s ∉ Finset.Icc 1 k by rw [Finset.mem_Icc]; omega, ↓reduceIte, zero_add,
        Nat.mod_eq_of_lt (hκ_prop.2 s (Nat.lt_of_not_ge hsk))]
  · have h0 : κ.parts.count s = 0 :=
      Multiset.count_eq_zero.mpr fun h ↦ hs (Multiset.mem_toFinset.mpr h)
    simp only [hs, ↓reduceIte, add_zero, h0]
    split_ifs <;> simp

/-- Direct constructive bijection for the Smoot–Yang partition equinumerosity theorem, valid for
all `n, k : ℕ` and `1 ≤ d`. -/
def smootYangEquiv (n : ℕ) : ∀ (k : ℕ) {d : ℕ} (_ : 1 ≤ d),
    {p : n.Partition // p ∈ divisibleCountSet n k d} ≃
      {p : n.Partition // p ∈ largestRepeatedSet n k d}
  | 0, _, hd =>
    (Equiv.subtypeEquivRight fun _ ↦ by rw [divisibleCountSet_zero_mid_eq_restricted]).trans
      ((glaisherEquiv n hd).trans
        (Equiv.subtypeEquivRight fun _ ↦ by
          rw [largestRepeatedSet_zero_mid_eq_countRestricted n hd]))
  | k + 1, d, hd =>
    { toFun := fun p ↦
        ⟨{ parts := smootYangParts d p.1
           parts_pos := by exact fun hs ↦ smootYangParts_pos hd p.1 hs
           parts_sum := by exact smootYangParts_sum hd p.1 },
          by exact smootYang_toFun_mem (Nat.succ_pos k) hd p.2⟩
      invFun := fun κ ↦
        ⟨{ parts := (smootYangInvMuStarPartition (k + 1) d κ.1).conjugate.parts +
             ((glaisherEquiv _ hd).symm ⟨smootYangInvDeltaPartition d κ.1,
               by exact smootYangInvDeltaPartition_mem hd κ.1⟩).1.parts
           parts_pos := by exact fun hs ↦ smootYangInv_parts_pos hd κ.1 hs
           parts_sum := by exact smootYangInv_parts_sum (Nat.succ_pos k) hd κ.2 },
          by exact smootYangInv_mem (Nat.succ_pos k) hd κ.2⟩
      left_inv := fun p ↦ by
        apply Subtype.ext; apply Nat.Partition.ext
        exact smootYang_left_inv_parts (Nat.succ_pos k) hd p.2 rfl
      right_inv := fun κ ↦ by
        apply Subtype.ext; apply Nat.Partition.ext
        exact smootYang_right_inv_parts (Nat.succ_pos k) hd κ.2 rfl }

/-- At `k = 0`, `smootYangEquiv n 0 hd` agrees with `glaisherEquiv n hd`. -/
@[simp, grind =]
theorem smootYangEquiv_zero_parts {n d : ℕ} (hd : 1 ≤ d)
    (p : {p : n.Partition // p ∈ divisibleCountSet n 0 d}) :
    (smootYangEquiv n 0 hd p).1.parts =
      (glaisherEquiv n hd ⟨p.1, (divisibleCountSet_zero_mid_eq_restricted n d) ▸ p.2⟩).1.parts :=
  rfl

/-- For every `n, k : ℕ` and `1 ≤ d`, the image of `p` under `smootYangEquiv n k hd` has parts
`(divisibleSubpartition d p.1).conjugate.parts + (glaisherEquiv _ hd ⟨indivisibleSubpartition d p.1,
...⟩).1.parts`, matching $\kappa = \mu^\ast + \delta$. -/
theorem smootYangEquiv_parts {n k d : ℕ} (hd : 1 ≤ d)
    (p : {p : n.Partition // p ∈ divisibleCountSet n k d}) :
    (smootYangEquiv n k hd p).1.parts =
      (divisibleSubpartition d p.1).conjugate.parts +
        (glaisherEquiv _ hd
          ⟨indivisibleSubpartition d p.1,
            indivisibleSubpartition_mem_restricted d p.1⟩).1.parts := by
  rcases k with _ | k
  · have hp0 : p.1 ∈ Nat.Partition.restricted n (¬ d ∣ ·) :=
      divisibleCountSet_zero_mid_eq_restricted n d ▸ p.2
    have hfilter1 : p.1.parts.filter (¬ d ∣ ·) = p.1.parts :=
      Multiset.filter_eq_self.mpr (mem_restricted_iff.mp hp0)
    have hconj0 : (divisibleSubpartition d p.1).conjugate.parts = 0 := by
      have hfilter0 : p.1.parts.filter (d ∣ ·) = 0 :=
        Multiset.filter_eq_nil.mpr fun a ha ↦ mem_restricted_iff.mp hp0 a ha
      have hn0 : (p.1.parts.filter (d ∣ ·)).sum = 0 := by rw [hfilter0, Multiset.sum_zero]
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro a ha
      have hpos := (divisibleSubpartition d p.1).conjugate.parts_pos ha
      have hle := (divisibleSubpartition d p.1).conjugate.le_of_mem_parts ha
      omega
    have hgl := glaisherEquiv_parts_eq_of_parts_eq hd
      (o₁ := ⟨indivisibleSubpartition d p.1, indivisibleSubpartition_mem_restricted d p.1⟩)
      (o₂ := ⟨p.1, hp0⟩) hfilter1
    rw [smootYangEquiv_zero_parts, hconj0, zero_add, hgl]
  · rfl

/-- The **Smoot–Yang partition equinumerosity theorem**: for all `n, k : ℕ` and `1 ≤ d`,
`#(divisibleCountSet n k d) = #(largestRepeatedSet n k d)`. -/
theorem smoot_yang_equinumerosity (n k : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    #(divisibleCountSet n k d) = #(largestRepeatedSet n k d) := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (smootYangEquiv n k hd)

/-- Direct constructive bijection for the Andrews–Deutsch partition equinumerosity problem
(specializing `smootYangEquiv` at `d = 2`). -/
def andrewsDeutschEquiv (n k : ℕ) :
    {p : n.Partition // p ∈ divisibleCountSet n k 2} ≃
      {p : n.Partition // p ∈ largestRepeatedSet n k 2} :=
  smootYangEquiv n k (by decide : 1 ≤ 2)

/-- The **Andrews–Deutsch partition equinumerosity theorem**: for all `n, k : ℕ`,
`#(divisibleCountSet n k 2) = #(largestRepeatedSet n k 2)`. -/
theorem andrews_deutsch_equinumerosity (n k : ℕ) :
    #(divisibleCountSet n k 2) = #(largestRepeatedSet n k 2) :=
  smoot_yang_equinumerosity n k (by decide : 1 ≤ 2)

/-- Large-bound agreement: whenever `1 ≤ k`, `1 ≤ d`, and `n < m`, `schlosserSmootEquiv n hk hd m`
agrees identically on underlying partitions with `smootYangEquiv n k hd`. -/
theorem schlosserSmootEquiv_eq_smootYangEquiv_of_lt {n k d m : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hnm : n < m) (p : {p : n.Partition // p ∈ divisibleCountSet n k d}) :
    (schlosserSmootEquiv n hk hd m
      ⟨p.1, (partSetA_eq_divisibleCountSet_of_lt hd hnm).symm ▸ p.2⟩).1 =
      (smootYangEquiv n k hd p).1 := by
  apply Nat.Partition.ext
  rw [schlosserSmootEquiv_parts, schlosserSmootParts_def, smootYangEquiv_parts hd p,
    glaisherEquiv_parts]
  dsimp only
  set μ := divisibleSubpartition d p.1
  set o := indivisibleSubpartition d p.1
  let n_o := (p.1.parts.filter (¬ d ∣ ·)).sum
  have hμ := divisibleSubpartition_mem_divisibleExactSet_of_mem_divisibleCountSet p.2
  have hpA : p.1 ∈ partSetA n k d m := (partSetA_eq_divisibleCountSet_of_lt hd hnm).symm ▸ p.2
  have ho_m : o ∈ indivisibleBoundedSet n_o d m :=
    indivisibleSubpartition_mem_indivisibleBoundedSet hpA
  have ho_no : o ∈ indivisibleBoundedSet n_o d (n_o + 1) := by
    rw [indivisibleBoundedSet_eq_restricted_of_lt hd (Nat.lt_succ_self n_o)]
    exact indivisibleSubpartition_mem_restricted d p.1
  have hν : μ.conjugate ∈ conjugateMultSet (p.1.parts.filter (d ∣ ·)).sum k d := by
    simpa only [divisibleConjugateEquiv_val] using (divisibleConjugateEquiv _ hk hd ⟨μ, hμ⟩).2
  have hk_le_n : k ≤ n := by
    have hp_cnt := mem_divisibleCountSet.mp p.2
    rw [divisiblePartCount_def] at hp_cnt
    have hcard : k ≤ p.1.parts.card :=
      calc k = (p.1.parts.filter (d ∣ ·)).card := hp_cnt.symm
        _ ≤ p.1.parts.card := Multiset.card_le_card (Multiset.filter_le _ _)
    have hcard_sum : p.1.parts.card ≤ n := by
      have hs : p.1.parts.card ≤ p.1.parts.sum := by
        simpa using
          Multiset.card_nsmul_le_sum (s := p.1.parts) (a := 1) fun _ ha ↦ p.1.parts_pos ha
      rwa [p.1.parts_sum] at hs
    exact hcard.trans hcard_sum
  have hkm : k ≤ m := hk_le_n.trans hnm.le
  have hno_lt_m : n_o < m := by
    have h := divisibleSubpartition_sum_add_indivisibleSubpartition_sum d p.1; omega
  have heps0 : epsilonParts d m k μ.conjugate = 0 := epsilonParts_of_le d hkm μ.conjugate
  have hmu0 : muStarZeroParts m μ.conjugate = μ.conjugate.parts := by
    rw [muStarZeroParts_def, Multiset.filter_eq_self]
    intro i hi
    exact ((mem_conjugateMultSet.mp hν).1 ▸ μ.conjugate.le_largestPart_of_mem hi).trans hkm
  have hny_eq : nyirendaParts d m o = nyirendaParts d (n_o + 1) o := by
    set δ₁ := (nyirendaEquiv n_o hd m ⟨o, ho_m⟩).1
    set δ₂ := (nyirendaEquiv n_o hd (n_o + 1) ⟨o, ho_no⟩).1
    rw [← nyirendaEquiv_parts hd m ⟨o, ho_m⟩, ← nyirendaEquiv_parts hd (n_o + 1) ⟨o, ho_no⟩]
    by_cases hd1 : d = 1
    · subst hd1
      have h1 := mem_nyirendaTargetSet.mp (nyirendaEquiv n_o hd m ⟨o, ho_m⟩).2
      have h2 := mem_nyirendaTargetSet.mp (nyirendaEquiv n_o hd (n_o + 1) ⟨o, ho_no⟩).2
      have hδ1 : δ₁.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun i hi ↦ by
        have hlt1 : δ₁.parts.count i < 1 := h1.2 i (δ₁.parts_pos hi) (by simpa using h1.1 i hi)
        have hpos1 := Multiset.count_pos.mpr hi; omega
      have hδ2 : δ₂.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun i hi ↦ by
        have hlt2 : δ₂.parts.count i < 1 := h2.2 i (δ₂.parts_pos hi) (by simpa using h2.1 i hi)
        have hpos2 := Multiset.count_pos.mpr hi; omega
      rw [hδ1, hδ2]
    · have hd2 : 2 ≤ d := by omega
      apply Multiset.ext.mpr; intro i
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · rw [δ₁.count_parts_zero, δ₂.count_parts_zero]
      · by_cases hi_le : i ≤ n_o
        · rw [count_nyirendaEquiv_of_le hd hd2 ⟨o, ho_m⟩ hi_pos (hi_le.trans hno_lt_m.le),
            count_nyirendaEquiv_of_le hd hd2 ⟨o, ho_no⟩ hi_pos (hi_le.trans (Nat.le_succ n_o))]
        · have hi_gt : n_o < i := Nat.lt_of_not_ge hi_le
          rw [Multiset.count_eq_zero.mpr (fun h ↦ (not_le_of_gt hi_gt) (δ₁.le_of_mem_parts h)),
            Multiset.count_eq_zero.mpr (fun h ↦ (not_le_of_gt hi_gt) (δ₂.le_of_mem_parts h))]
  rw [hmu0, heps0, add_zero, hny_eq]

end Papers.arxiv_2312_09973
