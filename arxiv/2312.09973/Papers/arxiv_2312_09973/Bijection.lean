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

public import Papers.arxiv_2312_09973.FiniteGlaisher

/-!
# Constructive Bijection for Finite-Bound Partition Equinumerosity

This module formalizes under standard Lean axioms the subpartition decomposition $\lambda = \mu + o$
and the direct constructive bijection between the finite-bound partition sets $A(n, k, d, m)$ and
$B(n, k, d, m)$ presented by Michael J. Schlosser and Nicolas Allen Smoot in `arXiv:2312.09973v1`:

1. **Subpartition extraction ($\lambda = \mu + o$) and conjugate multiplicities**:
   Extracts the $d$-divisible subpartition `divisibleSubpartition` and $d$-indivisible subpartition
   `indivisibleSubpartition` of any integer partition `p : n.Partition`, together with sum and
   multiset-splitting identities, membership criteria for `divisibleExactSet`,
   `indivisibleBoundedSet`, and `Nat.Partition.restricted`, and the row-difference formula
   `count_conjugate_parts` for part multiplicities in `p.conjugate`.
2. **Direct constructive bijection for the finite-bound theorem**:
   Combines `divisibleConjugateEquiv`, `muStarZeroParts`, `epsilonParts`, and `nyirendaEquiv` to
   define the explicit forward multiset `schlosserSmootParts`, the unified inverse subpartition
   multisets `invMuStarParts` and `invDeltaParts`, the explicit equivalence `schlosserSmootEquiv`
   between `partSetA n k d m` and `partSetB n k d m` for all `1 ≤ k`, `1 ≤ d`, and `m : ℕ`, and
   deduces `card_partSetA_eq_card_partSetB`.

## Main declarations

- `Papers.arxiv_2312_09973.divisibleSubpartition`,
  `Papers.arxiv_2312_09973.indivisibleSubpartition`,
  `Papers.arxiv_2312_09973.divisibleSubpartition_sum_add_indivisibleSubpartition_sum`,
  `Papers.arxiv_2312_09973.count_conjugate_parts`: canonical $\lambda = \mu + o$ subpartition
  extraction and conjugate part-multiplicity formula.
- `Papers.arxiv_2312_09973.schlosserSmootParts`,
  `Papers.arxiv_2312_09973.invMuStarParts`, `Papers.arxiv_2312_09973.invDeltaParts`,
  `Papers.arxiv_2312_09973.invMuStarPartition`, `Papers.arxiv_2312_09973.invDeltaPartition`,
  `Papers.arxiv_2312_09973.schlosserSmootInvParts`,
  `Papers.arxiv_2312_09973.schlosserSmootEquiv`,
  `Papers.arxiv_2312_09973.card_partSetA_eq_card_partSetB`: direct constructive bijection and
  equinumerosity for $A(n, k, d, m)$ and $B(n, k, d, m)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2312.09973v1`):

- Section 1, constructive proof of `\label{sythm}` (`main.tex` lines 99–115):
  `divisibleSubpartition`, `indivisibleSubpartition`,
  `divisibleSubpartition_mem_divisibleExactSet_of_mem_divisibleCountSet`,
  `indivisibleSubpartition_mem_restricted`.
- Section 2, Proof 2 of `\label{stheorem}` (`main.tex` lines 131–133, 188–250):
  `schlosserSmootParts`, `invMuStarParts`, `invDeltaParts`, `invMuStarPartition`,
  `invDeltaPartition`, `schlosserSmootInvParts`, `schlosserSmootEquiv`,
  `card_partSetA_eq_card_partSetB`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2312_09973

/-! ### Section 1: Subpartition Extraction ($\lambda = \mu + o$) -/

/-- The subpartition $\mu$ of `p : n.Partition` retaining all parts divisible by `d`. -/
def divisibleSubpartition (d : ℕ) {n : ℕ} (p : n.Partition) :
    (p.parts.filter (d ∣ ·)).sum.Partition where
  parts := p.parts.filter (d ∣ ·)
  parts_pos hi := p.parts_pos (Multiset.mem_of_mem_filter hi)
  parts_sum := rfl

/-- Definitional unfolding of `divisibleSubpartition`. -/
theorem divisibleSubpartition_def (d : ℕ) {n : ℕ} (p : n.Partition) :
    divisibleSubpartition d p = Nat.Partition.ofMultiset (p.parts.filter (d ∣ ·)) := by
  apply Nat.Partition.ext
  rw [show (divisibleSubpartition d p).parts = p.parts.filter (d ∣ ·) from rfl,
    Nat.Partition.ofMultiset_parts]
  exact (Multiset.filter_eq_self.mpr fun i hi ↦
    (p.parts_pos (Multiset.mem_of_mem_filter hi)).ne').symm

/-- The multiset of parts of `divisibleSubpartition d p` is `p.parts.filter (d ∣ ·)`. -/
@[simp, grind =]
theorem divisibleSubpartition_parts (d : ℕ) {n : ℕ} (p : n.Partition) :
    (divisibleSubpartition d p).parts = p.parts.filter (d ∣ ·) :=
  rfl

/-- The subpartition $o$ of `p : n.Partition` retaining all parts not divisible by `d`. -/
def indivisibleSubpartition (d : ℕ) {n : ℕ} (p : n.Partition) :
    (p.parts.filter (¬ d ∣ ·)).sum.Partition where
  parts := p.parts.filter (¬ d ∣ ·)
  parts_pos hi := p.parts_pos (Multiset.mem_of_mem_filter hi)
  parts_sum := rfl

/-- Definitional unfolding of `indivisibleSubpartition`. -/
theorem indivisibleSubpartition_def (d : ℕ) {n : ℕ} (p : n.Partition) :
    indivisibleSubpartition d p = Nat.Partition.ofMultiset (p.parts.filter (¬ d ∣ ·)) := by
  apply Nat.Partition.ext
  rw [show (indivisibleSubpartition d p).parts = p.parts.filter (¬ d ∣ ·) from rfl,
    Nat.Partition.ofMultiset_parts]
  exact (Multiset.filter_eq_self.mpr fun i hi ↦
    (p.parts_pos (Multiset.mem_of_mem_filter hi)).ne').symm

/-- The multiset of parts of `indivisibleSubpartition d p` is `p.parts.filter (¬ d ∣ ·)`. -/
@[simp, grind =]
theorem indivisibleSubpartition_parts (d : ℕ) {n : ℕ} (p : n.Partition) :
    (indivisibleSubpartition d p).parts = p.parts.filter (¬ d ∣ ·) :=
  rfl

/-- Splitting `p.parts` into `d`-divisible and `d`-indivisible parts recovers `p.parts`. -/
theorem divisibleSubpartition_parts_add_indivisibleSubpartition_parts (d : ℕ) {n : ℕ}
    (p : n.Partition) :
    (divisibleSubpartition d p).parts + (indivisibleSubpartition d p).parts = p.parts := by
  simp only [divisibleSubpartition_parts, indivisibleSubpartition_parts]
  exact Multiset.filter_add_not (d ∣ ·) p.parts

/-- The sizes of the `d`-divisible and `d`-indivisible subpartitions of `p : n.Partition` sum to
`n`. -/
theorem divisibleSubpartition_sum_add_indivisibleSubpartition_sum (d : ℕ) {n : ℕ}
    (p : n.Partition) :
    (p.parts.filter (d ∣ ·)).sum + (p.parts.filter (¬ d ∣ ·)).sum = n := by
  have h := congrArg Multiset.sum
    (divisibleSubpartition_parts_add_indivisibleSubpartition_parts d p)
  simpa [p.parts_sum] using h

/-- For `p ∈ divisibleCountSet n k d`, `divisibleSubpartition d p` lies in
`divisibleExactSet _ k d`. -/
theorem divisibleSubpartition_mem_divisibleExactSet_of_mem_divisibleCountSet {n k d : ℕ}
    {p : n.Partition} (hp : p ∈ divisibleCountSet n k d) :
    divisibleSubpartition d p ∈ divisibleExactSet (p.parts.filter (d ∣ ·)).sum k d := by
  rw [mem_divisibleCountSet, divisiblePartCount_def] at hp
  rw [mem_divisibleExactSet, divisibleSubpartition_parts]
  exact ⟨hp, fun _ ha ↦ (Multiset.mem_filter.mp ha).2⟩

/-- For `p ∈ partSetA n k d m`, `divisibleSubpartition d p` lies in `divisibleExactSet _ k d`. -/
theorem divisibleSubpartition_mem_divisibleExactSet {n k d m : ℕ} {p : n.Partition}
    (hp : p ∈ partSetA n k d m) :
    divisibleSubpartition d p ∈ divisibleExactSet (p.parts.filter (d ∣ ·)).sum k d := by
  rw [mem_partSetA, divisiblePartCount_def] at hp
  rw [mem_divisibleExactSet, divisibleSubpartition_parts]
  exact ⟨hp.1, fun _ ha ↦ (Multiset.mem_filter.mp ha).2⟩

/-- For `p ∈ partSetA n k d m`, `indivisibleSubpartition d p` lies in
`indivisibleBoundedSet _ d m`. -/
theorem indivisibleSubpartition_mem_indivisibleBoundedSet {n k d m : ℕ} {p : n.Partition}
    (hp : p ∈ partSetA n k d m) :
    indivisibleSubpartition d p ∈ indivisibleBoundedSet (p.parts.filter (¬ d ∣ ·)).sum d m := by
  rw [mem_partSetA] at hp
  rw [mem_indivisibleBoundedSet, indivisibleSubpartition_parts]
  intro j hj
  obtain ⟨hj_mem, hndvd⟩ := Multiset.mem_filter.mp hj
  exact ⟨hndvd, hp.2 j hj_mem hndvd⟩

/-- For any `p : n.Partition`, `indivisibleSubpartition d p` belongs to
`Nat.Partition.restricted _ (¬ d ∣ ·)`. -/
theorem indivisibleSubpartition_mem_restricted (d : ℕ) {n : ℕ} (p : n.Partition) :
    indivisibleSubpartition d p ∈
      Nat.Partition.restricted (p.parts.filter (¬ d ∣ ·)).sum (¬ d ∣ ·) := by
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
    indivisibleSubpartition_parts]
  exact fun _ hj ↦ (Multiset.mem_filter.mp hj).2

/-! ### Section 2: Multiset, Finset Sum, Transport, and Conjugate Helpers -/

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

private theorem sum_Icc_add_Ioc {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.Icc 1 a, f i) + ∑ i ∈ Finset.Ioc a b, f i = ∑ i ∈ Finset.Icc 1 b, f i := by
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [Finset.mem_Icc] at hx1; rw [Finset.mem_Ioc] at hx2; omega
  have hunion : Finset.Icc 1 a ∪ Finset.Ioc a b = Finset.Icc 1 b := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [← Finset.sum_union hdisj, hunion]

private theorem sum_mul_eq_sum_Icc {n B : ℕ} (p : n.Partition) (hle : ∀ i ∈ p.parts, i ≤ B) :
    ∑ i ∈ Finset.Icc 1 B, p.parts.count i * i = n := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 B := fun i hi ↦ by
    have hm := Multiset.mem_toFinset.mp hi
    exact Finset.mem_Icc.mpr ⟨p.parts_pos hm, hle i hm⟩
  rw [← Finset.sum_subset hsub (fun i _ hi ↦ by
    rw [Multiset.mem_toFinset] at hi; rw [Multiset.count_eq_zero.mpr hi, zero_mul])]
  calc
    ∑ i ∈ p.parts.toFinset, p.parts.count i * i
      = ∑ i ∈ p.parts.toFinset, p.parts.count i • i := by simp [smul_eq_mul]
    _ = p.parts.sum := (Finset.sum_multiset_count p.parts).symm
    _ = n := p.parts_sum

private theorem conjugate_parts_eq_of_parts_eq {n₁ n₂ : ℕ} {p₁ : n₁.Partition} {p₂ : n₂.Partition}
    (hparts : p₁.parts = p₂.parts) : p₁.conjugate.parts = p₂.conjugate.parts := by
  have hn : n₁ = n₂ := by rw [← p₁.parts_sum, hparts, p₂.parts_sum]
  subst hn; rw [Nat.Partition.ext hparts]

private theorem muStarZeroParts_eq_of_parts_eq {n₁ n₂ : ℕ} (m : ℕ)
    {ν₁ : n₁.Partition} {ν₂ : n₂.Partition} (hparts : ν₁.parts = ν₂.parts) :
    muStarZeroParts m ν₁ = muStarZeroParts m ν₂ := by
  have hn : n₁ = n₂ := by rw [← ν₁.parts_sum, hparts, ν₂.parts_sum]
  subst hn; rw [Nat.Partition.ext hparts]

private theorem epsilonParts_eq_of_parts_eq {n₁ n₂ : ℕ} (d m k : ℕ)
    {ν₁ : n₁.Partition} {ν₂ : n₂.Partition} (hparts : ν₁.parts = ν₂.parts) :
    epsilonParts d m k ν₁ = epsilonParts d m k ν₂ := by
  have hn : n₁ = n₂ := by rw [← ν₁.parts_sum, hparts, ν₂.parts_sum]
  subst hn; rw [Nat.Partition.ext hparts]

private theorem nyirendaEquiv_parts_eq_of_parts_eq {n₁ n₂ d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    {o₁ : {p : n₁.Partition // p ∈ indivisibleBoundedSet n₁ d m}}
    {o₂ : {p : n₂.Partition // p ∈ indivisibleBoundedSet n₂ d m}}
    (hparts : o₁.1.parts = o₂.1.parts) :
    (nyirendaEquiv n₁ hd m o₁).1.parts = (nyirendaEquiv n₂ hd m o₂).1.parts := by
  have hn : n₁ = n₂ := by rw [← o₁.1.parts_sum, hparts, o₂.1.parts_sum]
  subst hn; have ho : o₁ = o₂ := Subtype.ext (Nat.Partition.ext hparts); subst ho; rfl

private theorem nyirendaEquiv_symm_parts_eq_of_parts_eq {n₁ n₂ d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    {q₁ : {p : n₁.Partition // p ∈ nyirendaTargetSet n₁ d m}}
    {q₂ : {p : n₂.Partition // p ∈ nyirendaTargetSet n₂ d m}}
    (hparts : q₁.1.parts = q₂.1.parts) :
    ((nyirendaEquiv n₁ hd m).symm q₁).1.parts = ((nyirendaEquiv n₂ hd m).symm q₂).1.parts := by
  have hn : n₁ = n₂ := by rw [← q₁.1.parts_sum, hparts, q₂.1.parts_sum]
  subst hn; have hq : q₁ = q₂ := Subtype.ext (Nat.Partition.ext hparts); subst hq; rfl

/-- Multiplicity of `i` in the conjugate partition `p.conjugate` expressed via differences of
decreasingly sorted row lengths of `p`. -/
theorem count_conjugate_parts {n : ℕ} (p : n.Partition) (i : ℕ) :
    p.conjugate.parts.count i =
      if i = 0 then 0 else
        (p.parts.sort (· ≥ ·)).getD (i - 1) 0 - (p.parts.sort (· ≥ ·)).getD i 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [↓reduceIte]
    exact p.conjugate.count_parts_zero
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi.ne']
    set D := YoungDiagram.ofPartition p
    rw [← YoungDiagram.rowLen_ofPartition p (i - 1), ← YoungDiagram.rowLen_ofPartition p i,
      Nat.Partition.conjugate_parts, YoungDiagram.coe_rowLens, Multiset.count_eq_card_filter_eq,
      Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val,
      YoungDiagram.colLen_transpose]
    have heq :
        Finset.filter ((fun x ↦ i = x) ∘ D.transpose.rowLen) (Finset.range (D.rowLen 0)) =
          Finset.Ico (D.rowLen i) (D.rowLen (i - 1)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Function.comp_apply,
        YoungDiagram.rowLen_transpose]
      constructor
      · rintro ⟨_, hcol⟩
        have hmem : (i - 1, r) ∈ D := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
        have hnot : (i, r) ∉ D := by
          rw [YoungDiagram.mem_iff_lt_colLen, ← hcol]; exact lt_irrefl i
        exact ⟨Nat.le_of_not_lt (mt YoungDiagram.mem_iff_lt_rowLen.mpr hnot),
          YoungDiagram.mem_iff_lt_rowLen.mp hmem⟩
      · rintro ⟨hge, hlt⟩
        refine ⟨hlt.trans_le (D.rowLen_anti 0 (i - 1) (Nat.zero_le _)), ?_⟩
        have h1 : i - 1 < D.colLen r :=
          YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
        have h2 : D.colLen r ≤ i :=
          Nat.le_of_not_lt (mt YoungDiagram.mem_iff_lt_colLen.mpr
            (mt YoungDiagram.mem_iff_lt_rowLen.mp (not_lt_of_ge hge)))
        omega
    rw [heq, Nat.card_Ico]

/-! ### Section 3: Direct Constructive Bijection for Finite-Bound Equinumerosity -/

/-- The forward multiset $\kappa = \mu^\ast_0 + \epsilon + \delta$ of parts constructed from a
partition `p : n.Partition` in the finite-bound bijection. -/
def schlosserSmootParts (k d m : ℕ) {n : ℕ} (p : n.Partition) : Multiset ℕ :=
  muStarZeroParts m (divisibleSubpartition d p).conjugate +
    epsilonParts d m k (divisibleSubpartition d p).conjugate +
    nyirendaParts d m (indivisibleSubpartition d p)

/-- Definitional unfolding of `schlosserSmootParts`. -/
theorem schlosserSmootParts_def (k d m : ℕ) {n : ℕ} (p : n.Partition) :
    schlosserSmootParts k d m p =
      muStarZeroParts m (divisibleSubpartition d p).conjugate +
        epsilonParts d m k (divisibleSubpartition d p).conjugate +
        nyirendaParts d m (indivisibleSubpartition d p) :=
  rfl

/-- Inverse-reconstructed conjugate multiset $\mu^\ast$ from `κ : n.Partition`, unified across both
regimes `m < k` and `k ≤ m`. -/
def invMuStarParts (k d m : ℕ) {n : ℕ} (κ : n.Partition) : Multiset ℕ :=
  (∑ i ∈ Finset.Icc 1 (min m k), Multiset.replicate (d * (κ.parts.count i / d)) i) +
    ∑ i ∈ Finset.Ioc m k, Multiset.replicate (d * κ.parts.count (d * i)) i

/-- Definitional unfolding of `invMuStarParts`. -/
theorem invMuStarParts_def (k d m : ℕ) {n : ℕ} (κ : n.Partition) :
    invMuStarParts k d m κ =
      (∑ i ∈ Finset.Icc 1 (min m k), Multiset.replicate (d * (κ.parts.count i / d)) i) +
        ∑ i ∈ Finset.Ioc m k, Multiset.replicate (d * κ.parts.count (d * i)) i :=
  rfl

/-- Inverse-reconstructed bounded-multiplicity multiset $\delta$ from `κ : n.Partition`, unified
across both regimes `m < k` and `k ≤ m`. -/
def invDeltaParts (d m : ℕ) {n : ℕ} (κ : n.Partition) : Multiset ℕ :=
  (∑ i ∈ Finset.Icc 1 m, Multiset.replicate (κ.parts.count i % d) i) +
    ∑ i ∈ Finset.Ioc m (m * d), Multiset.replicate (κ.parts.count i) i

/-- Definitional unfolding of `invDeltaParts`. -/
theorem invDeltaParts_def (d m : ℕ) {n : ℕ} (κ : n.Partition) :
    invDeltaParts d m κ =
      (∑ i ∈ Finset.Icc 1 m, Multiset.replicate (κ.parts.count i % d) i) +
        ∑ i ∈ Finset.Ioc m (m * d), Multiset.replicate (κ.parts.count i) i :=
  rfl

private theorem count_invMuStarParts (k d m : ℕ) {n : ℕ} (κ : n.Partition) (s : ℕ) :
    (invMuStarParts k d m κ).count s =
      (if s ∈ Finset.Icc 1 (min m k) then d * (κ.parts.count s / d) else 0) +
        (if s ∈ Finset.Ioc m k then d * κ.parts.count (d * s) else 0) := by
  rw [invMuStarParts_def, Multiset.count_add, count_sum_replicate_id, count_sum_replicate_id]

private theorem count_invDeltaParts (d m : ℕ) {n : ℕ} (κ : n.Partition) (s : ℕ) :
    (invDeltaParts d m κ).count s =
      (if s ∈ Finset.Icc 1 m then κ.parts.count s % d else 0) +
        (if s ∈ Finset.Ioc m (m * d) then κ.parts.count s else 0) := by
  rw [invDeltaParts_def, Multiset.count_add, count_sum_replicate_id, count_sum_replicate_id]

private theorem pos_of_mem_invMuStarParts {k d m n : ℕ} {κ : n.Partition} {s : ℕ}
    (hs : s ∈ invMuStarParts k d m κ) : 0 < s := by
  rw [← Multiset.count_pos, count_invMuStarParts] at hs
  by_cases h1 : s ∈ Finset.Icc 1 (min m k)
  · exact (Finset.mem_Icc.mp h1).1
  · by_cases h2 : s ∈ Finset.Ioc m k
    · exact lt_of_le_of_lt (Nat.zero_le m) (Finset.mem_Ioc.mp h2).1
    · simp [h1, h2] at hs

private theorem pos_of_mem_invDeltaParts {d m n : ℕ} {κ : n.Partition} {s : ℕ}
    (hs : s ∈ invDeltaParts d m κ) : 0 < s := by
  rw [← Multiset.count_pos, count_invDeltaParts] at hs
  by_cases h1 : s ∈ Finset.Icc 1 m
  · exact (Finset.mem_Icc.mp h1).1
  · by_cases h2 : s ∈ Finset.Ioc m (m * d)
    · exact lt_of_le_of_lt (Nat.zero_le m) (Finset.mem_Ioc.mp h2).1
    · simp [h1, h2] at hs

/-- Partition whose parts are `invMuStarParts k d m κ`. -/
def invMuStarPartition (k d m : ℕ) {n : ℕ} (κ : n.Partition) :
    (invMuStarParts k d m κ).sum.Partition where
  parts := invMuStarParts k d m κ
  parts_pos := by exact fun hs ↦ pos_of_mem_invMuStarParts hs
  parts_sum := rfl

/-- Definitional unfolding of `invMuStarPartition`. -/
theorem invMuStarPartition_def (k d m : ℕ) {n : ℕ} (κ : n.Partition) :
    invMuStarPartition k d m κ = Nat.Partition.ofMultiset (invMuStarParts k d m κ) := by
  apply Nat.Partition.ext
  rw [show (invMuStarPartition k d m κ).parts = invMuStarParts k d m κ from rfl,
    Nat.Partition.ofMultiset_parts]
  exact (Multiset.filter_eq_self.mpr fun _ hi ↦ (pos_of_mem_invMuStarParts hi).ne').symm

/-- The multiset of parts of `invMuStarPartition k d m κ` is `invMuStarParts k d m κ`. -/
@[simp, grind =]
theorem invMuStarPartition_parts (k d m : ℕ) {n : ℕ} (κ : n.Partition) :
    (invMuStarPartition k d m κ).parts = invMuStarParts k d m κ :=
  rfl

/-- Partition whose parts are `invDeltaParts d m κ`. -/
def invDeltaPartition (d m : ℕ) {n : ℕ} (κ : n.Partition) :
    (invDeltaParts d m κ).sum.Partition where
  parts := invDeltaParts d m κ
  parts_pos := by exact fun hs ↦ pos_of_mem_invDeltaParts hs
  parts_sum := rfl

/-- Definitional unfolding of `invDeltaPartition`. -/
theorem invDeltaPartition_def (d m : ℕ) {n : ℕ} (κ : n.Partition) :
    invDeltaPartition d m κ = Nat.Partition.ofMultiset (invDeltaParts d m κ) := by
  apply Nat.Partition.ext
  rw [show (invDeltaPartition d m κ).parts = invDeltaParts d m κ from rfl,
    Nat.Partition.ofMultiset_parts]
  exact (Multiset.filter_eq_self.mpr fun _ hi ↦ (pos_of_mem_invDeltaParts hi).ne').symm

/-- The multiset of parts of `invDeltaPartition d m κ` is `invDeltaParts d m κ`. -/
@[simp, grind =]
theorem invDeltaPartition_parts (d m : ℕ) {n : ℕ} (κ : n.Partition) :
    (invDeltaPartition d m κ).parts = invDeltaParts d m κ :=
  rfl

/-- The inverse multiset $\lambda = \mu + o$ reconstructed from `κ : n.Partition` in the
finite-bound bijection. -/
def schlosserSmootInvParts (k d m : ℕ) {n : ℕ} (κ : n.Partition) : Multiset ℕ :=
  (invMuStarPartition k d m κ).conjugate.parts +
    nyirendaInvParts d m (invDeltaPartition d m κ)

/-- Definitional unfolding of `schlosserSmootInvParts`. -/
theorem schlosserSmootInvParts_def (k d m : ℕ) {n : ℕ} (κ : n.Partition) :
    schlosserSmootInvParts k d m κ =
      (invMuStarPartition k d m κ).conjugate.parts +
        nyirendaInvParts d m (invDeltaPartition d m κ) :=
  rfl

private theorem invMuStarPartition_mem_conjugateMultSet {n k d m : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {κ : n.Partition} (hκ : κ ∈ partSetB n k d m) :
    invMuStarPartition k d m κ ∈ conjugateMultSet (invMuStarParts k d m κ).sum k d := by
  rw [mem_conjugateMultSet]
  refine ⟨?_, fun s ↦ ?_⟩
  · rw [Nat.Partition.largestPart_eq_iff hk]
    refine ⟨?_, fun s hs ↦ ?_⟩
    · rw [invMuStarPartition_parts, ← Multiset.count_pos, count_invMuStarParts]
      by_cases hmk : m < k
      · have hk1 : k ∉ Finset.Icc 1 (min m k) := by
          rw [Finset.mem_Icc, min_eq_left hmk.le]; omega
        have hk2 : k ∈ Finset.Ioc m k := Finset.mem_Ioc.mpr ⟨hmk, le_rfl⟩
        simp only [hk1, hk2, ↓reduceIte, zero_add]
        have hmem : k * d ∈ κ.parts :=
          ((Nat.Partition.largestPart_eq_iff (Nat.mul_pos hk hd)).mp
            ((mem_partSetB_of_lt hmk κ).mp hκ).1).1
        rw [mul_comm d k]
        exact Nat.mul_pos hd (Multiset.count_pos.mpr hmem)
      · have hkm : k ≤ m := Nat.le_of_not_gt hmk
        have hk1 : k ∈ Finset.Icc 1 (min m k) := by
          rw [Finset.mem_Icc, min_eq_right hkm]; exact ⟨hk, le_rfl⟩
        have hk2 : k ∉ Finset.Ioc m k := by rw [Finset.mem_Ioc]; omega
        simp only [hk1, hk2, ↓reduceIte, add_zero]
        exact Nat.mul_pos hd (Nat.div_pos ((mem_partSetB_of_le hkm κ).mp hκ).1 hd)
    · rw [invMuStarPartition_parts, ← Multiset.count_pos, count_invMuStarParts] at hs
      by_cases h1 : s ∈ Finset.Icc 1 (min m k)
      · exact (Finset.mem_Icc.mp h1).2.trans (min_le_right m k)
      · by_cases h2 : s ∈ Finset.Ioc m k
        · exact (Finset.mem_Ioc.mp h2).2
        · simp [h1, h2] at hs
  · rw [invMuStarPartition_parts, count_invMuStarParts]
    refine dvd_add ?_ ?_ <;> split_ifs <;> first | exact dvd_mul_right d _ | exact dvd_zero d

private theorem invDeltaPartition_mem_nyirendaTargetSet {n d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (κ : n.Partition) :
    invDeltaPartition d m κ ∈ nyirendaTargetSet (invDeltaParts d m κ).sum d m := by
  rw [mem_nyirendaTargetSet]
  refine ⟨fun i hi ↦ ?_, fun i hi1 him ↦ ?_⟩
  · rw [invDeltaPartition_parts, ← Multiset.count_pos, count_invDeltaParts] at hi
    by_cases h1 : i ∈ Finset.Icc 1 m
    · exact (Finset.mem_Icc.mp h1).2.trans (Nat.le_mul_of_pos_right m hd)
    · by_cases h2 : i ∈ Finset.Ioc m (m * d)
      · exact (Finset.mem_Ioc.mp h2).2
      · simp [h1, h2] at hi
  · rw [invDeltaPartition_parts, count_invDeltaParts]
    have hi1_mem : i ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hi1, him⟩
    have hi2_mem : i ∉ Finset.Ioc m (m * d) := by rw [Finset.mem_Ioc]; omega
    simp only [hi1_mem, hi2_mem, ↓reduceIte, add_zero]
    exact Nat.mod_lt _ hd

private theorem sum_invMuStarParts_add_sum_invDeltaParts {n k d m : ℕ} (hd : 1 ≤ d)
    {κ : n.Partition} (hκ : κ ∈ partSetB n k d m) :
    (invMuStarParts k d m κ).sum + (invDeltaParts d m κ).sum = n := by
  rw [invMuStarParts_def, invDeltaParts_def, Multiset.sum_add, Multiset.sum_add,
    sum_sum_replicate_id, sum_sum_replicate_id, sum_sum_replicate_id, sum_sum_replicate_id]
  have hpair : ∀ b : ℕ,
      (∑ i ∈ Finset.Icc 1 b, d * (κ.parts.count i / d) * i) +
          ∑ i ∈ Finset.Icc 1 b, (κ.parts.count i % d) * i =
        ∑ i ∈ Finset.Icc 1 b, κ.parts.count i * i := fun b ↦ by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      d * (κ.parts.count i / d) * i + (κ.parts.count i % d) * i
        = (d * (κ.parts.count i / d) + κ.parts.count i % d) * i := by ring
      _ = κ.parts.count i * i := by rw [Nat.div_add_mod]
  by_cases hmk : m < k
  · obtain ⟨hlargest, hdvd_gt⟩ := (mem_partSetB_of_lt hmk κ).mp hκ
    have heps :
        ∑ i ∈ Finset.Ioc m k, d * κ.parts.count (d * i) * i =
          ∑ j ∈ Finset.Ioc (m * d) (k * d), κ.parts.count j * j := by
      calc
        ∑ i ∈ Finset.Ioc m k, d * κ.parts.count (d * i) * i
          = ∑ i ∈ Finset.Ioc m k, κ.parts.count (d * i) * (d * i) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ j ∈ (Finset.Ioc (m * d) (k * d)).filter (d ∣ ·), κ.parts.count j * j := by
            refine Finset.sum_nbij' (fun i ↦ d * i) (fun j ↦ j / d) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · intro i hi
              obtain ⟨hmi, hik⟩ := Finset.mem_Ioc.mp hi
              refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right d i⟩
              · rw [mul_comm d i]; exact Nat.mul_lt_mul_of_pos_right hmi hd
              · rw [mul_comm d i]; exact Nat.mul_le_mul_right d hik
            · intro j hj
              obtain ⟨hj_ioc, hdvd⟩ := Finset.mem_filter.mp hj
              obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hj_ioc
              have hmul : d * (j / d) = j := Nat.mul_div_cancel' hdvd
              refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
              · rw [← hmul, mul_comm d (j / d)] at hgt; exact Nat.lt_of_mul_lt_mul_right hgt
              · rw [← hmul, mul_comm d (j / d)] at hle; exact Nat.le_of_mul_le_mul_right hle hd
            · exact fun i _ ↦ Nat.mul_div_cancel_left i hd
            · exact fun j hj ↦ Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2
        _ = ∑ j ∈ Finset.Ioc (m * d) (k * d), κ.parts.count j * j := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hndvd ↦ ?_
            have hnot_mem : j ∉ κ.parts := fun hmem ↦
              hndvd (Finset.mem_filter.mpr ⟨hj, hdvd_gt j hmem (Finset.mem_Ioc.mp hj).1⟩)
            rw [Multiset.count_eq_zero.mpr hnot_mem, zero_mul]
    rw [min_eq_left hmk.le]
    calc
      (∑ i ∈ Finset.Icc 1 m, d * (κ.parts.count i / d) * i) +
            (∑ i ∈ Finset.Ioc m k, d * κ.parts.count (d * i) * i) +
          ((∑ i ∈ Finset.Icc 1 m, (κ.parts.count i % d) * i) +
            ∑ i ∈ Finset.Ioc m (m * d), κ.parts.count i * i)
        = ((∑ i ∈ Finset.Icc 1 m, d * (κ.parts.count i / d) * i) +
            ∑ i ∈ Finset.Icc 1 m, (κ.parts.count i % d) * i) +
            (∑ i ∈ Finset.Ioc m (m * d), κ.parts.count i * i) +
            ∑ i ∈ Finset.Ioc m k, d * κ.parts.count (d * i) * i := by ring
      _ = ((∑ i ∈ Finset.Icc 1 m, κ.parts.count i * i) +
            ∑ i ∈ Finset.Ioc m (m * d), κ.parts.count i * i) +
            ∑ j ∈ Finset.Ioc (m * d) (k * d), κ.parts.count j * j := by
            rw [hpair m, heps, add_assoc]
      _ = ∑ i ∈ Finset.Icc 1 (k * d), κ.parts.count i * i := by
            rw [sum_Icc_add_Ioc (Nat.le_mul_of_pos_right m hd),
              sum_Icc_add_Ioc (Nat.mul_le_mul_right d hmk.le)]
      _ = n := sum_mul_eq_sum_Icc κ fun i hi ↦ hlargest ▸ κ.le_largestPart_of_mem hi
  · have hkm : k ≤ m := Nat.le_of_not_gt hmk
    obtain ⟨_, hle_md, hcnt_lt⟩ := (mem_partSetB_of_le hkm κ).mp hκ
    have hsplit_m :
        ∑ i ∈ Finset.Icc 1 m, (κ.parts.count i % d) * i =
          (∑ i ∈ Finset.Icc 1 k, (κ.parts.count i % d) * i) +
            ∑ i ∈ Finset.Ioc k m, κ.parts.count i * i := by
      rw [← sum_Icc_add_Ioc hkm]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hki, him⟩ := Finset.mem_Ioc.mp hi
      rw [Nat.mod_eq_of_lt (hcnt_lt i hki him)]
    rw [min_eq_right hkm, Finset.Ioc_eq_empty (not_lt_of_ge hkm), Finset.sum_empty, add_zero]
    calc
      (∑ i ∈ Finset.Icc 1 k, d * (κ.parts.count i / d) * i) +
          ((∑ i ∈ Finset.Icc 1 m, (κ.parts.count i % d) * i) +
            ∑ i ∈ Finset.Ioc m (m * d), κ.parts.count i * i)
        = ((∑ i ∈ Finset.Icc 1 k, d * (κ.parts.count i / d) * i) +
            ∑ i ∈ Finset.Icc 1 k, (κ.parts.count i % d) * i) +
            (∑ i ∈ Finset.Ioc k m, κ.parts.count i * i) +
            ∑ i ∈ Finset.Ioc m (m * d), κ.parts.count i * i := by rw [hsplit_m]; ring
      _ = (∑ i ∈ Finset.Icc 1 m, κ.parts.count i * i) +
            ∑ i ∈ Finset.Ioc m (m * d), κ.parts.count i * i := by
          rw [hpair k, sum_Icc_add_Ioc hkm]
      _ = ∑ i ∈ Finset.Icc 1 (m * d), κ.parts.count i * i :=
          sum_Icc_add_Ioc (Nat.le_mul_of_pos_right m hd) _
      _ = n := sum_mul_eq_sum_Icc κ hle_md

private theorem schlosserSmootParts_pos {n k d m : ℕ} (hd : 1 ≤ d) {p : n.Partition}
    (hp : p ∈ partSetA n k d m) {s : ℕ} (hs : s ∈ schlosserSmootParts k d m p) : 0 < s := by
  rw [schlosserSmootParts_def, Multiset.mem_add] at hs
  rcases hs with h1 | h2
  · exact pos_of_mem_muStarZeroParts_add_epsilonParts hd _ h1
  · have ho := indivisibleSubpartition_mem_indivisibleBoundedSet hp
    have hmem : s ∈ (nyirendaEquiv _ hd m ⟨indivisibleSubpartition d p, ho⟩).1.parts := by
      rwa [nyirendaEquiv_parts]
    exact (nyirendaEquiv _ hd m ⟨indivisibleSubpartition d p, ho⟩).1.parts_pos hmem

private theorem schlosserSmootParts_sum {n k d m : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {p : n.Partition} (hp : p ∈ partSetA n k d m) :
    (schlosserSmootParts k d m p).sum = n := by
  have hμ := divisibleSubpartition_mem_divisibleExactSet hp
  have ho := indivisibleSubpartition_mem_indivisibleBoundedSet hp
  have hν : (divisibleSubpartition d p).conjugate ∈
      conjugateMultSet (p.parts.filter (d ∣ ·)).sum k d :=
    (divisibleConjugateEquiv _ hk hd ⟨divisibleSubpartition d p, hμ⟩).2
  have h1 := sum_muStarZeroParts_add_epsilonParts m hν
  have h2 : (nyirendaParts d m (indivisibleSubpartition d p)).sum =
      (p.parts.filter (¬ d ∣ ·)).sum := by
    simpa only [nyirendaEquiv_parts] using
      (nyirendaEquiv _ hd m ⟨indivisibleSubpartition d p, ho⟩).1.parts_sum
  rw [schlosserSmootParts_def, Multiset.sum_add, h1, h2]
  exact divisibleSubpartition_sum_add_indivisibleSubpartition_sum d p

private theorem schlosserSmoot_toFun_mem {n k d m : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {p : n.Partition} (hp : p ∈ partSetA n k d m) :
    ({ parts := schlosserSmootParts k d m p
       parts_pos := fun hs ↦ schlosserSmootParts_pos hd hp hs
       parts_sum := schlosserSmootParts_sum hk hd hp } : n.Partition) ∈ partSetB n k d m := by
  have hμ := divisibleSubpartition_mem_divisibleExactSet hp
  have ho := indivisibleSubpartition_mem_indivisibleBoundedSet hp
  have hν : (divisibleSubpartition d p).conjugate ∈
      conjugateMultSet (p.parts.filter (d ∣ ·)).sum k d :=
    (divisibleConjugateEquiv _ hk hd ⟨divisibleSubpartition d p, hμ⟩).2
  set δ := (nyirendaEquiv _ hd m ⟨indivisibleSubpartition d p, ho⟩).1
  have hδ : δ ∈ nyirendaTargetSet (p.parts.filter (¬ d ∣ ·)).sum d m :=
    (nyirendaEquiv _ hd m ⟨indivisibleSubpartition d p, ho⟩).2
  obtain ⟨hδ_le, hδ_cnt⟩ := mem_nyirendaTargetSet.mp hδ
  obtain ⟨hν_ge, hν_div, hν_gt⟩ := count_mem_conjugateMultSet_properties hk hd hν
  by_cases hmk : m < k
  · rw [mem_partSetB_of_lt hmk]
    refine ⟨?_, fun i hi hmi ↦ ?_⟩
    · rw [Nat.Partition.largestPart_eq_iff (Nat.mul_pos hk hd)]
      refine ⟨?_, fun i hi ↦ ?_⟩
      · have hcnt : 0 < (epsilonParts d m k (divisibleSubpartition d p).conjugate).count
            (k * d) := by
          rw [count_epsilonParts hd m k _ (k * d),
            if_pos_aux (dvd_mul_left d k) (Nat.mul_lt_mul_of_pos_right hmk hd) le_rfl]
          exact Nat.mul_div_cancel _ hd ▸ hν_div
        change k * d ∈ schlosserSmootParts k d m p
        rw [schlosserSmootParts_def, Multiset.mem_add]
        exact Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.count_pos.mp hcnt)))
      · change i ∈ schlosserSmootParts k d m p at hi
        rw [schlosserSmootParts_def, Multiset.mem_add, Multiset.mem_add] at hi
        rcases hi with (hmu | heps) | hdel
        · rw [muStarZeroParts_def, Multiset.mem_filter] at hmu
          exact hmu.2.trans (hmk.le.trans (Nat.le_mul_of_pos_right k hd))
        · have heps_cnt := Multiset.count_pos.mpr heps
          rw [count_epsilonParts hd m k _ i] at heps_cnt
          split_ifs at heps_cnt with hcond
          · exact hcond.2.2
          · omega
        · exact (hδ_le i (by rwa [nyirendaEquiv_parts])).trans (Nat.mul_le_mul_right d hmk.le)
    · change i ∈ schlosserSmootParts k d m p at hi
      rw [schlosserSmootParts_def, Multiset.mem_add, Multiset.mem_add] at hi
      rcases hi with (hmu | heps) | hdel
      · rw [muStarZeroParts_def, Multiset.mem_filter] at hmu
        have hmd : m ≤ m * d := Nat.le_mul_of_pos_right m hd
        omega
      · have heps_cnt := Multiset.count_pos.mpr heps
        rw [count_epsilonParts hd m k _ i] at heps_cnt
        split_ifs at heps_cnt with hcond
        · exact hcond.1
        · omega
      · have := hδ_le i (by rwa [nyirendaEquiv_parts]); omega
  · have hkm : k ≤ m := Nat.le_of_not_gt hmk
    rw [mem_partSetB_of_le hkm]
    have heps0 := epsilonParts_of_le d hkm (divisibleSubpartition d p).conjugate
    refine ⟨?_, fun i hi ↦ ?_, fun i hki him ↦ ?_⟩
    · change d ≤ (schlosserSmootParts k d m p).count k
      rw [schlosserSmootParts_def, heps0, add_zero, Multiset.count_add, count_muStarZeroParts,
        ite_eq_left_iff.mpr fun h ↦ absurd hkm h]
      omega
    · change i ∈ schlosserSmootParts k d m p at hi
      rw [schlosserSmootParts_def, heps0, add_zero, Multiset.mem_add] at hi
      rcases hi with hmu | hdel
      · rw [muStarZeroParts_def, Multiset.mem_filter] at hmu
        exact hmu.2.trans (Nat.le_mul_of_pos_right m hd)
      · exact hδ_le i (by rwa [nyirendaEquiv_parts])
    · change (schlosserSmootParts k d m p).count i < d
      rw [schlosserSmootParts_def, heps0, add_zero, Multiset.count_add, count_muStarZeroParts,
        ite_eq_left_iff.mpr fun h ↦ absurd him h, hν_gt i hki, zero_add,
        ← nyirendaEquiv_parts hd m ⟨indivisibleSubpartition d p, ho⟩]
      exact hδ_cnt i (hk.trans hki.le) him
where
  if_pos_aux {a b c : Prop} [Decidable (a ∧ b ∧ c)] {x y : ℕ} (ha : a) (hb : b) (hc : c) :
      (if a ∧ b ∧ c then x else y) = x :=
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, hb, hc⟩ h

private theorem schlosserSmootInvParts_pos {n k d m : ℕ} (hd : 1 ≤ d)
    (κ : n.Partition) {s : ℕ}
    (hs : s ∈ schlosserSmootInvParts k d m κ) : 0 < s := by
  have hδ := invDeltaPartition_mem_nyirendaTargetSet hd m κ
  set o_rec := ((nyirendaEquiv _ hd m).symm ⟨invDeltaPartition d m κ, hδ⟩).1
  rw [schlosserSmootInvParts_def, Multiset.mem_add] at hs
  rcases hs with h1 | h2
  · exact (invMuStarPartition k d m κ).conjugate.parts_pos h1
  · exact o_rec.parts_pos (by rwa [nyirendaEquiv_symm_parts])

private theorem schlosserSmootInvParts_sum {n k d m : ℕ} (hd : 1 ≤ d)
    {κ : n.Partition} (hκ : κ ∈ partSetB n k d m) :
    (schlosserSmootInvParts k d m κ).sum = n := by
  have hδ := invDeltaPartition_mem_nyirendaTargetSet hd m κ
  set o_rec := ((nyirendaEquiv _ hd m).symm ⟨invDeltaPartition d m κ, hδ⟩).1
  have h1 : (invMuStarPartition k d m κ).conjugate.parts.sum = (invMuStarParts k d m κ).sum :=
    (invMuStarPartition k d m κ).conjugate.parts_sum
  have h2 : (nyirendaInvParts d m (invDeltaPartition d m κ)).sum = (invDeltaParts d m κ).sum := by
    rw [← nyirendaEquiv_symm_parts hd m ⟨invDeltaPartition d m κ, hδ⟩]
    exact o_rec.parts_sum
  rw [schlosserSmootInvParts_def, Multiset.sum_add, h1, h2]
  exact sum_invMuStarParts_add_sum_invDeltaParts hd hκ

private theorem schlosserSmootInv_mem {n k d m : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {κ : n.Partition} (hκ : κ ∈ partSetB n k d m) :
    ({ parts := schlosserSmootInvParts k d m κ
       parts_pos := fun hs ↦ schlosserSmootInvParts_pos hd κ hs
       parts_sum := schlosserSmootInvParts_sum hd hκ } : n.Partition) ∈ partSetA n k d m := by
  have hμ := invMuStarPartition_mem_conjugateMultSet hk hd hκ
  have hδ := invDeltaPartition_mem_nyirendaTargetSet hd m κ
  have hμ_exact := ((divisibleConjugateEquiv _ hk hd).symm ⟨invMuStarPartition k d m κ, hμ⟩).2
  have ho_bnd := ((nyirendaEquiv _ hd m).symm ⟨invDeltaPartition d m κ, hδ⟩).2
  obtain ⟨hμ_card, hμ_dvd⟩ := mem_divisibleExactSet.mp hμ_exact
  rw [divisibleConjugateEquiv_symm_val] at hμ_card hμ_dvd
  have ho_bnd' := mem_indivisibleBoundedSet.mp ho_bnd
  rw [mem_partSetA, divisiblePartCount_def]
  refine ⟨?_, fun j hj hndvd ↦ ?_⟩
  · change ((schlosserSmootInvParts k d m κ).filter (d ∣ ·)).card = k
    rw [schlosserSmootInvParts_def, Multiset.filter_add,
      Multiset.filter_eq_self.mpr hμ_dvd,
      Multiset.filter_eq_nil.mpr (fun j hj ↦ (ho_bnd' j (by rwa [nyirendaEquiv_symm_parts])).1),
      add_zero]
    exact hμ_card
  · change j ∈ schlosserSmootInvParts k d m κ at hj
    rw [schlosserSmootInvParts_def, Multiset.mem_add] at hj
    rcases hj with h1 | h2
    · exact absurd (hμ_dvd j h1) hndvd
    · exact (ho_bnd' j (by rwa [nyirendaEquiv_symm_parts])).2

private theorem schlosserSmoot_left_inv_parts {n k d m : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {p : n.Partition} (hp : p ∈ partSetA n k d m)
    {κ : n.Partition} (hκ_parts : κ.parts = schlosserSmootParts k d m p) :
    schlosserSmootInvParts k d m κ = p.parts := by
  set μ := divisibleSubpartition d p
  set o := indivisibleSubpartition d p
  have hμ := divisibleSubpartition_mem_divisibleExactSet hp
  have ho := indivisibleSubpartition_mem_indivisibleBoundedSet hp
  have hν : μ.conjugate ∈ conjugateMultSet (p.parts.filter (d ∣ ·)).sum k d := by
    simpa only [divisibleConjugateEquiv_val] using (divisibleConjugateEquiv _ hk hd ⟨μ, hμ⟩).2
  set δ := (nyirendaEquiv _ hd m ⟨o, ho⟩).1
  have hδ : δ ∈ nyirendaTargetSet (p.parts.filter (¬ d ∣ ·)).sum d m :=
    (nyirendaEquiv _ hd m ⟨o, ho⟩).2
  obtain ⟨hδ_le, hδ_cnt⟩ := mem_nyirendaTargetSet.mp hδ
  obtain ⟨_, _, hν_gt⟩ := count_mem_conjugateMultSet_properties hk hd hν
  have hν_dvd := (mem_conjugateMultSet.mp hν).2
  have hκ_count : ∀ s : ℕ,
      κ.parts.count s =
        (muStarZeroParts m μ.conjugate).count s +
          (epsilonParts d m k μ.conjugate).count s + δ.parts.count s := fun s ↦ by
    rw [hκ_parts, schlosserSmootParts_def, Multiset.count_add, Multiset.count_add,
      nyirendaEquiv_parts]
  have hmu_eq : invMuStarParts k d m κ = μ.conjugate.parts := by
    apply Multiset.ext.mpr; intro s
    rw [count_invMuStarParts]
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · rw [μ.conjugate.count_parts_zero]; simp
    · by_cases h1 : s ≤ min m k
      · have hs1 : s ∈ Finset.Icc 1 (min m k) := Finset.mem_Icc.mpr ⟨hs_pos, h1⟩
        have hsm : s ≤ m := h1.trans (min_le_left m k)
        have hs2 : s ∉ Finset.Ioc m k := by rw [Finset.mem_Ioc]; omega
        simp only [hs1, hs2, ↓reduceIte, add_zero]
        have hmd : m ≤ m * d := Nat.le_mul_of_pos_right m hd
        have hκs : κ.parts.count s = μ.conjugate.parts.count s + δ.parts.count s := by
          rw [hκ_count, count_muStarZeroParts, ite_eq_left_iff.mpr (fun h ↦ absurd hsm h),
            count_epsilonParts hd m k _ s, ite_eq_right_iff.mpr (by omega), add_zero]
        obtain ⟨q, hq⟩ := hν_dvd s
        rw [hκs, hq, Nat.mul_add_div hd, Nat.div_eq_zero_iff.mpr (Or.inr (hδ_cnt s hs_pos hsm)),
          add_zero]
      · have hgt_min : min m k < s := Nat.lt_of_not_ge h1
        have hs1 : s ∉ Finset.Icc 1 (min m k) := by rw [Finset.mem_Icc]; omega
        simp only [hs1, ↓reduceIte, zero_add]
        by_cases h2 : s ∈ Finset.Ioc m k
        · obtain ⟨hms, hsk⟩ := Finset.mem_Ioc.mp h2
          have hds_gt : m < d * s := lt_of_lt_of_le hms (Nat.le_mul_of_pos_left s hd)
          have hds_md : m * d < d * s := by
            rw [mul_comm d s]; exact Nat.mul_lt_mul_of_pos_right hms hd
          have hds_kd : d * s ≤ k * d := by
            rw [mul_comm d s]; exact Nat.mul_le_mul_right d hsk
          have hδ_0 : δ.parts.count (d * s) = 0 := Multiset.count_eq_zero.mpr fun hmem ↦
            (not_le_of_gt hds_md) (hδ_le (d * s) hmem)
          have hκds : κ.parts.count (d * s) = μ.conjugate.parts.count s / d := by
            rw [hκ_count, count_muStarZeroParts,
              ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hds_gt)),
              count_epsilonParts hd m k _ (d * s),
              ite_eq_left_iff.mpr (fun h ↦ absurd ⟨dvd_mul_right d s, hds_md, hds_kd⟩ h),
              Nat.mul_div_cancel_left s hd, hδ_0, zero_add, add_zero]
          simp only [h2, ↓reduceIte, hκds, Nat.mul_div_cancel' (hν_dvd s)]
        · simp only [h2, ↓reduceIte]
          symm; apply hν_gt
          rcases le_total m k with hmk | hkm
          · rw [min_eq_left hmk] at hgt_min; rw [Finset.mem_Ioc] at h2; omega
          · rw [min_eq_right hkm] at hgt_min; exact hgt_min
  have hdelta_eq : invDeltaParts d m κ = δ.parts := by
    apply Multiset.ext.mpr; intro s
    rw [count_invDeltaParts]
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · rw [δ.count_parts_zero]; simp
    · by_cases hsm : s ≤ m
      · have hs1 : s ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hs_pos, hsm⟩
        have hs2 : s ∉ Finset.Ioc m (m * d) := by rw [Finset.mem_Ioc]; omega
        have hmd : m ≤ m * d := Nat.le_mul_of_pos_right m hd
        simp only [hs1, hs2, ↓reduceIte, add_zero]
        have hκs : κ.parts.count s = μ.conjugate.parts.count s + δ.parts.count s := by
          rw [hκ_count, count_muStarZeroParts, ite_eq_left_iff.mpr (fun h ↦ absurd hsm h),
            count_epsilonParts hd m k _ s, ite_eq_right_iff.mpr (by omega), add_zero]
        obtain ⟨q, hq⟩ := hν_dvd s
        rw [hκs, hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (hδ_cnt s hs_pos hsm)]
      · have hgt_m : m < s := Nat.lt_of_not_ge hsm
        have hs1 : s ∉ Finset.Icc 1 m := by rw [Finset.mem_Icc]; omega
        simp only [hs1, ↓reduceIte, zero_add]
        by_cases hmd : s ≤ m * d
        · have hs2 : s ∈ Finset.Ioc m (m * d) := Finset.mem_Ioc.mpr ⟨hgt_m, hmd⟩
          simp only [hs2, ↓reduceIte]
          rw [hκ_count, count_muStarZeroParts, ite_eq_right_iff.mpr (fun h ↦ absurd h hsm),
            count_epsilonParts hd m k _ s, ite_eq_right_iff.mpr (by omega), zero_add, zero_add]
        · have hs2 : s ∉ Finset.Ioc m (m * d) := by rw [Finset.mem_Ioc]; omega
          simp only [hs2, ↓reduceIte]
          exact (Multiset.count_eq_zero.mpr fun hmem ↦ hmd (hδ_le s hmem)).symm
  have hconj_eq : (invMuStarPartition k d m κ).conjugate.parts = μ.parts := by
    rw [conjugate_parts_eq_of_parts_eq ((invMuStarPartition_parts k d m κ).trans hmu_eq),
      Nat.Partition.conjugate_conjugate]
  have hny_eq : nyirendaInvParts d m (invDeltaPartition d m κ) = o.parts := by
    have hq1 := invDeltaPartition_mem_nyirendaTargetSet hd m κ
    have h2 := nyirendaEquiv_symm_parts_eq_of_parts_eq hd m
      (q₁ := ⟨invDeltaPartition d m κ, hq1⟩) (q₂ := ⟨δ, hδ⟩)
      ((invDeltaPartition_parts d m κ).trans hdelta_eq)
    rw [nyirendaEquiv_symm_parts, nyirendaEquiv_symm_parts] at h2
    rw [h2]
    have hinv : ((nyirendaEquiv _ hd m).symm (nyirendaEquiv _ hd m ⟨o, ho⟩)).1.parts = o.parts := by
      rw [Equiv.symm_apply_apply]
    simpa only [nyirendaEquiv_symm_parts] using hinv
  rw [schlosserSmootInvParts_def, hconj_eq, hny_eq]
  exact divisibleSubpartition_parts_add_indivisibleSubpartition_parts d p

private theorem schlosserSmoot_right_inv_parts {n k d m : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {κ : n.Partition} (hκ : κ ∈ partSetB n k d m)
    {p : n.Partition} (hp_parts : p.parts = schlosserSmootInvParts k d m κ) :
    schlosserSmootParts k d m p = κ.parts := by
  have hμ_mem := invMuStarPartition_mem_conjugateMultSet hk hd hκ
  have hδ_mem := invDeltaPartition_mem_nyirendaTargetSet hd m κ
  set μ_rec := (invMuStarPartition k d m κ).conjugate
  set o_rec := ((nyirendaEquiv _ hd m).symm ⟨invDeltaPartition d m κ, hδ_mem⟩).1
  have hμ_rec : μ_rec ∈ divisibleExactSet (invMuStarParts k d m κ).sum k d := by
    simpa only [divisibleConjugateEquiv_symm_val] using
      ((divisibleConjugateEquiv _ hk hd).symm ⟨invMuStarPartition k d m κ, hμ_mem⟩).2
  have ho_rec := ((nyirendaEquiv _ hd m).symm ⟨invDeltaPartition d m κ, hδ_mem⟩).2
  have hμ_dvd := (mem_divisibleExactSet.mp hμ_rec).2
  have ho_ndvd : ∀ j ∈ o_rec.parts, ¬ d ∣ j := fun j hj ↦
    ((mem_indivisibleBoundedSet.mp ho_rec) j hj).1
  have hp_split : p.parts = μ_rec.parts + o_rec.parts := by
    rw [hp_parts, schlosserSmootInvParts_def, nyirendaEquiv_symm_parts]
  have hdiv_parts : (divisibleSubpartition d p).parts = μ_rec.parts := by
    rw [divisibleSubpartition_parts, hp_split, Multiset.filter_add,
      Multiset.filter_eq_self.mpr hμ_dvd,
      Multiset.filter_eq_nil.mpr (fun j hj ↦ ho_ndvd j hj), add_zero]
  have hindiv_parts : (indivisibleSubpartition d p).parts = o_rec.parts := by
    rw [indivisibleSubpartition_parts, hp_split, Multiset.filter_add,
      Multiset.filter_eq_nil.mpr (fun a ha hnot ↦ hnot (hμ_dvd a ha)),
      Multiset.filter_eq_self.mpr ho_ndvd, zero_add]
  have hconj_parts : (divisibleSubpartition d p).conjugate.parts = invMuStarParts k d m κ := by
    rw [conjugate_parts_eq_of_parts_eq hdiv_parts, Nat.Partition.conjugate_conjugate,
      invMuStarPartition_parts]
  have hny_parts : nyirendaParts d m (indivisibleSubpartition d p) = invDeltaParts d m κ := by
    have ho_inv :
        indivisibleSubpartition d p ∈
          indivisibleBoundedSet (p.parts.filter (¬ d ∣ ·)).sum d m := by
      rw [mem_indivisibleBoundedSet]; intro j hj; rw [hindiv_parts] at hj
      exact (mem_indivisibleBoundedSet.mp ho_rec) j hj
    have h1 := nyirendaEquiv_parts_eq_of_parts_eq hd m
      (o₁ := ⟨indivisibleSubpartition d p, ho_inv⟩) (o₂ := ⟨o_rec, ho_rec⟩) hindiv_parts
    rw [nyirendaEquiv_parts, nyirendaEquiv_parts] at h1
    rw [h1]
    have hrt : ((nyirendaEquiv _ hd m)
        ((nyirendaEquiv _ hd m).symm ⟨invDeltaPartition d m κ, hδ_mem⟩)).1.parts =
        invDeltaParts d m κ := by
      rw [Equiv.apply_symm_apply, invDeltaPartition_parts]
    simpa only [nyirendaEquiv_parts] using hrt
  have hmu0_eq := muStarZeroParts_eq_of_parts_eq m
    (hconj_parts.trans (invMuStarPartition_parts k d m κ).symm)
  have heps_eq := epsilonParts_eq_of_parts_eq d m k
    (hconj_parts.trans (invMuStarPartition_parts k d m κ).symm)
  rw [schlosserSmootParts_def, hmu0_eq, heps_eq, hny_parts]
  apply Multiset.ext.mpr; intro s
  rw [Multiset.count_add, Multiset.count_add, count_muStarZeroParts,
    count_epsilonParts hd m k (invMuStarPartition k d m κ) s,
    invMuStarPartition_parts, count_invMuStarParts, count_invDeltaParts]
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · rw [κ.count_parts_zero]; simp
  · by_cases hsm : s ≤ m
    · have hs_ioc_md : s ∉ Finset.Ioc m (m * d) := by rw [Finset.mem_Ioc]; omega
      have hs_ioc_k : s ∉ Finset.Ioc m k := by rw [Finset.mem_Ioc]; omega
      have hnot_cond : ¬ (d ∣ s ∧ m * d < s ∧ s ≤ k * d) := by
        have hmd : m ≤ m * d := Nat.le_mul_of_pos_right m hd; omega
      have hs_icc_m : s ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hs_pos, hsm⟩
      simp only [hsm, hs_ioc_k, hnot_cond, hs_icc_m, hs_ioc_md, ↓reduceIte, add_zero]
      by_cases hs_min : s ≤ min m k
      · have hs_min_mem : s ∈ Finset.Icc 1 (min m k) := Finset.mem_Icc.mpr ⟨hs_pos, hs_min⟩
        simp only [hs_min_mem, ↓reduceIte, Nat.div_add_mod]
      · have hs_min_nmem : s ∉ Finset.Icc 1 (min m k) := by rw [Finset.mem_Icc]; omega
        simp only [hs_min_nmem, ↓reduceIte, zero_add]
        have hgt_min : min m k < s := Nat.lt_of_not_ge hs_min
        have hkm : k ≤ m := by
          rcases le_total k m with h | h
          · exact h
          · rw [min_eq_left h] at hgt_min; omega
        rw [min_eq_right hkm] at hgt_min
        exact Nat.mod_eq_of_lt (((mem_partSetB_of_le hkm κ).mp hκ).2.2 s hgt_min hsm)
    · have hgt_m : m < s := Nat.lt_of_not_ge hsm
      have hs_icc_m : s ∉ Finset.Icc 1 m := by rw [Finset.mem_Icc]; omega
      by_cases hmd : s ≤ m * d
      · have hs_ioc_md : s ∈ Finset.Ioc m (m * d) := Finset.mem_Ioc.mpr ⟨hgt_m, hmd⟩
        have hnot_cond : ¬ (d ∣ s ∧ m * d < s ∧ s ≤ k * d) := by omega
        simp only [hsm, hnot_cond, hs_icc_m, hs_ioc_md, ↓reduceIte, zero_add]
      · have hs_ioc_md : s ∉ Finset.Ioc m (m * d) := by rw [Finset.mem_Ioc]; omega
        have hgt_md : m * d < s := Nat.lt_of_not_ge hmd
        simp only [hsm, hs_icc_m, hs_ioc_md, ↓reduceIte, zero_add, add_zero]
        by_cases hcond : d ∣ s ∧ m * d < s ∧ s ≤ k * d
        · have hdiv_gt : m < s / d := by
            have hmul : d * (s / d) = s := Nat.mul_div_cancel' hcond.1
            rw [← hmul, mul_comm d (s / d)] at hgt_md
            exact Nat.lt_of_mul_lt_mul_right hgt_md
          have hdiv_le : s / d ≤ k := by
            have hmul : d * (s / d) = s := Nat.mul_div_cancel' hcond.1
            have hle := hcond.2.2
            rw [← hmul, mul_comm d (s / d)] at hle
            exact Nat.le_of_mul_le_mul_right hle hd
          have hs_min : s / d ∉ Finset.Icc 1 (min m k) := by
            have : min m k ≤ m := min_le_left m k; rw [Finset.mem_Icc]; omega
          have hs_ioc : s / d ∈ Finset.Ioc m k := Finset.mem_Ioc.mpr ⟨hdiv_gt, hdiv_le⟩
          simp only [hcond, and_self, ↓reduceIte, count_invMuStarParts, hs_min, hs_ioc,
            zero_add, Nat.mul_div_cancel' hcond.1, Nat.mul_div_cancel_left _ hd]
        · simp only [hcond, ↓reduceIte]
          symm; rw [Multiset.count_eq_zero]
          intro hs_mem
          by_cases hmk : m < k
          · obtain ⟨hlargest, hdvd_gt⟩ := (mem_partSetB_of_lt hmk κ).mp hκ
            exact hcond ⟨hdvd_gt s hs_mem hgt_md, hgt_md,
              hlargest ▸ κ.le_largestPart_of_mem hs_mem⟩
          · have hkm : k ≤ m := Nat.le_of_not_gt hmk
            have hle_md := ((mem_partSetB_of_le hkm κ).mp hκ).2.1 s hs_mem
            omega

/-- Direct constructive bijection between `partSetA n k d m` and `partSetB n k d m` for
`1 ≤ k`, `1 ≤ d`, and any `m : ℕ`. -/
def schlosserSmootEquiv (n : ℕ) {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (m : ℕ) :
    {p : n.Partition // p ∈ partSetA n k d m} ≃ {p : n.Partition // p ∈ partSetB n k d m} where
  toFun p :=
    ⟨{ parts := schlosserSmootParts k d m p.1
       parts_pos := by exact fun hs ↦ schlosserSmootParts_pos hd p.2 hs
       parts_sum := by exact schlosserSmootParts_sum hk hd p.2 },
      by exact schlosserSmoot_toFun_mem hk hd p.2⟩
  invFun κ :=
    ⟨{ parts := schlosserSmootInvParts k d m κ.1
       parts_pos := by exact fun hs ↦ schlosserSmootInvParts_pos hd κ.1 hs
       parts_sum := by exact schlosserSmootInvParts_sum hd κ.2 },
      by exact schlosserSmootInv_mem hk hd κ.2⟩
  left_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext
    exact schlosserSmoot_left_inv_parts hk hd p.2 rfl
  right_inv κ := by
    apply Subtype.ext; apply Nat.Partition.ext
    exact schlosserSmoot_right_inv_parts hk hd κ.2 rfl

/-- The parts of `(schlosserSmootEquiv n hk hd m p).1` equal `schlosserSmootParts k d m p.1`. -/
@[simp, grind =]
theorem schlosserSmootEquiv_parts {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (m : ℕ)
    (p : {p : n.Partition // p ∈ partSetA n k d m}) :
    (schlosserSmootEquiv n hk hd m p).1.parts = schlosserSmootParts k d m p.1 :=
  rfl

/-- The parts of `((schlosserSmootEquiv n hk hd m).symm κ).1` equal
`schlosserSmootInvParts k d m κ.1`. -/
@[simp, grind =]
theorem schlosserSmootEquiv_symm_parts {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (m : ℕ)
    (κ : {p : n.Partition // p ∈ partSetB n k d m}) :
    ((schlosserSmootEquiv n hk hd m).symm κ).1.parts = schlosserSmootInvParts k d m κ.1 :=
  rfl

/-- Finite-bound partition equinumerosity: `#(partSetA n k d m) = #(partSetB n k d m)` for all
`n, m : ℕ` with `1 ≤ k` and `1 ≤ d`, proved constructively via `schlosserSmootEquiv`. -/
theorem card_partSetA_eq_card_partSetB (n : ℕ) {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (m : ℕ) :
    #(partSetA n k d m) = #(partSetB n k d m) := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (schlosserSmootEquiv n hk hd m)

end Papers.arxiv_2312_09973
