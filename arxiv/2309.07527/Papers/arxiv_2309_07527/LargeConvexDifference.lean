module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Bhowmick, Ben Lund, Oliver
   Roche-Newton, "Large Convex sets in Difference sets", arXiv:2309.07527,
   https://arxiv.org/abs/2309.07527. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07527.Basic

/-!
# Large Convex Subsets in Difference Sets of Convex Sets

Explicit cubic construction of an additively convex finite subset `A ⊆ ℝ` of arbitrary cardinality
`n` whose difference set `A - A` contains an additively convex subset `S` of quadratic cardinality
`|S| ≫ n^2`.

## Main declarations

* `Papers.arxiv_2309_07527.cubicConvexElem`, `Papers.arxiv_2309_07527.cubicConvexElem_def`,
  `Papers.arxiv_2309_07527.cubicConvexElem_strictMono`,
  `Papers.arxiv_2309_07527.cubicConvexSet`, `Papers.arxiv_2309_07527.cubicConvexSet_def`,
  `Papers.arxiv_2309_07527.mem_cubicConvexSet_iff`, `Papers.arxiv_2309_07527.cubicConvexSet_card`,
  `Papers.arxiv_2309_07527.cubicConvexSet_mono`,
  `Papers.arxiv_2309_07527.isAddConvex_cubicConvexSet`:
  cubic convex sequence `a_i = i + (75 / n^2) i^2 + (1 / n^5) i^3` and its finite segments.
* `Papers.arxiv_2309_07527.cubicConvexDiff`, `Papers.arxiv_2309_07527.cubicConvexDiff_def`,
  `Papers.arxiv_2309_07527.cubicConvexDiff_eq`, `Papers.arxiv_2309_07527.cubicConvexDiff_step`,
  `Papers.arxiv_2309_07527.cubicConvexDiff_strictMono`,
  `Papers.arxiv_2309_07527.cubicConvexDiff_strictMono_k`,
  `Papers.arxiv_2309_07527.cubicConvexDiffBlock`,
  `Papers.arxiv_2309_07527.cubicConvexDiffBlock_def`,
  `Papers.arxiv_2309_07527.mem_cubicConvexDiffBlock_iff`,
  `Papers.arxiv_2309_07527.cubicConvexDiffBlock_card`,
  `Papers.arxiv_2309_07527.isAddConvex_cubicConvexDiffBlock`,
  `Papers.arxiv_2309_07527.cubicConvexDiffBlock_subset_sub`:
  `k`-th difference blocks `D_k = {a_{i+k} - a_i : 1 ≤ i ≤ 99 (n / 100)}` inside `A - A`.
* `Papers.arxiv_2309_07527.cubicConvex_exists_overlap_bracket`: existence of consecutive elements of
  `D_k` bracketed by consecutive elements of `D_{k+1}` for `0.009 n ≤ k ≤ 0.01 n`.
* `Papers.arxiv_2309_07527.cubicConvex_card_exclusive_ge`: linear lower bound `(151 / 540) n` on
  the number of elements of `D_k` lying strictly between `D_{k-1}` and `D_{k+1}`.
* `Papers.arxiv_2309_07527.exists_cubicConvex_sub_large_addConvex`: inductive gluing of blocks `D_k`
  for `9 m ≤ k ≤ 10 m` into an additively convex subset of `A - A` of size at least
  `(151 / 540000) (1000 m)^2`.
* `Papers.arxiv_2309_07527.exists_addConvex_sub_large_addConvex`,
  `Papers.arxiv_2309_07527.exists_addConvex_maxAddConvexCard_sub_ge`:
  existence for every `n : ℕ` of an additively convex set `A ⊆ ℝ` with `#A = n` and a quadratic
  additively convex subset of `A - A`.

## Source correspondence

Corresponds to Theorem 1.1 and Section 2 of K. Bhowmick, B. Lund, and O. Roche-Newton,
*Large convex sets in difference sets*, `arXiv:2309.07527`:

* Construction of `a_i`, `A`, `D_k`, and Eq. (2):
  `Papers.arxiv_2309_07527.cubicConvexElem`, `Papers.arxiv_2309_07527.cubicConvexSet`,
  `Papers.arxiv_2309_07527.cubicConvexDiff`, `Papers.arxiv_2309_07527.cubicConvexDiff_eq`,
  `Papers.arxiv_2309_07527.cubicConvexDiffBlock`,
  `Papers.arxiv_2309_07527.isAddConvex_cubicConvexSet`,
  `Papers.arxiv_2309_07527.isAddConvex_cubicConvexDiffBlock`
* Claim 2.2 (including Eqs. (6) and (7)):
  `Papers.arxiv_2309_07527.cubicConvex_exists_overlap_bracket`
* Claim 2.3 (including Eq. (8)): `Papers.arxiv_2309_07527.cubicConvex_card_exclusive_ge`
* Theorem 1.1: `Papers.arxiv_2309_07527.exists_addConvex_sub_large_addConvex`,
  `Papers.arxiv_2309_07527.exists_addConvex_maxAddConvexCard_sub_ge`
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2309_07527

open Finset

/-! ### Cubic Convex Sequence and Difference Blocks -/

section Construction

/-- The `i`-th element `a_i = i + (75 / n^2) i^2 + (1 / n^5) i^3` of the cubic convex sequence
with scale parameter `n`. -/
@[expose]
noncomputable def cubicConvexElem (n i : ℕ) : ℝ :=
  (i : ℝ) + (75 / (n : ℝ) ^ 2) * (i : ℝ) ^ 2 + (1 / (n : ℝ) ^ 5) * (i : ℝ) ^ 3

/-- Definitional equality unfolding `cubicConvexElem`. -/
theorem cubicConvexElem_def (n i : ℕ) :
    cubicConvexElem n i =
      (i : ℝ) + (75 / (n : ℝ) ^ 2) * (i : ℝ) ^ 2 + (1 / (n : ℝ) ^ 5) * (i : ℝ) ^ 3 :=
  rfl

/-- For every scale parameter `n`, `cubicConvexElem n` is strictly increasing. -/
theorem cubicConvexElem_strictMono (n : ℕ) : StrictMono (cubicConvexElem n) := by
  intro i j hij
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hc1 : (0 : ℝ) ≤ 75 / (n : ℝ) ^ 2 := by positivity
  have hc2 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 5 := by positivity
  have hsq : (i : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by nlinarith
  have hcube : (i : ℝ) ^ 3 ≤ (j : ℝ) ^ 3 := by nlinarith
  rw [cubicConvexElem_def, cubicConvexElem_def]
  nlinarith

/-- The finite segment `{a_1, ..., a_m} ⊆ ℝ` of the cubic convex sequence with scale parameter
`n`. -/
@[expose]
noncomputable def cubicConvexSet (n m : ℕ) : Finset ℝ :=
  (Finset.Icc 1 m).image (cubicConvexElem n)

/-- Definitional equality unfolding `cubicConvexSet`. -/
theorem cubicConvexSet_def (n m : ℕ) :
    cubicConvexSet n m = (Finset.Icc 1 m).image (cubicConvexElem n) :=
  rfl

/-- Membership characterization for `cubicConvexSet`. -/
@[simp, grind =]
theorem mem_cubicConvexSet_iff {n m : ℕ} {x : ℝ} :
    x ∈ cubicConvexSet n m ↔ ∃ i, 1 ≤ i ∧ i ≤ m ∧ cubicConvexElem n i = x := by
  simp [cubicConvexSet_def, and_assoc]

/-- `cubicConvexSet n m` has cardinality `m`. -/
@[simp]
theorem cubicConvexSet_card (n m : ℕ) : #(cubicConvexSet n m) = m := by
  rw [cubicConvexSet_def, card_image_of_injective _ (cubicConvexElem_strictMono n).injective,
    Nat.card_Icc]
  omega

/-- Increasing the length parameter enlarges `cubicConvexSet`. -/
theorem cubicConvexSet_mono {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    cubicConvexSet n m₁ ⊆ cubicConvexSet n m₂ :=
  image_subset_image (Icc_subset_Icc_right hm)

/-- For every positive scale parameter `n` and length `m`, `cubicConvexSet n m` is
additively convex. -/
theorem isAddConvex_cubicConvexSet {n m : ℕ} (hn : 0 < n) :
    (cubicConvexSet n m).IsAddConvex := by
  rw [cubicConvexSet_def,
    isAddConvex_image_Icc_nat_iff fun x _ y _ hxy ↦ cubicConvexElem_strictMono n hxy]
  intro i _ _
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc1 : (0 : ℝ) < 75 / (n : ℝ) ^ 2 := by positivity
  have hc2 : (0 : ℝ) < 1 / (n : ℝ) ^ 5 := by positivity
  have hdiff :
      (cubicConvexElem n (i + 2) - cubicConvexElem n (i + 1)) -
        (cubicConvexElem n (i + 1) - cubicConvexElem n i) =
      2 * (75 / (n : ℝ) ^ 2) + 6 * (1 / (n : ℝ) ^ 5) * ((i : ℝ) + 1) := by
    simp only [cubicConvexElem_def]
    push_cast
    ring
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  nlinarith

/-- The `i`-th element `d_i^{(k)} = a_{i+k} - a_i` of the `k`-th difference block associated with
scale parameter `n`. -/
@[expose]
noncomputable def cubicConvexDiff (n k i : ℕ) : ℝ :=
  cubicConvexElem n (i + k) - cubicConvexElem n i

/-- Definitional equality unfolding `cubicConvexDiff`. -/
theorem cubicConvexDiff_def (n k i : ℕ) :
    cubicConvexDiff n k i = cubicConvexElem n (i + k) - cubicConvexElem n i :=
  rfl

/-- Polynomial expansion of `cubicConvexDiff n k i`. -/
theorem cubicConvexDiff_eq (n k i : ℕ) :
    cubicConvexDiff n k i =
      (k : ℝ) + (75 / (n : ℝ) ^ 2) * (2 * (k : ℝ) * (i : ℝ) + (k : ℝ) ^ 2) +
        (1 / (n : ℝ) ^ 5) *
          (3 * (i : ℝ) ^ 2 * (k : ℝ) + 3 * (i : ℝ) * (k : ℝ) ^ 2 + (k : ℝ) ^ 3) := by
  simp only [cubicConvexDiff_def, cubicConvexElem_def]; push_cast; ring

/-- Consecutive difference `d_{i+1}^{(k)} - d_i^{(k)}` within the `k`-th difference block. -/
theorem cubicConvexDiff_step (n k i : ℕ) :
    cubicConvexDiff n k (i + 1) - cubicConvexDiff n k i =
      2 * (75 / (n : ℝ) ^ 2) * (k : ℝ) +
        (1 / (n : ℝ) ^ 5) * (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 6 * (k : ℝ) * (i : ℝ)) := by
  simp only [cubicConvexDiff_eq]; push_cast; ring

/-- For positive `n` and `k`, `cubicConvexDiff n k` is strictly increasing in the index
`i`. -/
theorem cubicConvexDiff_strictMono {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    StrictMono (cubicConvexDiff n k) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hstep := cubicConvexDiff_step n k i
  have hpos : (0 : ℝ) < 2 * (75 / (n : ℝ) ^ 2) * (k : ℝ) +
      (1 / (n : ℝ) ^ 5) * (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 6 * (k : ℝ) * (i : ℝ)) := by
    positivity
  linarith

/-- For fixed `n` and `i`, `cubicConvexDiff n k i` is strictly increasing in the shift
`k`. -/
theorem cubicConvexDiff_strictMono_k (n i : ℕ) : StrictMono (fun k ↦ cubicConvexDiff n k i) := by
  intro k₁ k₂ hk
  simp only [cubicConvexDiff_def]
  exact sub_lt_sub_right (cubicConvexElem_strictMono n (Nat.add_lt_add_left hk i)) _

/-- The `k`-th difference block `D_k = {a_{i+k} - a_i : 1 ≤ i ≤ 99 (n / 100)}`. -/
@[expose]
noncomputable def cubicConvexDiffBlock (n k : ℕ) : Finset ℝ :=
  (Finset.Icc 1 (99 * (n / 100))).image (cubicConvexDiff n k)

/-- Definitional equality unfolding `cubicConvexDiffBlock`. -/
theorem cubicConvexDiffBlock_def (n k : ℕ) :
    cubicConvexDiffBlock n k = (Finset.Icc 1 (99 * (n / 100))).image (cubicConvexDiff n k) :=
  rfl

/-- Membership characterization for `cubicConvexDiffBlock`. -/
@[simp, grind =]
theorem mem_cubicConvexDiffBlock_iff {n k : ℕ} {x : ℝ} :
    x ∈ cubicConvexDiffBlock n k ↔
      ∃ i, 1 ≤ i ∧ i ≤ 99 * (n / 100) ∧ cubicConvexDiff n k i = x := by
  simp [cubicConvexDiffBlock_def, and_assoc]

/-- For positive `n` and `k`, `cubicConvexDiffBlock n k` has cardinality `99 * (n / 100)`. -/
theorem cubicConvexDiffBlock_card {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    #(cubicConvexDiffBlock n k) = 99 * (n / 100) := by
  rw [cubicConvexDiffBlock_def,
    card_image_of_injective _ (cubicConvexDiff_strictMono hn hk).injective, Nat.card_Icc]
  omega

/-- For positive `n` and `k`, the difference block `cubicConvexDiffBlock n k` is additively
convex. -/
theorem isAddConvex_cubicConvexDiffBlock {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (cubicConvexDiffBlock n k).IsAddConvex := by
  rw [cubicConvexDiffBlock_def,
    isAddConvex_image_Icc_nat_iff fun x _ y _ hxy ↦ cubicConvexDiff_strictMono hn hk hxy]
  intro i _ _
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hstep1 := cubicConvexDiff_step n k i
  have hstep2 := cubicConvexDiff_step n k (i + 1)
  have hdiff :
      (cubicConvexDiff n k (i + 2) - cubicConvexDiff n k (i + 1)) -
        (cubicConvexDiff n k (i + 1) - cubicConvexDiff n k i) =
      6 * (1 / (n : ℝ) ^ 5) * (k : ℝ) := by
    rw [hstep2, hstep1]
    push_cast
    ring
  have hpos : (0 : ℝ) < 6 * (1 / (n : ℝ) ^ 5) * (k : ℝ) := by positivity
  linarith

/-- Whenever `99 * (n / 100) + k ≤ m`, the difference block `cubicConvexDiffBlock n k` is
contained in `cubicConvexSet n m - cubicConvexSet n m`. -/
theorem cubicConvexDiffBlock_subset_sub {n m k : ℕ} (hkm : 99 * (n / 100) + k ≤ m) :
    cubicConvexDiffBlock n k ⊆ cubicConvexSet n m - cubicConvexSet n m := by
  intro x hx
  rcases mem_cubicConvexDiffBlock_iff.mp hx with ⟨i, hi1, hi2, rfl⟩
  rw [cubicConvexDiff_def]
  exact sub_mem_sub
    (mem_cubicConvexSet_iff.mpr ⟨i + k, by omega, by omega, rfl⟩)
    (mem_cubicConvexSet_iff.mpr ⟨i, hi1, by omega, rfl⟩)

end Construction

/-! ### Overlap Bracketing and Exclusive-Interval Counting -/

section OverlapAndExclusive

private lemma nat_cast_ninetyNine_mul_div {n : ℕ} (hdvd : 100 ∣ n) :
    ((99 * (n / 100) : ℕ) : ℝ) = (99 : ℝ) / 100 * (n : ℝ) := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [Nat.mul_div_right _ (by norm_num : 0 < 100)]; push_cast; ring

private lemma card_filter_Icc_le_of_le {L : ℕ} {X : ℝ} (hX : 0 ≤ X)
    {p : ℕ → Prop} [DecidablePred p]
    (hp : ∀ i ∈ Finset.Icc 1 L, p i → (i : ℝ) ≤ X) :
    (#{i ∈ Finset.Icc 1 L | p i} : ℝ) ≤ X := by
  have hsub : {i ∈ Finset.Icc 1 L | p i} ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro i hi
    rcases mem_filter.mp hi with ⟨hiIcc, hpi⟩
    exact mem_Icc.mpr ⟨(mem_Icc.mp hiIcc).1, Nat.le_floor (hp i hiIcc hpi)⟩
  have hcard : #{i ∈ Finset.Icc 1 L | p i} ≤ ⌊X⌋₊ := by
    calc
      #{i ∈ Finset.Icc 1 L | p i} ≤ #(Finset.Icc 1 ⌊X⌋₊) := card_le_card hsub
      _ = ⌊X⌋₊ := by rw [Nat.card_Icc]; omega
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hX)

private lemma le_card_filter_Icc_of_lt {L : ℕ} {X : ℝ} (hX : 1 ≤ X) (hXL : X ≤ (L : ℝ) + 1)
    {p : ℕ → Prop} [DecidablePred p]
    (hp : ∀ i ∈ Finset.Icc 1 L, (i : ℝ) < X → p i) :
    X - 1 ≤ (#{i ∈ Finset.Icc 1 L | p i} : ℝ) := by
  have hceil1 : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hsub : Finset.Icc 1 (⌈X⌉₊ - 1) ⊆ {i ∈ Finset.Icc 1 L | p i} := by
    intro i hi
    rcases mem_Icc.mp hi with ⟨h1, hi'⟩
    have hilt : (i : ℝ) < X := Nat.lt_ceil.mp (by omega)
    have hiL : i ≤ L := by
      have : (i : ℝ) < (L : ℝ) + 1 := hilt.trans_le hXL
      have : i < L + 1 := by exact_mod_cast this
      omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, hiL⟩, hp i (mem_Icc.mpr ⟨h1, hiL⟩) hilt⟩
  have hcard : ⌈X⌉₊ - 1 ≤ #{i ∈ Finset.Icc 1 L | p i} := by
    calc
      ⌈X⌉₊ - 1 = #(Finset.Icc 1 (⌈X⌉₊ - 1)) := by rw [Nat.card_Icc]; omega
      _ ≤ #{i ∈ Finset.Icc 1 L | p i} := card_le_card hsub
  have hreal : (⌈X⌉₊ : ℝ) - 1 ≤ (#{i ∈ Finset.Icc 1 L | p i} : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_sub hceil1]
    exact Nat.cast_le.mpr hcard
  linarith [Nat.le_ceil X]

private lemma c2_cubic_term_le {n : ℕ} {x y : ℝ} (hn : (0 : ℝ) < (n : ℝ))
    (hx0 : 0 ≤ x) (hxn : x ≤ (n : ℝ)) (hy0 : 0 ≤ y) (hyn : 100 * y ≤ (n : ℝ)) :
    (1 / (n : ℝ) ^ 5) * (3 * x ^ 2 * y + 3 * x * y ^ 2) ≤ 1 / (n : ℝ) ^ 2 := by
  have hy_div : y ≤ (n : ℝ) / 100 := by linarith
  have h1 : x ^ 2 * y ≤ (n : ℝ) ^ 3 / 100 := calc
    x ^ 2 * y ≤ (n : ℝ) ^ 2 * ((n : ℝ) / 100) :=
      mul_le_mul (pow_le_pow_left₀ hx0 hxn 2) hy_div hy0 (sq_nonneg _)
    _ = (n : ℝ) ^ 3 / 100 := by ring
  have h2 : x * y ^ 2 ≤ (n : ℝ) ^ 3 / 10000 := calc
    x * y ^ 2 ≤ (n : ℝ) * ((n : ℝ) / 100) ^ 2 :=
      mul_le_mul hxn (pow_le_pow_left₀ hy0 hy_div 2) (sq_nonneg _) hn.le
    _ = (n : ℝ) ^ 3 / 10000 := by ring
  have hpoly : 3 * x ^ 2 * y + 3 * x * y ^ 2 ≤ (n : ℝ) ^ 3 := by
    linarith [pow_pos hn 3]
  calc
    (1 / (n : ℝ) ^ 5) * (3 * x ^ 2 * y + 3 * x * y ^ 2)
      ≤ (1 / (n : ℝ) ^ 5) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = 1 / (n : ℝ) ^ 2 := by field_simp [hn.ne']

private lemma cubicConvexDiff_overlap_lower {n k : ℕ} (hdvd : 100 ∣ n) (hn : 2000 ≤ n)
    (hk₁ : 9 * n ≤ 1000 * k) :
    let L := 99 * (n / 100)
    let c₁ : ℝ := 75 / (n : ℝ) ^ 2
    ((198 : ℝ) / 100 * (n : ℝ) * c₁ * (k : ℝ) - 8 * c₁ * (k : ℝ) - 1 - 3 * c₁) /
        (2 * c₁ * (k : ℝ)) ≤
      (#{i ∈ Finset.Icc 1 L | cubicConvexDiff n (k + 1) 1 ≤ cubicConvexDiff n k i} : ℝ) := by
  intro L c₁
  have hnR : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hk_pos_nat : 1 ≤ k := by omega
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hc1_pos : (0 : ℝ) < c₁ := by dsimp only [c₁]; positivity
  have hc2_nonneg : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 5 := by positivity
  have hL : (L : ℝ) = (99 : ℝ) / 100 * (n : ℝ) := nat_cast_ninetyNine_mul_div hdvd
  let X : ℝ := (1 + c₁ * (4 * (k : ℝ) + 3)) / (2 * c₁ * (k : ℝ))
  have hX_nonneg : 0 ≤ X := by dsimp only [X]; positivity
  let B := {i ∈ Finset.Icc 1 L | cubicConvexDiff n k i < cubicConvexDiff n (k + 1) 1}
  let B₃ := {i ∈ Finset.Icc 1 L | 3 ≤ i ∧ cubicConvexDiff n k i < cubicConvexDiff n (k + 1) 1}
  have hB_sub : B ⊆ ({1, 2} : Finset ℕ) ∪ B₃ := by
    intro i hi
    rcases mem_filter.mp hi with ⟨hiIcc, hlt⟩
    by_cases hi3 : 3 ≤ i
    · exact mem_union_right _ (mem_filter.mpr ⟨hiIcc, hi3, hlt⟩)
    · have hi1 := (mem_Icc.mp hiIcc).1
      exact mem_union_left _ (by simp only [mem_insert, mem_singleton]; omega)
  have hB₃_le : (#B₃ : ℝ) ≤ X := by
    refine card_filter_Icc_le_of_le hX_nonneg fun i _ ⟨hi3, hlt⟩ ↦ ?_
    have hi3R : (3 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi3
    have hlt' :
        2 * c₁ * (k : ℝ) * (i : ℝ) +
          (1 / (n : ℝ) ^ 5) * (3 * (i : ℝ) ^ 2 * (k : ℝ) + 3 * (i : ℝ) * (k : ℝ) ^ 2) <
        1 + c₁ * (4 * (k : ℝ) + 3) +
          (1 / (n : ℝ) ^ 5) * (6 * (k : ℝ) ^ 2 + 12 * (k : ℝ) + 7) := by
      simp only [cubicConvexDiff_eq] at hlt; push_cast at hlt; dsimp only [c₁]; linarith
    have hc2_dom :
        6 * (k : ℝ) ^ 2 + 12 * (k : ℝ) + 7 ≤
          3 * (i : ℝ) ^ 2 * (k : ℝ) + 3 * (i : ℝ) * (k : ℝ) ^ 2 := by
      have hi2 : (9 : ℝ) ≤ (i : ℝ) ^ 2 := by nlinarith
      have h1 : 27 * (k : ℝ) ≤ 3 * (i : ℝ) ^ 2 * (k : ℝ) := by nlinarith
      have h2 : 9 * (k : ℝ) ^ 2 ≤ 3 * (i : ℝ) * (k : ℝ) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
      nlinarith
    have hlin : 2 * c₁ * (k : ℝ) * (i : ℝ) < 1 + c₁ * (4 * (k : ℝ) + 3) := by
      nlinarith [mul_le_mul_of_nonneg_left hc2_dom hc2_nonneg]
    exact (le_div_iff₀ (by positivity : 0 < 2 * c₁ * (k : ℝ))).mpr (by linarith)
  have hB_card : (#B : ℝ) ≤ 2 + X := by
    have hnat : #B ≤ 2 + #B₃ :=
      (card_le_card hB_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_le_two _))
    have hreal : (#B : ℝ) ≤ 2 + (#B₃ : ℝ) := by exact_mod_cast hnat
    linarith
  have hpart :
      #{i ∈ Finset.Icc 1 L | cubicConvexDiff n (k + 1) 1 ≤ cubicConvexDiff n k i} + #B = L := by
    have hdisj :
        Disjoint {i ∈ Finset.Icc 1 L | cubicConvexDiff n (k + 1) 1 ≤ cubicConvexDiff n k i} B :=
      disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.not_ge h1
    have hunion :
        {i ∈ Finset.Icc 1 L | cubicConvexDiff n (k + 1) 1 ≤ cubicConvexDiff n k i} ∪ B =
          Finset.Icc 1 L := by
      ext i; simp only [mem_union, mem_filter, B]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hi ↦ (le_or_gt _ _).elim (fun h ↦ Or.inl ⟨hi, h⟩) (fun h ↦ Or.inr ⟨hi, h⟩)⟩
    rw [← card_union_of_disjoint hdisj, hunion, Nat.card_Icc]; omega
  have hpartR :
      (#{i ∈ Finset.Icc 1 L | cubicConvexDiff n (k + 1) 1 ≤ cubicConvexDiff n k i} : ℝ) +
        (#B : ℝ) = (L : ℝ) := by exact_mod_cast hpart
  have heq :
      (L : ℝ) - (2 + X) =
        ((198 : ℝ) / 100 * (n : ℝ) * c₁ * (k : ℝ) - 8 * c₁ * (k : ℝ) - 1 - 3 * c₁) /
          (2 * c₁ * (k : ℝ)) := by
    rw [hL]; dsimp only [X]; field_simp [hc1_pos.ne', hk_pos.ne']; ring
  linarith

private lemma cubicConvexDiff_overlap_upper {n k : ℕ} (hdvd : 100 ∣ n) (hn : 2000 ≤ n)
    (hk₁ : 9 * n ≤ 1000 * (k + 1)) (hk₂ : 100 * k ≤ n) :
    let L := 99 * (n / 100)
    let c₁ : ℝ := 75 / (n : ℝ) ^ 2
    (#{i ∈ Finset.Icc 1 L | cubicConvexDiff n (k + 1) i ≤ cubicConvexDiff n k L} : ℝ) ≤
      (2 * c₁ * (k : ℝ) * ((L : ℝ) - 1) - 1) / (2 * c₁ * ((k : ℝ) + 1)) := by
  intro L c₁
  have hnR : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hk₁R : 9 * (n : ℝ) ≤ 1000 * ((k : ℝ) + 1) := by exact_mod_cast hk₁
  have hk₂R : 100 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk₂
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hc1_pos : (0 : ℝ) < c₁ := by dsimp only [c₁]; positivity
  have hL : (L : ℝ) = (99 : ℝ) / 100 * (n : ℝ) := nat_cast_ninetyNine_mul_div hdvd
  let X : ℝ := (2 * c₁ * (k : ℝ) * ((L : ℝ) - 1) - 1) / (2 * c₁ * ((k : ℝ) + 1))
  have hnum_nonneg : 0 ≤ 2 * c₁ * (k : ℝ) * ((L : ℝ) - 1) - 1 := by
    have hmul : 1 * (n : ℝ) ^ 2 ≤ 150 * (k : ℝ) * ((L : ℝ) - 1) := by nlinarith
    have hdiv : (1 : ℝ) ≤ 2 * c₁ * (k : ℝ) * ((L : ℝ) - 1) := by
      dsimp only [c₁]
      rw [show 2 * (75 / (n : ℝ) ^ 2) * (k : ℝ) * ((L : ℝ) - 1) =
        (150 * (k : ℝ) * ((L : ℝ) - 1)) / (n : ℝ) ^ 2 by ring]
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).mpr hmul
    linarith
  have hX_nonneg : 0 ≤ X := div_nonneg hnum_nonneg (by positivity)
  refine card_filter_Icc_le_of_le hX_nonneg fun i _ hle ↦ ?_
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hle' :
      1 + c₁ * (2 * ((k : ℝ) + 1) * (i : ℝ) + 2 * (k : ℝ) + 1) +
        (1 / (n : ℝ) ^ 5) *
          (3 * (i : ℝ) ^ 2 * ((k : ℝ) + 1) + 3 * (i : ℝ) * ((k : ℝ) + 1) ^ 2 +
            3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) ≤
      2 * c₁ * (k : ℝ) * (L : ℝ) +
        (1 / (n : ℝ) ^ 5) * (3 * (L : ℝ) ^ 2 * (k : ℝ) + 3 * (L : ℝ) * (k : ℝ) ^ 2) := by
    simp only [cubicConvexDiff_eq] at hle; push_cast at hle; dsimp only [c₁]; linarith
  have hdrop : (0 : ℝ) ≤ (1 / (n : ℝ) ^ 5) *
      (3 * (i : ℝ) ^ 2 * ((k : ℝ) + 1) + 3 * (i : ℝ) * ((k : ℝ) + 1) ^ 2 +
        3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) := by positivity
  have hc2_bound :
      (1 / (n : ℝ) ^ 5) * (3 * (L : ℝ) ^ 2 * (k : ℝ) + 3 * (L : ℝ) * (k : ℝ) ^ 2) ≤ c₁ :=
    (c2_cubic_term_le hn_pos (Nat.cast_nonneg L) (by linarith) hk0 hk₂R).trans
      (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  have hlin :
      2 * c₁ * ((k : ℝ) + 1) * (i : ℝ) ≤ 2 * c₁ * (k : ℝ) * ((L : ℝ) - 1) - 1 := by linarith
  exact (le_div_iff₀ (by positivity : 0 < 2 * c₁ * ((k : ℝ) + 1))).mpr (by linarith)

private lemma cubicConvexDiff_overlap_cmp {n k : ℕ} (hdvd : 100 ∣ n) (hn : 2000 ≤ n)
    (hk₁ : 9 * n ≤ 1000 * k) (hk₂ : 100 * k ≤ n) :
    let L := 99 * (n / 100)
    let c₁ : ℝ := 75 / (n : ℝ) ^ 2
    (2 * c₁ * (k : ℝ) * ((L : ℝ) - 1) - 1) / (2 * c₁ * ((k : ℝ) + 1)) + 2 ≤
      ((198 : ℝ) / 100 * (n : ℝ) * c₁ * (k : ℝ) - 8 * c₁ * (k : ℝ) - 1 - 3 * c₁) /
        (2 * c₁ * (k : ℝ)) := by
  intro L c₁
  have hnR : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hk₁R : 9 * (n : ℝ) ≤ 1000 * (k : ℝ) := by exact_mod_cast hk₁
  have hk₂R : 100 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk₂
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hc1_pos : (0 : ℝ) < c₁ := by dsimp only [c₁]; positivity
  have hL : (L : ℝ) = (99 : ℝ) / 100 * (n : ℝ) := nat_cast_ninetyNine_mul_div hdvd
  have hcomb :
      (2 * c₁ * (k : ℝ) * ((L : ℝ) - 1) - 1) / (2 * c₁ * ((k : ℝ) + 1)) + 2 =
        (4 * c₁ * ((k : ℝ) + 1) + 2 * c₁ * (k : ℝ) * ((L : ℝ) - 1) - 1) /
          (2 * c₁ * ((k : ℝ) + 1)) := by
    field_simp [hc1_pos.ne', (by linarith : (k : ℝ) + 1 ≠ 0)]; ring
  rw [hcomb, div_le_div_iff₀ (by positivity) (by positivity)]
  have hcore :
      10 * c₁ * (k : ℝ) ^ 2 + 15 * c₁ * (k : ℝ) + 3 * c₁ + 1 ≤
        (198 : ℝ) / 100 * (n : ℝ) * c₁ * (k : ℝ) := by
    have hpoly :
        750 * (k : ℝ) ^ 2 + 1125 * (k : ℝ) + 225 + (n : ℝ) ^ 2 ≤
          (198 : ℝ) / 100 * 75 * (n : ℝ) * (k : ℝ) := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hpoly (sq_nonneg (n : ℝ))
    have hlhs :
        (750 * (k : ℝ) ^ 2 + 1125 * (k : ℝ) + 225 + (n : ℝ) ^ 2) / (n : ℝ) ^ 2 =
          10 * c₁ * (k : ℝ) ^ 2 + 15 * c₁ * (k : ℝ) + 3 * c₁ + 1 := by
      dsimp only [c₁]; field_simp [hn_pos.ne']; ring
    have hrhs :
        ((198 : ℝ) / 100 * 75 * (n : ℝ) * (k : ℝ)) / (n : ℝ) ^ 2 =
          (198 : ℝ) / 100 * (n : ℝ) * c₁ * (k : ℝ) := by
      dsimp only [c₁]; field_simp [hn_pos.ne']
    linarith
  have hdiff :
      ((198 : ℝ) / 100 * (n : ℝ) * c₁ * (k : ℝ) - 8 * c₁ * (k : ℝ) - 1 - 3 * c₁) *
          (2 * c₁ * ((k : ℝ) + 1)) -
        (4 * c₁ * ((k : ℝ) + 1) + 2 * c₁ * (k : ℝ) * ((L : ℝ) - 1) - 1) *
          (2 * c₁ * (k : ℝ)) =
      2 * c₁ * ((198 : ℝ) / 100 * (n : ℝ) * c₁ * (k : ℝ) -
        (10 * c₁ * (k : ℝ) ^ 2 + 15 * c₁ * (k : ℝ) + 3 * c₁ + 1)) := by
    rw [hL]; ring
  nlinarith

/-- Overlap bracketing for consecutive cubic difference blocks: when `100 ∣ n`, `2000 ≤ n`, and
`0.009 n ≤ k ≤ 0.01 n`, there exist adjacent elements `d_j^{(k)} < d_{j+1}^{(k)}` of
`cubicConvexDiffBlock n k` bracketed by adjacent elements `d_i^{(k+1)} < d_{i+1}^{(k+1)}` of
`cubicConvexDiffBlock n (k + 1)`. -/
theorem cubicConvex_exists_overlap_bracket {n k : ℕ} (hdvd : 100 ∣ n) (hn : 2000 ≤ n)
    (hk₁ : 9 * n ≤ 1000 * k) (hk₂ : 100 * k ≤ n) :
    ∃ i j : ℕ,
      1 ≤ i ∧ i + 1 ≤ 99 * (n / 100) ∧
      1 ≤ j ∧ j + 1 ≤ 99 * (n / 100) ∧
      cubicConvexDiff n (k + 1) i ≤ cubicConvexDiff n k j ∧
      cubicConvexDiff n k j < cubicConvexDiff n k (j + 1) ∧
      cubicConvexDiff n k (j + 1) ≤ cubicConvexDiff n (k + 1) (i + 1) := by
  let L := 99 * (n / 100)
  have hn_pos_nat : 0 < n := by omega
  have hk_pos_nat : 0 < k := by omega
  let S₁ := {i ∈ Finset.Icc 1 L | cubicConvexDiff n (k + 1) 1 ≤ cubicConvexDiff n k i}
  let S₂ := {i ∈ Finset.Icc 1 L | cubicConvexDiff n (k + 1) i ≤ cubicConvexDiff n k L}
  have hlow := cubicConvexDiff_overlap_lower hdvd hn hk₁
  have hup := cubicConvexDiff_overlap_upper hdvd hn (by omega) hk₂
  have hcmp := cubicConvexDiff_overlap_cmp hdvd hn hk₁ hk₂
  have hcard_real : (#S₂ : ℝ) + 2 ≤ (#S₁ : ℝ) := by dsimp only [S₁, S₂]; linarith
  have hcard : #S₂ + 2 ≤ #S₁ := by exact_mod_cast hcard_real
  have hS₁_ne : S₁.Nonempty := card_pos.mp (by omega)
  obtain ⟨j₀, hj₀⟩ := hS₁_ne
  have hmono_k : StrictMono (cubicConvexDiff n k) :=
    cubicConvexDiff_strictMono hn_pos_nat hk_pos_nat
  have hmono_k1 : StrictMono (cubicConvexDiff n (k + 1)) :=
    cubicConvexDiff_strictMono hn_pos_nat (Nat.succ_pos k)
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have h1_mem_S₂ : 1 ∈ S₂ := by
    rcases mem_filter.mp hj₀ with ⟨hj₀Icc, hj₀le⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hL_pos⟩, ?_⟩
    exact hj₀le.trans (hmono_k.monotone (mem_Icc.mp hj₀Icc).2)
  have hS₂_ne : S₂.Nonempty := ⟨1, h1_mem_S₂⟩
  let r := S₂.max' hS₂_ne
  have hS₂_eq : S₂ = Finset.Icc 1 r := by
    ext i; simp only [mem_Icc]
    refine ⟨fun hi ↦ ⟨(mem_Icc.mp (mem_filter.mp hi).1).1, le_max' S₂ i hi⟩, fun ⟨h1, hir⟩ ↦ ?_⟩
    have hr_mem := mem_filter.mp (max'_mem S₂ hS₂_ne)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, hir.trans (mem_Icc.mp hr_mem.1).2⟩,
      (hmono_k1.monotone hir).trans hr_mem.2⟩
  have hr_lt_L : r < L := by
    have hr_le : r ≤ L := (mem_Icc.mp (mem_filter.mp (max'_mem S₂ hS₂_ne)).1).2
    by_contra hge
    have hL_in : L ∈ S₂ := (show r = L by omega) ▸ max'_mem S₂ hS₂_ne
    exact (cubicConvexDiff_strictMono_k n L (Nat.lt_succ_self k)).not_ge (mem_filter.mp hL_in).2
  have hnext_gt : cubicConvexDiff n k L < cubicConvexDiff n (k + 1) (r + 1) := by
    by_contra hle; push Not at hle
    have := le_max' S₂ (r + 1) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩); omega
  let f : ℕ → ℕ := fun j ↦
    if h : ({i ∈ Finset.Icc 1 r | cubicConvexDiff n (k + 1) i ≤ cubicConvexDiff n k j}).Nonempty
    then ({i ∈ Finset.Icc 1 r | cubicConvexDiff n (k + 1) i ≤ cubicConvexDiff n k j}).max' h
    else 1
  have hf_props : ∀ j ∈ S₁, f j ∈ Finset.Icc 1 r ∧
      cubicConvexDiff n (k + 1) (f j) ≤ cubicConvexDiff n k j ∧
      cubicConvexDiff n k j < cubicConvexDiff n (k + 1) (f j + 1) := by
    intro j hj
    rcases mem_filter.mp hj with ⟨hjIcc, hjle⟩
    have hr1 : 1 ≤ r := le_max' S₂ 1 h1_mem_S₂
    have hne : ({i ∈ Finset.Icc 1 r |
        cubicConvexDiff n (k + 1) i ≤ cubicConvexDiff n k j}).Nonempty :=
      ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hr1⟩, hjle⟩⟩
    have hfj_eq : f j = ({i ∈ Finset.Icc 1 r |
        cubicConvexDiff n (k + 1) i ≤ cubicConvexDiff n k j}).max' hne := by
      dsimp only [f]
      exact dite_eq_left hne
    have hfj_mem := mem_filter.mp (hfj_eq ▸ max'_mem _ hne)
    refine ⟨hfj_mem.1, hfj_mem.2, ?_⟩
    by_cases hlt : f j < r
    · by_contra hge; push Not at hge
      have hsucc_mem : f j + 1 ∈ {i ∈ Finset.Icc 1 r |
          cubicConvexDiff n (k + 1) i ≤ cubicConvexDiff n k j} :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩
      have := le_max' _ (f j + 1) hsucc_mem
      omega
    · have hfeq : f j = r := by have := (mem_Icc.mp hfj_mem.1).2; omega
      rw [hfeq]
      exact (hmono_k.monotone (mem_Icc.mp hjIcc).2).trans_lt hnext_gt
  have hmaps : ∀ j ∈ S₁, f j ∈ Finset.Icc 1 r := fun j hj ↦ (hf_props j hj).1
  have hlt_card : #(Finset.Icc 1 r) < #S₁ := by rw [← hS₂_eq]; omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hne, hfeq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt_card hmaps
  have build : ∀ a b : ℕ, a ∈ S₁ → b ∈ S₁ → a < b → f a = f b →
      ∃ i j : ℕ,
        1 ≤ i ∧ i + 1 ≤ L ∧ 1 ≤ j ∧ j + 1 ≤ L ∧
        cubicConvexDiff n (k + 1) i ≤ cubicConvexDiff n k j ∧
        cubicConvexDiff n k j < cubicConvexDiff n k (j + 1) ∧
        cubicConvexDiff n k (j + 1) ≤ cubicConvexDiff n (k + 1) (i + 1) := by
    intro a b ha hb hab hfab
    have hpa := hf_props a ha
    have hpb := hf_props b hb
    rw [← hfab] at hpb
    refine ⟨f a, a, (mem_Icc.mp hpa.1).1, by have := (mem_Icc.mp hpa.1).2; omega,
      (mem_Icc.mp (mem_filter.mp ha).1).1, by have := (mem_Icc.mp (mem_filter.mp hb).1).2; omega,
      hpa.2.1, hmono_k (Nat.lt_succ_self a), ?_⟩
    exact ((hmono_k.monotone (by omega : a + 1 ≤ b)).trans_lt hpb.2.2).le
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact build j₁ j₂ hj₁ hj₂ hlt hfeq
  · exact build j₂ j₁ hj₂ hj₁ hgt hfeq.symm

/-- Linear lower bound on the exclusive region of each cubic difference block: when `100 ∣ n`,
`2000 ≤ n`, and `0.009 n ≤ k ≤ 0.01 n`, at least `(151 / 540) n` elements of
`cubicConvexDiffBlock n k` lie strictly between the maximum of `cubicConvexDiffBlock n (k - 1)`
and the minimum of `cubicConvexDiffBlock n (k + 1)`. -/
theorem cubicConvex_card_exclusive_ge {n k : ℕ} (hdvd : 100 ∣ n) (hn : 2000 ≤ n)
    (hk₁ : 9 * n ≤ 1000 * k) (hk₂ : 100 * k ≤ n) :
    (151 : ℝ) / 540 * (n : ℝ) ≤
      (#{x ∈ cubicConvexDiffBlock n k |
        cubicConvexDiff n (k - 1) (99 * (n / 100)) < x ∧ x < cubicConvexDiff n (k + 1) 1} : ℝ) := by
  let L := 99 * (n / 100)
  let c₁ : ℝ := 75 / (n : ℝ) ^ 2
  have hn_pos_nat : 0 < n := by omega
  have hk_pos_nat : 1 ≤ k := by omega
  have hnR : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hk₁R : 9 * (n : ℝ) ≤ 1000 * (k : ℝ) := by exact_mod_cast hk₁
  have hk₂R : 100 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk₂
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hc1_pos : (0 : ℝ) < c₁ := by dsimp only [c₁]; positivity
  have hL : (L : ℝ) = (99 : ℝ) / 100 * (n : ℝ) := nat_cast_ninetyNine_mul_div hdvd
  let I_exc := {i ∈ Finset.Icc 1 L |
    cubicConvexDiff n (k - 1) L < cubicConvexDiff n k i ∧
      cubicConvexDiff n k i < cubicConvexDiff n (k + 1) 1}
  have himg :
      {x ∈ cubicConvexDiffBlock n k |
        cubicConvexDiff n (k - 1) L < x ∧ x < cubicConvexDiff n (k + 1) 1} =
      I_exc.image (cubicConvexDiff n k) := by
    ext x
    simp only [mem_filter, mem_cubicConvexDiffBlock_iff, mem_image, mem_Icc, I_exc]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, hi1, hi2, rfl⟩, h1, h2⟩; exact ⟨i, ⟨⟨hi1, hi2⟩, h1, h2⟩, rfl⟩
    · rintro ⟨i, ⟨⟨hi1, hi2⟩, h1, h2⟩, rfl⟩; exact ⟨⟨i, hi1, hi2, rfl⟩, h1, h2⟩
  have hcard_eq :
      #{x ∈ cubicConvexDiffBlock n k |
        cubicConvexDiff n (k - 1) L < x ∧ x < cubicConvexDiff n (k + 1) 1} = #I_exc := by
    rw [himg,
      card_image_of_injective _ (cubicConvexDiff_strictMono hn_pos_nat hk_pos_nat).injective]
  rw [hcard_eq]
  let E₁ := {i ∈ Finset.Icc 1 L | cubicConvexDiff n k i < cubicConvexDiff n (k + 1) 1}
  let E₂ := {i ∈ Finset.Icc 1 L | cubicConvexDiff n k i ≤ cubicConvexDiff n (k - 1) L}
  have hE₁_sub : E₁ ⊆ I_exc ∪ E₂ := by
    intro i hi
    rcases mem_filter.mp hi with ⟨hiIcc, hlt⟩
    by_cases hle : cubicConvexDiff n k i ≤ cubicConvexDiff n (k - 1) L
    · exact mem_union_right _ (mem_filter.mpr ⟨hiIcc, hle⟩)
    · push Not at hle
      exact mem_union_left _ (mem_filter.mpr ⟨hiIcc, hle, hlt⟩)
  have hsub_card : (#E₁ : ℝ) - (#E₂ : ℝ) ≤ (#I_exc : ℝ) := by
    have hnat : #E₁ ≤ #I_exc + #E₂ := (card_le_card hE₁_sub).trans (card_union_le _ _)
    have hreal : (#E₁ : ℝ) ≤ (#I_exc : ℝ) + (#E₂ : ℝ) := by exact_mod_cast hnat
    linarith
  have hE₂_le : (#E₂ : ℝ) ≤ (10 : ℝ) / 27 * (n : ℝ) := by
    have hup := cubicConvexDiff_overlap_upper (n := n) (k := k - 1) hdvd hn (by omega) (by omega)
    rw [show k - 1 + 1 = k by omega] at hup
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk_pos_nat, Nat.cast_one]
    have hstep :
        (2 * c₁ * ((k - 1 : ℕ) : ℝ) * ((L : ℝ) - 1) - 1) / (2 * c₁ * (((k - 1 : ℕ) : ℝ) + 1)) ≤
          (10 : ℝ) / 27 * (n : ℝ) := by
      rw [hkm1, show (k : ℝ) - 1 + 1 = (k : ℝ) by ring]
      rw [div_le_iff₀ (by positivity : 0 < 2 * c₁ * (k : ℝ))]
      have hnum : 2 * c₁ * ((k : ℝ) - 1) * ((L : ℝ) - 1) - 1 ≤ (1 : ℝ) / 2 := by
        have hpoly : 150 * ((k : ℝ) - 1) * ((L : ℝ) - 1) ≤ (3 : ℝ) / 2 * (n : ℝ) ^ 2 := by
          nlinarith
        have hdiv : (150 * ((k : ℝ) - 1) * ((L : ℝ) - 1)) / (n : ℝ) ^ 2 ≤ (3 : ℝ) / 2 :=
          (div_le_iff₀ (by positivity)).mpr hpoly
        have heq : 2 * c₁ * ((k : ℝ) - 1) * ((L : ℝ) - 1) =
            (150 * ((k : ℝ) - 1) * ((L : ℝ) - 1)) / (n : ℝ) ^ 2 := by
          dsimp only [c₁]; ring
        linarith
      have hden : (1 : ℝ) / 2 ≤ (10 : ℝ) / 27 * (n : ℝ) * (2 * c₁ * (k : ℝ)) := by
        have heq : (10 : ℝ) / 27 * (n : ℝ) * (2 * c₁ * (k : ℝ)) =
            (500 * (k : ℝ)) / (9 * (n : ℝ)) := by
          dsimp only [c₁]; field_simp [hn_pos.ne']; ring
        rw [heq, le_div_iff₀ (by positivity)]
        linarith
      linarith
    exact hup.trans hstep
  have hE₁_ge : (13 : ℝ) / 20 * (n : ℝ) ≤ (#E₁ : ℝ) := by
    let X : ℝ := ((99 : ℝ) / 100) / (2 * c₁ * (k : ℝ))
    have hX_ge : (66 : ℝ) / 100 * (n : ℝ) ≤ X := by
      dsimp only [X]
      rw [le_div_iff₀ (by positivity : 0 < 2 * c₁ * (k : ℝ))]
      have heq : (66 : ℝ) / 100 * (n : ℝ) * (2 * c₁ * (k : ℝ)) =
          (99 * (k : ℝ)) / (n : ℝ) := by
        dsimp only [c₁]; field_simp [hn_pos.ne']; ring
      rw [heq, div_le_iff₀ hn_pos]
      linarith
    have hX_le : X ≤ (11 : ℝ) / 15 * (n : ℝ) := by
      dsimp only [X]
      rw [div_le_iff₀ (by positivity : 0 < 2 * c₁ * (k : ℝ))]
      have heq : (11 : ℝ) / 15 * (n : ℝ) * (2 * c₁ * (k : ℝ)) =
          (110 * (k : ℝ)) / (n : ℝ) := by
        dsimp only [c₁]; field_simp [hn_pos.ne']; ring
      rw [heq, le_div_iff₀ hn_pos]
      linarith
    have hX_1 : 1 ≤ X := by linarith
    have hX_L : X ≤ (L : ℝ) + 1 := by linarith
    have hlow : X - 1 ≤ (#E₁ : ℝ) := by
      refine le_card_filter_Icc_of_lt hX_1 hX_L fun i hi hilt ↦ ?_
      have hiR_le : (i : ℝ) ≤ (L : ℝ) := by exact_mod_cast (mem_Icc.mp hi).2
      have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      have hlin : 2 * c₁ * (k : ℝ) * (i : ℝ) < (99 : ℝ) / 100 := by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * c₁ * (k : ℝ))).mp hilt; linarith
      have hc2_small :
          (1 / (n : ℝ) ^ 5) * (3 * (i : ℝ) ^ 2 * (k : ℝ) + 3 * (i : ℝ) * (k : ℝ) ^ 2) ≤
            (1 : ℝ) / 100 :=
        (c2_cubic_term_le hn_pos hi0 (by linarith only [hiR_le, hL, hn_pos]) hk_pos.le hk₂R).trans
          (one_div_le_one_div_of_le (by norm_num)
            (by nlinarith only [hnR] : (100 : ℝ) ≤ (n : ℝ) ^ 2))
      have hpos_extra :
          (0 : ℝ) ≤ c₁ * (4 * (k : ℝ) + 3) +
            (1 / (n : ℝ) ^ 5) * (6 * (k : ℝ) ^ 2 + 12 * (k : ℝ) + 7) := by positivity
      simp only [cubicConvexDiff_eq]; push_cast; dsimp only [c₁] at hlin hpos_extra; linarith
    linarith
  linarith

end OverlapAndExclusive

/-! ### Inductive Gluing and Proof of the Main Existence Theorem -/

section MainTheorem

/-- Exclusive subblock of `cubicConvexDiffBlock n k` lying strictly between block `k - 1` and
block `k + 1`. -/
private noncomputable def cubicExclusiveBlock (n k : ℕ) : Finset ℝ :=
  {x ∈ cubicConvexDiffBlock n k |
    cubicConvexDiff n (k - 1) (99 * (n / 100)) < x ∧ x < cubicConvexDiff n (k + 1) 1}

private lemma pairwiseDisjoint_cubicExclusiveBlock (n m : ℕ) :
    ((Finset.Icc (9 * m) (10 * m) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (cubicExclusiveBlock n) := by
  intro k₁ _ k₂ _ hne
  refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have aux : ∀ a b : ℕ, a < b → x ∈ cubicExclusiveBlock n a → x ∈ cubicExclusiveBlock n b →
      False := by
    intro a b hab hxa hxb
    have hxa_lt : x < cubicConvexDiff n (a + 1) 1 := (mem_filter.mp hxa).2.2
    rcases mem_cubicConvexDiffBlock_iff.mp (mem_filter.mp hxb).1 with ⟨i, hi1, _, rfl⟩
    have h1 : cubicConvexDiff n (a + 1) 1 ≤ cubicConvexDiff n b 1 :=
      (cubicConvexDiff_strictMono_k n 1).monotone (by omega)
    have h2 : cubicConvexDiff n b 1 ≤ cubicConvexDiff n b i := by
      rcases eq_or_lt_of_le (Nat.zero_le b) with hb0 | hbpos
      · subst hb0; simp [cubicConvexDiff_def]
      · rcases eq_or_lt_of_le (Nat.zero_le n) with hn0 | hnpos
        · subst hn0; simp only [cubicConvexDiff_eq]; norm_num
        · exact (cubicConvexDiff_strictMono hnpos hbpos).monotone hi1
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux k₁ k₂ hlt hx₁ hx₂
  · exact aux k₂ k₁ hgt hx₂ hx₁

private lemma exists_cubicConvex_glued_prefix {m : ℕ} (hm : 2 ≤ m) :
    let n := 1000 * m
    let L := 99 * (n / 100)
    ∀ t ≤ m,
      ∃ S : Finset ℝ,
        S.IsAddConvex ∧
        S ⊆ cubicConvexSet n n - cubicConvexSet n n ∧
        (∀ y : ℝ, cubicConvexDiff n (9 * m + t - 1) L < y →
          (y ∈ S ↔ y ∈ cubicConvexDiffBlock n (9 * m + t))) ∧
        (∀ s ≤ t, cubicExclusiveBlock n (9 * m + s) ⊆ S) := by
  intro n L t
  have hdvd : 100 ∣ n := ⟨10 * m, by dsimp only [n]; ring⟩
  have hn2000 : 2000 ≤ n := by dsimp only [n]; omega
  have hn_pos : 0 < n := by omega
  induction t with
  | zero =>
    intro _
    refine ⟨cubicConvexDiffBlock n (9 * m),
      isAddConvex_cubicConvexDiffBlock hn_pos (by omega),
      cubicConvexDiffBlock_subset_sub (by dsimp only [n]; omega),
      fun _ _ ↦ by simp, fun s hs ↦ ?_⟩
    have hs0 : s = 0 := by omega
    subst hs0; exact filter_subset _ _
  | succ t ih =>
    intro htm
    obtain ⟨S, hSconv, hSsub, hSagree, hSexcl⟩ := ih (by omega)
    let k := 9 * m + t
    have hk_pos : 0 < k := by dsimp only [k]; omega
    have hk1_pos : 0 < k + 1 := Nat.succ_pos k
    have hk₁ : 9 * n ≤ 1000 * k := by dsimp only [n, k]; omega
    have hk₂ : 100 * k ≤ n := by dsimp only [n, k]; omega
    obtain ⟨i, j, hi1, hiL, hj1, hjL, hbi_aj, haj_lt, haj1_bi1⟩ :=
      cubicConvex_exists_overlap_bracket hdvd hn2000 hk₁ hk₂
    have hexc_ne : (cubicExclusiveBlock n k).Nonempty := by
      have hge := cubicConvex_card_exclusive_ge hdvd hn2000 hk₁ hk₂
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      exact card_pos.mp (by exact_mod_cast (by dsimp only [cubicExclusiveBlock]; linarith :
        (0 : ℝ) < (#(cubicExclusiveBlock n k) : ℝ)))
    obtain ⟨z, hz⟩ := hexc_ne
    have hz_bounds := (mem_filter.mp hz).2
    have hmono_k : StrictMono (cubicConvexDiff n k) := cubicConvexDiff_strictMono hn_pos hk_pos
    have hmono_k1 : StrictMono (cubicConvexDiff n (k + 1)) :=
      cubicConvexDiff_strictMono hn_pos hk1_pos
    have hgt_prev : cubicConvexDiff n (k - 1) L < cubicConvexDiff n k j :=
      hz_bounds.1.trans (hz_bounds.2.trans_le ((hmono_k1.monotone hi1).trans hbi_aj))
    have haj_mem_S : cubicConvexDiff n k j ∈ S :=
      (hSagree _ hgt_prev).mpr (mem_cubicConvexDiffBlock_iff.mpr ⟨j, hj1, by omega, rfl⟩)
    have haj1_mem_S : cubicConvexDiff n k (j + 1) ∈ S :=
      (hSagree _ (hgt_prev.trans haj_lt)).mpr
        (mem_cubicConvexDiffBlock_iff.mpr ⟨j + 1, by omega, hjL, rfl⟩)
    have hbi_mem : cubicConvexDiff n (k + 1) i ∈ cubicConvexDiffBlock n (k + 1) :=
      mem_cubicConvexDiffBlock_iff.mpr ⟨i, hi1, by omega, rfl⟩
    have hbi1_mem : cubicConvexDiff n (k + 1) (i + 1) ∈ cubicConvexDiffBlock n (k + 1) :=
      mem_cubicConvexDiffBlock_iff.mpr ⟨i + 1, by omega, hiL, rfl⟩
    have ha_adj : ∀ x ∈ S, ¬ (cubicConvexDiff n k j < x ∧ x < cubicConvexDiff n k (j + 1)) := by
      intro x hx ⟨hx1, hx2⟩
      rcases mem_cubicConvexDiffBlock_iff.mp ((hSagree x (hgt_prev.trans hx1)).mp hx) with
        ⟨r, _, _, rfl⟩
      have := hmono_k.lt_iff_lt.mp hx1; have := hmono_k.lt_iff_lt.mp hx2; omega
    have hb_adj : ∀ y ∈ cubicConvexDiffBlock n (k + 1),
        ¬ (cubicConvexDiff n (k + 1) i < y ∧ y < cubicConvexDiff n (k + 1) (i + 1)) := by
      intro y hy ⟨hy1, hy2⟩
      rcases mem_cubicConvexDiffBlock_iff.mp hy with ⟨r, _, _, rfl⟩
      have := hmono_k1.lt_iff_lt.mp hy1; have := hmono_k1.lt_iff_lt.mp hy2; omega
    let S' := {x ∈ S | x ≤ cubicConvexDiff n k j} ∪
      {y ∈ cubicConvexDiffBlock n (k + 1) | cubicConvexDiff n (k + 1) (i + 1) ≤ y}
    have hS'conv : S'.IsAddConvex :=
      IsAddConvex.glue_of_adjacent_bracket hSconv (isAddConvex_cubicConvexDiffBlock hn_pos hk1_pos)
        haj_mem_S haj1_mem_S hbi_mem hbi1_mem haj_lt (hmono_k1 (Nat.lt_succ_self i))
        ha_adj hb_adj hbi_aj haj1_bi1
    have hS'sub : S' ⊆ cubicConvexSet n n - cubicConvexSet n n :=
      union_subset ((filter_subset _ _).trans hSsub)
        ((filter_subset _ _).trans
          (cubicConvexDiffBlock_subset_sub (by dsimp only [n, k]; omega)))
    have hS'agree : ∀ y : ℝ, cubicConvexDiff n (9 * m + (t + 1) - 1) L < y →
        (y ∈ S' ↔ y ∈ cubicConvexDiffBlock n (9 * m + (t + 1))) := by
      intro y hy
      rw [show 9 * m + (t + 1) - 1 = k by dsimp only [k]; omega] at hy
      rw [show 9 * m + (t + 1) = k + 1 by dsimp only [k]; omega]
      refine ⟨fun hyS' ↦ ?_, fun hyD ↦ ?_⟩
      · rcases mem_union.mp hyS' with hy1 | hy2
        · have hyle := (mem_filter.mp hy1).2
          have hltL : cubicConvexDiff n k j < cubicConvexDiff n k L := hmono_k (by omega)
          linarith
        · exact (mem_filter.mp hy2).1
      · rcases mem_cubicConvexDiffBlock_iff.mp hyD with ⟨r, hr1, hr2, rfl⟩
        have hir : i < r := hmono_k1.lt_iff_lt.mp
          ((hbi_aj.trans_lt (hmono_k (by omega : j < L))).trans hy)
        exact mem_union_right _
          (mem_filter.mpr ⟨mem_cubicConvexDiffBlock_iff.mpr ⟨r, hr1, hr2, rfl⟩,
            hmono_k1.monotone (by omega)⟩)
    refine ⟨S', hS'conv, hS'sub, hS'agree, fun s hs x hx ↦ ?_⟩
    by_cases hst : s ≤ t
    · have hx_lt : x < cubicConvexDiff n (9 * m + s + 1) 1 := (mem_filter.mp hx).2.2
      have hle_k1 : cubicConvexDiff n (9 * m + s + 1) 1 ≤ cubicConvexDiff n (k + 1) 1 :=
        (cubicConvexDiff_strictMono_k n 1).monotone (by dsimp only [k]; omega)
      have hle_aj : cubicConvexDiff n (k + 1) 1 ≤ cubicConvexDiff n k j :=
        (hmono_k1.monotone hi1).trans hbi_aj
      exact mem_union_left _
        (mem_filter.mpr ⟨hSexcl s hst hx, (hx_lt.trans_le (hle_k1.trans hle_aj)).le⟩)
    · have hseq : s = t + 1 := by omega
      subst hseq
      exact (hS'agree x (mem_filter.mp hx).2.1).mpr (mem_filter.mp hx).1

/-- Inductive gluing of the cubic difference blocks `D_k` for `9 m ≤ k ≤ 10 m` (with `m ≥ 2` and
`n = 1000 m`), yielding an additively convex subset of `A - A` of size at least
`(151 / 540000) (1000 m)^2`. -/
theorem exists_cubicConvex_sub_large_addConvex {m : ℕ} (hm : 2 ≤ m) :
    ∃ S ⊆ cubicConvexSet (1000 * m) (1000 * m) - cubicConvexSet (1000 * m) (1000 * m),
      S.IsAddConvex ∧ (151 : ℝ) / 540000 * ((1000 * m : ℕ) : ℝ) ^ 2 ≤ (#S : ℝ) := by
  let n := 1000 * m
  have hdvd : 100 ∣ n := ⟨10 * m, by dsimp only [n]; ring⟩
  have hn2000 : 2000 ≤ n := by dsimp only [n]; omega
  obtain ⟨S, hSconv, hSsub, _, hSexcl⟩ := exists_cubicConvex_glued_prefix hm m le_rfl
  refine ⟨S, hSsub, hSconv, ?_⟩
  have hbi_sub : (Finset.Icc (9 * m) (10 * m)).biUnion (cubicExclusiveBlock n) ⊆ S := by
    refine biUnion_subset.mpr fun k hk ↦ ?_
    rcases mem_Icc.mp hk with ⟨hk1, hk2⟩
    rw [← show 9 * m + (k - 9 * m) = k by omega]
    exact hSexcl (k - 9 * m) (by omega)
  have hcard_sum :
      ∑ k ∈ Finset.Icc (9 * m) (10 * m), #(cubicExclusiveBlock n k) ≤ #S := by
    rw [← card_biUnion (pairwiseDisjoint_cubicExclusiveBlock n m)]
    exact card_le_card hbi_sub
  have hsum_real :
      ∑ k ∈ Finset.Icc (9 * m) (10 * m), (#(cubicExclusiveBlock n k) : ℝ) ≤ (#S : ℝ) := by
    exact_mod_cast hcard_sum
  have hlow :
      ∑ _k ∈ Finset.Icc (9 * m) (10 * m), (151 : ℝ) / 540 * (n : ℝ) ≤
        ∑ k ∈ Finset.Icc (9 * m) (10 * m), (#(cubicExclusiveBlock n k) : ℝ) :=
    Finset.sum_le_sum fun k hk ↦ by
      rcases mem_Icc.mp hk with ⟨hk1, hk2⟩
      exact cubicConvex_card_exclusive_ge (k := k) hdvd hn2000 (by dsimp only [n]; omega)
        (by dsimp only [n]; omega)
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hlow
  have hcnt : (m : ℝ) ≤ ((10 * m + 1 - 9 * m : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 10 * m + 1 - 9 * m by omega)
  have hn_eq : (n : ℝ) = 1000 * (m : ℝ) := by dsimp only [n]; push_cast; ring
  have hquad : (151 : ℝ) / 540000 * (n : ℝ) ^ 2 ≤ (m : ℝ) * ((151 : ℝ) / 540 * (n : ℝ)) := by
    rw [hn_eq]; ring_nf; exact le_rfl
  exact hquad.trans ((mul_le_mul_of_nonneg_right hcnt (by positivity)).trans (hlow.trans hsum_real))

/-- There exists an absolute constant `C > 0` such that for every `n : ℕ`, there is an additively
convex finite set `A ⊆ ℝ` of cardinality `n` whose difference set `A - A` contains an additively
convex subset `S` of cardinality at least `C * n^2`. -/
theorem exists_addConvex_sub_large_addConvex :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ A : Finset ℝ,
      A.IsAddConvex ∧ #A = n ∧ ∃ S ⊆ A - A, S.IsAddConvex ∧ C * (n : ℝ) ^ 2 ≤ (#S : ℝ) := by
  refine ⟨(151 : ℝ) / 1215000, by norm_num, fun N ↦ ?_⟩
  by_cases hN0 : N = 0
  · subst hN0
    exact ⟨∅, isAddConvex_empty, by simp, ∅, empty_subset _, isAddConvex_empty, by norm_num⟩
  · by_cases hN2000 : N < 2000
    · have hAconv : (geomTwoFinset N).IsAddConvex := isAddConvex_geomTwoFinset N
      have hAcard : #(geomTwoFinset N) = N := card_geomTwoFinset N
      obtain ⟨S, hSsub, hSconv, hScard⟩ :=
        exists_subset_isAddConvex_card_eq_maxAddConvexCard (geomTwoFinset N - geomTwoFinset N)
      have hle : N ≤ #S := calc
        N = #(geomTwoFinset N) := hAcard.symm
        _ ≤ maxAddConvexCard (geomTwoFinset N - geomTwoFinset N) :=
          IsAddConvex.card_le_maxAddConvexCard_sub hAconv
        _ = #S := hScard.symm
      refine ⟨geomTwoFinset N, hAconv, hAcard, S, hSsub, hSconv, ?_⟩
      have hNR : (N : ℝ) ≤ 2000 := by exact_mod_cast hN2000.le
      have hNR0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hSR : (N : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hle
      nlinarith
    · push Not at hN2000
      let m := N / 1000
      have hm : 2 ≤ m := by dsimp only [m]; omega
      let n := 1000 * m
      have hn_le : n ≤ N := by dsimp only [n, m]; omega
      have h2N_le : 2 * N ≤ 3 * n := by dsimp only [n, m]; omega
      have hn_pos : 0 < n := by dsimp only [n]; omega
      obtain ⟨S, hSsub, hSconv, hScard⟩ := exists_cubicConvex_sub_large_addConvex hm
      have hsub_A : cubicConvexSet n n ⊆ cubicConvexSet n N := cubicConvexSet_mono hn_le
      have hsub_diff :
          cubicConvexSet n n - cubicConvexSet n n ⊆ cubicConvexSet n N - cubicConvexSet n N :=
        sub_subset_sub hsub_A hsub_A
      refine ⟨cubicConvexSet n N, isAddConvex_cubicConvexSet hn_pos, cubicConvexSet_card n N,
        S, hSsub.trans hsub_diff, hSconv, ?_⟩
      have h2NR : 2 * (N : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast h2N_le
      have hNR0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hnR0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hsq : (4 : ℝ) / 9 * (N : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith

/-- Extremal-cardinal formulation: there exists an absolute constant `C > 0` such that for every
`n : ℕ`, there is an additively convex finite set `A ⊆ ℝ` of cardinality `n` with
`C * n^2 ≤ maxAddConvexCard (A - A)`. -/
theorem exists_addConvex_maxAddConvexCard_sub_ge :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ A : Finset ℝ,
      A.IsAddConvex ∧ #A = n ∧ C * (n : ℝ) ^ 2 ≤ (maxAddConvexCard (A - A) : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_addConvex_sub_large_addConvex
  refine ⟨C, hC, fun n ↦ ?_⟩
  obtain ⟨A, hAconv, hAcard, S, hSsub, hSconv, hScard⟩ := h n
  refine ⟨A, hAconv, hAcard, hScard.trans ?_⟩
  exact_mod_cast card_le_maxAddConvexCard hSsub hSconv

end MainTheorem

end Papers.arxiv_2309_07527
