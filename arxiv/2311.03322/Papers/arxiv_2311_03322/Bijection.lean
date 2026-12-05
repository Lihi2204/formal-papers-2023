module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Shakov, "Infinite Primes From Integer
   Partitions", arXiv:2311.03322 (v1), https://arxiv.org/abs/2311.03322. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.PrimeFin
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.NumberTheory.PrimeCounting

/-!
# Bijection Between Positive Integers and Ferrers Diagrams

This module formalizes Section 1 and Section 2 of Anton Shakov's *Infinite Primes From Integer
Partitions* (`arXiv:2311.03322v1`), constructing the bijection $\mathcal{F}$ between the positive
integers $\mathbf{N} = \{1, 2, 3, \dots\}$ (`ℕ+`) and Ferrers diagrams (`YoungDiagram`) via unique
prime factorization.

## Main declarations

- `Papers.arxiv_2311_03322.nthPrime`, `Papers.arxiv_2311_03322.primeIndex`: 1-indexed
  enumeration $p_1 = 2, p_2 = 3, p_3 = 5, \dots$ of prime numbers and its inverse on primes.
- `Papers.arxiv_2311_03322.height`, `Papers.arxiv_2311_03322.width`,
  `Papers.arxiv_2311_03322.rectangle`, `Papers.arxiv_2311_03322.le_rectangle_iff`,
  `Papers.arxiv_2311_03322.le_iff_rowLens`: row-count height, longest-row width, rectangular
  Ferrers diagrams, and row-length characterization of Ferrers diagram containment.
- `Papers.arxiv_2311_03322.ferrers`, `Papers.arxiv_2311_03322.ferrersInv`,
  `Papers.arxiv_2311_03322.ferrersEquiv`: the bijection $\mathcal{F} : \mathbf{N} \simeq
  \mathrm{YoungDiagram}$ mapping $n = \prod_i p_{\alpha_i}^{\beta_i}$ to the diagram with
  $\beta_i$ rows of length $\alpha_i$.
- `Papers.arxiv_2311_03322.ferrers_two_pow`, `Papers.arxiv_2311_03322.ferrers_nthPrime`,
  `Papers.arxiv_2311_03322.ferrers_prime_pow`: prime-power, vertical $k \times 1$, and horizontal
  $1 \times k$ diagram formulas.
- `Papers.arxiv_2311_03322.rowLens_ferrers_one` through
  `Papers.arxiv_2311_03322.rowLens_ferrers_ten`: explicit verification of the Ferrers diagrams
  for $n \le 10$ and the three partitions of $3$.

## Source correspondence

- `main.tex`, Section 1 (Introduction): partition examples for $3$
  (`partitions_of_three_distinct`).
- `main.tex`, Section 2 (Eq. (1), Table 1, Remark 1):
  `nthPrime`, `primeIndex`, `ferrers`, `ferrersInv`, `ferrersEquiv`, `rowLens_ferrers_mul`,
  `ferrers_two_pow`, `ferrers_nthPrime`, `ferrers_prime_pow`, `rowLens_ferrers_one` through
  `rowLens_ferrers_ten`, and `le_iff_rowLens`.
-/

@[expose] public section

namespace Papers.arxiv_2311_03322

/-! ### 1-Indexed Prime Enumeration -/

/-- The `k`-th prime number, 1-indexed so that `nthPrime 1 = 2`, `nthPrime 2 = 3`,
`nthPrime 3 = 5`, etc. -/
noncomputable def nthPrime (k : ℕ+) : ℕ :=
  Nat.nth Nat.Prime (k - 1)

/-- Definition of `nthPrime` in terms of `Nat.nth Nat.Prime`. -/
theorem nthPrime_def (k : ℕ+) : nthPrime k = Nat.nth Nat.Prime (k - 1) :=
  rfl

/-- For every `k : ℕ+`, `nthPrime k` is prime. -/
theorem prime_nthPrime (k : ℕ+) : (nthPrime k).Prime :=
  Nat.prime_nth_prime (k - 1)

/-- Every `nthPrime k` is at least `2`. -/
theorem two_le_nthPrime (k : ℕ+) : 2 ≤ nthPrime k :=
  (prime_nthPrime k).two_le

/-- Every `nthPrime k` is positive. -/
theorem pos_nthPrime (k : ℕ+) : 0 < nthPrime k :=
  (prime_nthPrime k).pos

/-- The 1-indexed prime sequence `nthPrime` is strictly increasing. -/
theorem nthPrime_strictMono : StrictMono nthPrime := by
  intro a b hab
  have hsub : (a : ℕ) - 1 < (b : ℕ) - 1 := by
    have ha := a.pos
    have hb : (a : ℕ) < (b : ℕ) := hab
    omega
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hsub

/-- The 1-indexed prime sequence `nthPrime` is injective. -/
theorem nthPrime_injective : Function.Injective nthPrime :=
  nthPrime_strictMono.injective

/-- The first prime is `2`. -/
@[simp]
theorem nthPrime_one : nthPrime 1 = 2 := by
  simp [nthPrime_def]

/-- The second prime is `3`. -/
@[simp]
theorem nthPrime_two : nthPrime 2 = 3 := by
  simp [nthPrime_def]

/-- The third prime is `5`. -/
@[simp]
theorem nthPrime_three : nthPrime 3 = 5 := by
  simp [nthPrime_def]

/-- The fourth prime is `7`. -/
@[simp]
theorem nthPrime_four : nthPrime 4 = 7 := by
  have hlt3 : ∀ k < 3, Nat.nth Nat.Prime k < 7 := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp
  have h3 : Nat.nth Nat.Prime 3 = 7 := by
    rw [Nat.nth_eq_sInf]
    refine le_antisymm (Nat.sInf_le ⟨by decide, hlt3⟩)
      (le_csInf ⟨7, by decide, hlt3⟩ fun p ⟨hp, hgt⟩ ↦ ?_)
    have h0 : 2 < p := by simpa using hgt 0 (by decide)
    have h1 : 3 < p := by simpa using hgt 1 (by decide)
    have h2 : 5 < p := by simpa using hgt 2 (by decide)
    have hnot6 : ¬ Nat.Prime 6 := Nat.not_prime_mul (by decide : 2 ≠ 1) (by decide : 3 ≠ 1)
    have hne6 : p ≠ 6 := fun h ↦ hnot6 (h ▸ hp)
    omega
  change Nat.nth Nat.Prime 3 = 7
  exact h3

/-- The 1-based index of a prime number `p` among all primes (`2 ↦ 1`, `3 ↦ 2`, `5 ↦ 3`, ...). -/
noncomputable def primeIndex (p : ℕ) : ℕ+ :=
  ⟨Nat.count Nat.Prime p + 1, Nat.succ_pos _⟩

/-- Definition of `primeIndex`. -/
theorem primeIndex_def (p : ℕ) : primeIndex p = ⟨Nat.count Nat.Prime p + 1, Nat.succ_pos _⟩ :=
  rfl

/-- `primeIndex` is left inverse to `nthPrime`. -/
@[simp]
theorem primeIndex_nthPrime (k : ℕ+) : primeIndex (nthPrime k) = k := by
  apply PNat.eq
  have hk := k.pos
  have hcnt : Nat.count Nat.Prime (Nat.nth Nat.Prime (k - 1)) = (k : ℕ) - 1 :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (k - 1)
  change Nat.count Nat.Prime (Nat.nth Nat.Prime (k - 1)) + 1 = (k : ℕ)
  omega

/-- `nthPrime` is left inverse to `primeIndex` on primes. -/
@[simp]
theorem nthPrime_primeIndex {p : ℕ} (hp : p.Prime) : nthPrime (primeIndex p) = p := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1 - 1) = p
  rw [Nat.add_sub_cancel]
  exact Nat.nth_count hp

/-- `primeIndex` is monotone on natural numbers. -/
theorem primeIndex_mono : Monotone primeIndex := by
  intro a b hab
  change Nat.count Nat.Prime a + 1 ≤ Nat.count Nat.Prime b + 1
  exact Nat.succ_le_succ (Nat.count_monotone Nat.Prime hab)

/-- The prime counting function at `nthPrime k` equals `k`. -/
@[simp]
theorem primeCounting_nthPrime (k : ℕ+) : Nat.primeCounting (nthPrime k) = (k : ℕ) := by
  rw [nthPrime_def, Nat.primeCounting_nth_prime]
  have hk := k.pos
  omega

/-- If `p` is a prime with `p ≤ N`, then its 1-based prime index is at most `π(N)`. -/
theorem primeIndex_le_primeCounting {p N : ℕ} (hp : p.Prime) (hpN : p ≤ N) :
    (primeIndex p : ℕ) ≤ Nat.primeCounting N := by
  calc
    (primeIndex p : ℕ) = Nat.primeCounting (nthPrime (primeIndex p)) :=
      (primeCounting_nthPrime (primeIndex p)).symm
    _ = Nat.primeCounting p := by rw [nthPrime_primeIndex hp]
    _ ≤ Nat.primeCounting N := Nat.monotone_primeCounting hpN

/-! ### Geometry of Ferrers Diagrams: Height, Width, and Rectangles -/

/-- The height of a Ferrers diagram, defined as its total number of rows. -/
def height (μ : YoungDiagram) : ℕ :=
  μ.colLen 0

/-- Definition of `height`. -/
theorem height_def (μ : YoungDiagram) : height μ = μ.colLen 0 :=
  rfl

/-- The empty Ferrers diagram has height `0`. -/
@[simp]
theorem height_bot : height ⊥ = 0 :=
  YoungDiagram.colLen_bot 0

/-- The height of a Ferrers diagram equals the length of its list of positive row lengths. -/
theorem height_eq_length_rowLens (μ : YoungDiagram) : height μ = μ.rowLens.length :=
  μ.length_rowLens.symm

/-- The empty Ferrers diagram has empty `rowLens` list. -/
@[simp]
theorem rowLens_bot : (⊥ : YoungDiagram).rowLens = [] := by
  simp [YoungDiagram.rowLens]

/-- A Ferrers diagram has height `0` if and only if it is empty. -/
theorem height_eq_zero_iff (μ : YoungDiagram) : height μ = 0 ↔ μ = ⊥ := by
  rw [height_eq_length_rowLens, List.length_eq_zero_iff]
  constructor
  · intro h
    rw [← μ.ofRowLens_to_rowLens_eq_self]
    ext ⟨i, j⟩
    simp [h, YoungDiagram.mem_ofRowLens]
  · rintro rfl
    exact rowLens_bot

/-- The width of a Ferrers diagram, defined as the length of its longest row (`0` if empty). -/
def width (μ : YoungDiagram) : ℕ :=
  μ.rowLen 0

/-- Definition of `width`. -/
theorem width_def (μ : YoungDiagram) : width μ = μ.rowLen 0 :=
  rfl

/-- The empty Ferrers diagram has width `0`. -/
@[simp]
theorem width_bot : width ⊥ = 0 :=
  YoungDiagram.rowLen_bot 0

/-- Every row of `μ` has length at most `width μ`. -/
theorem rowLen_le_width (μ : YoungDiagram) (i : ℕ) : μ.rowLen i ≤ width μ :=
  μ.rowLen_anti 0 i (Nat.zero_le i)

/-- A Ferrers diagram has width `0` if and only if it is empty. -/
theorem width_eq_zero_iff (μ : YoungDiagram) : width μ = 0 ↔ μ = ⊥ := by
  constructor
  · intro h
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [YoungDiagram.rowLen_bot]
    exact Nat.eq_zero_of_le_zero ((rowLen_le_width μ i).trans_eq h)
  · rintro rfl
    exact width_bot

/-- A rectangular Ferrers diagram of height `i` and width `j` (empty if `i = 0` or `j = 0`). -/
def rectangle (i j : ℕ) : YoungDiagram where
  cells := Finset.range i ×ˢ Finset.range j
  isLowerSet := by
    rintro ⟨a₂, b₂⟩ ⟨a₁, b₁⟩ ⟨ha : a₁ ≤ a₂, hb : b₁ ≤ b₂⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hmem ⊢
    exact ⟨ha.trans_lt hmem.1, hb.trans_lt hmem.2⟩

/-- Cell membership in `rectangle i j`. -/
@[simp]
theorem mem_rectangle {i j a b : ℕ} : (a, b) ∈ rectangle i j ↔ a < i ∧ b < j := by
  simp [rectangle]

/-- A rectangle of height `0` is empty. -/
@[simp]
theorem rectangle_zero_left (j : ℕ) : rectangle 0 j = ⊥ := by
  ext ⟨a, b⟩
  simp

/-- A rectangle of width `0` is empty. -/
@[simp]
theorem rectangle_zero_right (i : ℕ) : rectangle i 0 = ⊥ := by
  ext ⟨a, b⟩
  simp

/-- Row lengths of `rectangle i j`. -/
theorem rowLen_rectangle (i j r : ℕ) : (rectangle i j).rowLen r = if r < i then j else 0 := by
  split_ifs with hr
  · apply le_antisymm
    · rw [Nat.le_iff_lt_add_one, ← Nat.not_le]
      intro hle
      have hmem : (r, j) ∈ rectangle i j := YoungDiagram.mem_iff_lt_rowLen.mpr hle
      simp at hmem
    · exact YoungDiagram.le_rowLen_of_forall_mem fun c hc ↦ mem_rectangle.mpr ⟨hr, hc⟩
  · by_contra hne
    have hmem : (r, 0) ∈ rectangle i j :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
    exact hr (mem_rectangle.mp hmem).1

/-- Height of `rectangle i j` is at most `i`. -/
theorem height_rectangle_le (i j : ℕ) : height (rectangle i j) ≤ i := by
  by_contra hlt
  have hmem : (i, 0) ∈ rectangle i j :=
    YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hlt)
  exact (lt_irrefl i) (mem_rectangle.mp hmem).1

/-- Width of `rectangle i j` is at most `j`. -/
theorem width_rectangle_le (i j : ℕ) : width (rectangle i j) ≤ j := by
  rw [width_def, rowLen_rectangle]
  split_ifs <;> omega

/-- When `0 < j`, the height of `rectangle i j` is `i`. -/
theorem height_rectangle_of_pos (i : ℕ) {j : ℕ} (hj : 0 < j) : height (rectangle i j) = i := by
  apply le_antisymm (height_rectangle_le i j)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact Nat.zero_le _
  · by_contra hlt
    have hnot : (i - 1, 0) ∉ rectangle i j := by
      rw [YoungDiagram.mem_iff_lt_colLen, ← height_def]
      omega
    exact hnot (mem_rectangle.mpr ⟨by omega, hj⟩)

/-- When `0 < i`, the width of `rectangle i j` is `j`. -/
theorem width_rectangle_of_pos {i : ℕ} (hi : 0 < i) (j : ℕ) : width (rectangle i j) = j := by
  rw [width_def, rowLen_rectangle, ite_eq_left hi]

/-- A Ferrers diagram fits inside `rectangle h w` if and only if its height is at most `h` and
its width is at most `w`. -/
theorem le_rectangle_iff {μ : YoungDiagram} {h w : ℕ} :
    μ ≤ rectangle h w ↔ height μ ≤ h ∧ width μ ≤ w := by
  constructor
  · intro hle
    refine ⟨?_, ?_⟩
    · exact (YoungDiagram.colLen_le_of_le hle 0).trans (height_rectangle_le h w)
    · exact (YoungDiagram.rowLen_le_of_le hle 0).trans (width_rectangle_le h w)
  · rintro ⟨hh, hw⟩ ⟨a, b⟩ hab
    have ha : a < h :=
      ((YoungDiagram.mem_iff_lt_colLen.mp hab).trans_le (μ.colLen_anti 0 b b.zero_le)).trans_le hh
    have hb : b < w :=
      ((YoungDiagram.mem_iff_lt_rowLen.mp hab).trans_le (rowLen_le_width μ a)).trans_le hw
    exact mem_rectangle.mpr ⟨ha, hb⟩

/-- Containment `f ≤ g` of Ferrers diagrams in terms of their sorted lists of positive row
lengths: `f` has at most as many rows as `g`, and each row of `f` is no longer than the
corresponding row of `g`. -/
theorem le_iff_rowLens {f g : YoungDiagram} :
    f ≤ g ↔ ∃ hlen : f.rowLens.length ≤ g.rowLens.length,
      ∀ (i : ℕ) (hi : i < f.rowLens.length), f.rowLens[i] ≤ g.rowLens[i]'(hi.trans_le hlen) := by
  rw [YoungDiagram.le_iff_forall_rowLen_le]
  constructor
  · intro h
    have hlen : f.rowLens.length ≤ g.rowLens.length := by
      rw [f.length_rowLens, g.length_rowLens]
      exact YoungDiagram.colLen_le_of_le (YoungDiagram.le_of_forall_rowLen_le h) 0
    refine ⟨hlen, fun i hi ↦ ?_⟩
    rw [f.get_rowLens, g.get_rowLens]
    exact h i
  · rintro ⟨hlen, hrow⟩ i
    by_cases hi : i < f.rowLens.length
    · have hi' : i < g.rowLens.length := hi.trans_le hlen
      rw [← f.get_rowLens (h := hi), ← g.get_rowLens (h := hi')]
      exact hrow i hi
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le
        (le_of_eq_of_le f.length_rowLens.symm (Nat.not_lt.mp hi))]
      exact Nat.zero_le _

/-! ### The Bijection $\mathcal{F} : \mathbf{N} \xrightarrow{\sim} \mathrm{YoungDiagram}$ -/

private theorem list_prod_pos : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → 0 < l.prod
  | [], _ => Nat.one_pos
  | x :: xs, h => Nat.mul_pos (h x List.mem_cons_self)
      (list_prod_pos xs fun y hy ↦ h y (List.mem_cons_of_mem x hy))

/-- Positivity of the product of primes indexed by the row lengths of a Ferrers diagram. -/
theorem ferrersInv_pos (μ : YoungDiagram) :
    0 < (μ.rowLens.map fun k ↦ Nat.nth Nat.Prime (k - 1)).prod := by
  refine list_prod_pos _ fun p hp ↦ ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  exact (Nat.prime_nth_prime (k - 1)).pos

/-- The inverse map $\mathcal{F}^{-1} : \mathrm{YoungDiagram} \to \mathbf{N}$ sending a Ferrers
diagram with positive row lengths $\alpha_1 \ge \dots \ge \alpha_r$ to $\prod_{i=1}^r p_{\alpha_i}$.
-/
noncomputable def ferrersInv (μ : YoungDiagram) : ℕ+ :=
  ⟨(μ.rowLens.map fun k ↦ Nat.nth Nat.Prime (k - 1)).prod, ferrersInv_pos μ⟩

/-- Value of `ferrersInv μ` as a natural number. -/
theorem coe_ferrersInv (μ : YoungDiagram) :
    (ferrersInv μ : ℕ) = (μ.rowLens.map fun k ↦ Nat.nth Nat.Prime (k - 1)).prod :=
  rfl

/-- The decreasing list of 1-based prime indices of a positive integer is sorted weakly
decreasingly. -/
theorem ferrers_sortedGE (n : ℕ+) :
    ((n : ℕ).primeFactorsList.reverse.map fun p ↦ (primeIndex p : ℕ)).SortedGE := by
  have hrev : (n : ℕ).primeFactorsList.reverse.Pairwise (· ≥ ·) := by
    rw [List.pairwise_reverse]
    exact (Nat.primeFactorsList_sorted (n : ℕ)).pairwise
  have hmap : List.Pairwise (· ≥ ·)
      ((n : ℕ).primeFactorsList.reverse.map fun p ↦ (primeIndex p : ℕ)) :=
    hrev.map (fun p ↦ (primeIndex p : ℕ)) fun {a b} hab ↦ primeIndex_mono hab
  exact hmap.sortedGE

/-- The bijection $\mathcal{F} : \mathbf{N} \to \mathrm{YoungDiagram}$ mapping $n \ge 1$ to the
Ferrers diagram whose rows are the 1-based indices of the prime factors of $n$ (with multiplicity)
in weakly decreasing order. -/
noncomputable def ferrers (n : ℕ+) : YoungDiagram :=
  YoungDiagram.ofRowLens
    ((n : ℕ).primeFactorsList.reverse.map fun p ↦ (primeIndex p : ℕ))
    (ferrers_sortedGE n)

/-- The list of positive row lengths of `ferrers n` is the decreasing list of 1-based prime
indices of the prime factors of `n`. -/
theorem rowLens_ferrers (n : ℕ+) :
    (ferrers n).rowLens = (n : ℕ).primeFactorsList.reverse.map fun p ↦ (primeIndex p : ℕ) := by
  refine YoungDiagram.rowLens_ofRowLens_eq_self fun k hk ↦ ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hk
  exact (primeIndex p).pos

/-- The height of `ferrers n` equals the total number of prime factors of `n` counted with
multiplicity. -/
theorem height_ferrers_eq_length_primeFactorsList (n : ℕ+) :
    height (ferrers n) = (n : ℕ).primeFactorsList.length := by
  rw [height_eq_length_rowLens, rowLens_ferrers, List.length_map, List.length_reverse]

/-- `ferrersInv` is left inverse to `ferrers`. -/
@[simp]
theorem ferrersInv_ferrers (n : ℕ+) : ferrersInv (ferrers n) = n := by
  apply PNat.eq
  rw [coe_ferrersInv, rowLens_ferrers, List.map_map]
  have hcongr :
      List.map ((fun k ↦ Nat.nth Nat.Prime (k - 1)) ∘ fun p ↦ (primeIndex p : ℕ))
        (n : ℕ).primeFactorsList.reverse =
      List.map id (n : ℕ).primeFactorsList.reverse := by
    refine List.map_congr_left fun p hp ↦ ?_
    rw [List.mem_reverse] at hp
    exact nthPrime_primeIndex (Nat.prime_of_mem_primeFactorsList hp)
  rw [hcongr, List.map_id, List.prod_reverse]
  exact Nat.prod_primeFactorsList n.ne_zero

/-- `ferrers` is left inverse to `ferrersInv`. -/
@[simp]
theorem ferrers_ferrersInv (μ : YoungDiagram) : ferrers (ferrersInv μ) = μ := by
  let L := (μ.rowLens.map fun k ↦ Nat.nth Nat.Prime (k - 1)).reverse
  have hprimes : ∀ p ∈ L, p.Prime := by
    intro p hp
    rw [List.mem_reverse, List.mem_map] at hp
    obtain ⟨k, _, rfl⟩ := hp
    exact Nat.prime_nth_prime (k - 1)
  have hsortedL : L.Pairwise (· ≤ ·) := by
    rw [List.pairwise_reverse]
    refine List.pairwise_map.mpr (μ.rowLens_sorted.pairwise.imp_of_mem fun {a b} _ hb hab ↦ ?_)
    have hbpos : 0 < b := μ.pos_of_mem_rowLens b hb
    rcases eq_or_lt_of_le (show b ≤ a from hab) with rfl | hlt
    · exact le_rfl
    · have hsub : b - 1 < a - 1 := by omega
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime hsub).le
  have hperm : L.Perm (ferrersInv μ : ℕ).primeFactorsList :=
    Nat.primeFactorsList_unique (by simp [L, coe_ferrersInv]) hprimes
  have hpf : (ferrersInv μ : ℕ).primeFactorsList = L :=
    (hperm.eq_of_pairwise' hsortedL (Nat.primeFactorsList_sorted _).pairwise).symm
  have hrow : ((ferrersInv μ : ℕ).primeFactorsList.reverse.map fun p ↦ (primeIndex p : ℕ)) =
      μ.rowLens := by
    rw [hpf]
    simp only [L, List.reverse_reverse, List.map_map]
    conv_rhs => rw [← List.map_id μ.rowLens]
    refine List.map_congr_left fun k hk ↦ ?_
    have hkpos : 0 < k := μ.pos_of_mem_rowLens k hk
    have hprime : (Nat.nth Nat.Prime (k - 1)).Prime := Nat.prime_nth_prime (k - 1)
    have hidx : nthPrime (primeIndex (Nat.nth Nat.Prime (k - 1))) = Nat.nth Nat.Prime (k - 1) :=
      nthPrime_primeIndex hprime
    have heq : (primeIndex (Nat.nth Nat.Prime (k - 1)) : ℕ) - 1 = k - 1 :=
      (Nat.nth_injective Nat.infinite_setOfPred_prime) hidx
    have hpos' : 0 < (primeIndex (Nat.nth Nat.Prime (k - 1)) : ℕ) := (primeIndex _).pos
    dsimp only [Function.comp_apply, id_eq]
    omega
  simp only [ferrers, hrow, YoungDiagram.ofRowLens_to_rowLens_eq_self]

/-- The bundled equivalence $\mathcal{F} : \mathbf{N} \xrightarrow{\sim} \mathrm{YoungDiagram}$
between positive integers and Ferrers diagrams. -/
noncomputable def ferrersEquiv : ℕ+ ≃ YoungDiagram where
  toFun := ferrers
  invFun := ferrersInv
  left_inv := ferrersInv_ferrers
  right_inv := ferrers_ferrersInv

/-- Evaluation of `ferrersEquiv`. -/
@[simp]
theorem ferrersEquiv_apply (n : ℕ+) : ferrersEquiv n = ferrers n :=
  rfl

/-- Evaluation of `ferrersEquiv.symm`. -/
@[simp]
theorem ferrersEquiv_symm_apply (μ : YoungDiagram) : ferrersEquiv.symm μ = ferrersInv μ :=
  rfl

/-- Multiplying two positive integers takes the multiset union of the row lengths of their
Ferrers diagrams. -/
theorem rowLens_ferrers_mul (a b : ℕ+) :
    ((ferrers (a * b)).rowLens : Multiset ℕ) = (ferrers a).rowLens + (ferrers b).rowLens := by
  have hperm : ((a * b : ℕ+).val.primeFactorsList).Perm
      ((b : ℕ).primeFactorsList ++ (a : ℕ).primeFactorsList) :=
    (Nat.perm_primeFactorsList_mul a.ne_zero b.ne_zero).trans List.perm_append_comm
  have hperm' : ((ferrers (a * b)).rowLens).Perm ((ferrers a).rowLens ++ (ferrers b).rowLens) := by
    rw [rowLens_ferrers, rowLens_ferrers, rowLens_ferrers, ← List.map_append, ← List.reverse_append]
    exact ((List.reverse_perm _).trans (hperm.trans (List.reverse_perm _).symm)).map _
  exact Multiset.coe_eq_coe.mpr hperm'

/-! ### Prime Powers, Remark 1, and Examples ($n \le 10$ and Partitions of $3$) -/

/-- $\mathcal{F}(1)$ is the empty Ferrers diagram. -/
@[simp]
theorem ferrers_one : ferrers 1 = ⊥ := by
  apply ferrersEquiv.symm.injective
  apply PNat.eq
  rw [ferrersEquiv_symm_apply, ferrersInv_ferrers, ferrersEquiv_symm_apply, coe_ferrersInv,
    rowLens_bot]
  rfl

/-- $\mathcal{F}^{-1}(\emptyset) = 1$. -/
@[simp]
theorem ferrersInv_bot : ferrersInv ⊥ = 1 := by
  apply PNat.eq
  rw [coe_ferrersInv, rowLens_bot]
  rfl

/-- For every prime $p_k$ and exponent $e \ge 0$, $\mathcal{F}(p_k^e)$ is the $e \times k$
rectangular Ferrers diagram. -/
theorem ferrers_prime_pow (k : ℕ+) (e : ℕ) :
    ferrers (⟨nthPrime k ^ e, pow_pos (pos_nthPrime k) e⟩ : ℕ+) = rectangle e k := by
  apply ferrersEquiv.symm.injective
  apply PNat.eq
  have hrl : (rectangle e k).rowLens = List.replicate e (k : ℕ) := by
    refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
    · rw [YoungDiagram.length_rowLens, ← height_def, height_rectangle_of_pos e k.pos,
        List.length_replicate]
    · rw [YoungDiagram.get_rowLens, rowLen_rectangle, List.getElem_replicate]
      rw [List.length_replicate] at hi2
      rw [ite_eq_left hi2]
  have hleft : ferrersInv (ferrers (⟨nthPrime k ^ e, pow_pos (pos_nthPrime k) e⟩ : ℕ+)) =
      (⟨nthPrime k ^ e, pow_pos (pos_nthPrime k) e⟩ : ℕ+) :=
    ferrersInv_ferrers _
  rw [ferrersEquiv_symm_apply, hleft, ferrersEquiv_symm_apply, coe_ferrersInv,
    PNat.mk_coe, hrl, List.map_replicate, List.prod_replicate, nthPrime_def]

/-- Remark 1 (part 1): $\mathcal{F}(2^k)$ is a vertical $k \times 1$ Ferrers diagram. -/
theorem ferrers_two_pow (k : ℕ) :
    ferrers (⟨2 ^ k, pow_pos (by decide) k⟩ : ℕ+) = rectangle k 1 := by
  simpa using ferrers_prime_pow 1 k

/-- Remark 1 (part 2): $\mathcal{F}(p_k)$ is a horizontal $1 \times k$ Ferrers diagram. -/
theorem ferrers_nthPrime (k : ℕ+) :
    ferrers (⟨nthPrime k, pos_nthPrime k⟩ : ℕ+) = rectangle 1 k := by
  simpa using ferrers_prime_pow k 1

private theorem rowLens_ferrers_eq_of_ferrersInv (n : ℕ+) (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (hinv : ferrersInv (YoungDiagram.ofRowLens w hw) = n) :
    (ferrers n).rowLens = w := by
  have hferr : ferrers n = YoungDiagram.ofRowLens w hw := by
    rw [← hinv, ferrers_ferrersInv]
  rw [hferr]
  exact YoungDiagram.rowLens_ofRowLens_eq_self hpos

/-- Table 1 ($n = 1$): $\mathcal{F}(1)$ has row lengths `[]`. -/
theorem rowLens_ferrers_one : (ferrers 1).rowLens = [] := by
  simp

/-- Table 1 ($n = 2 = p_1$): $\mathcal{F}(2)$ has row lengths `[1]`. -/
theorem rowLens_ferrers_two : (ferrers 2).rowLens = [1] :=
  rowLens_ferrers_eq_of_ferrersInv 2 [1] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp)

/-- Table 1 ($n = 3 = p_2$): $\mathcal{F}(3)$ has row lengths `[2]`. -/
theorem rowLens_ferrers_three : (ferrers 3).rowLens = [2] :=
  rowLens_ferrers_eq_of_ferrersInv 3 [2] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp)

/-- Table 1 ($n = 4 = p_1^2$): $\mathcal{F}(4)$ has row lengths `[1, 1]`. -/
theorem rowLens_ferrers_four : (ferrers 4).rowLens = [1, 1] :=
  rowLens_ferrers_eq_of_ferrersInv 4 [1, 1] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp)

/-- Table 1 ($n = 5 = p_3$): $\mathcal{F}(5)$ has row lengths `[3]`. -/
theorem rowLens_ferrers_five : (ferrers 5).rowLens = [3] :=
  rowLens_ferrers_eq_of_ferrersInv 5 [3] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp)

/-- Table 1 ($n = 6 = p_1 p_2$): $\mathcal{F}(6)$ has row lengths `[2, 1]`. -/
theorem rowLens_ferrers_six : (ferrers 6).rowLens = [2, 1] :=
  rowLens_ferrers_eq_of_ferrersInv 6 [2, 1] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp)

/-- Table 1 ($n = 7 = p_4$): $\mathcal{F}(7)$ has row lengths `[4]`. -/
theorem rowLens_ferrers_seven : (ferrers 7).rowLens = [4] :=
  rowLens_ferrers_eq_of_ferrersInv 7 [4] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    have h4 : Nat.nth Nat.Prime 3 = 7 := nthPrime_four
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp [h4])

/-- Table 1 ($n = 8 = p_1^3$): $\mathcal{F}(8)$ has row lengths `[1, 1, 1]`. -/
theorem rowLens_ferrers_eight : (ferrers 8).rowLens = [1, 1, 1] :=
  rowLens_ferrers_eq_of_ferrersInv 8 [1, 1, 1] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp)

/-- Table 1 ($n = 9 = p_2^2$): $\mathcal{F}(9)$ has row lengths `[2, 2]`. -/
theorem rowLens_ferrers_nine : (ferrers 9).rowLens = [2, 2] :=
  rowLens_ferrers_eq_of_ferrersInv 9 [2, 2] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp)

/-- Table 1 ($n = 10 = p_1 p_3$): $\mathcal{F}(10)$ has row lengths `[3, 1]`. -/
theorem rowLens_ferrers_ten : (ferrers 10).rowLens = [3, 1] :=
  rowLens_ferrers_eq_of_ferrersInv 10 [3, 1] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp)

/-- Section 1 introductory example: the three partitions `1 + 1 + 1`, `1 + 2`, and `3` of `3`
give three pairwise distinct Ferrers diagrams of size `3` (corresponding to `8`, `6`, and `5`). -/
theorem partitions_of_three_distinct :
    (ferrers 8).card = 3 ∧ (ferrers 6).card = 3 ∧ (ferrers 5).card = 3 ∧
      ferrers 8 ≠ ferrers 6 ∧ ferrers 8 ≠ ferrers 5 ∧ ferrers 6 ≠ ferrers 5 := by
  have hc8 : (ferrers 8).card = 3 := by
    rw [← (ferrers 8).sum_rowLens_eq_card, rowLens_ferrers_eight]; decide
  have hc6 : (ferrers 6).card = 3 := by
    rw [← (ferrers 6).sum_rowLens_eq_card, rowLens_ferrers_six]; decide
  have hc5 : (ferrers 5).card = 3 := by
    rw [← (ferrers 5).sum_rowLens_eq_card, rowLens_ferrers_five]; decide
  refine ⟨hc8, hc6, hc5, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun n : ℕ+ ↦ (n : ℕ)) (ferrersEquiv.injective h)
    norm_num at this
  · intro h
    have := congrArg (fun n : ℕ+ ↦ (n : ℕ)) (ferrersEquiv.injective h)
    norm_num at this
  · intro h
    have := congrArg (fun n : ℕ+ ↦ (n : ℕ)) (ferrersEquiv.injective h)
    norm_num at this

end Papers.arxiv_2311_03322
