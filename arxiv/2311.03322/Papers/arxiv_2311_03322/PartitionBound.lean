module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Shakov, "Infinite Primes From Integer
   Partitions", arXiv:2311.03322 (v3), https://arxiv.org/abs/2311.03322. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Partition-Based Lower Bound on $\pi(x)$ and Infinitude of Primes

This module formalizes the prime-index encoding
$\mathcal{F} : \mathbf{N} \to \mathrm{YoungDiagram}$, rectangular Ferrers diagram geometry,
Lemma 2, Theorem 1 (Eq. (2)), and the resulting
non-circular proof of the infinitude of prime numbers from Anton Shakov's *Infinite Primes
From Integer Partitions* (`arXiv:2311.03322v3`), without invoking Mathlib's
`Nat.infinite_setOfPred_prime` or `Nat.prime_nth_prime`.

## Main declarations

- `Papers.arxiv_2311_03322.primeIndex`: 1-based prime index `Nat.count Nat.Prime p + 1` (defined
  without assuming infinitely many primes).
- `Papers.arxiv_2311_03322.height`, `Papers.arxiv_2311_03322.width`,
  `Papers.arxiv_2311_03322.rectangle`, `Papers.arxiv_2311_03322.le_rectangle_iff`,
  `Papers.arxiv_2311_03322.le_iff_rowLens`: row-count height, longest-row width, rectangular
  Ferrers diagrams, and row-length characterization of Ferrers diagram containment.
- `Papers.arxiv_2311_03322.ferrers`, `Papers.arxiv_2311_03322.ferrers_injective`: the injective
  encoding $\mathcal{F} : \mathbf{N} \to \mathrm{YoungDiagram}$ mapping
  $n = \prod_i p_{\alpha_i}^{\beta_i}$ to the diagram with $\beta_i$ rows of length $\alpha_i$.
- `Papers.arxiv_2311_03322.ncard_Iic_rectangle`: Lemma 2, counting subfigures of an $i \times j$
  rectangular Ferrers diagram as $\binom{i + j}{j}$.
- `Papers.arxiv_2311_03322.div_logb_domain_iff`,
  `Papers.arxiv_2311_03322.primeCounting_ge_div_logb`: exact well-definedness domain $x \ge 2$ and
  Theorem 1 (Eq. (2)), $\pi(x) \ge \lfloor \lg x \rfloor / \lg(\lfloor \lg x \rfloor + 1)$.
- `Papers.arxiv_2311_03322.tendsto_ferrers_primeCounting_bound`,
  `Papers.arxiv_2311_03322.tendsto_primeCounting_floor_atTop`,
  `Papers.arxiv_2311_03322.infinite_primes`: divergence of $\pi(x)$ and the infinitude of primes.

## Source correspondence

- `main.tex`, Section 2 (Eq. (1)): `primeIndex`, `ferrers`, `ferrers_injective`,
  `rowLens_ferrers_mul`, `le_iff_rowLens`.
- `main.tex`, Section 3 (Lemma 2): `ncard_Iic_rectangle`.
- `main.tex`, Section 3 (Theorem 1, Eq. (2)): `two_pow_height_le`,
  `height_ferrers_le_natFloor_logb`, `width_ferrers_le_primeCounting`,
  `ferrers_le_rectangle_of_le_floor`, `natFloor_le_choose_height_width`, `choose_le_add_one_pow`,
  `two_pow_natFloor_logb_le_add_one_pow`, `div_logb_domain_iff`, `primeCounting_ge_div_logb`.
- `main.tex`, Abstract and Section 1: `tendsto_ferrers_primeCounting_bound`,
  `tendsto_primeCounting_floor_atTop`, `infinite_primes`.
-/

public section

namespace Papers.arxiv_2311_03322

/-! ### 1-Based Prime Indexing -/

/-- The 1-based index of a prime number `p` among all primes (`2 ↦ 1`, `3 ↦ 2`, `5 ↦ 3`, ...). -/
noncomputable def primeIndex (p : ℕ) : ℕ+ :=
  ⟨Nat.count Nat.Prime p + 1, Nat.succ_pos _⟩

/-- Definition of `primeIndex`. -/
theorem primeIndex_def (p : ℕ) : primeIndex p = ⟨Nat.count Nat.Prime p + 1, Nat.succ_pos _⟩ := by
  rfl

/-- `primeIndex` is monotone on natural numbers. -/
theorem primeIndex_mono : Monotone primeIndex := by
  intro a b hab
  change Nat.count Nat.Prime a + 1 ≤ Nat.count Nat.Prime b + 1
  exact Nat.succ_le_succ (Nat.count_monotone Nat.Prime hab)

/-- `primeIndex` is injective on prime numbers. -/
theorem primeIndex_injOn : Set.InjOn primeIndex {p : ℕ | p.Prime} := by
  intro p hp q hq heq
  have hcount : Nat.count Nat.Prime p = Nat.count Nat.Prime q := by
    have hval : (primeIndex p : ℕ) = (primeIndex q : ℕ) := congrArg (fun k : ℕ+ ↦ (k : ℕ)) heq
    rw [primeIndex_def, primeIndex_def] at hval
    simp only [PNat.mk_coe] at hval
    omega
  have hlt_count : ∀ {a b : ℕ}, a.Prime → a < b →
      Nat.count Nat.Prime a < Nat.count Nat.Prime b := by
    intro a b ha hab
    have hsucc : Nat.count Nat.Prime a + 1 = Nat.count Nat.Prime (a + 1) := by
      rw [Nat.count_succ, ite_eq_left ha]
    have hle : Nat.count Nat.Prime (a + 1) ≤ Nat.count Nat.Prime b :=
      Nat.count_monotone Nat.Prime hab
    omega
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · exact absurd hcount (ne_of_lt (hlt_count hp hpq))
  · rfl
  · exact absurd hcount.symm (ne_of_lt (hlt_count hq hqp))

/-- If `p` is a prime with `p ≤ N`, then its 1-based prime index is at most `π(N)`. -/
theorem primeIndex_le_primeCounting {p N : ℕ} (hp : p.Prime) (hpN : p ≤ N) :
    (primeIndex p : ℕ) ≤ Nat.primeCounting N := by
  have hsucc : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime p + 1 := by
    rw [Nat.count_succ, ite_eq_left hp]
  have hle : Nat.count Nat.Prime (p + 1) ≤ Nat.count Nat.Prime (N + 1) :=
    Nat.count_monotone Nat.Prime (Nat.succ_le_succ hpN)
  change Nat.count Nat.Prime p + 1 ≤ Nat.count Nat.Prime (N + 1)
  omega

/-! ### Geometry of Ferrers Diagrams: Height, Width, and Rectangles -/

/-- The height of a Ferrers diagram, defined as its total number of rows. -/
def height (μ : YoungDiagram) : ℕ :=
  μ.colLen 0

/-- Definition of `height`. -/
theorem height_def (μ : YoungDiagram) : height μ = μ.colLen 0 := by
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
theorem width_def (μ : YoungDiagram) : width μ = μ.rowLen 0 := by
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
  change (a, b) ∈ (rectangle i j).cells ↔ a < i ∧ b < j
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

/-! ### The Encoding $\mathcal{F} : \mathbf{N} \to \mathrm{YoungDiagram}$ -/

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

/-- The encoding $\mathcal{F} : \mathbf{N} \to \mathrm{YoungDiagram}$ mapping $n \ge 1$ to the
Ferrers diagram whose rows are the 1-based indices of the prime factors of $n$ (with multiplicity)
in weakly decreasing order. -/
noncomputable def ferrers (n : ℕ+) : YoungDiagram :=
  YoungDiagram.ofRowLens
    ((n : ℕ).primeFactorsList.reverse.map fun p ↦ (primeIndex p : ℕ))
    (ferrers_sortedGE n)

/-- Defining formula for `ferrers`. -/
theorem ferrers_eq_ofRowLens (n : ℕ+) :
    ferrers n = YoungDiagram.ofRowLens
      ((n : ℕ).primeFactorsList.reverse.map fun p ↦ (primeIndex p : ℕ))
      (ferrers_sortedGE n) := by
  rfl

/-- The list of positive row lengths of `ferrers n` is the decreasing list of 1-based prime
indices of the prime factors of `n`. -/
theorem rowLens_ferrers (n : ℕ+) :
    (ferrers n).rowLens = (n : ℕ).primeFactorsList.reverse.map fun p ↦ (primeIndex p : ℕ) := by
  rw [ferrers_eq_ofRowLens]
  refine YoungDiagram.rowLens_ofRowLens_eq_self fun k hk ↦ ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hk
  exact (primeIndex p).pos

/-- The height of `ferrers n` equals the total number of prime factors of `n` counted with
multiplicity. -/
theorem height_ferrers_eq_length_primeFactorsList (n : ℕ+) :
    height (ferrers n) = (n : ℕ).primeFactorsList.length := by
  rw [height_eq_length_rowLens, rowLens_ferrers, List.length_map, List.length_reverse]

private theorem list_map_primeIndex_inj :
    ∀ {L₁ L₂ : List ℕ},
      (∀ p ∈ L₁, p.Prime) →
      (∀ q ∈ L₂, q.Prime) →
      (L₁.map fun p ↦ (primeIndex p : ℕ)) = (L₂.map fun p ↦ (primeIndex p : ℕ)) →
      L₁ = L₂
  | [], [], _, _, _ => rfl
  | _ :: _, [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h
  | p :: ps, q :: qs, hp, hq, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      have hpq : p = q := by
        refine primeIndex_injOn (hp p List.mem_cons_self) (hq q List.mem_cons_self) ?_
        exact PNat.eq h.1
      have hps : ps = qs :=
        list_map_primeIndex_inj
          (fun a ha ↦ hp a (List.mem_cons_of_mem p ha))
          (fun b hb ↦ hq b (List.mem_cons_of_mem q hb))
          h.2
      rw [hpq, hps]

/-- Injectivity of $\mathcal{F} : \mathbf{N} \to \mathrm{YoungDiagram}$ (proved without assuming
infinitely many primes). -/
theorem ferrers_injective : Function.Injective ferrers := by
  intro a b hab
  have hrow : (ferrers a).rowLens = (ferrers b).rowLens := congrArg YoungDiagram.rowLens hab
  rw [rowLens_ferrers, rowLens_ferrers] at hrow
  have hrev : (a : ℕ).primeFactorsList.reverse = (b : ℕ).primeFactorsList.reverse := by
    refine list_map_primeIndex_inj ?_ ?_ hrow
    · intro p hp
      rw [List.mem_reverse] at hp
      exact Nat.prime_of_mem_primeFactorsList hp
    · intro q hq
      rw [List.mem_reverse] at hq
      exact Nat.prime_of_mem_primeFactorsList hq
  have hpf : (a : ℕ).primeFactorsList = (b : ℕ).primeFactorsList :=
    List.reverse_injective hrev
  apply PNat.eq
  calc
    (a : ℕ) = (a : ℕ).primeFactorsList.prod := (Nat.prod_primeFactorsList a.ne_zero).symm
    _ = (b : ℕ).primeFactorsList.prod := by rw [hpf]
    _ = (b : ℕ) := Nat.prod_primeFactorsList b.ne_zero

/-- $\mathcal{F}(1)$ is the empty Ferrers diagram. -/
@[simp]
theorem ferrers_one : ferrers 1 = ⊥ := by
  rw [ferrers_eq_ofRowLens]
  ext ⟨i, j⟩
  simp [YoungDiagram.mem_ofRowLens]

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

/-! ### Subfigures of a Rectangular Ferrers Diagram (Lemma 2) -/

private def rectSubfigureToSubset (i j : ℕ) (μ : YoungDiagram) : Finset (Fin (i + j)) :=
  Finset.univ.image fun m : Fin i ↦
    ⟨min (μ.rowLen (i - 1 - m)) j + m, by omega⟩

private theorem rectSubfigureToSubset_strictMono (i j : ℕ) (μ : YoungDiagram) :
    StrictMono fun m : Fin i ↦
      (⟨min (μ.rowLen (i - 1 - m)) j + m, by omega⟩ : Fin (i + j)) := by
  intro m₁ m₂ hm
  simp only [Fin.mk_lt_mk]
  have hanti : μ.rowLen (i - 1 - m₁) ≤ μ.rowLen (i - 1 - m₂) :=
    μ.rowLen_anti (i - 1 - m₂) (i - 1 - m₁) (by omega)
  have hm' : (m₁ : ℕ) < (m₂ : ℕ) := hm
  omega

private theorem rectSubfigureToSubset_mem_powersetCard (i j : ℕ) (μ : YoungDiagram) :
    rectSubfigureToSubset i j μ ∈ Finset.powersetCard i (Finset.univ : Finset (Fin (i + j))) := by
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.subset_univ _, ?_⟩
  rw [rectSubfigureToSubset,
    Finset.card_image_of_injective _ (rectSubfigureToSubset_strictMono i j μ).injective,
    Finset.card_univ, Fintype.card_fin]

private theorem strictMono_fin_eq_of_image_eq {n m : ℕ} {f g : Fin n → Fin m}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  by_contra hne
  have hex : ∃ k : ℕ, ∃ hk : k < n, f ⟨k, hk⟩ ≠ g ⟨k, hk⟩ := by
    by_contra hall
    push Not at hall
    apply hne
    funext ⟨k, hk⟩
    exact hall k hk
  let k₀ := Nat.find hex
  obtain ⟨hk₀, hneq₀⟩ := Nat.find_spec hex
  have hmin : ∀ k < k₀, ∀ hk : k < n, f ⟨k, hk⟩ = g ⟨k, hk⟩ := by
    intro k hk hkn
    by_contra hne'
    exact Nat.find_min hex hk ⟨hkn, hne'⟩
  have wlog_lt : ∀ (f₁ f₂ : Fin n → Fin m), StrictMono f₁ → StrictMono f₂ →
      Finset.univ.image f₁ = Finset.univ.image f₂ →
      (∀ k < k₀, ∀ hk : k < n, f₁ ⟨k, hk⟩ = f₂ ⟨k, hk⟩) →
      ¬ (f₁ ⟨k₀, hk₀⟩ < f₂ ⟨k₀, hk₀⟩) := by
    intro f₁ f₂ hf₁ hf₂ him₁₂ hmin₁₂ hlt
    have hmem : f₁ ⟨k₀, hk₀⟩ ∈ Finset.univ.image f₂ := by
      rw [← him₁₂]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨m', _, hm'⟩ := Finset.mem_image.mp hmem
    have hm'_lt : m' < ⟨k₀, hk₀⟩ := by
      by_contra hge
      have hle' : (⟨k₀, hk₀⟩ : Fin n) ≤ m' := not_lt.mp hge
      have hle_val : f₂ ⟨k₀, hk₀⟩ ≤ f₂ m' := hf₂.monotone hle'
      rw [hm'] at hle_val
      exact not_lt_of_ge hle_val hlt
    have heq_m' : f₁ m' = f₂ m' := hmin₁₂ m'.1 hm'_lt m'.2
    exact hf₁.injective.ne (ne_of_lt hm'_lt) (heq_m'.trans hm')
  rcases lt_trichotomy (f ⟨k₀, hk₀⟩) (g ⟨k₀, hk₀⟩) with hlt | heq | hgt
  · exact wlog_lt f g hf hg him hmin hlt
  · exact hneq₀ heq
  · exact wlog_lt g f hg hf him.symm (fun k hk hkn ↦ (hmin k hk hkn).symm) hgt

private theorem rectSubfigureToSubset_injOn (i j : ℕ) :
    Set.InjOn (rectSubfigureToSubset i j) (Set.Iic (rectangle i j)) := by
  intro μ₁ h₁ μ₂ h₂ heq
  simp only [Set.mem_Iic] at h₁ h₂
  rw [rectSubfigureToSubset, rectSubfigureToSubset] at heq
  have hfun := strictMono_fin_eq_of_image_eq (rectSubfigureToSubset_strictMono i j μ₁)
    (rectSubfigureToSubset_strictMono i j μ₂) heq
  refine YoungDiagram.rowLen_injective (funext fun r ↦ ?_)
  by_cases hr : r < i
  · let m : Fin i := ⟨i - 1 - r, by omega⟩
    have hm_eq := congrArg (fun f ↦ (f m : ℕ)) hfun
    dsimp only [m] at hm_eq
    have hr_idx : i - 1 - (i - 1 - r) = r := by omega
    rw [hr_idx] at hm_eq
    have hw₁ : μ₁.rowLen r ≤ j := (rowLen_le_width μ₁ r).trans (le_rectangle_iff.mp h₁).2
    have hw₂ : μ₂.rowLen r ≤ j := (rowLen_le_width μ₂ r).trans (le_rectangle_iff.mp h₂).2
    rw [Nat.min_eq_left hw₁, Nat.min_eq_left hw₂] at hm_eq
    omega
  · have hr' : i ≤ r := not_lt.mp hr
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le
          ((le_rectangle_iff.mp h₁).1.trans hr'),
        YoungDiagram.rowLen_eq_zero_of_colLen_le
          ((le_rectangle_iff.mp h₂).1.trans hr')]

private theorem orderEmb_ge_index {i m : ℕ} (e : Fin i ↪o Fin m) (k : Fin i) :
    (k : ℕ) ≤ (e k : ℕ) := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have hk' : k < i := Nat.lt_of_succ_lt hk
      have hlt : (e ⟨k, hk'⟩).1 < (e ⟨k + 1, hk⟩).1 :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') hlt)

private theorem orderEmb_add_rem_lt {i m : ℕ} (e : Fin i ↪o Fin m) (k : Fin i) :
    (e k : ℕ) + (i - 1 - (k : ℕ)) < m := by
  obtain ⟨k, hk⟩ := k
  suffices ∀ d : ℕ, ∀ (k : ℕ) (hk : k < i), i - 1 - k = d → (e ⟨k, hk⟩).1 + d < m from
    this (i - 1 - k) k hk rfl
  intro d
  induction d with
  | zero =>
      intro k hk _
      have hlt : (e ⟨k, hk⟩).1 < m := (e ⟨k, hk⟩).isLt
      omega
  | succ d ih =>
      intro k hk hd
      have hk1 : k + 1 < i := by omega
      have hlt : (e ⟨k, hk⟩).1 < (e ⟨k + 1, hk1⟩).1 :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hih : (e ⟨k + 1, hk1⟩).1 + d < m := ih (k + 1) hk1 (by omega)
      omega

private theorem orderEmb_sub_antitone {i m : ℕ} (e : Fin i ↪o Fin m) :
    Antitone fun k : Fin i ↦
      (e ⟨i - 1 - (k : ℕ), by omega⟩ : ℕ) - (i - 1 - (k : ℕ)) := by
  intro k₁ k₂ hk
  have hk' : (k₁ : ℕ) ≤ (k₂ : ℕ) := hk
  let m₂ := i - 1 - (k₂ : ℕ)
  let m₁ := i - 1 - (k₁ : ℕ)
  have hm_le : m₂ ≤ m₁ := by omega
  suffices ∀ d : ℕ, ∀ (a b : ℕ) (ha : a < i) (hb : b < i),
      a ≤ b → b - a = d → (e ⟨a, ha⟩).1 - a ≤ (e ⟨b, hb⟩).1 - b from
    this (m₁ - m₂) m₂ m₁ (by omega) (by omega) hm_le rfl
  intro d
  induction d with
  | zero =>
      intro a b ha hb hab hd
      have heq : a = b := by omega
      subst heq
      exact le_rfl
  | succ d ih =>
      intro a b ha hb hab hd
      have ha1 : a + 1 < i := by omega
      have hlt : (e ⟨a, ha⟩).1 < (e ⟨a + 1, ha1⟩).1 :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a))
      have hge : a ≤ (e ⟨a, ha⟩).1 := orderEmb_ge_index e ⟨a, ha⟩
      have hstep : (e ⟨a, ha⟩).1 - a ≤ (e ⟨a + 1, ha1⟩).1 - (a + 1) := by omega
      exact hstep.trans (ih (a + 1) b ha1 hb (by omega) (by omega))

/-- Lemma 2: the number of distinct subfigures of an $i \times j$
rectangular Ferrers diagram is $\binom{i + j}{j}$. -/
theorem ncard_Iic_rectangle (i j : ℕ) :
    (Set.Iic (rectangle i j)).ncard = Nat.choose (i + j) j := by
  have himg : rectSubfigureToSubset i j '' Set.Iic (rectangle i j) =
      (Finset.powersetCard i (Finset.univ : Finset (Fin (i + j))) :
        Set (Finset (Fin (i + j)))) := by
    ext s
    simp only [Set.mem_image, Set.mem_Iic, Finset.mem_coe, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨μ, _, rfl⟩
      have hmem := rectSubfigureToSubset_mem_powersetCard i j μ
      rw [Finset.mem_powersetCard] at hmem
      exact hmem.2
    · intro hs
      let e : Fin i ↪o Fin (i + j) := s.orderEmbOfFin hs
      let r : Fin i → ℕ := fun k ↦
        (e ⟨i - 1 - (k : ℕ), by omega⟩ : ℕ) - (i - 1 - (k : ℕ))
      have hr_anti : Antitone r := orderEmb_sub_antitone e
      let μ := YoungDiagram.ofRowLensFin r hr_anti
      have hμ : μ ≤ rectangle i j := by
        rw [le_rectangle_iff]
        refine ⟨YoungDiagram.colLen_zero_ofRowLensFin_le r hr_anti, ?_⟩
        rw [width_def]
        dsimp only [μ]
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le r hr_anti le_rfl).trans_le
            (Nat.zero_le j)
        · have h0 : (⟨0, hi⟩ : Fin i).1 = 0 := rfl
          rw [← h0, YoungDiagram.rowLen_ofRowLensFin r hr_anti ⟨0, hi⟩]
          dsimp only [r]
          have hrem := orderEmb_add_rem_lt e ⟨i - 1 - 0, by omega⟩
          omega
      refine ⟨μ, hμ, ?_⟩
      rw [rectSubfigureToSubset]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨m, rfl⟩
        have hw : μ.rowLen (i - 1 - (m : ℕ)) ≤ j :=
          (rowLen_le_width μ _).trans (le_rectangle_iff.mp hμ).2
        have hlen_m : μ.rowLen (i - 1 - (m : ℕ)) = r ⟨i - 1 - (m : ℕ), by omega⟩ :=
          YoungDiagram.rowLen_ofRowLensFin r hr_anti ⟨i - 1 - (m : ℕ), by omega⟩
        have hm_eta : (⟨i - 1 - (i - 1 - (m : ℕ)), by omega⟩ : Fin i) = m :=
          Fin.ext (by dsimp only; omega)
        have hge : (m : ℕ) ≤ (e m : ℕ) := orderEmb_ge_index e m
        have hval : ((⟨min (μ.rowLen (i - 1 - (m : ℕ))) j + (m : ℕ), by omega⟩ :
            Fin (i + j)) : ℕ) = (e m : ℕ) := by
          dsimp only
          rw [Nat.min_eq_left hw, hlen_m]
          dsimp only [r]
          rw [hm_eta]
          omega
        rw [Fin.ext hval]
        exact Finset.orderEmbOfFin_mem s hs m
      · intro hx
        have hx' : x ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact hx
        obtain ⟨m, rfl⟩ := hx'
        have hw : μ.rowLen (i - 1 - (m : ℕ)) ≤ j :=
          (rowLen_le_width μ _).trans (le_rectangle_iff.mp hμ).2
        have hlen_m : μ.rowLen (i - 1 - (m : ℕ)) = r ⟨i - 1 - (m : ℕ), by omega⟩ :=
          YoungDiagram.rowLen_ofRowLensFin r hr_anti ⟨i - 1 - (m : ℕ), by omega⟩
        have hm_eta : (⟨i - 1 - (i - 1 - (m : ℕ)), by omega⟩ : Fin i) = m :=
          Fin.ext (by dsimp only; omega)
        have hge : (m : ℕ) ≤ (e m : ℕ) := orderEmb_ge_index e m
        refine ⟨m, Fin.ext ?_⟩
        dsimp only
        rw [Nat.min_eq_left hw, hlen_m]
        dsimp only [r]
        rw [hm_eta]
        omega
  calc
    (Set.Iic (rectangle i j)).ncard =
        (rectSubfigureToSubset i j '' Set.Iic (rectangle i j)).ncard :=
      (rectSubfigureToSubset_injOn i j).ncard_image.symm
    _ = (Finset.powersetCard i (Finset.univ : Finset (Fin (i + j))) :
          Set (Finset (Fin (i + j)))).ncard := by rw [himg]
    _ = (Finset.powersetCard i (Finset.univ : Finset (Fin (i + j)))).card :=
      Set.ncard_coe_finset _
    _ = Nat.choose (i + j) i := by simp
    _ = Nat.choose (i + j) j := Nat.choose_symm_add

/-! ### Height and Width Bounds Over $\{1, 2, \dots, \lfloor x \rfloor\}$ -/

private theorem two_pow_length_le_prod :
    ∀ {L : List ℕ}, (∀ p ∈ L, 2 ≤ p) → 2 ^ L.length ≤ L.prod
  | [], _ => by simp
  | p :: ps, h => by
      have hp : 2 ≤ p := h p List.mem_cons_self
      have hps : 2 ^ ps.length ≤ ps.prod :=
        two_pow_length_le_prod fun q hq ↦ h q (List.mem_cons_of_mem p hq)
      calc
        2 ^ (p :: ps).length = 2 * 2 ^ ps.length := by simp [pow_succ']
        _ ≤ p * ps.prod := Nat.mul_le_mul hp hps
        _ = (p :: ps).prod := by simp

/-- Every prime factor is at least `2`, so $2^{\mathrm{height}(\mathcal{F}(n))} \le n$ for every
$n \in \mathbf{N}$. -/
theorem two_pow_height_le (n : ℕ+) : 2 ^ height (ferrers n) ≤ (n : ℕ) := by
  rw [height_ferrers_eq_length_primeFactorsList]
  have hle : 2 ^ (n : ℕ).primeFactorsList.length ≤ (n : ℕ).primeFactorsList.prod :=
    two_pow_length_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactorsList hp).two_le
  rwa [Nat.prod_primeFactorsList n.ne_zero] at hle

/-- For every $x \ge 1$ and $n \in \mathbf{N}$ with $n \le \lfloor x \rfloor$, the height of
$\mathcal{F}(n)$ is at most $\lfloor \lg x \rfloor$. -/
theorem height_ferrers_le_natFloor_logb {x : ℝ} (hx : 1 ≤ x) {n : ℕ+} (hn : (n : ℕ) ≤ ⌊x⌋₊) :
    height (ferrers n) ≤ ⌊Real.logb 2 x⌋₊ := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hpow : ((2 ^ height (ferrers n) : ℕ) : ℝ) ≤ x :=
    (Nat.cast_le.mpr ((two_pow_height_le n).trans hn)).trans (Nat.floor_le hx0)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hpow
  have hlog : (height (ferrers n) : ℝ) ≤ Real.logb 2 x := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos (by norm_num) _) hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
    exact h1
  exact Nat.le_floor hlog

/-- For every $x \ge 0$ and $n \in \mathbf{N}$ with $n \le \lfloor x \rfloor$, the width of
$\mathcal{F}(n)$ is at most $\pi(x)$. -/
theorem width_ferrers_le_primeCounting {x : ℝ} {n : ℕ+} (hn : (n : ℕ) ≤ ⌊x⌋₊) :
    width (ferrers n) ≤ Nat.primeCounting ⌊x⌋₊ := by
  rcases Nat.eq_zero_or_pos (width (ferrers n)) with hw0 | hwpos
  · omega
  · have hne : ferrers n ≠ ⊥ := fun hbot ↦ by
      rw [hbot, width_bot] at hwpos
      exact lt_irrefl 0 hwpos
    have hlen_pos : 0 < (ferrers n).rowLens.length := by
      rw [← height_eq_length_rowLens]
      exact Nat.pos_of_ne_zero fun hh0 ↦ hne ((height_eq_zero_iff _).mp hh0)
    have hrow0 : (ferrers n).rowLens[0] = width (ferrers n) := by
      rw [YoungDiagram.get_rowLens (h := hlen_pos), width_def]
    have hmem_rowLens : width (ferrers n) ∈ (ferrers n).rowLens := by
      rw [← hrow0]
      exact List.getElem_mem hlen_pos
    rw [rowLens_ferrers, List.mem_map] at hmem_rowLens
    obtain ⟨p, hp_rev, hp_eq⟩ := hmem_rowLens
    rw [List.mem_reverse] at hp_rev
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hp_rev
    have hp_dvd : p ∣ (n : ℕ) := Nat.dvd_of_mem_primeFactorsList hp_rev
    have hp_le : p ≤ ⌊x⌋₊ := (Nat.le_of_dvd n.pos hp_dvd).trans hn
    rw [← hp_eq]
    exact primeIndex_le_primeCounting hp hp_le

/-- For every $x \ge 1$ and $n \in \mathbf{N}$ with $n \le \lfloor x \rfloor$, $\mathcal{F}(n)$
fits inside the $\lfloor \lg x \rfloor \times \pi(x)$ rectangular Ferrers diagram. -/
theorem ferrers_le_rectangle_of_le_floor {x : ℝ} (hx : 1 ≤ x) {n : ℕ+} (hn : (n : ℕ) ≤ ⌊x⌋₊) :
    ferrers n ≤ rectangle ⌊Real.logb 2 x⌋₊ (Nat.primeCounting ⌊x⌋₊) :=
  le_rectangle_iff.mpr ⟨height_ferrers_le_natFloor_logb hx hn, width_ferrers_le_primeCounting hn⟩

/-! ### Combinatorial Inequalities and Main Bound (Theorem 1) -/

/-- For every $x \ge 1$, $\lfloor x \rfloor \le \binom{\lfloor \lg x \rfloor + \pi(x)}{\pi(x)}$.
-/
theorem natFloor_le_choose_height_width {x : ℝ} (hx : 1 ≤ x) :
    ⌊x⌋₊ ≤ Nat.choose (⌊Real.logb 2 x⌋₊ + Nat.primeCounting ⌊x⌋₊) (Nat.primeCounting ⌊x⌋₊) := by
  let h := ⌊Real.logb 2 x⌋₊
  let w := Nat.primeCounting ⌊x⌋₊
  let M : Finset ℕ := Finset.Icc 1 ⌊x⌋₊
  let embed : ℕ → YoungDiagram := fun k ↦ if hk : 0 < k then ferrers ⟨k, hk⟩ else ⊥
  have hembed : ∀ {k : ℕ} (hk : 0 < k), embed k = ferrers ⟨k, hk⟩ := fun hk ↦ by
    simp [embed, hk]
  have hinj : Set.InjOn embed (M : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc, M] at ha hb
    rw [hembed ha.1, hembed hb.1] at hab
    exact congrArg (fun u : ℕ+ ↦ (u : ℕ)) (ferrers_injective hab)
  have hsub : embed '' (M : Set ℕ) ⊆ Set.Iic (rectangle h w) := by
    rintro _ ⟨k, hk, rfl⟩
    simp only [Finset.coe_Icc, Set.mem_Icc, M] at hk
    rw [hembed hk.1, Set.mem_Iic]
    exact ferrers_le_rectangle_of_le_floor hx hk.2
  have hcard : ⌊x⌋₊ = (embed '' (M : Set ℕ)).ncard := by
    rw [hinj.ncard_image, Set.ncard_coe_finset]
    simp [M]
  calc
    ⌊x⌋₊ = (embed '' (M : Set ℕ)).ncard := hcard
    _ ≤ (Set.Iic (rectangle h w)).ncard :=
      Set.ncard_le_ncard hsub (YoungDiagram.finite_Iic (rectangle h w))
    _ = Nat.choose (h + w) w := ncard_Iic_rectangle h w

/-- For all $h, w \in \mathbb{N}$, $\binom{h + w}{w} \le (h + 1)^w$. -/
theorem choose_le_add_one_pow (h w : ℕ) : Nat.choose (h + w) w ≤ (h + 1) ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
      have hmul : (w + 1) * Nat.choose (h + (w + 1)) (w + 1) =
          (h + w + 1) * Nat.choose (h + w) w := by
        have hstep := Nat.add_one_mul_choose_eq (h + w) w
        simpa [Nat.add_assoc, Nat.mul_comm] using hstep.symm
      have hstep_le : (h + w + 1) * Nat.choose (h + w) w ≤
          ((w + 1) * (h + 1)) * (h + 1) ^ w := by
        have h1 : h + w + 1 ≤ (w + 1) * (h + 1) := by nlinarith
        exact Nat.mul_le_mul h1 ih
      have hprod : (w + 1) * Nat.choose (h + (w + 1)) (w + 1) ≤
          (w + 1) * (h + 1) ^ (w + 1) := by
        calc
          (w + 1) * Nat.choose (h + (w + 1)) (w + 1) =
              (h + w + 1) * Nat.choose (h + w) w := hmul
          _ ≤ ((w + 1) * (h + 1)) * (h + 1) ^ w := hstep_le
          _ = (w + 1) * (h + 1) ^ (w + 1) := by ring
      exact Nat.le_of_mul_le_mul_left hprod (Nat.succ_pos w)

/-- For every $x \ge 1$, $2^{\lfloor \lg x \rfloor} \le (\lfloor \lg x \rfloor + 1)^{\pi(x)}$. -/
theorem two_pow_natFloor_logb_le_add_one_pow {x : ℝ} (hx : 1 ≤ x) :
    2 ^ ⌊Real.logb 2 x⌋₊ ≤ (⌊Real.logb 2 x⌋₊ + 1) ^ Nat.primeCounting ⌊x⌋₊ := by
  have hlog0 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (b := 2) (by norm_num) hx
  have hpow : ((2 ^ ⌊Real.logb 2 x⌋₊ : ℕ) : ℝ) ≤ x := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc
      (2 : ℝ) ^ ⌊Real.logb 2 x⌋₊ = (2 : ℝ) ^ (⌊Real.logb 2 x⌋₊ : ℝ) :=
        (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 x :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hlog0)
      _ = x := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (zero_lt_one.trans_le hx)
  have h2_le_floor : 2 ^ ⌊Real.logb 2 x⌋₊ ≤ ⌊x⌋₊ := Nat.le_floor hpow
  exact h2_le_floor.trans ((natFloor_le_choose_height_width hx).trans (choose_le_add_one_pow _ _))

/-- Exact real well-definedness domain for Theorem 1 (Eq. (2)): among $x > 0$, the expression
$\lfloor \lg x \rfloor / \lg(\lfloor \lg x \rfloor + 1)$ has a positive logarithm argument and
nonzero denominator if and only if $2 \le x$. -/
theorem div_logb_domain_iff {x : ℝ} (hx : 0 < x) :
    (0 < (⌊Real.logb 2 x⌋ : ℝ) + 1 ∧ Real.logb 2 ((⌊Real.logb 2 x⌋ : ℝ) + 1) ≠ 0) ↔ 2 ≤ x := by
  constructor
  · rintro ⟨harg, hden⟩
    by_contra hlt
    push Not at hlt
    by_cases hx1 : 1 ≤ x
    · have hlog_nonneg : 0 ≤ Real.logb 2 x := Real.logb_nonneg (b := 2) (by norm_num) hx1
      have hlog_lt_one : Real.logb 2 x < 1 := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_lt_logb (by norm_num) hx hlt
      have hfloor0 : ⌊Real.logb 2 x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hlog_nonneg, hlog_lt_one⟩
      simp [hfloor0] at hden
    · push Not at hx1
      have hlog_neg : Real.logb 2 x < 0 := Real.logb_neg (by norm_num : (1 : ℝ) < 2) hx hx1
      have hfloor_lt0 : ⌊Real.logb 2 x⌋ < 0 := Int.floor_lt.mpr (by simpa using hlog_neg)
      have hle : (⌊Real.logb 2 x⌋ : ℝ) ≤ -1 := by
        have : ⌊Real.logb 2 x⌋ ≤ -1 := by omega
        exact_mod_cast this
      linarith
  · intro hx2
    have hlog1 : 1 ≤ Real.logb 2 x := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hx2
    have hfloor1 : 1 ≤ ⌊Real.logb 2 x⌋ := Int.le_floor.mpr (by exact_mod_cast hlog1)
    have hfloor_real : (1 : ℝ) ≤ (⌊Real.logb 2 x⌋ : ℝ) := by exact_mod_cast hfloor1
    have hpos : 0 < (⌊Real.logb 2 x⌋ : ℝ) + 1 := by linarith
    have hden_pos : 0 < Real.logb 2 ((⌊Real.logb 2 x⌋ : ℝ) + 1) :=
      Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by linarith)
    exact ⟨hpos, ne_of_gt hden_pos⟩

/-- Theorem 1 (Eq. (2)): for every real number $x \ge 2$ (the sharp domain on which the
expression is mathematically well-defined),
$$\pi(x) \ge \frac{\lfloor \lg x \rfloor}{\lg(\lfloor \lg x \rfloor + 1)}.$$ -/
theorem primeCounting_ge_div_logb {x : ℝ} (hx : 2 ≤ x) :
    (⌊Real.logb 2 x⌋ : ℝ) / Real.logb 2 ((⌊Real.logb 2 x⌋ : ℝ) + 1) ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hlog1 : 1 ≤ Real.logb 2 x := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hx
  have hlog0 : 0 ≤ Real.logb 2 x := zero_le_one.trans hlog1
  let h : ℕ := ⌊Real.logb 2 x⌋₊
  let w : ℕ := Nat.primeCounting ⌊x⌋₊
  have hh_cast : (⌊Real.logb 2 x⌋ : ℝ) = (h : ℝ) := by
    exact_mod_cast (Int.natCast_floor_eq_floor hlog0).symm
  have hh_pos : 1 ≤ h := Nat.le_floor (by exact_mod_cast hlog1 : ((1 : ℕ) : ℝ) ≤ Real.logb 2 x)
  have hpow_nat : 2 ^ h ≤ (h + 1) ^ w :=
    two_pow_natFloor_logb_le_add_one_pow (one_le_two.trans hx)
  have hpow_real : ((2 : ℝ) ^ h) ≤ ((h : ℝ) + 1) ^ w := by
    exact_mod_cast hpow_nat
  have hlog_ineq : (h : ℝ) ≤ (w : ℝ) * Real.logb 2 ((h : ℝ) + 1) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos (by norm_num) _) hpow_real
    rw [Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
    exact h1
  have hden_pos : 0 < Real.logb 2 ((h : ℝ) + 1) := by
    refine Real.logb_pos (by norm_num : (1 : ℝ) < 2) ?_
    have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_pos
    linarith
  rw [hh_cast]
  exact (div_le_iff₀ hden_pos).mpr hlog_ineq

/-! ### Unboundedness of the Lower Bound and Infinitude of Primes -/

/-- As $x \to \infty$, the lower bound $\lfloor \lg x \rfloor / \lg(\lfloor \lg x \rfloor + 1)$
diverges to $+\infty$. -/
theorem tendsto_ferrers_primeCounting_bound :
    Filter.Tendsto
      (fun x : ℝ ↦ (⌊Real.logb 2 x⌋ : ℝ) / Real.logb 2 ((⌊Real.logb 2 x⌋ : ℝ) + 1))
      Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.logb 2 x) Filter.atTop Filter.atTop :=
    Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)
  have hfloor_id : Filter.Tendsto (fun y : ℝ ↦ (⌊y⌋ : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun y ↦ (Int.sub_one_lt_floor y).le) ?_
    exact Filter.tendsto_atTop_add_const_right Filter.atTop (-1) Filter.tendsto_id
  have hfloor : Filter.Tendsto (fun x : ℝ ↦ (⌊Real.logb 2 x⌋ : ℝ)) Filter.atTop Filter.atTop :=
    hfloor_id.comp hlog
  suffices h : Filter.Tendsto (fun u : ℝ ↦ u / Real.logb 2 (u + 1)) Filter.atTop Filter.atTop from
    h.comp hfloor
  have hinv_tendsto :
      Filter.Tendsto (fun u : ℝ ↦ Real.logb 2 (u + 1) / u) Filter.atTop (nhds 0) := by
    have hlog_div :
        Filter.Tendsto (fun t : ℝ ↦ Real.log t / t) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hshift :
        Filter.Tendsto (fun u : ℝ ↦ (Real.log (u + 1) / (u + 1)) * ((u + 1) / u) / Real.log 2)
          Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun u : ℝ ↦ Real.log (u + 1) / (u + 1)) Filter.atTop (nhds 0) :=
        hlog_div.comp (Filter.tendsto_atTop_add_const_right Filter.atTop 1 Filter.tendsto_id)
      have h2 : Filter.Tendsto (fun u : ℝ ↦ (u + 1) / u) Filter.atTop (nhds 1) := by
        have h_one_div : Filter.Tendsto (fun u : ℝ ↦ (1 : ℝ) / u) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop Filter.tendsto_id
        have h_add := tendsto_const_nhds (x := (1 : ℝ)).add h_one_div
        rw [add_zero] at h_add
        refine h_add.congr' ?_
        filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with u hu
        field_simp [hu]
      have hmul := (h1.mul h2).div_const (Real.log 2)
      simpa using hmul
    refine hshift.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    have hu' : u ≠ 0 := ne_of_gt hu
    have hu1 : u + 1 ≠ 0 := by linarith
    rw [Real.logb]
    field_simp [hu', hu1]
  have hpos_ev : ∀ᶠ u : ℝ in Filter.atTop, 0 < Real.logb 2 (u + 1) / u := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with u hu
    have hnum : 0 < Real.logb 2 (u + 1) := Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by linarith)
    exact div_pos hnum (zero_lt_one.trans hu)
  have hinv_top :
      Filter.Tendsto (fun u : ℝ ↦ (Real.logb 2 (u + 1) / u)⁻¹) Filter.atTop Filter.atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv_tendsto hpos_ev)
  refine hinv_top.congr fun u ↦ ?_
  rw [inv_div]

/-- As $x \to \infty$, the prime counting function $\pi(x)$ diverges to $+\infty$. -/
theorem tendsto_primeCounting_floor_atTop :
    Filter.Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_ferrers_primeCounting_bound
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  exact primeCounting_ge_div_logb hx

/-- Corollary (Abstract & Section 1): there are infinitely many prime numbers (proved from
`tendsto_primeCounting_floor_atTop`, without invoking Mathlib's `Nat.infinite_setOfPred_prime`). -/
theorem infinite_primes : {p : ℕ | p.Prime}.Infinite := by
  intro hfin
  let P : Finset ℕ := hfin.toFinset
  have hbound : ∀ x : ℝ, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (P.card : ℝ) := by
    intro x
    have hcard : Nat.primeCounting ⌊x⌋₊ ≤ P.card := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      refine Finset.card_le_card fun p hp ↦ ?_
      rw [Nat.mem_primesLE] at hp
      exact hfin.mem_toFinset.mpr hp.2
    exact Nat.cast_le.mpr hcard
  have hev := (Filter.tendsto_atTop.mp tendsto_primeCounting_floor_atTop) ((P.card : ℝ) + 1)
  obtain ⟨x, hx⟩ := hev.exists
  linarith [hbound x]

end Papers.arxiv_2311_03322
