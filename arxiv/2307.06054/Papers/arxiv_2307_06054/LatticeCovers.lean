module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Gray, J. Robert Johnson, "Asymmetry of
   2-step transit probabilities in 2-coloured regular graphs", arXiv:2307.06054,
   https://arxiv.org/abs/2307.06054, DOI: https://doi.org/10.1016/j.disc.2025.114645. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Papers.arxiv_2307_06054.Defs

/-!
# Independent Exact Covers of Integer Lattices and Cubic Cover Graphs

Explicit modular, block-sum, and binary Hamming code constructions of independent exact
$r$-covers on the integer lattice graph $\mathbb{Z}^m$, local pigeonhole non-existence of
independent exact $r$-covers of $\mathbb{Z}^m$ in the range $m < r < 2m$, and an explicit
connected $40$-vertex $3$-regular graph admitting independent exact $r$-covers for every
$0 \le r \le 3$, proved under standard Lean axioms.

## Main declarations

* **Modular lattice exact covers and block-sum scaling**: `latticeCoverOne`, `latticeCoverTwo`,
  `latticeCoverSelf`, `latticeCoverTwoMul`, `isIndepExactCover_one_intLatticeGraph`,
  `isIndepExactCover_two_intLatticeGraph`, `isIndepExactCover_self_intLatticeGraph`,
  `isIndepExactCover_two_mul_intLatticeGraph`, `exists_isIndepExactCover_intLatticeGraph`,
  `latticeBlockSum`, `isIndepExactCover_preimage_latticeBlockSum`,
  `exists_isIndepExactCover_intLatticeGraph_mul`.
* **Non-existence in the open range $m < r < 2m$**:
  `not_exists_isIndepExactCover_intLatticeGraph_of_btwn`.
* **Binary Hamming code $2$-covers on $\mathbb{Z}^{2^l - 1}$**: `nonzeroBitVecEquivFin`,
  `modTwoProj`, `hammingLatticeCover`, `isIndepExactCover_hammingLatticeCover`,
  `nonempty_compl_hammingLatticeCover`,
  `exists_isIndepExactCover_two_intLatticeGraph_pow_two_sub_one`.
* **Explicit $40$-vertex $3$-regular graph with all exact $r$-covers**: `cubicMatchingPairs`,
  `cubicCoverGraph`, `isRegularOfDegree_cubicCoverGraph`, `connected_cubicCoverGraph`,
  `cubicCoverSet`, `isIndepExactCover_cubicCoverSet`, `isBalancedColoring_cubicCoverSet_three`,
  `exists_isIndepExactCover_cubicCoverGraph`.

## Source correspondence

Corresponds to `asymmetry.tex` (`arXiv:2307.06054`):
* Section 5, `\label{cover-construction}` (lines 324--373): `latticeCoverOne`, `latticeCoverTwo`,
  `latticeCoverSelf`, `latticeCoverTwoMul`, `exists_isIndepExactCover_intLatticeGraph`,
  `latticeBlockSum`, `exists_isIndepExactCover_intLatticeGraph_mul`.
* Section 5 (lines 503--513): `not_exists_isIndepExactCover_intLatticeGraph_of_btwn`.
* Section 6 (line 537): `modTwoProj`, `hammingLatticeCover`,
  `isIndepExactCover_hammingLatticeCover`,
  `exists_isIndepExactCover_two_intLatticeGraph_pow_two_sub_one`.
* Section 6 (lines 548--568): `cubicMatchingPairs`, `cubicCoverGraph`,
  `isRegularOfDegree_cubicCoverGraph`, `connected_cubicCoverGraph`, `cubicCoverSet`,
  `exists_isIndepExactCover_cubicCoverGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_06054

open SimpleGraph Combinatorics.Grid TauCeti
open scoped Finset BigOperators

/-! ### 1. Explicit Lattice Exact Covers and Block-Sum Scaling -/

section LatticeCoverConstructions

private lemma add_intAxisPoint_injective (m : ℕ) (y : Fin m → ℤ) {c : ℤ} (hc : c ≠ 0) :
    Function.Injective fun i : Fin m ↦ y + intAxisPoint m i c := by
  intro i j h; have hi := congrFun h i; by_contra hij; simp [hij, hc] at hi

private lemma disjoint_add_sub_intAxisPoint (m : ℕ) (y : Fin m → ℤ) :
    Disjoint (Finset.univ.image fun i : Fin m ↦ y + intAxisPoint m i 1)
      (Finset.univ.image fun i : Fin m ↦ y - intAxisPoint m i 1) := by
  rw [Finset.disjoint_left]; intro _ hz₁ hz₂
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz₁
  obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hz₂
  have hi := congrFun hEq i
  by_cases hij : i = j
  · subst hij; simp at hi; omega
  · simp [hij] at hi

private lemma card_neighborFinset_intLatticeGraph_filter {m : ℕ} (y : Fin m → ℤ)
    (S : Set (Fin m → ℤ)) [DecidablePred (· ∈ S)] :
    #(((intLatticeGraph m).neighborFinset y).filter (· ∈ S)) =
      #(Finset.univ.filter fun i : Fin m ↦ y + intAxisPoint m i 1 ∈ S) +
        #(Finset.univ.filter fun i : Fin m ↦ y - intAxisPoint m i 1 ∈ S) := by
  have hdisj := (disjoint_add_sub_intAxisPoint m y).mono
    (Finset.filter_subset (· ∈ S) _) (Finset.filter_subset (· ∈ S) _)
  have hsub_inj : Function.Injective fun i : Fin m ↦ y - intAxisPoint m i 1 := by
    simpa [sub_eq_add_neg] using add_intAxisPoint_injective m y (c := -1) (by decide)
  rw [intLatticeGraph_neighborFinset, intLatticeNeighbors_def, Finset.filter_union,
    Finset.card_union_of_disjoint hdisj, Finset.filter_image, Finset.filter_image,
    Finset.card_image_of_injective _ (add_intAxisPoint_injective m y one_ne_zero),
    Finset.card_image_of_injective _ hsub_inj]

private lemma isIndepSet_intLatticeGraph_iff {m : ℕ} {S : Set (Fin m → ℤ)} :
    (intLatticeGraph m).IsIndepSet S ↔ ∀ x ∈ S, ∀ i : Fin m, x + intAxisPoint m i 1 ∉ S := by
  refine ⟨fun h x hx i hx' ↦ ?_, fun h x hx y hy _ hadj ↦ ?_⟩
  · have hadj : (intLatticeGraph m).Adj x (x + intAxisPoint m i 1) := mem_intLatticeNeighbors.mp
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    exact h hx hx' hadj.ne hadj
  · rcases Finset.mem_union.mp (mem_intLatticeNeighbors.mpr hadj) with hy₁ | hy₂
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy₁; exact h x hx i hy
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy₂
      exact h (x - intAxisPoint m i 1) hy i (by simpa [sub_add_cancel] using hx)

private def weightedLatticeSum {m : ℕ} (x : Fin m → ℤ) : ℤ :=
  ∑ i : Fin m, ((i.val : ℤ) + 1) * x i

private lemma weightedLatticeSum_add_intAxisPoint {m : ℕ} (x : Fin m → ℤ) (i : Fin m) (c : ℤ) :
    weightedLatticeSum (x + intAxisPoint m i c) =
      weightedLatticeSum x + ((i.val : ℤ) + 1) * c := by
  simp [weightedLatticeSum, mul_add, Finset.sum_add_distrib, mul_ite]

private lemma sum_add_intAxisPoint {m : ℕ} (x : Fin m → ℤ) (i : Fin m) (c : ℤ) :
    (∑ j : Fin m, (x + intAxisPoint m i c) j) = (∑ j : Fin m, x j) + c := by
  simp [Finset.sum_add_distrib]

private lemma emod_eq_zero_iff_eq_zero {M z : ℤ} (hlo : -M < z) (hhi : z < M) :
    z % M = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ by simp [hz]⟩
  obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hz
  have hk : k = 0 := by nlinarith
  simp [hk]

private lemma emod_eq_zero_iff_eq_self {M z : ℤ} (hlo : 0 < z) (hhi : z < 2 * M) :
    z % M = 0 ↔ z = M := by
  have hshift : z % M = (z - M) % M := by
    conv_lhs => rw [show z = (z - M) + M by ring]
    exact Int.add_emod_right (z - M) M
  rw [hshift, emod_eq_zero_iff_eq_zero (by omega) (by omega)]; omega

private lemma card_filter_val_add_one_eq_one {m : ℕ} {t : ℤ} (h1 : 1 ≤ t) (hm : t ≤ m) :
    #(Finset.univ.filter fun i : Fin m ↦ (i.val : ℤ) + 1 = t) = 1 := by
  let i₀ : Fin m := ⟨(t - 1).toNat, by omega⟩
  have hfilter : (Finset.univ.filter fun i : Fin m ↦ (i.val : ℤ) + 1 = t) = {i₀} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, i₀]; omega
  rw [hfilter, Finset.card_singleton]

private lemma card_filter_val_add_one_eq_zero {m : ℕ} {t : ℤ} (ht : t < 1 ∨ (m : ℤ) < t) :
    #(Finset.univ.filter fun i : Fin m ↦ (i.val : ℤ) + 1 = t) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; omega

private lemma weightedModCover_isIndepSet {m : ℕ} {M : ℤ} {S : Set (Fin m → ℤ)}
    (hmM : (m : ℤ) < M) (hS : ∀ z, z ∈ S ↔ weightedLatticeSum z % M = 0) :
    (intLatticeGraph m).IsIndepSet S :=
  isIndepSet_intLatticeGraph_iff.mpr fun x hx i hx' ↦ by
    have h0 := (hS x).mp hx
    have h1 := (hS (x + intAxisPoint m i 1)).mp hx'
    rw [weightedLatticeSum_add_intAxisPoint, mul_one, ← Int.emod_add_emod, h0, zero_add,
      emod_eq_zero_iff_eq_zero (by omega) (by omega)] at h1; omega

private lemma weightedModCover_filters {m : ℕ} {M : ℤ} {S : Set (Fin m → ℤ)}
    [DecidablePred (· ∈ S)] (hmM : (m : ℤ) < M)
    (hS : ∀ z, z ∈ S ↔ weightedLatticeSum z % M = 0) {y : Fin m → ℤ} (hy : y ∉ S) :
    (Finset.univ.filter fun i : Fin m ↦ y + intAxisPoint m i 1 ∈ S) =
        (Finset.univ.filter fun i : Fin m ↦ (i.val : ℤ) + 1 = M - weightedLatticeSum y % M) ∧
      (Finset.univ.filter fun i : Fin m ↦ y - intAxisPoint m i 1 ∈ S) =
        (Finset.univ.filter fun i : Fin m ↦ (i.val : ℤ) + 1 = weightedLatticeSum y % M) := by
  have hM : 0 < M := by omega
  have hrem0 : weightedLatticeSum y % M ≠ 0 := mt (hS y).mpr hy
  have hrem_lo : 0 ≤ weightedLatticeSum y % M := Int.emod_nonneg _ hM.ne'
  have hrem_hi : weightedLatticeSum y % M < M := Int.emod_lt_of_pos _ hM
  refine ⟨?_, ?_⟩
  · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS,
      weightedLatticeSum_add_intAxisPoint, mul_one]
    rw [← Int.emod_add_emod, emod_eq_zero_iff_eq_self (by omega) (by omega)]; omega
  · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS]
    rw [sub_eq_add_neg, intAxisPoint_neg, weightedLatticeSum_add_intAxisPoint, mul_neg, mul_one,
      ← sub_eq_add_neg, ← Int.emod_sub_emod, emod_eq_zero_iff_eq_zero (by omega) (by omega)]
    omega

/-- Modular hyperplane $S_1 = \{x \in \mathbb{Z}^m : \sum_{i=1}^m i x_i \equiv 0 \pmod{2m + 1}\}$,
forming an independent exact $1$-cover of `intLatticeGraph m`. -/
def latticeCoverOne (m : ℕ) : Set (Fin m → ℤ) :=
  {x | (∑ i : Fin m, ((i.val : ℤ) + 1) * x i) % (2 * (m : ℤ) + 1) = 0}
lemma latticeCoverOne_def (m : ℕ) : latticeCoverOne m =
    {x | (∑ i : Fin m, ((i.val : ℤ) + 1) * x i) % (2 * (m : ℤ) + 1) = 0} := by rfl
@[simp, grind =] lemma mem_latticeCoverOne_iff {m : ℕ} {x : Fin m → ℤ} :
    x ∈ latticeCoverOne m ↔
      (∑ i : Fin m, ((i.val : ℤ) + 1) * x i) % (2 * (m : ℤ) + 1) = 0 := by rfl

/-- Modular hyperplane $S_2 = \{x \in \mathbb{Z}^m : \sum_{i=1}^m i x_i \equiv 0 \pmod{m + 1}\}$,
forming an independent exact $2$-cover of `intLatticeGraph m` for $1 \le m$. -/
def latticeCoverTwo (m : ℕ) : Set (Fin m → ℤ) :=
  {x | (∑ i : Fin m, ((i.val : ℤ) + 1) * x i) % ((m : ℤ) + 1) = 0}
lemma latticeCoverTwo_def (m : ℕ) : latticeCoverTwo m =
    {x | (∑ i : Fin m, ((i.val : ℤ) + 1) * x i) % ((m : ℤ) + 1) = 0} := by rfl
@[simp, grind =] lemma mem_latticeCoverTwo_iff {m : ℕ} {x : Fin m → ℤ} :
    x ∈ latticeCoverTwo m ↔
      (∑ i : Fin m, ((i.val : ℤ) + 1) * x i) % ((m : ℤ) + 1) = 0 := by rfl

/-- Coordinate-sum sublattice $S_m = \{x \in \mathbb{Z}^m : \sum_{i=1}^m x_i \equiv 0 \pmod{3}\}$,
forming an independent exact $m$-cover of `intLatticeGraph m`. -/
def latticeCoverSelf (m : ℕ) : Set (Fin m → ℤ) := {x | (∑ i : Fin m, x i) % 3 = 0}
lemma latticeCoverSelf_def (m : ℕ) :
    latticeCoverSelf m = {x | (∑ i : Fin m, x i) % 3 = 0} := by rfl
@[simp, grind =] lemma mem_latticeCoverSelf_iff {m : ℕ} {x : Fin m → ℤ} :
    x ∈ latticeCoverSelf m ↔ (∑ i : Fin m, x i) % 3 = 0 := by rfl

/-- Even-sum sublattice $S_{2m} = \{x \in \mathbb{Z}^m : \sum_{i=1}^m x_i \equiv 0 \pmod{2}\}$,
forming an independent exact $(2m)$-cover of `intLatticeGraph m`. -/
def latticeCoverTwoMul (m : ℕ) : Set (Fin m → ℤ) := {x | (∑ i : Fin m, x i) % 2 = 0}
lemma latticeCoverTwoMul_def (m : ℕ) :
    latticeCoverTwoMul m = {x | (∑ i : Fin m, x i) % 2 = 0} := by rfl
@[simp, grind =] lemma mem_latticeCoverTwoMul_iff {m : ℕ} {x : Fin m → ℤ} :
    x ∈ latticeCoverTwoMul m ↔ (∑ i : Fin m, x i) % 2 = 0 := by rfl

/-- For `1 ≤ m`, `latticeCoverOne m` is an independent exact `1`-cover of `intLatticeGraph m`. -/
theorem isIndepExactCover_one_intLatticeGraph {m : ℕ} (hm : 1 ≤ m) :
    IsIndepExactCover (intLatticeGraph m) 1 (latticeCoverOne m) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  let M : ℤ := 2 * ((1 + k : ℕ) : ℤ) + 1
  have hM : 0 < M := by positivity
  rw [isIndepExactCover_iff_card_filter]
  refine ⟨weightedModCover_isIndepSet (M := M) (by omega) fun _ ↦ Iff.rfl, fun y hy ↦ ?_⟩
  obtain ⟨hp, hm_eq⟩ := weightedModCover_filters (M := M) (by omega) (fun _ ↦ Iff.rfl) hy
  have hrem0 : weightedLatticeSum y % M ≠ 0 := hy
  have hrem_lo : 0 ≤ weightedLatticeSum y % M := Int.emod_nonneg _ hM.ne'
  have hrem_hi : weightedLatticeSum y % M < M := Int.emod_lt_of_pos _ hM
  rw [card_neighborFinset_intLatticeGraph_filter, hp, hm_eq]
  by_cases hle : weightedLatticeSum y % M ≤ ((1 + k : ℕ) : ℤ)
  · rw [card_filter_val_add_one_eq_zero (Or.inr (by omega)),
      card_filter_val_add_one_eq_one (by omega) hle]
  · rw [card_filter_val_add_one_eq_one (by omega) (by omega),
      card_filter_val_add_one_eq_zero (Or.inr (by omega))]

/-- For `1 ≤ m`, `latticeCoverTwo m` is an independent exact `2`-cover of `intLatticeGraph m`. -/
theorem isIndepExactCover_two_intLatticeGraph {m : ℕ} (hm : 1 ≤ m) :
    IsIndepExactCover (intLatticeGraph m) 2 (latticeCoverTwo m) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  let M : ℤ := ((1 + k : ℕ) : ℤ) + 1
  have hM : 0 < M := by positivity
  rw [isIndepExactCover_iff_card_filter]
  refine ⟨weightedModCover_isIndepSet (M := M) (by omega) fun _ ↦ Iff.rfl, fun y hy ↦ ?_⟩
  obtain ⟨hp, hm_eq⟩ := weightedModCover_filters (M := M) (by omega) (fun _ ↦ Iff.rfl) hy
  have hrem0 : weightedLatticeSum y % M ≠ 0 := hy
  have hrem_lo : 0 ≤ weightedLatticeSum y % M := Int.emod_nonneg _ hM.ne'
  have hrem_hi : weightedLatticeSum y % M < M := Int.emod_lt_of_pos _ hM
  rw [card_neighborFinset_intLatticeGraph_filter, hp, hm_eq,
    card_filter_val_add_one_eq_one (by omega) (by omega),
    card_filter_val_add_one_eq_one (by omega) (by omega)]

/-- For every `m : ℕ`, `latticeCoverSelf m` is an independent exact `m`-cover of
`intLatticeGraph m`. -/
theorem isIndepExactCover_self_intLatticeGraph (m : ℕ) :
    IsIndepExactCover (intLatticeGraph m) m (latticeCoverSelf m) := by
  classical
  rw [isIndepExactCover_iff_card_filter]
  refine ⟨isIndepSet_intLatticeGraph_iff.mpr fun x hx i hx' ↦ ?_, fun y hy ↦ ?_⟩
  · rw [mem_latticeCoverSelf_iff] at hx
    rw [mem_latticeCoverSelf_iff, sum_add_intAxisPoint] at hx'; omega
  · rw [mem_latticeCoverSelf_iff] at hy; rw [card_neighborFinset_intLatticeGraph_filter]
    rcases (show (∑ i : Fin m, y i) % 3 = 1 ∨ (∑ i : Fin m, y i) % 3 = 2 by omega) with h1 | h2
    · have hp := Finset.filter_eq_empty_iff.mpr fun i (_ : i ∈ Finset.univ) ↦
        show y + intAxisPoint m i 1 ∉ latticeCoverSelf m by
          rw [mem_latticeCoverSelf_iff, sum_add_intAxisPoint]; omega
      have hm_eq := Finset.filter_eq_self.mpr fun i (_ : i ∈ Finset.univ) ↦
        show y - intAxisPoint m i 1 ∈ latticeCoverSelf m by
          rw [mem_latticeCoverSelf_iff, sub_eq_add_neg, intAxisPoint_neg, sum_add_intAxisPoint]
          omega
      rw [hp, hm_eq]; simp
    · have hp := Finset.filter_eq_self.mpr fun i (_ : i ∈ Finset.univ) ↦
        show y + intAxisPoint m i 1 ∈ latticeCoverSelf m by
          rw [mem_latticeCoverSelf_iff, sum_add_intAxisPoint]; omega
      have hm_eq := Finset.filter_eq_empty_iff.mpr fun i (_ : i ∈ Finset.univ) ↦
        show y - intAxisPoint m i 1 ∉ latticeCoverSelf m by
          rw [mem_latticeCoverSelf_iff, sub_eq_add_neg, intAxisPoint_neg, sum_add_intAxisPoint]
          omega
      rw [hp, hm_eq]; simp

/-- For every `m : ℕ`, `latticeCoverTwoMul m` is an independent exact `(2 * m)`-cover of
`intLatticeGraph m`. -/
theorem isIndepExactCover_two_mul_intLatticeGraph (m : ℕ) :
    IsIndepExactCover (intLatticeGraph m) (2 * m) (latticeCoverTwoMul m) := by
  classical
  rw [isIndepExactCover_iff_card_filter]
  refine ⟨isIndepSet_intLatticeGraph_iff.mpr fun x hx i hx' ↦ ?_, fun y hy ↦ ?_⟩
  · rw [mem_latticeCoverTwoMul_iff] at hx
    rw [mem_latticeCoverTwoMul_iff, sum_add_intAxisPoint] at hx'; omega
  · rw [mem_latticeCoverTwoMul_iff] at hy; rw [card_neighborFinset_intLatticeGraph_filter]
    have hp := Finset.filter_eq_self.mpr fun i (_ : i ∈ Finset.univ) ↦
      show y + intAxisPoint m i 1 ∈ latticeCoverTwoMul m by
        rw [mem_latticeCoverTwoMul_iff, sum_add_intAxisPoint]; omega
    have hm_eq := Finset.filter_eq_self.mpr fun i (_ : i ∈ Finset.univ) ↦
      show y - intAxisPoint m i 1 ∈ latticeCoverTwoMul m by
        rw [mem_latticeCoverTwoMul_iff, sub_eq_add_neg, intAxisPoint_neg, sum_add_intAxisPoint]
        omega
    rw [hp, hm_eq]; simp [two_mul]

/-- For `2 ≤ m` and `r ∈ {0, 1, 2, m, 2 * m}`, `intLatticeGraph m` admits an independent exact
`r`-cover. -/
theorem exists_isIndepExactCover_intLatticeGraph {m r : ℕ} (hm : 2 ≤ m)
    (hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = m ∨ r = 2 * m) :
    ∃ S : Set (Fin m → ℤ), IsIndepExactCover (intLatticeGraph m) r S := by
  have hm1 : 1 ≤ m := Nat.one_le_of_lt hm
  rcases hr with rfl | rfl | rfl | hrm | hr2m
  · exact ⟨∅, isIndepExactCover_empty (intLatticeGraph m)⟩
  · exact ⟨latticeCoverOne m, isIndepExactCover_one_intLatticeGraph hm1⟩
  · exact ⟨latticeCoverTwo m, isIndepExactCover_two_intLatticeGraph hm1⟩
  · exact ⟨latticeCoverSelf m, hrm ▸ isIndepExactCover_self_intLatticeGraph m⟩
  · exact ⟨latticeCoverTwoMul m, hr2m ▸ isIndepExactCover_two_mul_intLatticeGraph m⟩

private def blockEquiv (lam m : ℕ) : Fin m × Fin lam ≃ Fin (lam * m) :=
  (Equiv.prodComm (Fin m) (Fin lam)).trans finProdFinEquiv

/-- Block-sum projection $\mathbb{Z}^{\lambda m} \to \mathbb{Z}^m$ summing the $\lambda$
coordinates in each of the $m$ coordinate blocks. -/
def latticeBlockSum (lam m : ℕ) (x : Fin (lam * m) → ℤ) (k : Fin m) : ℤ :=
  ∑ j : Fin lam, x ((Equiv.prodComm (Fin m) (Fin lam)).trans finProdFinEquiv (k, j))
lemma latticeBlockSum_def (lam m : ℕ) (x : Fin (lam * m) → ℤ) (k : Fin m) :
    latticeBlockSum lam m x k =
      ∑ j : Fin lam, x ((Equiv.prodComm (Fin m) (Fin lam)).trans finProdFinEquiv (k, j)) := by rfl

private lemma latticeBlockSum_add_intAxisPoint (lam m : ℕ) (x : Fin (lam * m) → ℤ)
    (k₀ : Fin m) (j₀ : Fin lam) (c : ℤ) :
    latticeBlockSum lam m (x + intAxisPoint (lam * m) (blockEquiv lam m (k₀, j₀)) c) =
      latticeBlockSum lam m x + intAxisPoint m k₀ c := by
  ext k
  change (∑ j : Fin lam, (x (blockEquiv lam m (k, j)) +
      intAxisPoint (lam * m) (blockEquiv lam m (k₀, j₀)) c (blockEquiv lam m (k, j)))) =
    latticeBlockSum lam m x k + intAxisPoint m k₀ c k
  simp only [intAxisPoint_apply, Finset.sum_add_distrib, (blockEquiv lam m).apply_eq_iff_eq,
    Prod.mk.injEq]
  congr 1; by_cases hk : k = k₀ <;> simp [hk]

/-- Pulling back an independent exact `r`-cover of `intLatticeGraph m` along `latticeBlockSum`
produces an independent exact `(lam * r)`-cover of `intLatticeGraph (lam * m)`. -/
theorem isIndepExactCover_preimage_latticeBlockSum {m r : ℕ} {S : Set (Fin m → ℤ)}
    (hS : IsIndepExactCover (intLatticeGraph m) r S) (lam : ℕ) :
    IsIndepExactCover (intLatticeGraph (lam * m)) (lam * r) (latticeBlockSum lam m ⁻¹' S) := by
  classical
  obtain ⟨hind, hcov⟩ := isIndepExactCover_iff_card_filter.mp hS
  rw [isIndepExactCover_iff_card_filter]
  refine ⟨isIndepSet_intLatticeGraph_iff.mpr fun x hx idx hx' ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨⟨k₀, j₀⟩, rfl⟩ := (blockEquiv lam m).surjective idx
    rw [Set.mem_preimage, latticeBlockSum_add_intAxisPoint] at hx'
    exact isIndepSet_intLatticeGraph_iff.mp hind (latticeBlockSum lam m x) hx k₀ hx'
  · rw [card_neighborFinset_intLatticeGraph_filter]
    have hcard_lift (P : Fin m → Prop) [DecidablePred P]
        (Q : Fin (lam * m) → Prop) [DecidablePred Q]
        (hPQ : ∀ k j, Q (blockEquiv lam m (k, j)) ↔ P k) :
        #(Finset.univ.filter Q) = lam * #(Finset.univ.filter P) := by
      have hbij : #(Finset.univ.filter Q) =
          #((Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin lam))) := by
        refine Finset.card_bij (fun idx _ ↦ (blockEquiv lam m).symm idx) ?_
          (fun _ _ _ _ h ↦ (blockEquiv lam m).symm.injective h) ?_
        · intro idx hidx; obtain ⟨⟨k, j⟩, rfl⟩ := (blockEquiv lam m).surjective idx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
          simp [Finset.mem_product, (hPQ k j).mp hidx]
        · rintro ⟨k, j⟩ hkj
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
            and_true] at hkj
          exact ⟨blockEquiv lam m (k, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hPQ k j).mpr hkj⟩, (blockEquiv lam m).symm_apply_apply _⟩
      rw [hbij, Finset.card_product, Finset.card_fin, Nat.mul_comm]
    have hp := hcard_lift (fun k ↦ latticeBlockSum lam m y + intAxisPoint m k 1 ∈ S)
      (fun idx ↦ y + intAxisPoint (lam * m) idx 1 ∈ latticeBlockSum lam m ⁻¹' S)
      (fun k j ↦ by rw [Set.mem_preimage, latticeBlockSum_add_intAxisPoint])
    have hm_eq := hcard_lift (fun k ↦ latticeBlockSum lam m y - intAxisPoint m k 1 ∈ S)
      (fun idx ↦ y - intAxisPoint (lam * m) idx 1 ∈ latticeBlockSum lam m ⁻¹' S)
      (fun k j ↦ by
        rw [Set.mem_preimage, sub_eq_add_neg, intAxisPoint_neg,
          latticeBlockSum_add_intAxisPoint, ← intAxisPoint_neg, ← sub_eq_add_neg])
    have hbase := hcov (latticeBlockSum lam m y) hy
    rw [card_neighborFinset_intLatticeGraph_filter] at hbase
    rw [hp, hm_eq, ← Nat.mul_add, hbase]

/-- If `intLatticeGraph m` admits an independent exact `r`-cover, then
`intLatticeGraph (lam * m)` admits an independent exact `(lam * r)`-cover for every `lam : ℕ`. -/
theorem exists_isIndepExactCover_intLatticeGraph_mul {m r : ℕ}
    (h : ∃ S : Set (Fin m → ℤ), IsIndepExactCover (intLatticeGraph m) r S) (lam : ℕ) :
    ∃ S' : Set (Fin (lam * m) → ℤ),
      IsIndepExactCover (intLatticeGraph (lam * m)) (lam * r) S' := by
  obtain ⟨S, hS⟩ := h
  exact ⟨latticeBlockSum lam m ⁻¹' S, isIndepExactCover_preimage_latticeBlockSum hS lam⟩

end LatticeCoverConstructions

/-! ### 2. Non-Existence of Exact $r$-Covers for $m < r < 2m$ -/

section LatticeCoverNonExistence

private def perpLatticeSteps {m : ℕ} (i : Fin m) : Finset (Fin m → ℤ) :=
  ((Finset.univ.erase i).image fun j : Fin m ↦ intAxisPoint m j 1) ∪
    ((Finset.univ.erase i).image fun j : Fin m ↦ -intAxisPoint m j 1)

private lemma card_perpLatticeSteps {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    #(perpLatticeSteps i) = 2 * m - 2 := by
  have hinj₁ : Function.Injective fun j : Fin m ↦ intAxisPoint m j 1 := by
    simpa using add_intAxisPoint_injective m 0 one_ne_zero
  have hinj₂ : Function.Injective fun j : Fin m ↦ -intAxisPoint m j 1 := by
    simpa using add_intAxisPoint_injective m 0 (c := -1) (by decide)
  have hd := disjoint_add_sub_intAxisPoint m 0
  simp only [zero_add, zero_sub] at hd
  have hdisj := hd.mono
    (Finset.image_mono (fun j : Fin m ↦ intAxisPoint m j 1) (Finset.erase_subset i Finset.univ))
    (Finset.image_mono (fun j : Fin m ↦ -intAxisPoint m j 1) (Finset.erase_subset i Finset.univ))
  rw [perpLatticeSteps, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injective _ hinj₂,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega

private lemma le_card_filter_perpLatticeSteps {m r : ℕ} {S : Set (Fin m → ℤ)}
    [DecidablePred (· ∈ S)] {z : Fin m → ℤ} {i : Fin m} {c : ℤ} (hc : c = 1 ∨ c = -1)
    (hz : #(((intLatticeGraph m).neighborFinset z).filter (· ∈ S)) = r)
    (hbad : z + intAxisPoint m i c ∉ S) :
    r - 1 ≤ #((perpLatticeSteps i).filter fun e ↦ z + e ∈ S) := by
  have hsub : ((intLatticeGraph m).neighborFinset z).filter (· ∈ S) ⊆
      insert (z - intAxisPoint m i c)
        (((perpLatticeSteps i).filter fun e ↦ z + e ∈ S).image (z + ·)) := by
    intro w hw; obtain ⟨hw_nb, hwS⟩ := Finset.mem_filter.mp hw
    rw [intLatticeGraph_neighborFinset, intLatticeNeighbors_def, Finset.mem_union] at hw_nb
    rcases hw_nb with hw₁ | hw₂
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw₁
      by_cases hji : j = i
      · subst hji; rcases hc with rfl | rfl
        · exact (hbad hwS).elim
        · have hneg : z + intAxisPoint m j 1 = z - intAxisPoint m j (-1) := by
            rw [← intAxisPoint_neg, sub_neg_eq_add]
          exact hneg ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨intAxisPoint m j 1, ?_, rfl⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)), hwS⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw₂
      by_cases hji : j = i
      · subst hji; rcases hc with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · have hneg : z - intAxisPoint m j 1 = z + intAxisPoint m j (-1) := by
            rw [← intAxisPoint_neg, sub_eq_add_neg]
          exact (hbad (hneg ▸ hwS)).elim
      · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨-intAxisPoint m j 1, ?_,
          (sub_eq_add_neg _ _).symm⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)),
          by simpa [sub_eq_add_neg] using hwS⟩
  have hle := (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
  rw [hz] at hle; omega

/-- For `2 ≤ m` and `m < r < 2 * m`, `intLatticeGraph m` admits no independent exact `r`-cover. -/
theorem not_exists_isIndepExactCover_intLatticeGraph_of_btwn {m r : ℕ} (hm : 2 ≤ m)
    (hlo : m < r) (hhi : r < 2 * m) :
    ¬∃ S : Set (Fin m → ℤ), IsIndepExactCover (intLatticeGraph m) r S := by
  classical
  rintro ⟨S, hS⟩; obtain ⟨hind, hcov⟩ := isIndepExactCover_iff_card_filter.mp hS
  obtain ⟨u, hu⟩ : ∃ u : Fin m → ℤ, u ∉ S := by
    by_cases h0 : (0 : Fin m → ℤ) ∈ S
    · exact ⟨0 + intAxisPoint m ⟨0, Nat.zero_lt_of_lt hm⟩ 1,
        isIndepSet_intLatticeGraph_iff.mp hind 0 h0 ⟨0, Nat.zero_lt_of_lt hm⟩⟩
    · exact ⟨0, h0⟩
  obtain ⟨v, hv_adj, hv⟩ : ∃ v ∈ intLatticeNeighbors u, v ∉ S := by
    by_contra! hall
    have hfull : ((intLatticeGraph m).neighborFinset u).filter (· ∈ S) =
        intLatticeNeighbors u := by
      rw [intLatticeGraph_neighborFinset]; exact Finset.filter_eq_self.mpr hall
    have hcard := congrArg Finset.card hfull
    rw [hcov u hu, card_intLatticeNeighbors] at hcard; omega
  obtain ⟨x, y, i, hx, hy, hxy⟩ :
      ∃ (x y : Fin m → ℤ) (i : Fin m), x ∉ S ∧ y ∉ S ∧ x = y + intAxisPoint m i 1 := by
    rw [intLatticeNeighbors_def, Finset.mem_union] at hv_adj
    rcases hv_adj with hv₁ | hv₂
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv₁
      exact ⟨u + intAxisPoint m i 1, u, i, hv, hu, rfl⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv₂
      exact ⟨u, u - intAxisPoint m i 1, i, hu, hv, (sub_add_cancel _ _).symm⟩
  let X := (perpLatticeSteps i).filter fun e ↦ x + e ∈ S
  let Y := (perpLatticeSteps i).filter fun e ↦ y + e ∈ S
  have hX : r - 1 ≤ #X := le_card_filter_perpLatticeSteps (Or.inr rfl) (hcov x hx)
    (by simpa [hxy, ← intAxisPoint_neg, add_sub_cancel_right] using hy)
  have hY : r - 1 ≤ #Y := le_card_filter_perpLatticeSteps (Or.inl rfl) (hcov y hy) (hxy ▸ hx)
  have hunion : #(X ∪ Y) ≤ 2 * m - 2 := by
    rw [← card_perpLatticeSteps hm i]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  have hinter_eq := Finset.card_union_add_card_inter X Y
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < #(X ∩ Y) by omega)
  have hxS : x + e ∈ S := (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2
  have hyS : y + e ∈ S := (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2
  have hstep : (y + e) + intAxisPoint m i 1 = x + e := by rw [hxy]; abel
  exact isIndepSet_intLatticeGraph_iff.mp hind (y + e) hyS i (hstep ▸ hxS)

end LatticeCoverNonExistence

/-! ### 3. Binary Hamming Code $2$-Covers on $\mathbb{Z}^{2^l - 1}$ -/

section HammingLatticeCover

/-- Equivalence between `NonzeroBitVec l` and `Fin (2 ^ l - 1)` witnessing coordinate indexing of
length-$(2^l - 1)$ binary Hamming codes on $\mathbb{Z}^{2^l - 1}$. -/
noncomputable def nonzeroBitVecEquivFin (l : ℕ) : NonzeroBitVec l ≃ Fin (2 ^ l - 1) :=
  Fintype.equivFinOfCardEq (card_nonzeroBitVec l)
lemma nonzeroBitVecEquivFin_def (l : ℕ) :
    nonzeroBitVecEquivFin l = Fintype.equivFinOfCardEq (card_nonzeroBitVec l) := by rfl

/-- Coordinatewise modulo-$2$ reduction of $x \in \mathbb{Z}^{2^l - 1}$ into the binary Hamming
code ambient space `NonzeroBitVec l → ZMod 2`. -/
noncomputable def modTwoProj {l : ℕ} (x : Fin (2 ^ l - 1) → ℤ) : NonzeroBitVec l → ZMod 2 :=
  fun v ↦ (x (nonzeroBitVecEquivFin l v) : ZMod 2)
lemma modTwoProj_def {l : ℕ} (x : Fin (2 ^ l - 1) → ℤ) :
    modTwoProj x = fun v ↦ (x (nonzeroBitVecEquivFin l v) : ZMod 2) := by rfl
@[simp, grind =] lemma modTwoProj_apply {l : ℕ} (x : Fin (2 ^ l - 1) → ℤ) (v : NonzeroBitVec l) :
    modTwoProj x v = (x (nonzeroBitVecEquivFin l v) : ZMod 2) := by rfl

/-- The subset of $\mathbb{Z}^{2^l - 1}$ whose coordinatewise reduction modulo $2$ belongs to
`binaryHammingCode l`. -/
def hammingLatticeCover (l : ℕ) : Set (Fin (2 ^ l - 1) → ℤ) :=
  {x | modTwoProj x ∈ binaryHammingCode l}
lemma hammingLatticeCover_def (l : ℕ) :
    hammingLatticeCover l = {x | modTwoProj x ∈ binaryHammingCode l} := by rfl
@[simp, grind =] lemma mem_hammingLatticeCover_iff {l : ℕ} {x : Fin (2 ^ l - 1) → ℤ} :
    x ∈ hammingLatticeCover l ↔ modTwoProj x ∈ binaryHammingCode l := by rfl

private lemma zmod_two_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by revert a b; decide

private lemma modTwoProj_add_intAxisPoint {l : ℕ} (x : Fin (2 ^ l - 1) → ℤ)
    (j : Fin (2 ^ l - 1)) {c : ℤ} (hc : c = 1 ∨ c = -1) :
    modTwoProj (x + intAxisPoint (2 ^ l - 1) j c) =
      modTwoProj x + Pi.single ((nonzeroBitVecEquivFin l).symm j) 1 := by
  ext v
  simp only [modTwoProj_apply, Pi.add_apply, intAxisPoint_apply, Pi.single_apply,
    ← (nonzeroBitVecEquivFin l).eq_symm_apply, Int.cast_add]
  split_ifs
  · rcases hc with rfl | rfl <;> congr 1
  · simp

private lemma mem_hammingLatticeCover_iff_parityCheck {l : ℕ} {x : Fin (2 ^ l - 1) → ℤ} :
    x ∈ hammingLatticeCover l ↔ hammingParityCheck l (modTwoProj x) = 0 := by
  rw [mem_hammingLatticeCover_iff, binaryHammingCode_def, LinearMap.mem_ker]

/-- The origin belongs to `hammingLatticeCover l` for every `l : ℕ`. -/
lemma zero_mem_hammingLatticeCover (l : ℕ) :
    (0 : Fin (2 ^ l - 1) → ℤ) ∈ hammingLatticeCover l := by
  rw [mem_hammingLatticeCover_iff_parityCheck]
  have h0 : modTwoProj (0 : Fin (2 ^ l - 1) → ℤ) = 0 := by ext v; simp
  simp [h0]

/-- For `1 ≤ l`, `hammingLatticeCover l` has nonempty complement in $\mathbb{Z}^{2^l - 1}$. -/
theorem nonempty_compl_hammingLatticeCover {l : ℕ} (hl : 1 ≤ l) :
    (hammingLatticeCover l)ᶜ.Nonempty := by
  have hlen : 0 < 2 ^ l - 1 := by
    have h2 : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl; omega
  let j₀ : Fin (2 ^ l - 1) := ⟨0, hlen⟩
  refine ⟨intAxisPoint (2 ^ l - 1) j₀ 1, fun hmem ↦ ?_⟩
  have hstep : (0 : Fin (2 ^ l - 1) → ℤ) + intAxisPoint (2 ^ l - 1) j₀ 1 ∈
      hammingLatticeCover l := by simpa using hmem
  rw [mem_hammingLatticeCover_iff_parityCheck, modTwoProj_add_intAxisPoint _ _ (Or.inl rfl),
    map_add, hammingParityCheck_single, one_smul] at hstep
  have h0 : modTwoProj (0 : Fin (2 ^ l - 1) → ℤ) = 0 := by ext v; simp
  rw [h0, map_zero, zero_add] at hstep
  exact ((nonzeroBitVecEquivFin l).symm j₀).2 hstep

/-- For `1 ≤ l`, `hammingLatticeCover l` is an independent exact `2`-cover of
`intLatticeGraph (2 ^ l - 1)`. -/
theorem isIndepExactCover_hammingLatticeCover {l : ℕ} (hl : 1 ≤ l) :
    IsIndepExactCover (intLatticeGraph (2 ^ l - 1)) 2 (hammingLatticeCover l) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [isIndepExactCover_iff_card_filter]
  refine ⟨isIndepSet_intLatticeGraph_iff.mpr fun x hx j hx' ↦ ?_, fun y hy ↦ ?_⟩
  · rw [mem_hammingLatticeCover_iff_parityCheck] at hx
    rw [mem_hammingLatticeCover_iff_parityCheck, modTwoProj_add_intAxisPoint _ _ (Or.inl rfl),
      map_add, hx, zero_add, hammingParityCheck_single, one_smul] at hx'
    exact ((nonzeroBitVecEquivFin (1 + k)).symm j).2 hx'
  · rw [mem_hammingLatticeCover_iff_parityCheck] at hy
    rw [card_neighborFinset_intLatticeGraph_filter]
    let s : NonzeroBitVec (1 + k) := ⟨hammingParityCheck (1 + k) (modTwoProj y), hy⟩
    have hsyn_eq (j : Fin (2 ^ (1 + k) - 1)) :
        hammingParityCheck (1 + k) (modTwoProj y) +
          ((nonzeroBitVecEquivFin (1 + k)).symm j).1 = 0 ↔
          j = nonzeroBitVecEquivFin (1 + k) s := by
      refine ⟨fun hsum ↦ ?_, ?_⟩
      · have hv : ((nonzeroBitVecEquivFin (1 + k)).symm j).1 = s.1 := funext fun idx ↦
          ((zmod_two_add_eq_zero_iff _ _).mp (congrFun hsum idx)).symm
        exact (nonzeroBitVecEquivFin (1 + k)).symm_apply_eq.mp (NonzeroBitVec.ext hv)
      · rintro rfl; rw [(nonzeroBitVecEquivFin (1 + k)).symm_apply_apply]
        ext idx; exact (zmod_two_add_eq_zero_iff _ _).mpr rfl
    have hp : (Finset.univ.filter fun j : Fin (2 ^ (1 + k) - 1) ↦
        y + intAxisPoint (2 ^ (1 + k) - 1) j 1 ∈ hammingLatticeCover (1 + k)) =
        {nonzeroBitVecEquivFin (1 + k) s} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        mem_hammingLatticeCover_iff_parityCheck, modTwoProj_add_intAxisPoint _ _ (Or.inl rfl),
        map_add, hammingParityCheck_single, one_smul]; exact hsyn_eq j
    have hm_eq : (Finset.univ.filter fun j : Fin (2 ^ (1 + k) - 1) ↦
        y - intAxisPoint (2 ^ (1 + k) - 1) j 1 ∈ hammingLatticeCover (1 + k)) =
        {nonzeroBitVecEquivFin (1 + k) s} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        mem_hammingLatticeCover_iff_parityCheck]
      rw [sub_eq_add_neg, intAxisPoint_neg, modTwoProj_add_intAxisPoint _ _ (Or.inr rfl),
        map_add, hammingParityCheck_single, one_smul]; exact hsyn_eq j
    rw [hp, hm_eq, Finset.card_singleton]

/-- For every `1 ≤ l`, `intLatticeGraph (2 ^ l - 1)` admits an independent exact `2`-cover
induced by `binaryHammingCode l`. -/
theorem exists_isIndepExactCover_two_intLatticeGraph_pow_two_sub_one {l : ℕ} (hl : 1 ≤ l) :
    ∃ S : Set (Fin (2 ^ l - 1) → ℤ), IsIndepExactCover (intLatticeGraph (2 ^ l - 1)) 2 S :=
  ⟨hammingLatticeCover l, isIndepExactCover_hammingLatticeCover hl⟩

end HammingLatticeCover

/-! ### 4. Explicit $40$-Vertex $3$-Regular Graph with All Exact $r$-Covers -/

section CubicCoverGraph

/-- The `10` cross-cycle matching index pairs `(i, j)` (`0`-indexed) defining the cross edges
between the two `20`-cycles of `cubicCoverGraph`. -/
def cubicMatchingPairs : Finset (Fin 20 × Fin 20) :=
  {(0, 4), (1, 11), (2, 8), (3, 17), (5, 19), (6, 16), (7, 13), (9, 15), (10, 14), (12, 18)}
lemma cubicMatchingPairs_def : cubicMatchingPairs =
    {(0, 4), (1, 11), (2, 8), (3, 17), (5, 19), (6, 16), (7, 13), (9, 15), (10, 14),
      (12, 18)} := by rfl

/-- The explicit `40`-vertex `3`-regular graph formed by two vertex-disjoint `20`-cycles on
`Bool × Fin 20` joined by the `20`-edge bipartite matching determined by `cubicMatchingPairs`. -/
def cubicCoverGraph : SimpleGraph (Bool × Fin 20) where
  Adj u v :=
    (u.1 = v.1 ∧ (cycleGraph 20).Adj u.2 v.2) ∨
      (u.1 ≠ v.1 ∧ ((u.2, v.2) ∈ cubicMatchingPairs ∨ (v.2, u.2) ∈ cubicMatchingPairs))
  symm.symm _ _ h := h.elim (fun ⟨hb, hc⟩ ↦ Or.inl ⟨hb.symm, hc.symm⟩)
    (fun ⟨hb, hm⟩ ↦ Or.inr ⟨hb.symm, hm.symm⟩)
  loopless.irrefl _ h := h.elim (fun ⟨_, hc⟩ ↦ (cycleGraph 20).loopless.irrefl _ hc)
    (fun ⟨hb, _⟩ ↦ hb rfl)

@[simp, grind =] lemma cubicCoverGraph_adj {u v : Bool × Fin 20} :
    cubicCoverGraph.Adj u v ↔
      (u.1 = v.1 ∧ (cycleGraph 20).Adj u.2 v.2) ∨
        (u.1 ≠ v.1 ∧ ((u.2, v.2) ∈ cubicMatchingPairs ∨ (v.2, u.2) ∈ cubicMatchingPairs)) := by
  rfl

/-- Decidable adjacency relation on `cubicCoverGraph`. -/
instance instDecidableRelCubicCoverGraphAdj : DecidableRel cubicCoverGraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ cubicCoverGraph_adj

/-- The `40`-vertex graph `cubicCoverGraph` is `3`-regular. -/
theorem isRegularOfDegree_cubicCoverGraph : cubicCoverGraph.IsRegularOfDegree 3 := by
  have hdeg : ∀ v : Bool × Fin 20, #(Finset.univ.filter (cubicCoverGraph.Adj v)) = 3 := by decide
  intro v
  have hnb : cubicCoverGraph.neighborFinset v = Finset.univ.filter (cubicCoverGraph.Adj v) := by
    ext u; simp
  rw [← cubicCoverGraph.card_neighborFinset_eq_degree, hnb, hdeg v]

/-- The `40`-vertex graph `cubicCoverGraph` is connected. -/
theorem connected_cubicCoverGraph : cubicCoverGraph.Connected := by
  have hcyc : (cycleGraph 20).Connected :=
    (connected_pathGraph.mpr (by omega)).mono pathGraph_le_cycleGraph
  let emb (b : Bool) : cycleGraph 20 →g cubicCoverGraph :=
    ⟨fun i ↦ (b, i), fun hadj ↦ Or.inl ⟨rfl, hadj⟩⟩
  have hreach (b : Bool) (i j : Fin 20) : cubicCoverGraph.Reachable (b, i) (b, j) :=
    (hcyc.preconnected i j).map (emb b)
  have hcross : cubicCoverGraph.Reachable (false, 0) (true, 4) := Adj.reachable (by decide)
  refine ⟨fun ⟨b₁, i⟩ ⟨b₂, j⟩ ↦ ?_⟩
  cases b₁ <;> cases b₂
  · exact hreach false i j
  · exact (hreach false i 0).trans (hcross.trans (hreach true 4 j))
  · exact (hreach true i 4).trans (hcross.symm.trans (hreach false 0 j))
  · exact hreach true i j

/-- Explicit independent exact `r`-cover subsets of `cubicCoverGraph` for `r : Fin 4`
(`r ∈ {0, 1, 2, 3}`). -/
def cubicCoverSet : Fin 4 → Finset (Bool × Fin 20)
  | ⟨0, _⟩ => ∅
  | ⟨1, _⟩ => Finset.univ.filter fun p ↦ p.2 ∈ ({3, 7, 11, 15, 19} : Finset (Fin 20))
  | ⟨2, _⟩ => Finset.univ.filter fun p ↦ p.2 ∈ ({0, 2, 5, 7, 10, 12, 15, 17} : Finset (Fin 20))
  | ⟨3, _⟩ => Finset.univ.filter fun p ↦
      (p.1 = false ∧ p.2.val % 2 = 1) ∨ (p.1 = true ∧ p.2.val % 2 = 0)

@[simp] lemma cubicCoverSet_zero : cubicCoverSet 0 = ∅ := by rfl
lemma cubicCoverSet_one : cubicCoverSet 1 =
    Finset.univ.filter fun p ↦ p.2 ∈ ({3, 7, 11, 15, 19} : Finset (Fin 20)) := by rfl
lemma cubicCoverSet_two : cubicCoverSet 2 =
    Finset.univ.filter fun p ↦ p.2 ∈ ({0, 2, 5, 7, 10, 12, 15, 17} : Finset (Fin 20)) := by rfl
lemma cubicCoverSet_three : cubicCoverSet 3 = Finset.univ.filter fun p ↦
    (p.1 = false ∧ p.2.val % 2 = 1) ∨ (p.1 = true ∧ p.2.val % 2 = 0) := by rfl

private lemma isIndepExactCover_finset_iff_filter_adj {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {S : Finset V} :
    IsIndepExactCover G r (S : Set V) ↔
      ∀ v : V, #(S.filter (G.Adj v)) = if v ∈ S then 0 else r := by
  let _ := Fintype.ofFinite V
  rw [isIndepExactCover_coe_iff]
  simp only [SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe,
    inducedDegree_eq_card_filter_adj]
  refine ⟨fun ⟨hind, hcov⟩ v ↦ ?_, fun h ↦ ⟨fun v hv u hu _ hadj ↦ ?_, fun v hv ↦ ?_⟩⟩
  · split_ifs with hv
    · exact (inducedDegree_eq_card_filter_adj G S v).symm.trans
        (inducedDegree_eq_zero_iff.mpr fun u hu hadj ↦ hind hv hu hadj.ne hadj)
    · exact hcov v hv
  · have hv0 : #(S.filter (G.Adj v)) = 0 := by simpa [hv] using h v
    exact (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hv0)) hu hadj
  · simpa [hv] using h v

/-- Each `cubicCoverSet r` (`r : Fin 4`) is an independent exact `r`-cover of
`cubicCoverGraph`. -/
theorem isIndepExactCover_cubicCoverSet (r : Fin 4) :
    IsIndepExactCover cubicCoverGraph r.val (cubicCoverSet r : Set (Bool × Fin 20)) := by
  rw [isIndepExactCover_finset_iff_filter_adj]; fin_cases r <;> decide

/-- The bipartition part `cubicCoverSet 3` and its complement form a balanced `2`-colouring of
`cubicCoverGraph` in which both colour classes are independent sets. -/
theorem isBalancedColoring_cubicCoverSet_three :
    IsBalancedColoring (cubicCoverSet 3) (cubicCoverSet 3)ᶜ ∧
      cubicCoverGraph.IsIndepSet (cubicCoverSet 3 : Set (Bool × Fin 20)) ∧
      cubicCoverGraph.IsIndepSet ((cubicCoverSet 3)ᶜ : Set (Bool × Fin 20)) := by
  have hcard : 2 * #(cubicCoverSet 3) = Fintype.card (Bool × Fin 20) := by decide
  have hcov := isIndepExactCover_cubicCoverSet 3
  refine ⟨isBalancedColoring_compl hcard, hcov.isIndepSet, fun v hv u hu _ hadj ↦ ?_⟩
  simp only [Set.mem_compl_iff, Finset.mem_coe] at hv hu
  have hsub : cubicCoverGraph.neighborFinset v ⊆ cubicCoverSet 3 := by
    rw [← inducedDegree_eq_degree_iff, isRegularOfDegree_cubicCoverGraph.degree_eq v]
    exact (isIndepExactCover_coe_iff.mp hcov).2 v hv
  exact hu (hsub ((mem_neighborFinset _ _ _).mpr hadj))

/-- For every `r ≤ 3`, `cubicCoverGraph` admits an independent exact `r`-cover. -/
theorem exists_isIndepExactCover_cubicCoverGraph {r : ℕ} (hr : r ≤ 3) :
    ∃ S : Finset (Bool × Fin 20), IsIndepExactCover cubicCoverGraph r (S : Set (Bool × Fin 20)) :=
  ⟨cubicCoverSet ⟨r, Nat.lt_succ_of_le hr⟩,
    isIndepExactCover_cubicCoverSet ⟨r, Nat.lt_succ_of_le hr⟩⟩

end CubicCoverGraph

end Papers.arxiv_2307_06054
