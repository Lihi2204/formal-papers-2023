module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v2, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04378.ContigIntervals
public import Papers.arxiv_2305_04378.PrelimBounds
public import Papers.arxiv_2305_04378.ZeroSets

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Papers.arxiv_2305_04378.ProbBounds
import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# Shared Torus Geometry, Saturation, and Asymptotic Tools for Finite L-Shaped Diagrams

This module provides the shared periodic-torus geometry, black-site union bounds, $M$-saturated
line predicates, and stochastic power reduction lemmas used across `\label{sec-L-finite}` under
standard Lean axioms:

1. **Periodic torus geometry**: `torusDist`, `torusInterval`, `torusBox`, interval-covering
   cardinality bounds (`card_le_of_inter_torusInterval_le`), and single/disjoint black-site union
   bounds (`setBernoulli_real_exists_card_subset_le`,
   `setBernoulli_real_exists_disjoint_card_subsets_le`).
2. **Asymptotic wrappers**: `stochLe_crossOriginHitTime_of_finiteLSpan_linear`,
   `isUpperPower_of_stochLe`, `isLowerPower_of_stochGe`,
   `stochGe_crossOriginHitTime_of_periodic_density_isLittleO`, and little-$o$ / divergence helpers.
3. **$M$-saturated lines and density bounds**: `IsHorizMSat`, `IsVertMSat`, `HasMSatLine`,
   periodic neighborhood containment in `torusInterval`, and the row-wise density bound
   `ncard_le_of_saturated_rows`.

## Main declarations

- `Papers.arxiv_2305_04378.torusDist`, `Papers.arxiv_2305_04378.torusInterval`,
  `Papers.arxiv_2305_04378.torusBox`,
  `Papers.arxiv_2305_04378.card_le_of_inter_torusInterval_le`.
- `Papers.arxiv_2305_04378.setBernoulli_real_exists_card_subset_le`,
  `Papers.arxiv_2305_04378.setBernoulli_real_exists_disjoint_card_subsets_le`.
- `Papers.arxiv_2305_04378.stochLe_crossOriginHitTime_of_finiteLSpan_linear`,
  `Papers.arxiv_2305_04378.isUpperPower_of_stochLe`,
  `Papers.arxiv_2305_04378.isLowerPower_of_stochGe`,
  `Papers.arxiv_2305_04378.stochGe_crossOriginHitTime_of_periodic_density_isLittleO`.
- `Papers.arxiv_2305_04378.IsHorizMSat`, `Papers.arxiv_2305_04378.IsVertMSat`,
  `Papers.arxiv_2305_04378.HasMSatLine`,
  `Papers.arxiv_2305_04378.ncard_le_of_saturated_rows`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v2`):
- `\label{sec-L-finite}` (lines 2459–2905): shared torus distance, $M$-saturation, union bounds,
  and density-to-hitting-time reductions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics BigOperators ENNReal Finset unitInterval

/-! ### 1. Periodic torus geometry and black-site union bounds -/

section TorusGeometry

/-- Periodic circular distance on $\mathbb{Z} / n \mathbb{Z}$. -/
def torusDist (n : ℕ) (a b : ℤ) : ℕ :=
  min ((a - b) % (n : ℤ)).toNat ((b - a) % (n : ℤ)).toNat

theorem torusDist_def (n : ℕ) (a b : ℤ) :
    torusDist n a b = min ((a - b) % (n : ℤ)).toNat ((b - a) % (n : ℤ)).toNat := by rfl

@[simp] theorem torusDist_self (n : ℕ) (a : ℤ) : torusDist n a a = 0 := by
  simp [torusDist_def]

theorem torusDist_comm (n : ℕ) (a b : ℤ) : torusDist n a b = torusDist n b a := by
  simp [torusDist_def, min_comm]

theorem torusDist_emod_left (n : ℕ) (a b : ℤ) : torusDist n (a % (n : ℤ)) b = torusDist n a b := by
  simp only [torusDist_def]
  have h1 : (a % (n : ℤ) - b) % (n : ℤ) = (a - b) % (n : ℤ) := by
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
  have h2 : (b - a % (n : ℤ)) % (n : ℤ) = (b - a) % (n : ℤ) := by
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
  rw [h1, h2]

theorem torusDist_emod_right (n : ℕ) (a b : ℤ) : torusDist n a (b % (n : ℤ)) = torusDist n a b := by
  rw [torusDist_comm, torusDist_emod_left, torusDist_comm]

private lemma emod_toNat_le_of_nonneg {n : ℕ} (hn : 1 ≤ n) {k : ℤ} (hk : 0 ≤ k) :
    (k % (n : ℤ)).toNat ≤ k.toNat := by
  have hn' : (0 : ℤ) < (n : ℤ) := by omega
  have h1 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k hn'.ne'
  have hq : 0 ≤ k / (n : ℤ) := Int.ediv_nonneg hk hn'.le
  have h2 : k % (n : ℤ) ≤ k := by
    rw [Int.emod_def]
    nlinarith
  omega

private lemma emod_add_toNat_le {n : ℕ} (hn : 1 ≤ n) (x y : ℤ) :
    ((x + y) % (n : ℤ)).toNat ≤ (x % (n : ℤ)).toNat + (y % (n : ℤ)).toNat := by
  have hn' : (0 : ℤ) < (n : ℤ) := by omega
  have hx0 : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x hn'.ne'
  have hy0 : 0 ≤ y % (n : ℤ) := Int.emod_nonneg y hn'.ne'
  have hsum : (x + y) % (n : ℤ) = (x % (n : ℤ) + y % (n : ℤ)) % (n : ℤ) := by
    rw [Int.add_emod]
  rw [hsum]
  have hle := emod_toNat_le_of_nonneg hn (add_nonneg hx0 hy0)
  omega

theorem torusDist_triangle {n : ℕ} (hn : 1 ≤ n) (a b c : ℤ) :
    torusDist n a c ≤ torusDist n a b + torusDist n b c := by
  rw [torusDist_def, torusDist_def, torusDist_def]
  have h1 : ((a - c) % (n : ℤ)).toNat ≤ ((a - b) % (n : ℤ)).toNat + ((b - c) % (n : ℤ)).toNat := by
    have : a - c = (a - b) + (b - c) := by ring
    rw [this]; exact emod_add_toNat_le hn _ _
  have h2 : ((c - a) % (n : ℤ)).toNat ≤ ((c - b) % (n : ℤ)).toNat + ((b - a) % (n : ℤ)).toNat := by
    have : c - a = (c - b) + (b - a) := by ring
    rw [this]; exact emod_add_toNat_le hn _ _
  have h3 : ((a - c) % (n : ℤ)).toNat ≤ ((a - b) % (n : ℤ)).toNat + ((c - b) % (n : ℤ)).toNat ∨
      ((c - a) % (n : ℤ)).toNat ≤ ((a - b) % (n : ℤ)).toNat + ((c - b) % (n : ℤ)).toNat := by
    have hn' : (0 : ℤ) < (n : ℤ) := by omega
    have hab := Int.emod_nonneg (a - b) hn'.ne'
    have hcb := Int.emod_nonneg (c - b) hn'.ne'
    have hab_lt := Int.emod_lt_of_pos (a - b) hn'
    have hcb_lt := Int.emod_lt_of_pos (c - b) hn'
    by_cases hcmp : (c - b) % (n : ℤ) ≤ (a - b) % (n : ℤ)
    · left
      have heq : (a - c) % (n : ℤ) = (a - b) % (n : ℤ) - (c - b) % (n : ℤ) := by
        have hsub : a - c = (a - b) - (c - b) := by ring
        rw [hsub, Int.sub_emod]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
    · right
      have heq : (c - a) % (n : ℤ) = (c - b) % (n : ℤ) - (a - b) % (n : ℤ) := by
        have hsub : c - a = (c - b) - (a - b) := by ring
        rw [hsub, Int.sub_emod]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
  have h4 : ((a - c) % (n : ℤ)).toNat ≤ ((b - a) % (n : ℤ)).toNat + ((b - c) % (n : ℤ)).toNat ∨
      ((c - a) % (n : ℤ)).toNat ≤ ((b - a) % (n : ℤ)).toNat + ((b - c) % (n : ℤ)).toNat := by
    have hn' : (0 : ℤ) < (n : ℤ) := by omega
    have hba := Int.emod_nonneg (b - a) hn'.ne'
    have hbc := Int.emod_nonneg (b - c) hn'.ne'
    have hba_lt := Int.emod_lt_of_pos (b - a) hn'
    have hbc_lt := Int.emod_lt_of_pos (b - c) hn'
    by_cases hcmp : (b - a) % (n : ℤ) ≤ (b - c) % (n : ℤ)
    · left
      have heq : (a - c) % (n : ℤ) = (b - c) % (n : ℤ) - (b - a) % (n : ℤ) := by
        have hsub : a - c = (b - c) - (b - a) := by ring
        rw [hsub, Int.sub_emod]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
    · right
      have heq : (c - a) % (n : ℤ) = (b - a) % (n : ℤ) - (b - c) % (n : ℤ) := by
        have hsub : c - a = (b - a) - (b - c) := by ring
        rw [hsub, Int.sub_emod]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
  omega

theorem torusDist_add_le {n : ℕ} (hn : 1 ≤ n) (a j : ℤ) :
    torusDist n a (a + j) ≤ j.natAbs := by
  rw [torusDist_def]
  have h1 : a - (a + j) = -j := by ring
  have h2 : a + j - a = j := by ring
  rw [h1, h2]
  by_cases hj : 0 ≤ j
  · have := emod_toNat_le_of_nonneg hn hj
    omega
  · have hj' : 0 ≤ -j := by omega
    have := emod_toNat_le_of_nonneg hn hj'
    omega

theorem torusDist_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {a b : ℤ} :
    torusDist n a b = 0 ↔ a % (n : ℤ) = b % (n : ℤ) := by
  rw [torusDist_def]
  have hn' : (0 : ℤ) < (n : ℤ) := by omega
  have h1 := Int.emod_nonneg (a - b) hn'.ne'
  have h2 := Int.emod_nonneg (b - a) hn'.ne'
  constructor
  · intro h
    rcases min_eq_iff.mp h with ⟨hl, _⟩ | ⟨hr, _⟩
    · have hz : (a - b) % (n : ℤ) = 0 := by omega
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hz
    · have hz : (b - a) % (n : ℤ) = 0 := by omega
      exact (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hz).symm
  · intro heq
    have hz : (a - b) % (n : ℤ) = 0 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq
    rw [hz]; simp

/-- Periodic interval of length `len` starting at `start` modulo `n`. -/
def torusInterval (n : ℕ) (start : ℤ) (len : ℕ) : Finset ℤ :=
  (Finset.range len).image fun (j : ℕ) ↦ (start + (j : ℤ)) % (n : ℤ)

theorem torusInterval_def (n : ℕ) (start : ℤ) (len : ℕ) :
    torusInterval n start len =
      (Finset.range len).image fun (j : ℕ) ↦ (start + (j : ℤ)) % (n : ℤ) := by
  rfl

theorem mem_torusInterval {n : ℕ} {start x : ℤ} {len : ℕ} :
    x ∈ torusInterval n start len ↔ ∃ j < len, (start + (j : ℤ)) % (n : ℤ) = x := by
  simp [torusInterval_def]

theorem card_torusInterval_le (n : ℕ) (start : ℤ) (len : ℕ) :
    #(torusInterval n start len) ≤ len := by
  rw [torusInterval_def]
  exact Finset.card_image_le.trans (by simp)

theorem torusInterval_subset_Ico {n : ℕ} (hn : 1 ≤ n) (start : ℤ) (len : ℕ) :
    torusInterval n start len ⊆ Finset.Ico (0 : ℤ) n := by
  intro x hx
  rw [mem_torusInterval] at hx
  rcases hx with ⟨j, _, rfl⟩
  rw [Finset.mem_Ico]
  have hn' : (0 : ℤ) < (n : ℤ) := by omega
  exact ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩

theorem torusInterval_mono_len (n : ℕ) (start : ℤ) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    torusInterval n start l₁ ⊆ torusInterval n start l₂ := by
  intro x hx
  rw [mem_torusInterval] at hx ⊢
  rcases hx with ⟨j, hj, rfl⟩
  exact ⟨j, lt_of_lt_of_le hj h, rfl⟩

theorem torusInterval_emod_start (n : ℕ) (start : ℤ) (len : ℕ) :
    torusInterval n (start % (n : ℤ)) len = torusInterval n start len := by
  ext x
  simp only [mem_torusInterval]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

theorem mem_torusInterval_of_torusDist_le {n d : ℕ} (hn : 1 ≤ n) {a b : ℤ}
    (h : torusDist n a b ≤ d) :
    b % (n : ℤ) ∈ torusInterval n (a - (d : ℤ)) (2 * d + 1) := by
  rw [torusDist_def] at h
  rw [mem_torusInterval]
  have hn' : (0 : ℤ) < (n : ℤ) := by omega
  rcases le_or_gt ((a - b) % (n : ℤ)).toNat ((b - a) % (n : ℤ)).toNat with hmin | hmin
  · rw [min_eq_left hmin] at h
    let k := ((a - b) % (n : ℤ)).toNat
    have hk : k ≤ d := h
    have hk_eq : (k : ℤ) = (a - b) % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
    refine ⟨d - k, by omega, ?_⟩
    have hsub : a - (d : ℤ) + ((d - k : ℕ) : ℤ) = a - (k : ℤ) := by omega
    rw [hsub, hk_eq, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    have hsimp : a - (a - b) = b := by ring
    rw [hsimp]
  · rw [min_eq_right hmin.le] at h
    let k := ((b - a) % (n : ℤ)).toNat
    have hk : k ≤ d := h
    have hk_eq : (k : ℤ) = (b - a) % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
    refine ⟨d + k, by omega, ?_⟩
    have hadd : a - (d : ℤ) + ((d + k : ℕ) : ℤ) = a + (k : ℤ) := by omega
    rw [hadd, hk_eq, Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have hsimp : a + (b - a) = b := by ring
    rw [hsimp]

theorem torusDist_le_of_mem_torusInterval {n len : ℕ} (hn : 1 ≤ n) (hlen : 1 ≤ len)
    {start x y : ℤ} (hx : x ∈ torusInterval n start len) (hy : y ∈ torusInterval n start len) :
    torusDist n x y ≤ len - 1 := by
  rw [mem_torusInterval] at hx hy
  rcases hx with ⟨i, hi, rfl⟩
  rcases hy with ⟨j, hj, rfl⟩
  rw [torusDist_emod_left, torusDist_emod_right]
  have h1 : start + (j : ℤ) = (start + (i : ℤ)) + ((j : ℤ) - (i : ℤ)) := by ring
  rw [h1]
  have hle := torusDist_add_le hn (start + (i : ℤ)) ((j : ℤ) - (i : ℤ))
  omega

/-- Covering bound: if every periodic interval of length $M \ge 1$ contains at most $k$ points of
$S \subseteq [0, n)$, then $|S| \le (n / M + 1) k$. -/
theorem card_le_of_inter_torusInterval_le {n M k : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    {S : Finset ℤ} (hS : S ⊆ Finset.Ico (0 : ℤ) n)
    (hbound : ∀ s ∈ Finset.Ico (0 : ℤ) n, #(S ∩ torusInterval n s M) ≤ k) :
    #S ≤ (n / M + 1) * k := by
  have hsub : S ⊆ (Finset.range (n / M + 1)).biUnion
      fun b ↦ S ∩ torusInterval n (((b * M : ℕ) : ℤ) % (n : ℤ)) M := by
    intro x hx
    have hxI := Finset.mem_Ico.mp (hS hx)
    let u : ℕ := x.toNat
    have hu_eq : (u : ℤ) = x := Int.toNat_of_nonneg hxI.1
    have hu_lt : u < n := by omega
    refine Finset.mem_biUnion.mpr ⟨u / M, Finset.mem_range.mpr ?_, Finset.mem_inter.mpr ⟨hx, ?_⟩⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right hu_lt.le)
    · rw [torusInterval_emod_start, mem_torusInterval]
      refine ⟨u % M, Nat.mod_lt u hM, ?_⟩
      have hdiv : (u / M) * M + u % M = u := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod u M
      have heq : (((u / M) * M : ℕ) : ℤ) + ((u % M : ℕ) : ℤ) = x := by omega
      rw [heq, Int.emod_eq_of_lt hxI.1 hxI.2]
  calc
    #S ≤ #((Finset.range (n / M + 1)).biUnion
          fun b ↦ S ∩ torusInterval n (((b * M : ℕ) : ℤ) % (n : ℤ)) M) := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ Finset.range (n / M + 1),
          #(S ∩ torusInterval n (((b * M : ℕ) : ℤ) % (n : ℤ)) M) :=
        Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ Finset.range (n / M + 1), k := by
        refine Finset.sum_le_sum fun b _ ↦ hbound _ ?_
        rw [Finset.mem_Ico]
        have hn' : (0 : ℤ) < (n : ℤ) := by omega
        exact ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩
    _ = (n / M + 1) * k := by simp

/-- Periodic $L \times L$ box in $B_n$ with lower-left corner $(x_0, y_0)$. -/
def torusBox (n : ℕ) (x₀ y₀ : ℤ) (L : ℕ) : Finset (ℤ × ℤ) :=
  torusInterval n x₀ L ×ˢ torusInterval n y₀ L

theorem torusBox_def (n : ℕ) (x₀ y₀ : ℤ) (L : ℕ) :
    torusBox n x₀ y₀ L = torusInterval n x₀ L ×ˢ torusInterval n y₀ L := by rfl

theorem mem_torusBox {n : ℕ} {x₀ y₀ : ℤ} {L : ℕ} {z : ℤ × ℤ} :
    z ∈ torusBox n x₀ y₀ L ↔
      z.1 ∈ torusInterval n x₀ L ∧ z.2 ∈ torusInterval n y₀ L := by
  simp [torusBox_def]

theorem card_torusBox_le (n : ℕ) (x₀ y₀ : ℤ) (L : ℕ) :
    #(torusBox n x₀ y₀ L) ≤ L ^ 2 := by
  rw [torusBox_def, Finset.card_product, sq]
  exact Nat.mul_le_mul (card_torusInterval_le n x₀ L) (card_torusInterval_le n y₀ L)

theorem torusBox_subset_latticeBox2D {n : ℕ} (hn : 1 ≤ n) (x₀ y₀ : ℤ) (L : ℕ) :
    torusBox n x₀ y₀ L ⊆ latticeBox2D n := by
  intro z hz
  rw [mem_torusBox] at hz
  rw [latticeBox2D_def, Finset.mem_product]
  exact ⟨torusInterval_subset_Ico hn x₀ L hz.1, torusInterval_subset_Ico hn y₀ L hz.2⟩

/-- Union bound for finding $k$ black sites inside a finite set $F$:
$\mathbb{P}(\exists K \subseteq F,\; |K| = k \land K \subseteq \xi_0) \le |F|^k p^k$. -/
theorem setBernoulli_real_exists_card_subset_le {ι : Type*} (F : Finset ι) (k : ℕ)
    (p : unitInterval) :
    (setBer((Set.univ : Set ι), p)).real
        {ξ₀ : Set ι | ∃ K : Finset ι, K ⊆ F ∧ #K = k ∧ (K : Set ι) ⊆ ξ₀} ≤
      (#F : ℝ) ^ k * (p : ℝ) ^ k := by
  classical
  let P : Finset (Finset ι) := F.powersetCard k
  have heq : {ξ₀ : Set ι | ∃ K : Finset ι, K ⊆ F ∧ #K = k ∧ (K : Set ι) ⊆ ξ₀} =
      ⋃ K ∈ P, {ξ₀ : Set ι | (K : Set ι) ⊆ ξ₀} := by
    ext ξ₀
    simp only [P, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, exists_prop]
    exact ⟨fun ⟨K, h1, h2, h3⟩ ↦ ⟨K, ⟨h1, h2⟩, h3⟩, fun ⟨K, ⟨h1, h2⟩, h3⟩ ↦ ⟨K, h1, h2, h3⟩⟩
  rw [heq]
  have hm := measure_biUnion_finset_le (μ := setBer((Set.univ : Set ι), p)) P
    (fun K ↦ {ξ₀ : Set ι | (K : Set ι) ⊆ ξ₀})
  have hfin : ∑ K ∈ P, (setBer((Set.univ : Set ι), p)) {ξ₀ : Set ι | (K : Set ι) ⊆ ξ₀} ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne
  have hsum : (setBer((Set.univ : Set ι), p)).real
      (⋃ K ∈ P, {ξ₀ : Set ι | (K : Set ι) ⊆ ξ₀}) ≤
      ∑ K ∈ P, (setBer((Set.univ : Set ι), p)).real {ξ₀ : Set ι | (K : Set ι) ⊆ ξ₀} := by
    calc
      (setBer((Set.univ : Set ι), p)).real (⋃ K ∈ P, {ξ₀ : Set ι | (K : Set ι) ⊆ ξ₀})
        ≤ (∑ K ∈ P, (setBer((Set.univ : Set ι), p)) {ξ₀ : Set ι | (K : Set ι) ⊆ ξ₀}).toReal :=
          ENNReal.toReal_mono hfin hm
      _ = ∑ K ∈ P, (setBer((Set.univ : Set ι), p)).real {ξ₀ : Set ι | (K : Set ι) ⊆ ξ₀} :=
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
  have hterm : ∀ K ∈ P,
      (setBer((Set.univ : Set ι), p)).real {ξ₀ : Set ι | (K : Set ι) ⊆ ξ₀} = (p : ℝ) ^ k := by
    intro K hK
    rw [setBernoulli_real_subset_finset p (Set.subset_univ _),
      (Finset.mem_powersetCard.mp hK).2]
  have hcardP : (#P : ℝ) ≤ (#F : ℝ) ^ k := by
    have hnat : #P ≤ (#F) ^ k := by
      rw [Finset.card_powersetCard]
      exact (Nat.choose_le_descFactorial (#F) k).trans (Nat.descFactorial_le_pow (#F) k)
    exact_mod_cast hnat
  calc
    (setBer((Set.univ : Set ι), p)).real (⋃ K ∈ P, {ξ₀ : Set ι | (K : Set ι) ⊆ ξ₀})
      ≤ ∑ K ∈ P, (setBer((Set.univ : Set ι), p)).real {ξ₀ : Set ι | (K : Set ι) ⊆ ξ₀} := hsum
    _ = ∑ _K ∈ P, (p : ℝ) ^ k := Finset.sum_congr rfl hterm
    _ = (#P : ℝ) * (p : ℝ) ^ k := by simp [nsmul_eq_mul]
    _ ≤ (#F : ℝ) ^ k * (p : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hcardP (pow_nonneg (unitInterval.nonneg p) k)

/-- Union bound for finding pairwise disjoint black subsets $K_i \subseteq F_i$ of cardinalities
$d_i$ ($i \in \mathrm{Fin}\, m$): probability is at most
$\bigl(\prod_i |F_i|^{d_i}\bigr) p^{\sum_i d_i}$. -/
theorem setBernoulli_real_exists_disjoint_card_subsets_le {ι : Type*} {m : ℕ}
    (F : Fin m → Finset ι) (d : Fin m → ℕ) (p : unitInterval) :
    (setBer((Set.univ : Set ι), p)).real
        {ξ₀ : Set ι | ∃ K : Fin m → Finset ι,
          (∀ i, K i ⊆ F i ∧ #(K i) = d i ∧ (K i : Set ι) ⊆ ξ₀) ∧
          Pairwise fun i j ↦ Disjoint (K i) (K j)} ≤
      (∏ i : Fin m, (#(F i) : ℝ) ^ (d i)) * (p : ℝ) ^ (∑ i : Fin m, d i) := by
  classical
  let P : Finset (Fin m → Finset ι) :=
    (Fintype.piFinset fun i ↦ (F i).powersetCard (d i)).filter
      fun K ↦ Pairwise fun i j ↦ Disjoint (K i) (K j)
  have hsub : {ξ₀ : Set ι | ∃ K : Fin m → Finset ι,
      (∀ i, K i ⊆ F i ∧ #(K i) = d i ∧ (K i : Set ι) ⊆ ξ₀) ∧
      Pairwise fun i j ↦ Disjoint (K i) (K j)} ⊆
      ⋃ K ∈ P, {ξ₀ : Set ι | ((Finset.univ.biUnion K : Finset ι) : Set ι) ⊆ ξ₀} := by
    intro ξ₀ ⟨K, hK, hdisj⟩
    refine Set.mem_iUnion₂.mpr ⟨K, ?_, ?_⟩
    · rw [Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun i ↦ Finset.mem_powersetCard.mpr ⟨(hK i).1, (hK i).2.1⟩, hdisj⟩
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_biUnion] at hx
      rcases hx with ⟨i, _, hxi⟩
      exact (hK i).2.2 (Finset.mem_coe.mpr hxi)
  have hfin : ∑ K ∈ P, (setBer((Set.univ : Set ι), p))
      {ξ₀ : Set ι | ((Finset.univ.biUnion K : Finset ι) : Set ι) ⊆ ξ₀} ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne
  have hsum : (setBer((Set.univ : Set ι), p)).real
      (⋃ K ∈ P, {ξ₀ : Set ι | ((Finset.univ.biUnion K : Finset ι) : Set ι) ⊆ ξ₀}) ≤
      ∑ K ∈ P, (setBer((Set.univ : Set ι), p)).real
        {ξ₀ : Set ι | ((Finset.univ.biUnion K : Finset ι) : Set ι) ⊆ ξ₀} := by
    calc
      (setBer((Set.univ : Set ι), p)).real
          (⋃ K ∈ P, {ξ₀ : Set ι | ((Finset.univ.biUnion K : Finset ι) : Set ι) ⊆ ξ₀})
        ≤ (∑ K ∈ P, (setBer((Set.univ : Set ι), p))
            {ξ₀ : Set ι | ((Finset.univ.biUnion K : Finset ι) : Set ι) ⊆ ξ₀}).toReal :=
          ENNReal.toReal_mono hfin (measure_biUnion_finset_le P _)
      _ = ∑ K ∈ P, (setBer((Set.univ : Set ι), p)).real
            {ξ₀ : Set ι | ((Finset.univ.biUnion K : Finset ι) : Set ι) ⊆ ξ₀} :=
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
  have hterm : ∀ K ∈ P, (setBer((Set.univ : Set ι), p)).real
      {ξ₀ : Set ι | ((Finset.univ.biUnion K : Finset ι) : Set ι) ⊆ ξ₀} =
      (p : ℝ) ^ (∑ i : Fin m, d i) := by
    intro K hK
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hK
    rw [setBernoulli_real_subset_finset p (Set.subset_univ _),
      Finset.card_biUnion (fun i _ j _ hij ↦ hK.2 hij)]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mem_powersetCard.mp (hK.1 i)).2
  have hcardP : (#P : ℝ) ≤ ∏ i : Fin m, (#(F i) : ℝ) ^ (d i) := by
    have hnat : #P ≤ ∏ i : Fin m, (#(F i)) ^ (d i) := by
      calc
        #P ≤ #(Fintype.piFinset fun i ↦ (F i).powersetCard (d i)) := Finset.card_filter_le _ _
        _ = ∏ i : Fin m, #((F i).powersetCard (d i)) := Fintype.card_piFinset _
        _ ≤ ∏ i : Fin m, (#(F i)) ^ (d i) := Finset.prod_le_prod fun i _ ↦ by
            rw [Finset.card_powersetCard]
            exact (Nat.choose_le_descFactorial _ _).trans (Nat.descFactorial_le_pow _ _)
    exact_mod_cast hnat
  calc
    (setBer((Set.univ : Set ι), p)).real
        {ξ₀ : Set ι | ∃ K : Fin m → Finset ι,
          (∀ i, K i ⊆ F i ∧ #(K i) = d i ∧ (K i : Set ι) ⊆ ξ₀) ∧
          Pairwise fun i j ↦ Disjoint (K i) (K j)}
      ≤ (setBer((Set.univ : Set ι), p)).real
          (⋃ K ∈ P, {ξ₀ : Set ι | ((Finset.univ.biUnion K : Finset ι) : Set ι) ⊆ ξ₀}) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ ∑ K ∈ P, (setBer((Set.univ : Set ι), p)).real
          {ξ₀ : Set ι | ((Finset.univ.biUnion K : Finset ι) : Set ι) ⊆ ξ₀} := hsum
    _ = ∑ _K ∈ P, (p : ℝ) ^ (∑ i : Fin m, d i) := Finset.sum_congr rfl hterm
    _ = (#P : ℝ) * (p : ℝ) ^ (∑ i : Fin m, d i) := by simp [nsmul_eq_mul]
    _ ≤ (∏ i : Fin m, (#(F i) : ℝ) ^ (d i)) * (p : ℝ) ^ (∑ i : Fin m, d i) :=
      mul_le_mul_of_nonneg_right hcardP (pow_nonneg (unitInterval.nonneg p) _)

end TorusGeometry

/-! ### 2. Asymptotic wrappers for finite-L upper and lower bounds -/

section AsymptoticWrappers

/-- Helper converting linear-time high-probability box spanning for all $n \gg p^{-\gamma}$ into
$T \lesssim p^{-\gamma}$. -/
theorem stochLe_crossOriginHitTime_of_finiteLSpan_linear {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z)
    {ρ C : ℕ} {γ : ℝ} (hC : 1 ≤ C) (hγ : 0 < γ)
    (hspan : ∀ n : unitInterval → ℕ,
      (fun p : unitInterval ↦ (p : ℝ) ^ (-γ)) =o[smallProbFilter] (fun p ↦ (n p : ℝ)) →
      WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ↦ {ξ₀ | IsBoxSpannedAt Z ρ (n p) (C * n p) ξ₀})) :
    StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) (fun p ↦ (p : ℝ) ^ (-γ)) := by
  have hmX : ∀ p : unitInterval, Measurable (fun ξ₀ : Set (ℤ × ℤ) ↦
      (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) :=
    fun _ ↦ (measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-γ) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _
  rw [stochLe_iff_withHighProb_le hmX ha_pos]
  intro t ht_pos ho
  let n : unitInterval → ℕ := fun p ↦ ⌊t p / (C : ℝ)⌋₊
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have ht_top : Tendsto t smallProbFilter atTop := by
    rw [tendsto_atTop]; intro B
    filter_upwards [(tendsto_rpow_neg_atTop_smallProbFilter hγ).eventually_ge_atTop (max B 0),
      ho.bound zero_lt_one, ha_pos, ht_pos] with p hpB hb hpa hpt
    rw [one_mul, Real.norm_of_nonneg hpa.le, Real.norm_of_nonneg hpt.le] at hb
    exact (le_max_left B 0).trans (hpB.trans hb)
  have hn_o : (fun p : unitInterval ↦ (p : ℝ) ^ (-γ)) =o[smallProbFilter]
      (fun p ↦ (n p : ℝ)) := by
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [ha_pos, ht_pos, ht_top.eventually_ge_atTop (2 * (C : ℝ)),
      ho.bound (by positivity : 0 < ε / (2 * (C : ℝ)))] with p hpa hpt htp_ge hb
    rw [Real.norm_of_nonneg hpa.le, Real.norm_of_nonneg hpt.le] at hb
    have hdiv_ge : 2 ≤ t p / (C : ℝ) := (le_div_iff₀ hC_pos).mpr (by linarith)
    have hfl : t p / (C : ℝ) < (n p : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn_ge : t p / (2 * (C : ℝ)) ≤ (n p : ℝ) := by
      have hhalf : t p / (2 * (C : ℝ)) = (t p / (C : ℝ)) / 2 := by field_simp
      linarith
    rw [Real.norm_of_nonneg hpa.le, Real.norm_of_nonneg (Nat.cast_nonneg (n p))]
    exact (hb.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hn_ge hε.le)
  have hn1 : ∀ᶠ p in smallProbFilter, 1 ≤ n p := by
    filter_upwards [ht_top.eventually_ge_atTop (C : ℝ)] with p htp
    exact Nat.le_floor ((le_div_iff₀ hC_pos).mpr (by push_cast; linarith))
  have hhit := withHighProb_crossOriginHitTime_le_of_isBoxSpannedAt hZ (C := (C : ℝ)) hn1
    (Eventually.of_forall fun p ↦ by push_cast; linarith) (hspan n hn_o)
  refine hhit.mono ?_
  filter_upwards [ht_pos] with p hpt ξ₀ hle
  refine hle.mono le_rfl ?_
  have hfl : (n p : ℝ) ≤ t p / (C : ℝ) := Nat.floor_le (div_nonneg hpt.le hC_pos.le)
  exact (mul_le_mul_of_nonneg_left hfl hC_pos.le).trans_eq (mul_div_cancel₀ _ hC_pos.ne')

/-- Helper converting $T \lesssim p^{-\gamma}$ ($\gamma > 0$) into `IsUpperPower Z ρ γ`. -/
theorem isUpperPower_of_stochLe {Z : Set (ℕ × ℕ)} {ρ : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hle : StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) (fun p ↦ (p : ℝ) ^ (-γ))) :
    IsUpperPower Z ρ γ := by
  rw [isUpperPower_def]
  refine ⟨hγ, fun ε hε ↦ ?_⟩
  rw [stochLe_def] at hle ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hle
    (Eventually.of_forall fun _ ↦ limsup_measureReal_nonneg_smallProbFilter _) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
  refine limsup_measureReal_mono_smallProbFilter
    (eventually_pos_smallProbFilter.mono fun p hp _ hω ↦ hω.mono le_rfl ?_)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (by linarith)) hc.le

/-- Helper converting $T \gtrsim p^{-\gamma}$ ($\gamma > 0$) into `IsLowerPower Z ρ γ`. -/
theorem isLowerPower_of_stochGe {Z : Set (ℕ × ℕ)} {ρ : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hge : StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) (fun p ↦ (p : ℝ) ^ (-γ))) :
    IsLowerPower Z ρ γ := by
  rw [isLowerPower_def]
  refine ⟨hγ, fun ε hε ↦ hge.mono_scale (eventually_pos_smallProbFilter.mono fun p hp ↦ ?_)⟩
  exact Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (by linarith)

/-- Helper converting vanishing periodic density for all $n \to \infty$ with $n = o(p^{-\gamma})$
into $T \gtrsim p^{-\gamma}$. -/
theorem stochGe_crossOriginHitTime_of_periodic_density_isLittleO {Z : Set (ℕ × ℕ)} {ρ : ℕ}
    (hρ : 1 ≤ ρ) {γ : ℝ} (hγ : 0 < γ)
    (hdens : ∀ n : unitInterval → ℕ,
      Tendsto (fun p : unitInterval ↦ (n p : ℝ)) smallProbFilter atTop →
      (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter] (fun p ↦ (p : ℝ) ^ (-γ)) →
      ∀ ε > 0, Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ | ε * (n p : ℝ) ^ 2 ≤ ((crossGrowthPeriodicInf Z ρ (n p) ξ₀).ncard : ℝ)})
        smallProbFilter (nhds 0)) :
    StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞)) (fun p ↦ (p : ℝ) ^ (-γ)) := by
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < (p : ℝ) ^ (-γ) :=
    eventually_pos_smallProbFilter.mono fun p hp ↦ Real.rpow_pos_of_pos hp _
  rw [stochGe_iff_tendsto_prob_le ha_pos]
  intro t ht_nn ho
  let s : unitInterval → ℝ := fun p ↦ max (t p) ((p : ℝ) ^ (-(γ / 2)))
  let n : unitInterval → ℕ := fun p ↦ ⌈2 * (ρ : ℝ) * s p⌉₊ + 1
  have hρ_pos : (0 : ℝ) < 2 * (ρ : ℝ) := by positivity
  have hs_top : Tendsto s smallProbFilter atTop := by
    refine tendsto_atTop_mono (fun p ↦ le_max_right _ _) ?_
    exact tendsto_rpow_neg_atTop_smallProbFilter (half_pos hγ)
  have hn_top : Tendsto (fun p : unitInterval ↦ (n p : ℝ)) smallProbFilter atTop := by
    rw [tendsto_atTop]; intro B
    filter_upwards [hs_top.eventually_ge_atTop (max B 0 / (2 * (ρ : ℝ)))] with p hp
    have h1 : max B 0 ≤ 2 * (ρ : ℝ) * s p := by linarith [(div_le_iff₀ hρ_pos).mp hp]
    have h2 : 2 * (ρ : ℝ) * s p ≤ (⌈2 * (ρ : ℝ) * s p⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (n p : ℝ) = (⌈2 * (ρ : ℝ) * s p⌉₊ : ℝ) + 1 := by simp [n]
    linarith [le_max_left B 0]
  have ho_half : (fun p : unitInterval ↦ (p : ℝ) ^ (-(γ / 2))) =o[smallProbFilter]
      (fun p ↦ (p : ℝ) ^ (-γ)) := by
    refine Asymptotics.IsLittleO.of_bound fun δ hδ ↦ ?_
    have hlt := (tendsto_rpow_pos_zero_smallProbFilter (half_pos hγ)).eventually
      (gt_mem_nhds hδ)
    filter_upwards [eventually_pos_smallProbFilter, hlt] with p hp hlt'
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le]
    have hsplit : (p : ℝ) ^ (-(γ / 2)) = (p : ℝ) ^ (γ / 2) * (p : ℝ) ^ (-γ) := by
      rw [← Real.rpow_add hp]; congr 1; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hlt'.le (Real.rpow_pos_of_pos hp _).le
  have hs_o : s =o[smallProbFilter] (fun p ↦ (p : ℝ) ^ (-γ)) := by
    refine Asymptotics.IsLittleO.of_bound fun δ hδ ↦ ?_
    filter_upwards [ht_nn, ha_pos, eventually_pos_smallProbFilter,
      ho.bound hδ, ho_half.bound hδ] with p hpt hpa hp ht_b hh_b
    rw [Real.norm_of_nonneg hpa.le, Real.norm_of_nonneg hpt] at ht_b
    rw [Real.norm_of_nonneg hpa.le,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le] at hh_b
    rw [Real.norm_of_nonneg (le_trans (Real.rpow_pos_of_pos hp _).le (le_max_right _ _)),
      Real.norm_of_nonneg hpa.le]
    exact max_le ht_b hh_b
  have hn_o : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      (fun p ↦ (p : ℝ) ^ (-γ)) := by
    refine Asymptotics.IsLittleO.of_bound fun δ hδ ↦ ?_
    have hδ' : 0 < δ / (4 * (ρ : ℝ)) := by positivity
    filter_upwards [ha_pos, hs_top.eventually_ge_atTop (1 / (ρ : ℝ)),
      hs_o.bound hδ',
      (tendsto_rpow_neg_atTop_smallProbFilter hγ).eventually_ge_atTop (4 / δ)] with p hpa hs1 hb hpg
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpa.le]
    have hs_nn : 0 ≤ s p := le_trans (by positivity) hs1
    rw [Real.norm_of_nonneg hs_nn, Real.norm_of_nonneg hpa.le] at hb
    have hceil : (⌈2 * (ρ : ℝ) * s p⌉₊ : ℝ) ≤ 2 * (ρ : ℝ) * s p + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hn_le : (n p : ℝ) ≤ 2 * (ρ : ℝ) * s p + 2 := by
      have : (n p : ℝ) = (⌈2 * (ρ : ℝ) * s p⌉₊ : ℝ) + 1 := by simp [n]
      linarith
    have h1 : 2 * (ρ : ℝ) * s p ≤ (δ / 2) * (p : ℝ) ^ (-γ) := by
      have hmul := mul_le_mul_of_nonneg_left hb hρ_pos.le
      have hid : 2 * (ρ : ℝ) * (δ / (4 * (ρ : ℝ)) * (p : ℝ) ^ (-γ)) =
          (δ / 2) * (p : ℝ) ^ (-γ) := by field_simp; ring
      linarith
    have h2 : (2 : ℝ) ≤ (δ / 2) * (p : ℝ) ^ (-γ) := by
      have := (div_le_iff₀ hδ).mp hpg
      linarith
    linarith
  have hn1 : ∀ᶠ p in smallProbFilter, 1 ≤ n p :=
    Eventually.of_forall fun p ↦ by simp only [n]; omega
  have hwhp := withHighProb_crossOriginHitTime_ge_of_periodic_density (Z := Z) hρ hn1
    (hdens n hn_top hn_o)
  have hm_hit : ∀ p, MeasurableSet {ξ₀ : Set (ℤ × ℤ) |
      ennrealGeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞) ((n p : ℝ) / (2 * (ρ : ℝ)))} :=
    fun p ↦ measurableSet_ennrealGeReal
      ((measurable_of_countable _).comp (measurable_crossOriginHitTime Z ρ)) _
  have hcompl := (withHighProb_iff_tendsto_compl_zero (Eventually.of_forall hm_hit)).mp hwhp
  refine tendsto_measureReal_zero_of_eventually_subset hcompl ?_
  filter_upwards [ht_nn] with p hpt ξ₀ hle hge
  have ht_lt : t p < (n p : ℝ) / (2 * (ρ : ℝ)) := by
    rw [lt_div_iff₀ hρ_pos]
    have h1 : t p * (2 * (ρ : ℝ)) ≤ 2 * (ρ : ℝ) * s p := by
      have : t p ≤ s p := le_max_left _ _
      nlinarith
    have h2 : 2 * (ρ : ℝ) * s p ≤ (⌈2 * (ρ : ℝ) * s p⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (n p : ℝ) = (⌈2 * (ρ : ℝ) * s p⌉₊ : ℝ) + 1 := by simp [n]
    linarith
  exact not_ennrealLeReal_of_ennrealGeReal_of_lt ht_lt hge hle

theorem tendsto_mul_rpow_atTop_of_rpow_isLittleO {γ : ℝ} {f : unitInterval → ℝ}
    (hf_nn : ∀ᶠ p in smallProbFilter, 0 ≤ f p)
    (ho : (fun p : unitInterval ↦ (p : ℝ) ^ (-γ)) =o[smallProbFilter] f) :
    Tendsto (fun p : unitInterval ↦ f p * (p : ℝ) ^ γ) smallProbFilter atTop := by
  rw [tendsto_atTop]; intro M
  have hM'_pos : (0 : ℝ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  filter_upwards [eventually_pos_smallProbFilter, hf_nn,
    ho.bound (inv_pos.mpr hM'_pos)] with p hp hpf hbound
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp (-γ)).le, Real.norm_of_nonneg hpf] at hbound
  have hmul := mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hM'_pos).mp hbound)
    (Real.rpow_pos_of_pos hp γ).le
  rw [mul_assoc, ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
  exact (le_max_left M 1).trans hmul

theorem tendsto_natCast_atTop_of_rpow_isLittleO {γ : ℝ} (hγ : 0 < γ)
    {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (p : ℝ) ^ (-γ)) =o[smallProbFilter] (fun p ↦ (n p : ℝ))) :
    Tendsto (fun p : unitInterval ↦ (n p : ℝ)) smallProbFilter atTop := by
  rw [tendsto_atTop]; intro B
  filter_upwards [(tendsto_rpow_neg_atTop_smallProbFilter hγ).eventually_ge_atTop (max B 0),
    hn.bound zero_lt_one, eventually_pos_smallProbFilter] with p hpB hb hp
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
  exact (le_max_left B 0).trans (hpB.trans hb)

theorem tendsto_mul_rpow_zero_of_isLittleO_rpow_neg {γ : ℝ} {n : unitInterval → ℕ}
    (ho : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter] (fun p ↦ (p : ℝ) ^ (-γ))) :
    Tendsto (fun p : unitInterval ↦ (n p : ℝ) * (p : ℝ) ^ γ) smallProbFilter (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_pos_smallProbFilter, ho.bound (half_pos hε)] with p hp hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hp _).le)]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le] at hb
  have hmul := mul_le_mul_of_nonneg_right hb (Real.rpow_pos_of_pos hp γ).le
  rw [mul_assoc, ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
  linarith

end AsymptoticWrappers

/-! ### 3. Saturated lines on the periodic torus and row-wise density bounds -/

section SaturatedLines

/-- Horizontal line $y$ is $M$-saturated in $A$ if some periodic horizontal interval of length $M$
contains at least $r$ sites of $A$ on row $y$. -/
def IsHorizMSat (r n M : ℕ) (A : Set (ℤ × ℤ)) (y : ℤ) : Prop :=
  ∃ x₀ ∈ Finset.Ico (0 : ℤ) n,
    r ≤ (((torusInterval n x₀ M ×ˢ ({y} : Finset ℤ) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩ A).ncard

theorem isHorizMSat_def (r n M : ℕ) (A : Set (ℤ × ℤ)) (y : ℤ) :
    IsHorizMSat r n M A y ↔
      ∃ x₀ ∈ Finset.Ico (0 : ℤ) n,
        r ≤ (((torusInterval n x₀ M ×ˢ ({y} : Finset ℤ) : Finset (ℤ × ℤ)) :
          Set (ℤ × ℤ)) ∩ A).ncard := by
  exact Iff.rfl

/-- Vertical line $x$ is $M$-saturated in $A$ if some periodic vertical interval of length $M$
contains at least $r$ sites of $A$ on column $x$. -/
def IsVertMSat (r n M : ℕ) (A : Set (ℤ × ℤ)) (x : ℤ) : Prop :=
  ∃ y₀ ∈ Finset.Ico (0 : ℤ) n,
    r ≤ (((({x} : Finset ℤ) ×ˢ torusInterval n y₀ M : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩ A).ncard

theorem isVertMSat_def (r n M : ℕ) (A : Set (ℤ × ℤ)) (x : ℤ) :
    IsVertMSat r n M A x ↔
      ∃ y₀ ∈ Finset.Ico (0 : ℤ) n,
        r ≤ (((({x} : Finset ℤ) ×ˢ torusInterval n y₀ M : Finset (ℤ × ℤ)) :
          Set (ℤ × ℤ)) ∩ A).ncard := by
  exact Iff.rfl

/-- Whether $A$ contains at least one $M$-saturated horizontal or vertical line in $B_n$. -/
def HasMSatLine (r n M : ℕ) (A : Set (ℤ × ℤ)) : Prop :=
  (∃ y ∈ Finset.Ico (0 : ℤ) n, IsHorizMSat r n M A y) ∨
  (∃ x ∈ Finset.Ico (0 : ℤ) n, IsVertMSat r n M A x)

theorem hasMSatLine_def (r n M : ℕ) (A : Set (ℤ × ℤ)) :
    HasMSatLine r n M A ↔
      (∃ y ∈ Finset.Ico (0 : ℤ) n, IsHorizMSat r n M A y) ∨
      (∃ x ∈ Finset.Ico (0 : ℤ) n, IsVertMSat r n M A x) := by
  exact Iff.rfl

theorem periodicHorizNhd_subset_torusInterval {ρ n M : ℕ} (hn : 1 ≤ n)
    (hM : 2 * ρ + 1 ≤ M) {z : ℤ × ℤ} (hz : z ∈ latticeBox2D n) :
    crossPeriodicHorizNhd ρ n z ⊆
      torusInterval n ((z.1 - (ρ : ℤ)) % (n : ℤ)) M ×ˢ ({z.2} : Finset ℤ) := by
  intro w hw
  rw [crossPeriodicHorizNhd_def, Finset.mem_image] at hw
  rcases hw with ⟨i, hi, rfl⟩
  rw [Finset.mem_Icc] at hi
  rw [mem_latticeBox2D] at hz
  rw [Finset.mem_product, Finset.mem_singleton]
  refine ⟨?_, Int.emod_eq_of_lt hz.2.1 hz.2.2⟩
  rw [torusInterval_emod_start]
  have hd : torusDist n z.1 (z.1 + i) ≤ ρ :=
    (torusDist_add_le hn z.1 i).trans (by omega)
  exact torusInterval_mono_len n _ hM (mem_torusInterval_of_torusDist_le hn hd)

theorem periodicVertNhd_subset_torusInterval {ρ n M : ℕ} (hn : 1 ≤ n)
    (hM : 2 * ρ + 1 ≤ M) {z : ℤ × ℤ} (hz : z ∈ latticeBox2D n) :
    crossPeriodicVertNhd ρ n z ⊆
      ({z.1} : Finset ℤ) ×ˢ torusInterval n ((z.2 - (ρ : ℤ)) % (n : ℤ)) M := by
  intro w hw
  rw [crossPeriodicVertNhd_def, Finset.mem_image] at hw
  rcases hw with ⟨j, hj, rfl⟩
  rw [Finset.mem_Icc] at hj
  rw [mem_latticeBox2D] at hz
  rw [Finset.mem_product, Finset.mem_singleton]
  refine ⟨Int.emod_eq_of_lt hz.1.1 hz.1.2, ?_⟩
  rw [torusInterval_emod_start]
  have hd : torusDist n z.2 (z.2 + j) ≤ ρ :=
    (torusDist_add_le hn z.2 j).trans (by omega)
  exact torusInterval_mono_len n _ hM (mem_torusInterval_of_torusDist_le hn hd)

/-- Row-wise density bound: if $A \subseteq B_n$ and every row outside $H \subseteq [0, n)$ is
not $M$-saturated, then $|A| \le |H| \cdot n + n \cdot (n / M + 1) (r - 1)$. -/
theorem ncard_le_of_saturated_rows {r n M : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hM : 1 ≤ M)
    {A : Set (ℤ × ℤ)} (hA : A ⊆ (latticeBox2D n : Set (ℤ × ℤ)))
    {H : Finset ℤ} (hH : H ⊆ Finset.Ico (0 : ℤ) n)
    (hunsat : ∀ y ∈ Finset.Ico (0 : ℤ) n, y ∉ H → ¬ IsHorizMSat r n M A y) :
    A.ncard ≤ #H * n + n * ((n / M + 1) * (r - 1)) := by
  classical
  let Af : Finset (ℤ × ℤ) := (latticeBox2D n).filter (· ∈ A)
  have hAf_coe : (Af : Set (ℤ × ℤ)) = A := by
    ext z; simp only [Af, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_coe.mp (hA h), h⟩⟩
  rw [← hAf_coe, Set.ncard_coe_finset]
  let rowFin : ℤ → Finset ℤ := fun y ↦ (Finset.Ico (0 : ℤ) n).filter fun x ↦ (x, y) ∈ A
  have hcard_eq : #Af = ∑ y ∈ Finset.Ico (0 : ℤ) n, #(rowFin y) := by
    have hbi : Af = (Finset.Ico (0 : ℤ) n).biUnion fun y ↦ (rowFin y).image fun x ↦ (x, y) := by
      ext ⟨x, y⟩
      simp only [Af, rowFin, Finset.mem_filter, mem_latticeBox2D, Finset.mem_biUnion,
        Finset.mem_Ico, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy⟩
        exact ⟨y, hy, x, ⟨hx, hxy⟩, rfl, rfl⟩
      · rintro ⟨y', hy', x', ⟨hx', hxy'⟩, rfl, rfl⟩
        exact ⟨⟨hx', hy'⟩, hxy'⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      exact Finset.card_image_of_injective _ fun a b h ↦ by injection h
    · intro y₁ _ y₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz₁ hz₂
      rcases Finset.mem_image.mp hz₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨_, _, heq⟩
      exact hne (congrArg Prod.snd heq).symm
  rw [hcard_eq]
  have hrow_sat : ∀ y ∈ Finset.Ico (0 : ℤ) n, #(rowFin y) ≤ n := fun y _ ↦ by
    calc #(rowFin y) ≤ #(Finset.Ico (0 : ℤ) n) := Finset.card_filter_le _ _
      _ = n := by simp
  have hrow_unsat : ∀ y ∈ Finset.Ico (0 : ℤ) n, y ∉ H →
      #(rowFin y) ≤ (n / M + 1) * (r - 1) := by
    intro y hy hyH
    refine card_le_of_inter_torusInterval_le hn hM (Finset.filter_subset _ _) fun x₀ hx₀ ↦ ?_
    have hns := hunsat y hy hyH
    rw [isHorizMSat_def] at hns; push Not at hns
    have hlt := hns x₀ hx₀
    have heq_card : #(rowFin y ∩ torusInterval n x₀ M) =
        (((torusInterval n x₀ M ×ˢ ({y} : Finset ℤ) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩
          A).ncard := by
      let G : Finset (ℤ × ℤ) := (rowFin y ∩ torusInterval n x₀ M).image fun x ↦ (x, y)
      have hG : (G : Set (ℤ × ℤ)) =
          ((torusInterval n x₀ M ×ˢ ({y} : Finset ℤ) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩ A := by
        ext ⟨a, b⟩
        simp only [G, rowFin, Finset.mem_coe, Finset.mem_image, Finset.mem_inter,
          Finset.mem_filter, Finset.mem_Ico, Set.mem_inter_iff, Finset.mem_product,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨x, ⟨⟨_, hxy⟩, hxI⟩, rfl, rfl⟩
          exact ⟨⟨hxI, rfl⟩, hxy⟩
        · rintro ⟨⟨haI, rfl⟩, hay⟩
          have ha_ico := Finset.mem_Ico.mp (torusInterval_subset_Ico hn x₀ M haI)
          exact ⟨a, ⟨⟨ha_ico, hay⟩, haI⟩, rfl, rfl⟩
      rw [← hG, Set.ncard_coe_finset, Finset.card_image_of_injective _ fun a b h ↦ by injection h]
    omega
  calc
    ∑ y ∈ Finset.Ico (0 : ℤ) n, #(rowFin y)
      ≤ ∑ y ∈ Finset.Ico (0 : ℤ) n,
          (if y ∈ H then n else (n / M + 1) * (r - 1)) := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        split_ifs with hyH
        · exact hrow_sat y hy
        · exact hrow_unsat y hy hyH
    _ ≤ ∑ y ∈ Finset.Ico (0 : ℤ) n,
          ((if y ∈ H then n else 0) + (n / M + 1) * (r - 1)) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        split_ifs <;> omega
    _ = (∑ y ∈ Finset.Ico (0 : ℤ) n, if y ∈ H then n else 0) +
          ∑ _y ∈ Finset.Ico (0 : ℤ) n, (n / M + 1) * (r - 1) := Finset.sum_add_distrib
    _ = #H * n + n * ((n / M + 1) * (r - 1)) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hH,
          Finset.sum_const, smul_eq_mul, Finset.sum_const, Int.card_Ico,
          show ((n : ℤ) - 0).toNat = n by omega, smul_eq_mul]

/-- Periodic cross-growth for symmetric finite-L zero sets commutes with coordinate swap. -/
theorem crossGrowthPeriodic_swap_symm {r s ρ n : ℕ} (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowthPeriodic (finiteLZeroSet r s s) ρ n (Prod.swap '' ξ₀) t =
      Prod.swap '' crossGrowthPeriodic (finiteLZeroSet r s s) ρ n ξ₀ t := by
  have hbox : Prod.swap '' (latticeBox2D n : Set (ℤ × ℤ)) = (latticeBox2D n : Set (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Finset.mem_coe, mem_latticeBox2D, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq]
    exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h1, h2⟩ ↦ by subst h1; subst h2; exact ⟨hb, ha⟩,
      fun ⟨hx, hy⟩ ↦ ⟨y, x, ⟨hy, hx⟩, rfl, rfl⟩⟩
  induction t with
  | zero =>
    rw [crossGrowthPeriodic_zero, crossGrowthPeriodic_zero,
      Set.image_inter Prod.swap_injective, hbox]
  | succ t ih =>
    rw [crossGrowthPeriodic_succ, crossGrowthPeriodic_succ, ih]
    ext z
    simp only [crossPeriodicStep_def, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_image]
    constructor
    · rintro (⟨⟨w, hw, rfl⟩, _⟩ | ⟨hzB, hnotZ⟩)
      · exact ⟨w, Or.inl ⟨hw, crossGrowthPeriodic_subset _ _ _ _ _ hw⟩, rfl⟩
      · refine ⟨z.swap, Or.inr ⟨?_, ?_⟩, Prod.swap_swap z⟩
        · rw [Finset.mem_coe, mem_latticeBox2D] at hzB ⊢; exact ⟨hzB.2, hzB.1⟩
        · have h1 : crossPeriodicVertCount ρ n z.swap
              (crossGrowthPeriodic (finiteLZeroSet r s s) ρ n ξ₀ t) =
              crossPeriodicHorizCount ρ n z
                (Prod.swap '' crossGrowthPeriodic (finiteLZeroSet r s s) ρ n ξ₀ t) := by
            rw [crossPeriodicVertCount_eq_swap, Prod.swap_swap]
          have h2 : crossPeriodicHorizCount ρ n z.swap
              (crossGrowthPeriodic (finiteLZeroSet r s s) ρ n ξ₀ t) =
              crossPeriodicVertCount ρ n z
                (Prod.swap '' crossGrowthPeriodic (finiteLZeroSet r s s) ρ n ξ₀ t) := by
            rw [crossPeriodicVertCount_eq_swap, Set.image_image]
            simp
          rw [h1, h2]; simp only [mem_finiteLZeroSet] at hnotZ ⊢; omega
    · rintro ⟨w, ⟨hw, hwB⟩ | ⟨hwB, hnotZ⟩, rfl⟩
      · left
        refine ⟨⟨w, hw, rfl⟩, ?_⟩
        rw [Finset.mem_coe, mem_latticeBox2D] at hwB ⊢; exact ⟨hwB.2, hwB.1⟩
      · right
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_coe, mem_latticeBox2D] at hwB ⊢; exact ⟨hwB.2, hwB.1⟩
        · have h1 : crossPeriodicVertCount ρ n w
              (crossGrowthPeriodic (finiteLZeroSet r s s) ρ n ξ₀ t) =
              crossPeriodicHorizCount ρ n w.swap
                (Prod.swap '' crossGrowthPeriodic (finiteLZeroSet r s s) ρ n ξ₀ t) :=
            crossPeriodicVertCount_eq_swap ρ n w _
          have h2 : crossPeriodicHorizCount ρ n w
              (crossGrowthPeriodic (finiteLZeroSet r s s) ρ n ξ₀ t) =
              crossPeriodicVertCount ρ n w.swap
                (Prod.swap '' crossGrowthPeriodic (finiteLZeroSet r s s) ρ n ξ₀ t) := by
            rw [crossPeriodicVertCount_eq_swap, Prod.swap_swap, Set.image_image]
            simp
          rw [← h1, ← h2]; simp only [mem_finiteLZeroSet] at hnotZ ⊢; omega

/-- Coordinate swap sends vertical $M$-saturated lines to horizontal $M$-saturated lines. -/
theorem isHorizMSat_swap_iff {r n M : ℕ} {A : Set (ℤ × ℤ)} (y : ℤ) :
    IsHorizMSat r n M (Prod.swap '' A) y ↔ IsVertMSat r n M A y := by
  simp only [isHorizMSat_def, isVertMSat_def]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  have hset : ((torusInterval n s M ×ˢ ({y} : Finset ℤ) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩
      (Prod.swap '' A) =
      Prod.swap '' ((((({y} : Finset ℤ) ×ˢ torusInterval n s M : Finset (ℤ × ℤ)) :
        Set (ℤ × ℤ)) ∩ A)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_product, Finset.mem_singleton,
      Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, rfl⟩, x, y', hxy, h1, h2⟩
      subst h1; subst h2
      exact ⟨x, y', ⟨⟨rfl, ha⟩, hxy⟩, rfl, rfl⟩
    · rintro ⟨x, y', ⟨⟨rfl, hy'⟩, hxy⟩, h1, h2⟩
      subst h1; subst h2
      exact ⟨⟨hy', rfl⟩, x, y', hxy, rfl, rfl⟩
  rw [hset, Set.ncard_image_of_injective _ Prod.swap_injective]

/-- Coordinate swap sends horizontal $M$-saturated lines to vertical $M$-saturated lines. -/
theorem isVertMSat_swap_iff {r n M : ℕ} {A : Set (ℤ × ℤ)} (x : ℤ) :
    IsVertMSat r n M (Prod.swap '' A) x ↔ IsHorizMSat r n M A x := by
  have h := (isHorizMSat_swap_iff (r := r) (n := n) (M := M) (A := Prod.swap '' A) x).symm
  have hinv : Prod.swap '' (Prod.swap '' A) = A := by simp [Set.image_image]
  rwa [hinv] at h

/-- Existence of an $M$-saturated line is invariant under coordinate swap. -/
theorem hasMSatLine_swap_iff {r n M : ℕ} {A : Set (ℤ × ℤ)} :
    HasMSatLine r n M (Prod.swap '' A) ↔ HasMSatLine r n M A := by
  simp only [hasMSatLine_def, isHorizMSat_swap_iff, isVertMSat_swap_iff, or_comm]

end SaturatedLines


/-! ### 4. Slow periodic dynamics with $M$-saturated lines -/

section SlowSatBase

/-- Any two points in a torus interval of length $M$ have torus distance at most $M$. -/
theorem torusDist_le_of_mem_torusInterval_pair {n M : ℕ} (hn : 1 ≤ n) {x₀ a b : ℤ}
    (ha : a ∈ torusInterval n x₀ M) (hb : b ∈ torusInterval n x₀ M) :
    torusDist n a b ≤ M := by
  rcases mem_torusInterval.mp ha with ⟨i, hi, rfl⟩
  rcases mem_torusInterval.mp hb with ⟨j, hj, rfl⟩
  rw [torusDist_emod_left, torusDist_emod_right]
  have hrew : x₀ + (j : ℤ) = (x₀ + (i : ℤ)) + ((j : ℤ) - (i : ℤ)) := by ring
  rw [hrew]
  exact (torusDist_add_le hn (x₀ + (i : ℤ)) ((j : ℤ) - (i : ℤ))).trans (by omega)

/-- Expanding a torus interval of length $M$ by radius $R$ on each side covers all points within
torus distance $R$ of any element of the interval. -/
theorem mem_torusInterval_of_mem_torusInterval_of_torusDist_le {n M R : ℕ} (hn : 1 ≤ n)
    {x₀ x x' : ℤ} (hx : x ∈ torusInterval n x₀ M) (hd : torusDist n x' x ≤ R) :
    x' % (n : ℤ) ∈ torusInterval n ((x₀ - (R : ℤ)) % (n : ℤ)) (M + 2 * R) := by
  rcases mem_torusInterval.mp hx with ⟨i, hi, rfl⟩
  rw [torusDist_emod_right, torusDist_def] at hd
  have hn' : (0 : ℤ) < (n : ℤ) := by omega
  set d : ℤ := (x' - (x₀ + (i : ℤ))) % (n : ℤ)
  set d' : ℤ := ((x₀ + (i : ℤ)) - x') % (n : ℤ)
  have hd_nn : 0 ≤ d := Int.emod_nonneg _ hn'.ne'
  have hd'_nn : 0 ≤ d' := Int.emod_nonneg _ hn'.ne'
  rw [torusInterval_emod_start, mem_torusInterval]
  rcases min_le_iff.mp hd with hdR | hd'R
  · refine ⟨i + R + d.toNat, by omega, ?_⟩
    have hmod : (x₀ - (R : ℤ) + ((i + R + d.toNat : ℕ) : ℤ)) % (n : ℤ) =
        ((x₀ + (i : ℤ)) + d) % (n : ℤ) := by
      congr 1; push_cast; rw [Int.toNat_of_nonneg hd_nn]; ring
    rw [hmod, Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring
  · refine ⟨i + (R - d'.toNat), by omega, ?_⟩
    have hsub : ((R - d'.toNat : ℕ) : ℤ) = (R : ℤ) - d' := by
      have : (d'.toNat : ℤ) = d' := Int.toNat_of_nonneg hd'_nn
      omega
    have hmod : (x₀ - (R : ℤ) + ((i + (R - d'.toNat) : ℕ) : ℤ)) % (n : ℤ) =
        ((x₀ + (i : ℤ)) - d') % (n : ℤ) := by
      congr 1; push_cast; rw [hsub]; ring
    rw [hmod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    congr 1; ring

/-- State of the slow periodic dynamics with $M$-saturated horizontal and vertical lines. -/
@[ext]
structure SlowSatState where
  /-- Individually occupied sites inside $B_n$. -/
  occA : Finset (ℤ × ℤ)
  /-- $y$-coordinates of saturated horizontal lines in $[0, n)$. -/
  horizH : Finset ℤ
  /-- $x$-coordinates of saturated vertical lines in $[0, n)$. -/
  vertV : Finset ℤ

/-- Effective occupied set of a `SlowSatState`: `occA` together with all sites of $B_n$ lying on
a saturated horizontal or vertical line. -/
def SlowSatState.eff (n : ℕ) (st : SlowSatState) : Set (ℤ × ℤ) :=
  (st.occA : Set (ℤ × ℤ)) ∪
    {z : ℤ × ℤ | z ∈ latticeBox2D n ∧ (z.2 ∈ st.horizH ∨ z.1 ∈ st.vertV)}

@[simp]
theorem mem_slowSatState_eff {n : ℕ} {st : SlowSatState} {z : ℤ × ℤ} :
    z ∈ st.eff n ↔ z ∈ st.occA ∨ (z ∈ latticeBox2D n ∧ (z.2 ∈ st.horizH ∨ z.1 ∈ st.vertV)) :=
  Iff.rfl

/-- Coordinate swap on `SlowSatState`, exchanging horizontal and vertical saturated lines. -/
@[expose]
def SlowSatState.swap (st : SlowSatState) : SlowSatState where
  occA := st.occA.image Prod.swap
  horizH := st.vertV
  vertV := st.horizH

@[simp]
theorem slowSatState_swap_occA (st : SlowSatState) : st.swap.occA = st.occA.image Prod.swap := rfl

@[simp]
theorem slowSatState_swap_horizH (st : SlowSatState) : st.swap.horizH = st.vertV := rfl

@[simp]
theorem slowSatState_swap_vertV (st : SlowSatState) : st.swap.vertV = st.horizH := rfl

theorem slowSatState_swap_eff (n : ℕ) (st : SlowSatState) :
    st.swap.eff n = Prod.swap '' st.eff n := by
  ext ⟨a, b⟩
  simp only [mem_slowSatState_eff, slowSatState_swap_occA, slowSatState_swap_horizH,
    slowSatState_swap_vertV, Finset.mem_image, Set.mem_image, Prod.exists, Prod.swap_prod_mk,
    Prod.mk.injEq, mem_latticeBox2D]
  constructor
  · rintro (⟨x, y, hxy, rfl, rfl⟩ | ⟨⟨ha, hb⟩, h⟩)
    · exact ⟨x, y, Or.inl hxy, rfl, rfl⟩
    · exact ⟨b, a, Or.inr ⟨⟨hb, ha⟩, h.symm⟩, rfl, rfl⟩
  · rintro ⟨x, y, hxy | ⟨⟨hx, hy⟩, h⟩, rfl, rfl⟩
    · exact Or.inl ⟨x, y, hxy, rfl, rfl⟩
    · exact Or.inr ⟨⟨hy, hx⟩, h.symm⟩

/-- Initial `SlowSatState` given initial black sites `ξ₀` on $B_n$. -/
noncomputable def slowSatInit (n : ℕ) (ξ₀ : Set (ℤ × ℤ)) : SlowSatState := by
  classical
  exact { occA := (latticeBox2D n).filter (· ∈ ξ₀), horizH := ∅, vertV := ∅ }

@[simp]
theorem mem_slowSatInit_occA {n : ℕ} {ξ₀ : Set (ℤ × ℤ)} {z : ℤ × ℤ} :
    z ∈ (slowSatInit n ξ₀).occA ↔ z ∈ latticeBox2D n ∧ z ∈ ξ₀ := by
  classical
  simp [slowSatInit]

@[simp]
theorem slowSatInit_horizH (n : ℕ) (ξ₀ : Set (ℤ × ℤ)) : (slowSatInit n ξ₀).horizH = ∅ := by
  classical rfl

@[simp]
theorem slowSatInit_vertV (n : ℕ) (ξ₀ : Set (ℤ × ℤ)) : (slowSatInit n ξ₀).vertV = ∅ := by
  classical rfl

theorem slowSatInit_swap (n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    (slowSatInit n ξ₀).swap = slowSatInit n (Prod.swap '' ξ₀) := by
  classical
  ext z
  · simp only [slowSatState_swap_occA, Finset.mem_image, mem_slowSatInit_occA, Set.mem_image,
      Prod.exists, mem_latticeBox2D]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
      exact ⟨⟨hb, ha⟩, a, b, hab, rfl⟩
    · rintro ⟨⟨hz1, hz2⟩, a, b, hab, rfl⟩
      exact ⟨a, b, ⟨⟨hz2, hz1⟩, hab⟩, rfl⟩
  · simp
  · simp

/-- Predicate characterizing a valid step-by-step slow saturation trajectory for
`finiteLZeroSet r s s`: starting from `slowSatInit n ξ₀`, each step either stays idle, saturates
one horizontal or vertical $M$-saturated line, or (when no unsaturated line is $M$-saturated)
occupies one new site in $B_n$. -/
def IsValidSlowSatRun (r s ρ n M : ℕ) (ξ₀ : Set (ℤ × ℤ)) (f : ℕ → SlowSatState) : Prop :=
  f 0 = slowSatInit n ξ₀ ∧
  (∀ t, (f t).occA ⊆ latticeBox2D n ∧ (f t).horizH ⊆ Finset.Ico (0 : ℤ) n ∧
    (f t).vertV ⊆ Finset.Ico (0 : ℤ) n) ∧
  ∀ t, f (t + 1) = f t ∨
    (∃ y ∈ Finset.Ico (0 : ℤ) n, y ∉ (f t).horizH ∧ IsHorizMSat r n M ((f t).eff n) y ∧
      f (t + 1) = { f t with horizH := insert y (f t).horizH }) ∨
    (∃ x ∈ Finset.Ico (0 : ℤ) n, x ∉ (f t).vertV ∧ IsVertMSat r n M ((f t).eff n) x ∧
      f (t + 1) = { f t with vertV := insert x (f t).vertV }) ∨
    ((∀ y ∈ Finset.Ico (0 : ℤ) n, y ∉ (f t).horizH → ¬ IsHorizMSat r n M ((f t).eff n) y) ∧
      (∀ x ∈ Finset.Ico (0 : ℤ) n, x ∉ (f t).vertV → ¬ IsVertMSat r n M ((f t).eff n) x) ∧
      ∃ z ∈ latticeBox2D n, z ∉ (f t).eff n ∧
        (crossPeriodicHorizCount ρ n z ((f t).eff n),
          crossPeriodicVertCount ρ n z ((f t).eff n)) ∉ finiteLZeroSet r s s ∧
        f (t + 1) = { f t with occA := insert z (f t).occA })

theorem isValidSlowSatRun_def (r s ρ n M : ℕ) (ξ₀ : Set (ℤ × ℤ)) (f : ℕ → SlowSatState) :
    IsValidSlowSatRun r s ρ n M ξ₀ f ↔
      f 0 = slowSatInit n ξ₀ ∧
      (∀ t, (f t).occA ⊆ latticeBox2D n ∧ (f t).horizH ⊆ Finset.Ico (0 : ℤ) n ∧
        (f t).vertV ⊆ Finset.Ico (0 : ℤ) n) ∧
      ∀ t, f (t + 1) = f t ∨
        (∃ y ∈ Finset.Ico (0 : ℤ) n, y ∉ (f t).horizH ∧ IsHorizMSat r n M ((f t).eff n) y ∧
          f (t + 1) = { f t with horizH := insert y (f t).horizH }) ∨
        (∃ x ∈ Finset.Ico (0 : ℤ) n, x ∉ (f t).vertV ∧ IsVertMSat r n M ((f t).eff n) x ∧
          f (t + 1) = { f t with vertV := insert x (f t).vertV }) ∨
        ((∀ y ∈ Finset.Ico (0 : ℤ) n, y ∉ (f t).horizH → ¬ IsHorizMSat r n M ((f t).eff n) y) ∧
          (∀ x ∈ Finset.Ico (0 : ℤ) n, x ∉ (f t).vertV → ¬ IsVertMSat r n M ((f t).eff n) x) ∧
          ∃ z ∈ latticeBox2D n, z ∉ (f t).eff n ∧
            (crossPeriodicHorizCount ρ n z ((f t).eff n),
              crossPeriodicVertCount ρ n z ((f t).eff n)) ∉ finiteLZeroSet r s s ∧
            f (t + 1) = { f t with occA := insert z (f t).occA }) :=
  Iff.rfl

/-- Validity of a slow saturation run is preserved by coordinate swap. -/
theorem IsValidSlowSatRun.swap {r s ρ n M : ℕ} {ξ₀ : Set (ℤ × ℤ)} {f : ℕ → SlowSatState}
    (hf : IsValidSlowSatRun r s ρ n M ξ₀ f) :
    IsValidSlowSatRun r s ρ n M (Prod.swap '' ξ₀) (fun t ↦ (f t).swap) := by
  obtain ⟨h0, hinv, hstep⟩ := (isValidSlowSatRun_def ..).mp hf
  refine (isValidSlowSatRun_def ..).mpr ⟨?_, ?_, ?_⟩
  · rw [h0, slowSatInit_swap]
  · intro t
    obtain ⟨hA, hH, hV⟩ := hinv t
    refine ⟨fun z hz ↦ ?_, hV, hH⟩
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    have hwB := mem_latticeBox2D.mp (hA hw)
    rw [mem_latticeBox2D]; exact ⟨hwB.2, hwB.1⟩
  · intro t
    rcases hstep t with heq | ⟨y, hyI, hyH, hySat, heq⟩ | ⟨x, hxI, hxV, hxSat, heq⟩ |
        ⟨hnoH, hnoV, z, hzB, hzE, hnotZ, heq⟩
    · left; rw [heq]
    · right; right; left
      refine ⟨y, hyI, hyH, ?_, ?_⟩
      · rw [slowSatState_swap_eff, isVertMSat_swap_iff]; exact hySat
      · rw [heq]; rfl
    · right; left
      refine ⟨x, hxI, hxV, ?_, ?_⟩
      · rw [slowSatState_swap_eff, isHorizMSat_swap_iff]; exact hxSat
      · rw [heq]; rfl
    · right; right; right
      refine ⟨fun y hyI hyV ↦ ?_, fun x hxI hxH ↦ ?_, z.swap, ?_, ?_, ?_, ?_⟩
      · rw [slowSatState_swap_eff, isHorizMSat_swap_iff]; exact hnoV y hyI hyV
      · rw [slowSatState_swap_eff, isVertMSat_swap_iff]; exact hnoH x hxI hxH
      · rw [mem_latticeBox2D] at hzB ⊢; exact ⟨hzB.2, hzB.1⟩
      · rw [slowSatState_swap_eff]
        rintro ⟨w, hw, hwz⟩
        have : w = z := Prod.swap_injective hwz
        exact hzE (this ▸ hw)
      · rw [slowSatState_swap_eff]
        have h1 : crossPeriodicHorizCount ρ n z.swap (Prod.swap '' (f t).eff n) =
            crossPeriodicVertCount ρ n z ((f t).eff n) :=
          (crossPeriodicVertCount_eq_swap ρ n z ((f t).eff n)).symm
        have h2 : crossPeriodicVertCount ρ n z.swap (Prod.swap '' (f t).eff n) =
            crossPeriodicHorizCount ρ n z ((f t).eff n) := by
          rw [crossPeriodicVertCount_eq_swap, Prod.swap_swap, Set.image_image]; simp
        rw [h1, h2]; simp only [mem_finiteLZeroSet] at hnotZ ⊢; omega
      · rw [heq]; simp [SlowSatState.swap, Finset.image_insert]

private lemma finset_mono_of_step {α : Type*} {g : ℕ → Finset α}
    (hstep : ∀ k, g k ⊆ g (k + 1)) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) : g t₁ ⊆ g t₂ := by
  induction hle with
  | refl => exact Finset.Subset.rfl
  | step _ ih => rename_i k _; exact ih.trans (hstep k)

theorem IsValidSlowSatRun.occA_mono {r s ρ n M : ℕ} {ξ₀ : Set (ℤ × ℤ)} {f : ℕ → SlowSatState}
    (hf : IsValidSlowSatRun r s ρ n M ξ₀ f) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (f t₁).occA ⊆ (f t₂).occA :=
  finset_mono_of_step (g := fun k ↦ (f k).occA) (fun k ↦ by
    rcases ((isValidSlowSatRun_def ..).mp hf).2.2 k with
      h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ <;> rw [h]
    exact Finset.subset_insert _ _) hle

theorem IsValidSlowSatRun.horizH_mono {r s ρ n M : ℕ} {ξ₀ : Set (ℤ × ℤ)} {f : ℕ → SlowSatState}
    (hf : IsValidSlowSatRun r s ρ n M ξ₀ f) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (f t₁).horizH ⊆ (f t₂).horizH :=
  finset_mono_of_step (g := fun k ↦ (f k).horizH) (fun k ↦ by
    rcases ((isValidSlowSatRun_def ..).mp hf).2.2 k with
      h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ <;> rw [h]
    exact Finset.subset_insert _ _) hle

theorem IsValidSlowSatRun.vertV_mono {r s ρ n M : ℕ} {ξ₀ : Set (ℤ × ℤ)} {f : ℕ → SlowSatState}
    (hf : IsValidSlowSatRun r s ρ n M ξ₀ f) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (f t₁).vertV ⊆ (f t₂).vertV :=
  finset_mono_of_step (g := fun k ↦ (f k).vertV) (fun k ↦ by
    rcases ((isValidSlowSatRun_def ..).mp hf).2.2 k with
      h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ <;> rw [h]
    exact Finset.subset_insert _ _) hle

theorem IsValidSlowSatRun.eff_subset_box {r s ρ n M : ℕ} {ξ₀ : Set (ℤ × ℤ)} {f : ℕ → SlowSatState}
    (hf : IsValidSlowSatRun r s ρ n M ξ₀ f) (t : ℕ) :
    (f t).eff n ⊆ (latticeBox2D n : Set (ℤ × ℤ)) := by
  intro z hz
  rcases mem_slowSatState_eff.mp hz with hA | ⟨hzB, _⟩
  · exact Finset.mem_coe.mpr ((((isValidSlowSatRun_def ..).mp hf).2.1 t).1 hA)
  · exact Finset.mem_coe.mpr hzB

theorem IsValidSlowSatRun.exists_horizH_entry {r s ρ n M : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    {f : ℕ → SlowSatState} (hf : IsValidSlowSatRun r s ρ n M ξ₀ f) {t : ℕ} {y : ℤ}
    (hy : y ∈ (f t).horizH) :
    ∃ t' < t, y ∉ (f t').horizH ∧ IsHorizMSat r n M ((f t').eff n) y ∧
      f (t' + 1) = { f t' with horizH := insert y (f t').horizH } := by
  classical
  have h0 : (f 0).horizH = ∅ := by rw [((isValidSlowSatRun_def ..).mp hf).1, slowSatInit_horizH]
  let k := Nat.find (⟨t, hy⟩ : ∃ u, y ∈ (f u).horizH)
  have hk_mem : y ∈ (f k).horizH := Nat.find_spec (⟨t, hy⟩ : ∃ u, y ∈ (f u).horizH)
  have hk_le : k ≤ t := Nat.find_min' _ hy
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | hp
    · rw [h, h0] at hk_mem; exact absurd hk_mem (Finset.notMem_empty _)
    · exact hp
  have hnot : y ∉ (f (k - 1)).horizH := Nat.find_min _ (by omega : k - 1 < k)
  have hkeq : k = (k - 1) + 1 := by omega
  rw [hkeq] at hk_mem
  rcases ((isValidSlowSatRun_def ..).mp hf).2.2 (k - 1) with
    h | ⟨y', _, hy'H, hy'Sat, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩
  · rw [h] at hk_mem; exact absurd hk_mem hnot
  · rw [h] at hk_mem
    have hyy' : y = y' := by
      rcases Finset.mem_insert.mp hk_mem with rfl | h'
      · rfl
      · exact absurd h' hnot
    subst hyy'
    exact ⟨k - 1, by omega, hnot, hy'Sat, h⟩
  · rw [h] at hk_mem; exact absurd hk_mem hnot
  · rw [h] at hk_mem; exact absurd hk_mem hnot

theorem IsValidSlowSatRun.exists_vertV_entry {r s ρ n M : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    {f : ℕ → SlowSatState} (hf : IsValidSlowSatRun r s ρ n M ξ₀ f) {t : ℕ} {x : ℤ}
    (hx : x ∈ (f t).vertV) :
    ∃ t' < t, x ∉ (f t').vertV ∧ IsVertMSat r n M ((f t').eff n) x ∧
      f (t' + 1) = { f t' with vertV := insert x (f t').vertV } := by
  obtain ⟨t', ht', hnot, hSat, heq⟩ := hf.swap.exists_horizH_entry (t := t) (y := x) hx
  refine ⟨t', ht', hnot, ?_, ?_⟩
  · rw [slowSatState_swap_eff, isHorizMSat_swap_iff] at hSat; exact hSat
  · cases hst : f (t' + 1)
    cases hst' : f t'
    simp only [SlowSatState.swap, hst, hst', SlowSatState.mk.injEq] at heq ⊢
    refine ⟨?_, heq.2.2, heq.2.1⟩
    have := congrArg (Finset.image Prod.swap) heq.1
    simpa [Finset.image_image] using this

theorem IsValidSlowSatRun.exists_occA_entry {r s ρ n M : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    {f : ℕ → SlowSatState} (hf : IsValidSlowSatRun r s ρ n M ξ₀ f) {t : ℕ} {z : ℤ × ℤ}
    (hz : z ∈ (f t).occA) (hz0 : z ∉ (f 0).occA) :
    ∃ t' < t, z ∉ (f t').occA ∧ z ∈ (f (t' + 1)).occA ∧
      (∀ y ∈ Finset.Ico (0 : ℤ) n, y ∉ (f t').horizH → ¬ IsHorizMSat r n M ((f t').eff n) y) ∧
      (∀ x ∈ Finset.Ico (0 : ℤ) n, x ∉ (f t').vertV → ¬ IsVertMSat r n M ((f t').eff n) x) ∧
      z ∈ latticeBox2D n ∧ z ∉ (f t').eff n ∧
      (crossPeriodicHorizCount ρ n z ((f t').eff n),
        crossPeriodicVertCount ρ n z ((f t').eff n)) ∉ finiteLZeroSet r s s := by
  classical
  let k := Nat.find (⟨t, hz⟩ : ∃ u, z ∈ (f u).occA)
  have hk_mem : z ∈ (f k).occA := Nat.find_spec (⟨t, hz⟩ : ∃ u, z ∈ (f u).occA)
  have hk_le : k ≤ t := Nat.find_min' _ hz
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | hp
    · rw [h] at hk_mem; exact absurd hk_mem hz0
    · exact hp
  have hnot : z ∉ (f (k - 1)).occA := Nat.find_min _ (by omega : k - 1 < k)
  have hkeq : k = (k - 1) + 1 := by omega
  rw [hkeq] at hk_mem
  rcases ((isValidSlowSatRun_def ..).mp hf).2.2 (k - 1) with
    h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨hnoH, hnoV, z', hz'B, hz'E, hnotZ, h⟩
  · rw [h] at hk_mem; exact absurd hk_mem hnot
  · rw [h] at hk_mem; exact absurd hk_mem hnot
  · rw [h] at hk_mem; exact absurd hk_mem hnot
  · have hzz' : z = z' := by
      rw [h] at hk_mem
      rcases Finset.mem_insert.mp hk_mem with rfl | h'
      · rfl
      · exact absurd h' hnot
    subst hzz'
    exact ⟨k - 1, by omega, hnot, hk_mem, hnoH, hnoV, hz'B, hz'E, hnotZ⟩

/-- Deterministic three-priority slow saturation step. -/
noncomputable def slowSatStep (r s ρ n M : ℕ) (st : SlowSatState) : SlowSatState := by
  classical
  exact
    if hH : ∃ y ∈ Finset.Ico (0 : ℤ) n, y ∉ st.horizH ∧ IsHorizMSat r n M (st.eff n) y then
      { st with horizH := insert (Classical.choose hH) st.horizH }
    else if hV : ∃ x ∈ Finset.Ico (0 : ℤ) n, x ∉ st.vertV ∧ IsVertMSat r n M (st.eff n) x then
      { st with vertV := insert (Classical.choose hV) st.vertV }
    else if hA : ∃ z ∈ latticeBox2D n, z ∉ st.eff n ∧
        (crossPeriodicHorizCount ρ n z (st.eff n),
          crossPeriodicVertCount ρ n z (st.eff n)) ∉ finiteLZeroSet r s s then
      { st with occA := insert (Classical.choose hA) st.occA }
    else st

/-- Deterministic slow saturation trajectory starting from `slowSatInit n ξ₀`. -/
noncomputable def slowSatRun (r s ρ n M : ℕ) (ξ₀ : Set (ℤ × ℤ)) : ℕ → SlowSatState
  | 0 => slowSatInit n ξ₀
  | t + 1 => slowSatStep r s ρ n M (slowSatRun r s ρ n M ξ₀ t)

theorem isValidSlowSatRun_slowSatRun (r s ρ n M : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    IsValidSlowSatRun r s ρ n M ξ₀ (slowSatRun r s ρ n M ξ₀) := by
  classical
  have hinv : ∀ t, (slowSatRun r s ρ n M ξ₀ t).occA ⊆ latticeBox2D n ∧
      (slowSatRun r s ρ n M ξ₀ t).horizH ⊆ Finset.Ico (0 : ℤ) n ∧
      (slowSatRun r s ρ n M ξ₀ t).vertV ⊆ Finset.Ico (0 : ℤ) n := by
    intro t; induction t with
    | zero =>
      refine ⟨fun z hz ↦ (mem_slowSatInit_occA.mp hz).1, ?_, ?_⟩ <;>
        simp [slowSatRun]
    | succ t ih =>
      obtain ⟨hA, hH, hV⟩ := ih
      simp only [slowSatRun, slowSatStep]
      split_ifs with hH' hV' hA'
      · exact ⟨hA, Finset.insert_subset (Classical.choose_spec hH').1 hH, hV⟩
      · exact ⟨hA, hH, Finset.insert_subset (Classical.choose_spec hV').1 hV⟩
      · exact ⟨Finset.insert_subset (Classical.choose_spec hA').1 hA, hH, hV⟩
      · exact ⟨hA, hH, hV⟩
  refine (isValidSlowSatRun_def ..).mpr ⟨rfl, hinv, fun t ↦ ?_⟩
  simp only [slowSatRun, slowSatStep]
  split_ifs with hH' hV' hA'
  · right; left
    obtain ⟨hyI, hyH, hySat⟩ := Classical.choose_spec hH'
    exact ⟨Classical.choose hH', hyI, hyH, hySat, rfl⟩
  · right; right; left
    obtain ⟨hxI, hxV, hxSat⟩ := Classical.choose_spec hV'
    exact ⟨Classical.choose hV', hxI, hxV, hxSat, rfl⟩
  · right; right; right
    push Not at hH' hV'
    obtain ⟨hzB, hzE, hnotZ⟩ := Classical.choose_spec hA'
    exact ⟨hH', hV', Classical.choose hA', hzB, hzE, hnotZ, rfl⟩
  · left; rfl

/-- The deterministic slow saturation run reaches a fixed point by time $n^2 + 2 n$ whose effective
occupied set dominates `crossGrowthPeriodicInf` and has no unsaturated $M$-saturated horizontal
lines. -/
theorem exists_slowSatRun_stable (r s ρ n M : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    ∃ T ≤ n ^ 2 + 2 * n,
      crossGrowthPeriodicInf (finiteLZeroSet r s s) ρ n ξ₀ ⊆
        (slowSatRun r s ρ n M ξ₀ T).eff n ∧
      ∀ y ∈ Finset.Ico (0 : ℤ) n, y ∉ (slowSatRun r s ρ n M ξ₀ T).horizH →
        ¬ IsHorizMSat r n M ((slowSatRun r s ρ n M ξ₀ T).eff n) y := by
  classical
  let f := slowSatRun r s ρ n M ξ₀
  have hvalid := isValidSlowSatRun_slowSatRun r s ρ n M ξ₀
  let μ : ℕ → ℕ := fun t ↦ #(f t).occA + #(f t).horizH + #(f t).vertV
  have hμ_le : ∀ t, μ t ≤ n ^ 2 + 2 * n := fun t ↦ by
    obtain ⟨hA, hH, hV⟩ := ((isValidSlowSatRun_def ..).mp hvalid).2.1 t
    have cA : #(f t).occA ≤ n ^ 2 := (Finset.card_le_card hA).trans_eq (card_latticeBox2D n)
    have cH : #(f t).horizH ≤ n :=
      (Finset.card_le_card hH).trans_eq (by simp)
    have cV : #(f t).vertV ≤ n :=
      (Finset.card_le_card hV).trans_eq (by simp)
    dsimp only [μ]; omega
  have hidle_exists : ∃ T ≤ n ^ 2 + 2 * n, f (T + 1) = f T := by
    by_contra hall; push Not at hall
    have hstrict : ∀ t ≤ n ^ 2 + 2 * n, μ t + 1 ≤ μ (t + 1) := by
      intro t ht
      have hne := hall t ht
      rcases ((isValidSlowSatRun_def ..).mp hvalid).2.2 t with
        h | ⟨y, _, hyH, _, h⟩ | ⟨x, _, hxV, _, h⟩ | ⟨_, _, z, _, hzE, _, h⟩
      · exact absurd h hne
      · dsimp only [μ, f]; rw [h]; simp [Finset.card_insert_of_notMem hyH]
      · dsimp only [μ, f]; rw [h]; simp [Finset.card_insert_of_notMem hxV]
      · have hzA : z ∉ (slowSatRun r s ρ n M ξ₀ t).occA := fun hzA ↦
          hzE (mem_slowSatState_eff.mpr (Or.inl hzA))
        dsimp only [μ, f]; rw [h]; simp [Finset.card_insert_of_notMem hzA]
    have hgrow : ∀ t ≤ n ^ 2 + 2 * n + 1, t ≤ μ t := by
      intro t; induction t with
      | zero => intro _; exact Nat.zero_le _
      | succ t ih => intro ht; have := ih (by omega); have := hstrict t (by omega); omega
    have := hgrow (n ^ 2 + 2 * n + 1) le_rfl
    have := hμ_le (n ^ 2 + 2 * n + 1)
    omega
  obtain ⟨T, hTle, hTidle⟩ := hidle_exists
  have hnoH : ∀ y ∈ Finset.Ico (0 : ℤ) n, y ∉ (f T).horizH →
      ¬ IsHorizMSat r n M ((f T).eff n) y := by
    intro y hyI hyH hySat
    have hH : ∃ y ∈ Finset.Ico (0 : ℤ) n, y ∉ (f T).horizH ∧ IsHorizMSat r n M ((f T).eff n) y :=
      ⟨y, hyI, hyH, hySat⟩
    have hstep : f (T + 1) = { f T with horizH := insert (Classical.choose hH) (f T).horizH } := by
      simp only [f, slowSatRun, slowSatStep, dite_eq_left hH]
    rw [hTidle] at hstep
    have hmem : Classical.choose hH ∈ (f T).horizH := by
      have h2 : (f T).horizH = insert (Classical.choose hH) (f T).horizH :=
        congrArg SlowSatState.horizH hstep
      exact Eq.mpr (congrArg (Classical.choose hH ∈ ·) h2) (Finset.mem_insert_self _ _)
    exact (Classical.choose_spec hH).2.1 hmem
  have hnoV : ∀ x ∈ Finset.Ico (0 : ℤ) n, x ∉ (f T).vertV →
      ¬ IsVertMSat r n M ((f T).eff n) x := by
    intro x hxI hxV hxSat
    have hH' : ¬ ∃ y ∈ Finset.Ico (0 : ℤ) n, y ∉ (f T).horizH ∧
        IsHorizMSat r n M ((f T).eff n) y := by
      rintro ⟨y, hyI, hyH, hySat⟩; exact hnoH y hyI hyH hySat
    have hV : ∃ x ∈ Finset.Ico (0 : ℤ) n, x ∉ (f T).vertV ∧ IsVertMSat r n M ((f T).eff n) x :=
      ⟨x, hxI, hxV, hxSat⟩
    have hstep : f (T + 1) = { f T with vertV := insert (Classical.choose hV) (f T).vertV } := by
      simp only [f, slowSatRun, slowSatStep, dite_eq_right hH', dite_eq_left hV]
    rw [hTidle] at hstep
    have hmem : Classical.choose hV ∈ (f T).vertV := by
      have h2 : (f T).vertV = insert (Classical.choose hV) (f T).vertV :=
        congrArg SlowSatState.vertV hstep
      exact Eq.mpr (congrArg (Classical.choose hV ∈ ·) h2) (Finset.mem_insert_self _ _)
    exact (Classical.choose_spec hV).2.1 hmem
  have hnoA : ∀ z ∈ latticeBox2D n, z ∉ (f T).eff n →
      (crossPeriodicHorizCount ρ n z ((f T).eff n),
        crossPeriodicVertCount ρ n z ((f T).eff n)) ∈ finiteLZeroSet r s s := by
    intro z hzB hzE
    by_contra hnotZ
    have hH' : ¬ ∃ y ∈ Finset.Ico (0 : ℤ) n, y ∉ (f T).horizH ∧
        IsHorizMSat r n M ((f T).eff n) y := by
      rintro ⟨y, hyI, hyH, hySat⟩; exact hnoH y hyI hyH hySat
    have hV' : ¬ ∃ x ∈ Finset.Ico (0 : ℤ) n, x ∉ (f T).vertV ∧
        IsVertMSat r n M ((f T).eff n) x := by
      rintro ⟨x, hxI, hxV, hxSat⟩; exact hnoV x hxI hxV hxSat
    have hA : ∃ z ∈ latticeBox2D n, z ∉ (f T).eff n ∧
        (crossPeriodicHorizCount ρ n z ((f T).eff n),
          crossPeriodicVertCount ρ n z ((f T).eff n)) ∉ finiteLZeroSet r s s :=
      ⟨z, hzB, hzE, hnotZ⟩
    have hstep : f (T + 1) = { f T with occA := insert (Classical.choose hA) (f T).occA } := by
      simp only [f, slowSatRun, slowSatStep, dite_eq_right hH', dite_eq_right hV', dite_eq_left hA]
    rw [hTidle] at hstep
    have hmem : Classical.choose hA ∈ (f T).occA := by
      have h2 : (f T).occA = insert (Classical.choose hA) (f T).occA :=
        congrArg SlowSatState.occA hstep
      exact Eq.mpr (congrArg (Classical.choose hA ∈ ·) h2) (Finset.mem_insert_self _ _)
    exact (Classical.choose_spec hA).2.1 (mem_slowSatState_eff.mpr (Or.inl hmem))
  have hdom : ∀ k, crossGrowthPeriodic (finiteLZeroSet r s s) ρ n ξ₀ k ⊆ (f T).eff n := by
    intro k; induction k with
    | zero =>
      intro z hz; rw [crossGrowthPeriodic_zero] at hz
      have hz0 : z ∈ (f 0).occA := mem_slowSatInit_occA.mpr ⟨Finset.mem_coe.mp hz.2, hz.1⟩
      exact mem_slowSatState_eff.mpr (Or.inl (hvalid.occA_mono (Nat.zero_le T) hz0))
    | succ k ih =>
      intro z hz; rw [crossGrowthPeriodic_succ, crossPeriodicStep_def] at hz
      rcases hz with ⟨hprev, _⟩ | ⟨hzB, hnotZ⟩
      · exact ih hprev
      · by_contra hzE
        have hZ := hnoA z (Finset.mem_coe.mp hzB) hzE
        have hu : crossPeriodicHorizCount ρ n z
            (crossGrowthPeriodic (finiteLZeroSet r s s) ρ n ξ₀ k) ≤
            crossPeriodicHorizCount ρ n z ((f T).eff n) := by
          rw [crossPeriodicHorizCount_def, crossPeriodicHorizCount_def]
          exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ ih)
            ((crossPeriodicHorizNhd ρ n z).finite_toSet.inter_of_left _)
        have hv : crossPeriodicVertCount ρ n z
            (crossGrowthPeriodic (finiteLZeroSet r s s) ρ n ξ₀ k) ≤
            crossPeriodicVertCount ρ n z ((f T).eff n) := by
          rw [crossPeriodicVertCount_def, crossPeriodicVertCount_def]
          exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ ih)
            ((crossPeriodicVertNhd ρ n z).finite_toSet.inter_of_left _)
        exact hnotZ (isLowerSet_finiteLZeroSet r s s (Prod.mk_le_mk.mpr ⟨hu, hv⟩) hZ)
  refine ⟨T, hTle, ?_, hnoH⟩
  rw [crossGrowthPeriodicInf_eq]
  exact hdom (n ^ 2)

end SlowSatBase

end Papers.arxiv_2305_04378
