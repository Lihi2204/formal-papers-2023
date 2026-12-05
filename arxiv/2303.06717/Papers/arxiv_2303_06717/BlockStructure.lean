module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Stern, "On the Number of Distinct
   Tilings of Finite Subsets of $\mathbb{Z}^{d}$ With Tiles of Fixed Size", arXiv:2303.06717,
   https://arxiv.org/abs/2303.06717v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06717.SegmentRift

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Meta-Points, Block Structure, and Expansion/Compression Bijection

Formalization of Definition  and the block-structure / expansion-compression
bijection underlying Lemmas  and  in Section 3 of
Jesse Stern, *On the Number of Distinct Tilings of Finite Subsets of $\mathbb{Z}^{d}$ With Tiles
of Fixed Size* (`arXiv:2303.06717`).

## Main declarations

- `metaPoint`, `metaSegment`, `metaRift`: meta-points $x^*$, meta-segments $s^*_i$, and
  meta-rifts $r^*_i$.
- `expandA`, `expandB`, `expandTiling`, `compressA`, `compressB`, `compressTiling`: expansion and
  compression maps between $\mathcal{T}(\alpha / k_s, [n / (k_s + k_r)])$ and
  $\mathcal{T}(\alpha, [n], (k_s, k_r))$.
- `block_structure_of_mem_tilings`: every tiling with $k_r > 0$ decomposes into blocks of length
  $d = k_s + k_r$, forcing $k_s \mid k_r$ and $d \mid n$.
- `expandEquiv`, `card_tilingsWithSegRift_of_pos`: exact bijection between
  $\mathcal{T}(\alpha / k_s, [n / d]) \setminus \mathcal{T}(\alpha / k_s, [n / d], (1, \cdot))$
  and $\mathcal{T}(\alpha, [n], (k_s, k_r))$.

## Source correspondence

Compiled `main.tex` (`arXiv:2303.06717`):
-  (L259–268): `metaPoint`, `metaSegment`, `metaRift`.
- Structural core of  (L243–255) and  (L270–282):
  `block_structure_of_mem_tilings`, `expandEquiv`, `card_tilingsWithSegRift_of_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06717

open scoped Pointwise

/-! ### 1. Meta-Points, Compression, and Expansion Maps -/

/-- The $x$-th meta-point $x^* = [(x - 1)(k_s + k_r) + 1, x(k_s + k_r)]$ of $[n]$. -/
def metaPoint (ks kr : ℕ) (x : ℤ) : Finset ℤ :=
  Finset.Icc ((x - 1) * ((ks + kr : ℕ) : ℤ) + 1) (x * ((ks + kr : ℕ) : ℤ))

lemma metaPoint_def (ks kr : ℕ) (x : ℤ) :
    metaPoint ks kr x =
      Finset.Icc ((x - 1) * ((ks + kr : ℕ) : ℤ) + 1) (x * ((ks + kr : ℕ) : ℤ)) := by
  unfold metaPoint; rfl

/-- The compressed tile $A_0$ indexing active meta-points of $A$. -/
def compressA (ks kr : ℕ) (A : Finset ℤ) : Finset ℤ :=
  A.image fun a ↦ (a - 1) / ((ks + kr : ℕ) : ℤ) + 1

lemma compressA_def (ks kr : ℕ) (A : Finset ℤ) :
    compressA ks kr A = A.image fun a ↦ (a - 1) / ((ks + kr : ℕ) : ℤ) + 1 := by
  unfold compressA; rfl

/-- The compressed translation set $B_0$ indexing active meta-point shifts of $B$. -/
def compressB (ks kr : ℕ) (B : Finset ℤ) : Finset ℤ :=
  B.image fun b ↦ b / ((ks + kr : ℕ) : ℤ)

lemma compressB_def (ks kr : ℕ) (B : Finset ℤ) :
    compressB ks kr B = B.image fun b ↦ b / ((ks + kr : ℕ) : ℤ) := by
  unfold compressB; rfl

/-- The $i$-th meta-segment $s^*_i$ of $A$ in $[n]$. -/
def metaSegment (A : Finset ℤ) (n i : ℕ) : Finset (Finset ℤ) :=
  let ks := firstSegSize A n
  let kr := firstRiftSize A n
  (segment (compressA ks kr A) (n / (ks + kr)) i).image (metaPoint ks kr)

/-- The $i$-th meta-rift $r^*_i$ of $A$ in $[n]$. -/
def metaRift (A : Finset ℤ) (n i : ℕ) : Finset (Finset ℤ) :=
  let ks := firstSegSize A n
  let kr := firstRiftSize A n
  (rift (compressA ks kr A) (n / (ks + kr)) i).image (metaPoint ks kr)

/-- Expanding a compressed tile $A_0 \subset [n / (k_s + k_r)]$ into $[n]$ by replacing each
$m \in A_0$ with the first $k_s$ elements of the $m$-th meta-point. -/
def expandA (ks kr : ℕ) (A₀ : Finset ℤ) : Finset ℤ :=
  A₀.biUnion fun m ↦
    Finset.Icc ((m - 1) * ((ks + kr : ℕ) : ℤ) + 1)
      ((m - 1) * ((ks + kr : ℕ) : ℤ) + (ks : ℤ))

lemma expandA_def (ks kr : ℕ) (A₀ : Finset ℤ) :
    expandA ks kr A₀ =
      A₀.biUnion fun m ↦
        Finset.Icc ((m - 1) * ((ks + kr : ℕ) : ℤ) + 1)
          ((m - 1) * ((ks + kr : ℕ) : ℤ) + (ks : ℤ)) := by
  unfold expandA; rfl

/-- Expanding a compressed translation set $B_0$ by replacing each $b \in B_0$ with
$b(k_s + k_r) + B^*(k_s, k_r)$. -/
def expandB (ks kr : ℕ) (B₀ : Finset ℤ) : Finset ℤ :=
  B₀.biUnion fun b ↦
    (baseShiftSet ks kr).image fun r ↦ b * ((ks + kr : ℕ) : ℤ) + r

lemma expandB_def (ks kr : ℕ) (B₀ : Finset ℤ) :
    expandB ks kr B₀ =
      B₀.biUnion fun b ↦
        (baseShiftSet ks kr).image fun r ↦ b * ((ks + kr : ℕ) : ℤ) + r := by
  unfold expandB; rfl

/-- The expansion map $f_{k_s, k_r}$ of Lemma . -/
def expandTiling (ks kr : ℕ) (p : Finset ℤ × Finset ℤ) : Finset ℤ × Finset ℤ :=
  (expandA ks kr p.1, expandB ks kr p.2)

lemma expandTiling_def (ks kr : ℕ) (p : Finset ℤ × Finset ℤ) :
    expandTiling ks kr p = (expandA ks kr p.1, expandB ks kr p.2) := by
  unfold expandTiling; rfl

/-- The inverse compression map from $\mathcal{T}(\alpha, [n], (k_s, k_r))$ to
$\mathcal{T}(\alpha / k_s, [n / (k_s + k_r)])$. -/
def compressTiling (ks kr : ℕ) (p : Finset ℤ × Finset ℤ) : Finset ℤ × Finset ℤ :=
  (compressA ks kr p.1, compressB ks kr p.2)

lemma compressTiling_def (ks kr : ℕ) (p : Finset ℤ × Finset ℤ) :
    compressTiling ks kr p = (compressA ks kr p.1, compressB ks kr p.2) := by
  unfold compressTiling; rfl

/-! ### 2. Auxiliary Arithmetic & Block-Step Helpers -/

private lemma nat_div_bounds {x d : ℕ} (hd : 0 < d) :
    ((x / d : ℕ) : ℤ) * (d : ℤ) ≤ (x : ℤ) ∧
      (x : ℤ) ≤ (((x / d : ℕ) : ℤ) + 1) * (d : ℤ) - 1 := by
  have hdiv := Nat.div_add_mod x d
  have hmod := Nat.mod_lt x hd
  have h1 : (x / d) * d ≤ x := Nat.div_mul_le_self x d
  have h2 : x + 1 ≤ (x / d + 1) * d := by nlinarith
  have h1z : ((x / d : ℕ) : ℤ) * (d : ℤ) ≤ (x : ℤ) := by exact_mod_cast h1
  have h2z : (x : ℤ) + 1 ≤ (((x / d : ℕ) : ℤ) + 1) * (d : ℤ) := by exact_mod_cast h2
  exact ⟨h1z, by linarith⟩

private lemma pairwiseDisjoint_expand_Icc (S : Finset ℤ) {ks kr : ℕ} (hkr : 0 < kr) :
    Set.PairwiseDisjoint (S : Set ℤ) fun m ↦
      Finset.Icc ((m - 1) * ((ks + kr : ℕ) : ℤ) + 1)
        ((m - 1) * ((ks + kr : ℕ) : ℤ) + (ks : ℤ)) := by
  intro m₁ _ m₂ _ hne
  simp only [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [Finset.mem_Icc] at hx₁ hx₂
  have hd_eq : ((ks + kr : ℕ) : ℤ) = (ks : ℤ) + (kr : ℤ) := Nat.cast_add ks kr
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmul : m₁ * ((ks + kr : ℕ) : ℤ) ≤ (m₂ - 1) * ((ks + kr : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    linarith
  · have hmul : m₂ * ((ks + kr : ℕ) : ℤ) ≤ (m₁ - 1) * ((ks + kr : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    linarith

private lemma block_step_covered {α n ks kr t u v : ℕ} {A B : Finset ℤ}
    (h : (A, B) ∈ tilings α (interval n))
    (hks : 0 < ks) (hdvd : ks ∣ kr) (hu_lt : u < t) (hv_lt : v < t) (huv_eq : u + v = t)
    (huA : Finset.Icc ((u : ℤ) * ((ks + kr : ℕ) : ℤ) + 1)
      ((u : ℤ) * ((ks + kr : ℕ) : ℤ) + (ks : ℤ)) ⊆ A)
    (hvB : ((baseShiftSet ks kr).image fun r ↦ (v : ℤ) * ((ks + kr : ℕ) : ℤ) + r) ⊆ B) :
    (t + 1) * (ks + kr) ≤ n ∧
      A.filter (fun a ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ≤ a ∧
        a ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ)) = ∅ ∧
      B.filter (fun b ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) ≤ b ∧
        b ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) - 1) = ∅ := by
  obtain ⟨_, hT, hcan, _, _, h1, _⟩ := mem_tilings_interval_props h
  have hbase := isValidTiling_interval_baseShiftSet hks hdvd
  have hd_eq : ((ks + kr : ℕ) : ℤ) = (ks : ℤ) + (kr : ℤ) := Nat.cast_add ks kr
  have hu_pos : 0 < u := by omega
  have hv_pos : 0 < v := by omega
  have hMt_cov : ∀ x : ℤ, (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ≤ x →
      x ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) →
      ∃ a ∈ Finset.Icc ((u : ℤ) * ((ks + kr : ℕ) : ℤ) + 1)
        ((u : ℤ) * ((ks + kr : ℕ) : ℤ) + (ks : ℤ)),
      ∃ b ∈ (baseShiftSet ks kr).image (fun r ↦ (v : ℤ) * ((ks + kr : ℕ) : ℤ) + r),
        a + b = x := by
    intro x hxlo hxhi
    have hy : x - (t : ℤ) * ((ks + kr : ℕ) : ℤ) ∈ interval (ks + kr) :=
      mem_interval.mpr ⟨by linarith, by linarith⟩
    rw [← hbase.add_eq] at hy
    obtain ⟨a₀, ha₀, r₀, hr₀, har⟩ := Finset.mem_add.mp hy
    obtain ⟨ha₀1, ha₀ks⟩ := mem_interval.mp ha₀
    refine ⟨(u : ℤ) * ((ks + kr : ℕ) : ℤ) + a₀, Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩,
      (v : ℤ) * ((ks + kr : ℕ) : ℤ) + r₀, Finset.mem_image_of_mem _ hr₀, ?_⟩
    have huv_z : (u : ℤ) + (v : ℤ) = (t : ℤ) := by exact_mod_cast huv_eq
    nlinarith
  have hle_n : (t + 1) * (ks + kr) ≤ n := by
    have hlo : (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) := by
      nlinarith
    obtain ⟨a, ha, b, hb, hab⟩ := hMt_cov (((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ)) hlo le_rfl
    have hmem : ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) ∈ interval n :=
      hab ▸ hT.add_mem (huA ha) (hvB hb)
    have hle_z : (((t + 1) * (ks + kr) : ℕ) : ℤ) ≤ (n : ℤ) := by
      have := (mem_interval.mp hmem).2
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact this
    exact_mod_cast hle_z
  refine ⟨hle_n, ?_, ?_⟩
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    obtain ⟨haA, halo, hahi⟩ := Finset.mem_filter.mp ha
    obtain ⟨a', ha', b', hb', hab'⟩ := hMt_cov a halo hahi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb'
    have hr0 := (baseShiftSet_bounds hdvd hr).1
    have heq := hT.add_injOn (huA ha') (hvB hb') haA hcan.zero_mem (by linarith)
    have hvd_pos : (0 : ℤ) < (v : ℤ) * ((ks + kr : ℕ) : ℤ) := by positivity
    linarith [heq.2]
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro b hb
    obtain ⟨hbB, hblo, hbhi⟩ := Finset.mem_filter.mp hb
    obtain ⟨a', ha', b', hb', hab'⟩ := hMt_cov (1 + b) (by linarith) (by linarith)
    have heq := hT.add_injOn (huA ha') (hvB hb') h1 hbB hab'
    have hud_pos : (0 : ℤ) < (u : ℤ) * ((ks + kr : ℕ) : ℤ) := by positivity
    have ha'_lo := (Finset.mem_Icc.mp ha').1
    linarith [heq.1]

private lemma block_step_startA {α n t : ℕ} {A B : Finset ℤ}
    (h : (A, B) ∈ tilings α (interval n)) (hkr : 0 < firstRiftSize A n) (ht_pos : 0 < t)
    (htd1A : (t : ℤ) * ((firstSegSize A n + firstRiftSize A n : ℕ) : ℤ) + 1 ∈ A)
    (htd_notA : (t : ℤ) * ((firstSegSize A n + firstRiftSize A n : ℕ) : ℤ) ∉ A) :
    let ks := firstSegSize A n
    let kr := firstRiftSize A n
    (t + 1) * (ks + kr) ≤ n ∧
      A.filter (fun a ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ≤ a ∧
        a ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ)) =
        Finset.Icc ((t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1)
          ((t : ℤ) * ((ks + kr : ℕ) : ℤ) + (ks : ℤ)) ∧
      B.filter (fun b ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) ≤ b ∧
        b ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) - 1) = ∅ := by
  obtain ⟨_, hT, hcan, _, _, h1, hks⟩ := mem_tilings_interval_props h
  set ks := firstSegSize A n
  set kr := firstRiftSize A n
  have hd_eq : ((ks + kr : ℕ) : ℤ) = (ks : ℤ) + (kr : ℤ) := Nat.cast_add ks kr
  have hdvd : ks ∣ kr := (filter_snd_le_eq_baseShiftSet h hkr).1
  have hBstar : baseShiftSet ks kr ⊆ B := baseShiftSet_subset_snd h hkr
  have hbase := isValidTiling_interval_baseShiftSet hks hdvd
  have hseg_sub :
      Finset.Icc ((t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1)
        ((t : ℤ) * ((ks + kr : ℕ) : ℤ) + (ks : ℤ)) ⊆ A := by
    have hseg := Icc_subset_of_mem_and_prev_notMem h htd1A (by simpa using htd_notA)
    have heq : (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 + (ks : ℤ) - 1 =
        (t : ℤ) * ((ks + kr : ℕ) : ℤ) + (ks : ℤ) := by ring
    exact heq ▸ hseg
  have hMt_cov : ∀ x : ℤ, (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ≤ x →
      x ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) →
      ∃ a ∈ Finset.Icc ((t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1)
        ((t : ℤ) * ((ks + kr : ℕ) : ℤ) + (ks : ℤ)),
      ∃ b ∈ baseShiftSet ks kr, a + b = x := by
    intro x hxlo hxhi
    have hy : x - (t : ℤ) * ((ks + kr : ℕ) : ℤ) ∈ interval (ks + kr) :=
      mem_interval.mpr ⟨by linarith, by linarith⟩
    rw [← hbase.add_eq] at hy
    obtain ⟨a₀, ha₀, r₀, hr₀, har⟩ := Finset.mem_add.mp hy
    obtain ⟨ha₀1, ha₀ks⟩ := mem_interval.mp ha₀
    exact ⟨(t : ℤ) * ((ks + kr : ℕ) : ℤ) + a₀, Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩,
      r₀, hr₀, by linarith⟩
  have hle_n : (t + 1) * (ks + kr) ≤ n := by
    have hlo : (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) := by
      nlinarith
    obtain ⟨a, ha, b, hb, hab⟩ := hMt_cov (((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ)) hlo le_rfl
    have hmem : ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) ∈ interval n :=
      hab ▸ hT.add_mem (hseg_sub ha) (hBstar hb)
    have hle_z : (((t + 1) * (ks + kr) : ℕ) : ℤ) ≤ (n : ℤ) := by
      have := (mem_interval.mp hmem).2
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact this
    exact_mod_cast hle_z
  refine ⟨hle_n, ?_, ?_⟩
  · ext a
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨haA, halo, hahi⟩
      refine ⟨halo, ?_⟩
      by_contra hgt
      push Not at hgt
      obtain ⟨a', ha', b', hb', hab'⟩ := hMt_cov a halo hahi
      have ha'_le := (Finset.mem_Icc.mp ha').2
      have heq := hT.add_injOn (hseg_sub ha') (hBstar hb') haA hcan.zero_mem (by linarith)
      linarith [heq.1]
    · rintro ⟨halo, hahi⟩
      exact ⟨hseg_sub (Finset.mem_Icc.mpr ⟨halo, hahi⟩), halo, by nlinarith⟩
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro b hb
    obtain ⟨hbB, hblo, hbhi⟩ := Finset.mem_filter.mp hb
    obtain ⟨a', ha', b', hb', hab'⟩ := hMt_cov (1 + b) (by linarith) (by linarith)
    have htd_pos : (0 : ℤ) < (t : ℤ) * ((ks + kr : ℕ) : ℤ) := by positivity
    have ha'_lo := (Finset.mem_Icc.mp ha').1
    have heq := hT.add_injOn (hseg_sub ha') (hBstar hb') h1 hbB hab'
    linarith [heq.1]

private lemma block_step_startB {α n t : ℕ} {A B : Finset ℤ}
    (h : (A, B) ∈ tilings α (interval n)) (hkr : 0 < firstRiftSize A n) (ht_pos : 0 < t)
    (ht_lt : t * (firstSegSize A n + firstRiftSize A n) < n)
    (htd1_notA : (t : ℤ) * ((firstSegSize A n + firstRiftSize A n : ℕ) : ℤ) + 1 ∉ A)
    (hno_earlier : ∀ a ∈ A, ∀ b ∈ B,
      a ≤ (t : ℤ) * ((firstSegSize A n + firstRiftSize A n : ℕ) : ℤ) →
      b < (t : ℤ) * ((firstSegSize A n + firstRiftSize A n : ℕ) : ℤ) →
      a + b < (t : ℤ) * ((firstSegSize A n + firstRiftSize A n : ℕ) : ℤ) + 1 ∨
        ((t : ℤ) + 1) * ((firstSegSize A n + firstRiftSize A n : ℕ) : ℤ) < a + b) :
    let ks := firstSegSize A n
    let kr := firstRiftSize A n
    (t + 1) * (ks + kr) ≤ n ∧
      A.filter (fun a ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ≤ a ∧
        a ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ)) = ∅ ∧
      B.filter (fun b ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) ≤ b ∧
        b ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) - 1) =
        (baseShiftSet ks kr).image fun r ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) + r := by
  obtain ⟨_, hT, hcan, _, hsub, h1, hks⟩ := mem_tilings_interval_props h
  set ks := firstSegSize A n
  set kr := firstRiftSize A n
  have hd_eq : ((ks + kr : ℕ) : ℤ) = (ks : ℤ) + (kr : ℤ) := Nat.cast_add ks kr
  have hdvd : ks ∣ kr := (filter_snd_le_eq_baseShiftSet h hkr).1
  have hBstar : baseShiftSet ks kr ⊆ B := baseShiftSet_subset_snd h hkr
  have hbase := isValidTiling_interval_baseShiftSet hks hdvd
  have hd1_A : ((ks + kr : ℕ) : ℤ) + 1 ∈ A := by
    have := firstSegSize_add_firstRiftSize_add_one_mem hsub h1 hkr
    rwa [hd_eq]
  have hd_notA : ((ks + kr : ℕ) : ℤ) ∉ A := by
    have hmem : ((ks + kr : ℕ) : ℤ) ∈ firstRift A n := by
      rw [firstRift_eq_Icc hsub h1, Finset.mem_Icc]; omega
    exact (Finset.mem_sdiff.mp (firstRift_subset A n hmem)).2
  have hs2_sub : Finset.Icc (((ks + kr : ℕ) : ℤ) + 1) (((ks + kr : ℕ) : ℤ) + (ks : ℤ)) ⊆ A := by
    have hseg := Icc_subset_of_mem_and_prev_notMem h hd1_A (by simpa using hd_notA)
    have heq : ((ks + kr : ℕ) : ℤ) + 1 + (ks : ℤ) - 1 = ((ks + kr : ℕ) : ℤ) + (ks : ℤ) := by ring
    exact heq ▸ hseg
  have htd_B : (t : ℤ) * ((ks + kr : ℕ) : ℤ) ∈ B := by
    have htd1_I : (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ∈ interval n := by
      have hlt_z : (t : ℤ) * ((ks + kr : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast ht_lt
      have hnn : (0 : ℤ) ≤ (t : ℤ) * ((ks + kr : ℕ) : ℤ) := by positivity
      exact mem_interval.mpr ⟨by linarith, by linarith⟩
    rw [← hT.add_eq] at htd1_I
    obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := Finset.mem_add.mp htd1_I
    have ha₁_ge1 : 1 ≤ a₁ := (mem_interval.mp (hsub ha₁)).1
    have hb₁_ge0 : 0 ≤ b₁ := hcan.nonneg hb₁
    have ha₁_le : a₁ ≤ (t : ℤ) * ((ks + kr : ℕ) : ℤ) := by
      by_contra hgt; push Not at hgt
      have : a₁ = (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 := by linarith
      exact htd1_notA (this ▸ ha₁)
    have hb₁_ge : (t : ℤ) * ((ks + kr : ℕ) : ℤ) ≤ b₁ := by
      by_contra hlt; push Not at hlt
      have hbad := hno_earlier a₁ ha₁ b₁ hb₁ ha₁_le hlt
      rcases hbad with h1' | h2'
      · linarith
      · have hpos : (0 : ℤ) < ((ks + kr : ℕ) : ℤ) := by positivity
        linarith
    have : b₁ = (t : ℤ) * ((ks + kr : ℕ) : ℤ) := by linarith
    exact this ▸ hb₁
  have hle_n : (t + 1) * (ks + kr) ≤ n := by
    have hmem : (((ks + kr : ℕ) : ℤ) + (ks : ℤ)) + (t : ℤ) * ((ks + kr : ℕ) : ℤ) ∈ interval n :=
      hT.add_mem (hs2_sub (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) htd_B
    have hle_z : (((t + 1) * (ks + kr) : ℕ) : ℤ) ≤ (n : ℤ) := by
      have := (mem_interval.mp hmem).2
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      linarith
    exact_mod_cast hle_z
  have hA_empty : A.filter (fun a ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ≤ a ∧
      a ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ)) = ∅ := by
    by_contra hne
    have hnon := Finset.nonempty_iff_ne_empty.mpr hne
    set a₀ := (A.filter (fun a ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ≤ a ∧
      a ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ))).min' hnon
    have ha₀_mem := Finset.mem_filter.mp (Finset.min'_mem _ hnon)
    change a₀ ∈ A ∧ (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ≤ a₀ ∧
      a₀ ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) at ha₀_mem
    have ha₀_gt : (t : ℤ) * ((ks + kr : ℕ) : ℤ) + (ks : ℤ) < a₀ := by
      by_contra hle; push Not at hle
      have ha' : a₀ - (t : ℤ) * ((ks + kr : ℕ) : ℤ) ∈ A := firstSegment_subset A n
        (by rw [firstSegment_eq_interval hsub h1, mem_interval]; omega)
      have heq := hT.add_injOn ha' htd_B ha₀_mem.1 hcan.zero_mem (by linarith)
      have htd_pos : (0 : ℤ) < (t : ℤ) * ((ks + kr : ℕ) : ℤ) := by positivity
      linarith [heq.2]
    have ha₀1_notA : a₀ - 1 ∉ A := by
      intro hmem
      have hlt : a₀ ≤ a₀ - 1 := Finset.min'_le _ (a₀ - 1)
        (Finset.mem_filter.mpr ⟨hmem, by linarith, by linarith⟩)
      omega
    have ha₀_seg : Finset.Icc a₀ (a₀ + (ks : ℤ) - 1) ⊆ A :=
      Icc_subset_of_mem_and_prev_notMem h ha₀_mem.1 ha₀1_notA
    have hy : ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) + 1 - (a₀ - 1) ∈ interval (ks + kr) :=
      mem_interval.mpr ⟨by linarith, by linarith⟩
    rw [← hbase.add_eq] at hy
    obtain ⟨a', ha', r', hr', har'⟩ := Finset.mem_add.mp hy
    obtain ⟨ha'1, ha'ks⟩ := mem_interval.mp ha'
    have ha'_mem : a₀ - 1 + a' ∈ A := ha₀_seg (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have heq := hT.add_injOn ha'_mem (hBstar hr') hd1_A htd_B (by linarith)
    have hr'_le := (baseShiftSet_bounds hdvd hr').2
    have htd_ge : ((ks + kr : ℕ) : ℤ) ≤ (t : ℤ) * ((ks + kr : ℕ) : ℤ) := by
      have h1' : 1 * (ks + kr) ≤ t * (ks + kr) := Nat.mul_le_mul_right _ ht_pos
      simpa using (show ((1 * (ks + kr) : ℕ) : ℤ) ≤ ((t * (ks + kr) : ℕ) : ℤ) by exact_mod_cast h1')
    linarith [heq.2]
  set Bt := B.filter (fun b ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) ≤ b ∧
    b ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) - 1)
  have hBt_le : ∀ b ∈ Bt, b ≤ (t : ℤ) * ((ks + kr : ℕ) : ℤ) + (kr : ℤ) := by
    intro b hb
    obtain ⟨hbB, hblo, hbhi⟩ := Finset.mem_filter.mp hb
    by_contra hgt; push Not at hgt
    have ha' : ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) + 1 - b ∈ A := firstSegment_subset A n
      (by rw [firstSegment_eq_interval hsub h1, mem_interval]; constructor <;> linarith)
    have heq := hT.add_injOn ha' hbB hd1_A htd_B (by linarith)
    linarith [heq.2]
  set Bt' := Bt.image fun b ↦ b - (t : ℤ) * ((ks + kr : ℕ) : ℤ)
  have hBt'_tiling : IsValidTiling (interval ks) Bt' (interval (ks + kr)) := by
    rw [isValidTiling_iff_add_subset_and_injOn]
    refine ⟨?_, ?_⟩
    · ext y
      rw [Finset.mem_add, mem_interval]
      constructor
      · rintro ⟨a, ha, b', hb', rfl⟩
        obtain ⟨ha1, haks⟩ := mem_interval.mp ha
        obtain ⟨b, hbBt, rfl⟩ := Finset.mem_image.mp hb'
        have hblo := (Finset.mem_filter.mp hbBt).2.1
        have hbkr := hBt_le b hbBt
        constructor <;> linarith
      · rintro ⟨hy1, hyhi⟩
        have hle_nz : ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) ≤ (n : ℤ) := by
          have hcast : (((t + 1) * (ks + kr) : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hle_n
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
          exact hcast
        have hnn : (0 : ℤ) ≤ (t : ℤ) * ((ks + kr : ℕ) : ℤ) := by positivity
        have hxI : (t : ℤ) * ((ks + kr : ℕ) : ℤ) + y ∈ interval n :=
          mem_interval.mpr ⟨by linarith, by linarith⟩
        rw [← hT.add_eq] at hxI
        obtain ⟨a, haA, b, hbB, hab⟩ := Finset.mem_add.mp hxI
        have ha1 : 1 ≤ a := (mem_interval.mp (hsub haA)).1
        have hb0 : 0 ≤ b := hcan.nonneg hbB
        have ha_le_td : a ≤ (t : ℤ) * ((ks + kr : ℕ) : ℤ) := by
          by_contra hgt; push Not at hgt
          have : a ∈ A.filter (fun x ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ≤ x ∧
              x ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ)) :=
            Finset.mem_filter.mpr ⟨haA, by linarith, by linarith⟩
          rw [hA_empty] at this
          exact Finset.notMem_empty _ this
        have hb_ge_td : (t : ℤ) * ((ks + kr : ℕ) : ℤ) ≤ b := by
          by_contra hlt; push Not at hlt
          have hbad := hno_earlier a haA b hbB ha_le_td hlt
          rcases hbad with h1' | h2' <;> linarith
        have ha_le_ks : a ≤ ks := by
          by_contra hgt; push Not at hgt
          have ha_fr : a ∈ firstRift A n := by
            rw [firstRift_eq_Icc hsub h1, Finset.mem_Icc]
            constructor <;> linarith
          exact (Finset.mem_sdiff.mp (firstRift_subset A n ha_fr)).2 haA
        have hbBt : b ∈ Bt := Finset.mem_filter.mpr ⟨hbB, hb_ge_td, by linarith⟩
        exact ⟨a, mem_interval.mpr ⟨ha1, ha_le_ks⟩,
          b - (t : ℤ) * ((ks + kr : ℕ) : ℤ), Finset.mem_image_of_mem _ hbBt, by linarith⟩
    · intro a₁ ha₁ b₁' hb₁' a₂ ha₂ b₂' hb₂' heq
      obtain ⟨b₁, hb₁Bt, rfl⟩ := Finset.mem_image.mp hb₁'
      obtain ⟨b₂, hb₂Bt, rfl⟩ := Finset.mem_image.mp hb₂'
      have ha₁A : a₁ ∈ A :=
        firstSegment_subset A n ((firstSegment_eq_interval hsub h1).symm ▸ ha₁)
      have ha₂A : a₂ ∈ A :=
        firstSegment_subset A n ((firstSegment_eq_interval hsub h1).symm ▸ ha₂)
      have hpair := hT.add_injOn ha₁A (Finset.mem_filter.mp hb₁Bt).1
        ha₂A (Finset.mem_filter.mp hb₂Bt).1 (by linarith)
      exact ⟨hpair.1, by linarith [hpair.2]⟩
  have hBt'_eq : Bt' = baseShiftSet ks kr :=
    hBt'_tiling.right_unique_int (interval_nonempty hks) hbase
  refine ⟨hle_n, hA_empty, ?_⟩
  ext b
  rw [← hBt'_eq, Finset.mem_image]
  constructor
  · intro hbBt
    exact ⟨b - (t : ℤ) * ((ks + kr : ℕ) : ℤ), Finset.mem_image_of_mem _ hbBt, by linarith⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨b₀, hb₀Bt, rfl⟩ := Finset.mem_image.mp hr
    have : (t : ℤ) * ((ks + kr : ℕ) : ℤ) + (b₀ - (t : ℤ) * ((ks + kr : ℕ) : ℤ)) = b₀ := by ring
    rwa [this]

/-! ### 3. Block-Structure Theorem for $k_r > 0$ -/

/-- Complete block-structure theorem for canonical tilings $(A, B) \in \mathcal{T}(\alpha, [n])$
with $k_r > 0$: setting $d = k_s + k_r$, every block $M_t = [td + 1, (t+1)d]$ intersects $A$ in
either $\emptyset$ or $[td + 1, td + k_s]$, every shift block $N_t = [td, (t+1)d - 1]$ intersects
$B$ in either $\emptyset$ or $td + B^*(k_s, k_r)$, and $d \mid n$. -/
theorem block_structure_of_mem_tilings {α n : ℕ} {A B : Finset ℤ}
    (h : (A, B) ∈ tilings α (interval n)) (hkr : 0 < firstRiftSize A n) :
    let ks := firstSegSize A n
    let kr := firstRiftSize A n
    let d := ks + kr
    ks ∣ kr ∧ d ∣ n ∧
      (∀ t : ℕ, t * d < n →
        (t + 1) * d ≤ n ∧
        (A.filter (fun a ↦ (t : ℤ) * (d : ℤ) + 1 ≤ a ∧ a ≤ ((t : ℤ) + 1) * (d : ℤ)) = ∅ ∨
          A.filter (fun a ↦ (t : ℤ) * (d : ℤ) + 1 ≤ a ∧ a ≤ ((t : ℤ) + 1) * (d : ℤ)) =
            Finset.Icc ((t : ℤ) * (d : ℤ) + 1) ((t : ℤ) * (d : ℤ) + (ks : ℤ))) ∧
        (B.filter (fun b ↦ (t : ℤ) * (d : ℤ) ≤ b ∧ b ≤ ((t : ℤ) + 1) * (d : ℤ) - 1) = ∅ ∨
          B.filter (fun b ↦ (t : ℤ) * (d : ℤ) ≤ b ∧ b ≤ ((t : ℤ) + 1) * (d : ℤ) - 1) =
            (baseShiftSet ks kr).image fun r ↦ (t : ℤ) * (d : ℤ) + r)) := by
  obtain ⟨_, _, hcan, _, hsub, h1, hks⟩ := mem_tilings_interval_props h
  set ks := firstSegSize A n
  set kr := firstRiftSize A n
  have hd_pos : 0 < ks + kr := by omega
  have hd_eq : ((ks + kr : ℕ) : ℤ) = (ks : ℤ) + (kr : ℤ) := Nat.cast_add ks kr
  obtain ⟨hdvd, hB0_filt⟩ := filter_snd_le_eq_baseShiftSet h hkr
  have hBstar : baseShiftSet ks kr ⊆ B := baseShiftSet_subset_snd h hkr
  have hd1_A : ((ks + kr : ℕ) : ℤ) + 1 ∈ A := by
    have := firstSegSize_add_firstRiftSize_add_one_mem hsub h1 hkr
    rwa [hd_eq]
  have hblocks : ∀ t : ℕ, t * (ks + kr) < n →
      (t + 1) * (ks + kr) ≤ n ∧
      (A.filter (fun a ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ≤ a ∧
          a ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ)) = ∅ ∨
        A.filter (fun a ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ≤ a ∧
          a ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ)) =
          Finset.Icc ((t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1)
            ((t : ℤ) * ((ks + kr : ℕ) : ℤ) + (ks : ℤ))) ∧
      (B.filter (fun b ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) ≤ b ∧
          b ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) - 1) = ∅ ∨
        B.filter (fun b ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) ≤ b ∧
          b ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) - 1) =
          (baseShiftSet ks kr).image fun r ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) + r) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht_lt
      rcases eq_or_ne t 0 with rfl | ht0
      · have hd_le_n : ks + kr ≤ n := by have := (mem_interval.mp (hsub hd1_A)).2; omega
        refine ⟨by omega, Or.inr ?_, Or.inr ?_⟩
        · ext a
          simp only [Nat.cast_zero, zero_mul, zero_add, one_mul, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨haA, ha1, had⟩
            refine ⟨ha1, ?_⟩
            by_contra hgt; push Not at hgt
            have ha_fr : a ∈ firstRift A n := by
              rw [firstRift_eq_Icc hsub h1, Finset.mem_Icc]; omega
            exact (Finset.mem_sdiff.mp (firstRift_subset A n ha_fr)).2 haA
          · rintro ⟨ha1, haks⟩
            have haA : a ∈ A := firstSegment_subset A n
              ((firstSegment_eq_interval hsub h1).symm ▸ mem_interval.mpr ⟨ha1, haks⟩)
            exact ⟨haA, ha1, by omega⟩
        · ext b
          simp only [Nat.cast_zero, zero_mul, one_mul, zero_add, Finset.mem_filter,
            Finset.mem_image]
          constructor
          · rintro ⟨hbB, _, hbd⟩
            exact ⟨b, by rw [← hB0_filt, Finset.mem_filter]; exact ⟨hbB, by omega⟩, rfl⟩
          · rintro ⟨r, hr, rfl⟩
            obtain ⟨hr0, hrkr⟩ := baseShiftSet_bounds hdvd hr
            exact ⟨hBstar hr, hr0, by omega⟩
      · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
        have hA_prev : ∀ a ∈ A, a ≤ (t : ℤ) * ((ks + kr : ℕ) : ℤ) →
            ∃ u : ℕ, u < t ∧ (u : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ≤ a ∧
              a ≤ (u : ℤ) * ((ks + kr : ℕ) : ℤ) + (ks : ℤ) ∧
              Finset.Icc ((u : ℤ) * ((ks + kr : ℕ) : ℤ) + 1)
                ((u : ℤ) * ((ks + kr : ℕ) : ℤ) + (ks : ℤ)) ⊆ A := by
          intro a haA hale
          have ha1 : 1 ≤ a := (mem_interval.mp (hsub haA)).1
          set u := (a - 1).toNat / (ks + kr)
          have hlt_nat : (a - 1).toNat < t * (ks + kr) := by
            have h1' : (a - 1) < (t : ℤ) * ((ks + kr : ℕ) : ℤ) := by linarith
            have h2' : ((a - 1).toNat : ℤ) < ((t * (ks + kr) : ℕ) : ℤ) := by
              rw [Int.toNat_of_nonneg (by omega)]; push_cast; exact h1'
            exact_mod_cast h2'
          have hu_lt : u < t := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hdb := nat_div_bounds (x := (a - 1).toNat) hd_pos
          have ha_eq : ((a - 1).toNat : ℤ) = a - 1 := Int.toNat_of_nonneg (by omega)
          have hu_lt_n : u * (ks + kr) < n :=
            lt_trans (Nat.mul_lt_mul_of_pos_right hu_lt hd_pos) ht_lt
          have hblockA := (ih u hu_lt hu_lt_n).2.1
          have ha_in_filt : a ∈ A.filter (fun x ↦ (u : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ≤ x ∧
              x ≤ ((u : ℤ) + 1) * ((ks + kr : ℕ) : ℤ)) :=
            Finset.mem_filter.mpr ⟨haA, by linarith, by linarith⟩
          rcases hblockA with hemp | hIcc
          · rw [hemp] at ha_in_filt; exact absurd ha_in_filt (Finset.notMem_empty _)
          · rw [hIcc, Finset.mem_Icc] at ha_in_filt
            refine ⟨u, hu_lt, ha_in_filt.1, ha_in_filt.2, fun x hx ↦ ?_⟩
            rw [← hIcc] at hx
            exact (Finset.mem_filter.mp hx).1
        have hB_prev : ∀ b ∈ B, b < (t : ℤ) * ((ks + kr : ℕ) : ℤ) →
            ∃ v : ℕ, v < t ∧
              b ∈ ((baseShiftSet ks kr).image fun r ↦ (v : ℤ) * ((ks + kr : ℕ) : ℤ) + r) ∧
              ((baseShiftSet ks kr).image fun r ↦ (v : ℤ) * ((ks + kr : ℕ) : ℤ) + r) ⊆ B := by
          intro b hbB hblt
          have hb0 : 0 ≤ b := hcan.nonneg hbB
          set v := b.toNat / (ks + kr)
          have hlt_nat : b.toNat < t * (ks + kr) := by
            have h2' : (b.toNat : ℤ) < ((t * (ks + kr) : ℕ) : ℤ) := by
              rw [Int.toNat_of_nonneg hb0]; push_cast; exact hblt
            exact_mod_cast h2'
          have hv_lt : v < t := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hdb := nat_div_bounds (x := b.toNat) hd_pos
          have hb_eq : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
          have hv_lt_n : v * (ks + kr) < n :=
            lt_trans (Nat.mul_lt_mul_of_pos_right hv_lt hd_pos) ht_lt
          have hblockB := (ih v hv_lt hv_lt_n).2.2
          have hb_in_filt : b ∈ B.filter (fun y ↦ (v : ℤ) * ((ks + kr : ℕ) : ℤ) ≤ y ∧
              y ≤ ((v : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) - 1) :=
            Finset.mem_filter.mpr ⟨hbB, by linarith, by linarith⟩
          rcases hblockB with hemp | himg
          · rw [hemp] at hb_in_filt; exact absurd hb_in_filt (Finset.notMem_empty _)
          · rw [himg] at hb_in_filt
            refine ⟨v, hv_lt, hb_in_filt, fun y hy ↦ ?_⟩
            rw [← himg] at hy
            exact (Finset.mem_filter.mp hy).1
        by_cases hcov : ∃ u v : ℕ, u < t ∧ v < t ∧ u + v = t ∧
            Finset.Icc ((u : ℤ) * ((ks + kr : ℕ) : ℤ) + 1)
              ((u : ℤ) * ((ks + kr : ℕ) : ℤ) + (ks : ℤ)) ⊆ A ∧
            ((baseShiftSet ks kr).image fun r ↦ (v : ℤ) * ((ks + kr : ℕ) : ℤ) + r) ⊆ B
        · obtain ⟨u, v, hu_lt, hv_lt, huv_eq, huA, hvB⟩ := hcov
          have hres := block_step_covered h hks hdvd hu_lt hv_lt huv_eq huA hvB
          exact ⟨hres.1, Or.inl hres.2.1, Or.inl hres.2.2⟩
        · have hno_earlier : ∀ a ∈ A, ∀ b ∈ B,
              a ≤ (t : ℤ) * ((ks + kr : ℕ) : ℤ) → b < (t : ℤ) * ((ks + kr : ℕ) : ℤ) →
              a + b < (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ∨
                ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) < a + b := by
            intro a haA b hbB hale hblt
            obtain ⟨u, hu_lt, ha_lo, ha_hi, huA⟩ := hA_prev a haA hale
            obtain ⟨v, hv_lt, hb_img, hvB⟩ := hB_prev b hbB hblt
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb_img
            obtain ⟨hr0, hrkr⟩ := baseShiftSet_bounds hdvd hr
            have huv_ne : u + v ≠ t := fun heq ↦ hcov ⟨u, v, hu_lt, hv_lt, heq, huA, hvB⟩
            rcases lt_or_gt_of_ne huv_ne with huv_lt | huv_gt
            · left
              have hle_z : ((u : ℤ) + (v : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) ≤
                  (t : ℤ) * ((ks + kr : ℕ) : ℤ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast (show u + v + 1 ≤ t by omega))
                  (by positivity)
              linarith
            · right
              have hle_z : ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) ≤
                  ((u : ℤ) + (v : ℤ)) * ((ks + kr : ℕ) : ℤ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast (show t + 1 ≤ u + v by omega))
                  (by positivity)
              linarith
          by_cases htd1A : (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ∈ A
          · have htd_notA : (t : ℤ) * ((ks + kr : ℕ) : ℤ) ∉ A := by
              intro htdA
              obtain ⟨u, hu_lt, _, hle_uks, _⟩ := hA_prev _ htdA le_rfl
              have hle_z : ((u : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) ≤ (t : ℤ) * ((ks + kr : ℕ) : ℤ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast (show u + 1 ≤ t by omega))
                  (by positivity)
              linarith
            have hres := block_step_startA h hkr ht_pos htd1A htd_notA
            exact ⟨hres.1, Or.inr hres.2.1, Or.inl hres.2.2⟩
          · have hres := block_step_startB h hkr ht_pos ht_lt htd1A hno_earlier
            exact ⟨hres.1, Or.inl hres.2.1, Or.inr hres.2.2⟩
  have hd_dvd_n : ks + kr ∣ n := by
    have hn_pos : 0 < n := by have := (mem_interval.mp (hsub h1)).2; omega
    set t := (n - 1) / (ks + kr)
    have ht_lt : t * (ks + kr) < n := by
      have h1' : t * (ks + kr) ≤ n - 1 := Nat.div_mul_le_self (n - 1) (ks + kr)
      omega
    have hle_n := (hblocks t ht_lt).1
    have hge_n : n ≤ (t + 1) * (ks + kr) := by
      have hrem : (ks + kr) * t + (n - 1) % (ks + kr) = n - 1 := Nat.div_add_mod (n - 1) (ks + kr)
      have hmod := Nat.mod_lt (n - 1) hd_pos
      have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
      nlinarith
    exact ⟨t + 1, by rw [mul_comm]; exact le_antisymm hge_n hle_n⟩
  exact ⟨hdvd, hd_dvd_n, hblocks⟩

/-! ### 4. Exact Expansion/Compression Bijection (`expandEquiv`) -/

/-- The expansion map sends every valid tiling of $[n / (k_s + k_r)]$ with $k_s' \ne 1$ into
$\mathcal{T}(\alpha, [n], (k_s, k_r))$. -/
theorem expandTiling_mem_tilingsWithSegRift {α n ks kr : ℕ}
    (hks : 0 < ks) (hkr : 0 < kr) (hks_dvd_α : ks ∣ α) (hks_dvd_kr : ks ∣ kr)
    (hd_dvd_n : (ks + kr) ∣ n) {p : Finset ℤ × Finset ℤ}
    (hp : p ∈ tilings (α / ks) (interval (n / (ks + kr))))
    (hseg : firstSegSize p.1 (n / (ks + kr)) ≠ 1) :
    expandTiling ks kr p ∈ tilingsWithSegRift α n ks kr := by
  rcases p with ⟨A₀, B₀⟩
  have hd_pos : 0 < ks + kr := by omega
  have hd_eq : ((ks + kr : ℕ) : ℤ) = (ks : ℤ) + (kr : ℤ) := Nat.cast_add ks kr
  obtain ⟨hα₀_pos, hT₀, hcan₀, hA₀card, hA₀sub, h1A₀, hks₀_pos⟩ := mem_tilings_interval_props hp
  have hα_pos : 0 < α := by have := Nat.div_mul_cancel hks_dvd_α; nlinarith
  have hks₀_ge2 : 2 ≤ firstSegSize A₀ (n / (ks + kr)) := by
    change firstSegSize A₀ (n / (ks + kr)) ≠ 1 at hseg; omega
  have h2A₀ : (2 : ℤ) ∈ A₀ := firstSegment_subset A₀ (n / (ks + kr))
    (by rw [firstSegment_eq_interval hA₀sub h1A₀, mem_interval]; omega)
  have hbase := isValidTiling_interval_baseShiftSet hks hks_dvd_kr
  have hEA_mem : ∀ x : ℤ, x ∈ expandA ks kr A₀ ↔
      ∃ m ∈ A₀, ∃ r ∈ interval ks, (m - 1) * ((ks + kr : ℕ) : ℤ) + r = x := by
    intro x
    simp only [expandA, Finset.mem_biUnion, Finset.mem_Icc, mem_interval]
    constructor
    · rintro ⟨m, hm, hlo, hhi⟩
      exact ⟨m, hm, x - (m - 1) * ((ks + kr : ℕ) : ℤ), ⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨m, hm, r, ⟨hr1, hrks⟩, rfl⟩
      exact ⟨m, hm, by linarith, by linarith⟩
  have hEB_mem : ∀ y : ℤ, y ∈ expandB ks kr B₀ ↔
      ∃ b ∈ B₀, ∃ r ∈ baseShiftSet ks kr, b * ((ks + kr : ℕ) : ℤ) + r = y := by
    intro y
    simp only [expandB, Finset.mem_biUnion, Finset.mem_image]
  have hT : IsValidTiling (expandA ks kr A₀) (expandB ks kr B₀) (interval n) := by
    rw [isValidTiling_iff_add_subset_and_injOn]
    refine ⟨?_, ?_⟩
    · ext z
      rw [Finset.mem_add, mem_interval]
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        obtain ⟨m, hm, r₁, hr₁, rfl⟩ := (hEA_mem x).mp hx
        obtain ⟨b, hb, r₂, hr₂, rfl⟩ := (hEB_mem y).mp hy
        have hmb := mem_interval.mp (hT₀.add_mem hm hb)
        have hr12 := mem_interval.mp (hbase.add_mem hr₁ hr₂)
        have hmul_z : ((n / (ks + kr) : ℕ) : ℤ) * ((ks + kr : ℕ) : ℤ) = (n : ℤ) := by
          exact_mod_cast Nat.div_mul_cancel hd_dvd_n
        have hle_z : (m + b - 1) * ((ks + kr : ℕ) : ℤ) ≤
            ((n / (ks + kr) : ℕ) - 1 : ℤ) * ((ks + kr : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hge_z : 0 ≤ (m + b - 1) * ((ks + kr : ℕ) : ℤ) :=
          mul_nonneg (by linarith) (by positivity)
        constructor <;> linarith
      · rintro ⟨hz1, hzn⟩
        set q : ℕ := (z - 1).toNat / (ks + kr)
        set s : ℕ := (z - 1).toNat % (ks + kr)
        have hdiv : q * (ks + kr) + s = (z - 1).toNat := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod (z - 1).toNat (ks + kr)
        have hs_lt : s < ks + kr := Nat.mod_lt _ hd_pos
        have hmul_n : (n / (ks + kr)) * (ks + kr) = n := Nat.div_mul_cancel hd_dvd_n
        have hq_lt : q < n / (ks + kr) :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm, hmul_n]; omega)
        have hq_I : (q : ℤ) + 1 ∈ interval (n / (ks + kr)) :=
          mem_interval.mpr ⟨le_add_of_nonneg_left (Nat.cast_nonneg q), by exact_mod_cast hq_lt⟩
        rw [← hT₀.add_eq] at hq_I
        obtain ⟨m, hm, b, hb, hmb⟩ := Finset.mem_add.mp hq_I
        have hs_I : (s : ℤ) + 1 ∈ interval (ks + kr) := mem_interval.mpr ⟨by omega, by omega⟩
        rw [← hbase.add_eq] at hs_I
        obtain ⟨r₁, hr₁, r₂, hr₂, hr12⟩ := Finset.mem_add.mp hs_I
        have hdiv_z : (q : ℤ) * ((ks + kr : ℕ) : ℤ) + (s : ℤ) = z - 1 := by
          have hcast : ((q * (ks + kr) + s : ℕ) : ℤ) = ((z - 1).toNat : ℤ) := by
            exact_mod_cast hdiv
          rw [Int.toNat_of_nonneg (by omega), Nat.cast_add, Nat.cast_mul] at hcast
          exact hcast
        refine ⟨(m - 1) * ((ks + kr : ℕ) : ℤ) + r₁, (hEA_mem _).mpr ⟨m, hm, r₁, hr₁, rfl⟩,
          b * ((ks + kr : ℕ) : ℤ) + r₂, (hEB_mem _).mpr ⟨b, hb, r₂, hr₂, rfl⟩, ?_⟩
        have h1' : (m - 1) * ((ks + kr : ℕ) : ℤ) + r₁ + (b * ((ks + kr : ℕ) : ℤ) + r₂) =
            (m + b - 1) * ((ks + kr : ℕ) : ℤ) + (r₁ + r₂) := by ring
        rw [h1', hmb, hr12]
        linarith
    · intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ heq
      obtain ⟨m₁, hm₁, r₁, hr₁, rfl⟩ := (hEA_mem x₁).mp hx₁
      obtain ⟨b₁, hb₁, s₁, hs₁, rfl⟩ := (hEB_mem y₁).mp hy₁
      obtain ⟨m₂, hm₂, r₂, hr₂, rfl⟩ := (hEA_mem x₂).mp hx₂
      obtain ⟨b₂, hb₂, s₂, hs₂, rfl⟩ := (hEB_mem y₂).mp hy₂
      have h12_1 := mem_interval.mp (hbase.add_mem hr₁ hs₁)
      have h12_2 := mem_interval.mp (hbase.add_mem hr₂ hs₂)
      have hsum_mb : m₁ + b₁ = m₂ + b₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (m₁ + b₁ + 1) * ((ks + kr : ℕ) : ℤ) ≤ (m₂ + b₂) * ((ks + kr : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) (by positivity)
          linarith
        · have : (m₂ + b₂ + 1) * ((ks + kr : ℕ) : ℤ) ≤ (m₁ + b₁) * ((ks + kr : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) (by positivity)
          linarith
      have hsum_rs : r₁ + s₁ = r₂ + s₂ := by
        have : (m₁ + b₁ - 1) * ((ks + kr : ℕ) : ℤ) = (m₂ + b₂ - 1) * ((ks + kr : ℕ) : ℤ) := by
          rw [hsum_mb]
        linarith
      have hmb_eq := hT₀.add_injOn hm₁ hb₁ hm₂ hb₂ hsum_mb
      have hrs_eq := hbase.add_injOn hr₁ hs₁ hr₂ hs₂ hsum_rs
      exact ⟨by rw [hmb_eq.1, hrs_eq.1], by rw [hmb_eq.2, hrs_eq.2]⟩
  have hcan : IsCanonical (expandB ks kr B₀) := by
    rw [isCanonical_iff]
    refine ⟨(hEB_mem 0).mpr ⟨0, hcan₀.zero_mem, 0, zero_mem_baseShiftSet ks kr, by simp⟩, ?_⟩
    intro y hy
    obtain ⟨b, hb, r, hr, rfl⟩ := (hEB_mem y).mp hy
    have hb0 := hcan₀.nonneg hb
    have hr0 := (baseShiftSet_bounds hks_dvd_kr hr).1
    have : 0 ≤ b * ((ks + kr : ℕ) : ℤ) := mul_nonneg hb0 (by positivity)
    linarith
  have hAcard : (expandA ks kr A₀).card = α := by
    rw [expandA, Finset.card_biUnion (pairwiseDisjoint_expand_Icc A₀ hkr)]
    have hterm : ∀ m ∈ A₀,
        (Finset.Icc ((m - 1) * ((ks + kr : ℕ) : ℤ) + 1)
          ((m - 1) * ((ks + kr : ℕ) : ℤ) + (ks : ℤ))).card = ks := by
      intro m _; rw [Int.card_Icc]; omega
    rw [Finset.sum_const_nat hterm, hA₀card]
    exact Nat.div_mul_cancel hks_dvd_α
  have hmem_T : (expandA ks kr A₀, expandB ks kr B₀) ∈ tilings α (interval n) :=
    (mem_tilings hα_pos).mpr ⟨hT, hcan, hAcard⟩
  have hsubA : expandA ks kr A₀ ⊆ interval n := subset_of_mem_tilings hmem_T
  have h1A : (1 : ℤ) ∈ expandA ks kr A₀ :=
    (hEA_mem 1).mpr ⟨1, h1A₀, 1, one_mem_interval hks, by simp⟩
  have hIcc1_sub : interval ks ⊆ expandA ks kr A₀ := fun x hx ↦
    (hEA_mem x).mpr ⟨1, h1A₀, x, hx, by simp⟩
  have hgap_not : ∀ x : ℤ, (ks : ℤ) + 1 ≤ x → x ≤ ((ks + kr : ℕ) : ℤ) →
      x ∉ expandA ks kr A₀ := by
    intro x hxlo hxhi hx
    obtain ⟨m, hm, r, hr, hmr⟩ := (hEA_mem x).mp hx
    have hm1 : 1 ≤ m := (mem_interval.mp (hA₀sub hm)).1
    have hrI := mem_interval.mp hr
    rcases eq_or_lt_of_le hm1 with rfl | hgt
    · linarith
    · have : ((ks + kr : ℕ) : ℤ) ≤ (m - 1) * ((ks + kr : ℕ) : ℤ) := by
        simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ m - 1 by omega)
          (show (0 : ℤ) ≤ ((ks + kr : ℕ) : ℤ) by positivity)
      linarith
  have hd1_in : ((ks + kr : ℕ) : ℤ) + 1 ∈ expandA ks kr A₀ :=
    (hEA_mem _).mpr ⟨2, h2A₀, 1, one_mem_interval hks, by norm_num⟩
  have hks_eq : firstSegSize (expandA ks kr A₀) n = ks := by
    have hfs : firstSegment (expandA ks kr A₀) n = interval ks := by
      ext x
      rw [mem_firstSegment, mem_interval]
      constructor
      · rintro ⟨hxA, hxlt⟩
        have hxI := mem_interval.mp (hsubA hxA)
        refine ⟨hxI.1, ?_⟩
        by_contra hgt; push Not at hgt
        have hks1_I : (ks : ℤ) + 1 ∈ interval n :=
          mem_interval.mpr ⟨by omega, by have := (mem_interval.mp (hsubA hd1_in)).2; omega⟩
        have hlt := hxlt ((ks : ℤ) + 1)
          (Finset.mem_sdiff.mpr ⟨hks1_I, hgap_not _ le_rfl (by omega)⟩)
        omega
      · rintro ⟨hx1, hxks⟩
        refine ⟨hIcc1_sub (mem_interval.mpr ⟨hx1, hxks⟩), fun y hy ↦ ?_⟩
        obtain ⟨hyI, hyA⟩ := Finset.mem_sdiff.mp hy
        have hy1 := (mem_interval.mp hyI).1
        by_contra hle; push Not at hle
        exact hyA (hIcc1_sub (mem_interval.mpr ⟨hy1, by omega⟩))
    rw [firstSegSize_def, hfs, card_interval]
  have hkr_eq : firstRiftSize (expandA ks kr A₀) n = kr := by
    have hfr : firstRift (expandA ks kr A₀) n = Finset.Icc ((ks : ℤ) + 1) ((ks + kr : ℕ) : ℤ) := by
      ext x
      rw [mem_firstRift, Finset.mem_sdiff, mem_interval, Finset.mem_Icc]
      have hrem_ne : (expandA ks kr A₀ \ firstSegment (expandA ks kr A₀) n).Nonempty := by
        refine ⟨((ks + kr : ℕ) : ℤ) + 1, Finset.mem_sdiff.mpr ⟨hd1_in, ?_⟩⟩
        rw [firstSegment_eq_interval hsubA h1A, hks_eq, mem_interval]
        omega
      constructor
      · rintro ⟨⟨⟨hx1, _⟩, hxA⟩, _, hxlt⟩
        have hx_gt : (ks : ℤ) < x := by
          by_contra hle; push Not at hle
          exact hxA (hIcc1_sub (mem_interval.mpr ⟨hx1, hle⟩))
        have hxd1 : x < ((ks + kr : ℕ) : ℤ) + 1 :=
          hxlt (((ks + kr : ℕ) : ℤ) + 1) (Finset.mem_sdiff.mpr ⟨hd1_in, by
            rw [firstSegment_eq_interval hsubA h1A, hks_eq, mem_interval]; omega⟩)
        omega
      · rintro ⟨hxlo, hxhi⟩
        have hdn : ((ks + kr : ℕ) : ℤ) + 1 ≤ n := (mem_interval.mp (hsubA hd1_in)).2
        refine ⟨⟨⟨by omega, by omega⟩, hgap_not x hxlo hxhi⟩, hrem_ne, fun y hy ↦ ?_⟩
        obtain ⟨hyA, hyfs⟩ := Finset.mem_sdiff.mp hy
        have hyI := mem_interval.mp (hsubA hyA)
        have hy_gt : (ks : ℤ) < y := by
          by_contra hle; push Not at hle
          exact hyfs (by
            rw [firstSegment_eq_interval hsubA h1A, hks_eq, mem_interval]
            exact ⟨hyI.1, hle⟩)
        by_contra hle; push Not at hle
        exact hgap_not y (by omega) (by omega) hyA
    rw [firstRiftSize_def, hfr, Int.card_Icc]
    omega
  exact mem_tilingsWithSegRift.mpr ⟨hmem_T, hks_eq, hkr_eq⟩

/-- Compression is a left inverse to expansion on valid tilings of $[n / (k_s + k_r)]$. -/
lemma compressTiling_expandTiling {α n ks kr : ℕ}
    (hks : 0 < ks) (hkr : 0 < kr) (hks_dvd_kr : ks ∣ kr)
    {p : Finset ℤ × Finset ℤ} (hp : p ∈ tilings (α / ks) (interval (n / (ks + kr)))) :
    compressTiling ks kr (expandTiling ks kr p) = p := by
  rcases p with ⟨A₀, B₀⟩
  have hd_pos : (0 : ℤ) < ((ks + kr : ℕ) : ℤ) := by positivity
  have hd_eq : ((ks + kr : ℕ) : ℤ) = (ks : ℤ) + (kr : ℤ) := Nat.cast_add ks kr
  obtain ⟨_, _, _, _, _, _, _⟩ := mem_tilings_interval_props hp
  refine Prod.ext ?_ ?_
  · ext m
    simp only [compressTiling, expandTiling, compressA, expandA, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ⟨m', hm', hlo, hhi⟩, rfl⟩
      have hdiv : (a - 1) / ((ks + kr : ℕ) : ℤ) = m' - 1 := by
        have : a - 1 = (m' - 1) * ((ks + kr : ℕ) : ℤ) + (a - 1 - (m' - 1) * ((ks + kr : ℕ) : ℤ)) :=
          by ring
        rw [this, Int.mul_add_ediv_right _ _ (ne_of_gt hd_pos),
          Int.ediv_eq_zero_of_lt (by linarith) (by linarith), add_zero]
      have : (a - 1) / ((ks + kr : ℕ) : ℤ) + 1 = m' := by linarith
      rwa [this]
    · intro hm
      refine ⟨(m - 1) * ((ks + kr : ℕ) : ℤ) + 1, ⟨m, hm, le_rfl, by linarith⟩, ?_⟩
      rw [add_sub_cancel_right, Int.mul_ediv_cancel _ (ne_of_gt hd_pos)]
      omega
  · ext b
    simp only [compressTiling, expandTiling, compressB, expandB, Finset.mem_image,
      Finset.mem_biUnion]
    constructor
    · rintro ⟨y, ⟨b', hb', r, hr, rfl⟩, rfl⟩
      obtain ⟨hr0, hrkr⟩ := baseShiftSet_bounds hks_dvd_kr hr
      have hdiv : (b' * ((ks + kr : ℕ) : ℤ) + r) / ((ks + kr : ℕ) : ℤ) = b' := by
        rw [Int.mul_add_ediv_right _ _ (ne_of_gt hd_pos),
          Int.ediv_eq_zero_of_lt hr0 (by omega), add_zero]
      rwa [hdiv]
    · intro hb
      refine ⟨b * ((ks + kr : ℕ) : ℤ) + 0, ⟨b, hb, 0, zero_mem_baseShiftSet ks kr, rfl⟩, ?_⟩
      rw [add_zero, Int.mul_ediv_cancel _ (ne_of_gt hd_pos)]

/-- Compression maps $\mathcal{T}(\alpha, [n], (k_s, k_r))$ into
$\mathcal{T}(\alpha / k_s, [n / (k_s + k_r)])$ with first segment size $\ne 1$, and expansion
recovers the original tiling. -/
theorem compressTiling_spec {α n ks kr : ℕ} (hkr : 0 < kr) {p : Finset ℤ × Finset ℤ}
    (hp : p ∈ tilingsWithSegRift α n ks kr) :
    ks ∣ α ∧ ks ∣ kr ∧ (ks + kr) ∣ n ∧
      compressTiling ks kr p ∈ tilings (α / ks) (interval (n / (ks + kr))) ∧
      firstSegSize (compressTiling ks kr p).1 (n / (ks + kr)) ≠ 1 ∧
      expandTiling ks kr (compressTiling ks kr p) = p := by
  rcases p with ⟨A, B⟩
  obtain ⟨hmem, hks_eq, hkr_eq⟩ := mem_tilingsWithSegRift.mp hp
  change firstSegSize A n = ks at hks_eq
  change firstRiftSize A n = kr at hkr_eq
  obtain ⟨hα, hT, hcan, hAcard, hsub, h1A, hks_pos⟩ := mem_tilings_interval_props hmem
  have hks : 0 < ks := hks_eq ▸ hks_pos
  have hd_pos : 0 < ks + kr := by omega
  have hd_eq : ((ks + kr : ℕ) : ℤ) = (ks : ℤ) + (kr : ℤ) := Nat.cast_add ks kr
  have hkr' : 0 < firstRiftSize A n := hkr_eq ▸ hkr
  have hblk := block_structure_of_mem_tilings hmem hkr'
  rw [hks_eq, hkr_eq] at hblk
  obtain ⟨hks_dvd_kr, hd_dvd_n, hblocks⟩ := hblk
  have hmul_n : (n / (ks + kr)) * (ks + kr) = n := Nat.div_mul_cancel hd_dvd_n
  have hExpA : expandA ks kr (compressA ks kr A) = A := by
    ext x
    simp only [expandA, compressA, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨m, ⟨a, haA, rfl⟩, hxlo, hxhi⟩
      have haI := mem_interval.mp (hsub haA)
      set t : ℕ := (a - 1).toNat / (ks + kr)
      have ht_lt : t * (ks + kr) < n := by
        have h1' : t * (ks + kr) ≤ (a - 1).toNat := Nat.div_mul_le_self (a - 1).toNat (ks + kr)
        omega
      have hdb := nat_div_bounds (x := (a - 1).toNat) hd_pos
      have ha_eq : ((a - 1).toNat : ℤ) = a - 1 := Int.toNat_of_nonneg (by omega)
      have hdiv : (a - 1) / ((ks + kr : ℕ) : ℤ) = (t : ℤ) := by
        rw [← ha_eq]; exact_mod_cast rfl
      have hblockA := (hblocks t ht_lt).2.1
      have ha_in : a ∈ A.filter (fun z ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ≤ z ∧
          z ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ)) :=
        Finset.mem_filter.mpr ⟨haA, by linarith, by linarith⟩
      rcases hblockA with hemp | hIcc
      · rw [hemp] at ha_in; exact absurd ha_in (Finset.notMem_empty _)
      · have hx_in : x ∈ Finset.Icc ((t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1)
            ((t : ℤ) * ((ks + kr : ℕ) : ℤ) + (ks : ℤ)) := by
          rw [Finset.mem_Icc]; rw [hdiv] at hxlo hxhi; constructor <;> linarith
        rw [← hIcc] at hx_in
        exact (Finset.mem_filter.mp hx_in).1
    · intro hxA
      have hxI := mem_interval.mp (hsub hxA)
      set t : ℕ := (x - 1).toNat / (ks + kr)
      have ht_lt : t * (ks + kr) < n := by
        have h1' : t * (ks + kr) ≤ (x - 1).toNat := Nat.div_mul_le_self (x - 1).toNat (ks + kr)
        omega
      have hdb := nat_div_bounds (x := (x - 1).toNat) hd_pos
      have hx_eq : ((x - 1).toNat : ℤ) = x - 1 := Int.toNat_of_nonneg (by omega)
      have hdiv : (x - 1) / ((ks + kr : ℕ) : ℤ) = (t : ℤ) := by
        rw [← hx_eq]; exact_mod_cast rfl
      have hblockA := (hblocks t ht_lt).2.1
      have hx_in : x ∈ A.filter (fun z ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ≤ z ∧
          z ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ)) :=
        Finset.mem_filter.mpr ⟨hxA, by linarith, by linarith⟩
      rcases hblockA with hemp | hIcc
      · rw [hemp] at hx_in; exact absurd hx_in (Finset.notMem_empty _)
      · rw [hIcc, Finset.mem_Icc] at hx_in
        exact ⟨(t : ℤ) + 1, ⟨x, hxA, by rw [hdiv]⟩, by linarith, by linarith⟩
  have hExpB : expandB ks kr (compressB ks kr B) = B := by
    ext y
    simp only [expandB, compressB, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨q, ⟨b, hbB, rfl⟩, r, hr, rfl⟩
      have hbI := mem_Icc_of_mem_snd_tilings_interval hmem hbB
      set t : ℕ := b.toNat / (ks + kr)
      have ht_lt : t * (ks + kr) < n := by
        have h1' : t * (ks + kr) ≤ b.toNat := Nat.div_mul_le_self b.toNat (ks + kr)
        omega
      have hdb := nat_div_bounds (x := b.toNat) hd_pos
      have hb_eq : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hbI.1
      have hdiv : b / ((ks + kr : ℕ) : ℤ) = (t : ℤ) := by
        rw [← hb_eq]; exact_mod_cast rfl
      have hblockB := (hblocks t ht_lt).2.2
      have hb_in : b ∈ B.filter (fun z ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) ≤ z ∧
          z ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) - 1) :=
        Finset.mem_filter.mpr ⟨hbB, by linarith, by linarith⟩
      rcases hblockB with hemp | himg
      · rw [hemp] at hb_in; exact absurd hb_in (Finset.notMem_empty _)
      · have hy_in : (t : ℤ) * ((ks + kr : ℕ) : ℤ) + r ∈
            (baseShiftSet ks kr).image (fun s ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) + s) :=
          Finset.mem_image_of_mem _ hr
        rw [← himg] at hy_in
        rw [hdiv]
        exact (Finset.mem_filter.mp hy_in).1
    · intro hyB
      have hyI := mem_Icc_of_mem_snd_tilings_interval hmem hyB
      set t : ℕ := y.toNat / (ks + kr)
      have ht_lt : t * (ks + kr) < n := by
        have h1' : t * (ks + kr) ≤ y.toNat := Nat.div_mul_le_self y.toNat (ks + kr)
        omega
      have hdb := nat_div_bounds (x := y.toNat) hd_pos
      have hy_eq : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hyI.1
      have hdiv : y / ((ks + kr : ℕ) : ℤ) = (t : ℤ) := by
        rw [← hy_eq]; exact_mod_cast rfl
      have hblockB := (hblocks t ht_lt).2.2
      have hy_in : y ∈ B.filter (fun z ↦ (t : ℤ) * ((ks + kr : ℕ) : ℤ) ≤ z ∧
          z ≤ ((t : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) - 1) :=
        Finset.mem_filter.mpr ⟨hyB, by linarith, by linarith⟩
      rcases hblockB with hemp | himg
      · rw [hemp] at hy_in; exact absurd hy_in (Finset.notMem_empty _)
      · rw [himg, Finset.mem_image] at hy_in
        obtain ⟨r, hr, hr_eq⟩ := hy_in
        exact ⟨(t : ℤ), ⟨y, hyB, hdiv⟩, r, hr, hr_eq⟩
  have hcard_A : A.card = (compressA ks kr A).card * ks := by
    conv_lhs => rw [← hExpA, expandA]
    rw [Finset.card_biUnion (pairwiseDisjoint_expand_Icc (compressA ks kr A) hkr)]
    have hterm : ∀ m ∈ compressA ks kr A,
        (Finset.Icc ((m - 1) * ((ks + kr : ℕ) : ℤ) + 1)
          ((m - 1) * ((ks + kr : ℕ) : ℤ) + (ks : ℤ))).card = ks := by
      intro m _; rw [Int.card_Icc]; omega
    rw [Finset.sum_const_nat hterm]
  have hks_dvd_α : ks ∣ α := ⟨(compressA ks kr A).card, by rw [← hAcard, hcard_A, mul_comm]⟩
  have hA₀_card : (compressA ks kr A).card = α / ks := by
    have h1' : (compressA ks kr A).card * ks = (α / ks) * ks := by
      rw [← hcard_A, hAcard, Nat.div_mul_cancel hks_dvd_α]
    exact Nat.eq_of_mul_eq_mul_right hks h1'
  have hα₀_pos : 0 < α / ks := by have := Nat.div_mul_cancel hks_dvd_α; nlinarith
  have hA₀_sub : compressA ks kr A ⊆ interval (n / (ks + kr)) := by
    intro m hm
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hm
    have haI := mem_interval.mp (hsub haA)
    have hdiv_nonneg : 0 ≤ (a - 1) / ((ks + kr : ℕ) : ℤ) :=
      Int.ediv_nonneg (by omega) (by positivity)
    have hdiv_lt : (a - 1) / ((ks + kr : ℕ) : ℤ) < (n / (ks + kr) : ℕ) := by
      have hmul_z : ((n / (ks + kr) : ℕ) : ℤ) * ((ks + kr : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast hmul_n
      exact Int.ediv_lt_of_lt_mul (by positivity) (by linarith)
    exact mem_interval.mpr ⟨by omega, by omega⟩
  have hT₀ : IsValidTiling (compressA ks kr A) (compressB ks kr B) (interval (n / (ks + kr))) := by
    rw [isValidTiling_iff_add_subset_and_injOn]
    refine ⟨?_, ?_⟩
    · ext u
      rw [Finset.mem_add, mem_interval]
      constructor
      · rintro ⟨m, hm, b, hb, rfl⟩
        have hmA : (m - 1) * ((ks + kr : ℕ) : ℤ) + 1 ∈ A := by
          rw [← hExpA, expandA, Finset.mem_biUnion]
          exact ⟨m, hm, Finset.mem_Icc.mpr ⟨le_rfl, by linarith⟩⟩
        have hbB : b * ((ks + kr : ℕ) : ℤ) ∈ B := by
          rw [← hExpB, expandB, Finset.mem_biUnion]
          exact ⟨b, hb, Finset.mem_image.mpr ⟨0, zero_mem_baseShiftSet ks kr, by ring⟩⟩
        have hmem := mem_interval.mp (hT.add_mem hmA hbB)
        have hmul_z : ((n / (ks + kr) : ℕ) : ℤ) * ((ks + kr : ℕ) : ℤ) = (n : ℤ) := by
          exact_mod_cast hmul_n
        have hlo : 1 ≤ m + b := by nlinarith
        have hhi : m + b ≤ (n / (ks + kr) : ℕ) := by nlinarith
        exact ⟨hlo, hhi⟩
      · rintro ⟨hu1, huhi⟩
        have hmul_z : ((n / (ks + kr) : ℕ) : ℤ) * ((ks + kr : ℕ) : ℤ) = (n : ℤ) := by
          exact_mod_cast hmul_n
        have hxI : (u - 1) * ((ks + kr : ℕ) : ℤ) + 1 ∈ interval n :=
          mem_interval.mpr ⟨by nlinarith, by nlinarith⟩
        rw [← hT.add_eq] at hxI
        obtain ⟨a, haA, b, hbB, hab⟩ := Finset.mem_add.mp hxI
        rw [← hExpA, expandA, Finset.mem_biUnion] at haA
        obtain ⟨m, hm, ha_Icc⟩ := haA
        obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Icc.mp ha_Icc
        rw [← hExpB, expandB, Finset.mem_biUnion] at hbB
        obtain ⟨q, hq, hb_img⟩ := hbB
        obtain ⟨r, hr, hqr⟩ := Finset.mem_image.mp hb_img
        obtain ⟨hr0, hrkr⟩ := baseShiftSet_bounds hks_dvd_kr hr
        have hsum_eq : m + q = u := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (m + q) * ((ks + kr : ℕ) : ℤ) ≤ (u - 1) * ((ks + kr : ℕ) : ℤ) :=
              mul_le_mul_of_nonneg_right (by omega) (by positivity)
            linarith
          · have : u * ((ks + kr : ℕ) : ℤ) ≤ (m + q - 1) * ((ks + kr : ℕ) : ℤ) :=
              mul_le_mul_of_nonneg_right (by omega) (by positivity)
            linarith
        exact ⟨m, hm, q, hq, hsum_eq⟩
    · intro m₁ hm₁ q₁ hq₁ m₂ hm₂ q₂ hq₂ heq
      have hm₁A : (m₁ - 1) * ((ks + kr : ℕ) : ℤ) + 1 ∈ A := by
        rw [← hExpA, expandA, Finset.mem_biUnion]
        exact ⟨m₁, hm₁, Finset.mem_Icc.mpr ⟨le_rfl, by linarith⟩⟩
      have hm₂A : (m₂ - 1) * ((ks + kr : ℕ) : ℤ) + 1 ∈ A := by
        rw [← hExpA, expandA, Finset.mem_biUnion]
        exact ⟨m₂, hm₂, Finset.mem_Icc.mpr ⟨le_rfl, by linarith⟩⟩
      have hq₁B : q₁ * ((ks + kr : ℕ) : ℤ) ∈ B := by
        rw [← hExpB, expandB, Finset.mem_biUnion]
        exact ⟨q₁, hq₁, Finset.mem_image.mpr ⟨0, zero_mem_baseShiftSet ks kr, by ring⟩⟩
      have hq₂B : q₂ * ((ks + kr : ℕ) : ℤ) ∈ B := by
        rw [← hExpB, expandB, Finset.mem_biUnion]
        exact ⟨q₂, hq₂, Finset.mem_image.mpr ⟨0, zero_mem_baseShiftSet ks kr, by ring⟩⟩
      have hpair := hT.add_injOn hm₁A hq₁B hm₂A hq₂B (by nlinarith)
      have hd_ne : ((ks + kr : ℕ) : ℤ) ≠ 0 := by positivity
      have hq_eq : q₁ = q₂ := mul_right_cancel₀ hd_ne hpair.2
      exact ⟨by linarith, hq_eq⟩
  have hcan₀ : IsCanonical (compressB ks kr B) := by
    rw [isCanonical_iff]
    refine ⟨Finset.mem_image.mpr ⟨0, hcan.zero_mem, by simp⟩, ?_⟩
    intro q hq
    obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hq
    exact Int.ediv_nonneg (hcan.nonneg hbB) (by positivity)
  have hmem₀ : compressTiling ks kr (A, B) ∈ tilings (α / ks) (interval (n / (ks + kr))) :=
    (mem_tilings hα₀_pos).mpr ⟨hT₀, hcan₀, hA₀_card⟩
  have hseg_ne1 : firstSegSize (compressA ks kr A) (n / (ks + kr)) ≠ 1 := by
    have h1_in : (1 : ℤ) ∈ compressA ks kr A := Finset.mem_image.mpr ⟨1, h1A, by simp⟩
    have hd1_A : ((ks + kr : ℕ) : ℤ) + 1 ∈ A := by
      have := firstSegSize_add_firstRiftSize_add_one_mem hsub h1A hkr'
      rw [hks_eq, hkr_eq] at this
      rwa [hd_eq]
    have h2_in : (2 : ℤ) ∈ compressA ks kr A := by
      refine Finset.mem_image.mpr ⟨((ks + kr : ℕ) : ℤ) + 1, hd1_A, ?_⟩
      rw [add_sub_cancel_right, Int.ediv_self (by positivity)]
      norm_num
    have h2_fs : (2 : ℤ) ∈ firstSegment (compressA ks kr A) (n / (ks + kr)) := by
      rw [mem_firstSegment]
      refine ⟨h2_in, fun y hy ↦ ?_⟩
      obtain ⟨hyI, hyA⟩ := Finset.mem_sdiff.mp hy
      have hy1 := (mem_interval.mp hyI).1
      by_contra hle; push Not at hle
      have : y = 1 ∨ y = 2 := by omega
      rcases this with rfl | rfl
      · exact hyA h1_in
      · exact hyA h2_in
    have h1_fs : (1 : ℤ) ∈ firstSegment (compressA ks kr A) (n / (ks + kr)) := by
      rw [firstSegment_eq_interval hA₀_sub h1_in, mem_interval]
      exact ⟨le_rfl, by have := firstSegSize_pos (n := n / (ks + kr)) h1_in; omega⟩
    have hcard_ge : 2 ≤ (firstSegment (compressA ks kr A) (n / (ks + kr))).card := by
      have hsub2 : ({1, 2} : Finset ℤ) ⊆ firstSegment (compressA ks kr A) (n / (ks + kr)) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h1_fs
        · exact h2_fs
      have h2c : ({1, 2} : Finset ℤ).card = 2 := by decide
      exact h2c ▸ Finset.card_le_card hsub2
    rw [firstSegSize_def]
    omega
  exact ⟨hks_dvd_α, hks_dvd_kr, hd_dvd_n, hmem₀, hseg_ne1, Prod.ext hExpA hExpB⟩

/-- Exact bijection between
$\mathcal{T}(\alpha / k_s, [n / (k_s + k_r)]) \setminus
\mathcal{T}(\alpha / k_s, [n / (k_s + k_r)], (1, \cdot))$ and
$\mathcal{T}(\alpha, [n], (k_s, k_r))$ when $k_s > 0$, $k_r > 0$, $k_s \mid \alpha$,
$k_s \mid k_r$, and $(k_s + k_r) \mid n$. -/
noncomputable def expandEquiv {α n ks kr : ℕ}
    (hks : 0 < ks) (hkr : 0 < kr) (hks_dvd_α : ks ∣ α) (hks_dvd_kr : ks ∣ kr)
    (hd_dvd_n : (ks + kr) ∣ n) :
    {p // p ∈ tilings (α / ks) (interval (n / (ks + kr))) \
        tilingsWithSeg (α / ks) (n / (ks + kr)) 1} ≃
      {p // p ∈ tilingsWithSegRift α n ks kr} where
  toFun x := ⟨expandTiling ks kr x.1, by
    obtain ⟨hxT, hxNot⟩ := Finset.mem_sdiff.mp x.2
    have hne1 : firstSegSize x.1.1 (n / (ks + kr)) ≠ 1 := fun heq ↦
      hxNot (mem_tilingsWithSeg.mpr ⟨hxT, heq⟩)
    exact expandTiling_mem_tilingsWithSegRift hks hkr hks_dvd_α hks_dvd_kr hd_dvd_n hxT hne1⟩
  invFun y := ⟨compressTiling ks kr y.1, by
    have hspec := compressTiling_spec hkr y.2
    exact Finset.mem_sdiff.mpr ⟨hspec.2.2.2.1, fun h1 ↦
      hspec.2.2.2.2.1 (mem_tilingsWithSeg.mp h1).2⟩⟩
  left_inv x := Subtype.ext (compressTiling_expandTiling hks hkr hks_dvd_kr
    (Finset.mem_sdiff.mp x.2).1)
  right_inv y := Subtype.ext (compressTiling_spec hkr y.2).2.2.2.2.2

/-- Cardinality identity for $\mathcal{T}(\alpha, [n], (k_s, k_r))$ when $k_s > 0$, $k_r > 0$,
$k_s \mid \alpha$, $k_s \mid k_r$, and $(k_s + k_r) \mid n$. -/
theorem card_tilingsWithSegRift_of_pos {α n ks kr : ℕ}
    (hks : 0 < ks) (hkr : 0 < kr) (hks_dvd_α : ks ∣ α) (hks_dvd_kr : ks ∣ kr)
    (hd_dvd_n : (ks + kr) ∣ n) :
    (tilingsWithSegRift α n ks kr).card =
      (tilings (α / ks) (interval (n / (ks + kr)))).card -
        (tilingsWithSeg (α / ks) (n / (ks + kr)) 1).card := by
  have hcard :
      (tilings (α / ks) (interval (n / (ks + kr))) \
          tilingsWithSeg (α / ks) (n / (ks + kr)) 1).card =
        (tilingsWithSegRift α n ks kr).card := by
    simpa using Fintype.card_congr (expandEquiv hks hkr hks_dvd_α hks_dvd_kr hd_dvd_n)
  rw [← hcard, Finset.card_sdiff,
    Finset.inter_eq_left.mpr fun p hp ↦ (mem_tilingsWithSeg.mp hp).1]

end Papers.arxiv_2303_06717
