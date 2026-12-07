module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Stern, "On the Number of Distinct
   Tilings of Finite Subsets of $\mathbb{Z}^{d}$ With Tiles of Fixed Size", arXiv:2303.06717,
   https://arxiv.org/abs/2303.06717v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06717.Defs

import Mathlib.Data.Finset.Card

/-!
# Segments, Rifts, and Refined Tiling Sets

Formalization of segments $s_i$, rifts $r_i$, first segment/rift lengths $k_s, k_r$, maximal
contiguous interval characterizations, and refined tiling sets $\mathcal{T}(\alpha, [n], (k_s,
\cdot))$ and $\mathcal{T}(\alpha, [n], (k_s, k_r))$ from Section 2 (`main.tex:166–186`) of Jesse
Stern, *On the Number of Distinct Tilings of Finite Subsets of $\mathbb{Z}^{d}$ With Tiles of
Fixed Size* (`arXiv:2303.06717`).

## Main declarations

- `firstSegment`, `firstSegSize`, `firstRift`, `firstRiftSize`: first segment $s_1$, first rift
  $r_1$, and their cardinalities $k_s, k_r$.
- `segment`, `rift`: 1-indexed recursive segments $s_i$ and rifts $r_i$.
- `segment_is_maximal_Icc`, `rift_is_maximal_Icc`: every nonempty segment and rift is a maximal
  contiguous interval in $A$ or $[n] \setminus A$.
- `tilingsWithSeg`, `tilingsWithSegRift`: $\mathcal{T}(\alpha, [n], (k_s, \cdot))$ and
  $\mathcal{T}(\alpha, [n], (k_s, k_r))$.

## Source correspondence

Compiled `main.tex` (`arXiv:2303.06717`):
- Unlabeled Definition (L166–186): `firstSegment`, `firstSegSize`, `firstRift`, `firstRiftSize`,
  `segment`, `rift`, `tilingsWithSeg`, `tilingsWithSegRift`.

## Formalization Notes

In `main.tex:178`, the printed recursive formula for $r_{(i,j)}$ uses
$A \setminus \bigcup_{k=1}^{i-1} s_k$ instead of $A \setminus \bigcup_{k=1}^{i} s_k$; `rift`
formalizes the intended gap between $s_i$ and $s_{i+1}$ matching the example at `main.tex:183`
(see `Errata.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2303_06717

/-! ### 1. First Segment and First Rift -/

/-- The first segment $s_1$ of $A$ in $[n]$: all elements of $A$ strictly less than every element
of $[n] \setminus A$. -/
def firstSegment (A : Finset ℤ) (n : ℕ) : Finset ℤ :=
  A.filter fun x ↦ ∀ y ∈ interval n \ A, x < y

lemma firstSegment_def (A : Finset ℤ) (n : ℕ) :
    firstSegment A n = A.filter fun x ↦ ∀ y ∈ interval n \ A, x < y := by
  unfold firstSegment; rfl

@[simp]
lemma mem_firstSegment {A : Finset ℤ} {n : ℕ} {x : ℤ} :
    x ∈ firstSegment A n ↔ x ∈ A ∧ ∀ y ∈ interval n \ A, x < y := by
  simp [firstSegment]

lemma firstSegment_subset (A : Finset ℤ) (n : ℕ) : firstSegment A n ⊆ A :=
  Finset.filter_subset _ _

/-- The size $k_s = |s_1|$ of the first segment of $A$ in $[n]$. -/
def firstSegSize (A : Finset ℤ) (n : ℕ) : ℕ := (firstSegment A n).card

lemma firstSegSize_def (A : Finset ℤ) (n : ℕ) :
    firstSegSize A n = (firstSegment A n).card := by
  unfold firstSegSize; rfl

/-- The first rift $r_1$ of $A$ in $[n]$: all elements of $[n] \setminus A$ strictly before
$A \setminus s_1$ (empty when $A = s_1$). -/
def firstRift (A : Finset ℤ) (n : ℕ) : Finset ℤ :=
  (interval n \ A).filter fun x ↦ (A \ firstSegment A n).Nonempty ∧
    ∀ y ∈ A \ firstSegment A n, x < y

lemma firstRift_def (A : Finset ℤ) (n : ℕ) :
    firstRift A n =
      (interval n \ A).filter fun x ↦ (A \ firstSegment A n).Nonempty ∧
        ∀ y ∈ A \ firstSegment A n, x < y := by
  unfold firstRift; rfl

@[simp]
lemma mem_firstRift {A : Finset ℤ} {n : ℕ} {x : ℤ} :
    x ∈ firstRift A n ↔
      x ∈ interval n \ A ∧ (A \ firstSegment A n).Nonempty ∧
        ∀ y ∈ A \ firstSegment A n, x < y := by
  simp [firstRift]

lemma firstRift_subset (A : Finset ℤ) (n : ℕ) : firstRift A n ⊆ interval n \ A :=
  Finset.filter_subset _ _

/-- The size $k_r = |r_1|$ of the first rift of $A$ in $[n]$. -/
def firstRiftSize (A : Finset ℤ) (n : ℕ) : ℕ := (firstRift A n).card

lemma firstRiftSize_def (A : Finset ℤ) (n : ℕ) :
    firstRiftSize A n = (firstRift A n).card := by
  unfold firstRiftSize; rfl

/-- When $1 \in A \subseteq [n]$, the first segment is $[1, k_s]$. -/
theorem firstSegment_eq_interval {A : Finset ℤ} {n : ℕ}
    (hsub : A ⊆ interval n) (h1 : (1 : ℤ) ∈ A) :
    firstSegment A n = interval (firstSegSize A n) := by
  have h1s : (1 : ℤ) ∈ firstSegment A n := by
    rw [mem_firstSegment]
    refine ⟨h1, fun y hy ↦ ?_⟩
    obtain ⟨hyI, hyA⟩ := Finset.mem_sdiff.mp hy
    have hge : 1 ≤ y := (mem_interval.mp hyI).1
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact absurd h1 hyA
    · exact hlt
  have hdown : ∀ x ∈ firstSegment A n, ∀ z : ℤ, 1 ≤ z → z ≤ x → z ∈ firstSegment A n := by
    intro x hx z hz1 hzx
    obtain ⟨hxA, hxlt⟩ := mem_firstSegment.mp hx
    have hxI := mem_interval.mp (hsub hxA)
    have hzI : z ∈ interval n := mem_interval.mpr ⟨hz1, le_trans hzx hxI.2⟩
    have hzA : z ∈ A := by
      by_contra hzA
      have := hxlt z (Finset.mem_sdiff.mpr ⟨hzI, hzA⟩)
      omega
    exact mem_firstSegment.mpr ⟨hzA, fun y hy ↦ lt_of_le_of_lt hzx (hxlt y hy)⟩
  set M := (firstSegment A n).max' ⟨1, h1s⟩
  have hM_mem : M ∈ firstSegment A n := Finset.max'_mem _ ⟨1, h1s⟩
  have hM_ge : 1 ≤ M := Finset.le_max' _ 1 h1s
  have heq : firstSegment A n = Finset.Icc 1 M := by
    ext z
    rw [Finset.mem_Icc]
    constructor
    · intro hz
      exact ⟨(mem_interval.mp (hsub (firstSegment_subset A n hz))).1,
        Finset.le_max' _ z hz⟩
    · rintro ⟨hz1, hzM⟩
      exact hdown M hM_mem z hz1 hzM
  have hcard : firstSegSize A n = M.toNat := by
    rw [firstSegSize, heq, Int.card_Icc]
    omega
  rw [heq, interval_def, hcard]
  congr 1
  omega

/-- When $1 \in A$, we have $k_s \ge 1$. -/
lemma firstSegSize_pos {A : Finset ℤ} {n : ℕ} (h1 : (1 : ℤ) ∈ A) :
    0 < firstSegSize A n := by
  have h1s : (1 : ℤ) ∈ firstSegment A n := by
    rw [mem_firstSegment]
    refine ⟨h1, fun y hy ↦ ?_⟩
    obtain ⟨hyI, hyA⟩ := Finset.mem_sdiff.mp hy
    have hge : 1 ≤ y := (mem_interval.mp hyI).1
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact absurd h1 hyA
    · exact hlt
  exact Finset.card_pos.mpr ⟨1, h1s⟩

/-- When $1 \in A \subseteq [n]$ and $k_s < n$, the element $k_s + 1$ is not in $A$. -/
lemma firstSegSize_add_one_notMem {A : Finset ℤ} {n : ℕ}
    (hsub : A ⊆ interval n) (h1 : (1 : ℤ) ∈ A) (hlt : firstSegSize A n < n) :
    (firstSegSize A n : ℤ) + 1 ∉ A := by
  intro hmem
  have hne : (interval n \ A).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have heqA : A = interval n := Finset.Subset.antisymm hsub hemp
    have hfs : firstSegment A n = A := by
      ext x
      simp [heqA]
    have hcard : firstSegSize A n = n := by
      rw [firstSegSize, hfs, heqA, card_interval]
    omega
  set y₀ := (interval n \ A).min' hne
  obtain ⟨hy₀I, hy₀A⟩ := Finset.mem_sdiff.mp (Finset.min'_mem _ hne)
  change y₀ ∈ interval n at hy₀I
  change y₀ ∉ A at hy₀A
  have hy₀_ge : (firstSegSize A n : ℤ) + 1 ≤ y₀ := by
    by_contra hlt'
    push Not at hlt'
    have hy₀1 : 1 ≤ y₀ := (mem_interval.mp hy₀I).1
    have hy₀s : y₀ ∈ firstSegment A n := by
      rw [firstSegment_eq_interval hsub h1, mem_interval]
      omega
    exact hy₀A (firstSegment_subset A n hy₀s)
  have hy₀_gt : (firstSegSize A n : ℤ) + 1 < y₀ := by
    rcases eq_or_lt_of_le hy₀_ge with heq | hgt
    · rw [← heq] at hy₀A
      exact absurd hmem hy₀A
    · exact hgt
  have hmem_fs : (firstSegSize A n : ℤ) + 1 ∈ firstSegment A n := by
    rw [mem_firstSegment]
    exact ⟨hmem, fun y hy ↦ lt_of_lt_of_le hy₀_gt (Finset.min'_le _ _ hy)⟩
  rw [firstSegment_eq_interval hsub h1, mem_interval] at hmem_fs
  omega

/-- When $1 \in A \subseteq [n]$, the first rift is $[k_s + 1, k_s + k_r]$
(empty when $k_r = 0$). -/
theorem firstRift_eq_Icc {A : Finset ℤ} {n : ℕ}
    (hsub : A ⊆ interval n) (h1 : (1 : ℤ) ∈ A) :
    firstRift A n =
      Finset.Icc ((firstSegSize A n : ℤ) + 1)
        ((firstSegSize A n : ℤ) + (firstRiftSize A n : ℤ)) := by
  by_cases hrem : (A \ firstSegment A n).Nonempty
  · set a₂ := (A \ firstSegment A n).min' hrem
    obtain ⟨ha₂A, ha₂fs⟩ := Finset.mem_sdiff.mp (Finset.min'_mem _ hrem)
    change a₂ ∈ A at ha₂A
    change a₂ ∉ firstSegment A n at ha₂fs
    have ha₂I := mem_interval.mp (hsub ha₂A)
    have hks_lt_a₂ : (firstSegSize A n : ℤ) < a₂ := by
      by_contra hle
      push Not at hle
      exact ha₂fs (by rw [firstSegment_eq_interval hsub h1, mem_interval]; exact ⟨ha₂I.1, hle⟩)
    have hks_lt_n : firstSegSize A n < n := by omega
    have hnot : (firstSegSize A n : ℤ) + 1 ∉ A := firstSegSize_add_one_notMem hsub h1 hks_lt_n
    have ha₂_ge : (firstSegSize A n : ℤ) + 2 ≤ a₂ := by
      by_contra hlt'
      push Not at hlt'
      have : a₂ = (firstSegSize A n : ℤ) + 1 := by omega
      exact hnot (this ▸ ha₂A)
    have hrift : firstRift A n = Finset.Icc ((firstSegSize A n : ℤ) + 1) (a₂ - 1) := by
      ext x
      rw [mem_firstRift, Finset.mem_sdiff, mem_interval, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hx1, hxn⟩, hxA⟩, _, hxlt⟩
        have hx_gt : (firstSegSize A n : ℤ) < x := by
          by_contra hle
          push Not at hle
          have hmem_fs : x ∈ firstSegment A n :=
            (firstSegment_eq_interval hsub h1).symm ▸ mem_interval.mpr ⟨hx1, hle⟩
          exact hxA (firstSegment_subset A n hmem_fs)
        have hxa₂ : x < a₂ := hxlt a₂ (Finset.min'_mem _ hrem)
        omega
      · rintro ⟨hxlo, hxhi⟩
        have hxA : x ∉ A := by
          intro hxA
          have hxfs : x ∉ firstSegment A n := by
            rw [firstSegment_eq_interval hsub h1, mem_interval]
            omega
          have hle := Finset.min'_le _ x (Finset.mem_sdiff.mpr ⟨hxA, hxfs⟩)
          omega
        refine ⟨⟨⟨by omega, by omega⟩, hxA⟩, hrem, fun y hy ↦ ?_⟩
        have hle := Finset.min'_le _ y hy
        omega
    have hcard : (firstRiftSize A n : ℤ) = a₂ - 1 - (firstSegSize A n : ℤ) := by
      rw [firstRiftSize, hrift, Int.card_Icc]
      omega
    rw [hrift]
    congr 1
    omega
  · have hfr : firstRift A n = ∅ := by
      ext x
      simp only [mem_firstRift, Finset.notMem_empty, iff_false]
      rintro ⟨_, hne, _⟩
      exact hrem hne
    have hcard : firstRiftSize A n = 0 := by rw [firstRiftSize, hfr, Finset.card_empty]
    rw [hfr, hcard, Nat.cast_zero, add_zero]
    symm
    exact Finset.Icc_eq_empty (by omega)

/-- When $1 \in A \subseteq [n]$, $k_r = 0$ iff $A = [k_s]$ (i.e. $k_s = |A|$). -/
theorem firstRiftSize_eq_zero_iff {A : Finset ℤ} {n : ℕ}
    (hsub : A ⊆ interval n) (h1 : (1 : ℤ) ∈ A) :
    firstRiftSize A n = 0 ↔ firstSegSize A n = A.card := by
  constructor
  · intro hkr
    have hfr : firstRift A n = ∅ := Finset.card_eq_zero.mp hkr
    have hrem : A \ firstSegment A n = ∅ := by
      by_contra hne
      have hnon : (A \ firstSegment A n).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      set a₂ := (A \ firstSegment A n).min' hnon
      obtain ⟨ha₂A, ha₂fs⟩ := Finset.mem_sdiff.mp (Finset.min'_mem _ hnon)
      change a₂ ∈ A at ha₂A
      change a₂ ∉ firstSegment A n at ha₂fs
      have ha₂I := mem_interval.mp (hsub ha₂A)
      have hks_lt_a₂ : (firstSegSize A n : ℤ) < a₂ := by
        by_contra hle
        push Not at hle
        exact ha₂fs (by rw [firstSegment_eq_interval hsub h1, mem_interval]; exact ⟨ha₂I.1, hle⟩)
      have hks_lt_n : firstSegSize A n < n := by omega
      have hnot := firstSegSize_add_one_notMem hsub h1 hks_lt_n
      have hx_mem : (firstSegSize A n : ℤ) + 1 ∈ firstRift A n := by
        rw [mem_firstRift]
        refine ⟨Finset.mem_sdiff.mpr ⟨mem_interval.mpr ⟨by omega, by omega⟩, hnot⟩, hnon, ?_⟩
        intro y hy
        have hle := Finset.min'_le _ y hy
        have hy_ne : y ≠ (firstSegSize A n : ℤ) + 1 := fun heq ↦
          hnot (heq ▸ (Finset.mem_sdiff.mp hy).1)
        omega
      rw [hfr] at hx_mem
      exact Finset.notMem_empty _ hx_mem
    have heq : firstSegment A n = A :=
      Finset.Subset.antisymm (firstSegment_subset A n) (Finset.sdiff_eq_empty_iff_subset.mp hrem)
    rw [firstSegSize, heq]
  · intro hks
    have heq : firstSegment A n = A :=
      Finset.eq_of_subset_of_card_le (firstSegment_subset A n) hks.ge
    have hfr : firstRift A n = ∅ := by
      ext x
      simp [mem_firstRift, heq]
    rw [firstRiftSize, hfr, Finset.card_empty]

/-- When $1 \in A \subseteq [n]$ and $k_r > 0$, we have $k_s + k_r + 1 \in A$. -/
lemma firstSegSize_add_firstRiftSize_add_one_mem {A : Finset ℤ} {n : ℕ}
    (hsub : A ⊆ interval n) (h1 : (1 : ℤ) ∈ A) (hkr : 0 < firstRiftSize A n) :
    (firstSegSize A n : ℤ) + (firstRiftSize A n : ℤ) + 1 ∈ A := by
  have hfr_ne : (firstRift A n).Nonempty := Finset.card_pos.mp hkr
  obtain ⟨x₀, hx₀⟩ := hfr_ne
  obtain ⟨_, hrem, _⟩ := mem_firstRift.mp hx₀
  set a₂ := (A \ firstSegment A n).min' hrem
  obtain ⟨ha₂A, ha₂fs⟩ := Finset.mem_sdiff.mp (Finset.min'_mem _ hrem)
  have hmax : (firstRift A n).max' ⟨x₀, hx₀⟩ =
      (firstSegSize A n : ℤ) + (firstRiftSize A n : ℤ) := by
    have heq := firstRift_eq_Icc hsub h1
    apply le_antisymm
    · set m := (firstRift A n).max' ⟨x₀, hx₀⟩
      have hm : m ∈ firstRift A n := Finset.max'_mem _ ⟨x₀, hx₀⟩
      rw [heq, Finset.mem_Icc] at hm
      exact hm.2
    · apply Finset.le_max'
      rw [heq, Finset.mem_Icc]
      omega
  have hlt : (firstSegSize A n : ℤ) + (firstRiftSize A n : ℤ) < a₂ := by
    have hmem := Finset.max'_mem _ ⟨x₀, hx₀⟩
    rw [hmax] at hmem
    exact (mem_firstRift.mp hmem).2.2 a₂ (Finset.min'_mem _ hrem)
  have hle : a₂ ≤ (firstSegSize A n : ℤ) + (firstRiftSize A n : ℤ) + 1 := by
    by_contra hgt
    push Not at hgt
    set z := (firstSegSize A n : ℤ) + (firstRiftSize A n : ℤ) + 1
    have ha₂I := mem_interval.mp (hsub ha₂A)
    have hzI : z ∈ interval n := mem_interval.mpr ⟨by omega, by omega⟩
    have hzA : z ∉ A := by
      intro hzA
      have hzfs : z ∉ firstSegment A n := by
        rw [firstSegment_eq_interval hsub h1, mem_interval]
        omega
      have := Finset.min'_le _ z (Finset.mem_sdiff.mpr ⟨hzA, hzfs⟩)
      omega
    have hzfr : z ∈ firstRift A n := by
      rw [mem_firstRift]
      refine ⟨Finset.mem_sdiff.mpr ⟨hzI, hzA⟩, hrem, fun y hy ↦ ?_⟩
      have := Finset.min'_le _ y hy
      omega
    rw [firstRift_eq_Icc hsub h1, Finset.mem_Icc] at hzfr
    omega
  have ha₂_eq : a₂ = (firstSegSize A n : ℤ) + (firstRiftSize A n : ℤ) + 1 := by omega
  rwa [← ha₂_eq]

/-! ### 2. Recursive Segments $s_i$ and Rifts $r_i$ -/

/-- Auxiliary recursion computing the $i$-th pair `(segment i, rift i)` (1-indexed, `(∅, ∅)` at
`0`). -/
private def segRiftPair (A : Finset ℤ) (n : ℕ) : ℕ → Finset ℤ × Finset ℤ
  | 0 => (∅, ∅)
  | 1 => (firstSegment A n, firstRift A n)
  | i + 2 =>
    let prev := segRiftPair A n (i + 1)
    let s :=
      if hr : prev.2.Nonempty then
        let M := prev.2.max' hr
        let remGap := (interval n \ A).filter (fun y ↦ M < y)
        A.filter (fun x ↦ M < x ∧ ∀ y ∈ remGap, x < y)
      else ∅
    let r :=
      if hs : s.Nonempty then
        let M' := s.max' hs
        let remA := A.filter (fun y ↦ M' < y)
        (interval n \ A).filter (fun x ↦ M' < x ∧ remA.Nonempty ∧ ∀ y ∈ remA, x < y)
      else ∅
    (s, r)

/-- The $i$-th segment $s_i$ of $A$ in $[n]$ (1-indexed; empty for $i = 0$ or beyond the last
segment). -/
def segment (A : Finset ℤ) (n i : ℕ) : Finset ℤ := (segRiftPair A n i).1

/-- The $i$-th rift $r_i$ of $A$ in $[n]$ (1-indexed; empty for $i = 0$ or when there is no
subsequent segment). -/
def rift (A : Finset ℤ) (n i : ℕ) : Finset ℤ := (segRiftPair A n i).2

@[simp]
lemma segment_zero (A : Finset ℤ) (n : ℕ) : segment A n 0 = ∅ := by
  unfold segment segRiftPair; rfl

@[simp]
lemma rift_zero (A : Finset ℤ) (n : ℕ) : rift A n 0 = ∅ := by
  unfold rift segRiftPair; rfl

@[simp]
lemma segment_one (A : Finset ℤ) (n : ℕ) : segment A n 1 = firstSegment A n := by
  unfold segment segRiftPair; rfl

@[simp]
lemma rift_one (A : Finset ℤ) (n : ℕ) : rift A n 1 = firstRift A n := by
  unfold rift segRiftPair; rfl

lemma segment_succ_succ (A : Finset ℤ) (n i : ℕ) :
    segment A n (i + 2) =
      if hr : (rift A n (i + 1)).Nonempty then
        let M := (rift A n (i + 1)).max' hr
        A.filter (fun x ↦ M < x ∧ ∀ y ∈ (interval n \ A).filter (fun y ↦ M < y), x < y)
      else ∅ := by
  dsimp only [segment, rift]
  rw [segRiftPair]
  rfl

lemma rift_succ_succ (A : Finset ℤ) (n i : ℕ) :
    rift A n (i + 2) =
      if hs : (segment A n (i + 2)).Nonempty then
        let M' := (segment A n (i + 2)).max' hs
        let remA := A.filter (fun y ↦ M' < y)
        (interval n \ A).filter (fun x ↦ M' < x ∧ remA.Nonempty ∧ ∀ y ∈ remA, x < y)
      else ∅ := by
  conv_lhs => unfold rift; rw [segRiftPair]
  dsimp only [segment]
  rfl

lemma segment_subset (A : Finset ℤ) (n i : ℕ) : segment A n i ⊆ A := by
  match i with
  | 0 => simp
  | 1 => exact firstSegment_subset A n
  | i + 2 =>
    rw [segment_succ_succ]
    split_ifs
    · exact Finset.filter_subset _ _
    · exact Finset.empty_subset _

lemma rift_subset (A : Finset ℤ) (n i : ℕ) : rift A n i ⊆ interval n \ A := by
  match i with
  | 0 => simp
  | 1 => exact firstRift_subset A n
  | i + 2 =>
    rw [rift_succ_succ]
    split_ifs
    · exact Finset.filter_subset _ _
    · exact Finset.empty_subset _

/-- The integer immediately following the maximum element of any nonempty rift belongs to $A$. -/
theorem rift_max_add_one_mem {A : Finset ℤ} {n i : ℕ} (hsub : A ⊆ interval n)
    (h1 : (1 : ℤ) ∈ A) (hr : (rift A n i).Nonempty) :
    (rift A n i).max' hr + 1 ∈ A := by
  match i with
  | 0 => simp at hr
  | 1 =>
    have hkr : 0 < firstRiftSize A n := Finset.card_pos.mpr hr
    have heq : (rift A n 1).max' hr = (firstSegSize A n : ℤ) + (firstRiftSize A n : ℤ) := by
      have hIcc := firstRift_eq_Icc hsub h1
      apply le_antisymm
      · set m := (rift A n 1).max' hr
        have hm : m ∈ firstRift A n := by
          rw [← rift_one]
          exact Finset.max'_mem _ hr
        rw [hIcc, Finset.mem_Icc] at hm
        exact hm.2
      · apply Finset.le_max'
        rw [rift_one, hIcc, Finset.mem_Icc]
        omega
    rw [heq]
    exact firstSegSize_add_firstRiftSize_add_one_mem hsub h1 hkr
  | i + 2 =>
    set M := (rift A n (i + 2)).max' hr
    have hM_mem : M ∈ rift A n (i + 2) := Finset.max'_mem _ hr
    rw [rift_succ_succ] at hM_mem
    split_ifs at hM_mem with hs
    · obtain ⟨hM_gap, hM'_lt, hremA, hM_lt⟩ := Finset.mem_filter.mp hM_mem
      set a_next := (A.filter (fun y ↦ (segment A n (i + 2)).max' hs < y)).min' hremA
      have ha_mem : a_next ∈ A.filter (fun y ↦ (segment A n (i + 2)).max' hs < y) :=
        Finset.min'_mem _ hremA
      have haA : a_next ∈ A := (Finset.mem_filter.mp ha_mem).1
      have hM_lt_a : M < a_next := hM_lt a_next ha_mem
      by_contra hnotA
      have haI := mem_interval.mp (hsub haA)
      have hMI := mem_interval.mp (Finset.mem_sdiff.mp hM_gap).1
      have hM1_gap : M + 1 ∈ interval n \ A :=
        Finset.mem_sdiff.mpr ⟨mem_interval.mpr ⟨by omega, by omega⟩, hnotA⟩
      have hM1_mem : M + 1 ∈ rift A n (i + 2) := by
        rw [rift_succ_succ, dite_eq_left hs, Finset.mem_filter]
        refine ⟨hM1_gap, by omega, hremA, fun y hy ↦ ?_⟩
        have hle := Finset.min'_le _ y hy
        have hne : y ≠ M + 1 := fun heq ↦ hnotA (heq ▸ (Finset.mem_filter.mp hy).1)
        omega
      have := Finset.le_max' _ (M + 1) hM1_mem
      omega
    · exact absurd hM_mem (Finset.notMem_empty _)

/-- Every nonempty segment $s_i$ ($i \ge 1$) of $A \subseteq [n]$ with $1 \in A$ is a maximal
contiguous interval $[a, b] \subseteq A$ with $a - 1 \notin A$ and $b + 1 \notin A$. -/
theorem segment_is_maximal_Icc {A : Finset ℤ} {n i : ℕ} (hsub : A ⊆ interval n)
    (h1 : (1 : ℤ) ∈ A) (hne : (segment A n i).Nonempty) :
    ∃ lo hi : ℤ, lo ≤ hi ∧ segment A n i = Finset.Icc lo hi ∧
      lo - 1 ∉ A ∧ hi + 1 ∉ A := by
  match i with
  | 0 => simp at hne
  | 1 =>
    refine ⟨1, firstSegSize A n, ?_, ?_, ?_, ?_⟩
    · have := firstSegSize_pos (n := n) h1; omega
    · rw [segment_one, firstSegment_eq_interval hsub h1, interval_def]
    · intro h0
      have := (mem_interval.mp (hsub h0)).1
      omega
    · intro hnext
      by_cases hlt : firstSegSize A n < n
      · exact firstSegSize_add_one_notMem hsub h1 hlt hnext
      · have := (mem_interval.mp (hsub hnext)).2
        omega
  | i + 2 =>
    have hne' := hne
    rw [segment_succ_succ] at hne'
    split_ifs at hne' with hr
    · set M := (rift A n (i + 1)).max' hr
      have hM_gap : M ∈ interval n \ A := rift_subset A n (i + 1) (Finset.max'_mem _ hr)
      have hMA : M ∉ A := (Finset.mem_sdiff.mp hM_gap).2
      have hM1A : M + 1 ∈ A := rift_max_add_one_mem hsub h1 hr
      have hM1_seg : M + 1 ∈ segment A n (i + 2) := by
        rw [segment_succ_succ, dite_eq_left hr, Finset.mem_filter]
        refine ⟨hM1A, by omega, fun y hy ↦ ?_⟩
        obtain ⟨hy_gap, hMy⟩ := Finset.mem_filter.mp hy
        have hne : y ≠ M + 1 := fun heq ↦ (Finset.mem_sdiff.mp hy_gap).2 (heq ▸ hM1A)
        omega
      set hi := (segment A n (i + 2)).max' hne
      have hhi_mem : hi ∈ segment A n (i + 2) := Finset.max'_mem _ hne
      have hhi_ge : M + 1 ≤ hi := Finset.le_max' _ (M + 1) hM1_seg
      have hhi_filter : hi ∈ A ∧ M < hi ∧
          ∀ y ∈ (interval n \ A).filter (fun y ↦ M < y), hi < y := by
        rw [segment_succ_succ, dite_eq_left hr, Finset.mem_filter] at hhi_mem
        exact hhi_mem
      refine ⟨M + 1, hi, hhi_ge, ?_, by simpa using hMA, ?_⟩
      · ext z
        rw [segment_succ_succ, dite_eq_left hr, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hzA, hMz, hz_lt⟩
          have hz_le : z ≤ hi := by
            apply Finset.le_max'
            rw [segment_succ_succ, dite_eq_left hr, Finset.mem_filter]
            exact ⟨hzA, hMz, hz_lt⟩
          omega
        · rintro ⟨hzlo, hzhi⟩
          have hhiI := mem_interval.mp (hsub hhi_filter.1)
          have hMI := mem_interval.mp (Finset.mem_sdiff.mp hM_gap).1
          have hzI : z ∈ interval n := mem_interval.mpr ⟨by omega, by omega⟩
          have hzA : z ∈ A := by
            by_contra hzA
            have hlt := hhi_filter.2.2 z (Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hzI, hzA⟩, by omega⟩)
            omega
          refine ⟨hzA, by omega, fun y hy ↦ lt_of_le_of_lt hzhi (hhi_filter.2.2 y hy)⟩
      · intro hhi1A
        have hhi1_seg : hi + 1 ∈ segment A n (i + 2) := by
          rw [segment_succ_succ, dite_eq_left hr, Finset.mem_filter]
          refine ⟨hhi1A, by omega, fun y hy ↦ ?_⟩
          have hlt := hhi_filter.2.2 y hy
          have hyA : y ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2
          have hne : y ≠ hi + 1 := fun heq ↦ hyA (heq ▸ hhi1A)
          omega
        have := Finset.le_max' _ (hi + 1) hhi1_seg
        omega
    · exact absurd hne' Finset.not_nonempty_empty

/-- Every nonempty rift $r_i$ ($i \ge 1$) of $A \subseteq [n]$ with $1 \in A$ is a maximal
contiguous interval $[a, b] \subseteq [n] \setminus A$ bounded by $a - 1 \in A$ and
$b + 1 \in A$. -/
theorem rift_is_maximal_Icc {A : Finset ℤ} {n i : ℕ} (hsub : A ⊆ interval n)
    (h1 : (1 : ℤ) ∈ A) (hr : (rift A n i).Nonempty) :
    ∃ lo hi : ℤ, lo ≤ hi ∧ rift A n i = Finset.Icc lo hi ∧
      lo - 1 ∈ A ∧ hi + 1 ∈ A := by
  match i with
  | 0 => simp at hr
  | 1 =>
    have hkr : 0 < firstRiftSize A n := Finset.card_pos.mpr hr
    have hks : 0 < firstSegSize A n := firstSegSize_pos (n := n) h1
    refine ⟨(firstSegSize A n : ℤ) + 1, (firstSegSize A n : ℤ) + (firstRiftSize A n : ℤ),
      by omega, firstRift_eq_Icc hsub h1, ?_, ?_⟩
    · have hmem : (firstSegSize A n : ℤ) ∈ firstSegment A n := by
        rw [firstSegment_eq_interval hsub h1, mem_interval]
        omega
      simpa using firstSegment_subset A n hmem
    · exact firstSegSize_add_firstRiftSize_add_one_mem hsub h1 hkr
  | i + 2 =>
    have hr' := hr
    rw [rift_succ_succ] at hr'
    split_ifs at hr' with hs
    · set M' := (segment A n (i + 2)).max' hs
      have hM'A : M' ∈ A := segment_subset A n (i + 2) (Finset.max'_mem _ hs)
      obtain ⟨slo, shi, _, hseg_eq, _, hshi1⟩ := segment_is_maximal_Icc hsub h1 hs
      have hM'_eq : M' = shi := by
        apply le_antisymm
        · have hm : M' ∈ segment A n (i + 2) := Finset.max'_mem _ hs
          rw [hseg_eq, Finset.mem_Icc] at hm
          exact hm.2
        · apply Finset.le_max'
          rw [hseg_eq, Finset.mem_Icc]
          have hne_Icc : (Finset.Icc slo shi).Nonempty := hseg_eq ▸ hs
          exact ⟨(Finset.nonempty_Icc.mp hne_Icc), le_rfl⟩
      have hM'1_notA : M' + 1 ∉ A := hM'_eq ▸ hshi1
      set hi := (rift A n (i + 2)).max' hr
      have hhi_mem : hi ∈ rift A n (i + 2) := Finset.max'_mem _ hr
      have hhi_filter : hi ∈ interval n \ A ∧ M' < hi ∧
          (A.filter (fun y ↦ M' < y)).Nonempty ∧
          ∀ y ∈ A.filter (fun y ↦ M' < y), hi < y := by
        rw [rift_succ_succ, dite_eq_left hs, Finset.mem_filter] at hhi_mem
        exact hhi_mem
      have hhi1A : hi + 1 ∈ A := rift_max_add_one_mem hsub h1 hr
      refine ⟨M' + 1, hi, by omega, ?_, by simpa using hM'A, hhi1A⟩
      ext z
      rw [rift_succ_succ, dite_eq_left hs, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hz_gap, hM'z, hrem, hz_lt⟩
        have hz_le : z ≤ hi := by
          apply Finset.le_max'
          rw [rift_succ_succ, dite_eq_left hs, Finset.mem_filter]
          exact ⟨hz_gap, hM'z, hrem, hz_lt⟩
        omega
      · rintro ⟨hzlo, hzhi⟩
        have hM'I := mem_interval.mp (hsub hM'A)
        have hhiI := mem_interval.mp (Finset.mem_sdiff.mp hhi_filter.1).1
        have hzI : z ∈ interval n := mem_interval.mpr ⟨by omega, by omega⟩
        have hzA : z ∉ A := by
          intro hzA
          have hlt := hhi_filter.2.2.2 z (Finset.mem_filter.mpr ⟨hzA, by omega⟩)
          omega
        refine ⟨Finset.mem_sdiff.mpr ⟨hzI, hzA⟩, by omega, hhi_filter.2.2.1,
          fun y hy ↦ lt_of_le_of_lt hzhi (hhi_filter.2.2.2 y hy)⟩
    · exact absurd hr' Finset.not_nonempty_empty

/-! ### 3. Refined Tiling Sets -/

/-- The set $\mathcal{T}(\alpha, [n], (k_s, \cdot))$ of canonical tilings of $[n]$ with
$|A| = \alpha$ and first segment size $|s_1| = k_s$. -/
noncomputable def tilingsWithSeg (α n ks : ℕ) : Finset (Finset ℤ × Finset ℤ) :=
  (tilings α (interval n)).filter fun p ↦ firstSegSize p.1 n = ks

lemma tilingsWithSeg_def (α n ks : ℕ) :
    tilingsWithSeg α n ks =
      (tilings α (interval n)).filter fun p ↦ firstSegSize p.1 n = ks := by
  unfold tilingsWithSeg; rfl

@[simp]
lemma mem_tilingsWithSeg {α n ks : ℕ} {p : Finset ℤ × Finset ℤ} :
    p ∈ tilingsWithSeg α n ks ↔ p ∈ tilings α (interval n) ∧ firstSegSize p.1 n = ks := by
  simp [tilingsWithSeg]

/-- The set $\mathcal{T}(\alpha, [n], (k_s, k_r))$ of canonical tilings of $[n]$ with
$|A| = \alpha$, $|s_1| = k_s$, and $|r_1| = k_r$. -/
noncomputable def tilingsWithSegRift (α n ks kr : ℕ) : Finset (Finset ℤ × Finset ℤ) :=
  (tilings α (interval n)).filter fun p ↦ firstSegSize p.1 n = ks ∧ firstRiftSize p.1 n = kr

lemma tilingsWithSegRift_def (α n ks kr : ℕ) :
    tilingsWithSegRift α n ks kr =
      (tilings α (interval n)).filter fun p ↦
        firstSegSize p.1 n = ks ∧ firstRiftSize p.1 n = kr := by
  unfold tilingsWithSegRift; rfl

@[simp]
lemma mem_tilingsWithSegRift {α n ks kr : ℕ} {p : Finset ℤ × Finset ℤ} :
    p ∈ tilingsWithSegRift α n ks kr ↔
      p ∈ tilings α (interval n) ∧ firstSegSize p.1 n = ks ∧ firstRiftSize p.1 n = kr := by
  simp [tilingsWithSegRift]

end Papers.arxiv_2303_06717
