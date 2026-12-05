module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, William Lochet, Saket
   Saurabh, Jie Xue, "Minimum-Membership Geometric Set Cover, Revisited", arXiv:2305.03985,
   https://arxiv.org/abs/2305.03985. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Minimum-Membership and Minimum-Ply Geometric Set Cover

This module defines the fundamental geometric objects, set-cover objectives, fractional set covers,
fat-object classes, and `Cslib.Algorithms.Lean.TimeM` execution helpers for the formalization of
Bandyapadhyay, Lochet, Saurabh, and Xue, *"Minimum-Membership Geometric Set Cover, Revisited"*
(`arXiv:2305.03985`).

## Main definitions

* `Papers.arxiv_2305_03985.Point`: points in `ℝ^d`, realized as `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2305_03985.IsSetCover`, `Papers.arxiv_2305_03985.pointMemb`,
  `Papers.arxiv_2305_03985.memb`, `Papers.arxiv_2305_03985.mmgscOpt`: generalized
  minimum-membership geometric set cover (Definition 1.1, `main.tex:140-143`).
* `Papers.arxiv_2305_03985.minSetCoverSize`, `Papers.arxiv_2305_03985.IsMinSetCover`:
  standard minimum-size geometric set cover.
* `Papers.arxiv_2305_03985.IsFracSetCover`, `Papers.arxiv_2305_03985.fracMemb`:
  fractional set covers and fractional membership (`main.tex:243-244`).
* `Papers.arxiv_2305_03985.ply`, `Papers.arxiv_2305_03985.mpgscOpt`:
  minimum-ply geometric set cover (`main.tex:100, 160, 850-888`).
* `Papers.arxiv_2305_03985.UnitSquare`, `Papers.arxiv_2305_03985.AxisSquare`,
  `Papers.arxiv_2305_03985.Disk`, `Papers.arxiv_2305_03985.Halfplane`:
  concrete `SetLike` geometric carriers in `ℝ^2`.
* `Papers.arxiv_2305_03985.IsFatObjectClass`: similarly sized fat objects in `ℝ^d`
  (`main.tex:877`).
* `Papers.arxiv_2305_03985.timeMap`, `Papers.arxiv_2305_03985.timeFilter`,
  `Papers.arxiv_2305_03985.timeFoldl`, `Papers.arxiv_2305_03985.timeSortByKey`:
  step-counted `TimeM ℕ` primitives built on `Cslib.Algorithms.Lean.TimeM`.
-/

public section

namespace Papers.arxiv_2305_03985

open Cslib.Algorithms.Lean

/-! ### Points in Euclidean space -/

/-- A point in `ℝ^d`, represented canonically via `EuclideanSpace ℝ (Fin d)`. -/
abbrev Point (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Construct a point `(x, y)` in `ℝ^2`. -/
@[expose] noncomputable def mkPt2 (x y : ℝ) : Point 2 :=
  WithLp.toLp 2 ![x, y]

@[simp] theorem mkPt2_zero (x y : ℝ) : mkPt2 x y 0 = x := rfl

@[simp] theorem mkPt2_one (x y : ℝ) : mkPt2 x y 1 = y := rfl

theorem pt2_ext {p q : Point 2} (hx : p 0 = q 0) (hy : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

theorem mkPt2_eta (p : Point 2) : mkPt2 (p 0) (p 1) = p :=
  pt2_ext rfl rfl

/-! ### Generalized MMGSC, Minimum-Size Set Cover, Fractional Set Cover, and MPGSC -/

section SetCoverDefs

variable {d : ℕ} {α : Type*} [SetLike α (Point d)]

/-- A finite collection `Z` of geometric ranges covers a finite point set `S`. -/
@[expose] def IsSetCover (S : Finset (Point d)) (Z : Finset α) : Prop :=
  ∀ p ∈ S, ∃ r ∈ Z, p ∈ r

theorem isSetCover_empty_left (Z : Finset α) : IsSetCover (∅ : Finset (Point d)) Z := by
  intro p hp
  exact (Finset.notMem_empty p hp).elim

theorem IsSetCover.mono_left {S₁ S₂ : Finset (Point d)} {Z : Finset α}
    (h : IsSetCover S₂ Z) (hsub : S₁ ⊆ S₂) : IsSetCover S₁ Z :=
  fun p hp ↦ h p (hsub hp)

theorem IsSetCover.mono_right {S : Finset (Point d)} {Z₁ Z₂ : Finset α}
    (h : IsSetCover S Z₁) (hsub : Z₁ ⊆ Z₂) : IsSetCover S Z₂ := by
  intro p hp
  obtain ⟨r, hr, hpr⟩ := h p hp
  exact ⟨r, hsub hr, hpr⟩

theorem isSetCover_union {S₁ S₂ : Finset (Point d)} {Z₁ Z₂ : Finset α} [DecidableEq α]
    (h₁ : IsSetCover S₁ Z₁) (h₂ : IsSetCover S₂ Z₂) :
    IsSetCover (S₁ ∪ S₂) (Z₁ ∪ Z₂) := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp₁ | hp₂
  · obtain ⟨r, hr, hpr⟩ := h₁ p hp₁
    exact ⟨r, Finset.mem_union_left _ hr, hpr⟩
  · obtain ⟨r, hr, hpr⟩ := h₂ p hp₂
    exact ⟨r, Finset.mem_union_right _ hr, hpr⟩

/-- The membership (coverage multiplicity) of a single point `p` with respect to `Z`. -/
noncomputable def pointMemb (p : Point d) (Z : Finset α) : ℕ := by
  classical exact (Z.filter fun r ↦ p ∈ r).card

theorem pointMemb_eq_card_filter (p : Point d) (Z : Finset α) [DecidablePred (fun r : α ↦ p ∈ r)] :
    pointMemb p Z = (Z.filter fun r ↦ p ∈ r).card := by
  classical
  unfold pointMemb
  congr 1
  ext r
  simp

theorem pointMemb_le_card (p : Point d) (Z : Finset α) : pointMemb p Z ≤ Z.card := by
  classical
  rw [pointMemb_eq_card_filter]
  exact Finset.card_filter_le _ _

@[simp] theorem pointMemb_empty (p : Point d) : pointMemb p (∅ : Finset α) = 0 := by
  classical
  rw [pointMemb_eq_card_filter]
  simp

theorem pointMemb_mono {p : Point d} {Z₁ Z₂ : Finset α} (h : Z₁ ⊆ Z₂) :
    pointMemb p Z₁ ≤ pointMemb p Z₂ := by
  classical
  rw [pointMemb_eq_card_filter, pointMemb_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem pointMemb_union_le [DecidableEq α] (p : Point d) (Z₁ Z₂ : Finset α) :
    pointMemb p (Z₁ ∪ Z₂) ≤ pointMemb p Z₁ + pointMemb p Z₂ := by
  classical
  rw [pointMemb_eq_card_filter, pointMemb_eq_card_filter, pointMemb_eq_card_filter,
    Finset.filter_union]
  exact Finset.card_union_le _ _

theorem pointMemb_biUnion_le {ι : Type*} [DecidableEq α] (p : Point d)
    (I : Finset ι) (f : ι → Finset α) :
    pointMemb p (I.biUnion f) ≤ ∑ i ∈ I, pointMemb p (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (pointMemb_union_le p (f a) (s.biUnion f)).trans (Nat.add_le_add_left ih _)

theorem pointMemb_eq_zero_iff (p : Point d) (Z : Finset α) :
    pointMemb p Z = 0 ↔ ∀ r ∈ Z, p ∉ r := by
  classical
  rw [pointMemb_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- The membership `memb(S', Z) = max_{p' ∈ S'} |{r ∈ Z : p' ∈ r}|` (`0` when `S' = ∅`). -/
noncomputable def memb (S' : Finset (Point d)) (Z : Finset α) : ℕ :=
  S'.sup (fun p' ↦ pointMemb p' Z)

@[simp] theorem memb_empty_left (Z : Finset α) : memb (∅ : Finset (Point d)) Z = 0 := by
  simp [memb]

@[simp] theorem memb_empty_right (S' : Finset (Point d)) : memb S' (∅ : Finset α) = 0 := by
  simp [memb]

theorem pointMemb_le_memb {S' : Finset (Point d)} {Z : Finset α} {p' : Point d} (hp : p' ∈ S') :
    pointMemb p' Z ≤ memb S' Z :=
  Finset.le_sup (f := fun p ↦ pointMemb p Z) hp

theorem memb_eq_sup (S' : Finset (Point d)) (Z : Finset α) :
    memb S' Z = S'.sup (fun p' ↦ pointMemb p' Z) := by
  rfl

theorem exists_mem_pointMemb_eq_memb {S' : Finset (Point d)} {Z : Finset α} (hne : S'.Nonempty) :
    ∃ p' ∈ S', pointMemb p' Z = memb S' Z := by
  obtain ⟨p', hp', heq⟩ := Finset.exists_mem_eq_sup' hne (fun p' ↦ pointMemb p' Z)
  refine ⟨p', hp', ?_⟩
  rw [memb, ← Finset.sup'_eq_sup hne]
  exact heq.symm

theorem memb_le_iff {S' : Finset (Point d)} {Z : Finset α} {k : ℕ} :
    memb S' Z ≤ k ↔ ∀ p' ∈ S', pointMemb p' Z ≤ k :=
  Finset.sup_le_iff

theorem memb_le_card (S' : Finset (Point d)) (Z : Finset α) : memb S' Z ≤ Z.card :=
  memb_le_iff.mpr fun _ _ ↦ pointMemb_le_card _ Z

theorem memb_mono_left {S₁' S₂' : Finset (Point d)} {Z : Finset α} (h : S₁' ⊆ S₂') :
    memb S₁' Z ≤ memb S₂' Z :=
  Finset.sup_mono h

theorem memb_mono_right {S' : Finset (Point d)} {Z₁ Z₂ : Finset α} (h : Z₁ ⊆ Z₂) :
    memb S' Z₁ ≤ memb S' Z₂ :=
  memb_le_iff.mpr fun _ hp' ↦ (pointMemb_mono h).trans (pointMemb_le_memb hp')

theorem memb_union_le [DecidableEq α] (S' : Finset (Point d)) (Z₁ Z₂ : Finset α) :
    memb S' (Z₁ ∪ Z₂) ≤ memb S' Z₁ + memb S' Z₂ :=
  memb_le_iff.mpr fun p' hp' ↦
    (pointMemb_union_le p' Z₁ Z₂).trans
      (Nat.add_le_add (pointMemb_le_memb hp') (pointMemb_le_memb hp'))

theorem memb_biUnion_le {ι : Type*} [DecidableEq α] (S' : Finset (Point d))
    (I : Finset ι) (f : ι → Finset α) :
    memb S' (I.biUnion f) ≤ ∑ i ∈ I, memb S' (f i) :=
  memb_le_iff.mpr fun p' hp' ↦
    (pointMemb_biUnion_le p' I f).trans (Finset.sum_le_sum fun _ _ ↦ pointMemb_le_memb hp')

theorem memb_eq_zero_iff (S' : Finset (Point d)) (Z : Finset α) :
    memb S' Z = 0 ↔ ∀ p' ∈ S', ∀ r ∈ Z, p' ∉ r := by
  rw [← Nat.le_zero, memb_le_iff]
  simp only [Nat.le_zero, pointMemb_eq_zero_iff]

/-- Optimum value `opt(S, S', R)` of the generalized MMGSC instance `(S, S', R)`
(Definition 1.1, `main.tex:140-143`). Returns `0` if `(S, R)` has no set cover. -/
noncomputable def mmgscOpt (S S' : Finset (Point d)) (R : Finset α) : ℕ :=
  sInf { m : ℕ | ∃ Z ⊆ R, IsSetCover S Z ∧ memb S' Z = m }

theorem mmgscOpt_le {S S' : Finset (Point d)} {R Z : Finset α}
    (hsub : Z ⊆ R) (hcov : IsSetCover S Z) :
    mmgscOpt S S' R ≤ memb S' Z :=
  Nat.sInf_le ⟨Z, hsub, hcov, rfl⟩

theorem exists_mmgscOpt {S S' : Finset (Point d)} {R : Finset α}
    (hcov : IsSetCover S R) :
    ∃ Z ⊆ R, IsSetCover S Z ∧ memb S' Z = mmgscOpt S S' R := by
  have hne : { m : ℕ | ∃ Z ⊆ R, IsSetCover S Z ∧ memb S' Z = m }.Nonempty :=
    ⟨memb S' R, R, Finset.Subset.rfl, hcov, rfl⟩
  exact Nat.sInf_mem hne

theorem mmgscOpt_le_card {S S' : Finset (Point d)} {R : Finset α} (hcov : IsSetCover S R) :
    mmgscOpt S S' R ≤ R.card :=
  (mmgscOpt_le Finset.Subset.rfl hcov).trans (memb_le_card S' R)

theorem mmgscOpt_mono_points {S₁ S₂ S' : Finset (Point d)} {R : Finset α}
    (hS : S₁ ⊆ S₂) (hcov : IsSetCover S₂ R) :
    mmgscOpt S₁ S' R ≤ mmgscOpt S₂ S' R := by
  obtain ⟨Z, hZR, hZcov, hZmemb⟩ := exists_mmgscOpt (S' := S') hcov
  rw [← hZmemb]
  exact mmgscOpt_le hZR (hZcov.mono_left hS)

theorem mmgscOpt_antitone_ranges {S S' : Finset (Point d)} {R₁ R₂ : Finset α}
    (hR : R₁ ⊆ R₂) (hcov : IsSetCover S R₁) :
    mmgscOpt S S' R₂ ≤ mmgscOpt S S' R₁ := by
  obtain ⟨Z, hZR, hZcov, hZmemb⟩ := exists_mmgscOpt (S' := S') hcov
  rw [← hZmemb]
  exact mmgscOpt_le (hZR.trans hR) hZcov

/-- Minimum size `π(S, R)` of a set cover of `S` using ranges from `R` (`main.tex:321`). -/
noncomputable def minSetCoverSize (S : Finset (Point d)) (R : Finset α) : ℕ :=
  sInf { m : ℕ | ∃ Z ⊆ R, IsSetCover S Z ∧ Z.card = m }

/-- `Z` is a minimum-size set cover of `S` inside `R`. -/
@[expose] def IsMinSetCover (S : Finset (Point d)) (R Z : Finset α) : Prop :=
  Z ⊆ R ∧ IsSetCover S Z ∧ ∀ Z' ⊆ R, IsSetCover S Z' → Z.card ≤ Z'.card

theorem minSetCoverSize_le {S : Finset (Point d)} {R Z : Finset α}
    (hsub : Z ⊆ R) (hcov : IsSetCover S Z) :
    minSetCoverSize S R ≤ Z.card :=
  Nat.sInf_le ⟨Z, hsub, hcov, rfl⟩

theorem exists_minSetCover {S : Finset (Point d)} {R : Finset α} (hcov : IsSetCover S R) :
    ∃ Z, IsMinSetCover S R Z ∧ Z.card = minSetCoverSize S R := by
  have hne : { m : ℕ | ∃ Z ⊆ R, IsSetCover S Z ∧ Z.card = m }.Nonempty :=
    ⟨R.card, R, Finset.Subset.rfl, hcov, rfl⟩
  obtain ⟨Z, hZR, hZcov, hZcard⟩ := Nat.sInf_mem hne
  refine ⟨Z, ⟨hZR, hZcov, fun Z' hZ'R hZ'cov ↦ ?_⟩, hZcard⟩
  rw [hZcard]
  exact minSetCoverSize_le hZ'R hZ'cov

theorem IsMinSetCover.card_eq_minSetCoverSize {S : Finset (Point d)} {R Z : Finset α}
    (h : IsMinSetCover S R Z) : Z.card = minSetCoverSize S R := by
  apply le_antisymm
  · obtain ⟨Z', hZ', hcard⟩ := exists_minSetCover (h.2.1.mono_right h.1)
    rw [← hcard]
    exact h.2.2 Z' hZ'.1 hZ'.2.1
  · exact minSetCoverSize_le h.1 h.2.1

@[simp] theorem minSetCoverSize_empty_left (R : Finset α) :
    minSetCoverSize (∅ : Finset (Point d)) R = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact minSetCoverSize_le (Finset.empty_subset R) (isSetCover_empty_left ∅)

theorem minSetCoverSize_mono_left {S₁ S₂ : Finset (Point d)} {R : Finset α}
    (hS : S₁ ⊆ S₂) (hcov : IsSetCover S₂ R) :
    minSetCoverSize S₁ R ≤ minSetCoverSize S₂ R := by
  obtain ⟨Z, hZ, hcard⟩ := exists_minSetCover hcov
  rw [← hcard]
  exact minSetCoverSize_le hZ.1 (hZ.2.1.mono_left hS)

/-- The fractional membership of a single point `p` with respect to `(R, x)`. -/
noncomputable def fracPointMemb (p : Point d) (R : Finset α) (x : α → ℝ) : ℝ := by
  classical exact ∑ r ∈ R with p ∈ r, x r

theorem fracPointMemb_eq_sum (p : Point d) (R : Finset α) (x : α → ℝ)
    [DecidablePred (fun r : α ↦ p ∈ r)] :
    fracPointMemb p R x = ∑ r ∈ R with p ∈ r, x r := by
  classical
  unfold fracPointMemb
  congr 1
  ext r
  simp

theorem fracPointMemb_nonneg {p : Point d} {R : Finset α} {x : α → ℝ}
    (hx : ∀ r ∈ R, 0 ≤ x r) : 0 ≤ fracPointMemb p R x := by
  classical
  rw [fracPointMemb_eq_sum]
  exact Finset.sum_nonneg fun r hr ↦ hx r (Finset.mem_filter.mp hr).1

/-- A fractional set cover of `S` using ranges from `R` (`main.tex:243`). -/
@[expose] def IsFracSetCover (S : Finset (Point d)) (R : Finset α) (x : α → ℝ) : Prop :=
  (∀ r ∈ R, 0 ≤ x r ∧ x r ≤ 1) ∧
  ∀ p ∈ S, (1 : ℝ) ≤ fracPointMemb p R x

/-- Nonnegative fractional covering weights (without requiring `x r ≤ 1`). -/
@[expose] def IsNonnegFracCover (S : Finset (Point d)) (R : Finset α) (x : α → ℝ) : Prop :=
  (∀ r ∈ R, 0 ≤ x r) ∧
  ∀ p ∈ S, (1 : ℝ) ≤ fracPointMemb p R x

theorem IsFracSetCover.toNonneg {S : Finset (Point d)} {R : Finset α} {x : α → ℝ}
    (h : IsFracSetCover S R x) : IsNonnegFracCover S R x :=
  ⟨fun r hr ↦ (h.1 r hr).1, h.2⟩

theorem IsNonnegFracCover.clamp_le_one {S : Finset (Point d)} {R : Finset α} {x : α → ℝ}
    (h : IsNonnegFracCover S R x) :
    IsFracSetCover S R (fun r ↦ min (x r) 1) := by
  classical
  refine ⟨fun r hr ↦ ⟨le_min (h.1 r hr) zero_le_one, min_le_right _ _⟩, fun p hp ↦ ?_⟩
  rw [fracPointMemb_eq_sum]
  by_cases hgt : ∃ r ∈ R.filter (fun r ↦ p ∈ r), 1 ≤ x r
  · obtain ⟨r₀, hr₀, hx₀⟩ := hgt
    have hnonneg : ∀ r ∈ R.filter (fun r ↦ p ∈ r), (0 : ℝ) ≤ min (x r) 1 := fun r hr ↦
      le_min (h.1 r (Finset.mem_filter.mp hr).1) zero_le_one
    have hle := Finset.single_le_sum hnonneg hr₀
    rwa [min_eq_right hx₀] at hle
  · push Not at hgt
    have heq : ∑ r ∈ R with p ∈ r, min (x r) 1 = ∑ r ∈ R with p ∈ r, x r :=
      Finset.sum_congr rfl fun r hr ↦ min_eq_left (hgt r hr).le
    rw [heq, ← fracPointMemb_eq_sum]
    exact h.2 p hp

/-- Fractional membership `memb(S', {x_r}_{r ∈ R}) = max_{p' ∈ S'} ∑_{r ∈ R, p' ∈ r} x_r`
(`0` if `S' = ∅`) (`main.tex:244`). -/
noncomputable def fracMemb (S' : Finset (Point d)) (R : Finset α) (x : α → ℝ) : ℝ :=
  if h : S'.Nonempty then S'.sup' h (fun p' ↦ fracPointMemb p' R x) else 0

@[simp] theorem fracMemb_empty_left (R : Finset α) (x : α → ℝ) :
    fracMemb (∅ : Finset (Point d)) R x = 0 := by
  simp [fracMemb]

theorem fracPointMemb_le_fracMemb {S' : Finset (Point d)} {R : Finset α} {x : α → ℝ}
    {p' : Point d} (hp : p' ∈ S') :
    fracPointMemb p' R x ≤ fracMemb S' R x := by
  have hne : S'.Nonempty := ⟨p', hp⟩
  simp only [fracMemb, hne, ↓reduceDIte]
  exact Finset.le_sup' (f := fun p ↦ fracPointMemb p R x) hp

theorem fracMemb_eq_sup' {S' : Finset (Point d)} (hne : S'.Nonempty) (R : Finset α)
    (x : α → ℝ) :
    fracMemb S' R x = S'.sup' hne (fun p' ↦ fracPointMemb p' R x) := by
  simp only [fracMemb, hne, ↓reduceDIte]

theorem fracMemb_le_iff {S' : Finset (Point d)} {R : Finset α} {x : α → ℝ} {y : ℝ}
    (hy : 0 ≤ y) :
    fracMemb S' R x ≤ y ↔ ∀ p' ∈ S', fracPointMemb p' R x ≤ y := by
  by_cases hne : S'.Nonempty
  · simp only [fracMemb, hne, ↓reduceDIte, Finset.sup'_le_iff]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, fracMemb_empty_left]
    simp [hy]

theorem fracMemb_nonneg {S' : Finset (Point d)} {R : Finset α} {x : α → ℝ}
    (hx : ∀ r ∈ R, 0 ≤ x r) : 0 ≤ fracMemb S' R x := by
  by_cases hne : S'.Nonempty
  · obtain ⟨p', hp'⟩ := hne
    exact (fracPointMemb_nonneg hx).trans (fracPointMemb_le_fracMemb hp')
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, fracMemb_empty_left]

/-- The ply of a finite family `Z` of geometric objects: maximum number of objects in `Z`
sharing a common point (`main.tex:100, 160`). -/
noncomputable def ply (Z : Finset α) : ℕ :=
  sSup { k : ℕ | ∃ p : Point d, pointMemb p Z = k }

theorem ply_bddAbove (Z : Finset α) :
    BddAbove { k : ℕ | ∃ p : Point d, pointMemb p Z = k } :=
  ⟨Z.card, by rintro k ⟨p, rfl⟩; exact pointMemb_le_card p Z⟩

theorem pointMemb_le_ply (p : Point d) (Z : Finset α) : pointMemb p Z ≤ ply Z :=
  le_csSup (ply_bddAbove Z) ⟨p, rfl⟩

theorem ply_le_iff {Z : Finset α} {k : ℕ} : ply Z ≤ k ↔ ∀ p : Point d, pointMemb p Z ≤ k := by
  constructor
  · intro h p
    exact (pointMemb_le_ply p Z).trans h
  · intro h
    refine csSup_le ⟨pointMemb (0 : Point d) Z, 0, rfl⟩ ?_
    rintro m ⟨p, rfl⟩
    exact h p

theorem ply_le_card (Z : Finset α) : ply Z ≤ Z.card :=
  ply_le_iff.mpr fun p ↦ pointMemb_le_card p Z

@[simp] theorem ply_empty : ply (∅ : Finset α) = 0 :=
  Nat.eq_zero_of_le_zero (ply_le_card ∅)

theorem ply_mono {Z₁ Z₂ : Finset α} (h : Z₁ ⊆ Z₂) : ply Z₁ ≤ ply Z₂ :=
  ply_le_iff.mpr fun p ↦ (pointMemb_mono h).trans (pointMemb_le_ply p Z₂)

theorem exists_point_pointMemb_eq_ply (Z : Finset α) :
    ∃ p : Point d, pointMemb p Z = ply Z := by
  have hne : { k : ℕ | ∃ p : Point d, pointMemb p Z = k }.Nonempty :=
    ⟨pointMemb 0 Z, 0, rfl⟩
  exact Nat.sSup_mem hne (ply_bddAbove Z)

theorem ply_eq_sSup_commonInter (Z : Finset α) :
    ply Z = sSup { k : ℕ | ∃ T ⊆ Z, T.card = k ∧ (⋂ r ∈ T, (r : Set (Point d))).Nonempty } := by
  classical
  have hbdd : BddAbove { k : ℕ | ∃ T ⊆ Z, T.card = k ∧
      (⋂ r ∈ T, (r : Set (Point d))).Nonempty } := by
    refine ⟨Z.card, ?_⟩
    rintro k ⟨T, hTZ, rfl, _⟩
    exact Finset.card_le_card hTZ
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_point_pointMemb_eq_ply Z
    rw [← hp, pointMemb_eq_card_filter]
    refine le_csSup hbdd ⟨Z.filter (fun r ↦ p ∈ r), Finset.filter_subset _ _, rfl, p, ?_⟩
    simp only [Set.mem_iInter, Finset.mem_filter]
    intro r hr
    exact hr.2
  · refine csSup_le ⟨0, ∅, Finset.empty_subset _, rfl, 0, by simp⟩ ?_
    rintro k ⟨T, hTZ, rfl, p, hp⟩
    have hsub : T ⊆ Z.filter (fun r ↦ p ∈ r) := by
      intro r hr
      refine Finset.mem_filter.mpr ⟨hTZ hr, ?_⟩
      exact Set.mem_iInter.mp (Set.mem_iInter.mp hp r) hr
    calc T.card ≤ (Z.filter (fun r ↦ p ∈ r)).card := Finset.card_le_card hsub
      _ = pointMemb p Z := (pointMemb_eq_card_filter p Z).symm
      _ ≤ ply Z := pointMemb_le_ply p Z

/-- Optimum value of the minimum-ply geometric set cover (MPGSC) instance `(S, R)`. -/
noncomputable def mpgscOpt (S : Finset (Point d)) (R : Finset α) : ℕ :=
  sInf { m : ℕ | ∃ Z ⊆ R, IsSetCover S Z ∧ ply Z = m }

theorem mpgscOpt_le {S : Finset (Point d)} {R Z : Finset α}
    (hsub : Z ⊆ R) (hcov : IsSetCover S Z) :
    mpgscOpt S R ≤ ply Z :=
  Nat.sInf_le ⟨Z, hsub, hcov, rfl⟩

theorem exists_mpgscOpt {S : Finset (Point d)} {R : Finset α} (hcov : IsSetCover S R) :
    ∃ Z ⊆ R, IsSetCover S Z ∧ ply Z = mpgscOpt S R := by
  have hne : { m : ℕ | ∃ Z ⊆ R, IsSetCover S Z ∧ ply Z = m }.Nonempty :=
    ⟨ply R, R, Finset.Subset.rfl, hcov, rfl⟩
  exact Nat.sInf_mem hne

theorem memb_le_ply (S' : Finset (Point d)) (Z : Finset α) : memb S' Z ≤ ply Z :=
  memb_le_iff.mpr fun p' _ ↦ pointMemb_le_ply p' Z

end SetCoverDefs

/-! ### Concrete Geometric Carriers in `ℝ^2` -/

/-- An axis-parallel closed unit square `[x - 1, x] × [y - 1, y]` in `ℝ^2`, specified by
its top-right corner `(x, y)` (`main.tex:311, 367`). -/
@[ext]
structure UnitSquare where
  /-- The `x`-coordinate of the top-right corner. -/
  x : ℝ
  /-- The `y`-coordinate of the top-right corner. -/
  y : ℝ

instance : SetLike UnitSquare (Point 2) where
  coe Q := { p : Point 2 | Q.x - 1 ≤ p 0 ∧ p 0 ≤ Q.x ∧ Q.y - 1 ≤ p 1 ∧ p 1 ≤ Q.y }
  coe_injective := by
    intro Q₁ Q₂ h
    have hmem : ∀ p : Point 2,
        (Q₁.x - 1 ≤ p 0 ∧ p 0 ≤ Q₁.x ∧ Q₁.y - 1 ≤ p 1 ∧ p 1 ≤ Q₁.y) ↔
        (Q₂.x - 1 ≤ p 0 ∧ p 0 ≤ Q₂.x ∧ Q₂.y - 1 ≤ p 1 ∧ p 1 ≤ Q₂.y) :=
      fun p ↦ Set.ext_iff.mp h p
    have h₁ := (hmem (mkPt2 Q₁.x Q₁.y)).mp (by simp)
    have h₂ := (hmem (mkPt2 Q₂.x Q₂.y)).mpr (by simp)
    simp only [mkPt2_zero, mkPt2_one] at h₁ h₂
    ext <;> linarith

theorem mem_unitSquare_iff {p : Point 2} {Q : UnitSquare} :
    p ∈ Q ↔ Q.x - 1 ≤ p 0 ∧ p 0 ≤ Q.x ∧ Q.y - 1 ≤ p 1 ∧ p 1 ≤ Q.y :=
  Iff.rfl

/-- An axis-parallel closed square `[x, x + side] × [y, y + side]` in `ℝ^2` with `side > 0`. -/
@[ext]
structure AxisSquare where
  /-- The `x`-coordinate of the bottom-left corner. -/
  x : ℝ
  /-- The `y`-coordinate of the bottom-left corner. -/
  y : ℝ
  /-- The side length of the square. -/
  side : ℝ
  /-- Positivity of the side length. -/
  side_pos : 0 < side

instance : SetLike AxisSquare (Point 2) where
  coe Q := { p : Point 2 | Q.x ≤ p 0 ∧ p 0 ≤ Q.x + Q.side ∧ Q.y ≤ p 1 ∧ p 1 ≤ Q.y + Q.side }
  coe_injective := by
    intro Q₁ Q₂ h
    have hmem : ∀ p : Point 2,
        (Q₁.x ≤ p 0 ∧ p 0 ≤ Q₁.x + Q₁.side ∧ Q₁.y ≤ p 1 ∧ p 1 ≤ Q₁.y + Q₁.side) ↔
        (Q₂.x ≤ p 0 ∧ p 0 ≤ Q₂.x + Q₂.side ∧ Q₂.y ≤ p 1 ∧ p 1 ≤ Q₂.y + Q₂.side) :=
      fun p ↦ Set.ext_iff.mp h p
    have hs₁ := Q₁.side_pos
    have hs₂ := Q₂.side_pos
    have hbl₁ := (hmem (mkPt2 Q₁.x Q₁.y)).mp (by simp [hs₁.le])
    have hbl₂ := (hmem (mkPt2 Q₂.x Q₂.y)).mpr (by simp [hs₂.le])
    have htr₁ := (hmem (mkPt2 (Q₁.x + Q₁.side) (Q₁.y + Q₁.side))).mp (by simp [hs₁.le])
    have htr₂ := (hmem (mkPt2 (Q₂.x + Q₂.side) (Q₂.y + Q₂.side))).mpr (by simp [hs₂.le])
    simp only [mkPt2_zero, mkPt2_one] at hbl₁ hbl₂ htr₁ htr₂
    ext <;> linarith

theorem mem_axisSquare_iff {p : Point 2} {Q : AxisSquare} :
    p ∈ Q ↔ Q.x ≤ p 0 ∧ p 0 ≤ Q.x + Q.side ∧ Q.y ≤ p 1 ∧ p 1 ≤ Q.y + Q.side :=
  Iff.rfl

/-- Convert a `UnitSquare` to an `AxisSquare` of side length `1`. -/
@[expose] def UnitSquare.toAxisSquare (Q : UnitSquare) : AxisSquare :=
  ⟨Q.x - 1, Q.y - 1, 1, zero_lt_one⟩

theorem mem_toAxisSquare_iff {p : Point 2} {Q : UnitSquare} :
    p ∈ Q.toAxisSquare ↔ p ∈ Q := by
  simp [UnitSquare.toAxisSquare, mem_axisSquare_iff, mem_unitSquare_iff]

/-- A closed Euclidean disk `closedBall center radius` in `ℝ^2` with `radius > 0`. -/
@[ext]
structure Disk where
  /-- The center of the disk. -/
  center : Point 2
  /-- The positive radius of the disk. -/
  radius : ℝ
  /-- Positivity of the radius. -/
  radius_pos : 0 < radius

noncomputable instance : SetLike Disk (Point 2) where
  coe D := Metric.closedBall D.center D.radius
  coe_injective := by
    intro D₁ D₂ h
    have hmem : ∀ p : Point 2, dist p D₁.center ≤ D₁.radius ↔ dist p D₂.center ≤ D₂.radius := by
      intro p
      simpa [Metric.mem_closedBall] using Set.ext_iff.mp h p
    have hnorm : ∀ x y : ℝ, ‖mkPt2 x y‖ = √(x ^ 2 + y ^ 2) := by
      intro x y
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, mkPt2]
    have hdist_dir : ∀ (c : Point 2) (r : ℝ), 0 ≤ r →
        dist (c + mkPt2 r 0) c = r ∧ dist (c - mkPt2 r 0) c = r ∧
        dist (c + mkPt2 0 r) c = r ∧ dist (c - mkPt2 0 r) c = r := by
      intro c r hr
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [dist_eq_norm, hnorm, Real.sqrt_sq hr]
    have hcoord_le : ∀ (c : Point 2) (r : ℝ) (p : Point 2), dist p c ≤ r →
        |p 0 - c 0| ≤ r ∧ |p 1 - c 1| ≤ r := by
      intro c r p hp
      have h0 : |p 0 - c 0| ≤ ‖p - c‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - c) (0 : Fin 2)
      have h1 : |p 1 - c 1| ≤ ‖p - c‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - c) (1 : Fin 2)
      rw [dist_eq_norm] at hp
      exact ⟨h0.trans hp, h1.trans hp⟩
    have h1 := hdist_dir D₁.center D₁.radius D₁.radius_pos.le
    have h2 := hdist_dir D₂.center D₂.radius D₂.radius_pos.le
    have hx₁p := (hcoord_le D₂.center D₂.radius _ ((hmem _).mp h1.1.le)).1
    have hx₁m := (hcoord_le D₂.center D₂.radius _ ((hmem _).mp h1.2.1.le)).1
    have hy₁p := (hcoord_le D₂.center D₂.radius _ ((hmem _).mp h1.2.2.1.le)).2
    have hy₁m := (hcoord_le D₂.center D₂.radius _ ((hmem _).mp h1.2.2.2.le)).2
    have hx₂p := (hcoord_le D₁.center D₁.radius _ ((hmem _).mpr h2.1.le)).1
    have hx₂m := (hcoord_le D₁.center D₁.radius _ ((hmem _).mpr h2.2.1.le)).1
    have hy₂p := (hcoord_le D₁.center D₁.radius _ ((hmem _).mpr h2.2.2.1.le)).2
    have hy₂m := (hcoord_le D₁.center D₁.radius _ ((hmem _).mpr h2.2.2.2.le)).2
    simp only [PiLp.add_apply, PiLp.sub_apply, mkPt2_zero, mkPt2_one, abs_le]
      at hx₁p hx₁m hy₁p hy₁m hx₂p hx₂m hy₂p hy₂m
    have hcx : D₁.center 0 = D₂.center 0 := by linarith
    have hcy : D₁.center 1 = D₂.center 1 := by linarith
    have hr : D₁.radius = D₂.radius := by linarith
    exact Disk.ext (pt2_ext hcx hcy) hr

theorem mem_disk_iff {p : Point 2} {D : Disk} :
    p ∈ D ↔ dist p D.center ≤ D.radius :=
  Metric.mem_closedBall

theorem mem_disk_iff_sq {p : Point 2} {D : Disk} :
    p ∈ D ↔ (p 0 - D.center 0) ^ 2 + (p 1 - D.center 1) ^ 2 ≤ D.radius ^ 2 := by
  rw [mem_disk_iff, dist_eq_norm, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hr : 0 ≤ D.radius := D.radius_pos.le
  constructor
  · intro h
    calc (p 0 - D.center 0) ^ 2 + (p 1 - D.center 1) ^ 2
        = (√((p 0 - D.center 0) ^ 2 + (p 1 - D.center 1) ^ 2)) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
      _ ≤ D.radius ^ 2 := by
          nlinarith [Real.sqrt_nonneg ((p 0 - D.center 0) ^ 2 + (p 1 - D.center 1) ^ 2)]
  · intro h
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hr)

/-- A closed halfplane `{(x, y) ∈ ℝ^2 : a x + b y + c ≥ 0}` with unit inward normal `(a, b)`
satisfying `a^2 + b^2 = 1` (`main.tex:456`). -/
@[ext]
structure Halfplane where
  /-- First coordinate `a` of the unit inward normal. -/
  a : ℝ
  /-- Second coordinate `b` of the unit inward normal. -/
  b : ℝ
  /-- Constant offset `c`. -/
  c : ℝ
  /-- Unit-norm condition `a^2 + b^2 = 1`. -/
  norm_sq : a ^ 2 + b ^ 2 = 1

/-- The unit inward normal vector `(a, b)` of a halfplane. -/
@[expose] noncomputable def Halfplane.normal (H : Halfplane) : Point 2 :=
  mkPt2 H.a H.b

@[simp] theorem Halfplane.normal_zero (H : Halfplane) : H.normal 0 = H.a := rfl

@[simp] theorem Halfplane.normal_one (H : Halfplane) : H.normal 1 = H.b := rfl

theorem Halfplane.normal_eq_mkPt2 (H : Halfplane) : H.normal = mkPt2 H.a H.b := rfl

/-- Linear functional `a * p 0 + b * p 1 + c` defining a halfplane. -/
@[expose] def Halfplane.eval (H : Halfplane) (p : Point 2) : ℝ :=
  H.a * p 0 + H.b * p 1 + H.c

theorem Halfplane.eval_eq_linear (H : Halfplane) (p : Point 2) :
    H.eval p = H.a * p 0 + H.b * p 1 + H.c := rfl

theorem Halfplane.eval_add_smul (H : Halfplane) (p : Point 2) (t : ℝ) :
    H.eval (p + t • H.normal) = H.eval p + t := by
  simp only [Halfplane.eval, Halfplane.normal, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    mkPt2_zero, mkPt2_one]
  calc H.a * (p 0 + t * H.a) + H.b * (p 1 + t * H.b) + H.c
      = H.a * p 0 + H.b * p 1 + H.c + t * (H.a ^ 2 + H.b ^ 2) := by ring
    _ = H.a * p 0 + H.b * p 1 + H.c + t := by rw [H.norm_sq, mul_one]

/-- The point `-c • normal` lies on the boundary line of `H`. -/
@[expose] noncomputable def Halfplane.basePoint (H : Halfplane) : Point 2 :=
  (-H.c) • H.normal

theorem Halfplane.eval_basePoint (H : Halfplane) : H.eval H.basePoint = 0 := by
  simp only [Halfplane.eval, Halfplane.basePoint, Halfplane.normal, PiLp.smul_apply, smul_eq_mul,
    mkPt2_zero, mkPt2_one]
  calc H.a * (-H.c * H.a) + H.b * (-H.c * H.b) + H.c
      = -H.c * (H.a ^ 2 + H.b ^ 2) + H.c := by ring
    _ = 0 := by rw [H.norm_sq]; ring

/-- Unit tangent vector `(-b, a)` along the boundary line of `H` (90° CCW from normal). -/
@[expose] noncomputable def Halfplane.tangent (H : Halfplane) : Point 2 :=
  mkPt2 (-H.b) H.a

@[simp] theorem Halfplane.tangent_zero (H : Halfplane) : H.tangent 0 = -H.b := rfl

@[simp] theorem Halfplane.tangent_one (H : Halfplane) : H.tangent 1 = H.a := rfl

theorem Halfplane.tangent_eq_mkPt2 (H : Halfplane) : H.tangent = mkPt2 (-H.b) H.a := rfl

theorem Halfplane.eval_add_smul_tangent (H : Halfplane) (p : Point 2) (t : ℝ) :
    H.eval (p + t • H.tangent) = H.eval p := by
  simp only [Halfplane.eval, Halfplane.tangent, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    mkPt2_zero, mkPt2_one]
  ring

instance : SetLike Halfplane (Point 2) where
  coe H := { p : Point 2 | 0 ≤ H.eval p }
  coe_injective := by
    intro H₁ H₂ h
    have hmem : ∀ p : Point 2, 0 ≤ H₁.eval p ↔ 0 ≤ H₂.eval p := fun p ↦ Set.ext_iff.mp h p
    have hbase : 0 ≤ H₂.eval H₁.basePoint := (hmem H₁.basePoint).mp (by rw [H₁.eval_basePoint])
    have horth : H₂.a * (-H₁.b) + H₂.b * H₁.a = 0 := by
      by_contra hne
      let d := H₂.a * (-H₁.b) + H₂.b * H₁.a
      let t := -(H₂.eval H₁.basePoint + 1) / d
      have hp1 : 0 ≤ H₁.eval (H₁.basePoint + t • H₁.tangent) := by
        rw [H₁.eval_add_smul_tangent, H₁.eval_basePoint]
      have hp2 : 0 ≤ H₂.eval (H₁.basePoint + t • H₁.tangent) := (hmem _).mp hp1
      have hcalc : H₂.eval (H₁.basePoint + t • H₁.tangent) = -1 := by
        have hstep : H₂.eval (H₁.basePoint + t • H₁.tangent) =
            H₂.eval H₁.basePoint + t * d := by
          simp only [Halfplane.eval, Halfplane.tangent, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, mkPt2_zero, mkPt2_one, d]
          ring
        rw [hstep, show t * d = -(H₂.eval H₁.basePoint + 1) from div_mul_cancel₀ _ hne]
        ring
      linarith
    have hdot_nonneg : 0 ≤ H₂.a * H₁.a + H₂.b * H₁.b := by
      by_contra hlt
      push Not at hlt
      let d := H₂.a * H₁.a + H₂.b * H₁.b
      let t := max 1 (-(H₂.eval H₁.basePoint + 1) / d)
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hp1 : 0 ≤ H₁.eval (H₁.basePoint + t • H₁.normal) := by
        rw [H₁.eval_add_smul, H₁.eval_basePoint]
        linarith
      have hp2 : 0 ≤ H₂.eval (H₁.basePoint + t • H₁.normal) := (hmem _).mp hp1
      have hcalc : H₂.eval (H₁.basePoint + t • H₁.normal) = H₂.eval H₁.basePoint + t * d := by
        simp only [Halfplane.eval, Halfplane.normal, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, mkPt2_zero, mkPt2_one, d]
        ring
      have hle : -(H₂.eval H₁.basePoint + 1) / d ≤ t := le_max_right _ _
      have hmul : t * d ≤ -(H₂.eval H₁.basePoint + 1) := by
        have := mul_le_mul_of_nonpos_right hle hlt.le
        rwa [div_mul_cancel₀ _ hlt.ne] at this
      linarith
    have hdot_sq : (H₂.a * H₁.a + H₂.b * H₁.b) ^ 2 = 1 := by
      have hid : (H₂.a * H₁.a + H₂.b * H₁.b) ^ 2 + (H₂.a * (-H₁.b) + H₂.b * H₁.a) ^ 2 =
          (H₁.a ^ 2 + H₁.b ^ 2) * (H₂.a ^ 2 + H₂.b ^ 2) := by ring
      rw [horth, H₁.norm_sq, H₂.norm_sq] at hid
      linarith
    have hdot_eq : H₂.a * H₁.a + H₂.b * H₁.b = 1 := by nlinarith
    have hdiff_sq : (H₁.a - H₂.a) ^ 2 + (H₁.b - H₂.b) ^ 2 = 0 := by
      calc (H₁.a - H₂.a) ^ 2 + (H₁.b - H₂.b) ^ 2
          = (H₁.a ^ 2 + H₁.b ^ 2) + (H₂.a ^ 2 + H₂.b ^ 2) - 2 * (H₂.a * H₁.a + H₂.b * H₁.b) := by
            ring
        _ = 0 := by rw [H₁.norm_sq, H₂.norm_sq, hdot_eq]; ring
    have ha : H₁.a = H₂.a := by nlinarith
    have hb : H₁.b = H₂.b := by nlinarith
    have hc₁ : H₁.c ≤ H₂.c := by
      have hval : H₂.eval H₁.basePoint = H₂.c - H₁.c := by
        simp only [Halfplane.eval, Halfplane.basePoint, Halfplane.normal, PiLp.smul_apply,
          smul_eq_mul, mkPt2_zero, mkPt2_one, ← ha, ← hb]
        calc H₁.a * (-H₁.c * H₁.a) + H₁.b * (-H₁.c * H₁.b) + H₂.c
            = -H₁.c * (H₁.a ^ 2 + H₁.b ^ 2) + H₂.c := by ring
          _ = H₂.c - H₁.c := by rw [H₁.norm_sq]; ring
      linarith
    have hc₂ : H₂.c ≤ H₁.c := by
      have hbase2 : 0 ≤ H₁.eval H₂.basePoint := (hmem H₂.basePoint).mpr (by rw [H₂.eval_basePoint])
      have hval : H₁.eval H₂.basePoint = H₁.c - H₂.c := by
        simp only [Halfplane.eval, Halfplane.basePoint, Halfplane.normal, PiLp.smul_apply,
          smul_eq_mul, mkPt2_zero, mkPt2_one, ha, hb]
        calc H₂.a * (-H₂.c * H₂.a) + H₂.b * (-H₂.c * H₂.b) + H₁.c
            = -H₂.c * (H₂.a ^ 2 + H₂.b ^ 2) + H₁.c := by ring
          _ = H₁.c - H₂.c := by rw [H₂.norm_sq]; ring
      linarith
    exact Halfplane.ext ha hb (le_antisymm hc₁ hc₂)

theorem mem_halfplane_iff {p : Point 2} {H : Halfplane} :
    p ∈ H ↔ 0 ≤ H.a * p 0 + H.b * p 1 + H.c :=
  Iff.rfl

/-- Construct a `Halfplane` from a nonzero normal `(a, b)` and offset `c` by normalizing. -/
@[expose] noncomputable def Halfplane.ofLinear (a b c : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0) : Halfplane where
  a := a / √(a ^ 2 + b ^ 2)
  b := b / √(a ^ 2 + b ^ 2)
  c := c / √(a ^ 2 + b ^ 2)
  norm_sq := by
    have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']

theorem Halfplane.mem_ofLinear_iff {a b c : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) {p : Point 2} :
    p ∈ Halfplane.ofLinear a b c h ↔ 0 ≤ a * p 0 + b * p 1 + c := by
  have hpos : 0 < √(a ^ 2 + b ^ 2) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h))
  simp only [mem_halfplane_iff, Halfplane.ofLinear]
  have heq : a / √(a ^ 2 + b ^ 2) * p 0 + b / √(a ^ 2 + b ^ 2) * p 1 + c / √(a ^ 2 + b ^ 2) =
      (a * p 0 + b * p 1 + c) / √(a ^ 2 + b ^ 2) := by ring
  rw [heq, div_nonneg_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact h1
    · linarith
  · intro h1
    exact Or.inl ⟨h1, hpos.le⟩

/-! ### Similarly Sized Fat Objects in `ℝ^d` (`main.tex:877`) -/

/-- A class `C` of geometric objects in `ℝ^d` is a class of *similarly sized fat objects* with
radii `(α, β)` if `0 < α`, `0 < β`, and every object in `C` contains a ball of radius `α` and
is contained in a ball of radius `β` (`main.tex:877`). -/
@[expose] def IsFatObjectClass {d : ℕ} (α β : ℝ) (C : Set (Set (Point d))) : Prop :=
  0 < α ∧ 0 < β ∧
  ∀ R ∈ C, (∃ c₁ : Point d, Metric.closedBall c₁ α ⊆ R) ∧
           (∃ c₂ : Point d, R ⊆ Metric.closedBall c₂ β)

/-! ### Step-Counted `TimeM ℕ` Algorithm Combinators -/

/-- Step-counted map over a list, charging `1` step per element plus `f`'s cost. -/
def timeMap {α β : Type*} (f : α → TimeM ℕ β) : List α → TimeM ℕ (List β)
  | [] => pure []
  | a :: l => do
    let b ← f a
    let bs ← timeMap f l
    TimeM.tick 1
    return b :: bs

@[simp] theorem ret_timeMap {α β : Type*} (f : α → TimeM ℕ β) (l : List α) :
    (timeMap f l).ret = l.map (fun a ↦ (f a).ret) := by
  induction l with
  | nil => simp [timeMap]
  | cons a l ih => simp [timeMap, ih]

theorem time_timeMap {α β : Type*} (f : α → TimeM ℕ β) (l : List α) :
    (timeMap f l).time = (l.map (fun a ↦ (f a).time)).sum + l.length := by
  induction l with
  | nil => simp [timeMap]
  | cons a l ih =>
    simp only [timeMap, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.map_cons,
      List.sum_cons, List.length_cons, ih]
    omega

theorem time_timeMap_le {α β : Type*} (f : α → TimeM ℕ β) (l : List α) (B : ℕ)
    (hB : ∀ a ∈ l, (f a).time ≤ B) :
    (timeMap f l).time ≤ l.length * (B + 1) := by
  rw [time_timeMap]
  have hsum : (l.map (fun a ↦ (f a).time)).sum ≤ l.length * B := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hB a (List.mem_cons_self ..)
      have h2 := ih (fun x hx ↦ hB x (List.mem_cons_of_mem _ hx))
      nlinarith
  nlinarith

/-- Step-counted filter over a list, charging `1` step per element plus predicate cost. -/
def timeFilter {α : Type} (p : α → TimeM ℕ Bool) : List α → TimeM ℕ (List α)
  | [] => pure []
  | a :: l => do
    let keep ← p a
    let rest ← timeFilter p l
    TimeM.tick 1
    return cond keep (a :: rest) rest

@[simp] theorem ret_timeFilter {α : Type} (p : α → TimeM ℕ Bool) (l : List α) :
    (timeFilter p l).ret = l.filter (fun a ↦ (p a).ret) := by
  induction l with
  | nil => simp [timeFilter]
  | cons a l ih =>
    simp only [timeFilter, TimeM.ret_bind, TimeM.ret_pure, List.filter_cons, ih]
    cases (p a).ret <;> rfl

theorem time_timeFilter {α : Type} (p : α → TimeM ℕ Bool) (l : List α) :
    (timeFilter p l).time = (l.map (fun a ↦ (p a).time)).sum + l.length := by
  induction l with
  | nil => simp [timeFilter]
  | cons a l ih =>
    simp only [timeFilter, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.map_cons,
      List.sum_cons, List.length_cons, ih]
    omega

theorem time_timeFilter_le {α : Type} (p : α → TimeM ℕ Bool) (l : List α) (B : ℕ)
    (hB : ∀ a ∈ l, (p a).time ≤ B) :
    (timeFilter p l).time ≤ l.length * (B + 1) := by
  rw [time_timeFilter]
  have hsum : (l.map (fun a ↦ (p a).time)).sum ≤ l.length * B := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hB a (List.mem_cons_self ..)
      have h2 := ih (fun x hx ↦ hB x (List.mem_cons_of_mem _ hx))
      nlinarith
  nlinarith

/-- Step-counted left fold over a list, charging `1` step per element plus step cost. -/
def timeFoldl {α β : Type*} (f : β → α → TimeM ℕ β) : β → List α → TimeM ℕ β
  | acc, [] => pure acc
  | acc, a :: l => do
    let acc' ← f acc a
    TimeM.tick 1
    timeFoldl f acc' l

theorem ret_timeFoldl {α β : Type*} (f : β → α → TimeM ℕ β) (acc : β) (l : List α) :
    (timeFoldl f acc l).ret = l.foldl (fun b a ↦ (f b a).ret) acc := by
  induction l generalizing acc with
  | nil => simp [timeFoldl]
  | cons a l ih => simp [timeFoldl, ih]

theorem time_timeFoldl_le {α β : Type*} (f : β → α → TimeM ℕ β) (acc : β) (l : List α) (B : ℕ)
    (hB : ∀ b, ∀ a ∈ l, (f b a).time ≤ B) :
    (timeFoldl f acc l).time ≤ l.length * (B + 1) := by
  induction l generalizing acc with
  | nil => simp [timeFoldl]
  | cons a l ih =>
    simp only [timeFoldl, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have h1 := hB acc a (List.mem_cons_self ..)
    have h2 := ih (f acc a).ret (fun b x hx ↦ hB b x (List.mem_cons_of_mem _ hx))
    nlinarith

/-! ### Step-Counted Key-Based Sorting via `Cslib.Algorithms.Lean.TimeM.mergeSort` -/

/-- Index into a list `xs` ordered lexicographically by `(key xs[i], i)`, allowing direct
invocation of `Cslib.Algorithms.Lean.TimeM.mergeSort` with `≤ n * ⌈log₂ n⌉` comparisons. -/
private structure SortIdx {κ α : Type} (xs : List α) (key : α → κ) where
  idx : Fin xs.length

private noncomputable instance instLinearOrderSortIdx {κ α : Type} [LinearOrder κ]
    (xs : List α) (key : α → κ) : LinearOrder (SortIdx xs key) :=
  LinearOrder.lift' (fun s : SortIdx xs key ↦ toLex (key xs[s.idx], s.idx))
    (fun s₁ s₂ h ↦ by
      have h2 := congrArg (fun p : κ ×ₗ Fin xs.length ↦ (ofLex p).2) h
      cases s₁; cases s₂
      simp only [ofLex_toLex] at h2
      congr)

/-- Sort a list `xs` by a linear-order key `key : α → κ` in `≤ n * ⌈log₂ n⌉ + n` steps using
`Cslib.Algorithms.Lean.TimeM.mergeSort`. -/
noncomputable def timeSortByKey {κ α : Type} [LinearOrder κ] (key : α → κ) (xs : List α) :
    TimeM ℕ (List α) := do
  let idxs : List (SortIdx xs key) := (List.finRange xs.length).map SortIdx.mk
  let sorted ← TimeM.mergeSort idxs
  timeMap (fun s ↦ pure xs[s.idx]) sorted

theorem timeSortByKey_perm {κ α : Type} [LinearOrder κ] (key : α → κ) (xs : List α) :
    (timeSortByKey key xs).ret.Perm xs := by
  unfold timeSortByKey
  simp only [TimeM.ret_bind, ret_timeMap, TimeM.ret_pure]
  have hperm := TimeM.mergeSort_perm ((List.finRange xs.length).map (SortIdx.mk (key := key)))
  have hmap := hperm.map (fun s : SortIdx xs key ↦ xs[s.idx])
  refine hmap.trans ?_
  rw [List.map_map]
  have hfin : (List.finRange xs.length).map (fun i : Fin xs.length ↦ xs[i]) = xs :=
    List.ext_getElem (by simp) (by simp)
  have hcomp : (List.finRange xs.length).map ((fun s : SortIdx xs key ↦ xs[s.idx]) ∘ SortIdx.mk) =
      (List.finRange xs.length).map (fun i : Fin xs.length ↦ xs[i]) := rfl
  rw [hcomp, hfin]

theorem timeSortByKey_sorted {κ α : Type} [LinearOrder κ] (key : α → κ) (xs : List α) :
    (timeSortByKey key xs).ret.Pairwise (fun a b ↦ key a ≤ key b) := by
  unfold timeSortByKey
  simp only [TimeM.ret_bind, ret_timeMap, TimeM.ret_pure]
  have hsorted := TimeM.mergeSort_sorted ((List.finRange xs.length).map (SortIdx.mk (key := key)))
  rw [List.pairwise_map]
  refine hsorted.imp ?_
  intro s₁ s₂ hle
  have hlex : toLex (key xs[s₁.idx], s₁.idx) ≤ toLex (key xs[s₂.idx], s₂.idx) := hle
  rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

theorem timeSortByKey_time_le {κ α : Type} [LinearOrder κ] (key : α → κ) (xs : List α) :
    (timeSortByKey key xs).time ≤ xs.length * Nat.clog 2 xs.length + xs.length := by
  unfold timeSortByKey
  simp only [TimeM.time_bind]
  have h1 := TimeM.mergeSort_time ((List.finRange xs.length).map (SortIdx.mk (key := key)))
  have hlen_idxs : ((List.finRange xs.length).map (SortIdx.mk (key := key))).length =
      xs.length := by simp
  rw [hlen_idxs] at h1
  have h2 := time_timeMap_le (fun s : SortIdx xs key ↦ (pure xs[s.idx] : TimeM ℕ α))
    (TimeM.mergeSort ((List.finRange xs.length).map (SortIdx.mk (key := key)))).ret 0
    (fun _ _ ↦ by simp)
  have hlen_sorted :
      (TimeM.mergeSort ((List.finRange xs.length).map (SortIdx.mk (key := key)))).ret.length =
      xs.length := by
    rw [TimeM.mergeSort_same_length, hlen_idxs]
  rw [hlen_sorted] at h2
  omega

/-- Convert a list to a `Finset` using classical decidable equality. -/
noncomputable def toFset {α : Type*} (l : List α) : Finset α := by
  classical exact l.toFinset

@[simp]
theorem mem_toFset {α : Type*} {x : α} {l : List α} : x ∈ toFset l ↔ x ∈ l := by
  classical
  simp [toFset]

theorem toFset_eq_toFinset {α : Type*} [DecidableEq α] (l : List α) :
    toFset l = l.toFinset := by
  ext x
  simp

theorem card_toFset_le {α : Type*} (l : List α) : (toFset l).card ≤ l.length := by
  classical
  rw [toFset_eq_toFinset]
  exact List.toFinset_card_le l

theorem card_toFset_of_nodup {α : Type*} {l : List α} (h : l.Nodup) :
    (toFset l).card = l.length := by
  classical
  rw [toFset_eq_toFinset]
  exact List.toFinset_card_of_nodup h

@[simp]
theorem toFset_nil {α : Type*} : toFset ([] : List α) = ∅ := by
  ext x; simp

@[simp]
theorem toFset_cons {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    toFset (a :: l) = insert a (toFset l) := by
  ext x; simp

@[simp]
theorem toFset_append {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    toFset (l₁ ++ l₂) = toFset l₁ ∪ toFset l₂ := by
  ext x; simp

/-- Return `a` while charging `1` unit of time in `TimeM ℕ`. -/
def tickRet {α : Type} (a : α) : TimeM ℕ α :=
  (TimeM.tick 1 : TimeM ℕ Unit) >>= fun _ ↦ pure a

@[simp]
theorem ret_tickRet {α : Type} (a : α) : (tickRet a).ret = a := by
  simp [tickRet]

@[simp]
theorem time_tickRet {α : Type} (a : α) : (tickRet a).time = 1 := by
  simp [tickRet]

end Papers.arxiv_2305_03985
