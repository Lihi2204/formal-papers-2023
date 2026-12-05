module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Kumar, Sumit Mittal, Brij K. Tyagi,
   "On $\theta$-Hurewicz and $\alpha$-Hurewicz Topological spaces", arXiv:2307.00487,
   https://arxiv.org/abs/2307.00487v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00487.Counterexamples
public import PaperLib.Topology.SelectionPrinciples.LuzinFamily
public import PaperLib.Topology.Separation.Semiregular
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.ExtremallyDisconnected
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.LocallyFinite

/-!
# Extremally Disconnected Spaces, Semi-Regularity, and Variants of Hurewicz Spaces

This module formalizes Section 2 (Theorem 2.6, Examples 2.7--2.8, Corollary 2.9,
$S$-paracompactness, and Stone--Čech compactifications, lines 158--204) of Kumar, Mittal, and
Tyagi, *On $\theta$-Hurewicz and $\alpha$-Hurewicz Topological spaces* (`arXiv:2307.00487v1`),
establishing the equivalence of all seven Hurewicz variants on extremally disconnected Dorsett
semi-regular spaces (Theorem 2.6), necessity witnesses and repairs on Euclidean $\mathbb{R}$,
cofinite spaces, three-set topologies, ultrafilter sum spaces, and $\beta\mathbb{N}$
(Examples 2.7--2.8, Corollary 2.9, and lines 197--201), and the relationship with
$S$-paracompactness and Stone--Čech compactifications of discrete spaces.

## Main declarations

- `IsMildlyHurewiczSpace.isSemiHurewiczSpace`,
  `isSemiHurewiczSpace_tfae_of_extremallyDisconnected_isDorsettSemiregularSpace`,
  `nonvacuity_theorem2_6_nat`, `isDorsettSemiregularSpace_real`, `not_extremallyDisconnected_real`,
  `extremallyDisconnected_cofiniteTopology`, `isSemiOpen_cofiniteTopology_iff_isOpen`,
  `isSemiHurewiczSpace_cofiniteTopology`, `extremallyDisconnected_threeSetTopology`,
  `not_isDorsettSemiregularSpace_threeSetTopology` — Theorem 2.6, Example 2.7, and Example 2.8
  (with counterexample and sharp repair).
- `zeroDimensionalSpace_iff_isSemiregularSpace_of_extremallyDisconnected`,
  `isHurewiczSpace_tfae_of_zeroDimensionalSpace`, `ultrafilterSumTopology`,
  `exists_extremallyDisconnected_zeroDimensional_not_isAlphaHurewicz`,
  `IsSParacompactSpace`, `IsSParacompactSpace.isSemiregularSpace`,
  `stoneCech_extremallyDisconnected_isSParacompact_isHurewicz`,
  `not_isAlphaHurewiczSpace_stoneCech_nat`, `not_isSemiHurewiczSpace_stoneCech_nat`,
  `not_isDorsettSemiregularSpace_stoneCech_nat`,
  `stoneCech_nat_counterexample_corollary2_9_and_sParacompact` — Porter--Woods Theorem 6.4,
  Corollary 2.9, $S$-paracompactness, and Stone--Čech compactifications of discrete spaces.

## Source correspondence

- Source file —
  `ON_theta-HUREWICZ_AND_alpha-HUREWICZ_TOPOLOGICAL_SPACES.tex`
  (`arXiv:2307.00487v1`)
- Section 2 Theorem 2.6 and Examples 2.7 and 2.8 (lines 160--184) —
  `isClopen_closure_of_isSemiOpen`, `isAlphaOpen_of_isSemiOpen`,
  `semiClosure_eq_closure_of_isSemiOpen`, `IsMildlyHurewiczSpace.isSemiHurewiczSpace`,
  `isSemiHurewiczSpace_tfae_of_extremallyDisconnected_isDorsettSemiregularSpace`,
  `nonvacuity_theorem2_6_nat`, `isDorsettSemiregularSpace_real`, `not_extremallyDisconnected_real`,
  `extremallyDisconnected_cofiniteTopology`, `isSemiOpen_cofiniteTopology_iff_isOpen`,
  `isSemiHurewiczSpace_cofiniteTopology`, `extremallyDisconnected_threeSetTopology`,
  `not_isDorsettSemiregularSpace_threeSetTopology`.
- Section 2 Corollary 2.9, $S$-paracompactness, and Stone--Čech compactification (lines 184--202) —
  `zeroDimensionalSpace_iff_isSemiregularSpace_of_extremallyDisconnected`,
  `IsMildlyHurewiczSpace.isHurewiczSpace_of_zeroDimensionalSpace`,
  `isHurewiczSpace_tfae_of_zeroDimensionalSpace`, `ultrafilterSumTopology`,
  `exists_extremallyDisconnected_zeroDimensional_not_isAlphaHurewicz`, `IsSParacompactSpace`,
  `isSParacompactSpace_of_compactSpace`, `IsSParacompactSpace.isSemiregularSpace`,
  `isHurewiczSpace_tfae_of_extremallyDisconnected_isSParacompactSpace`,
  `stoneCech_extremallyDisconnected_isSParacompact_isHurewicz`,
  `not_isAlphaHurewiczSpace_stoneCech_nat`, `not_isSemiHurewiczSpace_stoneCech_nat`,
  `not_isDorsettSemiregularSpace_stoneCech_nat`,
  `stoneCech_nat_counterexample_corollary2_9_and_sParacompact`.

## Formalization notes

- Example 2.8 (lines 182--183) asserts that an uncountable cofinite space fails the semi-Hurewicz
  property; however, in `CofiniteTopology X` every semi-open set is open
  (`isSemiOpen_cofiniteTopology_iff_isOpen`) and the space is compact
  (`compactSpace_cofiniteTopology`), so `isSemiHurewiczSpace_cofiniteTopology` holds for every type
  $X$. The intended separation of an extremally disconnected mildly Hurewicz space that is not
  semi-Hurewicz is proved on $(X, \{\emptyset, \{p\}, X\})$ (`threeSetTopology {p}`) for uncountable
  $X$ (`extremallyDisconnected_threeSetTopology`, `isMildlyHurewiczSpace_threeSetTopology`,
  `not_isSemiHurewiczSpace_threeSetTopology`).
- Corollary 2.9 (lines 185--196) and the $S$-paracompact Hausdorff / Stone--Čech claims (lines
  197--201) conflate Stone semiregularity (`IsSemiregularSpace`, equivalent to
  `ZeroDimensionalSpace` on extremally disconnected spaces by Porter--Woods Theorem 6.4 and
  implied by $S$-paracompactness plus Hausdorffness by Al-zoubi 2006) with Dorsett
  semi-regularity (`IsDorsettSemiregularSpace`). Under `ExtremallyDisconnected` and
  `ZeroDimensionalSpace` (or $S$-paracompact Hausdorff), conditions `(3)--(7)` are equivalent
  (`isHurewiczSpace_tfae_of_zeroDimensionalSpace`) and `(1) ↔ (2)` holds
  (`isSemiHurewiczSpace_iff_isAlphaHurewiczSpace_of_extremallyDisconnected`), but `(7) => (1),(2)`
  and Dorsett semi-regularity fail both on `(ℕ ⊕ ℝ, ultrafilterSumTopology p)` for any free
  ultrafilter $p$ on $\mathbb{N}$
  (`exists_extremallyDisconnected_zeroDimensional_not_isAlphaHurewicz`) and on the compact
  Hausdorff $S$-paracompact Stone--Čech compactification `StoneCech ℕ`
  (`stoneCech_nat_counterexample_corollary2_9_and_sParacompact`).
-/

public section

namespace Papers.arxiv_2307_00487

open Filter Set TopologicalSpace Topology

/-! ### Section 2: Theorem 2.6, Example 2.7, and Example 2.8 -/

section Theorem2_6_And_Examples2_7_2_8

variable {X : Type*} [TopologicalSpace X]

/-- In an extremally disconnected space $X$, the closure of every semi-open set $B$ is clopen. -/
theorem isClopen_closure_of_isSemiOpen [ExtremallyDisconnected X] {B : Set X}
    (hB : IsSemiOpen B) : IsClopen (closure B) := by
  have hcl : closure B = closure (interior B) :=
    Subset.antisymm (closure_minimal (isSemiOpen_iff.mp hB) isClosed_closure)
      (closure_mono interior_subset)
  exact ⟨isClosed_closure,
    hcl ▸ ExtremallyDisconnected.open_closure (interior B) isOpen_interior⟩

/-- In an extremally disconnected space $X$, every semi-open set $B$ is $\alpha$-open
(Janković 1985, Proposition 4.1). -/
theorem isAlphaOpen_of_isSemiOpen [ExtremallyDisconnected X] {B : Set X} (hB : IsSemiOpen B) :
    IsAlphaOpen B := by
  rw [isAlphaOpen_iff,
    (ExtremallyDisconnected.open_closure (interior B) isOpen_interior).interior_eq]
  exact isSemiOpen_iff.mp hB

/-- In an extremally disconnected space $X$, a subset $B \subseteq X$ is semi-open if and only if
it is $\alpha$-open. -/
theorem isSemiOpen_iff_isAlphaOpen_of_extremallyDisconnected [ExtremallyDisconnected X]
    {B : Set X} : IsSemiOpen B ↔ IsAlphaOpen B :=
  ⟨isAlphaOpen_of_isSemiOpen, IsAlphaOpen.isSemiOpen⟩

/-- In an extremally disconnected space $X$, the semi-closure of every semi-open set $B$ coincides
with its closure $\overline{B}$. -/
theorem semiClosure_eq_closure_of_isSemiOpen [ExtremallyDisconnected X] {B : Set X}
    (hB : IsSemiOpen B) : semiClosure B = closure B := by
  rw [semiClosure_eq_union_interior_closure,
    (isClopen_closure_of_isSemiOpen hB).isOpen.interior_eq]
  exact union_eq_right.mpr subset_closure

/-- In an extremally disconnected space $X$, the semi-closure of every semi-open set $B$ is
clopen. -/
theorem isClopen_semiClosure_of_isSemiOpen [ExtremallyDisconnected X] {B : Set X}
    (hB : IsSemiOpen B) : IsClopen (semiClosure B) :=
  semiClosure_eq_closure_of_isSemiOpen hB ▸ isClopen_closure_of_isSemiOpen hB

/-- In any extremally disconnected space $X$, the semi-Hurewicz and $\alpha$-Hurewicz properties
are equivalent. -/
theorem isSemiHurewiczSpace_iff_isAlphaHurewiczSpace_of_extremallyDisconnected
    [ExtremallyDisconnected X] : IsSemiHurewiczSpace X ↔ IsAlphaHurewiczSpace X := by
  refine ⟨IsSemiHurewiczSpace.isAlphaHurewiczSpace, fun h ↦ ?_⟩
  rw [isAlphaHurewiczSpace_iff] at h
  rw [isSemiHurewiczSpace_iff]
  exact fun 𝒜 h𝒜 ↦ h 𝒜 fun k ↦
    ⟨fun A hA ↦ isAlphaOpen_of_isSemiOpen ((h𝒜 k).1 A hA), (h𝒜 k).2⟩

/-- Theorem 2.6 (`\label{XVB}`, `(7) => (1)`): Every extremally disconnected Dorsett semi-regular
mildly Hurewicz space is semi-Hurewicz. -/
theorem IsMildlyHurewiczSpace.isSemiHurewiczSpace [ExtremallyDisconnected X]
    (hSR : IsDorsettSemiregularSpace X) (h : IsMildlyHurewiczSpace X) :
    IsSemiHurewiczSpace X := by
  classical
  rw [isMildlyHurewiczSpace_iff] at h
  rw [isSemiHurewiczSpace_iff]
  intro 𝒜 h𝒜
  have hex : ∀ (k : ℕ) (x : X), ∃ B : Set X, ∃ A ∈ 𝒜 k,
      IsSemiOpen B ∧ x ∈ B ∧ semiClosure B ⊆ A := fun k x ↦ by
    obtain ⟨A, hA𝒜, hxA⟩ := mem_sUnion.mp ((h𝒜 k).2.symm ▸ mem_univ x)
    obtain ⟨B, hBsemi, hxB, hBA⟩ :=
      isDorsettSemiregularSpace_iff_exists_semiClosure_subset.mp hSR x A ((h𝒜 k).1 A hA𝒜) hxA
    exact ⟨B, A, hA𝒜, hBsemi, hxB, hBA⟩
  choose B A hA𝒜 hBsemi hxB hBA using hex
  let 𝒞 : ℕ → Set (Set X) := fun k ↦ range fun x : X ↦ semiClosure (B k x)
  have h𝒞_cov : ∀ k, (∀ C ∈ 𝒞 k, IsClopen C) ∧ ⋃₀ 𝒞 k = univ := fun k ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ mem_sUnion.mpr
      ⟨semiClosure (B k x), ⟨x, rfl⟩, subset_semiClosure (hxB k x)⟩⟩
    rintro _ ⟨x, rfl⟩; exact isClopen_semiClosure_of_isSemiOpen (hBsemi k x)
  obtain ⟨𝒞', h𝒞', hevt⟩ := h 𝒞 h𝒞_cov
  choose xOf hxOf using fun (k : ℕ) (C : 𝒞' k) ↦ (h𝒞' k).1 C.2
  let 𝒜' : ℕ → Set (Set X) := fun k ↦ range fun C : 𝒞' k ↦ A k (xOf k C)
  refine ⟨𝒜', fun k ↦ ⟨?_, ?_⟩, fun x ↦ (hevt x).mono fun k hxk ↦ ?_⟩
  · rintro _ ⟨C, rfl⟩; exact hA𝒜 k (xOf k C)
  · have : Finite (𝒞' k) := (h𝒞' k).2.to_subtype
    exact finite_range _
  · obtain ⟨C, hC𝒞', hxC⟩ := mem_sUnion.mp hxk
    refine mem_sUnion.mpr ⟨A k (xOf k ⟨C, hC𝒞'⟩), ⟨⟨C, hC𝒞'⟩, rfl⟩, ?_⟩
    apply hBA k (xOf k ⟨C, hC𝒞'⟩)
    have hxOf' : semiClosure (B k (xOf k ⟨C, hC𝒞'⟩)) = C := hxOf k ⟨C, hC𝒞'⟩
    rwa [hxOf']

/-- Theorem 2.6: For an extremally disconnected Dorsett semi-regular space $X$,
the semi-Hurewicz, $\alpha$-Hurewicz, Hurewicz, nearly Hurewicz, almost Hurewicz,
$\theta$-Hurewicz, and mildly Hurewicz properties are all equivalent. -/
theorem isSemiHurewiczSpace_tfae_of_extremallyDisconnected_isDorsettSemiregularSpace
    [ExtremallyDisconnected X] (hSR : IsDorsettSemiregularSpace X) :
    List.TFAE [IsSemiHurewiczSpace X, IsAlphaHurewiczSpace X, IsHurewiczSpace X,
      IsNearlyHurewiczSpace X, IsAlmostHurewiczSpace X, IsThetaHurewiczSpace X,
      IsMildlyHurewiczSpace X] := by
  tfae_have 1 → 2 := IsSemiHurewiczSpace.isAlphaHurewiczSpace
  tfae_have 2 → 3 := IsAlphaHurewiczSpace.isHurewiczSpace
  tfae_have 3 → 4 := IsHurewiczSpace.isNearlyHurewiczSpace
  tfae_have 4 → 5 := IsNearlyHurewiczSpace.isAlmostHurewiczSpace
  tfae_have 5 → 6 := IsAlmostHurewiczSpace.isThetaHurewiczSpace
  tfae_have 6 → 7 := IsThetaHurewiczSpace.isMildlyHurewiczSpace
  tfae_have 7 → 1 := IsMildlyHurewiczSpace.isSemiHurewiczSpace hSR
  tfae_finish

/-- In an extremally disconnected Dorsett semi-regular space $X$, $X$ is semi-Hurewicz if and only
if $X$ is mildly Hurewicz. -/
theorem isSemiHurewiczSpace_iff_isMildlyHurewiczSpace_of_isDorsettSemiregularSpace
    [ExtremallyDisconnected X] (hSR : IsDorsettSemiregularSpace X) :
    IsSemiHurewiczSpace X ↔ IsMildlyHurewiczSpace X :=
  ⟨fun h ↦ h.isAlphaHurewiczSpace.isHurewiczSpace.isThetaHurewiczSpace.isMildlyHurewiczSpace,
    IsMildlyHurewiczSpace.isSemiHurewiczSpace hSR⟩

/-- Non-vacuity witness for Theorem 2.6: the infinite discrete space $\mathbb{N}$
is extremally disconnected, Dorsett semi-regular, semi-Hurewicz, and mildly Hurewicz. -/
theorem nonvacuity_theorem2_6_nat :
    Infinite ℕ ∧ ExtremallyDisconnected ℕ ∧ IsDorsettSemiregularSpace ℕ ∧
      IsSemiHurewiczSpace ℕ ∧ IsMildlyHurewiczSpace ℕ := by
  have hED : ExtremallyDisconnected ℕ := ⟨fun U _ ↦ isOpen_discrete (closure U)⟩
  have hSR : IsDorsettSemiregularSpace ℕ :=
    isDorsettSemiregularSpace_iff_exists_semiClosure_subset.mpr fun x A _ hxA ↦
      ⟨{x}, (isOpen_discrete {x}).isSemiOpen, mem_singleton x,
        semiClosure_minimal (singleton_subset_iff.mpr hxA) (isClosed_discrete A).isSemiClosed⟩
  have hSemi : IsSemiHurewiczSpace ℕ := isSemiHurewiczSpace_of_countable
  exact ⟨inferInstance, hED, hSR, hSemi,
    hSemi.isAlphaHurewiczSpace.isHurewiczSpace.isThetaHurewiczSpace.isMildlyHurewiczSpace⟩

/-- Example 2.7: The real line $\mathbb{R}$ with the Euclidean topology is not extremally
disconnected. -/
theorem not_extremallyDisconnected_real : ¬ ExtremallyDisconnected ℝ := by
  intro h
  have hopen : IsOpen (closure (Ioo (0 : ℝ) 1)) := h.open_closure (Ioo (0 : ℝ) 1) isOpen_Ioo
  rw [closure_Ioo zero_ne_one] at hopen
  have hInt : interior (Icc (0 : ℝ) 1) = Icc 0 1 := hopen.interior_eq
  rw [interior_Icc] at hInt
  exact lt_irrefl (0 : ℝ) ((hInt.symm ▸ (left_mem_Icc.mpr zero_le_one) : (0 : ℝ) ∈ Ioo 0 1)).1

/-- Example 2.7: The real line $\mathbb{R}$ with the Euclidean topology is Dorsett semi-regular
($s$-regular). -/
theorem isDorsettSemiregularSpace_real : IsDorsettSemiregularSpace ℝ := by
  classical
  rw [isDorsettSemiregularSpace_iff_exists_semiClosure_subset]
  intro x A hA hxA
  by_cases hxInt : x ∈ interior A
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxInt
    refine ⟨Metric.ball x (ε / 2), Metric.isOpen_ball.isSemiOpen,
      Metric.mem_ball_self (half_pos hε), ?_⟩
    refine (semiClosure_minimal subset_closure isClosed_closure.isSemiClosed).trans ?_
    exact Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (half_lt_self hε)).trans (hball.trans interior_subset))
  · have hxcl : x ∈ closure (interior A) := isSemiOpen_iff.mp hA hxA
    choose y hyInt hyDist using fun n : ℕ ↦
      Metric.mem_closure_iff.mp hxcl (1 / ((n : ℝ) + 1)) (by positivity)
    have hy_ne : ∀ n : ℕ, y n ≠ x := fun n h ↦ hxInt (h ▸ hyInt n)
    have hex_δ : ∀ n : ℕ, ∃ δ > 0,
        Metric.ball (y n) δ ⊆ interior A ∩ Metric.ball x (1 / ((n : ℝ) + 1)) := fun n ↦
      Metric.isOpen_iff.mp (isOpen_interior.inter Metric.isOpen_ball) (y n)
        ⟨hyInt n, by simpa only [Metric.mem_ball, dist_comm] using hyDist n⟩
    choose δ hδ_pos hδ_sub using hex_δ
    let r : ℕ → ℝ := fun n ↦ min (δ n / 2) (dist (y n) x / 2)
    have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦
      lt_min (half_pos (hδ_pos n)) (half_pos (dist_pos.mpr (hy_ne n)))
    have hr_cb : ∀ n : ℕ,
        Metric.closedBall (y n) (r n) ⊆ interior A ∩ Metric.ball x (1 / ((n : ℝ) + 1)) :=
      fun n ↦ (Metric.closedBall_subset_ball
        ((min_le_left _ _).trans_lt (half_lt_self (hδ_pos n)))).trans (hδ_sub n)
    let V : Set ℝ := ⋃ n : ℕ, Metric.ball (y n) (r n)
    have hVo : IsOpen V := isOpen_iUnion fun n ↦ Metric.isOpen_ball
    have hxclV : x ∈ closure V := Metric.mem_closure_iff.mpr fun ε hε ↦ by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ⟨y n, mem_iUnion.mpr ⟨n, Metric.mem_ball_self (hr_pos n)⟩, (hyDist n).trans hn⟩
    let B : Set ℝ := V ∪ {x}
    have hB_semi : IsSemiOpen B :=
      isSemiOpen_iff_exists_isOpen.mpr ⟨V, hVo, subset_union_left,
        union_subset subset_closure (singleton_subset_iff.mpr hxclV)⟩
    refine ⟨B, hB_semi, Or.inr rfl, ?_⟩
    refine (semiClosure_minimal subset_closure isClosed_closure.isSemiClosed).trans ?_
    have hclB : closure B = closure V := by
      dsimp [B]; rw [closure_union, closure_singleton]
      exact union_eq_left.mpr (singleton_subset_iff.mpr hxclV)
    rw [hclB]
    intro z hz
    by_cases hzx : z = x
    · exact hzx ▸ hxA
    · have hdzx : 0 < dist z x / 2 := half_pos (dist_pos.mpr hzx)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hdzx
      have hsplit : V = (⋃ n < N, Metric.ball (y n) (r n)) ∪
          (⋃ n ≥ N, Metric.ball (y n) (r n)) := by
        ext w; simp only [V, mem_union, mem_iUnion]
        exact ⟨fun ⟨n, hw⟩ ↦ (lt_or_ge n N).imp (fun h ↦ ⟨n, h, hw⟩) (fun h ↦ ⟨n, h, hw⟩),
          fun h ↦ h.elim (fun ⟨n, _, hw⟩ ↦ ⟨n, hw⟩) (fun ⟨n, _, hw⟩ ↦ ⟨n, hw⟩)⟩
      rw [hsplit, closure_union] at hz
      have hz_not_tail : z ∉ closure (⋃ n ≥ N, Metric.ball (y n) (r n)) := fun hzt ↦ by
        obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.mp hzt (dist z x / 2) hdzx
        obtain ⟨n, hnN, hwn⟩ := mem_iUnion₂.mp hw
        have hwx : dist w x < 1 / ((n : ℝ) + 1) :=
          Metric.mem_ball.mp ((hr_cb n (Metric.ball_subset_closedBall hwn)).2)
        have hle_div : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnN 1)
        linarith [dist_triangle z w x]
      have hz_head : z ∈ closure (⋃ n < N, Metric.ball (y n) (r n)) :=
        hz.resolve_right hz_not_tail
      have hcl_head : IsClosed (⋃ n < N, Metric.closedBall (y n) (r n)) :=
        (finite_lt_nat N).isClosed_biUnion fun n _ ↦ Metric.isClosed_closedBall
      have hz_cb : z ∈ ⋃ n < N, Metric.closedBall (y n) (r n) :=
        closure_minimal (iUnion₂_mono fun n _ ↦ Metric.ball_subset_closedBall) hcl_head hz_head
      obtain ⟨n, _, hzn⟩ := mem_iUnion₂.mp hz_cb
      exact interior_subset (hr_cb n hzn).1

/-- Example 2.8: For any infinite type $X$, `CofiniteTopology X` is extremally disconnected. -/
theorem extremallyDisconnected_cofiniteTopology {X : Type*} [Infinite X] :
    ExtremallyDisconnected (CofiniteTopology X) where
  open_closure U hU := by
    rcases CofiniteTopology.isOpen_iff'.mp hU with rfl | hUc
    · simp
    · have : Infinite (CofiniteTopology X) :=
        Infinite.of_injective CofiniteTopology.of CofiniteTopology.of.injective
      have hcl : closure U = univ := by
        rcases CofiniteTopology.isClosed_iff.mp (isClosed_closure (s := U)) with h | hfin
        · exact h
        · have hUnivFin : (univ : Set (CofiniteTopology X)).Finite := by
            rw [← union_compl_self U]
            exact (hfin.subset subset_closure).union hUc
          exact False.elim (infinite_univ hUnivFin)
      exact hcl.symm ▸ isOpen_univ

/-- Example 2.8 (Disproof): In `CofiniteTopology X`, every semi-open set is open. -/
theorem isSemiOpen_cofiniteTopology_iff_isOpen {X : Type*} {A : Set (CofiniteTopology X)} :
    IsSemiOpen A ↔ IsOpen A := by
  refine ⟨fun hA ↦ ?_, IsOpen.isSemiOpen⟩
  by_cases hInt : (interior A).Nonempty
  · have hfin : (interior A)ᶜ.Finite := CofiniteTopology.isOpen_iff.mp isOpen_interior hInt
    exact CofiniteTopology.isOpen_iff'.mpr
      (Or.inr (hfin.subset (compl_subset_compl.mpr interior_subset)))
  · rw [not_nonempty_iff_eq_empty] at hInt
    have hsub : A ⊆ ∅ := by simpa only [hInt, closure_empty] using isSemiOpen_iff.mp hA
    exact (subset_empty_iff.mp hsub).symm ▸ isOpen_empty

/-- For every type $X$, `CofiniteTopology X` is compact. -/
theorem compactSpace_cofiniteTopology (X : Type*) : CompactSpace (CofiniteTopology X) := by
  classical
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hUcov ↦ ?_⟩
  rcases isEmpty_or_nonempty (CofiniteTopology X) with hEmpty | hNe
  · exact ⟨∅, fun x ↦ isEmptyElim x⟩
  · obtain ⟨x₀⟩ := hNe
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hUcov (mem_univ x₀))
    have hfin : (U i₀)ᶜ.Finite := CofiniteTopology.isOpen_iff.mp (hUo i₀) ⟨x₀, hi₀⟩
    choose idx hidx using fun x : CofiniteTopology X ↦ mem_iUnion.mp (hUcov (mem_univ x))
    refine ⟨insert i₀ (hfin.toFinset.image idx), fun x _ ↦ ?_⟩
    by_cases hx : x ∈ U i₀
    · exact mem_biUnion (Finset.mem_insert_self i₀ _) hx
    · exact mem_biUnion
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem idx (hfin.mem_toFinset.mpr hx)))
        (hidx x)

/-- Example 2.8 (Disproof): For every type $X$ (including any uncountable $X$),
`CofiniteTopology X` is $\alpha$-compact. -/
theorem isAlphaCompactSpace_cofiniteTopology (X : Type*) :
    IsAlphaCompactSpace (CofiniteTopology X) := by
  have : CompactSpace (CofiniteTopology X) := compactSpace_cofiniteTopology X
  rw [isAlphaCompactSpace_iff]
  intro 𝒜 h𝒜 hcov
  have hcomp : IsCompact (univ : Set (CofiniteTopology X)) := CompactSpace.isCompact_univ
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun A : 𝒜 ↦ (A : Set (CofiniteTopology X)))
    (fun A ↦ isSemiOpen_cofiniteTopology_iff_isOpen.mp (h𝒜 A.1 A.2).isSemiOpen)
    (fun x _ ↦ by
      obtain ⟨A, hA𝒜, hxA⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ x)
      exact mem_iUnion.mpr ⟨⟨A, hA𝒜⟩, hxA⟩)
  refine ⟨Subtype.val '' (t : Set 𝒜), ?_, (t.finite_toSet).image Subtype.val, ?_⟩
  · rintro _ ⟨A, _, rfl⟩; exact A.2
  · refine eq_univ_of_univ_subset (ht.trans fun x hx ↦ ?_)
    obtain ⟨A, hAt, hxA⟩ := mem_iUnion₂.mp hx
    exact mem_sUnion.mpr ⟨A.1, ⟨A, hAt, rfl⟩, hxA⟩

/-- Example 2.8 (Disproof): For every type $X$ (including any uncountable $X$),
`CofiniteTopology X` is semi-Hurewicz. -/
theorem isSemiHurewiczSpace_cofiniteTopology (X : Type*) :
    IsSemiHurewiczSpace (CofiniteTopology X) := by
  have hα := (isAlphaCompactSpace_cofiniteTopology X).isAlphaHurewiczSpace
  rw [isAlphaHurewiczSpace_iff] at hα
  rw [isSemiHurewiczSpace_iff]
  exact fun 𝒜 h𝒜 ↦ hα 𝒜 fun k ↦
    ⟨fun A hA ↦ (isSemiOpen_cofiniteTopology_iff_isOpen.mp ((h𝒜 k).1 A hA)).isAlphaOpen,
      (h𝒜 k).2⟩

/-- For every type $X$, `CofiniteTopology X` is mildly Hurewicz. -/
theorem isMildlyHurewiczSpace_cofiniteTopology (X : Type*) :
    IsMildlyHurewiczSpace (CofiniteTopology X) :=
  (isSemiHurewiczSpace_cofiniteTopology X).isAlphaHurewiczSpace.isHurewiczSpace
    |>.isThetaHurewiczSpace.isMildlyHurewiczSpace

omit [TopologicalSpace X] in
/-- Example 2.8 (Sharp repair): If $A \subseteq X$ is nonempty, then `(X, threeSetTopology A)` is
extremally disconnected. -/
theorem extremallyDisconnected_threeSetTopology {A : Set X} (hA : A.Nonempty) :
    @ExtremallyDisconnected X (threeSetTopology A) := by
  let _ : TopologicalSpace X := threeSetTopology A
  refine ⟨fun U hU ↦ ?_⟩
  rcases isOpen_threeSetTopology_iff.mp hU with rfl | rfl | rfl
  · rw [closure_empty]; exact isOpen_empty
  · rw [closure_eq_univ_threeSetTopology hA]; exact isOpen_univ
  · rw [closure_univ]; exact isOpen_univ

omit [TopologicalSpace X] in
/-- Example 2.8 (Sharp repair): On any nontrivial type $X$ with $p \in X$, the extremally
disconnected space `(X, threeSetTopology {p})` is not Dorsett semi-regular. -/
theorem not_isDorsettSemiregularSpace_threeSetTopology [Nontrivial X] (p : X) :
    ¬ @IsDorsettSemiregularSpace X (threeSetTopology {p}) := by
  let _ : TopologicalSpace X := threeSetTopology {p}
  have : @ExtremallyDisconnected X (threeSetTopology {p}) :=
    extremallyDisconnected_threeSetTopology (singleton_nonempty p)
  rw [isDorsettSemiregularSpace_iff_exists_semiClosure_subset]
  intro h
  obtain ⟨B, hBsemi, hpB, hBp⟩ :=
    h p {p} (isOpen_threeSetTopology_iff.mpr (Or.inr (Or.inl rfl))).isSemiOpen (mem_singleton p)
  have hIntNe : (interior B).Nonempty := by
    by_contra hEmpty
    rw [not_nonempty_iff_eq_empty] at hEmpty
    have hsub : B ⊆ ∅ := by simpa only [hEmpty, closure_empty] using isSemiOpen_iff.mp hBsemi
    exact (nonempty_iff_ne_empty.mp ⟨p, hpB⟩) (subset_empty_iff.mp hsub)
  have hpInt : ({p} : Set X) ⊆ interior B := by
    rcases isOpen_threeSetTopology_iff.mp (isOpen_interior (s := B)) with hEq | hEq | hEq
    · exact False.elim (hIntNe.ne_empty hEq)
    · exact hEq.symm.subset
    · exact hEq.symm ▸ subset_univ _
  have hclB : closure B = univ := eq_univ_of_univ_subset <| by
    rw [← closure_eq_univ_threeSetTopology (singleton_nonempty p)]
    exact closure_mono (hpInt.trans interior_subset)
  rw [semiClosure_eq_closure_of_isSemiOpen hBsemi, hclB] at hBp
  obtain ⟨q, hqp⟩ := exists_ne p
  exact hqp (mem_singleton_iff.mp (hBp (mem_univ q)))

end Theorem2_6_And_Examples2_7_2_8

/-! ### Section 2: Corollary 2.9, $S$-paracompactness, and Stone–Čech compactification -/

section Corollary2_9_And_SParacompactness

variable {X : Type*} [TopologicalSpace X]

/-- In an extremally disconnected space $X$, a subset $U \subseteq X$ is regular open if and only
if it is clopen. -/
theorem isRegularOpen_iff_isClopen_of_extremallyDisconnected [ExtremallyDisconnected X]
    {U : Set X} : IsRegularOpen U ↔ IsClopen U := by
  refine ⟨fun hU ↦ ⟨?_, hU.isOpen⟩, IsClopen.isRegularOpen⟩
  have hcl : closure U = U := by
    rw [← (ExtremallyDisconnected.open_closure U hU.isOpen).interior_eq, hU.interior_closure]
  rw [← hcl]; exact isClosed_closure

/-- Porter--Woods Theorem 6.4 (`\cite{MNA}`): In an extremally disconnected space $X$,
zero-dimensionality and Stone semiregularity are equivalent. -/
theorem zeroDimensionalSpace_iff_isSemiregularSpace_of_extremallyDisconnected
    [ExtremallyDisconnected X] : ZeroDimensionalSpace X ↔ IsSemiregularSpace X := by
  have hset : {s : Set X | IsClopen s} = {U : Set X | IsRegularOpen U} :=
    ext fun _ ↦ isRegularOpen_iff_isClopen_of_extremallyDisconnected.symm
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen,
    isSemiregularSpace_iff_isTopologicalBasis_isRegularOpen, hset]

/-- In any zero-dimensional space $X$, the mildly Hurewicz property implies the Hurewicz
property. -/
theorem IsMildlyHurewiczSpace.isHurewiczSpace_of_zeroDimensionalSpace [ZeroDimensionalSpace X]
    (h : IsMildlyHurewiczSpace X) : IsHurewiczSpace X := by
  classical
  rw [isMildlyHurewiczSpace_iff] at h
  rw [isHurewiczSpace_iff]
  intro 𝒜 h𝒜
  have hex : ∀ (k : ℕ) (x : X), ∃ C : Set X, ∃ A ∈ 𝒜 k,
      IsClopen C ∧ x ∈ C ∧ C ⊆ A := fun k x ↦ by
    obtain ⟨A, hA𝒜, hxA⟩ := mem_sUnion.mp ((h𝒜 k).2.symm ▸ mem_univ x)
    obtain ⟨C, hCcl, hxC, hCA⟩ := exists_isClopen_mem_of_isOpen ((h𝒜 k).1 A hA𝒜) hxA
    exact ⟨C, A, hA𝒜, hCcl, hxC, hCA⟩
  choose C A hA𝒜 hCcl hxC hCA using hex
  let 𝒞 : ℕ → Set (Set X) := fun k ↦ range (C k)
  have h𝒞_cov : ∀ k, (∀ U ∈ 𝒞 k, IsClopen U) ∧ ⋃₀ 𝒞 k = univ := fun k ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ mem_sUnion.mpr ⟨C k x, ⟨x, rfl⟩, hxC k x⟩⟩
    rintro _ ⟨x, rfl⟩; exact hCcl k x
  obtain ⟨𝒞', h𝒞', hevt⟩ := h 𝒞 h𝒞_cov
  choose xOf hxOf using fun (k : ℕ) (U : 𝒞' k) ↦ (h𝒞' k).1 U.2
  let 𝒜' : ℕ → Set (Set X) := fun k ↦ range fun U : 𝒞' k ↦ A k (xOf k U)
  refine ⟨𝒜', fun k ↦ ⟨?_, ?_⟩, fun x ↦ (hevt x).mono fun k hxk ↦ ?_⟩
  · rintro _ ⟨U, rfl⟩; exact hA𝒜 k (xOf k U)
  · have : Finite (𝒞' k) := (h𝒞' k).2.to_subtype
    exact finite_range _
  · obtain ⟨U, hU𝒞', hxU⟩ := mem_sUnion.mp hxk
    refine mem_sUnion.mpr ⟨A k (xOf k ⟨U, hU𝒞'⟩), ⟨⟨U, hU𝒞'⟩, rfl⟩, ?_⟩
    apply hCA k (xOf k ⟨U, hU𝒞'⟩)
    have hxOf' : C k (xOf k ⟨U, hU𝒞'⟩) = U := hxOf k ⟨U, hU𝒞'⟩
    rwa [hxOf']

/-- Corollary 2.9 (`\label{AZ}`, valid `(3)–(7)` equivalence): In any zero-dimensional space $X$
(and hence in any extremally disconnected Stone semiregular space), the Hurewicz, nearly Hurewicz,
almost Hurewicz, $\theta$-Hurewicz, and mildly Hurewicz properties are all equivalent. -/
theorem isHurewiczSpace_tfae_of_zeroDimensionalSpace [ZeroDimensionalSpace X] :
    List.TFAE [IsHurewiczSpace X, IsNearlyHurewiczSpace X, IsAlmostHurewiczSpace X,
      IsThetaHurewiczSpace X, IsMildlyHurewiczSpace X] := by
  tfae_have 1 → 2 := IsHurewiczSpace.isNearlyHurewiczSpace
  tfae_have 2 → 3 := IsNearlyHurewiczSpace.isAlmostHurewiczSpace
  tfae_have 3 → 4 := IsAlmostHurewiczSpace.isThetaHurewiczSpace
  tfae_have 4 → 5 := IsThetaHurewiczSpace.isMildlyHurewiczSpace
  tfae_have 5 → 1 := IsMildlyHurewiczSpace.isHurewiczSpace_of_zeroDimensionalSpace
  tfae_finish

/-- In any zero-dimensional space $X$, $X$ is Hurewicz if and only if $X$ is mildly Hurewicz. -/
theorem isHurewiczSpace_iff_isMildlyHurewiczSpace_of_zeroDimensionalSpace
    [ZeroDimensionalSpace X] : IsHurewiczSpace X ↔ IsMildlyHurewiczSpace X :=
  ⟨fun h ↦ h.isThetaHurewiczSpace.isMildlyHurewiczSpace,
    IsMildlyHurewiczSpace.isHurewiczSpace_of_zeroDimensionalSpace⟩

/-- Counterexample topology for Corollary 2.9 on $\mathbb{N} \oplus \mathbb{R}$ associated
with an ultrafilter $p$ on $\mathbb{N}$: a subset $V \subseteq \mathbb{N} \oplus \mathbb{R}$ is
open if and only if whenever $\mathrm{inr}(y) \in V$ for some $y \in \mathbb{R}$, we have
$\mathrm{range}(\mathrm{inr}) \subseteq V$ and
$\{n \in \mathbb{N} \mid \mathrm{inl}(n) \in V\} \in p$. -/
@[instance_reducible]
def ultrafilterSumTopology (p : Ultrafilter ℕ) : TopologicalSpace (ℕ ⊕ ℝ) where
  IsOpen V := ∀ y : ℝ, Sum.inr y ∈ V →
    range Sum.inr ⊆ V ∧ {n : ℕ | Sum.inl n ∈ V} ∈ (p : Filter ℕ)
  isOpen_univ _ _ := ⟨subset_univ _, Filter.univ_mem⟩
  isOpen_inter _ _ hU hV y hy :=
    ⟨subset_inter (hU y hy.1).1 (hV y hy.2).1,
      Filter.inter_mem (hU y hy.1).2 (hV y hy.2).2⟩
  isOpen_sUnion := fun _ hS y ⟨U, hUS, hyU⟩ ↦
    ⟨(hS U hUS y hyU).1.trans (subset_sUnion_of_mem hUS),
      Filter.mem_of_superset (hS U hUS y hyU).2 fun _ hn ↦ mem_sUnion.mpr ⟨U, hUS, hn⟩⟩

/-- Characterization of open sets in `ultrafilterSumTopology p`. -/
@[simp]
theorem isOpen_ultrafilterSumTopology_iff {p : Ultrafilter ℕ} {V : Set (ℕ ⊕ ℝ)} :
    @IsOpen (ℕ ⊕ ℝ) (ultrafilterSumTopology p) V ↔
      ∀ y : ℝ, Sum.inr y ∈ V →
        range Sum.inr ⊆ V ∧ {n : ℕ | Sum.inl n ∈ V} ∈ (p : Filter ℕ) :=
  Iff.rfl

private lemma isClosed_ultrafilterSumTopology_of_notMem {p : Ultrafilter ℕ} {V : Set (ℕ ⊕ ℝ)}
    (hVo : @IsOpen (ℕ ⊕ ℝ) (ultrafilterSumTopology p) V)
    (hnot : {n : ℕ | Sum.inl n ∈ V} ∉ (p : Filter ℕ)) :
    @IsClosed (ℕ ⊕ ℝ) (ultrafilterSumTopology p) V := by
  let _ : TopologicalSpace (ℕ ⊕ ℝ) := ultrafilterSumTopology p
  rw [← isOpen_compl_iff, isOpen_ultrafilterSumTopology_iff]
  intro y _
  refine ⟨?_, p.compl_mem_iff_notMem.mpr hnot⟩
  rintro _ ⟨z, rfl⟩ hzV
  exact hnot (isOpen_ultrafilterSumTopology_iff.mp hVo z hzV).2

private lemma isClopen_union_range_inr_of_mem {p : Ultrafilter ℕ} {V : Set (ℕ ⊕ ℝ)}
    (hmem : {n : ℕ | Sum.inl n ∈ V} ∈ (p : Filter ℕ)) :
    @IsClopen (ℕ ⊕ ℝ) (ultrafilterSumTopology p) (V ∪ range Sum.inr) := by
  let _ : TopologicalSpace (ℕ ⊕ ℝ) := ultrafilterSumTopology p
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_ultrafilterSumTopology_iff]
    exact fun y hy ↦ False.elim (hy (Or.inr ⟨y, rfl⟩))
  · rw [isOpen_ultrafilterSumTopology_iff]
    exact fun _ _ ↦ ⟨subset_union_right, Filter.mem_of_superset hmem fun _ hn ↦ Or.inl hn⟩

private lemma closure_eq_union_range_inr_of_mem {p : Ultrafilter ℕ} {V : Set (ℕ ⊕ ℝ)}
    (hmem : {n : ℕ | Sum.inl n ∈ V} ∈ (p : Filter ℕ)) :
    @closure (ℕ ⊕ ℝ) (ultrafilterSumTopology p) V = V ∪ range Sum.inr := by
  let _ : TopologicalSpace (ℕ ⊕ ℝ) := ultrafilterSumTopology p
  refine Subset.antisymm
    (closure_minimal subset_union_left (isClopen_union_range_inr_of_mem hmem).isClosed)
    (union_subset subset_closure ?_)
  rintro _ ⟨y, rfl⟩
  rw [mem_closure_iff]
  intro W hWo hyW
  have hWmem : {n : ℕ | Sum.inl n ∈ W} ∈ (p : Filter ℕ) :=
    (isOpen_ultrafilterSumTopology_iff.mp hWo y hyW).2
  obtain ⟨n, hnW, hnV⟩ := Filter.nonempty_of_mem (Filter.inter_mem hWmem hmem)
  exact ⟨Sum.inl n, hnW, hnV⟩

/-- For every ultrafilter $p$ on $\mathbb{N}$, `(ℕ ⊕ ℝ, ultrafilterSumTopology p)` is extremally
disconnected. -/
theorem extremallyDisconnected_ultrafilterSumTopology (p : Ultrafilter ℕ) :
    @ExtremallyDisconnected (ℕ ⊕ ℝ) (ultrafilterSumTopology p) := by
  let _ : TopologicalSpace (ℕ ⊕ ℝ) := ultrafilterSumTopology p
  refine ⟨fun V hVo ↦ ?_⟩
  by_cases hmem : {n : ℕ | Sum.inl n ∈ V} ∈ (p : Filter ℕ)
  · rw [closure_eq_union_range_inr_of_mem hmem]
    exact (isClopen_union_range_inr_of_mem hmem).isOpen
  · rw [(isClosed_ultrafilterSumTopology_of_notMem hVo hmem).closure_eq]
    exact hVo

/-- For every non-principal ultrafilter $p$ on $\mathbb{N}$ (`(p : Filter ℕ) ≤ cofinite`),
`(ℕ ⊕ ℝ, ultrafilterSumTopology p)` is zero-dimensional. -/
theorem zeroDimensionalSpace_ultrafilterSumTopology (p : Ultrafilter ℕ)
    (hp : (p : Filter ℕ) ≤ cofinite) :
    @ZeroDimensionalSpace (ℕ ⊕ ℝ) (ultrafilterSumTopology p) := by
  let _ : TopologicalSpace (ℕ ⊕ ℝ) := ultrafilterSumTopology p
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hU ↦ hU.isOpen) fun x V hxV hVo ↦ ?_
  rcases x with n | y
  · have hno : @IsOpen (ℕ ⊕ ℝ) (ultrafilterSumTopology p) {Sum.inl n} := by
      rw [isOpen_ultrafilterSumTopology_iff]; rintro y ⟨⟩
    have hn_not : {m : ℕ | Sum.inl m ∈ ({Sum.inl n} : Set (ℕ ⊕ ℝ))} ∉ (p : Filter ℕ) := by
      have hcompl : ({n}ᶜ : Set ℕ) ∈ (p : Filter ℕ) :=
        hp (finite_singleton n).compl_mem_cofinite
      intro hmem
      have hsub : {m : ℕ | Sum.inl m ∈ ({Sum.inl n} : Set (ℕ ⊕ ℝ))} ⊆ {n} :=
        fun _ hm ↦ Sum.inl.inj (mem_singleton_iff.mp hm)
      exact p.compl_mem_iff_notMem.mp hcompl (Filter.mem_of_superset hmem hsub)
    have hclopen : @IsClopen (ℕ ⊕ ℝ) (ultrafilterSumTopology p) {Sum.inl n} :=
      ⟨isClosed_ultrafilterSumTopology_of_notMem hno hn_not, hno⟩
    exact ⟨{Sum.inl n}, hclopen, mem_singleton _, singleton_subset_iff.mpr hxV⟩
  · have hV : range Sum.inr ⊆ V ∧ {n : ℕ | Sum.inl n ∈ V} ∈ (p : Filter ℕ) :=
      isOpen_ultrafilterSumTopology_iff.mp hVo y hxV
    have hclopen : @IsClopen (ℕ ⊕ ℝ) (ultrafilterSumTopology p) V :=
      (union_eq_left.mpr hV.1) ▸ isClopen_union_range_inr_of_mem hV.2
    exact ⟨V, hclopen, hxV, Subset.rfl⟩

/-- For every ultrafilter $p$ on $\mathbb{N}$, `(ℕ ⊕ ℝ, ultrafilterSumTopology p)` has the
Hurewicz property. -/
theorem isHurewiczSpace_ultrafilterSumTopology (p : Ultrafilter ℕ) :
    @IsHurewiczSpace (ℕ ⊕ ℝ) (ultrafilterSumTopology p) := by
  classical
  let _ : TopologicalSpace (ℕ ⊕ ℝ) := ultrafilterSumTopology p
  rw [isHurewiczSpace_iff]
  intro 𝒜 h𝒜
  choose A hA𝒜 hxA using fun (k : ℕ) (x : ℕ ⊕ ℝ) ↦ mem_sUnion.mp ((h𝒜 k).2.symm ▸ mem_univ x)
  let ℬ : ℕ → Set (Set (ℕ ⊕ ℝ)) := fun k ↦
    insert (A k (Sum.inr 0)) ((Finset.range (k + 1)).image fun n ↦ A k (Sum.inl n))
  refine ⟨ℬ, fun k ↦ ⟨?_, (Finset.finite_toSet _).insert _⟩, fun x ↦ ?_⟩
  · rintro U (rfl | hU)
    · exact hA𝒜 k (Sum.inr 0)
    · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hU; exact hA𝒜 k (Sum.inl n)
  · rcases x with n | y
    · refine eventually_atTop.mpr ⟨n, fun k hk ↦
        mem_sUnion.mpr ⟨A k (Sum.inl n), ?_, hxA k (Sum.inl n)⟩⟩
      exact mem_insert_of_mem (A k (Sum.inr 0)) (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩))
    · refine Filter.Eventually.of_forall fun k ↦
        mem_sUnion.mpr ⟨A k (Sum.inr 0), mem_insert _ _, ?_⟩
      have hAo : @IsOpen (ℕ ⊕ ℝ) (ultrafilterSumTopology p) (A k (Sum.inr 0)) :=
        (h𝒜 k).1 _ (hA𝒜 k (Sum.inr 0))
      exact (isOpen_ultrafilterSumTopology_iff.mp hAo 0 (hxA k (Sum.inr 0))).1 ⟨y, rfl⟩

/-- For every ultrafilter $p$ on $\mathbb{N}$, `(ℕ ⊕ ℝ, ultrafilterSumTopology p)` is mildly
Hurewicz. -/
theorem isMildlyHurewiczSpace_ultrafilterSumTopology (p : Ultrafilter ℕ) :
    @IsMildlyHurewiczSpace (ℕ ⊕ ℝ) (ultrafilterSumTopology p) :=
  @IsThetaHurewiczSpace.isMildlyHurewiczSpace (ℕ ⊕ ℝ) (ultrafilterSumTopology p)
    (@IsHurewiczSpace.isThetaHurewiczSpace (ℕ ⊕ ℝ) (ultrafilterSumTopology p)
      (isHurewiczSpace_ultrafilterSumTopology p))

/-- Counterexample to Corollary 2.9: For every ultrafilter $p$ on $\mathbb{N}$,
`(ℕ ⊕ ℝ, ultrafilterSumTopology p)` is not $\alpha$-Hurewicz. -/
theorem not_isAlphaHurewiczSpace_ultrafilterSumTopology (p : Ultrafilter ℕ) :
    ¬ @IsAlphaHurewiczSpace (ℕ ⊕ ℝ) (ultrafilterSumTopology p) := by
  let _ : TopologicalSpace (ℕ ⊕ ℝ) := ultrafilterSumTopology p
  rw [isAlphaHurewiczSpace_iff]
  intro h
  let U : Set (ℕ ⊕ ℝ) := range Sum.inl
  have hUo : @IsOpen (ℕ ⊕ ℝ) (ultrafilterSumTopology p) U := by
    rw [isOpen_ultrafilterSumTopology_iff]; rintro y ⟨n, ⟨⟩⟩
  have hUmem : {n : ℕ | Sum.inl n ∈ U} ∈ (p : Filter ℕ) :=
    Filter.mem_of_superset Filter.univ_mem fun n _ ↦ ⟨n, rfl⟩
  have hclU : @closure (ℕ ⊕ ℝ) (ultrafilterSumTopology p) U = univ := by
    rw [closure_eq_union_range_inr_of_mem hUmem]
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    rcases x with n | y
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
  let A : ℝ → Set (ℕ ⊕ ℝ) := fun y ↦ U ∪ {Sum.inr y}
  have hA_alpha : ∀ y : ℝ, @IsAlphaOpen (ℕ ⊕ ℝ) (ultrafilterSumTopology p) (A y) := fun y ↦ by
    rw [isAlphaOpen_iff_exists_isOpen]
    refine ⟨U, hUo, subset_union_left, ?_⟩
    rw [hclU, interior_univ]; exact subset_univ _
  let 𝒜 : Set (Set (ℕ ⊕ ℝ)) := range A
  have h𝒜_cov : ⋃₀ 𝒜 = univ := eq_univ_iff_forall.mpr fun x ↦ by
    rcases x with n | y
    · exact mem_sUnion.mpr ⟨A 0, ⟨0, rfl⟩, Or.inl ⟨n, rfl⟩⟩
    · exact mem_sUnion.mpr ⟨A y, ⟨y, rfl⟩, Or.inr rfl⟩
  obtain ⟨ℬ, hℬ, hevt⟩ := h (fun _ ↦ 𝒜) fun _ ↦ ⟨forall_mem_range.mpr hA_alpha, h𝒜_cov⟩
  have hfin_pre : ∀ k, (Sum.inr ⁻¹' ⋃₀ ℬ k).Finite := fun k ↦ by
    have hbi : (⋃ B ∈ ℬ k, Sum.inr ⁻¹' B).Finite :=
      (hℬ k).2.biUnion (t := fun B ↦ Sum.inr ⁻¹' B) fun B hB ↦ by
        obtain ⟨y, rfl⟩ := (hℬ k).1 hB
        have heq : Sum.inr ⁻¹' (U ∪ {Sum.inr y}) = {y} := by
          ext z; simp only [U, mem_preimage, mem_union, mem_range, reduceCtorEq, exists_false,
            mem_singleton_iff, Sum.inr.injEq, false_or]
        exact heq ▸ finite_singleton y
    exact hbi.subset fun z ⟨B, hB, hzB⟩ ↦ mem_iUnion₂.mpr ⟨B, hB, hzB⟩
  have hUnivCnt : (univ : Set ℝ).Countable :=
    (countable_iUnion fun k ↦ (hfin_pre k).countable).mono fun y _ ↦ by
      obtain ⟨k, hyk⟩ := (hevt (Sum.inr y)).exists; exact mem_iUnion.mpr ⟨k, hyk⟩
  have : Countable ℝ := countable_univ_iff.mp hUnivCnt
  have : Countable cantorSet := Subtype.val_injective.countable
  exact not_countable_nat_to_bool cantorSetEquivNatToBool.symm.injective.countable

/-- Counterexample to Corollary 2.9: For every ultrafilter $p$ on $\mathbb{N}$,
`(ℕ ⊕ ℝ, ultrafilterSumTopology p)` is not semi-Hurewicz. -/
theorem not_isSemiHurewiczSpace_ultrafilterSumTopology (p : Ultrafilter ℕ) :
    ¬ @IsSemiHurewiczSpace (ℕ ⊕ ℝ) (ultrafilterSumTopology p) :=
  fun h ↦ not_isAlphaHurewiczSpace_ultrafilterSumTopology p
    (@IsSemiHurewiczSpace.isAlphaHurewiczSpace (ℕ ⊕ ℝ) (ultrafilterSumTopology p) h)

/-- Counterexample to Corollary 2.9: There exists an extremally
disconnected, zero-dimensional, Stone semiregular topological space that satisfies the Hurewicz,
nearly Hurewicz, almost Hurewicz, $\theta$-Hurewicz, and mildly Hurewicz properties `(3)–(7)`
but is neither $\alpha$-Hurewicz `(2)` nor semi-Hurewicz `(1)`. -/
theorem exists_extremallyDisconnected_zeroDimensional_not_isAlphaHurewicz :
    ∃ (Y : Type) (t : TopologicalSpace Y),
      @ExtremallyDisconnected Y t ∧ @ZeroDimensionalSpace Y t ∧ @IsSemiregularSpace Y t ∧
        @IsHurewiczSpace Y t ∧ @IsMildlyHurewiczSpace Y t ∧
        ¬ @IsAlphaHurewiczSpace Y t ∧ ¬ @IsSemiHurewiczSpace Y t := by
  let p : Ultrafilter ℕ := Ultrafilter.of cofinite
  have hp : (p : Filter ℕ) ≤ cofinite := Ultrafilter.of_le cofinite
  let t : TopologicalSpace (ℕ ⊕ ℝ) := ultrafilterSumTopology p
  have hED : @ExtremallyDisconnected (ℕ ⊕ ℝ) t := extremallyDisconnected_ultrafilterSumTopology p
  have hZD : @ZeroDimensionalSpace (ℕ ⊕ ℝ) t := zeroDimensionalSpace_ultrafilterSumTopology p hp
  have hSR : @IsSemiregularSpace (ℕ ⊕ ℝ) t :=
    (@zeroDimensionalSpace_iff_isSemiregularSpace_of_extremallyDisconnected (ℕ ⊕ ℝ) t hED).mp hZD
  exact ⟨ℕ ⊕ ℝ, t, hED, hZD, hSR, isHurewiczSpace_ultrafilterSumTopology p,
    isMildlyHurewiczSpace_ultrafilterSumTopology p,
    not_isAlphaHurewiczSpace_ultrafilterSumTopology p,
    not_isSemiHurewiczSpace_ultrafilterSumTopology p⟩

variable (X) in
/-- A topological space $X$ is **$S$-paracompact** (Al-zoubi 2006) if every open cover
$\mathcal{U}$ of $X$ admits a locally finite semi-open cover $\mathcal{V}$ of $X$ that refines
$\mathcal{U}$. -/
def IsSParacompactSpace : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    ∃ 𝒱 : Set (Set X), (∀ V ∈ 𝒱, IsSemiOpen V) ∧ ⋃₀ 𝒱 = univ ∧
      (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧ LocallyFinite fun V : 𝒱 ↦ (V : Set X)

variable (X) in
theorem isSParacompactSpace_def :
    IsSParacompactSpace X =
      (∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
        ∃ 𝒱 : Set (Set X), (∀ V ∈ 𝒱, IsSemiOpen V) ∧ ⋃₀ 𝒱 = univ ∧
          (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧ LocallyFinite fun V : 𝒱 ↦ (V : Set X)) := by
  rfl

@[simp, grind =]
theorem isSParacompactSpace_iff :
    IsSParacompactSpace X ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
        ∃ 𝒱 : Set (Set X), (∀ V ∈ 𝒱, IsSemiOpen V) ∧ ⋃₀ 𝒱 = univ ∧
          (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧ LocallyFinite fun V : 𝒱 ↦ (V : Set X) :=
  Iff.rfl

/-- Every compact space is $S$-paracompact. -/
theorem isSParacompactSpace_of_compactSpace [CompactSpace X] : IsSParacompactSpace X := by
  rw [isSParacompactSpace_iff]; intro 𝒰 h𝒰 hcov
  obtain ⟨t, ht⟩ := CompactSpace.isCompact_univ.elim_finite_subcover (fun U : 𝒰 ↦ (U : Set X))
    (fun U ↦ h𝒰 U.1 U.2) (fun x _ ↦ by
      obtain ⟨U, hU𝒰, hxU⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ x)
      exact mem_iUnion.mpr ⟨⟨U, hU𝒰⟩, hxU⟩)
  let 𝒱 : Set (Set X) := Subtype.val '' (t : Set 𝒰)
  have : Finite 𝒱 := ((t.finite_toSet).image Subtype.val).to_subtype
  refine ⟨𝒱, ?_, ?_, ?_, locallyFinite_of_finite _⟩
  · rintro _ ⟨U, _, rfl⟩; exact (h𝒰 U.1 U.2).isSemiOpen
  · refine eq_univ_of_univ_subset (ht.trans fun x hx ↦ ?_)
    obtain ⟨U, hUt, hxU⟩ := mem_iUnion₂.mp hx; exact mem_sUnion.mpr ⟨U.1, ⟨U, hUt, rfl⟩, hxU⟩
  · rintro _ ⟨U, _, rfl⟩; exact ⟨U.1, U.2, Subset.rfl⟩

/-- Al-zoubi Theorem (`\cite{A}`, 2006): Every $S$-paracompact Hausdorff space $X$ is Stone
semiregular (`IsSemiregularSpace X`). -/
theorem IsSParacompactSpace.isSemiregularSpace [T2Space X] (hSP : IsSParacompactSpace X) :
    IsSemiregularSpace X := by
  classical
  rw [isSParacompactSpace_iff] at hSP; rw [isSemiregularSpace_iff]; intro x N hN
  obtain ⟨O, hON, hOo, hxO⟩ := mem_nhds_iff.mp hN
  have hsep : ∀ y : (Oᶜ : Set X), ∃ U W : Set X,
      IsOpen U ∧ IsOpen W ∧ x ∈ U ∧ (y : X) ∈ W ∧ Disjoint U W :=
    fun y ↦ t2_separation (fun hxy ↦ y.2 (hxy ▸ hxO))
  choose U W hUo hWo hxU hyW hUW using hsep
  let 𝒰 : Set (Set X) := insert O (range W)
  have h𝒰_open : ∀ A ∈ 𝒰, IsOpen A := by rintro _ (rfl | ⟨y, rfl⟩); exacts [hOo, hWo y]
  have h𝒰_cov : ⋃₀ 𝒰 = univ := eq_univ_iff_forall.mpr fun z ↦ by
    by_cases hz : z ∈ O
    · exact mem_sUnion.mpr ⟨O, mem_insert _ _, hz⟩
    · exact mem_sUnion.mpr ⟨W ⟨z, hz⟩, mem_insert_of_mem _ ⟨⟨z, hz⟩, rfl⟩, hyW ⟨z, hz⟩⟩
  obtain ⟨𝒱, h𝒱_semi, h𝒱_cov, h𝒱_ref, h𝒱_lf⟩ := hSP 𝒰 h𝒰_open h𝒰_cov
  let 𝒱₀ : Set 𝒱 := {V : 𝒱 | ¬ (V : Set X) ⊆ O}
  have hx_not_cl : ∀ V : 𝒱₀, x ∉ closure (V.1 : Set X) := fun V ↦ by
    obtain ⟨A, hA𝒰, hVA⟩ := h𝒱_ref V.1.1 V.1.2
    rcases hA𝒰 with rfl | ⟨y, rfl⟩
    · exact False.elim (V.2 hVA)
    · exact fun hxV ↦
        disjoint_left.mp ((hUW y).closure_right (hUo y)) (hxU y) (closure_mono hVA hxV)
  have hlf₀ : LocallyFinite (fun V : 𝒱₀ ↦ (V.1 : Set X)) :=
    LocallyFinite.comp_injective h𝒱_lf Subtype.val_injective
  have hlf_cl : closure (⋃ V : 𝒱₀, (V.1 : Set X)) = ⋃ V : 𝒱₀, closure (V.1 : Set X) :=
    LocallyFinite.closure_iUnion hlf₀
  let G : Set X := (closure (⋃ V : 𝒱₀, (V.1 : Set X)))ᶜ
  have hxG : x ∈ G := by
    dsimp [G]; rw [mem_compl_iff, hlf_cl, mem_iUnion]; rintro ⟨V, hxV⟩; exact hx_not_cl V hxV
  refine ⟨G, isClosed_closure.isOpen_compl.mem_nhds hxG, Subset.trans (fun z hz ↦ ?_) hON⟩
  obtain ⟨V, hV𝒱, hzV⟩ := mem_sUnion.mp (h𝒱_cov.symm ▸ mem_univ z); by_contra hzO
  let V₀ : 𝒱₀ := ⟨⟨V, hV𝒱⟩, fun hsub ↦ hzO (hsub hzV)⟩
  have hV_sub_Gc : V ⊆ Gᶜ := by
    dsimp [G]; rw [compl_compl]
    exact (subset_iUnion (fun W : 𝒱₀ ↦ (W.1 : Set X)) V₀).trans subset_closure
  have hdisj1 : Disjoint (interior V) G :=
    disjoint_compl_left.mono_left (interior_subset.trans hV_sub_Gc)
  have hdisj2 : Disjoint (interior V) (interior (closure G)) :=
    (hdisj1.closure_right isOpen_interior).mono_right interior_subset
  have hdisj3 : Disjoint V (interior (closure G)) :=
    (hdisj2.closure_left isOpen_interior).mono_left (isSemiOpen_iff.mp (h𝒱_semi V hV𝒱))
  exact disjoint_left.mp hdisj3 hzV hz

/-- Every extremally disconnected $S$-paracompact Hausdorff space $X$ is zero-dimensional. -/
theorem IsSParacompactSpace.zeroDimensionalSpace [ExtremallyDisconnected X] [T2Space X]
    (hSP : IsSParacompactSpace X) : ZeroDimensionalSpace X :=
  have := hSP.isSemiregularSpace
  zeroDimensionalSpace_iff_isSemiregularSpace_of_extremallyDisconnected.mpr inferInstance

/-- In an extremally disconnected $S$-paracompact Hausdorff space $X$, the Hurewicz, nearly
Hurewicz, almost Hurewicz, $\theta$-Hurewicz, and mildly Hurewicz properties `(3)–(7)` are all
equivalent. -/
theorem isHurewiczSpace_tfae_of_extremallyDisconnected_isSParacompactSpace
    [ExtremallyDisconnected X] [T2Space X] (hSP : IsSParacompactSpace X) :
    List.TFAE [IsHurewiczSpace X, IsNearlyHurewiczSpace X, IsAlmostHurewiczSpace X,
      IsThetaHurewiczSpace X, IsMildlyHurewiczSpace X] :=
  have := hSP.zeroDimensionalSpace
  isHurewiczSpace_tfae_of_zeroDimensionalSpace

/-- For any discrete space $D$, the Stone--Čech compactification $\beta D$ (`StoneCech D`) is an
extremally disconnected, compact, $S$-paracompact, Hausdorff, Stone semiregular, zero-dimensional,
and Hurewicz space. -/
theorem stoneCech_extremallyDisconnected_isSParacompact_isHurewicz
    (D : Type*) [TopologicalSpace D] [DiscreteTopology D] :
    ExtremallyDisconnected (StoneCech D) ∧ CompactSpace (StoneCech D) ∧
      IsSParacompactSpace (StoneCech D) ∧ T2Space (StoneCech D) ∧
      IsSemiregularSpace (StoneCech D) ∧ ZeroDimensionalSpace (StoneCech D) ∧
      IsHurewiczSpace (StoneCech D) := by
  have hED : ExtremallyDisconnected (StoneCech D) :=
    CompactT2.Projective.extremallyDisconnected StoneCech.projective
  have hSP : IsSParacompactSpace (StoneCech D) := isSParacompactSpace_of_compactSpace
  exact ⟨hED, inferInstance, hSP, inferInstance, hSP.isSemiregularSpace,
    hSP.zeroDimensionalSpace, isHurewiczSpace_of_sigmaCompactSpace⟩

private lemma stoneCechUnit_nat_injective : Function.Injective (stoneCechUnit : ℕ → StoneCech ℕ) :=
  fun m n h ↦ by
    let g : ℕ → Bool := fun k ↦ decide (k = m)
    let f : StoneCech ℕ → Bool := stoneCechExtend (continuous_of_discreteTopology (f := g))
    have hf_ext : ∀ k : ℕ, f (stoneCechUnit k) = g k := fun k ↦
      congrFun (stoneCechExtend_extends (continuous_of_discreteTopology (f := g))) k
    have hm : f (stoneCechUnit m) = true := (hf_ext m).trans (decide_eq_true rfl)
    have hn : f (stoneCechUnit n) = decide (n = m) := hf_ext n
    have hdec : decide (n = m) = true := by rw [← hn, ← h, hm]
    exact (of_decide_eq_true hdec).symm

private lemma isOpen_singleton_stoneCechUnit_nat (n : ℕ) :
    IsOpen ({stoneCechUnit n} : Set (StoneCech ℕ)) := by
  let g : ℕ → Bool := fun k ↦ decide (k = n)
  let f : StoneCech ℕ → Bool := stoneCechExtend (continuous_of_discreteTopology (f := g))
  have hf_cont : Continuous f := continuous_stoneCechExtend _
  have hf_ext : ∀ k : ℕ, f (stoneCechUnit k) = decide (k = n) := fun k ↦
    congrFun (stoneCechExtend_extends (continuous_of_discreteTopology (f := g))) k
  have heq : f ⁻¹' {true} = {stoneCechUnit n} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ by simp [hf_ext]⟩
    by_contra hne
    obtain ⟨U, V, hUo, _, hxU, hnV, hUV⟩ := t2_separation hne
    have hW_open : IsOpen (U ∩ f ⁻¹' {true}) :=
      hUo.inter ((isOpen_discrete {true}).preimage hf_cont)
    have hW_ne : (U ∩ f ⁻¹' {true}).Nonempty := ⟨x, hxU, hx⟩
    obtain ⟨_, ⟨hkU, hkf⟩, ⟨k, rfl⟩⟩ :=
      denseRange_stoneCechUnit.inter_open_nonempty _ hW_open hW_ne
    have hkn : k = n := of_decide_eq_true (by simpa [hf_ext] using hkf)
    exact disjoint_left.mp hUV hkU (hkn ▸ hnV)
  rw [← heq]
  exact (isOpen_discrete {true}).preimage hf_cont

private lemma not_countable_compl_range_stoneCechUnit_nat :
    ¬ ((range (stoneCechUnit : ℕ → StoneCech ℕ))ᶜ).Countable := by
  classical
  let F : FirstUncountableOrdinal → Filter (StoneCech ℕ) := fun α ↦
    Filter.map stoneCechUnit (Filter.cofinite ⊓ Filter.principal (luzinSeq α))
  have hF_neBot : ∀ α, (F α).NeBot := fun α ↦ by
    refine Filter.map_neBot_iff _ |>.mpr ?_
    rw [Filter.inf_principal_neBot_iff]
    intro S hS
    have hinf : (luzinSeq α).Infinite := isLuzinSeq_luzinSeq.infinite_apply α
    have hSc : Sᶜ.Finite := Filter.mem_cofinite.mp hS
    obtain ⟨n, hn1, hn2⟩ := (hinf.sdiff hSc).nonempty
    exact ⟨n, not_not.mp hn2, hn1⟩
  have hcl : ∀ α, ∃ p : StoneCech ℕ, ClusterPt p (F α) := fun α ↦ by
    have : (F α).NeBot := hF_neBot α
    obtain ⟨p, _, hp⟩ := CompactSpace.isCompact_univ.exists_clusterPt (f := F α)
      (Filter.le_principal_iff.mpr Filter.univ_mem)
    exact ⟨p, hp⟩
  choose p hp using hcl
  have hp_not_range : ∀ α, p α ∉ range (stoneCechUnit : ℕ → StoneCech ℕ) := by
    rintro α ⟨n, hn⟩
    have hmem : ({stoneCechUnit n} : Set (StoneCech ℕ)) ∈ 𝓝 (p α) :=
      hn ▸ (isOpen_singleton_stoneCechUnit_nat n).mem_nhds (mem_singleton _)
    have hcompl : ({stoneCechUnit n}ᶜ : Set (StoneCech ℕ)) ∈ F α := by
      rw [Filter.mem_map]
      refine Filter.mem_inf_of_left ?_
      refine Filter.mem_cofinite.mpr ((finite_singleton n).subset fun m hm ↦ ?_)
      simp only [mem_compl_iff, mem_preimage, not_not, mem_singleton_iff] at hm
      exact stoneCechUnit_nat_injective hm
    have hne := (clusterPt_iff_nonempty.mp (hp α)) hmem hcompl
    exact (disjoint_compl_right.inter_eq ▸ hne).ne_empty rfl
  have hp_inj : Function.Injective p := fun α β hEq ↦ by
    by_contra hne
    let g : ℕ → Bool := fun k ↦ decide (k ∈ luzinSeq α)
    let f : StoneCech ℕ → Bool := stoneCechExtend (continuous_of_discreteTopology (f := g))
    have hf_cont : Continuous f := continuous_stoneCechExtend _
    have hf_ext : ∀ k : ℕ, f (stoneCechUnit k) = decide (k ∈ luzinSeq α) := fun k ↦
      congrFun (stoneCechExtend_extends (continuous_of_discreteTopology (f := g))) k
    have hfa : f (p α) = true := by
      have hmemF : f ⁻¹' {true} ∈ F α := by
        rw [Filter.mem_map]
        refine Filter.mem_inf_of_right ?_
        intro k hk
        simp only [mem_preimage, mem_singleton_iff, hf_ext, decide_eq_true_eq]
        exact hk
      have hcl_mem : p α ∈ closure (f ⁻¹' {true}) :=
        mem_closure_iff_clusterPt.mpr ((hp α).mono (Filter.le_principal_iff.mpr hmemF))
      have hclosed : IsClosed (f ⁻¹' {true}) := (isClosed_discrete {true}).preimage hf_cont
      simpa [hclosed.closure_eq] using hcl_mem
    have hfb : f (p β) = false := by
      have hfin : (luzinSeq α ∩ luzinSeq β).Finite := isLuzinSeq_luzinSeq.finite_inter hne
      have hmemF : f ⁻¹' {false} ∈ F β := by
        rw [Filter.mem_map]
        have hcf : (luzinSeq α ∩ luzinSeq β)ᶜ ∈ Filter.cofinite :=
          Filter.mem_cofinite.mpr (by simpa using hfin)
        refine Filter.mem_of_superset
          (Filter.inter_mem (Filter.mem_inf_of_left hcf)
            (Filter.mem_inf_of_right (Filter.mem_principal_self (luzinSeq β))))
          fun k ⟨hk1, hk2⟩ ↦ ?_
        have hknot : k ∉ luzinSeq α := fun hka ↦ hk1 ⟨hka, hk2⟩
        simp only [mem_preimage, mem_singleton_iff, hf_ext, decide_eq_false_iff_not]
        exact hknot
      have hcl_mem : p β ∈ closure (f ⁻¹' {false}) :=
        mem_closure_iff_clusterPt.mpr ((hp β).mono (Filter.le_principal_iff.mpr hmemF))
      have hclosed : IsClosed (f ⁻¹' {false}) := (isClosed_discrete {false}).preimage hf_cont
      simpa [hclosed.closure_eq] using hcl_mem
    rw [hEq] at hfa
    exact Bool.noConfusion (hfa.symm.trans hfb)
  intro hcnt
  have hsub : range p ⊆ (range (stoneCechUnit : ℕ → StoneCech ℕ))ᶜ := by
    rintro _ ⟨α, rfl⟩; exact hp_not_range α
  have : Countable (range p) := (hcnt.mono hsub).to_subtype
  have hcnt_ord : Countable FirstUncountableOrdinal :=
    Function.Injective.countable (f := rangeFactorization p) fun _ _ hab ↦
      hp_inj (congrArg Subtype.val hab)
  have huniv : (univ : Set FirstUncountableOrdinal).Countable := to_countable univ
  obtain ⟨α, hα⟩ := countable_iff_bddAbove_firstUncountableOrdinal.mp huniv
  have hsucc : Order.succ α.1 < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt α.2
  exact not_lt_of_ge (hα (mem_univ ⟨Order.succ α.1, hsucc⟩))
    (Subtype.coe_lt_coe.mp (Order.lt_succ α.1))

/-- Counterexample to Corollary 2.9 and lines 198--201: the Stone--Čech
compactification $\beta\mathbb{N}$ (`StoneCech ℕ`) is not $\alpha$-Hurewicz, witnessed by the
$\alpha$-open cover $\{\mathrm{range}(\mathrm{stoneCechUnit}) \cup \{q\} \mid q \notin
\mathrm{range}(\mathrm{stoneCechUnit})\}$. -/
theorem not_isAlphaHurewiczSpace_stoneCech_nat : ¬ IsAlphaHurewiczSpace (StoneCech ℕ) := by
  rw [isAlphaHurewiczSpace_iff]
  intro h
  let U : Set (StoneCech ℕ) := range (stoneCechUnit : ℕ → StoneCech ℕ)
  have hUo : IsOpen U := by
    rw [show U = ⋃ n : ℕ, ({stoneCechUnit n} : Set (StoneCech ℕ)) by
      ext x; simp [U, eq_comm]]
    exact isOpen_iUnion isOpen_singleton_stoneCechUnit_nat
  have hclU : closure U = univ := denseRange_stoneCechUnit.closure_eq
  let A : (Uᶜ : Set (StoneCech ℕ)) → Set (StoneCech ℕ) := fun q ↦ U ∪ {q.1}
  have hA_alpha : ∀ q : (Uᶜ : Set (StoneCech ℕ)), IsAlphaOpen (A q) := fun q ↦ by
    rw [isAlphaOpen_iff_exists_isOpen]
    refine ⟨U, hUo, subset_union_left, ?_⟩
    rw [hclU, interior_univ]; exact subset_univ _
  have hUc_ne : Uᶜ.Nonempty := by
    by_contra hEmpty
    rw [not_nonempty_iff_eq_empty] at hEmpty
    exact not_countable_compl_range_stoneCechUnit_nat (hEmpty ▸ countable_empty)
  obtain ⟨q₀, hq₀⟩ := hUc_ne
  let 𝒜 : Set (Set (StoneCech ℕ)) := range A
  have h𝒜_cov : ⋃₀ 𝒜 = univ := eq_univ_iff_forall.mpr fun x ↦ by
    by_cases hx : x ∈ U
    · exact mem_sUnion.mpr ⟨A ⟨q₀, hq₀⟩, ⟨⟨q₀, hq₀⟩, rfl⟩, Or.inl hx⟩
    · exact mem_sUnion.mpr ⟨A ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, Or.inr rfl⟩
  obtain ⟨ℬ, hℬ, hevt⟩ := h (fun _ ↦ 𝒜) fun _ ↦ ⟨forall_mem_range.mpr hA_alpha, h𝒜_cov⟩
  have hfin_inter : ∀ k, (Uᶜ ∩ ⋃₀ ℬ k).Finite := fun k ↦ by
    have hbi : (⋃ B ∈ ℬ k, Uᶜ ∩ B).Finite :=
      (hℬ k).2.biUnion (t := fun B ↦ Uᶜ ∩ B) fun B hB ↦ by
        obtain ⟨q, rfl⟩ := (hℬ k).1 hB
        have heq : Uᶜ ∩ (U ∪ {q.1}) = {q.1} := by
          ext z; simp only [mem_inter_iff, mem_compl_iff, mem_union, mem_singleton_iff]
          exact ⟨fun ⟨hz, h⟩ ↦ h.resolve_left hz, fun h ↦ ⟨h.symm ▸ q.2, Or.inr h⟩⟩
        exact heq ▸ finite_singleton q.1
    exact hbi.subset fun z ⟨hz, B, hB, hzB⟩ ↦ mem_iUnion₂.mpr ⟨B, hB, hz, hzB⟩
  have hUc_cnt : Uᶜ.Countable :=
    (countable_iUnion fun k ↦ (hfin_inter k).countable).mono fun x hx ↦ by
      obtain ⟨k, hxk⟩ := (hevt x).exists; exact mem_iUnion.mpr ⟨k, hx, hxk⟩
  exact not_countable_compl_range_stoneCechUnit_nat hUc_cnt

/-- Counterexample to Corollary 2.9 and lines 198--201: the Stone--Čech
compactification $\beta\mathbb{N}$ (`StoneCech ℕ`) is not semi-Hurewicz. -/
theorem not_isSemiHurewiczSpace_stoneCech_nat : ¬ IsSemiHurewiczSpace (StoneCech ℕ) :=
  fun h ↦ not_isAlphaHurewiczSpace_stoneCech_nat h.isAlphaHurewiczSpace

/-- Counterexample to lines 198--201: the Stone--Čech compactification $\beta\mathbb{N}$
(`StoneCech ℕ`) is not Dorsett semi-regular (`IsDorsettSemiregularSpace`). -/
theorem not_isDorsettSemiregularSpace_stoneCech_nat :
    ¬ IsDorsettSemiregularSpace (StoneCech ℕ) := by
  intro hSR
  have hED : ExtremallyDisconnected (StoneCech ℕ) :=
    CompactT2.Projective.extremallyDisconnected StoneCech.projective
  have hM : IsMildlyHurewiczSpace (StoneCech ℕ) :=
    (isHurewiczSpace_of_sigmaCompactSpace : IsHurewiczSpace (StoneCech ℕ))
      |>.isThetaHurewiczSpace.isMildlyHurewiczSpace
  exact not_isSemiHurewiczSpace_stoneCech_nat (hM.isSemiHurewiczSpace hSR)

/-- Combined compact Hausdorff counterexample to Corollary 2.9 and lines
198--201: $\beta\mathbb{N}$ (`StoneCech ℕ`) is extremally disconnected, compact, $S$-paracompact,
Hausdorff, Stone semiregular, zero-dimensional, and Hurewicz (hence mildly Hurewicz), yet is
neither Dorsett semi-regular nor $\alpha$-Hurewicz nor semi-Hurewicz. -/
theorem stoneCech_nat_counterexample_corollary2_9_and_sParacompact :
    ExtremallyDisconnected (StoneCech ℕ) ∧ CompactSpace (StoneCech ℕ) ∧
      IsSParacompactSpace (StoneCech ℕ) ∧ T2Space (StoneCech ℕ) ∧
      IsSemiregularSpace (StoneCech ℕ) ∧ ZeroDimensionalSpace (StoneCech ℕ) ∧
      IsHurewiczSpace (StoneCech ℕ) ∧ IsMildlyHurewiczSpace (StoneCech ℕ) ∧
      ¬ IsDorsettSemiregularSpace (StoneCech ℕ) ∧
      ¬ IsAlphaHurewiczSpace (StoneCech ℕ) ∧ ¬ IsSemiHurewiczSpace (StoneCech ℕ) := by
  obtain ⟨hED, hC, hSP, hT2, hSR, hZD, hH⟩ :=
    stoneCech_extremallyDisconnected_isSParacompact_isHurewicz ℕ
  exact ⟨hED, hC, hSP, hT2, hSR, hZD, hH, hH.isThetaHurewiczSpace.isMildlyHurewiczSpace,
    not_isDorsettSemiregularSpace_stoneCech_nat, not_isAlphaHurewiczSpace_stoneCech_nat,
    not_isSemiHurewiczSpace_stoneCech_nat⟩

end Corollary2_9_And_SParacompactness

end Papers.arxiv_2307_00487
