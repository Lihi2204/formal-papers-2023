module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   Bastien Rivier, "Short Flip Sequences to Untangle Segments in the Plane", arXiv:2307.00853,
   https://arxiv.org/abs/2307.00853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00853.InsertionChoice
public import Papers.arxiv_2307_00853.RemovalOneInOneOut
public import Papers.arxiv_2307_00853.RemovalTwoInside
public import Papers.arxiv_2307_00853.RemovalTwoOutside
public import Papers.arxiv_2307_00853.RemovalInsertion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses

This module constructs concrete, crossing, non-degenerate planar multigraphs on explicit convex
quadrilaterals in `ℝ²` together with explicit interior and exterior points, witnessing the joint
hypotheses (and non-vacuity of the crossing configurations) of the headline theorems of
`arXiv:2307.00853`:

* Convex position & general position (`thm_convexI`, `thm_convexR`, `lem_farthestFirst`)
* Horizontally separated configurations (`thm_separatedI`, `thm_separatedRI`)
* Two points outside a convex (`thm_2OutsideR`, both `TTO` and `TTI` regimes)
* Two points inside a convex (`thm_2InsideR`)
* One point inside and one point outside (`thm_1Inside1OutsideR`)
* Near-convex matching untangling (`thm_nearConvexRI`)
-/

public section

namespace Papers.arxiv_2307_00853

open scoped RealInnerProductSpace

/-! ### General-Position and Separation Helpers -/

private theorem inAffineGeneralPosition_of_orient_ne_zero {P : Set Point}
    (hor : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → orient a b c ≠ 0) :
    EuclideanSpace.InAffineGeneralPosition P := by
  rw [EuclideanSpace.inAffineGeneralPosition_iff_forall_inner]
  intro v hv c s hs_sub hs_eq
  by_contra hgt; push Not at hgt
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h1 : 2 ≤ (s.erase a).card := by
    have := Finset.card_erase_add_one ha; omega
  obtain ⟨b, hb_er⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase a).card)
  have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
  have hb : b ∈ s := (Finset.mem_erase.mp hb_er).2
  have h2 : 1 ≤ ((s.erase a).erase b).card := by
    have := Finset.card_erase_add_one hb_er; omega
  obtain ⟨d, hd_er⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase a).erase b).card)
  have hdb : d ≠ b := (Finset.mem_erase.mp hd_er).1
  have hd_er' : d ∈ s.erase a := (Finset.mem_erase.mp hd_er).2
  have hda : d ≠ a := (Finset.mem_erase.mp hd_er').1
  have hd : d ∈ s := (Finset.mem_erase.mp hd_er').2
  have ha_eq := hs_eq a ha
  have hb_eq := hs_eq b hb
  have hd_eq := hs_eq d hd
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
    Fin.isValue] at ha_eq hb_eq hd_eq
  have h_or : orient a b d ≠ 0 :=
    hor a (hs_sub ha) b (hs_sub hb) d (hs_sub hd) hba.symm hda.symm hdb.symm
  rw [orient_eq] at h_or
  have hv0 : v 0 * ((b 0 - a 0) * (d 1 - a 1) - (b 1 - a 1) * (d 0 - a 0)) = 0 := by
    linear_combination (d 1 - a 1) * (hb_eq - ha_eq) - (b 1 - a 1) * (hd_eq - ha_eq)
  have hv1 : v 1 * ((b 0 - a 0) * (d 1 - a 1) - (b 1 - a 1) * (d 0 - a 0)) = 0 := by
    linear_combination -(d 0 - a 0) * (hb_eq - ha_eq) + (b 0 - a 0) * (hd_eq - ha_eq)
  have h0 : v 0 = 0 := (mul_eq_zero.mp hv0).resolve_right h_or
  have h1' : v 1 = 0 := (mul_eq_zero.mp hv1).resolve_right h_or
  apply hv; ext i
  fin_cases i
  · exact h0
  · exact h1'

private theorem notMem_convexHull_of_strict_sep {S : Set Point} {p v : Point} {c : ℝ}
    (hS : ∀ x ∈ S, inner ℝ v x ≤ c) (hp : c < inner ℝ v p) :
    p ∉ convexHull ℝ S := by
  intro hmem
  have hsub : convexHull ℝ S ⊆ {x : Point | inner ℝ v x ≤ c} := by
    refine convexHull_min hS ?_
    intro x hx y hy a b ha hb hab
    have hxc : inner ℝ v x ≤ c := hx
    have hyc : inner ℝ v y ≤ c := hy
    change inner ℝ v (a • x + b • y) ≤ c
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ v x + b * inner ℝ v y
        ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hxc ha)
          (mul_le_mul_of_nonneg_left hyc hb)
      _ = (a + b) * c := by ring
      _ = c := by rw [hab, one_mul]
  have hle : inner ℝ v p ≤ c := hsub hmem
  linarith

/-! ### Concrete Points and Convex Quadrilateral `C₄` -/

private abbrev mkPt (x y : ℝ) : Point := WithLp.toLp 2 ![x, y]

private abbrev pA : Point := mkPt 0 0
private abbrev pB : Point := mkPt 6 0
private abbrev pC : Point := mkPt 5 6
private abbrev pD : Point := mkPt 1 5
private abbrev qIn1 : Point := mkPt 2 2
private abbrev qIn2 : Point := mkPt 4 3
private abbrev qOut1 : Point := mkPt 3 (-2)
private abbrev qOut2 : Point := mkPt 8 (-1)
private abbrev qOut3 : Point := mkPt 3 8

private noncomputable def witC4 : Finset Point := {pA, pB, pC, pD}

private theorem mkPt_apply_zero (x y : ℝ) : (mkPt x y) 0 = x := rfl
private theorem mkPt_apply_one (x y : ℝ) : (mkPt x y) 1 = y := rfl

private theorem orient_mkPt (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    orient (mkPt x₁ y₁) (mkPt x₂ y₂) (mkPt x₃ y₃) =
      (x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁) := by
  simp [orient_eq, mkPt]

private theorem inner_mkPt (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (mkPt x₁ y₁) (mkPt x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
    Fin.isValue]
  change x₂ * x₁ + y₂ * y₁ = x₁ * x₂ + y₁ * y₂
  ring

private theorem mkPt_ne {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂ ∨ y₁ ≠ y₂) :
    mkPt x₁ y₁ ≠ mkPt x₂ y₂ := by
  intro heq
  rcases h with hx | hy
  · exact hx (congrArg (fun p : Point ↦ p 0) heq)
  · exact hy (congrArg (fun p : Point ↦ p 1) heq)

private theorem witC4_card : witC4.card = 4 := by
  dsimp only [witC4]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp
  · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨mkPt_ne (Or.inl (by norm_num)), mkPt_ne (Or.inl (by norm_num))⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
    exact ⟨mkPt_ne (Or.inl (by norm_num)), mkPt_ne (Or.inl (by norm_num)),
      mkPt_ne (Or.inl (by norm_num))⟩

private theorem witC4_convex : EuclideanGeometry.IsInConvexPosition witC4 := by
  rw [EuclideanGeometry.isInConvexPosition_iff]
  intro x hx
  simp only [witC4, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · refine notMem_convexHull_of_strict_sep (v := mkPt (-1) (-1)) (c := -6) ?_
      (by rw [inner_mkPt]; norm_num)
    rintro y ⟨hyC, hne⟩
    simp only [witC4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hyC
    rcases hyC with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [inner_mkPt]; norm_num
    · rw [inner_mkPt]; norm_num
    · rw [inner_mkPt]; norm_num
  · refine notMem_convexHull_of_strict_sep (v := mkPt 1 (-1)) (c := 0) ?_
      (by rw [inner_mkPt]; norm_num)
    rintro y ⟨hyC, hne⟩
    simp only [witC4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hyC
    rcases hyC with rfl | rfl | rfl | rfl
    · rw [inner_mkPt]; norm_num
    · exact absurd rfl hne
    · rw [inner_mkPt]; norm_num
    · rw [inner_mkPt]; norm_num
  · refine notMem_convexHull_of_strict_sep (v := mkPt 1 1) (c := 6) ?_
      (by rw [inner_mkPt]; norm_num)
    rintro y ⟨hyC, hne⟩
    simp only [witC4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hyC
    rcases hyC with rfl | rfl | rfl | rfl
    · rw [inner_mkPt]; norm_num
    · rw [inner_mkPt]; norm_num
    · exact absurd rfl hne
    · rw [inner_mkPt]; norm_num
  · refine notMem_convexHull_of_strict_sep (v := mkPt (-1) 1) (c := 1) ?_
      (by rw [inner_mkPt]; norm_num)
    rintro y ⟨hyC, hne⟩
    simp only [witC4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hyC
    rcases hyC with rfl | rfl | rfl | rfl
    · rw [inner_mkPt]; norm_num
    · rw [inner_mkPt]; norm_num
    · rw [inner_mkPt]; norm_num
    · exact absurd rfl hne

private theorem qIn1_mem_hull : qIn1 ∈ convexHull ℝ (witC4 : Set Point) := by
  have h1 : (5 / 9 : ℝ) • pA + (4 / 9 : ℝ) • pB ∈ convexHull ℝ (witC4 : Set Point) :=
    convex_convexHull ℝ _
      (subset_convexHull ℝ _ (by simp [witC4]))
      (subset_convexHull ℝ _ (by simp [witC4]))
      (by norm_num) (by norm_num) (by norm_num)
  have h2 : (3 / 5 : ℝ) • ((5 / 9 : ℝ) • pA + (4 / 9 : ℝ) • pB) + (2 / 5 : ℝ) • pD ∈
      convexHull ℝ (witC4 : Set Point) :=
    convex_convexHull ℝ _ h1 (subset_convexHull ℝ _ (by simp [witC4]))
      (by norm_num) (by norm_num) (by norm_num)
  have heq : (3 / 5 : ℝ) • ((5 / 9 : ℝ) • pA + (4 / 9 : ℝ) • pB) + (2 / 5 : ℝ) • pD = qIn1 := by
    ext i; fin_cases i
    · change (3 / 5 : ℝ) * ((5 / 9) * 0 + (4 / 9) * 6) + (2 / 5) * 1 = 2; norm_num
    · change (3 / 5 : ℝ) * ((5 / 9) * 0 + (4 / 9) * 0) + (2 / 5) * 5 = 2; norm_num
  rwa [← heq]

private theorem qIn2_mem_hull : qIn2 ∈ convexHull ℝ (witC4 : Set Point) := by
  have h1 : (1 / 2 : ℝ) • pA + (1 / 2 : ℝ) • pB ∈ convexHull ℝ (witC4 : Set Point) :=
    convex_convexHull ℝ _
      (subset_convexHull ℝ _ (by simp [witC4]))
      (subset_convexHull ℝ _ (by simp [witC4]))
      (by norm_num) (by norm_num) (by norm_num)
  have h2 : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • pA + (1 / 2 : ℝ) • pB) + (1 / 2 : ℝ) • pC ∈
      convexHull ℝ (witC4 : Set Point) :=
    convex_convexHull ℝ _ h1 (subset_convexHull ℝ _ (by simp [witC4]))
      (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • pA + (1 / 2 : ℝ) • pB) + (1 / 2 : ℝ) • pC = qIn2 := by
    ext i; fin_cases i
    · change (1 / 2 : ℝ) * ((1 / 2) * 0 + (1 / 2) * 6) + (1 / 2) * 5 = 4; norm_num
    · change (1 / 2 : ℝ) * ((1 / 2) * 0 + (1 / 2) * 0) + (1 / 2) * 6 = 3; norm_num
  rwa [← heq]

private theorem qOut1_notMem_hull : qOut1 ∉ convexHull ℝ (witC4 : Set Point) := by
  refine notMem_convexHull_of_strict_sep (v := mkPt 0 (-1)) (c := 0) ?_
    (by rw [inner_mkPt]; norm_num)
  intro y hy
  simp only [witC4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> (rw [inner_mkPt]; norm_num)

private theorem qOut2_notMem_hull : qOut2 ∉ convexHull ℝ (witC4 : Set Point) := by
  refine notMem_convexHull_of_strict_sep (v := mkPt 0 (-1)) (c := 0) ?_
    (by rw [inner_mkPt]; norm_num)
  intro y hy
  simp only [witC4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> (rw [inner_mkPt]; norm_num)

private theorem qOut3_notMem_hull : qOut3 ∉ convexHull ℝ (witC4 : Set Point) := by
  refine notMem_convexHull_of_strict_sep (v := mkPt 0 1) (c := 6) ?_
    (by rw [inner_mkPt]; norm_num)
  intro y hy
  simp only [witC4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> (rw [inner_mkPt]; norm_num)

private theorem genPos_C4_pair {u v : Point}
    (hu : ∀ a ∈ witC4, ∀ b ∈ witC4, a ≠ b → orient u a b ≠ 0)
    (hv : ∀ a ∈ witC4, ∀ b ∈ witC4, a ≠ b → orient v a b ≠ 0)
    (huv : ∀ a ∈ witC4, orient u v a ≠ 0) :
    EuclideanSpace.InAffineGeneralPosition ((witC4 ∪ {u, v} : Finset Point) : Set Point) := by
  refine inAffineGeneralPosition_of_orient_ne_zero ?_
  intro a ha b hb c hc hab hac hbc
  have hC4 : ∀ x ∈ witC4, ∀ y ∈ witC4, ∀ z ∈ witC4,
      x ≠ y → x ≠ z → y ≠ z → orient x y z ≠ 0 := by
    intro x hx y hy z hz hxy hxz hyz
    simp only [witC4, Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | exact absurd rfl hxz
      | exact absurd rfl hyz
      | (rw [orient_mkPt]; norm_num)
  have hsym : ∀ x y z : Point, orient x y z ≠ 0 →
      orient x z y ≠ 0 ∧ orient y x z ≠ 0 ∧ orient y z x ≠ 0 ∧
        orient z x y ≠ 0 ∧ orient z y x ≠ 0 := by
    intro x y z h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [orient_swap_right]; exact neg_ne_zero.mpr h
    · rw [orient_swap_left]; exact neg_ne_zero.mpr h
    · rw [orient_cycle]; exact h
    · rw [orient_cycle, orient_cycle]; exact h
    · rw [orient_swap_left, orient_cycle]; exact neg_ne_zero.mpr h
  simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  rcases ha with haC | rfl | rfl <;>
    rcases hb with hbC | rfl | rfl <;>
    rcases hc with hcC | rfl | rfl
  · exact hC4 a haC b hbC c hcC hab hac hbc
  · exact (hsym _ _ _ (hu a haC b hbC hab)).2.2.1
  · exact (hsym _ _ _ (hv a haC b hbC hab)).2.2.1
  · exact (hsym _ _ _ (hu a haC c hcC hac)).2.1
  · exact absurd rfl hbc
  · exact (hsym _ _ _ (huv a haC)).2.2.2.1
  · exact (hsym _ _ _ (hv a haC c hcC hac)).2.1
  · exact (hsym _ _ _ (huv a haC)).2.2.2.2
  · exact absurd rfl hbc
  · exact hu b hbC c hcC hbc
  · exact absurd rfl hac
  · exact (hsym _ _ _ (huv b hbC)).1
  · exact absurd rfl hab
  · exact absurd rfl hab
  · exact absurd rfl hab
  · exact huv c hcC
  · exact absurd rfl hac
  · exact absurd rfl hbc
  · exact hv b hbC c hcC hbc
  · exact (hsym _ _ _ (huv b hbC)).2.2.1
  · exact absurd rfl hac
  · exact (hsym _ _ _ (huv c hcC)).2.1
  · exact absurd rfl hbc
  · exact absurd rfl hac
  · exact absurd rfl hab
  · exact absurd rfl hab
  · exact absurd rfl hab

private theorem orient_witC4_ne {u : Point}
    (h1 : orient u pA pB ≠ 0) (h2 : orient u pA pC ≠ 0) (h3 : orient u pA pD ≠ 0)
    (h4 : orient u pB pC ≠ 0) (h5 : orient u pB pD ≠ 0) (h6 : orient u pC pD ≠ 0) :
    ∀ a ∈ witC4, ∀ b ∈ witC4, a ≠ b → orient u a b ≠ 0 := by
  intro a ha b hb hab
  simp only [witC4, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  · exact absurd rfl hab
  · exact h1
  · exact h2
  · exact h3
  · rw [orient_swap_right]; exact neg_ne_zero.mpr h1
  · exact absurd rfl hab
  · exact h4
  · exact h5
  · rw [orient_swap_right]; exact neg_ne_zero.mpr h2
  · rw [orient_swap_right]; exact neg_ne_zero.mpr h4
  · exact absurd rfl hab
  · exact h6
  · rw [orient_swap_right]; exact neg_ne_zero.mpr h3
  · rw [orient_swap_right]; exact neg_ne_zero.mpr h5
  · rw [orient_swap_right]; exact neg_ne_zero.mpr h6
  · exact absurd rfl hab

private theorem orient_pair_witC4_ne {u v : Point}
    (hA : orient u v pA ≠ 0) (hB : orient u v pB ≠ 0)
    (hC : orient u v pC ≠ 0) (hD : orient u v pD ≠ 0) :
    ∀ a ∈ witC4, orient u v a ≠ 0 := by
  intro a ha
  simp only [witC4, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact hA
  · exact hB
  · exact hC
  · exact hD

private theorem orient_qIn1_C4 : ∀ a ∈ witC4, ∀ b ∈ witC4, a ≠ b → orient qIn1 a b ≠ 0 :=
  orient_witC4_ne (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)
    (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)
    (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)

private theorem orient_qIn2_C4 : ∀ a ∈ witC4, ∀ b ∈ witC4, a ≠ b → orient qIn2 a b ≠ 0 :=
  orient_witC4_ne (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)
    (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)
    (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)

private theorem orient_qOut1_C4 : ∀ a ∈ witC4, ∀ b ∈ witC4, a ≠ b → orient qOut1 a b ≠ 0 :=
  orient_witC4_ne (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)
    (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)
    (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)

private theorem orient_qOut2_C4 : ∀ a ∈ witC4, ∀ b ∈ witC4, a ≠ b → orient qOut2 a b ≠ 0 :=
  orient_witC4_ne (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)
    (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)
    (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)

private theorem orient_qOut3_C4 : ∀ a ∈ witC4, ∀ b ∈ witC4, a ≠ b → orient qOut3 a b ≠ 0 :=
  orient_witC4_ne (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)
    (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)
    (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)

private theorem genPos_C4_in2 :
    EuclideanSpace.InAffineGeneralPosition ((witC4 ∪ {qIn1, qIn2} : Finset Point) : Set Point) :=
  genPos_C4_pair orient_qIn1_C4 orient_qIn2_C4
    (orient_pair_witC4_ne (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)
      (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num))

private theorem genPos_C4_outTTO :
    EuclideanSpace.InAffineGeneralPosition
      ((witC4 ∪ {qOut1, qOut2} : Finset Point) : Set Point) :=
  genPos_C4_pair orient_qOut1_C4 orient_qOut2_C4
    (orient_pair_witC4_ne (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)
      (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num))

private theorem genPos_C4_outTTI :
    EuclideanSpace.InAffineGeneralPosition
      ((witC4 ∪ {qOut1, qOut3} : Finset Point) : Set Point) :=
  genPos_C4_pair orient_qOut1_C4 orient_qOut3_C4
    (orient_pair_witC4_ne (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)
      (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num))

private theorem genPos_C4_inOut :
    EuclideanSpace.InAffineGeneralPosition
      ((witC4 ∪ {qOut1, qIn1} : Finset Point) : Set Point) :=
  genPos_C4_pair orient_qOut1_C4 orient_qIn1_C4
    (orient_pair_witC4_ne (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num)
      (by rw [orient_mkPt]; norm_num) (by rw [orient_mkPt]; norm_num))

/-! ### Non-Degenerate Joint-Hypothesis Witnesses for Headline Theorems -/

/-- Non-degenerate crossing witness for **Theorems 2.1 (`thm_convexI`) and 3.1 (`thm_convexR`)**:
a concrete 4-vertex convex quadrilateral with crossing diagonals `s(pA, pC)` and `s(pB, pD)`
(`¬ CrossingFree S`), satisfying all hypotheses and producing concrete untangle bounds. -/
theorem witness_convex_crossing :
    ∃ (C : Finset Point) (S : Multiset (Sym2 Point)),
      C.card = 4 ∧ S.card = 2 ∧
      EuclideanGeometry.IsInConvexPosition C ∧
      IsValidMultigraph C S ∧
      ¬ CrossingFree S ∧
      UntangleI S (3 * (S.card * (Nat.log 2 (max 1 C.card) + 1))) ∧
      UntangleR S (S.card * (Nat.log 2 (max 1 C.card) + 1)) := by
  have hv : IsValidMultigraph witC4 (s(pA, pC) ::ₘ s(pB, pD) ::ₘ 0) := by
    rw [isValidMultigraph_iff]
    refine ⟨genPos_C4_in2.subset (Finset.coe_subset.mpr Finset.subset_union_left), fun s hs ↦ ?_⟩
    rcases Multiset.mem_cons.mp hs with rfl | hs'
    · refine ⟨Sym2.mk_isDiag_iff.not.mpr (mkPt_ne (Or.inl (by norm_num))), fun x hx ↦ ?_⟩
      simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [witC4]
    · rw [Multiset.mem_singleton.mp hs']
      refine ⟨Sym2.mk_isDiag_iff.not.mpr (mkPt_ne (Or.inl (by norm_num))), fun x hx ↦ ?_⟩
      simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [witC4]
  refine ⟨witC4, s(pA, pC) ::ₘ s(pB, pD) ::ₘ 0, witC4_card, rfl, witC4_convex, hv, ?_,
    thm_convexI witC4_convex hv, thm_convexR witC4_convex hv⟩
  intro hcf
  have hcr : SegCross s(pA, pC) s(pB, pD) := by
    rw [segCross_mk, properCross_iff]
    refine ⟨?_, ?_⟩ <;> (rw [orient_mkPt, orient_mkPt]; norm_num)
  exact crossingFree_iff.mp hcf _ (by simp) _ (by simp) hcr

/-- Non-degenerate crossing witness for **Theorem 3.4 (`thm_2OutsideR`)** in BOTH regimes:
`TTO` (`Disjoint (openSegment ℝ q q') (convexHull ℝ C)`) with a crossing `CTO/CTI` pair, and
`TTI` (`(openSegment ℝ q q' ∩ convexHull ℝ C).Nonempty`) with a crossing `TT × CC` pair. -/
theorem witness_twoOutsideR_TTO_and_TTI :
    (∃ (C T P : Finset Point) (q q' : Point) (S : Multiset (Sym2 Point)),
      C.card = 4 ∧ T = {q, q'} ∧ T.card = 2 ∧ P = C ∪ T ∧
      EuclideanGeometry.IsInConvexPosition C ∧
      (∀ x ∈ T, x ∉ convexHull ℝ (C : Set Point)) ∧
      IsValidMultigraph P S ∧ ¬ CrossingFree S ∧
      Disjoint (openSegment ℝ q q') (convexHull ℝ (C : Set Point)) ∧
      UntangleR S (14 * 2 ^ (degSum T S) * (S.card * (Nat.log 2 (max 1 (2 * S.card)) + 1)))) ∧
    (∃ (C T P : Finset Point) (q q' : Point) (S : Multiset (Sym2 Point)),
      C.card = 4 ∧ T = {q, q'} ∧ T.card = 2 ∧ P = C ∪ T ∧
      EuclideanGeometry.IsInConvexPosition C ∧
      (∀ x ∈ T, x ∉ convexHull ℝ (C : Set Point)) ∧
      IsValidMultigraph P S ∧ ¬ CrossingFree S ∧
      (openSegment ℝ q q' ∩ convexHull ℝ (C : Set Point)).Nonempty ∧
      UntangleR S (14 * 2 ^ (degSum T S) * (S.card * (Nat.log 2 (max 1 (2 * S.card)) + 1)))) := by
  constructor
  · have hT_card : ({qOut1, qOut2} : Finset Point).card = 2 := by
      rw [Finset.card_pair (mkPt_ne (Or.inl (by norm_num)))]
    have hv : IsValidMultigraph (witC4 ∪ {qOut1, qOut2})
        (s(qOut1, pC) ::ₘ s(qOut2, pD) ::ₘ s(pA, pB) ::ₘ 0) := by
      rw [isValidMultigraph_iff]
      refine ⟨genPos_C4_outTTO, fun s hs ↦ ?_⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs'
      · refine ⟨Sym2.mk_isDiag_iff.not.mpr (mkPt_ne (Or.inl (by norm_num))), fun x hx ↦ ?_⟩
        simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [witC4]
      · rcases Multiset.mem_cons.mp hs' with rfl | hs''
        · refine ⟨Sym2.mk_isDiag_iff.not.mpr (mkPt_ne (Or.inl (by norm_num))), fun x hx ↦ ?_⟩
          simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [witC4]
        · rw [Multiset.mem_singleton.mp hs'']
          refine ⟨Sym2.mk_isDiag_iff.not.mpr (mkPt_ne (Or.inl (by norm_num))), fun x hx ↦ ?_⟩
          simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [witC4]
    have hT_out : ∀ q ∈ ({qOut1, qOut2} : Finset Point), q ∉ convexHull ℝ (witC4 : Set Point) := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact qOut1_notMem_hull
      · exact qOut2_notMem_hull
    refine ⟨witC4, {qOut1, qOut2}, witC4 ∪ {qOut1, qOut2}, qOut1, qOut2,
      s(qOut1, pC) ::ₘ s(qOut2, pD) ::ₘ s(pA, pB) ::ₘ 0,
      witC4_card, rfl, hT_card, rfl, witC4_convex, hT_out, hv, ?_, ?_,
      thm_2OutsideR witC4_convex rfl hT_out (by omega)
        (d := fun n ↦ n * (Nat.log 2 (max 1 (2 * n)) + 1)) isConvexUntangleBoundR_nlogn
        hv le_rfl⟩
    · intro hcf
      have hcr : SegCross s(qOut1, pC) s(qOut2, pD) := by
        rw [segCross_mk, properCross_iff]
        refine ⟨?_, ?_⟩ <;> (rw [orient_mkPt, orient_mkPt]; norm_num)
      exact crossingFree_iff.mp hcf _ (by simp) _ (by simp) hcr
    · rw [Set.disjoint_left]
      rintro x ⟨a, b, ha, hb, hsum, rfl⟩ hx_hull
      refine notMem_convexHull_of_strict_sep (v := mkPt 0 (-1)) (c := 0) ?_ ?_ hx_hull
      · intro y hy
        simp only [witC4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> (rw [inner_mkPt]; norm_num)
      · rw [inner_add_right, inner_smul_right, inner_smul_right, inner_mkPt, inner_mkPt]
        nlinarith
  · have hT_card : ({qOut1, qOut3} : Finset Point).card = 2 := by
      rw [Finset.card_pair (mkPt_ne (Or.inr (by norm_num)))]
    have hv : IsValidMultigraph (witC4 ∪ {qOut1, qOut3})
        (s(qOut1, qOut3) ::ₘ s(pA, pB) ::ₘ 0) := by
      rw [isValidMultigraph_iff]
      refine ⟨genPos_C4_outTTI, fun s hs ↦ ?_⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs'
      · refine ⟨Sym2.mk_isDiag_iff.not.mpr (mkPt_ne (Or.inr (by norm_num))), fun x hx ↦ ?_⟩
        simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp
      · rw [Multiset.mem_singleton.mp hs']
        refine ⟨Sym2.mk_isDiag_iff.not.mpr (mkPt_ne (Or.inl (by norm_num))), fun x hx ↦ ?_⟩
        simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [witC4]
    have hT_out : ∀ q ∈ ({qOut1, qOut3} : Finset Point), q ∉ convexHull ℝ (witC4 : Set Point) := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact qOut1_notMem_hull
      · exact qOut3_notMem_hull
    refine ⟨witC4, {qOut1, qOut3}, witC4 ∪ {qOut1, qOut3}, qOut1, qOut3,
      s(qOut1, qOut3) ::ₘ s(pA, pB) ::ₘ 0,
      witC4_card, rfl, hT_card, rfl, witC4_convex, hT_out, hv, ?_, ?_,
      thm_2OutsideR witC4_convex rfl hT_out (by omega)
        (d := fun n ↦ n * (Nat.log 2 (max 1 (2 * n)) + 1)) isConvexUntangleBoundR_nlogn
        hv le_rfl⟩
    · intro hcf
      have hcr : SegCross s(qOut1, qOut3) s(pA, pB) := by
        rw [segCross_mk, properCross_iff]
        refine ⟨?_, ?_⟩ <;> (rw [orient_mkPt, orient_mkPt]; norm_num)
      exact crossingFree_iff.mp hcf _ (by simp) _ (by simp) hcr
    · refine ⟨mkPt 3 3, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩, ?_⟩
      · ext i; fin_cases i
        · change (1 / 2 : ℝ) * 3 + (1 / 2) * 3 = 3; norm_num
        · change (1 / 2 : ℝ) * (-2) + (1 / 2) * 8 = 3; norm_num
      · have h1 : (5 / 6 : ℝ) • pA + (1 / 6 : ℝ) • pB ∈ convexHull ℝ (witC4 : Set Point) :=
          convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp [witC4]))
            (subset_convexHull ℝ _ (by simp [witC4])) (by norm_num) (by norm_num) (by norm_num)
        have h2 : (1 / 2 : ℝ) • ((5 / 6 : ℝ) • pA + (1 / 6 : ℝ) • pB) + (1 / 2 : ℝ) • pC ∈
            convexHull ℝ (witC4 : Set Point) :=
          convex_convexHull ℝ _ h1 (subset_convexHull ℝ _ (by simp [witC4]))
            (by norm_num) (by norm_num) (by norm_num)
        have heq : (1 / 2 : ℝ) • ((5 / 6 : ℝ) • pA + (1 / 6 : ℝ) • pB) + (1 / 2 : ℝ) • pC =
            mkPt 3 3 := by
          ext i; fin_cases i
          · change (1 / 2 : ℝ) * ((5 / 6) * 0 + (1 / 6) * 6) + (1 / 2) * 5 = 3; norm_num
          · change (1 / 2 : ℝ) * ((5 / 6) * 0 + (1 / 6) * 0) + (1 / 2) * 6 = 3; norm_num
        rwa [← heq]

/-- Non-degenerate crossing witness for **Theorem 3.5 (`thm_2InsideR`)** and
**Theorem 3.7 (`thm_1Inside1OutsideR`)**. -/
theorem witness_twoInside_and_oneInOneOut :
    (∃ (C P : Finset Point) (q q' : Point) (S : Multiset (Sym2 Point)),
      C.card = 4 ∧ P = C ∪ {q, q'} ∧
      EuclideanGeometry.IsInConvexPosition C ∧
      q ∈ convexHull ℝ (C : Set Point) ∧ q' ∈ convexHull ℝ (C : Set Point) ∧
      IsValidMultigraph P S ∧ ¬ CrossingFree S ∧
      UntangleR S (3 * (S.card * (Nat.log 2 (max 1 (2 * S.card)) + 1)) +
        10 * tSegCount {q, q'} S * S.card)) ∧
    (∃ (C P : Finset Point) (q q' : Point) (S : Multiset (Sym2 Point)),
      C.card = 4 ∧ P = C ∪ {q, q'} ∧
      EuclideanGeometry.IsInConvexPosition C ∧
      q ∉ convexHull ℝ (C : Set Point) ∧ q' ∈ convexHull ℝ (C : Set Point) ∧
      IsValidMultigraph P S ∧ ¬ CrossingFree S ∧
      UntangleR S ((S.card * (Nat.log 2 (max 1 (2 * S.card)) + 1)) +
        4 * (tSegCount {q, q'} S) ^ 2 * S.card)) := by
  constructor
  · have hv : IsValidMultigraph (witC4 ∪ {qIn1, qIn2})
        (s(qIn1, pC) ::ₘ s(qIn2, pD) ::ₘ s(pB, pD) ::ₘ 0) := by
      rw [isValidMultigraph_iff]
      refine ⟨genPos_C4_in2, fun s hs ↦ ?_⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs'
      · refine ⟨Sym2.mk_isDiag_iff.not.mpr (mkPt_ne (Or.inl (by norm_num))), fun x hx ↦ ?_⟩
        simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [witC4]
      · rcases Multiset.mem_cons.mp hs' with rfl | hs''
        · refine ⟨Sym2.mk_isDiag_iff.not.mpr (mkPt_ne (Or.inl (by norm_num))), fun x hx ↦ ?_⟩
          simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [witC4]
        · rw [Multiset.mem_singleton.mp hs'']
          refine ⟨Sym2.mk_isDiag_iff.not.mpr (mkPt_ne (Or.inl (by norm_num))), fun x hx ↦ ?_⟩
          simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [witC4]
    refine ⟨witC4, witC4 ∪ {qIn1, qIn2}, qIn1, qIn2,
      s(qIn1, pC) ::ₘ s(qIn2, pD) ::ₘ s(pB, pD) ::ₘ 0,
      witC4_card, rfl, witC4_convex, qIn1_mem_hull, qIn2_mem_hull, hv, ?_,
      thm_2InsideR witC4_convex qIn1_mem_hull qIn2_mem_hull rfl hv
        (d := fun n ↦ n * (Nat.log 2 (max 1 (2 * n)) + 1)) isConvexUntangleBoundR_nlogn⟩
    intro hcf
    have hcr : SegCross s(qIn1, pC) s(pB, pD) := by
      rw [segCross_mk, properCross_iff]
      refine ⟨?_, ?_⟩ <;> (rw [orient_mkPt, orient_mkPt]; norm_num)
    exact crossingFree_iff.mp hcf _ (by simp) _ (by simp) hcr
  · have hv : IsValidMultigraph (witC4 ∪ {qOut1, qIn1})
        (s(qOut1, pC) ::ₘ s(qIn1, pB) ::ₘ 0) := by
      rw [isValidMultigraph_iff]
      refine ⟨genPos_C4_inOut, fun s hs ↦ ?_⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs'
      · refine ⟨Sym2.mk_isDiag_iff.not.mpr (mkPt_ne (Or.inl (by norm_num))), fun x hx ↦ ?_⟩
        simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [witC4]
      · rw [Multiset.mem_singleton.mp hs']
        refine ⟨Sym2.mk_isDiag_iff.not.mpr (mkPt_ne (Or.inl (by norm_num))), fun x hx ↦ ?_⟩
        simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [witC4]
    refine ⟨witC4, witC4 ∪ {qOut1, qIn1}, qOut1, qIn1, s(qOut1, pC) ::ₘ s(qIn1, pB) ::ₘ 0,
      witC4_card, rfl, witC4_convex, qOut1_notMem_hull, qIn1_mem_hull, hv, ?_,
      thm_1Inside1OutsideR witC4_convex qOut1_notMem_hull qIn1_mem_hull rfl
        (d := fun n ↦ n * (Nat.log 2 (max 1 (2 * n)) + 1)) isConvexUntangleBoundR_nlogn hv⟩
    intro hcf
    have hcr : SegCross s(qOut1, pC) s(qIn1, pB) := by
      rw [segCross_mk, properCross_iff]
      refine ⟨?_, ?_⟩ <;> (rw [orient_mkPt, orient_mkPt]; norm_num)
    exact crossingFree_iff.mp hcf _ (by simp) _ (by simp) hcr

/-- Non-degenerate crossing matching witness for **Theorem 2.2 (`thm_separatedI`)**,
**Theorem 4.1 (`thm_separatedRI`)**, and **Theorem 4.3 (`thm_nearConvexRI`)**. -/
theorem witness_separated_and_nearConvex :
    ∃ (T₁ C T₂ P : Finset Point) (S : Multiset (Sym2 Point)),
      C.card = 4 ∧ T₁.card = 1 ∧ T₂.card = 1 ∧
      P = C ∪ T₁ ∪ T₂ ∧
      EuclideanGeometry.IsInConvexPosition C ∧
      HorizontallySeparated T₁ C T₂ ∧
      IsValidMultigraph P S ∧ IsMatching S ∧ ¬ CrossingFree S ∧
      UntangleI S (3 * ((tSegCount (T₁ ∪ T₂) S * P.card + S.card) *
        (Nat.log 2 (2 * max 1 C.card) + 1))) ∧
      UntangleRI S (S.card + tSegCount (T₁ ∪ T₂) S * P.card) ∧
      UntangleRI S (S.card + 35 * (T₁ ∪ T₂).card ^ 3 * S.card) := by
  have hP_eq : witC4 ∪ {qOut3} ∪ {qOut1} = witC4 ∪ {qOut1, qOut3} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hv : IsValidMultigraph (witC4 ∪ {qOut3} ∪ {qOut1})
      (s(qOut1, qOut3) ::ₘ s(pA, pB) ::ₘ 0) := by
    rw [hP_eq, isValidMultigraph_iff]
    refine ⟨genPos_C4_outTTI, fun s hs ↦ ?_⟩
    rcases Multiset.mem_cons.mp hs with rfl | hs'
    · refine ⟨Sym2.mk_isDiag_iff.not.mpr (mkPt_ne (Or.inr (by norm_num))), fun x hx ↦ ?_⟩
      simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp
    · rw [Multiset.mem_singleton.mp hs']
      refine ⟨Sym2.mk_isDiag_iff.not.mpr (mkPt_ne (Or.inl (by norm_num))), fun x hx ↦ ?_⟩
      simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp [witC4]
  have hsep : HorizontallySeparated {qOut3} witC4 {qOut1} := by
    rw [horizontallySeparated_iff]
    refine ⟨7, -1, by norm_num, ?_, ?_, ?_⟩
    · intro p hp; simp only [Finset.mem_singleton] at hp; rw [hp, mkPt_apply_one]; norm_num
    · intro p hp
      simp only [witC4, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> (rw [mkPt_apply_one]; norm_num)
    · intro p hp; simp only [Finset.mem_singleton] at hp; rw [hp, mkPt_apply_one]; norm_num
  have hM : IsMatching (s(qOut1, qOut3) ::ₘ s(pA, pB) ::ₘ 0) := by
    rw [isMatching_iff_vertexDegree_le_one]
    intro p
    rw [vertexDegree_cons, vertexDegree_cons, vertexDegree_zero]
    by_cases h1 : p ∈ s(qOut1, qOut3) <;> by_cases h2 : p ∈ s(pA, pB)
    · exfalso
      simp only [Sym2.mem_iff] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact mkPt_ne (Or.inl (by norm_num)) h
      · exact mkPt_ne (Or.inl (by norm_num)) h
      · exact mkPt_ne (Or.inl (by norm_num)) h
      · exact mkPt_ne (Or.inl (by norm_num)) h
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hTout : ∀ q ∈ ({qOut3} ∪ {qOut1} : Finset Point),
      q ∉ convexHull ℝ (witC4 : Set Point) := by
    intro q hq
    simp only [Finset.mem_union, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact qOut3_notMem_hull
    · exact qOut1_notMem_hull
  refine ⟨{qOut3}, witC4, {qOut1}, witC4 ∪ {qOut3} ∪ {qOut1},
    s(qOut1, qOut3) ::ₘ s(pA, pB) ::ₘ 0,
    witC4_card, rfl, rfl, rfl, witC4_convex, hsep, hv, hM, ?_,
    thm_separatedI rfl witC4_convex hsep hv,
    thm_separatedRI witC4_convex rfl hsep hv,
    thm_nearConvexRI witC4_convex (by rw [Finset.union_assoc]) hTout hv hM⟩
  intro hcf
  have hcr : SegCross s(qOut1, qOut3) s(pA, pB) := by
    rw [segCross_mk, properCross_iff]
    refine ⟨?_, ?_⟩ <;> (rw [orient_mkPt, orient_mkPt]; norm_num)
  exact crossingFree_iff.mp hcf _ (by simp) _ (by simp) hcr

end Papers.arxiv_2307_00853
