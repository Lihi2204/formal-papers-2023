module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason DiCicco, Henry Poskanzer, Daniel
   Reichman, "Inoculation strategies for bounded degree graphs", arXiv:2304.12303,
   https://arxiv.org/abs/2304.12303. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import Papers.arxiv_2304_12303.Defs
public import Papers.arxiv_2304_12303.PlanarSeparator

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_12303.TopPlanarBridge

/-!
# Price of Anarchy Lower Bounds for Planar Graphs and Trees

Formalizes Appendix A.1 (`main.tex:536-547, 557-584`) and Appendix A.2 (`main.tex:587-626`) of
Mason DiCicco, Henry Poskanzer, and Daniel Reichman, *Inoculation strategies for bounded degree
graphs* (`arXiv:2304.12303`).

## Main results

* `inoculationPoA_ge_of_isWagnerPlanar`, `inoculationPoA_ge_of_isTopologicallyPlanar`:
  **Theorem `th:planarLB`** (`main.tex:536-539, 572-584`) proving `PoA(G) = Ω(n^{1/3})` for every
  connected planar graph `G` when `C ≥ L > 0`.
* `exists_tree_centroid`: **Theorem `th:jordanTree`** (`main.tex:591-594`, Jordan 1869), recalled
  directly from `SimpleGraph.IsTree.exists_centroid_branch_le_half` in
  `PaperLib.Combinatorics.SimpleGraph.TreeSplitting`.
* `exists_tree_split_sqrt`: **Lemma `lemma:trees`** (`main.tex:596-609`) showing that every
  `n`-vertex tree can be split into components of size at most `√n` by removing at most `2 √n`
  nodes.
* `inoculationPoA_ge_of_isTree`: **Theorem `th:treeLB`** (`main.tex:544-547, 620-626`) proving
  `PoA(T) ≥ (L / (2 C + L)) * √n` for every tree `T` when `C ≥ L > 0`.
-/

public section

namespace Papers.arxiv_2304_12303

open Finset SimpleGraph

section PlanarLowerBound

private lemma isWagnerPlanar_induce' {V : Type*} {G : SimpleGraph V} (hW : G.IsWagnerPlanar)
    (S : Set V) : (G.induce S).IsWagnerPlanar :=
  hW.of_isMinor (SimpleGraph.IsMinor.of_injective_of_adj (f := Subtype.val)
    Subtype.val_injective (fun _ _ h ↦ h))

private lemma sqrt_add_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a + Real.sqrt b ≤ Real.sqrt (2 * (a + b)) := by
  have h1 : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 2 * (a + b) := by
    have hsq : (Real.sqrt a - Real.sqrt b) ^ 2 ≥ 0 := sq_nonneg _
    have ha2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have hb2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    nlinarith
  calc Real.sqrt a + Real.sqrt b
      = Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) :=
        (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))).symm
    _ ≤ Real.sqrt (2 * (a + b)) := Real.sqrt_le_sqrt h1

/-- Recursive planar separator splitting: after `k` rounds of Lipton–Tarjan bisection, a
Wagner-planar graph on `n` vertices is decomposed into components of size at most `n / 2^k` by
inoculating at most `(planarSepConst / (√2 - 1)) * √n * ((√2)^k - 1)` vertices. -/
private lemma exists_planar_split_pow :
    ∀ (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
      G.IsWagnerPlanar →
      ∃ s : V → Bool,
        ((inoculatedSet s).card : ℝ) ≤
          (planarSepConst / (Real.sqrt 2 - 1)) * Real.sqrt (Fintype.card V : ℝ) *
            ((Real.sqrt 2) ^ k - 1) ∧
        ∀ K ∈ attackComponents G s,
          (K.supp.ncard : ℝ) ≤ (Fintype.card V : ℝ) / (2 : ℝ) ^ k := by
  intro k
  induction k with
  | zero =>
    intro V _ G _
    refine ⟨fun _ ↦ false, ?_, ?_⟩
    · have hemp : inoculatedSet (fun _ : V ↦ false) = ∅ := by ext v; simp
      rw [hemp]; simp
    · intro K _
      simp only [pow_zero, div_one]
      have hle : K.supp.ncard ≤ Fintype.card V := by
        have h1 : K.supp.ncard ≤ Fintype.card {v : V // (fun _ : V ↦ false) v = false} := by
          rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
          exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        exact h1.trans (Fintype.card_subtype_le _)
      exact_mod_cast hle
  | succ k ih =>
    intro V _ G hW
    classical
    obtain ⟨A, S, B, hAS, hAB, hSB, hun, hS_card, hA_le, hB_le, haAB⟩ :=
      exists_planar_separator_of_isWagnerPlanar hW
    obtain ⟨sA, hsA_card, hsA_comp⟩ := ih (G.induce (A : Set V)) (isWagnerPlanar_induce' hW A)
    obtain ⟨sB, hsB_card, hsB_comp⟩ := ih (G.induce (B : Set V)) (isWagnerPlanar_induce' hW B)
    have hcardA : Fintype.card (A : Set V) = A.card := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hcardB : Fintype.card (B : Set V) = B.card := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hcardA] at hsA_card hsA_comp
    rw [hcardB] at hsB_card hsB_comp
    let s : V → Bool := fun v ↦
      if hA : v ∈ A then sA ⟨v, hA⟩ else if hB : v ∈ B then sB ⟨v, hB⟩ else true
    have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 - 1 := by linarith
    refine ⟨s, ?_, ?_⟩
    · -- Inoculated set bound
      have hsub : inoculatedSet s ⊆
          S ∪ (inoculatedSet sA).image Subtype.val ∪ (inoculatedSet sB).image Subtype.val := by
        intro v hv
        have hsv : s v = true := mem_inoculatedSet.mp hv
        simp only [Finset.mem_union, Finset.mem_image]
        by_cases hvA : v ∈ A
        · left; right
          have : sA ⟨v, hvA⟩ = true := by simpa [s, hvA] using hsv
          exact ⟨⟨v, hvA⟩, mem_inoculatedSet.mpr this, rfl⟩
        · by_cases hvB : v ∈ B
          · right
            have : sB ⟨v, hvB⟩ = true := by simpa [s, hvA, hvB] using hsv
            exact ⟨⟨v, hvB⟩, mem_inoculatedSet.mpr this, rfl⟩
          · left; left
            have hm := (Finset.ext_iff.mp hun v).mpr (Finset.mem_univ v)
            simp only [Finset.mem_union] at hm
            tauto
      have hcard_le : ((inoculatedSet s).card : ℝ) ≤
          (S.card : ℝ) + ((inoculatedSet sA).card : ℝ) + ((inoculatedSet sB).card : ℝ) := by
        have hnat : (inoculatedSet s).card ≤
            S.card + (inoculatedSet sA).card + (inoculatedSet sB).card := by
          calc (inoculatedSet s).card
              ≤ (S ∪ (inoculatedSet sA).image Subtype.val ∪
                  (inoculatedSet sB).image Subtype.val).card := Finset.card_le_card hsub
            _ ≤ (S ∪ (inoculatedSet sA).image Subtype.val).card +
                  ((inoculatedSet sB).image Subtype.val).card := Finset.card_union_le _ _
            _ ≤ S.card + ((inoculatedSet sA).image Subtype.val).card +
                  ((inoculatedSet sB).image Subtype.val).card :=
                Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ = S.card + (inoculatedSet sA).card + (inoculatedSet sB).card := by
                rw [Finset.card_image_of_injective _ Subtype.val_injective,
                  Finset.card_image_of_injective _ Subtype.val_injective]
        exact_mod_cast hnat
      have hAB_sum : (A.card : ℝ) + (B.card : ℝ) ≤ (Fintype.card V : ℝ) := by
        have hnat : A.card + B.card ≤ Fintype.card V := by
          rw [← Finset.card_union_of_disjoint hAB]; exact Finset.card_le_univ _
        exact_mod_cast hnat
      have hsqrt_sum : Real.sqrt (A.card : ℝ) + Real.sqrt (B.card : ℝ) ≤
          Real.sqrt 2 * Real.sqrt (Fintype.card V : ℝ) := by
        calc Real.sqrt (A.card : ℝ) + Real.sqrt (B.card : ℝ)
            ≤ Real.sqrt (2 * ((A.card : ℝ) + (B.card : ℝ))) :=
              sqrt_add_sqrt_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          _ ≤ Real.sqrt (2 * (Fintype.card V : ℝ)) := Real.sqrt_le_sqrt (by linarith)
          _ = Real.sqrt 2 * Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_mul (by norm_num) _
      have hpow_ge1 : (1 : ℝ) ≤ (Real.sqrt 2) ^ k := one_le_pow₀ hsqrt2_gt1.le
      have hc_nonneg : 0 ≤ planarSepConst / (Real.sqrt 2 - 1) :=
        div_nonneg planarSepConst_pos.le hsqrt2_pos.le
      have h2_le : ((inoculatedSet sA).card : ℝ) + ((inoculatedSet sB).card : ℝ) ≤
          (planarSepConst / (Real.sqrt 2 - 1)) * (Real.sqrt 2 * Real.sqrt (Fintype.card V : ℝ)) *
            ((Real.sqrt 2) ^ k - 1) := by
        calc ((inoculatedSet sA).card : ℝ) + ((inoculatedSet sB).card : ℝ)
            ≤ (planarSepConst / (Real.sqrt 2 - 1)) * Real.sqrt (A.card : ℝ) *
                ((Real.sqrt 2) ^ k - 1) +
              (planarSepConst / (Real.sqrt 2 - 1)) * Real.sqrt (B.card : ℝ) *
                ((Real.sqrt 2) ^ k - 1) := add_le_add hsA_card hsB_card
          _ = (planarSepConst / (Real.sqrt 2 - 1)) *
                (Real.sqrt (A.card : ℝ) + Real.sqrt (B.card : ℝ)) *
                ((Real.sqrt 2) ^ k - 1) := by ring
          _ ≤ (planarSepConst / (Real.sqrt 2 - 1)) *
                (Real.sqrt 2 * Real.sqrt (Fintype.card V : ℝ)) *
                ((Real.sqrt 2) ^ k - 1) := by
              have h1 := mul_le_mul_of_nonneg_left hsqrt_sum hc_nonneg
              exact mul_le_mul_of_nonneg_right h1 (by linarith)
      have htele : planarSepConst * Real.sqrt (Fintype.card V : ℝ) +
          (planarSepConst / (Real.sqrt 2 - 1)) * (Real.sqrt 2 * Real.sqrt (Fintype.card V : ℝ)) *
            ((Real.sqrt 2) ^ k - 1) =
          (planarSepConst / (Real.sqrt 2 - 1)) * Real.sqrt (Fintype.card V : ℝ) *
            ((Real.sqrt 2) ^ (k + 1) - 1) := by
        rw [pow_succ']
        have hne : Real.sqrt 2 - 1 ≠ 0 := hsqrt2_pos.ne'
        field_simp
        ring
      linarith
    · -- Component size bound
      intro K _
      obtain ⟨⟨u, hu⟩, hKu⟩ := K.exists_rep
      have hKu' : (attackGraph G s).connectedComponentMk ⟨u, hu⟩ = K := hKu
      have hnotS : u ∉ S := by
        intro huS
        have huA : u ∉ A := Finset.disjoint_right.mp hAS huS
        have huB : u ∉ B := Finset.disjoint_left.mp hSB huS
        have : s u = true := by simp [s, huA, huB]
        rw [this] at hu; exact Bool.noConfusion hu
      have huAB : u ∈ A ∨ u ∈ B := by
        have hm := (Finset.ext_iff.mp hun u).mpr (Finset.mem_univ u)
        simp only [Finset.mem_union] at hm; tauto
      rcases huAB with huA | huB
      · have hwalkA : ∀ {a b : {x : V // s x = false}} (w : (attackGraph G s).Walk a b),
            a.1 ∈ A → b.1 ∈ A := by
          intro a b w
          induction w with
          | nil => exact id
          | @cons x y z hxy _ ih =>
            intro hxA
            have hy_notS : y.1 ∉ S := fun hyS ↦ by
              have hsy : s y.1 = true := by
                simp [s, Finset.disjoint_right.mp hAS hyS, Finset.disjoint_left.mp hSB hyS]
              have hy2 := y.2
              rw [hsy] at hy2
              exact Bool.noConfusion hy2
            have hyA : y.1 ∈ A := by
              have hm := (Finset.ext_iff.mp hun y.1).mpr (Finset.mem_univ y.1)
              simp only [Finset.mem_union] at hm
              rcases hm with (h | h) | h
              · exact h
              · exact False.elim (hy_notS h)
              · exact False.elim (haAB x.1 hxA y.1 h ((attackGraph_adj G s x y).mp hxy))
            exact ih hyA
        have huA_false : sA ⟨u, huA⟩ = false := by simpa [s, huA] using hu
        let KA : (attackGraph (G.induce (A : Set V)) sA).ConnectedComponent :=
          (attackGraph (G.induce (A : Set V)) sA).connectedComponentMk ⟨⟨u, huA⟩, huA_false⟩
        have hlift : ∀ {a b : {x : V // s x = false}} (w : (attackGraph G s).Walk a b)
            (ha : a.1 ∈ A) (hb : b.1 ∈ A),
            (attackGraph (G.induce (A : Set V)) sA).Reachable
              ⟨⟨a.1, ha⟩, by simpa [s, ha] using a.2⟩
              ⟨⟨b.1, hb⟩, by simpa [s, hb] using b.2⟩ := by
          intro a b w
          induction w with
          | nil => intro ha _; exact .rfl
          | @cons x y z hxy q ih =>
            intro hxA hzA
            have hyA : y.1 ∈ A := hwalkA (SimpleGraph.Walk.cons hxy .nil) hxA
            have hadj : (attackGraph (G.induce (A : Set V)) sA).Adj
                ⟨⟨x.1, hxA⟩, by simpa [s, hxA] using x.2⟩
                ⟨⟨y.1, hyA⟩, by simpa [s, hyA] using y.2⟩ :=
              (attackGraph_adj _ _ _ _).mpr ((attackGraph_adj G s x y).mp hxy)
            exact (SimpleGraph.Adj.reachable hadj).trans (ih hyA hzA)
        have hcard_le : K.supp.ncard ≤ KA.supp.ncard := by
          let S₁ : Finset {x : V // s x = false} := Finset.univ.filter fun v ↦ v ∈ K.supp
          let S₂ : Finset {x : {y : V // y ∈ A} // sA x = false} :=
            Finset.univ.filter fun v ↦ v ∈ KA.supp
          have h1 : K.supp.ncard = S₁.card := by
            rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [S₁]
          have h2 : KA.supp.ncard = S₂.card := by
            rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [S₂]
          rw [h1, h2]
          refine Finset.card_le_card_of_injOn
            (fun v ↦ if hv : v.1 ∈ A then ⟨⟨v.1, hv⟩, by simpa [s, hv] using v.2⟩
              else ⟨⟨u, huA⟩, huA_false⟩) ?_ ?_
          · intro v hv
            simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_univ, true_and,
              SimpleGraph.ConnectedComponent.mem_supp_iff, ← hKu',
              SimpleGraph.ConnectedComponent.eq] at hv
            obtain ⟨w⟩ := hv.symm
            have hvA : v.1 ∈ A := hwalkA w huA
            simp only [hvA, ↓reduceDIte, Finset.mem_coe, S₂, Finset.mem_filter, Finset.mem_univ,
              true_and, SimpleGraph.ConnectedComponent.mem_supp_iff, KA,
              SimpleGraph.ConnectedComponent.eq]
            exact (hlift w huA hvA).symm
          · intro v₁ hv₁ v₂ hv₂ hEq
            simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_univ, true_and,
              SimpleGraph.ConnectedComponent.mem_supp_iff, ← hKu',
              SimpleGraph.ConnectedComponent.eq] at hv₁ hv₂
            obtain ⟨w₁⟩ := hv₁.symm
            obtain ⟨w₂⟩ := hv₂.symm
            have hv₁A : v₁.1 ∈ A := hwalkA w₁ huA
            have hv₂A : v₂.1 ∈ A := hwalkA w₂ huA
            simp only [hv₁A, hv₂A, ↓reduceDIte, Subtype.mk.injEq] at hEq
            exact Subtype.ext hEq
        have hKA_le := hsA_comp KA (mem_attackComponents _ _ KA)
        have hA_r : (A.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
          have : (2 : ℝ) * (A.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hA_le
          linarith
        calc (K.supp.ncard : ℝ)
            ≤ (KA.supp.ncard : ℝ) := by exact_mod_cast hcard_le
          _ ≤ (A.card : ℝ) / (2 : ℝ) ^ k := hKA_le
          _ ≤ ((Fintype.card V : ℝ) / 2) / (2 : ℝ) ^ k :=
              div_le_div_of_nonneg_right hA_r (by positivity)
          _ = (Fintype.card V : ℝ) / (2 : ℝ) ^ (k + 1) := by rw [pow_succ', div_div]
      · have hwalkB : ∀ {a b : {x : V // s x = false}} (w : (attackGraph G s).Walk a b),
            a.1 ∈ B → b.1 ∈ B := by
          intro a b w
          induction w with
          | nil => exact id
          | @cons x y z hxy _ ih =>
            intro hxB
            have hy_notS : y.1 ∉ S := fun hyS ↦ by
              have hsy : s y.1 = true := by
                simp [s, Finset.disjoint_right.mp hAS hyS, Finset.disjoint_left.mp hSB hyS]
              have hy2 := y.2
              rw [hsy] at hy2
              exact Bool.noConfusion hy2
            have hyB : y.1 ∈ B := by
              have hm := (Finset.ext_iff.mp hun y.1).mpr (Finset.mem_univ y.1)
              simp only [Finset.mem_union] at hm
              rcases hm with (h | h) | h
              · exact False.elim (haAB y.1 h x.1 hxB ((attackGraph_adj G s x y).mp hxy).symm)
              · exact False.elim (hy_notS h)
              · exact h
            exact ih hyB
        have huA : u ∉ A := Finset.disjoint_right.mp hAB huB
        have huB_false : sB ⟨u, huB⟩ = false := by simpa [s, huA, huB] using hu
        let KB : (attackGraph (G.induce (B : Set V)) sB).ConnectedComponent :=
          (attackGraph (G.induce (B : Set V)) sB).connectedComponentMk ⟨⟨u, huB⟩, huB_false⟩
        have hlift : ∀ {a b : {x : V // s x = false}} (w : (attackGraph G s).Walk a b)
            (ha : a.1 ∈ B) (hb : b.1 ∈ B),
            (attackGraph (G.induce (B : Set V)) sB).Reachable
              ⟨⟨a.1, ha⟩, by simpa [s, Finset.disjoint_right.mp hAB ha, ha] using a.2⟩
              ⟨⟨b.1, hb⟩, by simpa [s, Finset.disjoint_right.mp hAB hb, hb] using b.2⟩ := by
          intro a b w
          induction w with
          | nil => intro ha _; exact .rfl
          | @cons x y z hxy q ih =>
            intro hxB hzB
            have hyB : y.1 ∈ B := hwalkB (SimpleGraph.Walk.cons hxy .nil) hxB
            have hadj : (attackGraph (G.induce (B : Set V)) sB).Adj
                ⟨⟨x.1, hxB⟩, by simpa [s, Finset.disjoint_right.mp hAB hxB, hxB] using x.2⟩
                ⟨⟨y.1, hyB⟩, by simpa [s, Finset.disjoint_right.mp hAB hyB, hyB] using y.2⟩ :=
              (attackGraph_adj _ _ _ _).mpr ((attackGraph_adj G s x y).mp hxy)
            exact (SimpleGraph.Adj.reachable hadj).trans (ih hyB hzB)
        have hcard_le : K.supp.ncard ≤ KB.supp.ncard := by
          let S₁ : Finset {x : V // s x = false} := Finset.univ.filter fun v ↦ v ∈ K.supp
          let S₂ : Finset {x : {y : V // y ∈ B} // sB x = false} :=
            Finset.univ.filter fun v ↦ v ∈ KB.supp
          have h1 : K.supp.ncard = S₁.card := by
            rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [S₁]
          have h2 : KB.supp.ncard = S₂.card := by
            rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [S₂]
          rw [h1, h2]
          refine Finset.card_le_card_of_injOn
            (fun v ↦ if hv : v.1 ∈ B then
              ⟨⟨v.1, hv⟩, by simpa [s, Finset.disjoint_right.mp hAB hv, hv] using v.2⟩
              else ⟨⟨u, huB⟩, huB_false⟩) ?_ ?_
          · intro v hv
            simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_univ, true_and,
              SimpleGraph.ConnectedComponent.mem_supp_iff, ← hKu',
              SimpleGraph.ConnectedComponent.eq] at hv
            obtain ⟨w⟩ := hv.symm
            have hvB : v.1 ∈ B := hwalkB w huB
            simp only [hvB, ↓reduceDIte, Finset.mem_coe, S₂, Finset.mem_filter, Finset.mem_univ,
              true_and, SimpleGraph.ConnectedComponent.mem_supp_iff, KB,
              SimpleGraph.ConnectedComponent.eq]
            exact (hlift w huB hvB).symm
          · intro v₁ hv₁ v₂ hv₂ hEq
            simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_univ, true_and,
              SimpleGraph.ConnectedComponent.mem_supp_iff, ← hKu',
              SimpleGraph.ConnectedComponent.eq] at hv₁ hv₂
            obtain ⟨w₁⟩ := hv₁.symm
            obtain ⟨w₂⟩ := hv₂.symm
            have hv₁B : v₁.1 ∈ B := hwalkB w₁ huB
            have hv₂B : v₂.1 ∈ B := hwalkB w₂ huB
            simp only [hv₁B, hv₂B, ↓reduceDIte, Subtype.mk.injEq] at hEq
            exact Subtype.ext hEq
        have hKB_le := hsB_comp KB (mem_attackComponents _ _ KB)
        have hB_r : (B.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
          have : (2 : ℝ) * (B.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hB_le
          linarith
        calc (K.supp.ncard : ℝ)
            ≤ (KB.supp.ncard : ℝ) := by exact_mod_cast hcard_le
          _ ≤ (B.card : ℝ) / (2 : ℝ) ^ k := hKB_le
          _ ≤ ((Fintype.card V : ℝ) / 2) / (2 : ℝ) ^ k :=
              div_le_div_of_nonneg_right hB_r (by positivity)
          _ = (Fintype.card V : ℝ) / (2 : ℝ) ^ (k + 1) := by rw [pow_succ', div_div]

/-- **Theorem `th:planarLB`** (`main.tex:536-539, 572-584`): every connected Wagner-planar graph
`G` on `n` vertices satisfies `PoA(G) ≥ (L / (140 * C + L)) * n^{1/3}` whenever `C ≥ L > 0`. -/
theorem inoculationPoA_ge_of_isWagnerPlanar {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hW : G.IsWagnerPlanar)
    {C L : ℝ} (hL : 0 < L) (hLC : L ≤ C) :
    (L / (140 * C + L)) * (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) ≤ inoculationPoA G C L := by
  classical
  have : Nonempty V := hG.nonempty
  have hC : 0 < C := lt_of_lt_of_le hL hLC
  set n := Fintype.card V with hn_def
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hex_k : ∃ k : ℕ, n ≤ (2 ^ k) ^ 3 := by
    refine ⟨n, ?_⟩
    calc n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      _ ≤ (2 ^ n) ^ 3 := Nat.le_self_pow (by decide) _
  let k := Nat.find hex_k
  have hk_ge : n ≤ (2 ^ k) ^ 3 := Nat.find_spec hex_k
  have hk_min : ∀ j < k, (2 ^ j) ^ 3 < n := fun j hj ↦ Nat.lt_of_not_le (Nat.find_min hex_k hj)
  obtain ⟨s, hs_card, hs_comp⟩ := exists_planar_split_pow k G hW
  have h2k_ge : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ k := by
    have h1 : (n : ℝ) ≤ ((2 : ℝ) ^ k) ^ (3 : ℝ) := by
      have : ((2 : ℝ) ^ k) ^ (3 : ℝ) = ((2 : ℝ) ^ k) ^ (3 : ℕ) := by norm_cast
      rw [this]
      exact_mod_cast hk_ge
    calc (n : ℝ) ^ ((1 : ℝ) / 3)
        ≤ (((2 : ℝ) ^ k) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow hn_pos.le h1 (by norm_num)
      _ = (2 : ℝ) ^ k := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
  have hsqrt2k_le : (Real.sqrt 2) ^ k - 1 ≤ Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
    by_cases hk0 : k = 0
    · rw [hk0]; simp only [pow_zero, sub_self]; positivity
    · have hk1 : (2 ^ (k - 1)) ^ 3 < n := hk_min (k - 1) (by omega)
      have h2km1 : (2 : ℝ) ^ (k - 1) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
        have h1 : ((2 : ℝ) ^ (k - 1)) ^ (3 : ℝ) ≤ (n : ℝ) := by
          have : ((2 : ℝ) ^ (k - 1)) ^ (3 : ℝ) = ((2 : ℝ) ^ (k - 1)) ^ (3 : ℕ) := by norm_cast
          rw [this]
          exact_mod_cast hk1.le
        calc (2 : ℝ) ^ (k - 1)
            = (((2 : ℝ) ^ (k - 1)) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have h2k_le : (2 : ℝ) ^ k ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
        have : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        rw [this]; linarith
      have hsq : (Real.sqrt 2) ^ k = Real.sqrt ((2 : ℝ) ^ k) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
      have hn16 : Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / 3)) = (n : ℝ) ^ ((1 : ℝ) / 6) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
      have hle : (Real.sqrt 2) ^ k ≤ Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
        rw [hsq, ← hn16, ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt h2k_le
      linarith
  have hconst_le : (planarSepConst / (Real.sqrt 2 - 1)) * Real.sqrt 2 ≤ 140 := by
    have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hrat : Real.sqrt 2 / (Real.sqrt 2 - 1) = 2 + Real.sqrt 2 := by
      have hne : Real.sqrt 2 - 1 ≠ 0 := by linarith
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [div_eq_iff hne]; nlinarith
    have h1 : (planarSepConst / (Real.sqrt 2 - 1)) * Real.sqrt 2 =
        planarSepConst * (Real.sqrt 2 / (Real.sqrt 2 - 1)) := by ring
    rw [h1, hrat]
    have hpc := planarSepConst_le
    nlinarith [planarSepConst_pos]
  have hpow23 : Real.sqrt (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 6) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
  have hI_le : ((inoculatedSet s).card : ℝ) ≤ 140 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hc_nonneg : 0 ≤ planarSepConst / (Real.sqrt 2 - 1) :=
      div_nonneg planarSepConst_pos.le (by linarith)
    calc ((inoculatedSet s).card : ℝ)
        ≤ (planarSepConst / (Real.sqrt 2 - 1)) * Real.sqrt (n : ℝ) * ((Real.sqrt 2) ^ k - 1) :=
          hs_card
      _ ≤ (planarSepConst / (Real.sqrt 2 - 1)) * Real.sqrt (n : ℝ) *
            (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_left hsqrt2k_le (mul_nonneg hc_nonneg (Real.sqrt_nonneg _))
      _ = ((planarSepConst / (Real.sqrt 2 - 1)) * Real.sqrt 2) *
            (Real.sqrt (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 6)) := by ring
      _ ≤ 140 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [hpow23]
          exact mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg hn_pos.le _)
  have hcomp_le : ∀ K ∈ attackComponents G s, (K.supp.ncard : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    intro K hK
    have hndiv : (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hn_pos]; norm_num
    calc (K.supp.ncard : ℝ)
        ≤ (n : ℝ) / (2 : ℝ) ^ k := hs_comp K hK
      _ ≤ (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) :=
          div_le_div_of_nonneg_left hn_pos.le (Real.rpow_pos_of_pos hn_pos _) h2k_ge
      _ = (n : ℝ) ^ ((2 : ℝ) / 3) := hndiv
  have hcost_le : (inoculationGame G C L).socialCost s ≤
      (140 * C + L) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [socialCost_pure_eq, ← hn_def]
    have hsum_sq : ∑ K ∈ attackComponents G s, ((K.supp.ncard : ℝ) ^ 2) ≤
        (n : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      calc ∑ K ∈ attackComponents G s, ((K.supp.ncard : ℝ) ^ 2)
          ≤ ∑ K ∈ attackComponents G s, (K.supp.ncard : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
            refine Finset.sum_le_sum fun K hK ↦ ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_left (hcomp_le K hK) (Nat.cast_nonneg _)
        _ = (∑ K ∈ attackComponents G s, (K.supp.ncard : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / 3) :=
            (Finset.sum_mul ..).symm
        _ ≤ (n : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
            have hsum := sum_attackComponents_ncard G s
            have hle : (∑ K ∈ attackComponents G s, (K.supp.ncard : ℝ)) ≤ (n : ℝ) := by
              rw [← Nat.cast_sum, hsum, ← hn_def]
              exact_mod_cast Nat.sub_le n _
            exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hn_pos.le _)
    have hterm2 : (L / (n : ℝ)) * ∑ K ∈ attackComponents G s, ((K.supp.ncard : ℝ) ^ 2) ≤
        L * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      calc _ ≤ (L / (n : ℝ)) * ((n : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hsum_sq (div_nonneg hL.le hn_pos.le)
        _ = L * (n : ℝ) ^ ((2 : ℝ) / 3) := by field_simp
    nlinarith
  have hpoa := inoculationPoA_ge_of_connected_of_pure hG hC hL hLC s
  have hcost_pos : 0 < (inoculationGame G C L).socialCost s :=
    lt_of_lt_of_le (optCost_inoculationGame_pos G hC hL) (optCost_le_socialCost _ s)
  have hratio : (L / (140 * C + L)) * (n : ℝ) ^ ((1 : ℝ) / 3) =
      L * (n : ℝ) / ((140 * C + L) * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
    have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hden_pos : 0 < (140 * C + L) * (n : ℝ) ^ ((2 : ℝ) / 3) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos hn_pos _)
    rw [eq_div_iff hden_pos.ne']
    calc (L / (140 * C + L)) * (n : ℝ) ^ ((1 : ℝ) / 3) * ((140 * C + L) * (n : ℝ) ^ ((2 : ℝ) / 3))
        = (L / (140 * C + L) * (140 * C + L)) *
            ((n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) := by ring
      _ = L * (n : ℝ) := by rw [div_mul_cancel₀ _ (by positivity), h1]
  rw [hratio]
  exact (div_le_div_of_nonneg_left (by positivity) hcost_pos hcost_le).trans hpoa

/-- **Theorem `th:planarLB`** (`main.tex:536-539, 572-584`) for topologically planar graphs. -/
theorem inoculationPoA_ge_of_isTopologicallyPlanar {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hP : G.IsTopologicallyPlanar)
    {C L : ℝ} (hL : 0 < L) (hLC : L ≤ C) :
    (L / (140 * C + L)) * (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) ≤ inoculationPoA G C L :=
  inoculationPoA_ge_of_isWagnerPlanar hG (isWagnerPlanar_of_isTopologicallyPlanar hP) hL hLC

end PlanarLowerBound

section TreesLowerBound

/-- **Theorem `th:jordanTree`** (`main.tex:591-594`, Jordan 1869): in any finite tree on `n`
vertices, there exists a centroid vertex whose removal leaves connected components of size at most
`n / 2`. Recalled from `PaperLib.Combinatorics.SimpleGraph.TreeSplitting`. -/
theorem exists_tree_centroid {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ x : V, ∀ C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent,
      C.supp.ncard ≤ Fintype.card V / 2 :=
  hT.exists_centroid_branch_le_half

private lemma isTree_induce_comp {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (x : V)
    (C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent) :
    (T.induce (Subtype.val '' C.supp : Set V)).IsTree := by
  have hconn : (T.induce (Subtype.val '' C.supp : Set V)).Connected := by
    obtain ⟨a, ha⟩ := C.exists_rep
    have ha_mem : a.1 ∈ Subtype.val '' C.supp := ⟨a, ha, rfl⟩
    have : Nonempty (Subtype.val '' C.supp : Set V) := ⟨⟨a.1, ha_mem⟩⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    obtain ⟨u', hu', hu_eq⟩ := u.2
    obtain ⟨v', hv', hv_eq⟩ := v.2
    have hreach : (T.induce ({x}ᶜ : Set V)).Reachable u' v' := by
      rw [← SimpleGraph.ConnectedComponent.eq]
      exact ((SimpleGraph.ConnectedComponent.mem_supp_iff C u').mp hu').trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff C v').mp hv').symm
    obtain ⟨w⟩ := hreach
    have hwalk : ∀ {p q : {y : V // y ∈ ({x}ᶜ : Set V)}}
        (pw : (T.induce ({x}ᶜ : Set V)).Walk p q) (hp : p ∈ C.supp) (hq : q ∈ C.supp),
        (T.induce (Subtype.val '' C.supp : Set V)).Reachable
          ⟨p.1, ⟨p, hp, rfl⟩⟩ ⟨q.1, ⟨q, hq, rfl⟩⟩ := by
      intro p q pw
      induction pw with
      | nil => intro _ _; exact .rfl
      | @cons p₁ p₂ p₃ h12 _ ih =>
        intro hp₁ hp₃
        have hp₂ : p₂ ∈ C.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hp₁ ⊢
          rw [← hp₁, SimpleGraph.ConnectedComponent.eq]
          exact (SimpleGraph.Adj.reachable h12).symm
        have hadj : (T.induce (Subtype.val '' C.supp : Set V)).Adj
            ⟨p₁.1, ⟨p₁, hp₁, rfl⟩⟩ ⟨p₂.1, ⟨p₂, hp₂, rfl⟩⟩ := h12
        exact (SimpleGraph.Adj.reachable hadj).trans (ih hp₂ hp₃)
    have h1 := hwalk w hu' hv'
    have hu_sub : (⟨u'.1, ⟨u', hu', rfl⟩⟩ : {y : V // y ∈ Subtype.val '' C.supp}) = u :=
      Subtype.ext hu_eq
    have hv_sub : (⟨v'.1, ⟨v', hv', rfl⟩⟩ : {y : V // y ∈ Subtype.val '' C.supp}) = v :=
      Subtype.ext hv_eq
    rwa [hu_sub, hv_sub] at h1
  have hacyc : (T.induce (Subtype.val '' C.supp : Set V)).IsAcyclic := fun _ p hp ↦
    hT.isAcyclic _ (hp.map (f := (SimpleGraph.Embedding.induce _).toHom) Subtype.val_injective)
  exact ⟨hconn, hacyc⟩

/-- Exact combinatorial tree-splitting bound for `lemma:trees`: any tree on `n` vertices can be
split into components of size at most `B ≥ 1` using `0` removals if `n ≤ B` and `k` removals
satisfying `(k + 1) * (B + 1) ≤ 2 * n` if `B < n`. -/
private lemma exists_tree_split_of_bound (B : ℕ) (hB : 1 ≤ B) :
    ∀ (m : ℕ) {V : Type*} [Fintype V] (T : SimpleGraph V),
      T.IsTree → Fintype.card V ≤ m →
      ∃ s : V → Bool,
        (∀ K ∈ attackComponents T s, K.supp.ncard ≤ B) ∧
        (Fintype.card V ≤ B → (inoculatedSet s).card = 0) ∧
        (B < Fintype.card V → ((inoculatedSet s).card + 1) * (B + 1) ≤ 2 * Fintype.card V) := by
  intro m
  induction m with
  | zero =>
    intro V _ T hT hm
    have := hT.1.nonempty
    have := Fintype.card_pos (α := V)
    omega
  | succ m ih =>
    intro V _ T hT hm
    classical
    by_cases hleB : Fintype.card V ≤ B
    · refine ⟨fun _ ↦ false, fun K _ ↦ ?_, fun _ ↦ by
        have hemp : inoculatedSet (fun _ : V ↦ false) = ∅ := by ext v; simp
        rw [hemp, Finset.card_empty], fun hlt ↦ by omega⟩
      have hle : K.supp.ncard ≤ Fintype.card V := by
        have h1 : K.supp.ncard ≤ Fintype.card {v : V // (fun _ : V ↦ false) v = false} := by
          rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
          exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        exact h1.trans (Fintype.card_subtype_le _)
      exact hle.trans hleB
    · push Not at hleB
      obtain ⟨x, hx⟩ := exists_tree_centroid hT
      have : Fintype (T.induce ({x}ᶜ : Set V)).ConnectedComponent :=
        Fintype.ofFinite (T.induce ({x}ᶜ : Set V)).ConnectedComponent
      let subV : (T.induce ({x}ᶜ : Set V)).ConnectedComponent → Set V :=
        fun C ↦ Subtype.val '' C.supp
      have hcard_sub : ∀ C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent,
          Fintype.card (subV C) = C.supp.ncard := by
        intro C
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
          Set.ncard_image_of_injective C.supp Subtype.val_injective]
      have hsub_le_m : ∀ C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent,
          Fintype.card (subV C) ≤ m := fun C ↦ by
        rw [hcard_sub C]
        have hhalf := hx C
        omega
      let sC : ∀ C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent, subV C → Bool := fun C ↦
        (ih (T.induce (subV C)) (isTree_induce_comp hT x C) (hsub_le_m C)).choose
      have hsC_spec : ∀ C,
          (∀ K ∈ attackComponents (T.induce (subV C)) (sC C), K.supp.ncard ≤ B) ∧
          (Fintype.card (subV C) ≤ B → (inoculatedSet (sC C)).card = 0) ∧
          (B < Fintype.card (subV C) →
            ((inoculatedSet (sC C)).card + 1) * (B + 1) ≤ 2 * Fintype.card (subV C)) := fun C ↦
        (ih (T.induce (subV C)) (isTree_induce_comp hT x C) (hsub_le_m C)).choose_spec
      let compOf : ∀ v : V, v ≠ x → (T.induce ({x}ᶜ : Set V)).ConnectedComponent := fun v hv ↦
        (T.induce ({x}ᶜ : Set V)).connectedComponentMk ⟨v, hv⟩
      have hmem_subV : ∀ (v : V) (hv : v ≠ x), v ∈ subV (compOf v hv) := fun v hv ↦
        ⟨⟨v, hv⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
      let s : V → Bool := fun v ↦
        if hv : v = x then true else sC (compOf v hv) ⟨v, hmem_subV v hv⟩
      -- Sum of component sizes equals card V - 1
      have hsum_comps : ∑ C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent, C.supp.ncard =
          Fintype.card V - 1 := by
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset {v : V // v ∈ ({x}ᶜ : Set V)}))
          (t := (Finset.univ : Finset (T.induce ({x}ᶜ : Set V)).ConnectedComponent))
          (g := (T.induce ({x}ᶜ : Set V)).connectedComponentMk) (f := fun _ ↦ (1 : ℕ))
          (fun _ _ ↦ Finset.mem_univ _)
        have hlhs : ∑ C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent, C.supp.ncard =
            ∑ C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent,
              ∑ _v ∈ Finset.univ.filter (fun v : {v : V // v ∈ ({x}ᶜ : Set V)} ↦
                (T.induce ({x}ᶜ : Set V)).connectedComponentMk v = C), 1 := by
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          simp only [Finset.sum_const, smul_eq_mul, mul_one]
          rw [← Set.ncard_coe_finset]
          congr 1; ext v; simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
        rw [hlhs, hfib]
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_subtype]
        have hcompl :
            (Finset.univ.filter fun v : V ↦ v ∈ ({x}ᶜ : Set V)) = Finset.univ.erase x := by
          ext v; simp [Finset.mem_erase]
        rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      -- Inoculated set cardinality = 1 + ∑ C, |inoculatedSet (sC C)|
      have hcard_I : (inoculatedSet s).card =
          1 + ∑ C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent, (inoculatedSet (sC C)).card := by
        have hxI : x ∈ inoculatedSet s := mem_inoculatedSet.mpr (by simp [s])
        rw [← Finset.card_erase_add_one hxI, add_comm]
        congr 1
        -- Bijection between `(inoculatedSet s).erase x` and Sigma of `inoculatedSet (sC C)`
        have hbij : ((inoculatedSet s).erase x).card =
            (Finset.univ.sigma fun C ↦ inoculatedSet (sC C)).card := by
          refine Finset.card_bij
            (fun v hv ↦ ⟨compOf v (Finset.mem_erase.mp hv).1,
              ⟨v, hmem_subV v (Finset.mem_erase.mp hv).1⟩⟩) ?_ ?_ ?_
          · intro v hv
            have hne : v ≠ x := (Finset.mem_erase.mp hv).1
            have hsv : s v = true := mem_inoculatedSet.mp (Finset.mem_erase.mp hv).2
            rw [Finset.mem_sigma]
            refine ⟨Finset.mem_univ _, mem_inoculatedSet.mpr ?_⟩
            simpa [s, hne] using hsv
          · intro v₁ hv₁ v₂ hv₂ hEq
            have h2 := congrArg (fun p : Σ C, subV C ↦ p.2.1) hEq
            exact h2
          · rintro ⟨C, ⟨v, hv_sub⟩⟩ hp
            rw [Finset.mem_sigma] at hp
            obtain ⟨u, huC, rfl⟩ := hv_sub
            have hne : u.1 ≠ x := u.2
            have hCeq : compOf u.1 hne = C :=
              (SimpleGraph.ConnectedComponent.mem_supp_iff C u).mp huC
            have hsv : s u.1 = true := by
              simp only [s, hne, ↓reduceDIte]
              have hmem := mem_inoculatedSet.mp hp.2
              subst hCeq
              exact hmem
            refine ⟨u.1, Finset.mem_erase.mpr ⟨hne, mem_inoculatedSet.mpr hsv⟩, ?_⟩
            subst hCeq
            rfl
        rw [hbij, Finset.card_sigma]
      refine ⟨s, ?_, fun hle ↦ by omega, fun _ ↦ ?_⟩
      · -- Every component of `attackGraph T s` stays inside a single `subV C`
        intro K _
        obtain ⟨⟨u, hu⟩, hKu⟩ := K.exists_rep
        have hKu' : (attackGraph T s).connectedComponentMk ⟨u, hu⟩ = K := hKu
        have hux : u ≠ x := fun h ↦ by subst h; simp [s] at hu
        let C := compOf u hux
        have hwalk_comp : ∀ {a b : {v : V // s v = false}} (w : (attackGraph T s).Walk a b),
            (ha : a.1 ≠ x) → compOf a.1 ha = C →
            ∃ hb : b.1 ≠ x, compOf b.1 hb = C := by
          intro a b w
          induction w with
          | nil => intro ha hC; exact ⟨ha, hC⟩
          | @cons y z t hyz _ ih =>
            intro hyx hyC
            have hzx : z.1 ≠ x := fun h ↦ by
              have hsz : s z.1 = true := by simp [s, h]
              have hz2 := z.2
              rw [hsz] at hz2
              exact Bool.noConfusion hz2
            have hadjC : (T.induce ({x}ᶜ : Set V)).Adj ⟨y.1, hyx⟩ ⟨z.1, hzx⟩ :=
              (attackGraph_adj T s y z).mp hyz
            have hzC : compOf z.1 hzx = C := by
              rw [← hyC]
              exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadjC)).symm
            exact ih hzx hzC
        have huC_false : sC C ⟨u, hmem_subV u hux⟩ = false := by simpa [s, hux] using hu
        let KC : (attackGraph (T.induce (subV C)) (sC C)).ConnectedComponent :=
          (attackGraph (T.induce (subV C)) (sC C)).connectedComponentMk
            ⟨⟨u, hmem_subV u hux⟩, huC_false⟩
        have hsC_eq : ∀ {w : V} (hw : w ≠ x)
            (C' : (T.induce ({x}ᶜ : Set V)).ConnectedComponent) (hwC : compOf w hw = C'),
            sC C' ⟨w, hwC ▸ hmem_subV w hw⟩ = s w := fun {w} hw C' hwC ↦ by
          cases hwC
          simp only [s, hw, ↓reduceDIte]
        have hlift : ∀ {a b : {v : V // s v = false}} (w : (attackGraph T s).Walk a b)
            (ha : a.1 ≠ x) (haC : compOf a.1 ha = C)
            (hb : b.1 ≠ x) (hbC : compOf b.1 hb = C),
            (attackGraph (T.induce (subV C)) (sC C)).Reachable
              ⟨⟨a.1, haC ▸ hmem_subV a.1 ha⟩, (hsC_eq ha C haC).trans a.2⟩
              ⟨⟨b.1, hbC ▸ hmem_subV b.1 hb⟩, (hsC_eq hb C hbC).trans b.2⟩ := by
          intro a b w
          induction w with
          | nil => intro _ _ _ _; exact .rfl
          | @cons y z t hyz _ ih =>
            intro hyx hyC htx htC
            obtain ⟨hzx, hzC⟩ := hwalk_comp (SimpleGraph.Walk.cons hyz .nil) hyx hyC
            have hadj : (attackGraph (T.induce (subV C)) (sC C)).Adj
                ⟨⟨y.1, hyC ▸ hmem_subV y.1 hyx⟩, (hsC_eq hyx C hyC).trans y.2⟩
                ⟨⟨z.1, hzC ▸ hmem_subV z.1 hzx⟩, (hsC_eq hzx C hzC).trans z.2⟩ :=
              (attackGraph_adj _ _ _ _).mpr ((attackGraph_adj T s y z).mp hyz)
            exact (SimpleGraph.Adj.reachable hadj).trans (ih hzx hzC htx htC)
        have hcard_le : K.supp.ncard ≤ KC.supp.ncard := by
          let S₁ : Finset {v : V // s v = false} := Finset.univ.filter fun v ↦ v ∈ K.supp
          let S₂ : Finset {v : subV C // sC C v = false} := Finset.univ.filter fun v ↦ v ∈ KC.supp
          have h1 : K.supp.ncard = S₁.card := by
            rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [S₁]
          have h2 : KC.supp.ncard = S₂.card := by
            rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [S₂]
          rw [h1, h2]
          refine Finset.card_le_card_of_injOn
            (fun v ↦ if hv : ∃ h : v.1 ≠ x, compOf v.1 h = C then
              ⟨⟨v.1, hv.2 ▸ hmem_subV v.1 hv.1⟩, (hsC_eq hv.1 C hv.2).trans v.2⟩
              else ⟨⟨u, hmem_subV u hux⟩, huC_false⟩) ?_ ?_
          · intro v hv
            simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_univ, true_and,
              SimpleGraph.ConnectedComponent.mem_supp_iff, ← hKu',
              SimpleGraph.ConnectedComponent.eq] at hv
            obtain ⟨w⟩ := hv.symm
            have hvc : ∃ h : v.1 ≠ x, compOf v.1 h = C := hwalk_comp w hux rfl
            simp only [hvc, ↓reduceDIte, Finset.mem_coe, S₂, Finset.mem_filter, Finset.mem_univ,
              true_and, SimpleGraph.ConnectedComponent.mem_supp_iff, KC,
              SimpleGraph.ConnectedComponent.eq]
            exact (hlift w hux rfl hvc.1 hvc.2).symm
          · intro v₁ hv₁ v₂ hv₂ hEq
            simp only [Finset.mem_coe, S₁, Finset.mem_filter, Finset.mem_univ, true_and,
              SimpleGraph.ConnectedComponent.mem_supp_iff, ← hKu',
              SimpleGraph.ConnectedComponent.eq] at hv₁ hv₂
            obtain ⟨w₁⟩ := hv₁.symm
            obtain ⟨w₂⟩ := hv₂.symm
            have hv₁c : ∃ h : v₁.1 ≠ x, compOf v₁.1 h = C := hwalk_comp w₁ hux rfl
            have hv₂c : ∃ h : v₂.1 ≠ x, compOf v₂.1 h = C := hwalk_comp w₂ hux rfl
            simp only [hv₁c, hv₂c, ↓reduceDIte, Subtype.mk.injEq] at hEq
            exact Subtype.ext hEq
        exact hcard_le.trans ((hsC_spec C).1 KC (mem_attackComponents _ _ KC))
      · -- 3-case arithmetic bound on `Big = {C | B < C.supp.ncard}`
        let Big : Finset (T.induce ({x}ᶜ : Set V)).ConnectedComponent :=
          Finset.univ.filter fun C ↦ B < C.supp.ncard
        have hsum_I : ∑ C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent,
            (inoculatedSet (sC C)).card = ∑ C ∈ Big, (inoculatedSet (sC C)).card := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun C ↦ B < C.supp.ncard)]
          have hzero : ∑ C ∈ Finset.univ.filter (fun C ↦ ¬ B < C.supp.ncard),
              (inoculatedSet (sC C)).card = 0 := by
            refine Finset.sum_eq_zero fun C hC ↦ ?_
            have hle : Fintype.card (subV C) ≤ B := by
              rw [hcard_sub C]; exact Nat.le_of_not_lt (Finset.mem_filter.mp hC).2
            exact (hsC_spec C).2.1 hle
          rw [hzero, add_zero]
        have hBig_bound : ∀ C ∈ Big,
            ((inoculatedSet (sC C)).card + 1) * (B + 1) ≤ 2 * C.supp.ncard := by
          intro C hC
          have hgt : B < Fintype.card (subV C) := by
            rw [hcard_sub C]; exact (Finset.mem_filter.mp hC).2
          simpa [hcard_sub C] using (hsC_spec C).2.2 hgt
        rw [hcard_I, hsum_I]
        by_cases hB0 : Big.card = 0
        · have hemp : Big = ∅ := Finset.card_eq_zero.mp hB0
          rw [hemp, Finset.sum_empty]; omega
        · by_cases hB1 : Big.card = 1
          · obtain ⟨C₀, hC₀⟩ := Finset.card_eq_one.mp hB1
            have hC₀_mem : C₀ ∈ Big := by rw [hC₀]; exact Finset.mem_singleton_self C₀
            have h1 := hBig_bound C₀ hC₀_mem
            have h2 := hx C₀
            rw [hC₀, Finset.sum_singleton]
            have hadd : (1 + (inoculatedSet (sC C₀)).card + 1) * (B + 1) =
                ((inoculatedSet (sC C₀)).card + 1) * (B + 1) + (B + 1) := by ring
            omega
          · have hB2 : 2 ≤ Big.card := by omega
            have hle_sum : 1 + ∑ C ∈ Big, (inoculatedSet (sC C)).card + 1 ≤
                ∑ C ∈ Big, ((inoculatedSet (sC C)).card + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]; omega
            calc (1 + ∑ C ∈ Big, (inoculatedSet (sC C)).card + 1) * (B + 1)
                ≤ (∑ C ∈ Big, ((inoculatedSet (sC C)).card + 1)) * (B + 1) :=
                  Nat.mul_le_mul_right _ hle_sum
              _ = ∑ C ∈ Big, ((inoculatedSet (sC C)).card + 1) * (B + 1) := Finset.sum_mul ..
              _ ≤ ∑ C ∈ Big, (2 * C.supp.ncard) := Finset.sum_le_sum hBig_bound
              _ = 2 * ∑ C ∈ Big, C.supp.ncard := (Finset.mul_sum ..).symm
              _ ≤ 2 * ∑ C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent, C.supp.ncard :=
                  Nat.mul_le_mul_left 2 (Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _))
              _ ≤ 2 * Fintype.card V := by omega

/-- **Lemma `lemma:trees`** (`main.tex:596-609`): any finite tree `T` on `n` vertices can be split
into attack-graph components of size at most `√n` by inoculating at most `2 √n` nodes. -/
theorem exists_tree_split_sqrt {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ s : V → Bool,
      ((inoculatedSet s).card : ℝ) ≤ 2 * Real.sqrt (Fintype.card V : ℝ) ∧
      ∀ K ∈ attackComponents T s, (K.supp.ncard : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) := by
  have : Nonempty V := hT.1.nonempty
  set n := Fintype.card V with hn_def
  have hn_pos : 1 ≤ n := Fintype.card_pos
  set B := Nat.sqrt n with hB_def
  have hB1 : 1 ≤ B := Nat.le_sqrt.mpr (by omega)
  obtain ⟨s, hcomp, hle, hgt⟩ := exists_tree_split_of_bound B hB1 n T hT le_rfl
  refine ⟨s, ?_, ?_⟩
  · by_cases hnm : n ≤ B
    · rw [hle hnm]; simp
    · push Not at hnm
      have h1 := hgt hnm
      have hB1_gt : Real.sqrt (n : ℝ) < (B : ℝ) + 1 := by
        have hlt : n < (B + 1) * (B + 1) := Nat.lt_succ_sqrt n
        have hlt_r : (n : ℝ) < ((B : ℝ) + 1) ^ 2 := by rw [sq]; exact_mod_cast hlt
        rw [Real.sqrt_lt' (by positivity)]
        exact hlt_r
      have h1_r : ((inoculatedSet s).card : ℝ) * ((B : ℝ) + 1) ≤ 2 * (n : ℝ) := by
        have hnat : (inoculatedSet s).card * (B + 1) ≤ 2 * n := by nlinarith
        exact_mod_cast hnat
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg n)
      have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
      nlinarith
  · intro K hK
    have hK_le : K.supp.ncard ≤ B := hcomp K hK
    have hB_le : (B : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le n
    exact (Nat.cast_le.mpr hK_le).trans hB_le

/-- **Theorem `th:treeLB`** (`main.tex:544-547, 620-626`): every finite tree `T` on `n` vertices
satisfies `PoA(T) ≥ (L / (2 C + L)) * √n` whenever `C ≥ L > 0`. -/
theorem inoculationPoA_ge_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {C L : ℝ} (hL : 0 < L) (hLC : L ≤ C) :
    (L / (2 * C + L)) * Real.sqrt (Fintype.card V : ℝ) ≤ inoculationPoA T C L := by
  have : Nonempty V := hT.1.nonempty
  have hC : 0 < C := lt_of_lt_of_le hL hLC
  set n := Fintype.card V with hn_def
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨s, hs_card, hs_comp⟩ := exists_tree_split_sqrt hT
  have hcost_le : (inoculationGame T C L).socialCost s ≤ (2 * C + L) * Real.sqrt (n : ℝ) := by
    rw [socialCost_pure_eq, ← hn_def]
    have hsum_sq : ∑ K ∈ attackComponents T s, ((K.supp.ncard : ℝ) ^ 2) ≤
        (n : ℝ) * Real.sqrt (n : ℝ) := by
      calc ∑ K ∈ attackComponents T s, ((K.supp.ncard : ℝ) ^ 2)
          ≤ ∑ K ∈ attackComponents T s, (K.supp.ncard : ℝ) * Real.sqrt (n : ℝ) := by
            refine Finset.sum_le_sum fun K hK ↦ ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_left (hs_comp K hK) (Nat.cast_nonneg _)
        _ = (∑ K ∈ attackComponents T s, (K.supp.ncard : ℝ)) * Real.sqrt (n : ℝ) :=
            (Finset.sum_mul ..).symm
        _ ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by
            have hsum := sum_attackComponents_ncard T s
            have hle : (∑ K ∈ attackComponents T s, (K.supp.ncard : ℝ)) ≤ (n : ℝ) := by
              rw [← Nat.cast_sum, hsum, ← hn_def]
              exact_mod_cast Nat.sub_le n _
            exact mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
    have hterm2 : (L / (n : ℝ)) * ∑ K ∈ attackComponents T s, ((K.supp.ncard : ℝ) ^ 2) ≤
        L * Real.sqrt (n : ℝ) := by
      calc _ ≤ (L / (n : ℝ)) * ((n : ℝ) * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_sq (div_nonneg hL.le hn_pos.le)
        _ = L * Real.sqrt (n : ℝ) := by field_simp
    nlinarith
  have hpoa := inoculationPoA_ge_of_connected_of_pure hT.1 hC hL hLC s
  have hcost_pos : 0 < (inoculationGame T C L).socialCost s :=
    lt_of_lt_of_le (optCost_inoculationGame_pos T hC hL) (optCost_le_socialCost _ s)
  have hratio : (L / (2 * C + L)) * Real.sqrt (n : ℝ) =
      L * (n : ℝ) / ((2 * C + L) * Real.sqrt (n : ℝ)) := by
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt hn_pos.le
    rw [eq_div_iff (by positivity)]
    calc (L / (2 * C + L)) * Real.sqrt (n : ℝ) * ((2 * C + L) * Real.sqrt (n : ℝ))
        = (L / (2 * C + L) * (2 * C + L)) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = L * (n : ℝ) := by rw [div_mul_cancel₀ _ (by positivity), hsq]
  rw [hratio]
  exact (div_le_div_of_nonneg_left (by positivity) hcost_pos hcost_le).trans hpoa

end TreesLowerBound

end Papers.arxiv_2304_12303
