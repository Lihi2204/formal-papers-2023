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

public import Mathlib.Combinatorics.SimpleGraph.Star
public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Defs
public import Papers.arxiv_2304_12303.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inoculation Game with Threshold-2 Infection

Formalizes Section 1.2.3 (`main.tex:343-372`) and Section 4 (`main.tex:480-510`) of Mason DiCicco,
Henry Poskanzer, and Daniel Reichman, *Inoculation strategies for bounded degree graphs*
(`arXiv:2304.12303`).

In the threshold-2 model, the adversary initially infects a uniformly random pair of distinct nodes
`{u, v}`, and infection spreads among insecure nodes by `2`-neighbor bootstrap percolation
(`SimpleGraph.neighborBootstrapSet` from
`PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Defs`): an insecure node becomes infected
if it is chosen initially or has at least two infected insecure neighbors.

## Main definitions

* `Papers.arxiv_2304_12303.thresholdTwoInfected`: final infected set under pure profile `s` and
  initial pair `(u, v)`.
* `Papers.arxiv_2304_12303.thresholdTwoPureProb`: infection probability of node `i` under pure
  profile `s` averaged uniformly over all distinct pairs `(u, v)`.
* `Papers.arxiv_2304_12303.thresholdTwoGame`, `thresholdTwoPoA`: the threshold-2 inoculation
  `Cslib.GameTheory.CostGame` and its Price of Anarchy.
* `Papers.arxiv_2304_12303.biCenterStarGraph`: the graph `K_{2, n-2}` plus an edge between the
  two central nodes (`main.tex:503`, Figure `fig:bistar`).

## Main results

* `thresholdTwoPoA_starGraph_le`: Theorem `th:starthreshold` (`main.tex:350-359, 485-498`) proving
  `thresholdTwoPoA (starGraph r) C L ≤ 3 / 2` for all `n ≥ 2` and `C, L > 0`.
* `thresholdTwoPoA_biCenterStarGraph_ge`: Theorem `th:poathresholdLB`
  (`main.tex:363-372, 501-509`) proving `thresholdTwoPoA (biCenterStarGraph n) C L ≥ L * n /
  (2 * (C + L))` for all `n ≥ 3` and `C ≥ L > 0`.
-/

public section

namespace Papers.arxiv_2304_12303

open Finset Function Cslib.GameTheory

section ThresholdTwoDefs

variable {V : Type*} [Fintype V]

/-- The final set of infected vertices under threshold-2 bootstrap percolation on `attackGraph G s`
starting from the insecure vertices in `{u, v}`. -/
noncomputable def thresholdTwoInfected (G : SimpleGraph V) (s : V → Bool) (u v : V) : Finset V := by
  classical
  let seed : Finset {x : V // s x = false} :=
    Finset.univ.filter fun x ↦ x.1 = u ∨ x.1 = v
  exact ((attackGraph G s).neighborBootstrapSet 2 seed (Fintype.card V)).image Subtype.val

/-- Probability that node `i` is infected under pure strategy profile `s`, when the adversary picks
a uniformly random pair of distinct nodes. -/
noncomputable def thresholdTwoPureProb (G : SimpleGraph V) (s : V → Bool) (i : V) : ℝ := by
  classical
  exact ((Finset.univ.offDiag.filter fun p : V × V ↦
    i ∈ thresholdTwoInfected G s p.1 p.2).card : ℝ) /
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

private lemma thresholdTwoPureProb_eq [DecidableEq V] (G : SimpleGraph V) (s : V → Bool) (i : V) :
    thresholdTwoPureProb G s i =
      ((Finset.univ.offDiag.filter fun p : V × V ↦
        i ∈ thresholdTwoInfected G s p.1 p.2).card : ℝ) /
          ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  unfold thresholdTwoPureProb
  congr 2
  exact congrArg Finset.card (Finset.filter_congr_decidable ..)

private lemma mem_thresholdTwoInfected_iff [DecidableEq V] (G : SimpleGraph V) (s : V → Bool)
    (u v i : V) :
    i ∈ thresholdTwoInfected G s u v ↔
      ∃ h : s i = false,
        ⟨i, h⟩ ∈ (attackGraph G s).neighborBootstrapSet 2
          (Finset.univ.filter fun x : {x : V // s x = false} ↦ x.1 = u ∨ x.1 = v)
          (Fintype.card V) := by
  unfold thresholdTwoInfected
  have hdec : ∀ (d₁ d₂ : DecidableEq {x : V // s x = false})
      (S : Finset {x : V // s x = false}) (t : ℕ),
      @SimpleGraph.neighborBootstrapSet _ (attackGraph G s) _ d₁ 2 S t =
        @SimpleGraph.neighborBootstrapSet _ (attackGraph G s) _ d₂ 2 S t := by
    intro d₁ d₂ S t
    congr 1
    exact Subsingleton.elim d₁ d₂
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx⟩, hmem, rfl⟩
    refine ⟨hx, ?_⟩
    rw [hdec _ _ _ _] at hmem
    rwa [Finset.filter_congr_decidable] at hmem
  · rintro ⟨hi, hmem⟩
    refine ⟨⟨i, hi⟩, ?_, rfl⟩
    rw [hdec _ _ _ _]
    rwa [Finset.filter_congr_decidable]

/-- The threshold-2 inoculation game on `G` with inoculation cost `C` and infection cost `L`. -/
noncomputable def thresholdTwoGame (G : SimpleGraph V) (C L : ℝ) :
    CostGame V (fun _ ↦ Bool) where
  cost i s := if s i then C else L * thresholdTwoPureProb G s i

/-- Player cost formula in `thresholdTwoGame`. -/
theorem thresholdTwoGame_cost (G : SimpleGraph V) (C L : ℝ) (i : V) (s : V → Bool) :
    (thresholdTwoGame G C L).cost i s = if s i then C else L * thresholdTwoPureProb G s i := by
  unfold thresholdTwoGame; rfl

/-- Bootstrap percolation stabilizes within `Fintype.card W` steps. -/
theorem neighborBootstrapSet_card_eq_step {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (r : ℕ) (S : Finset W) :
    H.neighborBootstrapStep r (H.neighborBootstrapSet r S (Fintype.card W)) =
      H.neighborBootstrapSet r S (Fintype.card W) := by
  have hfix : ∀ t₁ t₂ : ℕ, t₁ ≤ t₂ →
      H.neighborBootstrapStep r (H.neighborBootstrapSet r S t₁) = H.neighborBootstrapSet r S t₁ →
      H.neighborBootstrapSet r S t₂ = H.neighborBootstrapSet r S t₁ := by
    intro t₁ t₂ hle hst
    induction t₂, hle using Nat.le_induction with
    | base => rfl
    | succ k _ ih =>
      rw [SimpleGraph.neighborBootstrapSet_succ, ih, hst]
  by_contra hne
  have hstrict : ∀ k ≤ Fintype.card W,
      (H.neighborBootstrapSet r S k).card < (H.neighborBootstrapSet r S (k + 1)).card := by
    intro k hk
    have hsub : H.neighborBootstrapSet r S k ⊆ H.neighborBootstrapSet r S (k + 1) :=
      H.neighborBootstrapSet_mono_time r S (Nat.le_succ k)
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hne ?_⟩)
    have hstep_k : H.neighborBootstrapStep r (H.neighborBootstrapSet r S k) =
        H.neighborBootstrapSet r S k := by
      rw [← SimpleGraph.neighborBootstrapSet_succ, ← heq]
    have hcard_eq := hfix k (Fintype.card W) hk hstep_k
    rw [hcard_eq, hstep_k]
  have hgrow : ∀ k ≤ Fintype.card W + 1, k ≤ (H.neighborBootstrapSet r S k).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hm : m ≤ Fintype.card W := by omega
      have hlt := hstrict m hm
      have hprev := ih (by omega)
      omega
  have hle_card : (H.neighborBootstrapSet r S (Fintype.card W + 1)).card ≤ Fintype.card W :=
    Finset.card_le_univ _
  have hge := hgrow (Fintype.card W + 1) le_rfl
  omega

/-- Every insecure node chosen in the initial pair `{u, v}` is infected. -/
theorem mem_thresholdTwoInfected_of_eq (G : SimpleGraph V) {s : V → Bool} {u v i : V}
    (hi : s i = false) (huv : i = u ∨ i = v) :
    i ∈ thresholdTwoInfected G s u v := by
  classical
  unfold thresholdTwoInfected
  refine Finset.mem_image.mpr ⟨⟨i, hi⟩, ?_, rfl⟩
  exact (attackGraph G s).subset_neighborBootstrapSet 2 _ (Fintype.card V)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)

/-- An insecure node whose degree in `G` is at most `1` is infected under threshold-2 percolation if
and only if it is one of the two initially chosen nodes. -/
theorem mem_thresholdTwoInfected_iff_of_degree_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : V → Bool} {u v i : V} (hi : s i = false) (hdeg : G.degree i ≤ 1) :
    i ∈ thresholdTwoInfected G s u v ↔ i = u ∨ i = v := by
  classical
  constructor
  · intro hmem
    unfold thresholdTwoInfected at hmem
    obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp hmem
    have hx_eq : x = ⟨i, hi⟩ := Subtype.ext hxi
    subst hx_eq
    let seed : Finset {y : V // s y = false} := Finset.univ.filter fun y ↦ y.1 = u ∨ y.1 = v
    have hstep : ∀ t : ℕ, ⟨i, hi⟩ ∈ (attackGraph G s).neighborBootstrapSet 2 seed t →
        i = u ∨ i = v := by
      intro t
      induction t with
      | zero =>
        rw [SimpleGraph.neighborBootstrapSet_zero]
        intro h
        exact (Finset.mem_filter.mp h).2
      | succ k ih =>
        rw [SimpleGraph.neighborBootstrapSet_succ, SimpleGraph.mem_neighborBootstrapStep]
        rintro (hprev | h2)
        · exact ih hprev
        · exfalso
          have hcard_le :
              (#{w ∈ (attackGraph G s).neighborBootstrapSet 2 seed k |
                (attackGraph G s).Adj ⟨i, hi⟩ w}) ≤ G.degree i := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            rw [← Finset.card_image_of_injective _ Subtype.val_injective]
            refine Finset.card_le_card fun y hy ↦ ?_
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
            exact (SimpleGraph.mem_neighborFinset G i w.1).mpr
              ((attackGraph_adj G s ⟨i, hi⟩ w).mp (Finset.mem_filter.mp hw).2)
          omega
    exact hstep (Fintype.card V) hx
  · exact mem_thresholdTwoInfected_of_eq G hi

private lemma card_offDiag_univ_eq_mul :
    (Finset.univ : Finset V).offDiag.card = Fintype.card V * (Fintype.card V - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ]
  cases hn : Fintype.card V with
  | zero => simp
  | succ m =>
    rw [Nat.succ_sub_one, Nat.mul_succ, Nat.add_sub_cancel]

private lemma card_offDiag_filter_eq [DecidableEq V] (i : V) :
    ((Finset.univ : Finset V).offDiag.filter fun p : V × V ↦ i = p.1 ∨ i = p.2).card =
      2 * (Fintype.card V - 1) := by
  let A : Finset (V × V) := (Finset.univ.erase i).image fun v ↦ (i, v)
  let B : Finset (V × V) := (Finset.univ.erase i).image fun u ↦ (u, i)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hpA
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hpB
    have h1 : u = i := congrArg Prod.fst heq
    exact (Finset.mem_erase.mp hu).1 h1
  have hEq : ((Finset.univ : Finset V).offDiag.filter fun p : V × V ↦ i = p.1 ∨ i = p.2) =
      A ∪ B := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
      A, B, Finset.mem_image, Finset.mem_erase, and_true, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · left; exact ⟨b, hne.symm, rfl, rfl⟩
      · right; exact ⟨a, hne, rfl, rfl⟩
    · rintro (⟨v, hv, rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩)
      · exact ⟨hv.symm, Or.inl rfl⟩
      · exact ⟨hu, Or.inr rfl⟩
  rw [hEq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  omega

/-- Every pure infection probability lies in `[0, 1]`. -/
theorem thresholdTwoPureProb_le_one (G : SimpleGraph V) (s : V → Bool) (i : V)
    (hn : 2 ≤ Fintype.card V) :
    thresholdTwoPureProb G s i ≤ 1 := by
  classical
  unfold thresholdTwoPureProb
  have hden_pos : (0 : ℝ) < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have h1 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    nlinarith
  rw [div_le_one hden_pos]
  have hle : ((Finset.univ.offDiag.filter fun p : V × V ↦
      i ∈ thresholdTwoInfected G s p.1 p.2).card) ≤ Fintype.card V * (Fintype.card V - 1) := by
    rw [← card_offDiag_univ_eq_mul]
    exact Finset.card_filter_le _ _
  have hcast : ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hcast]
  exact_mod_cast hle

/-- Every insecure node has threshold-2 infection probability at least `2 / n`. -/
theorem two_div_card_le_thresholdTwoPureProb (G : SimpleGraph V) {s : V → Bool} {i : V}
    (hi : s i = false) (hn : 2 ≤ Fintype.card V) :
    2 / (Fintype.card V : ℝ) ≤ thresholdTwoPureProb G s i := by
  classical
  unfold thresholdTwoPureProb
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hsub : (Finset.univ.offDiag.filter fun p : V × V ↦ i = p.1 ∨ i = p.2) ⊆
      (Finset.univ.offDiag.filter fun p : V × V ↦ i ∈ thresholdTwoInfected G s p.1 p.2) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, mem_thresholdTwoInfected_of_eq G hi hp.2⟩
  have hcard : 2 * (Fintype.card V - 1) ≤
      (Finset.univ.offDiag.filter fun p : V × V ↦ i ∈ thresholdTwoInfected G s p.1 p.2).card := by
    rw [← card_offDiag_filter_eq i]
    exact Finset.card_le_card hsub
  have hcard_r : 2 * ((Fintype.card V : ℝ) - 1) ≤
      ((Finset.univ.offDiag.filter fun p : V × V ↦
        i ∈ thresholdTwoInfected G s p.1 p.2).card : ℝ) := by
    have hcast : ((2 * (Fintype.card V - 1) : ℕ) : ℝ) = 2 * ((Fintype.card V : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hcard
  rw [div_le_div_iff₀ hn_pos (mul_pos hn_pos hnm1_pos)]
  nlinarith

/-- An insecure node of degree at most `1` has exact threshold-2 infection probability `2 / n`. -/
theorem thresholdTwoPureProb_eq_two_div_of_degree_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : V → Bool} {i : V} (hi : s i = false) (hdeg : G.degree i ≤ 1) (hn : 2 ≤ Fintype.card V) :
    thresholdTwoPureProb G s i = 2 / (Fintype.card V : ℝ) := by
  classical
  unfold thresholdTwoPureProb
  have hEq : (Finset.univ.offDiag.filter fun p : V × V ↦ i ∈ thresholdTwoInfected G s p.1 p.2) =
      (Finset.univ.offDiag.filter fun p : V × V ↦ i = p.1 ∨ i = p.2) := by
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦ mem_thresholdTwoInfected_iff_of_degree_le_one G hi hdeg
  rw [hEq, card_offDiag_filter_eq i, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega),
    Nat.cast_one]
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  field_simp

end ThresholdTwoDefs

section ThresholdTwoPoA

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Price of Anarchy of the threshold-2 inoculation game on `G`. -/
noncomputable def thresholdTwoPoA (G : SimpleGraph V) (C L : ℝ) : ℝ :=
  priceOfAnarchy (thresholdTwoGame G C L)

/-- Ratio characterization of `thresholdTwoPoA`. -/
theorem thresholdTwoPoA_eq_div (G : SimpleGraph V) (C L : ℝ) :
    thresholdTwoPoA G C L =
      worstNashCost (thresholdTwoGame G C L) / optCost (thresholdTwoGame G C L) := by
  unfold thresholdTwoPoA; exact priceOfAnarchy_eq_div _

/-- Universal lower bound on the optimal social cost of the threshold-2 inoculation game on any
graph with `n ≥ 2` vertices: `min (C * n) (2 * L) ≤ optCost`. -/
theorem min_le_optCost_thresholdTwoGame (G : SimpleGraph V) {C L : ℝ} (hL : 0 < L)
    (hn : 2 ≤ Fintype.card V) :
    min (C * (Fintype.card V : ℝ)) (2 * L) ≤ optCost (thresholdTwoGame G C L) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  refine le_optCost_of_forall_pure _ fun s ↦ ?_
  unfold CostGame.socialCost
  have hmin : min (C * (Fintype.card V : ℝ)) (2 * L) =
      min C (2 * L / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) := by
    rw [min_mul_of_nonneg _ _ hn_pos.le, div_mul_cancel₀ _ hn_pos.ne']
  rw [hmin]
  calc min C (2 * L / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)
      = ∑ _i : V, min C (2 * L / (Fintype.card V : ℝ)) := by simp [mul_comm]
    _ ≤ ∑ i : V, (thresholdTwoGame G C L).cost i s := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [thresholdTwoGame_cost]
        split_ifs with hsi
        · exact min_le_left _ _
        · have hsf : s i = false := Bool.eq_false_iff.mpr hsi
          refine (min_le_right _ _).trans ?_
          have hp := two_div_card_le_thresholdTwoPureProb G hsf hn
          calc 2 * L / (Fintype.card V : ℝ) = L * (2 / (Fintype.card V : ℝ)) := by ring
            _ ≤ L * thresholdTwoPureProb G s i := mul_le_mul_of_nonneg_left hp hL.le

/-- **Theorem `th:starthreshold`** (`main.tex:350-359, 485-498`): in the threshold-2 inoculation
game on the star graph `K_{1, n-1}` (`n ≥ 2`), the Price of Anarchy is bounded by `3 / 2` for all
positive costs `C, L > 0`. -/
theorem thresholdTwoPoA_starGraph_le (r : V) {C L : ℝ} (hC : 0 < C) (hL : 0 < L)
    (hn : 2 ≤ Fintype.card V) :
    thresholdTwoPoA (SimpleGraph.starGraph r) C L ≤ 3 / 2 := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hopt_lb := min_le_optCost_thresholdTwoGame (SimpleGraph.starGraph r) (C := C) hL hn
  have hopt_pos : 0 < optCost (thresholdTwoGame (SimpleGraph.starGraph r) C L) :=
    lt_of_lt_of_le (lt_min (mul_pos hC hn_pos) (by positivity)) hopt_lb
  have hworst_le :
      worstNashCost (thresholdTwoGame (SimpleGraph.starGraph r) C L) ≤
        min C L + ((Fintype.card V : ℝ) - 1) * min C (2 * L / (Fintype.card V : ℝ)) := by
    refine worstNashCost_le_of_forall_isMixedNash _ fun p hp ↦ ?_
    have hsum : ∀ j, ∑ b, p j b = 1 := fun j ↦ (hp.1 j).sum_eq_one
    have hdev_true : ∀ i : V, (thresholdTwoGame (SimpleGraph.starGraph r) C L).deviationCost p i
        true = C := fun i ↦ by
      rw [CostGame.deviationCost_def]
      simp only [thresholdTwoGame_cost, Function.update_self, ↓reduceIte]
      rw [← Finset.sum_mul, sum_productWeight hsum, one_mul]
    rw [expectedSocialCost_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hroot : (thresholdTwoGame (SimpleGraph.starGraph r) C L).expectedCost p r ≤ min C L := by
      refine le_min ?_ ?_
      · calc _ ≤ (thresholdTwoGame (SimpleGraph.starGraph r) C L).deviationCost p r true :=
              hp.2 r true
          _ = C := hdev_true r
      · calc _ ≤ (thresholdTwoGame (SimpleGraph.starGraph r) C L).deviationCost p r false :=
              hp.2 r false
          _ = ∑ s : V → Bool, productWeight p s *
                (L * thresholdTwoPureProb (SimpleGraph.starGraph r)
                  (Function.update s r false) r) := by
              rw [CostGame.deviationCost_def]
              simp only [thresholdTwoGame_cost, Function.update_self, Bool.false_eq_true,
                ↓reduceIte]
          _ ≤ ∑ s : V → Bool, productWeight p s * L := by
              refine Finset.sum_le_sum fun s _ ↦ ?_
              have hle : L * thresholdTwoPureProb (SimpleGraph.starGraph r)
                  (Function.update s r false) r ≤ L := by
                simpa using mul_le_mul_of_nonneg_left
                  (thresholdTwoPureProb_le_one (SimpleGraph.starGraph r) _ r hn) hL.le
              exact mul_le_mul_of_nonneg_left hle
                (productWeight_nonneg (fun j b ↦ (hp.1 j).nonneg b) s)
          _ = L := by rw [← Finset.sum_mul, sum_productWeight hsum, one_mul]
    have hleaf : ∀ i ∈ Finset.univ.erase r,
        (thresholdTwoGame (SimpleGraph.starGraph r) C L).expectedCost p i ≤
          min C (2 * L / (Fintype.card V : ℝ)) := by
      intro i hi
      have hir : i ≠ r := (Finset.mem_erase.mp hi).1
      refine le_min ?_ ?_
      · calc _ ≤ (thresholdTwoGame (SimpleGraph.starGraph r) C L).deviationCost p i true :=
              hp.2 i true
          _ = C := hdev_true i
      · calc _ ≤ (thresholdTwoGame (SimpleGraph.starGraph r) C L).deviationCost p i false :=
              hp.2 i false
          _ = 2 * L / (Fintype.card V : ℝ) := by
              rw [CostGame.deviationCost_def]
              have hdeg : (SimpleGraph.starGraph r).degree i ≤ 1 := by
                rw [SimpleGraph.degree_starGraph_of_ne_center hir]
              have hprob : ∀ s : V → Bool,
                  thresholdTwoPureProb (SimpleGraph.starGraph r) (Function.update s i false) i =
                    2 / (Fintype.card V : ℝ) := fun s ↦
                thresholdTwoPureProb_eq_two_div_of_degree_le_one _
                  (Function.update_self i false s) hdeg hn
              simp only [thresholdTwoGame_cost, Function.update_self, Bool.false_eq_true,
                ↓reduceIte, hprob]
              rw [← Finset.sum_mul, sum_productWeight hsum, one_mul]
              ring
    have hleaves : ∑ i ∈ Finset.univ.erase r,
        (thresholdTwoGame (SimpleGraph.starGraph r) C L).expectedCost p i ≤
          ((Fintype.card V : ℝ) - 1) * min C (2 * L / (Fintype.card V : ℝ)) := by
      calc _ ≤ ∑ _i ∈ Finset.univ.erase r, min C (2 * L / (Fintype.card V : ℝ)) :=
            Finset.sum_le_sum hleaf
        _ = ((Finset.univ.erase r).card : ℝ) * min C (2 * L / (Fintype.card V : ℝ)) := by
            simp
        _ = ((Fintype.card V : ℝ) - 1) * min C (2 * L / (Fintype.card V : ℝ)) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
              Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  rw [thresholdTwoPoA_eq_div, div_le_iff₀ hopt_pos]
  by_cases hCL : C * (Fintype.card V : ℝ) ≤ 2 * L
  · have hopt_ge : C * (Fintype.card V : ℝ) ≤
        optCost (thresholdTwoGame (SimpleGraph.starGraph r) C L) := by
      rwa [min_eq_left hCL] at hopt_lb
    have h1 : min C L ≤ C := min_le_left _ _
    have h2 : min C (2 * L / (Fintype.card V : ℝ)) ≤ C := min_le_left _ _
    have hn1 : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
      linarith
    have hnum : min C L + ((Fintype.card V : ℝ) - 1) * min C (2 * L / (Fintype.card V : ℝ)) ≤
        C * (Fintype.card V : ℝ) := by nlinarith
    nlinarith
  · push Not at hCL
    have hopt_ge : 2 * L ≤ optCost (thresholdTwoGame (SimpleGraph.starGraph r) C L) := by
      rwa [min_eq_right hCL.le] at hopt_lb
    have h1 : min C L ≤ L := min_le_right _ _
    have h2 : min C (2 * L / (Fintype.card V : ℝ)) ≤ 2 * L / (Fintype.card V : ℝ) :=
      min_le_right _ _
    have hn1 : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
      linarith
    have h3 : ((Fintype.card V : ℝ) - 1) * (2 * L / (Fintype.card V : ℝ)) ≤ 2 * L := by
      rw [mul_div_assoc', div_le_iff₀ hn_pos]
      nlinarith
    have hnum : min C L + ((Fintype.card V : ℝ) - 1) * min C (2 * L / (Fintype.card V : ℝ)) ≤
        3 * L := by nlinarith
    nlinarith

end ThresholdTwoPoA

section BiCenterStarLowerBound

/-- The graph `K_{2, n-2}` plus an edge between the two central vertices `0` and `1`
(`main.tex:503`, Figure `fig:bistar`). -/
def biCenterStarGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u.1 < 2 ∨ v.1 < 2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `biCenterStarGraph`. -/
@[simp]
theorem biCenterStarGraph_adj {n : ℕ} (u v : Fin n) :
    (biCenterStarGraph n).Adj u v ↔ u ≠ v ∧ (u.1 < 2 ∨ v.1 < 2) := by
  unfold biCenterStarGraph; rfl

/-- `biCenterStarGraph n` is connected for all `n ≥ 1`. -/
theorem biCenterStarGraph_connected {n : ℕ} (hn : 1 ≤ n) :
    (biCenterStarGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h0 : ∀ w : Fin n, (biCenterStarGraph n).Reachable ⟨0, hn⟩ w := fun w ↦ by
    by_cases hw : w = ⟨0, hn⟩
    · subst hw; exact .rfl
    · exact SimpleGraph.Adj.reachable ⟨Ne.symm hw, Or.inl (by dsimp only; omega)⟩
  exact (h0 u).symm.trans (h0 v)

private lemma biCenterStarGraph_allFalse_infected_univ {n : ℕ} (hn : 3 ≤ n)
    {u v : Fin n} (huv : u ≠ v) :
    thresholdTwoInfected (biCenterStarGraph n) (fun _ ↦ false) u v = Finset.univ := by
  ext w
  simp only [Finset.mem_univ, iff_true]
  rw [mem_thresholdTwoInfected_iff]
  refine ⟨rfl, ?_⟩
  let G := biCenterStarGraph n
  let s : Fin n → Bool := fun _ ↦ false
  have : DecidableRel (attackGraph G s).Adj := Classical.decRel _
  let seed : Finset {x : Fin n // s x = false} := Finset.univ.filter fun x ↦ x.1 = u ∨ x.1 = v
  have h0_step1 : ⟨⟨0, by omega⟩, rfl⟩ ∈ (attackGraph G s).neighborBootstrapSet 2 seed 1 := by
    change ⟨⟨0, by omega⟩, rfl⟩ ∈ (attackGraph G s).neighborBootstrapSet 2 seed (0 + 1)
    rw [SimpleGraph.neighborBootstrapSet_succ, SimpleGraph.mem_neighborBootstrapStep,
      SimpleGraph.neighborBootstrapSet_zero]
    by_cases h0 : (⟨0, by omega⟩ : Fin n) = u ∨ (⟨0, by omega⟩ : Fin n) = v
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
    · right
      have hu0 : (⟨0, by omega⟩ : Fin n) ≠ u := fun h ↦ h0 (Or.inl h)
      have hv0 : (⟨0, by omega⟩ : Fin n) ≠ v := fun h ↦ h0 (Or.inr h)
      have hpair : ({⟨u, rfl⟩, ⟨v, rfl⟩} : Finset {x : Fin n // s x = false}) ⊆
          seed.filter fun z ↦ (attackGraph G s).Adj ⟨⟨0, by omega⟩, rfl⟩ z := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rcases hz with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by tauto⟩
        · rcases hz with rfl | rfl
          · rw [attackGraph_adj, biCenterStarGraph_adj]; exact ⟨hu0, Or.inl (by dsimp only; omega)⟩
          · rw [attackGraph_adj, biCenterStarGraph_adj]; exact ⟨hv0, Or.inl (by dsimp only; omega)⟩
      calc 2 = ({⟨u, rfl⟩, ⟨v, rfl⟩} : Finset {x : Fin n // s x = false}).card := by
            rw [Finset.card_pair (fun h ↦ huv (congrArg Subtype.val h))]
        _ ≤ _ := Finset.card_le_card hpair
  have h1_step1 : ⟨⟨1, by omega⟩, rfl⟩ ∈ (attackGraph G s).neighborBootstrapSet 2 seed 1 := by
    change ⟨⟨1, by omega⟩, rfl⟩ ∈ (attackGraph G s).neighborBootstrapSet 2 seed (0 + 1)
    rw [SimpleGraph.neighborBootstrapSet_succ, SimpleGraph.mem_neighborBootstrapStep,
      SimpleGraph.neighborBootstrapSet_zero]
    by_cases h1 : (⟨1, by omega⟩ : Fin n) = u ∨ (⟨1, by omega⟩ : Fin n) = v
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · right
      have hu1 : (⟨1, by omega⟩ : Fin n) ≠ u := fun h ↦ h1 (Or.inl h)
      have hv1 : (⟨1, by omega⟩ : Fin n) ≠ v := fun h ↦ h1 (Or.inr h)
      have hpair : ({⟨u, rfl⟩, ⟨v, rfl⟩} : Finset {x : Fin n // s x = false}) ⊆
          seed.filter fun z ↦ (attackGraph G s).Adj ⟨⟨1, by omega⟩, rfl⟩ z := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rcases hz with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by tauto⟩
        · rcases hz with rfl | rfl
          · rw [attackGraph_adj, biCenterStarGraph_adj]; exact ⟨hu1, Or.inl (by dsimp only; omega)⟩
          · rw [attackGraph_adj, biCenterStarGraph_adj]; exact ⟨hv1, Or.inl (by dsimp only; omega)⟩
      calc 2 = ({⟨u, rfl⟩, ⟨v, rfl⟩} : Finset {x : Fin n // s x = false}).card := by
            rw [Finset.card_pair (fun h ↦ huv (congrArg Subtype.val h))]
        _ ≤ _ := Finset.card_le_card hpair
  have hw_step2 : ⟨w, rfl⟩ ∈ (attackGraph G s).neighborBootstrapSet 2 seed 2 := by
    change ⟨w, rfl⟩ ∈ (attackGraph G s).neighborBootstrapSet 2 seed (1 + 1)
    rw [SimpleGraph.neighborBootstrapSet_succ, SimpleGraph.mem_neighborBootstrapStep]
    by_cases hw0 : w = ⟨0, by omega⟩
    · left; subst hw0; exact h0_step1
    · by_cases hw1 : w = ⟨1, by omega⟩
      · left; subst hw1; exact h1_step1
      · right
        have hpair :
            ({⟨⟨0, by omega⟩, rfl⟩, ⟨⟨1, by omega⟩, rfl⟩} :
              Finset {x : Fin n // s x = false}) ⊆
              ((attackGraph G s).neighborBootstrapSet 2 seed 1).filter fun z ↦
                (attackGraph G s).Adj ⟨w, rfl⟩ z := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨h0_step1, by
              rw [attackGraph_adj, biCenterStarGraph_adj]
              exact ⟨hw0, Or.inr (by dsimp only; omega)⟩⟩
          · exact Finset.mem_filter.mpr ⟨h1_step1, by
              rw [attackGraph_adj, biCenterStarGraph_adj]
              exact ⟨hw1, Or.inr (by dsimp only; omega)⟩⟩
        have hne01 : (⟨⟨0, by omega⟩, rfl⟩ : {x : Fin n // s x = false}) ≠
            ⟨⟨1, by omega⟩, rfl⟩ := by
          intro h
          have := congrArg (fun x : {x : Fin n // s x = false} ↦ x.1.1) h
          dsimp only at this; omega
        calc 2 = ({⟨⟨0, by omega⟩, rfl⟩, ⟨⟨1, by omega⟩, rfl⟩} :
              Finset {x : Fin n // s x = false}).card := by rw [Finset.card_pair hne01]
          _ ≤ _ := Finset.card_le_card hpair
  have hle : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  exact (attackGraph G s).neighborBootstrapSet_mono_time 2 seed hle hw_step2

/-- **Theorem `th:poathresholdLB`** (`main.tex:363-372, 501-509`): for all `n ≥ 3` and
`C ≥ L > 0`, the connected `n`-vertex graph `biCenterStarGraph n` satisfies
`thresholdTwoPoA (biCenterStarGraph n) C L ≥ L * n / (2 * (C + L))`. -/
theorem thresholdTwoPoA_biCenterStarGraph_ge {n : ℕ} (hn : 3 ≤ n) {C L : ℝ}
    (hL : 0 < L) (hLC : L ≤ C) :
    L * (n : ℝ) / (2 * (C + L)) ≤ thresholdTwoPoA (biCenterStarGraph n) C L := by
  classical
  have hC : 0 < C := lt_of_lt_of_le hL hLC
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hprob_allFalse : ∀ i : Fin n,
      thresholdTwoPureProb (biCenterStarGraph n) (fun _ ↦ false) i = 1 := by
    intro i
    rw [thresholdTwoPureProb_eq]
    have hfilt : (Finset.univ.offDiag.filter fun p : Fin n × Fin n ↦
        i ∈ thresholdTwoInfected (biCenterStarGraph n) (fun _ ↦ false) p.1 p.2) =
        Finset.univ.offDiag := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        and_iff_left_iff_imp]
      intro huv
      rw [biCenterStarGraph_allFalse_infected_univ hn huv]
      exact Finset.mem_univ i
    rw [hfilt, card_offDiag_univ_eq_mul, Fintype.card_fin, Nat.cast_mul, Nat.cast_sub (by omega),
      Nat.cast_one]
    field_simp
  have hNE_allFalse : (thresholdTwoGame (biCenterStarGraph n) C L).IsPureNash (fun _ ↦ false) := by
    intro i b
    cases b
    · rw [Function.update_eq_self]
    · simp only [thresholdTwoGame_cost, Bool.false_eq_true, ↓reduceIte, Function.update_self,
        hprob_allFalse, mul_one]
      exact hLC
  have hworst_ge : L * (n : ℝ) ≤ worstNashCost (thresholdTwoGame (biCenterStarGraph n) C L) := by
    have hsc : (thresholdTwoGame (biCenterStarGraph n) C L).socialCost (fun _ ↦ false) =
        L * (n : ℝ) := by
      unfold CostGame.socialCost
      simp [thresholdTwoGame_cost, hprob_allFalse, mul_comm]
    rw [← hsc]
    exact socialCost_le_worstNashCost_of_isPureNash _ hNE_allFalse
  let s : Fin n → Bool := fun v ↦ decide (v.1 < 2)
  have hprob_s : ∀ i : Fin n, s i = false →
      thresholdTwoPureProb (biCenterStarGraph n) s i = 2 / (n : ℝ) := by
    intro i hi
    rw [thresholdTwoPureProb_eq]
    have hmem_iff : ∀ u v : Fin n,
        i ∈ thresholdTwoInfected (biCenterStarGraph n) s u v ↔ i = u ∨ i = v := by
      intro u v
      constructor
      · intro hmem
        rw [mem_thresholdTwoInfected_iff] at hmem
        obtain ⟨_, hx⟩ := hmem
        let seed : Finset {y : Fin n // s y = false} :=
          Finset.univ.filter fun y ↦ y.1 = u ∨ y.1 = v
        have hstep : ∀ t : ℕ, ⟨i, hi⟩ ∈ (attackGraph (biCenterStarGraph n) s).neighborBootstrapSet
            2 seed t → i = u ∨ i = v := by
          intro t
          induction t with
          | zero =>
            rw [SimpleGraph.neighborBootstrapSet_zero]
            intro h; exact (Finset.mem_filter.mp h).2
          | succ k ih =>
            rw [SimpleGraph.neighborBootstrapSet_succ, SimpleGraph.mem_neighborBootstrapStep]
            rintro (hprev | h2)
            · exact ih hprev
            · exfalso
              have hemp : ({w ∈ (attackGraph (biCenterStarGraph n) s).neighborBootstrapSet 2 seed k
                  | (attackGraph (biCenterStarGraph n) s).Adj ⟨i, hi⟩ w}).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro w _ hadj
                rw [attackGraph_adj, biCenterStarGraph_adj] at hadj
                have hi2 : ¬ i.1 < 2 := by simpa [s] using hi
                have hw2 : ¬ w.1.1 < 2 := by simpa [s] using w.2
                rcases hadj.2 with h | h
                · exact hi2 h
                · exact hw2 h
              omega
        exact hstep (Fintype.card (Fin n)) hx
      · exact mem_thresholdTwoInfected_of_eq _ hi
    have hfilt : (Finset.univ.offDiag.filter fun p : Fin n × Fin n ↦
        i ∈ thresholdTwoInfected (biCenterStarGraph n) s p.1 p.2) =
        (Finset.univ.offDiag.filter fun p : Fin n × Fin n ↦ i = p.1 ∨ i = p.2) := by
      ext p
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ ↦ hmem_iff p.1 p.2
    rw [hfilt, card_offDiag_filter_eq i, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
  have hcost_s : (thresholdTwoGame (biCenterStarGraph n) C L).socialCost s ≤ 2 * (C + L) := by
    unfold CostGame.socialCost
    have hsum_split :
        ∑ i : Fin n, (thresholdTwoGame (biCenterStarGraph n) C L).cost i s =
          (∑ i ∈ Finset.univ.filter (fun v : Fin n ↦ s v = true), C) +
            ∑ i ∈ Finset.univ.filter (fun v : Fin n ↦ s v = false), L * (2 / (n : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin n ↦ s v = true)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [thresholdTwoGame_cost, (Finset.mem_filter.mp hi).2]; simp
      · have hflt : Finset.univ.filter (fun v : Fin n ↦ ¬ s v = true) =
            Finset.univ.filter (fun v : Fin n ↦ s v = false) := by
          ext v; cases s v <;> simp
        rw [hflt]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hif : s i = false := (Finset.mem_filter.mp hi).2
        simp only [thresholdTwoGame_cost, hif, Bool.false_eq_true, ↓reduceIte, hprob_s i hif]
    rw [hsum_split]
    have hcard_true : (Finset.univ.filter (fun v : Fin n ↦ s v = true)).card = 2 := by
      have hEq : Finset.univ.filter (fun v : Fin n ↦ s v = true) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, s, decide_eq_true_eq, Fin.ext_iff]
        omega
      rw [hEq, Finset.card_pair]
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hcard_false : (Finset.univ.filter (fun v : Fin n ↦ s v = false)).card ≤ n :=
      (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
    simp only [Finset.sum_const, nsmul_eq_mul, hcard_true, Nat.cast_ofNat]
    have hterm2 : ((Finset.univ.filter (fun v : Fin n ↦ s v = false)).card : ℝ) *
        (L * (2 / (n : ℝ))) ≤ 2 * L := by
      calc _ ≤ (n : ℝ) * (L * (2 / (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_false) (by positivity)
        _ = 2 * L := by field_simp
    linarith
  have hopt_pos : 0 < optCost (thresholdTwoGame (biCenterStarGraph n) C L) := by
    have hlb := min_le_optCost_thresholdTwoGame (biCenterStarGraph n) (C := C) hL
      (by rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin] at hlb
    exact lt_of_lt_of_le (lt_min (by positivity) (by positivity)) hlb
  have hopt_le : optCost (thresholdTwoGame (biCenterStarGraph n) C L) ≤ 2 * (C + L) :=
    (optCost_le_socialCost _ s).trans hcost_s
  rw [thresholdTwoPoA_eq_div]
  calc L * (n : ℝ) / (2 * (C + L))
      ≤ L * (n : ℝ) / optCost (thresholdTwoGame (biCenterStarGraph n) C L) :=
        div_le_div_of_nonneg_left (by positivity) hopt_pos hopt_le
    _ ≤ worstNashCost (thresholdTwoGame (biCenterStarGraph n) C L) /
          optCost (thresholdTwoGame (biCenterStarGraph n) C L) :=
        div_le_div_of_nonneg_right hworst_ge hopt_pos.le

end BiCenterStarLowerBound

end Papers.arxiv_2304_12303
