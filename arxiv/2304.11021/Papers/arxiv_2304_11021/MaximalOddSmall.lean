module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.MaximalBounds

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Odd-Order Circulant Graphs and Small Cases (`9 ≤ n ≤ 21`) for arXiv:2304.11021

This module proves basic structural properties of `consecutiveCirculant (2 * f + 3) f` and
`cycleComplementGraph (2 * f + 3)` (adjacency characterizations, regularity, edge counts,
connectivity, Eulerianity, and the isomorphism `cycleComplementGraph (2 * f + 3) ≃g
consecutiveCirculant (2 * f + 3) f`), together with the explicit avoiding Eulerian circuit
constructions for odd orders `n ∈ {9, 11, 13, 15, 17, 19, 21}` in Theorem `thm:oddncirc` of
`arXiv:2304.11021` (Section 2, lines 159–210).

## Main declarations

- `Papers.arxiv_2304_11021.consecutiveCirculant_adj_iff_sub_ne`
- `Papers.arxiv_2304_11021.consecutiveCirculant_isRegularOfDegree`
- `Papers.arxiv_2304_11021.consecutiveCirculant_edgeFinset_card`
- `Papers.arxiv_2304_11021.consecutiveCirculant_isEulerianGraph`
- `Papers.arxiv_2304_11021.cycleComplementGraph_isRegularOfDegree`
- `Papers.arxiv_2304_11021.cycleComplementGraph_iso_consecutiveCirculant`
- `Papers.arxiv_2304_11021.consecutiveCirculant_isDoublyEulerian_small`
- `Papers.arxiv_2304_11021.cycleComplementGraph_thirteen_isDoublyEulerian`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 2, lines 159–210):
- `\label{thm:oddncirc}` (small cases `n = 9, 11, 13, 15, 17, 19, 21` and shared circulant API).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

private lemma isAvoidingPair_copy_small {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u u' : V} {C₁ C₂ : G.Walk u u} (h : G.IsAvoidingPair C₁ C₂) (hu : u = u') :
    G.IsAvoidingPair (C₁.copy hu hu) (C₂.copy hu hu) := by
  subst hu; exact h

private lemma circulant_doubly_of_zero {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] (s : Set V) [DecidableRel (circulantGraph s).Adj]
    (heul : (circulantGraph s).IsEulerianGraph)
    (h0 : ∃ C₁ C₂ : (circulantGraph s).Walk 0 0, (circulantGraph s).IsAvoidingPair C₁ C₂) :
    (circulantGraph s).IsDoublyEulerian := by
  refine ⟨heul, fun v ↦ ?_⟩
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := h0
  let φ : circulantGraph s ≃g circulantGraph s :=
    { toFun := fun x ↦ x + v
      invFun := fun x ↦ x - v
      left_inv := fun x ↦ add_sub_cancel_right x v
      right_inv := fun x ↦ sub_add_cancel x v
      map_rel_iff' := by
        intro a b
        simp [circulantGraph_adj] }
  have hφ0 : φ 0 = v := zero_add v
  refine ⟨(C₁.map φ.toHom).copy hφ0 hφ0, (C₂.map φ.toHom).copy hφ0 hφ0, ?_⟩
  exact isAvoidingPair_copy_small ⟨h1.map_iso φ, h2.map_iso φ, hav.map_iso φ⟩ hφ0

/-! ### Structural properties of `consecutiveCirculant` and `cycleComplementGraph` -/

section CirculantStructure

private lemma zmod_val_nat {n : ℕ} {k : ℕ} (hk : k < n) :
    ((k : ℕ) : ZMod n).val = k := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]

private lemma zmod_nat_ne_of_lt {n : ℕ} {a b : ℕ} (ha : a < n) (hb : b < n)
    (hab : a ≠ b) : ((a : ℕ) : ZMod n) ≠ ((b : ℕ) : ZMod n) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [zmod_val_nat ha, zmod_val_nat hb] at hv
  exact hab hv

/-- For `n = 2 * f + 3` (`1 ≤ f`), two vertices `u, v : ZMod n` are adjacent in
`consecutiveCirculant n f` iff `v ≠ u`, `v - u ≠ f + 1`, and `v - u ≠ f + 2`. -/
theorem consecutiveCirculant_adj_iff_sub_ne {f : ℕ} (hf : 1 ≤ f) {u v : ZMod (2 * f + 3)} :
    (consecutiveCirculant (2 * f + 3) f).Adj u v ↔
      v ≠ u ∧ v - u ≠ ((f + 1 : ℕ) : ZMod (2 * f + 3)) ∧
        v - u ≠ ((f + 2 : ℕ) : ZMod (2 * f + 3)) := by
  have : NeZero (2 * f + 3) := ⟨by omega⟩
  rw [consecutiveCirculant_adj]
  have hv_iff : ∀ k : ℕ,
      (u - v = (k : ZMod (2 * f + 3)) ∨ u - v = -(k : ZMod (2 * f + 3)) ∨
        v - u = (k : ZMod (2 * f + 3)) ∨ v - u = -(k : ZMod (2 * f + 3))) ↔
      (v - u = (k : ZMod (2 * f + 3)) ∨ v - u = -(k : ZMod (2 * f + 3))) := by
    intro k
    constructor
    · rintro (h | h | h | h)
      · right; linear_combination -h
      · left; linear_combination -h
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  constructor
  · rintro ⟨hne, k, hk1, hkf, hk⟩
    rw [hv_iff] at hk
    refine ⟨hne.symm, ?_, ?_⟩
    · rcases hk with hk | hk
      · rw [hk]
        exact zmod_nat_ne_of_lt (by omega) (by omega) (by omega)
      · intro heq
        have hsum : ((k + f + 1 : ℕ) : ZMod (2 * f + 3)) = 0 := by
          have h' : (k : ZMod (2 * f + 3)) + ((f + 1 : ℕ) : ZMod (2 * f + 3)) = 0 := by
            linear_combination hk - heq
          simpa [Nat.cast_add, add_assoc] using h'
        have h0 : ((0 : ℕ) : ZMod (2 * f + 3)) = 0 := by simp
        exact zmod_nat_ne_of_lt (by omega : k + f + 1 < 2 * f + 3) (by omega) (by omega)
          (hsum.trans h0.symm)
    · rcases hk with hk | hk
      · rw [hk]
        exact zmod_nat_ne_of_lt (by omega) (by omega) (by omega)
      · intro heq
        have hsum : ((k + f + 2 : ℕ) : ZMod (2 * f + 3)) = 0 := by
          have h' : (k : ZMod (2 * f + 3)) + ((f + 2 : ℕ) : ZMod (2 * f + 3)) = 0 := by
            linear_combination hk - heq
          simpa [Nat.cast_add, add_assoc] using h'
        have h0 : ((0 : ℕ) : ZMod (2 * f + 3)) = 0 := by simp
        exact zmod_nat_ne_of_lt (by omega : k + f + 2 < 2 * f + 3) (by omega) (by omega)
          (hsum.trans h0.symm)
  · rintro ⟨hne, hf1, hf2⟩
    refine ⟨hne.symm, ?_⟩
    let d := (v - u).val
    have hd_lt : d < 2 * f + 3 := ZMod.val_lt _
    have hd_ne0 : d ≠ 0 := by
      intro hd0
      have hv0 : v - u = 0 := by
        rw [← ZMod.natCast_zmod_val (v - u)]
        change (d : ZMod (2 * f + 3)) = 0
        rw [hd0]; simp
      exact hne (sub_eq_zero.mp hv0)
    have hd_ne1 : d ≠ f + 1 := by
      intro hd1
      apply hf1
      rw [← ZMod.natCast_zmod_val (v - u)]
      change (d : ZMod (2 * f + 3)) = _
      rw [hd1]
    have hd_ne2 : d ≠ f + 2 := by
      intro hd2
      apply hf2
      rw [← ZMod.natCast_zmod_val (v - u)]
      change (d : ZMod (2 * f + 3)) = _
      rw [hd2]
    by_cases hle : d ≤ f
    · refine ⟨d, by omega, hle, (hv_iff d).mpr (Or.inl ?_)⟩
      exact (ZMod.natCast_zmod_val (v - u)).symm
    · let k := 2 * f + 3 - d
      refine ⟨k, by omega, by omega, (hv_iff k).mpr (Or.inr ?_)⟩
      have hsum : (v - u) + (k : ZMod (2 * f + 3)) = 0 := by
        rw [← ZMod.natCast_zmod_val (v - u)]
        change (d : ZMod (2 * f + 3)) + (k : ZMod (2 * f + 3)) = 0
        rw [← Nat.cast_add, show d + k = 2 * f + 3 by omega, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hsum

/-- `consecutiveCirculant (2 * f + 3) f` is `(2 * f)`-regular for `1 ≤ f`. -/
theorem consecutiveCirculant_isRegularOfDegree {f : ℕ} (hf : 1 ≤ f)
    [DecidableRel (consecutiveCirculant (2 * f + 3) f).Adj] :
    (consecutiveCirculant (2 * f + 3) f).IsRegularOfDegree (2 * f) := by
  have : NeZero (2 * f + 3) := ⟨by omega⟩
  intro u
  let s₁ : ZMod (2 * f + 3) := ((f + 1 : ℕ) : ZMod (2 * f + 3))
  let s₂ : ZMod (2 * f + 3) := ((f + 2 : ℕ) : ZMod (2 * f + 3))
  have hnb : (consecutiveCirculant (2 * f + 3) f).neighborFinset u =
      ({u, u + s₁, u + s₂} : Finset (ZMod (2 * f + 3)))ᶜ := by
    ext v
    simp only [mem_neighborFinset, consecutiveCirculant_adj_iff_sub_ne hf, Finset.mem_compl,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨h0, fun h ↦ h1 ?_, fun h ↦ h2 ?_⟩ <;> [rw [h]; rw [h]] <;> ring
    · rintro ⟨h0, h1, h2⟩
      refine ⟨h0, fun h ↦ h1 ?_, fun h ↦ h2 ?_⟩
      · linear_combination h
      · linear_combination h
  have hs10 : s₁ ≠ 0 := by
    simpa [s₁] using zmod_nat_ne_of_lt (a := f + 1) (b := 0) (by omega) (by omega) (by omega)
  have hs20 : s₂ ≠ 0 := by
    simpa [s₂] using zmod_nat_ne_of_lt (a := f + 2) (b := 0) (by omega) (by omega) (by omega)
  have hs12 : s₁ ≠ s₂ := by
    simpa [s₁, s₂] using zmod_nat_ne_of_lt (a := f + 1) (b := f + 2) (by omega) (by omega)
      (by omega)
  have h01 : u ≠ u + s₁ := fun h ↦ hs10 (by linear_combination -h)
  have h02 : u ≠ u + s₂ := fun h ↦ hs20 (by linear_combination -h)
  have h12 : u + s₁ ≠ u + s₂ := fun h ↦ hs12 (by linear_combination h)
  have hcard3 : ({u, u + s₁, u + s₂} : Finset (ZMod (2 * f + 3))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
    simp [h01, h02]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_compl, hcard3, ZMod.card]
  omega

/-- Edge count of `consecutiveCirculant (2 * f + 3) f`: `|E| = (2 * f + 3) * f`. -/
theorem consecutiveCirculant_edgeFinset_card {f : ℕ} (hf : 1 ≤ f)
    [DecidableRel (consecutiveCirculant (2 * f + 3) f).Adj] :
    (consecutiveCirculant (2 * f + 3) f).edgeFinset.card = (2 * f + 3) * f := by
  have : NeZero (2 * f + 3) := ⟨by omega⟩
  have hsum := (consecutiveCirculant (2 * f + 3) f).sum_degrees_eq_twice_card_edges
  have hreg := consecutiveCirculant_isRegularOfDegree hf
  simp_rw [hreg _] at hsum
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ZMod.card] at hsum
  have hmul : (2 * f + 3) * (2 * f) = 2 * ((2 * f + 3) * f) := by ring
  rw [hmul] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by omega) hsum.symm

/-- `consecutiveCirculant (2 * f + 3) f` is connected for `1 ≤ f`. -/
theorem consecutiveCirculant_connected {f : ℕ} (hf : 1 ≤ f) :
    (consecutiveCirculant (2 * f + 3) f).Connected := by
  have : NeZero (2 * f + 3) := ⟨by omega⟩
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨0⟩ }
  suffices h0 : ∀ w : ZMod (2 * f + 3), (consecutiveCirculant (2 * f + 3) f).Reachable 0 w from
      (h0 u).symm.trans (h0 v)
  have hstep : ∀ x : ZMod (2 * f + 3),
      (consecutiveCirculant (2 * f + 3) f).Adj x (x + 1) := fun x ↦ by
    rw [consecutiveCirculant_adj_iff_sub_ne hf]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h1 : (1 : ZMod (2 * f + 3)) = 0 := by linear_combination h
      have hne : ((1 : ℕ) : ZMod (2 * f + 3)) ≠ ((0 : ℕ) : ZMod (2 * f + 3)) :=
        zmod_nat_ne_of_lt (by omega) (by omega) (by omega)
      exact hne (by simpa using h1)
    · intro h
      have h1 : ((f + 1 : ℕ) : ZMod (2 * f + 3)) = ((1 : ℕ) : ZMod (2 * f + 3)) := by
        have hx : (x + 1) - x = 1 := by ring
        rw [hx] at h; simpa using h.symm
      exact zmod_nat_ne_of_lt (by omega : f + 1 < 2 * f + 3) (by omega) (by omega) h1
    · intro h
      have h1 : ((f + 2 : ℕ) : ZMod (2 * f + 3)) = ((1 : ℕ) : ZMod (2 * f + 3)) := by
        have hx : (x + 1) - x = 1 := by ring
        rw [hx] at h; simpa using h.symm
      exact zmod_nat_ne_of_lt (by omega : f + 2 < 2 * f + 3) (by omega) (by omega) h1
  have hnat : ∀ k : ℕ, (consecutiveCirculant (2 * f + 3) f).Reachable 0 (k : ZMod (2 * f + 3)) :=
    fun k ↦ by
      induction k with
      | zero => exact .rfl
      | succ k ih =>
        rw [Nat.cast_succ]
        exact ih.trans (hstep (k : ZMod (2 * f + 3))).reachable
  intro w
  simpa only [ZMod.natCast_zmod_val] using hnat w.val

/-- `consecutiveCirculant (2 * f + 3) f` is an Eulerian graph for `1 ≤ f`. -/
theorem consecutiveCirculant_isEulerianGraph {f : ℕ} (hf : 1 ≤ f)
    [DecidableRel (consecutiveCirculant (2 * f + 3) f).Adj] :
    (consecutiveCirculant (2 * f + 3) f).IsEulerianGraph := by
  rw [isEulerianGraph_iff]
  refine ⟨consecutiveCirculant_connected hf, fun v ↦ ?_⟩
  rw [consecutiveCirculant_isRegularOfDegree hf v]
  exact ⟨f, by ring⟩

/-- `cycleComplementGraph n` is `(n - 3)`-regular for `5 ≤ n`. -/
theorem cycleComplementGraph_isRegularOfDegree {n : ℕ} (hn : 5 ≤ n) [NeZero n] :
    (cycleComplementGraph n).IsRegularOfDegree (n - 3) := by
  intro u
  have hnb : (cycleComplementGraph n).neighborFinset u =
      ({u, u + 1, u - 1} : Finset (ZMod n))ᶜ := by
    ext v
    simp only [mem_neighborFinset, cycleComplementGraph_adj, Finset.mem_compl,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨Ne.symm h0, fun h ↦ h2 ?_, fun h ↦ h1 ?_⟩ <;> [rw [h]; rw [h]] <;> ring
    · rintro ⟨h0, h1, h2⟩
      refine ⟨Ne.symm h0, fun h ↦ h2 ?_, fun h ↦ h1 ?_⟩
      · linear_combination -h
      · linear_combination -h
  have h10 : (1 : ZMod n) ≠ 0 := by
    simpa using zmod_nat_ne_of_lt (a := 1) (b := 0) (by omega) (by omega) (by omega)
  have h20 : (2 : ZMod n) ≠ 0 := by
    simpa using zmod_nat_ne_of_lt (a := 2) (b := 0) (by omega) (by omega) (by omega)
  have h01 : u ≠ u + 1 := fun h ↦ h10 (by linear_combination -h)
  have h02 : u ≠ u - 1 := fun h ↦ h10 (by linear_combination h)
  have h12 : u + 1 ≠ u - 1 := fun h ↦ h20 (by
    have hs : (u + 1) - (u - 1) = (2 : ZMod n) := by ring
    have hz : (u + 1) - (u - 1) = 0 := sub_eq_zero.mpr h
    exact hs.symm.trans hz)
  have hcard3 : ({u, u + 1, u - 1} : Finset (ZMod n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
    simp [h01, h02]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_compl, hcard3, ZMod.card]

/-- `cycleComplementGraph (2 * f + 3)` has `(2 * f + 3) * f` edges for `1 ≤ f`. -/
theorem cycleComplementGraph_edgeFinset_card {f : ℕ} (hf : 1 ≤ f) :
    (cycleComplementGraph (2 * f + 3)).edgeFinset.card = (2 * f + 3) * f := by
  have : NeZero (2 * f + 3) := ⟨by omega⟩
  have hsum := (cycleComplementGraph (2 * f + 3)).sum_degrees_eq_twice_card_edges
  have hreg := cycleComplementGraph_isRegularOfDegree (n := 2 * f + 3) (by omega)
  simp_rw [hreg _] at hsum
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ZMod.card,
    show 2 * f + 3 - 3 = 2 * f by omega] at hsum
  have hmul : (2 * f + 3) * (2 * f) = 2 * ((2 * f + 3) * f) := by ring
  rw [hmul] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by omega) hsum.symm

/-- Graph isomorphism `cycleComplementGraph (2 * f + 3) ≃g consecutiveCirculant (2 * f + 3) f`
via multiplication by `f + 1` (with inverse multiplication by `-2`). -/
def cycleComplementGraph_iso_consecutiveCirculant {f : ℕ} (hf : 1 ≤ f) :
    cycleComplementGraph (2 * f + 3) ≃g consecutiveCirculant (2 * f + 3) f := by
  let a : ZMod (2 * f + 3) := ((f + 1 : ℕ) : ZMod (2 * f + 3))
  have ha_inv : a * (-2) = 1 := by
    have h0 : ((2 * f + 3 : ℕ) : ZMod (2 * f + 3)) = 0 := ZMod.natCast_self _
    have h2 : a * (-2) - 1 = -((2 * (f + 1) + 1 : ℕ) : ZMod (2 * f + 3)) := by
      dsimp [a]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    rw [show 2 * (f + 1) + 1 = 2 * f + 3 by omega, h0, neg_zero] at h2
    exact sub_eq_zero.mp h2
  have hfa : a + ((f + 2 : ℕ) : ZMod (2 * f + 3)) = 0 := by
    dsimp [a]
    rw [← Nat.cast_add, show f + 1 + (f + 2) = 2 * f + 3 by omega, ZMod.natCast_self]
  have hf2_eq : ((f + 2 : ℕ) : ZMod (2 * f + 3)) = -a := eq_neg_of_add_eq_zero_right hfa
  refine
    { toFun := fun x ↦ a * x
      invFun := fun y ↦ (-2) * y
      left_inv := fun x ↦ by
        calc (-2) * (a * x) = (a * (-2)) * x := by ring
        _ = 1 * x := by rw [ha_inv]
        _ = x := one_mul x
      right_inv := fun y ↦ by
        calc a * ((-2) * y) = (a * (-2)) * y := by ring
        _ = 1 * y := by rw [ha_inv]
        _ = y := one_mul y
      map_rel_iff' := by
        intro u v
        rw [consecutiveCirculant_adj_iff_sub_ne hf, cycleComplementGraph_adj, hf2_eq]
        have hmul_cancel : ∀ x y : ZMod (2 * f + 3), a * x = a * y ↔ x = y := fun x y ↦ by
          constructor
          · intro h
            calc x = (a * (-2)) * x := by rw [ha_inv, one_mul]
            _ = (-2) * (a * x) := by ring
            _ = (-2) * (a * y) := by rw [h]
            _ = (a * (-2)) * y := by ring
            _ = y := by rw [ha_inv, one_mul]
          · intro h; rw [h]
        have h1 : a * v - a * u ≠ a ↔ u - v ≠ -1 := by
          rw [not_iff_not]
          constructor
          · intro h
            have h' : a * (v - u) = a * 1 := by linear_combination h
            have hvu : v - u = 1 := (hmul_cancel (v - u) 1).mp h'
            linear_combination -hvu
          · intro h
            have hvu : v - u = 1 := by linear_combination -h
            calc a * v - a * u = a * (v - u) := by ring
            _ = a := by rw [hvu, mul_one]
        have h2 : a * v - a * u ≠ -a ↔ u - v ≠ 1 := by
          rw [not_iff_not]
          constructor
          · intro h
            have h' : a * (v - u) = a * (-1) := by linear_combination h
            have hvu : v - u = -1 := (hmul_cancel (v - u) (-1)).mp h'
            linear_combination -hvu
          · intro h
            have hvu : v - u = -1 := by linear_combination -h
            calc a * v - a * u = a * (v - u) := by ring
            _ = -a := by rw [hvu]; ring
        have hne : a * v ≠ a * u ↔ u ≠ v := by
          rw [not_iff_not, hmul_cancel v u, eq_comm]
        change a * v ≠ a * u ∧ a * v - a * u ≠ a ∧ a * v - a * u ≠ -a ↔
          u ≠ v ∧ u - v ≠ 1 ∧ u - v ≠ -1
        rw [hne, h1, h2]
        tauto }

end CirculantStructure

/-! ### Fast verification helpers for small odd circulants -/

section SmallCheckers

private def adjConsecBool (n f : ℕ) (a b : ZMod n) : Bool :=
  (a != b) && (b - a != ((f + 1 : ℕ) : ZMod n)) && (b - a != ((f + 2 : ℕ) : ZMod n))

private def avoidConsecBool (n f : ℕ) (a b : ZMod n) : Bool :=
  (b - a == ((f + 1 : ℕ) : ZMod n)) || (b - a == ((f + 2 : ℕ) : ZMod n))

private def adjCycleCompBool (n : ℕ) (a b : ZMod n) : Bool :=
  (a != b) && (a - b != 1) && (a - b != -1)

private def avoidCycleCompBool (n : ℕ) (a b : ZMod n) : Bool :=
  (a != b) && ((a - b == 1) || (a - b == -1))

private lemma consec_isDoublyEulerian_of_lists {f : ℕ} (hf : 1 ≤ f)
    [instDec : DecidableRel (consecutiveCirculant (2 * f + 3) f).Adj]
    (vs₁ vs₂ : List (ZMod (2 * f + 3)))
    (hc₁ : adjChain (adjConsecBool (2 * f + 3) f) 0 vs₁ = true)
    (hc₂ : adjChain (adjConsecBool (2 * f + 3) f) 0 vs₂ = true)
    (hl₁ : vs₁.getLastD 0 = 0) (hl₂ : vs₂.getLastD 0 = 0)
    (hlen₁ : vs₁.length = (2 * f + 3) * f) (hlen₂ : vs₂.length = (2 * f + 3) * f)
    (hnd₁ : walkEdgesNodup (· == ·) (0 : ZMod (2 * f + 3)) vs₁ = true)
    (hnd₂ : walkEdgesNodup (· == ·) (0 : ZMod (2 * f + 3)) vs₂ = true)
    (hav : listAvoiding (avoidConsecBool (2 * f + 3) f) vs₁ vs₂ = true) :
    (consecutiveCirculant (2 * f + 3) f).IsDoublyEulerian := by
  have : NeZero (2 * f + 3) := ⟨by omega⟩
  have hadj_of : ∀ a b : ZMod (2 * f + 3), adjConsecBool (2 * f + 3) f a b = true →
      (consecutiveCirculant (2 * f + 3) f).Adj a b := fun a b h ↦ by
    simp only [adjConsecBool, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rw [consecutiveCirculant_adj_iff_sub_ne hf]
    exact ⟨Ne.symm h.1.1, h.1.2, h.2⟩
  have hadj₁ := adjChain_to_hadj _ hadj_of 0 vs₁ hc₁
  have hadj₂ := adjChain_to_hadj _ hadj_of 0 vs₂ hc₂
  have hcard := @consecutiveCirculant_edgeFinset_card f hf instDec
  have heul₁ := isEulerian_walkFromList_of_checks (· == ·) (fun _ ↦ beq_self_eq_true _)
    0 vs₁ hadj₁ hl₁ (hlen₁.trans hcard.symm) hnd₁
  have heul₂ := isEulerian_walkFromList_of_checks (· == ·) (fun _ ↦ beq_self_eq_true _)
    0 vs₂ hadj₂ hl₂ (hlen₂.trans hcard.symm) hnd₂
  have hav_of : ∀ a b : ZMod (2 * f + 3), avoidConsecBool (2 * f + 3) f a b = true →
      a ≠ b ∧ ¬ (consecutiveCirculant (2 * f + 3) f).Adj a b := fun a b h ↦ by
    simp only [avoidConsecBool, Bool.or_eq_true, beq_iff_eq] at h
    have hf1_ne0 : ((f + 1 : ℕ) : ZMod (2 * f + 3)) ≠ 0 := by
      simpa using zmod_nat_ne_of_lt (a := f + 1) (b := 0) (by omega) (by omega) (by omega)
    have hf2_ne0 : ((f + 2 : ℕ) : ZMod (2 * f + 3)) ≠ 0 := by
      simpa using zmod_nat_ne_of_lt (a := f + 2) (b := 0) (by omega) (by omega) (by omega)
    refine ⟨fun heq ↦ ?_, fun hadj ↦ ?_⟩
    · rw [heq, sub_self] at h
      rcases h with h1 | h2
      · exact hf1_ne0 h1.symm
      · exact hf2_ne0 h2.symm
    · rw [consecutiveCirculant_adj_iff_sub_ne hf] at hadj
      rcases h with h1 | h2
      · exact hadj.2.1 h1
      · exact hadj.2.2 h2
  have hav_walks := areAvoidingWalks_walkFromList_of_checks (avoidConsecBool (2 * f + 3) f)
    hav_of 0 vs₁ vs₂ hadj₁ hadj₂ hl₁ hl₂ hav
  exact @circulant_doubly_of_zero (ZMod (2 * f + 3)) _ _ _ _ instDec
    (@consecutiveCirculant_isEulerianGraph f hf instDec) ⟨_, _, heul₁, heul₂, hav_walks⟩

end SmallCheckers

/-! ### Explicit circuits for `n = 9, 11, 13, 15, 17, 19, 21` (`thm:oddncirc`) -/

section SmallOddCircuits

private def odd9C₁ : List (ZMod 9) :=
  [1, 2, 3, 4, 5, 6, 7, 8, 0, 7, 5, 3, 6, 8, 2, 5, 8, 1, 7, 4, 6, 0, 2, 4, 1, 3, 0]

private def odd9C₂ : List (ZMod 9) :=
  [6, 7, 8, 0, 1, 2, 3, 4, 5, 3, 1, 8, 2, 4, 7, 1, 4, 6, 3, 0, 2, 5, 6, 8, 5, 7, 0]

private def odd11C₁ : List (ZMod 11) :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 2, 4, 6, 8, 10, 1, 3, 5, 7, 9, 0, 4, 1, 5, 2, 10, 7, 4,
   8, 0, 7, 3, 6, 9, 1, 8, 5, 9, 2, 6, 10, 3, 0]

private def odd11C₂ : List (ZMod 11) :=
  [7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6, 7, 9, 0, 2, 4, 6, 8, 10, 1, 3, 5, 9, 6, 10, 7, 5, 2, 10,
   3, 6, 2, 9, 1, 4, 7, 3, 0, 4, 8, 1, 5, 8, 0]

private def odd13C₁ : List (ZMod 13) :=
  [4, 6, 8, 10, 12, 1, 3, 5, 7, 9, 11, 0, 2, 4, 7, 10, 0, 3, 6, 9, 12, 2, 5, 8, 11, 1, 4, 8,
   12, 3, 7, 11, 2, 6, 10, 1, 5, 9, 0, 5, 10, 3, 8, 1, 6, 11, 3, 9, 1, 7, 12, 5, 11, 4, 9, 2,
   7, 0, 6, 12, 4, 10, 2, 8, 0]

private def odd13C₂ : List (ZMod 13) :=
  [5, 7, 9, 11, 0, 2, 4, 6, 8, 10, 12, 1, 3, 5, 8, 11, 1, 4, 7, 10, 0, 3, 6, 9, 12, 2, 5, 9,
   0, 4, 8, 12, 3, 7, 11, 2, 6, 10, 1, 6, 11, 4, 9, 2, 7, 12, 4, 10, 2, 8, 0, 6, 12, 5, 10, 3,
   8, 1, 5, 11, 3, 9, 1, 7, 0]

private def odd15C₁ : List (ZMod 15) :=
  [4, 5, 14, 4, 1, 14, 3, 4, 13, 3, 0, 13, 2, 3, 12, 2, 14, 12, 1, 2, 11, 1, 13, 11, 0, 1, 10,
   0, 12, 10, 14, 0, 9, 14, 11, 9, 13, 14, 8, 13, 10, 8, 12, 13, 7, 12, 9, 7, 11, 12, 6, 11,
   8, 6, 10, 11, 5, 10, 7, 5, 9, 10, 4, 9, 6, 4, 8, 9, 3, 8, 5, 3, 7, 8, 2, 7, 4, 2, 6, 7, 1,
   6, 3, 1, 5, 6, 0, 5, 2, 0]

private def odd15C₂ : List (ZMod 15) :=
  [12, 13, 7, 12, 9, 7, 11, 12, 6, 11, 8, 6, 10, 11, 5, 10, 7, 5, 9, 10, 4, 9, 6, 4, 8, 9, 3,
   8, 5, 3, 7, 8, 2, 7, 4, 2, 6, 7, 1, 6, 3, 1, 5, 6, 0, 5, 2, 0, 4, 5, 14, 4, 1, 14, 3, 4,
   13, 3, 0, 13, 2, 3, 12, 2, 14, 12, 1, 2, 11, 1, 13, 11, 0, 1, 10, 14, 11, 9, 14, 0, 9, 13,
   10, 8, 13, 14, 8, 12, 10, 0]

private def odd17C₁ : List (ZMod 17) :=
  [11, 12, 8, 3, 13, 15, 1, 12, 13, 9, 4, 14, 16, 2, 13, 14, 10, 5, 15, 0, 3, 14, 15, 11, 6,
   16, 1, 4, 15, 16, 12, 7, 0, 2, 5, 16, 0, 13, 8, 1, 3, 6, 0, 1, 14, 9, 2, 4, 7, 1, 2, 15,
   10, 3, 5, 8, 2, 3, 16, 11, 4, 6, 9, 3, 4, 0, 12, 5, 7, 10, 4, 5, 1, 13, 6, 8, 11, 5, 6, 2,
   14, 7, 9, 12, 6, 7, 3, 15, 8, 10, 13, 7, 8, 4, 16, 9, 11, 14, 8, 9, 5, 0, 10, 12, 15, 9,
   10, 6, 1, 11, 13, 16, 10, 11, 7, 2, 12, 14, 0]

private def odd17C₂ : List (ZMod 17) :=
  [2, 3, 16, 11, 4, 6, 9, 3, 4, 0, 12, 5, 7, 10, 4, 5, 1, 13, 6, 8, 11, 5, 6, 2, 14, 7, 9, 12,
   6, 7, 3, 15, 8, 10, 13, 7, 8, 4, 16, 9, 11, 14, 8, 9, 5, 0, 10, 12, 15, 9, 10, 6, 1, 11,
   13, 16, 10, 11, 7, 2, 12, 14, 0, 11, 12, 8, 3, 13, 15, 1, 12, 13, 9, 4, 14, 16, 2, 13, 14,
   10, 5, 15, 0, 3, 14, 15, 11, 6, 16, 1, 4, 15, 16, 12, 7, 1, 3, 5, 16, 0, 13, 8, 2, 4, 7, 0,
   1, 14, 9, 2, 5, 8, 1, 2, 15, 10, 3, 6, 0]

private def odd19C₁ : List (ZMod 19) :=
  [12, 11, 15, 10, 4, 15, 17, 1, 13, 12, 16, 11, 5, 16, 18, 2, 14, 13, 17, 12, 6, 17, 0, 3,
   15, 14, 18, 13, 7, 18, 1, 4, 16, 15, 0, 14, 8, 0, 2, 5, 17, 16, 1, 15, 9, 1, 3, 6, 18, 17,
   2, 16, 10, 2, 4, 7, 0, 18, 3, 17, 11, 3, 5, 8, 1, 0, 4, 18, 12, 4, 6, 9, 2, 1, 5, 0, 13, 5,
   7, 10, 3, 2, 6, 1, 14, 6, 8, 11, 4, 3, 7, 2, 15, 7, 9, 12, 5, 4, 8, 3, 16, 8, 10, 13, 6, 5,
   9, 4, 17, 9, 11, 14, 7, 6, 10, 5, 18, 10, 12, 15, 8, 7, 11, 6, 0, 11, 13, 16, 9, 8, 12, 7,
   1, 12, 14, 17, 10, 9, 13, 8, 2, 13, 15, 18, 11, 10, 14, 9, 3, 14, 16, 0]

private def odd19C₂ : List (ZMod 19) :=
  [2, 1, 5, 0, 13, 5, 7, 10, 3, 2, 6, 1, 14, 6, 8, 11, 4, 3, 7, 2, 15, 7, 9, 12, 5, 4, 8, 3,
   16, 8, 10, 13, 6, 5, 9, 4, 17, 9, 11, 14, 7, 6, 10, 5, 18, 10, 12, 15, 8, 7, 11, 6, 0, 11,
   13, 16, 9, 8, 12, 7, 1, 12, 14, 17, 10, 9, 13, 8, 2, 13, 15, 18, 11, 10, 14, 9, 3, 14, 16,
   0, 12, 11, 15, 10, 4, 15, 17, 1, 13, 12, 16, 11, 5, 16, 18, 2, 14, 13, 17, 12, 6, 17, 0, 3,
   15, 14, 18, 13, 7, 18, 1, 4, 16, 15, 0, 14, 8, 1, 3, 5, 17, 16, 1, 15, 9, 2, 4, 6, 18, 17,
   2, 16, 10, 2, 5, 8, 0, 18, 3, 17, 11, 3, 6, 9, 1, 0, 4, 18, 12, 4, 7, 0]

private def odd21C₁ : List (ZMod 21) :=
  [13, 12, 8, 13, 19, 5, 17, 19, 1, 14, 13, 9, 14, 20, 6, 18, 20, 2, 15, 14, 10, 15, 0, 7, 19,
   0, 3, 16, 15, 11, 16, 1, 8, 20, 1, 4, 17, 16, 12, 17, 2, 9, 0, 2, 5, 18, 17, 13, 18, 3, 10,
   1, 3, 6, 19, 18, 14, 19, 4, 11, 2, 4, 7, 20, 19, 15, 20, 5, 12, 3, 5, 8, 0, 20, 16, 0, 6,
   13, 4, 6, 9, 1, 0, 17, 1, 7, 14, 5, 7, 10, 2, 1, 18, 2, 8, 15, 6, 8, 11, 3, 2, 19, 3, 9,
   16, 7, 9, 12, 4, 3, 20, 4, 10, 17, 8, 10, 13, 5, 4, 0, 5, 11, 18, 9, 11, 14, 6, 5, 1, 6,
   12, 19, 10, 12, 15, 7, 6, 2, 7, 13, 20, 11, 13, 16, 8, 7, 3, 8, 14, 0, 12, 14, 17, 9, 8, 4,
   9, 15, 1, 13, 15, 18, 10, 9, 5, 10, 16, 2, 14, 16, 19, 11, 10, 6, 11, 17, 3, 15, 17, 20,
   12, 11, 7, 12, 18, 4, 16, 18, 0]

private def odd21C₂ : List (ZMod 21) :=
  [2, 1, 18, 2, 8, 15, 6, 8, 11, 3, 2, 19, 3, 9, 16, 7, 9, 12, 4, 3, 20, 4, 10, 17, 8, 10, 13,
   5, 4, 0, 5, 11, 18, 9, 11, 14, 6, 5, 1, 6, 12, 19, 10, 12, 15, 7, 6, 2, 7, 13, 20, 11, 13,
   16, 8, 7, 3, 8, 14, 0, 12, 14, 17, 9, 8, 4, 9, 15, 1, 13, 15, 18, 10, 9, 5, 10, 16, 2, 14,
   16, 19, 11, 10, 6, 11, 17, 3, 15, 17, 20, 12, 11, 7, 12, 18, 4, 16, 18, 0, 13, 12, 8, 13,
   19, 5, 17, 19, 1, 14, 13, 9, 14, 20, 6, 18, 20, 2, 15, 14, 10, 15, 0, 7, 19, 0, 3, 16, 15,
   11, 16, 1, 8, 20, 1, 4, 17, 16, 12, 17, 2, 9, 1, 3, 5, 18, 17, 13, 18, 3, 10, 2, 4, 6, 19,
   18, 14, 19, 4, 11, 2, 5, 7, 20, 19, 15, 20, 5, 12, 3, 6, 9, 0, 20, 16, 0, 6, 13, 4, 7, 10,
   1, 0, 17, 1, 7, 14, 5, 8, 0]

/-- `cycleComplementGraph 13` (`n = 13`, `G = {2, 3, 4, 5, 6}`) is doubly Eulerian (`thm:oddncirc`).
-/
theorem cycleComplementGraph_thirteen_isDoublyEulerian :
    (cycleComplementGraph 13).IsDoublyEulerian := by
  have heul : (cycleComplementGraph 13).IsEulerianGraph :=
    (@Iso.isEulerianGraph_iff (ZMod 13) (ZMod 13) _ _ (cycleComplementGraph 13)
      (consecutiveCirculant (2 * 5 + 3) 5) (instDecidableRelCycleComplementGraphAdj 13)
      (Classical.decRel _) (cycleComplementGraph_iso_consecutiveCirculant (f := 5) (by decide))).mpr
      (@consecutiveCirculant_isEulerianGraph 5 (by decide) (Classical.decRel _))
  have hadj_of : ∀ a b : ZMod 13, adjCycleCompBool 13 a b = true →
      (cycleComplementGraph 13).Adj a b := fun a b h ↦ by
    simp only [adjCycleCompBool, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rw [cycleComplementGraph_adj]
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hadj₁ := adjChain_to_hadj _ hadj_of 0 odd13C₁ (by decide)
  have hadj₂ := adjChain_to_hadj _ hadj_of 0 odd13C₂ (by decide)
  have hcard : (cycleComplementGraph 13).edgeFinset.card = 65 :=
    cycleComplementGraph_edgeFinset_card (f := 5) (by decide)
  have heul₁ := isEulerian_walkFromList_of_checks (· == ·) (fun _ ↦ beq_self_eq_true _) 0 odd13C₁
    hadj₁ rfl (show odd13C₁.length = (cycleComplementGraph 13).edgeFinset.card by rw [hcard]; rfl)
    (by decide)
  have heul₂ := isEulerian_walkFromList_of_checks (· == ·) (fun _ ↦ beq_self_eq_true _) 0 odd13C₂
    hadj₂ rfl (show odd13C₂.length = (cycleComplementGraph 13).edgeFinset.card by rw [hcard]; rfl)
    (by decide)
  have hav_of : ∀ a b : ZMod 13, avoidCycleCompBool 13 a b = true →
      a ≠ b ∧ ¬ (cycleComplementGraph 13).Adj a b := fun a b h ↦ by
    simp only [avoidCycleCompBool, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at h
    refine ⟨h.1, fun hadj ↦ ?_⟩
    rw [cycleComplementGraph_adj] at hadj
    rcases h.2 with h1 | h2
    · exact hadj.2.1 h1
    · exact hadj.2.2 h2
  have hav := areAvoidingWalks_walkFromList_of_checks (avoidCycleCompBool 13) hav_of 0
    odd13C₁ odd13C₂ hadj₁ hadj₂ rfl rfl (by decide)
  exact @circulant_doubly_of_zero (ZMod 13) _ _ _ _
    (instDecidableRelCycleComplementGraphAdj 13) heul ⟨_, _, heul₁, heul₂, hav⟩

/-- Explicit small cases (`n ∈ {9, 11, 13, 15, 17, 19, 21}`) of `consecutiveCirculant n ((n-3)/2)`
in Theorem `thm:oddncirc`. -/
theorem consecutiveCirculant_isDoublyEulerian_small {f : ℕ} (hf3 : 3 ≤ f) (hf9 : f ≤ 9)
    [instDec : DecidableRel (consecutiveCirculant (2 * f + 3) f).Adj] :
    (consecutiveCirculant (2 * f + 3) f).IsDoublyEulerian := by
  interval_cases f
  · exact @consec_isDoublyEulerian_of_lists 3 (by decide) instDec odd9C₁ odd9C₂
      (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide)
  · exact @consec_isDoublyEulerian_of_lists 4 (by decide) instDec odd11C₁ odd11C₂
      (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide)
  · have hiso := cycleComplementGraph_iso_consecutiveCirculant (f := 5) (by decide)
    have hd := hiso.isDoublyEulerian_iff.mp cycleComplementGraph_thirteen_isDoublyEulerian
    convert hd
  · exact @consec_isDoublyEulerian_of_lists 6 (by decide) instDec odd15C₁ odd15C₂
      (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide)
  · exact @consec_isDoublyEulerian_of_lists 7 (by decide) instDec odd17C₁ odd17C₂
      (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide)
  · exact @consec_isDoublyEulerian_of_lists 8 (by decide) instDec odd19C₁ odd19C₂
      (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide)
  · exact @consec_isDoublyEulerian_of_lists 9 (by decide) instDec odd21C₁ odd21C₂
      (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide)

end SmallOddCircuits

end Papers.arxiv_2304_11021
