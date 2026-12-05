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
public import Papers.arxiv_2304_12303.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cost Stability and Existence of Fractional Nash Equilibria

Formalizes Section 1.2.2 (`main.tex:285-340`) and Section 3 (`main.tex:447-477`) of Mason DiCicco,
Henry Poskanzer, and Daniel Reichman, *Inoculation strategies for bounded degree graphs*
(`arXiv:2304.12303`).

## Main definitions

* `Papers.arxiv_2304_12303.IsVertexTransitive`: vertex-transitivity of a simple graph.

## Main results

* `inoculationPoA_ge_div_mul_of_exists_nash`: unnumbered lemma (`main.tex:291-298`) showing that if
  lowering the inoculation cost from `L` to `C' ≤ L` still admits a Nash equilibrium of social cost
  `C' * n`, then `PoA(G, C', L) ≥ (C' / L) * PoA(G, L, L)`.
* `expectedSocialCost_eq_of_isFractionalNash`: Lemma `lem:mixedLB` (`main.tex:305-315`) showing
  that every fractional Nash equilibrium has social cost `C * n`.
* `exists_isFractionalNash_starGraph`: Theorem `th:starNash` (`main.tex:319-327, 451-459`) proving
  existence of a fractional Nash equilibrium on the star graph `K_{1, n-1}` for all
  `C ∈ (L / n, L)`.
* `exists_isFractionalNash_of_isVertexTransitive`: Theorem `th:vertexTransitiveNash`
  (`main.tex:332-340, 462-477`) proving existence of a symmetric fractional Nash equilibrium on
  every finite connected vertex-transitive graph for all `C ∈ (L / n, L)`.
-/

public section

namespace Papers.arxiv_2304_12303

open Finset Function Cslib.GameTheory

section MarginalAndMonotonicity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Marginalization identity for `productWeight`: summing `productWeight p s` over all Boolean
profiles `s` agreeing with `t` on a subset `S` gives `∏ v ∈ S, p v (t v)`. -/
theorem sum_productWeight_filter {p : V → Bool → ℝ} (hp : ∀ j, ∑ b, p j b = 1)
    (S : Finset V) (t : V → Bool) :
    ∑ s : V → Bool, (if ∀ v ∈ S, s v = t v then productWeight p s else 0) =
      ∏ v ∈ S, p v (t v) := by
  have hterm : ∀ s : V → Bool,
      (if ∀ v ∈ S, s v = t v then productWeight p s else 0) =
        ∏ v : V, (if v ∈ S then (if s v = t v then p v (s v) else 0) else p v (s v)) := by
    intro s
    split_ifs with h
    · rw [productWeight_def]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      split_ifs with hv hst
      · rfl
      · exact False.elim (hst (h v hv))
      · rfl
    · push Not at h
      obtain ⟨v₀, hv₀S, hv₀ne⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp only [hv₀S, hv₀ne, ↓reduceIte])
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun v b ↦ if v ∈ S then (if b = t v then p v b else 0) else p v b)]
  calc ∏ v : V, ∑ b : Bool, (if v ∈ S then (if b = t v then p v b else 0) else p v b)
      = ∏ v : V, (if v ∈ S then p v (t v) else 1) := by
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        by_cases hv : v ∈ S
        · simp only [hv, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
        · simp only [hv, ↓reduceIte, hp v]
    _ = ∏ v ∈ S, p v (t v) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext v; simp

/-- Monotonicity of optimal social cost in the inoculation cost `C`. -/
theorem optCost_inoculationGame_mono_left (G : SimpleGraph V) {C₁ C₂ L : ℝ} (hC : C₁ ≤ C₂) :
    optCost (inoculationGame G C₁ L) ≤ optCost (inoculationGame G C₂ L) := by
  obtain ⟨s₂, hs₂_eq, _⟩ := exists_pure_socialCost_eq_optCost (inoculationGame G C₂ L)
  rw [← hs₂_eq]
  refine (optCost_le_socialCost (inoculationGame G C₁ L) s₂).trans ?_
  unfold CostGame.socialCost
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [inoculationGame_cost]
  split_ifs
  · exact hC
  · exact le_rfl

/-- **Unnumbered Lemma** (`main.tex:291-298`): lowering the inoculation cost from `L` to `C' ≤ L`
preserves the Price of Anarchy up to the factor `C' / L` whenever the `C'`-game admits a Nash
equilibrium of social cost `C' * n`. -/
theorem inoculationPoA_ge_div_mul_of_exists_nash [Nonempty V] (G : SimpleGraph V)
    {C' L : ℝ} (hC' : 0 < C') (hC'L : C' ≤ L)
    (hNE : ∃ p : V → Bool → ℝ, (inoculationGame G C' L).IsMixedNash p ∧
      expectedSocialCost (inoculationGame G C' L) p = C' * (Fintype.card V : ℝ)) :
    (C' / L) * inoculationPoA G L L ≤ inoculationPoA G C' L := by
  have hL : 0 < L := lt_of_lt_of_le hC' hC'L
  obtain ⟨p, hpNE, hpcost⟩ := hNE
  have hw_ge : C' * (Fintype.card V : ℝ) ≤ worstNashCost (inoculationGame G C' L) := by
    rw [← hpcost]
    exact expectedSocialCost_le_worstNashCost _ hpNE
  have hw_le : worstNashCost (inoculationGame G L L) ≤ L * (Fintype.card V : ℝ) := by
    simpa [min_self] using worstNashCost_inoculationGame_le G (C := L) hL
  have hopt_pos' : 0 < optCost (inoculationGame G C' L) :=
    optCost_inoculationGame_pos G hC' hL
  have hopt_le : optCost (inoculationGame G C' L) ≤ optCost (inoculationGame G L L) :=
    optCost_inoculationGame_mono_left G hC'L
  have hopt_pos : 0 < optCost (inoculationGame G L L) :=
    lt_of_lt_of_le hopt_pos' hopt_le
  rw [inoculationPoA_eq_div, inoculationPoA_eq_div]
  calc (C' / L) * (worstNashCost (inoculationGame G L L) / optCost (inoculationGame G L L))
      ≤ (C' / L) * (L * (Fintype.card V : ℝ) / optCost (inoculationGame G L L)) := by
        gcongr
    _ = (C' * (Fintype.card V : ℝ)) / optCost (inoculationGame G L L) := by
        field_simp
    _ ≤ (C' * (Fintype.card V : ℝ)) / optCost (inoculationGame G C' L) :=
        div_le_div_of_nonneg_left (by positivity) hopt_pos' hopt_le
    _ ≤ worstNashCost (inoculationGame G C' L) / optCost (inoculationGame G C' L) :=
        div_le_div_of_nonneg_right hw_ge hopt_pos'.le

/-- **Lemma `lem:mixedLB`** (`main.tex:305-315`): every fractional Nash equilibrium has expected
social cost equal to `C * n`. -/
theorem expectedSocialCost_eq_of_isFractionalNash [Nonempty V] (G : SimpleGraph V)
    {C L : ℝ} (hL : 0 < L) {p : V → Bool → ℝ} (hp : IsFractionalNash G C L p) :
    expectedSocialCost (inoculationGame G C L) p = C * (Fintype.card V : ℝ) := by
  rw [isFractionalNash_iff] at hp
  obtain ⟨hNE, hint⟩ := hp
  have hchar := (isMixedNash_inoculationGame_iff G hL hNE.1).mp hNE
  have hsum : ∀ j, ∑ b, p j b = 1 := fun j ↦ (hNE.1 j).sum_eq_one
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [expectedSocialCost_eq_sum]
  calc ∑ i : V, (inoculationGame G C L).expectedCost p i
      = ∑ _i : V, C := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [expectedCost_inoculationGame G C L hsum i]
        have hS : expectedCompSize G p i = C * (Fintype.card V : ℝ) / L :=
          (hchar i).2.2 (hint i)
        have hpi : infectionProb G p i = C / L := by
          rw [infectionProb_eq_div, hS]
          field_simp
        have hbool : p i true + p i false = 1 := by
          have := hsum i
          rwa [Fintype.sum_bool] at this
        rw [hpi]
        have h1 : C * p i true + L * p i false * (C / L) = C * (p i true + p i false) := by
          field_simp
        rw [h1, hbool, mul_one]
    _ = C * (Fintype.card V : ℝ) := by simp [mul_comm]

end MarginalAndMonotonicity

section StarGraphFractionalNash

private lemma compSize_starGraph_leaf_of_center_true {V : Type*} [Fintype V]
    {r i : V} (hir : i ≠ r) {s : V → Bool} (hi : s i = false) (hr : s r = true) :
    compSize (SimpleGraph.starGraph r) s i = 1 := by
  classical
  have hcs := compSize_eq_card_supp (SimpleGraph.starGraph r) hi
  rw [hcs]
  have hsupp :
      ((attackGraph (SimpleGraph.starGraph r) s).connectedComponentMk ⟨i, hi⟩).supp =
        {⟨i, hi⟩} := by
    ext v
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      Set.mem_singleton_iff]
    constructor
    · intro hreach
      obtain ⟨w⟩ := hreach.symm
      cases w with
      | nil => rfl
      | @cons u x z hadj _ =>
        rw [attackGraph_adj, SimpleGraph.starGraph_adj] at hadj
        have hxr : x.1 = r := by
          rcases hadj.2 with h1 | h2
          · exact False.elim (hir h1)
          · exact h2
        have hfalse := x.2
        rw [hxr, hr] at hfalse
        exact Bool.noConfusion hfalse
    · rintro rfl; exact .rfl
  rw [hsupp, Set.ncard_singleton]

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma compSize_starGraph_center (r : V) {s : V → Bool} (hr : s r = false) :
    compSize (SimpleGraph.starGraph r) s r =
      1 + (Finset.univ.filter fun v : V ↦ v ≠ r ∧ s v = false).card := by
  classical
  have hcs := compSize_eq_card_supp (SimpleGraph.starGraph r) hr
  rw [hcs]
  let S : Finset {v : V // s v = false} :=
    Finset.univ.filter fun v ↦
      v ∈ ((attackGraph (SimpleGraph.starGraph r) s).connectedComponentMk ⟨r, hr⟩).supp
  have hncard :
      ((attackGraph (SimpleGraph.starGraph r) s).connectedComponentMk ⟨r, hr⟩).supp.ncard =
        S.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [S]
  rw [hncard]
  have hS_univ : S = Finset.univ := by
    ext v
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    by_cases hvr : v.1 = r
    · have : v = ⟨r, hr⟩ := Subtype.ext hvr
      rw [this]
    · exact SimpleGraph.Adj.reachable (by rw [attackGraph_adj, SimpleGraph.starGraph_adj]; tauto)
  rw [hS_univ, Finset.card_univ, Fintype.card_subtype]
  have hsplit : (Finset.univ.filter fun v : V ↦ s v = false) =
      insert r (Finset.univ.filter fun v : V ↦ v ≠ r ∧ s v = false) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hvr : v = r
    · subst hvr; simp [hr]
    · simp [hvr]
  rw [hsplit, Finset.card_insert_of_notMem (by simp), add_comm]

private lemma compSize_starGraph_leaf_of_center_false {r i : V} (hir : i ≠ r) {s : V → Bool}
    (hi : s i = false) (hr : s r = false) :
    compSize (SimpleGraph.starGraph r) s i =
      2 + (Finset.univ.filter fun v : V ↦ v ≠ r ∧ v ≠ i ∧ s v = false).card := by
  classical
  have hreach : (attackGraph (SimpleGraph.starGraph r) s).Reachable ⟨i, hi⟩ ⟨r, hr⟩ :=
    SimpleGraph.Adj.reachable (by rw [attackGraph_adj, SimpleGraph.starGraph_adj]; tauto)
  have hsame :
      ((attackGraph (SimpleGraph.starGraph r) s).connectedComponentMk ⟨i, hi⟩) =
        ((attackGraph (SimpleGraph.starGraph r) s).connectedComponentMk ⟨r, hr⟩) :=
    SimpleGraph.ConnectedComponent.eq.mpr hreach
  rw [compSize_eq_card_supp _ hi, hsame, ← compSize_eq_card_supp _ hr,
    compSize_starGraph_center r hr]
  have hsplit : (Finset.univ.filter fun v : V ↦ v ≠ r ∧ s v = false) =
      insert i (Finset.univ.filter fun v : V ↦ v ≠ r ∧ v ≠ i ∧ s v = false) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hvi : v = i
    · subst hvi; simp [hir, hi]
    · simp [hvi]
  rw [hsplit, Finset.card_insert_of_notMem (by simp)]
  omega

private lemma expectedCompSize_starGraph_center (r : V) (q p : ℝ) :
    let a : V → ℝ := fun v ↦ if v = r then q else p
    expectedCompSize (SimpleGraph.starGraph r) (profileOfProb a) r =
      1 + (1 - p) * ((Fintype.card V : ℝ) - 1) := by
  intro a
  have hsum : ∀ j, ∑ b, profileOfProb a j b = 1 := profileOfProb_sum_eq_one a
  rw [expectedCompSize_eq_sum]
  have hterm : ∀ s : V → Bool,
      (compSize (SimpleGraph.starGraph r) (Function.update s r false) r : ℝ) =
        1 + ∑ v ∈ Finset.univ.erase r, if s v = false then (1 : ℝ) else 0 := by
    intro s
    rw [compSize_starGraph_center r (Function.update_self r false s), Nat.cast_add, Nat.cast_one]
    congr 1
    have hfilt : (Finset.univ.filter fun v : V ↦ v ≠ r ∧ Function.update s r false v = false) =
        (Finset.univ.erase r).filter fun v : V ↦ s v = false := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hvr : v = r
      · subst hvr; simp
      · simp [hvr]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hterm, mul_add, Finset.sum_add_distrib, mul_one, sum_productWeight hsum, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  have hinner : ∀ v ∈ Finset.univ.erase r,
      (∑ s : V → Bool, productWeight (profileOfProb a) s * (if s v = false then (1 : ℝ) else 0)) =
        1 - p := by
    intro v hv
    have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
    have h1 : (∑ s : V → Bool,
          productWeight (profileOfProb a) s * (if s v = false then (1 : ℝ) else 0)) =
        ∑ s : V → Bool, (if ∀ u ∈ ({v} : Finset V), s u = false then
          productWeight (profileOfProb a) s else 0) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hsv : s v = false <;> simp [hsv]
    rw [h1, sum_productWeight_filter hsum {v} (fun _ ↦ false)]
    simp [a, hvr]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem
    (Finset.mem_univ r), Finset.card_univ]
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [Nat.cast_sub h1, Nat.cast_one, mul_comm]

private lemma expectedCompSize_starGraph_leaf {r i : V} (hir : i ≠ r) (q p : ℝ) :
    let a : V → ℝ := fun v ↦ if v = r then q else p
    expectedCompSize (SimpleGraph.starGraph r) (profileOfProb a) i =
      q + (1 - q) * (2 + (1 - p) * ((Fintype.card V : ℝ) - 2)) := by
  intro a
  have hsum : ∀ j, ∑ b, profileOfProb a j b = 1 := profileOfProb_sum_eq_one a
  rw [expectedCompSize_eq_sum]
  let U : Finset V := (Finset.univ.erase r).erase i
  have hterm : ∀ s : V → Bool,
      (compSize (SimpleGraph.starGraph r) (Function.update s i false) i : ℝ) =
        (if s r = true then (1 : ℝ) else 2) +
          ∑ v ∈ U, if s r = false ∧ s v = false then (1 : ℝ) else 0 := by
    intro s
    have hsr_upd : Function.update s i false r = s r := Function.update_of_ne hir.symm ..
    cases hsr : s r
    · have hsr' : Function.update s i false r = false := by rw [hsr_upd, hsr]
      rw [compSize_starGraph_leaf_of_center_false hir (Function.update_self i false s) hsr',
        Nat.cast_add, Nat.cast_ofNat]
      simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      congr 1
      have hfilt : (Finset.univ.filter fun v : V ↦
            v ≠ r ∧ v ≠ i ∧ Function.update s i false v = false) =
          U.filter fun v : V ↦ s v = false := by
        ext v
        simp only [U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        by_cases hvi : v = i
        · subst hvi; simp
        · simp [hvi, and_comm]
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> simp
    · have hsr' : Function.update s i false r = true := by rw [hsr_upd, hsr]
      rw [compSize_starGraph_leaf_of_center_true hir (Function.update_self i false s) hsr']
      simp
  simp_rw [hterm, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hpart1 : (∑ s : V → Bool,
        productWeight (profileOfProb a) s * (if s r = true then (1 : ℝ) else 2)) =
      q + 2 * (1 - q) := by
    have hsplit : ∀ s : V → Bool,
        productWeight (profileOfProb a) s * (if s r = true then (1 : ℝ) else 2) =
          (if ∀ u ∈ ({r} : Finset V), s u = true then productWeight (profileOfProb a) s else 0) +
          2 * (if ∀ u ∈ ({r} : Finset V), s u = false then
            productWeight (profileOfProb a) s else 0) := by
      intro s; cases hsr : s r <;> simp [hsr, mul_comm]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_productWeight_filter hsum {r}]
    simp [a]
  rw [hpart1, Finset.sum_comm]
  have hinner : ∀ v ∈ U,
      (∑ s : V → Bool, productWeight (profileOfProb a) s *
          (if s r = false ∧ s v = false then (1 : ℝ) else 0)) =
        (1 - q) * (1 - p) := by
    intro v hv
    have hvr : v ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    have h1 : (∑ s : V → Bool, productWeight (profileOfProb a) s *
          (if s r = false ∧ s v = false then (1 : ℝ) else 0)) =
        ∑ s : V → Bool, (if ∀ u ∈ ({r, v} : Finset V), s u = false then
          productWeight (profileOfProb a) s else 0) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases h : s r = false ∧ s v = false <;> simp [h]
    rw [h1, sum_productWeight_filter hsum {r, v} (fun _ ↦ false),
      Finset.prod_pair hvr.symm]
    simp [a, hvr]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hU_card : U.card = Fintype.card V - 2 := by
    have hmem : i ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ]
    omega
  have h2 : 2 ≤ Fintype.card V := by
    have := Finset.card_le_univ ({r, i} : Finset V)
    rw [Finset.card_pair hir.symm] at this
    exact this
  rw [hU_card, Nat.cast_sub h2, Nat.cast_ofNat]
  ring

/-- **Theorem `th:starNash`** (`main.tex:319-327, 451-459`): for the star graph `K_{1, n-1}` and any
`C ∈ (L / n, L)` with `L > 0`, there exists a fractional Nash equilibrium. -/
theorem exists_isFractionalNash_starGraph (r : V) {C L : ℝ} (hL : 0 < L)
    (hC_lo : L / (Fintype.card V : ℝ) < C) (hC_hi : C < L) :
    ∃ p : V → Bool → ℝ, IsFractionalNash (SimpleGraph.starGraph r) C L p := by
  have : Nonempty V := ⟨r⟩
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_gt1 : (1 : ℝ) < (Fintype.card V : ℝ) := by
    have h1 : L / (Fintype.card V : ℝ) < L := lt_trans hC_lo hC_hi
    rw [div_lt_iff₀ hn_pos] at h1
    nlinarith
  have hn_ge2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by
    have : 2 ≤ Fintype.card V := by
      by_contra hlt
      have hle : Fintype.card V ≤ 1 := by omega
      have : (Fintype.card V : ℝ) ≤ 1 := by exact_mod_cast hle
      linarith
    exact_mod_cast this
  set n : ℝ := (Fintype.card V : ℝ)
  set t : ℝ := C * n / L
  have ht_gt1 : 1 < t := by
    dsimp only [t]
    rw [lt_div_iff₀ hL, one_mul]
    exact (div_lt_iff₀ hn_pos).mp hC_lo
  have ht_ltn : t < n := by
    dsimp only [t]
    rw [div_lt_iff₀ hL]
    nlinarith
  set denom : ℝ := t * (n - 2) + 1
  have hdenom_pos : 0 < denom := by nlinarith
  set q : ℝ := (n - t) / denom
  have hq_pos : 0 < q := div_pos (by linarith) hdenom_pos
  have hq_lt1 : q < 1 := by
    rw [div_lt_one hdenom_pos]
    dsimp only [denom]
    nlinarith
  set d2 : ℝ := (n - 2) * q + 1
  have hd2_pos : 0 < d2 := by nlinarith
  set p : ℝ := (n - 1) * q / d2
  have hp_pos : 0 < p := div_pos (by nlinarith) hd2_pos
  have hp_lt1 : p < 1 := by
    rw [div_lt_one hd2_pos]
    dsimp only [d2]
    nlinarith
  let a : V → ℝ := fun v ↦ if v = r then q else p
  refine ⟨profileOfProb a, ?_⟩
  rw [isFractionalNash_iff]
  have ha : ∀ i : V, 0 < a i ∧ a i < 1 := fun i ↦ by
    dsimp only [a]; split_ifs
    · exact ⟨hq_pos, hq_lt1⟩
    · exact ⟨hp_pos, hp_lt1⟩
  have hint : ∀ i : V, 0 < profileOfProb a i true ∧ profileOfProb a i true < 1 := fun i ↦ by
    simpa [profileOfProb_true] using ha i
  have hmix : ∀ i : V, IsMixedStrategy (profileOfProb a i) := fun i ↦
    (isMixedStrategy_profileOfProb_iff a i).mpr ⟨(ha i).1.le, (ha i).2.le⟩
  refine ⟨(isMixedNash_inoculationGame_iff _ hL hmix).mpr fun i ↦ ?_, hint⟩
  have hval : (n - q) / d2 = t := by
    dsimp only [d2, q, denom]
    field_simp
    ring
  have hS : expectedCompSize (SimpleGraph.starGraph r) (profileOfProb a) i = t := by
    by_cases hir : i = r
    · rw [hir, expectedCompSize_starGraph_center r q p, ← hval]
      dsimp only [p, d2]
      field_simp
      ring
    · rw [expectedCompSize_starGraph_leaf hir q p, ← hval]
      dsimp only [p, d2]
      field_simp
      ring
  refine ⟨fun h0 ↦ by linarith [(hint i).1], fun h1 ↦ by linarith [(hint i).2], fun _ ↦ hS⟩

end StarGraphFractionalNash

section VertexTransitiveFractionalNash

/-- A simple graph `G` is **vertex-transitive** if its automorphism group acts transitively on the
vertex set (`main.tex:332-340, 463`). -/
def IsVertexTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

/-- Equivalence unfolding `IsVertexTransitive`. -/
theorem isVertexTransitive_iff {V : Type*} {G : SimpleGraph V} :
    IsVertexTransitive G ↔ ∀ u v : V, ∃ φ : G ≃g G, φ u = v := by
  unfold IsVertexTransitive; rfl

private lemma compSize_comp_iso_symm {V : Type*} [Fintype V] {G : SimpleGraph V}
    (φ : G ≃g G) (s : V → Bool) (i : V) :
    compSize G (s ∘ φ.symm) (φ i) = compSize G s i := by
  classical
  by_cases hsi : s i = false
  · have hsi' : (s ∘ φ.symm) (φ i) = false := by simp [hsi]
    rw [compSize_eq_card_supp G hsi', compSize_eq_card_supp G hsi]
    let e : {v : V // s v = false} ≃ {v : V // (s ∘ φ.symm) v = false} :=
      { toFun := fun v ↦ ⟨φ v.1, by simp [v.2]⟩
        invFun := fun v ↦ ⟨φ.symm v.1, v.2⟩
        left_inv := fun v ↦ Subtype.ext (φ.symm_apply_apply v.1)
        right_inv := fun v ↦ Subtype.ext (φ.apply_symm_apply v.1) }
    let ψ : attackGraph G s ≃g attackGraph G (s ∘ φ.symm) :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp only [attackGraph_adj, e, Equiv.coe_fn_mk]
          exact φ.map_adj_iff }
    let S₁ : Finset {v : V // s v = false} :=
      Finset.univ.filter fun v ↦ v ∈ ((attackGraph G s).connectedComponentMk ⟨i, hsi⟩).supp
    let S₂ : Finset {v : V // (s ∘ φ.symm) v = false} :=
      Finset.univ.filter fun v ↦
        v ∈ ((attackGraph G (s ∘ φ.symm)).connectedComponentMk ⟨φ i, hsi'⟩).supp
    have hc1 : ((attackGraph G s).connectedComponentMk ⟨i, hsi⟩).supp.ncard = S₁.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [S₁]
    have hc2 : ((attackGraph G (s ∘ φ.symm)).connectedComponentMk ⟨φ i, hsi'⟩).supp.ncard =
        S₂.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [S₂]
    have hψ_symm : ψ.symm ⟨φ i, hsi'⟩ = ⟨i, hsi⟩ := Subtype.ext (φ.symm_apply_apply i)
    rw [hc1, hc2]
    refine Finset.card_bij (fun v _ ↦ ψ.symm v) ?_ ?_ ?_
    · intro v hv
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hv ⊢
      obtain ⟨w⟩ := hv
      rw [← hψ_symm]
      exact ⟨w.map ψ.symm.toHom⟩
    · intro v₁ _ v₂ _ h; exact ψ.symm.injective h
    · intro v hv
      refine ⟨ψ v, ?_, ψ.symm_apply_apply v⟩
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hv ⊢
      obtain ⟨w⟩ := hv
      exact ⟨w.map ψ.toHom⟩
  · have htrue : s i = true := by cases hs : s i <;> simp_all
    have htrue' : (s ∘ φ.symm) (φ i) = true := by simp [htrue]
    rw [compSize_of_true G htrue, compSize_of_true G htrue']

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma expectedCompSize_const_iso {G : SimpleGraph V} (φ : G ≃g G) (q : ℝ) (i : V) :
    expectedCompSize G (profileOfProb (fun _ ↦ q)) (φ i) =
      expectedCompSize G (profileOfProb (fun _ ↦ q)) i := by
  rw [expectedCompSize_eq_sum, expectedCompSize_eq_sum]
  let e : (V → Bool) ≃ (V → Bool) := Equiv.arrowCongr φ.toEquiv (Equiv.refl Bool)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have he : e s = s ∘ φ.symm := rfl
  rw [he]
  have hpw : productWeight (profileOfProb (fun _ : V ↦ q)) (s ∘ φ.symm) =
      productWeight (profileOfProb (fun _ : V ↦ q)) s := by
    rw [productWeight_def, productWeight_def]
    have hfac : ∀ u : V, profileOfProb (fun _ : V ↦ q) u (s (φ.symm u)) =
        if s (φ.symm u) then q else 1 - q := fun u ↦ by
      cases s (φ.symm u) <;> simp
    have hfac' : ∀ u : V, profileOfProb (fun _ : V ↦ q) u (s u) =
        if s u then q else 1 - q := fun u ↦ by
      cases s u <;> simp
    simp_rw [Function.comp_apply, hfac, hfac']
    exact Equiv.prod_comp φ.symm.toEquiv (fun v : V ↦ if s v then q else 1 - q)
  have hupd : Function.update (s ∘ φ.symm) (φ i) false = (Function.update s i false) ∘ φ.symm := by
    funext v
    by_cases hv : v = φ i
    · subst hv; simp
    · have hne : φ.symm v ≠ i := fun h ↦ hv (by rw [← h, φ.apply_symm_apply])
      simp [Function.update_of_ne hv, Function.update_of_ne hne]
  rw [hpw, hupd, compSize_comp_iso_symm φ (Function.update s i false) i]

/-- **Theorem `th:vertexTransitiveNash`** (`main.tex:332-340, 462-477`): for every finite connected
vertex-transitive graph `G` and all `C ∈ (L / n, L)` with `L > 0`, there exists a symmetric
fractional Nash equilibrium. -/
theorem exists_isFractionalNash_of_isVertexTransitive {G : SimpleGraph V}
    (hG : G.Connected) (hvt : IsVertexTransitive G)
    {C L : ℝ} (hL : 0 < L) (hC_lo : L / (Fintype.card V : ℝ) < C) (hC_hi : C < L) :
    ∃ p : V → Bool → ℝ, IsFractionalNash G C L p := by
  have : Nonempty V := hG.nonempty
  obtain ⟨i₀⟩ := hG.nonempty
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let f : ℝ → ℝ := fun q ↦ expectedCompSize G (profileOfProb (fun _ ↦ q)) i₀
  have hpw_const : ∀ (q : ℝ) (s : V → Bool),
      productWeight (profileOfProb (fun _ : V ↦ q)) s = ∏ v : V, if s v then q else 1 - q := by
    intro q s
    rw [productWeight_def]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    cases s v <;> simp
  have hf_cont : Continuous f := by
    have hfun : f = fun q ↦
        ∑ s : V → Bool, (∏ v : V, if s v then q else 1 - q) *
          (compSize G (Function.update s i₀ false) i₀ : ℝ) := by
      funext q
      dsimp only [f]
      rw [expectedCompSize_eq_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hpw_const]
    rw [hfun]
    have hsum_cont : ∀ (S : Finset (V → Bool)),
        Continuous fun q : ℝ ↦ ∑ s ∈ S, (∏ v : V, if s v then q else 1 - q) *
          (compSize G (Function.update s i₀ false) i₀ : ℝ) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | @insert s S' hs ih =>
        simp_rw [Finset.sum_insert hs]
        refine Continuous.add ?_ ih
        refine Continuous.mul ?_ continuous_const
        have hprod_cont : ∀ (T : Finset V),
            Continuous fun q : ℝ ↦ ∏ v ∈ T, if s v then q else 1 - q := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp only [Finset.prod_empty]; exact continuous_const
          | @insert v T' hv ihT =>
            simp_rw [Finset.prod_insert hv]
            refine Continuous.mul ?_ ihT
            cases s v
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact continuous_const.sub continuous_id
            · simp only [↓reduceIte]
              exact continuous_id
        exact hprod_cont Finset.univ
    exact hsum_cont Finset.univ
  have hf_zero : f 0 = (Fintype.card V : ℝ) := by
    dsimp only [f]
    rw [expectedCompSize_eq_sum]
    have hsingle : ∀ s : V → Bool,
        productWeight (profileOfProb (fun _ : V ↦ (0 : ℝ))) s =
          if s = fun _ ↦ false then 1 else 0 := by
      intro s
      rw [hpw_const]
      by_cases hs : s = fun _ ↦ false
      · subst hs; simp
      · simp only [hs, ↓reduceIte]
        have hex : ∃ v : V, s v = true := by
          by_contra hall
          push Not at hall
          exact hs (funext fun v ↦ by cases hsv : s v <;> simp_all)
        obtain ⟨v, hv⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
    simp_rw [hsingle]
    simp [Function.update_eq_self, compSize_allFalse_of_connected hG i₀]
  have hf_one : f 1 = 1 := by
    dsimp only [f]
    rw [expectedCompSize_eq_sum]
    have hsingle : ∀ s : V → Bool,
        productWeight (profileOfProb (fun _ : V ↦ (1 : ℝ))) s =
          if s = fun _ ↦ true then 1 else 0 := by
      intro s
      rw [hpw_const]
      by_cases hs : s = fun _ ↦ true
      · subst hs; simp
      · simp only [hs, ↓reduceIte]
        have hex : ∃ v : V, s v = false := by
          by_contra hall
          push Not at hall
          exact hs (funext fun v ↦ by cases hsv : s v <;> simp_all)
        obtain ⟨v, hv⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
    simp_rw [hsingle]
    simp [compSize_update_allTrue]
  set t : ℝ := C * (Fintype.card V : ℝ) / L
  have ht_gt1 : 1 < t := by
    dsimp only [t]
    rw [lt_div_iff₀ hL, one_mul]
    exact (div_lt_iff₀ hn_pos).mp hC_lo
  have ht_ltn : t < (Fintype.card V : ℝ) := by
    dsimp only [t]
    rw [div_lt_iff₀ hL]
    nlinarith
  have ht_mem : t ∈ Set.Icc (f 1) (f 0) := by
    rw [hf_one, hf_zero]
    exact ⟨ht_gt1.le, ht_ltn.le⟩
  obtain ⟨q, hq_icc, hfq⟩ :=
    intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hf_cont.continuousOn ht_mem
  have hq_pos : 0 < q := lt_of_le_of_ne hq_icc.1 fun h ↦ by
    rw [← h, hf_zero] at hfq; linarith
  have hq_lt1 : q < 1 := lt_of_le_of_ne hq_icc.2 fun h ↦ by
    rw [h, hf_one] at hfq; linarith
  refine ⟨profileOfProb (fun _ ↦ q), ?_⟩
  rw [isFractionalNash_iff]
  have hint : ∀ i : V, 0 < profileOfProb (fun _ ↦ q) i true ∧
      profileOfProb (fun _ ↦ q) i true < 1 := fun _ ↦ by
    simp [hq_pos, hq_lt1]
  have hmix : ∀ i : V, IsMixedStrategy (profileOfProb (fun _ ↦ q) i) := fun i ↦
    (isMixedStrategy_profileOfProb_iff _ i).mpr hq_icc
  refine ⟨(isMixedNash_inoculationGame_iff G hL hmix).mpr fun i ↦ ?_, hint⟩
  obtain ⟨φ, hφ⟩ := hvt i₀ i
  have hSi : expectedCompSize G (profileOfProb (fun _ ↦ q)) i = t := by
    rw [← hφ, expectedCompSize_const_iso φ q i₀]
    exact hfq
  refine ⟨fun h0 ↦ by linarith [(hint i).1], fun h1 ↦ by linarith [(hint i).2], fun _ ↦ hSi⟩

end VertexTransitiveFractionalNash

end Papers.arxiv_2304_12303
