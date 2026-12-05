module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, Mehdi Mhalla, Simon
   Perdrix, "Small k-pairable states", arXiv:2309.09956, https://arxiv.org/abs/2309.09956.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09956.LocalComplementation
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting upper bound on `k`-vertex-minor universality

Formalizes Proposition 5 (the Section 5 counting upper bound) of Nathan Claudet, Mehdi Mhalla,
and Simon Perdrix, *Small $k$-pairable states* (`arXiv:2309.09956`, `main.tex:486-497`).

## Main results

* `Papers.arxiv_2309_09956.card_vertexMinors_le`: on any fixed `k`-subset `K ⊆ V`, the number of
  vertex-minors of `G` on `K` is at most `6 ^ k * 3 ^ (|V| - k)`.
* `Papers.arxiv_2309_09956.lt_sqrt_two_mul_card_logb_three_add_two_of_isVertexMinorUniversal`:
  if a graph `G` of order `n` is `k`-vertex-minor universal, then `k < √(2 n log₂ 3) + 2`.
-/

public section

namespace Papers.arxiv_2309_09956

open SimpleGraph Finset

section CountingUpperBound

variable {V : Type*} [Fintype V]

/-- A `2 × 2` binary matrix in `SL₂(𝔽₂)` represented by its four entries `(a, b, c, d)` with
`a * d + b * c = 1`. There are exactly 6 such matrices. -/
private abbrev SL2F2 := { m : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 //
  m.1 * m.2.2.2 + m.2.1 * m.2.2.1 = 1 }

private def sl2Apply (m : SL2F2) (p : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (m.1.1 * p.1 + m.1.2.1 * p.2, m.1.2.2.1 * p.1 + m.1.2.2.2 * p.2)

private def sl2Id : SL2F2 := ⟨(1, 0, 0, 1), by decide⟩

private def sl2Mul (m₁ m₂ : SL2F2) : SL2F2 :=
  ⟨(m₁.1.1 * m₂.1.1 + m₁.1.2.1 * m₂.1.2.2.1,
    m₁.1.1 * m₂.1.2.1 + m₁.1.2.1 * m₂.1.2.2.2,
    m₁.1.2.2.1 * m₂.1.1 + m₁.1.2.2.2 * m₂.1.2.2.1,
    m₁.1.2.2.1 * m₂.1.2.1 + m₁.1.2.2.2 * m₂.1.2.2.2), by
    rcases m₁ with ⟨⟨a₁, b₁, c₁, d₁⟩, h₁⟩
    rcases m₂ with ⟨⟨a₂, b₂, c₂, d₂⟩, h₂⟩
    have hprod : (a₁ * d₁ + b₁ * c₁) * (a₂ * d₂ + b₂ * c₂) = 1 := by rw [h₁, h₂, mul_one]
    have h2 : (2 : ZMod 2) = 0 := rfl
    linear_combination hprod + h2 * (a₁ * c₁ * a₂ * b₂ + b₁ * d₁ * c₂ * d₂)⟩

private def sl2Inv (m : SL2F2) : SL2F2 :=
  ⟨(m.1.2.2.2, m.1.2.1, m.1.2.2.1, m.1.1), by
    rcases m with ⟨⟨a, b, c, d⟩, hm⟩
    linear_combination hm⟩

private theorem sl2Apply_mul (m₁ m₂ : SL2F2) (p : ZMod 2 × ZMod 2) :
    sl2Apply (sl2Mul m₁ m₂) p = sl2Apply m₁ (sl2Apply m₂ p) := by
  rcases m₁ with ⟨⟨a₁, b₁, c₁, d₁⟩, _⟩
  rcases m₂ with ⟨⟨a₂, b₂, c₂, d₂⟩, _⟩
  rcases p with ⟨x, z⟩
  simp only [sl2Apply, sl2Mul, Prod.mk.injEq]
  constructor <;> ring

private theorem sl2Apply_id (p : ZMod 2 × ZMod 2) : sl2Apply sl2Id p = p := by
  rcases p with ⟨x, z⟩; simp [sl2Apply, sl2Id]

private theorem sl2Apply_bijective (m : SL2F2) : Function.Bijective (sl2Apply m) := by
  have hinv : ∀ p, sl2Apply (sl2Inv m) (sl2Apply m p) = p := by
    intro ⟨x, z⟩
    rcases m with ⟨⟨a, b, c, d⟩, hm⟩
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp only [sl2Apply, sl2Inv, Prod.mk.injEq]
    constructor
    · linear_combination x * hm + h2 * (b * d * z)
    · linear_combination z * hm + h2 * (a * c * x)
  exact (Finite.injective_iff_bijective).mp fun p q h => by
    rw [← hinv p, ← hinv q, h]

private def sl2FirstRow (m : SL2F2) : { p : ZMod 2 × ZMod 2 // p ≠ (0, 0) } :=
  ⟨(m.1.1, m.1.2.1), by
    rcases m with ⟨⟨a, b, c, d⟩, hm⟩
    intro h
    rcases Prod.mk.inj h with ⟨ha, hb⟩
    rw [ha, hb] at hm
    simp at hm⟩

private theorem card_sl2F2 : Fintype.card SL2F2 = 6 := by decide

private theorem card_nonzero_pair :
    Fintype.card { p : ZMod 2 × ZMod 2 // p ≠ (0, 0) } = 3 := by decide

/-- The unsigned stabilizer subspace `W(G) = {(x, A_G x) | x ∈ 𝔽₂^V}` of a simple graph `G`. -/
private def graphSympSpace (G : SimpleGraph V) : Set (V → ZMod 2 × ZMod 2) := by
  classical
  exact { f | ∀ v : V, (f v).2 = ∑ w ∈ Finset.univ.filter (G.Adj v), (f w).1 }

private theorem graphSympSpace_injective : Function.Injective (@graphSympSpace V _) := by
  classical
  intro G₁ G₂ hEq
  ext u v
  let x : V → ZMod 2 := fun w => if w = v then 1 else 0
  let f : V → ZMod 2 × ZMod 2 := fun w =>
    (x w, ∑ y ∈ Finset.univ.filter (G₁.Adj w), x y)
  have hf1 : f ∈ graphSympSpace G₁ := fun _ => rfl
  have hf2 : f ∈ graphSympSpace G₂ := hEq ▸ hf1
  have hu := hf2 u
  dsimp only [f] at hu
  have hcalc : ∀ (G : SimpleGraph V),
      (∑ y ∈ Finset.univ.filter (G.Adj u), x y) = if G.Adj u v then (1 : ZMod 2) else 0 := by
    intro G
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      rw [Finset.sum_eq_single v]
      · simp [x]
      · intro w _ hne; simp [x, hne]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj⟩) hnot
    · simp only [hadj, ↓reduceIte]
      refine Finset.sum_eq_zero fun w hw => ?_
      have hne : w ≠ v := fun hEq' => hadj (hEq' ▸ (Finset.mem_filter.mp hw).2)
      simp [x, hne]
  rw [hcalc G₁, hcalc G₂] at hu
  by_cases h1 : G₁.Adj u v <;> by_cases h2 : G₂.Adj u v <;> simp_all

/-- Local complementation `G ⋆ u` transforms `graphSympSpace G` by a local element of
`SL₂(𝔽₂)^V`. -/
private theorem graphSympSpace_localComplement (G : SimpleGraph V) (u : V) :
    ∃ L : V → SL2F2,
      graphSympSpace (localComplement G u) =
        (fun f v => sl2Apply (L v) (f v)) '' graphSympSpace G := by
  classical
  let mU : SL2F2 := ⟨(1, 1, 0, 1), by decide⟩
  let mN : SL2F2 := ⟨(1, 0, 1, 1), by decide⟩
  let L : V → SL2F2 := fun v =>
    if v = u then mU else if G.Adj u v then mN else sl2Id
  refine ⟨L, ?_⟩
  have hbij : Function.Bijective (fun (f : V → ZMod 2 × ZMod 2) v => sl2Apply (L v) (f v)) := by
    refine ⟨fun f g h => funext fun v => (sl2Apply_bijective (L v)).1 (congrFun h v),
            fun g => ⟨fun v => (Equiv.ofBijective _ (sl2Apply_bijective (L v))).symm (g v),
              funext fun v => (Equiv.ofBijective _ (sl2Apply_bijective (L v))).apply_symm_apply _⟩⟩
  have hsub : (fun f v => sl2Apply (L v) (f v)) '' graphSympSpace G ⊆
      graphSympSpace (localComplement G u) := by
    rintro _ ⟨f, hf, rfl⟩ w
    have hfw := hf w
    have hfu := hf u
    have hfx_ne : ∀ y : V, y ≠ u → (sl2Apply (L y) (f y)).1 = (f y).1 := by
      intro y hy
      simp only [L, hy, ↓reduceIte]
      split_ifs <;> simp [sl2Apply, mN, sl2Id]
    by_cases hwu : w = u
    · subst hwu
      have hLHS : (sl2Apply (L w) (f w)).2 = (f w).2 := by simp [L, sl2Apply, mU]
      rw [hLHS, hfu]
      have hfilt : Finset.univ.filter ((localComplement G w).Adj w) =
          Finset.univ.filter (G.Adj w) := by
        ext y; simp [localComplement_adj_self_left]
      rw [hfilt]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyne : y ≠ w := (G.ne_of_adj (Finset.mem_filter.mp hy).2).symm
      exact (hfx_ne y hyne).symm
    · by_cases huw : G.Adj u w
      · have hLHS : (sl2Apply (L w) (f w)).2 = (f w).1 + (f w).2 := by
          simp [L, hwu, huw, sl2Apply, mN]
        rw [hLHS, hfw]
        have hu_mem : u ∈ Finset.univ.filter ((localComplement G u).Adj w) := by
          rw [Finset.mem_filter, localComplement_adj_self_right]
          exact ⟨Finset.mem_univ u, (G.adj_comm _ _).mp huw⟩
        rw [← Finset.add_sum_erase _ _ hu_mem]
        have hfu' : (sl2Apply (L u) (f u)).1 = (f u).1 + (f u).2 := by
          simp [L, sl2Apply, mU]
        rw [hfu', hfu]
        have hsum_er : ∑ y ∈ (Finset.univ.filter ((localComplement G u).Adj w)).erase u,
            (sl2Apply (L y) (f y)).1 =
            ∑ y ∈ (Finset.univ.filter ((localComplement G u).Adj w)).erase u, (f y).1 :=
          Finset.sum_congr rfl fun y hy => hfx_ne y (Finset.mem_erase.mp hy).1
        rw [hsum_er]
        have hsum_full :
            ∑ y ∈ (Finset.univ.filter ((localComplement G u).Adj w)).erase u, (f y).1 =
            ∑ y : V, if y ≠ u ∧ (localComplement G u).Adj w y then (f y).1 else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext y; simp [Finset.mem_erase, Finset.mem_filter]
        have hsum_w :
            ∑ y ∈ Finset.univ.filter (G.Adj w), (f y).1 =
            (f u).1 + ∑ y : V, if y ≠ u ∧ G.Adj w y then (f y).1 else 0 := by
          have huw' : u ∈ Finset.univ.filter (G.Adj w) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, (G.adj_comm _ _).mp huw⟩
          rw [← Finset.add_sum_erase _ _ huw', ← Finset.sum_filter]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext y; simp [Finset.mem_erase, Finset.mem_filter]
        have hsum_u :
            ∑ y ∈ Finset.univ.filter (G.Adj u), (f y).1 =
            (f w).1 + ∑ y : V, if y ≠ u ∧ y ≠ w ∧ G.Adj u y then (f y).1 else 0 := by
          have hwm : w ∈ Finset.univ.filter (G.Adj u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw⟩
          rw [← Finset.add_sum_erase _ _ hwm, ← Finset.sum_filter]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext y
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hyw, huy⟩ => ⟨(G.ne_of_adj huy).symm, hyw, huy⟩,
                 fun ⟨_, hyw, huy⟩ => ⟨hyw, huy⟩⟩
        rw [hsum_full, hsum_w, hsum_u]
        have hpt : ∀ y : V,
            (if y ≠ u ∧ (localComplement G u).Adj w y then (f y).1 else 0) =
            (if y ≠ u ∧ G.Adj w y then (f y).1 else 0) +
              (if y ≠ u ∧ y ≠ w ∧ G.Adj u y then (f y).1 else 0) := by
          intro y
          by_cases hyu : y = u
          · simp [hyu]
          · by_cases hyw : y = w
            · subst hyw; simp
            · simp only [hyu, hyw, ne_eq, not_false_eq_true, true_and, localComplement_adj,
                Ne.symm hyw, huw]
              by_cases h1 : G.Adj w y <;> by_cases h2 : G.Adj u y <;>
                simp [h1, h2, CharTwo.add_self_eq_zero]
        simp_rw [hpt, Finset.sum_add_distrib]
        have h2 : (2 : ZMod 2) = 0 := rfl
        ring_nf
        simp [h2]
      · have hLHS : (sl2Apply (L w) (f w)).2 = (f w).2 := by
          simp [L, hwu, huw, sl2Apply, sl2Id]
        rw [hLHS, hfw]
        have hfilt : Finset.univ.filter ((localComplement G u).Adj w) =
            Finset.univ.filter (G.Adj w) := by
          ext y; simp [localComplement_adj_of_not_adj G huw]
        rw [hfilt]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hyu : y ≠ u := fun hEq => huw (hEq ▸ (G.adj_comm _ _).mp (Finset.mem_filter.mp hy).2)
        exact (hfx_ne y hyu).symm
  have hcard_eq : ∀ G₀ : SimpleGraph V,
      (graphSympSpace G₀).ncard = 2 ^ Fintype.card V := by
    intro G₀
    let e : (V → ZMod 2) ≃ graphSympSpace G₀ := {
      toFun := fun x => ⟨fun v => (x v, ∑ w ∈ Finset.univ.filter (G₀.Adj v), x w), fun _ => rfl⟩
      invFun := fun f v => (f.1 v).1
      left_inv := fun _ => rfl
      right_inv := fun f => Subtype.ext (funext fun v => Prod.ext rfl (f.2 v).symm)
    }
    rw [Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
    have h1 : Fintype.card (graphSympSpace G₀) = Fintype.card (V → ZMod 2) :=
      Fintype.card_congr e.symm
    have h2 : Fintype.card ((graphSympSpace G₀).toFinset) = Fintype.card (graphSympSpace G₀) := by
      refine Fintype.card_congr ⟨fun x => ⟨x.1, Set.mem_toFinset.mp x.2⟩,
        fun x => ⟨x.1, Set.mem_toFinset.mpr x.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [h2, h1, Fintype.card_fun, ZMod.card]
  exact (Set.eq_of_subset_of_ncard_le hsub (by
    rw [Set.ncard_image_of_injective _ hbij.1, hcard_eq, hcard_eq])
    (Set.toFinite _)).symm

/-- Every graph locally equivalent to `G` has symplectic subspace obtained from `graphSympSpace G`
by a local `SL₂(𝔽₂)^V` transformation. -/
private theorem graphSympSpace_of_lcEquiv {G G' : SimpleGraph V} (h : IsLCEquiv G G') :
    ∃ L : V → SL2F2,
      graphSympSpace G' = (fun f v => sl2Apply (L v) (f v)) '' graphSympSpace G :=
  h.ind (P := fun K => ∃ L : V → SL2F2,
      graphSympSpace K = (fun f v => sl2Apply (L v) (f v)) '' graphSympSpace G)
    ⟨fun _ => sl2Id, by ext f; simp [sl2Apply_id]⟩
    (fun K u _ ih => by
      rcases ih with ⟨L₁, hL₁⟩
      rcases graphSympSpace_localComplement K u with ⟨L₂, hL₂⟩
      refine ⟨fun v => sl2Mul (L₂ v) (L₁ v), ?_⟩
      rw [hL₂, hL₁, ← Set.image_comp]
      congr 1
      funext f v
      exact (sl2Apply_mul (L₂ v) (L₁ v) (f v)).symm)

/-- Number of vertex-minors of `G` on a fixed `k`-subset `K ⊆ V` is at most
`6 ^ k * 3 ^ (|V| - k)`. -/
theorem card_vertexMinors_le (G : SimpleGraph V) (K : Finset V) :
    ({ H : SimpleGraph K | IsVertexMinorOn G K H }).ncard ≤
      6 ^ K.card * 3 ^ (Fintype.card V - K.card) := by
  classical
  let Code := (K → SL2F2) × ({ v : V // v ∉ K } → { p : ZMod 2 × ZMod 2 // p ≠ (0, 0) })
  let decode : Code → Set (K → ZMod 2 × ZMod 2) := fun ⟨M, ℓ⟩ =>
    { g | ∃ f ∈ graphSympSpace G,
      (∀ v : { v : V // v ∉ K }, (ℓ v).1.1 * (f v.1).1 + (ℓ v).1.2 * (f v.1).2 = 0) ∧
      (∀ u : K, g u = sl2Apply (M u) (f u.1)) }
  have hfac : ∀ H ∈ { H : SimpleGraph K | IsVertexMinorOn G K H },
      ∃ c : Code, decode c = graphSympSpace H := by
    intro H hH
    rcases (isVertexMinorOn_iff G K H).mp hH with ⟨G', hGG', hG'ind⟩
    obtain ⟨L, hL⟩ := graphSympSpace_of_lcEquiv hGG'
    refine ⟨(fun u => L u.1, fun v => sl2FirstRow (L v.1)), ?_⟩
    ext g
    simp only [decode, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, hf, hzero, hg⟩
      let f' : V → ZMod 2 × ZMod 2 := fun v => sl2Apply (L v) (f v)
      have hf' : f' ∈ graphSympSpace G' := hL ▸ ⟨f, hf, rfl⟩
      have hf'_zero : ∀ v : V, v ∉ K → (f' v).1 = 0 := fun v hv => hzero ⟨v, hv⟩
      intro u
      have h1 := hf' u.1
      rw [hg u]
      change (f' u.1).2 = _
      rw [h1]
      have hsum : ∑ w ∈ Finset.univ.filter (G'.Adj u.1), (f' w).1 =
          ∑ w : K, if H.Adj u w then (g w).1 else 0 := by
        rw [← Finset.sum_filter]
        have hsplit : ∑ w ∈ Finset.univ.filter (G'.Adj u.1), (f' w).1 =
            ∑ w ∈ (Finset.univ.filter (G'.Adj u.1)).filter (· ∈ K), (f' w).1 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot => ?_
          have hwK : w ∉ K := fun h => hnot (Finset.mem_filter.mpr ⟨hw, h⟩)
          exact hf'_zero w hwK
        rw [hsplit]
        refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩) ?_ ?_ ?_ ?_
        · intro w hw
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← hG'ind]; exact h1
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro w hw
          have hHadj : H.Adj u w := (Finset.mem_filter.mp hw).2
          have hG'adj : G'.Adj u.1 w.1 := by rw [← hG'ind] at hHadj; exact hHadj
          exact ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG'adj⟩,
            w.2⟩, rfl⟩
        · intro w hw; exact congrArg Prod.fst (hg ⟨w, (Finset.mem_filter.mp hw).2⟩).symm
      rw [hsum, Finset.sum_filter]
    · intro hg
      let x' : V → ZMod 2 := fun v => if hv : v ∈ K then (g ⟨v, hv⟩).1 else 0
      let f' : V → ZMod 2 × ZMod 2 := fun v =>
        (x' v, ∑ w ∈ Finset.univ.filter (G'.Adj v), x' w)
      have hf' : f' ∈ graphSympSpace G' := fun _ => rfl
      rw [hL] at hf'
      rcases hf' with ⟨f, hf, hff'⟩
      refine ⟨f, hf, ?_, ?_⟩
      · intro ⟨v, hv⟩
        have hv1 : (sl2Apply (L v) (f v)).1 = (f' v).1 := congrArg Prod.fst (congrFun hff' v)
        simpa [sl2FirstRow, sl2Apply, f', x', hv] using hv1
      · intro u
        have hu1 : sl2Apply (L u.1) (f u.1) = f' u.1 := congrFun hff' u.1
        rw [hu1]
        apply Prod.ext
        · simp [f', x', u.2]
        · dsimp only [f']
          rw [hg u]
          have hsum : ∑ w ∈ Finset.univ.filter (G'.Adj u.1), x' w =
              ∑ w ∈ Finset.univ.filter (H.Adj u), (g w).1 := by
            have hsplit : ∑ w ∈ Finset.univ.filter (G'.Adj u.1), x' w =
                ∑ w ∈ (Finset.univ.filter (G'.Adj u.1)).filter (· ∈ K), x' w := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot => ?_
              have hwK : w ∉ K := fun h => hnot (Finset.mem_filter.mpr ⟨hw, h⟩)
              simp [x', hwK]
            rw [hsplit]
            refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩) ?_ ?_ ?_ ?_
            · intro w hw
              have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, by rw [← hG'ind]; exact h1⟩
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro w hw
              have hG'adj : G'.Adj u.1 w.1 := by
                have := (Finset.mem_filter.mp hw).2; rw [← hG'ind] at this; exact this
              exact ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG'adj⟩,
                w.2⟩, rfl⟩
            · intro w hw; simp [x', (Finset.mem_filter.mp hw).2]
          exact hsum.symm
  let chooseCode : { H : SimpleGraph K // IsVertexMinorOn G K H } → Code :=
    fun H => (hfac H.1 H.2).choose
  have hinj : Function.Injective chooseCode := by
    intro H₁ H₂ hEq
    have h1 := (hfac H₁.1 H₁.2).choose_spec
    have h2 := (hfac H₂.1 H₂.2).choose_spec
    have : graphSympSpace H₁.1 = graphSympSpace H₂.1 := by
      rw [← h1, ← h2]; exact congrArg decode hEq
    exact Subtype.ext (graphSympSpace_injective this)
  have hcardCode : Fintype.card Code = 6 ^ K.card * 3 ^ (Fintype.card V - K.card) := by
    simp only [Code, Fintype.card_prod, Fintype.card_fun, card_sl2F2, card_nonzero_pair,
      Fintype.card_coe]
    congr 2
    have hcompl : Fintype.card { v : V // v ∉ K } = (Finset.univ \ K).card := by
      rw [Fintype.card_subtype]
      congr 1; ext v; simp
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
  calc Fintype.card ({ H : SimpleGraph K | IsVertexMinorOn G K H }.toFinset)
      = Fintype.card { H : SimpleGraph K // IsVertexMinorOn G K H } := by
        refine Fintype.card_congr ⟨fun x => ⟨x.1, Set.mem_toFinset.mp x.2⟩,
          fun x => ⟨x.1, Set.mem_toFinset.mpr x.2⟩, fun _ => rfl, fun _ => rfl⟩
    _ ≤ Fintype.card Code := Fintype.card_le_of_injective chooseCode hinj
    _ = 6 ^ K.card * 3 ^ (Fintype.card V - K.card) := hcardCode

/-- Number of simple graphs on a finite type `α` of cardinality `k` is `2 ^ (k.choose 2)`. -/
private theorem card_simpleGraph_eq_two_pow_choose (α : Type*) [Fintype α] :
    Nat.card (SimpleGraph α) = 2 ^ (Fintype.card α).choose 2 := by
  classical
  let E := { e : Sym2 α // ¬ e.IsDiag }
  let eqv : SimpleGraph α ≃ (E → Bool) := {
    toFun := fun G e => decide (e.1 ∈ G.edgeSet)
    invFun := fun f => SimpleGraph.fromEdgeSet { e : Sym2 α | ∃ h : ¬ e.IsDiag, f ⟨e, h⟩ = true }
    left_inv := fun G => by
      ext u v
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff,
        SimpleGraph.mem_edgeSet, decide_eq_true_eq]
      exact ⟨fun ⟨⟨_, h⟩, _⟩ => h, fun h => ⟨⟨G.ne_of_adj h, h⟩, G.ne_of_adj h⟩⟩
    right_inv := fun f => by
      funext ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq,
          huv, ne_eq, not_false_eq_true, and_true, Sym2.mk_isDiag_iff, exists_true_left]
        cases f ⟨s(u, v), he⟩ <;> simp
  }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]
  congr 1
  have hE : Fintype.card E = (Finset.univ.powersetCard 2 : Finset (Finset α)).card := by
    change (Finset.univ : Finset E).card = (Finset.univ.powersetCard 2 : Finset (Finset α)).card
    refine Finset.card_bij (fun e _ => e.1.toFinset) ?_ ?_ ?_
    · intro ⟨e, he⟩ _
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
        rw [Sym2.toFinset_mk_eq]
        exact Finset.card_pair huv
    · intro ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ hEq
      apply Subtype.ext
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have hne1 : a₁ ≠ b₁ := by simpa [Sym2.mk_isDiag_iff] using he₁
          rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hEq
          have h1 : a₁ ∈ ({a₂, b₂} : Finset α) := hEq ▸ Finset.mem_insert_self _ _
          have h2 : b₁ ∈ ({a₂, b₂} : Finset α) := hEq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact absurd rfl hne1
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne1
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      exact ⟨⟨s(a, b), by simpa [Sym2.mk_isDiag_iff] using hab⟩, Finset.mem_univ _,
        Sym2.toFinset_mk_eq⟩
  rw [hE, Finset.card_powersetCard, Finset.card_univ]

/-- **Proposition 5** (`main.tex:486-488`): if a graph `G` of order `n` is
`k`-vertex-minor universal, then `k < √(2 * n * log₂ 3) + 2`. -/
theorem lt_sqrt_two_mul_card_logb_three_add_two_of_isVertexMinorUniversal
    (G : SimpleGraph V) (k : ℕ) (h : IsVertexMinorUniversal G k) :
    (k : ℝ) < Real.sqrt (2 * (Fintype.card V : ℝ) * Real.logb 2 3) + 2 := by
  classical
  have hlog3_gt : (3 / 2 : ℝ) < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 < (3 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (3 / 2 : ℝ)]
  by_cases hk5 : k < 5
  · have hsmall : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hsmall with rfl | rfl | rfl | rfl | rfl
    · have : (0 : ℝ) ≤ Real.sqrt (2 * (Fintype.card V : ℝ) * Real.logb 2 3) :=
        Real.sqrt_nonneg _
      push_cast; linarith
    · have : (0 : ℝ) ≤ Real.sqrt (2 * (Fintype.card V : ℝ) * Real.logb 2 3) :=
        Real.sqrt_nonneg _
      push_cast; linarith
    · have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h.le_card
      have hpos : (0 : ℝ) < 2 * (Fintype.card V : ℝ) * Real.logb 2 3 := by nlinarith
      have : (0 : ℝ) < Real.sqrt (2 * (Fintype.card V : ℝ) * Real.logb 2 3) :=
        Real.sqrt_pos.mpr hpos
      push_cast; linarith
    · have hn : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h.le_card
      have hgt1 : (1 : ℝ) < 2 * (Fintype.card V : ℝ) * Real.logb 2 3 := by nlinarith
      have : (1 : ℝ) < Real.sqrt (2 * (Fintype.card V : ℝ) * Real.logb 2 3) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hgt1
      push_cast; linarith
    · have hn : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h.le_card
      have hgt4 : (4 : ℝ) < 2 * (Fintype.card V : ℝ) * Real.logb 2 3 := by nlinarith
      have : (2 : ℝ) < Real.sqrt (2 * (Fintype.card V : ℝ) * Real.logb 2 3) := by
        have h4 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc (2 : ℝ) = Real.sqrt 4 := h4
          _ < Real.sqrt (2 * (Fintype.card V : ℝ) * Real.logb 2 3) :=
            Real.sqrt_lt_sqrt (by norm_num) hgt4
      push_cast; linarith
  · push Not at hk5
    obtain ⟨K, _, hKcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (by simpa using h.le_card)
    have hall : { H : SimpleGraph K | IsVertexMinorOn G K H } = Set.univ :=
      Set.eq_univ_iff_forall.mpr (h.isVertexMinorOn K hKcard)
    have hcard_le := card_vertexMinors_le G K
    rw [hall, Set.ncard_univ, card_simpleGraph_eq_two_pow_choose,
      Fintype.card_coe, hKcard] at hcard_le
    have hmul : 6 ^ k * 3 ^ (Fintype.card V - k) = 2 ^ k * 3 ^ Fintype.card V := by
      have h6 : (6 : ℕ) ^ k = 2 ^ k * 3 ^ k := by rw [show (6 : ℕ) = 2 * 3 from rfl, mul_pow]
      rw [h6, mul_assoc, ← pow_add, Nat.add_sub_of_le h.le_card]
    rw [hmul] at hcard_le
    have hleR : ((2 : ℝ) ^ (k.choose 2)) ≤ (2 : ℝ) ^ k * (3 : ℝ) ^ Fintype.card V := by
      exact_mod_cast hcard_le
    have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by positivity)).mpr hleR
    rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, mul_one] at hlog
    have hchoose : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have hnat : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      have h1 : (2 * k.choose 2 : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h1
      exact h1
    have hquad : ((k : ℝ) - 2) ^ 2 < 2 * (Fintype.card V : ℝ) * Real.logb 2 3 := by
      have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
      nlinarith
    have hsqrt : (k : ℝ) - 2 < Real.sqrt (2 * (Fintype.card V : ℝ) * Real.logb 2 3) := by
      have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
      have hk2 : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith
      calc (k : ℝ) - 2 = Real.sqrt (((k : ℝ) - 2) ^ 2) := (Real.sqrt_sq hk2).symm
        _ < Real.sqrt (2 * (Fintype.card V : ℝ) * Real.logb 2 3) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) hquad
    linarith

end CountingUpperBound

end Papers.arxiv_2309_09956
