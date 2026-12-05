module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.MonotoneSATSpec

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Section 2.3 (Part 2): Planarity Preservation, Lemma 5 (`sattomonosat`), and Theorem 3

Completes Section 2.3 (`qpl_paper.tex:363–400`) of Laakkonen, Meichanetzidis, and van de Wetering
(`arXiv:2304.02524`): straight-line planarity preservation of `toMonotoneDeclaredCNF`, **Lemma 5**
(`sattomonosat`), and **Theorem 3** (`sattomonosattheorem_part1`, `sattomonosattheorem_part2`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Factored Straight-Line Planarity Preservation of `toMonotoneDeclaredCNF` -/

private lemma getElem_congr_idx {α : Type*} (l : List α) {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (h : a = b) : l[a]'ha = l[b]'hb := by
  subst h; rfl

private abbrev MonoTargetVert (n m L r : ℕ) : Type :=
  (((Fin n ⊕ Fin m) ⊕ Fin L) ⊕ Fin (L + L * r)) ⊕ Fin (L * r + L * r)

private def monoEmbOf (n m L r N F : ℕ) (hN : N = n + L * (r + 1))
    (hF : F = m + L + L * r + L * r) :
    (Fin N ⊕ Fin F) → MonoTargetVert n m L r
  | Sum.inl z =>
    if hzn : z.1 < n then Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨z.1, hzn⟩)))
    else
      if hs0 : (z.1 - n) % (r + 1) = 0 then
        Sum.inl (Sum.inl (Sum.inr ⟨(z.1 - n) / (r + 1), Nat.div_lt_of_lt_mul (by
          have hz_lt : (z : ℕ) < n + L * (r + 1) := hN ▸ z.2
          have hmc := mul_comm (r + 1) L; omega)⟩))
      else
        Sum.inl (Sum.inr ⟨L + ((z.1 - n) / (r + 1) * r + ((z.1 - n) % (r + 1) - 1)), by
          have he : (z.1 - n) / (r + 1) < L := Nat.div_lt_of_lt_mul (by
            have hz_lt : (z : ℕ) < n + L * (r + 1) := hN ▸ z.2
            have hmc := mul_comm (r + 1) L; omega)
          have hlt : (z.1 - n) % (r + 1) < r + 1 := Nat.mod_lt (z.1 - n) (Nat.succ_pos r)
          have ht : (z.1 - n) % (r + 1) - 1 < r := by omega
          have := Nat.mul_le_mul_right r he; nlinarith [ht]⟩)
  | Sum.inr c =>
    if hc_m : c.1 < m then Sum.inl (Sum.inl (Sum.inl (Sum.inr ⟨c.1, hc_m⟩)))
    else if hc_xu : c.1 < m + L then
      Sum.inl (Sum.inr ⟨c.1 - m, by omega⟩)
    else
      Sum.inr ⟨c.1 - (m + L), by
        have hc_lt : (c : ℕ) < m + L + L * r + L * r := hF ▸ c.2
        omega⟩

private lemma monoEmbOf_injective (n m L r N F : ℕ) (hN : N = n + L * (r + 1))
    (hF : F = m + L + L * r + L * r) :
    Function.Injective (monoEmbOf n m L r N F hN hF) := by
  rintro (z₁ | c₁) (z₂ | c₂) heq
  · dsimp only [monoEmbOf] at heq
    by_cases h1 : z₁.1 < n <;> by_cases h2 : z₂.1 < n
    · simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Fin.mk.injEq] at heq
      exact congrArg Sum.inl (Fin.ext heq)
    · simp only [h1, h2, ↓reduceDIte] at heq; split_ifs at heq <;> simp at heq
    · simp only [h1, h2, ↓reduceDIte] at heq; split_ifs at heq <;> simp at heq
    · simp only [h1, h2, ↓reduceDIte] at heq
      by_cases hs1 : (z₁.1 - n) % (r + 1) = 0 <;> by_cases hs2 : (z₂.1 - n) % (r + 1) = 0
      · simp only [hs1, hs2, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at heq
        have hd1 := Nat.div_add_mod (z₁.1 - n) (r + 1)
        have hd2 := Nat.div_add_mod (z₂.1 - n) (r + 1)
        rw [heq, hs1] at hd1; rw [hs2] at hd2
        exact congrArg Sum.inl (Fin.ext (by omega))
      · simp [hs1, hs2] at heq
      · simp [hs1, hs2] at heq
      · simp only [hs1, hs2, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at heq
        have hm1 : (z₁.1 - n) % (r + 1) < r + 1 := Nat.mod_lt (z₁.1 - n) (Nat.succ_pos r)
        have hm2 : (z₂.1 - n) % (r + 1) < r + 1 := Nat.mod_lt (z₂.1 - n) (Nat.succ_pos r)
        have hr_pos : 0 < r := by omega
        have ht1 : (z₁.1 - n) % (r + 1) - 1 < r := by omega
        have ht2 : (z₂.1 - n) % (r + 1) - 1 < r := by omega
        have he_eq : (z₁.1 - n) / (r + 1) = (z₂.1 - n) / (r + 1) := by
          have hd1 : ((z₁.1 - n) % (r + 1) - 1 + (z₁.1 - n) / (r + 1) * r) / r =
              (z₁.1 - n) / (r + 1) := by
            rw [Nat.add_mul_div_right _ _ hr_pos, Nat.div_eq_of_lt ht1, zero_add]
          have hd2 : ((z₂.1 - n) % (r + 1) - 1 + (z₂.1 - n) / (r + 1) * r) / r =
              (z₂.1 - n) / (r + 1) := by
            rw [Nat.add_mul_div_right _ _ hr_pos, Nat.div_eq_of_lt ht2, zero_add]
          rw [← hd1, ← hd2]; congr 1; omega
        have hs_eq : (z₁.1 - n) % (r + 1) = (z₂.1 - n) % (r + 1) := by
          rw [he_eq] at heq; omega
        have hd1 := Nat.div_add_mod (z₁.1 - n) (r + 1)
        have hd2 := Nat.div_add_mod (z₂.1 - n) (r + 1)
        rw [he_eq, hs_eq] at hd1
        exact congrArg Sum.inl (Fin.ext (by omega))
  · dsimp only [monoEmbOf] at heq
    by_cases hzn : z₁.1 < n <;> by_cases hc_m : c₂.1 < m <;> by_cases hc_xu : c₂.1 < m + L
    all_goals simp only [hzn, hc_m, hc_xu, ↓reduceDIte] at heq
    all_goals (try by_cases hs0 : (z₁.1 - n) % (r + 1) = 0 <;> simp only [hs0, ↓reduceDIte] at heq)
    all_goals simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq, reduceCtorEq] at heq
    exact absurd (heq ▸ Nat.le_add_right L _)
      (Nat.not_le.mpr (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hc_m) hc_xu))
  · dsimp only [monoEmbOf] at heq
    by_cases hzn : z₂.1 < n <;> by_cases hc_m : c₁.1 < m <;> by_cases hc_xu : c₁.1 < m + L
    all_goals simp only [hzn, hc_m, hc_xu, ↓reduceDIte] at heq
    all_goals (try by_cases hs0 : (z₂.1 - n) % (r + 1) = 0 <;> simp only [hs0, ↓reduceDIte] at heq)
    all_goals simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq, reduceCtorEq] at heq
    exact absurd (heq.symm ▸ Nat.le_add_right L _)
      (Nat.not_le.mpr (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hc_m) hc_xu))
  · dsimp only [monoEmbOf] at heq
    by_cases h1a : c₁.1 < m <;> by_cases h1b : c₁.1 < m + L <;>
      by_cases h2a : c₂.1 < m <;> by_cases h2b : c₂.1 < m + L
    all_goals simp only [h1a, h1b, h2a, h2b, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq,
      Fin.mk.injEq, reduceCtorEq] at heq
    all_goals exact congrArg Sum.inr (Fin.ext (by omega))

/-- Explicit straight-line planar supergraph on `MonoTargetVert n m L r` built by three rounds of
`addParallelTwoPathsOnListGraph`. -/
private lemma exists_monoTargetGraph_planar {n m L r : ℕ}
    (G₀ : _root_.SimpleGraph (Fin n ⊕ Fin m)) (hG₀ : HasStraightLineDrawing G₀)
    (negVar : Fin L → Fin n) (negCl : Fin L → Fin m)
    (hneg : ∀ e : Fin L, G₀.Adj (Sum.inl (negVar e)) (Sum.inr (negCl e))) :
    ∃ G : _root_.SimpleGraph (MonoTargetVert n m L r),
      HasStraightLineDrawing G ∧
      (∀ (x : Fin n) (j : Fin m), G₀.Adj (Sum.inl x) (Sum.inr j) →
        G.Adj (Sum.inl (Sum.inl (Sum.inl (Sum.inl x))))
              (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))) ∧
      (∀ e : Fin L,
        G.Adj (Sum.inl (Sum.inl (Sum.inr e)))
              (Sum.inl (Sum.inl (Sum.inl (Sum.inr (negCl e)))))) ∧
      (∀ e : Fin L,
        G.Adj (Sum.inl (Sum.inl (Sum.inl (Sum.inl (negVar e)))))
              (Sum.inl (Sum.inr ⟨e.1, by omega⟩)) ∧
        G.Adj (Sum.inl (Sum.inl (Sum.inr e)))
              (Sum.inl (Sum.inr ⟨e.1, by omega⟩))) ∧
      (∀ (idx : ℕ) (hidx : idx < L * r) (hr_pos : 0 < r) (he : idx / r < L),
        let ht : idx % r < r := Nat.mod_lt _ hr_pos
        let wV : Fin (L + L * r) :=
          ⟨L + ((idx / r) * r + (idx % r)), by
            have := Nat.mul_le_mul_right r he; nlinarith [ht]⟩
        (G.Adj (Sum.inl (Sum.inl (Sum.inl (Sum.inl (negVar ⟨idx / r, he⟩)))))
               (Sum.inr ⟨idx, by omega⟩) ∧
         G.Adj (Sum.inl (Sum.inr wV))
               (Sum.inr ⟨idx, by omega⟩)) ∧
        (G.Adj (Sum.inl (Sum.inl (Sum.inr ⟨idx / r, he⟩)))
               (Sum.inr ⟨L * r + idx, by omega⟩) ∧
         G.Adj (Sum.inl (Sum.inr wV))
               (Sum.inr ⟨L * r + idx, by omega⟩))) := by
  let negEdges : List ((Fin n ⊕ Fin m) × (Fin n ⊕ Fin m)) :=
    (List.finRange L).map fun e ↦ (Sum.inl (negVar e), Sum.inr (negCl e))
  have hneg_len : negEdges.length = L := by simp [negEdges]
  have hneg_adj : ∀ p ∈ negEdges, G₀.Adj p.1 p.2 := by
    intro p hp; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp; exact hneg e
  let G₁ := addParallelTwoPathsOnListGraph G₀ negEdges
  have hG₁ : HasStraightLineDrawing G₁ :=
    isStraightLinePlanar_addParallelTwoPathsOnList hG₀ negEdges hneg_adj
  let xuPairOf (e : Fin L) :
      ((Fin n ⊕ Fin m) ⊕ Fin negEdges.length) × ((Fin n ⊕ Fin m) ⊕ Fin negEdges.length) :=
    (Sum.inl (Sum.inl (negVar e)), Sum.inr ⟨e.1, hneg_len.symm ▸ e.2⟩)
  have hxu_adj1 : ∀ e : Fin L, G₁.Adj (xuPairOf e).1 (xuPairOf e).2 := fun e ↦ by
    change Sum.inl (negVar e) = (negEdges[e.1]'(hneg_len.symm ▸ e.2)).1 ∨ _; simp [negEdges]
  let xuPlusWPairs :=
    ((List.finRange L).map xuPairOf) ++
      ((List.finRange L).flatMap fun e ↦ (List.finRange r).map fun _ ↦ xuPairOf e)
  have hxuW_len : xuPlusWPairs.length = L + L * r := by
    simp [xuPlusWPairs, List.length_flatMap, List.map_const']
  have hxuW_adj : ∀ p ∈ xuPlusWPairs, G₁.Adj p.1 p.2 := by
    intro p hp; rw [List.mem_append] at hp
    rcases hp with hp1 | hp2
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp1; exact hxu_adj1 e
    · obtain ⟨e, _, hp2'⟩ := List.mem_flatMap.mp hp2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp2'; exact hxu_adj1 e
  let G₂ := addParallelTwoPathsOnListGraph G₁ xuPlusWPairs
  have hG₂ : HasStraightLineDrawing G₂ :=
    isStraightLinePlanar_addParallelTwoPathsOnList hG₁ xuPlusWPairs hxuW_adj
  let wVertG₂ (e : Fin L) (t : Fin r) :
      (((Fin n ⊕ Fin m) ⊕ Fin negEdges.length) ⊕ Fin xuPlusWPairs.length) :=
    Sum.inr ⟨L + (e.1 * r + t.1), by
      rw [hxuW_len]; have := Nat.mul_le_mul_right r e.2; nlinarith [t.2]⟩
  have hget_xuW_w : ∀ (e : Fin L) (t : Fin r),
      xuPlusWPairs[L + (e.1 * r + t.1)]'(by
        rw [hxuW_len]; have := Nat.mul_le_mul_right r e.2; nlinarith [t.2]) = xuPairOf e := by
    intro e t
    have h1 : ((List.finRange L).map xuPairOf).length = L := by simp
    dsimp only [xuPlusWPairs]; rw [List.getElem_append_right (by rw [h1]; omega)]
    have hlt_mr : e.1 * r + t.1 < L * r := by
      have := Nat.mul_le_mul_right r e.2; nlinarith [t.2]
    have hidx : L + (e.1 * r + t.1) - ((List.finRange L).map xuPairOf).length =
        e.1 * r + t.1 := by rw [h1]; omega
    have hr_pos : 0 < r := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 t)
    have hdiv : (e.1 * r + t.1) / r = e.1 := by
      rw [add_comm, Nat.add_mul_div_right _ _ hr_pos, Nat.div_eq_of_lt t.2, zero_add]
    have hstep := @getElem_finRange_flatMap_finRange _ ⟨xuPairOf e⟩ L r
      (fun e' _ ↦ xuPairOf e') (e.1 * r + t.1) hlt_mr
    dsimp only at hstep; simpa [hidx, Fin.ext_iff, hdiv] using hstep
  let xwPairs : List ((((Fin n ⊕ Fin m) ⊕ Fin negEdges.length) ⊕ Fin xuPlusWPairs.length) ×
      (((Fin n ⊕ Fin m) ⊕ Fin negEdges.length) ⊕ Fin xuPlusWPairs.length)) :=
    (List.finRange L).flatMap fun e ↦
      (List.finRange r).map fun t ↦ (Sum.inl (Sum.inl (Sum.inl (negVar e))), wVertG₂ e t)
  let uwPairs : List ((((Fin n ⊕ Fin m) ⊕ Fin negEdges.length) ⊕ Fin xuPlusWPairs.length) ×
      (((Fin n ⊕ Fin m) ⊕ Fin negEdges.length) ⊕ Fin xuPlusWPairs.length)) :=
    (List.finRange L).flatMap fun e ↦
      (List.finRange r).map fun t ↦ (Sum.inl (Sum.inr ⟨e.1, hneg_len.symm ▸ e.2⟩), wVertG₂ e t)
  let xwAndUwPairs := xwPairs ++ uwPairs
  have hxw_len : xwPairs.length = L * r := by simp [xwPairs, List.length_flatMap, List.map_const']
  have huw_len : uwPairs.length = L * r := by simp [uwPairs, List.length_flatMap, List.map_const']
  have hxwUw_len : xwAndUwPairs.length = L * r + L * r := by
    simp [xwAndUwPairs, hxw_len, huw_len]
  have hxwUw_adj : ∀ p ∈ xwAndUwPairs, G₂.Adj p.1 p.2 := by
    intro p hp; rw [List.mem_append] at hp
    rcases hp with hp1 | hp2
    · obtain ⟨e, _, hp1'⟩ := List.mem_flatMap.mp hp1
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp1'
      change _ = (xuPlusWPairs[L + (e.1 * r + t.1)]'_).1 ∨ _
      rw [hget_xuW_w e t]; exact Or.inl rfl
    · obtain ⟨e, _, hp2'⟩ := List.mem_flatMap.mp hp2
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp2'
      change _ = (xuPlusWPairs[L + (e.1 * r + t.1)]'_).1 ∨
        _ = (xuPlusWPairs[L + (e.1 * r + t.1)]'_).2
      rw [hget_xuW_w e t]; exact Or.inr rfl
  let G₃ := addParallelTwoPathsOnListGraph G₂ xwAndUwPairs
  have hG₃ : HasStraightLineDrawing G₃ :=
    isStraightLinePlanar_addParallelTwoPathsOnList hG₂ xwAndUwPairs hxwUw_adj
  let eqv : MonoTargetVert n m L r ≃
      ((((Fin n ⊕ Fin m) ⊕ Fin negEdges.length) ⊕ Fin xuPlusWPairs.length) ⊕
        Fin xwAndUwPairs.length) :=
    (((Equiv.refl (Fin n ⊕ Fin m)).sumCongr (finCongr hneg_len.symm)).sumCongr
      (finCongr hxuW_len.symm)).sumCongr (finCongr hxwUw_len.symm)
  refine ⟨G₃.comap eqv, isStraightLinePlanar_comap_injective hG₃ eqv.injective,
    fun x j hxj ↦ hxj, fun e ↦ ?_, fun e ↦ ?_, fun idx hidx hr_pos he ↦ ?_⟩
  · simp only [SimpleGraph.comap_adj, eqv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      finCongr_apply]
    exact Or.inr (by simp [negEdges])
  · have hget0 : xuPlusWPairs[e.1]'(by rw [hxuW_len]; omega) = xuPairOf e := by
      dsimp only [xuPlusWPairs]; rw [List.getElem_append_left (by simp [e.2])]; simp
    refine ⟨?_, ?_⟩
    · simp only [SimpleGraph.comap_adj, eqv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        finCongr_apply]
      exact Or.inl (congrArg Prod.fst hget0).symm
    · simp only [SimpleGraph.comap_adj, eqv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        finCongr_apply]
      exact Or.inr (congrArg Prod.snd hget0).symm
  · dsimp only
    have hget_xw : xwPairs[idx]'(hxw_len ▸ hidx) =
        (Sum.inl (Sum.inl (Sum.inl (negVar ⟨idx / r, he⟩))),
         wVertG₂ ⟨idx / r, he⟩ ⟨idx % r, Nat.mod_lt _ hr_pos⟩) :=
      @getElem_finRange_flatMap_finRange _
        ⟨(wVertG₂ ⟨idx / r, he⟩ ⟨0, hr_pos⟩, wVertG₂ ⟨idx / r, he⟩ ⟨0, hr_pos⟩)⟩ L r _ idx hidx
    have hget_uw : uwPairs[idx]'(huw_len ▸ hidx) =
        (Sum.inl (Sum.inr ⟨idx / r, hneg_len.symm ▸ he⟩),
         wVertG₂ ⟨idx / r, he⟩ ⟨idx % r, Nat.mod_lt _ hr_pos⟩) :=
      @getElem_finRange_flatMap_finRange _
        ⟨(wVertG₂ ⟨idx / r, he⟩ ⟨0, hr_pos⟩, wVertG₂ ⟨idx / r, he⟩ ⟨0, hr_pos⟩)⟩ L r _ idx hidx
    have h1 : xwAndUwPairs[idx]'(by rw [hxwUw_len]; omega) =
        (Sum.inl (Sum.inl (Sum.inl (negVar ⟨idx / r, he⟩))),
         wVertG₂ ⟨idx / r, he⟩ ⟨idx % r, Nat.mod_lt _ hr_pos⟩) := by
      dsimp only [xwAndUwPairs]; rw [List.getElem_append_left (hxw_len ▸ hidx)]; exact hget_xw
    have h2 : xwAndUwPairs[L * r + idx]'(by rw [hxwUw_len]; omega) =
        (Sum.inl (Sum.inr ⟨idx / r, hneg_len.symm ▸ he⟩),
         wVertG₂ ⟨idx / r, he⟩ ⟨idx % r, Nat.mod_lt _ hr_pos⟩) := by
      dsimp only [xwAndUwPairs]
      rw [List.getElem_append_right (by rw [hxw_len]; exact Nat.le_add_right _ _)]
      have hsub : L * r + idx - xwPairs.length = idx := by rw [hxw_len]; omega
      simpa [hsub] using hget_uw
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [SimpleGraph.comap_adj, eqv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        finCongr_apply]
      exact Or.inl (congrArg Prod.fst h1).symm
    · simp only [SimpleGraph.comap_adj, eqv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        finCongr_apply]
      exact Or.inr (congrArg Prod.snd h1).symm
    · simp only [SimpleGraph.comap_adj, eqv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        finCongr_apply]
      exact Or.inl (congrArg Prod.fst h2).symm
    · simp only [SimpleGraph.comap_adj, eqv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        finCongr_apply]
      exact Or.inr (congrArg Prod.snd h2).symm

theorem toMonotoneDeclaredCNF_preserves_straightLinePlanar (r : ℕ) {φ : DeclaredCNF}
    (hpl : IsStraightLinePlanarCNF φ) :
    IsStraightLinePlanarCNF (toMonotoneDeclaredCNF r φ) := by
  have hwf := hpl.1
  have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hwf
  refine ⟨(toMonotoneDeclaredCNF_isPositive r φ).1, ?_⟩
  have hclean := cleanDeclaredCNF_isStraightLinePlanar hpl
  let Cs := normCNF φ.numVars φ.formula
  let n := φ.numVars
  let m := Cs.length
  let negs := negOccs Cs
  let L := negs.length
  have hψ_eq : cleanDeclaredCNF φ = ⟨n, Cs⟩ := cleanDeclaredCNF_of_wellFormed hwft
  have hG₀ : HasStraightLineDrawing (incidenceSimpleGraph ⟨n, Cs⟩) := by
    have h2 := hclean.2; rwa [hψ_eq] at h2
  have hneg_cl : ∀ e : Fin L, (negs[e.1]).1 < m := fun e ↦
    ((mem_negOccs_iff Cs negs[e.1]).mp (List.getElem_mem e.2)).1
  have hneg_mem : ∀ e : Fin L, ((negs[e.1]).2, false) ∈ Cs[(negs[e.1]).1]'(hneg_cl e) := fun e ↦
    ((mem_negOccs_iff Cs negs[e.1]).mp (List.getElem_mem e.2)).2
  have hneg_var : ∀ e : Fin L, (negs[e.1]).2 < n := fun e ↦
    Finset.mem_range.mp (vars_normCNF_subset n φ.formula
      (List.mem_toFinset.mpr (CNF.mem_vars.mpr
        ⟨_, List.getElem_mem (hneg_cl e), false, hneg_mem e⟩)))
  obtain ⟨G, hG, hadj_main, hadj_neg, hadj_xu, hadj_w⟩ :=
    exists_monoTargetGraph_planar (r := r) (incidenceSimpleGraph ⟨n, Cs⟩) hG₀
      (fun e ↦ ⟨(negs[e.1]).2, hneg_var e⟩) (fun e ↦ ⟨(negs[e.1]).1, hneg_cl e⟩)
      (fun e ↦ List.mem_map.mpr ⟨_, hneg_mem e, rfl⟩)
  let φ' := toMonotoneDeclaredCNF r φ
  let mainClauses : CNF ℕ :=
    (List.range m).map fun j ↦ (Cs.getD j []).map fun l ↦
      if l.2 then (l.1, true) else (n + negs.idxOf (j, l.1) * (r + 1), true)
  let xuClauses : CNF ℕ :=
    (List.range L).map fun e ↦ [((negs.getD e (0, 0)).2, true), (n + e * (r + 1), true)]
  let xwClauses : CNF ℕ :=
    (List.range L).flatMap fun e ↦ (List.range r).map fun t ↦
      [((negs.getD e (0, 0)).2, true), (n + e * (r + 1) + 1 + t, true)]
  let uwClauses : CNF ℕ :=
    (List.range L).flatMap fun e ↦ (List.range r).map fun t ↦
      [(n + e * (r + 1), true), (n + e * (r + 1) + 1 + t, true)]
  have hφ'_N : φ'.numVars = n + L * (r + 1) := toMonotoneDeclaredCNF_numVars_of_wellFormed r hwf
  have hφ'_F : φ'.formula = mainClauses ++ (xuClauses ++ (xwClauses ++ uwClauses)) :=
    toMonotoneDeclaredCNF_formula_of_wellFormed r hwf
  have hlen_main : mainClauses.length = m := by simp [mainClauses]
  have hlen_xu : xuClauses.length = L := by simp [xuClauses]
  have hlen_xw : xwClauses.length = L * r := by
    simp [xwClauses, List.length_flatMap, List.map_const']
  have hlen_uw : uwClauses.length = L * r := by
    simp [uwClauses, List.length_flatMap, List.map_const']
  have hφ'_F_len : φ'.formula.length = m + L + L * r + L * r := by
    rw [hφ'_F, List.length_append, List.length_append, List.length_append, hlen_main, hlen_xu,
      hlen_xw, hlen_uw]; omega
  let emb := monoEmbOf n m L r φ'.numVars φ'.formula.length hφ'_N hφ'_F_len
  refine (isStraightLinePlanar_comap_injective hG
    (monoEmbOf_injective n m L r φ'.numVars φ'.formula.length hφ'_N hφ'_F_len)).mono
    fun a b hab ↦ ?_
  have hcheck : ∀ (z : Fin φ'.numVars) (c : Fin φ'.formula.length),
      z.1 ∈ clauseVars (φ'.formula[c.1]) → G.Adj (emb (Sum.inl z)) (emb (Sum.inr c)) := by
    intro z c hmem
    by_cases hc_m : c.1 < m
    · have hcl_eq : φ'.formula[c.1] = mainClauses[c.1]'(hlen_main ▸ hc_m) := by
        have hget : (mainClauses ++ (xuClauses ++ (xwClauses ++ uwClauses)))[c.1]? =
            some (mainClauses[c.1]'(hlen_main ▸ hc_m)) := by
          rw [List.getElem?_append_left (hlen_main ▸ hc_m), List.getElem?_eq_getElem]
        exact Option.some.inj ((List.getElem?_eq_getElem c.2).symm.trans
          ((congrArg (fun l : CNF ℕ ↦ l[c.1]?) hφ'_F).trans hget))
      rw [hcl_eq] at hmem
      simp only [mainClauses, List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ hc_m, clauseVars_eq_map, List.mem_map] at hmem
      obtain ⟨l', ⟨l, hl, hl'_eq⟩, hz_eq⟩ := hmem
      have he2 : emb (Sum.inr c) = Sum.inl (Sum.inl (Sum.inl (Sum.inr ⟨c.1, hc_m⟩))) := by
        dsimp only [emb, monoEmbOf]; rw [dite_eq_left hc_m]
      rw [he2]
      by_cases hl2 : l.2 = true
      · simp only [hl2, ↓reduceIte] at hl'_eq
        have hz_val : z.1 = l.1 := by rw [← hz_eq, ← hl'_eq]
        have hlv : l.1 < n := Finset.mem_range.mp (vars_normCNF_subset n φ.formula
          (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, List.getElem_mem hc_m, l.2, hl⟩)))
        have hzn : z.1 < n := hz_val ▸ hlv
        have he1 : emb (Sum.inl z) = Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨z.1, hzn⟩))) := by
          dsimp only [emb, monoEmbOf]; rw [dite_eq_left hzn]
        rw [he1]; exact hadj_main ⟨z.1, hzn⟩ ⟨c.1, hc_m⟩ (List.mem_map.mpr ⟨l, hl, hz_val.symm⟩)
      · have hlf : l.2 = false := Bool.eq_false_iff.mpr hl2
        simp only [hlf, Bool.false_eq_true, ↓reduceIte] at hl'_eq
        set eIdx := negs.idxOf (c.1, l.1)
        have hmem_neg : (c.1, l.1) ∈ negs := (mem_negOccs_iff Cs (c.1, l.1)).mpr ⟨hc_m, hlf ▸ hl⟩
        have heIdx : eIdx < L := List.idxOf_lt_length_of_mem hmem_neg
        have hnegs_e : negs[eIdx] = (c.1, l.1) := List.getElem_idxOf heIdx
        have hz_val : z.1 = n + eIdx * (r + 1) := by rw [← hz_eq, ← hl'_eq]
        have hnot : ¬ (z.1 < n) := by rw [hz_val]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
        have hsub : z.1 - n = eIdx * (r + 1) := by rw [hz_val]; exact Nat.add_sub_cancel_left _ _
        have hdiv : (z.1 - n) / (r + 1) = eIdx := by
          rw [hsub, Nat.mul_div_cancel _ (Nat.succ_pos r)]
        have hmod : (z.1 - n) % (r + 1) = 0 := by simp [hsub]
        have he1 : emb (Sum.inl z) = Sum.inl (Sum.inl (Sum.inr ⟨eIdx, heIdx⟩)) := by
          dsimp only [emb, monoEmbOf]; rw [dite_eq_right hnot, dite_eq_left hmod]
          congr 3; exact Fin.ext hdiv
        rw [he1]
        have hc_eq : (⟨c.1, hc_m⟩ : Fin m) = ⟨(negs[eIdx]).1, hneg_cl ⟨eIdx, heIdx⟩⟩ :=
          Fin.ext (congrArg Prod.fst hnegs_e).symm
        rw [hc_eq]; exact hadj_neg ⟨eIdx, heIdx⟩
    · by_cases hc_xu : c.1 < m + L
      · set e0 := c.1 - m
        have he0 : e0 < L := by omega
        have hcl_eq : φ'.formula[c.1] = xuClauses[e0]'(hlen_xu ▸ he0) := by
          have hget : (mainClauses ++ (xuClauses ++ (xwClauses ++ uwClauses)))[c.1]? =
              some (xuClauses[e0]'(hlen_xu ▸ he0)) := by
            rw [List.getElem?_append_right (by rw [hlen_main]; omega),
              List.getElem?_append_left (by rw [hlen_main, hlen_xu]; omega),
              List.getElem?_eq_getElem (by rw [hlen_main, hlen_xu]; omega)]
            exact congrArg some (getElem_congr_idx xuClauses _ _ (by rw [hlen_main]))
          exact Option.some.inj ((List.getElem?_eq_getElem c.2).symm.trans
            ((congrArg (fun l : CNF ℕ ↦ l[c.1]?) hφ'_F).trans hget))
        rw [hcl_eq] at hmem
        simp only [xuClauses, List.getElem_map, List.getElem_range,
          List.getD_eq_getElem _ _ he0, clauseVars_cons, clauseVars_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hmem
        have he2 : emb (Sum.inr c) = Sum.inl (Sum.inr ⟨e0, by omega⟩) := by
          dsimp only [emb, monoEmbOf]; rw [dite_eq_right hc_m, dite_eq_left hc_xu]
        rw [he2]
        rcases hmem with hz_x | hz_u
        · have hzn : z.1 < n := hz_x ▸ hneg_var ⟨e0, he0⟩
          have he1 : emb (Sum.inl z) = Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨z.1, hzn⟩))) := by
            dsimp only [emb, monoEmbOf]; rw [dite_eq_left hzn]
          rw [he1]
          have hx_eq : (⟨z.1, hzn⟩ : Fin n) = ⟨(negs[e0]).2, hneg_var ⟨e0, he0⟩⟩ := Fin.ext hz_x
          rw [hx_eq]; exact (hadj_xu ⟨e0, he0⟩).1
        · have hnot : ¬ (z.1 < n) := by rw [hz_u]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
          have hsub : z.1 - n = e0 * (r + 1) := by rw [hz_u]; exact Nat.add_sub_cancel_left _ _
          have hdiv : (z.1 - n) / (r + 1) = e0 := by
            rw [hsub, Nat.mul_div_cancel _ (Nat.succ_pos r)]
          have hmod : (z.1 - n) % (r + 1) = 0 := by simp [hsub]
          have he1 : emb (Sum.inl z) = Sum.inl (Sum.inl (Sum.inr ⟨e0, he0⟩)) := by
            dsimp only [emb, monoEmbOf]; rw [dite_eq_right hnot, dite_eq_left hmod]
            congr 3; exact Fin.ext hdiv
          rw [he1]; exact (hadj_xu ⟨e0, he0⟩).2
      · by_cases hc_xw : c.1 < m + L + L * r
        · set idx := c.1 - (m + L)
          have hidx : idx < L * r := by omega
          have hr_pos : 0 < r := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hidx
          have he0 : idx / r < L := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)
          have ht0 : idx % r < r := Nat.mod_lt _ hr_pos
          have hcl_eq : φ'.formula[c.1] = xwClauses[idx]'(hlen_xw ▸ hidx) := by
            have hget : (mainClauses ++ (xuClauses ++ (xwClauses ++ uwClauses)))[c.1]? =
                some (xwClauses[idx]'(hlen_xw ▸ hidx)) := by
              rw [List.getElem?_append_right (by rw [hlen_main]; omega),
                List.getElem?_append_right (by rw [hlen_main, hlen_xu]; omega),
                List.getElem?_append_left (by rw [hlen_main, hlen_xu, hlen_xw]; omega),
                List.getElem?_eq_getElem (by rw [hlen_main, hlen_xu, hlen_xw]; omega)]
              exact congrArg some (getElem_congr_idx xwClauses _ _
                (by rw [hlen_main, hlen_xu]; omega))
            exact Option.some.inj ((List.getElem?_eq_getElem c.2).symm.trans
              ((congrArg (fun l : CNF ℕ ↦ l[c.1]?) hφ'_F).trans hget))
          have hget_xw_cl : xwClauses[idx]'(hlen_xw ▸ hidx) =
              [((negs.getD (idx / r) (0, 0)).2, true),
               (n + (idx / r) * (r + 1) + 1 + (idx % r), true)] :=
            getElem_flatMap_range_range L r _ idx hidx
          rw [hcl_eq, hget_xw_cl, List.getD_eq_getElem _ _ he0] at hmem
          simp only [clauseVars_cons, clauseVars_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          have he2 : emb (Sum.inr c) = Sum.inr ⟨idx, by omega⟩ := by
            dsimp only [emb, monoEmbOf]; rw [dite_eq_right hc_m, dite_eq_right hc_xu]
          rw [he2]
          rcases hmem with hz_x | hz_w
          · have hzn : z.1 < n := hz_x ▸ hneg_var ⟨idx / r, he0⟩
            have he1 : emb (Sum.inl z) = Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨z.1, hzn⟩))) := by
              dsimp only [emb, monoEmbOf]; rw [dite_eq_left hzn]
            rw [he1]
            have hx_eq : (⟨z.1, hzn⟩ : Fin n) = ⟨(negs[idx / r]).2, hneg_var ⟨idx / r, he0⟩⟩ :=
              Fin.ext hz_x
            rw [hx_eq]; exact (hadj_w idx hidx hr_pos he0).1.1
          · have hrew : n + idx / r * (r + 1) + 1 + idx % r =
                n + ((1 + idx % r) + idx / r * (r + 1)) := by ac_rfl
            have hnot : ¬ (z.1 < n) := by
              rw [hz_w, hrew]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
            have hsub : z.1 - n = (1 + idx % r) + (idx / r) * (r + 1) := by
              rw [hz_w, hrew]; exact Nat.add_sub_cancel_left _ _
            have hlt_s : 1 + idx % r < r + 1 := by rw [add_comm]; exact Nat.succ_lt_succ ht0
            have hdiv : (z.1 - n) / (r + 1) = idx / r := by
              rw [hsub, Nat.add_mul_div_right _ _ (Nat.succ_pos r), Nat.div_eq_of_lt hlt_s,
                zero_add]
            have hmod : (z.1 - n) % (r + 1) = 1 + idx % r := by
              rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_s]
            have hmod_ne : (z.1 - n) % (r + 1) ≠ 0 := by
              rw [hmod, add_comm]; exact Nat.succ_ne_zero _
            have he1 : emb (Sum.inl z) = Sum.inl (Sum.inr ⟨L + ((idx / r) * r + (idx % r)),
                by have := Nat.mul_le_mul_right r he0; nlinarith [ht0]⟩) := by
              dsimp only [emb, monoEmbOf]; rw [dite_eq_right hnot, dite_eq_right hmod_ne]
              congr 2; ext; dsimp only; rw [hdiv, hmod, Nat.add_sub_cancel_left]
            rw [he1]; exact (hadj_w idx hidx hr_pos he0).1.2
        · set idx := c.1 - (m + L + L * r)
          have hidx : idx < L * r := by
            have hc_lt : (c : ℕ) < m + L + L * r + L * r := hφ'_F_len ▸ c.2; omega
          have hr_pos : 0 < r := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hidx
          have he0 : idx / r < L := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)
          have ht0 : idx % r < r := Nat.mod_lt _ hr_pos
          have hcl_eq : φ'.formula[c.1] = uwClauses[idx]'(hlen_uw ▸ hidx) := by
            have hget : (mainClauses ++ (xuClauses ++ (xwClauses ++ uwClauses)))[c.1]? =
                some (uwClauses[idx]'(hlen_uw ▸ hidx)) := by
              rw [List.getElem?_append_right (by rw [hlen_main]; omega),
                List.getElem?_append_right (by rw [hlen_main, hlen_xu]; omega),
                List.getElem?_append_right (by rw [hlen_main, hlen_xu, hlen_xw]; omega),
                List.getElem?_eq_getElem (by rw [hlen_main, hlen_xu, hlen_xw, hlen_uw]; omega)]
              exact congrArg some (getElem_congr_idx uwClauses _ _
                (by rw [hlen_main, hlen_xu, hlen_xw]; omega))
            exact Option.some.inj ((List.getElem?_eq_getElem c.2).symm.trans
              ((congrArg (fun l : CNF ℕ ↦ l[c.1]?) hφ'_F).trans hget))
          have hget_uw_cl : uwClauses[idx]'(hlen_uw ▸ hidx) =
              [(n + (idx / r) * (r + 1), true),
               (n + (idx / r) * (r + 1) + 1 + (idx % r), true)] :=
            getElem_flatMap_range_range L r _ idx hidx
          rw [hcl_eq, hget_uw_cl] at hmem
          simp only [clauseVars_cons, clauseVars_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          have he2 : emb (Sum.inr c) = Sum.inr ⟨L * r + idx, by omega⟩ := by
            dsimp only [emb, monoEmbOf]; rw [dite_eq_right hc_m, dite_eq_right hc_xu]
            congr 1; ext; dsimp only; omega
          rw [he2]
          rcases hmem with hz_u | hz_w
          · have hnot : ¬ (z.1 < n) := by rw [hz_u]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
            have hsub : z.1 - n = (idx / r) * (r + 1) := by
              rw [hz_u]; exact Nat.add_sub_cancel_left _ _
            have hdiv : (z.1 - n) / (r + 1) = idx / r := by
              rw [hsub, Nat.mul_div_cancel _ (Nat.succ_pos r)]
            have hmod : (z.1 - n) % (r + 1) = 0 := by simp [hsub]
            have he1 : emb (Sum.inl z) = Sum.inl (Sum.inl (Sum.inr ⟨idx / r, he0⟩)) := by
              dsimp only [emb, monoEmbOf]; rw [dite_eq_right hnot, dite_eq_left hmod]
              congr 3; exact Fin.ext hdiv
            rw [he1]; exact (hadj_w idx hidx hr_pos he0).2.1
          · have hrew : n + idx / r * (r + 1) + 1 + idx % r =
                n + ((1 + idx % r) + idx / r * (r + 1)) := by ac_rfl
            have hnot : ¬ (z.1 < n) := by
              rw [hz_w, hrew]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
            have hsub : z.1 - n = (1 + idx % r) + (idx / r) * (r + 1) := by
              rw [hz_w, hrew]; exact Nat.add_sub_cancel_left _ _
            have hlt_s : 1 + idx % r < r + 1 := by rw [add_comm]; exact Nat.succ_lt_succ ht0
            have hdiv : (z.1 - n) / (r + 1) = idx / r := by
              rw [hsub, Nat.add_mul_div_right _ _ (Nat.succ_pos r), Nat.div_eq_of_lt hlt_s,
                zero_add]
            have hmod : (z.1 - n) % (r + 1) = 1 + idx % r := by
              rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_s]
            have hmod_ne : (z.1 - n) % (r + 1) ≠ 0 := by
              rw [hmod, add_comm]; exact Nat.succ_ne_zero _
            have he1 : emb (Sum.inl z) = Sum.inl (Sum.inr ⟨L + ((idx / r) * r + (idx % r)),
                by have := Nat.mul_le_mul_right r he0; nlinarith [ht0]⟩) := by
              dsimp only [emb, monoEmbOf]; rw [dite_eq_right hnot, dite_eq_right hmod_ne]
              congr 2; ext; dsimp only; rw [hdiv, hmod, Nat.add_sub_cancel_left]
            rw [he1]; exact (hadj_w idx hidx hr_pos he0).2.2
  rcases a with z | c <;> rcases b with z' | c'
  · rw [incidenceSimpleGraph_adj_inl_inl] at hab; exact hab.elim
  · exact hcheck z c' hab
  · exact (hcheck z' c hab).symm
  · rw [incidenceSimpleGraph_adj_inr_inr] at hab; exact hab.elim

/-! ### 2. Lemma 5 (`sattomonosat`) and Theorem 3 (`sattomonosattheorem_part1/2`) -/

/-- **Lemma 5 (, `qpl_paper.tex:367–382`)**: for any `r ≥ 0` and
`φ : DeclaredCNF` with `n` variables, `m` clauses, and clause size bounded by `k ≥ 2`,
`φ' = toMonotoneDeclaredCNF r φ` is monotone (all literals positive), preserves `IsKSAT k` and
straight-line planarity, has `O(n + nmr)` variables and `O(m + nmr)` clauses, is computable in
`O(poly(n, m, r))` time, and satisfies `#_{2^r}(φ') = #_{2^r}(φ)`. -/
theorem sattomonosat :
    ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ toMonotoneDeclaredCNF p.2 p.1)
      (encPair encUnaryDeclaredCNF encUnary) encUnaryDeclaredCNF ∧
    ∀ (r : ℕ) (φ : DeclaredCNF),
      let φ' := toMonotoneDeclaredCNF r φ
      let n := φ.numVars
      let m := φ.formula.length
      IsPositiveCNF φ' ∧ IsMonotoneCNF φ' ∧
        (∀ k : ℕ, 2 ≤ k → IsKSAT k φ → IsKSAT k φ') ∧
        (IsStraightLinePlanarCNF φ → IsStraightLinePlanarCNF φ') ∧
        SharpModDeclaredSAT (2 ^ r) φ' = SharpModDeclaredSAT (2 ^ r) φ ∧
        φ'.numVars ≤ n + m * n * (r + 1) ∧
        φ'.formula.length ≤ m + m * n * (2 * r + 1) + 1 :=
  ⟨computableInPolyTime_toMonotoneDeclaredCNF, fun r φ ↦
    ⟨toMonotoneDeclaredCNF_isPositive r φ, toMonotoneDeclaredCNF_isMonotone r φ,
     fun _ hk hφ ↦ toMonotoneDeclaredCNF_isKSAT hk r hφ,
     toMonotoneDeclaredCNF_preserves_straightLinePlanar r,
     SharpModDeclaredSAT_toMonotoneDeclaredCNF r φ,
     (toMonotoneDeclaredCNF_bounds r φ).1, (toMonotoneDeclaredCNF_bounds r φ).2⟩⟩

/-- Domain of monotone `SAT` instances (`MON-SAT`). -/
@[expose]
def monotoneSATSet : Set DeclaredCNF :=
  {φ | IsMonotoneCNF φ}

/-- Domain of monotone `k-SAT` instances (`MON-kSAT`). -/
@[expose]
def monotoneKSATSet (k : ℕ) : Set DeclaredCNF :=
  {φ | IsMonotoneCNF φ ∧ IsKSAT k φ}

private lemma isKSAT_mono {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {φ : DeclaredCNF} (h : IsKSAT k₁ φ) :
    IsKSAT k₂ φ :=
  ⟨h.1, fun c hc ↦ (h.2 c hc).trans hle⟩

/-- **Theorem 3, Part 1 (, `qpl_paper.tex:388`)**: `#_{2^r} MON-kSAT`
and `#_{2^r} MON-SAT` are `#_{2^r} P`-complete for all `r ≥ 0` and `k ≥ 2`. -/
theorem sattomonosattheorem_part1 (r : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    SharpModPComplete (2 ^ r) (encRestricted (monotoneKSATSet k))
      (sharpModRestricted (2 ^ r) (monotoneKSATSet k)) ∧
    SharpModPComplete (2 ^ r) (encRestricted monotoneSATSet)
      (sharpModRestricted (2 ^ r) monotoneSATSet) := by
  refine ⟨?_, ?_⟩
  · cases r with
    | zero =>
      have hmem0 : (⟨0, []⟩ : DeclaredCNF) ∈ monotoneKSATSet k :=
        ⟨⟨fun _ hv ↦ by simp [CNF.vars] at hv, Or.inl fun _ hc ↦ (List.not_mem_nil hc).elim⟩,
         ⟨fun _ hv ↦ by simp [CNF.vars] at hv, fun _ hc ↦ (List.not_mem_nil hc).elim⟩⟩
      have hred : CountingTuringReducible encUnaryDeclaredCNF (encRestricted (monotoneKSATSet k))
          (SharpModDeclaredSAT 1) (sharpModRestricted 1 (monotoneKSATSet k)) :=
        countingTuringReducible_to_modRestricted (fun _ ↦ (⟨0, []⟩ : DeclaredCNF))
          (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ hmem0)
          (ComputableInPolyTime.const (encOut := encUnaryDeclaredCNF) ⟨0, []⟩)
          (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
          (fun _ ↦ by simp [SharpModDeclaredSAT_eq_mod, Nat.mod_one])
          (fun φ ↦ by simp [SharpModDeclaredSAT_eq_mod, Nat.mod_one])
      exact ⟨sharpModRestricted_mem_SharpModP 1 (monotoneKSATSet k),
        SharpModPHard.trans unaryDeclaredCNFDecoder (SharpModDeclaredSAT_sharpModPComplete 1).2
          hred⟩
    | succ r' =>
      have hM2 : 2 ≤ 2 ^ (r' + 1) := by
        have := Nat.one_le_two_pow (n := r')
        rw [pow_succ]; omega
      let rFn (φ : DeclaredCNF) : DeclaredCNF :=
        toMonotoneDeclaredCNF (r' + 1) (toTwoSATMod (2 ^ (r' + 1)) φ)
      have hr_pt : ComputableInPolyTime rFn encUnaryDeclaredCNF encUnaryDeclaredCNF := by
        have h1 := computableInPolyTime_toTwoSATMod (2 ^ (r' + 1))
        exact (computableInPolyTime_toMonotoneDeclaredCNF.comp
          (h1.prod (ComputableInPolyTime.const (encOut := encUnary) (r' + 1)))).of_enc_eq
          fun _ ↦ rfl
      have hbound : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (rFn φ).numVars + 1)
          encUnaryDeclaredCNF encUnary :=
        ComputableInPolyTime.unary_add' (computableInPolyTime_declaredNumVars.comp hr_pt)
          (ComputableInPolyTime.const 1)
      have hred : CountingTuringReducible encUnaryDeclaredCNF (encRestricted (monotoneKSATSet k))
          (SharpModDeclaredSAT (2 ^ (r' + 1)))
          (sharpModRestricted (2 ^ (r' + 1)) (monotoneKSATSet k)) :=
        countingTuringReducible_to_modRestricted rFn
          (fun φ ↦ (rFn φ).numVars + 1) (fun p ↦ p.2)
          (fun φ ↦ ⟨toMonotoneDeclaredCNF_isMonotone _ _,
            toMonotoneDeclaredCNF_isKSAT hk _ (isKSAT_mono hk (toTwoSATMod_spec hM2 φ).1)⟩)
          hr_pt hbound (ComputableInPolyTime.snd _ _)
          (fun _ ↦ (Nat.size_le_size (Nat.mod_le _ _)).trans (SharpDeclaredSAT_size_le _))
          (fun φ ↦ by
            dsimp only [rFn]
            rw [SharpModDeclaredSAT_toMonotoneDeclaredCNF, (toTwoSATMod_spec hM2 φ).2.2.2])
      exact ⟨sharpModRestricted_mem_SharpModP _ _,
        SharpModPHard.trans unaryDeclaredCNFDecoder
          (SharpModDeclaredSAT_sharpModPComplete _).2 hred⟩
  · let rFn (φ : DeclaredCNF) : DeclaredCNF := toMonotoneDeclaredCNF r φ
    have hr_pt : ComputableInPolyTime rFn encUnaryDeclaredCNF encUnaryDeclaredCNF :=
      (computableInPolyTime_toMonotoneDeclaredCNF.comp
        (ComputableInPolyTime.id'.prod
          (ComputableInPolyTime.const (encOut := encUnary) r))).of_enc_eq fun _ ↦ rfl
    have hbound : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (rFn φ).numVars + 1)
        encUnaryDeclaredCNF encUnary :=
      ComputableInPolyTime.unary_add' (computableInPolyTime_declaredNumVars.comp hr_pt)
        (ComputableInPolyTime.const 1)
    have hred : CountingTuringReducible encUnaryDeclaredCNF (encRestricted monotoneSATSet)
        (SharpModDeclaredSAT (2 ^ r)) (sharpModRestricted (2 ^ r) monotoneSATSet) :=
      countingTuringReducible_to_modRestricted rFn
        (fun φ ↦ (rFn φ).numVars + 1) (fun p ↦ p.2)
        (fun φ ↦ toMonotoneDeclaredCNF_isMonotone r φ)
        hr_pt hbound (ComputableInPolyTime.snd _ _)
        (fun _ ↦ (Nat.size_le_size (Nat.mod_le _ _)).trans (SharpDeclaredSAT_size_le _))
        (fun φ ↦ SharpModDeclaredSAT_toMonotoneDeclaredCNF r φ)
    exact ⟨sharpModRestricted_mem_SharpModP _ _,
      SharpModPHard.trans unaryDeclaredCNFDecoder
        (SharpModDeclaredSAT_sharpModPComplete _).2 hred⟩

/-- Exact `#P` monotone compiler `φ ↦ toMonotoneDeclaredCNF (φ.numVars + 1) φ`
(`Theorem 3, Part 2`). -/
@[expose]
def toMonotoneExact (φ : DeclaredCNF) : DeclaredCNF :=
  toMonotoneDeclaredCNF (φ.numVars + 1) φ

@[fun_prop]
theorem computableInPolyTime_toMonotoneExact :
    ComputableInPolyTime toMonotoneExact encUnaryDeclaredCNF encUnaryDeclaredCNF := by
  have hr : ComputableInPolyTime (fun φ : DeclaredCNF ↦ φ.numVars + 1)
      encUnaryDeclaredCNF encUnary :=
    ComputableInPolyTime.unary_add' computableInPolyTime_declaredNumVars
      (ComputableInPolyTime.const 1)
  exact (computableInPolyTime_toMonotoneDeclaredCNF.comp
    (ComputableInPolyTime.id'.prod hr)).of_enc_eq fun _ ↦ rfl

theorem SharpDeclaredSAT_eq_mod_toMonotoneExact (φ : DeclaredCNF) :
    SharpDeclaredSAT (toMonotoneExact φ) % (2 ^ (φ.numVars + 1)) = SharpDeclaredSAT φ := by
  have hmod := SharpModDeclaredSAT_toMonotoneDeclaredCNF (φ.numVars + 1) φ
  simp only [SharpModDeclaredSAT_eq_mod] at hmod
  rw [toMonotoneExact, hmod]
  have hlt : SharpDeclaredSAT φ < 2 ^ (φ.numVars + 1) := by
    have hle := SharpDeclaredSAT_le_two_pow φ
    rw [pow_succ]; omega
  exact Nat.mod_eq_of_lt hlt

theorem computableInPolyTime_postModTwoPowSuccExp :
    ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ p.2 % (2 ^ (p.1.numVars + 1)))
      (encPair encUnaryDeclaredCNF encNat) encNat := by
  have hmod_rhs : ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ 2 ^ (p.1.numVars + 1))
      (encPair encUnaryDeclaredCNF encNat) encNat := by
    have hn1 : ComputableInPolyTime (fun p : DeclaredCNF × ℕ ↦ p.1.numVars + 1)
        (encPair encUnaryDeclaredCNF encNat) encUnary :=
      ComputableInPolyTime.unary_add'
        (computableInPolyTime_declaredNumVars.comp
          (ComputableInPolyTime.fst encUnaryDeclaredCNF encNat))
        (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.binary_two_pow.comp hn1
  exact ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd _ _) hmod_rhs

/-- **Theorem 3, Part 2 (, `qpl_paper.tex:389`)**: `#MON-kSAT` and
`#MON-SAT` are `#P`-complete for all `k ≥ 2`. -/
theorem sattomonosattheorem_part2 {k : ℕ} (hk : 2 ≤ k) :
    CountingTuringComplete (encRestricted (monotoneKSATSet k))
      (sharpRestricted (monotoneKSATSet k)) ∧
    CountingTuringComplete (encRestricted monotoneSATSet)
      (sharpRestricted monotoneSATSet) := by
  refine ⟨?_, ?_⟩
  · let rFn (φ : DeclaredCNF) : DeclaredCNF := toMonotoneExact (toTwoSATExact φ)
    have hr_pt : ComputableInPolyTime rFn encUnaryDeclaredCNF encUnaryDeclaredCNF :=
      computableInPolyTime_toMonotoneExact.comp computableInPolyTime_toTwoSATExact
    have hbound : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (rFn φ).numVars + 1)
        encUnaryDeclaredCNF encUnary :=
      ComputableInPolyTime.unary_add' (computableInPolyTime_declaredNumVars.comp hr_pt)
        (ComputableInPolyTime.const 1)
    have hpost1 : ComputableInPolyTime
        (fun p : DeclaredCNF × ℕ ↦
          (p.2 % (2 ^ ((toTwoSATExact p.1).numVars + 1))) % (2 ^ p.1.numVars + 1))
        (encPair encUnaryDeclaredCNF encNat) encNat := by
      have hinter := computableInPolyTime_postModTwoPowSuccExp.comp
        ((computableInPolyTime_toTwoSATExact.comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))
      exact computableInPolyTime_postModTwoPowSucc.comp
        ((ComputableInPolyTime.fst _ _).prod hinter)
    have hred : CountingTuringReducible encUnaryDeclaredCNF (encRestricted (monotoneKSATSet k))
        SharpDeclaredSAT (sharpRestricted (monotoneKSATSet k)) :=
      countingTuringReducible_to_restricted rFn
        (fun φ ↦ (rFn φ).numVars + 1)
        (fun p ↦ (p.2 % (2 ^ ((toTwoSATExact p.1).numVars + 1))) % (2 ^ p.1.numVars + 1))
        (fun φ ↦ ⟨toMonotoneDeclaredCNF_isMonotone _ _,
          toMonotoneDeclaredCNF_isKSAT hk _ (toTwoSATPowSucc_isKSAT hk _ _)⟩)
        hr_pt hbound hpost1
        (fun _ ↦ SharpDeclaredSAT_size_le _)
        (fun φ ↦ by
          dsimp only [rFn]
          rw [SharpDeclaredSAT_eq_mod_toMonotoneExact, SharpDeclaredSAT_eq_mod_toTwoSATExact])
    rw [← SharpModPComplete_zero_iff]
    exact ⟨by rw [SharpModP_zero]; exact sharpRestricted_mem_SharpP _,
      SharpModPHard.trans unaryDeclaredCNFDecoder
        ((SharpModPComplete_zero_iff.mpr SharpDeclaredSAT_countingTuringComplete).2) hred⟩
  · have hbound : ComputableInPolyTime (fun φ : DeclaredCNF ↦ (toMonotoneExact φ).numVars + 1)
        encUnaryDeclaredCNF encUnary :=
      ComputableInPolyTime.unary_add'
        (computableInPolyTime_declaredNumVars.comp computableInPolyTime_toMonotoneExact)
        (ComputableInPolyTime.const 1)
    have hred : CountingTuringReducible encUnaryDeclaredCNF (encRestricted monotoneSATSet)
        SharpDeclaredSAT (sharpRestricted monotoneSATSet) :=
      countingTuringReducible_to_restricted toMonotoneExact
        (fun φ ↦ (toMonotoneExact φ).numVars + 1)
        (fun p ↦ p.2 % (2 ^ (p.1.numVars + 1)))
        (fun φ ↦ toMonotoneDeclaredCNF_isMonotone _ φ)
        computableInPolyTime_toMonotoneExact hbound computableInPolyTime_postModTwoPowSuccExp
        (fun _ ↦ SharpDeclaredSAT_size_le _)
        (fun φ ↦ SharpDeclaredSAT_eq_mod_toMonotoneExact φ)
    rw [← SharpModPComplete_zero_iff]
    exact ⟨by rw [SharpModP_zero]; exact sharpRestricted_mem_SharpP _,
      SharpModPHard.trans unaryDeclaredCNFDecoder
        ((SharpModPComplete_zero_iff.mpr SharpDeclaredSAT_countingTuringComplete).2) hred⟩

/-- Non-degenerate joint witness in `MON-PL-2SAT` with positive model count modulo `2^{N+1}`. -/
def monotonePlanarTwoSATWitness : DeclaredCNF :=
  toMonotoneExact planarBipartiteTwoSATWitness

theorem monotonePlanarTwoSATWitness_spec :
    IsPositiveCNF monotonePlanarTwoSATWitness ∧
    IsMonotoneCNF monotonePlanarTwoSATWitness ∧
    IsPlanarCNF monotonePlanarTwoSATWitness ∧
    IsKSAT 2 monotonePlanarTwoSATWitness ∧
    (SharpDeclaredSAT monotonePlanarTwoSATWitness %
      (2 ^ (planarBipartiteTwoSATWitness.numVars + 1))) %
      (2 ^ planarThreeSATWitness.numVars + 1) = 5 := by
  have hsl0 := toTwoSATPowSucc_preserves_straightLinePlanar planarThreeSATWitness.numVars
    planarThreeSATWitness_spec.2.1
  have hsl := toMonotoneDeclaredCNF_preserves_straightLinePlanar
    (planarBipartiteTwoSATWitness.numVars + 1) hsl0
  refine ⟨toMonotoneDeclaredCNF_isPositive _ _, toMonotoneDeclaredCNF_isMonotone _ _,
    ⟨hsl.1, hsl.2.isTopologicallyPlanar⟩,
    toMonotoneDeclaredCNF_isKSAT le_rfl _ planarBipartiteTwoSATWitness_spec.2.2.1, ?_⟩
  rw [monotonePlanarTwoSATWitness, SharpDeclaredSAT_eq_mod_toMonotoneExact,
    planarBipartiteTwoSATWitness_spec.2.2.2]

end Papers.arxiv_2304_02524

end
