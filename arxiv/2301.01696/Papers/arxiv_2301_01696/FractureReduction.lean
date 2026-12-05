module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.FractureBasis
public import Papers.arxiv_2301_01696.GridMinorPoly

import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unified Fracture-Reduction Framework (`⊕cp-Hom` to `⊕Sub`)

This module packages the combinatorial and complexity-theoretic pipeline shared across Sections 3
and 4 of Goldberg and Roth (`arXiv:2301.01696`):

1. **Mod-2 Möbius characterization**: `fractureMobius_top_odd_iff` shows that
   `Odd (fractureMobius σ ⊤)` holds iff every vertex `v` of `Q` has `≤ 2` fracture blocks.
   Combining this with `fracture_lincomb_inversion_mod_two` and `colEmbCount_eq_sum_colHom` yields
   `odd_colHomCount_iff_sum_twoBlock_colEmb`: for any 2-block fracture `τ` of a graph `Q` without
   isolated vertices, `⊕ColHom(Q, G)` equals the XOR over all 2-block fractures `σ` of
   `⊕ColEmb(Q ♯ τ, G ×_Q (Q ♯ σ))`.
2. **Concrete linear-size fiber product** `concreteFiberProduct`: builds `G ×_Q (Q ♯ σ)` on at
   most `2 |V(G)|` vertices in polynomial time.
3. **Odd colour-class padding** `padOddColorClasses`: adds at most `|V(Q)|` isolated vertices so
   every colour class has odd size (needed for Section 4.3 forks) without changing `#ColEmb`.
4. **Edge-coloured host inclusion-exclusion** (`EdgeColHost`, `edgeColSubgraph`) and capped
   bitmask enumeration (`cappedPow2`, `filterByMask`).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Parity of the Fracture Möbius Function and 2-Block Inversion -/

section TwoBlockMobius

/-- `mobiusBlockWeight k = (-1)^{k-1} (k-1)!` (for `k ≥ 1`, `1` for `k = 0`) is odd iff `k ≤ 2`. -/
theorem mobiusBlockWeight_odd_iff {k : ℕ} : Odd (mobiusBlockWeight k) ↔ k ≤ 2 := by
  simp only [mobiusBlockWeight_def]
  match k with
  | 0 => simp [odd_one]
  | 1 => simp [odd_one]
  | 2 =>
    simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.add_one_sub_one, pow_one, Nat.factorial_one,
      Nat.cast_one, mul_one, Nat.reduceLeDiff, iff_true]
    exact ⟨-1, by norm_num⟩
  | n + 3 =>
    have hge : ¬(n + 3 ≤ 2) := by omega
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, hge, iff_false]
    have hdvd : 2 ∣ (n + 2).factorial := Nat.dvd_factorial (by omega) (by omega)
    rcases hdvd with ⟨m, hm⟩
    rw [Int.not_odd_iff_even]
    refine ⟨(-1 : ℤ) ^ (n + 2) * (m : ℤ), ?_⟩
    have hmZ : (((n + 2).factorial : ℕ) : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hm
    have hsub : n + 3 - 1 = n + 2 := by omega
    rw [hsub, hmZ]
    ring

private theorem int_prod_odd_iff {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [odd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Int.odd_mul, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact h1
      · exact h2 i hi'
    · intro h
      exact ⟨h a (Finset.mem_insert_self a s), fun i hi => h i (Finset.mem_insert_of_mem hi)⟩

/-- `fractureMobius σ ⊤` is odd if and only if every vertex partition `σ_v` has at most 2 blocks. -/
theorem fractureMobius_top_odd_iff {V : Type*} [Fintype V] {Q : SimpleGraph V} (σ : Fracture Q) :
    Odd (fractureMobius σ (Fracture.top Q)) ↔ ∀ v : V, σ.numBlocks v ≤ 2 := by
  classical
  rw [fractureMobius_top]
  have hprod : σ.mobiusTop = ∏ v : V, mobiusBlockWeight (σ.numBlocks v) := by
    simp only [Fracture.mobiusTop_def, mobiusBlockWeight_def]
  rw [hprod, int_prod_odd_iff]
  simp only [Finset.mem_univ, forall_true_left, mobiusBlockWeight_odd_iff]

/-- **2-block fracture mod-2 inversion**: if `Q` has no isolated vertices and `τ` is any 2-block
fracture of `Q`, then `⊕ColHom((Q, id) → G)` equals the parity of the sum over all 2-block
fractures `σ` of `⊕ColEmb((Q ♯ τ, c_τ) → G ×_Q (Q ♯ σ))`. -/
theorem odd_colHomCount_iff_sum_twoBlock_colEmb {V W : Type*} [Fintype V] [Finite W]
    {Q : SimpleGraph V} (hQ : NoIsolated Q) (G : QColouredGraph Q W)
    (τ : Fracture Q) (hτ : ∀ v : V, τ.numBlocks v ≤ 2) :
    Odd (colHomCount (QColouredGraph.id Q) G) ↔
      Odd (∑ σ : Fracture Q,
        if ∀ v : V, σ.numBlocks v ≤ 2 then
          colEmbCount (canonicalCol Q τ) (fiberProduct G (canonicalCol Q σ))
        else 0) := by
  classical
  let a : Fracture Q → ℤ := fun ρ => if τ ≤ ρ then fractureMobius τ ρ else 0
  have ha : Odd (a (Fracture.top Q)) := by
    simp only [a, Fracture.le_top, ↓reduceIte]
    exact (fractureMobius_top_odd_iff τ).mpr hτ
  have hinv := fracture_lincomb_inversion_mod_two G a (Fracture.top Q) ha
  rw [colHomCount_top hQ G] at hinv
  rw [hinv]
  have hL : ∀ σ : Fracture Q,
      (∑ ρ : Fracture Q,
        a ρ * (colHomCount (canonicalCol Q ρ) (fiberProduct G (canonicalCol Q σ)) : ℤ)) =
      (colEmbCount (canonicalCol Q τ) (fiberProduct G (canonicalCol Q σ)) : ℤ) := fun σ => by
    rw [colEmbCount_eq_sum_colHom τ (fiberProduct G (canonicalCol Q σ))]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [a]
    split_ifs <;> simp
  have hnat : ∀ n : ℕ, ((n : ZMod 2) = 1) ↔ Odd n := fun n => by
    have h1 : ((n : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) ↔ (2 : ℤ) ∣ (1 - (n : ℤ)) :=
      ZMod.intCast_eq_intCast_iff_dvd_sub (n : ℤ) 1 2
    simp only [Int.cast_natCast, Int.cast_one] at h1
    rw [h1]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨(-k).toNat, by omega⟩
    · rintro ⟨k, rfl⟩; exact ⟨-(k : ℤ), by omega⟩
  have hint : ∀ z : ℤ, ((z : ZMod 2) = 1) ↔ Odd z := fun z => by
    rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, ZMod.intCast_eq_intCast_iff_dvd_sub]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨-k, by omega⟩
    · rintro ⟨k, rfl⟩; exact ⟨-k, by omega⟩
  rw [← hint, ← hnat]
  refine Iff.of_eq (congrArg (· = (1 : ZMod 2)) ?_)
  push_cast
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hL σ]
  simp only [Fracture.le_top, true_and, fractureMobius_top_odd_iff, Int.odd_natCast]
  split_ifs with h2 hodd
  · exact ((hnat _).mpr hodd).symm
  · have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz (colEmbCount (canonicalCol Q τ) (fiberProduct G (canonicalCol Q σ)) : ZMod 2) with
      h0 | h1
    · exact h0.symm
    · exact absurd ((hnat _).mp h1) hodd
  · rfl

/-- Colour-preserving graph isomorphisms preserve `colEmbCount`. -/
theorem colEmbCount_congr {V W₁ W₂ T : Type*} {Q : SimpleGraph V}
    {A : QColouredGraph Q T} {G₁ : QColouredGraph Q W₁} {G₂ : QColouredGraph Q W₂}
    (e : G₁.graph ≃g G₂.graph) (hcol : ∀ w, G₂.col (e w) = G₁.col w) :
    colEmbCount A G₁ = colEmbCount A G₂ := by
  simp only [colEmbCount_def]
  refine Nat.card_congr
    { toFun := fun φ =>
        { toHom := e.toHom.comp φ.toHom
          injective := e.injective.comp φ.injective
          col_comp := fun t => (hcol (φ.toHom t)).trans (φ.col_comp t) }
      invFun := fun ψ =>
        { toHom := e.symm.toHom.comp ψ.toHom
          injective := e.symm.injective.comp ψ.injective
          col_comp := fun t => by
            have h1 := hcol (e.symm (ψ.toHom t))
            rw [e.apply_symm_apply] at h1
            exact h1.symm.trans (ψ.col_comp t) }
      left_inv := fun φ => ColEmb.ext (RelHom.ext fun t => e.symm_apply_apply _)
      right_inv := fun ψ => ColEmb.ext (RelHom.ext fun t => e.apply_symm_apply _) }

/-- Adding isolated vertices (carrying arbitrary `Q`-colours) to a `Q`-coloured graph `G` does not
change `#ColEmb(A → G)` whenever `A` has no isolated vertices. -/
theorem colEmbCount_eq_of_restrict_nonIsolated {V W₁ W₂ T : Type*} {Q : SimpleGraph V}
    {A : QColouredGraph Q T} (hA : NoIsolated A.graph)
    {G₁ : QColouredGraph Q W₁} {G₂ : QColouredGraph Q W₂}
    (f : W₁ ↪ W₂)
    (hadj : ∀ u v : W₁, G₂.graph.Adj (f u) (f v) ↔ G₁.graph.Adj u v)
    (hcol : ∀ u : W₁, G₂.col (f u) = G₁.col u)
    (hiso : ∀ w : W₂, (∀ u : W₁, f u ≠ w) → ∀ w' : W₂, ¬G₂.graph.Adj w w') :
    colEmbCount A G₁ = colEmbCount A G₂ := by
  classical
  simp only [colEmbCount_def]
  have hmem : ∀ (ψ : ColEmb A G₂) (t : T), ∃ u : W₁, f u = ψ.toHom t := by
    intro ψ t
    by_contra hnone
    push Not at hnone
    obtain ⟨t', ht'⟩ := hA t
    exact hiso (ψ.toHom t) hnone (ψ.toHom t') (ψ.toHom.map_rel ht')
  refine Nat.card_congr
    { toFun := fun φ =>
        { toHom :=
            { toFun := fun t => f (φ.toHom t)
              map_rel' := fun h => (hadj _ _).mpr (φ.toHom.map_rel h) }
          injective := f.injective.comp φ.injective
          col_comp := fun t => (hcol (φ.toHom t)).trans (φ.col_comp t) }
      invFun := fun ψ =>
        { toHom :=
            { toFun := fun t => (hmem ψ t).choose
              map_rel' := fun {t₁ t₂} h => by
                rw [← hadj, (hmem ψ t₁).choose_spec, (hmem ψ t₂).choose_spec]
                exact ψ.toHom.map_rel h }
          injective := fun t₁ t₂ heq => by
            change (hmem ψ t₁).choose = (hmem ψ t₂).choose at heq
            apply ψ.injective
            rw [← (hmem ψ t₁).choose_spec, ← (hmem ψ t₂).choose_spec, heq]
          col_comp := fun t => by
            change G₁.col (hmem ψ t).choose = A.col t
            rw [← hcol, (hmem ψ t).choose_spec]
            exact ψ.col_comp t }
      left_inv := fun φ => ColEmb.ext (RelHom.ext fun t => by
        apply f.injective
        exact (hmem _ t).choose_spec)
      right_inv := fun ψ => ColEmb.ext (RelHom.ext fun t => (hmem ψ t).choose_spec) }

end TwoBlockMobius

/-! ### 2. Capped Power-of-2 & Bitmask Subset Enumeration (Poly-Time) -/

section CappedBitmasks

/-- `min pad (2 ^ L)` computed in `O(L)` unary steps so intermediate values never exceed `pad`. -/
@[expose]
def cappedPow2 (L pad : ℕ) : ℕ :=
  (List.range L).foldl (fun acc _ => min pad (acc + acc)) (min pad 1)

theorem cappedPow2_le (L pad : ℕ) : cappedPow2 L pad ≤ pad := by
  unfold cappedPow2
  have hgen : ∀ (xs : List ℕ) (acc : ℕ), acc ≤ pad →
      (xs.foldl (fun a _ => min pad (a + a)) acc) ≤ pad := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons _ xs ih => intro acc _; exact ih _ (Nat.min_le_left _ _)
  exact hgen (List.range L) (min pad 1) (Nat.min_le_left _ _)

theorem cappedPow2_eq_pow {L pad : ℕ} (h : 2 ^ L ≤ pad) : cappedPow2 L pad = 2 ^ L := by
  unfold cappedPow2
  have hgen : ∀ k, 2 ^ k ≤ pad →
      (List.range k).foldl (fun a _ => min pad (a + a)) (min pad 1) = 2 ^ k := by
    intro k
    induction k with
    | zero =>
      intro h0
      simp only [List.range_zero, List.foldl_nil, pow_zero]
      exact Nat.min_eq_right h0
    | succ k ih =>
      intro hk
      have hkle : 2 ^ k ≤ pad := le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)) hk
      rw [List.range_succ, List.foldl_append, ih hkle, List.foldl_cons, List.foldl_nil]
      have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
      rw [h2]
      exact Nat.min_eq_right hk
  exact hgen L h

/-- Extract the subset of `l` selected by bitmask `mask : ℕ` (bit `i` selects element `i`). -/
@[expose]
def filterByMask {α : Type*} (l : List α) (mask : ℕ) : List α :=
  (l.foldl (fun p a => (p.1 / 2, if p.1 % 2 = 1 then p.2 ++ [a] else p.2)) (mask, [])).2

private theorem filterByMask_foldl_eq {α : Type*} (l : List α) (mask : ℕ) (acc : List α) :
    (l.foldl (fun p a => (p.1 / 2, if p.1 % 2 = 1 then p.2 ++ [a] else p.2)) (mask, acc)).2 =
      acc ++ ((List.range l.length).filterMap fun i =>
        if (mask / 2 ^ i) % 2 = 1 then l[i]? else none) := by
  induction l generalizing mask acc with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    have htail :
        ((List.range xs.length).filterMap
          ((fun i => if (mask / 2 ^ i) % 2 = 1 then (a :: xs)[i]? else none) ∘ Nat.succ)) =
        ((List.range xs.length).filterMap fun i =>
          if (mask / 2 / 2 ^ i) % 2 = 1 then xs[i]? else none) := by
      congr 1; funext i
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ i = 2 ^ (i + 1) by ring, List.getElem?_cons_succ]
    rw [htail]
    by_cases hbit : mask % 2 = 1 <;>
      simp [hbit, List.append_assoc]

theorem mem_filterByMask_iff {α : Type*} {l : List α} (_hnd : l.Nodup) {mask : ℕ} {a : α} :
    a ∈ filterByMask l mask ↔
      ∃ i, ∃ hi : i < l.length, l[i] = a ∧ (mask / 2 ^ i) % 2 = 1 := by
  unfold filterByMask
  rw [filterByMask_foldl_eq, List.nil_append, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, hsome⟩
    rw [List.mem_range] at hi
    by_cases hbit : (mask / 2 ^ i) % 2 = 1
    · simp only [hbit, ↓reduceIte, List.getElem?_eq_getElem hi, Option.some.injEq] at hsome
      exact ⟨i, hi, hsome, hbit⟩
    · simp [hbit] at hsome
  · rintro ⟨i, hi, rfl, hbit⟩
    exact ⟨i, List.mem_range.mpr hi, by simp [hbit, List.getElem?_eq_getElem hi]⟩

theorem filterByMask_nodup {α : Type*} {l : List α} (hnd : l.Nodup) (mask : ℕ) :
    (filterByMask l mask).Nodup := by
  unfold filterByMask
  rw [filterByMask_foldl_eq, List.nil_append]
  have hsub : ((List.range l.length).filterMap fun i =>
      if (mask / 2 ^ i) % 2 = 1 then l[i]? else none).Sublist l := by
    have hgen : ∀ (xs : List α) (m : ℕ),
        ((List.range xs.length).filterMap fun i =>
          if (m / 2 ^ i) % 2 = 1 then xs[i]? else none).Sublist xs := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons x xs ih =>
        intro m
        rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
        have htail :
            ((List.range xs.length).filterMap
              ((fun i => if (m / 2 ^ i) % 2 = 1 then (x :: xs)[i]? else none) ∘ Nat.succ)) =
            ((List.range xs.length).filterMap fun i =>
              if (m / 2 / 2 ^ i) % 2 = 1 then xs[i]? else none) := by
          congr 1; funext i
          simp only [Function.comp_apply, Nat.succ_eq_add_one]
          rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ i = 2 ^ (i + 1) by ring,
            List.getElem?_cons_succ]
        rw [htail]
        by_cases hbit : m % 2 = 1
        · simp only [pow_zero, Nat.div_one, List.getElem?_cons_zero, hbit, ↓reduceIte]
          exact (ih (m / 2)).cons_cons x
        · simp only [pow_zero, Nat.div_one, hbit, ↓reduceIte]
          exact (ih (m / 2)).cons x
    exact hgen l mask
  exact hsub.nodup hnd

theorem filterByMask_subset {α : Type*} (l : List α) (mask : ℕ) {a : α}
    (ha : a ∈ filterByMask l mask) : a ∈ l := by
  unfold filterByMask at ha
  rw [filterByMask_foldl_eq, List.nil_append, List.mem_filterMap] at ha
  rcases ha with ⟨i, hi, hsome⟩
  rw [List.mem_range] at hi
  by_cases hbit : (mask / 2 ^ i) % 2 = 1
  · simp only [hbit, ↓reduceIte, List.getElem?_eq_getElem hi, Option.some.injEq] at hsome
    rw [← hsome]
    exact List.getElem_mem hi
  · simp [hbit] at hsome

/-- Equivalence between `Fin (2 ^ n)` and `Fin n → Bool` via binary digits. -/
@[expose]
def maskToBoolFun (n : ℕ) (m : Fin (2 ^ n)) : Fin n → Bool :=
  fun i => decide ((m.1 / 2 ^ i.1) % 2 = 1)

theorem maskToBoolFun_def (n : ℕ) (m : Fin (2 ^ n)) :
    maskToBoolFun n m = (fun i => decide ((m.1 / 2 ^ i.1) % 2 = 1)) := rfl

theorem maskToBoolFun_bijective (n : ℕ) : Function.Bijective (maskToBoolFun n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro m₁ m₂ heq
  apply Fin.ext
  have hbit : ∀ k, ∀ a b : ℕ, a < 2 ^ k → b < 2 ^ k →
      (∀ i < k, (a / 2 ^ i) % 2 = (b / 2 ^ i) % 2) → a = b := by
    intro k
    induction k with
    | zero => intro a b ha hb _; omega
    | succ k ih =>
      intro a b ha hb hall
      have h0 : a % 2 = b % 2 := by
        have := hall 0 (Nat.zero_lt_succ k)
        simpa using this
      have hdiv : a / 2 = b / 2 := by
        apply ih (a / 2) (b / 2)
        · have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        · have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        · intro i hi
          have hstep := hall (i + 1) (Nat.succ_lt_succ hi)
          rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
            show 2 * 2 ^ i = 2 ^ (i + 1) by ring]
          exact hstep
      omega
  refine hbit n m₁.1 m₂.1 m₁.2 m₂.2 fun i hi => ?_
  have hdec := congrFun heq ⟨i, hi⟩
  simp only [maskToBoolFun, decide_eq_decide] at hdec
  omega

private theorem length_encUnary (n : ℕ) : (encUnary n).length = n := List.length_replicate

/-- Unary `min` is polynomial-time. -/
private theorem computableInPolyTime_unary_min :
    ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2) (encPair encUnary encUnary) encUnary := by
  have hlt := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encUnary))
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encUnary encUnary))
  have hite : ComputableInPolyTime
      (fun p : ℕ × ℕ => if decide (p.1 < p.2) = true then p.1 else p.2)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.ite hlt
      (ComputableInPolyTime.fst encUnary encUnary)
      (ComputableInPolyTime.snd encUnary encUnary)
  have heq : (fun p : ℕ × ℕ => min p.1 p.2) =
      fun p => if decide (p.1 < p.2) = true then p.1 else p.2 := by
    funext p; by_cases h : p.1 < p.2 <;> simp [h, Nat.min_def] <;> omega
  rw [heq]; exact hite

/-- Unary `n / 2` and `n % 2` are polynomial-time. -/
private theorem computableInPolyTime_unary_div2_mod2 :
    ComputableInPolyTime (fun n : ℕ => (n / 2, n % 2)) encUnary (encPair encUnary encUnary) := by
  let encP := encPair encUnary encUnary
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => if q.1.2 = 0 then (q.1.1, 1) else (q.1.1 + 1, 0))
      (encPair encP encUnary) encP := by
    have hq1 := ComputableInPolyTime.fst encP encUnary
    have ha := (ComputableInPolyTime.fst encUnary encUnary).comp hq1
    have hb := (ComputableInPolyTime.snd encUnary encUnary).comp hq1
    have hcond := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_to_binary.comp hb) (ComputableInPolyTime.const 0)
    have hite : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => if decide (q.1.2 = 0) = true then (q.1.1, 1) else (q.1.1 + 1, 0))
        (encPair encP encUnary) encP :=
      ComputableInPolyTime.ite hcond
        (ha.prod (ComputableInPolyTime.const 1))
        ((ComputableInPolyTime.unary_add' ha (ComputableInPolyTime.const 1)).prod
          (ComputableInPolyTime.const 0))
    have heq : (fun q : (ℕ × ℕ) × ℕ => if q.1.2 = 0 then (q.1.1, 1) else (q.1.1 + 1, 0)) =
        fun q => if decide (q.1.2 = 0) = true then (q.1.1, 1) else (q.1.1 + 1, 0) := by
      funext q; simp
    rw [heq]; exact hite
  have hfold : ComputableInPolyTime
      (fun n : ℕ => (List.range n).foldl (fun p _ => if p.2 = 0 then (p.1, 1) else (p.1 + 1, 0))
        (0, 0)) encUnary encP := by
    refine ComputableInPolyTime.foldl' (encA := encUnary) (encL := encList encUnary) (encB := encP)
      (list := List.range) (init := fun _ => (0, 0))
      ComputableInPolyTime.range (ComputableInPolyTime.const (0, 0)) hstep
      (B := fun n => 2 * n + 4)
      (PolyBounded.of_forall_le 4 1 fun n => by
        simp only [pow_one, length_encUnary]; omega)
      fun n i _ => ?_
    have hval : ∀ k, (List.range k).foldl
        (fun p _ => if p.2 = 0 then (p.1, 1) else (p.1 + 1, 0)) (0, 0) = (k / 2, k % 2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
        split_ifs with h <;> exact Prod.ext (by omega) (by omega)
    have htake : (List.range n).take i = List.range (min i n) := by
      rw [List.take_range]
    rw [htake, hval]
    change (encPair encUnary encUnary (min i n / 2, min i n % 2)).length ≤ 2 * n + 4
    rw [length_encPair, length_encUnary, length_encUnary]
    omega
  have heq : (fun n : ℕ => (List.range n).foldl
      (fun p _ => if p.2 = 0 then (p.1, 1) else (p.1 + 1, 0)) (0, 0)) =
      fun n => (n / 2, n % 2) := by
    funext n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      split_ifs with h <;> exact Prod.ext (by omega) (by omega)
  rw [← heq]; exact hfold

theorem computableInPolyTime_cappedPow2 :
    ComputableInPolyTime (fun p : ℕ × ℕ => cappedPow2 p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  let encP := encPair encUnary encUnary
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2, min p.2 1)) encP encP :=
    (ComputableInPolyTime.snd encUnary encUnary).prod
      (computableInPolyTime_unary_min.comp
        ((ComputableInPolyTime.snd encUnary encUnary).prod (ComputableInPolyTime.const 1)))
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => (q.1.1, min q.1.1 (q.1.2 + q.1.2)))
      (encPair encP encUnary) encP := by
    have hq1 := ComputableInPolyTime.fst encP encUnary
    have hpad := (ComputableInPolyTime.fst encUnary encUnary).comp hq1
    have hacc := (ComputableInPolyTime.snd encUnary encUnary).comp hq1
    exact hpad.prod
      (computableInPolyTime_unary_min.comp (hpad.prod (ComputableInPolyTime.unary_add' hacc hacc)))
  have hfold : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).foldl
        (fun s _ => (s.1, min s.1 (s.2 + s.2))) (p.2, min p.2 1))
      encP encP := by
    refine ComputableInPolyTime.foldl' (encIn := encP) (encA := encUnary)
      (encL := encList encUnary) (encB := encP)
      (list := fun p : ℕ × ℕ => List.range p.1) (init := fun p : ℕ × ℕ => (p.2, min p.2 1))
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encUnary))
      hinit hstep
      (B := fun p : ℕ × ℕ => 3 * p.2 + 2)
      (PolyBounded.of_forall_le 3 1 fun p => by
        simp only [encP, pow_one, length_encPair, length_encUnary]; omega)
      fun p i _ => ?_
    have hinv : ∀ (xs : List ℕ) (acc : ℕ), acc ≤ p.2 →
        let r := xs.foldl (fun s _ => (s.1, min s.1 (s.2 + s.2))) (p.2, acc)
        r.1 = p.2 ∧ r.2 ≤ p.2 := by
      intro xs
      induction xs with
      | nil => intro acc h; exact ⟨rfl, h⟩
      | cons _ xs ih => intro acc _; exact ih _ (Nat.min_le_left _ _)
    have hr := hinv ((List.range p.1).take i) (min p.2 1) (Nat.min_le_left _ _)
    change (encPair encUnary encUnary _).length ≤ 3 * p.2 + 2
    rw [length_encPair, length_encUnary, length_encUnary]
    omega
  have hres : ComputableInPolyTime
      (fun p : ℕ × ℕ => ((List.range p.1).foldl
        (fun s _ => (s.1, min s.1 (s.2 + s.2))) (p.2, min p.2 1)).2) encP encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp hfold
  have heq : (fun p : ℕ × ℕ => ((List.range p.1).foldl
        (fun s _ => (s.1, min s.1 (s.2 + s.2))) (p.2, min p.2 1)).2) =
      fun p => cappedPow2 p.1 p.2 := by
    funext p
    unfold cappedPow2
    have hgen : ∀ (xs : List ℕ) (acc : ℕ),
        (xs.foldl (fun s _ => (s.1, min s.1 (s.2 + s.2))) (p.2, acc)).2 =
        xs.foldl (fun a _ => min p.2 (a + a)) acc := by
      intro xs
      induction xs with
      | nil => intro acc; rfl
      | cons _ xs ih => intro acc; exact ih (min p.2 (acc + acc))
    exact hgen (List.range p.1) (min p.2 1)
  rw [heq] at hres
  exact hres

theorem computableInPolyTime_filterByMask {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × ℕ => filterByMask p.1 p.2)
      (encPair (encList encA) encUnary) (encList encA) := by
  unfold filterByMask
  let encP := encPair (encList encA) encUnary
  let encAcc := encPair encUnary (encList encA)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List α) × α => (q.1.1 / 2, if q.1.1 % 2 = 1 then q.1.2 ++ [q.2] else q.1.2))
      (encPair encAcc encA) encAcc := by
    have hm := (ComputableInPolyTime.fst encUnary (encList encA)).comp
      (ComputableInPolyTime.fst encAcc encA)
    have hacc := (ComputableInPolyTime.snd encUnary (encList encA)).comp
      (ComputableInPolyTime.fst encAcc encA)
    have ha := ComputableInPolyTime.snd encAcc encA
    have hdm := computableInPolyTime_unary_div2_mod2.comp hm
    have hdiv := (ComputableInPolyTime.fst encUnary encUnary).comp hdm
    have hmod := (ComputableInPolyTime.snd encUnary encUnary).comp hdm
    have hcond := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_to_binary.comp hmod) (ComputableInPolyTime.const 1)
    have hlist : ComputableInPolyTime
        (fun q : (ℕ × List α) × α =>
          if decide (q.1.1 % 2 = 1) = true then q.1.2 ++ [q.2] else q.1.2)
        (encPair encAcc encA) (encList encA) :=
      ComputableInPolyTime.ite hcond
        (ComputableInPolyTime.listAppend' hacc
          (ComputableInPolyTime.cons' ha (ComputableInPolyTime.const [])))
        hacc
    have hlist' : ComputableInPolyTime
        (fun q : (ℕ × List α) × α => if q.1.1 % 2 = 1 then q.1.2 ++ [q.2] else q.1.2)
        (encPair encAcc encA) (encList encA) := by
      have heq : (fun q : (ℕ × List α) × α =>
            if q.1.1 % 2 = 1 then q.1.2 ++ [q.2] else q.1.2) =
          fun q => if decide (q.1.1 % 2 = 1) = true then q.1.2 ++ [q.2] else q.1.2 := by
        funext q; simp
      rw [heq]; exact hlist
    exact hdiv.prod hlist'
  have hfold : ComputableInPolyTime
      (fun p : List α × ℕ =>
        p.1.foldl (fun q a => (q.1 / 2, if q.1 % 2 = 1 then q.2 ++ [a] else q.2)) (p.2, []))
      encP encAcc := by
    refine ComputableInPolyTime.foldl' (encA := encA) (encL := encList encA) (encB := encAcc)
      (list := Prod.fst) (init := fun p => (p.2, []))
      (ComputableInPolyTime.fst (encList encA) encUnary)
      ((ComputableInPolyTime.snd (encList encA) encUnary).prod (ComputableInPolyTime.const []))
      hstep
      (B := fun p => 2 * p.2 + (encList encA p.1).length + 2)
      (PolyBounded.of_forall_le 2 1 fun p => by
        simp only [encP, pow_one, length_encPair, length_encUnary]; omega)
      fun p i _ => ?_
    have hbound : ∀ (xs : List α) (m : ℕ) (acc : List α),
        let r := xs.foldl (fun q a => (q.1 / 2, if q.1 % 2 = 1 then q.2 ++ [a] else q.2)) (m, acc)
        r.1 ≤ m ∧
        (encList encA r.2).length ≤ (encList encA acc).length + (encList encA xs).length := by
      intro xs
      induction xs with
      | nil => intro m acc; simp [length_encList]
      | cons x xs ih =>
        intro m acc
        simp only [List.foldl_cons]
        have h1 := ih (m / 2) (if m % 2 = 1 then acc ++ [x] else acc)
        have h2 : (encList encA (if m % 2 = 1 then acc ++ [x] else acc)).length ≤
            (encList encA acc).length + (2 * (encA x).length + 1) := by
          split_ifs
          · rw [length_encList, List.map_append, List.sum_append, ← length_encList]
            simp [length_encList]
          · omega
        have h3 : (encList encA (x :: xs)).length =
            (2 * (encA x).length + 1) + (encList encA xs).length := by
          rw [length_encList, List.map_cons, List.sum_cons, ← length_encList]
        exact ⟨le_trans h1.1 (Nat.div_le_self m 2), by omega⟩
    have hb := hbound (p.1.take i) p.2 []
    have htake := length_encList_take_le encA p.1 i
    have hnil : (encList encA []).length = 0 := by simp
    change (encPair encUnary (encList encA) _).length ≤ 2 * p.2 + (encList encA p.1).length + 2
    rw [length_encPair, length_encUnary]
    omega
  exact (ComputableInPolyTime.snd encUnary (encList encA)).comp hfold

end CappedBitmasks

/-! ### 3. Concrete 2-Block Fractures and Linear-Size Fiber Product -/

section ConcreteFiberProduct

/-- Ordered deduplicated list of neighbours of `v` inside `Q.distinctVertices`. -/
@[expose]
def graphNbrs (Q : Graph) (v : ℕ) : List ℕ :=
  Q.distinctVertices.filter fun w => decide (v ≠ w ∧ ((v, w) ∈ Q.edges ∨ (w, v) ∈ Q.edges))

theorem graphNbrs_def (Q : Graph) (v : ℕ) :
    graphNbrs Q v = (
      Q.distinctVertices.filter fun w =>
        decide (v ≠ w ∧ ((v, w) ∈ Q.edges ∨ (w, v) ∈ Q.edges))) := rfl

theorem mem_graphNbrs_iff {Q : Graph} {v w : ℕ} :
    w ∈ graphNbrs Q v ↔ w ∈ Q.vertices ∧ Q.toSimpleGraph.Adj v w := by
  simp only [graphNbrs, List.mem_filter, Graph.mem_distinctVertices, decide_eq_true_eq,
    Graph.toSimpleGraph, SimpleGraph.fromRel_adj]

theorem nodup_graphNbrs (Q : Graph) (v : ℕ) : (graphNbrs Q v).Nodup :=
  (Graph.nodup_distinctVertices Q).filter _

/-- Ordered list of directed edges `(v, w)` of `Q` excluding the canonical first neighbour of `v`.
Subsets of `nonFirstPairs Q` biject with 2-block fractures of `Q.induced`. -/
@[expose]
def nonFirstPairs (Q : Graph) : List (ℕ × ℕ) :=
  Q.distinctVertices.flatMap fun v => ((graphNbrs Q v).drop 1).map fun w => (v, w)

theorem nonFirstPairs_def (Q : Graph) :
    nonFirstPairs Q = (
      Q.distinctVertices.flatMap fun v => ((graphNbrs Q v).drop 1).map fun w => (v, w)) := rfl

theorem nonFirstPairs_eq_fun :
    nonFirstPairs = fun Q =>
      Q.distinctVertices.flatMap fun v => ((graphNbrs Q v).drop 1).map fun w => (v, w) := rfl

theorem nodup_nonFirstPairs (Q : Graph) : (nonFirstPairs Q).Nodup := by
  unfold nonFirstPairs
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) (nodup_graphNbrs Q v).drop,
    ?_⟩
  exact (Graph.nodup_distinctVertices Q).imp fun {v₁ v₂} hne => by
    intro x hx₁ hx₂
    rw [List.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩
    rcases hx₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- Predicate checking whether vertex `q` has a second block in the 2-block fracture `S`. -/
@[expose]
def twoBlockHasSecond (S : List (ℕ × ℕ)) (q : ℕ) : Bool :=
  S.any fun p => decide (p.1 = q)

theorem twoBlockHasSecond_def (S : List (ℕ × ℕ)) (q : ℕ) :
    twoBlockHasSecond S q = (S.any fun p => decide (p.1 = q)) := rfl

/-- Block side (`false` = block 0, `true` = block 1) of directed edge `(q, q')` under `S`. -/
@[expose]
def twoBlockSide (S : List (ℕ × ℕ)) (q q' : ℕ) : Bool :=
  decide ((q, q') ∈ S)

theorem twoBlockSide_def (S : List (ℕ × ℕ)) (q q' : ℕ) :
    twoBlockSide S q q' = (decide ((q, q') ∈ S)) := rfl

/-- Vertex-colour pairs of the concrete fiber product `G ×_Q (Q ♯ σ_S)`. -/
@[expose]
def concreteFiberVertsWithCol (x : CpHomInstance) (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  x.host.distinctVertices.flatMap fun u =>
    if twoBlockHasSecond S (lookupCol x.host x.colList u) then
      [(2 * u, lookupCol x.host x.colList u), (2 * u + 1, lookupCol x.host x.colList u)]
    else [(2 * u, lookupCol x.host x.colList u)]

theorem concreteFiberVertsWithCol_def (x : CpHomInstance) (S : List (ℕ × ℕ)) :
    concreteFiberVertsWithCol x S = (
      x.host.distinctVertices.flatMap fun u =>
        if twoBlockHasSecond S (lookupCol x.host x.colList u) then
          [(2 * u, lookupCol x.host x.colList u), (2 * u + 1, lookupCol x.host x.colList u)]
        else [(2 * u, lookupCol x.host x.colList u)]) := rfl

/-- Edges of the concrete fiber product `G ×_Q (Q ♯ σ_S)`. -/
@[expose]
def concreteFiberEdges (x : CpHomInstance) (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  x.host.edges.flatMap fun e =>
    if decide (e.1 ≠ e.2 ∧ e.1 ∈ x.host.distinctVertices ∧ e.2 ∈ x.host.distinctVertices) then
      [(2 * e.1 + if twoBlockSide S (lookupCol x.host x.colList e.1)
            (lookupCol x.host x.colList e.2) then 1 else 0,
        2 * e.2 + if twoBlockSide S (lookupCol x.host x.colList e.2)
            (lookupCol x.host x.colList e.1) then 1 else 0)]
    else []

theorem concreteFiberEdges_def (x : CpHomInstance) (S : List (ℕ × ℕ)) :
    concreteFiberEdges x S = (
      x.host.edges.flatMap fun e =>
        if decide (e.1 ≠ e.2 ∧ e.1 ∈ x.host.distinctVertices ∧ e.2 ∈ x.host.distinctVertices) then
          [(2 * e.1 + if twoBlockSide S (lookupCol x.host x.colList e.1)
                (lookupCol x.host x.colList e.2) then 1 else 0,
            2 * e.2 + if twoBlockSide S (lookupCol x.host x.colList e.2)
                (lookupCol x.host x.colList e.1) then 1 else 0)]
        else []) := rfl

/-- Concrete linear-size `CpHomInstance` representing `G ×_Q (Q ♯ σ_S)` on at most `2|V(G)|`
vertices. -/
@[expose]
def concreteFiberProduct (x : CpHomInstance) (S : List (ℕ × ℕ)) : CpHomInstance :=
  ⟨x.pattern,
    ⟨(concreteFiberVertsWithCol x S).map Prod.fst, concreteFiberEdges x S⟩,
    (concreteFiberVertsWithCol x S).map Prod.snd⟩

theorem concreteFiberProduct_def (x : CpHomInstance) (S : List (ℕ × ℕ)) :
    concreteFiberProduct x S = (
      ⟨x.pattern,
        ⟨(concreteFiberVertsWithCol x S).map Prod.fst, concreteFiberEdges x S⟩,
        (concreteFiberVertsWithCol x S).map Prod.snd⟩) := rfl

theorem concreteFiberProduct_verts_le (x : CpHomInstance) (S : List (ℕ × ℕ)) :
    (concreteFiberProduct x S).host.vertices.length ≤ 2 * x.host.distinctVertices.length := by
  change ((concreteFiberVertsWithCol x S).map Prod.fst).length ≤ _
  rw [List.length_map]
  unfold concreteFiberVertsWithCol
  have hgen : ∀ (l : List ℕ),
      (l.flatMap fun u =>
        if twoBlockHasSecond S (lookupCol x.host x.colList u) then
          [(2 * u, lookupCol x.host x.colList u), (2 * u + 1, lookupCol x.host x.colList u)]
        else [(2 * u, lookupCol x.host x.colList u)]).length ≤
      2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons u us ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
  exact hgen x.host.distinctVertices

/-- The 2-block fracture `σ_S` of `Q.induced` determined by a subset `S ⊆ nonFirstPairs Q`. -/
@[expose]
def fractureOfSubset (Q : Graph) (S : List (ℕ × ℕ)) : Fracture Q.induced where
  rel v :=
    { r := fun e₁ e₂ =>
        ((v.1, (Sym2.Mem.other e₁.2).1) ∈ S) ↔ ((v.1, (Sym2.Mem.other e₂.2).1) ∈ S)
      iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩ }

private theorem other_incidentEdgeOfAdj {V : Type*} {Q : SimpleGraph V} {u v : V}
    (h : Q.Adj u v) : Sym2.Mem.other (incidentEdgeOfAdj h).2 = v := by
  have hs := Sym2.other_spec (incidentEdgeOfAdj h).2
  change s(u, Sym2.Mem.other (incidentEdgeOfAdj h).2) = s(u, v) at hs
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨_, heq⟩ | ⟨huv, _⟩
  · exact heq
  · exact absurd huv (Q.ne_of_adj h)

private theorem other_incident_adj {V : Type*} {Q : SimpleGraph V} {v : V}
    (e : IncidentEdge Q v) : Q.Adj v (Sym2.Mem.other e.2) := by
  have hs : s(v, Sym2.Mem.other e.2) = e.1.1 := Sym2.other_spec e.2
  have hmem : s(v, Sym2.Mem.other e.2) ∈ Q.edgeSet := by rw [hs]; exact e.1.2
  exact hmem

theorem fractureOfSubset_numBlocks_le (Q : Graph) (S : List (ℕ × ℕ))
    (v : {u // u ∈ Q.vertices}) : (fractureOfSubset Q S).numBlocks v ≤ 2 := by
  classical
  simp only [Fracture.numBlocks_def]
  let f : Quotient ((fractureOfSubset Q S).rel v) → Bool :=
    Quotient.lift (fun e => decide ((v.1, (Sym2.Mem.other e.2).1) ∈ S))
      fun _ _ h => decide_eq_decide.mpr h
  have hinj : Function.Injective f := by
    intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with
    | _ e₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ e₂ =>
        exact Quotient.sound (decide_eq_decide.mp h)
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Nat.card_eq_fintype_card]
  simpa using hcard

theorem fractureOfSubset_bijective_on_masks {Q : Graph} (hQ : NoIsolated Q.induced) :
    Function.Bijective (fun m : Fin (2 ^ (nonFirstPairs Q).length) =>
      (⟨fractureOfSubset Q (filterByMask (nonFirstPairs Q) m.1),
        fractureOfSubset_numBlocks_le Q _⟩ :
        {σ : Fracture Q.induced // ∀ v, σ.numBlocks v ≤ 2})) := by
  classical
  have hhead : ∀ v : {u // u ∈ Q.vertices}, ∃ w₀ ∈ graphNbrs Q v.1,
      (graphNbrs Q v.1).head? = some w₀ ∧ (v.1, w₀) ∉ nonFirstPairs Q := by
    intro v
    obtain ⟨w, hw⟩ := hQ v
    have hmem : w.1 ∈ graphNbrs Q v.1 := mem_graphNbrs_iff.mpr ⟨w.2, hw⟩
    cases hlist : graphNbrs Q v.1 with
    | nil => rw [hlist] at hmem; cases hmem
    | cons w₀ rest =>
      refine ⟨w₀, List.mem_cons_self, by simp, ?_⟩
      intro hnf
      simp only [nonFirstPairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hnf
      rcases hnf with ⟨v', _, w', hw', hv', rfl⟩
      subst hv'
      rw [hlist, List.drop_succ_cons, List.drop_zero] at hw'
      have hnd := nodup_graphNbrs Q v.1
      rw [hlist, List.nodup_cons] at hnd
      exact hnd.1 hw'
  have hnonhead : ∀ v : {u // u ∈ Q.vertices}, ∀ w : {u // u ∈ Q.vertices},
      Q.induced.Adj v w → (graphNbrs Q v.1).head? ≠ some w.1 →
      (v.1, w.1) ∈ nonFirstPairs Q := by
    intro v w hvw hne
    have hmem : w.1 ∈ graphNbrs Q v.1 := mem_graphNbrs_iff.mpr ⟨w.2, hvw⟩
    cases hlist : graphNbrs Q v.1 with
    | nil => rw [hlist] at hmem; cases hmem
    | cons w₀ rest =>
      rw [hlist, List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · rw [hlist] at hne; exact absurd rfl hne
      · simp only [nonFirstPairs, List.mem_flatMap, List.mem_map]
        exact ⟨v.1, Graph.mem_distinctVertices.mpr v.2, w.1, by rw [hlist]; exact hrest, rfl⟩
  constructor
  · -- Injectivity
    intro m₁ m₂ heq
    have hfrac : fractureOfSubset Q (filterByMask (nonFirstPairs Q) m₁.1) =
        fractureOfSubset Q (filterByMask (nonFirstPairs Q) m₂.1) := congrArg Subtype.val heq
    apply (maskToBoolFun_bijective (nonFirstPairs Q).length).1
    funext ⟨idx, hidx⟩
    simp only [maskToBoolFun, decide_eq_decide]
    set p := (nonFirstPairs Q)[idx] with hp
    have hp_mem : p ∈ nonFirstPairs Q := List.getElem_mem hidx
    have hp_info : p.1 ∈ Q.vertices ∧ p.2 ∈ Q.vertices ∧ Q.toSimpleGraph.Adj p.1 p.2 := by
      simp only [nonFirstPairs, List.mem_flatMap, List.mem_map] at hp_mem
      rcases hp_mem with ⟨v, hv, w, hw, hvw⟩
      have hw' : w ∈ graphNbrs Q v := List.mem_of_mem_drop hw
      rw [mem_graphNbrs_iff] at hw'
      rw [← hvw]
      exact ⟨Graph.mem_distinctVertices.mp hv, hw'.1, hw'.2⟩
    let v : {u // u ∈ Q.vertices} := ⟨p.1, hp_info.1⟩
    let w : {u // u ∈ Q.vertices} := ⟨p.2, hp_info.2.1⟩
    obtain ⟨w₀, hw₀_mem, _, hw₀_not⟩ := hhead v
    have hw₀_info := mem_graphNbrs_iff.mp hw₀_mem
    let w₀v : {u // u ∈ Q.vertices} := ⟨w₀, hw₀_info.1⟩
    let e₀ : IncidentEdge Q.induced v :=
      incidentEdgeOfAdj (show Q.induced.Adj v w₀v from hw₀_info.2)
    let e₁ : IncidentEdge Q.induced v :=
      incidentEdgeOfAdj (show Q.induced.Adj v w from hp_info.2.2)
    have hrel : ((fractureOfSubset Q (filterByMask (nonFirstPairs Q) m₁.1)).rel v).r e₀ e₁ ↔
        ((fractureOfSubset Q (filterByMask (nonFirstPairs Q) m₂.1)).rel v).r e₀ e₁ := by
      rw [hfrac]
    change ((v.1, (Sym2.Mem.other e₀.2).1) ∈ _ ↔ (v.1, (Sym2.Mem.other e₁.2).1) ∈ _) ↔
        ((v.1, (Sym2.Mem.other e₀.2).1) ∈ _ ↔ (v.1, (Sym2.Mem.other e₁.2).1) ∈ _) at hrel
    rw [other_incidentEdgeOfAdj, other_incidentEdgeOfAdj] at hrel
    have h0_1 : (v.1, w₀v.1) ∉ filterByMask (nonFirstPairs Q) m₁.1 :=
      fun h => hw₀_not (filterByMask_subset _ _ h)
    have h0_2 : (v.1, w₀v.1) ∉ filterByMask (nonFirstPairs Q) m₂.1 :=
      fun h => hw₀_not (filterByMask_subset _ _ h)
    have hmem_iff : (v.1, w.1) ∈ filterByMask (nonFirstPairs Q) m₁.1 ↔
        (v.1, w.1) ∈ filterByMask (nonFirstPairs Q) m₂.1 := by
      tauto
    have hm_bit : ∀ m : ℕ, (v.1, w.1) ∈ filterByMask (nonFirstPairs Q) m ↔
        (m / 2 ^ idx) % 2 = 1 := fun m => by
      rw [mem_filterByMask_iff (nodup_nonFirstPairs Q)]
      constructor
      · rintro ⟨j, hj, hj_eq, hbit⟩
        have hjeq : j = idx := by
          have hnd := nodup_nonFirstPairs Q
          have : (nonFirstPairs Q)[j] = (nonFirstPairs Q)[idx] :=
            hj_eq.trans (by exact Prod.ext rfl rfl)
          exact (List.Nodup.getElem_inj_iff hnd).mp this
        rwa [← hjeq]
      · intro hbit
        exact ⟨idx, hidx, Prod.ext rfl rfl, hbit⟩
    rw [hm_bit m₁.1, hm_bit m₂.1] at hmem_iff
    exact hmem_iff
  · -- Surjectivity
    rintro ⟨σ, hσ⟩
    let isSecond : ℕ × ℕ → Bool := fun p =>
      if hp : p.1 ∈ Q.vertices ∧ p.2 ∈ Q.vertices ∧ Q.toSimpleGraph.Adj p.1 p.2 then
        let v : {u // u ∈ Q.vertices} := ⟨p.1, hp.1⟩
        let w : {u // u ∈ Q.vertices} := ⟨p.2, hp.2.1⟩
        let w₀ := (hhead v).choose
        let hw₀ := mem_graphNbrs_iff.mp (hhead v).choose_spec.1
        let e₀ : IncidentEdge Q.induced v :=
          incidentEdgeOfAdj (show Q.induced.Adj v ⟨w₀, hw₀.1⟩ from hw₀.2)
        let e : IncidentEdge Q.induced v :=
          incidentEdgeOfAdj (show Q.induced.Adj v w from hp.2.2)
        !decide ((σ.rel v).r e₀ e)
      else false
    let f : Fin (nonFirstPairs Q).length → Bool := fun i => isSecond (nonFirstPairs Q)[i]
    obtain ⟨m, hm⟩ := (maskToBoolFun_bijective (nonFirstPairs Q).length).2 f
    refine ⟨m, Subtype.ext ?_⟩
    ext v e₁ e₂
    obtain ⟨w₀, hw₀_mem, hw₀_hd, hw₀_not⟩ := hhead v
    have hw₀_info := mem_graphNbrs_iff.mp hw₀_mem
    let e₀ : IncidentEdge Q.induced v :=
      incidentEdgeOfAdj (show Q.induced.Adj v ⟨w₀, hw₀_info.1⟩ from hw₀_info.2)
    have hside : ∀ e : IncidentEdge Q.induced v,
        ((v.1, (Sym2.Mem.other e.2).1) ∈ filterByMask (nonFirstPairs Q) m.1) ↔
        ¬(σ.rel v).r e₀ e := by
      intro e
      set w := Sym2.Mem.other e.2
      have hvw : Q.induced.Adj v w := other_incident_adj e
      have he_eq : e = incidentEdgeOfAdj hvw := by
        apply Subtype.ext; apply Subtype.ext
        exact (Sym2.other_spec e.2).symm
      by_cases hhw : (graphNbrs Q v.1).head? = some w.1
      · have hw_eq : w.1 = w₀ := Option.some.inj (hhw.symm.trans hw₀_hd)
        have hnot : (v.1, w.1) ∉ filterByMask (nonFirstPairs Q) m.1 := fun h =>
          hw₀_not (hw_eq ▸ filterByMask_subset _ _ h)
        have he_e0 : e = e₀ := by
          rw [he_eq]
          apply Subtype.ext; apply Subtype.ext
          have hwv : w = ⟨w₀, hw₀_info.1⟩ := Subtype.ext hw_eq
          simp [e₀, incidentEdgeOfAdj_def, hwv]
        rw [he_e0]
        exact ⟨fun h => absurd h hnot, fun h => absurd ((σ.rel v).refl e₀) h⟩
      · have hmem_nf : (v.1, w.1) ∈ nonFirstPairs Q := hnonhead v w hvw hhw
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem_nf
        rw [mem_filterByMask_iff (nodup_nonFirstPairs Q)]
        have hbit : (m.1 / 2 ^ idx) % 2 = 1 ↔ f ⟨idx, hidx⟩ = true := by
          have := congrFun hm ⟨idx, hidx⟩
          simp only [maskToBoolFun] at this
          rw [← this, decide_eq_true_eq]
        have hfval : f ⟨idx, hidx⟩ = true ↔ ¬(σ.rel v).r e₀ e := by
          change isSecond (nonFirstPairs Q)[idx] = true ↔ _
          rw [hget]
          dsimp only [isSecond]
          have hp : v.1 ∈ Q.vertices ∧ w.1 ∈ Q.vertices ∧ Q.toSimpleGraph.Adj v.1 w.1 :=
            ⟨v.2, w.2, hvw⟩
          rw [dite_eq_left_of_eq_true (eq_true hp)]
          have hw0_eq : (hhead v).choose = w₀ :=
            Option.some.inj ((hhead v).choose_spec.2.1.symm.trans hw₀_hd)
          have he0_eq :
              (incidentEdgeOfAdj (show Q.induced.Adj v ⟨(hhead v).choose,
                (mem_graphNbrs_iff.mp (hhead v).choose_spec.1).1⟩ from
                (mem_graphNbrs_iff.mp (hhead v).choose_spec.1).2) :
                IncidentEdge Q.induced v) = e₀ := by
            apply Subtype.ext; apply Subtype.ext
            simp [e₀, incidentEdgeOfAdj_def, hw0_eq]
          rw [he0_eq, ← he_eq]
          simp
        constructor
        · rintro ⟨j, hj, hj_eq, hjb⟩
          have hjeq : j = idx :=
            (List.Nodup.getElem_inj_iff (nodup_nonFirstPairs Q)).mp (hj_eq.trans hget.symm)
          rw [hjeq] at hjb
          exact hfval.mp (hbit.mp hjb)
        · intro hnr
          exact ⟨idx, hidx, hget, hbit.mpr (hfval.mpr hnr)⟩
    change (((v.1, (Sym2.Mem.other e₁.2).1) ∈ filterByMask (nonFirstPairs Q) m.1) ↔
        ((v.1, (Sym2.Mem.other e₂.2).1) ∈ filterByMask (nonFirstPairs Q) m.1)) ↔ (σ.rel v).r e₁ e₂
    rw [hside e₁, hside e₂]
    constructor
    · intro hiff
      by_cases h1 : (σ.rel v).r e₀ e₁
      · have h2 : (σ.rel v).r e₀ e₂ := by tauto
        exact (σ.rel v).trans ((σ.rel v).symm h1) h2
      · have h2 : ¬(σ.rel v).r e₀ e₂ := hiff.mp h1
        have hle2 := hσ v
        simp only [Fracture.numBlocks_def] at hle2
        rw [Nat.card_eq_fintype_card] at hle2
        by_contra h12
        have hne01 : Quotient.mk (σ.rel v) e₀ ≠ Quotient.mk (σ.rel v) e₁ :=
          fun h => h1 (Quotient.exact h)
        have hne02 : Quotient.mk (σ.rel v) e₀ ≠ Quotient.mk (σ.rel v) e₂ :=
          fun h => h2 (Quotient.exact h)
        have hne12 : Quotient.mk (σ.rel v) e₁ ≠ Quotient.mk (σ.rel v) e₂ :=
          fun h => h12 (Quotient.exact h)
        let s : Finset (Quotient (σ.rel v)) :=
          {Quotient.mk (σ.rel v) e₀, Quotient.mk (σ.rel v) e₁, Quotient.mk (σ.rel v) e₂}
        have hs3 : s.card = 3 := by
          simp [s, Finset.card_insert_of_notMem, hne01, hne02, hne12]
        have hle := Finset.card_le_univ s
        omega
    · intro h12
      exact ⟨fun h1 h2 => h1 ((σ.rel v).trans h2 ((σ.rel v).symm h12)),
        fun h2 h1 => h2 ((σ.rel v).trans h1 h12)⟩

private theorem concreteFiberVertsWithCol_nodup_fst (x : CpHomInstance) (S : List (ℕ × ℕ)) :
    ((concreteFiberVertsWithCol x S).map Prod.fst).Nodup := by
  unfold concreteFiberVertsWithCol
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · split_ifs
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_false_eq_true, List.nodup_nil, and_true]; omega
    · simp
  · exact (Graph.nodup_distinctVertices x.host).imp fun {u₁ u₂} hne => by
      intro z hz₁ hz₂
      dsimp only at hz₁ hz₂
      split_ifs at hz₁ <;> split_ifs at hz₂ <;>
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz₁ hz₂ <;> omega

private theorem concreteFiberProduct_mem_vertices_iff (x : CpHomInstance) (S : List (ℕ × ℕ))
    (z : ℕ) :
    z ∈ (concreteFiberProduct x S).host.vertices ↔
      z / 2 ∈ x.host.vertices ∧
      (z % 2 = 0 ∨ twoBlockHasSecond S (lookupCol x.host x.colList (z / 2)) = true) := by
  simp only [concreteFiberProduct, List.mem_map, concreteFiberVertsWithCol, List.mem_flatMap,
    Graph.mem_distinctVertices]
  constructor
  · rintro ⟨⟨z', q⟩, ⟨u, hu, hmem⟩, rfl⟩
    split_ifs at hmem with hsec
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨by simpa [Nat.mul_div_right _ (by omega : 0 < 2)] using hu, Or.inl (by omega)⟩
      · exact ⟨by simpa [show (2 * u + 1) / 2 = u by omega] using hu,
          Or.inr (by simpa [show (2 * u + 1) / 2 = u by omega] using hsec)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _⟩
      exact ⟨by simpa [Nat.mul_div_right _ (by omega : 0 < 2)] using hu, Or.inl (by omega)⟩
  · rintro ⟨hu, hb⟩
    refine ⟨(z, lookupCol x.host x.colList (z / 2)), ⟨z / 2, hu, ?_⟩, rfl⟩
    rcases hb with h0 | hsec
    · have hz : 2 * (z / 2) = z := by omega
      split_ifs <;> simp [hz]
    · simp only [hsec, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        and_true]
      omega

private theorem concreteFiberProduct_lookupCol (x : CpHomInstance) (S : List (ℕ × ℕ))
    {u : ℕ} (hu : u ∈ x.host.vertices) (b : ℕ)
    (hb : b = 0 ∨ (b = 1 ∧ twoBlockHasSecond S (lookupCol x.host x.colList u) = true)) :
    lookupCol (concreteFiberProduct x S).host (concreteFiberProduct x S).colList (2 * u + b) =
      lookupCol x.host x.colList u := by
  have hndV := concreteFiberVertsWithCol_nodup_fst x S
  have hmem : (2 * u + b, lookupCol x.host x.colList u) ∈ concreteFiberVertsWithCol x S := by
    unfold concreteFiberVertsWithCol
    rw [List.mem_flatMap]
    refine ⟨u, Graph.mem_distinctVertices.mpr hu, ?_⟩
    rcases hb with rfl | ⟨rfl, hsec⟩
    · split_ifs <;> simp
    · simp [hsec]
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  simp only [lookupCol_def]; unfold concreteFiberProduct
  dsimp only
  have hidx : ((concreteFiberVertsWithCol x S).map Prod.fst).idxOf (2 * u + b) = i := by
    rw [← List.Nodup.getElem_inj_iff hndV]
    · rw [List.getElem_idxOf, List.getElem_map, hget]
    · rw [List.idxOf_lt_length_iff, List.mem_map]
      exact ⟨_, hmem, rfl⟩
    · rw [List.length_map]; exact hi
  rw [hidx, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map]; exact hi), List.getElem_map, hget]
  rfl

private theorem concreteFiberProduct_side_valid (S : List (ℕ × ℕ)) (q₁ q₂ : ℕ) :
    (if twoBlockSide S q₁ q₂ = true then 1 else 0) = 0 ∨
      ((if twoBlockSide S q₁ q₂ = true then 1 else 0) = 1 ∧ twoBlockHasSecond S q₁ = true) := by
  by_cases hs : twoBlockSide S q₁ q₂ = true
  · right
    simp only [hs, ↓reduceIte, true_and]
    exact List.any_eq_true.mpr ⟨(q₁, q₂), decide_eq_true_eq.mp hs, by simp⟩
  · left
    simp [hs]

theorem concreteFiberProduct_validSurjective {x : CpHomInstance} (hx : x.IsValidSurjective)
    (_hQ : NoIsolated x.pattern.induced) {S : List (ℕ × ℕ)}
    (_hS : ∀ p ∈ S, p ∈ nonFirstPairs x.pattern) :
    (concreteFiberProduct x S).IsValidSurjective := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rcases (concreteFiberProduct_mem_vertices_iff x S z).mp hz with ⟨hu, hb⟩
    have hz_eq : z = 2 * (z / 2) + z % 2 := by omega
    have hbit : z % 2 = 0 ∨
        (z % 2 = 1 ∧ twoBlockHasSecond S (lookupCol x.host x.colList (z / 2)) = true) := by
      rcases Nat.mod_two_eq_zero_or_one z with hm | hm
      · exact Or.inl hm
      · exact Or.inr ⟨hm, hb.resolve_left (by omega)⟩
    rw [hz_eq, concreteFiberProduct_lookupCol x S hu (z % 2) hbit]
    exact hx.1 (z / 2) hu
  · intro z₁ z₂ _ _ hadj
    rcases hadj with ⟨_, he | he⟩
    · simp only [concreteFiberProduct, concreteFiberEdges, List.mem_flatMap] at he
      rcases he with ⟨⟨u, v⟩, huv, hmem⟩
      by_cases hcond :
          decide (u ≠ v ∧ u ∈ x.host.distinctVertices ∧ v ∈ x.host.distinctVertices) = true
      · simp only [hcond, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
        simp only [decide_eq_true_eq, Graph.mem_distinctVertices] at hcond
        rcases hmem with ⟨rfl, rfl⟩
        rw [concreteFiberProduct_lookupCol x S hcond.2.1 _ (concreteFiberProduct_side_valid S _ _),
          concreteFiberProduct_lookupCol x S hcond.2.2 _ (concreteFiberProduct_side_valid S _ _)]
        exact hx.2.1 u v hcond.2.1 hcond.2.2 ⟨hcond.1, Or.inl huv⟩
      · simp [hcond] at hmem
    · simp only [concreteFiberProduct, concreteFiberEdges, List.mem_flatMap] at he
      rcases he with ⟨⟨v, u⟩, hvu, hmem⟩
      by_cases hcond :
          decide (v ≠ u ∧ v ∈ x.host.distinctVertices ∧ u ∈ x.host.distinctVertices) = true
      · simp only [hcond, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
        simp only [decide_eq_true_eq, Graph.mem_distinctVertices] at hcond
        rcases hmem with ⟨rfl, rfl⟩
        rw [concreteFiberProduct_lookupCol x S hcond.2.2 _ (concreteFiberProduct_side_valid S _ _),
          concreteFiberProduct_lookupCol x S hcond.2.1 _ (concreteFiberProduct_side_valid S _ _)]
        exact hx.2.1 u v hcond.2.2 hcond.2.1 ⟨hcond.1.symm, Or.inr hvu⟩
      · simp [hcond] at hmem
  · intro q hq
    obtain ⟨u, hu, hcolu⟩ := hx.2.2 q hq
    refine ⟨2 * u, (concreteFiberProduct_mem_vertices_iff x S (2 * u)).mpr
      ⟨by simpa [Nat.mul_div_right _ (by omega : 0 < 2)] using hu, Or.inl (by omega)⟩, ?_⟩
    simpa using (concreteFiberProduct_lookupCol x S hu 0 (Or.inl rfl)).trans hcolu

private theorem nonFirstPairs_head_not_mem (Q : Graph) (hQ : NoIsolated Q.induced)
    (v : {q // q ∈ Q.vertices}) :
    ∃ w₀ ∈ graphNbrs Q v.1, (v.1, w₀) ∉ nonFirstPairs Q := by
  obtain ⟨w, hw⟩ := hQ v
  have hmem : w.1 ∈ graphNbrs Q v.1 := mem_graphNbrs_iff.mpr ⟨w.2, hw⟩
  cases hlist : graphNbrs Q v.1 with
  | nil => rw [hlist] at hmem; cases hmem
  | cons w₀ rest =>
    refine ⟨w₀, List.mem_cons_self, ?_⟩
    intro hnf
    simp only [nonFirstPairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hnf
    rcases hnf with ⟨v', _, w', hw', hv', rfl⟩
    subst hv'
    rw [hlist, List.drop_succ_cons, List.drop_zero] at hw'
    have hnd := nodup_graphNbrs Q v.1
    rw [hlist, List.nodup_cons] at hnd
    exact hnd.1 hw'

private theorem fractureOfSubset_exists_block0 (Q : Graph) (hQ : NoIsolated Q.induced)
    (S : List (ℕ × ℕ)) (hS : ∀ p ∈ S, p ∈ nonFirstPairs Q) (v : {q // q ∈ Q.vertices}) :
    ∃ e : IncidentEdge Q.induced v, (v.1, (Sym2.Mem.other e.2).1) ∉ S := by
  obtain ⟨w₀, hw₀, hnot⟩ := nonFirstPairs_head_not_mem Q hQ v
  have hinfo := mem_graphNbrs_iff.mp hw₀
  refine ⟨incidentEdgeOfAdj (show Q.induced.Adj v ⟨w₀, hinfo.1⟩ from hinfo.2), ?_⟩
  rw [other_incidentEdgeOfAdj]
  exact fun h => hnot (hS _ h)

private theorem fractureOfSubset_exists_block1 (Q : Graph) (S : List (ℕ × ℕ))
    (hS : ∀ p ∈ S, p ∈ nonFirstPairs Q) (v : {q // q ∈ Q.vertices})
    (hsec : twoBlockHasSecond S v.1 = true) :
    ∃ e : IncidentEdge Q.induced v, (v.1, (Sym2.Mem.other e.2).1) ∈ S := by
  rw [twoBlockHasSecond, List.any_eq_true] at hsec
  rcases hsec with ⟨p, hpS, hp1⟩
  simp only [decide_eq_true_eq] at hp1
  have hpnf := hS p hpS
  simp only [nonFirstPairs, List.mem_flatMap, List.mem_map] at hpnf
  rcases hpnf with ⟨v', _, w, hw, hp_eq⟩
  have hw' := mem_graphNbrs_iff.mp (List.mem_of_mem_drop hw)
  have hv' : v' = v.1 := by rw [← hp1, ← hp_eq]
  subst hv'
  refine ⟨incidentEdgeOfAdj (show Q.induced.Adj v ⟨w, hw'.1⟩ from hw'.2), ?_⟩
  rw [other_incidentEdgeOfAdj]
  rwa [hp_eq]

private noncomputable def fractureToBit (Q : Graph) (S : List (ℕ × ℕ))
    {v : {q // q ∈ Q.vertices}} :
    Quotient ((fractureOfSubset Q S).rel v) → ℕ :=
  Quotient.lift (fun e => by classical exact if (v.1, (Sym2.Mem.other e.2).1) ∈ S then 1 else 0)
    fun e₁ e₂ h => by
      classical
      change ((v.1, (Sym2.Mem.other e₁.2).1) ∈ S) ↔ ((v.1, (Sym2.Mem.other e₂.2).1) ∈ S) at h
      by_cases h1 : (v.1, (Sym2.Mem.other e₁.2).1) ∈ S
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_left_of_eq_true _ _ (eq_true (h.mp h1))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false (mt h.mpr h1))]

private theorem fractureToBit_lt_two (Q : Graph) (S : List (ℕ × ℕ))
    {v : {q // q ∈ Q.vertices}} (q : Quotient ((fractureOfSubset Q S).rel v)) :
    fractureToBit Q S q < 2 := by
  induction q using Quotient.inductionOn with
  | _ e =>
    dsimp [fractureToBit]
    split_ifs <;> omega

private noncomputable def fractureFromBit (Q : Graph) (hQ : NoIsolated Q.induced)
    (S : List (ℕ × ℕ)) (hS : ∀ p ∈ S, p ∈ nonFirstPairs Q)
    (v : {q // q ∈ Q.vertices}) (b : ℕ) (hb : b = 0 ∨ twoBlockHasSecond S v.1 = true) :
    Quotient ((fractureOfSubset Q S).rel v) :=
  if h0 : b = 0 then Quotient.mk _ (fractureOfSubset_exists_block0 Q hQ S hS v).choose
  else Quotient.mk _ (fractureOfSubset_exists_block1 Q S hS v (hb.resolve_left h0)).choose

private theorem fractureToBit_fromBit (Q : Graph) (hQ : NoIsolated Q.induced)
    (S : List (ℕ × ℕ)) (hS : ∀ p ∈ S, p ∈ nonFirstPairs Q)
    (v : {q // q ∈ Q.vertices}) (b : ℕ) (hb : b = 0 ∨ twoBlockHasSecond S v.1 = true)
    (hlt : b < 2) :
    fractureToBit Q S (fractureFromBit Q hQ S hS v b hb) = b := by
  classical
  dsimp only [fractureFromBit]
  by_cases h0 : b = 0
  · rw [dite_eq_left_of_eq_true (eq_true h0), h0]
    exact ite_eq_right_of_eq_false _ _
      (eq_false (fractureOfSubset_exists_block0 Q hQ S hS v).choose_spec)
  · rw [dite_eq_right_of_eq_false (eq_false h0)]
    have hb1 : b = 1 := by omega
    exact (ite_eq_left_of_eq_true _ _
      (eq_true (fractureOfSubset_exists_block1 Q S hS v (hb.resolve_left h0)).choose_spec)).trans
      hb1.symm

private theorem fractureFromBit_toBit (Q : Graph) (hQ : NoIsolated Q.induced)
    (S : List (ℕ × ℕ)) (hS : ∀ p ∈ S, p ∈ nonFirstPairs Q)
    (v : {q // q ∈ Q.vertices}) (q : Quotient ((fractureOfSubset Q S).rel v))
    (hb : fractureToBit Q S q = 0 ∨ twoBlockHasSecond S v.1 = true) :
    fractureFromBit Q hQ S hS v (fractureToBit Q S q) hb = q := by
  classical
  induction q using Quotient.inductionOn with
  | _ e =>
    dsimp only [fractureFromBit]
    by_cases hmem : (v.1, (Sym2.Mem.other e.2).1) ∈ S
    · have htb : fractureToBit Q S (Quotient.mk ((fractureOfSubset Q S).rel v) e) = 1 :=
        ite_eq_left_of_eq_true _ _ (eq_true hmem)
      have hne : fractureToBit Q S (Quotient.mk ((fractureOfSubset Q S).rel v) e) ≠ 0 := by omega
      rw [dite_eq_right_of_eq_false (eq_false hne)]
      apply Quotient.sound
      exact ⟨fun _ => hmem,
        fun _ => (fractureOfSubset_exists_block1 Q S hS v (hb.resolve_left hne)).choose_spec⟩
    · have htb : fractureToBit Q S (Quotient.mk ((fractureOfSubset Q S).rel v) e) = 0 :=
        ite_eq_right_of_eq_false _ _ (eq_false hmem)
      rw [dite_eq_left_of_eq_true (eq_true htb)]
      apply Quotient.sound
      exact ⟨fun h => absurd h (fractureOfSubset_exists_block0 Q hQ S hS v).choose_spec,
        fun h => absurd h hmem⟩

private theorem concreteFiberProduct_inv_mem {x : CpHomInstance} (hx : x.IsValidSurjective)
    (S : List (ℕ × ℕ)) (u : ℕ) (hu : u ∈ x.host.vertices)
    (v : {q // q ∈ x.pattern.vertices})
    (q : Quotient ((fractureOfSubset x.pattern S).rel v))
    (hcol_eq : (x.toQColoured hx).col ⟨u, hu⟩ = v) :
    2 * u + fractureToBit x.pattern S q ∈ (concreteFiberProduct x S).host.vertices := by
  classical
  have hlt := fractureToBit_lt_two x.pattern S q
  have hdiv : (2 * u + fractureToBit x.pattern S q) / 2 = u := by omega
  have hmod : (2 * u + fractureToBit x.pattern S q) % 2 = fractureToBit x.pattern S q := by omega
  refine (concreteFiberProduct_mem_vertices_iff x S _).mpr ⟨by rwa [hdiv], ?_⟩
  rw [hdiv, hmod]
  induction q using Quotient.inductionOn with
  | _ e =>
    by_cases hmem : (v.1, (Sym2.Mem.other e.2).1) ∈ S
    · right
      have hv1 : lookupCol x.host x.colList u = v.1 := congrArg Subtype.val hcol_eq
      rw [hv1, twoBlockHasSecond, List.any_eq_true]
      exact ⟨(v.1, (Sym2.Mem.other e.2).1), hmem, by simp⟩
    · left; exact ite_eq_right_of_eq_false _ _ (eq_false hmem)

private theorem concreteFiberProduct_map_rel_iff {x : CpHomInstance} (hx : x.IsValidSurjective)
    (hQ : NoIsolated x.pattern.induced) {S : List (ℕ × ℕ)}
    (hS : ∀ p ∈ S, p ∈ nonFirstPairs x.pattern)
    (z₁ z₂ : {v // v ∈ (concreteFiberProduct x S).host.vertices}) :
    let hu₁ := ((concreteFiberProduct_mem_vertices_iff x S z₁.1).mp z₁.2).1
    let hu₂ := ((concreteFiberProduct_mem_vertices_iff x S z₂.1).mp z₂.2).1
    let hb₁ := ((concreteFiberProduct_mem_vertices_iff x S z₁.1).mp z₁.2).2
    let hb₂ := ((concreteFiberProduct_mem_vertices_iff x S z₂.1).mp z₂.2).2
    let q₁ : {q // q ∈ x.pattern.vertices} := ⟨lookupCol x.host x.colList (z₁.1 / 2), hx.1 _ hu₁⟩
    let q₂ : {q // q ∈ x.pattern.vertices} := ⟨lookupCol x.host x.colList (z₂.1 / 2), hx.1 _ hu₂⟩
    (x.host.induced.Adj ⟨z₁.1 / 2, hu₁⟩ ⟨z₂.1 / 2, hu₂⟩ ∧
      ∃ (h : x.pattern.induced.Adj q₁ q₂),
        fractureFromBit x.pattern hQ S hS q₁ (z₁.1 % 2) hb₁ = ⟦incidentEdgeOfAdj h⟧ ∧
        fractureFromBit x.pattern hQ S hS q₂ (z₂.1 % 2) hb₂ = ⟦incidentEdgeOfAdj h.symm⟧) ↔
    (concreteFiberProduct x S).host.toSimpleGraph.Adj z₁.1 z₂.1 := by
  classical
  rcases z₁ with ⟨z₁, hz₁⟩; rcases z₂ with ⟨z₂, hz₂⟩
  dsimp only
  have hu₁ : z₁ / 2 ∈ x.host.vertices := ((concreteFiberProduct_mem_vertices_iff x S z₁).mp hz₁).1
  have hu₂ : z₂ / 2 ∈ x.host.vertices := ((concreteFiberProduct_mem_vertices_iff x S z₂).mp hz₂).1
  have hb₁ := ((concreteFiberProduct_mem_vertices_iff x S z₁).mp hz₁).2
  have hb₂ := ((concreteFiberProduct_mem_vertices_iff x S z₂).mp hz₂).2
  set q₁ : {q // q ∈ x.pattern.vertices} := ⟨lookupCol x.host x.colList (z₁ / 2), hx.1 _ hu₁⟩
  set q₂ : {q // q ∈ x.pattern.vertices} := ⟨lookupCol x.host x.colList (z₂ / 2), hx.1 _ hu₂⟩
  constructor
  · rintro ⟨hu_adj, hq_adj, hq1_eq, hq2_eq⟩
    have hu_ne : z₁ / 2 ≠ z₂ / 2 := hu_adj.1
    have hbit1 : z₁ % 2 =
        if twoBlockSide S q₁.1 q₂.1 = true then 1 else 0 := by
      have h1 := congrArg (fractureToBit x.pattern S) hq1_eq
      rw [fractureToBit_fromBit x.pattern hQ S hS q₁ (z₁ % 2) hb₁ (Nat.mod_lt z₁ (by omega))] at h1
      rw [h1]
      change (if (q₁.1, (Sym2.Mem.other (incidentEdgeOfAdj hq_adj).2).1) ∈ S then 1 else 0) = _
      rw [other_incidentEdgeOfAdj]; simp [twoBlockSide, q₁, q₂]
    have hbit2 : z₂ % 2 =
        if twoBlockSide S q₂.1 q₁.1 = true then 1 else 0 := by
      have h2 := congrArg (fractureToBit x.pattern S) hq2_eq
      rw [fractureToBit_fromBit x.pattern hQ S hS q₂ (z₂ % 2) hb₂ (Nat.mod_lt z₂ (by omega))] at h2
      rw [h2]
      change (if (q₂.1, (Sym2.Mem.other (incidentEdgeOfAdj hq_adj.symm).2).1) ∈ S then 1 else 0) = _
      rw [other_incidentEdgeOfAdj]; simp [twoBlockSide, q₁, q₂]
    have hz1_eq : z₁ = 2 * (z₁ / 2) + if twoBlockSide S q₁.1 q₂.1 = true then 1 else 0 := by
      rw [← hbit1]; exact (Nat.div_add_mod z₁ 2).symm
    have hz2_eq : z₂ = 2 * (z₂ / 2) + if twoBlockSide S q₂.1 q₁.1 = true then 1 else 0 := by
      rw [← hbit2]; exact (Nat.div_add_mod z₂ 2).symm
    refine ⟨fun h => hu_ne (congrArg (· / 2) h), ?_⟩
    rcases hu_adj.2 with he | he
    · left
      simp only [concreteFiberProduct, concreteFiberEdges, List.mem_flatMap]
      refine ⟨(z₁ / 2, z₂ / 2), he, ?_⟩
      have hcond : decide (z₁ / 2 ≠ z₂ / 2 ∧ z₁ / 2 ∈ x.host.distinctVertices ∧
          z₂ / 2 ∈ x.host.distinctVertices) = true := by
        simp [hu_ne, Graph.mem_distinctVertices, hu₁, hu₂]
      simp only [hcond, ↓reduceIte, List.mem_singleton, Prod.mk.injEq]
      exact ⟨hz1_eq, hz2_eq⟩
    · right
      simp only [concreteFiberProduct, concreteFiberEdges, List.mem_flatMap]
      refine ⟨(z₂ / 2, z₁ / 2), he, ?_⟩
      have hcond : decide (z₂ / 2 ≠ z₁ / 2 ∧ z₂ / 2 ∈ x.host.distinctVertices ∧
          z₁ / 2 ∈ x.host.distinctVertices) = true := by
        simp [hu_ne.symm, Graph.mem_distinctVertices, hu₁, hu₂]
      simp only [hcond, ↓reduceIte, List.mem_singleton, Prod.mk.injEq]
      exact ⟨hz2_eq, hz1_eq⟩
  · have hback : ∀ (a b : ℕ),
        a ≠ b ∧ a ∈ x.host.vertices ∧ b ∈ x.host.vertices →
        x.host.toSimpleGraph.Adj a b →
        z₁ = 2 * a + (if twoBlockSide S (lookupCol x.host x.colList a)
          (lookupCol x.host x.colList b) = true then 1 else 0) →
        z₂ = 2 * b + (if twoBlockSide S (lookupCol x.host x.colList b)
          (lookupCol x.host x.colList a) = true then 1 else 0) →
        x.host.induced.Adj ⟨z₁ / 2, hu₁⟩ ⟨z₂ / 2, hu₂⟩ ∧
          ∃ (h : x.pattern.induced.Adj q₁ q₂),
            fractureFromBit x.pattern hQ S hS q₁ (z₁ % 2) hb₁ = ⟦incidentEdgeOfAdj h⟧ ∧
            fractureFromBit x.pattern hQ S hS q₂ (z₂ % 2) hb₂ = ⟦incidentEdgeOfAdj h.symm⟧ := by
      intro a b _ hab_adj hz1_eq hz2_eq
      have ha_eq : a = z₁ / 2 := by
        have hdiv : (2 * a + if twoBlockSide S (lookupCol x.host x.colList a)
            (lookupCol x.host x.colList b) = true then 1 else 0) / 2 = a := by
          split_ifs <;> omega
        rw [← hdiv, ← hz1_eq]
      have hb_eq : b = z₂ / 2 := by
        have hdiv : (2 * b + if twoBlockSide S (lookupCol x.host x.colList b)
            (lookupCol x.host x.colList a) = true then 1 else 0) / 2 = b := by
          split_ifs <;> omega
        rw [← hdiv, ← hz2_eq]
      subst ha_eq; subst hb_eq
      have hu_adj : x.host.induced.Adj ⟨z₁ / 2, hu₁⟩ ⟨z₂ / 2, hu₂⟩ := hab_adj
      have hq_adj : x.pattern.induced.Adj q₁ q₂ := hx.2.1 (z₁ / 2) (z₂ / 2) hu₁ hu₂ hu_adj
      refine ⟨hu_adj, hq_adj, ?_, ?_⟩
      · have hmod1 : z₁ % 2 = if twoBlockSide S q₁.1 q₂.1 then 1 else 0 := by
          rw [hz1_eq]; split_ifs <;> omega
        have hbit1 : z₁ % 2 = fractureToBit x.pattern S
            (Quotient.mk ((fractureOfSubset x.pattern S).rel q₁) (incidentEdgeOfAdj hq_adj)) := by
          rw [hmod1]
          change (if twoBlockSide S q₁.1 q₂.1 = true then 1 else 0) =
            if (q₁.1, (Sym2.Mem.other (incidentEdgeOfAdj hq_adj).2).1) ∈ S then 1 else 0
          rw [other_incidentEdgeOfAdj]; simp [twoBlockSide]
        exact (show ∀ b (hb : b = 0 ∨ twoBlockHasSecond S q₁.1 = true),
            b = fractureToBit x.pattern S
              (Quotient.mk ((fractureOfSubset x.pattern S).rel q₁) (incidentEdgeOfAdj hq_adj)) →
            fractureFromBit x.pattern hQ S hS q₁ b hb =
              Quotient.mk _ (incidentEdgeOfAdj hq_adj) from by
          rintro _ hb rfl; exact fractureFromBit_toBit x.pattern hQ S hS q₁ _ hb) (z₁ % 2) hb₁ hbit1
      · have hmod2 : z₂ % 2 = if twoBlockSide S q₂.1 q₁.1 then 1 else 0 := by
          rw [hz2_eq]; split_ifs <;> omega
        have hbit2 : z₂ % 2 = fractureToBit x.pattern S
            (Quotient.mk ((fractureOfSubset x.pattern S).rel q₂)
              (incidentEdgeOfAdj hq_adj.symm)) := by
          rw [hmod2]
          change (if twoBlockSide S q₂.1 q₁.1 = true then 1 else 0) =
            if (q₂.1, (Sym2.Mem.other (incidentEdgeOfAdj hq_adj.symm).2).1) ∈ S then 1 else 0
          rw [other_incidentEdgeOfAdj]; simp [twoBlockSide]
        exact (show ∀ b (hb : b = 0 ∨ twoBlockHasSecond S q₂.1 = true),
            b = fractureToBit x.pattern S
              (Quotient.mk ((fractureOfSubset x.pattern S).rel q₂)
                (incidentEdgeOfAdj hq_adj.symm)) →
            fractureFromBit x.pattern hQ S hS q₂ b hb =
              Quotient.mk _ (incidentEdgeOfAdj hq_adj.symm) from by
          rintro _ hb rfl; exact fractureFromBit_toBit x.pattern hQ S hS q₂ _ hb) (z₂ % 2) hb₂ hbit2
    rintro ⟨_, he | he⟩
    · simp only [concreteFiberProduct, concreteFiberEdges, List.mem_flatMap] at he
      rcases he with ⟨⟨a, b⟩, hab, hmem⟩
      by_cases hcond :
          decide (a ≠ b ∧ a ∈ x.host.distinctVertices ∧ b ∈ x.host.distinctVertices) = true
      · simp only [hcond, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
        simp only [decide_eq_true_eq, Graph.mem_distinctVertices] at hcond
        exact hback a b hcond ⟨hcond.1, Or.inl hab⟩ hmem.1 hmem.2
      · simp [hcond] at hmem
    · simp only [concreteFiberProduct, concreteFiberEdges, List.mem_flatMap] at he
      rcases he with ⟨⟨b, a⟩, hba, hmem⟩
      by_cases hcond :
          decide (b ≠ a ∧ b ∈ x.host.distinctVertices ∧ a ∈ x.host.distinctVertices) = true
      · simp only [hcond, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
        simp only [decide_eq_true_eq, Graph.mem_distinctVertices] at hcond
        exact hback a b ⟨hcond.1.symm, hcond.2.2, hcond.2.1⟩ ⟨hcond.1.symm, Or.inr hba⟩
          hmem.2 hmem.1
      · simp [hcond] at hmem

/-- The concrete fiber product `concreteFiberProduct x S` has the exact same `colEmbCount` as the
abstract fiber product `fiberProduct (x.toQColoured hx) (canonicalCol Q (fractureOfSubset Q S))`. -/
theorem colEmbCount_concreteFiberProduct {T : Type*} {x : CpHomInstance} (hx : x.IsValidSurjective)
    (hQ : NoIsolated x.pattern.induced) {S : List (ℕ × ℕ)}
    (hS : ∀ p ∈ S, p ∈ nonFirstPairs x.pattern)
    (A : QColouredGraph x.pattern.induced T) :
    colEmbCount A
      ((concreteFiberProduct x S).toQColoured (concreteFiberProduct_validSurjective hx hQ hS)) =
    colEmbCount A
      (fiberProduct (x.toQColoured hx) (canonicalCol x.pattern.induced
        (fractureOfSubset x.pattern S))) := by
  let eIso : (concreteFiberProduct x S).host.induced ≃g
      (fiberProduct (x.toQColoured hx)
        (canonicalCol x.pattern.induced (fractureOfSubset x.pattern S))).graph :=
    { toFun := fun ⟨z, hz⟩ =>
        let hu := ((concreteFiberProduct_mem_vertices_iff x S z).mp hz).1
        let hb := ((concreteFiberProduct_mem_vertices_iff x S z).mp hz).2
        let v : {q // q ∈ x.pattern.vertices} := ⟨lookupCol x.host x.colList (z / 2), hx.1 _ hu⟩
        ⟨(⟨z / 2, hu⟩, ⟨v, fractureFromBit x.pattern hQ S hS v (z % 2) hb⟩), rfl⟩
      invFun := fun ⟨(⟨u, hu⟩, ⟨v, q⟩), hcol_eq⟩ =>
        ⟨2 * u + fractureToBit x.pattern S q, concreteFiberProduct_inv_mem hx S u hu v q hcol_eq⟩
      left_inv := fun ⟨z, hz⟩ => by
        apply Subtype.ext; dsimp only
        rw [fractureToBit_fromBit x.pattern hQ S hS _ (z % 2)
          ((concreteFiberProduct_mem_vertices_iff x S z).mp hz).2 (Nat.mod_lt z (by omega))]
        exact Nat.div_add_mod z 2
      right_inv := fun ⟨(⟨u, hu⟩, ⟨v, q⟩), hcol_eq⟩ => by
        apply Subtype.ext; dsimp only
        have hlt := fractureToBit_lt_two x.pattern S q
        have hdiv : (2 * u + fractureToBit x.pattern S q) / 2 = u := by omega
        have hmod : (2 * u + fractureToBit x.pattern S q) % 2 = fractureToBit x.pattern S q := by
          omega
        have hv_eq : (⟨lookupCol x.host x.colList ((2 * u + fractureToBit x.pattern S q) / 2),
            hx.1 _ (by rwa [hdiv])⟩ : {q // q ∈ x.pattern.vertices}) = v :=
          Subtype.ext (by dsimp only; rw [hdiv]; exact congrArg Subtype.val hcol_eq)
        refine Prod.ext (Subtype.ext hdiv) (Sigma.ext hv_eq ?_)
        have hcast : ∀ (v₁ v₂ : {q // q ∈ x.pattern.vertices}) (_ : v₁ = v₂)
            (b : ℕ) (hb : b = 0 ∨ twoBlockHasSecond S v₁.1 = true)
            (q₂ : Quotient ((fractureOfSubset x.pattern S).rel v₂)),
            b = fractureToBit x.pattern S q₂ →
            HEq (fractureFromBit x.pattern hQ S hS v₁ b hb) q₂ := by
          rintro v₁ _ rfl _ hb q₂ rfl
          exact heq_of_eq (fractureFromBit_toBit x.pattern hQ S hS v₁ q₂ hb)
        exact hcast _ v hv_eq _
          ((concreteFiberProduct_mem_vertices_iff x S _).mp
            (concreteFiberProduct_inv_mem hx S u hu v q hcol_eq)).2 q hmod
      map_rel_iff' := fun {z₁ z₂} => concreteFiberProduct_map_rel_iff hx hQ hS z₁ z₂ }
  refine colEmbCount_congr eIso fun ⟨z, hz⟩ => ?_
  apply Subtype.ext
  have hu := ((concreteFiberProduct_mem_vertices_iff x S z).mp hz).1
  have hb := ((concreteFiberProduct_mem_vertices_iff x S z).mp hz).2
  have hz_eq : z = 2 * (z / 2) + z % 2 := by omega
  have hbit : z % 2 = 0 ∨
      (z % 2 = 1 ∧ twoBlockHasSecond S (lookupCol x.host x.colList (z / 2)) = true) := by
    rcases Nat.mod_two_eq_zero_or_one z with hm | hm
    · exact Or.inl hm
    · exact Or.inr ⟨hm, hb.resolve_left (by omega)⟩
  have hcol := concreteFiberProduct_lookupCol x S hu (z % 2) hbit
  rw [← hz_eq] at hcol
  exact hcol.symm

end ConcreteFiberProduct

end Papers.arxiv_2301_01696
