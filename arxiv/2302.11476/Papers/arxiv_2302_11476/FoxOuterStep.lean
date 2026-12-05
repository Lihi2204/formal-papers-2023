module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Jarosław Błasiok, "Matrix
   Multiplication and Number On the Forehead Communication", arXiv:2302.11476,
   https://arxiv.org/abs/2302.11476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic
public import Papers.arxiv_2302_11476.FoxEntropy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_11476.FoxSingleTriple

/-!
# Fox's Outer Partition Refinement Step

This module proves the single outer refinement step (`fox_outer_refinement_step`) for Fox's
quantitative Ruzsa–Szemerédi bound in `arXiv:2302.11476` (`math.tex:401-404`), unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Exact block-wise decomposition of bipartite partition entropy drop
  (`bipPartEntropy_sub_eq_sum_drop`).
- Common refinement of all heavy-triple partitions from `fox_single_triple_increment`
  (`FoxSingleTriple.lean`) into at most `m * K^(3 m^2)` parts (`K = 2^(⌈256 / ε^2⌉ + 1)`),
  dropping `bipPartEntropy H.Adj` by at least `ε / 2^47` whenever `n > 2^40 * m / ε^4`.
-/

public section

namespace Papers.arxiv_2302_11476

open Finset Real
open scoped BigOperators

section OuterStep

private theorem is3Clique_triple {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    G.IsNClique 3 ({u, v, w} : Finset V) := by
  have huv' : u ≠ v := huv.ne
  have huw' : u ≠ w := huw.ne
  have hvw' : v ≠ w := hvw.ne
  refine ⟨?_, by rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [*]⟩
  intro a ha b hb hab
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | exact huv | exact huv.symm | exact huw | exact huw.symm
          | exact hvw | exact hvw.symm

private theorem unique_common_neighbor_of_locallyLinear {V : Type*} {H : SimpleGraph V}
    (hH : H.LocallyLinear) {u v w₁ w₂ : V} (huv : H.Adj u v)
    (huw₁ : H.Adj u w₁) (hvw₁ : H.Adj v w₁) (huw₂ : H.Adj u w₂) (hvw₂ : H.Adj v w₂) :
    w₁ = w₂ := by
  classical
  have hT1 := is3Clique_triple huv huw₁ hvw₁
  have hT2 := is3Clique_triple huv huw₂ hvw₂
  have hsub := SimpleGraph.edgeDisjointTriangles_iff_mem_sym2_subsingleton.mp
    hH.edgeDisjointTriangles (e := s(u, v)) (by simp [huv.ne])
  have heq : ({u, v, w₁} : Finset V) = {u, v, w₂} :=
    hsub ⟨hT1, by simp [Finset.mem_sym2_iff]⟩ ⟨hT2, by simp [Finset.mem_sym2_iff]⟩
  have hmem : w₁ ∈ ({u, v, w₂} : Finset V) := heq ▸ (by simp)
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact absurd rfl huw₁.ne
  · exact absurd rfl hvw₁.ne
  · rfl

/-- Stage 1 of Fox's outer refinement step: given `n > 2^40 * m / ε^4`, builds a refinement
`c' : V → Fin m'` of `c` via `proj : Fin m' → Fin m` with `1 ≤ m' ≤ m * K^(3 m^2)` whose block
entropy drops satisfy the heavy-triple increment lower bound `≥ 1 / 2^45`. -/
private theorem fox_outer_refinement_build {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.LocallyLinear)
    (ht_pos : 1 ≤ (H.cliqueFinset 3).card) {m : ℕ} (hm : 1 ≤ m) (c : V → Fin m)
    (hstop : (2 : ℝ) ^ (40 : ℕ) * (m : ℝ) /
      (((H.cliqueFinset 3).card : ℝ) / (Fintype.card V : ℝ) ^ 2) ^ 4 < (Fintype.card V : ℝ)) :
    let n : ℝ := (Fintype.card V : ℝ)
    let ε : ℝ := ((H.cliqueFinset 3).card : ℝ) / n ^ 2
    let K : ℕ := 2 ^ (Nat.ceil (256 / ε ^ 2) + 1)
    let Vpart : Fin m → Finset V := fun i => Finset.univ.filter fun v => c v = i
    let d : Fin m → Fin m → ℝ := fun i j => bipDensity H.Adj (Vpart i) (Vpart j)
    ∃ (m' : ℕ) (c' : V → Fin m') (proj : Fin m' → Fin m),
      1 ≤ m' ∧ m' ≤ m * K ^ (3 * m ^ 2) ∧ (∀ v, proj (c' v) = c v) ∧
      ∀ (i j k : Fin m),
        ε / 4 ≤ d i j → ε / 4 ≤ d j k → ε / 4 ≤ d k i →
        ε / (16 * (m : ℝ)) * n ≤ ((Vpart i).card : ℝ) →
        ε / (16 * (m : ℝ)) * n ≤ ((Vpart j).card : ℝ) →
        ε / (16 * (m : ℝ)) * n ≤ ((Vpart k).card : ℝ) →
        (1 / (2 : ℝ) ^ (45 : ℕ)) ≤
          bipEntropyDrop (fun (x : {v // v ∈ Vpart i}) (y : {v // v ∈ Vpart j}) => H.Adj x.1 y.1)
            (fun x => c' x.1) (fun y => c' y.1) / d i j +
          bipEntropyDrop (fun (y : {v // v ∈ Vpart j}) (z : {v // v ∈ Vpart k}) => H.Adj y.1 z.1)
            (fun y => c' y.1) (fun z => c' z.1) / d j k +
          bipEntropyDrop (fun (z : {v // v ∈ Vpart k}) (x : {v // v ∈ Vpart i}) => H.Adj z.1 x.1)
            (fun z => c' z.1) (fun x => c' x.1) / d k i := by
  classical
  dsimp only
  set t : ℕ := (H.cliqueFinset 3).card
  set n : ℝ := (Fintype.card V : ℝ)
  have hV_ge3 : 3 ≤ Fintype.card V := by
    obtain ⟨T, hT⟩ := Finset.card_pos.mp ht_pos
    have hcard3 : T.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp hT).2
    exact hcard3 ▸ Finset.card_le_univ T
  have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast (by omega : 0 < Fintype.card V)
  set ε : ℝ := (t : ℝ) / n ^ 2
  have ht_posR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hε_pos : 0 < ε := div_pos ht_posR (sq_pos_of_pos hn_pos)
  set K : ℕ := 2 ^ (Nat.ceil (256 / ε ^ 2) + 1)
  have hK_pos : 0 < K := Nat.pow_pos Nat.two_pos
  let Vpart (i : Fin m) : Finset V := Finset.univ.filter fun v => c v = i
  let d (i j : Fin m) : ℝ := bipDensity H.Adj (Vpart i) (Vpart j)
  let Heavy : Finset (Fin m × Fin m × Fin m) :=
    Finset.univ.filter fun τ =>
      ε / 4 ≤ d τ.1 τ.2.1 ∧ ε / 4 ≤ d τ.2.1 τ.2.2 ∧ ε / 4 ≤ d τ.2.2 τ.1 ∧
      ε / (16 * (m : ℝ)) * n ≤ ((Vpart τ.1).card : ℝ) ∧
      ε / (16 * (m : ℝ)) * n ≤ ((Vpart τ.2.1).card : ℝ) ∧
      ε / (16 * (m : ℝ)) * n ≤ ((Vpart τ.2.2).card : ℝ)
  -- For every `τ = (i, j, k) ∈ Heavy`, apply `fox_single_triple_increment` with `γ = ε / 4`.
  have hHeavy_step : ∀ τ : Fin m × Fin m × Fin m, τ ∈ Heavy →
      ∃ (p₁ : {v // v ∈ Vpart τ.1} → Fin K)
        (p₂ : {v // v ∈ Vpart τ.2.1} → Fin K)
        (p₃ : {v // v ∈ Vpart τ.2.2} → Fin K),
        (1 / (2 : ℝ) ^ (45 : ℕ)) ≤
          bipEntropyDrop (fun (x : {v // v ∈ Vpart τ.1}) (y : {v // v ∈ Vpart τ.2.1}) =>
              H.Adj x.1 y.1) p₁ p₂ / d τ.1 τ.2.1 +
          bipEntropyDrop (fun (y : {v // v ∈ Vpart τ.2.1}) (z : {v // v ∈ Vpart τ.2.2}) =>
              H.Adj y.1 z.1) p₂ p₃ / d τ.2.1 τ.2.2 +
          bipEntropyDrop (fun (z : {v // v ∈ Vpart τ.2.2}) (x : {v // v ∈ Vpart τ.1}) =>
              H.Adj z.1 x.1) p₃ p₁ / d τ.2.2 τ.1 := by
    rintro ⟨i, j, k⟩ hτ
    have hτ' := (mem_filter.mp hτ).2
    have hVi_pos : (0 : ℝ) < ((Vpart i).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hτ'.2.2.2.1
    have hVj_pos : (0 : ℝ) < ((Vpart j).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hτ'.2.2.2.2.1
    have hVk_pos : (0 : ℝ) < ((Vpart k).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hτ'.2.2.2.2.2
    have : Nonempty {v // v ∈ Vpart i} :=
      let ⟨v, hv⟩ := Finset.card_pos.mp (by exact_mod_cast hVi_pos); ⟨⟨v, hv⟩⟩
    have : Nonempty {v // v ∈ Vpart j} :=
      let ⟨v, hv⟩ := Finset.card_pos.mp (by exact_mod_cast hVj_pos); ⟨⟨v, hv⟩⟩
    have : Nonempty {v // v ∈ Vpart k} :=
      let ⟨v, hv⟩ := Finset.card_pos.mp (by exact_mod_cast hVk_pos); ⟨⟨v, hv⟩⟩
    have hdens_eq : ∀ a b : Fin m,
        bipDensity (fun (x : {v // v ∈ Vpart a}) (y : {v // v ∈ Vpart b}) => H.Adj x.1 y.1)
          Finset.univ Finset.univ = d a b := fun a b =>
      bipDensity_subtype_univ H.Adj (Vpart a) (Vpart b)
    have htri_card : ((Finset.univ : Finset ({v // v ∈ Vpart i} × {v // v ∈ Vpart j} ×
        {v // v ∈ Vpart k})).filter fun q =>
        H.Adj q.1.1 q.2.1.1 ∧ H.Adj q.2.1.1 q.2.2.1 ∧ H.Adj q.2.2.1 q.1.1).card ≤
        Fintype.card {v // v ∈ Vpart i} * Fintype.card {v // v ∈ Vpart j} := by
      have hle : ((Finset.univ : Finset ({v // v ∈ Vpart i} × {v // v ∈ Vpart j} ×
          {v // v ∈ Vpart k})).filter fun q =>
          H.Adj q.1.1 q.2.1.1 ∧ H.Adj q.2.1.1 q.2.2.1 ∧ H.Adj q.2.2.1 q.1.1).card ≤
          (Finset.univ : Finset ({v // v ∈ Vpart i} × {v // v ∈ Vpart j})).card := by
        refine Finset.card_le_card_of_injOn (fun q => (q.1, q.2.1)) (fun _ _ => mem_univ _) ?_
        rintro ⟨x₁, y₁, z₁⟩ h₁ ⟨x₂, y₂, z₂⟩ h₂ hEq
        have hx : x₁ = x₂ := (Prod.mk.injEq .. ▸ hEq).1
        have hy : y₁ = y₂ := (Prod.mk.injEq .. ▸ hEq).2
        subst hx; subst hy
        have h1' := (mem_filter.mp (Finset.mem_coe.mp h₁)).2
        have h2' := (mem_filter.mp (Finset.mem_coe.mp h₂)).2
        have hz : z₁.1 = z₂.1 := unique_common_neighbor_of_locallyLinear hH h1'.1
          h1'.2.2.symm h1'.2.1 h2'.2.2.symm h2'.2.1
        exact Prod.ext rfl (Prod.ext rfl (Subtype.ext hz))
      simpa [Finset.card_univ, Fintype.card_prod] using hle
    have htri_dens :
        (((Finset.univ : Finset ({v // v ∈ Vpart i} × {v // v ∈ Vpart j} ×
            {v // v ∈ Vpart k})).filter fun q =>
            H.Adj q.1.1 q.2.1.1 ∧ H.Adj q.2.1.1 q.2.2.1 ∧ H.Adj q.2.2.1 q.1.1).card : ℝ) /
          ((Fintype.card {v // v ∈ Vpart i} : ℝ) * (Fintype.card {v // v ∈ Vpart j} : ℝ) *
            (Fintype.card {v // v ∈ Vpart k} : ℝ)) ≤
        (1 / (2 : ℝ) ^ (30 : ℕ)) *
          bipDensity (fun (x : {v // v ∈ Vpart i}) (y : {v // v ∈ Vpart j}) => H.Adj x.1 y.1)
            Finset.univ Finset.univ *
          bipDensity (fun (y : {v // v ∈ Vpart j}) (z : {v // v ∈ Vpart k}) => H.Adj y.1 z.1)
            Finset.univ Finset.univ *
          bipDensity (fun (z : {v // v ∈ Vpart k}) (x : {v // v ∈ Vpart i}) => H.Adj z.1 x.1)
            Finset.univ Finset.univ := by
      rw [hdens_eq i j, hdens_eq j k, hdens_eq k i]
      have hle1 :
          (((Finset.univ : Finset ({v // v ∈ Vpart i} × {v // v ∈ Vpart j} ×
              {v // v ∈ Vpart k})).filter fun q =>
              H.Adj q.1.1 q.2.1.1 ∧ H.Adj q.2.1.1 q.2.2.1 ∧ H.Adj q.2.2.1 q.1.1).card : ℝ) /
            ((Fintype.card {v // v ∈ Vpart i} : ℝ) * (Fintype.card {v // v ∈ Vpart j} : ℝ) *
              (Fintype.card {v // v ∈ Vpart k} : ℝ)) ≤
          1 / ((Vpart k).card : ℝ) := by
        calc _ ≤ ((Fintype.card {v // v ∈ Vpart i} : ℝ) * (Fintype.card {v // v ∈ Vpart j} : ℝ)) /
                ((Fintype.card {v // v ∈ Vpart i} : ℝ) * (Fintype.card {v // v ∈ Vpart j} : ℝ) *
                  (Fintype.card {v // v ∈ Vpart k} : ℝ)) := by
              gcongr; exact_mod_cast htri_card
          _ = 1 / ((Vpart k).card : ℝ) := by
              simp only [Fintype.card_coe]
              field_simp [hVi_pos.ne', hVj_pos.ne', hVk_pos.ne']
      have hle2 : 1 / ((Vpart k).card : ℝ) ≤
        (1 / (2 : ℝ) ^ (30 : ℕ)) * (ε / 4) * (ε / 4) * (ε / 4) := by
        have hVk_ge : ε / (16 * (m : ℝ)) * n ≤ ((Vpart k).card : ℝ) := hτ'.2.2.2.2.2
        have hstop' : (2 : ℝ) ^ (40 : ℕ) * (m : ℝ) < ε ^ 4 * n := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε ^ 4)).mp hstop
          linarith only [this]
        have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hprod : 1 ≤ ((1 / (2 : ℝ) ^ (30 : ℕ)) * (ε / 4) * (ε / 4) * (ε / 4)) *
            (ε / (16 * (m : ℝ)) * n) := by
          have hrew : ((1 / (2 : ℝ) ^ (30 : ℕ)) * (ε / 4) * (ε / 4) * (ε / 4)) *
              (ε / (16 * (m : ℝ)) * n) = (ε ^ 4 * n) / ((2 : ℝ) ^ (40 : ℕ) * (m : ℝ)) := by
            field_simp [hm_posR.ne']; ring
          rw [hrew, one_le_div (by positivity)]
          exact hstop'.le
        rw [div_le_iff₀ hVk_pos]
        exact hprod.trans (mul_le_mul_of_nonneg_left hVk_ge (by positivity))
      have hle3 : (1 / (2 : ℝ) ^ (30 : ℕ)) * (ε / 4) * (ε / 4) * (ε / 4) ≤
          (1 / (2 : ℝ) ^ (30 : ℕ)) * d i j * d j k * d k i := by
        have h1 : (ε / 4) * (ε / 4) ≤ d i j * d j k :=
          mul_le_mul hτ'.1 hτ'.2.1 (by positivity) (bipDensity_nonneg _ _ _)
        have h2 : (ε / 4) * (ε / 4) * (ε / 4) ≤ d i j * d j k * d k i :=
          mul_le_mul h1 hτ'.2.2.1 (by positivity)
            (mul_nonneg (bipDensity_nonneg _ _ _) (bipDensity_nonneg _ _ _))
        have hrew1 : (1 / (2 : ℝ) ^ (30 : ℕ)) * (ε / 4) * (ε / 4) * (ε / 4) =
            (1 / (2 : ℝ) ^ (30 : ℕ)) * ((ε / 4) * (ε / 4) * (ε / 4)) := by ring
        have hrew2 : (1 / (2 : ℝ) ^ (30 : ℕ)) * d i j * d j k * d k i =
            (1 / (2 : ℝ) ^ (30 : ℕ)) * (d i j * d j k * d k i) := by ring
        rw [hrew1, hrew2]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      exact hle1.trans (hle2.trans hle3)
    have hKeq : 2 ^ (Nat.ceil (16 / (ε / 4) ^ 2) + 1) = K := by
      congr 2; congr 1; ring
    have hres := fox_single_triple_increment
      (fun (x : {v // v ∈ Vpart i}) (y : {v // v ∈ Vpart j}) => H.Adj x.1 y.1)
      (fun (y : {v // v ∈ Vpart j}) (z : {v // v ∈ Vpart k}) => H.Adj y.1 z.1)
      (fun (z : {v // v ∈ Vpart k}) (x : {v // v ∈ Vpart i}) => H.Adj z.1 x.1)
      (γ := ε / 4) (by positivity)
      (by rw [hdens_eq]; exact hτ'.1)
      (by rw [hdens_eq]; exact hτ'.2.1)
      (by rw [hdens_eq]; exact hτ'.2.2.1)
      htri_dens
    dsimp only at hres
    rw [hKeq, hdens_eq, hdens_eq, hdens_eq] at hres
    exact hres
  -- Choose the triple partitions as opaque functions via `obtain` (avoiding `let`-unfolding).
  have hex_p : ∃ (p₁ : ∀ τ : Fin m × Fin m × Fin m, {v // v ∈ Vpart τ.1} → Fin K)
      (p₂ : ∀ τ : Fin m × Fin m × Fin m, {v // v ∈ Vpart τ.2.1} → Fin K)
      (p₃ : ∀ τ : Fin m × Fin m × Fin m, {v // v ∈ Vpart τ.2.2} → Fin K),
      ∀ τ ∈ Heavy,
        (1 / (2 : ℝ) ^ (45 : ℕ)) ≤
          bipEntropyDrop (fun (x : {v // v ∈ Vpart τ.1}) (y : {v // v ∈ Vpart τ.2.1}) =>
              H.Adj x.1 y.1) (p₁ τ) (p₂ τ) / d τ.1 τ.2.1 +
          bipEntropyDrop (fun (y : {v // v ∈ Vpart τ.2.1}) (z : {v // v ∈ Vpart τ.2.2}) =>
              H.Adj y.1 z.1) (p₂ τ) (p₃ τ) / d τ.2.1 τ.2.2 +
          bipEntropyDrop (fun (z : {v // v ∈ Vpart τ.2.2}) (x : {v // v ∈ Vpart τ.1}) =>
              H.Adj z.1 x.1) (p₃ τ) (p₁ τ) / d τ.2.2 τ.1 := by
    refine ⟨fun τ => if h : τ ∈ Heavy then Classical.choose (hHeavy_step τ h) else fun _ => ⟨0,
      hK_pos⟩,
      fun τ => if h : τ ∈ Heavy then Classical.choose (Classical.choose_spec (hHeavy_step τ h))
        else fun _ => ⟨0, hK_pos⟩,
      fun τ => if h : τ ∈ Heavy then
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hHeavy_step τ h)))
        else fun _ => ⟨0, hK_pos⟩,
      fun τ hτ => ?_⟩
    simp only [hτ, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hHeavy_step τ hτ)))
  obtain ⟨p₁, p₂, p₃, hp_spec⟩ := hex_p
  let Code := Fin m × (Fin m × Fin m → Fin K × Fin K × Fin K)
  have hex_code : ∃ (m' : ℕ) (eCode : Code ≃ Fin m'), m' = m * K ^ (3 * m ^ 2) := by
    refine ⟨Fintype.card Code, Fintype.equivFin Code, ?_⟩
    simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [show K * (K * K) = K ^ 3 by ring, ← pow_mul, show 3 * (m * m) = 3 * m ^ 2 by ring]
  obtain ⟨m', eCode, hm'_eq⟩ := hex_code
  have hm'_pos : 1 ≤ m' := by
    rw [hm'_eq]; exact Nat.mul_pos hm (Nat.pow_pos hK_pos)
  let c'₀ (v : V) : Code :=
    (c v, fun ab =>
      (p₁ (c v, ab.1, ab.2) ⟨v, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩,
       p₂ (ab.1, c v, ab.2) ⟨v, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩,
       p₃ (ab.1, ab.2, c v) ⟨v, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩))
  let c' (v : V) : Fin m' := eCode (c'₀ v)
  let proj : Fin m' → Fin m := fun idx => (eCode.symm idx).1
  have hproj : ∀ v, proj (c' v) = c v := fun v => by
    change (eCode.symm (eCode (c'₀ v))).1 = c v
    rw [eCode.symm_apply_apply]
  -- Define `Δ' i j` as the block entropy drop of `c'` on `V_i × V_j`.
  let Δ' (i j : Fin m) : ℝ :=
    bipEntropyDrop (fun (x : {v // v ∈ Vpart i}) (y : {v // v ∈ Vpart j}) => H.Adj x.1 y.1)
      (fun x => c' x.1) (fun y => c' y.1)
  have hΔ'_nonneg : ∀ i j, 0 ≤ Δ' i j := fun i j => bipEntropyDrop_nonneg _ _ _
  -- Refinement monotonicity: for every `τ = (i, j, k) ∈ Heavy`, `Δ'` beats `p₁ τ, p₂ τ, p₃ τ`.
  have hΔ'_heavy : ∀ τ ∈ Heavy,
      (1 / (2 : ℝ) ^ (45 : ℕ)) ≤
        Δ' τ.1 τ.2.1 / d τ.1 τ.2.1 + Δ' τ.2.1 τ.2.2 / d τ.2.1 τ.2.2 +
        Δ' τ.2.2 τ.1 / d τ.2.2 τ.1 := by
    rintro ⟨i, j, k⟩ hτ
    have hτ' := (mem_filter.mp hτ).2
    have h1 := bipEntropyDrop_le_of_refines
      (fun (x : {v // v ∈ Vpart i}) (y : {v // v ∈ Vpart j}) => H.Adj x.1 y.1)
      (p₁ (i, j, k)) (p₂ (i, j, k)) (fun x => c' x.1) (fun y => c' y.1)
      (fun idx => ((eCode.symm idx).2 (j, k)).1)
      (fun idx => ((eCode.symm idx).2 (i, k)).2.1)
      (fun ⟨x, hx⟩ => by
        have hcx : c x = i := (mem_filter.mp hx).2
        rw [show eCode.symm (c' x) = c'₀ x from eCode.symm_apply_apply _]
        subst hcx; exact congrArg (p₁ (c x, j, k)) (Subtype.ext rfl))
      (fun ⟨y, hy⟩ => by
        have hcy : c y = j := (mem_filter.mp hy).2
        rw [show eCode.symm (c' y) = c'₀ y from eCode.symm_apply_apply _]
        subst hcy; exact congrArg (p₂ (i, c y, k)) (Subtype.ext rfl))
    have h2 := bipEntropyDrop_le_of_refines
      (fun (y : {v // v ∈ Vpart j}) (z : {v // v ∈ Vpart k}) => H.Adj y.1 z.1)
      (p₂ (i, j, k)) (p₃ (i, j, k)) (fun y => c' y.1) (fun z => c' z.1)
      (fun idx => ((eCode.symm idx).2 (i, k)).2.1)
      (fun idx => ((eCode.symm idx).2 (i, j)).2.2)
      (fun ⟨y, hy⟩ => by
        have hcy : c y = j := (mem_filter.mp hy).2
        rw [show eCode.symm (c' y) = c'₀ y from eCode.symm_apply_apply _]
        subst hcy; exact congrArg (p₂ (i, c y, k)) (Subtype.ext rfl))
      (fun ⟨z, hz⟩ => by
        have hcz : c z = k := (mem_filter.mp hz).2
        rw [show eCode.symm (c' z) = c'₀ z from eCode.symm_apply_apply _]
        subst hcz; exact congrArg (p₃ (i, j, c z)) (Subtype.ext rfl))
    have h3 := bipEntropyDrop_le_of_refines
      (fun (z : {v // v ∈ Vpart k}) (x : {v // v ∈ Vpart i}) => H.Adj z.1 x.1)
      (p₃ (i, j, k)) (p₁ (i, j, k)) (fun z => c' z.1) (fun x => c' x.1)
      (fun idx => ((eCode.symm idx).2 (i, j)).2.2)
      (fun idx => ((eCode.symm idx).2 (j, k)).1)
      (fun ⟨z, hz⟩ => by
        have hcz : c z = k := (mem_filter.mp hz).2
        rw [show eCode.symm (c' z) = c'₀ z from eCode.symm_apply_apply _]
        subst hcz; exact congrArg (p₃ (i, j, c z)) (Subtype.ext rfl))
      (fun ⟨x, hx⟩ => by
        have hcx : c x = i := (mem_filter.mp hx).2
        rw [show eCode.symm (c' x) = c'₀ x from eCode.symm_apply_apply _]
        subst hcx; exact congrArg (p₁ (c x, j, k)) (Subtype.ext rfl))
    have hd1 : 0 < d i j := lt_of_lt_of_le (by positivity) hτ'.1
    have hd2 : 0 < d j k := lt_of_lt_of_le (by positivity) hτ'.2.1
    have hd3 : 0 < d k i := lt_of_lt_of_le (by positivity) hτ'.2.2.1
    have hsp := hp_spec (i, j, k) hτ
    have q1 := div_le_div_of_nonneg_right h1 hd1.le
    have q2 := div_le_div_of_nonneg_right h2 hd2.le
    have q3 := div_le_div_of_nonneg_right h3 hd3.le
    linarith only [hsp, q1, q2, q3]
  refine ⟨m', c', proj, hm'_pos, hm'_eq.le, hproj, fun i j k h1 h2 h3 h4 h5 h6 => ?_⟩
  exact hΔ'_heavy (i, j, k) (mem_filter.mpr ⟨mem_univ _, h1, h2, h3, h4, h5, h6⟩)

/-- In an edge-disjoint-triangle graph, every subset of triangles that each contain a directed edge
from `E` has size at most `|E|`. -/
private theorem card_tri_filter_le_edges {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.EdgeDisjointTriangles) (E : Finset (V × V)) :
    ((H.cliqueFinset 3).filter fun T => ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ (u, v) ∈ E).card ≤ E.card := by
  classical
  let S := (H.cliqueFinset 3).filter fun T => ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ (u, v) ∈ E
  have hpick : ∀ T : Finset V, T ∈ S →
      ∃ e : V × V, e.1 ∈ T ∧ e.2 ∈ T ∧ e.1 ≠ e.2 ∧ e ∈ E := fun T hT => by
    obtain ⟨u, hu, v, hv, huv, he⟩ := (mem_filter.mp hT).2
    exact ⟨(u, v), hu, hv, huv, he⟩
  let pick (T : Finset V) : V × V :=
    if h : T ∈ S then Classical.choose (hpick T h) else (Classical.arbitrary V,
      Classical.arbitrary V)
  have hspec : ∀ T ∈ S, (pick T).1 ∈ T ∧ (pick T).2 ∈ T ∧ (pick T).1 ≠ (pick T).2 ∧ pick T ∈ E :=
    fun T hT => by simpa [pick, hT] using Classical.choose_spec (hpick T hT)
  refine Finset.card_le_card_of_injOn pick (fun T hT => (hspec T hT).2.2.2) ?_
  intro T₁ hT₁ T₂ hT₂ hEq
  have h1 := hspec T₁ hT₁
  have h2 := hspec T₂ hT₂
  have heq1 : (pick T₁).1 = (pick T₂).1 := congrArg Prod.fst hEq
  have heq2 : (pick T₁).2 = (pick T₂).2 := congrArg Prod.snd hEq
  have hsub := SimpleGraph.edgeDisjointTriangles_iff_mem_sym2_subsingleton.mp
    hH (e := s((pick T₁).1, (pick T₁).2)) (by simp [h1.2.2.1])
  exact hsub ⟨SimpleGraph.mem_cliqueFinset_iff.mp (Finset.filter_subset _ _ hT₁),
      by simp [Finset.mem_sym2_iff, h1.1, h1.2.1]⟩
    ⟨SimpleGraph.mem_cliqueFinset_iff.mp (Finset.filter_subset _ _ hT₂),
      by simp [Finset.mem_sym2_iff, heq1 ▸ h2.1, heq2 ▸ h2.2.1]⟩

/-- When `E` is symmetric (`(u, v) ∈ E → (v, u) ∈ E`), each triangle in an edge-disjoint-triangle
graph containing an edge of `E` accounts for two distinct directed edges of `E`. -/
private theorem two_mul_card_tri_filter_le_sym_edges {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.EdgeDisjointTriangles)
    (E : Finset (V × V)) (hsym : ∀ e ∈ E, (e.2, e.1) ∈ E) :
    2 * ((H.cliqueFinset 3).filter fun T => ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ (u, v) ∈ E).card ≤
      E.card := by
  classical
  let S := (H.cliqueFinset 3).filter fun T => ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ (u, v) ∈ E
  have hpick : ∀ T : Finset V, T ∈ S →
      ∃ e : V × V, e.1 ∈ T ∧ e.2 ∈ T ∧ e.1 ≠ e.2 ∧ e ∈ E := fun T hT => by
    obtain ⟨u, hu, v, hv, huv, he⟩ := (mem_filter.mp hT).2
    exact ⟨(u, v), hu, hv, huv, he⟩
  have hex_pick : ∃ pick : Finset V → V × V,
      ∀ T ∈ S, (pick T).1 ∈ T ∧ (pick T).2 ∈ T ∧ (pick T).1 ≠ (pick T).2 ∧ pick T ∈ E :=
    ⟨fun T => if h : T ∈ S then Classical.choose (hpick T h)
      else (Classical.arbitrary V, Classical.arbitrary V),
      fun T hT => by simp only [hT, ↓reduceDIte]; exact Classical.choose_spec (hpick T hT)⟩
  obtain ⟨pick, hspec⟩ := hex_pick
  let emb : Bool × {T // T ∈ S} → V × V := fun p =>
    if p.1 then pick p.2.1 else ((pick p.2.1).2, (pick p.2.1).1)
  have hmaps : ∀ p : Bool × {T // T ∈ S}, emb p ∈ E := by
    rintro ⟨b, T, hT⟩
    have hs := hspec T hT
    cases b
    · exact hsym _ hs.2.2.2
    · exact hs.2.2.2
  have hinj : Function.Injective emb := by
    rintro ⟨b₁, T₁, hT₁⟩ ⟨b₂, T₂, hT₂⟩ hEq
    have hs₁ := hspec T₁ hT₁
    have hs₂ := hspec T₂ hT₂
    have hsym2 : s((pick T₁).1, (pick T₁).2) = s((pick T₂).1, (pick T₂).2) := by
      cases b₁ <;> cases b₂ <;> simp only [emb, ↓reduceIte, Bool.false_eq_true] at hEq
      · have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
        dsimp only at h1 h2; rw [h2, h1]
      · have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
        dsimp only at h1 h2; rw [Sym2.eq_swap, h1, h2]
      · have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
        dsimp only at h1 h2; rw [h1, h2, Sym2.eq_swap]
      · rw [hEq]
    have hsub := SimpleGraph.edgeDisjointTriangles_iff_mem_sym2_subsingleton.mp
      hH (e := s((pick T₁).1, (pick T₁).2)) (by simp [hs₁.2.2.1])
    have hTeq : T₁ = T₂ :=
      hsub ⟨SimpleGraph.mem_cliqueFinset_iff.mp (Finset.filter_subset _ _ hT₁),
          by simp [Finset.mem_sym2_iff, hs₁.1, hs₁.2.1]⟩
        ⟨SimpleGraph.mem_cliqueFinset_iff.mp (Finset.filter_subset _ _ hT₂),
          by rw [hsym2]; simp [Finset.mem_sym2_iff, hs₂.1, hs₂.2.1]⟩
    subst hTeq
    cases b₁ <;> cases b₂
    · rfl
    · simp only [emb, Bool.false_eq_true, ↓reduceIte] at hEq
      exact absurd (congrArg Prod.fst hEq).symm hs₁.2.2.1
    · simp only [emb, Bool.false_eq_true, ↓reduceIte] at hEq
      exact absurd (congrArg Prod.fst hEq) hs₁.2.2.1
    · rfl
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Bool × {T // T ∈ S})))
    emb (fun p _ => hmaps p) (fun _ _ _ _ h => hinj h)
  simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] using hcard

/-- One step of Fox's outer partition refinement on a locally linear graph `H` with `t ≥ 1`
triangles (`ε = t / n^2`): either `n ≤ 2^40 * m / ε^4`, or there is a refinement into at most
`m * K^(3 m^2)` parts (`K = 2^(⌈256 / ε^2⌉ + 1)`) dropping `bipPartEntropy H.Adj` by at least
`ε / 2^47`. -/
theorem fox_outer_refinement_step {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.LocallyLinear)
    (ht_pos : 1 ≤ (H.cliqueFinset 3).card) {m : ℕ} (hm : 1 ≤ m) (c : V → Fin m) :
    let n : ℝ := (Fintype.card V : ℝ)
    let ε : ℝ := ((H.cliqueFinset 3).card : ℝ) / n ^ 2
    let K : ℕ := 2 ^ (Nat.ceil (256 / ε ^ 2) + 1)
    n ≤ (2 : ℝ) ^ (40 : ℕ) * (m : ℝ) / ε ^ 4 ∨
    ∃ (m' : ℕ) (c' : V → Fin m'), 1 ≤ m' ∧ m' ≤ m * K ^ (3 * m ^ 2) ∧
      bipPartEntropy H.Adj c' c' ≤ bipPartEntropy H.Adj c c - (1 / (2 : ℝ) ^ (47 : ℕ)) * ε := by
  classical
  dsimp only
  set t : ℕ := (H.cliqueFinset 3).card
  set n : ℝ := (Fintype.card V : ℝ)
  have hV_ge3 : 3 ≤ Fintype.card V := by
    obtain ⟨T, hT⟩ := Finset.card_pos.mp ht_pos
    have hcard3 : T.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp hT).2
    exact hcard3 ▸ Finset.card_le_univ T
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast (by omega : 0 < Fintype.card V)
  set ε : ℝ := (t : ℝ) / n ^ 2
  have ht_posR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hε_pos : 0 < ε := div_pos ht_posR (sq_pos_of_pos hn_pos)
  set K : ℕ := 2 ^ (Nat.ceil (256 / ε ^ 2) + 1)
  by_cases hstop : n ≤ (2 : ℝ) ^ (40 : ℕ) * (m : ℝ) / ε ^ 4
  · exact Or.inl hstop
  push Not at hstop
  right
  obtain ⟨m', c', proj, hm'_pos, hm'_le, hproj, hHeavy_drop⟩ :=
    fox_outer_refinement_build H hH ht_pos hm c hstop
  let Vpart (i : Fin m) : Finset V := Finset.univ.filter fun v => c v = i
  let d (i j : Fin m) : ℝ := bipDensity H.Adj (Vpart i) (Vpart j)
  let Δ' (i j : Fin m) : ℝ :=
    bipEntropyDrop (fun (x : {v // v ∈ Vpart i}) (y : {v // v ∈ Vpart j}) => H.Adj x.1 y.1)
      (fun x => c' x.1) (fun y => c' y.1)
  have hΔ'_nonneg : ∀ i j, 0 ≤ Δ' i j := fun i j => bipEntropyDrop_nonneg _ _ _
  let Heavy : Finset (Fin m × Fin m × Fin m) :=
    Finset.univ.filter fun τ =>
      ε / 4 ≤ d τ.1 τ.2.1 ∧ ε / 4 ≤ d τ.2.1 τ.2.2 ∧ ε / 4 ≤ d τ.2.2 τ.1 ∧
      ε / (16 * (m : ℝ)) * n ≤ ((Vpart τ.1).card : ℝ) ∧
      ε / (16 * (m : ℝ)) * n ≤ ((Vpart τ.2.1).card : ℝ) ∧
      ε / (16 * (m : ℝ)) * n ≤ ((Vpart τ.2.2).card : ℝ)
  have hΔ'_heavy : ∀ τ ∈ Heavy,
      (1 / (2 : ℝ) ^ (45 : ℕ)) ≤
        Δ' τ.1 τ.2.1 / d τ.1 τ.2.1 + Δ' τ.2.1 τ.2.2 / d τ.2.1 τ.2.2 +
        Δ' τ.2.2 τ.1 / d τ.2.2 τ.1 := fun ⟨i, j, k⟩ hτ => by
    have hτ' := (mem_filter.mp hτ).2
    exact hHeavy_drop i j k hτ'.1 hτ'.2.1 hτ'.2.2.1 hτ'.2.2.2.1 hτ'.2.2.2.2.1 hτ'.2.2.2.2.2
  -- Count surviving triangles (all 3 pairs dense and all 3 parts non-tiny): at least `(3/4) * t`.
  let BadSparseE : Finset (V × V) :=
    Finset.univ.filter fun e => H.Adj e.1 e.2 ∧ d (c e.1) (c e.2) < ε / 4
  let BadTinyE : Finset (V × V) :=
    Finset.univ.filter fun e => H.Adj e.1 e.2 ∧ ((Vpart (c e.1)).card : ℝ) < ε / (16 * (m : ℝ)) * n
  have hSparse_card : (BadSparseE.card : ℝ) ≤ (ε / 4) * n ^ 2 := by
    have hfib : BadSparseE.card =
        ∑ p : Fin m × Fin m,
          if d p.1 p.2 < ε / 4 then bipEdgeCount H.Adj (Vpart p.1) (Vpart p.2) else 0 := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun e : V × V => (c e.1, c e.2))
        (t := (Finset.univ : Finset (Fin m × Fin m))) (fun _ _ => mem_univ _)]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
      split_ifs with hdlt
      · refine card_eq_bipEdgeCount H.Adj (Vpart i) (Vpart j) _ fun ⟨u, v⟩ => ?_
        simp only [BadSparseE, Vpart, mem_filter, mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨huv, _⟩, rfl, rfl⟩; exact ⟨rfl, rfl, huv⟩
        · rintro ⟨rfl, rfl, huv⟩; exact ⟨⟨huv, hdlt⟩, rfl, rfl⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨u, v⟩ huv hEq
        have h1 := (Prod.mk.injEq .. ▸ hEq).1
        have h2 := (Prod.mk.injEq .. ▸ hEq).2
        subst h1; subst h2
        exact hdlt (mem_filter.mp huv).2.2
    rw [hfib, Nat.cast_sum]
    calc ∑ p : Fin m × Fin m,
            ((if d p.1 p.2 < ε / 4 then bipEdgeCount H.Adj (Vpart p.1) (Vpart p.2) else 0 : ℕ) : ℝ)
        ≤ ∑ p : Fin m × Fin m, (ε / 4) * ((Vpart p.1).card : ℝ) * ((Vpart p.2).card : ℝ) := by
          refine Finset.sum_le_sum fun ⟨i, j⟩ _ => ?_
          split_ifs with hdlt
          · rcases Nat.eq_zero_or_pos ((Vpart i).card * (Vpart j).card) with h0 | hpos
            · have he0 : bipEdgeCount H.Adj (Vpart i) (Vpart j) = 0 :=
                bipEdgeCount_eq_zero_of_card_mul_eq_zero H.Adj h0
              simp only [he0, Nat.cast_zero]; positivity
            · have hposR : (0 : ℝ) < ((Vpart i).card : ℝ) * ((Vpart j).card : ℝ) := by
                exact_mod_cast hpos
              have hd_eq : (bipEdgeCount H.Adj (Vpart i) (Vpart j) : ℝ) =
                  d i j * (((Vpart i).card : ℝ) * ((Vpart j).card : ℝ)) :=
                bipEdgeCount_eq_bipDensity_mul H.Adj
                  (fun h => by simp [h] at hpos) (fun h => by simp [h] at hpos)
              rw [hd_eq]
              nlinarith only [hdlt, hposR]
          · simp only [Nat.cast_zero]; positivity
      _ = ∑ i : Fin m, ∑ j : Fin m,
            (ε / 4) * ((Vpart i).card : ℝ) * ((Vpart j).card : ℝ) := Fintype.sum_prod_type _
      _ = ∑ i : Fin m, ((ε / 4) * ((Vpart i).card : ℝ)) *
            ∑ j : Fin m, ((Vpart j).card : ℝ) :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
      _ = (∑ i : Fin m, (ε / 4) * ((Vpart i).card : ℝ)) *
            ∑ j : Fin m, ((Vpart j).card : ℝ) := (Finset.sum_mul ..).symm
      _ = (ε / 4) * (∑ i : Fin m, ((Vpart i).card : ℝ)) *
            (∑ j : Fin m, ((Vpart j).card : ℝ)) := by rw [← Finset.mul_sum]
      _ = (ε / 4) * n ^ 2 := by
          have hsumV : ∑ i : Fin m, ((Vpart i).card : ℝ) = n := by
            have hnat : ∑ i : Fin m, (Vpart i).card = Fintype.card V := by
              simpa [Vpart, Finset.card_univ] using
                (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
                  (t := Finset.univ) (f := c) fun _ _ => mem_univ _).symm
            dsimp only [n]
            exact_mod_cast hnat
          rw [hsumV]; ring
  have hTiny_card : (BadTinyE.card : ℝ) ≤ (ε / 16) * n ^ 2 := by
    have hfib : BadTinyE.card ≤
        ∑ i : Fin m,
          if ((Vpart i).card : ℝ) < ε / (16 * (m : ℝ)) * n then
            (Vpart i).card * Fintype.card V
          else 0 := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun e : V × V => c e.1)
        (t := (Finset.univ : Finset (Fin m))) (fun _ _ => mem_univ _)]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with htlt
      · rw [← Finset.card_univ (α := V), ← Finset.card_product]
        refine Finset.card_le_card fun ⟨u, v⟩ h => ?_
        rw [mem_filter] at h
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h.2⟩, mem_univ _⟩
      · have hemp : (BadTinyE.filter fun e => c e.1 = i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro e he hEq
          have hlt := (mem_filter.mp he).2.2
          rw [hEq] at hlt
          exact htlt hlt
        simp [hemp]
    have hleR : (BadTinyE.card : ℝ) ≤
        ∑ i : Fin m,
          if ((Vpart i).card : ℝ) < ε / (16 * (m : ℝ)) * n then
            ((Vpart i).card : ℝ) * n
          else 0 := by
      calc (BadTinyE.card : ℝ)
          ≤ ∑ i : Fin m,
              ((if ((Vpart i).card : ℝ) < ε / (16 * (m : ℝ)) * n then
                (Vpart i).card * Fintype.card V else 0 : ℕ) : ℝ) := by exact_mod_cast hfib
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp [n]
    refine hleR.trans ?_
    calc ∑ i : Fin m,
            (if ((Vpart i).card : ℝ) < ε / (16 * (m : ℝ)) * n then
              ((Vpart i).card : ℝ) * n else 0)
        ≤ ∑ _i : Fin m, (ε / (16 * (m : ℝ)) * n) * n := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with hlt
          · exact mul_le_mul_of_nonneg_right hlt.le hn_pos.le
          · positivity
      _ = (m : ℝ) * ((ε / (16 * (m : ℝ)) * n) * n) := by simp [nsmul_eq_mul]
      _ = (ε / 16) * n ^ 2 := by
          have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          field_simp [hm0]
  -- Assign to every triangle `T ∈ H.cliqueFinset 3` an ordered triple `(x, y, z)` of its 3
  -- vertices.
  have htri_verts : ∀ T ∈ H.cliqueFinset 3,
      ∃ x y z : V, T = {x, y, z} ∧ H.Adj x y ∧ H.Adj y z ∧ H.Adj z x := by
    intro T hT
    rcases SimpleGraph.mem_cliqueFinset_iff.mp hT with ⟨hcl, hcard⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
    exact ⟨x, y, z, rfl, hcl (by simp) (by simp) hxy, hcl (by simp) (by simp) hyz,
      hcl (by simp) (by simp) hxz.symm⟩
  -- Define GOOD pairs `(i, j)` where `Δ' i j ≥ (1 / (3 * 2^45)) * d i j`.
  let GoodPair (i j : Fin m) : Prop :=
    (1 / (3 * (2 : ℝ) ^ (45 : ℕ))) * d i j ≤ Δ' i j
  let GoodE : Finset (V × V) :=
    Finset.univ.filter fun e => H.Adj e.1 e.2 ∧ GoodPair (c e.1) (c e.2)
  -- Every triangle in `H.cliqueFinset 3` either has a sparse edge, a tiny-part edge, or a good
  -- edge!
  let BadTriSparse : Finset (Finset V) :=
    (H.cliqueFinset 3).filter fun T => ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ (u, v) ∈ BadSparseE
  let BadTriTiny : Finset (Finset V) :=
    (H.cliqueFinset 3).filter fun T => ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ (u, v) ∈ BadTinyE
  let GoodTri : Finset (Finset V) :=
    (H.cliqueFinset 3).filter fun T => ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ (u, v) ∈ GoodE
  have htri_cover : H.cliqueFinset 3 ⊆ BadTriSparse ∪ BadTriTiny ∪ GoodTri := by
    intro T hT
    obtain ⟨x, y, z, rfl, hxy, hyz, hzx⟩ := htri_verts T hT
    by_cases hsp : (x, y) ∈ BadSparseE ∨ (y, z) ∈ BadSparseE ∨ (z, x) ∈ BadSparseE
    · refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hT, ?_⟩))
      rcases hsp with h | h | h
      · exact ⟨x, by simp, y, by simp, hxy.ne, h⟩
      · exact ⟨y, by simp, z, by simp, hyz.ne, h⟩
      · exact ⟨z, by simp, x, by simp, hzx.ne, h⟩
    by_cases hti : (x, y) ∈ BadTinyE ∨ (y, z) ∈ BadTinyE ∨ (z, x) ∈ BadTinyE
    · refine mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hT, ?_⟩))
      rcases hti with h | h | h
      · exact ⟨x, by simp, y, by simp, hxy.ne, h⟩
      · exact ⟨y, by simp, z, by simp, hyz.ne, h⟩
      · exact ⟨z, by simp, x, by simp, hzx.ne, h⟩
    -- Otherwise `(c x, c y, c z) ∈ Heavy`, so at least one of its 3 edges is in `GoodE`!
    push Not at hsp hti
    have hτ : (c x, c y, c z) ∈ Heavy := by
      simp only [BadSparseE, BadTinyE, mem_filter, mem_univ, true_and, not_and, not_lt] at hsp hti
      exact mem_filter.mpr ⟨mem_univ _, hsp.1 hxy, hsp.2.1 hyz, hsp.2.2 hzx,
        hti.1 hxy, hti.2.1 hyz, hti.2.2 hzx⟩
    have hsum := hΔ'_heavy (c x, c y, c z) hτ
    have hτ' := (mem_filter.mp hτ).2
    have hgood : GoodPair (c x) (c y) ∨ GoodPair (c y) (c z) ∨ GoodPair (c z) (c x) := by
      by_contra hnone
      push Not at hnone
      simp only [GoodPair, not_le] at hnone
      have hd1 : 0 < d (c x) (c y) := lt_of_lt_of_le (by positivity) hτ'.1
      have hd2 : 0 < d (c y) (c z) := lt_of_lt_of_le (by positivity) hτ'.2.1
      have hd3 : 0 < d (c z) (c x) := lt_of_lt_of_le (by positivity) hτ'.2.2.1
      have q1 : Δ' (c x) (c y) / d (c x) (c y) < 1 / (3 * (2 : ℝ) ^ (45 : ℕ)) :=
        (div_lt_iff₀ hd1).mpr (by linarith [hnone.1])
      have q2 : Δ' (c y) (c z) / d (c y) (c z) < 1 / (3 * (2 : ℝ) ^ (45 : ℕ)) :=
        (div_lt_iff₀ hd2).mpr (by linarith [hnone.2.1])
      have q3 : Δ' (c z) (c x) / d (c z) (c x) < 1 / (3 * (2 : ℝ) ^ (45 : ℕ)) :=
        (div_lt_iff₀ hd3).mpr (by linarith only [hnone.2.2])
      linarith only [hsum, q1, q2, q3]
    refine mem_union_right _ (mem_filter.mpr ⟨hT, ?_⟩)
    rcases hgood with h | h | h
    · exact ⟨x, by simp, y, by simp, hxy.ne, mem_filter.mpr ⟨mem_univ _, hxy, h⟩⟩
    · exact ⟨y, by simp, z, by simp, hyz.ne, mem_filter.mpr ⟨mem_univ _, hyz, h⟩⟩
    · exact ⟨z, by simp, x, by simp, hzx.ne, mem_filter.mpr ⟨mem_univ _, hzx, h⟩⟩
  -- Since `BadSparseE` is symmetric, each triangle in `BadTriSparse` contributes 2 directed edges.
  have hBadSparse_le : 2 * BadTriSparse.card ≤ BadSparseE.card := by
    have hsym_d : ∀ i j : Fin m, d i j = d j i := fun i j =>
      bipDensity_symm H.Adj (fun _ _ h => h.symm) (Vpart i) (Vpart j)
    exact two_mul_card_tri_filter_le_sym_edges hH.edgeDisjointTriangles BadSparseE fun e he => by
      have he' := (mem_filter.mp he).2
      exact mem_filter.mpr ⟨mem_univ _, he'.1.symm, by rw [hsym_d]; exact he'.2⟩
  have hBadTiny_le : BadTriTiny.card ≤ BadTinyE.card :=
    card_tri_filter_le_edges hH.edgeDisjointTriangles BadTinyE
  have hGood_le : GoodTri.card ≤ GoodE.card :=
    card_tri_filter_le_edges hH.edgeDisjointTriangles GoodE
  have hGoodE_ge : (3 / 4 : ℝ) * (ε * n ^ 2) ≤ (GoodE.card : ℝ) := by
    have hcov_card : t ≤ BadTriSparse.card + BadTriTiny.card + GoodTri.card := by
      have h1 := Finset.card_le_card htri_cover
      have h2 := Finset.card_union_le (BadTriSparse ∪ BadTriTiny) GoodTri
      have h3 := Finset.card_union_le BadTriSparse BadTriTiny
      omega
    have hcovR : (t : ℝ) ≤
      (BadTriSparse.card : ℝ) + (BadTriTiny.card : ℝ) + (GoodTri.card : ℝ) := by
      exact_mod_cast hcov_card
    have h1 : 2 * (BadTriSparse.card : ℝ) ≤ (BadSparseE.card : ℝ) := by exact_mod_cast hBadSparse_le
    have h2 : (BadTriTiny.card : ℝ) ≤ (BadTinyE.card : ℝ) := by exact_mod_cast hBadTiny_le
    have h3 : (GoodTri.card : ℝ) ≤ (GoodE.card : ℝ) := by exact_mod_cast hGood_le
    have ht_eq : (t : ℝ) = ε * n ^ 2 := (div_mul_cancel₀ _ (sq_pos_of_pos hn_pos).ne').symm
    linarith only [hcovR, h1, h2, h3, hSparse_card, hTiny_card, ht_eq]
  -- Translate `|GoodE| ≥ (3/4) ε n^2` into `bipPartEntropy H.Adj c c - bipPartEntropy H.Adj c' c' ≥
  -- ε / 2^47`.
  have hdrop_ge : (1 / (2 : ℝ) ^ (47 : ℕ)) * ε ≤
      bipPartEntropy H.Adj c c - bipPartEntropy H.Adj c' c' := by
    rw [bipPartEntropy_sub_eq_sum_drop H.Adj c c' proj hproj]
    have hfib_good : (GoodE.card : ℝ) =
        ∑ i : Fin m, ∑ j : Fin m,
          if GoodPair i j then (bipEdgeCount H.Adj (Vpart i) (Vpart j) : ℝ) else 0 := by
      have hnat : GoodE.card =
          ∑ p : Fin m × Fin m,
            if GoodPair p.1 p.2 then bipEdgeCount H.Adj (Vpart p.1) (Vpart p.2) else 0 := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun e : V × V => (c e.1, c e.2))
          (t := (Finset.univ : Finset (Fin m × Fin m))) (fun _ _ => mem_univ _)]
        refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
        split_ifs with hg
        · refine card_eq_bipEdgeCount H.Adj (Vpart i) (Vpart j) _ fun ⟨u, v⟩ => ?_
          simp only [GoodE, Vpart, mem_filter, mem_univ, true_and, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨huv, _⟩, rfl, rfl⟩; exact ⟨rfl, rfl, huv⟩
          · rintro ⟨rfl, rfl, huv⟩; exact ⟨⟨huv, hg⟩, rfl, rfl⟩
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro ⟨u, v⟩ huv hEq
          have h1 := (Prod.mk.injEq .. ▸ hEq).1
          have h2 := (Prod.mk.injEq .. ▸ hEq).2
          subst h1; subst h2
          exact hg (mem_filter.mp huv).2.2
      rw [hnat, Fintype.sum_prod_type, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have hterm_ge : ∀ i j : Fin m,
        (1 / (3 * (2 : ℝ) ^ (45 : ℕ))) *
          (if GoodPair i j then (bipEdgeCount H.Adj (Vpart i) (Vpart j) : ℝ) else 0) / n ^ 2 ≤
        ((Vpart i).card : ℝ) * ((Vpart j).card : ℝ) / (n * n) * Δ' i j := by
      intro i j
      split_ifs with hg
      · rcases Nat.eq_zero_or_pos ((Vpart i).card * (Vpart j).card) with h0 | hpos
        · have he0 : bipEdgeCount H.Adj (Vpart i) (Vpart j) = 0 :=
            bipEdgeCount_eq_zero_of_card_mul_eq_zero H.Adj h0
          simp only [he0, Nat.cast_zero, mul_zero, zero_div]
          exact mul_nonneg (by positivity) (hΔ'_nonneg i j)
        · have hposR : (0 : ℝ) < ((Vpart i).card : ℝ) * ((Vpart j).card : ℝ) := by
            exact_mod_cast hpos
          have hd_eq : (bipEdgeCount H.Adj (Vpart i) (Vpart j) : ℝ) =
              d i j * (((Vpart i).card : ℝ) * ((Vpart j).card : ℝ)) :=
            bipEdgeCount_eq_bipDensity_mul H.Adj
              (fun h => by simp [h] at hpos) (fun h => by simp [h] at hpos)
          rw [hd_eq]
          have hrew : (1 / (3 * (2 : ℝ) ^ (45 : ℕ))) *
                (d i j * (((Vpart i).card : ℝ) * ((Vpart j).card : ℝ))) / n ^ 2 =
              ((Vpart i).card : ℝ) * ((Vpart j).card : ℝ) / (n * n) *
                ((1 / (3 * (2 : ℝ) ^ (45 : ℕ))) * d i j) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left hg (by positivity)
      · simp only [mul_zero, zero_div]
        exact mul_nonneg (by positivity) (hΔ'_nonneg i j)
    calc (1 / (2 : ℝ) ^ (47 : ℕ)) * ε
        = (1 / (3 * (2 : ℝ) ^ (45 : ℕ))) * ((3 / 4 : ℝ) * (ε * n ^ 2)) / n ^ 2 := by
            field_simp [hn_pos.ne']; ring
      _ ≤ (1 / (3 * (2 : ℝ) ^ (45 : ℕ))) * (GoodE.card : ℝ) / n ^ 2 := by gcongr
      _ = ∑ i : Fin m, ∑ j : Fin m,
            (1 / (3 * (2 : ℝ) ^ (45 : ℕ))) *
              (if GoodPair i j then
                (bipEdgeCount H.Adj (Vpart i) (Vpart j) : ℝ) else 0) / n ^ 2 := by
            rw [hfib_good, Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum, Finset.sum_div]
      _ ≤ ∑ i : Fin m, ∑ j : Fin m,
            ((Vpart i).card : ℝ) * ((Vpart j).card : ℝ) / (n * n) * Δ' i j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_ge i j
  refine ⟨m', c', hm'_pos, hm'_le, by linarith only [hdrop_ge]⟩

end OuterStep

end Papers.arxiv_2302_11476
