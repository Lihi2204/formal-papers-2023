module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Marc Kaufmann, David
   Munhá Correia, Kalina Petrova, Raphael Steiner, "Size‐Ramsey Numbers of Structurally Sparse
   Graphs", arXiv:2307.12028 (v2), https://arxiv.org/abs/2307.12028v2, DOI:
   https://doi.org/10.1002/rsa.70059. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12028.AppendixRegularityDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Bipartite Averaging, Degree Trimming, and Hypergeometric Chebyshev Bounds

This module provides the combinatorial averaging, logarithmic-power conversion, degree-trimming,
and hypergeometric second-moment helpers supporting the proof of Lemma A.3
(`\label{lem:regularity-inheritance}`, `main.tex`, lines 672–714)
under standard Lean axioms:

1. **Logarithmic and combinatorial averaging helpers**: `log_gt_one_of_three_le`,
   `c_pow_log_lt_mul_pow`, `exp_neg_mul_log_eq_rpow`, `nat_pow_le_exp_mul_log`,
   `card_powersetCard_mem_mul`, `exists_powersetCard_edgeDensity_ge`, and
   `exists_powersetCard_edgeDensity_lt`.
2. **Bipartite edge sets, right-neighborhoods, and unified bad predicates**: `bipartiteEdges`,
   `edgeCountOn`, `card_interedges_eq_edgeCountOn`, `rightNbr`, `isBadGen`,
   `card_interedges_eq_sum_left`, and `card_interedges_eq_sum_right`.
3. **Degree trimming and hypergeometric Chebyshev tail bounds**:
   `exists_trimmed_sparse_subpair`, `powersetCard_mem1`, `powersetCard_mem2`,
   `hypergeom_tail_exact`, and `bipartite_hypergeom_chebyshev`.
-/

public section

namespace Papers.arxiv_2307_12028

open Finset SimpleGraph

/-! ### 1. Combinatorial Averaging and Logarithmic Helpers -/

theorem log_gt_one_of_three_le {N : ℕ} (hN : 3 ≤ N) : 1 < Real.log (N : ℝ) := by
  simpa using Real.log_lt_log (Real.exp_pos 1)
    (Real.exp_one_lt_three.trans_le (by exact_mod_cast hN))

theorem c_pow_log_lt_mul_pow {Δ N : ℕ} (hΔ : 1 ≤ Δ) (hN : 3 ≤ N)
    {C p : ℝ} (hC : 0 < C) (hp : C * (Real.log (N : ℝ) / (N : ℝ)) ^ (1 / (Δ : ℝ)) < p) :
    C ^ Δ * Real.log (N : ℝ) < (N : ℝ) * p ^ Δ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdiv_pos : 0 < Real.log (N : ℝ) / (N : ℝ) :=
    div_pos (zero_lt_one.trans (log_gt_one_of_three_le hN)) hN_pos
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hpow := pow_lt_pow_left₀ hp (by positivity) (by omega : Δ ≠ 0)
  rw [mul_pow, ← Real.rpow_natCast ((Real.log (N : ℝ) / (N : ℝ)) ^ (1 / (Δ : ℝ))) Δ,
    ← Real.rpow_mul hdiv_pos.le, one_div_mul_cancel hΔ_pos.ne', Real.rpow_one,
    ← mul_div_assoc, div_lt_iff₀ hN_pos] at hpow
  linarith

theorem exp_neg_mul_log_eq_rpow {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    Real.exp (-(x * Real.log (N : ℝ))) = (N : ℝ) ^ (-x) := by
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (N : ℝ))]; congr 1; ring

theorem nat_pow_le_exp_mul_log {N m : ℕ} (hN : 1 ≤ N) :
    ((N ^ m : ℕ) : ℝ) ≤ Real.exp ((m : ℝ) * Real.log (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [Nat.cast_pow, Real.exp_nat_mul, Real.exp_log hN_pos]

theorem card_powersetCard_mem_mul {α : Type*} [DecidableEq α]
    {A : Finset α} {a : α} (ha : a ∈ A) {q : ℕ} (hq : 1 ≤ q) :
    #A * #{S ∈ A.powersetCard q | a ∈ S} = q * (#A).choose q := by
  have hbij : #{S ∈ A.powersetCard q | a ∈ S} = #((A.erase a).powersetCard (q - 1)) :=
    card_bij (fun S _ ↦ S.erase a)
      (fun S hS ↦ mem_powersetCard.mpr ⟨erase_subset_erase a
        (mem_powersetCard.mp (mem_filter.mp hS).1).1,
        by rw [card_erase_of_mem (mem_filter.mp hS).2,
          (mem_powersetCard.mp (mem_filter.mp hS).1).2]⟩)
      (fun S₁ h₁ S₂ h₂ hEq ↦ by
        rw [← insert_erase (mem_filter.mp h₁).2, hEq, insert_erase (mem_filter.mp h₂).2])
      (fun T hT ↦ ⟨insert a T, mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨ha, (mem_powersetCard.mp hT).1.trans (erase_subset a A)⟩,
         by rw [card_insert_of_notMem (fun h ↦ notMem_erase a A
           ((mem_powersetCard.mp hT).1 h)), (mem_powersetCard.mp hT).2]; omega⟩,
        mem_insert_self a T⟩,
        erase_insert (fun h ↦ notMem_erase a A ((mem_powersetCard.mp hT).1 h))⟩)
  rw [hbij, card_powersetCard, card_erase_of_mem ha]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (card_pos.mpr ⟨a, ha⟩)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hq
  rw [hn, hk, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_one_mul_choose_eq, mul_comm]

private lemma sum_powersetCard_interedges {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    (#A * #B) * ∑ P ∈ A.powersetCard q₁ ×ˢ B.powersetCard q₂, #(G.interedges P.1 P.2) =
      #(G.interedges A B) * (q₁ * (#A).choose q₁) * (q₂ * (#B).choose q₂) := by
  classical
  have hterm : ∀ P ∈ A.powersetCard q₁ ×ˢ B.powersetCard q₂, #(G.interedges P.1 P.2) =
      ∑ e ∈ G.interedges A B, (if e.1 ∈ P.1 then 1 else 0) * (if e.2 ∈ P.2 then 1 else 0) := by
    intro P hP
    have hsub₁ := (mem_powersetCard.mp (mem_product.mp hP).1).1
    have hsub₂ := (mem_powersetCard.mp (mem_product.mp hP).2).1
    have heq : G.interedges P.1 P.2 = {e ∈ G.interedges A B | e.1 ∈ P.1 ∧ e.2 ∈ P.2} := by
      ext e; rw [mem_filter, SimpleGraph.mem_interedges_iff G, SimpleGraph.mem_interedges_iff G]
      exact ⟨fun ⟨hu, hv, hadj⟩ ↦ ⟨⟨hsub₁ hu, hsub₂ hv, hadj⟩, hu, hv⟩,
        fun ⟨⟨_, _, hadj⟩, hu, hv⟩ ↦ ⟨hu, hv, hadj⟩⟩
    rw [heq, card_filter]; refine sum_congr rfl fun e _ ↦ ?_
    by_cases h1 : e.1 ∈ P.1 <;> by_cases h2 : e.2 ∈ P.2 <;> simp [h1, h2]
  rw [sum_congr rfl hterm, sum_comm, mul_sum]
  have heach : ∀ e ∈ G.interedges A B,
      (#A * #B) * ∑ P ∈ A.powersetCard q₁ ×ˢ B.powersetCard q₂,
          (if e.1 ∈ P.1 then 1 else 0) * (if e.2 ∈ P.2 then 1 else 0) =
        (q₁ * (#A).choose q₁) * (q₂ * (#B).choose q₂) := by
    rintro ⟨u, v⟩ he; rcases (SimpleGraph.mem_interedges_iff G).mp he with ⟨hu, hv, _⟩
    have hprod_sum : ∑ P ∈ A.powersetCard q₁ ×ˢ B.powersetCard q₂,
          (if u ∈ P.1 then 1 else 0) * (if v ∈ P.2 then 1 else 0) =
        #{S₁ ∈ A.powersetCard q₁ | u ∈ S₁} * #{S₂ ∈ B.powersetCard q₂ | v ∈ S₂} := by
      rw [sum_product]
      change ∑ x ∈ A.powersetCard q₁, ∑ y ∈ B.powersetCard q₂,
        (if u ∈ x then 1 else 0) * (if v ∈ y then 1 else 0) = _
      rw [← sum_mul_sum, card_filter, card_filter]
    rw [hprod_sum, show (#A * #B) * (#{S₁ ∈ A.powersetCard q₁ | u ∈ S₁} *
      #{S₂ ∈ B.powersetCard q₂ | v ∈ S₂}) = (#A * #{S₁ ∈ A.powersetCard q₁ | u ∈ S₁}) *
      (#B * #{S₂ ∈ B.powersetCard q₂ | v ∈ S₂}) by ring,
      card_powersetCard_mem_mul hu hq₁, card_powersetCard_mem_mul hv hq₂]
  rw [sum_congr rfl heach, sum_const, smul_eq_mul]; ring

theorem exists_powersetCard_edgeDensity_ge {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {q₁ q₂ : ℕ} {d : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₁A : q₁ ≤ #A) (hq₂ : 1 ≤ q₂) (hq₂B : q₂ ≤ #B)
    (hd : d ≤ (G.edgeDensity A B : ℝ)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, #A' = q₁ ∧ #B' = q₂ ∧ d ≤ (G.edgeDensity A' B' : ℝ) := by
  classical
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (hq₁.trans hq₁A)
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr (hq₂.trans hq₂B)
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂
  have hc₁_pos : (0 : ℝ) < ((#A).choose q₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hq₁A)
  have hc₂_pos : (0 : ℝ) < ((#B).choose q₂ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hq₂B)
  rw [SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_natCast, le_div_iff₀ (mul_pos hA_pos hB_pos)] at hd
  let Ω := A.powersetCard q₁ ×ˢ B.powersetCard q₂
  have hΩ_ne : Ω.Nonempty := card_pos.mp (by
    rw [card_product, card_powersetCard, card_powersetCard]
    exact Nat.mul_pos (Nat.choose_pos hq₁A) (Nat.choose_pos hq₂B))
  have hid : ((#A : ℝ) * (#B : ℝ)) * ∑ P ∈ Ω, (#(G.interedges P.1 P.2) : ℝ) =
      (#(G.interedges A B) : ℝ) * ((q₁ : ℝ) * ((#A).choose q₁ : ℝ)) *
        ((q₂ : ℝ) * ((#B).choose q₂ : ℝ)) := by
    exact_mod_cast sum_powersetCard_interedges G A B hq₁ hq₂
  have hsum_ge : ∑ _P ∈ Ω, d * ((q₁ : ℝ) * (q₂ : ℝ)) ≤ ∑ P ∈ Ω, (#(G.interedges P.1 P.2) : ℝ) := by
    rw [sum_const, nsmul_eq_mul, show (#Ω : ℝ) = ((#A).choose q₁ : ℝ) * ((#B).choose q₂ : ℝ) by
      simp [Ω]]
    have hmul := mul_le_mul_of_nonneg_right hd
      (mul_pos (mul_pos hq₁_pos hc₁_pos) (mul_pos hq₂_pos hc₂_pos)).le
    exact le_of_mul_le_mul_left (by linarith) (mul_pos hA_pos hB_pos)
  have hex : ∃ P ∈ Ω, d * ((q₁ : ℝ) * (q₂ : ℝ)) ≤ (#(G.interedges P.1 P.2) : ℝ) := by
    by_contra hall; push Not at hall; exact (sum_lt_sum_of_nonempty hΩ_ne hall).not_ge hsum_ge
  rcases hex with ⟨⟨A', B'⟩, hP, hle⟩
  rcases mem_powersetCard.mp (mem_product.mp hP).1 with ⟨hA'A, hA'c⟩
  rcases mem_powersetCard.mp (mem_product.mp hP).2 with ⟨hB'B, hB'c⟩
  refine ⟨A', hA'A, B', hB'B, hA'c, hB'c, ?_⟩
  rw [SimpleGraph.edgeDensity_def, hA'c, hB'c, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_natCast, le_div_iff₀ (mul_pos hq₁_pos hq₂_pos)]
  exact hle

theorem exists_powersetCard_edgeDensity_lt {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {q₁ q₂ : ℕ} {d : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₁A : q₁ ≤ #A) (hq₂ : 1 ≤ q₂) (hq₂B : q₂ ≤ #B)
    (hd : (G.edgeDensity A B : ℝ) < d) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, #A' = q₁ ∧ #B' = q₂ ∧ (G.edgeDensity A' B' : ℝ) < d := by
  classical
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (hq₁.trans hq₁A)
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr (hq₂.trans hq₂B)
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂
  have hc₁_pos : (0 : ℝ) < ((#A).choose q₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hq₁A)
  have hc₂_pos : (0 : ℝ) < ((#B).choose q₂ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hq₂B)
  rw [SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_natCast, div_lt_iff₀ (mul_pos hA_pos hB_pos)] at hd
  let Ω := A.powersetCard q₁ ×ˢ B.powersetCard q₂
  have hΩ_ne : Ω.Nonempty := card_pos.mp (by
    rw [card_product, card_powersetCard, card_powersetCard]
    exact Nat.mul_pos (Nat.choose_pos hq₁A) (Nat.choose_pos hq₂B))
  have hid : ((#A : ℝ) * (#B : ℝ)) * ∑ P ∈ Ω, (#(G.interedges P.1 P.2) : ℝ) =
      (#(G.interedges A B) : ℝ) * ((q₁ : ℝ) * ((#A).choose q₁ : ℝ)) *
        ((q₂ : ℝ) * ((#B).choose q₂ : ℝ)) := by
    exact_mod_cast sum_powersetCard_interedges G A B hq₁ hq₂
  have hsum_lt : ∑ P ∈ Ω, (#(G.interedges P.1 P.2) : ℝ) < ∑ _P ∈ Ω, d * ((q₁ : ℝ) * (q₂ : ℝ)) := by
    rw [sum_const, nsmul_eq_mul, show (#Ω : ℝ) = ((#A).choose q₁ : ℝ) * ((#B).choose q₂ : ℝ) by
      simp [Ω]]
    have hmul := mul_lt_mul_of_pos_right hd
      (mul_pos (mul_pos hq₁_pos hc₁_pos) (mul_pos hq₂_pos hc₂_pos))
    exact lt_of_mul_lt_mul_left (by linarith) (mul_pos hA_pos hB_pos).le
  have hex : ∃ P ∈ Ω, (#(G.interedges P.1 P.2) : ℝ) < d * ((q₁ : ℝ) * (q₂ : ℝ)) := by
    by_contra hall; push Not at hall; exact (sum_le_sum hall).not_gt hsum_lt
  rcases hex with ⟨⟨A', B'⟩, hP, hlt⟩
  rcases mem_powersetCard.mp (mem_product.mp hP).1 with ⟨hA'A, hA'c⟩
  rcases mem_powersetCard.mp (mem_product.mp hP).2 with ⟨hB'B, hB'c⟩
  refine ⟨A', hA'A, B', hB'B, hA'c, hB'c, ?_⟩
  rw [SimpleGraph.edgeDensity_def, hA'c, hB'c, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_natCast, div_lt_iff₀ (mul_pos hq₁_pos hq₂_pos)]
  exact hlt

/-! ### 2. Bipartite Edge Sets, Degree Trimming, and Hypergeometric Chebyshev Bounds -/

/-- Bipartite `Sym2` edge set between vertex subsets `X₀` and `Y₀`. -/
def bipartiteEdges {V : Type*} [DecidableEq V] (X₀ Y₀ : Finset V) : Finset (Sym2 V) :=
  (X₀ ×ˢ Y₀).image fun xy ↦ s(xy.1, xy.2)

/-- Definitional expansion of `bipartiteEdges`. -/
theorem bipartiteEdges_def {V : Type*} [DecidableEq V] (X₀ Y₀ : Finset V) :
    bipartiteEdges X₀ Y₀ = (X₀ ×ˢ Y₀).image fun xy ↦ s(xy.1, xy.2) := by rfl

/-- Membership characterization for `bipartiteEdges`. -/
@[simp]
theorem mem_bipartiteEdges_iff {V : Type*} [DecidableEq V] {X₀ Y₀ : Finset V} {e : Sym2 V} :
    e ∈ bipartiteEdges X₀ Y₀ ↔ ∃ x ∈ X₀, ∃ y ∈ Y₀, s(x, y) = e := by
  simp only [bipartiteEdges, mem_image, mem_product]
  exact ⟨fun ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ ↦ ⟨x, hx, y, hy, h⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨(x, y), ⟨hx, hy⟩, h⟩⟩

/-- Cardinality of `bipartiteEdges X₀ Y₀` for disjoint `X₀` and `Y₀`. -/
theorem card_bipartiteEdges {V : Type*} [DecidableEq V] {X₀ Y₀ : Finset V}
    (hd : Disjoint X₀ Y₀) : #(bipartiteEdges X₀ Y₀) = #X₀ * #Y₀ := by
  rw [bipartiteEdges, ← card_product]
  refine card_image_of_injOn fun ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hEq ↦ ?_
  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact False.elim (Finset.disjoint_left.mp hd (mem_product.mp h₁).1 (mem_product.mp h₂).2)

/-- Every edge in `bipartiteEdges X₀ Y₀` for disjoint `X₀, Y₀` is loop-free. -/
theorem bipartiteEdges_subset_top {V : Type*} [Fintype V] [DecidableEq V]
    {X₀ Y₀ : Finset V} (hd : Disjoint X₀ Y₀) :
    bipartiteEdges X₀ Y₀ ⊆ (⊤ : SimpleGraph V).edgeFinset := by
  intro e he; rcases mem_bipartiteEdges_iff.mp he with ⟨x, hx, y, hy, rfl⟩
  simpa [SimpleGraph.mem_edgeFinset] using show x ≠ y from fun hEq ↦
    Finset.disjoint_left.mp hd hx (hEq ▸ hy)

/-- Number of edges in `F : Finset (Sym2 V)` present in `G`. -/
noncomputable def edgeCountOn {V : Type*} (F : Finset (Sym2 V)) (G : SimpleGraph V) : ℕ :=
  by classical exact #{e ∈ F | (e : Sym2 V) ∈ G.edgeSet}

/-- Membership-counting expansion of `edgeCountOn`. -/
theorem edgeCountOn_eq_card_filter {V : Type*} (F : Finset (Sym2 V)) (G : SimpleGraph V)
    [DecidablePred fun e : Sym2 V ↦ e ∈ G.edgeSet] :
    edgeCountOn F G = #{e ∈ F | (e : Sym2 V) ∈ G.edgeSet} := by
  classical simp only [edgeCountOn]; convert rfl

/-- Interedge count between disjoint sets `X₀, Y₀` equals `edgeCountOn (bipartiteEdges X₀ Y₀) G`. -/
theorem card_interedges_eq_edgeCountOn {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X₀ Y₀ : Finset V} (hd : Disjoint X₀ Y₀) :
    #(G.interedges X₀ Y₀) = edgeCountOn (bipartiteEdges X₀ Y₀) G := by
  classical
  rw [edgeCountOn_eq_card_filter (F := bipartiteEdges X₀ Y₀) (G := G)]
  refine card_bij (fun (xy : V × V) _ ↦ s(xy.1, xy.2)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    rcases (SimpleGraph.mem_interedges_iff G).mp hxy with ⟨hx, hy, hadj⟩
    refine mem_filter.mpr ⟨mem_bipartiteEdges_iff.mpr ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [SimpleGraph.mem_edgeSet]; exact hadj
  · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hEq
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hd
        ((SimpleGraph.mem_interedges_iff G).mp h₁).1
        ((SimpleGraph.mem_interedges_iff G).mp h₂).2.1)
  · intro e he
    rcases mem_filter.mp he with ⟨heB, heG⟩
    rcases mem_bipartiteEdges_iff.mp heB with ⟨x, hx, y, hy, rfl⟩
    rw [SimpleGraph.mem_edgeSet] at heG
    exact ⟨(x, y), (SimpleGraph.mem_interedges_iff G).mpr ⟨hx, hy, heG⟩, rfl⟩

/-- Right-hand vertex set in one-sided (`twoSided = false`) or two-sided (`twoSided = true`)
neighborhood inheritance. -/
def rightNbr {V : Type*} [Fintype V] [DecidableEq V] (twoSided : Bool)
    (T : SimpleGraph V) [DecidableRel T.Adj] (x : V) (Z : Finset V) : Finset V :=
  if twoSided then T.neighborFinset x ∩ Z else Z

@[simp]
theorem rightNbr_false {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (x : V) (Z : Finset V) :
    rightNbr false T x Z = Z := by simp [rightNbr]

@[simp]
theorem rightNbr_true {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (x : V) (Z : Finset V) :
    rightNbr true T x Z = T.neighborFinset x ∩ Z := by simp [rightNbr]

theorem rightNbr_subset {V : Type*} [Fintype V] [DecidableEq V] (twoSided : Bool)
    (T : SimpleGraph V) [DecidableRel T.Adj] (x : V) (Z : Finset V) :
    rightNbr twoSided T x Z ⊆ Z := by cases twoSided <;> simp

theorem inter_rightNbr_eq {V : Type*} [Fintype V] [DecidableEq V] (twoSided : Bool)
    (T : SimpleGraph V) [DecidableRel T.Adj] (x : V) {Z' Z : Finset V} (hZ' : Z' ⊆ Z) :
    Z' ∩ rightNbr twoSided T x Z = rightNbr twoSided T x Z' := by
  cases twoSided
  · simpa using inter_eq_left.mpr hZ'
  · simp only [rightNbr_true]
    ext z; simp only [mem_inter]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, hZ' h2⟩⟩

/-- Unified Type-I / Type-II bad tripartite predicate indexed by `twoSided : Bool`. -/
def isBadGen {V : Type*} [Fintype V] [DecidableEq V] (twoSided : Bool)
    (T : SimpleGraph V) [DecidableRel T.Adj] (X Y Z : Finset V) (m₁ m₂ m₃ : ℕ)
    (α ε' ε μ η p : ℝ) : Prop :=
  if twoSided then IsBadTripartiteII T X Y Z m₁ m₂ m₃ α ε' ε μ η p
  else IsBadTripartiteI T X Y Z m₁ m₂ m₃ α ε' ε μ η p

@[simp]
theorem isBadGen_false {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (X Y Z : Finset V) (m₁ m₂ m₃ : ℕ)
    (α ε' ε μ η p : ℝ) :
    isBadGen false T X Y Z m₁ m₂ m₃ α ε' ε μ η p ↔
      IsBadTripartiteI T X Y Z m₁ m₂ m₃ α ε' ε μ η p := by simp [isBadGen]

@[simp]
theorem isBadGen_true {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (X Y Z : Finset V) (m₁ m₂ m₃ : ℕ)
    (α ε' ε μ η p : ℝ) :
    isBadGen true T X Y Z m₁ m₂ m₃ α ε' ε μ η p ↔
      IsBadTripartiteII T X Y Z m₁ m₂ m₃ α ε' ε μ η p := by simp [isBadGen]

theorem card_interedges_eq_sum_left {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (A B : Finset V) :
    #(T.interedges A B) = ∑ a ∈ A, #(T.neighborFinset a ∩ B) := by
  rw [T.interedges_def, card_filter, sum_product]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← card_filter]; exact congrArg card (by ext b; simp [and_comm])

theorem card_interedges_eq_sum_right {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (A B : Finset V) :
    #(T.interedges A B) = ∑ b ∈ B, #(T.neighborFinset b ∩ A) := by
  rw [T.interedges_def, card_filter, sum_product, sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← card_filter]; exact congrArg card (by ext a; simp [T.adj_comm, and_comm])

private lemma trim_sum_lt {α : Type*} {S : Finset α} (f : α → ℕ)
    {M : ℝ} (hM : 0 < M) (hsum : (∑ x ∈ S, (f x : ℝ)) < M * (#S : ℝ)) :
    ∃ S' ⊆ S, (∀ x ∈ S', (f x : ℝ) < 2 * M) ∧
      (#S : ℝ) / 2 < (#S' : ℝ) ∧ (∑ x ∈ S', (f x : ℝ)) < M * (#S' : ℝ) := by
  classical
  let S' := {x ∈ S | (f x : ℝ) < 2 * M}
  have hsub : S' ⊆ S := filter_subset _ S
  have hunion : S' ∪ (S \ S') = S := union_sdiff_of_subset hsub
  have hdisj : Disjoint S' (S \ S') := disjoint_sdiff_self_right
  have hc_add : (#S' : ℝ) + (#(S \ S') : ℝ) = (#S : ℝ) := by
    exact_mod_cast (card_union_of_disjoint hdisj).symm.trans (congrArg card hunion)
  have hsum_add : (∑ x ∈ S', (f x : ℝ)) + (∑ x ∈ S \ S', (f x : ℝ)) = ∑ x ∈ S, (f x : ℝ) := by
    rw [← sum_union hdisj, hunion]
  have hhi : 2 * M * (#(S \ S') : ℝ) ≤ ∑ x ∈ S \ S', (f x : ℝ) := by
    have hall : ∀ x ∈ S \ S', 2 * M ≤ (f x : ℝ) := fun x hx ↦ by
      rcases mem_sdiff.mp hx with ⟨hxS, hnx⟩
      by_contra hlt; push Not at hlt; exact hnx (mem_filter.mpr ⟨hxS, hlt⟩)
    simpa [sum_const, nsmul_eq_mul, mul_comm] using sum_le_sum hall
  have hnn : 0 ≤ ∑ x ∈ S', (f x : ℝ) := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hnn_sd : 0 ≤ (#(S \ S') : ℝ) := Nat.cast_nonneg _
  have hsum_bd : (∑ x ∈ S', (f x : ℝ)) + 2 * M * (#(S \ S') : ℝ) <
      M * (#S' : ℝ) + M * (#(S \ S') : ℝ) := by
    have hlt1 : (∑ x ∈ S', (f x : ℝ)) + 2 * M * (#(S \ S') : ℝ) ≤
        ∑ x ∈ S, (f x : ℝ) := by linarith
    have hlt2 : M * (#S : ℝ) = M * (#S' : ℝ) + M * (#(S \ S') : ℝ) := by
      rw [← hc_add]; ring
    linarith
  refine ⟨S', hsub, fun x hx ↦ (mem_filter.mp hx).2, ?_, ?_⟩
  · have hlt : M * (2 * (#(S \ S') : ℝ)) < M * (#S : ℝ) := by
      have : M * (2 * (#(S \ S') : ℝ)) ≤ (∑ x ∈ S', (f x : ℝ)) + 2 * M * (#(S \ S') : ℝ) := by
        linarith
      linarith [show M * (#S' : ℝ) + M * (#(S \ S') : ℝ) = M * (#S : ℝ) by rw [← hc_add]; ring]
    have h2 : 2 * (#(S \ S') : ℝ) < (#S : ℝ) := lt_of_mul_lt_mul_left hlt hM.le
    linarith
  · have hlt : M * (#(S \ S') : ℝ) ≤ 2 * M * (#(S \ S') : ℝ) := by
      nlinarith [hM.le, hnn_sd]
    linarith

theorem exists_trimmed_sparse_subpair {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {Y₁ Z₁ : Finset V} {d : ℝ}
    (hY₁ : Y₁.Nonempty) (hZ₁ : Z₁.Nonempty) (hd : 0 < d)
    (hinter : (#(T.interedges Y₁ Z₁) : ℝ) < d * (#Y₁ : ℝ) * (#Z₁ : ℝ)) :
    ∃ Y₂ ⊆ Y₁, ∃ Z₂ ⊆ Z₁,
      (#Y₁ : ℝ) / 2 < (#Y₂ : ℝ) ∧ (#Z₁ : ℝ) / 2 < (#Z₂ : ℝ) ∧
      (#(T.interedges Y₂ Z₂) : ℝ) < d * (#Y₂ : ℝ) * (#Z₂ : ℝ) ∧
      (∀ y ∈ Y₂, (#(T.neighborFinset y ∩ Z₂) : ℝ) ≤ 2 * d * (#Z₂ : ℝ)) ∧
      (∀ z ∈ Z₂, (#(T.neighborFinset z ∩ Y₂) : ℝ) ≤ 4 * d * (#Y₂ : ℝ)) := by
  have hY₁_pos : (0 : ℝ) < (#Y₁ : ℝ) := Nat.cast_pos.mpr hY₁.card_pos
  have hsumZ : (∑ z ∈ Z₁, (#(T.neighborFinset z ∩ Y₁) : ℝ)) < (d * (#Y₁ : ℝ)) * (#Z₁ : ℝ) := by
    rwa [← Nat.cast_sum, ← card_interedges_eq_sum_right]
  obtain ⟨Z₂, hZ₂Z₁, hZ₂_deg, hZ₂_card, hZ₂_sum⟩ :=
    trim_sum_lt (fun z ↦ #(T.neighborFinset z ∩ Y₁)) (mul_pos hd hY₁_pos) hsumZ
  have hZ₂_pos : (0 : ℝ) < (#Z₂ : ℝ) :=
    (div_pos (Nat.cast_pos.mpr hZ₁.card_pos) two_pos).trans hZ₂_card
  have hsumY : (∑ y ∈ Y₁, (#(T.neighborFinset y ∩ Z₂) : ℝ)) < (d * (#Z₂ : ℝ)) * (#Y₁ : ℝ) := by
    rw [← Nat.cast_sum, ← card_interedges_eq_sum_left, card_interedges_eq_sum_right, Nat.cast_sum]
    linarith
  obtain ⟨Y₂, hY₂Y₁, hY₂_deg, hY₂_card, hY₂_sum⟩ :=
    trim_sum_lt (fun y ↦ #(T.neighborFinset y ∩ Z₂)) (mul_pos hd hZ₂_pos) hsumY
  refine ⟨Y₂, hY₂Y₁, Z₂, hZ₂Z₁, hY₂_card, hZ₂_card, ?_, fun y hy ↦ ?_, fun z hz ↦ ?_⟩
  · rw [card_interedges_eq_sum_left, Nat.cast_sum]; linarith
  · linarith [hY₂_deg y hy]
  · have hle : (#(T.neighborFinset z ∩ Y₂) : ℝ) ≤ (#(T.neighborFinset z ∩ Y₁) : ℝ) := by
      exact_mod_cast card_le_card (Finset.inter_subset_inter_left hY₂Y₁)
    have hz' := hZ₂_deg z hz; nlinarith

private lemma card_powersetCard_mem_pair_le {α : Type*} [DecidableEq α]
    {U : Finset α} {u v : α} (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v)
    {m : ℕ} (hm : 1 ≤ m) (hmU : m ≤ #U) :
    (#U) ^ 2 * #{Q ∈ U.powersetCard m | u ∈ Q ∧ v ∈ Q} ≤ m ^ 2 * (#U).choose m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hemp : {Q ∈ U.powersetCard 1 | u ∈ Q ∧ v ∈ Q} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun Q hQ ↦ by
        rcases mem_filter.mp hQ with ⟨hQp, huQ, hvQ⟩
        rcases card_eq_one.mp (mem_powersetCard.mp hQp).2 with ⟨w, rfl⟩
        exact huv ((mem_singleton.mp huQ).trans (mem_singleton.mp hvQ).symm)
    simp [hemp]
  · have hbij : #{Q ∈ U.powersetCard m | u ∈ Q ∧ v ∈ Q} =
        #{Q' ∈ (U.erase u).powersetCard (m - 1) | v ∈ Q'} :=
      card_bij (fun Q _ ↦ Q.erase u)
        (fun Q hQ ↦ mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase u
          (mem_powersetCard.mp (mem_filter.mp hQ).1).1,
          by rw [card_erase_of_mem (mem_filter.mp hQ).2.1,
            (mem_powersetCard.mp (mem_filter.mp hQ).1).2]⟩,
          mem_erase.mpr ⟨huv.symm, (mem_filter.mp hQ).2.2⟩⟩)
        (fun Q₁ h₁ Q₂ h₂ hEq ↦ by
          rw [← insert_erase (mem_filter.mp h₁).2.1, hEq, insert_erase (mem_filter.mp h₂).2.1])
        (fun Q' hQ' ↦ ⟨insert u Q', mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset_iff.mpr ⟨hu, (mem_powersetCard.mp (mem_filter.mp hQ').1).1.trans
            (erase_subset u U)⟩,
           by rw [card_insert_of_notMem (fun h ↦ notMem_erase u U
             ((mem_powersetCard.mp (mem_filter.mp hQ').1).1 h)),
             (mem_powersetCard.mp (mem_filter.mp hQ').1).2]; omega⟩,
          mem_insert_self u Q', mem_insert_of_mem (mem_filter.mp hQ').2⟩,
          erase_insert (fun h ↦ notMem_erase u U
            ((mem_powersetCard.mp (mem_filter.mp hQ').1).1 h))⟩)
    have hstep1 := card_powersetCard_mem_mul (mem_erase.mpr ⟨huv.symm, hv⟩) (by omega : 1 ≤ m - 1)
    rw [card_erase_of_mem hu] at hstep1
    have hstep2 : #U * ((#U - 1).choose (m - 1)) = m * (#U).choose m := by
      have h := card_powersetCard_mem_mul hu hm
      have hbij1 : #{S ∈ U.powersetCard m | u ∈ S} = (#U - 1).choose (m - 1) := by
        rw [← card_erase_of_mem hu, ← card_powersetCard]
        exact card_bij (fun S _ ↦ S.erase u)
          (fun S hS ↦ mem_powersetCard.mpr ⟨erase_subset_erase u
            (mem_powersetCard.mp (mem_filter.mp hS).1).1,
            by rw [card_erase_of_mem (mem_filter.mp hS).2,
              (mem_powersetCard.mp (mem_filter.mp hS).1).2]⟩)
          (fun S₁ h₁ S₂ h₂ hEq ↦ by
            rw [← insert_erase (mem_filter.mp h₁).2, hEq, insert_erase (mem_filter.mp h₂).2])
          (fun T hT ↦ ⟨insert u T, mem_filter.mpr ⟨mem_powersetCard.mpr
            ⟨insert_subset_iff.mpr ⟨hu, (mem_powersetCard.mp hT).1.trans (erase_subset u U)⟩,
             by rw [card_insert_of_notMem (fun h ↦ notMem_erase u U
               ((mem_powersetCard.mp hT).1 h)), (mem_powersetCard.mp hT).2]; omega⟩,
            mem_insert_self u T⟩,
            erase_insert (fun h ↦ notMem_erase u U ((mem_powersetCard.mp hT).1 h))⟩)
      rwa [hbij1] at h
    have hineq : #U * (m - 1) ≤ m * (#U - 1) := by
      calc #U * (m - 1) = #U * m - #U := by rw [Nat.mul_sub_left_distrib, mul_one]
        _ ≤ m * #U - m := by rw [mul_comm #U m]; exact Nat.sub_le_sub_left hmU (m * #U)
        _ = m * (#U - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < #U - 1)
    calc (#U - 1) * ((#U) ^ 2 * #{Q ∈ U.powersetCard m | u ∈ Q ∧ v ∈ Q})
        = #U * (#U * ((#U - 1) * #{Q' ∈ (U.erase u).powersetCard (m - 1) | v ∈ Q'})) := by
          rw [hbij]; ring
      _ = (#U * (m - 1)) * (#U * (#U - 1).choose (m - 1)) := by rw [hstep1]; ring
      _ = (#U * (m - 1)) * (m * (#U).choose m) := by rw [hstep2]
      _ ≤ (m * (#U - 1)) * (m * (#U).choose m) := Nat.mul_le_mul_right _ hineq
      _ = (#U - 1) * (m ^ 2 * (#U).choose m) := by ring

private lemma chebyshev_filter_le_variance {α : Type*} (Ω : Finset α) (X : α → ℝ) (μ t : ℝ)
    (ht : 0 < t) [DecidablePred fun ω ↦ t ≤ |X ω - μ|] :
    t ^ 2 * (#{ω ∈ Ω | t ≤ |X ω - μ|} : ℝ) ≤ ∑ ω ∈ Ω, (X ω - μ) ^ 2 := by
  refine (?_ : _ ≤ ∑ ω ∈ {ω ∈ Ω | t ≤ |X ω - μ|}, (X ω - μ) ^ 2).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
  have hle : ∀ ω ∈ {ω ∈ Ω | t ≤ |X ω - μ|}, t ^ 2 ≤ (X ω - μ) ^ 2 := fun ω hω ↦ by
    rw [← sq_abs (X ω - μ)]; exact pow_le_pow_left₀ ht.le (mem_filter.mp hω).2 2
  simpa [sum_const, nsmul_eq_mul, mul_comm] using sum_le_sum hle

private lemma variance_eq_sum_sq_sub {α : Type*} (Ω : Finset α) (X : α → ℝ) (μ : ℝ)
    (hmean : ∑ ω ∈ Ω, X ω = μ * (#Ω : ℝ)) :
    ∑ ω ∈ Ω, (X ω - μ) ^ 2 = (∑ ω ∈ Ω, X ω ^ 2) - μ ^ 2 * (#Ω : ℝ) := by
  have hexp : ∀ ω ∈ Ω, (X ω - μ) ^ 2 = X ω ^ 2 - 2 * μ * X ω + μ ^ 2 := fun _ _ ↦ by ring
  rw [sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hmean, sum_const,
    nsmul_eq_mul]; ring

theorem powersetCard_mem1 {V : Type*} [DecidableEq V]
    {U : Finset V} {m : ℕ} (hm : 1 ≤ m) (hmU : m ≤ #U) {u : V} (hu : u ∈ U) :
    (#{Q ∈ U.powersetCard m | u ∈ Q} : ℝ) = ((m : ℝ) / (#U : ℝ)) * (#(U.powersetCard m) : ℝ) := by
  have hU_pos : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr (hm.trans hmU)
  have hid : (#U : ℝ) * (#{Q ∈ U.powersetCard m | u ∈ Q} : ℝ) =
      (m : ℝ) * (#(U.powersetCard m) : ℝ) := by
    simpa [card_powersetCard] using congrArg (Nat.cast (R := ℝ)) (card_powersetCard_mem_mul hu hm)
  have : ((m : ℝ) / (#U : ℝ)) * (#(U.powersetCard m) : ℝ) * (#U : ℝ) =
      (m : ℝ) * (#(U.powersetCard m) : ℝ) := by field_simp
  exact mul_right_cancel₀ hU_pos.ne' (by linarith)

theorem powersetCard_mem2 {V : Type*} [DecidableEq V]
    {U : Finset V} {m : ℕ} (hm : 1 ≤ m) (hmU : m ≤ #U) {u v : V}
    (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v) :
    (#{Q ∈ U.powersetCard m | u ∈ Q ∧ v ∈ Q} : ℝ) ≤
      ((m : ℝ) / (#U : ℝ)) ^ 2 * (#(U.powersetCard m) : ℝ) := by
  have hU_pos : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr (hm.trans hmU)
  have hid : ((#U : ℝ) ^ 2) * (#{Q ∈ U.powersetCard m | u ∈ Q ∧ v ∈ Q} : ℝ) ≤
      ((m : ℝ) ^ 2) * (#(U.powersetCard m) : ℝ) := by
    simpa [card_powersetCard] using (Nat.cast_le (α := ℝ).mpr
      (card_powersetCard_mem_pair_le hu hv hne hm hmU))
  have : ((m : ℝ) / (#U : ℝ)) ^ 2 * (#(U.powersetCard m) : ℝ) * (#U : ℝ) ^ 2 =
      (m : ℝ) ^ 2 * (#(U.powersetCard m) : ℝ) := by field_simp
  nlinarith [sq_pos_of_pos hU_pos]

private lemma hypergeom_chebyshev {V : Type*} [DecidableEq V]
    {U S : Finset V} (hSU : S ⊆ U) {m : ℕ} (hm : 1 ≤ m) (hmU : m ≤ #U)
    {t : ℝ} (ht : 0 < t) :
    let Ω := U.powersetCard m
    let μ_S := (#S : ℝ) * (m : ℝ) / (#U : ℝ)
    t ^ 2 * (#{Q ∈ Ω | t ≤ |((#(Q ∩ S) : ℕ) : ℝ) - μ_S|} : ℝ) ≤ μ_S * (#Ω : ℝ) := by
  intro Ω μ_S
  let q : ℝ := (m : ℝ) / (#U : ℝ)
  have hq_nn : 0 ≤ q := by positivity
  have hμ_eq : μ_S = (#S : ℝ) * q := mul_div_assoc (#S : ℝ) (m : ℝ) (#U : ℝ)
  have hX_eq : ∀ Q : Finset V, ((#(Q ∩ S) : ℕ) : ℝ) = ∑ u ∈ S, if u ∈ Q then (1 : ℝ) else 0 :=
    fun Q ↦ by
      have : Q ∩ S = {u ∈ S | u ∈ Q} := by ext u; simp [and_comm]
      rw [this, card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hsum1 : ∑ Q ∈ Ω, ((#(Q ∩ S) : ℕ) : ℝ) = μ_S * (#Ω : ℝ) := by
    simp_rw [hX_eq]; rw [sum_comm]
    have : ∀ u ∈ S, (∑ Q ∈ Ω, if u ∈ Q then (1 : ℝ) else 0) = q * (#Ω : ℝ) := fun u hu ↦ by
      have hm1 := powersetCard_mem1 hm hmU (hSU hu)
      dsimp only [Ω]; rw [← hm1, card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, hμ_eq]; ring
  have hsum2 : ∑ Q ∈ Ω, ((#(Q ∩ S) : ℕ) : ℝ) ^ 2 ≤ (μ_S + μ_S ^ 2) * (#Ω : ℝ) := by
    have hsq : ∀ Q : Finset V, ((#(Q ∩ S) : ℕ) : ℝ) ^ 2 =
        ∑ u ∈ S, ∑ v ∈ S, if u ∈ Q ∧ v ∈ Q then (1 : ℝ) else 0 := fun Q ↦ by
      rw [hX_eq Q, sq, sum_mul_sum]; refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
      by_cases hu : u ∈ Q <;> by_cases hv : v ∈ Q <;> simp [hu, hv]
    simp_rw [hsq]; rw [sum_comm]
    have hinner : ∀ u ∈ S, (∑ Q ∈ Ω, ∑ v ∈ S, if u ∈ Q ∧ v ∈ Q then (1 : ℝ) else 0) ≤
        (q + μ_S * q) * (#Ω : ℝ) := fun u hu ↦ by
      rw [sum_comm, ← add_sum_erase _ _ hu]
      have hdiag : (∑ Q ∈ Ω, if u ∈ Q ∧ u ∈ Q then (1 : ℝ) else 0) = q * (#Ω : ℝ) := by
        have hm1 := powersetCard_mem1 hm hmU (hSU hu)
        dsimp only [Ω]; rw [← hm1, card_filter, Nat.cast_sum]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, and_self]
      have hoff : ∑ v ∈ S.erase u, (∑ Q ∈ Ω, if u ∈ Q ∧ v ∈ Q then (1 : ℝ) else 0) ≤
          (#S : ℝ) * (q ^ 2 * (#Ω : ℝ)) := by
        have hstep : ∑ v ∈ S.erase u, (∑ Q ∈ Ω, if u ∈ Q ∧ v ∈ Q then (1 : ℝ) else 0) ≤
            ∑ _v ∈ S.erase u, q ^ 2 * (#Ω : ℝ) := sum_le_sum fun v hv ↦ by
          rcases mem_erase.mp hv with ⟨hvu, hvS⟩
          have heq : (∑ Q ∈ Ω, if u ∈ Q ∧ v ∈ Q then (1 : ℝ) else 0) =
              (#{Q ∈ Ω | u ∈ Q ∧ v ∈ Q} : ℝ) := by
            rw [card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          exact heq ▸ powersetCard_mem2 hm hmU (hSU hu) (hSU hvS) hvu.symm
        refine hstep.trans ?_; rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_le_card (erase_subset u S))) (by positivity)
      rw [hdiag, hμ_eq]; linarith
    refine (sum_le_sum hinner).trans ?_; rw [sum_const, nsmul_eq_mul, hμ_eq]; ring_nf; rfl
  refine (chebyshev_filter_le_variance Ω _ μ_S t ht).trans ?_
  rw [variance_eq_sum_sq_sub Ω _ μ_S hsum1]; linarith

theorem hypergeom_tail_exact {V : Type*} [DecidableEq V]
    {U S : Finset V} (hSU : S ⊆ U) {m : ℕ} (hm : 1 ≤ m) (hmU : m ≤ #U)
    {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ)
    (hpos : 0 < (#S : ℝ) * (m : ℝ) / (#U : ℝ))
    (hinv : 200 * ((#S : ℝ) * (m : ℝ) / (#U : ℝ)) ≤ μ * t ^ 2) :
    (#{Q ∈ U.powersetCard m | t ≤ |((#(Q ∩ S) : ℕ) : ℝ) - (#S : ℝ) * (m : ℝ) / (#U : ℝ)|} : ℝ) ≤
      (μ / 200) * (#(U.powersetCard m) : ℝ) := by
  let Ω := U.powersetCard m
  let c := (#S : ℝ) * (m : ℝ) / (#U : ℝ)
  have hcb : t ^ 2 * (#{Q ∈ Ω | t ≤ |((#(Q ∩ S) : ℕ) : ℝ) - c|} : ℝ) ≤ c * (#Ω : ℝ) :=
    hypergeom_chebyshev hSU hm hmU ht
  have hfin : 200 * (#{Q ∈ Ω | t ≤ |((#(Q ∩ S) : ℕ) : ℝ) - c|} : ℝ) * c ≤ μ * (#Ω : ℝ) * c := by
    have hL : 200 * (#{Q ∈ Ω | t ≤ |((#(Q ∩ S) : ℕ) : ℝ) - c|} : ℝ) * c ≤
        μ * t ^ 2 * (#{Q ∈ Ω | t ≤ |((#(Q ∩ S) : ℕ) : ℝ) - c|} : ℝ) := by
      have : 0 ≤ (#{Q ∈ Ω | t ≤ |((#(Q ∩ S) : ℕ) : ℝ) - c|} : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hc' := mul_le_mul_of_nonneg_left hcb hμ.le
    linarith
  linarith [le_of_mul_le_mul_right hfin hpos]

private lemma sum_filter_eq_card {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ x ∈ S, if P x then (1 : ℝ) else 0) = (#{x ∈ S | P x} : ℝ) := by
  rw [card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma sum_product_ind_eq_mul_card {α β : Type*} (Ω₁ : Finset α) (Ω₂ : Finset β)
    (A : α → Prop) (B : β → Prop) [DecidablePred A] [DecidablePred B] :
    (∑ P ∈ Ω₁ ×ˢ Ω₂, if A P.1 ∧ B P.2 then (1 : ℝ) else 0) =
      (#{x ∈ Ω₁ | A x} : ℝ) * (#{y ∈ Ω₂ | B y} : ℝ) := by
  have he : ∀ P : α × β, (if A P.1 ∧ B P.2 then (1 : ℝ) else 0) =
      (if A P.1 then 1 else 0) * (if B P.2 then 1 else 0) := fun P ↦ by
    by_cases hA : A P.1 <;> by_cases hB : B P.2 <;> simp [hA, hB]
  simp_rw [he]; rw [sum_product]
  change (∑ x ∈ Ω₁, ∑ y ∈ Ω₂,
    (if A x then (1 : ℝ) else 0) * (if B y then 1 else 0)) = _
  rw [← sum_mul_sum, sum_filter_eq_card Ω₁ A, sum_filter_eq_card Ω₂ B]

private lemma bipartite_hypergeom_pair_le {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {Y Z Y₂ Z₂ : Finset V} (hY₂ : Y₂ ⊆ Y) (hZ₂ : Z₂ ⊆ Z)
    {m₂ m₃ : ℕ} (hm₂ : 1 ≤ m₂) (hm₂Y : m₂ ≤ #Y) (hm₃ : 1 ≤ m₃) (hm₃Z : m₃ ≤ #Z)
    (e₁ e₂ : V × V) (he₁ : e₁ ∈ T.interedges Y₂ Z₂) (he₂ : e₂ ∈ T.interedges Y₂ Z₂) :
    let q₂ := (m₂ : ℝ) / (#Y : ℝ)
    let q₃ := (m₃ : ℝ) / (#Z : ℝ)
    let Ω₂₃ := Y.powersetCard m₂ ×ˢ Z.powersetCard m₃
    (∑ P ∈ Ω₂₃, if (e₁.1 ∈ P.1 ∧ e₂.1 ∈ P.1) ∧ (e₁.2 ∈ P.2 ∧ e₂.2 ∈ P.2) then (1 : ℝ) else 0) ≤
      ((if e₂ = e₁ then q₂ * q₃ else 0) + (if e₂.1 = e₁.1 then q₂ * q₃ ^ 2 else 0) +
        (if e₂.2 = e₁.2 then q₂ ^ 2 * q₃ else 0) + q₂ ^ 2 * q₃ ^ 2) * (#Ω₂₃ : ℝ) := by
  classical
  intro q₂ q₃ Ω₂₃
  let Ω₂ := Y.powersetCard m₂; let Ω₃ := Z.powersetCard m₃
  have hc₂₃ : (#Ω₂₃ : ℝ) = (#Ω₂ : ℝ) * (#Ω₃ : ℝ) := by simp [Ω₂₃, Ω₂, Ω₃]
  rcases (SimpleGraph.mem_interedges_iff T).mp he₁ with ⟨hy₁, hz₁, _⟩
  rcases (SimpleGraph.mem_interedges_iff T).mp he₂ with ⟨hy₂, hz₂, _⟩
  rw [sum_product_ind_eq_mul_card Ω₂ Ω₃ (fun Yh ↦ e₁.1 ∈ Yh ∧ e₂.1 ∈ Yh)
    (fun Zh ↦ e₁.2 ∈ Zh ∧ e₂.2 ∈ Zh), hc₂₃]
  have hq₂ : 0 ≤ q₂ := by positivity
  have hq₃ : 0 ≤ q₃ := by positivity
  have hq0 : 0 ≤ q₂ * q₃ ^ 2 + q₂ ^ 2 * q₃ + q₂ ^ 2 * q₃ ^ 2 := by positivity
  have hΩ0 : 0 ≤ (#Ω₂ : ℝ) * (#Ω₃ : ℝ) := by positivity
  by_cases h1 : e₂.1 = e₁.1 <;> by_cases h2 : e₂.2 = e₁.2
  · have heq : e₂ = e₁ := Prod.ext h1 h2
    simp only [heq, ↓reduceIte, and_self]
    rw [powersetCard_mem1 hm₂ hm₂Y (hY₂ hy₁), powersetCard_mem1 hm₃ hm₃Z (hZ₂ hz₁)]
    nlinarith [mul_nonneg hq0 hΩ0]
  · have hne : e₂ ≠ e₁ := fun h ↦ h2 (congrArg Prod.snd h)
    simp only [hne, h1, h2, ↓reduceIte, and_self, zero_add, add_zero]
    have hYb := powersetCard_mem1 hm₂ hm₂Y (hY₂ hy₁)
    have hZb := powersetCard_mem2 hm₃ hm₃Z (hZ₂ hz₁) (hZ₂ hz₂) (Ne.symm h2)
    change (#{Yh ∈ Ω₂ | e₁.1 ∈ Yh} : ℝ) * (#{Zh ∈ Ω₃ | e₁.2 ∈ Zh ∧ e₂.2 ∈ Zh} : ℝ) ≤ _
    rw [hYb]
    have hmul := mul_le_mul_of_nonneg_left hZb (mul_nonneg hq₂ (Nat.cast_nonneg #Ω₂))
    have hrest : 0 ≤ q₂ ^ 2 * q₃ ^ 2 * ((#Ω₂ : ℝ) * (#Ω₃ : ℝ)) := by positivity
    linarith [show q₂ * (#Ω₂ : ℝ) * (q₃ ^ 2 * (#Ω₃ : ℝ)) =
      q₂ * q₃ ^ 2 * ((#Ω₂ : ℝ) * (#Ω₃ : ℝ)) by ring]
  · have hne : e₂ ≠ e₁ := fun h ↦ h1 (congrArg Prod.fst h)
    simp only [hne, h1, h2, ↓reduceIte, and_self, zero_add]
    have hYb := powersetCard_mem2 hm₂ hm₂Y (hY₂ hy₁) (hY₂ hy₂) (Ne.symm h1)
    have hZb := powersetCard_mem1 hm₃ hm₃Z (hZ₂ hz₁)
    change (#{Yh ∈ Ω₂ | e₁.1 ∈ Yh ∧ e₂.1 ∈ Yh} : ℝ) * (#{Zh ∈ Ω₃ | e₁.2 ∈ Zh} : ℝ) ≤ _
    rw [hZb]
    have hmul := mul_le_mul_of_nonneg_right hYb (mul_nonneg hq₃ (Nat.cast_nonneg #Ω₃))
    have hrest : 0 ≤ q₂ ^ 2 * q₃ ^ 2 * ((#Ω₂ : ℝ) * (#Ω₃ : ℝ)) := by positivity
    linarith [show q₂ ^ 2 * (#Ω₂ : ℝ) * (q₃ * (#Ω₃ : ℝ)) =
      q₂ ^ 2 * q₃ * ((#Ω₂ : ℝ) * (#Ω₃ : ℝ)) by ring]
  · have hne : e₂ ≠ e₁ := fun h ↦ h1 (congrArg Prod.fst h)
    simp only [hne, h1, h2, ↓reduceIte, zero_add]
    have hYb := powersetCard_mem2 hm₂ hm₂Y (hY₂ hy₁) (hY₂ hy₂) (Ne.symm h1)
    have hZb := powersetCard_mem2 hm₃ hm₃Z (hZ₂ hz₁) (hZ₂ hz₂) (Ne.symm h2)
    exact (mul_le_mul hYb hZb (by positivity) (by positivity)).trans_eq (by ring)

theorem bipartite_hypergeom_chebyshev {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    {Y Z Y₂ Z₂ : Finset V} (hY₂ : Y₂ ⊆ Y) (hZ₂ : Z₂ ⊆ Z)
    {m₂ m₃ : ℕ} (hm₂ : 1 ≤ m₂) (hm₂Y : m₂ ≤ #Y) (hm₃ : 1 ≤ m₃) (hm₃Z : m₃ ≤ #Z)
    {D_Y D_Z t : ℝ}
    (hDY : ∀ y ∈ Y₂, (#(T.neighborFinset y ∩ Z₂) : ℝ) ≤ D_Y)
    (hDZ : ∀ z ∈ Z₂, (#(T.neighborFinset z ∩ Y₂) : ℝ) ≤ D_Z) (ht : 0 < t) :
    let Ω₂₃ := Y.powersetCard m₂ ×ˢ Z.powersetCard m₃
    let q₂ := (m₂ : ℝ) / (#Y : ℝ)
    let q₃ := (m₃ : ℝ) / (#Z : ℝ)
    let E_sub := T.interedges Y₂ Z₂
    let μ_W := (#E_sub : ℝ) * q₂ * q₃
    t ^ 2 * (#{P ∈ Ω₂₃ | μ_W + t ≤ (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)} : ℝ) ≤
      (μ_W + (#E_sub : ℝ) * D_Y * q₂ * q₃ ^ 2 + (#E_sub : ℝ) * D_Z * q₂ ^ 2 * q₃) *
        (#Ω₂₃ : ℝ) := by
  classical
  intro Ω₂₃ q₂ q₃ E_sub μ_W
  let Ω₂ := Y.powersetCard m₂; let Ω₃ := Z.powersetCard m₃
  have hc₂₃ : (#Ω₂₃ : ℝ) = (#Ω₂ : ℝ) * (#Ω₃ : ℝ) := by simp [Ω₂₃, Ω₂, Ω₃]
  have hW_eq : ∀ P : Finset V × Finset V, (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ) =
      ∑ e ∈ E_sub, if e.1 ∈ P.1 ∧ e.2 ∈ P.2 then (1 : ℝ) else 0 := fun P ↦ by
    have : T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂) = {e ∈ E_sub | e.1 ∈ P.1 ∧ e.2 ∈ P.2} := by
      ext e; rw [mem_filter, SimpleGraph.mem_interedges_iff T, SimpleGraph.mem_interedges_iff T]
      simp only [mem_inter]; tauto
    rw [this, card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hsum1 : ∑ P ∈ Ω₂₃, (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ) = μ_W * (#Ω₂₃ : ℝ) := by
    simp_rw [hW_eq]; rw [sum_comm]
    have he : ∀ e ∈ E_sub, (∑ P ∈ Ω₂₃, if e.1 ∈ P.1 ∧ e.2 ∈ P.2 then (1 : ℝ) else 0) =
        q₂ * q₃ * (#Ω₂₃ : ℝ) := fun e he ↦ by
      rcases (SimpleGraph.mem_interedges_iff T).mp he with ⟨hy, hz, _⟩
      rw [sum_product_ind_eq_mul_card Ω₂ Ω₃ (fun Yh ↦ e.1 ∈ Yh) (fun Zh ↦ e.2 ∈ Zh),
        powersetCard_mem1 hm₂ hm₂Y (hY₂ hy), powersetCard_mem1 hm₃ hm₃Z (hZ₂ hz), hc₂₃]; ring
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul]; dsimp [μ_W]; ring
  have hsum2 : ∑ P ∈ Ω₂₃, (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ) ^ 2 ≤
      (μ_W + (#E_sub : ℝ) * D_Y * q₂ * q₃ ^ 2 + (#E_sub : ℝ) * D_Z * q₂ ^ 2 * q₃ + μ_W ^ 2) *
        (#Ω₂₃ : ℝ) := by
    have hsq : ∀ P : Finset V × Finset V, (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ) ^ 2 =
        ∑ e₁ ∈ E_sub, ∑ e₂ ∈ E_sub,
          if (e₁.1 ∈ P.1 ∧ e₂.1 ∈ P.1) ∧ (e₁.2 ∈ P.2 ∧ e₂.2 ∈ P.2) then (1 : ℝ) else 0 :=
      fun P ↦ by
        rw [hW_eq P, sq, sum_mul_sum]; refine sum_congr rfl fun e₁ _ ↦ sum_congr rfl fun e₂ _ ↦ ?_
        by_cases h11 : e₁.1 ∈ P.1 <;> by_cases h12 : e₁.2 ∈ P.2 <;>
          by_cases h21 : e₂.1 ∈ P.1 <;> by_cases h22 : e₂.2 ∈ P.2 <;> simp [h11, h12, h21, h22]
    simp_rw [hsq]; rw [sum_comm]
    have he₁ : ∀ e₁ ∈ E_sub,
        (∑ P ∈ Ω₂₃, ∑ e₂ ∈ E_sub,
          if (e₁.1 ∈ P.1 ∧ e₂.1 ∈ P.1) ∧ (e₁.2 ∈ P.2 ∧ e₂.2 ∈ P.2) then (1 : ℝ) else 0) ≤
        (q₂ * q₃ + D_Y * q₂ * q₃ ^ 2 + D_Z * q₂ ^ 2 * q₃ + (#E_sub : ℝ) * q₂ ^ 2 * q₃ ^ 2) *
          (#Ω₂₃ : ℝ) := fun e₁ he₁ ↦ by
      rw [sum_comm]
      refine (sum_le_sum fun e₂ he₂ ↦ bipartite_hypergeom_pair_le T hY₂ hZ₂
        hm₂ hm₂Y hm₃ hm₃Z e₁ e₂ he₁ he₂).trans ?_
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rcases (SimpleGraph.mem_interedges_iff T).mp he₁ with ⟨hy₁, hz₁, _⟩
      simp only [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul]
      rw [ite_eq_left he₁]
      have hdeg1 : (#{e₂ ∈ E_sub | e₂.1 = e₁.1} : ℝ) ≤ D_Y :=
        (Nat.cast_le.mpr (card_le_card_of_injOn Prod.snd (fun e₂ he₂ ↦ by
          rcases mem_filter.mp he₂ with ⟨he₂E, hf⟩
          rcases (SimpleGraph.mem_interedges_iff T).mp he₂E with ⟨_, hz₂, hadj⟩
          exact mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr (hf ▸ hadj), hz₂⟩)
          fun _ ha _ hb hab ↦ Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
            hab)).trans (hDY e₁.1 hy₁)
      have hdeg2 : (#{e₂ ∈ E_sub | e₂.2 = e₁.2} : ℝ) ≤ D_Z :=
        (Nat.cast_le.mpr (card_le_card_of_injOn Prod.fst (fun e₂ he₂ ↦ by
          rcases mem_filter.mp he₂ with ⟨he₂E, hf⟩
          rcases (SimpleGraph.mem_interedges_iff T).mp he₂E with ⟨hy₂, _, hadj⟩
          exact mem_inter.mpr ⟨(T.mem_neighborFinset _ _).mpr (hf ▸ hadj.symm), hy₂⟩)
          fun _ ha _ hb hab ↦ Prod.ext hab ((mem_filter.mp ha).2.trans
            (mem_filter.mp hb).2.symm))).trans (hDZ e₁.2 hz₁)
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
      have hq1 : 0 ≤ q₂ * q₃ ^ 2 := by positivity
      have hq2 : 0 ≤ q₂ ^ 2 * q₃ := by positivity
      have hm1 : (#{e₂ ∈ E_sub | e₂.1 = e₁.1} : ℝ) * (q₂ * q₃ ^ 2) ≤ D_Y * (q₂ * q₃ ^ 2) :=
        mul_le_mul_of_nonneg_right hdeg1 hq1
      have hm2 : (#{e₂ ∈ E_sub | e₂.2 = e₁.2} : ℝ) * (q₂ ^ 2 * q₃) ≤ D_Z * (q₂ ^ 2 * q₃) :=
        mul_le_mul_of_nonneg_right hdeg2 hq2
      change q₂ * q₃ + (#{a ∈ E_sub | a.1 = e₁.1} : ℝ) * (q₂ * q₃ ^ 2) +
            (#{a ∈ E_sub | a.2 = e₁.2} : ℝ) * (q₂ ^ 2 * q₃) + (#E_sub : ℝ) * (q₂ ^ 2 * q₃ ^ 2) ≤
          q₂ * q₃ + D_Y * q₂ * q₃ ^ 2 + D_Z * q₂ ^ 2 * q₃ + (#E_sub : ℝ) * q₂ ^ 2 * q₃ ^ 2
      linarith
    refine (sum_le_sum he₁).trans ?_; rw [sum_const, nsmul_eq_mul]
    exact le_of_eq (by dsimp [μ_W]; ring)
  have hmarkov : t ^ 2 *
      (#{P ∈ Ω₂₃ | μ_W + t ≤ (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)} : ℝ) ≤
      ∑ P ∈ Ω₂₃, ((#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ) - μ_W) ^ 2 := by
    let F := {P ∈ Ω₂₃ | μ_W + t ≤ (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)}
    refine (?_ : t ^ 2 * (#F : ℝ) ≤ ∑ P ∈ F,
        ((#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ) - μ_W) ^ 2).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
    have hsum_t : t ^ 2 * (#F : ℝ) = ∑ _P ∈ F, t ^ 2 := by rw [sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum_t]
    exact sum_le_sum fun P hP ↦ pow_le_pow_left₀ ht.le (by linarith [(mem_filter.mp hP).2]) 2
  have hvar := variance_eq_sum_sq_sub Ω₂₃
    (fun P ↦ (#(T.interedges (P.1 ∩ Y₂) (P.2 ∩ Z₂)) : ℝ)) μ_W hsum1
  linarith [hmarkov, hsum2, hvar]

end Papers.arxiv_2307_12028
