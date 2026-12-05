

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenbo Li, Shiping Liu, "On the nontrivial
   extremal eigenvalues of graphs", arXiv:2310.17520v2, https://arxiv.org/abs/2310.17520v2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17520.EigenfunctionBounds
public import Papers.arxiv_2310_17520.VertexTransitive

import PaperLib.Geometry.Group.WordMetric

/-!
# Spectral Gap Corollaries for Non-Bipartite Vertex-Transitive and Cayley Graphs

This module completes the formalization of Wenbo Li and Shiping Liu, *On the nontrivial extremal
eigenvalues of graphs* (`main.tex`), establishing the main
lower spectral-gap corollaries for finite non-bipartite vertex-transitive graphs and for connected
Cayley graphs of simple or odd-order finite groups, together with the Note 5 disproof and
end-to-end intended-domain witnesses:

1. **Non-bipartite vertex-transitive lower spectral gap (Corollary 1, `\label{26}`)**:
   unconditional bounds on `1 + μ_n` for all finite non-bipartite vertex-transitive graphs (with no
   connectedness assumption), both in `d`-regular form and specialized to `G.maxDegree` with zero
   extra binders, plus a disconnected witness on `K₃ ⊔ K₃`
   (`disconnected_top_fin_three_sum_witness`).
2. **Cayley spectral gap for simple or odd-order groups (Corollary 3, `\label{16}`)**:
   dropping the `2 / d` branch on connected Cayley graphs of finite simple or odd-order groups of
   order at least `3`, together with the sharp inequality counterexample on
   `Multiplicative (ZMod 2)` (`zmod_two_mulCayley_spectralGap_counterexample`).
3. **Intended-domain main-theorem witnesses**:
   general vertex-transitivity of cycles (`cycleGraph_isVertexTransitive`), joint non-vacuity of
   both vertex-transitive bounds on `cycleGraph 5` (`cycleGraph_five_vertexTransitive_gap_witness`),
   and joint non-vacuity of both Cayley bounds on the non-abelian simple group
   `alternatingGroup (Fin 5)` (`alternatingGroup_five_mulCayley_gap_witness`).

## Main declarations

- `SimpleGraph.IsVertexTransitive.min_two_div_cheeger_le_one_add_last`,
  `SimpleGraph.IsVertexTransitive.min_two_div_gap_le_one_add_last`,
  `SimpleGraph.IsVertexTransitive.min_two_div_maxDegree_cheeger_le_one_add_last`,
  `SimpleGraph.IsVertexTransitive.min_two_div_maxDegree_gap_le_one_add_last`,
  `SimpleGraph.disconnected_top_fin_three_sum_witness`.
- `SimpleGraph.mulCayley_cheegerConstant_sq_le_one_add_normAdjEigenvalue_last`,
  `SimpleGraph.mulCayley_two_mul_sqrt_gap_sq_le_one_add_normAdjEigenvalue_last`,
  `SimpleGraph.zmod_two_mulCayley_spectralGap_counterexample`.
- `SimpleGraph.cycleGraph_isVertexTransitive`,
  `SimpleGraph.cycleGraph_five_vertexTransitive_gap_witness`,
  `SimpleGraph.alternatingGroup_five_mulCayley_gap_witness`.

## Source correspondence

- `main.tex` Section 1 (`\label{26}`, lines 49–59, equations
  `\label{22}` and `\label{23}`):
  `IsVertexTransitive.min_two_div_cheeger_le_one_add_last`,
  `IsVertexTransitive.min_two_div_gap_le_one_add_last`,
  `IsVertexTransitive.min_two_div_maxDegree_cheeger_le_one_add_last`,
  `IsVertexTransitive.min_two_div_maxDegree_gap_le_one_add_last`,
  `disconnected_top_fin_three_sum_witness`, `cycleGraph_isVertexTransitive`,
  `cycleGraph_five_vertexTransitive_gap_witness`.
- `main.tex` Section 4 (`\label{16}`, lines 314–327, equation
  `\label{7B}`):
  `mulCayley_cheegerConstant_sq_le_one_add_normAdjEigenvalue_last`,
  `mulCayley_two_mul_sqrt_gap_sq_le_one_add_normAdjEigenvalue_last`,
  `zmod_two_mulCayley_spectralGap_counterexample`,
  `alternatingGroup_five_mulCayley_gap_witness`.

## Formalization notes

- **Note 5 (`main.tex` lines 314–327)**: On `G = Multiplicative (ZMod 2)` with generating
  set `S = {Multiplicative.ofAdd 1}`, `G` is a finite simple group and `mulCayley S` is connected
  (`Subgroup.closure S = ⊤`), yet `-1 < μ_n` fails (`μ_n = -1`) and both Corollary 3 lower
  bounds strictly exceed `1 + μ_n = 0` (`zmod_two_mulCayley_spectralGap_counterexample`).
  Repaired with the sharp guard `3 ≤ Fintype.card G`.
-/

public section

namespace Papers.arxiv_2310_17520

open SimpleGraph

/-! ### 1. Non-Bipartite Vertex-Transitive Lower Spectral Gap -/

section VertexTransitiveGap

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Cheeger-based spectral gap lower bound for finite non-bipartite `d`-regular vertex-transitive
graphs, valid without assuming connectedness:
`min (2 / d) (((√3 - 1)^2 / 8) * h(G)^2) ≤ 1 + μ_{n-1}(G)`. -/
theorem IsVertexTransitive.min_two_div_cheeger_le_one_add_last
    (hnbip : ¬ G.IsBipartite) (hvt : G.IsVertexTransitive)
    {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    min (2 / (d : ℝ)) (((Real.sqrt 3 - 1) ^ 2 / 8) * G.cheegerConstant ^ 2) ≤
      1 + G.normAdjEigenvalue ⟨Fintype.card V - 1,
        by have := three_le_card_of_not_isBipartite G hnbip; omega⟩ := by
  have hcard : 3 ≤ Fintype.card V := three_le_card_of_not_isBipartite G hnbip
  have hd2 : 2 ≤ d := two_le_of_isRegularOfDegree_of_not_isBipartite hnbip hreg
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ by rw [hreg v]; omega
  by_cases hconn : G.Connected
  · rcases IsVertexTransitive.normAdjEigenvalue_last_eq_penultimate_or_two_div_le
        hconn hnbip hvt hreg with heq | h2d
    · have hpen := sqrt_three_sub_one_sq_div_eight_mul_cheegerConstant_sq_le G (by omega)
      exact (min_le_right _ _).trans (heq ▸ hpen)
    · exact (min_le_left _ _).trans h2d
  · have hcc0 : G.cheegerConstant = 0 := (G.cheegerConstant_eq_zero_iff (by omega) hdeg).mpr hconn
    have hlast : 0 ≤ 1 + G.normAdjEigenvalue ⟨Fintype.card V - 1, by omega⟩ := by
      linarith [G.neg_one_le_normAdjEigenvalue ⟨Fintype.card V - 1, by omega⟩]
    refine (min_le_right _ _).trans ?_
    rw [hcc0, zero_pow two_ne_zero, mul_zero]
    exact hlast

/-- Spectral-gap lower bound for finite non-bipartite `d`-regular vertex-transitive graphs, valid
without assuming connectedness:
`min (2 / d) (2 * (√(1 + (1 - μ₁(G)) / 4) - 1)^2) ≤ 1 + μ_{n-1}(G)`. -/
theorem IsVertexTransitive.min_two_div_gap_le_one_add_last
    (hnbip : ¬ G.IsBipartite) (hvt : G.IsVertexTransitive)
    {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    min (2 / (d : ℝ))
        (2 * (Real.sqrt (1 + (1 - G.normAdjEigenvalue
          ⟨1, by have := three_le_card_of_not_isBipartite G hnbip; omega⟩) / 4) - 1) ^ 2) ≤
      1 + G.normAdjEigenvalue ⟨Fintype.card V - 1,
        by have := three_le_card_of_not_isBipartite G hnbip; omega⟩ := by
  have hcard : 3 ≤ Fintype.card V := three_le_card_of_not_isBipartite G hnbip
  by_cases hconn : G.Connected
  · rcases IsVertexTransitive.normAdjEigenvalue_last_eq_penultimate_or_two_div_le
        hconn hnbip hvt hreg with heq | h2d
    · have hpen := two_mul_sqrt_gap_sq_le_one_add_normAdjEigenvalue_penultimate G (by omega)
      exact (min_le_right _ _).trans (heq ▸ hpen)
    · exact (min_le_left _ _).trans h2d
  · have hmu1 : G.normAdjEigenvalue ⟨1, by omega⟩ = 1 :=
      (G.normAdjEigenvalue_one_eq_one_iff (by omega)).mpr hconn
    have hlast : 0 ≤ 1 + G.normAdjEigenvalue ⟨Fintype.card V - 1, by omega⟩ := by
      linarith [G.neg_one_le_normAdjEigenvalue ⟨Fintype.card V - 1, by omega⟩]
    refine (min_le_right _ _).trans ?_
    rw [hmu1]
    norm_num
    exact hlast

/-- Canonical `G.maxDegree` specialization of the Cheeger-based spectral gap lower bound for finite
non-bipartite vertex-transitive graphs (no connectedness or regularity hypotheses). -/
theorem IsVertexTransitive.min_two_div_maxDegree_cheeger_le_one_add_last
    (hnbip : ¬ G.IsBipartite) (hvt : G.IsVertexTransitive) :
    min (2 / (G.maxDegree : ℝ)) (((Real.sqrt 3 - 1) ^ 2 / 8) * G.cheegerConstant ^ 2) ≤
      1 + G.normAdjEigenvalue ⟨Fintype.card V - 1,
        by have := three_le_card_of_not_isBipartite G hnbip; omega⟩ := by
  have : Nonempty V :=
    Fintype.card_pos_iff.mp (by have := three_le_card_of_not_isBipartite G hnbip; omega)
  exact IsVertexTransitive.min_two_div_cheeger_le_one_add_last hnbip hvt
    (IsVertexTransitive.isRegularOfDegree_maxDegree hvt)

/-- Canonical `G.maxDegree` specialization of the spectral-gap lower bound for finite non-bipartite
vertex-transitive graphs (no connectedness or regularity hypotheses). -/
theorem IsVertexTransitive.min_two_div_maxDegree_gap_le_one_add_last
    (hnbip : ¬ G.IsBipartite) (hvt : G.IsVertexTransitive) :
    min (2 / (G.maxDegree : ℝ))
        (2 * (Real.sqrt (1 + (1 - G.normAdjEigenvalue
          ⟨1, by have := three_le_card_of_not_isBipartite G hnbip; omega⟩) / 4) - 1) ^ 2) ≤
      1 + G.normAdjEigenvalue ⟨Fintype.card V - 1,
        by have := three_le_card_of_not_isBipartite G hnbip; omega⟩ := by
  have : Nonempty V :=
    Fintype.card_pos_iff.mp (by have := three_le_card_of_not_isBipartite G hnbip; omega)
  exact IsVertexTransitive.min_two_div_gap_le_one_add_last hnbip hvt
    (IsVertexTransitive.isRegularOfDegree_maxDegree hvt)

end VertexTransitiveGap

/-- Disconnected non-bipartite vertex-transitive witness on `K₃ ⊔ K₃`: the disjoint union
`(⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))` is disconnected, non-bipartite,
vertex-transitive, `2`-regular, and has `h(K₃ ⊔ K₃) = 0` and `μ₁ = 1`, showing that the
vertex-transitive spectral-gap bounds apply genuinely beyond connected graphs. -/
theorem disconnected_top_fin_three_sum_witness :
    let G : SimpleGraph (Fin 3 ⊕ Fin 3) :=
      (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))
    ∀ [DecidableRel G.Adj],
      ¬ G.Connected ∧ ¬ G.IsBipartite ∧ G.IsVertexTransitive ∧
        G.IsRegularOfDegree 2 ∧ G.cheegerConstant = 0 ∧
        G.normAdjEigenvalue ⟨1, by simp⟩ = 1 := by
  classical
  intro G _
  have hnotconn : ¬ G.Connected := not_connected_sum
  have hnbip : ¬ G.IsBipartite := by
    rintro ⟨c⟩
    have h01 : c (.inl 0) ≠ c (.inl 1) := c.valid (sum_adj_inl.mpr (by decide))
    have h12 : c (.inl 1) ≠ c (.inl 2) := c.valid (sum_adj_inl.mpr (by decide))
    have h20 : c (.inl 2) ≠ c (.inl 0) := c.valid (sum_adj_inl.mpr (by decide))
    have hb : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases hb (c (.inl 0)) with hc0 | hc0 <;> rcases hb (c (.inl 1)) with hc1 | hc1 <;>
      rcases hb (c (.inl 2)) with hc2 | hc2 <;> simp_all
  let topIso : ∀ a b : Fin 3, (⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3)) :=
    fun a b ↦ ⟨Equiv.swap a b, fun {x y} ↦ by simp⟩
  have hvt : G.IsVertexTransitive := by
    intro u v
    rcases u with a | a <;> rcases v with b | b
    · exact ⟨Iso.sumCongr (topIso a b) Iso.refl, congrArg Sum.inl (Equiv.swap_apply_left a b)⟩
    · exact ⟨(Iso.sumCongr Iso.refl (topIso a b)).comp Iso.sumComm,
        congrArg Sum.inr (Equiv.swap_apply_left a b)⟩
    · exact ⟨(Iso.sumCongr (topIso a b) Iso.refl).comp Iso.sumComm,
        congrArg Sum.inl (Equiv.swap_apply_left a b)⟩
    · exact ⟨Iso.sumCongr Iso.refl (topIso a b), congrArg Sum.inr (Equiv.swap_apply_left a b)⟩
  have hreg : G.IsRegularOfDegree 2 := by
    intro u
    rw [← G.card_neighborFinset_eq_degree]
    rcases u with a | a
    · have hbij : (G.neighborFinset (.inl a)).card =
          ((⊤ : SimpleGraph (Fin 3)).neighborFinset a).card := by
        refine Finset.card_bij (fun x _ ↦ match x with | .inl y => y | .inr _ => a) ?_ ?_ ?_
        · rintro (y | y) hy
          · have hadj : G.Adj (.inl a) (.inl y) := (G.mem_neighborFinset _ _).mp hy
            exact ((⊤ : SimpleGraph (Fin 3)).mem_neighborFinset a y).mpr (sum_adj_inl.mp hadj)
          · exact absurd ((G.mem_neighborFinset _ _).mp hy) (by simp [G])
        · rintro (y₁ | y₁) hy₁ (y₂ | y₂) hy₂ heq
          · exact congrArg Sum.inl heq
          · exact absurd ((G.mem_neighborFinset _ _).mp hy₂) (by simp [G])
          · exact absurd ((G.mem_neighborFinset _ _).mp hy₁) (by simp [G])
          · exact absurd ((G.mem_neighborFinset _ _).mp hy₁) (by simp [G])
        · intro y hy
          exact ⟨.inl y, (G.mem_neighborFinset _ _).mpr
            (sum_adj_inl.mpr (((⊤ : SimpleGraph (Fin 3)).mem_neighborFinset a y).mp hy)), rfl⟩
      rw [hbij, card_neighborFinset_eq_degree]
      exact IsRegularOfDegree.top a
    · have hbij : (G.neighborFinset (.inr a)).card =
          ((⊤ : SimpleGraph (Fin 3)).neighborFinset a).card := by
        refine Finset.card_bij (fun x _ ↦ match x with | .inr y => y | .inl _ => a) ?_ ?_ ?_
        · rintro (y | y) hy
          · exact absurd ((G.mem_neighborFinset _ _).mp hy) (by simp [G])
          · have hadj : G.Adj (.inr a) (.inr y) := (G.mem_neighborFinset _ _).mp hy
            exact ((⊤ : SimpleGraph (Fin 3)).mem_neighborFinset a y).mpr (sum_adj_inr.mp hadj)
        · rintro (y₁ | y₁) hy₁ (y₂ | y₂) hy₂ heq
          · exact absurd ((G.mem_neighborFinset _ _).mp hy₁) (by simp [G])
          · exact absurd ((G.mem_neighborFinset _ _).mp hy₁) (by simp [G])
          · exact absurd ((G.mem_neighborFinset _ _).mp hy₂) (by simp [G])
          · exact congrArg Sum.inr heq
        · intro y hy
          exact ⟨.inr y, (G.mem_neighborFinset _ _).mpr
            (sum_adj_inr.mpr (((⊤ : SimpleGraph (Fin 3)).mem_neighborFinset a y).mp hy)), rfl⟩
      rw [hbij, card_neighborFinset_eq_degree]
      exact IsRegularOfDegree.top a
  have hdeg_pos : ∀ v : Fin 3 ⊕ Fin 3, 0 < @SimpleGraph.degree _ G v (Subtype.fintype _) :=
    fun v ↦ by
      rw [congrArg (@SimpleGraph.degree _ G v) (Subsingleton.elim _ _), hreg v]
      norm_num
  have hcc : G.cheegerConstant = 0 :=
    (G.cheegerConstant_eq_zero_iff (by simp) hdeg_pos).mpr hnotconn
  have hmu1 : G.normAdjEigenvalue ⟨1, by simp⟩ = 1 :=
    (G.normAdjEigenvalue_one_eq_one_iff (by simp)).mpr hnotconn
  exact ⟨hnotconn, hnbip, hvt, hreg, hcc, hmu1⟩

/-! ### 2. Cayley Graphs of Simple or Odd-Order Groups and Sharpness Counterexample -/

section CayleySpectralGap

/-- Cheeger-based lower spectral gap bound for connected Cayley graphs of finite simple or
odd-order groups of order at least `3`:
`((√3 - 1)^2 / 8) * h(mulCayley S)^2 ≤ 1 + μ_{n-1}(mulCayley S)`. -/
theorem mulCayley_cheegerConstant_sq_le_one_add_normAdjEigenvalue_last
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S : Set G}
    [DecidableRel (mulCayley S).Adj] (hgen : Subgroup.closure S = ⊤)
    (hG : IsSimpleGroup G ∨ Odd (Fintype.card G)) (hcard : 3 ≤ Fintype.card G) :
    ((Real.sqrt 3 - 1) ^ 2 / 8) * (mulCayley S).cheegerConstant ^ 2 ≤
      1 + (mulCayley S).normAdjEigenvalue ⟨Fintype.card G - 1, by omega⟩ := by
  have heq :=
    (mulCayley_not_isBipartite_and_normAdjEigenvalue_last_eq_penultimate hgen hG hcard).2.2
  rw [heq]
  exact sqrt_three_sub_one_sq_div_eight_mul_cheegerConstant_sq_le (mulCayley S) (by omega)

/-- Spectral-gap lower bound for connected Cayley graphs of finite simple or odd-order groups of
order at least `3`:
`2 * (√(1 + (1 - μ₁(mulCayley S)) / 4) - 1)^2 ≤ 1 + μ_{n-1}(mulCayley S)`. -/
theorem mulCayley_two_mul_sqrt_gap_sq_le_one_add_normAdjEigenvalue_last
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S : Set G}
    [DecidableRel (mulCayley S).Adj] (hgen : Subgroup.closure S = ⊤)
    (hG : IsSimpleGroup G ∨ Odd (Fintype.card G)) (hcard : 3 ≤ Fintype.card G) :
    2 * (Real.sqrt (1 + (1 - (mulCayley S).normAdjEigenvalue ⟨1, by omega⟩) / 4) - 1) ^ 2 ≤
      1 + (mulCayley S).normAdjEigenvalue ⟨Fintype.card G - 1, by omega⟩ := by
  have heq :=
    (mulCayley_not_isBipartite_and_normAdjEigenvalue_last_eq_penultimate hgen hG hcard).2.2
  rw [heq]
  exact two_mul_sqrt_gap_sq_le_one_add_normAdjEigenvalue_penultimate (mulCayley S) (by omega)

/-- Counterexample showing sharpness of `3 ≤ Fintype.card G`: on `G := Multiplicative (ZMod 2)`
with generating set `S := {Multiplicative.ofAdd 1}`, `G` is a finite simple group and
`mulCayley S` is connected (`Subgroup.closure S = ⊤`), yet `-1 < μ_n` fails (`μ_n = -1`) and both
Cayley spectral-gap lower bounds fail (`1 + μ_n = 0 < LHS`). -/
theorem zmod_two_mulCayley_spectralGap_counterexample :
    let G := Multiplicative (ZMod 2)
    let S : Set G := {Multiplicative.ofAdd 1}
    IsSimpleGroup G ∧ Subgroup.closure S = ⊤ ∧ (mulCayley S).Connected ∧
      ¬ (-1 < (mulCayley S).normAdjEigenvalue ⟨Fintype.card G - 1, by decide⟩) ∧
      ¬ (((Real.sqrt 3 - 1) ^ 2 / 8) * (mulCayley S).cheegerConstant ^ 2 ≤
        1 + (mulCayley S).normAdjEigenvalue ⟨Fintype.card G - 1, by decide⟩) ∧
      ¬ (2 * (Real.sqrt (1 + (1 - (mulCayley S).normAdjEigenvalue ⟨1, by decide⟩) / 4) - 1) ^ 2 ≤
        1 + (mulCayley S).normAdjEigenvalue ⟨Fintype.card G - 1, by decide⟩) := by
  intro G S
  obtain ⟨hsimple, hgen, hconn, _, hcc, hmu⟩ := zmod_two_mulCayley_bipartite_counterexample
  have hmu_last : (mulCayley S).normAdjEigenvalue ⟨Fintype.card G - 1, by decide⟩ = -1 := by
    have hidx : (⟨Fintype.card G - 1, by decide⟩ : Fin (Fintype.card G)) = ⟨1, by decide⟩ :=
      Fin.ext (by decide)
    rw [hidx]
    exact hmu
  have hsqrt3 : 1 < Real.sqrt 3 :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt32 : 1 < Real.sqrt (3 / 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (3 / 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hsimple, hgen, hconn, ?_, ?_, ?_⟩
  · rw [hmu_last]
    linarith
  · rw [hcc, hmu_last]
    have hpos : 0 < ((Real.sqrt 3 - 1) ^ 2 / 8) * (1 : ℝ) ^ 2 := by
      have : 0 < Real.sqrt 3 - 1 := sub_pos.mpr hsqrt3
      positivity
    linarith
  · rw [hmu_last, show (⟨1, by decide⟩ : Fin (Fintype.card G)) =
      ⟨Fintype.card G - 1, by decide⟩ from Fin.ext (by decide), hmu_last]
    have hval : (1 : ℝ) + (1 - (-1 : ℝ)) / 4 = 3 / 2 := by norm_num
    rw [hval]
    have hpos : 0 < 2 * (Real.sqrt (3 / 2) - 1) ^ 2 := by
      have : 0 < Real.sqrt (3 / 2) - 1 := sub_pos.mpr hsqrt32
      positivity
    linarith

end CayleySpectralGap

/-! ### 3. End-to-End Intended-Domain Main-Theorem Witnesses (`C₅` and `A₅`) -/

section IntendedDomainWitnesses

/-- Every cycle graph `cycleGraph (n + 1)` is vertex-transitive. -/
theorem cycleGraph_isVertexTransitive (n : ℕ) : (cycleGraph (n + 1)).IsVertexTransitive := by
  rw [cycleGraph_eq_circulantGraph n]
  exact circulantGraph_isVertexTransitive {1}

/-- End-to-end intended-domain witness on `C₅ = cycleGraph 5`: `C₅` is connected, non-bipartite,
vertex-transitive, non-complete (`C₅ ≠ ⊤`), of maximum degree `2` and conductance `1 / 2`, and
strictly positively attains both vertex-transitive spectral-gap lower bounds. -/
theorem cycleGraph_five_vertexTransitive_gap_witness :
    let G := cycleGraph 5
    G.Connected ∧
      ¬ G.IsBipartite ∧
      G.IsVertexTransitive ∧
      G ≠ ⊤ ∧
      G.maxDegree = 2 ∧
      G.cheegerConstant = 1 / 2 ∧
      0 < min (2 / (G.maxDegree : ℝ)) (((Real.sqrt 3 - 1) ^ 2 / 8) * G.cheegerConstant ^ 2) ∧
      0 < min (2 / (G.maxDegree : ℝ))
        (2 * (Real.sqrt (1 + (1 - G.normAdjEigenvalue ⟨1, by simp⟩) / 4) - 1) ^ 2) ∧
      min (2 / (G.maxDegree : ℝ)) (((Real.sqrt 3 - 1) ^ 2 / 8) * G.cheegerConstant ^ 2) ≤
        1 + G.normAdjEigenvalue ⟨4, by simp⟩ ∧
      min (2 / (G.maxDegree : ℝ))
        (2 * (Real.sqrt (1 + (1 - G.normAdjEigenvalue ⟨1, by simp⟩) / 4) - 1) ^ 2) ≤
        1 + G.normAdjEigenvalue ⟨4, by simp⟩ := by
  intro G
  obtain ⟨hconn, hnbip, hne_top, hcc, _, _, _⟩ := penultimate_bound_cycleGraph_five_witness
  have hvt : G.IsVertexTransitive := cycleGraph_isVertexTransitive 4
  have hmax : G.maxDegree = 2 := by
    have hreg := IsVertexTransitive.isRegularOfDegree_maxDegree hvt
    rw [← hreg 0]
    exact cycleGraph_degree_three_le (n := 2)
  have hsqrt3 : 1 < Real.sqrt 3 :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos_deg : (0 : ℝ) < 2 / (G.maxDegree : ℝ) := by rw [hmax]; norm_num
  have hpos_cc : 0 < ((Real.sqrt 3 - 1) ^ 2 / 8) * G.cheegerConstant ^ 2 := by
    have : 0 < Real.sqrt 3 - 1 := sub_pos.mpr hsqrt3
    rw [hcc]
    positivity
  have hmu1_lt : G.normAdjEigenvalue ⟨1, by simp⟩ < 1 :=
    hconn.normAdjEigenvalue_one_lt_one (by simp)
  have hsqrt_gap : 1 < Real.sqrt (1 + (1 - G.normAdjEigenvalue ⟨1, by simp⟩) / 4) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + (1 - G.normAdjEigenvalue ⟨1, by simp⟩) / 4) :=
          Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hpos_gap : 0 < 2 * (Real.sqrt (1 + (1 - G.normAdjEigenvalue ⟨1, by simp⟩) / 4) - 1) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hsqrt_gap))
  have hbound_cc :=
    IsVertexTransitive.min_two_div_maxDegree_cheeger_le_one_add_last hnbip hvt
  have hbound_gap :=
    IsVertexTransitive.min_two_div_maxDegree_gap_le_one_add_last hnbip hvt
  exact ⟨hconn, hnbip, hvt, hne_top, hmax, hcc, lt_min hpos_deg hpos_cc, lt_min hpos_deg hpos_gap,
    hbound_cc, hbound_gap⟩

private lemma card_alternatingGroup_fin_five :
    Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  have h2 := two_mul_card_alternatingGroup (α := Fin 5)
  rw [Fintype.card_perm, Fintype.card_fin] at h2
  have hfac : Nat.factorial 5 = 120 := by decide
  omega

/-- End-to-end non-abelian simple Cayley witness on `A₅ = alternatingGroup (Fin 5)` with
generators `g₂ = (0 1)(2 3)` and `g₅ = (0 1 2 3 4)`: `A₅` is finite, simple, non-abelian, and of
even order `60 ≥ 3`, `S = {g₂, g₅}` generates `A₅`, `mulCayley S ≠ ⊤` is connected and
non-bipartite with `-1 < μ_{59}` and `0 < h(mulCayley S)`, and both Cayley spectral-gap lower
bounds are strictly positive and hold on `mulCayley S`. -/
theorem alternatingGroup_five_mulCayley_gap_witness :
    let g₂ : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
          Equiv.Perm.sign_swap (by decide)]
        decide⟩
    let g₅ : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul,
          Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
          Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
        decide⟩
    let S : Set (alternatingGroup (Fin 5)) := {g₂, g₅}
    ∀ [DecidableRel (mulCayley S).Adj],
      IsSimpleGroup (alternatingGroup (Fin 5)) ∧
        Fintype.card (alternatingGroup (Fin 5)) = 60 ∧
        Even (Fintype.card (alternatingGroup (Fin 5))) ∧
        (¬ ∀ a b : alternatingGroup (Fin 5), a * b = b * a) ∧
        3 ≤ Fintype.card (alternatingGroup (Fin 5)) ∧
        Subgroup.closure S = ⊤ ∧
        mulCayley S ≠ ⊤ ∧
        (mulCayley S).Connected ∧
        ¬ (mulCayley S).IsBipartite ∧
        -1 < (mulCayley S).normAdjEigenvalue ⟨Fintype.card (alternatingGroup (Fin 5)) - 1,
          by rw [card_alternatingGroup_fin_five]; omega⟩ ∧
        0 < (mulCayley S).cheegerConstant ∧
        0 < ((Real.sqrt 3 - 1) ^ 2 / 8) * (mulCayley S).cheegerConstant ^ 2 ∧
        0 < 2 * (Real.sqrt (1 + (1 - (mulCayley S).normAdjEigenvalue ⟨1,
          by rw [card_alternatingGroup_fin_five]; omega⟩) / 4) - 1) ^ 2 ∧
        ((Real.sqrt 3 - 1) ^ 2 / 8) * (mulCayley S).cheegerConstant ^ 2 ≤
          1 + (mulCayley S).normAdjEigenvalue ⟨Fintype.card (alternatingGroup (Fin 5)) - 1,
            by rw [card_alternatingGroup_fin_five]; omega⟩ ∧
        2 * (Real.sqrt (1 + (1 - (mulCayley S).normAdjEigenvalue ⟨1,
          by rw [card_alternatingGroup_fin_five]; omega⟩) / 4) - 1) ^ 2 ≤
          1 + (mulCayley S).normAdjEigenvalue ⟨Fintype.card (alternatingGroup (Fin 5)) - 1,
            by rw [card_alternatingGroup_fin_five]; omega⟩ := by
  classical
  intro g₂ g₅ S _
  obtain ⟨hsimple, _, hnonab, hcard3, hgen, hne_top, hnbip⟩ :=
    alternatingGroup_five_mulCayley_witness
  have hcard60 := card_alternatingGroup_fin_five
  have heven : Even (Fintype.card (alternatingGroup (Fin 5))) := by
    rw [hcard60]
    exact ⟨30, rfl⟩
  have hconn : (mulCayley S).Connected := mulCayley_connected_iff.mpr hgen
  have hgt_neg1 :=
    (mulCayley_not_isBipartite_and_normAdjEigenvalue_last_eq_penultimate hgen
      (Or.inl hsimple) hcard3).2.1
  have hcc_pos : 0 < (mulCayley S).cheegerConstant :=
    (mulCayley S).cheegerConstant_pos_of_connected hconn (by omega)
  have hsqrt3 : 1 < Real.sqrt 3 :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos_cc : 0 < ((Real.sqrt 3 - 1) ^ 2 / 8) * (mulCayley S).cheegerConstant ^ 2 := by
    have : 0 < Real.sqrt 3 - 1 := sub_pos.mpr hsqrt3
    positivity
  have hmu1_lt : (mulCayley S).normAdjEigenvalue ⟨1, by omega⟩ < 1 :=
    hconn.normAdjEigenvalue_one_lt_one (by omega)
  have hsqrt_gap :
      1 < Real.sqrt (1 + (1 - (mulCayley S).normAdjEigenvalue ⟨1, by omega⟩) / 4) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + (1 - (mulCayley S).normAdjEigenvalue ⟨1, by omega⟩) / 4) :=
          Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hpos_gap :
      0 < 2 * (Real.sqrt (1 + (1 - (mulCayley S).normAdjEigenvalue ⟨1, by omega⟩) / 4) - 1) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hsqrt_gap))
  have hbound_cc :=
    mulCayley_cheegerConstant_sq_le_one_add_normAdjEigenvalue_last hgen
      (Or.inl hsimple) hcard3
  have hbound_gap :=
    mulCayley_two_mul_sqrt_gap_sq_le_one_add_normAdjEigenvalue_last hgen
      (Or.inl hsimple) hcard3
  exact ⟨hsimple, hcard60, heven, hnonab, hcard3, hgen, hne_top, hconn, hnbip, hgt_neg1,
    hcc_pos, hpos_cc, hpos_gap, hbound_cc, hbound_gap⟩

end IntendedDomainWitnesses

end Papers.arxiv_2310_17520
