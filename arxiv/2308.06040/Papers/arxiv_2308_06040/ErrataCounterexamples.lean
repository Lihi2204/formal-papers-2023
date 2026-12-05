module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Chauhan, A. Satyanarayana Reddy,
   "Algebraic connectivity of Kronecker products of line graphs", arXiv:2308.06040,
   https://arxiv.org/abs/2308.06040, DOI: https://doi.org/10.1142/S1793830923500751. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06040.CutpointAndDas
public import Papers.arxiv_2308_06040.Defs
public import Papers.arxiv_2308_06040.DiameterFourTrees
public import Papers.arxiv_2308_06040.DoubleStars
public import Papers.arxiv_2308_06040.Isomorphisms
public import Papers.arxiv_2308_06040.KroneckerSpectrum
public import Papers.arxiv_2308_06040.RestrictedGraphs
public import Papers.arxiv_2308_06040.WindmillGraphs

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import PaperLib.Combinatorics.SpectralGraph.BoxProduct

/-!
# Counterexamples on Genuine Paper-Domain Graphs for Compiled-Source Discrepancies

This module commits compiling Lean 4 counterexamples on genuine graphs satisfying every standing
assumption of `main.tex` for each discrepancy documented in
`README.md#formalization-notes`, under standard Lean axioms:

1. **Corollary `cor:integral2` (`main.tex:495-501`, `main.tex:514`)**:
   - `cor_integral2_counterexample_star_three` (`K_{1,2} = P_3` with `m = 3`) and
     `cor_integral2_counterexample_star_four` (`K_{1,3}` with `m = 2`) satisfy `classS m G` and
     `IsLaplacianIntegral (betaProd m G)` without being double stars `T(1, s, t)` (`s, t ≥ 2`).
   - `cor_integral2_eigenvalue_typo_counterexample` (`T(1, 3, 3)`): `(3 + 3 - 1 : ℝ) = 5` is not
     an eigenvalue of `L(L(T(1, 3, 3)))`, whereas `(3 + 3 + 1 : ℝ) = 7` is.
2. **Definition of `P(δ)` and `thm:smallQ` (`main.tex:548-554`)**:
   - `kSumFiveThreeFive` (`K_5 ⊕_3 K_5`, `δ = 4`, `r = 5`, `k = 3`) satisfies `r - 2 ≥ k ≥ 0`
     and has twin degree-`4` vertices `{0, 1}` with identical closed neighborhoods, yet
     `kSumFiveThreeFive.minSignlessLapEigenvalue ≤ 20 / 7 < 3 = δ - 1` (showing why the sharp
     condition `2k ≤ 2r - δ - 1` is required).
3. **Remark on `W'(η, 2) × K_2` (`main.tex:820`)**:
   - `windmill_two_remark_counterexample`: `windRoot5 η 2 2 - windRoot3 η 2 2 < 1` for all
     `η ≥ 2` (in particular `η = 3`), refuting `λ_5 - λ_3 ≥ 1` while confirming `a = λ_3 < λ_5`.
4. **Corollary `thm:corW'(n,u)` Parts 1 & 2 (`main.tex:923-931`)**:
   - `cor_child1_omitted_factor_counterexample`: for `T = diameterFourTree 3 (fun _ ↦ 2)` and
     `m = 3`, `a(W'(3, 3)) < a(β_3(T))`, showing the `(m - 1)` factor cannot be omitted.
   - `cor_child2_nonroot_counterexample`: `nonrootTree` (a `9`-vertex rooted tree whose non-root
     vertex `1` has `η = 3` children `2, 3, 4` and degree `4`, with `2` and `3` each having `2`
     leaf children) satisfies `3 - √6 = a(W'(3, 3)) < 3 / 5 ≤ a(β_2(nonrootTree))`, showing
     `d_T(w)` (or `w = root`) is required in Part 2.
-/

@[expose] public section

namespace Papers.arxiv_2308_06040

open Matrix SimpleGraph PaperLib.SimpleGraph Polynomial
open scoped Matrix

/-! ### 1. Corollary `cor:integral2` Star Counterexamples and Eigenvalue Typo -/

section ErratumIntegral

/-- `K_{1,2} = P_3` (`starGraph (0 : Fin 3)`) with `m = 3` satisfies `classS 3` and
`IsLaplacianIntegral (betaProd 3 _)`, refuting the unguarded forward implication of
`cor:integral2` (`main.tex:495-501`). -/
theorem cor_integral2_counterexample_star_three :
    classS 3 (starGraph (0 : Fin 3)) ∧
      IsLaplacianIntegral (betaProd 3 (starGraph (0 : Fin 3))) ∧
      ¬ ∃ s t : ℕ, 2 ≤ s ∧ 2 ≤ t ∧
        Nonempty (starGraph (0 : Fin 3) ≃g doubleStarPathGraph 1 s t) := by
  have hS : classS 3 (starGraph (0 : Fin 3)) :=
    (classS_iff_of_isStarGraph (isStarGraph_starGraph (0 : Fin 3)) 3).mpr
      (Or.inl ⟨Fintype.card_fin 3, le_rfl⟩)
  have hInt : IsLaplacianIntegral (betaProd 3 (starGraph (0 : Fin 3))) :=
    (isLaplacianIntegral_betaProd_iff hS).mpr (Or.inr (Or.inl ⟨le_rfl, ⟨Iso.refl⟩⟩))
  refine ⟨hS, hInt, ?_⟩
  rintro ⟨s, t, hs, ht, ⟨e⟩⟩
  have hcard := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  omega

/-- `K_{1,3}` (`starGraph (0 : Fin 4)`) with `m = 2` satisfies `classS 2` and
`IsLaplacianIntegral (betaProd 2 _)`, refuting the unguarded forward implication of
`cor:integral2` (`main.tex:495-501`). -/
theorem cor_integral2_counterexample_star_four :
    classS 2 (starGraph (0 : Fin 4)) ∧
      IsLaplacianIntegral (betaProd 2 (starGraph (0 : Fin 4))) ∧
      ¬ ∃ s t : ℕ, 2 ≤ s ∧ 2 ≤ t ∧
        Nonempty (starGraph (0 : Fin 4) ≃g doubleStarPathGraph 1 s t) := by
  have hS := starGraph_fin_four_classS_two_witness.1
  have hInt : IsLaplacianIntegral (betaProd 2 (starGraph (0 : Fin 4))) :=
    (isLaplacianIntegral_betaProd_iff hS).mpr (Or.inl ⟨rfl, ⟨Iso.refl⟩⟩)
  exact ⟨hS, hInt, starGraph_fin_four_classS_two_witness.2.2.2⟩

/-- For `T(1, 3, 3)`, `(3 + 3 - 1 : ℝ) = 5` is not an eigenvalue of `L(L(T(1, 3, 3)))`
(refuting the misprint `s + t - 1` at `main.tex:514`), whereas `(3 + 3 + 1 : ℝ) = 7` is a root. -/
theorem cor_integral2_eigenvalue_typo_counterexample :
    let _ := Classical.decRel (doubleStarPathGraph 1 3 3).lineGraph.Adj
    ((doubleStarPathGraph 1 3 3).lineGraph.lapMatrix ℝ).charpoly.eval ((3 : ℝ) + 3 - 1) ≠ 0 ∧
      ((doubleStarPathGraph 1 3 3).lineGraph.lapMatrix ℝ).charpoly.eval ((3 : ℝ) + 3 + 1) = 0 := by
  intro _
  rw [charpoly_lapMatrix_lineGraph_doubleStar_one (by decide : 1 ≤ 3) (by decide : 1 ≤ 3)]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  norm_num

end ErratumIntegral

/-! ### 2. De Lima Family `k`-Sum Bound (`main.tex:548-554`) -/

section ErratumDeLima

/-- The `7`-vertex graph `K_5 ⊕_3 K_5` (`δ = 4`, `r = 5`, `k = 3`), formed by identifying two
`K_5` cliques along `{2, 3, 4}`. -/
def kSumFiveThreeFive : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ((u.1 ≤ 4 ∧ v.1 ≤ 4) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩)
    (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

instance instDecidableRelKSumFiveThreeFiveAdj : DecidableRel kSumFiveThreeFive.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- `kSumFiveThreeFive` satisfies the `3`-sum decomposition of `K_5` and `K_5` with
`r - 2 ≥ k ≥ 0` (`main.tex:548`), has distinct degree-`4` twin vertices `0 ≠ 1` sharing the same
closed neighborhood, yet violates `thm:smallQ`'s conclusion `q_min^1(G) = δ - 1 = 3` (in fact
`q_min^1(G) ≤ 20 / 7 < 3`). -/
theorem deLima_kSum_bound_counterexample :
    let S₁ : Finset (Fin 7) := Finset.univ.filter fun u : Fin 7 ↦ u.1 ≤ 4
    let S₂ : Finset (Fin 7) := Finset.univ.filter fun u : Fin 7 ↦ 2 ≤ u.1
    IsKSumDecomposition kSumFiveThreeFive (⊤ : SimpleGraph (Fin 5)) 5 S₁ S₂ 3 ∧
      (4 < 5 ∧ 3 ≤ 5 - 2) ∧
      ((0 : Fin 7) ≠ 1 ∧ kSumFiveThreeFive.degree 0 = 4 ∧ kSumFiveThreeFive.degree 1 = 4 ∧
        insert (0 : Fin 7) (kSumFiveThreeFive.neighborSet 0) =
          insert (1 : Fin 7) (kSumFiveThreeFive.neighborSet 1)) ∧
      kSumFiveThreeFive.minSignlessLapEigenvalue ≤ (20 : ℝ) / 7 ∧
      kSumFiveThreeFive.minSignlessLapEigenvalue < (4 : ℝ) - 1 := by
  intro S₁ S₂
  have hU : S₁ ∪ S₂ = Finset.univ := by decide
  have hI : (S₁ ∩ S₂).card = 3 := by decide
  have hS₂ : S₂.card = 5 := by decide
  have hS1_iso : Nonempty (kSumFiveThreeFive.induce (S₁ : Set (Fin 7)) ≃g
      (⊤ : SimpleGraph (Fin 5))) := by
    let e : (S₁ : Set (Fin 7)) ≃ Fin 5 :=
      { toFun := fun u ↦ ⟨u.1.1, by
          have := (Finset.mem_filter.mp u.2).2; omega⟩
        invFun := fun i ↦ ⟨⟨i.1, Nat.lt_trans i.isLt (by decide)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ i.isLt⟩⟩
        left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun i ↦ Fin.ext rfl }
    refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
    have hu4 := (Finset.mem_filter.mp u.2).2
    have hv4 := (Finset.mem_filter.mp v.2).2
    simp only [induce_adj, top_adj, ne_eq, kSumFiveThreeFive, hu4, hv4, and_self, true_or,
      and_true, e, Equiv.coe_fn_mk, Fin.ext_iff]
  have hS2_top : kSumFiveThreeFive.induce (S₂ : Set (Fin 7)) = ⊤ := by
    ext u v
    have hu2 := (Finset.mem_filter.mp u.2).2
    have hv2 := (Finset.mem_filter.mp v.2).2
    simp only [induce_adj, top_adj, ne_eq, kSumFiveThreeFive, hu2, hv2, and_self, or_true,
      and_true, Subtype.ext_iff]
  have he : ∀ u v : Fin 7, kSumFiveThreeFive.Adj u v →
      (u ∈ S₁ ∧ v ∈ S₁) ∨ (u ∈ S₂ ∧ v ∈ S₂) := by
    intro u v huv
    rcases huv.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  have hdeg0 : kSumFiveThreeFive.degree 0 = 4 := by decide
  have hdeg1 : kSumFiveThreeFive.degree 1 = 4 := by decide
  have hN01 : insert (0 : Fin 7) (kSumFiveThreeFive.neighborSet 0) =
      insert (1 : Fin 7) (kSumFiveThreeFive.neighborSet 1) := by
    ext x
    fin_cases x <;> decide
  let y : Fin 7 → ℝ := ![1, 1, -1, -1, -1, 1, 1]
  let yi : Fin 7 → ℤ := ![1, 1, -1, -1, -1, 1, 1]
  have hyi : ∀ i : Fin 7, y i = (yi i : ℝ) := fun i ↦ by fin_cases i <;> norm_num [y, yi]
  have hy_dot : y ⬝ᵥ y = 7 := by
    simp [y, dotProduct, Fin.sum_univ_succ]
    norm_num
  have hy_quad_int :
      ∑ i : Fin 7,
        yi i * ((∑ j ∈ kSumFiveThreeFive.neighborFinset i, yi j) +
          (kSumFiveThreeFive.degree i : ℤ) * yi i) = 20 := by
    decide
  have hy_quad : y ⬝ᵥ (kSumFiveThreeFive.signlessLapMatrix ℝ *ᵥ y) = 20 := by
    rw [← genSignlessLapMatrix_one]
    simp only [dotProduct, genSignlessLapMatrix_mulVec_apply, Nat.cast_one, one_mul, hyi]
    have hcast := congrArg (Int.cast (R := ℝ)) hy_quad_int
    push_cast at hcast
    exact hcast
  have hq_mul := minGenSignlessLapEigenvalue_mul_dotProduct_le kSumFiveThreeFive 1 y
  rw [minGenSignlessLapEigenvalue_one, genSignlessLapMatrix_one, hy_dot, hy_quad] at hq_mul
  have hq_le : kSumFiveThreeFive.minSignlessLapEigenvalue ≤ (20 : ℝ) / 7 := by linarith
  exact ⟨⟨hU, hI, hS₂, hS1_iso, hS2_top, he⟩, by norm_num,
    ⟨by decide, hdeg0, hdeg1, hN01⟩, hq_le, by linarith⟩

end ErratumDeLima

/-! ### 3. Remark on `W'(η, 2) × K_2` (`main.tex:820`) -/

section ErratumWindmillRemark

/-- In `main.tex:820`, the inequality `λ_5 - λ_3 ≥ 1` fails for every `η ≥ 2` (in particular
`η = 3`), while the Remark's algebraic connectivity equality `a(W'(η, 2) × K_2) = λ_3` and strict
inequality `λ_3 < λ_5` hold. -/
theorem windmill_two_remark_counterexample :
    windRoot5 3 2 2 - windRoot3 3 2 2 < 1 ∧
      (∀ η : ℕ, 2 ≤ η → windRoot5 η 2 2 - windRoot3 η 2 2 < 1) ∧
      ((extendedWindmillGraph 3 2).tensorProd (⊤ : SimpleGraph (Fin 2))).algebraicConnectivity =
        windRoot3 3 2 2 ∧
      windRoot3 3 2 2 < windRoot5 3 2 2 := by
  refine ⟨windRoot5_sub_windRoot3_lt_one (by decide),
    fun η hη ↦ windRoot5_sub_windRoot3_lt_one hη, ?_, windRoot3_two_two_lt_windRoot5 (by decide)⟩
  rw [algebraicConnectivity_extendedWindmillGraph_two_tensorProd_two (by decide)]
  have hr := windRoot3_isRoot (η := 3) (μ := 2) (m := 2) (by decide)
  dsimp only at hr
  norm_num at hr
  have hlt1 : windRoot3 3 2 2 < 1 :=
    (windRoot3_two_two_lt_windRoot1 (by decide : 2 ≤ 3)).trans
      (windRoot1_lt_one (by decide : 1 ≤ 3) (by decide : 2 ≤ 2))
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hprod : (windRoot3 3 2 2 - (3 - Real.sqrt 5) / 2) *
      (windRoot3 3 2 2 - (3 + Real.sqrt 5) / 2) = 0 := by
    linear_combination hr - (1 / 4 : ℝ) * hsq
  rcases mul_eq_zero.mp hprod with h1 | h2
  · norm_num; linarith
  · exfalso; linarith

end ErratumWindmillRemark

/-! ### 4. Corollary `thm:corW'(n,u)` Parts 1 & 2 (`main.tex:923-931`) -/

section ErratumDiameterFourCorollary

/-- Part 1 counterexample (`main.tex:925-927`): for `T = T(10, 3; 2, 2, 2)` and `m = 3`,
`a(W'(3, 3)) < a(β_3(T))` because the `(m - 1)` factor was omitted on the RHS. -/
theorem cor_child1_omitted_factor_counterexample :
    let T := diameterFourTree 3 (fun _ : Fin 3 ↦ 2)
    T.IsTree ∧
      (extendedWindmillGraph 3 3).algebraicConnectivity = 3 - Real.sqrt 6 ∧
      (betaProd 3 T).algebraicConnectivity = 2 * (3 - Real.sqrt 6) ∧
      (extendedWindmillGraph 3 3).algebraicConnectivity < (betaProd 3 T).algebraicConnectivity := by
  intro T
  have hT : T.IsTree := isTree_diameterFourTree 3 _
  have h24 : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hW : (extendedWindmillGraph 3 3).algebraicConnectivity = 3 - Real.sqrt 6 := by
    rw [algebraicConnectivity_extendedWindmillGraph_eq_windRoot1 (by decide) (by decide)]
    have hr := windRoot1_isRoot (η := 3) (μ := 3) (by decide)
    norm_num at hr
    have hlt1 : windRoot1 3 3 < 1 := windRoot1_lt_one (by decide) (by decide)
    have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hsqrt6_gt : 2 < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hprod : (windRoot1 3 3 - (3 - Real.sqrt 6)) *
        (windRoot1 3 3 - (3 + Real.sqrt 6)) = 0 := by
      linear_combination hr - hsq
    rcases mul_eq_zero.mp hprod with h1 | h2
    · linarith
    · exfalso; linarith
  have hL : T.lineGraph ≃g extendedWindmillGraph 3 3 :=
    lineGraph_diameterFourTree_const_iso_extendedWindmill 3 3 (by decide)
  have hB : (betaProd 3 T).algebraicConnectivity = 2 * (3 - Real.sqrt 6) := by
    let eB : betaProd 3 T ≃g (extendedWindmillGraph 3 3).tensorProd (⊤ : SimpleGraph (Fin 3)) :=
      { toEquiv := Equiv.prodCongr hL.toEquiv (Equiv.refl (Fin 3))
        map_rel_iff' := fun {x y} ↦ by
          change ((extendedWindmillGraph 3 3).tensorProd (⊤ : SimpleGraph (Fin 3))).Adj
              (hL x.1, x.2) (hL y.1, y.2) ↔ (betaProd 3 T).Adj x y
          rw [tensorProd_adj, betaProd_adj, top_adj]
          dsimp only
          rw [hL.map_rel_iff] }
    rw [eB.algebraicConnectivity_eq,
      algebraicConnectivity_extendedWindmillGraph_tensorProd_top (by decide) (by decide)
        (by decide)]
    norm_num
    rw [h24]
    ring
  have hsqrt6 : Real.sqrt 6 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨hT, hW, hB, by linarith⟩

/-- A `9`-vertex rooted tree at root `0` whose non-root vertex `1` has `η = 3` children
`{2, 3, 4}` (and total degree `4 = η + 1`), where `2` and `3` each have `μ = 2` pendant leaf
children `{5, 6}` and `{7, 8}` and `4` is a leaf. -/
def nonrootTree : SimpleGraph (Fin 9) where
  Adj a b :=
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 1 ∧ (b = 2 ∨ b = 3 ∨ b = 4)) ∨ ((a = 2 ∨ a = 3 ∨ a = 4) ∧ b = 1) ∨
    (a = 2 ∧ (b = 5 ∨ b = 6)) ∨ ((a = 5 ∨ a = 6) ∧ b = 2) ∨
    (a = 3 ∧ (b = 7 ∨ b = 8)) ∨ ((a = 7 ∨ a = 8) ∧ b = 3)
  symm := ⟨fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> revert h <;> decide⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> revert h <;> decide⟩

instance instDecidableRelNonrootTreeAdj : DecidableRel nonrootTree.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma nonrootTree_isBridge_of_cut {u v : Fin 9} (S : Finset (Fin 9))
    (h : u ∈ S ∧ v ∉ S ∧ ∀ a ∈ S, ∀ b ∉ S, nonrootTree.Adj a b → s(a, b) = s(u, v)) :
    nonrootTree.IsBridge s(u, v) := by
  refine isBridge_iff.mpr fun ⟨w⟩ ↦ ?_
  obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart (S : Set (Fin 9)) h.1 h.2.1
  obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp d.adj
  exact hne (h.2.2 _ hd1 _ hd2 hadj)

private lemma nonrootTree_isBridge_of_adj {u v : Fin 9} (h : nonrootTree.Adj u v) :
    nonrootTree.IsBridge s(u, v) := by
  have hb01 : nonrootTree.IsBridge s(0, 1) := nonrootTree_isBridge_of_cut {0} (by decide)
  have hb12 : nonrootTree.IsBridge s(1, 2) := by
    rw [Sym2.eq_swap]; exact nonrootTree_isBridge_of_cut {2, 5, 6} (by decide)
  have hb13 : nonrootTree.IsBridge s(1, 3) := by
    rw [Sym2.eq_swap]; exact nonrootTree_isBridge_of_cut {3, 7, 8} (by decide)
  have hb14 : nonrootTree.IsBridge s(1, 4) := by
    rw [Sym2.eq_swap]; exact nonrootTree_isBridge_of_cut {4} (by decide)
  have hb25 : nonrootTree.IsBridge s(2, 5) := by
    rw [Sym2.eq_swap]; exact nonrootTree_isBridge_of_cut {5} (by decide)
  have hb26 : nonrootTree.IsBridge s(2, 6) := by
    rw [Sym2.eq_swap]; exact nonrootTree_isBridge_of_cut {6} (by decide)
  have hb37 : nonrootTree.IsBridge s(3, 7) := by
    rw [Sym2.eq_swap]; exact nonrootTree_isBridge_of_cut {7} (by decide)
  have hb38 : nonrootTree.IsBridge s(3, 8) := by
    rw [Sym2.eq_swap]; exact nonrootTree_isBridge_of_cut {8} (by decide)
  fin_cases u <;> fin_cases v
  all_goals first
    | (exfalso; revert h; decide)
    | exact hb01 | (rw [Sym2.eq_swap]; exact hb01)
    | exact hb12 | (rw [Sym2.eq_swap]; exact hb12)
    | exact hb13 | (rw [Sym2.eq_swap]; exact hb13)
    | exact hb14 | (rw [Sym2.eq_swap]; exact hb14)
    | exact hb25 | (rw [Sym2.eq_swap]; exact hb25)
    | exact hb26 | (rw [Sym2.eq_swap]; exact hb26)
    | exact hb37 | (rw [Sym2.eq_swap]; exact hb37)
    | exact hb38 | (rw [Sym2.eq_swap]; exact hb38)

theorem nonrootTree_isTree : nonrootTree.IsTree := by
  refine ⟨⟨fun u v ↦ ?_⟩, isAcyclic_iff_forall_adj_isBridge.mpr fun _ _ h ↦
    nonrootTree_isBridge_of_adj h⟩
  have h0 : ∀ w : Fin 9, nonrootTree.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact .refl _
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : nonrootTree.Adj 0 1)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : nonrootTree.Adj 0 1)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : nonrootTree.Adj 0 1)).trans (Adj.reachable (by decide))
    · exact ((Adj.reachable (by decide : nonrootTree.Adj 0 1)).trans
        (Adj.reachable (by decide : nonrootTree.Adj 1 2))).trans (Adj.reachable (by decide))
    · exact ((Adj.reachable (by decide : nonrootTree.Adj 0 1)).trans
        (Adj.reachable (by decide : nonrootTree.Adj 1 2))).trans (Adj.reachable (by decide))
    · exact ((Adj.reachable (by decide : nonrootTree.Adj 0 1)).trans
        (Adj.reachable (by decide : nonrootTree.Adj 1 3))).trans (Adj.reachable (by decide))
    · exact ((Adj.reachable (by decide : nonrootTree.Adj 0 1)).trans
        (Adj.reachable (by decide : nonrootTree.Adj 1 3))).trans (Adj.reachable (by decide))
  exact (h0 u).symm.trans (h0 v)

private def nonrootLineGraph : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧
    ((u.1 ≤ 3 ∧ v.1 ≤ 3) ∨
      ((u = 1 ∨ u = 4 ∨ u = 5) ∧ (v = 1 ∨ v = 4 ∨ v = 5)) ∨
      ((u = 2 ∨ u = 6 ∨ u = 7) ∧ (v = 2 ∨ v = 6 ∨ v = 7)))
  symm := ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> revert h <;> decide⟩
  loopless := ⟨fun a h ↦ h.1 rfl⟩

private instance instDecidableRelNonrootLineGraphAdj : DecidableRel nonrootLineGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

private def nonrootToIdxFun (a b : Fin 9) : Fin 8 :=
  match a.1, b.1 with
  | 0, 1 | 1, 0 => 0
  | 1, 2 | 2, 1 => 1
  | 1, 3 | 3, 1 => 2
  | 1, 4 | 4, 1 => 3
  | 2, 5 | 5, 2 => 4
  | 2, 6 | 6, 2 => 5
  | 3, 7 | 7, 3 => 6
  | 3, 8 | 8, 3 => 7
  | _, _ => 0

private lemma nonrootToIdxFun_symm (a b : Fin 9) :
    nonrootToIdxFun a b = nonrootToIdxFun b a := by
  fin_cases a <;> fin_cases b <;> rfl

private def nonrootEdgeFun : Fin 8 → nonrootTree.edgeSet
  | 0 => ⟨s(0, 1), by decide⟩
  | 1 => ⟨s(1, 2), by decide⟩
  | 2 => ⟨s(1, 3), by decide⟩
  | 3 => ⟨s(1, 4), by decide⟩
  | 4 => ⟨s(2, 5), by decide⟩
  | 5 => ⟨s(2, 6), by decide⟩
  | 6 => ⟨s(3, 7), by decide⟩
  | 7 => ⟨s(3, 8), by decide⟩

private def nonrootLineGraphIso : nonrootTree.lineGraph ≃g nonrootLineGraph :=
  let toFun : nonrootTree.edgeSet → Fin 8 := fun e ↦
    Sym2.lift ⟨nonrootToIdxFun, nonrootToIdxFun_symm⟩ e.1
  let left_inv : Function.LeftInverse nonrootEdgeFun toFun := fun e ↦ by
    rcases e with ⟨⟨a, b⟩, hab⟩
    rw [mem_edgeSet] at hab
    apply Subtype.ext
    fin_cases a <;> fin_cases b
    all_goals first
      | exact False.elim (by revert hab; decide)
      | (dsimp only [toFun, Sym2.lift_mk, nonrootToIdxFun, nonrootEdgeFun]
         first | rfl | exact Sym2.eq_swap)
  let right_inv : Function.RightInverse nonrootEdgeFun toFun := fun i ↦ by
    fin_cases i <;> rfl
  { toFun := toFun
    invFun := nonrootEdgeFun
    left_inv := left_inv
    right_inv := right_inv
    map_rel_iff' := fun {e₁ e₂} ↦ by
      change nonrootLineGraph.Adj (toFun e₁) (toFun e₂) ↔ nonrootTree.lineGraph.Adj e₁ e₂
      have hinv : ∀ i j : Fin 8,
          nonrootLineGraph.Adj i j ↔
            nonrootTree.lineGraph.Adj (nonrootEdgeFun i) (nonrootEdgeFun j) := by
        intro i j
        rw [lineGraph_adj_iff_exists,
          (Function.RightInverse.injective right_inv).ne_iff]
        fin_cases i <;> fin_cases j <;>
          simp only [nonrootLineGraph, nonrootEdgeFun, Sym2.mem_iff, Fin.isValue] <;> decide
      conv_rhs => rw [← left_inv e₁, ← left_inv e₂]
      exact hinv (toFun e₁) (toFun e₂) }

private lemma nonrootLineGraph_lap_rayleigh_ge (u : Fin 8 → ℝ) (hu : ∑ x : Fin 8, u x = 0) :
    (3 / 5 : ℝ) * ∑ x : Fin 8, u x ^ 2 ≤
      (1 / 2 : ℝ) * ∑ x : Fin 8, ∑ y : Fin 8,
        (if nonrootLineGraph.Adj x y then (u x - u y) ^ 2 else 0) := by
  have hsum_eq : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 = 0 := by
    simpa [Fin.sum_univ_eight] using hu
  have hnorm : ∑ x : Fin 8, u x ^ 2 =
      u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2 + u 6 ^ 2 + u 7 ^ 2 := by
    simp [Fin.sum_univ_eight]
  have hquad : (1 / 2 : ℝ) * ∑ x : Fin 8, ∑ y : Fin 8,
        (if nonrootLineGraph.Adj x y then (u x - u y) ^ 2 else 0) =
      (u 0 - u 1) ^ 2 + (u 0 - u 2) ^ 2 + (u 0 - u 3) ^ 2 + (u 1 - u 2) ^ 2 +
        (u 1 - u 3) ^ 2 + (u 2 - u 3) ^ 2 + (u 1 - u 4) ^ 2 + (u 1 - u 5) ^ 2 +
        (u 4 - u 5) ^ 2 + (u 2 - u 6) ^ 2 + (u 2 - u 7) ^ 2 + (u 6 - u 7) ^ 2 := by
    simp only [Fin.sum_univ_eight, Fin.isValue]
    simp [nonrootLineGraph]
    ring
  rw [hnorm, hquad]
  let u1 := u 4 - u 5
  let u2 := u 6 - u 7
  let u3 := u 0 - u 3
  let v1 := u 1 - u 2
  let v2 := (u 4 + u 5) - (u 6 + u 7)
  let w1 := u 0 + u 3
  let w2 := u 1 + u 2
  have hsos : 0 ≤ 24 * u1 ^ 2 + 24 * u2 ^ 2 + 34 * u3 ^ 2 +
      2 * (v2 - 5 * v1) ^ 2 + 4 * v1 ^ 2 + (4 * w1 - 2 * w2) ^ 2 + 52 * w2 ^ 2 := by
    positivity
  have hid : 20 * ((u 0 - u 1) ^ 2 + (u 0 - u 2) ^ 2 + (u 0 - u 3) ^ 2 + (u 1 - u 2) ^ 2 +
        (u 1 - u 3) ^ 2 + (u 2 - u 3) ^ 2 + (u 1 - u 4) ^ 2 + (u 1 - u 5) ^ 2 +
        (u 4 - u 5) ^ 2 + (u 2 - u 6) ^ 2 + (u 2 - u 7) ^ 2 + (u 6 - u 7) ^ 2) -
      12 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2 + u 6 ^ 2 + u 7 ^ 2) =
      (24 * u1 ^ 2 + 24 * u2 ^ 2 + 34 * u3 ^ 2 + 2 * (v2 - 5 * v1) ^ 2 + 4 * v1 ^ 2 +
        (4 * w1 - 2 * w2) ^ 2 + 52 * w2 ^ 2) +
      (2 * (u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7) ^ 2 -
        (4 * w1 + 24 * w2) * (u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7)) := by
    dsimp [u1, u2, u3, v1, v2, w1, w2]; ring
  rw [hsum_eq] at hid
  linarith

private lemma nonrootLineGraph_signless_ge (u : Fin 8 → ℝ) :
    (3 / 5 : ℝ) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (nonrootLineGraph.signlessLapMatrix ℝ *ᵥ u) := by
  have hdot : u ⬝ᵥ u =
      u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2 + u 6 ^ 2 + u 7 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_eight]; ring
  have hquad : u ⬝ᵥ (nonrootLineGraph.signlessLapMatrix ℝ *ᵥ u) =
      (u 0 + u 1) ^ 2 + (u 0 + u 2) ^ 2 + (u 0 + u 3) ^ 2 + (u 1 + u 2) ^ 2 +
        (u 1 + u 3) ^ 2 + (u 2 + u 3) ^ 2 + (u 1 + u 4) ^ 2 + (u 1 + u 5) ^ 2 +
        (u 4 + u 5) ^ 2 + (u 2 + u 6) ^ 2 + (u 2 + u 7) ^ 2 + (u 6 + u 7) ^ 2 := by
    rw [nonrootLineGraph.dotProduct_signlessLapMatrix_mulVec]
    simp only [Fin.sum_univ_eight, Fin.isValue]
    simp [nonrootLineGraph]
    ring
  rw [hdot, hquad]
  have hsos : 0 ≤ (u 0 + u 1 + u 2 + u 3) ^ 2 + (u 1 + u 4 + u 5) ^ 2 + (u 2 + u 6 + u 7) ^ 2 +
      (u 0 ^ 2 + 2 * u 1 ^ 2 + 2 * u 2 ^ 2 + u 3 ^ 2) := by
    positivity
  have hid : ((u 0 + u 1) ^ 2 + (u 0 + u 2) ^ 2 + (u 0 + u 3) ^ 2 + (u 1 + u 2) ^ 2 +
        (u 1 + u 3) ^ 2 + (u 2 + u 3) ^ 2 + (u 1 + u 4) ^ 2 + (u 1 + u 5) ^ 2 +
        (u 4 + u 5) ^ 2 + (u 2 + u 6) ^ 2 + (u 2 + u 7) ^ 2 + (u 6 + u 7) ^ 2) -
      (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2 + u 6 ^ 2 + u 7 ^ 2) =
      (u 0 + u 1 + u 2 + u 3) ^ 2 + (u 1 + u 4 + u 5) ^ 2 + (u 2 + u 6 + u 7) ^ 2 +
        (u 0 ^ 2 + 2 * u 1 ^ 2 + 2 * u 2 ^ 2 + u 3 ^ 2) := by
    ring
  have hge1 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2 + u 6 ^ 2 + u 7 ^ 2 ≤
      (u 0 + u 1) ^ 2 + (u 0 + u 2) ^ 2 + (u 0 + u 3) ^ 2 + (u 1 + u 2) ^ 2 +
        (u 1 + u 3) ^ 2 + (u 2 + u 3) ^ 2 + (u 1 + u 4) ^ 2 + (u 1 + u 5) ^ 2 +
        (u 4 + u 5) ^ 2 + (u 2 + u 6) ^ 2 + (u 2 + u 7) ^ 2 + (u 6 + u 7) ^ 2 := by
    linarith
  have hnn : 0 ≤ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2 + u 6 ^ 2 + u 7 ^ 2 :=
    by positivity
  linarith

/-- Part 2 counterexample (`main.tex:928-931`): on `nonrootTree` rooted at `o = 0`, non-root
vertex `w = 1` has `η = 3` children `{2, 3, 4}` (degree `4`) with `2 ≠ 3` each having `2` leaf
children, yet `a(W'(3, 3)) = 3 - √6 < 3 / 5 ≤ a(β_2(nonrootTree))`, whereas the repaired bound
using `nonrootTree.degree 1 = 4` (`a(β_2(nonrootTree)) ≤ a(W'(4, 3))`) holds. -/
theorem cor_child2_nonroot_counterexample :
    let hT := nonrootTree_isTree
    (1 : Fin 9) ≠ 0 ∧ (2 : Fin 9) ≠ 3 ∧
      (hT.childrenFinset 0 1).card = 3 ∧ nonrootTree.degree 1 = 4 ∧
      hT.IsChild 0 1 2 ∧ hT.IsChild 0 1 3 ∧
      (hT.childrenFinset 0 2).card = 2 ∧ (hT.childrenFinset 0 3).card = 2 ∧
      (∀ u ∈ hT.childrenFinset 0 2, hT.childrenFinset 0 u = ∅) ∧
      (∀ u ∈ hT.childrenFinset 0 3, hT.childrenFinset 0 u = ∅) ∧
      (extendedWindmillGraph 3 3).algebraicConnectivity <
        (betaProd 2 nonrootTree).algebraicConnectivity ∧
      (betaProd 2 nonrootTree).algebraicConnectivity ≤
        ((extendedWindmillGraph 4 3).tensorProd
          (⊤ : SimpleGraph (Fin 2))).algebraicConnectivity := by
  have hT := nonrootTree_isTree
  have hnot_rev {p c : Fin 9} (hpc : hT.IsChild 0 p c) : ¬ hT.IsChild 0 c p := fun hcp ↦ by
    have h1 := hpc.vertexLength_eq
    have h2 := hcp.vertexLength_eq
    omega
  have hnot_adj {p c : Fin 9} (h : ¬ nonrootTree.Adj p c) : ¬ hT.IsChild 0 p c :=
    fun hc ↦ h hc.adj
  have hc01 : hT.IsChild 0 0 1 :=
    (hT.isChild_iff_adj_and_dist_eq).mpr ⟨by decide, by
      rw [dist_eq_one_iff_adj.mpr (by decide : nonrootTree.Adj 0 1), dist_self]⟩
  have hpar1 : hT.treeParent 0 1 = 0 := hT.isAncestor_treeParent_of_isChild hc01
  have hch_12 : hT.IsChild 0 1 2 :=
    (hT.adj_iff_isChild_or_isChild.mp (by decide : nonrootTree.Adj 1 2)).resolve_right fun h ↦
      (by decide : (2 : Fin 9) ≠ 0) ((hT.isAncestor_treeParent_of_isChild h).symm.trans hpar1)
  have hch_13 : hT.IsChild 0 1 3 :=
    (hT.adj_iff_isChild_or_isChild.mp (by decide : nonrootTree.Adj 1 3)).resolve_right fun h ↦
      (by decide : (3 : Fin 9) ≠ 0) ((hT.isAncestor_treeParent_of_isChild h).symm.trans hpar1)
  have hch_14 : hT.IsChild 0 1 4 :=
    (hT.adj_iff_isChild_or_isChild.mp (by decide : nonrootTree.Adj 1 4)).resolve_right fun h ↦
      (by decide : (4 : Fin 9) ≠ 0) ((hT.isAncestor_treeParent_of_isChild h).symm.trans hpar1)
  have hpar2 : hT.treeParent 0 2 = 1 := hT.isAncestor_treeParent_of_isChild hch_12
  have hpar3 : hT.treeParent 0 3 = 1 := hT.isAncestor_treeParent_of_isChild hch_13
  have hch25 : hT.IsChild 0 2 5 :=
    (hT.adj_iff_isChild_or_isChild.mp (by decide : nonrootTree.Adj 2 5)).resolve_right fun h ↦
      (by decide : (5 : Fin 9) ≠ 1) ((hT.isAncestor_treeParent_of_isChild h).symm.trans hpar2)
  have hch26 : hT.IsChild 0 2 6 :=
    (hT.adj_iff_isChild_or_isChild.mp (by decide : nonrootTree.Adj 2 6)).resolve_right fun h ↦
      (by decide : (6 : Fin 9) ≠ 1) ((hT.isAncestor_treeParent_of_isChild h).symm.trans hpar2)
  have hch37 : hT.IsChild 0 3 7 :=
    (hT.adj_iff_isChild_or_isChild.mp (by decide : nonrootTree.Adj 3 7)).resolve_right fun h ↦
      (by decide : (7 : Fin 9) ≠ 1) ((hT.isAncestor_treeParent_of_isChild h).symm.trans hpar3)
  have hch38 : hT.IsChild 0 3 8 :=
    (hT.adj_iff_isChild_or_isChild.mp (by decide : nonrootTree.Adj 3 8)).resolve_right fun h ↦
      (by decide : (8 : Fin 9) ≠ 1) ((hT.isAncestor_treeParent_of_isChild h).symm.trans hpar3)
  have hset1 : hT.childrenFinset 0 1 = {2, 3, 4} := by
    ext x; rw [hT.mem_childrenFinset_iff]
    fin_cases x
    · exact iff_of_false (hnot_rev hc01) (by decide)
    · exact iff_of_false (hnot_adj (by decide)) (by decide)
    · exact iff_of_true hch_12 (by decide)
    · exact iff_of_true hch_13 (by decide)
    · exact iff_of_true hch_14 (by decide)
    · exact iff_of_false (hnot_adj (by decide)) (by decide)
    · exact iff_of_false (hnot_adj (by decide)) (by decide)
    · exact iff_of_false (hnot_adj (by decide)) (by decide)
    · exact iff_of_false (hnot_adj (by decide)) (by decide)
  have hset2 : hT.childrenFinset 0 2 = {5, 6} := by
    ext x; rw [hT.mem_childrenFinset_iff]
    fin_cases x
    · exact iff_of_false (hnot_adj (by decide)) (by decide)
    · exact iff_of_false (hnot_rev hch_12) (by decide)
    · exact iff_of_false (hnot_adj (by decide)) (by decide)
    · exact iff_of_false (hnot_adj (by decide)) (by decide)
    · exact iff_of_false (hnot_adj (by decide)) (by decide)
    · exact iff_of_true hch25 (by decide)
    · exact iff_of_true hch26 (by decide)
    · exact iff_of_false (hnot_adj (by decide)) (by decide)
    · exact iff_of_false (hnot_adj (by decide)) (by decide)
  have hset3 : hT.childrenFinset 0 3 = {7, 8} := by
    ext x; rw [hT.mem_childrenFinset_iff]
    fin_cases x
    · exact iff_of_false (hnot_adj (by decide)) (by decide)
    · exact iff_of_false (hnot_rev hch_13) (by decide)
    · exact iff_of_false (hnot_adj (by decide)) (by decide)
    · exact iff_of_false (hnot_adj (by decide)) (by decide)
    · exact iff_of_false (hnot_adj (by decide)) (by decide)
    · exact iff_of_false (hnot_adj (by decide)) (by decide)
    · exact iff_of_false (hnot_adj (by decide)) (by decide)
    · exact iff_of_true hch37 (by decide)
    · exact iff_of_true hch38 (by decide)
  have hleaf5 : hT.childrenFinset 0 5 = ∅ := by
    ext x; simp only [hT.mem_childrenFinset_iff, Finset.notMem_empty, iff_false]
    fin_cases x
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_rev hch25
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
  have hleaf6 : hT.childrenFinset 0 6 = ∅ := by
    ext x; simp only [hT.mem_childrenFinset_iff, Finset.notMem_empty, iff_false]
    fin_cases x
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_rev hch26
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
  have hleaf7 : hT.childrenFinset 0 7 = ∅ := by
    ext x; simp only [hT.mem_childrenFinset_iff, Finset.notMem_empty, iff_false]
    fin_cases x
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_rev hch37
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
  have hleaf8 : hT.childrenFinset 0 8 = ∅ := by
    ext x; simp only [hT.mem_childrenFinset_iff, Finset.notMem_empty, iff_false]
    fin_cases x
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_rev hch38
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
    · exact hnot_adj (by decide)
  have hL_ge : (3 / 5 : ℝ) ≤ nonrootTree.lineGraph.algebraicConnectivity := by
    rw [nonrootLineGraphIso.algebraicConnectivity_eq]
    obtain ⟨u, hu1, hu0, heq⟩ := (isLeast_algebraicConnectivity nonrootLineGraph).1
    have hray := nonrootLineGraph_lap_rayleigh_ge u hu0
    rw [hu1, mul_one, ← heq] at hray
    exact hray
  have hQ_ge : (3 / 5 : ℝ) ≤ minGenSignlessLapEigenvalue nonrootTree.lineGraph 1 := by
    rw [minGenSignlessLapEigenvalue_one, nonrootLineGraphIso.minSignlessLapEigenvalue_eq]
    exact le_minSignlessLapEigenvalue_of_dotProduct_mulVec nonrootLineGraph_signless_ge
  have hB_ge : (3 / 5 : ℝ) ≤ (betaProd 2 nonrootTree).algebraicConnectivity := by
    rw [betaProd_def, algebraicConnectivity_tensorProd_top _ (by decide : 2 ≤ 2), Nat.cast_ofNat,
      show (2 : ℝ) - 1 = 1 by norm_num, one_mul, show (2 - 1 : ℕ) = 1 from rfl]
    exact le_min hL_ge hQ_ge
  have hW33 : (extendedWindmillGraph 3 3).algebraicConnectivity < (3 / 5 : ℝ) := by
    rw [algebraicConnectivity_extendedWindmillGraph_eq_windRoot1 (by decide) (by decide)]
    have hr := windRoot1_isRoot (η := 3) (μ := 3) (by decide)
    norm_num at hr
    have hlt1 : windRoot1 3 3 < 1 := windRoot1_lt_one (by decide) (by decide)
    by_contra! hge
    nlinarith
  have hleaves2 : ∀ u ∈ hT.childrenFinset 0 2, hT.childrenFinset 0 u = ∅ := by
    intro u hu; rw [hset2] at hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hleaf5
    · exact (Finset.mem_singleton.mp hu') ▸ hleaf6
  have hleaves3 : ∀ u ∈ hT.childrenFinset 0 3, hT.childrenFinset 0 u = ∅ := by
    intro u hu; rw [hset3] at hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hleaf7
    · exact (Finset.mem_singleton.mp hu') ▸ hleaf8
  have hrepaired := algebraicConnectivity_betaProd_rootedTree_nonroot_le nonrootTree hT
    (w := 1) (o := 0) (v₁ := 2) (v₂ := 3) (η := 3) (μ := 2) (m := 2)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hset1]; decide) hch_12 hch_13 (by rw [hset2]; decide) (by rw [hset3]; decide)
    hleaves2 hleaves3
  exact ⟨by decide, by decide, by rw [hset1]; decide, by decide, hch_12, hch_13,
    by rw [hset2]; decide, by rw [hset3]; decide, hleaves2, hleaves3, hW33.trans_le hB_ge,
    hrepaired⟩

end ErratumDiameterFourCorollary

end Papers.arxiv_2308_06040
