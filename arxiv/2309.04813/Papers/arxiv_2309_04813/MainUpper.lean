module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lisa Sauermann and Dmitrii Zakharov, "A Sharp Ramsey Theorem for Ordered Hypergraph Matchings",
arXiv:2309.04813, https://arxiv.org/abs/2309.04813 (Advances in Combinatorics 2025:6,
DOI: 10.19086/aic.2025.6). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2309_04813.Defs
public import Papers.arxiv_2309_04813.Patterns
public import Papers.arxiv_2309_04813.UpperBound

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Ramsey Upper Bounds for Ordered Hypergraph Matchings

Formalization of the Caro–Wei auxiliary bound, Proposition 3.3, Theorem 3.4, and the main
Ramsey upper bounds (Theorems 1.2 and 1.1, plus Section 1 / Abstract $L_r(n)$ and constant bounds)
of Lisa Sauermann and Dmitrii Zakharov, *A Sharp Ramsey Theorem for Ordered Hypergraph Matchings*
(`arXiv:2309.04813`, `journal_version.tex`):

1. **Caro–Wei and average-degree independent sets (`exists_indepSet_sum_inv_degree_le`,
   `exists_indepSet_card_mul_ge`)**: every finite simple graph has an independent set of size at
   least $\sum_v (d(v) + 1)^{-1}$, hence at least $|V| / (2M)$ when $\sum_v d(v) \le 2(M - 1)|V|$.
2. **Dichotomy for $\lambda$-partite matchings (`exists_intervalWise_or_refines_partite`)**:
   Proposition 3.3, extracting either an interval-wise
   $\lambda$-partite submatching of size at least $|\HH| / (2M)$ or a $\lambda'$-partite
   submatching of size $> M_{\lambda'}$ for some one-step covering refinement
   $\lambda \succ \lambda'$.
3. **Inductive, multi-parameter, and uniform upper bounds (`size_le_of_isCompPartite`,
   `size_le_sum_chains_prod`, `size_le_two_pow_mul_factorial_mul_pow`)**: Theorem 3.4 by induction
   on $r - s$, Theorem 1.2 on arbitrary linear orders via integer realization, and Theorem 1.1 with
   constant $C_r = 2^{r-1}(r-1)!$.
4. **Bounds on $L_r(n)$ and asymptotic constant (`ramseyMatchingNumber_ge_const_rpow`,
   `ramseyMatchingNumber_gt_half_rpow`, `floor_half_rpow_le_maxAnyCliqueSize`,
   `tendsto_ramseyConstant_rpow_atTop`, `exists_asymptotic_const_ramseyMatchingNumber`)**:
   lower bounds on $L_r(n)$ and the convergence $C_r^{-1/(2^r-1)} \to 1$ as $r \to \infty$.

## Main declarations

- `exists_indepSet_sum_inv_degree_le`, `exists_indepSet_card_mul_ge`.
- `exists_intervalWise_or_refines_partite`, `size_le_of_isCompPartite`.
- `size_le_sum_chains_prod`, `size_le_two_pow_mul_factorial_mul_pow`.
- `ramseyMatchingNumber_ge_const_rpow`, `two_pow_mul_factorial_lt_two_pow_two_pow_sub_one`,
  `ramseyMatchingNumber_gt_half_rpow`, `floor_half_rpow_le_maxAnyCliqueSize`,
  `tendsto_ramseyConstant_rpow_atTop`, `exists_asymptotic_const_ramseyMatchingNumber`.

## Source correspondence

All references are to `journal_version.tex`:
- Section 1 & Abstract (lines 145, 171–181, 198–207): `size_le_sum_chains_prod`,
  `size_le_two_pow_mul_factorial_mul_pow`, `ramseyMatchingNumber_ge_const_rpow`,
  `ramseyMatchingNumber_gt_half_rpow`, `floor_half_rpow_le_maxAnyCliqueSize`,
  `tendsto_ramseyConstant_rpow_atTop`, `exists_asymptotic_const_ramseyMatchingNumber`.
- Section 3 (Proposition `\label{prop-two-options}`, lines 380–414; Caro–Wei `\cite{Caro, Wei}`):
  `exists_indepSet_sum_inv_degree_le`, `exists_indepSet_card_mul_ge`,
  `exists_intervalWise_or_refines_partite`.
- Section 3 (Theorem `\label{thm-induction-upper-bound}`, lines 418–444):
  `size_le_of_isCompPartite`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_04813

open Finset

/-! ### Caro–Wei theorem and Cauchy–Schwarz independent-set bound -/

section CaroWei

/-- **Caro–Wei theorem**: every finite simple graph `G` on `V` contains an independent set `I`
with `∑ v : V, ((G.degree v : ℝ) + 1)⁻¹ ≤ (I.card : ℝ)`. -/
theorem exists_indepSet_sum_inv_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      ∑ v : V, ((G.degree v : ℝ) + 1)⁻¹ ≤ (I.card : ℝ) := by
  classical
  let indDeg (S : Finset V) (v : V) : ℕ := (G.neighborFinset v ∩ S).card
  have hstrong : ∀ k : ℕ, ∀ S : Finset V, S.card ≤ k →
      ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧
        ∑ v ∈ S, ((indDeg S v : ℝ) + 1)⁻¹ ≤ (I.card : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro S hSk
      have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hSk)
      subst hSe
      exact ⟨∅, Finset.Subset.refl _, by simp [SimpleGraph.IsIndepSet], by simp⟩
    | succ k ih =>
      intro S hSk
      by_cases hSne : S.Nonempty
      · obtain ⟨v, hvS, hvmin⟩ := S.exists_min_image (indDeg S) hSne
        let Nv : Finset V := G.neighborFinset v ∩ S
        let T : Finset V := (S \ {v}) \ Nv
        have hv_not_Nv : v ∉ Nv := fun h ↦ G.notMem_neighborFinset_self v (Finset.mem_inter.mp h).1
        have hT_sub : T ⊆ S := (Finset.sdiff_subset).trans Finset.sdiff_subset
        have hT_ssub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
          ⟨hT_sub, fun h ↦ (by
            have hvT : v ∈ T := h ▸ hvS
            exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvT).1).2
              (Finset.mem_singleton_self v))⟩
        have hT_card : T.card ≤ k := by
          have := Finset.card_lt_card hT_ssub
          omega
        obtain ⟨I₀, hI₀sub, hI₀ind, hI₀sum⟩ := ih T hT_card
        refine ⟨insert v I₀, Finset.insert_subset_iff.mpr ⟨hvS, hI₀sub.trans hT_sub⟩, ?_, ?_⟩
        · intro x hx y hy hne
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hx₀ <;> rcases hy with rfl | hy₀
          · exact (hne rfl).elim
          · intro hadj
            have hyT := hI₀sub hy₀
            have hyNv : y ∈ Nv := Finset.mem_inter.mpr
              ⟨(G.mem_neighborFinset x y).mpr hadj, hT_sub hyT⟩
            exact (Finset.mem_sdiff.mp hyT).2 hyNv
          · intro hadj
            have hxT := hI₀sub hx₀
            have hxNv : x ∈ Nv := Finset.mem_inter.mpr
              ⟨(G.mem_neighborFinset y x).mpr hadj.symm, hT_sub hxT⟩
            exact (Finset.mem_sdiff.mp hxT).2 hxNv
          · exact hI₀ind hx₀ hy₀ hne
        · have hv_not_I₀ : v ∉ I₀ := fun h ↦
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hI₀sub h)).1).2
              (Finset.mem_singleton_self v)
          have hI_card : ((insert v I₀).card : ℝ) = (I₀.card : ℝ) + 1 := by
            rw [Finset.card_insert_of_notMem hv_not_I₀, Nat.cast_add, Nat.cast_one]
          rw [hI_card]
          have hpart_S : S = T ∪ insert v Nv := by
            ext w
            simp only [T, Nv, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
              Finset.mem_insert, Finset.mem_inter]
            by_cases hwv : w = v <;> by_cases hwn : w ∈ G.neighborFinset v <;>
              by_cases hwS : w ∈ S <;> simp [hwv, hwn, hwS, hvS]
          have hdisj_TN : Disjoint T (insert v Nv) := by
            refine Finset.disjoint_left.mpr fun w hwT hwN ↦ ?_
            rcases Finset.mem_insert.mp hwN with rfl | hwNv
            · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwT).1).2
                (Finset.mem_singleton_self _)
            · exact (Finset.mem_sdiff.mp hwT).2 hwNv
          have hsum_T : ∑ u ∈ T, ((indDeg S u : ℝ) + 1)⁻¹ ≤ (I₀.card : ℝ) := by
            refine (Finset.sum_le_sum fun u _ ↦ ?_).trans hI₀sum
            have hle : indDeg T u ≤ indDeg S u := Finset.card_le_card
              (Finset.inter_subset_inter Finset.Subset.rfl hT_sub)
            have hpos : (0 : ℝ) < (indDeg T u : ℝ) + 1 := add_pos_of_nonneg_of_pos
              (Nat.cast_nonneg _) zero_lt_one
            exact inv_anti₀ hpos (by exact_mod_cast Nat.add_le_add_right hle 1)
          have hsum_N : ∑ w ∈ insert v Nv, ((indDeg S w : ℝ) + 1)⁻¹ ≤ 1 := by
            have hN_sub : insert v Nv ⊆ S := Finset.insert_subset_iff.mpr
              ⟨hvS, Finset.inter_subset_right⟩
            have hN_card : (insert v Nv).card = Nv.card + 1 :=
              Finset.card_insert_of_notMem hv_not_Nv
            calc ∑ w ∈ insert v Nv, ((indDeg S w : ℝ) + 1)⁻¹
                ≤ ∑ _w ∈ insert v Nv, ((indDeg S v : ℝ) + 1)⁻¹ := by
                  refine Finset.sum_le_sum fun w hw ↦ ?_
                  have hpos : (0 : ℝ) < (indDeg S v : ℝ) + 1 := add_pos_of_nonneg_of_pos
                    (Nat.cast_nonneg _) zero_lt_one
                  exact inv_anti₀ hpos (by
                    exact_mod_cast Nat.add_le_add_right (hvmin w (hN_sub hw)) 1)
              _ = ((insert v Nv).card : ℝ) * ((indDeg S v : ℝ) + 1)⁻¹ := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ = ((Nv.card : ℝ) + 1) * ((Nv.card : ℝ) + 1)⁻¹ := by
                  rw [hN_card]; push_cast; rfl
              _ = 1 := mul_inv_cancel₀ (add_pos_of_nonneg_of_pos
                  (Nat.cast_nonneg _) zero_lt_one).ne'
          nth_rw 1 [hpart_S]
          rw [Finset.sum_union hdisj_TN]
          exact add_le_add hsum_T hsum_N
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        subst hSne
        exact ⟨∅, Finset.Subset.refl _, by simp [SimpleGraph.IsIndepSet], by simp⟩
  obtain ⟨I, _, hIind, hIsum⟩ := hstrong (Fintype.card V) Finset.univ (by simp)
  refine ⟨I, hIind, ?_⟩
  have hdeg_eq : ∀ v : V, indDeg Finset.univ v = G.degree v := fun v ↦ by
    simp only [indDeg, Finset.inter_univ, G.card_neighborFinset_eq_degree]
  simpa only [hdeg_eq] using hIsum

/-- **Cauchy–Schwarz + Caro–Wei independent set bound**: if `0 < M` and the sum of degrees of
`G` is at most `2 * (M - 1) * |V|`, then `G` contains an independent set `I` with
`|V| ≤ 2 * M * |I|`. -/
theorem exists_indepSet_card_mul_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {M : ℕ} (hM : 0 < M)
    (hdeg : ∑ v : V, G.degree v ≤ 2 * (M - 1) * Fintype.card V) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ Fintype.card V ≤ 2 * M * I.card := by
  classical
  obtain ⟨I, hIind, hIinv⟩ := exists_indepSet_sum_inv_degree_le G
  refine ⟨I, hIind, ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVpos
  · omega
  · have hVposR : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hVpos
    let f : V → ℝ := fun v ↦ (G.degree v : ℝ) + 1
    have hf_pos : ∀ v : V, 0 < f v := fun v ↦ by
      dsimp only [f]
      exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    have hcs_nonneg : 0 ≤ ∑ u : V, ∑ v : V, (f u - f v) ^ 2 * (f u * f v)⁻¹ := by
      refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
      have hu := hf_pos u
      have hv := hf_pos v
      positivity
    have hcs_id : ∑ u : V, ∑ v : V, (f u - f v) ^ 2 * (f u * f v)⁻¹ =
        2 * (∑ u : V, f u) * (∑ v : V, (f v)⁻¹) - 2 * (Fintype.card V : ℝ) ^ 2 := by
      have hterm : ∀ u v : V, (f u - f v) ^ 2 * (f u * f v)⁻¹ =
          f u * (f v)⁻¹ + (f u)⁻¹ * f v - 2 := fun u v ↦ by
        have hu := (hf_pos u).ne'
        have hv := (hf_pos v).ne'
        field_simp
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hcs : (Fintype.card V : ℝ) ^ 2 ≤ (∑ u : V, f u) * (∑ v : V, (f v)⁻¹) := by
      linarith
    have hsum_f : ∑ u : V, f u ≤ (2 * (M : ℝ) - 1) * (Fintype.card V : ℝ) := by
      have hdegR : ((∑ u : V, G.degree u : ℕ) : ℝ) ≤
          ((2 * (M - 1) * Fintype.card V : ℕ) : ℝ) := Nat.cast_le.mpr hdeg
      calc ∑ u : V, f u
          = (∑ u : V, (G.degree u : ℝ)) + ∑ _u : V, (1 : ℝ) := by
            simp only [f, Finset.sum_add_distrib]
        _ = ((∑ u : V, G.degree u : ℕ) : ℝ) + (Fintype.card V : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
        _ ≤ ((2 * (M - 1) * Fintype.card V : ℕ) : ℝ) + (Fintype.card V : ℝ) := by linarith
        _ = (2 * (M : ℝ) - 1) * (Fintype.card V : ℝ) := by
            have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
              rw [Nat.cast_sub hM, Nat.cast_one]
            push_cast [hM1]
            ring
    have hsum_f_le : ∑ u : V, f u ≤ 2 * (M : ℝ) * (Fintype.card V : ℝ) := by
      have : (2 * (M : ℝ) - 1) * (Fintype.card V : ℝ) ≤ 2 * (M : ℝ) * (Fintype.card V : ℝ) := by
        nlinarith
      exact hsum_f.trans this
    have hinv_nonneg : 0 ≤ ∑ v : V, (f v)⁻¹ :=
      Finset.sum_nonneg fun v _ ↦ (inv_pos.mpr (hf_pos v)).le
    have hreal : (Fintype.card V : ℝ) ^ 2 ≤
        (2 * (M : ℝ) * (Fintype.card V : ℝ)) * (I.card : ℝ) :=
      hcs.trans (mul_le_mul hsum_f_le hIinv hinv_nonneg (by positivity))
    have hreal' : (Fintype.card V : ℝ) ≤ (2 * (M : ℝ)) * (I.card : ℝ) := by
      nlinarith
    exact_mod_cast hreal'

end CaroWei

/-! ### Proposition 3.3 and Theorem 3.4 -/

section DichotomyAndInduction

@[instance_reducible]
private noncomputable def fintypeIcoSubtype (n : ℕ) :
    Fintype {j : ℕ // 1 ≤ j ∧ j < n} := by
  classical
  let e : {j : ℕ // 1 ≤ j ∧ j < n} ≃ {j : Fin n // 1 ≤ j.1} :=
    { toFun := fun ⟨j, h1, h2⟩ ↦ ⟨⟨j, h2⟩, h1⟩
      invFun := fun ⟨j, h1⟩ ↦ ⟨j.1, h1, j.isLt⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  exact Fintype.ofEquiv {j : Fin n // 1 ≤ j.1} e.symm

/-- **Interval-wise vs. covering-refinement dichotomy**: for a composition `c : Composition r`
of length `s < r` (in particular `0 < r`), positive integers `M c'` for every one-step covering
refinement `c'` of `c`, and a `c`-partite integer ordered matching `H`, either:
- (a) there is an interval-wise `c`-partite submatching of size at least `|H| / (2 * ∑ c', M c')`
  (written `H.size ≤ 2 * M_total * S.card`), or
- (b) there is a covering refinement `c'` (`CompCovers c c'`) and a `c'`-partite submatching `S`
  of size `M c' < S.card`. -/
theorem exists_intervalWise_or_refines_partite {r : ℕ}
    (c : Composition r) (hs : c.length < r)
    (M : Composition r → ℕ) (hM : ∀ c', CompCovers c c' → 0 < M c')
    (H : OrderedMatching r ℤ) (hH : IsCompPartite H c) :
    (∃ S : Finset (Finset ℤ), ∃ hS : S ⊆ H.edges,
      IsIntervalWiseCompPartite (H.submatching S hS) c ∧
      H.size ≤ 2 * (∑ c' : {c' : Composition r // CompCovers c c'}, M c'.1) * S.card) ∨
    (∃ c' : Composition r, CompCovers c c' ∧
      ∃ S : Finset (Finset ℤ), ∃ hS : S ⊆ H.edges,
        M c' < S.card ∧ IsCompPartite (H.submatching S hS) c') := by
  classical
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hno_a, hno_b⟩
  rcases (isCompPartite_def H c).mp hH with ⟨x, hx⟩
  -- Define the auxiliary overlap graph `G` on `V := H.edges`.
  have hxne : ∀ (e : H.edges) (i : Fin c.length),
      (edgeSlice e.1 (x i.castSucc) (x i.succ)).Nonempty := fun e i ↦
    Finset.card_pos.mp (by rw [hx.2.2 e.1 e.2 i]; exact c.one_le_blocksFun i)
  let G : SimpleGraph H.edges :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ i : Fin c.length,
        ¬ DisjointConvexHull
          (edgeSlice u.1 (x i.castSucc) (x i.succ))
          (edgeSlice v.1 (x i.castSucc) (x i.succ))
      symm := ⟨fun u v ⟨hne, i, hnd⟩ ↦ ⟨hne.symm, i, fun h ↦ by
        rcases (disjointConvexHull_def _ _).mp h with ⟨hs1, hs2, hlt⟩
        exact hnd ((disjointConvexHull_def _ _).mpr ⟨hs2, hs1, hlt.symm⟩)⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  -- Oriented edge relation: `min(u_i) ∈ conv(v_i)` for some `i`.
  let OutRel (u v : H.edges) : Prop :=
    u ≠ v ∧ ∃ i : Fin c.length,
      (edgeSlice v.1 (x i.castSucc) (x i.succ)).min' (hxne v i) ≤
        (edgeSlice u.1 (x i.castSucc) (x i.succ)).min' (hxne u i) ∧
      (edgeSlice u.1 (x i.castSucc) (x i.succ)).min' (hxne u i) ≤
        (edgeSlice v.1 (x i.castSucc) (x i.succ)).max' (hxne v i)
  have hadj_or : ∀ u v : H.edges, G.Adj u v → OutRel u v ∨ OutRel v u := by
    intro u v ⟨hne, i, hnd⟩
    have hnot_lt1 : ¬ (edgeSlice u.1 (x i.castSucc) (x i.succ)).max' (hxne u i) <
        (edgeSlice v.1 (x i.castSucc) (x i.succ)).min' (hxne v i) := fun h ↦
      hnd ((disjointConvexHull_def _ _).mpr ⟨hxne u i, hxne v i, Or.inl h⟩)
    have hnot_lt2 : ¬ (edgeSlice v.1 (x i.castSucc) (x i.succ)).max' (hxne v i) <
        (edgeSlice u.1 (x i.castSucc) (x i.succ)).min' (hxne u i) := fun h ↦
      hnd ((disjointConvexHull_def _ _).mpr ⟨hxne u i, hxne v i, Or.inr h⟩)
    have hle1 : (edgeSlice v.1 (x i.castSucc) (x i.succ)).min' (hxne v i) ≤
        (edgeSlice u.1 (x i.castSucc) (x i.succ)).max' (hxne u i) := not_lt.mp hnot_lt1
    have hle2 : (edgeSlice u.1 (x i.castSucc) (x i.succ)).min' (hxne u i) ≤
        (edgeSlice v.1 (x i.castSucc) (x i.succ)).max' (hxne v i) := not_lt.mp hnot_lt2
    rcases le_total
        ((edgeSlice v.1 (x i.castSucc) (x i.succ)).min' (hxne v i))
        ((edgeSlice u.1 (x i.castSucc) (x i.succ)).min' (hxne u i)) with hvu | huv
    · exact Or.inl ⟨hne, i, hvu, hle2⟩
    · exact Or.inr ⟨hne.symm, i, huv, hle1⟩
  let Mtotal : ℕ := ∑ c' : {c' : Composition r // CompCovers c c'}, M c'.1
  have hMtotal_pos : 0 < Mtotal := by
    have hcc : 0 < Fintype.card {c' : Composition r // CompCovers c c'} := by
      rw [card_compCovers c]; omega
    obtain ⟨c₀⟩ := Fintype.card_pos_iff.mp hcc
    exact lt_of_lt_of_le (hM c₀.1 c₀.2)
      (Finset.single_le_sum (f := fun c' : {c' : Composition r // CompCovers c c'} ↦ M c'.1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c₀))
  let instFJ : ∀ i : Fin c.length, Fintype {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i} :=
    fun i ↦ fintypeIcoSubtype (c.blocksFun i)
  -- For fixed `u` and `i`, bound outgoing `v` at coordinate `i`.
  have hout_i : ∀ (u : H.edges) (i : Fin c.length),
      (Finset.univ.filter (fun v : H.edges ↦ u ≠ v ∧
        (edgeSlice v.1 (x i.castSucc) (x i.succ)).min' (hxne v i) ≤
          (edgeSlice u.1 (x i.castSucc) (x i.succ)).min' (hxne u i) ∧
        (edgeSlice u.1 (x i.castSucc) (x i.succ)).min' (hxne u i) ≤
          (edgeSlice v.1 (x i.castSucc) (x i.succ)).max' (hxne v i))).card ≤
        ∑ j : {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i},
          M (splitBlock c i j.1 j.2.1 j.2.2) - if 2 ≤ c.blocksFun i then 1 else 0 := by
    intro u i
    let _ := instFJ i
    by_cases hbi : 2 ≤ c.blocksFun i
    · rw [ite_eq_left hbi]
      let y : ℤ := (edgeSlice u.1 (x i.castSucc) (x i.succ)).min' (hxne u i)
      let yReal : ℝ := (y : ℝ) + (1 : ℝ) / 2
      let Si : Finset H.edges := Finset.univ.filter (fun v : H.edges ↦ u ≠ v ∧
        (edgeSlice v.1 (x i.castSucc) (x i.succ)).min' (hxne v i) ≤ y ∧
        y ≤ (edgeSlice v.1 (x i.castSucc) (x i.succ)).max' (hxne v i))
      have hy_mem : y ∈ edgeSlice u.1 (x i.castSucc) (x i.succ) := Finset.min'_mem _ (hxne u i)
      have hy_lt : ∃ w ∈ edgeSlice u.1 (x i.castSucc) (x i.succ), y < w := by
        by_contra hno
        push Not at hno
        have hsub : edgeSlice u.1 (x i.castSucc) (x i.succ) ⊆ {y} := by
          intro w hw
          rw [Finset.mem_singleton]
          exact le_antisymm (hno w hw) (Finset.min'_le _ w hw)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_singleton, hx.2.2 u.1 u.2 i] at hcard
        omega
      obtain ⟨wu, hwu_mem, hwu_gt⟩ := hy_lt
      have hy_bounds : x i.castSucc < yReal ∧ yReal < x i.succ := by
        have h1 := (mem_edgeSlice.mp hy_mem).2.1
        have h2 := (mem_edgeSlice.mp hwu_mem).2.2
        have hwu_real : yReal < (wu : ℝ) := by
          have : (y + 1 : ℤ) ≤ wu := hwu_gt
          have : ((y + 1 : ℤ) : ℝ) ≤ (wu : ℝ) := Int.cast_le.mpr this
          dsimp only [yReal]; push_cast at this; linarith
        exact ⟨by dsimp only [yReal]; linarith, lt_trans hwu_real h2⟩
      have hy_not_int : ∀ z : ℤ, yReal ≠ (z : ℝ) := fun z heq ↦ by
        have hlo : ((y : ℤ) : ℝ) < (z : ℝ) := by dsimp only [yReal] at heq; linarith
        have hhi : (z : ℝ) < ((y + 1 : ℤ) : ℝ) := by
          dsimp only [yReal] at heq; push_cast; linarith
        have := Int.cast_lt.mp hlo
        have := Int.cast_lt.mp hhi
        omega
      -- Every `v ∈ insert u Si` has `1 ≤ |v_i ∩ (x_i, yReal)| < c.blocksFun i`.
      let leftCount (v : H.edges) : ℕ := (edgeSlice v.1 (x i.castSucc) yReal).card
      have hleft_bounds : ∀ v ∈ insert u Si, 1 ≤ leftCount v ∧ leftCount v < c.blocksFun i := by
        intro v hv
        have hv_cond : (edgeSlice v.1 (x i.castSucc) (x i.succ)).min' (hxne v i) ≤ y ∧
            y < (edgeSlice v.1 (x i.castSucc) (x i.succ)).max' (hxne v i) := by
          rcases Finset.mem_insert.mp hv with rfl | hvSi
          · refine ⟨le_rfl, lt_of_lt_of_le hwu_gt (Finset.le_max' _ wu hwu_mem)⟩
          · have hfv := (Finset.mem_filter.mp hvSi).2
            refine ⟨hfv.2.1, lt_of_le_of_ne hfv.2.2 fun heq ↦ ?_⟩
            have hyu : y ∈ u.1 := (mem_edgeSlice.mp hy_mem).1
            have hyv : y ∈ v.1 := heq ▸ (mem_edgeSlice.mp (Finset.max'_mem _ (hxne v i))).1
            exact Finset.disjoint_left.mp
              (H.disjoint_of_ne u.2 v.2 (Subtype.coe_ne_coe.mpr hfv.1)) hyu hyv
        have hmin_v := Finset.min'_mem _ (hxne v i)
        have hmax_v := Finset.max'_mem _ (hxne v i)
        have hmin_lt : ((edgeSlice v.1 (x i.castSucc) (x i.succ)).min' (hxne v i) : ℝ) < yReal := by
          have : ((edgeSlice v.1 (x i.castSucc) (x i.succ)).min' (hxne v i) : ℝ) ≤ (y : ℝ) :=
            Int.cast_le.mpr hv_cond.1
          dsimp only [yReal]; linarith
        have hmin_in : (edgeSlice v.1 (x i.castSucc) (x i.succ)).min' (hxne v i) ∈
            edgeSlice v.1 (x i.castSucc) yReal := by
          exact mem_edgeSlice.mpr ⟨(mem_edgeSlice.mp hmin_v).1, (mem_edgeSlice.mp hmin_v).2.1,
            hmin_lt⟩
        have hsub : edgeSlice v.1 (x i.castSucc) yReal ⊆
            edgeSlice v.1 (x i.castSucc) (x i.succ) := by
          intro z hz
          have hz' := mem_edgeSlice.mp hz
          exact mem_edgeSlice.mpr ⟨hz'.1, hz'.2.1, hz'.2.2.trans hy_bounds.2⟩
        have hmax_not : (edgeSlice v.1 (x i.castSucc) (x i.succ)).max' (hxne v i) ∉
            edgeSlice v.1 (x i.castSucc) yReal := by
          intro hm
          have hm_lt := (mem_edgeSlice.mp hm).2.2
          have hy_add1 : ((y + 1 : ℤ) : ℝ) ≤
              ((edgeSlice v.1 (x i.castSucc) (x i.succ)).max' (hxne v i) : ℝ) :=
            Int.cast_le.mpr hv_cond.2
          dsimp only [yReal] at hm_lt
          push_cast at hy_add1
          linarith
        have hssub : edgeSlice v.1 (x i.castSucc) yReal ⊂
            edgeSlice v.1 (x i.castSucc) (x i.succ) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
            have : (edgeSlice v.1 (x i.castSucc) (x i.succ)).max' (hxne v i) ∈
                edgeSlice v.1 (x i.castSucc) yReal := by rw [heq]; exact hmax_v
            exact hmax_not this⟩
        have hlt_c := Finset.card_lt_card hssub
        rw [hx.2.2 v.1 v.2 i] at hlt_c
        exact ⟨Finset.card_pos.mpr ⟨_, hmin_in⟩, hlt_c⟩
      -- Map thresholds `x` with `yReal` inserted after `i`.
      let insThresholds : Fin ((c.length + 1) + 1) → ℝ := fun k ↦
        if h1 : k.1 ≤ i.1 then x ⟨k.1, by omega⟩
        else if k.1 = i.1 + 1 then yReal
        else x ⟨k.1 - 1, by have := k.isLt; omega⟩
      have hins_le : ∀ (m : ℕ) (hm : m < (c.length + 1) + 1) (hmi : m ≤ i.1),
          insThresholds ⟨m, hm⟩ = x ⟨m, by omega⟩ := fun m hm hmi ↦ by
        dsimp only [insThresholds]; rw [dite_eq_left hmi]
      have hins_eq : ∀ (hm : i.1 + 1 < (c.length + 1) + 1),
          insThresholds ⟨i.1 + 1, hm⟩ = yReal := fun hm ↦ by
        dsimp only [insThresholds]; rw [dite_eq_right (by omega), ite_eq_left rfl]
      have hins_gt : ∀ (m : ℕ) (hm : m < (c.length + 1) + 1) (hmi : i.1 + 1 < m),
          insThresholds ⟨m, hm⟩ = x ⟨m - 1, by omega⟩ := fun m hm hmi ↦ by
        dsimp only [insThresholds]; rw [dite_eq_right (by omega), ite_eq_right (by omega)]
      have hins_mono : StrictMono insThresholds := by
        intro a b hab
        have hstep : ∀ k : ℕ, (hk : k < c.length + 1) →
            insThresholds ⟨k, by omega⟩ < insThresholds ⟨k + 1, by omega⟩ := by
          intro k hk
          dsimp only [insThresholds]
          by_cases h1 : k ≤ i.1
          · rw [dite_eq_left h1]
            by_cases h2 : k + 1 ≤ i.1
            · rw [dite_eq_left h2]
              exact hx.1 (show (⟨k, by omega⟩ : Fin (c.length + 1)) < ⟨k + 1, by omega⟩ from
                Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
            · have hk_eq : k = i.1 := by omega
              rw [dite_eq_right h2, ite_eq_left (by omega : k + 1 = i.1 + 1)]
              have hx_eq : x ⟨k, by omega⟩ = x i.castSucc :=
                congrArg x (Fin.ext hk_eq)
              rw [hx_eq]
              exact hy_bounds.1
          · rw [dite_eq_right h1]
            by_cases h2 : k = i.1 + 1
            · rw [ite_eq_left h2, dite_eq_right (by omega : ¬ k + 1 ≤ i.1),
                ite_eq_right (by omega : ¬ k + 1 = i.1 + 1)]
              have hx_eq : x ⟨k + 1 - 1, by omega⟩ = x i.succ :=
                congrArg x (Fin.ext (by simp [h2]))
              rw [hx_eq]
              exact hy_bounds.2
            · rw [ite_eq_right h2, dite_eq_right (by omega : ¬ k + 1 ≤ i.1),
                ite_eq_right (by omega : ¬ k + 1 = i.1 + 1)]
              exact hx.1 (show (⟨k - 1, by omega⟩ : Fin (c.length + 1)) < ⟨k + 1 - 1, by omega⟩ from
                Fin.mk_lt_mk.mpr (by omega))
        exact Fin.strictMono_iff_lt_succ.mpr (fun a ↦ hstep a.1 a.isLt) hab
      have hins_not_int : ∀ k : Fin ((c.length + 1) + 1), ∀ z : ℤ, insThresholds k ≠ (z : ℝ) := by
        intro k z
        dsimp only [insThresholds]
        split_ifs
        · exact hx.2.1 _ z
        · exact hy_not_int z
        · exact hx.2.1 _ z
      -- For each `j`, bound `#{v ∈ insert u Si | leftCount v = j}`.
      have hbucket : ∀ j : {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i},
          ((insert u Si).filter (fun v ↦ leftCount v = j.1)).card ≤
            M (splitBlock c i j.1 j.2.1 j.2.2) := by
        intro j
        let c' := splitBlock c i j.1 j.2.1 j.2.2
        have hlen' : c'.length + 1 = (c.length + 1) + 1 := by rw [splitBlock_length]
        let x' : Fin (c'.length + 1) → ℝ := fun k ↦ insThresholds ⟨k.1, hlen' ▸ k.isLt⟩
        let Bj : Finset H.edges := (insert u Si).filter (fun v ↦ leftCount v = j.1)
        let Sj : Finset (Finset ℤ) := Bj.image Subtype.val
        have hSj_sub : Sj ⊆ H.edges := fun e he ↦ by
          rcases Finset.mem_image.mp he with ⟨v, _, rfl⟩; exact v.2
        have hSj_card : Sj.card = Bj.card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        have hSj_part : IsCompPartite (H.submatching Sj hSj_sub) c' := by
          refine (isCompPartite_def _ _).mpr ⟨x', ?_, ?_, ?_⟩
          · intro a b hab; exact hins_mono (Fin.mk_lt_mk.mpr hab)
          · intro k z; exact hins_not_int ⟨k.1, hlen' ▸ k.isLt⟩ z
          · intro e he k
            rw [OrderedMatching.submatching_edges] at he
            rcases Finset.mem_image.mp he with ⟨v, hvBj, rfl⟩
            have hv_cnt : leftCount v = j.1 := (Finset.mem_filter.mp hvBj).2
            have hkc := k.isLt
            have hlc' : c'.length = c.length + 1 := splitBlock_length c i j.1 j.2.1 j.2.2
            have hx'cast : ∀ hbound : k.1 < (c.length + 1) + 1,
                x' k.castSucc = insThresholds ⟨k.1, hbound⟩ := fun hbound ↦ by
              dsimp only [x']; congr 1
            have hx'succ : ∀ hbound : k.1 + 1 < (c.length + 1) + 1,
                x' k.succ = insThresholds ⟨k.1 + 1, hbound⟩ := fun hbound ↦ by
              dsimp only [x']; congr 1
            rcases lt_trichotomy k.1 i.1 with hki | hki | hki
            · have hk_eq : k.1 < c.length := by omega
              have hlo : x' k.castSucc = x (⟨k.1, hk_eq⟩ : Fin c.length).castSucc := by
                rw [hx'cast (by omega), hins_le k.1 (by omega) hki.le]; rfl
              have hhi : x' k.succ = x (⟨k.1, hk_eq⟩ : Fin c.length).succ := by
                rw [hx'succ (by omega), hins_le (k.1 + 1) (by omega) (by omega)]; rfl
              rw [hlo, hhi, hx.2.2 v.1 v.2 ⟨k.1, hk_eq⟩]
              exact (splitBlock_blocksFun_lt c i j.1 j.2.1 j.2.2 hki).symm
            · have hlo : x' k.castSucc = x i.castSucc := by
                rw [hx'cast (by omega), hins_le k.1 (by omega) hki.le]
                exact congrArg x (Fin.ext hki)
              have hhi : x' k.succ = yReal := by
                have hks : k.1 + 1 = i.1 + 1 := by omega
                rw [hx'succ (by omega)]
                have heq_fin : (⟨k.1 + 1, by omega⟩ : Fin ((c.length + 1) + 1)) =
                    ⟨i.1 + 1, by omega⟩ := Fin.ext hks
                rw [heq_fin, hins_eq]
              rw [hlo, hhi]
              change leftCount v = c'.blocksFun k
              rw [hv_cnt, splitBlock_blocksFun_eq c i j.1 j.2.1 j.2.2 hki]
            · by_cases hks : k.1 = i.1 + 1
              · have hlo : x' k.castSucc = yReal := by
                  rw [hx'cast (by omega)]
                  have heq_fin : (⟨k.1, by omega⟩ : Fin ((c.length + 1) + 1)) =
                      ⟨i.1 + 1, by omega⟩ := Fin.ext hks
                  rw [heq_fin, hins_eq]
                have hhi : x' k.succ = x i.succ := by
                  rw [hx'succ (by omega), hins_gt (k.1 + 1) (by omega) (by omega)]
                  exact congrArg x (Fin.ext (by simp [hks]))
                rw [hlo, hhi, splitBlock_blocksFun_succ c i j.1 j.2.1 j.2.2 hks]
                have hpart_slice : edgeSlice v.1 (x i.castSucc) (x i.succ) =
                    edgeSlice v.1 (x i.castSucc) yReal ∪ edgeSlice v.1 yReal (x i.succ) := by
                  ext z
                  simp only [mem_edgeSlice, Finset.mem_union]
                  constructor
                  · rintro ⟨hz, hz1, hz2⟩
                    rcases lt_or_gt_of_ne (hy_not_int z).symm with hzy | hyz
                    · exact Or.inl ⟨hz, hz1, hzy⟩
                    · exact Or.inr ⟨hz, hyz, hz2⟩
                  · rintro (⟨hz, hz1, hz2⟩ | ⟨hz, hz1, hz2⟩)
                    · exact ⟨hz, hz1, hz2.trans hy_bounds.2⟩
                    · exact ⟨hz, hy_bounds.1.trans hz1, hz2⟩
                have hdisj_slice : Disjoint (edgeSlice v.1 (x i.castSucc) yReal)
                    (edgeSlice v.1 yReal (x i.succ)) :=
                  Finset.disjoint_left.mpr fun z h1 h2 ↦ by
                    have a1 := (mem_edgeSlice.mp h1).2.2
                    have a2 := (mem_edgeSlice.mp h2).2.1
                    linarith
                have hcard_total := hx.2.2 v.1 v.2 i
                rw [hpart_slice, Finset.card_union_of_disjoint hdisj_slice] at hcard_total
                have hleft_eq : (edgeSlice v.1 (x i.castSucc) yReal).card = j.1 := hv_cnt
                rw [hleft_eq] at hcard_total
                omega
              · have hkgt : i.1 + 1 < k.1 := by omega
                have hlo : x' k.castSucc = x (⟨k.1 - 1, by omega⟩ : Fin c.length).castSucc := by
                  rw [hx'cast (by omega), hins_gt k.1 (by omega) hkgt]; rfl
                have hhi : x' k.succ = x (⟨k.1 - 1, by omega⟩ : Fin c.length).succ := by
                  rw [hx'succ (by omega), hins_gt (k.1 + 1) (by omega) (by omega)]
                  exact congrArg x (Fin.ext (by simp; omega))
                rw [hlo, hhi, hx.2.2 v.1 v.2 ⟨k.1 - 1, by omega⟩]
                exact (splitBlock_blocksFun_gt c i j.1 j.2.1 j.2.2 hkgt).symm
        have hnot := hno_b c' (compCovers_splitBlock c i j.1 j.2.1 j.2.2) Sj hSj_sub
        by_contra hgt
        push Not at hgt
        exact hnot (hSj_card ▸ hgt) hSj_part
      have hcard_ins : (insert u Si).card ≤
          ∑ j : {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i}, M (splitBlock c i j.1 j.2.1 j.2.2) := by
        have hun : insert u Si =
            (Finset.univ : Finset {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i}).biUnion
              (fun j ↦ (insert u Si).filter (fun v ↦ leftCount v = j.1)) := by
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · intro hv
            obtain ⟨h1, h2⟩ := hleft_bounds v hv
            exact ⟨⟨leftCount v, h1, h2⟩, hv, rfl⟩
          · rintro ⟨_, hv, _⟩; exact hv
        have hpw : ((Finset.univ : Finset {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i}) :
            Set {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i}).PairwiseDisjoint
              (fun j ↦ (insert u Si).filter (fun v ↦ leftCount v = j.1)) := by
          intro j1 _ j2 _ hne
          refine Finset.disjoint_left.mpr fun v h1 h2 ↦ ?_
          exact hne (Subtype.ext
            ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
        rw [hun, Finset.card_biUnion hpw]
        exact Finset.sum_le_sum fun j _ ↦ hbucket j
      have hu_not_Si : u ∉ Si := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
      rw [Finset.card_insert_of_notMem hu_not_Si] at hcard_ins
      change Si.card ≤ _
      omega
    · rw [ite_eq_right hbi, tsub_zero]
      have hbc1 : c.blocksFun i = 1 := by have := c.one_le_blocksFun i; omega
      have hSi_empty : Finset.univ.filter (fun v : H.edges ↦ u ≠ v ∧
          (edgeSlice v.1 (x i.castSucc) (x i.succ)).min' (hxne v i) ≤
            (edgeSlice u.1 (x i.castSucc) (x i.succ)).min' (hxne u i) ∧
          (edgeSlice u.1 (x i.castSucc) (x i.succ)).min' (hxne u i) ≤
            (edgeSlice v.1 (x i.castSucc) (x i.succ)).max' (hxne v i)) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨huv, h1, h2⟩
        have hcard_v : (edgeSlice v.1 (x i.castSucc) (x i.succ)).card = 1 := by
          rw [hx.2.2 v.1 v.2 i, hbc1]
        obtain ⟨zv, hzv⟩ := Finset.card_eq_one.mp hcard_v
        have hv_min : (edgeSlice v.1 (x i.castSucc) (x i.succ)).min' (hxne v i) = zv := by
          simp [hzv]
        have hv_max : (edgeSlice v.1 (x i.castSucc) (x i.succ)).max' (hxne v i) = zv := by
          simp [hzv]
        rw [hv_min] at h1
        rw [hv_max] at h2
        have heq_z : (edgeSlice u.1 (x i.castSucc) (x i.succ)).min' (hxne u i) = zv :=
          le_antisymm h2 h1
        have hm1 : zv ∈ u.1 :=
          (mem_edgeSlice.mp (heq_z ▸ Finset.min'_mem _ (hxne u i))).1
        have hm2 : zv ∈ v.1 := (mem_edgeSlice.mp (by rw [hzv]; simp)).1
        exact Finset.disjoint_left.mp
          (H.disjoint_of_ne u.2 v.2 (Subtype.coe_ne_coe.mpr huv)) hm1 hm2
      rw [hSi_empty, Finset.card_empty]
      exact Nat.zero_le _
  -- Sum over `i : Fin c.length` to bound total out-degree of each `u` by `Mtotal - 1`.
  have hout_deg : ∀ u : H.edges, (Finset.univ.filter (fun v : H.edges ↦ OutRel u v)).card ≤
      Mtotal - 1 := by
    intro u
    have hcov_sum : Mtotal =
        ∑ i : {i : Fin c.length // 2 ≤ c.blocksFun i},
          let _ := instFJ i.1
          ∑ j : {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i.1},
            M (splitBlock c i.1 j.1 j.2.1 j.2.2) := by
      dsimp only [Mtotal]
      let _ := fun i : {i : Fin c.length // 2 ≤ c.blocksFun i} ↦ instFJ i.1
      rw [Fintype.sum_equiv (compCoversSigmaEquiv c)
        (fun p : {c' : Composition r // CompCovers c c'} ↦ M p.1)
        (fun q : (Σ i : {i : Fin c.length // 2 ≤ c.blocksFun i},
          {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i.1}) ↦
            M (splitBlock c q.1.1 q.2.1 q.2.2.1 q.2.2.2))
        (fun p ↦ congrArg (fun r' : {c' : Composition r // CompCovers c c'} ↦ M r'.1)
          ((compCoversSigmaEquiv c).symm_apply_apply p).symm)]
      exact Fintype.sum_sigma _
    have hex_ge2 : ∃ i : Fin c.length, 2 ≤ c.blocksFun i := by
      by_contra hno
      push Not at hno
      have hsum_le : ∑ i : Fin c.length, c.blocksFun i ≤ ∑ _i : Fin c.length, 1 :=
        Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (hno i)
      rw [c.sum_blocksFun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at hsum_le
      omega
    have hsub : Finset.univ.filter (fun v : H.edges ↦ OutRel u v) ⊆
        (Finset.univ : Finset (Fin c.length)).biUnion fun i ↦
          Finset.univ.filter (fun v : H.edges ↦ u ≠ v ∧
            (edgeSlice v.1 (x i.castSucc) (x i.succ)).min' (hxne v i) ≤
              (edgeSlice u.1 (x i.castSucc) (x i.succ)).min' (hxne u i) ∧
            (edgeSlice u.1 (x i.castSucc) (x i.succ)).min' (hxne u i) ≤
              (edgeSlice v.1 (x i.castSucc) (x i.succ)).max' (hxne v i)) := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨huv, i, hi1, hi2⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv, hi1, hi2⟩⟩
    have hcard_le := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hsum_i :
        ∑ i : Fin c.length,
          (Finset.univ.filter (fun v : H.edges ↦ u ≠ v ∧
            (edgeSlice v.1 (x i.castSucc) (x i.succ)).min' (hxne v i) ≤
              (edgeSlice u.1 (x i.castSucc) (x i.succ)).min' (hxne u i) ∧
            (edgeSlice u.1 (x i.castSucc) (x i.succ)).min' (hxne u i) ≤
              (edgeSlice v.1 (x i.castSucc) (x i.succ)).max' (hxne v i))).card ≤
          ∑ i : Fin c.length,
            (let _ := instFJ i
            ∑ j : {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i},
              M (splitBlock c i j.1 j.2.1 j.2.2) - if 2 ≤ c.blocksFun i then 1 else 0) :=
      Finset.sum_le_sum fun i _ ↦ hout_i u i
    have hsplit_sum :
        ∑ i : Fin c.length,
          (let _ := instFJ i
          ∑ j : {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i},
            M (splitBlock c i j.1 j.2.1 j.2.2) - if 2 ≤ c.blocksFun i then 1 else 0) ≤
          Mtotal - 1 := by
      let f_term (i : Fin c.length) : ℕ :=
        let _ := instFJ i
        ∑ j : {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i}, M (splitBlock c i j.1 j.2.1 j.2.2)
      let g_term (i : Fin c.length) : ℕ := if 2 ≤ c.blocksFun i then 1 else 0
      have hg_le : ∀ i : Fin c.length, g_term i ≤ f_term i := by
        intro i
        dsimp only [g_term]
        split_ifs with hi
        · let _ := instFJ i
          have hpos1 : 1 ≤ (1 : ℕ) ∧ 1 < c.blocksFun i := ⟨le_rfl, hi⟩
          have hle_sum : M (splitBlock c i 1 hpos1.1 hpos1.2) ≤ f_term i := by
            let _ := instFJ i
            exact Finset.single_le_sum (f := fun j : {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i} ↦
              M (splitBlock c i j.1 j.2.1 j.2.2)) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ (⟨1, hpos1⟩ : {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i}))
          exact lt_of_lt_of_le (hM _ (compCovers_splitBlock c i 1 hpos1.1 hpos1.2)) hle_sum
        · exact Nat.zero_le _
      have hzero_lt2 : ∀ i : Fin c.length, ¬ 2 ≤ c.blocksFun i → f_term i = 0 := by
        intro i hi
        let _ := instFJ i
        have hise : IsEmpty {j : ℕ // 1 ≤ j ∧ j < c.blocksFun i} :=
          ⟨fun j ↦ by have := j.2; omega⟩
        simp [f_term]
      have hsum_f : ∑ i : Fin c.length, f_term i = Mtotal := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun i : Fin c.length ↦ 2 ≤ c.blocksFun i) f_term]
        have hzero_sub : ∑ i : {i : Fin c.length // ¬ 2 ≤ c.blocksFun i}, f_term i.1 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ hzero_lt2 i.1 i.2
        rw [hzero_sub, add_zero, hcov_sum]
      have hsum_g_pos : 1 ≤ ∑ i : Fin c.length, g_term i := by
        obtain ⟨i₀, hi₀⟩ := hex_ge2
        have hg0 : g_term i₀ = 1 := ite_eq_left hi₀
        exact hg0 ▸
          Finset.single_le_sum (f := g_term) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      have hadd : (∑ i : Fin c.length, (f_term i - g_term i)) + ∑ i : Fin c.length, g_term i =
          ∑ i : Fin c.length, f_term i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hg_le i)
      change ∑ i : Fin c.length, (f_term i - g_term i) ≤ Mtotal - 1
      omega
    exact (hcard_le.trans hsum_i).trans hsplit_sum
  -- Sum vertex degrees in `G` via oriented pairs, then apply Caro–Wei + Cauchy–Schwarz.
  have hdeg_sum : ∑ u : H.edges, G.degree u ≤ 2 * (Mtotal - 1) * Fintype.card H.edges := by
    let E : Finset (H.edges × H.edges) := Finset.univ.filter (fun p ↦ G.Adj p.1 p.2)
    let E₁ : Finset (H.edges × H.edges) := Finset.univ.filter (fun p ↦ OutRel p.1 p.2)
    let E₂ : Finset (H.edges × H.edges) := Finset.univ.filter (fun p ↦ OutRel p.2 p.1)
    have hE_eq : ∑ u : H.edges, G.degree u = E.card := by
      have hsub : E = (Finset.univ : Finset H.edges).biUnion fun u ↦
          (G.neighborFinset u).map ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        ext p
        rcases p with ⟨u, v⟩
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h ↦ ⟨u, v, h, rfl⟩, fun ⟨u', v', h, hp⟩ ↦ by
          rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact h⟩
      have hpw : ((Finset.univ : Finset H.edges) : Set H.edges).PairwiseDisjoint fun u ↦
          (G.neighborFinset u).map ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        intro u₁ _ u₂ _ hne
        refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
        rcases Finset.mem_map.mp h1 with ⟨v₁, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨v₂, _, h2'⟩
        exact hne (Prod.mk.inj h2').1.symm
      rw [hsub, Finset.card_biUnion hpw]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.card_map, G.card_neighborFinset_eq_degree]
    have hE₁_le : E₁.card ≤ Fintype.card H.edges * (Mtotal - 1) := by
      have hcard1 : E₁.card = ∑ u : H.edges,
          (Finset.univ.filter (fun v : H.edges ↦ OutRel u v)).card := by
        have hsub : E₁ = (Finset.univ : Finset H.edges).biUnion fun u ↦
            (Finset.univ.filter (fun v : H.edges ↦ OutRel u v)).map
              ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
          ext p
          rcases p with ⟨u, v⟩
          simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_map]
          exact ⟨fun h ↦ ⟨u, v, h, rfl⟩, fun ⟨u', v', h, hp⟩ ↦ by
            rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact h⟩
        have hpw : ((Finset.univ : Finset H.edges) : Set H.edges).PairwiseDisjoint fun u ↦
            (Finset.univ.filter (fun v : H.edges ↦ OutRel u v)).map
              ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
          intro u₁ _ u₂ _ hne
          refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
          rcases Finset.mem_map.mp h1 with ⟨v₁, _, rfl⟩
          rcases Finset.mem_map.mp h2 with ⟨v₂, _, h2'⟩
          exact hne (Prod.mk.inj h2').1.symm
        rw [hsub, Finset.card_biUnion hpw]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.card_map _
      rw [hcard1]
      calc ∑ u : H.edges, (Finset.univ.filter (fun v : H.edges ↦ OutRel u v)).card
          ≤ ∑ _u : H.edges, (Mtotal - 1) := Finset.sum_le_sum fun u _ ↦ hout_deg u
        _ = Fintype.card H.edges * (Mtotal - 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hE₂_eq : E₂.card = E₁.card := by
      have himg : E₁.image Prod.swap = E₂ := by
        ext p
        simp only [Finset.mem_image, E₁, E₂, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ hq, fun hp ↦ ⟨p.swap, hp, by simp⟩⟩
      rw [← himg, Finset.card_image_of_injective _ Prod.swap_injective]
    have hE_sub : E ⊆ E₁ ∪ E₂ := by
      intro p hp
      simp only [E, E₁, E₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hadj_or p.1 p.2 hp
    have hE_le := (Finset.card_le_card hE_sub).trans (Finset.card_union_le E₁ E₂)
    calc ∑ u : H.edges, G.degree u
        = E.card := hE_eq
      _ ≤ E₁.card + E₂.card := hE_le
      _ = 2 * E₁.card := by rw [hE₂_eq]; ring
      _ ≤ 2 * (Fintype.card H.edges * (Mtotal - 1)) := Nat.mul_le_mul_left 2 hE₁_le
      _ = 2 * (Mtotal - 1) * Fintype.card H.edges := by ring
  obtain ⟨I, hIind, hIcard⟩ := exists_indepSet_card_mul_ge G hMtotal_pos hdeg_sum
  let S : Finset (Finset ℤ) := I.image Subtype.val
  have hS_sub : S ⊆ H.edges := fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨u, _, rfl⟩; exact u.2
  have hS_card : S.card = I.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hS_iw : IsIntervalWiseCompPartite (H.submatching S hS_sub) c := by
    refine ⟨x, ⟨⟨hx.1, hx.2.1, fun e he i ↦ hx.2.2 e (hS_sub he) i⟩, fun e he f hf hne i ↦ ?_⟩⟩
    rw [OrderedMatching.submatching_edges] at he hf
    rcases Finset.mem_image.mp he with ⟨u, huI, rfl⟩
    rcases Finset.mem_image.mp hf with ⟨v, hvI, rfl⟩
    have huv : u ≠ v := fun h ↦ hne (congrArg Subtype.val h)
    have hnot_adj : ¬ G.Adj u v := hIind (Finset.mem_coe.mpr huI) (Finset.mem_coe.mpr hvI) huv
    by_contra hnot_disj
    exact hnot_adj ⟨huv, i, hnot_disj⟩
  have hH_le : H.size ≤ 2 * Mtotal * S.card := by
    rw [hS_card, OrderedMatching.size_eq_card, ← Fintype.card_coe H.edges]
    exact hIcard
  have hlt : (2 * ∑ c' : {c' : Composition r // CompCovers c c'}, M c'.1) * S.card < H.size :=
    hno_a S hS_sub hS_iw
  change 2 * Mtotal * S.card < H.size at hlt
  omega

/-- **Inductive multiparameter upper bound**: if `H : OrderedMatching r ℤ` (`0 < r`) is
`c`-partite and every `P`-clique in `H` for collectable `P` has size at most `m P` (`0 < m P`),
then `H.size ≤ 2 ^ (r - c.length) * ∑ ch : CompTailChain c, ∏ P ∈ chainPatternUnion hr ch, m P`. -/
theorem size_le_of_isCompPartite {r : ℕ} (hr : 0 < r) (c : Composition r)
    (m : Pattern r → ℕ) (hm_pos : ∀ P, IsCollectable hr P → 0 < m P)
    (H : OrderedMatching r ℤ) (hH : IsCompPartite H c)
    (hclique : ∀ P, IsCollectable hr P → ∀ S : Finset (Finset ℤ), IsPatternClique H P S →
      S.card ≤ m P) :
    H.size ≤ 2 ^ (r - c.length) *
      ∑ ch : CompTailChain c, ∏ P ∈ chainPatternUnion hr ch, m P := by
  classical
  induction hd : r - c.length generalizing c H with
  | zero =>
    have hlen : c.length = r := by have := c.length_le; omega
    have hc_ones : c = Composition.ones r := (Composition.eq_ones_iff_length (c := c)).mpr hlen
    subst hc_ones
    have hiw : IsIntervalWiseCompPartite H (Composition.ones r) :=
      (isIntervalWiseCompPartite_ones_iff H).mpr hH
    have hle_prod := card_le_prod_of_isIntervalWiseCompPartite hr H (Composition.ones r) hiw m
      fun P hP S hS ↦ hclique P ⟨Composition.ones r, hP⟩ S hS
    have hcard_ones : Fintype.card (CompTailChain (Composition.ones r)) = 1 := by
      rw [card_compTailChain, Composition.ones_length, Nat.sub_self, Nat.factorial_zero]
    obtain ⟨ch₀⟩ := (inferInstance : Nonempty (CompTailChain (Composition.ones r)))
    have huniq : ∀ ch : CompTailChain (Composition.ones r), ch = ch₀ := fun ch ↦ by
      have : Subsingleton (CompTailChain (Composition.ones r)) :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim ch ch₀
    have hsum_eq :
        ∑ ch : CompTailChain (Composition.ones r),
          ∏ P ∈ chainPatternUnion hr ch, m P =
        ∏ P ∈ patternClass hr (Composition.ones r), m P := by
      have hfin : (Finset.univ : Finset (CompTailChain (Composition.ones r))) = {ch₀} := by
        ext ch; simp [huniq ch]
      rw [hfin, Finset.sum_singleton]
      have hunion : chainPatternUnion hr ch₀ = patternClass hr (Composition.ones r) := by
        ext P
        simp only [mem_chainPatternUnion]
        constructor
        · rintro ⟨i, hi⟩
          have hi_lt : i.1 < 1 := by simpa [Composition.ones_length] using i.isLt
          have hi0 : i = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by omega)
          rwa [hi0, ch₀.head_eq] at hi
        · intro hP
          refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
          rwa [ch₀.head_eq]
      rw [hunion]
    rw [pow_zero, one_mul, hsum_eq]
    exact hle_prod
  | succ d ih =>
    have hs : c.length < r := by omega
    let M : Composition r → ℕ := fun c' ↦
      2 ^ (r - c'.length) * ∑ ch' : CompTailChain c', ∏ P ∈ chainPatternUnion hr ch', m P
    have hM_pos : ∀ c', CompCovers c c' → 0 < M c' := by
      intro c' _
      obtain ⟨ch'⟩ := (inferInstance : Nonempty (CompTailChain c'))
      have hprod_pos : 0 < ∏ P ∈ chainPatternUnion hr ch', m P :=
        Finset.prod_pos fun P hP ↦ hm_pos P (isCollectable_of_mem_chainPatternUnion hr hP)
      have hsum_pos : 0 < ∑ ch'' : CompTailChain c', ∏ P ∈ chainPatternUnion hr ch'', m P :=
        lt_of_lt_of_le hprod_pos (Finset.single_le_sum
          (f := fun ch'' : CompTailChain c' ↦ ∏ P ∈ chainPatternUnion hr ch'', m P)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ch'))
      exact Nat.mul_pos (Nat.pow_pos (by decide)) hsum_pos
    rcases exists_intervalWise_or_refines_partite c hs M hM_pos H hH with
      ⟨S, hS, hS_iw, hS_bound⟩ | ⟨c', hcov, S, hS, hS_gt, hS_part⟩
    · have hS_le_prod : S.card ≤ ∏ P ∈ patternClass hr c, m P :=
        card_le_prod_of_isIntervalWiseCompPartite hr (H.submatching S hS) c hS_iw m
          fun P hP T hT ↦ hclique P ⟨c, hP⟩ T (hT.of_submatching hS)
      have hH_le : H.size ≤
          2 * (∑ c' : {c' : Composition r // CompCovers c c'}, M c'.1) *
            ∏ P ∈ patternClass hr c, m P :=
        hS_bound.trans (Nat.mul_le_mul_left _ hS_le_prod)
      have hsum_c' :
          ∑ c' : {c' : Composition r // CompCovers c c'}, M c'.1 =
          2 ^ d * ∑ ch : CompTailChain c,
            ∏ P ∈ chainPatternUnion hr (ch.tail hs), m P := by
        have hterm : ∀ c' : {c' : Composition r // CompCovers c c'},
            M c'.1 = 2 ^ d * ∑ ch' : CompTailChain c'.1, ∏ P ∈ chainPatternUnion hr ch', m P := by
          intro c'
          have hlen' : c'.1.length = c.length + 1 := c'.2.2
          have hd' : r - c'.1.length = d := by omega
          dsimp only [M]
          rw [hd']
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        symm
        rw [Fintype.sum_equiv (compTailChainEquiv hs)
          (fun ch : CompTailChain c ↦ ∏ P ∈ chainPatternUnion hr (ch.tail hs), m P)
          (fun p : (Σ c' : {c' : Composition r // CompCovers c c'}, CompTailChain c'.1) ↦
            ∏ P ∈ chainPatternUnion hr p.2, m P)
          (fun _ ↦ rfl)]
        exact Fintype.sum_sigma _
      have hprod_split :
          (∑ ch : CompTailChain c, ∏ P ∈ chainPatternUnion hr (ch.tail hs), m P) *
            ∏ P ∈ patternClass hr c, m P =
          ∑ ch : CompTailChain c, ∏ P ∈ chainPatternUnion hr ch, m P := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ch _ ↦ ?_
        rw [mul_comm, ← prod_chainPatternUnion_eq hr hs ch m]
      calc H.size
          ≤ 2 * (∑ c' : {c' : Composition r // CompCovers c c'}, M c'.1) *
              ∏ P ∈ patternClass hr c, m P := hH_le
        _ = 2 * (2 ^ d * ∑ ch : CompTailChain c,
              ∏ P ∈ chainPatternUnion hr (ch.tail hs), m P) *
              ∏ P ∈ patternClass hr c, m P := by rw [hsum_c']
        _ = (2 * 2 ^ d) *
              ((∑ ch : CompTailChain c, ∏ P ∈ chainPatternUnion hr (ch.tail hs), m P) *
                ∏ P ∈ patternClass hr c, m P) := by ring
        _ = 2 ^ (d + 1) *
              ∑ ch : CompTailChain c, ∏ P ∈ chainPatternUnion hr ch, m P := by
            rw [hprod_split, pow_succ']
    · exfalso
      have hS_le : (H.submatching S hS).size ≤ M c' := by
        have h1 := ih c' (H.submatching S hS) hS_part (fun P hP T hT ↦
          hclique P hP T (hT.of_submatching hS)) (by have := hcov.2; omega)
        have hlen_c' : r - c'.length = d := by have := hcov.2; omega
        dsimp only [M]
        rw [hlen_c']
        exact h1
      rw [OrderedMatching.size_eq_card, OrderedMatching.submatching_edges] at hS_le
      omega

end DichotomyAndInduction

/-! ### Main Ramsey upper bounds (Theorems 1.2, 1.1, and $L_r(n)$ estimates) -/

section MainUpperBounds

/-- **Multiparameter Ramsey upper bound**: for `0 < r`, any ordered `r`-uniform hypergraph
matching `H` on an arbitrary linear order `V` in which every `P`-clique (for collectable `P`)
has size at most `m P` (`0 < m P`) satisfies
`H.size ≤ 2 ^ (r - 1) * ∑ ch : CompMaximalChain r hr, ∏ P ∈ chainPatternUnion hr ch, m P`. -/
theorem size_le_sum_chains_prod {r : ℕ} (hr : 0 < r) {V : Type*} [LinearOrder V]
    (m : Pattern r → ℕ) (hm_pos : ∀ P, IsCollectable hr P → 0 < m P)
    (H : OrderedMatching r V)
    (hclique : ∀ P, IsCollectable hr P → ∀ S : Finset (Finset V), IsPatternClique H P S →
      S.card ≤ m P) :
    H.size ≤ 2 ^ (r - 1) *
      ∑ ch : CompMaximalChain r hr, ∏ P ∈ chainPatternUnion hr ch, m P := by
  obtain ⟨H', hH'_sz, hH'_cl⟩ := H.exists_int_realization
  have hle := size_le_of_isCompPartite hr (Composition.single r hr) m hm_pos H'
    (isCompPartite_single hr H') fun P hP S' hS' ↦ (hH'_cl P (m P)).mp (hclique P hP) S' hS'
  rw [Composition.single_length hr] at hle
  exact hH'_sz ▸ hle

/-- **Uniform Ramsey upper bound**: for `0 < r` and `0 < m`, any ordered `r`-uniform hypergraph
matching `H` on an arbitrary linear order `V` whose `P`-cliques all have size at most `m`
satisfies `H.size ≤ 2 ^ (r - 1) * (r - 1)! * m ^ (2 ^ r - 1)`. -/
theorem size_le_two_pow_mul_factorial_mul_pow {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    {V : Type*} [LinearOrder V] (H : OrderedMatching r V)
    (hclique : ∀ P : Pattern r, ∀ S : Finset (Finset V), IsPatternClique H P S → S.card ≤ m) :
    H.size ≤ 2 ^ (r - 1) * (r - 1).factorial * m ^ (2 ^ r - 1) := by
  have hle := size_le_sum_chains_prod hr (fun _ ↦ m) (fun _ _ ↦ hm) H
    (fun P _ S hS ↦ hclique P S hS)
  have hterm : ∀ ch : CompMaximalChain r hr,
      (∏ _P ∈ chainPatternUnion hr ch, m) = m ^ (2 ^ r - 1) := fun ch ↦ by
    rw [Finset.prod_const, card_chainPatternUnion_maximal hr ch]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_compMaximalChain hr, smul_eq_mul] at hle
  linarith

/-- For every `0 < r`, the Ramsey constant satisfies `2 ^ (r - 1) * (r - 1)! < 2 ^ (2 ^ r - 1)`. -/
theorem two_pow_mul_factorial_lt_two_pow_two_pow_sub_one {r : ℕ} (hr : 0 < r) :
    2 ^ (r - 1) * (r - 1).factorial < 2 ^ (2 ^ r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hk_pow : 2 * k ≤ 2 ^ (k + 1) := by
      have h1 : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self)
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 h1
    have hpow_le : (k + 1) + (2 ^ k - 1) ≤ 2 ^ (k + 1) - 1 := by
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hk_pow2 : k + 1 ≤ 2 ^ k := by
        clear ih hk_pow
        induction k, hk using Nat.le_induction with
        | base => decide
        | succ m hm ihm =>
          rw [pow_succ']
          omega
      rw [pow_succ']
      omega
    have hk_eq : 2 ^ k * k.factorial = (2 * k) * (2 ^ (k - 1) * (k - 1).factorial) := by
      calc 2 ^ k * k.factorial
          = 2 ^ ((k - 1) + 1) * ((k - 1) + 1).factorial := by rw [Nat.sub_add_cancel hk]
        _ = (2 * ((k - 1) + 1)) * (2 ^ (k - 1) * (k - 1).factorial) := by
            rw [pow_succ, Nat.factorial_succ]; ring
        _ = (2 * k) * (2 ^ (k - 1) * (k - 1).factorial) := by rw [Nat.sub_add_cancel hk]
    calc 2 ^ (k + 1 - 1) * (k + 1 - 1).factorial
        = 2 ^ k * k.factorial := by rw [Nat.add_sub_cancel]
      _ = (2 * k) * (2 ^ (k - 1) * (k - 1).factorial) := hk_eq
      _ < 2 ^ (k + 1) * 2 ^ (2 ^ k - 1) := by
          have h1 : 0 < 2 * k := by omega
          have h2 := Nat.mul_lt_mul_of_pos_left ih h1
          have h3 := Nat.mul_le_mul_right (2 ^ (2 ^ k - 1)) hk_pow
          exact lt_of_lt_of_le h2 h3
      _ = 2 ^ ((k + 1) + (2 ^ k - 1)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 ^ (k + 1) - 1) := Nat.pow_le_pow_right (by decide) hpow_le

/-- Quantitative lower bound on `ramseyMatchingNumber r n`: for `0 < r` and `n : ℕ`,
`(2^(r-1) * (r-1)!) ^ (-1 / (2^r - 1)) * n ^ (1 / (2^r - 1)) ≤ ramseyMatchingNumber r n`. -/
theorem ramseyMatchingNumber_ge_const_rpow {r : ℕ} (hr : 0 < r) (n : ℕ) :
    ((2 ^ (r - 1) * (r - 1).factorial : ℕ) : ℝ) ^ (-(1 : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ)) *
        (n : ℝ) ^ ((1 : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ)) ≤
      (ramseyMatchingNumber r n : ℝ) := by
  set d : ℕ := 2 ^ r - 1
  have hd_pos : 0 < d := by
    have : 2 ≤ 2 ^ r := Nat.pow_le_pow_right (Nat.le_succ 1) hr
    omega
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hexp_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (d : ℝ) := div_nonneg zero_le_one hdR_pos.le
  set C : ℕ := 2 ^ (r - 1) * (r - 1).factorial
  have hC_pos : 0 < C := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos _)
  have hCR_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [one_div, Real.zero_rpow (inv_ne_zero hdR_pos.ne')]
  · obtain ⟨H, hH_sz, hH_L⟩ := exists_orderedMatching_attains_ramseyMatchingNumber hr n
    have hH_ne : H.edges.Nonempty := by
      rw [Finset.card_pos.symm, ← OrderedMatching.size_eq_card, hH_sz]; exact hn
    have hm_pos : 0 < ramseyMatchingNumber r n := by
      rw [← hH_L]
      exact one_le_maxAnyCliqueSize hH_ne
    have hbound : n ≤ C * (ramseyMatchingNumber r n) ^ d := by
      nth_rw 1 [← hH_sz]
      refine size_le_two_pow_mul_factorial_mul_pow hr hm_pos H fun P S hS ↦ ?_
      have := (card_le_maxCliqueSize hS).trans (maxCliqueSize_le_maxAnyCliqueSize H P)
      rwa [hH_L] at this
    have hboundR : (n : ℝ) ≤ (C : ℝ) * ((ramseyMatchingNumber r n : ℝ) ^ d) := by
      exact_mod_cast hbound
    have hrpow : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤
        ((C : ℝ) * ((ramseyMatchingNumber r n : ℝ) ^ d)) ^ ((1 : ℝ) / (d : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) hboundR hexp_nonneg
    have hmR_nonneg : 0 ≤ (ramseyMatchingNumber r n : ℝ) := Nat.cast_nonneg _
    rw [Real.mul_rpow hCR_pos.le (pow_nonneg hmR_nonneg d), ← Real.rpow_natCast _ d,
      ← Real.rpow_mul hmR_nonneg, mul_one_div_cancel hdR_pos.ne', Real.rpow_one] at hrpow
    have hmul := mul_le_mul_of_nonneg_left hrpow
      (Real.rpow_nonneg hCR_pos.le (-(1 : ℝ) / (d : ℝ)))
    have hC_inv : (C : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * (C : ℝ) ^ ((1 : ℝ) / (d : ℝ)) = 1 := by
      rw [← Real.rpow_add hCR_pos]
      have : -(1 : ℝ) / (d : ℝ) + (1 : ℝ) / (d : ℝ) = 0 := by ring
      rw [this, Real.rpow_zero]
    calc (C : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        ≤ (C : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) *
            ((C : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (ramseyMatchingNumber r n : ℝ)) := hmul
      _ = ((C : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * (C : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
            (ramseyMatchingNumber r n : ℝ) := by ring
      _ = (ramseyMatchingNumber r n : ℝ) := by rw [hC_inv, one_mul]

/-- Strict half-root lower bound on `ramseyMatchingNumber r n`: for `0 < r` and `0 < n`,
`(1 / 2) * n ^ (1 / (2^r - 1)) < ramseyMatchingNumber r n`. -/
theorem ramseyMatchingNumber_gt_half_rpow {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ)) <
      (ramseyMatchingNumber r n : ℝ) := by
  set d : ℕ := 2 ^ r - 1
  have hd_pos : 0 < d := by
    have : 2 ≤ 2 ^ r := Nat.pow_le_pow_right (Nat.le_succ 1) hr
    omega
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hexp_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (d : ℝ) := div_nonneg zero_le_one hdR_pos.le
  set C : ℕ := 2 ^ (r - 1) * (r - 1).factorial
  have hC_pos : 0 < C := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos _)
  have hCR_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
  have hC_lt : (C : ℝ) < ((2 ^ d : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (two_pow_mul_factorial_lt_two_pow_two_pow_sub_one hr)
  have hpow_lt : (C : ℝ) ^ ((1 : ℝ) / (d : ℝ)) < ((2 ^ d : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_lt_rpow hCR_pos.le hC_lt (div_pos zero_lt_one hdR_pos)
  have h2d : ((2 ^ d : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) = 2 := by
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel hdR_pos.ne', Real.rpow_one]
  rw [h2d] at hpow_lt
  have hinv_lt : (1 / 2 : ℝ) < (C : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
    have hpos_Cr : 0 < (C : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hCR_pos _
    have hinv_eq : (C : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) = ((C : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ := by
      rw [← Real.rpow_neg hCR_pos.le]
      ring_nf
    rw [hinv_eq, one_div]
    exact inv_strictAnti₀ hpos_Cr hpow_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hinv_lt hn_pos)
    (ramseyMatchingNumber_ge_const_rpow hr n)

/-- Homogeneous-clique existence bound: for `0 < r`, `0 < n`, and any `r`-uniform ordered
matching `H` on `[LinearOrder V]` with `H.size = n`, `H` contains a `P`-clique of size at least
`⌊n ^ (1 / (2^r - 1)) / 2⌋`. -/
theorem floor_half_rpow_le_maxAnyCliqueSize {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    {V : Type*} [LinearOrder V] (H : OrderedMatching r V) (hsz : H.size = n) :
    Nat.floor ((n : ℝ) ^ ((1 : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ)) / 2) ≤ maxAnyCliqueSize H := by
  have hlt : (n : ℝ) ^ ((1 : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ)) / 2 < (maxAnyCliqueSize H : ℝ) := by
    have h1 := ramseyMatchingNumber_gt_half_rpow hr hn
    have h2 : (ramseyMatchingNumber r n : ℝ) ≤ (maxAnyCliqueSize H : ℝ) :=
      Nat.cast_le.mpr (ramseyMatchingNumber_le_maxAnyCliqueSize H hsz)
    linarith
  exact Nat.floor_le_of_le hlt.le

/-- Asymptotic constant convergence:
`(2 ^ (r - 1) * (r - 1)!) ^ (-1 / (2 ^ r - 1)) → 1` as `r → ∞`. -/
theorem tendsto_ramseyConstant_rpow_atTop :
    Filter.Tendsto
      (fun r : ℕ ↦ ((2 ^ (r - 1) * (r - 1).factorial : ℕ) : ℝ) ^
        (-(1 : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ)))
      Filter.atTop (nhds 1) := by
  have hpow3 : ∀ r : ℕ, 10 ≤ r → r ^ 3 ≤ 2 ^ r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hk3 : 3 * k ^ 2 + 3 * k + 1 ≤ k ^ 3 := by
        have hk10 : 10 ≤ k := hk
        have hsq : 10 * k ^ 2 ≤ k ^ 3 := by
          calc 10 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hk10
            _ = k ^ 3 := by ring
        have hlin : 3 * k + 1 ≤ 7 * k ^ 2 := by nlinarith
        nlinarith
      have h1 : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
        calc (k + 1) ^ 3 = k ^ 3 + (3 * k ^ 2 + 3 * k + 1) := by ring
          _ ≤ k ^ 3 + k ^ 3 := Nat.add_le_add_left hk3 _
          _ = 2 * k ^ 3 := by ring
      calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := h1
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm
  have hexp_tendsto :
      Filter.Tendsto (fun r : ℕ ↦ -(((r ^ 2 + r : ℕ) : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
    rw [← neg_zero]
    refine Filter.Tendsto.neg ?_
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨R₀, hR₀⟩ := exists_nat_gt (4 / ε)
    refine ⟨max R₀ 10, fun r hr ↦ ?_⟩
    have hr10 : 10 ≤ r := (le_max_right R₀ 10).trans hr
    have hrR : R₀ ≤ r := (le_max_left R₀ 10).trans hr
    have h2r_ge : r ^ 3 ≤ 2 ^ r := hpow3 r hr10
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_pos : (0 : ℝ) < ((2 ^ r - 1 : ℕ) : ℝ) := by
      have : 2 ≤ 2 ^ r := Nat.pow_le_pow_right (Nat.le_succ 1) (show 1 ≤ r by omega)
      exact Nat.cast_pos.mpr (by omega)
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hnum_le : ((r ^ 2 + r : ℕ) : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by
      push_cast; nlinarith
    have hden_ge : (r : ℝ) ^ 3 / 2 ≤ ((2 ^ r - 1 : ℕ) : ℝ) := by
      have h1 : (r : ℝ) ^ 3 ≤ (2 : ℝ) ^ r := by exact_mod_cast h2r_ge
      have h2_nat : 2 ≤ 2 ^ r := Nat.pow_le_pow_right (Nat.le_succ 1) (show 1 ≤ r by omega)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ r / 2 := by
        have : (2 : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast h2_nat
        linarith
      have h3 : ((2 ^ r - 1 : ℕ) : ℝ) = (2 : ℝ) ^ r - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one]
        push_cast; rfl
      rw [h3]
      linarith
    have hratio_le : ((r ^ 2 + r : ℕ) : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ) ≤ 4 / (r : ℝ) := by
      rw [div_le_div_iff₀ hd_pos hr_pos]
      calc ((r ^ 2 + r : ℕ) : ℝ) * (r : ℝ)
          ≤ (2 * (r : ℝ) ^ 2) * (r : ℝ) := mul_le_mul_of_nonneg_right hnum_le hr_pos.le
        _ = 4 * ((r : ℝ) ^ 3 / 2) := by ring
        _ ≤ 4 * ((2 ^ r - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hden_ge (by norm_num)
    have h4r : 4 / (r : ℝ) < ε := by
      have hlt : 4 / ε < (r : ℝ) := lt_of_lt_of_le hR₀ (Nat.cast_le.mpr hrR)
      exact (div_lt_iff₀ hr_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hlt)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hd_pos.le)]
    exact lt_of_le_of_lt hratio_le h4r
  have hlow_tendsto :
      Filter.Tendsto
        (fun r : ℕ ↦ (2 : ℝ) ^ (-(((r ^ 2 + r : ℕ) : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ))))
        Filter.atTop (nhds 1) := by
    have hcont : Continuous (fun y : ℝ ↦ (2 : ℝ) ^ y) :=
      Continuous.rpow continuous_const continuous_id (fun _ ↦ Or.inl (by norm_num))
    simpa only [Function.comp_def, Real.rpow_zero] using (hcont.tendsto 0).comp hexp_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with r hr
    have hd_pos : 0 < 2 ^ r - 1 := by
      have : 2 ≤ 2 ^ r := Nat.pow_le_pow_right (Nat.le_succ 1) hr
      omega
    have hdR_pos : (0 : ℝ) < ((2 ^ r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hd_pos
    have hC_pos : 0 < 2 ^ (r - 1) * (r - 1).factorial :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos _)
    have hC_le : 2 ^ (r - 1) * (r - 1).factorial ≤ 2 ^ (r ^ 2 + r) := by
      have hfac : (r - 1).factorial ≤ r ^ r := by
        have h1 : (r - 1).factorial ≤ (r - 1) ^ (r - 1) := Nat.factorial_le_pow (r - 1)
        have h2 : (r - 1) ^ (r - 1) ≤ r ^ (r - 1) := Nat.pow_le_pow_left (Nat.sub_le r 1) _
        have h3 : r ^ (r - 1) ≤ r ^ r := Nat.pow_le_pow_right hr (Nat.sub_le r 1)
        exact h1.trans (h2.trans h3)
      have hr_pow : r ^ r ≤ (2 ^ r) ^ r := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le r
      have hr1 : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.sub_le r 1)
      calc 2 ^ (r - 1) * (r - 1).factorial
          ≤ 2 ^ r * (2 ^ r) ^ r := Nat.mul_le_mul hr1 (hfac.trans hr_pow)
        _ = 2 ^ r * 2 ^ (r ^ 2) := by rw [← pow_mul, sq]
        _ = 2 ^ (r ^ 2 + r) := by rw [← pow_add, add_comm]
    have hC_leR : ((2 ^ (r - 1) * (r - 1).factorial : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r ^ 2 + r) := by
      exact_mod_cast hC_le
    have hpow_neg :
        ((2 : ℝ) ^ (r ^ 2 + r)) ^ (-(1 : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ)) ≤
          ((2 ^ (r - 1) * (r - 1).factorial : ℕ) : ℝ) ^ (-(1 : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hC_pos) hC_leR ?_
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hdR_pos.le
    have hleft_eq :
        ((2 : ℝ) ^ (r ^ 2 + r)) ^ (-(1 : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ)) =
          (2 : ℝ) ^ (-(((r ^ 2 + r : ℕ) : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ))) := by
      rw [← Real.rpow_natCast (2 : ℝ) (r ^ 2 + r), ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    exact hleft_eq ▸ hpow_neg
  · filter_upwards [Filter.eventually_ge_atTop 1] with r hr
    have hd_pos : 0 < 2 ^ r - 1 := by
      have : 2 ≤ 2 ^ r := Nat.pow_le_pow_right (Nat.le_succ 1) hr
      omega
    have hdR_pos : (0 : ℝ) < ((2 ^ r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hd_pos
    have hC_ge1 : (1 : ℝ) ≤ ((2 ^ (r - 1) * (r - 1).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos _)
    refine Real.rpow_le_one_of_one_le_of_nonpos hC_ge1 ?_
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hdR_pos.le

/-- Uniform-in-`n` asymptotic lower bound: for every `ε > 0`, there exists `R ≥ 1` such that
for all `r ≥ R` and all `n : ℕ`,
`(1 - ε) * n ^ (1 / (2^r - 1)) ≤ ramseyMatchingNumber r n`. -/
theorem exists_asymptotic_const_ramseyMatchingNumber {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ r ≥ R, ∀ n : ℕ,
      (1 - ε) * (n : ℝ) ^ ((1 : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ)) ≤
        (ramseyMatchingNumber r n : ℝ) := by
  have hev := (Metric.tendsto_atTop.mp tendsto_ramseyConstant_rpow_atTop) ε hε
  obtain ⟨R, hR⟩ := hev
  refine ⟨max R 1, le_max_right R 1, fun r hr n ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_right R 1).trans hr
  have hrR : R ≤ r := (le_max_left R 1).trans hr
  have hdist := hR r hrR
  rw [Real.dist_eq, abs_lt] at hdist
  have hle_const : 1 - ε ≤
      ((2 ^ (r - 1) * (r - 1).factorial : ℕ) : ℝ) ^ (-(1 : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ)) := by
    linarith
  have hn_nonneg : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  exact (mul_le_mul_of_nonneg_right hle_const hn_nonneg).trans
    (ramseyMatchingNumber_ge_const_rpow hr1 n)

/-- Abstract subcollection formulation: for `0 < r`, `0 < n`, and any ordered `r`-uniform
matching `H` of size `n`, there exist an `r`-pattern `P` and a `P`-clique `S ⊆ H.edges` of exact
cardinality `⌊n ^ (1 / (2 ^ r - 1)) / 2⌋`. -/
theorem exists_isPatternClique_card_eq_floor_half_rpow {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    {V : Type*} [LinearOrder V] (H : OrderedMatching r V) (hsz : H.size = n) :
    ∃ P : Pattern r, ∃ S : Finset (Finset V),
      IsPatternClique H P S ∧
      S.card = Nat.floor ((n : ℝ) ^ ((1 : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ)) / 2) :=
  exists_isPatternClique_card_eq_of_le H (floor_half_rpow_le_maxAnyCliqueSize hr hn H hsz)

/-- Asymptotic subcollection formulation: for every `ε > 0`, there exists `R ≥ 1` such that for
all `r ≥ R` and every ordered `r`-uniform matching `H` of size `n`, `H` contains a `P`-clique of
exact cardinality `⌊(1 - ε) * n ^ (1 / (2 ^ r - 1))⌋`. -/
theorem exists_isPatternClique_card_eq_asymptotic_const {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ {r : ℕ}, R ≤ r → ∀ {V : Type*} [LinearOrder V] (H : OrderedMatching r V),
      ∃ P : Pattern r, ∃ S : Finset (Finset V),
        IsPatternClique H P S ∧
        S.card = Nat.floor ((1 - ε) * (H.size : ℝ) ^ ((1 : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ))) := by
  obtain ⟨R, hR1, hR⟩ := exists_asymptotic_const_ramseyMatchingNumber hε
  refine ⟨R, hR1, fun {r} hr {V} _ H ↦ exists_isPatternClique_card_eq_of_le H ?_⟩
  have h1 := hR r hr H.size
  have h2 : (ramseyMatchingNumber r H.size : ℝ) ≤ (maxAnyCliqueSize H : ℝ) :=
    Nat.cast_le.mpr (ramseyMatchingNumber_le_maxAnyCliqueSize H rfl)
  exact Nat.floor_le_of_le (h1.trans h2)

end MainUpperBounds

end Papers.arxiv_2309_04813

