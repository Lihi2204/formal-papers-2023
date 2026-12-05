module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiya Duan, Guangjun Zhu, Yijun Cui, Jiaxin
   Li, "Integral closure and normality of edge ideals of some edge-weighted graphs",
   arXiv:2308.06016v1, https://arxiv.org/abs/2308.06016v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06016.IntegralClosure

import Papers.arxiv_2308_06016.PathDivisibility

/-!
# Normality of Edge Ideals of Cycles with at Most Two Non-Trivially Weighted Edges

This module proves normality of weighted edge ideals `G.edgeIdeal R` for edge-weighted cycle
graphs `G : SimpleGraph.EdgeWeightedGraph (Fin n)` (`3 ≤ n`) over a commutative integral domain
`R` when at most two edges carry non-trivial weight (`≥ 2`):

1. **At most one non-trivial edge** (`G.nonTrivialEdgeSet.Subsingleton`): rotating the cycle so
   that any non-trivially weighted edge sits at `{0, 1}`, every feasible real LP packing beneath an
   exponent vector `a : Fin n →₀ ℕ` of total weight at least `k` rounds to an integer packing via
   `MvPolynomial.exists_pathEdgePack_of_pathSystem` on the complementary path `1 - 2 - ⋯ - 0`.
   This unified argument covers both trivially weighted cycles (`0` non-trivial edges) and cycles
   with `1` non-trivial edge without external references.
2. **Exactly two non-trivial edges** (`G.nonTrivialEdgeSet.ncard = 2`): assuming
   `(G.edgeIdeal R).IsIntegrallyClosedIdeal`, the forbidden-subgraph characterization forces the
   two non-trivial edges to rotate to `{0, 1}` and `{1, 2}` when `n = 3`, or to `{0, 1}` and
   `{2, 3}` when `n ≥ 4`. Direct integer rounding for `n = 3` and path-packing rounding on the
   complementary `(n - 2)`-vertex path `3 - 4 - ⋯ - 0` for `n ≥ 4` then yield
   `(G.edgeIdeal R).IsNormalIdeal`.

## Main declarations

- `EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph_subsingleton_nonTrivialEdgeSet`:
  normality of `G.edgeIdeal R` for any edge-weighted `n`-cycle (`3 ≤ n`) with at most one
  non-trivially weighted edge.
- `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph_triviallyWeighted`:
  normality of `G.edgeIdeal R` for any trivially weighted `n`-cycle (`3 ≤ n`).
- `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph_two_nonTrivial`:
  normality of any integrally closed `G.edgeIdeal R` on an `n`-cycle (`3 ≤ n`) with exactly two
  non-trivially weighted edges.

## Source correspondence

Corresponds to Section 4 of `arXiv:2308.06016` (`main.tex`,
lines 1138–1255):

- `\label{cycle2}`:
  `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph_two_nonTrivial`.
- `\label{cycle3}` (trivially weighted case and case (2), one non-trivial edge):
  `SimpleGraph.EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph_triviallyWeighted`,
  `EdgeWeightedGraph.isNormalIdeal_edgeIdeal_of_cycleGraph_subsingleton_nonTrivialEdgeSet`.

-/

@[expose] public section

namespace Papers.arxiv_2308_06016

namespace SimpleGraph

open _root_.SimpleGraph

namespace EdgeWeightedGraph

/-! ### 1. Cycle edge parametrization, incidence sums, and rotation symmetry -/

section CycleHelpers

private lemma fin_val_one {n : ℕ} (hn : 2 ≤ n) [NeZero n] : (1 : Fin n).val = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_val_two {n : ℕ} (hn : 3 ≤ n) [NeZero n] : (2 : Fin n).val = 2 := by
  change 2 % n = 2
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_val_three {n : ℕ} (hn : 4 ≤ n) [NeZero n] : (3 : Fin n).val = 3 := by
  change 3 % n = 3
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_one_ne_zero (m : ℕ) : (1 : Fin (m + 3)) ≠ 0 := by
  intro h
  have hv : (1 : Fin (m + 3)).val = (0 : Fin (m + 3)).val := congrArg Fin.val h
  rw [fin_val_one (by omega), Fin.val_zero] at hv
  omega

private lemma fin_two_ne_zero (m : ℕ) : (2 : Fin (m + 3)) ≠ 0 := by
  intro h
  have hv : (2 : Fin (m + 3)).val = (0 : Fin (m + 3)).val := congrArg Fin.val h
  rw [fin_val_two (by omega), Fin.val_zero] at hv
  omega

private lemma fin_sub_one_val_of_pos {n : ℕ} (hn : 2 ≤ n) [NeZero n] (v : Fin n) (hv : 0 < v.1) :
    (v - 1 : Fin n).val = v.1 - 1 := by
  have h1 : (1 : Fin n).val = 1 := fin_val_one hn
  rw [Fin.sub_val_of_le (by rw [Fin.le_iff_val_le_val, h1]; omega), h1]

private lemma fin_zero_sub_one {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    ((0 : Fin n) - 1 : Fin n) = ⟨n - 1, by omega⟩ := by
  apply Fin.ext
  have h1 : (1 : Fin n).val = 1 := fin_val_one hn
  rw [Fin.coe_sub_iff_lt.mpr (by rw [Fin.lt_def, Fin.val_zero, h1]; omega),
    Fin.val_zero, h1, Nat.add_zero]

private lemma fin_ne_zero_and_two {m : ℕ} {i : Fin (m + 4)} (hi0 : i.1 ≠ 0) (hi2 : i.1 ≠ 2) :
    i ≠ 0 ∧ i ≠ 2 := by
  refine ⟨fun h ↦ hi0 (congrArg Fin.val h), fun h ↦ ?_⟩
  have hv := congrArg Fin.val h
  rw [fin_val_two (by omega)] at hv
  exact hi2 hv

private lemma fin_sub_two_one (m : ℕ) : ((2 : Fin (m + 4)) - 1) = 1 := by
  apply Fin.ext
  rw [fin_sub_one_val_of_pos (by omega) 2 (by rw [fin_val_two (by omega)]; omega),
    fin_val_two (by omega), fin_val_one (by omega)]

private lemma fin_sub_three_two (m : ℕ) : ((3 : Fin (m + 4)) - 1) = 2 := by
  apply Fin.ext
  rw [fin_sub_one_val_of_pos (by omega) 3 (by rw [fin_val_three (by omega)]; omega),
    fin_val_three (by omega), fin_val_two (by omega)]

private lemma cycleGraph_adj_succ (m : ℕ) (i : Fin (m + 3)) :
    (cycleGraph (m + 3)).Adj i (i + 1) := by
  rw [cycleGraph_adj]
  right
  abel

private noncomputable def cycleEdgeEquiv {m : ℕ} {G : EdgeWeightedGraph (Fin (m + 3))}
    (hG : G.graph = cycleGraph (m + 3)) : Fin (m + 3) ≃ G.graph.edgeSet :=
  Equiv.ofBijective
    (fun i ↦ ⟨s(i, i + 1), by rw [hG]; exact cycleGraph_adj_succ m i⟩)
    ⟨fun i j h ↦ by
      have hs : s(i, i + 1) = s(j, j + 1) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, _⟩ | ⟨hij, hji⟩
      · rfl
      · exfalso
        have h2 : (2 : Fin (m + 3)) = 0 := by
          have hjj : (j + 1) + 1 = j := by rw [← hij, hji]
          have h11 : (2 : Fin (m + 3)) = (1 : Fin (m + 3)) + 1 := by
            apply Fin.ext
            rw [fin_val_two (by omega), Fin.val_add, fin_val_one (by omega),
              Nat.mod_eq_of_lt (by omega)]
          calc
            (2 : Fin (m + 3)) = (1 : Fin (m + 3)) + 1 := h11
            _ = ((j + 1) + 1) - j := by abel
            _ = j - j := by rw [hjj]
            _ = 0 := sub_self j
        exact fin_two_ne_zero m h2,
     fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : (cycleGraph (m + 3)).Adj u v := hG ▸ he
        rw [cycleGraph_adj] at hadj
        rcases hadj with huv | hvu
        · refine ⟨v, Subtype.ext ?_⟩
          change s(v, v + 1) = s(u, v)
          have hu : u = v + 1 := by
            calc
              u = v + (u - v) := by abel
              _ = v + 1 := by rw [huv]
          rw [hu, Sym2.eq_swap]
        · refine ⟨u, Subtype.ext ?_⟩
          change s(u, u + 1) = s(u, v)
          have hv : v = u + 1 := by
            calc
              v = u + (v - u) := by abel
              _ = u + 1 := by rw [hvu]
          rw [hv]⟩

private lemma cycleEdgeEquiv_val {m : ℕ} {G : EdgeWeightedGraph (Fin (m + 3))}
    (hG : G.graph = cycleGraph (m + 3)) (i : Fin (m + 3)) :
    (cycleEdgeEquiv hG i).1 = s(i, i + 1) := rfl

private lemma sum_edgeExponent_mul_cycle {M : Type*} [Semiring M] {m : ℕ}
    {G : EdgeWeightedGraph (Fin (m + 3))} (hG : G.graph = cycleGraph (m + 3))
    (f : Fin (m + 3) → M) (v : Fin (m + 3)) :
    ∑ i : Fin (m + 3), (G.edgeExponent (cycleEdgeEquiv hG i) v : M) * f i =
      ((G.weight (cycleEdgeEquiv hG (v - 1)) : ℕ) : M) * f (v - 1) +
        ((G.weight (cycleEdgeEquiv hG v) : ℕ) : M) * f v := by
  let φ := cycleEdgeEquiv hG
  have hne : v - 1 ≠ v := by
    intro h
    have h1 : (1 : Fin (m + 3)) = 0 := by
      calc
        (1 : Fin (m + 3)) = v - (v - 1) := by abel
        _ = v - v := by rw [h]
        _ = 0 := sub_self v
    exact fin_one_ne_zero m h1
  have hsub :
      ∑ i : Fin (m + 3), (G.edgeExponent (φ i) v : M) * f i =
        ∑ i ∈ ({v - 1, v} : Finset (Fin (m + 3))), (G.edgeExponent (φ i) v : M) * f i := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hnot : v ∉ (φ i).1 := by
      rw [cycleEdgeEquiv_val, Sym2.mem_iff]
      rintro (rfl | rfl)
      · exact hi.2 rfl
      · exact hi.1 (by abel)
    rw [G.edgeExponent_apply_of_notMem hnot, Nat.cast_zero, zero_mul]
  rw [hsub, Finset.sum_pair hne]
  have hv1 : v ∈ (φ (v - 1)).1 := by
    rw [cycleEdgeEquiv_val, Sym2.mem_iff]
    right
    abel
  have hv2 : v ∈ (φ v).1 := by
    rw [cycleEdgeEquiv_val, Sym2.mem_iff]
    left
    rfl
  rw [G.edgeExponent_apply_of_mem hv1, G.edgeExponent_apply_of_mem hv2]

private lemma isNormalIdeal_edgeIdeal_of_cycleGraph_lp {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} {G : EdgeWeightedGraph (Fin (m + 3))} (hG : G.graph = cycleGraph (m + 3))
    (hlp : ∀ (k : ℕ) (a : Fin (m + 3) →₀ ℕ) (y : Fin (m + 3) → ℝ),
      (∀ i, 0 ≤ y i) →
      (∀ v : Fin (m + 3),
        ((G.weight (cycleEdgeEquiv hG (v - 1)) : ℕ) : ℝ) * y (v - 1) +
          ((G.weight (cycleEdgeEquiv hG v) : ℕ) : ℝ) * y v ≤ (a v : ℝ)) →
      (k : ℝ) ≤ ∑ i : Fin (m + 3), y i →
      ∃ z : Fin (m + 3) → ℕ,
        (∀ v : Fin (m + 3),
          (G.weight (cycleEdgeEquiv hG (v - 1)) : ℕ) * z (v - 1) +
            (G.weight (cycleEdgeEquiv hG v) : ℕ) * z v ≤ a v) ∧
        k ≤ ∑ i : Fin (m + 3), z i) :
    (G.edgeIdeal R).IsNormalIdeal := by
  classical
  have := Fintype.ofFinite G.graph.edgeSet
  let φ := cycleEdgeEquiv hG
  rw [Ideal.isNormalIdeal_iff]
  intro k _
  rw [G.isIntegrallyClosedIdeal_edgeIdeal_pow_iff_forall_monomial k]
  intro a ha
  rw [G.monomial_mem_integralClosureIdeal_edgeIdeal_pow_iff k a] at ha
  obtain ⟨y, hy0, hyle, hysum⟩ := ha
  rw [G.monomial_mem_edgeIdeal_pow_iff k a]
  let yC : Fin (m + 3) → ℝ := fun i ↦ y (φ i)
  have hyC_le : ∀ v : Fin (m + 3),
      ((G.weight (φ (v - 1)) : ℕ) : ℝ) * yC (v - 1) +
        ((G.weight (φ v) : ℕ) : ℝ) * yC v ≤ (a v : ℝ) := by
    intro v
    have hv := hyle v
    rw [← Fintype.sum_equiv φ (fun i ↦ (G.edgeExponent (φ i) v : ℝ) * yC i)
      (fun e ↦ (G.edgeExponent e v : ℝ) * y e) (fun _ ↦ rfl)] at hv
    rwa [sum_edgeExponent_mul_cycle hG yC v] at hv
  have hyC_sum : (k : ℝ) ≤ ∑ i : Fin (m + 3), yC i := by
    rwa [Fintype.sum_equiv φ yC y (fun _ ↦ rfl)]
  obtain ⟨zC, hzC_le, hzC_sum⟩ := hlp k a yC (fun i ↦ hy0 (φ i)) hyC_le hyC_sum
  refine ⟨fun e ↦ zC (φ.symm e), fun v ↦ ?_, ?_⟩
  · have hsum :
        ∑ e : G.graph.edgeSet, G.edgeExponent e v * zC (φ.symm e) =
          ∑ i : Fin (m + 3), G.edgeExponent (φ i) v * zC i :=
      (Fintype.sum_equiv φ (fun i ↦ G.edgeExponent (φ i) v * zC i)
        (fun e ↦ G.edgeExponent e v * zC (φ.symm e)) fun i ↦ by simp).symm
    rw [hsum]
    have hmul := sum_edgeExponent_mul_cycle (M := ℕ) hG zC v
    simp only [Nat.cast_id] at hmul
    rw [hmul]
    exact hzC_le v
  · have hsum : ∑ e : G.graph.edgeSet, zC (φ.symm e) = ∑ i : Fin (m + 3), zC i :=
      (Fintype.sum_equiv φ zC (fun e ↦ zC (φ.symm e)) fun i ↦ by simp).symm
    rw [hsum]
    exact hzC_sum

private lemma cycleGraph_adj_add_right {m : ℕ} (c u v : Fin (m + 3)) :
    (cycleGraph (m + 3)).Adj (u + c) (v + c) ↔ (cycleGraph (m + 3)).Adj u v := by
  rw [cycleGraph_adj, cycleGraph_adj]
  have h1 : (u + c) - (v + c) = u - v := by abel
  have h2 : (v + c) - (u + c) = v - u := by abel
  rw [h1, h2]

private def rotateCycleGraph {m : ℕ} (G : EdgeWeightedGraph (Fin (m + 3)))
    (hG : G.graph = cycleGraph (m + 3)) (c : Fin (m + 3)) : EdgeWeightedGraph (Fin (m + 3)) where
  graph := cycleGraph (m + 3)
  weight e := G.weight ⟨e.1.map (· + c), by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [hG]
      exact (cycleGraph_adj_add_right c u v).mpr he⟩

private def rotateCycleGraphIso {m : ℕ} (G : EdgeWeightedGraph (Fin (m + 3)))
    (hG : G.graph = cycleGraph (m + 3)) (c : Fin (m + 3)) :
    (rotateCycleGraph G hG c).Iso G where
  toRelIso :=
    { toEquiv := Equiv.addRight c
      map_rel_iff' := fun {u v} ↦ by
        change G.graph.Adj (u + c) (v + c) ↔ (cycleGraph (m + 3)).Adj u v
        rw [hG, cycleGraph_adj_add_right] }
  weight_eq := fun {_ _} _ ↦ rfl

private lemma rotateCycleGraph_weight {m : ℕ} (G : EdgeWeightedGraph (Fin (m + 3)))
    (hG : G.graph = cycleGraph (m + 3)) (c i : Fin (m + 3)) :
    (rotateCycleGraph G hG c).weight (cycleEdgeEquiv rfl i) =
      G.weight (cycleEdgeEquiv hG (i + c)) := by
  refine congrArg G.weight (Subtype.ext ?_)
  change s(i + c, (i + 1) + c) = s(i + c, (i + c) + 1)
  have h : (i + 1) + c = (i + c) + 1 := by abel
  rw [h]

private lemma mem_nonTrivialEdgeSet_pair_iff {m : ℕ} {G : EdgeWeightedGraph (Fin (m + 3))}
    (hG : G.graph = cycleGraph (m + 3)) {e₁ e₂ : G.graph.edgeSet}
    (hset : G.nonTrivialEdgeSet = {e₁, e₂}) (i : Fin (m + 3)) :
    cycleEdgeEquiv hG i ∈ G.nonTrivialEdgeSet ↔
      i = (cycleEdgeEquiv hG).symm e₁ ∨ i = (cycleEdgeEquiv hG).symm e₂ := by
  let φ := cycleEdgeEquiv hG
  rw [hset, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (φ.injective (h.trans (φ.apply_symm_apply e₁).symm))
    · exact Or.inr (φ.injective (h.trans (φ.apply_symm_apply e₂).symm))
  · rintro (rfl | rfl)
    · exact Or.inl (φ.apply_symm_apply e₁)
    · exact Or.inr (φ.apply_symm_apply e₂)

end CycleHelpers

/-! ### 2. LP rounding and normality for cycles with at most one non-trivial edge -/

section AtMostOneNonTrivial

private lemma cycle_lp_rounding_atMostOne {m : ℕ} {w : Fin (m + 3) → ℕ}
    (hw : ∀ i : Fin (m + 3), i ≠ 0 → w i = 1)
    {a : Fin (m + 3) →₀ ℕ} {k : ℕ} {y : Fin (m + 3) → ℝ}
    (hy0 : ∀ i, 0 ≤ y i)
    (hyle : ∀ v : Fin (m + 3),
      (w (v - 1) : ℝ) * y (v - 1) + (w v : ℝ) * y v ≤ (a v : ℝ))
    (hysum : (k : ℝ) ≤ ∑ i : Fin (m + 3), y i) :
    ∃ z : Fin (m + 3) → ℕ,
      (∀ v : Fin (m + 3), w (v - 1) * z (v - 1) + w v * z v ≤ a v) ∧
      k ≤ ∑ i : Fin (m + 3), z i := by
  let yPath : Fin (m + 2) → ℝ := fun j ↦ y j.succ
  let h : ℕ := ⌈∑ j : Fin (m + 2), yPath j⌉₊
  let d : ℕ := k - h
  have hsum_split : ∑ i : Fin (m + 3), y i = y 0 + ∑ j : Fin (m + 2), yPath j :=
    Fin.sum_univ_succ y
  have hd_le_y0 : (d : ℝ) ≤ y 0 := by
    by_cases hkh : k ≤ h
    · have hd0 : d = 0 := Nat.sub_eq_zero_of_le hkh
      rw [hd0, Nat.cast_zero]
      exact hy0 0
    · have hceil : ∑ j : Fin (m + 2), yPath j ≤ (h : ℝ) := Nat.le_ceil _
      rw [Nat.cast_sub (by omega : h ≤ k)]
      linarith
  have hw_last : w ⟨m + 2, by omega⟩ = 1 :=
    hw ⟨m + 2, by omega⟩ (by intro h0; simp [Fin.ext_iff] at h0)
  have hw_one : w 1 = 1 := hw 1 (fin_one_ne_zero m)
  have h1eq : (⟨0, by omega⟩ : Fin (m + 2)).succ = (1 : Fin (m + 3)) :=
    Fin.ext (by rw [Fin.val_succ, fin_val_one (n := m + 3) (by omega)])
  have h0_ineq : y ⟨m + 2, by omega⟩ + (w 0 : ℝ) * y 0 ≤ (a 0 : ℝ) := by
    have h0 := hyle 0
    have hsub : ((0 : Fin (m + 3)) - 1) = ⟨m + 2, by omega⟩ := fin_zero_sub_one (by omega)
    rw [hsub, hw_last, Nat.cast_one, one_mul] at h0
    exact h0
  have h1_ineq : (w 0 : ℝ) * y 0 + y 1 ≤ (a 1 : ℝ) := by
    have h1 := hyle 1
    rw [sub_self, hw_one, Nat.cast_one, one_mul] at h1
    exact h1
  have hmul_d : (w 0 : ℝ) * (d : ℝ) ≤ (w 0 : ℝ) * y 0 :=
    mul_le_mul_of_nonneg_left hd_le_y0 (Nat.cast_nonneg _)
  have hwd_le_a0 : w 0 * d ≤ a 0 := by
    have hyn : 0 ≤ y ⟨m + 2, by omega⟩ := hy0 _
    exact_mod_cast (show ((w 0 * d : ℕ) : ℝ) ≤ (a 0 : ℝ) by push_cast; linarith)
  have hwd_le_a1 : w 0 * d ≤ a 1 := by
    have hy1 : 0 ≤ y 1 := hy0 1
    exact_mod_cast (show ((w 0 * d : ℕ) : ℝ) ≤ (a 1 : ℝ) by push_cast; linarith)
  let aPath : Fin (m + 3) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun j ↦
      if hj0 : j.1 = 0 then a 1 - w 0 * d
      else if hjlast : j.1 = m + 2 then a 0 - w 0 * d
      else a ⟨j.1 + 1, by omega⟩
  have haPath : ∀ j : Fin (m + 3),
      aPath j =
        if hj0 : j.1 = 0 then a 1 - w 0 * d
        else if hjlast : j.1 = m + 2 then a 0 - w 0 * d
        else a ⟨j.1 + 1, by omega⟩ := fun _ ↦ rfl
  have hy_first : yPath ⟨0, by omega⟩ ≤ (aPath ⟨0, by omega⟩ : ℝ) := by
    rw [haPath]
    simp only [yPath, ↓reduceDIte, Nat.cast_sub hwd_le_a1, Nat.cast_mul, h1eq]
    linarith
  have hy_mid : ∀ i : Fin (m + 1),
      yPath ⟨i.1, by omega⟩ + yPath ⟨i.1 + 1, by omega⟩ ≤ (aPath ⟨i.1 + 1, by omega⟩ : ℝ) := by
    intro i
    rw [haPath]
    simp only [yPath, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      show i.1 + 1 ≠ m + 2 by omega]
    let v : Fin (m + 3) := ⟨i.1 + 2, by omega⟩
    have hv := hyle v
    have hv_sub : v - 1 = ⟨i.1 + 1, by omega⟩ :=
      Fin.ext (fin_sub_one_val_of_pos (by omega) v (by dsimp [v]; omega))
    have hw1 : w (v - 1) = 1 :=
      hw (v - 1) (by rw [hv_sub]; intro h0; have := congrArg Fin.val h0; dsimp at this; omega)
    have hw2 : w v = 1 :=
      hw v (by intro h0; have := congrArg Fin.val h0; dsimp [v] at this; omega)
    rw [hw1, hw2, Nat.cast_one, one_mul, one_mul, hv_sub] at hv
    exact hv
  have hy_last : yPath ⟨m + 1, by omega⟩ ≤ (aPath ⟨m + 2, by omega⟩ : ℝ) := by
    rw [haPath]
    simp only [yPath, show m + 2 ≠ 0 by omega, ↓reduceDIte, Nat.cast_sub hwd_le_a0, Nat.cast_mul]
    have hlast_eq : (⟨m + 1, by omega⟩ : Fin (m + 2)).succ = ⟨m + 2, by omega⟩ := rfl
    rw [hlast_eq]
    linarith
  obtain ⟨c, hc_pack, hc_sum⟩ :=
    MvPolynomial.exists_pathEdgePack_of_pathSystem (n := m + 3) (by omega) (y := yPath)
      (fun j ↦ hy0 j.succ) hy_first hy_mid hy_last
  rw [MvPolynomial.isPathEdgePack_iff] at hc_pack
  let z : Fin (m + 3) → ℕ := Fin.cases d c
  refine ⟨z, fun v ↦ ?_, ?_⟩
  · by_cases hv0 : v.1 = 0
    · have hveq : v = 0 := Fin.ext hv0
      subst hveq
      have hsub : ((0 : Fin (m + 3)) - 1) = (⟨m + 1, by omega⟩ : Fin (m + 2)).succ := by
        rw [fin_zero_sub_one (by omega)]
        rfl
      have hlast := hc_pack ⟨m + 2, by omega⟩
      rw [haPath] at hlast
      simp only [show 0 < m + 2 by omega, ↓reduceDIte, show ¬ m + 2 + 1 < m + 3 by omega,
        add_zero, show m + 2 ≠ 0 by omega] at hlast
      have hw' : w (⟨m + 1, by omega⟩ : Fin (m + 2)).succ = 1 := hw_last
      rw [hsub, hw', one_mul]
      simp only [z, Fin.cases_succ, Fin.cases_zero]
      have hidx : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ := rfl
      rw [hidx] at hlast
      omega
    · by_cases hv1 : v.1 = 1
      · have hveq : v = 1 := Fin.ext (by rw [hv1, fin_val_one (by omega)])
        subst hveq
        have hfirst := hc_pack ⟨0, by omega⟩
        rw [haPath] at hfirst
        simp only [lt_self_iff_false, ↓reduceDIte, zero_add,
          show 0 + 1 < m + 3 by omega] at hfirst
        rw [sub_self, hw_one, one_mul]
        have hz0 : z 0 = d := rfl
        have hz1 : z 1 = c ⟨0, by omega⟩ := by rw [← h1eq]; rfl
        rw [hz0, hz1]
        omega
      · have hv_sub : v - 1 = (⟨v.1 - 2, by omega⟩ : Fin (m + 2)).succ := by
          apply Fin.ext
          rw [fin_sub_one_val_of_pos (by omega) v (by omega), Fin.val_succ]
          dsimp
          omega
        have hv_succ : v = (⟨v.1 - 1, by omega⟩ : Fin (m + 2)).succ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        have hw1 : w (v - 1) = 1 := hw (v - 1) (by rw [hv_sub]; exact Fin.succ_ne_zero _)
        have hw2 : w v = 1 := hw v (by rw [hv_succ]; exact Fin.succ_ne_zero _)
        have hz_sub : z (v - 1) = c ⟨v.1 - 2, by omega⟩ := by rw [hv_sub]; rfl
        have hz_v : z v = c ⟨v.1 - 1, by omega⟩ := by
          simpa only [z, Fin.cases_succ] using congrArg z hv_succ
        rw [hw1, hw2, one_mul, one_mul, hz_sub, hz_v]
        have hmid := hc_pack ⟨v.1 - 1, by omega⟩
        rw [haPath] at hmid
        simp only [show 0 < v.1 - 1 by omega, ↓reduceDIte, show v.1 - 1 + 1 < m + 3 by omega,
          show v.1 - 1 ≠ 0 by omega, show v.1 - 1 ≠ m + 2 by omega] at hmid
        have hidx1 : (⟨v.1 - 1 - 1, by omega⟩ : Fin (m + 2)) = ⟨v.1 - 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hidx2 : (⟨v.1 - 1 + 1, by omega⟩ : Fin (m + 3)) = v :=
          Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2] at hmid
        exact hmid
  · rw [Fin.sum_univ_succ]
    simp only [z, Fin.cases_zero, Fin.cases_succ]
    have hce : h ≤ ∑ j : Fin (m + 2), c j := hc_sum
    omega

/-- Over a commutative integral domain `R`, if `G : EdgeWeightedGraph (Fin n)` (`3 ≤ n`) is an
edge-weighted cycle graph with at most one edge of weight at least `2`, then its weighted edge
ideal `G.edgeIdeal R` is normal. -/
theorem isNormalIdeal_edgeIdeal_of_cycleGraph_subsingleton_nonTrivialEdgeSet
    {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 3 ≤ n)
    {G : EdgeWeightedGraph (Fin n)} (hG : G.graph = cycleGraph n)
    (hsub : G.nonTrivialEdgeSet.Subsingleton) :
    (G.edgeIdeal R).IsNormalIdeal := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let φ := cycleEdgeEquiv hG
  by_cases hempty : G.nonTrivialEdgeSet = ∅
  · refine isNormalIdeal_edgeIdeal_of_cycleGraph_lp hG fun k a y hy0 hyle hysum ↦ ?_
    refine cycle_lp_rounding_atMostOne (w := fun i ↦ (G.weight (φ i) : ℕ)) (fun i _ ↦ ?_)
      hy0 hyle hysum
    have hnot : φ i ∉ G.nonTrivialEdgeSet := by rw [hempty]; exact Set.notMem_empty _
    rw [mem_nonTrivialEdgeSet_iff] at hnot
    have hpos := (G.weight (φ i)).pos
    omega
  · obtain ⟨e₀, he₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    let c : Fin (m + 3) := φ.symm e₀
    let H := rotateCycleGraph G hG c
    rw [← (rotateCycleGraphIso G hG c).isNormalIdeal_iff R]
    refine isNormalIdeal_edgeIdeal_of_cycleGraph_lp (G := H) rfl fun k a y hy0 hyle hysum ↦ ?_
    refine cycle_lp_rounding_atMostOne (w := fun i ↦ (H.weight (cycleEdgeEquiv rfl i) : ℕ))
      (fun i hi ↦ ?_) hy0 hyle hysum
    rw [rotateCycleGraph_weight]
    have hne : φ (i + c) ≠ e₀ := by
      intro heq
      have : i + c = c := φ.injective (heq.trans (φ.apply_symm_apply e₀).symm)
      exact hi (add_right_cancel (this.trans (zero_add c).symm))
    have hnot : φ (i + c) ∉ G.nonTrivialEdgeSet := fun hmem ↦ hne (hsub hmem he₀)
    rw [mem_nonTrivialEdgeSet_iff] at hnot
    have hpos := (G.weight (φ (i + c))).pos
    change ¬ 2 ≤ (G.weight (cycleEdgeEquiv hG (i + c)) : ℕ) at hnot
    change 0 < (G.weight (cycleEdgeEquiv hG (i + c)) : ℕ) at hpos
    omega

/-- Over a commutative integral domain `R`, if `G : EdgeWeightedGraph (Fin n)` (`3 ≤ n`) is a
trivially weighted cycle graph, then its weighted edge ideal `G.edgeIdeal R` is normal. -/
theorem isNormalIdeal_edgeIdeal_of_cycleGraph_triviallyWeighted
    {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 3 ≤ n)
    {G : EdgeWeightedGraph (Fin n)} (hG : G.graph = cycleGraph n)
    (htriv : G.IsTriviallyWeighted) :
    (G.edgeIdeal R).IsNormalIdeal := by
  refine isNormalIdeal_edgeIdeal_of_cycleGraph_subsingleton_nonTrivialEdgeSet hn hG ?_
  intro e₁ he₁ _ _
  rw [mem_nonTrivialEdgeSet_iff] at he₁
  have hw : (G.weight e₁ : ℕ) = 1 := congrArg PNat.val (htriv e₁)
  omega

end AtMostOneNonTrivial

/-! ### 3. LP rounding and normality for cycles with exactly two non-trivial edges -/

section TwoNonTrivial

private lemma exists_rot_fin3 {i₁ i₂ : Fin 3} (hne : i₁ ≠ i₂) :
    ∃ c : Fin 3, (c = i₁ ∧ c + 1 = i₂) ∨ (c = i₂ ∧ c + 1 = i₁) := by
  fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl hne | decide

private lemma fin3_add_two_ne {c i₁ i₂ : Fin 3}
    (hc : (c = i₁ ∧ c + 1 = i₂) ∨ (c = i₂ ∧ c + 1 = i₁)) :
    2 + c ≠ i₁ ∧ 2 + c ≠ i₂ := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases c <;> decide

private lemma cycle3_lp_rounding_two {w : Fin 3 → ℕ} (hw0 : 2 ≤ w 0) (hw1 : 2 ≤ w 1)
    (hw2 : w 2 = 1) {a : Fin 3 →₀ ℕ} {k : ℕ} {y : Fin 3 → ℝ}
    (hy0 : ∀ i, 0 ≤ y i)
    (hyle : ∀ v : Fin 3, (w (v - 1) : ℝ) * y (v - 1) + (w v : ℝ) * y v ≤ (a v : ℝ))
    (hysum : (k : ℝ) ≤ ∑ i : Fin 3, y i) :
    ∃ z : Fin 3 → ℕ,
      (∀ v : Fin 3, w (v - 1) * z (v - 1) + w v * z v ≤ a v) ∧
      k ≤ ∑ i : Fin 3, z i := by
  have hsum : (k : ℝ) ≤ y 0 + y 1 + y 2 := by
    simpa [Fin.sum_univ_three, add_assoc] using hysum
  have hneg1 : (-1 : Fin 3) = 2 := by decide
  have ha0_ineq : y 2 + (w 0 : ℝ) * y 0 ≤ (a 0 : ℝ) := by
    have h := hyle 0
    have hsub : ((0 : Fin 3) - 1) = 2 := by decide
    rw [hsub, hw2, Nat.cast_one, one_mul] at h
    exact h
  have ha1_ineq : (w 0 : ℝ) * y 0 + (w 1 : ℝ) * y 1 ≤ (a 1 : ℝ) := by
    have h := hyle 1
    have hsub : ((1 : Fin 3) - 1) = 0 := by decide
    rwa [hsub] at h
  have ha2_ineq : (w 1 : ℝ) * y 1 + y 2 ≤ (a 2 : ℝ) := by
    have h := hyle 2
    have hsub : ((2 : Fin 3) - 1) = 1 := by decide
    rw [hsub, hw2, Nat.cast_one, one_mul] at h
    exact h
  have hy_0 : 0 ≤ y 0 := hy0 0
  have hy_1 : 0 ≤ y 1 := hy0 1
  have hy_2 : 0 ≤ y 2 := hy0 2
  have hw0R : (2 : ℝ) ≤ (w 0 : ℝ) := by exact_mod_cast hw0
  have hw1R : (2 : ℝ) ≤ (w 1 : ℝ) := by exact_mod_cast hw1
  by_cases ha2 : a 2 < k
  · let r : ℕ := k - a 2
    have hr_cast : (r : ℝ) = (k : ℝ) - (a 2 : ℝ) := Nat.cast_sub (le_of_lt ha2)
    have hr_le_y0 : (r : ℝ) ≤ y 0 := by
      have : 2 * y 1 ≤ (w 1 : ℝ) * y 1 := mul_le_mul_of_nonneg_right hw1R hy_1
      linarith
    have h1_bound : w 0 * r ≤ a 1 := by
      have hmul : (w 0 : ℝ) * (r : ℝ) ≤ (w 0 : ℝ) * y 0 :=
        mul_le_mul_of_nonneg_left hr_le_y0 (Nat.cast_nonneg _)
      have hwy1 : 0 ≤ (w 1 : ℝ) * y 1 := mul_nonneg (Nat.cast_nonneg _) hy_1
      exact_mod_cast (show ((w 0 * r : ℕ) : ℝ) ≤ (a 1 : ℝ) by push_cast; linarith)
    have h0_bound : w 0 * r + a 2 ≤ a 0 := by
      have hstep : 2 * (y 0 - (r : ℝ)) ≤ (w 0 : ℝ) * (y 0 - (r : ℝ)) :=
        mul_le_mul_of_nonneg_right hw0R (by linarith)
      have hstep1 : 2 * y 1 ≤ (w 1 : ℝ) * y 1 := mul_le_mul_of_nonneg_right hw1R hy_1
      exact_mod_cast (show ((w 0 * r + a 2 : ℕ) : ℝ) ≤ (a 0 : ℝ) by push_cast; linarith)
    refine ⟨fun i ↦ match i.1 with | 0 => r | 1 => 0 | _ => a 2, fun v ↦ ?_, ?_⟩
    · fin_cases v <;> simp [hneg1, hw2] <;> omega
    · rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      omega
  · by_cases ha0 : a 0 < k
    · let r : ℕ := k - a 0
      have hr_cast : (r : ℝ) = (k : ℝ) - (a 0 : ℝ) := Nat.cast_sub (le_of_lt ha0)
      have hr_le_y1 : (r : ℝ) ≤ y 1 := by
        have : 2 * y 0 ≤ (w 0 : ℝ) * y 0 := mul_le_mul_of_nonneg_right hw0R hy_0
        linarith
      have h1_bound : w 1 * r ≤ a 1 := by
        have hmul : (w 1 : ℝ) * (r : ℝ) ≤ (w 1 : ℝ) * y 1 :=
          mul_le_mul_of_nonneg_left hr_le_y1 (Nat.cast_nonneg _)
        have hwy0 : 0 ≤ (w 0 : ℝ) * y 0 := mul_nonneg (Nat.cast_nonneg _) hy_0
        exact_mod_cast (show ((w 1 * r : ℕ) : ℝ) ≤ (a 1 : ℝ) by push_cast; linarith)
      have h2_bound : w 1 * r + a 0 ≤ a 2 := by
        have hstep : 2 * (y 1 - (r : ℝ)) ≤ (w 1 : ℝ) * (y 1 - (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hw1R (by linarith)
        have hstep0 : 2 * y 0 ≤ (w 0 : ℝ) * y 0 := mul_le_mul_of_nonneg_right hw0R hy_0
        exact_mod_cast (show ((w 1 * r + a 0 : ℕ) : ℝ) ≤ (a 2 : ℝ) by push_cast; linarith)
      refine ⟨fun i ↦ match i.1 with | 0 => 0 | 1 => r | _ => a 0, fun v ↦ ?_, ?_⟩
      · fin_cases v <;> simp [hneg1, hw2] <;> omega
      · rw [Fin.sum_univ_three]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
        omega
    · refine ⟨fun i ↦ match i.1 with | 0 => 0 | 1 => 0 | _ => k, fun v ↦ ?_, ?_⟩
      · fin_cases v <;> simp [hneg1, hw2] <;> omega
      · rw [Fin.sum_univ_three]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
        omega

private lemma cycle4_weight_one_of_val {m : ℕ} {w : Fin (m + 4) → ℕ}
    (hw : ∀ i : Fin (m + 4), i ≠ 0 → i ≠ 2 → w i = 1) {i : Fin (m + 4)}
    (hi0 : i.1 ≠ 0) (hi2 : i.1 ≠ 2) : w i = 1 :=
  hw i (fin_ne_zero_and_two hi0 hi2).1 (fin_ne_zero_and_two hi0 hi2).2

private lemma cycle4_build_solution {m : ℕ} {w : Fin (m + 4) → ℕ}
    (hw : ∀ i : Fin (m + 4), i ≠ 0 → i ≠ 2 → w i = 1)
    {a : Fin (m + 4) →₀ ℕ} {k : ℕ} {y : Fin (m + 4) → ℝ}
    (hy0 : ∀ i, 0 ≤ y i)
    (hyle : ∀ v : Fin (m + 4),
      (w (v - 1) : ℝ) * y (v - 1) + (w v : ℝ) * y v ≤ (a v : ℝ))
    (z₀ z₁ z₂ : ℕ)
    (hz0_a0 : w 0 * z₀ ≤ a 0) (hz_a1 : w 0 * z₀ + z₁ ≤ a 1)
    (hz_a2 : z₁ + w 2 * z₂ ≤ a 2) (hz2_a3 : w 2 * z₂ ≤ a 3)
    (hy3 : y 3 ≤ ((a 3 - w 2 * z₂ : ℕ) : ℝ))
    (hylast : y ⟨m + 3, by omega⟩ ≤ ((a 0 - w 0 * z₀ : ℕ) : ℝ))
    (hsum_k : k ≤ z₀ + z₁ + z₂ + ⌈∑ j : Fin (m + 1), y ⟨j.1 + 3, by omega⟩⌉₊) :
    ∃ z : Fin (m + 4) → ℕ,
      (∀ v : Fin (m + 4), w (v - 1) * z (v - 1) + w v * z v ≤ a v) ∧
      k ≤ ∑ i : Fin (m + 4), z i := by
  have h1val : (1 : Fin (m + 4)).val = 1 := fin_val_one (by omega)
  have h2val : (2 : Fin (m + 4)).val = 2 := fin_val_two (by omega)
  have h3val : (3 : Fin (m + 4)).val = 3 := fin_val_three (by omega)
  let yPath : Fin (m + 1) → ℝ := fun j ↦ y ⟨j.1 + 3, by omega⟩
  let aPath : Fin (m + 2) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun j ↦
      if hj0 : j.1 = 0 then a 3 - w 2 * z₂
      else if hjlast : j.1 = m + 1 then a 0 - w 0 * z₀
      else a ⟨j.1 + 3, by omega⟩
  have haPath : ∀ j : Fin (m + 2),
      aPath j =
        if hj0 : j.1 = 0 then a 3 - w 2 * z₂
        else if hjlast : j.1 = m + 1 then a 0 - w 0 * z₀
        else a ⟨j.1 + 3, by omega⟩ := fun _ ↦ rfl
  have hy_first : yPath ⟨0, by omega⟩ ≤ (aPath ⟨0, by omega⟩ : ℝ) := by
    rw [haPath]
    simp only [yPath, ↓reduceDIte, Nat.zero_add, show (⟨3, by omega⟩ : Fin (m + 4)) = 3 from
      Fin.ext h3val.symm]
    exact hy3
  have hy_mid : ∀ j : Fin m,
      yPath ⟨j.1, by omega⟩ + yPath ⟨j.1 + 1, by omega⟩ ≤ (aPath ⟨j.1 + 1, by omega⟩ : ℝ) := by
    intro j
    rw [haPath]
    simp only [yPath, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      show j.1 + 1 ≠ m + 1 by omega]
    let v : Fin (m + 4) := ⟨j.1 + 4, by omega⟩
    have hv := hyle v
    have hv_sub : v - 1 = ⟨j.1 + 3, by omega⟩ :=
      Fin.ext (fin_sub_one_val_of_pos (by omega) v (by dsimp [v]; omega))
    have hw1 : w (v - 1) = 1 :=
      cycle4_weight_one_of_val hw (by rw [hv_sub]; dsimp; omega) (by rw [hv_sub]; dsimp; omega)
    have hw2 : w v = 1 :=
      cycle4_weight_one_of_val hw (by dsimp [v]; omega) (by dsimp [v]; omega)
    rw [hw1, hw2, Nat.cast_one, one_mul, one_mul, hv_sub] at hv
    exact hv
  have hy_last : yPath ⟨m, by omega⟩ ≤ (aPath ⟨m + 1, by omega⟩ : ℝ) := by
    rw [haPath]
    simp only [yPath, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
    exact hylast
  obtain ⟨c, hc_pack, hc_sum⟩ :=
    MvPolynomial.exists_pathEdgePack_of_pathSystem (n := m + 2) (by omega) (y := yPath)
      (fun j ↦ hy0 _) hy_first hy_mid hy_last
  rw [MvPolynomial.isPathEdgePack_iff] at hc_pack
  let z : Fin (m + 4) → ℕ := fun i ↦
    if h0 : i.1 = 0 then z₀
    else if h1 : i.1 = 1 then z₁
    else if h2 : i.1 = 2 then z₂
    else c ⟨i.1 - 3, by omega⟩
  have hw_one : w 1 = 1 := cycle4_weight_one_of_val hw (by omega) (by omega)
  have hw_three : w 3 = 1 := cycle4_weight_one_of_val hw (by omega) (by omega)
  have hw_last : w ⟨m + 3, by omega⟩ = 1 :=
    cycle4_weight_one_of_val hw (by dsimp; omega) (by dsimp; omega)
  have hz0' : z 0 = z₀ := by simp only [z, Fin.val_zero, ↓reduceDIte]
  have hz1' : z 1 = z₁ := by simp only [z, h1val, one_ne_zero, ↓reduceDIte]
  have hz2' : z 2 = z₂ := by
    simp only [z, h2val, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceDIte]
  have hz3' : z 3 = c ⟨0, by omega⟩ := by
    simp only [z, h3val, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 2 by omega, ↓reduceDIte, Nat.sub_self]
  refine ⟨z, fun v ↦ ?_, ?_⟩
  · by_cases hv0 : v.1 = 0
    · have hveq : v = 0 := Fin.ext hv0
      subst hveq
      have hlast := hc_pack ⟨m + 1, by omega⟩
      rw [haPath] at hlast
      simp only [show 0 < m + 1 by omega, ↓reduceDIte, show ¬ m + 1 + 1 < m + 2 by omega,
        add_zero, show m + 1 ≠ 0 by omega] at hlast
      have hsub : ((0 : Fin (m + 4)) - 1) = ⟨m + 3, by omega⟩ := fin_zero_sub_one (by omega)
      rw [hsub, hw_last, one_mul]
      simp only [z, show m + 3 ≠ 0 by omega, show m + 3 ≠ 1 by omega, show m + 3 ≠ 2 by omega,
        ↓reduceDIte, Fin.val_zero]
      have hidx : (⟨m + 3 - 3, by omega⟩ : Fin (m + 1)) = ⟨m + 1 - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      omega
    · by_cases hv1 : v.1 = 1
      · have hveq : v = 1 := Fin.ext (by rw [hv1, h1val])
        subst hveq
        rw [sub_self, hw_one, one_mul, hz0', hz1']
        exact hz_a1
      · by_cases hv2 : v.1 = 2
        · have hveq : v = 2 := Fin.ext (by rw [hv2, h2val])
          subst hveq
          rw [fin_sub_two_one m, hw_one, one_mul, hz1', hz2']
          exact hz_a2
        · by_cases hv3 : v.1 = 3
          · have hveq : v = 3 := Fin.ext (by rw [hv3, h3val])
            subst hveq
            have hfirst := hc_pack ⟨0, by omega⟩
            rw [haPath] at hfirst
            simp only [lt_self_iff_false, ↓reduceDIte, zero_add,
              show 0 + 1 < m + 2 by omega] at hfirst
            rw [fin_sub_three_two m, hw_three, one_mul, hz2', hz3']
            omega
          · have hv_sub : v - 1 = ⟨v.1 - 1, by omega⟩ :=
              Fin.ext (fin_sub_one_val_of_pos (by omega) v (by omega))
            have hw1 : w (v - 1) = 1 :=
              cycle4_weight_one_of_val hw (by rw [hv_sub]; dsimp; omega)
                (by rw [hv_sub]; dsimp; omega)
            have hw2 : w v = 1 := cycle4_weight_one_of_val hw hv0 hv2
            rw [hw1, hw2, one_mul, one_mul, hv_sub]
            simp only [z, show v.1 - 1 ≠ 0 by omega, show v.1 - 1 ≠ 1 by omega,
              show v.1 - 1 ≠ 2 by omega, hv0, hv1, hv2, ↓reduceDIte]
            have hmid := hc_pack ⟨v.1 - 3, by omega⟩
            rw [haPath] at hmid
            simp only [show 0 < v.1 - 3 by omega, ↓reduceDIte, show v.1 - 3 + 1 < m + 2 by omega,
              show v.1 - 3 ≠ 0 by omega, show v.1 - 3 ≠ m + 1 by omega] at hmid
            have hidx1 : (⟨v.1 - 1 - 3, by omega⟩ : Fin (m + 1)) = ⟨v.1 - 3 - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hidx2 : (⟨v.1 - 3 + 3, by omega⟩ : Fin (m + 4)) = v :=
              Fin.ext (by dsimp; omega)
            rw [hidx1]
            rw [hidx2] at hmid
            exact hmid
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h1eq : (0 : Fin (m + 3)).succ = (1 : Fin (m + 4)) :=
      Fin.ext (by rw [Fin.val_succ, Fin.val_zero, h1val])
    have h2eq : ((0 : Fin (m + 2)).succ).succ = (2 : Fin (m + 4)) :=
      Fin.ext (by rw [Fin.val_succ, Fin.val_succ, Fin.val_zero, h2val])
    have hzrest : ∀ j : Fin (m + 1), z j.succ.succ.succ = c j := fun j ↦ by simp [z]
    rw [h1eq, h2eq, hz0', hz1', hz2']
    simp_rw [hzrest]
    have hce : ⌈∑ j : Fin (m + 1), y ⟨j.1 + 3, by omega⟩⌉₊ ≤ ∑ j : Fin (m + 1), c j := hc_sum
    omega

private lemma cycle4_lp_rounding_two {m : ℕ} {w : Fin (m + 4) → ℕ}
    (hw0 : 2 ≤ w 0) (hw2 : 2 ≤ w 2) (hw : ∀ i : Fin (m + 4), i ≠ 0 → i ≠ 2 → w i = 1)
    {a : Fin (m + 4) →₀ ℕ} {k : ℕ} {y : Fin (m + 4) → ℝ}
    (hy0 : ∀ i, 0 ≤ y i)
    (hyle : ∀ v : Fin (m + 4),
      (w (v - 1) : ℝ) * y (v - 1) + (w v : ℝ) * y v ≤ (a v : ℝ))
    (hysum : (k : ℝ) ≤ ∑ i : Fin (m + 4), y i) :
    ∃ z : Fin (m + 4) → ℕ,
      (∀ v : Fin (m + 4), w (v - 1) * z (v - 1) + w v * z v ≤ a v) ∧
      k ≤ ∑ i : Fin (m + 4), z i := by
  let S : ℝ := ∑ j : Fin (m + 1), y ⟨j.1 + 3, by omega⟩
  let h : ℕ := ⌈S⌉₊
  let d : ℕ := k - h
  have hsum_split : ∑ i : Fin (m + 4), y i = y 0 + y 1 + y 2 + S := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h1 : (0 : Fin (m + 3)).succ = (1 : Fin (m + 4)) :=
      Fin.ext (by rw [Fin.val_succ, Fin.val_zero, fin_val_one (by omega)])
    have h2 : ((0 : Fin (m + 2)).succ).succ = (2 : Fin (m + 4)) :=
      Fin.ext (by rw [Fin.val_succ, Fin.val_succ, Fin.val_zero, fin_val_two (by omega)])
    have hrest : ∀ j : Fin (m + 1), j.succ.succ.succ = (⟨j.1 + 3, by omega⟩ : Fin (m + 4)) :=
      fun _ ↦ Fin.ext rfl
    rw [h1, h2]
    simp_rw [hrest]
    dsimp only [S]
    ring
  have hw_one : w 1 = 1 :=
    cycle4_weight_one_of_val hw (by rw [fin_val_one (by omega)]; omega)
      (by rw [fin_val_one (by omega)]; omega)
  have hw_three : w 3 = 1 :=
    cycle4_weight_one_of_val hw (by rw [fin_val_three (by omega)]; omega)
      (by rw [fin_val_three (by omega)]; omega)
  have hw_last : w ⟨m + 3, by omega⟩ = 1 :=
    cycle4_weight_one_of_val hw (by dsimp; omega) (by dsimp; omega)
  have ha0_ineq : y ⟨m + 3, by omega⟩ + (w 0 : ℝ) * y 0 ≤ (a 0 : ℝ) := by
    have h0 := hyle 0
    have hsub : ((0 : Fin (m + 4)) - 1) = ⟨m + 3, by omega⟩ := fin_zero_sub_one (by omega)
    rw [hsub, hw_last, Nat.cast_one, one_mul] at h0
    exact h0
  have ha1_ineq : (w 0 : ℝ) * y 0 + y 1 ≤ (a 1 : ℝ) := by
    have h1 := hyle 1
    rw [sub_self, hw_one, Nat.cast_one, one_mul] at h1
    exact h1
  have ha2_ineq : y 1 + (w 2 : ℝ) * y 2 ≤ (a 2 : ℝ) := by
    have h2 := hyle 2
    rw [fin_sub_two_one m, hw_one, Nat.cast_one, one_mul] at h2
    exact h2
  have ha3_ineq : (w 2 : ℝ) * y 2 + y 3 ≤ (a 3 : ℝ) := by
    have h3 := hyle 3
    rw [fin_sub_three_two m, hw_three, Nat.cast_one, one_mul] at h3
    exact h3
  have hy_0 : 0 ≤ y 0 := hy0 0
  have hy_1 : 0 ≤ y 1 := hy0 1
  have hy_2 : 0 ≤ y 2 := hy0 2
  have hy_3 : 0 ≤ y 3 := hy0 3
  have hy_last : 0 ≤ y ⟨m + 3, by omega⟩ := hy0 _
  have hw0R : (2 : ℝ) ≤ (w 0 : ℝ) := by exact_mod_cast hw0
  have hw2R : (2 : ℝ) ≤ (w 2 : ℝ) := by exact_mod_cast hw2
  have hS_le : S ≤ (h : ℝ) := Nat.le_ceil S
  have hh_eq : ⌈∑ j : Fin (m + 1), y ⟨j.1 + 3, by omega⟩⌉₊ = h := rfl
  by_cases ha2 : a 2 < d
  · have hd_cast : (d : ℝ) = (k : ℝ) - (h : ℝ) := Nat.cast_sub (by omega : h ≤ k)
    let r : ℕ := d - a 2
    have hr_cast : (r : ℝ) = (d : ℝ) - (a 2 : ℝ) := Nat.cast_sub (le_of_lt ha2)
    have hr_le_y0 : (r : ℝ) ≤ y 0 := by
      have : 2 * y 2 ≤ (w 2 : ℝ) * y 2 := mul_le_mul_of_nonneg_right hw2R hy_2
      linarith
    have hmul0 : (w 0 : ℝ) * (r : ℝ) ≤ (w 0 : ℝ) * y 0 :=
      mul_le_mul_of_nonneg_left hr_le_y0 (Nat.cast_nonneg _)
    have hw0r_le_a0 : w 0 * r ≤ a 0 := by
      exact_mod_cast (show ((w 0 * r : ℕ) : ℝ) ≤ (a 0 : ℝ) by push_cast; linarith)
    have hylast' : y ⟨m + 3, by omega⟩ ≤ ((a 0 - w 0 * r : ℕ) : ℝ) := by
      rw [Nat.cast_sub hw0r_le_a0, Nat.cast_mul]
      linarith
    have hz_a1 : w 0 * r + a 2 ≤ a 1 := by
      have hstep0 : 2 * (y 0 - (r : ℝ)) ≤ (w 0 : ℝ) * (y 0 - (r : ℝ)) :=
        mul_le_mul_of_nonneg_right hw0R (by linarith)
      have hstep2 : 2 * y 2 ≤ (w 2 : ℝ) * y 2 := mul_le_mul_of_nonneg_right hw2R hy_2
      exact_mod_cast (show ((w 0 * r + a 2 : ℕ) : ℝ) ≤ (a 1 : ℝ) by push_cast; linarith)
    refine cycle4_build_solution hw hy0 hyle r (a 2) 0 hw0r_le_a0 hz_a1
      (by omega) (by omega) ?_ hylast' (by rw [hh_eq]; omega)
    simp only [mul_zero, Nat.sub_zero]
    have : 0 ≤ (w 2 : ℝ) * y 2 := mul_nonneg (Nat.cast_nonneg _) hy_2
    linarith
  · by_cases ha1 : a 1 < d
    · have hd_cast : (d : ℝ) = (k : ℝ) - (h : ℝ) := Nat.cast_sub (by omega : h ≤ k)
      let r : ℕ := d - a 1
      have hr_cast : (r : ℝ) = (d : ℝ) - (a 1 : ℝ) := Nat.cast_sub (le_of_lt ha1)
      have hr_le_y2 : (r : ℝ) ≤ y 2 := by
        have : 2 * y 0 ≤ (w 0 : ℝ) * y 0 := mul_le_mul_of_nonneg_right hw0R hy_0
        linarith
      have hmul2 : (w 2 : ℝ) * (r : ℝ) ≤ (w 2 : ℝ) * y 2 :=
        mul_le_mul_of_nonneg_left hr_le_y2 (Nat.cast_nonneg _)
      have hw2r_le_a3 : w 2 * r ≤ a 3 := by
        exact_mod_cast (show ((w 2 * r : ℕ) : ℝ) ≤ (a 3 : ℝ) by push_cast; linarith)
      have hy3' : y 3 ≤ ((a 3 - w 2 * r : ℕ) : ℝ) := by
        rw [Nat.cast_sub hw2r_le_a3, Nat.cast_mul]
        linarith
      have hz_a2 : a 1 + w 2 * r ≤ a 2 := by
        have hstep2 : 2 * (y 2 - (r : ℝ)) ≤ (w 2 : ℝ) * (y 2 - (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hw2R (by linarith)
        have hstep0 : 2 * y 0 ≤ (w 0 : ℝ) * y 0 := mul_le_mul_of_nonneg_right hw0R hy_0
        exact_mod_cast (show ((a 1 + w 2 * r : ℕ) : ℝ) ≤ (a 2 : ℝ) by push_cast; linarith)
      refine cycle4_build_solution hw hy0 hyle 0 (a 1) r (by omega) (by omega)
        hz_a2 hw2r_le_a3 hy3' ?_ (by rw [hh_eq]; omega)
      simp only [mul_zero, Nat.sub_zero]
      have : 0 ≤ (w 0 : ℝ) * y 0 := mul_nonneg (Nat.cast_nonneg _) hy_0
      linarith
    · refine cycle4_build_solution hw hy0 hyle 0 d 0 (by omega) (by omega) (by omega) (by omega)
        ?_ ?_ (by rw [hh_eq]; omega)
      · simp only [mul_zero, Nat.sub_zero]
        have : 0 ≤ (w 2 : ℝ) * y 2 := mul_nonneg (Nat.cast_nonneg _) hy_2
        linarith
      · simp only [mul_zero, Nat.sub_zero]
        have : 0 ≤ (w 0 : ℝ) * y 0 := mul_nonneg (Nat.cast_nonneg _) hy_0
        linarith

private lemma cycle4_nonTrivial_distance_two {m : ℕ} {G : EdgeWeightedGraph (Fin (m + 4))}
    (hG : G.graph = cycleGraph (m + 4)) {i₁ i₂ : Fin (m + 4)} (hne : i₁ ≠ i₂)
    (hw1 : 2 ≤ (G.weight (cycleEdgeEquiv hG i₁) : ℕ))
    (hw2 : 2 ≤ (G.weight (cycleEdgeEquiv hG i₂) : ℕ))
    (hnf : ¬ G.HasForbiddenInducedSubgraph) :
    i₂ = i₁ + 2 ∨ i₁ = i₂ + 2 := by
  let φ := cycleEdgeEquiv hG
  have hpair := (not_hasForbiddenInducedSubgraph_iff_forall_nonTrivial_pair G).mp hnf
    (φ i₁) (φ i₂) (fun h ↦ hne (φ.injective h)) hw1 hw2
  obtain ⟨u, hu, v, hv, huv, hweq⟩ := hpair
  let euv : G.graph.edgeSet := ⟨s(u, v), huv⟩
  let j : Fin (m + 4) := φ.symm euv
  have hj_val : s(j, j + 1) = s(u, v) := congrArg Subtype.val (φ.apply_symm_apply euv)
  have hw_j : (G.weight (φ j) : ℕ) = 1 := by
    have : φ j = euv := φ.apply_symm_apply euv
    rw [this]
    exact congrArg PNat.val hweq
  have hj_ne1 : j ≠ i₁ := fun h ↦ by
    rw [h] at hw_j
    change (G.weight (cycleEdgeEquiv hG i₁) : ℕ) = 1 at hw_j
    omega
  have hj_ne2 : j ≠ i₂ := fun h ↦ by
    rw [h] at hw_j
    change (G.weight (cycleEdgeEquiv hG i₂) : ℕ) = 1 at hw_j
    omega
  have h11 : (1 : Fin (m + 4)) + 1 = 2 := by
    apply Fin.ext
    rw [Fin.val_add, fin_val_one (by omega), fin_val_two (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [cycleEdgeEquiv_val, Sym2.mem_iff] at hu hv
  rw [Sym2.eq_iff] at hj_val
  rcases hj_val with ⟨huj, hvj⟩ | ⟨huj, hvj⟩
  · left
    rw [← huj] at hu
    rw [← hvj] at hv
    have hi1 : j = i₁ + 1 := hu.resolve_left hj_ne1
    have hi2 : j + 1 = i₂ := hv.resolve_right fun h ↦ hj_ne2 (add_right_cancel h)
    calc
      i₂ = j + 1 := hi2.symm
      _ = (i₁ + 1) + 1 := by rw [hi1]
      _ = i₁ + (1 + 1) := by abel
      _ = i₁ + 2 := by rw [h11]
  · right
    rw [← hvj] at hu
    rw [← huj] at hv
    have hi1 : j + 1 = i₁ := hu.resolve_right fun h ↦ hj_ne1 (add_right_cancel h)
    have hi2 : j = i₂ + 1 := hv.resolve_left hj_ne2
    calc
      i₁ = j + 1 := hi1.symm
      _ = (i₂ + 1) + 1 := by rw [hi2]
      _ = i₂ + (1 + 1) := by abel
      _ = i₂ + 2 := by rw [h11]

/-- Over a commutative integral domain `R`, if `G : EdgeWeightedGraph (Fin n)` (`3 ≤ n`) is an
edge-weighted cycle graph with exactly two edges of weight at least `2` and `G.edgeIdeal R` is
integrally closed, then `G.edgeIdeal R` is normal. -/
theorem isNormalIdeal_edgeIdeal_of_cycleGraph_two_nonTrivial
    {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 3 ≤ n)
    {G : EdgeWeightedGraph (Fin n)} (hG : G.graph = cycleGraph n)
    (h2 : G.nonTrivialEdgeSet.ncard = 2)
    (hic : (G.edgeIdeal R).IsIntegrallyClosedIdeal) :
    (G.edgeIdeal R).IsNormalIdeal := by
  by_cases hn3 : n = 3
  · subst hn3
    let φ := cycleEdgeEquiv (m := 0) hG
    obtain ⟨e₁, e₂, hene, hset⟩ := Set.ncard_eq_two.mp h2
    let i₁ : Fin 3 := φ.symm e₁
    let i₂ : Fin 3 := φ.symm e₂
    obtain ⟨c, hc⟩ := exists_rot_fin3 (fun h ↦ hene (φ.symm.injective h))
    let H := rotateCycleGraph (m := 0) G hG c
    rw [← (rotateCycleGraphIso (m := 0) G hG c).isNormalIdeal_iff R]
    refine isNormalIdeal_edgeIdeal_of_cycleGraph_lp (m := 0) (G := H) rfl
      fun k a y hy0 hyle hysum ↦ ?_
    have hpair_mem := mem_nonTrivialEdgeSet_pair_iff (m := 0) hG hset
    have hw0 : 2 ≤ (H.weight (cycleEdgeEquiv (m := 0) rfl 0) : ℕ) := by
      have h0c : (0 : Fin 3) + c = c := zero_add c
      rw [rotateCycleGraph_weight (m := 0), h0c, ← mem_nonTrivialEdgeSet_iff]
      exact (hpair_mem c).mpr (by rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [left; right] <;> exact h1)
    have hw1 : 2 ≤ (H.weight (cycleEdgeEquiv (m := 0) rfl 1) : ℕ) := by
      have h1c : (1 : Fin 3) + c = c + 1 := add_comm 1 c
      rw [rotateCycleGraph_weight (m := 0), h1c, ← mem_nonTrivialEdgeSet_iff]
      exact (hpair_mem (c + 1)).mpr
        (by rcases hc with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;> [right; left] <;> exact h2')
    have hw2 : (H.weight (cycleEdgeEquiv (m := 0) rfl 2) : ℕ) = 1 := by
      rw [rotateCycleGraph_weight (m := 0)]
      have hnot : φ (2 + c) ∉ G.nonTrivialEdgeSet := by
        rw [hpair_mem]
        have ⟨h21, h22⟩ := fin3_add_two_ne hc
        exact fun h ↦ h.elim h21 h22
      rw [mem_nonTrivialEdgeSet_iff] at hnot
      have hpos := (G.weight (φ (2 + c))).pos
      change ¬ 2 ≤ (G.weight (cycleEdgeEquiv (m := 0) hG (2 + c)) : ℕ) at hnot
      change 0 < (G.weight (cycleEdgeEquiv (m := 0) hG (2 + c)) : ℕ) at hpos
      omega
    exact cycle3_lp_rounding_two (w := fun i ↦ (H.weight (cycleEdgeEquiv (m := 0) rfl i) : ℕ))
      hw0 hw1 hw2 hy0 hyle hysum
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    let φ := cycleEdgeEquiv hG
    obtain ⟨e₁, e₂, hene, hset⟩ := Set.ncard_eq_two.mp h2
    let i₁ : Fin (m + 4) := φ.symm e₁
    let i₂ : Fin (m + 4) := φ.symm e₂
    have hpair_mem := mem_nonTrivialEdgeSet_pair_iff hG hset
    have hdist : i₂ = i₁ + 2 ∨ i₁ = i₂ + 2 :=
      cycle4_nonTrivial_distance_two hG (fun h ↦ hene (φ.symm.injective h))
        ((hpair_mem i₁).mpr (Or.inl rfl)) ((hpair_mem i₂).mpr (Or.inr rfl))
        ((isIntegrallyClosedIdeal_edgeIdeal_iff G).mp hic)
    have hrot : ∃ c : Fin (m + 4), (c = i₁ ∧ c + 2 = i₂) ∨ (c = i₂ ∧ c + 2 = i₁) :=
      hdist.elim (fun h ↦ ⟨i₁, Or.inl ⟨rfl, h.symm⟩⟩) (fun h ↦ ⟨i₂, Or.inr ⟨rfl, h.symm⟩⟩)
    obtain ⟨c, hc⟩ := hrot
    let H := rotateCycleGraph G hG c
    rw [← (rotateCycleGraphIso G hG c).isNormalIdeal_iff R]
    refine isNormalIdeal_edgeIdeal_of_cycleGraph_lp (G := H) rfl fun k a y hy0 hyle hysum ↦ ?_
    have hw0 : 2 ≤ (H.weight (cycleEdgeEquiv rfl (0 : Fin (m + 4))) : ℕ) := by
      have h0c : (0 : Fin (m + 4)) + c = c := zero_add c
      rw [rotateCycleGraph_weight, h0c, ← mem_nonTrivialEdgeSet_iff]
      exact (hpair_mem c).mpr (by rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [left; right] <;> exact h1)
    have hw2 : 2 ≤ (H.weight (cycleEdgeEquiv rfl (2 : Fin (m + 4))) : ℕ) := by
      have h2c : (2 : Fin (m + 4)) + c = c + 2 := add_comm 2 c
      rw [rotateCycleGraph_weight, h2c, ← mem_nonTrivialEdgeSet_iff]
      exact (hpair_mem (c + 2)).mpr
        (by rcases hc with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;> [right; left] <;> exact h2')
    have hw_other : ∀ i : Fin (m + 4), i ≠ 0 → i ≠ 2 →
        (H.weight (cycleEdgeEquiv rfl i) : ℕ) = 1 := by
      intro i hi0 hi2
      rw [rotateCycleGraph_weight]
      have hnot : φ (i + c) ∉ G.nonTrivialEdgeSet := by
        rw [hpair_mem]
        rintro (h | h)
        · rcases hc with ⟨hc1, _⟩ | ⟨_, hc2⟩
          · exact hi0 (add_right_cancel (h.trans (hc1.symm.trans (zero_add c).symm)))
          · exact hi2 (add_right_cancel (h.trans (hc2.symm.trans (add_comm c 2))))
        · rcases hc with ⟨_, hc2⟩ | ⟨hc1, _⟩
          · exact hi2 (add_right_cancel (h.trans (hc2.symm.trans (add_comm c 2))))
          · exact hi0 (add_right_cancel (h.trans (hc1.symm.trans (zero_add c).symm)))
      rw [mem_nonTrivialEdgeSet_iff] at hnot
      have hpos := (G.weight (φ (i + c))).pos
      change ¬ 2 ≤ (G.weight (cycleEdgeEquiv hG (i + c)) : ℕ) at hnot
      change 0 < (G.weight (cycleEdgeEquiv hG (i + c)) : ℕ) at hpos
      omega
    exact cycle4_lp_rounding_two hw0 hw2 hw_other hy0 hyle hysum

end TwoNonTrivial

end EdgeWeightedGraph

end SimpleGraph

end Papers.arxiv_2308_06016
