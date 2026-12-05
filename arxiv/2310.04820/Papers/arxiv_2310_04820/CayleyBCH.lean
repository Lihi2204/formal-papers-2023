module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Deng, Hexiang Huang, Guobiao Weng,
   Qing Xiang, "The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate",
   arXiv:2310.04820 (v1), https://arxiv.org/abs/2310.04820. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2310_04820.StorageCodes

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Ambient Graphs, Connectedness, and Triangle-Freeness of the Generalized BCH Family

This module formalizes Sections 2.3 and 3 of `arXiv:2310.04820v1`: the combinatorial parameters
(vertex count, regularity/degree, edge count, and direct triangle-freeness for `n = 3`) of the
BCH Cayley graphs `bchGraph n m`, the connectedness theorem for `bchGraph n m` when `n > 1` is
odd and `2 ^ (m / 2) + 1 > n` (along with the corollary for `n = 2 ^ r + 1`), and the exact
triangle-freeness characterizations for `bchGraph (2 ^ r + 1) m` and `bchGraph (2 ^ r - 1) m`.

All results are proved under standard Lean axioms.

## Main declarations

- `bchGraph_card_vertices`, `bchGraph_card_vertices_two_pow`: vertex count `4 ^ m = 2 ^ (2 * m)`
  of `bchGraph n m` for `m ≥ 1`.
- `bchGraph_degree_eq_card_sub_one`, `bchGraph_degree`: regularity of `bchGraph n m` with degree
  `2 ^ m - 1` for `n ≥ 1`, `m ≥ 1`.
- `bchGraph_twice_card_edges`, `bchGraph_card_edges`: edge count `4 ^ m * (2 ^ m - 1) / 2` for
  `n ≥ 1`, `m ≥ 1`.
- `bchGraph_three_cliqueFree`: direct proof that `bchGraph 3 m` is triangle-free for all `m`.
- `bchGenSet_basis_linearIndependent`, `bchGenSet_contains_basis`, `bchGraph_connected`:
  `ZMod 2`-linear independence of `{(α^k, α^(nk))}_{k < 2m}` and connectedness of `bchGraph n m`
  for odd `n > 1` and `2 ^ (m / 2) + 1 > n`.
- `bchGraph_connected_two_pow_add_one`, `bchGraph_three_connected`: connectedness of
  `bchGraph (2 ^ r + 1) m` for `r ≥ 1`, `m > 2 * r` (and `bchGraph 3 m` for `m > 2`).
- `not_bchGraph_cliqueFree_three_iff`, `bchGraph_cliqueFree_three_iff`: characterization of
  triangles in `bchGraph n m` via `(x + 1) ^ n = x ^ n + 1` for `x ∉ {0, 1}`.
- `bchGraph_two_pow_add_one_cliqueFree_iff`: `(bchGraph (2 ^ r + 1) m).CliqueFree 3 ↔ r.gcd m = 1`.
- `bchGraph_two_pow_sub_one_cliqueFree_iff`:
  `(bchGraph (2 ^ r - 1) m).CliqueFree 3 ↔ (r - 1).gcd m = 1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.04820v1`):
- Section 2.3 (L555–563): `bchGraph_card_vertices`, `bchGraph_card_vertices_two_pow`,
  `bchGraph_degree`, `bchGraph_card_edges`, `bchGraph_three_connected`, `bchGraph_three_cliqueFree`.
- Section 3 Theorem & Corollary (L577–597): `bchGenSet_basis_linearIndependent`,
  `bchGenSet_contains_basis`, `bchGraph_connected`, `bchGraph_connected_two_pow_add_one`.
- Section 3 Lemma & Propositions (L601–643): `not_bchGraph_cliqueFree_three_iff`,
  `bchGraph_cliqueFree_three_iff`, `bchGraph_two_pow_add_one_cliqueFree_iff`,
  `bchGraph_two_pow_sub_one_cliqueFree_iff`.

## Formalization notes

In `main.tex` Section 3 (L601–603 and L608), the lemma states `(x+1)^n + 1 = x^n + 1` instead of
`(x+1)^n = x^n + 1`, though the proof at L606 derives `(x+1)^n = x^n + 1`. The formalized
characterizations `not_bchGraph_cliqueFree_three_iff` and `bchGraph_cliqueFree_three_iff` use the
repaired condition `(x + 1) ^ n = x ^ n + 1`.
-/

public section

namespace Papers.arxiv_2310_04820

open Polynomial

open scoped IntermediateField Papers.arxiv_2310_04820 Pointwise

/-! ### 1. Ambient Graph Parameters (Sec. 2.3) -/

private theorem galoisField_two_card {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (GaloisField 2 m) = 2 ^ m := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m (by omega)]

private theorem galoisField_units_card {m : ℕ} (hm : 1 ≤ m)
    [DecidableEq (GaloisField 2 m)] :
    Fintype.card (GaloisField 2 m)ˣ = 2 ^ m - 1 := by
  rw [Fintype.card_units, galoisField_two_card hm]

private theorem orderOf_generator_galoisField {m : ℕ} (hm : 1 ≤ m)
    {α : (GaloisField 2 m)ˣ} (hα : ∀ u : (GaloisField 2 m)ˣ, u ∈ Subgroup.zpowers α) :
    orderOf α = 2 ^ m - 1 := by
  classical
  rw [orderOf_eq_card_of_forall_mem_zpowers hα, Nat.card_eq_fintype_card,
    galoisField_units_card hm]

/-- The vertex set `GaloisField 2 m × GaloisField 2 m` of `bchGraph n m` has cardinality `4 ^ m`
for `m ≥ 1`. -/
theorem bchGraph_card_vertices {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (GaloisField 2 m × GaloisField 2 m) = 4 ^ m := by
  rw [Fintype.card_prod, galoisField_two_card hm, ← mul_pow]
  norm_num

/-- The vertex set `GaloisField 2 m × GaloisField 2 m` of `bchGraph n m` has cardinality
`2 ^ (2 * m)` for `m ≥ 1`. -/
theorem bchGraph_card_vertices_two_pow {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (GaloisField 2 m × GaloisField 2 m) = 2 ^ (2 * m) := by
  rw [bchGraph_card_vertices hm, pow_mul]
  norm_num

/-- For `n ≥ 1`, every vertex of `bchGraph n m` has degree `Fintype.card (GaloisField 2 m) - 1`. -/
theorem bchGraph_degree_eq_card_sub_one {n m : ℕ} (hn : 1 ≤ n)
    (x : GaloisField 2 m × GaloisField 2 m) [Fintype ((bchGraph n m).neighborSet x)] :
    (bchGraph n m).degree x = Fintype.card (GaloisField 2 m) - 1 := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  have e : (bchGraph n m).neighborSet x ≃ {a : GaloisField 2 m // a ≠ 0} :=
    { toFun := fun y ↦ ⟨x.1 - y.1.1, by
        intro ha
        have hy := (bchGraph_adj_iff n m x y.1).mp y.2
        have hy2 : x.2 - y.1.2 = (x.1 - y.1.1) ^ n := mem_bchGenSet_iff.mp hy.2
        rw [ha, zero_pow (by omega)] at hy2
        exact hy.1 (Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hy2))⟩
      invFun := fun a ↦ ⟨x - (a.1, a.1 ^ n), by
        rw [SimpleGraph.mem_neighborSet, bchGraph_adj_iff]
        refine ⟨fun h ↦ a.2 ?_, ?_⟩
        · have h1 : x.1 = x.1 - a.1 := congrArg Prod.fst h
          simpa [sub_sub_cancel] using (congrArg (x.1 - ·) h1).symm
        · simp [mem_bchGenSet_iff]⟩
      left_inv := by
        rintro ⟨y, hy⟩
        have hadj := (bchGraph_adj_iff n m x y).mp hy
        have hy2 : x.2 - y.2 = (x.1 - y.1) ^ n := mem_bchGenSet_iff.mp hadj.2
        ext <;> simp [sub_sub_cancel, ← hy2]
      right_inv := by
        rintro ⟨a, ha⟩
        ext
        simp [sub_sub_cancel] }
  rw [Fintype.card_congr e, Fintype.card_subtype_compl]
  simp

/-- For `n ≥ 1` and `m ≥ 1`, `bchGraph n m` is regular of degree `2 ^ m - 1`. -/
theorem bchGraph_degree {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (x : GaloisField 2 m × GaloisField 2 m) [Fintype ((bchGraph n m).neighborSet x)] :
    (bchGraph n m).degree x = 2 ^ m - 1 := by
  rw [bchGraph_degree_eq_card_sub_one hn x, galoisField_two_card hm]

/-- Twice the number of edges of `bchGraph n m` equals `4 ^ m * (2 ^ m - 1)` for `n, m ≥ 1`. -/
theorem bchGraph_twice_card_edges {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    [inst : Fintype (bchGraph n m).edgeSet] :
    2 * (bchGraph n m).edgeFinset.card = 4 ^ m * (2 ^ m - 1) := by
  rw [SimpleGraph.edgeFinset_card]
  have hsum : 2 * @Fintype.card _ (by classical exact (bchGraph n m).fintypeEdgeSet) =
      4 ^ m * (2 ^ m - 1) := by
    classical
    have h := SimpleGraph.sum_degrees_eq_twice_card_edges (bchGraph n m)
    have hdeg : ∀ v : GaloisField 2 m × GaloisField 2 m,
        (bchGraph n m).degree v = 2 ^ m - 1 := fun v ↦ bchGraph_degree hn hm v
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      bchGraph_card_vertices hm, SimpleGraph.edgeFinset_card] at h
    exact h.symm
  rw [@Fintype.card_congr _ _ inst (by classical exact (bchGraph n m).fintypeEdgeSet)
    (Equiv.refl _)]
  exact hsum

/-- The number of edges of `bchGraph n m` equals `4 ^ m * (2 ^ m - 1) / 2` for `n, m ≥ 1`. -/
theorem bchGraph_card_edges {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    [Fintype (bchGraph n m).edgeSet] :
    (bchGraph n m).edgeFinset.card = 4 ^ m * (2 ^ m - 1) / 2 :=
  Nat.eq_div_of_mul_eq_right (by norm_num) (bchGraph_twice_card_edges hn hm)

private theorem triangle_data_of_is3Clique {n m : ℕ} (hn : 1 ≤ n)
    {s : Finset (GaloisField 2 m × GaloisField 2 m)} (hs : (bchGraph n m).IsNClique 3 s) :
    ∃ a b : GaloisField 2 m, a ≠ 0 ∧ b ≠ 0 ∧ a + b ≠ 0 ∧ (a + b) ^ n = a ^ n + b ^ n := by
  classical
  obtain ⟨v₁, v₂, v₃, h₁₂, h₁₃, h₂₃, rfl⟩ := SimpleGraph.is3Clique_iff.mp hs
  rw [bchGraph_adj_iff] at h₁₂ h₁₃ h₂₃
  let a : GaloisField 2 m := v₁.1 - v₂.1
  let b : GaloisField 2 m := v₂.1 - v₃.1
  have h₁₂2 : v₁.2 - v₂.2 = a ^ n := mem_bchGenSet_iff.mp h₁₂.2
  have h₂₃2 : v₂.2 - v₃.2 = b ^ n := mem_bchGenSet_iff.mp h₂₃.2
  have h₁₃2 : v₁.2 - v₃.2 = (v₁.1 - v₃.1) ^ n := mem_bchGenSet_iff.mp h₁₃.2
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at h₁₂2
    exact h₁₂.1 (Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp h₁₂2))
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at h₂₃2
    exact h₂₃.1 (Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp h₂₃2))
  have hab_fst : v₁.1 - v₃.1 = a + b := by simp [a, b]
  have hab0 : a + b ≠ 0 := by
    intro h
    rw [hab_fst, h, zero_pow (by omega)] at h₁₃2
    exact h₁₃.1 (Prod.ext (sub_eq_zero.mp (hab_fst.trans h)) (sub_eq_zero.mp h₁₃2))
  refine ⟨a, b, ha0, hb0, hab0, ?_⟩
  calc (a + b) ^ n = (v₁.1 - v₃.1) ^ n := by rw [hab_fst]
    _ = v₁.2 - v₃.2 := h₁₃2.symm
    _ = (v₁.2 - v₂.2) + (v₂.2 - v₃.2) := by ring
    _ = a ^ n + b ^ n := by rw [h₁₂2, h₂₃2]

/-- Direct proof from Section 2.3 (L562) that the original BCH graph `bchGraph 3 m` is
triangle-free for every `m`. -/
theorem bchGraph_three_cliqueFree (m : ℕ) : (bchGraph 3 m).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, ha0, hb0, hab0, hsum_pow⟩ := triangle_data_of_is3Clique (by norm_num) hs
  have hchar : a * b * (a + b) = 0 := by
    have h2zero : (2 : GaloisField 2 m) = 0 := CharTwo.two_eq_zero
    have hexp : (a + b) ^ 3 - (a ^ 3 + b ^ 3) =
        a * b * (a + b) + (2 : GaloisField 2 m) * (a ^ 2 * b + a * b ^ 2) := by ring
    rw [hsum_pow, sub_self, h2zero, zero_mul, add_zero] at hexp
    exact hexp.symm
  rcases mul_eq_zero.mp hchar with hab | hab
  · rcases mul_eq_zero.mp hab with ha | hb
    · exact ha0 ha
    · exact hb0 hb
  · exact hab0 hab

/-! ### 2. Connectedness of `bchGraph n m` (Sec. 3, L577–597) -/

private theorem m_ge_three_of_rpow_bound {n m : ℕ} (hn1 : 1 < n) (hn_odd : Odd n)
    (hbound : (n : ℝ) < (2 : ℝ) ^ ((m : ℝ) / 2) + 1) : 3 ≤ m := by
  have hn3 : 3 ≤ n := by obtain ⟨k, rfl⟩ := hn_odd; omega
  have h2lt : (2 : ℝ) ^ (1 : ℝ) < (2 : ℝ) ^ ((m : ℝ) / 2) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    simpa using (by linarith : (2 : ℝ) < (2 : ℝ) ^ ((m : ℝ) / 2))
  have hm_half : (1 : ℝ) < (m : ℝ) / 2 := by
    by_contra hle
    push Not at hle
    exact h2lt.not_ge (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle)
  have hm_nat : 2 < m := by exact_mod_cast (by linarith : (2 : ℝ) < (m : ℝ))
  omega

private theorem two_pow_pred_lt_two_pow_sub_one {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (m - 1) < 2 ^ m - 1 := by
  have hmul : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h2m1 : 2 ≤ 2 ^ (m - 1) := Nat.le_self_pow (by omega) 2
  omega

/-- For odd `n > 1`, `m ≥ 1`, and `2 ^ (m / 2) + 1 > n`, the `2 * m` vectors
`(α ^ k, α ^ (n * k))` (`0 ≤ k < 2 * m`) formed from a primitive element `α` of `𝔽_{2^m}`
are `ZMod 2`-linearly independent in `GaloisField 2 m × GaloisField 2 m`. -/
theorem bchGenSet_basis_linearIndependent {n m : ℕ} (hn1 : 1 < n) (hn_odd : Odd n)
    (hm : 1 ≤ m) (hbound : (n : ℝ) < (2 : ℝ) ^ ((m : ℝ) / 2) + 1)
    {α : (GaloisField 2 m)ˣ} (hα : ∀ u : (GaloisField 2 m)ˣ, u ∈ Subgroup.zpowers α) :
    LinearIndependent (ZMod 2)
      (fun k : Fin (2 * m) ↦
        ((α : GaloisField 2 m) ^ (k : ℕ), (α : GaloisField 2 m) ^ (n * (k : ℕ)))) := by
  have hm3 : 3 ≤ m := m_ge_three_of_rpow_bound hn1 hn_odd hbound
  let a : GaloisField 2 m := (α : GaloisField 2 m)
  have hord : orderOf α = 2 ^ m - 1 := orderOf_generator_galoisField hm hα
  let p₁ : (ZMod 2)[X] := minpoly (ZMod 2) a
  let p₂ : (ZMod 2)[X] := minpoly (ZMod 2) (a ^ n)
  have ha_int : IsIntegral (ZMod 2) a := Algebra.IsIntegral.isIntegral a
  have han_int : IsIntegral (ZMod 2) (a ^ n) := Algebra.IsIntegral.isIntegral (a ^ n)
  have hp₁_irr : Irreducible p₁ := minpoly.irreducible ha_int
  have hp₂_irr : Irreducible p₂ := minpoly.irreducible han_int
  have hp₁_mon : p₁.Monic := minpoly.monic ha_int
  have hp₂_mon : p₂.Monic := minpoly.monic han_int
  have hp₁_ne : p₁ ≠ 0 := minpoly.ne_zero ha_int
  have hp₂_ne : p₂ ≠ 0 := minpoly.ne_zero han_int
  have h_adj_top : (ZMod 2)⟮a⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    by_cases hz : z = 0
    · subst hz; exact zero_mem _
    · obtain ⟨k, hk⟩ := hα (Units.mk0 z hz)
      have hzk : z = a ^ k := by simpa [a] using (congrArg Units.val hk).symm
      rw [hzk]
      exact zpow_mem (IntermediateField.mem_adjoin_simple_self (ZMod 2) a) k
  have hfinrank_L : Module.finrank (ZMod 2) (GaloisField 2 m) = m :=
    GaloisField.finrank 2 (by omega)
  have hp₁_deg : p₁.natDegree = m := by
    rw [← IntermediateField.adjoin.finrank ha_int, h_adj_top]
    simp [hfinrank_L]
  let d : ℕ := p₂.natDegree
  have hd_pos : 1 ≤ d := minpoly.natDegree_pos han_int
  have hd_dvd : d ∣ m := by
    simpa [hfinrank_L] using minpoly.degree_dvd (K := ZMod 2) (L := GaloisField 2 m) han_int
  have han_pow_d : (a ^ n) ^ (2 ^ d) = a ^ n := by
    let K := (ZMod 2)⟮a ^ n⟯
    let _ : Fintype K := Fintype.ofFinite K
    have hcardK : Fintype.card K = 2 ^ d := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := K), ZMod.card 2,
        IntermediateField.adjoin.finrank han_int]
    let y : K := ⟨a ^ n, IntermediateField.mem_adjoin_simple_self (ZMod 2) (a ^ n)⟩
    have hy : y ^ Fintype.card K = y := FiniteField.pow_card y
    rw [hcardK] at hy
    simpa [y] using congrArg Subtype.val hy
  have hdvd_d : 2 ^ m - 1 ∣ n * (2 ^ d - 1) := by
    rw [← hord, orderOf_dvd_iff_pow_eq_one, pow_mul]
    have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
    have hunit_pow : (α ^ n) ^ (2 ^ d) = α ^ n := Units.ext (by simpa [a] using han_pow_d)
    exact mul_right_cancel
      (by rw [← pow_succ, Nat.sub_add_cancel h2d_pos, hunit_pow, one_mul])
  have hp₂_deg : d = m := by
    by_contra hne
    have h2d_le : 2 * d ≤ m := by
      obtain ⟨k, hk⟩ := hd_dvd
      have hk2 : 2 ≤ k := by
        by_contra hklt
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp_all
      calc 2 * d ≤ k * d := Nat.mul_le_mul_right d hk2
        _ = m := by rw [mul_comm, ← hk]
    have hle_nat : 2 ^ m - 1 ≤ n * (2 ^ d - 1) :=
      Nat.le_of_dvd (Nat.mul_pos (by omega)
        (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)))) hdvd_d
    let x : ℝ := (2 : ℝ) ^ ((m : ℝ) / 2)
    have hdm_real : (d : ℝ) ≤ (m : ℝ) / 2 := by
      have : ((2 * d : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2d_le
      push_cast at this; linarith
    have h2d_le_x : ((2 ^ d : ℕ) : ℝ) ≤ x := by
      push_cast
      rw [← Real.rpow_natCast 2 d]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdm_real
    have hx_sub_pos : (0 : ℝ) < x - 1 := by
      have : (2 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow (by omega) 2
      linarith
    have hx_sq : x ^ 2 = ((2 ^ m : ℕ) : ℝ) := by
      calc x ^ 2 = (2 : ℝ) ^ (((m : ℝ) / 2) * (2 : ℕ)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ (m : ℝ) := by congr 1; norm_num
        _ = ((2 ^ m : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    have h2m_ge : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have h2d_ge : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
    have hlt_real : ((n * (2 ^ d - 1) : ℕ) : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub h2d_ge, Nat.cast_sub h2m_ge, Nat.cast_one]
      have h1 : (n : ℝ) * (((2 ^ d : ℕ) : ℝ) - 1) ≤ (n : ℝ) * (x - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (n : ℝ) * (x - 1) < (x + 1) * (x - 1) :=
        mul_lt_mul_of_pos_right hbound hx_sub_pos
      have h3 : (x + 1) * (x - 1) = ((2 ^ m : ℕ) : ℝ) - 1 := by rw [← hx_sq]; ring
      linarith
    have : n * (2 ^ d - 1) < 2 ^ m - 1 := by exact_mod_cast hlt_real
    omega
  have hp_ne : p₁ ≠ p₂ := by
    classical
    intro hpeq
    let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GaloisField 2 m)
    let P : (GaloisField 2 m)[X] := p₁.map (algebraMap (ZMod 2) (GaloisField 2 m))
    let s : Finset (GaloisField 2 m) := Finset.univ.image (fun j : Fin m ↦ a ^ (2 ^ (j : ℕ)))
    have hs_sub : s ⊆ P.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots_map hp₁_ne, ← Polynomial.aeval_def]
      have hfj : (frob ^ (j : ℕ)) a = a ^ (2 ^ (j : ℕ)) := by
        have hiter := FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate (ZMod 2)
          (GaloisField 2 m) (j : ℕ)
        rw [ZMod.card 2] at hiter
        simpa [frob, AlgEquiv.coe_pow] using congrFun hiter a
      rw [← hfj, Polynomial.aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]
    have hs_inj_lt : ∀ i j : Fin m, (i : ℕ) < (j : ℕ) →
        a ^ (2 ^ (i : ℕ)) ≠ a ^ (2 ^ (j : ℕ)) := by
      intro i j hij_lt hij
      have hle : 2 ^ (i : ℕ) ≤ 2 ^ (j : ℕ) := Nat.pow_le_pow_right (by norm_num) hij_lt.le
      have hu : α ^ (2 ^ (j : ℕ)) = α ^ (2 ^ (i : ℕ)) := Units.ext hij.symm
      rw [← Nat.sub_add_cancel hle, pow_add] at hu
      have hdvd_ij : 2 ^ m - 1 ∣ 2 ^ (j : ℕ) - 2 ^ (i : ℕ) := by
        rw [← hord, orderOf_dvd_iff_pow_eq_one]
        exact mul_right_cancel (b := α ^ (2 ^ (i : ℕ))) (by simpa using hu)
      have hle_sub := Nat.le_of_dvd
        (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by norm_num) hij_lt)) hdvd_ij
      have hj_le : 2 ^ (j : ℕ) ≤ 2 ^ (m - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hdiff_le : 2 ^ (j : ℕ) - 2 ^ (i : ℕ) ≤ 2 ^ (j : ℕ) := Nat.sub_le _ _
      have hm1 := two_pow_pred_lt_two_pow_sub_one (by omega : 2 ≤ m)
      omega
    have hs_inj : Function.Injective (fun j : Fin m ↦ a ^ (2 ^ (j : ℕ))) := by
      intro i j hij
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
      · exact absurd hij (hs_inj_lt i j hlt)
      · exact Fin.ext heq
      · exact absurd hij.symm (hs_inj_lt j i hgt)
    have hs_card : s.card = m := by
      rw [Finset.card_image_of_injective Finset.univ hs_inj, Finset.card_fin]
    have hroots_card : P.roots.toFinset.card ≤ m := by
      calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = p₁.natDegree := Polynomial.natDegree_map _
        _ = m := hp₁_deg
    have hs_eq : s = P.roots.toFinset := Finset.eq_of_subset_of_card_le hs_sub (by omega)
    have han_root : a ^ n ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots_map hp₁_ne, ← Polynomial.aeval_def, hpeq,
        minpoly.aeval]
    rw [← hs_eq] at han_root
    rcases Finset.mem_image.mp han_root with ⟨j, _, hj_eq⟩
    have hu_eq : α ^ (2 ^ (j : ℕ)) = α ^ n := Units.ext (by simpa [a] using hj_eq)
    have hn_le_2m1 : n ≤ 2 ^ (m - 1) := by
      have hm_real_le : (m : ℝ) / 2 ≤ ((m - 1 : ℕ) : ℝ) := by
        have : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * (m - 1))
        linarith
      have hxm : (2 : ℝ) ^ ((m : ℝ) / 2) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by
        calc (2 : ℝ) ^ ((m : ℝ) / 2) ≤ (2 : ℝ) ^ ((m - 1 : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_real_le
          _ = ((2 ^ (m - 1) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
      have hn_lt : (n : ℝ) < ((2 ^ (m - 1) : ℕ) : ℝ) + 1 := by linarith
      have hn_nat_lt : n < 2 ^ (m - 1) + 1 := by
        exact_mod_cast (by rw [Nat.cast_add, Nat.cast_one]; exact hn_lt :
          ((n : ℕ) : ℝ) < ((2 ^ (m - 1) + 1 : ℕ) : ℝ))
      omega
    have hm1 := two_pow_pred_lt_two_pow_sub_one (by omega : 2 ≤ m)
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj_pos
    · rw [hj0, pow_zero, pow_one] at hu_eq
      have hdvd1 : 2 ^ m - 1 ∣ n - 1 := by
        rw [← hord, orderOf_dvd_iff_pow_eq_one]
        exact mul_right_cancel (b := α)
          (by rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, ← hu_eq])
      have hle1 := Nat.le_of_dvd (by omega) hdvd1
      omega
    · have hne_n2j : n ≠ 2 ^ (j : ℕ) := by
        intro heq
        have heven : Even (2 ^ (j : ℕ)) := Even.pow_of_ne_zero (by decide) (by omega)
        exact (Nat.not_odd_iff_even.mpr (heq ▸ heven)) hn_odd
      have h2j_bound : 2 ^ (j : ℕ) < 2 ^ m - 1 :=
        (Nat.pow_le_pow_right (by norm_num) (by omega : (j : ℕ) ≤ m - 1)).trans_lt hm1
      rcases Nat.lt_or_gt_of_ne hne_n2j with hlt | hgt
      · have hdvd : 2 ^ m - 1 ∣ 2 ^ (j : ℕ) - n := by
          rw [← hord, orderOf_dvd_iff_pow_eq_one]
          exact mul_right_cancel (b := α ^ n)
            (by rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, hu_eq])
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
        have hsub_le : 2 ^ (j : ℕ) - n ≤ 2 ^ (j : ℕ) := Nat.sub_le _ _
        omega
      · have hdvd : 2 ^ m - 1 ∣ n - 2 ^ (j : ℕ) := by
          rw [← hord, orderOf_dvd_iff_pow_eq_one]
          exact mul_right_cancel (b := α ^ (2 ^ (j : ℕ)))
            (by rw [← pow_add, Nat.sub_add_cancel hgt.le, one_mul, hu_eq])
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdvd
        have hsub_le : n - 2 ^ (j : ℕ) ≤ n := Nat.sub_le _ _
        omega
  have hcop : IsCoprime p₁ p₂ := by
    rw [hp₁_irr.coprime_iff_not_dvd]
    intro hdvd
    exact hp_ne (Polynomial.eq_of_monic_of_associated hp₁_mon hp₂_mon
      (hp₁_irr.associated_of_dvd hp₂_irr hdvd))
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let g : (ZMod 2)[X] := ∑ k : Fin (2 * m), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)
  have hga : Polynomial.aeval a g = 0 := by
    have hc1 := congrArg Prod.fst hc
    simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero] at hc1
    simpa [g, map_sum, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Algebra.smul_def] using hc1
  have hgan : Polynomial.aeval (a ^ n) g = 0 := by
    have hc2 := congrArg Prod.snd hc
    simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero] at hc2
    simpa [g, map_sum, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      ← pow_mul, Algebra.smul_def] using hc2
  have hdvd12 : p₁ * p₂ ∣ g :=
    hcop.mul_dvd (minpoly.dvd (ZMod 2) a hga) (minpoly.dvd (ZMod 2) (a ^ n) hgan)
  have hg0 : g = 0 := by
    by_contra hg_ne
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd12 hg_ne
    have hdeg_prod : (p₁ * p₂).natDegree = 2 * m := by
      rw [Polynomial.natDegree_mul hp₁_ne hp₂_ne, hp₁_deg,
        show p₂.natDegree = m from hp₂_deg, two_mul]
    have hdeg_g : g.natDegree ≤ 2 * m - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro k _
      calc (Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).natDegree
          ≤ (Polynomial.C (c k)).natDegree + (Polynomial.X ^ (k : ℕ)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + (k : ℕ) := by simp
        _ ≤ 2 * m - 1 := by omega
    omega
  intro k
  have hcoeff : (Polynomial.lcoeff (ZMod 2) (k : ℕ)) g = 0 := by rw [hg0, map_zero]
  simp only [g, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · simpa using hcoeff
  · intro j _ hjk
    simp [Fin.ext_iff.not.mp hjk.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Under the hypotheses of Section 3 (L581–583), `bchGenSet n m \ {(0, 0)}` contains a
`ZMod 2`-basis for `GaloisField 2 m × GaloisField 2 m`. -/
theorem bchGenSet_contains_basis {n m : ℕ} (hn1 : 1 < n) (hn_odd : Odd n)
    (hm : 1 ≤ m) (hbound : (n : ℝ) < (2 : ℝ) ^ ((m : ℝ) / 2) + 1) :
    ∃ b : Module.Basis (Fin (2 * m)) (ZMod 2) (GaloisField 2 m × GaloisField 2 m),
      ∀ k : Fin (2 * m), b k ∈ bchGenSet n m \ {(0, 0)} := by
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := (GaloisField 2 m)ˣ)
  have hli := bchGenSet_basis_linearIndependent hn1 hn_odd hm hbound hα
  have hfinrank : Module.finrank (ZMod 2) (GaloisField 2 m × GaloisField 2 m) = 2 * m := by
    rw [Module.finrank_prod, GaloisField.finrank 2 (by omega), two_mul]
  have _ : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  let b : Module.Basis (Fin (2 * m)) (ZMod 2) (GaloisField 2 m × GaloisField 2 m) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hfinrank])
  refine ⟨b, fun k ↦ ?_⟩
  dsimp [b]
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨?_, ?_⟩
  · simp [mem_bchGenSet_iff, ← pow_mul, mul_comm]
  · simp only [Set.mem_singleton_iff, Prod.mk.injEq, not_and]
    intro h0 _
    exact pow_ne_zero _ α.ne_zero h0

/-- Connectedness Theorem (Sec. 3, L581–583): if `n > 1` is odd, `m ≥ 1`, and
`2 ^ (m / 2) + 1 > n`, then `bchGraph n m` is connected. -/
theorem bchGraph_connected {n m : ℕ} (hn1 : 1 < n) (hn_odd : Odd n)
    (hm : 1 ≤ m) (hbound : (n : ℝ) < (2 : ℝ) ^ ((m : ℝ) / 2) + 1) :
    (bchGraph n m).Connected := by
  obtain ⟨b, hb⟩ := bchGenSet_contains_basis hn1 hn_odd hm hbound
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w ↦ ?_⟩
  have hreach_sum : ∀ (s : Finset (Fin (2 * m))) (f : Fin (2 * m) → ZMod 2),
      (bchGraph n m).Reachable 0 (∑ k ∈ s, f k • b k) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk]
      have hfk : f k = 0 ∨ f k = 1 := by
        generalize f k = x
        fin_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hfk with h0 | h1
      · rw [h0, zero_smul, zero_add]; exact ih
      · rw [h1, one_smul]
        refine ih.trans (SimpleGraph.Adj.reachable ?_)
        rw [bchGraph_adj_iff]
        refine ⟨fun heq ↦ (hb k).2 ?_, ?_⟩
        · have hbk0 : b k = 0 := by
            have h' := congrArg (· - ∑ i ∈ s, f i • b i) heq
            simpa using h'.symm
          rw [Set.mem_singleton_iff]
          exact Prod.ext (congrArg Prod.fst hbk0) (congrArg Prod.snd hbk0)
        · have hsub : (∑ i ∈ s, f i • b i) - (b k + ∑ i ∈ s, f i • b i) = -b k := by abel
          rw [hsub, ← neg_bchGenSet n m, Set.mem_neg, neg_neg]
          exact (hb k).1
  rw [← b.sum_repr w]
  exact hreach_sum Finset.univ (b.repr w)

/-- Corollary (Sec. 3, L595–597): for `r ≥ 1` and `m > 2 * r`, `bchGraph (2 ^ r + 1) m` is
connected. -/
theorem bchGraph_connected_two_pow_add_one {r m : ℕ} (hr : 1 ≤ r) (hm : 2 * r < m) :
    (bchGraph (2 ^ r + 1) m).Connected := by
  have hn1 : 1 < 2 ^ r + 1 := by
    have : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
    omega
  have hn_odd : Odd (2 ^ r + 1) := (Even.pow_of_ne_zero (by decide) (by omega)).add_one
  have hbound : ((2 ^ r + 1 : ℕ) : ℝ) < (2 : ℝ) ^ ((m : ℝ) / 2) + 1 := by
    have hr_lt : (r : ℝ) < (m : ℝ) / 2 := by
      have : ((2 * r : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hm
      push_cast at this; linarith
    have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hr_lt
    rw [Real.rpow_natCast] at hpow
    push_cast; linarith
  exact bchGraph_connected hn1 hn_odd (by omega) hbound

/-- Section 2.3 (L560): the original BCH graph `bchGraph 3 m` is connected for `m > 2`. -/
theorem bchGraph_three_connected {m : ℕ} (hm : 2 < m) : (bchGraph 3 m).Connected := by
  simpa using bchGraph_connected_two_pow_add_one (r := 1) (by omega) (by omega)

/-! ### 3. Triangle-Free Characterizations (Sec. 3, L601–643) -/

/-- Repaired Lemma (Sec. 3, L601–603): for `n ≥ 1`, `bchGraph n m` fails to be triangle-free
iff `(x + 1) ^ n = x ^ n + 1` has a solution `x ∈ GaloisField 2 m` with `x ≠ 0` and `x ≠ 1`. -/
theorem not_bchGraph_cliqueFree_three_iff {n m : ℕ} (hn : 1 ≤ n) :
    ¬ (bchGraph n m).CliqueFree 3 ↔
      ∃ x : GaloisField 2 m, x ≠ 0 ∧ x ≠ 1 ∧ (x + 1) ^ n = x ^ n + 1 := by
  classical
  constructor
  · intro hnot
    unfold SimpleGraph.CliqueFree at hnot
    push Not at hnot
    obtain ⟨s, hs⟩ := hnot
    obtain ⟨a, b, ha0, hb0, hab0, hpow⟩ := triangle_data_of_is3Clique hn hs
    refine ⟨a * b⁻¹, mul_ne_zero ha0 (inv_ne_zero hb0), ?_, ?_⟩
    · intro h1
      apply hab0
      have ha_eq_b : a = b := by
        calc a = a * b⁻¹ * b := (inv_mul_cancel_right₀ hb0 a).symm
          _ = b := by rw [h1, one_mul]
      rw [ha_eq_b]
      exact CharTwo.add_self_eq_zero b
    · have hmul : a * b⁻¹ + 1 = (a + b) * b⁻¹ := by field_simp [hb0]
      rw [hmul, mul_pow, hpow, add_mul, inv_pow, mul_inv_cancel₀ (pow_ne_zero n hb0),
        mul_pow, inv_pow]
  · rintro ⟨x, hx0, hx1, hpow⟩ hcf
    let v₀ : GaloisField 2 m × GaloisField 2 m := (0, 0)
    let v₁ : GaloisField 2 m × GaloisField 2 m := (x, x ^ n)
    let v₂ : GaloisField 2 m × GaloisField 2 m := (1, 1)
    have h₀₁ : (bchGraph n m).Adj v₀ v₁ := by
      rw [bchGraph_adj_iff]
      exact ⟨fun h ↦ hx0 (congrArg Prod.fst h).symm,
        by simp [v₀, v₁, mem_bchGenSet_iff, CharTwo.neg_eq]⟩
    have h₀₂ : (bchGraph n m).Adj v₀ v₂ := by
      rw [bchGraph_adj_iff]
      exact ⟨fun h ↦ zero_ne_one (congrArg Prod.fst h),
        by simp [v₀, v₂, mem_bchGenSet_iff, CharTwo.neg_eq]⟩
    have h₁₂ : (bchGraph n m).Adj v₁ v₂ := by
      rw [bchGraph_adj_iff]
      refine ⟨fun h ↦ hx1 (congrArg Prod.fst h), ?_⟩
      simp only [v₁, v₂, mem_bchGenSet_iff, Prod.snd_sub, Prod.fst_sub, CharTwo.sub_eq_add]
      exact hpow.symm
    exact hcf _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨h₀₁, h₀₂, h₁₂⟩)

/-- Positive form of `not_bchGraph_cliqueFree_three_iff` (L601–603): for `n ≥ 1`, `bchGraph n m`
is triangle-free iff `(x + 1) ^ n = x ^ n + 1` has only the trivial solutions `x = 0` and
`x = 1` in `GaloisField 2 m`. -/
theorem bchGraph_cliqueFree_three_iff {n m : ℕ} (hn : 1 ≤ n) :
    (bchGraph n m).CliqueFree 3 ↔
      ∀ x : GaloisField 2 m, (x + 1) ^ n = x ^ n + 1 → x = 0 ∨ x = 1 := by
  rw [← not_iff_not, not_bchGraph_cliqueFree_three_iff hn]
  push Not
  exact ⟨fun ⟨x, hx0, hx1, hp⟩ ↦ ⟨x, hp, hx0, hx1⟩,
    fun ⟨x, hp, hx0, hx1⟩ ↦ ⟨x, hx0, hx1, hp⟩⟩

private theorem exists_ne_one_pow_two_pow_sub_one_eq_one_iff (k m : ℕ) (hm : 1 ≤ m) :
    (∃ x : GaloisField 2 m, x ≠ 0 ∧ x ≠ 1 ∧ x ^ (2 ^ k - 1) = 1) ↔ ¬ Nat.gcd k m = 1 := by
  classical
  constructor
  · rintro ⟨x, hx0, hx1, hpow⟩ hgcd
    let u : (GaloisField 2 m)ˣ := Units.mk0 x hx0
    have hu1 : u ≠ 1 := fun h ↦ hx1 (congrArg Units.val h)
    have huk : u ^ (2 ^ k - 1) = 1 := Units.ext (by simpa [u] using hpow)
    have hum : u ^ (2 ^ m - 1) = 1 := by
      rw [← galoisField_units_card hm]
      exact pow_card_eq_one
    have hord_dvd : orderOf u ∣ Nat.gcd (2 ^ k - 1) (2 ^ m - 1) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one huk) (orderOf_dvd_of_pow_eq_one hum)
    rw [Nat.pow_sub_one_gcd_pow_sub_one 2 k m, hgcd, pow_one] at hord_dvd
    exact hu1 (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord_dvd))
  · intro hgcd
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 m)ˣ)
    have hord : orderOf g = 2 ^ m - 1 := orderOf_generator_galoisField hm hg
    let c : ℕ := Nat.gcd k m
    have hc_dvd_m : c ∣ m := Nat.gcd_dvd_right k m
    have hc_dvd_k : c ∣ k := Nat.gcd_dvd_left k m
    have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.gcd_pos_of_pos_right k hm))
    have hc2 : 2 ≤ c := by omega
    let d : ℕ := 2 ^ c - 1
    have hd_gt1 : 1 < d := by
      have : 4 ≤ 2 ^ c := (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hc2
      dsimp [d]; omega
    have hd_dvd_m : d ∣ 2 ^ m - 1 := by
      have hgcd_eq : Nat.gcd (2 ^ c - 1) (2 ^ m - 1) = d := by
        rw [Nat.pow_sub_one_gcd_pow_sub_one 2 c m, Nat.gcd_eq_left hc_dvd_m]
      rw [← hgcd_eq]; exact Nat.gcd_dvd_right _ _
    have hd_dvd_k : d ∣ 2 ^ k - 1 := by
      have hgcd_eq : Nat.gcd (2 ^ c - 1) (2 ^ k - 1) = d := by
        rw [Nat.pow_sub_one_gcd_pow_sub_one 2 c k, Nat.gcd_eq_left hc_dvd_k]
      rw [← hgcd_eq]; exact Nat.gcd_dvd_right _ _
    obtain ⟨q_m, hqm⟩ := hd_dvd_m
    obtain ⟨q_k, hqk⟩ := hd_dvd_k
    have hm2 : 2 ≤ m := Nat.le_trans hc2 (Nat.le_of_dvd hm hc_dvd_m)
    have h2m_pos : 0 < 2 ^ m - 1 := by
      have : 4 ≤ 2 ^ m := (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hm2
      omega
    have hqm_pos : 0 < q_m := by
      by_contra h0
      have : q_m = 0 := by omega
      rw [this, mul_zero] at hqm; omega
    have hqm_lt : q_m < 2 ^ m - 1 := by
      calc q_m = 1 * q_m := (one_mul q_m).symm
        _ < d * q_m := Nat.mul_lt_mul_of_pos_right hd_gt1 hqm_pos
        _ = 2 ^ m - 1 := hqm.symm
    let u : (GaloisField 2 m)ˣ := g ^ q_m
    refine ⟨(u : GaloisField 2 m), u.ne_zero, ?_, ?_⟩
    · intro h1
      have hdvd : orderOf g ∣ q_m := orderOf_dvd_of_pow_eq_one (Units.ext h1)
      rw [hord] at hdvd
      have := Nat.le_of_dvd hqm_pos hdvd
      omega
    · have hupow : u ^ (2 ^ k - 1) = 1 := by
        calc u ^ (2 ^ k - 1) = g ^ (q_m * (2 ^ k - 1)) := (pow_mul g q_m (2 ^ k - 1)).symm
          _ = g ^ (q_m * (d * q_k)) := by rw [hqk]
          _ = g ^ ((d * q_m) * q_k) := by ring_nf
          _ = g ^ ((2 ^ m - 1) * q_k) := by rw [← hqm]
          _ = (g ^ (2 ^ m - 1)) ^ q_k := pow_mul g (2 ^ m - 1) q_k
          _ = 1 := by rw [← hord, pow_orderOf_eq_one, one_pow]
      simpa [u] using congrArg Units.val hupow

/-- Proposition (Sec. 3, L611–613): for `r ≥ 1` and `m ≥ 1`, `bchGraph (2 ^ r + 1) m` is
triangle-free iff `Nat.gcd r m = 1`. -/
theorem bchGraph_two_pow_add_one_cliqueFree_iff {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (bchGraph (2 ^ r + 1) m).CliqueFree 3 ↔ Nat.gcd r m = 1 := by
  have hn1 : 1 ≤ 2 ^ r + 1 := Nat.succ_le_succ (Nat.zero_le _)
  rw [← not_iff_not, not_bchGraph_cliqueFree_three_iff hn1,
    ← exists_ne_one_pow_two_pow_sub_one_eq_one_iff r m hm]
  constructor <;>
  · rintro ⟨x, hx0, hx1, h⟩
    refine ⟨x, hx0, hx1, ?_⟩
    have hfrob : (x + 1) ^ (2 ^ r) = x ^ (2 ^ r) + 1 := by
      simpa using add_pow_char_pow (p := 2) (n := r) x 1
    have hpow_split : (x + 1) ^ (2 ^ r + 1) = x ^ (2 ^ r + 1) + x ^ (2 ^ r) + x + 1 := by
      calc (x + 1) ^ (2 ^ r + 1) = (x + 1) ^ (2 ^ r) * (x + 1) := pow_succ _ _
        _ = (x ^ (2 ^ r) + 1) * (x + 1) := by rw [hfrob]
        _ = x ^ (2 ^ r) * x + x ^ (2 ^ r) + x + 1 := by ring
        _ = x ^ (2 ^ r + 1) + x ^ (2 ^ r) + x + 1 := by rw [← pow_succ]
    have h2r_pos : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
    have hpow_char : x ^ (2 ^ r) = x ↔ x ^ (2 ^ r - 1) = 1 := by
      have hmul : x ^ (2 ^ r) = x ^ (2 ^ r - 1) * x := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hmul]
      conv_lhs => rhs; rw [← one_mul x]
      exact mul_left_inj' hx0
    have heq_char : (x + 1) ^ (2 ^ r + 1) = x ^ (2 ^ r + 1) + 1 ↔ x ^ (2 ^ r) = x := by
      rw [hpow_split]
      constructor
      · intro heq
        have hrearr : x ^ (2 ^ r + 1) + x ^ (2 ^ r) + x + 1 =
            (x ^ (2 ^ r) + x) + (x ^ (2 ^ r + 1) + 1) := by abel
        rw [hrearr] at heq
        have hsum : x ^ (2 ^ r) + x = 0 := by
          have := congrArg (· + (x ^ (2 ^ r + 1) + 1)) heq
          simpa [add_assoc, CharTwo.add_self_eq_zero] using this
        have := congrArg (· + x) hsum
        simpa [add_assoc, CharTwo.add_self_eq_zero] using this
      · intro heq
        rw [heq, add_assoc (x ^ (2 ^ r + 1)) x x, CharTwo.add_self_eq_zero, add_zero]
    first | exact hpow_char.mp (heq_char.mp h) | exact heq_char.mpr (hpow_char.mpr h)

/-- Proposition (Sec. 3, L631–633): for `r ≥ 2` and `m ≥ 1`, `bchGraph (2 ^ r - 1) m` is
triangle-free iff `Nat.gcd (r - 1) m = 1`. -/
theorem bchGraph_two_pow_sub_one_cliqueFree_iff {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) :
    (bchGraph (2 ^ r - 1) m).CliqueFree 3 ↔ Nat.gcd (r - 1) m = 1 := by
  have h4 : 4 ≤ 2 ^ r := (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hr
  rw [← not_iff_not, not_bchGraph_cliqueFree_three_iff (by omega),
    ← exists_ne_one_pow_two_pow_sub_one_eq_one_iff (r - 1) m hm]
  constructor <;>
  · rintro ⟨x, hx0, hx1, h⟩
    refine ⟨x, hx0, hx1, ?_⟩
    have hx1_ne : x + 1 ≠ 0 := by
      intro h0
      apply hx1
      have := congrArg (· + 1) h0
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this
    have hfrob : (x + 1) ^ (2 ^ r) = x ^ (2 ^ r) + 1 := by
      simpa using add_pow_char_pow (p := 2) (n := r) x 1
    have hmul_ne : x * (x + 1) ≠ 0 := mul_ne_zero hx0 hx1_ne
    have hlhs : (x + 1) ^ (2 ^ r - 1) * (x * (x + 1)) = x ^ (2 ^ r + 1) + x := by
      calc (x + 1) ^ (2 ^ r - 1) * (x * (x + 1))
          = x * ((x + 1) ^ (2 ^ r - 1) * (x + 1)) := by ring
        _ = x * (x + 1) ^ (2 ^ r) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ = x * (x ^ (2 ^ r) + 1) := by rw [hfrob]
        _ = x ^ (2 ^ r) * x + x := by ring
        _ = x ^ (2 ^ r + 1) + x := by rw [← pow_succ]
    have hrhs : (x ^ (2 ^ r - 1) + 1) * (x * (x + 1)) =
        x ^ (2 ^ r + 1) + x ^ (2 ^ r) + x ^ 2 + x := by
      calc (x ^ (2 ^ r - 1) + 1) * (x * (x + 1))
          = (x ^ (2 ^ r - 1) * x) * (x + 1) + x * (x + 1) := by ring
        _ = x ^ (2 ^ r) * (x + 1) + x * (x + 1) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ = x ^ (2 ^ r) * x + x ^ (2 ^ r) + x ^ 2 + x := by ring
        _ = x ^ (2 ^ r + 1) + x ^ (2 ^ r) + x ^ 2 + x := by rw [← pow_succ]
    have hpow2 : (x ^ (2 ^ (r - 1))) ^ 2 = x ^ (2 ^ r) := by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have hsq_eq : x ^ (2 ^ r) = x ^ 2 ↔ x ^ (2 ^ (r - 1)) = x := by
      rw [← hpow2]
      constructor
      · intro hsq
        have hsum : (x ^ (2 ^ (r - 1)) + x) ^ 2 = 0 := by
          have := add_pow_char_pow (p := 2) (n := 1) (x ^ (2 ^ (r - 1))) x
          rw [pow_one] at this
          rw [this, hsq, CharTwo.add_self_eq_zero]
        have hsum0 : x ^ (2 ^ (r - 1)) + x = 0 := (pow_eq_zero_iff (by norm_num)).mp hsum
        have := congrArg (· + x) hsum0
        simpa [add_assoc, CharTwo.add_self_eq_zero] using this
      · intro heq; rw [heq]
    have h2r1_pos : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow (r - 1) 2 (by norm_num)
    have hpow_char : x ^ (2 ^ (r - 1)) = x ↔ x ^ (2 ^ (r - 1) - 1) = 1 := by
      have hmul : x ^ (2 ^ (r - 1)) = x ^ (2 ^ (r - 1) - 1) * x := by
        rw [← pow_succ, Nat.sub_add_cancel h2r1_pos]
      rw [hmul]
      conv_lhs => rhs; rw [← one_mul x]
      exact mul_left_inj' hx0
    have heq_char : (x + 1) ^ (2 ^ r - 1) = x ^ (2 ^ r - 1) + 1 ↔ x ^ (2 ^ r) = x ^ 2 := by
      rw [← mul_left_inj' hmul_ne, hlhs, hrhs]
      constructor
      · intro heq
        have hrearr : x ^ (2 ^ r + 1) + x ^ (2 ^ r) + x ^ 2 + x =
            (x ^ (2 ^ r) + x ^ 2) + (x ^ (2 ^ r + 1) + x) := by abel
        rw [hrearr] at heq
        have hsum : x ^ (2 ^ r) + x ^ 2 = 0 := by
          have := congrArg (· + (x ^ (2 ^ r + 1) + x)) heq
          simpa [add_assoc, CharTwo.add_self_eq_zero] using this.symm
        have := congrArg (· + x ^ 2) hsum
        simpa [add_assoc, CharTwo.add_self_eq_zero] using this
      · intro heq
        rw [heq, add_assoc (x ^ (2 ^ r + 1)) (x ^ 2) (x ^ 2), CharTwo.add_self_eq_zero, add_zero]
    first
    | exact hpow_char.mp (hsq_eq.mp (heq_char.mp h))
    | exact heq_char.mpr (hsq_eq.mpr (hpow_char.mpr h))

end Papers.arxiv_2310_04820
