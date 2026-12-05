module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Farrokhi Derakhshandeh Ghouchan,
   Ali Akbar Yazdan Pour, "Gr\"obner basis and Krull dimension of Lov\'asz-Saks-Sherijver ideal
   associated to a tree", arXiv:2305.18587, https://arxiv.org/abs/2305.18587. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.HomogeneousInitial
public import Papers.arxiv_2305_18587.HilbertSeries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hilbert Series and Face-Count Examples for Paths and Stars

Formalization of the two Section 3 examples of `arXiv:2305.18587v1` (`main.tex:634–668`),
computing the Hilbert series, maximal face cardinality, and exact `f`-vectors of
`treeInitialComplex` for the path `P_n` and star `S_n` under standard Lean axioms.

## Main declarations

- `pathWeight`, `isWeaklyRegular_pathGraph_lssTwoGens`: weighted DegLex order showing the `n - 1`
  LSS edge generators of `P_n` form a homogeneous weakly regular sequence.
- `hilbertSeries_lssTwoIdeal_pathGraph_mul_pow`, `sup_card_treeInitialComplex_pathGraph`,
  `faceCount_treeInitialComplex_pathGraph`: Hilbert series, maximal face cardinality `n + 1`,
  and closed-form `f`-vector for `P_n` (`1 ≤ n`).
- `pairToSumFinset_mem_treeInitialComplex_starGraph_iff`,
  `faceCount_treeInitialComplex_starGraph_zero`, `faceCount_treeInitialComplex_starGraph_one`,
  `faceCount_treeInitialComplex_starGraph_ge_two`: face decomposition and exact `f`-vector for
  the star graph `S_n`.
-/

public section

namespace Papers.arxiv_2305_18587

private lemma toLeft_pairToSumFinset {V : Type*} (A A' : Finset V) :
    (pairToSumFinset A A').toLeft = A := by
  simpa [sumFinsetToPair_def] using congrArg Prod.fst (sumFinsetToPair_pairToSumFinset A A')

private lemma toRight_pairToSumFinset {V : Type*} (A A' : Finset V) :
    (pairToSumFinset A A').toRight = A' := by
  simpa [sumFinsetToPair_def] using congrArg Prod.snd (sumFinsetToPair_pairToSumFinset A A')

private lemma pairToSumFinset_toLeft_toRight {V : Type*} (S : Finset (V ⊕ V)) :
    pairToSumFinset S.toLeft S.toRight = S := by
  simpa [sumFinsetToPair_def] using pairToSumFinset_sumFinsetToPair S

/-! ### 1. Path Graph `P_n`: Regular Sequence, Hilbert Series, and `f`-Vector -/

section PathGraphExample

open scoped MonomialOrder

/-- Vertex-variable weight on `Fin n ⊕ Fin n` assigning weight `v` to `x_v` when `v` is odd and
weight `v` to `y_v` when `v` is even (and `0` otherwise). Under the resulting `weightedDegLex`
monomial order, the LSS edge generators of `P_n` have pairwise coprime leading monomials. -/
def pathWeight (n : ℕ) : Fin n ⊕ Fin n → ℕ
  | Sum.inl v => if Odd v.val then v.val else 0
  | Sum.inr v => if Even v.val then v.val else 0

/-- Definitional equation for `pathWeight`. -/
theorem pathWeight_def (n : ℕ) :
    pathWeight n = fun s ↦ match s with
      | Sum.inl v => if Odd v.val then v.val else 0
      | Sum.inr v => if Even v.val then v.val else 0 := by rfl

/-- Evaluation of `pathWeight` on `Sum.inl v`. -/
@[simp, grind =]
theorem pathWeight_inl (n : ℕ) (v : Fin n) :
    pathWeight n (Sum.inl v) = if Odd v.val then v.val else 0 := by rfl

/-- Evaluation of `pathWeight` on `Sum.inr v`. -/
@[simp, grind =]
theorem pathWeight_inr (n : ℕ) (v : Fin n) :
    pathWeight n (Sum.inr v) = if Even v.val then v.val else 0 := by rfl

private lemma weight_single_add_single {σ : Type*} (w : σ → ℕ) (a b : σ) :
    Finsupp.weight w (Finsupp.single a 1 + Finsupp.single b 1) = w a + w b := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp

private lemma degree_and_monic_lssTwoGen_path {n : ℕ} {K : Type*} [Field K]
    [LinearOrder (Fin n ⊕ Fin n)] (i : Fin (n - 1)) :
    let m := MonomialOrder.weightedDegLex (pathWeight n)
    let u : Fin n := ⟨i.val, by omega⟩
    let v : Fin n := ⟨i.val + 1, by omega⟩
    let side : Fin n → Fin n ⊕ Fin n := if Even i.val then Sum.inl else Sum.inr
    m.degree (lssTwoGen u v : MvPolynomial (Fin n ⊕ Fin n) K) =
        Finsupp.single (side u) 1 + Finsupp.single (side v) 1 ∧
      m.Monic (lssTwoGen u v : MvPolynomial (Fin n ⊕ Fin n) K) := by
  intro m u v side
  have hdegXY : ∀ a b : Fin n ⊕ Fin n,
      m.degree (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n ⊕ Fin n) K) =
        Finsupp.single a 1 + Finsupp.single b 1 := fun a b ↦ by
    rw [m.degree_mul (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _), m.degree_X, m.degree_X]
  rcases Nat.even_or_odd i.val with he | ho
  · have ho1 := he.add_one
    have hlt : m.degree (yVar u * yVar v : MvPolynomial (Fin n ⊕ Fin n) K) ≺[m]
        m.degree (xVar u * xVar v : MvPolynomial (Fin n ⊕ Fin n) K) := by
      rw [xVar_apply, xVar_apply, yVar_apply, yVar_apply, hdegXY, hdegXY,
        MonomialOrder.weightedDegLex_lt_iff]
      refine Or.inl ?_; rw [weight_single_add_single, weight_single_add_single]
      simp [u, v, he, ho1, Nat.not_odd_iff_even.mpr he, Nat.not_even_iff_odd.mpr ho1]
    have hmon : m.Monic (xVar u * xVar v : MvPolynomial (Fin n ⊕ Fin n) K) := by
      rw [xVar_apply, xVar_apply]; exact m.monic_X.mul m.monic_X
    simp only [side, he, ↓reduceIte]
    exact ⟨by rw [lssTwoGen_def, m.degree_add_of_lt hlt, xVar_apply, xVar_apply, hdegXY],
      by rw [lssTwoGen_def]; exact hmon.add_of_lt hlt⟩
  · have he1 := ho.add_one; have hne := Nat.not_even_iff_odd.mpr ho
    have hlt : m.degree (xVar u * xVar v : MvPolynomial (Fin n ⊕ Fin n) K) ≺[m]
        m.degree (yVar u * yVar v : MvPolynomial (Fin n ⊕ Fin n) K) := by
      rw [xVar_apply, xVar_apply, yVar_apply, yVar_apply, hdegXY, hdegXY,
        MonomialOrder.weightedDegLex_lt_iff]
      refine Or.inl ?_; rw [weight_single_add_single, weight_single_add_single]
      simp [u, v, he1, ho, hne, Nat.not_odd_iff_even.mpr he1]
    have hmon : m.Monic (yVar u * yVar v : MvPolynomial (Fin n ⊕ Fin n) K) := by
      rw [yVar_apply, yVar_apply]; exact m.monic_X.mul m.monic_X
    simp only [side, hne, ↓reduceIte]
    exact ⟨by rw [lssTwoGen_def, add_comm, m.degree_add_of_lt hlt, yVar_apply, yVar_apply, hdegXY],
      by rw [lssTwoGen_def, add_comm]; exact hmon.add_of_lt hlt⟩

private lemma mem_support_single_add_single {σ : Type*} {a b x : σ}
    (hx : x ∈ (Finsupp.single a (1 : ℕ) + Finsupp.single b 1).support) : x = a ∨ x = b := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hx
  by_contra h; push Not at h
  rw [Finsupp.single_eq_of_ne h.1, Finsupp.single_eq_of_ne h.2] at hx; exact hx rfl

/-- The `n - 1` consecutive edge generators of `SimpleGraph.pathGraph n` form a weakly regular
sequence in `K[x_0, …, x_{n-1}, y_0, …, y_{n-1}]` generating `lssTwoIdeal (pathGraph n) K`. -/
theorem isWeaklyRegular_pathGraph_lssTwoGens (n : ℕ) (K : Type*) [Field K] :
    let fs := (List.finRange (n - 1)).map fun i ↦
      (lssTwoGen ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ : MvPolynomial (Fin n ⊕ Fin n) K)
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n ⊕ Fin n) K) fs ∧
      Ideal.ofList fs = lssTwoIdeal (SimpleGraph.pathGraph n) K := by
  intro fs
  let _ : LinearOrder (Fin n ⊕ Fin n) :=
    LinearOrder.lift' (Sum.elim (fun i : Fin n ↦ i.val) (fun i : Fin n ↦ n + i.val))
      fun a b h ↦ by
        cases a <;> cases b <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
        · exact congrArg Sum.inl (Fin.ext h)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext (by omega))
  let m : MonomialOrder (Fin n ⊕ Fin n) := MonomialOrder.weightedDegLex (pathWeight n)
  refine ⟨MvPolynomial.isWeaklyRegular_of_pairwise_disjoint_degree_support m ?_ ?_, ?_⟩
  · intro f hf; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    have hmon := (degree_and_monic_lssTwoGen_path (K := K) i).2
    refine ⟨fun h0 ↦ ?_, by rw [hmon.leadingCoeff_eq_one]; exact isUnit_one⟩
    have hc := hmon.leadingCoeff_eq_one; rw [h0, m.leadingCoeff_zero] at hc; exact zero_ne_one hc
  · rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {i j} hij ↦ ?_) (List.pairwise_lt_finRange (n - 1))
    rw [Finset.disjoint_left]; intro z hzi hzj
    rw [(degree_and_monic_lssTwoGen_path (K := K) i).1] at hzi
    rw [(degree_and_monic_lssTwoGen_path (K := K) j).1] at hzj
    rcases mem_support_single_add_single hzi with rfl | rfl <;>
      rcases mem_support_single_add_single hzj with h | h <;>
      (by_cases hi : Even i.val <;> by_cases hj : Even j.val <;>
        simp only [hi, hj, ↓reduceIte] at h)
    all_goals try exact Sum.inl_ne_inr h
    all_goals try exact Sum.inr_ne_inl h
    all_goals
      simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at h
      have hlt : i.val < j.val := hij
      first
      | (rcases hi with ⟨a, ha⟩; rcases hj with ⟨b, hb⟩; omega)
      | (rcases Nat.not_even_iff_odd.mp hi with ⟨a, ha⟩;
          rcases Nat.not_even_iff_odd.mp hj with ⟨b, hb⟩; omega)
  · rw [Ideal.ofList, lssTwoIdeal_def]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro f hf; obtain ⟨i, _, rfl⟩ := List.mem_map.mp (show f ∈ fs from hf)
      exact Ideal.subset_span ⟨⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩,
        SimpleGraph.pathGraph_adj.mpr (Or.inl rfl), rfl⟩
    · rintro f ⟨u, v, huv, rfl⟩
      rcases SimpleGraph.pathGraph_adj.mp huv with h | h
      · exact Ideal.subset_span (List.mem_map.mpr
          ⟨⟨u.val, by omega⟩, List.mem_finRange _, by congr 1; exact Fin.ext h⟩)
      · rw [lssTwoGen_comm]; exact Ideal.subset_span (List.mem_map.mpr
          ⟨⟨v.val, by omega⟩, List.mem_finRange _, by congr 1; exact Fin.ext h⟩)

/-- Fraction-free Hilbert series of the LSS ideal of the path graph `P_n` (`1 ≤ n`):
`Hilb(S / L_{P_n}^K(2), t) * (1 - t)^{n + 1} = (1 + t)^{n - 1}`. -/
theorem hilbertSeries_lssTwoIdeal_pathGraph_mul_pow (n : ℕ) (hn : 1 ≤ n) (K : Type*) [Field K] :
    GradedAlgebra.hilbertSeries K
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Fin n ⊕ Fin n) K)
          (lssTwoIdeal (SimpleGraph.pathGraph n) K)) *
        (1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) =
      (1 + PowerSeries.X) ^ (n - 1) := by
  let fs2 : List (MvPolynomial (Fin n ⊕ Fin n) K × ℕ) := (List.finRange (n - 1)).map fun i ↦
    ((lssTwoGen ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ : MvPolynomial (Fin n ⊕ Fin n) K), 2)
  have hmap : fs2.map Prod.fst = (List.finRange (n - 1)).map fun i ↦
      (lssTwoGen ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ : MvPolynomial (Fin n ⊕ Fin n) K) := by
    simp [fs2]
  have hhom : ∀ p ∈ fs2, p.1.IsHomogeneous p.2 := fun p hp ↦ by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    rw [lssTwoGen_def, xVar_apply, xVar_apply, yVar_apply, yVar_apply]
    exact ((MvPolynomial.isHomogeneous_X (R := K) _).mul
      (MvPolynomial.isHomogeneous_X (R := K) _)).add
      ((MvPolynomial.isHomogeneous_X (R := K) _).mul (MvPolynomial.isHomogeneous_X (R := K) _))
  obtain ⟨hreg, hideal⟩ := isWeaklyRegular_pathGraph_lssTwoGens n K
  have hhilb := MvPolynomial.hilbertSeries_quotient_idealOfList_mul_one_sub_X_pow fs2 hhom
    (hmap ▸ hreg)
  rw [hmap, hideal] at hhilb
  have hcard : Nat.card (Fin n ⊕ Fin n) = (n + 1) + (n - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]; omega
  have hprod : (fs2.map fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod =
      (1 + PowerSeries.X : PowerSeries ℤ) ^ (n - 1) *
        (1 - PowerSeries.X : PowerSeries ℤ) ^ (n - 1) := by
    have hconst : (fs2.map fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)) =
        List.replicate (n - 1) (1 - PowerSeries.X ^ 2 : PowerSeries ℤ) := by
      simp only [fs2, List.map_map]
      change (List.finRange (n - 1)).map (fun _ ↦ (1 - PowerSeries.X ^ 2 : PowerSeries ℤ)) = _
      rw [List.map_const', List.length_finRange]
    rw [hconst, List.prod_replicate, ← mul_pow]; congr 1; ring
  rw [hcard, pow_add, ← mul_assoc, hprod] at hhilb
  have hinvp : (1 - PowerSeries.X : PowerSeries ℤ) ^ (n - 1) *
      PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1 ^ (n - 1) = 1 := by
    rw [← mul_pow, PowerSeries.mul_invOfUnit _ 1 (by simp), one_pow]
  have hmul := congrArg (· * PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1 ^ (n - 1))
    hhilb
  simp only [mul_assoc, hinvp, mul_one] at hmul; exact hmul

private lemma pairToSumFinset_last_univ_mem_pathGraph (n : ℕ) (hn : 1 ≤ n) :
    let hℓ := isAscendingLabeling_pathGraph (by omega : n ≠ 0)
    pairToSumFinset ({⟨n - 1, by omega⟩} : Finset (Fin n)) Finset.univ ∈
      treeInitialComplex (SimpleGraph.pathGraph n) hℓ := by
  intro hℓ; rw [mem_treeInitialComplex_iff, toLeft_pairToSumFinset]
  refine ⟨fun a ha b hb hab ↦ ?_, fun S hS _ ↦ ?_⟩
  · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact (hab (ha.trans hb.symm)).elim
  · rcases mem_pathsStarF_iff.mp (mem_pathsStarOfSet_iff.mp hS) with hE | hP
    · obtain ⟨u, _, _, _, ⟨a, ha, hau, _, _⟩, _⟩ := mem_edgesF_iff.mp hE
      have ha' : a = ⟨n - 1, by omega⟩ := by_contra fun hne ↦ by simp [hne] at ha
      rw [ha'] at hau; have : n - 1 < u.val := hau; omega
    · obtain ⟨u, v, P, hPrime, _⟩ := mem_pathsF_iff.mp hP
      rw [isPathsPrimeF_iff] at hPrime
      have hu_end : u ∈ endX P := (Nat.even_or_odd P.length).elim
        (fun he ↦ by rw [endX_of_even he]; exact Finset.mem_singleton_self u)
        (fun ho ↦ by rw [endX_of_odd ho]; exact Finset.mem_insert_self u {v})
      have hu' : u = ⟨n - 1, by omega⟩ :=
        by_contra fun hne ↦ by have hfu := hPrime.2.2.2.2.2.1 u hu_end; simp [hne] at hfu
      have huv := hPrime.2.1; rw [hu'] at huv; have : n - 1 < v.val := huv; omega

/-- The maximal face cardinality of `treeInitialComplex (SimpleGraph.pathGraph n)` is `n + 1`
for every `1 ≤ n`. -/
theorem sup_card_treeInitialComplex_pathGraph (n : ℕ) (hn : 1 ≤ n) :
    let hℓ := isAscendingLabeling_pathGraph (by omega : n ≠ 0)
    (treeInitialComplex (SimpleGraph.pathGraph n) hℓ).facesFinset.sup Finset.card = n + 1 := by
  intro hℓ; set Δ := treeInitialComplex (SimpleGraph.pathGraph n) hℓ
  set d := Δ.facesFinset.sup Finset.card
  have hge : n + 1 ≤ d := by
    have hc : (pairToSumFinset ({⟨n - 1, by omega⟩} : Finset (Fin n)) Finset.univ).card = n + 1 :=
      by rw [card_pairToSumFinset, Finset.card_singleton, Finset.card_univ, Fintype.card_fin]; omega
    exact hc ▸ Finset.le_sup (f := Finset.card)
      (LowerSet.mem_facesFinset.mpr (pairToSumFinset_last_univ_mem_pathGraph n hn))
  refine le_antisymm ?_ hge; by_contra hgt; push Not at hgt
  have hcard_le : ∀ σ ∈ Δ, σ.card ≤ d := fun σ hσ ↦ Finset.le_sup (LowerSet.mem_facesFinset.mpr hσ)
  have h1 := hilbertSeries_lssTwoIdeal_pathGraph_mul_pow n hn ℚ
  rw [hilbertSeries_lssTwoIdeal_eq_stanleyReisner ℚ hℓ] at h1
  have h2 := congrArg (· * (1 - PowerSeries.X : PowerSeries ℤ) ^ (d - (n + 1))) h1
  rw [mul_assoc, ← pow_add, show (n + 1) + (d - (n + 1)) = d by omega,
    MvPolynomial.hilbertSeries_stanleyReisnerRing_mul_one_sub_X_pow_eq_sum_hVector ℚ Δ hcard_le]
    at h2
  let p₁ : Polynomial ℤ :=
    ∑ j ∈ Finset.range (d + 1), (Δ.hVector d j : Polynomial ℤ) * Polynomial.X ^ j
  let p₂ : Polynomial ℤ :=
    (1 + Polynomial.X : Polynomial ℤ) ^ (n - 1) * (1 - Polynomial.X) ^ (d - (n + 1))
  have hp_eq : p₁ = p₂ := Polynomial.coe_inj.mp (by
    have hc1 : (p₁ : PowerSeries ℤ) =
        ∑ j ∈ Finset.range (d + 1), (Δ.hVector d j : PowerSeries ℤ) * PowerSeries.X ^ j := by
      change Polynomial.coeToPowerSeries.ringHom p₁ = _
      simp only [p₁, map_sum, map_mul, map_intCast, map_pow]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show Polynomial.coeToPowerSeries.ringHom (Polynomial.X : Polynomial ℤ) =
          PowerSeries.X from Polynomial.coe_X]
    have hc2 : (p₂ : PowerSeries ℤ) =
        (1 + PowerSeries.X : PowerSeries ℤ) ^ (n - 1) * (1 - PowerSeries.X) ^ (d - (n + 1)) := by
      change Polynomial.coeToPowerSeries.ringHom p₂ = _; simp [p₂, Polynomial.coe_X]
    rw [hc1, hc2]; exact h2)
  have heval := congrArg (Polynomial.eval (1 : ℤ)) hp_eq
  have hsum_pos := MvPolynomial.sum_hVector_dim_pos_of_ne_bot (treeInitialComplex_ne_bot hℓ)
  have hsum : ∑ j ∈ Finset.range (d + 1), Δ.hVector d j = (Δ.faceCount d : ℤ) := hsum_pos.1
  have hpos : 0 < Δ.faceCount d := hsum_pos.2
  have he1 : p₁.eval 1 = (Δ.faceCount d : ℤ) := by
    change Polynomial.evalRingHom (1 : ℤ) p₁ = _; simp [p₁, map_sum, hsum]
  have he2 : p₂.eval 1 = 0 := by simp [p₂, zero_pow (by omega : d - (n + 1) ≠ 0)]
  rw [he1, he2] at heval; omega

/-- Closed-form `f`-vector of `treeInitialComplex (SimpleGraph.pathGraph n)` (`main.tex:645`):
`faceCount i = ∑ k ≤ i, (n + 1 - k).choose (i - k) * (n - 1).choose k` for `1 ≤ n`, `i ≤ n + 1`. -/
theorem faceCount_treeInitialComplex_pathGraph (n : ℕ) (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ n + 1) :
    let hℓ := isAscendingLabeling_pathGraph (by omega : n ≠ 0)
    (treeInitialComplex (SimpleGraph.pathGraph n) hℓ).faceCount i =
      ∑ k ∈ Finset.range (i + 1), (n + 1 - k).choose (i - k) * (n - 1).choose k := by
  intro hℓ; set Δ := treeInitialComplex (SimpleGraph.pathGraph n) hℓ
  have hcard : ∀ σ ∈ Δ, σ.card ≤ n + 1 := fun σ hσ ↦
    sup_card_treeInitialComplex_pathGraph n hn ▸ Finset.le_sup (LowerSet.mem_facesFinset.mpr hσ)
  have hhvec : ∀ k ≤ n + 1, Δ.hVector (n + 1) k = ((n - 1).choose k : ℤ) := fun k hk ↦ by
    have hc := MvPolynomial.coeff_hilbertSeries_stanleyReisnerRing_mul_one_sub_X_pow ℚ Δ hcard k
    simp only [hk, ↓reduceIte] at hc
    rw [← hc, ← hilbertSeries_lssTwoIdeal_eq_stanleyReisner ℚ hℓ,
      hilbertSeries_lssTwoIdeal_pathGraph_mul_pow n hn ℚ,
      show (1 + PowerSeries.X : PowerSeries ℤ) ^ (n - 1) =
        (((Polynomial.X + 1 : Polynomial ℤ) ^ (n - 1) : Polynomial ℤ) : PowerSeries ℤ) by
          simp [add_comm],
      Polynomial.coeff_coe, Polynomial.coeff_X_add_one_pow]
  have hcast : (Δ.faceCount i : ℤ) =
      ((∑ k ∈ Finset.range (i + 1), (n + 1 - k).choose (i - k) * (n - 1).choose k : ℕ) : ℤ) := by
    rw [Δ.faceCount_eq_sum_hVector hi, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [hhvec k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hi), Nat.cast_mul]
  exact_mod_cast hcast

end PathGraphExample

/-! ### 2. Star Graph `S_n`: Face Characterization and Exact `f`-Vector -/

section StarGraphExample

private lemma starGraph_edgesF_empty (n : ℕ) [NeZero n] (f : Fin n → Fin 2) :
    edgesF (SimpleGraph.starGraph (0 : Fin n)) f = ∅ := by
  ext S; simp only [mem_edgesF_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
  rintro u v hadj huv ⟨a, _, hau, _, _⟩ _
  rcases (SimpleGraph.starGraph_adj.mp hadj).2 with rfl | rfl
  · exact Fin.not_lt_zero a hau
  · exact Fin.not_lt_zero u huv

private lemma starGraph_pathsF_mem_iff (n : ℕ) [NeZero n] (A : Finset (Fin n))
    (S : Finset (Fin n)) :
    S ∈ pathsF (SimpleGraph.starGraph (0 : Fin n)) (fun i ↦ if i ∈ A then 0 else 1) ↔
      0 ∉ A ∧ ∃ u ∈ A, ∃ v : Fin n, u < v ∧ S = {0, v} := by
  let T := SimpleGraph.starGraph (0 : Fin n); rw [mem_pathsF_iff]
  constructor
  · rintro ⟨u, v, P, hPrime, rfl⟩
    obtain ⟨hpath, huv, hfmin, hmin_u, hmin_v, hend, _⟩ := isPathsPrimeF_iff.mp hPrime
    have hP2 : ∃ w : Fin n, P.length = 2 ∧ P.support = [u, w, v] ∧ T.Adj u w ∧ T.Adj w v := by
      cases P with
      | nil => exact absurd rfl (ne_of_lt huv)
      | @cons _ w _ h1 P1 => cases P1 with
        | nil =>
          have hm := walkMinVertex_mem_support (SimpleGraph.Walk.cons h1 .nil)
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hm
          exact hm.elim (absurd · hmin_u) (absurd · hmin_v)
        | @cons _ w2 _ h2 P2 => cases P2 with
          | nil => exact ⟨w, rfl, rfl, h1, h2⟩
          | @cons _ w3 _ h3 P3 =>
            exfalso; have hnd := hpath.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
            have hw0 : w = 0 := by_contra fun hw_ne0 ↦ hnd.1.2.1
              (((SimpleGraph.starGraph_adj.mp h1).2.resolve_right hw_ne0).trans
                ((SimpleGraph.starGraph_adj.mp h2).2.resolve_left hw_ne0).symm)
            exact (SimpleGraph.starGraph_adj.mp h3).2.elim (fun h ↦ hnd.2.1.1 (hw0.trans h.symm))
              (fun h ↦ hnd.2.1.2 (hw0.trans h.symm ▸ P3.start_mem_support))
    obtain ⟨w, hlen, hsupp, h1, h2⟩ := hP2
    have hnd := hpath.support_nodup; rw [hsupp] at hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hw0 : w = 0 := by_contra fun hw_ne0 ↦ hnd.1.2
      (((SimpleGraph.starGraph_adj.mp h1).2.resolve_right hw_ne0).trans
        ((SimpleGraph.starGraph_adj.mp h2).2.resolve_left hw_ne0).symm)
    have hmin0 : walkMinVertex P = 0 :=
      ((eq_walkMinVertex_iff P).mpr ⟨by rw [hsupp, hw0]; simp, fun x _ ↦ Fin.zero_le x⟩).symm
    have h0_not_A : 0 ∉ A := fun h0A ↦ by rw [hmin0] at hfmin; simp [h0A] at hfmin
    have huA : u ∈ A := by_contra fun h ↦ by
      have hfu := hend u (by rw [endX_of_even (hlen ▸ even_two)]; exact Finset.mem_singleton_self u)
      simp [h] at hfu
    refine ⟨h0_not_A, u, huA, v, huv, ?_⟩
    rw [endX_of_even (hlen ▸ even_two)]; ext x
    simp only [Finset.mem_sdiff, List.mem_toFinset, hsupp, hw0, List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_singleton, Finset.mem_insert]
    exact ⟨by rintro ⟨rfl | rfl | rfl, hx⟩; exacts [absurd rfl hx, Or.inl rfl, Or.inr rfl],
      by rintro (rfl | rfl); exacts [⟨Or.inr (Or.inl rfl), Ne.symm (hw0 ▸ hnd.1.1)⟩,
        ⟨Or.inr (Or.inr rfl), Ne.symm hnd.1.2⟩]⟩
  · rintro ⟨h0A, u, huA, v, huv, rfl⟩
    have hu0 : u ≠ 0 := fun h ↦ h0A (h ▸ huA)
    have hv0 : v ≠ 0 := fun h ↦ by rw [h] at huv; exact Fin.not_lt_zero u huv
    let P : T.Walk u v := SimpleGraph.Walk.cons (SimpleGraph.starGraph_adj.mpr ⟨hu0, Or.inr rfl⟩)
      (SimpleGraph.Walk.cons (SimpleGraph.starGraph_adj.mpr ⟨hv0.symm, Or.inl rfl⟩) .nil)
    have hsupp : P.support = [u, 0, v] := rfl
    have hlen : P.length = 2 := rfl
    have hpath : P.IsPath :=
      SimpleGraph.Walk.IsPath.mk' (by rw [hsupp]; simp [hu0, hv0.symm, huv.ne])
    have hmin0 : walkMinVertex P = 0 :=
      ((eq_walkMinVertex_iff P).mpr ⟨by rw [hsupp]; simp, fun x _ ↦ Fin.zero_le x⟩).symm
    refine ⟨u, v, P, isPathsPrimeF_iff.mpr ⟨hpath, huv, by rw [hmin0]; simp [h0A],
      by rw [hmin0]; exact hu0.symm, by rw [hmin0]; exact hv0.symm, fun w hw ↦ by
        rw [endX_of_even (hlen ▸ even_two), Finset.mem_singleton] at hw; rw [hw]; simp [huA],
      fun i _ hi2 ↦ by rw [hlen] at hi2; omega⟩, ?_⟩
    rw [endX_of_even (hlen ▸ even_two)]; ext x
    simp only [Finset.mem_sdiff, List.mem_toFinset, hsupp, List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_singleton, Finset.mem_insert]
    exact ⟨by rintro (rfl | rfl); exacts [⟨Or.inr (Or.inl rfl), hu0.symm⟩,
        ⟨Or.inr (Or.inr rfl), ne_of_gt huv⟩],
      by rintro ⟨rfl | rfl | rfl, hx⟩; exacts [absurd rfl hx, Or.inl rfl, Or.inr rfl]⟩

/-- Explicit combinatorial characterization of faces of `treeInitialComplex` for the star graph
`S_n` with center `0` (`main.tex:647–656`). -/
theorem pairToSumFinset_mem_treeInitialComplex_starGraph_iff (n : ℕ) [NeZero n]
    (A A' : Finset (Fin n)) :
    let hℓ := isAscendingLabeling_starGraph n
    pairToSumFinset A A' ∈ treeInitialComplex (SimpleGraph.starGraph (0 : Fin n)) hℓ ↔
      (A = ∅) ∨ (A = {0}) ∨
        (0 ∉ A ∧ A.Nonempty ∧ (0 ∉ A' ∨ (0 ∈ A' ∧ ∀ a ∈ A, A' ⊆ Finset.Iic a))) := by
  intro hℓ
  rw [mem_treeInitialComplex_iff, toLeft_pairToSumFinset, toRight_pairToSumFinset]
  have hindep : (SimpleGraph.starGraph (0 : Fin n)).IsIndepSet (A : Set (Fin n)) ↔
      A = ∅ ∨ A = {0} ∨ (0 ∉ A ∧ A.Nonempty) := by
    constructor
    · intro h
      by_cases h0 : 0 ∈ A
      · refine Or.inr (Or.inl (Finset.ext fun x ↦ ?_)); simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ by_contra fun hx0 ↦ h h0 hx (Ne.symm hx0)
          (SimpleGraph.starGraph_adj.mpr ⟨Ne.symm hx0, Or.inl rfl⟩), fun hx ↦ hx ▸ h0⟩
      · exact (A.eq_empty_or_nonempty).imp id (fun hne ↦ Or.inr ⟨h0, hne⟩)
    · rintro (rfl | rfl | ⟨h0, _⟩)
      · intro a ha; simp at ha
      · intro a ha b hb hab; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        exact (hab (ha.trans hb.symm)).elim
      · intro a ha b hb _ hadj
        exact (SimpleGraph.starGraph_adj.mp hadj).2.elim (fun h ↦ h0 (h ▸ ha)) (fun h ↦ h0 (h ▸ hb))
  have hpaths :
      (∀ P ∈ pathsStarOfSet (SimpleGraph.starGraph (0 : Fin n)) A, ¬ P ⊆ A') ↔
        (0 ∉ A → 0 ∉ A' ∨ (0 ∈ A' ∧ ∀ a ∈ A, A' ⊆ Finset.Iic a)) := by
    simp only [mem_pathsStarOfSet_iff, mem_pathsStarF_iff, starGraph_edgesF_empty,
      Finset.notMem_empty, false_or, starGraph_pathsF_mem_iff]
    constructor
    · intro h h0A
      by_cases h0A' : 0 ∈ A'
      · refine Or.inr ⟨h0A', fun a ha x hx ↦ Finset.mem_Iic.mpr (by_contra fun hlt ↦ ?_)⟩
        push Not at hlt
        exact h {0, x} ⟨h0A, a, ha, x, hlt, rfl⟩
          (Finset.insert_subset_iff.mpr ⟨h0A', Finset.singleton_subset_iff.mpr hx⟩)
      · exact Or.inl h0A'
    · rintro h _ ⟨h0A, u, huA, v, huv, rfl⟩ hsub
      rcases h h0A with hnot | ⟨_, hle⟩
      · exact hnot (hsub (Finset.mem_insert_self 0 {v}))
      · exact not_le_of_gt huv (Finset.mem_Iic.mp (hle u huA
          (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))))
  rw [hindep, hpaths]
  constructor
  · rintro ⟨rfl | rfl | ⟨h0, hne⟩, hp⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨h0, hne, hp h0⟩)
  · rintro (rfl | rfl | ⟨h0, hne, hc⟩)
    · exact ⟨Or.inl rfl, fun _ ↦ (em (0 ∈ A')).elim
        (fun h ↦ Or.inr ⟨h, fun _ ha ↦ (Finset.notMem_empty _ ha).elim⟩) Or.inl⟩
    · exact ⟨Or.inr (Or.inl rfl), fun h ↦ absurd (Finset.mem_singleton_self 0) h⟩
    · exact ⟨Or.inr (Or.inr ⟨h0, hne⟩), fun _ ↦ hc⟩

private lemma mem_treeInitialComplex_starGraph_iff (n : ℕ) [NeZero n]
    (S : Finset (Fin n ⊕ Fin n)) :
    S ∈ treeInitialComplex (SimpleGraph.starGraph (0 : Fin n)) (isAscendingLabeling_starGraph n) ↔
      (S.toLeft = ∅) ∨ (S.toLeft = {0}) ∨
        (0 ∉ S.toLeft ∧ S.toLeft.Nonempty ∧
          (0 ∉ S.toRight ∨ (0 ∈ S.toRight ∧ ∀ a ∈ S.toLeft, S.toRight ⊆ Finset.Iic a))) := by
  conv_lhs => rw [← pairToSumFinset_toLeft_toRight S]
  exact pairToSumFinset_mem_treeInitialComplex_starGraph_iff n S.toLeft S.toRight

/-- The `0`-th face count of `treeInitialComplex (SimpleGraph.starGraph (0 : Fin n))` is `1`. -/
theorem faceCount_treeInitialComplex_starGraph_zero (n : ℕ) [NeZero n] :
    (treeInitialComplex (SimpleGraph.starGraph (0 : Fin n))
      (isAscendingLabeling_starGraph n)).faceCount 0 = 1 :=
  LowerSet.faceCount_zero_of_ne_bot (treeInitialComplex_ne_bot (isAscendingLabeling_starGraph n))

/-- The `1`-st face count of `treeInitialComplex (SimpleGraph.starGraph (0 : Fin n))` is `2 * n`.
-/
theorem faceCount_treeInitialComplex_starGraph_one (n : ℕ) [NeZero n] :
    (treeInitialComplex (SimpleGraph.starGraph (0 : Fin n))
      (isAscendingLabeling_starGraph n)).faceCount 1 = 2 * n := by
  let Δ := treeInitialComplex (SimpleGraph.starGraph (0 : Fin n)) (isAscendingLabeling_starGraph n)
  have heq : Δ.facesOfCard 1 = (Finset.univ : Finset (Fin n ⊕ Fin n)).powersetCard 1 := by
    ext S; simp only [LowerSet.mem_facesOfCard, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, and_iff_right_iff_imp]
    intro hcard; obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    rcases x with v | v
    · have hS : ({Sum.inl v} : Finset (Fin n ⊕ Fin n)) = pairToSumFinset {v} ∅ := by
        ext z; cases z <;> simp [pairToSumFinset_def]
      rw [hS]; refine (pairToSumFinset_mem_treeInitialComplex_starGraph_iff n {v} ∅).mpr ?_
      by_cases hv : v = 0
      · exact Or.inr (Or.inl (by simp [hv]))
      · exact Or.inr (Or.inr ⟨by simp [Ne.symm hv], Finset.singleton_nonempty v, Or.inl (by simp)⟩)
    · have hS : ({Sum.inr v} : Finset (Fin n ⊕ Fin n)) = pairToSumFinset ∅ {v} := by
        ext z; cases z <;> simp [pairToSumFinset_def]
      rw [hS]; exact (pairToSumFinset_mem_treeInitialComplex_starGraph_iff n ∅ {v}).mpr (Or.inl rfl)
  rw [LowerSet.faceCount_def, heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, Nat.choose_one_right, two_mul]

private lemma card_pointedSubsets (n : ℕ) [NeZero n] (k : ℕ) :
    (((Finset.univ.erase (0 : Fin n)).powersetCard k).biUnion
      fun V ↦ V.image fun m ↦ (V, m)).card = k * (n - 1).choose k := by
  let E : Finset (Fin n) := Finset.univ.erase 0
  rw [Finset.card_biUnion]
  · have hsum : ∀ V ∈ E.powersetCard k, (V.image fun m ↦ (V, m)).card = k := fun V hV ↦ by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        (Finset.mem_powersetCard.mp hV).2]
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      show E.card = n - 1 by simp [E, Finset.card_erase_of_mem, Fintype.card_fin], mul_comm]
  · intro V₁ _ V₂ _ hne
    change Disjoint (V₁.image fun m ↦ (V₁, m)) (V₂.image fun m ↦ (V₂, m))
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hp2
    exact hne (Prod.mk.inj h).1.symm

private lemma mem_pointedSubsets_iff {n : ℕ} [NeZero n] {k : ℕ} {V : Finset (Fin n)} {m : Fin n} :
    (V, m) ∈ ((Finset.univ.erase (0 : Fin n)).powersetCard k).biUnion
      (fun W ↦ W.image fun x ↦ (W, x)) ↔ 0 ∉ V ∧ V.card = k ∧ m ∈ V := by
  simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨W, ⟨hWE, hWc⟩, x, hxW, rfl, rfl⟩
    exact ⟨fun h ↦ (Finset.mem_erase.mp (hWE h)).1 rfl, hWc, hxW⟩
  · rintro ⟨h0V, hVc, hmV⟩
    exact ⟨V, ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ h0V (h ▸ hx), Finset.mem_univ x⟩, hVc⟩,
      m, hmV, rfl, rfl⟩

private lemma starCaseC2_le {n : ℕ} [NeZero n] {S : Finset (Fin n ⊕ Fin n)}
    (hmem : S ∈ treeInitialComplex (SimpleGraph.starGraph (0 : Fin n))
      (isAscendingLabeling_starGraph n))
    (h0L : 0 ∉ S.toLeft) (hne : S.toLeft.Nonempty) (h0R : 0 ∈ S.toRight) :
    ∀ a ∈ S.toLeft, S.toRight ⊆ Finset.Iic a := by
  rcases (mem_treeInitialComplex_starGraph_iff n S).mp hmem with hE | h0 | ⟨_, _, h0R' | ⟨_, h⟩⟩
  · exact absurd hE hne.ne_empty
  · exact absurd (h0 ▸ Finset.mem_singleton_self 0) h0L
  · exact absurd h0R h0R'
  · exact h

private lemma card_starCase_const (n : ℕ) [NeZero n] {A₀ : Finset (Fin n)}
    (hA₀ : A₀ = ∅ ∨ A₀ = {0}) {i j : ℕ} (hij : A₀.card + j = i) :
    ((treeInitialComplex (SimpleGraph.starGraph (0 : Fin n))
        (isAscendingLabeling_starGraph n)).facesOfCard i |>.filter fun S ↦ S.toLeft = A₀).card =
      n.choose j := by
  have heq :
      ((treeInitialComplex (SimpleGraph.starGraph (0 : Fin n))
          (isAscendingLabeling_starGraph n)).facesOfCard i |>.filter fun S ↦ S.toLeft = A₀) =
        ((Finset.univ : Finset (Fin n)).powersetCard j).image (pairToSumFinset A₀) := by
    ext S; simp only [Finset.mem_filter, LowerSet.mem_facesOfCard,
      mem_treeInitialComplex_starGraph_iff, Finset.mem_image, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    refine ⟨fun ⟨⟨_, hc⟩, hL⟩ ↦ ?_, ?_⟩
    · have hS := pairToSumFinset_toLeft_toRight S; rw [hL] at hS
      refine ⟨S.toRight, ?_, hS⟩; rw [← hS, card_pairToSumFinset] at hc; omega
    · rintro ⟨A', hc, rfl⟩
      rw [toLeft_pairToSumFinset, card_pairToSumFinset]
      exact ⟨⟨hA₀.imp id Or.inl, by omega⟩, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (pairToSumFinset_inj.mp h).2),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_starCaseC1_add (n : ℕ) [NeZero n] (i : ℕ) :
    ((treeInitialComplex (SimpleGraph.starGraph (0 : Fin n))
        (isAscendingLabeling_starGraph n)).facesOfCard i |>.filter fun S ↦
          0 ∉ S.toLeft ∧ S.toLeft.Nonempty ∧ 0 ∉ S.toRight).card + (n - 1).choose i =
      (2 * n - 2).choose i := by
  let E : Finset (Fin n) := Finset.univ.erase 0
  let S₁ := (treeInitialComplex (SimpleGraph.starGraph (0 : Fin n))
      (isAscendingLabeling_starGraph n)).facesOfCard i |>.filter fun S ↦
        0 ∉ S.toLeft ∧ S.toLeft.Nonempty ∧ 0 ∉ S.toRight
  let S₀ := (E.powersetCard i).image (pairToSumFinset ∅)
  have hdisj : Disjoint S₁ S₀ := Finset.disjoint_left.mpr fun S h1 h0 ↦ by
    obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp h0
    have hne := (Finset.mem_filter.mp h1).2.2.1
    rw [toLeft_pairToSumFinset] at hne; exact Finset.not_nonempty_empty hne
  have hunion : S₁ ∪ S₀ = (E.disjSum E).powersetCard i := by
    ext S; simp only [Finset.mem_union, S₁, S₀, Finset.mem_filter, LowerSet.mem_facesOfCard,
      mem_treeInitialComplex_starGraph_iff, Finset.mem_image, Finset.mem_powersetCard]
    have hsub_iff : S ⊆ E.disjSum E ↔ 0 ∉ S.toLeft ∧ 0 ∉ S.toRight := by
      simp only [Finset.subset_iff, Finset.mem_disjSum, E, Finset.mem_erase, Finset.mem_univ,
        and_true, Finset.mem_toLeft, Finset.mem_toRight]
      refine ⟨fun h ↦ ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩, fun ⟨hL, hR⟩ x hx ↦ ?_⟩
      · rcases h h0 with ⟨_, ha, h'⟩ | ⟨_, _, h'⟩ <;> [exact ha (Sum.inl.inj h'); cases h']
      · rcases h h0 with ⟨_, _, h'⟩ | ⟨_, hb, h'⟩ <;> [cases h'; exact hb (Sum.inr.inj h')]
      · rcases x with v | v
        · exact Or.inl ⟨v, fun hv ↦ hL (hv ▸ hx), rfl⟩
        · exact Or.inr ⟨v, fun hv ↦ hR (hv ▸ hx), rfl⟩
    rw [hsub_iff]
    constructor
    · rintro (⟨⟨_, hc⟩, h0L, _, h0R⟩ | ⟨A', ⟨hA'E, hc⟩, rfl⟩)
      · exact ⟨⟨h0L, h0R⟩, hc⟩
      · rw [toLeft_pairToSumFinset, toRight_pairToSumFinset, card_pairToSumFinset,
          Finset.card_empty, zero_add]
        exact ⟨⟨Finset.notMem_empty 0, fun h0 ↦ (Finset.mem_erase.mp (hA'E h0)).1 rfl⟩, hc⟩
    · rintro ⟨⟨h0L, h0R⟩, hc⟩
      rcases S.toLeft.eq_empty_or_nonempty with hL | hne
      · have hS := pairToSumFinset_toLeft_toRight S; rw [hL] at hS
        refine Or.inr ⟨S.toRight, ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ h0R (h ▸ hx),
          Finset.mem_univ x⟩, ?_⟩, hS⟩
        rw [← hS, card_pairToSumFinset, Finset.card_empty, zero_add] at hc; exact hc
      · exact Or.inl ⟨⟨Or.inr (Or.inr ⟨h0L, hne, Or.inl h0R⟩), hc⟩, h0L, hne, h0R⟩
  have hE : E.card = n - 1 := by simp [E, Finset.card_erase_of_mem, Fintype.card_fin]
  have hS0 : S₀.card = (n - 1).choose i := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (pairToSumFinset_inj.mp h).2),
      Finset.card_powersetCard, hE]
  have htot : ((E.disjSum E).powersetCard i).card = (2 * n - 2).choose i := by
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [Finset.card_powersetCard, Finset.card_disjSum, hE,
      show n - 1 + (n - 1) = 2 * n - 2 by omega]
  rw [← hS0, ← Finset.card_union_of_disjoint hdisj, hunion, htot]

private lemma card_starCaseC2 (n : ℕ) [NeZero n] {i : ℕ} (hi : 2 ≤ i) (strict : Bool) :
    let k := if strict then i - 1 else i - 2
    ((treeInitialComplex (SimpleGraph.starGraph (0 : Fin n))
        (isAscendingLabeling_starGraph n)).facesOfCard i |>.filter fun S ↦
          0 ∉ S.toLeft ∧ S.toLeft.Nonempty ∧ 0 ∈ S.toRight ∧
            if strict then Disjoint S.toLeft S.toRight else ¬ Disjoint S.toLeft S.toRight).card =
      k * (n - 1).choose k := by
  intro k
  let r : Fin n → Fin n → Prop := fun m x ↦ if strict then x < m else x ≤ m
  have : ∀ m, DecidablePred (r m) := fun m ↦ by cases strict <;> dsimp [r] <;> infer_instance
  have hu : ∀ (U : Finset (Fin n)) (m : Fin n), U.filter (m ≤ ·) ∪ U.filter (r m) = U := by
    intro U m; ext z; simp only [Finset.mem_union, Finset.mem_filter, r]
    cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨fun h ↦ h.elim And.left And.left, fun hz ↦ (le_total m z).imp (⟨hz, ·⟩) (⟨hz, ·⟩)⟩
    · exact ⟨fun h ↦ h.elim And.left And.left, fun hz ↦ (le_or_gt m z).imp (⟨hz, ·⟩) (⟨hz, ·⟩)⟩
  rw [← card_pointedSubsets n k]; symm
  refine Finset.card_bij
    (fun p _ ↦ pairToSumFinset ((insert 0 p.1).filter (p.2 ≤ ·)) ((insert 0 p.1).filter (r p.2)))
    ?_ ?_ ?_
  · rintro ⟨V, m⟩ hp; obtain ⟨h0V, hVc, hmV⟩ := mem_pointedSubsets_iff.mp hp
    have hm0 : m ≠ 0 := fun h ↦ h0V (h ▸ hmV)
    set A := (insert 0 V).filter (m ≤ ·); set A' := (insert 0 V).filter (r m)
    have h0A : 0 ∉ A := by
      simp only [A, Finset.mem_filter, not_and]
      exact fun _ ↦ not_le_of_gt (Fin.pos_iff_ne_zero.mpr hm0)
    have hmA : m ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hmV, le_refl m⟩
    have hAne : A.Nonempty := ⟨m, hmA⟩
    have h0A' : 0 ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 V, by
      cases strict <;> simp [r, Fin.pos_iff_ne_zero.mpr hm0]⟩
    have hsub : ∀ a ∈ A, A' ⊆ Finset.Iic a := fun a ha x hx ↦ Finset.mem_Iic.mpr (by
      have h := (Finset.mem_filter.mp hx).2
      have hxm : x ≤ m := by
        cases strict <;> simp only [r, ↓reduceIte] at h
        · exact h
        · exact le_of_lt h
      exact hxm.trans (Finset.mem_filter.mp ha).2)
    have hcond : (if strict then Disjoint A A' else ¬ Disjoint A A') ∧
        (pairToSumFinset A A').card = i := by
      cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte, k] at hVc ⊢
      · have hmA' : m ∈ A' := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hmV, by simp [r]⟩
        have hinter : A ∩ A' = {m} := by
          ext x; simp only [Finset.mem_inter, A, A', Finset.mem_filter, r, Bool.false_eq_true,
            ↓reduceIte, Finset.mem_singleton]
          exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ le_antisymm h2 h1, fun hx ↦ by
            rw [hx]; exact ⟨⟨Finset.mem_insert_of_mem hmV, le_refl m⟩,
              ⟨Finset.mem_insert_of_mem hmV, le_refl m⟩⟩⟩
        refine ⟨Finset.not_disjoint_iff.mpr ⟨m, hmA, hmA'⟩, ?_⟩
        rw [card_pairToSumFinset, ← Finset.card_union_add_card_inter, hu, hinter,
          Finset.card_singleton, Finset.card_insert_of_notMem h0V, hVc]; omega
      · have hdisj : Disjoint A A' := Finset.disjoint_left.mpr fun _ h1 h2 ↦
          not_le_of_gt (by simpa [r] using (Finset.mem_filter.mp h2).2) (Finset.mem_filter.mp h1).2
        refine ⟨hdisj, ?_⟩
        rw [card_pairToSumFinset, ← Finset.card_union_of_disjoint hdisj, hu,
          Finset.card_insert_of_notMem h0V, hVc]; omega
    refine Finset.mem_filter.mpr ⟨LowerSet.mem_facesOfCard.mpr
      ⟨(pairToSumFinset_mem_treeInitialComplex_starGraph_iff n A A').mpr
        (Or.inr (Or.inr ⟨h0A, hAne, Or.inr ⟨h0A', hsub⟩⟩)), hcond.2⟩,
      by rw [toLeft_pairToSumFinset]; exact h0A, by rw [toLeft_pairToSumFinset]; exact hAne,
      by rw [toRight_pairToSumFinset]; exact h0A', ?_⟩
    rw [toLeft_pairToSumFinset, toRight_pairToSumFinset]; exact hcond.1
  · rintro ⟨V₁, m₁⟩ hp1 ⟨V₂, m₂⟩ hp2 heq
    obtain ⟨hA, hA'⟩ := pairToSumFinset_inj.mp heq
    obtain ⟨h0V1, _, hmV1⟩ := mem_pointedSubsets_iff.mp hp1
    obtain ⟨h0V2, _, hmV2⟩ := mem_pointedSubsets_iff.mp hp2
    have hV : V₁ = V₂ := by
      rw [← Finset.erase_insert h0V1, ← Finset.erase_insert h0V2,
        ← hu (insert 0 V₁) m₁, ← hu (insert 0 V₂) m₂, hA, hA']
    have hm1 : m₁ ∈ (insert 0 V₁).filter (m₁ ≤ ·) :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hmV1, le_refl m₁⟩
    have hm2 : m₂ ∈ (insert 0 V₂).filter (m₂ ≤ ·) :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hmV2, le_refl m₂⟩
    exact Prod.ext hV (le_antisymm (Finset.mem_filter.mp (hA ▸ hm2)).2
      (Finset.mem_filter.mp (hA ▸ hm1)).2)
  · intro S hS; obtain ⟨hfc, h0L, hne, h0R, hcond⟩ := Finset.mem_filter.mp hS
    have hle := starCaseC2_le (LowerSet.mem_facesOfCard.mp hfc).1 h0L hne h0R
    let m := S.toLeft.min' hne; have hmL : m ∈ S.toLeft := Finset.min'_mem _ _
    have hcardS : S.toLeft.card + S.toRight.card = i := by
      rw [← card_pairToSumFinset, pairToSumFinset_toLeft_toRight]
      exact (LowerSet.mem_facesOfCard.mp hfc).2
    have hnd_mR : ¬ Disjoint S.toLeft S.toRight → m ∈ S.toRight := fun hnd ↦ by
      obtain ⟨x, hxL, hxR⟩ := Finset.not_disjoint_iff.mp hnd
      exact (le_antisymm (Finset.mem_Iic.mp (hle m hmL hxR)) (Finset.min'_le _ _ hxL)) ▸ hxR
    have hUcard : ((S.toLeft ∪ S.toRight).erase 0).card = k := by
      cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte, k] at hcond ⊢
      · have hinter : S.toLeft ∩ S.toRight = {m} := by
          ext y; simp only [Finset.mem_inter, Finset.mem_singleton]
          exact ⟨fun ⟨hyL, hyR⟩ ↦ le_antisymm (Finset.mem_Iic.mp (hle m hmL hyR))
            (Finset.min'_le _ _ hyL), by rintro rfl; exact ⟨hmL, hnd_mR hcond⟩⟩
        have hcu := Finset.card_union_add_card_inter S.toLeft S.toRight
        rw [hinter, Finset.card_singleton, hcardS] at hcu
        rw [Finset.card_erase_of_mem (Finset.mem_union_right _ h0R)]; omega
      · rw [Finset.card_erase_of_mem (Finset.mem_union_right _ h0R),
          Finset.card_union_of_disjoint hcond, hcardS]
    refine ⟨((S.toLeft ∪ S.toRight).erase 0, m), mem_pointedSubsets_iff.mpr
      ⟨Finset.notMem_erase 0 _, hUcard, Finset.mem_erase.mpr
        ⟨fun h ↦ h0L (h ▸ hmL), Finset.mem_union_left _ hmL⟩⟩, ?_⟩
    rw [Finset.insert_erase (Finset.mem_union_right _ h0R)]
    have hL : (S.toLeft ∪ S.toRight).filter (m ≤ ·) = S.toLeft := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨hx, hmx⟩ ↦ hx.elim id fun hxR ↦
        (le_antisymm (Finset.mem_Iic.mp (hle m hmL hxR)) hmx) ▸ hmL,
        fun hx ↦ ⟨Or.inl hx, Finset.min'_le _ _ hx⟩⟩
    have hR : (S.toLeft ∪ S.toRight).filter (r m) = S.toRight := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union, r]
      cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcond ⊢
      · exact ⟨fun ⟨hx, hxm⟩ ↦ hx.elim (fun hxL ↦
          (le_antisymm hxm (Finset.min'_le _ _ hxL)) ▸ hnd_mR hcond) id,
          fun hx ↦ ⟨Or.inr hx, Finset.mem_Iic.mp (hle m hmL hx)⟩⟩
      · exact ⟨fun ⟨hx, hxm⟩ ↦ hx.elim (fun hxL ↦ absurd (Finset.min'_le _ _ hxL)
          (not_le_of_gt hxm)) id, fun hx ↦ ⟨Or.inr hx, lt_of_le_of_ne
          (Finset.mem_Iic.mp (hle m hmL hx)) fun h ↦ Finset.disjoint_left.mp hcond hmL (h ▸ hx)⟩⟩
    rw [hL, hR, pairToSumFinset_toLeft_toRight]

private lemma choose_succ_mul_add_mul_choose (m k : ℕ) :
    (k + 1) * m.choose (k + 1) + k * m.choose k = m * m.choose k := by
  by_cases hkm : k ≤ m
  · calc (k + 1) * m.choose (k + 1) + k * m.choose k
        = m.choose k * (m - k) + k * m.choose k := by
          rw [mul_comm (k + 1), Nat.choose_succ_right_eq]
      _ = (m - k + k) * m.choose k := by ring
      _ = m * m.choose k := by rw [Nat.sub_add_cancel hkm]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- Exact face counts of `treeInitialComplex (SimpleGraph.starGraph (0 : Fin n))` for `2 ≤ i`
(`main.tex:662`):
`faceCount i = (2n - 2).choose i + (n - 1) * (n - 1).choose (i - 2) + n.choose (i - 1) +
(n - 1).choose (i - 1)`. -/
theorem faceCount_treeInitialComplex_starGraph_ge_two (n : ℕ) [NeZero n] {i : ℕ} (hi : 2 ≤ i) :
    (treeInitialComplex (SimpleGraph.starGraph (0 : Fin n))
      (isAscendingLabeling_starGraph n)).faceCount i =
      (2 * n - 2).choose i + (n - 1) * (n - 1).choose (i - 2) +
        n.choose (i - 1) + (n - 1).choose (i - 1) := by
  let F := (treeInitialComplex (SimpleGraph.starGraph (0 : Fin n))
    (isAscendingLabeling_starGraph n)).facesOfCard i
  let Sa := F.filter fun S ↦ S.toLeft = ∅
  let Sb := F.filter fun S ↦ S.toLeft = {0}
  let Sc1 := F.filter fun S ↦ 0 ∉ S.toLeft ∧ S.toLeft.Nonempty ∧ 0 ∉ S.toRight
  let Sc2a := F.filter fun S ↦
    0 ∉ S.toLeft ∧ S.toLeft.Nonempty ∧ 0 ∈ S.toRight ∧ Disjoint S.toLeft S.toRight
  let Sc2b := F.filter fun S ↦
    0 ∉ S.toLeft ∧ S.toLeft.Nonempty ∧ 0 ∈ S.toRight ∧ ¬ Disjoint S.toLeft S.toRight
  have hpart : F = Sa ∪ Sb ∪ Sc1 ∪ Sc2a ∪ Sc2b := by
    ext S; simp only [Finset.mem_union, Sa, Sb, Sc1, Sc2a, Sc2b, Finset.mem_filter]
    refine ⟨fun hS ↦ ?_, by rintro ((((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h⟩
    rcases (mem_treeInitialComplex_starGraph_iff n S).mp (LowerSet.mem_facesOfCard.mp hS).1 with
      h1 | h2 | ⟨h0L, hne, h0R | ⟨h0R, _⟩⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hS, h1⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hS, h2⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨hS, h0L, hne, h0R⟩))
    · exact (em (Disjoint S.toLeft S.toRight)).elim
        (fun hd ↦ Or.inl (Or.inr ⟨hS, h0L, hne, h0R, hd⟩)) (fun hd ↦ Or.inr ⟨hS, h0L, hne, h0R, hd⟩)
  have hdisj_ab : ∀ (P : Finset (Fin n ⊕ Fin n) → Prop) [DecidablePred P],
      (∀ S, P S → 0 ∉ S.toLeft ∧ S.toLeft.Nonempty) → Disjoint (Sa ∪ Sb) (F.filter P) :=
    fun P _ hP ↦ Finset.disjoint_left.mpr fun S hab h ↦ (Finset.mem_union.mp hab).elim
      (fun ha ↦ (hP S (Finset.mem_filter.mp h).2).2.ne_empty (Finset.mem_filter.mp ha).2)
      (fun hb ↦ (hP S (Finset.mem_filter.mp h).2).1
        ((Finset.mem_filter.mp hb).2 ▸ Finset.mem_singleton_self 0))
  have hd1 : Disjoint Sa Sb := Finset.disjoint_left.mpr fun S ha hb ↦
    Finset.singleton_ne_empty 0 ((Finset.mem_filter.mp hb).2.symm.trans (Finset.mem_filter.mp ha).2)
  have hd2 : Disjoint (Sa ∪ Sb) Sc1 := hdisj_ab _ fun _ h ↦ ⟨h.1, h.2.1⟩
  have hd3 : Disjoint (Sa ∪ Sb ∪ Sc1) Sc2a := Finset.disjoint_union_left.mpr
    ⟨hdisj_ab _ fun _ h ↦ ⟨h.1, h.2.1⟩, Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_filter.mp h1).2.2.2 (Finset.mem_filter.mp h2).2.2.2.1⟩
  have hd4 : Disjoint (Sa ∪ Sb ∪ Sc1 ∪ Sc2a) Sc2b := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hdisj_ab _ fun _ h ↦ ⟨h.1, h.2.1⟩,
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_filter.mp h1).2.2.2 (Finset.mem_filter.mp h2).2.2.2.1⟩,
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_filter.mp h2).2.2.2.2 (Finset.mem_filter.mp h1).2.2.2.2⟩
  have hsum : F.card = Sa.card + Sb.card + Sc1.card + Sc2a.card + Sc2b.card := by
    rw [hpart, Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hSa : Sa.card = n.choose i := card_starCase_const n (Or.inl rfl) (by simp)
  have hSb : Sb.card = n.choose (i - 1) := card_starCase_const n (Or.inr rfl) (by simp; omega)
  have hSc1 := card_starCaseC1_add n i
  have hSc2a : Sc2a.card = (i - 1) * (n - 1).choose (i - 1) := by
    simpa [Sc2a, F] using card_starCaseC2 n hi true
  have hSc2b : Sc2b.card = (i - 2) * (n - 1).choose (i - 2) := by
    simpa [Sc2b, F] using card_starCaseC2 n hi false
  have hchoose_n : n.choose i = (n - 1).choose (i - 1) + (n - 1).choose i := by
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    have h := Nat.choose_succ_succ (n - 1) (i - 1)
    rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - 1 + 1 = n by omega,
      show i - 1 + 1 = i by omega] at h
  have hchoose_c2 := show (i - 1) * (n - 1).choose (i - 1) + (i - 2) * (n - 1).choose (i - 2) =
      (n - 1) * (n - 1).choose (i - 2) from by
    rw [show i - 1 = (i - 2) + 1 by omega]; exact choose_succ_mul_add_mul_choose (n - 1) (i - 2)
  rw [LowerSet.faceCount_def]; change F.card = _; linarith

end StarGraphExample

end Papers.arxiv_2305_18587
