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

public import PaperLib.RingTheory.Groebner.MinimalBasis
public import Papers.arxiv_2305_18587.PathMembership

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.MonomialOrder

/-!
# Monomial Order Helpers and Path-Splitting Remainder Reductions

Support lemmas for `lssOrder V`, bipartite parity on trees, path recombination along shared
vertices, and inductive zero-remainder reductions of shifted odd and even binomial path terms with
respect to `treeGroebnerSet` and `ascendingTreeGroebnerSet`, all proved under standard Lean axioms.

## Main declarations

- `gOddPath_eq_monomial_mul`, `gEvenPath_eq_monomial_mul`: monomial-factor forms of path
  polynomials.
- `even_length_iff_coloringTwo_eq`, `odd_length_iff_coloringTwo_ne`,
  `exists_path_support_subset_union`: bipartite parity and path recombination in trees.
- `isRemainder_oddBinomial_of_y`, `isRemainder_evenBinomial_of_y`,
  `isRemainder_oddBinomial_of_single_x`: remainder reductions when interior variables are `y` (or a
  single `x`).
- `isRemainder_binomial_path_zero`, `rem_odd_of_mode`, `rem_even_of_mode`: full path-splitting
  remainder reduction modulo `treeGroebnerSet T K`.
-/

public section

namespace Papers.arxiv_2305_18587

open scoped MonomialOrder

section PathSplitting

private lemma prod_X_eq_monomial {V K : Type*} [CommSemiring K] (f : V → V ⊕ V) (s : Finset V) :
    (∏ w ∈ s, (MvPolynomial.X (f w) : MvPolynomial (V ⊕ V) K)) =
      MvPolynomial.monomial (∑ w ∈ s, Finsupp.single (f w) 1) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- Monomial-factor presentation of `gOddPath T K P`. -/
theorem gOddPath_eq_monomial_mul {V : Type*} (T : SimpleGraph V) (K : Type*) [CommRing K]
    [DecidableEq V] {u v : V} (P : T.Walk u v) :
    gOddPath T K P = MvPolynomial.monomial
      (∑ w ∈ interiorVertices P, Finsupp.single (Sum.inr w) 1) 1 *
      (xVar u * xVar v + yVar u * yVar v) := by
  simp only [gOddPath_def, yVar_apply]; rw [prod_X_eq_monomial, mul_comm]

/-- Monomial-factor presentation of `gEvenPath T K P O`. -/
theorem gEvenPath_eq_monomial_mul {V : Type*} (T : SimpleGraph V) (K : Type*) [CommRing K]
    [DecidableEq V] {u v : V} (P : T.Walk u v) (O : Finset V) :
    gEvenPath T K P O = MvPolynomial.monomial ((∑ w ∈ O, Finsupp.single (Sum.inl w) 1) +
      ∑ w ∈ interiorVertices P \ O, Finsupp.single (Sum.inr w) 1) 1 *
      (xVar u * yVar v - xVar v * yVar u) := by
  simp only [gEvenPath_def, xVar_apply, yVar_apply]
  rw [mul_assoc, prod_X_eq_monomial Sum.inl, prod_X_eq_monomial Sum.inr,
    MvPolynomial.monomial_mul_monomial, one_mul, mul_comm, ← xVar_apply, ← yVar_apply]

/-- Reversing `P` leaves `gOddPath T K P` unchanged. -/
theorem gOddPath_reverse {V : Type*} (T : SimpleGraph V) (K : Type*) [CommRing K]
    [DecidableEq V] {u v : V} (P : T.Walk u v) : gOddPath T K P.reverse = gOddPath T K P := by
  rw [gOddPath_def, gOddPath_def, interiorVertices_reverse, mul_comm (xVar v), mul_comm (yVar v)]

/-- Reversing `P` negates `gEvenPath T K P O`. -/
theorem gEvenPath_reverse {V : Type*} (T : SimpleGraph V) (K : Type*) [CommRing K]
    [DecidableEq V] {u v : V} (P : T.Walk u v) (O : Finset V) :
    gEvenPath T K P.reverse O = -gEvenPath T K P O := by
  rw [gEvenPath_def, gEvenPath_def, interiorVertices_reverse]; ring

/-- Leading degree of `monomial M 1 * p` under `lssOrder V` when `p ≠ 0`. -/
theorem lssOrder_degree_monomial_mul_of_ne_zero {V K : Type*} [Field K]
    [LinearOrder V] [WellFoundedGT V] (M : V ⊕ V →₀ ℕ) {p : MvPolynomial (V ⊕ V) K}
    (hp : p ≠ 0) :
    (lssOrder V).degree (MvPolynomial.monomial M 1 * p) = M + (lssOrder V).degree p := by
  classical
  rw [MonomialOrder.degree_mul_of_mul_leadingCoeff_ne_zero, MonomialOrder.degree_monomial,
    ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
  rw [MonomialOrder.leadingCoeff_monomial, one_mul]
  exact (lssOrder V).leadingCoeff_ne_zero_iff.mpr hp

private lemma lssOrder_yVar_mul_yVar_lt_xVar_mul_xVar' {V : Type*} (K : Type*) [CommSemiring K]
    [Nontrivial K] [LinearOrder V] [WellFoundedGT V] (u v : V) :
    (lssOrder V).degree (yVar u * yVar v : MvPolynomial (V ⊕ V) K) ≺[lssOrder V]
      (lssOrder V).degree (xVar u * xVar v : MvPolynomial (V ⊕ V) K) := by
  rw [MonomialOrder.degree_mul_of_mul_leadingCoeff_ne_zero (by simp [yVar_apply]),
    MonomialOrder.degree_mul_of_mul_leadingCoeff_ne_zero (by simp [xVar_apply])]
  simp only [xVar_apply, yVar_apply, MonomialOrder.degree_X]
  rw [← Finsupp.mapDomain_single (f := Sum.inr), ← Finsupp.mapDomain_single (f := Sum.inr),
    ← Finsupp.mapDomain_add, lssOrder_def]
  exact MonomialOrder.mapDomain_inr_sumLex_lt_of_inl_ne_zero _ fun h0 ↦ by
    have := DFunLike.congr_fun h0 u; simp at this

private lemma lssOrder_xVar_mul_yVar_lt_of_lt' {V : Type*} (K : Type*) [CommRing K] [Nontrivial K]
    [LinearOrder V] [WellFoundedGT V] {u v : V} (huv : u < v) :
    (lssOrder V).degree (-(xVar v * yVar u : MvPolynomial (V ⊕ V) K)) ≺[lssOrder V]
      (lssOrder V).degree (xVar u * yVar v : MvPolynomial (V ⊕ V) K) := by
  have hlc (a b : V) : (lssOrder V).leadingCoeff (xVar a : MvPolynomial (V ⊕ V) K) *
      (lssOrder V).leadingCoeff (yVar b : MvPolynomial (V ⊕ V) K) ≠ 0 := by
    simp [xVar_apply, yVar_apply]
  rw [MonomialOrder.degree_neg, MonomialOrder.degree_mul_of_mul_leadingCoeff_ne_zero (hlc v u),
    MonomialOrder.degree_mul_of_mul_leadingCoeff_ne_zero (hlc u v)]
  simp only [xVar_apply, yVar_apply, MonomialOrder.degree_X, lssOrder_lt_iff]
  have hc (a b : V) :
      (Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inr b) 1).comapDomain
          Sum.inl Sum.inl_injective.injOn = Finsupp.single a 1 := by
    ext c; simp [Finsupp.single_apply]
  exact Or.inl
    (by rw [hc v u, hc u v, MonomialOrder.lex_lt_iff]; exact Finsupp.Lex.single_lt_iff.mpr huv)

/-- Leading degree of `x_u x_v + y_u y_v` under `lssOrder V`. -/
theorem degree_lssTwoGen_binomial {V : Type*} (K : Type*) [CommSemiring K] [Nontrivial K]
    [LinearOrder V] [WellFoundedGT V] (u v : V) :
    (lssOrder V).degree (xVar u * xVar v + yVar u * yVar v : MvPolynomial (V ⊕ V) K) =
      Finsupp.single (Sum.inl u) 1 + Finsupp.single (Sum.inl v) 1 := by
  rw [MonomialOrder.degree_add_of_lt (lssOrder_yVar_mul_yVar_lt_xVar_mul_xVar' K u v),
    MonomialOrder.degree_mul_of_mul_leadingCoeff_ne_zero (by simp [xVar_apply])]
  simp [xVar_apply, MonomialOrder.degree_X]

/-- Nonzeroness of `x_u x_v + y_u y_v` over any nontrivial commutative semiring. -/
theorem lssTwoGen_binomial_ne_zero {V : Type*} (K : Type*) [CommSemiring K] [Nontrivial K]
    [LinearOrder V] [WellFoundedGT V] (u v : V) :
    (xVar u * xVar v + yVar u * yVar v : MvPolynomial (V ⊕ V) K) ≠ 0 := by
  rw [← (lssOrder V).leadingCoeff_ne_zero_iff,
    MonomialOrder.leadingCoeff_add_of_lt (lssOrder_yVar_mul_yVar_lt_xVar_mul_xVar' K u v),
    MonomialOrder.leadingCoeff_mul_of_mul_leadingCoeff_ne_zero (by simp [xVar_apply])]
  simp [xVar_apply]

/-- Leading degree of `x_u y_v - x_v y_u` under `lssOrder V` when `u < v`. -/
theorem degree_skewTwoGen {V : Type*} (K : Type*) [CommRing K] [Nontrivial K]
    [LinearOrder V] [WellFoundedGT V] {u v : V} (huv : u < v) :
    (lssOrder V).degree (xVar u * yVar v - xVar v * yVar u : MvPolynomial (V ⊕ V) K) =
      Finsupp.single (Sum.inl u) 1 + Finsupp.single (Sum.inr v) 1 := by
  rw [sub_eq_add_neg, MonomialOrder.degree_add_of_lt (lssOrder_xVar_mul_yVar_lt_of_lt' K huv),
    MonomialOrder.degree_mul_of_mul_leadingCoeff_ne_zero (by simp [xVar_apply, yVar_apply])]
  simp [xVar_apply, yVar_apply, MonomialOrder.degree_X]

/-- Nonzeroness of `x_u y_v - x_v y_u` when `u < v`. -/
theorem skewTwoGen_ne_zero {V : Type*} (K : Type*) [CommRing K] [Nontrivial K]
    [LinearOrder V] [WellFoundedGT V] {u v : V} (huv : u < v) :
    (xVar u * yVar v - xVar v * yVar u : MvPolynomial (V ⊕ V) K) ≠ 0 := by
  rw [← (lssOrder V).leadingCoeff_ne_zero_iff, sub_eq_add_neg,
    MonomialOrder.leadingCoeff_add_of_lt (lssOrder_xVar_mul_yVar_lt_of_lt' K huv),
    MonomialOrder.leadingCoeff_mul_of_mul_leadingCoeff_ne_zero (by simp [xVar_apply, yVar_apply])]
  simp [xVar_apply, yVar_apply]

/-- Nonzeroness of `x_u y_v - x_v y_u` whenever `u ≠ v`. -/
theorem skewTwoGen_ne_zero_of_ne {V : Type*} (K : Type*) [CommRing K] [Nontrivial K]
    [LinearOrder V] [WellFoundedGT V] {u v : V} (huv : u ≠ v) :
    (xVar u * yVar v - xVar v * yVar u : MvPolynomial (V ⊕ V) K) ≠ 0 := by
  rcases lt_or_gt_of_ne huv with h | h
  · exact skewTwoGen_ne_zero K h
  · rw [show (xVar u * yVar v - xVar v * yVar u : MvPolynomial (V ⊕ V) K) =
      -(xVar v * yVar u - xVar u * yVar v) by ring]
    exact neg_ne_zero.mpr (skewTwoGen_ne_zero K h)

private lemma lssOrder_lt_of_comap_inl_lt {V : Type*} [LinearOrder V] [WellFoundedGT V]
    {a b : V ⊕ V →₀ ℕ} (h : a.comapDomain Sum.inl Sum.inl_injective.injOn ≺[MonomialOrder.lex]
      b.comapDomain Sum.inl Sum.inl_injective.injOn) : a ≺[lssOrder V] b :=
  lssOrder_lt_iff.mpr (Or.inl h)

private lemma comapDomain_inl_single_inl {V : Type*} (v : V) (n : ℕ) :
    (Finsupp.single (Sum.inl v : V ⊕ V) n).comapDomain Sum.inl Sum.inl_injective.injOn =
      Finsupp.single v n := by
  ext a; simp

private lemma comapDomain_inl_single_inr {V : Type*} (v : V) (n : ℕ) :
    (Finsupp.single (Sum.inr v : V ⊕ V) n).comapDomain Sum.inl Sum.inl_injective.injOn = 0 := by
  ext a; simp

private lemma comapDomain_inl_add {V : Type*} (a b : V ⊕ V →₀ ℕ) :
    (a + b).comapDomain Sum.inl Sum.inl_injective.injOn =
      a.comapDomain Sum.inl Sum.inl_injective.injOn +
      b.comapDomain Sum.inl Sum.inl_injective.injOn := by
  ext v; simp

private lemma withBotDegree_le_of_degree_le {σ R : Type*} [CommSemiring R]
    {m : MonomialOrder σ} {p q : MvPolynomial σ R} (hq : q ≠ 0)
    (h : m.degree p ≼[m] m.degree q) :
    m.toWithBotSyn (m.withBotDegree p) ≤ m.toWithBotSyn (m.withBotDegree q) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [(m.withBotDegree_eq_coe_degree_iff p).2 hp, (m.withBotDegree_eq_coe_degree_iff q).2 hq]
    exact WithBot.coe_le_coe.mpr h

/-- Closure of zero-remainder reduction under sums whose summand degrees do not exceed the sum's
degree. -/
theorem isRemainder_zero_add {σ R : Type*} [CommSemiring R] {m : MonomialOrder σ}
    {f₁ f₂ : MvPolynomial σ R} {G : Set (MvPolynomial σ R)}
    (h₁ : m.IsRemainder f₁ G 0) (h₂ : m.IsRemainder f₂ G 0)
    (hdeg : f₁ + f₂ ≠ 0 → m.degree f₁ ≼[m] m.degree (f₁ + f₂) ∧
      m.degree f₂ ≼[m] m.degree (f₁ + f₂)) : m.IsRemainder (f₁ + f₂) G 0 := by
  rcases eq_or_ne (f₁ + f₂) 0 with h0 | hne
  · rw [h0]; simp
  · obtain ⟨hd₁, hd₂⟩ := hdeg hne
    obtain ⟨c₁, hc₁, hdeg₁⟩ := h₁.exists_linearCombination
    obtain ⟨c₂, hc₂, hdeg₂⟩ := h₂.exists_linearCombination
    rw [add_zero] at hc₁ hc₂
    refine MonomialOrder.isRemainder_iff.2 ⟨⟨c₁ + c₂, by rw [add_zero, map_add, hc₁, hc₂],
      fun b ↦ ?_⟩, by simp⟩
    have hsum := m.withBotDegree_add_le (c₁ b) (c₂ b)
    rw [← Finsupp.add_apply c₁ c₂] at hsum
    refine (add_le_add le_rfl hsum).trans ?_
    rcases le_total (m.toWithBotSyn (m.withBotDegree (c₁ b)))
        (m.toWithBotSyn (m.withBotDegree (c₂ b))) with h | h
    · rw [sup_eq_right.mpr h]; exact (hdeg₂ b).trans (withBotDegree_le_of_degree_le hne hd₂)
    · rw [sup_eq_left.mpr h]; exact (hdeg₁ b).trans (withBotDegree_le_of_degree_le hne hd₁)

/-- Closure of zero-remainder reduction under differences whose term degrees do not exceed the
difference's degree. -/
theorem isRemainder_zero_sub {σ R : Type*} [CommRing R] {m : MonomialOrder σ}
    {f₁ f₂ : MvPolynomial σ R} {G : Set (MvPolynomial σ R)}
    (h₁ : m.IsRemainder f₁ G 0) (h₂ : m.IsRemainder f₂ G 0)
    (hdeg : f₁ - f₂ ≠ 0 → m.degree f₁ ≼[m] m.degree (f₁ - f₂) ∧
      m.degree f₂ ≼[m] m.degree (f₁ - f₂)) : m.IsRemainder (f₁ - f₂) G 0 := by
  rw [sub_eq_add_neg]; refine isRemainder_zero_add h₁ h₂.zero_neg fun hne ↦ ?_
  rw [← sub_eq_add_neg] at hne ⊢; simpa [MonomialOrder.degree_neg] using hdeg hne

/-- Degree bounds for sums of nonzero polynomials with distinct leading degrees. -/
theorem degree_add_bounds_of_ne {σ R : Type*} [CommSemiring R] {m : MonomialOrder σ}
    {f₁ f₂ : MvPolynomial σ R} (h₁ : f₁ ≠ 0) (h₂ : f₂ ≠ 0) (hne : m.degree f₁ ≠ m.degree f₂) :
    f₁ + f₂ ≠ 0 ∧ m.degree f₁ ≼[m] m.degree (f₁ + f₂) ∧
      m.degree f₂ ≼[m] m.degree (f₁ + f₂) := by
  have aux : ∀ p q : MvPolynomial σ R, p ≠ 0 → m.degree q ≺[m] m.degree p →
      p + q ≠ 0 ∧ m.degree p = m.degree (p + q) := fun p q hp hlt ↦ by
    refine ⟨fun h0 ↦ (m.leadingCoeff_ne_zero_iff.mpr hp) ?_,
      (MonomialOrder.degree_add_of_lt hlt).symm⟩
    have hc : (p + q).coeff (m.degree p) = 0 := by simp [h0]
    have hq : q.coeff (m.degree p) = 0 := MvPolynomial.notMem_support_iff.mp fun hm ↦
      (lt_self_iff_false _).mp ((m.le_degree hm).trans_lt hlt)
    change p.coeff (m.degree p) + q.coeff (m.degree p) = 0 at hc; rwa [hq, add_zero] at hc
  rcases lt_trichotomy (m.toSyn (m.degree f₁)) (m.toSyn (m.degree f₂)) with hlt | heq | hgt
  · obtain ⟨hf0, hd⟩ := aux f₂ f₁ h₂ hlt
    rw [add_comm] at hf0 hd; exact ⟨hf0, hd ▸ hlt.le, hd ▸ le_rfl⟩
  · exact absurd (m.toSyn.injective heq) hne
  · obtain ⟨hf0, hd⟩ := aux f₁ f₂ h₁ hgt; exact ⟨hf0, hd ▸ le_rfl, hd ▸ hgt.le⟩

/-- Degree bounds for differences of nonzero polynomials with distinct leading degrees. -/
theorem degree_sub_bounds_of_ne {σ R : Type*} [CommRing R] {m : MonomialOrder σ}
    {f₁ f₂ : MvPolynomial σ R} (h₁ : f₁ ≠ 0) (h₂ : f₂ ≠ 0) (hne : m.degree f₁ ≠ m.degree f₂) :
    f₁ - f₂ ≠ 0 ∧ m.degree f₁ ≼[m] m.degree (f₁ - f₂) ∧
      m.degree f₂ ≼[m] m.degree (f₁ - f₂) := by
  rw [sub_eq_add_neg]; simpa [MonomialOrder.degree_neg] using
    degree_add_bounds_of_ne h₁ (neg_ne_zero.mpr h₂) (by simpa using hne)

/-- In a tree, a walk `W : T.Walk u v` has even length iff `u` and `v` receive the same
2-coloring. -/
theorem even_length_iff_coloringTwo_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (W : T.Walk u v) : Even W.length ↔ hT.coloringTwo u = hT.coloringTwo v := by
  induction W with
  | nil => simp
  | @cons a b c hadj Q ih =>
    have hne : (hT.coloringTwo a).val ≠ (hT.coloringTwo b).val :=
      fun h ↦ hT.coloringTwo.valid hadj (Fin.ext h)
    have ha := (hT.coloringTwo a).isLt; have hb := (hT.coloringTwo b).isLt
    have hc := (hT.coloringTwo c).isLt
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih, Fin.ext_iff]; omega

/-- In a tree, a walk `W : T.Walk u v` has odd length iff `u` and `v` receive opposite
2-colorings. -/
theorem odd_length_iff_coloringTwo_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (W : T.Walk u v) : Odd W.length ↔ hT.coloringTwo u ≠ hT.coloringTwo v := by
  rw [← Nat.not_even_iff_odd, even_length_iff_coloringTwo_eq hT W]

private lemma exists_walk_of_mem_support {V : Type*} {T : SimpleGraph V}
    {u v a b : V} (P : T.Walk u v) (ha : a ∈ P.support) (hb : b ∈ P.support) :
    ∃ W : T.Walk a b, ∀ x ∈ W.support, x ∈ P.support := by
  classical
  have hspec := congrArg SimpleGraph.Walk.support (P.take_spec ha)
  rw [SimpleGraph.Walk.support_append] at hspec
  rcases (by rw [← hspec, List.mem_append] at hb; exact hb.imp id List.mem_of_mem_tail :
      b ∈ (P.takeUntil a ha).support ∨ b ∈ (P.dropUntil a ha).support) with hb1 | hb2
  · refine ⟨((P.takeUntil a ha).dropUntil b hb1).reverse, fun x hx ↦ ?_⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
    exact P.support_takeUntil_subset_support ha
      ((P.takeUntil a ha).support_dropUntil_subset_support hb1 hx)
  · exact ⟨(P.dropUntil a ha).takeUntil b hb2, fun x hx ↦ P.support_dropUntil_subset_support ha
      ((P.dropUntil a ha).support_takeUntil_subset_support hb2 hx)⟩

/-- Given walks `P` and `Q` sharing a vertex `z`, there exists a path `R` from `a ∈ P` to `b ∈ Q`
whose support is contained in `P.support ∪ Q.support`. -/
theorem exists_path_support_subset_union {V : Type*} {T : SimpleGraph V}
    {u₁ u₂ v₁ v₂ a b z : V} (P : T.Walk u₁ u₂) (Q : T.Walk v₁ v₂)
    (hzP : z ∈ P.support) (hzQ : z ∈ Q.support) (ha : a ∈ P.support) (hb : b ∈ Q.support) :
    ∃ R : T.Walk a b, R.IsPath ∧ ∀ x ∈ R.support, x ∈ P.support ∨ x ∈ Q.support := by
  classical
  obtain ⟨W₁, hW₁⟩ := exists_walk_of_mem_support P ha hzP
  obtain ⟨W₂, hW₂⟩ := exists_walk_of_mem_support Q hzQ hb
  let R := (W₁.append W₂).toPath
  refine ⟨R.1, R.2, fun x hx ↦ ?_⟩
  have hx' := SimpleGraph.Walk.support_toPath_subset_support (W₁.append W₂) hx
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hx'
  exact hx'.imp (hW₁ x) (fun h ↦ hW₂ x (List.mem_of_mem_tail h))

private lemma length_takeUntil_pos_of_ne_start {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {u v w : V} {P : T.Walk u v} (hw : w ∈ P.support) (hwu : w ≠ u) :
    0 < (P.takeUntil w hw).length := Nat.pos_of_ne_zero fun h0 ↦ hwu <| by
  have := P.getVert_length_takeUntil hw; rw [h0, P.getVert_zero] at this; exact this.symm

private lemma length_dropUntil_pos_of_ne_end {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {u v w : V} {P : T.Walk u v} (hw : w ∈ P.support) (hwv : w ≠ v) :
    0 < (P.dropUntil w hw).length := Nat.pos_of_ne_zero fun h0 ↦ hwv <| by
  have : (P.takeUntil w hw).length + (P.dropUntil w hw).length = P.length := by
    rw [← SimpleGraph.Walk.length_append, P.take_spec hw]
  have h1 := P.getVert_length_takeUntil hw
  rw [show (P.takeUntil w hw).length = P.length by omega, P.getVert_length] at h1; exact h1.symm

private lemma mem_oddPosVertices_iff_even_length_takeUntil {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} {u v w : V} {P : T.Walk u v} (hP : P.IsPath)
    (hwInt : w ∈ interiorVertices P) (hw : w ∈ P.support) :
    w ∈ oddPosVertices P ↔ Even (P.takeUntil w hw).length := by
  refine ⟨fun hwO ↦ even_length_takeUntil_of_mem_oddPosVertices hP hwO hw, fun hev ↦ ?_⟩
  have ⟨_, hwu, hwv⟩ := mem_interiorVertices.mp hwInt
  have := length_takeUntil_pos_of_ne_start hw hwu
  have := length_dropUntil_pos_of_ne_end hw hwv
  have : (P.takeUntil w hw).length + (P.dropUntil w hw).length = P.length := by
    rw [← SimpleGraph.Walk.length_append, P.take_spec hw]
  exact mem_oddPosVertices.mpr ⟨(P.takeUntil w hw).length, by omega, by omega, hev,
    P.getVert_length_takeUntil hw⟩

private lemma finset_sum_finsupp_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) : (∑ w ∈ s, f w) a = ∑ w ∈ s, f w a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finsupp.add_apply, ih, Finset.sum_insert hx]

private lemma sum_single_apply_eq {V : Type*} [DecidableEq V] {f : V → V ⊕ V}
    (hf : Function.Injective f) (s : Finset V) (a : V) :
    (∑ w ∈ s, Finsupp.single (f w) 1) (f a) = if a ∈ s then 1 else 0 := by
  rw [finset_sum_finsupp_apply]; simp [Finsupp.single_apply, hf.eq_iff, Finset.sum_ite_eq']

private lemma sum_single_inr_apply_inl {V : Type*} (s : Finset V) (a : V) :
    (∑ w ∈ s, Finsupp.single (Sum.inr w : V ⊕ V) 1) (Sum.inl a) = 0 := by
  rw [finset_sum_finsupp_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by simp

private lemma le_sum_single_inr_of_mem {V : Type*} (s : Finset V) (M : V ⊕ V →₀ ℕ)
    (hM : ∀ w ∈ s, 1 ≤ M (Sum.inr w)) :
    (∑ w ∈ s, Finsupp.single (Sum.inr w : V ⊕ V) 1) ≤ M :=
  fun z ↦ by
    classical
    rcases z with a | a <;> rw [finset_sum_finsupp_apply]
    · simp only [Finsupp.single_apply, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero,
        Nat.zero_le]
    · simp only [Finsupp.single_apply, Sum.inr.injEq, Finset.sum_ite_eq']
      split_ifs with ha <;> [exact hM a ha; exact Nat.zero_le _]

/-- Zero-remainder reduction of `monomial M 1 * (x_u x_v + y_u y_v)` when all interior vertices of
an odd-length path `P : u..v` carry `y`-variables in `M`. -/
theorem isRemainder_oddBinomial_of_y {V : Type*} {T : SimpleGraph V} {K : Type*} [Field K]
    [LinearOrder V] [WellFoundedGT V] {G : Set (MvPolynomial (V ⊕ V) K)}
    (hG : ∀ {a b : V} (Q : T.Walk a b), Q.IsPath → a < b → Odd Q.length → gOddPath T K Q ∈ G)
    {u v : V} (P : T.Walk u v) (hP : P.IsPath) (huv : u ≠ v) (hodd : Odd P.length)
    {M : V ⊕ V →₀ ℕ} (hM : ∀ w ∈ interiorVertices P, 1 ≤ M (Sum.inr w)) :
    (lssOrder V).IsRemainder
      (MvPolynomial.monomial M (1 : K) * (xVar u * xVar v + yVar u * yVar v)) G 0 := by
  let B : V ⊕ V →₀ ℕ := ∑ w ∈ interiorVertices P, Finsupp.single (Sum.inr w) 1
  rw [show MvPolynomial.monomial M (1 : K) * (xVar u * xVar v + yVar u * yVar v) =
      MvPolynomial.monomial (M - B) 1 * gOddPath T K P by
    rw [gOddPath_eq_monomial_mul, ← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul,
      tsub_add_cancel_of_le (le_sum_single_inr_of_mem (interiorVertices P) M hM)]]
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact MonomialOrder.IsRemainder.zero_of_monomial_mul_mem (hG P hP hlt hodd) (M - B)
      (fun _ ↦ Submonoid.one_mem _)
  · rw [← gOddPath_reverse T K P]
    exact MonomialOrder.IsRemainder.zero_of_monomial_mul_mem
      (hG P.reverse hP.reverse hgt (by simpa using hodd)) (M - B) (fun _ ↦ Submonoid.one_mem _)

/-- Zero-remainder reduction of `monomial M 1 * (x_u y_v - x_v y_u)` when all interior vertices of
an even-length path `P : u..v` carry `y`-variables in `M`. -/
theorem isRemainder_evenBinomial_of_y {V : Type*} {T : SimpleGraph V} {K : Type*} [Field K]
    [LinearOrder V] [WellFoundedGT V] {G : Set (MvPolynomial (V ⊕ V) K)}
    (hG : ∀ {a b : V} (Q : T.Walk a b), Q.IsPath → a < b → Even Q.length →
      gEvenPath T K Q ∅ ∈ G)
    {u v : V} (P : T.Walk u v) (hP : P.IsPath) (huv : u ≠ v) (heven : Even P.length)
    {M : V ⊕ V →₀ ℕ} (hM : ∀ w ∈ interiorVertices P, 1 ≤ M (Sum.inr w)) :
    (lssOrder V).IsRemainder
      (MvPolynomial.monomial M (1 : K) * (xVar u * yVar v - xVar v * yVar u)) G 0 := by
  let B : V ⊕ V →₀ ℕ := ∑ w ∈ interiorVertices P, Finsupp.single (Sum.inr w) 1
  rw [show MvPolynomial.monomial M (1 : K) * (xVar u * yVar v - xVar v * yVar u) =
      MvPolynomial.monomial (M - B) 1 * gEvenPath T K P ∅ by
    rw [gEvenPath_eq_monomial_mul]; simp only [Finset.sum_empty, Finset.sdiff_empty, zero_add]
    rw [← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul,
      tsub_add_cancel_of_le (le_sum_single_inr_of_mem (interiorVertices P) M hM)]]
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact MonomialOrder.IsRemainder.zero_of_monomial_mul_mem (hG P hP hlt heven) (M - B)
      (fun _ ↦ Submonoid.one_mem _)
  · rw [show MvPolynomial.monomial (M - B) (1 : K) * gEvenPath T K P ∅ =
        -(MvPolynomial.monomial (M - B) (1 : K) * gEvenPath T K P.reverse ∅) by
      rw [gEvenPath_reverse, mul_neg, neg_neg]]
    exact (MonomialOrder.IsRemainder.zero_of_monomial_mul_mem
      (hG P.reverse hP.reverse hgt (by simpa using heven)) (M - B)
      (fun _ ↦ Submonoid.one_mem _)).zero_neg

private lemma monomial_add_single_mul {V K : Type*} [CommSemiring K] (M₀ : V ⊕ V →₀ ℕ)
    (a : V ⊕ V) (p : MvPolynomial (V ⊕ V) K) :
    MvPolynomial.monomial (M₀ + Finsupp.single a 1) (1 : K) * p =
      MvPolynomial.monomial M₀ 1 * (MvPolynomial.X a * p) := by
  rw [MvPolynomial.X, ← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma oddBinomial_split_step_deg {V K : Type*} [Field K] [LinearOrder V] [WellFoundedGT V]
    {u v w : V} (hwu : w ≠ u) (M₀ : V ⊕ V →₀ ℕ) :
    let t₁ : MvPolynomial (V ⊕ V) K := MvPolynomial.monomial
      (M₀ + Finsupp.single (Sum.inl v) 1) 1 * (xVar u * xVar w + yVar u * yVar w)
    let t₂ : MvPolynomial (V ⊕ V) K := MvPolynomial.monomial
      (M₀ + Finsupp.single (Sum.inr u) 1) 1 * (xVar w * yVar v - xVar v * yVar w)
    MvPolynomial.monomial (M₀ + Finsupp.single (Sum.inl w) 1) 1 *
        (xVar u * xVar v + yVar u * yVar v) = t₁ + t₂ ∧
    (t₁ + t₂ ≠ 0 → (lssOrder V).degree t₁ ≼[lssOrder V] (lssOrder V).degree (t₁ + t₂) ∧
      (lssOrder V).degree t₂ ≼[lssOrder V] (lssOrder V).degree (t₁ + t₂)) := by
  intro t₁ t₂
  set lhs : MvPolynomial (V ⊕ V) K := MvPolynomial.monomial
    (M₀ + Finsupp.single (Sum.inl w) 1) 1 * (xVar u * xVar v + yVar u * yVar v)
  have hid : lhs = t₁ + t₂ := by
    dsimp only [lhs, t₁, t₂]
    rw [monomial_add_single_mul, monomial_add_single_mul, monomial_add_single_mul, ← mul_add]
    congr 1; simp only [xVar_apply, yVar_apply]; ring
  refine ⟨hid, fun _ ↦ ?_⟩; rw [← hid]
  have hd_lhs : (lssOrder V).degree lhs = M₀ + Finsupp.single (Sum.inl w) 1 +
      (Finsupp.single (Sum.inl u) 1 + Finsupp.single (Sum.inl v) 1) := by
    rw [lssOrder_degree_monomial_mul_of_ne_zero _ (lssTwoGen_binomial_ne_zero K u v),
      degree_lssTwoGen_binomial]
  have hd_t₁ : (lssOrder V).degree t₁ = M₀ + Finsupp.single (Sum.inl v) 1 +
      (Finsupp.single (Sum.inl u) 1 + Finsupp.single (Sum.inl w) 1) := by
    dsimp only [t₁]
    rw [lssOrder_degree_monomial_mul_of_ne_zero _ (lssTwoGen_binomial_ne_zero K u w),
      degree_lssTwoGen_binomial]
  refine ⟨by rw [hd_t₁, hd_lhs]; exact le_of_eq (congrArg (lssOrder V).toSyn (by abel)), ?_⟩
  have hmul := (lssOrder V).toSyn_degree_monomial_mul_le
    (M₀ + Finsupp.single (Sum.inr u) 1) (1 : K) (xVar w * yVar v - xVar v * yVar w)
  have hsub := (lssOrder V).degree_sub_le (f := (xVar w * yVar v : MvPolynomial (V ⊕ V) K))
    (g := xVar v * yVar w)
  have hd_xy (a b : V) : (lssOrder V).degree (xVar a * yVar b : MvPolynomial (V ⊕ V) K) =
      Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inr b) 1 := by
    rw [MonomialOrder.degree_mul_of_mul_leadingCoeff_ne_zero (by simp [xVar_apply, yVar_apply])]
    simp [xVar_apply, yVar_apply, MonomialOrder.degree_X]
  rw [hd_xy w v, hd_xy v w] at hsub
  have hsub' := add_le_add_left hsub ((lssOrder V).toSyn (M₀ + Finsupp.single (Sum.inr u) 1))
  rw [max_add, ← map_add, ← map_add, ← map_add,
    add_comm _ (M₀ + Finsupp.single (Sum.inr u) 1)] at hsub'
  refine ((hmul.trans hsub').trans_lt (max_lt ?_ ?_)).le <;>
  · rw [hd_lhs]; refine lssOrder_lt_of_comap_inl_lt (MonomialOrder.lex.toSyn_strictMono
      (lt_of_le_of_ne ?_ ?_))
    · intro a; simp [Finsupp.single_apply]; split_ifs <;> omega
    · intro heq; have := congrArg (fun f : V →₀ ℕ ↦ f u) heq
      have huw : u ≠ w := hwu.symm
      simp [Finsupp.single_apply] at this; split_ifs at this <;> omega

private lemma evenBinomial_split_step_deg {V K : Type*} [Field K] [LinearOrder V]
    [WellFoundedGT V] {u v w : V} (huv : u < v) (hwu : w ≠ u) (M₀ : V ⊕ V →₀ ℕ) :
    let t₁ : MvPolynomial (V ⊕ V) K := MvPolynomial.monomial
      (M₀ + Finsupp.single (Sum.inr v) 1) 1 * (xVar u * xVar w + yVar u * yVar w)
    let t₂ : MvPolynomial (V ⊕ V) K := MvPolynomial.monomial
      (M₀ + Finsupp.single (Sum.inr u) 1) 1 * (xVar w * xVar v + yVar w * yVar v)
    MvPolynomial.monomial (M₀ + Finsupp.single (Sum.inl w) 1) 1 *
        (xVar u * yVar v - xVar v * yVar u) = t₁ - t₂ ∧
    (t₁ - t₂ ≠ 0 → (lssOrder V).degree t₁ ≼[lssOrder V] (lssOrder V).degree (t₁ - t₂) ∧
      (lssOrder V).degree t₂ ≼[lssOrder V] (lssOrder V).degree (t₁ - t₂)) := by
  intro t₁ t₂
  set lhs : MvPolynomial (V ⊕ V) K := MvPolynomial.monomial
    (M₀ + Finsupp.single (Sum.inl w) 1) 1 * (xVar u * yVar v - xVar v * yVar u)
  have hid : lhs = t₁ - t₂ := by
    dsimp only [lhs, t₁, t₂]
    rw [monomial_add_single_mul, monomial_add_single_mul, monomial_add_single_mul, ← mul_sub]
    congr 1; simp only [xVar_apply, yVar_apply]; ring
  refine ⟨hid, fun _ ↦ ?_⟩; rw [← hid]
  have hd_lhs : (lssOrder V).degree lhs = M₀ + Finsupp.single (Sum.inl w) 1 +
      (Finsupp.single (Sum.inl u) 1 + Finsupp.single (Sum.inr v) 1) := by
    rw [lssOrder_degree_monomial_mul_of_ne_zero _ (skewTwoGen_ne_zero K huv),
      degree_skewTwoGen K huv]
  have hd_t₁ : (lssOrder V).degree t₁ = M₀ + Finsupp.single (Sum.inr v) 1 +
      (Finsupp.single (Sum.inl u) 1 + Finsupp.single (Sum.inl w) 1) := by
    dsimp only [t₁]
    rw [lssOrder_degree_monomial_mul_of_ne_zero _ (lssTwoGen_binomial_ne_zero K u w),
      degree_lssTwoGen_binomial]
  have hd_t₂ : (lssOrder V).degree t₂ = M₀ + Finsupp.single (Sum.inr u) 1 +
      (Finsupp.single (Sum.inl w) 1 + Finsupp.single (Sum.inl v) 1) := by
    dsimp only [t₂]
    rw [lssOrder_degree_monomial_mul_of_ne_zero _ (lssTwoGen_binomial_ne_zero K w v),
      degree_lssTwoGen_binomial]
  refine ⟨by rw [hd_t₁, hd_lhs]; exact le_of_eq (congrArg (lssOrder V).toSyn (by abel)), ?_⟩
  rw [hd_t₂, hd_lhs]
  refine (lssOrder_lt_of_comap_inl_lt (MonomialOrder.lex_lt_iff.mpr
    (Finsupp.Lex.lt_iff.mpr ⟨u, fun z hzu ↦ ?_, ?_⟩))).le
  · simp [Finsupp.single_apply, ne_of_gt (lt_trans hzu huv), ne_of_gt hzu]
  · simp [ne_of_gt huv, hwu]

private lemma isRemainder_oddBinomial_split_step {V : Type*} {T : SimpleGraph V} {K : Type*}
    [Field K] [LinearOrder V] [WellFoundedGT V] {G : Set (MvPolynomial (V ⊕ V) K)}
    {u v w : V} (P : T.Walk u v) (hP : P.IsPath) (hodd : Odd P.length)
    (hwInt : w ∈ interiorVertices P) {M : V ⊕ V →₀ ℕ} (hwM : 1 ≤ M (Sum.inl w))
    (hRec : ∀ {a b : V} (Q : T.Walk a b) (M' : V ⊕ V →₀ ℕ), Q.IsPath → a ≠ b →
      Q.length < P.length → interiorVertices Q ⊆ interiorVertices P \ {w} →
      M - Finsupp.single (Sum.inl w) 1 ≤ M' →
      (Odd Q.length → (lssOrder V).IsRemainder
        (MvPolynomial.monomial M' (1 : K) * (xVar a * xVar b + yVar a * yVar b)) G 0) ∧
      (Even Q.length → (lssOrder V).IsRemainder
        (MvPolynomial.monomial M' (1 : K) * (xVar a * yVar b - xVar b * yVar a)) G 0)) :
    (lssOrder V).IsRemainder
      (MvPolynomial.monomial M (1 : K) * (xVar u * xVar v + yVar u * yVar v)) G 0 := by
  have ⟨hwSupp, hwu, hwv⟩ := mem_interiorVertices.mp hwInt
  let M₀ : V ⊕ V →₀ ℕ := M - Finsupp.single (Sum.inl w) 1
  let P₁ := P.takeUntil w hwSupp; let P₂ := P.dropUntil w hwSupp
  have hsum : P₁.length + P₂.length = P.length := by
    rw [← SimpleGraph.Walk.length_append, P.take_spec hwSupp]
  have hp₁ := length_takeUntil_pos_of_ne_start hwSupp hwu
  have hp₂ := length_dropUntil_pos_of_ne_end hwSupp hwv
  have hI := interiorVertices_takeUntil_union_dropUntil hP hwInt hwSupp
  have hsub₁ : interiorVertices P₁ ⊆ interiorVertices P \ {w} :=
    hI ▸ Finset.subset_union_left
  have hsub₂ : interiorVertices P₂ ⊆ interiorVertices P \ {w} :=
    hI ▸ Finset.subset_union_right
  rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hwM : _ ≤ M)]
  rcases Nat.even_or_odd P₁.length with hev₁ | hodd₁
  · have hodd₂ : Odd P₂.length := Nat.not_even_iff_odd.mp fun hev₂ ↦
      (Nat.not_even_iff_odd.mpr hodd) (hsum ▸ hev₁.add hev₂)
    obtain ⟨hid, hdeg⟩ := oddBinomial_split_step_deg (K := K) hwv M₀
    rw [show xVar u * xVar v + yVar u * yVar v =
        (xVar v * xVar u + yVar v * yVar u : MvPolynomial (V ⊕ V) K) by ring, hid]
    exact isRemainder_zero_add
      ((hRec P₂.reverse _ (hP.dropUntil hwSupp).reverse hwv.symm
        (by dsimp only [P₁, P₂] at *; rw [SimpleGraph.Walk.length_reverse]; omega)
        (by simpa [interiorVertices_reverse] using hsub₂) le_self_add).1
        (by simpa using hodd₂))
      ((hRec P₁.reverse _ (hP.takeUntil hwSupp).reverse hwu
        (by dsimp only [P₁, P₂] at *; rw [SimpleGraph.Walk.length_reverse]; omega)
        (by simpa [interiorVertices_reverse] using hsub₁) le_self_add).2
        (by simpa using hev₁)) hdeg
  · have hev₂ : Even P₂.length := Nat.not_odd_iff_even.mp fun hodd₂ ↦
      (Nat.not_even_iff_odd.mpr hodd) (hsum ▸ hodd₁.add_odd hodd₂)
    obtain ⟨hid, hdeg⟩ := oddBinomial_split_step_deg (K := K) hwu M₀
    rw [hid]
    exact isRemainder_zero_add
      ((hRec P₁ _ (hP.takeUntil hwSupp) hwu.symm
        (by dsimp only [P₁, P₂] at *; omega) hsub₁ le_self_add).1 hodd₁)
      ((hRec P₂ _ (hP.dropUntil hwSupp) hwv
        (by dsimp only [P₁, P₂] at *; omega) hsub₂ le_self_add).2 hev₂) hdeg

/-- Zero-remainder reduction of `monomial M 1 * (x_u x_v + y_u y_v)` when one interior vertex `w`
carries `x_w` and all other interior vertices carry `y`-variables in `M`. -/
theorem isRemainder_oddBinomial_of_single_x {V : Type*} {T : SimpleGraph V} {K : Type*}
    [Field K] [LinearOrder V] [WellFoundedGT V] {G : Set (MvPolynomial (V ⊕ V) K)}
    (hG_odd : ∀ {a b : V} (Q : T.Walk a b), Q.IsPath → a < b → Odd Q.length → gOddPath T K Q ∈ G)
    (hG_even : ∀ {a b : V} (Q : T.Walk a b), Q.IsPath → a < b → Even Q.length →
      gEvenPath T K Q ∅ ∈ G)
    {u v w : V} (P : T.Walk u v) (hP : P.IsPath) (hodd : Odd P.length)
    (hwInt : w ∈ interiorVertices P) {M : V ⊕ V →₀ ℕ} (hwM : 1 ≤ M (Sum.inl w))
    (hM : ∀ z ∈ interiorVertices P, z ≠ w → 1 ≤ M (Sum.inr z)) :
    (lssOrder V).IsRemainder
      (MvPolynomial.monomial M (1 : K) * (xVar u * xVar v + yVar u * yVar v)) G 0 := by
  refine isRemainder_oddBinomial_split_step P hP hodd hwInt hwM fun Q M' hQ hab _ hsub hM' ↦ ?_
  have hy : ∀ z ∈ interiorVertices Q, 1 ≤ M' (Sum.inr z) := fun z hz ↦ by
    have hp := Finset.mem_sdiff.mp (hsub hz)
    have h0 := hM z hp.1 (Finset.mem_singleton.not.mp hp.2)
    have hle := hM' (Sum.inr z)
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
      tsub_zero] at hle
    exact h0.trans hle
  exact ⟨fun ho ↦ isRemainder_oddBinomial_of_y hG_odd Q hQ hab ho hy,
    fun he ↦ isRemainder_evenBinomial_of_y hG_even Q hQ hab he hy⟩

private lemma hasVar_mono_add {V : Type*} (M : V ⊕ V →₀ ℕ) (a : V ⊕ V) {z : V}
    (hz : 1 ≤ M (Sum.inl z) ∨ 1 ≤ M (Sum.inr z)) :
    1 ≤ (M + Finsupp.single a (1 : ℕ)) (Sum.inl z) ∨
      1 ≤ (M + Finsupp.single a (1 : ℕ)) (Sum.inr z) :=
  hz.imp (fun h ↦ by simp only [Finsupp.add_apply]; omega)
    (fun h ↦ by simp only [Finsupp.add_apply]; omega)

private lemma isRemainder_binomial_path_zero_aux {V : Type*} (T : SimpleGraph V) (K : Type*)
    [Field K] [LinearOrder V] [WellFoundedGT V] (n : ℕ) :
    ∀ {u v : V} (P : T.Walk u v) (M : V ⊕ V →₀ ℕ), P.length = n → P.IsPath → u ≠ v →
      (∀ w ∈ interiorVertices P, 1 ≤ M (Sum.inl w) ∨ 1 ≤ M (Sum.inr w)) →
      (Odd P.length → (lssOrder V).IsRemainder
        (MvPolynomial.monomial M (1 : K) * (xVar u * xVar v + yVar u * yVar v))
        (treeGroebnerSet T K) 0) ∧
      (Even P.length → (lssOrder V).IsRemainder
        (MvPolynomial.monomial M (1 : K) * (xVar u * yVar v - xVar v * yVar u))
        (treeGroebnerSet T K) 0) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v P M hlen hP huv hM
    constructor
    · intro hodd
      by_cases hy : ∀ w ∈ interiorVertices P, 1 ≤ M (Sum.inr w)
      · exact isRemainder_oddBinomial_of_y (fun Q hQ hlt hQo ↦
          (mem_treeGroebnerSet_iff (T := T) (K := K)).mpr ⟨_, _, Q, hQ, hlt, Or.inl ⟨hQo, rfl⟩⟩)
          P hP huv hodd hy
      · push Not at hy; obtain ⟨w, hwInt, hw_not_y⟩ := hy
        have hwM : 1 ≤ M (Sum.inl w) := (hM w hwInt).resolve_right (by omega)
        refine isRemainder_oddBinomial_split_step P hP hodd hwInt hwM
          fun Q M' hQ hab hlt hsub hM' ↦ ih Q.length (hlen ▸ hlt) Q M' rfl hQ hab fun z hz ↦ ?_
        have hp := Finset.mem_sdiff.mp (hsub hz)
        have hzw : z ≠ w := Finset.mem_singleton.not.mp hp.2
        have hz0 : 1 ≤ (M - Finsupp.single (Sum.inl w) 1 : V ⊕ V →₀ ℕ) (Sum.inl z) ∨
            1 ≤ (M - Finsupp.single (Sum.inl w) 1 : V ⊕ V →₀ ℕ) (Sum.inr z) := by
          simpa [Finsupp.tsub_apply, Finsupp.single_apply, hzw] using hM z hp.1
        exact hz0.imp (fun h ↦ h.trans (hM' (Sum.inl z))) (fun h ↦ h.trans (hM' (Sum.inr z)))
    · intro heven
      suffices hlt_case : ∀ {a b : V} (Q : T.Walk a b), Q.length = n → Q.IsPath → a < b →
          Even Q.length → (∀ w ∈ interiorVertices Q, 1 ≤ M (Sum.inl w) ∨ 1 ≤ M (Sum.inr w)) →
          (lssOrder V).IsRemainder
            (MvPolynomial.monomial M (1 : K) * (xVar a * yVar b - xVar b * yVar a))
            (treeGroebnerSet T K) 0 by
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact hlt_case P hlen hP hlt heven hM
        · rw [show MvPolynomial.monomial M (1 : K) * (xVar u * yVar v - xVar v * yVar u) =
              -(MvPolynomial.monomial M (1 : K) * (xVar v * yVar u - xVar u * yVar v)) by ring]
          exact (hlt_case P.reverse (by simpa using hlen) hP.reverse hgt
            (by simpa using heven) (by simpa [interiorVertices_reverse] using hM)).zero_neg
      intro a b Q hQlen hQ hab hQev hQM
      by_cases hnon_odd : ∀ w ∈ interiorVertices Q \ oddPosVertices Q, 1 ≤ M (Sum.inr w)
      · let O : Finset V := (oddPosVertices Q).filter fun w ↦ M (Sum.inr w) = 0
        have hO_odd : IsOddSubset Q O :=
          isOddSubset_iff_subset_oddPosVertices.mpr (Finset.filter_subset _ _)
        let B : V ⊕ V →₀ ℕ := (∑ w ∈ O, Finsupp.single (Sum.inl w) 1) +
          ∑ w ∈ interiorVertices Q \ O, Finsupp.single (Sum.inr w) 1
        have hBM : B ≤ M := fun z ↦ by
          rcases z with w | w <;> simp only [B, Finsupp.add_apply, finset_sum_finsupp_apply,
            Finsupp.single_apply, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero,
            Sum.inl.injEq, Sum.inr.injEq, Finset.sum_ite_eq', add_zero, zero_add] <;>
            split_ifs with hw
          · exact (hQM w (oddPosVertices_subset_interiorVertices hQ
              (Finset.mem_filter.mp hw).1)).resolve_right
              (by have := (Finset.mem_filter.mp hw).2; omega)
          · exact Nat.zero_le _
          · obtain ⟨hwInt, hw_nO⟩ := Finset.mem_sdiff.mp hw
            by_cases hw_odd : w ∈ oddPosVertices Q
            · by_contra hlt1; exact hw_nO (Finset.mem_filter.mpr ⟨hw_odd, by omega⟩)
            · exact hnon_odd w (Finset.mem_sdiff.mpr ⟨hwInt, hw_odd⟩)
          · exact Nat.zero_le _
        rw [show MvPolynomial.monomial M (1 : K) * (xVar a * yVar b - xVar b * yVar a) =
            MvPolynomial.monomial (M - B) 1 * gEvenPath T K Q O by
          rw [gEvenPath_eq_monomial_mul, ← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul,
            tsub_add_cancel_of_le hBM]]
        exact MonomialOrder.IsRemainder.zero_of_monomial_mul_mem
          ((mem_treeGroebnerSet_iff (T := T) (K := K)).mpr
            ⟨a, b, Q, hQ, hab, Or.inr ⟨hQev, O, hO_odd, rfl⟩⟩)
          (M - B) (fun _ ↦ Submonoid.one_mem _)
      · push Not at hnon_odd; obtain ⟨w, hwS, hw_not_y⟩ := hnon_odd
        obtain ⟨hwInt, hw_nOdd⟩ := Finset.mem_sdiff.mp hwS
        have hwM : 1 ≤ M (Sum.inl w) := (hQM w hwInt).resolve_right (by omega)
        have ⟨hwSupp, hwa, hwb⟩ := mem_interiorVertices.mp hwInt
        let M₀ := M - Finsupp.single (Sum.inl w) 1
        let Q₁ := Q.takeUntil w hwSupp; let Q₂ := Q.dropUntil w hwSupp
        have hsum : Q₁.length + Q₂.length = n := by
          rw [← hQlen, ← SimpleGraph.Walk.length_append, Q.take_spec hwSupp]
        have hq₁ := length_takeUntil_pos_of_ne_start hwSupp hwa
        have hq₂ := length_dropUntil_pos_of_ne_end hwSupp hwb
        have hodd₁ : Odd Q₁.length := Nat.not_even_iff_odd.mp fun hev ↦
          hw_nOdd ((mem_oddPosVertices_iff_even_length_takeUntil hQ hwInt hwSupp).mpr hev)
        have hodd₂ : Odd Q₂.length := Nat.not_even_iff_odd.mp fun hev₂ ↦
          (Nat.not_odd_iff_even.mpr (hQlen ▸ hQev)) (hsum ▸ hodd₁.add_even hev₂)
        have hI := interiorVertices_takeUntil_union_dropUntil hQ hwInt hwSupp
        have hcov : ∀ z ∈ interiorVertices Q₁ ∪ interiorVertices Q₂,
            1 ≤ M₀ (Sum.inl z) ∨ 1 ≤ M₀ (Sum.inr z) := fun z hz ↦ by
          have hp := Finset.mem_sdiff.mp (hI ▸ hz)
          simpa [M₀, Finset.mem_singleton.not.mp hp.2] using hQM z hp.1
        obtain ⟨hid, hdeg⟩ := evenBinomial_split_step_deg (K := K) hab hwa M₀
        rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hwM : _ ≤ M), hid]
        exact isRemainder_zero_sub
          ((ih Q₁.length (by dsimp only [Q₁, Q₂] at *; omega) Q₁ _ rfl (hQ.takeUntil hwSupp)
            hwa.symm fun z hz ↦ hasVar_mono_add _ _ (hcov z (Finset.mem_union_left _ hz))).1
            hodd₁)
          ((ih Q₂.length (by dsimp only [Q₁, Q₂] at *; omega) Q₂ _ rfl (hQ.dropUntil hwSupp)
            hwb fun z hz ↦ hasVar_mono_add _ _ (hcov z (Finset.mem_union_right _ hz))).1
            hodd₂) hdeg

/-- Full zero-remainder reduction modulo `treeGroebnerSet T K` whenever every interior vertex of a
path `P` carries either `x_w` or `y_w` in `M`. -/
theorem isRemainder_binomial_path_zero {V : Type*} {T : SimpleGraph V} {K : Type*}
    [Field K] [LinearOrder V] [WellFoundedGT V] {u v : V} (P : T.Walk u v) (hP : P.IsPath)
    (huv : u ≠ v) (M : V ⊕ V →₀ ℕ)
    (hM : ∀ w ∈ interiorVertices P, 1 ≤ M (Sum.inl w) ∨ 1 ≤ M (Sum.inr w)) :
    (Odd P.length → (lssOrder V).IsRemainder
      (MvPolynomial.monomial M (1 : K) * (xVar u * xVar v + yVar u * yVar v))
      (treeGroebnerSet T K) 0) ∧
    (Even P.length → (lssOrder V).IsRemainder
      (MvPolynomial.monomial M (1 : K) * (xVar u * yVar v - xVar v * yVar u))
      (treeGroebnerSet T K) 0) :=
  isRemainder_binomial_path_zero_aux T K P.length P M rfl hP huv hM

/-- Mode-dispatched zero-remainder reduction for an odd-length path binomial. -/
theorem rem_odd_of_mode {V : Type*} {T : SimpleGraph V} {K : Type*} [Field K]
    [LinearOrder V] [WellFoundedGT V] {G : Set (MvPolynomial (V ⊕ V) K)}
    (hG_odd : ∀ {a b : V} (Q : T.Walk a b), Q.IsPath → a < b → Odd Q.length → gOddPath T K Q ∈ G)
    {u v : V} (R : T.Walk u v) (hR : R.IsPath) (huv : u ≠ v) (hRodd : Odd R.length)
    (M : V ⊕ V →₀ ℕ)
    (hmode : (∀ w ∈ interiorVertices R, 1 ≤ M (Sum.inr w)) ∨ (treeGroebnerSet T K ⊆ G ∧
      ∀ w ∈ interiorVertices R, 1 ≤ M (Sum.inl w) ∨ 1 ≤ M (Sum.inr w))) :
    (lssOrder V).IsRemainder
      (MvPolynomial.monomial M (1 : K) * (xVar u * xVar v + yVar u * yVar v)) G 0 :=
  hmode.elim (fun hy ↦ isRemainder_oddBinomial_of_y hG_odd R hR huv hRodd hy)
    fun ⟨hsub, hv⟩ ↦ ((isRemainder_binomial_path_zero R hR huv M hv).1 hRodd).zero_mono hsub

/-- Mode-dispatched zero-remainder reduction for an even-length path binomial. -/
theorem rem_even_of_mode {V : Type*} {T : SimpleGraph V} {K : Type*} [Field K]
    [LinearOrder V] [WellFoundedGT V] {G : Set (MvPolynomial (V ⊕ V) K)}
    (hG_even : ∀ {a b : V} (Q : T.Walk a b), Q.IsPath → a < b → Even Q.length →
      gEvenPath T K Q ∅ ∈ G)
    {u v : V} (R : T.Walk u v) (hR : R.IsPath) (huv : u ≠ v) (hRev : Even R.length)
    (M : V ⊕ V →₀ ℕ)
    (hmode : (∀ w ∈ interiorVertices R, 1 ≤ M (Sum.inr w)) ∨ (treeGroebnerSet T K ⊆ G ∧
      ∀ w ∈ interiorVertices R, 1 ≤ M (Sum.inl w) ∨ 1 ≤ M (Sum.inr w))) :
    (lssOrder V).IsRemainder
      (MvPolynomial.monomial M (1 : K) * (xVar u * yVar v - xVar v * yVar u)) G 0 :=
  hmode.elim (fun hy ↦ isRemainder_evenBinomial_of_y hG_even R hR huv hRev hy)
    fun ⟨hsub, hv⟩ ↦ ((isRemainder_binomial_path_zero R hR huv M hv).2 hRev).zero_mono hsub

end PathSplitting

end Papers.arxiv_2305_18587
