module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnat Masalkar, Anil Khairnar, Anita
   Lande, Lata Kadam, "On spectrum of the zero-divisor graph of matrix ring", arXiv:2312.09934,
   https://arxiv.org/abs/2312.09934. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Papers.arxiv_2312_09934.Defs
public import Papers.arxiv_2312_09934.SubspaceCharpoly

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Adjacency Spectrum of `H₄` (`arXiv:2312.09934`)

Formalizes the characteristic polynomial and real adjacency eigenvalue multiset of the induced
subgraph `H₄` (`subgraphH4 F`, via the graph isomorphism `h4ReducedGraphIsoSubgraphH4 F` with the
reduced off-diagonal model `h4ReducedGraph {a : F // a ≠ 0}`) from Section 2 of
Masalkar–Khairnar–Lande–Kadam,
*"On spectrum of the zero-divisor graph of matrix ring"* (`arXiv:2312.09934v1`, lines 377–400):
- The general case `3 ≤ fieldOrderPred F` (`n = |F| - 1 ≥ 3`).
- The degenerate boundary cases `F = ZMod 2` (`n = 1`, empty vertex set) and `F = ZMod 3`
  (`n = 2`, two adjacent vertices with spectrum `{1¹, (-1)¹}`).

## Main declarations

- **General `H₄` spectrum (`3 ≤ fieldOrderPred F`)**:
  `two_dvd_fieldOrderPred_mul_sub_three`, `isHermitian_adjMatrix_subgraphH4`,
  `h4ReducedGraph`, `h4ReducedGraph_adj`, `instDecidableRelH4ReducedGraphAdj`,
  `isHermitian_adjMatrix_h4ReducedGraph`, `charpoly_adjMatrix_h4ReducedGraph`,
  `roots_charpoly_adjMatrix_h4ReducedGraph`, `h4ReducedGraphIsoSubgraphH4`,
  `instFintypeH4Vert`, `charpoly_adjMatrix_subgraphH4`,
  `roots_charpoly_adjMatrix_subgraphH4`.
- **Boundary cases for `H₄` (`n = 1, 2`)**:
  `isEmpty_h4ReducedGraph_zmod_two`, `charpoly_adjMatrix_h4ReducedGraph_zmod_two`,
  `roots_charpoly_adjMatrix_h4ReducedGraph_zmod_two`,
  `charpoly_adjMatrix_h4ReducedGraph_zmod_three`,
  `roots_charpoly_adjMatrix_h4ReducedGraph_zmod_three`,
  `isEmpty_subgraphH4_zmod_two`, `charpoly_adjMatrix_subgraphH4_zmod_two`,
  `roots_charpoly_adjMatrix_subgraphH4_zmod_two`,
  `charpoly_adjMatrix_subgraphH4_zmod_three`,
  `roots_charpoly_adjMatrix_subgraphH4_zmod_three`.

## Source correspondence

Corresponds to `Spectra_paper_cco.tex` (lines 377–400).
-/

namespace Papers.arxiv_2312_09934

public section

open scoped Polynomial Matrix

section SubgraphH4Spectrum

/-- For any finite field `F` with `3 ≤ fieldOrderPred F`, `2` divides `n * (n - 3)`. -/
theorem two_dvd_fieldOrderPred_mul_sub_three (F : Type*) [Fintype F]
    (hn : 3 ≤ fieldOrderPred F) :
    2 ∣ fieldOrderPred F * (fieldOrderPred F - 3) := by
  set n := fieldOrderPred F
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk]; exact ⟨k * (k + k - 3), by ring⟩
  · have hk1 : 1 ≤ k := by omega
    have hsub : 2 * k + 1 - 3 = 2 * (k - 1) := by omega
    rw [hk, hsub]; exact ⟨(2 * k + 1) * (k - 1), by ring⟩

/-- The real adjacency matrix of `subgraphH4 F` is Hermitian. -/
theorem isHermitian_adjMatrix_subgraphH4 (F : Type*) [Field F]
    [DecidableRel (subgraphH4 F).Adj] :
    ((subgraphH4 F).adjMatrix ℝ).IsHermitian :=
  SimpleGraph.isHermitian_adjMatrix_real (subgraphH4 F)

/-- Reduced projective-coordinate model of `H₄` on off-diagonal nonzero pairs
`{p : {a : F // a ≠ 0} × {a : F // a ≠ 0} // p.1 ≠ p.2}`: distinct pairs `(u₁, v₁) ≠ (u₂, v₂)` are
adjacent iff `u₁ = v₂ ∨ v₁ = u₂`. -/
def h4ReducedGraph (U : Type*) :
    SimpleGraph {p : U × U // p.1 ≠ p.2} where
  Adj p q := p ≠ q ∧ (p.1.1 = q.1.2 ∨ p.1.2 = q.1.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (h.2.imp Eq.symm Eq.symm).symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `h4ReducedGraph`. -/
@[simp, grind =]
theorem h4ReducedGraph_adj {U : Type*} (p q : {p : U × U // p.1 ≠ p.2}) :
    (h4ReducedGraph U).Adj p q ↔ p ≠ q ∧ (p.1.1 = q.1.2 ∨ p.1.2 = q.1.1) := by
  rfl

instance instDecidableRelH4ReducedGraphAdj {U : Type*} [DecidableEq U] :
    DecidableRel (h4ReducedGraph U).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p ≠ q ∧ (p.1.1 = q.1.2 ∨ p.1.2 = q.1.1)))

/-- The real adjacency matrix of `h4ReducedGraph U` is Hermitian. -/
theorem isHermitian_adjMatrix_h4ReducedGraph (U : Type*) [DecidableEq U] :
    ((h4ReducedGraph U).adjMatrix ℝ).IsHermitian :=
  SimpleGraph.isHermitian_adjMatrix_real (h4ReducedGraph U)

private lemma h4ReducedGraph_mulVec_apply {U : Type*} [Fintype U] [DecidableEq U]
    (x : {p : U × U // p.1 ≠ p.2} → ℝ) (u v : U) (huv : u ≠ v) :
    ((h4ReducedGraph U).adjMatrix ℝ *ᵥ x) ⟨(u, v), huv⟩ =
      (∑ w : U, if h : v ≠ w then x ⟨(v, w), h⟩ else 0) +
        (∑ w : U, if h : w ≠ u then x ⟨(w, u), h⟩ else 0) -
        (if h : v ≠ u then x ⟨(v, u), h⟩ else 0) := by
  let X : U × U → ℝ := fun p ↦ if h : p.1 ≠ p.2 then x ⟨p, h⟩ else 0
  change ((h4ReducedGraph U).adjMatrix ℝ *ᵥ x) ⟨(u, v), huv⟩ =
    (∑ w : U, X (v, w)) + (∑ w : U, X (w, u)) - X (v, u)
  rw [Matrix.mulVec, dotProduct]
  have hsum_emb :
      ∑ q : {p : U × U // p.1 ≠ p.2}, (h4ReducedGraph U).adjMatrix ℝ ⟨(u, v), huv⟩ q * x q =
        ∑ p : U × U, (if (u, v) ≠ p ∧ (u = p.2 ∨ v = p.1) then (1 : ℝ) else 0) * X p := by
    have hq_eq : ∀ q : {p : U × U // p.1 ≠ p.2},
        (h4ReducedGraph U).adjMatrix ℝ ⟨(u, v), huv⟩ q * x q =
          (if (u, v) ≠ q.1 ∧ (u = q.1.2 ∨ v = q.1.1) then (1 : ℝ) else 0) * X q.1 := fun q ↦ by
      simp [X, q.2, SimpleGraph.adjMatrix_apply, h4ReducedGraph, ne_eq, Subtype.ext_iff]
    simp_rw [hq_eq]
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : U × U ↦ p.1 ≠ p.2)
      (fun _ ↦ by simp)
      (fun p ↦ (if (u, v) ≠ p ∧ (u = p.2 ∨ v = p.1) then (1 : ℝ) else 0) * X p),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : U × U ↦ p.1 ≠ p.2)]
    have hzero : ∑ p ∈ Finset.univ.filter (fun p : U × U ↦ ¬p.1 ≠ p.2),
        (if (u, v) ≠ p ∧ (u = p.2 ∨ v = p.1) then (1 : ℝ) else 0) * X p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by simp [X, (Finset.mem_filter.mp hp).2]
    rw [hzero, add_zero]
  rw [hsum_emb, Fintype.sum_prod_type]
  have hrow_v : ∑ w : U, (if (u, v) ≠ (v, w) ∧ (u = w ∨ v = v) then (1 : ℝ) else 0) * X (v, w) =
      ∑ w : U, X (v, w) := Finset.sum_congr rfl fun w _ ↦ by
    have hne : (u, v) ≠ (v, w) := fun h ↦ huv (Prod.mk.inj h).1; simp [hne]
  have hcol_u : ∑ w : U, (if (u, v) ≠ (w, u) ∧ (u = u ∨ v = w) then (1 : ℝ) else 0) * X (w, u) =
      ∑ w : U, X (w, u) := Finset.sum_congr rfl fun w _ ↦ by
    have hne : (u, v) ≠ (w, u) := fun h ↦ huv (Prod.mk.inj h).2.symm; simp [hne]
  have hother : ∀ a ∈ Finset.univ.erase v,
      ∑ b : U, (if (u, v) ≠ (a, b) ∧ (u = b ∨ v = a) then (1 : ℝ) else 0) * X (a, b) =
        X (a, u) := by
    intro a ha; have hav : a ≠ v := (Finset.mem_erase.mp ha).1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hbu :
        (if (u, v) ≠ (a, u) ∧ (u = u ∨ v = a) then (1 : ℝ) else 0) * X (a, u) = X (a, u) := by
      have hne : (u, v) ≠ (a, u) := fun h ↦ huv (Prod.mk.inj h).2.symm; simp [hne]
    have hrest : ∑ b ∈ Finset.univ.erase u,
        (if (u, v) ≠ (a, b) ∧ (u = b ∨ v = a) then (1 : ℝ) else 0) * X (a, b) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        have hbu' : b ≠ u := (Finset.mem_erase.mp hb).1; simp [hbu'.symm, hav.symm]
    rw [hbu, hrest, add_zero]
  nth_rw 1 [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  rw [hrow_v, Finset.sum_congr rfl hother]
  have hcol_split : X (v, u) + ∑ a ∈ Finset.univ.erase v, X (a, u) = ∑ a : U, X (a, u) :=
    Finset.add_sum_erase Finset.univ (fun a ↦ X (a, u)) (Finset.mem_univ v)
  linarith

private lemma card_offDiag_eq (U : Type*) [Fintype U] [DecidableEq U] :
    Fintype.card {p : U × U // p.1 ≠ p.2} = Fintype.card U * (Fintype.card U - 1) := by
  let splitProd : (U × U) ≃ {p : U × U // p.1 ≠ p.2} ⊕ U :=
    { toFun := fun p ↦ if h : p.1 ≠ p.2 then Sum.inl ⟨p, h⟩ else Sum.inr p.1
      invFun := Sum.elim Subtype.val (fun u ↦ (u, u))
      left_inv := fun ⟨u, v⟩ ↦ by
        dsimp only; split_ifs with h
        · rfl
        · have heq : u = v := not_not.mp h; subst heq; rfl
      right_inv := fun s ↦ by
        rcases s with ⟨⟨u, v⟩, huv⟩ | u
        · simp only [Sum.elim_inl]; exact dite_eq_left huv
        · simp }
  have hc := Fintype.card_congr splitProd
  simp only [Fintype.card_prod, Fintype.card_sum] at hc
  cases hn : Fintype.card U with
  | zero => simp [hn]
  | succ k =>
    have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    simp only [hn, Nat.add_sub_cancel] at hc ⊢; omega

private lemma sum_dite_row_eq {U : Type*} [Fintype U] [DecidableEq U] (a : U) (g : U → ℝ) :
    (∑ w : U, if a ≠ w then g w else 0) = (∑ w : U, g w) - g a := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ite_eq_right (fun h ↦ absurd rfl h),
    zero_add, ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ a)]
  have hc : ∀ w ∈ Finset.univ.erase a, (if a ≠ w then g w else 0) = g w :=
    fun w hw ↦ ite_eq_left_iff.mpr fun nh ↦ absurd (Finset.mem_erase.mp hw).1.symm nh
  rw [Finset.sum_congr rfl hc]; ring

private lemma sum_dite_col_eq {U : Type*} [Fintype U] [DecidableEq U] (a : U) (g : U → ℝ) :
    (∑ w : U, if w ≠ a then g w else 0) = (∑ w : U, g w) - g a := by
  have hc : ∀ w : U, (if w ≠ a then g w else 0) = if a ≠ w then g w else 0 := fun w ↦ by
    by_cases h : w = a
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hc]; exact sum_dite_row_eq a g

private lemma charpoly_adjMatrix_h4ReducedGraph_of_three_le {U : Type*} [Fintype U] [DecidableEq U]
    (hcard : 3 ≤ Fintype.card U) :
    ((h4ReducedGraph U).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 * (Fintype.card U : ℝ) - 3)) *
        (Polynomial.X - Polynomial.C ((Fintype.card U : ℝ) - 3)) ^ (Fintype.card U - 1) *
        (Polynomial.X + Polynomial.C ((Fintype.card U : ℝ) - 1)) ^ (Fintype.card U - 1) *
        (Polynomial.X + 1) ^ (Fintype.card U * (Fintype.card U - 3) / 2) *
        (Polynomial.X - 1) ^ (Fintype.card U * (Fintype.card U - 3) / 2 + 1) := by
  let n := Fintype.card U
  have hn_pos : 0 < n := by omega
  have hnonempty : Nonempty U := Fintype.card_pos_iff.mp hn_pos
  let V := {p : U × U // p.1 ≠ p.2} → ℝ
  let resOff : (U × U → ℝ) →ₗ[ℝ] V :=
    { toFun := fun X q ↦ X q.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  -- 1. All-ones eigenspace (eigenvalue `2n - 3`, dim 1)
  let W0 : Submodule ℝ V := Submodule.span ℝ {(1 : V)}
  have hW0_fin : Module.finrank ℝ W0 = 1 := by
    have hne_off : Nonempty {p : U × U // p.1 ≠ p.2} := Fintype.card_pos_iff.mp (by
      rw [card_offDiag_eq]; cases hn : Fintype.card U with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; exact Nat.mul_pos (by omega) (by omega))
    exact @finrank_span_one_pi {p : U × U // p.1 ≠ p.2} hne_off
  have hW0_eig : ∀ x ∈ W0, ((h4ReducedGraph U).adjMatrix ℝ).mulVecLin x =
      (2 * (n : ℝ) - 3) • x := by
    intro x hx; rw [Submodule.mem_span_singleton] at hx; obtain ⟨c, rfl⟩ := hx
    rw [map_smul, smul_comm]; congr 1; funext ⟨⟨u, v⟩, huv⟩
    simp only [Matrix.mulVecLin_apply]
    rw [h4ReducedGraph_mulVec_apply (1 : V) u v huv, dite_eq_left huv.symm]
    change (∑ _ : U, if v ≠ _ then (1 : ℝ) else 0) +
      (∑ _ : U, if _ ≠ u then (1 : ℝ) else 0) - 1 = (2 * (n : ℝ) - 3) * 1
    rw [sum_dite_row_eq v (fun _ ↦ (1 : ℝ)), sum_dite_col_eq u (fun _ ↦ (1 : ℝ))]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change (n : ℝ) - 1 + ((n : ℝ) - 1) - 1 = _; ring
  -- 2. Symmetric zero-sum-vector lift `f(u) + f(v)` (eigenvalue `n - 3`, dim `n - 1`)
  let plusLin := resOff.comp (symVecLift U)
  have hplus_inj : Function.Injective plusLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f h0; rw [LinearMap.mem_ker] at h0; apply Subtype.ext; funext u
    have hcard_erase1 : 1 < (Finset.univ.erase u).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
    obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase u).card)
    have hvu : v ≠ u := (Finset.mem_erase.mp hv_mem).1
    obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hv_mem]; omega : 0 < ((Finset.univ.erase u).erase v).card)
    have hwv : w ≠ v := (Finset.mem_erase.mp hw_mem).1
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).1
    have h1 : f.1 u + f.1 v = 0 := congrFun h0 ⟨(u, v), hvu.symm⟩
    have h2 : f.1 u + f.1 w = 0 := congrFun h0 ⟨(u, w), hwu.symm⟩
    have h3 : f.1 v + f.1 w = 0 := congrFun h0 ⟨(v, w), hwv.symm⟩
    change f.1 u = 0; linarith
  let W1 : Submodule ℝ V := LinearMap.range plusLin
  have hW1_fin : Module.finrank ℝ W1 = n - 1 := by
    rw [(LinearEquiv.ofInjective plusLin hplus_inj).symm.finrank_eq]
    have hz := finrank_zeroSumVecSubspace U; omega
  have hW1_eig : ∀ x ∈ W1, ((h4ReducedGraph U).adjMatrix ℝ).mulVecLin x = ((n : ℝ) - 3) • x := by
    rintro _ ⟨⟨f, hf⟩, rfl⟩; funext ⟨⟨u, v⟩, huv⟩
    simp only [Matrix.mulVecLin_apply, plusLin, LinearMap.comp_apply, resOff, LinearMap.coe_mk,
      AddHom.coe_mk, symVecLift_apply]
    rw [h4ReducedGraph_mulVec_apply _ u v huv, dite_eq_left huv.symm]
    change (∑ w : U, if v ≠ w then f v + f w else 0) +
      (∑ w : U, if w ≠ u then f w + f u else 0) - (f v + f u) = ((n : ℝ) - 3) * (f u + f v)
    rw [sum_dite_row_eq v (fun w ↦ f v + f w), sum_dite_col_eq u (fun w ↦ f w + f u)]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (n : ℝ) * f v + (∑ w : U, f w) - (f v + f v) +
      ((∑ w : U, f w) + (n : ℝ) * f u - (f u + f u)) - (f v + f u) = _
    rw [hf]; ring
  -- 3. Skew-symmetric zero-sum-vector lift `g(u) - g(v)` (eigenvalue `-(n - 1)`, dim `n - 1`)
  let minusLin := resOff.comp (skewVecLift U)
  have hminus_inj : Function.Injective minusLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g h0; rw [LinearMap.mem_ker] at h0; apply Subtype.ext; funext u
    have hconst : ∀ v : U, g.1 v = g.1 u := fun v ↦ by
      by_cases hvu : v = u
      · rw [hvu]
      · have hdiff : g.1 v - g.1 u = 0 := congrFun h0 ⟨(v, u), hvu⟩; linarith
    have hsum : ∑ v : U, g.1 v = (n : ℝ) * g.1 u := by
      rw [Finset.sum_congr rfl fun v _ ↦ hconst v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change g.1 u = 0; exact (mul_eq_zero.mp (by rw [← hsum, g.2])).resolve_left hn_ne
  let W2 : Submodule ℝ V := LinearMap.range minusLin
  have hW2_fin : Module.finrank ℝ W2 = n - 1 := by
    rw [(LinearEquiv.ofInjective minusLin hminus_inj).symm.finrank_eq]
    have hz := finrank_zeroSumVecSubspace U; omega
  have hW2_eig : ∀ x ∈ W2, ((h4ReducedGraph U).adjMatrix ℝ).mulVecLin x =
      (-((n : ℝ) - 1)) • x := by
    rintro _ ⟨⟨g, hg⟩, rfl⟩; funext ⟨⟨u, v⟩, huv⟩
    simp only [Matrix.mulVecLin_apply, minusLin, LinearMap.comp_apply, resOff, LinearMap.coe_mk,
      AddHom.coe_mk, skewVecLift_apply]
    rw [h4ReducedGraph_mulVec_apply _ u v huv, dite_eq_left huv.symm]
    change (∑ w : U, if v ≠ w then g v - g w else 0) +
      (∑ w : U, if w ≠ u then g w - g u else 0) - (g v - g u) = (-((n : ℝ) - 1)) * (g u - g v)
    rw [sum_dite_row_eq v (fun w ↦ g v - g w), sum_dite_col_eq u (fun w ↦ g w - g u)]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (n : ℝ) * g v - (∑ w : U, g w) - (g v - g v) +
      ((∑ w : U, g w) - (n : ℝ) * g u - (g u - g u)) - (g v - g u) = _
    rw [hg]; ring
  -- 4. Symmetric zero-diagonal zero-row-sum subspace (eigenvalue `-1`, dim `n(n - 3)/2`)
  let resSymZD : symZDZeroRowSumSubspace U →ₗ[ℝ] V :=
    resOff.domRestrict (symZDZeroRowSumSubspace U)
  have hresSymZD_inj : Function.Injective resSymZD := by
    intro ⟨X, hX⟩ ⟨Y, hY⟩ hEq; apply Subtype.ext; funext ⟨u, v⟩; change X (u, v) = Y (u, v)
    change (∀ p q : U, X (p, q) = X (q, p)) ∧ (∀ p : U, X (p, p) = 0) ∧
      ∀ p : U, ∑ q : U, X (p, q) = 0 at hX
    change (∀ p q : U, Y (p, q) = Y (q, p)) ∧ (∀ p : U, Y (p, p) = 0) ∧
      ∀ p : U, ∑ q : U, Y (p, q) = 0 at hY
    by_cases huv : u = v
    · subst huv; rw [hX.2.1 u, hY.2.1 u]
    · exact congrFun hEq ⟨(u, v), huv⟩
  let W3 : Submodule ℝ V := LinearMap.range resSymZD
  have hW3_fin : Module.finrank ℝ W3 = n * (n - 3) / 2 := by
    rw [(LinearEquiv.ofInjective resSymZD hresSymZD_inj).symm.finrank_eq]
    have hzd := finrank_symZDZeroRowSumSubspace U hcard
    change 2 * Module.finrank ℝ (symZDZeroRowSumSubspace U) = n * (n - 3) at hzd; omega
  have hW3_eig : ∀ x ∈ W3, ((h4ReducedGraph U).adjMatrix ℝ).mulVecLin x = (-1 : ℝ) • x := by
    rintro _ ⟨⟨X, hX⟩, rfl⟩; funext ⟨⟨u, v⟩, huv⟩
    simp only [Matrix.mulVecLin_apply, resSymZD, LinearMap.domRestrict_apply, resOff,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [h4ReducedGraph_mulVec_apply _ u v huv, dite_eq_left huv.symm]
    change (∑ w : U, if v ≠ w then X (v, w) else 0) +
      (∑ w : U, if w ≠ u then X (w, u) else 0) - X (v, u) = (-1 : ℝ) * X (u, v)
    rw [sum_dite_row_eq v (fun w ↦ X (v, w)), sum_dite_col_eq u (fun w ↦ X (w, u)),
      Finset.sum_congr rfl fun w _ ↦ hX.1 w u, hX.2.2 v, hX.2.2 u, hX.2.1 v, hX.2.1 u, hX.1 v u]
    ring
  -- 5. Skew-symmetric zero-row-sum subspace (eigenvalue `1`, dim `n(n - 3)/2 + 1`)
  let resSkew : skewZeroRowSumSubspace U →ₗ[ℝ] V := resOff.domRestrict (skewZeroRowSumSubspace U)
  have hresSkew_inj : Function.Injective resSkew := by
    intro ⟨X, hX⟩ ⟨Y, hY⟩ hEq; apply Subtype.ext; funext ⟨u, v⟩; change X (u, v) = Y (u, v)
    by_cases huv : u = v
    · subst huv; have hX0 := hX.1 u u; have hY0 := hY.1 u u; linarith
    · exact congrFun hEq ⟨(u, v), huv⟩
  let W4 : Submodule ℝ V := LinearMap.range resSkew
  have hW4_fin : Module.finrank ℝ W4 = n * (n - 3) / 2 + 1 := by
    rw [(LinearEquiv.ofInjective resSkew hresSkew_inj).symm.finrank_eq]
    have hsk := finrank_skewZeroRowSumSubspace U
    change 2 * Module.finrank ℝ (skewZeroRowSumSubspace U) = (n - 1) * (n - 2) at hsk
    rw [show n - 1 = n - 3 + 2 by omega, show n - 2 = n - 3 + 1 by omega] at hsk
    have : (n - 3 + 2) * (n - 3 + 1) = (n - 3 + 3) * (n - 3) + 2 := by ring
    rw [show n - 3 + 3 = n by omega] at this; omega
  have hW4_eig : ∀ x ∈ W4, ((h4ReducedGraph U).adjMatrix ℝ).mulVecLin x = (1 : ℝ) • x := by
    rintro _ ⟨⟨X, hX⟩, rfl⟩; funext ⟨⟨u, v⟩, huv⟩
    simp only [Matrix.mulVecLin_apply, resSkew, LinearMap.domRestrict_apply, resOff,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [h4ReducedGraph_mulVec_apply _ u v huv, dite_eq_left huv.symm]
    change (∑ w : U, if v ≠ w then X (v, w) else 0) +
      (∑ w : U, if w ≠ u then X (w, u) else 0) - X (v, u) = (1 : ℝ) * X (u, v)
    rw [sum_dite_row_eq v (fun w ↦ X (v, w)), sum_dite_col_eq u (fun w ↦ X (w, u))]
    have hcol : ∑ w : U, X (w, u) = -(∑ w : U, X (u, w)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun w _ ↦ hX.1 w u
    have hdiag0 : ∀ a : U, X (a, a) = 0 := fun a ↦ by have := hX.1 a a; linarith
    rw [hcol, hX.2 v, hX.2 u, hdiag0 v, hdiag0 u]; have hskew := hX.1 v u; linarith
  -- 6. Combine the 5 subspaces via symmetry/skew-symmetry parity split
  let W : Fin 5 → Submodule ℝ V := fun i ↦ match i with
    | 0 => W0 | 1 => W1 | 2 => W2 | 3 => W3 | 4 => W4
  let μ : Fin 5 → ℝ := fun i ↦ match i with
    | 0 => 2 * (n : ℝ) - 3 | 1 => (n : ℝ) - 3 | 2 => -((n : ℝ) - 1) | 3 => -1 | 4 => 1
  have hsym_mem : ∀ x ∈ W0 ⊔ W1 ⊔ W3, ∀ p : {p : U × U // p.1 ≠ p.2},
      x p = x ⟨(p.1.2, p.1.1), p.2.symm⟩ := by
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨a, ha, b, hb, rfl⟩
    intro p; change a p + b p + z p = (a + b + z) ⟨(p.1.2, p.1.1), p.2.symm⟩
    have ha' : a p = a ⟨(p.1.2, p.1.1), p.2.symm⟩ := by
      rw [Submodule.mem_span_singleton] at ha; rcases ha with ⟨c, rfl⟩; rfl
    have hb' : b p = b ⟨(p.1.2, p.1.1), p.2.symm⟩ := by
      rcases hb with ⟨f, rfl⟩; change f.1 _ + f.1 _ = f.1 _ + f.1 _; ring
    have hz' : z p = z ⟨(p.1.2, p.1.1), p.2.symm⟩ := by
      rcases hz with ⟨X, rfl⟩; exact X.2.1 p.1.1 p.1.2
    rw [ha', hb', hz']; rfl
  have hskew_mem : ∀ x ∈ W2 ⊔ W4, ∀ p : {p : U × U // p.1 ≠ p.2},
      x p = -x ⟨(p.1.2, p.1.1), p.2.symm⟩ := by
    intro x hx; rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    intro p; change a p + b p = -(a ⟨(p.1.2, p.1.1), p.2.symm⟩ + b ⟨(p.1.2, p.1.1), p.2.symm⟩)
    have ha' : a p = -a ⟨(p.1.2, p.1.1), p.2.symm⟩ := by
      rcases ha with ⟨g, rfl⟩; change g.1 _ - g.1 _ = -(g.1 _ - g.1 _); ring
    have hb' : b p = -b ⟨(p.1.2, p.1.1), p.2.symm⟩ := by
      rcases hb with ⟨X, rfl⟩; exact X.2.1 p.1.1 p.1.2
    rw [ha', hb']; ring
  have hsym_skew_disj : Disjoint (W0 ⊔ W1 ⊔ W3) (W2 ⊔ W4) := by
    rw [Submodule.disjoint_def]; intro x hxs hxk; funext p
    have h1 := hsym_mem x hxs p; have h2 := hskew_mem x hxk p; change x p = 0; linarith
  let Wsym : Fin 3 → Submodule ℝ V := fun i ↦ match i with | 0 => W0 | 1 => W1 | 2 => W3
  let μsym : Fin 3 → ℝ := fun i ↦ match i with | 0 => 2 * (n : ℝ) - 3 | 1 => (n : ℝ) - 3 | 2 => -1
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
  have hsym_disj : ∀ i : Fin 3, Disjoint (Wsym i) (⨆ j : Fin 3, ⨆ (_ : j ≠ i), Wsym j) :=
    disjoint_eigenspaces_of_ne ((h4ReducedGraph U).adjMatrix ℝ).mulVecLin Wsym μsym
      (fun i ↦ by fin_cases i <;> assumption)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [μsym] at hij ⊢ <;> linarith)
  let Wsk : Fin 2 → Submodule ℝ V := fun i ↦ match i with | 0 => W2 | 1 => W4
  let μsk : Fin 2 → ℝ := fun i ↦ match i with | 0 => -((n : ℝ) - 1) | 1 => 1
  have hsk_disj : ∀ i : Fin 2, Disjoint (Wsk i) (⨆ j : Fin 2, ⨆ (_ : j ≠ i), Wsk j) :=
    disjoint_eigenspaces_of_ne ((h4ReducedGraph U).adjMatrix ℝ).mulVecLin Wsk μsk
      (fun i ↦ by fin_cases i <;> assumption)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [μsk] at hij ⊢ <;> linarith)
  have hsym_mem_sub : ∀ r : Fin 3, Wsym r ≤ W0 ⊔ W1 ⊔ W3 := fun r ↦ by
    fin_cases r
    exacts [le_sup_of_le_left le_sup_left, le_sup_of_le_left le_sup_right, le_sup_right]
  have hsk_mem_sub : ∀ r : Fin 2, Wsk r ≤ W2 ⊔ W4 := fun r ↦ by
    fin_cases r; exacts [le_sup_left, le_sup_right]
  have hWsym_lift : ∀ a b : Fin 3, a ≠ b →
      Wsym b ≤ (⨆ j : Fin 3, ⨆ (_ : j ≠ a), Wsym j) ⊔ (W2 ⊔ W4) :=
    fun a b hab ↦ le_sup_of_le_left (le_iSup_of_le b (le_iSup (fun _ : b ≠ a ↦ Wsym b) hab.symm))
  have hWsk_lift : ∀ a b : Fin 2, a ≠ b →
      Wsk b ≤ (⨆ j : Fin 2, ⨆ (_ : j ≠ a), Wsk j) ⊔ (W0 ⊔ W1 ⊔ W3) :=
    fun a b hab ↦ le_sup_of_le_left (le_iSup_of_le b (le_iSup (fun _ : b ≠ a ↦ Wsk b) hab.symm))
  have hdisj_sym : ∀ (r : Fin 3) (i : Fin 5), W i = Wsym r →
      (∀ j : Fin 5, j ≠ i → W j ≤ (⨆ l : Fin 3, ⨆ (_ : l ≠ r), Wsym l) ⊔ (W2 ⊔ W4)) →
      Disjoint (W i) (⨆ j : Fin 5, ⨆ (_ : j ≠ i), W j) := fun r i hr hle ↦ by
    rw [hr]; exact (disjoint_of_sup_split hsym_skew_disj (hsym_disj r)
      (hsym_mem_sub r) (iSup_le fun j ↦ iSup_le fun _ ↦ hsym_mem_sub j)).mono_right
      (iSup_le fun j ↦ iSup_le fun hj ↦ hle j hj)
  have hdisj_sk : ∀ (r : Fin 2) (i : Fin 5), W i = Wsk r →
      (∀ j : Fin 5, j ≠ i → W j ≤ (⨆ l : Fin 2, ⨆ (_ : l ≠ r), Wsk l) ⊔ (W0 ⊔ W1 ⊔ W3)) →
      Disjoint (W i) (⨆ j : Fin 5, ⨆ (_ : j ≠ i), W j) := fun r i hr hle ↦ by
    rw [hr]; exact (disjoint_of_sup_split hsym_skew_disj.symm (hsk_disj r)
      (hsk_mem_sub r) (iSup_le fun j ↦ iSup_le fun _ ↦ hsk_mem_sub j)).mono_right
      (iSup_le fun j ↦ iSup_le fun hj ↦ hle j hj)
  have hdisj : ∀ i : Fin 5, Disjoint (W i) (⨆ j : Fin 5, ⨆ (_ : j ≠ i), W j) := by
    intro i; fin_cases i
    · refine hdisj_sym 0 0 rfl fun j hj ↦ ?_
      fin_cases j
      exacts [absurd rfl hj, hWsym_lift 0 1 (by decide), le_sup_of_le_right le_sup_left,
        hWsym_lift 0 2 (by decide), le_sup_of_le_right le_sup_right]
    · refine hdisj_sym 1 1 rfl fun j hj ↦ ?_
      fin_cases j
      exacts [hWsym_lift 1 0 (by decide), absurd rfl hj, le_sup_of_le_right le_sup_left,
        hWsym_lift 1 2 (by decide), le_sup_of_le_right le_sup_right]
    · refine hdisj_sk 0 2 rfl fun j hj ↦ ?_
      fin_cases j; exacts [le_sup_of_le_right (le_sup_of_le_left le_sup_left),
        le_sup_of_le_right (le_sup_of_le_left le_sup_right), absurd rfl hj,
        le_sup_of_le_right le_sup_right, hWsk_lift 0 1 (by decide)]
    · refine hdisj_sym 2 3 rfl fun j hj ↦ ?_
      fin_cases j; exacts [hWsym_lift 2 0 (by decide), hWsym_lift 2 1 (by decide),
        le_sup_of_le_right le_sup_left, absurd rfl hj, le_sup_of_le_right le_sup_right]
    · refine hdisj_sk 1 4 rfl fun j hj ↦ ?_
      fin_cases j; exacts [le_sup_of_le_right (le_sup_of_le_left le_sup_left),
        le_sup_of_le_right (le_sup_of_le_left le_sup_right), hWsk_lift 1 0 (by decide),
        le_sup_of_le_right le_sup_right, absurd rfl hj]
  have heven_n : 2 ∣ n * (n - 3) := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]; exact ⟨k * (k + k - 3), by ring⟩
    · have hk1 : 1 ≤ k := by omega
      have hsub : 2 * k + 1 - 3 = 2 * (k - 1) := by omega
      rw [hk, hsub]; exact ⟨(2 * k + 1) * (k - 1), by ring⟩
  have hsum : ∑ i : Fin 5, Module.finrank ℝ (W i) = Module.finrank ℝ V := by
    rw [Fin.sum_univ_five]; dsimp only [W, V]; rw [Module.finrank_pi]
    rw [hW0_fin, hW1_fin, hW2_fin, hW3_fin, hW4_fin, card_offDiag_eq]
    have hdiv : 2 * (n * (n - 3) / 2) = n * (n - 3) := Nat.mul_div_cancel' heven_n
    have h1 : n - 1 = n - 3 + 2 := by omega
    have hquad : n * (n - 3 + 2) = n * (n - 3) + 2 * n := by ring
    change 1 + (n - 1) + (n - 1) + n * (n - 3) / 2 + (n * (n - 3) / 2 + 1) = n * (n - 1)
    rw [h1]; omega
  rw [← Matrix.charpoly_mulVecLin,
    charpoly_eq_prod_of_disjoint_eigenspaces ((h4ReducedGraph U).adjMatrix ℝ).mulVecLin W μ
      hdisj hsum (by intro i; fin_cases i <;> assumption),
    Fin.prod_univ_five]
  dsimp only [W, μ]; rw [hW0_fin, hW1_fin, hW2_fin, hW3_fin, hW4_fin]
  simp only [pow_one, map_neg, sub_neg_eq_add, map_one]; rfl

private lemma card_nonzero_eq_fieldOrderPred (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card {a : F // a ≠ 0} = fieldOrderPred F := by
  have hc : Fintype.card {a : F // a ≠ 0} + 1 = Fintype.card F := by
    let splitZero : F ≃ {a : F // a ≠ 0} ⊕ Unit :=
      { toFun := fun a ↦ if h : a ≠ 0 then Sum.inl ⟨a, h⟩ else Sum.inr ()
        invFun := Sum.elim Subtype.val (fun _ ↦ 0)
        left_inv := fun a ↦ by
          dsimp only; split_ifs with h
          · simp
          · push Not at h; simp [h]
        right_inv := fun s ↦ by
          rcases s with ⟨a, ha⟩ | ⟨⟩
          · simp only [Sum.elim_inl]; exact dite_eq_left ha
          · simp }
    rw [Fintype.card_congr splitZero, Fintype.card_sum, Fintype.card_unit]
  rw [fieldOrderPred_def]; omega

/-- **Spectrum of `H₄` (`Spectra_paper_cco.tex`, lines 377–400)**: for any finite field `F` with
`3 ≤ fieldOrderPred F` (`n = |F| - 1`), the real adjacency characteristic polynomial of
`H₄` (`h4ReducedGraph {a : F // a ≠ 0}`) factors as
`(X - (2n - 3)) * (X - (n - 3))^(n - 1) * (X + (n - 1))^(n - 1) *`
`(X + 1)^(n(n - 3)/2) * (X - 1)^(n(n - 3)/2 + 1)`. -/
theorem charpoly_adjMatrix_h4ReducedGraph (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hn : 3 ≤ fieldOrderPred F) :
    ((h4ReducedGraph {a : F // a ≠ 0}).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 * (fieldOrderPred F : ℝ) - 3)) *
        (Polynomial.X - Polynomial.C ((fieldOrderPred F : ℝ) - 3)) ^ (fieldOrderPred F - 1) *
        (Polynomial.X + Polynomial.C ((fieldOrderPred F : ℝ) - 1)) ^ (fieldOrderPred F - 1) *
        (Polynomial.X + 1) ^ (fieldOrderPred F * (fieldOrderPred F - 3) / 2) *
        (Polynomial.X - 1) ^ (fieldOrderPred F * (fieldOrderPred F - 3) / 2 + 1) := by
  have hc := card_nonzero_eq_fieldOrderPred F
  rw [charpoly_adjMatrix_h4ReducedGraph_of_three_le (by omega), hc]

/-- **Eigenvalue multiset of `H₄` (`Spectra_paper_cco.tex`, lines 377–400)**: for any finite field
`F` with `3 ≤ n` (`n = fieldOrderPred F`), the multiset of real adjacency eigenvalues of `H₄` is
`{(2n - 3)¹, (n - 3)^{n - 1}, (-(n - 1))^{n - 1}, (-1)^{n(n - 3)/2}, 1^{n(n - 3)/2 + 1}}`. -/
theorem roots_charpoly_adjMatrix_h4ReducedGraph (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hn : 3 ≤ fieldOrderPred F) :
    (((h4ReducedGraph {a : F // a ≠ 0}).adjMatrix ℝ).charpoly).roots =
      Multiset.replicate 1 (2 * (fieldOrderPred F : ℝ) - 3) +
        Multiset.replicate (fieldOrderPred F - 1) ((fieldOrderPred F : ℝ) - 3) +
        Multiset.replicate (fieldOrderPred F - 1) (-((fieldOrderPred F : ℝ) - 1)) +
        Multiset.replicate (fieldOrderPred F * (fieldOrderPred F - 3) / 2) (-1) +
        Multiset.replicate (fieldOrderPred F * (fieldOrderPred F - 3) / 2 + 1) 1 := by
  rw [charpoly_adjMatrix_h4ReducedGraph F hn, show
    (Polynomial.X - Polynomial.C (2 * (fieldOrderPred F : ℝ) - 3)) *
      (Polynomial.X - Polynomial.C ((fieldOrderPred F : ℝ) - 3)) ^ (fieldOrderPred F - 1) *
      (Polynomial.X + Polynomial.C ((fieldOrderPred F : ℝ) - 1)) ^ (fieldOrderPred F - 1) *
      (Polynomial.X + (1 : ℝ[X])) ^ (fieldOrderPred F * (fieldOrderPred F - 3) / 2) *
      (Polynomial.X - (1 : ℝ[X])) ^ (fieldOrderPred F * (fieldOrderPred F - 3) / 2 + 1) =
    (Polynomial.X - Polynomial.C (2 * (fieldOrderPred F : ℝ) - 3)) ^ 1 *
      (Polynomial.X - Polynomial.C ((fieldOrderPred F : ℝ) - 3)) ^ (fieldOrderPred F - 1) *
      (Polynomial.X - Polynomial.C (-((fieldOrderPred F : ℝ) - 1))) ^ (fieldOrderPred F - 1) *
      (Polynomial.X - Polynomial.C (-1)) ^ (fieldOrderPred F * (fieldOrderPred F - 3) / 2) *
      (Polynomial.X - Polynomial.C 1) ^ (fieldOrderPred F * (fieldOrderPred F - 3) / 2 + 1)
    by simp [sub_eq_add_neg]]
  exact roots_five_factor_poly _ _ _ _ _ _ _ _ _ _

/-- **Boundary case `n = 1` (`F = ZMod 2`)**: `H₄` has `0` vertices because `F \ {0} = {1}` has no
distinct nonzero pairs. -/
theorem isEmpty_h4ReducedGraph_zmod_two :
    IsEmpty {p : {a : ZMod 2 // a ≠ 0} × {a : ZMod 2 // a ≠ 0} // p.1 ≠ p.2} := by
  refine ⟨fun ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩ ↦ ?_⟩; fin_cases a <;> fin_cases b <;> contradiction

/-- **Boundary case `n = 1` (`F = ZMod 2`)**: the real adjacency characteristic polynomial of `H₄`
is `1`. -/
theorem charpoly_adjMatrix_h4ReducedGraph_zmod_two :
    ((h4ReducedGraph {a : ZMod 2 // a ≠ 0}).adjMatrix ℝ).charpoly = 1 := by
  have := isEmpty_h4ReducedGraph_zmod_two; exact Matrix.charpoly_isEmpty

/-- **Boundary case `n = 1` (`F = ZMod 2`)**: the real adjacency eigenvalue multiset of `H₄` is
empty (`0`). -/
theorem roots_charpoly_adjMatrix_h4ReducedGraph_zmod_two :
    (((h4ReducedGraph {a : ZMod 2 // a ≠ 0}).adjMatrix ℝ).charpoly).roots = 0 := by
  rw [charpoly_adjMatrix_h4ReducedGraph_zmod_two, Polynomial.roots_one]; rfl

/-- **Boundary case `n = 2` (`F = ZMod 3`)**: `H₄` has `2` adjacent vertices `{(1, 2), (2, 1)}`
(isomorphic to `K₂`), so its characteristic polynomial is `(X - 1) * (X + 1)`. -/
theorem charpoly_adjMatrix_h4ReducedGraph_zmod_three :
    ((h4ReducedGraph {a : ZMod 3 // a ≠ 0}).adjMatrix ℝ).charpoly =
      (Polynomial.X - 1) * (Polynomial.X + 1) := by
  let V3 := {p : {a : ZMod 3 // a ≠ 0} × {a : ZMod 3 // a ≠ 0} // p.1 ≠ p.2}
  let v0 : V3 := ⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩
  let v1 : V3 := ⟨(⟨2, by decide⟩, ⟨1, by decide⟩), by decide⟩
  let eqv : Fin 2 ≃ V3 :=
    { toFun := fun i ↦ if i = 0 then v0 else v1, invFun := fun p ↦ if p = v0 then 0 else 1,
      left_inv := fun i ↦ by fin_cases i <;> decide,
      right_inv := fun ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩ ↦ by
        fin_cases a <;> fin_cases b <;> revert ha hb hab <;> intro ha hb hab <;>
          first | exact absurd rfl ha | exact absurd rfl hb | exact absurd rfl hab | rfl }
  rw [← Matrix.charpoly_reindex eqv.symm, Matrix.charpoly, Matrix.det_fin_two]
  have hdiag : ∀ i : Fin 2, (Matrix.reindex eqv.symm eqv.symm
      ((h4ReducedGraph {a : ZMod 3 // a ≠ 0}).adjMatrix ℝ)).charmatrix i i = Polynomial.X :=
    fun i ↦ by simp [Matrix.charmatrix_apply_eq]
  have hoff : ∀ i j : Fin 2, i ≠ j → (Matrix.reindex eqv.symm eqv.symm
      ((h4ReducedGraph {a : ZMod 3 // a ≠ 0}).adjMatrix ℝ)).charmatrix i j = -1 := by
    intro i j hij
    rw [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hadj : (h4ReducedGraph {a : ZMod 3 // a ≠ 0}).Adj (eqv i) (eqv j) := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact ⟨fun h ↦ by
          have h1 := congrArg (fun p ↦ p.1.1.1) h
          simp only [eqv, v0, v1, Equiv.coe_fn_mk, Fin.zero_eta, Fin.isValue, ↓reduceIte,
            Fin.mk_one, one_ne_zero, ne_eq] at h1
          exact absurd h1 (by decide), Or.inl rfl⟩
      · exact ⟨fun h ↦ by
          have h1 := congrArg (fun p ↦ p.1.1.1) h
          simp only [eqv, v0, v1, Equiv.coe_fn_mk, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
            Fin.zero_eta, ne_eq] at h1
          exact absurd h1 (by decide), Or.inl rfl⟩
      · exact absurd rfl hij
    rw [SimpleGraph.adjMatrix_apply, Equiv.symm_symm,
      ite_eq_left_iff.mpr fun nh ↦ absurd hadj nh]; norm_num
  rw [hdiag 0, hdiag 1, hoff 0 1 (by decide), hoff 1 0 (by decide)]; ring

/-- **Boundary case `n = 2` (`F = ZMod 3`)**: the real adjacency eigenvalue multiset of `H₄` is
`{1, -1}`. -/
theorem roots_charpoly_adjMatrix_h4ReducedGraph_zmod_three :
    (((h4ReducedGraph {a : ZMod 3 // a ≠ 0}).adjMatrix ℝ).charpoly).roots = {1, -1} := by
  have hne : (Polynomial.X - (1 : ℝ[X])) * (Polynomial.X + 1) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
      (by simpa [sub_eq_add_neg] using Polynomial.X_sub_C_ne_zero (-1 : ℝ))
  rw [charpoly_adjMatrix_h4ReducedGraph_zmod_three, Polynomial.roots_mul hne,
    show Polynomial.X - (1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 by simp,
    show Polynomial.X + (1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1) by simp [sub_eq_add_neg],
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

/-- Graph isomorphism identifying `h4ReducedGraph {a : F // a ≠ 0}` with the induced subgraph
`subgraphH4 F` of `projLineGraph F`. -/
def h4ReducedGraphIsoSubgraphH4 (F : Type*) [Zero F] :
    h4ReducedGraph {a : F // a ≠ 0} ≃g subgraphH4 F where
  toFun p := ⟨(some p.1.1.1, some p.1.2.1), by
    rw [isH4Vertex_iff, isH3Vertex_iff]
    rintro (h | h | h | h | h)
    · cases h
    · exact p.1.1.2 (Option.some.inj h)
    · cases h
    · exact p.1.2.2 (Option.some.inj h)
    · exact p.2 (Subtype.ext (Option.some.inj h))⟩
  invFun
    | ⟨(none, _), hx⟩ =>
      False.elim (((isH4Vertex_iff _).mp hx) ((isH3Vertex_iff _).mpr (Or.inl rfl)))
    | ⟨(some _, none), hx⟩ =>
      False.elim (((isH4Vertex_iff _).mp hx)
        ((isH3Vertex_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))))
    | ⟨(some u, some v), hx⟩ =>
      ⟨(⟨u, fun hu ↦ ((isH4Vertex_iff _).mp hx)
          ((isH3Vertex_iff _).mpr (Or.inr (Or.inl (congrArg some hu))))⟩,
        ⟨v, fun hv ↦ ((isH4Vertex_iff _).mp hx)
          ((isH3Vertex_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg some hv))))))⟩),
        fun huv ↦ ((isH4Vertex_iff _).mp hx) ((isH3Vertex_iff _).mpr (Or.inr (Or.inr (Or.inr
          (Or.inr (congrArg (fun z : {a : F // a ≠ 0} ↦ some z.1) huv))))))⟩
  left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl
  right_inv
    | ⟨(none, _), hx⟩ =>
      False.elim (((isH4Vertex_iff _).mp hx) ((isH3Vertex_iff _).mpr (Or.inl rfl)))
    | ⟨(some _, none), hx⟩ =>
      False.elim (((isH4Vertex_iff _).mp hx)
        ((isH3Vertex_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))))
    | ⟨(some _, some _), _⟩ => rfl
  map_rel_iff' {p q} := by
    simp only [Equiv.coe_fn_mk, subgraphH4_adj, projLineGraph_adj, h4ReducedGraph_adj,
      ne_eq, Subtype.ext_iff, Prod.ext_iff, Option.some.injEq]

/-- Finiteness of the vertex subtype `{x : Option F × Option F // isH4Vertex x}` transported
along `h4ReducedGraphIsoSubgraphH4`. -/
noncomputable instance instFintypeH4Vert (F : Type*) [Zero F] [Fintype F] [DecidableEq F] :
    Fintype {x : Option F × Option F // isH4Vertex x} :=
  Fintype.ofEquiv _ (h4ReducedGraphIsoSubgraphH4 F).toEquiv

/-- **Spectrum of `H₄` on `subgraphH4 F` (`Spectra_paper_cco.tex`, lines 377–400)**: for any
finite field `F` with `3 ≤ fieldOrderPred F` (`n = |F| - 1`), the real adjacency characteristic
polynomial of `subgraphH4 F` factors as
`(X - (2n - 3)) * (X - (n - 3))^(n - 1) * (X + (n - 1))^(n - 1) *`
`(X + 1)^(n(n - 3)/2) * (X - 1)^(n(n - 3)/2 + 1)`. -/
theorem charpoly_adjMatrix_subgraphH4 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [DecidableRel (subgraphH4 F).Adj] (hn : 3 ≤ fieldOrderPred F) :
    ((subgraphH4 F).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 * (fieldOrderPred F : ℝ) - 3)) *
        (Polynomial.X - Polynomial.C ((fieldOrderPred F : ℝ) - 3)) ^ (fieldOrderPred F - 1) *
        (Polynomial.X + Polynomial.C ((fieldOrderPred F : ℝ) - 1)) ^ (fieldOrderPred F - 1) *
        (Polynomial.X + 1) ^ (fieldOrderPred F * (fieldOrderPred F - 3) / 2) *
        (Polynomial.X - 1) ^ (fieldOrderPred F * (fieldOrderPred F - 3) / 2 + 1) := by
  rw [← (h4ReducedGraphIsoSubgraphH4 F).charpoly_adjMatrix_eq ℝ]
  exact charpoly_adjMatrix_h4ReducedGraph F hn

/-- **Eigenvalue multiset of `H₄` on `subgraphH4 F` (`Spectra_paper_cco.tex`, lines 377–400)**:
for any finite field `F` with `3 ≤ n` (`n = fieldOrderPred F`), the multiset of real adjacency
eigenvalues of `subgraphH4 F` is
`{(2n - 3)¹, (n - 3)^{n - 1}, (-(n - 1))^{n - 1}, (-1)^{n(n - 3)/2}, 1^{n(n - 3)/2 + 1}}`. -/
theorem roots_charpoly_adjMatrix_subgraphH4 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [DecidableRel (subgraphH4 F).Adj] (hn : 3 ≤ fieldOrderPred F) :
    (((subgraphH4 F).adjMatrix ℝ).charpoly).roots =
      Multiset.replicate 1 (2 * (fieldOrderPred F : ℝ) - 3) +
        Multiset.replicate (fieldOrderPred F - 1) ((fieldOrderPred F : ℝ) - 3) +
        Multiset.replicate (fieldOrderPred F - 1) (-((fieldOrderPred F : ℝ) - 1)) +
        Multiset.replicate (fieldOrderPred F * (fieldOrderPred F - 3) / 2) (-1) +
        Multiset.replicate (fieldOrderPred F * (fieldOrderPred F - 3) / 2 + 1) 1 := by
  rw [← (h4ReducedGraphIsoSubgraphH4 F).charpoly_adjMatrix_eq ℝ]
  exact roots_charpoly_adjMatrix_h4ReducedGraph F hn

/-- **Boundary case `n = 1` (`F = ZMod 2`)**: the vertex subtype of `subgraphH4 (ZMod 2)` is
empty. -/
theorem isEmpty_subgraphH4_zmod_two :
    IsEmpty {x : Option (ZMod 2) × Option (ZMod 2) // isH4Vertex x} :=
  ⟨fun x ↦ isEmpty_h4ReducedGraph_zmod_two.false
    ((h4ReducedGraphIsoSubgraphH4 (ZMod 2)).symm x)⟩

/-- **Boundary case `n = 1` (`F = ZMod 2`)**: the real adjacency characteristic polynomial of
`subgraphH4 (ZMod 2)` is `1`. -/
theorem charpoly_adjMatrix_subgraphH4_zmod_two :
    ((subgraphH4 (ZMod 2)).adjMatrix ℝ).charpoly = 1 := by
  rw [← (h4ReducedGraphIsoSubgraphH4 (ZMod 2)).charpoly_adjMatrix_eq ℝ]
  exact charpoly_adjMatrix_h4ReducedGraph_zmod_two

/-- **Boundary case `n = 1` (`F = ZMod 2`)**: the real adjacency eigenvalue multiset of
`subgraphH4 (ZMod 2)` is empty (`0`). -/
theorem roots_charpoly_adjMatrix_subgraphH4_zmod_two :
    (((subgraphH4 (ZMod 2)).adjMatrix ℝ).charpoly).roots = 0 := by
  rw [charpoly_adjMatrix_subgraphH4_zmod_two, Polynomial.roots_one]; rfl

/-- **Boundary case `n = 2` (`F = ZMod 3`)**: the real adjacency characteristic polynomial of
`subgraphH4 (ZMod 3)` is `(X - 1) * (X + 1)`. -/
theorem charpoly_adjMatrix_subgraphH4_zmod_three :
    ((subgraphH4 (ZMod 3)).adjMatrix ℝ).charpoly = (Polynomial.X - 1) * (Polynomial.X + 1) := by
  rw [← (h4ReducedGraphIsoSubgraphH4 (ZMod 3)).charpoly_adjMatrix_eq ℝ]
  exact charpoly_adjMatrix_h4ReducedGraph_zmod_three

/-- **Boundary case `n = 2` (`F = ZMod 3`)**: the real adjacency eigenvalue multiset of
`subgraphH4 (ZMod 3)` is `{1, -1}`. -/
theorem roots_charpoly_adjMatrix_subgraphH4_zmod_three :
    (((subgraphH4 (ZMod 3)).adjMatrix ℝ).charpoly).roots = {1, -1} := by
  rw [← (h4ReducedGraphIsoSubgraphH4 (ZMod 3)).charpoly_adjMatrix_eq ℝ]
  exact roots_charpoly_adjMatrix_h4ReducedGraph_zmod_three

end SubgraphH4Spectrum

end

end Papers.arxiv_2312_09934
