module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najiya V K, Chithra A, Naveen Palanivel, "A
   study on $A_\alpha$-spectrum and $A_\alpha$-energy of unitary addition Cayley graphs",
   arXiv:2304.02905, https://arxiv.org/abs/2304.02905. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02905.Defs

import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Section 5: $A_\alpha$-Borderenergetic and $A_\alpha$-Hyperenergetic Graphs

Formalizes Section 5 of `UACG.tex` (`arXiv:2304.02905`, lines
723–733) under standard Lean axioms:

- `Papers.arxiv_2304_02905.isBorderenergetic_isAlphaBorderenergeticAt_zero`: every
  borderenergetic graph is $A_\alpha$-borderenergetic at $\alpha = 0$.
- `Papers.arxiv_2304_02905.isRegular_isBorderenergetic_isAlphaBorderenergeticAt`,
  `Papers.arxiv_2304_02905.isRegular_isBorderenergetic_isAlphaBorderenergetic`: every regular
  borderenergetic graph is $A_\alpha$-borderenergetic for every $\alpha \in [0, 1)$.
- `Papers.arxiv_2304_02905.exists_isBorderenergetic_not_forall_isAlphaBorderenergeticAt`:
  the non-regular borderenergetic graph $K_7 \setminus C_4$ on `Fin 7` is not
  $A_\alpha$-borderenergetic at $\alpha = 1/2$.
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2304_02905

/-! ### Borderenergetic vs. $A_\alpha$-Borderenergetic Graphs -/

section BorderenergeticGeneralities

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every borderenergetic graph is $A_\alpha$-borderenergetic at `α = 0`. -/
theorem isBorderenergetic_isAlphaBorderenergeticAt_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBorderenergetic) : IsAlphaBorderenergeticAt G 0 := by
  rw [SimpleGraph.isBorderenergetic_iff] at hG
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨hG.1, ⟨le_refl 0, by norm_num⟩, ?_⟩
  rw [alphaEnergy_zero_eq_energy, alphaEnergy_top (by norm_num : (0 : ℝ) ≤ 1), hG.2]; ring

/-- Every regular borderenergetic graph is $A_\alpha$-borderenergetic for every `α ∈ [0, 1)`. -/
theorem isRegular_isBorderenergetic_isAlphaBorderenergeticAt {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegular) (hG : G.IsBorderenergetic) :
    ∀ α ∈ Set.Ico (0 : ℝ) 1, IsAlphaBorderenergeticAt G α := by
  obtain ⟨r, hr⟩ := hreg
  rw [SimpleGraph.isBorderenergetic_iff] at hG
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  intro α hα
  refine ⟨hG.1, hα, ?_⟩
  rw [isRegularOfDegree_alphaEnergy_eq hr hα.2.le, alphaEnergy_top hα.2.le, hG.2]; ring

/-- Every regular borderenergetic graph is $A_\alpha$-borderenergetic. -/
theorem isRegular_isBorderenergetic_isAlphaBorderenergetic {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegular) (hG : G.IsBorderenergetic) :
    IsAlphaBorderenergetic G :=
  isAlphaBorderenergeticAt_isAlphaBorderenergetic
    (isRegular_isBorderenergetic_isAlphaBorderenergeticAt hreg hG 0 ⟨le_refl 0, by norm_num⟩)

private def k7SubC4Blocks : Fin 3 → ℕ := ![3, 2, 2]

private abbrev K7SubC4Vert := Σ i : Fin 3, Fin (k7SubC4Blocks i)

private def k7SubC4Graph : SimpleGraph K7SubC4Vert where
  Adj u v := u ≠ v ∧ (u.1 = 0 ∨ v.1 = 0 ∨ u.1 = v.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelK7SubC4Graph : DecidableRel k7SubC4Graph.Adj :=
  fun _ _ ↦ inferInstanceAs <| Decidable (_ ∧ _)

private lemma card_k7SubC4Vert : Fintype.card K7SubC4Vert = 7 := by
  rw [Fintype.card_sigma, Fin.sum_univ_three]; decide

private lemma degree_k7SubC4Graph (u : K7SubC4Vert) :
    k7SubC4Graph.degree u = if u.1 = 0 then 6 else 4 := by
  rcases u with ⟨i, a⟩; fin_cases i <;> fin_cases a <;> decide

private lemma card_edgeFinset_k7SubC4Graph : k7SubC4Graph.edgeFinset.card = 17 := by
  have hsum := k7SubC4Graph.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ u : K7SubC4Vert, k7SubC4Graph.degree u = 34 := by
    simp_rw [degree_k7SubC4Graph]; rw [Fintype.sum_sigma, Fin.sum_univ_three]; decide
  omega

private lemma adjMatrix_k7SubC4Graph :
    k7SubC4Graph.adjMatrix ℝ =
      Matrix.blockEquitableMatrix k7SubC4Blocks ![1, 1, 1] !![0, 1, 1; 1, 0, 0; 1, 0, 0] := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [SimpleGraph.adjMatrix_apply, Matrix.blockEquitableMatrix_apply]
  by_cases h : (⟨i, a⟩ : K7SubC4Vert) = ⟨j, b⟩
  · simp [h, k7SubC4Graph]
  · fin_cases i <;> fin_cases j <;> simp_all [k7SubC4Graph]

private lemma energy_k7SubC4Graph : k7SubC4Graph.energy = 12 := by
  let b : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 0; 1, 0, 0]
  have hcp : (k7SubC4Graph.adjMatrix ℝ).charpoly =
      ((Polynomial.X - Polynomial.C 5) * (Polynomial.X - Polynomial.C 1) *
        (Polynomial.X + Polynomial.C 2)) * (Polynomial.X + Polynomial.C 1) ^ 4 := by
    rw [adjMatrix_k7SubC4Graph, Matrix.charpoly_blockEquitableMatrix k7SubC4Blocks
      (fun i ↦ by fin_cases i <;> decide)]
    have hQ : (Matrix.blockEquitableQuotient k7SubC4Blocks ![1, 1, 1] b).charpoly =
        (Polynomial.X - Polynomial.C 5) * (Polynomial.X - Polynomial.C 1) *
          (Polynomial.X + Polynomial.C 2) := by
      rw [Matrix.charpoly, Matrix.det_fin_three]
      simp [Matrix.charmatrix, Matrix.blockEquitableQuotient_apply, k7SubC4Blocks, b, map_ofNat]
      ring
    have hprod : ∏ i : Fin 3,
        (Polynomial.X + Polynomial.C (![1, 1, 1] i : ℝ)) ^ (k7SubC4Blocks i - 1) =
        (Polynomial.X + Polynomial.C 1) ^ 4 := by
      rw [Fin.prod_univ_three]; simp [k7SubC4Blocks]; ring
    rw [hQ, hprod]
  have h2ne : Polynomial.X + Polynomial.C (2 : ℝ) ≠ 0 := by
    simpa [sub_eq_add_neg] using Polynomial.X_sub_C_ne_zero (-2 : ℝ)
  have h51 := mul_ne_zero (Polynomial.X_sub_C_ne_zero (5 : ℝ)) (Polynomial.X_sub_C_ne_zero 1)
  have h4ne : (Polynomial.X + Polynomial.C (1 : ℝ)) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (by simpa [sub_eq_add_neg] using Polynomial.X_sub_C_ne_zero (-1 : ℝ))
  rw [k7SubC4Graph.energy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul (mul_ne_zero h51 h2ne) h4ne hcp,
    Matrix.sum_map_abs_roots_X_add_C_pow, Matrix.sum_abs_roots_mul h51 h2ne,
    Matrix.sum_abs_roots_mul (Polynomial.X_sub_C_ne_zero 5) (Polynomial.X_sub_C_ne_zero 1)]
  have h2roots : (Polynomial.X + Polynomial.C (2 : ℝ)).roots = {-2} := by
    rw [show Polynomial.X + Polynomial.C (2 : ℝ) = Polynomial.X - Polynomial.C (-2 : ℝ) by
      simp [sub_eq_add_neg], Polynomial.roots_X_sub_C]
  simp only [Polynomial.roots_X_sub_C, Multiset.map_singleton, Multiset.sum_singleton, h2roots]
  norm_num

private lemma mulVec_convexAdjMatrix_half_k7SubC4 (x : K7SubC4Vert → ℝ) (i : Fin 3)
    (a : Fin (k7SubC4Blocks i)) :
    (k7SubC4Graph.convexAdjMatrix (1 / 2) *ᵥ x) ⟨i, a⟩ =
      (if i = 0 then (5 / 2 : ℝ) else 3 / 2) * x ⟨i, a⟩ + (1 / 2 : ℝ) *
        if i = 0 then ∑ j : Fin 3, ∑ b : Fin (k7SubC4Blocks j), x ⟨j, b⟩
        else ∑ b : Fin (k7SubC4Blocks 0), x ⟨0, b⟩ + ∑ b : Fin (k7SubC4Blocks i), x ⟨i, b⟩ := by
  have hentry (v : K7SubC4Vert) :
      k7SubC4Graph.convexAdjMatrix (1 / 2) ⟨i, a⟩ v =
        (if v = ⟨i, a⟩ then (if i = 0 then (5 / 2 : ℝ) else 3 / 2) else 0) +
          (if i = 0 ∨ v.1 = 0 ∨ i = v.1 then (1 / 2 : ℝ) else 0) := by
    by_cases hv : v = ⟨i, a⟩
    · subst hv; rw [SimpleGraph.convexAdjMatrix_apply_self, degree_k7SubC4Graph]
      by_cases hi : i = 0 <;> simp [hi] <;> norm_num
    · rw [SimpleGraph.convexAdjMatrix_apply_ne _ _ (Ne.symm hv)]
      simp only [hv, ↓reduceIte, zero_add, k7SubC4Graph, ne_eq, Ne.symm hv, not_false_eq_true,
        true_and]
      by_cases h : i = 0 ∨ v.1 = 0 ∨ i = v.1 <;> simp [h]; norm_num
  rw [Matrix.mulVec, dotProduct]; simp_rw [hentry, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single ⟨i, a⟩ (fun v _ hv ↦ by simp [hv]) (absurd (Finset.mem_univ _)),
    Fintype.sum_sigma, Fin.sum_univ_three]
  simp only [↓reduceIte]
  fin_cases i <;> simp [Fin.sum_univ_three, ← Finset.mul_sum, mul_add]

private lemma alphaEnergy_k7SubC4Graph_half :
    alphaEnergy k7SubC4Graph (1 / 2) = (29 + 7 * Real.sqrt 57) / 14 := by
  let M := k7SubC4Graph.convexAdjMatrix (1 / 2 : ℝ)
  have hp : ∀ i : Fin 3, 1 ≤ k7SubC4Blocks i := fun i ↦ by fin_cases i <;> decide
  have hConstInv : ∀ x ∈ Matrix.blockConstSubspace k7SubC4Blocks,
      M.mulVecLin x ∈ Matrix.blockConstSubspace k7SubC4Blocks := fun x hx i a a' ↦ by
    simp only [M, Matrix.mulVecLin_apply]
    rw [mulVec_convexAdjMatrix_half_k7SubC4, mulVec_convexAdjMatrix_half_k7SubC4, hx i a a']
  have hZeroAct (x : K7SubC4Vert → ℝ) (hx : x ∈ Matrix.blockZeroSumSubspace k7SubC4Blocks)
      (i : Fin 3) (a : Fin (k7SubC4Blocks i)) :
      (M *ᵥ x) ⟨i, a⟩ = (if i = 0 then (5 / 2 : ℝ) else 3 / 2) * x ⟨i, a⟩ := by
    dsimp only [M]; rw [mulVec_convexAdjMatrix_half_k7SubC4]
    by_cases hi : i = 0
    · simp [hi, Finset.sum_eq_zero fun j _ ↦ hx j]
    · simp [hi, hx 0, hx i]
  have hZeroInv : ∀ x ∈ Matrix.blockZeroSumSubspace k7SubC4Blocks,
      M.mulVecLin x ∈ Matrix.blockZeroSumSubspace k7SubC4Blocks := fun x hx i ↦ by
    simp only [Matrix.mulVecLin_apply]
    rw [Finset.sum_congr rfl fun a _ ↦ hZeroAct x hx i a, ← Finset.mul_sum, hx i, mul_zero]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := !![4, 1, 1; 3 / 2, 5 / 2, 0; 3 / 2, 0, 5 / 2]
  have hConstConj : (Matrix.blockConstEquiv k7SubC4Blocks hp).conj Q.mulVecLin =
      M.mulVecLin.restrict hConstInv := LinearMap.ext fun x ↦ Subtype.ext <| funext fun ⟨i, a⟩ ↦ by
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Matrix.blockConstEquiv_apply, Matrix.mulVecLin_apply, LinearMap.restrict_apply]
    dsimp only [M]; rw [mulVec_convexAdjMatrix_half_k7SubC4]
    have hsum (j : Fin 3) : ∑ b : Fin (k7SubC4Blocks j), x.1 ⟨j, b⟩ =
        (k7SubC4Blocks j : ℝ) * x.1 ⟨j, ⟨0, hp j⟩⟩ := by
      rw [Finset.sum_congr rfl fun b _ ↦ x.2 j b ⟨0, hp j⟩, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [x.2 i a ⟨0, hp i⟩, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.blockConstEquiv_symm_apply, hsum, Fin.sum_univ_three]
    fin_cases i <;> (simp [Q, k7SubC4Blocks]; ring)
  let D : Matrix (Σ i : Fin 3, Fin (k7SubC4Blocks i - 1))
      (Σ i : Fin 3, Fin (k7SubC4Blocks i - 1)) ℝ :=
    Matrix.diagonal fun u ↦ if u.1 = 0 then (5 / 2 : ℝ) else 3 / 2
  have hZeroConj : (Matrix.blockZeroSumEquiv k7SubC4Blocks hp).conj D.mulVecLin =
      M.mulVecLin.restrict hZeroInv := LinearMap.ext fun x ↦ Subtype.ext <| funext fun ⟨i, a⟩ ↦ by
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.restrict_apply, Matrix.mulVecLin_apply, hZeroAct x.1 x.2 i a]
    by_cases ha : a.1 = 0
    · rw [show a = ⟨0, hp i⟩ from Fin.ext ha, Matrix.blockZeroSumEquiv_apply_zero]
      have hsum := x.2 i
      rw [← (finCongr (Nat.sub_add_cancel (hp i))).sum_comp, Fin.sum_univ_succ] at hsum
      change x.1 ⟨i, ⟨0, hp i⟩⟩ + ∑ k : Fin (k7SubC4Blocks i - 1),
        x.1 ⟨i, ⟨k.1 + 1, by have := k.2; have := hp i; omega⟩⟩ = 0 at hsum
      simp_rw [D, Matrix.mulVec_diagonal, Matrix.blockZeroSumEquiv_symm_apply]
      by_cases hi : i = 0 <;> simp [hi, ← Finset.mul_sum] <;> linarith
    · rw [Matrix.blockZeroSumEquiv_apply_of_ne_zero _ hp _ i ha]
      simp only [D, Matrix.mulVec_diagonal, Matrix.blockZeroSumEquiv_symm_apply]
      rw [show (⟨a.1 - 1 + 1, by have := a.2; omega⟩ : Fin (k7SubC4Blocks i)) = a from
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero ha))]
  let r₁ : ℝ := (13 - Real.sqrt 57) / 4; let r₂ : ℝ := (13 + Real.sqrt 57) / 4
  have hQ_cp : Q.charpoly = (Polynomial.X - Polynomial.C (5 / 2)) *
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    have hquad : (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) =
        Polynomial.X ^ 2 - Polynomial.C (13 / 2) * Polynomial.X + Polynomial.C 7 := by
      have hr12 : Polynomial.C r₁ + Polynomial.C r₂ = Polynomial.C (13 / 2 : ℝ) := by
        rw [← map_add]; congr 1; dsimp [r₁, r₂]; ring
      have hr12m : Polynomial.C r₁ * Polynomial.C r₂ = Polynomial.C (7 : ℝ) := by
        rw [← map_mul]; congr 1; dsimp [r₁, r₂]
        linear_combination (-1 / 16 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 57 by norm_num)
      linear_combination (-Polynomial.X) * hr12 + hr12m
    let h : ℝ[X] := Polynomial.C (1 / 2 : ℝ)
    have hh : 2 * h = 1 := by rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num
    have hch (n : ℕ) : Polynomial.C ((n : ℝ) / 2) = n * h := by
      rw [div_eq_mul_one_div, map_mul, map_natCast]
    have hQ00 : Q 0 0 = 4 := rfl
    have hQ01 : Q 0 1 = 1 := rfl
    have hQ02 : Q 0 2 = 1 := rfl
    have hQ10 : Q 1 0 = 3 / 2 := rfl
    have hQ11 : Q 1 1 = 5 / 2 := rfl
    have hQ12 : Q 1 2 = 0 := rfl
    have hQ20 : Q 2 0 = 3 / 2 := rfl
    have hQ21 : Q 2 1 = 0 := rfl
    have hQ22 : Q 2 2 = 5 / 2 := rfl
    rw [mul_assoc, hquad, Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.map_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hQ00, hQ01, hQ02, hQ10, hQ11, hQ12, hQ20, hQ21, hQ22,
      zero_sub, sub_zero, map_ofNat, map_zero, map_one,
      show Polynomial.C (5 / 2 : ℝ) = 5 * h by simpa using hch 5,
      show Polynomial.C (3 / 2 : ℝ) = 3 * h by simpa using hch 3,
      show Polynomial.C (13 / 2 : ℝ) = 13 * h by simpa using hch 13]
    linear_combination (Polynomial.X - 5 * h) * (4 * Polynomial.X + 7) * hh
  have hD_cp : D.charpoly =
      (Polynomial.X - Polynomial.C (5 / 2)) ^ 2 * (Polynomial.X - Polynomial.C (3 / 2)) ^ 2 := by
    rw [Matrix.charpoly_diagonal, Fintype.prod_sigma, Fin.prod_univ_three]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; simp [k7SubC4Blocks]; ring
  have hM_cp : k7SubC4Graph.convexAdjCharpoly (1 / 2) =
      (Polynomial.X - Polynomial.C (5 / 2)) ^ 3 * (Polynomial.X - Polynomial.C (3 / 2)) ^ 2 *
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    rw [SimpleGraph.convexAdjCharpoly_def]; change M.charpoly = _
    rw [← Matrix.charpoly_mulVecLin M, LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin
        (Matrix.isCompl_blockConstSubspace_blockZeroSumSubspace k7SubC4Blocks hp)
        hConstInv hZeroInv, ← hConstConj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin,
      hQ_cp, ← hZeroConj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin, hD_cp]; ring
  have hspec : k7SubC4Graph.convexAdjSpectrum (1 / 2) =
      Multiset.replicate 3 (5 / 2 : ℝ) + Multiset.replicate 2 (3 / 2 : ℝ) + {r₁} + {r₂} := by
    have hm1 (c : ℝ) (k : ℕ) : ((Polynomial.X - Polynomial.C c) ^ k).Monic :=
      (Polynomial.monic_X_sub_C c).pow k
    rw [SimpleGraph.convexAdjSpectrum_def, hM_cp,
      Polynomial.roots_mul ((((hm1 _ _).mul (hm1 _ _)).mul
        (Polynomial.monic_X_sub_C _)).mul (Polynomial.monic_X_sub_C _)).ne_zero,
      Polynomial.roots_mul (((hm1 _ _).mul (hm1 _ _)).mul (Polynomial.monic_X_sub_C _)).ne_zero,
      Polynomial.roots_mul ((hm1 _ _).mul (hm1 _ _)).ne_zero]
    simp only [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
  have hsqrt_gt : (23 : ℝ) < 7 * Real.sqrt 57 := by
    nlinarith [Real.sqrt_nonneg 57, Real.sq_sqrt (show (0 : ℝ) ≤ 57 by norm_num)]
  rw [alphaEnergy_eq_sum_convexAdjSpectrum, hspec, card_edgeFinset_k7SubC4Graph, card_k7SubC4Vert]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
    Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul]
  rw [abs_of_neg (by dsimp [r₁]; norm_num; linarith :
      r₁ - 2 * (1 / 2 : ℝ) * (17 : ℕ) / (7 : ℕ) < 0),
    abs_of_pos (by dsimp [r₂]; norm_num; linarith [Real.sqrt_nonneg 57] :
      0 < r₂ - 2 * (1 / 2 : ℝ) * (17 : ℕ) / (7 : ℕ))]
  dsimp [r₁, r₂]; norm_num; ring

/-- In general, borderenergetic graphs need not be $A_\alpha$-borderenergetic for every
`α ∈ [0, 1)`: the non-regular graph $K_7 \setminus C_4$ on `Fin 7` is borderenergetic yet fails
to be $A_\alpha$-borderenergetic at `α = 1 / 2`. -/
theorem exists_isBorderenergetic_not_forall_isAlphaBorderenergeticAt :
    ∃ (G : SimpleGraph (Fin 7)) (_ : DecidableRel G.Adj),
      G.IsBorderenergetic ∧ ¬ IsAlphaBorderenergeticAt G (1 / 2) ∧
        ¬ ∀ α ∈ Set.Ico (0 : ℝ) 1, IsAlphaBorderenergeticAt G α := by
  let e : K7SubC4Vert ≃ Fin 7 := Fintype.equivFinOfCardEq card_k7SubC4Vert
  let G : SimpleGraph (Fin 7) := k7SubC4Graph.comap e.symm
  let _ : DecidableRel G.Adj := fun u v ↦ instDecidableRelK7SubC4Graph (e.symm u) (e.symm v)
  let iso : k7SubC4Graph ≃g G := { toEquiv := e, map_rel_iff' := fun {u v} ↦ by simp [G] }
  have hborder : k7SubC4Graph.IsBorderenergetic := by
    rw [SimpleGraph.isBorderenergetic_iff, card_k7SubC4Vert, energy_k7SubC4Graph]; norm_num
  have hnot_half : ¬ IsAlphaBorderenergeticAt k7SubC4Graph (1 / 2) := fun h ↦ by
    have : Nonempty K7SubC4Vert := Fintype.card_pos_iff.mp (by rw [card_k7SubC4Vert]; decide)
    have heq := h.2.2
    rw [alphaEnergy_k7SubC4Graph_half, alphaEnergy_top (by norm_num : (1 / 2 : ℝ) ≤ 1),
      card_k7SubC4Vert] at heq
    nlinarith [Real.sqrt_nonneg 57, Real.sq_sqrt (show (0 : ℝ) ≤ 57 by norm_num)]
  exact ⟨G, inferInstance, iso.isBorderenergetic_iff.mp hborder,
    fun h ↦ hnot_half ((iso_isAlphaBorderenergeticAt_iff iso (1 / 2)).mpr h),
    fun hall ↦ hnot_half ((iso_isAlphaBorderenergeticAt_iff iso (1 / 2)).mpr
      (hall (1 / 2) ⟨by norm_num, by norm_num⟩))⟩

end BorderenergeticGeneralities

end Papers.arxiv_2304_02905
