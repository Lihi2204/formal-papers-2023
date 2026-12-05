module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krassimira Vlachkova, "Testing tensor
   product B\'{e}zier surfaces for coincidence: A comprehensive solution", arXiv:2310.18337
   (v1), https://arxiv.org/abs/2310.18337. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18337.BilinearAlg

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2.2 Refutations and Non-Vacuity: Lemma 4 (Rank 2 and Rank 3)

Explicit counterexamples and universal refutation theorems under standard Lean axioms for Lemma 4
of Krassimira Vlachkova, *Testing tensor product Bézier surfaces for coincidence: A comprehensive
solution* (`arXiv:2310.18337v1`), plus bilinear standing-hypothesis non-vacuity, reusing
`BilinearSysK6`, `bilinearMatrixM`, `bilinearVecMatrix`, `rank_bilinearMatrixM_eq`, and
`QuadNonCollinear`:

1. **Lemma 4 (`lem4`, lines 501–504), Rank 2**: deg-`(2, 2)`/`(4, 4)` surfaces with rank `2`,
   Remark 5 linear independence, and `4` `BilinearSysK6` solutions satisfying `QuadNonCollinear`.
2. **Lemma 4 (`lem4`, lines 501–504), Rank 3**: collinear-quad deg-`(1, 1)`/`(2, 2)` surfaces with
   rank `3` and infinitely many `BilinearSysK6` solutions.
3. **Non-vacuity**: rank-3 deg-`(2, 2)`/`(4, 4)` surfaces satisfying all standing and repaired
   hypotheses, including `BilinearSysK6` and `QuadNonCollinear`.

## Main declarations

- `Papers.arxiv_2310_18337.lem4_rank2_four_solutions`,
  `Papers.arxiv_2310_18337.not_lem4_rank2_at_most_two`,
  `Papers.arxiv_2310_18337.lem4_rank3_collinear_quad_infinite`,
  `Papers.arxiv_2310_18337.not_lem4_rank3_unique`,
  `Papers.arxiv_2310_18337.bilinear_standing_hypotheses_nonvacuous`.

## Source correspondence & errata

- Matrix `M` (`(m1)`, lines 527–535), `(k6)` (lines 480–498), Lemma 4 (`lem4`, lines 501–504),
  Remark 5 (`rmk5`, lines 163–165); refutes rank-2 Lemma 4 (even with `QuadNonCollinear`) and
  rank-3 Lemma 4 without `QuadNonCollinear`, under full standing axioms.
-/

public section

namespace Papers.arxiv_2310_18337

open Finset

section PrivateHelpers

private def coordProj (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ where
  toFun v := v k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private lemma coordProj_apply (k : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    coordProj k v = v k := rfl

private lemma ne_zero_of_coord_ne_zero {v : EuclideanSpace ℝ (Fin 3)} {i : Fin 3}
    (h : coordProj i v ≠ 0) : v ≠ 0 := by intro hv; rw [hv, map_zero] at h; exact h rfl

private lemma evalCurve_monomialToTPB_col {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (j : Fin (m + 1)) (u : ℝ) :
    Bezier.evalCurve n (fun i ↦ monomialToTPB w i j) u =
      ∑ k : Fin (n + 1), (u ^ k.1) •
        ∑ l : Fin (m + 1), ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) • w k l := by
  rw [Bezier.evalCurve_def]; simp_rw [monomialToTPB_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  rw [pow_eq_sum_bernstein n k.1 (Nat.lt_succ_iff.mp k.isLt) u, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma curveMonomialCoeff_monomialToTPB_col {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (j : Fin (m + 1)) (k : Fin (n + 1)) :
    curveMonomialCoeff (fun i ↦ monomialToTPB w i j) k =
      ∑ l : Fin (m + 1), ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) • w k l := by
  let d : Fin (n + 1) → E := fun k ↦
    curveMonomialCoeff (fun i ↦ monomialToTPB w i j) k -
      ∑ l : Fin (m + 1), ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) • w k l
  exact sub_eq_zero.mp (eq_zero_of_sum_pow_eq_zero_forall d (fun u ↦ by
    simp only [d, smul_sub, Finset.sum_sub_distrib, ← evalCurve_eq_sum_monomial,
      evalCurve_monomialToTPB_col, sub_self]) k)

private lemma monomialToTPB_row_eq_col {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    monomialToTPB w i j = monomialToTPB (fun l k ↦ w k l) j i := by
  simp only [monomialToTPB_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]

private lemma tpbMonomialCoeff_monomialToTPB {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (k : Fin (n + 1)) (l : Fin (m + 1)) :
    tpbMonomialCoeff (monomialToTPB w) k l = w k l :=
  monomial_coeffs_unique _ w (fun s t ↦ (evalTPB_eq_sum_monomial _ s t).symm.trans
    (evalTPB_monomialToTPB _ s t)) k l

private lemma tpbRho_monomialToTPB {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) :
    tpbRho (monomialToTPB w) = w ⟨n, Nat.lt_succ_self n⟩ ⟨m, Nat.lt_succ_self m⟩ := by
  rw [← tpbMonomialCoeff_last_last, tpbMonomialCoeff_monomialToTPB]

private lemma tpbRho10_monomialToTPB {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (hn : 1 ≤ n) (w : Fin (n + 1) → Fin (m + 1) → E) :
    tpbRho10 (monomialToTPB w) = (1 / (n : ℝ)) • w ⟨n - 1, by omega⟩ ⟨m, Nat.lt_succ_self m⟩ := by
  have h := tpbMonomialCoeff_pred_last hn (monomialToTPB w)
  rw [tpbMonomialCoeff_monomialToTPB] at h
  have hinv := congrArg ((1 / (n : ℝ)) • ·) h
  rwa [smul_smul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), one_smul, eq_comm] at hinv

private lemma tpbRho01_monomialToTPB {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (hm : 1 ≤ m) (w : Fin (n + 1) → Fin (m + 1) → E) :
    tpbRho01 (monomialToTPB w) = (1 / (m : ℝ)) • w ⟨n, Nat.lt_succ_self n⟩ ⟨m - 1, by omega⟩ := by
  have h := tpbMonomialCoeff_last_pred hm (monomialToTPB w)
  rw [tpbMonomialCoeff_monomialToTPB] at h
  have hinv := congrArg ((1 / (m : ℝ)) • ·) h
  rwa [smul_smul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), one_smul, eq_comm] at hinv

private lemma coord_evalTPB_monomialToTPB {n m : ℕ}
    (w : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) (u v : ℝ) (idx : Fin 3) :
    evalTPB (monomialToTPB w) u v idx =
      ∑ k : Fin (n + 1), ∑ l : Fin (m + 1), (u ^ k.1 * v ^ l.1) * w k l idx := by
  change coordProj idx (evalTPB (monomialToTPB w) u v) = _
  rw [evalTPB_monomialToTPB]; simp only [map_sum, map_smul, smul_eq_mul, coordProj_apply]

private lemma coord_curveMonomialCoeff_col {n m : ℕ}
    (w : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3))
    (j : Fin (m + 1)) (k : Fin (n + 1)) (idx : Fin 3) :
    curveMonomialCoeff (fun i ↦ monomialToTPB w i j) k idx =
      ∑ l : Fin (m + 1), ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) * w k l idx := by
  change coordProj idx (curveMonomialCoeff (fun i ↦ monomialToTPB w i j) k) = _
  rw [curveMonomialCoeff_monomialToTPB_col]
  simp only [map_sum, map_smul, smul_eq_mul, coordProj_apply]

private lemma coord_curveMonomialCoeff_row {n m : ℕ}
    (w : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3))
    (i : Fin (n + 1)) (l : Fin (m + 1)) (idx : Fin 3) :
    curveMonomialCoeff (fun j ↦ monomialToTPB w i j) l idx =
      ∑ k : Fin (n + 1), ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ)) * w k l idx := by
  rw [show (fun j ↦ monomialToTPB w i j) = fun j ↦ monomialToTPB (fun l k ↦ w k l) j i from
    funext fun j ↦ monomialToTPB_row_eq_col w i j]
  exact coord_curveMonomialCoeff_col (fun l k ↦ w k l) i l idx

private lemma isIrreducibleCurve_deg1_of_coord {c : Fin 2 → EuclideanSpace ℝ (Fin 3)}
    (idx : Fin 3) (hidx : coordProj idx (curveMonomialCoeff c 1) ≠ 0) :
    IsIrreducibleCurve c :=
  isIrreducibleCurve_of_coord_deg_one (le_refl 1) c
    (fun h0 ↦ hidx (by simpa [← curveMonomialCoeff_last] using congrArg (· idx) h0))
    ⟨coordProj idx, hidx, fun ⟨k, _⟩ hk ↦ by dsimp only at hk; omega⟩

private lemma isIrreducibleCurve_deg2_of_coord_deg1 {c : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (idxΔ idx1 : Fin 3) (hdelta : coordProj idxΔ (curveDelta c) ≠ 0)
    (hf1 : coordProj idx1 (curveMonomialCoeff c 1) ≠ 0)
    (hf2 : coordProj idx1 (curveMonomialCoeff c 2) = 0) :
    IsIrreducibleCurve c :=
  isIrreducibleCurve_of_coord_deg_one (by decide) c (ne_zero_of_coord_ne_zero hdelta)
    ⟨coordProj idx1, hf1, fun k hk ↦ by fin_cases k <;> [simp at hk; simp at hk; exact hf2]⟩

private lemma isIrreducibleCurve_deg2_of_top_pair {c : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (i₁ i₂ : Fin 3)
    (hdet : coordProj i₁ (curveMonomialCoeff c 2) * coordProj i₂ (curveMonomialCoeff c 1) ≠
      coordProj i₂ (curveMonomialCoeff c 2) * coordProj i₁ (curveMonomialCoeff c 1)) :
    IsIrreducibleCurve c :=
  isIrreducibleCurve_of_top_pair_noncollinear (by decide) c ⟨coordProj i₁, coordProj i₂, hdet⟩

private lemma natDegree_coordSum_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n d : ℕ} (c : Fin (n + 1) → E) (f : E →ₗ[ℝ] ℝ)
    (hd : d < n + 1) (hnz : f (curveMonomialCoeff c ⟨d, hd⟩) ≠ 0)
    (hgt : ∀ k : Fin (n + 1), d < k.1 → f (curveMonomialCoeff c k) = 0) :
    (∑ i : Fin (n + 1),
      Polynomial.C (f (curveMonomialCoeff c i)) * Polynomial.X ^ i.1).natDegree = d := by
  have hc (k : ℕ) : (∑ i : Fin (n + 1),
      Polynomial.C (f (curveMonomialCoeff c i)) * Polynomial.X ^ i.1).coeff k =
      if h : k < n + 1 then f (curveMonomialCoeff c ⟨k, h⟩) else 0 := by
    change (Polynomial.lcoeff ℝ k) (∑ i : Fin (n + 1), _) = _; rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨k, h⟩]
      · simp
      · intro i _ hik; simp [show k ≠ i.1 from fun hv ↦ hik (Fin.ext hv.symm)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · exact Finset.sum_eq_zero fun i _ ↦ by simp [show k ≠ i.1 from by have := i.isLt; omega]
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · rw [hc]; split_ifs with hlt <;> [exact hgt ⟨k, hlt⟩ hk; rfl]
  · apply Polynomial.le_natDegree_of_ne_zero; rw [hc]; simpa [hd] using hnz

private lemma isIrreducibleCurve_of_deg_pred_top {n : ℕ} (h2 : 2 ≤ n)
    (c : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (f₁ f₂ : Fin 3) (hcop : Nat.Coprime (n - 1) n)
    (h1nz : coordProj f₁ (curveMonomialCoeff c ⟨n - 1, by omega⟩) ≠ 0)
    (h1top : coordProj f₁ (curveDelta c) = 0)
    (h2nz : coordProj f₂ (curveDelta c) ≠ 0) :
    IsIrreducibleCurve c := by
  refine isIrreducibleCurve_of_coprime_coord_deg (by omega) c (ne_zero_of_coord_ne_zero h2nz)
    ⟨coordProj f₁, coordProj f₂, ?_⟩
  have hdeg1 : (∑ i : Fin (n + 1), Polynomial.C (coordProj f₁ (curveMonomialCoeff c i)) *
      Polynomial.X ^ i.1).natDegree = n - 1 :=
    natDegree_coordSum_eq c (coordProj f₁) (by omega) h1nz fun k hk ↦ by
      have hkn : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; have := k.isLt; omega)
      rw [hkn, curveMonomialCoeff_last]; exact h1top
  have hdeg2 : (∑ i : Fin (n + 1), Polynomial.C (coordProj f₂ (curveMonomialCoeff c i)) *
      Polynomial.X ^ i.1).natDegree = n :=
    natDegree_coordSum_eq c (coordProj f₂) (Nat.lt_succ_self n)
      (by rwa [curveMonomialCoeff_last]) fun k hk ↦ absurd hk (by have := k.isLt; omega)
  rw [hdeg1, hdeg2]; exact ⟨by omega, by omega, hcop⟩

private lemma sum_choose_succ_zero (n : ℕ) (j : Fin (n + 1)) (g : Fin (n + 1) → ℝ)
    (hg : ∀ l : Fin n, g l.succ = 0) :
    (∑ l : Fin (n + 1), ((j.1.choose l.1 : ℝ) / (n.choose l.1 : ℝ)) * g l) = g 0 := by
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun l _ ↦ by rw [hg l, mul_zero]), add_zero]; simp

private lemma isIrreducibleTPB_deg4_single
    (w : Fin 5 → Fin 5 → EuclideanSpace ℝ (Fin 3)) (f₁ f₂ : Fin 3)
    (hc1 : ∀ l : Fin 4, w 3 l.succ f₁ = 0) (hc10 : w 3 0 f₁ ≠ 0)
    (hcΔ1 : ∀ l : Fin 5, w 4 l f₁ = 0)
    (hcΔ2 : ∀ l : Fin 4, w 4 l.succ f₂ = 0) (hcΔ20 : w 4 0 f₂ ≠ 0)
    (hr1 : ∀ k : Fin 4, w k.succ 3 f₁ = 0) (hr10 : w 0 3 f₁ ≠ 0)
    (hrΔ1 : ∀ k : Fin 5, w k 4 f₁ = 0)
    (hrΔ2 : ∀ k : Fin 4, w k.succ 4 f₂ = 0) (hrΔ20 : w 0 4 f₂ ≠ 0) :
    IsIrreducibleTPB (monomialToTPB w) := by
  rw [isIrreducibleTPB_iff]
  refine ⟨fun j ↦ isIrreducibleCurve_of_deg_pred_top (n := 4) (by decide) _ f₁ f₂ (by decide)
      ?_ ?_ ?_,
    fun i ↦ isIrreducibleCurve_of_deg_pred_top (n := 4) (by decide) _ f₁ f₂ (by decide) ?_ ?_ ?_⟩
  · rw [coordProj_apply, coord_curveMonomialCoeff_col]
    change (∑ l : Fin 5, _ * w 3 l f₁) ≠ 0; rwa [sum_choose_succ_zero 4 j _ hc1]
  · rw [coordProj_apply, ← curveMonomialCoeff_last, coord_curveMonomialCoeff_col]
    exact Finset.sum_eq_zero fun l _ ↦ by change _ * w 4 l f₁ = 0; rw [hcΔ1 l, mul_zero]
  · rw [coordProj_apply, ← curveMonomialCoeff_last, coord_curveMonomialCoeff_col]
    change (∑ l : Fin 5, _ * w 4 l f₂) ≠ 0; rwa [sum_choose_succ_zero 4 j _ hcΔ2]
  · rw [coordProj_apply, coord_curveMonomialCoeff_row]
    change (∑ k : Fin 5, _ * w k 3 f₁) ≠ 0; rwa [sum_choose_succ_zero 4 i _ hr1]
  · rw [coordProj_apply, ← curveMonomialCoeff_last, coord_curveMonomialCoeff_row]
    exact Finset.sum_eq_zero fun k _ ↦ by change _ * w k 4 f₁ = 0; rw [hrΔ1 k, mul_zero]
  · rw [coordProj_apply, ← curveMonomialCoeff_last, coord_curveMonomialCoeff_row]
    change (∑ k : Fin 5, _ * w k 4 f₂) ≠ 0; rwa [sum_choose_succ_zero 4 i _ hrΔ2]

private lemma linearIndependent_pair_of_det {u v : EuclideanSpace ℝ (Fin 3)} {a b : Fin 3}
    (h : u a * v b ≠ u b * v a) : LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h1 : c 0 * u a + c 1 * v a = 0 := by
    simpa [Fin.sum_univ_two] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x a) hc
  have h2 : c 0 * u b + c 1 * v b = 0 := by
    simpa [Fin.sum_univ_two] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x b) hc
  have hdet : u a * v b - u b * v a ≠ 0 := sub_ne_zero.mpr h
  have hc0 : c 0 = 0 := mul_left_cancel₀ hdet (by linear_combination v b * h1 - v a * h2)
  have hc1 : c 1 = 0 := mul_left_cancel₀ hdet (by linear_combination u a * h2 - u b * h1)
  intro i; fin_cases i <;> assumption

private lemma linearIndependent_ofLp_pair {u v : EuclideanSpace ℝ (Fin 3)} {a b : Fin 3}
    (h : u a * v b ≠ u b * v a) : LinearIndependent ℝ ![u.ofLp, v.ofLp] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  refine (Fintype.linearIndependent_iff.mp (linearIndependent_pair_of_det h)) c ?_
  ext i; simpa [Fin.sum_univ_two] using congrFun hc i

private lemma affineIndependent_pt2_triple {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
    (hdet : (x₁ - x₀) * (y₂ - y₀) ≠ (y₁ - y₀) * (x₂ - x₀)) :
    AffineIndependent ℝ ![pt2 x₀ y₀, pt2 x₁ y₁, pt2 x₂ y₂] := by
  rw [affineIndependent_iff]; intro s w hsum hwsum e he
  let v : Fin 3 → ℝ := fun i ↦ if i ∈ s then w i else 0
  have hvsum : v 0 + v 1 + v 2 = 0 := by
    rw [← Fin.sum_univ_three]; simp only [v, Finset.sum_ite_mem, Finset.univ_inter, hsum]
  have hvvec : ∑ i : Fin 3, v i • ![pt2 x₀ y₀, pt2 x₁ y₁, pt2 x₂ y₂] i = 0 := by
    simpa only [v, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] using hwsum
  have hx : v 1 * (x₁ - x₀) + v 2 * (x₂ - x₀) = 0 := by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hvvec
    simp [Fin.sum_univ_three] at h0; linear_combination h0 - x₀ * hvsum
  have hy : v 1 * (y₁ - y₀) + v 2 * (y₂ - y₀) = 0 := by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hvvec
    simp [Fin.sum_univ_three] at h0; linear_combination h0 - y₀ * hvsum
  have hdet' : (x₁ - x₀) * (y₂ - y₀) - (y₁ - y₀) * (x₂ - x₀) ≠ 0 := sub_ne_zero.mpr hdet
  have hv1 : v 1 = 0 :=
    mul_left_cancel₀ hdet' (by linear_combination (y₂ - y₀) * hx - (x₂ - x₀) * hy)
  have hv2 : v 2 = 0 :=
    mul_left_cancel₀ hdet' (by linear_combination (x₁ - x₀) * hy - (y₁ - y₀) * hx)
  have hv0 : v 0 = 0 := by linarith
  simpa [v, he] using (by fin_cases e <;> assumption : v e = 0)

private lemma hasNondegenerateVertices_and_inj {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ}
    (h0 : (b₁ - a₁) * (c₂ - a₂) ≠ (b₂ - a₂) * (c₁ - a₁))
    (h1 : (c₁ - b₁) * (d₂ - b₂) ≠ (c₂ - b₂) * (d₁ - b₁))
    (h2 : (d₁ - c₁) * (a₂ - c₂) ≠ (d₂ - c₂) * (a₁ - c₁))
    (h3 : (a₁ - d₁) * (b₂ - d₂) ≠ (a₂ - d₂) * (b₁ - d₁)) :
    (bilinearQuad a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂).HasNondegenerateVertices ℝ ∧
      Function.Injective (bilinearQuad a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂).vertices := by
  refine ⟨fun i ↦ by
    rw [bilinearQuad_vertices]; fin_cases i
    exacts [affineIndependent_pt2_triple h0, affineIndependent_pt2_triple h1,
      affineIndependent_pt2_triple h2, affineIndependent_pt2_triple h3],
    fun i j hij ↦ ?_⟩
  rw [bilinearQuad_vertices] at hij
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
    Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] at hij
  all_goals first | rfl | (exfalso; rw [pt2_eq_iff] at hij; first
    | (apply h0; rw [hij.1, hij.2]; ring1) | (apply h1; rw [hij.1, hij.2]; ring1)
    | (apply h2; rw [hij.1, hij.2]; ring1))

private lemma convex_bilinearReparam_image_of_parallelogram {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ}
    (hp1 : a₁ + c₁ = b₁ + d₁) (hp2 : a₂ + c₂ = b₂ + d₂) :
    Convex ℝ { q : EuclideanSpace ℝ (Fin 2) |
      ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        q = pt2 (bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t).1
          (bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t).2 } := by
  rw [convex_iff_forall_pos]
  rintro p₁ ⟨s₁, hs₁, t₁, ht₁, rfl⟩ p₂ ⟨s₂, hs₂, t₂, ht₂, rfl⟩ α β hα hβ hsum
  refine ⟨α * s₁ + β * s₂, ⟨by nlinarith [hs₁.1, hs₂.1], by nlinarith [hs₁.2, hs₂.2]⟩,
    α * t₁ + β * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩, ?_⟩
  have hβ1 : β = 1 - α := by linarith
  subst hβ1; ext k; fin_cases k
  · change α * (pt2 _ _ 0) + (1 - α) * (pt2 _ _ 0) = pt2 _ _ 0
    simp only [pt2_zero, bilinearReparam_apply]
    linear_combination (α * (1 - α) * (s₁ - s₂) * (t₁ - t₂)) * hp1
  · change α * (pt2 _ _ 1) + (1 - α) * (pt2 _ _ 1) = pt2 _ _ 1
    simp only [pt2_one, bilinearReparam_apply]
    linear_combination (α * (1 - α) * (s₁ - s₂) * (t₁ - t₂)) * hp2

end PrivateHelpers

section Lemma4Rank2

private def wL4R2A : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 1, 0 => pt3 1 0 0 | 0, 1 => pt3 0 1 0 | 0, 2 => pt3 1 0 1 | 2, 0 => pt3 0 0 1
  | 2, 1 => pt3 0 1 0 | 1, 2 => pt3 0 1 0 | 2, 2 => pt3 0 0 1 | _, _ => 0

private def wL4R2B : Fin 5 → Fin 5 → EuclideanSpace ℝ (Fin 3)
  | 0, 0 => pt3 1 0 1 | 0, 1 => pt3 2 6 4 | 0, 2 => pt3 9 21 22 | 0, 3 => pt3 0 30 36
  | 0, 4 => pt3 0 0 36 | 1, 0 => pt3 1 4 2 | 1, 1 => pt3 12 26 28 | 1, 2 => pt3 0 53 66
  | 1, 3 => pt3 0 0 84 | 2, 0 => pt3 4 8 9 | 2, 1 => pt3 0 31 40 | 2, 2 => pt3 0 0 73
  | 3, 0 => pt3 0 6 8 | 3, 1 => pt3 0 0 28 | 4, 0 => pt3 0 0 4 | _, _ => 0

private lemma evalTPB_l4r2A (u v : ℝ) :
    evalTPB (monomialToTPB wL4R2A) u v =
      pt3 (u + v ^ 2) (v + u * v ^ 2 + u ^ 2 * v) (u ^ 2 * v ^ 2 + u ^ 2 + v ^ 2) := by
  rw [evalTPB_monomialToTPB]
  ext k; fin_cases k <;> simp [Fin.sum_univ_three, wL4R2A] <;> ring

private lemma evalTPB_l4r2B (s t : ℝ) :
    evalTPB (monomialToTPB wL4R2B) s t =
      evalTPB (monomialToTPB wL4R2A) (s + 2 * t + 1) (2 * s + 3 * t) := by
  rw [evalTPB_l4r2A]; ext k; fin_cases k <;>
    (rw [coord_evalTPB_monomialToTPB]; simp [Fin.sum_univ_succ, wL4R2B]; ring)

private lemma isIrreducibleTPB_l4r2A : IsIrreducibleTPB (monomialToTPB wL4R2A) := by
  rw [isIrreducibleTPB_iff]; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> refine isIrreducibleCurve_deg2_of_coord_deg1 2 0 ?_ ?_ ?_ <;>
      (simp only [coordProj_apply, ← curveMonomialCoeff_last, coord_curveMonomialCoeff_col]
       simp [Fin.sum_univ_succ, wL4R2A])
  · fin_cases i <;> refine isIrreducibleCurve_deg2_of_top_pair 2 1 ?_ <;>
      (simp only [coordProj_apply, coord_curveMonomialCoeff_row]
       simp [Fin.sum_univ_succ, wL4R2A])

private lemma isIrreducibleTPB_l4r2B : IsIrreducibleTPB (monomialToTPB wL4R2B) := by
  refine isIrreducibleTPB_deg4_single wL4R2B 1 2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (try (intro k; fin_cases k)) <;> norm_num [wL4R2B]

/-- Counterexample to Lemma 4 (`lem4`, lines 501–504) in the rank-2 case: non-planar irreducible
surfaces `p₁` of degree `(2, 2)` and `p₂` of degree `(4, 4)` satisfy Remark 5 linear
independence, have `rank(M) = rank(ρ, ρ^{1,0}, ρ^{0,1}) = 2`, `HaveCoincidence`, and
`HasBilinearReparam`, yet system `(k6)` (`BilinearSysK6`) admits four distinct integer solutions,
all satisfying `QuadNonCollinear` and `HasNondegenerateVertices` (with the first two forming
strictly convex parallelograms). -/
theorem lem4_rank2_four_solutions :
    ∃ (p₁ : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3))
      (p₂ : Fin 5 → Fin 5 → EuclideanSpace ℝ (Fin 3)) (κ₁ κ₂ κ₃ κ₄ : ℝ),
      IsIrreducibleTPB p₁ ∧ IsIrreducibleTPB p₂ ∧ tpbRho p₁ ≠ 0 ∧
        (∀ k : Fin 4, bdryDelta p₂ k ≠ 0 ∧ ![κ₁, κ₂, κ₃, κ₄] k ≠ 0 ∧
          bdryDelta p₂ k = ![κ₁, κ₂, κ₃, κ₄] k • tpbRho p₁) ∧
        LinearIndependent ℝ ![tpbRho p₁, tpbRho10 p₁] ∧
        LinearIndependent ℝ ![tpbRho p₁, tpbRho01 p₁] ∧
        (bilinearVecMatrix (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁)).rank = 2 ∧
        (bilinearMatrixM 2 2 (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁)).rank = 2 ∧
        HaveCoincidence p₁ p₂ ∧ HasBilinearReparam p₁ p₂ ∧
        BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ 1 0 2 2 4 5 3 3 ∧
        BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ 0 1 2 2 5 4 3 3 ∧
        BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ 1 0 2 2 5 4 3 3 ∧
        BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ 0 1 2 2 4 5 3 3 ∧
        QuadNonCollinear 1 0 2 2 4 5 3 3 ∧ QuadNonCollinear 0 1 2 2 5 4 3 3 ∧
        QuadNonCollinear 1 0 2 2 5 4 3 3 ∧ QuadNonCollinear 0 1 2 2 4 5 3 3 ∧
        (bilinearQuad 1 0 2 2 4 5 3 3).HasNondegenerateVertices ℝ ∧
        Function.Injective (bilinearQuad 1 0 2 2 4 5 3 3).vertices ∧
        Convex ℝ { q : EuclideanSpace ℝ (Fin 2) |
          ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
            q = pt2 (bilinearReparam 1 0 2 2 4 5 3 3 s t).1
              (bilinearReparam 1 0 2 2 4 5 3 3 s t).2 } ∧
        (bilinearQuad 0 1 2 2 5 4 3 3).HasNondegenerateVertices ℝ ∧
        Function.Injective (bilinearQuad 0 1 2 2 5 4 3 3).vertices ∧
        Convex ℝ { q : EuclideanSpace ℝ (Fin 2) |
          ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
            q = pt2 (bilinearReparam 0 1 2 2 5 4 3 3 s t).1
              (bilinearReparam 0 1 2 2 5 4 3 3 s t).2 } ∧
        (bilinearQuad 1 0 2 2 5 4 3 3).HasNondegenerateVertices ℝ ∧
        Function.Injective (bilinearQuad 1 0 2 2 5 4 3 3).vertices ∧
        (bilinearQuad 0 1 2 2 4 5 3 3).HasNondegenerateVertices ℝ ∧
        Function.Injective (bilinearQuad 0 1 2 2 4 5 3 3).vertices := by
  let p₁ := monomialToTPB wL4R2A
  let p₂ := monomialToTPB wL4R2B
  have hρ : tpbRho p₁ = pt3 0 0 1 := by dsimp only [p₁]; rw [tpbRho_monomialToTPB]; rfl
  have h10 : tpbRho10 p₁ = pt3 0 (1 / 2) 0 := by
    dsimp only [p₁]; rw [tpbRho10_monomialToTPB (by decide)]
    ext k; fin_cases k <;> norm_num [wL4R2A]
  have h01 : tpbRho01 p₁ = pt3 0 (1 / 2) 0 := by
    dsimp only [p₁]; rw [tpbRho01_monomialToTPB (by decide)]
    ext k; fin_cases k <;> norm_num [wL4R2A]
  have hli10 : LinearIndependent ℝ ![tpbRho p₁, tpbRho10 p₁] :=
    linearIndependent_pair_of_det (a := 2) (b := 1) (by rw [hρ, h10]; norm_num)
  have hli01 : LinearIndependent ℝ ![tpbRho p₁, tpbRho01 p₁] := by rw [h01, ← h10]; exact hli10
  have hrank : (bilinearVecMatrix (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁)).rank = 2 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hli_lp := @linearIndependent_ofLp_pair (tpbRho p₁) (tpbRho10 p₁) 2 1
      (by rw [hρ, h10]; norm_num)
    have hcols : Submodule.span ℝ
        (Set.range (bilinearVecMatrix (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁)).col) =
        Submodule.span ℝ (Set.range ![(tpbRho p₁).ofLp, (tpbRho10 p₁).ofLp]) := by
      apply le_antisymm <;> refine Submodule.span_le.mpr ?_ <;> rintro _ ⟨j, rfl⟩ <;> fin_cases j
      · exact Submodule.subset_span ⟨0, by ext i; simp [Matrix.col_apply]⟩
      · exact Submodule.subset_span ⟨1, by ext i; simp [Matrix.col_apply]⟩
      · exact Submodule.subset_span ⟨1, by ext i; simp [Matrix.col_apply, h01, h10]⟩
      · exact Submodule.subset_span ⟨0, by ext i; simp [Matrix.col_apply]⟩
      · exact Submodule.subset_span ⟨1, by ext i; simp [Matrix.col_apply]⟩
    rw [hcols, finrank_span_eq_card hli_lp, Fintype.card_fin]
  have heq : ∀ s t : ℝ, let uv := bilinearReparam 1 0 2 2 4 5 3 3 s t
      evalTPB p₂ s t = evalTPB p₁ uv.1 uv.2 := fun s t ↦ by
    dsimp only [p₁, p₂]; rw [evalTPB_l4r2B, bilinearReparam_apply]; congr 1 <;> ring
  have hbilin : HasBilinearReparam p₁ p₂ :=
    (hasBilinearReparam_iff p₁ p₂).mpr ⟨1, 0, 2, 2, 4, 5, 3, 3, heq⟩
  have hs1 : BilinearSysK6 p₁ p₂ 4 36 4 36 1 0 2 2 4 5 3 3 := by
    have hraw := bilinearSysK6_of_bilinearReparam (n := 2) (m := 2) (by decide) (by decide) heq
    norm_num at hraw; exact hraw
  have hs1' := (bilinearSysK6_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hs1
  have hδprop : ∀ k : Fin 4, bdryDelta p₂ k ≠ 0 ∧ ![(4 : ℝ), 36, 4, 36] k ≠ 0 ∧
      bdryDelta p₂ k = ![(4 : ℝ), 36, 4, 36] k • tpbRho p₁ := fun k ↦
    ⟨isIrreducibleTPB_l4r2B.bdryDelta_ne_zero k, by fin_cases k <;> norm_num, hs1'.1 k⟩
  have hsol : ∀ a₁ a₂ c₁ c₂ : ℝ,
      ((a₁ = 1 ∧ a₂ = 0) ∨ (a₁ = 0 ∧ a₂ = 1)) → ((c₁ = 4 ∧ c₂ = 5) ∨ (c₁ = 5 ∧ c₂ = 4)) →
      BilinearSysK6 p₁ p₂ 4 36 4 36 a₁ a₂ 2 2 c₁ c₂ 3 3 := fun a₁ a₂ c₁ c₂ ha hc ↦ by
    rw [bilinearSysK6_iff]; refine ⟨hs1'.1, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [← hs1'.2.1 k]
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        fin_cases k <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
          quadEdgeVec_zero, quadEdgeVec_one, quadEdgeVec_two, quadEdgeVec_three,
          quadBasePoint_zero, quadBasePoint_one, quadBasePoint_two, quadBasePoint_three,
          hρ, h10, h01] <;> ext i <;> fin_cases i <;> norm_num
    · rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        fin_cases k <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
          quadEdgeVec_zero, quadEdgeVec_one, quadEdgeVec_two, quadEdgeVec_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num
  have hq1 := hasNondegenerateVertices_and_inj (a₁ := 1) (a₂ := 0) (b₁ := 2) (b₂ := 2)
    (c₁ := 4) (c₂ := 5) (d₁ := 3) (d₂ := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hq2 := hasNondegenerateVertices_and_inj (a₁ := 0) (a₂ := 1) (b₁ := 2) (b₂ := 2)
    (c₁ := 5) (c₂ := 4) (d₁ := 3) (d₂ := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hq3 := hasNondegenerateVertices_and_inj (a₁ := 1) (a₂ := 0) (b₁ := 2) (b₂ := 2)
    (c₁ := 5) (c₂ := 4) (d₁ := 3) (d₂ := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hq4 := hasNondegenerateVertices_and_inj (a₁ := 0) (a₂ := 1) (b₁ := 2) (b₂ := 2)
    (c₁ := 4) (c₂ := 5) (d₁ := 3) (d₂ := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨p₁, p₂, 4, 36, 4, 36, isIrreducibleTPB_l4r2A, isIrreducibleTPB_l4r2B,
    ne_zero_of_coord_ne_zero (i := 2) (by rw [hρ]; norm_num), hδprop, hli10, hli01, hrank,
    (rank_bilinearMatrixM_eq (by decide) (by decide) _ _ _).trans hrank,
    haveCoincidence_of_hasBilinearReparam hbilin, hbilin,
    hs1, hsol 0 1 5 4 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩),
    hsol 1 0 5 4 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩),
    hsol 0 1 4 5 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩),
    (quadNonCollinear_iff_exists_det_ne_zero 1 0 2 2 4 5 3 3).mpr ⟨0, 1, by norm_num⟩,
    (quadNonCollinear_iff_exists_det_ne_zero 0 1 2 2 5 4 3 3).mpr ⟨0, 1, by norm_num⟩,
    (quadNonCollinear_iff_exists_det_ne_zero 1 0 2 2 5 4 3 3).mpr ⟨0, 1, by norm_num⟩,
    (quadNonCollinear_iff_exists_det_ne_zero 0 1 2 2 4 5 3 3).mpr ⟨0, 1, by norm_num⟩,
    hq1.1, hq1.2, convex_bilinearReparam_image_of_parallelogram (by norm_num) (by norm_num),
    hq2.1, hq2.2, convex_bilinearReparam_image_of_parallelogram (by norm_num) (by norm_num),
    hq3.1, hq3.2, hq4.1, hq4.2⟩

/-- Universal refutation of Lemma 4 (`lem4`, lines 502–503) in the rank-2 case under full
standing hypotheses, Remark 5 linear independence, and `QuadNonCollinear` (contrast the sharp
`≤ 256` bound in `BilinearAlg.lean`). -/
theorem not_lem4_rank2_at_most_two :
    ¬ (∀ (n m : ℕ) (p₁ : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3))
      (p₂ : Fin (n + m + 1) → Fin (n + m + 1) → EuclideanSpace ℝ (Fin 3))
      (κ₁ κ₂ κ₃ κ₄ : ℝ),
      1 ≤ n → 1 ≤ m → IsIrreducibleTPB p₁ → IsIrreducibleTPB p₂ → tpbRho p₁ ≠ 0 →
      (∀ k : Fin 4, bdryDelta p₂ k ≠ 0 ∧ ![κ₁, κ₂, κ₃, κ₄] k ≠ 0 ∧
        bdryDelta p₂ k = ![κ₁, κ₂, κ₃, κ₄] k • tpbRho p₁) →
      LinearIndependent ℝ ![tpbRho p₁, tpbRho10 p₁] →
      LinearIndependent ℝ ![tpbRho p₁, tpbRho01 p₁] →
      (bilinearVecMatrix (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁)).rank = 2 →
      HaveCoincidence p₁ p₂ → HasBilinearReparam p₁ p₂ →
      ∃ s₁ s₂ : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ,
        ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ,
          BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ →
          QuadNonCollinear a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ →
          (a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂) = s₁ ∨
          (a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂) = s₂) := by
  intro h
  rcases lem4_rank2_four_solutions with
    ⟨p₁, p₂, κ₁, κ₂, κ₃, κ₄, hi1, hi2, hρ, hδ, hli10, hli01, hr, _, hco, hbil,
      hs1, hs2, hs3, _, hq1, hq2, hq3, _⟩
  rcases h 2 2 p₁ p₂ κ₁ κ₂ κ₃ κ₄ (by decide) (by decide) hi1 hi2 hρ hδ hli10 hli01 hr hco hbil with
    ⟨s₁, s₂, hs⟩
  rcases hs 1 0 2 2 4 5 3 3 hs1 hq1 with h1 | h1 <;>
    rcases hs 0 1 2 2 5 4 3 3 hs2 hq2 with h2 | h2 <;>
    rcases hs 1 0 2 2 5 4 3 3 hs3 hq3 with h3 | h3
  all_goals first | exact absurd (h1.trans h2.symm) (by simp [Prod.mk.injEq])
                  | exact absurd (h1.trans h3.symm) (by simp [Prod.mk.injEq])
                  | exact absurd (h2.trans h3.symm) (by simp [Prod.mk.injEq])

end Lemma4Rank2

section Lemma4Rank3

private def wL4R3A : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 1, 0 => pt3 1 0 0 | 0, 1 => pt3 0 1 0 | 1, 1 => pt3 0 0 1 | _, _ => 0

private def wL4R3B : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 1, 0 => pt3 1 2 0 | 0, 1 => pt3 2 4 0 | 2, 0 => pt3 0 0 2
  | 1, 1 => pt3 0 0 8 | 0, 2 => pt3 0 0 8 | _, _ => 0

private lemma evalTPB_l4r3A (u v : ℝ) :
    evalTPB (monomialToTPB wL4R3A) u v = pt3 u v (u * v) := by
  rw [evalTPB_monomialToTPB]; ext k; fin_cases k <;> simp [Fin.sum_univ_two, wL4R3A]

private lemma evalTPB_l4r3B (s t : ℝ) :
    evalTPB (monomialToTPB wL4R3B) s t =
      pt3 (s + 2 * t) (2 * s + 4 * t) ((s + 2 * t) * (2 * s + 4 * t)) := by
  rw [evalTPB_monomialToTPB]; ext k; fin_cases k <;> simp [Fin.sum_univ_three, wL4R3B] <;> ring

private lemma isIrreducibleTPB_l4r3A : IsIrreducibleTPB (monomialToTPB wL4R3A) := by
  rw [isIrreducibleTPB_iff]; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> refine isIrreducibleCurve_deg1_of_coord 0 ?_ <;>
      (simp only [coordProj_apply, coord_curveMonomialCoeff_col]
       simp [Fin.sum_univ_succ, wL4R3A])
  · fin_cases i <;> refine isIrreducibleCurve_deg1_of_coord 1 ?_ <;>
      (simp only [coordProj_apply, coord_curveMonomialCoeff_row]
       simp [Fin.sum_univ_succ, wL4R3A])

private lemma isIrreducibleTPB_l4r3B : IsIrreducibleTPB (monomialToTPB wL4R3B) := by
  rw [isIrreducibleTPB_iff]; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> refine isIrreducibleCurve_deg2_of_coord_deg1 2 0 ?_ ?_ ?_ <;>
      (simp only [coordProj_apply, ← curveMonomialCoeff_last, coord_curveMonomialCoeff_col]
       simp [Fin.sum_univ_succ, wL4R3B])
  · fin_cases i <;> refine isIrreducibleCurve_deg2_of_coord_deg1 2 0 ?_ ?_ ?_ <;>
      (simp only [coordProj_apply, ← curveMonomialCoeff_last, coord_curveMonomialCoeff_row]
       simp [Fin.sum_univ_succ, wL4R3B])

/-- Counterexample to Lemma 4 (`lem4`, line 502) in the rank-3 case when the domain quadrilateral
is collinear: `S₁(u, v) = (u, v, u*v)` and `S₂(s, t) = S₁(s + 2*t, 2*s + 4*t)` satisfy all
standing hypotheses with `rank(M) = 3`, yet `BilinearSysK6` admits infinitely many solutions
indexed by `r : ℝ`. -/
theorem lem4_rank3_collinear_quad_infinite :
    ∃ (p₁ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3))
      (p₂ : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)) (κ₁ κ₂ κ₃ κ₄ : ℝ),
      IsIrreducibleTPB p₁ ∧ IsIrreducibleTPB p₂ ∧ tpbRho p₁ ≠ 0 ∧
        (∀ k : Fin 4, bdryDelta p₂ k ≠ 0 ∧ ![κ₁, κ₂, κ₃, κ₄] k ≠ 0 ∧
          bdryDelta p₂ k = ![κ₁, κ₂, κ₃, κ₄] k • tpbRho p₁) ∧
        LinearIndependent ℝ ![tpbRho p₁, tpbRho10 p₁] ∧
        LinearIndependent ℝ ![tpbRho p₁, tpbRho01 p₁] ∧
        (bilinearVecMatrix (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁)).rank = 3 ∧
        (bilinearMatrixM 1 1 (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁)).rank = 3 ∧
        HaveCoincidence p₁ p₂ ∧ HasBilinearReparam p₁ p₂ ∧
        (∀ r : ℝ,
          BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ r (-2 * r) (r + 1) (-2 * r + 2) (r + 3) (-2 * r + 6)
            (r + 2) (-2 * r + 4)) ∧
        { q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ |
          BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
            q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2 }.Infinite := by
  let p₁ := monomialToTPB wL4R3A
  let p₂ := monomialToTPB wL4R3B
  have hρ : tpbRho p₁ = pt3 0 0 1 := by dsimp only [p₁]; rw [tpbRho_monomialToTPB]; rfl
  have h10 : tpbRho10 p₁ = pt3 0 1 0 := by
    dsimp only [p₁]; rw [tpbRho10_monomialToTPB (le_refl 1)]
    ext k; fin_cases k <;> norm_num [wL4R3A]
  have h01 : tpbRho01 p₁ = pt3 1 0 0 := by
    dsimp only [p₁]; rw [tpbRho01_monomialToTPB (le_refl 1)]
    ext k; fin_cases k <;> norm_num [wL4R3A]
  have hrank : (bilinearVecMatrix (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁)).rank = 3 :=
    (Matrix.rank_of_det_ne_zero (by rw [Matrix.det_fin_three]; simp [hρ, h10, h01])).trans
      (Fintype.card_fin 3)
  have heq : ∀ s t : ℝ, let uv := bilinearReparam 0 0 1 2 3 6 2 4 s t
      evalTPB p₂ s t = evalTPB p₁ uv.1 uv.2 := fun s t ↦ by
    dsimp only [p₁, p₂]; rw [evalTPB_l4r3A, evalTPB_l4r3B, bilinearReparam_apply]
    congr 1 <;> ring
  have hbilin : HasBilinearReparam p₁ p₂ :=
    (hasBilinearReparam_iff p₁ p₂).mpr ⟨0, 0, 1, 2, 3, 6, 2, 4, heq⟩
  have hs0 : BilinearSysK6 p₁ p₂ 2 8 2 8 0 0 1 2 3 6 2 4 := by
    have hraw := bilinearSysK6_of_bilinearReparam (n := 1) (m := 1) (le_refl 1) (le_refl 1) heq
    norm_num at hraw; exact hraw
  have hs0' := (bilinearSysK6_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hs0
  have hδprop : ∀ k : Fin 4, bdryDelta p₂ k ≠ 0 ∧ ![(2 : ℝ), 8, 2, 8] k ≠ 0 ∧
      bdryDelta p₂ k = ![(2 : ℝ), 8, 2, 8] k • tpbRho p₁ := fun k ↦
    ⟨isIrreducibleTPB_l4r3B.bdryDelta_ne_zero k, by fin_cases k <;> norm_num, hs0'.1 k⟩
  have hsol : ∀ r : ℝ,
      BilinearSysK6 p₁ p₂ 2 8 2 8 r (-2 * r) (r + 1) (-2 * r + 2) (r + 3) (-2 * r + 6)
        (r + 2) (-2 * r + 4) := fun r ↦ by
    rw [bilinearSysK6_iff]
    refine ⟨hs0'.1, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [← hs0'.2.1 k]
      fin_cases k <;> (dsimp only; rw [hρ, h10, h01]; ext idx; fin_cases idx <;> norm_num; ring)
    · fin_cases k <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
        Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, quadEdgeVec_zero,
        quadEdgeVec_one, quadEdgeVec_two, quadEdgeVec_three, pow_one] <;> ring
  let φ : ℝ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
    fun r ↦ (r, -2 * r, r + 1, -2 * r + 2, r + 3, -2 * r + 6, r + 2, -2 * r + 4)
  have him : (φ '' Set.univ).Infinite :=
    Set.infinite_univ.image fun r₁ _ r₂ _ heq ↦ congrArg Prod.fst heq
  refine ⟨p₁, p₂, 2, 8, 2, 8, isIrreducibleTPB_l4r3A, isIrreducibleTPB_l4r3B,
    ne_zero_of_coord_ne_zero (i := 2) (by rw [hρ]; norm_num), hδprop,
    linearIndependent_pair_of_det (a := 2) (b := 1) (by rw [hρ, h10]; norm_num),
    linearIndependent_pair_of_det (a := 2) (b := 0) (by rw [hρ, h01]; norm_num),
    hrank, (rank_bilinearMatrixM_eq (le_refl 1) (le_refl 1) _ _ _).trans hrank,
    haveCoincidence_of_hasBilinearReparam hbilin, hbilin, hsol, him.mono ?_⟩
  rintro _ ⟨r, _, rfl⟩; exact hsol r

/-- Universal refutation of Lemma 4 (`lem4`, line 502) uniqueness in the rank-3 case when
`QuadNonCollinear` is omitted. -/
theorem not_lem4_rank3_unique :
    ¬ (∀ (n m : ℕ) (p₁ : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3))
      (p₂ : Fin (n + m + 1) → Fin (n + m + 1) → EuclideanSpace ℝ (Fin 3))
      (κ₁ κ₂ κ₃ κ₄ : ℝ),
      1 ≤ n → 1 ≤ m → IsIrreducibleTPB p₁ → IsIrreducibleTPB p₂ → tpbRho p₁ ≠ 0 →
      (∀ k : Fin 4, bdryDelta p₂ k ≠ 0 ∧ ![κ₁, κ₂, κ₃, κ₄] k ≠ 0 ∧
        bdryDelta p₂ k = ![κ₁, κ₂, κ₃, κ₄] k • tpbRho p₁) →
      LinearIndependent ℝ ![tpbRho p₁, tpbRho10 p₁] →
      LinearIndependent ℝ ![tpbRho p₁, tpbRho01 p₁] →
      (bilinearVecMatrix (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁)).rank = 3 →
      HaveCoincidence p₁ p₂ → HasBilinearReparam p₁ p₂ →
      ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂' : ℝ,
        BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ →
        BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂' →
        a₁ = a₁' ∧ a₂ = a₂' ∧ b₁ = b₁' ∧ b₂ = b₂' ∧
        c₁ = c₁' ∧ c₂ = c₂' ∧ d₁ = d₁' ∧ d₂ = d₂') := by
  intro h
  rcases lem4_rank3_collinear_quad_infinite with
    ⟨p₁, p₂, κ₁, κ₂, κ₃, κ₄, hi1, hi2, hρ, hδ, hli10, hli01, hr, _, hco, hbil, hsol, _⟩
  have h0 := hsol 0; norm_num at h0; have h1 := hsol 1; norm_num at h1
  have huniq := h 1 1 p₁ p₂ κ₁ κ₂ κ₃ κ₄ (le_refl 1) (le_refl 1) hi1 hi2 hρ hδ hli10 hli01 hr hco
    hbil 0 0 1 2 3 6 2 4 1 (-2) 2 0 4 4 3 2 h0 h1
  norm_num at huniq

end Lemma4Rank3

section BilinearNonVacuity

private def wBnvA : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 1, 0 => pt3 1 0 0 | 0, 1 => pt3 0 1 0 | 2, 0 => pt3 0 0 1 | 0, 2 => pt3 0 0 1
  | 2, 1 => pt3 1 0 0 | 1, 2 => pt3 0 1 0 | 2, 2 => pt3 0 0 1 | _, _ => 0

private def wBnvB : Fin 5 → Fin 5 → EuclideanSpace ℝ (Fin 3)
  | 0, 1 => pt3 1 2 0 | 0, 2 => pt3 0 0 5 | 0, 3 => pt3 2 4 0 | 0, 4 => pt3 0 0 4
  | 1, 0 => pt3 1 1 0 | 1, 1 => pt3 0 0 6 | 1, 2 => pt3 5 8 0 | 1, 3 => pt3 0 0 12
  | 2, 0 => pt3 0 0 2 | 2, 1 => pt3 4 5 0 | 2, 2 => pt3 0 0 13 | 3, 0 => pt3 1 1 0
  | 3, 1 => pt3 0 0 6 | 4, 0 => pt3 0 0 1 | _, _ => 0

private lemma evalTPB_bnvA (u v : ℝ) :
    evalTPB (monomialToTPB wBnvA) u v =
      pt3 (u + u ^ 2 * v) (v + u * v ^ 2) (u ^ 2 * v ^ 2 + u ^ 2 + v ^ 2) := by
  rw [evalTPB_monomialToTPB]; ext k; fin_cases k <;> simp [Fin.sum_univ_three, wBnvA]; ring

private lemma evalTPB_bnvB (s t : ℝ) :
    evalTPB (monomialToTPB wBnvB) s t =
      evalTPB (monomialToTPB wBnvA) (s + t) (s + 2 * t) := by
  rw [evalTPB_bnvA]; ext k; fin_cases k <;>
    (rw [coord_evalTPB_monomialToTPB]; simp [Fin.sum_univ_succ, wBnvB]; ring)

private lemma isIrreducibleTPB_bnvA : IsIrreducibleTPB (monomialToTPB wBnvA) := by
  rw [isIrreducibleTPB_iff]; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> refine isIrreducibleCurve_deg2_of_top_pair 2 0 ?_ <;>
      (simp only [coordProj_apply, coord_curveMonomialCoeff_col]
       simp [Fin.sum_univ_succ, wBnvA])
  · fin_cases i <;> refine isIrreducibleCurve_deg2_of_top_pair 2 1 ?_ <;>
      (simp only [coordProj_apply, coord_curveMonomialCoeff_row]
       simp [Fin.sum_univ_succ, wBnvA])

private lemma isIrreducibleTPB_bnvB : IsIrreducibleTPB (monomialToTPB wBnvB) := by
  refine isIrreducibleTPB_deg4_single wBnvB 0 2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (try (intro k; fin_cases k)) <;> norm_num [wBnvB]

/-- Non-vacuity of the full standing and repaired hypotheses for Section 2.2: genuine non-planar
degree-`(2, 2)` and degree-`(4, 4)` irreducible surfaces satisfying Remark 5 linear independence,
`rank(M) = 3`, `HaveCoincidence`, `HaveCoincidentPart`, `HasBilinearReparam`, `BilinearSysK6`, and
`QuadNonCollinear` on a strictly convex nondegenerate parallelogram domain quadrilateral. -/
theorem bilinear_standing_hypotheses_nonvacuous :
    ∃ (p₁ : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3))
      (p₂ : Fin 5 → Fin 5 → EuclideanSpace ℝ (Fin 3)) (κ₁ κ₂ κ₃ κ₄ : ℝ),
      IsIrreducibleTPB p₁ ∧ IsIrreducibleTPB p₂ ∧ tpbRho p₁ ≠ 0 ∧
        (∀ k : Fin 4, bdryDelta p₂ k ≠ 0 ∧ ![κ₁, κ₂, κ₃, κ₄] k ≠ 0 ∧
          bdryDelta p₂ k = ![κ₁, κ₂, κ₃, κ₄] k • tpbRho p₁) ∧
        LinearIndependent ℝ ![tpbRho p₁, tpbRho10 p₁] ∧
        LinearIndependent ℝ ![tpbRho p₁, tpbRho01 p₁] ∧
        (bilinearVecMatrix (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁)).rank = 3 ∧
        (bilinearMatrixM 2 2 (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁)).rank = 3 ∧
        HaveCoincidence p₁ p₂ ∧ HaveCoincidentPart p₁ p₂ ∧ HasBilinearReparam p₁ p₂ ∧
        BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ 0 0 1 1 2 3 1 2 ∧
        QuadNonCollinear 0 0 1 1 2 3 1 2 ∧
        (bilinearQuad 0 0 1 1 2 3 1 2).HasNondegenerateVertices ℝ ∧
        Function.Injective (bilinearQuad 0 0 1 1 2 3 1 2).vertices ∧
        Convex ℝ { q : EuclideanSpace ℝ (Fin 2) |
          ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
            q = pt2 (bilinearReparam 0 0 1 1 2 3 1 2 s t).1
              (bilinearReparam 0 0 1 1 2 3 1 2 s t).2 } := by
  let p₁ := monomialToTPB wBnvA
  let p₂ := monomialToTPB wBnvB
  have hρ : tpbRho p₁ = pt3 0 0 1 := by dsimp only [p₁]; rw [tpbRho_monomialToTPB]; rfl
  have h10 : tpbRho10 p₁ = pt3 0 (1 / 2) 0 := by
    dsimp only [p₁]; rw [tpbRho10_monomialToTPB (by decide)]
    ext k; fin_cases k <;> norm_num [wBnvA]
  have h01 : tpbRho01 p₁ = pt3 (1 / 2) 0 0 := by
    dsimp only [p₁]; rw [tpbRho01_monomialToTPB (by decide)]
    ext k; fin_cases k <;> norm_num [wBnvA]
  have hrank : (bilinearVecMatrix (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁)).rank = 3 :=
    (Matrix.rank_of_det_ne_zero (by rw [Matrix.det_fin_three]; simp [hρ, h10, h01])).trans
      (Fintype.card_fin 3)
  have heq : ∀ s t : ℝ, let uv := bilinearReparam 0 0 1 1 2 3 1 2 s t
      evalTPB p₂ s t = evalTPB p₁ uv.1 uv.2 := fun s t ↦ by
    dsimp only [p₁, p₂]; rw [evalTPB_bnvB, bilinearReparam_apply]; congr 1 <;> ring
  have hbilin : HasBilinearReparam p₁ p₂ :=
    (hasBilinearReparam_iff p₁ p₂).mpr ⟨0, 0, 1, 1, 2, 3, 1, 2, heq⟩
  have hk6 : BilinearSysK6 p₁ p₂ 1 4 1 4 0 0 1 1 2 3 1 2 := by
    have hraw := bilinearSysK6_of_bilinearReparam (n := 2) (m := 2) (by decide) (by decide) heq
    norm_num at hraw; exact hraw
  have hδprop : ∀ k : Fin 4, bdryDelta p₂ k ≠ 0 ∧ ![(1 : ℝ), 4, 1, 4] k ≠ 0 ∧
      bdryDelta p₂ k = ![(1 : ℝ), 4, 1, 4] k • tpbRho p₁ := fun k ↦
    ⟨isIrreducibleTPB_bnvB.bdryDelta_ne_zero k, by fin_cases k <;> norm_num,
      ((bilinearSysK6_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hk6).1 k⟩
  have hpart : HaveCoincidentPart p₁ p₂ := (haveCoincidentPart_iff p₁ p₂).mpr
    ⟨haveCoincidence_of_hasBilinearReparam hbilin,
      ⟨evalTPB p₁ 0 0, evalTPB_mem_tpbLocus p₁ (by norm_num) (by norm_num),
        (by dsimp only [p₁, p₂]; rw [evalTPB_bnvB, evalTPB_bnvA, evalTPB_bnvA]; norm_num :
            evalTPB p₁ 0 0 = evalTPB p₂ 0 0) ▸
          evalTPB_mem_tpbLocus p₂ (by norm_num) (by norm_num)⟩⟩
  have hnd := hasNondegenerateVertices_and_inj (a₁ := 0) (a₂ := 0) (b₁ := 1) (b₂ := 1)
    (c₁ := 2) (c₂ := 3) (d₁ := 1) (d₂ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨p₁, p₂, 1, 4, 1, 4, isIrreducibleTPB_bnvA, isIrreducibleTPB_bnvB,
    ne_zero_of_coord_ne_zero (i := 2) (by rw [hρ]; norm_num), hδprop,
    linearIndependent_pair_of_det (a := 2) (b := 1) (by rw [hρ, h10]; norm_num),
    linearIndependent_pair_of_det (a := 2) (b := 0) (by rw [hρ, h01]; norm_num),
    hrank, (rank_bilinearMatrixM_eq (by decide) (by decide) _ _ _).trans hrank,
    haveCoincidence_of_hasBilinearReparam hbilin, hpart, hbilin, hk6,
    (quadNonCollinear_iff_exists_det_ne_zero 0 0 1 1 2 3 1 2).mpr ⟨0, 1, by norm_num⟩,
    hnd.1, hnd.2, convex_bilinearReparam_image_of_parallelogram (by norm_num) (by norm_num)⟩

end BilinearNonVacuity

end Papers.arxiv_2310_18337
