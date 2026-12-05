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

public import Papers.arxiv_2310_18337.SameDegreeAlg

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2.1 Refutations: Remark 5, Lemma 1, Proposition 1(i), Theorem 1, and Lemma 3

Formalizes explicit, irreducible counterexamples and universal refutation theorems under standard
Lean axioms for Section 2 and Subsection 2.1 of Krassimira Vlachkova, *Testing tensor product
Bézier surfaces for coincidence: A comprehensive solution* (`arXiv:2310.18337v1`), alongside a
standing-hypothesis non-vacuity witness:

1. **Remark 5 (`rmk5`, lines 163–165) & `tpbRho ≠ 0` (lines 258, 442)**:
   - Degree-`(1, 1)` `S(u, v) = (u + u*v/2, v, 0)` is irreducible with `tpbRho ≠ 0`,
     `tpbRho01 ≠ 0`, and `Collinear ℝ {0, tpbRho, tpbRho01}`.
   - Degree-`(2, 2)` `S(u, v) = (u, v, u^2*v^2 + u*v^2 + u^2*v + u^2 + v^2)` is irreducible with
     `tpbRho`, `tpbRho10`, `tpbRho01` all nonzero and both `{0, tpbRho, tpbRho10}` and
     `{0, tpbRho, tpbRho01}` collinear.
   - Degree-`(2, 2)` `S(u, v) = (u, v, u^2 + v^2)` is irreducible with `tpbRho = 0`.
2. **Lemma 1, Proposition 1(i) (`→`), and Theorem 1 (`→`) (lines 173–181, 208–216, 328–335)**:
   - Degree-`(2, 1)` `S₁(u, v) = (u^2*(1 + v), u + v, 0)` and `S₂(s, t) = (s + t, s^2*(1 + t), 0)`
     have `IsIrreducibleTPB`, `¬ GridEqUpToSymm p₁ p₂`, nonzero `tpbRho`, and `HaveCoincidence`
     (via `S(u, v) = (2u, 2v, 0)`), yet `{0, tpbRho p₁, tpbRho p₂}` is non-collinear and neither
     `HasAffineReparam` nor `HasDihedralAffineReparam` holds.
   - Degree-`(2, 2)` transposed pair `(p₁, gridTranspose p₁)` has `AreCoincident p₁ p₂`,
     `IsIrreducibleTPB`, and `¬ GridEqUpToFlips p₁ p₂`, yet `¬ HasAffineReparam p₁ p₂`.
3. **Lemma 3 (`lem3`, lines 299–325)**:
   - Degree-`(2, 2)` `S₁(u, v) = (u, v, u^2*v^2 + u^2 + v^2)` and
     `p₂ = reparamTPBAffine p₁ 1 3 (1/2) (3/2)` have `IsIrreducibleTPB`, `¬ GridEqUpToSymm p₁ p₂`,
     nonzero `tpbRho`, and `HaveCoincidence`, yet `(4, 1/t, 3/t, t/2, 3*t/2)` solves both
     `SameDegSysK2` and `SameDegSysK10` for all `t ≠ 0`.
4. **Non-vacuity**: Genuine non-planar degree-`(2, 2)` surfaces satisfying all standing and repaired
   hypotheses simultaneously.

## Main declarations

- `Papers.arxiv_2310_18337.rmk5_counterexample_deg11`,
  `Papers.arxiv_2310_18337.rmk5_counterexample_both_collinear`,
  `Papers.arxiv_2310_18337.tpbRho_zero_of_irreducibleTPB`,
  `Papers.arxiv_2310_18337.not_rmk5_collinear_01`,
  `Papers.arxiv_2310_18337.not_rmk5_both_collinear`,
  `Papers.arxiv_2310_18337.not_tpbRho_ne_zero_of_irreducibleTPB`.
- `Papers.arxiv_2310_18337.lem1_prop1_thm1_counterexample`,
  `Papers.arxiv_2310_18337.not_lem1_collinear_tpbRho`,
  `Papers.arxiv_2310_18337.not_prop1_i_fwd`,
  `Papers.arxiv_2310_18337.not_thm1_fwd`,
  `Papers.arxiv_2310_18337.prop1_i_areCoincident_gridTranspose_counterexample`,
  `Papers.arxiv_2310_18337.not_prop1_i_fwd_areCoincident`.
- `Papers.arxiv_2310_18337.lem3_infinite_solutions`,
  `Papers.arxiv_2310_18337.not_lem3_unique_k2`,
  `Papers.arxiv_2310_18337.not_lem3_unique_k10`.
- `Papers.arxiv_2310_18337.sameDeg_standing_hypotheses_nonvacuous`.

## Source correspondence

- Remark 5 (`rmk5`, lines 163–165) and `tpbRho ≠ 0` claims (lines 258, 442).
- Proposition 1(i) (`proposition1`, lines 173–181), Lemma 1 (`lem1`, lines 208–216), and Theorem 1
  (`thm1`, lines 328–335).
- Lemma 3 (`lem3`, lines 299–325).

## Formalization Notes

- Refutes all four claims of Subsection 2.1 and Remark 5 under full standing hypotheses.
-/

public section

namespace Papers.arxiv_2310_18337

open Finset

section PrivateHelpers

private def coordProj (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ where
  toFun v := v k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma coordProj_apply (k : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    coordProj k v = v k := rfl

private lemma ne_zero_of_coord_ne_zero {v : EuclideanSpace ℝ (Fin 3)} {i : Fin 3}
    (h : coordProj i v ≠ 0) : v ≠ 0 := by
  intro hv; rw [hv, map_zero] at h; exact h rfl

private lemma evalCurve_monomialToTPB_col {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (j : Fin (m + 1)) (u : ℝ) :
    Bezier.evalCurve n (fun i ↦ monomialToTPB w i j) u =
      ∑ k : Fin (n + 1), (u ^ k.1) •
        ∑ l : Fin (m + 1), ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) • w k l := by
  rw [Bezier.evalCurve_def]
  simp_rw [monomialToTPB_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [pow_eq_sum_bernstein n k.1 (Nat.lt_succ_iff.mp k.isLt) u, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma curveMonomialCoeff_monomialToTPB_col {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (j : Fin (m + 1)) (k : Fin (n + 1)) :
    curveMonomialCoeff (fun i ↦ monomialToTPB w i j) k =
      ∑ l : Fin (m + 1), ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) • w k l := by
  let d : Fin (n + 1) → E := fun k ↦
    curveMonomialCoeff (fun i ↦ monomialToTPB w i j) k -
      ∑ l : Fin (m + 1), ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) • w k l
  have hd : ∀ u : ℝ, ∑ k : Fin (n + 1), (u ^ k.1) • d k = 0 := fun u ↦ by
    simp only [d, smul_sub, Finset.sum_sub_distrib, ← evalCurve_eq_sum_monomial,
      evalCurve_monomialToTPB_col, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_sum_pow_eq_zero_forall d hd k)

private lemma curveDelta_monomialToTPB_col {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (j : Fin (m + 1)) :
    curveDelta (fun i ↦ monomialToTPB w i j) =
      ∑ l : Fin (m + 1), ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) •
        w ⟨n, Nat.lt_succ_self n⟩ l := by
  rw [← curveMonomialCoeff_last, curveMonomialCoeff_monomialToTPB_col]

private lemma evalCurve_monomialToTPB_row {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (i : Fin (n + 1)) (v : ℝ) :
    Bezier.evalCurve m (fun j ↦ monomialToTPB w i j) v =
      ∑ l : Fin (m + 1), (v ^ l.1) •
        ∑ k : Fin (n + 1), ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ)) • w k l := by
  rw [Bezier.evalCurve_def]
  simp_rw [monomialToTPB_def, Finset.smul_sum, smul_smul]
  have hswap : (∑ j : Fin (m + 1), ∑ k : Fin (n + 1), ∑ l : Fin (m + 1),
      (Bezier.bernsteinEval m j.1 v * ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ) *
        ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)))) • w k l) =
      ∑ l : Fin (m + 1), ∑ k : Fin (n + 1), ∑ j : Fin (m + 1),
        (Bezier.bernsteinEval m j.1 v * ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ) *
          ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)))) • w k l := by
    calc _ = ∑ j : Fin (m + 1), ∑ l : Fin (m + 1), ∑ k : Fin (n + 1), _ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ l : Fin (m + 1), ∑ j : Fin (m + 1), ∑ k : Fin (n + 1), _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [pow_eq_sum_bernstein m l.1 (Nat.lt_succ_iff.mp l.isLt) v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma curveMonomialCoeff_monomialToTPB_row {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (i : Fin (n + 1)) (l : Fin (m + 1)) :
    curveMonomialCoeff (fun j ↦ monomialToTPB w i j) l =
      ∑ k : Fin (n + 1), ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ)) • w k l := by
  let d : Fin (m + 1) → E := fun l ↦
    curveMonomialCoeff (fun j ↦ monomialToTPB w i j) l -
      ∑ k : Fin (n + 1), ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ)) • w k l
  have hd : ∀ v : ℝ, ∑ l : Fin (m + 1), (v ^ l.1) • d l = 0 := fun v ↦ by
    simp only [d, smul_sub, Finset.sum_sub_distrib, ← evalCurve_eq_sum_monomial,
      evalCurve_monomialToTPB_row, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_sum_pow_eq_zero_forall d hd l)

private lemma curveDelta_monomialToTPB_row {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (i : Fin (n + 1)) :
    curveDelta (fun j ↦ monomialToTPB w i j) =
      ∑ k : Fin (n + 1), ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ)) •
        w k ⟨m, Nat.lt_succ_self m⟩ := by
  rw [← curveMonomialCoeff_last, curveMonomialCoeff_monomialToTPB_row]

private lemma tpbMonomialCoeff_monomialToTPB {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (k : Fin (n + 1)) (l : Fin (m + 1)) :
    tpbMonomialCoeff (monomialToTPB w) k l = w k l :=
  monomial_coeffs_unique (tpbMonomialCoeff (monomialToTPB w)) w (fun s t ↦ by
    rw [← evalTPB_eq_sum_monomial, evalTPB_monomialToTPB]) k l

private lemma tpbRho_monomialToTPB {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) :
    tpbRho (monomialToTPB w) = w ⟨n, Nat.lt_succ_self n⟩ ⟨m, Nat.lt_succ_self m⟩ := by
  rw [← tpbMonomialCoeff_last_last, tpbMonomialCoeff_monomialToTPB]

private lemma tpbRho10_monomialToTPB {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (hn : 1 ≤ n) (w : Fin (n + 1) → Fin (m + 1) → E) :
    tpbRho10 (monomialToTPB w) = (1 / (n : ℝ)) • w ⟨n - 1, by omega⟩ ⟨m, Nat.lt_succ_self m⟩ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := tpbMonomialCoeff_pred_last hn (monomialToTPB w)
  rw [tpbMonomialCoeff_monomialToTPB] at h
  have hinv := congrArg ((1 / (n : ℝ)) • ·) h
  rw [smul_smul, one_div_mul_cancel hn0, one_smul] at hinv
  exact hinv.symm

private lemma tpbRho01_monomialToTPB {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (hm : 1 ≤ m) (w : Fin (n + 1) → Fin (m + 1) → E) :
    tpbRho01 (monomialToTPB w) = (1 / (m : ℝ)) • w ⟨n, Nat.lt_succ_self n⟩ ⟨m - 1, by omega⟩ := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := tpbMonomialCoeff_last_pred hm (monomialToTPB w)
  rw [tpbMonomialCoeff_monomialToTPB] at h
  have hinv := congrArg ((1 / (m : ℝ)) • ·) h
  rw [smul_smul, one_div_mul_cancel hm0, one_smul] at hinv
  exact hinv.symm

private lemma isIrreducibleCurve_deg1_of_coord {c : Fin 2 → EuclideanSpace ℝ (Fin 3)}
    (idx : Fin 3) (hidx : coordProj idx (curveMonomialCoeff c 1) ≠ 0) :
    IsIrreducibleCurve c := by
  have hdelta : curveDelta c ≠ 0 := by
    intro h0
    rw [← curveMonomialCoeff_last] at h0
    have h0' : curveMonomialCoeff c 1 = 0 := h0
    rw [h0', map_zero] at hidx
    exact hidx rfl
  exact isIrreducibleCurve_of_coord_deg_one (le_refl 1) c hdelta
    ⟨coordProj idx, hidx, fun ⟨k, hklt⟩ hk ↦ by dsimp only at hk; omega⟩

private lemma isIrreducibleCurve_deg2_of_coord_deg1 {c : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (idxΔ idx1 : Fin 3) (hdelta : coordProj idxΔ (curveDelta c) ≠ 0)
    (hf1 : coordProj idx1 (curveMonomialCoeff c 1) ≠ 0)
    (hf2 : coordProj idx1 (curveMonomialCoeff c 2) = 0) :
    IsIrreducibleCurve c :=
  isIrreducibleCurve_of_coord_deg_one (by decide) c (ne_zero_of_coord_ne_zero hdelta)
    ⟨coordProj idx1, hf1, fun k hk ↦ by
      fin_cases k
      · simp at hk
      · simp at hk
      · exact hf2⟩

private lemma isIrreducibleCurve_deg2_of_top_pair {c : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (i₁ i₂ : Fin 3)
    (hdet : coordProj i₁ (curveMonomialCoeff c 2) * coordProj i₂ (curveMonomialCoeff c 1) ≠
      coordProj i₂ (curveMonomialCoeff c 2) * coordProj i₁ (curveMonomialCoeff c 1)) :
    IsIrreducibleCurve c :=
  isIrreducibleCurve_of_top_pair_noncollinear (by decide) c ⟨coordProj i₁, coordProj i₂, hdet⟩

private lemma not_collinear_zero_pair {u v : EuclideanSpace ℝ (Fin 3)} {a b : Fin 3}
    (h : u a * v b ≠ u b * v a) :
    ¬ Collinear ℝ ({0, u, v} : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hcol
  rcases (collinear_iff_of_mem (by simp : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ({0, u, v} :
      Set (EuclideanSpace ℝ (Fin 3))))).mp hcol with ⟨w, hw⟩
  rcases hw u (by simp) with ⟨r₁, rfl⟩
  rcases hw v (by simp) with ⟨r₂, rfl⟩
  apply h
  simp only [vadd_eq_add, add_zero, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma collinear_zero_pair_of_smul {u v : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (h : v = r • u) :
    Collinear ℝ ({0, u, v} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [collinear_iff_of_mem (by simp : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ({0, u, v} :
      Set (EuclideanSpace ℝ (Fin 3))))]
  refine ⟨u, fun x hx ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨r, by simp [h]⟩

private lemma linearIndependent_pair_of_det {u v : EuclideanSpace ℝ (Fin 3)} {a b : Fin 3}
    (h : u a * v b ≠ u b * v a) : LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : c 0 * u a + c 1 * v a = 0 := by
    simpa [Fin.sum_univ_two] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x a) hc
  have h2 : c 0 * u b + c 1 * v b = 0 := by
    simpa [Fin.sum_univ_two] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x b) hc
  have hdet : u a * v b - u b * v a ≠ 0 := sub_ne_zero.mpr h
  have hc0 : c 0 = 0 := mul_left_cancel₀ hdet (by linear_combination v b * h1 - v a * h2)
  have hc1 : c 1 = 0 := mul_left_cancel₀ hdet (by linear_combination u a * h2 - u b * h1)
  intro i; fin_cases i <;> assumption

private lemma hasAffineReparam_of_gridFlip_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E} (k : Fin 4) (hk : gridFlip k p₂ = p₁) :
    HasAffineReparam p₁ p₂ := by
  rw [hasAffineReparam_iff, ← hk]
  rcases k with ⟨k, hk4⟩
  interval_cases k
  · exact ⟨0, 1, 0, 1, fun s t ↦ by
      rw [show (⟨0, hk4⟩ : Fin 4) = 0 from rfl, evalTPB_gridFlip]; dsimp only
      congr 1 <;> ring⟩
  · exact ⟨1, 0, 0, 1, fun s t ↦ by
      rw [show (⟨1, hk4⟩ : Fin 4) = 1 from rfl, evalTPB_gridFlip]; dsimp only
      congr 1 <;> ring⟩
  · exact ⟨0, 1, 1, 0, fun s t ↦ by
      rw [show (⟨2, hk4⟩ : Fin 4) = 2 from rfl, evalTPB_gridFlip]; dsimp only
      congr 1 <;> ring⟩
  · exact ⟨1, 0, 1, 0, fun s t ↦ by
      rw [show (⟨3, hk4⟩ : Fin 4) = 3 from rfl, evalTPB_gridFlip]; dsimp only
      congr 1 <;> ring⟩

private lemma not_gridEqUpToFlips_of_not_hasAffineReparam {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E} (h : ¬ HasAffineReparam p₁ p₂) :
    ¬ GridEqUpToFlips p₁ p₂ := by
  rw [gridEqUpToFlips_iff]
  rintro ⟨k, hk⟩
  exact h (hasAffineReparam_of_gridFlip_eq k hk)

private lemma hasDihedralAffineReparam_of_gridEqUpToSymm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E} (h : GridEqUpToSymm p₁ p₂) :
    HasDihedralAffineReparam p₁ p₂ := by
  rw [gridEqUpToSymm_iff, gridEqUpToFlips_iff] at h
  rw [hasDihedralAffineReparam_iff]
  rcases h with ⟨k, hk⟩ | ⟨hnm, hdi⟩
  · exact Or.inl (hasAffineReparam_of_gridFlip_eq k hk)
  · subst hnm; dsimp only at hdi; rw [gridEqUpToDihedral_iff] at hdi
    rcases hdi with ⟨⟨k, hk8⟩, hk⟩
    interval_cases k
    · rw [show (⟨0, hk8⟩ : Fin 8) = 0 from rfl, gridDihedral_lt (by decide)] at hk
      exact Or.inl (hasAffineReparam_of_gridFlip_eq 0 hk)
    · rw [show (⟨1, hk8⟩ : Fin 8) = 1 from rfl, gridDihedral_lt (by decide)] at hk
      exact Or.inl (hasAffineReparam_of_gridFlip_eq 1 hk)
    · rw [show (⟨2, hk8⟩ : Fin 8) = 2 from rfl, gridDihedral_lt (by decide)] at hk
      exact Or.inl (hasAffineReparam_of_gridFlip_eq 2 hk)
    · rw [show (⟨3, hk8⟩ : Fin 8) = 3 from rfl, gridDihedral_lt (by decide)] at hk
      exact Or.inl (hasAffineReparam_of_gridFlip_eq 3 hk)
    · rw [show (⟨4, hk8⟩ : Fin 8) = 4 from rfl, gridDihedral_ge (by decide)] at hk
      rw [← hk]
      exact Or.inr ⟨rfl, 0, 1, 0, 1, fun s t ↦ by
        rw [show (⟨(4 : Fin 8).1 - 4, by decide⟩ : Fin 4) = 0 from rfl, evalTPB_gridFlip]
        dsimp only; rw [evalTPB_gridTranspose]; congr 1 <;> ring⟩
    · rw [show (⟨5, hk8⟩ : Fin 8) = 5 from rfl, gridDihedral_ge (by decide)] at hk
      rw [← hk]
      exact Or.inr ⟨rfl, 1, 0, 0, 1, fun s t ↦ by
        rw [show (⟨(5 : Fin 8).1 - 4, by decide⟩ : Fin 4) = 1 from rfl, evalTPB_gridFlip]
        dsimp only; rw [evalTPB_gridTranspose]; congr 1 <;> ring⟩
    · rw [show (⟨6, hk8⟩ : Fin 8) = 6 from rfl, gridDihedral_ge (by decide)] at hk
      rw [← hk]
      exact Or.inr ⟨rfl, 0, 1, 1, 0, fun s t ↦ by
        rw [show (⟨(6 : Fin 8).1 - 4, by decide⟩ : Fin 4) = 2 from rfl, evalTPB_gridFlip]
        dsimp only; rw [evalTPB_gridTranspose]; congr 1 <;> ring⟩
    · rw [show (⟨7, hk8⟩ : Fin 8) = 7 from rfl, gridDihedral_ge (by decide)] at hk
      rw [← hk]
      exact Or.inr ⟨rfl, 1, 0, 1, 0, fun s t ↦ by
        rw [show (⟨(7 : Fin 8).1 - 4, by decide⟩ : Fin 4) = 3 from rfl, evalTPB_gridFlip]
        dsimp only; rw [evalTPB_gridTranspose]; congr 1 <;> ring⟩

private lemma tpbRho_gridFlip_deg2 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : Fin 4) (p : Fin 3 → Fin 3 → E) : tpbRho (gridFlip k p) = tpbRho p := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · rw [show (⟨0, hk⟩ : Fin 4) = 0 from rfl, gridFlip_zero]
  · rw [tpbRho_eq_of_affineReparam (a := 1) (b := 0) (c := 0) (d := 1) fun s t ↦ by
      rw [show (⟨1, hk⟩ : Fin 4) = 1 from rfl, evalTPB_gridFlip]; dsimp only
      congr 1 <;> ring]
    norm_num
  · rw [tpbRho_eq_of_affineReparam (a := 0) (b := 1) (c := 1) (d := 0) fun s t ↦ by
      rw [show (⟨2, hk⟩ : Fin 4) = 2 from rfl, evalTPB_gridFlip]; dsimp only
      congr 1 <;> ring]
    norm_num
  · rw [tpbRho_eq_of_affineReparam (a := 1) (b := 0) (c := 1) (d := 0) fun s t ↦ by
      rw [show (⟨3, hk⟩ : Fin 4) = 3 from rfl, evalTPB_gridFlip]; dsimp only
      congr 1 <;> ring]
    norm_num

private lemma tpbRho_eq_of_gridEqUpToSymm_deg2 {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p₁ p₂ : Fin 3 → Fin 3 → E} (h : GridEqUpToSymm p₁ p₂) : tpbRho p₁ = tpbRho p₂ := by
  rw [gridEqUpToSymm_of_eq, gridEqUpToDihedral_iff] at h
  rcases h with ⟨k, hk⟩
  rw [← hk]
  rcases Nat.lt_or_ge k.1 4 with hk4 | hk4
  · rw [gridDihedral_lt hk4, tpbRho_gridFlip_deg2]
  · rw [gridDihedral_ge hk4, tpbRho_gridFlip_deg2, tpbRho_gridTranspose]

private lemma isIrreducibleTPB_deg1_deg1_coord1
    (w : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3)) (c1 r1 : Fin 3)
    (hc : ∀ j : Fin 2, coordProj c1 (curveMonomialCoeff (fun i ↦ monomialToTPB w i j) 1) ≠ 0)
    (hr : ∀ i : Fin 2, coordProj r1 (curveMonomialCoeff (fun j ↦ monomialToTPB w i j) 1) ≠ 0) :
    IsIrreducibleTPB (monomialToTPB w) :=
  (isIrreducibleTPB_iff _).mpr
    ⟨fun j ↦ isIrreducibleCurve_deg1_of_coord c1 (hc j),
     fun i ↦ isIrreducibleCurve_deg1_of_coord r1 (hr i)⟩

private lemma isIrreducibleTPB_deg2_deg1_coord1
    (w : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 3)) (cΔ c1 r1 : Fin 3)
    (hcΔ : ∀ j : Fin 2, coordProj cΔ (curveDelta (fun i ↦ monomialToTPB w i j)) ≠ 0)
    (hc1 : ∀ j : Fin 2,
      coordProj c1 (curveMonomialCoeff (fun i ↦ monomialToTPB w i j) 1) ≠ 0)
    (hc2 : ∀ j : Fin 2,
      coordProj c1 (curveMonomialCoeff (fun i ↦ monomialToTPB w i j) 2) = 0)
    (hr : ∀ i : Fin 3,
      coordProj r1 (curveMonomialCoeff (fun j ↦ monomialToTPB w i j) 1) ≠ 0) :
    IsIrreducibleTPB (monomialToTPB w) :=
  (isIrreducibleTPB_iff _).mpr
    ⟨fun j ↦ isIrreducibleCurve_deg2_of_coord_deg1 cΔ c1 (hcΔ j) (hc1 j) (hc2 j),
     fun i ↦ isIrreducibleCurve_deg1_of_coord r1 (hr i)⟩

private lemma isIrreducibleTPB_deg2_deg2_coord1
    (w : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)) (cΔc c1c cΔr c1r : Fin 3)
    (hcΔ : ∀ j : Fin 3, coordProj cΔc (curveDelta (fun i ↦ monomialToTPB w i j)) ≠ 0)
    (hc1 : ∀ j : Fin 3,
      coordProj c1c (curveMonomialCoeff (fun i ↦ monomialToTPB w i j) 1) ≠ 0)
    (hc2 : ∀ j : Fin 3,
      coordProj c1c (curveMonomialCoeff (fun i ↦ monomialToTPB w i j) 2) = 0)
    (hrΔ : ∀ i : Fin 3, coordProj cΔr (curveDelta (fun j ↦ monomialToTPB w i j)) ≠ 0)
    (hr1 : ∀ i : Fin 3,
      coordProj c1r (curveMonomialCoeff (fun j ↦ monomialToTPB w i j) 1) ≠ 0)
    (hr2 : ∀ i : Fin 3,
      coordProj c1r (curveMonomialCoeff (fun j ↦ monomialToTPB w i j) 2) = 0) :
    IsIrreducibleTPB (monomialToTPB w) :=
  (isIrreducibleTPB_iff _).mpr
    ⟨fun j ↦ isIrreducibleCurve_deg2_of_coord_deg1 cΔc c1c (hcΔ j) (hc1 j) (hc2 j),
     fun i ↦ isIrreducibleCurve_deg2_of_coord_deg1 cΔr c1r (hrΔ i) (hr1 i) (hr2 i)⟩

private lemma isIrreducibleTPB_deg2_deg2_top_pair
    (w : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)) (c₁ c₂ r₁ r₂ : Fin 3)
    (hc : ∀ j : Fin 3,
      coordProj c₁ (curveMonomialCoeff (fun i ↦ monomialToTPB w i j) 2) *
        coordProj c₂ (curveMonomialCoeff (fun i ↦ monomialToTPB w i j) 1) ≠
      coordProj c₂ (curveMonomialCoeff (fun i ↦ monomialToTPB w i j) 2) *
        coordProj c₁ (curveMonomialCoeff (fun i ↦ monomialToTPB w i j) 1))
    (hr : ∀ i : Fin 3,
      coordProj r₁ (curveMonomialCoeff (fun j ↦ monomialToTPB w i j) 2) *
        coordProj r₂ (curveMonomialCoeff (fun j ↦ monomialToTPB w i j) 1) ≠
      coordProj r₂ (curveMonomialCoeff (fun j ↦ monomialToTPB w i j) 2) *
        coordProj r₁ (curveMonomialCoeff (fun j ↦ monomialToTPB w i j) 1)) :
    IsIrreducibleTPB (monomialToTPB w) :=
  (isIrreducibleTPB_iff _).mpr
    ⟨fun j ↦ isIrreducibleCurve_deg2_of_top_pair c₁ c₂ (hc j),
     fun i ↦ isIrreducibleCurve_deg2_of_top_pair r₁ r₂ (hr i)⟩

end PrivateHelpers

section Remark5AndRhoZero

private noncomputable def wRmk5Deg11 : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 1, 0 => pt3 1 0 0
  | 0, 1 => pt3 0 1 0
  | 1, 1 => pt3 (1 / 2) 0 0
  | _, _ => 0

private lemma isIrreducibleTPB_rmk5Deg11 : IsIrreducibleTPB (monomialToTPB wRmk5Deg11) := by
  refine isIrreducibleTPB_deg1_deg1_coord1 wRmk5Deg11 0 1 ?_ ?_ <;> intro k <;> fin_cases k <;>
    simp only [curveMonomialCoeff_monomialToTPB_col, curveMonomialCoeff_monomialToTPB_row,
      coordProj_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue] <;>
    norm_num [wRmk5Deg11]

/-- Counterexample to Remark 5 (`deg (1, 1)`): `S(u, v) = (u + u*v/2, v, 0)` is irreducible
(`IsIrreducibleTPB`) with `tpbRho ≠ 0` and `tpbRho01 ≠ 0`, yet `{0, tpbRho, tpbRho01}` is
collinear. -/
theorem rmk5_counterexample_deg11 :
    ∃ p : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3),
      IsIrreducibleTPB p ∧ tpbRho p ≠ 0 ∧ tpbRho01 p ≠ 0 ∧
        Collinear ℝ ({0, tpbRho p, tpbRho01 p} : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨monomialToTPB wRmk5Deg11, isIrreducibleTPB_rmk5Deg11, ?_, ?_, ?_⟩
  · rw [tpbRho_monomialToTPB]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    norm_num [wRmk5Deg11] at h0
  · rw [tpbRho01_monomialToTPB (n := 1) (m := 1) (le_refl 1)]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    norm_num [wRmk5Deg11] at h0
  · refine collinear_zero_pair_of_smul (r := 2) ?_
    rw [tpbRho_monomialToTPB, tpbRho01_monomialToTPB (n := 1) (m := 1) (le_refl 1)]
    ext k; fin_cases k <;> norm_num [wRmk5Deg11]

/-- Universal refutation of Remark 5 (`{0, tpbRho, tpbRho01}` non-collinearity) under `1 ≤ n`,
`1 ≤ m`, `IsIrreducibleTPB`, and `tpbRho ≠ 0`. -/
theorem not_rmk5_collinear_01 :
    ¬ (∀ (n m : ℕ) (p : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)),
      1 ≤ n → 1 ≤ m → IsIrreducibleTPB p → tpbRho p ≠ 0 →
        ¬ Collinear ℝ ({0, tpbRho p, tpbRho01 p} : Set (EuclideanSpace ℝ (Fin 3)))) := by
  intro h
  rcases rmk5_counterexample_deg11 with ⟨p, hirr, hρ, _, hcol⟩
  exact h 1 1 p (le_refl 1) (le_refl 1) hirr hρ hcol

private def wRmk5Both : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 1, 0 => pt3 1 0 0
  | 0, 1 => pt3 0 1 0
  | 2, 0 => pt3 0 0 1
  | 0, 2 => pt3 0 0 1
  | 1, 2 => pt3 0 0 1
  | 2, 1 => pt3 0 0 1
  | 2, 2 => pt3 0 0 1
  | _, _ => 0

private lemma isIrreducibleTPB_rmk5Both : IsIrreducibleTPB (monomialToTPB wRmk5Both) := by
  refine isIrreducibleTPB_deg2_deg2_coord1 wRmk5Both 2 0 2 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro k <;>
    fin_cases k <;> simp only [curveDelta_monomialToTPB_col, curveMonomialCoeff_monomialToTPB_col,
      curveDelta_monomialToTPB_row, curveMonomialCoeff_monomialToTPB_row, coordProj_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue] <;> norm_num [wRmk5Both]

/-- Counterexample to Remark 5 (both pairs collinear, `deg (2, 2)`):
`S(u, v) = (u, v, u^2*v^2 + u*v^2 + u^2*v + u^2 + v^2)` is irreducible (`IsIrreducibleTPB`) with
`tpbRho`, `tpbRho10`, `tpbRho01` all nonzero, yet BOTH `{0, tpbRho, tpbRho10}` and
`{0, tpbRho, tpbRho01}` are collinear. -/
theorem rmk5_counterexample_both_collinear :
    ∃ p : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3),
      IsIrreducibleTPB p ∧ tpbRho p ≠ 0 ∧ tpbRho10 p ≠ 0 ∧ tpbRho01 p ≠ 0 ∧
        Collinear ℝ ({0, tpbRho p, tpbRho10 p} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        Collinear ℝ ({0, tpbRho p, tpbRho01 p} : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨monomialToTPB wRmk5Both, isIrreducibleTPB_rmk5Both, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tpbRho_monomialToTPB]
    intro h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    norm_num [wRmk5Both] at h2
  · rw [tpbRho10_monomialToTPB (n := 2) (m := 2) (by decide)]
    intro h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    norm_num [wRmk5Both] at h2
  · rw [tpbRho01_monomialToTPB (n := 2) (m := 2) (by decide)]
    intro h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    norm_num [wRmk5Both] at h2
  · refine collinear_zero_pair_of_smul (r := 1 / 2) ?_
    rw [tpbRho_monomialToTPB, tpbRho10_monomialToTPB (n := 2) (m := 2) (by decide)]
    ext k; fin_cases k <;> norm_num [wRmk5Both]
  · refine collinear_zero_pair_of_smul (r := 1 / 2) ?_
    rw [tpbRho_monomialToTPB, tpbRho01_monomialToTPB (n := 2) (m := 2) (by decide)]
    ext k; fin_cases k <;> norm_num [wRmk5Both]

/-- Universal refutation of Remark 5 even when all three corner differences are nonzero. -/
theorem not_rmk5_both_collinear :
    ¬ (∀ (n m : ℕ) (p : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)),
      1 ≤ n → 1 ≤ m → IsIrreducibleTPB p →
      tpbRho p ≠ 0 → tpbRho10 p ≠ 0 → tpbRho01 p ≠ 0 →
      ¬ Collinear ℝ ({0, tpbRho p, tpbRho10 p} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        ¬ Collinear ℝ ({0, tpbRho p, tpbRho01 p} : Set (EuclideanSpace ℝ (Fin 3)))) := by
  intro h
  rcases rmk5_counterexample_both_collinear with ⟨p, hirr, hρ, h10, h01, hc1, _⟩
  exact (h 2 2 p (by decide) (by decide) hirr hρ h10 h01).1 hc1

private def wRhoZero : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 1, 0 => pt3 1 0 0
  | 0, 1 => pt3 0 1 0
  | 2, 0 => pt3 0 0 1
  | 0, 2 => pt3 0 0 1
  | _, _ => 0

private lemma isIrreducibleTPB_rhoZero : IsIrreducibleTPB (monomialToTPB wRhoZero) := by
  refine isIrreducibleTPB_deg2_deg2_coord1 wRhoZero 2 0 2 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro k <;>
    fin_cases k <;> simp only [curveDelta_monomialToTPB_col, curveMonomialCoeff_monomialToTPB_col,
      curveDelta_monomialToTPB_row, curveMonomialCoeff_monomialToTPB_row, coordProj_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue] <;> norm_num [wRhoZero]

/-- Counterexample to the claim (lines 258, 442) that irreducibility forces `tpbRho ≠ 0`:
`S(u, v) = (u, v, u^2 + v^2)` is irreducible (`IsIrreducibleTPB`), yet `tpbRho = 0`. -/
theorem tpbRho_zero_of_irreducibleTPB :
    ∃ p : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3), IsIrreducibleTPB p ∧ tpbRho p = 0 := by
  refine ⟨monomialToTPB wRhoZero, isIrreducibleTPB_rhoZero, ?_⟩
  rw [tpbRho_monomialToTPB]; rfl

/-- Universal refutation of `IsIrreducibleTPB p → tpbRho p ≠ 0`. -/
theorem not_tpbRho_ne_zero_of_irreducibleTPB :
    ¬ (∀ (n m : ℕ) (p : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)),
      1 ≤ n → 1 ≤ m → IsIrreducibleTPB p → tpbRho p ≠ 0) := by
  intro h
  rcases tpbRho_zero_of_irreducibleTPB with ⟨p, hirr, h0⟩
  exact h 2 2 p (by decide) (by decide) hirr h0

end Remark5AndRhoZero

section Lemma1Prop1Thm1

private def wLem1A : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 1, 0 => pt3 0 1 0
  | 0, 1 => pt3 0 1 0
  | 2, 0 => pt3 1 0 0
  | 2, 1 => pt3 1 0 0
  | _, _ => 0

private def wLem1B : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 1, 0 => pt3 1 0 0
  | 0, 1 => pt3 1 0 0
  | 2, 0 => pt3 0 1 0
  | 2, 1 => pt3 0 1 0
  | _, _ => 0

private def wLem1Shared : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 1, 0 => pt3 2 0 0
  | 0, 1 => pt3 0 2 0
  | _, _ => 0

private lemma evalTPB_lem1A (u v : ℝ) :
    evalTPB (monomialToTPB wLem1A) u v = pt3 (u ^ 2 * (1 + v)) (u + v) 0 := by
  rw [evalTPB_monomialToTPB]
  ext k; fin_cases k <;> simp [Fin.sum_univ_three, Fin.sum_univ_two, wLem1A] <;> ring

private lemma evalTPB_lem1B (s t : ℝ) :
    evalTPB (monomialToTPB wLem1B) s t = pt3 (s + t) (s ^ 2 * (1 + t)) 0 := by
  rw [evalTPB_monomialToTPB]
  ext k; fin_cases k <;> simp [Fin.sum_univ_three, Fin.sum_univ_two, wLem1B] <;> ring

private lemma evalTPB_lem1Shared (u v : ℝ) :
    evalTPB (monomialToTPB wLem1Shared) u v = pt3 (2 * u) (2 * v) 0 := by
  rw [evalTPB_monomialToTPB]
  ext k; fin_cases k <;> simp [Fin.sum_univ_two, wLem1Shared] <;> ring

private lemma isIrreducibleTPB_lem1A : IsIrreducibleTPB (monomialToTPB wLem1A) := by
  refine isIrreducibleTPB_deg2_deg1_coord1 wLem1A 0 1 1 ?_ ?_ ?_ ?_ <;> intro k <;> fin_cases k <;>
    simp only [curveDelta_monomialToTPB_col, curveMonomialCoeff_monomialToTPB_col,
      curveMonomialCoeff_monomialToTPB_row, coordProj_apply, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Fin.isValue] <;> norm_num [wLem1A]

private lemma isIrreducibleTPB_lem1B : IsIrreducibleTPB (monomialToTPB wLem1B) := by
  refine isIrreducibleTPB_deg2_deg1_coord1 wLem1B 1 0 0 ?_ ?_ ?_ ?_ <;> intro k <;> fin_cases k <;>
    simp only [curveDelta_monomialToTPB_col, curveMonomialCoeff_monomialToTPB_col,
      curveMonomialCoeff_monomialToTPB_row, coordProj_apply, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Fin.isValue] <;> norm_num [wLem1B]

private lemma haveCoincidence_lem1 :
    HaveCoincidence (monomialToTPB wLem1A) (monomialToTPB wLem1B) := by
  rw [haveCoincidence_iff]
  refine ⟨1, 1, monomialToTPB wLem1Shared, ?_, ?_⟩
  · intro x hx
    rw [mem_tpbLocus_iff] at hx ⊢
    rcases hx with ⟨u, ⟨hu0, hu1⟩, v, ⟨hv0, hv1⟩, rfl⟩
    refine ⟨u ^ 2 * (1 + v) / 2, ⟨by positivity, by nlinarith⟩,
      (u + v) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [evalTPB_lem1Shared, evalTPB_lem1A]; ring_nf
  · intro x hx
    rw [mem_tpbLocus_iff] at hx ⊢
    rcases hx with ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨(s + t) / 2, ⟨by linarith, by linarith⟩,
      s ^ 2 * (1 + t) / 2, ⟨by positivity, by nlinarith⟩, ?_⟩
    rw [evalTPB_lem1Shared, evalTPB_lem1B]; ring_nf

/-- Combined counterexample to Lemma 1, Proposition 1(i) (`→`), and Theorem 1 (`→`): irreducible
degree-`(2, 1)` surfaces with distinct control polygons and nonzero `tpbRho` have coincidence via
`S(u, v) = (2u, 2v, 0)`, yet `{0, tpbRho p₁, tpbRho p₂}` is non-collinear and neither affine nor
dihedral affine reparameterization exists. -/
theorem lem1_prop1_thm1_counterexample :
    ∃ p₁ p₂ : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 3),
      IsIrreducibleTPB p₁ ∧ IsIrreducibleTPB p₂ ∧ ¬ GridEqUpToSymm p₁ p₂ ∧
        tpbRho p₁ ≠ 0 ∧ tpbRho p₂ ≠ 0 ∧ HaveCoincidence p₁ p₂ ∧
        ¬ Collinear ℝ ({0, tpbRho p₁, tpbRho p₂} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        ¬ HasAffineReparam p₁ p₂ ∧ ¬ HasDihedralAffineReparam p₁ p₂ := by
  let p₁ := monomialToTPB wLem1A
  let p₂ := monomialToTPB wLem1B
  have hnotcol : ¬ Collinear ℝ ({0, tpbRho p₁, tpbRho p₂} :
      Set (EuclideanSpace ℝ (Fin 3))) := by
    refine not_collinear_zero_pair (a := 0) (b := 1) ?_
    simp only [p₁, p₂, tpbRho_monomialToTPB]
    norm_num [wLem1A, wLem1B]
  have hnotdi : ¬ HasDihedralAffineReparam p₁ p₂ :=
    fun h ↦ hnotcol (collinear_tpbRho_of_hasDihedralAffineReparam h)
  have hnotaf : ¬ HasAffineReparam p₁ p₂ := fun h ↦ by
    apply hnotdi; rw [hasDihedralAffineReparam_iff]; exact Or.inl h
  have hnotgrid : ¬ GridEqUpToSymm p₁ p₂ :=
    fun h ↦ hnotdi (hasDihedralAffineReparam_of_gridEqUpToSymm h)
  refine ⟨p₁, p₂, isIrreducibleTPB_lem1A, isIrreducibleTPB_lem1B, hnotgrid, ?_, ?_,
    haveCoincidence_lem1, hnotcol, hnotaf, hnotdi⟩
  · simp only [p₁, tpbRho_monomialToTPB]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    norm_num [wLem1A] at h0
  · simp only [p₂, tpbRho_monomialToTPB]
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    norm_num [wLem1B] at h1

/-- Universal refutation of Lemma 1(i) (`Collinear ℝ {0, tpbRho p₁, tpbRho p₂}`). -/
theorem not_lem1_collinear_tpbRho :
    ¬ (∀ (n m : ℕ) (p₁ p₂ : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)),
      1 ≤ n → 1 ≤ m → IsIrreducibleTPB p₁ → IsIrreducibleTPB p₂ →
      ¬ GridEqUpToSymm p₁ p₂ → tpbRho p₁ ≠ 0 → tpbRho p₂ ≠ 0 →
      HaveCoincidence p₁ p₂ →
      Collinear ℝ ({0, tpbRho p₁, tpbRho p₂} : Set (EuclideanSpace ℝ (Fin 3)))) := by
  intro h
  rcases lem1_prop1_thm1_counterexample with ⟨p₁, p₂, hi1, hi2, hng, hρ1, hρ2, hco, hnc, _⟩
  exact hnc (h 2 1 p₁ p₂ (by decide) (le_refl 1) hi1 hi2 hng hρ1 hρ2 hco)

/-- Universal refutation of Proposition 1(i) (`→`, both `HasAffineReparam` and
`HasDihedralAffineReparam`). -/
theorem not_prop1_i_fwd :
    ¬ (∀ (n m : ℕ) (p₁ p₂ : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)),
      1 ≤ n → 1 ≤ m → IsIrreducibleTPB p₁ → IsIrreducibleTPB p₂ →
      ¬ GridEqUpToSymm p₁ p₂ → tpbRho p₁ ≠ 0 → tpbRho p₂ ≠ 0 →
      HaveCoincidence p₁ p₂ → HasDihedralAffineReparam p₁ p₂) := by
  intro h
  rcases lem1_prop1_thm1_counterexample with ⟨p₁, p₂, hi1, hi2, hng, hρ1, hρ2, hco, _, _, hndi⟩
  exact hndi (h 2 1 p₁ p₂ (by decide) (le_refl 1) hi1 hi2 hng hρ1 hρ2 hco)

/-- Universal refutation of Theorem 1 (`→`): `HaveCoincidence` does not imply consistency of
`(k10)` with `GridEqUpToSymm` matching `p₂` and `reparamTPBAffine p₁ a b c d`. -/
theorem not_thm1_fwd :
    ¬ (∀ (n m : ℕ) (p₁ p₂ : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)),
      1 ≤ n → 1 ≤ m → IsIrreducibleTPB p₁ → IsIrreducibleTPB p₂ →
      ¬ GridEqUpToSymm p₁ p₂ → tpbRho p₁ ≠ 0 → tpbRho p₂ ≠ 0 →
      HaveCoincidence p₁ p₂ →
      ∃ κ a b c d : ℝ, SameDegSysK10 p₁ p₂ κ a b c d ∧
        GridEqUpToSymm p₂ (reparamTPBAffine p₁ a b c d)) := by
  intro h
  rcases lem1_prop1_thm1_counterexample with ⟨p₁, p₂, hi1, hi2, hng, hρ1, hρ2, hco, _, _, hndi⟩
  rcases h 2 1 p₁ p₂ (by decide) (le_refl 1) hi1 hi2 hng hρ1 hρ2 hco with
    ⟨_, a, b, c, d, _, hgrid⟩
  rw [gridEqUpToSymm_iff, gridEqUpToFlips_iff] at hgrid
  rcases hgrid with ⟨⟨k, hk4⟩, hk⟩ | ⟨heq, _⟩
  · apply hndi
    rw [hasDihedralAffineReparam_iff]; refine Or.inl ?_
    rw [hasAffineReparam_iff]
    interval_cases k
    · exact ⟨a, b, c, d, fun s t ↦ by
        rw [← hk, show (⟨0, hk4⟩ : Fin 4) = 0 from rfl, evalTPB_gridFlip]; dsimp only
        rw [evalTPB_reparamTPBAffine]⟩
    · exact ⟨b, a, c, d, fun s t ↦ by
        rw [← hk, show (⟨1, hk4⟩ : Fin 4) = 1 from rfl, evalTPB_gridFlip]; dsimp only
        rw [evalTPB_reparamTPBAffine]; congr 1; ring⟩
    · exact ⟨a, b, d, c, fun s t ↦ by
        rw [← hk, show (⟨2, hk4⟩ : Fin 4) = 2 from rfl, evalTPB_gridFlip]; dsimp only
        rw [evalTPB_reparamTPBAffine]; congr 1; ring⟩
    · exact ⟨b, a, d, c, fun s t ↦ by
        rw [← hk, show (⟨3, hk4⟩ : Fin 4) = 3 from rfl, evalTPB_gridFlip]; dsimp only
        rw [evalTPB_reparamTPBAffine]; congr 1 <;> ring⟩
  · omega

private def wTrans22 : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 1, 0 => pt3 1 0 0
  | 0, 1 => pt3 0 1 0
  | 2, 0 => pt3 0 0 1
  | 0, 2 => pt3 0 0 2
  | 2, 2 => pt3 0 0 1
  | _, _ => 0

private lemma evalTPB_trans22 (u v : ℝ) :
    evalTPB (monomialToTPB wTrans22) u v =
      pt3 u v (u ^ 2 + 2 * v ^ 2 + u ^ 2 * v ^ 2) := by
  rw [evalTPB_monomialToTPB]
  ext k; fin_cases k <;> simp [Fin.sum_univ_three, wTrans22]; ring

private lemma isIrreducibleTPB_trans22 : IsIrreducibleTPB (monomialToTPB wTrans22) := by
  refine isIrreducibleTPB_deg2_deg2_coord1 wTrans22 2 0 2 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro k <;>
    fin_cases k <;> simp only [curveDelta_monomialToTPB_col, curveMonomialCoeff_monomialToTPB_col,
      curveDelta_monomialToTPB_row, curveMonomialCoeff_monomialToTPB_row, coordProj_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue] <;> norm_num [wTrans22]

/-- Literal `AreCoincident` counterexample to Proposition 1(i) (`→`) via `gridTranspose` on degree
`(2, 2)`: `p₁` and `p₂ = gridTranspose p₁` are irreducible with `AreCoincident p₁ p₂` and
`¬ GridEqUpToFlips p₁ p₂`, yet `¬ HasAffineReparam p₁ p₂`. -/
theorem prop1_i_areCoincident_gridTranspose_counterexample :
    ∃ p₁ p₂ : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3),
      IsIrreducibleTPB p₁ ∧ IsIrreducibleTPB p₂ ∧ ¬ GridEqUpToFlips p₁ p₂ ∧
        tpbRho p₁ ≠ 0 ∧ tpbRho p₂ ≠ 0 ∧ AreCoincident p₁ p₂ ∧ ¬ HasAffineReparam p₁ p₂ := by
  let p₁ := monomialToTPB wTrans22
  have hp1 : IsIrreducibleTPB p₁ := isIrreducibleTPB_trans22
  have hp2 : IsIrreducibleTPB (gridTranspose p₁) := by
    rw [isIrreducibleTPB_iff] at hp1 ⊢
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · simpa only [gridTranspose_apply] using hp1.2 j
    · simpa only [gridTranspose_apply] using hp1.1 i
  have hnotaff : ¬ HasAffineReparam p₁ (gridTranspose p₁) := by
    rw [hasAffineReparam_iff]
    rintro ⟨a, b, c, d, heq⟩
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (heq 0 0)
    have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (heq 0 1)
    simp only [p₁, evalTPB_gridTranspose, evalTPB_trans22] at h00 h01
    norm_num at h00 h01
    linarith
  refine ⟨p₁, gridTranspose p₁, hp1, hp2,
    not_gridEqUpToFlips_of_not_hasAffineReparam hnotaff, ?_, ?_, ?_, hnotaff⟩
  · simp only [p₁, tpbRho_monomialToTPB]
    intro h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    norm_num [wTrans22] at h2
  · simp only [p₁, tpbRho_gridTranspose, tpbRho_monomialToTPB]
    intro h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    norm_num [wTrans22] at h2
  · rw [areCoincident_iff, tpbLocus_gridTranspose]

/-- Universal refutation of literal Proposition 1(i) (`→`) even under `AreCoincident`. -/
theorem not_prop1_i_fwd_areCoincident :
    ¬ (∀ (n m : ℕ) (p₁ p₂ : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)),
      1 ≤ n → 1 ≤ m → IsIrreducibleTPB p₁ → IsIrreducibleTPB p₂ →
      ¬ GridEqUpToFlips p₁ p₂ → tpbRho p₁ ≠ 0 → tpbRho p₂ ≠ 0 →
      AreCoincident p₁ p₂ → HasAffineReparam p₁ p₂) := by
  intro h
  rcases prop1_i_areCoincident_gridTranspose_counterexample with
    ⟨p₁, p₂, hi1, hi2, hng, hρ1, hρ2, har, hna⟩
  exact hna (h 2 2 p₁ p₂ (by decide) (by decide) hi1 hi2 hng hρ1 hρ2 har)

end Lemma1Prop1Thm1

section Lemma3AndNonVacuity

private def wLem3A : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 1, 0 => pt3 1 0 0
  | 0, 1 => pt3 0 1 0
  | 2, 0 => pt3 0 0 1
  | 0, 2 => pt3 0 0 1
  | 2, 2 => pt3 0 0 1
  | _, _ => 0

private noncomputable def wLem3B : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0, 0 => pt3 1 (1 / 2) (3 / 2)
  | 1, 0 => pt3 2 0 5
  | 2, 0 => pt3 0 0 5
  | 0, 1 => pt3 0 1 2
  | 1, 1 => pt3 0 0 4
  | 2, 1 => pt3 0 0 4
  | 0, 2 => pt3 0 0 2
  | 1, 2 => pt3 0 0 4
  | 2, 2 => pt3 0 0 4

private lemma reparam_lem3_eq :
    reparamTPBAffine (monomialToTPB wLem3A) 1 3 (1 / 2) (3 / 2) = monomialToTPB wLem3B := by
  refine (evalTPB_eqOn_univ_iff _ _).mp fun s t ↦ ?_
  rw [evalTPB_reparamTPBAffine, evalTPB_monomialToTPB, evalTPB_monomialToTPB]
  ext k; fin_cases k <;> simp [Fin.sum_univ_three, wLem3A, wLem3B] <;> ring

private lemma isIrreducibleTPB_lem3A : IsIrreducibleTPB (monomialToTPB wLem3A) := by
  refine isIrreducibleTPB_deg2_deg2_coord1 wLem3A 2 0 2 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro k <;>
    fin_cases k <;> simp only [curveDelta_monomialToTPB_col, curveMonomialCoeff_monomialToTPB_col,
      curveDelta_monomialToTPB_row, curveMonomialCoeff_monomialToTPB_row, coordProj_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue] <;> norm_num [wLem3A]

private lemma isIrreducibleTPB_lem3B :
    IsIrreducibleTPB (reparamTPBAffine (monomialToTPB wLem3A) 1 3 (1 / 2) (3 / 2)) := by
  rw [reparam_lem3_eq]
  refine isIrreducibleTPB_deg2_deg2_coord1 wLem3B 2 0 2 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro k <;>
    fin_cases k <;> simp only [curveDelta_monomialToTPB_col, curveMonomialCoeff_monomialToTPB_col,
      curveDelta_monomialToTPB_row, curveMonomialCoeff_monomialToTPB_row, coordProj_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue] <;> norm_num [wLem3B]

/-- Counterexample to Lemma 3 (`lem3`): `S₁(u, v) = (u, v, u^2*v^2 + u^2 + v^2)` and
`p₂ = reparamTPBAffine p₁ 1 3 (1/2) (3/2)` are irreducible of degree `(2, 2)` with
`¬ GridEqUpToSymm p₁ p₂`, `tpbRho p₁ ≠ 0`, `tpbRho p₂ ≠ 0`, and `HaveCoincidence p₁ p₂`, yet
`(4, 1/t, 3/t, t/2, 3*t/2)` solves both `SameDegSysK2` and `SameDegSysK10` for every `t ≠ 0`,
producing infinite solution sets. -/
theorem lem3_infinite_solutions :
    ∃ p₁ p₂ : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3),
      IsIrreducibleTPB p₁ ∧ IsIrreducibleTPB p₂ ∧ ¬ GridEqUpToSymm p₁ p₂ ∧
        tpbRho p₁ ≠ 0 ∧ tpbRho p₂ ≠ 0 ∧ HaveCoincidence p₁ p₂ ∧
        (∀ t : ℝ, t ≠ 0 →
          SameDegSysK2 p₁ p₂ 4 (1 / t) (3 / t) (t / 2) (3 * t / 2) ∧
          SameDegSysK10 p₁ p₂ 4 (1 / t) (3 / t) (t / 2) (3 * t / 2)) ∧
        { q : ℝ × ℝ × ℝ × ℝ × ℝ |
            SameDegSysK2 p₁ p₂ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 }.Infinite ∧
        { q : ℝ × ℝ × ℝ × ℝ × ℝ |
            SameDegSysK10 p₁ p₂ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 }.Infinite := by
  let p₁ := monomialToTPB wLem3A
  let p₂ := reparamTPBAffine p₁ 1 3 (1 / 2) (3 / 2)
  have hρ₁ : tpbRho p₁ = pt3 0 0 1 := by simp only [p₁, tpbRho_monomialToTPB]; rfl
  have h10₁ : tpbRho10 p₁ = 0 := by
    rw [show p₁ = monomialToTPB wLem3A from rfl,
      tpbRho10_monomialToTPB (n := 2) (m := 2) (by decide)]
    ext k; fin_cases k <;> norm_num [wLem3A]
  have h01₁ : tpbRho01 p₁ = 0 := by
    rw [show p₁ = monomialToTPB wLem3A from rfl,
      tpbRho01_monomialToTPB (n := 2) (m := 2) (by decide)]
    ext k; fin_cases k <;> norm_num [wLem3A]
  have haff : ∀ s t : ℝ, evalTPB p₂ s t =
      evalTPB p₁ ((1 - s) * 1 + s * 3) ((1 - t) * (1 / 2) + t * (3 / 2)) :=
    fun s t ↦ evalTPB_reparamTPBAffine p₁ 1 3 (1 / 2) (3 / 2) s t
  have hρ₂ : tpbRho p₂ = (4 : ℝ) • tpbRho p₁ := by
    rw [tpbRho_eq_of_affineReparam haff]; norm_num
  have h10₂ : tpbRho10 p₂ = (2 : ℝ) • tpbRho p₁ := by
    rw [tpbRho10_eq_of_affineReparam (by decide) haff, h10₁, add_zero, one_smul]; norm_num
  have h01₂ : tpbRho01 p₂ = (2 : ℝ) • tpbRho p₁ := by
    rw [tpbRho01_eq_of_affineReparam (by decide) haff, h01₁, add_zero, smul_smul]; norm_num
  have hsol : ∀ t : ℝ, t ≠ 0 →
      SameDegSysK2 p₁ p₂ 4 (1 / t) (3 / t) (t / 2) (3 * t / 2) ∧
      SameDegSysK10 p₁ p₂ 4 (1 / t) (3 / t) (t / 2) (3 * t / 2) := fun t ht ↦ by
    have h21 : (2 : ℕ) - 1 = 1 := rfl
    have hk2 : SameDegSysK2 p₁ p₂ 4 (1 / t) (3 / t) (t / 2) (3 * t / 2) := by
      rw [sameDegSysK2_iff]
      refine ⟨hρ₂, ?_, ?_, ?_⟩
      · rw [h10₂, h10₁, add_zero, smul_smul]
        congr 1; rw [h21]; field_simp; ring
      · rw [h01₂, h01₁, add_zero, smul_smul]
        congr 1; rw [h21]; field_simp; ring
      · field_simp; ring
    exact ⟨hk2, (sameDegSysK2_iff_sameDegSysK10 (by decide) (by decide)
      (by norm_num : (4 : ℝ) ≠ 0)).mp hk2⟩
  have hnotgrid : ¬ GridEqUpToSymm p₁ p₂ := by
    intro h
    have hρ := tpbRho_eq_of_gridEqUpToSymm_deg2 h
    rw [hρ₂, hρ₁] at hρ
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hρ
    norm_num at h2
  let φ : ℝ → ℝ × ℝ × ℝ × ℝ × ℝ := fun t ↦ (4, 1 / t, 3 / t, t / 2, 3 * t / 2)
  have him : (φ '' Set.Ioi (0 : ℝ)).Infinite :=
    (Set.Ioi_infinite 0).image fun t₁ _ t₂ _ heq ↦ by
      have h4 := congrArg (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2.1) heq
      dsimp only [φ] at h4; linarith
  refine ⟨p₁, p₂, isIrreducibleTPB_lem3A, isIrreducibleTPB_lem3B, hnotgrid, ?_, ?_,
    haveCoincidence_of_hasAffineReparam
      ((hasAffineReparam_iff p₁ p₂).mpr ⟨1, 3, 1 / 2, 3 / 2, haff⟩),
    hsol, him.mono ?_, him.mono ?_⟩
  · rw [hρ₁]
    intro h; have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h; norm_num at h2
  · rw [hρ₂, hρ₁]
    intro h; have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h; norm_num at h2
  · rintro _ ⟨t, ht, rfl⟩; exact (hsol t (ne_of_gt ht)).1
  · rintro _ ⟨t, ht, rfl⟩; exact (hsol t (ne_of_gt ht)).2

/-- Universal refutation of Lemma 3 (`(k2)` uniqueness) under all standing hypotheses. -/
theorem not_lem3_unique_k2 :
    ¬ (∀ (n m : ℕ) (p₁ p₂ : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)),
      1 ≤ n → 1 ≤ m → IsIrreducibleTPB p₁ → IsIrreducibleTPB p₂ →
      ¬ GridEqUpToSymm p₁ p₂ → tpbRho p₁ ≠ 0 → tpbRho p₂ ≠ 0 → HaveCoincidence p₁ p₂ →
      ∀ κ₁ a₁ b₁ c₁ d₁ κ₂ a₂ b₂ c₂ d₂ : ℝ,
        SameDegSysK2 p₁ p₂ κ₁ a₁ b₁ c₁ d₁ → SameDegSysK2 p₁ p₂ κ₂ a₂ b₂ c₂ d₂ →
        κ₁ = κ₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂) := by
  intro h
  rcases lem3_infinite_solutions with ⟨p₁, p₂, hi1, hi2, hng, hρ1, hρ2, hco, hsol, _⟩
  have huniq := h 2 2 p₁ p₂ (by decide) (by decide) hi1 hi2 hng hρ1 hρ2 hco
    4 1 3 (1 / 2) (3 / 2) 4 (1 / 2) (3 / 2) 1 3
    (by simpa using (hsol 1 one_ne_zero).1) (by simpa using (hsol 2 two_ne_zero).1)
  norm_num at huniq

/-- Universal refutation of Lemma 3 (`(k10)` uniqueness) under all standing hypotheses. -/
theorem not_lem3_unique_k10 :
    ¬ (∀ (n m : ℕ) (p₁ p₂ : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)),
      1 ≤ n → 1 ≤ m → IsIrreducibleTPB p₁ → IsIrreducibleTPB p₂ →
      ¬ GridEqUpToSymm p₁ p₂ → tpbRho p₁ ≠ 0 → tpbRho p₂ ≠ 0 → HaveCoincidence p₁ p₂ →
      ∀ κ₁ a₁ b₁ c₁ d₁ κ₂ a₂ b₂ c₂ d₂ : ℝ,
        SameDegSysK10 p₁ p₂ κ₁ a₁ b₁ c₁ d₁ → SameDegSysK10 p₁ p₂ κ₂ a₂ b₂ c₂ d₂ →
        κ₁ = κ₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂) := by
  intro h
  rcases lem3_infinite_solutions with ⟨p₁, p₂, hi1, hi2, hng, hρ1, hρ2, hco, hsol, _⟩
  have huniq := h 2 2 p₁ p₂ (by decide) (by decide) hi1 hi2 hng hρ1 hρ2 hco
    4 1 3 (1 / 2) (3 / 2) 4 (1 / 2) (3 / 2) 1 3
    (by simpa using (hsol 1 one_ne_zero).2) (by simpa using (hsol 2 two_ne_zero).2)
  norm_num at huniq

private def wNV1 : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 1, 0 => pt3 1 0 0
  | 0, 1 => pt3 0 1 0
  | 2, 1 => pt3 1 0 0
  | 1, 2 => pt3 0 1 0
  | 2, 0 => pt3 0 0 1
  | 0, 2 => pt3 0 0 1
  | 2, 2 => pt3 0 0 1
  | _, _ => 0

private noncomputable def wNV2 : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0, 0 => pt3 0 (1 / 3) (1 / 9)
  | 0, 1 => pt3 0 (2 / 3) (4 / 9)
  | 0, 2 => pt3 0 0 (4 / 9)
  | 1, 0 => pt3 (1 / 2) (1 / 18) 0
  | 1, 1 => pt3 0 (2 / 9) 0
  | 1, 2 => pt3 0 (2 / 9) 0
  | 2, 0 => pt3 (1 / 12) 0 (5 / 18)
  | 2, 1 => pt3 (1 / 6) 0 (1 / 9)
  | 2, 2 => pt3 0 0 (1 / 9)

private lemma reparam_nv_eq :
    reparamTPBAffine (monomialToTPB wNV1) 0 (1 / 2) (1 / 3) 1 = monomialToTPB wNV2 := by
  refine (evalTPB_eqOn_univ_iff _ _).mp fun s t ↦ ?_
  rw [evalTPB_reparamTPBAffine, evalTPB_monomialToTPB, evalTPB_monomialToTPB]
  ext k; fin_cases k <;> simp [Fin.sum_univ_three, wNV1, wNV2] <;> ring

private lemma isIrreducibleTPB_nv1 : IsIrreducibleTPB (monomialToTPB wNV1) := by
  refine isIrreducibleTPB_deg2_deg2_top_pair wNV1 2 0 2 1 ?_ ?_ <;> intro k <;> fin_cases k <;>
    simp only [curveMonomialCoeff_monomialToTPB_col, curveMonomialCoeff_monomialToTPB_row,
      coordProj_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue] <;> norm_num [wNV1]

private lemma isIrreducibleTPB_nv2 :
    IsIrreducibleTPB (reparamTPBAffine (monomialToTPB wNV1) 0 (1 / 2) (1 / 3) 1) := by
  rw [reparam_nv_eq]
  refine isIrreducibleTPB_deg2_deg2_top_pair wNV2 2 1 2 1 ?_ ?_ <;> intro k <;> fin_cases k <;>
    simp only [curveMonomialCoeff_monomialToTPB_col, curveMonomialCoeff_monomialToTPB_row,
      coordProj_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue] <;> norm_num [wNV2]

/-- Non-vacuity of the full standing and repaired hypotheses for Section 2.1: genuine non-planar
degree-`(2, 2)` irreducible surfaces `p₁`, `p₂` satisfying `¬ GridEqUpToSymm p₁ p₂`,
`tpbRho p₁ ≠ 0`, `tpbRho p₂ ≠ 0`, Remark 5 linear independence for both `{ρ, ρ^{1,0}}` and
`{ρ, ρ^{0,1}}`, `HasAffineReparam p₁ p₂`, `HaveCoincidence p₁ p₂`, `HaveCoincidentPart p₁ p₂`, and
a unique solution to `SameDegSysK2`. -/
theorem sameDeg_standing_hypotheses_nonvacuous :
    ∃ p₁ p₂ : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3),
      IsIrreducibleTPB p₁ ∧ IsIrreducibleTPB p₂ ∧ ¬ GridEqUpToSymm p₁ p₂ ∧
        tpbRho p₁ ≠ 0 ∧ tpbRho p₂ ≠ 0 ∧
        LinearIndependent ℝ ![tpbRho p₁, tpbRho10 p₁] ∧
        LinearIndependent ℝ ![tpbRho p₁, tpbRho01 p₁] ∧
        HaveCoincidence p₁ p₂ ∧ HaveCoincidentPart p₁ p₂ ∧ HasAffineReparam p₁ p₂ ∧
        ∃! q : ℝ × ℝ × ℝ × ℝ × ℝ,
          SameDegSysK2 p₁ p₂ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  let p₁ := monomialToTPB wNV1
  let p₂ := reparamTPBAffine p₁ 0 (1 / 2) (1 / 3) 1
  have hρ₁ : tpbRho p₁ = pt3 0 0 1 := by simp only [p₁, tpbRho_monomialToTPB]; rfl
  have h10₁ : tpbRho10 p₁ = pt3 0 (1 / 2) 0 := by
    rw [show p₁ = monomialToTPB wNV1 from rfl, tpbRho10_monomialToTPB (n := 2) (m := 2) (by decide)]
    ext k; fin_cases k <;> norm_num [wNV1]
  have h01₁ : tpbRho01 p₁ = pt3 (1 / 2) 0 0 := by
    rw [show p₁ = monomialToTPB wNV1 from rfl, tpbRho01_monomialToTPB (n := 2) (m := 2) (by decide)]
    ext k; fin_cases k <;> norm_num [wNV1]
  have hli10 : LinearIndependent ℝ ![tpbRho p₁, tpbRho10 p₁] :=
    linearIndependent_pair_of_det (a := 2) (b := 1) (by rw [hρ₁, h10₁]; norm_num)
  have hli01 : LinearIndependent ℝ ![tpbRho p₁, tpbRho01 p₁] :=
    linearIndependent_pair_of_det (a := 2) (b := 0) (by rw [hρ₁, h01₁]; norm_num)
  have haff : HasAffineReparam p₁ p₂ := (hasAffineReparam_iff p₁ p₂).mpr
    ⟨0, 1 / 2, 1 / 3, 1, fun s t ↦ evalTPB_reparamTPBAffine p₁ 0 (1 / 2) (1 / 3) 1 s t⟩
  have hρ₂ : tpbRho p₂ = pt3 0 0 (1 / 9) := by
    rw [show p₂ = monomialToTPB wNV2 from reparam_nv_eq, tpbRho_monomialToTPB]; rfl
  have hnotgrid : ¬ GridEqUpToSymm p₁ p₂ := by
    intro h
    have hρ := tpbRho_eq_of_gridEqUpToSymm_deg2 h
    rw [hρ₁, hρ₂] at hρ
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hρ
    norm_num at h2
  have hpart : HaveCoincidentPart p₁ p₂ := by
    have h00 : evalTPB p₁ 0 (1 / 3) = evalTPB p₂ 0 0 := by
      rw [show p₂ = reparamTPBAffine p₁ 0 (1 / 2) (1 / 3) 1 from rfl, evalTPB_reparamTPBAffine]
      ring_nf
    refine (haveCoincidentPart_iff p₁ p₂).mpr ⟨haveCoincidence_of_hasAffineReparam haff,
      evalTPB p₁ 0 (1 / 3), evalTPB_mem_tpbLocus p₁ (by norm_num) (by norm_num), ?_⟩
    rw [h00]; exact evalTPB_mem_tpbLocus p₂ (by norm_num) (by norm_num)
  have hρ₁ne : tpbRho p₁ ≠ 0 := by
    rw [hρ₁]
    intro h; have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h; norm_num at h2
  have hρ₂ne : tpbRho p₂ ≠ 0 := by
    rw [hρ₂]
    intro h; have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h; norm_num at h2
  refine ⟨p₁, p₂, isIrreducibleTPB_nv1, isIrreducibleTPB_nv2, hnotgrid, hρ₁ne, hρ₂ne,
    hli10, hli01, haveCoincidence_of_hasAffineReparam haff, hpart, haff, ?_⟩
  refine ⟨((1 / 2 - 0) ^ 2 * (1 - 1 / 3) ^ 2, 0, 1 / 2, 1 / 3, 1),
    sameDegSysK2_of_affineReparam (by decide) (by decide)
      (fun s t ↦ evalTPB_reparamTPBAffine p₁ 0 (1 / 2) (1 / 3) 1 s t), ?_⟩
  rintro ⟨κ, a, b, c, d⟩ hq
  rcases sameDegSysK2_unique (by decide) (by decide) hρ₁ne hρ₂ne hli10 hli01 hq
      (sameDegSysK2_of_affineReparam (by decide) (by decide)
        (fun s t ↦ evalTPB_reparamTPBAffine p₁ 0 (1 / 2) (1 / 3) 1 s t))
    with ⟨hκ, ha, hb, hc, hd⟩
  dsimp only at hκ ha hb hc hd
  simp only [Prod.mk.injEq]
  exact ⟨hκ, ha, hb, hc, hd⟩

end Lemma3AndNonVacuity

end Papers.arxiv_2310_18337
