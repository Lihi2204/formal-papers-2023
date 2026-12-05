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
public import Papers.arxiv_2310_18337.BilinearAlg

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Examples 1, 2, and 3 (Section 3 / Tables 1 and 2)

Formalizes Examples 1, 2, and 3 from Section 3 (`\label{sec:2}`, lines 721–899) of Krassimira
Vlachkova, *Testing tensor product Bézier surfaces for coincidence: A comprehensive solution*
(`arXiv:2310.18337v1`), over `EuclideanSpace ℝ (Fin 3)` under standard Lean axioms:

- **Example 1 (`ex1S1`, `ex1S2`)**: degree-`(4, 2)` irreducible surfaces from Table 1, affine
  reparameterization `(a, b, c, d) = (1/6, 3/4, 0, 1/2)`, uniqueness of `(k10)` via Remark 5
  linear independence, `sameDegAlgSharedPatch`, coincidence, and `tpbLocus ex1S2 ⊆ tpbLocus ex1S1`.
- **Example 2 (`ex1S1`, `ex1S3`)**: degree-`(4, 2)` irreducible surfaces from Table 1, affine
  reparameterization `(a, b, c, d) = (1/6, 3/4, -1/5, 1/2)`, uniqueness of `(k10)`,
  `sameDegAlgSharedPatch = ex1S2`, coincidence, and
  `tpbLocus ex1S2 ⊆ tpbLocus ex1S1 ∩ tpbLocus ex1S3`.
- **Example 3 (`ex3S1`, `ex3S2_raw`, `ex3S2`)**: degree-`(2, 3)` and degree-`(5, 5)` irreducible
  surfaces from Table 2, rank-3 `bilinearVecMatrix`, `QuadNonCollinear`, uniqueness of `(k6)` via
  repaired Lemma 4, `gridFlip 1` orientation relative to the printed quadrilateral order, and
  `tpbLocus ex3S2 ⊆ tpbLocus ex3S1`.

## Formalization Notes

- Example 1 (line 727): prints `(a*, b*, c*, d*) = (0, 1/2, 1/6, 3/4)`, swapping the `(u, v)`
  parameter intervals `(1/6, 3/4, 0, 1/2)`.
- Example 2 (line 805): prints `(-1/5, 1/2, 1/6, 3/4)` swapping `(u, v)`, and references Fig. 1b
  for $S_1$ (actually Fig. 1a) and Fig. 1b for the coincident part (actually Fig. 2b).
- Example 3 (line 810 & Table 2 line 875): prints `S_3` for `S_2`, orders `(A, B, C, D)` as
  `(0, 1/2, 1/2, 0, 1, 1/2, 1/2, 1)` matching `gridFlip 1 ex3S2` (whereas `ex3S2` itself uses
  `(1/2, 0, 0, 1/2, 1/2, 1, 1, 1/2)`), and prints $p_{3,5} = (2703/320, 97/64, -7/40)$ in Table 2
  instead of `(703/320, 97/64, -7/40)` (`ex3S2_raw ≠ ex3S2`).
-/

public section

namespace Papers.arxiv_2310_18337

open Finset

section Helpers

private def coordProjEx (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ where
  toFun v := v k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma coordProjEx_apply (k : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    coordProjEx k v = v k := rfl

private lemma ne_zero_of_coord_nz {v : EuclideanSpace ℝ (Fin 3)} {i : Fin 3} (h : v i ≠ 0) :
    v ≠ 0 := by
  intro hv; apply h; rw [hv]; rfl

private lemma linearIndependent_pair_of_det {u v : EuclideanSpace ℝ (Fin 3)} (a b : Fin 3)
    (hdet : u a * v b ≠ u b * v a) : LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have ha := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w a) hc
  have hb := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w b) hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at ha hb
  have hd : u a * v b - u b * v a ≠ 0 := sub_ne_zero.mpr hdet
  have hc0 : c 0 = 0 :=
    (mul_eq_zero.mp (show (u a * v b - u b * v a) * c 0 = 0 by
      linear_combination v b * ha - v a * hb)).resolve_left hd
  have hc1 : c 1 = 0 :=
    (mul_eq_zero.mp (show (u a * v b - u b * v a) * c 1 = 0 by
      linear_combination u a * hb - u b * ha)).resolve_left hd
  intro i; fin_cases i <;> assumption

private lemma curveDelta_coord {n : ℕ} (c : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (idx : Fin 3) :
    curveDelta c idx =
      ∑ i : Fin (n + 1), ((-1 : ℝ) ^ (n - i.1) * (n.choose i.1 : ℝ)) * c i idx := by
  change coordProjEx idx (curveDelta c) = _
  rw [curveDelta_def]; simp only [map_sum, map_smul, smul_eq_mul, coordProjEx_apply]

private lemma curveDelta1_coord {n : ℕ} (c : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (idx : Fin 3) :
    curveDelta1 c idx = ∑ i : Fin (n + 1),
      ((-1 : ℝ) ^ (n - i.1) * (n.choose i.1 : ℝ) * ((i.1 : ℝ) - n)) * c i idx := by
  change coordProjEx idx (curveDelta1 c) = _
  rw [curveDelta1_def]; simp only [map_sum, map_smul, smul_eq_mul, coordProjEx_apply]

private lemma curveMonomialCoeff_coord {n : ℕ} (c : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (k : Fin (n + 1)) (idx : Fin 3) :
    curveMonomialCoeff c k idx = (n.choose k.1 : ℝ) * ∑ i : Fin (n + 1),
      (if i.1 ≤ k.1 then (-1 : ℝ) ^ (k.1 - i.1) * (k.1.choose i.1 : ℝ) else 0) * c i idx := by
  change coordProjEx idx (curveMonomialCoeff c k) = _
  rw [curveMonomialCoeff_apply]
  simp only [map_sum, map_smul, smul_eq_mul, coordProjEx_apply]

private lemma tpbRho_coord {n m : ℕ}
    (p : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) (idx : Fin 3) :
    tpbRho p idx = ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      ((-1 : ℝ) ^ ((n - i.1) + (m - j.1)) * (n.choose i.1 : ℝ) * (m.choose j.1 : ℝ)) *
        p i j idx := by
  change coordProjEx idx (tpbRho p) = _
  rw [tpbRho_def]; simp only [map_sum, map_smul, smul_eq_mul, coordProjEx_apply]

private lemma tpbRho10_coord {n m : ℕ}
    (p : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) (idx : Fin 3) :
    tpbRho10 p idx = (1 / (n : ℝ)) * ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      ((-1 : ℝ) ^ ((n - i.1) + (m - j.1)) * (n.choose i.1 : ℝ) *
        (m.choose j.1 : ℝ) * ((i.1 : ℝ) - n)) * p i j idx := by
  change coordProjEx idx (tpbRho10 p) = _
  rw [tpbRho10_def]; simp only [map_sum, map_smul, smul_eq_mul, coordProjEx_apply]

private lemma tpbRho01_coord {n m : ℕ}
    (p : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) (idx : Fin 3) :
    tpbRho01 p idx = (1 / (m : ℝ)) * ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      ((-1 : ℝ) ^ ((n - i.1) + (m - j.1)) * (n.choose i.1 : ℝ) *
        (m.choose j.1 : ℝ) * ((j.1 : ℝ) - m)) * p i j idx := by
  change coordProjEx idx (tpbRho01 p) = _
  rw [tpbRho01_def]; simp only [map_sum, map_smul, smul_eq_mul, coordProjEx_apply]

private lemma curveDelta_deg2_coord (c : Fin 3 → EuclideanSpace ℝ (Fin 3)) (idx : Fin 3) :
    curveDelta c idx = c 0 idx - 2 * c 1 idx + c 2 idx := by
  rw [curveDelta_coord]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ]; norm_num; ring

private lemma curveDelta1_deg2_coord (c : Fin 3 → EuclideanSpace ℝ (Fin 3)) (idx : Fin 3) :
    curveDelta1 c idx = -2 * c 0 idx + 2 * c 1 idx := by
  rw [curveDelta1_coord]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ]; norm_num

private lemma curveDelta_deg3_coord (c : Fin 4 → EuclideanSpace ℝ (Fin 3)) (idx : Fin 3) :
    curveDelta c idx = -c 0 idx + 3 * c 1 idx - 3 * c 2 idx + c 3 idx := by
  rw [curveDelta_coord]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ]; norm_num; ring

private lemma curveMonomialCoeff_deg3_one_coord (c : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (idx : Fin 3) : curveMonomialCoeff c 1 idx = -3 * c 0 idx + 3 * c 1 idx := by
  rw [curveMonomialCoeff_coord]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.choose_zero_right]; norm_num; ring

private lemma curveDelta_deg4_coord (c : Fin 5 → EuclideanSpace ℝ (Fin 3)) (idx : Fin 3) :
    curveDelta c idx = c 0 idx - 4 * c 1 idx + 6 * c 2 idx - 4 * c 3 idx + c 4 idx := by
  rw [curveDelta_coord]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ]; norm_num; ring

private lemma curveDelta_deg5_coord (c : Fin 6 → EuclideanSpace ℝ (Fin 3)) (idx : Fin 3) :
    curveDelta c idx =
      -c 0 idx + 5 * c 1 idx - 10 * c 2 idx + 10 * c 3 idx - 5 * c 4 idx + c 5 idx := by
  rw [curveDelta_coord]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ]; norm_num; ring

private lemma curveDelta1_deg5_coord (c : Fin 6 → EuclideanSpace ℝ (Fin 3)) (idx : Fin 3) :
    curveDelta1 c idx =
      5 * c 0 idx - 20 * c 1 idx + 30 * c 2 idx - 20 * c 3 idx + 5 * c 4 idx := by
  rw [curveDelta1_coord]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ]; norm_num; ring

private lemma isIrreducibleCurve_of_top_det {n : ℕ} (hn : 1 ≤ n)
    (c : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3)
    (hdet : curveDelta c a * curveDelta1 c b ≠ curveDelta c b * curveDelta1 c a) :
    IsIrreducibleCurve c := by
  refine isIrreducibleCurve_of_top_pair_noncollinear hn c ⟨coordProjEx a, coordProjEx b, ?_⟩
  rw [coordProjEx_apply, coordProjEx_apply, curveMonomialCoeff_last, curveMonomialCoeff_pred hn]
  exact hdet

private lemma isIrreducibleCurve_deg3_of_k1_det {c : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (a b : Fin 3)
    (hdet : curveDelta c a * curveMonomialCoeff c 1 b ≠
      curveDelta c b * curveMonomialCoeff c 1 a) :
    IsIrreducibleCurve c := by
  refine isIrreducibleCurve_of_prime_deg (by decide) c ⟨1, coordProjEx a, coordProjEx b, le_rfl, ?_⟩
  rw [coordProjEx_apply, coordProjEx_apply, curveMonomialCoeff_last]
  exact hdet

private lemma evalTPB_coord_apply {n m : ℕ}
    (p : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) (u v : ℝ) (idx : Fin 3) :
    evalTPB p u v idx = ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      (Bezier.bernsteinEval n i.1 u * Bezier.bernsteinEval m j.1 v) * p i j idx := by
  change coordProjEx idx (evalTPB p u v) = _
  rw [evalTPB_apply]; simp only [map_sum, map_smul, smul_eq_mul, coordProjEx_apply]

private lemma pt3_mem_Icc_comb4 (lo hi α β γ δ s t : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hb : (lo ≤ α ∧ α ≤ hi) ∧ (lo ≤ β ∧ β ≤ hi) ∧ (lo ≤ γ ∧ γ ≤ hi) ∧ (lo ≤ δ ∧ δ ≤ hi)) :
    (1 - s) * (1 - t) * α + (1 - s) * t * δ + s * t * γ + s * (1 - t) * β ∈ Set.Icc lo hi := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  constructor <;> nlinarith [mul_nonneg h1s h1t, mul_nonneg h1s ht.1, mul_nonneg hs.1 ht.1,
    mul_nonneg hs.1 h1t, hb.1.1, hb.1.2, hb.2.1.1, hb.2.1.2, hb.2.2.1.1, hb.2.2.1.2,
    hb.2.2.2.1, hb.2.2.2.2]

end Helpers

section Table1AndExamples1And2

/-- Control points of degree-`(4, 2)` surface `S₁` from Table 1 (Examples 1 and 2). -/
noncomputable def ex1S1 : Fin 5 → Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![ ![pt3 0 0 0, pt3 0 (7 / 10) (-1 / 2), pt3 0 2 (-4 / 5)],
     ![pt3 1 0 1, pt3 1 1 0, pt3 1 1 1],
     ![pt3 2 0 (3 / 4), pt3 2 1 (6 / 5), pt3 2 2 (3 / 4)],
     ![pt3 3 (-1) (3 / 20), pt3 3 1 (2 / 5), pt3 3 2 (1 / 5)],
     ![pt3 4 0 (1 / 5), pt3 4 2 (1 / 4), pt3 4 3 (3 / 4)] ]

/-- Definitional unfolding of `ex1S1`. -/
lemma ex1S1_def : ex1S1 =
    ![ ![pt3 0 0 0, pt3 0 (7 / 10) (-1 / 2), pt3 0 2 (-4 / 5)],
       ![pt3 1 0 1, pt3 1 1 0, pt3 1 1 1],
       ![pt3 2 0 (3 / 4), pt3 2 1 (6 / 5), pt3 2 2 (3 / 4)],
       ![pt3 3 (-1) (3 / 20), pt3 3 1 (2 / 5), pt3 3 2 (1 / 5)],
       ![pt3 4 0 (1 / 5), pt3 4 2 (1 / 4), pt3 4 3 (3 / 4)] ] := by rfl

/-- Control points of degree-`(4, 2)` surface `S₂` from Table 1 (Examples 1 and 2). -/
noncomputable def ex1S2 : Fin 5 → Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![ ![pt3 (2 / 3) (-5 / 324) (6157 / 12960), pt3 (2 / 3) (2179 / 5184) (9829 / 51840),
       pt3 (2 / 3) (1073 / 1296) (9689 / 103680)],
     ![pt3 (5 / 4) (-23 / 432) (425 / 576), pt3 (5 / 4) (1567 / 3456) (5881 / 11520),
       pt3 (5 / 4) (1447 / 1728) (6673 / 13824)],
     ![pt3 (11 / 6) (-1 / 6) (3907 / 5760), pt3 (11 / 6) (107 / 256) (15241 / 23040),
       pt3 (11 / 6) (515 / 576) (30277 / 46080)],
     ![pt3 (29 / 12) (-27 / 64) (1837 / 3840), pt3 (29 / 12) (165 / 512) (2837 / 5120),
       pt3 (29 / 12) (703 / 768) (17401 / 30720)],
     ![pt3 3 (-27 / 64) (849 / 2560), pt3 3 (2287 / 5120) (4253 / 10240),
       pt3 3 (1433 / 1280) (9489 / 20480)] ]

/-- Definitional unfolding of `ex1S2`. -/
lemma ex1S2_def : ex1S2 =
    ![ ![pt3 (2 / 3) (-5 / 324) (6157 / 12960), pt3 (2 / 3) (2179 / 5184) (9829 / 51840),
         pt3 (2 / 3) (1073 / 1296) (9689 / 103680)],
       ![pt3 (5 / 4) (-23 / 432) (425 / 576), pt3 (5 / 4) (1567 / 3456) (5881 / 11520),
         pt3 (5 / 4) (1447 / 1728) (6673 / 13824)],
       ![pt3 (11 / 6) (-1 / 6) (3907 / 5760), pt3 (11 / 6) (107 / 256) (15241 / 23040),
         pt3 (11 / 6) (515 / 576) (30277 / 46080)],
       ![pt3 (29 / 12) (-27 / 64) (1837 / 3840), pt3 (29 / 12) (165 / 512) (2837 / 5120),
         pt3 (29 / 12) (703 / 768) (17401 / 30720)],
       ![pt3 3 (-27 / 64) (849 / 2560), pt3 3 (2287 / 5120) (4253 / 10240),
         pt3 3 (1433 / 1280) (9489 / 20480)] ] := by rfl

/-- Control points of degree-`(4, 2)` surface `S₃` from Table 1 (Example 2). -/
noncomputable def ex1S3 : Fin 5 → Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![ ![pt3 (2 / 3) (-11941 / 32400) (475469 / 648000),
       pt3 (2 / 3) (247 / 960) (29557 / 129600), pt3 (2 / 3) (1073 / 1296) (9689 / 103680)],
     ![pt3 (5 / 4) (-3443 / 7200) (411113 / 432000),
       pt3 (5 / 4) (1727 / 5760) (11267 / 21600), pt3 (5 / 4) (1447 / 1728) (6673 / 13824)],
     ![pt3 (11 / 6) (-1877 / 2880) (199789 / 288000),
       pt3 (11 / 6) (2621 / 11520) (849 / 1280), pt3 (11 / 6) (515 / 576) (30277 / 46080)],
     ![pt3 (29 / 12) (-9997 / 9600) (26091 / 64000),
       pt3 (29 / 12) (653 / 7680) (659 / 1200), pt3 (29 / 12) (703 / 768) (17401 / 30720)],
     ![pt3 3 (-36737 / 32000) (33149 / 128000),
       pt3 3 (909 / 5120) (10141 / 25600), pt3 3 (1433 / 1280) (9489 / 20480)] ]

/-- Definitional unfolding of `ex1S3`. -/
lemma ex1S3_def : ex1S3 =
    ![ ![pt3 (2 / 3) (-11941 / 32400) (475469 / 648000),
         pt3 (2 / 3) (247 / 960) (29557 / 129600), pt3 (2 / 3) (1073 / 1296) (9689 / 103680)],
       ![pt3 (5 / 4) (-3443 / 7200) (411113 / 432000),
         pt3 (5 / 4) (1727 / 5760) (11267 / 21600), pt3 (5 / 4) (1447 / 1728) (6673 / 13824)],
       ![pt3 (11 / 6) (-1877 / 2880) (199789 / 288000),
         pt3 (11 / 6) (2621 / 11520) (849 / 1280), pt3 (11 / 6) (515 / 576) (30277 / 46080)],
       ![pt3 (29 / 12) (-9997 / 9600) (26091 / 64000),
         pt3 (29 / 12) (653 / 7680) (659 / 1200), pt3 (29 / 12) (703 / 768) (17401 / 30720)],
       ![pt3 3 (-36737 / 32000) (33149 / 128000),
         pt3 3 (909 / 5120) (10141 / 25600), pt3 3 (1433 / 1280) (9489 / 20480)] ] := by rfl

private lemma ex1_irred_u4 (p : Fin 5 → Fin 3 → EuclideanSpace ℝ (Fin 3)) (j : Fin 3)
    (a b : ℝ) (hb : b ≠ 0) (hx : ∀ i : Fin 5, p i j 0 = a + b * i.1)
    (hz : curveDelta (fun i ↦ p i j) 2 ≠ 0) :
    IsIrreducibleCurve (fun i ↦ p i j) := by
  refine isIrreducibleCurve_of_coord_deg_one (by decide) _ (ne_zero_of_coord_nz hz)
    ⟨coordProjEx 0, ?_, fun k hk ↦ ?_⟩
  · rw [coordProjEx_apply, curveMonomialCoeff_coord]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      Nat.choose_zero_right, hx]
    norm_num
    intro h0; apply hb; linarith
  · have hc42 : Nat.choose 4 2 = 6 := by decide
    fin_cases k
    · simp at hk
    · simp at hk
    all_goals
      rw [coordProjEx_apply, curveMonomialCoeff_coord]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
        Nat.choose_zero_right, hx]
      norm_num
      try rw [hc42]
      norm_num; ring

private lemma ex1_irred_of_lin_x (p : Fin 5 → Fin 3 → EuclideanSpace ℝ (Fin 3))
    (a b : ℝ) (hb : b ≠ 0) (hx : ∀ (j : Fin 3) (i : Fin 5), p i j 0 = a + b * i.1)
    (hz : ∀ j : Fin 3, curveDelta (fun i ↦ p i j) 2 ≠ 0)
    (hv : ∀ i : Fin 5,
      curveDelta (fun j ↦ p i j) 1 * curveDelta1 (fun j ↦ p i j) 2 ≠
      curveDelta (fun j ↦ p i j) 2 * curveDelta1 (fun j ↦ p i j) 1) :
    IsIrreducibleTPB p :=
  (isIrreducibleTPB_iff p).mpr
    ⟨fun j ↦ ex1_irred_u4 p j a b hb (hx j) (hz j),
     fun i ↦ isIrreducibleCurve_of_top_det (by decide) _ 1 2 (hv i)⟩

/-- `ex1S1` is irreducible. -/
theorem ex1S1_irreducible : IsIrreducibleTPB ex1S1 := by
  refine ex1_irred_of_lin_x ex1S1 0 1 one_ne_zero (fun j i ↦ ?_) (fun j ↦ ?_) (fun i ↦ ?_)
  · fin_cases j <;> fin_cases i <;> simp only [ex1S1] <;> norm_num
  · fin_cases j <;> (rw [curveDelta_deg4_coord]; simp only [ex1S1]; norm_num)
  · fin_cases i <;>
      (rw [curveDelta_deg2_coord, curveDelta_deg2_coord,
        curveDelta1_deg2_coord, curveDelta1_deg2_coord]; simp only [ex1S1]; norm_num)

/-- `ex1S2` is irreducible. -/
theorem ex1S2_irreducible : IsIrreducibleTPB ex1S2 := by
  refine ex1_irred_of_lin_x ex1S2 (2 / 3) (7 / 12) (by norm_num)
    (fun j i ↦ ?_) (fun j ↦ ?_) (fun i ↦ ?_)
  · fin_cases j <;> fin_cases i <;> simp only [ex1S2] <;> norm_num
  · fin_cases j <;> (rw [curveDelta_deg4_coord]; simp only [ex1S2]; norm_num)
  · fin_cases i <;>
      (rw [curveDelta_deg2_coord, curveDelta_deg2_coord,
        curveDelta1_deg2_coord, curveDelta1_deg2_coord]; simp only [ex1S2]; norm_num)

/-- `ex1S3` is irreducible. -/
theorem ex1S3_irreducible : IsIrreducibleTPB ex1S3 := by
  refine ex1_irred_of_lin_x ex1S3 (2 / 3) (7 / 12) (by norm_num)
    (fun j i ↦ ?_) (fun j ↦ ?_) (fun i ↦ ?_)
  · fin_cases j <;> fin_cases i <;> simp only [ex1S3] <;> norm_num
  · fin_cases j <;> (rw [curveDelta_deg4_coord]; simp only [ex1S3]; norm_num)
  · fin_cases i <;>
      (rw [curveDelta_deg2_coord, curveDelta_deg2_coord,
        curveDelta1_deg2_coord, curveDelta1_deg2_coord]; simp only [ex1S3]; norm_num)

/-- Exact value of `tpbRho ex1S1`. -/
theorem ex1S1_tpbRho : tpbRho ex1S1 = pt3 0 (38 / 5) (-219 / 20) := by
  ext k; rw [tpbRho_coord]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, ex1S1]
  fin_cases k <;> norm_num

/-- Exact value of `tpbRho10 ex1S1`. -/
theorem ex1S1_tpbRho10 : tpbRho10 ex1S1 = pt3 0 (-23 / 5) (161 / 20) := by
  ext k; rw [tpbRho10_coord]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, ex1S1]
  fin_cases k <;> norm_num

/-- Exact value of `tpbRho01 ex1S1`. -/
theorem ex1S1_tpbRho01 : tpbRho01 ex1S1 = pt3 0 (-33 / 10) (21 / 4) := by
  ext k; rw [tpbRho01_coord]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, ex1S1]
  fin_cases k <;> norm_num

/-- Nonvanishing of `tpbRho ex1S1`. -/
theorem ex1S1_tpbRho_ne_zero : tpbRho ex1S1 ≠ 0 :=
  ne_zero_of_coord_nz (i := 1) (by rw [ex1S1_tpbRho]; norm_num)

/-- Remark 5 linear independence `{tpbRho ex1S1, tpbRho10 ex1S1}` for `ex1S1`. -/
theorem ex1S1_linearIndependent_10 : LinearIndependent ℝ ![tpbRho ex1S1, tpbRho10 ex1S1] :=
  linearIndependent_pair_of_det 1 2 (by rw [ex1S1_tpbRho, ex1S1_tpbRho10]; norm_num)

/-- Remark 5 linear independence `{tpbRho ex1S1, tpbRho01 ex1S1}` for `ex1S1`. -/
theorem ex1S1_linearIndependent_01 : LinearIndependent ℝ ![tpbRho ex1S1, tpbRho01 ex1S1] :=
  linearIndependent_pair_of_det 1 2 (by rw [ex1S1_tpbRho, ex1S1_tpbRho01]; norm_num)

/-- Example 1: `ex1S2` is the affine reparameterization of `ex1S1` on `[1/6, 3/4] × [0, 1/2]`. -/
theorem ex1_reparamTPBAffine_eq :
    reparamTPBAffine ex1S1 (1 / 6) (3 / 4) 0 (1 / 2) = ex1S2 := by
  refine (evalTPB_eqOn_univ_iff _ _).mp fun s t ↦ ?_
  rw [evalTPB_reparamTPBAffine]; ext idx; rw [evalTPB_coord_apply, evalTPB_coord_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Bezier.bernsteinEval_def, Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, ex1S1, ex1S2]
  fin_cases idx <;> (norm_num; ring)

/-- Nonvanishing of `tpbRho ex1S2`. -/
theorem ex1S2_tpbRho_ne_zero : tpbRho ex1S2 ≠ 0 := by
  have hev : ∀ s t : ℝ,
      evalTPB ex1S2 s t =
        evalTPB ex1S1 ((1 - s) * (1 / 6) + s * (3 / 4)) ((1 - t) * 0 + t * (1 / 2)) :=
    fun s t ↦ by rw [← ex1_reparamTPBAffine_eq, evalTPB_reparamTPBAffine]
  rw [tpbRho_eq_of_affineReparam hev]
  exact smul_ne_zero (by norm_num) ex1S1_tpbRho_ne_zero

/-- Example 1: `(1/6, 3/4, 0, 1/2)` solves system `(k10)` for `(ex1S1, ex1S2)`. -/
theorem ex1_sameDegSysK10 :
    SameDegSysK10 ex1S1 ex1S2 ((3 / 4 - 1 / 6) ^ 4 * (1 / 2) ^ 2) (1 / 6) (3 / 4) 0 (1 / 2) := by
  have hev : ∀ s t : ℝ,
      evalTPB ex1S2 s t =
        evalTPB ex1S1 ((1 - s) * (1 / 6) + s * (3 / 4)) ((1 - t) * 0 + t * (1 / 2)) :=
    fun s t ↦ by rw [← ex1_reparamTPBAffine_eq, evalTPB_reparamTPBAffine]
  have hk2 := sameDegSysK2_of_affineReparam (by decide) (by decide) hev
  have hk10 := (sameDegSysK2_iff_sameDegSysK10 (by decide) (by decide) (by norm_num)).mp hk2
  simpa only [sub_zero] using hk10

/-- Example 1: uniqueness of the solution to `(k10)` for `(ex1S1, ex1S2)`. -/
theorem ex1_sameDegSysK10_unique {κ a b c d : ℝ}
    (hs : SameDegSysK10 ex1S1 ex1S2 κ a b c d) :
    κ = (3 / 4 - 1 / 6) ^ 4 * (1 / 2) ^ 2 ∧ a = 1 / 6 ∧ b = 3 / 4 ∧ c = 0 ∧ d = 1 / 2 :=
  sameDegSysK10_unique (by decide) (by decide) ex1S1_tpbRho_ne_zero ex1S2_tpbRho_ne_zero
    ex1S1_linearIndependent_10 ex1S1_linearIndependent_01 hs ex1_sameDegSysK10

/-- Example 1: Step 6 shared patch of Algorithm 1 equals `ex1S2`. -/
theorem ex1_sameDegAlgSharedPatch_eq :
    sameDegAlgSharedPatch ex1S1 (1 / 6) (3 / 4) 0 (1 / 2) = ex1S2 := by
  rw [sameDegAlgSharedPatch_def]; norm_num; exact ex1_reparamTPBAffine_eq

/-- Example 1: `ex1S1` and `ex1S2` have coincidence. -/
theorem ex1_haveCoincidence : HaveCoincidence ex1S1 ex1S2 :=
  haveCoincidence_of_gridEq_reparamTPBAffine
    (by rw [ex1_reparamTPBAffine_eq]; exact gridEqUpToSymm_refl ex1S2)

/-- Example 1: the locus of `ex1S2` is contained in the locus of `ex1S1`. -/
theorem ex1_tpbLocus_subset : tpbLocus ex1S2 ⊆ tpbLocus ex1S1 := by
  intro x hx; rw [← ex1_reparamTPBAffine_eq, tpbLocus_reparamTPBAffine] at hx
  rcases hx with ⟨u, hu, v, hv, rfl⟩; norm_num at hu hv
  exact evalTPB_mem_tpbLocus ex1S1 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    ⟨by linarith [hv.1], by linarith [hv.2]⟩

/-- Example 1: `ex1S1` and `ex1S2` have a coincident part. -/
theorem ex1_haveCoincidentPart : HaveCoincidentPart ex1S1 ex1S2 := by
  have h0 : evalTPB ex1S2 0 0 ∈ tpbLocus ex1S2 :=
    evalTPB_mem_tpbLocus ex1S2 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
  exact (haveCoincidentPart_iff _ _).mpr ⟨ex1_haveCoincidence, _, ex1_tpbLocus_subset h0, h0⟩

/-- Example 2: `ex1S3` is the affine reparameterization of `ex1S1` on `[1/6, 3/4] × [-1/5, 1/2]`.
-/
theorem ex2_reparamTPBAffine_eq :
    reparamTPBAffine ex1S1 (1 / 6) (3 / 4) (-1 / 5) (1 / 2) = ex1S3 := by
  refine (evalTPB_eqOn_univ_iff _ _).mp fun s t ↦ ?_
  rw [evalTPB_reparamTPBAffine]; ext idx; rw [evalTPB_coord_apply, evalTPB_coord_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Bezier.bernsteinEval_def, Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, ex1S1, ex1S3]
  fin_cases idx <;> (norm_num; ring)

/-- Nonvanishing of `tpbRho ex1S3`. -/
theorem ex1S3_tpbRho_ne_zero : tpbRho ex1S3 ≠ 0 := by
  have hev : ∀ s t : ℝ,
      evalTPB ex1S3 s t =
        evalTPB ex1S1 ((1 - s) * (1 / 6) + s * (3 / 4)) ((1 - t) * (-1 / 5) + t * (1 / 2)) :=
    fun s t ↦ by rw [← ex2_reparamTPBAffine_eq, evalTPB_reparamTPBAffine]
  rw [tpbRho_eq_of_affineReparam hev]
  exact smul_ne_zero (by norm_num) ex1S1_tpbRho_ne_zero

/-- Example 2: `(1/6, 3/4, -1/5, 1/2)` solves system `(k10)` for `(ex1S1, ex1S3)`. -/
theorem ex2_sameDegSysK10 :
    SameDegSysK10 ex1S1 ex1S3 ((3 / 4 - 1 / 6) ^ 4 * (1 / 2 - -1 / 5) ^ 2)
      (1 / 6) (3 / 4) (-1 / 5) (1 / 2) := by
  have hev : ∀ s t : ℝ,
      evalTPB ex1S3 s t =
        evalTPB ex1S1 ((1 - s) * (1 / 6) + s * (3 / 4)) ((1 - t) * (-1 / 5) + t * (1 / 2)) :=
    fun s t ↦ by rw [← ex2_reparamTPBAffine_eq, evalTPB_reparamTPBAffine]
  have hk2 := sameDegSysK2_of_affineReparam (by decide) (by decide) hev
  exact (sameDegSysK2_iff_sameDegSysK10 (by decide) (by decide) (by norm_num)).mp hk2

/-- Example 2: uniqueness of the solution to `(k10)` for `(ex1S1, ex1S3)`. -/
theorem ex2_sameDegSysK10_unique {κ a b c d : ℝ}
    (hs : SameDegSysK10 ex1S1 ex1S3 κ a b c d) :
    κ = (3 / 4 - 1 / 6) ^ 4 * (1 / 2 - -1 / 5) ^ 2 ∧
      a = 1 / 6 ∧ b = 3 / 4 ∧ c = -1 / 5 ∧ d = 1 / 2 :=
  sameDegSysK10_unique (by decide) (by decide) ex1S1_tpbRho_ne_zero ex1S3_tpbRho_ne_zero
    ex1S1_linearIndependent_10 ex1S1_linearIndependent_01 hs ex2_sameDegSysK10

/-- Example 2: Step 6 shared patch of Algorithm 1 equals `ex1S2`. -/
theorem ex2_sameDegAlgSharedPatch_eq :
    sameDegAlgSharedPatch ex1S1 (1 / 6) (3 / 4) (-1 / 5) (1 / 2) = ex1S2 := by
  rw [sameDegAlgSharedPatch_def]; norm_num; exact ex1_reparamTPBAffine_eq

/-- Example 2: `ex1S1` and `ex1S3` have coincidence. -/
theorem ex2_haveCoincidence : HaveCoincidence ex1S1 ex1S3 :=
  haveCoincidence_of_gridEq_reparamTPBAffine
    (by rw [ex2_reparamTPBAffine_eq]; exact gridEqUpToSymm_refl ex1S3)

/-- Example 2: the locus of `ex1S2` is contained in the intersection of the loci of `ex1S1` and
`ex1S3`. -/
theorem ex2_tpbLocus_subset : tpbLocus ex1S2 ⊆ tpbLocus ex1S1 ∩ tpbLocus ex1S3 := by
  have hs := sameDegAlgSharedPatch_sound (p₁ := ex1S1) (p₂ := ex1S3)
    (by rw [ex2_reparamTPBAffine_eq]; exact gridEqUpToSymm_refl ex1S3)
    (by norm_num) (by norm_num)
  rw [ex2_sameDegAlgSharedPatch_eq] at hs; exact hs.2.2.2

/-- Example 2: `ex1S1` and `ex1S3` have a coincident part. -/
theorem ex2_haveCoincidentPart : HaveCoincidentPart ex1S1 ex1S3 := by
  have h0 : evalTPB ex1S2 0 0 ∈ tpbLocus ex1S2 :=
    evalTPB_mem_tpbLocus ex1S2 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
  exact (haveCoincidentPart_iff _ _).mpr ⟨ex2_haveCoincidence, _, ex2_tpbLocus_subset h0⟩

end Table1AndExamples1And2

section Table2AndExample3

/-- Control points of degree-`(2, 3)` surface `S₁` from Table 2 (Example 3). -/
noncomputable def ex3S1 : Fin 3 → Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![ ![pt3 0 0 0, pt3 (3 / 2) 0 (-3), pt3 (3 / 2) 0 3, pt3 3 0 0],
     ![pt3 0 (3 / 2) (-3), pt3 (4 / 3) (4 / 3) 0, pt3 (7 / 6) (5 / 3) (-10 / 3), pt3 3 1 1],
     ![pt3 0 (3 / 2) 3, pt3 (5 / 3) (7 / 6) (10 / 3), pt3 (11 / 6) (11 / 6) 0, pt3 3 2 1] ]

/-- Definitional unfolding of `ex3S1`. -/
lemma ex3S1_def : ex3S1 =
    ![ ![pt3 0 0 0, pt3 (3 / 2) 0 (-3), pt3 (3 / 2) 0 3, pt3 3 0 0],
       ![pt3 0 (3 / 2) (-3), pt3 (4 / 3) (4 / 3) 0, pt3 (7 / 6) (5 / 3) (-10 / 3), pt3 3 1 1],
       ![pt3 0 (3 / 2) 3, pt3 (5 / 3) (7 / 6) (10 / 3), pt3 (11 / 6) (11 / 6) 0,
         pt3 3 2 1] ] := by rfl

/-- Raw printed control points of degree-`(5, 5)` surface `S₂` from Table 2 (Example 3),
containing the typo `p_{3,5} = (2703/320, 97/64, -7/40)` at line 875. -/
noncomputable def ex3S2_raw : Fin 6 → Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![ ![pt3 0 (9 / 8) (-3 / 4), pt3 (7 / 16) (49 / 40) (-1 / 5), pt3 (31 / 40) (13 / 10) (11 / 16),
       pt3 (137 / 128) (879 / 640) (187 / 160), pt3 (11 / 8) (29 / 20) (3 / 2),
       pt3 (27 / 16) (25 / 16) (7 / 4)],
     ![pt3 (7 / 16) (37 / 40) (-4 / 5), pt3 (157 / 200) (217 / 200) (-27 / 50),
       pt3 (3367 / 3200) (3901 / 3200) (49 / 800), pt3 (2073 / 1600) (431 / 320) (13 / 40),
       pt3 (1251 / 800) (1177 / 800) (21 / 40), pt3 (37 / 20) (13 / 8) (7 / 10)],
     ![pt3 (3 / 4) (3 / 4) (-81 / 80), pt3 (3287 / 3200) (3053 / 3200) (-679 / 800),
       pt3 (199 / 160) (181 / 160) (-163 / 400), pt3 (4659 / 3200) (4149 / 3200) (-223 / 800),
       pt3 (171 / 100) (29 / 20) (-59 / 400), pt3 (1277 / 640) (1039 / 640) (3 / 160)],
     ![pt3 (637 / 640) (351 / 640) (-189 / 160), pt3 (1957 / 1600) (251 / 320) (-197 / 200),
       pt3 (903 / 640) (3173 / 3200) (-99 / 160), pt3 (517 / 320) (1887 / 1600) (-14 / 25),
       pt3 (6023 / 3200) (4301 / 3200) (-343 / 800), pt3 (2703 / 320) (97 / 64) (-7 / 40)],
     ![pt3 (99 / 80) (23 / 80) (-3 / 4), pt3 (1149 / 800) (439 / 800) (-101 / 200),
       pt3 (647 / 400) (311 / 400) (-87 / 400), pt3 (5887 / 3200) (125 / 128) (-183 / 800),
       pt3 (859 / 400) (91 / 80) (-7 / 100), pt3 (101 / 40) (103 / 80) (7 / 20)],
     ![pt3 (3 / 2) 0 0, pt3 (27 / 16) (23 / 80) (3 / 20), pt3 (241 / 128) (343 / 640) (7 / 32),
       pt3 (687 / 320) (237 / 320) (1 / 40), pt3 (101 / 40) (71 / 80) (3 / 20),
       pt3 3 1 (3 / 4)] ]

/-- Definitional unfolding of `ex3S2_raw`. -/
lemma ex3S2_raw_def : ex3S2_raw =
    ![ ![pt3 0 (9 / 8) (-3 / 4), pt3 (7 / 16) (49 / 40) (-1 / 5),
         pt3 (31 / 40) (13 / 10) (11 / 16), pt3 (137 / 128) (879 / 640) (187 / 160),
         pt3 (11 / 8) (29 / 20) (3 / 2), pt3 (27 / 16) (25 / 16) (7 / 4)],
       ![pt3 (7 / 16) (37 / 40) (-4 / 5), pt3 (157 / 200) (217 / 200) (-27 / 50),
         pt3 (3367 / 3200) (3901 / 3200) (49 / 800), pt3 (2073 / 1600) (431 / 320) (13 / 40),
         pt3 (1251 / 800) (1177 / 800) (21 / 40), pt3 (37 / 20) (13 / 8) (7 / 10)],
       ![pt3 (3 / 4) (3 / 4) (-81 / 80), pt3 (3287 / 3200) (3053 / 3200) (-679 / 800),
         pt3 (199 / 160) (181 / 160) (-163 / 400), pt3 (4659 / 3200) (4149 / 3200) (-223 / 800),
         pt3 (171 / 100) (29 / 20) (-59 / 400), pt3 (1277 / 640) (1039 / 640) (3 / 160)],
       ![pt3 (637 / 640) (351 / 640) (-189 / 160), pt3 (1957 / 1600) (251 / 320) (-197 / 200),
         pt3 (903 / 640) (3173 / 3200) (-99 / 160), pt3 (517 / 320) (1887 / 1600) (-14 / 25),
         pt3 (6023 / 3200) (4301 / 3200) (-343 / 800), pt3 (2703 / 320) (97 / 64) (-7 / 40)],
       ![pt3 (99 / 80) (23 / 80) (-3 / 4), pt3 (1149 / 800) (439 / 800) (-101 / 200),
         pt3 (647 / 400) (311 / 400) (-87 / 400), pt3 (5887 / 3200) (125 / 128) (-183 / 800),
         pt3 (859 / 400) (91 / 80) (-7 / 100), pt3 (101 / 40) (103 / 80) (7 / 20)],
       ![pt3 (3 / 2) 0 0, pt3 (27 / 16) (23 / 80) (3 / 20), pt3 (241 / 128) (343 / 640) (7 / 32),
         pt3 (687 / 320) (237 / 320) (1 / 40), pt3 (101 / 40) (71 / 80) (3 / 20),
         pt3 3 1 (3 / 4)] ] := by rfl

/-- Corrected degree-`(5, 5)` surface `S₂` from Table 2 with
`p_{3,5} = (703/320, 97/64, -7/40)`. -/
noncomputable def ex3S2 (i j : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  if i.1 = 3 ∧ j.1 = 5 then pt3 (703 / 320) (97 / 64) (-7 / 40) else ex3S2_raw i j

/-- Definitional unfolding of `ex3S2`. -/
lemma ex3S2_def : ex3S2 = fun i j ↦
    if i.1 = 3 ∧ j.1 = 5 then pt3 (703 / 320) (97 / 64) (-7 / 40) else ex3S2_raw i j := by rfl

/-- Entrywise evaluation of `ex3S2`. -/
@[simp]
lemma ex3S2_apply (i j : Fin 6) : ex3S2 i j =
    if i.1 = 3 ∧ j.1 = 5 then pt3 (703 / 320) (97 / 64) (-7 / 40) else ex3S2_raw i j := by rfl

private lemma ex3S2_coord (i j : Fin 6) (idx : Fin 3) : ex3S2 i j idx =
    if i.1 = 3 ∧ j.1 = 5 then pt3 (703 / 320) (97 / 64) (-7 / 40) idx
    else ex3S2_raw i j idx := by
  rw [ex3S2_apply]; split_ifs <;> rfl

/-- The printed Table 2 entry `p_{3,5}` differs from the corrected control polygon `ex3S2`. -/
theorem ex3S2_raw_ne_ex3S2 : ex3S2_raw ≠ ex3S2 := by
  intro h
  have h35 := congrArg (fun p : Fin 6 → Fin 6 → EuclideanSpace ℝ (Fin 3) ↦ p 3 5 0) h
  rw [ex3S2_coord] at h35; simp only [ex3S2_raw, pt3_zero] at h35; norm_num at h35

/-- `ex3S1` is irreducible. -/
theorem ex3S1_irreducible : IsIrreducibleTPB ex3S1 := by
  rw [isIrreducibleTPB_iff]; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> refine isIrreducibleCurve_of_top_det (by decide) _ 1 2 ?_ <;>
      rw [curveDelta_deg2_coord, curveDelta_deg2_coord,
        curveDelta1_deg2_coord, curveDelta1_deg2_coord] <;> simp only [ex3S1] <;> norm_num
  · fin_cases i <;> refine isIrreducibleCurve_deg3_of_k1_det 0 2 ?_ <;>
      rw [curveDelta_deg3_coord, curveDelta_deg3_coord,
        curveMonomialCoeff_deg3_one_coord, curveMonomialCoeff_deg3_one_coord] <;>
      simp only [ex3S1] <;> norm_num

/-- `ex3S2` is irreducible. -/
theorem ex3S2_irreducible : IsIrreducibleTPB ex3S2 := by
  rw [isIrreducibleTPB_iff]; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> refine isIrreducibleCurve_of_top_det (by decide) _ 0 1 ?_ <;>
      rw [curveDelta_deg5_coord, curveDelta_deg5_coord,
        curveDelta1_deg5_coord, curveDelta1_deg5_coord] <;>
      simp only [ex3S2_coord, ex3S2_raw, pt3_zero, pt3_one] <;> norm_num
  · fin_cases i <;> refine isIrreducibleCurve_of_top_det (by decide) _ 0 1 ?_ <;>
      rw [curveDelta_deg5_coord, curveDelta_deg5_coord,
        curveDelta1_deg5_coord, curveDelta1_deg5_coord] <;>
      simp only [ex3S2_coord, ex3S2_raw, pt3_zero, pt3_one] <;> norm_num

/-- Exact value of `tpbRho ex3S1`. -/
theorem ex3S1_tpbRho : tpbRho ex3S1 = pt3 (-3 / 2) (3 / 2) (-38) := by
  ext k; rw [tpbRho_coord]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, ex3S1]
  fin_cases k <;> norm_num

/-- Exact value of `tpbRho10 ex3S1`. -/
theorem ex3S1_tpbRho10 : tpbRho10 ex3S1 = pt3 (1 / 2) (-3 / 2) 32 := by
  ext k; rw [tpbRho10_coord]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, ex3S1]
  fin_cases k <;> norm_num

/-- Exact value of `tpbRho01 ex3S1`. -/
theorem ex3S1_tpbRho01 : tpbRho01 ex3S1 = pt3 0 0 18 := by
  ext k; rw [tpbRho01_coord]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, ex3S1]
  fin_cases k <;> norm_num

/-- `bilinearVecMatrix` of `ex3S1` has rank 3 (`det = 27 ≠ 0`). -/
theorem ex3S1_bilinearVecMatrix_rank :
    (bilinearVecMatrix (tpbRho ex3S1) (tpbRho10 ex3S1) (tpbRho01 ex3S1)).rank = 3 := by
  have hdet : (bilinearVecMatrix (tpbRho ex3S1) (tpbRho10 ex3S1) (tpbRho01 ex3S1)).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp only [bilinearVecMatrix_apply, ex3S1_tpbRho, ex3S1_tpbRho10, ex3S1_tpbRho01]; norm_num
  exact (Matrix.rank_of_det_ne_zero hdet).trans (Fintype.card_fin 3)

/-- The corner differences `{tpbRho ex3S1, tpbRho10 ex3S1, tpbRho01 ex3S1}` are linearly
independent. -/
theorem ex3S1_linearIndependent :
    LinearIndependent ℝ ![tpbRho ex3S1, tpbRho10 ex3S1, tpbRho01 ex3S1] :=
  (rank_bilinearVecMatrix_eq_three_iff _ _ _).mp ex3S1_bilinearVecMatrix_rank

/-- Example 3: `ex3S2` is the bilinear reparameterization of `ex3S1` on quadrilateral
`((1/2, 0), (0, 1/2), (1/2, 1), (1, 1/2))`. -/
theorem ex3_reparamTPBBilinear_eq :
    reparamTPBBilinear ex3S1 (1 / 2) 0 0 (1 / 2) (1 / 2) 1 1 (1 / 2) = ex3S2 := by
  refine (evalTPB_eqOn_univ_iff _ _).mp fun s t ↦ ?_
  rw [evalTPB_reparamTPBBilinear, bilinearReparam_apply]; ext idx
  rw [evalTPB_coord_apply, evalTPB_coord_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Bezier.bernsteinEval_def, Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, ex3S1, ex3S2_coord, ex3S2_raw]
  fin_cases idx <;> (norm_num; ring)

/-- Example 3: flipping the `s` index of the bilinear reparameterization for the paper's printed
quadrilateral `(0, 1/2, 1/2, 0, 1, 1/2, 1/2, 1)` yields `ex3S2`. -/
theorem ex3_gridFlip_reparamTPBBilinear_eq :
    gridFlip 1 (reparamTPBBilinear ex3S1 0 (1 / 2) (1 / 2) 0 1 (1 / 2) (1 / 2) 1) = ex3S2 := by
  refine (evalTPB_eqOn_univ_iff _ _).mp fun s t ↦ ?_
  rw [evalTPB_gridFlip]; dsimp only
  rw [evalTPB_reparamTPBBilinear, ← ex3_reparamTPBBilinear_eq, evalTPB_reparamTPBBilinear,
    bilinearReparam_apply, bilinearReparam_apply]
  dsimp only; congr 1 <;> ring

/-- Example 3: the paper's printed quadrilateral `(0, 1/2, 1/2, 0, 1, 1/2, 1/2, 1)` matches
`gridFlip 1 ex3S2`. -/
theorem ex3_reparamTPBBilinear_gridFlip_eq :
    reparamTPBBilinear ex3S1 0 (1 / 2) (1 / 2) 0 1 (1 / 2) (1 / 2) 1 = gridFlip 1 ex3S2 := by
  rw [← ex3_gridFlip_reparamTPBBilinear_eq]; funext i j; simp only [gridFlip_one, Fin.rev_rev]

/-- Non-collinearity of the Example 3 domain quadrilateral
`((1/2, 0), (0, 1/2), (1/2, 1), (1, 1/2))`. -/
theorem ex3_quadNonCollinear : QuadNonCollinear (1 / 2) 0 0 (1 / 2) (1 / 2) 1 1 (1 / 2) :=
  (quadNonCollinear_iff_exists_det_ne_zero _ _ _ _ _ _ _ _).mpr ⟨0, 1, by norm_num⟩

/-- Non-collinearity of the printed Example 3 quadrilateral `(0, 1/2, 1/2, 0, 1, 1/2, 1/2, 1)`. -/
theorem ex3_paper_quadNonCollinear : QuadNonCollinear 0 (1 / 2) (1 / 2) 0 1 (1 / 2) (1 / 2) 1 :=
  (quadNonCollinear_iff_exists_det_ne_zero _ _ _ _ _ _ _ _).mpr ⟨0, 1, by norm_num⟩

/-- Example 3: `(1/32, 1/32, 1/32, 1/32, 1/2, 0, 0, 1/2, 1/2, 1, 1, 1/2)` solves system `(k6)` for
`(ex3S1, ex3S2)`. -/
theorem ex3_bilinearSysK6 :
    BilinearSysK6 ex3S1 ex3S2 (1 / 32) (1 / 32) (1 / 32) (1 / 32)
      (1 / 2) 0 0 (1 / 2) (1 / 2) 1 1 (1 / 2) := by
  have hev : ∀ s t : ℝ,
      let uv := bilinearReparam (1 / 2) 0 0 (1 / 2) (1 / 2) 1 1 (1 / 2) s t
      evalTPB ex3S2 s t = evalTPB ex3S1 uv.1 uv.2 := fun s t ↦ by
    rw [← ex3_reparamTPBBilinear_eq, evalTPB_reparamTPBBilinear]
  have h := bilinearSysK6_of_bilinearReparam (n := 2) (m := 3) (by decide) (by decide) hev
  simpa only [show ((0 : ℝ) - 1 / 2) ^ 2 * (1 / 2 - 0) ^ 3 = 1 / 32 by norm_num,
    show ((1 : ℝ) - 1 / 2) ^ 2 * (1 / 2 - 0) ^ 3 = 1 / 32 by norm_num,
    show ((1 / 2 : ℝ) - 1) ^ 2 * (1 - 1 / 2) ^ 3 = 1 / 32 by norm_num,
    show ((1 / 2 : ℝ) - 0) ^ 2 * (1 - 1 / 2) ^ 3 = 1 / 32 by norm_num] using h

/-- Example 3: uniqueness of the `(k6)` solution for `(ex3S1, ex3S2)` via rank-3 Lemma 4. -/
theorem ex3_bilinearSysK6_unique {κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ}
    (hs : BilinearSysK6 ex3S1 ex3S2 κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂) :
    κ₁ = 1 / 32 ∧ κ₂ = 1 / 32 ∧ κ₃ = 1 / 32 ∧ κ₄ = 1 / 32 ∧ a₁ = 1 / 2 ∧ a₂ = 0 ∧
      b₁ = 0 ∧ b₂ = 1 / 2 ∧ c₁ = 1 / 2 ∧ c₂ = 1 ∧ d₁ = 1 ∧ d₂ = 1 / 2 := by
  rcases bilinearSysK6_unique_of_vecMatrix_rank_three (by decide) (by decide)
      ex3S1_bilinearVecMatrix_rank ex3S2_irreducible.bdryDelta_ne_zero
      ex3_bilinearSysK6 hs ex3_quadNonCollinear
    with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Example 3: the printed parameters `(0, 1/2, 1/2, 0, 1, 1/2, 1/2, 1)` solve `(k6)` for
`(ex3S1, gridFlip 1 ex3S2)`. -/
theorem ex3_paper_bilinearSysK6 :
    BilinearSysK6 ex3S1 (gridFlip 1 ex3S2) (-1 / 32) (1 / 32) (-1 / 32) (1 / 32)
      0 (1 / 2) (1 / 2) 0 1 (1 / 2) (1 / 2) 1 := by
  have hev : ∀ s t : ℝ,
      let uv := bilinearReparam 0 (1 / 2) (1 / 2) 0 1 (1 / 2) (1 / 2) 1 s t
      evalTPB (gridFlip 1 ex3S2) s t = evalTPB ex3S1 uv.1 uv.2 := fun s t ↦ by
    rw [← ex3_reparamTPBBilinear_gridFlip_eq, evalTPB_reparamTPBBilinear]
  have h := bilinearSysK6_of_bilinearReparam (n := 2) (m := 3) (by decide) (by decide) hev
  simpa only [show ((1 / 2 : ℝ) - 0) ^ 2 * (0 - 1 / 2) ^ 3 = -1 / 32 by norm_num,
    show ((1 / 2 : ℝ) - 0) ^ 2 * (1 - 1 / 2) ^ 3 = 1 / 32 by norm_num,
    show ((1 : ℝ) - 1 / 2) ^ 2 * (1 / 2 - 1) ^ 3 = -1 / 32 by norm_num,
    show ((1 : ℝ) - 1 / 2) ^ 2 * (1 / 2 - 0) ^ 3 = 1 / 32 by norm_num] using h

/-- Example 3: uniqueness of the `(k6)` solution for `(ex3S1, gridFlip 1 ex3S2)` via rank-3
Lemma 4. -/
theorem ex3_paper_bilinearSysK6_unique {κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ}
    (hs : BilinearSysK6 ex3S1 (gridFlip 1 ex3S2) κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂) :
    κ₁ = -1 / 32 ∧ κ₂ = 1 / 32 ∧ κ₃ = -1 / 32 ∧ κ₄ = 1 / 32 ∧ a₁ = 0 ∧ a₂ = 1 / 2 ∧
      b₁ = 1 / 2 ∧ b₂ = 0 ∧ c₁ = 1 ∧ c₂ = 1 / 2 ∧ d₁ = 1 / 2 ∧ d₂ = 1 := by
  have hρ : tpbRho ex3S1 ≠ 0 := ex3S1_linearIndependent.ne_zero 0
  have hδ : ∀ k : Fin 4, bdryDelta (gridFlip 1 ex3S2) k ≠ 0 := fun k ↦ by
    rw [((bilinearSysK6_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp ex3_paper_bilinearSysK6).1 k]
    refine smul_ne_zero ?_ hρ; fin_cases k <;> dsimp only <;> norm_num
  rcases bilinearSysK6_unique_of_vecMatrix_rank_three (by decide) (by decide)
      ex3S1_bilinearVecMatrix_rank hδ ex3_paper_bilinearSysK6 hs ex3_paper_quadNonCollinear
    with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Example 3: `ex3S1` and `ex3S2` have coincidence. -/
theorem ex3_haveCoincidence : HaveCoincidence ex3S1 ex3S2 :=
  haveCoincidence_of_gridEq_reparamTPBBilinear
    (by rw [ex3_reparamTPBBilinear_eq]; exact gridEqUpToSymm_refl ex3S2)

/-- Example 3: the locus of `ex3S2` is contained in the locus of `ex3S1`. -/
theorem ex3_tpbLocus_subset : tpbLocus ex3S2 ⊆ tpbLocus ex3S1 := by
  intro x hx; rw [← ex3_reparamTPBBilinear_eq, tpbLocus_reparamTPBBilinear] at hx
  rcases hx with ⟨s, hs, t, ht, rfl⟩; rw [bilinearReparam_apply]
  exact evalTPB_mem_tpbLocus ex3S1
    (pt3_mem_Icc_comb4 0 1 (1 / 2) 0 (1 / 2) 1 s t hs ht (by norm_num))
    (pt3_mem_Icc_comb4 0 1 0 (1 / 2) 1 (1 / 2) s t hs ht (by norm_num))

/-- Example 3: `ex3S1` and `ex3S2` have a coincident part. -/
theorem ex3_haveCoincidentPart : HaveCoincidentPart ex3S1 ex3S2 := by
  have h0 : evalTPB ex3S2 0 0 ∈ tpbLocus ex3S2 :=
    evalTPB_mem_tpbLocus ex3S2 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
  exact (haveCoincidentPart_iff _ _).mpr ⟨ex3_haveCoincidence, _, ex3_tpbLocus_subset h0, h0⟩

end Table2AndExample3

end Papers.arxiv_2310_18337
