module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhao, Xinyu Zhou, Yang Li, Liangxin
   Qian, "Optimizing Utility-Energy Efficiency for the Metaverse over Wireless Networks under
   Physical Layer Security", arXiv:2303.04683 (v2), https://arxiv.org/abs/2303.04683. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2303_04683.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Epigraph Transformation, Parametric Convexity, and KKT Equivalence (§5.1 & App. A)

This module formalizes Section 5.1 (`\label{secTransforming}`, Eqs. 7–19 and Lemma 7) and the
foundational KKT equations of Appendix A (`\label{appbothequal}`, Eqs. A.2–A.4) of
`arXiv:2303.04683v2`.

## Main declarations

* `Papers.arxiv_2303_04683.FDMANetwork.isGlobalOptP1_iff_isGlobalOptP2`
* `Papers.arxiv_2303_04683.bilinearHessianMatrix`, `bilinearHessianMatrix_indefinite`
* `Papers.arxiv_2303_04683.concaveOn_Ici_of_concaveOn_Ioi_continuousWithinAt`
* `Papers.arxiv_2303_04683.FDMANetwork.HasBoundaryContinuity`, `concaveOn_objP3_feasibleSetP1`
* `Papers.arxiv_2303_04683.FDMANetwork.IsKKTP2`, `IsKKTP3`, `isKKTP2_iff_isKKTP3_and_eqs`
* `Papers.arxiv_2303_04683.FDMANetwork.exists_slater_P3`, `isGlobalOptP3_of_isKKTP3`,
  `exists_isKKTP3_of_isGlobalOptP3`
* `Papers.arxiv_2303_04683.FDMANetwork.lemma7_of_isGlobalOptP2`, `exists_isKKTP2_of_isGlobalOptP2`

## Source correspondence

* §5.1 Eqs. (7)–(8), (17)–(18): `FDMANetwork.optimalBeta`, `FDMANetwork.optimalNu`,
  `FDMANetwork.isGlobalOptP1_iff_isGlobalOptP2`.
* §5.1 lines 1099–1101: `bilinearHessianMatrix`, `fderiv_grad_beta_mul_power`,
  `secondOrderQuadForm_beta_mul_power`, `bilinearHessianMatrix_indefinite`,
  `not_convexOn_beta_mul_power`, `not_concaveOn_beta_mul_power`.
* §3.1 Footnote 1 (line 675): `concaveOn_Ici_of_concaveOn_Ioi_continuousWithinAt`,
  `FDMANetwork.HasBoundaryContinuity`, `FDMANetwork.concaveOn_objP3_feasibleSetP1`.
* §5.1 Eqs. (10)–(16), Lemma 7 & App. A Eqs. (A.2)–(A.4): `FDMANetwork.IsKKTP2`,
  `FDMANetwork.IsKKTP3`, `FDMANetwork.isGlobalOptP3_of_isKKTP3`,
  `FDMANetwork.exists_isKKTP3_of_isGlobalOptP3`, `FDMANetwork.lemma7_of_isGlobalOptP2`,
  `FDMANetwork.exists_isKKTP2_of_isGlobalOptP2`.

## Formalization Notes
None in this module.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2303_04683

/-! ### 1. Epigraph Equivalence Between $\mathbb{P}_1$ and $\mathbb{P}_2$ (§5.1) -/

namespace FDMANetwork

variable {N : ℕ}

/-- Tight epigraph variable $\beta_n^*(p_n, B_n) := \frac{F_n(p_n, B_n)}{p_n + p_n^{\mathrm{cir}}}$
(Eqs. 7b and 17). -/
def optimalBeta (sys : FDMANetwork N) (p B : Fin N → ℝ) (n : Fin N) : ℝ :=
  sys.weightedUtility n (p n) (B n) / (p n + sys.circuitPower n)

theorem optimalBeta_def (sys : FDMANetwork N) (p B : Fin N → ℝ) (n : Fin N) :
    sys.optimalBeta p B n = sys.weightedUtility n (p n) (B n) / (p n + sys.circuitPower n) := rfl

/-- `sys.optimalBeta p B n` equals the weighted user UEE $c_n \varphi_n(p_n, B_n)$
(Eqs. 4 and 8). -/
theorem optimalBeta_eq_priorityWeight_mul_userUEE (sys : FDMANetwork N)
    (p B : Fin N → ℝ) (n : Fin N) :
    sys.optimalBeta p B n = sys.priorityWeight n * sys.userUEE n (p n) (B n) :=
  (sys.priorityWeight_mul_userUEE n (p n) (B n)).symm

/-- Optimal parametric multiplier $\nu_n^*(p_n) := \frac{1}{p_n + p_n^{\mathrm{cir}}}$
(Eqs. 12 and 18). -/
def optimalNu (sys : FDMANetwork N) (p : Fin N → ℝ) (n : Fin N) : ℝ :=
  1 / (p n + sys.circuitPower n)

theorem optimalNu_def (sys : FDMANetwork N) (p : Fin N → ℝ) (n : Fin N) :
    sys.optimalNu p n = 1 / (p n + sys.circuitPower n) := rfl

/-- Strict positivity of $p_n + p_n^{\mathrm{cir}} > 0$ whenever $p_n \ge 0$. -/
theorem add_circuitPower_pos (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) {pn : ℝ} (hpn : 0 ≤ pn) : 0 < pn + sys.circuitPower n :=
  add_pos_of_nonneg_of_pos hpn (hwf.circuitPower_pos n)

/-- Strict positivity of $\nu_n^*(p_n) > 0$ whenever $p_n \ge 0$. -/
theorem optimalNu_pos (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) {p : Fin N → ℝ} (hp : 0 ≤ p n) : 0 < sys.optimalNu p n :=
  one_div_pos.mpr (sys.add_circuitPower_pos hwf n hp)

/-- At `sys.optimalBeta p B`, `objP2` coincides with `sys.weightedSumUEE p B` (§5.1, Eqs. 4 & 7). -/
theorem objP2_optimalBeta_eq_weightedSumUEE (sys : FDMANetwork N) (p B : Fin N → ℝ) :
    objP2 (sys.optimalBeta p B) = sys.weightedSumUEE p B := by
  simp only [objP2_def, weightedSumUEE_def, optimalBeta_eq_priorityWeight_mul_userUEE]

/-- If $(\bm{p}, \bm{B})$ is feasible for $\mathbb{P}_1$, then $(\bm{p}, \bm{B},
\mathrm{optimalBeta}(\bm{p}, \bm{B}))$ is feasible for $\mathbb{P}_2$ with equality in Eq. (7b). -/
theorem isFeasibleP2_optimalBeta (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {p B : Fin N → ℝ} (hfeas : sys.IsFeasibleP1 p B) :
    sys.IsFeasibleP2 p B (sys.optimalBeta p B) := by
  rw [isFeasibleP2_iff]; refine ⟨hfeas, fun n ↦ ?_⟩
  have hden := sys.add_circuitPower_pos hwf n (hfeas.1 n)
  rw [optimalBeta_def, div_mul_cancel₀ _ hden.ne', sub_self]

/-- At any feasible point $(\bm{p}, \bm{B}, \bm{\beta})$ of $\mathbb{P}_2$,
$\beta_n \le \mathrm{optimalBeta}\ p\ B\ n$ and `objP2 β ≤ sys.weightedSumUEE p B`. -/
theorem beta_le_optimalBeta_of_isFeasibleP2 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {p B β : Fin N → ℝ} (hfeas : sys.IsFeasibleP2 p B β) :
    (∀ n : Fin N, β n ≤ sys.optimalBeta p B n) ∧ objP2 β ≤ sys.weightedSumUEE p B := by
  have hle : ∀ n : Fin N, β n ≤ sys.optimalBeta p B n := fun n ↦ by
    rw [optimalBeta_def, le_div_iff₀ (sys.add_circuitPower_pos hwf n (hfeas.1.1 n))]
    linarith [hfeas.2 n]
  refine ⟨hle, ?_⟩
  rw [← sys.objP2_optimalBeta_eq_weightedSumUEE p B, objP2_def, objP2_def]
  exact Finset.sum_le_sum fun n _ ↦ hle n

/-- At any global optimum $(\bm{p}^*, \bm{B}^*, \bm{\beta}^*)$ of $\mathbb{P}_2$, Eq. (7b) holds
with equality: $\bm{\beta}^* = \mathrm{optimalBeta}(\bm{p}^*, \bm{B}^*)$ (Eq. 17). -/
theorem beta_eq_optimalBeta_of_isGlobalOptP2 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {p B β : Fin N → ℝ} (hopt : sys.IsGlobalOptP2 p B β) :
    β = sys.optimalBeta p B ∧ objP2 β = sys.weightedSumUEE p B := by
  have hbound := sys.beta_le_optimalBeta_of_isFeasibleP2 hwf hopt.1
  have hge := hopt.2 p B (sys.optimalBeta p B) (sys.isFeasibleP2_optimalBeta hwf hopt.1.1)
  have hobj_eq : objP2 β = sys.weightedSumUEE p B :=
    by linarith [hbound.2, sys.objP2_optimalBeta_eq_weightedSumUEE p B]
  have hsum_eq : ∑ n : Fin N, β n = ∑ n : Fin N, sys.optimalBeta p B n := by
    rw [← objP2_def, ← objP2_def, sys.objP2_optimalBeta_eq_weightedSumUEE, hobj_eq]
  have hpt := (Finset.sum_eq_sum_iff_of_le fun n _ ↦ hbound.1 n).mp hsum_eq
  exact ⟨funext fun n ↦ hpt n (Finset.mem_univ n), hobj_eq⟩

/-- Equivalence of Problem $\mathbb{P}_1$ and Problem $\mathbb{P}_2$ (§5.1, Eqs. 4 and 7):
$(\bm{p}^*, \bm{B}^*, \bm{\beta}^*)$ is globally optimal for $\mathbb{P}_2$ iff
$(\bm{p}^*, \bm{B}^*)$ is globally optimal for $\mathbb{P}_1$ and
$\bm{\beta}^* = \mathrm{optimalBeta}(\bm{p}^*, \bm{B}^*)$. -/
theorem isGlobalOptP1_iff_isGlobalOptP2 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (p B β : Fin N → ℝ) :
    (sys.IsGlobalOptP1 p B ∧ β = sys.optimalBeta p B) ↔ sys.IsGlobalOptP2 p B β := by
  constructor
  · rintro ⟨⟨hfeas1, hmax1⟩, rfl⟩
    refine ⟨sys.isFeasibleP2_optimalBeta hwf hfeas1, fun p' B' β' hfeas2' ↦ ?_⟩
    rw [sys.objP2_optimalBeta_eq_weightedSumUEE]
    exact (sys.beta_le_optimalBeta_of_isFeasibleP2 hwf hfeas2').2.trans (hmax1 p' B' hfeas2'.1)
  · intro hopt2
    obtain ⟨hβ_eq, hobj_eq⟩ := sys.beta_eq_optimalBeta_of_isGlobalOptP2 hwf hopt2
    refine ⟨⟨hopt2.1.1, fun p' B' hfeas1' ↦ ?_⟩, hβ_eq⟩
    have hle := hopt2.2 p' B' (sys.optimalBeta p' B') (sys.isFeasibleP2_optimalBeta hwf hfeas1')
    rwa [sys.objP2_optimalBeta_eq_weightedSumUEE, hobj_eq] at hle

end FDMANetwork

/-! ### 2. $2 \times 2$ Hessian Matrix and Non-Convexity of $\beta_n (p_n + p_n^{\mathrm{cir}})$ -/

/-- The $2 \times 2$ Hessian matrix $\begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ of the bilinear
product $(p_n, \beta_n) \mapsto \beta_n (p_n + p_n^{\mathrm{cir}})$ (§5.1, lines 1099–1101). -/
def bilinearHessianMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

theorem bilinearHessianMatrix_def :
    bilinearHessianMatrix = Matrix.of fun i j ↦ if i = j then 0 else 1 := rfl

@[simp]
theorem bilinearHessianMatrix_apply (i j : Fin 2) :
    bilinearHessianMatrix i j = if i = j then 0 else 1 := rfl

/-- Symmetry of `bilinearHessianMatrix`. -/
theorem isSymm_bilinearHessianMatrix : bilinearHessianMatrix.IsSymm := by
  ext i j; by_cases h : i = j <;> simp [h, Ne.symm]

/-- First-order Fréchet derivative of $z \mapsto z_1 (z_0 + p^{\mathrm{cir}})$ on
$\mathrm{Fin}\ 2 \to \mathbb{R}$, with gradient $(\beta_n, p_n + p^{\mathrm{cir}})$. -/
theorem hasFDerivAt_beta_mul_power (pcir : ℝ) (z : Fin 2 → ℝ) :
    HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1 * (w 0 + pcir))
      (z 1 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        (z 0 + pcir) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) z := by
  have h0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 + pcir)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.add_const pcir
  have h1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1)
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  refine (h1.mul h0).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- The Fréchet derivative of the gradient map $w \mapsto (w_1, w_0 + p^{\mathrm{cir}})$ equals
multiplication by `bilinearHessianMatrix` (§5.1, line 1100). -/
theorem fderiv_grad_beta_mul_power (pcir : ℝ) (z v : Fin 2 → ℝ) :
    fderiv ℝ (fun w : Fin 2 → ℝ ↦ ![w 1, w 0 + pcir]) z v =
      bilinearHessianMatrix.mulVec v := by
  have hgrad : HasFDerivAt (fun w : Fin 2 → ℝ ↦ ![w 1, w 0 + pcir])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
        else ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) z := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    · exact
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.add_const pcir
  rw [hgrad.fderiv]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Quadratic form $v^{\top} \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix} v = 2 v_0 v_1$. -/
theorem dotProduct_mulVec_bilinearHessianMatrix (v : Fin 2 → ℝ) :
    dotProduct v (bilinearHessianMatrix.mulVec v) = 2 * v 0 * v 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, bilinearHessianMatrix_apply,
    ↓reduceIte, Fin.zero_eq_one_iff, Nat.succ_ne_self, one_ne_zero]
  ring

/-- Second-order directional derivative identity for $w \mapsto w_1 (w_0 + p^{\mathrm{cir}})$. -/
theorem secondOrderQuadForm_beta_mul_power (pcir : ℝ) (z v : Fin 2 → ℝ) :
    dotProduct v (fderiv ℝ (fun w : Fin 2 → ℝ ↦ ![w 1, w 0 + pcir]) z v) = 2 * v 0 * v 1 := by
  rw [fderiv_grad_beta_mul_power, dotProduct_mulVec_bilinearHessianMatrix]

/-- Indefiniteness of `bilinearHessianMatrix`: $+2 > 0$ at $(1, 1)$ and $-2 < 0$ at $(1, -1)$
(§5.1, line 1100). -/
theorem bilinearHessianMatrix_indefinite :
    0 < dotProduct ![1, 1] (bilinearHessianMatrix.mulVec ![1, 1]) ∧
      dotProduct ![1, -1] (bilinearHessianMatrix.mulVec ![1, -1]) < 0 := by
  rw [dotProduct_mulVec_bilinearHessianMatrix, dotProduct_mulVec_bilinearHessianMatrix]; norm_num

/-- `bilinearHessianMatrix` is neither positive semidefinite nor negative semidefinite (§5.1). -/
theorem not_posSemidef_bilinearHessianMatrix :
    ¬ bilinearHessianMatrix.PosSemidef ∧ ¬ (-bilinearHessianMatrix).PosSemidef := by
  obtain ⟨hpos, hneg⟩ := bilinearHessianMatrix_indefinite
  refine ⟨fun hpsd ↦ ?_, fun hnsd ↦ ?_⟩
  · have h := hpsd.dotProduct_mulVec_nonneg ![1, -1]; simp only [star_trivial] at h; linarith
  · have h := hnsd.dotProduct_mulVec_nonneg ![1, 1]
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at h; linarith

/-- The bilinear product $(p_n, \beta_n) \mapsto \beta_n (p_n + p_n^{\mathrm{cir}})$ in
constraint (7b) is not jointly convex on $[0, \infty) \times \mathbb{R}$ (§5.1, line 1099). -/
theorem not_convexOn_beta_mul_power (pcir : ℝ) :
    ¬ ConvexOn ℝ {z : ℝ × ℝ | 0 ≤ z.1} (fun z : ℝ × ℝ ↦ z.2 * (z.1 + pcir)) := by
  intro hconv
  have hz₁ : ((0 : ℝ), (2 : ℝ)) ∈ {z : ℝ × ℝ | 0 ≤ z.1} := by simp
  have hz₂ : ((2 : ℝ), (0 : ℝ)) ∈ {z : ℝ × ℝ | 0 ≤ z.1} := by simp only [mem_ofPred_eq]; norm_num
  have hineq := hconv.2 hz₁ hz₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hineq; linarith

/-- The bilinear product $(p_n, \beta_n) \mapsto \beta_n (p_n + p_n^{\mathrm{cir}})$ in
constraint (7b) is not jointly concave on $[0, \infty) \times \mathbb{R}$ (§5.1, line 1099). -/
theorem not_concaveOn_beta_mul_power (pcir : ℝ) :
    ¬ ConcaveOn ℝ {z : ℝ × ℝ | 0 ≤ z.1} (fun z : ℝ × ℝ ↦ z.2 * (z.1 + pcir)) := by
  intro hconc
  have hz₁ : ((0 : ℝ), (0 : ℝ)) ∈ {z : ℝ × ℝ | 0 ≤ z.1} := by simp
  have hz₂ : ((2 : ℝ), (2 : ℝ)) ∈ {z : ℝ × ℝ | 0 ≤ z.1} := by simp only [mem_ofPred_eq]; norm_num
  have hineq := hconc.2 hz₁ hz₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hineq; linarith

/-! ### 3. Right-Continuity Extension of Concavity to $r_{n,\mathrm{s}} \ge 0$ (Footnote 1) -/

/-- Helper boundary inequality for extending concavity from $(0, \infty)$ to $[0, \infty)$. -/
private lemma concaveOn_boundary_zero_left {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi (0 : ℝ)) f)
    (hcont : ContinuousWithinAt f (Ioi (0 : ℝ)) 0) {y a b : ℝ} (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * f 0 + b * f y ≤ f (b * y) := by
  have hby_pos : 0 < b * y := mul_pos hb hy
  let θ : ℝ → ℝ := fun u ↦ a * y / (y - u)
  have hev : ∀ᶠ u in 𝓝[Ioi (0 : ℝ)] 0, θ u * f u + (1 - θ u) * f y ≤ f (b * y) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [gt_mem_nhds hby_pos] with u hu_lt hu_pos
    have hyu_pos : 0 < y - u := sub_pos.mpr (by nlinarith)
    have hθ_nonneg : 0 ≤ θ u := div_nonneg (mul_pos ha hy).le hyu_pos.le
    have h1θ_eq : 1 - θ u = (b * y - u) / (y - u) := by
      simp only [θ]; rw [one_sub_div hyu_pos.ne']; congr 1; linear_combination -y * hab
    have h1θ_nonneg : 0 ≤ 1 - θ u := h1θ_eq ▸ div_nonneg (sub_pos.mpr hu_lt).le hyu_pos.le
    have hcomb : θ u • u + (1 - θ u) • y = b * y := by
      simp only [smul_eq_mul, h1θ_eq, θ]; field_simp [hyu_pos.ne']; linear_combination u * hab
    have hineq := hf.2 hu_pos hy hθ_nonneg h1θ_nonneg (add_sub_cancel (θ u) 1)
    rwa [hcomb, smul_eq_mul, smul_eq_mul] at hineq
  have hθ_tend : Tendsto θ (𝓝[Ioi (0 : ℝ)] 0) (𝓝 a) := by
    have hsub : Tendsto (fun u : ℝ ↦ y - u) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (y - 0)) :=
      (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
    rw [sub_zero] at hsub
    have hdiv : Tendsto (fun u : ℝ ↦ a * y / (y - u)) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (a * y / y)) :=
      Tendsto.div tendsto_const_nhds hsub hy.ne'
    rwa [mul_div_cancel_right₀ a hy.ne'] at hdiv
  have hlhs_tend : Tendsto (fun u ↦ θ u * f u + (1 - θ u) * f y)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (a * f 0 + b * f y)) := by
    have h1 : Tendsto (fun u ↦ θ u * f u) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (a * f 0)) := hθ_tend.mul hcont
    have h2 : Tendsto (fun u ↦ (1 - θ u) * f y) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 ((1 - a) * f y)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_tend).mul (tendsto_const_nhds (x := f y))
    have h12 := h1.add h2
    rwa [show 1 - a = b by linarith] at h12
  have hne : (𝓝[Ioi (0 : ℝ)] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by simp)
  exact le_of_tendsto hlhs_tend hev

/-- Footnote 1 (`\label{ftntsecfConditions}`, Section 3.1, line 675): if $f : \mathbb{R} \to
\mathbb{R}$ is concave on $(0, \infty)$ and right-continuous at $0$, then $f$ is concave on
$[0, \infty)$. -/
theorem concaveOn_Ici_of_concaveOn_Ioi_continuousWithinAt {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioi (0 : ℝ)) f) (hcont : ContinuousWithinAt f (Ioi (0 : ℝ)) 0) :
    ConcaveOn ℝ (Ici (0 : ℝ)) f := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [mem_Ici] at hx hy; simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul, one_mul]
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [zero_mul, add_zero] at hab ⊢; rw [hab, one_mul, one_mul]
    · rcases eq_or_lt_of_le hx with rfl | hx_pos
      · rcases eq_or_lt_of_le hy with rfl | hy_pos
        · simp only [mul_zero, add_zero]; linear_combination f 0 * hab
        · simpa only [mul_zero, zero_add] using
            concaveOn_boundary_zero_left hf hcont hy_pos ha_pos hb_pos hab
      · rcases eq_or_lt_of_le hy with rfl | hy_pos
        · simpa only [mul_zero, add_zero, add_comm] using
            concaveOn_boundary_zero_left hf hcont hx_pos hb_pos ha_pos (by linarith : b + a = 1)
        · exact hf.2 hx_pos hy_pos ha hb hab

/-- If $f : \mathbb{R} \to \mathbb{R}$ is monotone on $(0, \infty)$ and right-continuous at $0$,
then $f$ is monotone on $[0, \infty)$. -/
theorem monotoneOn_Ici_of_monotoneOn_Ioi_continuousWithinAt {f : ℝ → ℝ}
    (hf : MonotoneOn f (Ioi (0 : ℝ))) (hcont : ContinuousWithinAt f (Ioi (0 : ℝ)) 0) :
    MonotoneOn f (Ici (0 : ℝ)) := by
  intro x hx y hy hxy; simp only [mem_Ici] at hx hy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · rcases eq_or_lt_of_le hx with rfl | hx_pos
    · have hev : ∀ᶠ u in 𝓝[Ioi (0 : ℝ)] 0, f u ≤ f y := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [gt_mem_nhds hlt] with u hu_lt hu_pos using hf hu_pos hlt hu_lt.le
      have hne : (𝓝[Ioi (0 : ℝ)] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by simp)
      exact le_of_tendsto hcont hev
    · exact hf hx_pos (hx_pos.trans hlt) hxy

namespace FDMANetwork

variable {N : ℕ}

/-- Footnote 1 boundary-regularity condition (`\label{ftntsecfConditions}`, §3.1, line 675):
for each user $n$, either $r_n^{\min} > r_{n,\mathrm{e}}$ or $f_n$ is right-continuous at $0$. -/
def HasBoundaryContinuity (sys : FDMANetwork N) : Prop :=
  ∀ n : Fin N,
    sys.eavesdropRate n < sys.minRate n ∨ ContinuousWithinAt (sys.utilityFun n) (Ioi 0) 0

theorem hasBoundaryContinuity_def (sys : FDMANetwork N) :
    sys.HasBoundaryContinuity =
      (∀ n : Fin N,
        sys.eavesdropRate n < sys.minRate n ∨ ContinuousWithinAt (sys.utilityFun n) (Ioi 0) 0) :=
  rfl

@[simp, grind =]
theorem hasBoundaryContinuity_iff (sys : FDMANetwork N) :
    sys.HasBoundaryContinuity ↔
      ∀ n : Fin N,
        sys.eavesdropRate n < sys.minRate n ∨ ContinuousWithinAt (sys.utilityFun n) (Ioi 0) 0 :=
  Iff.rfl

/-- Convexity of the non-negative secrecy-rate user domain. -/
private lemma convex_nonnegSecrecyDomain (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) :
    Convex ℝ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2 ∧ 0 ≤ sys.secrecyRate n z.1 z.2} := by
  have hconc := sys.concaveOn_secrecyRate hwf n
  intro z₁ ⟨hp₁, hB₁, hr₁⟩ z₂ ⟨hp₂, hB₂, hr₂⟩ a b ha hb hab
  have hmem := hconc.1 ⟨hp₁, hB₁⟩ ⟨hp₂, hB₂⟩ ha hb hab
  have hineq := hconc.2 ⟨hp₁, hB₁⟩ ⟨hp₂, hB₂⟩ ha hb hab
  simp only [smul_eq_mul] at hineq
  exact ⟨hmem.1, hmem.2, (add_nonneg (mul_nonneg ha hr₁) (mul_nonneg hb hr₂)).trans hineq⟩

/-- Joint concavity of $F_n(p, B)$ on the non-negative secrecy-rate domain under right-continuity
of $f_n$ at $0$. -/
private lemma concaveOn_weightedUtility_nonnegSecrecyDomain (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond2 : sys.Condition2) (n : Fin N)
    (hcont : ContinuousWithinAt (sys.utilityFun n) (Ioi 0) 0) :
    ConcaveOn ℝ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2 ∧ 0 ≤ sys.secrecyRate n z.1 z.2}
      (fun z : ℝ × ℝ ↦ sys.weightedUtility n z.1 z.2) := by
  let D₀ : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2 ∧ 0 ≤ sys.secrecyRate n z.1 z.2}
  have hD₀ : Convex ℝ D₀ := sys.convex_nonnegSecrecyDomain hwf n
  have hrs_conc : ConcaveOn ℝ D₀ (fun z : ℝ × ℝ ↦ sys.secrecyRate n z.1 z.2) :=
    (sys.concaveOn_secrecyRate hwf n).subset (fun z hz ↦ ⟨hz.1, hz.2.1⟩) hD₀
  have hf_conc := concaveOn_Ici_of_concaveOn_Ioi_continuousWithinAt (hcond2.concaveOn_Ioi n) hcont
  have hf_mono := monotoneOn_Ici_of_monotoneOn_Ioi_continuousWithinAt (hcond2.monotoneOn_Ioi n)
    hcont
  have hut : ConcaveOn ℝ D₀ (fun z : ℝ × ℝ ↦ sys.utilityFun n (sys.secrecyRate n z.1 z.2)) := by
    refine ⟨hD₀, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
    have hz_mem : a • z₁ + b • z₂ ∈ D₀ := hD₀ hz₁ hz₂ ha hb hab
    have hcomb : a • sys.secrecyRate n z₁.1 z₁.2 + b • sys.secrecyRate n z₂.1 z₂.2 ∈ Ici (0 : ℝ) :=
      (convex_Ici (0 : ℝ)) hz₁.2.2 hz₂.2.2 ha hb hab
    exact (hf_conc.2 hz₁.2.2 hz₂.2.2 ha hb hab).trans
      (hf_mono hcomb hz_mem.2.2 (hrs_conc.2 hz₁ hz₂ ha hb hab))
  simpa only [weightedUtility_def, smul_eq_mul] using hut.smul (hwf.priorityWeight_pos n).le

/-- Joint concavity of $F_n(p_n, B_n)$ on the positive secrecy-rate domain (Lemma 6 and Eq. 8). -/
theorem concaveOn_weightedUtility (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N) :
    ConcaveOn ℝ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2 ∧ 0 < sys.secrecyRate n z.1 z.2}
      (fun z : ℝ × ℝ ↦ sys.weightedUtility n z.1 z.2) := by
  simpa only [weightedUtility_def, smul_eq_mul] using
    (sys.concaveOn_utility_secrecyRate hwf hcond2 n).smul (hwf.priorityWeight_pos n).le

/-- Continuous linear map extracting user $n$'s pair $(p_n, B_n)$ from $(\bm{p}, \bm{B})$. -/
private def userPairCLM (n : Fin N) : ((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ℝ × ℝ :=
  ((ContinuousLinearMap.proj n).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))).prod
    ((ContinuousLinearMap.proj n).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)))

@[simp]
private lemma userPairCLM_apply (n : Fin N) (x : (Fin N → ℝ) × (Fin N → ℝ)) :
    userPairCLM n x = (x.1 n, x.2 n) := rfl

/-- Concavity of $(\bm{p}, \bm{B}) \mapsto F_n(p_n, B_n)$ across `sys.feasibleSetP1` under
`Condition1`, `Condition2`, and `HasBoundaryContinuity` (Footnote 1 and Lemma 6). -/
theorem concaveOn_weightedUtility_feasibleSetP1 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hbdry : sys.HasBoundaryContinuity)
    (n : Fin N) :
    ConcaveOn ℝ sys.feasibleSetP1
      (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ sys.weightedUtility n (x.1 n) (x.2 n)) := by
  have hS : Convex ℝ sys.feasibleSetP1 := sys.convex_feasibleSetP1 hwf
  rcases hbdry n with hlt | hcont
  · refine ((sys.concaveOn_weightedUtility hwf hcond2 n).comp_linearMap
      (userPairCLM n).toLinearMap).subset (fun x hx ↦ ?_) hS
    rw [feasibleSetP1_def, mem_ofPred_eq] at hx
    exact ⟨hx.1 n, hx.2.1 n, by
      change 0 < sys.secrecyRate n (x.1 n) (x.2 n); rw [secrecyRate_def]; linarith [hx.2.2.2 n]⟩
  · refine ((sys.concaveOn_weightedUtility_nonnegSecrecyDomain hwf hcond2 n hcont).comp_linearMap
      (userPairCLM n).toLinearMap).subset (fun x hx ↦ ?_) hS
    rw [feasibleSetP1_def, mem_ofPred_eq] at hx
    exact ⟨hx.1 n, hx.2.1 n, (sys.secrecyRate_nonneg_of_condition1 hcond1 n (hx.2.2.2 n)).2⟩

/-- Joint concavity of $(\bm{p}, \bm{B}) \mapsto \mathrm{objP3}\ \bm{\beta}\ \bm{\nu}\ \bm{p}\
\bm{B}$ across `sys.feasibleSetP1` for $\nu_n \ge 0$ (Proof of Lemma 7). -/
theorem concaveOn_objP3_feasibleSetP1 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hbdry : sys.HasBoundaryContinuity)
    (β : Fin N → ℝ) {ν : Fin N → ℝ} (hν : ∀ n : Fin N, 0 ≤ ν n) :
    ConcaveOn ℝ sys.feasibleSetP1
      (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ sys.objP3 β ν x.1 x.2) := by
  have hS : Convex ℝ sys.feasibleSetP1 := sys.convex_feasibleSetP1 hwf
  have hterm : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      ConcaveOn ℝ sys.feasibleSetP1
        (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
          sys.parametricTermP3 n (β n) (ν n) (x.1 n) (x.2 n)) := fun n _ ↦ by
    have hF := sys.concaveOn_weightedUtility_feasibleSetP1 hwf hcond1 hcond2 hbdry n
    have hlin : ConcaveOn ℝ sys.feasibleSetP1
        (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ -β n * (x.1 n + sys.circuitPower n)) := by
      refine ⟨hS, ?_⟩
      rintro ⟨p₁, B₁⟩ _ ⟨p₂, B₂⟩ _ a b _ _ hab
      simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -β n * sys.circuitPower n * hab
    refine ((hF.add hlin).smul (hν n)).congr fun x _ ↦ ?_
    simp only [Pi.add_apply, parametricTermP3_def, smul_eq_mul]; ring
  refine (concaveOn_finset_sum Finset.univ hS hterm).congr fun x _ ↦ ?_
  rw [objP3_def]

end FDMANetwork

/-! ### 4. Lagrangians and KKT Optimality for $\mathbb{P}_2$ and $\mathbb{P}_3$ (§5.1 & App. A) -/

/-- Decomposition of the Fréchet derivative of $g : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
into its partial derivatives with respect to the first and second coordinates. -/
theorem fderiv_prod_apply_eq_deriv_add_deriv {g : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g z) (v : ℝ × ℝ) :
    fderiv ℝ g z v =
      deriv (fun p' ↦ g (p', z.2)) z.1 * v.1 +
        deriv (fun B' ↦ g (z.1, B')) z.2 * v.2 := by
  have h1 : HasDerivAt (fun p' : ℝ ↦ (p', z.2)) (1, 0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have h2 : HasDerivAt (fun B' : ℝ ↦ (z.1, B')) (0, 1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have hd1 : HasDerivAt (fun p' : ℝ ↦ g (p', z.2)) (fderiv ℝ g z (1, 0)) z.1 :=
    hg.hasFDerivAt.comp_hasDerivAt z.1 h1
  have hd2 : HasDerivAt (fun B' : ℝ ↦ g (z.1, B')) (fderiv ℝ g z (0, 1)) z.2 :=
    hg.hasFDerivAt.comp_hasDerivAt z.2 h2
  rw [hd1.deriv, hd2.deriv]
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

namespace FDMANetwork

variable {N : ℕ}

/-- Per-user Lagrangian summand
$-\mathcal{F}_n(p_n, B_n \mid \beta_n, \nu_n) + \tau_n (r_n^{\min} - r_n(p_n, B_n)) + \lambda B_n$
shared by $L_{\mathbb{P}_2}$ and $L_{\mathbb{P}_3}$ (Eqs. 11 and A.2). -/
def lagrangianUserTerm (sys : FDMANetwork N) (n : Fin N)
    (βn νn τn lam pn Bn : ℝ) : ℝ :=
  -sys.parametricTermP3 n βn νn pn Bn +
    τn * (sys.minRate n - sys.transmissionRate n pn Bn) + lam * Bn

theorem lagrangianUserTerm_def (sys : FDMANetwork N) (n : Fin N)
    (βn νn τn lam pn Bn : ℝ) :
    sys.lagrangianUserTerm n βn νn τn lam pn Bn =
      -sys.parametricTermP3 n βn νn pn Bn +
        τn * (sys.minRate n - sys.transmissionRate n pn Bn) + lam * Bn := rfl

/-- Lagrangian function $L_{\mathbb{P}_2}(\bm{p}, \bm{B}, \bm{\beta}, \bm{\nu}, \bm{\tau}, \lambda)$
of Problem $\mathbb{P}_2$ (Eq. 11). -/
def lagrangianP2 (sys : FDMANetwork N) (p B β ν τ : Fin N → ℝ) (lam : ℝ) : ℝ :=
  -∑ n : Fin N, β n +
    ∑ n : Fin N, ν n * (β n * (p n + sys.circuitPower n) - sys.weightedUtility n (p n) (B n)) +
    ∑ n : Fin N, τ n * (sys.minRate n - sys.transmissionRate n (p n) (B n)) +
    lam * (∑ n : Fin N, B n - sys.bTotal)

theorem lagrangianP2_def (sys : FDMANetwork N) (p B β ν τ : Fin N → ℝ) (lam : ℝ) :
    sys.lagrangianP2 p B β ν τ lam =
      -∑ n : Fin N, β n +
        ∑ n : Fin N, ν n * (β n * (p n + sys.circuitPower n) - sys.weightedUtility n (p n) (B n)) +
        ∑ n : Fin N, τ n * (sys.minRate n - sys.transmissionRate n (p n) (B n)) +
        lam * (∑ n : Fin N, B n - sys.bTotal) := rfl

/-- Lagrangian function $L_{\mathbb{P}_3}(\bm{p}, \bm{B}, \bm{\tau}, \lambda \mid \bm{\beta},
\bm{\nu})$ of Problem $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$ (Eq. A.2). -/
def lagrangianP3 (sys : FDMANetwork N) (β ν p B τ : Fin N → ℝ) (lam : ℝ) : ℝ :=
  -sys.objP3 β ν p B +
    ∑ n : Fin N, τ n * (sys.minRate n - sys.transmissionRate n (p n) (B n)) +
    lam * (∑ n : Fin N, B n - sys.bTotal)

theorem lagrangianP3_def (sys : FDMANetwork N) (β ν p B τ : Fin N → ℝ) (lam : ℝ) :
    sys.lagrangianP3 β ν p B τ lam =
      -sys.objP3 β ν p B +
        ∑ n : Fin N, τ n * (sys.minRate n - sys.transmissionRate n (p n) (B n)) +
        lam * (∑ n : Fin N, B n - sys.bTotal) := rfl

/-- Decomposition of $L_{\mathbb{P}_3}$ into per-user Lagrangian terms minus
$\lambda B_{\mathrm{total}}$. -/
theorem lagrangianP3_eq_sum_lagrangianUserTerm (sys : FDMANetwork N)
    (β ν p B τ : Fin N → ℝ) (lam : ℝ) :
    sys.lagrangianP3 β ν p B τ lam =
      (∑ n : Fin N, sys.lagrangianUserTerm n (β n) (ν n) (τ n) lam (p n) (B n)) -
        lam * sys.bTotal := by
  simp only [lagrangianP3_def, objP3_def, lagrangianUserTerm_def, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum]; ring

/-- Algebraic relation $L_{\mathbb{P}_2} = -\sum_{n \in \mathcal{N}} \beta_n + L_{\mathbb{P}_3}$. -/
theorem lagrangianP2_eq_neg_objP2_add_lagrangianP3 (sys : FDMANetwork N)
    (p B β ν τ : Fin N → ℝ) (lam : ℝ) :
    sys.lagrangianP2 p B β ν τ lam = -objP2 β + sys.lagrangianP3 β ν p B τ lam := by
  simp only [lagrangianP2_def, lagrangianP3_def, objP2_def, objP3_def, parametricTermP3_def,
    ← Finset.sum_neg_distrib]
  have hsum : (∑ x : Fin N,
      ν x * (β x * (p x + sys.circuitPower x) - sys.weightedUtility x (p x) (B x))) =
    ∑ x : Fin N,
      -(ν x * (sys.weightedUtility x (p x) (B x) - β x * (p x + sys.circuitPower x))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Karush–Kuhn–Tucker (KKT) conditions of Problem $\mathbb{P}_2$ (Eqs. 11a–11l). -/
structure IsKKTP2 (sys : FDMANetwork N) (p B β ν τ : Fin N → ℝ) (lam : ℝ) : Prop where
  /-- Stationarity with respect to $p_n$ (Eq. 11a). -/
  stationarity_p : ∀ n : Fin N,
    deriv (fun pn ↦ sys.lagrangianUserTerm n (β n) (ν n) (τ n) lam pn (B n)) (p n) = 0
  /-- Stationarity with respect to $B_n$ (Eq. 11b). -/
  stationarity_B : ∀ n : Fin N,
    deriv (fun Bn ↦ sys.lagrangianUserTerm n (β n) (ν n) (τ n) lam (p n) Bn) (B n) = 0
  /-- Stationarity with respect to $\beta_n$: $-1 + \nu_n (p_n + p_n^{\mathrm{cir}}) = 0$
  (Eq. 11c). -/
  stationarity_beta : ∀ n : Fin N, -1 + ν n * (p n + sys.circuitPower n) = 0
  /-- Complementary slackness for $\nu_n$ (Eq. 11d). -/
  compl_nu : ∀ n : Fin N,
    ν n * (β n * (p n + sys.circuitPower n) - sys.weightedUtility n (p n) (B n)) = 0
  /-- Complementary slackness for $\tau_n$ (Eq. 11e). -/
  compl_tau : ∀ n : Fin N, τ n * (sys.minRate n - sys.transmissionRate n (p n) (B n)) = 0
  /-- Complementary slackness for $\lambda$ (Eq. 11f). -/
  compl_lam : lam * (∑ n : Fin N, B n - sys.bTotal) = 0
  /-- Epigraph primal feasibility (Eq. 11g). -/
  primal_epi : ∀ n : Fin N, 0 ≤ sys.weightedUtility n (p n) (B n) - β n * (p n + sys.circuitPower n)
  /-- Primal feasibility for $(\bm{p}, \bm{B})$ (Eqs. 11h–11i). -/
  primal_feasible : sys.IsFeasibleP1 p B
  /-- Dual non-negativity $\nu_n \ge 0$ (Eq. 11j). -/
  nu_nonneg : ∀ n : Fin N, 0 ≤ ν n
  /-- Dual non-negativity $\tau_n \ge 0$ (Eq. 11k). -/
  tau_nonneg : ∀ n : Fin N, 0 ≤ τ n
  /-- Dual non-negativity $\lambda \ge 0$ (Eq. 11l). -/
  lam_nonneg : 0 ≤ lam

/-- Karush–Kuhn–Tucker (KKT) conditions of Problem $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$
(Eq. 14 `\label{showP3KKT}` and Appendix A Eqs. A.3a–A.3h `\label{P3KKTeq}`). -/
structure IsKKTP3 (sys : FDMANetwork N) (β ν p B τ : Fin N → ℝ) (lam : ℝ) : Prop where
  /-- Stationarity with respect to $p_n$ (Eq. A.3a). -/
  stationarity_p : ∀ n : Fin N,
    deriv (fun pn ↦ sys.lagrangianUserTerm n (β n) (ν n) (τ n) lam pn (B n)) (p n) = 0
  /-- Stationarity with respect to $B_n$ (Eq. A.3b). -/
  stationarity_B : ∀ n : Fin N,
    deriv (fun Bn ↦ sys.lagrangianUserTerm n (β n) (ν n) (τ n) lam (p n) Bn) (B n) = 0
  /-- Complementary slackness for $\tau_n$ (Eq. A.3c). -/
  compl_tau : ∀ n : Fin N, τ n * (sys.minRate n - sys.transmissionRate n (p n) (B n)) = 0
  /-- Complementary slackness for $\lambda$ (Eq. A.3d). -/
  compl_lam : lam * (∑ n : Fin N, B n - sys.bTotal) = 0
  /-- Primal feasibility for $(\bm{p}, \bm{B})$ (Eqs. A.3e–A.3f). -/
  primal_feasible : sys.IsFeasibleP1 p B
  /-- Dual non-negativity $\tau_n \ge 0$ (Eq. A.3g). -/
  tau_nonneg : ∀ n : Fin N, 0 ≤ τ n
  /-- Dual non-negativity $\lambda \ge 0$ (Eq. A.3h). -/
  lam_nonneg : 0 ≤ lam

/-- From Eq. (11c), $\nu_n = \frac{1}{p_n + p_n^{\mathrm{cir}}}$ (Eq. 12). -/
theorem nu_eq_inv_of_isKKTP2 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {p B β ν τ : Fin N → ℝ} {lam : ℝ} (hkkt : sys.IsKKTP2 p B β ν τ lam) (n : Fin N) :
    ν n = 1 / (p n + sys.circuitPower n) := by
  rw [eq_div_iff (sys.add_circuitPower_pos hwf n (hkkt.primal_feasible.1 n)).ne']
  linarith [hkkt.stationarity_beta n]

/-- Strict positivity $\nu_n > 0$ at any KKT point of $\mathbb{P}_2$ (Eq. 12). -/
theorem nu_pos_of_isKKTP2 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {p B β ν τ : Fin N → ℝ} {lam : ℝ} (hkkt : sys.IsKKTP2 p B β ν τ lam) (n : Fin N) :
    0 < ν n := by
  rw [sys.nu_eq_inv_of_isKKTP2 hwf hkkt n]
  exact one_div_pos.mpr (sys.add_circuitPower_pos hwf n (hkkt.primal_feasible.1 n))

/-- Substituting $\nu_n > 0$ into Eq. (11d) yields $\beta_n = \frac{F_n(p_n, B_n)}{p_n +
p_n^{\mathrm{cir}}}$ (Eq. 13). -/
theorem beta_eq_of_isKKTP2 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {p B β ν τ : Fin N → ℝ} {lam : ℝ} (hkkt : sys.IsKKTP2 p B β ν τ lam) (n : Fin N) :
    β n = sys.weightedUtility n (p n) (B n) / (p n + sys.circuitPower n) := by
  have hcompl := (mul_eq_zero.mp (hkkt.compl_nu n)).resolve_left
    (sys.nu_pos_of_isKKTP2 hwf hkkt n).ne'
  rw [eq_div_iff (sys.add_circuitPower_pos hwf n (hkkt.primal_feasible.1 n)).ne']; linarith

/-- Equivalence between `IsKKTP2` and `IsKKTP3` plus Eqs. (12)–(13) (Eqs. 14 and 19). -/
theorem isKKTP2_iff_isKKTP3_and_eqs (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (p B β ν τ : Fin N → ℝ) (lam : ℝ) :
    sys.IsKKTP2 p B β ν τ lam ↔
      sys.IsKKTP3 β ν p B τ lam ∧
        (∀ n : Fin N, β n = sys.weightedUtility n (p n) (B n) / (p n + sys.circuitPower n)) ∧
        (∀ n : Fin N, ν n = 1 / (p n + sys.circuitPower n)) := by
  constructor
  · intro hkkt2
    exact ⟨⟨hkkt2.stationarity_p, hkkt2.stationarity_B, hkkt2.compl_tau, hkkt2.compl_lam,
      hkkt2.primal_feasible, hkkt2.tau_nonneg, hkkt2.lam_nonneg⟩,
      sys.beta_eq_of_isKKTP2 hwf hkkt2, sys.nu_eq_inv_of_isKKTP2 hwf hkkt2⟩
  · rintro ⟨hkkt3, hβ, hν⟩
    have hden : ∀ n, 0 < p n + sys.circuitPower n := fun n ↦
      sys.add_circuitPower_pos hwf n (hkkt3.primal_feasible.1 n)
    exact ⟨hkkt3.stationarity_p, hkkt3.stationarity_B,
      fun n ↦ by rw [hν n, one_div_mul_cancel (hden n).ne']; ring,
      fun n ↦ by rw [hβ n, div_mul_cancel₀ _ (hden n).ne', sub_self, mul_zero],
      hkkt3.compl_tau, hkkt3.compl_lam,
      fun n ↦ by rw [hβ n, div_mul_cancel₀ _ (hden n).ne', sub_self],
      hkkt3.primal_feasible, fun n ↦ by rw [hν n]; exact one_div_nonneg.mpr (hden n).le,
      hkkt3.tau_nonneg, hkkt3.lam_nonneg⟩

/-- Equation (A.4) (`\label{eqlp3f}`, Appendix A): at any KKT point of $\mathbb{P}_3$,
$L_{\mathbb{P}_3} = -\mathrm{objP3}$. -/
theorem lagrangianP3_eq_neg_objP3_of_isKKTP3 (sys : FDMANetwork N)
    {β ν p B τ : Fin N → ℝ} {lam : ℝ} (hkkt : sys.IsKKTP3 β ν p B τ lam) :
    sys.lagrangianP3 β ν p B τ lam = -sys.objP3 β ν p B := by
  simp only [lagrangianP3_def, hkkt.compl_tau, hkkt.compl_lam, Finset.sum_const_zero, add_zero]

/-- Joint concavity of $\mathcal{F}_n(p_n, B_n \mid \beta_n, \nu_n)$ on the positive secrecy-rate
domain for $\nu_n \ge 0$ (Proof of Lemma 7, line 1321). -/
theorem concaveOn_parametricTermP3 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N) (βn : ℝ) {νn : ℝ} (hν : 0 ≤ νn) :
    ConcaveOn ℝ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2 ∧ 0 < sys.secrecyRate n z.1 z.2}
      (fun z : ℝ × ℝ ↦ sys.parametricTermP3 n βn νn z.1 z.2) := by
  let D : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2 ∧ 0 < sys.secrecyRate n z.1 z.2}
  have hD : Convex ℝ D := sys.convex_posSecrecyDomain hwf n
  have hlin : ConcaveOn ℝ D (fun z : ℝ × ℝ ↦ -βn * (z.1 + sys.circuitPower n)) := by
    refine ⟨hD, ?_⟩; rintro ⟨p₁, B₁⟩ _ ⟨p₂, B₂⟩ _ a b _ _ hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    linear_combination -βn * sys.circuitPower n * hab
  refine (((sys.concaveOn_weightedUtility hwf hcond2 n).add hlin).smul hν).congr fun z _ ↦ ?_
  simp only [Pi.add_apply, parametricTermP3_def, smul_eq_mul]; ring

/-- Equal-half bandwidth allocation $B_n := \frac{B_{\mathrm{total}}}{2 N}$ (Lemma 7, line 1321). -/
def slaterBandwidth (sys : FDMANetwork N) (_ : Fin N) : ℝ := sys.bTotal / (2 * (N : ℝ))

theorem slaterBandwidth_def (sys : FDMANetwork N) (n : Fin N) :
    sys.slaterBandwidth n = sys.bTotal / (2 * (N : ℝ)) := rfl

/-- Power allocation achieving $r_n(p_n, B_n) = 2 r_n^{\min} > r_n^{\min}$ at `slaterBandwidth`. -/
def slaterPower (sys : FDMANetwork N) (n : Fin N) : ℝ :=
  ((2 : ℝ) ^ (2 * sys.minRate n / sys.slaterBandwidth n) - 1) *
    (sys.noisePSD n * sys.slaterBandwidth n) / sys.channelGain n

theorem slaterPower_def (sys : FDMANetwork N) (n : Fin N) :
    sys.slaterPower n = ((2 : ℝ) ^ (2 * sys.minRate n / sys.slaterBandwidth n) - 1) *
      (sys.noisePSD n * sys.slaterBandwidth n) / sys.channelGain n := rfl

/-- Slater's condition holds for Problem $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$ when $N > 0$. -/
theorem exists_slater_P3 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hN : 0 < N) :
    (∀ n : Fin N, 0 < sys.slaterPower n) ∧ (∀ n : Fin N, 0 < sys.slaterBandwidth n) ∧
      (∑ n : Fin N, sys.slaterBandwidth n = sys.bTotal / 2) ∧
      (∑ n : Fin N, sys.slaterBandwidth n < sys.bTotal) ∧
      (∀ n : Fin N, sys.transmissionRate n (sys.slaterPower n) (sys.slaterBandwidth n) =
        2 * sys.minRate n) ∧
      (∀ n : Fin N, sys.minRate n <
        sys.transmissionRate n (sys.slaterPower n) (sys.slaterBandwidth n)) ∧
      sys.IsFeasibleP1 sys.slaterPower sys.slaterBandwidth := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hB_pos : ∀ n : Fin N, 0 < sys.slaterBandwidth n := fun _ ↦ by
    rw [slaterBandwidth_def]; exact div_pos hwf.bTotal_pos (by positivity)
  have hp_pos : ∀ n : Fin N, 0 < sys.slaterPower n := fun n ↦ by
    rw [slaterPower_def]
    have hexp_pos : 0 < 2 * sys.minRate n / sys.slaterBandwidth n :=
      div_pos (by linarith [(hcond1 n).2.1]) (hB_pos n)
    exact div_pos (mul_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two hexp_pos))
      (mul_pos (hwf.noisePSD_pos n) (hB_pos n))) (hwf.channelGain_pos n)
  have hsum_eq : ∑ n : Fin N, sys.slaterBandwidth n = sys.bTotal / 2 := by
    simp only [slaterBandwidth_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'; field_simp [hN_ne]
  have hsum_lt : ∑ n : Fin N, sys.slaterBandwidth n < sys.bTotal := by
    rw [hsum_eq]; linarith [hwf.bTotal_pos]
  have hrate_eq : ∀ n : Fin N, sys.transmissionRate n (sys.slaterPower n) (sys.slaterBandwidth n) =
      2 * sys.minRate n := fun n ↦ by
    rw [transmissionRate_def, slaterPower_def]
    have hg := (hwf.channelGain_pos n).ne'; have hσ := (hwf.noisePSD_pos n).ne'
    have hB := (hB_pos n).ne'; have hσB := mul_ne_zero hσ hB
    have hinner : 1 + sys.channelGain n *
        (((2 : ℝ) ^ (2 * sys.minRate n / sys.slaterBandwidth n) - 1) *
          (sys.noisePSD n * sys.slaterBandwidth n) / sys.channelGain n) /
        (sys.noisePSD n * sys.slaterBandwidth n) =
      (2 : ℝ) ^ (2 * sys.minRate n / sys.slaterBandwidth n) := by field_simp [hg, hσ, hB, hσB]; ring
    rw [hinner, Real.logb_rpow zero_lt_two one_lt_two.ne', mul_div_cancel₀ _ hB]
  have hrate_lt : ∀ n : Fin N,
      sys.minRate n < sys.transmissionRate n (sys.slaterPower n) (sys.slaterBandwidth n) :=
    fun n ↦ by rw [hrate_eq n]; linarith [(hcond1 n).2.1]
  exact ⟨hp_pos, hB_pos, hsum_eq, hsum_lt, hrate_eq, hrate_lt,
    ⟨fun n ↦ (hp_pos n).le, hB_pos, hsum_lt.le, fun n ↦ (hrate_lt n).le⟩⟩

/-- Differentiability of `sys.lagrangianUserTerm n βn νn τn lam` on the positive secrecy-rate
domain. -/
theorem differentiableAt_lagrangianUserTerm (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N) (βn νn τn lam : ℝ)
    {z : ℝ × ℝ} (hp : 0 ≤ z.1) (hB : 0 < z.2) (hrs : 0 < sys.secrecyRate n z.1 z.2) :
    DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ sys.lagrangianUserTerm n βn νn τn lam w.1 w.2) z := by
  simp_rw [lagrangianUserTerm_def, parametricTermP3_def, weightedUtility_def]
  have hfst : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ w.1) z :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt
  have hsnd : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ w.2) z :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt
  have hrate := sys.differentiableAt_transmissionRate hwf n hp hB
  have hwut := (differentiableAt_const (sys.priorityWeight n)).fun_mul
    (sys.differentiableAt_utility_secrecyRate hwf hcond2 n hp hB hrs)
  have hlin_p := (differentiableAt_const βn).fun_mul
    (hfst.fun_add (differentiableAt_const (sys.circuitPower n)))
  have hF3 := (differentiableAt_const νn).fun_mul (hwut.fun_sub hlin_p)
  have htau := (differentiableAt_const τn).fun_mul
    ((differentiableAt_const (sys.minRate n)).fun_sub hrate)
  exact (hF3.fun_neg.fun_add htau).fun_add ((differentiableAt_const lam).fun_mul hsnd)

/-- Shared convexity builder for `sys.lagrangianUserTerm` on any convex subset `D`. -/
private lemma convexOn_lagrangianUserTerm_of_concaveOn_weightedUtility (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (n : Fin N) (D : Set (ℝ × ℝ)) (hsub_dom : ∀ z ∈ D, 0 ≤ z.1 ∧ 0 < z.2)
    (hF : ConcaveOn ℝ D (fun z : ℝ × ℝ ↦ sys.weightedUtility n z.1 z.2))
    (βn : ℝ) {νn τn : ℝ} (hν : 0 ≤ νn) (hτ : 0 ≤ τn) (lam : ℝ) :
    ConvexOn ℝ D (fun w : ℝ × ℝ ↦ sys.lagrangianUserTerm n βn νn τn lam w.1 w.2) := by
  have hD : Convex ℝ D := hF.1
  have hlin : ConcaveOn ℝ D (fun z : ℝ × ℝ ↦ -βn * (z.1 + sys.circuitPower n)) := by
    refine ⟨hD, ?_⟩; rintro ⟨p₁, B₁⟩ _ ⟨p₂, B₂⟩ _ a b _ _ hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    linear_combination -βn * sys.circuitPower n * hab
  have h1 : ConvexOn ℝ D (fun w : ℝ × ℝ ↦ -sys.parametricTermP3 n βn νn w.1 w.2) := by
    refine (((hF.add hlin).smul hν).neg).congr fun w _ ↦ ?_
    simp only [Pi.neg_apply, Pi.add_apply, parametricTermP3_def, smul_eq_mul]; ring
  have hr_conc := (sys.concaveOn_transmissionRate hwf n).subset hsub_dom hD
  have h2 : ConvexOn ℝ D
      (fun w : ℝ × ℝ ↦ τn * (sys.minRate n - sys.transmissionRate n w.1 w.2)) := by
    refine (((convexOn_const (sys.minRate n) hD).add hr_conc.neg).smul hτ).congr fun w _ ↦ ?_
    simp [sub_eq_add_neg, smul_eq_mul]
  have h3 : ConvexOn ℝ D (fun w : ℝ × ℝ ↦ lam * w.2) := by
    refine ⟨hD, ?_⟩; rintro ⟨p₁, B₁⟩ _ ⟨p₂, B₂⟩ _ a b _ _ hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; linear_combination 0 * hab
  exact ((h1.add h2).add h3).congr fun w _ ↦ by simp only [Pi.add_apply, lagrangianUserTerm_def]

/-- Convexity of `sys.lagrangianUserTerm` on the positive secrecy-rate domain for $\nu_n, \tau_n \ge
0$. -/
theorem convexOn_lagrangianUserTerm (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N) (βn : ℝ) {νn τn : ℝ} (hν : 0 ≤ νn) (hτ : 0 ≤ τn)
    (lam : ℝ) :
    ConvexOn ℝ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2 ∧ 0 < sys.secrecyRate n z.1 z.2}
      (fun w : ℝ × ℝ ↦ sys.lagrangianUserTerm n βn νn τn lam w.1 w.2) :=
  sys.convexOn_lagrangianUserTerm_of_concaveOn_weightedUtility hwf n
    {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2 ∧ 0 < sys.secrecyRate n z.1 z.2}
    (fun _ hz ↦ ⟨hz.1, hz.2.1⟩) (sys.concaveOn_weightedUtility hwf hcond2 n) βn hν hτ lam

/-- KKT sufficiency for $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$ (Proof of Lemma 7, Eq. 19
`\label{lemallresults}`): under `Condition1`, `Condition2`, and `HasBoundaryContinuity`, if
$(\bm{p}^*, \bm{B}^*)$ satisfies `IsKKTP3` with $\nu_n \ge 0$ and $r_{n,\mathrm{s}}(p_n^*, B_n^*) >
0$ at the candidate KKT point, then $(\bm{p}^*, \bm{B}^*)$ is globally optimal for
$\mathbb{P}_3(\bm{\beta}, \bm{\nu})$. -/
theorem isGlobalOptP3_of_isKKTP3 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hbdry : sys.HasBoundaryContinuity)
    {β ν p B τ : Fin N → ℝ} {lam : ℝ} (hkkt : sys.IsKKTP3 β ν p B τ lam)
    (hν : ∀ n : Fin N, 0 ≤ ν n) (hrs_opt : ∀ n : Fin N, 0 < sys.secrecyRate n (p n) (B n)) :
    sys.IsGlobalOptP3 β ν p B := by
  refine ⟨hkkt.primal_feasible, fun p' B' hfeas' ↦ ?_⟩
  have huser_le : ∀ n : Fin N,
      sys.lagrangianUserTerm n (β n) (ν n) (τ n) lam (p n) (B n) ≤
        sys.lagrangianUserTerm n (β n) (ν n) (τ n) lam (p' n) (B' n) := fun n ↦ by
    have hdiff := sys.differentiableAt_lagrangianUserTerm hwf hcond2 n (β n) (ν n) (τ n) lam
      (z := (p n, B n)) (hkkt.primal_feasible.1 n) (hkkt.primal_feasible.2.1 n) (hrs_opt n)
    have hfd0 : fderiv ℝ (fun w : ℝ × ℝ ↦ sys.lagrangianUserTerm n (β n) (ν n) (τ n) lam w.1 w.2)
        (p n, B n) ((p' n, B' n) - (p n, B n)) = 0 := by
      rw [fderiv_prod_apply_eq_deriv_add_deriv hdiff]; dsimp only
      rw [hkkt.stationarity_p n, hkkt.stationarity_B n, zero_mul, zero_mul, add_zero]
    rcases hbdry n with hlt | hcont
    · have hrs' : 0 < sys.secrecyRate n (p' n) (B' n) := by
        rw [secrecyRate_def]; linarith [hfeas'.2.2.2 n]
      have hconv := sys.convexOn_lagrangianUserTerm hwf hcond2 n (β n) (hν n)
        (hkkt.tau_nonneg n) lam
      have hgrad := convexOn_add_fderiv_le hconv (x₁ := (p n, B n)) (x₂ := (p' n, B' n))
        ⟨hkkt.primal_feasible.1 n, hkkt.primal_feasible.2.1 n, hrs_opt n⟩
        ⟨hfeas'.1 n, hfeas'.2.1 n, hrs'⟩ hdiff
      linarith
    · have hrs' := (sys.secrecyRate_nonneg_of_condition1 hcond1 n (hfeas'.2.2.2 n)).2
      have hconv := sys.convexOn_lagrangianUserTerm_of_concaveOn_weightedUtility hwf n
        {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2 ∧ 0 ≤ sys.secrecyRate n z.1 z.2} (fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
        (sys.concaveOn_weightedUtility_nonnegSecrecyDomain hwf hcond2 n hcont)
        (β n) (hν n) (hkkt.tau_nonneg n) lam
      have hgrad := convexOn_add_fderiv_le hconv (x₁ := (p n, B n)) (x₂ := (p' n, B' n))
        ⟨hkkt.primal_feasible.1 n, hkkt.primal_feasible.2.1 n, (hrs_opt n).le⟩
        ⟨hfeas'.1 n, hfeas'.2.1 n, hrs'⟩ hdiff
      linarith
  have hL_le : sys.lagrangianP3 β ν p B τ lam ≤ sys.lagrangianP3 β ν p' B' τ lam := by
    rw [sys.lagrangianP3_eq_sum_lagrangianUserTerm β ν p B τ lam,
      sys.lagrangianP3_eq_sum_lagrangianUserTerm β ν p' B' τ lam]
    exact sub_le_sub_right (Finset.sum_le_sum fun n _ ↦ huser_le n) _
  have hL_eq := sys.lagrangianP3_eq_neg_objP3_of_isKKTP3 hkkt
  have htau_nonpos :
      ∑ n : Fin N, τ n * (sys.minRate n - sys.transmissionRate n (p' n) (B' n)) ≤ 0 :=
    Finset.sum_nonpos fun n _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hkkt.tau_nonneg n) (sub_nonpos.mpr (hfeas'.2.2.2 n))
  have hlam_nonpos : lam * (∑ n : Fin N, B' n - sys.bTotal) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hkkt.lam_nonneg (sub_nonpos.mpr hfeas'.2.2.1)
  have hL'_le : sys.lagrangianP3 β ν p' B' τ lam ≤ -sys.objP3 β ν p' B' := by
    rw [lagrangianP3_def]; linarith
  linarith

/-- Vanishing directional derivative of a continuous linear map on `S ∈ 𝓝 xstar`. -/
private lemma clm_apply_eq_zero_of_nhds_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {xstar : E} (hS : S ∈ 𝓝 xstar) (L : E →L[ℝ] ℝ)
    (hnonneg : ∀ x ∈ S, 0 ≤ L (x - xstar)) (v : E) : L v = 0 := by
  have hcont : ContinuousAt (fun t : ℝ ↦ xstar + t • v) 0 := by fun_prop
  have hmem0 : S ∈ 𝓝 ((fun t : ℝ ↦ xstar + t • v) 0) := by simpa using hS
  obtain ⟨ε, hε_pos, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually hmem0)
  have hδ_pos : 0 < ε / 2 := half_pos hε_pos
  have hlt : ε / 2 < ε := half_lt_self hε_pos
  have h1 := hnonneg (xstar + (ε / 2) • v) (hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hlt))
  have h2 := hnonneg (xstar + (-(ε / 2)) • v) (hball (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ_pos]; exact hlt))
  simp only [add_sub_cancel_left, map_smul, smul_eq_mul] at h1 h2; nlinarith

/-- 1D derivative zero helper along an affine ray `t ↦ xstar + (t - t₀) • v`. -/
private lemma deriv_eq_zero_of_affine_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Lfun : E → ℝ} {L' : E →L[ℝ] ℝ} {xstar v : E} {t₀ : ℝ} (C : ℝ) {φ : ℝ → ℝ}
    (hfd : HasFDerivAt Lfun L' xstar) (hL' : L' v = 0)
    (hdecomp : ∀ t : ℝ, Lfun (xstar + (t - t₀) • v) = φ t + C) : deriv φ t₀ = 0 := by
  have hray : HasDerivAt (fun t : ℝ ↦ xstar + (t - t₀) • v) v t₀ := by
    simpa [one_smul] using ((hasDerivAt_id t₀).sub_const t₀).smul_const v |>.const_add xstar
  have hfd0 : HasFDerivAt Lfun L' (xstar + (t₀ - t₀) • v) := by simpa using hfd
  have hcomp0 := hfd0.comp_hasDerivAt t₀ hray; rw [hL'] at hcomp0
  refine ((hcomp0.sub_const C).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)).deriv
  dsimp only [Function.comp_apply]; rw [hdecomp t, add_sub_cancel_right]

/-- Coordinate-slice helper extracting 1D partial derivatives from zero Fréchet derivative. -/
private lemma deriv_lagrangianUserTerm_of_hasFDerivAt_zero (sys : FDMANetwork N)
    {β ν p B τ : Fin N → ℝ} {lam : ℝ} {Lfun : (Fin N → ℝ) × (Fin N → ℝ) → ℝ}
    {L' : ((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ℝ}
    (hL_eq : ∀ x, Lfun x = sys.lagrangianP3 β ν x.1 x.2 τ lam)
    (hL_fd : HasFDerivAt Lfun L' (p, B)) (hL'_zero : ∀ v, L' v = 0) (n : Fin N) :
    deriv (fun pn ↦ sys.lagrangianUserTerm n (β n) (ν n) (τ n) lam pn (B n)) (p n) = 0 ∧
      deriv (fun Bn ↦ sys.lagrangianUserTerm n (β n) (ν n) (τ n) lam (p n) Bn) (B n) = 0 := by
  let C : ℝ := (∑ k ∈ Finset.univ.erase n,
      sys.lagrangianUserTerm k (β k) (ν k) (τ k) lam (p k) (B k)) - lam * sys.bTotal
  refine ⟨deriv_eq_zero_of_affine_ray C hL_fd (hL'_zero (Pi.single n 1, 0)) fun t ↦ ?_,
    deriv_eq_zero_of_affine_ray C hL_fd (hL'_zero (0, Pi.single n 1)) fun t ↦ ?_⟩
  · have hup : (p, B) + (t - p n) • (Pi.single n (1 : ℝ), (0 : Fin N → ℝ)) =
        (Function.update p n t, B) := by
      ext k <;> by_cases hkn : k = n <;> simp [hkn]
    rw [hup, hL_eq]; dsimp only
    rw [lagrangianP3_eq_sum_lagrangianUserTerm,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ n), Function.update_self]
    have herase : ∑ k ∈ Finset.univ.erase n,
        sys.lagrangianUserTerm k (β k) (ν k) (τ k) lam (Function.update p n t k) (B k) =
      ∑ k ∈ Finset.univ.erase n, sys.lagrangianUserTerm k (β k) (ν k) (τ k) lam (p k) (B k) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [herase]; dsimp only [C]; ring
  · have hup : (p, B) + (t - B n) • ((0 : Fin N → ℝ), Pi.single n (1 : ℝ)) =
        (p, Function.update B n t) := by
      ext k <;> by_cases hkn : k = n <;> simp [hkn]
    rw [hup, hL_eq]; dsimp only
    rw [lagrangianP3_eq_sum_lagrangianUserTerm,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ n), Function.update_self]
    have herase : ∑ k ∈ Finset.univ.erase n,
        sys.lagrangianUserTerm k (β k) (ν k) (τ k) lam (p k) (Function.update B n t k) =
      ∑ k ∈ Finset.univ.erase n, sys.lagrangianUserTerm k (β k) (ν k) (τ k) lam (p k) (B k) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [herase]; dsimp only [C]; ring

/-- KKT necessity for $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$ (Proof of Lemma 7, Eq. 19
`\label{lemallresults}`, and Appendix A Eq. A.3 `\label{P3KKTeq}`): when $N > 0$ and $\nu_n \ge 0$,
any global maximum $(\bm{p}^*, \bm{B}^*)$ of $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$ with
$r_{n,\mathrm{s}}(p_n^*, B_n^*) > 0$ admits dual multipliers $(\bm{\tau}, \lambda)$ satisfying
`IsKKTP3`. -/
theorem exists_isKKTP3_of_isGlobalOptP3 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hN : 0 < N)
    {β ν p B : Fin N → ℝ} (hopt : sys.IsGlobalOptP3 β ν p B) (hν : ∀ n : Fin N, 0 ≤ ν n)
    (hrs : ∀ n : Fin N, 0 < sys.secrecyRate n (p n) (B n)) :
    ∃ (τ : Fin N → ℝ) (lam : ℝ), sys.IsKKTP3 β ν p B τ lam := by
  let S : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
    {x | ∀ n : Fin N, 0 < x.1 n ∧ 0 < x.2 n ∧ 0 < sys.secrecyRate n (x.1 n) (x.2 n)}
  let f : (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun x ↦ -sys.objP3 β ν x.1 x.2
  let g : Fin (N + 1) → (Fin N → ℝ) × (Fin N → ℝ) → ℝ :=
    Fin.lastCases (fun x ↦ (∑ n : Fin N, x.2 n) - sys.bTotal)
      (fun n x ↦ sys.minRate n - sys.transmissionRate n (x.1 n) (x.2 n))
  have hS_conv : Convex ℝ S := by
    rintro ⟨p₁, B₁⟩ hx₁ ⟨p₂, B₂⟩ hx₂ a b ha hb hab n
    have hp_pos : 0 < (a • p₁ + b • p₂) n := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact (hx₂ n).1
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx₁ n).1) (mul_nonneg hb (hx₂ n).1.le)
    have hD := sys.convex_posSecrecyDomain hwf n
      (x := (p₁ n, B₁ n)) ⟨(hx₁ n).1.le, (hx₁ n).2.1, (hx₁ n).2.2⟩
      (y := (p₂ n, B₂ n)) ⟨(hx₂ n).1.le, (hx₂ n).2.1, (hx₂ n).2.2⟩ ha hb hab
    exact ⟨hp_pos, hD.2.1, hD.2.2⟩
  have hxstar : (p, B) ∈ S := fun n ↦
    ⟨sys.power_pos_of_rate_ge_minRate hcond1 n (hopt.1.1 n) (hopt.1.2.2.2 n), hopt.1.2.1 n, hrs n⟩
  have hS_nhds : S ∈ 𝓝 (p, B) := by
    have hS_inter : S = ⋂ n : Fin N, {x : (Fin N → ℝ) × (Fin N → ℝ) |
        0 < x.1 n ∧ 0 < x.2 n ∧ 0 < sys.secrecyRate n (x.1 n) (x.2 n)} := by ext x; simp [S]
    rw [hS_inter, Filter.iInter_mem]; intro n
    have hc1 : ContinuousAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ x.1 n) (p, B) :=
      (continuous_apply n).comp continuous_fst |>.continuousAt
    have hc2 : ContinuousAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ x.2 n) (p, B) :=
      (continuous_apply n).comp continuous_snd |>.continuousAt
    have hsec_diff : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ sys.secrecyRate n z.1 z.2) (p n, B n) := by
      simp_rw [secrecyRate_def]
      exact (sys.differentiableAt_transmissionRate hwf n (z := (p n, B n))
        (hxstar n).1.le (hxstar n).2.1).fun_sub (differentiableAt_const (sys.eavesdropRate n))
    have hc3 : ContinuousAt (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
        sys.secrecyRate n (x.1 n) (x.2 n)) (p, B) :=
      ContinuousAt.comp (f := userPairCLM n) (g := fun z : ℝ × ℝ ↦ sys.secrecyRate n z.1 z.2)
        (x := (p, B)) hsec_diff.continuousAt (userPairCLM n).continuous.continuousAt
    filter_upwards [hc1.eventually (lt_mem_nhds (hxstar n).1),
      hc2.eventually (lt_mem_nhds (hxstar n).2.1),
      hc3.eventually (lt_mem_nhds (hxstar n).2.2)] with _ h1 h2 h3 using ⟨h1, h2, h3⟩
  have hf_conv : IsConvexOn S f := by
    rw [isConvexOn_iff_convexOn]
    have hterm : ∀ n ∈ (Finset.univ : Finset (Fin N)),
        ConvexOn ℝ S (fun x ↦ -sys.parametricTermP3 n (β n) (ν n) (x.1 n) (x.2 n)) :=
      fun n _ ↦ (((sys.concaveOn_parametricTermP3 hwf hcond2 n (β n) (hν n)).comp_linearMap
        (userPairCLM n).toLinearMap).subset (fun x hx ↦ ⟨(hx n).1.le, (hx n).2.1, (hx n).2.2⟩)
          hS_conv).neg
    refine (convexOn_finset_sum Finset.univ hS_conv hterm).congr fun x _ ↦ ?_
    simp only [f, objP3_def, Finset.sum_neg_distrib]
  have hg_conv : ∀ i : Fin (N + 1), IsConvexOn S (g i) := by
    refine Fin.lastCases ?_ fun n ↦ ?_
    · rw [isConvexOn_iff_convexOn]; refine ⟨hS_conv, ?_⟩
      rintro ⟨p₁, B₁⟩ _ ⟨p₂, B₂⟩ _ a b _ _ hab
      simp only [g, Fin.lastCases_last, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      linear_combination sys.bTotal * hab
    · rw [isConvexOn_iff_convexOn]
      have hrS := ((sys.concaveOn_transmissionRate hwf n).comp_linearMap
        (userPairCLM n).toLinearMap).subset (fun x hx ↦ ⟨(hx n).1.le, (hx n).2.1⟩) hS_conv
      refine ((convexOn_const (sys.minRate n) hS_conv).add hrS.neg).congr fun x _ ↦ ?_
      simp [g, sub_eq_add_neg]
  have hprimal : ∀ i : Fin (N + 1), g i (p, B) ≤ 0 :=
    Fin.lastCases (by simp [g, hopt.1.2.2.1]) (fun n ↦ by simp [g, hopt.1.2.2.2 n])
  have hmin : ∀ x ∈ S, (∀ i : Fin (N + 1), g i x ≤ 0) → f (p, B) ≤ f x := fun x hx hgx ↦ by
    have hl := hgx (Fin.last N); simp only [g, Fin.lastCases_last, sub_nonpos] at hl
    exact neg_le_neg (hopt.2 x.1 x.2 ⟨fun n ↦ (hx n).1.le, fun n ↦ (hx n).2.1, hl,
      fun n ↦ by simpa only [g, Fin.lastCases_castSucc, sub_nonpos] using hgx (Fin.castSucc n)⟩)
  have hslater : ∃ xhat ∈ S, ∀ i : Fin (N + 1), g i xhat < 0 := by
    obtain ⟨hp_sl, hB_sl, _, hsum_sl, _, hrate_sl, _⟩ := sys.exists_slater_P3 hwf hcond1 hN
    refine ⟨(sys.slaterPower, sys.slaterBandwidth),
      fun n ↦ ⟨hp_sl n, hB_sl n, by rw [secrecyRate_def]; linarith [(hcond1 n).1, hrate_sl n]⟩,
      Fin.lastCases (by simpa [g] using hsum_sl) (fun n ↦ by simpa [g] using hrate_sl n)⟩
  have hf_diff : DifferentiableAt ℝ f (p, B) := by
    simp_rw [f, objP3_def]
    have hterm : ∀ n ∈ (Finset.univ : Finset (Fin N)),
        DifferentiableAt ℝ (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
          sys.parametricTermP3 n (β n) (ν n) (x.1 n) (x.2 n)) (p, B) := fun n _ ↦ by
      have h2d : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ sys.parametricTermP3 n (β n) (ν n) w.1 w.2)
          (p n, B n) := by
        simp_rw [parametricTermP3_def, weightedUtility_def]
        have hfst : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ w.1) (p n, B n) :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt
        have hwut := (differentiableAt_const (sys.priorityWeight n)).fun_mul
          (sys.differentiableAt_utility_secrecyRate hwf hcond2 n (z := (p n, B n))
            (hxstar n).1.le (hxstar n).2.1 (hxstar n).2.2)
        have hlin := (differentiableAt_const (β n)).fun_mul
          (hfst.fun_add (differentiableAt_const (sys.circuitPower n)))
        exact (differentiableAt_const (ν n)).fun_mul (hwut.fun_sub hlin)
      exact DifferentiableAt.comp (p, B)
        (g := fun w : ℝ × ℝ ↦ sys.parametricTermP3 n (β n) (ν n) w.1 w.2)
        (f := userPairCLM n) h2d (userPairCLM n).differentiableAt
    exact (DifferentiableAt.fun_sum hterm).fun_neg
  have hg_diff : ∀ i : Fin (N + 1), DifferentiableAt ℝ (g i) (p, B) := by
    refine Fin.lastCases ?_ fun n ↦ ?_
    · simp only [g, Fin.lastCases_last]
      have hsum : DifferentiableAt ℝ (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ ∑ k : Fin N, x.2 k)
          (p, B) := DifferentiableAt.fun_sum fun k _ ↦ ((ContinuousLinearMap.proj k).comp
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))).differentiableAt
      exact hsum.fun_sub (differentiableAt_const sys.bTotal)
    · simp only [g, Fin.lastCases_castSucc]
      have hr : DifferentiableAt ℝ (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦
          sys.transmissionRate n (x.1 n) (x.2 n)) (p, B) :=
        DifferentiableAt.comp (p, B) (g := fun w : ℝ × ℝ ↦ sys.transmissionRate n w.1 w.2)
          (f := userPairCLM n) (sys.differentiableAt_transmissionRate hwf n (z := (p n, B n))
            (hxstar n).1.le (hxstar n).2.1) (userPairCLM n).differentiableAt
      exact (differentiableAt_const (sys.minRate n)).fun_sub hr
  obtain ⟨mu, hkkt⟩ := exists_isIneqKKT_of_convex_slater hf_conv hg_conv hxstar hprimal hmin
    hslater hf_diff hg_diff
  let τ : Fin N → ℝ := fun n ↦ mu (Fin.castSucc n)
  let lam : ℝ := mu (Fin.last N)
  let Lfun : (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun x ↦ f x + ∑ i : Fin (N + 1), mu i * g i x
  let L' : ((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ℝ :=
    fderiv ℝ f (p, B) + ∑ i : Fin (N + 1), mu i • fderiv ℝ (g i) (p, B)
  have hL_eq : ∀ x, Lfun x = sys.lagrangianP3 β ν x.1 x.2 τ lam := fun x ↦ by
    simp only [Lfun, f, g, Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last,
      lagrangianP3_def, τ, lam, add_assoc]
  have hL_fderiv : HasFDerivAt Lfun L' (p, B) := by
    have hsum_fd : HasFDerivAt
        (∑ i : Fin (N + 1), fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ mu i * g i x)
        (∑ i : Fin (N + 1), mu i • fderiv ℝ (g i) (p, B)) (p, B) :=
      HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ (hg_diff i).hasFDerivAt.const_mul (mu i)
    have hfn_eq : (∑ i : Fin (N + 1), fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ mu i * g i x) =
        (fun x ↦ ∑ i : Fin (N + 1), mu i * g i x) := by ext x; simp [Finset.sum_apply]
    rw [hfn_eq] at hsum_fd; exact hf_diff.hasFDerivAt.add hsum_fd
  have hL'_zero : ∀ v, L' v = 0 :=
    clm_apply_eq_zero_of_nhds_nonneg hS_nhds L' fun x hx ↦ by
      simpa only [L', add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul] using
        hkkt.stationarity x hx
  have hparts := fun n ↦ sys.deriv_lagrangianUserTerm_of_hasFDerivAt_zero hL_eq hL_fderiv hL'_zero n
  exact ⟨τ, lam, ⟨fun n ↦ (hparts n).1, fun n ↦ (hparts n).2, fun n ↦ by
    simpa only [g, Fin.lastCases_castSucc, τ] using hkkt.compl_slackness (Fin.castSucc n),
    by simpa only [g, Fin.lastCases_last, lam] using hkkt.compl_slackness (Fin.last N),
    hopt.1, fun n ↦ hkkt.dual_feasible (Fin.castSucc n), hkkt.dual_feasible (Fin.last N)⟩⟩

/-! ### 5. Exact Lemma 7 and Eq. (10) KKT Necessity for $\mathbb{P}_2$ (§5.1) -/

/-- Continuity at a point of a finite sum of real-valued functions. -/
private lemma continuousAt_finset_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Lemma 7 (`\label{lemma:sum-of-ratios_lemma}`, §5.1, lines 1291–1329): if
$(\bm{p}^*, \bm{B}^*, \bm{\beta}^*)$ is globally optimal for $\mathbb{P}_2$, then Eq. (17) holds
and $(\bm{p}^*, \bm{B}^*)$ is globally optimal for $\mathbb{P}_3(\bm{\beta}^*, \bm{\nu}^*)$ with
$\bm{\nu}^* = \mathrm{optimalNu}(\bm{p}^*)$ (Eq. 18). -/
theorem lemma7_of_isGlobalOptP2 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hbdry : sys.HasBoundaryContinuity)
    {p B β : Fin N → ℝ} (hopt2 : sys.IsGlobalOptP2 p B β) :
    (∀ n : Fin N, β n = sys.weightedUtility n (p n) (B n) / (p n + sys.circuitPower n)) ∧
      sys.IsGlobalOptP3 (sys.optimalBeta p B) (sys.optimalNu p) p B ∧
      sys.IsGlobalOptP3 β (sys.optimalNu p) p B := by
  obtain ⟨hopt1, hβ_eq⟩ := (sys.isGlobalOptP1_iff_isGlobalOptP2 hwf p B β).mpr hopt2
  have hfeas : sys.IsFeasibleP1 p B := hopt1.1
  have hβ_pt : ∀ n : Fin N,
      β n = sys.weightedUtility n (p n) (B n) / (p n + sys.circuitPower n) :=
    fun n ↦ by rw [hβ_eq, optimalBeta_def]
  have hF_eq : ∀ n : Fin N,
      sys.weightedUtility n (p n) (B n) = β n * (p n + sys.circuitPower n) :=
    fun n ↦ by rw [hβ_pt n, div_mul_cancel₀ _ (sys.add_circuitPower_pos hwf n (hfeas.1 n)).ne']
  have hobj_self : sys.objP3 β (sys.optimalNu p) p B = 0 := by
    rw [objP3_def]
    exact Finset.sum_eq_zero fun n _ ↦ by rw [parametricTermP3_def, hF_eq n, sub_self, mul_zero]
  have hopt3 : sys.IsGlobalOptP3 β (sys.optimalNu p) p B := by
    refine ⟨hfeas, fun p' B' hfeas' ↦ ?_⟩; rw [hobj_self]
    let d : Fin N → ℝ := fun n ↦ p n + sys.circuitPower n
    let d' : Fin N → ℝ := fun n ↦ p' n + sys.circuitPower n
    have hd_pos : ∀ n : Fin N, 0 < d n := fun n ↦ sys.add_circuitPower_pos hwf n (hfeas.1 n)
    have hd'_pos : ∀ n : Fin N, 0 < d' n := fun n ↦ sys.add_circuitPower_pos hwf n (hfeas'.1 n)
    let φ : ℝ → ℝ := fun t ↦ ∑ n : Fin N,
      (sys.weightedUtility n (p' n) (B' n) - β n * d' n) / ((1 - t) * d n + t * d' n)
    have hφ_nonpos : ∀ t ∈ Ioo (0 : ℝ) 1, φ t ≤ 0 := fun t ht ↦ by
      let pt : Fin N → ℝ := (1 - t) • p + t • p'
      let Bt : Fin N → ℝ := (1 - t) • B + t • B'
      have hfeas_t : sys.IsFeasibleP1 pt Bt :=
        sys.convex_feasibleSetP1 hwf (x := (p, B)) hfeas (y := (p', B')) hfeas'
          (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have huee_le := hopt1.2 pt Bt hfeas_t
      have hsum_nonpos : ∑ n : Fin N,
          (sys.weightedUtility n (pt n) (Bt n) / (pt n + sys.circuitPower n) - β n) ≤ 0 := by
        have h1 : sys.weightedSumUEE pt Bt =
            ∑ n : Fin N, sys.weightedUtility n (pt n) (Bt n) / (pt n + sys.circuitPower n) := by
          rw [weightedSumUEE_def]
          exact Finset.sum_congr rfl fun n _ ↦ sys.priorityWeight_mul_userUEE n (pt n) (Bt n)
        have h2 : sys.weightedSumUEE p B = ∑ n : Fin N, β n := by
          rw [weightedSumUEE_def]
          exact Finset.sum_congr rfl fun n _ ↦ by rw [sys.priorityWeight_mul_userUEE, ← hβ_pt n]
        rw [Finset.sum_sub_distrib, ← h1, ← h2]; linarith
      have hterm_le : ∀ n : Fin N,
          t * ((sys.weightedUtility n (p' n) (B' n) - β n * d' n) / ((1 - t) * d n + t * d' n)) ≤
            sys.weightedUtility n (pt n) (Bt n) / (pt n + sys.circuitPower n) - β n := fun n ↦ by
        have hFn := (sys.concaveOn_weightedUtility_feasibleSetP1 hwf hcond1 hcond2 hbdry n).2
          (x := (p, B)) hfeas (y := (p', B')) hfeas'
          (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hFn
        have hden_eq : pt n + sys.circuitPower n = (1 - t) * d n + t * d' n := by
          simp only [pt, d, d', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hden_t_pos : 0 < (1 - t) * d n + t * d' n :=
          add_pos (mul_pos (sub_pos.mpr ht.2) (hd_pos n)) (mul_pos ht.1 (hd'_pos n))
        have hnum_le : t * (sys.weightedUtility n (p' n) (B' n) - β n * d' n) ≤
            sys.weightedUtility n (pt n) (Bt n) - β n * ((1 - t) * d n + t * d' n) := by
          have hFn' : (1 - t) * (β n * d n) + t * sys.weightedUtility n (p' n) (B' n) ≤
              sys.weightedUtility n (pt n) (Bt n) := by simpa only [hF_eq n, pt, Bt] using hFn
          linarith [show (1 - t) * (β n * d n) - β n * ((1 - t) * d n + t * d' n) =
            -(t * (β n * d' n)) by ring]
        rw [hden_eq, ← mul_div_assoc, le_sub_iff_add_le]
        have hdiv := div_le_div_of_nonneg_right hnum_le hden_t_pos.le
        rw [sub_div, mul_div_cancel_right₀ _ hden_t_pos.ne'] at hdiv; linarith
      have hmul_sum : t * φ t ≤ 0 :=
        (by simp only [φ, Finset.mul_sum] : t * φ t = _).trans_le
          ((Finset.sum_le_sum fun n _ ↦ hterm_le n).trans hsum_nonpos)
      exact nonpos_of_mul_nonpos_right hmul_sum ht.1
    have hφ_tend : Tendsto φ (𝓝 0) (𝓝 (φ 0)) :=
      (continuousAt_finset_sum Finset.univ fun n _ ↦ by
        have hden_cont : ContinuousAt (fun t : ℝ ↦ (1 - t) * d n + t * d' n) 0 := by fun_prop
        exact continuousAt_const.div hden_cont (by simpa using (hd_pos n).ne')).tendsto
    have hev : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, φ t ≤ 0 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [gt_mem_nhds zero_lt_one] with t ht1 ht0 using hφ_nonpos t ⟨ht0, ht1⟩
    have hne : (𝓝[Ioi (0 : ℝ)] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by simp)
    have hφ0 : φ 0 ≤ 0 := le_of_tendsto (hφ_tend.mono_left nhdsWithin_le_nhds) hev
    have hφ0_eq : φ 0 = sys.objP3 β (sys.optimalNu p) p' B' := by
      simp only [φ, sub_zero, one_mul, zero_mul, add_zero, objP3_def, parametricTermP3_def,
        optimalNu_def, d, d']
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rwa [← hφ0_eq]
  exact ⟨hβ_pt, hβ_eq ▸ hopt3, hopt3⟩

/-- Equation (10) (`\label{showP2KKT}`, §5.1): when $N > 0$, any global maximum of $\mathbb{P}_2$
with $r_{n,\mathrm{s}}(p_n^*, B_n^*) > 0$ satisfies `IsKKTP2`. -/
theorem exists_isKKTP2_of_isGlobalOptP2 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hbdry : sys.HasBoundaryContinuity)
    (hN : 0 < N) {p B β : Fin N → ℝ} (hopt2 : sys.IsGlobalOptP2 p B β)
    (hrs : ∀ n : Fin N, 0 < sys.secrecyRate n (p n) (B n)) :
    ∃ (ν τ : Fin N → ℝ) (lam : ℝ), sys.IsKKTP2 p B β ν τ lam := by
  obtain ⟨hβ, _, hopt3⟩ := sys.lemma7_of_isGlobalOptP2 hwf hcond1 hcond2 hbdry hopt2
  obtain ⟨τ, lam, hkkt3⟩ := sys.exists_isKKTP3_of_isGlobalOptP3 hwf hcond1 hcond2 hN hopt3
    (fun n ↦ (sys.optimalNu_pos hwf n (hopt2.1.1.1 n)).le) hrs
  exact ⟨sys.optimalNu p, τ, lam,
    (sys.isKKTP2_iff_isKKTP3_and_eqs hwf p B β (sys.optimalNu p) τ lam).mpr
      ⟨hkkt3, hβ, fun _ ↦ rfl⟩⟩

/-- Unconditional Eq. (10) when $r_n^{\min} > r_{n,\mathrm{e}}$ for all
$n$. -/
theorem exists_isKKTP2_of_isGlobalOptP2_of_eavesdropRate_lt_minRate (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (hlt : ∀ n : Fin N, sys.eavesdropRate n < sys.minRate n) (hN : 0 < N)
    {p B β : Fin N → ℝ} (hopt2 : sys.IsGlobalOptP2 p B β) :
    ∃ (ν τ : Fin N → ℝ) (lam : ℝ), sys.IsKKTP2 p B β ν τ lam := by
  refine sys.exists_isKKTP2_of_isGlobalOptP2 hwf hcond1 hcond2
    (fun n ↦ Or.inl (hlt n)) hN hopt2 fun n ↦ ?_
  rw [secrecyRate_def]; linarith [hopt2.1.1.2.2.2 n, hlt n]

/-- KKT corollary of Lemma 7 (`\label{lemma:sum-of-ratios_lemma}`, Eq. 19 `\label{lemallresults}`):
any KKT point of $\mathbb{P}_2$ with $r_{n,\mathrm{s}}(p_n^*, B_n^*) > 0$ satisfies Eqs. (17)–(18)
and is globally optimal for $\mathbb{P}_3(\bm{\beta}^*, \bm{\nu}^*)$. -/
theorem lemma7_conditions_of_isKKTP2 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hbdry : sys.HasBoundaryContinuity)
    {p B β ν τ : Fin N → ℝ} {lam : ℝ} (hkkt2 : sys.IsKKTP2 p B β ν τ lam)
    (hrs_opt : ∀ n : Fin N, 0 < sys.secrecyRate n (p n) (B n)) :
    sys.IsFeasibleP1 p B ∧
      (∀ n : Fin N, β n = sys.weightedUtility n (p n) (B n) / (p n + sys.circuitPower n)) ∧
      sys.IsGlobalOptP3 β ν p B ∧
      (∀ n : Fin N, ν n = 1 / (p n + sys.circuitPower n)) := by
  obtain ⟨hkkt3, hβ, hν⟩ := (sys.isKKTP2_iff_isKKTP3_and_eqs hwf p B β ν τ lam).mp hkkt2
  exact ⟨hkkt2.primal_feasible, hβ,
    sys.isGlobalOptP3_of_isKKTP3 hwf hcond1 hcond2 hbdry hkkt3 hkkt2.nu_nonneg hrs_opt, hν⟩

end FDMANetwork

end Papers.arxiv_2303_04683
