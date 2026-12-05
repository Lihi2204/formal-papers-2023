module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongrong Lin, Yingjia Yao, Yulan Liu,
   "Kernel Support Vector Machine Classifiers with the $\ell_0$-Norm Hinge Loss",
   arXiv:2306.13991 (v1), https://arxiv.org/abs/2306.13991. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13991.Subdifferential

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# First-Order Optimality Conditions for $\ell_0$-KSVM

Formalization of Section 3.2 and Appendix B of Rongrong Lin, Yingjia Yao, and Yulan Liu,
"Kernel Support Vector Machine Classifiers with the $\ell_0$-Norm Hinge Loss"
(`arXiv:2306.13991v1`, `L01KSVM_IEEE.tex`).

## Main declarations

* `Papers.arxiv_2306_13991.IsKKTPointWith`,
  `Papers.arxiv_2306_13991.IsKKTPoint`, and
  `Papers.arxiv_2306_13991.isKKTPointWith_iff_coords`: Karush–Kuhn–Tucker (KKT) optimality
  conditions for the equality-constrained $\ell_0$-norm kernel SVM and their explicit
  coordinate characterization.
* `Papers.arxiv_2306_13991.l01ProxObj`,
  `Papers.arxiv_2306_13991.l01ProxSet`,
  `Papers.arxiv_2306_13991.mem_l01ProxSet_iff_coords`,
  `Papers.arxiv_2306_13991.l01Prox`, and
  `Papers.arxiv_2306_13991.l01Prox_mem_l01ProxSet`: the set-valued $L_{0/1}$ proximal
  operator, its closed-form coordinate characterization, and its tie-broken single-valued
  selection.
* `Papers.arxiv_2306_13991.IsProximalStationaryPointWith`,
  `Papers.arxiv_2306_13991.IsProximalStationaryPoint`,
  `Papers.arxiv_2306_13991.IsSetProximalStationaryPointWith`,
  `Papers.arxiv_2306_13991.IsSetProximalStationaryPoint`, and
  `Papers.arxiv_2306_13991.isSetProximalStationaryPointWith_iff_isKKTPointWith`: proximal
  stationary points (single-valued and set-valued) and their relationship to KKT points.
* `Papers.arxiv_2306_13991.exists_isProximalStationaryPointWith_iff_isKKTPointWith` and
  `Papers.arxiv_2306_13991.isProximalStationaryPoint_iff_isKKTPoint`: equivalence between
  KKT points and proximal stationary points.
* `Papers.arxiv_2306_13991.isProximalStationaryPoint_iff_isLocalMinOn`,
  `Papers.arxiv_2306_13991.isProximalStationaryPoint_iff_isLocalMin_matrixObj`, and
  `Papers.arxiv_2306_13991.isProximalStationaryPoint_featureGramMatrix_iff_isLocalMinOn`:
  equivalence between proximal stationary points and local minimizers for positive semidefinite
  kernel matrices.

## Source correspondence

* `L01KSVM_IEEE.tex`:
  - Section 3.2 (`\label{KKTdef}`, `\eqref{KKT}`): `IsKKTPointWith`, `IsKKTPoint`,
    `isKKTPointWith_iff_coords`.
  - Section 3.2 (`\label{L01Proximity}`, `\eqref{Prox0}`, `\eqref{Prox}`): `l01ProxObj`,
    `l01ProxSet`, `mem_l01ProxSet_iff_coords`, `l01Prox`, `l01Prox_mem_l01ProxSet`.
  - Section 3.2 (`\label{PstationPointDef}`, `\eqref{Pseq1}`–`\eqref{Pseq4}`):
    `IsProximalStationaryPointWith`, `IsProximalStationaryPoint`,
    `IsSetProximalStationaryPointWith`, `IsSetProximalStationaryPoint`,
    `isSetProximalStationaryPointWith_iff_isKKTPointWith`.
  - Section 3.2: `exists_isProximalStationaryPointWith_iff_isKKTPointWith`,
    `isProximalStationaryPoint_iff_isKKTPoint`.
  - Section 3.2 & Appendix B: `isProximalStationaryPoint_iff_isLocalMinOn`,
    `isProximalStationaryPoint_iff_isLocalMin_matrixObj`,
    `isProximalStationaryPoint_featureGramMatrix_iff_isLocalMinOn`.

## Formalization Notes

* In `arXiv:2306.13991v1`, Section 3.2 (proof of Theorem 3.13 `\label{KKTTheorm}`) invokes
  Rockafellar–Wets Theorem 10.1 as an equivalence between $0 \in C \partial \|u^*_+\|_0 + \lambda^*$
  and $u^* \in \mathrm{Prox}_{\gamma C L_{0/1}}(u^* - \gamma \lambda^*)$ for fixed $\gamma > 0$.
  Because $L_{0/1}$ is non-convex and `l01ProxSet` is the global minimizer set `\eqref{Prox0}`,
  membership in `l01ProxSet γ C (uStar - γ • lamStar)` implies the KKT inclusion for all
  $\gamma > 0$ (`IsSetProximalStationaryPointWith.to_kkt`), whereas the converse for fixed
  $\gamma > 0$ holds if and only if $\gamma$ satisfies the threshold bounds
  $\gamma (\lambda^*_i)^2 \le 2C$ ($u^*_i = 0$) and $2\gamma C \le (u^*_i)^2$ ($u^*_i > 0$),
  as shown by `isSetProximalStationaryPointWith_iff_isKKTPointWith` and the counterexample
  `not_forall_gamma_isSetProximalStationaryPointWith_iff_isKKTPointWith`. Existentially over
  $\gamma > 0$, both set-valued and single-valued proximal stationarity are unconditionally
  equivalent to KKT stationarity (`exists_isSetProximalStationaryPointWith_iff_isKKTPointWith`
  and `exists_isProximalStationaryPointWith_iff_isKKTPointWith`).
-/

public section

noncomputable section

open Filter Finset InnerProductSpace Matrix Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2306_13991

/-! ### Karush–Kuhn–Tucker (KKT) points for $\ell_0$-KSVM -/

section KKTPoints

/-- Karush–Kuhn–Tucker (KKT) optimality system for the split formulation of $\ell_0$-KSVM with
explicit Lagrange multiplier `lamStar`. -/
@[expose] def IsKKTPointWith {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (C : ℝ)
    (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ)
    (uStar lamStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  K *ᵥ cStar.ofLp + K *ᵥ (fun i ↦ y i * lamStar i) = 0 ∧
    ⟪WithLp.toLp 2 y, lamStar⟫_ℝ = 0 ∧
    L0KsvmSplitFeasible K y cStar bStar uStar ∧
    ∃ v ∈ VariationalAnalysis.innerLimitingSubdiff (fun u ↦ (vecL01HingeLoss u : EReal)) uStar,
      C • v + lamStar = 0

/-- Definitional unfolding of `IsKKTPointWith`. -/
theorem isKKTPointWith_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (C : ℝ)
    (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ)
    (uStar lamStar : EuclideanSpace ℝ (Fin m)) :
    IsKKTPointWith K y C cStar bStar uStar lamStar =
      (K *ᵥ cStar.ofLp + K *ᵥ (fun i ↦ y i * lamStar i) = 0 ∧
        ⟪WithLp.toLp 2 y, lamStar⟫_ℝ = 0 ∧
        L0KsvmSplitFeasible K y cStar bStar uStar ∧
        ∃ v ∈ VariationalAnalysis.innerLimitingSubdiff
            (fun u ↦ (vecL01HingeLoss u : EReal)) uStar,
          C • v + lamStar = 0) :=
  rfl

/-- Simp characterization of `IsKKTPointWith`. -/
@[simp, grind =]
theorem isKKTPointWith_iff {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ} {C : ℝ}
    {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} :
    IsKKTPointWith K y C cStar bStar uStar lamStar ↔
      K *ᵥ cStar.ofLp + K *ᵥ (fun i ↦ y i * lamStar i) = 0 ∧
        ⟪WithLp.toLp 2 y, lamStar⟫_ℝ = 0 ∧
        L0KsvmSplitFeasible K y cStar bStar uStar ∧
        ∃ v ∈ VariationalAnalysis.innerLimitingSubdiff
            (fun u ↦ (vecL01HingeLoss u : EReal)) uStar,
          C • v + lamStar = 0 :=
  Iff.rfl

/-- Explicit coordinate characterization of `IsKKTPointWith` when `0 < C`. -/
theorem isKKTPointWith_iff_coords {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {C : ℝ} (hC : 0 < C) {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} :
    IsKKTPointWith K y C cStar bStar uStar lamStar ↔
      K *ᵥ cStar.ofLp + K *ᵥ (fun i ↦ y i * lamStar i) = 0 ∧
        ⟪WithLp.toLp 2 y, lamStar⟫_ℝ = 0 ∧
        L0KsvmSplitFeasible K y cStar bStar uStar ∧
        ∀ i : Fin m, (uStar i = 0 → lamStar i ≤ 0) ∧ (uStar i ≠ 0 → lamStar i = 0) := by
  rw [isKKTPointWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hv_sub, hv_eq⟩ i
    have hv_coords := (mem_innerLimitingSubdiff_vecL01HingeLoss_iff uStar v).mp hv_sub i
    have hvi : C * v i + lamStar i = 0 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) hv_eq
    refine ⟨fun hu0 ↦ ?_, fun hune ↦ ?_⟩
    · have hv_nonneg : 0 ≤ v i := hv_coords.1 hu0
      nlinarith
    · have hv0 : v i = 0 := hv_coords.2 hune
      rw [hv0, mul_zero, zero_add] at hvi
      exact hvi
  · intro hlam
    refine ⟨(-C⁻¹) • lamStar,
      (mem_innerLimitingSubdiff_vecL01HingeLoss_iff uStar ((-C⁻¹) • lamStar)).mpr fun i ↦ ?_, ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, neg_mul]
      refine ⟨fun hu0 ↦ ?_, fun hune ↦ ?_⟩
      · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hC.le)
          ((hlam i).1 hu0))
      · rw [(hlam i).2 hune, mul_zero, neg_zero]
    · rw [smul_smul, mul_neg, mul_inv_cancel₀ hC.ne', neg_one_smul, neg_add_cancel]

/-- A triple `(cStar, bStar, uStar)` is a KKT point of $\ell_0$-KSVM if there exists a
multiplier `lamStar` satisfying `IsKKTPointWith K y C cStar bStar uStar lamStar`. -/
@[expose] def IsKKTPoint {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (C : ℝ)
    (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ)
    (uStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ lamStar, IsKKTPointWith K y C cStar bStar uStar lamStar

/-- Definitional unfolding of `IsKKTPoint`. -/
theorem isKKTPoint_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (C : ℝ)
    (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ)
    (uStar : EuclideanSpace ℝ (Fin m)) :
    IsKKTPoint K y C cStar bStar uStar =
      ∃ lamStar, IsKKTPointWith K y C cStar bStar uStar lamStar :=
  rfl

/-- Existential characterization of `IsKKTPoint`. -/
@[simp, grind =]
theorem isKKTPoint_iff {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ} {C : ℝ}
    {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar : EuclideanSpace ℝ (Fin m)} :
    IsKKTPoint K y C cStar bStar uStar ↔
      ∃ lamStar, IsKKTPointWith K y C cStar bStar uStar lamStar :=
  Iff.rfl

end KKTPoints

/-! ### Proximal operator of the vector $\ell_0$-norm hinge loss -/

section ProximalOperator

/-- Proximal subproblem objective
$v \mapsto C L_{0/1}(v) + \frac{1}{2\gamma}\|v - \eta\|^2$ defining
`l01ProxSet γ C η`. -/
@[expose] def l01ProxObj {m : ℕ} (γ C : ℝ) (η v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  C * vecL01HingeLoss v + (1 / (2 * γ)) * ‖v - η‖ ^ 2

/-- Definitional unfolding of `l01ProxObj`. -/
theorem l01ProxObj_def {m : ℕ} (γ C : ℝ) (η v : EuclideanSpace ℝ (Fin m)) :
    l01ProxObj γ C η v = C * vecL01HingeLoss v + (1 / (2 * γ)) * ‖v - η‖ ^ 2 :=
  rfl

/-- Evaluation formula for `l01ProxObj`. -/
@[simp, grind =]
theorem l01ProxObj_apply {m : ℕ} (γ C : ℝ) (η v : EuclideanSpace ℝ (Fin m)) :
    l01ProxObj γ C η v = C * vecL01HingeLoss v + (1 / (2 * γ)) * ‖v - η‖ ^ 2 :=
  rfl

/-- Set-valued $L_{0/1}$ proximal operator consisting of all global minimizers of
`l01ProxObj γ C η` over `EuclideanSpace ℝ (Fin m)`. -/
@[expose] def l01ProxSet {m : ℕ} (γ C : ℝ) (η : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {v | IsMinOn (l01ProxObj γ C η) Set.univ v}

/-- Definitional unfolding of `l01ProxSet`. -/
theorem l01ProxSet_def {m : ℕ} (γ C : ℝ) (η : EuclideanSpace ℝ (Fin m)) :
    l01ProxSet γ C η = {v | IsMinOn (l01ProxObj γ C η) Set.univ v} :=
  rfl

/-- Membership characterization for `l01ProxSet`. -/
@[simp, grind =]
theorem mem_l01ProxSet_iff {m : ℕ} {γ C : ℝ} {η v : EuclideanSpace ℝ (Fin m)} :
    v ∈ l01ProxSet γ C η ↔ IsMinOn (l01ProxObj γ C η) Set.univ v :=
  Iff.rfl

/-- Scalar coordinate proximal objective
$t \mapsto C \ell_{0/1}(t) + \frac{1}{2\gamma}(t - a)^2$. -/
private def scalarProxObj (γ C a t : ℝ) : ℝ :=
  C * l01HingeLoss t + (1 / (2 * γ)) * (t - a) ^ 2

private theorem l01ProxObj_eq_sum {m : ℕ} (γ C : ℝ) (η v : EuclideanSpace ℝ (Fin m)) :
    l01ProxObj γ C η v = ∑ i : Fin m, scalarProxObj γ C (η i) (v i) := by
  rw [l01ProxObj_apply, vecL01HingeLoss_def, PiLp.norm_sq_eq_of_L2, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [scalarProxObj, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private theorem scalarProxObj_le_iff {γ C a t : ℝ} (hγ : 0 < γ) (hC : 0 < C) :
    (∀ s : ℝ, scalarProxObj γ C a t ≤ scalarProxObj γ C a s) ↔
      (0 < a ∧ a < Real.sqrt (2 * γ * C) → t = 0) ∧
        (a = Real.sqrt (2 * γ * C) → t = 0 ∨ t = a) ∧
        (¬ (0 < a ∧ a ≤ Real.sqrt (2 * γ * C)) → t = a) := by
  have h2γ : 0 < 2 * γ := by positivity
  have h2γC : 0 < 2 * γ * C := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * γ * C) := Real.sqrt_pos.mpr h2γC
  constructor
  · intro hmin
    have h0 : scalarProxObj γ C a t ≤ scalarProxObj γ C a 0 := hmin 0
    have ha : scalarProxObj γ C a t ≤ scalarProxObj γ C a a := hmin a
    simp only [scalarProxObj, l01HingeLoss_zero, mul_zero, zero_sub, even_two, Even.neg_pow,
      zero_add, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      at h0 ha
    refine ⟨fun ⟨ha_pos, ha_lt⟩ ↦ ?_, fun ha_eq ↦ ?_, fun hnot ↦ ?_⟩
    · have ha_sq : a ^ 2 < 2 * γ * C := by
        have h := pow_lt_pow_left₀ ha_lt ha_pos.le (by decide : 2 ≠ 0)
        rwa [Real.sq_sqrt h2γC.le] at h
      by_contra ht0
      rcases lt_trichotomy t 0 with ht_neg | ht_zero | ht_pos
      · have hle : C * l01HingeLoss t = 0 := by rw [l01HingeLoss_of_nonpos ht_neg.le, mul_zero]
        rw [hle, zero_add] at h0
        have hmul := mul_le_mul_of_nonneg_left h0 h2γ.le
        have hcancel : (2 * γ) * ((1 / (2 * γ)) * (t - a) ^ 2) = (t - a) ^ 2 := by
          field_simp [h2γ.ne']
        have hcancel2 : (2 * γ) * ((1 / (2 * γ)) * a ^ 2) = a ^ 2 := by
          field_simp [h2γ.ne']
        rw [hcancel, hcancel2] at hmul
        nlinarith
      · exact ht0 ht_zero
      · have h1 : C * l01HingeLoss t = C := by rw [l01HingeLoss_of_pos ht_pos, mul_one]
        rw [h1] at h0
        have hnonneg : 0 ≤ (1 / (2 * γ)) * (t - a) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left (by linarith : C ≤ (1 / (2 * γ)) * a ^ 2) h2γ.le
        have hcancel : (2 * γ) * ((1 / (2 * γ)) * a ^ 2) = a ^ 2 := by
          field_simp [h2γ.ne']
        rw [hcancel] at hmul
        linarith
    · have ha_pos : 0 < a := ha_eq ▸ hsqrt_pos
      have ha_sq : a ^ 2 = 2 * γ * C := by
        rw [ha_eq]
        exact Real.sq_sqrt h2γC.le
      rcases lt_trichotomy t 0 with ht_neg | ht_zero | ht_pos
      · have h1 : C * l01HingeLoss t = 0 := by rw [l01HingeLoss_of_nonpos ht_neg.le, mul_zero]
        rw [h1, zero_add] at h0
        have hmul := mul_le_mul_of_nonneg_left h0 h2γ.le
        have hcancel : (2 * γ) * ((1 / (2 * γ)) * (t - a) ^ 2) = (t - a) ^ 2 := by
          field_simp [h2γ.ne']
        have hcancel2 : (2 * γ) * ((1 / (2 * γ)) * a ^ 2) = a ^ 2 := by
          field_simp [h2γ.ne']
        rw [hcancel, hcancel2] at hmul
        nlinarith
      · exact Or.inl ht_zero
      · have h1 : C * l01HingeLoss t = C := by rw [l01HingeLoss_of_pos ht_pos, mul_one]
        have h2 : C * l01HingeLoss a = C := by rw [l01HingeLoss_of_pos ha_pos, mul_one]
        rw [h1, h2] at ha
        have hnonneg : 0 ≤ (1 / (2 * γ)) * (t - a) ^ 2 := by positivity
        have hle0 : (1 / (2 * γ)) * (t - a) ^ 2 = 0 := by linarith
        have hsq0 : (t - a) ^ 2 = 0 := (mul_eq_zero.mp hle0).resolve_left (by positivity)
        exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    · by_cases ha_pos : 0 < a
      · have hgt : Real.sqrt (2 * γ * C) < a := by
          by_contra hle
          exact hnot ⟨ha_pos, not_lt.mp hle⟩
        have ha_sq : 2 * γ * C < a ^ 2 := by
          have hlt := pow_lt_pow_left₀ hgt hsqrt_pos.le (by decide : 2 ≠ 0)
          rwa [Real.sq_sqrt h2γC.le] at hlt
        have h1 : C * l01HingeLoss a = C := by rw [l01HingeLoss_of_pos ha_pos, mul_one]
        rw [h1] at ha
        rcases le_or_gt t 0 with ht_le | ht_pos
        · have h2 : C * l01HingeLoss t = 0 := by rw [l01HingeLoss_of_nonpos ht_le, mul_zero]
          rw [h2, zero_add] at ha
          have hmul := mul_le_mul_of_nonneg_left ha h2γ.le
          have hcancel : (2 * γ) * ((1 / (2 * γ)) * (t - a) ^ 2) = (t - a) ^ 2 := by
            field_simp [h2γ.ne']
          rw [hcancel] at hmul
          have hsq_a : a ^ 2 ≤ (t - a) ^ 2 := by nlinarith
          linarith
        · have h2 : C * l01HingeLoss t = C := by rw [l01HingeLoss_of_pos ht_pos, mul_one]
          rw [h2] at ha
          have hnonneg : 0 ≤ (1 / (2 * γ)) * (t - a) ^ 2 := by positivity
          have hle0 : (1 / (2 * γ)) * (t - a) ^ 2 = 0 := by linarith
          have hsq0 : (t - a) ^ 2 = 0 := (mul_eq_zero.mp hle0).resolve_left (by positivity)
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      · have ha_le : a ≤ 0 := not_lt.mp ha_pos
        have h1 : C * l01HingeLoss a = 0 := by rw [l01HingeLoss_of_nonpos ha_le, mul_zero]
        rw [h1] at ha
        have hloss_nonneg : 0 ≤ C * l01HingeLoss t := mul_nonneg hC.le (l01HingeLoss_nonneg t)
        have hsq_nonneg : 0 ≤ (1 / (2 * γ)) * (t - a) ^ 2 := by positivity
        have hle0 : (1 / (2 * γ)) * (t - a) ^ 2 = 0 := by linarith
        have hsq0 : (t - a) ^ 2 = 0 := (mul_eq_zero.mp hle0).resolve_left (by positivity)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro ⟨h1, h2, h3⟩ s
    rcases lt_trichotomy a (Real.sqrt (2 * γ * C)) with ha_lt | ha_eq | ha_gt
    · by_cases ha_pos : 0 < a
      · rw [h1 ⟨ha_pos, ha_lt⟩]
        have ha_sq : a ^ 2 < 2 * γ * C := by
          have hlt := pow_lt_pow_left₀ ha_lt ha_pos.le (by decide : 2 ≠ 0)
          rwa [Real.sq_sqrt h2γC.le] at hlt
        simp only [scalarProxObj, l01HingeLoss_zero, mul_zero, zero_sub, even_two, Even.neg_pow,
          zero_add]
        rcases le_or_gt s 0 with hs_le | hs_pos
        · rw [l01HingeLoss_of_nonpos hs_le, mul_zero, zero_add]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
        · rw [l01HingeLoss_of_pos hs_pos, mul_one]
          have hnonneg : 0 ≤ (1 / (2 * γ)) * (s - a) ^ 2 := by positivity
          have hle_C : (1 / (2 * γ)) * a ^ 2 ≤ C := by
            rw [one_div_mul_eq_div, div_le_iff₀ h2γ]
            linarith
          linarith
      · rw [h3 (fun h ↦ ha_pos h.1)]
        have ha_le : a ≤ 0 := not_lt.mp ha_pos
        simp only [scalarProxObj, l01HingeLoss_of_nonpos ha_le, mul_zero, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        exact add_nonneg (mul_nonneg hC.le (l01HingeLoss_nonneg s)) (by positivity)
    · have ha_pos : 0 < a := ha_eq ▸ hsqrt_pos
      have ha_sq : a ^ 2 = 2 * γ * C := by
        rw [ha_eq]
        exact Real.sq_sqrt h2γC.le
      have hval_eq : (1 / (2 * γ)) * a ^ 2 = C := by
        rw [one_div_mul_eq_div, div_eq_iff h2γ.ne']
        linarith
      have ht_val : scalarProxObj γ C a t = C := by
        rcases h2 ha_eq with rfl | rfl
        · simp only [scalarProxObj, l01HingeLoss_zero, mul_zero, zero_sub, even_two, Even.neg_pow,
            zero_add, hval_eq]
        · simp [scalarProxObj, l01HingeLoss_of_pos ha_pos]
      rw [ht_val]
      rcases le_or_gt s 0 with hs_le | hs_pos
      · simp only [scalarProxObj, l01HingeLoss_of_nonpos hs_le, mul_zero, zero_add, ← hval_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith
      · simp only [scalarProxObj, l01HingeLoss_of_pos hs_pos, mul_one]
        linarith [show (0 : ℝ) ≤ (1 / (2 * γ)) * (s - a) ^ 2 by positivity]
    · have ha_pos : 0 < a := hsqrt_pos.trans ha_gt
      rw [h3 (fun h ↦ ha_gt.not_ge h.2)]
      have ha_sq : 2 * γ * C < a ^ 2 := by
        have hlt := pow_lt_pow_left₀ ha_gt hsqrt_pos.le (by decide : 2 ≠ 0)
        rwa [Real.sq_sqrt h2γC.le] at hlt
      simp only [scalarProxObj, l01HingeLoss_of_pos ha_pos, mul_one, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rcases le_or_gt s 0 with hs_le | hs_pos
      · simp only [l01HingeLoss_of_nonpos hs_le, mul_zero, zero_add]
        have hC_le : C ≤ (1 / (2 * γ)) * a ^ 2 := by
          rw [one_div_mul_eq_div, le_div_iff₀ h2γ]
          linarith
        have ha_le_sq : (1 / (2 * γ)) * a ^ 2 ≤ (1 / (2 * γ)) * (s - a) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
        linarith
      · simp only [l01HingeLoss_of_pos hs_pos, mul_one]
        linarith [show (0 : ℝ) ≤ (1 / (2 * γ)) * (s - a) ^ 2 by positivity]

/-- Closed-form coordinate characterization of `l01ProxSet γ C η` for `0 < γ` and `0 < C`. -/
theorem mem_l01ProxSet_iff_coords {m : ℕ} {γ C : ℝ} (hγ : 0 < γ) (hC : 0 < C)
    {η v : EuclideanSpace ℝ (Fin m)} :
    v ∈ l01ProxSet γ C η ↔
      ∀ i : Fin m,
        (0 < η i ∧ η i < Real.sqrt (2 * γ * C) → v i = 0) ∧
          (η i = Real.sqrt (2 * γ * C) → v i = 0 ∨ v i = η i) ∧
          (¬ (0 < η i ∧ η i ≤ Real.sqrt (2 * γ * C)) → v i = η i) := by
  rw [mem_l01ProxSet_iff]
  simp only [IsMinOn, IsMinFilter, eventually_principal, Set.mem_univ, forall_true_left]
  simp_rw [← scalarProxObj_le_iff hγ hC]
  constructor
  · intro hv i s
    let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Function.update v.ofLp i s)
    have hle := hv w
    rw [l01ProxObj_eq_sum, l01ProxObj_eq_sum] at hle
    have hsplit_v := Finset.add_sum_erase Finset.univ
      (fun j : Fin m ↦ scalarProxObj γ C (η j) (v j)) (Finset.mem_univ i)
    have hsplit_w := Finset.add_sum_erase Finset.univ
      (fun j : Fin m ↦ scalarProxObj γ C (η j) (w j)) (Finset.mem_univ i)
    have hrest : ∑ j ∈ Finset.univ.erase i, scalarProxObj γ C (η j) (w j) =
        ∑ j ∈ Finset.univ.erase i, scalarProxObj γ C (η j) (v j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [w, Function.update_of_ne hji]
    have hwi : w i = s := by simp [w]
    rw [← hsplit_v, ← hsplit_w, hrest, hwi] at hle
    linarith
  · intro hcoord w
    rw [l01ProxObj_eq_sum, l01ProxObj_eq_sum]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i (w i)

/-- Single-valued tie-broken $L_{0/1}$ proximal operator selecting `0` on the tie boundary
$\eta_i = \sqrt{2\gamma C}$. -/
@[expose] def l01Prox {m : ℕ} (γ C : ℝ) (η : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ if 0 < η i ∧ η i ≤ Real.sqrt (2 * γ * C) then 0 else η i

/-- Definitional unfolding of `l01Prox`. -/
theorem l01Prox_def {m : ℕ} (γ C : ℝ) (η : EuclideanSpace ℝ (Fin m)) :
    l01Prox γ C η =
      WithLp.toLp 2 fun i ↦ if 0 < η i ∧ η i ≤ Real.sqrt (2 * γ * C) then 0 else η i :=
  rfl

/-- Coordinate evaluation formula for `l01Prox`. -/
@[simp, grind =]
theorem l01Prox_apply {m : ℕ} (γ C : ℝ) (η : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    l01Prox γ C η i = if 0 < η i ∧ η i ≤ Real.sqrt (2 * γ * C) then 0 else η i :=
  rfl

/-- Coordinate evaluation of `l01Prox` in the active thresholding region. -/
theorem l01Prox_of_pos_le {m : ℕ} {γ C : ℝ} {η : EuclideanSpace ℝ (Fin m)} {i : Fin m}
    (hpos : 0 < η i) (hle : η i ≤ Real.sqrt (2 * γ * C)) :
    l01Prox γ C η i = 0 := by
  simp [hpos, hle]

/-- Coordinate evaluation of `l01Prox` outside the active thresholding region. -/
theorem l01Prox_of_not_pos_le {m : ℕ} {γ C : ℝ} {η : EuclideanSpace ℝ (Fin m)} {i : Fin m}
    (hnot : ¬ (0 < η i ∧ η i ≤ Real.sqrt (2 * γ * C))) :
    l01Prox γ C η i = η i := by
  simp [hnot]

/-- The tie-broken single-valued operator `l01Prox γ C η` always belongs to `l01ProxSet γ C η`
for `0 < γ` and `0 < C`. -/
theorem l01Prox_mem_l01ProxSet {m : ℕ} {γ C : ℝ} (hγ : 0 < γ) (hC : 0 < C)
    (η : EuclideanSpace ℝ (Fin m)) :
    l01Prox γ C η ∈ l01ProxSet γ C η := by
  rw [mem_l01ProxSet_iff_coords hγ hC]
  intro i
  rw [l01Prox_apply]
  refine ⟨fun ⟨hpos, hlt⟩ ↦ ?_, fun heq ↦ ?_, fun hnot ↦ ?_⟩
  · simp [hpos, hlt.le]
  · have hpos : 0 < η i := heq ▸ Real.sqrt_pos.mpr (by positivity)
    exact Or.inl (by simp [hpos, heq.le])
  · simp [hnot]

end ProximalOperator

/-! ### Proximal stationary points and equivalence with KKT points -/

section ProximalStationaryPoints

/-- Proximal stationary point system with explicit Lagrange multiplier `lamStar` and step-size
parameter `γ`. -/
@[expose] def IsProximalStationaryPointWith {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C : ℝ) (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ)
    (uStar lamStar : EuclideanSpace ℝ (Fin m)) (γ : ℝ) : Prop :=
  0 < γ ∧
    K *ᵥ cStar.ofLp + K *ᵥ (fun i ↦ y i * lamStar i) = 0 ∧
    ⟪WithLp.toLp 2 y, lamStar⟫_ℝ = 0 ∧
    L0KsvmSplitFeasible K y cStar bStar uStar ∧
    l01Prox γ C (uStar - γ • lamStar) = uStar

/-- Definitional unfolding of `IsProximalStationaryPointWith`. -/
theorem isProximalStationaryPointWith_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (C : ℝ) (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ)
    (uStar lamStar : EuclideanSpace ℝ (Fin m)) (γ : ℝ) :
    IsProximalStationaryPointWith K y C cStar bStar uStar lamStar γ =
      (0 < γ ∧
        K *ᵥ cStar.ofLp + K *ᵥ (fun i ↦ y i * lamStar i) = 0 ∧
        ⟪WithLp.toLp 2 y, lamStar⟫_ℝ = 0 ∧
        L0KsvmSplitFeasible K y cStar bStar uStar ∧
        l01Prox γ C (uStar - γ • lamStar) = uStar) :=
  rfl

/-- Simp characterization of `IsProximalStationaryPointWith`. -/
@[simp, grind =]
theorem isProximalStationaryPointWith_iff {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    {y : Fin m → ℝ} {C : ℝ} {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} {γ : ℝ} :
    IsProximalStationaryPointWith K y C cStar bStar uStar lamStar γ ↔
      0 < γ ∧
        K *ᵥ cStar.ofLp + K *ᵥ (fun i ↦ y i * lamStar i) = 0 ∧
        ⟪WithLp.toLp 2 y, lamStar⟫_ℝ = 0 ∧
        L0KsvmSplitFeasible K y cStar bStar uStar ∧
        l01Prox γ C (uStar - γ • lamStar) = uStar :=
  Iff.rfl

/-- A triple `(cStar, bStar, uStar)` is a proximal stationary point of $\ell_0$-KSVM if there
exist a multiplier `lamStar` and a step size `γ` satisfying
`IsProximalStationaryPointWith K y C cStar bStar uStar lamStar γ`. -/
@[expose] def IsProximalStationaryPoint {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C : ℝ) (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ)
    (uStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ lamStar γ, IsProximalStationaryPointWith K y C cStar bStar uStar lamStar γ

/-- Definitional unfolding of `IsProximalStationaryPoint`. -/
theorem isProximalStationaryPoint_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (C : ℝ) (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ)
    (uStar : EuclideanSpace ℝ (Fin m)) :
    IsProximalStationaryPoint K y C cStar bStar uStar =
      ∃ lamStar γ, IsProximalStationaryPointWith K y C cStar bStar uStar lamStar γ :=
  rfl

/-- Existential characterization of `IsProximalStationaryPoint`. -/
@[simp, grind =]
theorem isProximalStationaryPoint_iff {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    {y : Fin m → ℝ} {C : ℝ} {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar : EuclideanSpace ℝ (Fin m)} :
    IsProximalStationaryPoint K y C cStar bStar uStar ↔
      ∃ lamStar γ, IsProximalStationaryPointWith K y C cStar bStar uStar lamStar γ :=
  Iff.rfl

/-- Set-valued proximal stationary point system using the set-valued proximal map `l01ProxSet`. -/
@[expose] def IsSetProximalStationaryPointWith {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (C : ℝ) (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ)
    (uStar lamStar : EuclideanSpace ℝ (Fin m)) (γ : ℝ) : Prop :=
  0 < γ ∧
    K *ᵥ cStar.ofLp + K *ᵥ (fun i ↦ y i * lamStar i) = 0 ∧
    ⟪WithLp.toLp 2 y, lamStar⟫_ℝ = 0 ∧
    L0KsvmSplitFeasible K y cStar bStar uStar ∧
    uStar ∈ l01ProxSet γ C (uStar - γ • lamStar)

/-- Definitional unfolding of `IsSetProximalStationaryPointWith`. -/
theorem isSetProximalStationaryPointWith_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (C : ℝ) (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ)
    (uStar lamStar : EuclideanSpace ℝ (Fin m)) (γ : ℝ) :
    IsSetProximalStationaryPointWith K y C cStar bStar uStar lamStar γ =
      (0 < γ ∧
        K *ᵥ cStar.ofLp + K *ᵥ (fun i ↦ y i * lamStar i) = 0 ∧
        ⟪WithLp.toLp 2 y, lamStar⟫_ℝ = 0 ∧
        L0KsvmSplitFeasible K y cStar bStar uStar ∧
        uStar ∈ l01ProxSet γ C (uStar - γ • lamStar)) :=
  rfl

/-- Simp characterization of `IsSetProximalStationaryPointWith`. -/
@[simp, grind =]
theorem isSetProximalStationaryPointWith_iff {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    {y : Fin m → ℝ} {C : ℝ} {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} {γ : ℝ} :
    IsSetProximalStationaryPointWith K y C cStar bStar uStar lamStar γ ↔
      0 < γ ∧
        K *ᵥ cStar.ofLp + K *ᵥ (fun i ↦ y i * lamStar i) = 0 ∧
        ⟪WithLp.toLp 2 y, lamStar⟫_ℝ = 0 ∧
        L0KsvmSplitFeasible K y cStar bStar uStar ∧
        uStar ∈ l01ProxSet γ C (uStar - γ • lamStar) :=
  Iff.rfl

/-- Set-valued proximal stationary point predicate. -/
@[expose] def IsSetProximalStationaryPoint {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (C : ℝ) (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ)
    (uStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ lamStar γ, IsSetProximalStationaryPointWith K y C cStar bStar uStar lamStar γ

/-- Definitional unfolding of `IsSetProximalStationaryPoint`. -/
theorem isSetProximalStationaryPoint_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (C : ℝ) (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ)
    (uStar : EuclideanSpace ℝ (Fin m)) :
    IsSetProximalStationaryPoint K y C cStar bStar uStar =
      ∃ lamStar γ, IsSetProximalStationaryPointWith K y C cStar bStar uStar lamStar γ :=
  rfl

/-- Existential characterization of `IsSetProximalStationaryPoint`. -/
@[simp, grind =]
theorem isSetProximalStationaryPoint_iff {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    {y : Fin m → ℝ} {C : ℝ} {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar : EuclideanSpace ℝ (Fin m)} :
    IsSetProximalStationaryPoint K y C cStar bStar uStar ↔
      ∃ lamStar γ, IsSetProximalStationaryPointWith K y C cStar bStar uStar lamStar γ :=
  Iff.rfl

/-- Any single-valued proximal stationary point is also a set-valued proximal stationary
point for `0 < C`. -/
theorem IsProximalStationaryPointWith.to_set {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    {y : Fin m → ℝ} {C : ℝ} (hC : 0 < C) {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} {γ : ℝ}
    (h : IsProximalStationaryPointWith K y C cStar bStar uStar lamStar γ) :
    IsSetProximalStationaryPointWith K y C cStar bStar uStar lamStar γ := by
  rcases h with ⟨hγ, h1, h2, h3, h4⟩
  have hmem := l01Prox_mem_l01ProxSet hγ hC (uStar - γ • lamStar)
  rw [h4] at hmem
  exact ⟨hγ, h1, h2, h3, hmem⟩

/-- Exact characterization of fixed-step-size set-valued proximal stationarity in terms of
KKT stationarity and the non-convexity threshold bounds on `γ`. -/
theorem isSetProximalStationaryPointWith_iff_isKKTPointWith {m : ℕ}
    {K : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ} {C : ℝ} (hC : 0 < C)
    {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} {γ : ℝ} (hγ : 0 < γ) :
    IsSetProximalStationaryPointWith K y C cStar bStar uStar lamStar γ ↔
      IsKKTPointWith K y C cStar bStar uStar lamStar ∧
        (∀ i : Fin m, uStar i = 0 → γ * (lamStar i) ^ 2 ≤ 2 * C) ∧
        (∀ i : Fin m, 0 < uStar i → 2 * γ * C ≤ (uStar i) ^ 2) := by
  rw [isSetProximalStationaryPointWith_iff, isKKTPointWith_iff_coords hC,
    mem_l01ProxSet_iff_coords hγ hC]
  have h2γC : 0 < 2 * γ * C := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * γ * C) := Real.sqrt_pos.mpr h2γC
  constructor
  · rintro ⟨_, h1, h2, h3, hprox⟩
    refine ⟨⟨h1, h2, h3, fun i ↦ ?_⟩, fun i hu0 ↦ ?_, fun i hupos ↦ ?_⟩
    · rcases hprox i with ⟨h1', h2', h3'⟩
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1' h2' h3'
      refine ⟨fun hu0 ↦ ?_, fun hune ↦ ?_⟩
      · by_contra hgt
        push Not at hgt
        have hneg : uStar i - γ * lamStar i < 0 := by rw [hu0, zero_sub]; nlinarith
        have heq := h3' (fun h ↦ hneg.not_gt h.1)
        linarith
      · by_cases hcond : 0 < uStar i - γ * lamStar i ∧
            uStar i - γ * lamStar i ≤ Real.sqrt (2 * γ * C)
        · rcases lt_or_eq_of_le hcond.2 with hlt | heq
          · exact absurd (h1' ⟨hcond.1, hlt⟩) hune
          · rcases h2' heq with hu0 | hueq
            · exact absurd hu0 hune
            · have hmul0 : γ * lamStar i = 0 := by linarith
              exact (mul_eq_zero.mp hmul0).resolve_left hγ.ne'
        · have hueq := h3' hcond
          have hmul0 : γ * lamStar i = 0 := by linarith
          exact (mul_eq_zero.mp hmul0).resolve_left hγ.ne'
    · rcases hprox i with ⟨_, _, h3'⟩
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hu0, zero_sub] at h3'
      by_cases hneg : -(γ * lamStar i) ≤ 0
      · have hnot : ¬ (0 < -(γ * lamStar i) ∧ -(γ * lamStar i) ≤ Real.sqrt (2 * γ * C)) :=
          fun h ↦ hneg.not_gt h.1
        have h0 : (0 : ℝ) = -(γ * lamStar i) := h3' hnot
        have hlam0 : lamStar i = 0 := by nlinarith
        rw [hlam0, sq, mul_zero, mul_zero]
        exact (by positivity : (0 : ℝ) ≤ 2 * C)
      · have hpos : 0 < -(γ * lamStar i) := lt_of_not_ge hneg
        have hle : -(γ * lamStar i) ≤ Real.sqrt (2 * γ * C) := by
          by_contra hgt
          have hnot : ¬ (0 < -(γ * lamStar i) ∧ -(γ * lamStar i) ≤ Real.sqrt (2 * γ * C)) :=
            fun h ↦ hgt h.2
          have h0 : (0 : ℝ) = -(γ * lamStar i) := h3' hnot
          linarith
        have hsq := pow_le_pow_left₀ hpos.le hle 2
        rw [Real.sq_sqrt h2γC.le] at hsq
        have hsq_eq : (-(γ * lamStar i)) ^ 2 = γ * (γ * (lamStar i) ^ 2) := by ring
        rw [hsq_eq] at hsq
        nlinarith
    · rcases hprox i with ⟨h1', _, _⟩
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1'
      have hlam0 : lamStar i = 0 := by
        by_contra hne
        rcases hprox i with ⟨h1'', h2'', h3''⟩
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1'' h2'' h3''
        by_cases hcond : 0 < uStar i - γ * lamStar i ∧
            uStar i - γ * lamStar i ≤ Real.sqrt (2 * γ * C)
        · rcases lt_or_eq_of_le hcond.2 with hlt | heq
          · exact hupos.ne' (h1'' ⟨hcond.1, hlt⟩)
          · rcases h2'' heq with hu0 | hueq
            · exact hupos.ne' hu0
            · exact hne ((mul_eq_zero.mp (by linarith : γ * lamStar i = 0)).resolve_left hγ.ne')
        · have hueq := h3'' hcond
          exact hne ((mul_eq_zero.mp (by linarith : γ * lamStar i = 0)).resolve_left hγ.ne')
      rw [hlam0, mul_zero, sub_zero] at h1'
      have hge : Real.sqrt (2 * γ * C) ≤ uStar i := by
        by_contra hlt
        exact hupos.ne' (h1' ⟨hupos, not_le.mp hlt⟩)
      have hsq := pow_le_pow_left₀ hsqrt_pos.le hge 2
      rwa [Real.sq_sqrt h2γC.le] at hsq
  · rintro ⟨⟨h1, h2, h3, hlam⟩, hbd0, hbdPos⟩
    refine ⟨hγ, h1, h2, h3, fun i ↦ ?_⟩
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rcases lt_trichotomy (uStar i) 0 with hu_neg | hu_zero | hu_pos
    · have hlam0 : lamStar i = 0 := (hlam i).2 hu_neg.ne
      rw [hlam0, mul_zero, sub_zero]
      refine ⟨fun ⟨hpos, _⟩ ↦ absurd hpos hu_neg.not_gt,
        fun heq ↦ absurd heq (hu_neg.trans hsqrt_pos).ne, fun _ ↦ rfl⟩
    · have hlam_le : lamStar i ≤ 0 := (hlam i).1 hu_zero
      rw [hu_zero, zero_sub]
      have hη_nonneg : 0 ≤ -(γ * lamStar i) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hγ.le hlam_le)
      have hη_le : -(γ * lamStar i) ≤ Real.sqrt (2 * γ * C) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hsq_eq : (-(γ * lamStar i)) ^ 2 = γ * (γ * (lamStar i) ^ 2) := by ring
        rw [hsq_eq]
        nlinarith [hbd0 i hu_zero]
      refine ⟨fun _ ↦ rfl, fun _ ↦ Or.inl rfl, fun hnot ↦ ?_⟩
      rcases hη_nonneg.lt_or_eq with hpos | hzero
      · exact absurd ⟨hpos, hη_le⟩ hnot
      · exact hzero
    · have hlam0 : lamStar i = 0 := (hlam i).2 hu_pos.ne'
      rw [hlam0, mul_zero, sub_zero]
      have hη_ge : Real.sqrt (2 * γ * C) ≤ uStar i :=
        (Real.sqrt_le_iff).mpr ⟨hu_pos.le, hbdPos i hu_pos⟩
      refine ⟨fun ⟨_, hlt⟩ ↦ absurd hlt hη_ge.not_gt, fun _ ↦ Or.inr rfl, fun _ ↦ rfl⟩

/-- Any set-valued proximal stationary point is a KKT point for `0 < C`. -/
theorem IsSetProximalStationaryPointWith.to_kkt {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    {y : Fin m → ℝ} {C : ℝ} (hC : 0 < C) {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} {γ : ℝ}
    (h : IsSetProximalStationaryPointWith K y C cStar bStar uStar lamStar γ) :
    IsKKTPointWith K y C cStar bStar uStar lamStar :=
  ((isSetProximalStationaryPointWith_iff_isKKTPointWith hC h.1).mp h).1

/-- Fixed-step-size equivalence between set-valued proximal stationarity and KKT stationarity
under the step-size threshold bounds. -/
theorem isSetProximalStationaryPointWith_iff_isKKTPointWith_of_stepSize {m : ℕ}
    {K : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ} {C : ℝ} (hC : 0 < C)
    {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} {γ : ℝ} (hγ : 0 < γ)
    (hbd0 : ∀ i : Fin m, uStar i = 0 → γ * (lamStar i) ^ 2 ≤ 2 * C)
    (hbdPos : ∀ i : Fin m, 0 < uStar i → 2 * γ * C ≤ (uStar i) ^ 2) :
    IsSetProximalStationaryPointWith K y C cStar bStar uStar lamStar γ ↔
      IsKKTPointWith K y C cStar bStar uStar lamStar := by
  rw [isSetProximalStationaryPointWith_iff_isKKTPointWith hC hγ]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hbd0, hbdPos⟩⟩

/-- Existential equivalence between KKT points and proximal stationary points: for `0 < C`, a
pair `(cStar, bStar, uStar)` with multiplier `lamStar` satisfies `IsProximalStationaryPointWith`
for some `γ` if and only if it satisfies `IsKKTPointWith`. -/
theorem exists_isProximalStationaryPointWith_iff_isKKTPointWith {m : ℕ}
    {K : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ} {C : ℝ} (hC : 0 < C)
    {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} :
    (∃ γ, IsProximalStationaryPointWith K y C cStar bStar uStar lamStar γ) ↔
      IsKKTPointWith K y C cStar bStar uStar lamStar := by
  constructor
  · rintro ⟨γ, hprox⟩
    exact (hprox.to_set hC).to_kkt hC
  · intro hkkt
    rw [isKKTPointWith_iff_coords hC] at hkkt
    rcases hkkt with ⟨h1, h2, h3, h4⟩
    let boundNeg : Fin m → ℝ := fun i ↦ if lamStar i < 0 then 2 * C / (lamStar i) ^ 2 else 1
    let boundPos : Fin m → ℝ := fun i ↦ if 0 < uStar i then (uStar i) ^ 2 / (4 * C) else 1
    let S : Finset ℝ :=
      insert (1 : ℝ) (Finset.univ.image fun i : Fin m ↦ min (boundNeg i) (boundPos i))
    have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
    let γ : ℝ := S.min' hS_ne
    have hγ_pos : 0 < γ := by
      rw [Finset.lt_min'_iff]
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr_img
      · exact zero_lt_one
      · rcases Finset.mem_image.mp hr_img with ⟨i, _, rfl⟩
        refine lt_min ?_ ?_
        · dsimp [boundNeg]
          split_ifs with hlt
          · exact div_pos (by positivity) (sq_pos_of_ne_zero hlt.ne)
          · exact zero_lt_one
        · dsimp [boundPos]
          split_ifs with hpos
          · exact div_pos (sq_pos_of_ne_zero hpos.ne') (by positivity)
          · exact zero_lt_one
    have hγ_le_neg : ∀ i : Fin m, γ ≤ boundNeg i := fun i ↦
      (Finset.min'_le S _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).trans (min_le_left _ _)
    have hγ_le_pos : ∀ i : Fin m, γ ≤ boundPos i := fun i ↦
      (Finset.min'_le S _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).trans (min_le_right _ _)
    refine ⟨γ, hγ_pos, h1, h2, h3, ?_⟩
    let η : EuclideanSpace ℝ (Fin m) := uStar - γ • lamStar
    have hη_coord : ∀ i : Fin m, η i = uStar i - γ * lamStar i := fun i ↦ rfl
    ext i
    change l01Prox γ C η i = uStar i
    rw [l01Prox_apply]
    rcases lt_trichotomy (uStar i) 0 with hu_neg | hu_zero | hu_pos
    · have hlam0 : lamStar i = 0 := (h4 i).2 hu_neg.ne
      have hη_val : η i = uStar i := by rw [hη_coord, hlam0, mul_zero, sub_zero]
      split_ifs with hcond
      · exact absurd (hη_val ▸ hcond.1) hu_neg.not_gt
      · exact hη_val
    · have hlam_le : lamStar i ≤ 0 := (h4 i).1 hu_zero
      rcases eq_or_lt_of_le hlam_le with hlam0 | hlam_lt
      · have hη_val : η i = 0 := by rw [hη_coord, hu_zero, hlam0, mul_zero, sub_zero]
        split_ifs with hcond
        · have hpos0 : 0 < η i := hcond.1
          rw [hη_val] at hpos0
          exact absurd hpos0 (lt_irrefl 0)
        · rw [hη_val, hu_zero]
      · have hη_val : η i = -(γ * lamStar i) := by rw [hη_coord, hu_zero, zero_sub]
        have hpos : 0 < η i := by
          rw [hη_val]
          exact neg_pos.mpr (mul_neg_of_pos_of_neg hγ_pos hlam_lt)
        have hle_bd : γ ≤ 2 * C / (lamStar i) ^ 2 := by
          have hle := hγ_le_neg i
          dsimp [boundNeg] at hle
          split_ifs at hle with hlt
          · exact hle
          · exact absurd hlam_lt hlt
        have hsq_lam : 0 < (lamStar i) ^ 2 := sq_pos_of_ne_zero hlam_lt.ne
        have hmul1 : γ * (lamStar i) ^ 2 ≤ 2 * C := (le_div_iff₀ hsq_lam).mp hle_bd
        have hle_sqrt : η i ≤ Real.sqrt (2 * γ * C) := by
          refine Real.le_sqrt_of_sq_le ?_
          have hsq_eq : (η i) ^ 2 = γ * (γ * (lamStar i) ^ 2) := by rw [hη_val]; ring
          rw [hsq_eq]
          nlinarith
        split_ifs with hcond
        · exact hu_zero.symm
        · exact absurd ⟨hpos, hle_sqrt⟩ hcond
    · have hlam0 : lamStar i = 0 := (h4 i).2 hu_pos.ne'
      have hη_val : η i = uStar i := by rw [hη_coord, hlam0, mul_zero, sub_zero]
      have hle_bd : γ ≤ (uStar i) ^ 2 / (4 * C) := by
        have hle := hγ_le_pos i
        dsimp [boundPos] at hle
        split_ifs at hle with hpos
        · exact hle
        · exact absurd hu_pos hpos
      have h4C : 0 < 4 * C := by positivity
      have hmul1 : γ * (4 * C) ≤ (uStar i) ^ 2 := (le_div_iff₀ h4C).mp hle_bd
      have h2γC_lt : 2 * γ * C < (uStar i) ^ 2 := by nlinarith
      have hsqrt_lt : Real.sqrt (2 * γ * C) < η i := by
        rw [hη_val]
        exact (Real.sqrt_lt' (by positivity)).mpr h2γC_lt
      split_ifs with hcond
      · exact absurd hcond.2 hsqrt_lt.not_ge
      · exact hη_val

/-- Existential equivalence between set-valued proximal stationarity with explicit `γ` and
KKT stationarity. -/
theorem exists_isSetProximalStationaryPointWith_iff_isKKTPointWith {m : ℕ}
    {K : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ} {C : ℝ} (hC : 0 < C)
    {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar lamStar : EuclideanSpace ℝ (Fin m)} :
    (∃ γ, IsSetProximalStationaryPointWith K y C cStar bStar uStar lamStar γ) ↔
      IsKKTPointWith K y C cStar bStar uStar lamStar :=
  ⟨fun ⟨_, h⟩ ↦ h.to_kkt hC, fun hkkt ↦
    let ⟨γ, h⟩ := (exists_isProximalStationaryPointWith_iff_isKKTPointWith hC).mpr hkkt
    ⟨γ, h.to_set hC⟩⟩

/-- Equivalence between proximal stationary points and KKT points: for `0 < C`,
`(cStar, bStar, uStar)` is a proximal stationary point if and only if it is a KKT point. -/
theorem isProximalStationaryPoint_iff_isKKTPoint {m : ℕ}
    {K : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ} {C : ℝ} (hC : 0 < C)
    {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar : EuclideanSpace ℝ (Fin m)} :
    IsProximalStationaryPoint K y C cStar bStar uStar ↔
      IsKKTPoint K y C cStar bStar uStar := by
  rw [isProximalStationaryPoint_iff, isKKTPoint_iff]
  exact exists_congr fun _ ↦ exists_isProximalStationaryPointWith_iff_isKKTPointWith hC

/-- Existential equivalence between set-valued proximal stationary points and KKT points. -/
theorem isSetProximalStationaryPoint_iff_isKKTPoint {m : ℕ}
    {K : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ} {C : ℝ} (hC : 0 < C)
    {cStar : EuclideanSpace ℝ (Fin m)} {bStar : ℝ}
    {uStar : EuclideanSpace ℝ (Fin m)} :
    IsSetProximalStationaryPoint K y C cStar bStar uStar ↔
      IsKKTPoint K y C cStar bStar uStar := by
  rw [isSetProximalStationaryPoint_iff, isKKTPoint_iff]
  exact exists_congr fun _ ↦ exists_isSetProximalStationaryPointWith_iff_isKKTPointWith hC

end ProximalStationaryPoints

/-! ### Equivalence between proximal stationary points and local minimizers -/

section LocalOptimality

/-- Continuous linear operator `c ↦ WithLp.toLp 2 (K *ᵥ c.ofLp)` on
`EuclideanSpace ℝ (Fin m)`. -/
private def matrixMulVecCLM {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ({ toFun := fun c ↦ WithLp.toLp 2 (K *ᵥ c.ofLp)
     map_add' := fun c₁ c₂ ↦ by
       ext i
       simp [Matrix.mulVec_add]
     map_smul' := fun r c ↦ by
       ext i
       simp [Matrix.mulVec_smul] } :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).toContinuousLinearMap

private theorem matrixMulVecCLM_apply {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    matrixMulVecCLM K c i = (K *ᵥ c.ofLp) i :=
  rfl

private theorem inner_matrixMulVecCLM_comm {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    (hK : K.IsSymm) (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, matrixMulVecCLM K v⟫_ℝ = ⟪matrixMulVecCLM K u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matrixMulVecCLM_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hK.apply j i]
  ring

/-- First coordinate projection on `WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)` as a continuous
linear map. -/
private def prodLpFstCLM (m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ({ toFun := fun p ↦ p.fst
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m)).toContinuousLinearMap

private theorem prodLpFstCLM_apply {m : ℕ} (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    prodLpFstCLM m p = p.fst :=
  rfl

/-- Equivalence between proximal stationary points and local minimizers: for a positive
semidefinite matrix `K : Matrix (Fin m) (Fin m) ℝ` (`hK : K.PosSemidef`), label vector
`y : Fin m → ℝ`, and `0 < C`, `(cStar, bStar, uStar)` is a proximal stationary point if and only
if it is feasible (`L0KsvmSplitFeasible K y cStar bStar uStar`) and is a local minimizer of
`l0KsvmSplitObj K C` over the feasible set. -/
theorem isProximalStationaryPoint_iff_isLocalMinOn {m : ℕ}
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosSemidef) (y : Fin m → ℝ)
    {C : ℝ} (hC : 0 < C)
    (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ)
    (uStar : EuclideanSpace ℝ (Fin m)) :
    IsProximalStationaryPoint K y C cStar bStar uStar ↔
      L0KsvmSplitFeasible K y cStar bStar uStar ∧
        IsLocalMinOn
          (fun q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
            l0KsvmSplitObj K C q.1 q.2.2)
          {q | L0KsvmSplitFeasible K y q.1 q.2.1 q.2.2}
          (cStar, bStar, uStar) := by
  have hK_symm : K.IsSymm := hK.isHermitian
  constructor
  · rintro ⟨lamStar, γ, hγ, h1, h2, h3, h4⟩
    refine ⟨h3, ?_⟩
    have hlam : ∀ i : Fin m, (uStar i = 0 → lamStar i ≤ 0) ∧ (uStar i ≠ 0 → lamStar i = 0) :=
      (isKKTPointWith_iff_coords hC).mp
        ((IsProximalStationaryPointWith.to_set hC ⟨hγ, h1, h2, h3, h4⟩).to_kkt hC) |>.2.2.2
    let posSet : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < uStar i
    have hpos_nhds : ∀ᶠ q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) in
        𝓝 (cStar, bStar, uStar), ∀ i ∈ posSet, 0 < q.2.2 i := by
      rw [Filter.eventually_all_finset]
      intro i hi
      have hcont : Continuous fun q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
          q.2.2 i :=
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp
          (continuous_snd.comp continuous_snd)
      have hmem : (cStar, bStar, uStar).2.2 i ∈ Set.Ioi (0 : ℝ) :=
        (Finset.mem_filter.mp hi).2
      exact hcont.continuousAt (isOpen_Ioi.mem_nhds hmem)
    have hquad_cont : Continuous fun q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
        (1 / 2 : ℝ) * (q.1.ofLp ⬝ᵥ K *ᵥ q.1.ofLp) := by
      refine continuous_const.mul ?_
      simp only [dotProduct]
      refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
      have hi1 : Continuous fun q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
          q.1 i :=
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp continuous_fst
      have hi2 : Continuous fun q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
          (K *ᵥ q.1.ofLp) i := by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp continuous_fst)
      exact hi1.mul hi2
    have hquad_nhds : ∀ᶠ q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) in
        𝓝 (cStar, bStar, uStar),
        |(1 / 2 : ℝ) * (q.1.ofLp ⬝ᵥ K *ᵥ q.1.ofLp) -
          (1 / 2 : ℝ) * (cStar.ofLp ⬝ᵥ K *ᵥ cStar.ofLp)| ≤ C := by
      have hball := (hquad_cont.continuousAt (x := (cStar, bStar, uStar)))
        (Metric.closedBall_mem_nhds ((1 / 2 : ℝ) * (cStar.ofLp ⬝ᵥ K *ᵥ cStar.ofLp)) hC)
      filter_upwards [hball] with q hq
      simpa [Real.dist_eq] using hq
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [hpos_nhds, hquad_nhds] with ⟨c, b, u⟩ hpos_u hquad_C hq_feas
    change l0KsvmSplitObj K C cStar uStar ≤ l0KsvmSplitObj K C c u
    simp only [l0KsvmSplitObj_apply]
    have hsub_pos : posSupportSet uStar ⊆ posSupportSet u := by
      intro i hi
      rw [mem_posSupportSet_iff]
      exact hpos_u i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, mem_posSupportSet_iff.mp hi⟩)
    by_cases hcase : ∀ i : Fin m, uStar i = 0 → u i ≤ 0
    · have hcard_le : (posSupportSet uStar).card ≤ (posSupportSet u).card :=
        Finset.card_le_card hsub_pos
      have hhinge_le : C * vecL01HingeLoss uStar ≤ C * vecL01HingeLoss u := by
        rw [vecL01HingeLoss_eq_card_posSupportSet, vecL01HingeLoss_eq_card_posSupportSet]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_le) hC.le
      let d : EuclideanSpace ℝ (Fin m) := c - cStar
      have hquad_id : c.ofLp ⬝ᵥ K *ᵥ c.ofLp - cStar.ofLp ⬝ᵥ K *ᵥ cStar.ofLp =
          d.ofLp ⬝ᵥ K *ᵥ d.ofLp + 2 * (cStar.ofLp ⬝ᵥ K *ᵥ d.ofLp) := by
        have hc_eq : c.ofLp = cStar.ofLp + d.ofLp := by
          ext i
          simp [d]
        rw [hc_eq, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
        have hsym_dot : d.ofLp ⬝ᵥ K *ᵥ cStar.ofLp = cStar.ofLp ⬝ᵥ K *ᵥ d.ofLp := by
          rw [dotProduct_mulVec, ← K.mulVec_transpose d.ofLp, hK_symm.eq, dotProduct_comm]
        rw [hsym_dot]
        ring
      have hd_psd : 0 ≤ d.ofLp ⬝ᵥ K *ᵥ d.ofLp := hK.dotProduct_mulVec_nonneg d.ofLp
      have hlin_nonneg : 0 ≤ cStar.ofLp ⬝ᵥ K *ᵥ d.ofLp := by
        have hsym_dot : cStar.ofLp ⬝ᵥ K *ᵥ d.ofLp = (K *ᵥ cStar.ofLp) ⬝ᵥ d.ofLp := by
          rw [dotProduct_mulVec, ← K.mulVec_transpose cStar.ofLp, hK_symm.eq]
        have hKc : K *ᵥ cStar.ofLp = -(K *ᵥ fun i ↦ y i * lamStar i) :=
          eq_neg_of_add_eq_zero_left h1
        rw [hsym_dot, hKc, neg_dotProduct]
        have hdot_eq : (K *ᵥ fun i ↦ y i * lamStar i) ⬝ᵥ d.ofLp =
            ∑ i : Fin m, lamStar i * (y i * (K *ᵥ d.ofLp) i) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hK_symm.apply j i]
          ring
        have hfeas_diff : ∀ i : Fin m,
            -(y i * (K *ᵥ d.ofLp) i) = (u i - uStar i) + (b - bStar) * y i := by
          intro i
          have hq1 : u i + y i * (K *ᵥ c.ofLp) i + b * y i = 1 :=
            L0KsvmSplitFeasible_iff.mp hq_feas i
          have hq2 : uStar i + y i * (K *ᵥ cStar.ofLp) i + bStar * y i = 1 :=
            L0KsvmSplitFeasible_iff.mp h3 i
          have hmul : (K *ᵥ d.ofLp) i = (K *ᵥ c.ofLp) i - (K *ᵥ cStar.ofLp) i := by
            simp [d, Matrix.mulVec_sub]
          rw [hmul]
          linarith
        rw [hdot_eq, ← Finset.sum_neg_distrib]
        have hsum_split : (∑ i : Fin m, -(lamStar i * (y i * (K *ᵥ d.ofLp) i))) =
            (∑ i : Fin m, lamStar i * (u i - uStar i)) +
              (b - bStar) * ∑ i : Fin m, y i * lamStar i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show -(lamStar i * (y i * (K *ᵥ d.ofLp) i)) =
              lamStar i * (-(y i * (K *ᵥ d.ofLp) i)) by ring, hfeas_diff i]
          ring
        have hy_dot : (∑ i : Fin m, y i * lamStar i) = 0 := by
          simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using h2
        rw [hsum_split, hy_dot, mul_zero, add_zero]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        by_cases hu0 : uStar i = 0
        · rw [hu0, sub_zero]
          exact mul_nonneg_of_nonpos_of_nonpos ((hlam i).1 hu0) (hcase i hu0)
        · rw [(hlam i).2 hu0, zero_mul]
      have hquad_le : (1 / 2 : ℝ) * (cStar.ofLp ⬝ᵥ K *ᵥ cStar.ofLp) ≤
          (1 / 2 : ℝ) * (c.ofLp ⬝ᵥ K *ᵥ c.ofLp) := by
        linarith
      linarith
    · push Not at hcase
      rcases hcase with ⟨i₀, hi₀_zero, hi₀_pos⟩
      have hi₀_mem : i₀ ∈ posSupportSet u := mem_posSupportSet_iff.mpr hi₀_pos
      have hi₀_nmem : i₀ ∉ posSupportSet uStar := by
        rw [mem_posSupportSet_iff, hi₀_zero]
        exact lt_irrefl 0
      have hssub : posSupportSet uStar ⊂ posSupportSet u :=
        Finset.ssubset_iff_of_subset hsub_pos |>.mpr ⟨i₀, hi₀_mem, hi₀_nmem⟩
      have hcard_lt : (posSupportSet uStar).card < (posSupportSet u).card :=
        Finset.card_lt_card hssub
      have hcard_le : ((posSupportSet uStar).card : ℝ) + 1 ≤ ((posSupportSet u).card : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hcard_lt)
      have hhinge_le : C * vecL01HingeLoss uStar + C ≤ C * vecL01HingeLoss u := by
        rw [vecL01HingeLoss_eq_card_posSupportSet, vecL01HingeLoss_eq_card_posSupportSet]
        nlinarith
      have hquad_le : (1 / 2 : ℝ) * (cStar.ofLp ⬝ᵥ K *ᵥ cStar.ofLp) - C ≤
          (1 / 2 : ℝ) * (c.ofLp ⬝ᵥ K *ᵥ c.ofLp) := by
        linarith [(abs_le.mp hquad_C).1]
      linarith
  · rintro ⟨hfeas, hloc⟩
    have hloc_mat : IsLocalMin
        (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ l0KsvmMatrixObj K y C p.1 p.2)
        (cStar, bStar) :=
      (isLocalMin_l0KsvmMatrixObj_iff_isLocalMinOn_l0KsvmSplitObj K y C hfeas).mpr hloc
    let pBar : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) := WithLp.toLp 2 (cStar, bStar)
    let qQuad : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) → ℝ :=
      fun p ↦ (1 / 2 : ℝ) * ⟪prodLpFstCLM m p, matrixMulVecCLM K (prodLpFstCLM m p)⟫_ℝ
    have hqQuad_eq : ∀ p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ),
        qQuad p = (1 / 2 : ℝ) * (p.fst.ofLp ⬝ᵥ K *ᵥ p.fst.ofLp) := by
      intro p
      dsimp [qQuad]
      congr 1
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, prodLpFstCLM_apply,
        matrixMulVecCLM_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hloc_lp : IsLocalMin
        (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦
          ((C * ksvmCompositeHingeObj K y p : ℝ) : EReal) + (qQuad p : EReal)) pBar := by
      let toProdCLM : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ]
          EuclideanSpace ℝ (Fin m) × ℝ :=
        ({ toFun := fun p ↦ (p.fst, p.snd)
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } :
          WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin m) × ℝ).toContinuousLinearMap
      have hev := (toProdCLM.continuous.tendsto pBar).eventually hloc_mat
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [hev] with p hp
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hval : ∀ q : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ),
          C * ksvmCompositeHingeObj K y q + qQuad q = l0KsvmMatrixObj K y C q.fst q.snd := by
        intro q
        rw [hqQuad_eq q, ksvmCompositeHingeObj_apply, l0KsvmMatrixObj_def,
          ← ksvmMarginMap_def K y q]
        ring
      rw [hval pBar, hval p]
      exact hp
    have hqQuad_c1 : ContDiffAt ℝ 1 qQuad pBar := by
      have hc : ContDiff ℝ 1 qQuad :=
        (contDiff_const (c := (1 / 2 : ℝ))).mul
          ((prodLpFstCLM m).contDiff.inner ℝ ((matrixMulVecCLM K).comp (prodLpFstCLM m)).contDiff)
      exact hc.contDiffAt
    let gradQuad : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) :=
      WithLp.toLp 2 (WithLp.toLp 2 (K *ᵥ cStar.ofLp), (0 : ℝ))
    have hqQuad_fderiv : HasFDerivAt qQuad (innerSL ℝ gradQuad) pBar := by
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      let M : ℝ := ‖matrixMulVecCLM K‖ + 1
      have hM : 0 < M := by positivity
      refine Metric.eventually_nhds_iff.mpr ⟨2 * ε / M, by positivity, fun p hp ↦ ?_⟩
      let dp : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) := p - pBar
      have hp_eq : p = pBar + dp := (add_sub_cancel pBar p).symm
      have hfst_bar : prodLpFstCLM m pBar = cStar := rfl
      have hrem : qQuad p - qQuad pBar - innerSL ℝ gradQuad dp =
          (1 / 2 : ℝ) * ⟪dp.fst, matrixMulVecCLM K dp.fst⟫_ℝ := by
        rw [hp_eq]
        change qQuad (pBar + dp) - qQuad pBar - ⟪gradQuad, dp⟫_ℝ = _
        dsimp [qQuad]
        have hcomm : ⟪cStar, matrixMulVecCLM K dp.fst⟫_ℝ = ⟪matrixMulVecCLM K cStar, dp.fst⟫_ℝ :=
          inner_matrixMulVecCLM_comm hK_symm cStar dp.fst
        have hsym : ⟪dp.fst, matrixMulVecCLM K cStar⟫_ℝ = ⟪matrixMulVecCLM K cStar, dp.fst⟫_ℝ :=
          real_inner_comm _ _
        have hgrad1 : gradQuad.fst = matrixMulVecCLM K cStar := rfl
        have hgrad2 : gradQuad.snd = 0 := rfl
        rw [map_add, map_add, hfst_bar, prodLpFstCLM_apply, inner_add_left, inner_add_right,
          inner_add_right, hcomm, hsym, hgrad1, hgrad2]
        simp
        ring
      rw [hrem, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
      have hcs : |⟪dp.fst, matrixMulVecCLM K dp.fst⟫_ℝ| ≤
          ‖dp.fst‖ * ‖matrixMulVecCLM K dp.fst‖ :=
        abs_real_inner_le_norm _ _
      have hfst_norm : ‖dp.fst‖ ≤ ‖dp‖ := by
        have hsq : ‖dp.fst‖ ^ 2 ≤ ‖dp‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          exact le_add_of_nonneg_right (sq_nonneg _)
        exact le_of_sq_le_sq hsq (norm_nonneg dp)
      have hop_norm : ‖matrixMulVecCLM K dp.fst‖ ≤ M * ‖dp‖ := calc
        ‖matrixMulVecCLM K dp.fst‖ ≤ ‖matrixMulVecCLM K‖ * ‖dp.fst‖ :=
          (matrixMulVecCLM K).le_opNorm dp.fst
        _ ≤ M * ‖dp‖ := mul_le_mul (by linarith) hfst_norm (norm_nonneg _) hM.le
      have hdp_lt : ‖dp‖ < 2 * ε / M := by simpa [dp, dist_eq_norm] using hp
      calc (1 / 2 : ℝ) * |⟪dp.fst, matrixMulVecCLM K dp.fst⟫_ℝ|
          ≤ (1 / 2 : ℝ) * (‖dp‖ * (M * ‖dp‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact hcs.trans (mul_le_mul hfst_norm hop_norm (norm_nonneg _) (norm_nonneg _))
        _ = (1 / 2 : ℝ) * (M * ‖dp‖) * ‖dp‖ := by ring
        _ ≤ (1 / 2 : ℝ) * (M * (2 * ε / M)) * ‖dp‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdp_lt.le hM.le) (by positivity)
        _ = ε * ‖dp‖ := by
            field_simp [hM.ne']
    have hbot : ((C * ksvmCompositeHingeObj K y pBar : ℝ) : EReal) + (qQuad pBar : EReal) ≠ ⊥ := by
      rw [← EReal.coe_add]
      exact EReal.coe_ne_bot _
    have htop : ((C * ksvmCompositeHingeObj K y pBar : ℝ) : EReal) + (qQuad pBar : EReal) ≠ ⊤ := by
      rw [← EReal.coe_add]
      exact EReal.coe_ne_top _
    have h0_sub := VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
      (φ := fun p ↦ ((C * ksvmCompositeHingeObj K y p : ℝ) : EReal) + (qQuad p : EReal))
      hbot htop hloc_lp
    have hshift := (VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      (φ := fun p ↦ ((C * ksvmCompositeHingeObj K y p : ℝ) : EReal)) hqQuad_c1).mp h0_sub
    rw [hqQuad_fderiv.fderiv, zero_sub, ← map_neg] at hshift
    obtain ⟨lamStar, hfst, hsnd, hlamStar⟩ :=
      (mem_innerLimitingSubdiff_smul_ksvmCompositeHingeObj_iff
        hK_symm y hC cStar bStar (-gradQuad)).mp hshift
    have hkkt : IsKKTPointWith K y C cStar bStar uStar lamStar := by
      rw [isKKTPointWith_iff_coords hC]
      refine ⟨?_, ?_, hfeas, fun i ↦ ?_⟩
      · ext i
        have hfst_i : (-gradQuad).fst i = (K *ᵥ fun j ↦ y j * lamStar j) i :=
          congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) hfst
        have hgrad_i : (-gradQuad).fst i = -(K *ᵥ cStar.ofLp) i := by
          simp [gradQuad]
        rw [hgrad_i] at hfst_i
        simp only [Pi.add_apply, Pi.zero_apply]
        linarith
      · have hsnd_val : (-gradQuad).snd = 0 := by simp [gradQuad]
        rw [hsnd_val] at hsnd
        exact hsnd.symm
      · have hmargin : ksvmMarginMap K y (WithLp.toLp 2 (cStar, bStar)) i = uStar i := by
          rw [ksvmMarginMap_apply]
          dsimp
          linarith [L0KsvmSplitFeasible_iff.mp hfeas i]
        have hlam_i := hlamStar i
        rw [hmargin] at hlam_i
        exact hlam_i
    exact (isProximalStationaryPoint_iff_isKKTPoint hC).mpr ⟨lamStar, hkkt⟩

/-- Unconstrained matrix-objective local optimality equivalence for $\ell_0$-KSVM. -/
theorem isProximalStationaryPoint_iff_isLocalMin_matrixObj {m : ℕ}
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosSemidef) (y : Fin m → ℝ)
    {C : ℝ} (hC : 0 < C)
    (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ)
    (uStar : EuclideanSpace ℝ (Fin m)) :
    IsProximalStationaryPoint K y C cStar bStar uStar ↔
      L0KsvmSplitFeasible K y cStar bStar uStar ∧
        IsLocalMin
          (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ l0KsvmMatrixObj K y C p.1 p.2)
          (cStar, bStar) := by
  rw [isProximalStationaryPoint_iff_isLocalMinOn hK y hC cStar bStar uStar]
  constructor
  · rintro ⟨hfeas, hloc⟩
    exact ⟨hfeas, (isLocalMin_l0KsvmMatrixObj_iff_isLocalMinOn_l0KsvmSplitObj K y C hfeas).mpr hloc⟩
  · rintro ⟨hfeas, hloc⟩
    exact ⟨hfeas, (isLocalMin_l0KsvmMatrixObj_iff_isLocalMinOn_l0KsvmSplitObj K y C hfeas).mp hloc⟩

/-- Kernel Gram-matrix specialization of `isProximalStationaryPoint_iff_isLocalMinOn`. -/
theorem isProximalStationaryPoint_featureGramMatrix_iff_isLocalMinOn
    {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}
    (φ : X → F) (x : Fin m → X) (y : Fin m → ℝ) {C : ℝ} (hC : 0 < C)
    (cStar : EuclideanSpace ℝ (Fin m)) (bStar : ℝ)
    (uStar : EuclideanSpace ℝ (Fin m)) :
    IsProximalStationaryPoint (featureGramMatrix φ x) y C cStar bStar uStar ↔
      L0KsvmSplitFeasible (featureGramMatrix φ x) y cStar bStar uStar ∧
        IsLocalMinOn
          (fun q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
            l0KsvmSplitObj (featureGramMatrix φ x) C q.1 q.2.2)
          {q | L0KsvmSplitFeasible (featureGramMatrix φ x) y q.1 q.2.1 q.2.2}
          (cStar, bStar, uStar) :=
  isProximalStationaryPoint_iff_isLocalMinOn (posSemidef_featureGramMatrix φ x) y hC
    cStar bStar uStar

end LocalOptimality

/-! ### Benchmark witnesses and threshold counterexample -/

section Witnesses

/-- Counterexample showing that for fixed `γ > 0`, `IsSetProximalStationaryPointWith` is strictly
stronger than `IsKKTPointWith` when `2 * γ * C > (uStar i) ^ 2` for some `uStar i > 0`, even
when the kernel matrix `K` is strictly positive definite (`K.PosDef`). -/
theorem not_forall_gamma_isSetProximalStationaryPointWith_iff_isKKTPointWith :
    ∃ (K : Matrix (Fin 1) (Fin 1) ℝ) (y : Fin 1 → ℝ) (C : ℝ)
      (cStar : EuclideanSpace ℝ (Fin 1)) (bStar : ℝ)
      (uStar lamStar : EuclideanSpace ℝ (Fin 1)) (γ : ℝ),
      K.PosDef ∧ 0 < γ ∧ 0 < C ∧
      IsKKTPointWith K y C cStar bStar uStar lamStar ∧
      ¬ IsSetProximalStationaryPointWith K y C cStar bStar uStar lamStar γ := by
  let K : Matrix (Fin 1) (Fin 1) ℝ := 1
  let y : Fin 1 → ℝ := ![1]
  let C : ℝ := 1
  let cStar : EuclideanSpace ℝ (Fin 1) := 0
  let bStar : ℝ := 1 / 2
  let uStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  let lamStar : EuclideanSpace ℝ (Fin 1) := 0
  let γ : ℝ := 1
  refine ⟨K, y, C, cStar, bStar, uStar, lamStar, γ,
    Matrix.PosDef.one, zero_lt_one, zero_lt_one, ?_, ?_⟩
  · rw [isKKTPointWith_iff_coords zero_lt_one]
    refine ⟨?_, ?_, ?_, fun i ↦ ?_⟩
    · ext i
      fin_cases i
      simp [K, cStar, lamStar]
    · simp [lamStar]
    · rw [L0KsvmSplitFeasible_iff]
      intro i
      fin_cases i
      simp [uStar, y, K, cStar, bStar]
      norm_num
    · fin_cases i
      simp [uStar, lamStar]
  · intro hset
    have hu0_pos : 0 < uStar 0 := by simp [uStar]
    have hbd := ((isSetProximalStationaryPointWith_iff_isKKTPointWith zero_lt_one
      zero_lt_one).mp hset).2.2 0 hu0_pos
    have hu0_val : uStar 0 = 1 / 2 := rfl
    rw [hu0_val] at hbd
    norm_num [γ, C] at hbd

/-- Non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)` verifying `IsProximalStationaryPoint`,
`IsKKTPoint`, and `IsLocalMinOn` simultaneously at an explicit non-zero solution. -/
theorem ksvm_optimality_equivalences_witness_finTwo :
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : Fin 2 → ℝ := ![1, -1]
    let cStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let bStar : ℝ := 0
    let uStar : EuclideanSpace ℝ (Fin 2) := 0
    IsProximalStationaryPoint K y 1 cStar bStar uStar ∧
      IsKKTPoint K y 1 cStar bStar uStar ∧
      (L0KsvmSplitFeasible K y cStar bStar uStar ∧
        IsLocalMinOn
          (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ↦
            l0KsvmSplitObj K 1 q.1 q.2.2)
          {q | L0KsvmSplitFeasible K y q.1 q.2.1 q.2.2}
          (cStar, bStar, uStar)) := by
  intro K y cStar bStar uStar
  let lamStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  have hkkt : IsKKTPointWith K y 1 cStar bStar uStar lamStar := by
    rw [isKKTPointWith_iff_coords zero_lt_one]
    refine ⟨?_, ?_, ?_, fun i ↦ ?_⟩
    · ext i
      fin_cases i <;> simp [K, cStar, y, lamStar]
    · simp [y, lamStar, PiLp.inner_apply]
    · rw [L0KsvmSplitFeasible_iff]
      intro i
      fin_cases i <;> simp [uStar, y, K, cStar, bStar]
    · fin_cases i <;> simp [uStar, lamStar]
  have hkkt_ex : IsKKTPoint K y 1 cStar bStar uStar := ⟨lamStar, hkkt⟩
  have hprox : IsProximalStationaryPoint K y 1 cStar bStar uStar :=
    (isProximalStationaryPoint_iff_isKKTPoint zero_lt_one).mpr hkkt_ex
  have hK_eq : K = featureGramMatrix (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) id := by
    ext i j
    rw [featureGramMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [K, PiLp.inner_apply]
  have hK_psd : K.PosSemidef := hK_eq ▸ posSemidef_featureGramMatrix _ id
  have hloc : L0KsvmSplitFeasible K y cStar bStar uStar ∧
      IsLocalMinOn
        (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ↦
          l0KsvmSplitObj K 1 q.1 q.2.2)
        {q | L0KsvmSplitFeasible K y q.1 q.2.1 q.2.2}
        (cStar, bStar, uStar) :=
    (isProximalStationaryPoint_iff_isLocalMinOn hK_psd y zero_lt_one
      cStar bStar uStar).mp hprox
  exact ⟨hprox, hkkt_ex, hloc⟩

end Witnesses

end Papers.arxiv_2306_13991
