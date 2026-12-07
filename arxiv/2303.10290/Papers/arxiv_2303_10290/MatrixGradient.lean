module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards, "Complete
   Asymptotic Expansions and the High-Dimensional Bingham Distributions", arXiv:2303.10290,
   https://arxiv.org/abs/2303.10290v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2303_10290.Defs

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Symmetric Matrix Riesz Gradient Calculus and Zonal Polynomial Derivatives

Riesz representation and Taylor expansions on the space of $d \times d$ real symmetric matrices,
differentiation rules for the symmetric gradient operator $\nabla$, explicit gradient formulas for
exponential and power traces, and the polynomial formula for $\nabla C_{(k)}(\Sigma)$.

## Main declarations

- `symMatrixGrad_eq_of_hasFDerivAt`, `symMatrixGrad_unique`: Riesz characterization of
  $\nabla f(S)$ via $\mathrm{tr}(H\,\nabla f(S)) = Df(S)[H]$ for symmetric $H$.
- `symMatrix_taylor_expansion`, `symMatrix_taylor_expansion_isBigO`,
  `erratum_taylor_c1_counterexample`: first-order Taylor expansions
  $f(S + H) = f(S) + \mathrm{tr}(H\,\nabla f(S)) + o(\|H\|)$ ($C^1$) and $O(\|H\|^2)$ ($C^2$),
  together with a $C^1$ counterexample showing $O(\|H\|^2)$ fails under $C^1$ alone.
- `symMatrixGrad_const`, `symMatrixGrad_add`, `symMatrixGrad_smul`, `symMatrixGrad_sum`,
  `symMatrixGrad_mul`, `symMatrixGrad_prod`, `symMatrixGrad_pow`, `symMatrixGrad_exp`:
  calculus rules for $\nabla$ on differentiable functions.
- `symMatrixGrad_exp_trace`, `symMatrixGrad_trace_pow_scalar`, `symMatrixGrad_trace_matrix_pow`:
  gradients of $\exp(\mathrm{tr}(SH))$, $[\mathrm{tr}(S)]^k$, and $\mathrm{tr}(S^k)$.
- `symMatrixGrad_zonalPolyOnePart`, `zonalPolyGradOnePart_one`, `zonalPolyGradOnePart_two`:
  exact formula for $\nabla C_{(k)}(S)$ and explicit evaluations at $k = 1, 2$.

## Source correspondence

- `main.tex` (`arXiv:2303.10290v2`), Section 3 and Appendix:
  `\label{eq_Taylor_expansion}`, and `\label{eq_Ck_derivative}`.
-/

public section

open Filter Asymptotics
open scoped Matrix Matrix.Norms.Frobenius RightActions Topology

namespace Papers.arxiv_2303_10290

/-! ### Riesz representation and Taylor expansions on symmetric matrices -/

private lemma symm_eq_sum_symBasis {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) :
    H = ∑ i : Fin d, ∑ j : Fin d, ((1 / 2 : ℝ) * H i j) • symBasis i j := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, symBasis_apply, mul_add]
  simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ i : Fin d, ∑ j : Fin d,
      ((1 / 2 : ℝ) * H i j) * if a = i ∧ b = j then (1 : ℝ) else 0) = (1 / 2 : ℝ) * H a b := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · intro hb
        exact absurd (Finset.mem_univ b) hb
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Ne.symm hi]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have h2 : (∑ i : Fin d, ∑ j : Fin d,
      ((1 / 2 : ℝ) * H i j) * if a = j ∧ b = i then (1 : ℝ) else 0) = (1 / 2 : ℝ) * H b a := by
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Ne.symm hi]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  have hba : H b a = H a b := congr_fun (congr_fun hH a) b
  rw [h1, h2, hba]
  ring

private lemma hasDerivAt_line {d : ℕ} {f : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hf : HasFDerivAt f L S) (B : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (S + t • B)) (L B) 0 := by
  have hsmul := (hasDerivAt_id (0 : ℝ)).smul_const B
  have hshift := (hasFDerivAt_id (𝕜 := ℝ) ((0 : ℝ) • B)).const_add S
  have hline := hshift.comp_hasDerivAt 0 hsmul
  have hf0 : HasFDerivAt f L (S + (0 : ℝ) • B) := by
    simpa only [zero_smul, add_zero] using hf
  have hcomp := hf0.comp_hasDerivAt 0 hline
  rw [hasDerivAt_iff_tendsto] at hcomp ⊢
  exact hcomp.congr fun t ↦ by
    simp only [Function.comp_apply, id_eq, one_smul]
    rfl

private lemma deriv_line_eq {d : ℕ} {f : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hf : HasFDerivAt f L S) (B : Matrix (Fin d) (Fin d) ℝ) :
    deriv (fun t : ℝ ↦ f (S + t • B)) 0 = L B :=
  (hasDerivAt_line hf B).deriv

private lemma trace_symBasis_mul_of_isSymm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (i j : Fin d) :
    (symBasis i j * M).trace = 2 * M i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, symBasis_apply, add_mul]
  simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ a : Fin d, ∑ b : Fin d,
      (if a = i ∧ b = j then (1 : ℝ) else 0) * M b a) = M j i := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [ha]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : (∑ a : Fin d, ∑ b : Fin d,
      (if a = j ∧ b = i then (1 : ℝ) else 0) * M b a) = M i j := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [ha]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hji : M j i = M i j := congr_fun (congr_fun hM i) j
  rw [h1, h2, hji]
  ring

private lemma abs_bilinear_matrix_le {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    |B H H| ≤
      (∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin d, ∑ b : Fin d,
        |B (Matrix.single i j 1) (Matrix.single a b 1)|) * ‖H‖ ^ 2 := by
  have hdecomp : H = ∑ i : Fin d, ∑ j : Fin d, H i j • Matrix.single i j (1 : ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single H]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ext x y
    simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs <;> ring
  have hB1 : B H = ∑ i : Fin d, ∑ j : Fin d, H i j • B (Matrix.single i j 1) := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul]
  have hexp : B H H = ∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin d, ∑ b : Fin d,
      (H i j * H a b) * B (Matrix.single i j 1) (Matrix.single a b 1) := by
    rw [hB1]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => enter [2]; rw [hdecomp]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hexp, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [abs_mul, abs_mul, mul_comm _ (‖H‖ ^ 2)]
  have hij : |H i j| ≤ ‖H‖ := Matrix.norm_apply_le_frobenius_norm H i j
  have hab : |H a b| ≤ ‖H‖ := Matrix.norm_apply_le_frobenius_norm H a b
  have hprod : |H i j| * |H a b| ≤ ‖H‖ ^ 2 := by
    nlinarith [abs_nonneg (H i j), abs_nonneg (H a b), norm_nonneg H]
  exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)

/-- Riesz representation identity: if `f` has Fréchet derivative `L` at `S`, then for every
symmetric matrix `H`, $\mathrm{tr}(H\,\nabla f(S)) = L(H)$. -/
theorem symMatrixGrad_eq_of_hasFDerivAt {d : ℕ} {f : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ} {S H : Matrix (Fin d) (Fin d) ℝ}
    (hf : HasFDerivAt f L S) (hH : H.IsSymm) :
    (H * symMatrixGrad f S).trace = L H := by
  have hlin : L H =
      ∑ i : Fin d, ∑ j : Fin d, ((1 / 2 : ℝ) * H i j) * L (symBasis i j) := by
    conv_lhs => rw [symm_eq_sum_symBasis hH]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hlin]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : symMatrixGrad f S j i = symMatrixGrad f S i j :=
    congr_fun (congr_fun (symMatrixGrad_isSymm f S) i) j
  rw [hsym, symMatrixGrad_apply, deriv_line_eq hf]
  ring

/-- Uniqueness of the symmetric Riesz gradient: any symmetric matrix `G` representing `L` on
symmetric matrices equals `symMatrixGrad f S`. -/
theorem symMatrixGrad_unique {d : ℕ} {f : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ} {S G : Matrix (Fin d) (Fin d) ℝ}
    (hf : HasFDerivAt f L S) (hG : G.IsSymm)
    (hrep : ∀ H : Matrix (Fin d) (Fin d) ℝ, H.IsSymm → (H * G).trace = L H) :
    symMatrixGrad f S = G := by
  ext i j
  have h1 := symMatrixGrad_eq_of_hasFDerivAt hf (symBasis_isSymm i j)
  have h2 := hrep (symBasis i j) (symBasis_isSymm i j)
  rw [trace_symBasis_mul_of_isSymm (symMatrixGrad_isSymm f S) i j] at h1
  rw [trace_symBasis_mul_of_isSymm hG i j] at h2
  linarith

/-- First-order Peano Taylor expansion on symmetric matrices: if `HasFDerivAt f L S`, then
$f(S + H) - f(S) - \mathrm{tr}(H\,\nabla f(S)) = o(\|H\|)$ as $H \to 0$ with $H^\top = H$. -/
theorem symMatrix_taylor_expansion {d : ℕ} {f : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hf : HasFDerivAt f L S) :
    (fun H : Matrix (Fin d) (Fin d) ℝ ↦ f (S + H) - f S - (H * symMatrixGrad f S).trace)
      =o[nhdsWithin 0 {H | H.IsSymm}] fun H ↦ ‖H‖ := by
  have ho : (fun H : Matrix (Fin d) (Fin d) ℝ ↦ f (S + H) - f S - L H) =o[𝓝 0] fun H ↦ ‖H‖ := by
    have hshift : Tendsto (fun H : Matrix (Fin d) (Fin d) ℝ ↦ S + H) (𝓝 0) (𝓝 S) := by
      have h0 : Tendsto (fun H : Matrix (Fin d) (Fin d) ℝ ↦ S + H) (𝓝 0) (𝓝 (S + 0)) :=
        tendsto_const_nhds.add tendsto_id
      simpa only [add_zero] using h0
    have hcomp := hf.isLittleO.comp_tendsto hshift
    refine (hcomp.congr' (Eventually.of_forall fun H ↦ ?_)
      (Eventually.of_forall fun H ↦ ?_)).norm_right
    · simp only [Function.comp_apply, add_sub_cancel_left]
      rfl
    · simp only [Function.comp_apply, add_sub_cancel_left]
  refine (ho.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with H hH
  rw [symMatrixGrad_eq_of_hasFDerivAt hf hH]

/-- Second-order Taylor remainder bound on symmetric matrices: if
`ContDiff ℝ 2 f`, then $f(S + H) - f(S) - \mathrm{tr}(H\,\nabla f(S)) = O(\|H\|^2)$ as
$H \to 0$ with $H^\top = H$. -/
theorem symMatrix_taylor_expansion_isBigO {d : ℕ} {f : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (S : Matrix (Fin d) (Fin d) ℝ) :
    (fun H : Matrix (Fin d) (Fin d) ℝ ↦ f (S + H) - f S - (H * symMatrixGrad f S).trace)
      =O[nhdsWithin 0 {H | H.IsSymm}] fun H ↦ ‖H‖ ^ 2 := by
  have hf1 : HasFDerivAt f (fderiv ℝ f S) S :=
    (hf.differentiable (by norm_num) S).hasFDerivAt
  obtain ⟨δ, hδ, hrem⟩ :=
    hf.exists_norm_taylorRemainder2_le_of_isCompact isCompact_singleton zero_lt_one
  let C₂ : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin d, ∑ b : Fin d,
    |fderiv ℝ (fderiv ℝ f) S (Matrix.single i j 1) (Matrix.single a b 1)|
  refine isBigO_iff.mpr ⟨(1 / 2 : ℝ) * C₂ + 1, ?_⟩
  have hball : {H : Matrix (Fin d) (Fin d) ℝ | ‖H‖ < δ} ∈
      nhdsWithin (0 : Matrix (Fin d) (Fin d) ℝ) {H | H.IsSymm} := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Matrix (Fin d) (Fin d) ℝ) hδ] with H hH
    simpa [dist_eq_norm] using hH
  filter_upwards [self_mem_nhdsWithin, hball] with H hH hHδ
  rw [symMatrixGrad_eq_of_hasFDerivAt hf1 hH]
  have hexp := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real f S H
  have hsub : f (S + H) - f S - fderiv ℝ f S H =
      1 / 2 * fderiv ℝ (fderiv ℝ f) S H H + ContDiff.taylorRemainder2 f S H := by
    conv_lhs => rw [hexp]
    simp only [add_assoc, add_sub_cancel_left]
    exact add_sub_cancel_left _ _
  rw [hsub, Real.norm_of_nonneg (sq_nonneg ‖H‖)]
  have hquad : ‖1 / 2 * fderiv ℝ (fderiv ℝ f) S H H‖ ≤
      (1 / 2 : ℝ) * C₂ * ‖H‖ ^ 2 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_bilinear_matrix_le _ H) (by norm_num)
  have hremH := hrem S (Set.mem_singleton S) H hHδ
  linarith [norm_add_le (1 / 2 * fderiv ℝ (fderiv ℝ f) S H H)
    (ContDiff.taylorRemainder2 f S H)]

/-- Counterexample showing that `\label{eq_Taylor_expansion}` (`main.tex`, lines 251–255) fails
at $C^1$ regularity without $C^2$ smoothness: at $d = 2$ and $S = 0$, the function
$f(M) = M_{0,0} \sqrt{|M_{0,0}|}$ satisfies `ContDiff ℝ 1 f`, yet
$f(0 + H) - f(0) - \mathrm{tr}(H\,\nabla f(0))$ is not $O(\|H\|^2)$ as $H \to 0$ among
symmetric matrices. -/
theorem erratum_taylor_c1_counterexample :
    let f : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun M ↦ M 0 0 * Real.sqrt |M 0 0|
    ContDiff ℝ 1 f ∧
      ¬ ((fun H : Matrix (Fin 2) (Fin 2) ℝ ↦
          f (0 + H) - f 0 - (H * symMatrixGrad f 0).trace)
        =O[nhdsWithin 0 {H | H.IsSymm}] fun H ↦ ‖H‖ ^ 2) := by
  intro f
  let g : ℝ → ℝ := fun x ↦ x * Real.sqrt |x|
  have hg_deriv : ∀ x : ℝ, HasDerivAt g ((3 / 2 : ℝ) * Real.sqrt |x|) x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hev : g =ᶠ[𝓝 x] fun y ↦ y * Real.sqrt (-y) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        dsimp only [g]
        rw [abs_of_neg hy]
      have hsq : HasDerivAt (fun y : ℝ ↦ Real.sqrt (-y))
          (1 / (2 * Real.sqrt (-x)) * (-1)) x :=
        (Real.hasDerivAt_sqrt (neg_pos.mpr hx).ne').comp x (hasDerivAt_neg x)
      have hmul := (hasDerivAt_id x).mul hsq
      refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
      have hpos : 0 < Real.sqrt (-x) := Real.sqrt_pos.mpr (neg_pos.mpr hx)
      rw [abs_of_neg hx, id_eq]
      field_simp [hpos.ne']
      have hsqx : Real.sqrt (-x) ^ 2 = -x := Real.sq_sqrt (neg_pos.mpr hx).le
      nlinarith
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have hev : (fun t : ℝ ↦ t⁻¹ • (g (0 + t) - g 0)) =ᶠ[𝓝[≠] 0] fun t ↦ Real.sqrt |t| := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        dsimp only [g]
        simp only [zero_add, abs_zero, Real.sqrt_zero, mul_zero, sub_zero, smul_eq_mul]
        field_simp [ht]
      have hcont : Tendsto (fun t : ℝ ↦ Real.sqrt |t|) (𝓝[≠] 0)
          (𝓝 ((3 / 2 : ℝ) * Real.sqrt |0|)) := by
        have h0 : (3 / 2 : ℝ) * Real.sqrt |0| = Real.sqrt |0| := by simp
        rw [h0]
        exact (continuous_abs.sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      exact hcont.congr' hev.symm
    · have hev : g =ᶠ[𝓝 x] fun y ↦ y * Real.sqrt y := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        dsimp only [g]
        rw [abs_of_pos hy]
      have hmul := (hasDerivAt_id x).mul (Real.hasDerivAt_sqrt hx.ne')
      refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
      have hpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      rw [abs_of_pos hx, id_eq]
      field_simp [hpos.ne']
      have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
      nlinarith
  have hg_c1 : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hg_deriv x).differentiableAt, ?_⟩
    have hderiv_eq : deriv g = fun x ↦ (3 / 2 : ℝ) * Real.sqrt |x| :=
      funext fun x ↦ (hg_deriv x).deriv
    rw [hderiv_eq]
    exact continuous_const.mul continuous_abs.sqrt
  let L₀ : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    ({ toFun := fun M ↦ M 0 0
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ).mkContinuous 1 fun M ↦ by
      change ‖M 0 0‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm M 0 0
  have hf_eq : f = g ∘ L₀ := rfl
  have hf_c1 : ContDiff ℝ 1 f := hf_eq ▸ hg_c1.comp L₀.contDiff
  refine ⟨hf_c1, ?_⟩
  have hgrad0 : symMatrixGrad f 0 = 0 := by
    ext i j
    rw [symMatrixGrad_apply, Matrix.zero_apply]
    have hline : (fun t : ℝ ↦ f (0 + t • symBasis i j)) = fun t ↦ g (t * symBasis i j 0 0) := by
      ext t
      simp [f, g]
    have hd : HasDerivAt (fun t : ℝ ↦ g (t * symBasis i j 0 0)) 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * symBasis i j 0 0) (symBasis i j 0 0) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (symBasis i j 0 0)
      have h2 := (hg_deriv (0 * symBasis i j 0 0)).comp (0 : ℝ) h1
      simpa [Function.comp_def] using h2
    rw [hline, hd.deriv, mul_zero]
  intro hO
  obtain ⟨C, hC⟩ := isBigO_iff.mp hO
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hC
  set M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC_le : C ≤ M := le_max_left C 1
  set t : ℝ := min (ε / 2) (1 / (4 * M ^ 2))
  have ht_pos : 0 < t := lt_min (half_pos hε) (by positivity)
  have ht_lt : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have ht_le : t ≤ 1 / (4 * M ^ 2) := min_le_right _ _
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 t
  have hH_symm : H.IsSymm := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [H, Matrix.single]
  have hH_norm : ‖H‖ = t := by
    rw [Matrix.frobenius_norm_def]
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j‖ ^ (2 : ℝ)) = t ^ (2 : ℝ) := by
      simp [H, Matrix.single, Fin.sum_univ_two]
    rw [hsum, ← Real.rpow_mul ht_pos.le]
    norm_num
  have hH_mem : H ∈ Metric.ball (0 : Matrix (Fin 2) (Fin 2) ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, hH_norm]
    exact ht_lt
  have hbound : ‖f (0 + H) - f 0 - (H * symMatrixGrad f 0).trace‖ ≤ C * ‖‖H‖ ^ 2‖ :=
    hball ⟨hH_mem, hH_symm⟩
  have hrem_eq : f (0 + H) - f 0 - (H * symMatrixGrad f 0).trace = t * Real.sqrt t := by
    simp [f, H, hgrad0, Matrix.single, abs_of_pos ht_pos]
  rw [hrem_eq, hH_norm, Real.norm_of_nonneg (mul_nonneg ht_pos.le (Real.sqrt_nonneg t)),
    Real.norm_of_nonneg (sq_nonneg t)] at hbound
  have hboundM : t * Real.sqrt t ≤ M * t ^ 2 :=
    hbound.trans (mul_le_mul_of_nonneg_right hC_le (sq_nonneg t))
  have hsqrt_le : Real.sqrt t ≤ M * t := by
    nlinarith
  have hsq : t ≤ M ^ 2 * t ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg t) hsqrt_le 2
    rw [Real.sq_sqrt ht_pos.le, mul_pow] at h1
    exact h1
  have hMt : 1 ≤ M ^ 2 * t := by
    nlinarith
  have hMt_le : M ^ 2 * t ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left ht_le (sq_nonneg M)
    have h2 : M ^ 2 * (1 / (4 * M ^ 2)) = 1 / 4 := by
      field_simp [hM_pos.ne']
    linarith
  linarith

/-! ### Calculus rules for the symmetric matrix gradient -/

private lemma differentiableAt_finset_prod {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Matrix (Fin d) (Fin d) ℝ → ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) S) :
    DifferentiableAt ℝ (fun M ↦ ∏ i ∈ s, f i M) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [differentiableAt_const]
  | insert a s ha ih =>
    have heq : (fun M ↦ ∏ i ∈ insert a s, f i M) =
        fun M ↦ f a M * ∏ i ∈ s, f i M := by
      ext M
      exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Gradient of a constant function is zero. -/
@[simp]
theorem symMatrixGrad_const {d : ℕ} (c : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    symMatrixGrad (fun _ ↦ c) S = 0 := by
  ext i j
  simp [symMatrixGrad_apply]

/-- Additivity of `symMatrixGrad` for functions differentiable at `S`. -/
theorem symMatrixGrad_add {d : ℕ} {f g : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hf : DifferentiableAt ℝ f S) (hg : DifferentiableAt ℝ g S) :
    symMatrixGrad (fun M ↦ f M + g M) S = symMatrixGrad f S + symMatrixGrad g S := by
  ext i j
  have h1 := hasDerivAt_line hf.hasFDerivAt (symBasis i j)
  have h2 := hasDerivAt_line hg.hasFDerivAt (symBasis i j)
  have h12 : HasDerivAt (fun t : ℝ ↦ f (S + t • symBasis i j) + g (S + t • symBasis i j))
      ((fderiv ℝ f S) (symBasis i j) + (fderiv ℝ g S) (symBasis i j)) 0 :=
    h1.add h2
  simp only [Matrix.add_apply, symMatrixGrad_apply]
  rw [h1.deriv, h2.deriv, h12.deriv]
  ring

/-- Scalar multiplication rule for `symMatrixGrad`. -/
theorem symMatrixGrad_smul {d : ℕ} (c : ℝ) {f : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hf : DifferentiableAt ℝ f S) :
    symMatrixGrad (fun M ↦ c * f M) S = c • symMatrixGrad f S := by
  ext i j
  have h1 := hasDerivAt_line hf.hasFDerivAt (symBasis i j)
  have hc1 : HasDerivAt (fun t : ℝ ↦ c * f (S + t • symBasis i j))
      (c * (fderiv ℝ f S) (symBasis i j)) 0 :=
    h1.const_mul c
  simp only [Matrix.smul_apply, smul_eq_mul, symMatrixGrad_apply]
  rw [h1.deriv, hc1.deriv]
  ring

/-- Finite sum rule for `symMatrixGrad`. -/
theorem symMatrixGrad_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Matrix (Fin d) (Fin d) ℝ → ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) S) :
    symMatrixGrad (fun M ↦ ∑ i ∈ s, f i M) S = ∑ i ∈ s, symMatrixGrad (f i) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) S := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, DifferentiableAt ℝ (f i) S := fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    have hsum : DifferentiableAt ℝ (fun M ↦ ∑ i ∈ s, f i M) S := by
      have heq : (fun M ↦ ∑ i ∈ s, f i M) = ∑ i ∈ s, f i := by
        ext M
        simp
      rw [heq]
      exact DifferentiableAt.sum hfs
    simp only [Finset.sum_insert ha]
    rw [symMatrixGrad_add hfa hsum, ih hfs]

/-- Product rule for `symMatrixGrad`. -/
theorem symMatrixGrad_mul {d : ℕ} {f g : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hf : DifferentiableAt ℝ f S) (hg : DifferentiableAt ℝ g S) :
    symMatrixGrad (fun M ↦ f M * g M) S = g S • symMatrixGrad f S + f S • symMatrixGrad g S := by
  ext i j
  have h1 := hasDerivAt_line hf.hasFDerivAt (symBasis i j)
  have h2 := hasDerivAt_line hg.hasFDerivAt (symBasis i j)
  have h12 : HasDerivAt (fun t : ℝ ↦ f (S + t • symBasis i j) * g (S + t • symBasis i j))
      ((fderiv ℝ f S) (symBasis i j) * g (S + (0 : ℝ) • symBasis i j) +
        f (S + (0 : ℝ) • symBasis i j) * (fderiv ℝ g S) (symBasis i j)) 0 :=
    h1.mul h2
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, symMatrixGrad_apply]
  rw [h1.deriv, h2.deriv, h12.deriv]
  simp only [zero_smul, add_zero]
  ring

/-- Finite product rule for `symMatrixGrad`. -/
theorem symMatrixGrad_prod {d : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → Matrix (Fin d) (Fin d) ℝ → ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) S) :
    symMatrixGrad (fun M ↦ ∏ i ∈ s, f i M) S =
      ∑ l ∈ s, (∏ j ∈ s.erase l, f j S) • symMatrixGrad (f l) S := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) S := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, DifferentiableAt ℝ (f i) S := fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    have hprod : DifferentiableAt ℝ (fun M ↦ ∏ i ∈ s, f i M) S :=
      differentiableAt_finset_prod s hfs
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [symMatrixGrad_mul hfa hprod, ih hfs, Finset.smul_sum, Finset.erase_insert ha]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hla : l ≠ a := fun h ↦ ha (h ▸ hl)
    rw [Finset.erase_insert_of_ne hla.symm, Finset.prod_insert (by simp [ha]), smul_smul]

/-- Natural power rule for `symMatrixGrad`. -/
theorem symMatrixGrad_pow {d : ℕ} {f : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hf : DifferentiableAt ℝ f S) (n : ℕ) :
    symMatrixGrad (fun M ↦ f M ^ n) S = ((n : ℝ) * f S ^ (n - 1)) • symMatrixGrad f S := by
  ext i j
  have h1 := hasDerivAt_line hf.hasFDerivAt (symBasis i j)
  have hp : HasDerivAt (fun t : ℝ ↦ f (S + t • symBasis i j) ^ n)
      ((n : ℝ) * f (S + (0 : ℝ) • symBasis i j) ^ (n - 1) * (fderiv ℝ f S) (symBasis i j)) 0 :=
    h1.pow n
  simp only [Matrix.smul_apply, smul_eq_mul, symMatrixGrad_apply]
  rw [h1.deriv, hp.deriv]
  simp only [zero_smul, add_zero]
  ring

/-- Exponential chain rule for `symMatrixGrad`. -/
theorem symMatrixGrad_exp {d : ℕ} {f : Matrix (Fin d) (Fin d) ℝ → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hf : DifferentiableAt ℝ f S) :
    symMatrixGrad (fun M ↦ Real.exp (f M)) S = Real.exp (f S) • symMatrixGrad f S := by
  ext i j
  have h1 := hasDerivAt_line hf.hasFDerivAt (symBasis i j)
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (f (S + t • symBasis i j)))
      (Real.exp (f (S + (0 : ℝ) • symBasis i j)) * (fderiv ℝ f S) (symBasis i j)) 0 :=
    h1.exp
  simp only [Matrix.smul_apply, smul_eq_mul, symMatrixGrad_apply]
  rw [h1.deriv, he.deriv]
  simp only [zero_smul, add_zero]
  ring

/-! ### Gradients of exponential traces and trace powers (`lem_nabla_app`) -/

private noncomputable def traceCLM (d : ℕ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  ({ toFun := Matrix.trace
     map_add' := fun _ _ ↦ Matrix.trace_add _ _
     map_smul' := fun _ _ ↦ Matrix.trace_smul _ _ } :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private noncomputable def traceMulRightCLM {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ (M * H).trace
     map_add' := fun A B ↦ by rw [add_mul, Matrix.trace_add]
     map_smul' := fun c A ↦ by
       simp only [RingHom.id_apply]
       rw [smul_mul_assoc, Matrix.trace_smul] } :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma hasFDerivAt_matrix_pow {d : ℕ} (k : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    ∃ L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ,
      HasFDerivAt (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M ^ k) L S ∧
        ∀ V : Matrix (Fin d) (Fin d) ℝ,
          L V = ∑ a ∈ Finset.range k, S ^ a * V * S ^ (k - 1 - a) := by
  induction k with
  | zero =>
    refine ⟨0, ?_, fun V ↦ by simp⟩
    simpa [pow_zero] using hasFDerivAt_const (1 : Matrix (Fin d) (Fin d) ℝ) S
  | succ k ih =>
    obtain ⟨L, hL, hL_apply⟩ := ih
    refine ⟨S ^ k • ContinuousLinearMap.id ℝ (Matrix (Fin d) (Fin d) ℝ) + L <• S, ?_, fun V ↦ ?_⟩
    · have hmul := hL.mul' (hasFDerivAt_id S)
      have hfun : (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M ^ (k + 1)) =
          fun M ↦ M ^ k * M := funext fun M ↦ pow_succ M k
      rw [hfun]
      exact hmul
    · simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, op_smul_eq_mul,
        smul_eq_mul, hL_apply V]
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one,
        Finset.sum_mul, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha_lt : a < k := Finset.mem_range.mp ha
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← pow_succ,
        show k - 1 - a + 1 = k - a by omega, ← Matrix.mul_assoc]

private lemma hasFDerivAt_trace_matrix_pow {d : ℕ} (k : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    HasFDerivAt (fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M ^ k).trace)
      (traceMulRightCLM ((k : ℝ) • S ^ (k - 1))) S := by
  obtain ⟨L, hL, hL_apply⟩ := hasFDerivAt_matrix_pow k S
  refine ((traceCLM d).hasFDerivAt.comp S hL).congr_fderiv ?_
  ext V
  change (L V).trace = (V * ((k : ℝ) • S ^ (k - 1))).trace
  rw [hL_apply V, Matrix.trace_sum]
  have hterm : ∀ a ∈ Finset.range k,
      (S ^ a * V * S ^ (k - 1 - a)).trace = (V * S ^ (k - 1)).trace := fun a ha ↦ by
    have ha_lt : a < k := Finset.mem_range.mp ha
    rw [Matrix.trace_mul_cycle, ← pow_add, show k - 1 - a + a = k - 1 by omega,
      Matrix.trace_mul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private lemma differentiableAt_trace_matrix_pow {d : ℕ} (k : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    DifferentiableAt ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M ^ k).trace) S :=
  (hasFDerivAt_trace_matrix_pow k S).differentiableAt

/-- Gradient of the linear trace functional: $\nabla \mathrm{tr}(S) = I_d$. -/
@[simp]
theorem symMatrixGrad_trace {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    symMatrixGrad (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.trace) S = 1 := by
  refine symMatrixGrad_unique (traceCLM d).hasFDerivAt Matrix.isSymm_one fun H _ ↦ ?_
  change (H * 1).trace = H.trace
  rw [Matrix.mul_one]

/-- Lemma `lem_nabla_app`, Eq.: for a symmetric matrix $H$,
$\nabla \exp(\mathrm{tr}(SH)) = \exp(\mathrm{tr}(SH))\,H$. -/
theorem symMatrixGrad_exp_trace {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    symMatrixGrad (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Real.exp (M * H).trace) S =
      Real.exp (S * H).trace • H := by
  have hlin : HasFDerivAt (fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M * H).trace)
      (traceMulRightCLM H) S :=
    (traceMulRightCLM H).hasFDerivAt
  refine symMatrixGrad_unique hlin.exp (hH.smul _) fun V _ ↦ ?_
  change (V * (Real.exp (S * H).trace • H)).trace = Real.exp (S * H).trace * (V * H).trace
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Lemma `lem_nabla_app`, Eq.: for all $k \in \mathbb{N}$,
$\nabla [\mathrm{tr}(S)]^k = k [\mathrm{tr}(S)]^{k-1} I_d$. -/
theorem symMatrixGrad_trace_pow_scalar {d : ℕ} (k : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    symMatrixGrad (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.trace ^ k) S =
      ((k : ℝ) * S.trace ^ (k - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hd : DifferentiableAt ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.trace) S :=
    (traceCLM d).differentiableAt
  rw [symMatrixGrad_pow hd k, symMatrixGrad_trace]

/-- Lemma `lem_nabla_app`, Eq.: for all $k \in \mathbb{N}$ and
symmetric $S$, $\nabla \mathrm{tr}(S^k) = k S^{k-1}$. -/
theorem symMatrixGrad_trace_matrix_pow {d : ℕ} (k : ℕ) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) :
    symMatrixGrad (fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M ^ k).trace) S =
      (k : ℝ) • (S ^ (k - 1)) := by
  refine symMatrixGrad_unique (hasFDerivAt_trace_matrix_pow k S) ((hS.pow (k - 1)).smul _)
    fun V _ ↦ ?_
  rfl

/-! ### Gradient of one-part zonal polynomials and low-degree evaluations -/

/-- Exact polynomial identity $\nabla C_{(k)}(S) = \text{zonalPolyGradOnePart } k\;S$ for all
$k \in \mathbb{N}$ and symmetric $S$. -/
theorem symMatrixGrad_zonalPolyOnePart {d : ℕ} (k : ℕ) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) :
    symMatrixGrad (zonalPolyOnePart k) S = zonalPolyGradOnePart k S := by
  have hfun : zonalPolyOnePart k = fun M : Matrix (Fin d) (Fin d) ℝ ↦
      ((k.factorial : ℝ) / risingFactorial (1 / 2) k) *
        ∑ idx ∈ partitionIndexSet k,
          ∏ j : Fin k,
            (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)⁻¹ *
              ((M ^ (j.val + 1)).trace ^ (idx j).val) := by
    ext M
    rw [zonalPolyOnePart_def]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun]
  have hterm_diff : ∀ (idx : Fin k → Fin (k + 1)) (j : Fin k),
      DifferentiableAt ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦
        (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)⁻¹ *
          ((M ^ (j.val + 1)).trace ^ (idx j).val)) S := fun idx j ↦
    ((differentiableAt_trace_matrix_pow (j.val + 1) S).pow _).const_mul _
  have hprod_diff : ∀ idx : Fin k → Fin (k + 1),
      DifferentiableAt ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦
        ∏ j : Fin k,
          (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)⁻¹ *
            ((M ^ (j.val + 1)).trace ^ (idx j).val)) S := fun idx ↦
    differentiableAt_finset_prod Finset.univ fun j _ ↦ hterm_diff idx j
  have hsum_diff : DifferentiableAt ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦
      ∑ idx ∈ partitionIndexSet k,
        ∏ j : Fin k,
          (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)⁻¹ *
            ((M ^ (j.val + 1)).trace ^ (idx j).val)) S := by
    have heq : (fun M : Matrix (Fin d) (Fin d) ℝ ↦
        ∑ idx ∈ partitionIndexSet k,
          ∏ j : Fin k,
            (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)⁻¹ *
              ((M ^ (j.val + 1)).trace ^ (idx j).val)) =
        ∑ idx ∈ partitionIndexSet k, fun M : Matrix (Fin d) (Fin d) ℝ ↦
          ∏ j : Fin k,
            (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)⁻¹ *
              ((M ^ (j.val + 1)).trace ^ (idx j).val) := by
      ext M
      simp
    rw [heq]
    exact DifferentiableAt.sum fun idx _ ↦ hprod_diff idx
  rw [symMatrixGrad_smul _ hsum_diff,
    symMatrixGrad_sum _ fun idx _ ↦ hprod_diff idx, zonalPolyGradOnePart_def]
  congr 1
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [symMatrixGrad_prod _ fun j _ ↦ hterm_diff idx j]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [symMatrixGrad_smul (f := fun M ↦ (M ^ (l.val + 1)).trace ^ (idx l).val) _
      ((differentiableAt_trace_matrix_pow (l.val + 1) S).pow _),
    symMatrixGrad_pow (f := fun M ↦ (M ^ (l.val + 1)).trace)
      (differentiableAt_trace_matrix_pow (l.val + 1) S) _,
    symMatrixGrad_trace_matrix_pow (l.val + 1) hS, Nat.add_sub_cancel]
  have hprod_eq : (∏ j ∈ Finset.univ.erase l,
      (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val)⁻¹ *
        ((S ^ (j.val + 1)).trace ^ (idx j).val)) =
      ∏ j ∈ Finset.univ.erase l,
        ((S ^ (j.val + 1)).trace ^ (idx j).val) /
          (((idx j).val.factorial : ℝ) * (2 * ((j.val + 1 : ℕ) : ℝ)) ^ (idx j).val) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  rw [hprod_eq, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- Symmetry of $\nabla C_{(k)}(S)$ when $S$ is symmetric. -/
theorem zonalPolyGradOnePart_isSymm {d : ℕ} (k : ℕ) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) : (zonalPolyGradOnePart k S).IsSymm := by
  rw [← symMatrixGrad_zonalPolyOnePart k hS]
  exact symMatrixGrad_isSymm (zonalPolyOnePart k) S

/-- Evaluation at $k = 1$: $\nabla C_{(1)}(S) = I_d$. -/
@[simp]
theorem zonalPolyGradOnePart_one {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    zonalPolyGradOnePart 1 S = 1 := by
  rw [zonalPolyGradOnePart_def]
  have hset : partitionIndexSet 1 = {fun _ ↦ ⟨1, by omega⟩} := by
    ext idx
    simp only [mem_partitionIndexSet, Fin.sum_univ_one, Fin.val_zero, zero_add, one_mul,
      Finset.mem_singleton]
    constructor
    · intro h
      ext j
      fin_cases j
      simpa using h
    · rintro rfl
      rfl
  rw [hset, Finset.sum_singleton, Fin.sum_univ_one]
  norm_num [risingFactorial_one, smul_smul]

/-- Evaluation at $k = 2$: $\nabla C_{(2)}(S) = \tfrac{2}{3}[(\mathrm{tr}\,S) I_d + 2S]$. -/
theorem zonalPolyGradOnePart_two {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    zonalPolyGradOnePart 2 S =
      (2 / 3 : ℝ) • (S.trace • (1 : Matrix (Fin d) (Fin d) ℝ) + (2 : ℝ) • S) := by
  rw [zonalPolyGradOnePart_def]
  let idxA : Fin 2 → Fin 3 := ![⟨2, by omega⟩, ⟨0, by omega⟩]
  let idxB : Fin 2 → Fin 3 := ![⟨0, by omega⟩, ⟨1, by omega⟩]
  have hne : idxA ≠ idxB := by
    intro h
    have := congr_fun h 0
    simp [idxA, idxB] at this
  have hset : partitionIndexSet 2 = {idxA, idxB} := by
    ext idx
    simp only [mem_partitionIndexSet, Fin.sum_univ_two, Fin.val_zero, zero_add, one_mul,
      Fin.val_one, Nat.reduceAdd, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have h0 : (idx 0).val ≤ 2 := by omega
      have h1 : (idx 1).val ≤ 1 := by omega
      interval_cases h0v : (idx 0).val <;> interval_cases h1v : (idx 1).val <;> try omega
      · right
        ext j
        fin_cases j <;> simp [idxB, h0v, h1v]
      · left
        ext j
        fin_cases j <;> simp [idxA, h0v, h1v]
    · rintro (rfl | rfl) <;> simp [idxA, idxB]
  rw [hset, Finset.sum_pair hne, Fin.sum_univ_two, Fin.sum_univ_two]
  have hrf : risingFactorial (1 / 2) 2 = 3 / 4 := by
    rw [risingFactorial_succ, risingFactorial_one]
    norm_num
  rw [hrf]
  have her0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by
    ext j
    fin_cases j <;> simp
  have her1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by
    ext j
    fin_cases j <;> simp
  rw [her0, her1, Finset.prod_singleton, Finset.prod_singleton]
  simp only [idxA, idxB, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, Nat.factorial, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  norm_num
  module

end Papers.arxiv_2303_10290
