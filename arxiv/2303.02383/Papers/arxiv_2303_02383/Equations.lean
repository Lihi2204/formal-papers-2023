module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, Nikos I. Karachalios, Jesús
   Cuevas-Maraver, "Dissipative localised structures for the complex Discrete Ginzburg-Landau
   equation", arXiv:2303.02383 (v1), https://arxiv.org/abs/2303.02383v1, DOI:
   https://doi.org/10.1007/s00332-023-09904-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Sequence Spaces, Discrete Operators, Vector Fields, and Conserved Quantities

Foundational definitions and analytic bounds for the infinite-lattice equations of
`arXiv:2303.02383v1`:
1. Sequence space `ℓ^p(ℤ, ℂ)` embeddings (`‖w‖_s ≤ ‖w‖_r` for `1 ≤ r ≤ s ≤ ∞`).
2. Isometric lattice shift operators `shiftLeftCLM`, `shiftRightCLM`, and the bounded
   self-adjoint negative-semidefinite discrete Laplacian `discreteLaplacian` on `ℓ²(ℤ, ℂ)`.
3. Cubic local nonlinearity `cubicNonlin` (`|u_n|^2 u_n`) and nonlocal Ablowitz–Ladik
   nonlinearity `alNonlin` (`(ψ_{n+1} + ψ_{n-1}) |ψ_n|^2`), with `ℓ²` norm bounds and
   closed-ball Lipschitz estimates.
4. Vector fields `dglField`, `dnlsField`, `alField`, `unscaledDglField`, `unscaledDnlsField`,
   their time-scaling equivalences (`τ = α t`, `ε = 1/α`, `κ = β/α`), solution predicates,
   and conserved / functional quantities (`dnlsPower`, `dnlsHamiltonian`, `alModPower`,
   `alHamiltonian`).

## Main declarations

* `Papers.arxiv_2303_02383.lpNorm_linearMapOfLE_le`,
  `Papers.arxiv_2303_02383.norm_apply_le_l2`,
  `Papers.arxiv_2303_02383.tsum_norm_pow_six_le`,
  `Papers.arxiv_2303_02383.tsum_norm_pow_four_le`
* `Papers.arxiv_2303_02383.shiftLeftCLM`, `Papers.arxiv_2303_02383.shiftRightCLM`,
  `Papers.arxiv_2303_02383.discreteLaplacian`
* `Papers.arxiv_2303_02383.cubicNonlin`, `Papers.arxiv_2303_02383.alNonlin`
* `Papers.arxiv_2303_02383.dglField`, `Papers.arxiv_2303_02383.dnlsField`,
  `Papers.arxiv_2303_02383.alField`, `Papers.arxiv_2303_02383.unscaledDglField`,
  `Papers.arxiv_2303_02383.unscaledDnlsField`,
  `Papers.arxiv_2303_02383.hasDerivAt_unscaledDgl_iff_scaled`,
  `Papers.arxiv_2303_02383.hasDerivAt_unscaledDnls_iff_scaled`
* `Papers.arxiv_2303_02383.IsDGLSolOn`, `Papers.arxiv_2303_02383.IsDGLSolIco`,
  `Papers.arxiv_2303_02383.IsGlobalDGLSol`, `Papers.arxiv_2303_02383.IsGlobalDNLSSol`,
  `Papers.arxiv_2303_02383.IsGlobalALSol`
* `Papers.arxiv_2303_02383.dnlsPower`, `Papers.arxiv_2303_02383.dnlsHamiltonian`,
  `Papers.arxiv_2303_02383.alModPower`, `Papers.arxiv_2303_02383.alHamiltonian`

## Source correspondence

- `DGL_Solitons_V27_ARXIV.tex` Eqs. `\eqref{eq:GLE}`, `\eqref{eq:discrete}`,
  `\eqref{eq:scaledGLE}`, `\eqref{eq:scaleddiscrete}`, `\eqref{eq:AL}`,
  `\eqref{eq:scaledGLEN}`, `\eqref{eq:embeddings}`, and conserved functionals (L155–166).

## Formalization Notes

None in the definitions themselves; Section 2/3.1 discrepancies are documented in
`README.md#formalization-notes`.
-/

noncomputable section

open Complex Filter Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace lp NNReal

namespace Papers.arxiv_2303_02383

public section

/-! ## 1. Sequence Space Embeddings (`1 ≤ r ≤ s ≤ ∞`) -/

section Embeddings

/-- Continuous embedding norm bound on `ℓ^p(ℤ, ℂ)`: for `1 ≤ r ≤ s ≤ ∞`, the canonical
inclusion `lp.linearMapOfLE` satisfies `‖w‖_s ≤ ‖w‖_r`. -/
theorem lpNorm_linearMapOfLE_le {r s : ℝ≥0∞} (hr : 1 ≤ r) (hrs : r ≤ s)
    (w : ℓ^r(ℤ, ℂ)) :
    ‖lp.linearMapOfLE ℂ (fun _ : ℤ ↦ ℂ) hrs w‖ ≤ ‖w‖ := by
  have hr_ne0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  rcases eq_top_or_lt_top s with rfl | hs_top
  · refine lp.norm_le_of_forall_le (lp.norm_nonneg' w) fun n ↦ ?_
    rw [lp.coe_linearMapOfLE_apply]
    exact lp.norm_apply_le_norm hr_ne0 w n
  · have hr_top : r ≠ ⊤ := (hrs.trans_lt hs_top).ne
    have hs_ne0 : s ≠ 0 := (lt_of_lt_of_le (zero_lt_one.trans_le hr) hrs).ne'
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr_ne0 hr_top
    have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs_ne0 hs_top.ne
    have hrs_real : r.toReal ≤ s.toReal := ENNReal.toReal_mono hs_top.ne hrs
    by_cases hw : w = 0
    · subst hw; simp [lp.norm_zero]
    have hw_pos : 0 < ‖w‖ :=
      lt_of_le_of_ne (lp.norm_nonneg' w) (fun h ↦ hw (lp.norm_eq_zero_iff.mp h.symm))
    have hw_spos : 0 < ‖w‖ ^ s.toReal := Real.rpow_pos_of_pos hw_pos s.toReal
    have hw_rpos : 0 < ‖w‖ ^ r.toReal := Real.rpow_pos_of_pos hw_pos r.toReal
    refine lp.norm_le_of_forall_sum_le hs_pos (lp.norm_nonneg' w) fun S ↦ ?_
    have hdiv : ∑ n ∈ S, (‖w n‖ / ‖w‖) ^ s.toReal ≤ 1 := by
      calc ∑ n ∈ S, (‖w n‖ / ‖w‖) ^ s.toReal
        _ ≤ ∑ n ∈ S, (‖w n‖ / ‖w‖) ^ r.toReal := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have h0 : 0 ≤ ‖w n‖ / ‖w‖ := by positivity
          have h1 : ‖w n‖ / ‖w‖ ≤ 1 :=
            div_le_one_of_le₀ (lp.norm_apply_le_norm hr_ne0 w n) (lp.norm_nonneg' w)
          exact Real.rpow_le_rpow_of_exponent_ge' h0 h1 hr_pos.le hrs_real
        _ = (∑ n ∈ S, ‖w n‖ ^ r.toReal) / ‖w‖ ^ r.toReal := by
          simp_rw [Real.div_rpow (norm_nonneg _) hw_pos.le, Finset.sum_div]
        _ ≤ ‖w‖ ^ r.toReal / ‖w‖ ^ r.toReal := by
          gcongr
          exact lp.sum_rpow_le_norm_rpow hr_pos w S
        _ = 1 := div_self hw_rpos.ne'
    have hmul : (∑ n ∈ S, ‖w n‖ ^ s.toReal) / ‖w‖ ^ s.toReal ≤ 1 := by
      simpa only [Real.div_rpow (norm_nonneg _) hw_pos.le, Finset.sum_div] using hdiv
    have hfin := (div_le_one hw_spos).mp hmul
    simpa only [lp.coe_linearMapOfLE_apply, one_mul] using hfin

/-- Coordinatewise supremum bound in `ℓ²(ℤ, ℂ)`: `‖w n‖ ≤ ‖w‖`. -/
theorem norm_apply_le_l2 (w : ℓ²(ℤ, ℂ)) (n : ℤ) : ‖w n‖ ≤ ‖w‖ :=
  lp.norm_apply_le_norm (by simp) w n

/-- Sixth-power sum bound from the `ℓ² ↪ ℓ⁶` embedding:
`∑' n, ‖w n‖ ^ 6 ≤ ‖w‖ ^ 6`. -/
theorem tsum_norm_pow_six_le (w : ℓ²(ℤ, ℂ)) :
    Summable (fun n : ℤ ↦ ‖w n‖ ^ 6) ∧ ∑' n : ℤ, ‖w n‖ ^ 6 ≤ ‖w‖ ^ 6 := by
  have h26 : (2 : ℝ≥0∞) ≤ 6 := by norm_num
  let w6 : ℓ^(6 : ℝ≥0∞)(ℤ, ℂ) := lp.linearMapOfLE ℂ (fun _ : ℤ ↦ ℂ) h26 w
  have h6pos : 0 < (6 : ℝ≥0∞).toReal := by norm_num
  have h6 : (6 : ℝ≥0∞).toReal = ((6 : ℕ) : ℝ) := by norm_num
  have hfn : (fun n : ℤ ↦ ‖w6 n‖ ^ (6 : ℝ≥0∞).toReal) = fun n ↦ ‖w n‖ ^ 6 := by
    ext n; rw [lp.coe_linearMapOfLE_apply, h6, Real.rpow_natCast]
  have hmem : Summable (fun n : ℤ ↦ ‖w n‖ ^ 6) := by
    rw [← hfn]
    exact (lp.memℓp w6).summable h6pos
  have htsum : ∑' n : ℤ, ‖w n‖ ^ 6 = ‖w6‖ ^ 6 := by
    rw [← hfn]
    have h1 := lp.norm_rpow_eq_tsum h6pos w6
    rw [h6, Real.rpow_natCast] at h1
    exact h1.symm
  refine ⟨hmem, ?_⟩
  rw [htsum]
  have hle : ‖w6‖ ≤ ‖w‖ := lpNorm_linearMapOfLE_le (by norm_num) h26 w
  exact pow_le_pow_left₀ (lp.norm_nonneg' w6) hle 6

/-- Fourth-power sum bound from the `ℓ² ↪ ℓ⁴` embedding:
`∑' n, ‖w n‖ ^ 4 ≤ ‖w‖ ^ 4`. -/
theorem tsum_norm_pow_four_le (w : ℓ²(ℤ, ℂ)) :
    Summable (fun n : ℤ ↦ ‖w n‖ ^ 4) ∧ ∑' n : ℤ, ‖w n‖ ^ 4 ≤ ‖w‖ ^ 4 := by
  have h24 : (2 : ℝ≥0∞) ≤ 4 := by norm_num
  let w4 : ℓ^(4 : ℝ≥0∞)(ℤ, ℂ) := lp.linearMapOfLE ℂ (fun _ : ℤ ↦ ℂ) h24 w
  have h4pos : 0 < (4 : ℝ≥0∞).toReal := by norm_num
  have h4 : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
  have hfn : (fun n : ℤ ↦ ‖w4 n‖ ^ (4 : ℝ≥0∞).toReal) = fun n ↦ ‖w n‖ ^ 4 := by
    ext n; rw [lp.coe_linearMapOfLE_apply, h4, Real.rpow_natCast]
  have hmem : Summable (fun n : ℤ ↦ ‖w n‖ ^ 4) := by
    rw [← hfn]
    exact (lp.memℓp w4).summable h4pos
  have htsum : ∑' n : ℤ, ‖w n‖ ^ 4 = ‖w4‖ ^ 4 := by
    rw [← hfn]
    have h1 := lp.norm_rpow_eq_tsum h4pos w4
    rw [h4, Real.rpow_natCast] at h1
    exact h1.symm
  refine ⟨hmem, ?_⟩
  rw [htsum]
  have hle : ‖w4‖ ≤ ‖w‖ := lpNorm_linearMapOfLE_le (by norm_num) h24 w
  exact pow_le_pow_left₀ (lp.norm_nonneg' w4) hle 4

end Embeddings

/-! ## 2. Shifts and Discrete Laplacian on `ℓ²(ℤ, ℂ)` -/

section ShiftsAndLaplacian

private lemma memℓp_shift_add (u : ℓ²(ℤ, ℂ)) (k : ℤ) :
    Memℓp (fun n : ℤ ↦ u (n + k)) 2 := by
  refine memℓp_gen ?_
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hs : Summable (fun n : ℤ ↦ ‖u n‖ ^ (2 : ℝ≥0∞).toReal) := (lp.memℓp u).summable h2
  exact (Equiv.addRight k).summable_iff.mpr hs

private lemma norm_shift_add (u : ℓ²(ℤ, ℂ)) (k : ℤ) :
    ‖(⟨fun n : ℤ ↦ u (n + k), memℓp_shift_add u k⟩ : ℓ²(ℤ, ℂ))‖ = ‖u‖ := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsq : ‖(⟨fun n : ℤ ↦ u (n + k), memℓp_shift_add u k⟩ : ℓ²(ℤ, ℂ))‖ ^ (2 : ℝ≥0∞).toReal =
      ‖u‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
    exact (Equiv.addRight k).tsum_eq (fun m ↦ ‖u m‖ ^ (2 : ℝ≥0∞).toReal)
  exact Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) hsq

private lemma memℓp_shift_sub (u : ℓ²(ℤ, ℂ)) (k : ℤ) :
    Memℓp (fun n : ℤ ↦ u (n - k)) 2 := by
  simpa only [sub_eq_add_neg] using memℓp_shift_add u (-k)

private lemma norm_shift_sub (u : ℓ²(ℤ, ℂ)) (k : ℤ) :
    ‖(⟨fun n : ℤ ↦ u (n - k), memℓp_shift_sub u k⟩ : ℓ²(ℤ, ℂ))‖ = ‖u‖ := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsq : ‖(⟨fun n : ℤ ↦ u (n - k), memℓp_shift_sub u k⟩ : ℓ²(ℤ, ℂ))‖ ^ (2 : ℝ≥0∞).toReal =
      ‖u‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
    exact (Equiv.subRight k).tsum_eq (fun m ↦ ‖u m‖ ^ (2 : ℝ≥0∞).toReal)
  exact Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) hsq

/-- Left lattice shift `(shiftLeftCLM u)_n = u_{n + 1}` as a continuous linear map on
`ℓ²(ℤ, ℂ)`. -/
def shiftLeftCLM : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun n ↦ u (n + 1), memℓp_shift_add u 1⟩
      map_add' := fun u v ↦ by
        ext n
        change (u + v) (n + 1) = u (n + 1) + v (n + 1)
        rw [lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c u ↦ by
        ext n
        change (c • u) (n + 1) = ((RingHom.id ℂ) c) * u (n + 1)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
    1 (fun u ↦ by rw [one_mul]; exact (norm_shift_add u 1).le)

/-- Right lattice shift `(shiftRightCLM u)_n = u_{n - 1}` as a continuous linear map on
`ℓ²(ℤ, ℂ)`. -/
def shiftRightCLM : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun n ↦ u (n - 1), memℓp_shift_sub u 1⟩
      map_add' := fun u v ↦ by
        ext n
        change (u + v) (n - 1) = u (n - 1) + v (n - 1)
        rw [lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c u ↦ by
        ext n
        change (c • u) (n - 1) = ((RingHom.id ℂ) c) * u (n - 1)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
    1 (fun u ↦ by rw [one_mul]; exact (norm_shift_sub u 1).le)

@[simp]
theorem shiftLeftCLM_apply (u : ℓ²(ℤ, ℂ)) (n : ℤ) :
    shiftLeftCLM u n = u (n + 1) := by rfl

@[simp]
theorem shiftRightCLM_apply (u : ℓ²(ℤ, ℂ)) (n : ℤ) :
    shiftRightCLM u n = u (n - 1) := by rfl

theorem norm_shiftLeftCLM (u : ℓ²(ℤ, ℂ)) : ‖shiftLeftCLM u‖ = ‖u‖ :=
  norm_shift_add u 1

theorem norm_shiftRightCLM (u : ℓ²(ℤ, ℂ)) : ‖shiftRightCLM u‖ = ‖u‖ :=
  norm_shift_sub u 1

/-- Discrete Laplacian `(discreteLaplacian u)_n = u_{n + 1} - 2 u_n + u_{n - 1}` as a continuous
linear map on `ℓ²(ℤ, ℂ)`. -/
def discreteLaplacian : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  shiftLeftCLM - (2 : ℂ) • ContinuousLinearMap.id ℂ ℓ²(ℤ, ℂ) + shiftRightCLM

theorem discreteLaplacian_def :
    discreteLaplacian = shiftLeftCLM - (2 : ℂ) • ContinuousLinearMap.id ℂ ℓ²(ℤ, ℂ) +
      shiftRightCLM := by rfl

@[simp]
theorem discreteLaplacian_apply (u : ℓ²(ℤ, ℂ)) (n : ℤ) :
    discreteLaplacian u n = u (n + 1) - 2 * u n + u (n - 1) := by
  change (shiftLeftCLM u n - (2 : ℂ) * u n) + shiftRightCLM u n = _
  simp

theorem norm_discreteLaplacian_le (u : ℓ²(ℤ, ℂ)) :
    ‖discreteLaplacian u‖ ≤ 4 * ‖u‖ := by
  rw [discreteLaplacian_def]
  change ‖shiftLeftCLM u - (2 : ℂ) • u + shiftRightCLM u‖ ≤ 4 * ‖u‖
  calc ‖shiftLeftCLM u - (2 : ℂ) • u + shiftRightCLM u‖
    _ ≤ ‖shiftLeftCLM u - (2 : ℂ) • u‖ + ‖shiftRightCLM u‖ := norm_add_le _ _
    _ ≤ (‖shiftLeftCLM u‖ + ‖(2 : ℂ) • u‖) + ‖shiftRightCLM u‖ := by
      gcongr; exact norm_sub_le _ _
    _ = ‖u‖ + 2 * ‖u‖ + ‖u‖ := by
      rw [norm_shiftLeftCLM, norm_shiftRightCLM, norm_smul, Complex.norm_ofNat]
    _ = 4 * ‖u‖ := by ring

theorem inner_shiftLeftCLM_eq_shiftRightCLM (u v : ℓ²(ℤ, ℂ)) :
    ⟪shiftLeftCLM u, v⟫_ℂ = ⟪u, shiftRightCLM v⟫_ℂ := by
  simp_rw [lp.inner_eq_tsum, shiftLeftCLM_apply, shiftRightCLM_apply]
  have h1 : (∑' n : ℤ, ⟪u (n + 1), v n⟫_ℂ) =
      ∑' n : ℤ, ⟪u (n + 1), v ((n + 1) - 1)⟫_ℂ :=
    tsum_congr fun n ↦ by rw [add_sub_cancel_right]
  rw [h1]
  exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun m ↦ ⟪u m, v (m - 1)⟫_ℂ)

theorem inner_discreteLaplacian_self_eq (u : ℓ²(ℤ, ℂ)) :
    ⟪discreteLaplacian u, u⟫_ℂ = -((‖shiftLeftCLM u - u‖ ^ 2 : ℝ) : ℂ) := by
  have hswap : ⟪shiftRightCLM u, u⟫_ℂ = ⟪u, shiftLeftCLM u⟫_ℂ := by
    have h := congrArg conj (inner_shiftLeftCLM_eq_shiftRightCLM u u)
    simpa only [inner_conj_symm] using h.symm
  have hsub : ⟪discreteLaplacian u, u⟫_ℂ =
      ⟪shiftLeftCLM u, u⟫_ℂ - 2 * ⟪u, u⟫_ℂ + ⟪shiftRightCLM u, u⟫_ℂ := by
    rw [discreteLaplacian_def]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq,
      inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_ofNat]
  have hnorm : ((‖shiftLeftCLM u - u‖ ^ 2 : ℝ) : ℂ) =
      ⟪shiftLeftCLM u - u, shiftLeftCLM u - u⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hself : ⟪u, u⟫_ℂ = (‖u‖ : ℂ) ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hsl : ⟪shiftLeftCLM u, shiftLeftCLM u⟫_ℂ = (‖u‖ : ℂ) ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_shiftLeftCLM]; simp
  rw [hnorm, inner_sub_left, inner_sub_right, inner_sub_right, hsl, hsub, hself, hswap]
  ring

@[simp]
theorem im_inner_discreteLaplacian_self (u : ℓ²(ℤ, ℂ)) :
    (⟪discreteLaplacian u, u⟫_ℂ).im = 0 := by
  rw [inner_discreteLaplacian_self_eq, ← Complex.ofReal_neg, Complex.ofReal_im]

theorem re_inner_discreteLaplacian_self (u : ℓ²(ℤ, ℂ)) :
    (⟪discreteLaplacian u, u⟫_ℂ).re = -(‖shiftLeftCLM u - u‖ ^ 2) := by
  rw [inner_discreteLaplacian_self_eq, ← Complex.ofReal_neg, Complex.ofReal_re]

theorem neg_re_inner_discreteLaplacian_self_le (u : ℓ²(ℤ, ℂ)) :
    ‖shiftLeftCLM u - u‖ ^ 2 ≤ 4 * ‖u‖ ^ 2 := by
  have h := norm_add_le (shiftLeftCLM u) (-u)
  rw [← sub_eq_add_neg, norm_neg, norm_shiftLeftCLM, ← two_mul] at h
  calc ‖shiftLeftCLM u - u‖ ^ 2
    _ ≤ (2 * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = 4 * ‖u‖ ^ 2 := by ring

end ShiftsAndLaplacian

/-! ## 3. Cubic and Ablowitz–Ladik Nonlinearities on `ℓ²(ℤ, ℂ)` -/

section Nonlinearities

private lemma memℓp_cubic (u : ℓ²(ℤ, ℂ)) :
    Memℓp (fun n : ℤ ↦ ((‖u n‖ ^ 2 : ℝ) : ℂ) * u n) 2 := by
  refine Memℓp.mono' ((lp.memℓp u).const_smul (‖u‖ ^ 2)) fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Pi.smul_apply,
    norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  gcongr
  exact norm_apply_le_l2 u n

/-- Local cubic nonlinearity `(cubicNonlin u)_n = |u_n|^2 u_n` on `ℓ²(ℤ, ℂ)`. -/
def cubicNonlin (u : ℓ²(ℤ, ℂ)) : ℓ²(ℤ, ℂ) :=
  ⟨fun n ↦ ((‖u n‖ ^ 2 : ℝ) : ℂ) * u n, memℓp_cubic u⟩

@[simp]
theorem cubicNonlin_apply (u : ℓ²(ℤ, ℂ)) (n : ℤ) :
    cubicNonlin u n = ((‖u n‖ ^ 2 : ℝ) : ℂ) * u n := by rfl

theorem norm_cubicNonlin_le (u : ℓ²(ℤ, ℂ)) :
    ‖cubicNonlin u‖ ≤ ‖u‖ ^ 3 := by
  have hle : ∀ n : ℤ, ‖cubicNonlin u n‖ ≤ ‖(‖u‖ ^ 2 • u) n‖ := fun n ↦ by
    rw [cubicNonlin_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    gcongr
    exact norm_apply_le_l2 u n
  calc ‖cubicNonlin u‖
    _ ≤ ‖‖u‖ ^ 2 • u‖ := lp.norm_mono (by simp) hle
    _ = ‖u‖ ^ 3 := by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]; ring

private lemma norm_cubic_sub_pointwise (a b : ℂ) :
    ‖((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b‖ ≤
      (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2) * ‖a - b‖ := by
  have hid : ((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b =
      ((‖b‖ ^ 2 : ℝ) : ℂ) * (a - b) + ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * a := by
    push_cast; ring
  have hdiff : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := by
    rw [show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
    gcongr
    exact abs_norm_sub_norm_le a b
  rw [hid]
  calc ‖((‖b‖ ^ 2 : ℝ) : ℂ) * (a - b) + ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * a‖
    _ ≤ ‖((‖b‖ ^ 2 : ℝ) : ℂ) * (a - b)‖ + ‖((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * a‖ :=
      norm_add_le _ _
    _ = ‖b‖ ^ 2 * ‖a - b‖ + |‖a‖ ^ 2 - ‖b‖ ^ 2| * ‖a‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    _ ≤ ‖b‖ ^ 2 * ‖a - b‖ + ((‖a‖ + ‖b‖) * ‖a - b‖) * ‖a‖ := by gcongr
    _ = (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2) * ‖a - b‖ := by ring

theorem norm_cubicNonlin_sub_le (u v : ℓ²(ℤ, ℂ)) :
    ‖cubicNonlin u - cubicNonlin v‖ ≤
      (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖ := by
  let C : ℝ := ‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2
  have hC : 0 ≤ C := by positivity
  have hpt : ∀ n : ℤ, ‖(cubicNonlin u - cubicNonlin v) n‖ ≤ ‖(C • (u - v)) n‖ := fun n ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, cubicNonlin_apply, cubicNonlin_apply,
      lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC, lp.coeFn_sub,
      Pi.sub_apply]
    refine (norm_cubic_sub_pointwise (u n) (v n)).trans ?_
    have hle : ‖u n‖ ^ 2 + ‖u n‖ * ‖v n‖ + ‖v n‖ ^ 2 ≤ C := by
      dsimp [C]
      gcongr <;> [exact norm_apply_le_l2 u n; exact norm_apply_le_l2 u n;
        exact norm_apply_le_l2 v n; exact norm_apply_le_l2 v n]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  calc ‖cubicNonlin u - cubicNonlin v‖
    _ ≤ ‖C • (u - v)‖ := lp.norm_mono (by simp) hpt
    _ = C * ‖u - v‖ := by rw [norm_smul, Real.norm_of_nonneg hC]

theorem lipschitzOnWith_cubicNonlin (R : ℝ≥0) :
    LipschitzOnWith (3 * R ^ 2) cubicNonlin (closedBall 0 R) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u hu v hv
  rw [mem_closedBall_zero_iff] at hu hv
  rw [dist_eq_norm, dist_eq_norm]
  refine (norm_cubicNonlin_sub_le u v).trans ?_
  have hle : ‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2 ≤ ((3 * R ^ 2 : ℝ≥0) : ℝ) := by
    push_cast
    nlinarith [norm_nonneg u, norm_nonneg v]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private lemma memℓp_alNonlin (ψ : ℓ²(ℤ, ℂ)) :
    Memℓp (fun n : ℤ ↦ (ψ (n + 1) + ψ (n - 1)) * ((‖ψ n‖ ^ 2 : ℝ) : ℂ)) 2 := by
  have h2 : Memℓp (fun n : ℤ ↦ (shiftLeftCLM ψ + shiftRightCLM ψ) n) 2 :=
    lp.memℓp (shiftLeftCLM ψ + shiftRightCLM ψ)
  refine Memℓp.mono' (h2.const_smul (‖ψ‖ ^ 2)) fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Pi.smul_apply,
    norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have hpt : ‖ψ n‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    gcongr; exact norm_apply_le_l2 ψ n
  simpa only [lp.coeFn_add, Pi.add_apply, shiftLeftCLM_apply, shiftRightCLM_apply,
    mul_comm (‖ψ n‖ ^ 2)] using
    mul_le_mul_of_nonneg_right hpt (norm_nonneg (ψ (n + 1) + ψ (n - 1)))

/-- Nonlocal Ablowitz–Ladik nonlinearity `(alNonlin ψ)_n = (ψ_{n+1} + ψ_{n-1}) |ψ_n|^2` on
`ℓ²(ℤ, ℂ)`. -/
def alNonlin (ψ : ℓ²(ℤ, ℂ)) : ℓ²(ℤ, ℂ) :=
  ⟨fun n ↦ (ψ (n + 1) + ψ (n - 1)) * ((‖ψ n‖ ^ 2 : ℝ) : ℂ), memℓp_alNonlin ψ⟩

@[simp]
theorem alNonlin_apply (ψ : ℓ²(ℤ, ℂ)) (n : ℤ) :
    alNonlin ψ n = (ψ (n + 1) + ψ (n - 1)) * ((‖ψ n‖ ^ 2 : ℝ) : ℂ) := by rfl

theorem norm_alNonlin_le (ψ : ℓ²(ℤ, ℂ)) :
    ‖alNonlin ψ‖ ≤ 2 * ‖ψ‖ ^ 3 := by
  have hsum : ‖shiftLeftCLM ψ + shiftRightCLM ψ‖ ≤ 2 * ‖ψ‖ := by
    calc ‖shiftLeftCLM ψ + shiftRightCLM ψ‖
      _ ≤ ‖shiftLeftCLM ψ‖ + ‖shiftRightCLM ψ‖ := norm_add_le _ _
      _ = 2 * ‖ψ‖ := by rw [norm_shiftLeftCLM, norm_shiftRightCLM]; ring
  have hpt : ∀ n : ℤ, ‖alNonlin ψ n‖ ≤ ‖(‖ψ‖ ^ 2 • (shiftLeftCLM ψ + shiftRightCLM ψ)) n‖ :=
    fun n ↦ by
      rw [alNonlin_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
        lp.coeFn_add, Pi.add_apply, shiftLeftCLM_apply, shiftRightCLM_apply]
      rw [mul_comm]
      gcongr
      exact norm_apply_le_l2 ψ n
  calc ‖alNonlin ψ‖
    _ ≤ ‖‖ψ‖ ^ 2 • (shiftLeftCLM ψ + shiftRightCLM ψ)‖ := lp.norm_mono (by simp) hpt
    _ = ‖ψ‖ ^ 2 * ‖shiftLeftCLM ψ + shiftRightCLM ψ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    _ ≤ ‖ψ‖ ^ 2 * (2 * ‖ψ‖) := by gcongr
    _ = 2 * ‖ψ‖ ^ 3 := by ring

theorem norm_alNonlin_sub_le (u v : ℓ²(ℤ, ℂ)) :
    ‖alNonlin u - alNonlin v‖ ≤
      2 * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖ := by
  let S : ℓ²(ℤ, ℂ) → ℓ²(ℤ, ℂ) := fun w ↦ shiftLeftCLM w + shiftRightCLM w
  have hS_norm : ∀ w : ℓ²(ℤ, ℂ), ‖S w‖ ≤ 2 * ‖w‖ := fun w ↦ by
    dsimp [S]
    calc ‖shiftLeftCLM w + shiftRightCLM w‖
      _ ≤ ‖shiftLeftCLM w‖ + ‖shiftRightCLM w‖ := norm_add_le _ _
      _ = 2 * ‖w‖ := by rw [norm_shiftLeftCLM, norm_shiftRightCLM]; ring
  let M₁ : ℓ²(ℤ, ℂ) := ‖v‖ ^ 2 • S (u - v)
  let M₂ : ℓ²(ℤ, ℂ) := ((‖u‖ + ‖v‖) * ‖u - v‖) • S u
  have hpt : ∀ n : ℤ,
      ‖(alNonlin u - alNonlin v) n‖ ≤ ‖(lp.toNorm M₁ + lp.toNorm M₂) n‖ := fun n ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, alNonlin_apply, alNonlin_apply]
    have hid : (u (n + 1) + u (n - 1)) * ((‖u n‖ ^ 2 : ℝ) : ℂ) -
        (v (n + 1) + v (n - 1)) * ((‖v n‖ ^ 2 : ℝ) : ℂ) =
        ((‖v n‖ ^ 2 : ℝ) : ℂ) * ((u (n + 1) - v (n + 1)) + (u (n - 1) - v (n - 1))) +
          ((‖u n‖ ^ 2 - ‖v n‖ ^ 2 : ℝ) : ℂ) * (u (n + 1) + u (n - 1)) := by
      push_cast; ring
    have hdiff : |‖u n‖ ^ 2 - ‖v n‖ ^ 2| ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
      rw [show ‖u n‖ ^ 2 - ‖v n‖ ^ 2 = (‖u n‖ + ‖v n‖) * (‖u n‖ - ‖v n‖) by ring, abs_mul,
        abs_of_nonneg (by positivity)]
      gcongr
      · exact norm_apply_le_l2 u n
      · exact norm_apply_le_l2 v n
      · exact (abs_norm_sub_norm_le (u n) (v n)).trans (by
          simpa only [lp.coeFn_sub, Pi.sub_apply] using norm_apply_le_l2 (u - v) n)
    have h1 : ‖((‖v n‖ ^ 2 : ℝ) : ℂ) * ((u (n + 1) - v (n + 1)) + (u (n - 1) - v (n - 1)))‖ ≤
        ‖v‖ ^ 2 * ‖S (u - v) n‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have hSn : S (u - v) n = (u (n + 1) - v (n + 1)) + (u (n - 1) - v (n - 1)) := by
        simp [S]
      rw [← hSn]
      gcongr
      exact norm_apply_le_l2 v n
    have h2 : ‖((‖u n‖ ^ 2 - ‖v n‖ ^ 2 : ℝ) : ℂ) * (u (n + 1) + u (n - 1))‖ ≤
        ((‖u‖ + ‖v‖) * ‖u - v‖) * ‖S u n‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hSn : S u n = u (n + 1) + u (n - 1) := by simp [S]
      rw [← hSn]
      gcongr
    have hto1 : (lp.toNorm M₁) n = ‖M₁ n‖ := rfl
    have hto2 : (lp.toNorm M₂) n = ‖M₂ n‖ := rfl
    calc ‖(u (n + 1) + u (n - 1)) * ((‖u n‖ ^ 2 : ℝ) : ℂ) -
          (v (n + 1) + v (n - 1)) * ((‖v n‖ ^ 2 : ℝ) : ℂ)‖
      _ ≤ ‖((‖v n‖ ^ 2 : ℝ) : ℂ) * ((u (n + 1) - v (n + 1)) + (u (n - 1) - v (n - 1)))‖ +
          ‖((‖u n‖ ^ 2 - ‖v n‖ ^ 2 : ℝ) : ℂ) * (u (n + 1) + u (n - 1))‖ := by
        rw [hid]; exact norm_add_le _ _
      _ ≤ ‖v‖ ^ 2 * ‖S (u - v) n‖ + ((‖u‖ + ‖v‖) * ‖u - v‖) * ‖S u n‖ :=
        add_le_add h1 h2
      _ = ‖M₁ n‖ + ‖M₂ n‖ := by
        simp only [M₁, M₂, lp.coeFn_smul, Pi.smul_apply, norm_smul,
          Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_of_nonneg (by positivity : 0 ≤ (‖u‖ + ‖v‖) * ‖u - v‖)]
      _ = ‖(lp.toNorm M₁ + lp.toNorm M₂) n‖ := by
        rw [lp.coeFn_add, Pi.add_apply, hto1, hto2, Real.norm_of_nonneg (by positivity)]
  calc ‖alNonlin u - alNonlin v‖
    _ ≤ ‖lp.toNorm M₁ + lp.toNorm M₂‖ := lp.norm_mono (by simp) hpt
    _ ≤ ‖lp.toNorm M₁‖ + ‖lp.toNorm M₂‖ := norm_add_le _ _
    _ = ‖M₁‖ + ‖M₂‖ := by rw [lp.norm_toNorm, lp.norm_toNorm]
    _ = ‖v‖ ^ 2 * ‖S (u - v)‖ + ((‖u‖ + ‖v‖) * ‖u - v‖) * ‖S u‖ := by
      simp only [M₁, M₂, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (by positivity : 0 ≤ (‖u‖ + ‖v‖) * ‖u - v‖)]
    _ ≤ ‖v‖ ^ 2 * (2 * ‖u - v‖) + ((‖u‖ + ‖v‖) * ‖u - v‖) * (2 * ‖u‖) := by
      gcongr
      · exact hS_norm _
      · exact hS_norm _
    _ = 2 * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) * ‖u - v‖ := by ring

theorem lipschitzOnWith_alNonlin (R : ℝ≥0) :
    LipschitzOnWith (6 * R ^ 2) alNonlin (closedBall 0 R) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u hu v hv
  rw [mem_closedBall_zero_iff] at hu hv
  rw [dist_eq_norm, dist_eq_norm]
  refine (norm_alNonlin_sub_le u v).trans ?_
  have hle : 2 * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) ≤ ((6 * R ^ 2 : ℝ≥0) : ℝ) := by
    push_cast
    nlinarith [norm_nonneg u, norm_nonneg v]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

end Nonlinearities

/-! ## 4. DGL, DNLS, AL Vector Fields, Time Scaling, and Solution Predicates -/

section VectorFields

/-- Scaled complex discrete Ginzburg–Landau (DGL) vector field on `ℓ²(ℤ, ℂ)`:
`(dglField ε₁ ε₂ ε₃ κ u)_n = ε₁ u_n + (ε₂ + i)(u_{n+1} - 2 u_n + u_{n-1})
  - (ε₃ + i κ) |u_n|^2 u_n`, obtained by multiplying `\eqref{eq:scaledGLEN}` by `-i`. -/
def dglField (ε₁ ε₂ ε₃ κ : ℝ) (u : ℓ²(ℤ, ℂ)) : ℓ²(ℤ, ℂ) :=
  (ε₁ : ℂ) • u + ((ε₂ : ℂ) + I) • discreteLaplacian u -
    ((ε₃ : ℂ) + I * (κ : ℂ)) • cubicNonlin u

theorem dglField_def (ε₁ ε₂ ε₃ κ : ℝ) :
    dglField ε₁ ε₂ ε₃ κ = fun u ↦
      (ε₁ : ℂ) • u + ((ε₂ : ℂ) + I) • discreteLaplacian u -
        ((ε₃ : ℂ) + I * (κ : ℂ)) • cubicNonlin u := by rfl

@[simp]
theorem dglField_apply (ε₁ ε₂ ε₃ κ : ℝ) (u : ℓ²(ℤ, ℂ)) (n : ℤ) :
    dglField ε₁ ε₂ ε₃ κ u n =
      (ε₁ : ℂ) * u n + ((ε₂ : ℂ) + I) * (u (n + 1) - 2 * u n + u (n - 1)) -
        ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖u n‖ ^ 2 : ℝ) : ℂ) * u n) := by
  change (ε₁ : ℂ) * u n + ((ε₂ : ℂ) + I) * discreteLaplacian u n -
    ((ε₃ : ℂ) + I * (κ : ℂ)) * cubicNonlin u n = _
  simp

/-- Scaled discrete nonlinear Schrödinger (DNLS) vector field on `ℓ²(ℤ, ℂ)`:
`(dnlsField κ φ)_n = i (φ_{n+1} - 2 φ_n + φ_{n-1}) - i κ |φ_n|^2 φ_n`,
matching `\eqref{eq:scaleddiscrete}`. -/
def dnlsField (κ : ℝ) (φ : ℓ²(ℤ, ℂ)) : ℓ²(ℤ, ℂ) :=
  I • discreteLaplacian φ - (I * (κ : ℂ)) • cubicNonlin φ

theorem dnlsField_def (κ : ℝ) :
    dnlsField κ = fun φ ↦ I • discreteLaplacian φ - (I * (κ : ℂ)) • cubicNonlin φ := by rfl

@[simp]
theorem dnlsField_apply (κ : ℝ) (φ : ℓ²(ℤ, ℂ)) (n : ℤ) :
    dnlsField κ φ n =
      I * (φ (n + 1) - 2 * φ n + φ (n - 1)) -
        I * (κ : ℂ) * (((‖φ n‖ ^ 2 : ℝ) : ℂ) * φ n) := by
  change I * discreteLaplacian φ n - (I * (κ : ℂ)) * cubicNonlin φ n = _
  simp [mul_assoc]

theorem dglField_zero_eq_dnlsField (κ : ℝ) : dglField 0 0 0 κ = dnlsField κ := by
  ext φ n; simp

/-- Ablowitz–Ladik (AL) lattice vector field on `ℓ²(ℤ, ℂ)`:
`(alField κ ψ)_n = i (ψ_{n+1} - 2 ψ_n + ψ_{n-1}) - i κ (ψ_{n+1} + ψ_{n-1}) |ψ_n|^2`,
matching `\eqref{eq:AL}`. -/
def alField (κ : ℝ) (ψ : ℓ²(ℤ, ℂ)) : ℓ²(ℤ, ℂ) :=
  I • discreteLaplacian ψ - (I * (κ : ℂ)) • alNonlin ψ

theorem alField_def (κ : ℝ) :
    alField κ = fun ψ ↦ I • discreteLaplacian ψ - (I * (κ : ℂ)) • alNonlin ψ := by rfl

@[simp]
theorem alField_apply (κ : ℝ) (ψ : ℓ²(ℤ, ℂ)) (n : ℤ) :
    alField κ ψ n =
      I * (ψ (n + 1) - 2 * ψ n + ψ (n - 1)) -
        I * (κ : ℂ) * ((ψ (n + 1) + ψ (n - 1)) * ((‖ψ n‖ ^ 2 : ℝ) : ℂ)) := by
  change I * discreteLaplacian ψ n - (I * (κ : ℂ)) * alNonlin ψ n = _
  simp [mul_assoc]

/-- Unscaled DGL vector field `\eqref{eq:GLE}` on `ℓ²(ℤ, ℂ)`:
`du_n/dt = u_n + (1 + i α)(u_{n+1} - 2 u_n + u_{n-1}) - (1 + i β) |u_n|^2 u_n`. -/
def unscaledDglField (α β : ℝ) (u : ℓ²(ℤ, ℂ)) : ℓ²(ℤ, ℂ) :=
  u + (1 + I * (α : ℂ)) • discreteLaplacian u - (1 + I * (β : ℂ)) • cubicNonlin u

theorem unscaledDglField_def (α β : ℝ) :
    unscaledDglField α β = fun u ↦
      u + (1 + I * (α : ℂ)) • discreteLaplacian u - (1 + I * (β : ℂ)) • cubicNonlin u := by rfl

@[simp]
theorem unscaledDglField_apply (α β : ℝ) (u : ℓ²(ℤ, ℂ)) (n : ℤ) :
    unscaledDglField α β u n =
      u n + (1 + I * (α : ℂ)) * (u (n + 1) - 2 * u n + u (n - 1)) -
        (1 + I * (β : ℂ)) * (((‖u n‖ ^ 2 : ℝ) : ℂ) * u n) := by
  change u n + (1 + I * (α : ℂ)) * discreteLaplacian u n -
    (1 + I * (β : ℂ)) * cubicNonlin u n = _
  simp

/-- Unscaled DNLS vector field `\eqref{eq:discrete}` on `ℓ²(ℤ, ℂ)`:
`i dφ_n/dt = -α (φ_{n+1} + φ_{n-1} - 2 φ_n) + β |φ_n|^2 φ_n`. -/
def unscaledDnlsField (α β : ℝ) (φ : ℓ²(ℤ, ℂ)) : ℓ²(ℤ, ℂ) :=
  (I * (α : ℂ)) • discreteLaplacian φ - (I * (β : ℂ)) • cubicNonlin φ

theorem unscaledDnlsField_def (α β : ℝ) :
    unscaledDnlsField α β = fun φ ↦
      (I * (α : ℂ)) • discreteLaplacian φ - (I * (β : ℂ)) • cubicNonlin φ := by rfl

@[simp]
theorem unscaledDnlsField_apply (α β : ℝ) (φ : ℓ²(ℤ, ℂ)) (n : ℤ) :
    unscaledDnlsField α β φ n =
      (I * (α : ℂ)) * (φ (n + 1) - 2 * φ n + φ (n - 1)) -
        (I * (β : ℂ)) * (((‖φ n‖ ^ 2 : ℝ) : ℂ) * φ n) := by
  change (I * (α : ℂ)) * discreteLaplacian φ n - (I * (β : ℂ)) * cubicNonlin φ n = _
  simp

theorem unscaledDglField_eq_smul_dglField {α β : ℝ} (hα : α ≠ 0) (u : ℓ²(ℤ, ℂ)) :
    unscaledDglField α β u = α • dglField (1 / α) (1 / α) (1 / α) (β / α) u := by
  ext n
  simp only [unscaledDglField_apply, lp.coeFn_smul, Pi.smul_apply, dglField_apply,
    Complex.real_smul]
  push_cast
  field_simp [hα]

theorem unscaledDnlsField_eq_smul_dnlsField {α β : ℝ} (hα : α ≠ 0) (φ : ℓ²(ℤ, ℂ)) :
    unscaledDnlsField α β φ = α • dnlsField (β / α) φ := by
  ext n
  simp only [unscaledDnlsField_apply, lp.coeFn_smul, Pi.smul_apply, dnlsField_apply,
    Complex.real_smul]
  push_cast
  field_simp [hα]

/-- Time-scaling equivalence between unscaled DGL `\eqref{eq:GLE}` and scaled DGL
`\eqref{eq:scaledGLE}` via `τ = α t`, `ε = 1/α`, `κ = β/α` (`α ≠ 0`). -/
theorem hasDerivAt_unscaledDgl_iff_scaled {α β : ℝ} (hα : α ≠ 0) {u : ℝ → ℓ²(ℤ, ℂ)}
    {t : ℝ} :
    HasDerivAt (fun s ↦ u (α * s)) (unscaledDglField α β (u (α * t))) t ↔
      HasDerivAt u (dglField (1 / α) (1 / α) (1 / α) (β / α) (u (α * t))) (α * t) := by
  rw [unscaledDglField_eq_smul_dglField hα]
  constructor
  · intro h
    have hdiv : HasDerivAt (fun τ : ℝ ↦ τ / α) (1 / α) (α * t) :=
      (hasDerivAt_id' (α * t)).div_const α
    have h1 : HasDerivAt (fun s ↦ u (α * s))
        (α • dglField (1 / α) (1 / α) (1 / α) (β / α) (u (α * t))) ((α * t) / α) := by
      rwa [mul_div_cancel_left₀ t hα]
    have hcomp := h1.scomp (α * t) hdiv
    have hfn : (fun τ ↦ u (α * (τ / α))) = u := by
      ext τ; rw [mul_div_cancel₀ _ hα]
    have hsmul : (1 / α) • (α • dglField (1 / α) (1 / α) (1 / α) (β / α) (u (α * t))) =
        dglField (1 / α) (1 / α) (1 / α) (β / α) (u (α * t)) := by
      rw [smul_smul, one_div, inv_mul_cancel₀ hα, one_smul]
    change HasDerivAt (fun τ ↦ u (α * (τ / α))) _ (α * t) at hcomp
    rwa [hfn, hsmul] at hcomp
  · intro h
    have hmul : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul α
    simpa only [Function.comp_def] using h.scomp t hmul

/-- Time-scaling equivalence between unscaled DNLS `\eqref{eq:discrete}` and scaled DNLS
`\eqref{eq:scaleddiscrete}` via `τ = α t`, `κ = β/α` (`α ≠ 0`). -/
theorem hasDerivAt_unscaledDnls_iff_scaled {α β : ℝ} (hα : α ≠ 0) {φ : ℝ → ℓ²(ℤ, ℂ)}
    {t : ℝ} :
    HasDerivAt (fun s ↦ φ (α * s)) (unscaledDnlsField α β (φ (α * t))) t ↔
      HasDerivAt φ (dnlsField (β / α) (φ (α * t))) (α * t) := by
  rw [unscaledDnlsField_eq_smul_dnlsField hα]
  constructor
  · intro h
    have hdiv : HasDerivAt (fun τ : ℝ ↦ τ / α) (1 / α) (α * t) :=
      (hasDerivAt_id' (α * t)).div_const α
    have h1 : HasDerivAt (fun s ↦ φ (α * s)) (α • dnlsField (β / α) (φ (α * t)))
        ((α * t) / α) := by
      rwa [mul_div_cancel_left₀ t hα]
    have hcomp := h1.scomp (α * t) hdiv
    have hfn : (fun τ ↦ φ (α * (τ / α))) = φ := by
      ext τ; rw [mul_div_cancel₀ _ hα]
    have hsmul : (1 / α) • (α • dnlsField (β / α) (φ (α * t))) =
        dnlsField (β / α) (φ (α * t)) := by
      rw [smul_smul, one_div, inv_mul_cancel₀ hα, one_smul]
    change HasDerivAt (fun τ ↦ φ (α * (τ / α))) _ (α * t) at hcomp
    rwa [hfn, hsmul] at hcomp
  · intro h
    have hmul : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul α
    simpa only [Function.comp_def] using h.scomp t hmul

/-- Lipschitz constant on `closedBall 0 R` for `dglField`. -/
theorem lipschitzOnWith_dglField (ε₁ ε₂ ε₃ κ : ℝ) (R : ℝ≥0) :
    LipschitzOnWith
      (⟨|ε₁| + 4 * ‖(ε₂ : ℂ) + I‖ + 3 * ‖(ε₃ : ℂ) + I * (κ : ℂ)‖ * (R : ℝ) ^ 2,
        by positivity⟩ : ℝ≥0)
      (dglField ε₁ ε₂ ε₃ κ) (closedBall 0 R) := by
  let L : ℝ≥0 :=
    ⟨|ε₁| + 4 * ‖(ε₂ : ℂ) + I‖ + 3 * ‖(ε₃ : ℂ) + I * (κ : ℂ)‖ * (R : ℝ) ^ 2, by positivity⟩
  have hL : (L : ℝ) = |ε₁| + 4 * ‖(ε₂ : ℂ) + I‖ + 3 * ‖(ε₃ : ℂ) + I * (κ : ℂ)‖ * (R : ℝ) ^ 2 :=
    rfl
  change LipschitzOnWith L (dglField ε₁ ε₂ ε₃ κ) (closedBall 0 R)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u hu v hv
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : dglField ε₁ ε₂ ε₃ κ u - dglField ε₁ ε₂ ε₃ κ v =
      (ε₁ : ℂ) • (u - v) + ((ε₂ : ℂ) + I) • discreteLaplacian (u - v) -
        ((ε₃ : ℂ) + I * (κ : ℂ)) • (cubicNonlin u - cubicNonlin v) := by
    ext n
    simp only [lp.coeFn_sub, Pi.sub_apply, dglField_apply, lp.coeFn_add, Pi.add_apply,
      lp.coeFn_smul, Pi.smul_apply, discreteLaplacian_apply, cubicNonlin_apply, smul_eq_mul]
    ring
  have hcubic := (lipschitzOnWith_cubicNonlin R).dist_le_mul u hu v hv
  rw [dist_eq_norm, dist_eq_norm] at hcubic
  rw [hdiff]
  calc ‖(ε₁ : ℂ) • (u - v) + ((ε₂ : ℂ) + I) • discreteLaplacian (u - v) -
        ((ε₃ : ℂ) + I * (κ : ℂ)) • (cubicNonlin u - cubicNonlin v)‖
    _ ≤ ‖(ε₁ : ℂ) • (u - v) + ((ε₂ : ℂ) + I) • discreteLaplacian (u - v)‖ +
        ‖((ε₃ : ℂ) + I * (κ : ℂ)) • (cubicNonlin u - cubicNonlin v)‖ := norm_sub_le _ _
    _ ≤ (‖(ε₁ : ℂ) • (u - v)‖ + ‖((ε₂ : ℂ) + I) • discreteLaplacian (u - v)‖) +
        ‖((ε₃ : ℂ) + I * (κ : ℂ)) • (cubicNonlin u - cubicNonlin v)‖ := by
      gcongr; exact norm_add_le _ _
    _ ≤ |ε₁| * ‖u - v‖ + ‖(ε₂ : ℂ) + I‖ * (4 * ‖u - v‖) +
        ‖(ε₃ : ℂ) + I * (κ : ℂ)‖ * (3 * (R : ℝ) ^ 2 * ‖u - v‖) := by
      simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      · exact norm_discreteLaplacian_le _
      · exact_mod_cast hcubic
    _ = (L : ℝ) * ‖u - v‖ := by rw [hL]; ring

/-- Norm bound on `closedBall 0 R` for `dglField`. -/
theorem norm_dglField_le_on_closedBall (ε₁ ε₂ ε₃ κ : ℝ) (R : ℝ≥0)
    {u : ℓ²(ℤ, ℂ)} (hu : u ∈ closedBall (0 : ℓ²(ℤ, ℂ)) R) :
    ‖dglField ε₁ ε₂ ε₃ κ u‖ ≤
      (|ε₁| + 4 * ‖(ε₂ : ℂ) + I‖ + ‖(ε₃ : ℂ) + I * (κ : ℂ)‖ * (R : ℝ) ^ 2) * (R : ℝ) := by
  rw [mem_closedBall_zero_iff] at hu
  have h1 : ‖(ε₁ : ℂ) • u‖ ≤ |ε₁| * (R : ℝ) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  have h2 : ‖((ε₂ : ℂ) + I) • discreteLaplacian u‖ ≤ 4 * ‖(ε₂ : ℂ) + I‖ * (R : ℝ) := by
    rw [norm_smul]
    calc ‖(ε₂ : ℂ) + I‖ * ‖discreteLaplacian u‖
      _ ≤ ‖(ε₂ : ℂ) + I‖ * (4 * ‖u‖) := by gcongr; exact norm_discreteLaplacian_le u
      _ ≤ ‖(ε₂ : ℂ) + I‖ * (4 * (R : ℝ)) := by gcongr
      _ = 4 * ‖(ε₂ : ℂ) + I‖ * (R : ℝ) := by ring
  have h3 : ‖((ε₃ : ℂ) + I * (κ : ℂ)) • cubicNonlin u‖ ≤
      ‖(ε₃ : ℂ) + I * (κ : ℂ)‖ * (R : ℝ) ^ 3 := by
    rw [norm_smul]
    calc ‖(ε₃ : ℂ) + I * (κ : ℂ)‖ * ‖cubicNonlin u‖
      _ ≤ ‖(ε₃ : ℂ) + I * (κ : ℂ)‖ * ‖u‖ ^ 3 := by gcongr; exact norm_cubicNonlin_le u
      _ ≤ ‖(ε₃ : ℂ) + I * (κ : ℂ)‖ * (R : ℝ) ^ 3 := by gcongr
  rw [dglField_def]
  calc ‖(ε₁ : ℂ) • u + ((ε₂ : ℂ) + I) • discreteLaplacian u -
        ((ε₃ : ℂ) + I * (κ : ℂ)) • cubicNonlin u‖
    _ ≤ ‖(ε₁ : ℂ) • u + ((ε₂ : ℂ) + I) • discreteLaplacian u‖ +
        ‖((ε₃ : ℂ) + I * (κ : ℂ)) • cubicNonlin u‖ := norm_sub_le _ _
    _ ≤ (‖(ε₁ : ℂ) • u‖ + ‖((ε₂ : ℂ) + I) • discreteLaplacian u‖) +
        ‖((ε₃ : ℂ) + I * (κ : ℂ)) • cubicNonlin u‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (|ε₁| * (R : ℝ) + 4 * ‖(ε₂ : ℂ) + I‖ * (R : ℝ)) +
        ‖(ε₃ : ℂ) + I * (κ : ℂ)‖ * (R : ℝ) ^ 3 := by gcongr
    _ = (|ε₁| + 4 * ‖(ε₂ : ℂ) + I‖ + ‖(ε₃ : ℂ) + I * (κ : ℂ)‖ * (R : ℝ) ^ 2) * (R : ℝ) := by
      ring

/-- Lipschitz constant on `closedBall 0 R` for `dnlsField`. -/
theorem lipschitzOnWith_dnlsField (κ : ℝ) (R : ℝ≥0) :
    LipschitzOnWith (⟨4 + 3 * |κ| * (R : ℝ) ^ 2, by positivity⟩ : ℝ≥0)
      (dnlsField κ) (closedBall 0 R) := by
  simpa only [dglField_zero_eq_dnlsField, abs_zero, Complex.ofReal_zero, zero_add,
    Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul] using
    lipschitzOnWith_dglField 0 0 0 κ R

/-- Lipschitz constant on `closedBall 0 R` for `alField`. -/
theorem lipschitzOnWith_alField (κ : ℝ) (R : ℝ≥0) :
    LipschitzOnWith (⟨4 + 6 * |κ| * (R : ℝ) ^ 2, by positivity⟩ : ℝ≥0)
      (alField κ) (closedBall 0 R) := by
  let L : ℝ≥0 := ⟨4 + 6 * |κ| * (R : ℝ) ^ 2, by positivity⟩
  have hL : (L : ℝ) = 4 + 6 * |κ| * (R : ℝ) ^ 2 := rfl
  change LipschitzOnWith L (alField κ) (closedBall 0 R)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u hu v hv
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : alField κ u - alField κ v =
      I • discreteLaplacian (u - v) - (I * (κ : ℂ)) • (alNonlin u - alNonlin v) := by
    ext n
    simp only [lp.coeFn_sub, Pi.sub_apply, alField_apply, lp.coeFn_smul, Pi.smul_apply,
      discreteLaplacian_apply, alNonlin_apply, smul_eq_mul]
    ring
  have hal := (lipschitzOnWith_alNonlin R).dist_le_mul u hu v hv
  rw [dist_eq_norm, dist_eq_norm] at hal
  rw [hdiff]
  calc ‖I • discreteLaplacian (u - v) - (I * (κ : ℂ)) • (alNonlin u - alNonlin v)‖
    _ ≤ ‖I • discreteLaplacian (u - v)‖ + ‖(I * (κ : ℂ)) • (alNonlin u - alNonlin v)‖ :=
      norm_sub_le _ _
    _ ≤ 1 * (4 * ‖u - v‖) + |κ| * (6 * (R : ℝ) ^ 2 * ‖u - v‖) := by
      simp only [norm_smul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      gcongr
      · exact norm_discreteLaplacian_le _
      · exact_mod_cast hal
    _ = (L : ℝ) * ‖u - v‖ := by rw [hL]; ring

/-- Norm bound on `closedBall 0 R` for `alField`. -/
theorem norm_alField_le_on_closedBall (κ : ℝ) (R : ℝ≥0)
    {ψ : ℓ²(ℤ, ℂ)} (hψ : ψ ∈ closedBall (0 : ℓ²(ℤ, ℂ)) R) :
    ‖alField κ ψ‖ ≤ (4 + 2 * |κ| * (R : ℝ) ^ 2) * (R : ℝ) := by
  rw [mem_closedBall_zero_iff] at hψ
  rw [alField_def]
  calc ‖I • discreteLaplacian ψ - (I * (κ : ℂ)) • alNonlin ψ‖
    _ ≤ ‖I • discreteLaplacian ψ‖ + ‖(I * (κ : ℂ)) • alNonlin ψ‖ := norm_sub_le _ _
    _ ≤ 1 * (4 * ‖ψ‖) + |κ| * (2 * ‖ψ‖ ^ 3) := by
      simp only [norm_smul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      gcongr
      · exact norm_discreteLaplacian_le ψ
      · exact norm_alNonlin_le ψ
    _ ≤ 1 * (4 * (R : ℝ)) + |κ| * (2 * (R : ℝ) ^ 3) := by gcongr
    _ = (4 + 2 * |κ| * (R : ℝ) ^ 2) * (R : ℝ) := by ring

theorem locallyLipschitz_dglField (ε₁ ε₂ ε₃ κ : ℝ) :
    LocallyLipschitzOn Set.univ (dglField ε₁ ε₂ ε₃ κ) := by
  intro x _
  let R : ℝ≥0 := ⟨‖x‖ + 1, by positivity⟩
  have hR : (R : ℝ) = ‖x‖ + 1 := rfl
  refine ⟨_, closedBall x 1, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x zero_lt_one),
    (lipschitzOnWith_dglField ε₁ ε₂ ε₃ κ R).mono fun y hy ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  rw [mem_closedBall_iff_norm] at hy
  exact (norm_le_norm_sub_add y x).trans (by rw [hR]; linarith)

theorem locallyLipschitz_dnlsField (κ : ℝ) :
    LocallyLipschitzOn Set.univ (dnlsField κ) := by
  simpa only [dglField_zero_eq_dnlsField] using locallyLipschitz_dglField 0 0 0 κ

theorem locallyLipschitz_alField (κ : ℝ) :
    LocallyLipschitzOn Set.univ (alField κ) := by
  intro x _
  let R : ℝ≥0 := ⟨‖x‖ + 1, by positivity⟩
  have hR : (R : ℝ) = ‖x‖ + 1 := rfl
  refine ⟨_, closedBall x 1, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x zero_lt_one),
    (lipschitzOnWith_alField κ R).mono fun y hy ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  rw [mem_closedBall_iff_norm] at hy
  exact (norm_le_norm_sub_add y x).trans (by rw [hR]; linarith)

theorem continuous_dglField (ε₁ ε₂ ε₃ κ : ℝ) : Continuous (dglField ε₁ ε₂ ε₃ κ) :=
  continuousOn_univ.mp (locallyLipschitz_dglField ε₁ ε₂ ε₃ κ).continuousOn

theorem continuous_dnlsField (κ : ℝ) : Continuous (dnlsField κ) :=
  continuousOn_univ.mp (locallyLipschitz_dnlsField κ).continuousOn

theorem continuous_alField (κ : ℝ) : Continuous (alField κ) :=
  continuousOn_univ.mp (locallyLipschitz_alField κ).continuousOn

/-! ### Solution Predicates and Conserved Functionals -/

/-- A local solution of the DGL system `\eqref{eq:scaledGLEN}` on `[0, T]` in `ℓ²(ℤ, ℂ)`. -/
def IsDGLSolOn (ε₁ ε₂ ε₃ κ : ℝ) (u₀ : ℓ²(ℤ, ℂ)) (T : ℝ)
    (u : ℝ → ℓ²(ℤ, ℂ)) : Prop :=
  ODE.IsLocalForwardODESol (dglField ε₁ ε₂ ε₃ κ) Set.univ u₀ T u

theorem isDGLSolOn_def (ε₁ ε₂ ε₃ κ : ℝ) (u₀ : ℓ²(ℤ, ℂ)) (T : ℝ) (u : ℝ → ℓ²(ℤ, ℂ)) :
    IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ T u =
      ODE.IsLocalForwardODESol (dglField ε₁ ε₂ ε₃ κ) Set.univ u₀ T u := by rfl

@[simp]
theorem isDGLSolOn_iff {ε₁ ε₂ ε₃ κ : ℝ} {u₀ : ℓ²(ℤ, ℂ)} {T : ℝ} {u : ℝ → ℓ²(ℤ, ℂ)} :
    IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ T u ↔
      ODE.IsLocalForwardODESol (dglField ε₁ ε₂ ε₃ κ) Set.univ u₀ T u := by rfl

/-- A forward solution of the DGL system `\eqref{eq:scaledGLEN}` on `[0, T)` in `ℓ²(ℤ, ℂ)`. -/
def IsDGLSolIco (ε₁ ε₂ ε₃ κ : ℝ) (u₀ : ℓ²(ℤ, ℂ)) (T : ℝ)
    (u : ℝ → ℓ²(ℤ, ℂ)) : Prop :=
  ODE.IsForwardODESolIco (dglField ε₁ ε₂ ε₃ κ) Set.univ u₀ T u

theorem isDGLSolIco_def (ε₁ ε₂ ε₃ κ : ℝ) (u₀ : ℓ²(ℤ, ℂ)) (T : ℝ) (u : ℝ → ℓ²(ℤ, ℂ)) :
    IsDGLSolIco ε₁ ε₂ ε₃ κ u₀ T u =
      ODE.IsForwardODESolIco (dglField ε₁ ε₂ ε₃ κ) Set.univ u₀ T u := by rfl

@[simp]
theorem isDGLSolIco_iff {ε₁ ε₂ ε₃ κ : ℝ} {u₀ : ℓ²(ℤ, ℂ)} {T : ℝ} {u : ℝ → ℓ²(ℤ, ℂ)} :
    IsDGLSolIco ε₁ ε₂ ε₃ κ u₀ T u ↔
      ODE.IsForwardODESolIco (dglField ε₁ ε₂ ε₃ κ) Set.univ u₀ T u := by rfl

/-- A global forward solution of the DGL system `\eqref{eq:scaledGLEN}` on `[0, ∞)` in
`ℓ²(ℤ, ℂ)`. -/
def IsGlobalDGLSol (ε₁ ε₂ ε₃ κ : ℝ) (u₀ : ℓ²(ℤ, ℂ))
    (u : ℝ → ℓ²(ℤ, ℂ)) : Prop :=
  ODE.IsGlobalForwardODESol (dglField ε₁ ε₂ ε₃ κ) Set.univ u₀ u

theorem isGlobalDGLSol_def (ε₁ ε₂ ε₃ κ : ℝ) (u₀ : ℓ²(ℤ, ℂ)) (u : ℝ → ℓ²(ℤ, ℂ)) :
    IsGlobalDGLSol ε₁ ε₂ ε₃ κ u₀ u =
      ODE.IsGlobalForwardODESol (dglField ε₁ ε₂ ε₃ κ) Set.univ u₀ u := by rfl

@[simp]
theorem isGlobalDGLSol_iff {ε₁ ε₂ ε₃ κ : ℝ} {u₀ : ℓ²(ℤ, ℂ)} {u : ℝ → ℓ²(ℤ, ℂ)} :
    IsGlobalDGLSol ε₁ ε₂ ε₃ κ u₀ u ↔
      ODE.IsGlobalForwardODESol (dglField ε₁ ε₂ ε₃ κ) Set.univ u₀ u := by rfl

/-- A global forward solution of the scaled DNLS system `\eqref{eq:scaleddiscrete}` on `[0, ∞)`
in `ℓ²(ℤ, ℂ)`. -/
def IsGlobalDNLSSol (κ : ℝ) (φ₀ : ℓ²(ℤ, ℂ)) (φ : ℝ → ℓ²(ℤ, ℂ)) : Prop :=
  ODE.IsGlobalForwardODESol (dnlsField κ) Set.univ φ₀ φ

theorem isGlobalDNLSSol_def (κ : ℝ) (φ₀ : ℓ²(ℤ, ℂ)) (φ : ℝ → ℓ²(ℤ, ℂ)) :
    IsGlobalDNLSSol κ φ₀ φ =
      ODE.IsGlobalForwardODESol (dnlsField κ) Set.univ φ₀ φ := by rfl

@[simp]
theorem isGlobalDNLSSol_iff {κ : ℝ} {φ₀ : ℓ²(ℤ, ℂ)} {φ : ℝ → ℓ²(ℤ, ℂ)} :
    IsGlobalDNLSSol κ φ₀ φ ↔
      ODE.IsGlobalForwardODESol (dnlsField κ) Set.univ φ₀ φ := by rfl

/-- A global forward solution of the Ablowitz–Ladik lattice `\eqref{eq:AL}` on `[0, ∞)` in
`ℓ²(ℤ, ℂ)`. -/
def IsGlobalALSol (κ : ℝ) (ψ₀ : ℓ²(ℤ, ℂ)) (ψ : ℝ → ℓ²(ℤ, ℂ)) : Prop :=
  ODE.IsGlobalForwardODESol (alField κ) Set.univ ψ₀ ψ

theorem isGlobalALSol_def (κ : ℝ) (ψ₀ : ℓ²(ℤ, ℂ)) (ψ : ℝ → ℓ²(ℤ, ℂ)) :
    IsGlobalALSol κ ψ₀ ψ =
      ODE.IsGlobalForwardODESol (alField κ) Set.univ ψ₀ ψ := by rfl

@[simp]
theorem isGlobalALSol_iff {κ : ℝ} {ψ₀ : ℓ²(ℤ, ℂ)} {ψ : ℝ → ℓ²(ℤ, ℂ)} :
    IsGlobalALSol κ ψ₀ ψ ↔
      ODE.IsGlobalForwardODESol (alField κ) Set.univ ψ₀ ψ := by rfl

/-- Conserved DNLS power `P(φ) = ∑_{n ∈ ℤ} |φ_n|^2 = ‖φ‖_{ℓ²}^2`. -/
def dnlsPower (φ : ℓ²(ℤ, ℂ)) : ℝ := ∑' n : ℤ, ‖φ n‖ ^ 2

theorem dnlsPower_def (φ : ℓ²(ℤ, ℂ)) : dnlsPower φ = ∑' n : ℤ, ‖φ n‖ ^ 2 := by rfl

@[simp]
theorem dnlsPower_eq_norm_sq (φ : ℓ²(ℤ, ℂ)) : dnlsPower φ = ‖φ‖ ^ 2 := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum h2 φ
  simpa only [dnlsPower, ENNReal.toReal_ofNat, Real.rpow_ofNat] using h.symm

/-- Conserved DNLS Hamiltonian `H(φ) = ∑_{n ∈ ℤ} (|φ_{n+1} - φ_n|^2 + (κ/2) |φ_n|^4)`. -/
def dnlsHamiltonian (κ : ℝ) (φ : ℓ²(ℤ, ℂ)) : ℝ :=
  ∑' n : ℤ, (‖φ (n + 1) - φ n‖ ^ 2 + (κ / 2) * ‖φ n‖ ^ 4)

theorem dnlsHamiltonian_def (κ : ℝ) (φ : ℓ²(ℤ, ℂ)) :
    dnlsHamiltonian κ φ = ∑' n : ℤ, (‖φ (n + 1) - φ n‖ ^ 2 + (κ / 2) * ‖φ n‖ ^ 4) := by rfl

/-- Modified Ablowitz–Ladik power `P_{AL}(ψ) = ∑_{n ∈ ℤ} ln (1 - κ |ψ_n|^2)`. -/
def alModPower (κ : ℝ) (ψ : ℓ²(ℤ, ℂ)) : ℝ :=
  ∑' n : ℤ, Real.log (1 - κ * ‖ψ n‖ ^ 2)

theorem alModPower_def (κ : ℝ) (ψ : ℓ²(ℤ, ℂ)) :
    alModPower κ ψ = ∑' n : ℤ, Real.log (1 - κ * ‖ψ n‖ ^ 2) := by rfl

/-- Conserved Ablowitz–Ladik Hamiltonian `H_{AL}(ψ) = ∑_{n ∈ ℤ} conj ψ_n (ψ_{n+1} + ψ_{n-1})`. -/
def alHamiltonian (ψ : ℓ²(ℤ, ℂ)) : ℂ :=
  ∑' n : ℤ, conj (ψ n) * (ψ (n + 1) + ψ (n - 1))

theorem alHamiltonian_def (ψ : ℓ²(ℤ, ℂ)) :
    alHamiltonian ψ = ∑' n : ℤ, conj (ψ n) * (ψ (n + 1) + ψ (n - 1)) := by rfl

end VectorFields

end

end Papers.arxiv_2303_02383
