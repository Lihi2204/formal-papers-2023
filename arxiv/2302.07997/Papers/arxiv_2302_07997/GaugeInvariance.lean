module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, Victor Alberto
   Zavala-Perez, "Analysis of linearized Weyl gravity via the Hamilton-Jacobi method",
   arXiv:2302.07997 (v1), https://arxiv.org/abs/2302.07997. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07997/README.md.
-/

public import Papers.arxiv_2302_07997.GaugeSymmetry

/-!
# Linearized Bach Identity, Integration by Parts, and Gauge Invariance (`eq69`–`eq76`)

This module establishes the trace-free and divergence-free (contracted Bianchi) identities for the
symmetrized Euler-Lagrange variational tensor (`linearizedBachTensor`), proves the integrated
variation formulas (`eq69`–`eq72`), identifies the Hamilton-Jacobi gauge parameters
(`eq73`–`eq75`) with conformal plus linearized diffeomorphism transformations (`eq76`), and proves
both first-order and finite gauge invariance of `S_{03}` and `S_{Weyl}^{(2)}`.

## Main declarations

- `Papers.arxiv_2302_07997.linearizedBachTensor`, `trace_eulerLagrangeWeylTensor`,
  `div_linearizedBachTensor`: symmetrized variational tensor, trace identity, and contracted
  Bianchi identity.
- `Papers.arxiv_2302_07997.xiVecExpr`, `deltaAction_hjMetricVariation_eq_eq69`,
  `xiVecExpr_eq_partial0_xi2Expr`, `div_xi2Expr_eq_partial4Up0_xi1Expr`, `xiVecExpr_eq_eq70`:
  integrated variation (`eq69`), divergence identities, and 10-term expansion (`eq70`).
- `Papers.arxiv_2302_07997.xi2Reparam`, `deltaAction_reparam_eq_eq72`: reparametrization of
  `δξ^{(2)}_{0i}` (`eq71`) and simplified action variation (`eq72`).
- `Papers.arxiv_2302_07997.conformalGaugeShift`, `diffGaugeShift`, `weylGaugeShift`,
  `hjMetricVariation_eq_weylGaugeShift`: Weyl-plus-diffeomorphism gauge shifts (`eq73`–`eq76`).
- `Papers.arxiv_2302_07997.linearizedWeylAction_add_weylGaugeShift`,
  `linearizedCurvatureAction_add_weylGaugeShift`: finite gauge invariance of `S_{03}` and
  `S_{Weyl}^{(2)}`.

## Source correspondence

`main.tex` (`arXiv:2302.07997v1`), Section 2 (lines 242–290):
- `\label{eq69}`–`\label{eq70}`: `xiVecExpr`, `deltaAction_hjMetricVariation_eq_eq69`,
  `xiVecExpr_eq_partial0_xi2Expr`, `div_xi2Expr_eq_partial4Up0_xi1Expr`, `xiVecExpr_eq_eq70`.
- `\label{eq71}`–`\label{eq72}`: `xi2Reparam`, `deltaAction_reparam_eq_eq72`.
- `\label{eq73}`–`\label{eq76}`: `conformalGaugeShift`, `diffGaugeShift`, `weylGaugeShift`,
  `hjMetricVariation_eq_weylGaugeShift`, and gauge invariance of `S_{03}` and `S_{Weyl}^{(2)}`.

## Formalization Notes

None for the equations `eq69`–`eq76` formalized in this module (building on the `eq62` convention
documented in `Papers.arxiv_2302_07997.GaugeSymmetry`).
-/

noncomputable section

namespace Papers.arxiv_2302_07997

open MeasureTheory SchwartzMap
open scoped LineDeriv SchwartzMap

public section

/-! ### 1. Linearized Bach Tensor, Trace Identity, and Contracted Bianchi Identity -/

/-- Symmetrized Euler-Lagrange variational tensor (linearized Bach tensor)
`B^{μν} = (1/2) (E^{μν} + E^{νμ})` (`eq61`). -/
def linearizedBachTensor (h : MetricPerturbation) (μ ν : Fin 4) : 𝓢(Spacetime, ℝ) :=
  (1 / 2 : ℝ) • (eulerLagrangeWeylTensor h μ ν + eulerLagrangeWeylTensor h ν μ)

lemma linearizedBachTensor_def (h : MetricPerturbation) (μ ν : Fin 4) :
    linearizedBachTensor h μ ν =
      (1 / 2 : ℝ) • (eulerLagrangeWeylTensor h μ ν + eulerLagrangeWeylTensor h ν μ) := by rfl

theorem linearizedBachTensor_symm (h : MetricPerturbation) (μ ν : Fin 4) :
    linearizedBachTensor h μ ν = linearizedBachTensor h ν μ := by
  simp only [linearizedBachTensor_def, add_comm]

@[simp]
theorem linearizedBachTensor_apply (h : MetricPerturbation) (μ ν : Fin 4) (x : Spacetime) :
    linearizedBachTensor h μ ν x =
      (1 / 2 : ℝ) * (eulerLagrangeWeylTensor h μ ν x + eulerLagrangeWeylTensor h ν μ x) := by
  simp only [linearizedBachTensor_def, smul_apply, add_apply, smul_eq_mul]

/-- Trace-free identity `η_{μν} E^{μν} = 0` for the linearized Weyl Euler-Lagrange tensor. -/
theorem trace_eulerLagrangeWeylTensor (h : MetricPerturbation) :
    (∑ μ : Fin 4, minkowskiEta μ μ • eulerLagrangeWeylTensor h μ μ) = 0 := by
  rw [Fin.sum_univ_succ, minkowskiEta_zero_zero, neg_one_smul]
  have hspatial :
      (∑ i : Fin 3, minkowskiEta i.succ i.succ • eulerLagrangeWeylTensor h i.succ i.succ) =
        ∑ i : Fin 3, eulerLagrangeWeylTensor h i.succ i.succ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [minkowskiEta_succ_succ]
  rw [hspatial, ← xi1Expr_eq_eulerLagrange, ← xi6Expr_eq_eulerLagrange, xi1Expr_eq_xi6Expr]
  exact neg_add_cancel _

private lemma entryUp_symm (h : MetricPerturbation) (μ ν : Fin 4) :
    h.entryUp μ ν = h.entryUp ν μ := by
  simp only [MetricPerturbation.entryUp_def, h.symm μ ν, mul_comm]

private lemma sum_partial4_minkowskiEta_smul (ν : Fin 4) (f : 𝓢(Spacetime, ℝ)) :
    (∑ μ : Fin 4, partial4 μ (minkowskiEta μ ν • f)) = partial4Up ν f := by
  simp only [partial4_smul, minkowskiEta_eq_ite_sign]
  rw [Finset.sum_eq_single ν]
  · simp [partial4Up_def]
  · intro μ _ hμ
    simp [hμ]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ ν))

private lemma sum_partial4_minkowskiEta_comm_smul (ν : Fin 4) (f : 𝓢(Spacetime, ℝ)) :
    (∑ μ : Fin 4, partial4 μ (minkowskiEta ν μ • f)) = partial4Up ν f := by
  simp_rw [minkowskiEta_comm ν _]
  exact sum_partial4_minkowskiEta_smul ν f

private lemma div_eulerLagrangeWeylTensor_left (h : MetricPerturbation) (ν : Fin 4) :
    (∑ μ : Fin 4, partial4 μ (eulerLagrangeWeylTensor h μ ν)) =
      -(1 / 2 : ℝ) • waveBox (waveBox (∑ s : Fin 4, partial4 s (h.entryUp s ν))) +
        (1 / 2 : ℝ) • waveBox (partial4Up ν (divdiv4 h)) := by
  simp only [eulerLagrangeWeylTensor_def, ← divdiv4_eq_sum_entryUp, ← divdiv4_def, mul_smul,
    partial4_add, partial4_sub, partial4_neg, partial4_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum]
  have ht1 : (∑ μ : Fin 4, partial4 μ
      (∑ s : Fin 4, waveBox (partial4Up μ (partial4 s (h.entryUp s ν))))) =
      waveBox (waveBox (∑ s : Fin 4, partial4 s (h.entryUp s ν))) := by
    simp_rw [← waveBox_sum, ← partial4Up_sum, partial4_waveBox, ← waveBox_sum, ← waveBox_def]
  have ht2 : (∑ μ : Fin 4, partial4 μ (partial4Up μ (partial4Up ν (divdiv4 h)))) =
      waveBox (partial4Up ν (divdiv4 h)) := by rw [← waveBox_def]
  have ht3 : (∑ μ : Fin 4, partial4 μ (waveBox (waveBox (h.entryUp μ ν)))) =
      waveBox (waveBox (∑ s : Fin 4, partial4 s (h.entryUp s ν))) := by
    simp_rw [partial4_waveBox, ← waveBox_sum]
  have ht4 : (∑ μ : Fin 4, partial4 μ (minkowskiEta μ ν • waveBox (waveBox h.trace))) =
      partial4Up ν (waveBox (waveBox h.trace)) := sum_partial4_minkowskiEta_smul ν _
  have ht5 : (∑ μ : Fin 4, partial4 μ (waveBox (partial4Up μ (partial4Up ν h.trace)))) =
      partial4Up ν (waveBox (waveBox h.trace)) := by
    simp_rw [partial4_waveBox, ← waveBox_sum, ← waveBox_def, ← partial4Up_waveBox]
  have ht6 : (∑ μ : Fin 4, partial4 μ (minkowskiEta μ ν • waveBox (divdiv4 h))) =
      waveBox (partial4Up ν (divdiv4 h)) := by
    rw [sum_partial4_minkowskiEta_smul, partial4Up_waveBox]
  simp only [partial4_smul] at ht4 ht6
  rw [ht1, ht2, ht3, ht4, ht5, ht6]
  ext x
  simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]
  ring

private lemma div_eulerLagrangeWeylTensor_right (h : MetricPerturbation) (ν : Fin 4) :
    (∑ μ : Fin 4, partial4 μ (eulerLagrangeWeylTensor h ν μ)) =
      (1 / 2 : ℝ) • waveBox (waveBox (∑ s : Fin 4, partial4 s (h.entryUp s ν))) -
        (1 / 2 : ℝ) • waveBox (partial4Up ν (divdiv4 h)) := by
  simp only [eulerLagrangeWeylTensor_def, ← divdiv4_eq_sum_entryUp, ← divdiv4_def, mul_smul,
    partial4_add, partial4_sub, partial4_neg, partial4_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum]
  have ht1 : (∑ μ : Fin 4, partial4 μ
      (∑ s : Fin 4, waveBox (partial4Up ν (partial4 s (h.entryUp s μ))))) =
      waveBox (partial4Up ν (divdiv4 h)) := by
    simp_rw [← waveBox_sum, ← partial4Up_sum, partial4_waveBox, partial4_partial4Up_comm _ ν,
      ← waveBox_sum, ← partial4Up_sum]
    congr 2
    rw [divdiv4_eq_sum_entryUp]
    simp_rw [partial4_sum, entryUp_symm]
  have ht2 : (∑ μ : Fin 4, partial4 μ (partial4Up ν (partial4Up μ (divdiv4 h)))) =
      waveBox (partial4Up ν (divdiv4 h)) := by
    simp_rw [partial4_partial4Up_comm _ ν, ← partial4Up_sum, ← waveBox_def, partial4Up_waveBox]
  have ht3 : (∑ μ : Fin 4, partial4 μ (waveBox (waveBox (h.entryUp ν μ)))) =
      waveBox (waveBox (∑ s : Fin 4, partial4 s (h.entryUp s ν))) := by
    simp_rw [entryUp_symm h ν _, partial4_waveBox, ← waveBox_sum]
  have ht4 : (∑ μ : Fin 4, partial4 μ (minkowskiEta ν μ • waveBox (waveBox h.trace))) =
      partial4Up ν (waveBox (waveBox h.trace)) := sum_partial4_minkowskiEta_comm_smul ν _
  have ht5 : (∑ μ : Fin 4, partial4 μ (waveBox (partial4Up ν (partial4Up μ h.trace)))) =
      partial4Up ν (waveBox (waveBox h.trace)) := by
    simp_rw [partial4_waveBox, partial4_partial4Up_comm _ ν, ← waveBox_sum, ← partial4Up_sum,
      ← waveBox_def, ← partial4Up_waveBox]
  have ht6 : (∑ μ : Fin 4, partial4 μ (minkowskiEta ν μ • waveBox (divdiv4 h))) =
      waveBox (partial4Up ν (divdiv4 h)) := by
    rw [sum_partial4_minkowskiEta_comm_smul, partial4Up_waveBox]
  simp only [partial4_smul] at ht4 ht6
  rw [ht1, ht2, ht3, ht4, ht5, ht6]
  ext x
  simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]
  ring

/-- Contracted Bianchi identity `∂_μ B^{μν} = 0` for the linearized Bach tensor. -/
theorem div_linearizedBachTensor (h : MetricPerturbation) (ν : Fin 4) :
    (∑ μ : Fin 4, partial4 μ (linearizedBachTensor h μ ν)) = 0 := by
  simp only [linearizedBachTensor_def, partial4_smul, partial4_add, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  rw [div_eulerLagrangeWeylTensor_left, div_eulerLagrangeWeylTensor_right]
  ext x
  simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul]
  ring

/-! ### 2. Integration by Parts (`eq69`) and `Ξ^i` (`eq70`) -/

/-- Spatial divergence coefficient `Ξ^i = ∂_j Ξ^{ij}_{(8)} + ∂_j Ξ^{ji}_{(8)}` (`eq69`–`eq70`). -/
def xiVecExpr (h : MetricPerturbation) (i : Fin 3) : 𝓢(Spacetime, ℝ) :=
  ∑ j : Fin 3, (partial4 j.succ (xi8Expr h i j) + partial4 j.succ (xi8Expr h j i))

lemma xiVecExpr_def (h : MetricPerturbation) (i : Fin 3) :
    xiVecExpr h i =
      ∑ j : Fin 3, (partial4 j.succ (xi8Expr h i j) + partial4 j.succ (xi8Expr h j i)) := by rfl

/-- Integrated variation of the linearized Weyl action under the Hamilton-Jacobi ansatz
(`eq69`). -/
theorem deltaAction_hjMetricVariation_eq_eq69 (h : MetricPerturbation)
    (ξ1 : 𝓢(Spacetime, ℝ)) (ξ2 : Fin 3 → 𝓢(Spacetime, ℝ))
    (ξ6 : 𝓢(Spacetime, ℝ)) (ξ8 : Fin 3 → 𝓢(Spacetime, ℝ)) :
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      l2Inner4 ((hjMetricVariation ξ1 ξ2 ξ6 ξ8).entry μ ν) (eulerLagrangeWeylTensor h μ ν)) =
      l2Inner4 (xi1Expr h) (ξ1 + ξ6) + (∑ i : Fin 3, l2Inner4 (xi2Expr h i) (ξ2 i)) -
        ∑ i : Fin 3, l2Inner4 (xiVecExpr h i) (ξ8 i) := by
  rw [deltaAction_hjMetricVariation_eq_eq64, ← xi1Expr_eq_xi6Expr]
  have h8 :
      (∑ i : Fin 3, ∑ j : Fin 3,
        l2Inner4 (xi8Expr h i j) (partial4 j.succ (ξ8 i) + partial4 i.succ (ξ8 j))) =
        -(∑ i : Fin 3, l2Inner4 (xiVecExpr h i) (ξ8 i)) := by
    simp only [l2Inner4_add_right, l2Inner4_partial4_right, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    have hswap :
        (∑ i : Fin 3, ∑ j : Fin 3, l2Inner4 (partial4 i.succ (xi8Expr h i j)) (ξ8 j)) =
          ∑ i : Fin 3, ∑ j : Fin 3, l2Inner4 (partial4 j.succ (xi8Expr h j i)) (ξ8 i) :=
      Finset.sum_comm
    rw [hswap, ← neg_add, ← Finset.sum_add_distrib]
    simp only [xiVecExpr_def, l2Inner4_sum_left, l2Inner4_add_left, Finset.sum_add_distrib]
  rw [h8, l2Inner4_add_right]
  ring

/-- Time-derivative relation `Ξ^i = ∂_0 Ξ^i_{(2)}` (`eq70`–`eq71`). -/
theorem xiVecExpr_eq_partial0_xi2Expr (h : MetricPerturbation) (i : Fin 3) :
    xiVecExpr h i = partial4 0 (xi2Expr h i) := by
  have hdiv := div_linearizedBachTensor h i.succ
  rw [Fin.sum_univ_succ] at hdiv
  have h0 : linearizedBachTensor h 0 i.succ = xi2Expr h i := by
    rw [linearizedBachTensor_def, xi2Expr_eq_eulerLagrange]
  have hsp : (∑ j : Fin 3, partial4 j.succ (linearizedBachTensor h j.succ i.succ)) =
      -xiVecExpr h i := by
    rw [xiVecExpr_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : linearizedBachTensor h j.succ i.succ = -(xi8Expr h i j + xi8Expr h j i) := by
      rw [linearizedBachTensor_def, xi8Expr_eq_eulerLagrange, xi8Expr_eq_eulerLagrange]
      ext x
      simp only [neg_apply, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hterm, partial4_neg, partial4_add]
  rw [h0, hsp] at hdiv
  exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hdiv)).symm

/-- Spatial divergence identity `∂_i Ξ^i_{(2)} = ∂^0 Ξ` (`eq72`). -/
theorem div_xi2Expr_eq_partial4Up0_xi1Expr (h : MetricPerturbation) :
    (∑ i : Fin 3, partial4 i.succ (xi2Expr h i)) = partial4Up 0 (xi1Expr h) := by
  have hdiv := div_linearizedBachTensor h 0
  rw [Fin.sum_univ_succ] at hdiv
  have h0 : linearizedBachTensor h 0 0 = xi1Expr h := by
    rw [linearizedBachTensor_def, xi1Expr_eq_eulerLagrange]
    ext x
    simp only [smul_apply, add_apply, smul_eq_mul]
    ring
  have hsp : (∑ i : Fin 3, partial4 i.succ (linearizedBachTensor h i.succ 0)) =
      ∑ i : Fin 3, partial4 i.succ (xi2Expr h i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [linearizedBachTensor_symm, linearizedBachTensor_def, xi2Expr_eq_eulerLagrange]
  rw [h0, hsp] at hdiv
  have hneg : (∑ i : Fin 3, partial4 i.succ (xi2Expr h i)) = -partial4 0 (xi1Expr h) :=
    eq_neg_of_add_eq_zero_right hdiv
  rw [hneg, partial4Up_def, minkowskiSign_zero, neg_one_smul]

private lemma partial4Up_zero_eq (f : 𝓢(Spacetime, ℝ)) :
    partial4Up 0 f = -partial4 0 f := by rw [partial4Up_def, minkowskiSign_zero, neg_one_smul]

private lemma partial4Up_succ_eq (i : Fin 3) (f : 𝓢(Spacetime, ℝ)) :
    partial4Up i.succ f = partial4 i.succ f := by rw [partial4Up_def, minkowskiSign_succ, one_smul]

private lemma entryUp_zero_zero_eq (h : MetricPerturbation) :
    h.entryUp 0 0 = h.entry 0 0 := by
  simp [MetricPerturbation.entryUp_def]

private lemma entryUp_zero_succ_eq (h : MetricPerturbation) (i : Fin 3) :
    h.entryUp 0 i.succ = -h.entry 0 i.succ := by
  simp [MetricPerturbation.entryUp_def]

private lemma entryUp_succ_succ_eq (h : MetricPerturbation) (i j : Fin 3) :
    h.entryUp i.succ j.succ = h.entry i.succ j.succ := by
  simp [MetricPerturbation.entryUp_def]

private lemma partial4_succ_zero_comm (i : Fin 3) (f : 𝓢(Spacetime, ℝ)) :
    partial4 i.succ (partial4 0 f) = partial4 0 (partial4 i.succ f) := partial4_comm i.succ 0 f

private lemma spatialLaplacian_partial4_zero (f : 𝓢(Spacetime, ℝ)) :
    spatialLaplacian (partial4 0 f) = partial4 0 (spatialLaplacian f) :=
  (partial4_spatialLaplacian 0 f).symm

/-- Explicit 10-term expansion of `Ξ^i = ∂_j Ξ^{ij}_{(8)} + ∂_j Ξ^{ji}_{(8)}` (`eq70`). -/
theorem xiVecExpr_eq_eq70 (h : MetricPerturbation) (i : Fin 3) :
    xiVecExpr h i =
      -(1 / 2 : ℝ) • spatialLaplacian
          (partial4Up 0 (partial4 0 (partial4Up 0 (h.entryUp 0 i.succ)))) -
        (1 / 2 : ℝ) • spatialLaplacian (spatialLaplacian (partial4Up 0 (h.entryUp 0 i.succ))) -
        (1 / 3 : ℝ) • spatialLaplacian
          (partial4Up i.succ (partial4 0 (partial4 0 (h.entryUp 0 0)))) -
        (1 / 2 : ℝ) • spatialLaplacian (partial4Up i.succ (partial4 0
          (∑ k : Fin 3, partial4 k.succ (h.entryUp 0 k.succ)))) -
        (1 / 2 : ℝ) • partial4 0 (partial4Up 0 (partial4 0 (partial4Up 0
          (∑ j : Fin 3, partial4 j.succ (h.entryUp i.succ j.succ))))) +
        (1 / 6 : ℝ) • partial4 0 (partial4Up 0 (partial4 0 (partial4Up 0
          (partial4Up i.succ h.spatialTrace)))) +
        (1 / 6 : ℝ) • spatialLaplacian
          (partial4 0 (partial4Up 0 (partial4Up i.succ h.spatialTrace))) +
        (1 / 6 : ℝ) • partial4 0 (partial4Up 0 (partial4Up i.succ (partial4 0
          (∑ k : Fin 3, partial4 k.succ (h.entryUp 0 k.succ))))) +
        (1 / 3 : ℝ) • partial4 0 (partial4Up 0 (partial4Up i.succ
          (∑ k : Fin 3, ∑ l : Fin 3,
            partial4 k.succ (partial4 l.succ (h.entryUp k.succ l.succ))))) -
        (1 / 2 : ℝ) • spatialLaplacian (partial4 0 (partial4Up 0
          (∑ j : Fin 3, partial4 j.succ (h.entryUp i.succ j.succ)))) := by
  rw [xiVecExpr_eq_partial0_xi2Expr, xi2Expr_def]
  have hsym_space :
      (∑ j : Fin 3, partial4 j.succ (h.entryUp j.succ i.succ)) =
        ∑ j : Fin 3, partial4 j.succ (h.entryUp i.succ j.succ) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [entryUp_symm]
  have hsym_zero :
      (∑ j : Fin 3, partial4 j.succ (h.entryUp j.succ 0)) =
        ∑ k : Fin 3, partial4 k.succ (h.entryUp 0 k.succ) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [entryUp_symm]
  rw [hsym_space, hsym_zero]
  simp only [partial4_add, partial4_sub, partial4_smul, partial4Up_zero_eq, partial4Up_succ_eq,
    entryUp_zero_zero_eq, entryUp_zero_succ_eq, entryUp_succ_succ_eq, partial4_neg,
    spatialLaplacian_neg, partial4_succ_zero_comm, spatialLaplacian_partial4_zero]
  ext x
  simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]
  ring

/-! ### 3. Reparametrization (`eq71`–`eq72`) -/

/-- Reparametrization `δξ^{(2)}_{0i} = ∂_0 δξ^{(2)}_i + ∂_i δξ^{(2)}_0` (`eq71`). -/
def xi2Reparam (ξ2Vec : Fin 3 → 𝓢(Spacetime, ℝ)) (ξ2Scalar : 𝓢(Spacetime, ℝ)) (i : Fin 3) :
    𝓢(Spacetime, ℝ) :=
  partial4 0 (ξ2Vec i) + partial4 i.succ ξ2Scalar

lemma xi2Reparam_def (ξ2Vec : Fin 3 → 𝓢(Spacetime, ℝ)) (ξ2Scalar : 𝓢(Spacetime, ℝ))
    (i : Fin 3) :
    xi2Reparam ξ2Vec ξ2Scalar i = partial4 0 (ξ2Vec i) + partial4 i.succ ξ2Scalar := by rfl

@[simp]
theorem xi2Reparam_apply (ξ2Vec : Fin 3 → 𝓢(Spacetime, ℝ)) (ξ2Scalar : 𝓢(Spacetime, ℝ))
    (i : Fin 3) (x : Spacetime) :
    xi2Reparam ξ2Vec ξ2Scalar i x =
      partial4 0 (ξ2Vec i) x + partial4 i.succ ξ2Scalar x := by rfl

/-- Action variation after reparametrizing `δξ^{(2)}_{0i}` (`eq72`). -/
theorem deltaAction_reparam_eq_eq72 (h : MetricPerturbation)
    (ξ1 : 𝓢(Spacetime, ℝ)) (ξ2Vec : Fin 3 → 𝓢(Spacetime, ℝ))
    (ξ2Scalar : 𝓢(Spacetime, ℝ)) (ξ6 : 𝓢(Spacetime, ℝ))
    (ξ8 : Fin 3 → 𝓢(Spacetime, ℝ)) :
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      l2Inner4 ((hjMetricVariation ξ1 (xi2Reparam ξ2Vec ξ2Scalar) ξ6 ξ8).entry μ ν)
        (eulerLagrangeWeylTensor h μ ν)) =
      l2Inner4 (xi1Expr h) (ξ1 + ξ6 + partial4Up 0 ξ2Scalar) -
        ∑ i : Fin 3, l2Inner4 (xiVecExpr h i) (ξ2Vec i + ξ8 i) := by
  rw [deltaAction_hjMetricVariation_eq_eq69]
  have hmid :
      (∑ i : Fin 3, l2Inner4 (xi2Expr h i) (xi2Reparam ξ2Vec ξ2Scalar i)) =
        -(∑ i : Fin 3, l2Inner4 (xiVecExpr h i) (ξ2Vec i)) +
          l2Inner4 (xi1Expr h) (partial4Up 0 ξ2Scalar) := by
    simp only [xi2Reparam_def, l2Inner4_add_right, Finset.sum_add_distrib]
    have hvec : (∑ i : Fin 3, l2Inner4 (xi2Expr h i) (partial4 0 (ξ2Vec i))) =
        -(∑ i : Fin 3, l2Inner4 (xiVecExpr h i) (ξ2Vec i)) := by
      simp_rw [l2Inner4_partial4_right, ← xiVecExpr_eq_partial0_xi2Expr, Finset.sum_neg_distrib]
    have hsc : (∑ i : Fin 3, l2Inner4 (xi2Expr h i) (partial4 i.succ ξ2Scalar)) =
        l2Inner4 (xi1Expr h) (partial4Up 0 ξ2Scalar) := by
      simp_rw [l2Inner4_partial4_right, Finset.sum_neg_distrib, ← l2Inner4_sum_left,
        div_xi2Expr_eq_partial4Up0_xi1Expr, l2Inner4_partial4Up_left, neg_neg]
    rw [hvec, hsc]
  rw [hmid]
  simp only [l2Inner4_add_right, Finset.sum_add_distrib]
  ring

/-! ### 4. Gauge Shifts (`eq73`–`eq76`) and Gauge Invariance -/

/-- Conformal (Weyl) metric gauge shift `δh_{μν} = η_{μν} δξ` (`eq76`). -/
def conformalGaugeShift (δξ : 𝓢(Spacetime, ℝ)) : MetricPerturbation where
  entry μ ν := minkowskiEta μ ν • δξ
  symm μ ν := by rw [minkowskiEta_comm]

lemma conformalGaugeShift_def (δξ : 𝓢(Spacetime, ℝ)) :
    conformalGaugeShift δξ =
      ⟨fun μ ν ↦ minkowskiEta μ ν • δξ, fun μ ν ↦ by rw [minkowskiEta_comm]⟩ := by rfl

@[simp]
theorem conformalGaugeShift_entry (δξ : 𝓢(Spacetime, ℝ)) (μ ν : Fin 4) :
    (conformalGaugeShift δξ).entry μ ν = minkowskiEta μ ν • δξ := by rfl

/-- Linearized diffeomorphism gauge shift `δh_{μν} = (1/2)(∂_μ ξ_ν + ∂_ν ξ_μ)` (`eq76`). -/
def diffGaugeShift (ξ : Fin 4 → 𝓢(Spacetime, ℝ)) : MetricPerturbation where
  entry μ ν := (1 / 2 : ℝ) • (partial4 μ (ξ ν) + partial4 ν (ξ μ))
  symm μ ν := by rw [add_comm]

lemma diffGaugeShift_def (ξ : Fin 4 → 𝓢(Spacetime, ℝ)) :
    diffGaugeShift ξ =
      ⟨fun μ ν ↦ (1 / 2 : ℝ) • (partial4 μ (ξ ν) + partial4 ν (ξ μ)),
        fun μ ν ↦ by rw [add_comm]⟩ := by rfl

@[simp]
theorem diffGaugeShift_entry (ξ : Fin 4 → 𝓢(Spacetime, ℝ)) (μ ν : Fin 4) :
    (diffGaugeShift ξ).entry μ ν =
      (1 / 2 : ℝ) • (partial4 μ (ξ ν) + partial4 ν (ξ μ)) := by rfl

/-- Combined Weyl-plus-diffeomorphism gauge shift
`δh_{μν} = η_{μν} δξ + (1/2)(∂_μ ξ_ν + ∂_ν ξ_μ)` (`eq76`). -/
def weylGaugeShift (δξ : 𝓢(Spacetime, ℝ)) (ξ : Fin 4 → 𝓢(Spacetime, ℝ)) : MetricPerturbation :=
  conformalGaugeShift δξ + diffGaugeShift ξ

lemma weylGaugeShift_def (δξ : 𝓢(Spacetime, ℝ)) (ξ : Fin 4 → 𝓢(Spacetime, ℝ)) :
    weylGaugeShift δξ ξ = conformalGaugeShift δξ + diffGaugeShift ξ := by rfl

@[simp]
theorem weylGaugeShift_entry (δξ : 𝓢(Spacetime, ℝ)) (ξ : Fin 4 → 𝓢(Spacetime, ℝ))
    (μ ν : Fin 4) :
    (weylGaugeShift δξ ξ).entry μ ν =
      minkowskiEta μ ν • δξ + (1 / 2 : ℝ) • (partial4 μ (ξ ν) + partial4 ν (ξ μ)) := by rfl

/-- Under the gauge parameter relations `eq73`–`eq75`, the Hamilton-Jacobi variation equals the
Weyl-plus-diffeomorphism gauge shift `eq76`. -/
theorem hjMetricVariation_eq_weylGaugeShift (δξ : 𝓢(Spacetime, ℝ))
    (ξ : Fin 4 → 𝓢(Spacetime, ℝ)) (hξ0 : partial4Up 0 (ξ 0) = -(2 : ℝ) • δξ) :
    hjMetricVariation δξ (xi2Reparam (fun i ↦ ξ i.succ) (ξ 0)) δξ (fun i ↦ -ξ i.succ) =
      weylGaugeShift δξ ξ := by
  have hp0 : partial4 0 (ξ 0) = (2 : ℝ) • δξ := by
    have hneg : -partial4 0 (ξ 0) = -(2 : ℝ) • δξ := by
      rw [← partial4Up_zero_eq, hξ0]
    exact neg_inj.mp (by simpa [neg_smul] using hneg)
  ext μ ν x
  refine Fin.cases ?_ (fun i ↦ ?_) μ <;> refine Fin.cases ?_ (fun j ↦ ?_) ν
  · simp only [hjMetricVariation_entry_zero_zero, weylGaugeShift_entry, minkowskiEta_zero_zero,
      neg_one_smul, hp0, add_apply, neg_apply, smul_apply, smul_eq_mul]
    ring
  · simp only [hjMetricVariation_entry_zero_succ, xi2Reparam_def, weylGaugeShift_entry,
      minkowskiEta_zero_succ, zero_smul, zero_add]
  · simp only [hjMetricVariation_entry_succ_zero, xi2Reparam_def, weylGaugeShift_entry,
      minkowskiEta_succ_zero, zero_smul, zero_add]
    rw [add_comm (partial4 0 (ξ i.succ))]
  · simp only [hjMetricVariation_entry_succ_succ, weylGaugeShift_entry, minkowskiEta_succ_succ,
      partial4_neg, sub_eq_add_neg]
    by_cases hij : i = j <;>
      simp only [hij, ite_true, ite_false, one_smul, zero_smul, zero_add, add_apply, neg_apply,
        smul_apply, smul_eq_mul] <;> ring

/-- First-variation invariance under the Hamilton-Jacobi gauge relations (`eq72`–`eq75`). -/
theorem eulerLagrange_l2Inner_hjMetricVariation_eq_zero (h : MetricPerturbation)
    (δξ : 𝓢(Spacetime, ℝ)) (ξ : Fin 4 → 𝓢(Spacetime, ℝ))
    (hξ0 : partial4Up 0 (ξ 0) = -(2 : ℝ) • δξ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      l2Inner4
        ((hjMetricVariation δξ (xi2Reparam (fun i ↦ ξ i.succ) (ξ 0)) δξ
          (fun i ↦ -ξ i.succ)).entry μ ν)
        (eulerLagrangeWeylTensor h μ ν)) = 0 := by
  rw [deltaAction_reparam_eq_eq72, hξ0]
  have h1 : δξ + δξ + -(2 : ℝ) • δξ = 0 := by
    ext x
    simp only [add_apply, smul_apply, zero_apply, smul_eq_mul]
    ring
  have h2 : ∀ i : Fin 3, ξ i.succ + -ξ i.succ = 0 := fun i ↦ add_neg_cancel _
  rw [h1]
  simp [h2]

/-- First-variation invariance under arbitrary conformal gauge shifts `δh_{μν} = η_{μν} δξ`. -/
theorem eulerLagrange_l2Inner_conformalGaugeShift_eq_zero (h : MetricPerturbation)
    (δξ : 𝓢(Spacetime, ℝ)) :
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      l2Inner4 ((conformalGaugeShift δξ).entry μ ν) (eulerLagrangeWeylTensor h μ ν)) = 0 := by
  have hdiag (μ : Fin 4) :
      (∑ ν : Fin 4, l2Inner4 (minkowskiEta μ ν • δξ) (eulerLagrangeWeylTensor h μ ν)) =
        l2Inner4 δξ (minkowskiEta μ μ • eulerLagrangeWeylTensor h μ μ) := by
    rw [Finset.sum_eq_single μ]
    · rw [l2Inner4_smul_left, l2Inner4_smul_right]
    · intro ν _ hν; simp [minkowskiEta_eq_ite_sign, Ne.symm hν]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ μ))
  simp only [conformalGaugeShift_entry]
  simp_rw [hdiag]
  rw [← l2Inner4_sum_right, trace_eulerLagrangeWeylTensor, l2Inner4_zero_right]

/-- First-variation invariance under arbitrary linearized diffeomorphism shifts. -/
theorem eulerLagrange_l2Inner_diffGaugeShift_eq_zero (h : MetricPerturbation)
    (ξ : Fin 4 → 𝓢(Spacetime, ℝ)) :
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      l2Inner4 ((diffGaugeShift ξ).entry μ ν) (eulerLagrangeWeylTensor h μ ν)) = 0 := by
  simp only [diffGaugeShift_entry, l2Inner4_smul_left, l2Inner4_add_left, mul_add,
    Finset.sum_add_distrib]
  have hswap :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (1 / 2 : ℝ) * l2Inner4 (partial4 ν (ξ μ)) (eulerLagrangeWeylTensor h μ ν)) =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          (1 / 2 : ℝ) * l2Inner4 (partial4 μ (ξ ν)) (eulerLagrangeWeylTensor h ν μ) :=
    Finset.sum_comm
  rw [hswap, ← Finset.sum_add_distrib]
  have hinner :
      (∑ μ : Fin 4,
        ((∑ ν : Fin 4,
            (1 / 2 : ℝ) * l2Inner4 (partial4 μ (ξ ν)) (eulerLagrangeWeylTensor h μ ν)) +
          ∑ ν : Fin 4,
            (1 / 2 : ℝ) * l2Inner4 (partial4 μ (ξ ν)) (eulerLagrangeWeylTensor h ν μ))) =
        ∑ ν : Fin 4, ∑ μ : Fin 4,
          -l2Inner4 (ξ ν) (partial4 μ (linearizedBachTensor h μ ν)) := by
    simp_rw [← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [linearizedBachTensor_def, partial4_smul, l2Inner4_smul_right, partial4_add,
      l2Inner4_add_right, l2Inner4_partial4_left, l2Inner4_partial4_left]
    ring
  rw [hinner]
  simp only [Finset.sum_neg_distrib, ← l2Inner4_sum_right, div_linearizedBachTensor,
    l2Inner4_zero_right, neg_zero, Finset.sum_const_zero]

/-- First-variation invariance under arbitrary Weyl-plus-diffeomorphism gauge shifts (`eq76`). -/
theorem eulerLagrange_l2Inner_weylGaugeShift_eq_zero (h : MetricPerturbation)
    (δξ : 𝓢(Spacetime, ℝ)) (ξ : Fin 4 → 𝓢(Spacetime, ℝ)) :
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      l2Inner4 ((weylGaugeShift δξ ξ).entry μ ν) (eulerLagrangeWeylTensor h μ ν)) = 0 := by
  simp only [weylGaugeShift_def, add_entry, l2Inner4_add_left, Finset.sum_add_distrib]
  rw [eulerLagrange_l2Inner_conformalGaugeShift_eq_zero,
    eulerLagrange_l2Inner_diffGaugeShift_eq_zero, add_zero]

private lemma linearizedWeylAction_eq_zero_of_eulerLagrange (k : MetricPerturbation)
    (hk : (∑ μ : Fin 4, ∑ ν : Fin 4,
      l2Inner4 (k.entry μ ν) (eulerLagrangeWeylTensor k μ ν)) = 0) :
    linearizedWeylAction k = 0 := by
  have h2 : 2 * linearizedWeylAction k = 0 := by
    rw [← hk, ← linearizedWeylBilin_symm_eq_eulerLagrange k k, ← linearizedWeylAction_def k]
    ring
  linarith

/-- The linearized Weyl action vanishes on every conformal gauge shift. -/
theorem linearizedWeylAction_conformalGaugeShift_eq_zero (δξ : 𝓢(Spacetime, ℝ)) :
    linearizedWeylAction (conformalGaugeShift δξ) = 0 :=
  linearizedWeylAction_eq_zero_of_eulerLagrange _
    (eulerLagrange_l2Inner_conformalGaugeShift_eq_zero _ δξ)

/-- The linearized Weyl action vanishes on every linearized diffeomorphism gauge shift. -/
theorem linearizedWeylAction_diffGaugeShift_eq_zero (ξ : Fin 4 → 𝓢(Spacetime, ℝ)) :
    linearizedWeylAction (diffGaugeShift ξ) = 0 :=
  linearizedWeylAction_eq_zero_of_eulerLagrange _
    (eulerLagrange_l2Inner_diffGaugeShift_eq_zero _ ξ)

/-- The linearized Weyl action vanishes on every Weyl-plus-diffeomorphism gauge shift. -/
theorem linearizedWeylAction_weylGaugeShift_eq_zero (δξ : 𝓢(Spacetime, ℝ))
    (ξ : Fin 4 → 𝓢(Spacetime, ℝ)) :
    linearizedWeylAction (weylGaugeShift δξ ξ) = 0 :=
  linearizedWeylAction_eq_zero_of_eulerLagrange _
    (eulerLagrange_l2Inner_weylGaugeShift_eq_zero _ δξ ξ)

/-- **Finite gauge invariance of `S_{03}` (`eq03`, `eq76`)**:
`S_{03}[h + η_{μν} δξ + (1/2)(∂_μ ξ_ν + ∂_ν ξ_μ)] = S_{03}[h]`. -/
theorem linearizedWeylAction_add_weylGaugeShift (h : MetricPerturbation)
    (δξ : 𝓢(Spacetime, ℝ)) (ξ : Fin 4 → 𝓢(Spacetime, ℝ)) :
    linearizedWeylAction (h + weylGaugeShift δξ ξ) = linearizedWeylAction h := by
  have hadd := linearizedWeylAction_add_smul h (weylGaugeShift δξ ξ) 1
  rw [one_smul, eulerLagrange_l2Inner_weylGaugeShift_eq_zero,
    linearizedWeylAction_weylGaugeShift_eq_zero] at hadd
  simpa using hadd

/-- **Finite gauge invariance of `S_{Weyl}^{(2)}` (`eq01`, `eq76`)**:
`S_{Weyl}^{(2)}[h + η_{μν} δξ + (1/2)(∂_μ ξ_ν + ∂_ν ξ_μ)] = S_{Weyl}^{(2)}[h]`. -/
theorem linearizedCurvatureAction_add_weylGaugeShift (h : MetricPerturbation)
    (δξ : 𝓢(Spacetime, ℝ)) (ξ : Fin 4 → 𝓢(Spacetime, ℝ)) :
    linearizedCurvatureAction (h + weylGaugeShift δξ ξ) = linearizedCurvatureAction h := by
  have h1 := linearizedWeylAction_eq_half_linearizedCurvatureAction (h + weylGaugeShift δξ ξ)
  have h2 := linearizedWeylAction_eq_half_linearizedCurvatureAction h
  have hinv := linearizedWeylAction_add_weylGaugeShift h δξ ξ
  linarith

end

end Papers.arxiv_2302_07997

end
