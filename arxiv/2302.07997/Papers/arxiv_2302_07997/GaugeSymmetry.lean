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

public import Papers.arxiv_2302_07997.LinearizedWeylAction

/-!
# Gauge Ansatz and Variation Coefficients for Linearized Weyl Gravity (`eq62`–`eq68`)

This module defines the spatial Laplacian `spatialLaplacian`, the Hamilton-Jacobi metric
variation ansatz (`eq62`), proves the action variation formula (`eq63`), and defines and verifies
the expanded variation coefficients `Ξ_{(1)}, Ξ^i_{(2)}, Ξ_{(6)}, Ξ^{ij}_{(8)}` (`eq64`–`eq68`),
including the identity `Ξ_{(1)} = Ξ_{(6)}`. Divergence identities and gauge invariance
(`eq69`–`eq76`) are established in `Papers.arxiv_2302_07997.GaugeInvariance`.

## Main declarations

- `Papers.arxiv_2302_07997.spatialLaplacian`: spatial Laplacian `∇² = ∑ i : Fin 3, ∂_i ∂_i`.
- `Papers.arxiv_2302_07997.hjMetricVariation`: Hamilton-Jacobi variation ansatz (`eq62`).
- `Papers.arxiv_2302_07997.eq63Pairing`, `deltaAction_hjMetricVariation_eq_eq63`: variation
  in terms of `(ξ1, ξ2, ξ6, ξ8)` (`eq63`).
- `Papers.arxiv_2302_07997.xi1Expr`, `xi2Expr`, `xi6Expr`, `xi8Expr`, `xi1Expr_eq_xi6Expr`,
  `deltaAction_hjMetricVariation_eq_eq64`: expanded coefficients (`eq64`–`eq68`).

## Source correspondence

`main.tex` (`arXiv:2302.07997v1`), Section 2 (lines 215–252):
- `\label{eq62}`–`\label{eq63}`: `hjMetricVariation`, `eq63Pairing`,
  `deltaAction_hjMetricVariation_eq_eq63`.
- `\label{eq64}`–`\label{eq68}`: `xi1Expr`, `xi2Expr`, `xi6Expr`, `xi8Expr`,
  `xi1Expr_eq_xi6Expr`, `deltaAction_hjMetricVariation_eq_eq64`.

## Formalization Notes

- `\label{eq58}` writes `dh_{0i} = dξ^{(2)}_{0i}` with coefficient `1`, whereas `\label{eq62}`
  writes `(1/2)(δ_μ^0 δ_ν^i + δ_μ^i δ_ν^0) δξ^{(2)}_{0i}`, i.e. `δh_{0i} = (1/2) δξ^{(2)}_{0i}`;
  this module follows `\label{eq62}`, which makes `\label{eq63}`, and `\label{eq76}`
  consistent with `\label{eq71}`.
-/

noncomputable section

namespace Papers.arxiv_2302_07997

open MeasureTheory SchwartzMap
open scoped LineDeriv SchwartzMap

public section

/-! ### 1. Spatial Laplacian -/

/-- Spatial Laplacian `∇² f = ∑ i : Fin 3, ∂_i ∂_i f` on 4D Schwartz functions. -/
def spatialLaplacian (f : 𝓢(Spacetime, ℝ)) : 𝓢(Spacetime, ℝ) :=
  ∑ i : Fin 3, partial4 i.succ (partial4 i.succ f)

lemma spatialLaplacian_def (f : 𝓢(Spacetime, ℝ)) :
    spatialLaplacian f = ∑ i : Fin 3, partial4 i.succ (partial4 i.succ f) := by rfl

@[simp]
theorem spatialLaplacian_apply (f : 𝓢(Spacetime, ℝ)) (x : Spacetime) :
    spatialLaplacian f x = ∑ i : Fin 3, partial4 i.succ (partial4 i.succ f) x := by
  simp [spatialLaplacian_def]

@[simp]
theorem spatialLaplacian_add (f g : 𝓢(Spacetime, ℝ)) :
    spatialLaplacian (f + g) = spatialLaplacian f + spatialLaplacian g := by
  simp [spatialLaplacian_def, Finset.sum_add_distrib]

@[simp]
theorem spatialLaplacian_smul (c : ℝ) (f : 𝓢(Spacetime, ℝ)) :
    spatialLaplacian (c • f) = c • spatialLaplacian f := by
  simp [spatialLaplacian_def, Finset.smul_sum]

@[simp]
theorem spatialLaplacian_sub (f g : 𝓢(Spacetime, ℝ)) :
    spatialLaplacian (f - g) = spatialLaplacian f - spatialLaplacian g := by
  simp [spatialLaplacian_def, Finset.sum_sub_distrib]

@[simp]
theorem spatialLaplacian_neg (f : 𝓢(Spacetime, ℝ)) :
    spatialLaplacian (-f) = -spatialLaplacian f := by
  simp [spatialLaplacian_def, Finset.sum_neg_distrib]

@[simp]
theorem spatialLaplacian_zero : spatialLaplacian 0 = 0 := by
  simp [spatialLaplacian_def]

theorem spatialLaplacian_sum {ι : Type*} (s : Finset ι) (f : ι → 𝓢(Spacetime, ℝ)) :
    spatialLaplacian (∑ i ∈ s, f i) = ∑ i ∈ s, spatialLaplacian (f i) := by
  simp only [spatialLaplacian_def, partial4_sum]
  exact Finset.sum_comm

theorem partial4_spatialLaplacian (μ : Fin 4) (f : 𝓢(Spacetime, ℝ)) :
    partial4 μ (spatialLaplacian f) = spatialLaplacian (partial4 μ f) := by
  simp only [spatialLaplacian_def, partial4_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partial4_comm μ i.succ, partial4_comm μ i.succ]

theorem partial4Up_spatialLaplacian (μ : Fin 4) (f : 𝓢(Spacetime, ℝ)) :
    partial4Up μ (spatialLaplacian f) = spatialLaplacian (partial4Up μ f) := by
  simp only [partial4Up_def, spatialLaplacian_smul, partial4_spatialLaplacian]

theorem waveBox_eq_partial4_zero_add_spatialLaplacian (f : 𝓢(Spacetime, ℝ)) :
    waveBox f = partial4 0 (partial4Up 0 f) + spatialLaplacian f := by
  rw [waveBox_def, Fin.sum_univ_succ, spatialLaplacian_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partial4Up_def, minkowskiSign_succ, one_smul]

theorem waveBox_eq_neg_partial4_zero_sq_add_spatialLaplacian (f : 𝓢(Spacetime, ℝ)) :
    waveBox f = -partial4 0 (partial4 0 f) + spatialLaplacian f := by
  rw [waveBox_eq_partial4_zero_add_spatialLaplacian, partial4Up_def, minkowskiSign_zero,
    neg_one_smul, partial4_neg]

/-! ### 2. Hamilton-Jacobi Metric Variation (`eq62`) and `eq63` -/

/-- Hamilton-Jacobi metric perturbation variation ansatz (`eq62`). -/
def hjMetricVariation (ξ1 : 𝓢(Spacetime, ℝ)) (ξ2 : Fin 3 → 𝓢(Spacetime, ℝ))
    (ξ6 : 𝓢(Spacetime, ℝ)) (ξ8 : Fin 3 → 𝓢(Spacetime, ℝ)) : MetricPerturbation where
  entry μ ν :=
    Fin.cases
      (Fin.cases ξ1 (fun j ↦ (1 / 2 : ℝ) • ξ2 j) ν)
      (fun i ↦ Fin.cases ((1 / 2 : ℝ) • ξ2 i)
        (fun j ↦ (if i = j then ξ6 else 0) -
          (1 / 2 : ℝ) • (partial4 j.succ (ξ8 i) + partial4 i.succ (ξ8 j)))
        ν)
      μ
  symm μ ν := by
    refine Fin.cases ?_ (fun i ↦ ?_) μ <;> refine Fin.cases ?_ (fun j ↦ ?_) ν
    · rfl
    · rfl
    · rfl
    · simp only [Fin.cases_succ]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, add_comm]

lemma hjMetricVariation_def (ξ1 : 𝓢(Spacetime, ℝ)) (ξ2 : Fin 3 → 𝓢(Spacetime, ℝ))
    (ξ6 : 𝓢(Spacetime, ℝ)) (ξ8 : Fin 3 → 𝓢(Spacetime, ℝ)) (μ ν : Fin 4) :
    (hjMetricVariation ξ1 ξ2 ξ6 ξ8).entry μ ν =
      Fin.cases
        (Fin.cases ξ1 (fun j ↦ (1 / 2 : ℝ) • ξ2 j) ν)
        (fun i ↦ Fin.cases ((1 / 2 : ℝ) • ξ2 i)
          (fun j ↦ (if i = j then ξ6 else 0) -
            (1 / 2 : ℝ) • (partial4 j.succ (ξ8 i) + partial4 i.succ (ξ8 j)))
          ν)
        μ := by rfl

@[simp]
theorem hjMetricVariation_entry_zero_zero (ξ1 : 𝓢(Spacetime, ℝ))
    (ξ2 : Fin 3 → 𝓢(Spacetime, ℝ)) (ξ6 : 𝓢(Spacetime, ℝ)) (ξ8 : Fin 3 → 𝓢(Spacetime, ℝ)) :
    (hjMetricVariation ξ1 ξ2 ξ6 ξ8).entry 0 0 = ξ1 := by rfl

@[simp]
theorem hjMetricVariation_entry_zero_succ (ξ1 : 𝓢(Spacetime, ℝ))
    (ξ2 : Fin 3 → 𝓢(Spacetime, ℝ)) (ξ6 : 𝓢(Spacetime, ℝ)) (ξ8 : Fin 3 → 𝓢(Spacetime, ℝ))
    (j : Fin 3) :
    (hjMetricVariation ξ1 ξ2 ξ6 ξ8).entry 0 j.succ = (1 / 2 : ℝ) • ξ2 j := by rfl

@[simp]
theorem hjMetricVariation_entry_succ_zero (ξ1 : 𝓢(Spacetime, ℝ))
    (ξ2 : Fin 3 → 𝓢(Spacetime, ℝ)) (ξ6 : 𝓢(Spacetime, ℝ)) (ξ8 : Fin 3 → 𝓢(Spacetime, ℝ))
    (i : Fin 3) :
    (hjMetricVariation ξ1 ξ2 ξ6 ξ8).entry i.succ 0 = (1 / 2 : ℝ) • ξ2 i := by rfl

@[simp]
theorem hjMetricVariation_entry_succ_succ (ξ1 : 𝓢(Spacetime, ℝ))
    (ξ2 : Fin 3 → 𝓢(Spacetime, ℝ)) (ξ6 : 𝓢(Spacetime, ℝ)) (ξ8 : Fin 3 → 𝓢(Spacetime, ℝ))
    (i j : Fin 3) :
    (hjMetricVariation ξ1 ξ2 ξ6 ξ8).entry i.succ j.succ =
      (if i = j then ξ6 else 0) -
        (1 / 2 : ℝ) • (partial4 j.succ (ξ8 i) + partial4 i.succ (ξ8 j)) := by rfl

theorem hjMetricVariation_apply (ξ1 : 𝓢(Spacetime, ℝ)) (ξ2 : Fin 3 → 𝓢(Spacetime, ℝ))
    (ξ6 : 𝓢(Spacetime, ℝ)) (ξ8 : Fin 3 → 𝓢(Spacetime, ℝ)) (μ ν : Fin 4) (x : Spacetime) :
    (hjMetricVariation ξ1 ξ2 ξ6 ξ8).entry μ ν x =
      (Fin.cases
        (Fin.cases ξ1 (fun j ↦ (1 / 2 : ℝ) • ξ2 j) ν)
        (fun i ↦ Fin.cases ((1 / 2 : ℝ) • ξ2 i)
          (fun j ↦ (if i = j then ξ6 else 0) -
            (1 / 2 : ℝ) • (partial4 j.succ (ξ8 i) + partial4 i.succ (ξ8 j)))
          ν)
        μ : 𝓢(Spacetime, ℝ)) x := by
  rw [hjMetricVariation_def]

/-- Action variation written directly in terms of `(ξ1, ξ2, ξ6, ξ8)` (`eq63`). -/
def eq63Pairing (h : MetricPerturbation) (ξ1 : 𝓢(Spacetime, ℝ))
    (ξ2 : Fin 3 → 𝓢(Spacetime, ℝ)) (ξ6 : 𝓢(Spacetime, ℝ))
    (ξ8 : Fin 3 → 𝓢(Spacetime, ℝ)) : ℝ :=
  l2Inner4
      (-(waveBox (partial4Up 0 (∑ σ : Fin 4, partial4 σ (h.entryUp σ 0)))) +
        (1 / 3 : ℝ) • partial4Up 0 (partial4Up 0
          (∑ σ : Fin 4, ∑ δ : Fin 4, partial4 σ (partial4 δ (h.entryUp σ δ)))) +
        (1 / 2 : ℝ) • waveBox (waveBox (h.entryUp 0 0)) -
        ((1 / 6 : ℝ) * minkowskiEta 0 0) • waveBox (waveBox h.trace) +
        (1 / 6 : ℝ) • waveBox (partial4Up 0 (partial4Up 0 h.trace)) +
        ((1 / 6 : ℝ) * minkowskiEta 0 0) • waveBox
          (∑ α : Fin 4, ∑ β : Fin 4, partial4Up α (partial4Up β (h.entry α β))))
      ξ1 +
    (∑ i : Fin 3,
      l2Inner4
        (-(1 / 2 : ℝ) • waveBox (partial4Up 0 (∑ σ : Fin 4, partial4 σ (h.entryUp σ i.succ))) +
          (1 / 3 : ℝ) • partial4Up 0 (partial4Up i.succ
            (∑ σ : Fin 4, ∑ δ : Fin 4, partial4 σ (partial4 δ (h.entryUp σ δ)))) +
          (1 / 2 : ℝ) • waveBox (waveBox (h.entryUp 0 i.succ)) +
          (1 / 6 : ℝ) • waveBox (partial4Up 0 (partial4Up i.succ h.trace)) -
          (1 / 2 : ℝ) • waveBox (partial4Up i.succ (∑ σ : Fin 4, partial4 σ (h.entryUp σ 0))))
        (ξ2 i)) +
    l2Inner4
      (-(∑ i : Fin 3,
          waveBox (partial4 i.succ (∑ α : Fin 4, partial4 α (h.entryUp α i.succ)))) +
        (1 / 3 : ℝ) • spatialLaplacian
          (∑ σ : Fin 4, ∑ δ : Fin 4, partial4 σ (partial4 δ (h.entryUp σ δ))) +
        (1 / 2 : ℝ) • waveBox (waveBox h.spatialTrace) -
        (1 / 2 : ℝ) • waveBox (waveBox h.trace) +
        (1 / 6 : ℝ) • waveBox (spatialLaplacian h.trace) +
        (1 / 2 : ℝ) • waveBox
          (∑ α : Fin 4, ∑ β : Fin 4, partial4Up α (partial4Up β (h.entry α β))))
      ξ6 +
    ∑ i : Fin 3, ∑ j : Fin 3,
      l2Inner4
        ((1 / 2 : ℝ) • waveBox
            (partial4Up i.succ (∑ σ : Fin 4, partial4 σ (h.entryUp σ j.succ))) -
          (1 / 6 : ℝ) • partial4Up i.succ (partial4Up j.succ
            (∑ σ : Fin 4, ∑ δ : Fin 4, partial4 σ (partial4 δ (h.entryUp σ δ)))) -
          (1 / 4 : ℝ) • waveBox (waveBox (h.entryUp i.succ j.succ)) +
          ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) • waveBox (waveBox h.trace) -
          (1 / 12 : ℝ) • waveBox (partial4Up i.succ (partial4Up j.succ h.trace)) -
          ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) • waveBox
            (∑ α : Fin 4, ∑ β : Fin 4, partial4Up α (partial4Up β (h.entry α β))))
        (partial4 j.succ (ξ8 i) + partial4 i.succ (ξ8 j))

lemma eq63Pairing_def (h : MetricPerturbation) (ξ1 : 𝓢(Spacetime, ℝ))
    (ξ2 : Fin 3 → 𝓢(Spacetime, ℝ)) (ξ6 : 𝓢(Spacetime, ℝ))
    (ξ8 : Fin 3 → 𝓢(Spacetime, ℝ)) :
    eq63Pairing h ξ1 ξ2 ξ6 ξ8 =
      l2Inner4
          (-(waveBox (partial4Up 0 (∑ σ : Fin 4, partial4 σ (h.entryUp σ 0)))) +
            (1 / 3 : ℝ) • partial4Up 0 (partial4Up 0
              (∑ σ : Fin 4, ∑ δ : Fin 4, partial4 σ (partial4 δ (h.entryUp σ δ)))) +
            (1 / 2 : ℝ) • waveBox (waveBox (h.entryUp 0 0)) -
            ((1 / 6 : ℝ) * minkowskiEta 0 0) • waveBox (waveBox h.trace) +
            (1 / 6 : ℝ) • waveBox (partial4Up 0 (partial4Up 0 h.trace)) +
            ((1 / 6 : ℝ) * minkowskiEta 0 0) • waveBox
              (∑ α : Fin 4, ∑ β : Fin 4, partial4Up α (partial4Up β (h.entry α β))))
          ξ1 +
        (∑ i : Fin 3,
          l2Inner4
            (-(1 / 2 : ℝ) • waveBox
                (partial4Up 0 (∑ σ : Fin 4, partial4 σ (h.entryUp σ i.succ))) +
              (1 / 3 : ℝ) • partial4Up 0 (partial4Up i.succ
                (∑ σ : Fin 4, ∑ δ : Fin 4, partial4 σ (partial4 δ (h.entryUp σ δ)))) +
              (1 / 2 : ℝ) • waveBox (waveBox (h.entryUp 0 i.succ)) +
              (1 / 6 : ℝ) • waveBox (partial4Up 0 (partial4Up i.succ h.trace)) -
              (1 / 2 : ℝ) • waveBox
                (partial4Up i.succ (∑ σ : Fin 4, partial4 σ (h.entryUp σ 0))))
            (ξ2 i)) +
        l2Inner4
          (-(∑ i : Fin 3,
              waveBox (partial4 i.succ (∑ α : Fin 4, partial4 α (h.entryUp α i.succ)))) +
            (1 / 3 : ℝ) • spatialLaplacian
              (∑ σ : Fin 4, ∑ δ : Fin 4, partial4 σ (partial4 δ (h.entryUp σ δ))) +
            (1 / 2 : ℝ) • waveBox (waveBox h.spatialTrace) -
            (1 / 2 : ℝ) • waveBox (waveBox h.trace) +
            (1 / 6 : ℝ) • waveBox (spatialLaplacian h.trace) +
            (1 / 2 : ℝ) • waveBox
              (∑ α : Fin 4, ∑ β : Fin 4, partial4Up α (partial4Up β (h.entry α β))))
          ξ6 +
        ∑ i : Fin 3, ∑ j : Fin 3,
          l2Inner4
            ((1 / 2 : ℝ) • waveBox
                (partial4Up i.succ (∑ σ : Fin 4, partial4 σ (h.entryUp σ j.succ))) -
              (1 / 6 : ℝ) • partial4Up i.succ (partial4Up j.succ
                (∑ σ : Fin 4, ∑ δ : Fin 4, partial4 σ (partial4 δ (h.entryUp σ δ)))) -
              (1 / 4 : ℝ) • waveBox (waveBox (h.entryUp i.succ j.succ)) +
              ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) • waveBox (waveBox h.trace) -
              (1 / 12 : ℝ) • waveBox (partial4Up i.succ (partial4Up j.succ h.trace)) -
              ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) • waveBox
                (∑ α : Fin 4, ∑ β : Fin 4, partial4Up α (partial4Up β (h.entry α β))))
            (partial4 j.succ (ξ8 i) + partial4 i.succ (ξ8 j)) := by rfl

private lemma eulerLagrange_zero_zero_eq (h : MetricPerturbation) :
    eulerLagrangeWeylTensor h 0 0 =
      -(waveBox (partial4Up 0 (∑ σ : Fin 4, partial4 σ (h.entryUp σ 0)))) +
        (1 / 3 : ℝ) • partial4Up 0 (partial4Up 0
          (∑ σ : Fin 4, ∑ δ : Fin 4, partial4 σ (partial4 δ (h.entryUp σ δ)))) +
        (1 / 2 : ℝ) • waveBox (waveBox (h.entryUp 0 0)) -
        ((1 / 6 : ℝ) * minkowskiEta 0 0) • waveBox (waveBox h.trace) +
        (1 / 6 : ℝ) • waveBox (partial4Up 0 (partial4Up 0 h.trace)) +
        ((1 / 6 : ℝ) * minkowskiEta 0 0) • waveBox
          (∑ α : Fin 4, ∑ β : Fin 4, partial4Up α (partial4Up β (h.entry α β))) := by
  rw [eulerLagrangeWeylTensor_def]
  simp only [← waveBox_sum, ← partial4Up_sum]

private lemma eulerLagrange_zero_succ_avg_eq (h : MetricPerturbation) (i : Fin 3) :
    (1 / 2 : ℝ) • (eulerLagrangeWeylTensor h 0 i.succ + eulerLagrangeWeylTensor h i.succ 0) =
      -(1 / 2 : ℝ) • waveBox (partial4Up 0 (∑ σ : Fin 4, partial4 σ (h.entryUp σ i.succ))) +
        (1 / 3 : ℝ) • partial4Up 0 (partial4Up i.succ
          (∑ σ : Fin 4, ∑ δ : Fin 4, partial4 σ (partial4 δ (h.entryUp σ δ)))) +
        (1 / 2 : ℝ) • waveBox (waveBox (h.entryUp 0 i.succ)) +
        (1 / 6 : ℝ) • waveBox (partial4Up 0 (partial4Up i.succ h.trace)) -
        (1 / 2 : ℝ) • waveBox (partial4Up i.succ (∑ σ : Fin 4, partial4 σ (h.entryUp σ 0))) := by
  rw [eulerLagrangeWeylTensor_def, eulerLagrangeWeylTensor_def]
  have hsym : h.entryUp i.succ 0 = h.entryUp 0 i.succ := by
    simp only [MetricPerturbation.entryUp_def, h.symm i.succ 0, mul_comm]
  have hp1 : partial4Up i.succ (partial4Up 0
      (∑ s : Fin 4, ∑ d : Fin 4, partial4 s (partial4 d (h.entryUp s d)))) =
      partial4Up 0 (partial4Up i.succ
        (∑ s : Fin 4, ∑ d : Fin 4, partial4 s (partial4 d (h.entryUp s d)))) :=
    partial4Up_comm _ _ _
  have hp2 : partial4Up i.succ (partial4Up 0 h.trace) =
      partial4Up 0 (partial4Up i.succ h.trace) :=
    partial4Up_comm _ _ _
  simp only [minkowskiEta_zero_succ, minkowskiEta_succ_zero, mul_zero, zero_smul, sub_zero,
    add_zero, hsym, hp1, hp2, ← waveBox_sum, ← partial4Up_sum]
  ext x
  simp only [smul_apply, add_apply, sub_apply, neg_apply, smul_eq_mul]
  ring

private lemma eulerLagrange_succ_succ_sum_eq (h : MetricPerturbation) :
    (∑ i : Fin 3, eulerLagrangeWeylTensor h i.succ i.succ) =
      -(∑ i : Fin 3,
          waveBox (partial4 i.succ (∑ α : Fin 4, partial4 α (h.entryUp α i.succ)))) +
        (1 / 3 : ℝ) • spatialLaplacian
          (∑ σ : Fin 4, ∑ δ : Fin 4, partial4 σ (partial4 δ (h.entryUp σ δ))) +
        (1 / 2 : ℝ) • waveBox (waveBox h.spatialTrace) -
        (1 / 2 : ℝ) • waveBox (waveBox h.trace) +
        (1 / 6 : ℝ) • waveBox (spatialLaplacian h.trace) +
        (1 / 2 : ℝ) • waveBox
          (∑ α : Fin 4, ∑ β : Fin 4, partial4Up α (partial4Up β (h.entry α β))) := by
  simp only [eulerLagrangeWeylTensor_def, minkowskiEta_succ_succ, ite_true, mul_one,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum]
  have h1 : (∑ i : Fin 3, ∑ s : Fin 4,
      waveBox (partial4Up i.succ (partial4 s (h.entryUp s i.succ)))) =
      ∑ i : Fin 3, waveBox (partial4 i.succ (∑ α : Fin 4, partial4 α (h.entryUp α i.succ))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← waveBox_sum, ← partial4Up_sum, partial4Up_def, minkowskiSign_succ, one_smul]
  have h2 : (∑ i : Fin 3, partial4Up i.succ (partial4Up i.succ
      (∑ s : Fin 4, ∑ d : Fin 4, partial4 s (partial4 d (h.entryUp s d))))) =
      spatialLaplacian (∑ σ : Fin 4, ∑ δ : Fin 4, partial4 σ (partial4 δ (h.entryUp σ δ))) := by
    rw [spatialLaplacian_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [partial4Up_def]
  have h3 : (∑ i : Fin 3, waveBox (waveBox (h.entryUp i.succ i.succ))) =
      waveBox (waveBox h.spatialTrace) := by
    rw [MetricPerturbation.spatialTrace_def, waveBox_sum, waveBox_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [MetricPerturbation.entryUp_def]
  have h4 : (1 / 6 : ℝ) • (∑ _i : Fin 3, waveBox (waveBox h.trace)) =
      (1 / 2 : ℝ) • waveBox (waveBox h.trace) := by
    rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  have h5 : (∑ i : Fin 3, waveBox (partial4Up i.succ (partial4Up i.succ h.trace))) =
      waveBox (spatialLaplacian h.trace) := by
    rw [spatialLaplacian_def, waveBox_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [partial4Up_def]
  have h6 : (1 / 6 : ℝ) • (∑ _i : Fin 3, waveBox
      (∑ a : Fin 4, ∑ b : Fin 4, partial4Up a (partial4Up b (h.entry a b)))) =
      (1 / 2 : ℝ) • waveBox
        (∑ α : Fin 4, ∑ β : Fin 4, partial4Up α (partial4Up β (h.entry α β))) := by
    rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  rw [h1, h2, h3, h4, h5, h6]

private lemma neg_half_eulerLagrange_succ_succ_eq (h : MetricPerturbation) (i j : Fin 3) :
    -(1 / 2 : ℝ) • eulerLagrangeWeylTensor h i.succ j.succ =
      (1 / 2 : ℝ) • waveBox
          (partial4Up i.succ (∑ σ : Fin 4, partial4 σ (h.entryUp σ j.succ))) -
        (1 / 6 : ℝ) • partial4Up i.succ (partial4Up j.succ
          (∑ σ : Fin 4, ∑ δ : Fin 4, partial4 σ (partial4 δ (h.entryUp σ δ)))) -
        (1 / 4 : ℝ) • waveBox (waveBox (h.entryUp i.succ j.succ)) +
        ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) • waveBox (waveBox h.trace) -
        (1 / 12 : ℝ) • waveBox (partial4Up i.succ (partial4Up j.succ h.trace)) -
        ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) • waveBox
          (∑ α : Fin 4, ∑ β : Fin 4, partial4Up α (partial4Up β (h.entry α β))) := by
  rw [eulerLagrangeWeylTensor_def, ← waveBox_sum, ← partial4Up_sum]
  ext x
  simp only [neg_smul, neg_apply, smul_apply, add_apply, sub_apply, smul_eq_mul]
  ring

/-- Action variation under the Hamilton-Jacobi ansatz (`eq63`). -/
theorem deltaAction_hjMetricVariation_eq_eq63 (h : MetricPerturbation)
    (ξ1 : 𝓢(Spacetime, ℝ)) (ξ2 : Fin 3 → 𝓢(Spacetime, ℝ))
    (ξ6 : 𝓢(Spacetime, ℝ)) (ξ8 : Fin 3 → 𝓢(Spacetime, ℝ)) :
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      l2Inner4 ((hjMetricVariation ξ1 ξ2 ξ6 ξ8).entry μ ν) (eulerLagrangeWeylTensor h μ ν)) =
      eq63Pairing h ξ1 ξ2 ξ6 ξ8 := by
  rw [eq63Pairing_def, ← eulerLagrange_zero_zero_eq]
  simp_rw [← eulerLagrange_zero_succ_avg_eq, ← neg_half_eulerLagrange_succ_succ_eq]
  rw [← eulerLagrange_succ_succ_sum_eq]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  conv_lhs =>
    arg 2; arg 2; ext i
    rw [Fin.sum_univ_succ]
  simp only [hjMetricVariation_entry_zero_zero, hjMetricVariation_entry_zero_succ,
    hjMetricVariation_entry_succ_zero, hjMetricVariation_entry_succ_succ, Finset.sum_add_distrib]
  have hs6 : (∑ i : Fin 3, ∑ j : Fin 3,
      l2Inner4 (if i = j then ξ6 else 0) (eulerLagrangeWeylTensor h i.succ j.succ)) =
      l2Inner4 (∑ i : Fin 3, eulerLagrangeWeylTensor h i.succ i.succ) ξ6 := by
    rw [l2Inner4_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hit : (∑ j : Fin 3,
        l2Inner4 (if i = j then ξ6 else 0) (eulerLagrangeWeylTensor h i.succ j.succ)) =
        l2Inner4 ξ6 (eulerLagrangeWeylTensor h i.succ i.succ) := by
      refine (Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ i)))).trans ?_
      simp
    rw [hit, l2Inner4_comm]
  have hs0i : (∑ j : Fin 3, l2Inner4 ((1 / 2 : ℝ) • ξ2 j) (eulerLagrangeWeylTensor h 0 j.succ)) +
      (∑ i : Fin 3, l2Inner4 ((1 / 2 : ℝ) • ξ2 i) (eulerLagrangeWeylTensor h i.succ 0)) =
      ∑ i : Fin 3, l2Inner4
        ((1 / 2 : ℝ) • (eulerLagrangeWeylTensor h 0 i.succ + eulerLagrangeWeylTensor h i.succ 0))
        (ξ2 i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [l2Inner4_smul_left, l2Inner4_smul_left, l2Inner4_smul_left, l2Inner4_add_left,
      l2Inner4_comm (ξ2 i), l2Inner4_comm (ξ2 i)]
    ring
  have hs8 : (∑ i : Fin 3, ∑ j : Fin 3,
      l2Inner4 (-((1 / 2 : ℝ) • (partial4 j.succ (ξ8 i) + partial4 i.succ (ξ8 j))))
        (eulerLagrangeWeylTensor h i.succ j.succ)) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        l2Inner4 (-(1 / 2 : ℝ) • eulerLagrangeWeylTensor h i.succ j.succ)
          (partial4 j.succ (ξ8 i) + partial4 i.succ (ξ8 j)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [l2Inner4_neg_left, l2Inner4_smul_left, neg_smul, l2Inner4_neg_left, l2Inner4_smul_left,
      l2Inner4_comm]
  have hsp : (∑ i : Fin 3, ∑ j : Fin 3,
      l2Inner4 ((if i = j then ξ6 else 0) -
          (1 / 2 : ℝ) • (partial4 j.succ (ξ8 i) + partial4 i.succ (ξ8 j)))
        (eulerLagrangeWeylTensor h i.succ j.succ)) =
      l2Inner4 (∑ i : Fin 3, eulerLagrangeWeylTensor h i.succ i.succ) ξ6 +
        ∑ i : Fin 3, ∑ j : Fin 3,
          l2Inner4 (-(1 / 2 : ℝ) • eulerLagrangeWeylTensor h i.succ j.succ)
            (partial4 j.succ (ξ8 i) + partial4 i.succ (ξ8 j)) := by
    simp only [sub_eq_add_neg, l2Inner4_add_left, Finset.sum_add_distrib, hs6, hs8]
  rw [l2Inner4_comm ξ1 (eulerLagrangeWeylTensor h 0 0)]
  rw [add_assoc (l2Inner4 (eulerLagrangeWeylTensor h 0 0) ξ1)]
  calc l2Inner4 (eulerLagrangeWeylTensor h 0 0) ξ1 +
        ((∑ j : Fin 3, l2Inner4 ((1 / 2 : ℝ) • ξ2 j) (eulerLagrangeWeylTensor h 0 j.succ)) +
          ((∑ i : Fin 3, l2Inner4 ((1 / 2 : ℝ) • ξ2 i) (eulerLagrangeWeylTensor h i.succ 0)) +
            ∑ i : Fin 3, ∑ j : Fin 3,
              l2Inner4 ((if i = j then ξ6 else 0) -
                  (1 / 2 : ℝ) • (partial4 j.succ (ξ8 i) + partial4 i.succ (ξ8 j)))
                (eulerLagrangeWeylTensor h i.succ j.succ)))
      = l2Inner4 (eulerLagrangeWeylTensor h 0 0) ξ1 +
          (((∑ j : Fin 3, l2Inner4 ((1 / 2 : ℝ) • ξ2 j) (eulerLagrangeWeylTensor h 0 j.succ)) +
            (∑ i : Fin 3, l2Inner4 ((1 / 2 : ℝ) • ξ2 i) (eulerLagrangeWeylTensor h i.succ 0))) +
            (l2Inner4 (∑ i : Fin 3, eulerLagrangeWeylTensor h i.succ i.succ) ξ6 +
              ∑ i : Fin 3, ∑ j : Fin 3,
                l2Inner4 (-(1 / 2 : ℝ) • eulerLagrangeWeylTensor h i.succ j.succ)
                  (partial4 j.succ (ξ8 i) + partial4 i.succ (ξ8 j)))) := by
          rw [hsp]; ring
    _ = l2Inner4 (eulerLagrangeWeylTensor h 0 0) ξ1 +
          (∑ i : Fin 3, l2Inner4
            ((1 / 2 : ℝ) •
              (eulerLagrangeWeylTensor h 0 i.succ + eulerLagrangeWeylTensor h i.succ 0))
            (ξ2 i)) +
          l2Inner4 (∑ i : Fin 3, eulerLagrangeWeylTensor h i.succ i.succ) ξ6 +
          ∑ i : Fin 3, ∑ j : Fin 3,
            l2Inner4 (-(1 / 2 : ℝ) • eulerLagrangeWeylTensor h i.succ j.succ)
              (partial4 j.succ (ξ8 i) + partial4 i.succ (ξ8 j)) := by
          rw [hs0i]; ring

/-! ### 3. Expanded Coefficients (`eq64`–`eq68`) and `Ξ_{(1)} = Ξ_{(6)}` -/

private def div3Zero (h : MetricPerturbation) : 𝓢(Spacetime, ℝ) :=
  ∑ j : Fin 3, partial4 j.succ (h.entry 0 j.succ)

private def div3Space (h : MetricPerturbation) (i : Fin 3) : 𝓢(Spacetime, ℝ) :=
  ∑ j : Fin 3, partial4 j.succ (h.entry i.succ j.succ)

private def divdiv3Space (h : MetricPerturbation) : 𝓢(Spacetime, ℝ) :=
  ∑ j : Fin 3, ∑ k : Fin 3, partial4 j.succ (partial4 k.succ (h.entry j.succ k.succ))

private lemma partial4Up_zero_eq (f : 𝓢(Spacetime, ℝ)) :
    partial4Up 0 f = -partial4 0 f := by
  rw [partial4Up_def, minkowskiSign_zero, neg_one_smul]

private lemma partial4Up_succ_eq (i : Fin 3) (f : 𝓢(Spacetime, ℝ)) :
    partial4Up i.succ f = partial4 i.succ f := by
  rw [partial4Up_def, minkowskiSign_succ, one_smul]

private lemma entryUp_zero_zero_eq (h : MetricPerturbation) :
    h.entryUp 0 0 = h.entry 0 0 := by
  simp [MetricPerturbation.entryUp_def]

private lemma entryUp_zero_succ_eq (h : MetricPerturbation) (i : Fin 3) :
    h.entryUp 0 i.succ = -h.entry 0 i.succ := by
  simp [MetricPerturbation.entryUp_def]

private lemma entryUp_succ_zero_eq (h : MetricPerturbation) (i : Fin 3) :
    h.entryUp i.succ 0 = -h.entry 0 i.succ := by
  simp [MetricPerturbation.entryUp_def, h.symm i.succ 0]

private lemma entryUp_succ_succ_eq (h : MetricPerturbation) (i j : Fin 3) :
    h.entryUp i.succ j.succ = h.entry i.succ j.succ := by
  simp [MetricPerturbation.entryUp_def]

private lemma sum_partial4_entryUp_zero_succ (h : MetricPerturbation) :
    (∑ i : Fin 3, partial4 i.succ (h.entryUp 0 i.succ)) = -div3Zero h := by
  simp [entryUp_zero_succ_eq, div3Zero, Finset.sum_neg_distrib]

private lemma sum_partial4_entryUp_succ_zero (h : MetricPerturbation) :
    (∑ i : Fin 3, partial4 i.succ (h.entryUp i.succ 0)) = -div3Zero h := by
  simp [entryUp_succ_zero_eq, div3Zero, Finset.sum_neg_distrib]

private lemma sum_partial4_entryUp_succ_succ_left (h : MetricPerturbation) (i : Fin 3) :
    (∑ j : Fin 3, partial4 j.succ (h.entryUp j.succ i.succ)) = div3Space h i := by
  simp only [entryUp_succ_succ_eq, div3Space]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h.symm j.succ i.succ]

private lemma sum_partial4_entryUp_succ_succ_right (h : MetricPerturbation) (i : Fin 3) :
    (∑ j : Fin 3, partial4 j.succ (h.entryUp i.succ j.succ)) = div3Space h i := by
  simp [entryUp_succ_succ_eq, div3Space]

private lemma sum_sum_partial4_entryUp_succ_succ (h : MetricPerturbation) :
    (∑ i : Fin 3, ∑ j : Fin 3, partial4 i.succ (partial4 j.succ (h.entryUp i.succ j.succ))) =
      divdiv3Space h := by
  simp [entryUp_succ_succ_eq, divdiv3Space]

private lemma sum4_partial4_entryUp_zero (h : MetricPerturbation) :
    (∑ σ : Fin 4, partial4 σ (h.entryUp σ 0)) = partial4 0 (h.entry 0 0) - div3Zero h := by
  rw [Fin.sum_univ_succ, entryUp_zero_zero_eq, sum_partial4_entryUp_succ_zero, sub_eq_add_neg]

private lemma sum4_partial4_entryUp_succ (h : MetricPerturbation) (i : Fin 3) :
    (∑ σ : Fin 4, partial4 σ (h.entryUp σ i.succ)) =
      -partial4 0 (h.entry 0 i.succ) + div3Space h i := by
  rw [Fin.sum_univ_succ, entryUp_zero_succ_eq, partial4_neg, sum_partial4_entryUp_succ_succ_left]

private lemma divdiv4_eq_expanded (h : MetricPerturbation) :
    (∑ α : Fin 4, ∑ β : Fin 4, partial4Up α (partial4Up β (h.entry α β))) =
      partial4 0 (partial4 0 (h.entry 0 0)) - (2 : ℝ) • partial4 0 (div3Zero h) +
        divdiv3Space h := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  conv_lhs =>
    arg 2; arg 2; ext i
    rw [Fin.sum_univ_succ]
  simp only [partial4Up_zero_eq, partial4Up_succ_eq, partial4_neg, neg_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  have hs1 : (∑ i : Fin 3, partial4 0 (partial4 i.succ (h.entry 0 i.succ))) =
      partial4 0 (div3Zero h) := by
    rw [div3Zero, partial4_sum]
  have hs2 : (∑ i : Fin 3, partial4 i.succ (partial4 0 (h.entry i.succ 0))) =
      partial4 0 (div3Zero h) := by
    rw [div3Zero, partial4_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partial4_comm i.succ 0, h.symm i.succ 0]
  rw [hs1, hs2]
  change partial4 0 (partial4 0 (h.entry 0 0)) + -(partial4 0 (div3Zero h)) +
      (-(partial4 0 (div3Zero h)) + divdiv3Space h) = _
  ext x
  simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]
  ring

private lemma sum4_sum4_partial4_entryUp_eq (h : MetricPerturbation) :
    (∑ σ : Fin 4, ∑ δ : Fin 4, partial4 σ (partial4 δ (h.entryUp σ δ))) =
      partial4 0 (partial4 0 (h.entry 0 0)) - (2 : ℝ) • partial4 0 (div3Zero h) +
        divdiv3Space h := by
  rw [← divdiv4_eq_sum_entryUp, divdiv4_def, divdiv4_eq_expanded]

private lemma partial4_succ_zero_comm (i : Fin 3) (f : 𝓢(Spacetime, ℝ)) :
    partial4 i.succ (partial4 0 f) = partial4 0 (partial4 i.succ f) :=
  partial4_comm i.succ 0 f

private lemma spatialLaplacian_partial4_zero (f : 𝓢(Spacetime, ℝ)) :
    spatialLaplacian (partial4 0 f) = partial4 0 (spatialLaplacian f) :=
  (partial4_spatialLaplacian 0 f).symm

private lemma partial4_succ_spatialLaplacian (i : Fin 3) (f : 𝓢(Spacetime, ℝ)) :
    partial4 i.succ (spatialLaplacian f) = spatialLaplacian (partial4 i.succ f) :=
  partial4_spatialLaplacian i.succ f

/-- Expanded coefficient `Ξ_{(1)}` multiplying `δξ^{(1)}` (`eq65`). -/
def xi1Expr (h : MetricPerturbation) : 𝓢(Spacetime, ℝ) :=
  (2 / 3 : ℝ) • spatialLaplacian (partial4 0 (∑ i : Fin 3, partial4 i.succ (h.entryUp 0 i.succ))) -
    (1 / 2 : ℝ) • partial4 0 (partial4Up 0
      (∑ i : Fin 3, ∑ j : Fin 3, partial4 i.succ (partial4 j.succ (h.entryUp i.succ j.succ)))) +
    (1 / 3 : ℝ) • spatialLaplacian (spatialLaplacian (h.entryUp 0 0)) +
    (1 / 6 : ℝ) • spatialLaplacian (partial4 0 (partial4Up 0 h.spatialTrace)) +
    (1 / 6 : ℝ) • spatialLaplacian (spatialLaplacian h.spatialTrace) -
    (1 / 6 : ℝ) • spatialLaplacian
      (∑ i : Fin 3, ∑ j : Fin 3, partial4 i.succ (partial4 j.succ (h.entryUp i.succ j.succ)))

lemma xi1Expr_def (h : MetricPerturbation) :
    xi1Expr h =
      (2 / 3 : ℝ) • spatialLaplacian
          (partial4 0 (∑ i : Fin 3, partial4 i.succ (h.entryUp 0 i.succ))) -
        (1 / 2 : ℝ) • partial4 0 (partial4Up 0
          (∑ i : Fin 3, ∑ j : Fin 3,
            partial4 i.succ (partial4 j.succ (h.entryUp i.succ j.succ)))) +
        (1 / 3 : ℝ) • spatialLaplacian (spatialLaplacian (h.entryUp 0 0)) +
        (1 / 6 : ℝ) • spatialLaplacian (partial4 0 (partial4Up 0 h.spatialTrace)) +
        (1 / 6 : ℝ) • spatialLaplacian (spatialLaplacian h.spatialTrace) -
        (1 / 6 : ℝ) • spatialLaplacian
          (∑ i : Fin 3, ∑ j : Fin 3,
            partial4 i.succ (partial4 j.succ (h.entryUp i.succ j.succ))) := by rfl

/-- Expanded coefficient `Ξ^i_{(2)}` multiplying `δξ^{(2)}_{0i}` (`eq66`). -/
def xi2Expr (h : MetricPerturbation) (i : Fin 3) : 𝓢(Spacetime, ℝ) :=
  (1 / 2 : ℝ) • partial4 0 (partial4Up 0 (partial4 0
      (∑ j : Fin 3, partial4 j.succ (h.entryUp j.succ i.succ)))) +
    (1 / 2 : ℝ) • spatialLaplacian (partial4 0
      (∑ j : Fin 3, partial4 j.succ (h.entryUp j.succ i.succ))) +
    (1 / 6 : ℝ) • partial4Up 0 (partial4Up i.succ (partial4 0
      (∑ j : Fin 3, partial4 j.succ (h.entryUp 0 j.succ)))) +
    (1 / 3 : ℝ) • partial4Up 0 (partial4Up i.succ
      (∑ j : Fin 3, ∑ k : Fin 3, partial4 j.succ (partial4 k.succ (h.entryUp j.succ k.succ)))) +
    (1 / 2 : ℝ) • spatialLaplacian (partial4 0 (partial4Up 0 (h.entryUp 0 i.succ))) +
    (1 / 2 : ℝ) • spatialLaplacian (spatialLaplacian (h.entryUp 0 i.succ)) +
    (1 / 6 : ℝ) • partial4Up 0 (partial4Up i.succ (partial4 0 (partial4Up 0 h.spatialTrace))) +
    (1 / 3 : ℝ) • spatialLaplacian (partial4Up 0 (partial4Up i.succ (h.entryUp 0 0))) +
    (1 / 6 : ℝ) • spatialLaplacian (partial4Up 0 (partial4Up i.succ h.spatialTrace)) -
    (1 / 2 : ℝ) • spatialLaplacian (partial4Up i.succ
      (∑ j : Fin 3, partial4 j.succ (h.entryUp j.succ 0)))

lemma xi2Expr_def (h : MetricPerturbation) (i : Fin 3) :
    xi2Expr h i =
      (1 / 2 : ℝ) • partial4 0 (partial4Up 0 (partial4 0
          (∑ j : Fin 3, partial4 j.succ (h.entryUp j.succ i.succ)))) +
        (1 / 2 : ℝ) • spatialLaplacian (partial4 0
          (∑ j : Fin 3, partial4 j.succ (h.entryUp j.succ i.succ))) +
        (1 / 6 : ℝ) • partial4Up 0 (partial4Up i.succ (partial4 0
          (∑ j : Fin 3, partial4 j.succ (h.entryUp 0 j.succ)))) +
        (1 / 3 : ℝ) • partial4Up 0 (partial4Up i.succ
          (∑ j : Fin 3, ∑ k : Fin 3,
            partial4 j.succ (partial4 k.succ (h.entryUp j.succ k.succ)))) +
        (1 / 2 : ℝ) • spatialLaplacian (partial4 0 (partial4Up 0 (h.entryUp 0 i.succ))) +
        (1 / 2 : ℝ) • spatialLaplacian (spatialLaplacian (h.entryUp 0 i.succ)) +
        (1 / 6 : ℝ) • partial4Up 0 (partial4Up i.succ
          (partial4 0 (partial4Up 0 h.spatialTrace))) +
        (1 / 3 : ℝ) • spatialLaplacian (partial4Up 0 (partial4Up i.succ (h.entryUp 0 0))) +
        (1 / 6 : ℝ) • spatialLaplacian (partial4Up 0 (partial4Up i.succ h.spatialTrace)) -
        (1 / 2 : ℝ) • spatialLaplacian (partial4Up i.succ
          (∑ j : Fin 3, partial4 j.succ (h.entryUp j.succ 0))) := by rfl

/-- Expanded coefficient `Ξ_{(6)}` multiplying `δξ^{(6)}` (`eq67`). -/
def xi6Expr (h : MetricPerturbation) : 𝓢(Spacetime, ℝ) :=
  -(1 / 2 : ℝ) • partial4 0 (partial4Up 0
      (∑ i : Fin 3, ∑ j : Fin 3, partial4 i.succ (partial4 j.succ (h.entryUp i.succ j.succ)))) -
    (1 / 6 : ℝ) • spatialLaplacian
      (∑ i : Fin 3, ∑ j : Fin 3, partial4 i.succ (partial4 j.succ (h.entryUp i.succ j.succ))) +
    (2 / 3 : ℝ) • spatialLaplacian
      (partial4 0 (∑ i : Fin 3, partial4 i.succ (h.entryUp 0 i.succ))) +
    (1 / 3 : ℝ) • spatialLaplacian (spatialLaplacian (h.entryUp 0 0)) +
    (1 / 6 : ℝ) • spatialLaplacian (partial4 0 (partial4Up 0 h.spatialTrace)) +
    (1 / 6 : ℝ) • spatialLaplacian (spatialLaplacian h.spatialTrace)

lemma xi6Expr_def (h : MetricPerturbation) :
    xi6Expr h =
      -(1 / 2 : ℝ) • partial4 0 (partial4Up 0
          (∑ i : Fin 3, ∑ j : Fin 3,
            partial4 i.succ (partial4 j.succ (h.entryUp i.succ j.succ)))) -
        (1 / 6 : ℝ) • spatialLaplacian
          (∑ i : Fin 3, ∑ j : Fin 3,
            partial4 i.succ (partial4 j.succ (h.entryUp i.succ j.succ))) +
        (2 / 3 : ℝ) • spatialLaplacian
          (partial4 0 (∑ i : Fin 3, partial4 i.succ (h.entryUp 0 i.succ))) +
        (1 / 3 : ℝ) • spatialLaplacian (spatialLaplacian (h.entryUp 0 0)) +
        (1 / 6 : ℝ) • spatialLaplacian (partial4 0 (partial4Up 0 h.spatialTrace)) +
        (1 / 6 : ℝ) • spatialLaplacian (spatialLaplacian h.spatialTrace) := by rfl

/-- Expanded coefficient `Ξ^{ij}_{(8)}` multiplying `∂_j δξ^{(8)}_{0i} + ∂_i δξ^{(8)}_{0j}`
(`eq68`). -/
def xi8Expr (h : MetricPerturbation) (i j : Fin 3) : 𝓢(Spacetime, ℝ) :=
  -(1 / 2 : ℝ) •
      partial4Up 0 (partial4Up i.succ (partial4 0 (partial4Up 0 (h.entryUp 0 j.succ)))) +
    (1 / 2 : ℝ) • partial4 0 (partial4Up 0 (partial4Up i.succ
      (∑ k : Fin 3, partial4 k.succ (h.entryUp k.succ j.succ)))) -
    (1 / 2 : ℝ) • spatialLaplacian (partial4Up 0 (partial4Up i.succ (h.entryUp 0 j.succ))) +
    (1 / 2 : ℝ) • spatialLaplacian (partial4Up i.succ
      (∑ k : Fin 3, partial4 k.succ (h.entryUp k.succ j.succ))) +
    (1 / 4 : ℝ) •
      partial4 0 (partial4Up 0 (partial4Up i.succ (partial4Up j.succ (h.entryUp 0 0)))) -
    (1 / 3 : ℝ) • partial4Up i.succ (partial4Up j.succ (partial4 0
      (∑ k : Fin 3, partial4 k.succ (h.entryUp 0 k.succ)))) -
    (1 / 6 : ℝ) • partial4Up i.succ (partial4Up j.succ
      (∑ k : Fin 3, ∑ l : Fin 3, partial4 k.succ (partial4 l.succ (h.entryUp k.succ l.succ)))) -
    (1 / 4 : ℝ) •
      partial4 0 (partial4Up 0 (partial4 0 (partial4Up 0 (h.entryUp i.succ j.succ)))) -
    (1 / 2 : ℝ) • spatialLaplacian (partial4 0 (partial4Up 0 (h.entryUp i.succ j.succ))) -
    (1 / 4 : ℝ) • spatialLaplacian (spatialLaplacian (h.entryUp i.succ j.succ)) +
    ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) •
      partial4 0 (partial4Up 0 (partial4 0 (partial4Up 0 h.spatialTrace))) +
    ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) •
      spatialLaplacian (partial4 0 (partial4 0 (h.entryUp 0 0))) +
    ((1 / 6 : ℝ) * minkowskiEta i.succ j.succ) •
      spatialLaplacian (partial4 0 (partial4Up 0 h.spatialTrace)) -
    ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) •
      spatialLaplacian (spatialLaplacian (h.entryUp 0 0)) +
    ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) •
      spatialLaplacian (spatialLaplacian h.spatialTrace) -
    (1 / 12 : ℝ) •
      partial4 0 (partial4Up 0 (partial4Up i.succ (partial4Up j.succ h.spatialTrace))) +
    (1 / 12 : ℝ) • spatialLaplacian (partial4Up i.succ (partial4Up j.succ (h.entryUp 0 0))) -
    (1 / 12 : ℝ) • spatialLaplacian (partial4Up i.succ (partial4Up j.succ h.spatialTrace)) -
    ((1 / 6 : ℝ) * minkowskiEta i.succ j.succ) • partial4 0
      (partial4Up 0 (partial4 0 (∑ k : Fin 3, partial4 k.succ (h.entryUp 0 k.succ)))) -
    ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) • partial4 0 (partial4Up 0
      (∑ k : Fin 3, ∑ l : Fin 3, partial4 k.succ (partial4 l.succ (h.entryUp k.succ l.succ)))) -
    ((1 / 6 : ℝ) * minkowskiEta i.succ j.succ) •
      spatialLaplacian (partial4 0 (∑ k : Fin 3, partial4 k.succ (h.entryUp 0 k.succ))) -
    ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) • spatialLaplacian
      (∑ k : Fin 3, ∑ l : Fin 3, partial4 k.succ (partial4 l.succ (h.entryUp k.succ l.succ)))

lemma xi8Expr_def (h : MetricPerturbation) (i j : Fin 3) :
    xi8Expr h i j =
      -(1 / 2 : ℝ) • partial4Up 0
          (partial4Up i.succ (partial4 0 (partial4Up 0 (h.entryUp 0 j.succ)))) +
        (1 / 2 : ℝ) • partial4 0 (partial4Up 0 (partial4Up i.succ
          (∑ k : Fin 3, partial4 k.succ (h.entryUp k.succ j.succ)))) -
        (1 / 2 : ℝ) • spatialLaplacian (partial4Up 0 (partial4Up i.succ (h.entryUp 0 j.succ))) +
        (1 / 2 : ℝ) • spatialLaplacian (partial4Up i.succ
          (∑ k : Fin 3, partial4 k.succ (h.entryUp k.succ j.succ))) +
        (1 / 4 : ℝ) • partial4 0
          (partial4Up 0 (partial4Up i.succ (partial4Up j.succ (h.entryUp 0 0)))) -
        (1 / 3 : ℝ) • partial4Up i.succ (partial4Up j.succ (partial4 0
          (∑ k : Fin 3, partial4 k.succ (h.entryUp 0 k.succ)))) -
        (1 / 6 : ℝ) • partial4Up i.succ (partial4Up j.succ
          (∑ k : Fin 3, ∑ l : Fin 3, partial4 k.succ (partial4 l.succ (h.entryUp k.succ l.succ)))) -
        (1 / 4 : ℝ) • partial4 0
          (partial4Up 0 (partial4 0 (partial4Up 0 (h.entryUp i.succ j.succ)))) -
        (1 / 2 : ℝ) • spatialLaplacian (partial4 0 (partial4Up 0 (h.entryUp i.succ j.succ))) -
        (1 / 4 : ℝ) • spatialLaplacian (spatialLaplacian (h.entryUp i.succ j.succ)) +
        ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) •
          partial4 0 (partial4Up 0 (partial4 0 (partial4Up 0 h.spatialTrace))) +
        ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) •
          spatialLaplacian (partial4 0 (partial4 0 (h.entryUp 0 0))) +
        ((1 / 6 : ℝ) * minkowskiEta i.succ j.succ) •
          spatialLaplacian (partial4 0 (partial4Up 0 h.spatialTrace)) -
        ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) •
          spatialLaplacian (spatialLaplacian (h.entryUp 0 0)) +
        ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) •
          spatialLaplacian (spatialLaplacian h.spatialTrace) -
        (1 / 12 : ℝ) • partial4 0
          (partial4Up 0 (partial4Up i.succ (partial4Up j.succ h.spatialTrace))) +
        (1 / 12 : ℝ) • spatialLaplacian (partial4Up i.succ (partial4Up j.succ (h.entryUp 0 0))) -
        (1 / 12 : ℝ) • spatialLaplacian (partial4Up i.succ (partial4Up j.succ h.spatialTrace)) -
        ((1 / 6 : ℝ) * minkowskiEta i.succ j.succ) • partial4 0
          (partial4Up 0 (partial4 0 (∑ k : Fin 3, partial4 k.succ (h.entryUp 0 k.succ)))) -
        ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) • partial4 0 (partial4Up 0
          (∑ k : Fin 3, ∑ l : Fin 3, partial4 k.succ (partial4 l.succ (h.entryUp k.succ l.succ)))) -
        ((1 / 6 : ℝ) * minkowskiEta i.succ j.succ) •
          spatialLaplacian (partial4 0 (∑ k : Fin 3, partial4 k.succ (h.entryUp 0 k.succ))) -
        ((1 / 12 : ℝ) * minkowskiEta i.succ j.succ) • spatialLaplacian
          (∑ k : Fin 3, ∑ l : Fin 3,
            partial4 k.succ (partial4 l.succ (h.entryUp k.succ l.succ))) := by rfl

private lemma xi1Expr_nf (h : MetricPerturbation) :
    xi1Expr h =
      -(2 / 3 : ℝ) • partial4 0 (spatialLaplacian (div3Zero h)) +
        (1 / 2 : ℝ) • partial4 0 (partial4 0 (divdiv3Space h)) +
        (1 / 3 : ℝ) • spatialLaplacian (spatialLaplacian (h.entry 0 0)) -
        (1 / 6 : ℝ) • partial4 0 (partial4 0 (spatialLaplacian h.spatialTrace)) +
        (1 / 6 : ℝ) • spatialLaplacian (spatialLaplacian h.spatialTrace) -
        (1 / 6 : ℝ) • spatialLaplacian (divdiv3Space h) := by
  simp only [xi1Expr_def, sum_partial4_entryUp_zero_succ, sum_sum_partial4_entryUp_succ_succ]
  simp only [entryUp_zero_zero_eq, partial4Up_zero_eq, partial4_neg, spatialLaplacian_neg,
    spatialLaplacian_partial4_zero]
  ext x
  simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]
  ring

private lemma xi6Expr_nf (h : MetricPerturbation) :
    xi6Expr h =
      -(2 / 3 : ℝ) • partial4 0 (spatialLaplacian (div3Zero h)) +
        (1 / 2 : ℝ) • partial4 0 (partial4 0 (divdiv3Space h)) +
        (1 / 3 : ℝ) • spatialLaplacian (spatialLaplacian (h.entry 0 0)) -
        (1 / 6 : ℝ) • partial4 0 (partial4 0 (spatialLaplacian h.spatialTrace)) +
        (1 / 6 : ℝ) • spatialLaplacian (spatialLaplacian h.spatialTrace) -
        (1 / 6 : ℝ) • spatialLaplacian (divdiv3Space h) := by
  simp only [xi6Expr_def, sum_partial4_entryUp_zero_succ, sum_sum_partial4_entryUp_succ_succ]
  simp only [entryUp_zero_zero_eq, partial4Up_zero_eq, partial4_neg, spatialLaplacian_neg,
    spatialLaplacian_partial4_zero]
  ext x
  simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]
  ring

/-- `Ξ_{(1)} = E^{00}` (`eq63`–`eq65`). -/
theorem xi1Expr_eq_eulerLagrange (h : MetricPerturbation) :
    xi1Expr h = eulerLagrangeWeylTensor h 0 0 := by
  rw [xi1Expr_nf, eulerLagrange_zero_zero_eq]
  simp only [sum4_partial4_entryUp_zero, sum4_sum4_partial4_entryUp_eq, entryUp_zero_zero_eq,
    divdiv4_eq_expanded, MetricPerturbation.trace_eq_neg_zero_add_spatialTrace,
    minkowskiEta_zero_zero, waveBox_eq_neg_partial4_zero_sq_add_spatialLaplacian,
    partial4Up_zero_eq, partial4_add, partial4_sub, partial4_neg, partial4_smul,
    spatialLaplacian_add, spatialLaplacian_sub, spatialLaplacian_neg, spatialLaplacian_smul,
    spatialLaplacian_partial4_zero]
  ext x
  simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]
  ring

/-- `Ξ_{(6)} = ∑ i, E^{ii}` (`eq63`, `eq64`, `eq67`). -/
theorem xi6Expr_eq_eulerLagrange (h : MetricPerturbation) :
    xi6Expr h = ∑ i : Fin 3, eulerLagrangeWeylTensor h i.succ i.succ := by
  rw [xi6Expr_nf, eulerLagrange_succ_succ_sum_eq]
  have hdiv :
      (∑ i : Fin 3, waveBox (partial4 i.succ (∑ α : Fin 4, partial4 α (h.entryUp α i.succ)))) =
      -partial4 0 (waveBox (div3Zero h)) + waveBox (divdiv3Space h) := by
    simp_rw [sum4_partial4_entryUp_succ, partial4_add, partial4_neg, waveBox_add, waveBox_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have ha : (∑ i : Fin 3, waveBox (partial4 i.succ (partial4 0 (h.entry 0 i.succ)))) =
        partial4 0 (waveBox (div3Zero h)) := by
      rw [div3Zero, waveBox_sum, partial4_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [partial4_succ_zero_comm, ← partial4_waveBox]
    have hb : (∑ i : Fin 3, waveBox (partial4 i.succ (div3Space h i))) =
        waveBox (divdiv3Space h) := by
      rw [divdiv3Space, waveBox_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div3Space, partial4_sum]
    rw [ha, hb]
  rw [hdiv]
  simp only [sum4_sum4_partial4_entryUp_eq, divdiv4_eq_expanded,
    MetricPerturbation.trace_eq_neg_zero_add_spatialTrace,
    waveBox_eq_neg_partial4_zero_sq_add_spatialLaplacian, partial4_add, partial4_sub, partial4_neg,
    partial4_smul, spatialLaplacian_add, spatialLaplacian_sub, spatialLaplacian_neg,
    spatialLaplacian_smul, spatialLaplacian_partial4_zero]
  ext x
  simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]
  ring

/-- `Ξ_{(1)} = Ξ_{(6)} ≡ Ξ` (`eq65`, `eq67`). -/
theorem xi1Expr_eq_xi6Expr (h : MetricPerturbation) : xi1Expr h = xi6Expr h := by
  rw [xi1Expr_nf, xi6Expr_nf]

private lemma xi2Expr_nf (h : MetricPerturbation) (i : Fin 3) :
    xi2Expr h i =
      -(1 / 2 : ℝ) • partial4 0 (partial4 0 (partial4 0 (div3Space h i))) +
        (1 / 2 : ℝ) • partial4 0 (spatialLaplacian (div3Space h i)) +
        (1 / 6 : ℝ) • partial4 0 (partial4 0 (partial4 i.succ (div3Zero h))) -
        (1 / 3 : ℝ) • partial4 0 (partial4 i.succ (divdiv3Space h)) +
        (1 / 2 : ℝ) • partial4 0 (partial4 0 (spatialLaplacian (h.entry 0 i.succ))) -
        (1 / 2 : ℝ) • spatialLaplacian (spatialLaplacian (h.entry 0 i.succ)) +
        (1 / 6 : ℝ) • partial4 0 (partial4 0 (partial4 0 (partial4 i.succ h.spatialTrace))) -
        (1 / 3 : ℝ) • partial4 0 (spatialLaplacian (partial4 i.succ (h.entry 0 0))) -
        (1 / 6 : ℝ) • partial4 0 (spatialLaplacian (partial4 i.succ h.spatialTrace)) +
        (1 / 2 : ℝ) • spatialLaplacian (partial4 i.succ (div3Zero h)) := by
  simp only [xi2Expr_def, sum_partial4_entryUp_succ_succ_left, sum_partial4_entryUp_zero_succ,
    sum_sum_partial4_entryUp_succ_succ, sum_partial4_entryUp_succ_zero]
  simp only [entryUp_zero_succ_eq, entryUp_zero_zero_eq, partial4Up_zero_eq, partial4Up_succ_eq,
    partial4_neg, spatialLaplacian_neg, partial4_succ_zero_comm, spatialLaplacian_partial4_zero]
  ext x
  simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]
  ring

/-- `Ξ^i_{(2)} = (1/2) (E^{0i} + E^{i0})` (`eq63`, `eq64`, `eq66`). -/
theorem xi2Expr_eq_eulerLagrange (h : MetricPerturbation) (i : Fin 3) :
    xi2Expr h i =
      (1 / 2 : ℝ) • (eulerLagrangeWeylTensor h 0 i.succ + eulerLagrangeWeylTensor h i.succ 0) := by
  rw [xi2Expr_nf, eulerLagrange_zero_succ_avg_eq]
  simp only [sum4_partial4_entryUp_succ, sum4_partial4_entryUp_zero, sum4_sum4_partial4_entryUp_eq,
    entryUp_zero_succ_eq, MetricPerturbation.trace_eq_neg_zero_add_spatialTrace,
    waveBox_eq_neg_partial4_zero_sq_add_spatialLaplacian, partial4Up_zero_eq, partial4Up_succ_eq,
    partial4_add, partial4_sub, partial4_neg, partial4_smul,
    spatialLaplacian_add, spatialLaplacian_sub, spatialLaplacian_neg,
    partial4_succ_zero_comm, spatialLaplacian_partial4_zero]
  ext x
  simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]
  ring

private lemma xi8Expr_nf (h : MetricPerturbation) (i j : Fin 3) :
    xi8Expr h i j =
      ((1 / 2 : ℝ) • partial4 0 (partial4 0 (partial4 0 (partial4 i.succ (h.entry 0 j.succ)))) -
        (1 / 2 : ℝ) • partial4 0 (partial4 0 (partial4 i.succ (div3Space h j))) -
        (1 / 2 : ℝ) • partial4 0 (spatialLaplacian (partial4 i.succ (h.entry 0 j.succ))) +
        (1 / 2 : ℝ) • spatialLaplacian (partial4 i.succ (div3Space h j))) +
      (-(1 / 4 : ℝ) • partial4 0 (partial4 0 (partial4 i.succ (partial4 j.succ (h.entry 0 0)))) +
        (1 / 3 : ℝ) • partial4 0 (partial4 i.succ (partial4 j.succ (div3Zero h))) -
        (1 / 6 : ℝ) • partial4 i.succ (partial4 j.succ (divdiv3Space h)) -
        (1 / 4 : ℝ) • partial4 0 (partial4 0 (partial4 0 (partial4 0 (h.entry i.succ j.succ)))) +
        (1 / 2 : ℝ) • partial4 0 (partial4 0 (spatialLaplacian (h.entry i.succ j.succ))) -
        (1 / 4 : ℝ) • spatialLaplacian (spatialLaplacian (h.entry i.succ j.succ)) +
        (1 / 12 : ℝ) • partial4 0 (partial4 0 (partial4 i.succ (partial4 j.succ h.spatialTrace))) +
        (1 / 12 : ℝ) • spatialLaplacian (partial4 i.succ (partial4 j.succ (h.entry 0 0))) -
        (1 / 12 : ℝ) • spatialLaplacian (partial4 i.succ (partial4 j.succ h.spatialTrace))) +
      minkowskiEta i.succ j.succ • (
        (1 / 12 : ℝ) • partial4 0 (partial4 0 (partial4 0 (partial4 0 h.spatialTrace))) +
        (1 / 12 : ℝ) • partial4 0 (partial4 0 (spatialLaplacian (h.entry 0 0))) -
        (1 / 6 : ℝ) • partial4 0 (partial4 0 (spatialLaplacian h.spatialTrace)) -
        (1 / 12 : ℝ) • spatialLaplacian (spatialLaplacian (h.entry 0 0)) +
        (1 / 12 : ℝ) • spatialLaplacian (spatialLaplacian h.spatialTrace) -
        (1 / 6 : ℝ) • partial4 0 (partial4 0 (partial4 0 (div3Zero h))) +
        (1 / 12 : ℝ) • partial4 0 (partial4 0 (divdiv3Space h)) +
        (1 / 6 : ℝ) • partial4 0 (spatialLaplacian (div3Zero h)) -
        (1 / 12 : ℝ) • spatialLaplacian (divdiv3Space h)) := by
  simp only [xi8Expr_def, sum_partial4_entryUp_succ_succ_left, sum_partial4_entryUp_zero_succ,
    sum_sum_partial4_entryUp_succ_succ]
  simp only [entryUp_zero_succ_eq, entryUp_zero_zero_eq, entryUp_succ_succ_eq, partial4Up_zero_eq,
    partial4Up_succ_eq, partial4_neg, spatialLaplacian_neg, partial4_succ_zero_comm,
    spatialLaplacian_partial4_zero]
  ext x
  simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]
  ring

/-- `Ξ^{ij}_{(8)} = -(1/2) E^{ij}` (`eq63`, `eq64`, `eq68`). -/
theorem xi8Expr_eq_eulerLagrange (h : MetricPerturbation) (i j : Fin 3) :
    xi8Expr h i j = -(1 / 2 : ℝ) • eulerLagrangeWeylTensor h i.succ j.succ := by
  rw [xi8Expr_nf, neg_half_eulerLagrange_succ_succ_eq]
  simp only [sum4_partial4_entryUp_succ, sum4_sum4_partial4_entryUp_eq, entryUp_succ_succ_eq,
    divdiv4_eq_expanded, MetricPerturbation.trace_eq_neg_zero_add_spatialTrace,
    waveBox_eq_neg_partial4_zero_sq_add_spatialLaplacian, partial4Up_succ_eq,
    partial4_add, partial4_sub, partial4_neg, partial4_smul,
    spatialLaplacian_add, spatialLaplacian_sub, spatialLaplacian_neg, spatialLaplacian_smul,
    partial4_succ_zero_comm, spatialLaplacian_partial4_zero]
  ext x
  simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]
  ring

/-- Action variation under the Hamilton-Jacobi ansatz written with `Ξ_{(1)}, Ξ^i_{(2)}, Ξ_{(6)},
Ξ^{ij}_{(8)}` (`eq64`). -/
theorem deltaAction_hjMetricVariation_eq_eq64 (h : MetricPerturbation)
    (ξ1 : 𝓢(Spacetime, ℝ)) (ξ2 : Fin 3 → 𝓢(Spacetime, ℝ))
    (ξ6 : 𝓢(Spacetime, ℝ)) (ξ8 : Fin 3 → 𝓢(Spacetime, ℝ)) :
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      l2Inner4 ((hjMetricVariation ξ1 ξ2 ξ6 ξ8).entry μ ν) (eulerLagrangeWeylTensor h μ ν)) =
      l2Inner4 (xi1Expr h) ξ1 +
        (∑ i : Fin 3, l2Inner4 (xi2Expr h i) (ξ2 i)) +
        l2Inner4 (xi6Expr h) ξ6 +
        ∑ i : Fin 3, ∑ j : Fin 3,
          l2Inner4 (xi8Expr h i j) (partial4 j.succ (ξ8 i) + partial4 i.succ (ξ8 j)) := by
  rw [deltaAction_hjMetricVariation_eq_eq63, eq63Pairing_def, ← eulerLagrange_zero_zero_eq,
    ← xi1Expr_eq_eulerLagrange]
  simp_rw [← eulerLagrange_zero_succ_avg_eq, ← xi2Expr_eq_eulerLagrange,
    ← neg_half_eulerLagrange_succ_succ_eq, ← xi8Expr_eq_eulerLagrange]
  rw [← eulerLagrange_succ_succ_sum_eq, ← xi6Expr_eq_eulerLagrange]

end

end Papers.arxiv_2302_07997

end
