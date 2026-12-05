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
# 3+1 Decomposition and First-Order Action (`eq04`, `eq05`)

This module formalizes the 3+1 spatial differential calculus on 4D Schwartz functions, the
extrinsic curvature-like variable `K_{ij}` (`eq04`), the 3D linearized spatial Ricci tensor
`\tilde{R}_{ij}` and scalar `\tilde{R}`, the 3+1 decomposition of the linearized Riemann, Ricci,
and scalar curvatures, and the first-order Lagrangian `ℒ` and action `S_{05}` (`eq05`) together
with its on-shell equivalence to `eq03` and `eq01` proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_07997.laplacianSpace4`: 3D spatial Laplacian `∇² = ∑ i, ∂_i²` on
  `𝓢(Spacetime, ℝ)` with commutativity and `l2Inner4` integration-by-parts identities.
- `Papers.arxiv_2302_07997.extrinsicVar`, `extrinsicVarTrace`: extrinsic curvature-like
  variable `K_{ij}` (`eq04`) and its spatial trace `K = K_i{}^i`.
- `Papers.arxiv_2302_07997.spatialRicci`, `spatialRicciScalar`: 3D linearized spatial Ricci
  tensor `\tilde{R}_{ij}` and scalar `\tilde{R}`.
- `Papers.arxiv_2302_07997.linearizedRiemann_zero_succ_succ_succ`,
  `linearizedRiemann_zero_succ_zero_succ`, `linearizedRicci_zero_succ`,
  `linearizedRicci_zero_zero`, `linearizedRicci_succ_succ`, `linearizedScalar_threePlusOne`:
  3+1 decomposition identities for the linearized curvature tensors.
- `Papers.arxiv_2302_07997.firstOrderLag4`, `firstOrderAction4`,
  `firstOrderLag4_onShell_eq`, `firstOrderAction4_onShell_eq_half_linearizedWeylAction`,
  `firstOrderAction4_onShell_eq_quarter_linearizedCurvatureAction`: first-order Lagrangian
  (`eq05`) with Lagrange multiplier and its on-shell equivalence.

## Source correspondence

`main.tex` (`arXiv:2302.07997v1`), Section 2:
- `\label{eq04}`: `extrinsicVar`, `extrinsicVar_symm`, `extrinsicVarTrace`.
- `\label{eq05}`: `firstOrderLag4`, `firstOrderAction4`, `firstOrderLag4_onShell_eq`,
  `firstOrderAction4_onShell_eq_half_linearizedWeylAction`.

## Formalization Notes

The first-order action `\label{eq05}` integrates on-shell (`K = extrinsicVar h`) to `(1 / 2)`
of `\label{eq03}` (`firstOrderAction4_onShell_eq_half_linearizedWeylAction`) and `(1 / 4)` of
`\label{eq01}` expanded to quadratic order in `h`
(`firstOrderAction4_onShell_eq_quarter_linearizedCurvatureAction`).
-/

noncomputable section

namespace Papers.arxiv_2302_07997

open MeasureTheory SchwartzMap
open scoped LineDeriv SchwartzMap

public section

/-! ### 1. 3D Spatial Differential Operators and 3+1 Metric Bridges -/

/-- Three-dimensional spatial Laplacian `∇² f = ∑ i : Fin 3, ∂_i² f` on 4D Schwartz functions. -/
def laplacianSpace4 (f : 𝓢(Spacetime, ℝ)) : 𝓢(Spacetime, ℝ) :=
  ∑ i : Fin 3, partial4 i.succ (partial4 i.succ f)

lemma laplacianSpace4_def (f : 𝓢(Spacetime, ℝ)) :
    laplacianSpace4 f = ∑ i : Fin 3, partial4 i.succ (partial4 i.succ f) := by rfl

@[simp]
theorem laplacianSpace4_apply (f : 𝓢(Spacetime, ℝ)) (x : Spacetime) :
    laplacianSpace4 f x = ∑ i : Fin 3, partial4 i.succ (partial4 i.succ f) x := by
  simp [laplacianSpace4_def]

@[simp]
theorem laplacianSpace4_add (f g : 𝓢(Spacetime, ℝ)) :
    laplacianSpace4 (f + g) = laplacianSpace4 f + laplacianSpace4 g := by
  simp [laplacianSpace4_def, Finset.sum_add_distrib]

@[simp]
theorem laplacianSpace4_smul (c : ℝ) (f : 𝓢(Spacetime, ℝ)) :
    laplacianSpace4 (c • f) = c • laplacianSpace4 f := by
  simp [laplacianSpace4_def, Finset.smul_sum]

@[simp]
theorem laplacianSpace4_sub (f g : 𝓢(Spacetime, ℝ)) :
    laplacianSpace4 (f - g) = laplacianSpace4 f - laplacianSpace4 g := by
  simp [laplacianSpace4_def, Finset.sum_sub_distrib]

@[simp]
theorem laplacianSpace4_neg (f : 𝓢(Spacetime, ℝ)) :
    laplacianSpace4 (-f) = -laplacianSpace4 f := by
  simp [laplacianSpace4_def, Finset.sum_neg_distrib]

@[simp]
theorem laplacianSpace4_zero : laplacianSpace4 0 = 0 := by
  simp [laplacianSpace4_def]

theorem laplacianSpace4_sum {ι : Type*} (s : Finset ι) (f : ι → 𝓢(Spacetime, ℝ)) :
    laplacianSpace4 (∑ j ∈ s, f j) = ∑ j ∈ s, laplacianSpace4 (f j) := by
  simp only [laplacianSpace4_def, partial4_sum]
  exact Finset.sum_comm

theorem partial4_laplacianSpace4 (μ : Fin 4) (f : 𝓢(Spacetime, ℝ)) :
    partial4 μ (laplacianSpace4 f) = laplacianSpace4 (partial4 μ f) := by
  simp only [laplacianSpace4_def, partial4_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partial4_comm μ i.succ, partial4_comm μ i.succ]

theorem partial4Up_laplacianSpace4 (μ : Fin 4) (f : 𝓢(Spacetime, ℝ)) :
    partial4Up μ (laplacianSpace4 f) = laplacianSpace4 (partial4Up μ f) := by
  simp only [partial4Up_def, laplacianSpace4_smul, partial4_laplacianSpace4]

theorem l2Inner4_laplacianSpace4_right (f g : 𝓢(Spacetime, ℝ)) :
    l2Inner4 f (laplacianSpace4 g) = l2Inner4 (laplacianSpace4 f) g := by
  simp only [laplacianSpace4_def, l2Inner4_sum_right, l2Inner4_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [l2Inner4_partial4_partial4_left]

theorem sum_l2Inner4_spatial_partial4_sq (f g : 𝓢(Spacetime, ℝ)) :
    (∑ i : Fin 3, l2Inner4 (partial4 i.succ f) (partial4 i.succ g)) =
      -l2Inner4 f (laplacianSpace4 g) := by
  rw [laplacianSpace4_def, l2Inner4_sum_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [l2Inner4_partial4_left]

theorem l2Inner4_spatial_hessian (f g : 𝓢(Spacetime, ℝ)) :
    (∑ i : Fin 3, ∑ j : Fin 3,
        l2Inner4 (partial4 i.succ (partial4 j.succ f))
          (partial4 i.succ (partial4 j.succ g))) =
      l2Inner4 (laplacianSpace4 f) (laplacianSpace4 g) := by
  rw [Finset.sum_comm]
  have step (j : Fin 3) :
      (∑ i : Fin 3,
          l2Inner4 (partial4 i.succ (partial4 j.succ f))
            (partial4 i.succ (partial4 j.succ g))) =
        -l2Inner4 (partial4 j.succ f) (partial4 j.succ (laplacianSpace4 g)) := by
    rw [sum_l2Inner4_spatial_partial4_sq, partial4_laplacianSpace4]
  rw [Finset.sum_congr rfl fun j _ ↦ step j, Finset.sum_neg_distrib,
    sum_l2Inner4_spatial_partial4_sq, neg_neg, l2Inner4_laplacianSpace4_right]

theorem partial4Up_zero_eq (f : 𝓢(Spacetime, ℝ)) : partial4Up 0 f = -partial4 0 f := by
  simp [partial4Up_def]

theorem partial4Up_succ_eq (i : Fin 3) (f : 𝓢(Spacetime, ℝ)) :
    partial4Up i.succ f = partial4 i.succ f := by
  simp [partial4Up_def]

theorem waveBox_eq_neg_time_add_laplacianSpace4 (f : 𝓢(Spacetime, ℝ)) :
    waveBox f = -partial4 0 (partial4 0 f) + laplacianSpace4 f := by
  rw [waveBox_def, Fin.sum_univ_succ, partial4Up_zero_eq, partial4_neg]
  simp only [partial4Up_succ_eq, laplacianSpace4_def]

theorem MetricPerturbation.entryUp_zero_zero (h : MetricPerturbation) :
    h.entryUp 0 0 = h.entry 0 0 := by
  simp [MetricPerturbation.entryUp_def]

/-! ### 2. Extrinsic Curvature-Like Variable (`eq04`) and Spatial Ricci Curvature -/

/-- Extrinsic curvature-like variable `K_{ij} = (1/2)(∂_0 h_{ij} - ∂_i h_{0j} - ∂_j h_{0i})`
(`eq04`). -/
def extrinsicVar (h : MetricPerturbation) (i j : Fin 3) : 𝓢(Spacetime, ℝ) :=
  (1 / 2 : ℝ) •
    (partial4 0 (h.entry i.succ j.succ) - partial4 i.succ (h.entry 0 j.succ) -
      partial4 j.succ (h.entry 0 i.succ))

lemma extrinsicVar_def (h : MetricPerturbation) (i j : Fin 3) :
    extrinsicVar h i j =
      (1 / 2 : ℝ) •
        (partial4 0 (h.entry i.succ j.succ) - partial4 i.succ (h.entry 0 j.succ) -
          partial4 j.succ (h.entry 0 i.succ)) := by rfl

@[simp]
theorem extrinsicVar_apply (h : MetricPerturbation) (i j : Fin 3) (x : Spacetime) :
    extrinsicVar h i j x =
      (1 / 2 : ℝ) *
        (partial4 0 (h.entry i.succ j.succ) x - partial4 i.succ (h.entry 0 j.succ) x -
          partial4 j.succ (h.entry 0 i.succ) x) := by
  simp [extrinsicVar_def, smul_eq_mul]

theorem extrinsicVar_symm (h : MetricPerturbation) (i j : Fin 3) :
    extrinsicVar h i j = extrinsicVar h j i := by
  ext x; simp only [extrinsicVar_apply, h.symm i.succ j.succ]; ring

@[simp]
theorem extrinsicVar_add (h k : MetricPerturbation) (i j : Fin 3) :
    extrinsicVar (h + k) i j = extrinsicVar h i j + extrinsicVar k i j := by
  ext x; simp only [extrinsicVar_apply, add_entry, partial4_add, add_apply]; ring

@[simp]
theorem extrinsicVar_smul (c : ℝ) (h : MetricPerturbation) (i j : Fin 3) :
    extrinsicVar (c • h) i j = c • extrinsicVar h i j := by
  ext x; simp only [extrinsicVar_apply, smul_entry, partial4_smul, smul_apply, smul_eq_mul]; ring

@[simp]
theorem extrinsicVar_neg (h : MetricPerturbation) (i j : Fin 3) :
    extrinsicVar (-h) i j = -extrinsicVar h i j := by
  rw [← neg_one_smul ℝ h, extrinsicVar_smul, neg_one_smul]

@[simp]
theorem extrinsicVar_sub (h k : MetricPerturbation) (i j : Fin 3) :
    extrinsicVar (h - k) i j = extrinsicVar h i j - extrinsicVar k i j := by
  rw [sub_eq_add_neg, extrinsicVar_add, extrinsicVar_neg, ← sub_eq_add_neg]

@[simp]
theorem extrinsicVar_zero (i j : Fin 3) : extrinsicVar 0 i j = 0 := by
  simp [extrinsicVar_def]

/-- Spatial trace `K = ∑ i, K_{ii}` of the extrinsic curvature-like variable (`eq04`). -/
def extrinsicVarTrace (h : MetricPerturbation) : 𝓢(Spacetime, ℝ) :=
  ∑ i : Fin 3, extrinsicVar h i i

lemma extrinsicVarTrace_def (h : MetricPerturbation) :
    extrinsicVarTrace h = ∑ i : Fin 3, extrinsicVar h i i := by rfl

@[simp]
theorem extrinsicVarTrace_apply (h : MetricPerturbation) (x : Spacetime) :
    extrinsicVarTrace h x = ∑ i : Fin 3, extrinsicVar h i i x := by
  simp [extrinsicVarTrace_def]

@[simp]
theorem extrinsicVarTrace_add (h k : MetricPerturbation) :
    extrinsicVarTrace (h + k) = extrinsicVarTrace h + extrinsicVarTrace k := by
  simp [extrinsicVarTrace_def, Finset.sum_add_distrib]

@[simp]
theorem extrinsicVarTrace_smul (c : ℝ) (h : MetricPerturbation) :
    extrinsicVarTrace (c • h) = c • extrinsicVarTrace h := by
  simp [extrinsicVarTrace_def, Finset.smul_sum]

@[simp]
theorem extrinsicVarTrace_sub (h k : MetricPerturbation) :
    extrinsicVarTrace (h - k) = extrinsicVarTrace h - extrinsicVarTrace k := by
  simp [extrinsicVarTrace_def, Finset.sum_sub_distrib]

@[simp]
theorem extrinsicVarTrace_neg (h : MetricPerturbation) :
    extrinsicVarTrace (-h) = -extrinsicVarTrace h := by
  simp [extrinsicVarTrace_def, Finset.sum_neg_distrib]

@[simp]
theorem extrinsicVarTrace_zero : extrinsicVarTrace 0 = 0 := by
  simp [extrinsicVarTrace_def]

theorem extrinsicVarTrace_eq (h : MetricPerturbation) :
    extrinsicVarTrace h =
      (1 / 2 : ℝ) • partial4 0 h.spatialTrace -
        ∑ i : Fin 3, partial4 i.succ (h.entry 0 i.succ) := by
  simp only [extrinsicVarTrace_def, MetricPerturbation.spatialTrace_def, partial4_sum]
  ext x
  simp only [sum_apply, extrinsicVar_apply, sub_apply, smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Three-dimensional linearized spatial Ricci tensor `\tilde{R}_{ij}`. -/
def spatialRicci (h : MetricPerturbation) (i j : Fin 3) : 𝓢(Spacetime, ℝ) :=
  (1 / 2 : ℝ) •
    (∑ k : Fin 3, partial4 i.succ (partial4 k.succ (h.entry k.succ j.succ)) +
      ∑ k : Fin 3, partial4 j.succ (partial4 k.succ (h.entry k.succ i.succ)) -
      laplacianSpace4 (h.entry i.succ j.succ) -
      partial4 i.succ (partial4 j.succ h.spatialTrace))

lemma spatialRicci_def (h : MetricPerturbation) (i j : Fin 3) :
    spatialRicci h i j =
      (1 / 2 : ℝ) •
        (∑ k : Fin 3, partial4 i.succ (partial4 k.succ (h.entry k.succ j.succ)) +
          ∑ k : Fin 3, partial4 j.succ (partial4 k.succ (h.entry k.succ i.succ)) -
          laplacianSpace4 (h.entry i.succ j.succ) -
          partial4 i.succ (partial4 j.succ h.spatialTrace)) := by rfl

@[simp]
theorem spatialRicci_apply (h : MetricPerturbation) (i j : Fin 3) (x : Spacetime) :
    spatialRicci h i j x =
      (1 / 2 : ℝ) *
        (∑ k : Fin 3, partial4 i.succ (partial4 k.succ (h.entry k.succ j.succ)) x +
          ∑ k : Fin 3, partial4 j.succ (partial4 k.succ (h.entry k.succ i.succ)) x -
          laplacianSpace4 (h.entry i.succ j.succ) x -
          partial4 i.succ (partial4 j.succ h.spatialTrace) x) := by
  simp [spatialRicci_def, smul_eq_mul]

theorem spatialRicci_symm (h : MetricPerturbation) (i j : Fin 3) :
    spatialRicci h i j = spatialRicci h j i := by
  ext x; simp only [spatialRicci_apply, h.symm i.succ j.succ, partial4_comm i.succ j.succ]; ring

private lemma spatialTrace_add' (h k : MetricPerturbation) :
    (h + k).spatialTrace = h.spatialTrace + k.spatialTrace := by
  simp [MetricPerturbation.spatialTrace_def, Finset.sum_add_distrib]

private lemma spatialTrace_smul' (c : ℝ) (h : MetricPerturbation) :
    (c • h).spatialTrace = c • h.spatialTrace := by
  simp [MetricPerturbation.spatialTrace_def, Finset.smul_sum]

@[simp]
theorem spatialRicci_add (h k : MetricPerturbation) (i j : Fin 3) :
    spatialRicci (h + k) i j = spatialRicci h i j + spatialRicci k i j := by
  ext x
  simp only [spatialRicci_apply, add_entry, spatialTrace_add', partial4_add, laplacianSpace4_add,
    add_apply, Finset.sum_add_distrib]
  ring

@[simp]
theorem spatialRicci_smul (c : ℝ) (h : MetricPerturbation) (i j : Fin 3) :
    spatialRicci (c • h) i j = c • spatialRicci h i j := by
  ext x
  simp only [spatialRicci_apply, smul_entry, spatialTrace_smul', partial4_smul,
    laplacianSpace4_smul, smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

@[simp]
theorem spatialRicci_neg (h : MetricPerturbation) (i j : Fin 3) :
    spatialRicci (-h) i j = -spatialRicci h i j := by
  rw [← neg_one_smul ℝ h, spatialRicci_smul, neg_one_smul]

@[simp]
theorem spatialRicci_sub (h k : MetricPerturbation) (i j : Fin 3) :
    spatialRicci (h - k) i j = spatialRicci h i j - spatialRicci k i j := by
  rw [sub_eq_add_neg, spatialRicci_add, spatialRicci_neg, ← sub_eq_add_neg]

@[simp]
theorem spatialRicci_zero (i j : Fin 3) : spatialRicci 0 i j = 0 := by
  simp [spatialRicci_def, MetricPerturbation.spatialTrace_def]

/-- Three-dimensional linearized spatial Ricci scalar `\tilde{R} = ∑ i, \tilde{R}_{ii}`. -/
def spatialRicciScalar (h : MetricPerturbation) : 𝓢(Spacetime, ℝ) :=
  ∑ i : Fin 3, spatialRicci h i i

lemma spatialRicciScalar_def (h : MetricPerturbation) :
    spatialRicciScalar h = ∑ i : Fin 3, spatialRicci h i i := by rfl

@[simp]
theorem spatialRicciScalar_apply (h : MetricPerturbation) (x : Spacetime) :
    spatialRicciScalar h x = ∑ i : Fin 3, spatialRicci h i i x := by
  simp [spatialRicciScalar_def]

@[simp]
theorem spatialRicciScalar_add (h k : MetricPerturbation) :
    spatialRicciScalar (h + k) = spatialRicciScalar h + spatialRicciScalar k := by
  simp [spatialRicciScalar_def, Finset.sum_add_distrib]

@[simp]
theorem spatialRicciScalar_smul (c : ℝ) (h : MetricPerturbation) :
    spatialRicciScalar (c • h) = c • spatialRicciScalar h := by
  simp [spatialRicciScalar_def, Finset.smul_sum]

@[simp]
theorem spatialRicciScalar_sub (h k : MetricPerturbation) :
    spatialRicciScalar (h - k) = spatialRicciScalar h - spatialRicciScalar k := by
  simp [spatialRicciScalar_def, Finset.sum_sub_distrib]

@[simp]
theorem spatialRicciScalar_neg (h : MetricPerturbation) :
    spatialRicciScalar (-h) = -spatialRicciScalar h := by
  simp [spatialRicciScalar_def, Finset.sum_neg_distrib]

@[simp]
theorem spatialRicciScalar_zero : spatialRicciScalar 0 = 0 := by
  simp [spatialRicciScalar_def]

theorem spatialRicciScalar_eq (h : MetricPerturbation) :
    spatialRicciScalar h =
      (∑ i : Fin 3, ∑ k : Fin 3, partial4 i.succ (partial4 k.succ (h.entry k.succ i.succ))) -
        laplacianSpace4 h.spatialTrace := by
  ext x
  simp only [spatialRicciScalar_apply, spatialRicci_apply, sub_apply, sum_apply,
    MetricPerturbation.spatialTrace_def, partial4_sum, laplacianSpace4_sum, laplacianSpace4_apply]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hswap :
      (∑ i : Fin 3, ∑ k : Fin 3,
          partial4 k.succ (partial4 k.succ (h.entry i.succ i.succ)) x) =
        ∑ k : Fin 3, ∑ i : Fin 3,
          partial4 k.succ (partial4 k.succ (h.entry i.succ i.succ)) x := Finset.sum_comm
  rw [hswap]
  ring

theorem spatialRicci_eq_sum_linearizedRiemann (h : MetricPerturbation) (j l : Fin 3) :
    spatialRicci h j l = ∑ i : Fin 3, linearizedRiemann h i.succ j.succ i.succ l.succ := by
  ext x
  simp only [spatialRicci_apply, sum_apply, linearizedRiemann_def, smul_apply, sub_apply,
    add_apply, smul_eq_mul, laplacianSpace4_apply, MetricPerturbation.spatialTrace_def,
    partial4_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h2 :
      (∑ i : Fin 3, partial4 i.succ (partial4 l.succ (h.entry j.succ i.succ)) x) =
        ∑ i : Fin 3, partial4 l.succ (partial4 i.succ (h.entry i.succ j.succ)) x := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partial4_comm i.succ l.succ, h.symm j.succ i.succ]
  rw [h2]

/-! ### 3. 3+1 Decomposition of Linearized Curvature Tensors -/

/-- `R^{(1)}_{0 i j k} = ∂_k K_{ij} - ∂_j K_{ik}`. -/
theorem linearizedRiemann_zero_succ_succ_succ (h : MetricPerturbation) (i j k : Fin 3) :
    linearizedRiemann h 0 i.succ j.succ k.succ =
      partial4 k.succ (extrinsicVar h i j) - partial4 j.succ (extrinsicVar h i k) := by
  simp only [linearizedRiemann_def, extrinsicVar_def, partial4_smul, partial4_sub]
  rw [partial4_comm k.succ 0, partial4_comm k.succ i.succ, partial4_comm k.succ j.succ,
    partial4_comm j.succ 0, partial4_comm j.succ i.succ, h.symm i.succ j.succ,
    h.symm i.succ k.succ]
  ext x; simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]; ring

/-- `R^{(1)}_{0 i 0 j} = -∂_0 K_{ij} - (1/2) ∂_i ∂_j h_{00}`. -/
theorem linearizedRiemann_zero_succ_zero_succ (h : MetricPerturbation) (i j : Fin 3) :
    linearizedRiemann h 0 i.succ 0 j.succ =
      -partial4 0 (extrinsicVar h i j) -
        (1 / 2 : ℝ) • partial4 i.succ (partial4 j.succ (h.entry 0 0)) := by
  simp only [linearizedRiemann_def, extrinsicVar_def, partial4_smul, partial4_sub]
  rw [partial4_comm i.succ 0, h.symm i.succ 0]
  ext x; simp only [sub_apply, neg_apply, smul_apply, add_apply, smul_eq_mul]; ring

private lemma linearizedRiemann_antisymm_left (h : MetricPerturbation) (a b c d : Fin 4) :
    linearizedRiemann h a b c d = -linearizedRiemann h b a c d := by
  ext x; simp only [linearizedRiemann_def, neg_apply, smul_apply, sub_apply, add_apply,
    smul_eq_mul]; ring

private lemma linearizedRiemann_antisymm_right (h : MetricPerturbation) (a b c d : Fin 4) :
    linearizedRiemann h a b c d = -linearizedRiemann h a b d c := by
  ext x; simp only [linearizedRiemann_def, neg_apply, smul_apply, sub_apply, add_apply,
    smul_eq_mul]; ring

private lemma linearizedRiemann_pair_symm (h : MetricPerturbation) (a b c d : Fin 4) :
    linearizedRiemann h a b c d = linearizedRiemann h c d a b := by
  simp only [linearizedRiemann_def, h.symm a d, h.symm b c, h.symm b d, h.symm a c,
    partial4_comm b c, partial4_comm a d, partial4_comm a c, partial4_comm b d]
  ext x; simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]; ring

private lemma linearizedRiemann_diag_left (h : MetricPerturbation) (a c d : Fin 4) :
    linearizedRiemann h a a c d = 0 := by
  have hneg := linearizedRiemann_antisymm_left h a a c d
  ext x
  have hx := congrArg (fun f : 𝓢(Spacetime, ℝ) ↦ f x) hneg
  simp only [neg_apply] at hx; simp only [zero_apply]; linarith

private lemma linearizedRiemann_diag_right (h : MetricPerturbation) (a b c : Fin 4) :
    linearizedRiemann h a b c c = 0 := by
  have hneg := linearizedRiemann_antisymm_right h a b c c
  ext x
  have hx := congrArg (fun f : 𝓢(Spacetime, ℝ) ↦ f x) hneg
  simp only [neg_apply] at hx; simp only [zero_apply]; linarith

private lemma linearizedRicci_symm (h : MetricPerturbation) (b d : Fin 4) :
    linearizedRicci h b d = linearizedRicci h d b := by
  simp only [linearizedRicci_def]
  exact Finset.sum_congr rfl fun a _ ↦ congrArg _ (linearizedRiemann_pair_symm h a b a d)

/-- `R^{(1)}_{0i} = ∑ k, ∂_k K_{ki} - ∂_i K`. -/
theorem linearizedRicci_zero_succ (h : MetricPerturbation) (i : Fin 3) :
    linearizedRicci h 0 i.succ =
      (∑ k : Fin 3, partial4 k.succ (extrinsicVar h k i)) -
        partial4 i.succ (extrinsicVarTrace h) := by
  rw [linearizedRicci_def, Fin.sum_univ_succ]
  simp only [minkowskiSign_zero, minkowskiSign_succ, neg_one_smul, one_smul,
    linearizedRiemann_diag_left, neg_zero, zero_add]
  have step (k : Fin 3) :
      linearizedRiemann h k.succ 0 k.succ i.succ =
        partial4 k.succ (extrinsicVar h k i) - partial4 i.succ (extrinsicVar h k k) := by
    rw [linearizedRiemann_antisymm_left, linearizedRiemann_zero_succ_succ_succ]
    ext x; simp only [neg_apply, sub_apply]; ring
  simp_rw [step, Finset.sum_sub_distrib, extrinsicVarTrace_def, partial4_sum]

/-- `R^{(1)}_{00} = -∂_0 K - (1/2) ∇² h_{00}`. -/
theorem linearizedRicci_zero_zero (h : MetricPerturbation) :
    linearizedRicci h 0 0 =
      -partial4 0 (extrinsicVarTrace h) - (1 / 2 : ℝ) • laplacianSpace4 (h.entry 0 0) := by
  rw [linearizedRicci_def, Fin.sum_univ_succ]
  simp only [minkowskiSign_zero, minkowskiSign_succ, neg_one_smul, one_smul,
    linearizedRiemann_diag_left, neg_zero, zero_add]
  have step (k : Fin 3) :
      linearizedRiemann h k.succ 0 k.succ 0 =
        -partial4 0 (extrinsicVar h k k) -
          (1 / 2 : ℝ) • partial4 k.succ (partial4 k.succ (h.entry 0 0)) := by
    rw [linearizedRiemann_antisymm_left, linearizedRiemann_antisymm_right, neg_neg,
      linearizedRiemann_zero_succ_zero_succ]
  simp_rw [step, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum,
    extrinsicVarTrace_def, partial4_sum, laplacianSpace4_def]

/-- `R^{(1)}_{ij} = \tilde{R}_{ij} + ∂_0 K_{ij} + (1/2) ∂_i ∂_j h_{00}`. -/
theorem linearizedRicci_succ_succ (h : MetricPerturbation) (i j : Fin 3) :
    linearizedRicci h i.succ j.succ =
      spatialRicci h i j + partial4 0 (extrinsicVar h i j) +
        (1 / 2 : ℝ) • partial4 i.succ (partial4 j.succ (h.entry 0 0)) := by
  rw [linearizedRicci_def, Fin.sum_univ_succ]
  simp only [minkowskiSign_zero, minkowskiSign_succ, neg_one_smul, one_smul]
  rw [linearizedRiemann_zero_succ_zero_succ, ← spatialRicci_eq_sum_linearizedRiemann]
  ext x; simp only [add_apply, neg_apply, sub_apply, smul_apply, smul_eq_mul]; ring

/-- `R^{(1)} = \tilde{R} + 2 ∂_0 K + ∇² h_{00}`. -/
theorem linearizedScalar_threePlusOne (h : MetricPerturbation) :
    linearizedScalar h =
      spatialRicciScalar h + (2 : ℝ) • partial4 0 (extrinsicVarTrace h) +
        laplacianSpace4 (h.entry 0 0) := by
  rw [linearizedScalar_def, Fin.sum_univ_succ]
  simp only [minkowskiSign_zero, minkowskiSign_succ, neg_one_smul, one_smul,
    linearizedRicci_zero_zero, linearizedRicci_succ_succ, Finset.sum_add_distrib,
    ← Finset.smul_sum, spatialRicciScalar_def, extrinsicVarTrace_def, partial4_sum,
    laplacianSpace4_def]
  ext x; simp only [add_apply, neg_apply, sub_apply, smul_apply, smul_eq_mul]; ring

/-! ### 4. 3D Gauss-Bonnet Identity and 3+1 Reduction of `linearizedCurvatureAction` -/

private lemma sum_fin3_symm_diag_zero (f : Fin 3 → Fin 3 → ℝ)
    (hdiag : ∀ i : Fin 3, f i i = 0) (hsym : ∀ i j : Fin 3, f i j = f j i) :
    (∑ i : Fin 3, ∑ j : Fin 3, f i j) = 2 * (f 0 1 + f 0 2 + f 1 2) := by
  simp only [Fin.sum_univ_three, hdiag 0, hdiag 1, hdiag 2, hsym 1 0, hsym 2 0, hsym 2 1]
  ring

private lemma riemann3_gaussBonnet (T : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (h1 : ∀ i j k l, T i j k l = -T j i k l)
    (h2 : ∀ i j k l, T i j k l = -T i j l k)
    (h3 : ∀ i j k l, T i j k l = T k l i j) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, T i j k l * T i j k l) =
      4 * (∑ j : Fin 3, ∑ l : Fin 3, (∑ i : Fin 3, T i j i l) * (∑ i : Fin 3, T i j i l)) -
        (∑ j : Fin 3, ∑ i : Fin 3, T i j i j) * (∑ j : Fin 3, ∑ i : Fin 3, T i j i j) := by
  have hd1 (i k l : Fin 3) : T i i k l = 0 := by linarith [h1 i i k l]
  have hd2 (i j k : Fin 3) : T i j k k = 0 := by linarith [h2 i j k k]
  let g (i j : Fin 3) : ℝ := ∑ k : Fin 3, ∑ l : Fin 3, T i j k l * T i j k l
  have hg_eq (i j : Fin 3) :
      g i j = 2 * (T i j 0 1 * T i j 0 1 + T i j 0 2 * T i j 0 2 + T i j 1 2 * T i j 1 2) := by
    refine sum_fin3_symm_diag_zero (fun k l ↦ T i j k l * T i j k l) ?_ ?_
    · intro k; simp [hd2 i j k]
    · intro k l; rw [h2 i j k l]; ring
  have hLHS :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, T i j k l * T i j k l) =
        4 * (T 0 1 0 1 ^ 2 + T 0 2 0 2 ^ 2 + T 1 2 1 2 ^ 2) +
          8 * (T 0 1 0 2 ^ 2 + T 0 1 1 2 ^ 2 + T 0 2 1 2 ^ 2) := by
    change (∑ i : Fin 3, ∑ j : Fin 3, g i j) = _
    rw [sum_fin3_symm_diag_zero g (fun i ↦ by simp [g, hd1 i])
      (fun i j ↦ by simp only [g, h1 i j]; ring_nf), hg_eq 0 1, hg_eq 0 2, hg_eq 1 2,
      h3 0 2 0 1, h3 1 2 0 1, h3 1 2 0 2]
    ring
  let ric (j l : Fin 3) : ℝ := ∑ i : Fin 3, T i j i l
  have hr00 : ric 0 0 = T 0 1 0 1 + T 0 2 0 2 := by
    simp only [ric, Fin.sum_univ_three, hd1 0]
    rw [h1 1 0 1 0, h2 0 1 1 0, h1 2 0 2 0, h2 0 2 2 0]; ring
  have hr11 : ric 1 1 = T 0 1 0 1 + T 1 2 1 2 := by
    simp only [ric, Fin.sum_univ_three, hd1 1]; rw [h1 2 1 2 1, h2 1 2 2 1]; ring
  have hr22 : ric 2 2 = T 0 2 0 2 + T 1 2 1 2 := by
    simp only [ric, Fin.sum_univ_three, hd1 2]; ring
  have hr01 : ric 0 1 = T 0 2 1 2 := by
    simp only [ric, Fin.sum_univ_three, hd1 0, hd2 1 0]; rw [h1 2 0 2 1, h2 0 2 2 1]; ring
  have hr02 : ric 0 2 = -T 0 1 1 2 := by
    simp only [ric, Fin.sum_univ_three, hd1 0, hd2 2 0]; rw [h1 1 0 1 2]; ring
  have hr12 : ric 1 2 = T 0 1 0 2 := by
    simp only [ric, Fin.sum_univ_three, hd1 1, hd2 2 1]; ring
  have hrsym (j l : Fin 3) : ric j l = ric l j :=
    Finset.sum_congr rfl fun i _ ↦ h3 i j i l
  have hRic2 :
      (∑ j : Fin 3, ∑ l : Fin 3, ric j l * ric j l) =
        (T 0 1 0 1 + T 0 2 0 2) ^ 2 + (T 0 1 0 1 + T 1 2 1 2) ^ 2 +
          (T 0 2 0 2 + T 1 2 1 2) ^ 2 +
          2 * (T 0 2 1 2 ^ 2 + T 0 1 1 2 ^ 2 + T 0 1 0 2 ^ 2) := by
    simp only [Fin.sum_univ_three, hrsym 1 0, hrsym 2 0, hrsym 2 1, hr00, hr11, hr22, hr01, hr02,
      hr12]
    ring
  have hSc : (∑ j : Fin 3, ric j j) = 2 * (T 0 1 0 1 + T 0 2 0 2 + T 1 2 1 2) := by
    simp only [Fin.sum_univ_three, hr00, hr11, hr22]; ring
  rw [hLHS]
  change _ = 4 * (∑ j : Fin 3, ∑ l : Fin 3, ric j l * ric j l) -
    (∑ j : Fin 3, ric j j) * (∑ j : Fin 3, ric j j)
  rw [hRic2, hSc]
  ring

private lemma integral_schwartz_add (f g : 𝓢(Spacetime, ℝ)) :
    (∫ x : Spacetime, (f + g) x) = (∫ x : Spacetime, f x) + ∫ x : Spacetime, g x := by
  simp only [add_apply]; exact integral_add f.integrable g.integrable

private lemma integral_schwartz_sub (f g : 𝓢(Spacetime, ℝ)) :
    (∫ x : Spacetime, (f - g) x) = (∫ x : Spacetime, f x) - ∫ x : Spacetime, g x := by
  simp only [sub_apply]; exact integral_sub f.integrable g.integrable

private lemma integral_schwartz_smul (c : ℝ) (f : 𝓢(Spacetime, ℝ)) :
    (∫ x : Spacetime, (c • f) x) = c * ∫ x : Spacetime, f x := by
  simp only [smul_apply, smul_eq_mul, integral_const_mul]

private lemma integral_schwartz_sum {ι : Type*} (s : Finset ι) (F : ι → 𝓢(Spacetime, ℝ)) :
    (∫ x : Spacetime, (∑ i ∈ s, F i) x) = ∑ i ∈ s, ∫ x : Spacetime, F i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons, add_apply]
    rw [integral_add (F a).integrable (∑ i ∈ s, F i).integrable, ih]

private lemma integral_schwartzMul (f g : 𝓢(Spacetime, ℝ)) :
    (∫ x : Spacetime, schwartzMul f g x) = l2Inner4 f g := by
  simp only [l2Inner4_def, schwartzMul_apply]

private lemma l2Inner4_add_sq (a b : 𝓢(Spacetime, ℝ)) :
    l2Inner4 (a + b) (a + b) = l2Inner4 a a + 2 * l2Inner4 a b + l2Inner4 b b := by
  rw [l2Inner4_add_left, l2Inner4_add_right, l2Inner4_add_right, l2Inner4_comm b a]; ring

private lemma l2Inner4_sub_sq (a b : 𝓢(Spacetime, ℝ)) :
    l2Inner4 (a - b) (a - b) = l2Inner4 a a - 2 * l2Inner4 a b + l2Inner4 b b := by
  rw [l2Inner4_sub_left, l2Inner4_sub_right, l2Inner4_sub_right, l2Inner4_comm b a]; ring

private lemma l2Inner4_add3_sq (a b c : 𝓢(Spacetime, ℝ)) :
    l2Inner4 (a + b + c) (a + b + c) =
      l2Inner4 a a + l2Inner4 b b + l2Inner4 c c +
        2 * l2Inner4 a b + 2 * l2Inner4 a c + 2 * l2Inner4 b c := by
  rw [l2Inner4_add_sq, l2Inner4_add_sq, l2Inner4_add_left]
  ring

private lemma l2Inner4_spatialRiemann_sq (h : MetricPerturbation) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        l2Inner4 (linearizedRiemann h i.succ j.succ k.succ l.succ)
          (linearizedRiemann h i.succ j.succ k.succ l.succ)) =
      4 * (∑ i : Fin 3, ∑ j : Fin 3, l2Inner4 (spatialRicci h i j) (spatialRicci h i j)) -
        l2Inner4 (spatialRicciScalar h) (spatialRicciScalar h) := by
  have heq :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          schwartzMul (linearizedRiemann h i.succ j.succ k.succ l.succ)
            (linearizedRiemann h i.succ j.succ k.succ l.succ)) =
        (4 : ℝ) •
            (∑ j : Fin 3, ∑ l : Fin 3, schwartzMul (spatialRicci h j l) (spatialRicci h j l)) -
          schwartzMul (spatialRicciScalar h) (spatialRicciScalar h) := by
    ext x
    simp only [sum_apply, sub_apply, smul_apply, schwartzMul_apply, smul_eq_mul,
      spatialRicciScalar_apply, spatialRicci_eq_sum_linearizedRiemann]
    exact riemann3_gaussBonnet (fun i j k l ↦ linearizedRiemann h i.succ j.succ k.succ l.succ x)
      (fun i j k l ↦ by rw [linearizedRiemann_antisymm_left h i.succ j.succ k.succ l.succ]; rfl)
      (fun i j k l ↦ by rw [linearizedRiemann_antisymm_right h i.succ j.succ k.succ l.succ]; rfl)
      (fun i j k l ↦ by rw [linearizedRiemann_pair_symm h i.succ j.succ k.succ l.succ])
  have hint := congrArg (fun f : 𝓢(Spacetime, ℝ) ↦ ∫ x : Spacetime, f x) heq
  simp only [integral_schwartz_sub, integral_schwartz_smul, integral_schwartz_sum,
    integral_schwartzMul] at hint
  exact hint

private lemma sum_spatial_div_ibp (h : MetricPerturbation) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        l2Inner4 (partial4 k.succ (extrinsicVar h i j))
          (partial4 j.succ (extrinsicVar h i k))) =
      ∑ j : Fin 3,
        l2Inner4 (∑ i : Fin 3, partial4 i.succ (extrinsicVar h i j))
          (∑ k : Fin 3, partial4 k.succ (extrinsicVar h k j)) := by
  have step (i j k : Fin 3) :
      l2Inner4 (partial4 k.succ (extrinsicVar h i j)) (partial4 j.succ (extrinsicVar h i k)) =
        l2Inner4 (partial4 j.succ (extrinsicVar h j i)) (partial4 k.succ (extrinsicVar h k i)) := by
    rw [l2Inner4_partial4_left, partial4_comm k.succ j.succ, ← l2Inner4_partial4_left,
      extrinsicVar_symm h i j, extrinsicVar_symm h i k]
  trans ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      l2Inner4 (partial4 j.succ (extrinsicVar h j i)) (partial4 k.succ (extrinsicVar h k i))
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ step i j k
  · simp only [l2Inner4_sum_left, l2Inner4_sum_right]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

private lemma l2Inner4_linearizedRiemann_split (h : MetricPerturbation) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
          l2Inner4 (linearizedRiemann h a b c d) (linearizedRiemann h a b c d)) =
      4 * (∑ i : Fin 3, ∑ j : Fin 3,
          l2Inner4 (linearizedRiemann h 0 i.succ 0 j.succ)
            (linearizedRiemann h 0 i.succ 0 j.succ)) -
        4 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          l2Inner4 (linearizedRiemann h 0 i.succ j.succ k.succ)
            (linearizedRiemann h 0 i.succ j.succ k.succ)) +
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          l2Inner4 (linearizedRiemann h i.succ j.succ k.succ l.succ)
            (linearizedRiemann h i.succ j.succ k.succ l.succ) := by
  have splitCD (a b : Fin 4) :
      (∑ c : Fin 4, ∑ d : Fin 4,
          (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
            l2Inner4 (linearizedRiemann h a b c d) (linearizedRiemann h a b c d)) =
        -2 * (minkowskiSign a * minkowskiSign b) *
            (∑ k : Fin 3,
              l2Inner4 (linearizedRiemann h a b 0 k.succ) (linearizedRiemann h a b 0 k.succ)) +
          (minkowskiSign a * minkowskiSign b) *
            ∑ k : Fin 3, ∑ l : Fin 3,
              l2Inner4 (linearizedRiemann h a b k.succ l.succ)
                (linearizedRiemann h a b k.succ l.succ) := by
    rw [Fin.sum_univ_succ]; simp_rw [Fin.sum_univ_succ]
    simp only [minkowskiSign_zero, minkowskiSign_succ, linearizedRiemann_diag_right,
      l2Inner4_zero_right, mul_zero, zero_add]
    have hswap (k : Fin 3) :
        l2Inner4 (linearizedRiemann h a b k.succ 0) (linearizedRiemann h a b k.succ 0) =
          l2Inner4 (linearizedRiemann h a b 0 k.succ) (linearizedRiemann h a b 0 k.succ) := by
      rw [linearizedRiemann_antisymm_right h a b k.succ 0, l2Inner4_neg_left, l2Inner4_neg_right,
        neg_neg]
    simp_rw [hswap, mul_one, mul_neg, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  simp_rw [splitCD]
  simp only [Finset.sum_add_distrib, Fin.sum_univ_succ (n := 3), minkowskiSign_zero,
    minkowskiSign_succ, linearizedRiemann_diag_left, l2Inner4_zero_right, mul_zero, zero_add,
    Finset.sum_const_zero]
  have hs1 (i : Fin 3) :
      (∑ k : Fin 3, l2Inner4 (linearizedRiemann h i.succ 0 0 k.succ)
          (linearizedRiemann h i.succ 0 0 k.succ)) =
        ∑ k : Fin 3, l2Inner4 (linearizedRiemann h 0 i.succ 0 k.succ)
          (linearizedRiemann h 0 i.succ 0 k.succ) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [linearizedRiemann_antisymm_left, l2Inner4_neg_left, l2Inner4_neg_right, neg_neg]
  have hs2 (i : Fin 3) :
      (∑ k : Fin 3, ∑ l : Fin 3, l2Inner4 (linearizedRiemann h i.succ 0 k.succ l.succ)
          (linearizedRiemann h i.succ 0 k.succ l.succ)) =
        ∑ k : Fin 3, ∑ l : Fin 3, l2Inner4 (linearizedRiemann h 0 i.succ k.succ l.succ)
          (linearizedRiemann h 0 i.succ k.succ l.succ) :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [linearizedRiemann_antisymm_left, l2Inner4_neg_left, l2Inner4_neg_right, neg_neg]
  have hs3 :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          l2Inner4 (linearizedRiemann h i.succ j.succ 0 k.succ)
            (linearizedRiemann h i.succ j.succ 0 k.succ)) =
        ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
          l2Inner4 (linearizedRiemann h 0 k.succ i.succ j.succ)
            (linearizedRiemann h 0 k.succ i.succ j.succ) := by
    have hpair (i j k : Fin 3) :
        l2Inner4 (linearizedRiemann h i.succ j.succ 0 k.succ)
            (linearizedRiemann h i.succ j.succ 0 k.succ) =
          l2Inner4 (linearizedRiemann h 0 k.succ i.succ j.succ)
            (linearizedRiemann h 0 k.succ i.succ j.succ) := by
      rw [linearizedRiemann_pair_symm]
    simp_rw [hpair]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  simp_rw [hs1, hs2]
  simp only [mul_one, mul_neg, neg_mul, one_mul, neg_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hs3]
  ring

private lemma l2Inner4_linearizedRiemann_threePlusOne (h : MetricPerturbation) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        (minkowskiSign a * minkowskiSign b * minkowskiSign c * minkowskiSign d) *
          l2Inner4 (linearizedRiemann h a b c d) (linearizedRiemann h a b c d)) =
      4 * (∑ i : Fin 3, ∑ j : Fin 3,
          l2Inner4 (partial4 0 (extrinsicVar h i j)) (partial4 0 (extrinsicVar h i j))) +
        4 * (∑ i : Fin 3, ∑ j : Fin 3,
          l2Inner4 (partial4 0 (extrinsicVar h i j))
            (partial4 i.succ (partial4 j.succ (h.entry 0 0)))) +
        l2Inner4 (laplacianSpace4 (h.entry 0 0)) (laplacianSpace4 (h.entry 0 0)) -
        8 * (∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
          l2Inner4 (partial4 j.succ (extrinsicVar h i k))
            (partial4 j.succ (extrinsicVar h i k))) +
        8 * (∑ j : Fin 3,
          l2Inner4 (∑ i : Fin 3, partial4 i.succ (extrinsicVar h i j))
            (∑ k : Fin 3, partial4 k.succ (extrinsicVar h k j))) +
        4 * (∑ i : Fin 3, ∑ j : Fin 3, l2Inner4 (spatialRicci h i j) (spatialRicci h i j)) -
        l2Inner4 (spatialRicciScalar h) (spatialRicciScalar h) := by
  have h2t :
      (∑ i : Fin 3, ∑ j : Fin 3,
          l2Inner4 (linearizedRiemann h 0 i.succ 0 j.succ)
            (linearizedRiemann h 0 i.succ 0 j.succ)) =
        (∑ i : Fin 3, ∑ j : Fin 3,
            l2Inner4 (partial4 0 (extrinsicVar h i j)) (partial4 0 (extrinsicVar h i j))) +
          (∑ i : Fin 3, ∑ j : Fin 3,
            l2Inner4 (partial4 0 (extrinsicVar h i j))
              (partial4 i.succ (partial4 j.succ (h.entry 0 0)))) +
          (1 / 4 : ℝ) * l2Inner4 (laplacianSpace4 (h.entry 0 0))
            (laplacianSpace4 (h.entry 0 0)) := by
    have step (i j : Fin 3) :
        l2Inner4 (linearizedRiemann h 0 i.succ 0 j.succ)
            (linearizedRiemann h 0 i.succ 0 j.succ) =
          l2Inner4 (partial4 0 (extrinsicVar h i j)) (partial4 0 (extrinsicVar h i j)) +
            l2Inner4 (partial4 0 (extrinsicVar h i j))
              (partial4 i.succ (partial4 j.succ (h.entry 0 0))) +
            (1 / 4 : ℝ) * l2Inner4 (partial4 i.succ (partial4 j.succ (h.entry 0 0)))
              (partial4 i.succ (partial4 j.succ (h.entry 0 0))) := by
      rw [linearizedRiemann_zero_succ_zero_succ, l2Inner4_sub_sq]
      simp only [l2Inner4_neg_left, l2Inner4_neg_right, l2Inner4_smul_left, l2Inner4_smul_right]
      ring
    simp_rw [step, Finset.sum_add_distrib, ← Finset.mul_sum, l2Inner4_spatial_hessian]
  have h1t :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          l2Inner4 (linearizedRiemann h 0 i.succ j.succ k.succ)
            (linearizedRiemann h 0 i.succ j.succ k.succ)) =
        2 * (∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
            l2Inner4 (partial4 j.succ (extrinsicVar h i k))
              (partial4 j.succ (extrinsicVar h i k))) -
          2 * (∑ j : Fin 3,
            l2Inner4 (∑ i : Fin 3, partial4 i.succ (extrinsicVar h i j))
              (∑ k : Fin 3, partial4 k.succ (extrinsicVar h k j))) := by
    have step (i j k : Fin 3) :
        l2Inner4 (linearizedRiemann h 0 i.succ j.succ k.succ)
            (linearizedRiemann h 0 i.succ j.succ k.succ) =
          l2Inner4 (partial4 k.succ (extrinsicVar h i j)) (partial4 k.succ (extrinsicVar h i j)) +
            l2Inner4 (partial4 j.succ (extrinsicVar h i k))
              (partial4 j.succ (extrinsicVar h i k)) -
            2 * l2Inner4 (partial4 k.succ (extrinsicVar h i j))
              (partial4 j.succ (extrinsicVar h i k)) := by
      rw [linearizedRiemann_zero_succ_succ_succ, l2Inner4_sub_sq]; ring
    simp_rw [step, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_spatial_div_ibp]
    have hre1 :
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            l2Inner4 (partial4 k.succ (extrinsicVar h i j))
              (partial4 k.succ (extrinsicVar h i j))) =
          ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
            l2Inner4 (partial4 j.succ (extrinsicVar h i k))
              (partial4 j.succ (extrinsicVar h i k)) := by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    have hre2 :
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            l2Inner4 (partial4 j.succ (extrinsicVar h i k))
              (partial4 j.succ (extrinsicVar h i k))) =
          ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
            l2Inner4 (partial4 j.succ (extrinsicVar h i k))
              (partial4 j.succ (extrinsicVar h i k)) :=
      Finset.sum_comm
    rw [hre1, hre2]
    ring
  rw [l2Inner4_linearizedRiemann_split, h2t, h1t, l2Inner4_spatialRiemann_sq]
  ring

private lemma l2Inner4_linearizedRicci_threePlusOne (h : MetricPerturbation) :
    (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
        l2Inner4 (linearizedRicci h b d) (linearizedRicci h b d)) =
      l2Inner4 (partial4 0 (extrinsicVarTrace h)) (partial4 0 (extrinsicVarTrace h)) +
        l2Inner4 (partial4 0 (extrinsicVarTrace h)) (laplacianSpace4 (h.entry 0 0)) +
        (1 / 2 : ℝ) * l2Inner4 (laplacianSpace4 (h.entry 0 0)) (laplacianSpace4 (h.entry 0 0)) -
        2 * (∑ j : Fin 3,
          l2Inner4 (∑ i : Fin 3, partial4 i.succ (extrinsicVar h i j))
            (∑ k : Fin 3, partial4 k.succ (extrinsicVar h k j))) +
        4 * (∑ i : Fin 3, ∑ j : Fin 3,
          l2Inner4 (partial4 i.succ (extrinsicVarTrace h))
            (partial4 j.succ (extrinsicVar h i j))) -
        2 * (∑ i : Fin 3,
          l2Inner4 (partial4 i.succ (extrinsicVarTrace h))
            (partial4 i.succ (extrinsicVarTrace h))) +
        (∑ i : Fin 3, ∑ j : Fin 3, l2Inner4 (spatialRicci h i j) (spatialRicci h i j)) +
        (∑ i : Fin 3, ∑ j : Fin 3,
          l2Inner4 (partial4 0 (extrinsicVar h i j)) (partial4 0 (extrinsicVar h i j))) +
        2 * (∑ i : Fin 3, ∑ j : Fin 3,
          l2Inner4 (partial4 0 (extrinsicVar h i j)) (spatialRicci h i j)) +
        (∑ i : Fin 3, ∑ j : Fin 3,
          l2Inner4 (partial4 i.succ (partial4 j.succ (h.entry 0 0))) (spatialRicci h i j)) +
        (∑ i : Fin 3, ∑ j : Fin 3,
          l2Inner4 (partial4 0 (extrinsicVar h i j))
            (partial4 i.succ (partial4 j.succ (h.entry 0 0)))) := by
  have hsplit :
      (∑ b : Fin 4, ∑ d : Fin 4, (minkowskiSign b * minkowskiSign d) *
          l2Inner4 (linearizedRicci h b d) (linearizedRicci h b d)) =
        l2Inner4 (linearizedRicci h 0 0) (linearizedRicci h 0 0) -
          2 * (∑ i : Fin 3, l2Inner4 (linearizedRicci h 0 i.succ) (linearizedRicci h 0 i.succ)) +
          ∑ i : Fin 3, ∑ j : Fin 3,
            l2Inner4 (linearizedRicci h i.succ j.succ) (linearizedRicci h i.succ j.succ) := by
    rw [Fin.sum_univ_succ]; simp_rw [Fin.sum_univ_succ]
    simp only [minkowskiSign_zero, minkowskiSign_succ]
    have hsym (i : Fin 3) :
        l2Inner4 (linearizedRicci h i.succ 0) (linearizedRicci h i.succ 0) =
          l2Inner4 (linearizedRicci h 0 i.succ) (linearizedRicci h 0 i.succ) := by
      rw [linearizedRicci_symm]
    simp_rw [hsym]
    simp only [mul_one, mul_neg, neg_mul, neg_neg, one_mul, Finset.sum_add_distrib]
    ring
  have h00 :
      l2Inner4 (linearizedRicci h 0 0) (linearizedRicci h 0 0) =
        l2Inner4 (partial4 0 (extrinsicVarTrace h)) (partial4 0 (extrinsicVarTrace h)) +
          l2Inner4 (partial4 0 (extrinsicVarTrace h)) (laplacianSpace4 (h.entry 0 0)) +
          (1 / 4 : ℝ) * l2Inner4 (laplacianSpace4 (h.entry 0 0))
            (laplacianSpace4 (h.entry 0 0)) := by
    rw [linearizedRicci_zero_zero, l2Inner4_sub_sq]
    simp only [l2Inner4_neg_left, l2Inner4_neg_right, l2Inner4_smul_left, l2Inner4_smul_right]
    ring
  have h0i :
      (∑ i : Fin 3, l2Inner4 (linearizedRicci h 0 i.succ) (linearizedRicci h 0 i.succ)) =
        (∑ j : Fin 3,
            l2Inner4 (∑ i : Fin 3, partial4 i.succ (extrinsicVar h i j))
              (∑ k : Fin 3, partial4 k.succ (extrinsicVar h k j))) -
          2 * (∑ i : Fin 3, ∑ j : Fin 3,
            l2Inner4 (partial4 i.succ (extrinsicVarTrace h))
              (partial4 j.succ (extrinsicVar h i j))) +
          ∑ i : Fin 3,
            l2Inner4 (partial4 i.succ (extrinsicVarTrace h))
              (partial4 i.succ (extrinsicVarTrace h)) := by
    have step (j : Fin 3) :
        l2Inner4 (linearizedRicci h 0 j.succ) (linearizedRicci h 0 j.succ) =
          l2Inner4 (∑ i : Fin 3, partial4 i.succ (extrinsicVar h i j))
              (∑ k : Fin 3, partial4 k.succ (extrinsicVar h k j)) -
            2 * (∑ i : Fin 3,
              l2Inner4 (partial4 j.succ (extrinsicVarTrace h))
                (partial4 i.succ (extrinsicVar h j i))) +
            l2Inner4 (partial4 j.succ (extrinsicVarTrace h))
              (partial4 j.succ (extrinsicVarTrace h)) := by
      have hcross :
          l2Inner4 (∑ i : Fin 3, partial4 i.succ (extrinsicVar h i j))
              (partial4 j.succ (extrinsicVarTrace h)) =
            ∑ i : Fin 3,
              l2Inner4 (partial4 j.succ (extrinsicVarTrace h))
                (partial4 i.succ (extrinsicVar h j i)) := by
        rw [l2Inner4_comm, l2Inner4_sum_right]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [extrinsicVar_symm]
      rw [linearizedRicci_zero_succ, l2Inner4_sub_sq, hcross]
    simp_rw [step, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hij :
      (∑ i : Fin 3, ∑ j : Fin 3,
          l2Inner4 (linearizedRicci h i.succ j.succ) (linearizedRicci h i.succ j.succ)) =
        (∑ i : Fin 3, ∑ j : Fin 3, l2Inner4 (spatialRicci h i j) (spatialRicci h i j)) +
          (∑ i : Fin 3, ∑ j : Fin 3,
            l2Inner4 (partial4 0 (extrinsicVar h i j)) (partial4 0 (extrinsicVar h i j))) +
          (1 / 4 : ℝ) *
            l2Inner4 (laplacianSpace4 (h.entry 0 0)) (laplacianSpace4 (h.entry 0 0)) +
          2 * (∑ i : Fin 3, ∑ j : Fin 3,
            l2Inner4 (partial4 0 (extrinsicVar h i j)) (spatialRicci h i j)) +
          (∑ i : Fin 3, ∑ j : Fin 3,
            l2Inner4 (partial4 i.succ (partial4 j.succ (h.entry 0 0))) (spatialRicci h i j)) +
          (∑ i : Fin 3, ∑ j : Fin 3,
            l2Inner4 (partial4 0 (extrinsicVar h i j))
              (partial4 i.succ (partial4 j.succ (h.entry 0 0)))) := by
    have step (i j : Fin 3) :
        l2Inner4 (linearizedRicci h i.succ j.succ) (linearizedRicci h i.succ j.succ) =
          l2Inner4 (spatialRicci h i j) (spatialRicci h i j) +
            l2Inner4 (partial4 0 (extrinsicVar h i j)) (partial4 0 (extrinsicVar h i j)) +
            (1 / 4 : ℝ) * l2Inner4 (partial4 i.succ (partial4 j.succ (h.entry 0 0)))
              (partial4 i.succ (partial4 j.succ (h.entry 0 0))) +
            2 * l2Inner4 (partial4 0 (extrinsicVar h i j)) (spatialRicci h i j) +
            l2Inner4 (partial4 i.succ (partial4 j.succ (h.entry 0 0))) (spatialRicci h i j) +
            l2Inner4 (partial4 0 (extrinsicVar h i j))
              (partial4 i.succ (partial4 j.succ (h.entry 0 0))) := by
      rw [linearizedRicci_succ_succ, l2Inner4_add3_sq]
      simp only [l2Inner4_smul_left, l2Inner4_smul_right]
      rw [l2Inner4_comm (spatialRicci h i j) (partial4 0 (extrinsicVar h i j)),
        l2Inner4_comm (spatialRicci h i j) (partial4 i.succ (partial4 j.succ (h.entry 0 0)))]
      ring
    simp_rw [step, Finset.sum_add_distrib, ← Finset.mul_sum, l2Inner4_spatial_hessian]
  rw [hsplit, h00, h0i, hij]; ring

private lemma l2Inner4_linearizedScalar_threePlusOne (h : MetricPerturbation) :
    l2Inner4 (linearizedScalar h) (linearizedScalar h) =
      l2Inner4 (spatialRicciScalar h) (spatialRicciScalar h) +
        4 * l2Inner4 (partial4 0 (extrinsicVarTrace h)) (partial4 0 (extrinsicVarTrace h)) +
        l2Inner4 (laplacianSpace4 (h.entry 0 0)) (laplacianSpace4 (h.entry 0 0)) +
        4 * l2Inner4 (partial4 0 (extrinsicVarTrace h)) (spatialRicciScalar h) +
        2 * l2Inner4 (spatialRicciScalar h) (laplacianSpace4 (h.entry 0 0)) +
        4 * l2Inner4 (partial4 0 (extrinsicVarTrace h)) (laplacianSpace4 (h.entry 0 0)) := by
  rw [linearizedScalar_threePlusOne, l2Inner4_add3_sq]
  simp only [l2Inner4_smul_left, l2Inner4_smul_right]
  rw [l2Inner4_comm (spatialRicciScalar h) (partial4 0 (extrinsicVarTrace h))]
  ring

/-! ### 5. First-Order Lagrangian (`eq05`) and On-Shell Equivalence -/

/-- First-order 3+1 Lagrangian density `ℒ` (`eq05`) with auxiliary symmetric tensor `K_{ij}`
and Lagrange multiplier `λ^{ij}` enforcing `K_{ij} = (1/2)(∂_0 h_{ij} - ∂_i h_{0j} - ∂_j h_{0i})`.
-/
def firstOrderLag4 (h : MetricPerturbation)
    (K lam : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) : 𝓢(Spacetime, ℝ) :=
  (1 / 2 : ℝ) •
      (∑ i : Fin 3, ∑ j : Fin 3, schwartzMul (partial4 0 (K i j)) (partial4 0 (K i j)) +
        ∑ i : Fin 3, ∑ j : Fin 3, schwartzMul (spatialRicci h i j) (spatialRicci h i j) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          schwartzMul (partial4 0 (K i j)) (partial4 i.succ (partial4 j.succ (h.entryUp 0 0))) -
        (2 : ℝ) • ∑ i : Fin 3, ∑ j : Fin 3,
          schwartzMul (partial4 0 (K i j)) (spatialRicci h i j) -
        ∑ i : Fin 3, ∑ j : Fin 3,
          schwartzMul (partial4 i.succ (partial4 j.succ (h.entry 0 0))) (spatialRicci h i j)) -
    (1 / 6 : ℝ) •
      (schwartzMul (partial4 0 (∑ i : Fin 3, K i i)) (partial4 0 (∑ i : Fin 3, K i i)) +
        schwartzMul (spatialRicciScalar h) (spatialRicciScalar h) +
        schwartzMul (partial4 0 (∑ i : Fin 3, K i i)) (laplacianSpace4 (h.entry 0 0)) -
        (2 : ℝ) • schwartzMul (partial4 0 (∑ i : Fin 3, K i i)) (spatialRicciScalar h) -
        schwartzMul (spatialRicciScalar h) (laplacianSpace4 (h.entry 0 0))) +
    (1 / 12 : ℝ) •
      schwartzMul (laplacianSpace4 (h.entry 0 0)) (laplacianSpace4 (h.entry 0 0)) -
    (2 : ℝ) • ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
      schwartzMul (partial4 j.succ (K i k)) (partial4 j.succ (K i k)) +
    (3 : ℝ) • ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      schwartzMul (partial4 i.succ (K i j)) (partial4 k.succ (K k j)) -
    (2 : ℝ) • ∑ i : Fin 3, ∑ j : Fin 3,
      schwartzMul (partial4 i.succ (∑ m : Fin 3, K m m)) (partial4 j.succ (K i j)) +
    ∑ i : Fin 3,
      schwartzMul (partial4 i.succ (∑ m : Fin 3, K m m)) (partial4 i.succ (∑ m : Fin 3, K m m)) -
    ∑ i : Fin 3, ∑ j : Fin 3, schwartzMul (lam i j) (K i j - extrinsicVar h i j)

lemma firstOrderLag4_def (h : MetricPerturbation)
    (K lam : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) :
    firstOrderLag4 h K lam =
      (1 / 2 : ℝ) •
          (∑ i : Fin 3, ∑ j : Fin 3, schwartzMul (partial4 0 (K i j)) (partial4 0 (K i j)) +
            ∑ i : Fin 3, ∑ j : Fin 3, schwartzMul (spatialRicci h i j) (spatialRicci h i j) +
            ∑ i : Fin 3, ∑ j : Fin 3,
              schwartzMul (partial4 0 (K i j))
                (partial4 i.succ (partial4 j.succ (h.entryUp 0 0))) -
            (2 : ℝ) • ∑ i : Fin 3, ∑ j : Fin 3,
              schwartzMul (partial4 0 (K i j)) (spatialRicci h i j) -
            ∑ i : Fin 3, ∑ j : Fin 3,
              schwartzMul (partial4 i.succ (partial4 j.succ (h.entry 0 0))) (spatialRicci h i j)) -
        (1 / 6 : ℝ) •
          (schwartzMul (partial4 0 (∑ i : Fin 3, K i i)) (partial4 0 (∑ i : Fin 3, K i i)) +
            schwartzMul (spatialRicciScalar h) (spatialRicciScalar h) +
            schwartzMul (partial4 0 (∑ i : Fin 3, K i i)) (laplacianSpace4 (h.entry 0 0)) -
            (2 : ℝ) • schwartzMul (partial4 0 (∑ i : Fin 3, K i i)) (spatialRicciScalar h) -
            schwartzMul (spatialRicciScalar h) (laplacianSpace4 (h.entry 0 0))) +
        (1 / 12 : ℝ) •
          schwartzMul (laplacianSpace4 (h.entry 0 0)) (laplacianSpace4 (h.entry 0 0)) -
        (2 : ℝ) • ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
          schwartzMul (partial4 j.succ (K i k)) (partial4 j.succ (K i k)) +
        (3 : ℝ) • ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          schwartzMul (partial4 i.succ (K i j)) (partial4 k.succ (K k j)) -
        (2 : ℝ) • ∑ i : Fin 3, ∑ j : Fin 3,
          schwartzMul (partial4 i.succ (∑ m : Fin 3, K m m)) (partial4 j.succ (K i j)) +
        ∑ i : Fin 3,
          schwartzMul (partial4 i.succ (∑ m : Fin 3, K m m))
            (partial4 i.succ (∑ m : Fin 3, K m m)) -
        ∑ i : Fin 3, ∑ j : Fin 3, schwartzMul (lam i j) (K i j - extrinsicVar h i j) := by
  rfl

/-- First-order 3+1 action `S_{05}[h, K, λ] = ∫ ℒ d⁴x` (`eq05`). -/
def firstOrderAction4 (h : MetricPerturbation)
    (K lam : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) : ℝ :=
  ∫ x : Spacetime, firstOrderLag4 h K lam x

lemma firstOrderAction4_def (h : MetricPerturbation)
    (K lam : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) :
    firstOrderAction4 h K lam = ∫ x : Spacetime, firstOrderLag4 h K lam x := by rfl

private lemma schwartzMul_zero_right (f : 𝓢(Spacetime, ℝ)) : schwartzMul f 0 = 0 := by
  ext x; simp [schwartzMul_apply]

/-- On shell (`K = extrinsicVar h`), the Lagrange multiplier term in `firstOrderLag4` vanishes
identically. -/
theorem firstOrderLag4_onShell_eq (h : MetricPerturbation)
    (lam : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) :
    firstOrderLag4 h (extrinsicVar h) lam =
      (1 / 2 : ℝ) •
          (∑ i : Fin 3, ∑ j : Fin 3,
              schwartzMul (partial4 0 (extrinsicVar h i j)) (partial4 0 (extrinsicVar h i j)) +
            ∑ i : Fin 3, ∑ j : Fin 3, schwartzMul (spatialRicci h i j) (spatialRicci h i j) +
            ∑ i : Fin 3, ∑ j : Fin 3,
              schwartzMul (partial4 0 (extrinsicVar h i j))
                (partial4 i.succ (partial4 j.succ (h.entry 0 0))) -
            (2 : ℝ) • ∑ i : Fin 3, ∑ j : Fin 3,
              schwartzMul (partial4 0 (extrinsicVar h i j)) (spatialRicci h i j) -
            ∑ i : Fin 3, ∑ j : Fin 3,
              schwartzMul (partial4 i.succ (partial4 j.succ (h.entry 0 0))) (spatialRicci h i j)) -
        (1 / 6 : ℝ) •
          (schwartzMul (partial4 0 (extrinsicVarTrace h)) (partial4 0 (extrinsicVarTrace h)) +
            schwartzMul (spatialRicciScalar h) (spatialRicciScalar h) +
            schwartzMul (partial4 0 (extrinsicVarTrace h)) (laplacianSpace4 (h.entry 0 0)) -
            (2 : ℝ) • schwartzMul (partial4 0 (extrinsicVarTrace h)) (spatialRicciScalar h) -
            schwartzMul (spatialRicciScalar h) (laplacianSpace4 (h.entry 0 0))) +
        (1 / 12 : ℝ) •
          schwartzMul (laplacianSpace4 (h.entry 0 0)) (laplacianSpace4 (h.entry 0 0)) -
        (2 : ℝ) • ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
          schwartzMul (partial4 j.succ (extrinsicVar h i k))
            (partial4 j.succ (extrinsicVar h i k)) +
        (3 : ℝ) • ∑ j : Fin 3,
          schwartzMul (∑ i : Fin 3, partial4 i.succ (extrinsicVar h i j))
            (∑ k : Fin 3, partial4 k.succ (extrinsicVar h k j)) -
        (2 : ℝ) • ∑ i : Fin 3, ∑ j : Fin 3,
          schwartzMul (partial4 i.succ (extrinsicVarTrace h))
            (partial4 j.succ (extrinsicVar h i j)) +
        ∑ i : Fin 3,
          schwartzMul (partial4 i.succ (extrinsicVarTrace h))
            (partial4 i.succ (extrinsicVarTrace h)) := by
  rw [firstOrderLag4_def]
  simp only [sub_self, schwartzMul_zero_right, Finset.sum_const_zero, sub_zero,
    MetricPerturbation.entryUp_zero_zero, ← extrinsicVarTrace_def]
  have hmul :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          schwartzMul (partial4 i.succ (extrinsicVar h i j))
            (partial4 k.succ (extrinsicVar h k j))) =
        ∑ j : Fin 3,
          schwartzMul (∑ i : Fin 3, partial4 i.succ (extrinsicVar h i j))
            (∑ k : Fin 3, partial4 k.succ (extrinsicVar h k j)) := by
    ext x
    simp only [sum_apply, schwartzMul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [hmul]

theorem firstOrderLag4_onShell_lam_zero (h : MetricPerturbation)
    (lam : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) :
    firstOrderLag4 h (extrinsicVar h) lam = firstOrderLag4 h (extrinsicVar h) 0 := by
  rw [firstOrderLag4_onShell_eq h lam, firstOrderLag4_onShell_eq h 0]

/-- **First-order action equals `(1 / 4)` of the quadratic curvature action (`eq05` vs `eq01`)**:
`S_{05}[h, K(h), λ] = (1 / 4) S_{Weyl}^{(2)}[h]`. -/
theorem firstOrderAction4_onShell_eq_quarter_linearizedCurvatureAction
    (h : MetricPerturbation) (lam : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) :
    firstOrderAction4 h (extrinsicVar h) lam = (1 / 4 : ℝ) * linearizedCurvatureAction h := by
  rw [firstOrderAction4_def, firstOrderLag4_onShell_eq]
  simp only [integral_schwartz_add, integral_schwartz_sub, integral_schwartz_smul,
    integral_schwartz_sum, integral_schwartzMul]
  rw [linearizedCurvatureAction_def, l2Inner4_linearizedRiemann_threePlusOne,
    l2Inner4_linearizedRicci_threePlusOne, l2Inner4_linearizedScalar_threePlusOne]
  ring

/-- **First-order action equals `(1 / 2)` of the linearized Weyl action (`eq05` vs `eq03`)**:
`S_{05}[h, K(h), λ] = (1 / 2) S_{03}[h]`. -/
theorem firstOrderAction4_onShell_eq_half_linearizedWeylAction
    (h : MetricPerturbation) (lam : Fin 3 → Fin 3 → 𝓢(Spacetime, ℝ)) :
    firstOrderAction4 h (extrinsicVar h) lam = (1 / 2 : ℝ) * linearizedWeylAction h := by
  rw [firstOrderAction4_onShell_eq_quarter_linearizedCurvatureAction,
    linearizedWeylAction_eq_half_linearizedCurvatureAction]
  ring

end

end Papers.arxiv_2302_07997

end
