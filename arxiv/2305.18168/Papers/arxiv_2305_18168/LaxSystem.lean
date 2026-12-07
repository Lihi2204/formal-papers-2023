module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umpon Jairuk, Sikarin Yoo-Kong,
   "One-parameter discrete-time Calogero-Moser system", arXiv:2305.18168 (v2),
   https://arxiv.org/abs/2305.18168v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-parameter discrete-time Calogero–Moser Lax pairs and equations of motion

This module formalizes Sections 1 and 2 of Umpon Jairuk and Sikarin Yoo-Kong,
*One-parameter discrete-time Calogero-Moser system* (`arXiv:2305.18168v2`).

## Main declarations

- `spatialLaxMatrix`, `temporalLaxMatrix`: the deformed spatial Lax matrix
  `L_λ = ∑ i j, (x i - x j + λ)⁻¹ E_{ij}` and temporal Lax matrices
  `M = ∑ i j, (x̃ i - x j)⁻¹ E_{ij}`, `N = ∑ i j, (x̂ i - x j)⁻¹ E_{ij}`.
- `oneParamDiscreteCMEq`, `standardDiscreteCMEq`: the one-parameter discrete-time
  Calogero–Moser equation of motion and its `λ → 0` Nijhoff–Pang rational limit.
- `continuousRationalCMEq`, `continuousRationalRSEq`, `discreteRationalRSEq`: the
  introductory continuous and discrete Calogero–Moser and Ruijsenaars–Schneider equations.
- `lax_compat_iff_separation`, `lax_compat_imp_separationParam`,
  `lax_compat_twoStep_imp_oneParamDiscreteCM`: derivation of the one-parameter discrete-time
  Calogero–Moser system from Lax compatibility `L̃_λ M = M L_λ` (and `L̂_λ N = N L_λ`).
- `temporal_commutativity_iff_separation`, `forwardCornerEq_of_separationParams`,
  `backwardCornerEq_of_separationParams`, `repaired_corner_compat`: compatibility `M̂ N = Ñ M`
  of the two discrete flows and corner equations.
- `tendsto_oneParamDiscreteCM_zero`, `tendsto_continuousRationalRS_zero`,
  `continuousRationalRS_unscaled_limit_free`: the `λ → 0` limits.
- `oneParamDiscreteCM_nonvacuous`, `oneParamDiscreteCM_lax_compat_false`,
  `oneParamDiscreteCM_trace_sq_not_conserved`: non-vacuity on non-rigid trajectories of
  `oneParamDiscreteCMEq`, failure of the converse Lax compatibility `L̃_λ M = M L_λ`, and
  verification of the `main.tex:681` remark that `Tr(L_λ^2)` is not conserved.

## Source correspondence

- `main.tex`, Section 1 (`\label{intro}`, Eqs. 1.1–1.4) and
  Section 2 (`\label{DEM}`, Eqs. `\label{OCM1}`–`\label{OCM43}`).

## Formalization Notes

- Eqs. `\label{OCM27}` (`(2.2f)`) and `\label{OCM37}` (`(2.3f)`) print `-` instead of `+` in
  `(x_i - x_k + λ)⁻¹ + (x_i - x_k - λ)⁻¹`; subtracting `\label{OCM25}` from `\label{OCM26}`
  yields `+` (`ocm27_literal_counterexample`).
- Eq. `\label{OCM42}` prints `p - q` instead of `q - p`, which with `\label{OCM41}` and
  `\label{OCM27}`/`\label{OCM37}` forces `p = q` (`literal_corner_eqs_force_param_eq`), and
  Eq. `\label{OCM43}` prints `-` on the RHS instead of `+` (`ocm42_ocm43_literal_counterexample`).
- Section 2 derives `\label{OCM27}` from `\label{OCM21}` (`L̃_λ M = M L_λ`, `main.tex:513`),
  but the converse fails on non-rigid trajectories (`oneParamDiscreteCM_lax_compat_false`),
  consistent with `main.tex:681` noting `L_λ` is a fake Lax matrix whose traces are not
  conserved (`oneParamDiscreteCM_trace_sq_not_conserved`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_18168

section Definitions

variable {K : Type*} [Field K]

/-- Spatial Lax matrix `L_λ` of the one-parameter discrete-time Calogero–Moser system,
with `(i, j)` entry `(x i - x j + lam)⁻¹` (Eq. `\label{OCM111}`). -/
def spatialLaxMatrix (N : ℕ) (lam : K) (x : Fin N → K) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j ↦ (x i - x j + lam)⁻¹

theorem spatialLaxMatrix_def (N : ℕ) (lam : K) (x : Fin N → K) :
    spatialLaxMatrix N lam x = Matrix.of fun i j ↦ (x i - x j + lam)⁻¹ := by
  rfl

@[simp]
theorem spatialLaxMatrix_apply (N : ℕ) (lam : K) (x : Fin N → K) (i j : Fin N) :
    spatialLaxMatrix N lam x i j = (x i - x j + lam)⁻¹ := by
  rfl

/-- Temporal Lax matrix `M` (or `N`) of the one-parameter discrete-time Calogero–Moser system,
with `(i, j)` entry `(xt i - x j)⁻¹` (Eqs. `\label{OCM121}`). -/
def temporalLaxMatrix (N : ℕ) (x xt : Fin N → K) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j ↦ (xt i - x j)⁻¹

theorem temporalLaxMatrix_def (N : ℕ) (x xt : Fin N → K) :
    temporalLaxMatrix N x xt = Matrix.of fun i j ↦ (xt i - x j)⁻¹ := by
  rfl

@[simp]
theorem temporalLaxMatrix_apply (N : ℕ) (x xt : Fin N → K) (i j : Fin N) :
    temporalLaxMatrix N x xt i j = (xt i - x j)⁻¹ := by
  rfl

/-- One-parameter discrete-time Calogero–Moser equation of motion for current positions `x`,
forward shift `xt`, and backward shift `xut` (repaired Eqs. `\label{OCM27}`). -/
def oneParamDiscreteCMEq (N : ℕ) (lam : K) (x xt xut : Fin N → K) : Prop :=
  ∀ i : Fin N,
    ∑ k : Fin N, ((x i - xt k)⁻¹ + (x i - xut k)⁻¹) -
      ∑ k : Fin N, ((x i - x k + lam)⁻¹ + (x i - x k - lam)⁻¹) = 0

theorem oneParamDiscreteCMEq_def (N : ℕ) (lam : K) (x xt xut : Fin N → K) :
    oneParamDiscreteCMEq N lam x xt xut ↔
      ∀ i : Fin N,
        ∑ k : Fin N, ((x i - xt k)⁻¹ + (x i - xut k)⁻¹) -
          ∑ k : Fin N, ((x i - x k + lam)⁻¹ + (x i - x k - lam)⁻¹) = 0 := Iff.rfl

@[simp]
theorem oneParamDiscreteCMEq_iff (N : ℕ) (lam : K) (x xt xut : Fin N → K) :
    oneParamDiscreteCMEq N lam x xt xut ↔
      ∀ i : Fin N,
        ∑ k : Fin N, ((x i - xt k)⁻¹ + (x i - xut k)⁻¹) -
          ∑ k : Fin N, ((x i - x k + lam)⁻¹ + (x i - x k - lam)⁻¹) = 0 := Iff.rfl

/-- Standard discrete-time rational Calogero–Moser equation of motion of Nijhoff–Pang
(Eq. 1.3 and Eqs. `\label{OCM28}`). -/
def standardDiscreteCMEq (N : ℕ) (x xt xut : Fin N → K) : Prop :=
  ∀ i : Fin N,
    ∑ k : Fin N, ((x i - xt k)⁻¹ + (x i - xut k)⁻¹) -
      ∑ k ∈ Finset.univ.erase i, (2 * (x i - x k)⁻¹) = 0

theorem standardDiscreteCMEq_def (N : ℕ) (x xt xut : Fin N → K) :
    standardDiscreteCMEq N x xt xut ↔
      ∀ i : Fin N,
        ∑ k : Fin N, ((x i - xt k)⁻¹ + (x i - xut k)⁻¹) -
          ∑ k ∈ Finset.univ.erase i, (2 * (x i - x k)⁻¹) = 0 := Iff.rfl

@[simp]
theorem standardDiscreteCMEq_iff (N : ℕ) (x xt xut : Fin N → K) :
    standardDiscreteCMEq N x xt xut ↔
      ∀ i : Fin N,
        ∑ k : Fin N, ((x i - xt k)⁻¹ + (x i - xut k)⁻¹) -
          ∑ k ∈ Finset.univ.erase i, (2 * (x i - x k)⁻¹) = 0 := Iff.rfl

/-- Continuous-time rational Calogero–Moser equation of motion (Eq. 1.1). -/
def continuousRationalCMEq (N : ℕ) (x ddx : Fin N → K) : Prop :=
  ∀ i : Fin N, ddx i = ∑ j ∈ Finset.univ.erase i, ((x i - x j) ^ 3)⁻¹

theorem continuousRationalCMEq_def (N : ℕ) (x ddx : Fin N → K) :
    continuousRationalCMEq N x ddx ↔
      ∀ i : Fin N, ddx i = ∑ j ∈ Finset.univ.erase i, ((x i - x j) ^ 3)⁻¹ := Iff.rfl

@[simp]
theorem continuousRationalCMEq_iff (N : ℕ) (x ddx : Fin N → K) :
    continuousRationalCMEq N x ddx ↔
      ∀ i : Fin N, ddx i = ∑ j ∈ Finset.univ.erase i, ((x i - x j) ^ 3)⁻¹ := Iff.rfl

/-- Continuous-time rational Ruijsenaars–Schneider equation of motion (Eq. 1.2). -/
def continuousRationalRSEq (N : ℕ) (lam : K) (x dx ddx : Fin N → K) : Prop :=
  ∀ i : Fin N,
    ddx i + ∑ j ∈ Finset.univ.erase i,
      dx i * dx j * ((x i - x j + lam)⁻¹ + (x i - x j - lam)⁻¹ - 2 * (x i - x j)⁻¹) = 0

theorem continuousRationalRSEq_def (N : ℕ) (lam : K) (x dx ddx : Fin N → K) :
    continuousRationalRSEq N lam x dx ddx ↔
      ∀ i : Fin N,
        ddx i + ∑ j ∈ Finset.univ.erase i,
          dx i * dx j * ((x i - x j + lam)⁻¹ + (x i - x j - lam)⁻¹ - 2 * (x i - x j)⁻¹) = 0 :=
  Iff.rfl

@[simp]
theorem continuousRationalRSEq_iff (N : ℕ) (lam : K) (x dx ddx : Fin N → K) :
    continuousRationalRSEq N lam x dx ddx ↔
      ∀ i : Fin N,
        ddx i + ∑ j ∈ Finset.univ.erase i,
          dx i * dx j * ((x i - x j + lam)⁻¹ + (x i - x j - lam)⁻¹ - 2 * (x i - x j)⁻¹) = 0 :=
  Iff.rfl

/-- Discrete-time rational Ruijsenaars–Schneider equation of motion of
Nijhoff–Ragnisco–Kuznetsov (Eq. 1.4). -/
def discreteRationalRSEq (N : ℕ) (lam : K) (x xt xut : Fin N → K) : Prop :=
  ∀ i : Fin N,
    ∏ j ∈ Finset.univ.erase i, ((x i - x j + lam) / (x i - x j - lam)) =
      ∏ j : Fin N, (((x j - xt j) * (x i - xut j + lam)) / ((x j - xut j) * (x i - xt j + lam)))

theorem discreteRationalRSEq_def (N : ℕ) (lam : K) (x xt xut : Fin N → K) :
    discreteRationalRSEq N lam x xt xut ↔
      ∀ i : Fin N,
        ∏ j ∈ Finset.univ.erase i, ((x i - x j + lam) / (x i - x j - lam)) =
          ∏ j : Fin N,
            (((x j - xt j) * (x i - xut j + lam)) / ((x j - xut j) * (x i - xt j + lam))) :=
  Iff.rfl

@[simp]
theorem discreteRationalRSEq_iff (N : ℕ) (lam : K) (x xt xut : Fin N → K) :
    discreteRationalRSEq N lam x xt xut ↔
      ∀ i : Fin N,
        ∏ j ∈ Finset.univ.erase i, ((x i - x j + lam) / (x i - x j - lam)) =
          ∏ j : Fin N,
            (((x j - xt j) * (x i - xut j + lam)) / ((x j - xut j) * (x i - xt j + lam))) :=
  Iff.rfl

/-- Forward separation parameter `p` associated to a discrete step `x ↦ xt`
(Eq. `\label{OCM26}` / `\label{OCM36}`). -/
def forwardSeparationParam (N : ℕ) (lam : K) (x xt : Fin N → K) (l : Fin N) : K :=
  ∑ k : Fin N, ((x l - xt k)⁻¹ - (x l - x k - lam)⁻¹)

theorem forwardSeparationParam_def (N : ℕ) (lam : K) (x xt : Fin N → K) (l : Fin N) :
    forwardSeparationParam N lam x xt l =
      ∑ k : Fin N, ((x l - xt k)⁻¹ - (x l - x k - lam)⁻¹) := by
  rfl

/-- Backward separation parameter `p` associated to a discrete step `xut ↦ x`
(Eq. `\label{OCM25}` / `\label{OCM35}`). -/
def backwardSeparationParam (N : ℕ) (lam : K) (xut x : Fin N → K) (i : Fin N) : K :=
  ∑ k : Fin N, ((x i - x k + lam)⁻¹ - (x i - xut k)⁻¹)

theorem backwardSeparationParam_def (N : ℕ) (lam : K) (xut x : Fin N → K) (i : Fin N) :
    backwardSeparationParam N lam xut x i =
      ∑ k : Fin N, ((x i - x k + lam)⁻¹ - (x i - xut k)⁻¹) := by
  rfl

end Definitions

section LaxAlgebra

variable {K : Type*} [Field K]

private lemma partial_fraction_mul_inv {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    a⁻¹ * b⁻¹ = (a + b)⁻¹ * (a⁻¹ + b⁻¹) := by
  field_simp [ha, hb, hab]
  ring

/-- The trace of `spatialLaxMatrix N lam x` is always `(N : K) * lam⁻¹`, independent of `x`. -/
theorem trace_spatialLaxMatrix (N : ℕ) (lam : K) (x : Fin N → K) :
    (spatialLaxMatrix N lam x).trace = (N : K) * lam⁻¹ := by
  simp only [Matrix.trace, Matrix.diag, spatialLaxMatrix_apply, sub_self, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The `k = i` diagonal summand in `oneParamDiscreteCMEq` vanishes identically (for any
`lam : K`), so the `λ`-interaction sum reduces to off-diagonal pairs `k ≠ i`. -/
theorem oneParamDiscreteCMEq_iff_offDiag {N : ℕ} {lam : K}
    (x xt xut : Fin N → K) :
    oneParamDiscreteCMEq N lam x xt xut ↔
      ∀ i : Fin N,
        ∑ k : Fin N, ((x i - xt k)⁻¹ + (x i - xut k)⁻¹) -
          ∑ k ∈ Finset.univ.erase i, ((x i - x k + lam)⁻¹ + (x i - x k - lam)⁻¹) = 0 := by
  refine forall_congr' fun i ↦ ?_
  have hdiag : (x i - x i + lam)⁻¹ + (x i - x i - lam)⁻¹ = 0 := by
    have h1 : x i - x i + lam = lam := by ring
    have h2 : x i - x i - lam = -lam := by ring
    rw [h1, h2, inv_neg, add_neg_cancel]
  rw [← Finset.add_sum_erase Finset.univ
    (fun k ↦ (x i - x k + lam)⁻¹ + (x i - x k - lam)⁻¹) (Finset.mem_univ i),
    hdiag, zero_add]

/-- Partial-fraction expansion of the `(i, l)` matrix product entry `(L̃_λ * M) i l`
(LHS of Eqs. `\label{OCM22}`). -/
theorem mul_spatial_temporal_apply {N : ℕ} {lam : K} {x xt : Fin N → K}
    (h1 : ∀ i k : Fin N, xt i - xt k + lam ≠ 0)
    (h2 : ∀ k l : Fin N, xt k - x l ≠ 0)
    (h3 : ∀ i l : Fin N, xt i - x l + lam ≠ 0)
    (i l : Fin N) :
    (spatialLaxMatrix N lam xt * temporalLaxMatrix N x xt) i l =
      (xt i - x l + lam)⁻¹ *
        ∑ k : Fin N, ((xt i - xt k + lam)⁻¹ + (xt k - x l)⁻¹) := by
  simp only [Matrix.mul_apply, spatialLaxMatrix_apply, temporalLaxMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum : (xt i - xt k + lam) + (xt k - x l) = xt i - x l + lam := by ring
  have hpf := partial_fraction_mul_inv (h1 i k) (h2 k l) (hsum ▸ h3 i l)
  rwa [hsum] at hpf

/-- Partial-fraction expansion of the `(i, l)` matrix product entry `(M * L_λ) i l`
(RHS of Eqs. `\label{OCM22}`). -/
theorem mul_temporal_spatial_apply {N : ℕ} {lam : K} {x xt : Fin N → K}
    (h2 : ∀ i k : Fin N, xt i - x k ≠ 0)
    (h4 : ∀ k l : Fin N, x k - x l + lam ≠ 0)
    (h3 : ∀ i l : Fin N, xt i - x l + lam ≠ 0)
    (i l : Fin N) :
    (temporalLaxMatrix N x xt * spatialLaxMatrix N lam x) i l =
      (xt i - x l + lam)⁻¹ *
        ∑ k : Fin N, ((xt i - x k)⁻¹ + (x k - x l + lam)⁻¹) := by
  simp only [Matrix.mul_apply, temporalLaxMatrix_apply, spatialLaxMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum : (xt i - x k) + (x k - x l + lam) = xt i - x l + lam := by ring
  have hpf := partial_fraction_mul_inv (h2 i k) (h4 k l) (hsum ▸ h3 i l)
  rwa [hsum] at hpf

/-- Lax compatibility `L̃_λ * M = M * L_λ` is equivalent to the separated rational identity
(Eqs. `\label{OCM23}`) under non-collision of particle coordinates. -/
theorem lax_compat_iff_separation {N : ℕ} {lam : K} {x xt : Fin N → K}
    (h1 : ∀ i k : Fin N, xt i - xt k + lam ≠ 0)
    (h2 : ∀ i k : Fin N, xt i - x k ≠ 0)
    (h3 : ∀ i l : Fin N, xt i - x l + lam ≠ 0)
    (h4 : ∀ k l : Fin N, x k - x l + lam ≠ 0) :
    spatialLaxMatrix N lam xt * temporalLaxMatrix N x xt =
        temporalLaxMatrix N x xt * spatialLaxMatrix N lam x ↔
      ∀ i l : Fin N,
        ∑ k : Fin N, ((xt i - xt k + lam)⁻¹ - (xt i - x k)⁻¹) =
          ∑ k : Fin N, ((x k - x l + lam)⁻¹ - (xt k - x l)⁻¹) := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i l ↦ ?_
  rw [mul_spatial_temporal_apply h1 h2 h3 i l, mul_temporal_spatial_apply h2 h4 h3 i l]
  have hc : (xt i - x l + lam)⁻¹ ≠ 0 := inv_ne_zero (h3 i l)
  rw [mul_right_inj' hc]
  constructor <;> intro h
  · rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h ⊢
    convert h using 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h ⊢
    convert h using 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Separation of variables on `L̃_λ * M = M * L_λ` produces a particle-index-independent
constant `p` satisfying both Eqs. `\label{OCM24}` and `\label{OCM26}` (or `\label{OCM34}`
and `\label{OCM36}`). -/
theorem lax_compat_imp_separationParam {N : ℕ} [NeZero N] {lam : K} {x xt : Fin N → K}
    (h1 : ∀ i k : Fin N, xt i - xt k + lam ≠ 0)
    (h2 : ∀ i k : Fin N, xt i - x k ≠ 0)
    (h3 : ∀ i l : Fin N, xt i - x l + lam ≠ 0)
    (h4 : ∀ k l : Fin N, x k - x l + lam ≠ 0)
    (hlax : spatialLaxMatrix N lam xt * temporalLaxMatrix N x xt =
      temporalLaxMatrix N x xt * spatialLaxMatrix N lam x) :
    ∃ p : K,
      (∀ i : Fin N, backwardSeparationParam N lam x xt i = p) ∧
      (∀ l : Fin N, forwardSeparationParam N lam x xt l = p) := by
  have hsep := (lax_compat_iff_separation h1 h2 h3 h4).mp hlax
  refine ⟨forwardSeparationParam N lam x xt 0, fun i ↦ ?_, fun l ↦ ?_⟩
  · rw [backwardSeparationParam_def, forwardSeparationParam_def, hsep i 0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ha : x 0 - xt k = -(xt k - x 0) := by ring
    have hb : x 0 - x k - lam = -(x k - x 0 + lam) := by ring
    rw [ha, hb, inv_neg, inv_neg]
    ring
  · have h0 := hsep 0 l
    have h00 := hsep 0 0
    rw [forwardSeparationParam_def, forwardSeparationParam_def]
    have hrew : ∀ j : Fin N,
        ∑ k : Fin N, ((x j - xt k)⁻¹ - (x j - x k - lam)⁻¹) =
          ∑ k : Fin N, ((x k - x j + lam)⁻¹ - (xt k - x j)⁻¹) := by
      intro j
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have ha : x j - xt k = -(xt k - x j) := by ring
      have hb : x j - x k - lam = -(x k - x j + lam) := by ring
      rw [ha, hb, inv_neg, inv_neg]
      ring
    rw [hrew l, hrew 0, ← h0, ← h00]

/-- Combining the backward step equation `\label{OCM25}` and forward step equation
`\label{OCM26}` with equal separation parameter `p` yields the one-parameter discrete-time
Calogero–Moser equation of motion (repaired Eqs. `\label{OCM27}`). -/
theorem lax_compat_twoStep_imp_oneParamDiscreteCM {N : ℕ} {lam : K}
    {xut x xt : Fin N → K} {p : K}
    (hback : ∀ i : Fin N, backwardSeparationParam N lam xut x i = p)
    (hfwd : ∀ i : Fin N, forwardSeparationParam N lam x xt i = p) :
    oneParamDiscreteCMEq N lam x xt xut := by
  rw [oneParamDiscreteCMEq_iff]
  intro i
  have h1 := hback i
  have h2 := hfwd i
  rw [backwardSeparationParam_def] at h1
  rw [forwardSeparationParam_def] at h2
  have hdiff : ∑ k : Fin N, ((x i - xt k)⁻¹ - (x i - x k - lam)⁻¹) -
      ∑ k : Fin N, ((x i - x k + lam)⁻¹ - (x i - xut k)⁻¹) = 0 := by
    rw [h1, h2, sub_self]
  rw [← Finset.sum_sub_distrib] at hdiff ⊢
  convert hdiff using 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact double-sum difference between backward and forward separation parameters across a
single step `x ↦ xt`. -/
theorem sum_backwardSeparationParam_sub_forwardSeparationParam {N : ℕ} (lam : K)
    (x xt : Fin N → K) :
    ∑ i : Fin N, backwardSeparationParam N lam x xt i -
      ∑ l : Fin N, forwardSeparationParam N lam x xt l =
      ∑ i : Fin N, ∑ k : Fin N, (xt i - xt k + lam)⁻¹ -
        ∑ i : Fin N, ∑ k : Fin N, (x i - x k + lam)⁻¹ := by
  simp only [backwardSeparationParam_def, forwardSeparationParam_def, Finset.sum_sub_distrib]
  have hswap : ∑ l : Fin N, ∑ k : Fin N, (x l - x k - lam)⁻¹ =
      -∑ l : Fin N, ∑ k : Fin N, (x l - x k + lam)⁻¹ := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hneg : x l - x k - lam = -(x k - x l + lam) := by ring
    rw [hneg, inv_neg]
  have hswap2 : ∑ l : Fin N, ∑ k : Fin N, (x l - xt k)⁻¹ =
      -∑ i : Fin N, ∑ k : Fin N, (xt i - x k)⁻¹ := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hneg : x l - xt k = -(xt k - x l) := by ring
    rw [hneg, inv_neg]
  rw [hswap, hswap2]
  ring

/-- The rigid translation `xt i = x i + lam` always satisfies the spatial–temporal Lax
compatibility `L̃_λ * M = M * L_λ` when all denominators are nonzero (with `p = 0`). -/
theorem rigidShift_lax_compat_of_nonvanishing {N : ℕ} {lam : K} {x : Fin N → K}
    (h1 : ∀ i k : Fin N, (x i + lam) - (x k + lam) + lam ≠ 0)
    (h2 : ∀ i k : Fin N, (x i + lam) - x k ≠ 0)
    (h3 : ∀ i l : Fin N, (x i + lam) - x l + lam ≠ 0)
    (h4 : ∀ k l : Fin N, x k - x l + lam ≠ 0) :
    spatialLaxMatrix N lam (fun i ↦ x i + lam) *
        temporalLaxMatrix N x (fun i ↦ x i + lam) =
      temporalLaxMatrix N x (fun i ↦ x i + lam) * spatialLaxMatrix N lam x := by
  rw [lax_compat_iff_separation h1 h2 h3 h4]
  intro i l
  have hlhs : ∑ k : Fin N,
      (((x i + lam) - (x k + lam) + lam)⁻¹ - ((x i + lam) - x k)⁻¹) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hsub : (x i + lam) - (x k + lam) + lam = (x i + lam) - x k := by ring
    rw [hsub, sub_self]
  have hrhs : ∑ k : Fin N,
      ((x k - x l + lam)⁻¹ - ((x k + lam) - x l)⁻¹) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hsub : (x k + lam) - x l = x k - x l + lam := by ring
    rw [hsub, sub_self]
  rw [hlhs, hrhs]

/-- Commutativity `M̂ * N = Ñ * M` of the two temporal Lax matrices on a commuting lattice
`xth = xht` is equivalent to the separated rational identity (Eq. `\label{OCM4}`). -/
theorem temporal_commutativity_iff_separation {N : ℕ} {x xt xh xth : Fin N → K}
    (h1 : ∀ i k : Fin N, xth i - xh k ≠ 0)
    (h2 : ∀ k l : Fin N, xh k - x l ≠ 0)
    (h3 : ∀ i k : Fin N, xth i - xt k ≠ 0)
    (h4 : ∀ k l : Fin N, xt k - x l ≠ 0)
    (h5 : ∀ i l : Fin N, xth i - x l ≠ 0) :
    temporalLaxMatrix N xh xth * temporalLaxMatrix N x xh =
        temporalLaxMatrix N xt xth * temporalLaxMatrix N x xt ↔
      ∀ i l : Fin N,
        ∑ k : Fin N, ((xth i - xh k)⁻¹ - (xth i - xt k)⁻¹) =
          ∑ k : Fin N, ((x l - xh k)⁻¹ - (x l - xt k)⁻¹) := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i l ↦ ?_
  have hlhs : (temporalLaxMatrix N xh xth * temporalLaxMatrix N x xh) i l =
      (xth i - x l)⁻¹ * ∑ k : Fin N, ((xth i - xh k)⁻¹ + (xh k - x l)⁻¹) := by
    simp only [Matrix.mul_apply, temporalLaxMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum : (xth i - xh k) + (xh k - x l) = xth i - x l := by ring
    have hpf := partial_fraction_mul_inv (h1 i k) (h2 k l) (hsum ▸ h5 i l)
    rwa [hsum] at hpf
  have hrhs : (temporalLaxMatrix N xt xth * temporalLaxMatrix N x xt) i l =
      (xth i - x l)⁻¹ * ∑ k : Fin N, ((xth i - xt k)⁻¹ + (xt k - x l)⁻¹) := by
    simp only [Matrix.mul_apply, temporalLaxMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum : (xth i - xt k) + (xt k - x l) = xth i - x l := by ring
    have hpf := partial_fraction_mul_inv (h3 i k) (h4 k l) (hsum ▸ h5 i l)
    rwa [hsum] at hpf
  rw [hlhs, hrhs]
  have hc : (xth i - x l)⁻¹ ≠ 0 := inv_ne_zero (h5 i l)
  rw [mul_right_inj' hc]
  constructor <;> intro h
  · rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h ⊢
    convert h using 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ha : x l - xh k = -(xh k - x l) := by ring
    have hb : x l - xt k = -(xt k - x l) := by ring
    rw [ha, hb, inv_neg, inv_neg]
    ring
  · rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h ⊢
    convert h using 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ha : x l - xh k = -(xh k - x l) := by ring
    have hb : x l - xt k = -(xt k - x l) := by ring
    rw [ha, hb, inv_neg, inv_neg]
    ring

/-- Forward corner equation `\label{OCM41}` derived by subtracting `\label{OCM36}` from
`\label{OCM26}`. -/
theorem forwardCornerEq_of_separationParams {N : ℕ} {lam : K} {x xt xh : Fin N → K} {p q : K}
    (hfwd_n : ∀ i : Fin N, forwardSeparationParam N lam x xt i = p)
    (hfwd_m : ∀ i : Fin N, forwardSeparationParam N lam x xh i = q) :
    ∀ i : Fin N, ∑ k : Fin N, ((x i - xt k)⁻¹ - (x i - xh k)⁻¹) = p - q := by
  intro i
  have hn := hfwd_n i
  have hm := hfwd_m i
  rw [forwardSeparationParam_def] at hn hm
  have hdiff : ∑ k : Fin N, ((x i - xt k)⁻¹ - (x i - x k - lam)⁻¹) -
      ∑ k : Fin N, ((x i - xh k)⁻¹ - (x i - x k - lam)⁻¹) = p - q := by
    rw [hn, hm]
  rw [← Finset.sum_sub_distrib] at hdiff
  convert hdiff using 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Repaired backward corner equation (correcting the sign of `\label{OCM42}` from `p - q`
to `q - p`), derived by subtracting `\label{OCM35}` from `\label{OCM25}`. -/
theorem backwardCornerEq_of_separationParams {N : ℕ} {lam : K} {x xut xuh : Fin N → K}
    {p q : K}
    (hbwd_n : ∀ i : Fin N, backwardSeparationParam N lam xut x i = p)
    (hbwd_m : ∀ i : Fin N, backwardSeparationParam N lam xuh x i = q) :
    ∀ i : Fin N, ∑ k : Fin N, ((x i - xut k)⁻¹ - (x i - xuh k)⁻¹) = q - p := by
  intro i
  have hn := hbwd_n i
  have hm := hbwd_m i
  rw [backwardSeparationParam_def] at hn hm
  have hdiff : ∑ k : Fin N, ((x i - x k + lam)⁻¹ - (x i - xuh k)⁻¹) -
      ∑ k : Fin N, ((x i - x k + lam)⁻¹ - (x i - xut k)⁻¹) = q - p := by
    rw [hm, hn]
  rw [← Finset.sum_sub_distrib] at hdiff
  convert hdiff using 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Combining `\label{OCM41}` (`= p - q`) and the repaired backward corner equation
(`= q - p`) yields the repaired compatibility constraint `\label{OCM43}` (`+` on both sides). -/
theorem repaired_corner_compat {N : ℕ} {x xt xut xh xuh : Fin N → K} {p q : K}
    (hcorner_fwd : ∀ i : Fin N, ∑ k : Fin N, ((x i - xt k)⁻¹ - (x i - xh k)⁻¹) = p - q)
    (hcorner_bwd : ∀ i : Fin N, ∑ k : Fin N, ((x i - xut k)⁻¹ - (x i - xuh k)⁻¹) = q - p) :
    ∀ i : Fin N,
      ∑ k : Fin N, ((x i - xt k)⁻¹ + (x i - xut k)⁻¹) =
        ∑ k : Fin N, ((x i - xh k)⁻¹ + (x i - xuh k)⁻¹) := by
  intro i
  have hadd : ∑ k : Fin N, ((x i - xt k)⁻¹ - (x i - xh k)⁻¹) +
      ∑ k : Fin N, ((x i - xut k)⁻¹ - (x i - xuh k)⁻¹) = 0 := by
    rw [hcorner_fwd i, hcorner_bwd i]
    ring
  rw [← Finset.sum_add_distrib] at hadd
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  convert hadd using 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- The same repaired `\label{OCM43}` compatibility relation follows directly from the
`n`- and `m`-direction discrete equations of motion. -/
theorem oneParamDiscreteCMEq_compat {N : ℕ} {lam : K} {x xt xut xh xuh : Fin N → K}
    (heom_n : oneParamDiscreteCMEq N lam x xt xut)
    (heom_m : oneParamDiscreteCMEq N lam x xh xuh) :
    ∀ i : Fin N,
      ∑ k : Fin N, ((x i - xt k)⁻¹ + (x i - xut k)⁻¹) =
        ∑ k : Fin N, ((x i - xh k)⁻¹ + (x i - xuh k)⁻¹) := by
  intro i
  have hn := heom_n i
  have hm := heom_m i
  rw [← sub_eq_zero]
  have hdiff := congrArg₂ (· - ·) hn hm
  simp only [sub_self] at hdiff
  convert hdiff using 1
  ring

/-- Taking `\label{OCM41}` (`= p - q`) together with the literal printed `\label{OCM42}`
(`= p - q`) and the two equations of motion forces `p = q` whenever `N ≠ 0` in `K` and
`2 ≠ 0` in `K`. -/
theorem literal_corner_eqs_force_param_eq {N : ℕ} {lam : K}
    {x xt xut xh xuh : Fin N → K} {p q : K}
    (hN : (N : K) ≠ 0) (h2 : (2 : K) ≠ 0)
    (hcorner_fwd : ∀ i : Fin N, ∑ k : Fin N, ((x i - xt k)⁻¹ - (x i - xh k)⁻¹) = p - q)
    (hcorner_bwd_lit : ∀ i : Fin N, ∑ k : Fin N, ((x i - xut k)⁻¹ - (x i - xuh k)⁻¹) = p - q)
    (heom_n : oneParamDiscreteCMEq N lam x xt xut)
    (heom_m : oneParamDiscreteCMEq N lam x xh xuh) :
    p = q := by
  have hcompat := oneParamDiscreteCMEq_compat heom_n heom_m
  have hzero : ∀ i : Fin N,
      ∑ k : Fin N, ((x i - xt k)⁻¹ - (x i - xh k)⁻¹) +
        ∑ k : Fin N, ((x i - xut k)⁻¹ - (x i - xuh k)⁻¹) = 0 := by
    intro i
    have hi := sub_eq_zero.mpr (hcompat i)
    rw [← Finset.sum_add_distrib]
    rw [← Finset.sum_sub_distrib] at hi
    convert hi using 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum : ∑ i : Fin N, ((p - q) + (p - q)) = 0 := by
    rw [← Finset.sum_eq_zero (fun i _ ↦ hzero i)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcorner_fwd i, hcorner_bwd_lit i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmul : (N : K) * (2 * (p - q)) = 0 := by convert hsum using 1; ring
  have hpq2 : 2 * (p - q) = 0 := (mul_eq_zero.mp hmul).resolve_left hN
  exact sub_eq_zero.mp ((mul_eq_zero.mp hpq2).resolve_left h2)

end LaxAlgebra

section Limits

open Filter Topology

/-- Algebraic identity for the Ruijsenaars–Schneider interaction kernel in Eq. 1.2:
`(u + λ)⁻¹ + (u - λ)⁻¹ - 2 * u⁻¹ = 2 * λ ^ 2 / (u * (u ^ 2 - λ ^ 2))`. -/
theorem rs_interaction_kernel_eq {K : Type*} [Field K] {u lam : K}
    (hu : u ≠ 0) (hp : u + lam ≠ 0) (hm : u - lam ≠ 0) :
    (u + lam)⁻¹ + (u - lam)⁻¹ - 2 * u⁻¹ = 2 * lam ^ 2 / (u * (u ^ 2 - lam ^ 2)) := by
  have hsq : u ^ 2 - lam ^ 2 ≠ 0 := by
    have hfac : u ^ 2 - lam ^ 2 = (u + lam) * (u - lam) := by ring
    rw [hfac]
    exact mul_ne_zero hp hm
  field_simp [hu, hp, hm, hsq]
  ring

/-- As `λ → 0` (`λ ≠ 0`), the one-parameter discrete-time Calogero–Moser equation
`oneParamDiscreteCMEq` converges to the standard Nijhoff–Pang discrete-time Calogero–Moser
equation `standardDiscreteCMEq` (Eqs. `\label{OCM28}`). -/
theorem tendsto_oneParamDiscreteCM_zero {N : ℕ} {x xt xut : Fin N → ℝ}
    (hx : ∀ i k : Fin N, k ≠ i → x i - x k ≠ 0) (i : Fin N) :
    Tendsto
      (fun lam : ℝ ↦
        ∑ k : Fin N, ((x i - xt k)⁻¹ + (x i - xut k)⁻¹) -
          ∑ k : Fin N, ((x i - x k + lam)⁻¹ + (x i - x k - lam)⁻¹))
      (𝓝[≠] 0)
      (𝓝 (∑ k : Fin N, ((x i - xt k)⁻¹ + (x i - xut k)⁻¹) -
        ∑ k ∈ Finset.univ.erase i, (2 * (x i - x k)⁻¹))) := by
  have hev : (fun lam : ℝ ↦
      ∑ k : Fin N, ((x i - xt k)⁻¹ + (x i - xut k)⁻¹) -
        ∑ k : Fin N, ((x i - x k + lam)⁻¹ + (x i - x k - lam)⁻¹)) =ᶠ[𝓝[≠] 0]
      (fun lam : ℝ ↦
        ∑ k : Fin N, ((x i - xt k)⁻¹ + (x i - xut k)⁻¹) -
          ∑ k ∈ Finset.univ.erase i, ((x i - x k + lam)⁻¹ + (x i - x k - lam)⁻¹)) := by
    filter_upwards [self_mem_nhdsWithin] with lam (_hlam : lam ≠ 0)
    have hdiag : (x i - x i + lam)⁻¹ + (x i - x i - lam)⁻¹ = 0 := by
      have h1 : x i - x i + lam = lam := by ring
      have h2 : x i - x i - lam = -lam := by ring
      rw [h1, h2, inv_neg, add_neg_cancel]
    rw [← Finset.add_sum_erase Finset.univ
      (fun k ↦ (x i - x k + lam)⁻¹ + (x i - x k - lam)⁻¹) (Finset.mem_univ i),
      hdiag, zero_add]
  refine Tendsto.congr' hev.symm ?_
  refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun k hk ↦ ?_)
  have hne : x i - x k ≠ 0 := hx i k (Finset.ne_of_mem_erase hk)
  have h1 : Tendsto (fun lam : ℝ ↦ (x i - x k + lam)⁻¹) (𝓝[≠] 0) (𝓝 (x i - x k)⁻¹) := by
    have hlim : Tendsto (fun lam : ℝ ↦ x i - x k + lam) (𝓝[≠] 0) (𝓝 (x i - x k + 0)) :=
      tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    rw [add_zero] at hlim
    exact hlim.inv₀ hne
  have h2 : Tendsto (fun lam : ℝ ↦ (x i - x k - lam)⁻¹) (𝓝[≠] 0) (𝓝 (x i - x k)⁻¹) := by
    have hlim : Tendsto (fun lam : ℝ ↦ x i - x k - lam) (𝓝[≠] 0) (𝓝 (x i - x k - 0)) :=
      tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    rw [sub_zero] at hlim
    exact hlim.inv₀ hne
  convert h1.add h2 using 2
  ring

/-- As `λ → 0`, the continuous-time rational Ruijsenaars–Schneider interaction term
in Eq. 1.2 vanishes, leaving `ddx i` (without rescaling). -/
theorem tendsto_continuousRationalRS_zero {N : ℕ} {x dx ddx : Fin N → ℝ}
    (hx : ∀ i j : Fin N, j ≠ i → x i - x j ≠ 0) (i : Fin N) :
    Tendsto
      (fun lam : ℝ ↦
        ddx i + ∑ j ∈ Finset.univ.erase i,
          dx i * dx j * ((x i - x j + lam)⁻¹ + (x i - x j - lam)⁻¹ - 2 * (x i - x j)⁻¹))
      (𝓝 0)
      (𝓝 (ddx i)) := by
  have hsum : Tendsto
      (fun lam : ℝ ↦
        ∑ j ∈ Finset.univ.erase i,
          dx i * dx j * ((x i - x j + lam)⁻¹ + (x i - x j - lam)⁻¹ - 2 * (x i - x j)⁻¹))
      (𝓝 0)
      (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _j ∈ Finset.univ.erase i, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    have hne : x i - x j ≠ 0 := hx i j (Finset.ne_of_mem_erase hj)
    have h1 : Tendsto (fun lam : ℝ ↦ (x i - x j + lam)⁻¹) (𝓝 0) (𝓝 (x i - x j)⁻¹) := by
      have hlim : Tendsto (fun lam : ℝ ↦ x i - x j + lam) (𝓝 0) (𝓝 (x i - x j + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at hlim
      exact hlim.inv₀ hne
    have h2 : Tendsto (fun lam : ℝ ↦ (x i - x j - lam)⁻¹) (𝓝 0) (𝓝 (x i - x j)⁻¹) := by
      have hlim : Tendsto (fun lam : ℝ ↦ x i - x j - lam) (𝓝 0) (𝓝 (x i - x j - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_zero] at hlim
      exact hlim.inv₀ hne
    have hker : Tendsto
        (fun lam : ℝ ↦ (x i - x j + lam)⁻¹ + (x i - x j - lam)⁻¹ - 2 * (x i - x j)⁻¹)
        (𝓝 0) (𝓝 0) := by
      convert (h1.add h2).sub tendsto_const_nhds using 2
      ring
    simpa using tendsto_const_nhds.mul hker
  simpa using tendsto_const_nhds.add hsum

/-- Corollary of `tendsto_continuousRationalRS_zero`: if fixed `(x, dx, ddx)` with distinct
positions satisfies `continuousRationalRSEq N lam x dx ddx` along `𝓝[≠] 0`, then `ddx i = 0`
(so recovering Eq. 1.1 requires rescaling `dx` with `λ`). -/
theorem continuousRationalRS_unscaled_limit_free {N : ℕ} {x dx ddx : Fin N → ℝ}
    (hx : ∀ i j : Fin N, j ≠ i → x i - x j ≠ 0)
    (heq : ∀ᶠ lam : ℝ in 𝓝[≠] 0, continuousRationalRSEq N lam x dx ddx) (i : Fin N) :
    ddx i = 0 := by
  have hlim := (tendsto_continuousRationalRS_zero (dx := dx) (ddx := ddx) hx i).mono_left
    (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have h0 : Tendsto (fun lam : ℝ ↦ ddx i + ∑ j ∈ Finset.univ.erase i,
      dx i * dx j * ((x i - x j + lam)⁻¹ + (x i - x j - lam)⁻¹ - 2 * (x i - x j)⁻¹))
      (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr'
      (heq.mono fun _ h ↦ ((continuousRationalRSEq_iff _ _ _ _ _).mp h i).symm)
  exact tendsto_nhds_unique hlim h0

end Limits

section CounterexamplesAndDisproofs

/-- Standing-hypothesis non-vacuity for `oneParamDiscreteCMEq` on a non-rigid `N = 2`, `λ = 3`
trajectory with distinct particle positions, nonzero equation and Lax denominators, and
invertible temporal Lax matrices. -/
theorem oneParamDiscreteCM_nonvacuous :
    let xm : Fin 2 → ℝ := ![-2, 3]
    let x0 : Fin 2 → ℝ := ![0, 1]
    let x1 : Fin 2 → ℝ := ![-3, 4]
    oneParamDiscreteCMEq 2 (3 : ℝ) x0 x1 xm ∧
      (∀ i j : Fin 2, i ≠ j → x0 i ≠ x0 j) ∧
      (∀ i j : Fin 2, x0 i - x1 j ≠ 0) ∧
      (∀ i j : Fin 2, x0 i - xm j ≠ 0) ∧
      (∀ i j : Fin 2, xm i - xm j + 3 ≠ 0) ∧
      (∀ i j : Fin 2, x0 i - x0 j + 3 ≠ 0) ∧
      (∀ i j : Fin 2, x0 i - x0 j - 3 ≠ 0) ∧
      (∀ i j : Fin 2, x1 i - x1 j + 3 ≠ 0) ∧
      IsUnit (temporalLaxMatrix 2 x0 x1) ∧
      IsUnit (temporalLaxMatrix 2 xm x0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [oneParamDiscreteCMEq_iff]
    intro i; fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  · simp [Fin.forall_fin_two]
  all_goals
    try (
      simp only [Fin.forall_fin_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num)
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    simp [temporalLaxMatrix_apply]; norm_num
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    simp [temporalLaxMatrix_apply]; norm_num

/-- Non-equivalence of `oneParamDiscreteCMEq` and Lax compatibility on non-rigid trajectories:
Section 2 derives `\label{OCM27}` from `\label{OCM21}` (`L̃_λ M = M L_λ`, `main.tex:513`),
whereas on the valid non-rigid trajectory `x(-1) = [-2, 3]`, `x(0) = [0, 1]`, `x(1) = [-3, 4]`
at `λ = 3` satisfying `oneParamDiscreteCMEq` and all non-collision / invertibility assumptions,
the converse fails (`L̃_λ * M ≠ M * L_λ`). -/
theorem oneParamDiscreteCM_lax_compat_false :
    let xm : Fin 2 → ℝ := ![-2, 3]
    let x0 : Fin 2 → ℝ := ![0, 1]
    let x1 : Fin 2 → ℝ := ![-3, 4]
    oneParamDiscreteCMEq 2 (3 : ℝ) x0 x1 xm ∧
      IsUnit (temporalLaxMatrix 2 x0 x1) ∧
      spatialLaxMatrix 2 (3 : ℝ) x1 * temporalLaxMatrix 2 x0 x1 ≠
        temporalLaxMatrix 2 x0 x1 * spatialLaxMatrix 2 (3 : ℝ) x0 := by
  dsimp only
  refine ⟨oneParamDiscreteCM_nonvacuous.1, oneParamDiscreteCM_nonvacuous.2.2.2.2.2.2.2.2.1, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, spatialLaxMatrix_apply,
    temporalLaxMatrix_apply] at h01
  norm_num at h01

/-- Confirmation of `main.tex:681` (`L_λ` is a fake Lax matrix failing `Tr(L_λ^2)` conservation):
along the valid three-step trajectory `[-2, 3] ↦ [0, 1] ↦ [-3, 4]` of
`oneParamDiscreteCMEq 2 3`, `(L_λ^2).trace` takes three distinct values (`7/72`, `17/36`,
and `31/180`). -/
theorem oneParamDiscreteCM_trace_sq_not_conserved :
    let xm : Fin 2 → ℝ := ![-2, 3]
    let x0 : Fin 2 → ℝ := ![0, 1]
    let x1 : Fin 2 → ℝ := ![-3, 4]
    oneParamDiscreteCMEq 2 (3 : ℝ) x0 x1 xm ∧
      (spatialLaxMatrix 2 (3 : ℝ) xm ^ 2).trace ≠
        (spatialLaxMatrix 2 (3 : ℝ) x0 ^ 2).trace ∧
      (spatialLaxMatrix 2 (3 : ℝ) x0 ^ 2).trace ≠
        (spatialLaxMatrix 2 (3 : ℝ) x1 ^ 2).trace := by
  dsimp only
  refine ⟨oneParamDiscreteCM_nonvacuous.1, ?_, ?_⟩
  · intro h
    simp only [Matrix.trace, Matrix.diag, pow_two, Matrix.mul_apply, Fin.sum_univ_two,
      spatialLaxMatrix_apply] at h
    norm_num at h
  · intro h
    simp only [Matrix.trace, Matrix.diag, pow_two, Matrix.mul_apply, Fin.sum_univ_two,
      spatialLaxMatrix_apply] at h
    norm_num at h

/-- **Counterexample to literal `\label{OCM27}` minus-sign typo (`Fin 2`)**:
On the valid `N = 2`, `λ = 3` trajectory of `oneParamDiscreteCM_nonvacuous` (`x(0) = [0, 1]`,
`x(1) = [-3, 4]`, `x(-1) = [-2, 3]`), the repaired equation `oneParamDiscreteCMEq` holds while
the literal printed `\label{OCM27}` expression with `-` between the `λ` terms evaluates to
`-7 / 6 ≠ 0` at `i = 0`. -/
theorem ocm27_literal_counterexample :
    let xm : Fin 2 → ℝ := ![-2, 3]
    let x0 : Fin 2 → ℝ := ![0, 1]
    let x1 : Fin 2 → ℝ := ![-3, 4]
    oneParamDiscreteCMEq 2 (3 : ℝ) x0 x1 xm ∧
      x0 0 ≠ x0 1 ∧
      ∑ k : Fin 2, ((x0 0 - x1 k)⁻¹ + (x0 0 - xm k)⁻¹) -
        ∑ k : Fin 2, ((x0 0 - x0 k + 3)⁻¹ - (x0 0 - x0 k - 3)⁻¹) ≠ 0 := by
  dsimp only
  refine ⟨oneParamDiscreteCM_nonvacuous.1, by norm_num, ?_⟩
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- **Counterexample to literal `\label{OCM42}` and `\label{OCM43}` when `p ≠ q` (`Fin 2`)**:
For `N = 2`, `λ = 3`, `x = ![0, 1]`, `xt = ![-2, -3]`, `xut = ![3, 4]` (`p = 17/12`), and
`xh = ![3, 4]`, `xuh = ![-2, -3]` (`q = 0`), all four step equations `\label{OCM25}`,
`\label{OCM36}` and both equations of motion hold with
distinct coordinates `x 0 ≠ x 1`, while literal `\label{OCM42}` and literal `\label{OCM43}`
both fail at `i = 0`. -/
theorem ocm42_ocm43_literal_counterexample :
    let x : Fin 2 → ℝ := ![0, 1]
    let xt : Fin 2 → ℝ := ![-2, -3]
    let xut : Fin 2 → ℝ := ![3, 4]
    let xh : Fin 2 → ℝ := ![3, 4]
    let xuh : Fin 2 → ℝ := ![-2, -3]
    x 0 ≠ x 1 ∧
      (∀ i : Fin 2, backwardSeparationParam 2 (3 : ℝ) xut x i = 17 / 12) ∧
      (∀ i : Fin 2, forwardSeparationParam 2 (3 : ℝ) x xt i = 17 / 12) ∧
      (∀ i : Fin 2, backwardSeparationParam 2 (3 : ℝ) xuh x i = 0) ∧
      (∀ i : Fin 2, forwardSeparationParam 2 (3 : ℝ) x xh i = 0) ∧
      oneParamDiscreteCMEq 2 (3 : ℝ) x xt xut ∧
      oneParamDiscreteCMEq 2 (3 : ℝ) x xh xuh ∧
      ∑ k : Fin 2, ((x 0 - xut k)⁻¹ - (x 0 - xuh k)⁻¹) ≠ (17 / 12 : ℝ) - 0 ∧
      ∑ k : Fin 2, ((x 0 - xt k)⁻¹ + (x 0 - xut k)⁻¹) ≠
        ∑ k : Fin 2, ((x 0 - xh k)⁻¹ - (x 0 - xuh k)⁻¹) := by
  dsimp only
  have hb_n : ∀ i : Fin 2,
      backwardSeparationParam 2 (3 : ℝ) ![3, 4] ![0, 1] i = 17 / 12 := fun i ↦ by
    fin_cases i <;> simp [backwardSeparationParam_def, Fin.sum_univ_two] <;> norm_num
  have hf_n : ∀ i : Fin 2,
      forwardSeparationParam 2 (3 : ℝ) ![0, 1] ![-2, -3] i = 17 / 12 := fun i ↦ by
    fin_cases i <;> simp [forwardSeparationParam_def, Fin.sum_univ_two] <;> norm_num
  have hb_m : ∀ i : Fin 2,
      backwardSeparationParam 2 (3 : ℝ) ![-2, -3] ![0, 1] i = 0 := fun i ↦ by
    fin_cases i <;> simp [backwardSeparationParam_def, Fin.sum_univ_two] <;> norm_num
  have hf_m : ∀ i : Fin 2,
      forwardSeparationParam 2 (3 : ℝ) ![0, 1] ![3, 4] i = 0 := fun i ↦ by
    fin_cases i <;> simp [forwardSeparationParam_def, Fin.sum_univ_two] <;> norm_num
  refine ⟨by norm_num, hb_n, hf_n, hb_m, hf_m,
    lax_compat_twoStep_imp_oneParamDiscreteCM (p := (17 / 12 : ℝ)) hb_n hf_n,
    lax_compat_twoStep_imp_oneParamDiscreteCM (p := (0 : ℝ)) hb_m hf_m, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end CounterexamplesAndDisproofs

end Papers.arxiv_2305_18168

end
