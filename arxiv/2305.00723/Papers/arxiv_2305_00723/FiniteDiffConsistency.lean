module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, James Jackaman, Davide
   Murari, Brynjulf Owren, "Predictions Based on Pixel Data: Insights from PDEs and Finite
   Differences", arXiv:2305.00723, https://arxiv.org/abs/2305.00723. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00723.Defs
public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Taylor

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convolutional Layers as Second-Order Finite Differences

Formalizes Section 4.1 (, lines 207–249) of Celledoni, Jackaman, Murari, and Owren,
*Predictions Based on Pixel Data: Insights from PDEs and Finite Differences* (`arXiv:2305.00723`):
periodic border padding and Frobenius trace identity (`conv2DPadPeriodic_three_eq`,
`conv2DSame_three_zero_zero_eq_trace`), uniform nodal sampling and exact stencil identities
(`samplePeriodicGrid`, `conv2DSame_{derivX,derivY,derivXX,derivYY,derivXY,laplacian}Stencil2D_eq`),
and `O(h²)` / `O((1 / p)²)` consistency (`isBigO_oddAvgDiff_div_sub_deriv`,
`isBigO_evenCenteredDiff_one_div_sub_deriv2`, and `isBigO_conv2DSame_*`).
-/

open scoped Asymptotics Topology Matrix

public section

namespace Papers.arxiv_2305_00723

/-! ### Periodic Border Padding and Trace Formula (`p = 3`) -/

/-- Explicit entry formula for the `5 × 5` periodic border-padded matrix
`U_P = conv2DPadPeriodic (p := 3) 1 U` (lines 209–220 of `main.tex`), repeating row and column
indices `![2, 0, 1, 2, 0]`. -/
theorem conv2DPadPeriodic_three_eq {R : Type*} (U : Matrix (Fin 3) (Fin 3) R)
    (i j : Fin 5) :
    NeuralNetwork.conv2DPadPeriodic (p := 3) 1 U i j =
      U (![(2 : Fin 3), 0, 1, 2, 0] i) (![(2 : Fin 3), 0, 1, 2, 0] j) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- For a `3 × 3` matrix `U` and `3 × 3` filter `K`, the top-left entry `(K * U) 0 0` of
periodic "same" convolution equals `trace((U_P[0..2, 0..2])ᵀ * K)` (line 229 of `main.tex`),
where `U_P = conv2DPadPeriodic 1 U` is the border-padded `5 × 5` matrix. -/
theorem conv2DSame_three_zero_zero_eq_trace (K U : Matrix (Fin 3) (Fin 3) ℝ) :
    NeuralNetwork.conv2DSame (p := 3) (r := 1) K U 0 0 =
      Matrix.trace
        (((NeuralNetwork.conv2DPadPeriodic (p := 3) 1 U).submatrix
          (Fin.castAdd 2) (Fin.castAdd 2))ᵀ * K) := by
  simp only [NeuralNetwork.conv2DSame_apply, NeuralNetwork.conv2DWrapIndex_def,
    NeuralNetwork.conv2DPadPeriodic_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num [Fin.isValue, Fin.reduceFinMk]; ring

/-! ### Uniform Nodal Sampling and Exact Stencil Identities -/

/-- Uniform `p × p` nodal sampling `U_{i,j} = u(i / p, j / p)` of a function `u : ℝ × ℝ → ℝ` on
`[0, 1]²`. -/
@[expose] noncomputable def samplePeriodicGrid (p : ℕ) (u : ℝ × ℝ → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ u ((i.1 : ℝ) * (1 / (p : ℝ)), (j.1 : ℝ) * (1 / (p : ℝ)))

lemma samplePeriodicGrid_def (p : ℕ) (u : ℝ × ℝ → ℝ) :
    samplePeriodicGrid p u =
      Matrix.of fun i j ↦ u ((i.1 : ℝ) * (1 / (p : ℝ)), (j.1 : ℝ) * (1 / (p : ℝ))) :=
  rfl

@[simp]
lemma samplePeriodicGrid_apply (p : ℕ) (u : ℝ × ℝ → ℝ) (i j : Fin p) :
    samplePeriodicGrid p u i j =
      u ((i.1 : ℝ) * (1 / (p : ℝ)), (j.1 : ℝ) * (1 / (p : ℝ))) :=
  rfl

private lemma conv2DWrapIndex_one_center {p : ℕ} [NeZero p] (j : Fin p) :
    NeuralNetwork.conv2DWrapIndex j 1 1 = j := by
  ext; simp [NeuralNetwork.conv2DWrapIndex_def,
    Int.emod_eq_of_lt (Int.natCast_nonneg j.1) (Int.ofNat_lt.mpr j.2), Int.toNat_natCast]

private lemma periodic_shift_int_1d {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, f (x + 1) = f x) (m : ℤ) (x : ℝ) : f (x + (m : ℝ)) = f x := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · induction n generalizing x with
    | zero => simp
    | succ n ih => push_cast at ih ⊢; rw [show x + ((n : ℝ) + 1) =
      (x + (n : ℝ)) + 1 by ring, hf, ih]
  · induction n generalizing x with
    | zero => simp
    | succ n ih =>
      push_cast at ih ⊢
      have h1 : f (x + -((n : ℝ) + 1) + 1) = f (x + -((n : ℝ) + 1)) := hf _
      rw [show x + -((n : ℝ) + 1) + 1 = x + -(n : ℝ) by ring] at h1; rw [← h1, ih]

private lemma periodic_eval_wrapIndex {p : ℕ} [NeZero p] {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, f (x + 1) = f x) (i : Fin p) (a : Fin 3) :
    f (((NeuralNetwork.conv2DWrapIndex i 1 a).1 : ℝ) * (1 / (p : ℝ))) =
      f (((i.1 : ℝ) + (a.1 : ℝ) - 1) * (1 / (p : ℝ))) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpz_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  let m : ℤ := (i.1 : ℤ) + (a.1 : ℤ) - 1
  have hcast_eq : (((NeuralNetwork.conv2DWrapIndex i 1 a).1 : ℕ) : ℝ) =
      ((i.1 : ℝ) + (a.1 : ℝ) - 1) + (p : ℝ) * ((-(m / (p : ℤ)) : ℤ) : ℝ) := by
    have h1 : (((NeuralNetwork.conv2DWrapIndex i 1 a).1 : ℕ) : ℤ) = m % (p : ℤ) := by
      simp [NeuralNetwork.conv2DWrapIndex_def, m,
        Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpz_pos))]
    have h2 : (((NeuralNetwork.conv2DWrapIndex i 1 a).1 : ℕ) : ℝ) = ((m % (p : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast h1
    have hdivR : ((p : ℤ) : ℝ) * ((m / (p : ℤ) : ℤ) : ℝ) + ((m % (p : ℤ) : ℤ) : ℝ) = (m : ℝ) := by
      exact_mod_cast Int.mul_ediv_add_emod m (p : ℤ)
    push_cast at hdivR ⊢; simp only [m] at hdivR ⊢; push_cast at hdivR; linarith
  rw [hcast_eq, show (((i.1 : ℝ) + (a.1 : ℝ) - 1) + (p : ℝ) * ((-(m / (p : ℤ)) : ℤ) : ℝ)) *
      (1 / (p : ℝ)) = ((i.1 : ℝ) + (a.1 : ℝ) - 1) * (1 / (p : ℝ)) +
        ((-(m / (p : ℤ)) : ℤ) : ℝ) by field_simp [hp_ne]]
  exact periodic_shift_int_1d hf _ _

private lemma conv2DSame_xStencil_eq {p : ℕ} [NeZero p] {u : ℝ × ℝ → ℝ}
    (hperX : ∀ x y : ℝ, u (x + 1, y) = u (x, y)) (wNeg wZero wPos : ℝ)
    (K : Matrix (Fin 3) (Fin 3) ℝ)
    (hK : ∀ a b : Fin 3,
      K a b = if b = 1 then if a = 2 then wPos else if a = 0 then wNeg else wZero else 0)
    (i j : Fin p) :
    let δx : ℝ := 1 / (p : ℝ)
    NeuralNetwork.conv2DSame (p := p) (r := 1) K (samplePeriodicGrid p u) i j =
      wPos * u (((i.1 : ℝ) * δx + δx), (j.1 : ℝ) * δx) +
        wZero * u ((i.1 : ℝ) * δx, (j.1 : ℝ) * δx) +
        wNeg * u (((i.1 : ℝ) * δx - δx), (j.1 : ℝ) * δx) := by
  intro δx; simp only [NeuralNetwork.conv2DSame_apply, hK, samplePeriodicGrid_apply]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num [Fin.isValue, Fin.ext_iff, Fin.reduceFinMk]; simp only [conv2DWrapIndex_one_center]
  have h2 := periodic_eval_wrapIndex (f := fun x ↦ u (x, (j.1 : ℝ) * δx)) (fun x ↦ hperX x _) i 2
  have h0 := periodic_eval_wrapIndex (f := fun x ↦ u (x, (j.1 : ℝ) * δx)) (fun x ↦ hperX x _) i 0
  dsimp [δx] at h2 h0; norm_num [Fin.isValue, Fin.reduceFinMk] at h2 h0; rw [h2, h0]
  have hx2 : ((i.1 : ℝ) + 2 - 1) * δx = (i.1 : ℝ) * δx + δx := by ring
  have hx0 : ((i.1 : ℝ) + 0 - 1) * δx = (i.1 : ℝ) * δx - δx := by ring
  dsimp [δx] at hx2 hx0; norm_num at hx2 hx0; rw [hx2, hx0]; dsimp [δx]; ring

private lemma conv2DSame_yStencil_eq {p : ℕ} [NeZero p] {u : ℝ × ℝ → ℝ}
    (hperY : ∀ x y : ℝ, u (x, y + 1) = u (x, y)) (wNeg wZero wPos : ℝ)
    (K : Matrix (Fin 3) (Fin 3) ℝ)
    (hK : ∀ a b : Fin 3,
      K a b = if a = 1 then if b = 2 then wPos else if b = 0 then wNeg else wZero else 0)
    (i j : Fin p) :
    let δx : ℝ := 1 / (p : ℝ)
    NeuralNetwork.conv2DSame (p := p) (r := 1) K (samplePeriodicGrid p u) i j =
      wPos * u ((i.1 : ℝ) * δx, ((j.1 : ℝ) * δx + δx)) +
        wZero * u ((i.1 : ℝ) * δx, (j.1 : ℝ) * δx) +
        wNeg * u ((i.1 : ℝ) * δx, ((j.1 : ℝ) * δx - δx)) := by
  intro δx
  have h := conv2DSame_xStencil_eq (u := fun q : ℝ × ℝ ↦ u (q.2, q.1))
    (fun y x ↦ hperY x y) wNeg wZero wPos K.transpose
    (fun a b ↦ by simp [Matrix.transpose_apply, hK]) j i
  have hconv :
      NeuralNetwork.conv2DSame (p := p) (r := 1) K (samplePeriodicGrid p u) i j =
        NeuralNetwork.conv2DSame (p := p) (r := 1) K.transpose
          (samplePeriodicGrid p fun q : ℝ × ℝ ↦ u (q.2, q.1)) j i := by
    simp only [NeuralNetwork.conv2DSame_apply, Matrix.transpose_apply, samplePeriodicGrid_apply]
    rw [Finset.sum_comm]
  rw [hconv, h]

/-- Exact equivalence between the scaled `derivXStencil2D` convolution and the centered
first-difference quotient `(u(x + δx, y) - u(x - δx, y)) / (2 δx)` on doubly periodic grids. -/
theorem conv2DSame_derivXStencil2D_eq {p : ℕ} [NeZero p] {u : ℝ × ℝ → ℝ}
    (hperX : ∀ x y : ℝ, u (x + 1, y) = u (x, y)) (i j : Fin p) :
    let δx : ℝ := 1 / (p : ℝ)
    (1 / δx) *
        NeuralNetwork.conv2DSame (p := p) (r := 1) derivXStencil2D (samplePeriodicGrid p u) i j =
      (1 / δx) *
        NumericalAnalysis.oddAvgDiff δx (fun x ↦ u (x, (j.1 : ℝ) * δx)) ((i.1 : ℝ) * δx) := by
  intro δx; rw [conv2DSame_xStencil_eq hperX (-(1 / 2 : ℝ)) 0 (1 / 2 : ℝ) derivXStencil2D
    (fun _ _ ↦ rfl) i j, NumericalAnalysis.oddAvgDiff_def, smul_eq_mul]; ring

/-- Exact equivalence between the scaled `derivYStencil2D` convolution and the centered
first-difference quotient `(u(x, y + δx) - u(x, y - δx)) / (2 δx)` on doubly periodic grids. -/
theorem conv2DSame_derivYStencil2D_eq {p : ℕ} [NeZero p] {u : ℝ × ℝ → ℝ}
    (hperY : ∀ x y : ℝ, u (x, y + 1) = u (x, y)) (i j : Fin p) :
    let δx : ℝ := 1 / (p : ℝ)
    (1 / δx) *
        NeuralNetwork.conv2DSame (p := p) (r := 1) derivYStencil2D (samplePeriodicGrid p u) i j =
      (1 / δx) *
        NumericalAnalysis.oddAvgDiff δx (fun y ↦ u ((i.1 : ℝ) * δx, y)) ((j.1 : ℝ) * δx) := by
  intro δx; rw [conv2DSame_yStencil_eq hperY (-(1 / 2 : ℝ)) 0 (1 / 2 : ℝ) derivYStencil2D
    (fun _ _ ↦ rfl) i j, NumericalAnalysis.oddAvgDiff_def, smul_eq_mul]; ring

/-- Exact equivalence between the scaled `derivXXStencil2D` convolution and the centered
second-difference quotient `(u(x + δx, y) - 2 u(x, y) + u(x - δx, y)) / δx²` on doubly periodic
grids. -/
theorem conv2DSame_derivXXStencil2D_eq {p : ℕ} [NeZero p] {u : ℝ × ℝ → ℝ}
    (hperX : ∀ x y : ℝ, u (x + 1, y) = u (x, y)) (i j : Fin p) :
    let δx : ℝ := 1 / (p : ℝ)
    (1 / δx ^ 2) *
        NeuralNetwork.conv2DSame (p := p) (r := 1) derivXXStencil2D (samplePeriodicGrid p u) i j =
      (1 / δx ^ 2) *
        NumericalAnalysis.evenCenteredDiff 1 δx (fun x ↦ u (x,
          (j.1 : ℝ) * δx)) ((i.1 : ℝ) * δx) := by
  intro δx; rw [conv2DSame_xStencil_eq hperX 1 (-2) 1 derivXXStencil2D
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl) i j,
    NumericalAnalysis.evenCenteredDiff_one, nsmul_eq_mul]; ring

/-- Exact equivalence between the scaled `derivYYStencil2D` convolution and the centered
second-difference quotient `(u(x, y + δx) - 2 u(x, y) + u(x, y - δx)) / δx²` on doubly periodic
grids. -/
theorem conv2DSame_derivYYStencil2D_eq {p : ℕ} [NeZero p] {u : ℝ × ℝ → ℝ}
    (hperY : ∀ x y : ℝ, u (x, y + 1) = u (x, y)) (i j : Fin p) :
    let δx : ℝ := 1 / (p : ℝ)
    (1 / δx ^ 2) *
        NeuralNetwork.conv2DSame (p := p) (r := 1) derivYYStencil2D (samplePeriodicGrid p u) i j =
      (1 / δx ^ 2) *
        NumericalAnalysis.evenCenteredDiff 1 δx (fun y ↦ u ((i.1 : ℝ) * δx,
          y)) ((j.1 : ℝ) * δx) := by
  intro δx; rw [conv2DSame_yStencil_eq hperY 1 (-2) 1 derivYYStencil2D
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl) i j,
    NumericalAnalysis.evenCenteredDiff_one, nsmul_eq_mul]; ring

/-- Exact equivalence between the scaled five-point `laplacianStencil2D` convolution and the sum
of second-order centered second differences in `x` and `y` on doubly periodic grids. -/
theorem conv2DSame_laplacianStencil2D_eq {p : ℕ} [NeZero p] {u : ℝ × ℝ → ℝ}
    (hperX : ∀ x y : ℝ, u (x + 1, y) = u (x, y))
    (hperY : ∀ x y : ℝ, u (x, y + 1) = u (x, y)) (i j : Fin p) :
    let δx : ℝ := 1 / (p : ℝ)
    (1 / δx ^ 2) *
        NeuralNetwork.conv2DSame (p := p) (r := 1) laplacianStencil2D (samplePeriodicGrid p u) i j =
      (1 / δx ^ 2) *
          NumericalAnalysis.evenCenteredDiff 1 δx (fun x ↦ u (x, (j.1 : ℝ) * δx))
            ((i.1 : ℝ) * δx) +
        (1 / δx ^ 2) *
          NumericalAnalysis.evenCenteredDiff 1 δx (fun y ↦ u ((i.1 : ℝ) * δx, y))
            ((j.1 : ℝ) * δx) := by
  intro δx
  have hlap : laplacianStencil2D = derivXXStencil2D + derivYYStencil2D := by
    ext a b; fin_cases a <;> fin_cases b <;> simp; norm_num
  rw [hlap, NeuralNetwork.conv2DSame_add_left, Matrix.add_apply, mul_add]
  exact congrArg₂ (· + ·) (conv2DSame_derivXXStencil2D_eq hperX i j)
    (conv2DSame_derivYYStencil2D_eq hperY i j)

private lemma periodic_eval_wrapIndex2D {p : ℕ} [NeZero p] {u : ℝ × ℝ → ℝ}
    (hperX : ∀ x y : ℝ, u (x + 1, y) = u (x, y))
    (hperY : ∀ x y : ℝ, u (x, y + 1) = u (x, y)) (i j : Fin p) (a b : Fin 3) :
    u (((NeuralNetwork.conv2DWrapIndex i 1 a).1 : ℝ) * (1 / (p : ℝ)),
        ((NeuralNetwork.conv2DWrapIndex j 1 b).1 : ℝ) * (1 / (p : ℝ))) =
      u (((i.1 : ℝ) + (a.1 : ℝ) - 1) * (1 / (p : ℝ)),
        ((j.1 : ℝ) + (b.1 : ℝ) - 1) * (1 / (p : ℝ))) := by
  rw [periodic_eval_wrapIndex (f := fun x ↦ u (x, _)) (fun x ↦ hperX x _) i a,
    periodic_eval_wrapIndex (f := fun y ↦ u (_, y)) (fun y ↦ hperY _ y) j b]

/-- Exact equivalence between the scaled `derivXYStencil2D` convolution and the centered mixed
second-difference quotient `(u(x + δx, y + δx) - u(x + δx, y - δx) - u(x - δx, y + δx) +
u(x - δx, y - δx)) / (4 δx²)` on doubly periodic grids (line 249 of `main.tex`). -/
theorem conv2DSame_derivXYStencil2D_eq {p : ℕ} [NeZero p] {u : ℝ × ℝ → ℝ}
    (hperX : ∀ x y : ℝ, u (x + 1, y) = u (x, y))
    (hperY : ∀ x y : ℝ, u (x, y + 1) = u (x, y)) (i j : Fin p) :
    let δx : ℝ := 1 / (p : ℝ)
    (1 / δx ^ 2) *
        NeuralNetwork.conv2DSame (p := p) (r := 1) derivXYStencil2D (samplePeriodicGrid p u) i j =
      (u ((i.1 : ℝ) * δx + δx, (j.1 : ℝ) * δx + δx) -
          u ((i.1 : ℝ) * δx + δx, (j.1 : ℝ) * δx - δx) -
          u ((i.1 : ℝ) * δx - δx, (j.1 : ℝ) * δx + δx) +
          u ((i.1 : ℝ) * δx - δx, (j.1 : ℝ) * δx - δx)) /
        (4 * δx ^ 2) := by
  intro δx
  simp only [NeuralNetwork.conv2DSame_apply, derivXYStencil2D_apply, samplePeriodicGrid_apply]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.ext_iff]
  norm_num
  simp only [← one_div, periodic_eval_wrapIndex2D hperX hperY i j]
  have hx2 : ((i.1 : ℝ) + 2 - 1) * δx = (i.1 : ℝ) * δx + δx := by ring
  have hx0 : ((i.1 : ℝ) + 0 - 1) * δx = (i.1 : ℝ) * δx - δx := by ring
  have hy2 : ((j.1 : ℝ) + 2 - 1) * δx = (j.1 : ℝ) * δx + δx := by ring
  have hy0 : ((j.1 : ℝ) + 0 - 1) * δx = (j.1 : ℝ) * δx - δx := by ring
  dsimp [δx] at hx2 hx0 hy2 hy0 ⊢
  simp only [Nat.cast_zero]
  rw [hx2, hx0, hy2, hy0]
  simp only [one_div]
  ring

/-! ### One-Dimensional `O(h²)` Taylor Consistency -/

private lemma isBigO_div_pow_sub_of_taylor {D : ℝ → ℝ} {k : ℕ} {L c : ℝ}
    (ht : (fun h : ℝ ↦ D h - (L * h ^ k + c * h ^ (k + 2))) =O[𝓝 0] (fun h : ℝ ↦ h ^ (k + 4))) :
    (fun h : ℝ ↦ (1 / h ^ k) * D h - L) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 2) := by
  have hk4_to_k2 : (fun h : ℝ ↦ h ^ (k + 4)) =O[𝓝 0] (fun h : ℝ ↦ h ^ (k + 2)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul]
    exact pow_le_pow_of_le_one (abs_nonneg h) (le_of_lt hh) (by omega)
  have hdiff : (fun h : ℝ ↦ D h - L * h ^ k) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (k + 2)) :=
    (((ht.trans hk4_to_k2).add ((Asymptotics.isBigO_refl _ _).const_mul_left c)).congr_left
      fun _ ↦ by ring).mono nhdsWithin_le_nhds
  have hinv : (fun h : ℝ ↦ (1 / h ^ k)) =O[𝓝[≠] 0] (fun h : ℝ ↦ (h ^ k)⁻¹) :=
    (Asymptotics.isBigO_refl _ _).congr_left fun _ ↦ by simp
  refine (hinv.mul hdiff).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hhk : h ^ k ≠ 0 := pow_ne_zero k hh; field_simp [hhk]
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hhk : h ^ k ≠ 0 := pow_ne_zero k hh; rw [pow_add]; field_simp [hhk]

/-- Second-order asymptotic consistency `(1 / h) * oddAvgDiff h f x - f'(x) = O(h²)` as `h → 0`
(`h ≠ 0`) for `C⁵` functions `f : ℝ → ℝ`. -/
theorem isBigO_oddAvgDiff_div_sub_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f) (x : ℝ) :
    (fun h : ℝ ↦ (1 / h) * NumericalAnalysis.oddAvgDiff h f x - iteratedDeriv 1 f x) =O[𝓝[≠] 0]
      (fun h : ℝ ↦ h ^ 2) := by
  have ht : (fun h : ℝ ↦ NumericalAnalysis.oddAvgDiff h f x -
      (iteratedDeriv 1 f x * h ^ 1 + (1 / 6 : ℝ) * iteratedDeriv 3 f x * h ^ (1 + 2))) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ (1 + 4)) := by
    simpa [pow_one] using NumericalAnalysis.oddAvgDiff_taylor_isBigO hf x
  simpa [pow_one] using isBigO_div_pow_sub_of_taylor ht

/-- Second-order asymptotic consistency `(1 / h²) * evenCenteredDiff 1 h f x - f''(x) = O(h²)`
as `h → 0` (`h ≠ 0`) for `C⁶` functions `f : ℝ → ℝ`. -/
theorem isBigO_evenCenteredDiff_one_div_sub_deriv2 {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) (x : ℝ) :
    (fun h : ℝ ↦ (1 / h ^ 2) * NumericalAnalysis.evenCenteredDiff 1 h f x - iteratedDeriv 2 f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 2) := by
  simpa using isBigO_div_pow_sub_of_taylor (k := 2) (c := (1 / 12 : ℝ) * iteratedDeriv 4 f x)
    (NumericalAnalysis.evenCenteredDiff_one_taylor_isBigO hf x)

/-! ### Uniform Derivative Bounds & Grid-Convolution `O((1 / p)²)` Consistency -/

private lemma continuous_iteratedDeriv_sliceX :
    ∀ (k : ℕ) {u : ℝ × ℝ → ℝ}, ContDiff ℝ k u →
      Continuous (fun q : ℝ × ℝ ↦ iteratedDeriv k (fun t ↦ u (t, q.2)) q.1)
  | 0, _, hu => by simpa [iteratedDeriv_zero] using hu.continuous
  | k + 1, u, hu => by
    have hdiff : Differentiable ℝ u := hu.differentiable (by simp)
    have hderiv_eq : (fun q : ℝ × ℝ ↦ deriv (fun t ↦ u (t, q.2)) q.1) =
        fun q : ℝ × ℝ ↦ fderiv ℝ u q (1, 0) := by
      ext ⟨x, y⟩
      have hline : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, 0) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
      exact ((hdiff.differentiableAt).hasFDerivAt.comp_hasDerivAt x hline).deriv
    have hcd_fderiv : ContDiff ℝ k (fun q : ℝ × ℝ ↦ fderiv ℝ u q (1, 0)) :=
      (hu.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const
    refine (continuous_iteratedDeriv_sliceX k hcd_fderiv).congr fun ⟨x, y⟩ ↦ ?_
    rw [iteratedDeriv_succ', show deriv (fun t ↦ u (t, y)) = fun t ↦ fderiv ℝ u (t, y) (1, 0) from
      funext fun t ↦ congrFun hderiv_eq (t, y)]

private lemma exists_bound_iteratedDeriv_sliceX {k : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ k u)
    (hperX : ∀ x y : ℝ, u (x + 1, y) = u (x, y))
    (hperY : ∀ x y : ℝ, u (x, y + 1) = u (x, y)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : ℝ, |iteratedDeriv k (fun t ↦ u (t, y)) x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuous_iteratedDeriv_sliceX k hu).continuousOn
  refine ⟨max M 0, le_max_right M 0, fun x y ↦ ?_⟩
  have hmem : (Int.fract x, Int.fract y) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩,
      ⟨Int.fract_nonneg y, le_of_lt (Int.fract_lt_one y)⟩⟩
  have hy_eq : (fun t : ℝ ↦ u (t, Int.fract y)) = fun t : ℝ ↦ u (t, y) := funext fun t ↦ by
    rw [Int.fract, show y - (⌊y⌋ : ℝ) = y + ((-⌊y⌋ : ℤ) : ℝ) by push_cast; ring]
    exact periodic_shift_int_1d (f := fun s ↦ u (t, s)) (fun s ↦ hperY t s) (-⌊y⌋) y
  have hx_eq : (fun t : ℝ ↦ u (t + -(⌊x⌋ : ℝ), y)) = fun t : ℝ ↦ u (t, y) := funext fun t ↦ by
    rw [show t + -(⌊x⌋ : ℝ) = t + ((-⌊x⌋ : ℤ) : ℝ) by push_cast; ring]
    exact periodic_shift_int_1d (f := fun s ↦ u (s, y)) (fun s ↦ hperX s y) (-⌊x⌋) t
  have h1 := congrFun (iteratedDeriv_comp_add_const k (fun t ↦ u (t, y)) (-(⌊x⌋ : ℝ))) x
  rw [hx_eq, (sub_eq_add_neg x (⌊x⌋ : ℝ)).symm] at h1
  rw [h1.trans (congrArg (fun g ↦ iteratedDeriv k g (Int.fract x)) hy_eq.symm), ← Real.norm_eq_abs]
  exact (hM (Int.fract x, Int.fract y) hmem).trans (le_max_left M 0)

private lemma exists_bound_iteratedDeriv_sliceY {k : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ k u)
    (hperX : ∀ x y : ℝ, u (x + 1, y) = u (x, y))
    (hperY : ∀ x y : ℝ, u (x, y + 1) = u (x, y)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : ℝ, |iteratedDeriv k (fun s ↦ u (x, s)) y| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_iteratedDeriv_sliceX
    (hu.comp (contDiff_snd.prodMk contDiff_fst)) (fun x y ↦ hperY y x) (fun x y ↦ hperX y x)
  exact ⟨M, hM0, fun x y ↦ hM y x⟩

private lemma taylor_rem_pm {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1) f)
    (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (∃ ξ₁ : ℝ, f (x + h) - ∑ i ∈ Finset.range (n + 1),
        (i.factorial : ℝ)⁻¹ * h ^ i * iteratedDeriv i f x =
      iteratedDeriv (n + 1) f ξ₁ * h ^ (n + 1) / ((n + 1).factorial : ℝ)) ∧
    (∃ ξ₂ : ℝ, f (x - h) - ∑ i ∈ Finset.range (n + 1),
        (i.factorial : ℝ)⁻¹ * (-h) ^ i * iteratedDeriv i f x =
      iteratedDeriv (n + 1) f ξ₂ * (-h) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  have hrem : ∀ s : ℝ, s ≠ 0 → ∃ ξ : ℝ, f (x + s) - ∑ i ∈ Finset.range (n + 1),
        (i.factorial : ℝ)⁻¹ * s ^ i * iteratedDeriv i f x =
      iteratedDeriv (n + 1) f ξ * s ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    intro s hs
    have hxs : x ≠ x + s := fun h0 ↦ hs (by linarith)
    obtain ⟨ξ, _, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hxs hf.contDiffOn
    refine ⟨ξ, ?_⟩
    rw [taylor_within_apply] at h
    have hsum : ∑ i ∈ Finset.range (n + 1),
        ((i.factorial : ℝ)⁻¹ * (x + s - x) ^ i) •
          iteratedDerivWithin i f (Set.uIcc x (x + s)) x =
        ∑ i ∈ Finset.range (n + 1), (i.factorial : ℝ)⁻¹ * s ^ i * iteratedDeriv i f x := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i ≤ n + 1 := Nat.le_of_lt (Finset.mem_range.mp hi)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxs)
        (hf.of_le (by exact_mod_cast hi')).contDiffAt Set.left_mem_uIcc,
        add_sub_cancel_left, smul_eq_mul]
    rw [hsum, add_sub_cancel_left] at h; exact h
  exact ⟨hrem h hh, by simpa [sub_eq_add_neg] using hrem (-h) (neg_ne_zero.mpr hh)⟩

private lemma abs_oddAvgDiff_div_sub_deriv_le {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {M : ℝ} (hM : ∀ z : ℝ, |iteratedDeriv 3 f z| ≤ M) (x h : ℝ) (hh : h ≠ 0) :
    |(1 / h) * NumericalAnalysis.oddAvgDiff h f x - iteratedDeriv 1 f x| ≤ (M / 6) * h ^ 2 := by
  obtain ⟨⟨ξ₁, hrem₁⟩, ⟨ξ₂, hrem₂⟩⟩ := taylor_rem_pm (n := 2) hf x hh
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one] at hrem₁ hrem₂
  norm_num [Nat.factorial] at hrem₁ hrem₂
  have hdiff_eq : (1 / h) * NumericalAnalysis.oddAvgDiff h f x - iteratedDeriv 1 f x =
      (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) * h ^ 2 / 12 := by
    rw [NumericalAnalysis.oddAvgDiff_def, iteratedDeriv_one]
    have hf1 : f (x + h) = f x + h * deriv f x + 2⁻¹ * h ^ 2 * iteratedDeriv 2 f x +
        iteratedDeriv 3 f ξ₁ * h ^ 3 / 6 := by linarith
    have hf2 : f (x - h) = f x + (-h) * deriv f x + 2⁻¹ * (-h) ^ 2 * iteratedDeriv 2 f x +
        iteratedDeriv 3 f ξ₂ * (-h) ^ 3 / 6 := by linarith
    rw [hf1, hf2]; field_simp [hh]; ring
  rw [hdiff_eq, abs_div, abs_mul, abs_pow, sq_abs, abs_of_pos (by positivity : (0 : ℝ) < 12)]
  have htri : |iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂| ≤ M + M :=
    (abs_add_le _ _).trans (add_le_add (hM ξ₁) (hM ξ₂))
  have hsq_nonneg : 0 ≤ h ^ 2 := sq_nonneg h; nlinarith

private lemma abs_evenCenteredDiff_one_div_sub_deriv2_le {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    {M : ℝ} (hM : ∀ z : ℝ, |iteratedDeriv 4 f z| ≤ M) (x h : ℝ) (hh : h ≠ 0) :
    |(1 / h ^ 2) * NumericalAnalysis.evenCenteredDiff 1 h f x - iteratedDeriv 2 f x| ≤
      (M / 12) * h ^ 2 := by
  obtain ⟨⟨ξ₁, hrem₁⟩, ⟨ξ₂, hrem₂⟩⟩ := taylor_rem_pm (n := 3) hf x hh
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one] at hrem₁ hrem₂
  norm_num [Nat.factorial] at hrem₁ hrem₂
  have hdiff_eq : (1 / h ^ 2) * NumericalAnalysis.evenCenteredDiff 1 h f x - iteratedDeriv 2 f x =
      (iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂) * h ^ 2 / 24 := by
    rw [NumericalAnalysis.evenCenteredDiff_one]
    have hf1 : f (x + h) = f x + h * deriv f x + 2⁻¹ * h ^ 2 * iteratedDeriv 2 f x +
        6⁻¹ * h ^ 3 * iteratedDeriv 3 f x + iteratedDeriv 4 f ξ₁ * h ^ 4 / 24 := by linarith
    have hf2 : f (x - h) = f x + (-h) * deriv f x + 2⁻¹ * (-h) ^ 2 * iteratedDeriv 2 f x +
        6⁻¹ * (-h) ^ 3 * iteratedDeriv 3 f x + iteratedDeriv 4 f ξ₂ * (-h) ^ 4 / 24 := by linarith
    rw [hf1, hf2]; have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh; field_simp [hh2]; ring
  rw [hdiff_eq, abs_div, abs_mul, abs_pow, sq_abs, abs_of_pos (by positivity : (0 : ℝ) < 24)]
  have htri : |iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂| ≤ M + M :=
    (abs_add_le _ _).trans (add_le_add (hM ξ₁) (hM ξ₂))
  have hsq_nonneg : 0 ≤ h ^ 2 := sq_nonneg h; nlinarith

private lemma isBigO_of_nat_bound {g : ℕ → ℝ} (C : ℝ)
    (hbound : ∀ p : ℕ, 1 ≤ p → |g p| ≤ C * (1 / (p : ℝ)) ^ 2) :
    g =O[Filter.atTop] (fun p : ℕ ↦ (1 / (p : ℝ)) ^ 2) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with p hp1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs]; exact hbound p hp1

/-- Canonical periodic grid index in `Fin p` tracking `x mod 1` on `[0, 1)`. -/
@[expose] noncomputable def periodicGridIndex (p : ℕ) [NeZero p] (x : ℝ) : Fin p :=
  ⟨⌊Int.fract x * (p : ℝ)⌋.toNat, by
    have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    have hlt : Int.fract x * (p : ℝ) < (p : ℝ) := mul_lt_of_lt_one_left hpR (Int.fract_lt_one x)
    have hfl : ⌊Int.fract x * (p : ℝ)⌋ < (p : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt)
    omega⟩

/-- Direct grid-convolution `O((1 / (p : ℝ))²)` consistency of `derivXStencil2D` as
`p → Filter.atTop` at the grid node tracking `(x₀, y₀) : ℝ × ℝ` (line 239 of `main.tex`). -/
theorem isBigO_conv2DSame_derivXStencil2D {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 5 u)
    (hperX : ∀ x y : ℝ, u (x + 1, y) = u (x, y)) (hperY : ∀ x y : ℝ, u (x, y + 1) = u (x, y))
    (x₀ y₀ : ℝ) :
    (fun p : ℕ ↦ if hp : p = 0 then (0 : ℝ) else
      have : NeZero p := ⟨hp⟩
      let δx : ℝ := 1 / (p : ℝ); let i := periodicGridIndex p x₀; let j := periodicGridIndex p y₀
      (1 / δx) * NeuralNetwork.conv2DSame (p := p) (r := 1) derivXStencil2D
        (samplePeriodicGrid p u) i j - iteratedDeriv 1 (fun x ↦ u (x, (j.1 : ℝ) * δx))
          ((i.1 : ℝ) * δx)) =O[Filter.atTop] (fun p : ℕ ↦ (1 / (p : ℝ)) ^ 2) := by
  have hu3 : ContDiff ℝ 3 u := hu.of_le (by norm_num)
  obtain ⟨M, _, hM⟩ := exists_bound_iteratedDeriv_sliceX hu3 hperX hperY
  refine isBigO_of_nat_bound (M / 6) fun p hp1 ↦ ?_
  have hp : p ≠ 0 := by omega
  have : NeZero p := ⟨hp⟩
  simp only [hp, ↓reduceDIte]; rw [conv2DSame_derivXStencil2D_eq hperX]
  exact abs_oddAvgDiff_div_sub_deriv_le (hu3.comp (contDiff_id.prodMk contDiff_const))
    (fun z ↦ hM z _) _ _ (one_div_ne_zero (Nat.cast_ne_zero.mpr hp))

/-- Direct grid-convolution `O((1 / (p : ℝ))²)` consistency of `derivYStencil2D` as
`p → Filter.atTop` at the grid node tracking `(x₀, y₀) : ℝ × ℝ` (line 239 of `main.tex`). -/
theorem isBigO_conv2DSame_derivYStencil2D {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 5 u)
    (hperX : ∀ x y : ℝ, u (x + 1, y) = u (x, y)) (hperY : ∀ x y : ℝ, u (x, y + 1) = u (x, y))
    (x₀ y₀ : ℝ) :
    (fun p : ℕ ↦ if hp : p = 0 then (0 : ℝ) else
      have : NeZero p := ⟨hp⟩
      let δx : ℝ := 1 / (p : ℝ); let i := periodicGridIndex p x₀; let j := periodicGridIndex p y₀
      (1 / δx) * NeuralNetwork.conv2DSame (p := p) (r := 1) derivYStencil2D
        (samplePeriodicGrid p u) i j - iteratedDeriv 1 (fun y ↦ u ((i.1 : ℝ) * δx, y))
          ((j.1 : ℝ) * δx)) =O[Filter.atTop] (fun p : ℕ ↦ (1 / (p : ℝ)) ^ 2) := by
  have hu3 : ContDiff ℝ 3 u := hu.of_le (by norm_num)
  obtain ⟨M, _, hM⟩ := exists_bound_iteratedDeriv_sliceY hu3 hperX hperY
  refine isBigO_of_nat_bound (M / 6) fun p hp1 ↦ ?_
  have hp : p ≠ 0 := by omega
  have : NeZero p := ⟨hp⟩
  simp only [hp, ↓reduceDIte]; rw [conv2DSame_derivYStencil2D_eq hperY]
  exact abs_oddAvgDiff_div_sub_deriv_le (hu3.comp (contDiff_const.prodMk contDiff_id))
    (fun z ↦ hM _ z) _ _ (one_div_ne_zero (Nat.cast_ne_zero.mpr hp))

/-- Direct grid-convolution `O((1 / (p : ℝ))²)` consistency of `derivXXStencil2D` as
`p → Filter.atTop` at the grid node tracking `(x₀, y₀) : ℝ × ℝ` (line 239 of `main.tex`). -/
theorem isBigO_conv2DSame_derivXXStencil2D {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 6 u)
    (hperX : ∀ x y : ℝ, u (x + 1, y) = u (x, y)) (hperY : ∀ x y : ℝ, u (x, y + 1) = u (x, y))
    (x₀ y₀ : ℝ) :
    (fun p : ℕ ↦ if hp : p = 0 then (0 : ℝ) else
      have : NeZero p := ⟨hp⟩
      let δx : ℝ := 1 / (p : ℝ); let i := periodicGridIndex p x₀; let j := periodicGridIndex p y₀
      (1 / δx ^ 2) * NeuralNetwork.conv2DSame (p := p) (r := 1) derivXXStencil2D
        (samplePeriodicGrid p u) i j - iteratedDeriv 2 (fun x ↦ u (x, (j.1 : ℝ) * δx))
          ((i.1 : ℝ) * δx)) =O[Filter.atTop] (fun p : ℕ ↦ (1 / (p : ℝ)) ^ 2) := by
  have hu4 : ContDiff ℝ 4 u := hu.of_le (by norm_num)
  obtain ⟨M, _, hM⟩ := exists_bound_iteratedDeriv_sliceX hu4 hperX hperY
  refine isBigO_of_nat_bound (M / 12) fun p hp1 ↦ ?_
  have hp : p ≠ 0 := by omega
  have : NeZero p := ⟨hp⟩
  simp only [hp, ↓reduceDIte]; rw [conv2DSame_derivXXStencil2D_eq hperX]
  exact abs_evenCenteredDiff_one_div_sub_deriv2_le (hu4.comp (contDiff_id.prodMk contDiff_const))
    (fun z ↦ hM z _) _ _ (one_div_ne_zero (Nat.cast_ne_zero.mpr hp))

/-- Direct grid-convolution `O((1 / (p : ℝ))²)` consistency of `derivYYStencil2D` as
`p → Filter.atTop` at the grid node tracking `(x₀, y₀) : ℝ × ℝ` (line 239 of `main.tex`). -/
theorem isBigO_conv2DSame_derivYYStencil2D {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 6 u)
    (hperX : ∀ x y : ℝ, u (x + 1, y) = u (x, y)) (hperY : ∀ x y : ℝ, u (x, y + 1) = u (x, y))
    (x₀ y₀ : ℝ) :
    (fun p : ℕ ↦ if hp : p = 0 then (0 : ℝ) else
      have : NeZero p := ⟨hp⟩
      let δx : ℝ := 1 / (p : ℝ); let i := periodicGridIndex p x₀; let j := periodicGridIndex p y₀
      (1 / δx ^ 2) * NeuralNetwork.conv2DSame (p := p) (r := 1) derivYYStencil2D
        (samplePeriodicGrid p u) i j - iteratedDeriv 2 (fun y ↦ u ((i.1 : ℝ) * δx, y))
          ((j.1 : ℝ) * δx)) =O[Filter.atTop] (fun p : ℕ ↦ (1 / (p : ℝ)) ^ 2) := by
  have hu4 : ContDiff ℝ 4 u := hu.of_le (by norm_num)
  obtain ⟨M, _, hM⟩ := exists_bound_iteratedDeriv_sliceY hu4 hperX hperY
  refine isBigO_of_nat_bound (M / 12) fun p hp1 ↦ ?_
  have hp : p ≠ 0 := by omega
  have : NeZero p := ⟨hp⟩
  simp only [hp, ↓reduceDIte]; rw [conv2DSame_derivYYStencil2D_eq hperY]
  exact abs_evenCenteredDiff_one_div_sub_deriv2_le (hu4.comp (contDiff_const.prodMk contDiff_id))
    (fun z ↦ hM _ z) _ _ (one_div_ne_zero (Nat.cast_ne_zero.mpr hp))

/-- Direct grid-convolution `O((1 / (p : ℝ))²)` consistency of the five-point Laplacian
`laplacianStencil2D` as `p → Filter.atTop` at the grid node tracking `(x₀, y₀) : ℝ × ℝ`
(line 247 of `main.tex`). -/
theorem isBigO_conv2DSame_laplacianStencil2D {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 6 u)
    (hperX : ∀ x y : ℝ, u (x + 1, y) = u (x, y)) (hperY : ∀ x y : ℝ, u (x, y + 1) = u (x, y))
    (x₀ y₀ : ℝ) :
    (fun p : ℕ ↦ if hp : p = 0 then (0 : ℝ) else
      have : NeZero p := ⟨hp⟩
      let δx : ℝ := 1 / (p : ℝ); let i := periodicGridIndex p x₀; let j := periodicGridIndex p y₀
      (1 / δx ^ 2) * NeuralNetwork.conv2DSame (p := p) (r := 1) laplacianStencil2D
        (samplePeriodicGrid p u) i j -
        (iteratedDeriv 2 (fun x ↦ u (x, (j.1 : ℝ) * δx)) ((i.1 : ℝ) * δx) +
          iteratedDeriv 2 (fun y ↦ u ((i.1 : ℝ) * δx, y)) ((j.1 : ℝ) * δx)))
      =O[Filter.atTop] (fun p : ℕ ↦ (1 / (p : ℝ)) ^ 2) := by
  have hu4 : ContDiff ℝ 4 u := hu.of_le (by norm_num)
  obtain ⟨Mx, _, hMx⟩ := exists_bound_iteratedDeriv_sliceX hu4 hperX hperY
  obtain ⟨My, _, hMy⟩ := exists_bound_iteratedDeriv_sliceY hu4 hperX hperY
  refine isBigO_of_nat_bound (Mx / 12 + My / 12) fun p hp1 ↦ ?_
  have hp : p ≠ 0 := by omega
  have : NeZero p := ⟨hp⟩
  simp only [hp, ↓reduceDIte]; rw [conv2DSame_laplacianStencil2D_eq hperX hperY]
  let δx : ℝ := 1 / (p : ℝ)
  let ix : ℝ := ((periodicGridIndex p x₀).1 : ℝ) * δx
  let jy : ℝ := ((periodicGridIndex p y₀).1 : ℝ) * δx
  have hδx : δx ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hp)
  have hbx : |(1 / δx ^ 2) * NumericalAnalysis.evenCenteredDiff 1 δx (fun x ↦ u (x, jy)) ix -
      iteratedDeriv 2 (fun x ↦ u (x, jy)) ix| ≤ (Mx / 12) * δx ^ 2 :=
    abs_evenCenteredDiff_one_div_sub_deriv2_le
      (hu4.comp (contDiff_id.prodMk contDiff_const)) (fun z ↦ hMx z jy) ix δx hδx
  have hby : |(1 / δx ^ 2) * NumericalAnalysis.evenCenteredDiff 1 δx (fun y ↦ u (ix, y)) jy -
      iteratedDeriv 2 (fun y ↦ u (ix, y)) jy| ≤ (My / 12) * δx ^ 2 :=
    abs_evenCenteredDiff_one_div_sub_deriv2_le
      (hu4.comp (contDiff_const.prodMk contDiff_id)) (fun z ↦ hMy ix z) jy δx hδx
  rw [show (1 / δx ^ 2) * NumericalAnalysis.evenCenteredDiff 1 δx (fun x ↦ u (x, jy)) ix +
        (1 / δx ^ 2) * NumericalAnalysis.evenCenteredDiff 1 δx (fun y ↦ u (ix, y)) jy -
      (iteratedDeriv 2 (fun x ↦ u (x, jy)) ix + iteratedDeriv 2 (fun y ↦ u (ix, y)) jy) =
    ((1 / δx ^ 2) * NumericalAnalysis.evenCenteredDiff 1 δx (fun x ↦ u (x, jy)) ix -
      iteratedDeriv 2 (fun x ↦ u (x, jy)) ix) +
    ((1 / δx ^ 2) * NumericalAnalysis.evenCenteredDiff 1 δx (fun y ↦ u (ix, y)) jy -
      iteratedDeriv 2 (fun y ↦ u (ix, y)) jy) by ring]
  exact (abs_add_le _ _).trans (by linarith)

private lemma contDiff_iteratedDeriv_sliceY :
    ∀ (k m : ℕ) {u : ℝ × ℝ → ℝ}, ContDiff ℝ (k + m) u →
      ContDiff ℝ m (fun q : ℝ × ℝ ↦ iteratedDeriv k (fun s ↦ u (q.1, s)) q.2)
  | 0, _, _, hu => by simpa [iteratedDeriv_zero] using hu
  | k + 1, m, u, hu => by
    have hdiff : Differentiable ℝ u := hu.differentiable (by simp)
    have hderiv_eq : ∀ x y : ℝ, deriv (fun s ↦ u (x, s)) y = fderiv ℝ u (x, y) (0, 1) := by
      intro x y
      have hline : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) y :=
        (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
      exact ((hdiff.differentiableAt).hasFDerivAt.comp_hasDerivAt y hline).deriv
    have hcd_fderiv : ContDiff ℝ (k + m) (fun q : ℝ × ℝ ↦ fderiv ℝ u q (0, 1)) :=
      (hu.fderiv_right (by exact_mod_cast (by omega : k + m + 1 ≤ k + 1 + m))).clm_apply
        contDiff_const
    have hfn : (fun q : ℝ × ℝ ↦ iteratedDeriv (k + 1) (fun s ↦ u (q.1, s)) q.2) =
        fun q : ℝ × ℝ ↦ iteratedDeriv k (fun s ↦ fderiv ℝ u (q.1, s) (0, 1)) q.2 := by
      ext ⟨x, y⟩
      rw [iteratedDeriv_succ', show deriv (fun s ↦ u (x, s)) = fun s ↦ fderiv ℝ u (x, s) (0, 1) from
        funext (hderiv_eq x)]
    rw [hfn]
    exact contDiff_iteratedDeriv_sliceY k m hcd_fderiv

private lemma contDiff_iteratedDeriv_sliceYX (k l n : ℕ) {u : ℝ × ℝ → ℝ}
    (hkl : l + k ≤ n) (hu : ContDiff ℝ n u) (y : ℝ) :
    ContDiff ℝ k (fun t : ℝ ↦ iteratedDeriv l (fun s ↦ u (t, s)) y) :=
  (contDiff_iteratedDeriv_sliceY l k (hu.of_le (by exact_mod_cast hkl))).comp
    (contDiff_id.prodMk contDiff_const)

private lemma exists_bound_iteratedDeriv_mixed {k l : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (l + k) u)
    (hperX : ∀ x y : ℝ, u (x + 1, y) = u (x, y))
    (hperY : ∀ x y : ℝ, u (x, y + 1) = u (x, y)) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x y : ℝ, |iteratedDeriv k (fun t ↦ iteratedDeriv l (fun s ↦ u (t, s)) y) x| ≤ M := by
  let w : ℝ × ℝ → ℝ := fun q ↦ iteratedDeriv l (fun s ↦ u (q.1, s)) q.2
  have hw_cd : ContDiff ℝ k w := contDiff_iteratedDeriv_sliceY l k hu
  have hw_perX : ∀ x y : ℝ, w (x + 1, y) = w (x, y) := fun x y ↦ by
    simp only [w, show (fun s ↦ u (x + 1, s)) = fun s ↦ u (x, s) from funext fun s ↦ hperX x s]
  have hw_perY : ∀ x y : ℝ, w (x, y + 1) = w (x, y) := fun x y ↦ by
    have h1 := congrFun (iteratedDeriv_comp_add_const l (fun s ↦ u (x, s)) 1) y
    have h2 : (fun s : ℝ ↦ u (x, s + 1)) = fun s ↦ u (x, s) := funext fun s ↦ hperY x s
    simpa [w, h2] using h1.symm
  exact exists_bound_iteratedDeriv_sliceX hw_cd hw_perX hw_perY

private lemma iteratedDeriv_mixedDiff_eq {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (x h : ℝ) {k : ℕ} (hk : k ≤ 3) (z : ℝ) :
    iteratedDeriv k (fun s ↦ (2 * h)⁻¹ * (u (x + h, s) - u (x - h, s))) z =
      (2 * h)⁻¹ * (iteratedDeriv k (fun s ↦ u (x + h, s)) z -
        iteratedDeriv k (fun s ↦ u (x - h, s)) z) := by
  have h1 : ContDiffAt ℝ k (fun s ↦ u (x + h, s)) z :=
    ((hu.of_le (by exact_mod_cast hk)).comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have h2 : ContDiffAt ℝ k (fun s ↦ u (x - h, s)) z :=
    ((hu.of_le (by exact_mod_cast hk)).comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  rw [iteratedDeriv_const_mul _ (h1.sub h2)]
  congr 1
  exact iteratedDeriv_sub h1 h2

private lemma abs_iteratedDeriv3_mixedDiff_le {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    {M₁ : ℝ}
    (hM₁ : ∀ x y : ℝ, |iteratedDeriv 1 (fun t ↦ iteratedDeriv 3 (fun s ↦ u (t, s)) y) x| ≤ M₁)
    (x h z : ℝ) (hh : h ≠ 0) :
    |iteratedDeriv 3 (fun s ↦ (2 * h)⁻¹ * (u (x + h, s) - u (x - h, s))) z| ≤ M₁ := by
  rw [iteratedDeriv_mixedDiff_eq (hu.of_le (by norm_num)) x h (by omega) z]
  have hφ : ContDiff ℝ 1 (fun t : ℝ ↦ iteratedDeriv 3 (fun s ↦ u (t, s)) z) :=
    contDiff_iteratedDeriv_sliceYX 1 3 4 le_rfl hu z
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun t : ℝ ↦ iteratedDeriv 3 (fun s ↦ u (t, s)) z) (s := Set.univ)
    (fun t _ ↦ (hφ.differentiable (by simp)).differentiableAt)
    (fun t _ ↦ by simpa [Real.norm_eq_abs, iteratedDeriv_one] using hM₁ t z)
    convex_univ (Set.mem_univ (x - h)) (Set.mem_univ (x + h))
  simp only [Real.norm_eq_abs] at hmvt
  have h2h : |(x + h) - (x - h)| = 2 * |h| := by
    rw [show (x + h) - (x - h) = 2 * h by ring, abs_mul, abs_of_pos (by positivity)]
  rw [h2h] at hmvt
  rw [abs_mul, abs_inv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  have h2h_pos : 0 < 2 * |h| := mul_pos (by positivity) (abs_pos.mpr hh)
  calc (2 * |h|)⁻¹ * |iteratedDeriv 3 (fun s ↦ u (x + h, s)) z -
        iteratedDeriv 3 (fun s ↦ u (x - h, s)) z|
      ≤ (2 * |h|)⁻¹ * (M₁ * (2 * |h|)) :=
        mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (le_of_lt h2h_pos))
    _ = M₁ := by field_simp [ne_of_gt h2h_pos]

private lemma abs_mixedCenteredDiff_div_sub_deriv_le {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    {M₁ M₂ : ℝ}
    (hM₁ : ∀ x y : ℝ, |iteratedDeriv 1 (fun t ↦ iteratedDeriv 3 (fun s ↦ u (t, s)) y) x| ≤ M₁)
    (hM₂ : ∀ x y : ℝ, |iteratedDeriv 3 (fun t ↦ iteratedDeriv 1 (fun s ↦ u (t, s)) y) x| ≤ M₂)
    (x y h : ℝ) (hh : h ≠ 0) :
    |(u (x + h, y + h) - u (x + h, y - h) - u (x - h, y + h) + u (x - h, y - h)) / (4 * h ^ 2) -
        iteratedDeriv 1 (fun t ↦ iteratedDeriv 1 (fun s ↦ u (t, s)) y) x| ≤
      ((M₁ + M₂) / 6) * h ^ 2 := by
  let f : ℝ → ℝ := fun s ↦ (2 * h)⁻¹ * (u (x + h, s) - u (x - h, s))
  have halg : (u (x + h, y + h) - u (x + h, y - h) - u (x - h, y + h) + u (x - h, y - h)) /
      (4 * h ^ 2) = (1 / h) * NumericalAnalysis.oddAvgDiff h f y := by
    simp only [f, NumericalAnalysis.oddAvgDiff_def, smul_eq_mul]; field_simp [hh]; ring
  have hu3 : ContDiff ℝ 3 u := hu.of_le (by norm_num)
  have hf3 : ContDiff ℝ 3 f := contDiff_const.mul
    ((hu3.comp (contDiff_const.prodMk contDiff_id)).sub
      (hu3.comp (contDiff_const.prodMk contDiff_id)))
  have hf1_eq : iteratedDeriv 1 f y =
      (1 / h) * NumericalAnalysis.oddAvgDiff h
        (fun t ↦ iteratedDeriv 1 (fun s ↦ u (t, s)) y) x := by
    rw [iteratedDeriv_mixedDiff_eq hu3 x h (by omega) y, NumericalAnalysis.oddAvgDiff_def,
      smul_eq_mul]
    field_simp [hh]
  have hb1 : |(1 / h) * NumericalAnalysis.oddAvgDiff h f y - iteratedDeriv 1 f y| ≤
      (M₁ / 6) * h ^ 2 :=
    abs_oddAvgDiff_div_sub_deriv_le hf3 (fun z ↦ abs_iteratedDeriv3_mixedDiff_le hu hM₁ x h z hh)
      y h hh
  have hv3 : ContDiff ℝ 3 (fun t ↦ iteratedDeriv 1 (fun s ↦ u (t, s)) y) :=
    contDiff_iteratedDeriv_sliceYX 3 1 4 le_rfl hu y
  have hb2 : |(1 / h) * NumericalAnalysis.oddAvgDiff h
        (fun t ↦ iteratedDeriv 1 (fun s ↦ u (t, s)) y) x -
      iteratedDeriv 1 (fun t ↦ iteratedDeriv 1 (fun s ↦ u (t, s)) y) x| ≤ (M₂ / 6) * h ^ 2 :=
    abs_oddAvgDiff_div_sub_deriv_le hv3 (fun t ↦ hM₂ t y) x h hh
  rw [halg, show (1 / h) * NumericalAnalysis.oddAvgDiff h f y -
      iteratedDeriv 1 (fun t ↦ iteratedDeriv 1 (fun s ↦ u (t, s)) y) x =
    ((1 / h) * NumericalAnalysis.oddAvgDiff h f y - iteratedDeriv 1 f y) +
    ((1 / h) * NumericalAnalysis.oddAvgDiff h (fun t ↦ iteratedDeriv 1 (fun s ↦ u (t, s)) y) x -
      iteratedDeriv 1 (fun t ↦ iteratedDeriv 1 (fun s ↦ u (t, s)) y) x) by rw [hf1_eq]; ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- Direct grid-convolution `O((1 / (p : ℝ))²)` consistency of the mixed partial derivative
stencil `derivXYStencil2D` as `p → Filter.atTop` at the grid node tracking `(x₀, y₀) : ℝ × ℝ`
(line 249 of `main.tex`). -/
theorem isBigO_conv2DSame_derivXYStencil2D {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 6 u)
    (hperX : ∀ x y : ℝ, u (x + 1, y) = u (x, y)) (hperY : ∀ x y : ℝ, u (x, y + 1) = u (x, y))
    (x₀ y₀ : ℝ) :
    (fun p : ℕ ↦ if hp : p = 0 then (0 : ℝ) else
      have : NeZero p := ⟨hp⟩
      let δx : ℝ := 1 / (p : ℝ); let i := periodicGridIndex p x₀; let j := periodicGridIndex p y₀
      (1 / δx ^ 2) * NeuralNetwork.conv2DSame (p := p) (r := 1) derivXYStencil2D
        (samplePeriodicGrid p u) i j -
        iteratedDeriv 1 (fun x ↦ iteratedDeriv 1 (fun y ↦ u (x, y)) ((j.1 : ℝ) * δx))
          ((i.1 : ℝ) * δx)) =O[Filter.atTop] (fun p : ℕ ↦ (1 / (p : ℝ)) ^ 2) := by
  have hu4 : ContDiff ℝ 4 u := hu.of_le (by norm_num)
  obtain ⟨M₁, _, hM₁⟩ := exists_bound_iteratedDeriv_mixed (k := 1) (l := 3) hu4 hperX hperY
  obtain ⟨M₂, _, hM₂⟩ := exists_bound_iteratedDeriv_mixed (k := 3) (l := 1) hu4 hperX hperY
  refine isBigO_of_nat_bound ((M₁ + M₂) / 6) fun p hp1 ↦ ?_
  have hp : p ≠ 0 := by omega
  have : NeZero p := ⟨hp⟩
  simp only [hp, ↓reduceDIte]; rw [conv2DSame_derivXYStencil2D_eq hperX hperY]
  exact abs_mixedCenteredDiff_div_sub_deriv_le hu4 hM₁ hM₂ _ _ _
    (one_div_ne_zero (Nat.cast_ne_zero.mpr hp))

end Papers.arxiv_2305_00723
