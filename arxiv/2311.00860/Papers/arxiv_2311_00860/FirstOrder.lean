module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuangdai Leng, Mallikarjun Shankar, Jeyan
   Thiyagalingam, "Zero Coordinate Shift: Whetted Automatic Differentiation for Physics-informed
   Operator Learning", arXiv:2311.00860 (v3), https://arxiv.org/abs/2311.00860v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00860.Defs

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# First-Order Zero Coordinate Shift and Baseline Automatic Differentiation

Formalization of Section 2.2 and the first-order Zero Coordinate Shift (ZCS)
results of Section 2.3 from Leng, Shankar, and Thiyagalingam (2023).

## Main declarations

* `Papers.arxiv_2311_00860.pinn_deriv_eq_deriv_sum`,
  `Papers.arxiv_2311_00860.pinn_fderiv_eq_fderiv_sum`, and
  `Papers.arxiv_2311_00860.pinn_iteratedDeriv_eq_iteratedDeriv_sum`: PINN reverse-mode
  scalar-sum identities (`eq:pinn`) and their higher-order extensions.
* `Papers.arxiv_2311_00860.pinoEval_unique_eq_pinnEval` and
  `Papers.arxiv_2311_00860.zcsOmega_unique`: degeneration of PINO and ZCS to PINNs when
  the parameter index type is a singleton (`[Unique ιp]`).
* `Papers.arxiv_2311_00860.pino_loop_deriv_eq`,
  `Papers.arxiv_2311_00860.pino_loop_fderiv_eq`, and
  `Papers.arxiv_2311_00860.pino_loop_iteratedDeriv_eq`: function-loop PINO reverse-mode
  identities (`eq:loop`).
* `Papers.arxiv_2311_00860.upscaleParam`, `Papers.arxiv_2311_00860.upscaleCoord`,
  `Papers.arxiv_2311_00860.pino_dataVect_deriv_eq`, and
  `Papers.arxiv_2311_00860.pino_dataVect_fderiv_eq`: data-vectorisation upscaling and
  reverse-mode identities (`eq:dvec`).
* `Papers.arxiv_2311_00860.zcs_symmetry_step`,
  `Papers.arxiv_2311_00860.zcs_symmetry_step_fderiv`,
  `Papers.arxiv_2311_00860.zcs_first_order_deriv`,
  `Papers.arxiv_2311_00860.zcs_first_order_fderiv`, and
  `Papers.arxiv_2311_00860.zcs_tendsto_slope_zero_two_points`: step-by-step chain and
  first-order ZCS equivalence (`eq:zcs`), together with shared-increment slope limits.
* `Papers.arxiv_2311_00860.deriv_zcsOmega_eq_sum`,
  `Papers.arxiv_2311_00860.fderiv_zcsOmega_eq_sum`,
  `Papers.arxiv_2311_00860.zcs_reverse_mode_deriv`, and
  `Papers.arxiv_2311_00860.zcs_reverse_mode_fderiv`: reverse-mode ZCS factorization (`eq:zcs_a`)
  for arbitrary dummy adjoint weights `a`.

## Source correspondence

* Section 2.2 (`\label{sec:ad}`, `eq:pinn`, `eq:pino`, `eq:loop`, `eq:dvec`),
  `main.tex` lines 187–225.
* Section 2.3 (`\label{sec:method}`, `eq:z`, `eq:zcs`, `fig:zcs`, `eq:aij`, `eq:zcs_a`),
  `main.tex` lines 227–272.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_00860

section PINNReverseMode

variable {ι : Type*} {𝕜 E F : Type*}

/-- Updating the `j`-th collocation coordinate in `pinnEval` recovers `f`. -/
lemma pinnEval_update_self [DecidableEq ι] (f : E → F) (x : ι → E) (j : ι) (ξ : E) :
    pinnEval f (Function.update x j ξ) j = f ξ := by
  simp

/-- Updating the `j`-th collocation coordinate splits `pinnSumField` into `f ξ` plus a sum
over `k ≠ j` that is constant in `ξ`. -/
lemma pinnSumField_update_eq [Fintype ι] [DecidableEq ι] [AddCommMonoid F]
    (f : E → F) (x : ι → E) (j : ι) (ξ : E) :
    pinnSumField f (Function.update x j ξ) =
      f ξ + ∑ k ∈ Finset.univ.erase j, f (x k) := by
  simp only [pinnSumField_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- Exact `HasDerivAt` equivalence between the PINN scalar sum and the `j`-th output, requiring
no differentiability at collocation points `k ≠ j`. -/
theorem pinn_hasDerivAt_iff [Fintype ι] [DecidableEq ι] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : 𝕜 → F) (x : ι → 𝕜) (j : ι) (f' : F) (ξ : 𝕜) :
    HasDerivAt (fun τ ↦ pinnSumField f (Function.update x j τ)) f' ξ ↔ HasDerivAt f f' ξ := by
  simp_rw [pinnSumField_update_eq, hasDerivAt_add_const_iff]

/-- PINN reverse-mode `HasDerivAt` identity: differentiating the scalar sum with respect to
`x_j` yields the derivative of `f` at `x_j`. -/
theorem pinn_hasDerivAt_of_hasDerivAt [Fintype ι] [DecidableEq ι] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : 𝕜 → F) (x : ι → 𝕜) (j : ι) (f' : F) (hf : HasDerivAt f f' (x j)) :
    HasDerivAt (fun ξ ↦ pinnSumField f (Function.update x j ξ)) f' (x j) :=
  (pinn_hasDerivAt_iff f x j f' (x j)).mpr hf

/-- PINN reverse-mode scalar-sum derivative identity: differentiating `pinnSumField` with respect
to `x_j` equals `deriv f (x j)` with no assumptions on `k ≠ j`. -/
theorem pinn_deriv_eq_deriv_sum [Fintype ι] [DecidableEq ι] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : 𝕜 → F) (x : ι → 𝕜) (j : ι) :
    deriv (fun ξ ↦ pinnSumField f (Function.update x j ξ)) (x j) = deriv f (x j) := by
  simp_rw [pinnSumField_update_eq, deriv_add_const]

/-- PINN reverse-mode derivative equivalence between the pointwise output `u_j` and the scalar
sum `∑_k u_k` with respect to `x_j`. -/
theorem pinn_deriv_eval_eq_deriv_sum [Fintype ι] [DecidableEq ι] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : 𝕜 → F) (x : ι → 𝕜) (j : ι) :
    deriv (fun ξ ↦ pinnEval f (Function.update x j ξ) j) (x j) =
      deriv (fun ξ ↦ pinnSumField f (Function.update x j ξ)) (x j) := by
  simp_rw [pinnEval_update_self, pinn_deriv_eq_deriv_sum]

/-- Exact `HasFDerivAt` equivalence between the PINN scalar sum and the `j`-th output on normed
spaces. -/
theorem pinn_hasFDerivAt_iff [Fintype ι] [DecidableEq ι] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) (x : ι → E) (j : ι) (f' : E →L[𝕜] F) (ξ : E) :
    HasFDerivAt (fun τ ↦ pinnSumField f (Function.update x j τ)) f' ξ ↔ HasFDerivAt f f' ξ := by
  simp_rw [pinnSumField_update_eq, hasFDerivAt_add_const_iff]

/-- PINN reverse-mode `HasFDerivAt` identity on normed spaces. -/
theorem pinn_hasFDerivAt_of_hasFDerivAt [Fintype ι] [DecidableEq ι] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) (x : ι → E) (j : ι) (f' : E →L[𝕜] F) (hf : HasFDerivAt f f' (x j)) :
    HasFDerivAt (fun ξ ↦ pinnSumField f (Function.update x j ξ)) f' (x j) :=
  (pinn_hasFDerivAt_iff f x j f' (x j)).mpr hf

/-- PINN reverse-mode Fréchet derivative identity on normed spaces. -/
theorem pinn_fderiv_eq_fderiv_sum [Fintype ι] [DecidableEq ι] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) (x : ι → E) (j : ι) :
    fderiv 𝕜 (fun ξ ↦ pinnSumField f (Function.update x j ξ)) (x j) = fderiv 𝕜 f (x j) := by
  simp_rw [pinnSumField_update_eq, fderiv_add_const]

/-- PINN reverse-mode Fréchet derivative equivalence between the pointwise output and the scalar
sum on normed spaces. -/
theorem pinn_fderiv_eval_eq_fderiv_sum [Fintype ι] [DecidableEq ι] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) (x : ι → E) (j : ι) :
    fderiv 𝕜 (fun ξ ↦ pinnEval f (Function.update x j ξ) j) (x j) =
      fderiv 𝕜 (fun ξ ↦ pinnSumField f (Function.update x j ξ)) (x j) := by
  simp_rw [pinnEval_update_self, pinn_fderiv_eq_fderiv_sum]

/-- Higher-order PINN scalar-sum identity for derivative order `n ≥ 1`. The guard `1 ≤ n` is
necessary because at order `n = 0` the sum adds the remaining `k ≠ j` values. -/
theorem pinn_iteratedDeriv_eq_iteratedDeriv_sum [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : 𝕜 → F) (x : ι → 𝕜) (j : ι) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (fun ξ ↦ pinnSumField f (Function.update x j ξ)) (x j) =
      iteratedDeriv n f (x j) := by
  simp_rw [pinnSumField_update_eq, add_comm (f _)]
  exact iteratedDeriv_const_add (Nat.succ_le_iff.mp hn) _

/-- Higher-order PINN derivative equivalence between `u_j` and the scalar sum for `n ≥ 1`. -/
theorem pinn_iteratedDeriv_eval_eq_iteratedDeriv_sum [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : 𝕜 → F) (x : ι → 𝕜) (j : ι) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (fun ξ ↦ pinnEval f (Function.update x j ξ) j) (x j) =
      iteratedDeriv n (fun ξ ↦ pinnSumField f (Function.update x j ξ)) (x j) := by
  simp_rw [pinnEval_update_self, pinn_iteratedDeriv_eq_iteratedDeriv_sum f x j hn]

end PINNReverseMode

section PINODegenerationAndBaselines

variable {ιp ιx : Type*} {𝕜 P E F R : Type*}

/-- When the parameter dimension is a singleton (`Unique ιp`), the PINO forward pass degenerates
to a PINN forward pass for the single parameter `p default`. -/
theorem pinoEval_unique_eq_pinnEval [Unique ιp]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (i : ιp) (j : ιx) :
    pinoEval f p x i j = pinnEval (f (p default)) x j := by
  simp [Unique.eq_default i]

/-- When the parameter dimension is a singleton (`Unique ιp`), the PINO loop sum coincides with
the PINN scalar sum. -/
theorem pinoLoopSumField_unique_eq_pinnSumField [Unique ιp] [Fintype ιx] [AddCommMonoid F]
    (f : P → E → F) (p : ιp → P) (i : ιp) (x : ιx → E) :
    pinoLoopSumField f p i x = pinnSumField (f (p default)) x := by
  simp [Unique.eq_default i]

/-- When `[Unique ιp]`, the scalarized ZCS root `ω` collapses to a single-parameter weighted sum
over collocation points. -/
theorem zcsOmega_unique [Unique ιp] [Fintype ιp] [Fintype ιx]
    [Add E] [Semiring R] [AddCommMonoid F] [Module R F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (a : ιp × ιx → R) (z : E) :
    zcsOmega f p x a z = ∑ j : ιx, a (default, j) • zcsShiftField f p x default j z := by
  simp only [zcsOmega_apply, zcsShiftField_apply, Fintype.sum_prod_type, Fintype.sum_unique]

/-- With unit weights and `[Unique ιp]`, `zcsOmega` specializes to the shifted PINN sum field. -/
theorem zcsOmega_unique_ones [Unique ιp] [Fintype ιp] [Fintype ιx]
    [Add E] [Semiring R] [AddCommMonoid F] [Module R F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (z : E) :
    zcsOmega f p x (fun _ ↦ (1 : R)) z = pinnSumField (f (p default)) (fun j ↦ x j + z) := by
  rw [zcsOmega_unique]
  simp

/-- The per-parameter loop sum `pinoLoopSumField` is definitionally the PINN sum field applied to
`f (p i)`. -/
lemma pinoLoopSumField_eq_pinnSumField [Fintype ιx] [AddCommMonoid F]
    (f : P → E → F) (p : ιp → P) (i : ιp) (x : ιx → E) :
    pinoLoopSumField f p i x = pinnSumField (f (p i)) x := by
  simp only [pinoLoopSumField_apply, pinnSumField_apply]

/-- Function-loop PINO reverse-mode derivative identity: differentiating the per-parameter sum
with respect to `x_j` yields `deriv (f (p i)) (x j)`. -/
theorem pino_loop_deriv_eq [Fintype ιx] [DecidableEq ιx] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (i : ιp) (x : ιx → 𝕜) (j : ιx) :
    deriv (fun ξ ↦ pinoLoopSumField f p i (Function.update x j ξ)) (x j) =
      deriv (f (p i)) (x j) := by
  simp_rw [pinoLoopSumField_eq_pinnSumField]
  exact pinn_deriv_eq_deriv_sum (f (p i)) x j

/-- Function-loop PINO derivative equivalence between `u_{ij}` and `∑_k u_{ik}`. -/
theorem pino_loop_deriv_eval_eq [Fintype ιx] [DecidableEq ιx] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (i : ιp) (x : ιx → 𝕜) (j : ιx) :
    deriv (fun ξ ↦ pinoEval f p (Function.update x j ξ) i j) (x j) =
      deriv (fun ξ ↦ pinoLoopSumField f p i (Function.update x j ξ)) (x j) := by
  rw [pino_loop_deriv_eq]
  simp

/-- Function-loop PINO reverse-mode Fréchet derivative identity on normed spaces. -/
theorem pino_loop_fderiv_eq [Fintype ιx] [DecidableEq ιx] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → E → F) (p : ιp → P) (i : ιp) (x : ιx → E) (j : ιx) :
    fderiv 𝕜 (fun ξ ↦ pinoLoopSumField f p i (Function.update x j ξ)) (x j) =
      fderiv 𝕜 (f (p i)) (x j) := by
  simp_rw [pinoLoopSumField_eq_pinnSumField]
  exact pinn_fderiv_eq_fderiv_sum (f (p i)) x j

/-- Higher-order function-loop PINO reverse-mode identity for `n ≥ 1`. -/
theorem pino_loop_iteratedDeriv_eq [Fintype ιx] [DecidableEq ιx] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (i : ιp) (x : ιx → 𝕜) (j : ιx) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (fun ξ ↦ pinoLoopSumField f p i (Function.update x j ξ)) (x j) =
      iteratedDeriv n (f (p i)) (x j) := by
  simp_rw [pinoLoopSumField_eq_pinnSumField]
  exact pinn_iteratedDeriv_eq_iteratedDeriv_sum (f (p i)) x j hn

/-- Upscaled parameter map `p̂_{ij} = p_i` used in data-vectorised PINO differentiation. -/
def upscaleParam (p : ιp → P) (ij : ιp × ιx) : P :=
  p ij.1

@[simp]
lemma upscaleParam_apply (p : ιp → P) (ij : ιp × ιx) :
    upscaleParam p ij = p ij.1 := by rfl

lemma upscaleParam_def (p : ιp → P) :
    upscaleParam p = fun ij : ιp × ιx ↦ p ij.1 := by rfl

/-- Upscaled coordinate map `x̂_{ij} = x_j` used in data-vectorised PINO differentiation. -/
def upscaleCoord (x : ιx → E) (ij : ιp × ιx) : E :=
  x ij.2

@[simp]
lemma upscaleCoord_apply (x : ιx → E) (ij : ιp × ιx) :
    upscaleCoord x ij = x ij.2 := by rfl

lemma upscaleCoord_def (x : ιx → E) :
    upscaleCoord x = fun ij : ιp × ιx ↦ x ij.2 := by rfl

/-- Upscaling `(p_i, x_j)` to `(p̂_{ij}, x̂_{ij})` preserves the PINO forward evaluation. -/
lemma pinoDataVect_eval_eq (f : P → E → F) (p : ιp → P) (x : ιx → E) (i : ιp) (j : ιx) :
    f (upscaleParam p (i, j)) (upscaleCoord x (i, j)) = pinoEval f p x i j := by
  simp

/-- Updating the `(i, j)`-th upscaled coordinate decomposes `pinoDataVectSumField` into
`f (p i) ξ` plus a constant sum over the remaining pairs. -/
lemma pinoDataVectSumField_update_eq [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] [AddCommMonoid F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (i : ιp) (j : ιx) (ξ : E) :
    pinoDataVectSumField f p (Function.update (upscaleCoord x) (i, j) ξ) =
      f (p i) ξ + ∑ k ∈ Finset.univ.erase (i, j), f (p k.1) (x k.2) := by
  simp only [pinoDataVectSumField_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j)), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), upscaleCoord_apply]

/-- Data-vectorised PINO reverse-mode derivative identity: differentiating the upscaled total
sum at `(i, j)` recovers `deriv (f (p i)) (x j)`. -/
theorem pino_dataVect_deriv_eq [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (x : ιx → 𝕜) (i : ιp) (j : ιx) :
    deriv (fun ξ ↦ pinoDataVectSumField f p (Function.update (upscaleCoord x) (i, j) ξ))
        (x j) =
      deriv (f (p i)) (x j) := by
  simp_rw [pinoDataVectSumField_update_eq, deriv_add_const]

/-- Data-vectorised PINO reverse-mode Fréchet derivative identity on normed spaces. -/
theorem pino_dataVect_fderiv_eq [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (i : ιp) (j : ιx) :
    fderiv 𝕜 (fun ξ ↦ pinoDataVectSumField f p (Function.update (upscaleCoord x) (i, j) ξ))
        (x j) =
      fderiv 𝕜 (f (p i)) (x j) := by
  simp_rw [pinoDataVectSumField_update_eq, fderiv_add_const]

/-- Higher-order data-vectorised PINO reverse-mode identity for `n ≥ 1`. -/
theorem pino_dataVect_iteratedDeriv_eq [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (x : ιx → 𝕜) (i : ιp) (j : ιx) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n
        (fun ξ ↦ pinoDataVectSumField f p (Function.update (upscaleCoord x) (i, j) ξ)) (x j) =
      iteratedDeriv n (f (p i)) (x j) := by
  simp_rw [pinoDataVectSumField_update_eq, add_comm (f (p i) _)]
  exact iteratedDeriv_const_add (Nat.succ_le_iff.mp hn) _

end PINODegenerationAndBaselines

section ZCSFirstOrder

open Filter
open scoped Topology

variable {ιp ιx : Type*} {𝕜 P E F : Type*}

/-- Introducing a zero coordinate shift `z = 0` leaves the derivative w.r.t. `x` unchanged. -/
private lemma zcs_shift_zero_step_deriv [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (x : ιx → 𝕜) (i : ιp) (j : ιx) :
    deriv (fun ξ ↦ f (p i) (ξ + 0)) (x j) = deriv (f (p i)) (x j) := by
  simp

/-- Introducing a zero coordinate shift `z = 0` leaves the Fréchet derivative w.r.t. `x`
unchanged. -/
private lemma zcs_shift_zero_step_fderiv [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (i : ιp) (j : ιx) :
    fderiv 𝕜 (fun ξ ↦ f (p i) (ξ + 0)) (x j) = fderiv 𝕜 (f (p i)) (x j) := by
  simp

/-- Symmetry step (`*`) of ZCS: differentiating `f (p i) (x + z)` with respect to `x` at `x₀`
equals differentiating it with respect to `z` at `z`. -/
theorem zcs_symmetry_step [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (i : ιp) (x₀ z : 𝕜) :
    deriv (fun ξ ↦ f (p i) (ξ + z)) x₀ = deriv (fun ζ ↦ f (p i) (x₀ + ζ)) z := by
  rw [deriv_comp_add_const, deriv_comp_const_add]

/-- Fréchet derivative version of the ZCS symmetry step (`*`) on general normed spaces. -/
theorem zcs_symmetry_step_fderiv [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → E → F) (p : ιp → P) (i : ιp) (x₀ z : E) :
    fderiv 𝕜 (fun ξ ↦ f (p i) (ξ + z)) x₀ = fderiv 𝕜 (fun ζ ↦ f (p i) (x₀ + ζ)) z := by
  rw [fderiv_comp_add_right, fderiv_comp_add_left]

/-- Evaluation step (`†`) of ZCS: evaluating `x = x_j` before or after differentiating w.r.t. `z`
gives the derivative of `zcsShiftField` at `z = 0`. -/
lemma zcs_eval_comm_step_deriv [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (x : ιx → 𝕜) (i : ιp) (j : ιx) :
    (fun x₀ ↦ deriv (fun ζ ↦ f (p i) (x₀ + ζ)) 0) (x j) =
      deriv (zcsShiftField f p x i j) 0 := by
  simp only [zcsShiftField_def]

/-- Fréchet derivative version of the ZCS evaluation step (`†`). -/
lemma zcs_eval_comm_step_fderiv [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (i : ιp) (j : ιx) :
    (fun x₀ ↦ fderiv 𝕜 (fun ζ ↦ f (p i) (x₀ + ζ)) 0) (x j) =
      fderiv 𝕜 (zcsShiftField f p x i j) 0 := by
  simp only [zcsShiftField_def]

/-- Differentiability of `zcsShiftField` at `z` is equivalent to differentiability of `f (p i)`
at the shifted coordinate `x_j + z`. -/
lemma differentiableAt_zcsShiftField_iff [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (i : ιp) (j : ιx) (z : E) :
    DifferentiableAt 𝕜 (zcsShiftField f p x i j) z ↔ DifferentiableAt 𝕜 (f (p i)) (x j + z) := by
  rw [zcsShiftField_def, differentiableAt_comp_add_left]

/-- `HasDerivAt` equivalence for the ZCS shifted field at `z = 0`. -/
theorem hasDerivAt_zcsShiftField_zero_iff [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (x : ιx → 𝕜) (i : ιp) (j : ιx) (f' : F) :
    HasDerivAt (zcsShiftField f p x i j) f' 0 ↔ HasDerivAt (f (p i)) f' (x j) := by
  rw [zcsShiftField_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : HasDerivAt (fun ζ ↦ f (p i) (x j + ζ)) f' (x j + -x j) := by
      simpa [add_neg_cancel] using h
    simpa [add_neg_cancel_left] using h'.comp_add_const (x j) (-x j)
  · have h' : HasDerivAt (f (p i)) f' (x j + 0) := by simpa [add_zero] using h
    exact h'.comp_const_add (x j) 0

/-- First-order ZCS equivalence in `HasDerivAt` form. -/
theorem hasDerivAt_zcsShiftField_zero [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (x : ιx → 𝕜) (i : ιp) (j : ιx) (f' : F)
    (hf : HasDerivAt (f (p i)) f' (x j)) :
    HasDerivAt (zcsShiftField f p x i j) f' 0 :=
  (hasDerivAt_zcsShiftField_zero_iff f p x i j f').mpr hf

/-- `HasFDerivAt` equivalence for the ZCS shifted field at `z = 0`. -/
theorem hasFDerivAt_zcsShiftField_zero_iff [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (i : ιp) (j : ιx) (f' : E →L[𝕜] F) :
    HasFDerivAt (zcsShiftField f p x i j) f' 0 ↔ HasFDerivAt (f (p i)) f' (x j) := by
  rw [zcsShiftField_def, hasFDerivAt_comp_add_left (x j), add_zero]

/-- First-order ZCS equivalence in `HasFDerivAt` form on general normed spaces. -/
theorem hasFDerivAt_zcsShiftField_zero [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (i : ιp) (j : ιx) (f' : E →L[𝕜] F)
    (hf : HasFDerivAt (f (p i)) f' (x j)) :
    HasFDerivAt (zcsShiftField f p x i j) f' 0 :=
  (hasFDerivAt_zcsShiftField_zero_iff f p x i j f').mpr hf

/-- Central first-order ZCS equivalence (`eq:zcs`): differentiating the shifted field
`v_{ij}(z) = f(p_i, x_j + z)` at `z = 0` equals `deriv (f (p i)) (x j)`. The proof follows
each step of the translation, symmetry, and evaluation chain. -/
theorem zcs_first_order_deriv [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (x : ιx → 𝕜) (i : ιp) (j : ιx) :
    deriv (zcsShiftField f p x i j) 0 = deriv (f (p i)) (x j) := by
  calc
    deriv (zcsShiftField f p x i j) 0
        = (fun x₀ ↦ deriv (fun ζ ↦ f (p i) (x₀ + ζ)) 0) (x j) :=
          (zcs_eval_comm_step_deriv f p x i j).symm
    _ = deriv (fun ξ ↦ f (p i) (ξ + 0)) (x j) :=
          (zcs_symmetry_step f p i (x j) 0).symm
    _ = deriv (f (p i)) (x j) :=
          zcs_shift_zero_step_deriv f p x i j

/-- Equivalence between differentiating `pinoEval` w.r.t. `x_j` and differentiating
`zcsShiftField` w.r.t. `z` at `0`. -/
theorem zcs_first_order_deriv_eq_pinoEval [DecidableEq ιx] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (x : ιx → 𝕜) (i : ιp) (j : ιx) :
    deriv (fun ξ ↦ pinoEval f p (Function.update x j ξ) i j) (x j) =
      deriv (zcsShiftField f p x i j) 0 := by
  simp only [pinoEval_apply, Function.update_self]
  exact (zcs_first_order_deriv f p x i j).symm

/-- Fréchet derivative version of the central first-order ZCS equivalence on general normed
spaces. -/
theorem zcs_first_order_fderiv [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (i : ιp) (j : ιx) :
    fderiv 𝕜 (zcsShiftField f p x i j) 0 = fderiv 𝕜 (f (p i)) (x j) := by
  calc
    fderiv 𝕜 (zcsShiftField f p x i j) 0
        = (fun x₀ ↦ fderiv 𝕜 (fun ζ ↦ f (p i) (x₀ + ζ)) 0) (x j) :=
          (zcs_eval_comm_step_fderiv f p x i j).symm
    _ = fderiv 𝕜 (fun ξ ↦ f (p i) (ξ + 0)) (x j) :=
          (zcs_symmetry_step_fderiv f p i (x j) 0).symm
    _ = fderiv 𝕜 (f (p i)) (x j) :=
          zcs_shift_zero_step_fderiv f p x i j

/-- Difference-quotient limit perspective on ZCS: the slope of `f (p i)` at
`x_j` along a punctured zero shift `Δz → 0` converges to `deriv (f (p i)) (x j)`. -/
theorem zcs_tendsto_slope_zero [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (x : ιx → 𝕜) (i : ιp) (j : ιx)
    (hf : DifferentiableAt 𝕜 (f (p i)) (x j)) :
    Tendsto (fun Δz : 𝕜 ↦ Δz⁻¹ • (f (p i) (x j + Δz) - f (p i) (x j)))
      (𝓝[≠] 0) (𝓝 (deriv (f (p i)) (x j))) :=
  hasDerivAt_iff_tendsto_slope_zero.mp hf.hasDerivAt

/-- Difference-quotient limit in terms of `zcsShiftField` at `z = 0`. -/
theorem zcs_tendsto_slope_zero_shift [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (x : ιx → 𝕜) (i : ιp) (j : ιx)
    (hf : DifferentiableAt 𝕜 (f (p i)) (x j)) :
    Tendsto (fun Δz : 𝕜 ↦ Δz⁻¹ • (zcsShiftField f p x i j Δz - zcsShiftField f p x i j 0))
      (𝓝[≠] 0) (𝓝 (deriv (f (p i)) (x j))) := by
  simpa only [zcsShiftField_apply, add_zero] using zcs_tendsto_slope_zero f p x i j hf

/-- Simultaneous two-point limit perspective: two distinct evaluations
share a single infinitesimal shift `Δz` while recovering both derivatives simultaneously. -/
theorem zcs_tendsto_slope_zero_pair [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (x : ιx → 𝕜) (i₁ i₂ : ιp) (j₁ j₂ : ιx)
    (hf₁ : DifferentiableAt 𝕜 (f (p i₁)) (x j₁))
    (hf₂ : DifferentiableAt 𝕜 (f (p i₂)) (x j₂)) :
    Tendsto (fun Δz : 𝕜 ↦
        (Δz⁻¹ • (zcsShiftField f p x i₁ j₁ Δz - zcsShiftField f p x i₁ j₁ 0),
         Δz⁻¹ • (zcsShiftField f p x i₂ j₂ Δz - zcsShiftField f p x i₂ j₂ 0)))
      (𝓝[≠] 0) (𝓝 (deriv (f (p i₁)) (x j₁), deriv (f (p i₂)) (x j₂))) :=
  (zcs_tendsto_slope_zero_shift f p x i₁ j₁ hf₁).prodMk_nhds
    (zcs_tendsto_slope_zero_shift f p x i₂ j₂ hf₂)

/-- Two-point shared-increment limit for a single function `f` at points `x₁` and `x₂`. -/
theorem zcs_tendsto_slope_zero_two_points [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : 𝕜 → F) (x₁ x₂ : 𝕜)
    (hf₁ : DifferentiableAt 𝕜 f x₁) (hf₂ : DifferentiableAt 𝕜 f x₂) :
    Tendsto (fun Δz : 𝕜 ↦
        (Δz⁻¹ • (f (x₁ + Δz) - f x₁), Δz⁻¹ • (f (x₂ + Δz) - f x₂)))
      (𝓝[≠] 0) (𝓝 (deriv f x₁, deriv f x₂)) :=
  (hasDerivAt_iff_tendsto_slope_zero.mp hf₁.hasDerivAt).prodMk_nhds
    (hasDerivAt_iff_tendsto_slope_zero.mp hf₂.hasDerivAt)

end ZCSFirstOrder

section ZCSReverseMode

variable {ιp ιx : Type*} {𝕜 P E F : Type*}

/-- `HasFDerivAt` expansion of the scalarized ZCS root `ω(a, z)` as an `a`-weighted sum of
shifted derivatives. -/
theorem hasFDerivAt_zcsOmega [Fintype ιp] [Fintype ιx] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (a : ιp × ιx → 𝕜) (z : E)
    (f' : ιp × ιx → (E →L[𝕜] F))
    (hf : ∀ k : ιp × ιx, HasFDerivAt (f (p k.1)) (f' k) (x k.2 + z)) :
    HasFDerivAt (zcsOmega f p x a) (∑ ij : ιp × ιx, a ij • f' ij) z := by
  rw [zcsOmega_def]
  refine HasFDerivAt.fun_sum fun ij _ ↦ ?_
  have hij : HasFDerivAt (fun ζ ↦ f (p ij.1) (x ij.2 + ζ)) (f' ij) z :=
    (hasFDerivAt_comp_add_left (x ij.2)).mpr (hf ij)
  exact hij.const_smul (a ij)

/-- Differentiability of each `f (p k.1)` at `x k.2 + z` implies differentiability of
`zcsOmega f p x a` at `z`. -/
lemma differentiableAt_zcsOmega [Fintype ιp] [Fintype ιx] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (a : ιp × ιx → 𝕜) (z : E)
    (hf : ∀ k : ιp × ιx, DifferentiableAt 𝕜 (f (p k.1)) (x k.2 + z)) :
    DifferentiableAt 𝕜 (zcsOmega f p x a) z :=
  (hasFDerivAt_zcsOmega f p x a z (fun k ↦ fderiv 𝕜 (f (p k.1)) (x k.2 + z))
    fun k ↦ (hf k).hasFDerivAt).differentiableAt

/-- Weighted sum expansion for `deriv (zcsOmega f p x a) z`. -/
theorem deriv_zcsOmega_eq_sum [Fintype ιp] [Fintype ιx] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (x : ιx → 𝕜) (a : ιp × ιx → 𝕜) (z : 𝕜)
    (hf : ∀ k : ιp × ιx, DifferentiableAt 𝕜 (f (p k.1)) (x k.2 + z)) :
    deriv (zcsOmega f p x a) z =
      ∑ ij : ιp × ιx, a ij • deriv (zcsShiftField f p x ij.1 ij.2) z := by
  rw [zcsOmega_def]
  rw [deriv_fun_sum]
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    have hshift : DifferentiableAt 𝕜 (zcsShiftField f p x ij.1 ij.2) z :=
      (differentiableAt_zcsShiftField_iff f p x ij.1 ij.2 z).mpr (hf ij)
    rw [zcsShiftField_def] at hshift ⊢
    exact deriv_fun_const_smul (a ij) hshift
  · intro ij _
    exact ((differentiableAt_comp_add_left (x ij.2)).mpr (hf ij)).const_smul (a ij)

/-- Weighted sum expansion for `fderiv 𝕜 (zcsOmega f p x a) z` on general normed spaces. -/
theorem fderiv_zcsOmega_eq_sum [Fintype ιp] [Fintype ιx] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (a : ιp × ιx → 𝕜) (z : E)
    (hf : ∀ k : ιp × ιx, DifferentiableAt 𝕜 (f (p k.1)) (x k.2 + z)) :
    fderiv 𝕜 (zcsOmega f p x a) z =
      ∑ ij : ιp × ιx, a ij • fderiv 𝕜 (zcsShiftField f p x ij.1 ij.2) z := by
  have h := (hasFDerivAt_zcsOmega f p x a z
    (fun ij ↦ fderiv 𝕜 (f (p ij.1)) (x ij.2 + z))
    (fun ij ↦ (hf ij).hasFDerivAt)).fderiv
  rw [h]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [zcsShiftField_def, fderiv_comp_add_left]

/-- Reverse-mode ZCS factorization (`eq:zcs_a`) in `HasDerivAt` form for arbitrary dummy
weights `a`. -/
theorem hasDerivAt_zcs_reverse_mode_deriv [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (x : ιx → 𝕜) (a : ιp × ιx → 𝕜) (i : ιp) (j : ιx)
    (hf : ∀ i' j', DifferentiableAt 𝕜 (f (p i')) (x j')) :
    HasDerivAt (fun t : 𝕜 ↦ deriv (zcsOmega f p x (Function.update a (i, j) t)) 0)
      (deriv (f (p i)) (x j)) (a (i, j)) := by
  have hdiff_ij : DifferentiableAt 𝕜 (zcsShiftField f p x i j) 0 :=
    (differentiableAt_zcsShiftField_iff f p x i j 0).mpr (by simpa using hf i j)
  have hdiff_om : DifferentiableAt 𝕜 (zcsOmega f p x a) 0 :=
    differentiableAt_zcsOmega f p x a 0 fun k ↦ by simpa using hf k.1 k.2
  let rest : 𝕜 → F := fun z ↦ zcsOmega f p x a z - a (i, j) • zcsShiftField f p x i j z
  have hdiff_rest : DifferentiableAt 𝕜 rest 0 :=
    hdiff_om.sub (hdiff_ij.const_smul (a (i, j)))
  have hfun : (fun t : 𝕜 ↦ deriv (zcsOmega f p x (Function.update a (i, j) t)) 0) =
      fun t : 𝕜 ↦ t • deriv (zcsShiftField f p x i j) 0 + deriv rest 0 := by
    funext t
    have hsplit : zcsOmega f p x (Function.update a (i, j) t) =
        fun z ↦ t • zcsShiftField f p x i j z + rest z :=
      funext fun z ↦ zcsOmega_update_eq f p x a i j t z
    rw [hsplit, deriv_fun_add (hdiff_ij.fun_const_smul t) hdiff_rest,
      deriv_fun_const_smul t hdiff_ij]
  rw [hfun, ← zcs_first_order_deriv f p x i j]
  have hlin : HasDerivAt (fun t : 𝕜 ↦ t • deriv (zcsShiftField f p x i j) 0)
      ((1 : 𝕜) • deriv (zcsShiftField f p x i j) 0) (a (i, j)) :=
    (hasDerivAt_id (a (i, j))).smul_const (deriv (zcsShiftField f p x i j) 0)
  rw [one_smul] at hlin
  exact hlin.add_const (deriv rest 0)

/-- Reverse-mode ZCS factorization (`eq:zcs_a`): differentiating the scalar root derivative
`∂ω / ∂z|_{z=0}` with respect to `a_{ij}` recovers `∂u_{ij} / ∂x_j` for arbitrary dummy weights
`a`. -/
theorem zcs_reverse_mode_deriv [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (x : ιx → 𝕜) (a : ιp × ιx → 𝕜) (i : ιp) (j : ιx)
    (hf : ∀ i' j', DifferentiableAt 𝕜 (f (p i')) (x j')) :
    deriv (fun t : 𝕜 ↦ deriv (zcsOmega f p x (Function.update a (i, j) t)) 0) (a (i, j)) =
      deriv (f (p i)) (x j) :=
  (hasDerivAt_zcs_reverse_mode_deriv f p x a i j hf).deriv

/-- Reverse-mode ZCS factorization on general normed spaces in `HasDerivAt` form. -/
theorem hasDerivAt_zcs_reverse_mode_fderiv [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (a : ιp × ιx → 𝕜) (i : ιp) (j : ιx)
    (hf : ∀ i' j', DifferentiableAt 𝕜 (f (p i')) (x j')) :
    HasDerivAt (fun t : 𝕜 ↦ fderiv 𝕜 (zcsOmega f p x (Function.update a (i, j) t)) 0)
      (fderiv 𝕜 (f (p i)) (x j)) (a (i, j)) := by
  have hdiff_ij : DifferentiableAt 𝕜 (zcsShiftField f p x i j) 0 :=
    (differentiableAt_zcsShiftField_iff f p x i j 0).mpr (by simpa using hf i j)
  have hdiff_om : DifferentiableAt 𝕜 (zcsOmega f p x a) 0 :=
    differentiableAt_zcsOmega f p x a 0 fun k ↦ by simpa using hf k.1 k.2
  let rest : E → F := fun z ↦ zcsOmega f p x a z - a (i, j) • zcsShiftField f p x i j z
  have hdiff_rest : DifferentiableAt 𝕜 rest 0 :=
    hdiff_om.sub (hdiff_ij.const_smul (a (i, j)))
  have hfun : (fun t : 𝕜 ↦ fderiv 𝕜 (zcsOmega f p x (Function.update a (i, j) t)) 0) =
      fun t : 𝕜 ↦ t • fderiv 𝕜 (zcsShiftField f p x i j) 0 + fderiv 𝕜 rest 0 := by
    funext t
    have hsplit : zcsOmega f p x (Function.update a (i, j) t) =
        fun z ↦ t • zcsShiftField f p x i j z + rest z :=
      funext fun z ↦ zcsOmega_update_eq f p x a i j t z
    rw [hsplit, fderiv_fun_add (hdiff_ij.fun_const_smul t) hdiff_rest,
      fderiv_fun_const_smul hdiff_ij t]
  rw [hfun, ← zcs_first_order_fderiv f p x i j]
  have hlin : HasDerivAt (fun t : 𝕜 ↦ t • fderiv 𝕜 (zcsShiftField f p x i j) 0)
      ((1 : 𝕜) • fderiv 𝕜 (zcsShiftField f p x i j) 0) (a (i, j)) :=
    (hasDerivAt_id (a (i, j))).smul_const (fderiv 𝕜 (zcsShiftField f p x i j) 0)
  rw [one_smul] at hlin
  exact hlin.add_const (fderiv 𝕜 rest 0)

/-- Reverse-mode ZCS factorization on general normed spaces (`eq:zcs_a`): differentiating the
Fréchet derivative `D_z ω|_{z=0}` with respect to `a_{ij}` recovers `D_x f(p_i)(x_j)` for any
arbitrary dummy weights `a`. -/
theorem zcs_reverse_mode_fderiv [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (a : ιp × ιx → 𝕜) (i : ιp) (j : ιx)
    (hf : ∀ i' j', DifferentiableAt 𝕜 (f (p i')) (x j')) :
    deriv (fun t : 𝕜 ↦ fderiv 𝕜 (zcsOmega f p x (Function.update a (i, j) t)) 0) (a (i, j)) =
      fderiv 𝕜 (f (p i)) (x j) :=
  (hasDerivAt_zcs_reverse_mode_fderiv f p x a i j hf).deriv

/-- Independence of the reverse-mode ZCS derivative from the choice of dummy weights `a` and `b`,
highlighting that `a` may be chosen arbitrarily. -/
theorem zcs_reverse_mode_deriv_indep [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (x : ιx → 𝕜) (a b : ιp × ιx → 𝕜) (i : ιp) (j : ιx)
    (hf : ∀ i' j', DifferentiableAt 𝕜 (f (p i')) (x j')) :
    deriv (fun t : 𝕜 ↦ deriv (zcsOmega f p x (Function.update a (i, j) t)) 0) (a (i, j)) =
      deriv (fun t : 𝕜 ↦ deriv (zcsOmega f p x (Function.update b (i, j) t)) 0) (b (i, j)) := by
  rw [zcs_reverse_mode_deriv f p x a i j hf, zcs_reverse_mode_deriv f p x b i j hf]

/-- Commutation of `∂ / ∂z` and `∂ / ∂a_{ij}` on `ω` at `z = 0`, matching substituting `eq:aij`
into `eq:zcs` to obtain `eq:zcs_a`. -/
theorem zcs_commute_a_z_deriv [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ → F) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ) (i : ιp) (j : ιx)
    (hf : ∀ i' j', DifferentiableAt ℝ (f (p i')) (x j')) :
    deriv (fun z : ℝ ↦ deriv (fun t : ℝ ↦ zcsOmega f p x (Function.update a (i, j) t) z)
        (a (i, j))) 0 =
      deriv (fun t : ℝ ↦ deriv (zcsOmega f p x (Function.update a (i, j) t)) 0) (a (i, j)) := by
  simp_rw [deriv_zcsOmega_update, zcs_first_order_deriv, zcs_reverse_mode_deriv f p x a i j hf]

end ZCSReverseMode

end Papers.arxiv_2311_00860

end
