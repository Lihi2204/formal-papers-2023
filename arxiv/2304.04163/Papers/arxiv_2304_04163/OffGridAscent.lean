module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Puguang An, Peng Yang, Xianbin Cao, Kun Guo,
Yue Gao, and Tony Q. S. Quek, "Energy-Efficient URLLC Service Provision via a Near-Space
Information Network", arXiv:2304.04163 (v6), https://arxiv.org/abs/2304.04163. Original paper
copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2304_04163.OffGridMM
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Off-Grid Gradient Ascent and Outer R-OAMP Loop (Appendix B Eqs. (53)–(54) & Algorithm 1)

This module formalizes Appendix B Eqs. (53)–(54) and the outer Recurrent-OAMP loop (Algorithm 1)
of *Energy-Efficient URLLC Service Provision via a Near-Space Information Network*
(`arXiv:2304.04163v6`) inside `namespace Papers.arxiv_2304_04163`:

1. **Exact off-grid surrogate derivative (Eq. (53))**: ULA steering derivative `ulaSteeringDeriv`,
   `HasDerivAt` proofs `hasDerivAt_gaussianSurrogateObj_update` and
   `hasDerivAt_gaussianSurrogateObj_measurementMatrix_update` for coordinatewise offset updates,
   and counterexample `appendixB_reversedMatrixOrder_counterexample` for the reversed matrix
   product $\bm{U}_0\bm{\bar{H}}\bm{\Theta}$ printed in Eq. (53).
2. **Directional gradient ascent (Eq. (54))**: update rule `offGridGradAscentUpdate`,
   exact directional derivatives `hasDerivAt_gaussianSurrogateObj_gradAscent`,
   `hasDerivAt_approxMmSurrogate_gradAscent`, and `hasDerivAt_bgApproxMmSurrogate_gradAscent`, and
   strict positive-stepsize improvement guarantees.
3. **Algorithm 1 outer R-OAMP loop**: `roampOuterStep`, iterated `roampOuterLoop`, and final
   channel estimate `roampEstimatedChannel`.

## Source correspondence

* Appendix B, Eqs. (53)–(54) (lines 1480–1493) and Algorithm 1 (lines 756–779):
  `Papers.arxiv_2304_04163.ulaSteeringDeriv`,
  `Papers.arxiv_2304_04163.hasDerivAt_ulaSteeringVec_apply`,
  `Papers.arxiv_2304_04163.offGridGradPhi1`,
  `Papers.arxiv_2304_04163.offGridResidualVec`,
  `Papers.arxiv_2304_04163.offGridGradPhi2`,
  `Papers.arxiv_2304_04163.offGridGradVec`,
  `Papers.arxiv_2304_04163.hasDerivAt_gaussianSurrogateObj_update`,
  `Papers.arxiv_2304_04163.hasDerivAt_gaussianSurrogateObj_measurementMatrix_update`,
  `Papers.arxiv_2304_04163.appendixB_reversedMatrixOrder_counterexample`,
  `Papers.arxiv_2304_04163.offGridGradAscentUpdate`,
  `Papers.arxiv_2304_04163.sum_grad_mul_offGridGradAscentUpdate_sub_pos`,
  `Papers.arxiv_2304_04163.hasDerivAt_gaussianSurrogateObj_gradAscent`,
  `Papers.arxiv_2304_04163.hasDerivAt_approxMmSurrogate_gradAscent`,
  `Papers.arxiv_2304_04163.hasDerivAt_bgApproxMmSurrogate_gradAscent`,
  `Papers.arxiv_2304_04163.exists_pos_gaussianSurrogateObj_lt_offGridGradAscentUpdate`,
  `Papers.arxiv_2304_04163.exists_pos_approxMmSurrogate_lt_offGridGradAscentUpdate`,
  `Papers.arxiv_2304_04163.exists_pos_bgApproxMmSurrogate_lt_offGridGradAscentUpdate`,
  `Papers.arxiv_2304_04163.roampOuterStep`,
  `Papers.arxiv_2304_04163.roampOuterLoop`,
  `Papers.arxiv_2304_04163.roampEstimatedChannel`,
  `Papers.arxiv_2304_04163.roampEstimatedChannel_one_witness`.

## Formalization Notes

* In Appendix B, Eq. (53) (lines 1484–1488), the matrix factor multiplied against the steering
  vectors is printed in reversed order $\bm{U}_0 \bm{\bar{H}} \bm{\Theta}$ instead of
  $\bm{W} = \bm{\Theta} \bm{\bar{H}} \bm{U}_0$ corresponding to
  $\bm{F}(\Delta\bm{\phi}) = \bm{U}_0^{\mathrm{H}} \bm{\bar{H}}^{\mathrm{H}}
  \bm{\Theta}^{\mathrm{H}} \bm{A}(\widehat{\bm{\omega}} + \Delta\bm{\phi})$ in Section III.C
  Eq. (15) (line 615). Theorem
  `Papers.arxiv_2304_04163.appendixB_reversedMatrixOrder_counterexample` proves a concrete
  $2 \times 2$ counterexample showing the reversed product fails to match the true derivative of
  `gaussianSurrogateObj`, while `hasDerivAt_gaussianSurrogateObj_measurementMatrix_update` proves
  Eq. (53) using $\bm{W} = \bm{\Theta}\bm{\bar{H}}\bm{U}_0$.
-/

public section

namespace Papers.arxiv_2304_04163

open scoped Matrix
open MeasureTheory

/-! ### Appendix B Eqs. (53)–(54): Exact Off-Grid Surrogate Derivative and Gradient Ascent -/

/-- Angular derivative vector $\bm{a}'(\omega) = \mathrm{d}\bm{a}(\omega)/\mathrm{d}\omega \in
\mathbb{C}^N$ of the ULA steering vector `ulaSteeringVec N dBar ω`. -/
@[nolint defsWithUnderscore]
noncomputable def ulaSteeringDeriv (N : ℕ) (dBar ω : ℝ) : Fin N → ℂ :=
  fun m ↦ (-Complex.I * (2 * Real.pi * (m : ℝ) * dBar * Real.cos ω)) *
    ulaSteeringVec N dBar ω m

/-- Definitional unfolding of `ulaSteeringDeriv`. -/
theorem ulaSteeringDeriv_def (N : ℕ) (dBar ω : ℝ) :
    ulaSteeringDeriv N dBar ω =
      fun m : Fin N ↦ (-Complex.I * (2 * Real.pi * (m : ℝ) * dBar * Real.cos ω)) *
        ulaSteeringVec N dBar ω m := by
  rfl

/-- Componentwise evaluation of `ulaSteeringDeriv`. -/
@[simp, grind =]
lemma ulaSteeringDeriv_apply (N : ℕ) (dBar ω : ℝ) (m : Fin N) :
    ulaSteeringDeriv N dBar ω m =
      (-Complex.I * (2 * Real.pi * (m : ℝ) * dBar * Real.cos ω)) *
        ulaSteeringVec N dBar ω m := by
  rfl

/-- For each antenna index `m : Fin N`, the $m$-th component of the ULA steering vector
$\omega \mapsto a_m(\omega)$ has derivative `ulaSteeringDeriv N dBar ω m`. -/
theorem hasDerivAt_ulaSteeringVec_apply (N : ℕ) (dBar ω : ℝ) (m : Fin N) :
    HasDerivAt (fun φ : ℝ ↦ ulaSteeringVec N dBar φ m)
      (ulaSteeringDeriv N dBar ω m) ω := by
  have h_arg : ∀ φ : ℝ,
      -Complex.I * (2 * Real.pi * (m : ℝ) * dBar * Real.sin φ) =
        (-Complex.I * (2 * Real.pi * (m : ℝ) * dBar) : ℂ) * (Real.sin φ : ℂ) := by
    intro φ
    ring
  have h_inner : HasDerivAt
      (fun φ : ℝ ↦ (-Complex.I * (2 * Real.pi * (m : ℝ) * dBar) : ℂ) * (Real.sin φ : ℂ))
      ((-Complex.I * (2 * Real.pi * (m : ℝ) * dBar) : ℂ) * (Real.cos ω : ℂ)) ω :=
    (Real.hasDerivAt_sin ω).ofReal_comp.const_mul
      (-Complex.I * (2 * Real.pi * (m : ℝ) * dBar) : ℂ)
  have h_exp := h_inner.cexp
  convert h_exp using 1
  · ext φ
    rw [ulaSteeringVec_apply, h_arg φ]
  · rw [ulaSteeringDeriv_apply, ulaSteeringVec_apply, h_arg ω]
    ring

/-- Scalar coefficient $\varphi_{1,n}^{(i)} = -\frac{1}{\sigma_e^2}(|x_{B,n}^{\mathrm{post}}|^2 +
v_B^{\mathrm{post}})$ in the off-grid surrogate gradient (Eq. (53)). -/
@[nolint defsWithUnderscore]
noncomputable def offGridGradPhi1 (σeSq : ℝ) (xPostBn : ℂ) (vPostB : ℝ) : ℝ :=
  -(1 / σeSq) * (‖xPostBn‖ ^ 2 + vPostB)

/-- Definitional unfolding of `offGridGradPhi1`. -/
theorem offGridGradPhi1_def (σeSq : ℝ) (xPostBn : ℂ) (vPostB : ℝ) :
    offGridGradPhi1 σeSq xPostBn vPostB = -(1 / σeSq) * (‖xPostBn‖ ^ 2 + vPostB) := by
  rfl

/-- Residual measurement vector
$\bm{y}_{-n} = \bm{y} - \bm{W}^{\mathrm{H}} \sum_{j \neq n} x_{B,j}^{\mathrm{post}}
\bm{a}(\widehat{\omega}_j + \Delta\phi_j) \in \mathbb{C}^P$ excluding the contribution of grid
index $n$, where $\bm{W} = \bm{\Theta}\bm{\bar{H}}\bm{U}_0 \in \mathbb{C}^{N \times P}$. -/
@[nolint defsWithUnderscore]
noncomputable def offGridResidualVec {P N : ℕ} (y : Fin P → ℂ)
    (W : Matrix (Fin N) (Fin P) ℂ) (dBarRis : ℝ) (ωGrid Δφ : Fin N → ℝ)
    (xPostB : Fin N → ℂ) (n : Fin N) : Fin P → ℂ :=
  y - W.conjTranspose.mulVec
    (∑ j ∈ Finset.univ.erase n, xPostB j • ulaSteeringVec N dBarRis (ωGrid j + Δφ j))

/-- Definitional unfolding of `offGridResidualVec`. -/
theorem offGridResidualVec_def {P N : ℕ} (y : Fin P → ℂ)
    (W : Matrix (Fin N) (Fin P) ℂ) (dBarRis : ℝ) (ωGrid Δφ : Fin N → ℝ)
    (xPostB : Fin N → ℂ) (n : Fin N) :
    offGridResidualVec y W dBarRis ωGrid Δφ xPostB n =
      y - W.conjTranspose.mulVec
        (∑ j ∈ Finset.univ.erase n,
          xPostB j • ulaSteeringVec N dBarRis (ωGrid j + Δφ j)) := by
  rfl

/-- Scaled residual vector $\bm{\varphi}_{2,n}^{(i)} =
\frac{1}{\sigma_e^2} (x_{B,n}^{\mathrm{post}})^* \bm{y}_{-n} \in \mathbb{C}^P$ in the off-grid
surrogate gradient (Eq. (53)). -/
@[nolint defsWithUnderscore]
noncomputable def offGridGradPhi2 {P : ℕ} (σeSq : ℝ) (xPostBn : ℂ)
    (yMinusN : Fin P → ℂ) : Fin P → ℂ :=
  ((1 / σeSq : ℝ) : ℂ) • (star xPostBn • yMinusN)

/-- Definitional unfolding of `offGridGradPhi2`. -/
theorem offGridGradPhi2_def {P : ℕ} (σeSq : ℝ) (xPostBn : ℂ) (yMinusN : Fin P → ℂ) :
    offGridGradPhi2 σeSq xPostBn yMinusN =
      ((1 / σeSq : ℝ) : ℂ) • (star xPostBn • yMinusN) := by
  rfl

/-- Off-grid surrogate gradient vector (Appendix B, Eq. (53)):
$\bm{\psi}_{\Delta\bm{\phi}}^{(i)} =
[\psi^{(i)}(\Delta\phi_1), \dots, \psi^{(i)}(\Delta\phi_N)]^{\mathrm{T}} \in \mathbb{R}^N$, where
$\psi^{(i)}(\Delta\phi_n) =
2\mathrm{Re}(\bm{a}'(\widehat{\omega}_n + \Delta\phi_n)^{\mathrm{H}}
\bm{W}\bm{W}^{\mathrm{H}}\bm{a}(\widehat{\omega}_n + \Delta\phi_n))\varphi_{1,n}^{(i)} +
2\mathrm{Re}(\bm{a}'(\widehat{\omega}_n + \Delta\phi_n)^{\mathrm{H}}
\bm{W}\bm{\varphi}_{2,n}^{(i)})$. -/
@[nolint defsWithUnderscore]
noncomputable def offGridGradVec {P N : ℕ} (σeSq : ℝ) (y : Fin P → ℂ)
    (W : Matrix (Fin N) (Fin P) ℂ) (dBarRis : ℝ) (ωGrid Δφ : Fin N → ℝ)
    (xPostB : Fin N → ℂ) (vPostB : ℝ) : Fin N → ℝ :=
  fun n ↦
    let a := ulaSteeringVec N dBarRis (ωGrid n + Δφ n)
    let aDeriv := ulaSteeringDeriv N dBarRis (ωGrid n + Δφ n)
    let φ1 := offGridGradPhi1 σeSq (xPostB n) vPostB
    let φ2 := offGridGradPhi2 σeSq (xPostB n)
      (offGridResidualVec y W dBarRis ωGrid Δφ xPostB n)
    2 * (dotProduct (star aDeriv) ((W * W.conjTranspose).mulVec a)).re * φ1 +
      2 * (dotProduct (star aDeriv) (W.mulVec φ2)).re

/-- Definitional unfolding of `offGridGradVec`. -/
theorem offGridGradVec_def {P N : ℕ} (σeSq : ℝ) (y : Fin P → ℂ)
    (W : Matrix (Fin N) (Fin P) ℂ) (dBarRis : ℝ) (ωGrid Δφ : Fin N → ℝ)
    (xPostB : Fin N → ℂ) (vPostB : ℝ) :
    offGridGradVec σeSq y W dBarRis ωGrid Δφ xPostB vPostB =
      fun n ↦
        let a := ulaSteeringVec N dBarRis (ωGrid n + Δφ n)
        let aDeriv := ulaSteeringDeriv N dBarRis (ωGrid n + Δφ n)
        let φ1 := offGridGradPhi1 σeSq (xPostB n) vPostB
        let φ2 := offGridGradPhi2 σeSq (xPostB n)
          (offGridResidualVec y W dBarRis ωGrid Δφ xPostB n)
        2 * (dotProduct (star aDeriv) ((W * W.conjTranspose).mulVec a)).re * φ1 +
          2 * (dotProduct (star aDeriv) (W.mulVec φ2)).re := by
  rfl

private lemma hasDerivAt_norm_sq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun x : ℝ ↦ ‖f x‖ ^ 2) (2 * (star f' * f t).re) t := by
  have hre : HasDerivAt (fun x : ℝ ↦ (f x).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun x : ℝ ↦ (f x).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsum := (hre.pow 2).add (him.pow 2)
  convert hsum using 1
  · ext x
    simp only [Pi.add_apply, Pi.pow_apply]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  · simp only [Nat.add_one_sub_one, pow_one, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring

private lemma offGridGradVec_eq_sum {P N : ℕ} (σeSq : ℝ) (y : Fin P → ℂ)
    (W : Matrix (Fin N) (Fin P) ℂ) (dBarRis : ℝ) (ωGrid Δφ : Fin N → ℝ)
    (xPostB : Fin N → ℂ) (vPostB : ℝ) (n : Fin N) :
    let u := W.conjTranspose.mulVec (ulaSteeringVec N dBarRis (ωGrid n + Δφ n))
    let uDeriv := W.conjTranspose.mulVec (ulaSteeringDeriv N dBarRis (ωGrid n + Δφ n))
    let yMinusN := offGridResidualVec y W dBarRis ωGrid Δφ xPostB n
    offGridGradVec σeSq y W dBarRis ωGrid Δφ xPostB vPostB n =
      -(1 / σeSq) *
        ((∑ p : Fin P,
            2 * (star (-(xPostB n * uDeriv p)) * (yMinusN p - xPostB n * u p)).re) +
          vPostB * ∑ p : Fin P, 2 * (star (uDeriv p) * u p).re) := by
  intro u uDeriv yMinusN
  let a := ulaSteeringVec N dBarRis (ωGrid n + Δφ n)
  let aDeriv := ulaSteeringDeriv N dBarRis (ωGrid n + Δφ n)
  have hdot1 : dotProduct (star aDeriv) ((W * W.conjTranspose).mulVec a) =
      ∑ p : Fin P, star (uDeriv p) * u p := by
    rw [show (W * W.conjTranspose).mulVec a = W.mulVec u by simp [a, u, Matrix.mulVec_mulVec]]
    simp only [dotProduct, Pi.star_apply, uDeriv, Matrix.mulVec, Matrix.conjTranspose_apply,
      star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun _ _ ↦ by ring))
  have hdot2 : dotProduct (star aDeriv)
      (W.mulVec (offGridGradPhi2 σeSq (xPostB n) yMinusN)) =
      ((1 / σeSq : ℝ) : ℂ) * ∑ p : Fin P, star (xPostB n) * star (uDeriv p) * yMinusN p := by
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, offGridGradPhi2_def, Pi.smul_apply,
      smul_eq_mul, uDeriv, Matrix.conjTranspose_apply, star_sum, star_mul', star_star,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun _ _ ↦ by ring))
  have hre_split : ∀ p : Fin P,
      (star (-(xPostB n * uDeriv p)) * (yMinusN p - xPostB n * u p)).re =
        ‖xPostB n‖ ^ 2 * (star (uDeriv p) * u p).re -
          (star (xPostB n) * star (uDeriv p) * yMinusN p).re := by
    intro p
    have hxx : ((‖xPostB n‖ ^ 2 : ℝ) : ℂ) = star (xPostB n) * xPostB n := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hmul : star (-(xPostB n * uDeriv p)) * (yMinusN p - xPostB n * u p) =
        ((‖xPostB n‖ ^ 2 : ℝ) : ℂ) * (star (uDeriv p) * u p) -
          star (xPostB n) * star (uDeriv p) * yMinusN p := by
      rw [hxx, star_neg, star_mul']; ring
    rw [hmul, Complex.sub_re, Complex.re_ofReal_mul]
  rw [offGridGradVec_def]
  dsimp only [a, aDeriv]
  rw [hdot1, hdot2, offGridGradPhi1_def]
  simp only [Complex.re_ofReal_mul, Complex.re_sum, ← Finset.mul_sum]
  simp_rw [hre_split]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Proof of Appendix B, Eq. (53): differentiating the Gaussian posterior surrogate objective
$\varphi \mapsto \hat{r}(\mathrm{update}\,\Delta\bm{\phi}\,n\,\varphi)$ with respect to the $n$-th
off-grid offset coordinate at $\varphi = \Delta\phi_n$ equals `offGridGradVec ... n`. -/
theorem hasDerivAt_gaussianSurrogateObj_update {P N : ℕ} (σeSq : ℝ) (y : Fin P → ℂ)
    (W : Matrix (Fin N) (Fin P) ℂ) (dBarRis : ℝ) (ωGrid Δφ : Fin N → ℝ)
    (xPostB : Fin N → ℂ) (vPostB : ℝ) (n : Fin N) :
    HasDerivAt
      (fun φ : ℝ ↦
        gaussianSurrogateObj σeSq y
          (W.conjTranspose * offGridSteeringMatrix dBarRis ωGrid (Function.update Δφ n φ))
          xPostB vPostB)
      (offGridGradVec σeSq y W dBarRis ωGrid Δφ xPostB vPostB n) (Δφ n) := by
  let a := ulaSteeringVec N dBarRis (ωGrid n + Δφ n)
  let aDeriv := ulaSteeringDeriv N dBarRis (ωGrid n + Δφ n)
  let u := W.conjTranspose.mulVec a
  let uDeriv := W.conjTranspose.mulVec aDeriv
  let yMinusN := offGridResidualVec y W dBarRis ωGrid Δφ xPostB n
  let F : ℝ → Matrix (Fin P) (Fin N) ℂ := fun φ ↦
    W.conjTranspose * offGridSteeringMatrix dBarRis ωGrid (Function.update Δφ n φ)
  have h_a : ∀ m : Fin N, HasDerivAt
      (fun φ : ℝ ↦ ulaSteeringVec N dBarRis (ωGrid n + φ) m) (aDeriv m) (Δφ n) := by
    intro m
    have hshift : HasDerivAt (fun φ : ℝ ↦ ωGrid n + φ) 1 (Δφ n) :=
      (hasDerivAt_id (Δφ n)).const_add (ωGrid n)
    have hcomp := (hasDerivAt_ulaSteeringVec_apply N dBarRis (ωGrid n + Δφ n) m).scomp (Δφ n)
      hshift
    simpa only [Function.comp_def, one_smul] using hcomp
  have h_F_col : ∀ p : Fin P, HasDerivAt (fun φ : ℝ ↦ F φ p n) (uDeriv p) (Δφ n) := by
    intro p
    have hsum : HasDerivAt
        (fun φ : ℝ ↦ ∑ m : Fin N, W.conjTranspose p m * ulaSteeringVec N dBarRis (ωGrid n + φ) m)
        (∑ m : Fin N, W.conjTranspose p m * aDeriv m) (Δφ n) :=
      HasDerivAt.fun_sum (fun m _ ↦ (h_a m).const_mul (W.conjTranspose p m))
    convert hsum using 1
    · ext φ
      simp only [F, Matrix.mul_apply, offGridSteeringMatrix_apply, Function.update_self]
    · simp only [uDeriv, Matrix.mulVec, dotProduct]
  have h_F_other : ∀ (p : Fin P) {j : Fin N}, j ≠ n →
      ∀ φ : ℝ, F φ p j = F (Δφ n) p j := by
    intro p j hjn φ
    simp only [F, Matrix.mul_apply, offGridSteeringMatrix_apply, Function.update_of_ne hjn]
  have h_res_vec : ∀ (φ : ℝ) (p : Fin P),
      y p - (F φ).mulVec xPostB p = yMinusN p - xPostB n * F φ p n := by
    intro φ p
    have hsum : (F φ).mulVec xPostB p =
        F φ p n * xPostB n + ∑ j ∈ Finset.univ.erase n, F (Δφ n) p j * xPostB j := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
      congr 1
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      rw [h_F_other p (Finset.ne_of_mem_erase hj) φ]
    have h_erase : (∑ j ∈ Finset.univ.erase n, F (Δφ n) p j * xPostB j) =
        W.conjTranspose.mulVec (∑ j ∈ Finset.univ.erase n,
          xPostB j • ulaSteeringVec N dBarRis (ωGrid j + Δφ j)) p := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, F, Matrix.mul_apply,
        offGridSteeringMatrix_apply, Function.update_eq_self, Finset.sum_apply, Finset.mul_sum,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m _ ↦ Finset.sum_congr rfl (fun j _ ↦ by ring))
    dsimp only [yMinusN]
    rw [hsum, h_erase, offGridResidualVec_def, Pi.sub_apply]
    ring
  have h_res_deriv : ∀ p : Fin P, HasDerivAt (fun φ : ℝ ↦ ‖y p - (F φ).mulVec xPostB p‖ ^ 2)
      (2 * (star (-(xPostB n * uDeriv p)) * (yMinusN p - xPostB n * u p)).re) (Δφ n) := by
    intro p
    have h_inner : HasDerivAt (fun φ : ℝ ↦ yMinusN p - xPostB n * F φ p n)
        (-(xPostB n * uDeriv p)) (Δφ n) := by
      have h := ((h_F_col p).const_mul (xPostB n)).const_sub (yMinusN p)
      simpa only [zero_sub] using h
    have h_sq := hasDerivAt_norm_sq h_inner
    convert h_sq using 1
    · ext φ
      rw [h_res_vec φ p]
    · have hFn : F (Δφ n) p n = u p := by
        simp only [F, Matrix.mul_apply, offGridSteeringMatrix_apply, Function.update_self]
        dsimp only [a, u, Matrix.mulVec, dotProduct]
      rw [hFn]
  have h_res_sum : HasDerivAt
      (fun φ : ℝ ↦ ∑ p : Fin P, ‖y p - (F φ).mulVec xPostB p‖ ^ 2)
      (∑ p : Fin P,
        2 * (star (-(xPostB n * uDeriv p)) * (yMinusN p - xPostB n * u p)).re) (Δφ n) :=
    HasDerivAt.fun_sum (fun p _ ↦ h_res_deriv p)
  have h_tr_col : ∀ p : Fin P, HasDerivAt (fun φ : ℝ ↦ ‖F φ p n‖ ^ 2)
      (2 * (star (uDeriv p) * u p).re) (Δφ n) := by
    intro p
    have h_sq := hasDerivAt_norm_sq (h_F_col p)
    convert h_sq using 1
    have hFn : F (Δφ n) p n = u p := by
      simp only [F, Matrix.mul_apply, offGridSteeringMatrix_apply, Function.update_self]
      dsimp only [a, u]
      rfl
    rw [hFn]
  have h_tr_other : ∀ (p : Fin P) {j : Fin N}, j ≠ n →
      HasDerivAt (fun φ : ℝ ↦ ‖F φ p j‖ ^ 2) 0 (Δφ n) := by
    intro p j hjn
    have hconst : (fun φ : ℝ ↦ ‖F φ p j‖ ^ 2) = fun _ ↦ ‖F (Δφ n) p j‖ ^ 2 := by
      ext φ
      rw [h_F_other p hjn φ]
    rw [hconst]
    exact hasDerivAt_const (Δφ n) _
  have h_tr_j : ∀ (p : Fin P) (j : Fin N), HasDerivAt (fun φ : ℝ ↦ ‖F φ p j‖ ^ 2)
      (if j = n then 2 * (star (uDeriv p) * u p).re else 0) (Δφ n) := by
    intro p j
    by_cases hj : j = n
    · subst hj
      simpa using h_tr_col p
    · simpa [hj] using h_tr_other p hj
  have h_tr_sum : HasDerivAt
      (fun φ : ℝ ↦ (Matrix.trace (F φ * (F φ).conjTranspose)).re)
      (∑ p : Fin P, 2 * (star (uDeriv p) * u p).re) (Δφ n) := by
    have h_eq : (fun φ : ℝ ↦ (Matrix.trace (F φ * (F φ).conjTranspose)).re) =
        fun φ ↦ ∑ p : Fin P, ∑ j : Fin N, ‖F φ p j‖ ^ 2 :=
      funext (fun φ ↦ trace_mul_conjTranspose_re (F φ))
    rw [h_eq]
    have h_all : HasDerivAt
        (fun φ : ℝ ↦ ∑ p : Fin P, ∑ j : Fin N, ‖F φ p j‖ ^ 2)
        (∑ p : Fin P, ∑ j : Fin N,
          if j = n then 2 * (star (uDeriv p) * u p).re else 0) (Δφ n) :=
      HasDerivAt.fun_sum (fun p _ ↦ HasDerivAt.fun_sum (fun j _ ↦ h_tr_j p j))
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h_all
  have h_total := ((h_res_sum.add (h_tr_sum.const_mul vPostB)).const_mul (-(1 / σeSq)))
  convert h_total using 1
  · ext φ
    simp only [gaussianSurrogateObj_def]
    rfl
  · exact offGridGradVec_eq_sum σeSq y W dBarRis ωGrid Δφ xPostB vPostB n

/-- Corollary of Appendix B, Eq. (53) expressed directly with `measurementMatrix`: when
$\bm{F}(\Delta\bm{\phi}) = \bm{U}_0^{\mathrm{H}} \bm{\bar{H}}^{\mathrm{H}}
\bm{\Theta}^{\mathrm{H}} \bm{A}(\widehat{\bm{\omega}} + \Delta\bm{\phi})$, differentiating
`gaussianSurrogateObj` with respect to $\Delta\phi_n$ yields `offGridGradVec` with
$\bm{W} = \bm{\Theta}\bm{\bar{H}}\bm{U}_0$. -/
theorem hasDerivAt_gaussianSurrogateObj_measurementMatrix_update {P M N : ℕ} (σeSq : ℝ)
    (y : Fin P → ℂ) (U0 : Matrix (Fin M) (Fin P) ℂ) (Hbar : Matrix (Fin N) (Fin M) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (dBarRis : ℝ) (ωGrid Δφ : Fin N → ℝ)
    (xPostB : Fin N → ℂ) (vPostB : ℝ) (n : Fin N) :
    HasDerivAt
      (fun φ : ℝ ↦
        gaussianSurrogateObj σeSq y
          (measurementMatrix U0 Hbar Θ
            (offGridSteeringMatrix dBarRis ωGrid (Function.update Δφ n φ)))
          xPostB vPostB)
      (offGridGradVec σeSq y (Θ * Hbar * U0) dBarRis ωGrid Δφ xPostB vPostB n) (Δφ n) := by
  have h_eq :
      (fun φ : ℝ ↦
        gaussianSurrogateObj σeSq y
          (measurementMatrix U0 Hbar Θ
            (offGridSteeringMatrix dBarRis ωGrid (Function.update Δφ n φ)))
          xPostB vPostB) =
      fun φ : ℝ ↦
        gaussianSurrogateObj σeSq y
          ((Θ * Hbar * U0).conjTranspose *
            offGridSteeringMatrix dBarRis ωGrid (Function.update Δφ n φ))
          xPostB vPostB := by
    ext φ
    rw [measurementMatrix_eq_conjTranspose_mul]
  rw [h_eq]
  exact hasDerivAt_gaussianSurrogateObj_update σeSq y (Θ * Hbar * U0) dBarRis ωGrid Δφ xPostB
    vPostB n

/-- Counterexample for the reversed matrix-product order $\bm{U}_0 \bm{\bar{H}} \bm{\Theta}$
printed in Appendix B, Eq. (53) (lines 1484–1488): for $M = N = P = 2$,
$\bm{\bar{H}} = \mathrm{bsHapChannel}\,1\,(1/2)\,0\,(\pi/2)\,0$,
$\bm{\Theta} = \mathrm{risPhaseMatrix}\,[0, 0] = \bm{I}_2$, and invertible diagonal pilot matrix
$\bm{U}_0 = \mathrm{diag}(2, 1)$, the true coordinate-$0$ gradient of `gaussianSurrogateObj` under
`measurementMatrix` ($\bm{W} = \bm{\Theta}\bm{\bar{H}}\bm{U}_0$) equals $4\pi$, whereas the printed
reversed order $\bm{W}_{\mathrm{rev}} = \bm{U}_0\bm{\bar{H}}\bm{\Theta}$ yields $2\pi \ne 4\pi$
and is not the derivative of the Gaussian surrogate objective. -/
theorem appendixB_reversedMatrixOrder_counterexample :
    let U0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 1]
    let Hbar : Matrix (Fin 2) (Fin 2) ℂ := bsHapChannel 1 (1 / 2) 0 (Real.pi / 2) 0
    let Θ : Matrix (Fin 2) (Fin 2) ℂ := risPhaseMatrix (fun _ ↦ 0)
    let y : Fin 2 → ℂ := ![Complex.I, 0]
    let xPostB : Fin 2 → ℂ := ![1, 0]
    let ωGrid : Fin 2 → ℝ := fun _ ↦ 0
    let Δφ : Fin 2 → ℝ := fun _ ↦ 0
    let trueGrad := offGridGradVec 1 y (Θ * Hbar * U0) (1 / 2) ωGrid Δφ xPostB 0 0
    let verbatimGrad := offGridGradVec 1 y (U0 * Hbar * Θ) (1 / 2) ωGrid Δφ xPostB 0 0
    trueGrad = 4 * Real.pi ∧ verbatimGrad = 2 * Real.pi ∧
      verbatimGrad ≠ trueGrad ∧
      HasDerivAt
        (fun φ : ℝ ↦
          gaussianSurrogateObj 1 y
            (measurementMatrix U0 Hbar Θ
              (offGridSteeringMatrix (1 / 2) ωGrid (Function.update Δφ 0 φ)))
            xPostB 0)
        trueGrad 0 ∧
      ¬ HasDerivAt
        (fun φ : ℝ ↦
          gaussianSurrogateObj 1 y
            (measurementMatrix U0 Hbar Θ
              (offGridSteeringMatrix (1 / 2) ωGrid (Function.update Δφ 0 φ)))
            xPostB 0)
        verbatimGrad 0 := by
  intro U0 Hbar Θ y xPostB ωGrid Δφ trueGrad verbatimGrad
  have hΘ : Θ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Θ]
  have hHbar00 : Hbar 0 0 = 1 := by simp [Hbar, bsHapChannel_apply]
  have hHbar01 : Hbar 0 1 = 1 := by simp [Hbar, bsHapChannel_apply]
  have hexp : Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * 2⁻¹))) = -1 := by
    rw [show -(Complex.I * (2 * (Real.pi : ℂ) * 2⁻¹)) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hHbar10 : Hbar 1 0 = -1 := by simpa [Hbar, bsHapChannel_apply] using hexp
  have hHbar11 : Hbar 1 1 = -1 := by simpa [Hbar, bsHapChannel_apply] using hexp
  have ha : ulaSteeringVec 2 (1 / 2) (ωGrid 0 + Δφ 0) = ![1, 1] := by
    ext i; fin_cases i <;> simp [ωGrid, Δφ]
  have haD : ulaSteeringDeriv 2 (1 / 2) (ωGrid 0 + Δφ 0) = ![0, -Complex.I * Real.pi] := by
    ext i; fin_cases i
    · simp [ulaSteeringDeriv_apply, ωGrid, Δφ]
    · simp [ulaSteeringDeriv_apply, ωGrid, Δφ]; ring
  have hres : ∀ W : Matrix (Fin 2) (Fin 2) ℂ,
      offGridResidualVec y W (1 / 2) ωGrid Δφ xPostB 0 = y := fun W ↦ by
    rw [offGridResidualVec_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      Finset.sum_singleton]
    simp [xPostB]
  have hTrue : trueGrad = 4 * Real.pi := by
    let W := Θ * Hbar * U0
    have hW00 : W 0 0 = 2 := by
      simp [W, hΘ, U0, Matrix.mul_apply, Fin.sum_univ_two, hHbar00, hHbar01]
    have hW01 : W 0 1 = 1 := by
      simp [W, hΘ, U0, Matrix.mul_apply, Fin.sum_univ_two, hHbar00, hHbar01]
    have hW10 : W 1 0 = -2 := by
      simp [W, hΘ, U0, Matrix.mul_apply, Fin.sum_univ_two, hHbar10, hHbar11]
    have hW11 : W 1 1 = -1 := by
      simp [W, hΘ, U0, Matrix.mul_apply, Fin.sum_univ_two, hHbar10, hHbar11]
    have hdot1 : (dotProduct (star (ulaSteeringDeriv 2 (1 / 2) (ωGrid 0 + Δφ 0)))
        ((W * W.conjTranspose).mulVec (ulaSteeringVec 2 (1 / 2) (ωGrid 0 + Δφ 0)))).re = 0 := by
      rw [ha, haD]
      simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, hW00, hW01, hW10, hW11]
    have hdot2 : (dotProduct (star (ulaSteeringDeriv 2 (1 / 2) (ωGrid 0 + Δφ 0)))
        (W.mulVec (offGridGradPhi2 1 (xPostB 0)
          (offGridResidualVec y W (1 / 2) ωGrid Δφ xPostB 0)))).re = 2 * Real.pi := by
      rw [hres W, haD]
      simp only [offGridGradPhi2_def, xPostB, y, Matrix.cons_val_zero, star_one, one_smul, div_one,
        Complex.ofReal_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
        Matrix.cons_val_one, star_zero, zero_mul, hW10, hW11, Matrix.cons_val_fin_one, zero_add]
      have hmul : star (-Complex.I * (Real.pi : ℂ)) * (-2 * Complex.I + -1 * 0) =
          ((2 * Real.pi : ℝ) : ℂ) := by
        rw [Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
        calc (- -Complex.I * (Real.pi : ℂ)) * (-2 * Complex.I + -1 * 0)
            = -(2 : ℂ) * (Complex.I * Complex.I) * (Real.pi : ℂ) := by ring
          _ = ((2 * Real.pi : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
      rw [hmul, Complex.ofReal_re]
    change offGridGradVec 1 y W (1 / 2) ωGrid Δφ xPostB 0 0 = 4 * Real.pi
    rw [offGridGradVec_def]
    dsimp only; rw [hdot1, hdot2]; ring
  have hVerb : verbatimGrad = 2 * Real.pi := by
    let W := U0 * Hbar * Θ
    have hW00 : W 0 0 = 2 := by simp [W, hΘ, U0, Matrix.mul_apply, Fin.sum_univ_two, hHbar00]
    have hW01 : W 0 1 = 2 := by simp [W, hΘ, U0, Matrix.mul_apply, Fin.sum_univ_two, hHbar01]
    have hW10 : W 1 0 = -1 := by simp [W, hΘ, U0, Matrix.mul_apply, Fin.sum_univ_two, hHbar10]
    have hW11 : W 1 1 = -1 := by simp [W, hΘ, U0, Matrix.mul_apply, Fin.sum_univ_two, hHbar11]
    have hdot1 : (dotProduct (star (ulaSteeringDeriv 2 (1 / 2) (ωGrid 0 + Δφ 0)))
        ((W * W.conjTranspose).mulVec (ulaSteeringVec 2 (1 / 2) (ωGrid 0 + Δφ 0)))).re = 0 := by
      rw [ha, haD]
      simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, hW00, hW01, hW10, hW11]
    have hdot2 : (dotProduct (star (ulaSteeringDeriv 2 (1 / 2) (ωGrid 0 + Δφ 0)))
        (W.mulVec (offGridGradPhi2 1 (xPostB 0)
          (offGridResidualVec y W (1 / 2) ωGrid Δφ xPostB 0)))).re = Real.pi := by
      rw [hres W, haD]
      simp only [offGridGradPhi2_def, xPostB, y, Matrix.cons_val_zero, star_one, one_smul, div_one,
        Complex.ofReal_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
        Matrix.cons_val_one, star_zero, zero_mul, hW10, hW11, Matrix.cons_val_fin_one, zero_add]
      have hmul : star (-Complex.I * (Real.pi : ℂ)) * (-1 * Complex.I + -1 * 0) =
          (Real.pi : ℂ) := by
        rw [Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
        calc (- -Complex.I * (Real.pi : ℂ)) * (-1 * Complex.I + -1 * 0)
            = -(1 : ℂ) * (Complex.I * Complex.I) * (Real.pi : ℂ) := by ring
          _ = (Real.pi : ℂ) := by rw [Complex.I_mul_I]; ring
      rw [hmul, Complex.ofReal_re]
    change offGridGradVec 1 y W (1 / 2) ωGrid Δφ xPostB 0 0 = 2 * Real.pi
    rw [offGridGradVec_def]
    dsimp only; rw [hdot1, hdot2]; ring
  have hne : verbatimGrad ≠ trueGrad := by rw [hTrue, hVerb]; linarith [Real.pi_pos]
  have hDeriv : HasDerivAt (fun φ : ℝ ↦ gaussianSurrogateObj 1 y
        (measurementMatrix U0 Hbar Θ
          (offGridSteeringMatrix (1 / 2) ωGrid (Function.update Δφ 0 φ)))
        xPostB 0) trueGrad 0 :=
    hasDerivAt_gaussianSurrogateObj_measurementMatrix_update 1 y U0 Hbar Θ (1 / 2) ωGrid Δφ
      xPostB 0 0
  refine ⟨hTrue, hVerb, hne, hDeriv, fun hbad ↦ hne (hbad.unique hDeriv)⟩

/-- Off-grid offset gradient ascent update (Eq. (54)):
$\Delta\bm{\phi}^{i+1} = \Delta\bm{\phi}^i + \alpha_i \bm{\psi}_{\Delta\bm{\phi}}^{(i)}$. -/
@[nolint defsWithUnderscore]
def offGridGradAscentUpdate {N : ℕ} (Δφ : Fin N → ℝ) (αStep : ℝ) (ψ : Fin N → ℝ) :
    Fin N → ℝ :=
  fun n ↦ Δφ n + αStep * ψ n

/-- Definitional unfolding of `offGridGradAscentUpdate`. -/
theorem offGridGradAscentUpdate_def {N : ℕ} (Δφ : Fin N → ℝ) (αStep : ℝ) (ψ : Fin N → ℝ) :
    offGridGradAscentUpdate Δφ αStep ψ = fun n ↦ Δφ n + αStep * ψ n := by
  rfl

/-- Componentwise evaluation of `offGridGradAscentUpdate`. -/
@[simp, grind =]
lemma offGridGradAscentUpdate_apply {N : ℕ} (Δφ : Fin N → ℝ) (αStep : ℝ) (ψ : Fin N → ℝ)
    (n : Fin N) :
    offGridGradAscentUpdate Δφ αStep ψ n = Δφ n + αStep * ψ n := by
  rfl

/-- The directional inner product of the gradient vector $\bm{\psi}$ with the gradient ascent
displacement $\Delta\bm{\phi}^{i+1} - \Delta\bm{\phi}^i$ equals
$\alpha_i \sum_{n=1}^N (\psi_n)^2$. -/
theorem sum_grad_mul_offGridGradAscentUpdate_sub {N : ℕ} (Δφ : Fin N → ℝ) (αStep : ℝ)
    (ψ : Fin N → ℝ) :
    (∑ n : Fin N, ψ n * (offGridGradAscentUpdate Δφ αStep ψ n - Δφ n)) =
      αStep * ∑ n : Fin N, ψ n ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  rw [offGridGradAscentUpdate_apply]
  ring

/-- For a positive stepsize $\alpha_i > 0$ and a non-stationary gradient vector
$\bm{\psi} \neq \bm{0}$, the gradient ascent update produces a strictly positive first-order
directional ascent $\sum_{n=1}^N \psi_n (\Delta\phi_n^{i+1} - \Delta\phi_n^i) > 0$. -/
theorem sum_grad_mul_offGridGradAscentUpdate_sub_pos {N : ℕ} (Δφ : Fin N → ℝ)
    {αStep : ℝ} (hα : 0 < αStep) {ψ : Fin N → ℝ} (hψ : ∃ n : Fin N, ψ n ≠ 0) :
    0 < ∑ n : Fin N, ψ n * (offGridGradAscentUpdate Δφ αStep ψ n - Δφ n) := by
  rw [sum_grad_mul_offGridGradAscentUpdate_sub]
  rcases hψ with ⟨n0, hn0⟩
  exact mul_pos hα (Finset.sum_pos' (fun n _ ↦ sq_nonneg (ψ n))
    ⟨n0, Finset.mem_univ n0, sq_pos_of_ne_zero hn0⟩)

/-- Exact directional derivative at $\alpha = 0$ of `gaussianSurrogateObj` along the Eq. (54)
ascent path $\alpha \mapsto \Delta\bm{\phi} + \alpha \bm{\psi}$. -/
theorem hasDerivAt_gaussianSurrogateObj_gradAscent {P N : ℕ} (σeSq : ℝ) (y : Fin P → ℂ)
    (W : Matrix (Fin N) (Fin P) ℂ) (dBarRis : ℝ) (ωGrid Δφ ψ : Fin N → ℝ)
    (xPostB : Fin N → ℂ) (vPostB : ℝ) :
    HasDerivAt
      (fun α : ℝ ↦
        gaussianSurrogateObj σeSq y
          (W.conjTranspose *
            offGridSteeringMatrix dBarRis ωGrid (offGridGradAscentUpdate Δφ α ψ))
          xPostB vPostB)
      (∑ j : Fin N, offGridGradVec σeSq y W dBarRis ωGrid Δφ xPostB vPostB j * ψ j) 0 := by
  let a := fun j ↦ ulaSteeringVec N dBarRis (ωGrid j + Δφ j)
  let aDeriv := fun j ↦ ulaSteeringDeriv N dBarRis (ωGrid j + Δφ j)
  let u := fun j ↦ W.conjTranspose.mulVec (a j)
  let uDeriv := fun j ↦ W.conjTranspose.mulVec (aDeriv j)
  let F : ℝ → Matrix (Fin P) (Fin N) ℂ := fun α ↦
    W.conjTranspose * offGridSteeringMatrix dBarRis ωGrid (offGridGradAscentUpdate Δφ α ψ)
  have hF0 : ∀ p j, F 0 p j = u j p := fun p j ↦ by
    simp [F, Matrix.mul_apply, offGridSteeringMatrix_apply, a, u, Matrix.mulVec, dotProduct]
  have h_a : ∀ j m, HasDerivAt
      (fun α : ℝ ↦ ulaSteeringVec N dBarRis (ωGrid j + offGridGradAscentUpdate Δφ α ψ j) m)
      ((ψ j : ℂ) * aDeriv j m) 0 := by
    intro j m
    have h0 : ωGrid j + offGridGradAscentUpdate Δφ 0 ψ j = ωGrid j + Δφ j := by
      simp [offGridGradAscentUpdate_apply]
    have hshift : HasDerivAt (fun α : ℝ ↦ ωGrid j + offGridGradAscentUpdate Δφ α ψ j) (ψ j) 0 := by
      simpa [offGridGradAscentUpdate_apply] using
        (((hasDerivAt_id (0 : ℝ)).mul_const (ψ j)).const_add (Δφ j)).const_add (ωGrid j)
    have hc := (h0 ▸ hasDerivAt_ulaSteeringVec_apply N dBarRis (ωGrid j + Δφ j) m).scomp 0 hshift
    simpa only [Function.comp_def, Complex.real_smul, h0] using hc
  have h_F : ∀ p j, HasDerivAt (fun α : ℝ ↦ F α p j) ((ψ j : ℂ) * uDeriv j p) 0 := by
    intro p j
    have hs := HasDerivAt.fun_sum (fun m (_ : m ∈ Finset.univ) ↦
      (h_a j m).const_mul (W.conjTranspose p m))
    convert hs using 1
    · ext α; simp [F, Matrix.mul_apply, offGridSteeringMatrix_apply]
    · simp only [uDeriv, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have h_res : ∀ p, HasDerivAt (fun α : ℝ ↦ ‖y p - (F α).mulVec xPostB p‖ ^ 2)
      (∑ j : Fin N, ψ j * (2 * (star (-(xPostB j * uDeriv j p)) *
        (offGridResidualVec y W dBarRis ωGrid Δφ xPostB j p - xPostB j * u j p)).re)) 0 := by
    intro p
    have hinner : HasDerivAt (fun α : ℝ ↦ y p - (F α).mulVec xPostB p)
        (-(∑ j : Fin N, (ψ j : ℂ) * (xPostB j * uDeriv j p))) 0 := by
      have hs := (HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) ↦
        (h_F p j).mul_const (xPostB j))).const_sub (y p)
      convert hs using 1
      · ext α; simp [Matrix.mulVec, dotProduct]
      · congr 1; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    have hsq := hasDerivAt_norm_sq hinner
    convert hsq using 1
    have hmul_sum : star (-(∑ j : Fin N, (ψ j : ℂ) * (xPostB j * uDeriv j p))) *
        (y p - (F 0).mulVec xPostB p) = ∑ j : Fin N, (ψ j : ℂ) *
          (star (-(xPostB j * uDeriv j p)) *
            (offGridResidualVec y W dBarRis ωGrid Δφ xPostB j p - xPostB j * u j p)) := by
      rw [star_neg, neg_mul, star_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      have hF0_eq : (F 0).mulVec xPostB p = xPostB j * u j p +
          W.conjTranspose.mulVec (∑ i ∈ Finset.univ.erase j, xPostB i • a i) p := by
        rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hF0]
        congr 1
        · ring
        · simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ ↦ ?_)
          rw [hF0]
          simp only [u, a, Matrix.mulVec, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun m _ ↦ by
            rw [mul_assoc, mul_comm (ulaSteeringVec N dBarRis (ωGrid i + Δφ i) m) (xPostB i)])
      have hres_j : offGridResidualVec y W dBarRis ωGrid Δφ xPostB j p - xPostB j * u j p =
          y p - (F 0).mulVec xPostB p := by
        rw [offGridResidualVec_def, Pi.sub_apply, hF0_eq]
        dsimp only [a]
        ring
      rw [hres_j]
      simp only [Complex.star_def, map_neg, map_mul, Complex.conj_ofReal]
      ring
    rw [hmul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [Complex.re_ofReal_mul]; ring
  have h_tr : HasDerivAt (fun α : ℝ ↦ (Matrix.trace (F α * (F α).conjTranspose)).re)
      (∑ p : Fin P, ∑ j : Fin N, ψ j * (2 * (star (uDeriv j p) * u j p).re)) 0 := by
    have heq : (fun α ↦ (Matrix.trace (F α * (F α).conjTranspose)).re) =
        fun α ↦ ∑ p : Fin P, ∑ j : Fin N, ‖F α p j‖ ^ 2 :=
      funext (fun α ↦ trace_mul_conjTranspose_re (F α))
    rw [heq]
    refine HasDerivAt.fun_sum (fun p _ ↦ HasDerivAt.fun_sum (fun j _ ↦ ?_))
    have hsq := hasDerivAt_norm_sq (h_F p j)
    convert hsq using 1
    rw [hF0, star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
    ring
  have h_res_sum : HasDerivAt
      (fun α : ℝ ↦ ∑ p : Fin P, ‖y p - (F α).mulVec xPostB p‖ ^ 2)
      (∑ p : Fin P, ∑ j : Fin N, ψ j * (2 * (star (-(xPostB j * uDeriv j p)) *
        (offGridResidualVec y W dBarRis ωGrid Δφ xPostB j p - xPostB j * u j p)).re)) 0 :=
    HasDerivAt.fun_sum (fun p _ ↦ h_res p)
  have htot := (h_res_sum.add (h_tr.const_mul vPostB)).const_mul (-(1 / σeSq))
  convert htot using 1
  · ext α; simp only [gaussianSurrogateObj_def]; rfl
  · have hres_swap : (∑ p : Fin P, ∑ j : Fin N, ψ j * (2 * (star (-(xPostB j * uDeriv j p)) *
        (offGridResidualVec y W dBarRis ωGrid Δφ xPostB j p - xPostB j * u j p)).re)) =
        ∑ j : Fin N, ψ j * ∑ p : Fin P, 2 * (star (-(xPostB j * uDeriv j p)) *
          (offGridResidualVec y W dBarRis ωGrid Δφ xPostB j p - xPostB j * u j p)).re := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun j _ ↦ (Finset.mul_sum _ _ _).symm)
    have htr_swap : (∑ p : Fin P, ∑ j : Fin N, ψ j * (2 * (star (uDeriv j p) * u j p).re)) =
        ∑ j : Fin N, ψ j * ∑ p : Fin P, 2 * (star (uDeriv j p) * u j p).re := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun j _ ↦ (Finset.mul_sum _ _ _).symm)
    rw [hres_swap, htr_swap, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [offGridGradVec_eq_sum]
    dsimp only [a, aDeriv, u, uDeriv]
    ring

/-- Exact directional derivative at $\alpha = 0$ of `approxMmSurrogate` along the Eq. (54) ascent
path $\alpha \mapsto \Delta\bm{\phi} + \alpha \bm{\psi}$. -/
theorem hasDerivAt_approxMmSurrogate_gradAscent {P N : ℕ} {σeSq vPostB : ℝ}
    (hσ : 0 < σeSq) (hv : 0 < vPostB) (pPrior : (Fin N → ℂ) → ℝ)
    (hpPrior : ∀ x : Fin N → ℂ, 0 < pPrior x) (y : Fin P → ℂ)
    (W : Matrix (Fin N) (Fin P) ℂ) (dBarRis : ℝ) (ωGrid Δφ ψ : Fin N → ℝ)
    (xPostB : Fin N → ℂ)
    (hPriorInt : Integrable (fun x : Fin N → ℂ ↦
      vecComplexGaussianPdf x xPostB vPostB *
        Real.log (pPrior x / vecComplexGaussianPdf x xPostB vPostB)) volume) :
    HasDerivAt
      (fun α : ℝ ↦
        approxMmSurrogate σeSq pPrior y
          (W.conjTranspose *
            offGridSteeringMatrix dBarRis ωGrid (offGridGradAscentUpdate Δφ α ψ))
          xPostB vPostB)
      (∑ j : Fin N, offGridGradVec σeSq y W dBarRis ωGrid Δφ xPostB vPostB j * ψ j) 0 := by
  have heq : (fun α : ℝ ↦ approxMmSurrogate σeSq pPrior y
        (W.conjTranspose * offGridSteeringMatrix dBarRis ωGrid (offGridGradAscentUpdate Δφ α ψ))
        xPostB vPostB) = fun α : ℝ ↦
      ((∫ x : Fin N → ℂ, vecComplexGaussianPdf x xPostB vPostB *
          Real.log (pPrior x / vecComplexGaussianPdf x xPostB vPostB)) -
        (P : ℝ) * Real.log (Real.pi * σeSq)) +
      gaussianSurrogateObj σeSq y
        (W.conjTranspose * offGridSteeringMatrix dBarRis ωGrid (offGridGradAscentUpdate Δφ α ψ))
        xPostB vPostB :=
    funext (fun α ↦ approxMmSurrogate_eq_const_add_gaussianSurrogateObj hσ hv pPrior hpPrior y _
      xPostB hPriorInt)
  rw [heq]
  exact (hasDerivAt_gaussianSurrogateObj_gradAscent σeSq y W dBarRis ωGrid Δφ ψ xPostB
    vPostB).const_add _

private lemma exists_pos_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hd : 0 < d) :
    ∃ α0 > 0, ∀ α ∈ Set.Ioo 0 α0, f 0 < f α := by
  have hlim := (hf.tendsto_slope_zero).eventually (Ioi_mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at hlim
  rcases Metric.eventually_nhds_iff.mp hlim with ⟨δ, hδ, hBall⟩
  refine ⟨δ, hδ, fun α hα ↦ ?_⟩
  have hlt : 0 < α⁻¹ * (f α - f 0) := by
    have hdist : dist α 0 < δ := by simpa [Real.dist_eq, abs_of_pos hα.1] using hα.2
    simpa using hBall hdist hα.1.ne'
  linarith [pos_of_mul_pos_right hlt (inv_pos.mpr hα.1).le]

/-- At any non-stationary offset $\Delta\bm{\phi}$ with nonzero off-grid gradient
$\bm{\psi} \ne \bm{0}$, sufficiently small positive backtracking stepsizes $\alpha > 0$ strictly
increase `gaussianSurrogateObj`. -/
theorem exists_pos_gaussianSurrogateObj_lt_offGridGradAscentUpdate {P N : ℕ} (σeSq : ℝ)
    (y : Fin P → ℂ) (W : Matrix (Fin N) (Fin P) ℂ) (dBarRis : ℝ) (ωGrid Δφ : Fin N → ℝ)
    (xPostB : Fin N → ℂ) (vPostB : ℝ)
    (hψ : ∃ n : Fin N, offGridGradVec σeSq y W dBarRis ωGrid Δφ xPostB vPostB n ≠ 0) :
    let ψ := offGridGradVec σeSq y W dBarRis ωGrid Δφ xPostB vPostB
    ∃ α0 > 0, ∀ α ∈ Set.Ioo 0 α0,
      gaussianSurrogateObj σeSq y (W.conjTranspose * offGridSteeringMatrix dBarRis ωGrid Δφ)
          xPostB vPostB <
        gaussianSurrogateObj σeSq y
          (W.conjTranspose *
            offGridSteeringMatrix dBarRis ωGrid (offGridGradAscentUpdate Δφ α ψ))
          xPostB vPostB := by
  intro ψ
  rcases hψ with ⟨n0, hn0⟩
  have hd : 0 < ∑ j : Fin N, ψ j * ψ j :=
    Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (ψ j)) ⟨n0, Finset.mem_univ n0, mul_self_pos.mpr hn0⟩
  have h0 : offGridGradAscentUpdate Δφ 0 ψ = Δφ := by ext n; simp [offGridGradAscentUpdate_apply]
  simpa [h0] using exists_pos_lt_of_hasDerivAt_pos
    (hasDerivAt_gaussianSurrogateObj_gradAscent σeSq y W dBarRis ωGrid Δφ ψ xPostB vPostB) hd

/-- At any non-stationary offset $\Delta\bm{\phi}$ with nonzero off-grid gradient
$\bm{\psi} \ne \bm{0}$, sufficiently small positive backtracking stepsizes $\alpha > 0$ strictly
increase `approxMmSurrogate`. -/
theorem exists_pos_approxMmSurrogate_lt_offGridGradAscentUpdate {P N : ℕ} {σeSq vPostB : ℝ}
    (hσ : 0 < σeSq) (hv : 0 < vPostB) (pPrior : (Fin N → ℂ) → ℝ)
    (hpPrior : ∀ x : Fin N → ℂ, 0 < pPrior x) (y : Fin P → ℂ)
    (W : Matrix (Fin N) (Fin P) ℂ) (dBarRis : ℝ) (ωGrid Δφ : Fin N → ℝ)
    (xPostB : Fin N → ℂ)
    (hPriorInt : Integrable (fun x : Fin N → ℂ ↦
      vecComplexGaussianPdf x xPostB vPostB *
        Real.log (pPrior x / vecComplexGaussianPdf x xPostB vPostB)) volume)
    (hψ : ∃ n : Fin N, offGridGradVec σeSq y W dBarRis ωGrid Δφ xPostB vPostB n ≠ 0) :
    let ψ := offGridGradVec σeSq y W dBarRis ωGrid Δφ xPostB vPostB
    ∃ α0 > 0, ∀ α ∈ Set.Ioo 0 α0,
      approxMmSurrogate σeSq pPrior y
          (W.conjTranspose * offGridSteeringMatrix dBarRis ωGrid Δφ) xPostB vPostB <
        approxMmSurrogate σeSq pPrior y
          (W.conjTranspose *
            offGridSteeringMatrix dBarRis ωGrid (offGridGradAscentUpdate Δφ α ψ))
          xPostB vPostB := by
  intro ψ
  rcases exists_pos_gaussianSurrogateObj_lt_offGridGradAscentUpdate σeSq y W dBarRis ωGrid Δφ
      xPostB vPostB hψ with ⟨α0, hα0, hgt⟩
  refine ⟨α0, hα0, fun α hα ↦ ?_⟩
  rw [approxMmSurrogate_eq_const_add_gaussianSurrogateObj hσ hv pPrior hpPrior y _ xPostB hPriorInt,
    approxMmSurrogate_eq_const_add_gaussianSurrogateObj hσ hv pPrior hpPrior y _ xPostB hPriorInt]
  linarith [hgt α hα]

/-- Exact directional derivative at $\alpha = 0$ of `bgApproxMmSurrogate` on the singular
Bernoulli-Gaussian mixture prior along the Eq. (54) ascent path
$\alpha \mapsto \Delta\bm{\phi} + \alpha \bm{\psi}$. -/
theorem hasDerivAt_bgApproxMmSurrogate_gradAscent {P N : ℕ} {lam ρ σeSq vPostB : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hρ : 0 < ρ) (hσ : 0 < σeSq) (hv : 0 < vPostB)
    (ζ : ℂ) (y : Fin P → ℂ) (W : Matrix (Fin N) (Fin P) ℂ) (dBarRis : ℝ)
    (ωGrid Δφ ψ : Fin N → ℝ) (xPostB : Fin N → ℂ) :
    HasDerivAt
      (fun α : ℝ ↦
        bgApproxMmSurrogate lam ζ ρ σeSq y
          (W.conjTranspose *
            offGridSteeringMatrix dBarRis ωGrid (offGridGradAscentUpdate Δφ α ψ))
          xPostB vPostB)
      (∑ j : Fin N, offGridGradVec σeSq y W dBarRis ωGrid Δφ xPostB vPostB j * ψ j) 0 := by
  have heq : (fun α : ℝ ↦ bgApproxMmSurrogate lam ζ ρ σeSq y
        (W.conjTranspose * offGridSteeringMatrix dBarRis ωGrid (offGridGradAscentUpdate Δφ α ψ))
        xPostB vPostB) = fun α : ℝ ↦
      ((∫ x : Fin N → ℂ, vecComplexGaussianPdf x xPostB vPostB *
          Real.log ((lam ^ N * vecComplexGaussianPdf x (fun _ ↦ ζ) ρ) /
            vecComplexGaussianPdf x xPostB vPostB)) -
        (P : ℝ) * Real.log (Real.pi * σeSq)) +
      gaussianSurrogateObj σeSq y
        (W.conjTranspose * offGridSteeringMatrix dBarRis ωGrid (offGridGradAscentUpdate Δφ α ψ))
        xPostB vPostB :=
    funext (fun α ↦ bgApproxMmSurrogate_eq_const_add_gaussianSurrogateObj
      hlam0 hlam1 hρ hσ hv ζ y _ xPostB)
  rw [heq]
  exact (hasDerivAt_gaussianSurrogateObj_gradAscent σeSq y W dBarRis ωGrid Δφ ψ xPostB
    vPostB).const_add _

/-- At any non-stationary offset $\Delta\bm{\phi}$ with nonzero off-grid gradient
$\bm{\psi} \ne \bm{0}$, sufficiently small positive backtracking stepsizes $\alpha > 0$ strictly
increase `bgApproxMmSurrogate` on the singular Bernoulli-Gaussian mixture prior. -/
theorem exists_pos_bgApproxMmSurrogate_lt_offGridGradAscentUpdate {P N : ℕ}
    {lam ρ σeSq vPostB : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hρ : 0 < ρ) (hσ : 0 < σeSq) (hv : 0 < vPostB) (ζ : ℂ) (y : Fin P → ℂ)
    (W : Matrix (Fin N) (Fin P) ℂ) (dBarRis : ℝ) (ωGrid Δφ : Fin N → ℝ)
    (xPostB : Fin N → ℂ)
    (hψ : ∃ n : Fin N, offGridGradVec σeSq y W dBarRis ωGrid Δφ xPostB vPostB n ≠ 0) :
    let ψ := offGridGradVec σeSq y W dBarRis ωGrid Δφ xPostB vPostB
    ∃ α0 > 0, ∀ α ∈ Set.Ioo 0 α0,
      bgApproxMmSurrogate lam ζ ρ σeSq y
          (W.conjTranspose * offGridSteeringMatrix dBarRis ωGrid Δφ) xPostB vPostB <
        bgApproxMmSurrogate lam ζ ρ σeSq y
          (W.conjTranspose *
            offGridSteeringMatrix dBarRis ωGrid (offGridGradAscentUpdate Δφ α ψ))
          xPostB vPostB := by
  intro ψ
  rcases exists_pos_gaussianSurrogateObj_lt_offGridGradAscentUpdate σeSq y W dBarRis ωGrid Δφ
      xPostB vPostB hψ with ⟨α0, hα0, hgt⟩
  refine ⟨α0, hα0, fun α hα ↦ ?_⟩
  rw [bgApproxMmSurrogate_eq_const_add_gaussianSurrogateObj hlam0 hlam1 hρ hσ hv ζ y _ xPostB,
    bgApproxMmSurrogate_eq_const_add_gaussianSurrogateObj hlam0 hlam1 hρ hσ hv ζ y _ xPostB]
  linarith [hgt α hα]

/-- One outer iteration of Algorithm 1 (Recurrent-OAMP, lines 3–12): runs `nInner` inner
Module A/B passes at the current off-grid offset $\Delta\bm{\phi}$, extracts the Module B posterior
state `modB = (xPostB, vPostB)` at $\Delta\bm{\phi}$, and updates $\Delta\bm{\phi}$ via Eq. (54)
gradient ascent, returning `(xPriA, vPriA, ΔφNext, xPostB)` so `roampEstimatedChannel` pairs the
updated offset with the `modB.1` computed prior to the gradient update (Algorithm 1 lines 11–14).
-/
@[nolint defsWithUnderscore]
noncomputable def roampOuterStep {P N : ℕ} (lam σeSq ρ : ℝ) (ζ : ℂ)
    (W : Matrix (Fin N) (Fin P) ℂ) (y : Fin P → ℂ) (dBarRis : ℝ) (ωGrid : Fin N → ℝ)
    (nInner : ℕ) (αStep : ℝ) (xPriA : Fin N → ℂ) (vPriA : ℝ) (Δφ : Fin N → ℝ) :
    (Fin N → ℂ) × ℝ × (Fin N → ℝ) × (Fin N → ℂ) :=
  let F := W.conjTranspose * offGridSteeringMatrix dBarRis ωGrid Δφ
  let innerOut := roampInnerLoop lam σeSq ρ ζ F y nInner xPriA vPriA
  let modB := roampModuleBState lam σeSq ρ ζ F y innerOut.1 innerOut.2
  let ψ := offGridGradVec σeSq y W dBarRis ωGrid Δφ modB.1 modB.2
  (innerOut.1, innerOut.2, offGridGradAscentUpdate Δφ αStep ψ, modB.1)

/-- Definitional unfolding of `roampOuterStep`. -/
theorem roampOuterStep_def {P N : ℕ} (lam σeSq ρ : ℝ) (ζ : ℂ)
    (W : Matrix (Fin N) (Fin P) ℂ) (y : Fin P → ℂ) (dBarRis : ℝ) (ωGrid : Fin N → ℝ)
    (nInner : ℕ) (αStep : ℝ) (xPriA : Fin N → ℂ) (vPriA : ℝ) (Δφ : Fin N → ℝ) :
    roampOuterStep lam σeSq ρ ζ W y dBarRis ωGrid nInner αStep xPriA vPriA Δφ =
      (let F := W.conjTranspose * offGridSteeringMatrix dBarRis ωGrid Δφ
       let innerOut := roampInnerLoop lam σeSq ρ ζ F y nInner xPriA vPriA
       let modB := roampModuleBState lam σeSq ρ ζ F y innerOut.1 innerOut.2
       let ψ := offGridGradVec σeSq y W dBarRis ωGrid Δφ modB.1 modB.2
       (innerOut.1, innerOut.2, offGridGradAscentUpdate Δφ αStep ψ, modB.1)) := by
  rfl

/-- Iterated Algorithm 1 outer R-OAMP loop starting from line 1 initialization
$(\bm{0}, \lambda\rho, \bm{0})$ (paired with its Module B posterior mean at `Δφ = 0`), with
per-iteration stepsize schedule `αSteps`. -/
@[nolint defsWithUnderscore]
noncomputable def roampOuterLoop {P N : ℕ} (lam σeSq ρ : ℝ) (ζ : ℂ)
    (W : Matrix (Fin N) (Fin P) ℂ) (y : Fin P → ℂ) (dBarRis : ℝ) (ωGrid : Fin N → ℝ)
    (nInner : ℕ) (αSteps : ℕ → ℝ) :
    ℕ → (Fin N → ℂ) × ℝ × (Fin N → ℝ) × (Fin N → ℂ)
  | 0 =>
    let F0 := W.conjTranspose * offGridSteeringMatrix dBarRis ωGrid (roampInitΔφ N)
    let xPostB0 :=
      (roampModuleBState lam σeSq ρ ζ F0 y (roampInitXPriA N) (roampInitVPriA lam ρ)).1
    (roampInitXPriA N, roampInitVPriA lam ρ, roampInitΔφ N, xPostB0)
  | i + 1 =>
    let st := roampOuterLoop lam σeSq ρ ζ W y dBarRis ωGrid nInner αSteps i
    roampOuterStep lam σeSq ρ ζ W y dBarRis ωGrid nInner (αSteps i) st.1 st.2.1 st.2.2.1

/-- Base equation (`nOuter = 0`) for `roampOuterLoop`. -/
theorem roampOuterLoop_zero {P N : ℕ} (lam σeSq ρ : ℝ) (ζ : ℂ)
    (W : Matrix (Fin N) (Fin P) ℂ) (y : Fin P → ℂ) (dBarRis : ℝ) (ωGrid : Fin N → ℝ)
    (nInner : ℕ) (αSteps : ℕ → ℝ) :
    roampOuterLoop lam σeSq ρ ζ W y dBarRis ωGrid nInner αSteps 0 =
      (let F0 := W.conjTranspose * offGridSteeringMatrix dBarRis ωGrid (roampInitΔφ N)
       let xPostB0 :=
         (roampModuleBState lam σeSq ρ ζ F0 y (roampInitXPriA N) (roampInitVPriA lam ρ)).1
       (roampInitXPriA N, roampInitVPriA lam ρ, roampInitΔφ N, xPostB0)) := by
  rfl

/-- Successor step identity for `roampOuterLoop`. -/
theorem roampOuterLoop_succ {P N : ℕ} (lam σeSq ρ : ℝ) (ζ : ℂ)
    (W : Matrix (Fin N) (Fin P) ℂ) (y : Fin P → ℂ) (dBarRis : ℝ) (ωGrid : Fin N → ℝ)
    (nInner : ℕ) (αSteps : ℕ → ℝ) (i : ℕ) :
    roampOuterLoop lam σeSq ρ ζ W y dBarRis ωGrid nInner αSteps (i + 1) =
      let st := roampOuterLoop lam σeSq ρ ζ W y dBarRis ωGrid nInner αSteps i
      roampOuterStep lam σeSq ρ ζ W y dBarRis ωGrid nInner (αSteps i) st.1 st.2.1 st.2.2.1 := by
  rfl

/-- Final Algorithm 1 estimated HAP-UAV channel vector
$\hat{\bm{h}} = \bm{A}(\Delta\bm{\phi}^{I_{\mathrm{out}}})\bm{x}_B^{\mathrm{post}}$ (line 14),
pairing the updated offset $\Delta\bm{\phi}^{I_{\mathrm{out}}}$ (`st.2.2.1`) with the Module B
posterior mean $\bm{x}_B^{\mathrm{post}}$ (`st.2.2.2`) computed prior to the final gradient ascent
step (line 11). -/
@[nolint defsWithUnderscore]
noncomputable def roampEstimatedChannel {P N : ℕ} (lam σeSq ρ : ℝ) (ζ : ℂ)
    (W : Matrix (Fin N) (Fin P) ℂ) (y : Fin P → ℂ) (dBarRis : ℝ) (ωGrid : Fin N → ℝ)
    (nOuter nInner : ℕ) (αSteps : ℕ → ℝ) : Fin N → ℂ :=
  let st := roampOuterLoop lam σeSq ρ ζ W y dBarRis ωGrid nInner αSteps nOuter
  offGridChannelVec dBarRis ωGrid st.2.2.1 st.2.2.2

/-- Definitional unfolding of `roampEstimatedChannel`. -/
theorem roampEstimatedChannel_def {P N : ℕ} (lam σeSq ρ : ℝ) (ζ : ℂ)
    (W : Matrix (Fin N) (Fin P) ℂ) (y : Fin P → ℂ) (dBarRis : ℝ) (ωGrid : Fin N → ℝ)
    (nOuter nInner : ℕ) (αSteps : ℕ → ℝ) :
    roampEstimatedChannel lam σeSq ρ ζ W y dBarRis ωGrid nOuter nInner αSteps =
      (let st := roampOuterLoop lam σeSq ρ ζ W y dBarRis ωGrid nInner αSteps nOuter
       offGridChannelVec dBarRis ωGrid st.2.2.1 st.2.2.2) := by
  rfl

/-- Explicit `nOuter = 1, nInner = 1` witness for Algorithm 1 (`roampOuterLoop` and
`roampEstimatedChannel`) on $P = N = 2$, $\lambda = 1/2$, $\sigma_e^2 = \rho = 1$, $\zeta = 0$,
$\bar{d}_{\mathrm{RIS}} = 1/2$, $\widehat{\bm{\omega}} = [0, \pi/2]^{\mathrm{T}}$,
$\bm{W} = \frac{1}{2}\begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$, $\bm{y} = [1, i]^{\mathrm{T}}$,
and stepsize $\alpha_0 = 1$: proves $\Delta\bm{\phi}^{(1)} \neq \bm{0}$,
$0 < v_A^{\mathrm{pri},(1)}$, and that `roampEstimatedChannel` pairs $\Delta\bm{\phi}^{(1)}$ with
the pre-ascent Module B posterior mean $\bm{x}_B^{\mathrm{post}}(\Delta\bm{\phi}^{(0)})$,
yielding a strictly distinct channel vector from a stale re-evaluation at
$\Delta\bm{\phi}^{(1)}$. -/
theorem roampEstimatedChannel_one_witness :
    let W : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • !![1, 1; 1, -1]
    let y : Fin 2 → ℂ := ![1, Complex.I]
    let ωGrid : Fin 2 → ℝ := ![0, Real.pi / 2]
    let αSteps : ℕ → ℝ := fun _ ↦ 1
    let st := roampOuterLoop (1 / 2) 1 1 0 W y (1 / 2) ωGrid 1 αSteps 1
    let F0 := W.conjTranspose * offGridSteeringMatrix (1 / 2) ωGrid 0
    let F1 := W.conjTranspose * offGridSteeringMatrix (1 / 2) ωGrid st.2.2.1
    let modB0 := roampModuleBState (1 / 2) 1 1 0 F0 y st.1 st.2.1
    let modBStale := roampModuleBState (1 / 2) 1 1 0 F1 y st.1 st.2.1
    st.2.2.1 ≠ 0 ∧
      0 < st.2.1 ∧
      st.2.2.2 = modB0.1 ∧
      roampEstimatedChannel (1 / 2) 1 1 0 W y (1 / 2) ωGrid 1 1 αSteps =
        offGridChannelVec (1 / 2) ωGrid st.2.2.1 modB0.1 ∧
      roampEstimatedChannel (1 / 2) 1 1 0 W y (1 / 2) ωGrid 1 1 αSteps ≠
        offGridChannelVec (1 / 2) ωGrid st.2.2.1 modBStale.1 := by
  intro W y ωGrid αSteps st F0 F1 modB0 modBStale
  have hA0 : offGridSteeringMatrix (1 / 2) ωGrid 0 = !![1, 1; 1, -1] := by
    ext m j
    fin_cases m <;> fin_cases j
    · simp [ωGrid, ulaSteeringVec_apply, offGridSteeringMatrix_apply]
    · simp [ωGrid, ulaSteeringVec_apply, offGridSteeringMatrix_apply]
    · simp [ωGrid, ulaSteeringVec_apply, offGridSteeringMatrix_apply]
    · dsimp
      simp only [one_div, Fin.isValue, offGridSteeringMatrix_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.zero_apply, add_zero, ulaSteeringVec_apply,
        Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.cast_one, Complex.ofReal_one, mul_one,
        Complex.ofReal_inv, Complex.ofReal_ofNat, Real.sin_pi_div_two, neg_mul, ωGrid]
      rw [show -(Complex.I * (2 * (Real.pi : ℂ) * 2⁻¹)) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hW_conj : W.conjTranspose = W := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W]
  have hF0 : F0 = 1 := by
    dsimp only [F0]
    rw [hW_conj, hA0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hF0_mul : ∀ x : Fin 2 → ℂ, F0.mulVec x = x := fun x ↦ by rw [hF0, Matrix.one_mulVec]
  have hmodB_of_one : ∀ (xPri : Fin 2 → ℂ) {vPri : ℝ}, 0 < vPri →
      let mod := roampModuleBState (1 / 2) 1 1 0 F0 y xPri vPri
      mod.1 = bgPostMean (1 / 2) y 0 1 1 ∧ mod.2 = bgPostVar (1 / 2) y 0 1 1 := by
    intro xPri vPri hv
    dsimp only
    rw [roampModuleBState_def, hF0]
    have hvsum : vPri + 1 ≠ 0 := by linarith
    have hvPost : lmmsePostVar 2 2 vPri 1 = vPri / (vPri + 1) := by
      rw [lmmsePostVar_def]
      field_simp [hvsum]
      ring
    have hvPriB : extrinsicVar (vPri / (vPri + 1)) vPri = 1 := by
      rw [hvPost.symm, extrinsicVar_lmmsePostVar (by decide) (by decide) hv one_pos]
      norm_num
    have hxPriB :
        extrinsicMean (lmmsePostMean xPri vPri 1 1 y) xPri (vPri / (vPri + 1)) vPri = y := by
      ext n
      rw [extrinsicMean_apply, lmmsePostMean_def, hvPriB]
      simp only [Matrix.conjTranspose_one, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, Complex.ofReal_one, one_mul]
      have hv_c : (vPri : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
      have hvs_c : (vPri : ℂ) + 1 ≠ 0 := by exact_mod_cast hvsum
      push_cast
      field_simp [hv_c, hvs_c]
      ring
    dsimp only
    rw [hvPost, hvPriB, hxPriB]
    exact ⟨rfl, rfl⟩
  let π0 : ℝ := bgActiveProb (1 / 2) 1 0 1 1
  have hπ0_mem : π0 ∈ Set.Ioo 0 1 :=
    bgActiveProb_mem_Ioo (by norm_num) (by norm_num) one_pos one_pos 1 0
  have hπ0_pos : 0 < π0 := hπ0_mem.1
  have hπ0_lt : π0 < 1 := hπ0_mem.2
  have hπ1_eq : bgActiveProb (1 / 2) Complex.I 0 1 1 = π0 := by
    dsimp only [π0]
    simp only [bgActiveProb_def, bgPosteriorNorm_def, sub_zero, complexGaussianPdf_def]
    have hnormI : ‖(0 : ℂ) - Complex.I‖ ^ 2 = ‖(0 : ℂ) - 1‖ ^ 2 := by simp
    rw [hnormI]
  have hbgMean : bgPostMean (1 / 2) y 0 1 1 = fun n ↦ ((π0 / 2 : ℝ) : ℂ) * y n := by
    ext n
    rw [bgPostMean_def]
    fin_cases n <;>
      dsimp <;>
      rw [bgActiveMean_def] <;>
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, hπ1_eq]
    · change (π0 : ℂ) * (((1 / (1 + 1) : ℝ) : ℂ) * 1 + ((1 / (1 + 1) : ℝ) : ℂ) * 0) =
        ((π0 / 2 : ℝ) : ℂ) * 1
      push_cast; ring
    · push_cast; ring
  have hvPostB_eq : bgPostVar (1 / 2) y 0 1 1 = π0 * (3 - π0) / 4 := by
    rw [bgPostVar_def, Fin.sum_univ_two]
    have hm0 : ‖bgActiveMean (y 0) 0 1 1‖ ^ 2 = 1 / 4 := by
      simp [y, bgActiveMean_def]
      norm_num
    have hm1 : ‖bgActiveMean (y 1) 0 1 1‖ ^ 2 = 1 / 4 := by
      simp only [y, Matrix.cons_val_one, Matrix.cons_val_fin_one, bgActiveMean_def, mul_zero,
        add_zero]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      norm_num
    have hp0 : bgActiveProb (1 / 2) (y 0) 0 1 1 = π0 := rfl
    have hp1 : bgActiveProb (1 / 2) (y 1) 0 1 1 = π0 := hπ1_eq
    rw [hp0, hp1, hm0, hm1]
    ring
  have hvPostB_pos : 0 < bgPostVar (1 / 2) y 0 1 1 :=
    bgPostVar_pos (by decide) (by norm_num) (by norm_num) one_pos one_pos y 0
  have hvPostB_lt : bgPostVar (1 / 2) y 0 1 1 < 1 := by
    rw [hvPostB_eq]
    nlinarith [sq_nonneg (1 - π0)]
  have hInner1 :
      let inn := roampInnerLoop (1 / 2) 1 1 0 F0 y 1 (roampInitXPriA 2) (roampInitVPriA (1 / 2) 1)
      let c := (π0 * (1 - π0) / 4) / (1 - bgPostVar (1 / 2) y 0 1 1)
      inn.1 = (fun n ↦ ((-c : ℝ) : ℂ) * y n) ∧
        inn.2 = bgPostVar (1 / 2) y 0 1 1 / (1 - bgPostVar (1 / 2) y 0 1 1) ∧
        0 < inn.2 := by
    have hroamp1 :
        roampInnerLoop (1 / 2) 1 1 0 F0 y 1 (roampInitXPriA 2) (roampInitVPriA (1 / 2) 1) =
          roampInnerStep (1 / 2) 1 1 0 F0 y (roampInitXPriA 2) (roampInitVPriA (1 / 2) 1) := by
      rw [roampInnerLoop_succ, roampInnerLoop_zero]
    rw [hroamp1, roampInnerStep_def, roampInitXPriA_def, roampInitVPriA_def, hF0]
    have hv0 : (1 / 2 : ℝ) * 1 = 1 / 2 := mul_one _
    rw [hv0]
    have hvPost0 : lmmsePostVar 2 2 (1 / 2) 1 = 1 / 3 := by rw [lmmsePostVar_def]; norm_num
    have hvPriB0 : extrinsicVar (1 / 3) (1 / 2) = 1 := by rw [extrinsicVar_def]; norm_num
    have hxPriB0 : extrinsicMean (lmmsePostMean 0 (1 / 2) 1 1 y) 0 (1 / 3) (1 / 2) = y := by
      ext n
      rw [extrinsicMean_apply, lmmsePostMean_def, hvPriB0]
      simp only [Matrix.conjTranspose_one, Matrix.one_mulVec, Matrix.mulVec_zero, Pi.zero_apply,
        zero_add, sub_zero, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    dsimp only
    rw [hvPost0, hvPriB0, hxPriB0]
    set vB := bgPostVar (1 / 2) y 0 1 1
    have hvext_eq : extrinsicVar vB 1 = vB / (1 - vB) := by
      rw [extrinsicVar_eq_mul_div_sub hvPostB_pos.ne' one_ne_zero, mul_one]
    have hvext_pos : 0 < vB / (1 - vB) := div_pos hvPostB_pos (sub_pos.mpr hvPostB_lt)
    refine ⟨?_, hvext_eq, hvext_eq ▸ hvext_pos⟩
    ext n
    rw [extrinsicMean_apply, hbgMean, hvext_eq]
    have hvB_ne : (vB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvPostB_pos.ne'
    have h1vB_ne : (1 : ℂ) - (vB : ℂ) ≠ 0 := by
      exact_mod_cast (sub_pos.mpr hvPostB_lt).ne'
    have hid_sub : π0 / 2 - vB = -(π0 * (1 - π0) / 4) := by
      rw [show vB = π0 * (3 - π0) / 4 from hvPostB_eq]
      ring
    calc
      ((vB / (1 - vB) : ℝ) : ℂ) *
          ((1 / vB : ℂ) * (((π0 / 2 : ℝ) : ℂ) * y n) - (1 / 1 : ℂ) * y n)
        = (((π0 / 2 - vB) / (1 - vB) : ℝ) : ℂ) * y n := by
            push_cast
            field_simp [hvB_ne, h1vB_ne]
      _ = ((-((π0 * (1 - π0) / 4) / (1 - vB)) : ℝ) : ℂ) * y n := by
            rw [hid_sub]
            push_cast
            ring
  have hst_inner : st.1 =
      (roampInnerLoop (1 / 2) 1 1 0 F0 y 1 (roampInitXPriA 2) (roampInitVPriA (1 / 2) 1)).1 ∧
      st.2.1 =
      (roampInnerLoop (1 / 2) 1 1 0 F0 y 1 (roampInitXPriA 2) (roampInitVPriA (1 / 2) 1)).2 := by
    dsimp only [st]
    rw [roampOuterLoop_succ, roampOuterLoop_zero, roampOuterStep_def]
    simp only [roampInitΔφ_def]
    exact ⟨rfl, rfl⟩
  have hst_eq : st =
      let mod0 := roampModuleBState (1 / 2) 1 1 0 F0 y st.1 st.2.1
      let ψ := offGridGradVec 1 y W (1 / 2) ωGrid 0 mod0.1 mod0.2
      (st.1, st.2.1, offGridGradAscentUpdate 0 1 ψ, mod0.1) := by
    dsimp only [st]
    rw [roampOuterLoop_succ, roampOuterLoop_zero, roampOuterStep_def]
    simp only [roampInitΔφ_def, αSteps]
    rw [← hst_inner.1, ← hst_inner.2]
  have hv1_pos : 0 < st.2.1 := hst_inner.2 ▸ hInner1.2.2
  have hmod0 : modB0.1 = bgPostMean (1 / 2) y 0 1 1 ∧ modB0.2 = bgPostVar (1 / 2) y 0 1 1 :=
    hmodB_of_one st.1 hv1_pos
  have hst_mod0 : st.2.2.2 = modB0.1 := by
    rw [hst_eq]
  have hψ0 :
      offGridGradVec 1 y W (1 / 2) ωGrid 0 modB0.1 modB0.2 0 =
        Real.pi * (π0 / 2) * (1 - π0 / 2) := by
    rw [offGridGradVec_def, hmod0.1, hbgMean]
    simp only [Pi.zero_apply, add_zero]
    have ha0 : ulaSteeringVec 2 (1 / 2) (ωGrid 0) = ![1, 1] := by
      ext m; fin_cases m <;> simp [ωGrid]
    have ha0D : ulaSteeringDeriv 2 (1 / 2) (ωGrid 0) = ![0, -Complex.I * Real.pi] := by
      ext m
      fin_cases m
      · simp [ωGrid, ulaSteeringDeriv_apply]
      · simp [ωGrid, ulaSteeringDeriv_apply]; ring
    have ha1 : ulaSteeringVec 2 (1 / 2) (ωGrid 1) = ![1, -1] := by
      ext m
      fin_cases m
      · simp [ωGrid]
      · simp only [ωGrid, Matrix.cons_val_one, Matrix.cons_val_fin_one, ulaSteeringVec_apply,
          Nat.cast_one, Real.sin_pi_div_two]
        have hexp : Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (1 / 2)))) = -1 := by
          rw [show -(Complex.I * (2 * (Real.pi : ℂ) * (1 / 2))) = -((Real.pi : ℂ) * Complex.I)
            by ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        simpa using hexp
    have hWW : (W * W.conjTranspose).mulVec ![1, 1] = ![1 / 2, 1 / 2] := by
      rw [hW_conj]
      ext m
      fin_cases m <;>
        simp [W, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two] <;> ring
    have hdot1 : (dotProduct (star (ulaSteeringDeriv 2 (1 / 2) (ωGrid 0)))
        ((W * W.conjTranspose).mulVec (ulaSteeringVec 2 (1 / 2) (ωGrid 0)))).re = 0 := by
      rw [ha0, ha0D, hWW]
      simp [dotProduct, Fin.sum_univ_two]
    have hres0 : offGridResidualVec y W (1 / 2) ωGrid 0 (fun n ↦ ((π0 / 2 : ℝ) : ℂ) * y n) 0 =
        ![1, (1 - π0 / 2) * Complex.I] := by
      rw [offGridResidualVec_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
        Finset.sum_singleton]
      simp only [Pi.zero_apply, add_zero]
      rw [ha1, hW_conj]
      ext m
      fin_cases m
      · simp [y, W]
      · simp [y, W]
        ring
    have hφ2 :
        W.mulVec (offGridGradPhi2 1 (((π0 / 2 : ℝ) : ℂ) * y 0)
          (offGridResidualVec y W (1 / 2) ωGrid 0 (fun n ↦ ((π0 / 2 : ℝ) : ℂ) * y n) 0)) 1 =
        ((π0 / 4 : ℝ) : ℂ) * (1 - ((1 - π0 / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [hres0, offGridGradPhi2_def]
      simp only [y, Matrix.cons_val_zero, mul_one, Complex.star_def, Complex.conj_ofReal,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, W, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, Pi.smul_apply]
      push_cast
      ring
    rw [hdot1, mul_zero, zero_mul, zero_add, ha0D]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero, star_zero,
      zero_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add, hφ2]
    have hre : (star (-Complex.I * (Real.pi : ℂ)) *
        (((π0 / 4 : ℝ) : ℂ) * (1 - ((1 - π0 / 2 : ℝ) : ℂ) * Complex.I))).re =
        Real.pi * (π0 / 4) * (1 - π0 / 2) := by
      rw [Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      calc
        ((Complex.I * (Real.pi : ℂ)) *
            (((π0 / 4 : ℝ) : ℂ) * (1 - ((1 - π0 / 2 : ℝ) : ℂ) * Complex.I))).re
          = (((Real.pi * (π0 / 4) * (1 - π0 / 2) : ℝ) : ℂ) +
              ((Real.pi * (π0 / 4) : ℝ) : ℂ) * Complex.I).re := by
              congr 1
              push_cast
              have hI2 := Complex.I_mul_I
              calc
                Complex.I * (Real.pi : ℂ) * ((π0 : ℂ) / 4 * (1 - (1 - (π0 : ℂ) / 2) * Complex.I))
                  = -(Complex.I * Complex.I) * (Real.pi : ℂ) * ((π0 : ℂ) / 4) * (1 - (π0 : ℂ) / 2) +
                      (Real.pi : ℂ) * ((π0 : ℂ) / 4) * Complex.I := by ring
                _ = (Real.pi : ℂ) * ((π0 : ℂ) / 4) * (1 - (π0 : ℂ) / 2) +
                      (Real.pi : ℂ) * ((π0 : ℂ) / 4) * Complex.I := by rw [hI2]; ring
        _ = Real.pi * (π0 / 4) * (1 - π0 / 2) := by
              simp [Complex.add_re, Complex.ofReal_re]
    rw [hre]
    ring
  have hψ1 : offGridGradVec 1 y W (1 / 2) ωGrid 0 modB0.1 modB0.2 1 = 0 := by
    rw [offGridGradVec_def]
    simp only [Pi.zero_apply, add_zero]
    have ha1D : ulaSteeringDeriv 2 (1 / 2) (ωGrid 1) = 0 := by
      ext m
      fin_cases m
      · simp [ωGrid, ulaSteeringDeriv_apply]
      · simp [ωGrid, ulaSteeringDeriv_apply, Real.cos_pi_div_two]
    rw [ha1D]
    simp [dotProduct]
  have hΔφ0 : st.2.2.1 0 = Real.pi * (π0 / 2) * (1 - π0 / 2) := by
    rw [hst_eq]
    dsimp only
    change 0 + 1 * offGridGradVec 1 y W (1 / 2) ωGrid 0 modB0.1 modB0.2 0 = _
    rw [hψ0, zero_add, one_mul]
  have hΔφ1 : st.2.2.1 1 = 0 := by
    rw [hst_eq]
    dsimp only
    change 0 + 1 * offGridGradVec 1 y W (1 / 2) ωGrid 0 modB0.1 modB0.2 1 = 0
    rw [hψ1, mul_zero, add_zero]
  have hΔφ0_pos : 0 < st.2.2.1 0 := by
    rw [hΔφ0]
    have h1 : 0 < π0 / 2 := by linarith
    have h2 : 0 < 1 - π0 / 2 := by linarith
    exact mul_pos (mul_pos Real.pi_pos h1) h2
  have hΔφ0_lt : st.2.2.1 0 < Real.pi / 2 := by
    rw [hΔφ0]
    have hle : (π0 / 2) * (1 - π0 / 2) ≤ 1 / 4 := by nlinarith [sq_nonneg (π0 / 2 - 1 / 2)]
    nlinarith [Real.pi_pos]
  have hΔφ_ne : st.2.2.1 ≠ 0 := fun h ↦ hΔφ0_pos.ne' (congrFun h 0)
  have hEst_eq : roampEstimatedChannel (1 / 2) 1 1 0 W y (1 / 2) ωGrid 1 1 αSteps =
      offGridChannelVec (1 / 2) ωGrid st.2.2.1 modB0.1 := by
    rw [roampEstimatedChannel_def]
    exact congrArg (offGridChannelVec (1 / 2) ωGrid st.2.2.1) hst_mod0
  let θ : ℝ := Real.pi * Real.sin (st.2.2.1 0)
  have hsin0_pos : 0 < Real.sin (st.2.2.1 0) :=
    Real.sin_pos_of_pos_of_lt_pi hΔφ0_pos (by linarith)
  have hsin0_lt : Real.sin (st.2.2.1 0) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ hΔφ0_lt
  have hθ_pos : 0 < θ := mul_pos Real.pi_pos hsin0_pos
  have hθ_lt : θ < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hsin0_lt
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hcosθ_lt : Real.cos θ < 1 := by
    have hsq : Real.cos θ ^ 2 < 1 := by nlinarith [Real.cos_sq_add_sin_sq θ, hsinθ_pos]
    nlinarith
  let ξ : ℂ := ((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * Complex.I
  have hA1 : offGridSteeringMatrix (1 / 2) ωGrid st.2.2.1 = !![1, 1; ξ, -1] := by
    ext m j
    fin_cases m <;> fin_cases j <;> dsimp
    · simp [ωGrid, ulaSteeringVec_apply, offGridSteeringMatrix_apply]
    · simp [ωGrid, ulaSteeringVec_apply, offGridSteeringMatrix_apply]
    · have hexp1 :
          offGridSteeringMatrix (1 / 2) ωGrid st.2.2.1 1 0 =
            Complex.exp (-((θ : ℂ) * Complex.I)) := by
        simp only [ωGrid, offGridSteeringMatrix_apply, ulaSteeringVec_apply]
        congr 1
        dsimp only [θ]
        rw [show ![(0 : ℝ), Real.pi / 2] 0 = (0 : ℝ) from rfl]
        push_cast
        simp only [Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.cast_one, mul_one, zero_add]
        ring
      change offGridSteeringMatrix (1 / 2) ωGrid st.2.2.1 1 0 = ξ
      rw [hexp1, show -((θ : ℂ) * Complex.I) = (-θ : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      dsimp only [ξ]
      ring
    · simp only [ωGrid, offGridSteeringMatrix_apply, ulaSteeringVec_apply]
      rw [show ![(0 : ℝ), Real.pi / 2] 1 = Real.pi / 2 from rfl, hΔφ1, add_zero,
        Real.sin_pi_div_two]
      have hexp : Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * 1 * (1 / 2) * 1))) = -1 := by
        rw [show -(Complex.I * (2 * (Real.pi : ℂ) * 1 * (1 / 2) * 1)) = -((Real.pi : ℂ) * Complex.I)
          by ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      simpa using hexp
  have hF1 : F1 = !![(1 + ξ) / 2, 0; (1 - ξ) / 2, 1] := by
    dsimp only [F1]
    rw [hW_conj, hA1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  let cInner : ℝ := (π0 * (1 - π0) / 4) / (1 - bgPostVar (1 / 2) y 0 1 1)
  have hcInner_pos : 0 < cInner :=
    div_pos (div_pos (mul_pos hπ0_pos (sub_pos.mpr hπ0_lt)) (by norm_num))
      (sub_pos.mpr hvPostB_lt)
  have hPriB_stale1 :
      let vPostA := lmmsePostVar 2 2 st.2.1 1
      let xPostA := lmmsePostMean st.1 st.2.1 1 F1 y
      extrinsicMean xPostA st.1 vPostA st.2.1 1 =
        Complex.I + ((cInner / 2 : ℝ) : ℂ) * (1 - ξ) := by
    dsimp only
    have hv1_sum : st.2.1 + 1 ≠ 0 := by linarith
    have hvPost : lmmsePostVar 2 2 st.2.1 1 = st.2.1 / (st.2.1 + 1) := by
      rw [lmmsePostVar_def]
      field_simp [hv1_sum]
      ring
    have hvPriB : extrinsicVar (st.2.1 / (st.2.1 + 1)) st.2.1 = 1 := by
      rw [hvPost.symm, extrinsicVar_lmmsePostVar (by decide) (by decide) hv1_pos one_pos]
      norm_num
    rw [hvPost, extrinsicMean_apply, hvPriB, lmmsePostMean_def]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul]
    have hF1H_row1 : (F1.conjTranspose.mulVec (y - F1.mulVec st.1)) 1 =
        (y 1 - (F1.mulVec st.1) 1) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hF1]
    have hF1_row1 : (F1.mulVec st.1) 1 = (1 - ξ) / 2 * st.1 0 + st.1 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hF1]
    have hst10 : st.1 0 = ((-cInner : ℝ) : ℂ) := by
      rw [hst_inner.1, hInner1.1]
      simp [y, cInner]
    rw [hF1H_row1, hF1_row1]
    have hv_c : (st.2.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv1_pos.ne'
    have hvs_c : (st.2.1 : ℂ) + 1 ≠ 0 := by exact_mod_cast hv1_sum
    have hsimpl :
        (1 : ℂ) / ((st.2.1 : ℂ) / ((st.2.1 : ℂ) + 1)) *
            (st.1 1 + ((st.2.1 : ℂ) / ((st.2.1 : ℂ) + 1)) *
              (y 1 - ((1 - ξ) / 2 * st.1 0 + st.1 1))) -
          1 / (st.2.1 : ℂ) * st.1 1 =
        y 1 - (1 - ξ) / 2 * st.1 0 := by
      field_simp [hv_c, hvs_c]
      ring
    push_cast at hsimpl ⊢
    rw [hsimpl, hst10]
    simp only [y, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    ring
  have hStale_re_pos : 0 < (modBStale.1 1).re := by
    dsimp only [modBStale]
    rw [roampModuleBState_def]
    dsimp only
    rw [bgPostMean_def]
    dsimp only
    have hvPriB_eq : extrinsicVar (lmmsePostVar 2 2 st.2.1 1) st.2.1 = 1 := by
      rw [extrinsicVar_lmmsePostVar (by decide) (by decide) hv1_pos one_pos]
      norm_num
    let xB := extrinsicMean (lmmsePostMean st.1 st.2.1 1 F1 y) st.1
      (lmmsePostVar 2 2 st.2.1 1) st.2.1
    let pStale := bgActiveProb (1 / 2) (xB 1) 0 1 1
    have hpStale_pos : 0 < pStale :=
      (bgActiveProb_mem_Ioo (by norm_num) (by norm_num) one_pos one_pos (xB 1) 0).1
    have hxB1 : xB 1 = Complex.I + ((cInner / 2 : ℝ) : ℂ) * (1 - ξ) := hPriB_stale1
    have hact1 : bgActiveMean (xB 1) 0 1 1 = ((1 / 2 : ℝ) : ℂ) * xB 1 := by
      rw [bgActiveMean_def]
      push_cast
      ring
    change 0 < ((bgActiveProb (1 / 2) (xB 1) 0
        (extrinsicVar (lmmsePostVar 2 2 st.2.1 1) st.2.1) 1 : ℂ) *
      bgActiveMean (xB 1) 0 (extrinsicVar (lmmsePostVar 2 2 st.2.1 1) st.2.1) 1).re
    rw [hvPriB_eq]
    change 0 < ((pStale : ℂ) * bgActiveMean (xB 1) 0 1 1).re
    rw [hact1, hxB1]
    have hre_xB : (Complex.I + ((cInner / 2 : ℝ) : ℂ) * (1 - ξ)).re =
        (cInner / 2) * (1 - Real.cos θ) := by
      dsimp only [ξ]
      simp only [Complex.add_re, Complex.I_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.I_im]
      ring
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, hre_xB]
    exact mul_pos (mul_pos hpStale_pos (by norm_num))
      (mul_pos (by positivity) (sub_pos.mpr hcosθ_lt))
  have hmod0_re : (modB0.1 1).re = 0 := by
    rw [hmod0.1, hbgMean]
    simp [y]
  have hCh_ne :
      offGridChannelVec (1 / 2) ωGrid st.2.2.1 modB0.1 ≠
        offGridChannelVec (1 / 2) ωGrid st.2.2.1 modBStale.1 := by
    intro hEq
    have h0 : modB0.1 0 + modB0.1 1 = modBStale.1 0 + modBStale.1 1 := by
      have hc := congrFun hEq 0
      simpa only [offGridChannelVec_def, hA1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        one_mul] using hc
    have h1 : ξ * modB0.1 0 - modB0.1 1 = ξ * modBStale.1 0 - modBStale.1 1 := by
      have hc := congrFun hEq 1
      simpa only [offGridChannelVec_def, hA1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        one_mul, neg_mul, ← sub_eq_add_neg] using hc
    have hdiff0 : (1 + ξ) * (modB0.1 0 - modBStale.1 0) = 0 := by
      linear_combination h0 + h1
    have h1ξ_ne : 1 + ξ ≠ 0 := by
      intro hz
      have him := congrArg Complex.im hz
      dsimp only [ξ] at him
      simp only [Complex.add_im, Complex.one_im, Complex.sub_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
        zero_sub, zero_add, Complex.ofReal_re, Complex.zero_im, neg_eq_zero] at him
      linarith
    have hx0 : modB0.1 0 = modBStale.1 0 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left h1ξ_ne)
    have hx1 : modB0.1 1 = modBStale.1 1 := by linear_combination h0 - hx0
    have hre := congrArg Complex.re hx1
    linarith
  exact ⟨hΔφ_ne, hv1_pos, hst_mod0, hEst_eq, hEst_eq ▸ hCh_ne⟩

end Papers.arxiv_2304_04163
end
