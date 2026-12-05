module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksis Vuoksenmaa, "Dynamics of the
   infinite discrete nonlinear Schr\"odinger equation", arXiv:2303.06325 (v1),
   https://arxiv.org/abs/2303.06325v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2303_06325.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite Periodic DNLS Well-Posedness, Conservation Laws, and Duhamel Expansions

Global well-posedness, conservation of particle number and Hamiltonian energy, and first- and
second-order Duhamel integral identities for the `(2L + 1)`-periodic finite discrete nonlinear
Schrödinger equation (DNLS) on `Λ_L` and the infinite DNLS on `ℤ^d`, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2303_06325.contDiff_finiteDnlsVecField` — `C^∞` smoothness of the finite periodic
  DNLS vector field on `Λ_L → ℂ`.
* `Papers.arxiv_2303_06325.hasDerivWithinAt_finiteParticleNumber`,
  `Papers.arxiv_2303_06325.IsFiniteSolution.finiteParticleNumber_eq`,
  `Papers.arxiv_2303_06325.hasDerivWithinAt_finiteHamiltonian`,
  `Papers.arxiv_2303_06325.IsFiniteSolution.finiteHamiltonian_eq` — conservation of the `ℓ^2(Λ_L)`
  particle number and finite-box Hamiltonian energy along solutions when `α` is even.
* `Papers.arxiv_2303_06325.existsUnique_isFiniteSolution`,
  `Papers.arxiv_2303_06325.finiteFlow` — global existence, uniqueness, and canonical forward
  semigroup flow of the finite periodic DNLS Cauchy problem.
* `Papers.arxiv_2303_06325.IsFiniteSolution.duhamel_first_order`,
  `Papers.arxiv_2303_06325.IsSolution.duhamel_first_order`,
  `Papers.arxiv_2303_06325.isSolution_of_duhamel_first_order` — first-order Duhamel integral
  formulations and equivalence with `C^1` differential solutions.
* `Papers.arxiv_2303_06325.IsFiniteSolution.hasDerivWithinAt_conj`,
  `Papers.arxiv_2303_06325.IsFiniteSolution.hasDerivWithinAt_secondOrder`,
  `Papers.arxiv_2303_06325.IsSolution.hasDerivWithinAt_conj`,
  `Papers.arxiv_2303_06325.IsSolution.hasDerivWithinAt_secondOrder`,
  `Papers.arxiv_2303_06325.IsSolution.duhamel_second_order` — conjugate evolution, second-order
  polynomial derivative `P^x`, and second-order Duhamel expansion.

## Source correspondence

* `arXiv:2303.06325v1`, Section 2 (`sec:setup-and-problem-statement`), lines 231–320: finite
  periodic Cauchy problem `problem:DNLS-finite-cauchy`, Hamiltonian conservation
  `eq:finite-hamiltonian`, local evolution polynomials `G_x` and `P^x`, first-order Duhamel formula
  `eq:integral-form-1-order` and differential-integral equivalence, and second-order Duhamel formula
  `eq:integral-form-2-order`.

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators ComplexConjugate ContDiff Topology
open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2303_06325

/-! ### Smoothness and locality of DNLS evolution polynomials -/

private lemma complex_norm_sq_coe_eq_mul_conj (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj']
  push_cast
  rfl

/-- Smoothness over `ℝ` of the complex norm-squared map `z ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)`. -/
private lemma contDiff_complex_norm_sq_coe :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
  have heq : (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) = fun z ↦ z * conj z :=
    funext complex_norm_sq_coe_eq_mul_conj
  rw [heq]
  exact contDiff_id.mul Complex.conjCLE.contDiff

/-- Smoothness over `ℝ` of the finite periodic DNLS operator `ψ ↦ G_x(ψ)` at site `x ∈ Λ_L`. -/
theorem contDiff_finiteDnlsRHS {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ)
    (x : PeriodicBox d L) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ψ : PeriodicBox d L → ℂ ↦ finiteDnlsRHS α lam L ψ x) := by
  simp_rw [finiteDnlsRHS_apply]
  have heval : ∀ y : PeriodicBox d L,
      ContDiff ℝ (⊤ : ℕ∞) (fun ψ : PeriodicBox d L → ℂ ↦ ψ y) :=
    fun y ↦
      (ContinuousLinearMap.proj (R := ℝ) (ι := PeriodicBox d L) (φ := fun _ ↦ ℂ) y).contDiff
  have hlin : ContDiff ℝ (⊤ : ℕ∞)
      (fun ψ : PeriodicBox d L → ℂ ↦
        ∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * ψ y) :=
    ContDiff.sum fun y _ ↦ contDiff_const.mul (heval y)
  have hnl : ContDiff ℝ (⊤ : ℕ∞)
      (fun ψ : PeriodicBox d L → ℂ ↦ (lam : ℂ) * (‖ψ x‖ ^ 2 : ℝ) * ψ x) :=
    (contDiff_const.mul (contDiff_complex_norm_sq_coe.comp (heval x))).mul (heval x)
  exact hlin.add hnl

/-- Smoothness over `ℝ` of the finite periodic DNLS vector field `ψ ↦ (x ↦ -i G_x(ψ))`. -/
theorem contDiff_finiteDnlsVecField {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun (ψ : PeriodicBox d L → ℂ) (x : PeriodicBox d L) ↦
        -I * finiteDnlsRHS α lam L ψ x) :=
  contDiff_pi.mpr fun x ↦ contDiff_const.mul (contDiff_finiteDnlsRHS α lam L x)

/-- Local quintic polynomial `P^x(ψ)` giving `d²/dt² ψ_t(x) = P^x(ψ_t)` along solutions of the
`(2L + 1)`-periodic finite DNLS on `Λ_L`. -/
noncomputable def finiteDnlsSecondOrder {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ)
    (ψ : PeriodicBox d L → ℂ) (x : PeriodicBox d L) : ℂ :=
  -(∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) *
      ∑ z : PeriodicBox d L, (periodicHopping α L (y - z) : ℂ) * ψ z)
  - (lam : ℂ) * (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * (‖ψ y‖ ^ 2 : ℝ) * ψ y)
  - 2 * (lam : ℂ) *
      (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * ψ y * (‖ψ x‖ ^ 2 : ℝ))
  - ((lam ^ 2 : ℝ) : ℂ) * (‖ψ x‖ ^ 4 : ℝ) * ψ x
  + (lam : ℂ) * ψ x ^ 2 * (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * conj (ψ y))

theorem finiteDnlsSecondOrder_def {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ)
    (ψ : PeriodicBox d L → ℂ) (x : PeriodicBox d L) :
    finiteDnlsSecondOrder α lam L ψ x =
      -(∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) *
          ∑ z : PeriodicBox d L, (periodicHopping α L (y - z) : ℂ) * ψ z)
      - (lam : ℂ) *
          (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * (‖ψ y‖ ^ 2 : ℝ) * ψ y)
      - 2 * (lam : ℂ) *
          (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * ψ y * (‖ψ x‖ ^ 2 : ℝ))
      - ((lam ^ 2 : ℝ) : ℂ) * (‖ψ x‖ ^ 4 : ℝ) * ψ x
      + (lam : ℂ) * ψ x ^ 2 *
          (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * conj (ψ y)) := by rfl

@[simp]
theorem finiteDnlsSecondOrder_apply {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ)
    (ψ : PeriodicBox d L → ℂ) (x : PeriodicBox d L) :
    finiteDnlsSecondOrder α lam L ψ x =
      -(∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) *
          ∑ z : PeriodicBox d L, (periodicHopping α L (y - z) : ℂ) * ψ z)
      - (lam : ℂ) *
          (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * (‖ψ y‖ ^ 2 : ℝ) * ψ y)
      - 2 * (lam : ℂ) *
          (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * ψ y * (‖ψ x‖ ^ 2 : ℝ))
      - ((lam ^ 2 : ℝ) : ℂ) * (‖ψ x‖ ^ 4 : ℝ) * ψ x
      + (lam : ℂ) * ψ x ^ 2 *
          (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * conj (ψ y)) := by rfl

/-- Under interaction range `ℓ`, `dnlsRHS α lam ψ x` depends only on `ψ` within `ℓ^∞` distance `ℓ`
of `x`. -/
theorem dnlsRHS_congr {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ} (hα : HasInteractionRange ℓ α) (lam : ℝ)
    {ψ₁ ψ₂ : (Fin d → ℤ) → ℂ} {x : Fin d → ℤ}
    (h : ∀ y ∈ latticeBall d x ℓ, ψ₁ y = ψ₂ y) :
    dnlsRHS α lam ψ₁ x = dnlsRHS α lam ψ₂ x := by
  rw [dnlsRHS_eq_sum hα, dnlsRHS_eq_sum hα]
  have hx : ψ₁ x = ψ₂ x := h x (self_mem_latticeBall x ℓ)
  rw [hx]
  congr 1
  exact Finset.sum_congr rfl fun y hy ↦ by rw [h y hy]

/-- Under interaction range `ℓ`, `dnlsSecondOrder α lam ψ x` depends only on `ψ` within `ℓ^∞`
distance `2ℓ` of `x`. -/
theorem dnlsSecondOrder_congr {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ} (hα : HasInteractionRange ℓ α)
    (lam : ℝ) {ψ₁ ψ₂ : (Fin d → ℤ) → ℂ} {x : Fin d → ℤ}
    (h : ∀ z ∈ latticeBall d x (2 * ℓ), ψ₁ z = ψ₂ z) :
    dnlsSecondOrder α lam ψ₁ x = dnlsSecondOrder α lam ψ₂ x := by
  rw [dnlsSecondOrder_eq_sum hα, dnlsSecondOrder_eq_sum hα]
  have hsub : ∀ y ∈ latticeBall d x ℓ, ψ₁ y = ψ₂ y := fun y hy ↦ by
    apply h y
    rw [mem_latticeBall_iff] at hy ⊢
    omega
  have hx : ψ₁ x = ψ₂ x := hsub x (self_mem_latticeBall x ℓ)
  have hdouble :
      (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) *
          ∑ z ∈ latticeBall d y ℓ, (α (y - z) : ℂ) * ψ₁ z) =
        ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) *
          ∑ z ∈ latticeBall d y ℓ, (α (y - z) : ℂ) * ψ₂ z := by
    refine Finset.sum_congr rfl fun y hy ↦ congr_arg _ (Finset.sum_congr rfl fun z hz ↦ ?_)
    rw [mem_latticeBall_iff] at hy hz
    have hxz : z ∈ latticeBall d x (2 * ℓ) := by
      rw [mem_latticeBall_iff]
      have htri := latticeInfNorm_add_le (x - y) (y - z)
      rw [sub_add_sub_cancel] at htri
      omega
    rw [h z hxz]
  have hs1 :
      (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (‖ψ₁ y‖ ^ 2 : ℝ) * ψ₁ y) =
        ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (‖ψ₂ y‖ ^ 2 : ℝ) * ψ₂ y :=
    Finset.sum_congr rfl fun y hy ↦ by rw [hsub y hy]
  have hs2 :
      (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ₁ y * (‖ψ₁ x‖ ^ 2 : ℝ)) =
        ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ₂ y * (‖ψ₂ x‖ ^ 2 : ℝ) :=
    Finset.sum_congr rfl fun y hy ↦ by rw [hsub y hy, hx]
  have hs3 :
      (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * conj (ψ₁ y)) =
        ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * conj (ψ₂ y) :=
    Finset.sum_congr rfl fun y hy ↦ by rw [hsub y hy]
  rw [hdouble, hs1, hs2, hs3, hx]

/-! ### Conservation of particle number and Hamiltonian energy on `Λ_L` -/

private lemma continuousOn_sum {ι α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {s : Finset ι} {f : ι → α → E} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma hasDerivWithinAt_pi_iff {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {Φ : ℝ → ∀ i, E i} {φ' : ∀ i, E i} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt Φ φ' s t ↔ ∀ i, HasDerivWithinAt (fun r ↦ Φ r i) (φ' i) s t := by
  simp_rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_pi']
  refine forall_congr' fun i ↦ ?_
  have hclm :
      (ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.toSpanSingleton ℝ φ') =
      ContinuousLinearMap.toSpanSingleton ℝ (φ' i) := by
    ext
    rfl
  rw [hclm]

private lemma hasDerivWithinAt_complex_conj {f : ℝ → ℂ} {f' : ℂ} {J : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' J t) :
    HasDerivWithinAt (fun s ↦ conj (f s)) (conj f') J t :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivWithinAt_complex_re {f : ℝ → ℂ} {f' : ℂ} {J : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' J t) :
    HasDerivWithinAt (fun s ↦ (f s).re) f'.re J t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivWithinAt_complex_im {f : ℝ → ℂ} {f' : ℂ} {J : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' J t) :
    HasDerivWithinAt (fun s ↦ (f s).im) f'.im J t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivWithinAt_complex_norm_sq {f : ℝ → ℂ} {f' : ℂ} {J : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' J t) :
    HasDerivWithinAt (fun s ↦ ‖f s‖ ^ 2) (2 * (f' * conj (f t)).re) J t := by
  have hfun : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ (f s).re * (f s).re + (f s).im * (f s).im := by
    ext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [hfun]
  have hre := (hasDerivWithinAt_complex_re hf).mul (hasDerivWithinAt_complex_re hf)
  have him := (hasDerivWithinAt_complex_im hf).mul (hasDerivWithinAt_complex_im hf)
  convert hre.add him using 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma hasDerivWithinAt_complex_norm_pow_four {f : ℝ → ℂ} {f' : ℂ} {J : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' J t) :
    HasDerivWithinAt (fun s ↦ ‖f s‖ ^ 4)
      (4 * ‖f t‖ ^ 2 * (f' * conj (f t)).re) J t := by
  have hfun : (fun s ↦ ‖f s‖ ^ 4) = fun s ↦ (‖f s‖ ^ 2) * (‖f s‖ ^ 2) := by
    ext s; ring
  rw [hfun]
  have hsq := hasDerivWithinAt_complex_norm_sq hf
  convert hsq.mul hsq using 1
  ring

private lemma eq_of_hasDerivWithinAt_zero_Icc {F : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt F 0 (Icc 0 t) s) :
    F t = F 0 := by
  rcases eq_or_lt_of_le ht with rfl | h0t
  · rfl
  · exact (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun s hs ↦ (hd s hs).differentiableWithinAt)
      (fun s hs ↦ by
        have hf := (hd s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc h0t s hs)
        simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hf)
      ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩

private lemma hasDerivWithinAt_finiteParticleNumber_aux {d : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα : Function.Even α) (lam : ℝ) (L : ℕ) {ψ : ℝ → PeriodicBox d L → ℂ} {J : Set ℝ} {t : ℝ}
    (hd : ∀ x : PeriodicBox d L,
      HasDerivWithinAt (fun s ↦ ψ s x) (-I * finiteDnlsRHS α lam L (ψ t) x) J t) :
    HasDerivWithinAt (fun s ↦ finiteParticleNumber (ψ s)) 0 J t := by
  simp_rw [finiteParticleNumber_apply]
  have heven := even_periodicHopping hα L
  have hsum : HasDerivWithinAt
      (fun s ↦ ∑ x : PeriodicBox d L, ‖ψ s x‖ ^ 2)
      (∑ x : PeriodicBox d L, 2 * ((-I * finiteDnlsRHS α lam L (ψ t) x) * conj (ψ t x)).re)
      J t :=
    HasDerivWithinAt.fun_sum fun x _ ↦ hasDerivWithinAt_complex_norm_sq (hd x)
  have hzero :
      (∑ x : PeriodicBox d L, 2 * ((-I * finiteDnlsRHS α lam L (ψ t) x) * conj (ψ t x)).re) =
        0 := by
    let φ := ψ t
    let term : PeriodicBox d L → PeriodicBox d L → ℝ := fun x y ↦
      periodicHopping α L (x - y) * ((φ y).im * (φ x).re - (φ y).re * (φ x).im)
    have hpt : ∀ x : PeriodicBox d L,
        2 * ((-I * finiteDnlsRHS α lam L φ x) * conj (φ x)).re =
          2 * ∑ y : PeriodicBox d L, term x y := by
      intro x
      rw [finiteDnlsRHS_apply, mul_add, add_mul, Complex.add_re]
      have hnl : ((-I * ((lam : ℂ) * (‖φ x‖ ^ 2 : ℝ) * φ x)) * conj (φ x)).re = 0 := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im]
        ring
      have hlin : ((-I * ∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * φ y) *
          conj (φ x)).re = ∑ y : PeriodicBox d L, term x y := by
        rw [Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [term, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im]
        ring
      rw [hlin, hnl, add_zero]
    change
      (∑ x : PeriodicBox d L, 2 * ((-I * finiteDnlsRHS α lam L φ x) * conj (φ x)).re) = 0
    simp_rw [hpt, ← Finset.mul_sum]
    have hskew : (∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L, term x y) =
        -(∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L, term x y) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hsym : periodicHopping α L (y - x) = periodicHopping α L (x - y) := by
        rw [← heven (x - y), neg_sub]
      dsimp only [term]
      rw [hsym]
      ring
    linarith
  rw [hzero] at hsum
  exact hsum

private lemma hasDerivWithinAt_finiteHamiltonian_aux {d : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα : Function.Even α) (lam : ℝ) (L : ℕ) {ψ : ℝ → PeriodicBox d L → ℂ} {J : Set ℝ} {t : ℝ}
    (hd : ∀ x : PeriodicBox d L,
      HasDerivWithinAt (fun s ↦ ψ s x) (-I * finiteDnlsRHS α lam L (ψ t) x) J t) :
    HasDerivWithinAt (fun s ↦ finiteHamiltonian α lam L (ψ s)) 0 J t := by
  simp_rw [finiteHamiltonian_def]
  have heven := even_periodicHopping hα L
  let φ := ψ t
  let G : PeriodicBox d L → ℂ := finiteDnlsRHS α lam L φ
  let v : PeriodicBox d L → ℂ := fun x ↦ -I * G x
  have hquad_pair : ∀ x y : PeriodicBox d L,
      HasDerivWithinAt (fun s ↦ (ψ s x * conj (ψ s y)).re)
        ((v x * conj (φ y)).re + (v y * conj (φ x)).re) J t := by
    intro x y
    have hmul := (hd x).mul (hasDerivWithinAt_complex_conj (hd y))
    have hre := hasDerivWithinAt_complex_re hmul
    convert hre using 1
    simp only [φ, v, G, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hquad : HasDerivWithinAt
      (fun s ↦ ∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
        periodicHopping α L (x - y) * (ψ s x * conj (ψ s y)).re)
      (∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
        periodicHopping α L (x - y) * ((v x * conj (φ y)).re + (v y * conj (φ x)).re)) J t :=
    HasDerivWithinAt.fun_sum fun x _ ↦
      HasDerivWithinAt.fun_sum fun y _ ↦ (hquad_pair x y).const_mul (periodicHopping α L (x - y))
  have hquar : HasDerivWithinAt
      (fun s ↦ (lam / 2) * ∑ x : PeriodicBox d L, ‖ψ s x‖ ^ 4)
      ((lam / 2) * ∑ x : PeriodicBox d L, 4 * ‖φ x‖ ^ 2 * (v x * conj (φ x)).re) J t :=
    (HasDerivWithinAt.fun_sum fun x _ ↦
      hasDerivWithinAt_complex_norm_pow_four (hd x)).const_mul (lam / 2)
  have htot := hquad.add hquar
  have hzero :
      (∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
          periodicHopping α L (x - y) * ((v x * conj (φ y)).re + (v y * conj (φ x)).re)) +
        (lam / 2) * ∑ x : PeriodicBox d L, 4 * ‖φ x‖ ^ 2 * (v x * conj (φ x)).re = 0 := by
    have hsym_sum :
        (∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
            periodicHopping α L (x - y) * (v y * conj (φ x)).re) =
          ∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
            periodicHopping α L (x - y) * (v x * conj (φ y)).re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have hsym : periodicHopping α L (y - x) = periodicHopping α L (x - y) := by
        rw [← heven (x - y), neg_sub]
      rw [hsym]
    have hsplit :
        (∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
            periodicHopping α L (x - y) * ((v x * conj (φ y)).re + (v y * conj (φ x)).re)) =
          2 * ∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
            periodicHopping α L (x - y) * (v x * conj (φ y)).re := by
      simp_rw [mul_add, Finset.sum_add_distrib, hsym_sum, ← two_mul]
    have hquar_eq :
        (lam / 2) * (∑ x : PeriodicBox d L, 4 * ‖φ x‖ ^ 2 * (v x * conj (φ x)).re) =
          2 * ∑ x : PeriodicBox d L, lam * ‖φ x‖ ^ 2 * (v x * conj (φ x)).re := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsplit, hquar_eq, ← mul_add, ← Finset.sum_add_distrib]
    have hterm_zero : ∀ x : PeriodicBox d L,
        (∑ y : PeriodicBox d L, periodicHopping α L (x - y) * (v x * conj (φ y)).re) +
          lam * ‖φ x‖ ^ 2 * (v x * conj (φ x)).re = 0 := by
      intro x
      have hre_id :
          (∑ y : PeriodicBox d L, periodicHopping α L (x - y) * (v x * conj (φ y)).re) +
            lam * ‖φ x‖ ^ 2 * (v x * conj (φ x)).re =
          (v x * conj (G x)).re := by
        dsimp only [G]
        rw [finiteDnlsRHS_apply, map_add, map_mul, map_mul, conj_ofReal, conj_ofReal, map_sum]
        simp_rw [map_mul, conj_ofReal]
        rw [mul_add, Complex.add_re, Finset.mul_sum, Complex.re_sum]
        congr 1
        · refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
          ring
        · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
          ring
      rw [hre_id]
      dsimp only [v]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hterm_zero, Finset.sum_const_zero, mul_zero]
  rw [hzero] at htot
  exact htot

/-- The `ℓ^2(Λ_L)` particle number `N_L(ψ_t)` has zero right-hand time derivative on `[0, ∞)` along
every finite-box DNLS solution when `α` is even. -/
theorem hasDerivWithinAt_finiteParticleNumber {d : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα : Function.Even α) {lam : ℝ} {L : ℕ} {ψ₀ : PeriodicBox d L → ℂ}
    {ψ : ℝ → PeriodicBox d L → ℂ} (hψ : IsFiniteSolution α lam L ψ₀ ψ) :
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ finiteParticleNumber (ψ s)) 0 (Ici 0) t := by
  rcases isFiniteSolution_iff α lam L ψ₀ ψ |>.mp hψ with ⟨_, _, hd⟩
  exact fun t ht ↦ hasDerivWithinAt_finiteParticleNumber_aux hα lam L (hd t ht)

/-- Conservation of `ℓ^2(Λ_L)` particle number `N_L(ψ_t) = N_L(ψ₀)` for `t ≥ 0` along finite-box
DNLS solutions when `α` is even. -/
theorem IsFiniteSolution.finiteParticleNumber_eq {d : ℕ} {α : (Fin d → ℤ) → ℝ}
    {lam : ℝ} {L : ℕ} {ψ₀ : PeriodicBox d L → ℂ} {ψ : ℝ → PeriodicBox d L → ℂ}
    (hψ : IsFiniteSolution α lam L ψ₀ ψ) (hα : Function.Even α) :
    ∀ t ∈ Ici (0 : ℝ), finiteParticleNumber (ψ t) = finiteParticleNumber ψ₀ := by
  intro t ht
  have hd := hasDerivWithinAt_finiteParticleNumber hα hψ
  rcases isFiniteSolution_iff α lam L ψ₀ ψ |>.mp hψ with ⟨h0, _, _⟩
  rw [← h0]
  exact eq_of_hasDerivWithinAt_zero_Icc ht fun s hs ↦
    (hd s hs.1).mono Icc_subset_Ici_self

/-- The finite-box Hamiltonian energy `H_L(ψ_t)` has zero right-hand time derivative on `[0, ∞)`
along every finite-box DNLS solution when `α` is even. -/
theorem hasDerivWithinAt_finiteHamiltonian {d : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα : Function.Even α) {lam : ℝ} {L : ℕ} {ψ₀ : PeriodicBox d L → ℂ}
    {ψ : ℝ → PeriodicBox d L → ℂ} (hψ : IsFiniteSolution α lam L ψ₀ ψ) :
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ finiteHamiltonian α lam L (ψ s)) 0 (Ici 0) t := by
  rcases isFiniteSolution_iff α lam L ψ₀ ψ |>.mp hψ with ⟨_, _, hd⟩
  exact fun t ht ↦ hasDerivWithinAt_finiteHamiltonian_aux hα lam L (hd t ht)

/-- Conservation of the finite-box Hamiltonian energy `H_L(ψ_t) = H_L(ψ₀)` for `t ≥ 0` along
finite-box DNLS solutions when `α` is even. -/
theorem IsFiniteSolution.finiteHamiltonian_eq {d : ℕ} {α : (Fin d → ℤ) → ℝ}
    {lam : ℝ} {L : ℕ} {ψ₀ : PeriodicBox d L → ℂ} {ψ : ℝ → PeriodicBox d L → ℂ}
    (hψ : IsFiniteSolution α lam L ψ₀ ψ) (hα : Function.Even α) :
    ∀ t ∈ Ici (0 : ℝ), finiteHamiltonian α lam L (ψ t) = finiteHamiltonian α lam L ψ₀ := by
  intro t ht
  have hd := hasDerivWithinAt_finiteHamiltonian hα hψ
  rcases isFiniteSolution_iff α lam L ψ₀ ψ |>.mp hψ with ⟨h0, _, _⟩
  rw [← h0]
  exact eq_of_hasDerivWithinAt_zero_Icc ht fun s hs ↦
    (hd s hs.1).mono Icc_subset_Ici_self

/-! ### Global well-posedness and canonical flow of the finite periodic DNLS -/

private lemma norm_le_sqrt_finiteParticleNumber {d L : ℕ} (ψ : PeriodicBox d L → ℂ) :
    ‖ψ‖ ≤ Real.sqrt (finiteParticleNumber ψ) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _), finiteParticleNumber_apply]
  intro x
  rw [← Real.sqrt_sq (norm_nonneg (ψ x))]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun y ↦ ‖ψ y‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x))

private lemma contDiffOn_one_Ici_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} {g : ℝ → E} (hg : ContinuousOn g (Ici 0))
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (g t) (Ici 0) t) :
    ContDiffOn ℝ 1 γ (Ici 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun t ht ↦ (hd t ht).differentiableWithinAt, ?_⟩
  exact hg.congr fun t ht ↦ (hd t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Forward uniqueness on `[0, ∞)` for the finite periodic DNLS Cauchy problem on `Λ_L`. -/
theorem IsFiniteSolution.eqOn {d : ℕ} {α : (Fin d → ℤ) → ℝ} {lam : ℝ} {L : ℕ}
    {ψ₀ : PeriodicBox d L → ℂ} {ψ₁ ψ₂ : ℝ → PeriodicBox d L → ℂ}
    (h₁ : IsFiniteSolution α lam L ψ₀ ψ₁) (h₂ : IsFiniteSolution α lam L ψ₀ ψ₂) :
    EqOn ψ₁ ψ₂ (Ici 0) := by
  rcases isFiniteSolution_iff α lam L ψ₀ ψ₁ |>.mp h₁ with ⟨h10, _, h1d⟩
  rcases isFiniteSolution_iff α lam L ψ₀ ψ₂ |>.mp h₂ with ⟨h20, _, h2d⟩
  let v : (PeriodicBox d L → ℂ) → (PeriodicBox d L → ℂ) :=
    fun φ x ↦ -I * finiteDnlsRHS α lam L φ x
  have hv : ContDiffOn ℝ 1 v univ :=
    (contDiff_finiteDnlsVecField α lam L).contDiffOn.of_le (by simp)
  exact ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv
    (fun t ht ↦ ⟨trivial, hasDerivWithinAt_pi_iff.mpr (h1d t ht)⟩)
    (fun t ht ↦ ⟨trivial, hasDerivWithinAt_pi_iff.mpr (h2d t ht)⟩)
    (h10.trans h20.symm)

/-- Global existence and uniqueness on `[0, ∞)` for the `(2L + 1)`-periodic finite DNLS Cauchy
problem on `Λ_L` when the hopping potential `α` is even. -/
theorem existsUnique_isFiniteSolution {d : ℕ} {α : (Fin d → ℤ) → ℝ} (hα : Function.Even α)
    (lam : ℝ) (L : ℕ) (ψ₀ : PeriodicBox d L → ℂ) :
    ∃ ψ : ℝ → PeriodicBox d L → ℂ,
      IsFiniteSolution α lam L ψ₀ ψ ∧
      ∀ φ : ℝ → PeriodicBox d L → ℂ, IsFiniteSolution α lam L ψ₀ φ → EqOn φ ψ (Ici 0) := by
  let E := PeriodicBox d L → ℂ
  let v : E → E := fun φ x ↦ -I * finiteDnlsRHS α lam L φ x
  let K : Set E := Metric.closedBall 0 (Real.sqrt (finiteParticleNumber ψ₀))
  have hv_smooth : ContDiff ℝ (⊤ : ℕ∞) v := contDiff_finiteDnlsVecField α lam L
  have hv_c1 : ContDiffOn ℝ 1 v univ := hv_smooth.contDiffOn.of_le (by simp)
  have hK : IsCompact K := isCompact_closedBall (0 : E) _
  have htrap : ∀ (T : ℝ) (γ : ℝ → E), 0 < T → γ 0 = ψ₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ (univ : Set E) ∧ HasDerivWithinAt γ (v (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ t ht
    have hcoord : ∀ s ∈ Icc 0 t, ∀ x : PeriodicBox d L,
        HasDerivWithinAt (fun r ↦ γ r x) (-I * finiteDnlsRHS α lam L (γ s) x) (Icc 0 t) s := by
      intro s hs x
      have hs_Ico : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
      exact (ContinuousLinearMap.proj (R := ℝ) x).hasFDerivAt.comp_hasDerivWithinAt s
        ((hγ s hs_Ico).2.mono Icc_subset_Ici_self)
    have hN_eq : finiteParticleNumber (γ t) = finiteParticleNumber ψ₀ := by
      rw [← hγ0]
      exact eq_of_hasDerivWithinAt_zero_Icc ht.1 fun s hs ↦
        hasDerivWithinAt_finiteParticleNumber_aux hα lam L (hcoord s hs)
    rw [Metric.mem_closedBall, dist_zero_right, ← hN_eq]
    exact norm_le_sqrt_finiteParticleNumber (γ t)
  obtain ⟨ψ, hψ0, hψ_sol, huniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ hv_c1 (mem_univ ψ₀) hK
      (subset_univ K) htrap
  have hd_within : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt ψ (v (ψ t)) (Ici 0) t :=
    fun t ht ↦ (hψ_sol t ht).2.2.hasDerivWithinAt
  have hψ_cont : ContinuousOn ψ (Ici 0) :=
    fun t ht ↦ (hd_within t ht).continuousWithinAt
  have hψ_c1 : ContDiffOn ℝ 1 ψ (Ici 0) :=
    contDiffOn_one_Ici_of_hasDerivWithinAt (hv_smooth.continuous.comp_continuousOn hψ_cont)
      hd_within
  have hψ_fin : IsFiniteSolution α lam L ψ₀ ψ :=
    (isFiniteSolution_iff α lam L ψ₀ ψ).mpr ⟨hψ0, hψ_c1, fun t ht x ↦
      (ContinuousLinearMap.proj (R := ℝ) (ι := PeriodicBox d L)
        (φ := fun _ ↦ ℂ) x).hasFDerivAt.comp_hasDerivWithinAt t (hd_within t ht)⟩
  refine ⟨ψ, hψ_fin, fun φ hφ ↦ ?_⟩
  rcases (isFiniteSolution_iff α lam L ψ₀ φ).mp hφ with ⟨hφ0, _, hφd⟩
  exact huniq φ hφ0 fun t ht ↦ ⟨trivial, hasDerivWithinAt_pi_iff.mpr (hφd t ht)⟩

/-- Canonical forward evolution operator `t ↦ ψ_t^L` of the `(2L + 1)`-periodic finite DNLS on
`Λ_L` for an even hopping potential `α` (defaulting to the constant map `ψ₀` if `α` is not even). -/
noncomputable def finiteFlow {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ)
    (ψ₀ : PeriodicBox d L → ℂ) (t : ℝ) : PeriodicBox d L → ℂ :=
  @dite (PeriodicBox d L → ℂ) (Function.Even α) (Classical.propDecidable _)
    (fun hα ↦ (existsUnique_isFiniteSolution hα lam L ψ₀).choose t)
    (fun _ ↦ ψ₀)

theorem finiteFlow_def {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ)
    (ψ₀ : PeriodicBox d L → ℂ) (t : ℝ) :
    finiteFlow α lam L ψ₀ t =
      @dite (PeriodicBox d L → ℂ) (Function.Even α) (Classical.propDecidable _)
        (fun hα ↦ (existsUnique_isFiniteSolution hα lam L ψ₀).choose t)
        (fun _ ↦ ψ₀) := by rfl

/-- When `α` is even, `t ↦ finiteFlow α lam L ψ₀ t` solves the finite periodic DNLS Cauchy problem
on `[0, ∞)`. -/
theorem isFiniteSolution_finiteFlow {d : ℕ} {α : (Fin d → ℤ) → ℝ} (hα : Function.Even α)
    (lam : ℝ) (L : ℕ) (ψ₀ : PeriodicBox d L → ℂ) :
    IsFiniteSolution α lam L ψ₀ (finiteFlow α lam L ψ₀) := by
  classical
  have heq : finiteFlow α lam L ψ₀ = (existsUnique_isFiniteSolution hα lam L ψ₀).choose := by
    ext t x
    simp [finiteFlow, hα]
  rw [heq]
  exact (existsUnique_isFiniteSolution hα lam L ψ₀).choose_spec.1

@[simp]
theorem finiteFlow_zero {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ)
    (ψ₀ : PeriodicBox d L → ℂ) :
    finiteFlow α lam L ψ₀ 0 = ψ₀ := by
  classical
  by_cases hα : Function.Even α
  · exact ((isFiniteSolution_iff α lam L ψ₀ _).mp (isFiniteSolution_finiteFlow hα lam L ψ₀)).1
  · simp [finiteFlow, hα]

/-- Every solution on `[0, ∞)` to the finite periodic DNLS Cauchy problem with even `α` agrees with
`finiteFlow` for all `t ≥ 0`. -/
theorem eq_finiteFlow_of_isFiniteSolution {d : ℕ} {α : (Fin d → ℤ) → ℝ} (hα : Function.Even α)
    {lam : ℝ} {L : ℕ} {ψ₀ : PeriodicBox d L → ℂ} {ψ : ℝ → PeriodicBox d L → ℂ}
    (hψ : IsFiniteSolution α lam L ψ₀ ψ) {t : ℝ} (ht : 0 ≤ t) :
    ψ t = finiteFlow α lam L ψ₀ t :=
  hψ.eqOn (isFiniteSolution_finiteFlow hα lam L ψ₀) ht

/-- Particle number conservation for `finiteFlow` at all times `t ≥ 0`. -/
theorem finiteParticleNumber_finiteFlow {d : ℕ} {α : (Fin d → ℤ) → ℝ} (hα : Function.Even α)
    (lam : ℝ) (L : ℕ) (ψ₀ : PeriodicBox d L → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    finiteParticleNumber (finiteFlow α lam L ψ₀ t) = finiteParticleNumber ψ₀ :=
  (isFiniteSolution_finiteFlow hα lam L ψ₀).finiteParticleNumber_eq hα t ht

/-- Hamiltonian energy conservation for `finiteFlow` at all times `t ≥ 0`. -/
theorem finiteHamiltonian_finiteFlow {d : ℕ} {α : (Fin d → ℤ) → ℝ} (hα : Function.Even α)
    (lam : ℝ) (L : ℕ) (ψ₀ : PeriodicBox d L → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    finiteHamiltonian α lam L (finiteFlow α lam L ψ₀ t) = finiteHamiltonian α lam L ψ₀ :=
  (isFiniteSolution_finiteFlow hα lam L ψ₀).finiteHamiltonian_eq hα t ht

/-- Autonomous forward semigroup property of `finiteFlow` for `s, t ≥ 0`. -/
theorem finiteFlow_add {d : ℕ} {α : (Fin d → ℤ) → ℝ} (hα : Function.Even α)
    (lam : ℝ) (L : ℕ) (ψ₀ : PeriodicBox d L → ℂ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    finiteFlow α lam L ψ₀ (s + t) = finiteFlow α lam L (finiteFlow α lam L ψ₀ s) t := by
  rcases (isFiniteSolution_iff α lam L ψ₀ _).mp (isFiniteSolution_finiteFlow hα lam L ψ₀) with
    ⟨_, hsol_c1, hsol_d⟩
  let φ : ℝ → PeriodicBox d L → ℂ := fun r ↦ finiteFlow α lam L ψ₀ (s + r)
  have hmaps : MapsTo (fun r : ℝ ↦ s + r) (Ici 0) (Ici 0) :=
    fun r hr ↦ add_nonneg hs hr
  have hφ_c1 : ContDiffOn ℝ 1 φ (Ici 0) :=
    hsol_c1.comp (contDiff_const.add contDiff_id).contDiffOn hmaps
  have hφ_sol : IsFiniteSolution α lam L (finiteFlow α lam L ψ₀ s) φ := by
    rw [isFiniteSolution_iff]
    refine ⟨by simp [φ], hφ_c1, fun r hr x ↦ ?_⟩
    have htrans : HasDerivWithinAt (fun u : ℝ ↦ s + u) 1 (Ici 0) r := by
      simpa using ((hasDerivAt_id r).const_add s).hasDerivWithinAt
    have hd := ((hsol_d (s + r) (hmaps hr) x).hasFDerivWithinAt.comp r
      htrans.hasFDerivWithinAt hmaps).hasDerivWithinAt
    simpa [φ, Function.comp_def] using hd
  exact eq_finiteFlow_of_isFiniteSolution hα hφ_sol ht

/-! ### First- and second-order Duhamel integral formulas and equivalence -/

private lemma integral_eq_sub_of_hasDerivWithinAt_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E}
    (hf' : ContinuousOn f' (Ici 0))
    (hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' s) (Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, f' s = f t - f 0 := by
  have hcont : ContinuousOn f (Icc 0 t) :=
    fun s hs ↦ (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hderiv : ∀ s ∈ Ioo 0 t, HasDerivWithinAt f (f' s) (Ioi s) s :=
    fun s hs ↦ (hd s hs.1.le).mono fun u hu ↦ (hs.1.trans hu).le
  have hint : IntervalIntegrable f' volume 0 t :=
    (hf'.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont hderiv hint

/-- Complex conjugate evolution `d/dt conj(ψ_t(x)) = i conj(G_x(ψ_t))` along finite-box DNLS
solutions on `Λ_L`. -/
theorem IsFiniteSolution.hasDerivWithinAt_conj {d : ℕ} {α : (Fin d → ℤ) → ℝ} {lam : ℝ} {L : ℕ}
    {ψ₀ : PeriodicBox d L → ℂ} {ψ : ℝ → PeriodicBox d L → ℂ}
    (hψ : IsFiniteSolution α lam L ψ₀ ψ) :
    ∀ x : PeriodicBox d L, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ conj (ψ s x))
        (I * conj (finiteDnlsRHS α lam L (ψ t) x)) (Ici 0) t := by
  rcases (isFiniteSolution_iff α lam L ψ₀ ψ).mp hψ with ⟨_, _, hd⟩
  intro x t ht
  have hc := hasDerivWithinAt_complex_conj (hd t ht x)
  simpa [map_mul, map_neg, conj_I] using hc

/-- Continuity and time-derivative identity `d/dt (-i G_x(ψ_t)) = P^x(ψ_t)` along solutions of the
finite periodic DNLS on `Λ_L`. -/
theorem IsFiniteSolution.hasDerivWithinAt_secondOrder {d : ℕ} {α : (Fin d → ℤ) → ℝ}
    {lam : ℝ} {L : ℕ} {ψ₀ : PeriodicBox d L → ℂ} {ψ : ℝ → PeriodicBox d L → ℂ}
    (hψ : IsFiniteSolution α lam L ψ₀ ψ) :
    ∀ x : PeriodicBox d L,
      ContinuousOn (fun s ↦ finiteDnlsSecondOrder α lam L (ψ s) x) (Ici 0) ∧
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ -I * finiteDnlsRHS α lam L (ψ s) x)
          (finiteDnlsSecondOrder α lam L (ψ t) x) (Ici 0) t := by
  rcases (isFiniteSolution_iff α lam L ψ₀ ψ).mp hψ with ⟨_, hc1, hd⟩
  intro x
  have hcont : ∀ z : PeriodicBox d L, ContinuousOn (fun s ↦ ψ s z) (Ici 0) :=
    fun z ↦ (ContinuousLinearMap.proj (R := ℝ) z).continuous.comp_continuousOn hc1.continuousOn
  have hnorm_cont : ∀ z : PeriodicBox d L,
      ContinuousOn (fun s ↦ ((‖ψ s z‖ ^ 2 : ℝ) : ℂ)) (Ici 0) :=
    fun z ↦ Complex.continuous_ofReal.comp_continuousOn (((hcont z).norm).pow 2)
  have hnorm4_cont : ContinuousOn (fun s ↦ ((‖ψ s x‖ ^ 4 : ℝ) : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn (((hcont x).norm).pow 4)
  have hcont_P : ContinuousOn (fun s ↦ finiteDnlsSecondOrder α lam L (ψ s) x) (Ici 0) := by
    simp_rw [finiteDnlsSecondOrder_apply]
    have hs1 : ContinuousOn
        (fun s ↦ ∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) *
          ∑ z : PeriodicBox d L, (periodicHopping α L (y - z) : ℂ) * ψ s z) (Ici 0) :=
      continuousOn_sum fun y _ ↦ continuousOn_const.mul
        (continuousOn_sum fun z _ ↦ continuousOn_const.mul (hcont z))
    have hs2 : ContinuousOn
        (fun s ↦ ∑ y : PeriodicBox d L,
          (periodicHopping α L (x - y) : ℂ) * (‖ψ s y‖ ^ 2 : ℝ) * ψ s y) (Ici 0) :=
      continuousOn_sum fun y _ ↦
        (continuousOn_const.mul (hnorm_cont y)).mul (hcont y)
    have hs3 : ContinuousOn
        (fun s ↦ ∑ y : PeriodicBox d L,
          (periodicHopping α L (x - y) : ℂ) * ψ s y * (‖ψ s x‖ ^ 2 : ℝ)) (Ici 0) :=
      continuousOn_sum fun y _ ↦
        (continuousOn_const.mul (hcont y)).mul (hnorm_cont x)
    have hs4 : ContinuousOn
        (fun s ↦ ∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * conj (ψ s y))
        (Ici 0) :=
      continuousOn_sum fun y _ ↦
        continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn (hcont y))
    exact ((((hs1.neg.sub (continuousOn_const.mul hs2)).sub
      (continuousOn_const.mul hs3)).sub
      ((continuousOn_const.mul hnorm4_cont).mul (hcont x))).add
      ((continuousOn_const.mul ((hcont x).pow 2)).mul hs4))
  refine ⟨hcont_P, fun t ht ↦ ?_⟩
  have hfun : (fun s ↦ -I * finiteDnlsRHS α lam L (ψ s) x) = fun s ↦
      -I * ((∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * ψ s y) +
        (lam : ℂ) * ((ψ s x * ψ s x) * conj (ψ s x))) := by
    ext s
    rw [finiteDnlsRHS_apply, complex_norm_sq_coe_eq_mul_conj]
    ring
  rw [hfun]
  have hd_lin : HasDerivWithinAt
      (fun s ↦ ∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * ψ s y)
      (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) *
        (-I * finiteDnlsRHS α lam L (ψ t) y)) (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun y _ ↦ (hd t ht y).const_mul (periodicHopping α L (x - y) : ℂ)
  have hd_zx := hd t ht x
  have hd_czx := hψ.hasDerivWithinAt_conj x t ht
  have hd_sq : HasDerivWithinAt (fun s ↦ ψ s x * ψ s x)
      ((-I * finiteDnlsRHS α lam L (ψ t) x) * ψ t x +
        ψ t x * (-I * finiteDnlsRHS α lam L (ψ t) x)) (Ici 0) t :=
    hd_zx.mul hd_zx
  have hd_cub : HasDerivWithinAt (fun s ↦ (ψ s x * ψ s x) * conj (ψ s x))
      (((-I * finiteDnlsRHS α lam L (ψ t) x) * ψ t x +
          ψ t x * (-I * finiteDnlsRHS α lam L (ψ t) x)) * conj (ψ t x) +
        (ψ t x * ψ t x) * (I * conj (finiteDnlsRHS α lam L (ψ t) x))) (Ici 0) t :=
    hd_sq.mul hd_czx
  have hd_tot := (hd_lin.add (hd_cub.const_mul (lam : ℂ))).const_mul (-I)
  convert hd_tot using 1
  rw [finiteDnlsSecondOrder_apply]
  have hGx : finiteDnlsRHS α lam L (ψ t) x =
      (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * ψ t y) +
        (lam : ℂ) * (‖ψ t x‖ ^ 2 : ℝ) * ψ t x :=
    finiteDnlsRHS_apply α lam L (ψ t) x
  have hcGx : conj (finiteDnlsRHS α lam L (ψ t) x) =
      (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * conj (ψ t y)) +
        (lam : ℂ) * (‖ψ t x‖ ^ 2 : ℝ) * conj (ψ t x) := by
    rw [hGx, map_add, map_mul, map_mul, conj_ofReal, conj_ofReal, map_sum]
    simp_rw [map_mul, conj_ofReal]
  have hlin_expand :
      (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) *
          (-I * finiteDnlsRHS α lam L (ψ t) y)) =
        (-I) * (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) *
            ∑ z : PeriodicBox d L, (periodicHopping α L (y - z) : ℂ) * ψ t z) +
          (-I) * (lam : ℂ) *
            (∑ y : PeriodicBox d L,
              (periodicHopping α L (x - y) : ℂ) * (‖ψ t y‖ ^ 2 : ℝ) * ψ t y) := by
    have hstep : ∀ y ∈ (Finset.univ : Finset (PeriodicBox d L)),
        (periodicHopping α L (x - y) : ℂ) * (-I * finiteDnlsRHS α lam L (ψ t) y) =
          (-I) * ((periodicHopping α L (x - y) : ℂ) *
              ∑ z : PeriodicBox d L, (periodicHopping α L (y - z) : ℂ) * ψ t z) +
            ((-I) * (lam : ℂ)) *
              ((periodicHopping α L (x - y) : ℂ) * (‖ψ t y‖ ^ 2 : ℝ) * ψ t y) := by
      intro y _
      rw [finiteDnlsRHS_apply α lam L (ψ t) y]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hns_x : ψ t x * conj (ψ t x) = ((‖ψ t x‖ ^ 2 : ℝ) : ℂ) :=
    (complex_norm_sq_coe_eq_mul_conj (ψ t x)).symm
  have hnorm4 :
      ((‖ψ t x‖ ^ 4 : ℝ) : ℂ) = ((‖ψ t x‖ ^ 2 : ℝ) : ℂ) * ((‖ψ t x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hlam2 : ((lam ^ 2 : ℝ) : ℂ) = (lam : ℂ) ^ 2 := by push_cast; ring
  have hsum_mul :
      (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * ψ t y * (‖ψ t x‖ ^ 2 : ℝ)) =
        (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * ψ t y) *
          (‖ψ t x‖ ^ 2 : ℝ) :=
    (Finset.sum_mul _ _ _).symm
  rw [hcGx, hGx, hlin_expand, hsum_mul, hnorm4, hlam2]
  set S₁ := ∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) *
    ∑ z : PeriodicBox d L, (periodicHopping α L (y - z) : ℂ) * ψ t z
  set S₂ := ∑ y : PeriodicBox d L,
    (periodicHopping α L (x - y) : ℂ) * (‖ψ t y‖ ^ 2 : ℝ) * ψ t y
  set S₃ := ∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * ψ t y
  set S₄ := ∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * conj (ψ t y)
  set N := ((‖ψ t x‖ ^ 2 : ℝ) : ℂ)
  have hII : I * I = (-1 : ℂ) := I_mul_I
  have hcube : ψ t x ^ 2 * conj (ψ t x) = N * ψ t x := by
    rw [sq, mul_assoc, hns_x, mul_comm]
  calc -S₁ - (lam : ℂ) * S₂ - 2 * (lam : ℂ) * (S₃ * N) - (lam : ℂ) ^ 2 * (N * N) * ψ t x +
        (lam : ℂ) * ψ t x ^ 2 * S₄
      = (I * I) * S₁ + (I * I) * (lam : ℂ) * S₂ +
          2 * (I * I) * (lam : ℂ) * (ψ t x * conj (ψ t x)) * (S₃ + (lam : ℂ) * N * ψ t x) -
          (I * I) * (lam : ℂ) *
            (ψ t x ^ 2 * S₄ + (lam : ℂ) * N * (ψ t x ^ 2 * conj (ψ t x))) := by
          rw [hns_x, hcube, hII]; ring
    _ = -I * ((-I * S₁ + -I * (lam : ℂ) * S₂) +
          (lam : ℂ) * (((-I * (S₃ + (lam : ℂ) * N * ψ t x)) * ψ t x +
              ψ t x * (-I * (S₃ + (lam : ℂ) * N * ψ t x))) * conj (ψ t x) +
            (ψ t x * ψ t x) * (I * (S₄ + (lam : ℂ) * N * conj (ψ t x))))) := by
          ring

/-- First-order Duhamel integral identity on `[0, ∞)` for solutions of the finite periodic DNLS on
`Λ_L`. -/
theorem IsFiniteSolution.duhamel_first_order {d : ℕ} {α : (Fin d → ℤ) → ℝ} {lam : ℝ} {L : ℕ}
    {ψ₀ : PeriodicBox d L → ℂ} {ψ : ℝ → PeriodicBox d L → ℂ}
    (hψ : IsFiniteSolution α lam L ψ₀ ψ) :
    ∀ t ∈ Ici (0 : ℝ), ∀ x : PeriodicBox d L,
      ψ t x = ψ₀ x + ∫ s in (0 : ℝ)..t, (-I * finiteDnlsRHS α lam L (ψ s) x) := by
  rcases (isFiniteSolution_iff α lam L ψ₀ ψ).mp hψ with ⟨h0, hc1, hd⟩
  intro t ht x
  have hcont_rhs : ContinuousOn (fun s ↦ -I * finiteDnlsRHS α lam L (ψ s) x) (Ici 0) :=
    (contDiff_const.mul (contDiff_finiteDnlsRHS α lam L x)).continuous.comp_continuousOn
      hc1.continuousOn
  have hint := integral_eq_sub_of_hasDerivWithinAt_Ici hcont_rhs (fun s hs ↦ hd s hs x) ht
  rw [hint, h0]
  abel

/-- Equivalence converse on `Λ_L`: a continuous curve satisfying the first-order Duhamel integral
equation on `[0, ∞)` is a `C^1` solution of the finite periodic DNLS Cauchy problem. -/
theorem isFiniteSolution_of_duhamel_first_order {d : ℕ} {α : (Fin d → ℤ) → ℝ} {lam : ℝ} {L : ℕ}
    {ψ₀ : PeriodicBox d L → ℂ} {ψ : ℝ → PeriodicBox d L → ℂ}
    (hcont : ContinuousOn ψ (Ici 0))
    (hint : ∀ t ∈ Ici (0 : ℝ), ∀ x : PeriodicBox d L,
      ψ t x = ψ₀ x + ∫ s in (0 : ℝ)..t, (-I * finiteDnlsRHS α lam L (ψ s) x)) :
    IsFiniteSolution α lam L ψ₀ ψ := by
  have h0 : ψ 0 = ψ₀ := by
    ext x
    simpa using hint 0 le_rfl x
  have hd : ∀ t ∈ Ici (0 : ℝ), ∀ x : PeriodicBox d L,
      HasDerivWithinAt (fun s ↦ ψ s x) (-I * finiteDnlsRHS α lam L (ψ t) x) (Ici 0) t := by
    intro t ht x
    let g : ℝ → ℂ := fun s ↦ -I * finiteDnlsRHS α lam L (ψ s) x
    have hg_cont : ContinuousOn g (Ici 0) :=
      (contDiff_const.mul (contDiff_finiteDnlsRHS α lam L x)).continuous.comp_continuousOn hcont
    let G : ℝ → ℂ := fun s ↦ g (max s 0)
    have hG_cont : Continuous G :=
      hg_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
    have hG_deriv : HasDerivWithinAt (fun u ↦ ψ₀ x + ∫ s in (0 : ℝ)..u, G s) (G t) (Ici 0) t := by
      simpa using (hG_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt.const_add
        (ψ₀ x)
    have heq : EqOn (fun u ↦ ψ u x) (fun u ↦ ψ₀ x + ∫ s in (0 : ℝ)..u, G s) (Ici 0) := by
      intro u hu
      dsimp only
      rw [hint u hu x]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hu] at hs
      dsimp only [G]
      rw [max_eq_left hs.1]
    have hGt : G t = g t := by
      dsimp only [G]
      rw [max_eq_left ht]
    rw [hGt] at hG_deriv
    exact hG_deriv.congr heq (heq ht)
  have hc1 : ContDiffOn ℝ 1 ψ (Ici 0) :=
    contDiffOn_one_Ici_of_hasDerivWithinAt
      ((contDiff_finiteDnlsVecField α lam L).continuous.comp_continuousOn hcont)
      (fun t ht ↦ hasDerivWithinAt_pi_iff.mpr (hd t ht))
  exact (isFiniteSolution_iff α lam L ψ₀ ψ).mpr ⟨h0, hc1, hd⟩

private lemma continuousOn_dnlsRHS_of_continuousOn {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα : HasInteractionRange ℓ α) (lam : ℝ) {ψ : ℝ → (Fin d → ℤ) → ℂ} {J : Set ℝ}
    (hcont : ∀ y : Fin d → ℤ, ContinuousOn (fun s ↦ ψ s y) J) (x : Fin d → ℤ) :
    ContinuousOn (fun s ↦ dnlsRHS α lam (ψ s) x) J := by
  have heq : (fun s ↦ dnlsRHS α lam (ψ s) x) =
      fun s ↦ (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ s y) +
        (lam : ℂ) * (‖ψ s x‖ ^ 2 : ℝ) * ψ s x := by
    ext s
    exact dnlsRHS_eq_sum hα lam (ψ s) x
  rw [heq]
  have hlin : ContinuousOn (fun s ↦ ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ s y) J :=
    continuousOn_sum fun y _ ↦ continuousOn_const.mul (hcont y)
  have hnorm : ContinuousOn (fun s ↦ ((‖ψ s x‖ ^ 2 : ℝ) : ℂ)) J :=
    Complex.continuous_ofReal.comp_continuousOn (((hcont x).norm).pow 2)
  exact hlin.add ((continuousOn_const.mul hnorm).mul (hcont x))

/-- First-order Duhamel integral identity on `[0, ∞)` for solutions of the infinite DNLS Cauchy
problem on `ℤ^d`. -/
theorem IsSolution.duhamel_first_order {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    {lam : ℝ} {ψ₀ : (Fin d → ℤ) → ℂ} {ψ : ℝ → (Fin d → ℤ) → ℂ}
    (hψ : IsSolution α lam ψ₀ ψ) (hα : HasInteractionRange ℓ α) :
    ∀ t ∈ Ici (0 : ℝ), ∀ x : Fin d → ℤ,
      ψ t x = ψ₀ x + ∫ s in (0 : ℝ)..t, (-I * dnlsRHS α lam (ψ s) x) := by
  rcases (isSolution_iff α lam ψ₀ ψ).mp hψ with ⟨h0, hc1, hd⟩
  intro t ht x
  have hcont_rhs : ContinuousOn (fun s ↦ -I * dnlsRHS α lam (ψ s) x) (Ici 0) :=
    continuousOn_const.mul
      (continuousOn_dnlsRHS_of_continuousOn hα lam (fun y ↦ (hc1 y).continuousOn) x)
  have hint := integral_eq_sub_of_hasDerivWithinAt_Ici hcont_rhs (hd x) ht
  rw [hint, h0 x]
  abel

/-- Equivalence of the differential and first-order Duhamel integral formulations on `ℤ^d`: if
`t ↦ ψ t x` is continuous on `[0, ∞)` for every `x ∈ ℤ^d` and satisfies the first-order Duhamel
equation, then `ψ` is a `C^1` solution of the infinite DNLS Cauchy problem. -/
theorem isSolution_of_duhamel_first_order {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα : HasInteractionRange ℓ α) {lam : ℝ} {ψ₀ : (Fin d → ℤ) → ℂ}
    {ψ : ℝ → (Fin d → ℤ) → ℂ}
    (hcont : ∀ x : Fin d → ℤ, ContinuousOn (fun t ↦ ψ t x) (Ici 0))
    (hint : ∀ t ∈ Ici (0 : ℝ), ∀ x : Fin d → ℤ,
      ψ t x = ψ₀ x + ∫ s in (0 : ℝ)..t, (-I * dnlsRHS α lam (ψ s) x)) :
    IsSolution α lam ψ₀ ψ := by
  have h0 : ∀ x : Fin d → ℤ, ψ 0 x = ψ₀ x := fun x ↦ by
    simpa using hint 0 le_rfl x
  have hd : ∀ x : Fin d → ℤ, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ ψ s x) (-I * dnlsRHS α lam (ψ t) x) (Ici 0) t := by
    intro x t ht
    let g : ℝ → ℂ := fun s ↦ -I * dnlsRHS α lam (ψ s) x
    have hg_cont : ContinuousOn g (Ici 0) :=
      continuousOn_const.mul (continuousOn_dnlsRHS_of_continuousOn hα lam hcont x)
    let G : ℝ → ℂ := fun s ↦ g (max s 0)
    have hG_cont : Continuous G :=
      hg_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
    have hG_deriv : HasDerivWithinAt (fun u ↦ ψ₀ x + ∫ s in (0 : ℝ)..u, G s) (G t) (Ici 0) t := by
      simpa using (hG_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt.const_add
        (ψ₀ x)
    have heq : EqOn (fun u ↦ ψ u x) (fun u ↦ ψ₀ x + ∫ s in (0 : ℝ)..u, G s) (Ici 0) := by
      intro u hu
      dsimp only
      rw [hint u hu x]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hu] at hs
      dsimp only [G]
      rw [max_eq_left hs.1]
    have hGt : G t = g t := by
      dsimp only [G]
      rw [max_eq_left ht]
    rw [hGt] at hG_deriv
    exact hG_deriv.congr heq (heq ht)
  have hc1 : ∀ x : Fin d → ℤ, ContDiffOn ℝ 1 (fun t ↦ ψ t x) (Ici 0) := fun x ↦
    contDiffOn_one_Ici_of_hasDerivWithinAt
      (continuousOn_const.mul (continuousOn_dnlsRHS_of_continuousOn hα lam hcont x))
      (hd x)
  exact (isSolution_iff α lam ψ₀ ψ).mpr ⟨h0, hc1, hd⟩

/-- Complex conjugate evolution `d/dt conj(ψ_t(x)) = i conj(G_x(ψ_t))` along solutions of the
infinite DNLS on `ℤ^d`. -/
theorem IsSolution.hasDerivWithinAt_conj {d : ℕ} {α : (Fin d → ℤ) → ℝ} {lam : ℝ}
    {ψ₀ : (Fin d → ℤ) → ℂ} {ψ : ℝ → (Fin d → ℤ) → ℂ}
    (hψ : IsSolution α lam ψ₀ ψ) :
    ∀ x : Fin d → ℤ, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ conj (ψ s x)) (I * conj (dnlsRHS α lam (ψ t) x)) (Ici 0) t := by
  rcases (isSolution_iff α lam ψ₀ ψ).mp hψ with ⟨_, _, hd⟩
  intro x t ht
  have hc := hasDerivWithinAt_complex_conj (hd x t ht)
  simpa [map_mul, map_neg, conj_I] using hc

/-- Continuity and time-derivative identity `d/dt (-i G_x(ψ_t)) = P^x(ψ_t)` along solutions of the
infinite DNLS on `ℤ^d`. -/
theorem IsSolution.hasDerivWithinAt_secondOrder {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    {lam : ℝ} {ψ₀ : (Fin d → ℤ) → ℂ} {ψ : ℝ → (Fin d → ℤ) → ℂ}
    (hψ : IsSolution α lam ψ₀ ψ) (hα : HasInteractionRange ℓ α) :
    ∀ x : Fin d → ℤ,
      ContinuousOn (fun s ↦ dnlsSecondOrder α lam (ψ s) x) (Ici 0) ∧
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ -I * dnlsRHS α lam (ψ s) x)
          (dnlsSecondOrder α lam (ψ t) x) (Ici 0) t := by
  rcases (isSolution_iff α lam ψ₀ ψ).mp hψ with ⟨_, hc1_all, hd⟩
  intro x
  have hcont : ∀ z : Fin d → ℤ, ContinuousOn (fun s ↦ ψ s z) (Ici 0) :=
    fun z ↦ (hc1_all z).continuousOn
  have hnorm_cont : ∀ z : Fin d → ℤ, ContinuousOn (fun s ↦ ((‖ψ s z‖ ^ 2 : ℝ) : ℂ)) (Ici 0) :=
    fun z ↦ Complex.continuous_ofReal.comp_continuousOn (((hcont z).norm).pow 2)
  have hnorm4_cont : ContinuousOn (fun s ↦ ((‖ψ s x‖ ^ 4 : ℝ) : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn (((hcont x).norm).pow 4)
  have hcont_P : ContinuousOn (fun s ↦ dnlsSecondOrder α lam (ψ s) x) (Ici 0) := by
    have heq : (fun s ↦ dnlsSecondOrder α lam (ψ s) x) = fun s ↦
        -(∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) *
            ∑ z ∈ latticeBall d y ℓ, (α (y - z) : ℂ) * ψ s z)
        - (lam : ℂ) * (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (‖ψ s y‖ ^ 2 : ℝ) * ψ s y)
        - 2 * (lam : ℂ) * (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ s y * (‖ψ s x‖ ^ 2 : ℝ))
        - ((lam ^ 2 : ℝ) : ℂ) * (‖ψ s x‖ ^ 4 : ℝ) * ψ s x
        + (lam : ℂ) * ψ s x ^ 2 *
            (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * conj (ψ s y)) := by
      ext s
      exact dnlsSecondOrder_eq_sum hα lam (ψ s) x
    rw [heq]
    have hc1 : ContinuousOn
        (fun s ↦ ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) *
          ∑ z ∈ latticeBall d y ℓ, (α (y - z) : ℂ) * ψ s z) (Ici 0) :=
      continuousOn_sum fun y _ ↦ continuousOn_const.mul
        (continuousOn_sum fun z _ ↦ continuousOn_const.mul (hcont z))
    have hc2 : ContinuousOn
        (fun s ↦ ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (‖ψ s y‖ ^ 2 : ℝ) * ψ s y) (Ici 0) :=
      continuousOn_sum fun y _ ↦
        (continuousOn_const.mul (hnorm_cont y)).mul (hcont y)
    have hc3 : ContinuousOn
        (fun s ↦ ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ s y * (‖ψ s x‖ ^ 2 : ℝ)) (Ici 0) :=
      continuousOn_sum fun y _ ↦
        (continuousOn_const.mul (hcont y)).mul (hnorm_cont x)
    have hc4 : ContinuousOn
        (fun s ↦ ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * conj (ψ s y)) (Ici 0) :=
      continuousOn_sum fun y _ ↦
        continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn (hcont y))
    exact ((((hc1.neg.sub (continuousOn_const.mul hc2)).sub
      (continuousOn_const.mul hc3)).sub
      ((continuousOn_const.mul hnorm4_cont).mul (hcont x))).add
      ((continuousOn_const.mul ((hcont x).pow 2)).mul hc4))
  refine ⟨hcont_P, fun t ht ↦ ?_⟩
  have hfun : (fun s ↦ -I * dnlsRHS α lam (ψ s) x) = fun s ↦
      -I * ((∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ s y) +
        (lam : ℂ) * ((ψ s x * ψ s x) * conj (ψ s x))) := by
    ext s
    rw [dnlsRHS_eq_sum hα, complex_norm_sq_coe_eq_mul_conj]
    ring
  rw [hfun]
  have hd_lin : HasDerivWithinAt
      (fun s ↦ ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ s y)
      (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (-I * dnlsRHS α lam (ψ t) y)) (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun y _ ↦ (hd y t ht).const_mul (α (x - y) : ℂ)
  have hd_zx := hd x t ht
  have hd_czx := hψ.hasDerivWithinAt_conj x t ht
  have hd_sq : HasDerivWithinAt (fun s ↦ ψ s x * ψ s x)
      ((-I * dnlsRHS α lam (ψ t) x) * ψ t x + ψ t x * (-I * dnlsRHS α lam (ψ t) x)) (Ici 0) t :=
    hd_zx.mul hd_zx
  have hd_cub : HasDerivWithinAt (fun s ↦ (ψ s x * ψ s x) * conj (ψ s x))
      (((-I * dnlsRHS α lam (ψ t) x) * ψ t x + ψ t x * (-I * dnlsRHS α lam (ψ t) x)) *
          conj (ψ t x) +
        (ψ t x * ψ t x) * (I * conj (dnlsRHS α lam (ψ t) x))) (Ici 0) t :=
    hd_sq.mul hd_czx
  have hd_tot := (hd_lin.add (hd_cub.const_mul (lam : ℂ))).const_mul (-I)
  convert hd_tot using 1
  rw [dnlsSecondOrder_eq_sum hα]
  have hGx : dnlsRHS α lam (ψ t) x =
      (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ t y) +
        (lam : ℂ) * (‖ψ t x‖ ^ 2 : ℝ) * ψ t x :=
    dnlsRHS_eq_sum hα lam (ψ t) x
  have hcGx : conj (dnlsRHS α lam (ψ t) x) =
      (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * conj (ψ t y)) +
        (lam : ℂ) * (‖ψ t x‖ ^ 2 : ℝ) * conj (ψ t x) := by
    rw [hGx, map_add, map_mul, map_mul, conj_ofReal, conj_ofReal, map_sum]
    simp_rw [map_mul, conj_ofReal]
  have hlin_expand :
      (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (-I * dnlsRHS α lam (ψ t) y)) =
        (-I) * (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) *
            ∑ z ∈ latticeBall d y ℓ, (α (y - z) : ℂ) * ψ t z) +
          (-I) * (lam : ℂ) *
            (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (‖ψ t y‖ ^ 2 : ℝ) * ψ t y) := by
    have hstep : ∀ y ∈ latticeBall d x ℓ,
        (α (x - y) : ℂ) * (-I * dnlsRHS α lam (ψ t) y) =
          (-I) * ((α (x - y) : ℂ) * ∑ z ∈ latticeBall d y ℓ, (α (y - z) : ℂ) * ψ t z) +
            ((-I) * (lam : ℂ)) * ((α (x - y) : ℂ) * (‖ψ t y‖ ^ 2 : ℝ) * ψ t y) := by
      intro y _
      rw [dnlsRHS_eq_sum hα lam (ψ t) y]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hns_x : ψ t x * conj (ψ t x) = ((‖ψ t x‖ ^ 2 : ℝ) : ℂ) :=
    (complex_norm_sq_coe_eq_mul_conj (ψ t x)).symm
  have hnorm4 :
      ((‖ψ t x‖ ^ 4 : ℝ) : ℂ) = ((‖ψ t x‖ ^ 2 : ℝ) : ℂ) * ((‖ψ t x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hlam2 : ((lam ^ 2 : ℝ) : ℂ) = (lam : ℂ) ^ 2 := by push_cast; ring
  have hsum_mul :
      (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ t y * (‖ψ t x‖ ^ 2 : ℝ)) =
        (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ t y) * (‖ψ t x‖ ^ 2 : ℝ) :=
    (Finset.sum_mul _ _ _).symm
  rw [hcGx, hGx, hlin_expand, hsum_mul, hnorm4, hlam2]
  set S₁ := ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) *
    ∑ z ∈ latticeBall d y ℓ, (α (y - z) : ℂ) * ψ t z
  set S₂ := ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (‖ψ t y‖ ^ 2 : ℝ) * ψ t y
  set S₃ := ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ t y
  set S₄ := ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * conj (ψ t y)
  set N := ((‖ψ t x‖ ^ 2 : ℝ) : ℂ)
  have hII : I * I = (-1 : ℂ) := I_mul_I
  have hcube : ψ t x ^ 2 * conj (ψ t x) = N * ψ t x := by
    rw [sq, mul_assoc, hns_x, mul_comm]
  calc -S₁ - (lam : ℂ) * S₂ - 2 * (lam : ℂ) * (S₃ * N) - (lam : ℂ) ^ 2 * (N * N) * ψ t x +
        (lam : ℂ) * ψ t x ^ 2 * S₄
      = (I * I) * S₁ + (I * I) * (lam : ℂ) * S₂ +
          2 * (I * I) * (lam : ℂ) * (ψ t x * conj (ψ t x)) * (S₃ + (lam : ℂ) * N * ψ t x) -
          (I * I) * (lam : ℂ) *
            (ψ t x ^ 2 * S₄ + (lam : ℂ) * N * (ψ t x ^ 2 * conj (ψ t x))) := by
          rw [hns_x, hcube, hII]; ring
    _ = -I * ((-I * S₁ + -I * (lam : ℂ) * S₂) +
          (lam : ℂ) * (((-I * (S₃ + (lam : ℂ) * N * ψ t x)) * ψ t x +
              ψ t x * (-I * (S₃ + (lam : ℂ) * N * ψ t x))) * conj (ψ t x) +
            (ψ t x * ψ t x) * (I * (S₄ + (lam : ℂ) * N * conj (ψ t x))))) := by
          ring

/-- Second-order Duhamel integral expansion on `[0, ∞)` for solutions of the finite periodic DNLS on
`Λ_L`. -/
theorem IsFiniteSolution.duhamel_second_order {d : ℕ} {α : (Fin d → ℤ) → ℝ}
    {lam : ℝ} {L : ℕ} {ψ₀ : PeriodicBox d L → ℂ} {ψ : ℝ → PeriodicBox d L → ℂ}
    (hψ : IsFiniteSolution α lam L ψ₀ ψ) :
    ∀ t ∈ Ici (0 : ℝ), ∀ x : PeriodicBox d L,
      ψ t x = ψ₀ x - I * (t : ℂ) * finiteDnlsRHS α lam L ψ₀ x +
        ∫ s in (0 : ℝ)..t, ((t - s : ℝ) : ℂ) * finiteDnlsSecondOrder α lam L (ψ s) x := by
  rcases (isFiniteSolution_iff α lam L ψ₀ ψ).mp hψ with ⟨h0, _, hd⟩
  intro t ht x
  obtain ⟨hcont_P, hd_P⟩ := hψ.hasDerivWithinAt_secondOrder x
  let F : ℝ → ℂ := fun s ↦ ψ s x + ((t - s : ℝ) : ℂ) * (-I * finiteDnlsRHS α lam L (ψ s) x)
  let F' : ℝ → ℂ := fun s ↦ ((t - s : ℝ) : ℂ) * finiteDnlsSecondOrder α lam L (ψ s) x
  have hcont_F' : ContinuousOn F' (Ici 0) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub continuousOn_id)).mul
      hcont_P
  have hd_F : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt F (F' s) (Ici 0) s := by
    intro s hs
    have hd_sub : HasDerivWithinAt (fun u : ℝ ↦ ((t - u : ℝ) : ℂ)) (-1 : ℂ) (Ici 0) s := by
      have h1 : HasDerivWithinAt (fun u : ℝ ↦ t - u) (-1 : ℝ) (Ici 0) s := by
        simpa using ((hasDerivAt_id s).const_sub t).hasDerivWithinAt
      simpa using h1.ofReal_comp
    have hmul := hd_sub.mul (hd_P s hs)
    convert (hd s hs x).add hmul using 1
    dsimp only [F']
    ring
  have hint := integral_eq_sub_of_hasDerivWithinAt_Ici hcont_F' hd_F ht
  have hFt : F t = ψ t x := by simp [F]
  have hF0 : F 0 = ψ₀ x - I * (t : ℂ) * finiteDnlsRHS α lam L ψ₀ x := by
    dsimp only [F]
    rw [h0]
    simp only [sub_zero]
    ring
  rw [hint, hFt, hF0]
  abel

/-- Second-order Duhamel integral expansion on `[0, ∞)` for solutions of the infinite DNLS Cauchy
problem on `ℤ^d`. -/
theorem IsSolution.duhamel_second_order {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    {lam : ℝ} {ψ₀ : (Fin d → ℤ) → ℂ} {ψ : ℝ → (Fin d → ℤ) → ℂ}
    (hψ : IsSolution α lam ψ₀ ψ) (hα : HasInteractionRange ℓ α) :
    ∀ t ∈ Ici (0 : ℝ), ∀ x : Fin d → ℤ,
      ψ t x = ψ₀ x - I * (t : ℂ) * dnlsRHS α lam ψ₀ x +
        ∫ s in (0 : ℝ)..t, ((t - s : ℝ) : ℂ) * dnlsSecondOrder α lam (ψ s) x := by
  rcases (isSolution_iff α lam ψ₀ ψ).mp hψ with ⟨h0, _, hd⟩
  intro t ht x
  obtain ⟨hcont_P, hd_P⟩ := hψ.hasDerivWithinAt_secondOrder hα x
  let F : ℝ → ℂ := fun s ↦ ψ s x + ((t - s : ℝ) : ℂ) * (-I * dnlsRHS α lam (ψ s) x)
  let F' : ℝ → ℂ := fun s ↦ ((t - s : ℝ) : ℂ) * dnlsSecondOrder α lam (ψ s) x
  have hcont_F' : ContinuousOn F' (Ici 0) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub continuousOn_id)).mul
      hcont_P
  have hd_F : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt F (F' s) (Ici 0) s := by
    intro s hs
    have hd_sub : HasDerivWithinAt (fun u : ℝ ↦ ((t - u : ℝ) : ℂ)) (-1 : ℂ) (Ici 0) s := by
      have h1 : HasDerivWithinAt (fun u : ℝ ↦ t - u) (-1 : ℝ) (Ici 0) s := by
        simpa using ((hasDerivAt_id s).const_sub t).hasDerivWithinAt
      simpa using h1.ofReal_comp
    have hmul := hd_sub.mul (hd_P s hs)
    convert (hd x s hs).add hmul using 1
    dsimp only [F']
    ring
  have hint := integral_eq_sub_of_hasDerivWithinAt_Ici hcont_F' hd_F ht
  have hψ0_eq : ψ 0 = ψ₀ := funext h0
  have hFt : F t = ψ t x := by simp [F]
  have hF0 : F 0 = ψ₀ x - I * (t : ℂ) * dnlsRHS α lam ψ₀ x := by
    dsimp only [F]
    rw [hψ0_eq]
    simp only [sub_zero]
    ring
  rw [hint, hFt, hF0]
  abel

end Papers.arxiv_2303_06325
