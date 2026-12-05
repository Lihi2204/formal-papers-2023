module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Qiang Zhao, "The Linear Stability and
   Basic Reproduction Numbers for Autonomous FDEs", arXiv:2302.12613,
   https://arxiv.org/abs/2302.12613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12613.FiniteDimStability
public import Papers.arxiv_2302_12613.SemigroupSpectral
public import PaperLib.Analysis.Complex.HadamardFactorization.Factorization

import PaperLib.Analysis.Spectral.RieszPerturbation
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

/-!
# Characteristic Matrix, Spectral Mapping, and Theorem 2.1 for Finite-Dimensional FDEs

Formalization of the characteristic equation, complexified generator spectrum, Hadamard existence
and attainment of the stability modulus $s(L)$, spectral mapping $r(T(t)) = e^{s(L) t}$, and
Theorem 2.1 ($\mathrm{sign}(s(L)) = \mathrm{sign}(s(\hat{L}))$ under `(K)`) for Section 2 of
Xiao-Qiang Zhao, *The Linear Stability and Basic Reproduction Numbers for Autonomous FDEs*
(`arXiv:2302.12613v1`), under standard Lean axioms.

## Main declarations

* `expHistory`, `expHistoryCLM`, `fdeCharMatrix`, `IsFdeEigenvalue`,
  `isFdeEigenvalue_iff_exists_mulVec_eq_zero`
* `mem_fdeSemigroup_generator_graph_iff`, `fdeResolventInt`, `fdeResolvent`,
  `isResolventAt_fdeResolvent`, `mem_spectrum_complexify_generator_iff`
* `differentiable_det_fdeCharMatrix`, `orderLE_det_fdeCharMatrix`, `exists_isFdeEigenvalue`,
  `fdeEigenvalueReSet`, `fdeStabilityModulus`, `bddAbove_fdeEigenvalueReSet`,
  `finite_isFdeEigenvalue_re_ge`, `isGreatest_fdeStabilityModulus`
* `fdeSemigroup_growthBound_eq`, `gelfandRadius_fdeSemigroup_eq_exp`
* `fdeStabilityModulus_lt_zero_iff_of_isQuasimonotoneK`,
  `fdeStabilityModulus_eq_zero_iff_of_isQuasimonotoneK`,
  `zero_lt_fdeStabilityModulus_iff_of_isQuasimonotoneK`,
  `sign_fdeStabilityModulus_eq_of_isQuasimonotoneK`,
  `realSign_fdeStabilityModulus_eq_of_isQuasimonotoneK` (Theorem 2.1)

## Source correspondence

* `main.tex`, Section 2 (lines 137–190):
  characteristic eigenvalues, stability modulus $s(L)$, spectral mapping $r(T(t)) = e^{s(L)t}$,
  and Theorem 2.1.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Bornology Filter MeasureTheory Metric Set Topology
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2302_12613

open TauCeti (Complexification OrderLE)
open TauCeti.Semigroups

/-! ### Section 1: Exponential histories and the characteristic matrix -/

private def evalC {τ : ℝ} {m : ℕ}
    (z : Complexification C(Icc (-τ) 0, Fin m → ℝ)) (θ : Icc (-τ) 0) : Fin m → ℂ :=
  fun i ↦ ⟨z.re θ i, z.im θ i⟩

private lemma evalC_mk {τ : ℝ} {m : ℕ} (f : Icc (-τ) 0 → Fin m → ℂ)
    (hre : Continuous fun θ i ↦ (f θ i).re) (him : Continuous fun θ i ↦ (f θ i).im)
    (θ : Icc (-τ) 0) :
    evalC (⟨⟨fun θ i ↦ (f θ i).re, hre⟩, ⟨fun θ i ↦ (f θ i).im, him⟩⟩ :
      Complexification C(Icc (-τ) 0, Fin m → ℝ)) θ = f θ := funext fun _ ↦ Complex.ext rfl rfl

private lemma evalC_smul {τ : ℝ} {m : ℕ} (c : ℂ)
    (z : Complexification C(Icc (-τ) 0, Fin m → ℝ)) (θ : Icc (-τ) 0) :
    evalC (c • z) θ = c • evalC z θ := by
  ext i; apply Complex.ext
  · simp only [evalC, Complexification.smul_re, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re]
  · simp only [evalC, Complexification.smul_im, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_im]; ring

private lemma evalC_injective {τ : ℝ} {m : ℕ} {z w : Complexification C(Icc (-τ) 0, Fin m → ℝ)}
    (h : ∀ θ : Icc (-τ) 0, evalC z θ = evalC w θ) : z = w :=
  Complexification.ext (by ext θ i; exact congrArg Complex.re (congrFun (h θ) i))
    (by ext θ i; exact congrArg Complex.im (congrFun (h θ) i))

private lemma continuous_evalC {τ : ℝ} {m : ℕ}
    (z : Complexification C(Icc (-τ) 0, Fin m → ℝ)) : Continuous (evalC z) :=
  continuous_pi fun i ↦
    ((Complex.continuous_ofReal.comp ((continuous_apply i).comp z.re.continuous)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply i).comp z.im.continuous)).mul
        (continuous_const : Continuous fun _ : Icc (-τ) 0 ↦ Complex.I))).congr fun θ ↦ by
      apply Complex.ext
      · dsimp [evalC]; simp
      · dsimp [evalC]; simp

private lemma norm_equivPi_le {m : ℕ} (w : Complexification (Fin m → ℝ)) :
    ‖Complexification.equivPi (Fin m) w‖ ≤ 2 * ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  have h1 : |(Complexification.equivPi (Fin m) w i).re| ≤ ‖w‖ := by
    rw [Complexification.equivPi_apply, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm w.re i).trans (Complexification.norm_re_le w)
  have h2 : |(Complexification.equivPi (Fin m) w i).im| ≤ ‖w‖ := by
    rw [Complexification.equivPi_apply, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm w.im i).trans (Complexification.norm_im_le w)
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

private lemma norm_evalC_le {τ : ℝ} {m : ℕ}
    (z : Complexification C(Icc (-τ) 0, Fin m → ℝ)) (θ : Icc (-τ) 0) : ‖evalC z θ‖ ≤ 2 * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  have h1 : |(evalC z θ i).re| ≤ ‖z‖ := by
    change |z.re θ i| ≤ ‖z‖
    rw [← Real.norm_eq_abs]
    exact ((norm_le_pi_norm (z.re θ) i).trans (z.re.norm_coe_le_norm θ)).trans
      (Complexification.norm_re_le z)
  have h2 : |(evalC z θ i).im| ≤ ‖z‖ := by
    change |z.im θ i| ≤ ‖z‖
    rw [← Real.norm_eq_abs]
    exact ((norm_le_pi_norm (z.im θ) i).trans (z.im.norm_coe_le_norm θ)).trans
      (Complexification.norm_im_le z)
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

private lemma norm_le_of_norm_evalC_le {τ : ℝ} {m : ℕ}
    {z : Complexification C(Icc (-τ) 0, Fin m → ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ θ : Icc (-τ) 0, ‖evalC z θ‖ ≤ M) : ‖z‖ ≤ M :=
  Complexification.norm_le_iff.mpr fun u ↦ (ContinuousMap.norm_le _ hM).mpr fun θ ↦
    (pi_norm_le_iff_of_nonneg hM).mpr fun i ↦ by
      have heq : ((u : ℂ) • z).re θ i = ((u : ℂ) * evalC z θ i).re := by
        simp only [Complexification.smul_re, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, evalC, Complex.mul_re]
      rw [Real.norm_eq_abs, heq]
      exact (Complex.abs_re_le_norm _).trans <| by
        rw [norm_mul, Circle.norm_coe, one_mul]; exact (norm_le_pi_norm _ i).trans (h θ)

private lemma norm_cexp_mul_le {τ : ℝ} (hτ : 0 ≤ τ) (c : ℂ) {s : ℝ} (hs : s ∈ Icc (-τ) 0) :
    ‖Complex.exp (c * (s : ℂ))‖ ≤ Real.exp (τ * ‖c‖) := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul (abs_le.mpr ⟨hs.1, hs.2.trans hτ⟩) (Complex.abs_re_le_norm c) (abs_nonneg _) hτ

private lemma norm_mulVec_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (w : Fin m → ℂ) :
    ‖M *ᵥ w‖ ≤ (∑ i : Fin m, ∑ j : Fin m, ‖M i j‖) * ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg w))).mpr fun i ↦ ?_
  calc ‖(M *ᵥ w) i‖ = ‖∑ j : Fin m, M i j * w j‖ := rfl
    _ ≤ ∑ j : Fin m, ‖M i j * w j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin m, ‖M i j‖ * ‖w‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w j) (norm_nonneg _)
    _ = (∑ j : Fin m, ‖M i j‖) * ‖w‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ k : Fin m, ∑ j : Fin m, ‖M k j‖) * ‖w‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ i))
        (norm_nonneg w)

private lemma norm_pi_single_one_le {m : ℕ} (j : Fin m) :
    ‖(Pi.single j (1 : ℂ) : Fin m → ℂ)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; rw [Pi.single_eq_same, norm_one]
    · rw [Pi.single_eq_of_ne hkj, norm_zero]; exact zero_le_one

/-- Complex exponential history $\theta \mapsto e^{\lambda \theta} v$ in the complexification of
$C([-\tau, 0], \mathbb{R}^m)$. -/
@[expose] def expHistory (τ : ℝ) (m : ℕ) (lam : ℂ) (v : Fin m → ℂ) :
    Complexification C(Icc (-τ) 0, Fin m → ℝ) :=
  ⟨⟨fun θ i ↦ (Complex.exp (lam * (θ.1 : ℂ)) * v i).re,
      continuous_pi fun _ ↦ Complex.continuous_re.comp ((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val))).mul
        continuous_const)⟩,
    ⟨fun θ i ↦ (Complex.exp (lam * (θ.1 : ℂ)) * v i).im,
      continuous_pi fun _ ↦ Complex.continuous_im.comp ((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val))).mul
        continuous_const)⟩⟩

@[simp, grind =] theorem expHistory_re_apply (τ : ℝ) (m : ℕ) (lam : ℂ) (v : Fin m → ℂ)
    (θ : Icc (-τ) 0) (i : Fin m) :
    (expHistory τ m lam v).re θ i = (Complex.exp (lam * (θ.1 : ℂ)) * v i).re := rfl

@[simp, grind =] theorem expHistory_im_apply (τ : ℝ) (m : ℕ) (lam : ℂ) (v : Fin m → ℂ)
    (θ : Icc (-τ) 0) (i : Fin m) :
    (expHistory τ m lam v).im θ i = (Complex.exp (lam * (θ.1 : ℂ)) * v i).im := rfl

private lemma evalC_expHistory (τ : ℝ) (m : ℕ) (lam : ℂ) (v : Fin m → ℂ) (θ : Icc (-τ) 0) :
    evalC (expHistory τ m lam v) θ = Complex.exp (lam * (θ.1 : ℂ)) • v :=
  funext fun _ ↦ Complex.ext rfl rfl

theorem expHistory_add (τ : ℝ) (m : ℕ) (lam : ℂ) (v w : Fin m → ℂ) :
    expHistory τ m lam (v + w) = expHistory τ m lam v + expHistory τ m lam w :=
  evalC_injective fun θ ↦ by
    change evalC _ θ = evalC _ θ + evalC _ θ
    rw [evalC_expHistory, evalC_expHistory, evalC_expHistory, smul_add]

theorem expHistory_smul (τ : ℝ) (m : ℕ) (lam c : ℂ) (v : Fin m → ℂ) :
    expHistory τ m lam (c • v) = c • expHistory τ m lam v :=
  evalC_injective fun θ ↦ by rw [evalC_smul, evalC_expHistory, evalC_expHistory, smul_comm]

@[simp] theorem expHistory_zero (τ : ℝ) (m : ℕ) (lam : ℂ) : expHistory τ m lam 0 = 0 :=
  evalC_injective fun θ ↦ by
    rw [evalC_expHistory, smul_zero]; exact funext fun _ ↦ Complex.ext rfl rfl

private lemma norm_expHistory_le_exp_mul {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (lam : ℂ) (v : Fin m → ℂ) : ‖expHistory τ m lam v‖ ≤ Real.exp (τ * ‖lam‖) * ‖v‖ :=
  norm_le_of_norm_evalC_le (by positivity) fun θ ↦ by
    rw [evalC_expHistory, norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_cexp_mul_le hτ lam θ.2) (norm_nonneg v)

private lemma norm_expHistory_le_of_re_ge {τ : ℝ} (_hτ : 0 ≤ τ) {m : ℕ}
    {lam : ℂ} {R₀ : ℝ} (hre : R₀ ≤ lam.re) (v : Fin m → ℂ) :
    ‖expHistory τ m lam v‖ ≤ Real.exp (max (-R₀) 0 * τ) * ‖v‖ :=
  norm_le_of_norm_evalC_le (by positivity) fun θ ↦ by
    rw [evalC_expHistory, norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg v)
    rw [show lam.re * θ.1 = (-lam.re) * (-θ.1) by ring]
    exact (mul_le_mul_of_nonneg_right ((neg_le_neg hre).trans (le_max_left _ _))
      (by linarith [θ.2.2])).trans
      (mul_le_mul_of_nonneg_left (by linarith [θ.2.1]) (le_max_right _ _))

/-- `expHistory` bundled as a continuous $\mathbb{C}$-linear map from $\mathbb{C}^m$ into the
complexified history space. -/
def expHistoryCLM {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) (lam : ℂ) :
    (Fin m → ℂ) →L[ℂ] Complexification C(Icc (-τ) 0, Fin m → ℝ) :=
  LinearMap.mkContinuous
    { toFun := expHistory τ m lam, map_add' := expHistory_add τ m lam,
      map_smul' := expHistory_smul τ m lam }
    (Real.exp (τ * ‖lam‖)) (norm_expHistory_le_exp_mul hτ lam)

/-- Characteristic matrix $\Delta(\lambda) = \lambda I - L_{\mathbb{C}}(e^{\lambda \cdot} I)$ of
the linear autonomous FDE $u'(t) = L(u_t)$. -/
@[expose] def fdeCharMatrix {τ : ℝ} (_hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (lam : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  lam • (1 : Matrix (Fin m) (Fin m) ℂ) - Matrix.of fun i j ↦
    (Complexification.equivPi (Fin m) (L.complexify (expHistory τ m lam (Pi.single j 1)))) i

theorem fdeCharMatrix_def {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (lam : ℂ) :
    fdeCharMatrix hτ L lam = lam • (1 : Matrix (Fin m) (Fin m) ℂ) - Matrix.of fun i j ↦
      (Complexification.equivPi (Fin m) (L.complexify (expHistory τ m lam (Pi.single j 1)))) i :=
  rfl

theorem fdeCharMatrix_mulVec {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (lam : ℂ) (v : Fin m → ℂ) :
    fdeCharMatrix hτ L lam *ᵥ v =
      lam • v - Complexification.equivPi (Fin m) (L.complexify (expHistory τ m lam v)) := by
  have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : ℂ) := by
    ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let F : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
    (Complexification.equivPi (Fin m)).toContinuousLinearMap.comp
      (L.complexify.comp (expHistoryCLM hτ m lam))
  have hF : F v = ∑ j : Fin m, v j • F (Pi.single j 1) := by
    conv_lhs => rw [hv]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul F (v j) _
  rw [fdeCharMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  change lam • v - _ = lam • v - F v; rw [hF]; ext i
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Characteristic eigenvalue predicate $\det \Delta(\lambda) = 0$ for $u'(t) = L(u_t)$. -/
@[expose] def IsFdeEigenvalue {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (lam : ℂ) : Prop :=
  (fdeCharMatrix hτ L lam).det = 0

theorem isFdeEigenvalue_def {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (lam : ℂ) :
    IsFdeEigenvalue hτ L lam = ((fdeCharMatrix hτ L lam).det = 0) := rfl

@[simp, grind =] theorem isFdeEigenvalue_iff {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} {lam : ℂ} :
    IsFdeEigenvalue hτ L lam ↔ (fdeCharMatrix hτ L lam).det = 0 := Iff.rfl

theorem isFdeEigenvalue_iff_exists_mulVec_eq_zero {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (lam : ℂ) :
    IsFdeEigenvalue hτ L lam ↔ ∃ v : Fin m → ℂ, v ≠ 0 ∧ fdeCharMatrix hτ L lam *ᵥ v = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.symm

/-! ### Section 2: Generator characterization and explicit complex resolvent -/

private def evalHistCLM {τ : ℝ} {m : ℕ} (θ : Icc (-τ) 0) :
    C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.mkContinuous { toFun := (· θ), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun ϕ ↦ by rw [one_mul]; exact ϕ.norm_coe_le_norm θ)

/-- Exact characterization of the real infinitesimal generator of `fdeSemigroup hτ L`:
`(ϕ, ψ)` belongs to the generator graph iff `ψ(0) = L ϕ` and `ϕ(0) - ϕ(θ) = ∫_θ^0 ψ(r) dr`. -/
theorem mem_fdeSemigroup_generator_graph_iff {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (ϕ ψ : C(Icc (-τ) 0, Fin m → ℝ)) :
    (ϕ, ψ) ∈ (fdeSemigroup hτ L).generator.graph ↔
      ψ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ = L ϕ ∧
        ∀ θ : Icc (-τ) 0, ϕ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ - ϕ θ =
          ∫ r in θ.1..0, ψ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r) := by
  let S := fdeSemigroup hτ L; let t₀ : Icc (-τ) 0 := ⟨0, neg_nonpos.mpr hτ, le_rfl⟩
  constructor
  · intro hmem
    obtain ⟨x, hx1, hx2⟩ := (LinearPMap.mem_graph_iff S.generator).mp hmem
    dsimp only at hx1 hx2
    have hdom : ϕ ∈ S.domain := by rw [← S.generator_domain, ← hx1]; exact x.2
    have hgen : S.generator ⟨ϕ, by rw [S.generator_domain]; exact hdom⟩ = ψ := by
      have hx_eq : (⟨ϕ, by rw [S.generator_domain]; exact hdom⟩ : S.generator.domain) = x :=
        Subtype.ext hx1.symm
      rw [hx_eq, hx2]
    constructor
    · have hder1 := (evalHistCLM t₀).hasFDerivAt.comp_hasDerivWithinAt 0
        (S.realOperator_hasDerivWithinAt_zero ⟨ϕ, hdom⟩)
      change HasDerivWithinAt (fun s ↦ S.realOperator s ϕ t₀)
        (S.generator ⟨ϕ, by rw [S.generator_domain]; exact hdom⟩ t₀) (Ici 0) 0 at hder1
      rw [hgen] at hder1
      have hder1' : HasDerivWithinAt (fdeSolution hτ L ϕ) (ψ t₀) (Ici 0) 0 := hder1.congr
        (fun s hs ↦ by
          dsimp only [S]
          rw [fdeSemigroup_realOperator_apply hτ L hs ϕ t₀]
          exact congrArg (fdeSolution hτ L ϕ) (add_zero s).symm)
        (by
          dsimp only [S]
          rw [fdeSemigroup_realOperator_apply hτ L le_rfl ϕ t₀]
          exact congrArg (fdeSolution hτ L ϕ) (add_zero 0).symm)
      obtain ⟨_, hu, hderiv⟩ := isLinearFdeSol_fdeSolution hτ L ϕ
      have hder2 : HasDerivWithinAt (fdeSolution hτ L ϕ) (L ϕ) (Ici 0) 0 := by
        simpa only [show historyMap (fdeSolution hτ L ϕ) hu 0 le_rfl = ϕ by
          ext θ i; simp only [historyMap_apply, zero_add, fdeSolution_apply_init]] using
          hderiv 0 le_rfl
      exact (hder1'.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hder2.derivWithin (uniqueDiffWithinAt_Ici 0))
    · intro θ
      let g : ℝ → Fin m → ℝ := fun r ↦ ψ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r)
      have hF_deriv : ∀ s ∈ Ioo 0 (-θ.1),
          HasDerivWithinAt (fun u : ℝ ↦ S.realOperator u ϕ θ) (g (s + θ.1)) (Ioi s) s := by
        intro s hs
        have h0 := ((evalHistCLM θ).hasFDerivAt.comp_hasDerivWithinAt s
          (S.realOperator_hasDerivWithinAt_map_generator ⟨ϕ, hdom⟩ hs.1.le)).mono
            Ioi_subset_Ici_self
        change HasDerivWithinAt (fun u ↦ S.realOperator u ϕ θ)
          (S.realOperator s (S.generator ⟨ϕ, by rw [S.generator_domain]; exact hdom⟩) θ)
          (Ioi s) s at h0
        have hmem_Icc : s + θ.1 ∈ Icc (-τ) 0 := ⟨by linarith [hs.1, θ.2.1], by linarith [hs.2]⟩
        rw [hgen, fdeSemigroup_realOperator_apply hτ L hs.1.le ψ θ] at h0
        rwa [show fdeSolution hτ L ψ (s + θ.1) = g (s + θ.1) by
          dsimp only [g]; rw [projIcc_of_mem (neg_nonpos.mpr hτ) hmem_Icc]
          exact fdeSolution_apply_init hτ L ψ ⟨s + θ.1, hmem_Icc⟩] at h0
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
        (show 0 ≤ -θ.1 by linarith [θ.2.2])
        ((evalHistCLM θ).continuous.comp (S.continuous_realOperator_apply ϕ)).continuousOn hF_deriv
        (((ψ.continuous.comp continuous_projIcc).comp
          (continuous_id.add continuous_const)).intervalIntegrable 0 (-θ.1))
      have hshift := intervalIntegral.integral_comp_add_right (f := g) (a := 0) (b := -θ.1) θ.1
      rw [zero_add, neg_add_cancel] at hshift
      rw [← hshift, hftc]
      change _ = (fdeSemigroup hτ L).realOperator (-θ.1) ϕ θ -
        (fdeSemigroup hτ L).realOperator 0 ϕ θ
      rw [fdeSemigroup_realOperator_apply hτ L (show 0 ≤ -θ.1 by linarith [θ.2.2]),
        fdeSemigroup_realOperator_apply hτ L le_rfl, neg_add_cancel, zero_add,
        fdeSolution_apply_init]
      exact congrArg (· - ϕ θ) (fdeSolution_apply_init hτ L ϕ t₀).symm
  · rintro ⟨hψ0, hint⟩
    let H : C(ℝ, C(Icc (-τ) 0, Fin m → ℝ)) := ContinuousMap.curry
      ⟨fun p : ℝ × Icc (-τ) 0 ↦ fdeSolution hτ L ϕ (max p.1 0 + p.2.1),
        (continuous_fdeSolution hτ L ϕ).comp (((continuous_id.max continuous_const).comp
          continuous_fst).add (continuous_subtype_val.comp continuous_snd))⟩
    have hH0 : H 0 = ϕ := by
      ext θ i; change fdeSolution hτ L ϕ (max 0 0 + θ.1) i = ϕ θ i
      rw [max_self, zero_add, fdeSolution_apply_init]
    let g : ℝ → Fin m → ℝ := fun r ↦
      if r ≤ 0 then ψ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r) else L (H r)
    have hg_Iic : EqOn g (fun r ↦ ψ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r)) (Iic 0) :=
      fun _ hr ↦ ite_eq_left_iff.mpr fun h ↦ absurd hr h
    have hg_Ici : EqOn g (fun r ↦ L (H r)) (Ici 0) := fun r hr ↦ by
      rcases (mem_Ici.mp hr).eq_or_lt with rfl | hpos
      · simp only [g, le_refl, ↓reduceIte, hH0]
        rw [projIcc_of_mem (neg_nonpos.mpr hτ) t₀.2]
        exact hψ0
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos)
    have hg_cont : Continuous g := by
      rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
      exact ((ψ.continuous.comp continuous_projIcc).continuousOn.congr hg_Iic).union_of_isClosed
        ((L.continuous.comp H.continuous).continuousOn.congr hg_Ici) isClosed_Iic isClosed_Ici
    have hsol_int : ∀ s : ℝ, -τ ≤ s → fdeSolution hτ L ϕ s - ϕ t₀ = ∫ r in 0..s, g r := by
      intro s hs; rcases le_or_gt 0 s with hs0 | hsneg
      · rw [fdeSolution_eq_integral hτ L ϕ hs0, add_sub_cancel_left]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hs0] at hr
        rw [hg_Ici hr.1]
        exact congrArg L (ContinuousMap.ext fun _ ↦ rfl)
      · have hs_mem : s ∈ Icc (-τ) 0 := ⟨hs, hsneg.le⟩
        have h_hint := hint ⟨s, hs_mem⟩
        dsimp only at h_hint
        have hcong : ∫ r in s..0, g r =
            ∫ r in s..0, ψ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r) :=
          intervalIntegral.integral_congr fun r hr ↦ by
            rw [uIcc_of_le hsneg.le] at hr; exact hg_Iic hr.2
        rw [fdeSolution_apply_init hτ L ϕ ⟨s, hs_mem⟩, intervalIntegral.integral_symm,
          hcong, ← h_hint, neg_sub]
    have htend : Tendsto (fun t : ℝ ↦ (1 / t) • (S.realOperator t ϕ - ϕ)) (𝓝[>] 0) (𝓝 ψ) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous (hg_cont.continuousOn (s := Icc (-τ) 1)))
        (ε / 2) (half_pos hε)
      filter_upwards [Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ zero_lt_one)))] with t ⟨ht0, ht_min⟩
      have ht_pos : 0 < t := ht0
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun θ ↦ ?_)
        (half_lt_self hε)
      have hdiff : fdeSolution hτ L ϕ (t + θ.1) - ϕ θ = ∫ r in θ.1..(t + θ.1), g r := by
        have h1 := hsol_int (t + θ.1) (by linarith [ht_pos, θ.2.1])
        have h2 : ϕ θ - ϕ t₀ = ∫ r in 0..θ.1, g r := by
          simpa only [fdeSolution_apply_init] using hsol_int θ.1 θ.2.1
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable (μ := volume) 0 θ.1)
          (hg_cont.intervalIntegrable (μ := volume) θ.1 (t + θ.1))
        rw [← h1, ← h2] at hadd
        rw [show fdeSolution hτ L ϕ (t + θ.1) - ϕ θ =
            (fdeSolution hτ L ϕ (t + θ.1) - ϕ t₀) - (ϕ θ - ϕ t₀) by abel,
          ← hadd, add_sub_cancel_left]
      have hconst : t • ψ θ = ∫ _r in θ.1..(t + θ.1), g θ.1 := by
        rw [intervalIntegral.integral_const, add_sub_cancel_right]
        exact congrArg (t • ·) (by
          simpa only [projIcc_of_mem (neg_nonpos.mpr hτ) θ.2] using (hg_Iic θ.2.2).symm)
      have hval : ((1 / t) • (S.realOperator t ϕ - ϕ) - ψ) θ =
          t⁻¹ • ∫ r in θ.1..(t + θ.1), (g r - g θ.1) := by
        rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
          fdeSemigroup_realOperator_apply hτ L ht_pos.le ϕ θ, hdiff, one_div,
          intervalIntegral.integral_sub (hg_cont.intervalIntegrable _ _) intervalIntegrable_const,
          ← hconst, smul_sub, inv_smul_smul₀ ht_pos.ne']
      rw [hval, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
      have hint_le : ‖∫ r in θ.1..(t + θ.1), (g r - g θ.1)‖ ≤ (ε / 2) * t := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_).trans_eq
          (by rw [add_sub_cancel_right, abs_of_pos ht_pos])
        rw [uIoc_of_le (by linarith [ht_pos])] at hr; rw [← dist_eq_norm]
        exact (hδ_spec r ⟨by linarith [θ.2.1, hr.1],
          by linarith [hr.2, θ.2.2, lt_of_lt_of_le ht_min (min_le_right _ _)]⟩
          θ.1 ⟨θ.2.1, by linarith [θ.2.2]⟩
          (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]
              linarith [hr.2, lt_of_lt_of_le ht_min (min_le_left _ _)])).le
      exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr ht_pos.le)).trans_eq
        (by field_simp [ht_pos.ne'])
    have hdom : ϕ ∈ S.domain := (S.mem_domain_iff_tendsto ϕ).mpr ⟨ψ, htend⟩
    exact (LinearPMap.mem_graph_iff S.generator).mpr
      ⟨⟨ϕ, by rw [S.generator_domain]; exact hdom⟩, rfl, S.generator_eq_of_tendsto hdom htend⟩

private lemma mem_complexify_generator_graph_iff_evalC {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (z w : Complexification C(Icc (-τ) 0, Fin m → ℝ)) :
    (z, w) ∈ (fdeSemigroup hτ L).generator.complexify.graph ↔
      evalC w ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ =
        Complexification.equivPi (Fin m) (L.complexify z) ∧
        ∀ θ : Icc (-τ) 0, evalC z ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ - evalC z θ =
          ∫ r in θ.1..0, evalC w (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r) := by
  rw [LinearPMap.mem_graph_complexify_iff, mem_fdeSemigroup_generator_graph_iff,
    mem_fdeSemigroup_generator_graph_iff]
  have hreI : ∀ (θ : Icc (-τ) 0) (i : Fin m),
      ((∫ r in θ.1..0, evalC w (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r)) i).re =
        (∫ r in θ.1..0, w.re (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r)) i := fun θ i ↦ by
    let pC : (Fin m → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) i).restrictScalars ℝ)
    let pR : (Fin m → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i
    have h1 := pC.intervalIntegral_comp_comm
      (((continuous_evalC w).comp
        (continuous_projIcc (h := neg_nonpos.mpr hτ))).intervalIntegrable (μ := volume) θ.1 0)
    have h2 := pR.intervalIntegral_comp_comm
      ((w.re.continuous.comp
        (continuous_projIcc (h := neg_nonpos.mpr hτ))).intervalIntegrable (μ := volume) θ.1 0)
    exact h1.symm.trans h2
  have himI : ∀ (θ : Icc (-τ) 0) (i : Fin m),
      ((∫ r in θ.1..0, evalC w (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r)) i).im =
        (∫ r in θ.1..0, w.im (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r)) i := fun θ i ↦ by
    let pC : (Fin m → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) i).restrictScalars ℝ)
    let pR : (Fin m → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i
    have h1 := pC.intervalIntegral_comp_comm
      (((continuous_evalC w).comp
        (continuous_projIcc (h := neg_nonpos.mpr hτ))).intervalIntegrable (μ := volume) θ.1 0)
    have h2 := pR.intervalIntegral_comp_comm
      ((w.im.continuous.comp
        (continuous_projIcc (h := neg_nonpos.mpr hτ))).intervalIntegrable (μ := volume) θ.1 0)
    exact h1.symm.trans h2
  have heqPi : ∀ i : Fin m,
      ((Complexification.equivPi (Fin m) (L.complexify z)) i).re = L z.re i ∧
      ((Complexification.equivPi (Fin m) (L.complexify z)) i).im = L z.im i := fun i ↦ by
    simp only [Complexification.equivPi_apply, ContinuousLinearMap.complexify_apply_re,
      ContinuousLinearMap.complexify_apply_im, and_self]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦
      ⟨funext fun i ↦ Complex.ext ((congrFun h1 i).trans (heqPi i).1.symm)
          ((congrFun h3 i).trans (heqPi i).2.symm),
       fun θ ↦ funext fun i ↦ Complex.ext
         ((congrFun (h2 θ) i).trans (hreI θ i).symm)
         ((congrFun (h4 θ) i).trans (himI θ i).symm)⟩,
    fun ⟨h0, hI⟩ ↦
      ⟨⟨funext fun i ↦ (congrArg Complex.re (congrFun h0 i)).trans (heqPi i).1,
        fun θ ↦ funext fun i ↦ (congrArg Complex.re (congrFun (hI θ) i)).trans (hreI θ i)⟩,
       ⟨funext fun i ↦ (congrArg Complex.im (congrFun h0 i)).trans (heqPi i).2,
        fun θ ↦ funext fun i ↦ (congrArg Complex.im (congrFun (hI θ) i)).trans (himI θ i)⟩⟩⟩

private lemma hasDerivAt_cexp_mul_ofReal (c : ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (c * (r : ℂ))) (c * Complex.exp (c * (s : ℂ))) s := by
  have h1 : HasDerivAt (fun z : ℂ ↦ c * z) c (s : ℂ) := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (s : ℂ)).const_mul c
  exact ((Complex.hasDerivAt_exp (c * (s : ℂ))).comp (s : ℂ) h1).comp_ofReal.congr_deriv
    (mul_comm _ _)

private lemma continuous_fdeResolventIntFun {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} (lam : ℂ)
    (y : Complexification C(Icc (-τ) 0, Fin m → ℝ)) :
    Continuous (fun θ : Icc (-τ) 0 ↦ Complex.exp (lam * (θ.1 : ℂ)) •
      ∫ r in θ.1..0, Complex.exp ((-lam) * (r : ℂ)) •
        evalC y (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r)) := by
  have hg : Continuous (fun r : ℝ ↦ Complex.exp ((-lam) * (r : ℂ)) •
      evalC y (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      ((continuous_evalC y).comp continuous_projIcc)
  exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
    ((intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) 0).neg.congr
      fun s ↦ (intervalIntegral.integral_symm 0 s).symm)).comp continuous_subtype_val

private lemma evalC_eq_variation_of_mem_graph {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (lam : ℂ)
    {z w : Complexification C(Icc (-τ) 0, Fin m → ℝ)}
    (hmem : (z, w) ∈ (fdeSemigroup hτ L).generator.complexify.graph) (θ : Icc (-τ) 0) :
    evalC z θ = Complex.exp (lam * (θ.1 : ℂ)) • (evalC z ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ +
      ∫ r in θ.1..0, Complex.exp ((-lam) * (r : ℂ)) •
        evalC (lam • z - w) (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r)) := by
  let t₀ : Icc (-τ) 0 := ⟨0, neg_nonpos.mpr hτ, le_rfl⟩
  let fw : ℝ → Fin m → ℂ := fun r ↦ evalC w (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r)
  have hfw : Continuous fw := (continuous_evalC w).comp continuous_projIcc
  let gz : ℝ → Fin m → ℂ := fun s ↦ evalC z t₀ - ∫ r in s..0, fw r
  have hgz_eq : ∀ (s : ℝ) (hs : s ∈ Icc (-τ) 0), gz s = evalC z ⟨s, hs⟩ := fun s hs ↦ by
    dsimp only [gz, fw]
    rw [← ((mem_complexify_generator_graph_iff_evalC hτ L z w).mp hmem).2 ⟨s, hs⟩, sub_sub_cancel]
  have hh_deriv : ∀ s ∈ uIcc θ.1 0,
      HasDerivAt (fun r : ℝ ↦ Complex.exp ((-lam) * (r : ℂ)) • gz r)
        (-(Complex.exp ((-lam) * (s : ℂ)) •
          evalC (lam • z - w) (projIcc (-τ) 0 (neg_nonpos.mpr hτ) s))) s := fun s hs ↦ by
    rw [uIcc_of_le θ.2.2] at hs
    have hsI : s ∈ Icc (-τ) 0 := ⟨θ.2.1.trans hs.1, hs.2⟩
    have hgz_deriv : HasDerivAt gz (fw s) s := by
      have hsub := (hasDerivAt_const s (evalC z t₀)).fun_sub
        (intervalIntegral.integral_hasDerivAt_left (hfw.intervalIntegrable s 0)
          (hfw.stronglyMeasurableAtFilter volume (𝓝 s)) hfw.continuousAt)
      simpa only [zero_sub, neg_neg] using hsub
    refine ((hasDerivAt_cexp_mul_ofReal (-lam) s).fun_smul hgz_deriv).congr_deriv ?_
    dsimp only [fw]
    rw [hgz_eq s hsI, projIcc_of_mem (neg_nonpos.mpr hτ) hsI]
    change _ = -(Complex.exp _ • (evalC (lam • z) _ - evalC w _))
    rw [evalC_smul]
    ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hh_deriv
    (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      ((continuous_evalC (lam • z - w)).comp continuous_projIcc)).neg.intervalIntegrable θ.1 0)
  rw [intervalIntegral.integral_neg, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
    hgz_eq θ.1 θ.2, show gz 0 = evalC z t₀ by simp only [gz, intervalIntegral.integral_same,
      sub_zero]] at hftc
  have hsolve : Complex.exp ((-lam) * (θ.1 : ℂ)) • evalC z θ = evalC z t₀ +
      ∫ r in θ.1..0, Complex.exp ((-lam) * (r : ℂ)) •
        evalC (lam • z - w) (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r) := by
    have h1 := congrArg (fun u ↦ evalC z t₀ - u) hftc
    simpa only [sub_neg_eq_add, sub_sub_cancel] using h1.symm
  have hmul := congrArg (Complex.exp (lam * (θ.1 : ℂ)) • ·) hsolve
  rwa [smul_smul, ← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul, Complex.exp_zero,
    one_smul] at hmul

/-- Volterra integral operator $I(\lambda) y(\theta) = e^{\lambda \theta} \int_\theta^0
e^{-\lambda r} y(r)\,dr$ entering the explicit FDE resolvent. -/
def fdeResolventInt {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} (lam : ℂ) :
    Complexification C(Icc (-τ) 0, Fin m → ℝ) →L[ℂ] Complexification C(Icc (-τ) 0, Fin m → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦
        let f : Icc (-τ) 0 → Fin m → ℂ := fun θ ↦ Complex.exp (lam * (θ.1 : ℂ)) •
          ∫ r in θ.1..0, Complex.exp ((-lam) * (r : ℂ)) •
            evalC y (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r)
        ⟨⟨fun θ i ↦ (f θ i).re, continuous_pi fun i ↦ Complex.continuous_re.comp
            ((continuous_apply i).comp (continuous_fdeResolventIntFun hτ lam y))⟩,
          ⟨fun θ i ↦ (f θ i).im, continuous_pi fun i ↦ Complex.continuous_im.comp
            ((continuous_apply i).comp (continuous_fdeResolventIntFun hτ lam y))⟩⟩
      map_add' := fun y₁ y₂ ↦ evalC_injective fun θ ↦ by
        have hc : ∀ y : Complexification C(Icc (-τ) 0, Fin m → ℝ),
            IntervalIntegrable (fun r ↦ Complex.exp ((-lam) * (r : ℂ)) •
              evalC y (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r)) volume θ.1 0 := fun y ↦
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
            ((continuous_evalC y).comp continuous_projIcc)).intervalIntegrable _ _
        change evalC _ θ = evalC _ θ + evalC _ θ; rw [evalC_mk, evalC_mk, evalC_mk]
        simp_rw [show ∀ r, evalC (y₁ + y₂) (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r) =
          evalC y₁ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r) +
            evalC y₂ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r) from fun _ ↦ rfl, smul_add]
        rw [intervalIntegral.integral_add (hc y₁) (hc y₂), smul_add]
      map_smul' := fun c y ↦ evalC_injective fun θ ↦ by
        rw [RingHom.id_apply, evalC_smul, evalC_mk, evalC_mk]
        simp_rw [evalC_smul c y _, smul_comm _ c]
        rw [intervalIntegral.integral_smul, smul_comm] }
    (2 * τ * Real.exp (2 * τ * ‖lam‖))
    (fun y ↦ norm_le_of_norm_evalC_le (by positivity) fun θ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [evalC_mk, norm_smul]
      have hint : ‖∫ r in θ.1..0, Complex.exp ((-lam) * (r : ℂ)) •
          evalC y (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r)‖ ≤
          (Real.exp (τ * ‖lam‖) * (2 * ‖y‖)) * τ := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := Real.exp (τ * ‖lam‖) * (2 * ‖y‖)) fun r hr ↦ ?_).trans ?_
        · rw [uIoc_of_le θ.2.2] at hr
          rw [norm_smul]
          have hexp : ‖Complex.exp ((-lam) * (r : ℂ))‖ ≤ Real.exp (τ * ‖lam‖) := by
            simpa only [norm_neg] using
              norm_cexp_mul_le hτ (-lam) ⟨θ.2.1.trans hr.1.le, hr.2⟩
          exact mul_le_mul hexp (norm_evalC_le y _) (norm_nonneg _) (Real.exp_nonneg _)
        · rw [zero_sub, abs_neg, abs_of_nonpos θ.2.2]
          exact mul_le_mul_of_nonneg_left (by linarith [θ.2.1]) (by positivity)
      calc ‖Complex.exp (lam * (θ.1 : ℂ))‖ * ‖∫ r in θ.1..0, _‖
          ≤ Real.exp (τ * ‖lam‖) * ((Real.exp (τ * ‖lam‖) * (2 * ‖y‖)) * τ) :=
            mul_le_mul (norm_cexp_mul_le hτ lam θ.2) hint (norm_nonneg _) (Real.exp_nonneg _)
        _ = (2 * τ * Real.exp (2 * τ * ‖lam‖)) * ‖y‖ := by
            rw [show 2 * τ * ‖lam‖ = τ * ‖lam‖ + τ * ‖lam‖ by ring, Real.exp_add]; ring)

private lemma evalC_fdeResolventInt {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} (lam : ℂ)
    (y : Complexification C(Icc (-τ) 0, Fin m → ℝ)) (θ : Icc (-τ) 0) :
    evalC (fdeResolventInt hτ lam y) θ = Complex.exp (lam * (θ.1 : ℂ)) •
      ∫ r in θ.1..0, Complex.exp ((-lam) * (r : ℂ)) •
        evalC y (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r) := evalC_mk _ _ _ θ

/-- Explicit candidate resolvent $R(\lambda, A_{\mathbb{C}})$ of the complexified FDE generator
constructed via variation of constants and $\Delta(\lambda)^{-1}$. -/
def fdeResolvent {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (lam : ℂ) :
    Complexification C(Icc (-τ) 0, Fin m → ℝ) →L[ℂ] Complexification C(Icc (-τ) 0, Fin m → ℝ) :=
  let e0 : Complexification C(Icc (-τ) 0, Fin m → ℝ) →L[ℂ] (Fin m → ℂ) :=
    (Complexification.equivPi (Fin m)).toContinuousLinearMap.comp
      (ContinuousLinearMap.complexify (LinearMap.mkContinuous
        { toFun := (· ⟨0, neg_nonpos.mpr hτ, le_rfl⟩), map_add' := fun _ _ ↦ rfl,
          map_smul' := fun _ _ ↦ rfl }
        1 fun ϕ ↦ by rw [one_mul]; exact ϕ.norm_coe_le_norm _))
  let Iop := fdeResolventInt hτ lam
  let invL : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (fdeCharMatrix hτ L lam)⁻¹)
  (expHistoryCLM hτ m lam).comp (invL.comp
    (e0 + (Complexification.equivPi (Fin m)).toContinuousLinearMap.comp (L.complexify.comp Iop))) +
    Iop

private lemma fdeResolvent_apply_eq {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (lam : ℂ)
    (y : Complexification C(Icc (-τ) 0, Fin m → ℝ)) :
    fdeResolvent hτ L lam y =
      expHistory τ m lam ((fdeCharMatrix hτ L lam)⁻¹ *ᵥ
        (evalC y ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ +
          Complexification.equivPi (Fin m) (L.complexify (fdeResolventInt hτ lam y)))) +
        fdeResolventInt hτ lam y := by
  dsimp only [fdeResolvent]
  simp only [add_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply]
  congr 1
  change expHistory τ m lam _ = expHistory τ m lam _
  congr 2
  ext i
  apply Complex.ext <;>
    simp [evalC, Complexification.equivPi_apply, ContinuousLinearMap.complexify_apply_re,
      ContinuousLinearMap.complexify_apply_im]

/-- Whenever $\det \Delta(\lambda) \neq 0$, `fdeResolvent hτ L lam` is the two-sided bounded
resolvent of `(fdeSemigroup hτ L).generator.complexify` at `lam`. -/
theorem isResolventAt_fdeResolvent {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) {lam : ℂ}
    (hdet : (fdeCharMatrix hτ L lam).det ≠ 0) :
    LinearPMap.IsResolventAt (fdeSemigroup hτ L).generator.complexify lam
      (fdeResolvent hτ L lam) := by
  let t₀ : Icc (-τ) 0 := ⟨0, neg_nonpos.mpr hτ, le_rfl⟩
  have hunit : IsUnit (fdeCharMatrix hτ L lam).det := isUnit_iff_ne_zero.mpr hdet
  rw [LinearPMap.isResolventAt_iff_forall_mem_graph]
  constructor
  · intro y
    let v : Fin m → ℂ := (fdeCharMatrix hτ L lam)⁻¹ *ᵥ
      (evalC y t₀ + Complexification.equivPi (Fin m) (L.complexify (fdeResolventInt hτ lam y)))
    have hRy : fdeResolvent hτ L lam y = expHistory τ m lam v + fdeResolventInt hτ lam y :=
      fdeResolvent_apply_eq hτ L lam y
    let g : ℝ → Fin m → ℂ := fun r ↦
      Complex.exp ((-lam) * (r : ℂ)) • evalC y (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r)
    have hg : Continuous g :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
        ((continuous_evalC y).comp continuous_projIcc)
    have hRy_eval : ∀ θ : Icc (-τ) 0, evalC (fdeResolvent hτ L lam y) θ =
        Complex.exp (lam * (θ.1 : ℂ)) • (v + ∫ r in θ.1..0, g r) := fun θ ↦ by
      rw [hRy]; change evalC _ θ + evalC _ θ = _
      rw [evalC_expHistory, evalC_fdeResolventInt, smul_add]
    have hRy0 : evalC (fdeResolvent hτ L lam y) t₀ = v := by
      rw [hRy_eval t₀]; simp only [t₀, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        intervalIntegral.integral_same, add_zero, one_smul]
    rw [mem_complexify_generator_graph_iff_evalC hτ]
    constructor
    · change evalC (lam • _) t₀ - evalC y t₀ = _
      rw [evalC_smul, hRy0, hRy, map_add, map_add]
      have hΔv : lam • v - Complexification.equivPi (Fin m)
          (L.complexify (expHistory τ m lam v)) = evalC y t₀ +
          Complexification.equivPi (Fin m) (L.complexify (fdeResolventInt hτ lam y)) := by
        rw [← fdeCharMatrix_mulVec hτ]; dsimp only [v]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
      rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add.mp hΔv]; abel
    · intro θ
      let F : ℝ → Fin m → ℂ := fun s ↦ Complex.exp (lam * (s : ℂ)) • (v + ∫ r in s..0, g r)
      have hF_deriv : ∀ s : ℝ, HasDerivAt F
          (lam • F s - evalC y (projIcc (-τ) 0 (neg_nonpos.mpr hτ) s)) s := fun s ↦ by
        refine ((hasDerivAt_cexp_mul_ofReal lam s).fun_smul ((hasDerivAt_const s v).fun_add
          (intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable s 0)
            (hg.stronglyMeasurableAtFilter volume (𝓝 s)) hg.continuousAt))).congr_deriv ?_
        have hexp1 : Complex.exp (lam * (s : ℂ)) * Complex.exp ((-lam) * (s : ℂ)) = 1 := by
          rw [← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul, Complex.exp_zero]
        dsimp only [F, g]
        rw [zero_add, smul_neg, smul_smul, hexp1, one_smul, ← smul_smul, add_comm, ← sub_eq_add_neg]
      have hF_cont : Continuous (fun s ↦ lam • F s -
          evalC y (projIcc (-τ) 0 (neg_nonpos.mpr hτ) s)) :=
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
          (continuous_const.add ((intervalIntegral.continuous_primitive
            (fun a b ↦ hg.intervalIntegrable a b) 0).neg.congr
            fun s ↦ (intervalIntegral.integral_symm 0 s).symm))).const_smul lam).sub
          ((continuous_evalC y).comp continuous_projIcc)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
        (hF_cont.intervalIntegrable θ.1 0)
      rw [show F 0 = evalC (fdeResolvent hτ L lam y) t₀ from (hRy_eval t₀).symm,
        show F θ.1 = evalC (fdeResolvent hτ L lam y) θ from (hRy_eval θ).symm] at hftc
      rw [← hftc]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le θ.2.2] at hr
      have hrI : r ∈ Icc (-τ) 0 := ⟨θ.2.1.trans hr.1, hr.2⟩
      change _ = evalC (lam • _) _ - evalC y _
      rw [evalC_smul, projIcc_of_mem (neg_nonpos.mpr hτ) hrI, hRy_eval ⟨r, hrI⟩]
  · rintro ⟨z, w⟩ hmem; dsimp only; set y := lam • z - w
    have hz_eq : z = expHistory τ m lam (evalC z t₀) + fdeResolventInt hτ lam y :=
      evalC_injective fun θ ↦ by
        change _ = evalC _ θ + evalC _ θ
        rw [evalC_expHistory, evalC_fdeResolventInt, ← smul_add]
        exact evalC_eq_variation_of_mem_graph hτ L lam hmem θ
    have hΔz0 : fdeCharMatrix hτ L lam *ᵥ evalC z t₀ = evalC y t₀ +
        Complexification.equivPi (Fin m) (L.complexify (fdeResolventInt hτ lam y)) := by
      have hLz : Complexification.equivPi (Fin m) (L.complexify z) =
          Complexification.equivPi (Fin m) (L.complexify (expHistory τ m lam (evalC z t₀))) +
            Complexification.equivPi (Fin m) (L.complexify (fdeResolventInt hτ lam y)) := by
        rw [← map_add, ← map_add, ← hz_eq]
      rw [fdeCharMatrix_mulVec, show evalC y t₀ = lam • evalC z t₀ - evalC w t₀ by
        dsimp only [y]; change evalC (lam • z) t₀ - evalC w t₀ = _; rw [evalC_smul],
        ((mem_complexify_generator_graph_iff_evalC hτ L z w).mp hmem).1, hLz]
      abel
    have hz0 : evalC z t₀ = (fdeCharMatrix hτ L lam)⁻¹ *ᵥ (evalC y t₀ +
        Complexification.equivPi (Fin m) (L.complexify (fdeResolventInt hτ lam y))) := by
      rw [← hΔz0, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    rw [fdeResolvent_apply_eq, ← hz0, ← hz_eq]

/-- The spectrum of the complexified FDE generator coincides exactly with the roots of the
characteristic determinant $\det \Delta(\lambda) = 0$. -/
theorem mem_spectrum_complexify_generator_iff {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (lam : ℂ) :
    lam ∈ LinearPMap.spectrum (fdeSemigroup hτ L).generator.complexify ↔
      IsFdeEigenvalue hτ L lam := by
  refine ⟨fun hspec ↦ by_contra fun hdet ↦ ?_, fun heig ↦ ?_⟩
  · rw [LinearPMap.mem_spectrum_iff] at hspec
    exact hspec (isResolventAt_fdeResolvent hτ L hdet).mem_resolventSet
  obtain ⟨v, hv0, hΔv⟩ := (isFdeEigenvalue_iff_exists_mulVec_eq_zero hτ L lam).mp heig
  let t₀ : Icc (-τ) 0 := ⟨0, neg_nonpos.mpr hτ, le_rfl⟩; let w := expHistory τ m lam v
  have hw0 : w ≠ 0 := fun h0 ↦ hv0 <| by
    have h0' := congrArg (fun u ↦ evalC u t₀) h0
    have hev0 : evalC (0 : Complexification C(Icc (-τ) 0, Fin m → ℝ)) t₀ = 0 :=
      funext fun _ ↦ Complex.ext rfl rfl
    rw [hev0] at h0'
    simpa only [w, evalC_expHistory, t₀, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_smul] using h0'
  have hgraph : (w, lam • w) ∈ (fdeSemigroup hτ L).generator.complexify.graph := by
    rw [mem_complexify_generator_graph_iff_evalC]
    refine ⟨?_, fun θ ↦ ?_⟩
    · rw [evalC_smul, evalC_expHistory]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
      exact sub_eq_zero.mp (fdeCharMatrix_mulVec hτ L lam v ▸ hΔv)
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) • v)
        (f' := fun s : ℝ ↦ (lam * Complex.exp (lam * (s : ℂ))) • v)
        (fun s _ ↦ (hasDerivAt_cexp_mul_ofReal lam s).smul_const v)
        (((continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).smul
            continuous_const).intervalIntegrable θ.1 0)
      rw [evalC_expHistory, evalC_expHistory, ← hftc]
      refine (intervalIntegral.integral_congr fun r hr ↦ ?_).symm
      rw [uIcc_of_le θ.2.2] at hr
      rw [evalC_smul, evalC_expHistory,
        projIcc_of_mem (neg_nonpos.mpr hτ) ⟨θ.2.1.trans hr.1, hr.2⟩, smul_smul]
  rw [LinearPMap.mem_spectrum_iff]; intro hres
  have hleft := (LinearPMap.isResolventAt_iff_forall_mem_graph.mp
    (LinearPMap.isResolventAt_resolvent hres)).2 (w, lam • w) hgraph
  dsimp only at hleft; rw [sub_self, map_zero] at hleft; exact hw0 hleft.symm

/-! ### Section 3: Analyticity, growth order, Hadamard nonemptiness, and spectral mapping -/

private lemma differentiable_expHistory {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} (v : Fin m → ℂ) :
    Differentiable ℂ (fun lam : ℂ ↦ expHistory τ m lam v) := by
  intro lam₀
  let dE : Complexification C(Icc (-τ) 0, Fin m → ℝ) :=
    ⟨⟨fun θ i ↦ ((θ.1 : ℂ) * Complex.exp (lam₀ * (θ.1 : ℂ)) * v i).re,
        continuous_pi fun _ ↦ Complex.continuous_re.comp (((Complex.continuous_ofReal.comp
          continuous_subtype_val).mul (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_subtype_val)))).mul continuous_const)⟩,
      ⟨fun θ i ↦ ((θ.1 : ℂ) * Complex.exp (lam₀ * (θ.1 : ℂ)) * v i).im,
        continuous_pi fun _ ↦ Complex.continuous_im.comp (((Complex.continuous_ofReal.comp
          continuous_subtype_val).mul (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_subtype_val)))).mul continuous_const)⟩⟩
  refine HasDerivAt.differentiableAt (f' := dE) ?_
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  set C : ℝ := Real.exp (τ * ‖lam₀‖) * τ ^ 2 * ‖v‖
  refine (IsBigO.of_bound C ?_).trans_isLittleO (isLittleO_pow_id (by norm_num : (1 : ℕ) < 2))
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr (by linarith : (0 : ℝ) < τ + 1))]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh; rw [norm_pow]
  refine norm_le_of_norm_evalC_le (by positivity) fun θ ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  have hθ_abs : |θ.1| ≤ τ := abs_le.mpr ⟨θ.2.1, θ.2.2.trans hτ⟩
  have hz_le : ‖h * (θ.1 : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hh.le (hθ_abs.trans (by linarith)) (abs_nonneg _) (by positivity)).trans_eq
      (inv_mul_cancel₀ (by linarith))
  have heval : evalC (expHistory τ m (lam₀ + h) v - expHistory τ m lam₀ v - h • dE) θ i =
      (Complex.exp (lam₀ * (θ.1 : ℂ) + h * (θ.1 : ℂ)) - Complex.exp (lam₀ * (θ.1 : ℂ)) -
        (h * (θ.1 : ℂ)) • Complex.exp (lam₀ * (θ.1 : ℂ))) * v i := by
    change (evalC (expHistory τ m (lam₀ + h) v) θ - evalC (expHistory τ m lam₀ v) θ -
        evalC (h • dE) θ) i = _
    rw [evalC_smul, evalC_expHistory, evalC_expHistory, evalC_mk]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_mul]; ring
  rw [heval, norm_mul]
  have hhz : ‖h * (θ.1 : ℂ)‖ ^ 2 ≤ τ ^ 2 * ‖h‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [abs_nonneg θ.1]) hθ_abs) (sq_nonneg _)
  calc _ ≤ (‖Complex.exp (lam₀ * (θ.1 : ℂ))‖ * ‖h * (θ.1 : ℂ)‖ ^ 2) * ‖v‖ :=
        mul_le_mul (Complex.exp_bound_sq _ _ hz_le) (norm_le_pi_norm v i)
          (norm_nonneg _) (by positivity)
    _ ≤ (Real.exp (τ * ‖lam₀‖) * (τ ^ 2 * ‖h‖ ^ 2)) * ‖v‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul (norm_cexp_mul_le hτ lam₀ θ.2) hhz (sq_nonneg _) (Real.exp_nonneg _))
        (norm_nonneg _)
    _ = C * ‖h‖ ^ 2 := by dsimp only [C]; ring

/-- The characteristic determinant $\lambda \mapsto \det \Delta(\lambda)$ is entire on
$\mathbb{C}$. -/
theorem differentiable_det_fdeCharMatrix {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    Differentiable ℂ (fun lam : ℂ ↦ (fdeCharMatrix hτ L lam).det) := by
  have hentry : ∀ i j : Fin m, Differentiable ℂ (fun lam : ℂ ↦ fdeCharMatrix hτ L lam i j) := by
    intro i j
    let ev : Complexification C(Icc (-τ) 0, Fin m → ℝ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) i).comp
        ((Complexification.equivPi (Fin m)).toContinuousLinearMap.comp L.complexify)
    have h1 : Differentiable ℂ (fun lam : ℂ ↦ (lam • (1 : Matrix (Fin m) (Fin m) ℂ)) i j) := by
      by_cases hij : i = j
      · subst hij
        simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using
          (show Differentiable ℂ (fun lam : ℂ ↦ lam) from differentiable_id)
      · simpa only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero] using
          (differentiable_const (0 : ℂ))
    exact h1.sub (ev.differentiable.comp (differentiable_expHistory hτ (Pi.single j 1)))
  simp_rw [Matrix.det_apply']
  exact Differentiable.fun_sum fun σ _ ↦
    (Differentiable.fun_finsetProd fun i _ ↦ hentry (σ i) i).const_mul _

/-- The characteristic determinant $\lambda \mapsto \det \Delta(\lambda)$ has growth order at
most $1$. -/
theorem orderLE_det_fdeCharMatrix {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    OrderLE (fun lam : ℂ ↦ (fdeCharMatrix hτ L lam).det) 1 := by
  have hentry : ∀ i j : Fin m, OrderLE (fun lam : ℂ ↦ fdeCharMatrix hτ L lam i j) 1 := by
    intro i j
    rw [TauCeti.orderLE_def]
    intro A' hA'
    refine (IsBigO.of_bound (1 + 2 * ‖L‖) (Eventually.of_forall fun lam ↦ ?_)).trans
      (TauCeti.isBigO_exp_mul_norm_rpow (τ + 1) hA')
    have hdiag : ‖(lam • (1 : Matrix (Fin m) (Fin m) ℂ)) i j‖ ≤ ‖lam‖ := by
      by_cases hij : i = j
      · subst hij; rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, norm_zero]; exact norm_nonneg _
    have hLterm : ‖(Complexification.equivPi (Fin m)
        (L.complexify (expHistory τ m lam (Pi.single j 1)))) i‖ ≤
        2 * ‖L‖ * Real.exp (τ * ‖lam‖) := by
      calc ‖(Complexification.equivPi (Fin m)
              (L.complexify (expHistory τ m lam (Pi.single j 1)))) i‖
          ≤ ‖Complexification.equivPi (Fin m)
              (L.complexify (expHistory τ m lam (Pi.single j 1)))‖ := norm_le_pi_norm _ i
        _ ≤ 2 * ‖L.complexify (expHistory τ m lam (Pi.single j 1))‖ := norm_equivPi_le _
        _ ≤ 2 * (‖L.complexify‖ * ‖expHistory τ m lam (Pi.single j 1)‖) :=
            mul_le_mul_of_nonneg_left (L.complexify.le_opNorm _) zero_le_two
        _ = 2 * (‖L‖ * ‖expHistory τ m lam (Pi.single j 1)‖) := by
            rw [ContinuousLinearMap.norm_complexify]
        _ ≤ 2 * (‖L‖ * (Real.exp (τ * ‖lam‖) * ‖(Pi.single j (1 : ℂ) : Fin m → ℂ)‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_expHistory_le_exp_mul hτ lam _) (norm_nonneg L))
              zero_le_two
        _ ≤ 2 * (‖L‖ * (Real.exp (τ * ‖lam‖) * 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_pi_single_one_le j) (Real.exp_nonneg _))
              (norm_nonneg L)) zero_le_two
        _ = 2 * ‖L‖ * Real.exp (τ * ‖lam‖) := by ring
    have hexp_diag : ‖lam‖ ≤ Real.exp ((τ + 1) * ‖lam‖) :=
      (by linarith [Real.add_one_le_exp ‖lam‖] : ‖lam‖ ≤ Real.exp ‖lam‖).trans
        (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg lam]))
    have hexp_L : Real.exp (τ * ‖lam‖) ≤ Real.exp ((τ + 1) * ‖lam‖) :=
      Real.exp_le_exp.mpr (by nlinarith [norm_nonneg lam])
    rw [Real.norm_eq_abs, Real.abs_exp, Real.rpow_one]
    calc ‖fdeCharMatrix hτ L lam i j‖
        ≤ ‖(lam • (1 : Matrix (Fin m) (Fin m) ℂ)) i j‖ +
            ‖(Complexification.equivPi (Fin m)
              (L.complexify (expHistory τ m lam (Pi.single j 1)))) i‖ := norm_sub_le _ _
      _ ≤ ‖lam‖ + 2 * ‖L‖ * Real.exp (τ * ‖lam‖) := add_le_add hdiag hLterm
      _ ≤ Real.exp ((τ + 1) * ‖lam‖) + 2 * ‖L‖ * Real.exp ((τ + 1) * ‖lam‖) :=
          add_le_add hexp_diag (mul_le_mul_of_nonneg_left hexp_L (by positivity))
      _ = (1 + 2 * ‖L‖) * Real.exp ((τ + 1) * ‖lam‖) := by ring
  simp_rw [Matrix.det_apply']
  exact OrderLE.sum fun σ _ ↦ (OrderLE.prod fun i _ ↦ hentry (σ i) i).const_mul _

private lemma tendsto_det_fdeCharMatrix_div_pow_atTop {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    Tendsto (fun r : ℝ ↦ (fdeCharMatrix hτ L (r : ℂ)).det / (r : ℂ) ^ m) atTop (𝓝 (1 : ℂ)) := by
  have hmat : Tendsto (fun r : ℝ ↦ (r : ℂ)⁻¹ • fdeCharMatrix hτ L (r : ℂ)) atTop
      (𝓝 (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hrem : Tendsto (fun r : ℝ ↦ (r : ℂ)⁻¹ * (Complexification.equivPi (Fin m)
        (L.complexify (expHistory τ m (r : ℂ) (Pi.single j 1)))) i) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (2 * ‖L‖))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      have hexp1 : ‖expHistory τ m (r : ℂ) (Pi.single j 1)‖ ≤ 1 := by
        simpa only [neg_zero, max_self, zero_mul, Real.exp_zero, one_mul] using
          (norm_expHistory_le_of_re_ge (R₀ := 0) hτ (by simpa only [Complex.ofReal_re] using hr.le)
            (Pi.single j 1)).trans (mul_le_mul_of_nonneg_left (norm_pi_single_one_le j)
            (Real.exp_nonneg _))
      have hLle : ‖(Complexification.equivPi (Fin m)
          (L.complexify (expHistory τ m (r : ℂ) (Pi.single j 1)))) i‖ ≤ 2 * ‖L‖ := by
        calc ‖(Complexification.equivPi (Fin m)
                (L.complexify (expHistory τ m (r : ℂ) (Pi.single j 1)))) i‖
            ≤ ‖Complexification.equivPi (Fin m)
                (L.complexify (expHistory τ m (r : ℂ) (Pi.single j 1)))‖ := norm_le_pi_norm _ i
          _ ≤ 2 * ‖L.complexify (expHistory τ m (r : ℂ) (Pi.single j 1))‖ := norm_equivPi_le _
          _ ≤ 2 * (‖L.complexify‖ * ‖expHistory τ m (r : ℂ) (Pi.single j 1)‖) :=
              mul_le_mul_of_nonneg_left (L.complexify.le_opNorm _) zero_le_two
          _ = 2 * (‖L‖ * ‖expHistory τ m (r : ℂ) (Pi.single j 1)‖) := by
              rw [ContinuousLinearMap.norm_complexify]
          _ ≤ 2 * (‖L‖ * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp1 (norm_nonneg L))
                zero_le_two
          _ = 2 * ‖L‖ := by ring
      exact (mul_le_mul_of_nonneg_left hLle (inv_nonneg.mpr hr.le)).trans_eq (mul_comm _ _)
    refine (by simpa only [sub_zero] using tendsto_const_nhds.sub hrem :
      Tendsto (fun r : ℝ ↦ (1 : Matrix (Fin m) (Fin m) ℂ) i j - _) atTop (𝓝 _)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [fdeCharMatrix_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
      smul_eq_mul, mul_sub]
    congr 1; rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
  have hdet_lim : Tendsto (fun r : ℝ ↦ ((r : ℂ)⁻¹ • fdeCharMatrix hτ L (r : ℂ)).det)
      atTop (𝓝 (1 : ℂ)) := by
    simpa only [Function.comp_def, id_eq, Matrix.det_one] using
      ((continuous_id.matrix_det).tendsto 1).comp hmat
  refine hdet_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
  rw [Matrix.det_smul, Fintype.card_fin, inv_pow, div_eq_inv_mul]

/-- **Existence of characteristic eigenvalues** ($m \ge 1$): by Hadamard's factorization of
order-1 entire functions, $\det \Delta(\lambda) = 0$ has at least one root in $\mathbb{C}$. -/
theorem exists_isFdeEigenvalue {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} [NeZero m]
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    ∃ lam : ℂ, IsFdeEigenvalue hτ L lam := by
  by_contra hno; push Not at hno
  obtain ⟨P, hP_deg, hP_eq⟩ := Complex.exists_eq_cexp_polynomial_of_orderLE_ne_zero zero_le_one
    (differentiable_det_fdeCharMatrix hτ L) (orderLE_det_fdeCharMatrix hτ L) hno
  rw [Nat.floor_one] at hP_deg
  set a : ℂ := P.coeff 0; set b : ℂ := P.coeff 1
  have hlim_norm : Tendsto (fun r : ℝ ↦ ‖(fdeCharMatrix hτ L (r : ℂ)).det‖ / r ^ m)
      atTop (𝓝 (1 : ℝ)) := by
    refine (by simpa only [norm_one] using (tendsto_det_fdeCharMatrix_div_pow_atTop hτ L).norm :
        Tendsto (fun r : ℝ ↦ ‖(fdeCharMatrix hτ L (r : ℂ)).det / (r : ℂ) ^ m‖)
          atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hnorm_det : ∀ r : ℝ,
      ‖(fdeCharMatrix hτ L (r : ℂ)).det‖ = Real.exp a.re * Real.exp (b.re * r) := fun r ↦ by
    rw [hP_eq (r : ℂ), Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg) (r : ℂ),
      Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one, Complex.norm_exp,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Real.exp_add]
  rcases le_or_gt b.re 0 with hb | hb
  · have hzero : Tendsto (fun r : ℝ ↦ ‖(fdeCharMatrix hτ L (r : ℂ)).det‖ / r ^ m)
        atTop (𝓝 (0 : ℝ)) := by
      refine squeeze_zero' ?_ ?_
        ((tendsto_const_nhds (x := Real.exp a.re)).div_atTop (tendsto_pow_atTop (NeZero.ne m)))
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        exact div_nonneg (norm_nonneg _) (pow_nonneg hr.le m)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        rw [hnorm_det]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Real.exp_nonneg _)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hb hr.le)))
          (pow_nonneg hr.le m)
    exact one_ne_zero (tendsto_nhds_unique hlim_norm hzero)
  · have htop : Tendsto (fun r : ℝ ↦ ‖(fdeCharMatrix hτ L (r : ℂ)).det‖ / r ^ m) atTop atTop := by
      refine (((Real.tendsto_exp_div_pow_atTop m).comp
        (tendsto_id.const_mul_atTop hb)).const_mul_atTop (by positivity :
          0 < Real.exp a.re * b.re ^ m)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      simp only [Function.comp_apply, id_eq, hnorm_det, mul_pow]
      have : b.re ≠ 0 := hb.ne'; have : r ≠ 0 := hr.ne'; field_simp
    obtain ⟨r, hr1, hr2⟩ := ((hlim_norm.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
      (htop.eventually (eventually_gt_atTop (2 : ℝ)))).exists
    linarith

private lemma norm_le_of_isFdeEigenvalue_of_re_ge {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) {lam : ℂ} {R₀ : ℝ}
    (hlam : IsFdeEigenvalue hτ L lam) (hre : R₀ ≤ lam.re) :
    ‖lam‖ ≤ 2 * ‖L‖ * Real.exp (max (-R₀) 0 * τ) := by
  obtain ⟨v, hv0, hΔv⟩ := (isFdeEigenvalue_iff_exists_mulVec_eq_zero hτ L lam).mp hlam
  rw [fdeCharMatrix_mulVec, sub_eq_zero] at hΔv
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hv0)
  calc ‖lam‖ * ‖v‖ = ‖Complexification.equivPi (Fin m) (L.complexify (expHistory τ m lam v))‖ :=
        by rw [← norm_smul, hΔv]
    _ ≤ 2 * ‖L.complexify (expHistory τ m lam v)‖ := norm_equivPi_le _
    _ ≤ 2 * (‖L.complexify‖ * ‖expHistory τ m lam v‖) :=
        mul_le_mul_of_nonneg_left (L.complexify.le_opNorm _) zero_le_two
    _ = 2 * (‖L‖ * ‖expHistory τ m lam v‖) := by rw [ContinuousLinearMap.norm_complexify]
    _ ≤ 2 * (‖L‖ * (Real.exp (max (-R₀) 0 * τ) * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (norm_expHistory_le_of_re_ge hτ hre v) (norm_nonneg L)) zero_le_two
    _ = (2 * ‖L‖ * Real.exp (max (-R₀) 0 * τ)) * ‖v‖ := by ring

/-- Real parts of characteristic eigenvalues of the linear autonomous FDE $u'(t) = L(u_t)$. -/
@[expose] def fdeEigenvalueReSet {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) : Set ℝ :=
  Complex.re '' {lam : ℂ | IsFdeEigenvalue hτ L lam}

theorem fdeEigenvalueReSet_def {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    fdeEigenvalueReSet hτ L = Complex.re '' {lam : ℂ | IsFdeEigenvalue hτ L lam} := rfl

@[simp, grind =] theorem mem_fdeEigenvalueReSet_iff {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} {r : ℝ} :
    r ∈ fdeEigenvalueReSet hτ L ↔ ∃ lam : ℂ, IsFdeEigenvalue hτ L lam ∧ lam.re = r := Iff.rfl

/-- Stability modulus $s(L) = \sup\{\mathrm{Re}(\lambda) : \det \Delta(\lambda) = 0\}$ of
$u'(t) = L(u_t)$. -/
@[expose] def fdeStabilityModulus {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) : ℝ := sSup (fdeEigenvalueReSet hτ L)

theorem fdeStabilityModulus_def {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    fdeStabilityModulus hτ L = sSup (fdeEigenvalueReSet hτ L) := rfl

theorem bddAbove_fdeEigenvalueReSet {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    BddAbove (fdeEigenvalueReSet hτ L) := by
  refine ⟨2 * ‖L‖, ?_⟩; rintro _ ⟨lam, hlam, rfl⟩
  rcases le_or_gt 0 lam.re with hge | hlt
  · have h := norm_le_of_isFdeEigenvalue_of_re_ge hτ L hlam hge
    simp only [neg_zero, max_self, zero_mul, Real.exp_zero, mul_one] at h
    exact (Complex.re_le_norm lam).trans h
  · exact hlt.le.trans (by positivity)

/-- Every right half-plane $\mathrm{Re}(\lambda) \ge R_0$ contains only finitely many
characteristic eigenvalues. -/
theorem finite_isFdeEigenvalue_re_ge {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (R₀ : ℝ) :
    {lam : ℂ | IsFdeEigenvalue hτ L lam ∧ R₀ ≤ lam.re}.Finite := by
  let f : ℂ → ℂ := fun lam ↦ (fdeCharMatrix hτ L lam).det
  have hana : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦
    (differentiable_det_fdeCharMatrix hτ L).analyticAt z
  have hcod : ∀ᶠ z in codiscreteWithin (Set.univ : Set ℂ), f z ≠ 0 :=
    (hana.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
      fun h0 ↦ one_ne_zero <|
        tendsto_nhds_unique (tendsto_det_fdeCharMatrix_div_pow_atTop hτ L)
          (tendsto_const_nhds.congr fun r ↦ by
            rw [show (fdeCharMatrix hτ L (r : ℂ)).det = 0 from h0 (mem_univ (r : ℂ)), zero_div])
  refine ((isCompact_closedBall (0 : ℂ)
      (2 * ‖L‖ * Real.exp (max (-R₀) 0 * τ))).finite_sdiff_of_mem_codiscreteWithin
    (Filter.codiscreteWithin_mono (subset_univ _) hcod)).subset fun lam ⟨hlam, hre⟩ ↦
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]
          exact norm_le_of_isFdeEigenvalue_of_re_ge hτ L hlam hre, fun h ↦ h hlam⟩

/-- For $m \ge 1$, the stability modulus $s(L)$ is attained as the maximum real part of the
characteristic eigenvalues. -/
theorem isGreatest_fdeStabilityModulus {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} [NeZero m]
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    IsGreatest (fdeEigenvalueReSet hτ L) (fdeStabilityModulus hτ L) := by
  obtain ⟨lam₀, hlam₀⟩ := exists_isFdeEigenvalue hτ L
  let T : Set ℝ := Complex.re '' {lam : ℂ | IsFdeEigenvalue hτ L lam ∧ lam₀.re ≤ lam.re}
  have hT_fin : T.Finite := (finite_isFdeEigenvalue_re_ge hτ L lam₀.re).image Complex.re
  have hM_mem : sSup T ∈ T := hT_fin.isCompact.sSup_mem ⟨lam₀.re, lam₀, ⟨hlam₀, le_rfl⟩, rfl⟩
  have hM_max : IsGreatest (fdeEigenvalueReSet hτ L) (sSup T) :=
    ⟨by rcases hM_mem with ⟨lam, ⟨hlam, _⟩, hre⟩; exact ⟨lam, hlam, hre⟩,
     by rintro _ ⟨lam, hlam, rfl⟩; rcases le_or_gt lam₀.re lam.re with hge | hlt
        · exact le_csSup hT_fin.bddAbove ⟨lam, ⟨hlam, hge⟩, rfl⟩
        · exact hlt.le.trans (le_csSup hT_fin.bddAbove ⟨lam₀, ⟨hlam₀, le_rfl⟩, rfl⟩)⟩
  rwa [← hM_max.csSup_eq] at hM_max

/-- Equality of semigroup growth bound and FDE stability modulus ($m \ge 1$):
$\omega_0(T) = s(L)$. -/
theorem fdeSemigroup_growthBound_eq {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} [NeZero m]
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    (fdeSemigroup hτ L).growthBound = (fdeStabilityModulus hτ L : EReal) := by
  obtain ⟨⟨z₀, hz₀, hz₀_re⟩, hmax⟩ := isGreatest_fdeStabilityModulus hτ L
  have hspec_eq : complexSpectralBound (fdeSemigroup hτ L).generator.complexify =
      (fdeStabilityModulus hτ L : EReal) := by
    refine le_antisymm ?_ (hz₀_re ▸ le_complexSpectralBound_of_mem_spectrum
      ((mem_spectrum_complexify_generator_iff hτ L z₀).mpr hz₀))
    rw [complexSpectralBound_def, sSup_le_iff]
    rintro _ ⟨z, hz, rfl⟩
    exact EReal.coe_le_coe_iff.mpr
      (hmax ⟨z, (mem_spectrum_complexify_generator_iff hτ L z).mp hz, rfl⟩)
  have hcomp : IsCompactOperator ((fdeSemigroup hτ L).realOperator (τ + 1) :
      C(Icc (-τ) 0, Fin m → ℝ) → C(Icc (-τ) 0, Fin m → ℝ)) := by
    rw [(fdeSemigroup hτ L).realOperator_def]
    exact isCompactOperator_fdeSemigroup_of_gt hτ L (by
      rw [Real.coe_toNNReal _ (by linarith)]; linarith)
  rw [← complexSpectralBound_complexify_eq_growthBound_of_isCompactOperator
    (fdeSemigroup hτ L) (by linarith : (0 : ℝ) < τ + 1) hcomp, hspec_eq]

/-- **Spectral mapping theorem for linear autonomous FDEs** ($m \ge 1$):
$r(T(t)) = e^{s(L) t}$ for all $t > 0$. -/
theorem gelfandRadius_fdeSemigroup_eq_exp {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} [NeZero m]
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) {t : ℝ} (ht : 0 < t) :
    gelfandRadius ((fdeSemigroup hτ L).realOperator t) =
      Real.exp (fdeStabilityModulus hτ L * t) := by
  have hgb := fdeSemigroup_growthBound_eq hτ L
  rw [gelfandRadius_realOperator_eq_exp_toReal (hgb ▸ EReal.coe_ne_bot _) ht, hgb, EReal.toReal_coe]

/-! ### Section 4: Theorem 2.1 ($\mathrm{sign}(s(L)) = \mathrm{sign}(s(\hat{L}))$ under `(K)`) -/

private lemma isSolidCone_nonneg_hist (τ : ℝ) (m : ℕ) :
    IsSolidCone {ϕ : C(Icc (-τ) 0, Fin m → ℝ) | 0 ≤ ϕ} := by
  refine ⟨⟨?_, fun _ h₁ _ h₂ _ _ ha hb _ θ i ↦ add_nonneg (mul_nonneg ha (h₁ θ i))
      (mul_nonneg hb (h₂ θ i)), fun _ _ ↦ le_rfl, fun _ hc _ hϕ θ i ↦ mul_nonneg hc (hϕ θ i),
    fun _ hϕ hnϕ ↦ by ext θ i; exact le_antisymm (neg_nonneg.mp (hnϕ θ i)) (hϕ θ i)⟩,
    ⟨constHistory τ m (fun _ ↦ 1), ?_⟩⟩
  · rw [show {ϕ : C(Icc (-τ) 0, Fin m → ℝ) | 0 ≤ ϕ} =
        ⋂ (θ : Icc (-τ) 0) (i : Fin m), {ϕ : C(Icc (-τ) 0, Fin m → ℝ) | 0 ≤ ϕ θ i} by
      ext ϕ; simp only [mem_ofPred_eq, mem_iInter]; rfl]
    exact isClosed_iInter fun θ ↦ isClosed_iInter fun i ↦
      isClosed_le continuous_const ((continuous_apply i).comp (evalHistCLM θ).continuous)
  · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1, zero_lt_one, fun g hg θ i ↦ ?_⟩
    rw [mem_ball, dist_eq_norm] at hg
    have hle : |g θ i - 1| ≤ ‖g - constHistory τ m (fun _ ↦ 1)‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm ((g - constHistory τ m (fun _ ↦ 1)) θ) i).trans
        ((g - constHistory τ m (fun _ ↦ 1)).norm_coe_le_norm θ)
    change 0 ≤ g θ i
    linarith [(abs_lt.mp (hle.trans_lt hg)).1]

private def realExpHistory (τ : ℝ) (m : ℕ) (r : ℝ) (x : Fin m → ℝ) : C(Icc (-τ) 0, Fin m → ℝ) :=
  ⟨fun θ i ↦ Real.exp (r * θ.1) * x i, continuous_pi fun _ ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul continuous_const⟩

private lemma expHistory_ofReal (τ : ℝ) (m : ℕ) (r : ℝ) (x : Fin m → ℝ) :
    expHistory τ m (r : ℂ) (Complex.ofReal ∘ x) =
      Complexification.ofReal (realExpHistory τ m r x) :=
  Complexification.ext
    (by ext θ i; simp only [expHistory_re_apply, Function.comp_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, Complex.ofReal_re, Complexification.ofReal_re]; rfl)
    (by ext θ i; simp only [expHistory_im_apply, Function.comp_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, Complex.ofReal_im, Complexification.ofReal_im,
      ContinuousMap.coe_zero, Pi.zero_apply])

private def expEvalMatrix {τ : ℝ} (_hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (r : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ L (realExpHistory τ m r (Pi.single j 1)) i

private lemma expEvalMatrix_zero {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) :
    expEvalMatrix hτ L 0 = constEvalMatrix L := by
  ext i j; rw [constEvalMatrix_apply]
  exact congrArg (fun ϕ ↦ L ϕ i) (by ext θ k; simp only [realExpHistory, ContinuousMap.coe_mk,
    zero_mul, Real.exp_zero, one_mul, constHistory_apply])

private lemma expEvalMatrix_mulVec {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (r : ℝ) (x : Fin m → ℝ) :
    expEvalMatrix hτ L r *ᵥ x = L (realExpHistory τ m r x) := by
  have hx : x = ∑ j : Fin m, x j • Pi.single j (1 : ℝ) := by
    ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let F : (Fin m → ℝ) →ₗ[ℝ] C(Icc (-τ) 0, Fin m → ℝ) :=
    { toFun := realExpHistory τ m r, map_add' := fun _ _ ↦ by ext θ i; exact mul_add _ _ _,
      map_smul' := fun c u ↦ by
        ext θ i; change Real.exp (r * θ.1) * (c * u i) = c * (Real.exp (r * θ.1) * u i); ring }
  have hF : L (realExpHistory τ m r x) =
      ∑ j : Fin m, x j • L (realExpHistory τ m r (Pi.single j 1)) := by
    change (L.toLinearMap.comp F) x = _; conv_lhs => rw [hx]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul (L.toLinearMap.comp F) (x j) _
  rw [hF]; ext i
  simp only [expEvalMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma continuous_matrixStabilityModulus {m : ℕ} [NeZero m]
    {A : ℝ → Matrix (Fin m) (Fin m) ℝ} (hA : ∀ i j, Continuous (fun r ↦ A r i j)) :
    Continuous (fun r ↦ matrixStabilityModulus (A r)) := by
  rw [continuous_iff_continuousAt]; intro r₀
  let T : ℝ → (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
    fun r ↦ LinearMap.toContinuousLinearMap (Matrix.toLin' ((A r).map Complex.ofReal))
  have hT_cont : Tendsto T (𝓝 r₀) (𝓝 (T r₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦
      ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_)
      (by simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_finsetSum Finset.univ fun j _ ↦
          tendsto_iff_norm_sub_tendsto_zero.mp (hA i j).continuousAt)
    have hsub : (T r - T r₀) v = ((A r - A r₀).map Complex.ofReal) *ᵥ v := by
      ext i; simp only [T, sub_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Matrix.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hsub]
    exact (norm_mulVec_le ((A r - A r₀).map Complex.ofReal) v).trans_eq (congrArg (· * ‖v‖) <|
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [Matrix.map_apply, Matrix.sub_apply, Complex.norm_real])
  have hroots : ∀ (r : ℝ) (z : ℂ),
      z ∈ (T r).toLinearMap.charpoly.roots ↔ IsComplexMatrixEigenvalue (A r) z := fun r z ↦ by
    rw [show (T r).toLinearMap.charpoly = ((A r).map Complex.ofReal).charpoly from
        Matrix.charpoly_toLin' _, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
      Polynomial.IsRoot.def, Matrix.eval_charpoly, isComplexMatrixEigenvalue_iff_det_eq_zero,
      show (Matrix.scalar (Fin m)) z = z • (1 : Matrix (Fin m) (Fin m) ℂ) by
        ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
            Matrix.one_apply_eq, smul_eq_mul, mul_one]
        · simp only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply,
            Matrix.one_apply_ne hij, smul_zero]]
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [ContinuousLinearMap.eventually_rel_roots_charpoly_of_tendsto hT_cont hε]
    with r hrel
  rw [Real.dist_eq, abs_lt]
  constructor
  · obtain ⟨z₀, hz₀, hz₀_re⟩ := exists_isComplexMatrixEigenvalue_re_eq_matrixStabilityModulus (A r₀)
    obtain ⟨w, hw_mem, hw_dist⟩ := Multiset.exists_mem_of_rel_of_mem hrel ((hroots r₀ z₀).mpr hz₀)
    have hle := le_matrixStabilityModulus_of_isComplexMatrixEigenvalue ((hroots r w).mp hw_mem)
    have hre := lt_of_le_of_lt (by simpa only [Complex.sub_re] using Complex.re_le_norm (z₀ - w))
      hw_dist
    linarith
  · obtain ⟨w, hw, hw_re⟩ := exists_isComplexMatrixEigenvalue_re_eq_matrixStabilityModulus (A r)
    obtain ⟨z, hz_mem, hzw⟩ :=
      Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.mpr hrel) ((hroots r w).mpr hw)
    have hle := le_matrixStabilityModulus_of_isComplexMatrixEigenvalue ((hroots r₀ z).mp hz_mem)
    have hre : w.re - z.re < ε :=
      lt_of_le_of_lt (by rw [← Complex.sub_re, norm_sub_rev]; exact Complex.re_le_norm (w - z)) hzw
    linarith

private lemma fdeStabilityModulus_le_matrixStabilityModulus_of_nonneg {τ : ℝ} (hτ : 0 ≤ τ)
    {m : ℕ} [NeZero m] {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    (hK : IsQuasimonotoneK hτ L) (hs : 0 ≤ fdeStabilityModulus hτ L) :
    fdeStabilityModulus hτ L ≤ matrixStabilityModulus (constEvalMatrix L) := by
  let S := fdeSemigroup hτ L; let t₀ : Icc (-τ) 0 := ⟨0, neg_nonpos.mpr hτ, le_rfl⟩
  have _ : PosSMulMono ℝ C(Icc (-τ) 0, Fin m → ℝ) :=
    ⟨fun _ hc _ _ h θ i ↦ mul_le_mul_of_nonneg_left (h θ i) hc⟩
  have hcomp : IsCompactOperator
      (S.realOperator (τ + 1) : C(Icc (-τ) 0, Fin m → ℝ) → C(Icc (-τ) 0, Fin m → ℝ)) := by
    rw [S.realOperator_def]
    exact isCompactOperator_fdeSemigroup_of_gt hτ L (by
      rw [Real.coe_toNNReal _ (by linarith)]; linarith)
  have hgb := fdeSemigroup_growthBound_eq hτ L
  obtain ⟨ϕ, hϕ_nn, hϕ_ne, hϕ_eig⟩ :=
    exists_nonneg_eigenvector_generator_of_isPositive_of_isCompactOperator
      (fun t _ hϕ ↦ isPositive_fdeSemigroup_of_isQuasimonotoneK hτ hK t hϕ)
      (isSolidCone_nonneg_hist τ m).isTotalCone (by linarith : (0 : ℝ) < τ + 1) hcomp
      (hgb ▸ EReal.coe_ne_bot _)
  set sL : ℝ := fdeStabilityModulus hτ L; rw [hgb, EReal.toReal_coe] at hϕ_eig
  have hmemR : ((ϕ : C(Icc (-τ) 0, Fin m → ℝ)), sL • (ϕ : C(Icc (-τ) 0, Fin m → ℝ))) ∈
      S.generator.graph := (LinearPMap.mem_graph_iff S.generator).mpr ⟨ϕ, rfl, hϕ_eig⟩
  have hmemC : (Complexification.ofReal (ϕ : C(Icc (-τ) 0, Fin m → ℝ)),
      (sL : ℂ) • Complexification.ofReal (ϕ : C(Icc (-τ) 0, Fin m → ℝ))) ∈
      S.generator.complexify.graph := by
    rw [LinearPMap.mem_graph_complexify_iff]
    exact ⟨by simpa only [Complexification.ofReal_re, Complexification.smul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complexification.ofReal_im, zero_smul, sub_zero] using hmemR,
      by simp only [Complexification.ofReal_im, Complexification.smul_im, Complex.ofReal_im,
        Complex.ofReal_re, zero_smul, smul_zero, add_zero]; exact S.generator.graph.zero_mem⟩
  have hϕ_form : ∀ (θ : Icc (-τ) 0) (i : Fin m),
      (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) θ i =
        Real.exp (sL * θ.1) * (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) t₀ i := fun θ i ↦ by
    have hvar := evalC_eq_variation_of_mem_graph hτ L (sL : ℂ) hmemC θ
    rw [sub_self] at hvar
    have hfn : ∀ r : ℝ, Complex.exp ((-(sL : ℂ)) * (r : ℂ)) •
        evalC (0 : Complexification C(Icc (-τ) 0, Fin m → ℝ))
          (projIcc (-τ) 0 (neg_nonpos.mpr hτ) r) = 0 := fun _ ↦ by
      ext j; simp only [evalC, Complexification.zero_re, Complexification.zero_im,
        ContinuousMap.coe_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]; exact mul_zero _
    simp_rw [hfn, intervalIntegral.integral_zero, add_zero] at hvar
    simpa only [evalC, Complexification.ofReal_re, Complexification.ofReal_im,
      ContinuousMap.coe_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
      mul_zero, sub_zero, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re] using
      congrArg Complex.re (congrFun hvar i)
  let v : Fin m → ℝ := (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) t₀
  have hv_nn : 0 ≤ v := fun i ↦ hϕ_nn t₀ i
  have hv_ne : v ≠ 0 := fun hv0 ↦ hϕ_ne <| by
    ext θ i; rw [hϕ_form θ i]; change Real.exp (sL * θ.1) * v i = 0; rw [hv0]; simp
  have hsub_nn : 0 ≤ constHistory τ m v - (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) := fun θ i ↦ by
    change 0 ≤ v i - (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) θ i; rw [hϕ_form θ i]
    have hv_eq : v i = (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) t₀ i := rfl
    rw [hv_eq]
    nlinarith [show 0 ≤ (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) t₀ i from hv_nn i,
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs θ.2.2)]
  refine le_matrixStabilityModulus_of_smul_le_mulVec
    (isMetzler_constEvalMatrix_of_isQuasimonotoneK hτ hK) hv_nn hv_ne fun i ↦ ?_
  have hKi := hK (constHistory τ m v - (ϕ : C(Icc (-τ) 0, Fin m → ℝ))) hsub_nn i (sub_self (v i))
  rw [map_sub, Pi.sub_apply, sub_nonneg] at hKi
  rw [mulVec_constEvalMatrix, constEval_apply,
    show sL • v = L (ϕ : C(Icc (-τ) 0, Fin m → ℝ)) from
      ((mem_fdeSemigroup_generator_graph_iff hτ L _ _).mp hmemR).1]
  exact hKi

private lemma isFdeEigenvalue_ofReal_of_expEvalMatrix {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ}
    (L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) {r : ℝ} {v : Fin m → ℝ}
    (hv0 : v ≠ 0) (heig : expEvalMatrix hτ L r *ᵥ v = r • v) :
    IsFdeEigenvalue hτ L (r : ℂ) := by
  rw [isFdeEigenvalue_iff_exists_mulVec_eq_zero]
  refine ⟨Complex.ofReal ∘ v, fun h0 ↦ hv0 (funext fun i ↦ Complex.ofReal_eq_zero.mp
    (congrFun h0 i)), ?_⟩
  rw [fdeCharMatrix_mulVec, expHistory_ofReal, ContinuousLinearMap.complexify_ofReal,
    ← expEvalMatrix_mulVec hτ L r v, heig]
  ext i; apply Complex.ext
  · simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      Complexification.equivPi_apply, Complexification.ofReal_re, Complex.sub_re,
      ← Complex.ofReal_mul, Complex.ofReal_re, Pi.zero_apply, Complex.zero_re, sub_self]
  · simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      Complexification.equivPi_apply, Complexification.ofReal_im, Complex.sub_im,
      ← Complex.ofReal_mul, Complex.ofReal_im, Pi.zero_apply, Complex.zero_im, sub_self]

private lemma zero_lt_fdeStabilityModulus_of_pos {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} [NeZero m]
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hK : IsQuasimonotoneK hτ L)
    (hpos : 0 < matrixStabilityModulus (constEvalMatrix L)) : 0 < fdeStabilityModulus hτ L := by
  have hmetz : ∀ r : ℝ, (expEvalMatrix hτ L r).IsMetzler := fun r i j hij ↦
    hK (realExpHistory τ m r (Pi.single j 1)) (fun _ k ↦
      mul_nonneg (Real.exp_nonneg _) (by by_cases hkj : k = j <;> simp [hkj])) i
      (by change Real.exp (r * 0) * (Pi.single j (1 : ℝ) : Fin m → ℝ) i = 0
          rw [Pi.single_eq_of_ne hij, mul_zero])
  let g : ℝ → ℝ := fun r ↦ r - matrixStabilityModulus (expEvalMatrix hτ L r)
  have hg_cont : Continuous g := continuous_id.sub <| continuous_matrixStabilityModulus fun i j ↦ by
    have hre_cont : Continuous (fun r : ℝ ↦ realExpHistory τ m r (Pi.single j 1)) :=
      (ContinuousMap.curry
        ⟨fun p : ℝ × Icc (-τ) 0 ↦ fun k : Fin m ↦
            Real.exp (p.1 * p.2.1) * (Pi.single j (1 : ℝ) : Fin m → ℝ) k,
          continuous_pi fun _ ↦ (Real.continuous_exp.comp
            (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))).mul
              continuous_const⟩).continuous.congr fun _ ↦ ContinuousMap.ext fun _ ↦ funext fun _ ↦
        rfl
    exact (continuous_apply i).comp (L.continuous.comp hre_cont)
  have hg0 : g 0 < 0 := by simp only [g, expEvalMatrix_zero, zero_sub]; linarith
  have hbound : matrixStabilityModulus (expEvalMatrix hτ L (‖L‖ + 1)) ≤ ‖L‖ := by
    obtain ⟨v, _, hv0, hv_eig⟩ := exists_nonneg_eigenvector_of_isMetzler (hmetz (‖L‖ + 1))
    have hnorm : ‖realExpHistory τ m (‖L‖ + 1) v‖ ≤ ‖v‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun θ ↦
        (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i ↦ by
          change ‖Real.exp ((‖L‖ + 1) * θ.1) * v i‖ ≤ ‖v‖
          rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) θ.2.2))).trans (norm_le_pi_norm v i)
    refine (le_abs_self _).trans (le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hv0))
    calc |matrixStabilityModulus (expEvalMatrix hτ L (‖L‖ + 1))| * ‖v‖
        = ‖L (realExpHistory τ m (‖L‖ + 1) v)‖ := by
          rw [← Real.norm_eq_abs, ← norm_smul, ← hv_eig, expEvalMatrix_mulVec]
      _ ≤ ‖L‖ * ‖v‖ := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg L))
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ ‖L‖ + 1)
    hg_cont.continuousOn ⟨hg0.le, show (0 : ℝ) ≤ g (‖L‖ + 1) by dsimp only [g]; linarith⟩
  have hr₀_pos : 0 < r₀ := hr₀_mem.1.lt_of_ne' fun h0 ↦ by rw [h0] at hr₀_eq; linarith
  obtain ⟨v, _, hv0, hv_eig⟩ := exists_nonneg_eigenvector_of_isMetzler (hmetz r₀)
  rw [show matrixStabilityModulus (expEvalMatrix hτ L r₀) = r₀ by
    dsimp only [g] at hr₀_eq; linarith] at hv_eig
  exact lt_of_lt_of_le hr₀_pos ((isGreatest_fdeStabilityModulus hτ L).2
    ⟨(r₀ : ℂ), isFdeEigenvalue_ofReal_of_expEvalMatrix hτ L hv0 hv_eig, Complex.ofReal_re r₀⟩)

private lemma fdeStabilityModulus_eq_zero_of_eq_zero {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} [NeZero m]
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hK : IsQuasimonotoneK hτ L)
    (h0 : matrixStabilityModulus (constEvalMatrix L) = 0) : fdeStabilityModulus hτ L = 0 := by
  obtain ⟨v, _, hv0, hv_eig⟩ :=
    exists_nonneg_eigenvector_of_isMetzler (isMetzler_constEvalMatrix_of_isQuasimonotoneK hτ hK)
  rw [h0] at hv_eig
  have hge0 : 0 ≤ fdeStabilityModulus hτ L := (isGreatest_fdeStabilityModulus hτ L).2
    ⟨0, isFdeEigenvalue_ofReal_of_expEvalMatrix hτ L hv0 ((expEvalMatrix_zero hτ L).symm ▸ hv_eig),
      Complex.zero_re⟩
  exact le_antisymm
    ((fdeStabilityModulus_le_matrixStabilityModulus_of_nonneg hτ hK hge0).trans_eq h0) hge0

/-- **Theorem 2.1 (`< 0`)**: under `(K)`, $s(L) < 0 \iff s(\hat{L}) < 0$. -/
theorem fdeStabilityModulus_lt_zero_iff_of_isQuasimonotoneK {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} [NeZero m]
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hK : IsQuasimonotoneK hτ L) :
    fdeStabilityModulus hτ L < 0 ↔ matrixStabilityModulus (constEvalMatrix L) < 0 := by
  refine ⟨fun hlt ↦ by_contra fun hge ↦ ?_, fun hlt ↦ by_contra fun hge ↦ ?_⟩
  · push Not at hge; rcases hge.eq_or_lt with h0 | hpos
    · linarith [fdeStabilityModulus_eq_zero_of_eq_zero hτ hK h0.symm]
    · linarith [zero_lt_fdeStabilityModulus_of_pos hτ hK hpos]
  · push Not at hge; linarith [fdeStabilityModulus_le_matrixStabilityModulus_of_nonneg hτ hK hge]

/-- **Theorem 2.1 (`= 0`)**: under `(K)`, $s(L) = 0 \iff s(\hat{L}) = 0$. -/
theorem fdeStabilityModulus_eq_zero_iff_of_isQuasimonotoneK {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} [NeZero m]
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hK : IsQuasimonotoneK hτ L) :
    fdeStabilityModulus hτ L = 0 ↔ matrixStabilityModulus (constEvalMatrix L) = 0 := by
  refine ⟨fun h0 ↦ ?_, fdeStabilityModulus_eq_zero_of_eq_zero hτ hK⟩
  have hle := fdeStabilityModulus_le_matrixStabilityModulus_of_nonneg hτ hK h0.ge
  rw [h0] at hle
  exact hle.eq_or_lt.elim Eq.symm fun hpos ↦ by
    linarith [zero_lt_fdeStabilityModulus_of_pos hτ hK hpos]

/-- **Theorem 2.1 (`> 0`)**: under `(K)`, $0 < s(L) \iff 0 < s(\hat{L})$. -/
theorem zero_lt_fdeStabilityModulus_iff_of_isQuasimonotoneK {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} [NeZero m]
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hK : IsQuasimonotoneK hτ L) :
    0 < fdeStabilityModulus hτ L ↔ 0 < matrixStabilityModulus (constEvalMatrix L) :=
  ⟨fun hpos ↦ lt_of_lt_of_le hpos
      (fdeStabilityModulus_le_matrixStabilityModulus_of_nonneg hτ hK hpos.le),
    zero_lt_fdeStabilityModulus_of_pos hτ hK⟩

/-- **Theorem 2.1 (`SignType.sign` form)**: if $L$ satisfies condition `(K)`, then $s(L)$ and
$s(\hat{L})$ have the same sign. -/
theorem sign_fdeStabilityModulus_eq_of_isQuasimonotoneK {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} [NeZero m]
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hK : IsQuasimonotoneK hτ L) :
    SignType.sign (fdeStabilityModulus hτ L) =
      SignType.sign (matrixStabilityModulus (constEvalMatrix L)) := by
  rcases lt_trichotomy (matrixStabilityModulus (constEvalMatrix L)) 0 with hs | hs | hs
  · rw [sign_neg ((fdeStabilityModulus_lt_zero_iff_of_isQuasimonotoneK hτ hK).mpr hs), sign_neg hs]
  · rw [(fdeStabilityModulus_eq_zero_iff_of_isQuasimonotoneK hτ hK).mpr hs, hs, sign_zero]
  · rw [sign_pos ((zero_lt_fdeStabilityModulus_iff_of_isQuasimonotoneK hτ hK).mpr hs), sign_pos hs]

/-- **Theorem 2.1 (`Real.sign` form)**: if $L$ satisfies condition `(K)`, then $s(L)$ and
$s(\hat{L})$ have the same sign. -/
theorem realSign_fdeStabilityModulus_eq_of_isQuasimonotoneK {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} [NeZero m]
    {L : C(Icc (-τ) 0, Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} (hK : IsQuasimonotoneK hτ L) :
    Real.sign (fdeStabilityModulus hτ L) =
      Real.sign (matrixStabilityModulus (constEvalMatrix L)) := by
  rcases lt_trichotomy (matrixStabilityModulus (constEvalMatrix L)) 0 with hs | hs | hs
  · rw [Real.sign_of_neg ((fdeStabilityModulus_lt_zero_iff_of_isQuasimonotoneK hτ hK).mpr hs),
      Real.sign_of_neg hs]
  · rw [(fdeStabilityModulus_eq_zero_iff_of_isQuasimonotoneK hτ hK).mpr hs, hs, Real.sign_zero]
  · rw [Real.sign_of_pos ((zero_lt_fdeStabilityModulus_iff_of_isQuasimonotoneK hτ hK).mpr hs),
      Real.sign_of_pos hs]

end Papers.arxiv_2302_12613
