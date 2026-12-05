module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Hamidine, Mahamane Saminou Ali,
   "Riemann-Poisson and K\"ahler-Poisson complex manifolds and structures", arXiv:2307.12739v1,
   https://arxiv.org/abs/2307.12739v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Complex Poisson Manifolds (Section 3 of arXiv:2307.12739)

Formalization of Section 3 of Hamidine and Ali, *Riemann-Poisson and Kähler-Poisson complex
manifolds and structures* (`arXiv:2307.12739`), on canonical `ℂⁿ = Fin n → ℂ` using real
Fréchet derivatives (`fderiv ℝ`) and `TauCeti.wirtingerDeriv` / `TauCeti.conjWirtingerDeriv`.
All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2307_12739

open scoped Matrix ComplexConjugate ContDiff ComplexOrder
open Complex ContinuousLinearMap Filter Topology

public section

/-! ### 1. Coordinate Wirtinger Derivatives -/

/-- Coordinate holomorphic Wirtinger derivative $\partial_{z_j} f(z)$ on $\mathbb{C}^n$. -/
noncomputable def wirtingerDel {n : ℕ} (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) : ℂ :=
  TauCeti.wirtingerDeriv f z (Pi.single j (1 : ℂ))

/-- Coordinate antiholomorphic Wirtinger derivative $\partial_{\bar z_j} f(z)$ on $\mathbb{C}^n$. -/
noncomputable def wirtingerDelBar {n : ℕ} (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) : ℂ :=
  TauCeti.conjWirtingerDeriv f z (Pi.single j (1 : ℂ))

private noncomputable def coordProjR {n : ℕ} (k : Fin n) : (Fin n → ℂ) →L[ℝ] ℂ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k

private noncomputable def coordProjC {n : ℕ} (k : Fin n) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) k

private lemma smul_pi_single_I {n : ℕ} (j : Fin n) :
    (Complex.I : ℂ) • Pi.single j (1 : ℂ) = Pi.single j Complex.I := by
  ext k; by_cases h : k = j
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- Explicit real Fréchet derivative formula for `wirtingerDel`. -/
theorem wirtingerDel_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) :
    wirtingerDel f j z =
      (2 : ℂ)⁻¹ * (fderiv ℝ f z (Pi.single j (1 : ℂ)) -
        Complex.I * fderiv ℝ f z (Pi.single j Complex.I)) := by
  rw [wirtingerDel, TauCeti.wirtingerDeriv_apply, smul_pi_single_I]; simp [smul_eq_mul]

/-- Explicit real Fréchet derivative formula for `wirtingerDelBar`. -/
theorem wirtingerDelBar_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) :
    wirtingerDelBar f j z =
      (2 : ℂ)⁻¹ * (fderiv ℝ f z (Pi.single j (1 : ℂ)) +
        Complex.I * fderiv ℝ f z (Pi.single j Complex.I)) := by
  rw [wirtingerDelBar, TauCeti.conjWirtingerDeriv_apply, smul_pi_single_I]; simp [smul_eq_mul]

/-- Local congruence for `wirtingerDel`. -/
theorem wirtingerDel_congr_of_eventuallyEq {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {j : Fin n}
    {z : Fin n → ℂ} (h : f =ᶠ[𝓝 z] g) : wirtingerDel f j z = wirtingerDel g j z := by
  rw [wirtingerDel_def, wirtingerDel_def, h.fderiv_eq]

/-- Local congruence for `wirtingerDelBar`. -/
theorem wirtingerDelBar_congr_of_eventuallyEq {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {j : Fin n}
    {z : Fin n → ℂ} (h : f =ᶠ[𝓝 z] g) : wirtingerDelBar f j z = wirtingerDelBar g j z := by
  rw [wirtingerDelBar_def, wirtingerDelBar_def, h.fderiv_eq]

/-- `wirtingerDel` of a constant function vanishes. -/
@[simp] theorem wirtingerDel_const {n : ℕ} (c : ℂ) (j : Fin n) (z : Fin n → ℂ) :
    wirtingerDel (fun _ ↦ c) j z = 0 := by simp [wirtingerDel_def]

/-- `wirtingerDelBar` of a constant function vanishes. -/
@[simp] theorem wirtingerDelBar_const {n : ℕ} (c : ℂ) (j : Fin n) (z : Fin n → ℂ) :
    wirtingerDelBar (fun _ ↦ c) j z = 0 := by simp [wirtingerDelBar_def]

/-- Additivity of `wirtingerDel`. -/
theorem wirtingerDel_add {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {j : Fin n} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDel (fun w ↦ f w + g w) j z = wirtingerDel f j z + wirtingerDel g j z := by
  change TauCeti.wirtingerDeriv (f + g) z (Pi.single j (1 : ℂ)) = _
  rw [TauCeti.wirtingerDeriv_add hf hg]; rfl

/-- Additivity of `wirtingerDelBar`. -/
theorem wirtingerDelBar_add {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {j : Fin n} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDelBar (fun w ↦ f w + g w) j z = wirtingerDelBar f j z + wirtingerDelBar g j z := by
  change TauCeti.conjWirtingerDeriv (f + g) z (Pi.single j (1 : ℂ)) = _
  rw [TauCeti.conjWirtingerDeriv_add hf hg]; rfl

/-- Subtractivity of `wirtingerDel`. -/
theorem wirtingerDel_sub {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {j : Fin n} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDel (fun w ↦ f w - g w) j z = wirtingerDel f j z - wirtingerDel g j z := by
  change TauCeti.wirtingerDeriv (f - g) z (Pi.single j (1 : ℂ)) = _
  rw [TauCeti.wirtingerDeriv_sub hf hg]; rfl

/-- Subtractivity of `wirtingerDelBar`. -/
theorem wirtingerDelBar_sub {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {j : Fin n} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDelBar (fun w ↦ f w - g w) j z = wirtingerDelBar f j z - wirtingerDelBar g j z := by
  change TauCeti.conjWirtingerDeriv (f - g) z (Pi.single j (1 : ℂ)) = _
  rw [TauCeti.conjWirtingerDeriv_sub hf hg]; rfl

/-- Negation rule for `wirtingerDel`. -/
theorem wirtingerDel_neg {n : ℕ} (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) :
    wirtingerDel (fun w ↦ -f w) j z = -wirtingerDel f j z := by
  rw [wirtingerDel_def, wirtingerDel_def, show fderiv ℝ (fun w ↦ -f w) z = -(fderiv ℝ f z) from
    fderiv_neg]; simp only [neg_apply]; ring

/-- Negation rule for `wirtingerDelBar`. -/
theorem wirtingerDelBar_neg {n : ℕ} (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) :
    wirtingerDelBar (fun w ↦ -f w) j z = -wirtingerDelBar f j z := by
  rw [wirtingerDelBar_def, wirtingerDelBar_def, show fderiv ℝ (fun w ↦ -f w) z = -(fderiv ℝ f z)
    from fderiv_neg]; simp only [neg_apply]; ring

/-- Complex scalar multiplication rule for `wirtingerDel`. -/
theorem wirtingerDel_smul {n : ℕ} (c : ℂ) (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) :
    wirtingerDel (fun w ↦ c * f w) j z = c * wirtingerDel f j z := by
  rw [wirtingerDel_def, wirtingerDel_def,
    show fderiv ℝ (fun w ↦ c * f w) z = c • fderiv ℝ f z by
      simpa [Pi.smul_def, smul_eq_mul] using
        congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) z]
  simp only [smul_apply, smul_eq_mul]; ring

/-- Complex scalar multiplication rule for `wirtingerDelBar`. -/
theorem wirtingerDelBar_smul {n : ℕ} (c : ℂ) (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) :
    wirtingerDelBar (fun w ↦ c * f w) j z = c * wirtingerDelBar f j z := by
  simpa [wirtingerDelBar, Pi.smul_def, smul_eq_mul] using
    congrArg (fun L ↦ L (Pi.single j (1 : ℂ))) (TauCeti.conjWirtingerDeriv_const_smul (g := f) c)

/-- Leibniz product rule for `wirtingerDel`. -/
theorem wirtingerDel_mul {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {j : Fin n} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDel (fun w ↦ f w * g w) j z =
      f z * wirtingerDel g j z + wirtingerDel f j z * g z := by
  simpa [wirtingerDel, smul_eq_mul] using
    TauCeti.wirtingerDeriv_smul_apply hf hg (Pi.single j (1 : ℂ))

/-- Leibniz product rule for `wirtingerDelBar`. -/
theorem wirtingerDelBar_mul {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {j : Fin n} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDelBar (fun w ↦ f w * g w) j z =
      f z * wirtingerDelBar g j z + wirtingerDelBar f j z * g z := by
  simpa [wirtingerDelBar, smul_eq_mul] using
    TauCeti.conjWirtingerDeriv_smul_apply hf hg (Pi.single j (1 : ℂ))

/-- Finite-sum linearity of `wirtingerDel`. -/
theorem wirtingerDel_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℂ) → ℂ)
    {j : Fin n} {z : Fin n → ℂ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    wirtingerDel (fun w ↦ ∑ i ∈ s, f i w) j z = ∑ i ∈ s, wirtingerDel (f i) j z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs' : ∀ i ∈ s, DifferentiableAt ℝ (f i) z := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [wirtingerDel_add (hf a (Finset.mem_insert_self a s)) (DifferentiableAt.fun_sum hs'), ih hs']

/-- Finite-sum linearity of `wirtingerDelBar`. -/
theorem wirtingerDelBar_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℂ) → ℂ)
    {j : Fin n} {z : Fin n → ℂ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    wirtingerDelBar (fun w ↦ ∑ i ∈ s, f i w) j z = ∑ i ∈ s, wirtingerDelBar (f i) j z := by
  simpa [wirtingerDelBar] using
    congrArg (fun L ↦ L (Pi.single j (1 : ℂ))) (TauCeti.conjWirtingerDeriv_fun_sum hf)

/-- Holomorphic derivative of a coordinate projection: $\partial_{z_j}(z_k) = \delta_{jk}$. -/
@[simp]
theorem wirtingerDel_coord {n : ℕ} (j k : Fin n) (z : Fin n → ℂ) :
    wirtingerDel (fun w ↦ w k) j z = if j = k then 1 else 0 := by
  have hf : fderiv ℝ (fun w : Fin n → ℂ ↦ w k) z = coordProjR k := (coordProjR k).hasFDerivAt.fderiv
  rw [wirtingerDel_def, hf]
  by_cases h : j = k
  · subst h; simp [coordProjR, Pi.single_eq_same]; ring
  · simp [coordProjR, h]

/-- Antiholomorphic derivative of a coordinate projection: $\partial_{\bar z_j}(z_k) = 0$. -/
@[simp]
theorem wirtingerDelBar_coord {n : ℕ} (j k : Fin n) (z : Fin n → ℂ) :
    wirtingerDelBar (fun w ↦ w k) j z = 0 := by
  have hf : fderiv ℝ (fun w : Fin n → ℂ ↦ w k) z = coordProjR k := (coordProjR k).hasFDerivAt.fderiv
  rw [wirtingerDelBar_def, hf]
  by_cases h : j = k
  · subst h; simp [coordProjR, Pi.single_eq_same]
  · simp [coordProjR, Pi.single_eq_of_ne (Ne.symm h)]

private lemma fderiv_conj_comp {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    fderiv ℝ (fun w ↦ star (f w)) z =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) := by
  by_cases hf : DifferentiableAt ℝ f z
  · exact (Complex.conjCLE.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  · have hnf : ¬ DifferentiableAt ℝ (fun w ↦ star (f w)) z := fun hsf ↦ by
      have hff : (fun w ↦ Complex.conjCLE (star (f w))) = f :=
        funext fun w ↦ Complex.conj_conj (f w)
      exact hf (hff ▸ Complex.conjCLE.differentiableAt.comp z hsf)
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnf, comp_zero]

/-- Conjugation law: $\partial_{z_j}(\bar f) = \overline{\partial_{\bar z_j} f}$. -/
theorem wirtingerDel_conj {n : ℕ} (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) :
    wirtingerDel (fun w ↦ star (f w)) j z = star (wirtingerDelBar f j z) := by
  rw [wirtingerDel_def, wirtingerDelBar_def, fderiv_conj_comp]
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, star_mul',
    star_inv₀, star_ofNat, star_add, Complex.star_def, Complex.conj_I]
  ring

/-- Conjugation law: $\partial_{\bar z_j}(\bar f) = \overline{\partial_{z_j} f}$. -/
theorem wirtingerDelBar_conj {n : ℕ} (f : (Fin n → ℂ) → ℂ) (j : Fin n) (z : Fin n → ℂ) :
    wirtingerDelBar (fun w ↦ star (f w)) j z = star (wirtingerDel f j z) := by
  rw [wirtingerDelBar_def, wirtingerDel_def, fderiv_conj_comp]
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, star_mul',
    star_inv₀, star_ofNat, star_sub, Complex.star_def, Complex.conj_I]
  ring

/-- Holomorphic derivative of a conjugate coordinate vanishes: $\partial_{z_j}(\bar z_k) = 0$. -/
theorem wirtingerDel_conj_coord {n : ℕ} (j k : Fin n) (z : Fin n → ℂ) :
    wirtingerDel (fun w ↦ star (w k)) j z = 0 := by
  rw [wirtingerDel_conj, wirtingerDelBar_coord, star_zero]

/-- Antiholomorphic derivative of a conjugate coordinate:
$\partial_{\bar z_j}(\bar z_k) = \delta_{jk}$. -/
theorem wirtingerDelBar_conj_coord {n : ℕ} (j k : Fin n) (z : Fin n → ℂ) :
    wirtingerDelBar (fun w ↦ star (w k)) j z = if j = k then 1 else 0 := by
  rw [wirtingerDelBar_conj, wirtingerDel_coord]; split_ifs <;> simp

/-- For a `ℂ`-differentiable function, $\partial_{\bar z_j} f(z) = 0$. -/
theorem wirtingerDelBar_eq_zero_of_differentiableAt {n : ℕ} {f : (Fin n → ℂ) → ℂ} {j : Fin n}
    {z : Fin n → ℂ} (hf : DifferentiableAt ℂ f z) : wirtingerDelBar f j z = 0 := by
  rw [wirtingerDelBar, hf.conjWirtingerDeriv_eq_zero]; rfl

/-- For a `ℂ`-differentiable function, $\partial_{z_j} f(z)$ agrees with `fderiv ℂ f z`. -/
theorem wirtingerDel_eq_fderiv_of_differentiableAt {n : ℕ} {f : (Fin n → ℂ) → ℂ} {j : Fin n}
    {z : Fin n → ℂ} (hf : DifferentiableAt ℂ f z) :
    wirtingerDel f j z = fderiv ℂ f z (Pi.single j (1 : ℂ)) := by
  rw [wirtingerDel, hf.wirtingerDeriv_eq_fderiv]

private lemma differentiableAt_div_real {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hg0 : g z ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ f w / g w) z := by
  have hinv : DifferentiableAt ℝ (fun w ↦ (g w)⁻¹) z :=
    (((hasDerivAt_inv hg0).hasFDerivAt.restrictScalars ℝ).comp z hg.hasFDerivAt).differentiableAt
  simpa [div_eq_mul_inv] using hf.fun_mul hinv

/-- Quotient rule for `wirtingerDel`. -/
theorem wirtingerDel_div {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {j : Fin n} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hg0 : g z ≠ 0) :
    wirtingerDel (fun w ↦ f w / g w) j z =
      (wirtingerDel f j z * g z - f z * wirtingerDel g j z) / (g z) ^ 2 := by
  have hprod : (fun w ↦ (f w / g w) * g w) =ᶠ[𝓝 z] f := by
    filter_upwards [hg.continuousAt.eventually_ne hg0] with w hw using div_mul_cancel₀ (f w) hw
  have hmul := wirtingerDel_mul (differentiableAt_div_real hf hg hg0) hg (j := j)
  rw [wirtingerDel_congr_of_eventuallyEq hprod] at hmul
  field_simp [hg0] at hmul ⊢
  linear_combination -hmul

/-- Quotient rule for `wirtingerDelBar`. -/
theorem wirtingerDelBar_div {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {j : Fin n} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hg0 : g z ≠ 0) :
    wirtingerDelBar (fun w ↦ f w / g w) j z =
      (wirtingerDelBar f j z * g z - f z * wirtingerDelBar g j z) / (g z) ^ 2 := by
  have hprod : (fun w ↦ (f w / g w) * g w) =ᶠ[𝓝 z] f := by
    filter_upwards [hg.continuousAt.eventually_ne hg0] with w hw using div_mul_cancel₀ (f w) hw
  have hmul := wirtingerDelBar_mul (differentiableAt_div_real hf hg hg0) hg (j := j)
  rw [wirtingerDelBar_congr_of_eventuallyEq hprod] at hmul
  field_simp [hg0] at hmul ⊢
  linear_combination -hmul

private lemma hasFDerivAt_wirtingerDel {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (j : Fin n) :
    HasFDerivAt (wirtingerDel f j)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) z).flip (Pi.single j (1 : ℂ)) -
        Complex.I • (fderiv ℝ (fderiv ℝ f) z).flip (Pi.single j Complex.I))) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine (((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℂ)) z)).sub
    ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j Complex.I) z)).const_smul
      Complex.I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
        (.of_forall fun y ↦ by rw [wirtingerDel_def]; simp [smul_eq_mul]) |>.congr_fderiv ?_
  ext a; simp

private lemma hasFDerivAt_wirtingerDelBar {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (j : Fin n) :
    HasFDerivAt (wirtingerDelBar f j)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) z).flip (Pi.single j (1 : ℂ)) +
        Complex.I • (fderiv ℝ (fderiv ℝ f) z).flip (Pi.single j Complex.I))) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine (((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℂ)) z)).add
    ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j Complex.I) z)).const_smul
      Complex.I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
        (.of_forall fun y ↦ by rw [wirtingerDelBar_def]; simp [smul_eq_mul]) |>.congr_fderiv ?_
  ext a; simp

/-- For a `C²` function, `wirtingerDel f j` is `ℝ`-differentiable at `z`. -/
theorem differentiableAt_wirtingerDel {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (j : Fin n) : DifferentiableAt ℝ (wirtingerDel f j) z :=
  (hasFDerivAt_wirtingerDel hf j).differentiableAt

/-- For a `C²` function, `wirtingerDelBar f j` is `ℝ`-differentiable at `z`. -/
theorem differentiableAt_wirtingerDelBar {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (j : Fin n) : DifferentiableAt ℝ (wirtingerDelBar f j) z :=
  (hasFDerivAt_wirtingerDelBar hf j).differentiableAt

/-- Symmetry of mixed holomorphic second Wirtinger derivatives for `C²` functions. -/
theorem wirtingerDel_wirtingerDel_comm {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (j k : Fin n) :
    wirtingerDel (wirtingerDel f j) k z = wirtingerDel (wirtingerDel f k) j z := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  rw [wirtingerDel_def, wirtingerDel_def,
    (hasFDerivAt_wirtingerDel hf j).fderiv, (hasFDerivAt_wirtingerDel hf k).fderiv]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
    hsymm (Pi.single k (1 : ℂ)) (Pi.single j (1 : ℂ)),
    hsymm (Pi.single k Complex.I) (Pi.single j (1 : ℂ)),
    hsymm (Pi.single k (1 : ℂ)) (Pi.single j Complex.I),
    hsymm (Pi.single k Complex.I) (Pi.single j Complex.I)]
  ring

/-- Symmetry of mixed antiholomorphic second Wirtinger derivatives for `C²` functions. -/
theorem wirtingerDelBar_wirtingerDelBar_comm {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (j k : Fin n) :
    wirtingerDelBar (wirtingerDelBar f j) k z = wirtingerDelBar (wirtingerDelBar f k) j z :=
  TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_comm hf (Pi.single j (1 : ℂ))
    (Pi.single k (1 : ℂ))

/-- Commutation of holomorphic and antiholomorphic second Wirtinger derivatives for `C²` maps. -/
theorem wirtingerDel_wirtingerDelBar_comm {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (j k : Fin n) :
    wirtingerDel (wirtingerDelBar f j) k z = wirtingerDelBar (wirtingerDel f k) j z := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  rw [wirtingerDel_def, wirtingerDelBar_def,
    (hasFDerivAt_wirtingerDelBar hf j).fderiv, (hasFDerivAt_wirtingerDel hf k).fderiv]
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
    hsymm (Pi.single k (1 : ℂ)) (Pi.single j (1 : ℂ)),
    hsymm (Pi.single k Complex.I) (Pi.single j (1 : ℂ)),
    hsymm (Pi.single k (1 : ℂ)) (Pi.single j Complex.I),
    hsymm (Pi.single k Complex.I) (Pi.single j Complex.I)]
  ring

/-! ### 2. Definition 3.1: $(1,1)$-Bivector Bracket and Jacobiator -/

/-- Canonical bracket $\{f, g\} = \pi(df, dg)$ of a $(1,1)$-bivector field
$\pi = \sum_{j,k} \pi_{jk} \partial_{z_j} \wedge \partial_{\bar z_k}$ on $\mathbb{C}^n$. -/
noncomputable def bivectorBracket {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (f g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, ∑ k : Fin n,
    π z j k * (wirtingerDel f j z * wirtingerDelBar g k z -
      wirtingerDelBar f k z * wirtingerDel g j z)

/-- Explicit formula for `bivectorBracket`. -/
theorem bivectorBracket_def {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (f g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    bivectorBracket π f g z =
      ∑ j : Fin n, ∑ k : Fin n,
        π z j k * (wirtingerDel f j z * wirtingerDelBar g k z -
          wirtingerDelBar f k z * wirtingerDel g j z) := by rw [bivectorBracket]

/-- The Jacobiator $\{f, \{g, h\}\} + \{g, \{h, f\}\} + \{h, \{f, g\}\}$. -/
noncomputable def bivectorJacobiator {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (f g h : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  bivectorBracket π f (bivectorBracket π g h) z +
    bivectorBracket π g (bivectorBracket π h f) z +
    bivectorBracket π h (bivectorBracket π f g) z

/-- Explicit formula for `bivectorJacobiator`. -/
theorem bivectorJacobiator_def {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (f g h : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    bivectorJacobiator π f g h z =
      bivectorBracket π f (bivectorBracket π g h) z +
        bivectorBracket π g (bivectorBracket π h f) z +
        bivectorBracket π h (bivectorBracket π f g) z := by rw [bivectorJacobiator]

/-! ### 3. Theorem 3.1: Skew-Symmetry, Leibniz, Refutation of General Jacobi, & Positive Cases -/

/-- **Theorem 3.1(1)**: Skew-symmetry of the $(1,1)$-bivector bracket. -/
theorem theorem_3_1_skew {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (f g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    bivectorBracket π f g z = -bivectorBracket π g f z := by
  simp only [bivectorBracket_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Theorem 3.1(2)**: Leibniz's rule for the $(1,1)$-bivector bracket. -/
theorem theorem_3_1_leibniz {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    {f g : (Fin n → ℂ) → ℂ} (h : (Fin n → ℂ) → ℂ) {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    bivectorBracket π (fun w ↦ f w * g w) h z =
      f z * bivectorBracket π g h z + bivectorBracket π f h z * g z := by
  simp only [bivectorBracket_def, wirtingerDel_mul hf hg, wirtingerDelBar_mul hf hg,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Smooth, real (skew-Hermitian), globally non-degenerate non-Poisson $(1,1)$-bivector on
$\mathbb{C}^2$ refuting Theorem 3.1(3):
$\pi(z) = i (1 + |z_2|^2) \partial_{z_1} \wedge \partial_{\bar z_1} + i \partial_{z_2} \wedge
\partial_{\bar z_2}$. -/
def nonPoissonBivector (z : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![Complex.I * (1 + z 1 * star (z 1)), 0], ![0, Complex.I]]

/-- Entrywise formula for `nonPoissonBivector`. -/
@[simp]
theorem nonPoissonBivector_apply (z : Fin 2 → ℂ) :
    nonPoissonBivector z = ![![Complex.I * (1 + z 1 * star (z 1)), 0], ![0, Complex.I]] := by
  rw [nonPoissonBivector]

/-- Every coefficient of `nonPoissonBivector` is $C^\infty$ on $\mathbb{C}^2$. -/
theorem nonPoissonBivector_smooth (j k : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ nonPoissonBivector z j k) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 2 → ℂ ↦ z 1) := (coordProjR (1 : Fin 2)).contDiff
  have h1c : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 2 → ℂ ↦ star (z 1)) :=
    Complex.conjCLE.contDiff.comp h1
  fin_cases j <;> fin_cases k
  · simpa [nonPoissonBivector_apply] using (contDiff_const.mul (contDiff_const.add (h1.mul h1c)))
  · simpa [nonPoissonBivector_apply] using contDiff_const
  · simpa [nonPoissonBivector_apply] using contDiff_const
  · simpa [nonPoissonBivector_apply] using contDiff_const

/-- `nonPoissonBivector` has skew-Hermitian coefficient matrix everywhere. -/
theorem nonPoissonBivector_skewHermitian (z : Fin 2 → ℂ) :
    (nonPoissonBivector z)ᴴ = -nonPoissonBivector z := by
  ext j k; rw [Matrix.conjTranspose_apply, Matrix.neg_apply]
  fin_cases j <;> fin_cases k <;> simp [nonPoissonBivector_apply, mul_comm]

/-- `nonPoissonBivector` is globally non-degenerate (`det ≠ 0`) everywhere on $\mathbb{C}^2$. -/
theorem nonPoissonBivector_det_ne_zero (z : Fin 2 → ℂ) : (nonPoissonBivector z).det ≠ 0 := by
  rw [Matrix.det_fin_two]; simp only [nonPoissonBivector_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, sub_zero]
  have hne : (1 + z 1 * star (z 1) : ℂ) ≠ 0 := fun h0 ↦ by
    have hr := congrArg Complex.re h0
    rw [Complex.add_re, Complex.one_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.zero_re] at hr; linarith [Complex.normSq_nonneg (z 1)]
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero hne) Complex.I_ne_zero

/-- **Refutation of Theorem 3.1(3)**: on $\mathbb{C}^2$, `nonPoissonBivector` fails the Jacobi
identity for $f(z) = z_1$, $g(z) = \bar z_1$, $h(z) = z_2$ at $z_0 = (0, 1)$, giving `-1 ≠ 0`. -/
theorem theorem_3_1_jacobi_false :
    let f : (Fin 2 → ℂ) → ℂ := fun z ↦ z 0
    let g : (Fin 2 → ℂ) → ℂ := fun z ↦ star (z 0)
    let h : (Fin 2 → ℂ) → ℂ := fun z ↦ z 1
    let z₀ : Fin 2 → ℂ := ![0, 1]
    bivectorJacobiator nonPoissonBivector f g h z₀ = -1 ∧
      bivectorJacobiator nonPoissonBivector f g h z₀ ≠ 0 := by
  intro f g h z₀
  have hgh : bivectorBracket nonPoissonBivector g h = fun _ ↦ 0 := funext fun w ↦ by
    simp only [bivectorBracket_def, nonPoissonBivector_apply, Fin.sum_univ_two, g, h,
      wirtingerDel_coord, wirtingerDelBar_coord, wirtingerDel_conj_coord,
      wirtingerDelBar_conj_coord]; norm_num
  have hhf : bivectorBracket nonPoissonBivector h f = fun _ ↦ 0 :=
    funext fun w ↦ by simp [bivectorBracket_def, h, f]
  have hfg : bivectorBracket nonPoissonBivector f g =
      fun w ↦ Complex.I * (1 + w 1 * star (w 1)) := funext fun w ↦ by
    simp only [bivectorBracket_def, nonPoissonBivector_apply, Fin.sum_univ_two, f, g,
      wirtingerDel_coord, wirtingerDelBar_coord, wirtingerDel_conj_coord,
      wirtingerDelBar_conj_coord]; norm_num
  have h1 : DifferentiableAt ℝ (fun w : Fin 2 → ℂ ↦ w 1) z₀ :=
    (coordProjR (1 : Fin 2)).differentiableAt
  have h1c : DifferentiableAt ℝ (fun w : Fin 2 → ℂ ↦ star (w 1)) z₀ :=
    Complex.conjCLE.differentiableAt.comp z₀ h1
  have hdelBar : wirtingerDelBar (fun w ↦ Complex.I * (1 + w 1 * star (w 1))) 1 z₀ =
      Complex.I := by
    rw [wirtingerDelBar_smul, wirtingerDelBar_add (differentiableAt_const 1) (h1.fun_mul h1c),
      wirtingerDelBar_const, wirtingerDelBar_mul h1 h1c, wirtingerDelBar_coord,
      wirtingerDelBar_conj_coord]; simp [z₀]
  have hval : bivectorJacobiator nonPoissonBivector f g h z₀ = -1 := by
    rw [bivectorJacobiator_def, hgh, hhf, hfg]
    simp only [bivectorBracket_def, Fin.sum_univ_two, nonPoissonBivector_apply,
      wirtingerDel_const, wirtingerDelBar_const, wirtingerDel_coord, wirtingerDelBar_coord,
      hdelBar, h]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Quantified refutation of Theorem 3.1(3) on $\mathbb{C}^2$ (even for globally smooth, real,
non-degenerate $(1,1)$-bivectors). -/
theorem theorem_3_1_refuted :
    ¬ ∀ (π : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ j k, ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ π z j k)) →
      (∀ z, (π z)ᴴ = -π z) →
      (∀ z, (π z).det ≠ 0) →
      ∀ (f g h : (Fin 2 → ℂ) → ℂ),
        ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ (⊤ : ℕ∞) h →
        ∀ z, bivectorJacobiator π f g h z = 0 := by
  intro hall
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 2 → ℂ ↦ z 0) := (coordProjR (0 : Fin 2)).contDiff
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 2 → ℂ ↦ star (z 0)) :=
    Complex.conjCLE.contDiff.comp hf
  have hh : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 2 → ℂ ↦ z 1) := (coordProjR (1 : Fin 2)).contDiff
  exact theorem_3_1_jacobi_false.2 (hall nonPoissonBivector nonPoissonBivector_smooth
    nonPoissonBivector_skewHermitian nonPoissonBivector_det_ne_zero _ _ _ hf hg hh ![0, 1])

/-- **Positive Theorem 3.1(3) in complex dimension 1**: every differentiable $(1,1)$-bivector
field on $\mathbb{C}^1$ satisfies the Jacobi identity on $C^2$ functions. -/
theorem bivectorJacobiator_eq_zero_dim_one
    (π : (Fin 1 → ℂ) → Matrix (Fin 1) (Fin 1) ℂ)
    {f g h : (Fin 1 → ℂ) → ℂ} {z : Fin 1 → ℂ}
    (hπ : DifferentiableAt ℝ (fun w ↦ π w 0 0) z)
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (hh : ContDiffAt ℝ 2 h z) :
    bivectorJacobiator π f g h z = 0 := by
  have hexp : ∀ {u v : (Fin 1 → ℂ) → ℂ}, ContDiffAt ℝ 2 u z → ContDiffAt ℝ 2 v z →
      wirtingerDel (bivectorBracket π u v) 0 z =
        π z 0 0 * (wirtingerDel u 0 z * wirtingerDel (wirtingerDelBar v 0) 0 z +
          wirtingerDel (wirtingerDel u 0) 0 z * wirtingerDelBar v 0 z -
          (wirtingerDelBar u 0 z * wirtingerDel (wirtingerDel v 0) 0 z +
            wirtingerDel (wirtingerDelBar u 0) 0 z * wirtingerDel v 0 z)) +
        wirtingerDel (fun w ↦ π w 0 0) 0 z *
          (wirtingerDel u 0 z * wirtingerDelBar v 0 z -
            wirtingerDelBar u 0 z * wirtingerDel v 0 z) ∧
      wirtingerDelBar (bivectorBracket π u v) 0 z =
        π z 0 0 * (wirtingerDel u 0 z * wirtingerDelBar (wirtingerDelBar v 0) 0 z +
          wirtingerDelBar (wirtingerDel u 0) 0 z * wirtingerDelBar v 0 z -
          (wirtingerDelBar u 0 z * wirtingerDelBar (wirtingerDel v 0) 0 z +
            wirtingerDelBar (wirtingerDelBar u 0) 0 z * wirtingerDel v 0 z)) +
        wirtingerDelBar (fun w ↦ π w 0 0) 0 z *
          (wirtingerDel u 0 z * wirtingerDelBar v 0 z -
            wirtingerDelBar u 0 z * wirtingerDel v 0 z) := by
    intro u v hu hv
    have du := differentiableAt_wirtingerDel hu 0; have dbu := differentiableAt_wirtingerDelBar hu 0
    have dv := differentiableAt_wirtingerDel hv 0; have dbv := differentiableAt_wirtingerDelBar hv 0
    rw [show bivectorBracket π u v = fun w ↦
        π w 0 0 * (wirtingerDel u 0 w * wirtingerDelBar v 0 w -
          wirtingerDelBar u 0 w * wirtingerDel v 0 w)
      from funext fun w ↦ by simp [bivectorBracket_def]]
    exact ⟨by rw [wirtingerDel_mul hπ ((du.fun_mul dbv).fun_sub (dbu.fun_mul dv)),
        wirtingerDel_sub (du.fun_mul dbv) (dbu.fun_mul dv),
        wirtingerDel_mul du dbv, wirtingerDel_mul dbu dv],
      by rw [wirtingerDelBar_mul hπ ((du.fun_mul dbv).fun_sub (dbu.fun_mul dv)),
        wirtingerDelBar_sub (du.fun_mul dbv) (dbu.fun_mul dv),
        wirtingerDelBar_mul du dbv, wirtingerDelBar_mul dbu dv]⟩
  rw [bivectorJacobiator_def]
  simp only [bivectorBracket_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    (hexp hg hh).1, (hexp hg hh).2, (hexp hh hf).1, (hexp hh hf).2,
    (hexp hf hg).1, (hexp hf hg).2,
    wirtingerDel_wirtingerDelBar_comm hf 0 0, wirtingerDel_wirtingerDelBar_comm hg 0 0,
    wirtingerDel_wirtingerDelBar_comm hh 0 0]
  ring

private lemma bivectorBracket_const_nested {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    {f g h : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hg : ContDiffAt ℝ 2 g z) (hh : ContDiffAt ℝ 2 h z) :
    bivectorBracket (fun _ ↦ P) f (bivectorBracket (fun _ ↦ P) g h) z =
      ∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, P j k * P p q *
        (wirtingerDel f j z *
            (wirtingerDel g p z * wirtingerDelBar (wirtingerDelBar h q) k z +
              wirtingerDelBar (wirtingerDel g p) k z * wirtingerDelBar h q z -
              (wirtingerDelBar g q z * wirtingerDelBar (wirtingerDel h p) k z +
                wirtingerDelBar (wirtingerDelBar g q) k z * wirtingerDel h p z)) -
          wirtingerDelBar f k z *
            (wirtingerDel g p z * wirtingerDel (wirtingerDelBar h q) j z +
              wirtingerDel (wirtingerDel g p) j z * wirtingerDelBar h q z -
              (wirtingerDelBar g q z * wirtingerDel (wirtingerDel h p) j z +
                wirtingerDel (wirtingerDelBar g q) j z * wirtingerDel h p z))) := by
  have hd : ∀ p q : Fin n, DifferentiableAt ℝ (fun w ↦
      P p q * (wirtingerDel g p w * wirtingerDelBar h q w -
        wirtingerDelBar g q w * wirtingerDel h p w)) z := fun p q ↦
    (((differentiableAt_wirtingerDel hg p).fun_mul (differentiableAt_wirtingerDelBar hh q)).fun_sub
      ((differentiableAt_wirtingerDelBar hg q).fun_mul
        (differentiableAt_wirtingerDel hh p))).const_mul (P p q)
  have hbr : bivectorBracket (fun _ ↦ P) g h = fun w ↦ ∑ p : Fin n, ∑ q : Fin n,
      P p q * (wirtingerDel g p w * wirtingerDelBar h q w -
        wirtingerDelBar g q w * wirtingerDel h p w) := funext (bivectorBracket_def _ g h)
  rw [bivectorBracket_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hbr, wirtingerDel_sum Finset.univ _ (fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦ hd p q),
    wirtingerDelBar_sum Finset.univ _ (fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦ hd p q)]
  have h1 : ∀ p, wirtingerDel (fun w ↦ ∑ q : Fin n, P p q *
      (wirtingerDel g p w * wirtingerDelBar h q w - wirtingerDelBar g q w * wirtingerDel h p w))
      j z = ∑ q : Fin n, P p q *
      (wirtingerDel g p z * wirtingerDel (wirtingerDelBar h q) j z +
        wirtingerDel (wirtingerDel g p) j z * wirtingerDelBar h q z -
        (wirtingerDelBar g q z * wirtingerDel (wirtingerDel h p) j z +
          wirtingerDel (wirtingerDelBar g q) j z * wirtingerDel h p z)) := fun p ↦ by
    rw [wirtingerDel_sum Finset.univ _ (fun q _ ↦ hd p q)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have dg := differentiableAt_wirtingerDel hg p; have dbg := differentiableAt_wirtingerDelBar hg q
    have dh := differentiableAt_wirtingerDel hh p; have dbh := differentiableAt_wirtingerDelBar hh q
    rw [wirtingerDel_smul, wirtingerDel_sub (dg.fun_mul dbh) (dbg.fun_mul dh),
      wirtingerDel_mul dg dbh, wirtingerDel_mul dbg dh]
  have h2 : ∀ p, wirtingerDelBar (fun w ↦ ∑ q : Fin n, P p q *
      (wirtingerDel g p w * wirtingerDelBar h q w - wirtingerDelBar g q w * wirtingerDel h p w))
      k z = ∑ q : Fin n, P p q *
      (wirtingerDel g p z * wirtingerDelBar (wirtingerDelBar h q) k z +
        wirtingerDelBar (wirtingerDel g p) k z * wirtingerDelBar h q z -
        (wirtingerDelBar g q z * wirtingerDelBar (wirtingerDel h p) k z +
          wirtingerDelBar (wirtingerDelBar g q) k z * wirtingerDel h p z)) := fun p ↦ by
    rw [wirtingerDelBar_sum Finset.univ _ (fun q _ ↦ hd p q)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have dg := differentiableAt_wirtingerDel hg p; have dbg := differentiableAt_wirtingerDelBar hg q
    have dh := differentiableAt_wirtingerDel hh p; have dbh := differentiableAt_wirtingerDelBar hh q
    rw [wirtingerDelBar_smul, wirtingerDelBar_sub (dg.fun_mul dbh) (dbg.fun_mul dh),
      wirtingerDelBar_mul dg dbh, wirtingerDelBar_mul dbg dh]
  simp only [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Positive Theorem 3.1(3) for constant bivectors**: every constant $(1,1)$-bivector
field on $\mathbb{C}^n$ satisfies the Jacobi identity on $C^2$ functions. -/
theorem bivectorJacobiator_eq_zero_of_const {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    {f g h : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (hh : ContDiffAt ℝ 2 h z) :
    bivectorJacobiator (fun _ ↦ P) f g h z = 0 := by
  let A (u v w : (Fin n → ℂ) → ℂ) (j k p q : Fin n) : ℂ := P j k * P p q *
    (wirtingerDel u j z * (wirtingerDelBar (wirtingerDel v p) k z * wirtingerDelBar w q z -
        wirtingerDelBar (wirtingerDelBar v q) k z * wirtingerDel w p z) -
      wirtingerDelBar u k z * (wirtingerDel (wirtingerDel v p) j z * wirtingerDelBar w q z -
        wirtingerDel (wirtingerDelBar v q) j z * wirtingerDel w p z))
  let B (u v w : (Fin n → ℂ) → ℂ) (j k p q : Fin n) : ℂ := P j k * P p q *
    (wirtingerDel u j z * (wirtingerDel v p z * wirtingerDelBar (wirtingerDelBar w q) k z -
        wirtingerDelBar v q z * wirtingerDelBar (wirtingerDel w p) k z) -
      wirtingerDelBar u k z * (wirtingerDel v p z * wirtingerDel (wirtingerDelBar w q) j z -
        wirtingerDelBar v q z * wirtingerDel (wirtingerDel w p) j z))
  have hsplit : ∀ {u v w : (Fin n → ℂ) → ℂ}, ContDiffAt ℝ 2 v z → ContDiffAt ℝ 2 w z →
      bivectorBracket (fun _ ↦ P) u (bivectorBracket (fun _ ↦ P) v w) z =
        (∑ j, ∑ k, ∑ p, ∑ q, A u v w j k p q) + (∑ j, ∑ k, ∑ p, ∑ q, B u v w j k p q) := by
    intro u v w hv hw
    rw [bivectorBracket_const_nested P hv hw]
    simp only [← Finset.sum_add_distrib, A, B]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcancel : ∀ {u v w : (Fin n → ℂ) → ℂ}, ContDiffAt ℝ 2 v z →
      (∑ j, ∑ k, ∑ p, ∑ q, A u v w j k p q) + (∑ j, ∑ k, ∑ p, ∑ q, B w u v j k p q) = 0 := by
    intro u v w hv
    have hsw : (∑ j, ∑ k, ∑ p, ∑ q, B w u v j k p q) = ∑ j, ∑ k, ∑ p, ∑ q, B w u v p q j k := by
      calc _ = ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n, B w u v a.1 a.2 b.1 b.2 := by
              simp [Fintype.sum_prod_type]
        _ = ∑ b : Fin n × Fin n, ∑ a : Fin n × Fin n, B w u v a.1 a.2 b.1 b.2 := Finset.sum_comm
        _ = _ := by simp [Fintype.sum_prod_type]
    rw [hsw]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦
      Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    dsimp only [A, B]
    rw [wirtingerDel_wirtingerDel_comm hv p j, wirtingerDelBar_wirtingerDelBar_comm hv q k,
      wirtingerDel_wirtingerDelBar_comm hv q j, wirtingerDel_wirtingerDelBar_comm hv k p]
    ring
  rw [bivectorJacobiator_def, hsplit hg hh, hsplit hh hf, hsplit hf hg]
  linear_combination hcancel (u := f) (w := h) hg + hcancel (u := g) (w := f) hh +
    hcancel (u := h) (w := g) hf

/-! ### 4. Proposition 3.1: Real $(1,1)$-Bivectors, Refutation & Sharp Skew-Hermitian Repair -/

/-- Complex conjugate of a $(1,1)$-bivector field: $\overline{\pi}(z) = -\pi(z)^H$. -/
def bivectorConj {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ := -(π z)ᴴ

/-- Explicit formula for `bivectorConj`. -/
@[simp]
theorem bivectorConj_apply {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    bivectorConj π z = -(π z)ᴴ := by rw [bivectorConj]

/-- Conjugating the bracket evaluates `bivectorConj π` on the conjugated functions. -/
theorem star_bivectorBracket {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (f g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    star (bivectorBracket π f g z) =
      bivectorBracket (bivectorConj π) (fun w ↦ star (f w)) (fun w ↦ star (g w)) z := by
  simp only [bivectorBracket_def, bivectorConj_apply, star_sum, star_mul', star_sub,
    ← wirtingerDel_conj, ← wirtingerDelBar_conj, Matrix.neg_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A $(1,1)$-bivector field is real if $\overline{\pi} = \pi$. -/
def IsRealBivector {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ z, bivectorConj π z = π z

/-- Unfolding lemma for `IsRealBivector`. -/
theorem isRealBivector_iff {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) :
    IsRealBivector π ↔ ∀ z, -(π z)ᴴ = π z := Iff.rfl

/-- **Sharp repair of Proposition 3.1**: a $(1,1)$-bivector field is real iff its coefficient matrix
is skew-Hermitian ($\pi(z)^H = -\pi(z)$) everywhere. -/
theorem isRealBivector_iff_skewHermitian {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) :
    IsRealBivector π ↔ ∀ z, (π z)ᴴ = -(π z) :=
  ⟨fun h z ↦ by simpa using congrArg Neg.neg (h z), fun h z ↦ by simp [bivectorConj_apply, h z]⟩

/-- `nonPoissonBivector` is a real $(1,1)$-bivector on $\mathbb{C}^2$. -/
theorem nonPoissonBivector_isReal : IsRealBivector nonPoissonBivector :=
  (isRealBivector_iff_skewHermitian nonPoissonBivector).2 nonPoissonBivector_skewHermitian

/-- Entrywise characterization of `IsRealBivector`: $\overline{\pi_{jk}(z)} = -\pi_{kj}(z)$. -/
theorem isRealBivector_iff_entries {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) :
    IsRealBivector π ↔ ∀ z j k, star (π z j k) = -π z k j := by
  rw [isRealBivector_iff_skewHermitian]
  exact ⟨fun h z j k ↦ by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (h z) k) j,
    fun h z ↦ Matrix.ext fun j k ↦ by simpa [Matrix.conjTranspose_apply] using h z k j⟩

/-- **Refutation of Proposition 3.1**: for every $n \ge 1$, $\pi(z) = I_n$ is $C^\infty$,
Hermitian (positive definite), and satisfies Jacobi, yet is NOT a real $(1,1)$-bivector. -/
theorem prop_3_1_hermitian_not_real {n : ℕ} (hn : 0 < n) :
    let π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℂ)
    (∀ z, (π z).IsHermitian) ∧ (∀ z, (π z).PosDef) ∧
      (∀ j k, ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ π z j k)) ∧
      (∀ f g h z, ContDiffAt ℝ 2 f z → ContDiffAt ℝ 2 g z → ContDiffAt ℝ 2 h z →
        bivectorJacobiator π f g h z = 0) ∧ ¬ IsRealBivector π := by
  intro π
  refine ⟨fun _ ↦ Matrix.isHermitian_one, fun _ ↦ Matrix.PosDef.one, fun _ _ ↦ contDiff_const,
    fun f g h z hf hg hh ↦ bivectorJacobiator_eq_zero_of_const 1 hf hg hh, fun hreal ↦ ?_⟩
  have h0 := (isRealBivector_iff_entries π).1 hreal 0 ⟨0, hn⟩ ⟨0, hn⟩; norm_num [π] at h0

/-! ### 5. Split Vector Fields, Example 3.1, Theorem 3.2 & Corollary 3.1 -/

/-- Action of a split vector field $X = \sum_j X^{\mathrm{hol}}_j \partial_{z_j} +
\sum_k X^{\mathrm{anti}}_k \partial_{\bar z_k}$ as a derivation on functions on $\mathbb{C}^n$. -/
noncomputable def splitVecDeriv {n : ℕ} (X_hol X_anti : (Fin n → ℂ) → (Fin n → ℂ))
    (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, X_hol z j * wirtingerDel f j z +
    ∑ k : Fin n, X_anti z k * wirtingerDelBar f k z

/-- Explicit formula for `splitVecDeriv`. -/
theorem splitVecDeriv_def {n : ℕ} (X_hol X_anti : (Fin n → ℂ) → (Fin n → ℂ))
    (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    splitVecDeriv X_hol X_anti f z =
      ∑ j : Fin n, X_hol z j * wirtingerDel f j z +
        ∑ k : Fin n, X_anti z k * wirtingerDelBar f k z := by rw [splitVecDeriv]

private lemma splitVecDeriv_smul {n : ℕ} (X_hol X_anti : (Fin n → ℂ) → (Fin n → ℂ))
    (c : ℂ) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    splitVecDeriv X_hol X_anti (fun w ↦ c * f w) z = c * splitVecDeriv X_hol X_anti f z := by
  simp only [splitVecDeriv_def, wirtingerDel_smul, wirtingerDelBar_smul, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma splitVecDeriv_sub {n : ℕ} (X_hol X_anti : (Fin n → ℂ) → (Fin n → ℂ))
    {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    splitVecDeriv X_hol X_anti (fun w ↦ f w - g w) z =
      splitVecDeriv X_hol X_anti f z - splitVecDeriv X_hol X_anti g z := by
  simp only [splitVecDeriv_def, wirtingerDel_sub hf hg, wirtingerDelBar_sub hf hg,
    mul_sub, Finset.sum_sub_distrib]; ring

private lemma splitVecDeriv_mul {n : ℕ} (X_hol X_anti : (Fin n → ℂ) → (Fin n → ℂ))
    {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    splitVecDeriv X_hol X_anti (fun w ↦ f w * g w) z =
      f z * splitVecDeriv X_hol X_anti g z + splitVecDeriv X_hol X_anti f z * g z := by
  have h1 : (∑ j : Fin n, X_hol z j * (f z * wirtingerDel g j z + wirtingerDel f j z * g z)) =
      f z * (∑ j : Fin n, X_hol z j * wirtingerDel g j z) +
        (∑ j : Fin n, X_hol z j * wirtingerDel f j z) * g z := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ k : Fin n,
      X_anti z k * (f z * wirtingerDelBar g k z + wirtingerDelBar f k z * g z)) =
      f z * (∑ k : Fin n, X_anti z k * wirtingerDelBar g k z) +
        (∑ k : Fin n, X_anti z k * wirtingerDelBar f k z) * g z := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [splitVecDeriv_def, wirtingerDel_mul hf hg, wirtingerDelBar_mul hf hg, h1, h2]; ring

private lemma splitVecDeriv_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (X_hol X_anti : (Fin n → ℂ) → (Fin n → ℂ)) (f : ι → (Fin n → ℂ) → ℂ) {z : Fin n → ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    splitVecDeriv X_hol X_anti (fun w ↦ ∑ i ∈ s, f i w) z =
      ∑ i ∈ s, splitVecDeriv X_hol X_anti (f i) z := by
  simp only [splitVecDeriv_def, wirtingerDel_sum s f hf, wirtingerDelBar_sum s f hf,
    Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := s)]

/-- The $(1,1)$-bivector of Example 3.1:
$\pi(z) = 2i \sum_{j,k} z_j \bar z_k \partial_{z_j} \wedge \partial_{\bar z_k}$. -/
def example31Bivector (n : ℕ) (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ 2 * Complex.I * z j * star (z k)

/-- Entrywise formula for `example31Bivector`. -/
@[simp]
theorem example31Bivector_apply (n : ℕ) (z : Fin n → ℂ) (j k : Fin n) :
    example31Bivector n z j k = 2 * Complex.I * z j * star (z k) := by
  rw [example31Bivector]; rfl

/-- **Example 3.1 (reality)**: `example31Bivector n` is a real $(1,1)$-bivector. -/
theorem example31Bivector_isReal (n : ℕ) : IsRealBivector (example31Bivector n) := by
  rw [isRealBivector_iff_entries]
  intro z j k; simp [example31Bivector_apply]; ring

private noncomputable def eulerDel {n : ℕ} (f : (Fin n → ℂ) → ℂ) : (Fin n → ℂ) → ℂ :=
  splitVecDeriv id (fun _ ↦ 0) f

private noncomputable def eulerDelBar {n : ℕ} (f : (Fin n → ℂ) → ℂ) : (Fin n → ℂ) → ℂ :=
  splitVecDeriv (fun _ ↦ 0) (fun z k ↦ star (z k)) f

private lemma eulerDel_eulerDelBar_comm {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    eulerDel (eulerDelBar f) z = eulerDelBar (eulerDel f) z := by
  have hd_conj : ∀ k : Fin n, DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ star (w k)) z := fun k ↦
    Complex.conjCLE.differentiableAt.comp z (coordProjR k).differentiableAt
  have hd_coord : ∀ j : Fin n, DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ w j) z := fun j ↦
    (coordProjR j).differentiableAt
  have he : eulerDel f = fun w ↦ ∑ j : Fin n, w j * wirtingerDel f j w :=
    funext fun w ↦ by simp [eulerDel, splitVecDeriv_def]
  have heb : eulerDelBar f = fun w ↦ ∑ k : Fin n, star (w k) * wirtingerDelBar f k w :=
    funext fun w ↦ by simp [eulerDelBar, splitVecDeriv_def]
  calc
    eulerDel (eulerDelBar f) z
        = ∑ j : Fin n, ∑ k : Fin n,
            z j * star (z k) * wirtingerDel (wirtingerDelBar f k) j z := by
          simp only [eulerDel, splitVecDeriv_def, id_eq, Pi.zero_apply, zero_mul,
            Finset.sum_const_zero, add_zero, heb]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [wirtingerDel_sum Finset.univ _
            (fun k _ ↦ (hd_conj k).fun_mul (differentiableAt_wirtingerDelBar hf k)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [wirtingerDel_mul (hd_conj k) (differentiableAt_wirtingerDelBar hf k),
            wirtingerDel_conj_coord]; ring
    _ = ∑ k : Fin n, ∑ j : Fin n,
          star (z k) * z j * wirtingerDelBar (wirtingerDel f j) k z := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [wirtingerDel_wirtingerDelBar_comm hf k j]; ring
    _ = eulerDelBar (eulerDel f) z := by
          simp only [eulerDelBar, splitVecDeriv_def, Pi.zero_apply, zero_mul,
            Finset.sum_const_zero, zero_add, he]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [wirtingerDelBar_sum Finset.univ _
            (fun j _ ↦ (hd_coord j).fun_mul (differentiableAt_wirtingerDel hf j)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [wirtingerDelBar_mul (hd_coord j) (differentiableAt_wirtingerDel hf j),
            wirtingerDelBar_coord]; ring

private lemma bivectorBracket_example31 {n : ℕ} (f g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    bivectorBracket (example31Bivector n) f g z =
      2 * Complex.I * (eulerDel f z * eulerDelBar g z - eulerDelBar f z * eulerDel g z) := by
  have h1 : eulerDel f z * eulerDelBar g z =
      ∑ j : Fin n, ∑ k : Fin n,
        z j * star (z k) * (wirtingerDel f j z * wirtingerDelBar g k z) := by
    simp only [eulerDel, eulerDelBar, splitVecDeriv_def, id_eq, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : eulerDelBar f z * eulerDel g z =
      ∑ j : Fin n, ∑ k : Fin n,
        z j * star (z k) * (wirtingerDelBar f k z * wirtingerDel g j z) := by
    simp only [eulerDel, eulerDelBar, splitVecDeriv_def, id_eq, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [bivectorBracket_def, h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [example31Bivector_apply]; ring

/-- **Example 3.1 (Jacobi identity)**: `example31Bivector n` satisfies the Jacobi identity on all
$C^2$ functions on $\mathbb{C}^n$. -/
theorem example31Bivector_jacobi {n : ℕ} {f g h : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (hh : ContDiffAt ℝ 2 h z) :
    bivectorJacobiator (example31Bivector n) f g h z = 0 := by
  have hde : ∀ {u : (Fin n → ℂ) → ℂ}, ContDiffAt ℝ 2 u z →
      DifferentiableAt ℝ (eulerDel u) z ∧ DifferentiableAt ℝ (eulerDelBar u) z := fun {u} hu ↦
    ⟨by
      rw [show eulerDel u = fun w ↦ ∑ j : Fin n, w j * wirtingerDel u j w
        from funext fun w ↦ by simp [eulerDel, splitVecDeriv_def]]
      exact DifferentiableAt.fun_sum fun j _ ↦
        (coordProjR j).differentiableAt.fun_mul (differentiableAt_wirtingerDel hu j),
    by
      rw [show eulerDelBar u = fun w ↦ ∑ k : Fin n, star (w k) * wirtingerDelBar u k w
        from funext fun w ↦ by simp [eulerDelBar, splitVecDeriv_def]]
      exact DifferentiableAt.fun_sum fun k _ ↦
        (Complex.conjCLE.differentiableAt.comp z (coordProjR k).differentiableAt).fun_mul
          (differentiableAt_wirtingerDelBar hu k)⟩
  have hstep : ∀ {u v : (Fin n → ℂ) → ℂ}, ContDiffAt ℝ 2 u z → ContDiffAt ℝ 2 v z →
      eulerDel (bivectorBracket (example31Bivector n) u v) z =
        2 * Complex.I * (eulerDel u z * eulerDel (eulerDelBar v) z +
          eulerDel (eulerDel u) z * eulerDelBar v z -
          (eulerDelBar u z * eulerDel (eulerDel v) z +
            eulerDel (eulerDelBar u) z * eulerDel v z)) ∧
      eulerDelBar (bivectorBracket (example31Bivector n) u v) z =
        2 * Complex.I * (eulerDel u z * eulerDelBar (eulerDelBar v) z +
          eulerDelBar (eulerDel u) z * eulerDelBar v z -
          (eulerDelBar u z * eulerDelBar (eulerDel v) z +
            eulerDelBar (eulerDelBar u) z * eulerDel v z)) := by
    intro u v hu hv
    have ⟨du, dbu⟩ := hde hu; have ⟨dv, dbv⟩ := hde hv
    rw [show bivectorBracket (example31Bivector n) u v =
      fun w ↦ 2 * Complex.I * (eulerDel u w * eulerDelBar v w - eulerDelBar u w * eulerDel v w)
      from funext (bivectorBracket_example31 u v)]
    exact ⟨by
      change splitVecDeriv id (fun _ ↦ 0) (fun w ↦
        2 * Complex.I * (eulerDel u w * eulerDelBar v w - eulerDelBar u w * eulerDel v w)) z = _
      rw [splitVecDeriv_smul, splitVecDeriv_sub _ _ (du.fun_mul dbv) (dbu.fun_mul dv),
        splitVecDeriv_mul _ _ du dbv, splitVecDeriv_mul _ _ dbu dv]; rfl,
    by
      change splitVecDeriv (fun _ ↦ 0) (fun z k ↦ star (z k)) (fun w ↦
        2 * Complex.I * (eulerDel u w * eulerDelBar v w - eulerDelBar u w * eulerDel v w)) z = _
      rw [splitVecDeriv_smul, splitVecDeriv_sub _ _ (du.fun_mul dbv) (dbu.fun_mul dv),
        splitVecDeriv_mul _ _ du dbv, splitVecDeriv_mul _ _ dbu dv]; rfl⟩
  rw [bivectorJacobiator_def, bivectorBracket_example31, bivectorBracket_example31,
    bivectorBracket_example31, (hstep hg hh).1, (hstep hg hh).2, (hstep hh hf).1, (hstep hh hf).2,
    (hstep hf hg).1, (hstep hf hg).2,
    eulerDel_eulerDelBar_comm hf, eulerDel_eulerDelBar_comm hg, eulerDel_eulerDelBar_comm hh]
  ring

/-- Exact $(1,1)$-coefficient matrix of the Schouten bracket / Lie derivative $[X, \pi]$ for a
split vector field $X = (X_{\mathrm{hol}}, X_{\mathrm{anti}})$. -/
noncomputable def schoutenCoeff {n : ℕ} (X_hol X_anti : (Fin n → ℂ) → (Fin n → ℂ))
    (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦
    ∑ r : Fin n, (X_hol z r * wirtingerDel (fun w ↦ π w j k) r z -
        π z r k * wirtingerDel (fun w ↦ X_hol w j) r z) +
      ∑ s : Fin n, (X_anti z s * wirtingerDelBar (fun w ↦ π w j k) s z -
        π z j s * wirtingerDelBar (fun w ↦ X_anti w k) s z)

/-- Entrywise formula for `schoutenCoeff`. -/
@[simp]
theorem schoutenCoeff_apply {n : ℕ} (X_hol X_anti : (Fin n → ℂ) → (Fin n → ℂ))
    (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) (j k : Fin n) :
    schoutenCoeff X_hol X_anti π z j k =
      ∑ r : Fin n, (X_hol z r * wirtingerDel (fun w ↦ π w j k) r z -
          π z r k * wirtingerDel (fun w ↦ X_hol w j) r z) +
        ∑ s : Fin n, (X_anti z s * wirtingerDelBar (fun w ↦ π w j k) s z -
          π z j s * wirtingerDelBar (fun w ↦ X_anti w k) s z) := by
  rw [schoutenCoeff]; rfl

private lemma wirtingerDel_splitVecDeriv {n : ℕ} {X_hol X_anti : (Fin n → ℂ) → (Fin n → ℂ)}
    {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hXh : ∀ r, DifferentiableAt ℝ (fun w ↦ X_hol w r) z)
    (hXa : ∀ s, DifferentiableAt ℝ (fun w ↦ X_anti w s) z)
    (hXa_anti : ∀ s j, wirtingerDel (fun w ↦ X_anti w s) j z = 0)
    (hf : ContDiffAt ℝ 2 f z) (j : Fin n) :
    wirtingerDel (splitVecDeriv X_hol X_anti f) j z =
      splitVecDeriv X_hol X_anti (wirtingerDel f j) z +
        ∑ r : Fin n, wirtingerDel (fun w ↦ X_hol w r) j z * wirtingerDel f r z := by
  have hd1 : ∀ r, DifferentiableAt ℝ (fun w ↦ X_hol w r * wirtingerDel f r w) z := fun r ↦
    (hXh r).fun_mul (differentiableAt_wirtingerDel hf r)
  have hd2 : ∀ s, DifferentiableAt ℝ (fun w ↦ X_anti w s * wirtingerDelBar f s w) z := fun s ↦
    (hXa s).fun_mul (differentiableAt_wirtingerDelBar hf s)
  rw [show splitVecDeriv X_hol X_anti f = fun w ↦
      (∑ r : Fin n, X_hol w r * wirtingerDel f r w) +
        (∑ s : Fin n, X_anti w s * wirtingerDelBar f s w) from funext (splitVecDeriv_def _ _ f),
    wirtingerDel_add (DifferentiableAt.fun_sum fun r _ ↦ hd1 r)
      (DifferentiableAt.fun_sum fun s _ ↦ hd2 s),
    wirtingerDel_sum Finset.univ _ (fun r _ ↦ hd1 r),
    wirtingerDel_sum Finset.univ _ (fun s _ ↦ hd2 s), splitVecDeriv_def]
  have h1 : (∑ r : Fin n, wirtingerDel (fun w ↦ X_hol w r * wirtingerDel f r w) j z) =
      (∑ r : Fin n, X_hol z r * wirtingerDel (wirtingerDel f j) r z) +
        (∑ r : Fin n, wirtingerDel (fun w ↦ X_hol w r) j z * wirtingerDel f r z) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [wirtingerDel_mul (hXh r) (differentiableAt_wirtingerDel hf r),
        wirtingerDel_wirtingerDel_comm hf r j]
  have h2 : (∑ s : Fin n, wirtingerDel (fun w ↦ X_anti w s * wirtingerDelBar f s w) j z) =
      ∑ s : Fin n, X_anti z s * wirtingerDelBar (wirtingerDel f j) s z :=
    Finset.sum_congr rfl fun s _ ↦ by
      rw [wirtingerDel_mul (hXa s) (differentiableAt_wirtingerDelBar hf s),
        hXa_anti s j, wirtingerDel_wirtingerDelBar_comm hf s j]; ring
  rw [h1, h2]; ring

private lemma wirtingerDelBar_splitVecDeriv {n : ℕ} {X_hol X_anti : (Fin n → ℂ) → (Fin n → ℂ)}
    {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hXh : ∀ r, DifferentiableAt ℝ (fun w ↦ X_hol w r) z)
    (hXh_hol : ∀ r k, wirtingerDelBar (fun w ↦ X_hol w r) k z = 0)
    (hXa : ∀ s, DifferentiableAt ℝ (fun w ↦ X_anti w s) z)
    (hf : ContDiffAt ℝ 2 f z) (k : Fin n) :
    wirtingerDelBar (splitVecDeriv X_hol X_anti f) k z =
      splitVecDeriv X_hol X_anti (wirtingerDelBar f k) z +
        ∑ s : Fin n, wirtingerDelBar (fun w ↦ X_anti w s) k z * wirtingerDelBar f s z := by
  have hd1 : ∀ r, DifferentiableAt ℝ (fun w ↦ X_hol w r * wirtingerDel f r w) z := fun r ↦
    (hXh r).fun_mul (differentiableAt_wirtingerDel hf r)
  have hd2 : ∀ s, DifferentiableAt ℝ (fun w ↦ X_anti w s * wirtingerDelBar f s w) z := fun s ↦
    (hXa s).fun_mul (differentiableAt_wirtingerDelBar hf s)
  rw [show splitVecDeriv X_hol X_anti f = fun w ↦
      (∑ r : Fin n, X_hol w r * wirtingerDel f r w) +
        (∑ s : Fin n, X_anti w s * wirtingerDelBar f s w) from funext (splitVecDeriv_def _ _ f),
    wirtingerDelBar_add (DifferentiableAt.fun_sum fun r _ ↦ hd1 r)
      (DifferentiableAt.fun_sum fun s _ ↦ hd2 s),
    wirtingerDelBar_sum Finset.univ _ (fun r _ ↦ hd1 r),
    wirtingerDelBar_sum Finset.univ _ (fun s _ ↦ hd2 s), splitVecDeriv_def]
  have h1 : (∑ r : Fin n, wirtingerDelBar (fun w ↦ X_hol w r * wirtingerDel f r w) k z) =
      ∑ r : Fin n, X_hol z r * wirtingerDel (wirtingerDelBar f k) r z :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [wirtingerDelBar_mul (hXh r) (differentiableAt_wirtingerDel hf r),
        hXh_hol r k, wirtingerDel_wirtingerDelBar_comm hf k r]; ring
  have h2 : (∑ s : Fin n, wirtingerDelBar (fun w ↦ X_anti w s * wirtingerDelBar f s w) k z) =
      (∑ s : Fin n, X_anti z s * wirtingerDelBar (wirtingerDelBar f k) s z) +
        (∑ s : Fin n, wirtingerDelBar (fun w ↦ X_anti w s) k z * wirtingerDelBar f s z) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [wirtingerDelBar_mul (hXa s) (differentiableAt_wirtingerDelBar hf s),
        wirtingerDelBar_wirtingerDelBar_comm hf s k]
  rw [h1, h2]; ring

private lemma sum_triple_rot {n : ℕ} (F : Fin n → Fin n → Fin n → ℂ) :
    (∑ j : Fin n, ∑ k : Fin n, ∑ r : Fin n, F j k r) =
      ∑ r : Fin n, ∑ k : Fin n, ∑ j : Fin n, F j k r := by
  calc
    (∑ j, ∑ k, ∑ r, F j k r) = ∑ j, ∑ r, ∑ k, F j k r :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ r, ∑ j, ∑ k, F j k r := Finset.sum_comm
    _ = ∑ r, ∑ k, ∑ j, F j k r := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma bivectorBracket_splitVecDeriv_left {n : ℕ}
    {X_hol X_anti : (Fin n → ℂ) → (Fin n → ℂ)}
    {π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hXh : ∀ r, DifferentiableAt ℝ (fun w ↦ X_hol w r) z)
    (hXh_hol : ∀ r k, wirtingerDelBar (fun w ↦ X_hol w r) k z = 0)
    (hXa : ∀ s, DifferentiableAt ℝ (fun w ↦ X_anti w s) z)
    (hXa_anti : ∀ s j, wirtingerDel (fun w ↦ X_anti w s) j z = 0)
    (hf : ContDiffAt ℝ 2 f z) :
    bivectorBracket π (splitVecDeriv X_hol X_anti f) g z =
      ∑ j : Fin n, ∑ k : Fin n,
        (π z j k * (splitVecDeriv X_hol X_anti (wirtingerDel f j) z * wirtingerDelBar g k z -
            splitVecDeriv X_hol X_anti (wirtingerDelBar f k) z * wirtingerDel g j z) +
          (∑ r : Fin n, π z r k * wirtingerDel (fun w ↦ X_hol w j) r z) *
            (wirtingerDel f j z * wirtingerDelBar g k z) -
          (∑ s : Fin n, π z j s * wirtingerDelBar (fun w ↦ X_anti w k) s z) *
            (wirtingerDelBar f k z * wirtingerDel g j z)) := by
  rw [bivectorBracket_def]
  simp_rw [wirtingerDel_splitVecDeriv hXh hXa hXa_anti hf,
    wirtingerDelBar_splitVecDeriv hXh hXh_hol hXa hf]
  have hA : (∑ j : Fin n, ∑ k : Fin n, π z j k *
      ((splitVecDeriv X_hol X_anti (wirtingerDel f j) z +
          ∑ r : Fin n, wirtingerDel (fun w ↦ X_hol w r) j z * wirtingerDel f r z) *
          wirtingerDelBar g k z -
        (splitVecDeriv X_hol X_anti (wirtingerDelBar f k) z +
          ∑ s : Fin n, wirtingerDelBar (fun w ↦ X_anti w s) k z * wirtingerDelBar f s z) *
          wirtingerDel g j z)) =
      (∑ j : Fin n, ∑ k : Fin n, π z j k *
        (splitVecDeriv X_hol X_anti (wirtingerDel f j) z * wirtingerDelBar g k z -
          splitVecDeriv X_hol X_anti (wirtingerDelBar f k) z * wirtingerDel g j z)) +
      (∑ j : Fin n, ∑ k : Fin n, ∑ r : Fin n,
        π z j k * wirtingerDel (fun w ↦ X_hol w r) j z *
          (wirtingerDel f r z * wirtingerDelBar g k z)) -
      (∑ j : Fin n, ∑ k : Fin n, ∑ s : Fin n,
        π z j k * wirtingerDelBar (fun w ↦ X_anti w s) k z *
          (wirtingerDelBar f s z * wirtingerDel g j z)) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [add_mul, mul_sub, mul_add, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    ring
  rw [hA, sum_triple_rot (fun j k r ↦ π z j k * wirtingerDel (fun w ↦ X_hol w r) j z *
      (wirtingerDel f r z * wirtingerDelBar g k z)),
    show (∑ j : Fin n, ∑ k : Fin n, ∑ s : Fin n,
      π z j k * wirtingerDelBar (fun w ↦ X_anti w s) k z *
        (wirtingerDelBar f s z * wirtingerDel g j z)) =
      ∑ j : Fin n, ∑ k : Fin n, ∑ s : Fin n,
        π z j s * wirtingerDelBar (fun w ↦ X_anti w k) s z *
          (wirtingerDelBar f k z * wirtingerDel g j z)
      from Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- **Intrinsic Schouten / Lie derivative identity**: for holomorphic `X_hol`, antiholomorphic
`X_anti`, differentiable `π`, and `C²` functions `f, g`, the derivation defect
$X(\{f, g\}) - \{X(f), g\} - \{f, X(g)\}$ equals the $(1,1)$-bivector bracket of
`schoutenCoeff X_hol X_anti π`. -/
theorem lieDeriv_bivectorBracket {n : ℕ}
    {X_hol X_anti : (Fin n → ℂ) → (Fin n → ℂ)}
    {π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hXh : ∀ r, DifferentiableAt ℝ (fun w ↦ X_hol w r) z)
    (hXh_hol : ∀ r k, wirtingerDelBar (fun w ↦ X_hol w r) k z = 0)
    (hXa : ∀ s, DifferentiableAt ℝ (fun w ↦ X_anti w s) z)
    (hXa_anti : ∀ s j, wirtingerDel (fun w ↦ X_anti w s) j z = 0)
    (hπ : ∀ j k, DifferentiableAt ℝ (fun w ↦ π w j k) z)
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    splitVecDeriv X_hol X_anti (bivectorBracket π f g) z -
        bivectorBracket π (splitVecDeriv X_hol X_anti f) g z -
        bivectorBracket π f (splitVecDeriv X_hol X_anti g) z =
      bivectorBracket (schoutenCoeff X_hol X_anti π) f g z := by
  have hd_term : ∀ j k : Fin n, DifferentiableAt ℝ (fun w ↦
      π w j k * (wirtingerDel f j w * wirtingerDelBar g k w -
        wirtingerDelBar f k w * wirtingerDel g j w)) z := fun j k ↦
    (hπ j k).fun_mul (((differentiableAt_wirtingerDel hf j).fun_mul
      (differentiableAt_wirtingerDelBar hg k)).fun_sub
      ((differentiableAt_wirtingerDelBar hf k).fun_mul (differentiableAt_wirtingerDel hg j)))
  have hXbr : splitVecDeriv X_hol X_anti (bivectorBracket π f g) z =
      ∑ j : Fin n, ∑ k : Fin n,
        (splitVecDeriv X_hol X_anti (fun w ↦ π w j k) z *
            (wirtingerDel f j z * wirtingerDelBar g k z -
              wirtingerDelBar f k z * wirtingerDel g j z) +
          π z j k *
            (splitVecDeriv X_hol X_anti (wirtingerDel f j) z * wirtingerDelBar g k z +
              wirtingerDel f j z * splitVecDeriv X_hol X_anti (wirtingerDelBar g k) z -
              (splitVecDeriv X_hol X_anti (wirtingerDelBar f k) z * wirtingerDel g j z +
                wirtingerDelBar f k z * splitVecDeriv X_hol X_anti (wirtingerDel g j) z))) := by
    rw [show bivectorBracket π f g = fun w ↦ ∑ j : Fin n, ∑ k : Fin n,
        π w j k * (wirtingerDel f j w * wirtingerDelBar g k w -
          wirtingerDelBar f k w * wirtingerDel g j w) from funext (bivectorBracket_def π f g)]
    rw [splitVecDeriv_sum Finset.univ _ _ _
      (fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦ hd_term j k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [splitVecDeriv_sum Finset.univ _ _ _ (fun k _ ↦ hd_term j k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdf := differentiableAt_wirtingerDel hf j
    have hdbf := differentiableAt_wirtingerDelBar hf k
    have hdg := differentiableAt_wirtingerDel hg j
    have hdbg := differentiableAt_wirtingerDelBar hg k
    rw [splitVecDeriv_mul _ _ (hπ j k) ((hdf.fun_mul hdbg).fun_sub (hdbf.fun_mul hdg)),
      splitVecDeriv_sub _ _ (hdf.fun_mul hdbg) (hdbf.fun_mul hdg),
      splitVecDeriv_mul _ _ hdf hdbg, splitVecDeriv_mul _ _ hdbf hdg]
    ring
  rw [hXbr, bivectorBracket_splitVecDeriv_left hXh hXh_hol hXa hXa_anti hf,
    theorem_3_1_skew π f (splitVecDeriv X_hol X_anti g),
    bivectorBracket_splitVecDeriv_left hXh hXh_hol hXa hXa_anti hg,
    sub_neg_eq_add, bivectorBracket_def]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [schoutenCoeff_apply, splitVecDeriv_def, Finset.sum_sub_distrib]
  ring

/-- A split vector field `X = (X_hol, X_anti)` is a Poisson vector field for `π` on `U` if
`[X, π] = 0` on `U`. -/
def IsPoissonSplitVecField {n : ℕ} (X_hol X_anti : (Fin n → ℂ) → (Fin n → ℂ))
    (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (U : Set (Fin n → ℂ)) : Prop :=
  ∀ z ∈ U, schoutenCoeff X_hol X_anti π z = 0

/-- Unfolding lemma for `IsPoissonSplitVecField`. -/
theorem isPoissonSplitVecField_iff {n : ℕ} (X_hol X_anti : (Fin n → ℂ) → (Fin n → ℂ))
    (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (U : Set (Fin n → ℂ)) :
    IsPoissonSplitVecField X_hol X_anti π U ↔ ∀ z ∈ U, schoutenCoeff X_hol X_anti π z = 0 :=
  Iff.rfl

/-- Equation (3.5) of the paper:
$\partial_{z_j}(X_j / \pi_{jk}) + \partial_{\bar z_k}(\overline{X}_k / \pi_{jk}) = 0$ on $U$. -/
def SatisfiesPaperEq35 {n : ℕ} (X_hol X_anti : (Fin n → ℂ) → (Fin n → ℂ))
    (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (U : Set (Fin n → ℂ)) : Prop :=
  ∀ z ∈ U, ∀ j k : Fin n,
    wirtingerDel (fun w ↦ X_hol w j / π w j k) j z +
      wirtingerDelBar (fun w ↦ X_anti w k / π w j k) k z = 0

/-- Unfolding lemma for `SatisfiesPaperEq35`. -/
theorem satisfiesPaperEq35_iff {n : ℕ} (X_hol X_anti : (Fin n → ℂ) → (Fin n → ℂ))
    (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (U : Set (Fin n → ℂ)) :
    SatisfiesPaperEq35 X_hol X_anti π U ↔
      ∀ z ∈ U, ∀ j k : Fin n,
        wirtingerDel (fun w ↦ X_hol w j / π w j k) j z +
          wirtingerDelBar (fun w ↦ X_anti w k / π w j k) k z = 0 :=
  Iff.rfl

/-- Non-degenerate constant real $(1,1)$-Poisson bivector on $\mathbb{C}^2$ with all entries
nonvanishing, used to refute both directions of Theorem 3.2. -/
def thm32CounterexampleBivector : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![2 * Complex.I, Complex.I], ![Complex.I, 2 * Complex.I]]

/-- Entrywise formula for `thm32CounterexampleBivector`. -/
@[simp]
theorem thm32CounterexampleBivector_apply :
    thm32CounterexampleBivector = ![![2 * Complex.I, Complex.I], ![Complex.I, 2 * Complex.I]] := by
  rw [thm32CounterexampleBivector]

/-- `thm32CounterexampleBivector` defines a real, non-degenerate, nowhere-zero-entry, smooth
$(1,1)$-Poisson bivector on $\mathbb{C}^2$. -/
theorem thm32CounterexampleBivector_valid :
    let π : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ thm32CounterexampleBivector
    IsRealBivector π ∧
      thm32CounterexampleBivector.det ≠ 0 ∧
      (∀ j k, thm32CounterexampleBivector j k ≠ 0) ∧
      (∀ j k, ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ π z j k)) ∧
      (∀ f g h z, ContDiffAt ℝ 2 f z → ContDiffAt ℝ 2 g z → ContDiffAt ℝ 2 h z →
        bivectorJacobiator π f g h z = 0) := by
  intro π
  refine ⟨?_, ?_, ?_, fun _ _ ↦ contDiff_const,
    fun f g h z hf hg hh ↦ bivectorJacobiator_eq_zero_of_const _ hf hg hh⟩
  · rw [isRealBivector_iff_entries]
    intro _ j k; fin_cases j <;> fin_cases k <;> simp [π, thm32CounterexampleBivector_apply]
  · rw [Matrix.det_fin_two]
    simp only [thm32CounterexampleBivector_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h : 2 * Complex.I * (2 * Complex.I) - Complex.I * Complex.I = (-3 : ℂ) := by
      linear_combination 3 * Complex.I_sq
    rw [h]; norm_num
  · intro j k
    fin_cases j <;> fin_cases k <;> simp [thm32CounterexampleBivector_apply, Complex.I_ne_zero]

/-- **Refutation of Theorem 3.2 (both directions)** for $n = 2$: for `thm32CounterexampleBivector`,
there exist real split vector fields `(X_hol, X_anti)` (`X_hol` holomorphic, `X_anti`
antiholomorphic, `X_anti z = star (X_hol z)`) violating both directions of equation (3.5). -/
theorem theorem_3_2_both_directions_false :
    let π : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ thm32CounterexampleBivector
    (∃ X_hol X_anti : (Fin 2 → ℂ) → (Fin 2 → ℂ),
      (∀ j, Differentiable ℂ (fun w ↦ X_hol w j)) ∧
      (∀ k, Differentiable ℝ (fun w ↦ X_anti w k)) ∧
      (∀ k j z, wirtingerDel (fun w ↦ X_anti w k) j z = 0) ∧
      (∀ z j, X_anti z j = star (X_hol z j)) ∧
      SatisfiesPaperEq35 X_hol X_anti π Set.univ ∧
      ¬ IsPoissonSplitVecField X_hol X_anti π Set.univ) ∧
    (∃ X_hol X_anti : (Fin 2 → ℂ) → (Fin 2 → ℂ),
      (∀ j, Differentiable ℂ (fun w ↦ X_hol w j)) ∧
      (∀ k, Differentiable ℝ (fun w ↦ X_anti w k)) ∧
      (∀ k j z, wirtingerDel (fun w ↦ X_anti w k) j z = 0) ∧
      (∀ z j, X_anti z j = star (X_hol z j)) ∧
      IsPoissonSplitVecField X_hol X_anti π Set.univ ∧
      ¬ SatisfiesPaperEq35 X_hol X_anti π Set.univ) := by
  intro π
  have h0C : Differentiable ℂ (fun w : Fin 2 → ℂ ↦ w 0) := (coordProjC 0).differentiable
  have h1C : Differentiable ℂ (fun w : Fin 2 → ℂ ↦ w 1) := (coordProjC 1).differentiable
  have h0R : Differentiable ℝ (fun w : Fin 2 → ℂ ↦ w 0) := (coordProjR 0).differentiable
  have h1R : Differentiable ℝ (fun w : Fin 2 → ℂ ↦ w 1) := (coordProjR 1).differentiable
  have mkAnti : ∀ (Xh : (Fin 2 → ℂ) → (Fin 2 → ℂ)),
      (∀ j, Differentiable ℂ (fun w ↦ Xh w j)) →
      let Xa := fun z j ↦ star (Xh z j)
      (∀ k, Differentiable ℝ (fun w ↦ Xa w k)) ∧
      (∀ k j z, wirtingerDel (fun w ↦ Xa w k) j z = 0) ∧
      (∀ z j, Xa z j = star (Xh z j)) := by
    intro Xh hXh Xa
    refine ⟨fun k ↦ Complex.conjCLE.differentiable.comp ((hXh k).restrictScalars ℝ),
      fun k j z ↦ ?_, fun _ _ ↦ rfl⟩
    change wirtingerDel (fun w ↦ star (Xh w k)) j z = 0
    rw [wirtingerDel_conj, wirtingerDelBar_eq_zero_of_differentiableAt (hXh k z), star_zero]
  constructor
  · let Xh : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z ↦ ![z 1, 0]
    let Xa : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z j ↦ star (Xh z j)
    have hXh : ∀ j, Differentiable ℂ (fun w ↦ Xh w j) := fun j ↦ by
      fin_cases j
      · simpa [Xh] using h1C
      · simp [Xh]
    have ⟨hXaR, hXaAnti, hConj⟩ := mkAnti Xh hXh
    refine ⟨Xh, Xa, hXh, hXaR, hXaAnti, hConj, ?_, ?_⟩
    · intro z _ j k
      have hdiv_h : (fun w ↦ Xh w j / π w j k) = fun w ↦ (π z j k)⁻¹ * Xh w j :=
        funext fun w ↦ by simp [π, div_eq_inv_mul]
      have hdiv_a : (fun w ↦ Xa w k / π w j k) = fun w ↦ (π z j k)⁻¹ * star (Xh w k) :=
        funext fun w ↦ by simp [π, Xa, div_eq_inv_mul]
      rw [hdiv_h, hdiv_a, wirtingerDel_smul, wirtingerDelBar_smul, wirtingerDelBar_conj]
      fin_cases j <;> fin_cases k <;> simp [Xh]
    · intro hpois
      have h0 : schoutenCoeff Xh Xa π 0 0 0 = 0 :=
        congrFun (congrFun (hpois 0 (Set.mem_univ 0)) 0) 0
      rw [schoutenCoeff_apply] at h0
      simp only [Fin.sum_univ_two, π, thm32CounterexampleBivector_apply, Xa, wirtingerDelBar_conj,
        Xh, wirtingerDel_const, wirtingerDelBar_const, Matrix.cons_val_zero, Matrix.cons_val_one,
        wirtingerDel_coord] at h0
      norm_num at h0
  · let Xh : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z ↦ ![-z 0 + 2 * z 1, -2 * z 0 + z 1]
    let Xa : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z j ↦ star (Xh z j)
    have hXh : ∀ j, Differentiable ℂ (fun w ↦ Xh w j) := fun j ↦ by
      fin_cases j
      · simpa [Xh] using h0C.fun_neg.fun_add (h1C.const_mul 2)
      · simpa [Xh] using (h0C.const_mul (-2)).fun_add h1C
    have ⟨hXaR, hXaAnti, hConj⟩ := mkAnti Xh hXh
    have hXh_del : ∀ j r z, wirtingerDel (fun w ↦ Xh w j) r z =
        if j = 0 then (if r = 0 then -1 else 2) else (if r = 0 then -2 else 1) := fun j r z ↦ by
      fin_cases j
      · change wirtingerDel (fun w ↦ -w 0 + 2 * w 1) r z = if r = 0 then -1 else 2
        rw [wirtingerDel_add h0R.fun_neg.differentiableAt (h1R.const_mul 2).differentiableAt,
          wirtingerDel_neg, wirtingerDel_smul]; fin_cases r <;> simp
      · change wirtingerDel (fun w ↦ -2 * w 0 + w 1) r z = if r = 0 then -2 else 1
        rw [wirtingerDel_add (h0R.const_mul (-2)).differentiableAt h1R.differentiableAt,
          wirtingerDel_smul]; fin_cases r <;> simp
    refine ⟨Xh, Xa, hXh, hXaR, hXaAnti, hConj, ?_, ?_⟩
    · intro z _; ext j k
      rw [Matrix.zero_apply, schoutenCoeff_apply]
      simp only [Fin.sum_univ_two, π, thm32CounterexampleBivector_apply, Xa, wirtingerDelBar_conj,
        wirtingerDel_const, wirtingerDelBar_const, hXh_del]
      fin_cases j <;> fin_cases k <;> norm_num <;> ring
    · intro heq
      have h0 := heq 0 (Set.mem_univ 0) 0 0
      have hdiv_h : (fun w ↦ Xh w 0 / π w 0 0) = fun w ↦ (2 * Complex.I)⁻¹ * Xh w 0 :=
        funext fun w ↦ by
          simp only [π, thm32CounterexampleBivector_apply, Matrix.cons_val_zero, div_eq_inv_mul]
      have hdiv_a : (fun w ↦ Xa w 0 / π w 0 0) = fun w ↦ (2 * Complex.I)⁻¹ * star (Xh w 0) :=
        funext fun w ↦ by
          simp only [π, thm32CounterexampleBivector_apply, Xa, Matrix.cons_val_zero, div_eq_inv_mul]
      rw [hdiv_h, hdiv_a, wirtingerDel_smul, wirtingerDelBar_smul, wirtingerDelBar_conj,
        hXh_del] at h0
      simp only [↓reduceIte, star_neg, star_one] at h0
      have hval : (2 * Complex.I)⁻¹ * (-1 : ℂ) + (2 * Complex.I)⁻¹ * (-1 : ℂ) = Complex.I := by
        field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      rw [hval] at h0; exact Complex.I_ne_zero h0

/-- **Positive Theorem 3.2 in complex dimension 1**: for $n = 1$ and differentiable
nowhere-vanishing $\pi_{00}$ on $U$, a differentiable split vector field is Poisson on $U$ iff it
satisfies equation (3.5) on $U$. -/
theorem theorem_3_2_dim_one {X_hol X_anti : (Fin 1 → ℂ) → (Fin 1 → ℂ)}
    {π : (Fin 1 → ℂ) → Matrix (Fin 1) (Fin 1) ℂ} {U : Set (Fin 1 → ℂ)}
    (hπ_diff : ∀ z ∈ U, DifferentiableAt ℝ (fun w ↦ π w 0 0) z)
    (hπ_ne : ∀ z ∈ U, π z 0 0 ≠ 0) (hXh_diff : ∀ z ∈ U, DifferentiableAt ℝ (fun w ↦ X_hol w 0) z)
    (hXa_diff : ∀ z ∈ U, DifferentiableAt ℝ (fun w ↦ X_anti w 0) z) :
    IsPoissonSplitVecField X_hol X_anti π U ↔ SatisfiesPaperEq35 X_hol X_anti π U := by
  constructor
  · intro hpois z hz j k
    obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
    have h0 := congrFun (congrFun (hpois z hz) 0) 0
    simp only [schoutenCoeff_apply, Matrix.zero_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at h0
    rw [wirtingerDel_div (hXh_diff z hz) (hπ_diff z hz) (hπ_ne z hz),
      wirtingerDelBar_div (hXa_diff z hz) (hπ_diff z hz) (hπ_ne z hz), ← add_div, div_eq_zero_iff]
    exact Or.inl (by linear_combination -h0)
  · intro heq z hz; ext j k
    obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
    have h0 := heq z hz 0 0
    rw [wirtingerDel_div (hXh_diff z hz) (hπ_diff z hz) (hπ_ne z hz),
      wirtingerDelBar_div (hXa_diff z hz) (hπ_diff z hz) (hπ_ne z hz), ← add_div,
      div_eq_zero_iff] at h0
    have hnum := h0.resolve_right (pow_ne_zero 2 (hπ_ne z hz))
    simp only [schoutenCoeff_apply, Matrix.zero_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    linear_combination -hnum

/-- **Positive Corollary 3.1 in complex dimension 1 (holomorphic case)**: if $X_0(z) = f(z)
\pi_{00}(z)$ with $f$ antiholomorphic ($\partial_{z_0} f = 0$), then $X = X_0 \partial_{z_0}$ is a
Poisson vector field on $U$. -/
theorem cor_3_1_dim_one {f : (Fin 1 → ℂ) → ℂ}
    {π : (Fin 1 → ℂ) → Matrix (Fin 1) (Fin 1) ℂ} {U : Set (Fin 1 → ℂ)}
    (hf_diff : ∀ z ∈ U, DifferentiableAt ℝ f z) (hf_anti : ∀ z ∈ U, wirtingerDel f 0 z = 0)
    (hπ_diff : ∀ z ∈ U, DifferentiableAt ℝ (fun w ↦ π w 0 0) z) :
    IsPoissonSplitVecField (fun w ↦ ![f w * π w 0 0]) (fun _ ↦ 0) π U := by
  intro z hz; ext j k
  obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
  simp only [schoutenCoeff_apply, Matrix.zero_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.cons_val_zero, Pi.zero_apply, zero_mul, wirtingerDelBar_const,
    mul_zero, sub_self, add_zero]
  rw [wirtingerDel_mul (hf_diff z hz) (hπ_diff z hz), hf_anti z hz]; ring

/-- **Positive Corollary 3.1 in complex dimension 1 (antiholomorphic case)**: if
$\overline{X}_0(z) = g(z) \pi_{00}(z)$ with $g$ holomorphic ($\partial_{\bar z_0} g = 0$), then
$X = \overline{X}_0 \partial_{\bar z_0}$ is a Poisson vector field on $U$. -/
theorem cor_3_1_dim_one_anti {g : (Fin 1 → ℂ) → ℂ}
    {π : (Fin 1 → ℂ) → Matrix (Fin 1) (Fin 1) ℂ} {U : Set (Fin 1 → ℂ)}
    (hg_diff : ∀ z ∈ U, DifferentiableAt ℝ g z) (hg_hol : ∀ z ∈ U, wirtingerDelBar g 0 z = 0)
    (hπ_diff : ∀ z ∈ U, DifferentiableAt ℝ (fun w ↦ π w 0 0) z) :
    IsPoissonSplitVecField (fun _ ↦ 0) (fun w ↦ ![g w * π w 0 0]) π U := by
  intro z hz; ext j k
  obtain rfl := Subsingleton.elim j 0; obtain rfl := Subsingleton.elim k 0
  simp only [schoutenCoeff_apply, Matrix.zero_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.cons_val_zero, Pi.zero_apply, zero_mul, wirtingerDel_const,
    mul_zero, sub_self, zero_add]
  rw [wirtingerDelBar_mul (hg_diff z hz) (hπ_diff z hz), hg_hol z hz]; ring

/-! ### 6. Proposition 3.2: Coordinate-Free $J$-Invariance of $(1,1)$-Bivectors -/

/-- Standard complex structure $J : \mathbb{C}^n \to_{\mathbb{R}} \mathbb{C}^n$, $J(v) = i v$. -/
noncomputable def complexStructure (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  (Complex.I • ContinuousLinearMap.id ℂ (Fin n → ℂ)).restrictScalars ℝ

/-- Action of `complexStructure n` on a vector: $J(v) = i v$. -/
@[simp] theorem complexStructure_apply {n : ℕ} (v : Fin n → ℂ) :
    complexStructure n v = Complex.I • v := by rw [complexStructure]; rfl

/-- Almost complex structure identity $J^2 = -\mathrm{Id}$. -/
theorem complexStructure_sq (n : ℕ) :
    (complexStructure n).comp (complexStructure n) = -ContinuousLinearMap.id ℝ (Fin n → ℂ) := by
  ext v k
  simp only [comp_apply, complexStructure_apply, Pi.smul_apply, smul_eq_mul, neg_apply, id_apply,
    Pi.neg_apply]
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- Pairing of an $\mathbb{R}$-linear 1-form $\alpha$ with $\partial_{z_j}$. -/
noncomputable def delEval {n : ℕ} (α : (Fin n → ℂ) →L[ℝ] ℂ) (j : Fin n) : ℂ :=
  (2 : ℂ)⁻¹ * (α (Pi.single j (1 : ℂ)) - Complex.I * α (Pi.single j Complex.I))

/-- Pairing of an $\mathbb{R}$-linear 1-form $\alpha$ with $\partial_{\bar z_k}$. -/
noncomputable def delBarEval {n : ℕ} (α : (Fin n → ℂ) →L[ℝ] ℂ) (k : Fin n) : ℂ :=
  (2 : ℂ)⁻¹ * (α (Pi.single k (1 : ℂ)) + Complex.I * α (Pi.single k Complex.I))

/-- Explicit formula for `delEval`. -/
theorem delEval_def {n : ℕ} (α : (Fin n → ℂ) →L[ℝ] ℂ) (j : Fin n) :
    delEval α j =
      (2 : ℂ)⁻¹ * (α (Pi.single j (1 : ℂ)) - Complex.I * α (Pi.single j Complex.I)) := by
  rw [delEval]

/-- Explicit formula for `delBarEval`. -/
theorem delBarEval_def {n : ℕ} (α : (Fin n → ℂ) →L[ℝ] ℂ) (k : Fin n) :
    delBarEval α k =
      (2 : ℂ)⁻¹ * (α (Pi.single k (1 : ℂ)) + Complex.I * α (Pi.single k Complex.I)) := by
  rw [delBarEval]

private lemma complexStructure_pi_single_I {n : ℕ} (j : Fin n) :
    complexStructure n (Pi.single j Complex.I) = -Pi.single j (1 : ℂ) := by
  ext k; by_cases hk : k = j
  · subst hk; simp [Complex.I_mul_I]
  · simp [Pi.single_eq_of_ne hk]

/-- Eigenvalue equation $J(\partial_{z_j}) = i \partial_{z_j}$ evaluated on any 1-form $\alpha$. -/
@[simp] theorem delEval_comp_complexStructure {n : ℕ} (α : (Fin n → ℂ) →L[ℝ] ℂ) (j : Fin n) :
    delEval (α.comp (complexStructure n)) j = Complex.I * delEval α j := by
  have h1 : complexStructure n (Pi.single j (1 : ℂ)) = Pi.single j Complex.I := by
    simpa [complexStructure_apply] using smul_pi_single_I j
  rw [delEval_def, delEval_def]
  simp only [comp_apply, h1, complexStructure_pi_single_I, map_neg]
  linear_combination (2 : ℂ)⁻¹ * α (Pi.single j Complex.I) * Complex.I_sq

/-- Eigenvalue equation $J(\partial_{\bar z_k}) = -i \partial_{\bar z_k}$ on any 1-form. -/
@[simp] theorem delBarEval_comp_complexStructure {n : ℕ} (α : (Fin n → ℂ) →L[ℝ] ℂ) (k : Fin n) :
    delBarEval (α.comp (complexStructure n)) k = -Complex.I * delBarEval α k := by
  have h1 : complexStructure n (Pi.single k (1 : ℂ)) = Pi.single k Complex.I := by
    simpa [complexStructure_apply] using smul_pi_single_I k
  rw [delBarEval_def, delBarEval_def]
  simp only [comp_apply, h1, complexStructure_pi_single_I, map_neg]
  linear_combination (2 : ℂ)⁻¹ * α (Pi.single k Complex.I) * Complex.I_sq

/-- Evaluation of a $(1,1)$-bivector $\pi$ at $z$ as an alternating bilinear form on complexified
cotangent vectors $\alpha, \beta : \mathbb{C}^n \to_{\mathbb{R}} \mathbb{C}$. -/
noncomputable def bivectorForm {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) (α β : (Fin n → ℂ) →L[ℝ] ℂ) : ℂ :=
  ∑ j : Fin n, ∑ k : Fin n,
    π z j k * (delEval α j * delBarEval β k - delBarEval α k * delEval β j)

/-- Explicit formula for `bivectorForm`. -/
theorem bivectorForm_def {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) (α β : (Fin n → ℂ) →L[ℝ] ℂ) :
    bivectorForm π z α β = ∑ j : Fin n, ∑ k : Fin n,
      π z j k * (delEval α j * delBarEval β k - delBarEval α k * delEval β j) := by
  rw [bivectorForm]

/-- Compatibility of `bivectorForm` with `bivectorBracket`: $\pi_z(df_z, dg_z) = \{f, g\}(z)$. -/
theorem bivectorForm_fderiv {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (f g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    bivectorForm π z (fderiv ℝ f z) (fderiv ℝ g z) = bivectorBracket π f g z := by
  simp only [bivectorForm_def, bivectorBracket_def, delEval_def, delBarEval_def,
    wirtingerDel_def, wirtingerDelBar_def]

/-- **Proposition 3.2**: Every $(1,1)$-bivector $\pi$ on $\mathbb{C}^n$ is $J$-invariant:
$\pi_z(\alpha \circ J, \beta \circ J) = \pi_z(\alpha, \beta)$. -/
theorem prop_3_2_J_invariant {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) (α β : (Fin n → ℂ) →L[ℝ] ℂ) :
    bivectorForm π z (α.comp (complexStructure n)) (β.comp (complexStructure n)) =
      bivectorForm π z α β := by
  simp only [bivectorForm_def, delEval_comp_complexStructure, delBarEval_comp_complexStructure]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  linear_combination -π z j k * (delEval α j * delBarEval β k - delBarEval α k * delEval β j) *
    Complex.I_sq

/-! ### 7. Remark 3.2: Holomorphic/Antiholomorphic Brackets & Hamiltonian Fields -/

/-- **Remark 3.2 (holomorphic pair)**: the $(1,1)$-bracket of two holomorphic functions vanishes. -/
theorem bivectorBracket_eq_zero_of_holomorphic {n : ℕ}
    (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    bivectorBracket π f g z = 0 := by
  simp [bivectorBracket_def, wirtingerDelBar_eq_zero_of_differentiableAt hf,
    wirtingerDelBar_eq_zero_of_differentiableAt hg]

/-- **Remark 3.2 (antiholomorphic pair)**: the $(1,1)$-bracket of two antiholomorphic functions
vanishes. -/
theorem bivectorBracket_eq_zero_of_antiholomorphic {n : ℕ}
    (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ∀ j, wirtingerDel f j z = 0) (hg : ∀ j, wirtingerDel g j z = 0) :
    bivectorBracket π f g z = 0 := by simp [bivectorBracket_def, hf, hg]

/-- Holomorphic component of the Hamiltonian vector field $X_f$. -/
noncomputable def hamHol {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (j : Fin n) : ℂ :=
  -∑ k : Fin n, π z j k * wirtingerDelBar f k z

/-- Antiholomorphic component of the Hamiltonian vector field $X_f$. -/
noncomputable def hamAnti {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (k : Fin n) : ℂ :=
  ∑ j : Fin n, π z j k * wirtingerDel f j z

/-- Explicit formula for `hamHol`. -/
@[simp] theorem hamHol_apply {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (j : Fin n) :
    hamHol π f z j = -∑ k : Fin n, π z j k * wirtingerDelBar f k z := by rw [hamHol]

/-- Explicit formula for `hamAnti`. -/
@[simp] theorem hamAnti_apply {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (k : Fin n) :
    hamAnti π f z k = ∑ j : Fin n, π z j k * wirtingerDel f j z := by rw [hamAnti]

/-- **Remark 3.2 (Hamiltonian vector field)**: $X_f(g) = \{f, g\}$. -/
theorem hamiltonianSplitField_apply {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (f g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    splitVecDeriv (hamHol π f) (hamAnti π f) g z = bivectorBracket π f g z := by
  simp only [splitVecDeriv_def, hamHol_apply, hamAnti_apply, bivectorBracket_def,
    neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k j ↦ π z j k * wirtingerDel f j z * wirtingerDelBar g k z),
    add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For holomorphic $f$, the holomorphic component of $X_f$ vanishes. -/
theorem hamHol_of_holomorphic {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (hf : DifferentiableAt ℂ f z) (j : Fin n) :
    hamHol π f z j = 0 := by simp [hamHol_apply, wirtingerDelBar_eq_zero_of_differentiableAt hf]

/-- For antiholomorphic $f$, the antiholomorphic component of $X_f$ vanishes. -/
theorem hamAnti_of_antiholomorphic {n : ℕ} (π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} (hf : ∀ j, wirtingerDel f j z = 0) (k : Fin n) :
    hamAnti π f z k = 0 := by simp [hamAnti_apply, hf]

/-- For a real (skew-Hermitian) $(1,1)$-bivector $\pi$,
$(X_f^{\mathrm{hol}})_j = \sum_k \overline{\pi_{kj}} \partial_{\bar z_k} f$. -/
theorem hamHol_of_isReal {n : ℕ} {π : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hπ : IsRealBivector π) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (j : Fin n) :
    hamHol π f z j = ∑ k : Fin n, star (π z k j) * wirtingerDelBar f k z := by
  rw [hamHol_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [(isRealBivector_iff_entries π).1 hπ z k j]; ring

end

end Papers.arxiv_2307_12739
