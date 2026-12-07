module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Etl, Mauro Ballicchia, Mihail
   Nedjalkov, Josef Weinbub, "Wigner transport in linear electromagnetic fields",
   arXiv:2310.08376 (v2), https://arxiv.org/abs/2310.08376, DOI:
   https://doi.org/10.1088/1751-8121/ad29a8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08376.Defs
import Papers.arxiv_2310_08376.LorentzFlow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gauge-Invariant Wigner Transport in Linear Electromagnetic Fields

Formalizes Section 1 (`\label{wf}`, Eq. 3) and Sections 2.1–2.2.1 of `arXiv:2310.08376v2` on the
differential operators in `Defs.lean`.

## Main declarations
* `Papers.arxiv_2310_08376.magneticField_gauge_invariant`,
  `Papers.arxiv_2310_08376.electricField_gauge_invariant`,
  `Papers.arxiv_2310_08376.gaugeTransform_wannierStark_eq_houston`,
  `Papers.arxiv_2310_08376.weylStratonovichTransform_gauge_invariant`
* `Papers.arxiv_2310_08376.electricField_linearPlanarPotentials`,
  `Papers.arxiv_2310_08376.magneticField_linearPlanarVecPot`,
  `Papers.arxiv_2310_08376.hasDerivAt_along_backwardNewtonianTrajectory`,
  `Papers.arxiv_2310_08376.linearField_characteristic_dampedIntegralForm_eq`,
  `Papers.arxiv_2310_08376.contDiff_linearPlanarHamiltonian`,
  `Papers.arxiv_2310_08376.isLinearWignerPDESolutionOn_hamiltonian`,
  `Papers.arxiv_2310_08376.linearField_characteristic_dampedIntegralForm_witness`

## Formalization notes

None — see `Papers/arxiv_2310_08376/README.md` (`## Formalization Notes`).
-/

public section
open MeasureTheory
open scoped BigOperators ContDiff

namespace Papers.arxiv_2310_08376

private lemma fin3_ext {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by ext k; fin_cases k; exacts [h0, h1, h2]

/-! ### Standard Wigner theory (Section 1) -/

/-- Hermitian conjugation symmetry `ρ(y, x) = ρ(x, y)*` of a pure-state density matrix. -/
theorem pureStateDensityMatrix_swap (ψ : (Fin 3 → ℝ) → ℂ) (x y : Fin 3 → ℝ) :
    pureStateDensityMatrix ψ y x = starRingEnd ℂ (pureStateDensityMatrix ψ x y) := by
  simp [mul_comm]

/-- On the diagonal `y = x`, `pureStateDensityMatrix ψ x x = (Complex.normSq (ψ x) : ℂ)`. -/
theorem pureStateDensityMatrix_self (ψ : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) :
    pureStateDensityMatrix ψ x x = (Complex.normSq (ψ x) : ℂ) := by
  rw [pureStateDensityMatrix_apply, Complex.mul_conj]

/-- The diagonal of a pure-state density matrix has zero imaginary part. -/
theorem pureStateDensityMatrix_self_im (ψ : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) :
    (pureStateDensityMatrix ψ x x).im = 0 := by rw [pureStateDensityMatrix_self, Complex.ofReal_im]

/-- The real part of the diagonal of a pure-state density matrix equals `Complex.normSq (ψ x)`. -/
theorem pureStateDensityMatrix_self_re (ψ : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) :
    (pureStateDensityMatrix ψ x x).re = Complex.normSq (ψ x) := by
  rw [pureStateDensityMatrix_self, Complex.ofReal_re]

/-- The real part of the diagonal of a pure-state density matrix is nonnegative. -/
theorem pureStateDensityMatrix_self_re_nonneg (ψ : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) :
    0 ≤ (pureStateDensityMatrix ψ x x).re :=
  pureStateDensityMatrix_self_re ψ x ▸ Complex.normSq_nonneg (ψ x)

/-- The Weyl transform of the zero density matrix vanishes identically. -/
@[simp, grind =] theorem weylTransform_zero (hbar : ℝ) (p x : Fin 3 → ℝ) :
    weylTransform hbar 0 p x = 0 := by simp [weylTransform_def]

/-- A spatially constant potential energy `V(x) = c` produces a zero Wigner potential. -/
@[simp] theorem wignerPotential_const (hbar c : ℝ) (p x : Fin 3 → ℝ) :
    wignerPotential hbar (fun _ ↦ c) p x = 0 := by simp [wignerPotential_def]

/-- Recovering the potential energy `V(x) = e φ(x)` from `scalarPotential` when `e ≠ 0`. -/
theorem mul_scalarPotential_eq {e : ℝ} (he : e ≠ 0) (V : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    e * scalarPotential e V x = V x := by rw [scalarPotential_apply]; exact mul_div_cancel₀ _ he

/-! ### Electromagnetic gauge invariance and Bloch–Houston equivalence (Section 1) -/

private lemma hasDerivAt_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z v : E) (a : ℝ) : HasDerivAt (fun u : ℝ ↦ z + (u - a) • v) v a := by
  simpa using (((hasDerivAt_id a).sub_const a).smul_const v).const_add z

private lemma deriv_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {z : E} (hg : DifferentiableAt ℝ g z) (v : E) (a : ℝ) :
    deriv (fun u : ℝ ↦ g (z + (u - a) • v)) a = fderiv ℝ g z v := by
  have h1 : HasFDerivAt g (fderiv ℝ g z) (z + (a - a) • v) := by simpa using hg.hasFDerivAt
  exact (h1.comp_hasDerivAt a (hasDerivAt_affine z v a)).deriv

private lemma hasDerivAt_deriv_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) (z v w : E) (a b : ℝ) :
    HasDerivAt (fun u₁ ↦ deriv (fun u₂ ↦ g (z + (u₁ - a) • v + (u₂ - b) • w)) b)
      (fderiv ℝ (fderiv ℝ g) z v w) a := by
  have h1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) (z + (a - a) • v) := by
    simpa using ((hg.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt
      one_ne_zero).hasFDerivAt
  exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt a
    (h1.comp_hasDerivAt a (hasDerivAt_affine z v a))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u₁ ↦
      deriv_affine (z := z + (u₁ - a) • v) (hg.differentiable (by decide) _) w b)

private lemma deriv_deriv_affine_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) (z v w : E) (a b : ℝ) :
    deriv (fun u₁ ↦ deriv (fun u₂ ↦ g (z + (u₁ - a) • v + (u₂ - b) • w)) b) a =
      deriv (fun u₂ ↦ deriv (fun u₁ ↦ g (z + (u₁ - a) • v + (u₂ - b) • w)) a) b := by
  rw [(hasDerivAt_deriv_affine hg z v w a b).deriv]
  simp_rw [show ∀ u₁ u₂ : ℝ, z + (u₁ - a) • v + (u₂ - b) • w = z + (u₂ - b) • w + (u₁ - a) • v from
    fun _ _ ↦ add_right_comm _ _ _]
  rw [(hasDerivAt_deriv_affine hg z w v b a).deriv]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

private lemma update_eq_affine {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (yᵢ : ℝ) :
    Function.update x i yᵢ = x + (yᵢ - x i) • Pi.single i 1 := by
  ext k; rcases eq_or_ne k i with rfl | hne <;> simp [*]

private lemma spatialGrad_eq_fderiv {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    spatialGrad f x i = fderiv ℝ f x (Pi.single i 1) := by
  rw [spatialGrad_apply]; simp_rw [update_eq_affine x i]; exact deriv_affine hf (Pi.single i 1) _

/-- Symmetry of second coordinate partial derivatives on `ℝ³` for `C²` scalar functions. -/
theorem deriv_deriv_update_comm {χ : (Fin 3 → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ)
    (x : Fin 3 → ℝ) (i j : Fin 3) :
    deriv (fun yᵢ ↦ deriv (fun yⱼ ↦ χ (Function.update (Function.update x i yᵢ) j yⱼ)) (x j))
        (x i) =
      deriv (fun yⱼ ↦ deriv (fun yᵢ ↦ χ (Function.update (Function.update x j yⱼ) i yᵢ)) (x i))
        (x j) := by
  rcases eq_or_ne i j with rfl | hij; · rfl
  have hup : ∀ {a b : Fin 3} (h : a ≠ b) (u v : ℝ), Function.update (Function.update x a u) b v =
      x + (u - x a) • Pi.single a 1 + (v - x b) • Pi.single b 1 := fun h u v ↦ by
    rw [update_eq_affine (Function.update x _ u) _ v, Function.update_of_ne h.symm,
      update_eq_affine x _ u]
  simp_rw [hup hij, hup hij.symm, show ∀ yⱼ yᵢ : ℝ,
      x + (yⱼ - x j) • Pi.single j (1 : ℝ) + (yᵢ - x i) • Pi.single i (1 : ℝ) =
        x + (yᵢ - x i) • Pi.single i (1 : ℝ) + (yⱼ - x j) • Pi.single j (1 : ℝ) from
    fun _ _ ↦ add_right_comm _ _ _]
  exact deriv_deriv_affine_comm hχ x (Pi.single i 1) (Pi.single j 1) (x i) (x j)

private lemma uncurry_spacetime_pt (χ : ℝ → (Fin 3 → ℝ) → ℝ) (t s : ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) (yᵢ : ℝ) :
    χ s (Function.update x i yᵢ) = Function.uncurry χ ((t, x) +
      (s - t) • ((1 : ℝ), (0 : Fin 3 → ℝ)) + (yᵢ - x i) • ((0 : ℝ), Pi.single i (1 : ℝ))) := by
  change Function.uncurry χ (s, Function.update x i yᵢ) = _
  refine congrArg (Function.uncurry χ) (Prod.ext ?_ (by ext k; simp [update_eq_affine x i yᵢ]))
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero, add_zero]; ring

/-- Commutation of time differentiation and spatial gradient for `C²` spacetime gauge functions. -/
theorem deriv_spatialGrad_comm {χ : ℝ → (Fin 3 → ℝ) → ℝ}
    (hχ : ContDiff ℝ 2 (Function.uncurry χ)) (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    deriv (fun s ↦ spatialGrad (χ s) x i) t =
      spatialGrad (fun y ↦ deriv (fun s ↦ χ s y) t) x i := by
  simp only [spatialGrad_apply]; simp_rw [uncurry_spacetime_pt χ t _ x i]
  exact deriv_deriv_affine_comm hχ (t, x) (1, 0) (0, Pi.single i 1) t (x i)

/-- The curl of the gradient of any `C²` scalar function vanishes identically: `∇ × (∇χ) = 0`. -/
theorem spatialCurl_spatialGrad_eq_zero {χ : (Fin 3 → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ)
    (x : Fin 3 → ℝ) : spatialCurl (spatialGrad χ) x = 0 := by
  have hc : ∀ {a b : Fin 3} (h : a ≠ b),
      deriv (fun u ↦ spatialGrad χ (Function.update x a u) b) (x a) -
        deriv (fun v ↦ spatialGrad χ (Function.update x b v) a) (x b) = 0 := fun {a b} h ↦ by
    simp only [spatialGrad_apply, Function.update_of_ne h.symm, Function.update_of_ne h,
      sub_eq_zero]; exact deriv_deriv_update_comm hχ x a b
  exact fin3_ext (by rw [spatialCurl_zero]; exact hc (by decide))
    (by rw [spatialCurl_one]; exact hc (by decide)) (by rw [spatialCurl_two]; exact hc (by decide))

/-- Gauge invariance of the magnetic field `B = ∇ × A` under `A' = A + ∇χ` for `C²` `χ(t, ·)`. -/
theorem magneticField_gauge_invariant {A : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {χ : ℝ → (Fin 3 → ℝ) → ℝ} (t : ℝ) (x : Fin 3 → ℝ)
    (hA : ∀ i j, DifferentiableAt ℝ (fun yᵢ ↦ A t (Function.update x i yᵢ) j) (x i))
    (hχ : ContDiff ℝ 2 (χ t)) :
    magneticField (gaugeTransformVecPot A χ) t x = magneticField A t x := by
  have hadd : ∀ i j : Fin 3, deriv (fun yᵢ ↦ A t (Function.update x i yᵢ) j +
        spatialGrad (χ t) (Function.update x i yᵢ) j) (x i) =
      deriv (fun yᵢ ↦ A t (Function.update x i yᵢ) j) (x i) +
        deriv (fun yᵢ ↦ spatialGrad (χ t) (Function.update x i yᵢ) j) (x i) := fun i j ↦ by
    have hd : HasDerivAt (fun yᵢ ↦ spatialGrad (χ t) (Function.update x i yᵢ) j)
        (fderiv ℝ (fderiv ℝ (χ t)) x (Pi.single i 1) (Pi.single j 1)) (x i) :=
      (hasDerivAt_deriv_affine hχ x (Pi.single i 1) (Pi.single j 1) (x i) (x j)
        ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun yᵢ ↦ by
          dsimp only
          have hdiff := hχ.differentiable (by decide) (Function.update x i yᵢ)
          rw [spatialGrad_eq_fderiv hdiff j, ← update_eq_affine x i yᵢ,
            deriv_affine hdiff (Pi.single j 1) (x j)])
    exact deriv_fun_add (hA i j) hd.differentiableAt
  have hz := fun a ↦ congr_fun (spatialCurl_spatialGrad_eq_zero hχ x) a
  refine fin3_ext ?_ ?_ ?_
  · have h0 := hz 0; simp only [magneticField_apply, spatialCurl_zero, gaugeTransformVecPot_apply,
      Pi.zero_apply] at h0 ⊢; rw [hadd 1 2, hadd 2 1]; linarith
  · have h1 := hz 1; simp only [magneticField_apply, spatialCurl_one, gaugeTransformVecPot_apply,
      Pi.zero_apply] at h1 ⊢; rw [hadd 2 0, hadd 0 2]; linarith
  · have h2 := hz 2; simp only [magneticField_apply, spatialCurl_two, gaugeTransformVecPot_apply,
      Pi.zero_apply] at h2 ⊢; rw [hadd 0 1, hadd 1 0]; linarith

/-- Gauge invariance of `E = -∇φ - ∂_t A` under `φ' = φ - ∂_t χ`, `A' = A + ∇χ` for `C²` `χ`. -/
theorem electricField_gauge_invariant {φ : ℝ → (Fin 3 → ℝ) → ℝ}
    {A : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {χ : ℝ → (Fin 3 → ℝ) → ℝ} (t : ℝ) (x : Fin 3 → ℝ)
    (hφ : ∀ i, DifferentiableAt ℝ (fun yᵢ ↦ φ t (Function.update x i yᵢ)) (x i))
    (hA : ∀ i, DifferentiableAt ℝ (fun s ↦ A s x i) t)
    (hχ : ContDiff ℝ 2 (Function.uncurry χ)) :
    electricField (gaugeTransformScalarPot φ χ) (gaugeTransformVecPot A χ) t x =
      electricField φ A t x := by
  ext i; simp only [electricField_apply, gaugeTransformVecPot_apply]
  have hdt : HasDerivAt (fun yᵢ ↦ deriv (fun s ↦ χ s (Function.update x i yᵢ)) t)
      (fderiv ℝ (fderiv ℝ (Function.uncurry χ)) (t, x) (0, Pi.single i 1) (1, 0)) (x i) :=
    (hasDerivAt_deriv_affine hχ (t, x) (0, Pi.single i 1) (1, 0) (x i) t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun yᵢ ↦ by
        dsimp only; simp_rw [uncurry_spacetime_pt χ t _ x i yᵢ, add_right_comm])
  have hgr : HasDerivAt (fun s ↦ spatialGrad (χ s) x i)
      (fderiv ℝ (fderiv ℝ (Function.uncurry χ)) (t, x) (1, 0) (0, Pi.single i 1)) t :=
    (hasDerivAt_deriv_affine hχ (t, x) (1, 0) (0, Pi.single i 1) t (x i)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        dsimp only; rw [spatialGrad_apply]; simp_rw [uncurry_spacetime_pt χ t s x i])
  have hsub : spatialGrad (gaugeTransformScalarPot φ χ t) x i =
      spatialGrad (φ t) x i - spatialGrad (fun y ↦ deriv (fun s ↦ χ s y) t) x i := by
    simp only [spatialGrad_apply, gaugeTransformScalarPot_apply]
    exact deriv_fun_sub (hφ i) hdt.differentiableAt
  rw [hsub, deriv_fun_add (hA i) hgr.differentiableAt, deriv_spatialGrad_comm hχ t x i]; ring

private lemma hasDerivAt_dotProduct_update (E₀ x : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun yᵢ ↦ dotProduct E₀ (Function.update x i yᵢ)) (E₀ i) (x i) := by
  rw [show (fun yᵢ ↦ dotProduct E₀ (Function.update x i yᵢ)) =
      fun yᵢ ↦ E₀ i * yᵢ + ∑ k ∈ Finset.univ.erase i, E₀ k * x k from funext fun yᵢ ↦ by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg (E₀ i * yᵢ + ·) (Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])]
  simpa using ((hasDerivAt_id (x i)).const_mul (E₀ i)).add_const
    (∑ k ∈ Finset.univ.erase i, E₀ k * x k)

/-- Spatial gradient of `blochHoustonGaugeChi`: `∇χ(t, x) = -E₀ t = houstonVecPot E₀ t x`. -/
@[simp] theorem spatialGrad_blochHoustonGaugeChi (E₀ : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    spatialGrad (blochHoustonGaugeChi E₀ t) x = houstonVecPot E₀ t x := by
  ext i; rw [spatialGrad_apply, houstonVecPot_apply]
  exact HasDerivAt.deriv ((((hasDerivAt_dotProduct_update E₀ x i).neg).mul_const t
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp))

/-- Time derivative of `blochHoustonGaugeChi`: `∂_t χ(t, x) = -(E₀ · x)`. -/
theorem deriv_blochHoustonGaugeChi_time (E₀ : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    deriv (fun s ↦ blochHoustonGaugeChi E₀ s x) t = wannierStarkScalarPot E₀ t x := by
  rw [wannierStarkScalarPot_apply]
  exact HasDerivAt.deriv ((((hasDerivAt_id t).const_mul (-(dotProduct E₀ x))).congr_deriv
    (mul_one _)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp))

/-- Gauge equivalence between Wannier–Stark `(A = 0, φ = -E₀ · x)` and Houston `(A = -E₀ t, φ = 0)`
potentials via `χ(t, x) = -(E₀ · x) t`, both yielding `E = E₀` and `B = 0`. -/
theorem gaugeTransform_wannierStark_eq_houston (E₀ : Fin 3 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    gaugeTransformVecPot wannierStarkVecPot (blochHoustonGaugeChi E₀) t x = houstonVecPot E₀ t x ∧
      gaugeTransformScalarPot (wannierStarkScalarPot E₀) (blochHoustonGaugeChi E₀) t x =
        houstonScalarPot t x ∧
      electricField (wannierStarkScalarPot E₀) wannierStarkVecPot t x = E₀ ∧
      electricField houstonScalarPot (houstonVecPot E₀) t x = E₀ ∧
      magneticField wannierStarkVecPot t x = 0 ∧ magneticField (houstonVecPot E₀) t x = 0 := by
  refine ⟨by ext i; rw [gaugeTransformVecPot_apply, wannierStarkVecPot_apply, zero_add,
      spatialGrad_blochHoustonGaugeChi], by simp, ?_, ?_, fin3_ext (by simp) (by simp) (by simp),
    fin3_ext (by simp) (by simp) (by simp)⟩
  · ext i; simp only [electricField_apply, spatialGrad_apply, wannierStarkScalarPot_apply,
      wannierStarkVecPot_apply, deriv_const]
    have hd : HasDerivAt (fun yᵢ ↦ -(E₀ ⬝ᵥ Function.update x i yᵢ)) (-E₀ i) (x i) :=
      (hasDerivAt_dotProduct_update E₀ x i).neg
    rw [hd.deriv]; ring
  · ext i; simp only [electricField_apply, spatialGrad_apply, houstonScalarPot_apply,
      houstonVecPot_apply, deriv_const]
    have ht : HasDerivAt (fun s ↦ -E₀ i * s) (-E₀ i) t :=
      ((hasDerivAt_id t).const_mul (-E₀ i)).congr_deriv (mul_one _)
    rw [ht.deriv]; ring

/-! ### Kinetic momentum, Weyl–Stratonovich transform, and coherence limit (Section 1) -/

/-- When `A = 0`, the kinetic momentum `P = p - e A(x)` coincides with the canonical momentum. -/
@[simp, grind =] theorem kineticMomentum_zero_vecPot (e : ℝ) (p x : Fin 3 → ℝ) :
    kineticMomentum e 0 p x = p := by ext i; simp

/-- Gauge invariance of kinetic momentum under `A'(x) = A(x) + ∇χ(x)` and `p' = p + e ∇χ(x)`. -/
theorem kineticMomentum_gauge_invariant (e : ℝ) (A : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (χ : (Fin 3 → ℝ) → ℝ) (p x : Fin 3 → ℝ) :
    kineticMomentum e (fun y i ↦ A y i + spatialGrad χ y i)
      (fun i ↦ p i + e * spatialGrad χ x i) x = kineticMomentum e A p x := by
  ext i; simp only [kineticMomentum_apply]; ring

/-- When `A = 0`, the Weyl–Stratonovich transform reduces identically to `weylTransform`. -/
@[simp, grind =] theorem weylStratonovichTransform_zero_vecPot (hbar e : ℝ)
    (ρ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) (P x : Fin 3 → ℝ) :
    weylStratonovichTransform hbar e 0 ρ P x = weylTransform hbar ρ P x := by
  simp [weylStratonovichTransform_def, weylTransform_def]

/-- Local `U(1)` gauge phase `ψ'(x) = e^{i e χ(x) / ħ} ψ(x)` induces `gaugeTransformDensityMatrix`.
-/
theorem pureStateDensityMatrix_gaugeTransform (hbar e : ℝ) (χ : (Fin 3 → ℝ) → ℝ)
    (ψ : (Fin 3 → ℝ) → ℂ) (x y : Fin 3 → ℝ) :
    pureStateDensityMatrix
        (fun z ↦ Complex.exp (Complex.I * (e : ℂ) / (hbar : ℂ) * (χ z : ℂ)) * ψ z) x y =
      gaugeTransformDensityMatrix hbar e χ (pureStateDensityMatrix ψ) x y := by
  simp only [pureStateDensityMatrix_apply, gaugeTransformDensityMatrix_apply, map_mul]
  have hconj : starRingEnd ℂ (Complex.exp (Complex.I * (e : ℂ) / (hbar : ℂ) * (χ y : ℂ))) =
      Complex.exp (-(Complex.I * (e : ℂ) / (hbar : ℂ) * (χ y : ℂ))) := by
    rw [show Complex.I * (e : ℂ) / (hbar : ℂ) * (χ y : ℂ) =
        ((e * χ y / hbar : ℝ) : ℂ) * Complex.I by push_cast; ring, ← Complex.exp_conj]
    congr 1; simp [mul_comm]
  rw [hconj, show Complex.exp (Complex.I * (e : ℂ) / (hbar : ℂ) * (χ x : ℂ)) * ψ x *
      (Complex.exp (-(Complex.I * (e : ℂ) / (hbar : ℂ) * (χ y : ℂ))) * (starRingEnd ℂ) (ψ y)) =
      (Complex.exp (Complex.I * (e : ℂ) / (hbar : ℂ) * (χ x : ℂ)) *
        Complex.exp (-(Complex.I * (e : ℂ) / (hbar : ℂ) * (χ y : ℂ)))) *
        (ψ x * (starRingEnd ℂ) (ψ y)) by ring, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma continuous_spatialGrad {χ : (Fin 3 → ℝ) → ℝ} (hχ : ContDiff ℝ 1 χ) :
    Continuous (spatialGrad χ) :=
  continuous_pi_iff.mpr fun i ↦ by
    rw [show (fun x ↦ spatialGrad χ x i) = fun x ↦ fderiv ℝ χ x (Pi.single i 1) from
      funext fun x ↦ spatialGrad_eq_fderiv (hχ.differentiable one_ne_zero x) i]
    exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hχ.continuous_fderiv one_ne_zero)

private lemma continuous_dotProduct_comp {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hV : Continuous V)
    (x s : Fin 3 → ℝ) :
    Continuous (fun τ : ℝ ↦ dotProduct s (V (fun i ↦ x i + s i * τ / 2))) := by
  have hp : Continuous (fun τ : ℝ ↦ fun i : Fin 3 ↦ x i + s i * τ / 2) := by fun_prop
  simp only [dotProduct, Fin.sum_univ_three]
  exact ((continuous_const.mul ((continuous_apply 0).comp (hV.comp hp))).add
    (continuous_const.mul ((continuous_apply 1).comp (hV.comp hp)))).add
    (continuous_const.mul ((continuous_apply 2).comp (hV.comp hp)))

/-- Line-integral identity `(1/2) ∫_{-1}^1 s · ∇χ(x + sτ/2) dτ = χ(x + s/2) - χ(x - s/2)`. -/
theorem half_integral_dotProduct_spatialGrad_eq_sub {χ : (Fin 3 → ℝ) → ℝ} (hχ : ContDiff ℝ 1 χ)
    (x s : Fin 3 → ℝ) :
    (1 / 2) * (∫ τ in (-1 : ℝ)..1, dotProduct s (spatialGrad χ (fun i ↦ x i + s i * τ / 2))) =
      χ (fun i ↦ x i + s i / 2) - χ (fun i ↦ x i - s i / 2) := by
  have hseg : ∀ τ : ℝ, HasDerivAt (fun u : ℝ ↦ χ (fun i ↦ x i + s i * u / 2))
      ((1 / 2) * dotProduct s (spatialGrad χ (fun i ↦ x i + s i * τ / 2))) τ := fun τ ↦ by
    let z := fun i : Fin 3 ↦ x i + s i * τ / 2
    have hl : HasDerivAt (fun u : ℝ ↦ fun i : Fin 3 ↦ x i + s i * u / 2)
        (fun i : Fin 3 ↦ s i / 2) τ := hasDerivAt_pi.mpr fun i ↦ by
      simpa using (((hasDerivAt_id τ).const_mul (s i)).div_const 2).const_add (x i)
    refine ((hχ.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt τ hl).congr_deriv ?_
    rw [show (fun i : Fin 3 ↦ s i / 2) = ∑ i : Fin 3, (s i / 2) • Pi.single i (1 : ℝ) by
      ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← spatialGrad_eq_fderiv (hχ.differentiable one_ne_zero z) i]; ring
  have hcont := continuous_dotProduct_comp (continuous_spatialGrad hχ) x s
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hseg τ)
      ((hcont.intervalIntegrable (μ := volume) (-1 : ℝ) 1).const_mul (1 / 2))]
  congr 1 <;> (congr 1; ext i; ring)

/-- Gauge invariance of `weylStratonovichTransform` under `A' = A + ∇χ` for `C¹` `χ`. -/
theorem weylStratonovichTransform_add_spatialGrad (hbar e : ℝ)
    {A : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {χ : (Fin 3 → ℝ) → ℝ} (hA : Continuous A) (hχ : ContDiff ℝ 1 χ)
    (ρ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) (P x : Fin 3 → ℝ) :
    weylStratonovichTransform hbar e (fun y i ↦ A y i + spatialGrad χ y i)
        (gaugeTransformDensityMatrix hbar e χ ρ) P x =
      weylStratonovichTransform hbar e A ρ P x := by
  rw [weylStratonovichTransform_def, weylStratonovichTransform_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_); dsimp only
  have hintA := (continuous_dotProduct_comp hA x s).intervalIntegrable (μ := volume) (-1 : ℝ) 1
  have hintG := (continuous_dotProduct_comp (continuous_spatialGrad hχ) x s).intervalIntegrable
    (μ := volume) (-1 : ℝ) 1
  have hsplit : (e / 2) * (∫ τ in (-1 : ℝ)..1,
        dotProduct s (fun i ↦ A (fun j ↦ x j + s j * τ / 2) i +
          spatialGrad χ (fun j ↦ x j + s j * τ / 2) i)) =
      (e / 2) * (∫ τ in (-1 : ℝ)..1, dotProduct s (A (fun i ↦ x i + s i * τ / 2))) +
        e * (χ (fun i ↦ x i + s i / 2) - χ (fun i ↦ x i - s i / 2)) := by
    rw [show (fun τ ↦ dotProduct s (fun i ↦ A (fun j ↦ x j + s j * τ / 2) i +
          spatialGrad χ (fun j ↦ x j + s j * τ / 2) i)) =
        fun τ ↦ dotProduct s (A (fun i ↦ x i + s i * τ / 2)) +
          dotProduct s (spatialGrad χ (fun i ↦ x i + s i * τ / 2)) from
      funext fun _ ↦ dotProduct_add s _ _, intervalIntegral.integral_add hintA hintG, mul_add,
      show (e / 2) * (∫ τ in (-1 : ℝ)..1,
          dotProduct s (spatialGrad χ (fun i ↦ x i + s i * τ / 2))) =
        e * ((1 / 2) * ∫ τ in (-1 : ℝ)..1,
          dotProduct s (spatialGrad χ (fun i ↦ x i + s i * τ / 2))) by ring,
      half_integral_dotProduct_spatialGrad_eq_sub hχ x s]
  rw [hsplit, gaugeTransformDensityMatrix_apply]
  set C := ((1 / (2 * Real.pi * hbar) ^ 3 : ℝ) : ℂ)
  set IA := ∫ τ in (-1 : ℝ)..1, dotProduct s (A (fun i ↦ x i + s i * τ / 2))
  set Δχ := χ (fun i ↦ x i + s i / 2) - χ (fun i ↦ x i - s i / 2)
  set ρs := ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2)
  rw [show C * Complex.exp (-Complex.I / (hbar : ℂ) *
        ((dotProduct s P + ((e / 2) * IA + e * Δχ) : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * (e : ℂ) / (hbar : ℂ) * (Δχ : ℂ)) * ρs) =
    C * (Complex.exp (-Complex.I / (hbar : ℂ) *
          ((dotProduct s P + ((e / 2) * IA + e * Δχ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (e : ℂ) / (hbar : ℂ) * (Δχ : ℂ))) * ρs by ring,
    ← Complex.exp_add]
  congr 2; congr 1; push_cast; ring

/-- Exact gauge invariance of `weylStratonovichTransform` under `gaugeTransformVecPot` (Eq. 3). -/
theorem weylStratonovichTransform_gauge_invariant (hbar e : ℝ)
    {A : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {χ : (Fin 3 → ℝ) → ℝ} (hA : Continuous A) (hχ : ContDiff ℝ 1 χ)
    (ρ : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℂ) (P x : Fin 3 → ℝ) :
    weylStratonovichTransform hbar e (gaugeTransformVecPot (fun _ ↦ A) (fun _ ↦ χ) 0)
        (gaugeTransformDensityMatrix hbar e χ ρ) P x =
      weylStratonovichTransform hbar e A ρ P x := by
  rw [show gaugeTransformVecPot (fun _ ↦ A) (fun _ ↦ χ) 0 = fun y i ↦ A y i + spatialGrad χ y i from
    funext fun y ↦ gaugeTransformVecPot_def _ _ 0 y]
  exact weylStratonovichTransform_add_spatialGrad hbar e hA hχ ρ P x

/-- Long-coherence-length limit: `coherenceMomentumStep hbar L = 2πħ / L → 0` as `L → ∞`. -/
theorem tendsto_coherenceMomentumStep_atTop (hbar : ℝ) :
    Filter.Tendsto (coherenceMomentumStep hbar) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun L : ℝ ↦ L⁻¹) Filter.atTop (nhds (0 : ℝ)) := tendsto_inv_atTop_zero
  rw [show coherenceMomentumStep hbar = fun L : ℝ ↦ (2 * Real.pi * hbar) * L⁻¹ from
    funext fun _ ↦ by simp [div_eq_mul_inv]]
  simpa using tendsto_const_nhds.mul hinv

/-- Long-coherence-length limit for fixed lattice index `m`: `P_m(L) → 0` as `L → ∞`. -/
theorem tendsto_discreteCoherenceMomentum_atTop (hbar : ℝ) (m : Fin 2 → ℤ) (i : Fin 2) :
    Filter.Tendsto (fun L ↦ discreteCoherenceMomentum hbar L m i) Filter.atTop (nhds 0) := by
  simpa [discreteCoherenceMomentum_apply] using
    tendsto_const_nhds.mul (tendsto_coherenceMomentumStep_atTop hbar)

/-! ### Two-dimensional linear electromagnetic fields and Wigner operators (Section 1) -/

/-- Embedding `linearElectricField2D` into `ℝ³` via `planarPos3D` gives `linearElectricField3D`. -/
@[simp, grind =] theorem planarPos3D_linearElectricField2D (E_x E_y : ℝ) (x : Fin 2 → ℝ) :
    planarPos3D (linearElectricField2D E_x E_y x) = linearElectricField3D E_x E_y x :=
  fin3_ext (by simp) (by simp) (by simp)

/-- Quadratic electrostatic potential `φ(t, z) = -(E_x z₀² + E_y z₁²) / 2`. -/
noncomputable def linearPlanarScalarPot (E_x E_y : ℝ) (_t : ℝ) (z : Fin 3 → ℝ) : ℝ :=
  -(E_x * z 0 ^ 2 + E_y * z 1 ^ 2) / 2

@[simp, grind =] theorem linearPlanarScalarPot_apply (E_x E_y t : ℝ) (z : Fin 3 → ℝ) :
    linearPlanarScalarPot E_x E_y t z = -(E_x * z 0 ^ 2 + E_y * z 1 ^ 2) / 2 := by rfl

/-- Landau-type vector potential `A(t, z) = (-(B₀ z₁ + B₁ z₁² / 2), 0, 0)^T`. -/
noncomputable def linearPlanarVecPot (B₀ B₁ : ℝ) (_t : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(B₀ * z 1 + B₁ * z 1 ^ 2 / 2), 0, 0]

@[simp, grind =] theorem linearPlanarVecPot_zero (B₀ B₁ t : ℝ) (z : Fin 3 → ℝ) :
    linearPlanarVecPot B₀ B₁ t z 0 = -(B₀ * z 1 + B₁ * z 1 ^ 2 / 2) := by rfl
@[simp, grind =] theorem linearPlanarVecPot_one (B₀ B₁ t : ℝ) (z : Fin 3 → ℝ) :
    linearPlanarVecPot B₀ B₁ t z 1 = 0 := by rfl
@[simp, grind =] theorem linearPlanarVecPot_two (B₀ B₁ t : ℝ) (z : Fin 3 → ℝ) :
    linearPlanarVecPot B₀ B₁ t z 2 = 0 := by rfl

private lemma deriv_neg_quad_div_two (a b y : ℝ) :
    deriv (fun u : ℝ ↦ -(a * u ^ 2 + b) / 2) y = -(a * y) := by
  have hd : HasDerivAt (fun u : ℝ ↦ -(a * u ^ 2 + b) / 2) (-(a * (2 * y) + 0) / 2) y :=
    ((((((hasDerivAt_pow 2 y).congr_deriv (by norm_num)).const_mul a).add
      (hasDerivAt_const y b)).neg).div_const 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hd.deriv]; ring

/-- `linearPlanarScalarPot` and `linearPlanarVecPot` generate `linearElectricField3D` on `z = 0`. -/
theorem electricField_linearPlanarPotentials (E_x E_y B₀ B₁ t : ℝ) (x : Fin 2 → ℝ) :
    electricField (linearPlanarScalarPot E_x E_y) (linearPlanarVecPot B₀ B₁) t (planarPos3D x) =
      linearElectricField3D E_x E_y x :=
  fin3_ext
    (by simp only [electricField_apply, spatialGrad_apply, linearPlanarScalarPot_apply,
          linearPlanarVecPot_zero, planarPos3D_zero, planarPos3D_one, linearElectricField3D_zero,
          Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0), deriv_const]
        rw [deriv_neg_quad_div_two]; ring)
    (by simp only [electricField_apply, spatialGrad_apply, linearPlanarScalarPot_apply,
          linearPlanarVecPot_one, planarPos3D_zero, planarPos3D_one, linearElectricField3D_one,
          Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), deriv_const]
        simp_rw [add_comm (E_x * x 0 ^ 2)]; rw [deriv_neg_quad_div_two]; ring)
    (by simp)

/-- On `z = planarPos3D x`, `linearPlanarVecPot B₀ B₁` yields `linearMagneticField3D B₀ B₁ x`. -/
theorem magneticField_linearPlanarVecPot (B₀ B₁ t : ℝ) (x : Fin 2 → ℝ) :
    magneticField (linearPlanarVecPot B₀ B₁) t (planarPos3D x) = linearMagneticField3D B₀ B₁ x :=
  fin3_ext (by simp) (by simp) (by
    simp only [magneticField_apply, spatialCurl_two, linearPlanarVecPot_one,
      linearPlanarVecPot_zero, Function.update_self, planarPos3D_one,
      linearMagneticField3D_two, deriv_const]
    have hd : HasDerivAt (fun y₁ : ℝ ↦ -(B₀ * y₁ + B₁ * y₁ ^ 2 / 2))
        (-(B₀ * 1 + B₁ * (2 * x 1) / 2)) (x 1) :=
      ((((hasDerivAt_id (x 1)).const_mul B₀).add
        ((((hasDerivAt_pow 2 (x 1)).congr_deriv (by norm_num)).const_mul B₁).div_const 2)).neg
        ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hd.deriv]; ring)

/-- Three-dimensional Lorentz force `e (E + p × B / m)` equals `planarPos3D ∘ linearLorentzForce2D`.
-/
theorem linearLorentzForce2D_eq_crossProduct (e m B₀ B₁ E_x E_y : ℝ) (p x : Fin 2 → ℝ) :
    e • (linearElectricField3D E_x E_y x +
        (1 / m) • crossProduct (planarPos3D p) (linearMagneticField3D B₀ B₁ x)) =
      planarPos3D (linearLorentzForce2D e m B₀ B₁ E_x E_y p x) := by
  have hcross : crossProduct (planarPos3D p) (linearMagneticField3D B₀ B₁ x) =
      ![p 1 * (B₀ + B₁ * x 1), -(p 0 * (B₀ + B₁ * x 1)), 0] := by
    rw [cross_apply]; simp [planarPos3D_zero, planarPos3D_one, planarPos3D_two,
      linearMagneticField3D_zero, linearMagneticField3D_one, linearMagneticField3D_two]
  rw [hcross]; refine fin3_ext ?_ ?_ ?_
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, linearElectricField3D_zero,
      Matrix.cons_val_zero, planarPos3D_zero, linearLorentzForce2D_zero]; ring
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, linearElectricField3D_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, planarPos3D_one, linearLorentzForce2D_one]; ring
  · have hv : (![p 1 * (B₀ + B₁ * x 1), -(p 0 * (B₀ + B₁ * x 1)), 0] : Fin 3 → ℝ) 2 = 0 := rfl
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, linearElectricField3D_two, hv,
      planarPos3D_two]; ring

/-- The planar Lorentz force `linearLorentzForce2D` is jointly continuous on phase space. -/
theorem continuous_linearLorentzForce2D (e m B₀ B₁ E_x E_y : ℝ) :
    Continuous (Function.uncurry (linearLorentzForce2D e m B₀ B₁ E_x E_y)) := by
  rw [continuous_pi_iff]; intro i; fin_cases i
  · change Continuous (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      linearLorentzForce2D e m B₀ B₁ E_x E_y z.1 z.2 0); simp only [linearLorentzForce2D_zero]
    fun_prop
  · change Continuous (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      linearLorentzForce2D e m B₀ B₁ E_x E_y z.1 z.2 1); simp only [linearLorentzForce2D_one]
    fun_prop

/-- When all field coefficients vanish, `linearLorentzForce2D` vanishes identically. -/
@[simp, grind =] theorem linearLorentzForce2D_zero_fields (e m : ℝ) :
    linearLorentzForce2D e m 0 0 0 0 = fun _ _ ↦ 0 := by ext p x i; fin_cases i <;> simp

/-- Momentum-space incompressibility `∂F_x / ∂p_x + ∂F_y / ∂p_y = 0` of `linearLorentzForce2D`. -/
theorem momentumDivergence_linearLorentzForce2D_eq_zero (e m B₀ B₁ E_x E_y : ℝ) (p x : Fin 2 → ℝ) :
    (∑ i : Fin 2, deriv (fun pᵢ ↦
      linearLorentzForce2D e m B₀ B₁ E_x E_y (Function.update p i pᵢ) x i) (p i)) = 0 := by
  rw [Fin.sum_univ_two]; simp only [linearLorentzForce2D_zero, linearLorentzForce2D_one,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), deriv_const, add_zero]

/-- In a homogeneous magnetic field (`B₁ = 0`), `quantumMagneticOperator` vanishes identically. -/
@[simp, grind =] theorem quantumMagneticOperator_zero_B1 (hbar m e : ℝ)
    (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (p x : Fin 2 → ℝ) :
    quantumMagneticOperator 0 hbar m e f p x = 0 := by simp [quantumMagneticOperator_def]

/-- Classical limit `B₁ → 0`: `quantumMagneticOperator B₁ hbar m e f p x` converges to `0`. -/
theorem tendsto_quantumMagneticOperator_zero (hbar m e : ℝ)
    (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (p x : Fin 2 → ℝ) :
    Filter.Tendsto (fun B₁ ↦ quantumMagneticOperator B₁ hbar m e f p x) (nhds 0) (nhds 0) := by
  have hcont : Continuous (fun B₁ : ℝ ↦ quantumMagneticOperator B₁ hbar m e f p x) := by
    simp only [quantumMagneticOperator_def]; fun_prop
  simpa [quantumMagneticOperator_zero_B1] using hcont.tendsto 0

/-! ### Newtonian trajectories and characteristic damped integral form (Sections 2.1–2.2.1) -/

private lemma hasDerivAt_const_add_integral {g : ℝ → ℝ} (hg : Continuous g) (c a τ : ℝ) :
    HasDerivAt (fun s ↦ c + ∫ u in a..s, g u) (g τ) τ :=
  (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (μ := volume) a τ)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add c

/-- Evaluating a backward Newtonian trajectory at its reference time `t` recovers `(p, x)`. -/
theorem IsBackwardNewtonianTrajectory.eval_self {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {p x : Fin 2 → ℝ} {t : ℝ}
    {P X : ℝ → (Fin 2 → ℝ)} (h : IsBackwardNewtonianTrajectory m F p x t P X) : P t = p ∧ X t = x :=
  ⟨funext fun i ↦ by simpa using (isBackwardNewtonianTrajectory_iff.mp h).2 t i,
    funext fun i ↦ by simpa using (isBackwardNewtonianTrajectory_iff.mp h).1 t i⟩

/-- Evaluating a forward Newtonian trajectory at its reference time `t'` recovers `(p', x')`. -/
theorem IsForwardNewtonianTrajectory.eval_self {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {p' x' : Fin 2 → ℝ} {t' : ℝ}
    {P' X' : ℝ → (Fin 2 → ℝ)} (h : IsForwardNewtonianTrajectory m F p' x' t' P' X') :
    P' t' = p' ∧ X' t' = x' :=
  ⟨funext fun i ↦ by simpa using (isForwardNewtonianTrajectory_iff.mp h).2 t' i,
    funext fun i ↦ by simpa using (isForwardNewtonianTrajectory_iff.mp h).1 t' i⟩

/-- At a common reference time `t`, backward and forward Newtonian trajectory equations coincide. -/
theorem isBackwardNewtonianTrajectory_iff_isForwardNewtonianTrajectory_same {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {p x : Fin 2 → ℝ} {t : ℝ}
    {P X : ℝ → (Fin 2 → ℝ)} :
    IsBackwardNewtonianTrajectory m F p x t P X ↔ IsForwardNewtonianTrajectory m F p x t P X := by
  simp only [isBackwardNewtonianTrajectory_iff, isForwardNewtonianTrajectory_iff]
  refine and_congr (forall₂_congr fun s i ↦ ?_) (forall₂_congr fun s i ↦ ?_) <;>
    rw [intervalIntegral.integral_symm t s, sub_neg_eq_add]

/-- Along any continuous forward Newtonian trajectory, `dX'_i / dτ = P'(τ)_i / m`. -/
theorem IsForwardNewtonianTrajectory.hasDerivAt_pos {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {p' x' : Fin 2 → ℝ} {t' : ℝ}
    {P' X' : ℝ → (Fin 2 → ℝ)} (h : IsForwardNewtonianTrajectory m F p' x' t' P' X')
    (hP : Continuous P') (τ : ℝ) (i : Fin 2) : HasDerivAt (fun s ↦ X' s i) (P' τ i / m) τ := by
  rw [funext fun s ↦ (isForwardNewtonianTrajectory_iff.mp h).1 s i]
  exact hasDerivAt_const_add_integral (((continuous_apply i).comp hP).div_const m) (x' i) t' τ

/-- Along a forward trajectory with continuous composite force, `dP'_i / dτ = F(P'(τ), X'(τ))_i`. -/
theorem IsForwardNewtonianTrajectory.hasDerivAt_mom {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {p' x' : Fin 2 → ℝ} {t' : ℝ}
    {P' X' : ℝ → (Fin 2 → ℝ)} (h : IsForwardNewtonianTrajectory m F p' x' t' P' X')
    (hFX : Continuous (fun s ↦ F (P' s) (X' s))) (τ : ℝ) (i : Fin 2) :
    HasDerivAt (fun s ↦ P' s i) (F (P' τ) (X' τ) i) τ := by
  rw [funext fun s ↦ (isForwardNewtonianTrajectory_iff.mp h).2 s i]
  exact hasDerivAt_const_add_integral ((continuous_apply i).comp hFX) (p' i) t' τ

/-- Along any continuous backward Newtonian trajectory, `dX_i / dτ = P(τ)_i / m`. -/
theorem IsBackwardNewtonianTrajectory.hasDerivAt_pos {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {p x : Fin 2 → ℝ} {t : ℝ}
    {P X : ℝ → (Fin 2 → ℝ)} (h : IsBackwardNewtonianTrajectory m F p x t P X)
    (hP : Continuous P) (τ : ℝ) (i : Fin 2) : HasDerivAt (fun s ↦ X s i) (P τ i / m) τ :=
  (isBackwardNewtonianTrajectory_iff_isForwardNewtonianTrajectory_same.mp h).hasDerivAt_pos hP τ i

/-- Along a backward trajectory with continuous composite force, `dP_i / dτ = F(P(τ), X(τ))_i`. -/
theorem IsBackwardNewtonianTrajectory.hasDerivAt_mom {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {p x : Fin 2 → ℝ} {t : ℝ}
    {P X : ℝ → (Fin 2 → ℝ)} (h : IsBackwardNewtonianTrajectory m F p x t P X)
    (hFX : Continuous (fun s ↦ F (P s) (X s))) (τ : ℝ) (i : Fin 2) :
    HasDerivAt (fun s ↦ P s i) (F (P τ) (X τ) i) τ :=
  (isBackwardNewtonianTrajectory_iff_isForwardNewtonianTrajectory_same.mp h).hasDerivAt_mom hFX τ i

private noncomputable def dirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (G : E → ℝ) (z : E) : ℝ := fderiv ℝ G z v

private lemma contDiff_dirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {G : E → ℝ} (hG : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) G) (v : E) :
    ContDiff ℝ (n : ℕ∞ω) (dirDeriv v G) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hG.fderiv_right (m := n) le_rfl)

private lemma deriv_update_pos {G : (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) → ℝ} {p x : Fin 2 → ℝ}
    {τ : ℝ} (hG : DifferentiableAt ℝ G ((p, x), τ)) (i : Fin 2) :
    deriv (fun xᵢ ↦ G ((p, Function.update x i xᵢ), τ)) (x i) =
      dirDeriv ((0, Pi.single i 1), 0) G ((p, x), τ) := by
  rw [show (fun xᵢ ↦ G ((p, Function.update x i xᵢ), τ)) =
      fun xᵢ ↦ G (((p, x), τ) + (xᵢ - x i) • (((0 : Fin 2 → ℝ), Pi.single i (1 : ℝ)), (0 : ℝ))) from
    funext fun xᵢ ↦ congrArg G (Prod.ext (Prod.ext (by simp)
      (by simpa using update_eq_affine x i xᵢ)) (by simp))]
  exact deriv_affine hG ((0, Pi.single i 1), 0) (x i)

private lemma deriv_update_mom {G : (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) → ℝ} {p x : Fin 2 → ℝ}
    {τ : ℝ} (hG : DifferentiableAt ℝ G ((p, x), τ)) (i : Fin 2) :
    deriv (fun pᵢ ↦ G ((Function.update p i pᵢ, x), τ)) (p i) =
      dirDeriv ((Pi.single i 1, 0), 0) G ((p, x), τ) := by
  rw [show (fun pᵢ ↦ G ((Function.update p i pᵢ, x), τ)) =
      fun pᵢ ↦ G (((p, x), τ) + (pᵢ - p i) • ((Pi.single i (1 : ℝ), (0 : Fin 2 → ℝ)), (0 : ℝ))) from
    funext fun pᵢ ↦ congrArg G (Prod.ext (Prod.ext
      (by simpa using update_eq_affine p i pᵢ) (by simp)) (by simp))]
  exact deriv_affine hG ((Pi.single i 1, 0), 0) (p i)

/-- Chain-rule reduction of `liouvilleOperator` along a backward Newtonian trajectory `(P, X)`. -/
theorem hasDerivAt_along_backwardNewtonianTrajectory {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {p x : Fin 2 → ℝ} {t : ℝ}
    {P X : ℝ → (Fin 2 → ℝ)} (hTraj : IsBackwardNewtonianTrajectory m F p x t P X)
    (hP : Continuous P) (hFX : Continuous (fun s ↦ F (P s) (X s)))
    {fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ} {τ : ℝ}
    (hfw : DifferentiableAt ℝ
      (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ fw z.1.1 z.1.2 z.2) ((P τ, X τ), τ)) :
    HasDerivAt (fun s ↦ fw (P s) (X s) s) (liouvilleOperator m F fw (P τ) (X τ) τ) τ := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ ((P s, X s), s))
      (((fun i ↦ F (P τ) (X τ) i), (fun i ↦ P τ i / m)), (1 : ℝ)) τ :=
    ((hasDerivAt_pi.mpr fun i ↦ hTraj.hasDerivAt_mom hFX τ i).prodMk
      (hasDerivAt_pi.mpr fun i ↦ hTraj.hasDerivAt_pos hP τ i)).prodMk (hasDerivAt_id τ)
  refine (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ ((P s, X s), s)) τ
    hfw.hasFDerivAt hcurve).congr_deriv ?_
  have hv : (((fun i ↦ F (P τ) (X τ) i), (fun i ↦ P τ i / m)), (1 : ℝ)) =
      (((0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ)), (1 : ℝ)) +
        (∑ i : Fin 2, (P τ i / m) • (((0 : Fin 2 → ℝ), Pi.single i (1 : ℝ)), (0 : ℝ))) +
        (∑ i : Fin 2, F (P τ) (X τ) i • ((Pi.single i (1 : ℝ), (0 : Fin 2 → ℝ)), (0 : ℝ))) := by
    refine Prod.ext (Prod.ext ?_ ?_) (by simp) <;> (ext k; fin_cases k <;> simp)
  rw [hv, map_add, map_add, map_sum, map_sum, liouvilleOperator_def]
  let Φ : (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) → ℝ := fun z ↦ fw z.1.1 z.1.2 z.2
  have ht : deriv (fun s ↦ fw (P τ) (X τ) s) τ = fderiv ℝ Φ ((P τ, X τ), τ) ((0, 0), 1) := by
    rw [show (fun s ↦ fw (P τ) (X τ) s) =
        fun s ↦ Φ (((P τ, X τ), τ) + (s - τ) • ((0, 0), (1 : ℝ))) from funext fun s ↦ by
      change Φ ((P τ, X τ), s) = _; refine congrArg Φ (Prod.ext (by simp) ?_)
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]; ring]
    exact deriv_affine hfw ((0, 0), 1) τ
  simp only [map_smul, smul_eq_mul, ht, fun i ↦ deriv_update_pos (G := Φ) hfw i,
    fun i ↦ deriv_update_mom (G := Φ) hfw i, Φ, dirDeriv]

/-- Constant-damping specialization of `dampedWignerIntegralRHS` at `t₀ = 0`. -/
@[simp] theorem dampedWignerIntegralRHS_const_zero (γ : ℝ) (Fw Q : ℝ → ℝ) (t : ℝ) :
    dampedWignerIntegralRHS (fun _ ↦ γ) Fw Q 0 t = dampedWignerIntegralRHSConst γ Fw Q t := by
  have hc : ∀ a : ℝ, (-∫ _ in a..t, γ) = -γ * (t - a) := fun a ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [dampedWignerIntegralRHS_def, dampedWignerIntegralRHSConst_def, hc 0, sub_zero]
  exact congrArg _ (intervalIntegral.integral_congr fun t' _ ↦ by rw [hc t'])

private lemma hasDerivAt_exp_neg_integral_left {γ : ℝ → ℝ} (hγ : Continuous γ) (s t : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (-∫ τ in u..t, γ τ)) (Real.exp (-∫ τ in s..t, γ τ) * γ s) s :=
  ((intervalIntegral.integral_hasDerivAt_left (hγ.intervalIntegrable (μ := volume) s t)
    hγ.aestronglyMeasurable.stronglyMeasurableAtFilter hγ.continuousAt).neg.congr_deriv
    (neg_neg (γ s))).exp

private lemma continuous_exp_neg_integral_left {γ : ℝ → ℝ} (hγ : Continuous γ) (t : ℝ) :
    Continuous (fun u ↦ Real.exp (-∫ τ in u..t, γ τ)) :=
  Differentiable.continuous fun u ↦ (hasDerivAt_exp_neg_integral_left hγ u t).differentiableAt

/-- Integrating-factor theorem for `dampedWignerIntegralRHS` with continuous damping rate `γ`. -/
theorem dampedIntegralForm_eq {γ Fw Q : ℝ → ℝ} {t₀ t : ℝ}
    (hγ : Continuous γ) (hQ : ContinuousOn Q (Set.uIcc t₀ t))
    (hFw : ∀ τ ∈ Set.uIcc t₀ t, HasDerivAt Fw (Q τ) τ) :
    Fw t = dampedWignerIntegralRHS γ Fw Q t₀ t := by
  let H : ℝ → ℝ := fun t' ↦ Real.exp (-∫ τ in t'..t, γ τ) * Fw t'
  have hderiv : ∀ t' ∈ Set.uIcc t₀ t,
      HasDerivAt H (Real.exp (-∫ τ in t'..t, γ τ) * (Q t' + γ t' * Fw t')) t' := fun t' ht' ↦
    ((hasDerivAt_exp_neg_integral_left hγ t' t).mul (hFw t' ht')).congr_deriv (by ring)
  have hint_cont : ContinuousOn
      (fun t' ↦ Real.exp (-∫ τ in t'..t, γ τ) * (Q t' + γ t' * Fw t')) (Set.uIcc t₀ t) :=
    (continuous_exp_neg_integral_left hγ t).continuousOn.mul
      (hQ.add (hγ.continuousOn.mul fun τ hτ ↦ (hFw τ hτ).continuousAt.continuousWithinAt))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hint_cont.intervalIntegrable (μ := volume))
  have hHt : H t = Fw t := by simp [H]
  rw [dampedWignerIntegralRHS_def, hint, hHt]; ring

/-- Constant-damping integral form on `[0, t]` when `0 ≤ t`. -/
theorem dampedIntegralForm_const_eq (γ : ℝ) {Fw Q : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hQ : ContinuousOn Q (Set.Icc 0 t)) (hFw : ∀ τ ∈ Set.Icc 0 t, HasDerivAt Fw (Q τ) τ) :
    Fw t = dampedWignerIntegralRHSConst γ Fw Q t := by
  rw [← dampedWignerIntegralRHS_const_zero]
  refine dampedIntegralForm_eq continuous_const ?_ ?_ <;> rwa [Set.uIcc_of_le ht]

/-- Differentiating `t₀ ↦ dampedWignerIntegralRHS γ Fw Q t₀ t` at `t₀` cancels all `γ` terms. -/
theorem hasDerivAt_dampedIntegralRHS_t0 {γ Fw Q : ℝ → ℝ} {dFw t₀ : ℝ} (t : ℝ)
    (hγ : Continuous γ) (hFw_cont : Continuous Fw) (hQ : Continuous Q)
    (hFw : HasDerivAt Fw dFw t₀) :
    HasDerivAt (fun s ↦ dampedWignerIntegralRHS γ Fw Q s t)
      (Real.exp (-∫ τ in t₀..t, γ τ) * (dFw - Q t₀)) t₀ := by
  rw [funext fun s ↦ dampedWignerIntegralRHS_def γ Fw Q s t]
  have hΨ : Continuous (fun t' ↦ Real.exp (-∫ τ in t'..t, γ τ) * (Q t' + γ t' * Fw t')) :=
    (continuous_exp_neg_integral_left hγ t).mul (hQ.add (hγ.mul hFw_cont))
  refine (((hasDerivAt_exp_neg_integral_left hγ t₀ t).mul hFw).add
    (intervalIntegral.integral_hasDerivAt_left (hΨ.intervalIntegrable (μ := volume) t₀ t)
      hΨ.aestronglyMeasurable.stronglyMeasurableAtFilter hΨ.continuousAt)).congr_deriv (by ring)

/-- Along any solution of `dFw / dt = Q`, `deriv (dampedWignerIntegralRHS γ Fw Q · t) t₀ = 0`. -/
theorem deriv_dampedIntegralRHS_t0_eq_zero {γ Fw Q : ℝ → ℝ} {t₀ t : ℝ}
    (hγ : Continuous γ) (hFw_cont : Continuous Fw) (hQ : Continuous Q)
    (hFw : HasDerivAt Fw (Q t₀) t₀) :
    deriv (fun s ↦ dampedWignerIntegralRHS γ Fw Q s t) t₀ = 0 := by
  have hd := hasDerivAt_dampedIntegralRHS_t0 t hγ hFw_cont hQ hFw
  rw [sub_self, mul_zero] at hd; exact hd.deriv

/-- Classical Liouville limit: when `Q = 0` (`B₁ = 0`) and `γ = 0`, `Fw t = Fw 0`. -/
theorem dampedIntegralForm_of_B1_zero_gamma_zero {Fw : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hFw : ∀ τ ∈ Set.Icc 0 t, HasDerivAt Fw 0 τ) :
    Fw t = dampedWignerIntegralRHSConst 0 Fw 0 t ∧ Fw t = Fw 0 := by
  have h1 := dampedIntegralForm_const_eq 0 ht continuousOn_const hFw
  exact ⟨h1, by rw [h1, dampedWignerIntegralRHSConst_def]; simp⟩

private lemma continuous_quantumMagneticOperator_comp {fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ}
    (hfw : ContDiff ℝ 3 (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ fw z.1.1 z.1.2 z.2))
    {P X : ℝ → (Fin 2 → ℝ)} (hP : Continuous P) (hX : Continuous X) (B₁ hbar m e : ℝ) :
    Continuous (fun τ ↦ quantumMagneticOperator B₁ hbar m e (fun q y ↦ fw q y τ) (P τ) (X τ)) := by
  let Φ : (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) → ℝ := fun z ↦ fw z.1.1 z.1.2 z.2
  have hΦ : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞ω) Φ := hfw
  let vp (i : Fin 2) : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ := ((Pi.single i 1, 0), 0)
  let vx (i : Fin 2) : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ := ((0, Pi.single i 1), 0)
  have hG1 := contDiff_dirDeriv hΦ (vx 0); have hG2 := contDiff_dirDeriv hG1 (vp 1)
  have hH1 := contDiff_dirDeriv hΦ (vx 1); have hH2 := contDiff_dirDeriv hH1 (vp 1)
  have hpy2x : ∀ (p x : Fin 2 → ℝ) (τ : ℝ), mixedPartialPy2X (fun q y ↦ fw q y τ) p x =
      dirDeriv (vp 1) (dirDeriv (vp 1) (dirDeriv (vx 0) Φ)) ((p, x), τ) := fun p x τ ↦ by
    rw [mixedPartialPy2X_def]
    simp_rw [show ∀ p₁', deriv (fun x₀ ↦ fw (Function.update p 1 p₁')
        (Function.update x 0 x₀) τ) (x 0) = dirDeriv (vx 0) Φ ((Function.update p 1 p₁', x), τ) from
      fun _ ↦ deriv_update_pos (hΦ.differentiable (by decide) _) 0,
      show ∀ p₁ : ℝ, deriv (fun p₁' ↦ dirDeriv (vx 0) Φ ((Function.update p 1 p₁', x), τ)) p₁ =
          dirDeriv (vp 1) (dirDeriv (vx 0) Φ) ((Function.update p 1 p₁, x), τ) from fun p₁ ↦ by
        rw [show (fun p₁' ↦ dirDeriv (vx 0) Φ ((Function.update p 1 p₁', x), τ)) =
            fun p₁' ↦ dirDeriv (vx 0) Φ ((Function.update (Function.update p 1 p₁) 1 p₁', x), τ)
          from funext fun _ ↦ by simp, ← Function.update_self (1 : Fin 2) p₁ p]
        exact deriv_update_mom (hG1.differentiable (by decide) _) 1]
    exact deriv_update_mom (hG2.differentiable (by decide) _) 1
  have hpxpyy : ∀ (p x : Fin 2 → ℝ) (τ : ℝ), mixedPartialPxPyY (fun q y ↦ fw q y τ) p x =
      dirDeriv (vp 0) (dirDeriv (vp 1) (dirDeriv (vx 1) Φ)) ((p, x), τ) := fun p x τ ↦ by
    rw [mixedPartialPxPyY_def]
    simp_rw [show ∀ p₀ p₁, deriv (fun x₁ ↦ fw (Function.update (Function.update p 0 p₀) 1 p₁)
          (Function.update x 1 x₁) τ) (x 1) =
        dirDeriv (vx 1) Φ ((Function.update (Function.update p 0 p₀) 1 p₁, x), τ) from
      fun _ _ ↦ deriv_update_pos (hΦ.differentiable (by decide) _) 1,
      show ∀ p₀ : ℝ, deriv (fun p₁ ↦ dirDeriv (vx 1) Φ
          ((Function.update (Function.update p 0 p₀) 1 p₁, x), τ)) (p 1) =
          dirDeriv (vp 1) (dirDeriv (vx 1) Φ) ((Function.update p 0 p₀, x), τ) from fun p₀ ↦ by
        rw [← Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) p₀ p]
        exact deriv_update_mom (hH1.differentiable (by decide) _) 1]
    exact deriv_update_mom (hH2.differentiable (by decide) _) 0
  rw [show (fun τ ↦ quantumMagneticOperator B₁ hbar m e (fun q y ↦ fw q y τ) (P τ) (X τ)) =
      fun τ ↦ (B₁ * hbar ^ 2 / m) * (e / 12) *
        (dirDeriv (vp 1) (dirDeriv (vp 1) (dirDeriv (vx 0) Φ)) ((P τ, X τ), τ) -
          dirDeriv (vp 0) (dirDeriv (vp 1) (dirDeriv (vx 1) Φ)) ((P τ, X τ), τ)) from
    funext fun τ ↦ by rw [quantumMagneticOperator_def, hpy2x, hpxpyy]]
  have hcurve : Continuous (fun τ : ℝ ↦ ((P τ, X τ), τ)) := (hP.prodMk hX).prodMk continuous_id
  exact continuous_const.mul (((contDiff_dirDeriv hG2 (vp 1)).continuous.comp hcurve).sub
    ((contDiff_dirDeriv hH2 (vp 0)).continuous.comp hcurve))

/-- Characteristic reduction to `dampedWignerIntegralRHS` along `(P, X)`. -/
theorem characteristic_dampedIntegralForm_eq {m B₁ hbar e : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {p x : Fin 2 → ℝ} {t : ℝ}
    {P X : ℝ → (Fin 2 → ℝ)} (hTraj : IsBackwardNewtonianTrajectory m F p x t P X)
    (hP : Continuous P) (hX : Continuous X) (hFX : Continuous (fun s ↦ F (P s) (X s)))
    {γ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ} (hγ : Continuous (Function.uncurry γ))
    {fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ}
    (hfw : ContDiff ℝ 3 (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ fw z.1.1 z.1.2 z.2))
    (hPDE : ∀ τ ∈ Set.uIcc 0 t, liouvilleOperator m F fw (P τ) (X τ) τ =
      quantumMagneticOperator B₁ hbar m e (fun q y ↦ fw q y τ) (P τ) (X τ)) :
    fw p x t = dampedWignerIntegralRHS (fun τ ↦ γ (P τ) (X τ)) (fun τ ↦ fw (P τ) (X τ) τ)
      (fun τ ↦ quantumMagneticOperator B₁ hbar m e (fun q y ↦ fw q y τ) (P τ) (X τ)) 0 t := by
  have hγ_traj : Continuous (fun τ ↦ γ (P τ) (X τ)) := hγ.comp (hP.prodMk hX)
  have hQ_cont : ContinuousOn
      (fun τ ↦ quantumMagneticOperator B₁ hbar m e (fun q y ↦ fw q y τ) (P τ) (X τ))
      (Set.uIcc 0 t) :=
    (continuous_quantumMagneticOperator_comp hfw hP hX B₁ hbar m e).continuousOn
  have hderiv : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt (fun s ↦ fw (P s) (X s) s)
      (quantumMagneticOperator B₁ hbar m e (fun q y ↦ fw q y τ) (P τ) (X τ)) τ := fun τ hτ ↦
    hPDE τ hτ ▸ hasDerivAt_along_backwardNewtonianTrajectory hTraj hP hFX
      (hfw.differentiable (by decide) ((P τ, X τ), τ))
  have hint := dampedIntegralForm_eq (t₀ := 0) (t := t) hγ_traj hQ_cont hderiv
  rcases hTraj.eval_self with ⟨hPt, hXt⟩; simpa only [hPt, hXt] using hint

/-- End-to-end derivation of `\label{intDiffEq}` and `\label{eq:integralForm}` from
`IsLinearWignerPDESolutionOn` along a backward Newtonian trajectory of `linearLorentzForce2D`. -/
theorem linearField_characteristic_dampedIntegralForm_eq
    {e m B₀ B₁ E_x E_y hbar : ℝ} {p x : Fin 2 → ℝ} {t : ℝ} {P X : ℝ → (Fin 2 → ℝ)}
    (hTraj : IsBackwardNewtonianTrajectory m (linearLorentzForce2D e m B₀ B₁ E_x E_y) p x t P X)
    (hP : Continuous P) (hX : Continuous X)
    {γ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ} (hγ : Continuous (Function.uncurry γ))
    {fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ}
    (hfw : ContDiff ℝ 3 (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ fw z.1.1 z.1.2 z.2))
    (hPDE : IsLinearWignerPDESolutionOn e m B₀ B₁ E_x E_y hbar fw (Set.uIcc 0 t)) :
    fw p x t = dampedWignerIntegralRHS (fun τ ↦ γ (P τ) (X τ)) (fun τ ↦ fw (P τ) (X τ) τ)
      (fun τ ↦ quantumMagneticOperator B₁ hbar m e (fun q y ↦ fw q y τ) (P τ) (X τ)) 0 t ∧
    fw p x t = Real.exp (-∫ τ in (0 : ℝ)..t, γ (P τ) (X τ)) * fw (P 0) (X 0) 0 +
      ∫ t' in (0 : ℝ)..t, Real.exp (-∫ τ in t'..t, γ (P τ) (X τ)) *
        (quantumMagneticOperator B₁ hbar m e (fun q y ↦ fw q y t') (P t') (X t') +
          γ (P t') (X t') * fw (P t') (X t') t') := by
  have hFX := (continuous_linearLorentzForce2D e m B₀ B₁ E_x E_y).comp (hP.prodMk hX)
  have h1 := characteristic_dampedIntegralForm_eq hTraj hP hX hFX hγ hfw
    (fun τ hτ ↦ (isLinearWignerPDESolutionOn_iff.mp hPDE).2 τ hτ (P τ) (X τ))
  refine ⟨h1, ?_⟩; rwa [dampedWignerIntegralRHS_def] at h1

/-- The quadratic classical Hamiltonian `linearPlanarHamiltonian` is smooth (`C^ω` / `C^∞`). -/
theorem contDiff_linearPlanarHamiltonian (e m E_x E_y : ℝ) :
    ContDiff ℝ ⊤
      (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦
        linearPlanarHamiltonian e m E_x E_y z.1.1 z.1.2) := by
  let Lfst : (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) →L[ℝ] ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    ContinuousLinearMap.fst ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ℝ
  let Lp (i : Fin 2) : (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).comp Lfst)
  let Lx (i : Fin 2) : (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i).comp
      ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).comp Lfst)
  have hp : ∀ i : Fin 2,
      ContDiff ℝ ⊤ (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ z.1.1 i) := fun i ↦
    (Lp i).contDiff
  have hx : ∀ i : Fin 2,
      ContDiff ℝ ⊤ (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ z.1.2 i) := fun i ↦
    (Lx i).contDiff
  simpa only [linearPlanarHamiltonian_apply] using
    ((((hp 0).pow 2).add ((hp 1).pow 2)).div_const (2 * m)).sub
      ((contDiff_const.mul
        ((contDiff_const.mul ((hx 0).pow 2)).add
          (contDiff_const.mul ((hx 1).pow 2)))).div_const 2)

private lemma deriv_const_sub_mul_quad (c a b y : ℝ) :
    deriv (fun u : ℝ ↦ c - (a * u ^ 2 + b) / 2) y = -(a * y) := by
  have hd : HasDerivAt (fun u : ℝ ↦ c - (a * u ^ 2 + b) / 2) (0 - (a * (2 * y) + 0) / 2) y :=
    (hasDerivAt_const y c).sub
      (((((hasDerivAt_pow 2 y).congr_deriv (by norm_num)).const_mul a).add
        (hasDerivAt_const y b)).div_const 2)
  rw [hd.deriv]; ring

private lemma deriv_quad_add_div_sub (a b c y : ℝ) :
    deriv (fun u : ℝ ↦ (u ^ 2 + b) / a - c) y = 2 * y / a := by
  have hd : HasDerivAt (fun u : ℝ ↦ (u ^ 2 + b) / a - c) ((2 * y + 0) / a - 0) y :=
    ((((hasDerivAt_pow 2 y).congr_deriv (by norm_num)).add
      (hasDerivAt_const y b)).div_const a).sub (hasDerivAt_const y c)
  rw [hd.deriv]; ring

private lemma deriv_linearPlanarHamiltonian_pos_zero (e m E_x E_y : ℝ) (p x : Fin 2 → ℝ) :
    deriv (fun x₀ ↦ linearPlanarHamiltonian e m E_x E_y p (Function.update x 0 x₀)) (x 0) =
      -(e * E_x * x 0) := by
  have hfun : (fun x₀ ↦ linearPlanarHamiltonian e m E_x E_y p (Function.update x 0 x₀)) =
      fun u ↦ (p 0 ^ 2 + p 1 ^ 2) / (2 * m) -
        ((e * E_x) * u ^ 2 + e * (E_y * x 1 ^ 2)) / 2 := funext fun u ↦ by
    simp only [linearPlanarHamiltonian_apply, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  rw [hfun, deriv_const_sub_mul_quad]

private lemma deriv_linearPlanarHamiltonian_pos_one (e m E_x E_y : ℝ) (p x : Fin 2 → ℝ) :
    deriv (fun x₁ ↦ linearPlanarHamiltonian e m E_x E_y p (Function.update x 1 x₁)) (x 1) =
      -(e * E_y * x 1) := by
  have hfun : (fun x₁ ↦ linearPlanarHamiltonian e m E_x E_y p (Function.update x 1 x₁)) =
      fun u ↦ (p 0 ^ 2 + p 1 ^ 2) / (2 * m) -
        ((e * E_y) * u ^ 2 + e * (E_x * x 0 ^ 2)) / 2 := funext fun u ↦ by
    simp only [linearPlanarHamiltonian_apply, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    ring
  rw [hfun, deriv_const_sub_mul_quad]

private lemma deriv_linearPlanarHamiltonian_mom_zero (e m E_x E_y : ℝ) (p x : Fin 2 → ℝ) :
    deriv (fun p₀ ↦ linearPlanarHamiltonian e m E_x E_y (Function.update p 0 p₀) x) (p 0) =
      p 0 / m := by
  have hfun : (fun p₀ ↦ linearPlanarHamiltonian e m E_x E_y (Function.update p 0 p₀) x) =
      fun u ↦ (u ^ 2 + p 1 ^ 2) / (2 * m) - e * (E_x * x 0 ^ 2 + E_y * x 1 ^ 2) / 2 :=
    funext fun u ↦ by
      simp only [linearPlanarHamiltonian_apply, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  rw [hfun, deriv_quad_add_div_sub]; exact mul_div_mul_left (p 0) m two_ne_zero

private lemma deriv_linearPlanarHamiltonian_mom_one (e m E_x E_y : ℝ) (p x : Fin 2 → ℝ) :
    deriv (fun p₁ ↦ linearPlanarHamiltonian e m E_x E_y (Function.update p 1 p₁) x) (p 1) =
      p 1 / m := by
  have hfun : (fun p₁ ↦ linearPlanarHamiltonian e m E_x E_y (Function.update p 1 p₁) x) =
      fun u ↦ (u ^ 2 + p 0 ^ 2) / (2 * m) - e * (E_x * x 0 ^ 2 + E_y * x 1 ^ 2) / 2 :=
    funext fun u ↦ by
      simp only [linearPlanarHamiltonian_apply, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
  rw [hfun, deriv_quad_add_div_sub]; exact mul_div_mul_left (p 1) m two_ne_zero

/-- The classical Hamiltonian `linearPlanarHamiltonian` solves the stationary linear-field Wigner
transport PDE (`\label{linWigEqu}`, Eq. 4) on any time set `I` whenever `m ≠ 0`. -/
theorem isLinearWignerPDESolutionOn_hamiltonian {e m B₀ B₁ E_x E_y hbar : ℝ} (hm : m ≠ 0)
    (I : Set ℝ) :
    IsLinearWignerPDESolutionOn e m B₀ B₁ E_x E_y hbar
      (fun p x _ ↦ linearPlanarHamiltonian e m E_x E_y p x) I := by
  refine isLinearWignerPDESolutionOn_iff.mpr ⟨hm, fun τ _ p x ↦ ?_⟩
  have hpy2x : mixedPartialPy2X (fun q y ↦ linearPlanarHamiltonian e m E_x E_y q y) p x = 0 := by
    rw [mixedPartialPy2X_def]
    simp_rw [deriv_linearPlanarHamiltonian_pos_zero, deriv_const]
  have hpxpyy :
      mixedPartialPxPyY (fun q y ↦ linearPlanarHamiltonian e m E_x E_y q y) p x = 0 := by
    rw [mixedPartialPxPyY_def]
    simp_rw [deriv_linearPlanarHamiltonian_pos_one, deriv_const]
  rw [liouvilleOperator_def, quantumMagneticOperator_def, hpy2x, hpxpyy, sub_zero, mul_zero]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, deriv_const, zero_add]
  rw [deriv_linearPlanarHamiltonian_pos_zero, deriv_linearPlanarHamiltonian_pos_one,
    deriv_linearPlanarHamiltonian_mom_zero, deriv_linearPlanarHamiltonian_mom_one]
  simp only [linearLorentzForce2D_zero, linearLorentzForce2D_one]
  ring

/-- Non-vacuity witness for `linearField_characteristic_dampedIntegralForm_eq` at unit parameters
`(e, m, B₀, B₁, E_x, E_y, ħ, ΔP, ΔX) = 1` using `linearPlanarHamiltonian` and
`linearLorentzPhaseFlow`. -/
theorem linearField_characteristic_dampedIntegralForm_witness :
    let fw : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ :=
      fun p x _ ↦ linearPlanarHamiltonian 1 1 1 1 p x
    let γ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ :=
      fun _ _ ↦ wignerDampingGamma 1 1 1 1 1 1
    ∃ P X : ℝ → (Fin 2 → ℝ),
      IsLinearWignerPDESolutionOn 1 1 1 1 1 1 1 fw (Set.uIcc 0 1) ∧
      ContDiff ℝ 3 (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ fw z.1.1 z.1.2 z.2) ∧
      Continuous P ∧ Continuous X ∧
      IsBackwardNewtonianTrajectory 1 (linearLorentzForce2D 1 1 1 1 1 1)
        ![1, 2] ![3, 4] 1 P X ∧
      Continuous (Function.uncurry γ) ∧
      0 < wignerDampingGamma 1 1 1 1 1 1 ∧
      fw ![1, 2] ![3, 4] 1 =
        dampedWignerIntegralRHS (fun τ ↦ γ (P τ) (X τ)) (fun τ ↦ fw (P τ) (X τ) τ)
          (fun τ ↦ quantumMagneticOperator 1 1 1 1 (fun q y ↦ fw q y τ) (P τ) (X τ)) 0 1 := by
  intro fw γ
  let Φ := linearLorentzPhaseFlow 1 1 1 1 1 1
  let P : ℝ → (Fin 2 → ℝ) := fun τ ↦ (Φ.flow τ 1 (![1, 2], ![3, 4])).1
  let X : ℝ → (Fin 2 → ℝ) := fun τ ↦ (Φ.flow τ 1 (![1, 2], ![3, 4])).2
  have hPDE : IsLinearWignerPDESolutionOn 1 1 1 1 1 1 1 fw (Set.uIcc 0 1) :=
    isLinearWignerPDESolutionOn_hamiltonian one_ne_zero (Set.uIcc 0 1)
  have hfw : ContDiff ℝ 3 (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ fw z.1.1 z.1.2 z.2) :=
    (contDiff_linearPlanarHamiltonian 1 1 1 1).of_le le_top
  have hFlowCont := continuous_linearLorentzPhaseFlow_traj 1 1 1 1 1 1 1 (![1, 2], ![3, 4])
  have hP : Continuous P := continuous_fst.comp hFlowCont
  have hX : Continuous X := continuous_snd.comp hFlowCont
  have hTraj : IsBackwardNewtonianTrajectory 1 (linearLorentzForce2D 1 1 1 1 1 1)
      ![1, 2] ![3, 4] 1 P X := Φ.isBackward_flow 1 (![1, 2], ![3, 4])
  have hγ : Continuous (Function.uncurry γ) := continuous_const
  have hpos : 0 < wignerDampingGamma 1 1 1 1 1 1 := by
    rw [wignerDampingGamma_def]; norm_num
  exact ⟨P, X, hPDE, hfw, hP, hX, hTraj, hγ, hpos,
    (linearField_characteristic_dampedIntegralForm_eq hTraj hP hX hγ hfw hPDE).1⟩

end Papers.arxiv_2310_08376
