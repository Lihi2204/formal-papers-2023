module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis do A. Soares, Amaro G. Barreto,
   Frederico W. Tavares, "Exponential Integrators for Phase-Field Equations using
   Pseudo-spectral Methods: A Python Implementation", arXiv:2305.08998,
   https://arxiv.org/abs/2305.08998. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PeriodicBox.Regularity
public import Papers.arxiv_2305_08998.SpectralDuhamel

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Variational Phase-Field Operators, Periodic Green Identities, and Cahn–Hilliard Model

Formalization of the spatial calculus, periodic integration by parts, and Cahn–Hilliard
variational formulation in Section 2.1 ("Phase-Field Models with Conserved Order Parameters") of
Elvis do A. Soares, Amaro G. Barreto Jr., and Frederico W. Tavares (`arXiv:2305.08998`):

1. **Spatial differential operators and conserved order parameter dynamics**:
   coordinate partial derivative `partialDeriv`, spatial gradient `boxGrad`, divergence `boxDiv`,
   biharmonic `boxBiharmonic`, iterated poly-Laplacian `polyLaplacian`, and the conserved
   gradient-flow PDE predicate `IsConservedOrderParameterSol`.
2. **Periodic box integration by parts and Green identities**:
   product integration by parts, periodic divergence theorem, gradient-divergence Green identity,
   and self-adjointness of `boxLaplacian` and `boxBiharmonic` on `(0, L)^d`.
3. **Cahn–Hilliard variational model**:
   double-well density `chDoubleWell`, its derivative `chDoubleWellDeriv`, free-energy functional
   `chFreeEnergy`, chemical potential `chChemPot`, Gateaux first-variation identity
   `hasDerivAt_chFreeEnergy_variation`, and fourth-order PDE reduction `chDynamics_eq_conserved`.

## Main declarations

* `Papers.arxiv_2305_08998.partialDeriv`, `boxGrad`, `boxDiv`, `boxBiharmonic`,
  `polyLaplacian`, `boxDiv_boxGrad_eq_boxLaplacian`, `IsConservedOrderParameterSol`.
* `Papers.arxiv_2305_08998.integral_partialDeriv_mul_eq_neg`, `integral_boxDiv_eq_zero`,
  `integral_mul_boxDiv_eq_neg`, `integral_boxLaplacian_mul_eq_neg_sum`,
  `integral_boxLaplacian_mul_eq_mul_boxLaplacian`,
  `integral_boxBiharmonic_mul_eq_mul_boxBiharmonic`.
* `Papers.arxiv_2305_08998.chDoubleWell`, `chDoubleWellDeriv`, `hasDerivAt_chDoubleWell`,
  `chFreeEnergy`, `chChemPot`, `hasDerivAt_chFreeEnergy_variation`, `chDynamics_eq_conserved`.

## Source correspondence

* `main.tex` (Section 2.1, lines 87–108):
  * `\label{eq:conserved_order_parameter_equation}`, lines 91–96:
    `partialDeriv`, `boxGrad`, `boxDiv`, `IsConservedOrderParameterSol`.
  * `\label{eq:ch_free-energy}`, lines 98–108:
    `chDoubleWell`, `chDoubleWellDeriv`, `chFreeEnergy`, `chChemPot`,
    `hasDerivAt_chFreeEnergy_variation`, `chDynamics_eq_conserved`.

## Formalization Notes

See `Papers/arxiv_2305_08998/FreeEnergyDissipation.lean` and `README.md#formalization-notes`
for the sign erratum in `\label{eq:free-energy-evolution}` (line 127).
-/

public section

open Filter MeasureTheory Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2305_08998

/-! ### 1. Spatial Differential Operators and Conserved Order Parameter Equation -/

section SpatialOperators

variable {d : ℕ}

/-- Coordinate partial derivative `∂_j f(x)` along the `j`-th standard basis vector. -/
@[expose] noncomputable def partialDeriv (j : Fin d) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single j 1)

/-- Definitional formula for `partialDeriv`. -/
theorem partialDeriv_def (j : Fin d) (f : (Fin d → ℝ) → ℝ) :
    partialDeriv j f = fun x ↦ fderiv ℝ f x (Pi.single j 1) := rfl

/-- Evaluation formula for `partialDeriv`. -/
@[simp, grind =]
theorem partialDeriv_apply (j : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    partialDeriv j f x = fderiv ℝ f x (Pi.single j 1) := rfl

/-- Spatial gradient vector `∇ f(x) = (∂_0 f(x), ..., ∂_{d-1} f(x))` on `Fin d → ℝ`. -/
@[expose] noncomputable def boxGrad (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ partialDeriv j f x

/-- Definitional formula for `boxGrad`. -/
theorem boxGrad_def (f : (Fin d → ℝ) → ℝ) :
    boxGrad f = fun x j ↦ partialDeriv j f x := rfl

/-- Evaluation formula for `boxGrad`. -/
@[simp, grind =]
theorem boxGrad_apply (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (j : Fin d) :
    boxGrad f x j = partialDeriv j f x := rfl

/-- Spatial divergence `∇ · F(x) = ∑ j, ∂_j (F · j)(x)` on `Fin d → ℝ`. -/
@[expose] noncomputable def boxDiv (F : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, partialDeriv j (fun y ↦ F y j) x

/-- Definitional formula for `boxDiv`. -/
theorem boxDiv_def (F : (Fin d → ℝ) → Fin d → ℝ) :
    boxDiv F = fun x ↦ ∑ j : Fin d, partialDeriv j (fun y ↦ F y j) x := rfl

/-- Evaluation formula for `boxDiv`. -/
@[simp, grind =]
theorem boxDiv_apply (F : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) :
    boxDiv F x = ∑ j : Fin d, partialDeriv j (fun y ↦ F y j) x := rfl

/-- Divergence of the spatial gradient equals the spatial Laplacian `boxLaplacian`. -/
theorem boxDiv_boxGrad_eq_boxLaplacian (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    boxDiv (boxGrad f) x = boxLaplacian f x := by
  simp only [boxDiv_apply, boxGrad_apply, partialDeriv_apply, boxLaplacian_apply]

/-- Spatial biharmonic operator `Δ² f = Δ (Δ f)` on `Fin d → ℝ`. -/
@[expose] noncomputable def boxBiharmonic (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  boxLaplacian (boxLaplacian f) x

/-- Definitional formula for `boxBiharmonic`. -/
theorem boxBiharmonic_def (f : (Fin d → ℝ) → ℝ) :
    boxBiharmonic f = fun x ↦ boxLaplacian (boxLaplacian f) x := rfl

/-- Evaluation formula for `boxBiharmonic`. -/
@[simp, grind =]
theorem boxBiharmonic_apply (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    boxBiharmonic f x = boxLaplacian (boxLaplacian f) x := rfl

/-- Iterated poly-Laplacian operator `Δ^n f = boxLaplacian^[n] f` on `Fin d → ℝ`. -/
@[expose] noncomputable def polyLaplacian (n : ℕ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  boxLaplacian^[n] f x

/-- Definitional formula for `polyLaplacian`. -/
theorem polyLaplacian_def (n : ℕ) (f : (Fin d → ℝ) → ℝ) :
    polyLaplacian n f = boxLaplacian^[n] f := rfl

/-- Evaluation formula for `polyLaplacian`. -/
@[simp, grind =]
theorem polyLaplacian_apply (n : ℕ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    polyLaplacian n f x = boxLaplacian^[n] f x := rfl

/-- The biharmonic operator coincides with `polyLaplacian 2`. -/
theorem boxBiharmonic_eq_polyLaplacian_two (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    boxBiharmonic f x = polyLaplacian 2 f x := rfl

/-- Linearity of `partialDeriv` under `f + ε • g` for `C^1` functions. -/
theorem partialDeriv_add_smul {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (ε : ℝ) (j : Fin d) (x : Fin d → ℝ) :
    partialDeriv j (f + ε • g) x = partialDeriv j f x + ε * partialDeriv j g x := by
  have hfd := ((hf.differentiable one_ne_zero x).hasFDerivAt).add
    (((hg.differentiable one_ne_zero x).hasFDerivAt).const_smul ε)
  simpa [partialDeriv_apply, smul_eq_mul] using DFunLike.congr_fun hfd.fderiv (Pi.single j 1)

/-- Divergence of a constant scalar multiple of a gradient equals `M₀ * boxLaplacian μ`. -/
theorem boxDiv_const_smul_boxGrad (M₀ : ℝ) {μ : (Fin d → ℝ) → ℝ} (hμ : ContDiff ℝ 2 μ)
    (x : Fin d → ℝ) :
    boxDiv (fun y ↦ M₀ • boxGrad μ y) x = M₀ * boxLaplacian μ x := by
  rw [boxDiv_apply, boxLaplacian_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ μ y (Pi.single j 1)) := by
    change ContDiff ℝ 1 ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ μ)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp
      (hμ.fderiv_right (m := 1) le_rfl)
  have hfd := ((h1.differentiable one_ne_zero x).hasFDerivAt).const_smul M₀
  have hval := DFunLike.congr_fun hfd.fderiv (Pi.single j 1)
  have hfun : (M₀ • fun y ↦ fderiv ℝ μ y (Pi.single j 1)) =
      fun y ↦ M₀ * fderiv ℝ μ y (Pi.single j 1) := rfl
  rw [hfun] at hval
  simpa [partialDeriv_apply, boxGrad_apply, smul_eq_mul] using hval

/-- Classical solution predicate on `(0, L)^d` for the conserved order parameter equation
`∂_t η(x, t) = ∇_x · (M(η(x, t)) ∇_x (δF(η(·, t))(x)))`. -/
@[expose] def IsConservedOrderParameterSol (L : ℝ) (M : ℝ → ℝ)
    (δF : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ) (η : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (t : ℝ) (x : Fin d → ℝ),
    x ∈ PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L) →
      HasDerivAt (fun τ ↦ η τ x)
        (boxDiv (fun y ↦ M (η t y) • boxGrad (δF (η t)) y) x) t

/-- Definitional unfolding of `IsConservedOrderParameterSol`. -/
theorem isConservedOrderParameterSol_def (L : ℝ) (M : ℝ → ℝ)
    (δF : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ) (η : ℝ → (Fin d → ℝ) → ℝ) :
    IsConservedOrderParameterSol L M δF η =
      (∀ (t : ℝ) (x : Fin d → ℝ),
        x ∈ PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L) →
          HasDerivAt (fun τ ↦ η τ x)
            (boxDiv (fun y ↦ M (η t y) • boxGrad (δF (η t)) y) x) t) := rfl

/-- Pointwise characterization of `IsConservedOrderParameterSol`. -/
@[simp, grind =]
theorem isConservedOrderParameterSol_iff {L : ℝ} {M : ℝ → ℝ}
    {δF : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ} {η : ℝ → (Fin d → ℝ) → ℝ} :
    IsConservedOrderParameterSol L M δF η ↔
      ∀ (t : ℝ) (x : Fin d → ℝ),
        x ∈ PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L) →
          HasDerivAt (fun τ ↦ η τ x)
            (boxDiv (fun y ↦ M (η t y) • boxGrad (δF (η t)) y) x) t := Iff.rfl

/-- Any field satisfying the conserved gradient-flow PDE globally on `Fin d → ℝ` satisfies
`IsConservedOrderParameterSol L M δF η`. -/
theorem isConservedOrderParameterSol_of_forall (L : ℝ) (M : ℝ → ℝ)
    (δF : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ) (η : ℝ → (Fin d → ℝ) → ℝ)
    (h : ∀ (t : ℝ) (x : Fin d → ℝ),
      HasDerivAt (fun τ ↦ η τ x)
        (boxDiv (fun y ↦ M (η t y) • boxGrad (δF (η t)) y) x) t) :
    IsConservedOrderParameterSol L M δF η :=
  fun t x _ ↦ h t x

end SpatialOperators

/-! ### 2. Periodic Box Integration by Parts and Green Identities -/

section PeriodicIBP

variable {d : ℕ}

/-- Any continuous function is integrable on the periodic box `(0, L)^d`. -/
theorem integrableOn_boxDomain_of_continuous {E : Type*} [NormedAddCommGroup E]
    (L : ℝ) {f : (Fin d → ℝ) → E} (hf : Continuous f) :
    IntegrableOn f (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume := by
  by_cases hL : 0 < L
  · let K : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 L
    have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsub : PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L) ⊆ K := fun x hx j _ ↦
      Set.Ioo_subset_Icc_self (PeriodicBox.mem_boxDomain.1 hx j)
    exact (hf.continuousOn.integrableOn_compact hK).mono_set hsub
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact (hf.continuousOn.integrableOn_compact isCompact_univ).mono_set (Set.subset_univ _)
    · have hempty : PeriodicBox.boxDomain (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ L) = ∅ := by
        ext x
        simp only [PeriodicBox.mem_boxDomain, Set.mem_empty_iff_false, iff_false, not_forall,
          not_and]
        refine ⟨⟨0, hd⟩, fun h0 ↦ ?_⟩
        linarith
      rw [hempty]
      exact integrableOn_empty

private theorem continuous_finset_sum' {ι α : Type*} [TopologicalSpace α] (I : Finset ι)
    (F : ι → α → ℝ) (hF : ∀ i ∈ I, Continuous (F i)) :
    Continuous fun x ↦ ∑ i ∈ I, F i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a I ha ih =>
    have hsplit : (fun x ↦ ∑ i ∈ insert a I, F i x) = fun x ↦ F a x + ∑ i ∈ I, F i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsplit]
    exact (hF a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private theorem integrableOn_finset_sum {ι : Type*} {s : Set (Fin d → ℝ)} (I : Finset ι)
    (F : ι → (Fin d → ℝ) → ℝ) (hF : ∀ i ∈ I, IntegrableOn (F i) s volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ I, F i x) s volume := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have hsplit : (fun x ↦ ∑ i ∈ insert a I, F i x) = fun x ↦ F a x + ∑ i ∈ I, F i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsplit]
    exact (hF a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private theorem setIntegral_finset_sum {ι : Type*} {s : Set (Fin d → ℝ)} (I : Finset ι)
    (F : ι → (Fin d → ℝ) → ℝ) (hF : ∀ i ∈ I, IntegrableOn (F i) s volume) :
    (∫ x in s, ∑ i ∈ I, F i x) = ∑ i ∈ I, ∫ x in s, F i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have hsplit : (fun x ↦ ∑ i ∈ insert a I, F i x) = fun x ↦ F a x + ∑ i ∈ I, F i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsplit, integral_add (hF a (Finset.mem_insert_self a I))
      (integrableOn_finset_sum I F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Coordinate partial derivative preserves `ContDiff ℝ k` when the input is
`ContDiff ℝ (k + 1)`. -/
theorem contDiff_partialDeriv {k : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (k + 1 : ℕ) f) (j : Fin d) :
    ContDiff ℝ k (partialDeriv j f) := by
  change ContDiff ℝ k ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ f)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp
    (hf.fderiv_right (m := k) (by exact_mod_cast le_rfl))

/-- Coordinate partial derivatives of an `L`-periodic `C^1` function remain `L`-periodic. -/
theorem periodic_partialDeriv (L : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hper : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * L) = f x) (j : Fin d) :
    ∀ x (n : Fin d → ℤ),
      partialDeriv j f (fun i ↦ x i + (n i : ℝ) * L) = partialDeriv j f x := by
  intro x n
  let shift : Fin d → ℝ := fun i ↦ (n i : ℝ) * L
  have hdiff := (hf.differentiable one_ne_zero (x + shift)).hasFDerivAt
  have hd0 := hdiff.comp x ((hasFDerivAt_id x).add_const shift)
  rw [ContinuousLinearMap.comp_id] at hd0
  have hfun : (f ∘ fun y ↦ id y + shift) = f := funext fun y ↦ hper y n
  rw [hfun] at hd0
  exact DFunLike.congr_fun
    (hd0.fderiv.symm.trans (hf.differentiable one_ne_zero x).hasFDerivAt.fderiv) (Pi.single j 1)

/-- The spatial Laplacian maps `ContDiff ℝ (k + 2)` functions to `ContDiff ℝ k`. -/
theorem contDiff_boxLaplacian_of_succ {k : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (k + 2 : ℕ) f) : ContDiff ℝ k (boxLaplacian f) := by
  have hfn : boxLaplacian f = fun x ↦ ∑ j : Fin d, partialDeriv j (partialDeriv j f) x := rfl
  rw [hfn]
  refine ContDiff.sum fun j _ ↦ ?_
  exact contDiff_partialDeriv (k := k)
    (contDiff_partialDeriv (k := k + 1) (by simpa [Nat.add_assoc] using hf) j) j

/-- The spatial Laplacian of an `L`-periodic `C^2` function remains `L`-periodic. -/
theorem periodic_boxLaplacian_of_contDiff (L : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hper : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * L) = f x) :
    ∀ x (n : Fin d → ℤ), boxLaplacian f (fun i ↦ x i + (n i : ℝ) * L) = boxLaplacian f x := by
  intro x n
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  exact periodic_partialDeriv L (contDiff_partialDeriv (k := 1) hf j)
    (periodic_partialDeriv L h1 hper j) j x n

private theorem hasDerivAt_insertNth {n : ℕ} (j : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ j.insertNth (α := fun _ ↦ ℝ) τ y) (Pi.single j 1) t := by
  have hfn : (fun τ : ℝ ↦ j.insertNth (α := fun _ ↦ ℝ) τ y) =
      fun τ : ℝ ↦ j.insertNth (α := fun _ ↦ ℝ) 0 y + τ • Pi.single j 1 := by
    ext τ i
    rcases eq_or_ne i j with rfl | hne
    · simp
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hne
      simp [Fin.succAbove_ne]
  rw [hfn]
  simpa using ((hasDerivAt_id t).smul_const
    (Pi.single (M := fun _ : Fin (n + 1) ↦ ℝ) j (1 : ℝ))).const_add
    (j.insertNth (α := fun _ ↦ ℝ) 0 y)

private theorem intervalIntegral_partialDeriv_mul_eq_neg {n : ℕ} {L : ℝ} (hL : 0 < L)
    {f g : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hper_f : ∀ x (m : Fin (n + 1) → ℤ), f (fun i ↦ x i + (m i : ℝ) * L) = f x)
    (hper_g : ∀ x (m : Fin (n + 1) → ℤ), g (fun i ↦ x i + (m i : ℝ) * L) = g x)
    (j : Fin (n + 1)) (y : Fin n → ℝ) :
    ∫ t in Set.Ioo 0 L,
        partialDeriv j f (j.insertNth t y) * g (j.insertNth t y) =
      - ∫ t in Set.Ioo 0 L,
          f (j.insertNth t y) * partialDeriv j g (j.insertNth t y) := by
  let u : ℝ → ℝ := fun t ↦ f (j.insertNth t y)
  let u' : ℝ → ℝ := fun t ↦ partialDeriv j f (j.insertNth t y)
  let v : ℝ → ℝ := fun t ↦ g (j.insertNth t y)
  let v' : ℝ → ℝ := fun t ↦ partialDeriv j g (j.insertNth t y)
  have hins : Continuous fun t : ℝ ↦ j.insertNth (α := fun _ ↦ ℝ) t y :=
    continuous_pi fun i ↦ by
      rcases eq_or_ne i j with rfl | hne
      · simpa using continuous_id'
      · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hne
        simpa using continuous_const
  have hu : ∀ t ∈ Set.uIcc 0 L, HasDerivAt u (u' t) t := fun t _ ↦
    (hf.differentiable one_ne_zero (j.insertNth t y)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_insertNth j y t)
  have hv : ∀ t ∈ Set.uIcc 0 L, HasDerivAt v (v' t) t := fun t _ ↦
    (hg.differentiable one_ne_zero (j.insertNth t y)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_insertNth j y t)
  have hcont_u' : Continuous u' := (contDiff_partialDeriv (k := 0) hf j).continuous.comp hins
  have hcont_v' : Continuous v' := (contDiff_partialDeriv (k := 0) hg j).continuous.comp hins
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hcont_u'.intervalIntegrable 0 L) (hcont_v'.intervalIntegrable 0 L)
  have hshift : j.insertNth (α := fun _ ↦ ℝ) L y =
      fun i ↦ j.insertNth (α := fun _ ↦ ℝ) 0 y i +
        ((Pi.single j (1 : ℤ) : Fin (n + 1) → ℤ) i : ℝ) * L := by
    ext i
    rcases eq_or_ne i j with rfl | hne
    · simp
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hne
      simp [Fin.succAbove_ne]
  have hbd : u L * v L - u 0 * v 0 = 0 := by
    have huL : u L = u 0 := by dsimp [u]; rw [hshift, hper_f]
    have hvL : v L = v 0 := by dsimp [v]; rw [hshift, hper_g]
    rw [huL, hvL, sub_self]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hL.le,
    ← intervalIntegral.integral_of_le hL.le]
  linarith

/-- Product integration by parts on `(0, L)^d` for `C^1` `L`-periodic functions `f` and `g`. -/
theorem integral_partialDeriv_mul_eq_neg {L : ℝ} (hL : 0 < L) {f g : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hper_f : ∀ x (n : Fin d → ℤ), f (fun i ↦ x i + (n i : ℝ) * L) = f x)
    (hper_g : ∀ x (n : Fin d → ℤ), g (fun i ↦ x i + (n i : ℝ) * L) = g x) (j : Fin d) :
    ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), partialDeriv j f x * g x =
      - ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), f x * partialDeriv j g x := by
  cases d with
  | zero => exact j.elim0
  | succ n =>
    have : IsFiniteMeasure (volume.restrict (PeriodicBox.boxDomain (fun _ : Fin (n + 1) ↦ (0 : ℝ))
        (fun _ ↦ L))) := PeriodicBox.isFiniteMeasure_boxDomain (fun _ ↦ hL)
    let e : (Fin n → ℝ) × ℝ ≃ᵐ (Fin (n + 1) → ℝ) :=
      MeasurableEquiv.prodComm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm
    have hem : MeasurePreserving e (volume.prod volume) volume :=
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm).comp
        Measure.measurePreserving_swap
    have he_val (y : Fin n → ℝ) (t : ℝ) : e (y, t) = j.insertNth t y := rfl
    have he_pre : e ⁻¹' PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L) =
        PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L) ×ˢ Set.Ioo 0 L := by
      ext ⟨y, t⟩
      simp only [Set.mem_preimage, he_val, PeriodicBox.mem_boxDomain, Set.mem_prod, Set.mem_Ioo,
        j.forall_iff_succAbove, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      tauto
    have hsplit (h : (Fin (n + 1) → ℝ) → ℝ) (hh : Continuous h) :
        ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), h x =
          ∫ y in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
            ∫ t in Set.Ioo 0 L, h (j.insertNth t y) := by
      have hint := integrableOn_boxDomain_of_continuous L hh
      have hint_prod : IntegrableOn (fun p ↦ h (e p))
          (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L) ×ˢ Set.Ioo 0 L)
          (volume.prod volume) := by
        rw [← he_pre]
        exact (hem.integrableOn_comp_preimage e.measurableEmbedding).2 hint
      rw [← hem.setIntegral_preimage_emb e.measurableEmbedding h
        (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)), he_pre,
        setIntegral_prod (fun p ↦ h (e p)) hint_prod]
      rfl
    have hc1 : Continuous fun x ↦ partialDeriv j f x * g x :=
      (contDiff_partialDeriv (k := 0) hf j).continuous.mul hg.continuous
    have hc2 : Continuous fun x ↦ f x * partialDeriv j g x :=
      hf.continuous.mul (contDiff_partialDeriv (k := 0) hg j).continuous
    rw [hsplit _ hc1, hsplit _ hc2, ← integral_neg]
    exact setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun y _ ↦
      intervalIntegral_partialDeriv_mul_eq_neg hL hf hg hper_f hper_g j y

/-- Divergence theorem on `(0, L)^d`: the integral of `boxDiv F` vanishes for any `C^1`
`L`-periodic vector field `F`. -/
theorem integral_boxDiv_eq_zero {L : ℝ} (hL : 0 < L) {F : (Fin d → ℝ) → Fin d → ℝ}
    (hF : ∀ j, ContDiff ℝ 1 (fun x ↦ F x j))
    (hper : ∀ x (n : Fin d → ℤ), F (fun i ↦ x i + (n i : ℝ) * L) = F x) :
    ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), boxDiv F x = 0 := by
  have hint : ∀ j ∈ Finset.univ, IntegrableOn (fun x ↦ partialDeriv j (fun y ↦ F y j) x)
      (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume := fun j _ ↦
    integrableOn_boxDomain_of_continuous L (contDiff_partialDeriv (k := 0) (hF j) j).continuous
  rw [boxDiv_def, setIntegral_finset_sum Finset.univ _ hint]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hibp := integral_partialDeriv_mul_eq_neg hL (hF j) (contDiff_const (c := (1 : ℝ)))
    (fun x n ↦ congrFun (hper x n) j) (fun _ _ ↦ rfl) j
  simpa [partialDeriv_apply] using hibp

/-- Green's first divergence identity on `(0, L)^d`:
`∫ φ (∇ · F) = - ∫ ∑ j, (∂_j φ) F_j` for `C^1` `L`-periodic `φ` and `F`. -/
theorem integral_mul_boxDiv_eq_neg {L : ℝ} (hL : 0 < L) {φ : (Fin d → ℝ) → ℝ}
    {F : (Fin d → ℝ) → Fin d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hF : ∀ j, ContDiff ℝ 1 (fun x ↦ F x j))
    (hper_φ : ∀ x (n : Fin d → ℤ), φ (fun i ↦ x i + (n i : ℝ) * L) = φ x)
    (hper_F : ∀ x (n : Fin d → ℤ), F (fun i ↦ x i + (n i : ℝ) * L) = F x) :
    ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), φ x * boxDiv F x =
      - ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
          ∑ j : Fin d, partialDeriv j φ x * F x j := by
  have hint1 : ∀ j ∈ Finset.univ, IntegrableOn (fun x ↦ φ x * partialDeriv j (fun y ↦ F y j) x)
      (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume := fun j _ ↦
    integrableOn_boxDomain_of_continuous L
      (hφ.continuous.mul (contDiff_partialDeriv (k := 0) (hF j) j).continuous)
  have hint2 : ∀ j ∈ Finset.univ, IntegrableOn (fun x ↦ partialDeriv j φ x * F x j)
      (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume := fun j _ ↦
    integrableOn_boxDomain_of_continuous L
      ((contDiff_partialDeriv (k := 0) hφ j).continuous.mul (hF j).continuous)
  have hmul : (fun x ↦ φ x * boxDiv F x) =
      fun x ↦ ∑ j : Fin d, φ x * partialDeriv j (fun y ↦ F y j) x := by
    ext x; simp [boxDiv_apply, Finset.mul_sum]
  rw [hmul, setIntegral_finset_sum Finset.univ _ hint1,
    setIntegral_finset_sum Finset.univ _ hint2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hibp := integral_partialDeriv_mul_eq_neg hL (hF j) hφ
    (fun x n ↦ congrFun (hper_F x n) j) hper_φ j
  have hcomm : (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
      φ x * partialDeriv j (fun y ↦ F y j) x) =
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        partialDeriv j (fun y ↦ F y j) x * φ x :=
    setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦ mul_comm _ _
  have hcomm2 : (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
      F x j * partialDeriv j φ x) =
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        partialDeriv j φ x * F x j :=
    setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦ mul_comm _ _
  rw [hcomm, hibp, hcomm2]

/-- Green's first identity for `boxLaplacian` on `(0, L)^d`:
`∫ (Δ u) v = - ∫ ∑ j, (∂_j u)(∂_j v)`. -/
theorem integral_boxLaplacian_mul_eq_neg_sum {L : ℝ} (hL : 0 < L) {u v : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hper_u : ∀ x (n : Fin d → ℤ), u (fun i ↦ x i + (n i : ℝ) * L) = u x)
    (hper_v : ∀ x (n : Fin d → ℤ), v (fun i ↦ x i + (n i : ℝ) * L) = v x) :
    ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), boxLaplacian u x * v x =
      - ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
          ∑ j : Fin d, partialDeriv j u x * partialDeriv j v x := by
  have hcomm : (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), boxLaplacian u x * v x) =
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        v x * boxDiv (fun y j ↦ partialDeriv j u y) x :=
    setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦ by
      rw [← boxGrad_def u, boxDiv_boxGrad_eq_boxLaplacian, mul_comm]
  rw [hcomm, integral_mul_boxDiv_eq_neg hL hv (fun j ↦ contDiff_partialDeriv (k := 1) hu j) hper_v
    (fun x n ↦ funext fun j ↦
      periodic_partialDeriv L (hu.of_le (by norm_num)) hper_u j x n)]
  congr 1
  refine setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Green's second identity (symmetry of `boxLaplacian`) on `(0, L)^d`:
`∫ (Δ u) v = ∫ u (Δ v)` for `C^2` `L`-periodic functions `u` and `v`. -/
theorem integral_boxLaplacian_mul_eq_mul_boxLaplacian {L : ℝ} (hL : 0 < L)
    {u v : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hper_u : ∀ x (n : Fin d → ℤ), u (fun i ↦ x i + (n i : ℝ) * L) = u x)
    (hper_v : ∀ x (n : Fin d → ℤ), v (fun i ↦ x i + (n i : ℝ) * L) = v x) :
    ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), boxLaplacian u x * v x =
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), u x * boxLaplacian v x := by
  have h1 := integral_boxLaplacian_mul_eq_neg_sum hL hu (hv.of_le (by norm_num)) hper_u hper_v
  have h2 := integral_boxLaplacian_mul_eq_neg_sum hL hv (hu.of_le (by norm_num)) hper_v hper_u
  have hsym : (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
      ∑ j : Fin d, partialDeriv j u x * partialDeriv j v x) =
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        ∑ j : Fin d, partialDeriv j v x * partialDeriv j u x :=
    setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hcomm : (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), u x * boxLaplacian v x) =
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), boxLaplacian v x * u x :=
    setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦ mul_comm _ _
  rw [h1, hsym, ← h2, hcomm]

/-- Self-adjointness of the biharmonic operator `boxBiharmonic` on `(0, L)^d` for `C^4`
`L`-periodic functions `u` and `v`: `∫ (Δ² u) v = ∫ u (Δ² v)`. -/
theorem integral_boxBiharmonic_mul_eq_mul_boxBiharmonic {L : ℝ} (hL : 0 < L)
    {u v : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v)
    (hper_u : ∀ x (n : Fin d → ℤ), u (fun i ↦ x i + (n i : ℝ) * L) = u x)
    (hper_v : ∀ x (n : Fin d → ℤ), v (fun i ↦ x i + (n i : ℝ) * L) = v x) :
    ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), boxBiharmonic u x * v x =
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), u x * boxBiharmonic v x := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have hlu : ContDiff ℝ 2 (boxLaplacian u) :=
    contDiff_boxLaplacian_of_succ (k := 2) (show ContDiff ℝ (2 + 2 : ℕ) u from hu)
  have hlv : ContDiff ℝ 2 (boxLaplacian v) :=
    contDiff_boxLaplacian_of_succ (k := 2) (show ContDiff ℝ (2 + 2 : ℕ) v from hv)
  rw [boxBiharmonic_def,
    integral_boxLaplacian_mul_eq_mul_boxLaplacian hL hlu hv2
      (periodic_boxLaplacian_of_contDiff L hu2 hper_u) hper_v,
    integral_boxLaplacian_mul_eq_mul_boxLaplacian hL hu2 hlv
      hper_u (periodic_boxLaplacian_of_contDiff L hv2 hper_v)]
  rfl

end PeriodicIBP

/-! ### 3. Space-Time Differentiation Helpers for Box Functionals -/

section BoxCalculusHelpers

variable {d : ℕ}

private theorem hasDerivAt_uncurry_fst {g : ℝ → (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (t : ℝ) (x : Fin d → ℝ) :
    HasDerivAt (fun τ ↦ g τ x) (fderiv ℝ (Function.uncurry g) (t, x) (1, 0)) t := by
  have hfd := ((hg.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  change HasDerivAt (fun τ ↦ g τ x) _ t at hfd
  exact hfd

/-- Joint space-time continuity of the partial time derivative `∂_t g(t, x)` for `C^1` maps. -/
theorem continuous_uncurry_timeDeriv {g : ℝ → (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) :
    Continuous (Function.uncurry fun t x ↦ deriv (fun τ ↦ g τ x) t) := by
  have heq : (Function.uncurry fun t x ↦ deriv (fun τ ↦ g τ x) t) =
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))) ∘
        fderiv ℝ (Function.uncurry g) := by
    ext ⟨t, x⟩; exact (hasDerivAt_uncurry_fst hg t x).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))).continuous.comp
    (hg.continuous_fderiv one_ne_zero)

/-- Differentiation under the integral sign on `(0, L)^d` for jointly continuous `g` and `∂_t g`. -/
theorem hasDerivAt_boxIntegral_of_continuous_deriv {L : ℝ} (hL : 0 < L)
    {g g' : ℝ → (Fin d → ℝ) → ℝ}
    (hg_cont : Continuous (Function.uncurry g))
    (hg'_cont : Continuous (Function.uncurry g'))
    (hdiff : ∀ t x, HasDerivAt (fun τ ↦ g τ x) (g' t x) t) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), g t x)
      (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), g' t₀ x) t₀ := by
  let D : Set (Fin d → ℝ) := PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)
  let μ : Measure (Fin d → ℝ) := volume.restrict D
  have : IsFiniteMeasure μ := PeriodicBox.isFiniteMeasure_boxDomain (fun _ ↦ hL)
  let K : Set (ℝ × (Fin d → ℝ)) :=
    Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.univ.pi (fun _ ↦ Set.Icc 0 L)
  have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hK_ne : K.Nonempty := ⟨(t₀, 0), ⟨by linarith, by linarith⟩, fun _ _ ↦ ⟨le_rfl, hL.le⟩⟩
  obtain ⟨p₀, _, hp₀⟩ := hK_compact.exists_isMaxOn hK_ne hg'_cont.norm.continuousOn
  let M : ℝ := ‖g' p₀.1 p₀.2‖
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (g t) μ :=
    Eventually.of_forall fun t ↦
      (hg_cont.comp ((continuous_const (y := t)).prodMk continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (g t₀) μ :=
    integrableOn_boxDomain_of_continuous L
      (hg_cont.comp ((continuous_const (y := t₀)).prodMk continuous_id))
  have hF'_meas : AEStronglyMeasurable (g' t₀) μ :=
    (hg'_cont.comp ((continuous_const (y := t₀)).prodMk continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ 1, ‖g' t x‖ ≤ M := by
    filter_upwards [ae_restrict_mem (PeriodicBox.measurableSet_boxDomain _ _)] with x hx t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have hpt : (t, x) ∈ K := ⟨⟨by linarith, by linarith⟩,
      fun j _ ↦ Set.Ioo_subset_Icc_self (PeriodicBox.mem_boxDomain.1 hx j)⟩
    exact hp₀ hpt
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball t₀ 1, HasDerivAt (g · x) (g' t x) t :=
    Eventually.of_forall fun x t _ ↦ hdiff t x
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ one_pos)
    hF_meas hF_int hF'_meas h_bound (integrable_const M) h_diff).2

/-- Differentiation under the integral sign on `(0, L)^d` for `C^1` space-time maps. -/
theorem hasDerivAt_boxIntegral_of_contDiff_one {L : ℝ} (hL : 0 < L)
    {g : ℝ → (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g)) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), g t x)
      (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        deriv (fun τ ↦ g τ x) t₀) t₀ :=
  hasDerivAt_boxIntegral_of_continuous_deriv hL hg.continuous (continuous_uncurry_timeDeriv hg)
    (fun t x ↦ (hasDerivAt_uncurry_fst hg t x).congr_deriv
      (hasDerivAt_uncurry_fst hg t x).deriv.symm) t₀

/-- Linear variation curve `ε ↦ η + ε • ψ` is `ContDiff ℝ m` jointly in `(ε, x)`. -/
theorem contDiff_linearCurve {m : ℕ} {η ψ : (Fin d → ℝ) → ℝ}
    (hη : ContDiff ℝ m η) (hψ : ContDiff ℝ m ψ) :
    ContDiff ℝ m (Function.uncurry fun ε : ℝ ↦ η + ε • ψ) :=
  (hη.comp contDiff_snd).add (contDiff_fst.mul (hψ.comp contDiff_snd))

/-- Spatial regularity `ContDiff ℝ m` of `x ↦ ∂_t γ(t₀, x)` when `γ` is `C^{m+1}` jointly. -/
theorem contDiff_timeDeriv_at {m : ℕ} {γ : ℝ → (Fin d → ℝ) → ℝ}
    (hγ : ContDiff ℝ (m + 1 : ℕ) (Function.uncurry γ)) (t₀ : ℝ) :
    ContDiff ℝ m (fun y ↦ deriv (fun τ ↦ γ τ y) t₀) := by
  have h1 : ContDiff ℝ 1 (Function.uncurry γ) :=
    hγ.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  have heq : (fun y ↦ deriv (fun τ ↦ γ τ y) t₀) =
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))) ∘
        fderiv ℝ (Function.uncurry γ)) ∘ fun y : Fin d → ℝ ↦ (t₀, y) := by
    ext y; exact (hasDerivAt_uncurry_fst h1 t₀ y).deriv
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))).contDiff.comp
    (hγ.fderiv_right (m := m) (by exact_mod_cast le_rfl))).comp
    (contDiff_const.prodMk contDiff_id)

/-- Joint `ContDiff ℝ k` regularity of `(t, x) ↦ ∂_j (η t) x` when `η` is `C^{k+1}` jointly. -/
theorem contDiff_uncurry_partialDeriv {k : ℕ} {η : ℝ → (Fin d → ℝ) → ℝ}
    (hη : ContDiff ℝ (k + 1 : ℕ) (Function.uncurry η)) (j : Fin d) :
    ContDiff ℝ k (Function.uncurry fun t x ↦ partialDeriv j (η t) x) := by
  have h1 : ContDiff ℝ 1 (Function.uncurry η) :=
    hη.of_le (by exact_mod_cast Nat.le_add_left 1 k)
  have heq : (Function.uncurry fun t x ↦ partialDeriv j (η t) x) =
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single j 1)) ∘
        fderiv ℝ (Function.uncurry η) := by
    ext ⟨t, x⟩
    have ht_cd : ContDiff ℝ 1 (fun _ : Fin d → ℝ ↦ t) := contDiff_const
    have hfd := ((h1.differentiable one_ne_zero (t, x)).hasFDerivAt).comp x
      ((ht_cd.differentiable one_ne_zero x).hasFDerivAt.prodMk (hasFDerivAt_id x))
    change HasFDerivAt (η t) _ x at hfd
    simpa [Function.uncurry, partialDeriv_apply] using
      DFunLike.congr_fun hfd.fderiv (Pi.single j 1)
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single j 1)).contDiff.comp
    (hη.fderiv_right (m := k) (by exact_mod_cast le_rfl))

/-- Clairaut symmetry `∂_t (∂_j η(t, x)) = ∂_j (∂_t η(t, ·))(x)` for `C^2` space-time maps. -/
theorem deriv_partialDeriv_eq {η : ℝ → (Fin d → ℝ) → ℝ}
    (hη : ContDiff ℝ 2 (Function.uncurry η)) (j : Fin d) (t₀ : ℝ) (x : Fin d → ℝ) :
    deriv (fun τ ↦ partialDeriv j (η τ) x) t₀ =
      partialDeriv j (fun y ↦ deriv (fun τ ↦ η τ y) t₀) x := by
  let H := Function.uncurry η
  let u : ℝ × (Fin d → ℝ) := (1, 0)
  let v : ℝ × (Fin d → ℝ) := (0, Pi.single j 1)
  have hη1 : ContDiff ℝ 1 H := hη.of_le (by norm_num)
  have hpd_H (t : ℝ) (y : Fin d → ℝ) : partialDeriv j (η t) y = fderiv ℝ H (t, y) v := by
    have ht_cd : ContDiff ℝ 1 (fun _ : Fin d → ℝ ↦ t) := contDiff_const
    have hfd := ((hη1.differentiable one_ne_zero (t, y)).hasFDerivAt).comp y
      ((ht_cd.differentiable one_ne_zero y).hasFDerivAt.prodMk (hasFDerivAt_id y))
    change HasFDerivAt (η t) _ y at hfd
    simpa [H, v, Function.uncurry, partialDeriv_apply] using
      DFunLike.congr_fun hfd.fderiv (Pi.single j 1)
  have hdt_H (y : Fin d → ℝ) : deriv (fun τ ↦ η τ y) t₀ = fderiv ℝ H (t₀, y) u :=
    (hasDerivAt_uncurry_fst hη1 t₀ y).deriv
  have h1 : ContDiff ℝ 1 (Function.uncurry fun t y ↦ fderiv ℝ H (t, y) v) := by
    change ContDiff ℝ 1 ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ H)
    exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hη.fderiv_right (m := 1) le_rfl)
  have h2 : ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ fderiv ℝ H p u) := by
    change ContDiff ℝ 1 ((ContinuousLinearMap.apply ℝ ℝ u) ∘ fderiv ℝ H)
    exact (ContinuousLinearMap.apply ℝ ℝ u).contDiff.comp (hη.fderiv_right (m := 1) le_rfl)
  have hd1 : deriv (fun τ ↦ partialDeriv j (η τ) x) t₀ =
      fderiv ℝ (fun p ↦ fderiv ℝ H p v) (t₀, x) u := by
    simp_rw [hpd_H]
    exact (hasDerivAt_uncurry_fst h1 t₀ x).deriv
  have hd2 : partialDeriv j (fun y ↦ deriv (fun τ ↦ η τ y) t₀) x =
      fderiv ℝ (fun p ↦ fderiv ℝ H p u) (t₀, x) v := by
    simp_rw [hdt_H]
    have ht_cd : ContDiff ℝ 1 (fun _ : Fin d → ℝ ↦ t₀) := contDiff_const
    have hfd := ((h2.differentiable one_ne_zero (t₀, x)).hasFDerivAt).comp x
      ((ht_cd.differentiable one_ne_zero x).hasFDerivAt.prodMk (hasFDerivAt_id x))
    change HasFDerivAt (fun y ↦ fderiv ℝ H (t₀, y) u) _ x at hfd
    simpa [v, partialDeriv_apply] using DFunLike.congr_fun hfd.fderiv (Pi.single j 1)
  have hsym := ContDiffAt.isSymmSndFDerivAt (hη.contDiffAt (x := (t₀, x))) (n := 2) (by simp)
  have heq_fderiv : fderiv ℝ (fun p ↦ fderiv ℝ H p v) (t₀, x) u =
      fderiv ℝ (fun p ↦ fderiv ℝ H p u) (t₀, x) v := by
    have h_apply (w₁ w₂ : ℝ × (Fin d → ℝ)) :
        fderiv ℝ (fun p ↦ fderiv ℝ H p w₂) (t₀, x) w₁ = fderiv ℝ (fderiv ℝ H) (t₀, x) w₁ w₂ := by
      have hfd := ((hη.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
        (t₀, x)).hasFDerivAt
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ w₂).hasFDerivAt).comp (t₀, x) hfd
      change HasFDerivAt (fun p ↦ fderiv ℝ H p w₂) _ (t₀, x) at hcomp
      simpa using DFunLike.congr_fun hcomp.fderiv w₁
    rw [h_apply u v, h_apply v u, hsym.eq u v]
  rw [hd1, hd2, heq_fderiv]

/-- Pointwise time-differentiability of `τ ↦ ∂_j (η τ) x` with derivative
`∂_j (∂_t η(t₀, ·))(x)`. -/
theorem hasDerivAt_partialDeriv_of_contDiff_two {η : ℝ → (Fin d → ℝ) → ℝ}
    (hη : ContDiff ℝ 2 (Function.uncurry η)) (j : Fin d) (t₀ : ℝ) (x : Fin d → ℝ) :
    HasDerivAt (fun τ ↦ partialDeriv j (η τ) x)
      (partialDeriv j (fun y ↦ deriv (fun τ ↦ η τ y) t₀) x) t₀ := by
  have hd := (((contDiff_uncurry_partialDeriv (k := 1) hη j).comp
    (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable one_ne_zero t₀).hasDerivAt
  change HasDerivAt (fun τ ↦ partialDeriv j (η τ) x)
    (deriv (fun τ ↦ partialDeriv j (η τ) x) t₀) t₀ at hd
  rwa [deriv_partialDeriv_eq hη j t₀ x] at hd

end BoxCalculusHelpers

/-! ### 4. Cahn–Hilliard Free Energy, Chemical Potential, and Dynamics -/

section CahnHilliard

variable {d : ℕ}

/-- Cahn–Hilliard double-well free-energy density `f(η) = W η² (1 - η)²`. -/
@[expose] def chDoubleWell (W η : ℝ) : ℝ := W * η ^ 2 * (1 - η) ^ 2

/-- Definitional formula for `chDoubleWell`. -/
theorem chDoubleWell_def (W : ℝ) : chDoubleWell W = fun η ↦ W * η ^ 2 * (1 - η) ^ 2 := rfl

/-- Evaluation formula for `chDoubleWell`. -/
@[simp, grind =]
theorem chDoubleWell_apply (W η : ℝ) : chDoubleWell W η = W * η ^ 2 * (1 - η) ^ 2 := rfl

/-- Derivative of the Cahn–Hilliard double-well density:
`f'(η) = 2 W (η - 3 η² + 2 η³)`. -/
@[expose] def chDoubleWellDeriv (W η : ℝ) : ℝ := 2 * W * (η - 3 * η ^ 2 + 2 * η ^ 3)

/-- Definitional formula for `chDoubleWellDeriv`. -/
theorem chDoubleWellDeriv_def (W : ℝ) :
    chDoubleWellDeriv W = fun η ↦ 2 * W * (η - 3 * η ^ 2 + 2 * η ^ 3) := rfl

/-- Evaluation formula for `chDoubleWellDeriv`. -/
@[simp, grind =]
theorem chDoubleWellDeriv_apply (W η : ℝ) :
    chDoubleWellDeriv W η = 2 * W * (η - 3 * η ^ 2 + 2 * η ^ 3) := rfl

/-- Pointwise derivative `HasDerivAt (chDoubleWell W) (chDoubleWellDeriv W η) η`. -/
theorem hasDerivAt_chDoubleWell (W η : ℝ) :
    HasDerivAt (chDoubleWell W) (chDoubleWellDeriv W η) η := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * η ^ (2 - 1)) η := hasDerivAt_pow 2 η
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - η) ^ (2 - 1) * (-1)) η := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) η := by
      simpa using (hasDerivAt_id η).const_sub (1 : ℝ)
    exact (hasDerivAt_pow 2 (1 - η)).comp η hsub
  have hprod := (h1.const_mul W).mul h2
  refine hprod.congr_deriv ?_
  simp only [chDoubleWellDeriv_apply]
  ring

/-- Cahn–Hilliard free-energy functional on `(0, L)^d`:
`F[η] = ∫_{(0, L)^d} ((κ / 2) |∇ η|² + W η² (1 - η)²) dx`. -/
@[expose] noncomputable def chFreeEnergy (L κ W : ℝ) (η : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
    ((κ / 2) * ∑ j : Fin d, (partialDeriv j η x) ^ 2 + chDoubleWell W (η x))

/-- Definitional formula for `chFreeEnergy`. -/
theorem chFreeEnergy_def (L κ W : ℝ) :
    chFreeEnergy L κ W = fun η : (Fin d → ℝ) → ℝ ↦
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        ((κ / 2) * ∑ j : Fin d, (partialDeriv j η x) ^ 2 + chDoubleWell W (η x)) := rfl

/-- Evaluation formula for `chFreeEnergy`. -/
@[simp, grind =]
theorem chFreeEnergy_apply (L κ W : ℝ) (η : (Fin d → ℝ) → ℝ) :
    chFreeEnergy L κ W η =
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        ((κ / 2) * ∑ j : Fin d, (partialDeriv j η x) ^ 2 + chDoubleWell W (η x)) := rfl

/-- Cahn–Hilliard chemical potential `δF/δη = -κ Δ η + 2 W (η - 3 η² + 2 η³)`. -/
@[expose] noncomputable def chChemPot (κ W : ℝ) (η : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  -κ * boxLaplacian η x + chDoubleWellDeriv W (η x)

/-- Definitional formula for `chChemPot`. -/
theorem chChemPot_def (κ W : ℝ) (η : (Fin d → ℝ) → ℝ) :
    chChemPot κ W η = fun x ↦ -κ * boxLaplacian η x + chDoubleWellDeriv W (η x) := rfl

/-- Evaluation formula for `chChemPot`. -/
@[simp, grind =]
theorem chChemPot_apply (κ W : ℝ) (η : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    chChemPot κ W η x = -κ * boxLaplacian η x + chDoubleWellDeriv W (η x) := rfl

private theorem chFreeEnergy_pairing_eq {L : ℝ} (hL : 0 < L) (κ W : ℝ)
    {η ψ : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) (hψ : ContDiff ℝ 1 ψ)
    (hη_per : ∀ x (n : Fin d → ℤ), η (fun i ↦ x i + (n i : ℝ) * L) = η x)
    (hψ_per : ∀ x (n : Fin d → ℤ), ψ (fun i ↦ x i + (n i : ℝ) * L) = ψ x) :
    (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
      (κ * ∑ j : Fin d, partialDeriv j η x * partialDeriv j ψ x +
        chDoubleWellDeriv W (η x) * ψ x)) =
      ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), chChemPot κ W η x * ψ x := by
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hibp := integral_boxLaplacian_mul_eq_neg_sum hL hη hψ hη_per hψ_per
  have hint1 : IntegrableOn (fun x ↦ κ * ∑ j : Fin d, partialDeriv j η x * partialDeriv j ψ x)
      (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
    integrableOn_boxDomain_of_continuous L <|
      continuous_const.mul (continuous_finset_sum' Finset.univ _ fun j _ ↦
        (contDiff_partialDeriv (k := 0) hη1 j).continuous.mul
          (contDiff_partialDeriv (k := 0) hψ j).continuous)
  have hint2 : IntegrableOn (fun x ↦ chDoubleWellDeriv W (η x) * ψ x)
      (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
    integrableOn_boxDomain_of_continuous L <|
      (continuous_const.mul ((hη1.continuous.sub
        (continuous_const.mul (hη1.continuous.pow 2))).add
          (continuous_const.mul (hη1.continuous.pow 3)))).mul hψ.continuous
  have hint_lap : IntegrableOn (fun x ↦ (-κ) * (boxLaplacian η x * ψ x))
      (PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L)) volume :=
    integrableOn_boxDomain_of_continuous L <|
      continuous_const.mul ((contDiff_boxLaplacian_of_succ (k := 0) hη).continuous.mul
        hψ.continuous)
  rw [integral_add hint1 hint2, integral_const_mul,
    show (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
      ∑ j : Fin d, partialDeriv j η x * partialDeriv j ψ x) =
      - ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), boxLaplacian η x * ψ x by
        linarith,
    show κ * -∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), boxLaplacian η x * ψ x =
      (-κ) * ∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), boxLaplacian η x * ψ x by
        ring,
    ← integral_const_mul, ← integral_add hint_lap hint2]
  refine setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦ ?_
  simp only [chChemPot_apply]
  ring

/-- Time derivative of `chFreeEnergy L κ W (γ t)` along a smooth periodic curve `γ`. -/
theorem hasDerivAt_chFreeEnergy_curve {L : ℝ} (hL : 0 < L) (κ W : ℝ)
    {γ : ℝ → (Fin d → ℝ) → ℝ} (hγ1 : ContDiff ℝ 1 (Function.uncurry γ)) (t₀ : ℝ)
    (hγ_x0 : ContDiff ℝ 2 (γ t₀))
    (hγ_per0 : ∀ x (n : Fin d → ℤ), γ t₀ (fun i ↦ x i + (n i : ℝ) * L) = γ t₀ x)
    (hpd_cont : ∀ j, Continuous (Function.uncurry fun t x ↦ partialDeriv j (γ t) x))
    (hdt_pd : ∀ t j x, HasDerivAt (fun τ ↦ partialDeriv j (γ τ) x)
      (partialDeriv j (fun y ↦ deriv (fun τ ↦ γ τ y) t) x) t)
    (hψ_cont : ∀ j, Continuous (Function.uncurry fun t x ↦
      partialDeriv j (fun y ↦ deriv (fun τ ↦ γ τ y) t) x))
    (hψ_cd0 : ContDiff ℝ 1 (fun y ↦ deriv (fun τ ↦ γ τ y) t₀))
    (hψ_per0 : ∀ x (n : Fin d → ℤ),
      deriv (fun τ ↦ γ τ (fun i ↦ x i + (n i : ℝ) * L)) t₀ = deriv (fun τ ↦ γ τ x) t₀) :
    HasDerivAt (fun t ↦ chFreeEnergy L κ W (γ t))
      (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L),
        chChemPot κ W (γ t₀) x * deriv (fun τ ↦ γ τ x) t₀) t₀ := by
  let g : ℝ → (Fin d → ℝ) → ℝ := fun t x ↦
    (κ / 2) * ∑ j : Fin d, (partialDeriv j (γ t) x) ^ 2 + chDoubleWell W (γ t x)
  let g' : ℝ → (Fin d → ℝ) → ℝ := fun t x ↦
    κ * ∑ j : Fin d, partialDeriv j (γ t) x * partialDeriv j (fun y ↦ deriv (fun τ ↦ γ τ y) t) x +
      chDoubleWellDeriv W (γ t x) * deriv (fun τ ↦ γ τ x) t
  have hdt_γ (t : ℝ) (x : Fin d → ℝ) :
      HasDerivAt (fun τ ↦ γ τ x) (deriv (fun τ ↦ γ τ x) t) t :=
    ((hγ1.comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable
      one_ne_zero t).hasDerivAt
  have hdt_cont := continuous_uncurry_timeDeriv hγ1
  have hg_cont : Continuous (Function.uncurry g) := by
    change Continuous fun p : ℝ × (Fin d → ℝ) ↦
      (κ / 2) * ∑ j : Fin d, (partialDeriv j (γ p.1) p.2) ^ 2 +
        W * (Function.uncurry γ p) ^ 2 * (1 - Function.uncurry γ p) ^ 2
    have h1 : Continuous fun p : ℝ × (Fin d → ℝ) ↦
        (κ / 2) * ∑ j : Fin d, (partialDeriv j (γ p.1) p.2) ^ 2 :=
      continuous_const.mul (continuous_finset_sum' Finset.univ _ fun j _ ↦ (hpd_cont j).pow 2)
    have h2 : Continuous fun p : ℝ × (Fin d → ℝ) ↦
        W * (Function.uncurry γ p) ^ 2 * (1 - Function.uncurry γ p) ^ 2 :=
      (continuous_const.mul (hγ1.continuous.pow 2)).mul
        ((continuous_const.sub hγ1.continuous).pow 2)
    exact h1.add h2
  have hg'_cont : Continuous (Function.uncurry g') := by
    change Continuous fun p : ℝ × (Fin d → ℝ) ↦
      κ * ∑ j : Fin d, partialDeriv j (γ p.1) p.2 *
        partialDeriv j (fun y ↦ deriv (fun τ ↦ γ τ y) p.1) p.2 +
      2 * W * (Function.uncurry γ p - 3 * (Function.uncurry γ p) ^ 2 +
        2 * (Function.uncurry γ p) ^ 3) * (Function.uncurry fun t x ↦ deriv (fun τ ↦ γ τ x) t) p
    have h1 : Continuous fun p : ℝ × (Fin d → ℝ) ↦
        κ * ∑ j : Fin d, partialDeriv j (γ p.1) p.2 *
          partialDeriv j (fun y ↦ deriv (fun τ ↦ γ τ y) p.1) p.2 :=
      continuous_const.mul (continuous_finset_sum' Finset.univ _ fun j _ ↦
        (hpd_cont j).mul (hψ_cont j))
    have h2 : Continuous fun p : ℝ × (Fin d → ℝ) ↦
        2 * W * (Function.uncurry γ p - 3 * (Function.uncurry γ p) ^ 2 +
          2 * (Function.uncurry γ p) ^ 3) *
          (Function.uncurry fun t x ↦ deriv (fun τ ↦ γ τ x) t) p :=
      (continuous_const.mul ((hγ1.continuous.sub (continuous_const.mul (hγ1.continuous.pow 2))).add
        (continuous_const.mul (hγ1.continuous.pow 3)))).mul hdt_cont
    exact h1.add h2
  have hdiff (t : ℝ) (x : Fin d → ℝ) : HasDerivAt (fun τ ↦ g τ x) (g' t x) t := by
    have hsum_d : HasDerivAt
        (fun τ ↦ (κ / 2) * ∑ j : Fin d, (partialDeriv j (γ τ) x) ^ 2)
        ((κ / 2) * ∑ j : Fin d, 2 * partialDeriv j (γ t) x *
          partialDeriv j (fun y ↦ deriv (fun τ ↦ γ τ y) t) x) t := by
      have hterm (j : Fin d) :
          HasDerivAt (fun τ ↦ (partialDeriv j (γ τ) x) ^ 2)
            (2 * partialDeriv j (γ t) x *
              partialDeriv j (fun y ↦ deriv (fun τ ↦ γ τ y) t) x) t := by
        refine ((hasDerivAt_pow 2 (partialDeriv j (γ t) x)).comp t (hdt_pd t j x)).congr_deriv ?_
        simp only [Nat.cast_ofNat]; ring
      have hs := (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm j).const_mul (κ / 2)
      convert hs using 1; ext τ; simp
    have hdw_d : HasDerivAt (fun τ ↦ chDoubleWell W (γ τ x))
        (chDoubleWellDeriv W (γ t x) * deriv (fun τ ↦ γ τ x) t) t := by
      have hc := (hasDerivAt_chDoubleWell W (γ t x)).comp t (hdt_γ t x)
      change HasDerivAt (fun τ ↦ chDoubleWell W (γ τ x))
        (chDoubleWellDeriv W (γ t x) * deriv (fun τ ↦ γ τ x) t) t at hc
      exact hc
    convert hsum_d.add hdw_d using 1
    dsimp [g']; rw [Finset.mul_sum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact (hasDerivAt_boxIntegral_of_continuous_deriv hL hg_cont hg'_cont hdiff t₀).congr_deriv
    (chFreeEnergy_pairing_eq hL κ W hγ_x0 hψ_cd0 hγ_per0 hψ_per0)

/-- Gateaux first-variation identity for the Cahn–Hilliard free energy on `(0, L)^d`:
`d/dε|_{ε=0} chFreeEnergy L κ W (η + ε • ψ) = ∫_{(0, L)^d} chChemPot κ W η x * ψ x dx`. -/
theorem hasDerivAt_chFreeEnergy_variation {L : ℝ} (hL : 0 < L) (κ W : ℝ)
    {η ψ : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) (hψ : ContDiff ℝ 1 ψ)
    (hη_per : ∀ x (n : Fin d → ℤ), η (fun i ↦ x i + (n i : ℝ) * L) = η x)
    (hψ_per : ∀ x (n : Fin d → ℤ), ψ (fun i ↦ x i + (n i : ℝ) * L) = ψ x) :
    HasDerivAt (fun ε : ℝ ↦ chFreeEnergy L κ W (η + ε • ψ))
      (∫ x in PeriodicBox.boxDomain (fun _ ↦ 0) (fun _ ↦ L), chChemPot κ W η x * ψ x) 0 := by
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  let γ : ℝ → (Fin d → ℝ) → ℝ := fun ε ↦ η + ε • ψ
  have hdt (t : ℝ) : (fun y ↦ deriv (fun τ ↦ γ τ y) t) = ψ := funext fun y ↦
    (by simpa using ((hasDerivAt_id t).mul_const (ψ y)).const_add (η y) :
      HasDerivAt (fun τ ↦ η y + τ * ψ y) (ψ y) t).deriv
  have hpd_cont (j : Fin d) :
      Continuous (Function.uncurry fun t x ↦ partialDeriv j (γ t) x) := by
    have heq : (Function.uncurry fun t x ↦ partialDeriv j (γ t) x) =
        fun p : ℝ × (Fin d → ℝ) ↦ partialDeriv j η p.2 + p.1 * partialDeriv j ψ p.2 :=
      funext fun ⟨t, x⟩ ↦ partialDeriv_add_smul hη1 hψ t j x
    rw [heq]
    exact ((contDiff_partialDeriv (k := 0) hη1 j).continuous.comp continuous_snd).add
      (continuous_fst.mul ((contDiff_partialDeriv (k := 0) hψ j).continuous.comp continuous_snd))
  have hdt_pd (t : ℝ) (j : Fin d) (x : Fin d → ℝ) :
      HasDerivAt (fun τ ↦ partialDeriv j (γ τ) x)
        (partialDeriv j (fun y ↦ deriv (fun τ ↦ γ τ y) t) x) t := by
    rw [hdt t]
    have hfn : (fun τ ↦ partialDeriv j (γ τ) x) =
        fun τ ↦ partialDeriv j η x + τ * partialDeriv j ψ x :=
      funext fun τ ↦ partialDeriv_add_smul hη1 hψ τ j x
    rw [hfn]
    simpa using ((hasDerivAt_id t).mul_const (partialDeriv j ψ x)).const_add
      (partialDeriv j η x)
  have hψ_cont (j : Fin d) :
      Continuous (Function.uncurry fun t x ↦
        partialDeriv j (fun y ↦ deriv (fun τ ↦ γ τ y) t) x) := by
    have heq : (Function.uncurry fun t x ↦
        partialDeriv j (fun y ↦ deriv (fun τ ↦ γ τ y) t) x) =
        fun p : ℝ × (Fin d → ℝ) ↦ partialDeriv j ψ p.2 :=
      funext fun ⟨t, x⟩ ↦ congrFun (congrArg (partialDeriv j) (hdt t)) x
    rw [heq]
    exact (contDiff_partialDeriv (k := 0) hψ j).continuous.comp continuous_snd
  have hcurve := hasDerivAt_chFreeEnergy_curve hL κ W (contDiff_linearCurve hη1 hψ) 0
    (by simpa [γ] using hη)
    (fun x n ↦ by dsimp [γ]; rw [hη_per x n, hψ_per x n])
    hpd_cont hdt_pd hψ_cont (by rw [hdt 0]; exact hψ)
    (fun x n ↦ by rw [congrFun (hdt 0), congrFun (hdt 0), hψ_per x n])
  have h0 : η + (0 : ℝ) • ψ = η := by simp
  rw [h0] at hcurve
  exact hcurve.congr_deriv <|
    setIntegral_congr_fun (PeriodicBox.measurableSet_boxDomain _ _) fun x _ ↦ by
      rw [congrFun (hdt 0) x]

/-- For constant mobility `M₀`, the conserved gradient flow `∇ · (M₀ ∇ (chChemPot κ W η))`
equals the fourth-order Cahn–Hilliard right-hand side
`M₀ Δ [-κ Δ η + 2 W (η - 3 η² + 2 η³)]`. -/
theorem chDynamics_eq_conserved (M₀ κ W : ℝ) {η : (Fin d → ℝ) → ℝ} (hη : ContDiff ℝ 4 η)
    (x : Fin d → ℝ) :
    boxDiv (fun y ↦ M₀ • boxGrad (chChemPot κ W η) y) x =
      M₀ * boxLaplacian (fun y ↦ -κ * boxLaplacian η y +
        2 * W * (η y - 3 * η y ^ 2 + 2 * η y ^ 3)) x := by
  have hη2 : ContDiff ℝ 2 η := hη.of_le (by norm_num)
  have hμ : ContDiff ℝ 2 (chChemPot κ W η) := by
    simp only [chChemPot_def, chDoubleWellDeriv_def]
    refine (contDiff_const.mul
      (contDiff_boxLaplacian_of_succ (k := 2) (show ContDiff ℝ (2 + 2 : ℕ) η from hη))).add ?_
    exact contDiff_const.mul ((hη2.sub (contDiff_const.mul (hη2.pow 2))).add
      (contDiff_const.mul (hη2.pow 3)))
  rw [boxDiv_const_smul_boxGrad M₀ hμ x]
  rfl

end CahnHilliard

end Papers.arxiv_2305_08998
