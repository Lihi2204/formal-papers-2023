module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, "Variable-moment fluid
   closures with Hamiltonian structure", arXiv:2308.02733 (v1),
   https://arxiv.org/abs/2308.02733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02733.MomentClosureDynamics
public import Papers.arxiv_2308_02733.ContactomorphismGroup
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-!
# Vlasov-Poisson Equations and Fluid Moment Hierarchy Derivation

This module formalizes the Vlasov-Poisson kinetic system and the derivation of the first three
fluid moment hierarchy equations from J. W. Burby, *"Variable-moment fluid closures with
Hamiltonian structure"* (`arXiv:2308.02733v1`). The Section 5 1D Bohm-Gross stability analysis
lives in `Papers.«arxiv-2308.02733».BohmGrossStability`, and the Section 6 data-driven closure
scheme lives in `Papers.«arxiv-2308.02733».DataDrivenClosure`. All theorems are proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».HoldsVlasovEq`, `Papers.«arxiv-2308.02733».HoldsCanonicalVlasovEq`,
  `Papers.«arxiv-2308.02733».canonicalVlasov_iff_poissonBracket`,
  `Papers.«arxiv-2308.02733».HoldsPoissonEq`, `Papers.«arxiv-2308.02733».kineticMoment`,
  `Papers.«arxiv-2308.02733».kineticDensity`, `Papers.«arxiv-2308.02733».kineticMomentum`,
  `Papers.«arxiv-2308.02733».kineticMomentumFlux`,
  `Papers.«arxiv-2308.02733».kineticThirdMoment`:
  Vlasov-Poisson kinetic equations and symmetric momentum-space moment integrals.
* `Papers.«arxiv-2308.02733».vlasov_implies_densityHierarchyEq`,
  `Papers.«arxiv-2308.02733».vlasov_implies_momentumHierarchyEq`,
  `Papers.«arxiv-2308.02733».vlasov_implies_momentumFluxHierarchyEq`:
  derivation of the first three fluid moment hierarchy equations from Vlasov transport via
  Lebesgue integration by parts in momentum space and differentiation under the integral sign.
* `Papers.«arxiv-2308.02733».vlasov_implies_momentumHierarchyEq_scaled`,
  `Papers.«arxiv-2308.02733».vlasov_implies_momentumFluxHierarchyEq_scaled`,
  `Papers.«arxiv-2308.02733».erratum_printed_vlasov_mass_factor`:
  scaled hierarchy consequences of the printed force term and an explicit $m = 2$ Gaussian
  counterexample showing that `HoldsVlasovEq` fails to recover `\eqref{momentum_eqn}`.

## Source correspondence

* Section 1, lines 48–65: Vlasov-Poisson system, fluid moments $M_{i_1 \dots i_k}$, and moment
  hierarchy equations Eqs. (1), (2), and (3).
-/

@[expose] public section

namespace Papers.arxiv_2308_02733

open Finset Function MeasureTheory
open scoped ContDiff Manifold

/-! ### Private Definitional Bridges and Finite-Sum Integral Helpers -/

private theorem spatialPartial_eq {N : ℕ} (i : Fin N) (g : ConfigSpace N → ℝ)
    (q : ConfigSpace N) : spatialPartial i g q = fderiv ℝ g q (Pi.single i 1) := rfl

private theorem spatialGrad_eq {N : ℕ} (g : ConfigSpace N → ℝ) (q : ConfigSpace N) (i : Fin N) :
    spatialGrad g q i = spatialPartial i g q := rfl

private theorem configGrad_eq {N : ℕ} (g : ConfigSpace N → ℝ) (q : ConfigSpace N) (i : Fin N) :
    configGrad g q i = fderiv ℝ g q (Pi.single i 1) := rfl

private theorem spatialDiv_eq {N : ℕ} (u : VecField N) (q : ConfigSpace N) :
    spatialDiv u q = ∑ i : Fin N, spatialPartial i (u i) q := rfl

private theorem tensorDiv2_eq {N : ℕ} (S : MatField N) (q : ConfigSpace N) (i : Fin N) :
    tensorDiv2 S q i = ∑ j : Fin N, spatialPartial j (fun x ↦ S j i x) q := rfl

private theorem tensorDiv3_eq {N : ℕ} (T : Rank3Field N) (q : ConfigSpace N) (i j : Fin N) :
    tensorDiv3 T q i j = ∑ k : Fin N, spatialPartial k (fun x ↦ T k i j x) q := rfl

private theorem timePartial_eq {α : Type*} (g : ℝ → α → ℝ) (t : ℝ) (x : α) :
    timePartial g t x = deriv (fun s ↦ g s x) t := rfl

private theorem partialQ_eq {N : ℕ} (h : PhaseSpace N → ℝ) (z : PhaseSpace N) (i : Fin N) :
    partialQ h z i = fderiv ℝ h z (Pi.single i 1, 0) := rfl

private theorem partialP_eq {N : ℕ} (h : PhaseSpace N → ℝ) (z : PhaseSpace N) (i : Fin N) :
    partialP h z i = fderiv ℝ h z (0, Pi.single i 1) := rfl

private theorem pairing_eq {N : ℕ} (p q : Fin N → ℝ) :
    pairing p q = ∑ i : Fin N, p i * q i := rfl

private theorem holdsDensityHierarchyEq_iff {N : ℕ} (m : ℝ)
    (n : ℝ → ScalarField N) (P : ℝ → VecField N) :
    HoldsDensityHierarchyEq m n P ↔
      ∀ t q, timePartial n t q + m⁻¹ * spatialDiv (P t) q = 0 := Iff.rfl

private theorem holdsMomentumHierarchyEq_iff {N : ℕ} (m e : ℝ)
    (n V : ℝ → ScalarField N) (P : ℝ → VecField N) (S : ℝ → MatField N) :
    HoldsMomentumHierarchyEq m e n V P S ↔
      ∀ t i q, timePartial (fun s x ↦ P s i x) t q + m⁻¹ * tensorDiv2 (S t) q i =
        -e * n t q * spatialPartial i (V t) q := Iff.rfl

private theorem holdsMomentumFluxHierarchyEq_iff {N : ℕ} (m e : ℝ)
    (V : ℝ → ScalarField N) (P : ℝ → VecField N)
    (S : ℝ → MatField N) (T : ℝ → Rank3Field N) :
    HoldsMomentumFluxHierarchyEq m e V P S T ↔
      ∀ t i j q, timePartial (fun s x ↦ S s i j x) t q + m⁻¹ * tensorDiv3 (T t) q i j =
        -e * (spatialPartial i (V t) q * P t j q + P t i q * spatialPartial j (V t) q) := Iff.rfl

private theorem integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    (∫ x, (∑ i ∈ s, g i x) ∂μ) = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-! ### Vlasov-Poisson PDE and Fluid Moment Hierarchy Derivation -/

/-- Printed Vlasov kinetic equation on $P = \mathbb{R}_q^N \times \mathbb{R}_p^N$:
$\partial_t f + m^{-1} p_i \partial_{q^i} f - e m^{-1} \partial_{q^i} V \partial_{p_i} f = 0$. -/
def HoldsVlasovEq {N : ℕ} (m e : ℝ) (f : ℝ → PhaseSpace N → ℝ)
    (V : ℝ → ScalarField N) : Prop :=
  ∀ t z,
    timePartial f t z + m⁻¹ * ∑ i : Fin N, z.2 i * partialQ (f t) z i -
      e * m⁻¹ * ∑ i : Fin N, spatialPartial i (V t) z.1 * partialP (f t) z i = 0

@[simp, grind =]
theorem holdsVlasovEq_iff {N : ℕ} (m e : ℝ) (f : ℝ → PhaseSpace N → ℝ)
    (V : ℝ → ScalarField N) :
    HoldsVlasovEq m e f V ↔
      ∀ t z,
        timePartial f t z + m⁻¹ * ∑ i : Fin N, z.2 i * partialQ (f t) z i -
          e * m⁻¹ * ∑ i : Fin N, spatialPartial i (V t) z.1 * partialP (f t) z i = 0 := Iff.rfl

/-- Canonical Hamiltonian Vlasov equation in momentum coordinates $p = m v$ generated by the
single-particle energy $h(q, p) = \frac{1}{2m}|p|^2 + e V(q)$:
$\partial_t f + m^{-1} p_i \partial_{q^i} f - e \partial_{q^i} V \partial_{p_i} f = 0$. -/
def HoldsCanonicalVlasovEq {N : ℕ} (m e : ℝ) (f : ℝ → PhaseSpace N → ℝ)
    (V : ℝ → ScalarField N) : Prop :=
  ∀ t z,
    timePartial f t z + m⁻¹ * ∑ i : Fin N, z.2 i * partialQ (f t) z i -
      e * ∑ i : Fin N, spatialPartial i (V t) z.1 * partialP (f t) z i = 0

@[simp, grind =]
theorem holdsCanonicalVlasovEq_iff {N : ℕ} (m e : ℝ) (f : ℝ → PhaseSpace N → ℝ)
    (V : ℝ → ScalarField N) :
    HoldsCanonicalVlasovEq m e f V ↔
      ∀ t z,
        timePartial f t z + m⁻¹ * ∑ i : Fin N, z.2 i * partialQ (f t) z i -
          e * ∑ i : Fin N, spatialPartial i (V t) z.1 * partialP (f t) z i = 0 := Iff.rfl

/-- Equivalence between printed `HoldsVlasovEq` and `HoldsCanonicalVlasovEq` via charge-to-mass
scaling: `HoldsVlasovEq m e f V` coincides with `HoldsCanonicalVlasovEq m (e * m⁻¹) f V`. -/
theorem holdsVlasovEq_iff_canonical_scaled {N : ℕ} (m e : ℝ) (f : ℝ → PhaseSpace N → ℝ)
    (V : ℝ → ScalarField N) :
    HoldsVlasovEq m e f V ↔ HoldsCanonicalVlasovEq m (e * m⁻¹) f V := Iff.rfl

/-- The canonical Hamiltonian Vlasov equation coincides with Liouville transport
$\partial_t f + \{f, h\} = 0$ for the single-particle Hamiltonian
$h(q, p) = \frac{1}{2m}\sum_i p_i^2 + e V(q)$. -/
theorem canonicalVlasov_iff_poissonBracket {N : ℕ} (m e : ℝ) (hm : m ≠ 0)
    (f : ℝ → PhaseSpace N → ℝ) (V : ℝ → ScalarField N)
    (hV : ∀ t q, DifferentiableAt ℝ (V t) q) :
    HoldsCanonicalVlasovEq m e f V ↔
      ∀ t z,
        timePartial f t z +
          canonicalPoissonBracket (f t)
            (fun w : PhaseSpace N ↦
              (1 / (2 * m)) * (∑ i : Fin N, (w.2 i) ^ 2) + e * V t w.1) z = 0 := by
  simp only [holdsCanonicalVlasovEq_iff, canonicalPoissonBracket_apply]
  refine forall_congr' fun t ↦ forall_congr' fun z ↦ ?_
  let h : PhaseSpace N → ℝ :=
    fun w ↦ (1 / (2 * m)) * (∑ i : Fin N, (w.2 i) ^ 2) + e * V t w.1
  have hd1 : DifferentiableAt ℝ
      (fun w : PhaseSpace N ↦ (1 / (2 * m)) * ∑ j : Fin N, (w.2 j) ^ 2) z :=
    DifferentiableAt.const_mul
      (DifferentiableAt.fun_sum fun j _ ↦ (differentiableAt_pi.mp differentiableAt_snd j).pow 2) _
  have hd2 : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ e * V t w.1) z :=
    DifferentiableAt.const_mul ((hV t z.1).comp z differentiableAt_fst) e
  have hQ : ∀ i : Fin N, partialQ h z i = e * spatialPartial i (V t) z.1 := by
    intro i
    rw [partialQ_eq, spatialPartial_eq]
    change fderiv ℝ ((fun w : PhaseSpace N ↦ (1 / (2 * m)) * ∑ j : Fin N, (w.2 j) ^ 2) +
      (fun w : PhaseSpace N ↦ e * V t w.1)) z (Pi.single i 1, 0) = _
    rw [fderiv_add hd1 hd2, add_apply]
    have h1 : fderiv ℝ (fun w : PhaseSpace N ↦ (1 / (2 * m)) * ∑ j : Fin N, (w.2 j) ^ 2) z
        (Pi.single i 1, 0) = 0 := by
      have hcomp : (fun w : PhaseSpace N ↦ (1 / (2 * m)) * ∑ j : Fin N, (w.2 j) ^ 2) =
          (fun p : ConfigSpace N ↦ (1 / (2 * m)) * ∑ j : Fin N, (p j) ^ 2) ∘ Prod.snd := rfl
      have hdp : DifferentiableAt ℝ
          (fun p : ConfigSpace N ↦ (1 / (2 * m)) * ∑ j : Fin N, (p j) ^ 2) z.2 :=
        DifferentiableAt.const_mul
          (DifferentiableAt.fun_sum fun j _ ↦ (differentiableAt_apply j z.2).pow 2) _
      rw [hcomp, fderiv_comp z hdp differentiableAt_snd, ContinuousLinearMap.comp_apply,
        fderiv_snd]
      exact map_zero _
    have h2 : fderiv ℝ (fun w : PhaseSpace N ↦ e * V t w.1) z (Pi.single i 1, 0) =
        e * fderiv ℝ (V t) z.1 (Pi.single i 1) := by
      have hcomp : (fun w : PhaseSpace N ↦ e * V t w.1) =
          (fun q ↦ e * V t q) ∘ Prod.fst := rfl
      rw [hcomp, fderiv_comp z ((hV t z.1).const_mul e) differentiableAt_fst,
        ContinuousLinearMap.comp_apply, fderiv_fst, fderiv_const_mul (hV t z.1), smul_apply,
        smul_eq_mul]
      rfl
    rw [h1, h2, zero_add]
  have hP : ∀ i : Fin N, partialP h z i = m⁻¹ * z.2 i := by
    intro i
    rw [partialP_eq]
    change fderiv ℝ ((fun w : PhaseSpace N ↦ (1 / (2 * m)) * ∑ j : Fin N, (w.2 j) ^ 2) +
      (fun w : PhaseSpace N ↦ e * V t w.1)) z (0, Pi.single i 1) = _
    rw [fderiv_add hd1 hd2, add_apply]
    have h2 : fderiv ℝ (fun w : PhaseSpace N ↦ e * V t w.1) z (0, Pi.single i 1) = 0 := by
      have hcomp : (fun w : PhaseSpace N ↦ e * V t w.1) = (fun q ↦ e * V t q) ∘ Prod.fst := rfl
      rw [hcomp, fderiv_comp z ((hV t z.1).const_mul e) differentiableAt_fst,
        ContinuousLinearMap.comp_apply, fderiv_fst]
      exact map_zero _
    have h1 : fderiv ℝ (fun w : PhaseSpace N ↦ (1 / (2 * m)) * ∑ j : Fin N, (w.2 j) ^ 2) z
        (0, Pi.single i 1) = m⁻¹ * z.2 i := by
      rw [fderiv_const_mul (DifferentiableAt.fun_sum fun j _ ↦
        (differentiableAt_pi.mp differentiableAt_snd j).pow 2),
        smul_apply, smul_eq_mul,
        fderiv_fun_sum (fun j _ ↦ (differentiableAt_pi.mp differentiableAt_snd j).pow 2),
        sum_apply]
      have hterm : ∀ j : Fin N,
          fderiv ℝ (fun w : PhaseSpace N ↦ (w.2 j) ^ 2) z (0, Pi.single i 1) =
            2 * z.2 j * (if j = i then 1 else 0) := by
        intro j
        have hdj : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ w.2 j) z :=
          differentiableAt_pi.mp differentiableAt_snd j
        have hsq : (fun w : PhaseSpace N ↦ (w.2 j) ^ 2) = fun w ↦ w.2 j * w.2 j := by
          funext w; ring
        rw [hsq, fderiv_fun_mul hdj hdj, add_apply]
        simp only [smul_apply]
        rw [smul_eq_mul]
        let L : PhaseSpace N →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)
        have hLj : fderiv ℝ (fun w : PhaseSpace N ↦ w.2 j) z (0, Pi.single i 1) =
            if j = i then 1 else 0 := by
          change fderiv ℝ L z (0, Pi.single i 1) = _
          rw [L.fderiv]
          exact Pi.single_apply i (1 : ℝ) j
        rw [hLj]
        ring
      simp_rw [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      field_simp [hm]
    rw [h1, h2, add_zero]
  have hp1 : pairing (partialQ (f t) z) (partialP h z) =
      m⁻¹ * ∑ i : Fin N, z.2 i * partialQ (f t) z i := by
    rw [pairing_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hP i]; ring
  have hp2 : pairing (partialQ h z) (partialP (f t) z) =
      e * ∑ i : Fin N, spatialPartial i (V t) z.1 * partialP (f t) z i := by
    rw [pairing_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hQ i]; ring
  change _ ↔ timePartial f t z + (pairing (partialQ (f t) z) (partialP h z) -
    pairing (partialQ h z) (partialP (f t) z)) = 0
  rw [hp1, hp2, ← add_sub_assoc]

/-- Spatial Laplacian $\Delta V(q) = \sum_{i=1}^N \partial_{q^i}^2 V(q)$ on $Q = \mathbb{R}^N$. -/
noncomputable def spatialLaplacian {N : ℕ} (V : ScalarField N) (q : ConfigSpace N) : ℝ :=
  ∑ i : Fin N, spatialPartial i (spatialPartial i V) q

theorem spatialLaplacian_def {N : ℕ} (V : ScalarField N) :
    spatialLaplacian V = fun q ↦ ∑ i : Fin N, spatialPartial i (spatialPartial i V) q := rfl

@[simp, grind =]
theorem spatialLaplacian_apply {N : ℕ} (V : ScalarField N) (q : ConfigSpace N) :
    spatialLaplacian V q = ∑ i : Fin N, spatialPartial i (spatialPartial i V) q := rfl

/-- Electrostatic Poisson equation with uniform neutralizing background $n_0$:
$-\Delta V = 4\pi e \int f\,dp - 4\pi e n_0$. -/
def HoldsPoissonEq {N : ℕ} (e n₀ : ℝ) (f : ℝ → PhaseSpace N → ℝ)
    (V : ℝ → ScalarField N) : Prop :=
  ∀ t q,
    -spatialLaplacian (V t) q =
      4 * Real.pi * e * (∫ p : ConfigSpace N, f t (q, p)) - 4 * Real.pi * e * n₀

@[simp, grind =]
theorem holdsPoissonEq_iff {N : ℕ} (e n₀ : ℝ) (f : ℝ → PhaseSpace N → ℝ)
    (V : ℝ → ScalarField N) :
    HoldsPoissonEq e n₀ f V ↔
      ∀ t q,
        -spatialLaplacian (V t) q =
          4 * Real.pi * e * (∫ p : ConfigSpace N, f t (q, p)) - 4 * Real.pi * e * n₀ := Iff.rfl

/-- Raw degree-$k$ kinetic fluid moment tensor field
$M_{i_1 \dots i_k}(q) = \int_{\mathbb{R}^N} p_{i_1} \cdots p_{i_k} f(q, p)\,dp$. -/
noncomputable def kineticMoment {N : ℕ} (k : ℕ) (f : PhaseSpace N → ℝ) : TensorField N k :=
  fun idx q ↦ ∫ p : ConfigSpace N, (∏ a : Fin k, p (idx a)) * f (q, p)

theorem kineticMoment_def {N : ℕ} (k : ℕ) (f : PhaseSpace N → ℝ) :
    kineticMoment k f =
      fun idx q ↦ ∫ p : ConfigSpace N, (∏ a : Fin k, p (idx a)) * f (q, p) := rfl

@[simp, grind =]
theorem kineticMoment_apply {N : ℕ} (k : ℕ) (f : PhaseSpace N → ℝ)
    (idx : Fin k → Fin N) (q : ConfigSpace N) :
    kineticMoment k f idx q = ∫ p : ConfigSpace N, (∏ a : Fin k, p (idx a)) * f (q, p) := rfl

/-- Every raw kinetic moment tensor `kineticMoment k f` is symmetric under index permutations. -/
theorem isSymmetricTensor_kineticMoment {N k : ℕ} (f : PhaseSpace N → ℝ) :
    IsSymmetricTensor (kineticMoment k f) := by
  rw [isSymmetricTensor_iff]
  intro σ idx
  funext q
  simp only [kineticMoment_apply, Function.comp_apply]
  congr 1
  funext p
  rw [Equiv.prod_comp σ (fun a ↦ p (idx a))]

/-- Raw degree-0 kinetic fluid density $n(q) = \int f(q, p)\,dp$. -/
noncomputable def kineticDensity {N : ℕ} (f : PhaseSpace N → ℝ) : ScalarField N :=
  fun q ↦ ∫ p : ConfigSpace N, f (q, p)

@[simp, grind =]
theorem kineticDensity_apply {N : ℕ} (f : PhaseSpace N → ℝ) (q : ConfigSpace N) :
    kineticDensity f q = ∫ p : ConfigSpace N, f (q, p) := rfl

theorem kineticMoment_zero_eq_kineticDensity {N : ℕ} (f : PhaseSpace N → ℝ)
    (idx : Fin 0 → Fin N) (q : ConfigSpace N) :
    kineticMoment 0 f idx q = kineticDensity f q := by simp

/-- Raw degree-1 kinetic momentum density $P_i(q) = \int p_i f(q, p)\,dp$. -/
noncomputable def kineticMomentum {N : ℕ} (f : PhaseSpace N → ℝ) : VecField N :=
  fun i q ↦ ∫ p : ConfigSpace N, p i * f (q, p)

@[simp, grind =]
theorem kineticMomentum_apply {N : ℕ} (f : PhaseSpace N → ℝ) (i : Fin N) (q : ConfigSpace N) :
    kineticMomentum f i q = ∫ p : ConfigSpace N, p i * f (q, p) := rfl

theorem kineticMoment_one_eq_kineticMomentum {N : ℕ} (f : PhaseSpace N → ℝ)
    (idx : Fin 1 → Fin N) (q : ConfigSpace N) :
    kineticMoment 1 f idx q = kineticMomentum f (idx 0) q := by simp

/-- Raw degree-2 kinetic momentum flux $S_{ij}(q) = \int p_i p_j f(q, p)\,dp$. -/
noncomputable def kineticMomentumFlux {N : ℕ} (f : PhaseSpace N → ℝ) : MatField N :=
  fun i j q ↦ ∫ p : ConfigSpace N, (p i * p j) * f (q, p)

@[simp, grind =]
theorem kineticMomentumFlux_apply {N : ℕ} (f : PhaseSpace N → ℝ) (i j : Fin N)
    (q : ConfigSpace N) :
    kineticMomentumFlux f i j q = ∫ p : ConfigSpace N, (p i * p j) * f (q, p) := rfl

theorem kineticMoment_two_eq_kineticMomentumFlux {N : ℕ} (f : PhaseSpace N → ℝ)
    (idx : Fin 2 → Fin N) (q : ConfigSpace N) :
    kineticMoment 2 f idx q = kineticMomentumFlux f (idx 0) (idx 1) q := by
  simp [Fin.prod_univ_two]

/-- Raw degree-3 kinetic fluid moment $\mathcal{T}_{ij\ell}(q) =
\int p_i p_j p_\ell f(q, p)\,dp$. -/
noncomputable def kineticThirdMoment {N : ℕ} (f : PhaseSpace N → ℝ) : Rank3Field N :=
  fun i j ℓ q ↦ ∫ p : ConfigSpace N, (p i * p j * p ℓ) * f (q, p)

@[simp, grind =]
theorem kineticThirdMoment_apply {N : ℕ} (f : PhaseSpace N → ℝ) (i j ℓ : Fin N)
    (q : ConfigSpace N) :
    kineticThirdMoment f i j ℓ q = ∫ p : ConfigSpace N, (p i * p j * p ℓ) * f (q, p) := rfl

theorem kineticMoment_three_eq_kineticThirdMoment {N : ℕ} (f : PhaseSpace N → ℝ)
    (idx : Fin 3 → Fin N) (q : ConfigSpace N) :
    kineticMoment 3 f idx q = kineticThirdMoment f (idx 0) (idx 1) (idx 2) q := by
  simp [Fin.prod_univ_three]

/-! ### Momentum-Space Integration by Parts and Parametric Integral Differentiation -/

private theorem fderiv_momentum_slice {N : ℕ} {h : PhaseSpace N → ℝ} {q p : ConfigSpace N}
    (hh : DifferentiableAt ℝ h (q, p)) (l : Fin N) :
    fderiv ℝ (fun p' ↦ h (q, p')) p (Pi.single l 1) = partialP h (q, p) l := by
  have hemb : HasFDerivAt (Prod.mk q : ConfigSpace N → PhaseSpace N)
      (ContinuousLinearMap.inr ℝ (ConfigSpace N) (ConfigSpace N)) p :=
    hasFDerivAt_prodMk_right q p
  change fderiv ℝ (h ∘ Prod.mk q) p (Pi.single l 1) = _
  rw [fderiv_comp p hh hemb.differentiableAt, ContinuousLinearMap.comp_apply, hemb.fderiv]
  rfl

private theorem fderiv_coord_single {N : ℕ} (i l : Fin N) (p : ConfigSpace N) :
    fderiv ℝ (fun p' : ConfigSpace N ↦ p' i) p (Pi.single l 1) = if i = l then 1 else 0 := by
  change fderiv ℝ (ContinuousLinearMap.proj i : ConfigSpace N →L[ℝ] ℝ) p (Pi.single l 1) = _
  rw [ContinuousLinearMap.fderiv]
  exact Pi.single_apply l (1 : ℝ) i

/-- Pointwise momentum-space product rule for degree-1 kinetic transport:
$p_i \partial_{p_l} h(q, p) = \partial_{p_l}(p_i h)(q, p) - \delta_{il} h(q, p)$. -/
theorem partialP_coord_mul {N : ℕ} {h : PhaseSpace N → ℝ} {q p : ConfigSpace N}
    (hh : DifferentiableAt ℝ h (q, p)) (i l : Fin N) :
    p i * partialP h (q, p) l =
      partialP (fun z : PhaseSpace N ↦ z.2 i * h z) (q, p) l -
        (if i = l then 1 else 0) * h (q, p) := by
  rw [partialP_eq, partialP_eq]
  have hd_coord : DifferentiableAt ℝ (fun z : PhaseSpace N ↦ z.2 i) (q, p) :=
    differentiableAt_pi.mp differentiableAt_snd i
  rw [fderiv_fun_mul hd_coord hh, add_apply]
  simp only [smul_apply, smul_eq_mul]
  let L : PhaseSpace N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have hLi : fderiv ℝ (fun z : PhaseSpace N ↦ z.2 i) (q, p) (0, Pi.single l 1) =
      if i = l then 1 else 0 := by
    change fderiv ℝ L (q, p) (0, Pi.single l 1) = _
    rw [L.fderiv]
    exact Pi.single_apply l (1 : ℝ) i
  change p i * fderiv ℝ h (q, p) (0, Pi.single l 1) =
    (p i * fderiv ℝ h (q, p) (0, Pi.single l 1) +
      h (q, p) * fderiv ℝ (fun z : PhaseSpace N ↦ z.2 i) (q, p) (0, Pi.single l 1)) -
      (if i = l then 1 else 0) * h (q, p)
  rw [hLi]
  ring

/-- Pointwise momentum-space product rule for degree-2 kinetic transport:
$(p_i p_j) \partial_{p_l} h(q, p) = \partial_{p_l}(p_i p_j h)(q, p) -
(\delta_{il} p_j + \delta_{jl} p_i) h(q, p)$. -/
theorem partialP_coord_mul_coord_mul {N : ℕ} {h : PhaseSpace N → ℝ} {q p : ConfigSpace N}
    (hh : DifferentiableAt ℝ h (q, p)) (i j l : Fin N) :
    (p i * p j) * partialP h (q, p) l =
      partialP (fun z : PhaseSpace N ↦ (z.2 i * z.2 j) * h z) (q, p) l -
        ((if i = l then 1 else 0) * p j + (if j = l then 1 else 0) * p i) * h (q, p) := by
  have hd_j : DifferentiableAt ℝ (fun z : PhaseSpace N ↦ z.2 j) (q, p) :=
    differentiableAt_pi.mp differentiableAt_snd j
  have h1 := partialP_coord_mul (hd_j.fun_mul hh) i l
  have h2 := congrArg (p i * ·) (partialP_coord_mul hh j l)
  have hassoc : (fun z : PhaseSpace N ↦ z.2 i * (z.2 j * h z)) =
      fun z : PhaseSpace N ↦ (z.2 i * z.2 j) * h z := by
    funext z; ring
  rw [hassoc] at h1
  dsimp only at h1 h2
  linarith

private theorem integral_weight_mul_partialP {N : ℕ}
    {w w' : ConfigSpace N → ℝ} {h : PhaseSpace N → ℝ} {q : ConfigSpace N} (l : Fin N)
    (hw_diff : ∀ p, DifferentiableAt ℝ w p)
    (hw_deriv : ∀ p, fderiv ℝ w p (Pi.single l 1) = w' p)
    (hh_diff : ∀ p, DifferentiableAt ℝ h (q, p))
    (hw'h_int : Integrable (fun p ↦ w' p * h (q, p)))
    (hwh_int : Integrable (fun p ↦ w p * h (q, p)))
    (hwdp_int : Integrable (fun p ↦ w p * partialP h (q, p) l)) :
    (∫ p : ConfigSpace N, w p * partialP h (q, p) l) =
      -∫ p : ConfigSpace N, w' p * h (q, p) := by
  have hf'g : Integrable (fun p ↦ fderiv ℝ w p (Pi.single l 1) * h (q, p)) :=
    hw'h_int.congr (Filter.Eventually.of_forall fun p ↦ by dsimp only; rw [hw_deriv p])
  have hfg' : Integrable (fun p ↦ w p * fderiv ℝ (fun p' ↦ h (q, p')) p (Pi.single l 1)) :=
    hwdp_int.congr (Filter.Eventually.of_forall fun p ↦ by
      dsimp only; rw [fderiv_momentum_slice (hh_diff p) l])
  have h_ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (ConfigSpace N)))
    (f := w) (g := fun p ↦ h (q, p)) (v := Pi.single l 1)
    hf'g hfg' hwh_int (fun p _ ↦ hw_diff p)
    (fun p _ ↦ (hh_diff p).comp p (hasFDerivAt_prodMk_right q p).differentiableAt)
  have hlhs : (∫ p : ConfigSpace N, w p * fderiv ℝ (fun p' ↦ h (q, p')) p (Pi.single l 1)) =
      ∫ p : ConfigSpace N, w p * partialP h (q, p) l :=
    integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
      dsimp only; rw [fderiv_momentum_slice (hh_diff p) l])
  have hrhs : (∫ p : ConfigSpace N, fderiv ℝ w p (Pi.single l 1) * h (q, p)) =
      ∫ p : ConfigSpace N, w' p * h (q, p) :=
    integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by dsimp only; rw [hw_deriv p])
  rw [hlhs, hrhs] at h_ibp
  exact h_ibp

/-- Lebesgue integration by parts in momentum space for degree 0:
$\int_{\mathbb{R}^N} \partial_{p_l} h(q, p)\,dp = 0$. -/
theorem integral_partialP_eq_zero {N : ℕ} {h : PhaseSpace N → ℝ} {q : ConfigSpace N} (l : Fin N)
    (hh_diff : ∀ p, DifferentiableAt ℝ h (q, p))
    (hh_int : Integrable (fun p ↦ h (q, p)))
    (hdp_int : Integrable (fun p ↦ partialP h (q, p) l)) :
    (∫ p : ConfigSpace N, partialP h (q, p) l) = 0 := by
  have h1 := integral_weight_mul_partialP (w := fun _ ↦ 1) (w' := fun _ ↦ 0) l
    (fun _ ↦ differentiableAt_const 1) (fun _ ↦ by simp) hh_diff
    (by simp) (by simpa using hh_int) (by simpa using hdp_int)
  simpa using h1

/-- Lebesgue integration by parts in momentum space for degree 1:
$\int_{\mathbb{R}^N} p_i \partial_{p_l} h(q, p)\,dp =
-\delta_{il} \int_{\mathbb{R}^N} h(q, p)\,dp$. -/
theorem integral_coord_mul_partialP {N : ℕ} {h : PhaseSpace N → ℝ} {q : ConfigSpace N}
    (i l : Fin N)
    (hh_diff : ∀ p, DifferentiableAt ℝ h (q, p))
    (hh_int : Integrable (fun p ↦ h (q, p)))
    (hph_int : Integrable (fun p ↦ p i * h (q, p)))
    (hpdp_int : Integrable (fun p ↦ p i * partialP h (q, p) l)) :
    (∫ p : ConfigSpace N, p i * partialP h (q, p) l) =
      -(if i = l then kineticDensity h q else 0) := by
  rw [integral_weight_mul_partialP (w := fun p ↦ p i)
    (w' := fun _ ↦ if i = l then 1 else 0) l
    (fun p ↦ differentiableAt_apply i p) (fderiv_coord_single i l) hh_diff
    (hh_int.const_mul _) hph_int hpdp_int, integral_const_mul]
  split_ifs <;> simp [kineticDensity_apply]

/-- Lebesgue integration by parts in momentum space for degree 2:
$\int_{\mathbb{R}^N} p_i p_j \partial_{p_l} h(q, p)\,dp =
-(\delta_{il} P_j(q) + \delta_{jl} P_i(q))$. -/
theorem integral_coord_mul_coord_mul_partialP {N : ℕ} {h : PhaseSpace N → ℝ} {q : ConfigSpace N}
    (i j l : Fin N)
    (hh_diff : ∀ p, DifferentiableAt ℝ h (q, p))
    (hpi_int : Integrable (fun p ↦ p i * h (q, p)))
    (hpj_int : Integrable (fun p ↦ p j * h (q, p)))
    (hpp_int : Integrable (fun p ↦ (p i * p j) * h (q, p)))
    (hppdp_int : Integrable (fun p ↦ (p i * p j) * partialP h (q, p) l)) :
    (∫ p : ConfigSpace N, (p i * p j) * partialP h (q, p) l) =
      -((if i = l then kineticMomentum h j q else 0) +
        (if j = l then kineticMomentum h i q else 0)) := by
  have hw_deriv : ∀ p : ConfigSpace N,
      fderiv ℝ (fun p' : ConfigSpace N ↦ p' i * p' j) p (Pi.single l 1) =
        (if i = l then 1 else 0) * p j + (if j = l then 1 else 0) * p i := fun p ↦ by
    rw [fderiv_fun_mul (differentiableAt_apply i p) (differentiableAt_apply j p), add_apply]
    simp only [smul_apply, smul_eq_mul, fderiv_coord_single i l p, fderiv_coord_single j l p]
    ring
  have hw'h_int : Integrable (fun p : ConfigSpace N ↦
      ((if i = l then 1 else 0) * p j + (if j = l then 1 else 0) * p i) * h (q, p)) := by
    refine ((hpj_int.const_mul (if i = l then (1 : ℝ) else 0)).add
      (hpi_int.const_mul (if j = l then (1 : ℝ) else 0))).congr
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Pi.add_apply]
    ring
  rw [integral_weight_mul_partialP (w := fun p ↦ p i * p j) l
    (fun p ↦ (differentiableAt_apply i p).fun_mul (differentiableAt_apply j p))
    hw_deriv hh_diff hw'h_int hpp_int hppdp_int]
  congr 1
  have hsplit : (∫ p : ConfigSpace N,
      ((if i = l then 1 else 0) * p j + (if j = l then 1 else 0) * p i) * h (q, p)) =
      ∫ p : ConfigSpace N,
        ((if i = l then (1 : ℝ) else 0) * (p j * h (q, p)) +
          (if j = l then (1 : ℝ) else 0) * (p i * h (q, p))) :=
    integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by dsimp only; ring)
  rw [hsplit, integral_add (hpj_int.const_mul _) (hpi_int.const_mul _),
    integral_const_mul, integral_const_mul]
  congr 1 <;> (split_ifs <;> simp [kineticMomentum_apply])

private theorem timePartial_weighted_integral {N : ℕ}
    (w : ConfigSpace N → ℝ) (hw : Continuous w)
    (f : ℝ → PhaseSpace N → ℝ) (hf_smooth : ContDiff ℝ 1 (Function.uncurry f))
    (t : ℝ) (q : ConfigSpace N)
    (hf_int : Integrable (fun p ↦ w p * f t (q, p)))
    (hB : ∃ B : ConfigSpace N → ℝ, Integrable B ∧
      ∀ s ∈ Metric.ball t 1, ∀ p, |w p * timePartial f s (q, p)| ≤ B p) :
    Integrable (fun p ↦ w p * timePartial f t (q, p)) ∧
      timePartial (fun s x ↦ ∫ p : ConfigSpace N, w p * f s (x, p)) t q =
        ∫ p : ConfigSpace N, w p * timePartial f t (q, p) := by
  rcases hB with ⟨B, hB_int, hB_le⟩
  have h_hd : ∀ s p, HasDerivAt (fun r ↦ f r (q, p)) (timePartial f s (q, p)) s := by
    intro s p
    have hemb : HasDerivAt (fun r : ℝ ↦ (r, (q, p))) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (q, p))
    have hdf : DifferentiableAt ℝ (Function.uncurry f) (s, (q, p)) :=
      hf_smooth.contDiffAt.differentiableAt one_ne_zero
    have hcomp : HasDerivAt (fun r ↦ f r (q, p))
        (fderiv ℝ (Function.uncurry f) (s, (q, p)) (1, 0)) s := by
      change HasDerivAt (Function.uncurry f ∘ fun r : ℝ ↦ (r, (q, p))) _ s
      exact hdf.hasFDerivAt.comp_hasDerivAt s hemb
    rw [timePartial_eq, hcomp.deriv]
    exact hcomp
  have h_time_cont : Continuous (fun p : ConfigSpace N ↦ w p * timePartial f t (q, p)) := by
    refine hw.mul ?_
    have hderiv_eq : (fun p : ConfigSpace N ↦ timePartial f t (q, p)) =
        fun p ↦ fderiv ℝ (Function.uncurry f) (t, (q, p)) (1, 0) := by
      funext p
      have hemb : HasDerivAt (fun r : ℝ ↦ (r, (q, p))) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (q, p))
      have hdf : DifferentiableAt ℝ (Function.uncurry f) (t, (q, p)) :=
        hf_smooth.contDiffAt.differentiableAt one_ne_zero
      have hcomp : HasDerivAt (Function.uncurry f ∘ fun r : ℝ ↦ (r, (q, p)))
          (fderiv ℝ (Function.uncurry f) (t, (q, p)) (1, 0)) t :=
        hdf.hasFDerivAt.comp_hasDerivAt t hemb
      rw [timePartial_eq]
      exact hcomp.deriv
    rw [hderiv_eq]
    exact ((hf_smooth.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).clm_apply continuous_const
  have hF_meas : ∀ᶠ s in nhds t, AEStronglyMeasurable (fun p ↦ w p * f s (q, p)) volume :=
    Filter.Eventually.of_forall fun s ↦
      (hw.mul (hf_smooth.continuous.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  obtain ⟨hF'_int, h_hasDeriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball t 1) (Metric.ball_mem_nhds t zero_lt_one)
    hF_meas hf_int h_time_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p s hs ↦ by simpa [Real.norm_eq_abs] using hB_le s hs p)
    hB_int (Filter.Eventually.of_forall fun p s _ ↦ (h_hd s p).const_mul (w p))
  exact ⟨hF'_int, h_hasDeriv.deriv⟩

private theorem clm_norm_le_sum_single {N : ℕ} (L : ConfigSpace N →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ j : Fin N, |L (Pi.single j 1)| := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) fun u ↦ ?_
  have hu : u = ∑ j : Fin N, u j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  calc
    ‖L u‖ = |L (∑ j : Fin N, u j • Pi.single j (1 : ℝ))| := by rw [← hu, Real.norm_eq_abs]
    _ = |∑ j : Fin N, u j * L (Pi.single j 1)| := by rw [map_sum]; simp [smul_eq_mul]
    _ ≤ ∑ j : Fin N, |u j * L (Pi.single j 1)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin N, |u j| * |L (Pi.single j 1)| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin N, ‖u‖ * |L (Pi.single j 1)| :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (norm_le_pi_norm u j) (abs_nonneg _)
    _ = (∑ j : Fin N, |L (Pi.single j 1)|) * ‖u‖ := by rw [← Finset.mul_sum, mul_comm]

private theorem spatialPartial_weighted_integral {N : ℕ}
    (w : ConfigSpace N → ℝ) (hw : Continuous w)
    (h : PhaseSpace N → ℝ) (hh_smooth : ContDiff ℝ 1 h)
    (q : ConfigSpace N) (l : Fin N)
    (hh_int : Integrable (fun p ↦ w p * h (q, p)))
    (hB : ∃ B : ConfigSpace N → ℝ, Integrable B ∧
      ∀ x ∈ Metric.ball q 1, ∀ j p, |w p * partialQ h (x, p) j| ≤ B p) :
    Integrable (fun p ↦ w p * partialQ h (q, p) l) ∧
      spatialPartial l (fun x ↦ ∫ p : ConfigSpace N, w p * h (x, p)) q =
        ∫ p : ConfigSpace N, w p * partialQ h (q, p) l := by
  rcases hB with ⟨B, hB_int, hB_le⟩
  let F' : ConfigSpace N → ConfigSpace N → (ConfigSpace N →L[ℝ] ℝ) :=
    fun x p ↦ w p • (fderiv ℝ h (x, p)).comp
      (ContinuousLinearMap.inl ℝ (ConfigSpace N) (ConfigSpace N))
  have hF'_apply : ∀ x p j, F' x p (Pi.single j 1) = w p * partialQ h (x, p) j :=
    fun x p j ↦ by simp [F', partialQ_eq, smul_eq_mul]
  have hF'_cont : Continuous (F' q) :=
    hw.smul (((hh_smooth.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const)
  have hF_meas : ∀ᶠ x in nhds q, AEStronglyMeasurable (fun p ↦ w p * h (x, p)) volume :=
    Filter.Eventually.of_forall fun x ↦
      (hw.mul (hh_smooth.continuous.comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have h_diff : ∀ᵐ p : ConfigSpace N ∂volume, ∀ x ∈ Metric.ball q 1,
      HasFDerivAt (fun y ↦ w p * h (y, p)) (F' x p) x :=
    Filter.Eventually.of_forall fun p x _ ↦
      ((hh_smooth.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left x p)).const_smul (w p)
  have h_norm : ∀ p x, x ∈ Metric.ball q 1 → ‖F' x p‖ ≤ (N : ℝ) * B p := fun p x hx ↦ by
    calc
      ‖F' x p‖ ≤ ∑ j : Fin N, |F' x p (Pi.single j 1)| := clm_norm_le_sum_single (F' x p)
      _ ≤ ∑ _j : Fin N, B p := Finset.sum_le_sum fun j _ ↦ by
        rw [hF'_apply]; exact hB_le x hx j p
      _ = (N : ℝ) * B p := by simp [nsmul_eq_mul]
  have hF'_int : Integrable (F' q) volume :=
    (hB_int.const_mul (N : ℝ)).mono' hF'_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ h_norm p q (Metric.mem_ball_self zero_lt_one))
  have h_fderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball q 1) (Metric.ball_mem_nhds q zero_lt_one)
    hF_meas hh_int hF'_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall h_norm) (hB_int.const_mul (N : ℝ)) h_diff
  let evalL : (ConfigSpace N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1)
  refine ⟨(evalL.integrable_comp hF'_int).congr
    (Filter.Eventually.of_forall fun p ↦ hF'_apply q p l), ?_⟩
  rw [spatialPartial_eq, h_fderiv.fderiv]
  change evalL (∫ p : ConfigSpace N, F' q p) = _
  rw [← evalL.integral_comp_comm hF'_int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ hF'_apply q p l)

/-- Derivation of the degree-0 fluid continuity equation $\partial_t n + m^{-1}\nabla\cdot\bm{P}=0$
from `HoldsCanonicalVlasovEq`. -/
theorem canonicalVlasov_implies_densityHierarchyEq {N : ℕ} (m e : ℝ)
    (f : ℝ → PhaseSpace N → ℝ) (V : ℝ → ScalarField N)
    (hf_smooth : ContDiff ℝ 1 (Function.uncurry f))
    (hf_int : ∀ t q, Integrable (fun p ↦ f t (q, p)))
    (hpf_int : ∀ t q l, Integrable (fun p ↦ p l * f t (q, p)))
    (hdp_int : ∀ t q l, Integrable (fun p ↦ partialP (f t) (q, p) l))
    (hdt_dom : ∀ t q, ∃ B : ConfigSpace N → ℝ, Integrable B ∧
      ∀ s ∈ Metric.ball t 1, ∀ p, |timePartial f s (q, p)| ≤ B p)
    (hdq_dom : ∀ t q l, ∃ B : ConfigSpace N → ℝ, Integrable B ∧
      ∀ x ∈ Metric.ball q 1, ∀ j p, |p l * partialQ (f t) (x, p) j| ≤ B p)
    (hvlasov : HoldsCanonicalVlasovEq m e f V) :
    HoldsDensityHierarchyEq m (fun t ↦ kineticDensity (f t))
      (fun t ↦ kineticMomentum (f t)) := by
  rw [holdsDensityHierarchyEq_iff]
  intro t q
  have hft_smooth : ContDiff ℝ 1 (f t) :=
    hf_smooth.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hdt_int, hdt_eq⟩ := timePartial_weighted_integral
    (fun _ ↦ 1) continuous_const f hf_smooth t q
    (by simpa using hf_int t q)
    (by
      rcases hdt_dom t q with ⟨B, hBi, hBle⟩
      exact ⟨B, hBi, fun s hs p ↦ by simpa using hBle s hs p⟩)
  have hdq_all : ∀ l : Fin N,
      Integrable (fun p ↦ p l * partialQ (f t) (q, p) l) ∧
        spatialPartial l (kineticMomentum (f t) l) q =
          ∫ p : ConfigSpace N, p l * partialQ (f t) (q, p) l := fun l ↦
    spatialPartial_weighted_integral (fun p ↦ p l) (continuous_apply l)
      (f t) hft_smooth q l (hpf_int t q l) (hdq_dom t q l)
  have hnt : timePartial (fun s ↦ kineticDensity (f s)) t q =
      ∫ p : ConfigSpace N, timePartial f t (q, p) := by
    have hfun : (fun s x ↦ ∫ p : ConfigSpace N, (1 : ℝ) * f s (x, p)) =
        fun s ↦ kineticDensity (f s) := by funext s x; simp
    rw [← hfun, hdt_eq]
    simp
  have hdivP : spatialDiv (kineticMomentum (f t)) q =
      ∫ p : ConfigSpace N, ∑ l : Fin N, p l * partialQ (f t) (q, p) l := by
    rw [spatialDiv_eq]
    simp_rw [fun l ↦ (hdq_all l).2]
    exact (integral_sum_finset Finset.univ fun l _ ↦ (hdq_all l).1).symm
  rw [hnt, hdivP, ← integral_const_mul, ← integral_add (by simpa using hdt_int)
    ((integrable_sum_finset Finset.univ fun l _ ↦ (hdq_all l).1).const_mul m⁻¹)]
  have hpt : (fun p : ConfigSpace N ↦
      timePartial f t (q, p) + m⁻¹ * ∑ l : Fin N, p l * partialQ (f t) (q, p) l) =
      fun p ↦ e * ∑ l : Fin N, spatialPartial l (V t) q * partialP (f t) (q, p) l :=
    funext fun p ↦ by linarith [hvlasov t (q, p)]
  rw [hpt, integral_const_mul,
    integral_sum_finset Finset.univ fun l _ ↦ (hdp_int t q l).const_mul (spatialPartial l (V t) q)]
  have hzero : ∀ l ∈ (Finset.univ : Finset (Fin N)),
      (∫ p : ConfigSpace N, spatialPartial l (V t) q * partialP (f t) (q, p) l) = 0 := fun l _ ↦ by
    rw [integral_const_mul,
      integral_partialP_eq_zero l
        (fun p ↦ hft_smooth.contDiffAt.differentiableAt one_ne_zero)
        (hf_int t q) (hdp_int t q l), mul_zero]
  rw [Finset.sum_eq_zero hzero, mul_zero]

/-- Derivation of the degree-0 fluid continuity equation $\partial_t n + m^{-1}\nabla\cdot\bm{P}=0$
from printed `HoldsVlasovEq`. -/
theorem vlasov_implies_densityHierarchyEq {N : ℕ} (m e : ℝ)
    (f : ℝ → PhaseSpace N → ℝ) (V : ℝ → ScalarField N)
    (hf_smooth : ContDiff ℝ 1 (Function.uncurry f))
    (hf_int : ∀ t q, Integrable (fun p ↦ f t (q, p)))
    (hpf_int : ∀ t q l, Integrable (fun p ↦ p l * f t (q, p)))
    (hdp_int : ∀ t q l, Integrable (fun p ↦ partialP (f t) (q, p) l))
    (hdt_dom : ∀ t q, ∃ B : ConfigSpace N → ℝ, Integrable B ∧
      ∀ s ∈ Metric.ball t 1, ∀ p, |timePartial f s (q, p)| ≤ B p)
    (hdq_dom : ∀ t q l, ∃ B : ConfigSpace N → ℝ, Integrable B ∧
      ∀ x ∈ Metric.ball q 1, ∀ j p, |p l * partialQ (f t) (x, p) j| ≤ B p)
    (hvlasov : HoldsVlasovEq m e f V) :
    HoldsDensityHierarchyEq m (fun t ↦ kineticDensity (f t))
      (fun t ↦ kineticMomentum (f t)) :=
  canonicalVlasov_implies_densityHierarchyEq m (e * m⁻¹) f V
    hf_smooth hf_int hpf_int hdp_int hdt_dom hdq_dom hvlasov

/-- Derivation of the degree-1 fluid momentum hierarchy equation
$\partial_t \bm{P} + m^{-1}\nabla\cdot\mathbb{S} = -e n \nabla V$ from `HoldsCanonicalVlasovEq`. -/
theorem vlasov_implies_momentumHierarchyEq {N : ℕ} (m e : ℝ)
    (f : ℝ → PhaseSpace N → ℝ) (V : ℝ → ScalarField N)
    (hf_smooth : ContDiff ℝ 1 (Function.uncurry f))
    (hf_int : ∀ t q, Integrable (fun p ↦ f t (q, p)))
    (hpf_int : ∀ t q i, Integrable (fun p ↦ p i * f t (q, p)))
    (hppf_int : ∀ t q l i, Integrable (fun p ↦ (p l * p i) * f t (q, p)))
    (hpdp_int : ∀ t q i l, Integrable (fun p ↦ p i * partialP (f t) (q, p) l))
    (hdt_dom : ∀ t q i, ∃ B : ConfigSpace N → ℝ, Integrable B ∧
      ∀ s ∈ Metric.ball t 1, ∀ p, |p i * timePartial f s (q, p)| ≤ B p)
    (hdq_dom : ∀ t q l i, ∃ B : ConfigSpace N → ℝ, Integrable B ∧
      ∀ x ∈ Metric.ball q 1, ∀ j p, |(p l * p i) * partialQ (f t) (x, p) j| ≤ B p)
    (hvlasov : HoldsCanonicalVlasovEq m e f V) :
    HoldsMomentumHierarchyEq m e (fun t ↦ kineticDensity (f t)) V
      (fun t ↦ kineticMomentum (f t)) (fun t ↦ kineticMomentumFlux (f t)) := by
  rw [holdsMomentumHierarchyEq_iff]
  intro t i q
  have hft_smooth : ContDiff ℝ 1 (f t) :=
    hf_smooth.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hdt_int, hdt_eq⟩ := timePartial_weighted_integral
    (fun p ↦ p i) (continuous_apply i) f hf_smooth t q
    (hpf_int t q i) (hdt_dom t q i)
  have hdq_all : ∀ l : Fin N,
      Integrable (fun p ↦ (p l * p i) * partialQ (f t) (q, p) l) ∧
        spatialPartial l (fun x ↦ kineticMomentumFlux (f t) l i x) q =
          ∫ p : ConfigSpace N, (p l * p i) * partialQ (f t) (q, p) l := fun l ↦
    spatialPartial_weighted_integral (fun p ↦ p l * p i)
      ((continuous_apply l).mul (continuous_apply i))
      (f t) hft_smooth q l (hppf_int t q l i) (hdq_dom t q l i)
  have hdivS : tensorDiv2 (kineticMomentumFlux (f t)) q i =
      ∫ p : ConfigSpace N, ∑ l : Fin N, (p l * p i) * partialQ (f t) (q, p) l := by
    rw [tensorDiv2_eq]
    simp_rw [fun l ↦ (hdq_all l).2]
    exact (integral_sum_finset Finset.univ fun l _ ↦ (hdq_all l).1).symm
  rw [show timePartial (fun s x ↦ kineticMomentum (f s) i x) t q =
      ∫ p : ConfigSpace N, p i * timePartial f t (q, p) from hdt_eq,
    hdivS, ← integral_const_mul, ← integral_add hdt_int
      ((integrable_sum_finset Finset.univ fun l _ ↦ (hdq_all l).1).const_mul m⁻¹)]
  have hpt : (fun p : ConfigSpace N ↦
      p i * timePartial f t (q, p) +
        m⁻¹ * ∑ l : Fin N, (p l * p i) * partialQ (f t) (q, p) l) =
      fun p ↦ e * ∑ l : Fin N, spatialPartial l (V t) q * (p i * partialP (f t) (q, p) l) := by
    funext p
    have hv := congrArg (p i * ·) (hvlasov t (q, p))
    simp only [mul_zero, mul_sub, mul_add, Finset.mul_sum] at hv
    have hsum1 : (∑ x : Fin N, p i * (m⁻¹ * (p x * partialQ (f t) (q, p) x))) =
        m⁻¹ * ∑ l : Fin N, (p l * p i) * partialQ (f t) (q, p) l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum2 : (∑ x : Fin N, p i * (e * (spatialPartial x (V t) q * partialP (f t) (q, p) x))) =
        e * ∑ l : Fin N, spatialPartial l (V t) q * (p i * partialP (f t) (q, p) l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [hpt, integral_const_mul,
    integral_sum_finset Finset.univ fun l _ ↦
      (hpdp_int t q i l).const_mul (spatialPartial l (V t) q)]
  have hibp : ∀ l : Fin N,
      (∫ p : ConfigSpace N, spatialPartial l (V t) q * (p i * partialP (f t) (q, p) l)) =
        spatialPartial l (V t) q * (-(if i = l then kineticDensity (f t) q else 0)) := fun l ↦ by
    rw [integral_const_mul,
      integral_coord_mul_partialP i l
        (fun p ↦ hft_smooth.contDiffAt.differentiableAt one_ne_zero)
        (hf_int t q) (hpf_int t q i) (hpdp_int t q i l)]
  simp_rw [hibp, mul_neg, mul_ite, mul_zero, Finset.sum_neg_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- Printed `HoldsVlasovEq` implies the degree-1 momentum balance with force coefficient
$-(e m^{-1}) n \nabla V$. -/
theorem vlasov_implies_momentumHierarchyEq_scaled {N : ℕ} (m e : ℝ)
    (f : ℝ → PhaseSpace N → ℝ) (V : ℝ → ScalarField N)
    (hf_smooth : ContDiff ℝ 1 (Function.uncurry f))
    (hf_int : ∀ t q, Integrable (fun p ↦ f t (q, p)))
    (hpf_int : ∀ t q i, Integrable (fun p ↦ p i * f t (q, p)))
    (hppf_int : ∀ t q l i, Integrable (fun p ↦ (p l * p i) * f t (q, p)))
    (hpdp_int : ∀ t q i l, Integrable (fun p ↦ p i * partialP (f t) (q, p) l))
    (hdt_dom : ∀ t q i, ∃ B : ConfigSpace N → ℝ, Integrable B ∧
      ∀ s ∈ Metric.ball t 1, ∀ p, |p i * timePartial f s (q, p)| ≤ B p)
    (hdq_dom : ∀ t q l i, ∃ B : ConfigSpace N → ℝ, Integrable B ∧
      ∀ x ∈ Metric.ball q 1, ∀ j p, |(p l * p i) * partialQ (f t) (x, p) j| ≤ B p)
    (hvlasov : HoldsVlasovEq m e f V) :
    HoldsMomentumHierarchyEq m (e * m⁻¹) (fun t ↦ kineticDensity (f t)) V
      (fun t ↦ kineticMomentum (f t)) (fun t ↦ kineticMomentumFlux (f t)) :=
  vlasov_implies_momentumHierarchyEq m (e * m⁻¹) f V
    hf_smooth hf_int hpf_int hppf_int hpdp_int hdt_dom hdq_dom hvlasov

/-- Derivation of the degree-2 fluid momentum-flux hierarchy equation
$\partial_t \mathbb{S} + m^{-1}\nabla\cdot\mathcal{T} = -e(\nabla V \bm{P} + \bm{P}\nabla V)$
from `HoldsCanonicalVlasovEq`. -/
theorem vlasov_implies_momentumFluxHierarchyEq {N : ℕ} (m e : ℝ)
    (f : ℝ → PhaseSpace N → ℝ) (V : ℝ → ScalarField N)
    (hf_smooth : ContDiff ℝ 1 (Function.uncurry f))
    (hpf_int : ∀ t q i, Integrable (fun p ↦ p i * f t (q, p)))
    (hppf_int : ∀ t q i j, Integrable (fun p ↦ (p i * p j) * f t (q, p)))
    (hpppf_int : ∀ t q l i j, Integrable (fun p ↦ (p l * p i * p j) * f t (q, p)))
    (hppdp_int : ∀ t q i j l, Integrable (fun p ↦ (p i * p j) * partialP (f t) (q, p) l))
    (hdt_dom : ∀ t q i j, ∃ B : ConfigSpace N → ℝ, Integrable B ∧
      ∀ s ∈ Metric.ball t 1, ∀ p, |(p i * p j) * timePartial f s (q, p)| ≤ B p)
    (hdq_dom : ∀ t q l i j, ∃ B : ConfigSpace N → ℝ, Integrable B ∧
      ∀ x ∈ Metric.ball q 1, ∀ r p, |(p l * p i * p j) * partialQ (f t) (x, p) r| ≤ B p)
    (hvlasov : HoldsCanonicalVlasovEq m e f V) :
    HoldsMomentumFluxHierarchyEq m e V
      (fun t ↦ kineticMomentum (f t))
      (fun t ↦ kineticMomentumFlux (f t))
      (fun t ↦ kineticThirdMoment (f t)) := by
  rw [holdsMomentumFluxHierarchyEq_iff]
  intro t i j q
  have hft_smooth : ContDiff ℝ 1 (f t) :=
    hf_smooth.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hdt_int, hdt_eq⟩ := timePartial_weighted_integral
    (fun p ↦ p i * p j) ((continuous_apply i).mul (continuous_apply j)) f hf_smooth t q
    (hppf_int t q i j) (hdt_dom t q i j)
  have hdq_all : ∀ l : Fin N,
      Integrable (fun p ↦ (p l * p i * p j) * partialQ (f t) (q, p) l) ∧
        spatialPartial l (fun x ↦ kineticThirdMoment (f t) l i j x) q =
          ∫ p : ConfigSpace N, (p l * p i * p j) * partialQ (f t) (q, p) l := fun l ↦
    spatialPartial_weighted_integral (fun p ↦ p l * p i * p j)
      (((continuous_apply l).mul (continuous_apply i)).mul (continuous_apply j))
      (f t) hft_smooth q l (hpppf_int t q l i j) (hdq_dom t q l i j)
  have hdivT : tensorDiv3 (kineticThirdMoment (f t)) q i j =
      ∫ p : ConfigSpace N, ∑ l : Fin N, (p l * p i * p j) * partialQ (f t) (q, p) l := by
    rw [tensorDiv3_eq]
    simp_rw [fun l ↦ (hdq_all l).2]
    exact (integral_sum_finset Finset.univ fun l _ ↦ (hdq_all l).1).symm
  rw [show timePartial (fun s x ↦ kineticMomentumFlux (f s) i j x) t q =
      ∫ p : ConfigSpace N, (p i * p j) * timePartial f t (q, p) from hdt_eq,
    hdivT, ← integral_const_mul, ← integral_add hdt_int
      ((integrable_sum_finset Finset.univ fun l _ ↦ (hdq_all l).1).const_mul m⁻¹)]
  have hpt : (fun p : ConfigSpace N ↦
      (p i * p j) * timePartial f t (q, p) +
        m⁻¹ * ∑ l : Fin N, (p l * p i * p j) * partialQ (f t) (q, p) l) =
      fun p ↦
        e * ∑ l : Fin N, spatialPartial l (V t) q * ((p i * p j) * partialP (f t) (q, p) l) := by
    funext p
    have hv := congrArg ((p i * p j) * ·) (hvlasov t (q, p))
    simp only [mul_zero, mul_sub, mul_add, Finset.mul_sum] at hv
    have hsum1 : (∑ x : Fin N, (p i * p j) * (m⁻¹ * (p x * partialQ (f t) (q, p) x))) =
        m⁻¹ * ∑ l : Fin N, (p l * p i * p j) * partialQ (f t) (q, p) l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum2 :
        (∑ x : Fin N, (p i * p j) * (e * (spatialPartial x (V t) q * partialP (f t) (q, p) x))) =
        e * ∑ l : Fin N, spatialPartial l (V t) q * ((p i * p j) * partialP (f t) (q, p) l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [hpt, integral_const_mul,
    integral_sum_finset Finset.univ fun l _ ↦
      (hppdp_int t q i j l).const_mul (spatialPartial l (V t) q)]
  have hibp : ∀ l : Fin N,
      (∫ p : ConfigSpace N, spatialPartial l (V t) q * ((p i * p j) * partialP (f t) (q, p) l)) =
        -(spatialPartial l (V t) q * (if i = l then kineticMomentum (f t) j q else 0) +
          spatialPartial l (V t) q * (if j = l then kineticMomentum (f t) i q else 0)) := fun l ↦ by
    rw [integral_const_mul,
      integral_coord_mul_coord_mul_partialP i j l
        (fun p ↦ hft_smooth.contDiffAt.differentiableAt one_ne_zero)
        (hpf_int t q i) (hpf_int t q j) (hppf_int t q i j) (hppdp_int t q i j l)]
    ring
  simp_rw [hibp, Finset.sum_neg_distrib, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- Printed `HoldsVlasovEq` implies the degree-2 momentum-flux balance with force coefficient
$-(e m^{-1})(\nabla V \bm{P} + \bm{P}\nabla V)$. -/
theorem vlasov_implies_momentumFluxHierarchyEq_scaled {N : ℕ} (m e : ℝ)
    (f : ℝ → PhaseSpace N → ℝ) (V : ℝ → ScalarField N)
    (hf_smooth : ContDiff ℝ 1 (Function.uncurry f))
    (hpf_int : ∀ t q i, Integrable (fun p ↦ p i * f t (q, p)))
    (hppf_int : ∀ t q i j, Integrable (fun p ↦ (p i * p j) * f t (q, p)))
    (hpppf_int : ∀ t q l i j, Integrable (fun p ↦ (p l * p i * p j) * f t (q, p)))
    (hppdp_int : ∀ t q i j l, Integrable (fun p ↦ (p i * p j) * partialP (f t) (q, p) l))
    (hdt_dom : ∀ t q i j, ∃ B : ConfigSpace N → ℝ, Integrable B ∧
      ∀ s ∈ Metric.ball t 1, ∀ p, |(p i * p j) * timePartial f s (q, p)| ≤ B p)
    (hdq_dom : ∀ t q l i j, ∃ B : ConfigSpace N → ℝ, Integrable B ∧
      ∀ x ∈ Metric.ball q 1, ∀ r p, |(p l * p i * p j) * partialQ (f t) (x, p) r| ≤ B p)
    (hvlasov : HoldsVlasovEq m e f V) :
    HoldsMomentumFluxHierarchyEq m (e * m⁻¹) V
      (fun t ↦ kineticMomentum (f t))
      (fun t ↦ kineticMomentumFlux (f t))
      (fun t ↦ kineticThirdMoment (f t)) :=
  vlasov_implies_momentumFluxHierarchyEq m (e * m⁻¹) f V
    hf_smooth hpf_int hppf_int hpppf_int hppdp_int hdt_dom hdq_dom hvlasov

/-- **Source erratum counterexample (Section 1, line 50)**: For $N = 1$, $m = 2$, $e = 1$,
potential $V(t, q) = -q_0$, and spatially homogeneous traveling Gaussian
$f(t, q, p) = \exp(-(p_0 - t/2)^2)$, the printed Vlasov equation (`HoldsVlasovEq 2 1 f V`)
holds identically, yet the degree-1 momentum hierarchy equation `\eqref{momentum_eqn}`
(`HoldsMomentumHierarchyEq 2 1`) fails because the force term yields $-e m^{-1} n \nabla V$
rather than $-e n \nabla V$. -/
theorem erratum_printed_vlasov_mass_factor :
    let f : ℝ → PhaseSpace 1 → ℝ := fun t z ↦ Real.exp (-((z.2 0 - t / 2) ^ 2))
    let V : ℝ → ScalarField 1 := fun _ q ↦ -q 0
    HoldsVlasovEq 2 1 f V ∧
      ¬ HoldsMomentumHierarchyEq 2 1 (fun t ↦ kineticDensity (f t)) V
        (fun t ↦ kineticMomentum (f t)) (fun t ↦ kineticMomentumFlux (f t)) := by
  intro f V
  have hV_deriv : ∀ (t : ℝ) (q : ConfigSpace 1), spatialPartial 0 (V t) q = -1 := by
    intro t q
    rw [spatialPartial_eq]
    let L : ConfigSpace 1 →L[ℝ] ℝ := -ContinuousLinearMap.proj 0
    have hV_eq : V t = L := by funext x; simp [V, L]
    rw [hV_eq, L.fderiv]
    simp [L]
  have h_time : ∀ t (z : PhaseSpace 1),
      timePartial f t z = (z.2 0 - t / 2) * Real.exp (-((z.2 0 - t / 2) ^ 2)) := by
    intro t z
    rw [timePartial_eq]
    have hsub : HasDerivAt (fun s : ℝ ↦ z.2 0 - s / 2) (-(1 / 2)) t := by
      simpa [zero_sub] using (hasDerivAt_const t (z.2 0)).fun_sub ((hasDerivAt_id t).div_const 2)
    have h_inner : HasDerivAt (fun s : ℝ ↦ -((z.2 0 - s / 2) ^ 2)) (z.2 0 - t / 2) t := by
      have hpow := (hsub.pow 2).fun_neg
      convert hpow using 1
      ring
    simpa [f, mul_comm] using h_inner.exp.deriv
  have h_q : ∀ t (z : PhaseSpace 1), partialQ (f t) z 0 = 0 := by
    intro t z
    rw [partialQ_eq]
    have hemb : HasFDerivAt (fun x : ConfigSpace 1 ↦ (x, z.2))
        (ContinuousLinearMap.inl ℝ (ConfigSpace 1) (ConfigSpace 1)) z.1 :=
      hasFDerivAt_prodMk_left z.1 z.2
    have hdf : DifferentiableAt ℝ (f t) z := by
      have harg : DifferentiableAt ℝ (fun w : PhaseSpace 1 ↦ -((w.2 0 - t / 2) ^ 2)) z :=
        (((differentiableAt_pi.mp differentiableAt_snd 0).sub_const _).pow 2).neg
      exact harg.exp
    have hfd : fderiv ℝ (f t ∘ fun x : ConfigSpace 1 ↦ (x, z.2)) z.1 (Pi.single 0 1) = 0 := by
      have hfn : (f t ∘ fun x : ConfigSpace 1 ↦ (x, z.2)) =
          fun _ ↦ Real.exp (-((z.2 0 - t / 2) ^ 2)) := rfl
      rw [hfn]
      simp
    rw [fderiv_comp z.1 hdf hemb.differentiableAt, ContinuousLinearMap.comp_apply,
      hemb.fderiv, ContinuousLinearMap.inl_apply] at hfd
    exact hfd
  have h_p : ∀ t (z : PhaseSpace 1),
      partialP (f t) z 0 = -2 * (z.2 0 - t / 2) * Real.exp (-((z.2 0 - t / 2) ^ 2)) := by
    intro t z
    rw [partialP_eq]
    let L : PhaseSpace 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)
    have hL : HasFDerivAt (fun w : PhaseSpace 1 ↦ w.2 0 - t / 2) L z :=
      L.hasFDerivAt.sub_const (t / 2)
    have h_inner : HasFDerivAt (fun w : PhaseSpace 1 ↦ -((w.2 0 - t / 2) ^ 2))
        (-((2 * (z.2 0 - t / 2)) • L)) z := by
      have hneg := (hL.pow 2).fun_neg
      simpa using hneg
    rw [h_inner.exp.fderiv]
    simp [L, smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [holdsVlasovEq_iff]
    intro t z
    rw [Fin.sum_univ_one, Fin.sum_univ_one, h_time t z, h_q t z, hV_deriv t z.1, h_p t z]
    ring
  · intro hmom
    rw [holdsMomentumHierarchyEq_iff] at hmom
    have h0 := hmom 0 0 0
    have h_P_deriv : timePartial (fun s x ↦ kineticMomentum (f s) 0 x) 0 0 = 1 / 2 * √Real.pi := by
      let u := MeasurableEquiv.funUnique (Fin 1) ℝ
      have h_mp : MeasurePreserving u (volume : Measure (ConfigSpace 1)) volume :=
        MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
      have h_mom : ∀ s : ℝ, kineticMomentum (f s) 0 0 = (s / 2) * √Real.pi := by
        intro s
        rw [kineticMomentum_apply]
        have hcomp : (fun p : ConfigSpace 1 ↦ p 0 * f s (0, p)) =
            fun p ↦ (fun x : ℝ ↦ x * Real.exp (-((x - s / 2) ^ 2))) (u p) := by
          funext p; rfl
        rw [hcomp, h_mp.integral_comp' (g := fun x : ℝ ↦ x * Real.exp (-((x - s / 2) ^ 2)))]
        have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun x : ℝ ↦ x * Real.exp (-((x - s / 2) ^ 2))) (s / 2)
        have hfun : (fun x : ℝ ↦ (x + s / 2) * Real.exp (-((x + s / 2 - s / 2) ^ 2))) =
            fun x ↦ x * Real.exp (-(1 : ℝ) * x ^ 2) + (s / 2) * Real.exp (-(1 : ℝ) * x ^ 2) := by
          funext x
          simp only [add_sub_cancel_right]
          rw [show -(x ^ 2) = -(1 : ℝ) * x ^ 2 from by ring, add_mul]
        have h_odd : (∫ x : ℝ, x * Real.exp (-(1 : ℝ) * x ^ 2)) = 0 := by
          have hneg : (∫ x : ℝ, (-x) * Real.exp (-(1 : ℝ) * (-x) ^ 2)) =
              ∫ x : ℝ, x * Real.exp (-(1 : ℝ) * x ^ 2) :=
            MeasureTheory.integral_neg_eq_self (fun x : ℝ ↦ x * Real.exp (-(1 : ℝ) * x ^ 2)) volume
          have hneg2 : (fun x : ℝ ↦ (-x) * Real.exp (-(1 : ℝ) * (-x) ^ 2)) =
              fun x ↦ -(x * Real.exp (-(1 : ℝ) * x ^ 2)) := by
            funext x; simp
          rw [hneg2, integral_neg] at hneg
          linarith
        rw [← hshift, hfun, integral_add
          (by simpa using integrable_mul_exp_neg_mul_sq (b := 1) zero_lt_one)
          ((integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul (s / 2)),
          h_odd, zero_add, integral_const_mul, integral_gaussian 1, div_one]
      have hfun : (fun s ↦ kineticMomentum (f s) 0 0) = fun s ↦ (1 / 2 * √Real.pi) * s := by
        funext s; rw [h_mom s]; ring
      rw [timePartial_eq, hfun, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
    have h_S_const : ∀ x : ConfigSpace 1,
        kineticMomentumFlux (f 0) 0 0 x = kineticMomentumFlux (f 0) 0 0 0 := by
      intro x
      simp only [kineticMomentumFlux_apply, f]
    have h_divS : tensorDiv2 (kineticMomentumFlux (f 0)) 0 0 = 0 := by
      rw [tensorDiv2_eq, Fin.sum_univ_one]
      have hfun : (fun x : ConfigSpace 1 ↦ kineticMomentumFlux (f 0) 0 0 x) =
          fun _ ↦ kineticMomentumFlux (f 0) 0 0 0 := funext h_S_const
      rw [hfun, spatialPartial_const]
    have h_n0 : kineticDensity (f 0) 0 = √Real.pi := by
      rw [kineticDensity_apply]
      let u := MeasurableEquiv.funUnique (Fin 1) ℝ
      have h_mp : MeasurePreserving u (volume : Measure (ConfigSpace 1)) volume :=
        MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
      have hcomp : (fun p : ConfigSpace 1 ↦ f 0 (0, p)) =
          fun p ↦ (fun y : ℝ ↦ Real.exp (-(1 : ℝ) * y ^ 2)) (u p) := by
        funext p; simp [u, f]
      rw [hcomp, h_mp.integral_comp' (g := fun y : ℝ ↦ Real.exp (-(1 : ℝ) * y ^ 2)),
        integral_gaussian 1, div_one]
    rw [h_P_deriv, h_divS, h_n0, hV_deriv 0 0] at h0
    have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    linarith

end Papers.arxiv_2308_02733
