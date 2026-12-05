module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yayu Guo, Mejdi Azaiez, Chuanju Xu, "An
   efficient numerical method for the anisotropic phase field dendritic crystal growth model",
   arXiv:2310.10506, https://arxiv.org/abs/2310.10506. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yayu Guo, Mejdi Azaïez, and Chuanju Xu,
"An efficient numerical method for the anisotropic phase field dendritic crystal growth model",
arXiv:2310.10506 (v11), https://arxiv.org/abs/2310.10506.
Original paper copyright (c) 2023 Yayu Guo, Mejdi Azaïez, and Chuanju Xu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2310_10506/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2310_10506.Anisotropy

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Continuum Free Energy, Energy Dissipation Law, and SAV Reformulation

This file formalizes the continuum free-energy functional, variational derivatives, periodic
integration-by-parts calculus for Lipschitz anisotropic fluxes, continuous energy dissipation law,
and stabilized scalar auxiliary variable (SAV) reformulation from Section 2 of Yayu Guo, Mejdi
Azaïez, and Chuanju Xu, *"An efficient numerical method for the anisotropic phase field dendritic
crystal growth model"* (`arXiv:2310.10506v11`).

## Main declarations

* `Papers.arxiv_2310_10506.periodicBox`, `Papers.arxiv_2310_10506.periodicCube`,
  `Papers.arxiv_2310_10506.periodicSquare`, `Papers.arxiv_2310_10506.IsBoxPeriodic`,
  `Papers.arxiv_2310_10506.IsTwoPiPeriodic`: rectangular periodic domains in
  `EuclideanSpace ℝ (Fin d)` and coordinatewise periodicity predicates, together with exact
  Lebesgue volume evaluations `volume_real_periodicBox`, `volume_real_periodicCube`, and
  `volume_real_periodicSquare`.
* `Papers.arxiv_2310_10506.eucDiv`,
  `Papers.arxiv_2310_10506.integral_eucDiv_periodicBox_eq_zero`,
  `Papers.arxiv_2310_10506.integral_mul_eucDiv_periodicBox`,
  `Papers.arxiv_2310_10506.integral_mul_laplacian_periodicBox`: Euclidean divergence `tr (Df)`,
  the periodic divergence theorem for globally Lipschitz vector fields (via Rademacher's theorem
  and Fubini), periodic integration by parts against `C¹` test functions, and periodic Green's
  first identity for the Laplacian `Δ`.
* `Papers.arxiv_2310_10506.l2NormSq`, `Papers.arxiv_2310_10506.l2Norm`,
  `Papers.arxiv_2310_10506.gradL2NormSq`, `Papers.arxiv_2310_10506.gradL2Norm`,
  `Papers.arxiv_2310_10506.freeEnergy`, `Papers.arxiv_2310_10506.one_le_freeEnergy`,
  `Papers.arxiv_2310_10506.surface_thermal_add_one_le_freeEnergy`: `L²(Ω)` and `H¹`-seminorm
  quantities and the shifted free energy `E(φ, u) ≥ 1`.
* `Papers.arxiv_2310_10506.varDerivE`, `Papers.arxiv_2310_10506.varDerivE_fourfold_zero_sigma`,
  `Papers.arxiv_2310_10506.varDerivE_fourfold_two_of_grad_snd_zero`,
  `Papers.arxiv_2310_10506.dissipation_integral_eq_of_zero_boundary_flux`,
  `Papers.arxiv_2310_10506.hasDerivAt_freeEnergy_periodicCube_fourfold`,
  `Papers.arxiv_2310_10506.deriv_freeEnergy_periodicCube_fourfold_nonpos`: the variational
  derivative `δE / δφ = -∇ · J(∇φ) + f(φ)`, its isotropic and axis-aligned reductions, and the
  continuous energy dissipation law `dE / dt = -‖√τ φ_t‖₀² - (λ D / (ε K)) ‖∇u‖₀² ≤ 0` without any
  non-vanishing assumption on `∇φ`.
* `Papers.arxiv_2310_10506.modifiedEnergy1`, `Papers.arxiv_2310_10506.modifiedEnergy2`,
  `Papers.arxiv_2310_10506.freeEnergy_eq_modifiedEnergy1_add_modifiedEnergy2`,
  `Papers.arxiv_2310_10506.varDerivE1`, `Papers.arxiv_2310_10506.varDerivE2`,
  `Papers.arxiv_2310_10506.varDerivE1_add_varDerivE2_eq_varDerivE`,
  `Papers.arxiv_2310_10506.dissipationH`, `Papers.arxiv_2310_10506.auxVar_ode_iff_eq_on_Icc`,
  `Papers.arxiv_2310_10506.sav_reformulation_iff_governing_system`,
  `Papers.arxiv_2310_10506.sav_reformulation_iff_periodicCube_fourfold`: the linear-stabilizer
  splitting `E = E₁ + E₂`, dissipation functional `𝓗(φ, u)`, and strict equivalence between the
  original phase-field/heat PDE system and its SAV reformulation on `[0, T]`.

## Source correspondence

* Section 2 (`arXiv:2310.10506v11`, eq. `(2.1)` / `\label{energy}` and Remark 2.1 / `\label{rm0}`):
  `freeEnergy`, `one_le_freeEnergy`, `freeEnergy_pos`, `surface_thermal_add_one_le_freeEnergy`.
* Section 2 (`arXiv:2310.10506v11`, eqs. `(2.4a)`–`(2.4b)` / `\label{2.1a}`–`\label{2.1b}` and
  eq. `(2.5)` / `\label{1.5}`): `varDerivE`, `dissipation_integral_eq_of_zero_boundary_flux`,
  `hasDerivAt_freeEnergy_periodicCube_fourfold`, `deriv_freeEnergy_periodicCube_fourfold_nonpos`.
* Section 2 (`arXiv:2310.10506v11`, eq. `(2.6)` / `\label{reforenergy}`, eqs. `(2.7)`–`(2.9)` /
  `\label{av}`, and eqs. `(2.10a)`–`(2.10c)` /
  `\label{reform_1}`–`\label{reform_3}`): `modifiedEnergy1`, `modifiedEnergy2`,
  `freeEnergy_eq_modifiedEnergy1_add_modifiedEnergy2`, `varDerivE1`, `varDerivE2`,
  `stabilized_phase_eq_iff`, `dissipationH`, `auxVar_ode_iff_eq_on_Icc`,
  `sav_reformulation_iff_governing_system`, `sav_reformulation_iff_periodicCube_fourfold`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_10506

open InnerProductSpace Laplacian MeasureTheory Set
open scoped Gradient RealInnerProductSpace Topology

/-! ### Periodic rectangular domains and periodicity predicates -/

/-- The open rectangular box `∏ᵢ (0, L i)` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def periodicBox {d : ℕ} (L : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' Set.pi Set.univ fun i ↦ Set.Ioo 0 (L i)

/-- The canonical periodic cube `(0, 2π)^d` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def periodicCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  periodicBox fun _ ↦ 2 * Real.pi

/-- The canonical two-dimensional periodic square `(0, 2π)²` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def periodicSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  periodicCube 2

/-- Coordinatewise `L`-periodicity `f (x + L i • eᵢ) = f x` on `EuclideanSpace ℝ (Fin d)`. -/
def IsBoxPeriodic {d : ℕ} (L : Fin d → ℝ) {α : Type*} (f : EuclideanSpace ℝ (Fin d) → α) : Prop :=
  ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)), f (x + L i • EuclideanSpace.single i 1) = f x

/-- Coordinatewise `2π`-periodicity on `EuclideanSpace ℝ (Fin d)`. -/
def IsTwoPiPeriodic {d : ℕ} {α : Type*} (f : EuclideanSpace ℝ (Fin d) → α) : Prop :=
  IsBoxPeriodic (fun _ ↦ 2 * Real.pi) f

theorem periodicBox_def {d : ℕ} (L : Fin d → ℝ) :
    periodicBox L = WithLp.ofLp ⁻¹' Set.pi Set.univ fun i ↦ Set.Ioo 0 (L i) := by rfl

theorem periodicCube_def (d : ℕ) : periodicCube d = periodicBox fun _ ↦ 2 * Real.pi := by rfl

theorem periodicSquare_def : periodicSquare = periodicCube 2 := by rfl

@[simp, grind =]
theorem isBoxPeriodic_iff {d : ℕ} {L : Fin d → ℝ} {α : Type*} {f : EuclideanSpace ℝ (Fin d) → α} :
    IsBoxPeriodic L f ↔
      ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
        f (x + L i • EuclideanSpace.single i 1) = f x := Iff.rfl

@[simp, grind =]
theorem isTwoPiPeriodic_iff {d : ℕ} {α : Type*} {f : EuclideanSpace ℝ (Fin d) → α} :
    IsTwoPiPeriodic f ↔ IsBoxPeriodic (fun _ ↦ 2 * Real.pi) f := Iff.rfl

@[simp, grind =]
theorem mem_periodicBox {d : ℕ} {L : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ periodicBox L ↔ ∀ i, x i ∈ Set.Ioo 0 (L i) := by simp [periodicBox]

@[simp, grind =]
theorem mem_periodicCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ periodicCube d ↔ ∀ i, x i ∈ Set.Ioo 0 (2 * Real.pi) := by simp [periodicCube]

/-- `periodicBox L` is Borel measurable. -/
theorem measurableSet_periodicBox {d : ℕ} (L : Fin d → ℝ) : MeasurableSet (periodicBox L) :=
  (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

/-- `periodicCube d` is Borel measurable. -/
theorem measurableSet_periodicCube (d : ℕ) : MeasurableSet (periodicCube d) :=
  measurableSet_periodicBox _

/-- `periodicSquare` is Borel measurable. -/
theorem measurableSet_periodicSquare : MeasurableSet periodicSquare :=
  measurableSet_periodicCube 2

/-- `periodicBox L` is metrically bounded in `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_periodicBox {d : ℕ} (L : Fin d → ℝ) : Bornology.IsBounded (periodicBox L) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨∑ i : Fin d, |L i|, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hmem := mem_periodicBox.mp hx
  calc
    ‖x‖ ≤ ∑ i : Fin d, ‖x i • EuclideanSpace.single i (1 : ℝ)‖ := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x]
      simpa using norm_sum_le Finset.univ fun i ↦ x i • EuclideanSpace.basisFun (Fin d) ℝ i
    _ ≤ ∑ i : Fin d, |L i| := Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one,
        abs_of_pos (hmem i).1]
      exact (hmem i).2.le.trans (le_abs_self _)

/-- `periodicCube d` is metrically bounded. -/
theorem isBounded_periodicCube (d : ℕ) : Bornology.IsBounded (periodicCube d) :=
  isBounded_periodicBox _

private lemma volume_periodicBox_lt_top {d : ℕ} (L : Fin d → ℝ) :
    volume (periodicBox L) < ⊤ :=
  (isBounded_periodicBox L).measure_lt_top

/-- For nonnegative side lengths `L`, the real Lebesgue volume of `periodicBox L` is `∏ᵢ L i`. -/
theorem volume_real_periodicBox {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 ≤ L i) :
    volume.real (periodicBox L) = ∏ i : Fin d, L i := by
  have hs : MeasurableSet (Set.pi Set.univ fun i : Fin d ↦ Set.Ioo 0 (L i)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [periodicBox, ← MeasureTheory.map_measureReal_apply
      (PiLp.volume_preserving_ofLp (Fin d)).measurable hs,
    (PiLp.volume_preserving_ofLp (Fin d)).map_eq, Measure.real,
    Real.volume_pi_Ioo_toReal hL]
  simp

/-- The real Lebesgue volume of `periodicCube d = (0, 2π)^d` is `(2π)^d`. -/
theorem volume_real_periodicCube (d : ℕ) :
    volume.real (periodicCube d) = (2 * Real.pi) ^ d := by
  rw [periodicCube, volume_real_periodicBox fun _ ↦ by positivity]; simp

/-- The real Lebesgue volume of `periodicSquare = (0, 2π)²` is `(2π)²`. -/
theorem volume_real_periodicSquare :
    volume.real periodicSquare = (2 * Real.pi) ^ 2 :=
  volume_real_periodicCube 2

/-! ### Periodic lattice reduction and boundedness of periodic fields -/

private lemma isBoxPeriodic_nsmul {d : ℕ} {L : Fin d → ℝ} {α : Type*}
    {f : EuclideanSpace ℝ (Fin d) → α} (hf : IsBoxPeriodic L f) (i : Fin d) :
    ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      f (x + ((k : ℝ) * L i) • EuclideanSpace.single i 1) = f x
  | 0, x => by simp
  | n + 1, x => by
    have hsplit : x + (((n + 1 : ℕ) : ℝ) * L i) • EuclideanSpace.single i 1 =
        (x + ((n : ℝ) * L i) • EuclideanSpace.single i 1) +
          L i • EuclideanSpace.single i 1 := by
      push_cast; rw [add_mul, one_mul, add_smul, add_assoc]
    rw [hsplit, hf i, isBoxPeriodic_nsmul hf i n]

private lemma isBoxPeriodic_zsmul {d : ℕ} {L : Fin d → ℝ} {α : Type*}
    {f : EuclideanSpace ℝ (Fin d) → α} (hf : IsBoxPeriodic L f) (i : Fin d) (k : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    f (x + ((k : ℝ) * L i) • EuclideanSpace.single i 1) = f x := by
  cases k with
  | ofNat n => simpa using isBoxPeriodic_nsmul hf i n x
  | negSucc n =>
    have hpos := isBoxPeriodic_nsmul hf i (n + 1)
      (x + ((Int.negSucc n : ℝ) * L i) • EuclideanSpace.single i 1)
    have hcancel : (x + ((Int.negSucc n : ℝ) * L i) • EuclideanSpace.single i 1) +
        (((n + 1 : ℕ) : ℝ) * L i) • EuclideanSpace.single i 1 = x := by
      rw [add_assoc, ← add_smul, ← add_mul,
        show (Int.negSucc n : ℝ) + ((n + 1 : ℕ) : ℝ) = 0 by rw [Int.cast_negSucc]; ring,
        zero_mul, zero_smul, add_zero]
    rw [hcancel] at hpos
    exact hpos.symm

private lemma isBoxPeriodic_sum {d : ℕ} {L : Fin d → ℝ} {α : Type*}
    {f : EuclideanSpace ℝ (Fin d) → α} (hf : IsBoxPeriodic L f) (m : Fin d → ℤ)
    (s : Finset (Fin d)) :
    ∀ x : EuclideanSpace ℝ (Fin d),
      f (x + ∑ i ∈ s, ((m i : ℝ) * L i) • EuclideanSpace.single i 1) = f x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    intro x
    rw [Finset.sum_cons, ← add_assoc, ih, isBoxPeriodic_zsmul hf a (m a)]

private lemma exists_mem_closedBox_of_isBoxPeriodic {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {α : Type*} {f : EuclideanSpace ℝ (Fin d) → α} (hf : IsBoxPeriodic L f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ y ∈ (WithLp.ofLp ⁻¹' Set.pi Set.univ fun i ↦ Set.Icc 0 (L i)), f y = f x := by
  let m : Fin d → ℤ := fun i ↦ -⌊x i / L i⌋
  let y : EuclideanSpace ℝ (Fin d) :=
    x + ∑ i : Fin d, ((m i : ℝ) * L i) • EuclideanSpace.single i 1
  refine ⟨y, fun i _ ↦ ?_, isBoxPeriodic_sum hf m Finset.univ x⟩
  have hcoord : y i = x i - ⌊x i / L i⌋ * L i := by
    simp [y, m, PiLp.add_apply, Pi.single_apply]; ring
  rw [hcoord]
  have h1 := (le_div_iff₀ (hL i)).mp (Int.floor_le (x i / L i))
  have h2 := (div_lt_iff₀ (hL i)).mp (Int.lt_floor_add_one (x i / L i))
  constructor <;> linarith

private lemma exists_norm_bound_of_continuous_isBoxPeriodic {d : ℕ} {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) {E : Type*} [SeminormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hcont : Continuous f) (hf : IsBoxPeriodic L f) :
    ∃ M : NNReal, ∀ x, ‖f x‖ ≤ M := by
  let Kset : Set (EuclideanSpace ℝ (Fin d)) :=
    WithLp.toLp 2 '' (Set.pi Set.univ fun i : Fin d ↦ Set.Icc 0 (L i))
  have hK_eq : Kset = (WithLp.ofLp ⁻¹' Set.pi Set.univ fun i ↦ Set.Icc 0 (L i)) := by
    ext x; exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩
  have hK_compact : IsCompact Kset :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨Real.toNNReal C, fun x ↦ ?_⟩
  obtain ⟨y, hy, hfy⟩ := exists_mem_closedBox_of_isBoxPeriodic hL hf x
  rw [← hfy]
  exact (hC y (hK_eq ▸ hy)).trans (Real.le_coe_toNNReal C)

private lemma isBoxPeriodic_gradient {d : ℕ} {L : Fin d → ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoxPeriodic L φ) : IsBoxPeriodic L (∇ φ) := fun i x ↦ by
  let p := L i • EuclideanSpace.single i (1 : ℝ)
  have hshift : (fun y ↦ φ (y + p)) = φ := funext fun y ↦ hφ i y
  calc
    ∇ φ (x + p) = (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun y ↦ φ (y + p)) x) := by
      rw [fderiv_comp_add_right]; rfl
    _ = ∇ φ x := by rw [hshift]; rfl

private lemma exists_lipschitzWith_of_contDiff_one_isBoxPeriodic {d : ℕ} {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : ContDiff ℝ 1 f) (hPer : IsBoxPeriodic L f) :
    ∃ K : NNReal, LipschitzWith K f := by
  have hPer' : IsBoxPeriodic L (fderiv ℝ f) := fun i x ↦ by
    let p := L i • EuclideanSpace.single i (1 : ℝ)
    have hshift : (fun y ↦ f (y + p)) = f := funext fun y ↦ hPer i y
    calc fderiv ℝ f (x + p) = fderiv ℝ (fun y ↦ f (y + p)) x := (fderiv_comp_add_right p).symm
      _ = fderiv ℝ f x := by rw [hshift]
  obtain ⟨M, hM⟩ :=
    exists_norm_bound_of_continuous_isBoxPeriodic hL (hf.continuous_fderiv one_ne_zero) hPer'
  exact ⟨M, lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable one_ne_zero) fun x ↦
    NNReal.coe_le_coe.mp (hM x)⟩

/-! ### Euclidean divergence and periodic integration by parts -/

/-- The Euclidean divergence `∇ · V (x) = tr (DV x)` of a vector field on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def eucDiv {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ V x).toLinearMap

theorem eucDiv_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    eucDiv V x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ V x).toLinearMap := by rfl

/-- Coordinate expansion `eucDiv V x = ∑ᵢ (fderiv ℝ V x eᵢ) i` in the standard orthonormal basis.
-/
theorem eucDiv_eq_sum_fderiv {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    eucDiv V x = ∑ i : Fin d, (fderiv ℝ V x (EuclideanSpace.single i 1)) i := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [eucDiv, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [b, LinearMap.toMatrix_apply]

/-- For `φ` of class `C²` at `x`, the divergence of its gradient `∇ φ` is the Laplacian `Δ φ x`. -/
theorem eucDiv_gradient_eq_laplacian {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) :
    eucDiv (∇ φ) x = Δ φ x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdgrad : DifferentiableAt ℝ (∇ φ) x :=
    (hφ.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hdf,
    eucDiv_eq_sum_fderiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (fun y ↦ fderiv ℝ φ y (EuclideanSpace.basisFun (Fin d) ℝ i)) =
      fun y ↦ (∇ φ y) i := funext fun y ↦ by
    rw [← inner_gradient_left, EuclideanSpace.inner_basisFun_real]
  rw [hcoord, EuclideanSpace.basisFun_apply]
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (∇ φ y) i)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).comp (fderiv ℝ (∇ φ) x)) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (∇ φ x) i).comp x hdgrad.hasFDerivAt
  rw [hproj.fderiv]; rfl

/-- Product rule `∇ · (ψ V) = ψ (∇ · V) + ⟪∇ψ, V⟫` at a point of differentiability. -/
theorem eucDiv_smul {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hψ : DifferentiableAt ℝ ψ x)
    (hV : DifferentiableAt ℝ V x) :
    eucDiv (fun y ↦ ψ y • V y) x = ψ x * eucDiv V x + ⟪∇ ψ x, V x⟫ := by
  rw [eucDiv, TauCeti.trace_fderiv_smul hψ hV, ← eucDiv, inner_gradient_left]

/-- Additivity of `eucDiv` at a point where both vector fields are differentiable. -/
theorem eucDiv_add {d : ℕ} {V W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x) :
    eucDiv (fun y ↦ V y + W y) x = eucDiv V x + eucDiv W x := by
  rw [eucDiv, fderiv_fun_add hV hW, ContinuousLinearMap.toLinearMap_add, map_add, ← eucDiv,
    ← eucDiv]

/-- `eucDiv` commutes with negation without differentiability assumptions. -/
@[simp]
theorem eucDiv_neg {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    eucDiv (fun y ↦ -V y) x = -eucDiv V x := by
  change eucDiv (-V) x = -eucDiv V x
  rw [eucDiv, fderiv_neg, ContinuousLinearMap.toLinearMap_neg, map_neg, ← eucDiv]

/-- `eucDiv` is homogeneous under constant scalar multiplication without differentiability
assumptions. -/
theorem eucDiv_const_smul {d : ℕ} (c : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    eucDiv (fun y ↦ c • V y) x = c * eucDiv V x := by
  change eucDiv (c • V) x = c * eucDiv V x
  rw [eucDiv, fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearMap.toLinearMap_smul,
    map_smul, smul_eq_mul, ← eucDiv]

private lemma integrableOn_fderiv_coord_on_lipschitz {d : ℕ}
    {s u : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (hfin : volume s < ⊤)
    (hsu : ∀ x ∈ s, u ∈ 𝓝 x) {K : NNReal}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hLip : LipschitzOnWith K V u)
    (i : Fin d) :
    IntegrableOn (fun x ↦ (fderiv ℝ V x (EuclideanSpace.single i 1)) i) s := by
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      (fderiv ℝ V x (EuclideanSpace.single i 1)) i :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).continuous.measurable.comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace.single i 1)).continuous.measurable.comp (measurable_fderiv ℝ V))
  refine (integrableOn_const (C := (K : ℝ)) hfin.ne).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  calc
    ‖(fderiv ℝ V x (EuclideanSpace.single i 1)) i‖
        ≤ ‖fderiv ℝ V x (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖fderiv ℝ V x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (fderiv ℝ V x).le_opNorm _
    _ ≤ K * 1 := by
        gcongr
        · exact norm_fderiv_le_of_lipschitzOn ℝ (hsu x hx) hLip
        · rw [PiLp.norm_single, norm_one]
    _ = K := mul_one _

private lemma integrableOn_fderiv_coord_of_lipschitz {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) (hfin : volume s < ⊤) {K : NNReal}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hLip : LipschitzWith K V)
    (i : Fin d) :
    IntegrableOn (fun x ↦ (fderiv ℝ V x (EuclideanSpace.single i 1)) i) s :=
  integrableOn_fderiv_coord_on_lipschitz hs hfin (fun _ _ ↦ Filter.univ_mem)
    (lipschitzOnWith_univ.mpr hLip) i

private lemma integrableOn_eucDiv_on_lipschitz {d : ℕ}
    {s u : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (hfin : volume s < ⊤)
    (hsu : ∀ x ∈ s, u ∈ 𝓝 x) {K : NNReal}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hLip : LipschitzOnWith K V u) :
    IntegrableOn (eucDiv V) s := by
  rw [show eucDiv V = fun x ↦ ∑ i : Fin d, (fderiv ℝ V x (EuclideanSpace.single i 1)) i from
    funext (eucDiv_eq_sum_fderiv V)]
  exact integrable_finsetSum _ fun i _ ↦
    integrableOn_fderiv_coord_on_lipschitz hs hfin hsu hLip i

private lemma integrableOn_eucDiv_of_lipschitz {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) (hfin : volume s < ⊤) {K : NNReal}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hLip : LipschitzWith K V) :
    IntegrableOn (eucDiv V) s :=
  integrableOn_eucDiv_on_lipschitz hs hfin (fun _ _ ↦ Filter.univ_mem)
    (lipschitzOnWith_univ.mpr hLip)

/-- **Periodic divergence theorem for Lipschitz vector fields**: if `V` is globally Lipschitz and
coordinatewise `L`-periodic on `EuclideanSpace ℝ (Fin d)` with `∀ i, 0 < L i`, then
`∫ x in periodicBox L, eucDiv V x = 0`. -/
theorem integral_eucDiv_periodicBox_eq_zero {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {K : NNReal} {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hLip : LipschitzWith K V) (hPer : IsBoxPeriodic L V) :
    ∫ x in periodicBox L, eucDiv V x = 0 := by
  cases d with
  | zero => simp [eucDiv_eq_sum_fderiv]
  | succ n =>
    simp_rw [eucDiv_eq_sum_fderiv]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrableOn_fderiv_coord_of_lipschitz (measurableSet_periodicBox L)
        (volume_periodicBox_lt_top L) hLip i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun x ↦ (fderiv ℝ V x (EuclideanSpace.single i 1)) i
    let eLp : (Fin (n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
      MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
    have heLp_mp : MeasurePreserving eLp volume volume := PiLp.volume_preserving_toLp (Fin (n + 1))
    let B : Set (Fin (n + 1) → ℝ) := Set.pi Set.univ fun j ↦ Set.Ioo 0 (L j)
    have hg_int : IntegrableOn g (periodicBox L) :=
      integrableOn_fderiv_coord_of_lipschitz (measurableSet_periodicBox L)
        (volume_periodicBox_lt_top L) hLip i
    rw [← heLp_mp.setIntegral_preimage_emb eLp.measurableEmbedding g (periodicBox L)]
    change ∫ y in B, g (eLp y) = 0
    let eS := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    have heS_mp : MeasurePreserving eS (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    let B' : Set (Fin n → ℝ) := Set.pi Set.univ fun j ↦ Set.Ioo 0 (L (i.succAbove j))
    have hpre_S : eS ⁻¹' B = Set.Ioo 0 (L i) ×ˢ B' := by
      ext ⟨s, z⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, B, B']
      change (∀ j, @Fin.insertNth n (fun _ ↦ ℝ) i s z j ∈ Set.Ioo 0 (L j)) ↔
        s ∈ Set.Ioo 0 (L i) ∧ ∀ j, z j ∈ Set.Ioo 0 (L (i.succAbove j))
      rw [i.forall_iff_succAbove]
      simp
    have hgB_int : IntegrableOn (fun y ↦ g (eLp y)) B :=
      (heLp_mp.integrableOn_comp_preimage eLp.measurableEmbedding).mpr hg_int
    have hgProd_int : IntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ g (eLp (eS p)))
        (Set.Ioo 0 (L i) ×ˢ B') (volume.prod volume) := by
      rw [← hpre_S]
      exact (heS_mp.integrableOn_comp_preimage eS.measurableEmbedding).mpr hgB_int
    rw [← heS_mp.setIntegral_preimage_emb eS.measurableEmbedding (fun y ↦ g (eLp y)) B,
      hpre_S]
    change ∫ x in Set.Ioo 0 (L i) ×ˢ B',
      (fun q : (Fin n → ℝ) × ℝ ↦ g (eLp (eS q.swap))) x.swap ∂volume.prod volume = 0
    rw [setIntegral_prod_swap B' (Set.Ioo 0 (L i)) (fun q ↦ g (eLp (eS q.swap))),
      setIntegral_prod (fun q : (Fin n → ℝ) × ℝ ↦ g (eLp (eS q.swap))) hgProd_int.swap]
    have hae_p : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂volume.prod volume,
        DifferentiableAt ℝ V (eLp (eS p)) :=
      heS_mp.quasiMeasurePreserving.ae (heLp_mp.quasiMeasurePreserving.ae hLip.ae_differentiableAt)
    have hae_z : ∀ᵐ z : Fin n → ℝ ∂volume, ∀ᵐ s : ℝ ∂volume,
        DifferentiableAt ℝ V (eLp (i.insertNth s z)) := by
      have hae_sw : ∀ᵐ q : (Fin n → ℝ) × ℝ ∂volume.prod volume,
          DifferentiableAt ℝ V (eLp (eS q.swap)) :=
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_p
      exact Measure.ae_ae_of_ae_prod hae_sw
    have hzero : ∀ᵐ z : Fin n → ℝ ∂volume.restrict B',
        (∫ s in Set.Ioo 0 (L i), g (eLp (i.insertNth s z))) = 0 := by
      filter_upwards [ae_restrict_of_ae hae_z] with z hz
      let fz : ℝ → ℝ := fun s ↦ V (eLp (i.insertNth s z)) i
      have hcurve : ∀ s t : ℝ,
          eLp (i.insertNth t z) =
            eLp (i.insertNth s z) + (t - s) • EuclideanSpace.single i 1 := fun s t ↦ by
        ext j
        change @Fin.insertNth n (fun _ ↦ ℝ) i t z j =
          @Fin.insertNth n (fun _ ↦ ℝ) i s z j +
            ((t - s) • EuclideanSpace.single i (1 : ℝ)) j
        refine Fin.succAboveCases i ?_ ?_ j
        · simp
        · intro k
          simp
      have hderiv_ae : ∀ᵐ s : ℝ ∂volume.restrict (Set.Ioo 0 (L i)),
          g (eLp (i.insertNth s z)) = deriv fz s := by
        filter_upwards [ae_restrict_of_ae hz] with s hs
        have hlin : HasDerivAt (fun t : ℝ ↦ eLp (i.insertNth s z) +
            (t - s) • EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i 1) s := by
          simpa using (((hasDerivAt_id s).sub_const s).smul_const
            (EuclideanSpace.single i (1 : ℝ))).const_add (eLp (i.insertNth s z))
        have hcomp : HasDerivAt (fun t : ℝ ↦ V (eLp (i.insertNth t z)))
            (fderiv ℝ V (eLp (i.insertNth s z)) (EuclideanSpace.single i 1)) s := by
          have hfun : (fun t : ℝ ↦ V (eLp (i.insertNth t z))) =
              fun t : ℝ ↦ V (eLp (i.insertNth s z) + (t - s) • EuclideanSpace.single i 1) :=
            funext fun t ↦ congr_arg V (hcurve s t)
          rw [hfun]
          have hV_at : HasFDerivAt V (fderiv ℝ V (eLp (i.insertNth s z)))
              (eLp (i.insertNth s z) + (s - s) • EuclideanSpace.single i 1) := by
            simpa using hs.hasFDerivAt
          exact hV_at.comp_hasDerivAt s hlin
        exact ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 _ i).comp_hasDerivAt s hcomp).deriv.symm
      have hfz_lip : LipschitzWith K fz := LipschitzWith.of_dist_le_mul fun s t ↦ by
        calc
          dist (fz s) (fz t)
              ≤ dist (V (eLp (i.insertNth s z))) (V (eLp (i.insertNth t z))) := by
            simp only [dist_eq_norm, fz, ← PiLp.sub_apply]; exact PiLp.norm_apply_le _ i
          _ ≤ K * dist (eLp (i.insertNth s z)) (eLp (i.insertNth t z)) := hLip.dist_le_mul _ _
          _ = K * dist s t := by
            rw [hcurve t s, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single,
              norm_one, mul_one, ← dist_eq_norm]
      rw [integral_congr_ae hderiv_ae, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (hL i).le,
        hfz_lip.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub,
        show fz (L i) = fz 0 by simp only [fz, hcurve 0 (L i), sub_zero, hPer i], sub_self]
    exact (integral_congr_ae hzero).trans (by simp)

/-- **Periodic integration by parts for Lipschitz vector fields**: for `ψ` of class `C¹` and
`L`-periodic and `V` globally Lipschitz and `L`-periodic (`∀ i, 0 < L i`),
`∫ x in periodicBox L, ψ x * eucDiv V x = -∫ x in periodicBox L, ⟪∇ ψ x, V x⟫`. -/
theorem integral_mul_eucDiv_periodicBox {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hPerψ : IsBoxPeriodic L ψ)
    {K : NNReal} {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hLipV : LipschitzWith K V) (hPerV : IsBoxPeriodic L V) :
    (∫ x in periodicBox L, ψ x * eucDiv V x) = -∫ x in periodicBox L, ⟪∇ ψ x, V x⟫ := by
  obtain ⟨Kψ, hLipψ⟩ := exists_lipschitzWith_of_contDiff_one_isBoxPeriodic hL hψ hPerψ
  obtain ⟨Mψ, hMψ⟩ := exists_norm_bound_of_continuous_isBoxPeriodic hL hψ.continuous hPerψ
  obtain ⟨MV, hMV⟩ := exists_norm_bound_of_continuous_isBoxPeriodic hL hLipV.continuous hPerV
  let W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ ψ x • V x
  have hPerW : IsBoxPeriodic L W := fun i x ↦ by simp [W, hPerψ i x, hPerV i x]
  have hLipW : LipschitzWith (Kψ * MV + Mψ * K) W := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm]
    calc
      ‖W x - W y‖ ≤ ‖(ψ x - ψ y) • V x‖ + ‖ψ y • (V x - V y)‖ := by
        dsimp [W]
        rw [show ψ x • V x - ψ y • V y = (ψ x - ψ y) • V x + ψ y • (V x - V y) by
          rw [sub_smul, smul_sub]; abel]
        exact norm_add_le _ _
      _ = ‖ψ x - ψ y‖ * ‖V x‖ + ‖ψ y‖ * ‖V x - V y‖ := by rw [norm_smul, norm_smul]
      _ ≤ (Kψ * dist x y) * MV + Mψ * (K * dist x y) := by
        gcongr
        · rw [← dist_eq_norm]; exact hLipψ.dist_le_mul x y
        · exact hMV x
        · exact hMψ y
        · rw [← dist_eq_norm]; exact hLipV.dist_le_mul x y
      _ = ↑(Kψ * MV + Mψ * K) * dist x y := by push_cast; ring
  have hdiv0 := integral_eucDiv_periodicBox_eq_zero hL hLipW hPerW
  have hae : ∀ᵐ x ∂volume.restrict (periodicBox L),
      eucDiv W x = ψ x * eucDiv V x + ⟪∇ ψ x, V x⟫ := by
    filter_upwards [ae_restrict_of_ae hLipV.ae_differentiableAt] with x hx
    exact eucDiv_smul (hψ.differentiable one_ne_zero x) hx
  rw [integral_congr_ae hae] at hdiv0
  have hint1 : IntegrableOn (fun x ↦ ψ x * eucDiv V x) (periodicBox L) :=
    (integrableOn_eucDiv_of_lipschitz (measurableSet_periodicBox L) (volume_periodicBox_lt_top L)
      hLipV).bdd_mul hψ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hMψ)
  have hint2 : IntegrableOn (fun x ↦ ⟪∇ ψ x, V x⟫) (periodicBox L) := by
    have hcont : Continuous fun x ↦ ⟪∇ ψ x, V x⟫ :=
      (hψ.continuous_gradient one_ne_zero).inner hLipV.continuous
    obtain ⟨M_in, hM_in⟩ := exists_norm_bound_of_continuous_isBoxPeriodic hL hcont fun i x ↦ by
      simp [isBoxPeriodic_gradient hPerψ i x, hPerV i x]
    exact (integrableOn_const (C := (M_in : ℝ)) (volume_periodicBox_lt_top L).ne).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall hM_in)
  rw [integral_add hint1 hint2] at hdiv0
  linarith

/-- **Periodic Green's first identity**: for `ψ` of class `C¹` and `L`-periodic and `φ` of class
`C²` and `L`-periodic (`∀ i, 0 < L i`),
`∫ x in periodicBox L, ψ x * Δ φ x = -∫ x in periodicBox L, ⟪∇ ψ x, ∇ φ x⟫`. -/
theorem integral_mul_laplacian_periodicBox {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {ψ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hPerψ : IsBoxPeriodic L ψ)
    (hφ : ContDiff ℝ 2 φ) (hPerφ : IsBoxPeriodic L φ) :
    (∫ x in periodicBox L, ψ x * Δ φ x) = -∫ x in periodicBox L, ⟪∇ ψ x, ∇ φ x⟫ := by
  have hgrad_c1 : ContDiff ℝ 1 (∇ φ) := hφ.gradient_right (m := 1) le_rfl
  have hPer_grad : IsBoxPeriodic L (∇ φ) := isBoxPeriodic_gradient hPerφ
  obtain ⟨Kφ, hLip_grad⟩ :=
    exists_lipschitzWith_of_contDiff_one_isBoxPeriodic hL hgrad_c1 hPer_grad
  simp_rw [← fun x ↦ eucDiv_gradient_eq_laplacian (hφ.contDiffAt (x := x))]
  exact integral_mul_eucDiv_periodicBox hL hψ hPerψ hLip_grad hPer_grad

/-! ### `L²(Ω)` norms and shifted free-energy functional -/

/-- Squared `L²(Ω)` norm `‖w‖₀² = ∫_{Ω} w(x)² dx`. -/
noncomputable def l2NormSq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, (w x) ^ 2

/-- `L²(Ω)` norm `‖w‖₀ = √(∫_{Ω} w(x)² dx)`. -/
noncomputable def l2Norm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt (l2NormSq Ω w)

/-- Squared `L²(Ω)` gradient seminorm `‖∇φ‖₀² = ∫_{Ω} ‖∇φ(x)‖² dx`. -/
noncomputable def gradL2NormSq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, ‖∇ φ x‖ ^ 2

/-- `L²(Ω)` gradient seminorm `‖∇φ‖₀ = √(∫_{Ω} ‖∇φ(x)‖² dx)`. -/
noncomputable def gradL2Norm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt (gradL2NormSq Ω φ)

/-- The shifted phase-field dendritic crystal growth free energy
`E(φ, u) = ∫_{Ω} ((1 / 2) ‖m(∇φ) ∇φ‖² + (λ / (2 ε K)) u² + F(φ)) dx + 1`. -/
noncomputable def freeEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (ε lam K : ℝ)
    (φ u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, (surfaceDensity m (∇ φ x) + lam / (2 * ε * K) * (u x) ^ 2 + doubleWell ε (φ x))) + 1

theorem l2NormSq_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : l2NormSq Ω w = ∫ x in Ω, (w x) ^ 2 := by rfl

theorem l2Norm_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : l2Norm Ω w = Real.sqrt (l2NormSq Ω w) := by rfl

theorem gradL2NormSq_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : gradL2NormSq Ω φ = ∫ x in Ω, ‖∇ φ x‖ ^ 2 := by rfl

theorem gradL2Norm_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : gradL2Norm Ω φ = Real.sqrt (gradL2NormSq Ω φ) := by rfl

theorem freeEnergy_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (ε lam K : ℝ)
    (φ u : EuclideanSpace ℝ (Fin d) → ℝ) :
    freeEnergy Ω m ε lam K φ u =
      (∫ x in Ω,
        (surfaceDensity m (∇ φ x) + lam / (2 * ε * K) * (u x) ^ 2 + doubleWell ε (φ x))) + 1 := by
  rfl

/-- `l2NormSq Ω w` is nonnegative for all `Ω` and `w`. -/
theorem l2NormSq_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ l2NormSq Ω w :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- `l2Norm Ω w` is nonnegative for all `Ω` and `w`. -/
theorem l2Norm_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ l2Norm Ω w :=
  Real.sqrt_nonneg _

/-- `gradL2NormSq Ω φ` is nonnegative for all `Ω` and `φ`. -/
theorem gradL2NormSq_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ gradL2NormSq Ω φ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- `gradL2Norm Ω φ` is nonnegative for all `Ω` and `φ`. -/
theorem gradL2Norm_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ gradL2Norm Ω φ :=
  Real.sqrt_nonneg _

/-- Scaling law `l2NormSq Ω (c • w) = c² l2NormSq Ω w`. -/
theorem l2NormSq_const_smul {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2NormSq Ω (fun x ↦ c * w x) = c ^ 2 * l2NormSq Ω w := by
  simp_rw [l2NormSq, mul_pow, integral_const_mul]

/-- Homogeneity `l2Norm Ω (c • w) = |c| * l2Norm Ω w`. -/
theorem l2Norm_const_smul {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2Norm Ω (fun x ↦ c * w x) = |c| * l2Norm Ω w := by
  rw [l2Norm, l2NormSq_const_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← l2Norm]

/-- Scaling law `gradL2NormSq Ω (c • φ) = c² gradL2NormSq Ω φ`. -/
theorem gradL2NormSq_const_smul {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    gradL2NormSq Ω (fun x ↦ c * φ x) = c ^ 2 * gradL2NormSq Ω φ := by
  have hgrad : ∀ x, ‖∇ (fun y ↦ c * φ y) x‖ ^ 2 = c ^ 2 * ‖∇ φ x‖ ^ 2 := fun x ↦ by
    change ‖∇ (c • φ) x‖ ^ 2 = c ^ 2 * ‖∇ φ x‖ ^ 2
    rw [TauCeti.gradient_const_smul, conj_trivial, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [gradL2NormSq, hgrad, integral_const_mul]

/-- Homogeneity `gradL2Norm Ω (c • φ) = |c| * gradL2Norm Ω φ`. -/
theorem gradL2Norm_const_smul {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    gradL2Norm Ω (fun x ↦ c * φ x) = |c| * gradL2Norm Ω φ := by
  rw [gradL2Norm, gradL2NormSq_const_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← gradL2Norm]

/-- The shifted free energy `freeEnergy Ω m ε lam K φ u` is always bounded below by `1` whenever
`0 ≤ lam`, `0 ≤ ε`, and `0 ≤ K` (Remark 2.1 of `arXiv:2310.10506v11`). -/
theorem one_le_freeEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) {ε lam K : ℝ} (hlam : 0 ≤ lam) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (φ u : EuclideanSpace ℝ (Fin d) → ℝ) :
    1 ≤ freeEnergy Ω m ε lam K φ u := by
  rw [freeEnergy]
  have hint_nonneg : 0 ≤ ∫ x in Ω,
      (surfaceDensity m (∇ φ x) + lam / (2 * ε * K) * (u x) ^ 2 + doubleWell ε (φ x)) :=
    integral_nonneg fun x ↦ by
      dsimp
      have h1 := surfaceDensity_nonneg m (∇ φ x)
      have h2 : 0 ≤ lam / (2 * ε * K) * (u x) ^ 2 := by positivity
      have h3 := doubleWell_nonneg ε (φ x)
      linarith
  linarith

/-- Under `0 ≤ lam`, `0 ≤ ε`, and `0 ≤ K`, the shifted free energy is strictly positive. -/
theorem freeEnergy_pos {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) {ε lam K : ℝ} (hlam : 0 ≤ lam) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (φ u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 < freeEnergy Ω m ε lam K φ u :=
  lt_of_lt_of_le zero_lt_one (one_le_freeEnergy Ω m hlam hε hK φ u)

/-- Dropping the nonnegative double-well integral yields the surface-plus-thermal lower bound
`∫_{Ω} (surfaceDensity m (∇φ) + (λ / (2 ε K)) u²) dx + 1 ≤ freeEnergy Ω m ε lam K φ u`. -/
theorem surface_thermal_add_one_le_freeEnergy {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {ε lam K : ℝ}
    {φ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hst : IntegrableOn (fun x ↦ surfaceDensity m (∇ φ x) + lam / (2 * ε * K) * (u x) ^ 2) Ω)
    (hdw : IntegrableOn (fun x ↦ doubleWell ε (φ x)) Ω) :
    (∫ x in Ω, (surfaceDensity m (∇ φ x) + lam / (2 * ε * K) * (u x) ^ 2)) + 1 ≤
      freeEnergy Ω m ε lam K φ u := by
  rw [freeEnergy, integral_add hst hdw]
  have hdw_nonneg : 0 ≤ ∫ x in Ω, doubleWell ε (φ x) :=
    integral_nonneg fun x ↦ doubleWell_nonneg ε (φ x)
  linarith

/-! ### Variational derivative `δE / δφ`, governing PDEs, and continuous energy dissipation -/

/-- The `L²` variational derivative `δE / δφ (x) = -∇ · (anisotropicFlux m H (∇φ)) + f(φ)` of
`freeEnergy` with respect to `φ`. -/
noncomputable def varDerivE {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -eucDiv (fun y ↦ anisotropicFlux m H (∇ φ y)) x + doubleWellDeriv ε (φ x)

theorem varDerivE_def {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    varDerivE m H ε φ x =
      -eucDiv (fun y ↦ anisotropicFlux m H (∇ φ y)) x + doubleWellDeriv ε (φ x) := by rfl

/-- In the isotropic case `σ = 0`, `varDerivE` reduces to the standard Allen–Cahn operator
`-Δ φ x + doubleWellDeriv ε (φ x)` for any `φ` of class `C²` at `x`. -/
theorem varDerivE_fourfold_zero_sigma {d : ℕ} (ε : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) :
    varDerivE (anisotropyFourfold 0) (anisotropyFourfoldGrad 0) ε φ x =
      -Δ φ x + doubleWellDeriv ε (φ x) := by
  have hflux : (fun y ↦ anisotropicFlux (anisotropyFourfold 0) (anisotropyFourfoldGrad 0) (∇ φ y)) =
      ∇ φ := by ext y i; simp [anisotropicFlux_def]
  rw [varDerivE, hflux, eucDiv_gradient_eq_laplacian hφ]

/-- In dimension `2`, for any field `φ` of class `C²` at `x` whose gradient has vanishing second
component everywhere (`∀ y, (∇ φ y) 1 = 0`), `varDerivE` reduces to
`-(1 + σ)² Δ φ x + doubleWellDeriv ε (φ x)`. -/
theorem varDerivE_fourfold_two_of_grad_snd_zero (σ ε : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 2 φ x) (hg1 : ∀ y, (∇ φ y) 1 = 0) :
    varDerivE (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) ε φ x =
      -(1 + σ) ^ 2 * Δ φ x + doubleWellDeriv ε (φ x) := by
  have hflux : (fun y ↦ anisotropicFlux (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) (∇ φ y)) =
      fun y ↦ (1 + σ) ^ 2 • ∇ φ y :=
    funext fun y ↦ anisotropicFlux_fourfold_two_of_snd_zero σ (hg1 y)
  rw [varDerivE, hflux, eucDiv_const_smul, eucDiv_gradient_eq_laplacian hφ]; ring

/-- Specialization of `varDerivE_fourfold_two_of_grad_snd_zero` to a one-dimensional profile
`φ y = ψ (y 0)` with `ContDiff ℝ 2 ψ`. -/
theorem varDerivE_fourfold_two_of_fst_profile (σ ε : ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    varDerivE (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) ε (fun y ↦ ψ (y 0)) x =
      -(1 + σ) ^ 2 * Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ψ (y 0)) x +
        doubleWellDeriv ε (ψ (x 0)) := by
  have hφ : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ψ (y 0)) :=
    hψ.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff
  refine varDerivE_fourfold_two_of_grad_snd_zero σ ε hφ.contDiffAt fun y ↦ ?_
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ψ (z 0))
      (deriv ψ (y 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) y :=
    ((hψ.differentiable (by norm_num) (y 0)).hasDerivAt).comp_hasFDerivAt y
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 0)
  rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left, hd.fderiv,
    EuclideanSpace.basisFun_apply]
  simp

private lemma integrableOn_of_continuous_on_bounded {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω) (hsΩ : MeasurableSet Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IntegrableOn f Ω :=
  hf.continuousOn.integrableOn_of_subset_isCompact hΩ.isCompact_closure hsΩ subset_closure
    hΩ.measure_lt_top.ne

/-- **General bounded-domain energy dissipation identity**: on any bounded measurable domain `Ω`,
if `(φ, φ_t, u, u_t)` satisfy the phase-field and heat equations a.e. on `Ω` and the natural
zero-boundary-flux integration-by-parts relations hold on `Ω`, then the rate of change of free
energy equals `-‖√τ φ_t‖₀² - (λ D / (ε K)) ‖∇u‖₀²`. -/
theorem dissipation_integral_eq_of_zero_boundary_flux {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω) (hsΩ : MeasurableSet Ω)
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {KJ : NNReal} (hLipJ : LipschitzWith KJ (anisotropicFlux m H))
    {τ ε lam K D : ℝ} (hτ : 0 ≤ τ) (hε : ε ≠ 0) (hK : K ≠ 0)
    {φ φ_t u u_t : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφt : ContDiff ℝ 1 φ_t) (hu : ContDiff ℝ 2 u) (hut : Continuous u_t)
    (hibp_flux : (∫ x in Ω, ⟪∇ φ_t x, anisotropicFlux m H (∇ φ x)⟫) =
      -∫ x in Ω, φ_t x * eucDiv (fun y ↦ anisotropicFlux m H (∇ φ y)) x)
    (hibp_lap : (∫ x in Ω, u x * Δ u x) = -gradL2NormSq Ω u)
    (hpde_phi : ∀ᵐ x ∂volume.restrict Ω,
      τ * φ_t x = -varDerivE m H ε φ x - 4 * lam * ε * doubleWell ε (φ x) * u x)
    (hpde_u : ∀ᵐ x ∂volume.restrict Ω,
      u_t x = D * Δ u x + 4 * ε ^ 2 * K * doubleWell ε (φ x) * φ_t x) :
    (∫ x in Ω, (⟪∇ φ_t x, anisotropicFlux m H (∇ φ x)⟫ + doubleWellDeriv ε (φ x) * φ_t x +
        lam / (ε * K) * u x * u_t x)) =
      -l2NormSq Ω (fun x ↦ Real.sqrt τ * φ_t x) - lam * D / (ε * K) * gradL2NormSq Ω u := by
  have hgrad_c1 : ContDiff ℝ 1 (∇ φ) := hφ.gradient_right (m := 1) le_rfl
  obtain ⟨R, hR_sub⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hΩ
  let Uball := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (|R| + 1)
  have hU_nhds : ∀ x ∈ Ω, Uball ∈ 𝓝 x := fun x hx ↦ by
    refine Metric.closedBall_mem_nhds_of_mem ?_
    rw [Metric.mem_ball, dist_zero_right]
    linarith [show ‖x‖ ≤ R by simpa using hR_sub hx, le_abs_self R]
  obtain ⟨Lgrad, hLip_grad⟩ := hgrad_c1.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 _) (isCompact_closedBall 0 _)
  have hdiv_int : IntegrableOn (eucDiv fun y ↦ anisotropicFlux m H (∇ φ y)) Ω :=
    integrableOn_eucDiv_on_lipschitz hsΩ hΩ.measure_lt_top hU_nhds
      (hLipJ.comp_lipschitzOnWith hLip_grad)
  obtain ⟨Mφt, hMφt⟩ :=
    hΩ.isCompact_closure.exists_bound_of_continuousOn hφt.continuous.continuousOn
  have hint_div : IntegrableOn (fun x ↦ φ_t x * eucDiv (fun y ↦ anisotropicFlux m H (∇ φ y)) x) Ω :=
    hdiv_int.bdd_mul hφt.continuous.aestronglyMeasurable
      ((ae_restrict_mem hsΩ).mono fun x hx ↦ hMφt x (subset_closure hx))
  have hint_j : IntegrableOn (fun x ↦ ⟪∇ φ_t x, anisotropicFlux m H (∇ φ x)⟫) Ω :=
    integrableOn_of_continuous_on_bounded hΩ hsΩ
      ((hφt.continuous_gradient one_ne_zero).inner (hLipJ.continuous.comp hgrad_c1.continuous))
  have hcont_dwDeriv : Continuous (doubleWellDeriv ε) :=
    show Continuous fun x ↦ doubleWellDeriv ε x by simp_rw [doubleWellDeriv_def]; fun_prop
  have hcont_dw : Continuous (doubleWell ε) :=
    show Continuous fun x ↦ doubleWell ε x by simp_rw [doubleWell_def]; fun_prop
  have hint_dw : IntegrableOn (fun x ↦ doubleWellDeriv ε (φ x) * φ_t x) Ω :=
    integrableOn_of_continuous_on_bounded hΩ hsΩ
      ((hcont_dwDeriv.comp hφ.continuous).mul hφt.continuous)
  have hint_ut : IntegrableOn (fun x ↦ lam / (ε * K) * u x * u_t x) Ω :=
    integrableOn_of_continuous_on_bounded hΩ hsΩ
      ((continuous_const.mul hu.continuous).mul hut)
  have hint_phi_sq : IntegrableOn (fun x ↦ -τ * (φ_t x) ^ 2) Ω :=
    integrableOn_of_continuous_on_bounded hΩ hsΩ (continuous_const.mul (hφt.continuous.pow 2))
  have hint_ulap : IntegrableOn (fun x ↦ lam * D / (ε * K) * (u x * Δ u x)) Ω :=
    integrableOn_of_continuous_on_bounded hΩ hsΩ
      (continuous_const.mul (hu.continuous.mul hu.continuous_laplacian))
  have hint_coup : IntegrableOn (fun x ↦ 4 * lam * ε * doubleWell ε (φ x) * u x * φ_t x) Ω :=
    integrableOn_of_continuous_on_bounded hΩ hsΩ
      (((continuous_const.mul (hcont_dw.comp hφ.continuous)).mul hu.continuous).mul hφt.continuous)
  have hint_jdw : IntegrableOn
      (fun x ↦ ⟪∇ φ_t x, anisotropicFlux m H (∇ φ x)⟫ + doubleWellDeriv ε (φ x) * φ_t x) Ω :=
    hint_j.add hint_dw
  have hint_neg_div : IntegrableOn
      (fun x ↦ -(φ_t x * eucDiv (fun y ↦ anisotropicFlux m H (∇ φ y)) x)) Ω := hint_div.neg
  rw [integral_add hint_jdw hint_ut, integral_add hint_j hint_dw, hibp_flux,
    ← integral_neg, ← integral_add hint_neg_div hint_dw]
  have hphi_sub : (∫ x in Ω, (-(φ_t x * eucDiv (fun y ↦ anisotropicFlux m H (∇ φ y)) x) +
        doubleWellDeriv ε (φ x) * φ_t x)) =
      ∫ x in Ω, (-τ * (φ_t x) ^ 2 - 4 * lam * ε * doubleWell ε (φ x) * u x * φ_t x) := by
    refine integral_congr_ae (hpde_phi.mono fun x hx ↦ ?_)
    dsimp only
    have hve : varDerivE m H ε φ x =
        -τ * φ_t x - 4 * lam * ε * doubleWell ε (φ x) * u x := by linarith
    calc
      -(φ_t x * eucDiv (fun y ↦ anisotropicFlux m H (∇ φ y)) x) +
          doubleWellDeriv ε (φ x) * φ_t x
          = φ_t x * varDerivE m H ε φ x := by rw [varDerivE_def]; ring
      _ = -τ * (φ_t x) ^ 2 - 4 * lam * ε * doubleWell ε (φ x) * u x * φ_t x := by
          rw [hve]; ring
  have hu_sub : (∫ x in Ω, lam / (ε * K) * u x * u_t x) =
      ∫ x in Ω, (lam * D / (ε * K) * (u x * Δ u x) +
        4 * lam * ε * doubleWell ε (φ x) * u x * φ_t x) :=
    integral_congr_ae (hpde_u.mono fun x hx ↦ by dsimp only; rw [hx]; field_simp [hε, hK])
  rw [hphi_sub, hu_sub, integral_sub hint_phi_sq hint_coup, integral_add hint_ulap hint_coup]
  have htau_sq : (∫ x in Ω, -τ * (φ_t x) ^ 2) = -l2NormSq Ω (fun x ↦ Real.sqrt τ * φ_t x) := by
    have hsq : ∀ x, -τ * (φ_t x) ^ 2 = -(Real.sqrt τ * φ_t x) ^ 2 := fun x ↦ by
      rw [mul_pow, Real.sq_sqrt hτ]; ring
    simp_rw [hsq, integral_neg, l2NormSq]
  have hlap_term : (∫ x in Ω, lam * D / (ε * K) * (u x * Δ u x)) =
      -(lam * D / (ε * K) * gradL2NormSq Ω u) := by rw [integral_const_mul, hibp_lap]; ring
  linarith

private lemma hasDerivAt_uncurry_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g)) (s : ℝ) (x : E) :
    HasDerivAt (fun τ' ↦ g τ' x) (fderiv ℝ (Function.uncurry g) (s, x) (1, 0)) s := by
  have hpair : HasDerivAt (fun τ' : ℝ ↦ (τ', x)) (1, 0) s := by
    simpa using ((hasFDerivAt_id s).prodMk (hasFDerivAt_const x s)).hasDerivAt
  exact (hg.differentiable one_ne_zero (s, x)).hasFDerivAt.comp_hasDerivAt s hpair

private lemma contDiff_deriv_time {d : ℕ} {m : WithTop ℕ∞}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ (m + 1) (Function.uncurry g))
    (t : ℝ) :
    ContDiff ℝ m (fun x ↦ deriv (fun s ↦ g s x) t) := by
  have hg1 : ContDiff ℝ 1 (Function.uncurry g) :=
    hg.of_le (le_add_of_nonneg_left bot_le)
  rw [show (fun x ↦ deriv (fun s ↦ g s x) t) =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (1, (0 : EuclideanSpace ℝ (Fin d))))
        (fderiv ℝ (Function.uncurry g) (t, x)) from
    funext fun x ↦ (hasDerivAt_uncurry_time hg1 t x).deriv]
  exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp
    ((hg.fderiv_right le_rfl).comp (contDiff_const.prodMk contDiff_id))

private lemma spatial_gradient_eq_uncurry {d : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (φ s) x = (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
      fderiv ℝ (Function.uncurry φ) (s, x) (0, EuclideanSpace.single i 1) := by
  ext i
  have hcomp : HasFDerivAt (φ s)
      ((fderiv ℝ (Function.uncurry φ) (s, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    (hφ.differentiable one_ne_zero (s, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
  rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left, hcomp.fderiv,
    EuclideanSpace.basisFun_apply]
  rfl

private lemma hasDerivAt_spatial_gradient {d : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun τ' ↦ ∇ (φ τ') x)
      (∇ (fun y ↦ deriv (fun τ' ↦ φ τ' y) s) x) s := by
  let Φ := Function.uncurry φ
  have hΦ1 : ContDiff ℝ 1 Φ := hφ.of_le (by norm_num)
  have hdf : ContDiff ℝ 1 (fderiv ℝ Φ) := hφ.fderiv_right (m := 1) le_rfl
  let φ_s : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ deriv (fun τ' ↦ φ τ' y) s
  have hcoord_deriv : ∀ i : Fin d,
      HasDerivAt (fun τ' ↦ (∇ (φ τ') x) i) ((∇ φ_s x) i) s := fun i ↦ by
    let ev_i : (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single i 1)
    rw [show (fun τ' ↦ (∇ (φ τ') x) i) = fun τ' ↦ ev_i (fderiv ℝ Φ (τ', x)) from
      funext fun τ' ↦ by rw [spatial_gradient_eq_uncurry hΦ1]; rfl]
    let ψ_i : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun τ' y ↦ ev_i (fderiv ℝ Φ (τ', y))
    have hψ_eq : Function.uncurry ψ_i = ev_i ∘ fderiv ℝ Φ := rfl
    have hψ_i : ContDiff ℝ 1 (Function.uncurry ψ_i) := hψ_eq ▸ ev_i.contDiff.comp hdf
    have h_fderiv_ψ : fderiv ℝ (Function.uncurry ψ_i) (s, x) (1, 0) =
        fderiv ℝ (fderiv ℝ Φ) (s, x) (1, 0) (0, EuclideanSpace.single i 1) := by
      have hd_ψ : HasFDerivAt (Function.uncurry ψ_i)
          (ev_i.comp (fderiv ℝ (fderiv ℝ Φ) (s, x))) (s, x) :=
        hψ_eq ▸ ev_i.hasFDerivAt.comp (s, x)
          (hdf.differentiable one_ne_zero (s, x)).hasFDerivAt
      rw [hd_ψ.fderiv]; rfl
    have h2 : HasDerivAt (fun τ' ↦ ev_i (fderiv ℝ Φ (τ', x)))
        (fderiv ℝ (fderiv ℝ Φ) (s, x) (1, 0) (0, EuclideanSpace.single i 1)) s :=
      h_fderiv_ψ ▸ hasDerivAt_uncurry_time hψ_i s x
    have hd_φs : HasFDerivAt φ_s
        ((ContinuousLinearMap.apply ℝ ℝ (1, (0 : EuclideanSpace ℝ (Fin d)))).comp
          ((fderiv ℝ (fderiv ℝ Φ) (s, x)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))) x := by
      rw [show φ_s = fun y ↦ fderiv ℝ Φ (s, y) (1, 0) from
        funext fun y ↦ (hasDerivAt_uncurry_time hΦ1 s y).deriv]
      exact (ContinuousLinearMap.apply ℝ ℝ _).hasFDerivAt.comp x
        ((hdf.differentiable one_ne_zero (s, x)).hasFDerivAt.comp x
          ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)))
    have hsymm : fderiv ℝ (fderiv ℝ Φ) (s, x) (1, 0) (0, EuclideanSpace.single i 1) =
        (∇ φ_s x) i := by
      rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left, hd_φs.fderiv,
        EuclideanSpace.basisFun_apply]
      exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, EuclideanSpace.single i 1)
    rwa [hsymm] at h2
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  exact (hcoord_deriv i).hasFDerivAt.congr_fderiv (by ext; simp [φ_s])

/-- **Unconditional periodic energy dissipation theorem for fourfold anisotropy**: for any
`C³` space-time fields `(φ, u)` that are spatially `2π`-periodic and satisfy the fourfold
anisotropic phase-field and heat equations on `periodicCube d` at time `t` (`0 ≤ τ`, `0 < ε`,
`0 < K`), `freeEnergy` is differentiable at `t` with exact derivative
`-‖√τ φ_t‖₀² - (λ D / (ε K)) ‖∇u‖₀²` (requiring **no** non-vanishing hypothesis on `∇φ`). -/
theorem hasDerivAt_freeEnergy_periodicCube_fourfold {d : ℕ} (σ : ℝ)
    {τ ε lam K D : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε) (hK : 0 < K)
    {φ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 3 (Function.uncurry φ)) (hu : ContDiff ℝ 3 (Function.uncurry u))
    (t : ℝ) (hPerφ : ∀ s, IsTwoPiPeriodic (φ s)) (hPeru : IsTwoPiPeriodic (u t))
    (hpde_phi : ∀ᵐ x ∂volume.restrict (periodicCube d),
      τ * deriv (fun s ↦ φ s x) t =
        -varDerivE (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) ε (φ t) x -
          4 * lam * ε * doubleWell ε (φ t x) * u t x)
    (hpde_u : ∀ x ∈ periodicCube d,
      deriv (fun s ↦ u s x) t =
        D * Δ (u t) x + 4 * ε ^ 2 * K * doubleWell ε (φ t x) * deriv (fun s ↦ φ s x) t) :
    HasDerivAt
      (fun s ↦ freeEnergy (periodicCube d) (anisotropyFourfold σ) ε lam K (φ s) (u s))
      (-l2NormSq (periodicCube d) (fun x ↦ Real.sqrt τ * deriv (fun s ↦ φ s x) t) -
        lam * D / (ε * K) * gradL2NormSq (periodicCube d) (u t)) t := by
  let Ω := periodicCube d
  let J := anisotropicFlux (d := d) (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)
  obtain ⟨KJ, hLipJ⟩ := exists_lipschitzWith_anisotropicFlux_fourfold d σ
  have hΦ2 : ContDiff ℝ 2 (Function.uncurry φ) := hφ.of_le (by norm_num)
  have hΦ1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.of_le (by norm_num)
  have hU1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by norm_num)
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦
    surfaceDensity (anisotropyFourfold σ) (∇ (φ s) x) +
      lam / (2 * ε * K) * (u s x) ^ 2 + doubleWell ε (φ s x)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦
    ⟪∇ (fun y ↦ deriv (fun τ' ↦ φ τ' y) s) x, J (∇ (φ s) x)⟫ +
      doubleWellDeriv ε (φ s x) * deriv (fun τ' ↦ φ τ' x) s +
      lam / (ε * K) * u s x * deriv (fun τ' ↦ u τ' x) s
  have hcont_sd : Continuous (surfaceDensity (d := d) (anisotropyFourfold σ)) :=
    continuous_iff_continuousAt.mpr fun g ↦ (hasGradientAt_surfaceDensity_fourfold σ g).continuousAt
  have hcont_gradφ : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∇ (φ p.1) p.2 := by
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∇ (φ p.1) p.2) =
        fun p ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
          fderiv ℝ (Function.uncurry φ) p (0, EuclideanSpace.single i 1) from
      funext fun p ↦ spatial_gradient_eq_uncurry hΦ1 p.1 p.2]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hΦ2.continuous_fderiv (by norm_num))
  have hcont_gradφt : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∇ (fun y ↦ deriv (fun τ' ↦ φ τ' y) p.1) p.2 := by
    let ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ deriv (fun τ' ↦ φ τ' y) s
    have hψ2 : ContDiff ℝ 2 (Function.uncurry ψ) := by
      rw [show Function.uncurry ψ = fun p ↦
          (ContinuousLinearMap.apply ℝ ℝ (1, (0 : EuclideanSpace ℝ (Fin d))))
            (fderiv ℝ (Function.uncurry φ) p) from
        funext fun p ↦ (hasDerivAt_uncurry_time hΦ1 p.1 p.2).deriv]
      exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp
        (hφ.fderiv_right (m := 2) (by norm_num))
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∇ (ψ p.1) p.2) =
        fun p ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
          fderiv ℝ (Function.uncurry ψ) p (0, EuclideanSpace.single i 1) from
      funext fun p ↦ spatial_gradient_eq_uncurry (hψ2.of_le (by norm_num)) p.1 p.2]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hψ2.continuous_fderiv (by norm_num))
  have hcont_φt : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun τ' ↦ φ τ' p.2) p.1 := by
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun τ' ↦ φ τ' p.2) p.1) =
        fun p ↦ fderiv ℝ (Function.uncurry φ) p (1, 0) from
      funext fun p ↦ (hasDerivAt_uncurry_time hΦ1 p.1 p.2).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hΦ1.continuous_fderiv one_ne_zero)
  have hcont_ut : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun τ' ↦ u τ' p.2) p.1 := by
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun τ' ↦ u τ' p.2) p.1) =
        fun p ↦ fderiv ℝ (Function.uncurry u) p (1, 0) from
      funext fun p ↦ (hasDerivAt_uncurry_time hU1 p.1 p.2).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hU1.continuous_fderiv one_ne_zero)
  have hcont_dw : Continuous (doubleWell ε) :=
    show Continuous fun x ↦ doubleWell ε x by simp_rw [doubleWell_def]; fun_prop
  have hcont_dwDeriv : Continuous (doubleWellDeriv ε) :=
    show Continuous fun x ↦ doubleWellDeriv ε x by simp_rw [doubleWellDeriv_def]; fun_prop
  have hcont_F : ∀ s, Continuous (F s) := fun s ↦ by
    have hs_map : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (s, x) :=
      continuous_const.prodMk continuous_id
    exact ((hcont_sd.comp (hcont_gradφ.comp hs_map)).add
      (continuous_const.mul ((hu.continuous.comp hs_map).pow 2))).add
      (hcont_dw.comp (hφ.continuous.comp hs_map))
  have hcont_F' : Continuous (Function.uncurry F') :=
    ((hcont_gradφt.inner (hLipJ.continuous.comp hcont_gradφ)).add
      ((hcont_dwDeriv.comp hφ.continuous).mul hcont_φt)).add
      ((continuous_const.mul hu.continuous).mul hcont_ut)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall t 1).prod
    (isBounded_periodicCube d).isCompact_closure).exists_bound_of_continuousOn hcont_F'.continuousOn
  have hderiv_pt :
      ∀ x : EuclideanSpace ℝ (Fin d), ∀ s : ℝ, HasDerivAt (fun τ' ↦ F τ' x) (F' s x) s :=
    fun x s ↦ by
      have hd_sd : HasDerivAt (fun τ' ↦ surfaceDensity (anisotropyFourfold σ) (∇ (φ τ') x))
          ⟪∇ (fun y ↦ deriv (fun τ' ↦ φ τ' y) s) x, J (∇ (φ s) x)⟫ s := by
        have hcomp : HasDerivAt (fun τ' ↦ surfaceDensity (anisotropyFourfold σ) (∇ (φ τ') x))
            (InnerProductSpace.toDual ℝ _ (J (∇ (φ s) x))
              (∇ (fun y ↦ deriv (fun τ' ↦ φ τ' y) s) x)) s :=
          (hasGradientAt_surfaceDensity_fourfold σ (∇ (φ s) x)).hasFDerivAt.comp_hasDerivAt s
            (hasDerivAt_spatial_gradient hΦ2 s x)
        refine hcomp.congr_deriv ?_
        rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      have hd_u : HasDerivAt (fun τ' ↦ lam / (2 * ε * K) * (u τ' x) ^ 2)
          (lam / (ε * K) * u s x * deriv (fun τ' ↦ u τ' x) s) s := by
        refine (((hasDerivAt_uncurry_time hU1 s x).fun_pow 2).const_mul
          (lam / (2 * ε * K))).congr_deriv ?_
        rw [(hasDerivAt_uncurry_time hU1 s x).deriv]; field_simp [hε.ne', hK.ne']; ring
      have hd_dw : HasDerivAt (fun τ' ↦ doubleWell ε (φ τ' x))
          (doubleWellDeriv ε (φ s x) * deriv (fun τ' ↦ φ τ' x) s) s := by
        have hcomp : HasDerivAt (fun τ' ↦ doubleWell ε (φ τ' x))
            (doubleWellDeriv ε (φ s x) * fderiv ℝ (Function.uncurry φ) (s, x) (1, 0)) s :=
          (hasDerivAt_doubleWell ε (φ s x)).comp s (hasDerivAt_uncurry_time hΦ1 s x)
        exact hcomp.congr_deriv (by rw [(hasDerivAt_uncurry_time hΦ1 s x).deriv])
      exact ((hd_sd.add hd_u).add hd_dw).congr_deriv (by dsimp [F']; ring)
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict Ω) (s := Metric.ball t 1) (bound := fun _ ↦ B)
    (Metric.ball_mem_nhds t zero_lt_one)
    (Filter.Eventually.of_forall fun s ↦ (hcont_F s).aestronglyMeasurable)
    (integrableOn_of_continuous_on_bounded (isBounded_periodicCube d) (measurableSet_periodicCube d)
      (hcont_F t))
    (hcont_F'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ((ae_restrict_mem (measurableSet_periodicCube d)).mono fun x hx s hs ↦
      hB (s, x) ⟨Metric.ball_subset_closedBall hs, subset_closure hx⟩)
    (integrableOn_const (volume_periodicBox_lt_top _).ne)
    (Filter.Eventually.of_forall fun x s _ ↦ hderiv_pt x s)).2
  have hfree := hparam.add_const (1 : ℝ)
  have hL_pos : ∀ _ : Fin d, (0 : ℝ) < 2 * Real.pi := fun _ ↦ by positivity
  have hφt_c2 : ContDiff ℝ 2 (φ t) := hΦ2.comp (contDiff_const.prodMk contDiff_id)
  have hut_c2 : ContDiff ℝ 2 (u t) :=
    (hu.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have hφ_dot_c2 : ContDiff ℝ 2 (fun x ↦ deriv (fun s ↦ φ s x) t) :=
    contDiff_deriv_time (m := 2) hφ t
  have hu_dot_c2 : ContDiff ℝ 2 (fun x ↦ deriv (fun s ↦ u s x) t) :=
    contDiff_deriv_time (m := 2) hu t
  have hPer_φdot : IsTwoPiPeriodic (fun x ↦ deriv (fun s ↦ φ s x) t) := fun i x ↦ by
    have hshift : (fun s ↦ φ s (x + (2 * Real.pi) • EuclideanSpace.single i 1)) =
        fun s ↦ φ s x := funext fun s ↦ hPerφ s i x
    simp [hshift]
  obtain ⟨Kgradφ, hLip_gradφ⟩ := exists_lipschitzWith_of_contDiff_one_isBoxPeriodic hL_pos
    (hφt_c2.gradient_right (m := 1) le_rfl) (isBoxPeriodic_gradient (hPerφ t))
  have hPerJ : IsTwoPiPeriodic (fun y ↦ J (∇ (φ t) y)) := fun i x ↦ by
    simp [isBoxPeriodic_gradient (hPerφ t) i x]
  have hibp_flux :
      (∫ x in Ω, ⟪∇ (fun y ↦ deriv (fun s ↦ φ s y) t) x, J (∇ (φ t) x)⟫) =
        -∫ x in Ω, deriv (fun s ↦ φ s x) t * eucDiv (fun y ↦ J (∇ (φ t) y)) x := by
    have h := integral_mul_eucDiv_periodicBox hL_pos
      (hφ_dot_c2.of_le (by norm_num)) hPer_φdot (hLipJ.comp hLip_gradφ) hPerJ
    dsimp [Ω, periodicCube, J, Function.comp_def] at h ⊢
    linarith
  have hibp_lap : (∫ x in Ω, u t x * Δ (u t) x) = -gradL2NormSq Ω (u t) := by
    dsimp [Ω, periodicCube]
    rw [integral_mul_laplacian_periodicBox hL_pos (hut_c2.of_le (by norm_num)) hPeru hut_c2 hPeru]
    simp_rw [real_inner_self_eq_norm_sq, gradL2NormSq]
  have hval := dissipation_integral_eq_of_zero_boundary_flux
    (isBounded_periodicCube d) (measurableSet_periodicCube d) hLipJ hτ hε.ne' hK.ne'
    hφt_c2 (hφ_dot_c2.of_le (by norm_num)) hut_c2 hu_dot_c2.continuous hibp_flux hibp_lap hpde_phi
    ((ae_restrict_mem (measurableSet_periodicCube d)).mono hpde_u)
  rwa [hval] at hfree

/-- Explicit `deriv` formula for `freeEnergy` along periodic solutions of the fourfold anisotropic
phase-field dendritic crystal growth system. -/
theorem deriv_freeEnergy_periodicCube_fourfold {d : ℕ} (σ : ℝ)
    {τ ε lam K D : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε) (hK : 0 < K)
    {φ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 3 (Function.uncurry φ)) (hu : ContDiff ℝ 3 (Function.uncurry u))
    (t : ℝ) (hPerφ : ∀ s, IsTwoPiPeriodic (φ s)) (hPeru : IsTwoPiPeriodic (u t))
    (hpde_phi : ∀ᵐ x ∂volume.restrict (periodicCube d),
      τ * deriv (fun s ↦ φ s x) t =
        -varDerivE (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) ε (φ t) x -
          4 * lam * ε * doubleWell ε (φ t x) * u t x)
    (hpde_u : ∀ x ∈ periodicCube d,
      deriv (fun s ↦ u s x) t =
        D * Δ (u t) x + 4 * ε ^ 2 * K * doubleWell ε (φ t x) * deriv (fun s ↦ φ s x) t) :
    deriv (fun s ↦ freeEnergy (periodicCube d) (anisotropyFourfold σ) ε lam K (φ s) (u s)) t =
      -l2NormSq (periodicCube d) (fun x ↦ Real.sqrt τ * deriv (fun s ↦ φ s x) t) -
        lam * D / (ε * K) * gradL2NormSq (periodicCube d) (u t) :=
  (hasDerivAt_freeEnergy_periodicCube_fourfold σ hτ hε hK hφ hu t hPerφ hPeru hpde_phi hpde_u).deriv

/-- **Continuous energy dissipation inequality (`dE / dt ≤ 0`)**: under `0 ≤ τ`, `0 < ε`, `0 < K`,
`0 ≤ lam`, and `0 ≤ D`, the free energy decays monotonically in time along periodic solutions of the
fourfold anisotropic phase-field crystal growth system. -/
theorem deriv_freeEnergy_periodicCube_fourfold_nonpos {d : ℕ} (σ : ℝ)
    {τ ε lam K D : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε) (hK : 0 < K) (hlam : 0 ≤ lam) (hD : 0 ≤ D)
    {φ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 3 (Function.uncurry φ)) (hu : ContDiff ℝ 3 (Function.uncurry u))
    (t : ℝ) (hPerφ : ∀ s, IsTwoPiPeriodic (φ s)) (hPeru : IsTwoPiPeriodic (u t))
    (hpde_phi : ∀ᵐ x ∂volume.restrict (periodicCube d),
      τ * deriv (fun s ↦ φ s x) t =
        -varDerivE (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) ε (φ t) x -
          4 * lam * ε * doubleWell ε (φ t x) * u t x)
    (hpde_u : ∀ x ∈ periodicCube d,
      deriv (fun s ↦ u s x) t =
        D * Δ (u t) x + 4 * ε ^ 2 * K * doubleWell ε (φ t x) * deriv (fun s ↦ φ s x) t) :
    deriv (fun s ↦ freeEnergy (periodicCube d) (anisotropyFourfold σ) ε lam K (φ s) (u s)) t ≤
      0 := by
  rw [deriv_freeEnergy_periodicCube_fourfold σ hτ hε hK hφ hu t hPerφ hPeru hpde_phi hpde_u]
  have h1 := l2NormSq_nonneg (periodicCube d) (fun x ↦ Real.sqrt τ * deriv (fun s ↦ φ s x) t)
  have h2 : 0 ≤ lam * D / (ε * K) * gradL2NormSq (periodicCube d) (u t) :=
    mul_nonneg (by positivity) (gradL2NormSq_nonneg (periodicCube d) (u t))
  linarith

/-! ### Stabilized energy splitting, `𝓗(φ, u)`, and strict SAV reformulation equivalence -/

/-- First part `E₁(φ, u)` of the linear-stabilizer split energy (`\eqref{reforenergy}`):
`∫_{Ω} ((1 / 2)(m(∇φ)² - S₁) ‖∇φ‖² + (λ / (2 ε K)) u² + F(φ) - (S₂ / (2 ε²)) φ²) dx`. -/
noncomputable def modifiedEnergy1 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (ε lam K S₁ S₂ : ℝ)
    (φ u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, (1 / 2 * ((m (∇ φ x)) ^ 2 - S₁) * ‖∇ φ x‖ ^ 2 +
    lam / (2 * ε * K) * (u x) ^ 2 + doubleWell ε (φ x) - S₂ / (2 * ε ^ 2) * (φ x) ^ 2)

/-- Quadratic stabilizer energy `E₂(φ) = ∫_{Ω} ((S₁ / 2) ‖∇φ‖² + (S₂ / (2 ε²)) φ²) dx + 1`. -/
noncomputable def modifiedEnergy2 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ε S₁ S₂ : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, (S₁ / 2 * ‖∇ φ x‖ ^ 2 + S₂ / (2 * ε ^ 2) * (φ x) ^ 2)) + 1

theorem modifiedEnergy1_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (ε lam K S₁ S₂ : ℝ)
    (φ u : EuclideanSpace ℝ (Fin d) → ℝ) :
    modifiedEnergy1 Ω m ε lam K S₁ S₂ φ u =
      ∫ x in Ω, (1 / 2 * ((m (∇ φ x)) ^ 2 - S₁) * ‖∇ φ x‖ ^ 2 +
        lam / (2 * ε * K) * (u x) ^ 2 + doubleWell ε (φ x) -
        S₂ / (2 * ε ^ 2) * (φ x) ^ 2) := by rfl

theorem modifiedEnergy2_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ε S₁ S₂ : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    modifiedEnergy2 Ω ε S₁ S₂ φ =
      (∫ x in Ω, (S₁ / 2 * ‖∇ φ x‖ ^ 2 + S₂ / (2 * ε ^ 2) * (φ x) ^ 2)) + 1 := by rfl

/-- For `0 ≤ S₁` and `0 ≤ S₂`, `1 ≤ modifiedEnergy2 Ω ε S₁ S₂ φ`. -/
theorem one_le_modifiedEnergy2 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) {S₁ S₂ : ℝ} (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    1 ≤ modifiedEnergy2 Ω ε S₁ S₂ φ := by
  rw [modifiedEnergy2]
  have h0 : 0 ≤ ∫ x in Ω, (S₁ / 2 * ‖∇ φ x‖ ^ 2 + S₂ / (2 * ε ^ 2) * (φ x) ^ 2) :=
    integral_nonneg fun x ↦ by dsimp; positivity
  linarith

/-- Exact energy decomposition `freeEnergy = modifiedEnergy1 + modifiedEnergy2` whenever both split
integrands are integrable on `Ω`. -/
theorem freeEnergy_eq_modifiedEnergy1_add_modifiedEnergy2 {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {ε lam K S₁ S₂ : ℝ} {φ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (h1 : IntegrableOn (fun x ↦ 1 / 2 * ((m (∇ φ x)) ^ 2 - S₁) * ‖∇ φ x‖ ^ 2 +
      lam / (2 * ε * K) * (u x) ^ 2 + doubleWell ε (φ x) - S₂ / (2 * ε ^ 2) * (φ x) ^ 2) Ω)
    (h2 : IntegrableOn (fun x ↦ S₁ / 2 * ‖∇ φ x‖ ^ 2 + S₂ / (2 * ε ^ 2) * (φ x) ^ 2) Ω) :
    freeEnergy Ω m ε lam K φ u =
      modifiedEnergy1 Ω m ε lam K S₁ S₂ φ u + modifiedEnergy2 Ω ε S₁ S₂ φ := by
  rw [modifiedEnergy1, modifiedEnergy2, ← add_assoc, ← integral_add h1 h2, freeEnergy]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp; rw [surfaceDensity_eq_half_sq_mul_norm_sq]; ring

/-- Variational derivative `δE₁ / δφ (x) = -∇ · J(∇φ) + S₁ Δφ + f(φ) - (S₂ / ε²) φ`. -/
noncomputable def varDerivE1 {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε S₁ S₂ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -eucDiv (fun y ↦ anisotropicFlux m H (∇ φ y)) x + S₁ * Δ φ x +
    doubleWellDeriv ε (φ x) - S₂ / ε ^ 2 * φ x

/-- Variational derivative `δE₂ / δφ (x) = -S₁ Δφ + (S₂ / ε²) φ`. -/
noncomputable def varDerivE2 {d : ℕ} (ε S₁ S₂ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -S₁ * Δ φ x + S₂ / ε ^ 2 * φ x

theorem varDerivE1_def {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε S₁ S₂ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    varDerivE1 m H ε S₁ S₂ φ x =
      -eucDiv (fun y ↦ anisotropicFlux m H (∇ φ y)) x + S₁ * Δ φ x +
        doubleWellDeriv ε (φ x) - S₂ / ε ^ 2 * φ x := by rfl

theorem varDerivE2_def {d : ℕ} (ε S₁ S₂ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    varDerivE2 ε S₁ S₂ φ x = -S₁ * Δ φ x + S₂ / ε ^ 2 * φ x := by rfl

/-- Pointwise variational splitting `δE₁ / δφ + δE₂ / δφ = δE / δφ`. -/
@[simp, grind =]
theorem varDerivE1_add_varDerivE2_eq_varDerivE {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ε S₁ S₂ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    varDerivE1 m H ε S₁ S₂ φ x + varDerivE2 ε S₁ S₂ φ x = varDerivE m H ε φ x := by
  simp only [varDerivE1, varDerivE2, varDerivE]; ring

/-- Pointwise equivalence between the linearly stabilized phase-field equation `(2.10a)` and the
original phase-field equation `(2.4a)`. -/
theorem stabilized_phase_eq_iff {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ ε lam S₁ S₂ φ_t : ℝ)
    (φ u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    τ * φ_t - S₁ * Δ φ x + S₂ / ε ^ 2 * φ x =
        -varDerivE1 m H ε S₁ S₂ φ x - 4 * lam * ε * doubleWell ε (φ x) * u x ↔
      τ * φ_t = -varDerivE m H ε φ x - 4 * lam * ε * doubleWell ε (φ x) * u x := by
  simp only [varDerivE1, varDerivE]; constructor <;> intro h <;> linarith

/-- The dissipation rate functional `𝓗(φ, u) = (1 / τ) ‖δE / δφ + 4 λ ε F(φ) u‖₀² +
(λ D / (ε K)) ‖∇u‖₀²` (`\eqref{H}`). -/
noncomputable def dissipationH {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ ε lam K D : ℝ) (φ u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  1 / τ * l2NormSq Ω (fun x ↦ varDerivE m H ε φ x + 4 * lam * ε * doubleWell ε (φ x) * u x) +
    lam * D / (ε * K) * gradL2NormSq Ω u

theorem dissipationH_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (τ ε lam K D : ℝ) (φ u : EuclideanSpace ℝ (Fin d) → ℝ) :
    dissipationH Ω m H τ ε lam K D φ u =
      1 / τ * l2NormSq Ω (fun x ↦ varDerivE m H ε φ x + 4 * lam * ε * doubleWell ε (φ x) * u x) +
        lam * D / (ε * K) * gradL2NormSq Ω u := by rfl

/-- For nonnegative physical parameters `τ, ε, lam, K, D ≥ 0`, `dissipationH ≥ 0`. -/
theorem dissipationH_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {τ ε lam K D : ℝ} (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hlam : 0 ≤ lam) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (φ u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ dissipationH Ω m H τ ε lam K D φ u := by
  rw [dissipationH]
  have h1 :=
    l2NormSq_nonneg Ω (fun x ↦ varDerivE m H ε φ x + 4 * lam * ε * doubleWell ε (φ x) * u x)
  have h2 := gradL2NormSq_nonneg Ω u
  positivity

/-- Along any solution of the phase-field equation `τ φ_t = -δE / δφ - 4 λ ε F(φ) u` a.e. on `Ω`
with `0 < τ`, `-dissipationH` coincides with `-‖√τ φ_t‖₀² - (λ D / (ε K)) ‖∇u‖₀²`. -/
theorem neg_dissipationH_eq_of_phase_eq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {τ ε lam K D : ℝ} (hτ : 0 < τ)
    {φ φ_t u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpde_phi : ∀ᵐ x ∂volume.restrict Ω,
      τ * φ_t x = -varDerivE m H ε φ x - 4 * lam * ε * doubleWell ε (φ x) * u x) :
    -dissipationH Ω m H τ ε lam K D φ u =
      -l2NormSq Ω (fun x ↦ Real.sqrt τ * φ_t x) - lam * D / (ε * K) * gradL2NormSq Ω u := by
  rw [dissipationH]
  have hsq : l2NormSq Ω (fun x ↦ varDerivE m H ε φ x + 4 * lam * ε * doubleWell ε (φ x) * u x) =
      τ ^ 2 * l2NormSq Ω φ_t := by
    rw [l2NormSq, ← l2NormSq_const_smul, l2NormSq]
    refine integral_congr_ae (hpde_phi.mono fun x hx ↦ ?_)
    dsimp
    have hsum : varDerivE m H ε φ x + 4 * lam * ε * doubleWell ε (φ x) * u x = -(τ * φ_t x) := by
      linarith
    rw [hsum]; ring
  rw [hsq, l2NormSq_const_smul, Real.sq_sqrt hτ.le]
  field_simp [hτ.ne']; ring

/-- **Uniqueness and exact tracking of the scalar auxiliary variable ODE**: for `0 ≤ T` and
functions `E, H, q : ℝ → ℝ` with `E ≥ 1` and `E' = -H` within `[0, T]`, `q` solves the initial-value
problem `q(0) = E(0)`, `q'(t) = -(q(t) / E(t)) H(t)` on `[0, T]` if and only if `q(t) = E(t)` for
all `t ∈ [0, T]`. -/
theorem auxVar_ode_iff_eq_on_Icc {T : ℝ} (hT : 0 ≤ T) {E H q : ℝ → ℝ}
    (hE_ge : ∀ t ∈ Set.Icc 0 T, 1 ≤ E t)
    (hE_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt E (-H t) (Set.Icc 0 T) t) :
    (q 0 = E 0 ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt q (-(q t / E t) * H t) (Set.Icc 0 T) t) ↔
    (∀ t ∈ Set.Icc 0 T, q t = E t) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hE_ne : ∀ t ∈ Set.Icc 0 T, E t ≠ 0 := fun t ht ↦ by linarith [hE_ge t ht]
  constructor
  · rintro ⟨hq0, hq_deriv⟩ t ht
    let r : ℝ → ℝ := fun s ↦ q s / E s
    have hr_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt r 0 (Set.Icc 0 T) s := fun s hs ↦
      ((hq_deriv s hs).div (hE_deriv s hs) (hE_ne s hs)).congr_deriv
        (by field_simp [hE_ne s hs]; ring)
    have hnorm := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hr_deriv (fun _ _ ↦ norm_zero.le) h0_mem ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
    have hr0 : r 0 = 1 := by simp [r, hq0, div_self (hE_ne 0 h0_mem)]
    exact (div_eq_one_iff_eq (hE_ne t ht)).mp (hnorm.trans hr0)
  · intro hqE
    refine ⟨hqE 0 h0_mem, fun t ht ↦ ?_⟩
    rw [hqE t ht, div_self (hE_ne t ht), neg_one_mul]
    exact (hE_deriv t ht).congr (fun s hs ↦ hqE s hs) (hqE t ht)

/-- **Strict equivalence between the SAV reformulation `(2.10)` and the original governing system
`(2.4)`** on a general domain `Ω` over `[0, T]` (`0 ≤ T`, `0 ≤ lam`, `0 ≤ ε`, `0 ≤ K`), along any
trajectory whose free energy satisfies `(d/dt) E(φ(t), u(t)) = -𝓗(φ(t), u(t))` on `[0, T]`. -/
theorem sav_reformulation_iff_governing_system {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T τ ε lam K D S₁ S₂ : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε) (hlam : 0 ≤ lam) (hK : 0 ≤ K)
    {φ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {q : ℝ → ℝ}
    (hE_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ freeEnergy Ω m ε lam K (φ s) (u s))
        (-dissipationH Ω m H τ ε lam K D (φ t) (u t)) (Set.Icc 0 T) t) :
    ((∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω,
        τ * deriv (fun s ↦ φ s x) t - S₁ * Δ (φ t) x + S₂ / ε ^ 2 * φ t x =
          -varDerivE1 m H ε S₁ S₂ (φ t) x - 4 * lam * ε * doubleWell ε (φ t x) * u t x) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω,
        deriv (fun s ↦ u s x) t =
          D * Δ (u t) x + 4 * ε ^ 2 * K * doubleWell ε (φ t x) * deriv (fun s ↦ φ s x) t) ∧
      q 0 = freeEnergy Ω m ε lam K (φ 0) (u 0) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt q
          (-(q t / freeEnergy Ω m ε lam K (φ t) (u t)) *
            dissipationH Ω m H τ ε lam K D (φ t) (u t)) (Set.Icc 0 T) t)) ↔
    ((∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω,
        τ * deriv (fun s ↦ φ s x) t =
          -varDerivE m H ε (φ t) x - 4 * lam * ε * doubleWell ε (φ t x) * u t x) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω,
        deriv (fun s ↦ u s x) t =
          D * Δ (u t) x + 4 * ε ^ 2 * K * doubleWell ε (φ t x) * deriv (fun s ↦ φ s x) t) ∧
      (∀ t ∈ Set.Icc 0 T, q t = freeEnergy Ω m ε lam K (φ t) (u t))) := by
  have hode := auxVar_ode_iff_eq_on_Icc (q := q) hT
    (fun t _ ↦ one_le_freeEnergy Ω m hlam hε hK (φ t) (u t)) hE_deriv
  have hphase : (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω,
        τ * deriv (fun s ↦ φ s x) t - S₁ * Δ (φ t) x + S₂ / ε ^ 2 * φ t x =
          -varDerivE1 m H ε S₁ S₂ (φ t) x - 4 * lam * ε * doubleWell ε (φ t x) * u t x) ↔
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω,
        τ * deriv (fun s ↦ φ s x) t =
          -varDerivE m H ε (φ t) x - 4 * lam * ε * doubleWell ε (φ t x) * u t x) :=
    forall₂_congr fun t _ ↦ forall₂_congr fun x _ ↦
      stabilized_phase_eq_iff m H τ ε lam S₁ S₂ (deriv (fun s ↦ φ s x) t) (φ t) (u t) x
  rw [hphase, hode]

/-- **Unconditional periodic SAV reformulation equivalence for fourfold anisotropy**: for any
`C³` spatially `2π`-periodic fields `(φ, u)` and scalar trajectory `q : ℝ → ℝ` on `[0, T]`
(`0 ≤ T`, `0 < τ`, `0 < ε`, `0 < K`, `0 ≤ lam`), the stabilized SAV system `(2.10a)`–`(2.10c)`
with `q(0) = E(φ(0), u(0))` is strictly equivalent to the original phase-field crystal growth
system `(2.4a)`–`(2.4b)` together with `q(t) = E(φ(t), u(t))` on `[0, T]`. -/
theorem sav_reformulation_iff_periodicCube_fourfold {d : ℕ} (σ : ℝ)
    {T τ ε lam K D S₁ S₂ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (hε : 0 < ε) (hK : 0 < K)
    (hlam : 0 ≤ lam)
    {φ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {q : ℝ → ℝ}
    (hφ : ContDiff ℝ 3 (Function.uncurry φ)) (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hPerφ : ∀ s, IsTwoPiPeriodic (φ s)) (hPeru : ∀ s, IsTwoPiPeriodic (u s)) :
    ((∀ t ∈ Set.Icc 0 T, ∀ x ∈ periodicCube d,
        τ * deriv (fun s ↦ φ s x) t - S₁ * Δ (φ t) x + S₂ / ε ^ 2 * φ t x =
          -varDerivE1 (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) ε S₁ S₂ (φ t) x -
            4 * lam * ε * doubleWell ε (φ t x) * u t x) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ periodicCube d,
        deriv (fun s ↦ u s x) t =
          D * Δ (u t) x + 4 * ε ^ 2 * K * doubleWell ε (φ t x) * deriv (fun s ↦ φ s x) t) ∧
      q 0 = freeEnergy (periodicCube d) (anisotropyFourfold σ) ε lam K (φ 0) (u 0) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt q
          (-(q t / freeEnergy (periodicCube d) (anisotropyFourfold σ) ε lam K (φ t) (u t)) *
            dissipationH (periodicCube d) (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)
              τ ε lam K D (φ t) (u t)) (Set.Icc 0 T) t)) ↔
    ((∀ t ∈ Set.Icc 0 T, ∀ x ∈ periodicCube d,
        τ * deriv (fun s ↦ φ s x) t =
          -varDerivE (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) ε (φ t) x -
            4 * lam * ε * doubleWell ε (φ t x) * u t x) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ periodicCube d,
        deriv (fun s ↦ u s x) t =
          D * Δ (u t) x + 4 * ε ^ 2 * K * doubleWell ε (φ t x) * deriv (fun s ↦ φ s x) t) ∧
      (∀ t ∈ Set.Icc 0 T,
        q t = freeEnergy (periodicCube d) (anisotropyFourfold σ) ε lam K (φ t) (u t))) := by
  have hphase_iff : ∀ t x,
      τ * deriv (fun s ↦ φ s x) t - S₁ * Δ (φ t) x + S₂ / ε ^ 2 * φ t x =
          -varDerivE1 (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) ε S₁ S₂ (φ t) x -
            4 * lam * ε * doubleWell ε (φ t x) * u t x ↔
        τ * deriv (fun s ↦ φ s x) t =
          -varDerivE (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) ε (φ t) x -
            4 * lam * ε * doubleWell ε (φ t x) * u t x :=
    fun t x ↦ stabilized_phase_eq_iff _ _ τ ε lam S₁ S₂ _ (φ t) (u t) x
  have hE_along :
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ periodicCube d,
        τ * deriv (fun s ↦ φ s x) t =
          -varDerivE (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) ε (φ t) x -
            4 * lam * ε * doubleWell ε (φ t x) * u t x) →
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ periodicCube d,
        deriv (fun s ↦ u s x) t =
          D * Δ (u t) x + 4 * ε ^ 2 * K * doubleWell ε (φ t x) * deriv (fun s ↦ φ s x) t) →
      ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt
          (fun s ↦ freeEnergy (periodicCube d) (anisotropyFourfold σ) ε lam K (φ s) (u s))
          (-dissipationH (periodicCube d) (anisotropyFourfold σ) (anisotropyFourfoldGrad σ)
            τ ε lam K D (φ t) (u t)) (Set.Icc 0 T) t := by
    intro hpde1 hpde2 t ht
    have hae1 : ∀ᵐ x ∂volume.restrict (periodicCube d),
        τ * deriv (fun s ↦ φ s x) t =
          -varDerivE (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) ε (φ t) x -
            4 * lam * ε * doubleWell ε (φ t x) * u t x :=
      (ae_restrict_mem (measurableSet_periodicCube d)).mono (hpde1 t ht)
    have hd := hasDerivAt_freeEnergy_periodicCube_fourfold σ hτ.le hε hK hφ hu t hPerφ (hPeru t)
      hae1 (hpde2 t ht)
    rw [← neg_dissipationH_eq_of_phase_eq hτ hae1] at hd
    exact hd.hasDerivWithinAt
  constructor
  · rintro ⟨hp1, hp2, hq0, hqd⟩
    have hp1' : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ periodicCube d,
        τ * deriv (fun s ↦ φ s x) t =
          -varDerivE (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) ε (φ t) x -
            4 * lam * ε * doubleWell ε (φ t x) * u t x :=
      fun t ht x hx ↦ (hphase_iff t x).mp (hp1 t ht x hx)
    exact ⟨hp1', hp2, (auxVar_ode_iff_eq_on_Icc hT
      (fun t _ ↦ one_le_freeEnergy _ _ hlam hε.le hK.le (φ t) (u t))
      (hE_along hp1' hp2)).mp ⟨hq0, hqd⟩⟩
  · rintro ⟨hp1', hp2, hqE⟩
    have hp1 : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ periodicCube d,
        τ * deriv (fun s ↦ φ s x) t - S₁ * Δ (φ t) x + S₂ / ε ^ 2 * φ t x =
          -varDerivE1 (anisotropyFourfold σ) (anisotropyFourfoldGrad σ) ε S₁ S₂ (φ t) x -
            4 * lam * ε * doubleWell ε (φ t x) * u t x :=
      fun t ht x hx ↦ (hphase_iff t x).mpr (hp1' t ht x hx)
    obtain ⟨hq0, hqd⟩ := (auxVar_ode_iff_eq_on_Icc hT
      (fun t _ ↦ one_le_freeEnergy _ _ hlam hε.le hK.le (φ t) (u t))
      (hE_along hp1' hp2)).mpr hqE
    exact ⟨hp1, hp2, hq0, hqd⟩

end Papers.arxiv_2310_10506

end
