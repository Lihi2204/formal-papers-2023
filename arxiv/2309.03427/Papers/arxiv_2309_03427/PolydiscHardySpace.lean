module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Marcos R. do Carmo, Marcos S.
   Ferreira, "On the invariant subspace problem via universal Toeplitz operators on the Hardy
   space $H^{2}(\\mathbb{D}^{2})$", arXiv:2309.03427v1, https://arxiv.org/abs/2309.03427v1, DOI:
   https://doi.org/10.1007/s00574-024-00386-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardy
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardySpace
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Polydisc Boundary Hardy Space, Disk Function, Reproducing Kernels, and Radial Limits

This module develops under standard Lean axioms the polydisc and bidisk boundary Hardy Hilbert
space $H^2(\mathbb{T}^n)$ and its isometric identification with the analytic polydisc Hardy space
$H^2(\mathbb{D}^n)$ (`PolydiscHardy 2 n`), as used in J. M. R. do Carmo and M. S. Ferreira,
*On the invariant subspace problem via universal Toeplitz operators on the Hardy space
$H^2(\mathbb{D}^2)$* (`arXiv:2309.03427`).

## Main declarations

- `Papers.«arxiv-2309.03427».torusHaar`, `Papers.«arxiv-2309.03427».polydiscHardySubmodule`,
  `Papers.«arxiv-2309.03427».PolydiscHardySpace`, `Papers.«arxiv-2309.03427».BidiskHardySpace`,
  `Papers.«arxiv-2309.03427».polydiscHardyBasis`,
  `Papers.«arxiv-2309.03427».not_finiteDimensional_polydiscHardySpace`
- `Papers.«arxiv-2309.03427».PolydiscHardySpace.diskFunction`,
  `Papers.«arxiv-2309.03427».polydiscReproducingKernel`,
  `Papers.«arxiv-2309.03427».inner_polydiscReproducingKernel`,
  `Papers.«arxiv-2309.03427».linearIndependent_polydiscReproducingKernel`
- `Papers.«arxiv-2309.03427».PolydiscHardySpace.tendsto_radial_diskFunction_toLp`,
  `Papers.«arxiv-2309.03427».polydiscHardyEquivBoundary`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.03427`):
- Section 2.1 (lines 105-123): `PolydiscHardySpace`, `BidiskHardySpace`,
  `PolydiscHardySpace.diskFunction`, `PolydiscHardySpace.tendsto_radial_diskFunction_toLp`,
  `polydiscHardyEquivBoundary`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Submodule
  TopologicalSpace Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal Uniformity

namespace Papers.arxiv_2309_03427

open scoped Papers.arxiv_2309_03427

/-! ### Section 1: Boundary Polydisc Hardy Space `PolydiscHardySpace n` -/

/-- Normalized Haar product probability measure on `UnitAddTorus (Fin n)`. -/
abbrev torusHaar (n : ℕ) : Measure (UnitAddTorus (Fin n)) :=
  Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle (T := 1)

/-- `torusHaar n` coincides with `polydiscTorusMeasure n`. -/
theorem torusHaar_eq_polydiscTorusMeasure (n : ℕ) : torusHaar n = polydiscTorusMeasure n :=
  (polydiscTorusMeasure_def n).symm

/-- Global `volume` on `UnitAddTorus (Fin n)` coincides with `torusHaar n`. -/
theorem volume_eq_torusHaar (n : ℕ) : (volume : Measure (UnitAddTorus (Fin n))) = torusHaar n :=
  TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle

/-- Global `volume` on `UnitAddTorus (Fin n)` coincides with `polydiscTorusMeasure n`. -/
theorem volume_eq_polydiscTorusMeasure (n : ℕ) :
    (volume : Measure (UnitAddTorus (Fin n))) = polydiscTorusMeasure n :=
  (volume_eq_torusHaar n).trans (torusHaar_eq_polydiscTorusMeasure n)

/-- Classical decidability of membership in `unitPolydisc n`. -/
scoped instance instDecidableMemUnitPolydisc {n : ℕ} (z : Fin n → ℂ) :
    Decidable (z ∈ unitPolydisc n) :=
  decidable_of_iff (∀ i, ‖z i‖ < 1) mem_unitPolydisc_iff.symm

theorem ae_norm_mFourierLp_eq_one {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Fin n → ℤ) :
    ∀ᵐ θ ∂torusHaar n, ‖mFourierLp p k θ‖ = 1 := by
  filter_upwards [coeFn_mFourierLp p k] with θ hθ; rw [hθ, norm_mFourier_apply]

theorem coeFn_mFourierLp_smul {n : ℕ} {p : ℝ≥0∞} (k : Fin n → ℤ)
    (f : Lp ℂ p (torusHaar n)) :
    ⇑(mFourierLp ∞ k • f : Lp ℂ p (torusHaar n)) =ᵐ[torusHaar n] fun θ ↦ mFourier k θ * f θ := by
  filter_upwards [Lp.coeFn_lpSMul (r := p) (mFourierLp ∞ k) f, coeFn_mFourierLp ∞ k] with θ h hk
  rw [h, Pi.smul_apply', hk, smul_eq_mul]

theorem mFourierLp_smul_mFourierBasis {n : ℕ} (k m : Fin n → ℤ) :
    (mFourierLp ∞ k • mFourierBasis m : Lp ℂ 2 (torusHaar n)) = mFourierBasis (k + m) := by
  apply Lp.ext
  filter_upwards [coeFn_mFourierLp_smul k (mFourierBasis m), coeFn_mFourierLp 2 m,
    coeFn_mFourierLp 2 (k + m)] with θ h hm hkm
  rw [h, coe_mFourierBasis, hm, hkm, mFourier_add]

theorem mFourierCoeff_congr_ae {n : ℕ} {f g : UnitAddTorus (Fin n) → ℂ}
    (h : f =ᵐ[torusHaar n] g) (k : Fin n → ℤ) : mFourierCoeff f k = mFourierCoeff g k :=
  integral_congr_ae (h.mono fun _ hθ ↦ by dsimp only; rw [hθ])

theorem mFourierCoeff_mFourierLp_smul {n : ℕ} {p : ℝ≥0∞} (k : Fin n → ℤ)
    (f : Lp ℂ p (torusHaar n)) (m : Fin n → ℤ) :
    mFourierCoeff (mFourierLp ∞ k • f : Lp ℂ p (torusHaar n)) m = mFourierCoeff f (m - k) := by
  rw [mFourierCoeff_congr_ae (coeFn_mFourierLp_smul k f)]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only; rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mFourier_add]
  exact congrArg (fun j ↦ mFourier j θ * f θ) (by ext i; dsimp; omega)

theorem mFourierCoeff_smul_mFourierBasis {n : ℕ} (a : Lp ℂ ∞ (torusHaar n))
    (k m : Fin n → ℤ) :
    mFourierCoeff (a • mFourierBasis k : Lp ℂ 2 (torusHaar n)) m = mFourierCoeff a (m - k) := by
  have hae : (a • mFourierBasis k : Lp ℂ 2 (torusHaar n)) =ᵐ[torusHaar n]
      (mFourierLp ∞ k • a : Lp ℂ ∞ (torusHaar n)) := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) a (mFourierBasis k), coeFn_mFourierLp 2 k,
      coeFn_mFourierLp_smul k a] with θ h hk hka
    rw [h, Pi.smul_apply', coe_mFourierBasis, hk, hka, smul_eq_mul, mul_comm]
  rw [mFourierCoeff_congr_ae hae, mFourierCoeff_mFourierLp_smul]

theorem mFourierCoeff_mFourierLp {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (k m : Fin n → ℤ) :
    mFourierCoeff (mFourierLp p k) m = if m = k then 1 else 0 := by
  have hcoe := (mFourierCoeff_congr_ae (coeFn_mFourierLp p k) m).trans
    (mFourierCoeff_congr_ae (coeFn_mFourierLp 2 k) m).symm
  rw [hcoe, ← coe_mFourierBasis, ← mFourierBasis_repr, HilbertBasis.repr_self, lp.single_apply,
    Pi.single_apply]

/-- Closed complex subspace of $L^2(\mathbb{T}^n)$ generated by the nonnegative Fourier modes. -/
def polydiscHardySubmodule (n : ℕ) : Submodule ℂ (Lp ℂ 2 (torusHaar n)) :=
  (Submodule.span ℂ
    (Set.range fun k : Fin n → ℕ ↦ mFourierBasis (fun i ↦ (k i : ℤ)))).topologicalClosure

/-- Definitional unfolding of `polydiscHardySubmodule`. -/
theorem polydiscHardySubmodule_def (n : ℕ) :
    polydiscHardySubmodule n =
      (Submodule.span ℂ
        (Set.range fun k : Fin n → ℕ ↦ mFourierBasis (fun i ↦ (k i : ℤ)))).topologicalClosure := by
  rfl

/-- Boundary Hardy Hilbert space $H^2(\mathbb{T}^n)$ on the $n$-torus. -/
abbrev PolydiscHardySpace (n : ℕ) := ↥(polydiscHardySubmodule n)

/-- Boundary Hardy Hilbert space $H^2(\mathbb{T}^2)$ on the $2$-torus (bidisk boundary). -/
abbrev BidiskHardySpace := PolydiscHardySpace 2

/-- `polydiscHardySubmodule n` is closed in $L^2(\mathbb{T}^n)$. -/
theorem isClosed_polydiscHardySubmodule (n : ℕ) :
    IsClosed (polydiscHardySubmodule n : Set (Lp ℂ 2 (torusHaar n))) :=
  Submodule.isClosed_topologicalClosure _

/-- `PolydiscHardySpace n` is a complete complex Hilbert space. -/
instance instCompleteSpacePolydiscHardySpace (n : ℕ) : CompleteSpace (PolydiscHardySpace n) :=
  (isClosed_polydiscHardySubmodule n).completeSpace_coe

/-- Every nonnegative Fourier mode belongs to `polydiscHardySubmodule n`. -/
theorem mFourierBasis_mem_polydiscHardySubmodule (n : ℕ) (k : Fin n → ℕ) :
    mFourierBasis (fun i ↦ (k i : ℤ)) ∈ polydiscHardySubmodule n :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Shifting any trigonometric polynomial in `span (range mFourierBasis)` by `(fun _ ↦ (N : ℤ))`
for sufficiently large `N : ℕ` moves it into `polydiscHardySubmodule n`. -/
theorem eventually_mFourierLp_smul_mem_polydiscHardySubmodule {n : ℕ}
    {g : Lp ℂ 2 (torusHaar n)}
    (hg : g ∈ Submodule.span ℂ (Set.range (mFourierBasis (d := Fin n)))) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (mFourierLp ∞ (fun _ : Fin n ↦ (N : ℤ)) • g : Lp ℂ 2 (torusHaar n)) ∈
        polydiscHardySubmodule n := by
  simp only [← Lp.multiplicationOperator_apply]
  induction hg using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨m, rfl⟩ := hx
    filter_upwards [Filter.eventually_ge_atTop (Finset.univ.sup fun i : Fin n ↦ (-m i).toNat)]
      with N hN
    have hnn (i : Fin n) : 0 ≤ (N : ℤ) + m i := by
      have := (Finset.le_sup (f := fun j ↦ (-m j).toNat) (Finset.mem_univ i)).trans hN; omega
    let k : Fin n → ℕ := fun i ↦ ((N : ℤ) + m i).toNat
    have hk : ((fun _ : Fin n ↦ (N : ℤ)) + m) = fun i ↦ (k i : ℤ) :=
      funext fun i ↦ (Int.toNat_of_nonneg (hnn i)).symm
    rw [Lp.multiplicationOperator_apply, mFourierLp_smul_mFourierBasis, hk]
    exact mFourierBasis_mem_polydiscHardySubmodule n k
  | zero => exact Eventually.of_forall fun _ ↦ by simp
  | add _ _ _ _ hx hy =>
    filter_upwards [hx, hy] with N hxN hyN; rw [map_add]; exact add_mem hxN hyN
  | smul c _ _ hx =>
    filter_upwards [hx] with N hxN; rw [map_smul]; exact Submodule.smul_mem _ c hxN

/-- An $L^2(\mathbb{T}^n)$ function lies in `polydiscHardySubmodule n` if and only if all of its
Fourier coefficients with at least one negative coordinate vanish. -/
@[simp, grind =]
theorem mem_polydiscHardySubmodule_iff {n : ℕ} (f : Lp ℂ 2 (torusHaar n)) :
    f ∈ polydiscHardySubmodule n ↔
      ∀ k : Fin n → ℤ, (∃ i : Fin n, k i < 0) → mFourierCoeff f k = 0 := by
  constructor
  · rintro hf k ⟨i, hi⟩
    let c := innerSL ℂ (mFourierBasis k)
    have hle : polydiscHardySubmodule n ≤ c.ker := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro _ ⟨m, rfl⟩
        have hne : k ≠ fun j ↦ (m j : ℤ) := fun h ↦ by have := congr_fun h i; omega
        exact (orthonormal_iff_ite.mp mFourierBasis.orthonormal k _).trans (ite_eq_right hne)
      · exact c.isClosed_ker
    have hker : c f = 0 := hle hf
    simpa only [c, innerSL_apply_apply, ← HilbertBasis.repr_apply_apply, mFourierBasis_repr]
      using hker
  · intro hf
    refine (isClosed_polydiscHardySubmodule n).mem_of_tendsto (mFourierBasis.hasSum_repr f)
      (Eventually.of_forall fun s ↦ (polydiscHardySubmodule n).sum_mem fun k _ ↦ ?_)
    by_cases hk : ∃ i : Fin n, k i < 0
    · simp [mFourierBasis_repr, hf k hk]
    · push Not at hk
      let m : Fin n → ℕ := fun i ↦ (k i).toNat
      have hkm : k = fun i ↦ (m i : ℤ) := funext fun i ↦ (Int.toNat_of_nonneg (hk i)).symm
      rw [hkm]
      exact (polydiscHardySubmodule n).smul_mem _ (mFourierBasis_mem_polydiscHardySubmodule n m)

private def polydiscHardyMode (n : ℕ) (k : Fin n → ℕ) : PolydiscHardySpace n :=
  ⟨mFourierBasis (fun i ↦ (k i : ℤ)), mFourierBasis_mem_polydiscHardySubmodule n k⟩

private lemma orthonormal_polydiscHardyMode (n : ℕ) : Orthonormal ℂ (polydiscHardyMode n) :=
  (polydiscHardySubmodule n).subtypeₗᵢ.orthonormal_comp_iff.mp <|
    mFourierBasis.orthonormal.comp (fun k : Fin n → ℕ ↦ fun i ↦ (k i : ℤ)) fun _ _ h ↦
      funext fun i ↦ Int.ofNat.inj (congr_fun h i)

private lemma orthogonal_span_polydiscHardyMode (n : ℕ) :
    (Submodule.span ℂ (Set.range (polydiscHardyMode n)))ᗮ = ⊥ := by
  refine le_antisymm (fun x hx ↦ Subtype.ext ?_) bot_le
  rw [Submodule.coe_zero]
  refine mFourierBasis.repr.injective (lp.ext <| funext fun k ↦ ?_)
  simp only [map_zero, lp.coeFn_zero, Pi.zero_apply, mFourierBasis_repr]
  by_cases hk : ∃ i : Fin n, k i < 0
  · exact (mem_polydiscHardySubmodule_iff x.1).mp x.2 k hk
  · push Not at hk
    let m : Fin n → ℕ := fun i ↦ (k i).toNat
    have hkm : k = fun i ↦ (m i : ℤ) := funext fun i ↦ (Int.toNat_of_nonneg (hk i)).symm
    rw [hkm, ← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
    exact (Submodule.mem_orthogonal _ _).mp hx (polydiscHardyMode n m)
      (Submodule.subset_span ⟨m, rfl⟩)

/-- The `(Fin n → ℕ)`-indexed Fourier Hilbert basis of `PolydiscHardySpace n`. -/
def polydiscHardyBasis (n : ℕ) : HilbertBasis (Fin n → ℕ) ℂ (PolydiscHardySpace n) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_polydiscHardyMode n)
    (orthogonal_span_polydiscHardyMode n)

/-- Ambient evaluation of `polydiscHardyBasis` defining its modes. -/
theorem polydiscHardyBasis_def (n : ℕ) (k : Fin n → ℕ) :
    (polydiscHardyBasis n k : Lp ℂ 2 (torusHaar n)) = mFourierBasis (fun i ↦ (k i : ℤ)) := by
  simp [polydiscHardyBasis, polydiscHardyMode]

@[simp, grind =]
theorem coe_polydiscHardyBasis (n : ℕ) (k : Fin n → ℕ) :
    (polydiscHardyBasis n k : Lp ℂ 2 (torusHaar n)) = mFourierBasis (fun i ↦ (k i : ℤ)) :=
  polydiscHardyBasis_def n k

/-- Coordinates in `polydiscHardyBasis n` are the nonnegative multivariate Fourier coefficients. -/
theorem polydiscHardyBasis_repr {n : ℕ} (f : PolydiscHardySpace n) (k : Fin n → ℕ) :
    (polydiscHardyBasis n).repr f k =
      mFourierCoeff (f : Lp ℂ 2 (torusHaar n)) (fun i ↦ (k i : ℤ)) := by
  rw [HilbertBasis.repr_apply_apply, ← (polydiscHardySubmodule n).subtypeₗᵢ.inner_map_map]
  simp only [Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply, coe_polydiscHardyBasis,
    ← HilbertBasis.repr_apply_apply]
  exact mFourierBasis_repr _ _

/-- Every Hardy function has vanishing Fourier coefficients at indices with a negative entry. -/
theorem PolydiscHardySpace.mFourierCoeff_eq_zero {n : ℕ} (f : PolydiscHardySpace n)
    {k : Fin n → ℤ} (hk : ∃ i : Fin n, k i < 0) :
    mFourierCoeff (f : Lp ℂ 2 (torusHaar n)) k = 0 :=
  (mem_polydiscHardySubmodule_iff _).mp f.2 k hk

/-- Every basis coordinate of `f : PolydiscHardySpace n` is bounded in norm by `‖f‖`. -/
theorem PolydiscHardySpace.norm_repr_le {n : ℕ} (f : PolydiscHardySpace n) (k : Fin n → ℕ) :
    ‖(polydiscHardyBasis n).repr f k‖ ≤ ‖f‖ := by
  rw [← (polydiscHardyBasis n).repr.norm_map f]; exact lp.norm_apply_le_norm two_ne_zero _ k

/-- `PolydiscHardySpace n` is separable for every dimension `n : ℕ`. -/
instance instSeparableSpacePolydiscHardySpace (n : ℕ) : SeparableSpace (PolydiscHardySpace n) := by
  have : SeparableSpace (lp (fun _ : Fin n → ℕ ↦ ℂ) 2) :=
    lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  exact (polydiscHardyBasis n).repr.symm.toHomeomorph.isQuotientMap.separableSpace

/-- For `1 ≤ n`, `PolydiscHardySpace n` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_polydiscHardySpace {n : ℕ} (hn : 1 ≤ n) :
    ¬ FiniteDimensional ℂ (PolydiscHardySpace n) := fun _ ↦ by
  classical
  have hinj : Function.Injective (fun m : ℕ ↦ Pi.single (M := fun _ : Fin n ↦ ℕ) ⟨0, hn⟩ m) :=
    fun _ _ hab ↦ by simpa [Pi.single_eq_same] using congr_fun hab ⟨0, hn⟩
  have : Infinite (Fin n → ℕ) := Infinite.of_injective _ hinj
  exact Module.Finite.not_linearIndependent_of_infinite _
    (polydiscHardyBasis n).orthonormal.linearIndependent

/-! ### Section 2: Disk Function, Reproducing Kernels, Radial Limits & `PolydiscHardy 2 n` -/

/-- The holomorphic function on `unitPolydisc n` determined by `f : PolydiscHardySpace n`,
normalized to `0` outside `unitPolydisc n`. -/
def PolydiscHardySpace.diskFunction {n : ℕ} (f : PolydiscHardySpace n) (z : Fin n → ℂ) : ℂ :=
  if z ∈ unitPolydisc n then
    ∑' k : Fin n → ℕ, (polydiscHardyBasis n).repr f k * ∏ i : Fin n, z i ^ k i
  else 0

/-- Definitional unfolding of `PolydiscHardySpace.diskFunction`. -/
theorem PolydiscHardySpace.diskFunction_def {n : ℕ} (f : PolydiscHardySpace n) (z : Fin n → ℂ) :
    f.diskFunction z =
      if z ∈ unitPolydisc n then
        ∑' k : Fin n → ℕ, (polydiscHardyBasis n).repr f k * ∏ i : Fin n, z i ^ k i
      else 0 := by
  rfl

@[simp, grind =]
theorem PolydiscHardySpace.diskFunction_apply_of_mem {n : ℕ} (f : PolydiscHardySpace n)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    f.diskFunction z =
      ∑' k : Fin n → ℕ, (polydiscHardyBasis n).repr f k * ∏ i : Fin n, z i ^ k i :=
  ite_eq_left hz

@[simp, grind =]
theorem PolydiscHardySpace.diskFunction_apply_of_notMem {n : ℕ} (f : PolydiscHardySpace n)
    {z : Fin n → ℂ} (hz : z ∉ unitPolydisc n) : f.diskFunction z = 0 :=
  ite_eq_right hz

/-- Absolute summability of the Taylor series of `f.diskFunction` at any `z ∈ unitPolydisc n`. -/
theorem PolydiscHardySpace.summable_norm_repr_mul_prod_pow {n : ℕ} (f : PolydiscHardySpace n)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    Summable fun k : Fin n → ℕ ↦ ‖(polydiscHardyBasis n).repr f k * ∏ i : Fin n, z i ^ k i‖ := by
  have hgeom : Summable fun k : Fin n → ℕ ↦ ∏ i : Fin n, ‖z i‖ ^ k i :=
    (TauCeti.hasSum_prod_geometric_of_norm_lt_one fun i ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact mem_unitPolydisc_iff.mp hz i).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hgeom.mul_left ‖f‖)
  rw [norm_mul, norm_prod]
  exact mul_le_mul (f.norm_repr_le k) (le_of_eq <| Finset.prod_congr rfl fun i _ ↦ norm_pow _ _)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg f)

/-- `HasSum` expansion of `f.diskFunction z` for `z ∈ unitPolydisc n`. -/
theorem PolydiscHardySpace.hasSum_diskFunction {n : ℕ} (f : PolydiscHardySpace n)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    HasSum (fun k : Fin n → ℕ ↦ (polydiscHardyBasis n).repr f k * ∏ i : Fin n, z i ^ k i)
      (f.diskFunction z) := by
  rw [f.diskFunction_apply_of_mem hz]; exact (f.summable_norm_repr_mul_prod_pow hz).of_norm.hasSum

@[simp↓]
theorem PolydiscHardySpace.diskFunction_polydiscHardyBasis {n : ℕ} (k : Fin n → ℕ)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    (polydiscHardyBasis n k).diskFunction z = ∏ i : Fin n, z i ^ k i := by
  rw [diskFunction_apply_of_mem _ hz, tsum_eq_single k fun m hm ↦ by
    rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_of_ne hm, zero_mul]]
  rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_same, one_mul]

/-- The disk function of `f : PolydiscHardySpace n` is complex-analytic on `unitPolydisc n`. -/
theorem PolydiscHardySpace.analyticOnNhd_diskFunction {n : ℕ} (f : PolydiscHardySpace n) :
    AnalyticOnNhd ℂ f.diskFunction (unitPolydisc n) := by
  have hbound : ∀ k : Fin n → ℕ,
      ‖(∏ i : Fin n, (1 : ℂ) ^ k i) • (polydiscHardyBasis n).repr f k‖ ≤ ‖f‖ :=
    fun k ↦ by simpa using f.norm_repr_le k
  have hana := Complex.analyticOnNhd_monomial_tsum_of_norm_smul_le hbound
  have hset : (Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : ℂ) ‖(1 : ℂ)‖) = unitPolydisc n := by
    ext z; simp [mem_unitPolydisc_iff]
  rw [hset] at hana
  exact hana.congr (isOpen_unitPolydisc n) fun z hz ↦ by
    rw [f.diskFunction_apply_of_mem hz]; exact tsum_congr fun k ↦ by rw [smul_eq_mul, mul_comm]

/-- The disk function of `f : PolydiscHardySpace n` is holomorphic on `unitPolydisc n`. -/
theorem PolydiscHardySpace.differentiableOn_diskFunction {n : ℕ} (f : PolydiscHardySpace n) :
    DifferentiableOn ℂ f.diskFunction (unitPolydisc n) :=
  f.analyticOnNhd_diskFunction.differentiableOn

private lemma hasSum_norm_sq_conj_monomial {n : ℕ} (z : unitPolydisc n) :
    HasSum (fun k : Fin n → ℕ ↦ ‖∏ i : Fin n, (conj (z.1 i)) ^ k i‖ ^ 2)
      (∏ i : Fin n, (1 - ‖z.1 i‖ ^ 2)⁻¹) := by
  refine (TauCeti.hasSum_prod_geometric_of_norm_lt_one fun i ↦ ?_).congr_fun fun k ↦ ?_
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (z.1 i), mem_unitPolydisc_iff.mp z.2 i]
  · rw [norm_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [norm_pow, RCLike.norm_conj, ← pow_mul, ← pow_mul, mul_comm]

private def kernelSeq {n : ℕ} (z : unitPolydisc n) : lp (fun _ : Fin n → ℕ ↦ ℂ) 2 :=
  ⟨fun k ↦ ∏ i : Fin n, (conj (z.1 i)) ^ k i,
    memℓp_gen <| by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (hasSum_norm_sq_conj_monomial z).summable⟩

/-- The Szegő reproducing kernel of `PolydiscHardySpace n` at `z : unitPolydisc n`. -/
def polydiscReproducingKernel {n : ℕ} (z : unitPolydisc n) : PolydiscHardySpace n :=
  (polydiscHardyBasis n).repr.symm (kernelSeq z)

/-- Coordinates of `polydiscReproducingKernel` in `polydiscHardyBasis n`. -/
theorem polydiscReproducingKernel_def {n : ℕ} (z : unitPolydisc n) (k : Fin n → ℕ) :
    (polydiscHardyBasis n).repr (polydiscReproducingKernel z) k =
      ∏ i : Fin n, (conj (z.1 i)) ^ k i := by
  simp [polydiscReproducingKernel, kernelSeq]

@[simp, grind =]
theorem polydiscHardyBasis_repr_polydiscReproducingKernel {n : ℕ} (z : unitPolydisc n)
    (k : Fin n → ℕ) :
    (polydiscHardyBasis n).repr (polydiscReproducingKernel z) k =
      ∏ i : Fin n, (conj (z.1 i)) ^ k i :=
  polydiscReproducingKernel_def z k

/-- Pairing against `polydiscReproducingKernel z` evaluates `f.diskFunction` at `z.1`. -/
@[simp↓, grind =]
theorem inner_polydiscReproducingKernel {n : ℕ} (z : unitPolydisc n) (f : PolydiscHardySpace n) :
    ⟪polydiscReproducingKernel z, f⟫_ℂ = f.diskFunction z.1 := by
  rw [← (polydiscHardyBasis n).repr.inner_map_map, lp.inner_eq_tsum,
    f.diskFunction_apply_of_mem z.2]
  refine tsum_congr fun k ↦ ?_
  rw [polydiscHardyBasis_repr_polydiscReproducingKernel, RCLike.inner_apply, map_prod]
  have hconj : (∏ i : Fin n, conj (conj (z.1 i) ^ k i)) = ∏ i : Fin n, z.1 i ^ k i :=
    Finset.prod_congr rfl fun i _ ↦ by rw [← map_pow, conj_conj]
  rw [hconj, mul_comm]

@[simp]
theorem PolydiscHardySpace.diskFunction_zero {n : ℕ} (z : Fin n → ℂ) :
    (0 : PolydiscHardySpace n).diskFunction z = 0 := by
  by_cases hz : z ∈ unitPolydisc n
  · rw [← inner_polydiscReproducingKernel ⟨z, hz⟩, inner_zero_right]
  · exact diskFunction_apply_of_notMem 0 hz

@[simp]
theorem PolydiscHardySpace.diskFunction_add {n : ℕ} (f g : PolydiscHardySpace n) (z : Fin n → ℂ) :
    (f + g).diskFunction z = f.diskFunction z + g.diskFunction z := by
  by_cases hz : z ∈ unitPolydisc n
  · simp only [← inner_polydiscReproducingKernel ⟨z, hz⟩, inner_add_right]
  · simp [hz]

@[simp]
theorem PolydiscHardySpace.diskFunction_smul {n : ℕ} (c : ℂ) (f : PolydiscHardySpace n)
    (z : Fin n → ℂ) : (c • f).diskFunction z = c * f.diskFunction z := by
  by_cases hz : z ∈ unitPolydisc n
  · rw [← inner_polydiscReproducingKernel ⟨z, hz⟩,
      inner_smul_right (𝕜 := ℂ) (E := PolydiscHardySpace n), inner_polydiscReproducingKernel]
  · simp [hz]

@[simp]
theorem PolydiscHardySpace.diskFunction_sub {n : ℕ} (f g : PolydiscHardySpace n) (z : Fin n → ℂ) :
    (f - g).diskFunction z = f.diskFunction z - g.diskFunction z := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g, diskFunction_add, diskFunction_smul, neg_one_mul,
    sub_eq_add_neg]

/-- Squared norm of `polydiscReproducingKernel z`. -/
theorem norm_polydiscReproducingKernel_sq {n : ℕ} (z : unitPolydisc n) :
    ‖polydiscReproducingKernel z‖ ^ 2 = ∏ i : Fin n, (1 - ‖z.1 i‖ ^ 2)⁻¹ := by
  rw [← (polydiscHardyBasis n).repr.norm_map (polydiscReproducingKernel z),
    polydiscReproducingKernel, LinearIsometryEquiv.apply_symm_apply]
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (kernelSeq z)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h.trans (hasSum_norm_sq_conj_monomial z).tsum_eq

/-- Norm of `polydiscReproducingKernel z`. -/
theorem norm_polydiscReproducingKernel {n : ℕ} (z : unitPolydisc n) :
    ‖polydiscReproducingKernel z‖ = (√(∏ i : Fin n, (1 - ‖z.1 i‖ ^ 2)))⁻¹ := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_polydiscReproducingKernel_sq, Finset.prod_inv_distrib,
    Real.sqrt_inv]

/-- Every reproducing kernel `polydiscReproducingKernel z` is nonzero. -/
@[simp]
theorem polydiscReproducingKernel_ne_zero {n : ℕ} (z : unitPolydisc n) :
    polydiscReproducingKernel z ≠ 0 := by
  have hpos : 0 < ∏ i : Fin n, (1 - ‖z.1 i‖ ^ 2) :=
    Finset.prod_pos fun i _ ↦ by nlinarith [norm_nonneg (z.1 i), mem_unitPolydisc_iff.mp z.2 i]
  rw [← norm_pos_iff, norm_polydiscReproducingKernel]
  exact inv_pos.mpr (Real.sqrt_pos.mpr hpos)

/-- Pointwise Cauchy-Schwarz bound for `f.diskFunction z` on `unitPolydisc n`. -/
theorem PolydiscHardySpace.norm_diskFunction_le {n : ℕ} (f : PolydiscHardySpace n)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    ‖f.diskFunction z‖ ≤ ‖f‖ / √(∏ i : Fin n, (1 - ‖z i‖ ^ 2)) := by
  rw [← inner_polydiscReproducingKernel ⟨z, hz⟩]
  exact (norm_inner_le_norm _ _).trans_eq <| by
    rw [norm_polydiscReproducingKernel, div_eq_mul_inv, mul_comm]

/-! ### Isometric Equivalence `PolydiscHardy 2 n ≃ₗᵢ[ℂ] PolydiscHardySpace n` & Radial Limits -/

/-- Canonical `Fact (0 < (2 : ℝ))` instance for `PolydiscHardy 2 n`. -/
scoped instance instFactZeroLtTwoReal : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩

private lemma mFourier_natCast_mul_prod_pow {n : ℕ} (r : Fin n → ℝ)
    (θ : UnitAddTorus (Fin n)) (k : Fin n → ℕ) :
    (∏ i : Fin n, (r i : ℂ) ^ k i) * mFourier (fun i ↦ (k i : ℤ)) θ =
      ∏ i : Fin n, polydiscRadialPoint r θ i ^ k i := by
  rw [mFourier, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [polydiscRadialPoint_apply, mul_pow, fourier_apply, fourier_apply, natCast_zsmul,
      AddCircle.toCircle_nsmul, Circle.coe_pow, one_zsmul]

private def radialContMap {n : ℕ} (f : PolydiscHardySpace n) (r : Fin n → ℝ)
    (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) : C(UnitAddTorus (Fin n), ℂ) :=
  ⟨fun θ ↦ f.diskFunction (polydiscRadialPoint r θ),
    f.differentiableOn_diskFunction.continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
      (polydiscRadialPoint_mem_unitPolydisc hr)⟩

private lemma hasSum_radialContMap {n : ℕ} (f : PolydiscHardySpace n) {r : Fin n → ℝ}
    (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun k : Fin n → ℕ ↦
      ((polydiscHardyBasis n).repr f k * ∏ i : Fin n, (r i : ℂ) ^ k i) •
        mFourier (fun i ↦ (k i : ℤ))) (radialContMap f r hr) := by
  have hz : (fun i : Fin n ↦ (r i : ℂ)) ∈ unitPolydisc n := mem_unitPolydisc_iff.mpr fun i ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (hr i).1]; exact (hr i).2
  have hmaj : Summable fun k : Fin n → ℕ ↦
      ‖((polydiscHardyBasis n).repr f k * ∏ i : Fin n, (r i : ℂ) ^ k i) •
        mFourier (fun i ↦ (k i : ℤ))‖ :=
    (f.summable_norm_repr_mul_prod_pow hz).congr fun k ↦ by rw [norm_smul, mFourier_norm, mul_one]
  have heq : (∑' k : Fin n → ℕ,
      ((polydiscHardyBasis n).repr f k * ∏ i : Fin n, (r i : ℂ) ^ k i) •
        mFourier (fun i ↦ (k i : ℤ))) = radialContMap f r hr := by
    ext θ
    refine (ContinuousMap.tsum_apply hmaj.of_norm θ).symm.trans ?_
    rw [radialContMap, ContinuousMap.coe_mk,
      f.diskFunction_apply_of_mem (polydiscRadialPoint_mem_unitPolydisc hr θ)]
    exact tsum_congr fun k ↦ by
      rw [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, mFourier_natCast_mul_prod_pow]
  exact heq ▸ hmaj.of_norm.hasSum

private lemma mFourierBasis_repr_toLp_of_hasSum {n : ℕ} {c : (Fin n → ℕ) → ℂ}
    {g : C(UnitAddTorus (Fin n), ℂ)}
    (hs : HasSum (fun k : Fin n → ℕ ↦ c k • mFourier (fun i ↦ (k i : ℤ))) g)
    (k : Fin n → ℕ) :
    mFourierBasis.repr (ContinuousMap.toLp 2 (torusHaar n) ℂ g) (fun i ↦ (k i : ℤ)) = c k := by
  rw [HilbertBasis.repr_apply_apply, ← innerSL_apply_apply ℂ]
  have hs_in := (innerSL ℂ (mFourierBasis (fun i ↦ (k i : ℤ)))).hasSum
    ((ContinuousMap.toLp 2 (torusHaar n) ℂ).hasSum hs)
  rw [← hs_in.tsum_eq, tsum_eq_single k fun m hm ↦ by
    have hne : (fun i : Fin n ↦ (k i : ℤ)) ≠ fun i ↦ (m i : ℤ) := fun h ↦
      hm (funext fun i ↦ Int.ofNat.inj (congr_fun h i)).symm
    have hmode : ContinuousMap.toLp 2 (torusHaar n) ℂ (mFourier fun i ↦ (m i : ℤ)) =
        mFourierBasis (fun i ↦ (m i : ℤ)) := by rw [coe_mFourierBasis]; rfl
    rw [innerSL_apply_apply, map_smul, hmode, inner_smul_right (𝕜 := ℂ),
      (orthonormal_iff_ite.mp mFourierBasis.orthonormal _ _).trans (ite_eq_right hne), mul_zero]]
  have hmode : ContinuousMap.toLp 2 (torusHaar n) ℂ (mFourier fun i ↦ (k i : ℤ)) =
      mFourierBasis (fun i ↦ (k i : ℤ)) := by rw [coe_mFourierBasis]; rfl
  rw [innerSL_apply_apply, map_smul, hmode, inner_smul_right (𝕜 := ℂ),
    inner_self_eq_one_of_norm_eq_one (mFourierBasis.orthonormal.1 _), mul_one]

private lemma toLp_mem_polydiscHardySubmodule_of_hasSum {n : ℕ} {c : (Fin n → ℕ) → ℂ}
    {g : C(UnitAddTorus (Fin n), ℂ)}
    (hs : HasSum (fun k : Fin n → ℕ ↦ c k • mFourier (fun i ↦ (k i : ℤ))) g) :
    ContinuousMap.toLp 2 (torusHaar n) ℂ g ∈ polydiscHardySubmodule n := by
  rw [mem_polydiscHardySubmodule_iff]
  rintro m ⟨i, hi⟩
  have hs_in := (innerSL ℂ (mFourierBasis m)).hasSum
    ((ContinuousMap.toLp 2 (torusHaar n) ℂ).hasSum hs)
  rw [← mFourierBasis_repr, HilbertBasis.repr_apply_apply, ← innerSL_apply_apply ℂ, ← hs_in.tsum_eq]
  have hzero (k : Fin n → ℕ) :
      innerSL ℂ (mFourierBasis m)
        (ContinuousMap.toLp 2 (torusHaar n) ℂ (c k • mFourier fun j ↦ (k j : ℤ))) = 0 := by
    have hne : m ≠ fun j : Fin n ↦ (k j : ℤ) := fun h ↦ by have := congr_fun h i; omega
    have hmode : ContinuousMap.toLp 2 (torusHaar n) ℂ (mFourier fun j ↦ (k j : ℤ)) =
        mFourierBasis (fun j ↦ (k j : ℤ)) := by rw [coe_mFourierBasis]; rfl
    rw [innerSL_apply_apply, map_smul, hmode, inner_smul_right (𝕜 := ℂ),
      (orthonormal_iff_ite.mp mFourierBasis.orthonormal m _).trans (ite_eq_right hne), mul_zero]
  simp_rw [hzero, tsum_zero]

private lemma polydiscRadialMean_eq_norm_toLp_sq {n : ℕ} {g : (Fin n → ℂ) → ℂ} {r : Fin n → ℝ}
    (hg : Continuous fun θ : UnitAddTorus (Fin n) ↦ g (polydiscRadialPoint r θ)) :
    polydiscRadialMean 2 g r =
      ‖ContinuousMap.toLp 2 (torusHaar n) ℂ ⟨fun θ ↦ g (polydiscRadialPoint r θ), hg⟩‖ ^ 2 := by
  let g_lp := ContinuousMap.toLp 2 (torusHaar n) ℂ ⟨fun θ ↦ g (polydiscRadialPoint r θ), hg⟩
  have hint : ∫ θ, ‖g (polydiscRadialPoint r θ)‖ ^ (2 : ℝ) ∂torusHaar n =
      ∫ θ, ‖g_lp θ‖ ^ 2 ∂torusHaar n := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (torusHaar n)
      ⟨fun θ ↦ g (polydiscRadialPoint r θ), hg⟩] with θ hθ
    dsimp only [g_lp]; rw [Real.rpow_two, hθ, ContinuousMap.coe_mk]
  rw [polydiscRadialMean_def, ← torusHaar_eq_polydiscTorusMeasure n, hint,
    Lp.integral_norm_sq_eq_norm_sq g_lp]

private lemma polydiscRadialMean_diskFunction_le {n : ℕ} (f : PolydiscHardySpace n)
    {r : Fin n → ℝ} (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) :
    polydiscRadialMean 2 f.diskFunction r ≤ ‖f‖ ^ 2 := by
  rw [polydiscRadialMean_eq_norm_toLp_sq (radialContMap f r hr).continuous]
  let u : PolydiscHardySpace n :=
    ⟨ContinuousMap.toLp 2 (torusHaar n) ℂ (radialContMap f r hr),
      toLp_mem_polydiscHardySubmodule_of_hasSum (hasSum_radialContMap f hr)⟩
  change ‖(u : Lp ℂ 2 (torusHaar n))‖ ^ 2 ≤ ‖f‖ ^ 2
  rw [Submodule.norm_coe, ← (polydiscHardyBasis n).repr.norm_map u,
    ← (polydiscHardyBasis n).repr.norm_map f]
  have hu_repr (k : Fin n → ℕ) : (polydiscHardyBasis n).repr u k =
      (polydiscHardyBasis n).repr f k * ∏ i : Fin n, (r i : ℂ) ^ k i := by
    rw [polydiscHardyBasis_repr, Submodule.coe_mk (p := polydiscHardySubmodule n),
      ← mFourierBasis_repr]
    exact mFourierBasis_repr_toLp_of_hasSum (hasSum_radialContMap f hr) k
  have hnorm_u := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ((polydiscHardyBasis n).repr u)
  have hnorm_f := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ((polydiscHardyBasis n).repr f)
  have hsum_ru : Summable fun k : Fin n → ℕ ↦ ‖(polydiscHardyBasis n).repr u k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp ((polydiscHardyBasis n).repr u)).summable (by norm_num)
  have hsum_rf : Summable fun k : Fin n → ℕ ↦ ‖(polydiscHardyBasis n).repr f k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp ((polydiscHardyBasis n).repr f)).summable (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm_u hnorm_f
  rw [hnorm_u, hnorm_f]
  refine hsum_ru.tsum_le_tsum (fun k ↦ ?_) hsum_rf
  simp only [hu_repr, norm_mul, norm_prod, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (hr _).1, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr i).1 _)
      (Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (hr i).1 _)
        fun i _ ↦ pow_le_one₀ (hr i).1 (hr i).2.le))

/-- **Radial $L^2(\mathbb{T}^n)$ convergence.** As `r → 1⁻`, the radial torus restrictions
`θ ↦ f.diskFunction (polydiscRadialPoint (fun _ ↦ r) θ)` converge in `Lp ℂ 2 (torusHaar n)` to
`(f : Lp ℂ 2 (torusHaar n))`. -/
theorem PolydiscHardySpace.tendsto_radial_diskFunction_toLp {n : ℕ} (f : PolydiscHardySpace n) :
    Tendsto
      (fun r : ℝ ↦
        if hr : r ∈ Set.Ico (0 : ℝ) 1 then
          ContinuousMap.toLp 2 (torusHaar n) ℂ
            ⟨fun θ ↦ f.diskFunction (polydiscRadialPoint (fun _ ↦ r) θ),
              f.differentiableOn_diskFunction.continuousOn.comp_continuous
                (continuous_polydiscRadialPoint (fun _ ↦ r))
                (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr))⟩
        else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 (f : Lp ℂ 2 (torusHaar n))) := by
  have hev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Set.Ico (0 : ℝ) 1 :=
    eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ ⟨hr.1.le, hr.2⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto
      (fun r : ℝ ↦ ∑' k : Fin n → ℕ,
        ‖((r : ℂ) ^ (∑ i : Fin n, k i) - 1) * (polydiscHardyBasis n).repr f k‖ ^ 2)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hdom := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[<] (1 : ℝ))
      (f := fun r (k : Fin n → ℕ) ↦
        ‖((r : ℂ) ^ (∑ i : Fin n, k i) - 1) * (polydiscHardyBasis n).repr f k‖ ^ 2)
      (g := fun _ ↦ 0)
      (bound := fun k : Fin n → ℕ ↦ ‖(polydiscHardyBasis n).repr f k‖ ^ 2)
      (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp ((polydiscHardyBasis n).repr f)).summable (by norm_num))
      (fun k ↦ by
        have hc : Continuous fun r : ℝ ↦
            ‖((r : ℂ) ^ (∑ i : Fin n, k i) - 1) * (polydiscHardyBasis n).repr f k‖ ^ 2 := by
          fun_prop
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds)
      (by
        filter_upwards [hev] with r hr k
        rw [norm_pow, Real.norm_of_nonneg (norm_nonneg _), norm_mul, mul_pow]
        have h1 : ‖(r : ℂ) ^ (∑ i : Fin n, k i) - 1‖ ≤ 1 := by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hr.1 hr.2.le))]
          linarith [pow_nonneg hr.1 (∑ i : Fin n, k i)]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) h1))
    simpa only [tsum_zero] using hdom
  have hroot := hsq.sqrt; rw [Real.sqrt_zero] at hroot
  refine hroot.congr' ?_
  filter_upwards [hev] with r hr
  rw [dite_eq_left hr]
  let u : PolydiscHardySpace n :=
    ⟨ContinuousMap.toLp 2 (torusHaar n) ℂ (radialContMap f (fun _ ↦ r) (fun _ ↦ hr)),
      toLp_mem_polydiscHardySubmodule_of_hasSum (hasSum_radialContMap f (fun _ : Fin n ↦ hr))⟩
  have hu_repr (k : Fin n → ℕ) : (polydiscHardyBasis n).repr u k =
      (r : ℂ) ^ (∑ i : Fin n, k i) * (polydiscHardyBasis n).repr f k := by
    rw [polydiscHardyBasis_repr, Submodule.coe_mk (p := polydiscHardySubmodule n),
      ← mFourierBasis_repr,
      mFourierBasis_repr_toLp_of_hasSum (hasSum_radialContMap f (fun _ : Fin n ↦ hr)) k,
      Finset.prod_pow_eq_pow_sum, mul_comm]
  have hnorm_sub : ‖u - f‖ ^ 2 = ∑' k : Fin n → ℕ,
      ‖((r : ℂ) ^ (∑ i : Fin n, k i) - 1) * (polydiscHardyBasis n).repr f k‖ ^ 2 := by
    rw [← (polydiscHardyBasis n).repr.norm_map (u - f)]
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ((polydiscHardyBasis n).repr (u - f))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact h.trans (tsum_congr fun k ↦ by
      rw [map_sub, lp.coeFn_sub, Pi.sub_apply, hu_repr, sub_one_mul])
  rw [← hnorm_sub, Real.sqrt_sq (norm_nonneg _), ← Submodule.norm_coe (u - f)]
  rfl

private def ofBoundaryLM (n : ℕ) : PolydiscHardySpace n →ₗ[ℂ] PolydiscHardy 2 n where
  toFun f :=
    { toFun := f.diskFunction
      differentiableOn' := f.differentiableOn_diskFunction
      hardyBound' := (satisfiesPolydiscHardyBound_iff 2 n _).mpr
        ⟨‖f‖ ^ 2, fun _ hr ↦ polydiscRadialMean_diskFunction_le f hr⟩
      eq_zero_of_notMem' := fun _ hz ↦ f.diskFunction_apply_of_notMem hz }
  map_add' f g := PolydiscHardy.ext fun z _ ↦ f.diskFunction_add g z
  map_smul' c f := PolydiscHardy.ext fun z _ ↦ f.diskFunction_smul c z

private lemma norm_ofBoundaryLM {n : ℕ} (f : PolydiscHardySpace n) :
    ‖ofBoundaryLM n f‖ = ‖f‖ := by
  have hdiag := PolydiscHardy.tendsto_polydiscRadialMean_diag (ofBoundaryLM n f)
  rw [Real.rpow_two] at hdiag
  have hrad := (f.tendsto_radial_diskFunction_toLp).norm.pow 2
  rw [Submodule.norm_coe] at hrad
  have hev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Set.Ico (0 : ℝ) 1 :=
    eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ ⟨hr.1.le, hr.2⟩
  have hcongr : (fun r : ℝ ↦ polydiscRadialMean 2 (ofBoundaryLM n f) (fun _ ↦ r)) =ᶠ[𝓝[<] 1]
      fun r : ℝ ↦ ‖if hr : r ∈ Set.Ico (0 : ℝ) 1 then
        ContinuousMap.toLp 2 (torusHaar n) ℂ (radialContMap f (fun _ ↦ r) (fun _ ↦ hr))
      else 0‖ ^ 2 := by
    filter_upwards [hev] with r hr
    rw [dite_eq_left hr]
    exact polydiscRadialMean_eq_norm_toLp_sq (radialContMap f (fun _ ↦ r) (fun _ ↦ hr)).continuous
  have hsq : ‖ofBoundaryLM n f‖ ^ 2 = ‖f‖ ^ 2 :=
    tendsto_nhds_unique hdiag (hrad.congr' hcongr.symm)
  nlinarith [PolydiscHardy.norm_nonneg (ofBoundaryLM n f), norm_nonneg f]

private lemma memℓp_taylorCoeff_two {n : ℕ} (F : PolydiscHardy 2 n) :
    Memℓp (fun k : Fin n → ℕ ↦ PolydiscHardy.taylorCoeffCLM 2 n k F) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine summable_of_sum_le (c := ‖F‖ ^ 2) (fun _ ↦ sq_nonneg _) fun s ↦ ?_
  have hlim : Tendsto
      (fun r : ℝ ↦ ∑ k ∈ s, ‖PolydiscHardy.taylorCoeffCLM 2 n k F *
        (r : ℂ) ^ (∑ i : Fin n, k i)‖ ^ 2)
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ k ∈ s, ‖PolydiscHardy.taylorCoeffCLM 2 n k F‖ ^ 2)) := by
    have hc : Continuous fun r : ℝ ↦
        ∑ k ∈ s, ‖PolydiscHardy.taylorCoeffCLM 2 n k F * (r : ℂ) ^ (∑ i : Fin n, k i)‖ ^ 2 := by
      fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  set R : ℝ := (r + 1) / 2
  have hR0 : 0 < R := by dsimp [R]; linarith [hr.1]
  have hR1 : R < 1 := by dsimp [R]; linarith [hr.2]
  have hrR : r < R := by dsimp [R]; linarith [hr.2]
  set M : ℝ := (((1 + R) / (1 - R)) ^ n) ^ (1 / (2 : ℝ)) * ‖F‖
  have hsub : (Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) R) ⊆ unitPolydisc n :=
    fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦
      (by simpa [Metric.mem_closedBall] using hz i trivial : ‖z i‖ ≤ R).trans_lt hR1
  have hb : ∀ ζ ∈ Set.univ.pi (fun _ : Fin n ↦ Metric.sphere (0 : ℂ) R), ‖F ζ‖ ≤ M :=
    fun ζ hζ ↦ PolydiscHardy.norm_eval_le_of_le F hR0.le hR1 fun i ↦ by
      have hi := hζ i trivial; rw [mem_sphere_zero_iff_norm] at hi; exact hi.le
  have hcauchy (k : Fin n → ℕ) :
      ‖PolydiscHardy.taylorCoeffCLM 2 n k F‖ ≤ M * R⁻¹ ^ (∑ i : Fin n, k i) := by
    rw [PolydiscHardy.taylorCoeffCLM_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Complex.norm_holomorphicTaylorCoeff_le (isOpen_unitPolydisc n) F.differentiableOn
      (c := 0) (fun _ ↦ hR0) hsub hb k
  have hmaj : Summable fun k : Fin n → ℕ ↦
      ‖(PolydiscHardy.taylorCoeffCLM 2 n k F * (r : ℂ) ^ (∑ i : Fin n, k i)) •
        mFourier (fun i ↦ (k i : ℤ))‖ := by
    have hgeom : Summable fun k : Fin n → ℕ ↦ ∏ i : Fin n, (r / R) ^ k i :=
      (TauCeti.hasSum_prod_geometric_of_norm_lt_one fun _ ↦ by
        rw [Real.norm_of_nonneg (div_nonneg hr.1.le hR0.le)]
        exact (div_lt_one hR0).mpr hrR).summable
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hgeom.mul_left M)
    rw [norm_smul, mFourier_norm, mul_one, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le, Finset.prod_pow_eq_pow_sum, div_pow]
    calc
      ‖PolydiscHardy.taylorCoeffCLM 2 n k F‖ * r ^ (∑ i : Fin n, k i)
          ≤ (M * R⁻¹ ^ (∑ i : Fin n, k i)) * r ^ (∑ i : Fin n, k i) :=
        mul_le_mul_of_nonneg_right (hcauchy k) (pow_nonneg hr.1.le _)
      _ = M * (r ^ (∑ i : Fin n, k i) / R ^ (∑ i : Fin n, k i)) := by
        rw [inv_pow, div_eq_mul_inv]; ring
  let h_r : C(UnitAddTorus (Fin n), ℂ) :=
    ⟨fun θ ↦ F (polydiscRadialPoint (fun _ ↦ r) θ),
      F.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
        (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ ⟨hr.1.le, hr.2⟩)⟩
  have hsum_hr : HasSum (fun k : Fin n → ℕ ↦
      (PolydiscHardy.taylorCoeffCLM 2 n k F * (r : ℂ) ^ (∑ i : Fin n, k i)) •
        mFourier (fun i ↦ (k i : ℤ))) h_r := by
    have heq : (∑' k : Fin n → ℕ,
        (PolydiscHardy.taylorCoeffCLM 2 n k F * (r : ℂ) ^ (∑ i : Fin n, k i)) •
          mFourier (fun i ↦ (k i : ℤ))) = h_r := by
      ext θ
      refine (ContinuousMap.tsum_apply hmaj.of_norm θ).symm.trans ?_
      have hz_ball : polydiscRadialPoint (fun _ ↦ r) θ ∈
          Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : ℂ) R := fun i _ ↦ by
        rw [Metric.mem_ball, dist_zero_right, norm_polydiscRadialPoint_apply, abs_of_pos hr.1]
        exact hrR
      have hf_sum := Complex.hasSum_holomorphicTaylorCoeff (isOpen_unitPolydisc n)
        F.differentiableOn (c := (0 : Fin n → ℂ)) (fun _ ↦ hR0) hsub hz_ball
      refine (tsum_congr fun k ↦ ?_).trans hf_sum.tsum_eq
      rw [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum, mul_assoc,
        mFourier_natCast_mul_prod_pow, PolydiscHardy.taylorCoeffCLM_apply, smul_eq_mul, mul_comm]
      simp only [Pi.zero_apply, sub_zero]
    exact heq ▸ hmaj.of_norm.hasSum
  let h_lp := ContinuousMap.toLp 2 (torusHaar n) ℂ h_r
  have hinj : Function.Injective (fun k : Fin n → ℕ ↦ (fun i : Fin n ↦ (k i : ℤ))) :=
    fun _ _ h ↦ funext fun i ↦ Int.ofNat.inj (congr_fun h i)
  have hsum_hlp : Summable fun m : Fin n → ℤ ↦ ‖mFourierBasis.repr h_lp m‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (mFourierBasis.repr h_lp)).summable (by norm_num)
  calc
    (∑ k ∈ s, ‖PolydiscHardy.taylorCoeffCLM 2 n k F * (r : ℂ) ^ (∑ i : Fin n, k i)‖ ^ 2)
        = ∑ m ∈ s.map ⟨_, hinj⟩, ‖mFourierBasis.repr h_lp m‖ ^ 2 := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [Function.Embedding.coeFn_mk, mFourierBasis_repr_toLp_of_hasSum hsum_hr k]
    _ ≤ ∑' m : Fin n → ℤ, ‖mFourierBasis.repr h_lp m‖ ^ 2 :=
          hsum_hlp.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    _ = ‖h_lp‖ ^ 2 := by
          have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (mFourierBasis.repr h_lp)
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map]
            using h.symm
    _ = polydiscRadialMean 2 F (fun _ ↦ r) :=
          (polydiscRadialMean_eq_norm_toLp_sq h_r.continuous).symm
    _ ≤ ‖F‖ ^ 2 := by
          simpa only [Real.rpow_two] using
            PolydiscHardy.polydiscRadialMean_le_norm_rpow F fun _ ↦ ⟨hr.1.le, hr.2⟩

private def toBoundaryFun (n : ℕ) (F : PolydiscHardy 2 n) : PolydiscHardySpace n :=
  (polydiscHardyBasis n).repr.symm
    ⟨fun k ↦ PolydiscHardy.taylorCoeffCLM 2 n k F, memℓp_taylorCoeff_two F⟩

private lemma ofBoundaryLM_toBoundaryFun {n : ℕ} (F : PolydiscHardy 2 n) :
    ofBoundaryLM n (toBoundaryFun n F) = F := by
  ext z hz
  change (toBoundaryFun n F).diskFunction z = F z
  rw [PolydiscHardySpace.diskFunction_apply_of_mem _ hz]
  have hzi : ∀ i : Fin n, ‖z i‖ < 1 := mem_unitPolydisc_iff.mp hz
  have hR_ex : ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ i : Fin n, ‖z i‖ < R := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1 / 2, by norm_num, by norm_num, fun i ↦ Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let t₀ : ℝ := Finset.univ.sup' hne (fun i ↦ ‖z i‖)
      have ht₀0 : 0 ≤ t₀ := (norm_nonneg (z ⟨0, hn⟩)).trans
        (Finset.le_sup' (f := fun i ↦ ‖z i‖) (Finset.mem_univ ⟨0, hn⟩))
      have ht₀1 : t₀ < 1 := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ hzi i
      exact ⟨(t₀ + 1) / 2, by linarith, by linarith, fun i ↦
        lt_of_le_of_lt (Finset.le_sup' (f := fun i ↦ ‖z i‖) (Finset.mem_univ i)) (by linarith)⟩
  obtain ⟨R, hR0, hR1, hzR⟩ := hR_ex
  have hsub : (Set.univ.pi fun _ : Fin n ↦ Metric.closedBall (0 : ℂ) R) ⊆ unitPolydisc n :=
    fun w hw ↦ mem_unitPolydisc_iff.mpr fun i ↦
      (by simpa [Metric.mem_closedBall] using hw i trivial : ‖w i‖ ≤ R).trans_lt hR1
  have hz_ball : z ∈ Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : ℂ) R := fun i _ ↦ by
    simpa [Metric.mem_ball] using hzR i
  have hf_sum := Complex.hasSum_holomorphicTaylorCoeff (isOpen_unitPolydisc n)
    F.differentiableOn (c := (0 : Fin n → ℂ)) (fun _ ↦ hR0) hsub hz_ball
  exact (tsum_congr fun k ↦ by
    simp [toBoundaryFun, PolydiscHardy.taylorCoeffCLM_apply, mul_comm]).trans hf_sum.tsum_eq

private lemma toBoundaryFun_ofBoundaryLM {n : ℕ} (f : PolydiscHardySpace n) :
    toBoundaryFun n (ofBoundaryLM n f) = f := by
  have hinj : Function.Injective (ofBoundaryLM n) := fun x y hxy ↦ by
    have h0 : ‖ofBoundaryLM n (x - y)‖ = 0 := by
      rw [map_sub, hxy, sub_self, PolydiscHardy.norm_zero]
    rwa [norm_ofBoundaryLM, norm_eq_zero, sub_eq_zero] at h0
  exact hinj (ofBoundaryLM_toBoundaryFun (ofBoundaryLM n f))

private lemma polydiscHardyTwo_uniformity_dist (n : ℕ) :
    𝓤 (PolydiscHardy 2 n) =
      ⨅ ε > 0, 𝓟 {q : PolydiscHardy 2 n × PolydiscHardy 2 n | ‖q.1 - q.2‖ < ε} := by
  have hrhs :
      (⨅ ε > 0, 𝓟 {q : PolydiscHardy 2 n × PolydiscHardy 2 n | ‖q.1 - q.2‖ < ε}).HasBasis
        (fun ε : ℝ ↦ 0 < ε)
        (fun ε ↦ {q : PolydiscHardy 2 n × PolydiscHardy 2 n | ‖q.1 - q.2‖ < ε}) :=
    Filter.hasBasis_biInf_principal'
      (fun ε₁ hε₁ ε₂ hε₂ ↦ ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
        fun _ h ↦ lt_of_lt_of_le (mem_ofPred.mp h) (min_le_left _ _),
        fun _ h ↦ lt_of_lt_of_le (mem_ofPred.mp h) (min_le_right _ _)⟩)
      ⟨1, zero_lt_one⟩
  ext s; rw [PolydiscHardy.uniformity_hasBasis.mem_iff, hrhs.mem_iff]

private lemma polydiscHardyTwo_cobounded_sets (n : ℕ) :
    (Bornology.cobounded (PolydiscHardy 2 n)).sets =
      {s : Set (PolydiscHardy 2 n) | ∃ C : ℝ, ∀ f ∈ sᶜ, ∀ g ∈ sᶜ, ‖f - g‖ ≤ C} := by
  ext s; change s ∈ Bornology.cobounded (PolydiscHardy 2 n) ↔ _
  rw [← Bornology.isCobounded_def, ← Bornology.isBounded_compl_iff, PolydiscHardy.isBounded_iff]
  rfl

/-- Normed additive commutative group structure on `PolydiscHardy 2 n`, compatible with its
pre-existing `AddCommGroup`, `Norm`, `UniformSpace`, and `Bornology` instances. -/
scoped instance instNormedAddCommGroupPolydiscHardyTwo (n : ℕ) :
    NormedAddCommGroup (PolydiscHardy 2 n) where
  toAddCommGroup := PolydiscHardy.instAddCommGroup
  norm := Norm.norm
  dist f g := ‖f - g‖
  dist_self f := by rw [sub_self, PolydiscHardy.norm_zero]
  dist_comm f g := PolydiscHardy.norm_sub_rev f g
  dist_triangle f g h := by
    have hEq : f - h = (f - g) + (g - h) := by abel
    rw [hEq, ← ofBoundaryLM_toBoundaryFun (f - g), ← ofBoundaryLM_toBoundaryFun (g - h),
      ← map_add, norm_ofBoundaryLM, norm_ofBoundaryLM, norm_ofBoundaryLM]
    exact norm_add_le _ _
  dist_eq x y := by
    change ‖x - y‖ = ‖-x + y‖
    rw [show -x + y = y - x by abel, PolydiscHardy.norm_sub_rev]
  eq_of_dist_eq_zero h := sub_eq_zero.mp (PolydiscHardy.norm_eq_zero.mp h)
  toUniformSpace := PolydiscHardy.instUniformSpace
  uniformity_dist := by exact polydiscHardyTwo_uniformity_dist n
  toBornology := PolydiscHardy.instBornology
  cobounded_sets := by exact polydiscHardyTwo_cobounded_sets n

/-- Complex normed space structure on `PolydiscHardy 2 n`. -/
scoped instance instNormedSpacePolydiscHardyTwo (n : ℕ) : NormedSpace ℂ (PolydiscHardy 2 n) where
  norm_smul_le c f := (PolydiscHardy.norm_smul c f).le

/-- Canonical linear isometric equivalence between `PolydiscHardy 2 n` and
`PolydiscHardySpace n`. -/
def polydiscHardyEquivBoundary (n : ℕ) : PolydiscHardy 2 n ≃ₗᵢ[ℂ] PolydiscHardySpace n :=
  LinearIsometryEquiv.symm
    { toLinearEquiv := LinearEquiv.ofBijective (ofBoundaryLM n)
        ⟨fun x y h ↦ by simpa [toBoundaryFun_ofBoundaryLM] using congrArg (toBoundaryFun n) h,
         fun F ↦ ⟨toBoundaryFun n F, ofBoundaryLM_toBoundaryFun F⟩⟩
      norm_map' := norm_ofBoundaryLM }

/-- Coordinate formula characterizing `polydiscHardyEquivBoundary` in `polydiscHardyBasis n`. -/
theorem polydiscHardyEquivBoundary_def {n : ℕ} (F : PolydiscHardy 2 n) (k : Fin n → ℕ) :
    (polydiscHardyBasis n).repr (polydiscHardyEquivBoundary n F) k =
      PolydiscHardy.taylorCoeffCLM 2 n k F := by
  have h : ofBoundaryLM n (polydiscHardyEquivBoundary n F) = F :=
    (polydiscHardyEquivBoundary n).symm_apply_apply F
  have h2 := congrArg (toBoundaryFun n) h
  rw [toBoundaryFun_ofBoundaryLM] at h2
  rw [h2]; simp [toBoundaryFun]

@[simp]
theorem polydiscHardyBasis_repr_polydiscHardyEquivBoundary {n : ℕ} (F : PolydiscHardy 2 n)
    (k : Fin n → ℕ) :
    (polydiscHardyBasis n).repr (polydiscHardyEquivBoundary n F) k =
      PolydiscHardy.taylorCoeffCLM 2 n k F :=
  polydiscHardyEquivBoundary_def F k

@[simp, grind =]
theorem coe_polydiscHardyEquivBoundary_symm {n : ℕ} (f : PolydiscHardySpace n) (z : Fin n → ℂ) :
    (polydiscHardyEquivBoundary n).symm f z = f.diskFunction z := by
  have h : (polydiscHardyEquivBoundary n).symm f = ofBoundaryLM n f := by
    simp only [polydiscHardyEquivBoundary, LinearIsometryEquiv.symm_symm]
    exact (rfl)
  rw [h]; exact (rfl)

/-- `polydiscHardyEquivBoundary n` sends `F : PolydiscHardy 2 n` to the unique boundary function
whose holomorphic `diskFunction` equals `F`. -/
@[simp, grind =]
theorem diskFunction_polydiscHardyEquivBoundary {n : ℕ} (F : PolydiscHardy 2 n) :
    (polydiscHardyEquivBoundary n F).diskFunction = F := by
  ext z
  rw [← coe_polydiscHardyEquivBoundary_symm, LinearIsometryEquiv.symm_apply_apply]

/-- Two elements of `PolydiscHardySpace n` are equal if and only if their `diskFunction`s agree on
`unitPolydisc n`. -/
theorem PolydiscHardySpace.ext_diskFunction {n : ℕ} {f g : PolydiscHardySpace n}
    (h : ∀ z ∈ unitPolydisc n, f.diskFunction z = g.diskFunction z) : f = g :=
  (polydiscHardyEquivBoundary n).symm.injective (PolydiscHardy.ext fun z hz ↦ by
    rw [coe_polydiscHardyEquivBoundary_symm, coe_polydiscHardyEquivBoundary_symm, h z hz])

/-- The reproducing kernels `{polydiscReproducingKernel z | z : unitPolydisc n}` are linearly
independent over `ℂ`. -/
theorem linearIndependent_polydiscReproducingKernel (n : ℕ) :
    LinearIndependent ℂ (polydiscReproducingKernel (n := n)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc z₀ hz₀
  have hdiff (z : unitPolydisc n) : z ∈ s.erase z₀ → ∃ i : Fin n, z.1 i ≠ z₀.1 i := fun hz ↦
    Function.ne_iff.mp (Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hz))
  let idx (z : unitPolydisc n) (w : Fin n → ℂ) : ℂ :=
    if hz : z ∈ s.erase z₀ then w (Classical.choose (hdiff z hz)) -
      z.1 (Classical.choose (hdiff z hz)) else 1
  have hcont_idx (z : unitPolydisc n) : Differentiable ℂ (idx z) := by
    dsimp only [idx]
    split_ifs with hz
    · exact (differentiable_apply _).sub (differentiable_const _)
    · exact differentiable_const 1
  let g : (Fin n → ℂ) → ℂ := fun w ↦ ∏ z ∈ s.erase z₀, idx z w
  have hg_diff : Differentiable ℂ g := by
    dsimp only [g]
    induction (s.erase z₀) using Finset.induction_on with
    | empty => simp
    | insert a t hat ih => simp_rw [Finset.prod_insert hat]; exact (hcont_idx a).mul ih
  have hg_bound : ∀ w ∈ unitPolydisc n, ‖g w‖ ≤ (2 : ℝ) ^ (s.erase z₀).card := fun w hw ↦ by
    dsimp only [g]
    rw [norm_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun z hz ↦ ?_
    dsimp only [idx]; rw [dite_eq_left hz]
    exact (norm_sub_le _ _).trans <| by
      linarith [mem_unitPolydisc_iff.mp hw (Classical.choose (hdiff z hz)),
        mem_unitPolydisc_iff.mp z.2 (Classical.choose (hdiff z hz))]
  let F : PolydiscHardy 2 n := PolydiscHardy.mkOfDifferentiableOn g hg_diff.differentiableOn
    ((satisfiesPolydiscHardyBound_iff 2 n g).mpr
      ⟨((2 : ℝ) ^ (s.erase z₀).card) ^ (2 : ℝ), fun r hr ↦ by
        rw [polydiscRadialMean_def]
        refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
          Real.rpow_nonneg (norm_nonneg _) _) (integrable_const _)
          (Eventually.of_forall fun θ ↦ Real.rpow_le_rpow (norm_nonneg _)
            (hg_bound _ (polydiscRadialPoint_mem_unitPolydisc hr θ)) two_pos.le)).trans_eq ?_
        rw [integral_const, probReal_univ, one_smul]⟩)
  let f : PolydiscHardySpace n := polydiscHardyEquivBoundary n F
  have hf_val (w : unitPolydisc n) : f.diskFunction w.1 = g w.1 := by
    rw [diskFunction_polydiscHardyEquivBoundary, PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _
      w.2]
  have hpair : ⟪∑ z ∈ s, c z • polydiscReproducingKernel z, f⟫_ℂ = 0 := by rw [hc, inner_zero_left]
  rw [sum_inner, Finset.sum_eq_single z₀ (fun z hzs hne ↦ by
      have hz_er : z ∈ s.erase z₀ := Finset.mem_erase.mpr ⟨hne, hzs⟩
      have hgz : g z.1 = 0 := Finset.prod_eq_zero hz_er (by
        dsimp only [idx]; rw [dite_eq_left hz_er, sub_self])
      rw [inner_smul_left (𝕜 := ℂ) (E := PolydiscHardySpace n), inner_polydiscReproducingKernel,
        hf_val z, hgz, mul_zero])
    (fun h ↦ (h hz₀).elim),
    inner_smul_left (𝕜 := ℂ) (E := PolydiscHardySpace n), inner_polydiscReproducingKernel,
    hf_val z₀] at hpair
  have hnz : g z₀.1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z hz ↦ by
    dsimp only [idx]; rw [dite_eq_left hz]
    exact sub_ne_zero.mpr (Classical.choose_spec (hdiff z hz)).symm
  exact (map_eq_zero (starRingEnd ℂ)).mp ((mul_eq_zero.mp hpair).resolve_right hnz)


end Papers.arxiv_2309_03427

end
