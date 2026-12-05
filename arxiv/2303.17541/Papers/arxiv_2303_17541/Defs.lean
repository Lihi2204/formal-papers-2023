module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Fabian Taubert, "Nonlinear
   Approximation with Subsampled Rank-1 Lattices", arXiv:2303.17541v2,
   https://arxiv.org/abs/2303.17541v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_17541/README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Real.Basic

/-!
# Core Definitions for Subsampled Rank-1 Lattice Sparse Fourier Approximation

Defines normalized Haar measure on the $d$-dimensional unit torus
$\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$, trigonometric polynomial projections, $L^2$ and
supremum norms, Parseval identities, torus/frequency splitting maps, and projected Fourier
coefficients.

## Main declarations

- `Papers.arxiv_2303_17541.torusVolume`: normalized Haar probability measure on
  `UnitAddTorus (Fin d)`.
- `Papers.arxiv_2303_17541.fourierProj`: orthogonal Fourier projection onto a finite frequency
  set $I \subset \mathbb{Z}^d$.
- `Papers.arxiv_2303_17541.supNorm`: supremum norm $\sup_{x} \|f(x)\|$ for bounded
  complex-valued functions.
- `Papers.arxiv_2303_17541.l2NormSq` and `Papers.arxiv_2303_17541.l2Norm`: $L^2(\mathbb{T}^d)$
  squared norm and norm under `torusVolume d`.
- `Papers.arxiv_2303_17541.l2NormSq_trigPoly`,
  `Papers.arxiv_2303_17541.l2NormSq_sub_fourierProj`, and
  `Papers.arxiv_2303_17541.l2Norm_fourierProj_sub_le`: Parseval identities and tail
  monotonicity.
- `Papers.arxiv_2303_17541.splitTorus`, `Papers.arxiv_2303_17541.splitFreq`,
  `Papers.arxiv_2303_17541.mFourier_splitFreq_splitTorus`,
  `Papers.arxiv_2303_17541.projFourierCoeff`, `Papers.arxiv_2303_17541.projFreqSet`, and
  `Papers.arxiv_2303_17541.projCylinder`: projected Fourier coefficients, frequency projections,
  and cylinder Fourier projections.

## Source correspondence

- `paper_expand.tex` (`arXiv:2303.17541v2`): Section 2.1
  (`eq:proj_fc`, frequency projections $\mathcal{P}_{\{1,\dots,t\}}$).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ComplexConjugate BigOperators Matrix MatrixOrder ComplexOrder ENNReal

open MeasureTheory Finset

namespace Papers.arxiv_2303_17541

section NormsAndProjections

variable {d : ℕ}

/-- Local Haar measure space on `UnitAddCircle`. -/
local instance instMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance instIsProbabilityMeasureUnitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Normalized Haar probability measure on the $d$-dimensional unit torus `UnitAddTorus (Fin d)`. -/
abbrev torusVolume (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  volume

local instance instIsProbabilityMeasureTorusVolume (d : ℕ) :
    IsProbabilityMeasure (torusVolume d) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Orthogonal Fourier projection of `f : UnitAddTorus (Fin d) → ℂ` onto a finite frequency set
`I : Finset (Fin d → ℤ)`. -/
def fourierProj (I : Finset (Fin d → ℤ)) (f : UnitAddTorus (Fin d) → ℂ) :
    C(UnitAddTorus (Fin d), ℂ) :=
  ∑ k ∈ I, UnitAddTorus.mFourierCoeff f k • UnitAddTorus.mFourier k

lemma fourierProj_def (I : Finset (Fin d → ℤ)) (f : UnitAddTorus (Fin d) → ℂ) :
    fourierProj I f = ∑ k ∈ I, UnitAddTorus.mFourierCoeff f k • UnitAddTorus.mFourier k := by
  unfold fourierProj; rfl

@[simp]
lemma fourierProj_apply (I : Finset (Fin d → ℤ)) (f : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) :
    fourierProj I f x = ∑ k ∈ I, UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x := by
  simp [fourierProj]

@[simp]
lemma fourierProj_empty (f : UnitAddTorus (Fin d) → ℂ) :
    fourierProj ∅ f = 0 := by
  simp [fourierProj]

/-- Supremum norm `⨆ x, ‖f x‖` for a bounded complex-valued function `f : α → ℂ`. -/
def supNorm {α : Type*} (f : α → ℂ) : ℝ :=
  ⨆ x, ‖f x‖

lemma supNorm_def {α : Type*} (f : α → ℂ) :
    supNorm f = ⨆ x, ‖f x‖ := by
  unfold supNorm; rfl

lemma supNorm_nonneg {α : Type*} (f : α → ℂ) :
    0 ≤ supNorm f :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

lemma norm_apply_le_supNorm {α : Type*} {f : α → ℂ}
    (hf : BddAbove (Set.range fun x ↦ ‖f x‖)) (x : α) :
    ‖f x‖ ≤ supNorm f :=
  le_ciSup hf x

lemma supNorm_le {α : Type*} [Nonempty α] {f : α → ℂ} {c : ℝ}
    (hc : ∀ x, ‖f x‖ ≤ c) :
    supNorm f ≤ c :=
  ciSup_le hc

lemma bddAbove_norm_range_continuousMap (g : C(UnitAddTorus (Fin d), ℂ)) :
    BddAbove (Set.range fun x ↦ ‖g x‖) :=
  ⟨‖g‖, by rintro _ ⟨x, rfl⟩; exact g.norm_coe_le_norm x⟩

lemma supNorm_continuousMap_eq (g : C(UnitAddTorus (Fin d), ℂ)) :
    supNorm g = ‖g‖ := by
  refine le_antisymm (supNorm_le fun x ↦ g.norm_coe_le_norm x) ?_
  rw [ContinuousMap.norm_le _ (supNorm_nonneg _)]
  exact fun x ↦ norm_apply_le_supNorm (bddAbove_norm_range_continuousMap g) x

/-- Squared $L^2(\mathbb{T}^d)$ norm `∫ x, ‖f x‖ ^ 2 ∂(torusVolume d)`. -/
def l2NormSq (f : UnitAddTorus (Fin d) → ℂ) : ℝ :=
  ∫ x, ‖f x‖ ^ 2 ∂(torusVolume d)

lemma l2NormSq_def (f : UnitAddTorus (Fin d) → ℂ) :
    l2NormSq f = ∫ x, ‖f x‖ ^ 2 ∂(torusVolume d) := by
  unfold l2NormSq; rfl

lemma l2NormSq_nonneg (f : UnitAddTorus (Fin d) → ℂ) :
    0 ≤ l2NormSq f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- $L^2(\mathbb{T}^d)$ norm `√(l2NormSq f)` with respect to `torusVolume d`. -/
def l2Norm (f : UnitAddTorus (Fin d) → ℂ) : ℝ :=
  Real.sqrt (l2NormSq f)

lemma l2Norm_def (f : UnitAddTorus (Fin d) → ℂ) :
    l2Norm f = Real.sqrt (l2NormSq f) := by
  unfold l2Norm; rfl

lemma l2Norm_nonneg (f : UnitAddTorus (Fin d) → ℂ) :
    0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

@[simp]
lemma l2Norm_sq (f : UnitAddTorus (Fin d) → ℂ) :
    l2Norm f ^ 2 = l2NormSq f :=
  Real.sq_sqrt (l2NormSq_nonneg f)

lemma l2Norm_le_of_sq_le {f : UnitAddTorus (Fin d) → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hsq : l2NormSq f ≤ c ^ 2) :
    l2Norm f ≤ c := by
  rw [l2Norm_def]
  exact Real.sqrt_le_iff.mpr ⟨hc, hsq⟩

private lemma continuousMap_memLp (g : C(UnitAddTorus (Fin d), ℂ)) :
    MemLp (fun x ↦ g x) 2 (torusVolume d) :=
  g.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma memLp_integrable_norm_sq {g : UnitAddTorus (Fin d) → ℂ}
    (hg : MemLp g 2 (torusVolume d)) :
    Integrable (fun x ↦ ‖g x‖ ^ 2) (torusVolume d) := by
  have hmul : Integrable ((fun x ↦ ‖g x‖) * (fun x ↦ ‖g x‖)) (torusVolume d) :=
    hg.norm.integrable_mul hg.norm
  have heq : ((fun x ↦ ‖g x‖) * (fun x ↦ ‖g x‖)) = fun x ↦ ‖g x‖ ^ 2 := by
    ext x; simp [sq]
  rwa [heq] at hmul

private lemma hasSum_ite_finset {ι : Type*} [DecidableEq ι] (I : Finset ι) (a : ι → ℝ) :
    HasSum (fun k ↦ if k ∈ I then a k else 0) (∑ k ∈ I, a k) := by
  have hs : HasSum (fun k ↦ if k ∈ I then a k else 0)
      (∑ k ∈ I, if k ∈ I then a k else 0) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ ite_eq_right_of_eq_false _ _ (eq_false hk)
  have heq : (∑ k ∈ I, if k ∈ I then a k else 0) = ∑ k ∈ I, a k :=
    Finset.sum_congr rfl fun k hk ↦ ite_eq_left_of_eq_true _ _ (eq_true hk)
  rwa [heq] at hs

/-- Pointwise bound on `fourierProj I_M f - fourierProj I f` for `I ⊆ I_M` via Cauchy–Schwarz. -/
theorem norm_fourierProj_sub_fourierProj_sq_le {I I_M : Finset (Fin d → ℤ)} (hsub : I ⊆ I_M)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) :
    ‖fourierProj I_M f x - fourierProj I f x‖ ^ 2 ≤
      ((I_M \ I).card : ℝ) * ∑ k ∈ I_M \ I, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
  have hdiff : fourierProj I_M f x - fourierProj I f x =
      ∑ k ∈ I_M \ I, UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x := by
    simp only [fourierProj_apply]
    exact (Finset.sum_sdiff_eq_sub
      (f := fun k ↦ UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x) hsub).symm
  rw [hdiff]
  have htri : ‖∑ k ∈ I_M \ I, UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x‖ ≤
      ∑ k ∈ I_M \ I, ‖UnitAddTorus.mFourierCoeff f k‖ * (1 : ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul]
    have hmon : ‖UnitAddTorus.mFourier k x‖ ≤ 1 := by
      have h1 : ‖UnitAddTorus.mFourier (n := k)‖ = 1 := UnitAddTorus.mFourier_norm
      calc ‖UnitAddTorus.mFourier k x‖ ≤ ‖UnitAddTorus.mFourier (n := k)‖ :=
            (UnitAddTorus.mFourier k).norm_coe_le_norm x
        _ = 1 := h1
    exact mul_le_mul_of_nonneg_left hmon (norm_nonneg _)
  calc ‖∑ k ∈ I_M \ I, UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x‖ ^ 2
      ≤ (∑ k ∈ I_M \ I, ‖UnitAddTorus.mFourierCoeff f k‖ * (1 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ k ∈ I_M \ I, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) *
          (∑ _k ∈ I_M \ I, (1 : ℝ) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq (I_M \ I) _ _
    _ = ((I_M \ I).card : ℝ) * ∑ k ∈ I_M \ I, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
        simp [mul_comm]

/-- Supremum norm bound `‖P_{I_M} f - P_I f‖_∞^2 ≤ |I_M \ I| * ∑_{k ∈ I_M \ I} |f̂_k|^2`. -/
theorem supNorm_fourierProj_sub_fourierProj_sq_le {I I_M : Finset (Fin d → ℤ)} (hsub : I ⊆ I_M)
    (f : UnitAddTorus (Fin d) → ℂ) :
    supNorm (fun x ↦ fourierProj I_M f x - fourierProj I f x) ^ 2 ≤
      ((I_M \ I).card : ℝ) * ∑ k ∈ I_M \ I, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
  have hnonneg : 0 ≤ ((I_M \ I).card : ℝ) *
      ∑ k ∈ I_M \ I, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsup : supNorm (fun x ↦ fourierProj I_M f x - fourierProj I f x) ≤
      Real.sqrt (((I_M \ I).card : ℝ) *
        ∑ k ∈ I_M \ I, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) :=
    supNorm_le fun x ↦ Real.le_sqrt_of_sq_le (norm_fourierProj_sub_fourierProj_sq_le hsub f x)
  calc supNorm (fun x ↦ fourierProj I_M f x - fourierProj I f x) ^ 2
      ≤ Real.sqrt (((I_M \ I).card : ℝ) *
          ∑ k ∈ I_M \ I, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (supNorm_nonneg _) hsup 2
    _ = ((I_M \ I).card : ℝ) * ∑ k ∈ I_M \ I, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
        Real.sq_sqrt hnonneg

/-- Orthogonality integral of two Fourier monomials with respect to `torusVolume d`. -/
lemma integral_conj_mFourier_mul_mFourier (k l : Fin d → ℤ) :
    ∫ x : UnitAddTorus (Fin d),
      conj (UnitAddTorus.mFourier k x) * UnitAddTorus.mFourier l x ∂(torusVolume d) =
        if k = l then 1 else 0 := by
  have horth := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d))) k l
  rw [ContinuousMap.inner_toLp] at horth
  simpa only [torusVolume, RCLike.inner_apply, mul_comm] using horth

/-- Fourier coefficient of a finite trigonometric polynomial `∑ k ∈ I, c k • mFourier k`. -/
lemma mFourierCoeff_trigPoly [DecidableEq (Fin d → ℤ)] (I : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x ↦ ∑ k ∈ I, c k * UnitAddTorus.mFourier k x) m =
      if m ∈ I then c m else 0 := by
  rw [UnitAddTorus.mFourierCoeff]
  have hrew : (fun x : UnitAddTorus (Fin d) ↦
      UnitAddTorus.mFourier (-m) x • ∑ k ∈ I, c k * UnitAddTorus.mFourier k x) =
      fun x ↦ ∑ k ∈ I, c k * (conj (UnitAddTorus.mFourier m x) * UnitAddTorus.mFourier k x) := by
    ext x
    rw [smul_eq_mul, UnitAddTorus.mFourier_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew, integral_finsetSum]
  · simp_rw [integral_const_mul, integral_conj_mFourier_mul_mFourier, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq]
  · intro k _
    have hcont : Continuous fun x : UnitAddTorus (Fin d) ↦
        c k * (conj (UnitAddTorus.mFourier m x) * UnitAddTorus.mFourier k x) := by
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Parseval identity for a finite trigonometric polynomial `∑ k ∈ I, c k • mFourier k`. -/
theorem l2NormSq_trigPoly (I : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    l2NormSq (fun x ↦ ∑ k ∈ I, c k * UnitAddTorus.mFourier k x) =
      ∑ k ∈ I, ‖c k‖ ^ 2 := by
  classical
  set g : C(UnitAddTorus (Fin d), ℂ) := ∑ k ∈ I, c k • UnitAddTorus.mFourier k
  have hg_apply : ∀ x, g x = ∑ k ∈ I, c k * UnitAddTorus.mFourier k x := by
    intro x; simp [g]
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff
    (ContinuousMap.toLp 2 (torusVolume d) ℂ g)
  have hL2 : (∫ x : UnitAddTorus (Fin d),
      ‖(ContinuousMap.toLp 2 (torusVolume d) ℂ g) x‖ ^ 2 ∂(torusVolume d)) =
      l2NormSq (fun x ↦ ∑ k ∈ I, c k * UnitAddTorus.mFourier k x) := by
    rw [l2NormSq_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := (2 : ℝ≥0∞)) (torusVolume d) g]
      with x hx
    rw [hx, hg_apply]
  change HasSum (fun i ↦ ‖UnitAddTorus.mFourierCoeff
    (ContinuousMap.toLp 2 (torusVolume d) ℂ g) i‖ ^ 2)
    (∫ x : UnitAddTorus (Fin d),
      ‖(ContinuousMap.toLp 2 (torusVolume d) ℂ g) x‖ ^ 2 ∂(torusVolume d)) at hparseval
  rw [hL2] at hparseval
  have hcoeff : ∀ k : Fin d → ℤ,
      ‖UnitAddTorus.mFourierCoeff (ContinuousMap.toLp 2 (torusVolume d) ℂ g) k‖ ^ 2 =
        if k ∈ I then ‖c k‖ ^ 2 else 0 := by
    intro k
    have htoLp : UnitAddTorus.mFourierCoeff (ContinuousMap.toLp 2 (torusVolume d) ℂ g) k =
        UnitAddTorus.mFourierCoeff (fun x ↦ g x) k := UnitAddTorus.mFourierCoeff_toLp g k
    rw [htoLp]
    have hc : UnitAddTorus.mFourierCoeff (fun x ↦ g x) k = if k ∈ I then c k else 0 := by
      simp_rw [hg_apply]
      exact mFourierCoeff_trigPoly I c k
    rw [hc]
    split_ifs <;> simp
  simp_rw [hcoeff] at hparseval
  exact hparseval.unique (hasSum_ite_finset I (fun k ↦ ‖c k‖ ^ 2))

/-- Parseval identity for `f - fourierProj I f` when `f ∈ L²(𝕋^d)`. -/
theorem l2NormSq_sub_fourierProj {f : UnitAddTorus (Fin d) → ℂ} (hf : MemLp f 2 (torusVolume d))
    (I : Finset (Fin d → ℤ)) :
    l2NormSq (fun x ↦ f x - fourierProj I f x) =
      l2NormSq f - ∑ k ∈ I, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
  classical
  set fLp : Lp ℂ 2 (torusVolume d) := hf.toLp f
  set pLp : Lp ℂ 2 (torusVolume d) :=
    ContinuousMap.toLp 2 (torusVolume d) ℂ (fourierProj I f)
  have hp_coeff : ∀ k : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff pLp k = if k ∈ I then UnitAddTorus.mFourierCoeff f k else 0 := by
    intro k
    have htoLp : UnitAddTorus.mFourierCoeff pLp k =
        UnitAddTorus.mFourierCoeff (fun x ↦ fourierProj I f x) k :=
      UnitAddTorus.mFourierCoeff_toLp (fourierProj I f) k
    rw [htoLp]
    simp_rw [fourierProj_apply]
    exact mFourierCoeff_trigPoly I (UnitAddTorus.mFourierCoeff f) k
  have hf_coeff : ∀ k : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff fLp k = UnitAddTorus.mFourierCoeff f k := by
    intro k
    rw [UnitAddTorus.mFourierCoeff, UnitAddTorus.mFourierCoeff]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  have hdiff_coeff : ∀ k : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff (fLp - pLp) k =
        if k ∈ I then 0 else UnitAddTorus.mFourierCoeff f k := by
    intro k
    have hlin : UnitAddTorus.mFourierCoeff (fLp - pLp) k =
        UnitAddTorus.mFourierCoeff fLp k - UnitAddTorus.mFourierCoeff pLp k := by
      rw [UnitAddTorus.mFourierCoeff, UnitAddTorus.mFourierCoeff, UnitAddTorus.mFourierCoeff,
        ← integral_sub]
      · refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub fLp pLp] with x hx
        rw [hx, Pi.sub_apply, smul_sub]
      · exact (continuousMap_memLp (UnitAddTorus.mFourier (-k))).integrable_mul (Lp.memLp fLp)
      · exact (continuousMap_memLp (UnitAddTorus.mFourier (-k))).integrable_mul (Lp.memLp pLp)
    rw [hlin, hf_coeff, hp_coeff]
    split_ifs <;> simp
  have h1 := UnitAddTorus.hasSum_sq_mFourierCoeff (fLp - pLp)
  have h2 := UnitAddTorus.hasSum_sq_mFourierCoeff fLp
  change HasSum (fun i ↦ ‖UnitAddTorus.mFourierCoeff (fLp - pLp) i‖ ^ 2)
    (∫ t, ‖(fLp - pLp) t‖ ^ 2 ∂(torusVolume d)) at h1
  change HasSum (fun i ↦ ‖UnitAddTorus.mFourierCoeff fLp i‖ ^ 2)
    (∫ t, ‖fLp t‖ ^ 2 ∂(torusVolume d)) at h2
  have h1_int : (∫ t, ‖(fLp - pLp) t‖ ^ 2 ∂(torusVolume d)) =
      l2NormSq (fun x ↦ f x - fourierProj I f x) := by
    rw [l2NormSq_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub fLp pLp, hf.coeFn_toLp,
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := (2 : ℝ≥0∞)) (torusVolume d) (fourierProj I f)]
      with x h1x h2x h3x
    rw [h1x, Pi.sub_apply, h2x, h3x]
  have h2_int : (∫ t, ‖fLp t‖ ^ 2 ∂(torusVolume d)) = l2NormSq f := by
    rw [l2NormSq_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  rw [h1_int] at h1
  rw [h2_int] at h2
  simp_rw [hf_coeff] at h2
  have hsplit := h2.sub (hasSum_ite_finset I (fun k ↦ ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2))
  have h1' : HasSum (fun k ↦ ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 -
      if k ∈ I then ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 else 0)
      (l2NormSq (fun x ↦ f x - fourierProj I f x)) := by
    refine h1.congr_fun fun k ↦ ?_
    rw [hdiff_coeff]
    split_ifs <;> simp
  exact h1'.unique hsplit

/-- Parseval identity for `fourierProj I_M f - fourierProj I f` when `I ⊆ I_M`. -/
theorem l2NormSq_fourierProj_sub_fourierProj {I I_M : Finset (Fin d → ℤ)} (hsub : I ⊆ I_M)
    (f : UnitAddTorus (Fin d) → ℂ) :
    l2NormSq (fun x ↦ fourierProj I_M f x - fourierProj I f x) =
      ∑ k ∈ I_M \ I, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
  have hdiff : (fun x ↦ fourierProj I_M f x - fourierProj I f x) =
      fun x ↦ ∑ k ∈ I_M \ I, UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x := by
    ext x
    simp only [fourierProj_apply]
    exact (Finset.sum_sdiff_eq_sub
      (f := fun k ↦ UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x) hsub).symm
  rw [hdiff, l2NormSq_trigPoly]

/-- Monotonicity of Fourier tail energy: `‖P_{I_M} f - P_I f‖_{L^2} ≤ ‖f - P_I f‖_{L^2}`. -/
theorem l2Norm_fourierProj_sub_le {I I_M : Finset (Fin d → ℤ)} (hsub : I ⊆ I_M)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : MemLp f 2 (torusVolume d)) :
    l2Norm (fun x ↦ fourierProj I_M f x - fourierProj I f x) ≤
      l2Norm (fun x ↦ f x - fourierProj I f x) := by
  refine l2Norm_le_of_sq_le (l2Norm_nonneg _) ?_
  rw [l2Norm_sq, l2NormSq_fourierProj_sub_fourierProj hsub f, l2NormSq_sub_fourierProj hf I]
  have hsum_le : ∑ k ∈ I_M, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 ≤ l2NormSq f := by
    have hnonneg := l2NormSq_nonneg (fun x ↦ f x - fourierProj I_M f x)
    rw [l2NormSq_sub_fourierProj hf I_M] at hnonneg
    linarith
  have hsdiff : ∑ k ∈ I_M \ I, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 =
      ∑ k ∈ I_M, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 -
        ∑ k ∈ I, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
    Finset.sum_sdiff_eq_sub hsub
  linarith

end NormsAndProjections

section ProjectedFourier

variable {d : ℕ}

/-- Combine coordinates `(x, ξ) ∈ 𝕋^t × 𝕋^{d - t}` into a point on `𝕋^d` for `t ≤ d`. -/
def splitTorus {t : ℕ} (_ht : t ≤ d) (x : UnitAddTorus (Fin t))
    (ξ : UnitAddTorus (Fin (d - t))) : UnitAddTorus (Fin d) :=
  fun j ↦ if hj : j.1 < t then x ⟨j.1, hj⟩ else ξ ⟨j.1 - t, Nat.sub_lt_sub_right (not_lt.mp hj) j.2⟩

lemma splitTorus_def {t : ℕ} (ht : t ≤ d) (x : UnitAddTorus (Fin t))
    (ξ : UnitAddTorus (Fin (d - t))) :
    splitTorus ht x ξ = fun j ↦ if hj : j.1 < t then x ⟨j.1, hj⟩
      else ξ ⟨j.1 - t, Nat.sub_lt_sub_right (not_lt.mp hj) j.2⟩ := by
  unfold splitTorus; rfl

/-- Combine frequency components `(k, l) ∈ ℤ^t × ℤ^{d - t}` into `ℤ^d` for `t ≤ d`. -/
def splitFreq {t : ℕ} (_ht : t ≤ d) (k : Fin t → ℤ) (l : Fin (d - t) → ℤ) : Fin d → ℤ :=
  fun j ↦ if hj : j.1 < t then k ⟨j.1, hj⟩ else l ⟨j.1 - t, Nat.sub_lt_sub_right (not_lt.mp hj) j.2⟩

lemma splitFreq_def {t : ℕ} (ht : t ≤ d) (k : Fin t → ℤ) (l : Fin (d - t) → ℤ) :
    splitFreq ht k l = fun j ↦ if hj : j.1 < t then k ⟨j.1, hj⟩
      else l ⟨j.1 - t, Nat.sub_lt_sub_right (not_lt.mp hj) j.2⟩ := by
  unfold splitFreq; rfl

/-- Factoring `mFourier (splitFreq ht k l) (splitTorus ht x ξ) = mFourier k x * mFourier l ξ`. -/
theorem mFourier_splitFreq_splitTorus {t : ℕ} (ht : t ≤ d) (k : Fin t → ℤ)
    (l : Fin (d - t) → ℤ) (x : UnitAddTorus (Fin t)) (ξ : UnitAddTorus (Fin (d - t))) :
    UnitAddTorus.mFourier (splitFreq ht k l) (splitTorus ht x ξ) =
      UnitAddTorus.mFourier k x * UnitAddTorus.mFourier l ξ := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  let e : Fin t ⊕ Fin (d - t) ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ht))
  rw [← Equiv.prod_comp e]
  rw [Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (e (Sum.inl j)).1 < t := by
      simp [e]
    have hval : (⟨(e (Sum.inl j)).1, hj⟩ : Fin t) = j := by
      ext; simp [e]
    simp only [splitFreq, splitTorus, dite_eq_left_of_eq_true (eq_true hj), hval]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : ¬ (e (Sum.inr j)).1 < t := by
      simp [e]
    have hval : (⟨(e (Sum.inr j)).1 - t,
        Nat.sub_lt_sub_right (not_lt.mp hj) (e (Sum.inr j)).2⟩ : Fin (d - t)) = j := by
      ext; simp [e]
    simp only [splitFreq, splitTorus, dite_eq_right_of_eq_false (eq_false hj), hval]

/-- Projected Fourier coefficient `\hat f_{\{1,\dots,t\}, \bm k}(\bm\xi)` (eq. 124). -/
def projFourierCoeff {t : ℕ} (ht : t ≤ d) (f : UnitAddTorus (Fin d) → ℂ)
    (k : Fin t → ℤ) (ξ : UnitAddTorus (Fin (d - t))) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun x ↦ f (splitTorus ht x ξ)) k

lemma projFourierCoeff_def {t : ℕ} (ht : t ≤ d) (f : UnitAddTorus (Fin d) → ℂ)
    (k : Fin t → ℤ) (ξ : UnitAddTorus (Fin (d - t))) :
    projFourierCoeff ht f k ξ =
      UnitAddTorus.mFourierCoeff (fun x ↦ f (splitTorus ht x ξ)) k := by
  unfold projFourierCoeff; rfl

/-- Coordinate projection `\mathcal{P}_{\{1,\dots,t\}}(\Gamma)` of a finite frequency set
`\Gamma \subset \mathbb{Z}^d` onto its first `t` coordinates. -/
def projFreqSet {t : ℕ} (ht : t ≤ d) (Γ : Finset (Fin d → ℤ)) : Finset (Fin t → ℤ) :=
  Γ.image fun m j ↦ m ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩

lemma mem_projFreqSet_iff {t : ℕ} (ht : t ≤ d) {Γ : Finset (Fin d → ℤ)} {k : Fin t → ℤ} :
    k ∈ projFreqSet ht Γ ↔
      ∃ m ∈ Γ, (fun j : Fin t ↦ m ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩) = k := by
  simp [projFreqSet]

/-- Cylinder Fourier projection `\mathcal{P}_{I_t \times \mathbb{Z}^{d-t}} f` onto frequencies
whose first `t` coordinates lie in `I_t` (eq. 291), defined slicewise via `fourierProj I_t`. -/
def projCylinder {t : ℕ} (ht : t ≤ d) (I_t : Finset (Fin t → ℤ))
    (f : UnitAddTorus (Fin d) → ℂ) (y : UnitAddTorus (Fin d)) : ℂ :=
  fourierProj I_t
    (fun x ↦ f (splitTorus ht x (fun j : Fin (d - t) ↦ y ⟨t + j.1, by omega⟩)))
    (fun j : Fin t ↦ y ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩)

lemma projCylinder_def {t : ℕ} (ht : t ≤ d) (I_t : Finset (Fin t → ℤ))
    (f : UnitAddTorus (Fin d) → ℂ) (y : UnitAddTorus (Fin d)) :
    projCylinder ht I_t f y =
      fourierProj I_t
        (fun x ↦ f (splitTorus ht x (fun j : Fin (d - t) ↦ y ⟨t + j.1, by omega⟩)))
        (fun j : Fin t ↦ y ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩) := by
  unfold projCylinder; rfl

lemma projCylinder_apply {t : ℕ} (ht : t ≤ d) (I_t : Finset (Fin t → ℤ))
    (f : UnitAddTorus (Fin d) → ℂ) (y : UnitAddTorus (Fin d)) :
    projCylinder ht I_t f y =
      ∑ k ∈ I_t, projFourierCoeff ht f k (fun j : Fin (d - t) ↦ y ⟨t + j.1, by omega⟩) *
        UnitAddTorus.mFourier k (fun j : Fin t ↦ y ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩) := by
  simp [projCylinder_def, projFourierCoeff_def]

@[simp]
lemma projCylinder_splitTorus {t : ℕ} (ht : t ≤ d) (I_t : Finset (Fin t → ℤ))
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin t))
    (ξ : UnitAddTorus (Fin (d - t))) :
    projCylinder ht I_t f (splitTorus ht x ξ) =
      fourierProj I_t (fun x' ↦ f (splitTorus ht x' ξ)) x := by
  have h1 : (fun j : Fin t ↦ splitTorus ht x ξ ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩) = x := by
    ext j; rw [splitTorus_def]; simp [j.2]
  have h2 : (fun j : Fin (d - t) ↦ splitTorus ht x ξ ⟨t + j.1, by omega⟩) = ξ := by
    ext j; rw [splitTorus_def]
    have hnot : ¬ (t + j.1 < t) := by omega
    simp [hnot]
  rw [projCylinder_def, h1, h2]

end ProjectedFourier

end Papers.arxiv_2303_17541
