module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Ben-Shaul, Tomer Galanti, Shai Dekel,
   "Exploring the Approximation Capabilities of Multiplicative Neural Networks for Smooth
   Functions", arXiv:2301.04605 (v1), https://arxiv.org/abs/2301.04605v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import TauCeti.Analysis.Sobolev.BesselPotential.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Problem Setup, Target Function Spaces, and Bernstein Ellipses

Foundational definitions and properties of target function spaces, unnormalized angular Fourier
transforms, Sobolev spaces, generalized bandlimited spaces, Sobolev-type balls, Barron's space
$P_1$, and scaled Bernstein ellipses for `arXiv:2301.04605v1` under standard Lean axioms.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2301.04605v1`):
  * Section 2 (, lines 267–363): `approxDist`, `minimaxApproxDist`, `unitCube`,
    `freqCube`, `l2CubeNorm`, `angularFourierLp`, `angularFourier`, `HasWeakMultiDerivLp`,
    `sobolevWNorm`, `sobolevWSeminorm`, `spectralRetrievalSet`, `MemGenBandlimited`,
    `minNormSpectrum`, `genBandlimitedInner`, `genBandlimitedNorm`, `SobolevTypeBall`,
    `BarronP1Space`, `integral_norm_angularFourier_le_of_mem_barronP1Space`,
    `exists_pos_smul_mem_sobolevTypeBall_of_mem_barronP1Space`, `sobolevBallNorm` (line 359).
  * Section 3 (lines 421–427): `bernsteinSemiMajorScaled`, `bernsteinSemiMinorScaled`,
    `bernsteinEllipseCurve`, `openBernsteinEllipse`, `closedBernsteinEllipse`,
    `openBernsteinEllipse_eq_image_bernsteinEllipse`.
  * Section 5 (lines 648–650): `IsBanachEmbedded`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_04605

open MeasureTheory Real Set Filter Complex TemperedDistribution TauCeti
open scoped ENNReal FourierTransform InnerProductSpace LineDeriv SchwartzMap

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕃ℝ[" d ", " p "]" => Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d)))
local notation "𝕃ℂ[" d "]" => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
local notation "𝕋[" d "]" => 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)

/-! ### 1. Worst-case approximation distance and Banach space embeddings -/

/-- Worst-case approximation distance $d_{\mathcal{V}}(\mathcal{H}, \mathcal{U})$. -/
noncomputable def approxDist {V : Type*} [SeminormedAddCommGroup V] (H U : Set V) : ℝ :=
  sInf ((fun h ↦ sSup ((fun f ↦ ‖h - f‖) '' U)) '' H)
theorem approxDist_def {V : Type*} [SeminormedAddCommGroup V] (H U : Set V) :
    approxDist H U = sInf ((fun h ↦ sSup ((fun f ↦ ‖h - f‖) '' U)) '' H) := by rfl

/-- Minimax approximation distance $\sup_{f \in \mathcal{U}} \inf_{\hat{f} \in \mathcal{H}}
\|\hat{f} - f\|_{\mathcal{V}}$. -/
noncomputable def minimaxApproxDist {V : Type*} [SeminormedAddCommGroup V] (H U : Set V) : ℝ :=
  sSup ((fun f ↦ sInf ((fun h ↦ ‖h - f‖) '' H)) '' U)
theorem minimaxApproxDist_def {V : Type*} [SeminormedAddCommGroup V] (H U : Set V) :
    minimaxApproxDist H U = sSup ((fun f ↦ sInf ((fun h ↦ ‖h - f‖) '' H)) '' U) := by rfl

private lemma sSup_norm_sub_nonneg {V : Type*} [SeminormedAddCommGroup V] (U : Set V) (h : V) :
    0 ≤ sSup ((fun f ↦ ‖h - f‖) '' U) := by
  by_cases hU : U.Nonempty
  · by_cases hbdd : BddAbove ((fun f ↦ ‖h - f‖) '' U)
    · obtain ⟨f₀, hf₀⟩ := hU; exact (norm_nonneg (h - f₀)).trans (le_csSup hbdd ⟨f₀, hf₀, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hU, Set.image_empty, Real.sSup_empty]

theorem approxDist_nonneg {V : Type*} [SeminormedAddCommGroup V] (H U : Set V) :
    0 ≤ approxDist H U := by
  rw [approxDist_def]; refine Real.sInf_nonneg ?_; rintro _ ⟨h, -, rfl⟩
  exact sSup_norm_sub_nonneg U h

theorem approxDist_le_of_forall_norm_sub_le {V : Type*} [SeminormedAddCommGroup V] {H U : Set V}
    {h : V} (hh : h ∈ H) {ε : ℝ} (hε : 0 ≤ ε) (hbound : ∀ f ∈ U, ‖h - f‖ ≤ ε) :
    approxDist H U ≤ ε := by
  rw [approxDist_def]
  have hbdd : BddBelow ((fun h' ↦ sSup ((fun f ↦ ‖h' - f‖) '' U)) '' H) :=
    ⟨0, by rintro _ ⟨h', -, rfl⟩; exact sSup_norm_sub_nonneg U h'⟩
  refine (csInf_le hbdd ⟨h, hh, rfl⟩).trans ?_; dsimp only
  by_cases hU : U.Nonempty
  · refine csSup_le (hU.image _) ?_; rintro _ ⟨f, hf, rfl⟩; exact hbound f hf
  · rw [Set.not_nonempty_iff_eq_empty.mp hU, Set.image_empty, Real.sSup_empty]; exact hε

/-- Bounded linear embedding predicate between real normed (in particular Banach) spaces `V₁` and
`V₂`. -/
def IsBanachEmbedded {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] (ι : V₁ →ₗ[ℝ] V₂) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u : V₁, ‖ι u‖ ≤ C * ‖u‖
theorem isBanachEmbedded_def {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] (ι : V₁ →ₗ[ℝ] V₂) :
    IsBanachEmbedded ι = (∃ C : ℝ, 0 < C ∧ ∀ u : V₁, ‖ι u‖ ≤ C * ‖u‖) := by rfl
@[simp, grind =] theorem isBanachEmbedded_iff {V₁ V₂ : Type*} [NormedAddCommGroup V₁]
    [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {ι : V₁ →ₗ[ℝ] V₂} :
    IsBanachEmbedded ι ↔ ∃ C : ℝ, 0 < C ∧ ∀ u : V₁, ‖ι u‖ ≤ C * ‖u‖ := by rfl

/-! ### 2. Unit cube $B = [0, 1]^d$, frequency cube $[-M, M]^d$, and $L^2(B)$ norm -/

/-- The unit cube $B = [0, 1]^d \subseteq \mathbb{R}^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set 𝔼[d] := {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}
theorem unitCube_def (d : ℕ) : unitCube d = {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl
@[simp, grind =] theorem mem_unitCube_iff {d : ℕ} {x : 𝔼[d]} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- The symmetric frequency cube $[-M, M]^d \subseteq \mathbb{R}^d$. -/
def freqCube (d : ℕ) (M : ℝ) : Set 𝔼[d] := {ω | ∀ i : Fin d, ω i ∈ Set.Icc (-M) M}
theorem freqCube_def (d : ℕ) (M : ℝ) :
    freqCube d M = {ω | ∀ i : Fin d, ω i ∈ Set.Icc (-M) M} := by rfl
@[simp, grind =] theorem mem_freqCube_iff {d : ℕ} {M : ℝ} {ω : 𝔼[d]} :
    ω ∈ freqCube d M ↔ ∀ i : Fin d, ω i ∈ Set.Icc (-M) M := by rfl

local notation "𝕃𝔽[" d ", " M "]" => Lp ℂ 2 (volume.restrict (freqCube d M))

private theorem preimage_symm_toLp_Icc {d : ℕ} (a b : Fin d → ℝ) :
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Set.Icc a b =
      {x : 𝔼[d] | ∀ i : Fin d, x i ∈ Set.Icc (a i) (b i)} := by
  ext x; simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def, Set.mem_ofPred_eq]
  exact forall_and.symm

private theorem image_equiv_symm_Icc {d : ℕ} (a b : Fin d → ℝ) :
    (EuclideanSpace.equiv (Fin d) ℝ).symm '' Set.Icc a b =
      {x : 𝔼[d] | ∀ i : Fin d, x i ∈ Set.Icc (a i) (b i)} := by
  ext x; exact ⟨by rintro ⟨y, hy, rfl⟩ i; exact ⟨hy.1 i, hy.2 i⟩,
    fun hx ↦ ⟨x.ofLp, ⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2⟩, rfl⟩⟩

theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  rw [unitCube_def, ← image_equiv_symm_Icc (fun _ ↦ 0) (fun _ ↦ 1)]
  exact isCompact_Icc.image (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  (isCompact_unitCube d).isClosed.measurableSet

@[simp, grind =] theorem volume_unitCube (d : ℕ) : MeasureTheory.volume (unitCube d) = 1 := by
  rw [unitCube_def, ← preimage_symm_toLp_Icc (fun _ ↦ 0) (fun _ ↦ 1),
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]; simp

@[simp, grind =] theorem volume_real_unitCube (d : ℕ) :
    MeasureTheory.volume.real (unitCube d) = 1 := by simp [Measure.real]

theorem isCompact_freqCube (d : ℕ) (M : ℝ) : IsCompact (freqCube d M) := by
  rw [freqCube_def, ← image_equiv_symm_Icc (fun _ ↦ -M) (fun _ ↦ M)]
  exact isCompact_Icc.image (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

theorem measurableSet_freqCube (d : ℕ) (M : ℝ) : MeasurableSet (freqCube d M) :=
  (isCompact_freqCube d M).isClosed.measurableSet

theorem volume_freqCube (d : ℕ) (M : ℝ) :
    MeasureTheory.volume (freqCube d M) = (ENNReal.ofReal (2 * M)) ^ d := by
  rw [freqCube_def, ← preimage_symm_toLp_Icc (fun _ ↦ -M) (fun _ ↦ M),
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]; simp [two_mul]

theorem volume_freqCube_lt_top (d : ℕ) (M : ℝ) : MeasureTheory.volume (freqCube d M) < ⊤ := by
  rw [volume_freqCube]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

theorem neg_mem_freqCube {d : ℕ} {M : ℝ} {ω : 𝔼[d]} (hω : ω ∈ freqCube d M) :
    -ω ∈ freqCube d M := by
  rw [mem_freqCube_iff] at hω ⊢
  intro i; obtain ⟨h1, h2⟩ := hω i; exact ⟨by simp; linarith, by simp; linarith⟩

theorem lt_norm_of_notMem_freqCube {d : ℕ} {M : ℝ} {ω : 𝔼[d]} (hω : ω ∉ freqCube d M) :
    M < ‖ω‖ := by
  rw [mem_freqCube_iff] at hω; push Not at hω; obtain ⟨i, hi⟩ := hω
  have habs : M < |ω i| := by by_contra! hle; exact hi (abs_le.mp hle)
  exact habs.trans_le (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ω i)

theorem inner_mem_Icc_of_mem_freqCube_unitCube {d : ℕ} {M : ℝ} {ω x : 𝔼[d]}
    (hω : ω ∈ freqCube d M) (hx : x ∈ unitCube d) : ⟪ω, x⟫_ℝ ∈ Set.Icc (-(d * M)) (d * M) := by
  rw [mem_freqCube_iff] at hω; rw [mem_unitCube_iff] at hx; refine abs_le.mp ?_
  rw [show ⟪ω, x⟫_ℝ = ∑ i : Fin d, x i * ω i by simp [PiLp.inner_apply]]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin d, |x i * ω i| ≤ ∑ _i : Fin d, M := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (hx i).1]
        nlinarith [(hx i).1, (hx i).2, abs_le.mpr (hω i), abs_nonneg (ω i)]
    _ = d * M := by simp

/-- The $L^2(B)$ norm $\|f\|_{L^2(B)} = \bigl(\int_{[0, 1]^d} f(x)^2\,\mathrm{d}x\bigr)^{1/2}$. -/
noncomputable def l2CubeNorm {d : ℕ} (f : 𝔼[d] → ℝ) : ℝ :=
  Real.sqrt (∫ x in unitCube d, (f x) ^ 2)
theorem l2CubeNorm_def {d : ℕ} (f : 𝔼[d] → ℝ) :
    l2CubeNorm f = Real.sqrt (∫ x in unitCube d, (f x) ^ 2) := by rfl
theorem l2CubeNorm_nonneg {d : ℕ} (f : 𝔼[d] → ℝ) : 0 ≤ l2CubeNorm f := Real.sqrt_nonneg _

theorem l2CubeNorm_eq_norm_toLp {d : ℕ} {f : 𝔼[d] → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCube d))) : l2CubeNorm f = ‖hf.toLp f‖ := by
  have hsq : ‖hf.toLp f‖ ^ 2 = ∫ x in unitCube d, (f x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx; simp [hx, sq]
  rw [l2CubeNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

theorem l2CubeNorm_add_le {d : ℕ} {f g : 𝔼[d] → ℝ} (hf : MemLp f 2 (volume.restrict (unitCube d)))
    (hg : MemLp g 2 (volume.restrict (unitCube d))) :
    l2CubeNorm (f + g) ≤ l2CubeNorm f + l2CubeNorm g := by
  rw [l2CubeNorm_eq_norm_toLp (hf.add hg), l2CubeNorm_eq_norm_toLp hf,
    l2CubeNorm_eq_norm_toLp hg, MemLp.toLp_add]; exact norm_add_le _ _

theorem l2CubeNorm_sub_le {d : ℕ} {f g h : 𝔼[d] → ℝ}
    (hfg : MemLp (f - g) 2 (volume.restrict (unitCube d)))
    (hgh : MemLp (g - h) 2 (volume.restrict (unitCube d))) :
    l2CubeNorm (f - h) ≤ l2CubeNorm (f - g) + l2CubeNorm (g - h) := by
  rw [show f - h = (f - g) + (g - h) by ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring]
  exact l2CubeNorm_add_le hfg hgh

theorem memLp_unitCube_of_forall_abs_le {d : ℕ} {f : 𝔼[d] → ℝ} {C : ℝ}
    (hbound : ∀ x ∈ unitCube d, |f x| ≤ C)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (unitCube d))) :
    MemLp f 2 (volume.restrict (unitCube d)) := by
  have : IsFiniteMeasure (volume.restrict (unitCube d)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
  refine MemLp.of_bound hf_meas C ?_; rw [ae_restrict_iff' (measurableSet_unitCube d)]
  exact .of_forall fun x hx ↦ by simpa only [Real.norm_eq_abs] using hbound x hx

theorem l2CubeNorm_le_of_forall_abs_le {d : ℕ} {f : 𝔼[d] → ℝ} {C : ℝ}
    (hbound : ∀ x ∈ unitCube d, |f x| ≤ C)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (unitCube d))) (hC : 0 ≤ C) :
    l2CubeNorm f ≤ C := by
  have hf_lp := memLp_unitCube_of_forall_abs_le hbound hf_meas
  have : IsFiniteMeasure (volume.restrict (unitCube d)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
  have hle : ∫ x in unitCube d, (f x) ^ 2 ≤ ∫ _x in unitCube d, C ^ 2 :=
    setIntegral_mono_on hf_lp.integrable_sq (integrable_const (C ^ 2)) (measurableSet_unitCube d)
      fun x hx ↦ sq_le_sq.mpr ((hbound x hx).trans (le_abs_self C))
  rw [setIntegral_const, volume_real_unitCube, one_smul] at hle
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hC)

theorem l2CubeNorm_le_sqrt_integral_sq {d : ℕ} {f : 𝔼[d] → ℝ} (hf : MemLp f 2 volume) :
    l2CubeNorm f ≤ Real.sqrt (∫ x, (f x) ^ 2) :=
  Real.sqrt_le_sqrt
    (setIntegral_le_integral hf.integrable_sq (.of_forall fun x ↦ sq_nonneg (f x)))

/-! ### 3. Unnormalized angular Fourier transform on $L^2(\mathbb{R}^d)$ -/

private lemma lp_real_smul_eq_coe_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (r : ℝ) (w : Lp ℂ 2 μ) : r • w = (r : ℂ) • w := by
  apply Lp.ext_iff.mpr; filter_upwards [Lp.coeFn_smul r w, Lp.coeFn_smul (r : ℂ) w] with x hx1 hx2
  rw [hx1, hx2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

/-- Unnormalized angular Fourier transform on `Lp ℝ 2 (volume : Measure ℝ^d)`. -/
noncomputable def angularFourierLp (d : ℕ) (u : 𝕃ℝ[d, 2]) : 𝕃ℂ[d] :=
  ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) •
    MeasureTheory.Lp.bochnerPlancherelEquiv 𝔼[d] ℂ (Complex.ofRealCLM.compLp u)
theorem angularFourierLp_def (d : ℕ) (u : 𝕃ℝ[d, 2]) : angularFourierLp d u =
    ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) •
      MeasureTheory.Lp.bochnerPlancherelEquiv 𝔼[d] ℂ (Complex.ofRealCLM.compLp u) := by rfl

@[simp, grind =] theorem angularFourierLp_zero (d : ℕ) : angularFourierLp d 0 = 0 := by
  have h0 : Complex.ofRealCLM.compLp (0 : 𝕃ℝ[d, 2]) = 0 :=
    (Complex.ofRealCLM.compLpL 2 volume).map_zero
  rw [angularFourierLp_def, h0, map_zero, smul_zero]

theorem angularFourierLp_smul (d : ℕ) (c : ℝ) (u : 𝕃ℝ[d, 2]) :
    angularFourierLp d (c • u) = c • angularFourierLp d u := by
  rw [angularFourierLp_def, angularFourierLp_def]
  have hcomp : Complex.ofRealCLM.compLp (c • u) = (c : ℂ) • Complex.ofRealCLM.compLp u := by
    change (Complex.ofRealCLM.compLpL 2 volume) (c • u) = _; rw [map_smul, Complex.coe_smul]; rfl
  rw [hcomp, LinearIsometryEquiv.map_smul,
    lp_real_smul_eq_coe_smul ((2 * Real.pi) ^ ((d : ℝ) / 2)) ((c : ℂ) • _),
    lp_real_smul_eq_coe_smul c, lp_real_smul_eq_coe_smul ((2 * Real.pi) ^ ((d : ℝ) / 2)),
    smul_smul, smul_smul, mul_comm]

theorem norm_angularFourierLp (d : ℕ) (u : 𝕃ℝ[d, 2]) :
    ‖angularFourierLp d u‖ = (2 * Real.pi) ^ ((d : ℝ) / 2) * ‖u‖ := by
  have hsq : ‖Complex.ofRealCLM.compLp u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [(inner_self_eq_norm_sq (𝕜 := ℂ) _).symm, ← real_inner_self_eq_norm_sq u,
      L2.inner_def, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_; filter_upwards [Complex.ofRealCLM.coeFn_compLp u] with x hx
    simp only [hx, RCLike.inner_apply, Complex.ofRealCLM_apply]; simp
  rw [angularFourierLp_def, norm_smul, Real.norm_of_nonneg (by positivity),
    Lp.norm_bochnerPlancherelEquiv, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]

/-- Function-level unnormalized angular Fourier transform guarded by `MemLp f 2 volume`. -/
noncomputable def angularFourier {d : ℕ} (f : 𝔼[d] → ℝ) : 𝔼[d] → ℂ :=
  @dite _ (MemLp f 2 volume) (Classical.propDecidable _)
    (fun hf ↦ ⇑(angularFourierLp d (hf.toLp f))) (fun _ ↦ 0)
theorem angularFourier_def {d : ℕ} (f : 𝔼[d] → ℝ) : angularFourier f =
    @dite _ (MemLp f 2 volume) (Classical.propDecidable _)
      (fun hf ↦ ⇑(angularFourierLp d (hf.toLp f))) (fun _ ↦ 0) := by rfl

theorem angularFourier_eq_angularFourierLp {d : ℕ} {f : 𝔼[d] → ℝ} (hf : MemLp f 2 volume) :
    angularFourier f = ⇑(angularFourierLp d (hf.toLp f)) := by
  rw [angularFourier_def]; split_ifs; rfl

theorem angularFourier_congr_ae {d : ℕ} {f g : 𝔼[d] → ℝ} (hfg : f =ᵐ[volume] g) :
    angularFourier f = angularFourier g := by
  by_cases hf : MemLp f 2 volume
  · have hg : MemLp g 2 volume := hf.ae_eq hfg
    rw [angularFourier_eq_angularFourierLp hf, angularFourier_eq_angularFourierLp hg,
      MemLp.toLp_congr hf hg hfg]
  · have hg : ¬ MemLp g 2 volume := fun hg' ↦ hf (hg'.ae_eq hfg.symm)
    rw [angularFourier_def, angularFourier_def]; split_ifs; rfl

theorem memLp_angularFourier {d : ℕ} {f : 𝔼[d] → ℝ} (hf : MemLp f 2 volume) :
    MemLp (angularFourier f) 2 volume := by
  rw [angularFourier_eq_angularFourierLp hf]; exact Lp.memLp _

theorem angularFourier_smul_ae {d : ℕ} {f : 𝔼[d] → ℝ} (hf : MemLp f 2 volume) (c : ℝ) :
    angularFourier (c • f) =ᵐ[volume] c • angularFourier f := by
  rw [angularFourier_eq_angularFourierLp (hf.const_smul c), angularFourier_eq_angularFourierLp hf,
    MemLp.toLp_const_smul c hf, angularFourierLp_smul]
  exact Lp.coeFn_smul c (angularFourierLp d (hf.toLp f))

theorem angularFourier_ae_eq_integral {d : ℕ} {f : 𝔼[d] → ℝ} (hf_int : Integrable f volume)
    (hf₂ : MemLp f 2 volume) : angularFourier f =ᵐ[volume]
      fun ω ↦ ∫ x, (f x : ℂ) * Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) := by
  rw [angularFourier_eq_angularFourierLp hf₂, angularFourierLp_def]
  let fC : 𝔼[d] → ℂ := fun x ↦ (f x : ℂ)
  have hfC_int : Integrable fC volume := Complex.ofRealCLM.integrable_comp hf_int
  have hfC₂ : MemLp fC 2 volume := Complex.ofRealCLM.comp_memLp' hf₂
  have hcomp : Complex.ofRealCLM.compLp (hf₂.toLp f) = hfC₂.toLp fC := by
    apply Lp.ext_iff.mpr; filter_upwards [Complex.ofRealCLM.coeFn_compLp (hf₂.toLp f),
      hf₂.coeFn_toLp, hfC₂.coeFn_toLp] with x hx1 hx2 hx3; simp [fC, hx1, hx2, hx3]
  rw [hcomp]; filter_upwards [Lp.coeFn_smul ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ)
      (Lp.bochnerPlancherelEquiv 𝔼[d] ℂ (hfC₂.toLp fC)),
    hfC_int.coeFn_bochnerPlancherelEquiv_toLp hfC₂] with ω hω1 hω2
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [hω1, Pi.smul_apply, hω2, bochnerFourier_apply, finrank_euclideanSpace_fin, smul_smul,
    ← Real.rpow_add hpi, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_smul]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [fC, mul_comm])

theorem integral_norm_sq_angularFourier {d : ℕ} {f : 𝔼[d] → ℝ} (hf : MemLp f 2 volume) :
    (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖angularFourier f ω‖ ^ 2 = ∫ x, (f x) ^ 2 := by
  rw [angularFourier_eq_angularFourierLp hf]
  have hL : ∫ ω, ‖(angularFourierLp d (hf.toLp f)) ω‖ ^ 2 =
      ‖angularFourierLp d (hf.toLp f)‖ ^ 2 := by
    rw [(inner_self_eq_norm_sq (𝕜 := ℂ) _).symm, L2.inner_def,
      ← integral_re (L2.integrable_inner _ _)]
    exact integral_congr_ae (.of_forall fun _ ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm)
  have hR : ∫ x, (f x) ^ 2 = ‖hf.toLp f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx; simp [hx, sq]
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [hL, hR, norm_angularFourierLp, mul_pow,
    ← Real.rpow_natCast ((2 * Real.pi) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hpi.le,
    show (d : ℝ) / 2 * (2 : ℕ) = (d : ℝ) by push_cast; ring, ← mul_assoc, ← Real.rpow_add hpi,
    show -(d : ℝ) + (d : ℝ) = 0 by ring, Real.rpow_zero, one_mul]

theorem angularFourier_neg_ae_eq_conj {d : ℕ} {f : 𝔼[d] → ℝ} (hf : MemLp f 2 volume) :
    (fun ω ↦ angularFourier f (-ω)) =ᵐ[volume] fun ω ↦ starRingEnd ℂ (angularFourier f ω) := by
  let T₁ : 𝕃ℝ[d, 2] → 𝕃ℂ[d] := fun u ↦
    Lp.dilateLinearIsometryEquiv 𝔼[d] ℂ (-1) (by norm_num) (angularFourierLp d u)
  let T₂ : 𝕃ℝ[d, 2] → 𝕃ℂ[d] := fun u ↦
    Complex.conjCLE.toContinuousLinearMap.compLp (angularFourierLp d u)
  have hcont : Continuous (angularFourierLp d) :=
    ((Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).continuous.comp
      (Complex.ofRealCLM.compLpL 2 volume).continuous).const_smul ((2 * Real.pi) ^ ((d : ℝ) / 2))
  have hL_eq : ∀ w : 𝕃ℂ[d], T₁ (Complex.reCLM.compLp w) = T₂ (Complex.reCLM.compLp w) := fun w ↦
    DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) w
      (isClosed_eq
        (((Lp.dilateLinearIsometryEquiv 𝔼[d] ℂ (-1) (by norm_num)).continuous.comp hcont).comp
          (Complex.reCLM.compLpL 2 volume).continuous)
        (((Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume).continuous.comp hcont).comp
          (Complex.reCLM.compLpL 2 volume).continuous)) fun φ ↦ by
      let ψ : 𝔼[d] → ℝ := fun x ↦ (φ x).re
      have hψ_int : Integrable ψ volume := Complex.reCLM.integrable_comp φ.integrable
      have hψ₂ : MemLp ψ 2 volume := Complex.reCLM.comp_memLp' (φ.memLp 2 volume)
      have hre : Complex.reCLM.compLp ((SchwartzMap.toLpCLM ℝ ℂ 2 volume) φ) = hψ₂.toLp ψ := by
        apply Lp.ext_iff.mpr; filter_upwards [Complex.reCLM.coeFn_compLp (φ.toLp 2 volume),
          φ.coeFn_toLp 2 volume, hψ₂.coeFn_toLp] with x hx1 hx2 hx3; simp [ψ, hx1, hx2, hx3]
      rw [hre]; apply Lp.ext_iff.mpr
      have hqmp : QuasiMeasurePreserving (fun ω : 𝔼[d] ↦ (-1 : ℝ) • ω) volume volume :=
        Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
      have hint := angularFourier_ae_eq_integral hψ_int hψ₂
      filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
          (angularFourierLp d (hψ₂.toLp ψ)),
        Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (angularFourierLp d (hψ₂.toLp ψ)),
        hint, hqmp.ae_eq_comp hint] with ω hω1 hω2 hω3 hω4
      dsimp only [T₁, T₂, Function.comp_apply] at hω1 hω2 hω4 ⊢
      rw [angularFourier_eq_angularFourierLp hψ₂] at hω3 hω4; rw [neg_one_smul] at hω4
      rw [hω1, hω2]; simp only [neg_one_smul, abs_neg, abs_one, Real.one_rpow, one_smul]
      rw [hω4, hω3, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← integral_conj]
      exact integral_congr_ae (.of_forall fun x ↦ by
        simp [map_mul, ← Complex.exp_conj, inner_neg_right])
  have hu_re : Complex.reCLM.compLp (Complex.ofRealCLM.compLp (hf.toLp f)) = hf.toLp f := by
    apply Lp.ext_iff.mpr
    filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp (hf.toLp f)),
      Complex.ofRealCLM.coeFn_compLp (hf.toLp f)] with x hx1 hx2; simp [hx1, hx2]
  have hT_eq : T₁ (hf.toLp f) = T₂ (hf.toLp f) := by rw [← hu_re]; exact hL_eq _
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
      (angularFourierLp d (hf.toLp f)),
    Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (angularFourierLp d (hf.toLp f))] with
    ω hω1 hω2
  rw [angularFourier_eq_angularFourierLp hf]
  have hω_eq : (T₁ (hf.toLp f)) ω = (T₂ (hf.toLp f)) ω := by rw [hT_eq]
  dsimp only [T₁, T₂] at hω_eq; rw [hω1, hω2] at hω_eq; simpa [neg_one_smul] using hω_eq

theorem im_integral_angularFourier_mul_exp_eq_zero {d : ℕ} {f : 𝔼[d] → ℝ} (hf : MemLp f 2 volume)
    (x : 𝔼[d]) : (∫ ω, angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_; rw [← integral_conj]
  have hsymm : (fun ω ↦ starRingEnd ℂ
        (angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I))) =ᵐ[volume]
      fun ω ↦ angularFourier f (-ω) * Complex.exp ((⟪-ω, x⟫_ℝ : ℂ) * Complex.I) := by
    filter_upwards [angularFourier_neg_ae_eq_conj hf] with ω hω
    simp [map_mul, ← hω, ← Complex.exp_conj, inner_neg_left]
  rw [integral_congr_ae hsymm]
  exact integral_neg_eq_self
    (fun ω ↦ angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)) volume

theorem ofReal_ae_eq_inv_angularFourier_of_integrable {d : ℕ} {f : 𝔼[d] → ℝ}
    (hf : MemLp f 2 volume) (hF_int : Integrable (angularFourier f) volume) :
    (fun x ↦ (f x : ℂ)) =ᵐ[volume] fun x ↦ ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) •
      ∫ ω, angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I) := by
  have hF₂ : MemLp (angularFourier f) 2 volume := memLp_angularFourier hf
  have htoLp : hF₂.toLp (angularFourier f) = angularFourierLp d (hf.toLp f) := by
    apply Lp.ext_iff.mpr; filter_upwards [hF₂.coeFn_toLp] with ω hω
    rw [hω, angularFourier_eq_angularFourierLp hf]
  have hpi : 0 < 2 * Real.pi := by positivity
  have harg : angularFourierLp d (hf.toLp f) = (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) •
      Lp.bochnerPlancherelEquiv 𝔼[d] ℂ (Complex.ofRealCLM.compLp (hf.toLp f)) :=
    lp_real_smul_eq_coe_smul _ _
  have hinv_lp : Complex.ofRealCLM.compLp (hf.toLp f) = ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
      (Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm (hF₂.toLp (angularFourier f)) := by
    rw [htoLp, harg, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.symm_apply_apply,
      lp_real_smul_eq_coe_smul ((2 * Real.pi) ^ (-(d : ℝ) / 2)), smul_smul, ← Complex.ofReal_mul,
      ← Real.rpow_add hpi, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero,
      Complex.ofReal_one, one_smul]
  filter_upwards [hf.coeFn_toLp, Complex.ofRealCLM.coeFn_compLp (hf.toLp f),
    Lp.coeFn_smul ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ)
      ((Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm (hF₂.toLp (angularFourier f))),
    hF_int.coeFn_bochnerPlancherelEquiv_symm_toLp hF₂] with x hx0 hx1 hx2 hx3
  have hx_eq : (Complex.ofRealCLM.compLp (hf.toLp f)) x = (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
      (Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm (hF₂.toLp (angularFourier f))) x := by rw [hinv_lp]
  have hcast : ((hf.toLp f x : ℝ) : ℂ) = (Complex.ofRealCLM.compLp (hf.toLp f)) x := by simp [hx1]
  rw [← hx0, hcast, hx_eq, hx2, Pi.smul_apply, hx3, bochnerFourierInv_apply,
    finrank_euclideanSpace_fin, smul_smul, ← Real.rpow_add hpi,
    show -(d : ℝ) / 2 + -(d : ℝ) / 2 = -(d : ℝ) by ring]
  congr 1; exact integral_congr_ae (.of_forall fun ω ↦ by simp [mul_comm])

theorem ae_eq_inv_angularFourier_of_integrable {d : ℕ} {f : 𝔼[d] → ℝ} (hf : MemLp f 2 volume)
    (hF_int : Integrable (angularFourier f) volume) : f =ᵐ[volume] fun x ↦
      ((2 * Real.pi) ^ (-(d : ℝ)) *
        (∫ ω, angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)).re) := by
  filter_upwards [ofReal_ae_eq_inv_angularFourier_of_integrable hf hF_int] with x hx
  have hre := congrArg Complex.re hx; rwa [Complex.ofReal_re, Complex.smul_re] at hre

/-! ### 4. Generalized bandlimited space $\mathcal{H}_{K, M}(B)$ -/

/-- Spectral retrieval set $S_{f, K} \subseteq L^2([-M, M]^d, \mathbb{C})$. -/
def spectralRetrievalSet (d : ℕ) (K : ℝ → ℂ) (M : ℝ) (f : 𝔼[d] → ℝ) : Set 𝕃𝔽[d, M] :=
  {F | ∀ x ∈ unitCube d, (f x : ℂ) = ∫ ω in freqCube d M, F ω * K ⟪ω, x⟫_ℝ}
theorem spectralRetrievalSet_def (d : ℕ) (K : ℝ → ℂ) (M : ℝ) (f : 𝔼[d] → ℝ) :
    spectralRetrievalSet d K M f =
      {F | ∀ x ∈ unitCube d, (f x : ℂ) = ∫ ω in freqCube d M, F ω * K ⟪ω, x⟫_ℝ} := by rfl
@[simp, grind =] theorem mem_spectralRetrievalSet_iff {d : ℕ} {K : ℝ → ℂ} {M : ℝ} {f : 𝔼[d] → ℝ}
    {F : 𝕃𝔽[d, M]} : F ∈ spectralRetrievalSet d K M f ↔
      ∀ x ∈ unitCube d, (f x : ℂ) = ∫ ω in freqCube d M, F ω * K ⟪ω, x⟫_ℝ := by rfl

/-- Membership predicate for the generalized bandlimited space $\mathcal{H}_{K, M}(B)$. -/
def MemGenBandlimited (d : ℕ) (K : ℝ → ℂ) (M : ℝ) (f : 𝔼[d] → ℝ) : Prop :=
  (spectralRetrievalSet d K M f).Nonempty
theorem memGenBandlimited_def (d : ℕ) (K : ℝ → ℂ) (M : ℝ) (f : 𝔼[d] → ℝ) :
    MemGenBandlimited d K M f = (spectralRetrievalSet d K M f).Nonempty := by rfl
@[simp, grind =] theorem memGenBandlimited_iff {d : ℕ} {K : ℝ → ℂ} {M : ℝ} {f : 𝔼[d] → ℝ} :
    MemGenBandlimited d K M f ↔ (spectralRetrievalSet d K M f).Nonempty := by rfl

private lemma memLp_conj_kernel {d : ℕ} {K : ℝ → ℂ} {M : ℝ}
    (hK : ContinuousOn K (Set.Icc (-(d * M)) (d * M))) {x : 𝔼[d]} (hx : x ∈ unitCube d) :
    MemLp (fun ω ↦ starRingEnd ℂ (K ⟪ω, x⟫_ℝ)) 2 (volume.restrict (freqCube d M)) := by
  have : IsFiniteMeasure (volume.restrict (freqCube d M)) :=
    isFiniteMeasure_restrict.mpr (volume_freqCube_lt_top d M).ne
  have hcont : ContinuousOn (fun ω ↦ starRingEnd ℂ (K ⟪ω, x⟫_ℝ)) (freqCube d M) :=
    Complex.continuous_conj.comp_continuousOn (hK.comp
      (continuous_id.inner continuous_const).continuousOn
      fun _ hω ↦ inner_mem_Icc_of_mem_freqCube_unitCube hω hx)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  refine MemLp.of_bound (hcont.aestronglyMeasurable (measurableSet_freqCube d M)) C ?_
  rw [ae_restrict_iff' (measurableSet_freqCube d M)]
  exact .of_forall fun ω hω ↦ by
    simpa using hC ⟪ω, x⟫_ℝ (inner_mem_Icc_of_mem_freqCube_unitCube hω hx)

private noncomputable def kernelEvalCLM {d : ℕ} {K : ℝ → ℂ} {M : ℝ}
    (hK : ContinuousOn K (Set.Icc (-(d * M)) (d * M))) {x : 𝔼[d]} (hx : x ∈ unitCube d) :
    𝕃𝔽[d, M] →L[ℂ] ℂ := innerSL ℂ ((memLp_conj_kernel hK hx).toLp _)

private theorem kernelEvalCLM_apply {d : ℕ} {K : ℝ → ℂ} {M : ℝ}
    (hK : ContinuousOn K (Set.Icc (-(d * M)) (d * M))) {x : 𝔼[d]} (hx : x ∈ unitCube d)
    (F : 𝕃𝔽[d, M]) : kernelEvalCLM hK hx F = ∫ ω in freqCube d M, F ω * K ⟪ω, x⟫_ℝ := by
  change ⟪(memLp_conj_kernel hK hx).toLp _, F⟫_ℂ = _; rw [L2.inner_def]
  refine integral_congr_ae ?_; filter_upwards [(memLp_conj_kernel hK hx).coeFn_toLp] with ω hω
  simp [hω, RCLike.inner_apply, mul_comm]

theorem exists_clm_integral_freqCube_kernel {d : ℕ} {K : ℝ → ℂ} {M : ℝ}
    (hK : ContinuousOn K (Set.Icc (-(d * M)) (d * M))) {x : 𝔼[d]} (hx : x ∈ unitCube d) :
    ∃ L : 𝕃𝔽[d, M] →L[ℂ] ℂ, ∀ F, L F = ∫ ω in freqCube d M, F ω * K ⟪ω, x⟫_ℝ :=
  ⟨kernelEvalCLM hK hx, kernelEvalCLM_apply hK hx⟩

theorem isClosed_spectralRetrievalSet {d : ℕ} {K : ℝ → ℂ} {M : ℝ}
    (hK : ContinuousOn K (Set.Icc (-(d * M)) (d * M))) (f : 𝔼[d] → ℝ) :
    IsClosed (spectralRetrievalSet d K M f) := by
  rw [show spectralRetrievalSet d K M f = ⋂ x : 𝔼[d], ⋂ hx : x ∈ unitCube d,
      (kernelEvalCLM hK hx) ⁻¹' {(f x : ℂ)} by
    ext F; simp [spectralRetrievalSet_def, kernelEvalCLM_apply, eq_comm]]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun hx ↦
    isClosed_singleton.preimage (kernelEvalCLM hK hx).continuous

theorem convex_spectralRetrievalSet {d : ℕ} {K : ℝ → ℂ} {M : ℝ}
    (hK : ContinuousOn K (Set.Icc (-(d * M)) (d * M))) (f : 𝔼[d] → ℝ) :
    Convex ℝ (spectralRetrievalSet d K M f) := by
  rw [show spectralRetrievalSet d K M f = ⋂ x : 𝔼[d], ⋂ hx : x ∈ unitCube d,
      (kernelEvalCLM hK hx) ⁻¹' {(f x : ℂ)} by
    ext F; simp [spectralRetrievalSet_def, kernelEvalCLM_apply, eq_comm]]
  exact convex_iInter fun x ↦ convex_iInter fun hx ↦
    (convex_singleton ((f x : ℂ))).linear_preimage
      ((kernelEvalCLM hK hx).toLinearMap.restrictScalars ℝ)

theorem existsUnique_minNormSpectrum {d : ℕ} {K : ℝ → ℂ} {M : ℝ}
    (hK : ContinuousOn K (Set.Icc (-(d * M)) (d * M))) {f : 𝔼[d] → ℝ}
    (hf : MemGenBandlimited d K M f) : ∃! F : 𝕃𝔽[d, M],
      F ∈ spectralRetrievalSet d K M f ∧ ∀ G ∈ spectralRetrievalSet d K M f, ‖F‖ ≤ ‖G‖ := by
  let S : Set 𝕃𝔽[d, M] := spectralRetrievalSet d K M f
  have hconv : Convex ℝ S := convex_spectralRetrievalSet hK f
  obtain ⟨F, hFS, hF_iInf⟩ := exists_norm_eq_iInf_of_complete_convex hf
    (isClosed_spectralRetrievalSet hK f).isComplete hconv (0 : 𝕃𝔽[d, M])
  have hbdd : BddBelow (Set.range fun w : S ↦ ‖(0 : 𝕃𝔽[d, M]) - w.1‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have hF_le : ∀ G ∈ S, ‖F‖ ≤ ‖G‖ := fun G hGS ↦ by
    simpa only [zero_sub, norm_neg] using hF_iInf.le.trans (ciInf_le hbdd ⟨G, hGS⟩)
  refine ⟨F, ⟨hFS, hF_le⟩, fun F' ⟨hF'S, hF'_le⟩ ↦ ?_⟩
  have hF'_iInf : ‖(0 : 𝕃𝔽[d, M]) - F'‖ = ⨅ w : S, ‖(0 : 𝕃𝔽[d, M]) - w.1‖ :=
    le_antisymm (by rw [← hF_iInf, zero_sub, zero_sub, norm_neg, norm_neg]; exact hF'_le F hFS)
      (ciInf_le hbdd ⟨F', hF'S⟩)
  have h1 := (norm_eq_iInf_iff_real_inner_le_zero hconv hFS).mp hF_iInf F' hF'S
  have h2 := (norm_eq_iInf_iff_real_inner_le_zero hconv hF'S).mp hF'_iInf F hFS
  have hsum : ⟪F - F', F - F'⟫_ℝ ≤ 0 := by
    have hid : ⟪(0 : 𝕃𝔽[d, M]) - F, F' - F⟫_ℝ + ⟪(0 : 𝕃𝔽[d, M]) - F', F - F'⟫_ℝ =
        ⟪F - F', F - F'⟫_ℝ := by
      simp only [zero_sub, inner_neg_left]
      rw [show F' - F = -(F - F') by abel, inner_neg_right, neg_neg, ← sub_eq_add_neg,
        ← inner_sub_left]
    linarith
  have hnorm0 : ‖F - F'‖ ^ 2 ≤ 0 := by rwa [← real_inner_self_eq_norm_sq]
  have h0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _)))
  exact (sub_eq_zero.mp h0).symm

/-- Canonical minimum-$L^2$-norm spectral representative $F_f \in S_{f, K}$. -/
noncomputable def minNormSpectrum (d : ℕ) (K : ℝ → ℂ) (M : ℝ) (f : 𝔼[d] → ℝ) : 𝕃𝔽[d, M] :=
  @dite _ (∃! F : 𝕃𝔽[d, M], F ∈ spectralRetrievalSet d K M f ∧
    ∀ G ∈ spectralRetrievalSet d K M f, ‖F‖ ≤ ‖G‖)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)
theorem minNormSpectrum_def (d : ℕ) (K : ℝ → ℂ) (M : ℝ) (f : 𝔼[d] → ℝ) :
    minNormSpectrum d K M f = @dite _ (∃! F : 𝕃𝔽[d, M], F ∈ spectralRetrievalSet d K M f ∧
      ∀ G ∈ spectralRetrievalSet d K M f, ‖F‖ ≤ ‖G‖)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

theorem minNormSpectrum_spec {d : ℕ} {K : ℝ → ℂ} {M : ℝ}
    (hK : ContinuousOn K (Set.Icc (-(d * M)) (d * M))) {f : 𝔼[d] → ℝ}
    (hf : MemGenBandlimited d K M f) : minNormSpectrum d K M f ∈ spectralRetrievalSet d K M f ∧
      ∀ G ∈ spectralRetrievalSet d K M f, ‖minNormSpectrum d K M f‖ ≤ ‖G‖ := by
  have hex := existsUnique_minNormSpectrum hK hf
  rw [minNormSpectrum_def]; split_ifs; exact hex.choose_spec.1

theorem minNormSpectrum_eq_iff {d : ℕ} {K : ℝ → ℂ} {M : ℝ}
    (hK : ContinuousOn K (Set.Icc (-(d * M)) (d * M))) {f : 𝔼[d] → ℝ}
    (hf : MemGenBandlimited d K M f) {F : 𝕃𝔽[d, M]} : minNormSpectrum d K M f = F ↔
      F ∈ spectralRetrievalSet d K M f ∧ ∀ G ∈ spectralRetrievalSet d K M f, ‖F‖ ≤ ‖G‖ :=
  ⟨by rintro rfl; exact minNormSpectrum_spec hK hf,
    fun hF ↦ (existsUnique_minNormSpectrum hK hf).unique (minNormSpectrum_spec hK hf) hF⟩

/-- Inner product $\langle f, g \rangle_{\mathcal{H}_{K, M}(B)}$ on $\mathcal{H}_{K, M}(B)$. -/
noncomputable def genBandlimitedInner (d : ℕ) (K : ℝ → ℂ) (M : ℝ) (f g : 𝔼[d] → ℝ) : ℂ :=
  ∫ ω in freqCube d M, minNormSpectrum d K M f ω * starRingEnd ℂ (minNormSpectrum d K M g ω)
theorem genBandlimitedInner_def (d : ℕ) (K : ℝ → ℂ) (M : ℝ) (f g : 𝔼[d] → ℝ) :
    genBandlimitedInner d K M f g = ∫ ω in freqCube d M,
      minNormSpectrum d K M f ω * starRingEnd ℂ (minNormSpectrum d K M g ω) := by rfl

/-- Norm $\|f\|_{\mathcal{H}_{K, M}(B)} = \|F_f\|_{L^2([-M, M]^d)}$ on $\mathcal{H}_{K, M}(B)$. -/
noncomputable def genBandlimitedNorm (d : ℕ) (K : ℝ → ℂ) (M : ℝ) (f : 𝔼[d] → ℝ) : ℝ :=
  ‖minNormSpectrum d K M f‖
theorem genBandlimitedNorm_def (d : ℕ) (K : ℝ → ℂ) (M : ℝ) (f : 𝔼[d] → ℝ) :
    genBandlimitedNorm d K M f = ‖minNormSpectrum d K M f‖ := by rfl

theorem genBandlimitedInner_self_eq_norm_sq (d : ℕ) (K : ℝ → ℂ) (M : ℝ) (f : 𝔼[d] → ℝ) :
    genBandlimitedInner d K M f f = ((genBandlimitedNorm d K M f) ^ 2 : ℂ) := by
  rw [genBandlimitedInner_def, genBandlimitedNorm_def]
  have hinner : ⟪minNormSpectrum d K M f, minNormSpectrum d K M f⟫_ℂ =
      (‖minNormSpectrum d K M f‖ : ℂ) ^ 2 := by simp
  rw [← hinner, L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ ↦ (RCLike.inner_apply _ _).symm)

/-! ### 5. Multi-index Sobolev spaces $\mathcal{W}^{r, p}$, Sobolev-type balls, and $P_1$ -/

/-- Total order $|\alpha|_1 = \sum_{i = 1}^d \alpha_i$ of a multi-index. -/
def multiIndexOrder {d : ℕ} (α : Fin d → ℕ) : ℕ := ∑ i : Fin d, α i
theorem multiIndexOrder_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexOrder α = ∑ i : Fin d, α i := by rfl
@[simp, grind =] theorem multiIndexOrder_zero (d : ℕ) :
    multiIndexOrder (0 : Fin d → ℕ) = 0 := by simp [multiIndexOrder]
@[simp, grind =] theorem multiIndexOrder_add {d : ℕ} (α β : Fin d → ℕ) :
    multiIndexOrder (α + β) = multiIndexOrder α + multiIndexOrder β := by
  simp [multiIndexOrder, Finset.sum_add_distrib]
@[simp, grind =] theorem multiIndexOrder_single {d : ℕ} (i : Fin d) :
    multiIndexOrder (Pi.single i (1 : ℕ) : Fin d → ℕ) = 1 := by
  rw [multiIndexOrder_def, Finset.sum_eq_single i (fun j _ hji ↦ Pi.single_eq_of_ne hji _)
    (fun h ↦ (h (Finset.mem_univ i)).elim), Pi.single_eq_same]

/-- Monomial $\omega^\alpha = \prod_{i = 1}^d \omega_i^{\alpha_i}$ on $\mathbb{R}^d$. -/
def monomialProd {d : ℕ} (ω : 𝔼[d]) (α : Fin d → ℕ) : ℝ := ∏ i : Fin d, ω i ^ α i
theorem monomialProd_def {d : ℕ} (ω : 𝔼[d]) (α : Fin d → ℕ) :
    monomialProd ω α = ∏ i : Fin d, ω i ^ α i := by rfl
@[simp, grind =] theorem monomialProd_zero {d : ℕ} (ω : 𝔼[d]) : monomialProd ω 0 = 1 := by
  simp [monomialProd]
theorem monomialProd_add {d : ℕ} (ω : 𝔼[d]) (α β : Fin d → ℕ) :
    monomialProd ω (α + β) = monomialProd ω α * monomialProd ω β := by
  simp [monomialProd, pow_add, Finset.prod_mul_distrib]

/-- Distributional multi-index partial derivative operator $D^\alpha$ on
$\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$. -/
noncomputable def multiDerivDistr {d : ℕ} (α : Fin d → ℕ) : 𝕋[d] →L[ℂ] 𝕋[d] :=
  ((List.finRange d).map fun i ↦
    (LineDeriv.lineDerivOpCLM ℂ 𝕋[d] (EuclideanSpace.single i (1 : ℝ))) ^ (α i)).prod
theorem multiDerivDistr_def {d : ℕ} (α : Fin d → ℕ) : multiDerivDistr α =
    ((List.finRange d).map fun i ↦
      (LineDeriv.lineDerivOpCLM ℂ 𝕋[d] (EuclideanSpace.single i (1 : ℝ))) ^ (α i)).prod := by rfl

@[simp, grind =] theorem multiDerivDistr_zero (d : ℕ) :
    multiDerivDistr (0 : Fin d → ℕ) = ContinuousLinearMap.id ℂ _ := by
  rw [multiDerivDistr_def]
  have h1 : (List.finRange d).map (fun i ↦ (LineDeriv.lineDerivOpCLM ℂ 𝕋[d]
      (EuclideanSpace.single i (1 : ℝ))) ^ ((0 : Fin d → ℕ) i)) = List.replicate d 1 := by
    simp [List.map_const']
  rw [h1, List.prod_replicate, one_pow]; rfl

private theorem commute_lineDerivOpCLM {d : ℕ} (v w : 𝔼[d]) :
    Commute (LineDeriv.lineDerivOpCLM ℂ 𝕋[d] v) (LineDeriv.lineDerivOpCLM ℂ 𝕋[d] w) := by
  rw [Commute, SemiconjBy]; ext u φ
  suffices h : ∂_{v} (∂_{w} u) = ∂_{w} (∂_{v} u) from congrArg (fun T ↦ T φ) h
  have htemp : ∀ z : 𝔼[d], (fun ξ : 𝔼[d] ↦ (⟪ξ, z⟫_ℝ : ℂ)).HasTemperateGrowth := fun z ↦ by
    rw [show (fun ξ : 𝔼[d] ↦ (⟪ξ, z⟫_ℝ : ℂ)) = fun ξ ↦ ((innerSL ℝ z ξ : ℝ) : ℂ) by
      ext ξ; simp [real_inner_comm]]
    exact Complex.ofRealCLM.hasTemperateGrowth.comp (innerSL ℝ z).hasTemperateGrowth
  have hf_eq : 𝓕 (∂_{v} (∂_{w} u)) = 𝓕 (∂_{w} (∂_{v} u)) := by
    rw [fourier_lineDerivOp_eq, fourier_lineDerivOp_eq, fourier_lineDerivOp_eq,
      fourier_lineDerivOp_eq, map_smul, map_smul,
      smulLeftCLM_smulLeftCLM_apply (htemp w) (htemp v),
      smulLeftCLM_smulLeftCLM_apply (htemp v) (htemp w),
      mul_comm (fun ξ : 𝔼[d] ↦ (⟪ξ, w⟫_ℝ : ℂ))]
  calc ∂_{v} (∂_{w} u) = 𝓕⁻ (𝓕 (∂_{v} (∂_{w} u))) := (FourierPair.fourierInv_fourier_eq _).symm
    _ = 𝓕⁻ (𝓕 (∂_{w} (∂_{v} u))) := by rw [hf_eq]
    _ = ∂_{w} (∂_{v} u) := FourierPair.fourierInv_fourier_eq _

theorem multiDerivDistr_add {d : ℕ} (α β : Fin d → ℕ) :
    multiDerivDistr (α + β) = (multiDerivDistr α).comp (multiDerivDistr β) := by
  rw [multiDerivDistr_def, multiDerivDistr_def, multiDerivDistr_def]
  let D : Fin d → (𝕋[d] →L[ℂ] 𝕋[d]) :=
    fun i ↦ LineDeriv.lineDerivOpCLM ℂ 𝕋[d] (EuclideanSpace.single i (1 : ℝ))
  have hgen : ∀ l : List (Fin d), (l.map fun i ↦ D i ^ (α i + β i)).prod =
      (l.map fun i ↦ D i ^ α i).prod * (l.map fun i ↦ D i ^ β i).prod := fun l ↦ by
    induction l with
    | nil => simp
    | cons i tl ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.map_cons,
        List.prod_cons, pow_add, ih]
      have hc : Commute (D i ^ β i) ((tl.map fun j ↦ D j ^ α j).prod) :=
        Commute.list_prod_right _ _ fun _ hj ↦ by
          obtain ⟨j, -, rfl⟩ := List.mem_map.mp hj
          exact ((commute_lineDerivOpCLM _ _).pow_left (β i)).pow_right (α j)
      simp only [mul_assoc]; rw [← mul_assoc (D i ^ β i), hc.eq, mul_assoc]
  exact hgen (List.finRange d)

@[simp, grind =] theorem multiDerivDistr_single {d : ℕ} (i : Fin d) :
    multiDerivDistr (Pi.single i (1 : ℕ) : Fin d → ℕ) =
      LineDeriv.lineDerivOpCLM ℂ 𝕋[d] (EuclideanSpace.single i (1 : ℝ)) := by
  rw [multiDerivDistr_def]
  let D : Fin d → (𝕋[d] →L[ℂ] 𝕋[d]) :=
    fun j ↦ LineDeriv.lineDerivOpCLM ℂ 𝕋[d] (EuclideanSpace.single j (1 : ℝ))
  have hgen : ∀ l : List (Fin d), l.Nodup → i ∈ l →
      (l.map fun j ↦ D j ^ (Pi.single i (1 : ℕ) : Fin d → ℕ) j).prod = D i := by
    intro l hnd hi; induction l with
    | nil => cases hi
    | cons j tl ih =>
      rw [List.nodup_cons] at hnd; rcases List.mem_cons.mp hi with rfl | htl
      · simp only [List.map_cons, List.prod_cons, Pi.single_eq_same, pow_one]
        have hmap : tl.map (fun k ↦ D k ^ (Pi.single i (1 : ℕ) : Fin d → ℕ) k) =
            List.replicate tl.length 1 := by
          rw [List.eq_replicate_iff]; refine ⟨by simp, fun T hT ↦ ?_⟩
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hT
          simp [Pi.single_eq_of_ne (fun h : k = i ↦ hnd.1 (h ▸ hk))]
        rw [hmap, List.prod_replicate, one_pow, mul_one]
      · simp only [List.map_cons, List.prod_cons,
          Pi.single_eq_of_ne (fun h : j = i ↦ hnd.1 (h ▸ htl)), pow_zero, one_mul]
        exact ih hnd.2 htl
  exact hgen (List.finRange d) (List.nodup_finRange d) (List.mem_finRange i)

private lemma exists_single_decomp_of_pos {d : ℕ} {β : Fin d → ℕ} (hpos : 0 < multiIndexOrder β) :
    ∃ (i : Fin d) (γ : Fin d → ℕ),
      β = Pi.single i (1 : ℕ) + γ ∧ multiIndexOrder β = multiIndexOrder γ + 1 := by
  obtain ⟨i, -, hi_pos⟩ : ∃ i ∈ (Finset.univ : Finset (Fin d)), 0 < β i := by
    by_contra! hall
    exact hpos.ne' (Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hall i hi))
  let γ : Fin d → ℕ := β - Pi.single i (1 : ℕ)
  have hdecomp : β = Pi.single i (1 : ℕ) + γ := by
    ext j; by_cases hji : j = i; · subst hji; simp [γ]; omega
    · simp [γ, Pi.single_eq_of_ne hji]
  have h1 := congrArg multiIndexOrder hdecomp
  rw [multiIndexOrder_add, multiIndexOrder_single] at h1; exact ⟨i, γ, hdecomp, by omega⟩

private lemma hasTemperateGrowth_monomialProd {d : ℕ} (γ : Fin d → ℕ) :
    (fun ξ : 𝔼[d] ↦ (monomialProd ξ γ : ℂ)).HasTemperateGrowth := by
  have hfin : ∀ s : Finset (Fin d),
      (fun ξ : 𝔼[d] ↦ ∏ j ∈ s, ((ξ j : ℂ)) ^ (γ j)).HasTemperateGrowth := by
    intro s; classical
    refine Finset.induction_on s (by simp) fun j t hjt ih ↦ ?_
    rw [show (fun ξ : 𝔼[d] ↦ ∏ k ∈ insert j t, ((ξ k : ℂ)) ^ (γ k)) =
        (fun ξ ↦ ((ξ j : ℂ)) ^ (γ j)) * (fun ξ ↦ ∏ k ∈ t, ((ξ k : ℂ)) ^ (γ k)) by
      ext ξ; simp [Finset.prod_insert hjt]]
    exact ((Complex.ofRealCLM.hasTemperateGrowth.comp
      (EuclideanSpace.proj j).hasTemperateGrowth).pow (γ j)).mul ih
  simpa [monomialProd_def] using hfin Finset.univ

theorem fourier_multiDerivDistr_eq {d : ℕ} (α : Fin d → ℕ) (u : 𝕋[d]) :
    𝓕 (multiDerivDistr α u) = (2 * Real.pi * Complex.I) ^ (multiIndexOrder α) •
      smulLeftCLM ℂ (fun ξ ↦ (monomialProd ξ α : ℂ)) (𝓕 u) := by
  have hind : ∀ n : ℕ, ∀ β : Fin d → ℕ, multiIndexOrder β = n → ∀ v : 𝕋[d],
      𝓕 (multiDerivDistr β v) =
        (2 * Real.pi * Complex.I) ^ n • smulLeftCLM ℂ (fun ξ ↦ (monomialProd ξ β : ℂ)) (𝓕 v) := by
    intro n; induction n with
    | zero =>
      intro β hβ v
      have hβ0 : β = 0 := by
        ext i; exact Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hβ.le)
      subst hβ0; simp [smulLeftCLM_const]
    | succ n ih =>
      intro β hβ v
      have hpos : 0 < multiIndexOrder β := by omega
      obtain ⟨i, γ, hdecomp, hord⟩ := exists_single_decomp_of_pos hpos
      rw [hdecomp, multiDerivDistr_add, ContinuousLinearMap.comp_apply, multiDerivDistr_single,
        LineDeriv.lineDerivOpCLM_apply, fourier_lineDerivOp_eq, ih γ (by omega) v, map_smul,
        smul_smul, pow_succ']
      have htemp₂ : (fun ξ : 𝔼[d] ↦
          (⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫_ℝ : ℂ)).HasTemperateGrowth := by
        rw [show (fun ξ : 𝔼[d] ↦ (⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫_ℝ : ℂ)) =
            fun ξ ↦ (ξ i : ℂ) by ext ξ; simp [EuclideanSpace.inner_single_right]]
        exact Complex.ofRealCLM.hasTemperateGrowth.comp (EuclideanSpace.proj i).hasTemperateGrowth
      rw [smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_monomialProd γ) htemp₂]
      refine congrArg _ (congrArg (fun g ↦ smulLeftCLM ℂ g (𝓕 v)) (funext fun ξ ↦ ?_))
      have hsingle : monomialProd ξ (Pi.single i (1 : ℕ)) = ξ i := by
        rw [monomialProd_def, Finset.prod_eq_single i (fun j _ hji ↦ by
            simp [Pi.single_eq_of_ne hji]) (fun h ↦ (h (Finset.mem_univ i)).elim)]; simp
      simp [Pi.mul_apply, monomialProd_add, hsingle, EuclideanSpace.inner_single_right, mul_comm]
  exact hind (multiIndexOrder α) α rfl u

/-- Predicate stating that `g : Lp ℝ p volume` represents $D^\alpha f$ for $f \in L^p$. -/
def HasWeakMultiDerivAtLp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : Fin d → ℕ)
    (f : 𝔼[d] → ℝ) (g : 𝕃ℝ[d, p]) : Prop :=
  ∃ hf : MemLp f p volume,
    multiDerivDistr α (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (hf.toLp f))) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp g)
theorem hasWeakMultiDerivAtLp_def {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : Fin d → ℕ)
    (f : 𝔼[d] → ℝ) (g : 𝕃ℝ[d, p]) : HasWeakMultiDerivAtLp p α f g = (∃ hf : MemLp f p volume,
      multiDerivDistr α (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (hf.toLp f))) =
        Lp.toTemperedDistribution (Complex.ofRealCLM.compLp g)) := by rfl
@[simp, grind =] theorem hasWeakMultiDerivAtLp_iff {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α : Fin d → ℕ} {f : 𝔼[d] → ℝ} {g : 𝕃ℝ[d, p]} :
    HasWeakMultiDerivAtLp p α f g ↔ ∃ hf : MemLp f p volume,
      multiDerivDistr α (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (hf.toLp f))) =
        Lp.toTemperedDistribution (Complex.ofRealCLM.compLp g) := by rfl

theorem HasWeakMultiDerivAtLp.unique {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : Fin d → ℕ}
    {f : 𝔼[d] → ℝ} {g₁ g₂ : 𝕃ℝ[d, p]}
    (h₁ : HasWeakMultiDerivAtLp p α f g₁) (h₂ : HasWeakMultiDerivAtLp p α f g₂) : g₁ = g₂ := by
  obtain ⟨hf₁, eq₁⟩ := h₁; obtain ⟨hf₂, eq₂⟩ := h₂
  have htoLp : hf₁.toLp f = hf₂.toLp f := rfl; rw [htoLp, eq₂] at eq₁
  have hinj : Complex.ofRealCLM.compLp g₁ = Complex.ofRealCLM.compLp g₂ := by
    have hker : Complex.ofRealCLM.compLp g₁ - Complex.ofRealCLM.compLp g₂ ∈
        LinearMap.ker (Lp.toTemperedDistributionCLM ℂ (volume : Measure 𝔼[d]) p).toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
        Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistributionCLM_apply, sub_eq_zero]
      exact eq₁.symm
    rwa [Lp.ker_toTemperedDistributionCLM_eq_bot, Submodule.mem_bot, sub_eq_zero] at hker
  apply Lp.ext_iff.mpr
  filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp g₁),
    Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp g₂),
    Complex.ofRealCLM.coeFn_compLp g₁, Complex.ofRealCLM.coeFn_compLp g₂] with x hx1 hx2 hx3 hx4
  have heq : (Complex.reCLM.compLp (Complex.ofRealCLM.compLp g₁)) x =
      (Complex.reCLM.compLp (Complex.ofRealCLM.compLp g₂)) x := by rw [hinj]
  rw [hx1, hx2] at heq; simpa [hx3, hx4] using heq

/-- Multi-index Sobolev regularity predicate $f \in \mathcal{W}^{r, p}(\mathbb{R}^d)$. -/
def HasWeakMultiDerivLp (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℕ) (f : 𝔼[d] → ℝ) : Prop :=
  MemLp f p volume ∧ ∀ α : Fin d → ℕ, multiIndexOrder α ≤ r →
    ∃ g : 𝕃ℝ[d, p], HasWeakMultiDerivAtLp p α f g
theorem hasWeakMultiDerivLp_def (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℕ) (f : 𝔼[d] → ℝ) :
    HasWeakMultiDerivLp d p r f = (MemLp f p volume ∧ ∀ α : Fin d → ℕ, multiIndexOrder α ≤ r →
      ∃ g : 𝕃ℝ[d, p], HasWeakMultiDerivAtLp p α f g) := by rfl
@[simp, grind =] theorem hasWeakMultiDerivLp_iff {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℕ}
    {f : 𝔼[d] → ℝ} : HasWeakMultiDerivLp d p r f ↔ MemLp f p volume ∧
      ∀ α : Fin d → ℕ, multiIndexOrder α ≤ r → ∃ g : 𝕃ℝ[d, p], HasWeakMultiDerivAtLp p α f g :=
  by rfl

/-- Canonical representative $D^\alpha f \in L^p(\mathbb{R}^d)$ when `HasWeakMultiDerivAtLp`
holds. -/
noncomputable def weakMultiDerivLp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : Fin d → ℕ)
    (f : 𝔼[d] → ℝ) : 𝕃ℝ[d, p] :=
  @dite _ (∃ g, HasWeakMultiDerivAtLp p α f g) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)
theorem weakMultiDerivLp_def {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : Fin d → ℕ) (f : 𝔼[d] → ℝ) :
    weakMultiDerivLp p α f = @dite _ (∃ g, HasWeakMultiDerivAtLp p α f g)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

theorem weakMultiDerivLp_eq_of_hasWeakMultiDerivAtLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α : Fin d → ℕ} {f : 𝔼[d] → ℝ} {g : 𝕃ℝ[d, p]} (hg : HasWeakMultiDerivAtLp p α f g) :
    weakMultiDerivLp p α f = g := by
  have hex : ∃ g', HasWeakMultiDerivAtLp p α f g' := ⟨g, hg⟩
  rw [weakMultiDerivLp_def]; split_ifs; exact hex.choose_spec.unique hg

/-- Finite set of multi-indices $\alpha \in \{0, \dots, r\}^d$ with $|\alpha|_1 \le r$. -/
def multiIndicesLe (d r : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (r + 1)).filter fun α ↦ multiIndexOrder α ≤ r
theorem multiIndicesLe_def (d r : ℕ) : multiIndicesLe d r = (Fintype.piFinset fun _ : Fin d ↦
    Finset.range (r + 1)).filter fun α ↦ multiIndexOrder α ≤ r := by rfl
@[simp, grind =] theorem mem_multiIndicesLe {d r : ℕ} {α : Fin d → ℕ} :
    α ∈ multiIndicesLe d r ↔ multiIndexOrder α ≤ r := by
  rw [multiIndicesLe_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hi := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (f := α)
  rw [← multiIndexOrder_def] at hi; omega

/-- Finite set of multi-indices $\alpha \in \{0, \dots, r\}^d$ with $|\alpha|_1 = r$. -/
def multiIndicesEq (d r : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (r + 1)).filter fun α ↦ multiIndexOrder α = r
theorem multiIndicesEq_def (d r : ℕ) : multiIndicesEq d r = (Fintype.piFinset fun _ : Fin d ↦
    Finset.range (r + 1)).filter fun α ↦ multiIndexOrder α = r := by rfl
@[simp, grind =] theorem mem_multiIndicesEq {d r : ℕ} {α : Fin d → ℕ} :
    α ∈ multiIndicesEq d r ↔ multiIndexOrder α = r := by
  rw [multiIndicesEq_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hi := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (f := α)
  rw [← multiIndexOrder_def] at hi; omega

/-- Multi-index Sobolev norm $\|f\|_{\mathcal{W}^{r, p}}$. -/
noncomputable def sobolevWNorm (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℕ) (f : 𝔼[d] → ℝ) : ℝ :=
  ∑ α ∈ multiIndicesLe d r, ‖weakMultiDerivLp p α f‖
theorem sobolevWNorm_def (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℕ) (f : 𝔼[d] → ℝ) :
    sobolevWNorm d p r f = ∑ α ∈ multiIndicesLe d r, ‖weakMultiDerivLp p α f‖ := by rfl

/-- Multi-index Sobolev seminorm $|f|_{r, p}$. -/
noncomputable def sobolevWSeminorm (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℕ) (f : 𝔼[d] → ℝ) : ℝ :=
  ∑ α ∈ multiIndicesEq d r, ‖weakMultiDerivLp p α f‖
theorem sobolevWSeminorm_def (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℕ) (f : 𝔼[d] → ℝ) :
    sobolevWSeminorm d p r f = ∑ α ∈ multiIndicesEq d r, ‖weakMultiDerivLp p α f‖ := by rfl

theorem hasWeakMultiDerivLp_iff_memSobolev {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (r : ℕ) {f : 𝔼[d] → ℝ} (hf : MemLp f p volume) :
    HasWeakMultiDerivLp d p r f ↔ MemSobolev (r : ℝ) p
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (hf.toLp f))) := by
  have hgen : ∀ k : ℕ, ∀ u : 𝕃ℝ[d, p],
      (∀ α : Fin d → ℕ, multiIndexOrder α ≤ k → ∃ g : 𝕃ℝ[d, p],
        multiDerivDistr α (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) =
          Lp.toTemperedDistribution (Complex.ofRealCLM.compLp g)) ↔
        MemSobolev (k : ℝ) p (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) := by
    intro k; induction k with
    | zero =>
      intro u; simp only [CharP.cast_eq_zero]
      refine ⟨fun _ ↦ memSobolev_zero_iff.mpr ⟨_, rfl⟩, fun _ α hα ↦ ?_⟩
      have hα0 : α = 0 := by
        ext i; exact Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hα)
      subst hα0; exact ⟨u, by simp⟩
    | succ k ih =>
      intro u; rw [Nat.cast_succ]; constructor
      · intro hderiv
        have hk := (ih u).mp fun α hα ↦ hderiv α (hα.trans (Nat.le_succ k))
        refine memSobolev_add_one_of_lineDerivOp hp hp_top (EuclideanSpace.basisFun (Fin d) ℝ) hk
          fun i ↦ ?_
        rw [EuclideanSpace.basisFun_apply (Fin d) ℝ i]
        obtain ⟨u_i, hu_i⟩ := hderiv (Pi.single i (1 : ℕ)) (by simp)
        rw [multiDerivDistr_single,
          LineDeriv.lineDerivOpCLM_apply (R := ℂ) (E := 𝕋[d])] at hu_i
        rw [hu_i]; refine (ih u_i).mp fun β hβ ↦ ?_
        obtain ⟨g, hg⟩ := hderiv (β + Pi.single i (1 : ℕ))
          (by rw [multiIndexOrder_add, multiIndexOrder_single]; omega)
        rw [multiDerivDistr_add, ContinuousLinearMap.comp_apply, multiDerivDistr_single,
          LineDeriv.lineDerivOpCLM_apply (R := ℂ) (E := 𝕋[d]), hu_i] at hg
        exact ⟨g, hg⟩
      · intro hsob α hα
        by_cases hα0 : multiIndexOrder α = 0
        · have h0 : α = 0 := by
            ext i; exact Nat.eq_zero_of_le_zero
              ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hα0.le)
          subst h0; exact ⟨u, by simp⟩
        · obtain ⟨i, γ, hdecomp, hord⟩ := exists_single_decomp_of_pos (Nat.pos_of_ne_zero hα0)
          have hdi : MemSobolev (k : ℝ) p (∂_{EuclideanSpace.single i (1 : ℝ)}
              (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u))) := by
            simpa using hsob.lineDerivOp_of_one_lt hp hp_top
              (m := EuclideanSpace.single i (1 : ℝ))
          obtain ⟨u_i, hu_i⟩ :=
            Lp.exists_lineDerivOp_toTemperedDistribution_ofReal_eq_of_memSobolev_zero u
              (EuclideanSpace.single i (1 : ℝ)) (hdi.mono_of_one_lt hp hp_top (Nat.cast_nonneg k))
          obtain ⟨g, hg⟩ := (ih u_i).mpr (hu_i ▸ hdi) γ (by omega)
          rw [add_comm] at hdecomp; refine ⟨g, ?_⟩
          rw [hdecomp, multiDerivDistr_add, ContinuousLinearMap.comp_apply,
            multiDerivDistr_single, LineDeriv.lineDerivOpCLM_apply (R := ℂ) (E := 𝕋[d]), hu_i, hg]
  rw [hasWeakMultiDerivLp_iff]
  exact ⟨fun h ↦ (hgen r (hf.toLp f)).mp fun α hα ↦ let ⟨g, _, hg⟩ := h.2 α hα; ⟨g, hg⟩,
    fun h ↦ ⟨hf, fun α hα ↦ let ⟨g, hg⟩ := (hgen r (hf.toLp f)).mpr h α hα; ⟨g, hf, hg⟩⟩⟩

theorem hasWeakMultiDerivLp_iff_exists_wkp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (r : ℕ) {f : 𝔼[d] → ℝ} :
    HasWeakMultiDerivLp d p r f ↔ ∃ w : TauCeti.Wkp volume ⊤ p r,
      (TauCeti.Wkp.value r w : 𝔼[d] → ℝ) =ᵐ[volume] f := by
  constructor
  · intro hf_sob
    obtain ⟨w, hw⟩ := (Lp.memSobolev_natCast_iff_exists_wkp_value_eq hp hp_top r
      (hf_sob.1.toLp f)).mp ((hasWeakMultiDerivLp_iff_memSobolev hp hp_top r hf_sob.1).mp hf_sob)
    exact ⟨w, hw.trans hf_sob.1.coeFn_toLp⟩
  · rintro ⟨w, hw⟩
    have hvol : (volume : Measure 𝔼[d]) =
        volume.restrict ((⊤ : TopologicalSpace.Opens 𝔼[d]) : Set 𝔼[d]) := by simp
    have hw_lp : MemLp (TauCeti.Wkp.value r w : 𝔼[d] → ℝ) p volume :=
      Eq.mp (congrArg (fun μ ↦ MemLp (TauCeti.Wkp.value r w : 𝔼[d] → ℝ) p μ) hvol.symm)
        (Lp.memLp (TauCeti.Wkp.value r w))
    have hf : MemLp f p volume := hw_lp.ae_eq hw
    exact (hasWeakMultiDerivLp_iff_memSobolev hp hp_top r hf).mpr
      ((Lp.memSobolev_natCast_iff_exists_wkp_value_eq hp hp_top r (hf.toLp f)).mpr
        ⟨w, hw.trans hf.coeFn_toLp.symm⟩)

/-- Generalized Sobolev-type ball $\mathcal{B}_{r, \rho}$ with explicit `Integrable` guards. -/
def SobolevTypeBall (d : ℕ) (r ρ : ℝ) : Set (𝔼[d] → ℝ) :=
  {f | MemLp f 2 volume ∧ Integrable (angularFourier f) volume ∧
    Integrable (fun ω ↦ ‖ω‖ ^ r * ‖angularFourier f ω‖ ^ ρ) volume ∧
    (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖angularFourier f ω‖ ≤ 1 ∧
    (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖ω‖ ^ r * ‖angularFourier f ω‖ ^ ρ ≤ 1}
theorem sobolevTypeBall_def (d : ℕ) (r ρ : ℝ) : SobolevTypeBall d r ρ =
    {f | MemLp f 2 volume ∧ Integrable (angularFourier f) volume ∧
      Integrable (fun ω ↦ ‖ω‖ ^ r * ‖angularFourier f ω‖ ^ ρ) volume ∧
      (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖angularFourier f ω‖ ≤ 1 ∧
      (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖ω‖ ^ r * ‖angularFourier f ω‖ ^ ρ ≤ 1} := by rfl
@[simp, grind =] theorem mem_sobolevTypeBall_iff {d : ℕ} {r ρ : ℝ} {f : 𝔼[d] → ℝ} :
    f ∈ SobolevTypeBall d r ρ ↔ MemLp f 2 volume ∧ Integrable (angularFourier f) volume ∧
      Integrable (fun ω ↦ ‖ω‖ ^ r * ‖angularFourier f ω‖ ^ ρ) volume ∧
      (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖angularFourier f ω‖ ≤ 1 ∧
      (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖ω‖ ^ r * ‖angularFourier f ω‖ ^ ρ ≤ 1 := by rfl

/-- Barron's first-moment Fourier space $P_1$. -/
def BarronP1Space (d : ℕ) : Set (𝔼[d] → ℝ) :=
  {f | MemLp f 2 volume ∧ Integrable (fun ω ↦ ‖ω‖ * ‖angularFourier f ω‖) volume}
theorem barronP1Space_def (d : ℕ) : BarronP1Space d =
    {f | MemLp f 2 volume ∧ Integrable (fun ω ↦ ‖ω‖ * ‖angularFourier f ω‖) volume} := by rfl
@[simp, grind =] theorem mem_barronP1Space_iff {d : ℕ} {f : 𝔼[d] → ℝ} :
    f ∈ BarronP1Space d ↔
      MemLp f 2 volume ∧ Integrable (fun ω ↦ ‖ω‖ * ‖angularFourier f ω‖) volume := by rfl

theorem integrable_angularFourier_of_mem_barronP1Space {d : ℕ} {f : 𝔼[d] → ℝ}
    (hf : f ∈ BarronP1Space d) : Integrable (angularFourier f) volume := by
  obtain ⟨hf₂, hf_mom⟩ := hf
  have hF₂ : MemLp (angularFourier f) 2 volume := memLp_angularFourier hf₂
  have : IsFiniteMeasure (volume.restrict (freqCube d 1)) :=
    isFiniteMeasure_restrict.mpr (volume_freqCube_lt_top d 1).ne
  have hint_in : Integrable ((freqCube d 1).indicator (angularFourier f)) volume :=
    (integrable_indicator_iff (measurableSet_freqCube d 1)).mpr
      ((hF₂.restrict (freqCube d 1)).integrable one_le_two)
  have hint_out : Integrable ((freqCube d 1)ᶜ.indicator (angularFourier f)) volume := by
    refine hf_mom.mono' (hF₂.aestronglyMeasurable.indicator (measurableSet_freqCube d 1).compl)
      (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ (freqCube d 1)ᶜ
    · rw [Set.indicator_of_mem hω]
      nlinarith [lt_norm_of_notMem_freqCube hω, norm_nonneg (angularFourier f ω)]
    · rw [Set.indicator_of_notMem hω, norm_zero]; positivity
  rw [← Set.indicator_self_add_compl (freqCube d 1) (angularFourier f)]
  exact hint_in.add hint_out

theorem integral_norm_angularFourier_le_of_mem_barronP1Space {d : ℕ} {f : 𝔼[d] → ℝ}
    (hf : f ∈ BarronP1Space d) : ∫ ω, ‖angularFourier f ω‖ ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt (∫ x, (f x) ^ 2) +
        ∫ ω, ‖ω‖ * ‖angularFourier f ω‖ := by
  have hint_F := integrable_angularFourier_of_mem_barronP1Space hf; obtain ⟨hf₂, hf_mom⟩ := hf
  rw [← integral_add_compl (measurableSet_freqCube d 1) hint_F.norm]; refine add_le_add ?_ ?_
  · have : IsFiniteMeasure (volume.restrict (freqCube d 1)) :=
      isFiniteMeasure_restrict.mpr (volume_freqCube_lt_top d 1).ne
    let g : 𝔼[d] → ℝ := fun ω ↦ ‖angularFourier f ω‖
    have hg_int : IntegrableOn g (freqCube d 1) volume := hint_F.norm.integrableOn
    have hg_sq_whole : Integrable (fun ω ↦ g ω ^ 2) volume :=
      (memLp_angularFourier hf₂).norm.integrable_sq
    have hg_sq_int : IntegrableOn (fun ω ↦ g ω ^ 2) (freqCube d 1) volume :=
      hg_sq_whole.integrableOn
    let I₁ : ℝ := ∫ ω in freqCube d 1, g ω
    let I₂ : ℝ := ∫ ω in freqCube d 1, g ω ^ 2
    let V : ℝ := (2 : ℝ) ^ d
    have hV_eq : volume.real (freqCube d 1) = V := by simp [V, Measure.real, volume_freqCube]
    have hV_pos : 0 < V := by positivity
    have hquad_nn : 0 ≤ ∫ ω in freqCube d 1, (I₁ - V * g ω) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hquad_eq : (∫ ω in freqCube d 1, (I₁ - V * g ω) ^ 2) = V * (V * I₂ - I₁ ^ 2) := by
      have hexp : (fun ω ↦ (I₁ - V * g ω) ^ 2) =
          fun ω ↦ (I₁ ^ 2 - (2 * V * I₁) * g ω) + V ^ 2 * g ω ^ 2 := by ext ω; ring
      have h1 : IntegrableOn (fun ω ↦ I₁ ^ 2 - (2 * V * I₁) * g ω) (freqCube d 1) volume :=
        (integrable_const (I₁ ^ 2)).sub (hg_int.const_mul _)
      have h2 : IntegrableOn (fun ω ↦ V ^ 2 * g ω ^ 2) (freqCube d 1) volume :=
        hg_sq_int.const_mul _
      have h1a : IntegrableOn (fun _ ↦ I₁ ^ 2) (freqCube d 1) volume := integrable_const _
      have h1b : IntegrableOn (fun ω ↦ (2 * V * I₁) * g ω) (freqCube d 1) volume :=
        hg_int.const_mul _
      rw [hexp, integral_add h1 h2, integral_sub h1a h1b, setIntegral_const, integral_const_mul,
        integral_const_mul, hV_eq, smul_eq_mul]; ring
    have hI₁_sq : I₁ ^ 2 ≤ V * I₂ := by nlinarith
    have hI₁_le : I₁ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.sqrt I₂ := by
      have hsqrt := Real.sqrt_le_sqrt hI₁_sq
      rw [Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _), Real.sqrt_mul hV_pos.le,
        show V = ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
            show (d : ℝ) / 2 * (2 : ℕ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast],
        Real.sqrt_sq (by positivity)] at hsqrt; exact hsqrt
    have hpi : 0 < 2 * Real.pi := by positivity
    have hI₂_le : I₂ ≤ (2 * Real.pi) ^ (d : ℝ) * ∫ x, (f x) ^ 2 := by
      refine (setIntegral_le_integral hg_sq_whole (.of_forall fun _ ↦ sq_nonneg _)).trans_eq ?_
      have hmul := congrArg ((2 * Real.pi) ^ (d : ℝ) * ·) (integral_norm_sq_angularFourier hf₂)
      rwa [← mul_assoc, ← Real.rpow_add hpi, show (d : ℝ) + -(d : ℝ) = 0 by ring, Real.rpow_zero,
        one_mul] at hmul
    refine hI₁_le.trans ?_; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hI₂_le).trans_eq ?_) (by positivity)
    rw [Real.sqrt_mul (by positivity)]; congr 1
    rw [show (2 * Real.pi) ^ (d : ℝ) = ((2 * Real.pi) ^ ((d : ℝ) / 2)) ^ 2 by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpi.le]; congr 1; push_cast; ring,
      Real.sqrt_sq (by positivity)]
  · refine (setIntegral_mono_on hint_F.norm.integrableOn hf_mom.integrableOn
      (measurableSet_freqCube d 1).compl fun ω hω ↦ ?_).trans
      (setIntegral_le_integral hf_mom (.of_forall fun _ ↦ by positivity))
    nlinarith [lt_norm_of_notMem_freqCube hω, norm_nonneg (angularFourier f ω)]

theorem exists_pos_smul_mem_sobolevTypeBall_of_mem_barronP1Space {d : ℕ} {f : 𝔼[d] → ℝ}
    (hf : f ∈ BarronP1Space d) : ∃ c : ℝ, 0 < c ∧ c • f ∈ SobolevTypeBall d 1 1 := by
  have hint_F := integrable_angularFourier_of_mem_barronP1Space hf; obtain ⟨hf₂, hf_mom⟩ := hf
  let A₁ : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖angularFourier f ω‖
  let A₂ : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, ‖ω‖ * ‖angularFourier f ω‖
  let M : ℝ := max 1 (max A₁ A₂)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let c : ℝ := M⁻¹; have hc_pos : 0 < c := inv_pos.mpr hM_pos
  have hsmul_ae := angularFourier_smul_ae hf₂ c
  have hnorm_ae : (fun ω ↦ ‖angularFourier (c • f) ω‖) =ᵐ[volume]
      fun ω ↦ c * ‖angularFourier f ω‖ := by
    filter_upwards [hsmul_ae] with ω hω
    rw [hω, Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le]
  have hmom_ae : (fun ω ↦ ‖ω‖ ^ (1 : ℝ) * ‖angularFourier (c • f) ω‖ ^ (1 : ℝ)) =ᵐ[volume]
      fun ω ↦ c * (‖ω‖ * ‖angularFourier f ω‖) := by
    filter_upwards [hnorm_ae] with ω hω; rw [Real.rpow_one, Real.rpow_one, hω]; ring
  refine ⟨c, hc_pos, hf₂.const_smul c, (hint_F.smul (c : ℂ)).congr
    (by filter_upwards [hsmul_ae] with ω hω; simp [hω]),
    (hf_mom.const_mul c).congr hmom_ae.symm, ?_, ?_⟩
  · rw [integral_congr_ae hnorm_ae, integral_const_mul, ← mul_assoc,
      mul_comm ((2 * Real.pi) ^ (-(d : ℝ))) c, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((le_max_left A₁ A₂).trans (le_max_right 1 _))
      hc_pos.le).trans_eq (inv_mul_cancel₀ hM_pos.ne')
  · rw [integral_congr_ae hmom_ae, integral_const_mul, ← mul_assoc,
      mul_comm ((2 * Real.pi) ^ (-(d : ℝ))) c, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((le_max_right A₁ A₂).trans (le_max_right 1 _))
      hc_pos.le).trans_eq (inv_mul_cancel₀ hM_pos.ne')

/-- Fourier-weighted Hilbert norm $\|f\|_{\mathcal{B}_{2r, 2}}$. -/
noncomputable def sobolevBallNorm (d : ℕ) (r : ℝ) (f : 𝔼[d] → ℝ) : ℝ :=
  Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * ∫ ω, (1 + ‖ω‖ ^ (2 * r)) * ‖angularFourier f ω‖ ^ 2)
theorem sobolevBallNorm_def (d : ℕ) (r : ℝ) (f : 𝔼[d] → ℝ) : sobolevBallNorm d r f =
    Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) *
      ∫ ω, (1 + ‖ω‖ ^ (2 * r)) * ‖angularFourier f ω‖ ^ 2) := by rfl
theorem sobolevBallNorm_nonneg (d : ℕ) (r : ℝ) (f : 𝔼[d] → ℝ) :
    0 ≤ sobolevBallNorm d r f := Real.sqrt_nonneg _

theorem integrable_sobolevBallNorm_integrand {d : ℕ} {r : ℝ} {f : 𝔼[d] → ℝ}
    (hf : f ∈ SobolevTypeBall d (2 * r) 2) :
    Integrable (fun ω ↦ (1 + ‖ω‖ ^ (2 * r)) * ‖angularFourier f ω‖ ^ 2) volume := by
  obtain ⟨hf₂, -, hf_mom, -, -⟩ := hf
  have hsq : Integrable (fun ω ↦ ‖angularFourier f ω‖ ^ 2) volume :=
    (memLp_angularFourier hf₂).norm.integrable_sq
  have hmom' : Integrable (fun ω ↦ ‖ω‖ ^ (2 * r) * ‖angularFourier f ω‖ ^ 2) volume :=
    hf_mom.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.rpow_two])
  exact (hsq.add hmom').congr (.of_forall fun ω ↦ by simp only [Pi.add_apply]; ring)

/-! ### 6. Scaled Bernstein $s$-ellipses on $[-M, M]$ -/

/-- Scaled semi-major axis $a_s^M = M \frac{s + s^{-1}}{2}$ of $E_s^M$. -/
noncomputable def bernsteinSemiMajorScaled (M s : ℝ) : ℝ := M * ((s + s⁻¹) / 2)
theorem bernsteinSemiMajorScaled_def (M s : ℝ) :
    bernsteinSemiMajorScaled M s = M * ((s + s⁻¹) / 2) := by rfl
theorem bernsteinSemiMajorScaled_eq_mul (M s : ℝ) :
    bernsteinSemiMajorScaled M s = M * Complex.bernsteinSemiMajor s := by
  rw [bernsteinSemiMajorScaled_def, Complex.bernsteinSemiMajor_def]
theorem bernsteinSemiMajorScaled_pos {M s : ℝ} (hM : 0 < M) (hs : 0 < s) :
    0 < bernsteinSemiMajorScaled M s := by
  rw [bernsteinSemiMajorScaled_eq_mul]; exact mul_pos hM (Complex.bernsteinSemiMajor_pos hs)

/-- Scaled semi-minor axis $b_s^M = M \frac{s - s^{-1}}{2}$ of $E_s^M$. -/
noncomputable def bernsteinSemiMinorScaled (M s : ℝ) : ℝ := M * ((s - s⁻¹) / 2)
theorem bernsteinSemiMinorScaled_def (M s : ℝ) :
    bernsteinSemiMinorScaled M s = M * ((s - s⁻¹) / 2) := by rfl
theorem bernsteinSemiMinorScaled_eq_mul (M s : ℝ) :
    bernsteinSemiMinorScaled M s = M * Complex.bernsteinSemiMinor s := by
  rw [bernsteinSemiMinorScaled_def, Complex.bernsteinSemiMinor_def]
theorem bernsteinSemiMinorScaled_pos {M s : ℝ} (hM : 0 < M) (hs : 1 < s) :
    0 < bernsteinSemiMinorScaled M s := by
  rw [bernsteinSemiMinorScaled_eq_mul]; exact mul_pos hM (Complex.bernsteinSemiMinor_pos hs)

/-- Boundary curve $E_s^M$ of the Bernstein $s$-ellipse on $[-M, M]$. -/
def bernsteinEllipseCurve (M s : ℝ) : Set ℂ :=
  {z : ℂ | (z.re / bernsteinSemiMajorScaled M s) ^ 2 +
    (z.im / bernsteinSemiMinorScaled M s) ^ 2 = 1}
theorem bernsteinEllipseCurve_def (M s : ℝ) : bernsteinEllipseCurve M s =
    {z : ℂ | (z.re / bernsteinSemiMajorScaled M s) ^ 2 +
      (z.im / bernsteinSemiMinorScaled M s) ^ 2 = 1} := by rfl
@[simp, grind =] theorem mem_bernsteinEllipseCurve_iff {M s : ℝ} {z : ℂ} :
    z ∈ bernsteinEllipseCurve M s ↔ (z.re / bernsteinSemiMajorScaled M s) ^ 2 +
      (z.im / bernsteinSemiMinorScaled M s) ^ 2 = 1 := by rfl

/-- Open Bernstein $s$-ellipse region on $[-M, M]$. -/
def openBernsteinEllipse (M s : ℝ) : Set ℂ :=
  {z : ℂ | (z.re / bernsteinSemiMajorScaled M s) ^ 2 +
    (z.im / bernsteinSemiMinorScaled M s) ^ 2 < 1}
theorem openBernsteinEllipse_def (M s : ℝ) : openBernsteinEllipse M s =
    {z : ℂ | (z.re / bernsteinSemiMajorScaled M s) ^ 2 +
      (z.im / bernsteinSemiMinorScaled M s) ^ 2 < 1} := by rfl
@[simp, grind =] theorem mem_openBernsteinEllipse_iff {M s : ℝ} {z : ℂ} :
    z ∈ openBernsteinEllipse M s ↔ (z.re / bernsteinSemiMajorScaled M s) ^ 2 +
      (z.im / bernsteinSemiMinorScaled M s) ^ 2 < 1 := by rfl

/-- Closed Bernstein $s$-ellipse region on $[-M, M]$. -/
def closedBernsteinEllipse (M s : ℝ) : Set ℂ :=
  {z : ℂ | (z.re / bernsteinSemiMajorScaled M s) ^ 2 +
    (z.im / bernsteinSemiMinorScaled M s) ^ 2 ≤ 1}
theorem closedBernsteinEllipse_def (M s : ℝ) : closedBernsteinEllipse M s =
    {z : ℂ | (z.re / bernsteinSemiMajorScaled M s) ^ 2 +
      (z.im / bernsteinSemiMinorScaled M s) ^ 2 ≤ 1} := by rfl
@[simp, grind =] theorem mem_closedBernsteinEllipse_iff {M s : ℝ} {z : ℂ} :
    z ∈ closedBernsteinEllipse M s ↔ (z.re / bernsteinSemiMajorScaled M s) ^ 2 +
      (z.im / bernsteinSemiMinorScaled M s) ^ 2 ≤ 1 := by rfl

theorem closedBernsteinEllipse_eq_union (M s : ℝ) :
    closedBernsteinEllipse M s = openBernsteinEllipse M s ∪ bernsteinEllipseCurve M s := by
  ext z; simp [le_iff_lt_or_eq]

theorem openBernsteinEllipse_eq_image_bernsteinEllipse {M s : ℝ} (hM : 0 < M) (hs : 1 < s) :
    openBernsteinEllipse M s = (fun w : ℂ ↦ (M : ℂ) * w) '' Complex.bernsteinEllipse s := by
  have hM_ne : M ≠ 0 := hM.ne'
  have hMc_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_ne
  ext z; rw [mem_openBernsteinEllipse_iff, bernsteinSemiMajorScaled_eq_mul,
    bernsteinSemiMinorScaled_eq_mul]
  refine ⟨fun hz ↦ ⟨z / (M : ℂ), (Complex.mem_bernsteinEllipse_iff hs).mpr ?_,
      mul_div_cancel₀ z hMc_ne⟩, ?_⟩
  · rwa [Complex.div_ofReal_re, div_div, Complex.div_ofReal_im, div_div]
  · rintro ⟨w, hw, rfl⟩; have hw' := (Complex.mem_bernsteinEllipse_iff hs).mp hw
    rwa [Complex.re_ofReal_mul, mul_div_mul_left _ _ hM_ne,
      Complex.im_ofReal_mul, mul_div_mul_left _ _ hM_ne]

end Papers.arxiv_2301_04605
