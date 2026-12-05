module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads Stehr, Anders Rønn-Nielsen, "Extremes
   of regularly varying stochastic volatility fields", arXiv:2301.10113v1,
   https://arxiv.org/abs/2301.10113v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.GarchVolatility.Basic
public import PaperLib.Probability.ExtremeValue.GarchVolatility.ClusterFunctional
public import PaperLib.Probability.ExtremeValue.GarchVolatility.GeometricMixing
public import PaperLib.Probability.ExtremeValue.GarchVolatility.PerpetuityTail
public import PaperLib.Probability.ExtremeValue.GarchVolatility.RegularVariation
public import Papers.arxiv_2301_10113.SpectralLimit

import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Example 2 and Section 8: GARCH(1,1) Volatility Field

Bridges the one-dimensional stationary causal GARCH(1,1) volatility process
`ProbabilityTheory.garchVol` onto the `d = 1` random-field framework (`Fin 1 → ℤ`) of
Stehr & Rønn-Nielsen (`arXiv:2301.10113v1`), proving unconditionally under standard Lean axioms:

* **1D field embedding & spectral sphere equivalence**: `garchVolField`, `cubeFinEquiv`,
  `cubeVecEquiv`, `garchSphereSpectralMeasure`, stationarity (`isStationaryField_garchVolField`),
  and one-sided tail balance (`hasTailBalance_garchVolField` with `p = 1`).
* **Example 2 (`\label{ex:garch}`, Section 3, L509–534 & L669–671)**: multivariate regular
  variation of index `2 * α` (`garchVolField_regularlyVarying`), geometric box-separated strong
  mixing (`garchVolField_isBoxSeparatedStrongMixing`), mixing-scale construction
  (`garchVolField_mixingRate_cond`), anti-clustering (`garchVolField_antiClustering`), and full
  verification of `SatisfiesSVFieldAssumptions` via `SatisfiesSVFieldAssumptions.of_self`
  (`satisfiesSVFieldAssumptions_garchVolField` and
  `exists_kestenExponent_satisfiesSVFieldAssumptions_garchVolField`).
* **Section 8 Lemma (`\label{sec:garch}`, L1445–1494, repaired)**: forward-product cluster
  functional `garchForwardEta` with exponent `2 * α` and per-index truncation `1_{|Y_v| ≤ K}`,
  exact a.e. equality with the truncated spectral functional (`lem_garch_etaTrunc_eq` and
  `lem_garch_etaField_trunc_eq`), and its unconditional double-expectation specialization for
  ergodic modulating fields (`lem_garch_etaTrunc_ergodic_eq`).
-/

public section

open Filter Function MeasureTheory PaperLib.MeasureTheory PaperLib.ProbabilityTheory
  ProbabilityTheory Set
open scoped Asymptotics BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2301_10113

/-! ### 1. 1D Field Embedding and Spectral Sphere Equivalence -/

section GarchFieldEmbedding

variable {Ω : Type*}

/-- One-dimensional GARCH(1,1) volatility random field `v ↦ garchVol α₀ α₁ β₁ ξ (v 0)` on
`Fin 1 → ℤ`. -/
noncomputable def garchVolField (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : Fin 1 → ℤ) (ω : Ω) : ℝ :=
  ProbabilityTheory.garchVol α₀ α₁ β₁ ξ (v 0) ω

/-- Definitional unfolding of `garchVolField`. -/
lemma garchVolField_def (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : Fin 1 → ℤ) (ω : Ω) :
    garchVolField α₀ α₁ β₁ ξ v ω = ProbabilityTheory.garchVol α₀ α₁ β₁ ξ (v 0) ω := by rfl

@[simp, grind =]
lemma garchVolField_apply (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : Fin 1 → ℤ) (ω : Ω) :
    garchVolField α₀ α₁ β₁ ξ v ω = ProbabilityTheory.garchVol α₀ α₁ β₁ ξ (v 0) ω := by rfl

/-- Nonnegativity of `garchVolField`. -/
lemma garchVolField_nonneg (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (v : Fin 1 → ℤ) (ω : Ω) :
    0 ≤ garchVolField α₀ α₁ β₁ ξ v ω :=
  ProbabilityTheory.garchVol_nonneg α₀ α₁ β₁ ξ (v 0) ω

/-- Measurability of each coordinate of `garchVolField`. -/
lemma measurable_garchVolField [MeasurableSpace Ω] (α₀ : ℝ) {α₁ β₁ : ℝ} (hα₁ : 0 ≤ α₁)
    (hβ₁ : 0 ≤ β₁) {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (v : Fin 1 → ℤ) :
    Measurable (garchVolField α₀ α₁ β₁ ξ v) :=
  ProbabilityTheory.measurable_garchVol α₀ hα₁ hβ₁ hξ_meas (v 0)

/-- Strict stationarity of `garchVolField` as a random field on `Fin 1 → ℤ`. -/
theorem isStationaryField_garchVolField [MeasurableSpace Ω] {P : Measure Ω} (α₀ : ℝ)
    {α₁ β₁ : ℝ} (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) {ξ : ℤ → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P) :
    IsStationaryField P (garchVolField α₀ α₁ β₁ ξ) := by
  rw [isStationaryField_iff_identDistrib_shift]
  refine ⟨fun v ↦ (measurable_garchVolField α₀ hα₁ hβ₁ hξ_meas v).aemeasurable, fun h ↦ ?_⟩
  have hF : Measurable (fun (f : ℤ → ℝ) (u : Fin 1 → ℤ) ↦ f (u 0)) :=
    measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (u 0)
  have hid := (ProbabilityTheory.identDistrib_garchVol_shift α₀ hα₁ hβ₁ hξ_ind hξ_id (h 0)).comp hF
  have h1 : ((fun (f : ℤ → ℝ) (u : Fin 1 → ℤ) ↦ f (u 0)) ∘
      fun ω v ↦ ProbabilityTheory.garchVol α₀ α₁ β₁ ξ (v + h 0) ω) =
      fun ω u ↦ garchVolField α₀ α₁ β₁ ξ (u + h) ω :=
    funext fun ω ↦ funext fun u ↦ rfl
  have h2 : ((fun (f : ℤ → ℝ) (u : Fin 1 → ℤ) ↦ f (u 0)) ∘
      fun ω v ↦ ProbabilityTheory.garchVol α₀ α₁ β₁ ξ v ω) =
      fieldMap (garchVolField α₀ α₁ β₁ ξ) :=
    funext fun ω ↦ funext fun u ↦ by simp [fieldMap_apply, garchVolField_apply]
  rwa [h1, h2] at hid

/-- One-sided tail balance `HasTailBalance P (garchVolField α₀ α₁ β₁ ξ 0) 1` (since `Z_v ≥ 0`). -/
theorem hasTailBalance_garchVolField [MeasurableSpace Ω] (P : Measure Ω)
    (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) :
    HasTailBalance P (garchVolField α₀ α₁ β₁ ξ 0) 1 := by
  rw [hasTailBalance_iff]
  refine ⟨⟨zero_lt_one, le_rfl⟩, ?_⟩
  rw [sub_self, zero_div]
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  have hempty : {ω | garchVolField α₀ α₁ β₁ ξ 0 ω < -x} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    linarith [garchVolField_nonneg α₀ α₁ β₁ ξ 0 ω]
  dsimp only
  rw [hempty, measureReal_empty, zero_div]

/-- Independence between `Y` and the innovation sequence `ξ` implies independence between
`fieldMap Y` and `fieldMap (garchVolField α₀ α₁ β₁ ξ)`. -/
theorem indepFun_fieldMap_garchVolField_of_indepFun_innov [MeasurableSpace Ω] {P : Measure Ω}
    (α₀ : ℝ) {α₁ β₁ : ℝ} (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) {ξ : ℤ → Ω → ℝ}
    {Y : (Fin 1 → ℤ) → Ω → ℝ}
    (hYξ : IndepFun (fieldMap Y) (fun ω (u : ℤ) ↦ ξ u ω) P) :
    IndepFun (fieldMap Y) (fieldMap (garchVolField α₀ α₁ β₁ ξ)) P := by
  let G : (ℤ → ℝ) → (Fin 1 → ℤ) → ℝ :=
    fun f v ↦ ProbabilityTheory.garchVol α₀ α₁ β₁ (fun u g ↦ g u) (v 0) f
  have hG_meas : Measurable G := measurable_pi_iff.mpr fun v ↦
    ProbabilityTheory.measurable_garchVol α₀ hα₁ hβ₁ (fun u ↦ measurable_pi_apply u) (v 0)
  have hcomp : G ∘ (fun ω (u : ℤ) ↦ ξ u ω) = fieldMap (garchVolField α₀ α₁ β₁ ξ) := by
    ext ω v
    simp [G, fieldMap_apply, garchVolField_apply, ProbabilityTheory.garchVol_apply,
      ProbabilityTheory.garchSqSeries_apply, ProbabilityTheory.garchFactor_apply]
  simpa only [Function.id_comp, hcomp] using hYξ.comp measurable_id hG_meas

/-- Canonical bijection `{v : Fin 1 → ℤ // v ∈ latticeCube 0 m} ≃ Fin (2 * m + 1)` mapping
`v ↦ v 0 + m` and `k ↦ (fun _ ↦ k - m)`. -/
def cubeFinEquiv (m : ℕ) :
    {v : Fin 1 → ℤ // v ∈ latticeCube (0 : Fin 1 → ℤ) m} ≃ Fin (2 * m + 1) where
  toFun v := ⟨(v.1 0 + (m : ℤ)).toNat, by
    have hv := (mem_latticeCube_iff_le_sub_le.mp v.2) 0
    simp only [Pi.zero_apply, zero_sub, zero_add] at hv
    omega⟩
  invFun k := ⟨fun _ ↦ (k.1 : ℤ) - (m : ℤ), mem_latticeCube_iff_le_sub_le.mpr fun _ ↦ by
    simp only [Pi.zero_apply, zero_sub, zero_add]
    omega⟩
  left_inv v := by
    ext i
    have hi : i = 0 := Fin.eq_zero i; subst hi
    have hv := (mem_latticeCube_iff_le_sub_le.mp v.2) 0
    simp only [Pi.zero_apply, zero_sub, zero_add] at hv
    dsimp; omega
  right_inv k := by ext; dsimp; omega

/-- Integer coordinate formula for `cubeFinEquiv`. -/
lemma cubeFinEquiv_apply_val (m : ℕ)
    (v : {v : Fin 1 → ℤ // v ∈ latticeCube (0 : Fin 1 → ℤ) m}) :
    ((cubeFinEquiv m v).1 : ℤ) = v.1 0 + (m : ℤ) := by
  have hv := (mem_latticeCube_iff_le_sub_le.mp v.2) 0
  simp only [Pi.zero_apply, zero_sub, zero_add] at hv
  change (((v.1 0 + (m : ℤ)).toNat : ℕ) : ℤ) = v.1 0 + (m : ℤ)
  omega

/-- Inverse coordinate formula for `cubeFinEquiv`. -/
@[simp]
lemma cubeFinEquiv_symm_apply (m : ℕ) (k : Fin (2 * m + 1)) (i : Fin 1) :
    ((cubeFinEquiv m).symm k).1 i = (k.1 : ℤ) - (m : ℤ) := by rfl

/-- `cubeFinEquiv m` maps the origin `0` to the midpoint `⟨m, _⟩`. -/
@[simp]
lemma cubeFinEquiv_zero (m : ℕ) :
    cubeFinEquiv m ⟨0, zero_mem_latticeCube m⟩ = ⟨m, by omega⟩ := by
  ext; dsimp [cubeFinEquiv]; omega

/-- The inverse of `cubeFinEquiv m` maps the midpoint `⟨m, _⟩` to the origin `0`. -/
@[simp]
lemma cubeFinEquiv_symm_mid (m : ℕ) :
    (cubeFinEquiv m).symm ⟨m, by omega⟩ = ⟨0, zero_mem_latticeCube m⟩ := by
  ext i; simp

/-- In dimension `d = 1`, `futureLocalBox lexLinearOrder m 0` is the image of `Finset.Icc 1 m`. -/
lemma futureLocalBox_one_eq_image_Icc (m : ℕ) :
    futureLocalBox (lexLinearOrder (d := 1)) m 0 =
      (Finset.Icc 1 m).image (fun k : ℕ ↦ (fun _ : Fin 1 ↦ (k : ℤ))) := by
  ext z
  simp only [mem_futureLocalBox_iff, mem_latticeCube_iff_le_sub_le, lexLinearOrder_lt_iff,
    lexLt_iff, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨hcube, i, _, hi⟩
    have hi0 : i = 0 := Fin.eq_zero i; subst hi0
    have h0 := hcube 0
    simp only [Pi.zero_apply, zero_sub, zero_add] at h0 hi
    refine ⟨(z 0).toNat, ⟨by omega, by omega⟩, funext fun j ↦ ?_⟩
    have hj : j = 0 := Fin.eq_zero j; subst hj; omega
  · rintro ⟨k, ⟨hk1, hkm⟩, rfl⟩
    refine ⟨fun _ ↦ by simp only [Pi.zero_apply, zero_sub, zero_add]; omega,
      0, fun j hj ↦ (Nat.not_lt_zero _ hj).elim, by simp; omega⟩

/-- In dimension `d = 1`, `futureBox lexLinearOrder t 0 \ futureLocalBox lexLinearOrder m 0`
is the image of `Finset.Icc (m + 1) (t 0)`. -/
lemma futureBox_sdiff_futureLocalBox_one_eq_image_Icc (t : Fin 1 → ℕ) (m : ℕ) :
    futureBox (lexLinearOrder (d := 1)) t 0 \ futureLocalBox (lexLinearOrder (d := 1)) m 0 =
      (Finset.Icc (m + 1) (t 0)).image (fun k : ℕ ↦ (fun _ : Fin 1 ↦ (k : ℤ))) := by
  ext z
  simp only [Finset.mem_sdiff, mem_futureBox_iff, mem_futureLocalBox_iff,
    mem_latticeCube_iff_le_sub_le, lexLinearOrder_lt_iff, lexLt_iff, Finset.mem_image,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨ht, i, _, hi⟩, hnot⟩
    have hi0 : i = 0 := Fin.eq_zero i; subst hi0
    have ht0 : -(t 0 : ℤ) ≤ z 0 ∧ z 0 ≤ (t 0 : ℤ) := by
      have := ht 0; simp only [Pi.zero_apply, sub_zero] at this; exact abs_le.mp this
    simp only [Pi.zero_apply] at hi
    have hm_lt : (m : ℤ) < z 0 := by
      by_contra! hle
      exact hnot ⟨fun j ↦ by
        have hj : j = 0 := Fin.eq_zero j; subst hj
        simp only [Pi.zero_apply, zero_sub, zero_add]; omega,
        0, fun j hj ↦ (Nat.not_lt_zero _ hj).elim, by simpa using hi⟩
    refine ⟨(z 0).toNat, ⟨by omega, by omega⟩, funext fun j ↦ ?_⟩
    have hj : j = 0 := Fin.eq_zero j; subst hj; omega
  · rintro ⟨k, ⟨hk1, hkt⟩, rfl⟩
    refine ⟨⟨fun i ↦ ?_, 0, fun j hj ↦ (Nat.not_lt_zero _ hj).elim, by simp; omega⟩, ?_⟩
    · have hi : i = 0 := Fin.eq_zero i; subst hi
      simp only [Pi.zero_apply, sub_zero, abs_le]; omega
    · rintro ⟨hcube, _⟩
      have h0 := hcube 0; simp only [Pi.zero_apply, zero_sub, zero_add] at h0; omega

/-- Isometric linear equivalence reindexing `Fin (2 * m + 1) → ℝ` onto
`{v : Fin 1 → ℤ // v ∈ latticeCube 0 m} → ℝ` via `cubeFinEquiv m`. -/
def cubeVecEquiv (m : ℕ) :
    (Fin (2 * m + 1) → ℝ) ≃ₗᵢ[ℝ]
      ({v : Fin 1 → ℤ // v ∈ latticeCube (0 : Fin 1 → ℤ) m} → ℝ) where
  toFun x v := x (cubeFinEquiv m v)
  invFun y k := y ((cubeFinEquiv m).symm k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := funext fun k ↦ by simp
  right_inv y := funext fun v ↦ by simp
  norm_map' x := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun v ↦ norm_le_pi_norm x (cubeFinEquiv m v))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k ↦ by
      have hk : x k = (fun v ↦ x (cubeFinEquiv m v)) ((cubeFinEquiv m).symm k) := by simp
      rw [hk]; exact norm_le_pi_norm (fun v ↦ x (cubeFinEquiv m v)) ((cubeFinEquiv m).symm k))

@[simp]
lemma cubeVecEquiv_apply (m : ℕ) (x : Fin (2 * m + 1) → ℝ)
    (v : {v : Fin 1 → ℤ // v ∈ latticeCube (0 : Fin 1 → ℤ) m}) :
    cubeVecEquiv m x v = x (cubeFinEquiv m v) := by rfl

@[simp]
lemma cubeVecEquiv_symm_apply (m : ℕ)
    (y : {v : Fin 1 → ℤ // v ∈ latticeCube (0 : Fin 1 → ℤ) m} → ℝ) (k : Fin (2 * m + 1)) :
    (cubeVecEquiv m).symm y k = y ((cubeFinEquiv m).symm k) := by rfl

/-- `cubeVecEquiv m` identifies `ProbabilityTheory.garchBlock α₀ α₁ β₁ ξ m ω` with the cube
restriction of `garchVolField α₀ α₁ β₁ ξ`. -/
lemma cubeVecEquiv_garchBlock (α₀ α₁ β₁ : ℝ) (ξ : ℤ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    cubeVecEquiv m (ProbabilityTheory.garchBlock α₀ α₁ β₁ ξ m ω) =
      fun v : {v : Fin 1 → ℤ // v ∈ latticeCube (0 : Fin 1 → ℤ) m} ↦
        garchVolField α₀ α₁ β₁ ξ v.1 ω := by
  ext v
  simp only [cubeVecEquiv_apply, ProbabilityTheory.garchBlock_apply, garchVolField_apply,
    cubeFinEquiv_apply_val, add_sub_cancel_right]

/-- Pushforward spectral measure on `CubeSphere 1 m` induced by
`ProbabilityTheory.garchSpectralMeasure α₁ β₁ α ξ P m` through `cubeVecEquiv m`. -/
noncomputable def garchSphereSpectralMeasure [MeasurableSpace Ω] (α₁ β₁ α : ℝ) (ξ : ℤ → Ω → ℝ)
    (P : Measure Ω) (m : ℕ) : Measure (CubeSphere 1 m) :=
  (ProbabilityTheory.garchSpectralMeasure α₁ β₁ α ξ P m).map
    (unitSphereProj {v : Fin 1 → ℤ // v ∈ latticeCube (0 : Fin 1 → ℤ) m} ∘ cubeVecEquiv m)

/-- Definitional unfolding of `garchSphereSpectralMeasure`. -/
lemma garchSphereSpectralMeasure_def [MeasurableSpace Ω] (α₁ β₁ α : ℝ) (ξ : ℤ → Ω → ℝ)
    (P : Measure Ω) (m : ℕ) :
    garchSphereSpectralMeasure α₁ β₁ α ξ P m =
      (ProbabilityTheory.garchSpectralMeasure α₁ β₁ α ξ P m).map
        (unitSphereProj {v : Fin 1 → ℤ // v ∈ latticeCube (0 : Fin 1 → ℤ) m} ∘
          cubeVecEquiv m) := by rfl

private lemma measurable_sphereMap (m : ℕ) :
    Measurable (unitSphereProj {v : Fin 1 → ℤ // v ∈ latticeCube (0 : Fin 1 → ℤ) m} ∘
      cubeVecEquiv m) :=
  (measurable_unitSphereProj _).comp (cubeVecEquiv m).continuous.measurable

/-- `garchSphereSpectralMeasure` is a probability measure whenever
`‖garchScaleVec α₁ β₁ ξ m‖ ^ (2 * α)` is integrable. -/
theorem isProbabilityMeasure_garchSphereSpectralMeasure [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α₁ β₁ α : ℝ} (hα : 0 < α) {ξ : ℤ → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) {m : ℕ}
    (hR_int : Integrable (fun ω ↦ ‖ProbabilityTheory.garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * α)) P) :
    IsProbabilityMeasure (garchSphereSpectralMeasure α₁ β₁ α ξ P m) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.garchSpectralMeasure α₁ β₁ α ξ P m) :=
    ProbabilityTheory.isProbabilityMeasure_garchSpectralMeasure hα hξ_meas hR_int
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sphereMap m).aemeasurable).mpr
    inferInstance

/-- Integration formula for `garchSphereSpectralMeasure`: integrating a measurable function
`ψ : CubeSphere 1 m → ℝ` reduces to integrating any measurable `φ : (Fin (2 * m + 1) → ℝ) → ℝ`
that agrees with `ψ ∘ unitSphereProj ∘ cubeVecEquiv` on the unit sphere `{z | ‖z‖ = 1}`. -/
theorem integral_garchSphereSpectralMeasure_eq [MeasurableSpace Ω] {P : Measure Ω}
    {α₁ β₁ α : ℝ} {ξ : ℤ → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) {m : ℕ}
    (hR_int : Integrable (fun ω ↦ ‖ProbabilityTheory.garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * α)) P)
    {ψ : CubeSphere 1 m → ℝ} (hψ_meas : Measurable ψ)
    {φ : (Fin (2 * m + 1) → ℝ) → ℝ} (hφ_meas : Measurable φ)
    (hagree : ∀ z : Fin (2 * m + 1) → ℝ, ‖z‖ = 1 →
      ψ (unitSphereProj _ (cubeVecEquiv m z)) = φ z) :
    ∫ θ, ψ θ ∂(garchSphereSpectralMeasure α₁ β₁ α ξ P m) =
      ∫ θ, φ θ ∂(ProbabilityTheory.garchSpectralMeasure α₁ β₁ α ξ P m) := by
  rw [garchSphereSpectralMeasure_def,
    integral_map (measurable_sphereMap m).aemeasurable hψ_meas.aestronglyMeasurable]
  change ∫ θ, (ψ ∘ (unitSphereProj _ ∘ cubeVecEquiv m)) θ
      ∂(ProbabilityTheory.garchSpectralMeasure α₁ β₁ α ξ P m) = _
  rw [ProbabilityTheory.integral_garchSpectralMeasure hξ_meas hR_int
      (hψ_meas.comp (measurable_sphereMap m)),
    ProbabilityTheory.integral_garchSpectralMeasure hξ_meas hR_int hφ_meas]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have hnorm_pos : 0 < ‖ProbabilityTheory.garchScaleVec α₁ β₁ ξ m ω‖ :=
    lt_of_lt_of_le zero_lt_one (ProbabilityTheory.one_le_norm_garchScaleVec α₁ β₁ ξ m ω)
  have hunit : ‖‖ProbabilityTheory.garchScaleVec α₁ β₁ ξ m ω‖⁻¹ •
      ProbabilityTheory.garchScaleVec α₁ β₁ ξ m ω‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_pos,
      inv_mul_cancel₀ hnorm_pos.ne']
  simp only [Function.comp_apply, hagree _ hunit]

end GarchFieldEmbedding

/-! ### 2. Example 2: Verification of Assumption 2 / Corollary 4 -/

section Example2Assumptions

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_garchScaleVec_rpow_two_mul {P : Measure Ω} {α₀ α₁ β₁ α κ₀ : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hα : 0 < α) (hκ₀ : α < κ₀)
    {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hA_int : Integrable (fun ω ↦ (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P) (m : ℕ) :
    Integrable (fun ω ↦ ‖ProbabilityTheory.garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * α)) P := by
  have := hξ_ind.isProbabilityMeasure
  obtain ⟨hR_int, _⟩ := ProbabilityTheory.integrable_norm_garchScale_and_resid_rpow α₀ hα₀ hα₁ hβ₁
    hξ_meas hξ_ind hξ_id (by linarith) hA_int m
  exact ProbabilityTheory.integrable_rpow_of_mem_Icc
    (ProbabilityTheory.measurable_garchScaleVec α₁ β₁ hξ_meas m).norm
    (fun _ ↦ norm_nonneg _) hR_int ⟨by linarith, by linarith⟩

private lemma continuous_radialCutoff (m : ℕ) (f : C(CubeSphere 1 m, ℝ)) :
    ∃ B : ℝ, Continuous (fun z : Fin (2 * m + 1) → ℝ ↦
      min (2 * ‖z‖) 1 * f (unitSphereProj _ (cubeVecEquiv m z))) ∧
    ∀ z : Fin (2 * m + 1) → ℝ,
      |min (2 * ‖z‖) 1 * f (unitSphereProj _ (cubeVecEquiv m z))| ≤ B := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_univ.image f.continuous).isBounded.subset_closedBall (0 : ℝ)
  set B : ℝ := max B₀ 0
  have hfbdd : ∀ θ : CubeSphere 1 m, |f θ| ≤ B := fun θ ↦ by
    have hmem : f θ ∈ Metric.closedBall (0 : ℝ) B₀ := hB₀ ⟨θ, Set.mem_univ _, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left _ _)
  have hB_nn : 0 ≤ B := le_max_right _ _
  refine ⟨B, continuous_iff_continuousAt.mpr fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases hz : z = 0
    · subst hz
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / (2 * (B + 1)), by positivity, fun w hw ↦ ?_⟩
      rw [dist_zero_right] at hw
      rw [Real.dist_eq, norm_zero, mul_zero, min_eq_left zero_le_one, zero_mul, sub_zero, abs_mul,
        abs_of_nonneg (le_min (by positivity) zero_le_one)]
      calc min (2 * ‖w‖) 1 * |f (unitSphereProj _ (cubeVecEquiv m w))|
          ≤ (2 * ‖w‖) * B := mul_le_mul (min_le_left _ _) (hfbdd _) (abs_nonneg _) (by positivity)
        _ < (2 * (ε / (2 * (B + 1)))) * (B + 1) := by
            have h1 : 2 * ‖w‖ < 2 * (ε / (2 * (B + 1))) := by linarith
            exact (mul_le_mul_of_nonneg_left (le_of_lt (lt_add_one B)) (by positivity)).trans_lt
              (mul_lt_mul_of_pos_right h1 (by linarith))
        _ = ε := by field_simp
    · have hcz : cubeVecEquiv m z ≠ 0 := fun h0 ↦
        hz ((cubeVecEquiv m).injective (by simpa using h0))
      have hproj_at : ContinuousAt
          (unitSphereProj {v : Fin 1 → ℤ // v ∈ latticeCube (0 : Fin 1 → ℤ) m} ∘
            cubeVecEquiv m) z :=
        ((continuousOn_unitSphereProj _).continuousAt
          (isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hcz))).comp
          (cubeVecEquiv m).continuous.continuousAt
      exact ((continuous_const.mul continuous_norm).min continuous_const).continuousAt.mul
        (f.continuous.continuousAt.comp hproj_at)
  · rw [abs_mul, abs_of_nonneg (le_min (by positivity) zero_le_one)]
    exact (mul_le_mul (min_le_right _ _) (hfbdd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)

/-- **Example 2 (Regular variation)**: under the Kesten–Goldie hypotheses, `garchVolField` is a
multivariate regularly varying field on `Fin 1 → ℤ` with index `2 * α` and spectral measure
`garchSphereSpectralMeasure α₁ β₁ α ξ P`. -/
theorem garchVolField_regularlyVarying {P : Measure Ω} {α₀ α₁ β₁ κ₀ α : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) {ξ : ℤ → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P) (hξ_ac : P.map (ξ 0) ≪ volume)
    (hlog_int : Integrable (fun ω ↦ Real.log (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω)) P)
    (hlog_neg : ∫ ω, Real.log (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ∂P < 0)
    (hA_int : Integrable (fun ω ↦ (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
    (hα : α ∈ Set.Ioo 0 κ₀)
    (hα_eq : ProbabilityTheory.kestenMomentFun (ProbabilityTheory.garchFactor α₁ β₁ ξ 0) P α = 1) :
    IsRegularlyVaryingField P (garchVolField α₀ α₁ β₁ ξ) (2 * α)
      (garchSphereSpectralMeasure α₁ β₁ α ξ P) := by
  have := hξ_ind.isProbabilityMeasure
  have haesum := ProbabilityTheory.ae_summable_garchSqTerms_of_integral_log_neg hα₁.le hβ₁
    hξ_meas hξ_ind hξ_id hlog_int hlog_neg
  have hrv := ProbabilityTheory.isRegularlyVarying_garchVol_tail hα₀ hα₁ hβ₁ hξ_meas hξ_ind
    hξ_id hξ_ac hlog_int hlog_neg hA_int hα hα_eq
  rw [isRegularlyVaryingField_iff]
  intro m
  rw [isPiMultivariateRegularlyVarying_iff]
  let Zblock : Ω → {v : Fin 1 → ℤ // v ∈ latticeCube (0 : Fin 1 → ℤ) m} → ℝ :=
    fun ω v ↦ garchVolField α₀ α₁ β₁ ξ v.1 ω
  have hR_int2α := integrable_garchScaleVec_rpow_two_mul hα₀.le hα₁.le hβ₁ hα.1 hα.2 hξ_meas
    hξ_ind hξ_id hA_int m
  have hmeas_vec : Measurable Zblock :=
    measurable_pi_iff.mpr fun v ↦ measurable_garchVolField α₀ hα₁.le hβ₁.le hξ_meas v.1
  have hprob : IsProbabilityMeasure (garchSphereSpectralMeasure α₁ β₁ α ξ P m) :=
    isProbabilityMeasure_garchSphereSpectralMeasure hα.1 hξ_meas hR_int2α
  have hZblock_eq : ∀ ω, cubeVecEquiv m (ProbabilityTheory.garchBlock α₀ α₁ β₁ ξ m ω) = Zblock ω :=
    cubeVecEquiv_garchBlock α₀ α₁ β₁ ξ m
  have hnorm_eq : ∀ ω, ‖Zblock ω‖ = ‖ProbabilityTheory.garchBlock α₀ α₁ β₁ ξ m ω‖ := fun ω ↦ by
    rw [← hZblock_eq ω, (cubeVecEquiv m).norm_map]
  have hev_pos : ∀ᶠ t : ℝ in atTop, 0 < P.real {ω | t < ‖Zblock ω‖} :=
    hrv.1.mono fun t ht ↦ lt_of_lt_of_le ht (measureReal_mono (fun ω hω ↦ by
      have h0 := norm_le_pi_norm (Zblock ω) ⟨0, zero_mem_latticeCube m⟩
      rw [Real.norm_of_nonneg (garchVolField_nonneg α₀ α₁ β₁ ξ 0 ω)] at h0
      exact lt_of_lt_of_le hω (by simpa [Zblock, garchVolField_apply] using h0))
      (measure_ne_top P _))
  refine ⟨by linarith [hα.1], hmeas_vec.aemeasurable, hprob, hev_pos, fun x hx f ↦ ?_⟩
  obtain ⟨B, hφ_cont, hφ_bdd⟩ := continuous_radialCutoff m f
  let φ : (Fin (2 * m + 1) → ℝ) → ℝ :=
    fun z ↦ min (2 * ‖z‖) 1 * f (unitSphereProj _ (cubeVecEquiv m z))
  have hspec := ProbabilityTheory.tendsto_garchBlock_spectral hα₀ hα₁.le hβ₁ hα.1 hα.2 hξ_meas
    hξ_ind hξ_id hA_int haesum hrv m hx hφ_cont hφ_bdd
  have hint_eq : ∫ θ, f θ ∂(garchSphereSpectralMeasure α₁ β₁ α ξ P m) =
      ∫ θ, φ θ ∂(ProbabilityTheory.garchSpectralMeasure α₁ β₁ α ξ P m) :=
    integral_garchSphereSpectralMeasure_eq hξ_meas hR_int2α f.continuous.measurable
      hφ_cont.measurable fun z hz ↦ by simp [φ, hz]
  rw [hint_eq]
  refine hspec.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  have hset1 : {ω | x * t < ‖ProbabilityTheory.garchBlock α₀ α₁ β₁ ξ m ω‖} =
      {ω | x * t < ‖Zblock ω‖} := by ext ω; simp [hnorm_eq ω]
  have hset2 : {ω | t < ‖ProbabilityTheory.garchBlock α₀ α₁ β₁ ξ m ω‖} =
      {ω | t < ‖Zblock ω‖} := by ext ω; simp [hnorm_eq ω]
  rw [hset1, hset2]
  congr 1
  refine setIntegral_congr_fun (measurableSet_lt measurable_const hmeas_vec.norm) fun ω hω ↦ ?_
  have hpos : 0 < ‖ProbabilityTheory.garchBlock α₀ α₁ β₁ ξ m ω‖ := by
    rw [← hnorm_eq ω]; exact (mul_pos hx ht).trans hω
  have hunit : ‖‖ProbabilityTheory.garchBlock α₀ α₁ β₁ ξ m ω‖⁻¹ •
      ProbabilityTheory.garchBlock α₀ α₁ β₁ ξ m ω‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  rw [hunit, mul_one, min_eq_right (by norm_num : (1 : ℝ) ≤ 2), one_mul, map_smul,
    unitSphereProj_smul_of_pos (inv_pos.mpr hpos), hZblock_eq ω]

/-- **Example 2 (Geometric box-separated strong mixing)**: under the Kesten–Goldie hypotheses and
a strictly positive Lebesgue innovation density `f_ξ > 0`, `garchVolField` satisfies
`IsBoxSeparatedStrongMixing` with geometrically decaying rate `C * ρ ^ (⌊h 0⌋₊ + 1)`. -/
theorem garchVolField_isBoxSeparatedStrongMixing {P : Measure Ω} {α₀ α₁ β₁ κ₀ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hκ₀ : 0 < κ₀) {ξ : ℤ → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    {f_ξ : ℝ → ℝ} (hf_meas : Measurable f_ξ) (hf_pos : ∀ u, 0 < f_ξ u)
    (hμ_ξ : P.map (ξ 0) = volume.withDensity (fun u ↦ ENNReal.ofReal (f_ξ u)))
    (hlog_int : Integrable (fun ω ↦ Real.log (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω)) P)
    (hlog_neg : ∫ ω, Real.log (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ∂P < 0)
    (hA_int : Integrable (fun ω ↦ (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
    (hA_gt : 1 < ∫ ω, (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ^ κ₀ ∂P) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      IsBoxSeparatedStrongMixing P (garchVolField α₀ α₁ β₁ ξ)
        (fun h ↦ C * ρ ^ (Nat.floor (h 0) + 1)) := by
  have := hξ_ind.isProbabilityMeasure
  obtain ⟨C, hC, ρ, hρ, _, hintv⟩ :=
    ProbabilityTheory.exists_geometric_alphaMixing_garchVol_of_kesten
      hα₀ hα₁ hβ₁ hκ₀ hξ_meas hξ_ind hξ_id hf_meas hf_pos hμ_ξ hlog_int hlog_neg hA_int hA_gt
  have hρ0 : 0 < ρ := hρ.1
  refine ⟨C, hC, ρ, hρ, isBoxSeparatedStrongMixing_iff.mpr ⟨fun h _ ↦ by positivity, ?_, ?_⟩⟩
  · intro h hh a b A B hA hB hsep E₁ E₂ hE₁ hE₂
    classical
    by_cases hAne : A.Nonempty
    · let A_fin : Finset ℤ := (Finset.Icc (a 0) (b 0)).filter fun k ↦ (fun _ : Fin 1 ↦ k) ∈ A
      have hAfin_ne : A_fin.Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hAne
        refine ⟨x₀ 0, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · have hxab := Finset.mem_Icc.mp (hA hx₀)
          exact Finset.mem_Icc.mpr ⟨hxab.1 0, hxab.2 0⟩
        · convert hx₀ using 1; ext i; rw [Fin.eq_zero i]
      set u : ℤ := A_fin.min' hAfin_ne
      set v : ℤ := A_fin.max' hAfin_ne
      have hu_mem : u ∈ A_fin := Finset.min'_mem A_fin hAfin_ne
      have hv_mem : v ∈ A_fin := Finset.max'_mem A_fin hAfin_ne
      have huv : u ≤ v := Finset.min'_le A_fin v hv_mem
      have hu_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hu_mem).1
      have hv_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hv_mem).1
      have hu_A : (fun _ : Fin 1 ↦ u) ∈ A := (Finset.mem_filter.mp hu_mem).2
      have hv_A : (fun _ : Fin 1 ↦ v) ∈ A := (Finset.mem_filter.mp hv_mem).2
      let A' : Set ℤ := (fun x : Fin 1 → ℤ ↦ x 0) '' A
      let B' : Set ℤ := (fun x : Fin 1 → ℤ ↦ x 0) '' B
      let H : ℕ := Nat.floor (h 0) + 1
      have hA'_sub : A' ⊆ (Finset.Icc u v : Set ℤ) := by
        rintro _ ⟨x, hx, rfl⟩
        have hxfin : x 0 ∈ A_fin := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA hx)).1 0, (Finset.mem_Icc.mp (hA hx)).2 0⟩,
            by convert hx using 1; ext i; rw [Fin.eq_zero i]⟩
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨Finset.min'_le A_fin _ hxfin, Finset.le_max' A_fin _ hxfin⟩)
      have hB'_sub : B' ⊆ {k : ℤ | k ≤ u - (H : ℤ) ∨ v + (H : ℤ) ≤ k} := by
        rintro _ ⟨y, hy, rfl⟩
        have hlt_or_gt : y 0 < a 0 ∨ b 0 < y 0 := by
          by_contra! hle
          exact hB hy (Finset.mem_Icc.mpr ⟨fun i ↦ by rw [Fin.eq_zero i]; exact hle.1,
            fun i ↦ by rw [Fin.eq_zero i]; exact hle.2⟩)
        rcases hlt_or_gt with hylt | hygt
        · left
          obtain ⟨l, hl⟩ := areCoordSeparated_iff.mp hsep _ hu_A y hy
          have hl0 : l = 0 := Fin.eq_zero l; subst hl0
          have hyu : y 0 < u := lt_of_lt_of_le hylt hu_Icc.1
          have habs : |((y 0 : ℝ) - (u : ℝ))| = ((u - y 0 : ℤ) : ℝ) := by
            rw [abs_of_neg (by exact_mod_cast sub_neg.mpr hyu)]; push_cast; ring
          rw [habs] at hl
          have hlt_int : (Nat.floor (h 0) : ℤ) < u - y 0 := by
            exact_mod_cast lt_of_le_of_lt (Nat.floor_le (hh 0).le) hl
          dsimp only [H]; omega
        · right
          obtain ⟨l, hl⟩ := areCoordSeparated_iff.mp hsep _ hv_A y hy
          have hl0 : l = 0 := Fin.eq_zero l; subst hl0
          have hvy : v < y 0 := lt_of_le_of_lt hv_Icc.2 hygt
          have habs : |((y 0 : ℝ) - (v : ℝ))| = ((y 0 - v : ℤ) : ℝ) := by
            rw [abs_of_pos (by exact_mod_cast sub_pos.mpr hvy)]; push_cast; ring
          rw [habs] at hl
          have hlt_int : (Nat.floor (h 0) : ℤ) < y 0 - v := by
            exact_mod_cast lt_of_le_of_lt (Nat.floor_le (hh 0).le) hl
          dsimp only [H]; omega
      have hsig_eq (S : Set (Fin 1 → ℤ)) :
          fieldSigma (garchVolField α₀ α₁ β₁ ξ) S =
            ⨆ k ∈ (fun x : Fin 1 → ℤ ↦ x 0) '' S,
              MeasurableSpace.comap (ProbabilityTheory.garchVol α₀ α₁ β₁ ξ k) inferInstance := by
        rw [fieldSigma_def]
        refine le_antisymm (iSup₂_le fun x hx ↦ le_iSup₂_of_le (x 0) ⟨x, hx, rfl⟩ le_rfl)
          (iSup₂_le fun k ⟨x, hx, hxk⟩ ↦ hxk ▸ le_iSup₂_of_le x hx le_rfl)
      rw [hsig_eq A] at hE₁
      rw [hsig_eq B] at hE₂
      exact (ProbabilityTheory.le_alphaMixing hE₁ hE₂).trans
        (hintv u v huv H (Nat.succ_le_succ (Nat.zero_le _)) A' B' hA'_sub hB'_sub)
    · have hA_eq : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
      subst hA_eq
      have hbot : fieldSigma (garchVolField α₀ α₁ β₁ ξ) ∅ = ⊥ := by simp [fieldSigma_def]
      rw [hbot] at hE₁
      rcases MeasurableSpace.measurableSet_bot_iff.mp hE₁ with rfl | rfl
      · simp only [Set.empty_inter, measureReal_empty, zero_mul, sub_zero, abs_zero]; positivity
      · simp only [Set.univ_inter, probReal_univ, one_mul, sub_self, abs_zero]; positivity
  · have hpow : Tendsto (fun k : ℕ ↦ C * ρ ^ (k + 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).comp
        (tendsto_add_atTop_nat 1)).const_mul C
    have hfl : Tendsto (fun h : Fin 1 → ℝ ↦ Nat.floor (h 0)) (Filter.pi fun _ ↦ atTop) atTop :=
      tendsto_atTop.mpr fun N ↦
        ((Filter.tendsto_pi.mp tendsto_id (0 : Fin 1)).eventually
          (eventually_ge_atTop (N : ℝ))).mono fun _ hh ↦ Nat.le_floor hh
    exact hpow.comp hfl

/-- **Example 2 (Mixing-scale condition)**: for any 1D box-approximated geometry `D, tSeq, xSeq`
with `log |D_n| / t_{n,0} → 0`, any geometric mixing rate `C * ρ ^ (⌊h 0⌋₊ + 1)` (`C > 0`,
`ρ ∈ (0, 1)`) admits a mixing-scale sequence `γSeq` satisfying `γSeq → ∞`, `γSeq = o(tSeq)`, and
`C * ρ ^ (⌊γSeq n 0⌋₊ + 1) * |D_n| / t_{n,0} → 0`. -/
theorem garchVolField_mixingRate_cond {C ρ : ℝ} (hC : 0 < C) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {D : ℕ → Finset (Fin 1 → ℤ)} {tSeq : ℕ → Fin 1 → ℕ} {xSeq : ℕ → Fin 1 → ℝ}
    (hgeom : IsBoxApproxGeometry D tSeq xSeq)
    (hlog : Tendsto (fun n ↦ Real.log ((D n).card : ℝ) / (tSeq n 0 : ℝ)) atTop (𝓝 0)) :
    ∃ γSeq : ℕ → Fin 1 → ℝ, TendstoCoordAtTop γSeq ∧
      IsLittleOCoord γSeq (fun n l ↦ (tSeq n l : ℝ)) ∧
      Tendsto (fun n ↦ C * ρ ^ (Nat.floor (γSeq n 0) + 1) * ((D n).card : ℝ) /
        (coordProdNat (tSeq n) : ℝ)) atTop (𝓝 0) := by
  have hρ0 : 0 < ρ := hρ.1
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ.1 hρ.2
  set c : ℝ := 2 / (-Real.log ρ)
  have hc_pos : 0 < c := div_pos two_pos (neg_pos.mpr hlogρ_neg)
  let γSeq : ℕ → Fin 1 → ℝ := fun n _ ↦ c * Real.log ((D n).card : ℝ)
  have hcard_top : Tendsto (fun n ↦ ((D n).card : ℝ)) atTop atTop := hgeom.tendsto_card_atTop
  refine ⟨γSeq, ?_, ?_, ?_⟩
  · rw [tendstoCoordAtTop_iff]
    exact fun _ ↦ (Real.tendsto_log_atTop.comp hcard_top).const_mul_atTop hc_pos
  · rw [isLittleOCoord_iff]
    intro l
    have hl : l = 0 := Fin.eq_zero l; subst hl
    have hmul : Tendsto (fun n ↦ c * (Real.log ((D n).card : ℝ) / (tSeq n 0 : ℝ))) atTop (𝓝 0) := by
      simpa using hlog.const_mul c
    exact hmul.congr fun n ↦ by dsimp [γSeq]; ring
  · have hbound_lim : Tendsto (fun n ↦ C * ((D n).card : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hcard_top).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hbound_lim
    filter_upwards [hcard_top.eventually_ge_atTop (1 : ℝ)] with n hDn1
    have hDn_pos : 0 < ((D n).card : ℝ) := lt_of_lt_of_le zero_lt_one hDn1
    have hfl_ge : γSeq n 0 ≤ ((Nat.floor (γSeq n 0) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_floor_add_one (γSeq n 0)).le
    have hpow_le : ρ ^ (Nat.floor (γSeq n 0) + 1) ≤ ((D n).card : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ0, mul_comm (Real.log ρ),
        Real.rpow_def_of_pos hDn_pos, mul_comm (Real.log _)]
      refine Real.exp_le_exp.mpr ?_
      have hmul_le := mul_le_mul_of_nonpos_right hfl_ge hlogρ_neg.le
      have hγlog : γSeq n 0 * Real.log ρ = -2 * Real.log ((D n).card : ℝ) := by
        dsimp [γSeq, c]; field_simp [hlogρ_neg.ne]
      linarith
    have htn1 : (1 : ℝ) ≤ (coordProdNat (tSeq n) : ℝ) := by
      have ht0 : 0 < tSeq n 0 := (isBoxApproxGeometry_iff.mp hgeom).2.1 n 0
      simpa [coordProdNat_def] using (Nat.one_le_cast.mpr ht0 : (1 : ℝ) ≤ (tSeq n 0 : ℝ))
    have hpow2 : ((D n).card : ℝ) ^ (-2 : ℝ) * ((D n).card : ℝ) = ((D n).card : ℝ)⁻¹ := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
        show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
      field_simp [hDn_pos.ne']
    have hnum_le : C * ρ ^ (Nat.floor (γSeq n 0) + 1) * ((D n).card : ℝ) ≤
        C * ((D n).card : ℝ)⁻¹ := calc
      C * ρ ^ (Nat.floor (γSeq n 0) + 1) * ((D n).card : ℝ)
          ≤ C * ((D n).card : ℝ) ^ (-2 : ℝ) * ((D n).card : ℝ) := by gcongr
      _ = C * (((D n).card : ℝ) ^ (-2 : ℝ) * ((D n).card : ℝ)) := by ring
      _ = C * ((D n).card : ℝ)⁻¹ := by rw [hpow2]
    exact (div_le_self (by positivity) htn1).trans hnum_le

/-- **Example 2 (Anti-clustering)**: under the Kesten–Goldie hypotheses, `garchVolField` satisfies
`SatisfiesAntiClustering` along `lexLinearOrder`, `tSeq`, and any norming sequence `a` with
`|D_n| * P(Z_0 > a_n) → 1`. -/
theorem garchVolField_antiClustering {P : Measure Ω} {α₀ α₁ β₁ κ₀ α : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hκ₀ : 0 < κ₀) {ξ : ℤ → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P) (hξ_ac : P.map (ξ 0) ≪ volume)
    (hlog_int : Integrable (fun ω ↦ Real.log (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω)) P)
    (hlog_neg : ∫ ω, Real.log (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ∂P < 0)
    (hA_int : Integrable (fun ω ↦ (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
    (hα : α ∈ Set.Ioo 0 κ₀)
    (hα_eq : ProbabilityTheory.kestenMomentFun (ProbabilityTheory.garchFactor α₁ β₁ ξ 0) P α = 1)
    {D : ℕ → Finset (Fin 1 → ℤ)} {tSeq : ℕ → Fin 1 → ℕ} {xSeq : ℕ → Fin 1 → ℝ}
    (hgeom : IsBoxApproxGeometry D tSeq xSeq) {a : ℕ → ℝ}
    (ha : Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n < garchVolField α₀ α₁ β₁ ξ 0 ω})
      atTop (𝓝 1)) :
    SatisfiesAntiClustering P (garchVolField α₀ α₁ β₁ ξ) lexLinearOrder tSeq a := by
  have := hξ_ind.isProbabilityMeasure
  have haesum := ProbabilityTheory.ae_summable_garchSqTerms_of_integral_log_neg hα₁.le hβ₁
    hξ_meas hξ_ind hξ_id hlog_int hlog_neg
  have hrv := ProbabilityTheory.isRegularlyVarying_garchVol_tail hα₀ hα₁ hβ₁ hξ_meas hξ_ind
    hξ_id hξ_ac hlog_int hlog_neg hA_int hα hα_eq
  have hA_meas := ProbabilityTheory.measurable_garchFactor α₁ β₁ hξ_meas 0
  have hA_pos := ProbabilityTheory.garchFactor_pos hα₁.le hβ₁ ξ 0
  have hA_half_int :
      Integrable (fun ω ↦ (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ^ (α / 2)) P :=
    ProbabilityTheory.integrable_rpow_of_mem_Icc hA_meas (fun ω ↦ (hA_pos ω).le) hA_int
      ⟨by linarith [hα.1], by linarith [hα.1, hα.2]⟩
  have hA_half_lt : ∫ ω, (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ^ (α / 2) ∂P < 1 :=
    ProbabilityTheory.kestenMomentFun_lt_one_of_mem_Ioo hA_meas hA_pos hlog_int hlog_neg hκ₀
      hA_int hα hα_eq ⟨half_pos hα.1, half_lt_self hα.1⟩
  have ha' : Tendsto (fun n ↦ ((D n).card : ℝ) *
      P.real {ω | a n < ProbabilityTheory.garchVol α₀ α₁ β₁ ξ 0 ω}) atTop (𝓝 1) := by
    simpa [garchVolField_apply] using ha
  have ha_top : Tendsto a atTop atTop :=
    (tendsto_mul_tail_of_isRegularlyVarying
      (fun _ _ hxy ↦ measureReal_mono (fun _ hlt ↦ hxy.trans_lt hlt) (measure_ne_top P _))
      hrv hgeom.tendsto_card_atTop ha').1
  have ht_o : Tendsto (fun n ↦ (tSeq n 0 : ℝ) *
      P.real {ω | a n < ProbabilityTheory.garchVol α₀ α₁ β₁ ξ 0 ω}) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ ((coordProdNat (tSeq n) : ℝ) / ((D n).card : ℝ)) *
        (((D n).card : ℝ) * P.real {ω | a n < ProbabilityTheory.garchVol α₀ α₁ β₁ ξ 0 ω}))
        atTop (𝓝 0) := by
      simpa using ((isBoxApproxGeometry_iff.mp hgeom).2.2.2.2.1).mul ha'
    refine hmul.congr' ((hgeom.tendsto_card_atTop.eventually_gt_atTop 0).mono fun n hD ↦ ?_)
    have hcp : (coordProdNat (tSeq n) : ℝ) = (tSeq n 0 : ℝ) := by simp [coordProdNat_def]
    rw [hcp]; field_simp [hD.ne']
  rw [satisfiesAntiClustering_iff_forall_eps]
  intro s hs ε hε
  obtain ⟨M, hM⟩ := tendsto_garchVol_anticlustering hα₀ hα₁.le hβ₁ hα.1
    hξ_meas hξ_ind hξ_id hA_half_int hA_half_lt haesum hrv hs ha_top ht_o ε hε
  refine ⟨M, fun m hm ↦ ?_⟩
  obtain ⟨N, hN⟩ := hM m hm
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnum_eq :
      {ω | (∃ v ∈ futureBox (lexLinearOrder (d := 1)) (tSeq n) 0 \
            futureLocalBox (lexLinearOrder (d := 1)) m 0,
          s * a n < |garchVolField α₀ α₁ β₁ ξ v ω|) ∧
        s * a n < |garchVolField α₀ α₁ β₁ ξ 0 ω|} =
      {ω | (∃ v ∈ Finset.Icc (m + 1) (tSeq n 0),
          s * a n < ProbabilityTheory.garchVol α₀ α₁ β₁ ξ (v : ℤ) ω) ∧
        s * a n < ProbabilityTheory.garchVol α₀ α₁ β₁ ξ 0 ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, futureBox_sdiff_futureLocalBox_one_eq_image_Icc, Finset.mem_image,
      garchVolField_apply, abs_of_nonneg (ProbabilityTheory.garchVol_nonneg _ _ _ _ _ _)]
    exact ⟨fun ⟨⟨_, ⟨k, hk, rfl⟩, hlt⟩, h0⟩ ↦ ⟨⟨k, hk, hlt⟩, h0⟩,
      fun ⟨⟨k, hk, hlt⟩, h0⟩ ↦ ⟨⟨fun _ ↦ (k : ℤ), ⟨k, hk, rfl⟩, hlt⟩, h0⟩⟩
  have hden_eq :
      {ω | s * a n < |garchVolField α₀ α₁ β₁ ξ 0 ω|} =
      {ω | s * a n < ProbabilityTheory.garchVol α₀ α₁ β₁ ξ 0 ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, garchVolField_apply,
      abs_of_nonneg (ProbabilityTheory.garchVol_nonneg _ _ _ _ _ _), Pi.zero_apply]
  rw [hnum_eq, hden_eq]
  exact (hN n hn).2

/-- **Example 2 (Full Assumption 2 / Corollary 4 verification)**: under the Example 2 hypotheses
on `(α₀, α₁, β₁, ξ)` with Kesten exponent `α ∈ (0, κ₀)`, any 1D box-approximated geometry with
`log |D_n| / t_{n,0} → 0`, and any stationary modulating field `Y` independent of `ξ` with
`𝔼|Y_0|^γ < ∞` for some `γ > 2 * α`, the stochastic volatility field `(Y_v Z_v)` satisfies
`SatisfiesSVFieldAssumptions` with self-approximating volatility `Z^t = Z`, index `2 * α`,
tail-balance parameter `p = 1`, and spectral measures `garchSphereSpectralMeasure`. -/
theorem satisfiesSVFieldAssumptions_garchVolField {P : Measure Ω} {α₀ α₁ β₁ κ₀ α : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hκ₀ : 0 < κ₀) {ξ : ℤ → Ω → ℝ}
    (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    {f_ξ : ℝ → ℝ} (hf_meas : Measurable f_ξ) (hf_pos : ∀ u, 0 < f_ξ u)
    (hμ_ξ : P.map (ξ 0) = volume.withDensity (fun u ↦ ENNReal.ofReal (f_ξ u)))
    (hlog_int : Integrable (fun ω ↦ Real.log (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω)) P)
    (hlog_neg : ∫ ω, Real.log (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ∂P < 0)
    (hA_int : Integrable (fun ω ↦ (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
    (hA_gt : 1 < ∫ ω, (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ^ κ₀ ∂P)
    (hα : α ∈ Set.Ioo 0 κ₀)
    (hα_eq : ProbabilityTheory.kestenMomentFun (ProbabilityTheory.garchFactor α₁ β₁ ξ 0) P α = 1)
    {D : ℕ → Finset (Fin 1 → ℤ)} {tSeq : ℕ → Fin 1 → ℕ} {xSeq : ℕ → Fin 1 → ℝ}
    (hgeom : IsBoxApproxGeometry D tSeq xSeq)
    (hlog : Tendsto (fun n ↦ Real.log ((D n).card : ℝ) / (tSeq n 0 : ℝ)) atTop (𝓝 0))
    {Y : (Fin 1 → ℤ) → Ω → ℝ} (hY_stat : IsStationaryField P Y)
    (hYξ_indep : IndepFun (fieldMap Y) (fun ω (u : ℤ) ↦ ξ u ω) P)
    (hY_mom : ∃ γ > 2 * α, Integrable (fun ω ↦ |Y 0 ω| ^ γ) P) :
    SatisfiesSVFieldAssumptions P D tSeq lexLinearOrder Y (garchVolField α₀ α₁ β₁ ξ)
      (fun _ ↦ garchVolField α₀ α₁ β₁ ξ) (2 * α) 1
      (fun _ ↦ garchSphereSpectralMeasure α₁ β₁ α ξ P) (fun _ ↦ 1) (fun _ ↦ 1) := by
  have := hξ_ind.isProbabilityMeasure
  have hξ_ac : P.map (ξ 0) ≪ volume := hμ_ξ ▸ withDensity_absolutelyContinuous volume _
  have hrv := ProbabilityTheory.isRegularlyVarying_garchVol_tail hα₀ hα₁ hβ₁ hξ_meas hξ_ind
    hξ_id hξ_ac hlog_int hlog_neg hA_int hα hα_eq
  obtain ⟨C, hC, ρ, hρ, hmix⟩ := garchVolField_isBoxSeparatedStrongMixing hα₀ hα₁ hβ₁ hκ₀
    hξ_meas hξ_ind hξ_id hf_meas hf_pos hμ_ξ hlog_int hlog_neg hA_int hA_gt
  obtain ⟨γSeq, hγ_top, hγ_o, hγ_rate⟩ := garchVolField_mixingRate_cond hC hρ hgeom hlog
  obtain ⟨a, _, ha1⟩ := exists_normingSeq_of_isRegularlyVarying
    (fun _ _ hxy ↦ measureReal_mono (fun _ hlt ↦ hxy.trans_lt hlt) (measure_ne_top P _))
    (by linarith [hα.1] : 0 < 2 * α) hrv hgeom.tendsto_card_atTop
  have ha1' : Tendsto (fun n ↦ ((D n).card : ℝ) *
      P.real {ω | a n < garchVolField α₀ α₁ β₁ ξ 0 ω}) atTop (𝓝 1) := by
    simpa [garchVolField_apply] using ha1
  exact SatisfiesSVFieldAssumptions.of_self
    (isStationaryField_garchVolField α₀ hα₁.le hβ₁.le hξ_meas hξ_ind hξ_id)
    (hasTailBalance_garchVolField P α₀ α₁ β₁ ξ)
    (by simpa [garchVolField_apply] using hrv.1)
    (garchVolField_regularlyVarying hα₀ hα₁ hβ₁ hξ_meas hξ_ind hξ_id hξ_ac hlog_int hlog_neg
      hA_int hα hα_eq)
    ⟨fun h ↦ C * ρ ^ (Nat.floor (h 0) + 1), γSeq, hmix, hγ_top, hγ_o, hγ_rate⟩
    ⟨a, ha1', garchVolField_antiClustering hα₀ hα₁ hβ₁ hκ₀ hξ_meas hξ_ind hξ_id hξ_ac
      hlog_int hlog_neg hA_int hα hα_eq hgeom ha1'⟩
    hY_stat
    (indepFun_fieldMap_garchVolField_of_indepFun_innov α₀ hα₁.le hβ₁.le hYξ_indep)
    hY_mom

/-- Bundled Example 2 theorem producing the unique Kesten exponent `α ∈ (0, κ₀)` together with
`SatisfiesSVFieldAssumptions` for every modulating field `Y` with a `(2 * α + δ)`-th moment. -/
theorem exists_kestenExponent_satisfiesSVFieldAssumptions_garchVolField {P : Measure Ω}
    {α₀ α₁ β₁ κ₀ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hκ₀ : 0 < κ₀)
    {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    {f_ξ : ℝ → ℝ} (hf_meas : Measurable f_ξ) (hf_pos : ∀ u, 0 < f_ξ u)
    (hμ_ξ : P.map (ξ 0) = volume.withDensity (fun u ↦ ENNReal.ofReal (f_ξ u)))
    (hlog_int : Integrable (fun ω ↦ Real.log (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω)) P)
    (hlog_neg : ∫ ω, Real.log (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ∂P < 0)
    (hA_int : Integrable (fun ω ↦ (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
    (hA_gt : 1 < ∫ ω, (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ^ κ₀ ∂P)
    {D : ℕ → Finset (Fin 1 → ℤ)} {tSeq : ℕ → Fin 1 → ℕ} {xSeq : ℕ → Fin 1 → ℝ}
    (hgeom : IsBoxApproxGeometry D tSeq xSeq)
    (hlog : Tendsto (fun n ↦ Real.log ((D n).card : ℝ) / (tSeq n 0 : ℝ)) atTop (𝓝 0)) :
    ∃! α : ℝ, α ∈ Set.Ioo 0 κ₀ ∧
      ProbabilityTheory.kestenMomentFun (ProbabilityTheory.garchFactor α₁ β₁ ξ 0) P α = 1 ∧
      ∀ (Y : (Fin 1 → ℤ) → Ω → ℝ), IsStationaryField P Y →
        IndepFun (fieldMap Y) (fun ω (u : ℤ) ↦ ξ u ω) P →
        (∃ γ > 2 * α, Integrable (fun ω ↦ |Y 0 ω| ^ γ) P) →
        SatisfiesSVFieldAssumptions P D tSeq lexLinearOrder Y (garchVolField α₀ α₁ β₁ ξ)
          (fun _ ↦ garchVolField α₀ α₁ β₁ ξ) (2 * α) 1
          (fun _ ↦ garchSphereSpectralMeasure α₁ β₁ α ξ P) (fun _ ↦ 1) (fun _ ↦ 1) := by
  have := hξ_ind.isProbabilityMeasure
  obtain ⟨α, ⟨hα, hα_eq⟩, huniq⟩ := ProbabilityTheory.existsUnique_kestenExponent
    (ProbabilityTheory.measurable_garchFactor α₁ β₁ hξ_meas 0)
    (ProbabilityTheory.garchFactor_pos hα₁.le hβ₁ ξ 0) hlog_int hlog_neg hκ₀ hA_int hA_gt
  refine ⟨α, ⟨hα, hα_eq, fun Y hY_stat hYξ hY_mom ↦
    satisfiesSVFieldAssumptions_garchVolField hα₀ hα₁ hβ₁ hκ₀ hξ_meas hξ_ind hξ_id hf_meas hf_pos
      hμ_ξ hlog_int hlog_neg hA_int hA_gt hα hα_eq hgeom hlog hY_stat hYξ hY_mom⟩,
    fun α' ⟨hα', hα'_eq, _⟩ ↦ huniq α' ⟨hα', hα'_eq⟩⟩

end Example2Assumptions

/-! ### 3. Section 8 Lemma: Forward-Product Cluster Functional -/

section Section8Lemma

variable {Ω : Type*}

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    (hS : S.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ S, Measurable (f i)) :
    Measurable (fun x ↦ S.sup' hS fun i ↦ f i x) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have heq : (fun x ↦ (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) fun i ↦ f i x) =
        fun x ↦ max (f a x) (t.sup' ht fun i ↦ f i x) := funext fun x ↦ Finset.sup'_cons ht _
    rw [heq]
    exact (hf a (Finset.mem_cons_self a t)).max (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Symmetric per-index truncation `r ↦ r · 1_{|r| ≤ K}` at level `K : ℝ`. -/
noncomputable def garchTrunc (K r : ℝ) : ℝ :=
  if |r| ≤ K then r else 0

/-- Definitional unfolding of `garchTrunc`. -/
lemma garchTrunc_def (K r : ℝ) : garchTrunc K r = if |r| ≤ K then r else 0 := by rfl

/-- Borel measurability of `garchTrunc K`. -/
lemma measurable_garchTrunc (K : ℝ) : Measurable (garchTrunc K) :=
  Measurable.ite (measurableSet_Iic.preimage continuous_abs.measurable) measurable_id
    measurable_const

/-- Uniform magnitude bound `|garchTrunc K r| ≤ max K 0`. -/
lemma abs_garchTrunc_le (K r : ℝ) : |garchTrunc K r| ≤ max K 0 := by
  dsimp [garchTrunc]; split_ifs with h
  · exact h.trans (le_max_left K 0)
  · rw [abs_zero]; exact le_max_right K 0

/-- Idempotence of `garchTrunc K` for nonnegative threshold `K ≥ 0`. -/
lemma garchTrunc_idempotent {K : ℝ} (hK : 0 ≤ K) (r : ℝ) :
    garchTrunc K (garchTrunc K r) = garchTrunc K r := by
  by_cases h : |r| ≤ K <;> simp [garchTrunc, h, hK]

/-- Spectral cluster functional `η^{K,m}((y_v))` with per-index truncation `1_{|y_v| ≤ K}` and
index `2 * α` (Corollary 4 / Section 8). -/
noncomputable def garchTruncSpectralEta [MeasurableSpace Ω] (P : Measure Ω)
    (Y : (Fin 1 → ℤ) → Ω → ℝ) (m : ℕ) (α : ℝ) (Θm : Measure (CubeSphere 1 m)) (K : ℝ)
    (y : (Fin 1 → ℤ) → ℝ) : ℝ :=
  ((fieldLaw P Y)[fun y' ↦ spectralClusterMoment lexLinearOrder m (2 * α) Θm
      (fun v ↦ garchTrunc K (y' v)) | strictFieldInvariantSigma 1] y) /
    ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ (2 * α) ∂Θm

/-- Definitional unfolding of `garchTruncSpectralEta`. -/
lemma garchTruncSpectralEta_def [MeasurableSpace Ω] (P : Measure Ω) (Y : (Fin 1 → ℤ) → Ω → ℝ)
    (m : ℕ) (α : ℝ) (Θm : Measure (CubeSphere 1 m)) (K : ℝ) (y : (Fin 1 → ℤ) → ℝ) :
    garchTruncSpectralEta P Y m α Θm K y =
      ((fieldLaw P Y)[fun y' ↦ spectralClusterMoment lexLinearOrder m (2 * α) Θm
          (fun v ↦ garchTrunc K (y' v)) | strictFieldInvariantSigma 1] y) /
        ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ (2 * α) ∂Θm := by rfl

/-- Pointwise forward-product GARCH cluster integrand for a fixed realization `y'` and sample `ω`
(Section 8 Lemma, repaired exponent `2 * α` and per-index truncation `1_{|y'_v| ≤ K}`). -/
noncomputable def garchForwardIntegrand (α₁ β₁ α : ℝ) (ξ : ℤ → Ω → ℝ) (K : ℝ) (m : ℕ)
    (hm : 1 ≤ m) (y' : (Fin 1 → ℤ) → ℝ) (ω : Ω) : ℝ :=
  max ((max (garchTrunc K (y' 0)) 0) ^ (2 * α) -
    (max ((Finset.Icc 1 m).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩ fun v ↦
      garchTrunc K (y' (fun _ ↦ (v : ℤ))) *
        Real.sqrt (∏ i ∈ Finset.Icc 1 v, ProbabilityTheory.garchFactor α₁ β₁ ξ (i : ℤ) ω))
      0) ^ (2 * α)) 0

/-- Definitional unfolding of `garchForwardIntegrand`. -/
lemma garchForwardIntegrand_def (α₁ β₁ α : ℝ) (ξ : ℤ → Ω → ℝ) (K : ℝ) (m : ℕ)
    (hm : 1 ≤ m) (y' : (Fin 1 → ℤ) → ℝ) (ω : Ω) :
    garchForwardIntegrand α₁ β₁ α ξ K m hm y' ω =
      max ((max (garchTrunc K (y' 0)) 0) ^ (2 * α) -
        (max ((Finset.Icc 1 m).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩ fun v ↦
          garchTrunc K (y' (fun _ ↦ (v : ℤ))) *
            Real.sqrt (∏ i ∈ Finset.Icc 1 v, ProbabilityTheory.garchFactor α₁ β₁ ξ (i : ℤ) ω))
          0) ^ (2 * α)) 0 := by rfl

/-- Nonnegativity of `garchForwardIntegrand`. -/
lemma garchForwardIntegrand_nonneg (α₁ β₁ α : ℝ) (ξ : ℤ → Ω → ℝ) (K : ℝ) (m : ℕ)
    (hm : 1 ≤ m) (y' : (Fin 1 → ℤ) → ℝ) (ω : Ω) :
    0 ≤ garchForwardIntegrand α₁ β₁ α ξ K m hm y' ω :=
  le_max_right _ _

/-- Forward-product GARCH cluster functional `η^{K,m}` of Section 8 (repaired exponent `2 * α` and
per-index truncation `1_{|Y_v| ≤ K}`), conditioned on `strictFieldInvariantSigma 1` under `P_Y`. -/
noncomputable def garchForwardEta [MeasurableSpace Ω] (α₁ β₁ α : ℝ) (ξ : ℤ → Ω → ℝ)
    (P : Measure Ω) (P_Y : Measure ((Fin 1 → ℤ) → ℝ)) (K : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (y : (Fin 1 → ℤ) → ℝ) : ℝ :=
  P_Y[fun y' ↦ ∫ ω, garchForwardIntegrand α₁ β₁ α ξ K m hm y' ω ∂P |
    strictFieldInvariantSigma 1] y

/-- Definitional unfolding of `garchForwardEta`. -/
lemma garchForwardEta_def [MeasurableSpace Ω] (α₁ β₁ α : ℝ) (ξ : ℤ → Ω → ℝ)
    (P : Measure Ω) (P_Y : Measure ((Fin 1 → ℤ) → ℝ)) (K : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (y : (Fin 1 → ℤ) → ℝ) :
    garchForwardEta α₁ β₁ α ξ P P_Y K m hm y =
      P_Y[fun y' ↦ ∫ ω, garchForwardIntegrand α₁ β₁ α ξ K m hm y' ω ∂P |
        strictFieldInvariantSigma 1] y := by rfl

/-- Pointwise spectral-to-forward identity: for every realization `y' : (Fin 1 → ℤ) → ℝ`, every
`m ≥ 1`, and every `K : ℝ`, normalizing `spectralClusterMoment` on `garchSphereSpectralMeasure` by
`𝔼[(Θ_0^m)_+^{2α}]` equals the forward-product expectation `∫ ω, garchForwardIntegrand ... ∂P`. -/
theorem garch_spectralClusterMoment_div_eq_forward [MeasurableSpace Ω] {P : Measure Ω}
    {α₀ α₁ β₁ α κ₀ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hα : 0 < α)
    (hκ₀ : α < κ₀) {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u))
    (hξ_ind : iIndepFun ξ P) (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hA_int : Integrable (fun ω ↦ (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
    (hA_eq : ProbabilityTheory.kestenMomentFun (ProbabilityTheory.garchFactor α₁ β₁ ξ 0) P α = 1)
    {m : ℕ} (hm : 1 ≤ m) (K : ℝ) (y' : (Fin 1 → ℤ) → ℝ) :
    (spectralClusterMoment lexLinearOrder m (2 * α)
        (garchSphereSpectralMeasure α₁ β₁ α ξ P m) (fun v ↦ garchTrunc K (y' v))) /
      (∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ (2 * α)
        ∂(garchSphereSpectralMeasure α₁ β₁ α ξ P m)) =
      ∫ ω, garchForwardIntegrand α₁ β₁ α ξ K m hm y' ω ∂P := by
  have := hξ_ind.isProbabilityMeasure
  have hR_int2α := integrable_garchScaleVec_rpow_two_mul hα₀ hα₁ hβ₁ hα hκ₀ hξ_meas
    hξ_ind hξ_id hA_int m
  let hne : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  let y1 : ℤ → ℝ := fun u ↦ y' (fun _ ↦ u)
  let yK : ℤ → ℝ := fun u ↦ if |y1 u| ≤ K then y1 u else 0
  have hden_eq :
      ∫ θ : CubeSphere 1 m, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ (2 * α)
        ∂(garchSphereSpectralMeasure α₁ β₁ α ξ P m) =
      ∫ θ : Fin (2 * m + 1) → ℝ, (max (θ ⟨m, by omega⟩) 0) ^ (2 * α)
        ∂(ProbabilityTheory.garchSpectralMeasure α₁ β₁ α ξ P m) := by
    refine integral_garchSphereSpectralMeasure_eq hξ_meas hR_int2α ?_ ?_ fun z hz ↦ ?_
    · exact ((((continuous_apply (⟨0, zero_mem_latticeCube m⟩ :
        {v : Fin 1 → ℤ // v ∈ latticeCube (0 : Fin 1 → ℤ) m})).comp
        continuous_subtype_val).max continuous_const).rpow_const
          fun _ ↦ Or.inr (by linarith)).measurable
    · exact (((measurable_pi_apply (⟨m, by omega⟩ : Fin (2 * m + 1))).max
        measurable_const).pow_const (2 * α))
    · have hne0 : cubeVecEquiv m z ≠ 0 := by
        rw [← norm_ne_zero_iff, (cubeVecEquiv m).norm_map, hz]; exact one_ne_zero
      rw [unitSphereProj_of_ne_zero hne0, (cubeVecEquiv m).norm_map, hz, inv_one, one_smul,
        cubeVecEquiv_apply, cubeFinEquiv_zero]
  have hnum_eq :
      spectralClusterMoment lexLinearOrder m (2 * α)
        (garchSphereSpectralMeasure α₁ β₁ α ξ P m) (fun v ↦ garchTrunc K (y' v)) =
      ∫ θ : Fin (2 * m + 1) → ℝ,
        max ((max (yK 0 * θ ⟨m, by omega⟩) 0) ^ (2 * α) -
          (max ((Finset.Icc 1 m).sup' hne fun v ↦
            yK (v : ℤ) * θ ⟨m + min v m, by omega⟩) 0) ^ (2 * α)) 0
        ∂(ProbabilityTheory.garchSpectralMeasure α₁ β₁ α ξ P m) := by
    rw [spectralClusterMoment_def]
    refine integral_garchSphereSpectralMeasure_eq hξ_meas hR_int2α
      (continuous_spectralClusterIntegrand lexLinearOrder m (by linarith) _).measurable ?_
      fun z hz ↦ ?_
    · have hsup_m : Measurable (fun θ : Fin (2 * m + 1) → ℝ ↦
          (Finset.Icc 1 m).sup' hne fun v ↦ yK (v : ℤ) * θ ⟨m + min v m, by omega⟩) :=
        measurable_finset_sup' (Finset.Icc 1 m) hne fun v _ ↦
          (measurable_pi_apply (⟨m + min v m, by omega⟩ : Fin (2 * m + 1))).const_mul _
      exact (((((measurable_pi_apply (⟨m, by omega⟩ : Fin (2 * m + 1))).const_mul (yK 0)).max
        measurable_const).pow_const (2 * α)).sub
        ((hsup_m.max measurable_const).pow_const (2 * α))).max measurable_const
    · have hne0 : cubeVecEquiv m z ≠ 0 := by
        rw [← norm_ne_zero_iff, (cubeVecEquiv m).norm_map, hz]; exact one_ne_zero
      have hproj : (unitSphereProj _ (cubeVecEquiv m z)).1 = cubeVecEquiv m z := by
        rw [unitSphereProj_of_ne_zero hne0, (cubeVecEquiv m).norm_map, hz, inv_one, one_smul]
      rw [spectralClusterIntegrand_def, hproj, cubeVecEquiv_apply, cubeFinEquiv_zero,
        weightedSpectralTerm_def, nonnegFinsetMax_def]
      have hbox_ne : (futureLocalBox (lexLinearOrder (d := 1)) m 0).Nonempty := by
        rw [futureLocalBox_one_eq_image_Icc]; exact hne.image _
      rw [dite_eq_left hbox_ne]
      have h0eq : garchTrunc K (y' 0) = yK 0 := by
        have hfun0 : (0 : Fin 1 → ℤ) = fun _ ↦ (0 : ℤ) := funext fun _ ↦ rfl
        simp [garchTrunc_def, yK, y1, hfun0]
      have hsup_eq :
          (futureLocalBox (lexLinearOrder (d := 1)) m 0).sup' hbox_ne
            (fun v ↦ garchTrunc K (y' v) * sphereExtend (unitSphereProj _ (cubeVecEquiv m z)) v) =
          (Finset.Icc 1 m).sup' hne (fun v ↦ yK (v : ℤ) * z ⟨m + min v m, by omega⟩) := by
        refine le_antisymm (Finset.sup'_le _ _ fun u hu ↦ ?_) (Finset.sup'_le _ _ fun v hv ↦ ?_)
        · rw [futureLocalBox_one_eq_image_Icc, Finset.mem_image] at hu
          rcases hu with ⟨v, hv, rfl⟩
          have hvm : v ≤ m := (Finset.mem_Icc.mp hv).2
          have hv_cube : (fun _ : Fin 1 ↦ (v : ℤ)) ∈ latticeCube (0 : Fin 1 → ℤ) m :=
            mem_latticeCube_iff_le_sub_le.mpr fun _ ↦ by simp; omega
          rw [sphereExtend_of_mem _ hv_cube, hproj, cubeVecEquiv_apply]
          have hidx : cubeFinEquiv m ⟨fun _ ↦ (v : ℤ), hv_cube⟩ = ⟨m + min v m, by omega⟩ := by
            ext; dsimp [cubeFinEquiv]; omega
          rw [hidx]
          exact Finset.le_sup' (f := fun k : ℕ ↦ yK (k : ℤ) * z ⟨m + min k m, by omega⟩) hv
        · have hvm : v ≤ m := (Finset.mem_Icc.mp hv).2
          have hv_box : (fun _ : Fin 1 ↦ (v : ℤ)) ∈
              futureLocalBox (lexLinearOrder (d := 1)) m 0 := by
            rw [futureLocalBox_one_eq_image_Icc]; exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
          have hv_cube := (mem_futureLocalBox_iff.mp hv_box).1
          have hidx : cubeFinEquiv m ⟨fun _ ↦ (v : ℤ), hv_cube⟩ = ⟨m + min v m, by omega⟩ := by
            ext; dsimp [cubeFinEquiv]; omega
          have heval : yK (v : ℤ) * z ⟨m + min v m, by omega⟩ =
              garchTrunc K (y' (fun _ ↦ (v : ℤ))) *
                sphereExtend (unitSphereProj _ (cubeVecEquiv m z)) (fun _ ↦ (v : ℤ)) := by
            rw [sphereExtend_of_mem _ hv_cube, hproj, cubeVecEquiv_apply, hidx]; rfl
          rw [heval]
          exact Finset.le_sup' (f := fun u ↦ garchTrunc K (y' u) *
            sphereExtend (unitSphereProj _ (cubeVecEquiv m z)) u) hv_box
      rw [h0eq, hsup_eq]
  rw [div_eq_inv_mul, hden_eq, hnum_eq]
  have hmain := garchExtremalFunctional_eq_spectral hα₀ hα₁ hβ₁ hα hκ₀ hξ_meas
    hξ_ind hξ_id hA_int hA_eq hm y1 K
  dsimp only at hmain
  rw [hmain]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have hfun0 : (0 : Fin 1 → ℤ) = fun _ ↦ (0 : ℤ) := funext fun _ ↦ rfl
  simp only [garchForwardIntegrand_def, garchTrunc_def, y1, hfun0]

/-- **Section 8 Lemma (repaired)**: for every `m ≥ 1` and `K : ℝ`, for `fieldLaw P Y`-a.e. `y`,
the truncated spectral cluster functional `garchTruncSpectralEta` equals the forward-product
functional `garchForwardEta` with exponent `2 * α` and per-index truncation `1_{|Y_v| ≤ K}`. -/
theorem lem_garch_etaTrunc_eq [MeasurableSpace Ω] {P : Measure Ω} {α₀ α₁ β₁ α κ₀ : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hα : 0 < α) (hκ₀ : α < κ₀)
    {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hA_int : Integrable (fun ω ↦ (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
    (hA_eq : ProbabilityTheory.kestenMomentFun (ProbabilityTheory.garchFactor α₁ β₁ ξ 0) P α = 1)
    (Y : (Fin 1 → ℤ) → Ω → ℝ) {m : ℕ} (hm : 1 ≤ m) (K : ℝ) :
    garchTruncSpectralEta P Y m α (garchSphereSpectralMeasure α₁ β₁ α ξ P m) K =ᵐ[fieldLaw P Y]
      garchForwardEta α₁ β₁ α ξ P (fieldLaw P Y) K m hm := by
  let Θm := garchSphereSpectralMeasure α₁ β₁ α ξ P m
  set c₀ : ℝ := ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ (2 * α) ∂Θm
  have hfun_eq :
      (fun y' : (Fin 1 → ℤ) → ℝ ↦ ∫ ω, garchForwardIntegrand α₁ β₁ α ξ K m hm y' ω ∂P) =
      c₀⁻¹ • (fun y' : (Fin 1 → ℤ) → ℝ ↦
        spectralClusterMoment lexLinearOrder m (2 * α) Θm (fun v ↦ garchTrunc K (y' v))) := by
    ext y'
    simp only [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    exact (garch_spectralClusterMoment_div_eq_forward hα₀ hα₁ hβ₁ hα hκ₀ hξ_meas hξ_ind hξ_id
      hA_int hA_eq hm K y').symm
  have hce := condExp_smul (μ := fieldLaw P Y) (m := strictFieldInvariantSigma 1) c₀⁻¹
    (fun y' : (Fin 1 → ℤ) → ℝ ↦
      spectralClusterMoment lexLinearOrder m (2 * α) Θm (fun v ↦ garchTrunc K (y' v)))
  filter_upwards [hce] with y hy
  simp only [garchTruncSpectralEta_def, garchForwardEta_def, hfun_eq]
  rw [hy]
  simp [Θm, c₀, smul_eq_mul, div_eq_inv_mul]

/-- Equivalent form of the Section 8 Lemma stated directly on `etaField` applied to the
per-index truncated field `fun v ω ↦ garchTrunc K (Y v ω)` for `K ≥ 0`. -/
theorem lem_garch_etaField_trunc_eq [MeasurableSpace Ω] {P : Measure Ω} {α₀ α₁ β₁ α κ₀ : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hα : 0 < α) (hκ₀ : α < κ₀)
    {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hA_int : Integrable (fun ω ↦ (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
    (hA_eq : ProbabilityTheory.kestenMomentFun (ProbabilityTheory.garchFactor α₁ β₁ ξ 0) P α = 1)
    {Y : (Fin 1 → ℤ) → Ω → ℝ} (hY_meas : ∀ v, AEMeasurable (Y v) P)
    {m : ℕ} (hm : 1 ≤ m) {K : ℝ} (hK : 0 ≤ K) :
    let YK : (Fin 1 → ℤ) → Ω → ℝ := fun v ω ↦ garchTrunc K (Y v ω)
    etaField P YK lexLinearOrder m (2 * α) (garchSphereSpectralMeasure α₁ β₁ α ξ P m)
      =ᵐ[fieldLaw P YK]
      garchForwardEta α₁ β₁ α ξ P (fieldLaw P YK) K m hm := by
  intro YK
  let Θm := garchSphereSpectralMeasure α₁ β₁ α ξ P m
  have hYK_meas : ∀ v, AEMeasurable (YK v) P := fun v ↦
    (measurable_garchTrunc K).comp_aemeasurable (hY_meas v)
  have hS : MeasurableSet {y : (Fin 1 → ℤ) → ℝ | ∀ v ∈ latticeCube (0 : Fin 1 → ℤ) m, |y v| ≤ K} :=
    (show {y : (Fin 1 → ℤ) → ℝ | ∀ v ∈ latticeCube (0 : Fin 1 → ℤ) m, |y v| ≤ K} =
      ⋂ v ∈ latticeCube (0 : Fin 1 → ℤ) m, (fun y : (Fin 1 → ℤ) → ℝ ↦ |y v|) ⁻¹' Set.Iic K by
      ext; simp) ▸ Finset.measurableSet_biInter (latticeCube (0 : Fin 1 → ℤ) m) fun v _ ↦
        measurableSet_Iic.preimage (continuous_abs.measurable.comp (measurable_pi_apply v))
  have hae_bounded : ∀ᵐ y ∂(fieldLaw P YK),
      ∀ v ∈ latticeCube (0 : Fin 1 → ℤ) m, |y v| ≤ K := by
    rw [fieldLaw_def, ae_map_iff (aemeasurable_fieldMap hYK_meas) hS]
    refine Eventually.of_forall fun ω v _ ↦ ?_
    simpa [fieldMap_apply, YK, max_eq_left hK] using abs_garchTrunc_le K (Y v ω)
  have hmom_ae : spectralClusterMoment lexLinearOrder m (2 * α) Θm =ᵐ[fieldLaw P YK]
      fun y' ↦ spectralClusterMoment lexLinearOrder m (2 * α) Θm (fun v ↦ garchTrunc K (y' v)) := by
    refine hae_bounded.mono fun y hy ↦ ?_
    simp only [spectralClusterMoment_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    have h0 : garchTrunc K (y 0) = y 0 := by simp [garchTrunc_def, hy 0 (zero_mem_latticeCube m)]
    have hbox : weightedSpectralTerm (futureLocalBox lexLinearOrder m 0) y θ =
        weightedSpectralTerm (futureLocalBox lexLinearOrder m 0)
          (fun v ↦ garchTrunc K (y v)) θ := by
      simp only [weightedSpectralTerm_def, nonnegFinsetMax_def]
      split_ifs with hne
      · congr 1
        refine Finset.sup'_congr hne rfl fun v hv ↦ ?_
        simp [garchTrunc_def, hy v (mem_futureLocalBox_iff.mp hv).1]
      · rfl
    simp only [spectralClusterIntegrand_def, h0, hbox]
  have hce_eq := condExp_congr_ae (μ := fieldLaw P YK) (m := strictFieldInvariantSigma 1) hmom_ae
  have htrunc := lem_garch_etaTrunc_eq hα₀ hα₁ hβ₁ hα hκ₀ hξ_meas hξ_ind hξ_id hA_int hA_eq
    YK hm K
  filter_upwards [hce_eq, htrunc] with y hy1 hy2
  rw [etaField_def, hy1]
  simpa only [garchTruncSpectralEta_def, Θm] using hy2

/-- **Ergodic specialization of the Section 8 Lemma**: when `Y` is stationary and ergodic,
`garchTruncSpectralEta` and `garchForwardEta` are a.e. constant and equal to the unconditional
double expectation over `(Y, ξ)`. -/
theorem lem_garch_etaTrunc_ergodic_eq [MeasurableSpace Ω] {P : Measure Ω} {α₀ α₁ β₁ α κ₀ : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hα : 0 < α) (hκ₀ : α < κ₀)
    {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hA_int : Integrable (fun ω ↦ (ProbabilityTheory.garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
    (hA_eq : ProbabilityTheory.kestenMomentFun (ProbabilityTheory.garchFactor α₁ β₁ ξ 0) P α = 1)
    {Y : (Fin 1 → ℤ) → Ω → ℝ} (hY_stat : IsStationaryField P Y)
    (hY_erg : IsErgodicField P Y) {m : ℕ} (hm : 1 ≤ m) (K : ℝ) :
    garchTruncSpectralEta P Y m α (garchSphereSpectralMeasure α₁ β₁ α ξ P m) K =ᵐ[fieldLaw P Y]
      fun _ ↦ ∫ ω_Y, (∫ ω_ξ, garchForwardIntegrand α₁ β₁ α ξ K m hm
        (fieldMap Y ω_Y) ω_ξ ∂P) ∂P := by
  have := hξ_ind.isProbabilityMeasure
  let _ := hY_stat.isProbabilityMeasure_fieldLaw
  let Θm := garchSphereSpectralMeasure α₁ β₁ α ξ P m
  have hR_int2α := integrable_garchScaleVec_rpow_two_mul hα₀ hα₁ hβ₁ hα hκ₀ hξ_meas
    hξ_ind hξ_id hA_int m
  let _ : IsProbabilityMeasure Θm :=
    isProbabilityMeasure_garchSphereSpectralMeasure hα hξ_meas hR_int2α
  let F : ((Fin 1 → ℤ) → ℝ) → ℝ :=
    fun y' ↦ ∫ ω_ξ, garchForwardIntegrand α₁ β₁ α ξ K m hm y' ω_ξ ∂P
  set c₀ : ℝ := ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ (2 * α) ∂Θm
  have hF_eq : ∀ y', F y' =
      (spectralClusterMoment lexLinearOrder m (2 * α) Θm (fun v ↦ garchTrunc K (y' v))) / c₀ :=
    fun y' ↦ (garch_spectralClusterMoment_div_eq_forward hα₀ hα₁ hβ₁ hα hκ₀ hξ_meas hξ_ind hξ_id
      hA_int hA_eq hm K y').symm
  have hF_meas : Measurable F := by
    have htrunc_field : Measurable (fun (y' : (Fin 1 → ℤ) → ℝ) (v : Fin 1 → ℤ) ↦
        garchTrunc K (y' v)) :=
      measurable_pi_iff.mpr fun v ↦ (measurable_garchTrunc K).comp (measurable_pi_apply v)
    have hmom_meas : Measurable (spectralClusterMoment lexLinearOrder m (2 * α) Θm) := by
      have heq : spectralClusterMoment lexLinearOrder m (2 * α) Θm =
          (fun y ↦ ∫ θ, (weightedSpectralTerm (insert 0 (futureLocalBox lexLinearOrder m 0))
            y θ) ^ (2 * α) ∂Θm) -
          (fun y ↦ ∫ θ, (weightedSpectralTerm (futureLocalBox lexLinearOrder m 0)
            y θ) ^ (2 * α) ∂Θm) := funext fun y ↦ spectralClusterMoment_eq_sub (by linarith) y
      rw [heq]
      exact (measurable_weightedSpectralTerm_integral (2 * α) Θm _).sub
        (measurable_weightedSpectralTerm_integral (2 * α) Θm _)
    rw [show F = fun y' ↦
        spectralClusterMoment lexLinearOrder m (2 * α) Θm (fun v ↦ garchTrunc K (y' v)) / c₀ from
      funext hF_eq]
    exact (hmom_meas.comp htrunc_field).div_const c₀
  have hF_int : Integrable F (fieldLaw P Y) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable ((max K 0) ^ (2 * α))
      (Eventually.of_forall fun y' ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun ω ↦
      garchForwardIntegrand_nonneg α₁ β₁ α ξ K m hm y' ω)]
    have hle : ∀ ω, garchForwardIntegrand α₁ β₁ α ξ K m hm y' ω ≤ (max K 0) ^ (2 * α) := fun ω ↦ by
      rw [garchForwardIntegrand_def]
      refine max_le ((sub_le_self _ (Real.rpow_nonneg (le_max_right _ _) _)).trans ?_)
        (Real.rpow_nonneg (le_max_right K 0) _)
      exact Real.rpow_le_rpow (le_max_right _ _)
        (max_le ((le_abs_self _).trans (abs_garchTrunc_le K (y' 0))) (le_max_right K 0))
        (by linarith)
    have hI : Integrable (fun ω ↦ garchForwardIntegrand α₁ β₁ α ξ K m hm y' ω) P := by
      have hsup_m : Measurable (fun ω ↦
          (Finset.Icc 1 m).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩ fun v ↦
            garchTrunc K (y' (fun _ ↦ (v : ℤ))) *
              Real.sqrt (∏ i ∈ Finset.Icc 1 v,
                ProbabilityTheory.garchFactor α₁ β₁ ξ (i : ℤ) ω)) :=
        measurable_finset_sup' (Finset.Icc 1 m) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩ fun v _ ↦
          ((Finset.measurable_prod (Finset.Icc 1 v) fun i _ ↦
            ProbabilityTheory.measurable_garchFactor α₁ β₁ hξ_meas (i : ℤ)).sqrt).const_mul _
      have hmeas_int : Measurable (fun ω ↦ garchForwardIntegrand α₁ β₁ α ξ K m hm y' ω) :=
        (measurable_const.sub ((hsup_m.max measurable_const).pow_const (2 * α))).max
          measurable_const
      exact Integrable.of_bound hmeas_int.aestronglyMeasurable ((max K 0) ^ (2 * α))
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (garchForwardIntegrand_nonneg α₁ β₁ α ξ K m hm y' ω)]
          exact hle ω)
    exact (integral_mono hI (integrable_const _) hle).trans_eq (by simp [Measure.real])
  have herg := condExp_strictFieldInvariantSigma_ae_eq_integral (fieldLaw P Y)
    (isErgodicField_iff.mp hY_erg) hF_int
  have hmap_int : ∫ y', F y' ∂(fieldLaw P Y) = ∫ ω_Y, F (fieldMap Y ω_Y) ∂P := by
    rw [fieldLaw_def, integral_map hY_stat.aemeasurable_fieldMap hF_meas.aestronglyMeasurable]
  have htrunc := lem_garch_etaTrunc_eq hα₀ hα₁ hβ₁ hα hκ₀ hξ_meas hξ_ind hξ_id hA_int hA_eq Y hm K
  filter_upwards [htrunc, herg] with y hy1 hy2
  rw [hy1, garchForwardEta_def]
  change (fieldLaw P Y)[F | strictFieldInvariantSigma 1] y = ∫ ω_Y, F (fieldMap Y ω_Y) ∂P
  rw [hy2, hmap_int]

end Section8Lemma

end Papers.arxiv_2301_10113
