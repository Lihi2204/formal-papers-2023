/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Mielke, "Non-equilibrium steady
   states as saddle points and EDP-convergence for slow-fast gradient systems",
   arXiv:2303.07175, https://arxiv.org/abs/2303.07175, DOI: https://doi.org/10.1063/5.0149910.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07175.SlowFastReduction
public import Papers.arxiv_2303_07175.MembranePDE
public import Papers.arxiv_2303_07175.MembraneRDS
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Membrane EDP-Convergence Applications and Case-2 BER Reductions

Formalizes Section 5 applications from `NESS_saddle20231005.ltx`
connecting the static membrane minimax reductions of `MembranePDE` and `MembraneRDS` to the
abstract Case-2 slow-fast BER framework of `SlowFastReduction`, proved under standard Lean axioms:

1. **Dual-to-primal dissipation construction**: Fenchel-conjugate primal reconstruction
   `dualToPrimalDissip`, `isDissipPotential_of_dual`, `dissipConj_of_dual`,
   `hasBERStructure_of_dual`, and `bFun_of_dual`.
2. **Linear diffusive membrane (§5.1 `\label{su:DiffMembrPDE}`, ltx:2187–2222)**: port extractors
   `membranePortLeft`/`membranePortRight`, harmonic-mean quadratic potential `membraneQuadRY`,
   closed-form primal evaluation `membraneQuadRY_eq`, port Fréchet derivative
   `hasFDerivAt_membraneQuadRStarY`, and Case-2 reduction `membraneQuad_case2_reduction` /
   `membraneQuad_case2_flux_hasFDerivAt`.
3. **Otto-structure membrane (§5.2 `\label{su:DiffMembrOtt}`, ltx:2389–2403)**: cosh port
   dissipation `ottoMembraneRY`, driving force `ottoMembraneDE_Y`, BER equivalence with the
   saddle-point minimax `ottoMembrane_bFun_eq_saddle_minimax`, and `ottoMembrane_case2_reduction`.
4. **Reaction-diffusion membrane (§5.3 `\label{th:MembRDS}`, ltx:2501–2528)**: reduced cosh
   port dissipation `rdsReducedRY`, Sturm–Liouville minimax bridge
   `rdsReduced_bFun_eq_saddle_minimax`, and `rdsReduced_case2_reduction`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2303_07175

/-! ### Dual-to-Primal Dissipation Reconstruction -/

section DualToPrimal

/-- Primal dissipation potential `R_Y(y, v)` reconstructed from a real dual potential
`RStar : Y → StrongDual ℝ Y → ℝ` via the flipped Fenchel conjugate. -/
def dualToPrimalDissip {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (RStar : Y → StrongDual ℝ Y → ℝ) (y v : Y) : EReal :=
  TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip (fun η ↦ (RStar y η : EReal)) v

theorem dualToPrimalDissip_def {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (RStar : Y → StrongDual ℝ Y → ℝ) :
    dualToPrimalDissip RStar = fun y v ↦
      TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip (fun η ↦ (RStar y η : EReal)) v := by
  rfl

@[simp, grind =]
theorem dualToPrimalDissip_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (RStar : Y → StrongDual ℝ Y → ℝ) (y v : Y) :
    dualToPrimalDissip RStar y v =
      TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip (fun η ↦ (RStar y η : EReal)) v := by
  rfl

private lemma lowerSemicontinuous_coe_ereal {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    (hf : LowerSemicontinuous f) : LowerSemicontinuous (fun x ↦ (f x : EReal)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage] at hf ⊢
  intro r
  induction r with
  | bot =>
    have hbot : (fun x ↦ (f x : EReal)) ⁻¹' Iic ⊥ = ∅ := by
      ext x; simp [EReal.coe_ne_bot]
    rw [hbot]; exact isClosed_empty
  | top =>
    have htop : (fun x ↦ (f x : EReal)) ⁻¹' Iic ⊤ = Set.univ := by
      ext x; simp
    rw [htop]; exact isClosed_univ
  | coe s =>
    have hcoe : (fun x ↦ (f x : EReal)) ⁻¹' Iic (s : EReal) = f ⁻¹' Iic s := by
      ext x; simp [EReal.coe_le_coe_iff]
    rw [hcoe]; exact hf s

/-- Any nonnegative real dual potential vanishing at `η = 0` generates a primal
`IsDissipPotential` via `dualToPrimalDissip`. -/
theorem isDissipPotential_of_dual {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {RStar : Y → StrongDual ℝ Y → ℝ}
    (hnonneg : ∀ y η, 0 ≤ RStar y η) (hzero : ∀ y, RStar y 0 = 0) :
    IsDissipPotential (dualToPrimalDissip RStar) := by
  have hR_nonneg (y v : Y) : 0 ≤ dualToPrimalDissip RStar y v := by
    have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing.flip
      (fun η ↦ (RStar y η : EReal)) 0 v
    simpa [dualToPrimalDissip_apply, LinearMap.flip_apply, TauCeti.strongDualPairing_apply,
      hzero y] using hsub
  refine ⟨hR_nonneg, fun y ↦ le_antisymm ?_ (hR_nonneg y 0), fun y ↦ ?_, fun y ↦ ?_⟩
  · refine TauCeti.fenchelConjugate_le TauCeti.strongDualPairing.flip fun η ↦ ?_
    rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, map_zero, EReal.coe_zero, zero_sub]
    simpa using EReal.neg_le_neg_iff.mpr (EReal.coe_nonneg.mpr (hnonneg y η))
  · exact TauCeti.lowerSemicontinuous_fenchelConjugate TauCeti.strongDualPairing.flip
      (fun η ↦ η.continuous.congr fun x ↦ by
        rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply]) _
  · exact TauCeti.convex_epigraph_fenchelConjugate TauCeti.strongDualPairing.flip _

/-- Fenchel–Moreau inversion for `dualToPrimalDissip`: on a reflexive space `Y`, if `RStar y` is
lower semicontinuous and globally convex for every `y`, then `dissipConj` recovers `RStar`. -/
theorem dissipConj_of_dual {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {RStar : Y → StrongDual ℝ Y → ℝ}
    (hlsc : ∀ y, LowerSemicontinuous (RStar y))
    (hconv : ∀ y, ConvexOn ℝ Set.univ (RStar y))
    (y : Y) (η : StrongDual ℝ Y) :
    dissipConj (dualToPrimalDissip RStar) y η = (RStar y η : EReal) := by
  have hB_rep : ∀ ℓ : StrongDual ℝ (StrongDual ℝ Y),
      ∃ v : Y, ∀ η' : StrongDual ℝ Y, TauCeti.strongDualPairing.flip η' v = ℓ η' :=
    fun ℓ ↦ let ⟨v, hv⟩ := hY ℓ; ⟨v, fun η' ↦ by
      rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, ← NormedSpace.dual_def]
      exact congrArg (fun f : StrongDual ℝ (StrongDual ℝ Y) ↦ f η') hv⟩
  have hepi : Convex ℝ {p : StrongDual ℝ Y × ℝ | (RStar y p.1 : EReal) ≤ (p.2 : EReal)} := by
    simpa only [Set.mem_univ, ite_true] using
      TauCeti.convexOn_iff_convex_epigraph_ite.mp (hconv y)
  rw [dissipConj_apply, dualToPrimalDissip_def]
  exact congrFun (TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
    (B := TauCeti.strongDualPairing.flip) hB_rep hepi
    (lowerSemicontinuous_coe_ereal (hlsc y)) (fun _ ↦ EReal.coe_ne_bot _)) η

/-- Every `dualToPrimalDissip` induces a BER structure `(DE_Y, R_Y)` for `bFun R_Y DE_Y`. -/
theorem hasBERStructure_of_dual {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {RStar : Y → StrongDual ℝ Y → ℝ} (DE_Y : Y → StrongDual ℝ Y)
    (hnonneg : ∀ y η, 0 ≤ RStar y η) (hzero : ∀ y, RStar y 0 = 0) :
    HasBERStructure (bFun (dualToPrimalDissip RStar) DE_Y) DE_Y (dualToPrimalDissip RStar) :=
  hasBERStructure_iff.mpr ⟨isDissipPotential_of_dual hnonneg hzero, fun _ _ ↦ rfl⟩

/-- Explicit real B-function evaluation for `dualToPrimalDissip` under reflexivity, lower
semicontinuity, and convexity. -/
theorem bFun_of_dual {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {RStar : Y → StrongDual ℝ Y → ℝ}
    (hlsc : ∀ y, LowerSemicontinuous (RStar y))
    (hconv : ∀ y, ConvexOn ℝ Set.univ (RStar y))
    (DE_Y : Y → StrongDual ℝ Y) (y : Y) (η : StrongDual ℝ Y) :
    bFun (dualToPrimalDissip RStar) DE_Y y η =
      ((RStar y η - RStar y (-DE_Y y) : ℝ) : EReal) := by
  rw [bFun_apply, dissipConj_of_dual hY hlsc hconv y η,
    dissipConj_of_dual hY hlsc hconv y (-DE_Y y), EReal.coe_sub]

private lemma convexOn_comp_linearMap {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {f : F → ℝ} (hf : ConvexOn ℝ Set.univ f) (L : E →ₗ[ℝ] F) :
    ConvexOn ℝ Set.univ (fun x ↦ f (L x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, map_add, map_smul]
  exact hf.2 (mem_univ (L x)) (mem_univ (L y)) ha hb hab

end DualToPrimal

/-! ### Part 1: Linear Diffusive Membrane (`§5.1`, `su:DiffMembrPDE`) -/

section DiffMembranePDE

/-- Left-port extractor `η ↦ (i ↦ η (e_i, 0))` on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
def membranePortLeft {n : ℕ} :
    StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] (Fin n → ℝ) where
  toFun η i := η (EuclideanSpace.single i 1, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_eval_const (EuclideanSpace.single i 1, 0)

/-- Right-port extractor `η ↦ (i ↦ η (0, e_i))` on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
def membranePortRight {n : ℕ} :
    StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] (Fin n → ℝ) where
  toFun η i := η (0, EuclideanSpace.single i 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_eval_const (0, EuclideanSpace.single i 1)

theorem membranePortLeft_def {n : ℕ}
    (η : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    membranePortLeft η i = η (EuclideanSpace.single i 1, 0) := by rfl

@[simp, grind =]
theorem membranePortLeft_apply {n : ℕ}
    (η : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    membranePortLeft η i = η (EuclideanSpace.single i 1, 0) := by rfl

theorem membranePortRight_def {n : ℕ}
    (η : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    membranePortRight η i = η (0, EuclideanSpace.single i 1) := by rfl

@[simp, grind =]
theorem membranePortRight_apply {n : ℕ}
    (η : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    membranePortRight η i = η (0, EuclideanSpace.single i 1) := by rfl

/-- Reduced quadratic dual dissipation potential on the port space
`Y = EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` (`ltx:2205–2207`). -/
def membraneQuadRStarY {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (η : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ :=
  membraneQuadEffDual K (membranePortLeft η) (membranePortRight η)

theorem membraneQuadRStarY_def {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    membraneQuadRStarY K = fun _ η ↦
      membraneQuadEffDual K (membranePortLeft η) (membranePortRight η) := by rfl

@[simp, grind =]
theorem membraneQuadRStarY_apply {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (η : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    membraneQuadRStarY K y η =
      membraneQuadEffDual K (membranePortLeft η) (membranePortRight η) := by rfl

/-- Primal reduced dissipation potential `R_Y` for the linear diffusive membrane, obtained
as the Fenchel conjugate of `membraneQuadRStarY K`. -/
def membraneQuadRY {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EReal :=
  dualToPrimalDissip (membraneQuadRStarY K)

theorem membraneQuadRY_def {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    membraneQuadRY K = dualToPrimalDissip (membraneQuadRStarY K) := by rfl

@[simp, grind =]
theorem membraneQuadRY_apply {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (y v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    membraneQuadRY K y v = TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
      (fun η ↦ (membraneQuadRStarY K y η : EReal)) v := by rfl

private lemma euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext i
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma dual_prod_euclideanSpace_apply {n : ℕ}
    (η : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    η v = (v.1 : Fin n → ℝ) ⬝ᵥ membranePortLeft η +
      (v.2 : Fin n → ℝ) ⬝ᵥ membranePortRight η := by
  have hv1 : v.1 = ∑ i : Fin n, v.1 i • EuclideanSpace.single i (1 : ℝ) :=
    euclideanSpace_eq_sum_single v.1
  have hv2 : v.2 = ∑ i : Fin n, v.2 i • EuclideanSpace.single i (1 : ℝ) :=
    euclideanSpace_eq_sum_single v.2
  have hv : v =
      (∑ i : Fin n, v.1 i • (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))) +
      (∑ i : Fin n, v.2 i • ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single i (1 : ℝ))) := by
    apply Prod.ext
    · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
      simp only [Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero]
      exact hv1
    · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
      simp only [Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add]
      exact hv2
  conv_lhs => rw [hv]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, dotProduct, membranePortLeft_apply,
    membranePortRight_apply]

private lemma exists_dual_with_ports {n : ℕ} (a b : Fin n → ℝ) :
    ∃ η : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      membranePortLeft η = a ∧ membranePortRight η = b := by
  let ξ₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((WithLp.equiv 2 (Fin n → ℝ)).symm a)
  let ξ₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((WithLp.equiv 2 (Fin n → ℝ)).symm b)
  refine ⟨ξ₁.coprod ξ₂, ?_, ?_⟩
  · ext i
    simp [ξ₁, ξ₂, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
  · ext i
    simp [ξ₁, ξ₂, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]

private lemma membraneQuadRStarY_nonneg {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (K x).PosDef)
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (η : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    0 ≤ membraneQuadRStarY K y η := by
  have hHpos := (harmonicMeanMatrix_posDef_of_continuousOn hKc hKpos).1
  rw [membraneQuadRStarY_apply, membraneQuadEffDual_def]
  refine mul_nonneg (by norm_num) ?_
  simpa only [star_trivial] using
    hHpos.posSemidef.dotProduct_mulVec_nonneg (membranePortRight η - membranePortLeft η)

private lemma membraneQuadRStarY_zero {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    membraneQuadRStarY K y 0 = 0 := by
  simp [membraneQuadRStarY_apply, membraneQuadEffDual_def]

private lemma membraneQuadRStarY_continuous {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    Continuous (membraneQuadRStarY K y) := by
  let diff : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → Fin n → ℝ :=
    fun η ↦ membranePortRight η - membranePortLeft η
  have hdiff : Continuous diff := membranePortRight.continuous.sub membranePortLeft.continuous
  have hcoord : ∀ i : Fin n, Continuous (fun η ↦ diff η i) :=
    fun i ↦ (continuous_apply i).comp hdiff
  have heq : membraneQuadRStarY K y = fun η ↦
      (1 / 2 : ℝ) * ∑ i : Fin n, diff η i * ∑ j : Fin n, harmonicMeanMatrix K i j * diff η j := by
    ext η
    simp [membraneQuadRStarY_apply, membraneQuadEffDual_def, diff, dotProduct, Matrix.mulVec]
  rw [heq]
  fun_prop

private lemma membraneQuadRStarY_convexOn {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (K x).PosDef)
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (membraneQuadRStarY K y) := by
  obtain ⟨hHpos, hHsymm⟩ := harmonicMeanMatrix_posDef_of_continuousOn hKc hKpos
  let H := harmonicMeanMatrix K
  have hsymm : ∀ u v : Fin n → ℝ, u ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ u) := fun u v ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHsymm.eq, dotProduct_comm]
  have hq : ConvexOn ℝ Set.univ (fun z : Fin n → ℝ ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z))) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hnn : 0 ≤ (1 / 2 : ℝ) * a * b * ((u - v) ⬝ᵥ (H *ᵥ (u - v))) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hb)
        (by simpa only [star_trivial] using hHpos.posSemidef.dotProduct_mulVec_nonneg (u - v))
    have hid : a * ((1 / 2 : ℝ) * (u ⬝ᵥ (H *ᵥ u))) + b * ((1 / 2 : ℝ) * (v ⬝ᵥ (H *ᵥ v))) -
        (1 / 2 : ℝ) * ((a • u + b • v) ⬝ᵥ (H *ᵥ (a • u + b • v))) =
        (1 / 2 : ℝ) * a * b * ((u - v) ⬝ᵥ (H *ᵥ (u - v))) := by
      calc a * ((1 / 2 : ℝ) * (u ⬝ᵥ (H *ᵥ u))) + b * ((1 / 2 : ℝ) * (v ⬝ᵥ (H *ᵥ v))) -
            (1 / 2 : ℝ) * ((a • u + b • v) ⬝ᵥ (H *ᵥ (a • u + b • v)))
          = a * (a + b) * ((1 / 2 : ℝ) * (u ⬝ᵥ (H *ᵥ u))) +
              b * (a + b) * ((1 / 2 : ℝ) * (v ⬝ᵥ (H *ᵥ v))) -
              (1 / 2 : ℝ) * ((a • u + b • v) ⬝ᵥ (H *ᵥ (a • u + b • v))) := by
            rw [hab, mul_one, mul_one]
        _ = (1 / 2 : ℝ) * a * b * ((u - v) ⬝ᵥ (H *ᵥ (u - v))) := by
            simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
              smul_dotProduct, dotProduct_smul, smul_eq_mul, Matrix.mulVec_sub, sub_dotProduct,
              dotProduct_sub, hsymm u v]
            ring
    simp only [smul_eq_mul]
    linarith
  have hlin : membraneQuadRStarY K y =
      fun η ↦ (1 / 2 : ℝ) * (((membranePortRight - membranePortLeft).toLinearMap η) ⬝ᵥ
        (H *ᵥ ((membranePortRight - membranePortLeft).toLinearMap η))) := by
    ext η
    simp [membraneQuadRStarY_apply, membraneQuadEffDual_def, H]
  rw [hlin]
  exact convexOn_comp_linearMap hq (membranePortRight - membranePortLeft).toLinearMap

/-- `membraneQuadRY K` is a primal dissipation potential whenever `K` is continuous and
positive definite on `[-1, 1]`. -/
theorem isDissipPotential_membraneQuadRY {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (K x).PosDef) :
    IsDissipPotential (membraneQuadRY K) :=
  isDissipPotential_of_dual (membraneQuadRStarY_nonneg hKc hKpos) (membraneQuadRStarY_zero K)

/-- Exact conjugate recovery `dissipConj (membraneQuadRY K) y η = membraneQuadRStarY K y η`. -/
theorem dissipConj_membraneQuadRY {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (K x).PosDef)
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (η : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    dissipConj (membraneQuadRY K) y η = (membraneQuadRStarY K y η : EReal) :=
  dissipConj_of_dual TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    (fun z ↦ (membraneQuadRStarY_continuous K z).lowerSemicontinuous)
    (membraneQuadRStarY_convexOn hKc hKpos) y η

/-- The reduced quadratic membrane potential yields a BER structure `(DE_Y, membraneQuadRY K)`. -/
theorem membraneQuad_hasBERStructure {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (K x).PosDef)
    (DE_Y : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    HasBERStructure (bFun (membraneQuadRY K) DE_Y) DE_Y (membraneQuadRY K) :=
  hasBERStructure_of_dual DE_Y (membraneQuadRStarY_nonneg hKc hKpos) (membraneQuadRStarY_zero K)

/-- Closed-form primal evaluation of `membraneQuadRY` (`ltx:2211–2213`): finite and equal to
`(1/2) v₂ · ℍ_K⁻¹ v₂` when `v₁ + v₂ = 0`, and `⊤` otherwise. -/
theorem membraneQuadRY_eq {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (K x).PosDef)
    (y v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    membraneQuadRY K y v =
      if (v.1 : Fin n → ℝ) + (v.2 : Fin n → ℝ) = 0 then
        (((1 / 2 : ℝ) * ((v.2 : Fin n → ℝ) ⬝ᵥ
          ((harmonicMeanMatrix K)⁻¹ *ᵥ (v.2 : Fin n → ℝ))) : ℝ) : EReal)
      else ⊤ := by
  obtain ⟨hHpos, hHsymm⟩ := harmonicMeanMatrix_posDef_of_continuousOn hKc hKpos
  let H := harmonicMeanMatrix K
  rw [membraneQuadRY_apply]
  split_ifs with hsum
  · have hv1 : (v.1 : Fin n → ℝ) = -(v.2 : Fin n → ℝ) := eq_neg_of_add_eq_zero_left hsum
    have hH_unit : IsUnit H.det := hHpos.det_pos.ne'.isUnit
    have hHmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_unit
    let δ₀ : Fin n → ℝ := H⁻¹ *ᵥ (v.2 : Fin n → ℝ)
    have hHδ₀ : H *ᵥ δ₀ = (v.2 : Fin n → ℝ) := by
      dsimp only [δ₀]; rw [Matrix.mulVec_mulVec, hHmul, Matrix.one_mulVec]
    have hsymm : ∀ u w : Fin n → ℝ, u ⬝ᵥ (H *ᵥ w) = w ⬝ᵥ (H *ᵥ u) := fun u w ↦ by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHsymm.eq, dotProduct_comm]
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le TauCeti.strongDualPairing.flip fun η ↦ ?_
      rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, dual_prod_euclideanSpace_apply,
        hv1, neg_dotProduct, membraneQuadRStarY_apply, membraneQuadEffDual_def, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      let δ : Fin n → ℝ := membranePortRight η - membranePortLeft η
      have hpair : -((v.2 : Fin n → ℝ) ⬝ᵥ membranePortLeft η) +
          (v.2 : Fin n → ℝ) ⬝ᵥ membranePortRight η = (v.2 : Fin n → ℝ) ⬝ᵥ δ := by
        simp only [δ, dotProduct_sub]; ring
      have hnn : 0 ≤ (1 / 2 : ℝ) * ((δ - δ₀) ⬝ᵥ (H *ᵥ (δ - δ₀))) := mul_nonneg (by norm_num)
        (by simpa only [star_trivial] using hHpos.posSemidef.dotProduct_mulVec_nonneg (δ - δ₀))
      have hid : (v.2 : Fin n → ℝ) ⬝ᵥ δ - (1 / 2 : ℝ) * (δ ⬝ᵥ (H *ᵥ δ)) =
          (1 / 2 : ℝ) * ((v.2 : Fin n → ℝ) ⬝ᵥ δ₀) -
            (1 / 2 : ℝ) * ((δ - δ₀) ⬝ᵥ (H *ᵥ (δ - δ₀))) := by
        rw [← hHδ₀]
        simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
          dotProduct_comm (H *ᵥ δ₀), hsymm _ δ₀]
        ring
      dsimp only [H, δ] at hid hnn
      rw [hpair, hid]
      linarith
    · obtain ⟨η, hηL, hηR⟩ := exists_dual_with_ports (0 : Fin n → ℝ) δ₀
      have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing.flip
        (fun η' ↦ (membraneQuadRStarY K y η' : EReal)) η v
      rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, dual_prod_euclideanSpace_apply,
        membraneQuadRStarY_apply, membraneQuadEffDual_def, hηL, hηR, sub_zero,
        show harmonicMeanMatrix K *ᵥ δ₀ = (v.2 : Fin n → ℝ) from hHδ₀,
        dotProduct_zero, zero_add, ← EReal.coe_sub] at hsub
      refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hsub
      rw [show (v.2 : Fin n → ℝ) ⬝ᵥ δ₀ - (1 / 2 : ℝ) * (δ₀ ⬝ᵥ (v.2 : Fin n → ℝ)) =
        (1 / 2 : ℝ) * ((v.2 : Fin n → ℝ) ⬝ᵥ δ₀) by rw [dotProduct_comm]; ring]
  · rw [eq_top_iff]
    refine EReal.ge_of_forall_gt_iff_ge.mp fun r _ ↦ ?_
    let w : Fin n → ℝ := (v.1 : Fin n → ℝ) + (v.2 : Fin n → ℝ)
    have hw_pos : 0 < w ⬝ᵥ w := by
      have hnn : 0 ≤ w ⬝ᵥ w := Fintype.sum_nonneg fun i ↦ mul_self_nonneg (w i)
      exact lt_of_le_of_ne hnn (Ne.symm (mt dotProduct_self_eq_zero.mp hsum))
    let t : ℝ := (|r| + 1) / (w ⬝ᵥ w)
    obtain ⟨η, hηL, hηR⟩ := exists_dual_with_ports (t • w) (t • w)
    have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing.flip
      (fun η' ↦ (membraneQuadRStarY K y η' : EReal)) η v
    rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, dual_prod_euclideanSpace_apply,
      membraneQuadRStarY_apply, membraneQuadEffDual_def, hηL, hηR, sub_self, Matrix.mulVec_zero,
      dotProduct_zero, mul_zero, EReal.coe_zero, sub_zero] at hsub
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hsub
    have hcalc : (v.1 : Fin n → ℝ) ⬝ᵥ (t • w) + (v.2 : Fin n → ℝ) ⬝ᵥ (t • w) = |r| + 1 := by
      rw [← add_dotProduct]
      change w ⬝ᵥ (t • w) = |r| + 1
      rw [dotProduct_smul, smul_eq_mul]
      exact div_mul_cancel₀ _ hw_pos.ne'
    rw [hcalc]
    linarith [le_abs_self r]

/-- Fréchet derivative of `η ↦ membraneQuadRStarY K y η` (`\mfP`, `ltx:2210`).
Note: ordering the port input as `(η(-1), η(1))` yields
`(ℍ_K (η(-1) - η(1)), ℍ_K (η(1) - η(-1)))`, whereas `ltx:2210` writes the swapped input
`(η(1), η(-1))`. -/
theorem hasFDerivAt_membraneQuadRStarY {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (K x).PosDef)
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (η : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    let ℍ := harmonicMeanMatrix K
    let ηm := membranePortLeft η
    let ηp := membranePortRight η
    HasFDerivAt (membraneQuadRStarY K y)
      (NormedSpace.inclusionInDoubleDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        ((WithLp.equiv 2 (Fin n → ℝ)).symm (ℍ *ᵥ (ηm - ηp)),
         (WithLp.equiv 2 (Fin n → ℝ)).symm (ℍ *ᵥ (ηp - ηm)))) η := by
  intro ℍ ηm ηp
  have hHsymm := (harmonicMeanMatrix_posDef_of_continuousOn hKc hKpos).2
  let D : StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] (Fin n → ℝ) :=
    membranePortRight - membranePortLeft
  let B₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ u ⬝ᵥ (ℍ *ᵥ v)
          map_add' := fun v₁ v₂ ↦ by rw [Matrix.mulVec_add, dotProduct_add]
          map_smul' := fun c v ↦ by simp [Matrix.mulVec_smul, dotProduct_smul] }
      map_add' := fun u₁ u₂ ↦ by ext v; simp [add_dotProduct]
      map_smul' := fun c u ↦ by ext v; simp [smul_dotProduct] }
  let B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ (B₀ u).toContinuousLinearMap
        map_add' := fun u₁ u₂ ↦ by ext v; simp [B₀, add_dotProduct]
        map_smul' := fun c u ↦ by ext v; simp [B₀] }
  have hB_bilin := B.hasFDerivAt_of_bilinear (D.hasFDerivAt (x := η)) (D.hasFDerivAt (x := η))
  have hfun : (fun η' ↦ (1 / 2 : ℝ) * B (D η') (D η')) = membraneQuadRStarY K y := by
    ext η'
    simp [B, B₀, D, ℍ, membraneQuadRStarY_apply, membraneQuadEffDual_def]
  have hB_apply (u v : Fin n → ℝ) : B u v = u ⬝ᵥ (ℍ *ᵥ v) := by
    simp [B, B₀]
  have hhalf := hB_bilin.const_mul (1 / 2 : ℝ)
  rw [hfun] at hhalf
  refine hhalf.congr_fderiv ?_
  ext h
  simp only [smul_apply, add_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, hB_apply, D, sub_apply, smul_eq_mul,
    NormedSpace.dual_def, dual_prod_euclideanSpace_apply]
  have hcoe1 : ((WithLp.equiv 2 (Fin n → ℝ)).symm (ℍ *ᵥ (ηm - ηp)) : Fin n → ℝ) =
      ℍ *ᵥ (ηm - ηp) := rfl
  have hcoe2 : ((WithLp.equiv 2 (Fin n → ℝ)).symm (ℍ *ᵥ (ηp - ηm)) : Fin n → ℝ) =
      ℍ *ᵥ (ηp - ηm) := rfl
  rw [hcoe1, hcoe2]
  have hsymm_eq : (membranePortRight η - membranePortLeft η) ⬝ᵥ
        (ℍ *ᵥ (membranePortRight h - membranePortLeft h)) =
      (membranePortRight h - membranePortLeft h) ⬝ᵥ
        (ℍ *ᵥ (membranePortRight η - membranePortLeft η)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHsymm.eq, dotProduct_comm]
  rw [hsymm_eq]
  change (1 / 2 : ℝ) * ((membranePortRight h - membranePortLeft h) ⬝ᵥ
      (ℍ *ᵥ (membranePortRight η - membranePortLeft η)) +
      (membranePortRight h - membranePortLeft h) ⬝ᵥ
      (ℍ *ᵥ (membranePortRight η - membranePortLeft η))) =
    (ℍ *ᵥ (ηm - ηp)) ⬝ᵥ membranePortLeft h + (ℍ *ᵥ (ηp - ηm)) ⬝ᵥ membranePortRight h
  simp only [ηm, ηp, sub_dotProduct, dotProduct_sub, Matrix.mulVec_sub, dotProduct_comm (ℍ *ᵥ _)]
  ring

/-- Case-2 slow-fast BER reduction (`\label{su:Case2Product}`, `ltx:2187–2220`) specialized to the
linear diffusive membrane port potential `membraneQuadRY K`. -/
theorem membraneQuad_case2_reduction {X_s : Type*} [NormedAddCommGroup X_s] [NormedSpace ℝ X_s]
    {R_s : X_s → X_s → EReal} {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (K x).PosDef)
    (hXs : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X_s))
    (hRs : IsDissipPotential R_s)
    (P_s : X_s →L[ℝ] (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (P_s_port : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] X_s)
    (DE_s : X_s → StrongDual ℝ X_s)
    (DE_Y : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      StrongDual ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hcompat : ∀ U : X_s, ContinuousLinearMap.precomp ℝ P_s_port (DE_s U) = DE_Y (P_s U)) :
    let R_eff : X_s → X_s → EReal := fun U ↦
      TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip (fun Ξ ↦
        dissipConj R_s U Ξ +
          (membraneQuadRStarY K (P_s U) (ContinuousLinearMap.precomp ℝ P_s_port Ξ) : EReal))
    let K_eff : X_s → StrongDual ℝ X_s → EReal :=
      fun U Ξ ↦ bFun R_s DE_s U Ξ +
        bFun (membraneQuadRY K) DE_Y (P_s U) (ContinuousLinearMap.precomp ℝ P_s_port Ξ)
    IsDissipPotential R_eff ∧
      (∀ U Ξ, dissipConj R_eff U Ξ =
        dissipConj R_s U Ξ +
          (membraneQuadRStarY K (P_s U) (ContinuousLinearMap.precomp ℝ P_s_port Ξ) : EReal)) ∧
      (∀ U Ξ, dissipConj R_s U (-DE_s U) ≠ ⊤ → K_eff U Ξ = bFun R_eff DE_s U Ξ) := by
  have hRY := isDissipPotential_membraneQuadRY hKc hKpos
  have hconj := dissipConj_membraneQuadRY hKc hKpos
  have hred := case2_hasBERStructure hXs hRs hRY P_s P_s_port DE_s DE_Y hcompat
  simp only [hconj] at hred
  refine ⟨hred.1, hred.2.1, fun U Ξ hfs ↦ hred.2.2.2.1 U Ξ hfs (EReal.coe_ne_top _)⟩

/-- Effective gradient-flow flux derivative for the Case-2 diffusive membrane reduction. -/
theorem membraneQuad_case2_flux_hasFDerivAt
    {X_s : Type*} [NormedAddCommGroup X_s] [NormedSpace ℝ X_s]
    {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (K x).PosDef)
    {R_s_star : StrongDual ℝ X_s → ℝ}
    (P_s_port : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] X_s)
    {DE_s_U : StrongDual ℝ X_s} {v_s : X_s}
    (y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (hs : HasFDerivAt R_s_star (NormedSpace.inclusionInDoubleDual ℝ X_s v_s) (-DE_s_U)) :
    let ℍ := harmonicMeanMatrix K
    let η := -(ContinuousLinearMap.precomp ℝ P_s_port DE_s_U)
    let V : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      ((WithLp.equiv 2 (Fin n → ℝ)).symm (ℍ *ᵥ (membranePortLeft η - membranePortRight η)),
       (WithLp.equiv 2 (Fin n → ℝ)).symm (ℍ *ᵥ (membranePortRight η - membranePortLeft η)))
    HasFDerivAt (fun Ξ : StrongDual ℝ X_s ↦
        R_s_star Ξ + membraneQuadRStarY K y (ContinuousLinearMap.precomp ℝ P_s_port Ξ))
      (NormedSpace.inclusionInDoubleDual ℝ X_s (v_s + P_s_port V)) (-DE_s_U) :=
  case2_effGradFlow_flux_hasFDerivAt P_s_port hs
    (hasFDerivAt_membraneQuadRStarY hKc hKpos y (-(ContinuousLinearMap.precomp ℝ P_s_port DE_s_U)))

end DiffMembranePDE

/-! ### Part 2: Otto-Structure Membrane Reduction (`§5.2`, `su:DiffMembrOtt`) -/

section OttoMembrane

/-- Dual port dissipation potential for the Otto-structure membrane on
`Y = EuclideanSpace ℝ (Fin 2)` (`ltx:2389–2403`), clamping `w 0, w 1` at `0`. -/
def ottoMembraneRStarYDual (K A : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin 2))
    (η : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ottoMembraneRStarY K A (max 0 (w 0)) (max 0 (w 1))
    (η (EuclideanSpace.single 0 1)) (η (EuclideanSpace.single 1 1))

theorem ottoMembraneRStarYDual_def (K A : ℝ → ℝ) :
    ottoMembraneRStarYDual K A = fun w η ↦ ottoMembraneRStarY K A (max 0 (w 0)) (max 0 (w 1))
      (η (EuclideanSpace.single 0 1)) (η (EuclideanSpace.single 1 1)) := by rfl

@[simp, grind =]
theorem ottoMembraneRStarYDual_apply (K A : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin 2))
    (η : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :
    ottoMembraneRStarYDual K A w η = ottoMembraneRStarY K A (max 0 (w 0)) (max 0 (w 1))
      (η (EuclideanSpace.single 0 1)) (η (EuclideanSpace.single 1 1)) := by rfl

/-- Primal port dissipation potential `R_Y` for the Otto-structure membrane. -/
def ottoMembraneRY (K A : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EReal :=
  dualToPrimalDissip (ottoMembraneRStarYDual K A)

theorem ottoMembraneRY_def (K A : ℝ → ℝ) :
    ottoMembraneRY K A = dualToPrimalDissip (ottoMembraneRStarYDual K A) := by rfl

@[simp, grind =]
theorem ottoMembraneRY_apply (K A : ℝ → ℝ) (w v : EuclideanSpace ℝ (Fin 2)) :
    ottoMembraneRY K A w v = TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
      (fun η ↦ (ottoMembraneRStarYDual K A w η : EReal)) v := by rfl

/-- Port energy differential `DE_Y(w) = (log(A(-1) w₀), log(A(1) w₁))` on
`EuclideanSpace ℝ (Fin 2)`. -/
def ottoMembraneDE_Y (A : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
    !₂[Real.log (A (-1) * w 0), Real.log (A 1 * w 1)]

theorem ottoMembraneDE_Y_def (A : ℝ → ℝ) :
    ottoMembraneDE_Y A = fun w ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      !₂[Real.log (A (-1) * w 0), Real.log (A 1 * w 1)] := by rfl

@[simp, grind =]
theorem ottoMembraneDE_Y_apply (A : ℝ → ℝ) (w v : EuclideanSpace ℝ (Fin 2)) :
    ottoMembraneDE_Y A w v =
      inner ℝ !₂[Real.log (A (-1) * w 0), Real.log (A 1 * w 1)] v := by rfl

private lemma ottoMembraneRStarYDual_nonneg {K A : ℝ → ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < K x) (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x)
    (w : EuclideanSpace ℝ (Fin 2)) (η : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ ottoMembraneRStarYDual K A w η := by
  rw [ottoMembraneRStarYDual_apply, ottoMembraneRStarY_def]
  exact mul_nonneg
    (mul_nonneg (ottoMembraneKeff_pos hKc hAc hKpos hApos).le (Real.sqrt_nonneg _))
    (coshDissip_nonneg _)

private lemma ottoMembraneRStarYDual_zero (K A : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ottoMembraneRStarYDual K A w 0 = 0 := by
  simp [ottoMembraneRStarYDual_apply, ottoMembraneRStarY_def]

private lemma ottoMembraneRStarYDual_continuous (K A : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    Continuous (ottoMembraneRStarYDual K A w) := by
  have heq : ottoMembraneRStarYDual K A w = fun η ↦
      ottoMembraneKeff K A * Real.sqrt (A (-1) * max 0 (w 0) * (A 1 * max 0 (w 1))) *
        coshDissip (η (EuclideanSpace.single 1 1) - η (EuclideanSpace.single 0 1)) := by
    ext η; simp [ottoMembraneRStarYDual_apply, ottoMembraneRStarY_def]
  rw [heq]
  have h1 : Continuous (fun η : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      η (EuclideanSpace.single 1 1)) := continuous_eval_const _
  have h0 : Continuous (fun η : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      η (EuclideanSpace.single 0 1)) := continuous_eval_const _
  fun_prop

private lemma ottoMembraneRStarYDual_convexOn {K A : ℝ → ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < K x) (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x)
    (w : EuclideanSpace ℝ (Fin 2)) : ConvexOn ℝ Set.univ (ottoMembraneRStarYDual K A w) := by
  let c := ottoMembraneKeff K A * Real.sqrt (A (-1) * max 0 (w 0) * (A 1 * max 0 (w 1)))
  have hc : 0 ≤ c :=
    mul_nonneg (ottoMembraneKeff_pos hKc hAc hKpos hApos).le (Real.sqrt_nonneg _)
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ :=
    { toFun := fun η ↦ η (EuclideanSpace.single 1 1) - η (EuclideanSpace.single 0 1)
      map_add' := fun η₁ η₂ ↦ by simp; ring
      map_smul' := fun r η ↦ by simp; ring }
  have hcomp : ConvexOn ℝ Set.univ (fun η ↦ coshDissip (L η)) :=
    convexOn_comp_linearMap convexOn_coshDissip L
  have heq : ottoMembraneRStarYDual K A w = fun η ↦ c * coshDissip (L η) := by
    ext η; simp [ottoMembraneRStarYDual_apply, ottoMembraneRStarY_def, c, L]
  rw [heq]
  exact hcomp.smul hc

/-- `ottoMembraneRY K A` is a primal dissipation potential. -/
theorem isDissipPotential_ottoMembraneRY {K A : ℝ → ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < K x) (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x) :
    IsDissipPotential (ottoMembraneRY K A) :=
  isDissipPotential_of_dual (ottoMembraneRStarYDual_nonneg hKc hAc hKpos hApos)
    (ottoMembraneRStarYDual_zero K A)

/-- Exact conjugate recovery
`dissipConj (ottoMembraneRY K A) w η = ottoMembraneRStarYDual K A w η`. -/
theorem dissipConj_ottoMembraneRY {K A : ℝ → ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < K x) (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x)
    (w : EuclideanSpace ℝ (Fin 2)) (η : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :
    dissipConj (ottoMembraneRY K A) w η = (ottoMembraneRStarYDual K A w η : EReal) :=
  dissipConj_of_dual TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    (fun z ↦ (ottoMembraneRStarYDual_continuous K A z).lowerSemicontinuous)
    (ottoMembraneRStarYDual_convexOn hKc hAc hKpos hApos) w η

/-- The Otto-structure membrane potential induces a BER structure
`(ottoMembraneDE_Y A, ottoMembraneRY K A)`. -/
theorem ottoMembrane_hasBERStructure {K A : ℝ → ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < K x) (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x) :
    HasBERStructure (bFun (ottoMembraneRY K A) (ottoMembraneDE_Y A))
      (ottoMembraneDE_Y A) (ottoMembraneRY K A) :=
  hasBERStructure_of_dual (ottoMembraneDE_Y A)
    (ottoMembraneRStarYDual_nonneg hKc hAc hKpos hApos) (ottoMembraneRStarYDual_zero K A)

/-- For strictly positive port densities `w 0 > 0, w 1 > 0`, the reduced Otto BER B-function
equals `ottoMembraneVal` and both `EReal` minimax values over `ottoFastB` from
`membrane_formula_saddle_and_minimax` (`ltx:2389–2396`). -/
theorem ottoMembrane_bFun_eq_saddle_minimax {K A : ℝ → ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < K x) (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x)
    {w : EuclideanSpace ℝ (Fin 2)} (hw0 : 0 < w 0) (hw1 : 0 < w 1)
    (η : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :
    let ζm := η (EuclideanSpace.single 0 1)
    let ζp := η (EuclideanSpace.single 1 1)
    let AdmDensity : Set ((ℝ → ℝ) × (ℝ → ℝ)) := {p | IsAdmOttoDensity A (w 0) (w 1) p}
    let AdmForce : Set ((ℝ → ℝ) × (ℝ → ℝ)) := {q | IsAdmOttoForce ζm ζp q}
    bFun (ottoMembraneRY K A) (ottoMembraneDE_Y A) w η =
        (ottoMembraneVal K A (w 0) (w 1) ζm ζp : EReal) ∧
      bFun (ottoMembraneRY K A) (ottoMembraneDE_Y A) w η =
        (⨆ p ∈ AdmDensity, ⨅ q ∈ AdmForce, (ottoFastB K A p.1 p.2 q.2 : EReal)) ∧
      bFun (ottoMembraneRY K A) (ottoMembraneDE_Y A) w η =
        (⨅ q ∈ AdmForce, ⨆ p ∈ AdmDensity, (ottoFastB K A p.1 p.2 q.2 : EReal)) := by
  intro ζm ζp AdmDensity AdmForce
  have hDE0 : (-ottoMembraneDE_Y A w) (EuclideanSpace.single 0 1) = -Real.log (A (-1) * w 0) := by
    simp [ottoMembraneDE_Y_apply, EuclideanSpace.inner_single_right]
  have hDE1 : (-ottoMembraneDE_Y A w) (EuclideanSpace.single 1 1) = -Real.log (A 1 * w 1) := by
    simp [ottoMembraneDE_Y_apply, EuclideanSpace.inner_single_right]
  have hb : bFun (ottoMembraneRY K A) (ottoMembraneDE_Y A) w η =
      (ottoMembraneVal K A (w 0) (w 1) ζm ζp : EReal) := by
    rw [ottoMembraneRY_def,
      bFun_of_dual TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
        (fun z ↦ (ottoMembraneRStarYDual_continuous K A z).lowerSemicontinuous)
        (ottoMembraneRStarYDual_convexOn hKc hAc hKpos hApos) (ottoMembraneDE_Y A) w η,
      ottoMembraneRStarYDual_apply, ottoMembraneRStarYDual_apply, max_eq_right hw0.le,
      max_eq_right hw1.le, hDE0, hDE1, ottoMembraneVal_eq_ber hApos hw0 hw1 ζm ζp]
    simp only [ottoMembraneRStarY_def,
      show -Real.log (A 1 * w 1) - -Real.log (A (-1) * w 0) =
        -(Real.log (A 1 * w 1) - Real.log (A (-1) * w 0)) by ring,
      coshDissip_neg]
    rfl
  obtain ⟨_, _, _, _, hsup, hinf, _⟩ :=
    membrane_formula_saddle_and_minimax hKc hAc hKpos hApos hw0 hw1 ζm ζp
  exact ⟨hb, hb.trans hsup.symm, hb.trans hinf.symm⟩

/-- Case-2 slow-fast BER reduction (`ltx:2398–2403`) producing the effective Otto gradient system
`(R_eff, DE_s)`. -/
theorem ottoMembrane_case2_reduction {X_s : Type*} [NormedAddCommGroup X_s] [NormedSpace ℝ X_s]
    {R_s : X_s → X_s → EReal} {K A : ℝ → ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < K x) (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x)
    (hXs : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X_s))
    (hRs : IsDissipPotential R_s)
    (P_s : X_s →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (P_s_port : EuclideanSpace ℝ (Fin 2) →L[ℝ] X_s)
    (DE_s : X_s → StrongDual ℝ X_s)
    (hcompat : ∀ U : X_s,
      ContinuousLinearMap.precomp ℝ P_s_port (DE_s U) = ottoMembraneDE_Y A (P_s U)) :
    let R_eff : X_s → X_s → EReal := fun U ↦
      TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip (fun Ξ ↦
        dissipConj R_s U Ξ +
          (ottoMembraneRStarYDual K A (P_s U)
            (ContinuousLinearMap.precomp ℝ P_s_port Ξ) : EReal))
    let K_eff : X_s → StrongDual ℝ X_s → EReal :=
      fun U Ξ ↦ bFun R_s DE_s U Ξ +
        bFun (ottoMembraneRY K A) (ottoMembraneDE_Y A) (P_s U)
          (ContinuousLinearMap.precomp ℝ P_s_port Ξ)
    IsDissipPotential R_eff ∧
      (∀ U Ξ, dissipConj R_eff U Ξ =
        dissipConj R_s U Ξ +
          (ottoMembraneRStarYDual K A (P_s U)
            (ContinuousLinearMap.precomp ℝ P_s_port Ξ) : EReal)) ∧
      (∀ U Ξ, dissipConj R_s U (-DE_s U) ≠ ⊤ → K_eff U Ξ = bFun R_eff DE_s U Ξ) := by
  have hRY := isDissipPotential_ottoMembraneRY hKc hAc hKpos hApos
  have hconj := dissipConj_ottoMembraneRY hKc hAc hKpos hApos
  have hred := case2_hasBERStructure hXs hRs hRY P_s P_s_port DE_s (ottoMembraneDE_Y A) hcompat
  simp only [hconj] at hred
  refine ⟨hred.1, hred.2.1, fun U Ξ hfs ↦ hred.2.2.2.1 U Ξ hfs (EReal.coe_ne_top _)⟩

end OttoMembrane

/-! ### Part 3: Reaction-Diffusion Membrane Reduction (`§5.3`, `th:MembRDS`) -/

section RDSMembrane

/-- Dual port dissipation potential for the reaction-diffusion membrane on
`Y = EuclideanSpace ℝ (Fin 2)` (`ltx:2515–2528`), clamping `w 0, w 1` at `0`. -/
def rdsReducedRStarDual (mEff mMinus mPlus aMinus aPlus : ℝ) (w : EuclideanSpace ℝ (Fin 2))
    (η : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  rdsReducedRStar mEff mMinus mPlus aMinus aPlus (max 0 (w 0)) (max 0 (w 1))
    (η (EuclideanSpace.single 0 1)) (η (EuclideanSpace.single 1 1))

theorem rdsReducedRStarDual_def (mEff mMinus mPlus aMinus aPlus : ℝ) :
    rdsReducedRStarDual mEff mMinus mPlus aMinus aPlus = fun w η ↦
      rdsReducedRStar mEff mMinus mPlus aMinus aPlus (max 0 (w 0)) (max 0 (w 1))
        (η (EuclideanSpace.single 0 1)) (η (EuclideanSpace.single 1 1)) := by rfl

@[simp, grind =]
theorem rdsReducedRStarDual_apply (mEff mMinus mPlus aMinus aPlus : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) (η : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :
    rdsReducedRStarDual mEff mMinus mPlus aMinus aPlus w η =
      rdsReducedRStar mEff mMinus mPlus aMinus aPlus (max 0 (w 0)) (max 0 (w 1))
        (η (EuclideanSpace.single 0 1)) (η (EuclideanSpace.single 1 1)) := by rfl

/-- Primal port dissipation potential `R_Y` for the reaction-diffusion membrane. -/
def rdsReducedRY (mEff mMinus mPlus aMinus aPlus : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EReal :=
  dualToPrimalDissip (rdsReducedRStarDual mEff mMinus mPlus aMinus aPlus)

theorem rdsReducedRY_def (mEff mMinus mPlus aMinus aPlus : ℝ) :
    rdsReducedRY mEff mMinus mPlus aMinus aPlus =
      dualToPrimalDissip (rdsReducedRStarDual mEff mMinus mPlus aMinus aPlus) := by rfl

@[simp, grind =]
theorem rdsReducedRY_apply (mEff mMinus mPlus aMinus aPlus : ℝ)
    (w v : EuclideanSpace ℝ (Fin 2)) :
    rdsReducedRY mEff mMinus mPlus aMinus aPlus w v =
      TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip
        (fun η ↦ (rdsReducedRStarDual mEff mMinus mPlus aMinus aPlus w η : EReal)) v := by rfl

/-- Port energy differential `DE_Y(w) = (log(a₋ w₀), log(a₊ w₁))` on
`EuclideanSpace ℝ (Fin 2)`. -/
def rdsReducedDE_Y (aMinus aPlus : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
    !₂[Real.log (aMinus * w 0), Real.log (aPlus * w 1)]

theorem rdsReducedDE_Y_def (aMinus aPlus : ℝ) :
    rdsReducedDE_Y aMinus aPlus = fun w ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      !₂[Real.log (aMinus * w 0), Real.log (aPlus * w 1)] := by rfl

@[simp, grind =]
theorem rdsReducedDE_Y_apply (aMinus aPlus : ℝ) (w v : EuclideanSpace ℝ (Fin 2)) :
    rdsReducedDE_Y aMinus aPlus w v =
      inner ℝ !₂[Real.log (aMinus * w 0), Real.log (aPlus * w 1)] v := by rfl

theorem rdsReducedDE_Y_eq_ottoMembraneDE_Y (A : ℝ → ℝ) :
    rdsReducedDE_Y (A (-1)) (A 1) = ottoMembraneDE_Y A := by rfl

private lemma rdsReducedRStarDual_nonneg {mEff mMinus mPlus : ℝ}
    (hmEff : 0 ≤ mEff) (hmMinus : 0 ≤ mMinus) (hmPlus : 0 ≤ mPlus)
    (aMinus aPlus : ℝ) (w : EuclideanSpace ℝ (Fin 2))
    (η : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ rdsReducedRStarDual mEff mMinus mPlus aMinus aPlus w η := by
  rw [rdsReducedRStarDual_apply, rdsReducedRStar_apply]
  exact add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg hmEff (Real.sqrt_nonneg _)) (coshDissip_nonneg _))
      (mul_nonneg (mul_nonneg hmMinus (Real.sqrt_nonneg _)) (coshDissip_nonneg _)))
    (mul_nonneg (mul_nonneg hmPlus (Real.sqrt_nonneg _)) (coshDissip_nonneg _))

private lemma rdsReducedRStarDual_zero (mEff mMinus mPlus aMinus aPlus : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    rdsReducedRStarDual mEff mMinus mPlus aMinus aPlus w 0 = 0 := by
  simp [rdsReducedRStarDual_apply, rdsReducedRStar_apply]

private lemma rdsReducedRStarDual_continuous (mEff mMinus mPlus aMinus aPlus : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    Continuous (rdsReducedRStarDual mEff mMinus mPlus aMinus aPlus w) := by
  have heq : rdsReducedRStarDual mEff mMinus mPlus aMinus aPlus w = fun η ↦
      mEff * Real.sqrt (aMinus * max 0 (w 0) * (aPlus * max 0 (w 1))) *
          coshDissip (η (EuclideanSpace.single 1 1) - η (EuclideanSpace.single 0 1)) +
        mMinus * Real.sqrt (aMinus * max 0 (w 0)) *
          coshDissip (η (EuclideanSpace.single 0 1)) +
        mPlus * Real.sqrt (aPlus * max 0 (w 1)) *
          coshDissip (η (EuclideanSpace.single 1 1)) := by
    ext η; simp [rdsReducedRStarDual_apply, rdsReducedRStar_apply]
  rw [heq]
  have h0 : Continuous (fun η : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      η (EuclideanSpace.single 0 1)) := continuous_eval_const _
  have h1 : Continuous (fun η : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      η (EuclideanSpace.single 1 1)) := continuous_eval_const _
  fun_prop

private lemma rdsReducedRStarDual_convexOn {mEff mMinus mPlus : ℝ}
    (hmEff : 0 ≤ mEff) (hmMinus : 0 ≤ mMinus) (hmPlus : 0 ≤ mPlus)
    (aMinus aPlus : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (rdsReducedRStarDual mEff mMinus mPlus aMinus aPlus w) := by
  let cE := mEff * Real.sqrt (aMinus * max 0 (w 0) * (aPlus * max 0 (w 1)))
  let cM := mMinus * Real.sqrt (aMinus * max 0 (w 0))
  let cP := mPlus * Real.sqrt (aPlus * max 0 (w 1))
  let L0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ :=
    { toFun := fun η ↦ η (EuclideanSpace.single 0 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ :=
    { toFun := fun η ↦ η (EuclideanSpace.single 1 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hE : ConvexOn ℝ Set.univ (fun η ↦ cE * coshDissip ((L1 - L0) η)) :=
    (convexOn_comp_linearMap convexOn_coshDissip (L1 - L0)).smul
      (mul_nonneg hmEff (Real.sqrt_nonneg _))
  have hM : ConvexOn ℝ Set.univ (fun η ↦ cM * coshDissip (L0 η)) :=
    (convexOn_comp_linearMap convexOn_coshDissip L0).smul
      (mul_nonneg hmMinus (Real.sqrt_nonneg _))
  have hP : ConvexOn ℝ Set.univ (fun η ↦ cP * coshDissip (L1 η)) :=
    (convexOn_comp_linearMap convexOn_coshDissip L1).smul
      (mul_nonneg hmPlus (Real.sqrt_nonneg _))
  have heq : rdsReducedRStarDual mEff mMinus mPlus aMinus aPlus w =
      fun η ↦ (cE * coshDissip ((L1 - L0) η) + cM * coshDissip (L0 η)) +
        cP * coshDissip (L1 η) := by
    ext η; simp [rdsReducedRStarDual_apply, rdsReducedRStar_apply, cE, cM, cP, L0, L1]
  rw [heq]
  exact (hE.add hM).add hP

/-- `rdsReducedRY` is a primal dissipation potential whenever `mEff, mMinus, mPlus ≥ 0`. -/
theorem isDissipPotential_rdsReducedRY {mEff mMinus mPlus : ℝ}
    (hmEff : 0 ≤ mEff) (hmMinus : 0 ≤ mMinus) (hmPlus : 0 ≤ mPlus)
    (aMinus aPlus : ℝ) :
    IsDissipPotential (rdsReducedRY mEff mMinus mPlus aMinus aPlus) :=
  isDissipPotential_of_dual (rdsReducedRStarDual_nonneg hmEff hmMinus hmPlus aMinus aPlus)
    (rdsReducedRStarDual_zero mEff mMinus mPlus aMinus aPlus)

/-- Exact conjugate recovery `dissipConj (rdsReducedRY ...) w η = rdsReducedRStarDual ... w η`. -/
theorem dissipConj_rdsReducedRY {mEff mMinus mPlus : ℝ}
    (hmEff : 0 ≤ mEff) (hmMinus : 0 ≤ mMinus) (hmPlus : 0 ≤ mPlus)
    (aMinus aPlus : ℝ) (w : EuclideanSpace ℝ (Fin 2))
    (η : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :
    dissipConj (rdsReducedRY mEff mMinus mPlus aMinus aPlus) w η =
      (rdsReducedRStarDual mEff mMinus mPlus aMinus aPlus w η : EReal) :=
  dissipConj_of_dual TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    (fun z ↦ (rdsReducedRStarDual_continuous mEff mMinus mPlus aMinus aPlus z).lowerSemicontinuous)
    (rdsReducedRStarDual_convexOn hmEff hmMinus hmPlus aMinus aPlus) w η

/-- Symmetry of `coshDissip` ensures `R_Y^*(w, -DE_Y w) = R_Y^*(w, DE_Y w)`. -/
theorem rdsReducedRStarDual_neg_DE_eq (mEff mMinus mPlus aMinus aPlus : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    rdsReducedRStarDual mEff mMinus mPlus aMinus aPlus w (-rdsReducedDE_Y aMinus aPlus w) =
      rdsReducedRStarDual mEff mMinus mPlus aMinus aPlus w (rdsReducedDE_Y aMinus aPlus w) := by
  have h0 : rdsReducedDE_Y aMinus aPlus w (EuclideanSpace.single 0 1) =
      Real.log (aMinus * w 0) := by
    simp [rdsReducedDE_Y_apply, EuclideanSpace.inner_single_right]
  have h1 : rdsReducedDE_Y aMinus aPlus w (EuclideanSpace.single 1 1) =
      Real.log (aPlus * w 1) := by
    simp [rdsReducedDE_Y_apply, EuclideanSpace.inner_single_right]
  simp only [rdsReducedRStarDual_apply, rdsReducedRStar_apply, neg_apply, h0, h1,
    coshDissip_neg, show -Real.log (aPlus * w 1) - -Real.log (aMinus * w 0) =
      -(Real.log (aPlus * w 1) - Real.log (aMinus * w 0)) by ring]

/-- The reaction-diffusion reduced potential induces a BER structure `(DE_Y, rdsReducedRY)`. -/
theorem rdsReduced_hasBERStructure {mEff mMinus mPlus : ℝ}
    (hmEff : 0 ≤ mEff) (hmMinus : 0 ≤ mMinus) (hmPlus : 0 ≤ mPlus)
    (aMinus aPlus : ℝ) :
    HasBERStructure
      (bFun (rdsReducedRY mEff mMinus mPlus aMinus aPlus) (rdsReducedDE_Y aMinus aPlus))
      (rdsReducedDE_Y aMinus aPlus) (rdsReducedRY mEff mMinus mPlus aMinus aPlus) :=
  hasBERStructure_of_dual (rdsReducedDE_Y aMinus aPlus)
    (rdsReducedRStarDual_nonneg hmEff hmMinus hmPlus aMinus aPlus)
    (rdsReducedRStarDual_zero mEff mMinus mPlus aMinus aPlus)

/-- Using the Sturm–Liouville basis `(H_-, H_+)` and coefficients `(mEff, mMinus, mPlus)`
extracted from `membrane_rds_saddle_and_minimax`, for all positive `w` and all `η`, the reduced
BER B-function equals `rdsReducedVal` and both `EReal` minimax expressions over `rdsFastB`
(`ltx:2515–2528`). -/
theorem rdsReduced_bFun_eq_saddle_minimax {K A B : ℝ → ℝ}
    (hK : ContinuousOn K (Icc (-1 : ℝ) 1)) (hA : ContinuousOn A (Icc (-1 : ℝ) 1))
    (hB : ContinuousOn B (Icc (-1 : ℝ) 1))
    (hK_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < K x) (hA_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < A x)
    (hB_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ B x) :
    ∃ mEff mMinus mPlus : ℝ, 0 < mEff ∧ 0 ≤ mMinus ∧ 0 ≤ mPlus ∧
      ∀ (w : EuclideanSpace ℝ (Fin 2)) (η : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
        0 < w 0 → 0 < w 1 →
        let ζm := η (EuclideanSpace.single 0 1)
        let ζp := η (EuclideanSpace.single 1 1)
        let AdmDensity : Set ((ℝ → ℝ) × (ℝ → ℝ)) := {p | IsAdmRDSDensity A (w 0) (w 1) p}
        let AdmForce : Set ((ℝ → ℝ) × (ℝ → ℝ)) := {q | IsAdmRDSForce ζm ζp q}
        bFun (rdsReducedRY mEff mMinus mPlus (A (-1)) (A 1)) (ottoMembraneDE_Y A) w η =
            (rdsReducedVal mEff mMinus mPlus (A (-1)) (A 1) (w 0) (w 1) ζm ζp : EReal) ∧
          bFun (rdsReducedRY mEff mMinus mPlus (A (-1)) (A 1)) (ottoMembraneDE_Y A) w η =
            (⨆ p ∈ AdmDensity, ⨅ q ∈ AdmForce, (rdsFastB K A B p.1 p.2 q.1 q.2 : EReal)) ∧
          bFun (rdsReducedRY mEff mMinus mPlus (A (-1)) (A 1)) (ottoMembraneDE_Y A) w η =
            (⨅ q ∈ AdmForce, ⨆ p ∈ AdmDensity, (rdsFastB K A B p.1 p.2 q.1 q.2 : EReal)) := by
  obtain ⟨HMinus, H1Minus, HPlus, H1Plus, _, _, _, _, hHm, hHp, hHm_l, hHm_r, hHp_l, hHp_r,
    hH_bnds, hmEff_pos, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    membrane_rds_saddle_and_minimax (zetaMinus := 0) (zetaPlus := 0)
      hK hA hB hK_pos hA_pos hB_nn one_pos one_pos
  let β : ℝ → ℝ := fun x ↦ B x / Real.sqrt (A x)
  let mEff : ℝ := H1Plus (-1)
  let mMinus : ℝ := ∫ x in (-1 : ℝ)..1, β x * HMinus x
  let mPlus : ℝ := ∫ x in (-1 : ℝ)..1, β x * HPlus x
  have hmMinus_nn : 0 ≤ mMinus := intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦
    mul_nonneg (div_nonneg (hB_nn x hx) (Real.sqrt_nonneg _)) (hH_bnds x hx).1
  have hmPlus_nn : 0 ≤ mPlus := intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦
    mul_nonneg (div_nonneg (hB_nn x hx) (Real.sqrt_nonneg _)) (hH_bnds x hx).2.1
  refine ⟨mEff, mMinus, mPlus, hmEff_pos, hmMinus_nn, hmPlus_nn, fun w η hw0 hw1 ↦ ?_⟩
  intro ζm ζp AdmDensity AdmForce
  have hneg_eq := rdsReducedRStarDual_neg_DE_eq mEff mMinus mPlus (A (-1)) (A 1) w
  have hb : bFun (rdsReducedRY mEff mMinus mPlus (A (-1)) (A 1)) (ottoMembraneDE_Y A) w η =
      (rdsReducedVal mEff mMinus mPlus (A (-1)) (A 1) (w 0) (w 1) ζm ζp : EReal) := by
    rw [rdsReducedRY_def, ← rdsReducedDE_Y_eq_ottoMembraneDE_Y A,
      bFun_of_dual TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
        (fun z ↦
          (rdsReducedRStarDual_continuous mEff mMinus mPlus (A (-1)) (A 1) z).lowerSemicontinuous)
        (rdsReducedRStarDual_convexOn hmEff_pos.le hmMinus_nn hmPlus_nn (A (-1)) (A 1))
        (rdsReducedDE_Y (A (-1)) (A 1)) w η,
      hneg_eq, rdsReducedRStarDual_apply, rdsReducedRStarDual_apply,
      max_eq_right hw0.le, max_eq_right hw1.le, rdsReducedVal_apply]
    have h0 : rdsReducedDE_Y (A (-1)) (A 1) w (EuclideanSpace.single 0 1) =
        Real.log (A (-1) * w 0) := by
      simp [rdsReducedDE_Y_apply, EuclideanSpace.inner_single_right]
    have h1 : rdsReducedDE_Y (A (-1)) (A 1) w (EuclideanSpace.single 1 1) =
        Real.log (A 1 * w 1) := by
      simp [rdsReducedDE_Y_apply, EuclideanSpace.inner_single_right]
    rw [h0, h1]
  obtain ⟨hw_adm, hζ_adm, heval⟩ := rdsFastB_saddle_eval (zetaMinus := ζm) (zetaPlus := ζp)
    hK hA hB hK_pos hA_pos hB_nn hw0 hw1 hHm hHp hHm_l hHm_r hHp_l hHp_r
  let pStar := (rdsSaddleW A HMinus HPlus (w 0) (w 1) ζm ζp,
    rdsSaddleVDeriv K A HMinus H1Minus HPlus H1Plus (w 0) (w 1) ζm ζp)
  let qStar := (rdsSaddleZeta A HMinus HPlus (w 0) (w 1) ζm ζp,
    rdsSaddleZetaDeriv K A HMinus H1Minus HPlus H1Plus (w 0) (w 1) ζm ζp)
  have hsaddle : IsSaddlePointOn AdmForce AdmDensity
      (fun q p ↦ rdsFastB K A B p.1 p.2 q.1 q.2) qStar pStar := fun q hq p hp ↦
    (rdsFastB_le_saddle hK hA hB hK_pos hA_pos hB_nn hw0 hw1 hHm hHp hHm_l hHm_r hHp_l hHp_r
      hp).trans (saddle_le_rdsFastB hK hA hB hK_pos hA_pos hB_nn hw0 hw1 hHm hHp hHm_l hHm_r
      hHp_l hHp_r hq)
  obtain ⟨hsup_er, hinf_er⟩ :=
    Optimization.iSup₂_iInf₂_eq_iInf₂_iSup₂_of_isSaddlePointOn hζ_adm hw_adm hsaddle
  rw [heval] at hsup_er hinf_er
  exact ⟨hb, hb.trans hsup_er.symm, hb.trans hinf_er⟩

/-- Case-2 slow-fast BER reduction (`ltx:2501–2504`) producing the effective reaction-diffusion
gradient system `(R_eff, DE_s)`. -/
theorem rdsReduced_case2_reduction {X_s : Type*} [NormedAddCommGroup X_s] [NormedSpace ℝ X_s]
    {R_s : X_s → X_s → EReal} {mEff mMinus mPlus aMinus aPlus : ℝ}
    (hmEff : 0 ≤ mEff) (hmMinus : 0 ≤ mMinus) (hmPlus : 0 ≤ mPlus)
    (hXs : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X_s))
    (hRs : IsDissipPotential R_s)
    (P_s : X_s →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (P_s_port : EuclideanSpace ℝ (Fin 2) →L[ℝ] X_s)
    (DE_s : X_s → StrongDual ℝ X_s)
    (hcompat : ∀ U : X_s,
      ContinuousLinearMap.precomp ℝ P_s_port (DE_s U) = rdsReducedDE_Y aMinus aPlus (P_s U)) :
    let R_eff : X_s → X_s → EReal := fun U ↦
      TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip (fun Ξ ↦
        dissipConj R_s U Ξ +
          (rdsReducedRStarDual mEff mMinus mPlus aMinus aPlus (P_s U)
            (ContinuousLinearMap.precomp ℝ P_s_port Ξ) : EReal))
    let K_eff : X_s → StrongDual ℝ X_s → EReal :=
      fun U Ξ ↦ bFun R_s DE_s U Ξ +
        bFun (rdsReducedRY mEff mMinus mPlus aMinus aPlus) (rdsReducedDE_Y aMinus aPlus) (P_s U)
          (ContinuousLinearMap.precomp ℝ P_s_port Ξ)
    IsDissipPotential R_eff ∧
      (∀ U Ξ, dissipConj R_eff U Ξ =
        dissipConj R_s U Ξ +
          (rdsReducedRStarDual mEff mMinus mPlus aMinus aPlus (P_s U)
            (ContinuousLinearMap.precomp ℝ P_s_port Ξ) : EReal)) ∧
      (∀ U Ξ, dissipConj R_s U (-DE_s U) ≠ ⊤ → K_eff U Ξ = bFun R_eff DE_s U Ξ) := by
  have hRY := isDissipPotential_rdsReducedRY hmEff hmMinus hmPlus aMinus aPlus
  have hconj := dissipConj_rdsReducedRY hmEff hmMinus hmPlus aMinus aPlus
  have hred :=
    case2_hasBERStructure hXs hRs hRY P_s P_s_port DE_s (rdsReducedDE_Y aMinus aPlus) hcompat
  simp only [hconj] at hred
  refine ⟨hred.1, hred.2.1, fun U Ξ hfs ↦ hred.2.2.2.1 U Ξ hfs (EReal.coe_ne_top _)⟩

end RDSMembrane

end Papers.arxiv_2303_07175

end

end
