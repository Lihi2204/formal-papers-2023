module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Bahrouni, Hlel Missaoui, Hichem
   Ounaies, "On the fractional Musielak-Sobolev spaces in R d : Embedding results &
   applications", arXiv:2302.09073, https://arxiv.org/abs/2302.09073, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128284. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09073.ContinuousEmbedding

import PaperLib.Analysis.Sobolev.WkpReflexive
import PaperLib.Topology.Metrizable.HilbertCube
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.MetricSpace.Antilipschitz
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Weighted Fractional Musielak--Sobolev Banach Space $\mathbb{E}$ and Section 4 Lemmas

Potential hypotheses `(V_1)-(V_2)`, the weighted fractional Musielak--Sobolev Banach space
`WeightedFractionalMusielakSobolev` ($\mathbb{E}$), reflexivity and separability via closed graph
embedding, continuous linear injection `toFractionalMusielakSobolevCLM` with finite-modular
range characterization, and Section 4 auxiliary scaling and indicator norm lemmas
(`Lemma \ref{lem33}`, `Lemma \ref{Aux1}`, `Lemma \ref{lem4}`) of Bahrouni--Missaoui--Ounaies
(`arXiv:2302.09073v1`).

## Main declarations

* `AssumesV1`, `AssumesV2`, `AssumesV12`, `weightedDiagDensity`, `weightedDiagNFunction`
* `WeightedFractionalMusielakSobolev`, `toFractionalMusielakSobolevCLM`,
  `mem_range_toFractionalMusielakSobolevCLM_iff`
* `lem33`, `lemAux1_repaired`, `lem4`

## Source correspondence

Formalizes `main.tex:332-338`, `806-896`.

## Formalization Notes

* `Lemma \ref{Aux1}(2)` reverses the complementary Simonenko exponents `(\widetilde{\ell}^+,
  \widetilde{\ell}^-)` (repaired in `lemAux1_repaired`; counterexample in `Counterexamples.lean`).
-/

namespace Papers.arxiv_2302_09073

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

noncomputable section
public section

/-! ### 1. Potential hypotheses `(V_1)-(V_2)` and weighted diagonal $N$-functions -/

/-- Potential hypothesis `(V_1)` (`main.tex:336`): `V : ℝ^d → ℝ` is measurable and uniformly bounded
below by `V₀ > 0`. -/
@[expose]
def AssumesV1 {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (V₀ : ℝ) : Prop :=
  Measurable V ∧ 0 < V₀ ∧ ∀ x, V₀ ≤ V x

/-- Potential hypothesis `(V_2)` (`main.tex:337`): `{x ∈ ℝ^d | V x < L}` has finite Lebesgue measure
for every `L > 0`. -/
@[expose]
def AssumesV2 {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ L > 0, volume {x | V x < L} < ∞

/-- Combined potential hypotheses `(V_1)-(V_2)` (`main.tex:335-338`). -/
@[expose]
def AssumesV12 {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (V₀ : ℝ) : Prop :=
  AssumesV1 V V₀ ∧ AssumesV2 V

theorem AssumesV1.pos {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ} {V₀ : ℝ}
    (hV : AssumesV1 V V₀) (x : EuclideanSpace ℝ (Fin d)) : 0 < V x :=
  hV.2.1.trans_le (hV.2.2 x)

/-- Weighted diagonal density `V(x) * a(x, x, t)` generating `V(x) * \widehat{G}_x(t)`. -/
@[expose]
def weightedDiagDensity {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  V x * diagTrace a x t

theorem weightedDiagDensity_apply {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    weightedDiagDensity V a x t = V x * diagTrace a x t := rfl

/-- Weighted diagonal generalized $N$-function `V(x) * \widehat{G}_x(t)` (`main.tex:333, 810`). -/
@[expose]
def weightedDiagNFunction {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  V x * diagTrace G x t

theorem weightedDiagNFunction_apply {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    weightedDiagNFunction V G x t = V x * diagTrace G x t := rfl

theorem genNFunctionOfDensity_weightedDiagDensity {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    genNFunctionOfDensity (weightedDiagDensity V a) =
      weightedDiagNFunction V (twoPointNFunctionOfDensity a) := by
  ext x t
  rw [genNFunctionOfDensity_apply, nFunctionOfDensity_def, weightedDiagNFunction,
    diagTrace_apply, twoPointNFunctionOfDensity_def, nFunctionOfDensity_def]
  have hcon : (fun τ ↦ τ * weightedDiagDensity V a x τ) =
      fun τ ↦ V x * (τ * a x x τ) := by
    ext τ; dsimp [weightedDiagDensity, diagTrace_apply]; ring
  rw [hcon, intervalIntegral.integral_const_mul]

theorem isGenNFunctionDensity_weightedDiagDensity {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hV : AssumesV1 V V₀) :
    IsGenNFunctionDensity (weightedDiagDensity V a) := by
  refine isGenNFunctionDensity_iff.2 ⟨fun t ht ↦ hV.1.mul
    ((h.isGenNFunctionDensity_univ.diagTrace).measurable_eval ht), fun x ↦ ?_⟩
  have hVx : 0 < V x := hV.pos x
  obtain ⟨hd, hsm, _⟩ := h.diagTrace_bounds (mem_univ x)
  obtain ⟨hc, hpos, hmon, hlim0, hlim_inf⟩ := isNFunctionDensity_iff.1 hd
  refine ⟨isNFunctionDensity_iff.2 ⟨continuousOn_const.mul hc,
    fun t ht ↦ mul_pos hVx (hpos t ht), ?_, ?_, ?_⟩, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ hle
    dsimp [weightedDiagDensity]
    calc s₁ * (V x * diagTrace a x s₁) = V x * (s₁ * diagTrace a x s₁) := by ring
      _ ≤ V x * (s₂ * diagTrace a x s₂) := mul_le_mul_of_nonneg_left (hmon hs₁ hs₂ hle) hVx.le
      _ = s₂ * (V x * diagTrace a x s₂) := by ring
  · have hmul0 : Tendsto (fun t ↦ V x * (t * diagTrace a x t)) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using hlim0.const_mul (V x)
    exact hmul0.congr fun t ↦ by dsimp [weightedDiagDensity]; ring
  · exact (Tendsto.const_mul_atTop hVx hlim_inf).congr fun t ↦ by
      dsimp [weightedDiagDensity]; ring
  · intro s₁ hs₁ s₂ hs₂ hlt
    dsimp [weightedDiagDensity]
    calc s₁ * (V x * diagTrace a x s₁) = V x * (s₁ * diagTrace a x s₁) := by ring
      _ < V x * (s₂ * diagTrace a x s₂) := mul_lt_mul_of_pos_left (hsm hs₁ hs₂ hlt) hVx
      _ = s₂ * (V x * diagTrace a x s₂) := by ring

theorem isGenNFunction_weightedDiagNFunction {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hG : IsGenNFunction (uncurryTwoPoint G)) {V : EuclideanSpace ℝ (Fin d) → ℝ} {V₀ : ℝ}
    (hV : AssumesV1 V V₀) :
    IsGenNFunction (weightedDiagNFunction V G) :=
  hG.diagTrace.const_mul hV.1 hV.pos

theorem hasUniformSimonenkoBounds_weightedDiag {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hV : AssumesV1 V V₀) :
    HasUniformSimonenkoBoundsOn Set.univ (weightedDiagDensity V a)
      (genNFunctionOfDensity (weightedDiagDensity V a)) gMinus gPlus := by
  rw [genNFunctionOfDensity_weightedDiagDensity]
  intro x _
  have hVx : 0 < V x := hV.pos x
  have hsim := (h.diagTrace_bounds (mem_univ x)).2.2
  refine hasSimonenkoBounds_iff.2 fun t ht ↦ ?_
  obtain ⟨hlo, hhi⟩ := hasSimonenkoBounds_iff.1 hsim t ht
  rw [weightedDiagDensity_apply, weightedDiagNFunction_apply]
  exact ⟨by nlinarith, by nlinarith⟩

theorem hasUniformScalingBounds_weightedDiag {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hV : AssumesV1 V V₀) :
    HasUniformScalingBoundsOn Set.univ
      (weightedDiagNFunction V (twoPointNFunctionOfDensity a)) gMinus gPlus := by
  rw [← genNFunctionOfDensity_weightedDiagDensity]
  intro x _
  have hd := (isGenNFunctionDensity_weightedDiagDensity h hV).isNFunctionDensity x
  have hsim := hasUniformSimonenkoBounds_weightedDiag h hV x (mem_univ x)
  have heq : genNFunctionOfDensity (weightedDiagDensity V a) x =
      nFunctionOfDensity (weightedDiagDensity V a x) :=
    funext (genNFunctionOfDensity_apply _ x)
  rw [heq] at hsim ⊢
  exact hd.hasScalingBounds h.hg_pos h.hg_le hsim

/-! ### 2. Weighted fractional Musielak--Sobolev Banach space $\mathbb{E}$ -/

/-- The weighted fractional Musielak--Sobolev Banach space $\mathbb{E}$ (`main.tex:333, 809-815`),
consisting of equivalence classes `u ∈ L^{V(x)\widehat{G}_x}(\mathbb{R}^d)` whose fractional
difference quotient lies in `L^{G_{x,y}}(\mathrm{d}\mu_d)`, equipped with norm
`‖u‖_{\mathbb{E}} = [u]_{s, G_{x,y}} + ‖u‖_{(\mathbb{E})}`. -/
structure WeightedFractionalMusielakSobolev (d : ℕ) (s : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    [hG : Fact (IsGenNFunction (uncurryTwoPoint G))]
    [hVG : Fact (IsGenNFunction (weightedDiagNFunction V G))] : Type where
  /-- Underlying equivalence class in `L^{V(x)\widehat{G}_x}(\mathbb{R}^d)`. -/
  toWeightedOrlicz : MusielakOrliczSpace ℝ (weightedDiagNFunction V G)
    (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))
  /-- Membership of the fractional difference quotient in `L^{G_{x,y}}(\mathrm{d}\mu_d)`. -/
  memGenMusielakOrlicz_fracDiffQuot :
    MemGenMusielakOrlicz (uncurryTwoPoint G) (fracDiffQuot s toWeightedOrlicz)
      (fracGagliardoMeasure d Set.univ)

namespace WeightedFractionalMusielakSobolev

section BasicSpace
variable {d : ℕ} {s : ℝ}
  {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
  {V : EuclideanSpace ℝ (Fin d) → ℝ}
  [hG : Fact (IsGenNFunction (uncurryTwoPoint G))]
  [hVG : Fact (IsGenNFunction (weightedDiagNFunction V G))]

instance instCoeFun :
    CoeFun (WeightedFractionalMusielakSobolev d s G V)
      (fun _ ↦ EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨fun u ↦ ⇑u.toWeightedOrlicz⟩

theorem coeFn_def (u : WeightedFractionalMusielakSobolev d s G V) :
    (u : EuclideanSpace ℝ (Fin d) → ℝ) = ⇑u.toWeightedOrlicz := rfl

theorem ext_toWeightedOrlicz {u v : WeightedFractionalMusielakSobolev d s G V}
    (h : u.toWeightedOrlicz = v.toWeightedOrlicz) : u = v := by
  cases u; cases v; cases h; rfl

@[ext]
theorem ext {u v : WeightedFractionalMusielakSobolev d s G V}
    (h : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Set.univ] v) : u = v :=
  ext_toWeightedOrlicz (MusielakOrliczSpace.ext h)

theorem aestronglyMeasurable (u : WeightedFractionalMusielakSobolev d s G V) :
    AEStronglyMeasurable u (volume.restrict Set.univ) :=
  MusielakOrliczSpace.aestronglyMeasurable u.toWeightedOrlicz

/-- Equivalence class of `fracDiffQuot s u` in `L^{G_{x,y}}(fracGagliardoMeasure d univ)`. -/
@[expose]
def diffQuotOrlicz (u : WeightedFractionalMusielakSobolev d s G V) :
    MusielakOrliczSpace ℝ (uncurryTwoPoint G) (fracGagliardoMeasure d Set.univ) :=
  u.memGenMusielakOrlicz_fracDiffQuot.toMusielakOrliczSpace (fracDiffQuot s u)

theorem coeFn_diffQuotOrlicz (u : WeightedFractionalMusielakSobolev d s G V) :
    ⇑u.diffQuotOrlicz =ᵐ[fracGagliardoMeasure d Set.univ] fracDiffQuot s u :=
  MusielakOrliczSpace.coeFn_toMusielakOrliczSpace u.memGenMusielakOrlicz_fracDiffQuot

@[simp]
theorem norm_diffQuotOrlicz (u : WeightedFractionalMusielakSobolev d s G V) :
  ‖u.diffQuotOrlicz‖ = fracGagliardoSeminorm d s G Set.univ u := by
  rw [MusielakOrliczSpace.norm_def, fracGagliardoSeminorm_def, musielakLuxemburgNorm_def,
    musielakLuxemburgNorm_def, eMusielakLuxemburgNorm_congr_ae (coeFn_diffQuotOrlicz u)]

/-- The weighted Luxemburg subspace norm `‖u‖_{(\mathbb{E})}` (`\eqref{2eq19}`, `main.tex:814`). -/
@[expose]
def weightedSubspaceNorm (u : WeightedFractionalMusielakSobolev d s G V) : ℝ :=
  ‖u.toWeightedOrlicz‖

theorem weightedSubspaceNorm_def (u : WeightedFractionalMusielakSobolev d s G V) :
    u.weightedSubspaceNorm = ‖u.toWeightedOrlicz‖ := rfl

theorem weightedSubspaceNorm_nonneg (u : WeightedFractionalMusielakSobolev d s G V) :
    0 ≤ u.weightedSubspaceNorm := norm_nonneg u.toWeightedOrlicz

instance instZero : Zero (WeightedFractionalMusielakSobolev d s G V) where
  zero := ⟨0, (MemGenMusielakOrlicz.zero hG.out _).congr_ae <| by
    rw [← fracDiffQuot_zero s]
    exact fracDiffQuot_congr_ae s MusielakOrliczSpace.coeFn_zero.symm⟩

instance instAdd : Add (WeightedFractionalMusielakSobolev d s G V) where
  add u v := ⟨u.toWeightedOrlicz + v.toWeightedOrlicz,
    (u.memGenMusielakOrlicz_fracDiffQuot.add hG.out
      v.memGenMusielakOrlicz_fracDiffQuot).congr_ae <| by
      rw [← fracDiffQuot_add]
      exact fracDiffQuot_congr_ae s (MusielakOrliczSpace.coeFn_add _ _).symm⟩

instance instNeg : Neg (WeightedFractionalMusielakSobolev d s G V) where
  neg u := ⟨-u.toWeightedOrlicz, u.memGenMusielakOrlicz_fracDiffQuot.neg.congr_ae <| by
    rw [← fracDiffQuot_neg]
    exact fracDiffQuot_congr_ae s (MusielakOrliczSpace.coeFn_neg _).symm⟩

instance instSub : Sub (WeightedFractionalMusielakSobolev d s G V) where
  sub u v := ⟨u.toWeightedOrlicz - v.toWeightedOrlicz,
    (u.memGenMusielakOrlicz_fracDiffQuot.sub hG.out
      v.memGenMusielakOrlicz_fracDiffQuot).congr_ae <| by
      rw [← fracDiffQuot_sub]
      exact fracDiffQuot_congr_ae s (MusielakOrliczSpace.coeFn_sub _ _).symm⟩

@[simp]
theorem toWeightedOrlicz_zero :
    (0 : WeightedFractionalMusielakSobolev d s G V).toWeightedOrlicz = 0 := rfl

@[simp]
theorem toWeightedOrlicz_add (u v : WeightedFractionalMusielakSobolev d s G V) :
    (u + v).toWeightedOrlicz = u.toWeightedOrlicz + v.toWeightedOrlicz := rfl

@[simp]
theorem toWeightedOrlicz_neg (u : WeightedFractionalMusielakSobolev d s G V) :
    (-u).toWeightedOrlicz = -u.toWeightedOrlicz := rfl

@[simp]
theorem toWeightedOrlicz_sub (u v : WeightedFractionalMusielakSobolev d s G V) :
    (u - v).toWeightedOrlicz = u.toWeightedOrlicz - v.toWeightedOrlicz := rfl

instance instAddCommGroup : AddCommGroup (WeightedFractionalMusielakSobolev d s G V) where
  add_assoc _ _ _ := ext_toWeightedOrlicz (add_assoc _ _ _)
  zero_add _ := ext_toWeightedOrlicz (zero_add _)
  add_zero _ := ext_toWeightedOrlicz (add_zero _)
  neg_add_cancel _ := ext_toWeightedOrlicz (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext_toWeightedOrlicz (sub_eq_add_neg _ _)
  add_comm _ _ := ext_toWeightedOrlicz (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem coeFn_zero :
    ⇑(0 : WeightedFractionalMusielakSobolev d s G V) =ᵐ[volume.restrict Set.univ] 0 :=
  MusielakOrliczSpace.coeFn_zero

theorem coeFn_add (u v : WeightedFractionalMusielakSobolev d s G V) :
    ⇑(u + v) =ᵐ[volume.restrict Set.univ] ⇑u + ⇑v :=
  MusielakOrliczSpace.coeFn_add u.toWeightedOrlicz v.toWeightedOrlicz

theorem coeFn_neg (u : WeightedFractionalMusielakSobolev d s G V) :
    ⇑(-u) =ᵐ[volume.restrict Set.univ] -⇑u :=
  MusielakOrliczSpace.coeFn_neg u.toWeightedOrlicz

theorem coeFn_sub (u v : WeightedFractionalMusielakSobolev d s G V) :
    ⇑(u - v) =ᵐ[volume.restrict Set.univ] ⇑u - ⇑v :=
  MusielakOrliczSpace.coeFn_sub u.toWeightedOrlicz v.toWeightedOrlicz

@[simp]
theorem diffQuotOrlicz_zero :
    (0 : WeightedFractionalMusielakSobolev d s G V).diffQuotOrlicz = 0 :=
  MusielakOrliczSpace.ext <| (coeFn_diffQuotOrlicz 0).trans <|
    (fracDiffQuot_congr_ae s coeFn_zero).trans (by
      rw [fracDiffQuot_zero]; exact MusielakOrliczSpace.coeFn_zero.symm)

@[simp]
theorem diffQuotOrlicz_add (u v : WeightedFractionalMusielakSobolev d s G V) :
    (u + v).diffQuotOrlicz = u.diffQuotOrlicz + v.diffQuotOrlicz :=
  MusielakOrliczSpace.ext <| (coeFn_diffQuotOrlicz (u + v)).trans <|
    (fracDiffQuot_congr_ae s (coeFn_add u v)).trans <| by
      rw [fracDiffQuot_add]
      exact ((coeFn_diffQuotOrlicz u).symm.add (coeFn_diffQuotOrlicz v).symm).trans
        (MusielakOrliczSpace.coeFn_add _ _).symm

@[simp]
theorem diffQuotOrlicz_neg (u : WeightedFractionalMusielakSobolev d s G V) :
    (-u).diffQuotOrlicz = -u.diffQuotOrlicz :=
  MusielakOrliczSpace.ext <| (coeFn_diffQuotOrlicz (-u)).trans <|
    (fracDiffQuot_congr_ae s (coeFn_neg u)).trans <| by
      rw [fracDiffQuot_neg]
      exact (coeFn_diffQuotOrlicz u).symm.neg.trans (MusielakOrliczSpace.coeFn_neg _).symm

@[simp]
theorem diffQuotOrlicz_sub (u v : WeightedFractionalMusielakSobolev d s G V) :
    (u - v).diffQuotOrlicz = u.diffQuotOrlicz - v.diffQuotOrlicz := by
  rw [sub_eq_add_neg, diffQuotOrlicz_add, diffQuotOrlicz_neg, ← sub_eq_add_neg]

instance instNorm : Norm (WeightedFractionalMusielakSobolev d s G V) where
  norm u := ‖u.diffQuotOrlicz‖ + ‖u.toWeightedOrlicz‖

theorem norm_def (u : WeightedFractionalMusielakSobolev d s G V) :
    ‖u‖ = ‖u.diffQuotOrlicz‖ + ‖u.toWeightedOrlicz‖ := rfl

/-- Exact match with `main.tex:812`: `‖u‖_{\mathbb{E}} = [u]_{s, G_{x,y}} + ‖u‖_{(\mathbb{E})}`. -/
theorem norm_eq_seminorm_add_weightedSubspaceNorm (u : WeightedFractionalMusielakSobolev d s G V) :
    ‖u‖ = fracGagliardoSeminorm d s G Set.univ u + u.weightedSubspaceNorm := by
  rw [norm_def, norm_diffQuotOrlicz, weightedSubspaceNorm_def]

theorem weightedSubspaceNorm_le_norm (u : WeightedFractionalMusielakSobolev d s G V) :
    u.weightedSubspaceNorm ≤ ‖u‖ := by
  rw [norm_def, weightedSubspaceNorm_def]; linarith [norm_nonneg u.diffQuotOrlicz]

instance instNormedAddCommGroup :
    NormedAddCommGroup (WeightedFractionalMusielakSobolev d s G V) :=
  fast_instance% AddGroupNorm.toNormedAddCommGroup
    { toFun := (norm : WeightedFractionalMusielakSobolev d s G V → ℝ)
      map_zero' := by simp [norm_def]
      neg' := fun u ↦ by simp [norm_def]
      add_le' := fun u v ↦ by
        simp only [norm_def, toWeightedOrlicz_add, diffQuotOrlicz_add]
        linarith [norm_add_le u.diffQuotOrlicz v.diffQuotOrlicz,
          norm_add_le u.toWeightedOrlicz v.toWeightedOrlicz]
      eq_zero_of_map_eq_zero' := fun u h0 ↦ by
        rw [norm_def] at h0
        exact ext_toWeightedOrlicz <| norm_eq_zero.1 <|
          le_antisymm (by linarith [norm_nonneg u.diffQuotOrlicz]) (norm_nonneg _) }

instance instSMulReal : SMul ℝ (WeightedFractionalMusielakSobolev d s G V) where
  smul c u := ⟨c • u.toWeightedOrlicz,
    (u.memGenMusielakOrlicz_fracDiffQuot.const_smul hG.out c).congr_ae <| by
      rw [← fracDiffQuot_const_smul]
      exact fracDiffQuot_congr_ae s (MusielakOrliczSpace.coeFn_smul c _).symm⟩

@[simp]
theorem toWeightedOrlicz_smul (c : ℝ) (u : WeightedFractionalMusielakSobolev d s G V) :
    (c • u).toWeightedOrlicz = c • u.toWeightedOrlicz := rfl

theorem coeFn_smul (c : ℝ) (u : WeightedFractionalMusielakSobolev d s G V) :
    ⇑(c • u) =ᵐ[volume.restrict Set.univ] c • ⇑u :=
  MusielakOrliczSpace.coeFn_smul c u.toWeightedOrlicz

@[simp]
theorem diffQuotOrlicz_smul (c : ℝ) (u : WeightedFractionalMusielakSobolev d s G V) :
    (c • u).diffQuotOrlicz = c • u.diffQuotOrlicz :=
  MusielakOrliczSpace.ext <| (coeFn_diffQuotOrlicz (c • u)).trans <|
    (fracDiffQuot_congr_ae s (coeFn_smul c u)).trans <| by
      rw [fracDiffQuot_const_smul]
      exact ((coeFn_diffQuotOrlicz u).symm.const_smul c).trans
        (MusielakOrliczSpace.coeFn_smul c _).symm

instance instModule : Module ℝ (WeightedFractionalMusielakSobolev d s G V) where
  one_smul _ := ext_toWeightedOrlicz (one_smul _ _)
  mul_smul _ _ _ := ext_toWeightedOrlicz (mul_smul _ _ _)
  smul_zero _ := ext_toWeightedOrlicz (smul_zero _)
  smul_add _ _ _ := ext_toWeightedOrlicz (smul_add _ _ _)
  add_smul _ _ _ := ext_toWeightedOrlicz (add_smul _ _ _)
  zero_smul _ := ext_toWeightedOrlicz (zero_smul _ _)

instance instNormedSpace : NormedSpace ℝ (WeightedFractionalMusielakSobolev d s G V) where
  norm_smul_le c u := by
    simp only [norm_def, toWeightedOrlicz_smul, diffQuotOrlicz_smul, norm_smul, mul_add]
    exact le_rfl

/-- Continuous linear projection onto `L^{V(x)\widehat{G}_x}(\mathbb{R}^d)`. -/
@[expose]
def toWeightedOrliczCLM :
    WeightedFractionalMusielakSobolev d s G V →L[ℝ]
      MusielakOrliczSpace ℝ (weightedDiagNFunction V G)
        (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
  LinearMap.mkContinuous
    ({ toFun := toWeightedOrlicz
       map_add' := toWeightedOrlicz_add
       map_smul' := toWeightedOrlicz_smul } :
      WeightedFractionalMusielakSobolev d s G V →ₗ[ℝ]
        MusielakOrliczSpace ℝ (weightedDiagNFunction V G) (volume.restrict Set.univ)) 1
    fun u ↦ by
      change ‖u.toWeightedOrlicz‖ ≤ 1 * ‖u‖
      rw [one_mul, norm_def]; linarith [norm_nonneg u.diffQuotOrlicz]

/-- Continuous linear difference-quotient map into `L^{G_{x,y}}(\mathrm{d}\mu_d)`. -/
@[expose]
def diffQuotOrliczCLM :
    WeightedFractionalMusielakSobolev d s G V →L[ℝ]
      MusielakOrliczSpace ℝ (uncurryTwoPoint G) (fracGagliardoMeasure d Set.univ) :=
  LinearMap.mkContinuous
    ({ toFun := diffQuotOrlicz
       map_add' := diffQuotOrlicz_add
       map_smul' := diffQuotOrlicz_smul } :
      WeightedFractionalMusielakSobolev d s G V →ₗ[ℝ]
        MusielakOrliczSpace ℝ (uncurryTwoPoint G) (fracGagliardoMeasure d Set.univ)) 1
    fun u ↦ by
      change ‖u.diffQuotOrlicz‖ ≤ 1 * ‖u‖
      rw [one_mul, norm_def]; linarith [norm_nonneg u.toWeightedOrlicz]

/-- Closed linear graph embedding `u ↦ (u.toWeightedOrlicz, u.diffQuotOrlicz)`. -/
@[expose]
def graphCLM :
    WeightedFractionalMusielakSobolev d s G V →L[ℝ]
      MusielakOrliczSpace ℝ (weightedDiagNFunction V G)
          (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) ×
        MusielakOrliczSpace ℝ (uncurryTwoPoint G) (fracGagliardoMeasure d Set.univ) :=
  toWeightedOrliczCLM.prod diffQuotOrliczCLM

@[simp]
theorem graphCLM_apply (u : WeightedFractionalMusielakSobolev d s G V) :
    graphCLM u = (u.toWeightedOrlicz, u.diffQuotOrlicz) := rfl

theorem norm_graphCLM_apply_le (u : WeightedFractionalMusielakSobolev d s G V) :
    ‖graphCLM u‖ ≤ ‖u‖ := by
  rw [graphCLM_apply, Prod.norm_def]
  exact max_le (by rw [norm_def]; linarith [norm_nonneg u.diffQuotOrlicz])
    (by rw [norm_def]; linarith [norm_nonneg u.toWeightedOrlicz])

theorem norm_le_two_mul_norm_graphCLM_apply (u : WeightedFractionalMusielakSobolev d s G V) :
    ‖u‖ ≤ 2 * ‖graphCLM u‖ := by
  rw [graphCLM_apply, Prod.norm_def, norm_def]
  linarith [le_max_left ‖u.toWeightedOrlicz‖ ‖u.diffQuotOrlicz‖,
    le_max_right ‖u.toWeightedOrlicz‖ ‖u.diffQuotOrlicz‖]

theorem antilipschitzWith_graphCLM :
    AntilipschitzWith 2 (graphCLM (d := d) (s := s) (G := G) (V := V)) :=
  AntilipschitzWith.of_le_mul_dist fun u v ↦ by
    simpa only [dist_eq_norm, ← map_sub, NNReal.coe_ofNat] using
      norm_le_two_mul_norm_graphCLM_apply (u - v)

theorem injective_graphCLM :
    Function.Injective (graphCLM (d := d) (s := s) (G := G) (V := V)) :=
  antilipschitzWith_graphCLM.injective

private lemma exists_strictMono_subseq_local {P : ℕ → ℕ → Prop}
    (h : ∀ k, ∃ N, ∀ n ≥ N, P k n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P k (φ k) := by
  choose N hN using h
  let φ : ℕ → ℕ := fun k ↦ Nat.rec (N 0) (fun m prev ↦ max (prev + 1) (N (m + 1))) k
  refine ⟨φ, strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (le_max_left _ _), fun k ↦ ?_⟩
  cases k with
  | zero => exact hN 0 (N 0) le_rfl
  | succ m => exact hN (m + 1) (φ (m + 1)) (le_max_right _ _)

private lemma exists_subseq_ae_tendsto_of_tendsto_orlicz {X : Type*} [MeasurableSpace X]
    {Φ : X → ℝ → ℝ} [hΦ : Fact (IsGenNFunction Φ)] {μ : Measure X}
    {z : ℕ → MusielakOrliczSpace ℝ Φ μ} {z₀ : MusielakOrliczSpace ℝ Φ μ}
    (hz : Tendsto z atTop (𝓝 z₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ z (φ k) x) atTop (𝓝 (z₀ x)) := by
  have hnorm0 := tendsto_iff_norm_sub_tendsto_zero.1 hz
  obtain ⟨φ, hφ_mono, hφ_bd⟩ := exists_strictMono_subseq_local
    (P := fun k n ↦ ‖z n - z₀‖ < (1 / 4 : ℝ) ^ (k + 1)) fun k ↦
      eventually_atTop.1 <| (Metric.tendsto_nhds.1 hnorm0 ((1 / 4 : ℝ) ^ (k + 1))
        (by positivity)).mono fun n hn ↦ by
          simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn
  let v (k : ℕ) := z (φ k) - z₀
  let a (k : ℕ) (x : X) : ℝ≥0∞ := ENNReal.ofReal (Φ x (‖v k x‖ / (1 / 2 : ℝ) ^ (k + 1)))
  have ha_meas : ∀ k, Measurable (a k) := fun k ↦ ENNReal.measurable_ofReal.comp <|
    hΦ.out.measurable_comp
      ((MusielakOrliczSpace.stronglyMeasurable (v k)).norm.measurable.div_const _)
  have ha_int : ∀ k, ∫⁻ x, a k x ∂μ ≤ (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
    let c : ℝ≥0 := (1 / 4 : ℝ≥0) ^ (k + 1)
    have hmod1 : ∫⁻ x, ENNReal.ofReal (Φ x (‖v k x‖ / (c : ℝ))) ∂μ ≤ 1 := by
      refine (eMusielakLuxemburgNorm_le_coe_iff hΦ.out
        (MusielakOrliczSpace.aestronglyMeasurable (v k)) (by positivity)).1 ?_
      rw [← MusielakOrliczSpace.enorm_def (v k), eNorm_eq_nnNorm, ENNReal.coe_le_coe]
      exact NNReal.coe_le_coe.1 (by simpa [c, v] using (hφ_bd k).le)
    let w : ℝ := (1 / 2 : ℝ) ^ (k + 1)
    have hw0 : 0 ≤ w := by positivity
    have hw1 : w ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpt : ∀ x, a k x ≤ ENNReal.ofReal w * ENNReal.ofReal (Φ x (‖v k x‖ / (c : ℝ))) :=
      fun x ↦ by
        have hc_conv := (hΦ.out.isNFunction x).convexOn.2 (mem_univ (‖v k x‖ / (c : ℝ)))
          (mem_univ (0 : ℝ)) hw0 (sub_nonneg.2 hw1) (add_sub_cancel w 1)
        simp only [smul_eq_mul, mul_zero, (hΦ.out.isNFunction x).map_zero, add_zero] at hc_conv
        have hpow : ((1 / 4 : ℝ) ^ (k + 1)) = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [← mul_pow]; norm_num
        have harg : w * (‖v k x‖ / (c : ℝ)) = ‖v k x‖ / (1 / 2 : ℝ) ^ (k + 1) := by
          dsimp [w, c]; rw [hpow]; field_simp
        rw [harg] at hc_conv; rw [← ENNReal.ofReal_mul hw0]
        exact ENNReal.ofReal_le_ofReal hc_conv
    have hw_le : ENNReal.ofReal w ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
      dsimp [w]; rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos zero_lt_two]
      simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div, pow_succ]
      exact mul_le_of_le_one_right zero_le (by norm_num)
    calc ∫⁻ x, a k x ∂μ
        ≤ ENNReal.ofReal w * ∫⁻ x, ENNReal.ofReal (Φ x (‖v k x‖ / (c : ℝ))) ∂μ :=
          (lintegral_mono hpt).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal w * 1 := mul_le_mul_of_nonneg_left hmod1 zero_le
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ k := by rw [mul_one]; exact hw_le
  have hmeas_tsum : Measurable (fun x ↦ ∑' k, a k x) := by
    rw [show (fun x ↦ ∑' k, a k x) = fun x ↦ ⨆ N, ∑ k ∈ Finset.range N, a k x from
      funext fun _ ↦ ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun k _ ↦ ha_meas k
  have htsum_lt : ∫⁻ x, (∑' k, a k x) ∂μ < ∞ := by
    rw [lintegral_tsum fun k ↦ (ha_meas k).aemeasurable]
    exact (tsum_le_tsum ha_int).trans_lt
      (by rw [ENNReal.tsum_geometric_two]; exact ENNReal.ofNat_lt_top)
  refine ⟨φ, hφ_mono, ?_⟩
  filter_upwards [ae_lt_top hmeas_tsum htsum_lt.ne,
    ae_all_iff.2 fun k ↦ MusielakOrliczSpace.coeFn_sub (z (φ k)) z₀] with x hx hsub
  have ha0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have hΦ1_pos : 0 < Φ x 1 := by
    simpa [(hΦ.out.isNFunction x).map_zero] using
      (hΦ.out.isNFunction x).strictMonoOn_Ici le_rfl zero_le_one zero_lt_one
  have hev : ∀ᶠ k in atTop, ‖z (φ k) x - z₀ x‖ < (1 / 2 : ℝ) ^ (k + 1) := by
    filter_upwards [ha0.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hΦ1_pos))] with k hk
    have hk_real := (ENNReal.ofReal_lt_ofReal_iff hΦ1_pos).1 hk
    have hlt1 : ‖v k x‖ / (1 / 2 : ℝ) ^ (k + 1) < 1 := by
      by_contra hge; push Not at hge
      exact hk_real.not_ge
        ((hΦ.out.isNFunction x).strictMonoOn_Ici.monotoneOn zero_le_one
          (zero_le_one.trans hge) hge)
    have hvx : ‖v k x‖ = ‖z (φ k) x - z₀ x‖ := by
      change ‖(z (φ k) - z₀) x‖ = ‖z (φ k) x - z₀ x‖; rw [hsub k, Pi.sub_apply]
    rwa [hvx, div_lt_one (by positivity)] at hlt1
  refine tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hev.mono fun _ h ↦ h.le) ?_
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).comp (tendsto_add_atTop_nat 1)

theorem isClosed_range_graphCLM :
    IsClosed (Set.range (graphCLM (d := d) (s := s) (G := G) (V := V))) := by
  refine isSeqClosed_iff_isClosed.1 fun p p₀ hp_mem hp_tend ↦ ?_
  choose f hf using hp_mem
  have hu_tend : Tendsto (fun n ↦ (f n).toWeightedOrlicz) atTop (𝓝 p₀.1) :=
    ((continuous_fst.tendsto p₀).comp hp_tend).congr fun n ↦ by
      change (p n).1 = (f n).toWeightedOrlicz; rw [← hf n]; rfl
  have hw_tend : Tendsto (fun n ↦ (f n).diffQuotOrlicz) atTop (𝓝 p₀.2) :=
    ((continuous_snd.tendsto p₀).comp hp_tend).congr fun n ↦ by
      change (p n).2 = (f n).diffQuotOrlicz; rw [← hf n]; rfl
  obtain ⟨φ₁, hφ₁, hae_u⟩ := exists_subseq_ae_tendsto_of_tendsto_orlicz hu_tend
  obtain ⟨φ₂, hφ₂, hae_w⟩ := exists_subseq_ae_tendsto_of_tendsto_orlicz
    (hw_tend.comp hφ₁.tendsto_atTop)
  let ψ : ℕ → ℕ := fun j ↦ φ₁ (φ₂ j)
  have hae_u' : ∀ᵐ x ∂(volume.restrict Set.univ),
      Tendsto (fun j ↦ f (ψ j) x) atTop (𝓝 (p₀.1 x)) :=
    hae_u.mono fun _ hx ↦ hx.comp hφ₂.tendsto_atTop
  let μ₀ := (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))).prod
    (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))
  have hp1 : ∀ᵐ q ∂μ₀, Tendsto (fun j ↦ f (ψ j) q.1) atTop (𝓝 (p₀.1 q.1)) :=
    Measure.quasiMeasurePreserving_fst.ae hae_u'
  have hp2 : ∀ᵐ q ∂μ₀, Tendsto (fun j ↦ f (ψ j) q.2) atTop (𝓝 (p₀.1 q.2)) :=
    Measure.quasiMeasurePreserving_snd.ae hae_u'
  have hdq_lim : ∀ᵐ q ∂(fracGagliardoMeasure d Set.univ),
      Tendsto (fun j ↦ fracDiffQuot s (f (ψ j)) q) atTop (𝓝 (fracDiffQuot s p₀.1 q)) :=
    (withDensity_absolutelyContinuous μ₀ (twoPointGagliardoKernel d)).ae_le <|
      (hp1.and hp2).mono fun q ⟨hq1, hq2⟩ ↦ by
        simp only [fracDiffQuot_def]; exact (hq1.sub hq2).div_const _
  have hae_eq : ⇑p₀.2 =ᵐ[fracGagliardoMeasure d Set.univ] fracDiffQuot s p₀.1 := by
    filter_upwards [hae_w, hdq_lim,
      ae_all_iff.2 fun j ↦ coeFn_diffQuotOrlicz (f (ψ j))] with q hqw hqd hcoe
    exact tendsto_nhds_unique hqw (hqd.congr fun j ↦ (hcoe j).symm)
  have hmem : MemGenMusielakOrlicz (uncurryTwoPoint G) (fracDiffQuot s p₀.1)
      (fracGagliardoMeasure d Set.univ) :=
    (MusielakOrliczSpace.memGenMusielakOrlicz p₀.2).congr_ae hae_eq
  exact ⟨⟨p₀.1, hmem⟩, Prod.ext rfl
    (MusielakOrliczSpace.ext ((coeFn_diffQuotOrlicz ⟨p₀.1, hmem⟩).trans hae_eq.symm))⟩

instance instCompleteSpace : CompleteSpace (WeightedFractionalMusielakSobolev d s G V) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcu : CauchySeq (fun n ↦ graphCLM (u n)) :=
    graphCLM.uniformContinuous.comp_cauchySeq hu
  obtain ⟨p₀, hp₀⟩ := cauchySeq_tendsto_of_complete hcu
  obtain ⟨u₀, hu₀⟩ := isClosed_range_graphCLM.mem_of_tendsto hp₀
    (Eventually.of_forall fun n ↦ ⟨u n, rfl⟩)
  refine ⟨u₀, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_le_two_mul_norm_graphCLM_apply (u n - u₀)) ?_
  simpa [map_sub, hu₀] using
    (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.1 hp₀))

private def graphRangeCLE :
    WeightedFractionalMusielakSobolev d s G V ≃L[ℝ]
      LinearMap.range (graphCLM (d := d) (s := s) (G := G) (V := V)).toLinearMap := by
  let S := LinearMap.range (graphCLM (d := d) (s := s) (G := G) (V := V)).toLinearMap
  let e : WeightedFractionalMusielakSobolev d s G V ≃ₗ[ℝ] S :=
    LinearEquiv.ofInjective graphCLM.toLinearMap injective_graphCLM
  let fwd : WeightedFractionalMusielakSobolev d s G V →L[ℝ] S :=
    LinearMap.mkContinuous e.toLinearMap 1 fun u ↦ by rw [one_mul]; exact norm_graphCLM_apply_le u
  let inv : S →L[ℝ] WeightedFractionalMusielakSobolev d s G V :=
    LinearMap.mkContinuous e.symm.toLinearMap 2 fun y ↦ by
      have hy : (y : MusielakOrliczSpace ℝ (weightedDiagNFunction V G)
          (volume.restrict Set.univ) ×
          MusielakOrliczSpace ℝ (uncurryTwoPoint G) (fracGagliardoMeasure d Set.univ)) =
          graphCLM (e.symm y) := congrArg Subtype.val (e.apply_symm_apply y).symm
      change ‖e.symm y‖ ≤ 2 * ‖(y : MusielakOrliczSpace ℝ (weightedDiagNFunction V G)
        (volume.restrict Set.univ) ×
        MusielakOrliczSpace ℝ (uncurryTwoPoint G) (fracGagliardoMeasure d Set.univ))‖
      rw [hy]; exact norm_le_two_mul_norm_graphCLM_apply (e.symm y)
  exact ContinuousLinearEquiv.equivOfInverse fwd inv e.left_inv e.right_inv

theorem separableSpace {ℓ m : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hscG : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hscV : HasUniformScalingBoundsOn Set.univ (weightedDiagNFunction V G) ℓ m) :
    TopologicalSpace.SeparableSpace (WeightedFractionalMusielakSobolev d s G V) := by
  have : IsSeparable (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    isSeparable_of_sigmaFinite _
  have : TopologicalSpace.SeparableSpace
      (MusielakOrliczSpace ℝ (weightedDiagNFunction V G) (volume.restrict Set.univ)) :=
    MusielakOrliczSpace.separableSpace_of_uniformScalingBounds hℓ hℓm hscV
  have : TopologicalSpace.SeparableSpace
      (MusielakOrliczSpace ℝ (uncurryTwoPoint G) (fracGagliardoMeasure d Set.univ)) :=
    MusielakOrliczSpace.separableSpace_of_uniformScalingBounds hℓ hℓm hscG
  have : SecondCountableTopology
      (MusielakOrliczSpace ℝ (weightedDiagNFunction V G) (volume.restrict Set.univ) ×
        MusielakOrliczSpace ℝ (uncurryTwoPoint G) (fracGagliardoMeasure d Set.univ)) :=
    TopologicalSpace.secondCountable_of_separable_metrizable _
  have : SecondCountableTopology (WeightedFractionalMusielakSobolev d s G V) :=
    (antilipschitzWith_graphCLM.isUniformInducing
      graphCLM.uniformContinuous).isInducing.secondCountableTopology
  infer_instance

theorem surjective_inclusionInDoubleDual {ℓ m : ℝ} (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m)
    (hscG : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hscV : HasUniformScalingBoundsOn Set.univ (weightedDiagNFunction V G) ℓ m) :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (WeightedFractionalMusielakSobolev d s G V)) :=
  graphRangeCLE.surjective_inclusionInDoubleDual_iff.2 <|
    (LinearMap.range graphCLM.toLinearMap).surjective_inclusionInDoubleDual
      isClosed_range_graphCLM <| Prod.surjective_inclusionInDoubleDual
        (MusielakOrliczSpace.surjective_inclusionInDoubleDual
          (E := ℝ) (μ := volume.restrict Set.univ) hℓ hℓm hscV)
        (MusielakOrliczSpace.surjective_inclusionInDoubleDual
          (E := ℝ) (μ := fracGagliardoMeasure d Set.univ) hℓ hℓm hscG)

theorem exists_subseq_weak_tendsto {ℓ m : ℝ} (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m)
    (hscG : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hscV : HasUniformScalingBoundsOn Set.univ (weightedDiagNFunction V G) ℓ m)
    {u : ℕ → WeightedFractionalMusielakSobolev d s G V} (hbdd : ∃ R : ℝ, ∀ n, ‖u n‖ ≤ R) :
    ∃ u₀ : WeightedFractionalMusielakSobolev d s G V, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (WeightedFractionalMusielakSobolev d s G V) (u (φ n))) atTop
        (𝓝 (toWeakSpace ℝ (WeightedFractionalMusielakSobolev d s G V) u₀)) := by
  obtain ⟨R, hR⟩ := hbdd
  exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      (surjective_inclusionInDoubleDual hℓ hℓm hscG hscV)
      ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨R, by
        rintro _ ⟨n, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]; exact hR n⟩))
    fun n ↦ mem_range_self n

end BasicSpace
end WeightedFractionalMusielakSobolev

/-- Under `(V_1)`, every element of `WeightedFractionalMusielakSobolev d s G V` lies in
`FractionalMusielakSobolev d s G Set.univ` with continuous linear inclusion norm `≤ max 1 V₀⁻¹`. -/
theorem memGenMusielakOrlicz_diagTrace_of_weighted {d : ℕ} {s : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {V₀ : ℝ}
    [hG : Fact (IsGenNFunction (uncurryTwoPoint G))]
    [hVG : Fact (IsGenNFunction (weightedDiagNFunction V G))]
    (hV₁ : AssumesV1 V V₀)
    (u : WeightedFractionalMusielakSobolev d s G V) :
    MemGenMusielakOrlicz (diagTrace G) u (volume.restrict Set.univ) ∧
      musielakLuxemburgNorm (diagTrace G) u (volume.restrict Set.univ) ≤
        max 1 V₀⁻¹ * u.weightedSubspaceNorm := by
  let c₀ : ℝ := max 1 V₀⁻¹
  have hc₀_ge1 : 1 ≤ c₀ := le_max_left _ _
  have hc₀_pos : 0 < c₀ := zero_lt_one.trans_le hc₀_ge1
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
      diagTrace G x (t / c₀) ≤ weightedDiagNFunction V G x t := fun x t ↦ by
    have hN := hG.out.diagTrace.isNFunction x
    have hconv := hN.convexOn.2 (mem_univ (0 : ℝ)) (mem_univ |t|)
      (sub_nonneg.2 (inv_le_one_of_one_le₀ hc₀_ge1)) (inv_nonneg.2 hc₀_pos.le)
      (sub_add_cancel 1 c₀⁻¹)
    simp only [smul_eq_mul, mul_zero, hN.map_zero, zero_add] at hconv
    have h1 : diagTrace G x (t / c₀) ≤ c₀⁻¹ * diagTrace G x t := by
      rw [← hN.abs (t / c₀), abs_div, abs_of_pos hc₀_pos, div_eq_inv_mul, ← hN.abs t]
      exact hconv
    have h2 : c₀⁻¹ ≤ V x := by
      have hle : c₀⁻¹ ≤ (V₀⁻¹)⁻¹ := (inv_le_inv₀ hc₀_pos (inv_pos.2 hV₁.2.1)).2 (le_max_right _ _)
      rw [inv_inv] at hle
      exact hle.trans (hV₁.2.2 x)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (hN.nonneg t))
  let c₀_nn : ℝ≥0 := ⟨c₀, hc₀_pos.le⟩
  have hstep : ∀ ε : ℝ, 0 < ε →
      eMusielakLuxemburgNorm (diagTrace G) u (volume.restrict Set.univ) ≤
        ENNReal.ofReal (c₀ * (u.weightedSubspaceNorm + ε)) := by
    intro ε hε
    let r : ℝ≥0 := ⟨u.weightedSubspaceNorm + ε, add_nonneg u.weightedSubspaceNorm_nonneg hε.le⟩
    have hr_pos : 0 < r := add_pos_of_nonneg_of_pos u.weightedSubspaceNorm_nonneg hε
    have hmodV : ∫⁻ x, ENNReal.ofReal (weightedDiagNFunction V G x (‖u x‖ / (r : ℝ)))
        ∂(volume.restrict Set.univ) ≤ 1 := by
      refine (eMusielakLuxemburgNorm_le_coe_iff hVG.out u.aestronglyMeasurable hr_pos).1 ?_
      rw [← MusielakOrliczSpace.enorm_def u.toWeightedOrlicz, eNorm_eq_nnNorm, ENNReal.coe_le_coe]
      exact NNReal.coe_le_coe.1 (by
        change ‖u.toWeightedOrlicz‖ ≤ u.weightedSubspaceNorm + ε
        rw [WeightedFractionalMusielakSobolev.weightedSubspaceNorm_def]; linarith)
    have hle_coe : eMusielakLuxemburgNorm (diagTrace G) u (volume.restrict Set.univ) ≤
        ((c₀_nn * r : ℝ≥0) : ℝ≥0∞) := by
      refine (eMusielakLuxemburgNorm_le_coe_iff hG.out.diagTrace u.aestronglyMeasurable
        (mul_pos hc₀_pos hr_pos)).2 ((lintegral_mono fun x ↦ ?_).trans hmodV)
      dsimp only
      rw [NNReal.coe_mul, mul_comm (c₀_nn : ℝ) (r : ℝ), div_mul_eq_div_div]
      exact ENNReal.ofReal_le_ofReal (hpt x (‖u x‖ / (r : ℝ)))
    refine hle_coe.trans_eq ?_
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul]; rfl
  have hlt : eMusielakLuxemburgNorm (diagTrace G) u (volume.restrict Set.univ) < ∞ :=
    (hstep 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨u.aestronglyMeasurable, hlt⟩, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  have hε : 0 < δ / c₀ := div_pos hδ hc₀_pos
  have hnn : 0 ≤ c₀ * (u.weightedSubspaceNorm + δ / c₀) :=
    mul_nonneg hc₀_pos.le (add_nonneg u.weightedSubspaceNorm_nonneg hε.le)
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hstep (δ / c₀) hε)
  rw [ENNReal.toReal_ofReal hnn] at htr
  change musielakLuxemburgNorm (diagTrace G) u (volume.restrict Set.univ) ≤
    c₀ * u.weightedSubspaceNorm + δ
  rw [musielakLuxemburgNorm_def]
  calc (eMusielakLuxemburgNorm (diagTrace G) u (volume.restrict Set.univ)).toReal
      ≤ c₀ * (u.weightedSubspaceNorm + δ / c₀) := htr
    _ = c₀ * u.weightedSubspaceNorm + δ := by rw [mul_add, mul_div_cancel₀ δ hc₀_pos.ne']

theorem WeightedFractionalMusielakSobolev.memFractionalMusielakSobolev {d : ℕ} {s : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {V₀ : ℝ}
    [Fact (IsGenNFunction (uncurryTwoPoint G))]
    [Fact (IsGenNFunction (weightedDiagNFunction V G))]
    (hV₁ : AssumesV1 V V₀)
    (u : WeightedFractionalMusielakSobolev d s G V) :
    MemFractionalMusielakSobolev d s G Set.univ u :=
  memFractionalMusielakSobolev_iff.2 ⟨(memGenMusielakOrlicz_diagTrace_of_weighted hV₁ u).1,
    u.memGenMusielakOrlicz_fracDiffQuot⟩

/-- Canonical continuous linear injection `\mathbb{E} →L[ℝ] W^{s, G_{x,y}}(\mathbb{R}^d)` under
`(V_1)`. -/
def toFractionalMusielakSobolevCLM {d : ℕ} {s : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {V₀ : ℝ}
    [hG : Fact (IsGenNFunction (uncurryTwoPoint G))]
    [hVG : Fact (IsGenNFunction (weightedDiagNFunction V G))]
    (hV₁ : AssumesV1 V V₀) :
    WeightedFractionalMusielakSobolev d s G V →L[ℝ]
      FractionalMusielakSobolev d s G Set.univ :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦ (u.memFractionalMusielakSobolev hV₁).toFractionalMusielakSobolev u
       map_add' := fun u v ↦ by
         apply FractionalMusielakSobolev.ext
         filter_upwards [
           FractionalMusielakSobolev.coeFn_toFractionalMusielakSobolev
             ((u + v).memFractionalMusielakSobolev hV₁),
           WeightedFractionalMusielakSobolev.coeFn_add u v,
           FractionalMusielakSobolev.coeFn_add
             ((u.memFractionalMusielakSobolev hV₁).toFractionalMusielakSobolev u)
             ((v.memFractionalMusielakSobolev hV₁).toFractionalMusielakSobolev v),
           FractionalMusielakSobolev.coeFn_toFractionalMusielakSobolev
             (u.memFractionalMusielakSobolev hV₁),
           FractionalMusielakSobolev.coeFn_toFractionalMusielakSobolev
             (v.memFractionalMusielakSobolev hV₁)] with x h1 h2 h3 h4 h5
         rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]
       map_smul' := fun c u ↦ by
         apply FractionalMusielakSobolev.ext
         filter_upwards [
           FractionalMusielakSobolev.coeFn_toFractionalMusielakSobolev
             ((c • u).memFractionalMusielakSobolev hV₁),
           WeightedFractionalMusielakSobolev.coeFn_smul c u,
           FractionalMusielakSobolev.coeFn_smul c
             ((u.memFractionalMusielakSobolev hV₁).toFractionalMusielakSobolev u),
           FractionalMusielakSobolev.coeFn_toFractionalMusielakSobolev
             (u.memFractionalMusielakSobolev hV₁)] with x h1 h2 h3 h4
         rw [RingHom.id_apply, h1, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
           smul_eq_mul, h4] } :
      WeightedFractionalMusielakSobolev d s G V →ₗ[ℝ]
        FractionalMusielakSobolev d s G Set.univ)
    (max 1 V₀⁻¹) fun u ↦ by
      let w := (u.memFractionalMusielakSobolev hV₁).toFractionalMusielakSobolev u
      change ‖w‖ ≤ max 1 V₀⁻¹ * ‖u‖
      have hw_coe : ⇑w =ᵐ[volume.restrict Set.univ] ⇑u :=
        FractionalMusielakSobolev.coeFn_toFractionalMusielakSobolev
          (u.memFractionalMusielakSobolev hV₁)
      have h1 : ‖w.toMusielakOrlicz‖ ≤ max 1 V₀⁻¹ * ‖u.toWeightedOrlicz‖ := by
        change ‖(u.memFractionalMusielakSobolev hV₁).1.toMusielakOrliczSpace u‖ ≤
          max 1 V₀⁻¹ * ‖u.toWeightedOrlicz‖
        rw [MusielakOrliczSpace.norm_toMusielakOrliczSpace]
        exact (memGenMusielakOrlicz_diagTrace_of_weighted hV₁ u).2
      have h2 : ‖w.diffQuotOrlicz‖ = ‖u.diffQuotOrlicz‖ := by
        rw [FractionalMusielakSobolev.norm_diffQuotOrlicz,
          WeightedFractionalMusielakSobolev.norm_diffQuotOrlicz, fracGagliardoSeminorm_def,
          fracGagliardoSeminorm_def, musielakLuxemburgNorm_def, musielakLuxemburgNorm_def,
          eMusielakLuxemburgNorm_congr_ae (fracDiffQuot_congr_ae s hw_coe)]
      rw [FractionalMusielakSobolev.norm_def, WeightedFractionalMusielakSobolev.norm_def, h2]
      nlinarith [le_max_left (1 : ℝ) V₀⁻¹, norm_nonneg u.diffQuotOrlicz]

theorem coeFn_toFractionalMusielakSobolevCLM {d : ℕ} {s : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {V₀ : ℝ}
    [Fact (IsGenNFunction (uncurryTwoPoint G))]
    [Fact (IsGenNFunction (weightedDiagNFunction V G))]
    (hV₁ : AssumesV1 V V₀)
    (u : WeightedFractionalMusielakSobolev d s G V) :
    ⇑(toFractionalMusielakSobolevCLM hV₁ u) =ᵐ[volume.restrict Set.univ] ⇑u :=
  FractionalMusielakSobolev.coeFn_toFractionalMusielakSobolev
    (u.memFractionalMusielakSobolev hV₁)

theorem injective_toFractionalMusielakSobolevCLM {d : ℕ} {s : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {V₀ : ℝ}
    [Fact (IsGenNFunction (uncurryTwoPoint G))]
    [Fact (IsGenNFunction (weightedDiagNFunction V G))]
    (hV₁ : AssumesV1 V V₀) :
    Function.Injective (toFractionalMusielakSobolevCLM (d := d) (s := s) (G := G) hV₁) := by
  intro u v huv
  apply WeightedFractionalMusielakSobolev.ext
  have h1 := coeFn_toFractionalMusielakSobolevCLM hV₁ u
  have h2 := coeFn_toFractionalMusielakSobolevCLM hV₁ v
  have h3 : ⇑(toFractionalMusielakSobolevCLM hV₁ u) =ᵐ[volume.restrict Set.univ]
      ⇑(toFractionalMusielakSobolevCLM hV₁ v) := by rw [huv]
  exact h1.symm.trans (h3.trans h2)

/-- Exact subspace characterization (`main.tex:333, 809-810`): `w ∈ W^{s, G}(ℝ^d)` belongs to the
range of `toFractionalMusielakSobolevCLM` iff `x ↦ V x * \widehat{G}_x(‖w x‖)` is integrable on
`ℝ^d`. -/
theorem mem_range_toFractionalMusielakSobolevCLM_iff {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hV₁ : AssumesV1 V V₀)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [hVG : Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    (w : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ) :
    w ∈ Set.range (toFractionalMusielakSobolevCLM (d := d) (s := s)
        (G := twoPointNFunctionOfDensity a) hV₁) ↔
      Integrable (fun x ↦ V x * diagTrace (twoPointNFunctionOfDensity a) x ‖w x‖) volume := by
  have hscV := hasUniformScalingBounds_weightedDiag h hV₁
  constructor
  · rintro ⟨u, rfl⟩
    have hi := integrable_of_memGenMusielakOrlicz hVG.out hscV
      (MusielakOrliczSpace.memGenMusielakOrlicz u.toWeightedOrlicz)
    have hae : (fun x ↦ weightedDiagNFunction V (twoPointNFunctionOfDensity a) x ‖u x‖) =ᵐ[volume]
        fun x ↦ V x * diagTrace (twoPointNFunctionOfDensity a) x
          ‖(toFractionalMusielakSobolevCLM hV₁ u) x‖ := by
      have hc : ⇑(toFractionalMusielakSobolevCLM hV₁ u) =ᵐ[volume] ⇑u := by
        simpa [Measure.restrict_univ] using coeFn_toFractionalMusielakSobolevCLM hV₁ u
      filter_upwards [hc] with x hx
      rw [hx]; rfl
    have hi_vol : Integrable
        (fun x ↦ weightedDiagNFunction V (twoPointNFunctionOfDensity a) x ‖u x‖) volume := by
      simpa [Measure.restrict_univ, WeightedFractionalMusielakSobolev.coeFn_def] using hi
    exact hi_vol.congr hae
  · intro hint
    have hint_r : Integrable
        (fun x ↦ weightedDiagNFunction V (twoPointNFunctionOfDensity a) x ‖w x‖)
        (volume.restrict Set.univ) := by
      simpa [Measure.restrict_univ, weightedDiagNFunction] using hint
    have hmemV : MemGenMusielakOrlicz (weightedDiagNFunction V (twoPointNFunctionOfDensity a))
        w (volume.restrict Set.univ) :=
      MemGenMusielakOrlicz.of_integrable hVG.out w.aestronglyMeasurable hint_r
    let u_orb := hmemV.toMusielakOrliczSpace w
    have hu_coe : ⇑u_orb =ᵐ[volume.restrict Set.univ] ⇑w :=
      MusielakOrliczSpace.coeFn_toMusielakOrliczSpace hmemV
    let u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V :=
      ⟨u_orb, w.memGenMusielakOrlicz_fracDiffQuot.congr_ae (fracDiffQuot_congr_ae s hu_coe.symm)⟩
    refine ⟨u, FractionalMusielakSobolev.ext ?_⟩
    exact (coeFn_toFractionalMusielakSobolevCLM hV₁ u).trans hu_coe

/-! ### 3. Auxiliary lemmas: `Lemma \ref{lem33}`, `Lemma \ref{Aux1}`, `Lemma \ref{lem4}` -/

/-- `Lemma \ref{lem33}` (`main.tex:816-823`): Simonenko bounds between `‖u‖_{(\mathbb{E})}`
and the weighted modular integral `∫_{\mathbb{R}^d} V(x) \widehat{G}_x(u(x)) dx`. -/
theorem lem33 {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hV₁ : AssumesV1 V V₀)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    (u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) :
    simonenkoLower gMinus gPlus u.weightedSubspaceNorm ≤
      (∫ x, V x * diagTrace (twoPointNFunctionOfDensity a) x ‖u x‖ ∂volume) ∧
    (∫ x, V x * diagTrace (twoPointNFunctionOfDensity a) x ‖u x‖ ∂volume) ≤
      simonenkoUpper gMinus gPlus u.weightedSubspaceNorm := by
  have hscV := hasUniformScalingBounds_weightedDiag h hV₁
  have heq : (∫ x, V x * diagTrace (twoPointNFunctionOfDensity a) x ‖u x‖ ∂volume) =
      musielakIntegral (weightedDiagNFunction V (twoPointNFunctionOfDensity a))
        u.toWeightedOrlicz (volume.restrict Set.univ) := by
    rw [musielakIntegral_def, setIntegral_univ]; rfl
  rw [heq, WeightedFractionalMusielakSobolev.weightedSubspaceNorm_def]
  exact ⟨MusielakOrliczSpace.simonenkoLower_norm_le_musielakIntegral h.hg_pos h.hg_le hscV
      u.toWeightedOrlicz,
    MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm h.hg_pos h.hg_le hscV
      u.toWeightedOrlicz⟩

/-- `Lemma \ref{Aux1}` (repaired, `main.tex:847-855`): if `\Phi_{x,y}` satisfies `(\mathcal{B}_f)`
on an open set `Ω ⊆ ℝ^d` and its diagonal density satisfies `AssumesCA Ω (diagTrace a_Φ) ℓ^- ℓ^+`,
then `\widetilde{\widehat{\Phi}}_x` satisfies `(1)` uniform unit bounds `C₅ ≤ · ≤ C₆` on `Ω` and
`(2)` uniform scaling bounds with swapped conjugate exponents
`(ℓ^+ / (ℓ^+ - 1), ℓ^- / (ℓ^- - 1))`. -/
theorem lemAux1_repaired {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {a_Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ℓMinus ℓPlus C₁ C₂ : ℝ}
    (hca : AssumesCA Ω (diagTrace a_Φ) ℓMinus ℓPlus)
    (hbf : AssumesBf Ω (twoPointNFunctionOfDensity a_Φ) C₁ C₂) :
    (∃ C₅ C₆ : ℝ, 0 < C₅ ∧ C₅ ≤ C₆ ∧
      UniformUnitBoundsOn Ω
        (genComplement (diagTrace (twoPointNFunctionOfDensity a_Φ))) C₅ C₆) ∧
    HasUniformScalingBoundsOn Ω
      (genComplement (diagTrace (twoPointNFunctionOfDensity a_Φ)))
      (ℓPlus / (ℓPlus - 1)) (ℓMinus / (ℓMinus - 1)) := by
  classical
  obtain ⟨hℓ1, hℓm, hmeas, ha_on⟩ := hca
  obtain ⟨hC₁, hC₁₂, hbf_bd⟩ := assumesBf_iff.1 hbf
  let b_ext : EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
    fun x t ↦ if x ∈ Ω then diagTrace a_Φ x t else C₁ * ℓMinus * t ^ (ℓMinus - 2)
  have hcpos : 0 < C₁ * ℓMinus := mul_pos hC₁ (zero_lt_one.trans hℓ1)
  have hb_dens : IsGenNFunctionDensity b_ext := by
    refine isGenNFunctionDensity_iff.2 ⟨fun t ht ↦
      Measurable.ite hΩ.measurableSet (hmeas t ht) measurable_const, fun x ↦ ?_⟩
    by_cases hx : x ∈ Ω
    · have hfn : b_ext x = diagTrace a_Φ x := funext fun t ↦ by simp [b_ext, hx]
      rw [hfn]
      exact ⟨(ha_on x hx).1, (ha_on x hx).2.1⟩
    · have hfn : b_ext x = fun t ↦ (C₁ * ℓMinus) * t ^ (ℓMinus - 2) :=
        funext fun t ↦ by simp [b_ext, hx, mul_assoc]
      rw [hfn]
      obtain ⟨hc, hp, hm0, hl0, hli⟩ :=
        isNFunctionDensity_iff.1 (isNFunctionDensity_rpow_sub_two hℓ1)
      refine ⟨isNFunctionDensity_iff.2 ⟨continuousOn_const.mul hc,
        fun t ht ↦ mul_pos hcpos (hp t ht), ?_, ?_, ?_⟩, ?_⟩
      · intro s₁ hs₁ s₂ hs₂ hle
        dsimp only
        calc s₁ * (C₁ * ℓMinus * s₁ ^ (ℓMinus - 2)) = C₁ * ℓMinus * (s₁ * s₁ ^ (ℓMinus - 2)) := by
              ring
          _ ≤ C₁ * ℓMinus * (s₂ * s₂ ^ (ℓMinus - 2)) :=
              mul_le_mul_of_nonneg_left (hm0 hs₁ hs₂ hle) hcpos.le
          _ = s₂ * (C₁ * ℓMinus * s₂ ^ (ℓMinus - 2)) := by ring
      · have hm : Tendsto (fun t ↦ C₁ * ℓMinus * (t * t ^ (ℓMinus - 2))) (𝓝[>] 0) (𝓝 0) := by
          simpa [mul_zero] using hl0.const_mul (C₁ * ℓMinus)
        exact hm.congr fun t ↦ by ring
      · exact (Tendsto.const_mul_atTop hcpos hli).congr fun t ↦ by ring
      · intro s₁ hs₁ s₂ hs₂ hlt
        dsimp only
        have h1 : ∀ u > (0 : ℝ), u * (C₁ * ℓMinus * u ^ (ℓMinus - 2)) =
            C₁ * ℓMinus * u ^ (ℓMinus - 1) := fun u hu ↦ by
          calc u * (C₁ * ℓMinus * u ^ (ℓMinus - 2)) = C₁ * ℓMinus * (u ^ (ℓMinus - 2) * u) := by
                ring
            _ = C₁ * ℓMinus * u ^ (ℓMinus - 1) := by
                rw [← Real.rpow_add_one hu.ne']; ring_nf
        rw [h1 s₁ hs₁, h1 s₂ hs₂]
        exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hs₁.out.le hlt (sub_pos.2 hℓ1)) hcpos
  have hb_gen : IsGenNFunction (genNFunctionOfDensity b_ext) := hb_dens.isGenNFunction
  have hb_eq_on : ∀ x ∈ Ω, genNFunctionOfDensity b_ext x =
      diagTrace (twoPointNFunctionOfDensity a_Φ) x := fun x hx ↦ by
    ext t
    have hfn : b_ext x = diagTrace a_Φ x := funext fun τ ↦ by simp [b_ext, hx]
    rw [genNFunctionOfDensity_apply, hfn]; rfl
  have hb_sc : HasUniformScalingBoundsOn Ω (genNFunctionOfDensity b_ext) ℓMinus ℓPlus := by
    have hsc0 := hasScalingBounds_of_assumesCA ⟨hℓ1, hℓm, hmeas, ha_on⟩
    intro x hx
    rw [hb_eq_on x hx]
    exact hsc0 x hx
  have hb_unit : UniformUnitBoundsOn Ω (genNFunctionOfDensity b_ext) C₁ C₂ := by
    refine uniformUnitBoundsOn_iff.2 ⟨hC₁, hC₁₂, fun x hx ↦ ?_⟩
    rw [hb_eq_on x hx]
    exact hbf_bd x hx x hx
  have hcomp_unit := hb_sc.genComplement_unitBounds hb_gen hℓ1 hℓm hb_unit
  have hcomp_sc := hb_sc.genComplement hb_gen hℓ1 hℓm
  have hcomp_eq : ∀ x ∈ Ω, genComplement (genNFunctionOfDensity b_ext) x =
      genComplement (diagTrace (twoPointNFunctionOfDensity a_Φ)) x := fun x hx ↦ by
    ext t; rw [genComplement_apply, genComplement_apply, hb_eq_on x hx]
  refine ⟨⟨_, _, hcomp_unit.1, hcomp_unit.2.1,
    uniformUnitBoundsOn_iff.2 ⟨hcomp_unit.1, hcomp_unit.2.1, fun x hx ↦ ?_⟩⟩, fun x hx ↦ ?_⟩
  · rw [← hcomp_eq x hx]; exact hcomp_unit.2.2 x hx
  · rw [← hcomp_eq x hx]; exact hcomp_sc x hx

/-- `Lemma \ref{lem4}` (`main.tex:877-883, 894`): two-sided Luxemburg norm bounds for the
characteristic function `\chi_B` of a finite-measure subset `B ⊆ Ω`. -/
theorem lem4 {d : ℕ} {Ω B : Set (EuclideanSpace ℝ (Fin d))}
    (hB_sub : B ⊆ Ω) (hB_meas : MeasurableSet B)
    (hB_pos : 0 < volume B) (hB_fin : volume B < ∞)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ℓMinus ℓPlus C₁ C₂ : ℝ} (hℓ1 : 1 < ℓMinus) (hℓm : ℓMinus ≤ ℓPlus)
    (hbf : UniformUnitBoundsOn Ω (diagTrace Φ) C₁ C₂)
    (hsc : HasUniformScalingBoundsOn Set.univ (diagTrace Φ) ℓMinus ℓPlus)
    [hΦ : Fact (IsGenNFunction (diagTrace Φ))] :
    let hμB : (volume.restrict Ω) B ≠ ∞ := by
      rw [Measure.restrict_apply hB_meas, Set.inter_eq_self_of_subset_left hB_sub]
      exact hB_fin.ne
    let χB : MusielakOrliczSpace ℝ (diagTrace Φ) (volume.restrict Ω) :=
      MusielakOrliczSpace.indicatorConstOfBdd hB_meas hμB (1 : ℝ)
        ⟨C₂, fun x hx ↦ by rw [norm_one]; exact (hbf.2.2 x (hB_sub hx)).2⟩
    min ((C₁ * volume.real B) ^ (1 / ℓMinus)) ((C₁ * volume.real B) ^ (1 / ℓPlus)) ≤ ‖χB‖ ∧
      ‖χB‖ ≤ max ((C₂ * volume.real B) ^ (1 / ℓMinus)) ((C₂ * volume.real B) ^ (1 / ℓPlus)) := by
  intro hμB χB
  have hℓ0 : 0 < ℓMinus := zero_lt_one.trans hℓ1
  have hm0 : 0 < ℓPlus := hℓ0.trans_le hℓm
  have hC₁ : 0 < C₁ := hbf.1
  have hC₂ : 0 < C₂ := hC₁.trans_le hbf.2.1
  have hvol_pos : 0 < volume.real B := ENNReal.toReal_pos hB_pos.ne' hB_fin.ne
  have hμB_eq : (volume.restrict Ω) B = volume B := by
    rw [Measure.restrict_apply hB_meas, Set.inter_eq_self_of_subset_left hB_sub]
  have hχ_coe := MusielakOrliczSpace.coeFn_indicatorConstOfBdd (Φ := diagTrace Φ)
    hB_meas hμB (1 : ℝ) ⟨C₂, fun x hx ↦ by rw [norm_one]; exact (hbf.2.2 x (hB_sub hx)).2⟩
  have hJ_sandwich : C₁ * volume.real B ≤ musielakIntegral (diagTrace Φ) χB (volume.restrict Ω) ∧
      musielakIntegral (diagTrace Φ) χB (volume.restrict Ω) ≤ C₂ * volume.real B := by
    rw [musielakIntegral_congr_ae hχ_coe, musielakIntegral_def]
    have hpt_eq : (fun x ↦ diagTrace Φ x ‖B.indicator (fun _ ↦ (1 : ℝ)) x‖) =
        B.indicator (fun x ↦ diagTrace Φ x 1) := by
      ext x
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, norm_one]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero,
          (hΦ.out.isNFunction x).map_zero]
    rw [hpt_eq, integral_indicator hB_meas]
    have hint_on : IntegrableOn (fun x ↦ diagTrace Φ x 1) B (volume.restrict Ω) :=
      IntegrableOn.of_bound (by rw [hμB_eq]; exact hB_fin)
        (hΦ.out.measurable_eval 1).aestronglyMeasurable C₂
        (ae_restrict_of_forall_mem hB_meas fun x hx ↦ by
          rw [Real.norm_of_nonneg ((hΦ.out.isNFunction x).nonneg 1)]
          exact (hbf.2.2 x (hB_sub hx)).2)
    have hconst_int : ∀ c : ℝ, IntegrableOn (fun _ ↦ c) B (volume.restrict Ω) := fun c ↦
      integrableOn_const (by rw [hμB_eq]; exact hB_fin.ne)
    have hlo := setIntegral_mono_on (hconst_int C₁) hint_on hB_meas fun x hx ↦
      (hbf.2.2 x (hB_sub hx)).1
    have hhi := setIntegral_mono_on hint_on (hconst_int C₂) hB_meas fun x hx ↦
      (hbf.2.2 x (hB_sub hx)).2
    have hreal_eq : (volume.restrict Ω).real B = volume.real B :=
      congrArg ENNReal.toReal hμB_eq
    simp only [setIntegral_const, smul_eq_mul, hreal_eq] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  have hsim_lo := MusielakOrliczSpace.simonenkoLower_norm_le_musielakIntegral hℓ0 hℓm hsc χB
  have hsim_hi := MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm hℓ0 hℓm hsc χB
  have hnorm_pos : 0 < ‖χB‖ := by
    by_contra hle; push Not at hle
    have hz : ‖χB‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [hz, simonenkoUpper_of_le_one hℓ0 hℓm le_rfl zero_le_one, Real.zero_rpow hℓ0.ne'] at hsim_hi
    linarith [mul_pos hC₁ hvol_pos, hJ_sandwich.1]
  refine ⟨?_, ?_⟩
  · rcases le_or_gt ‖χB‖ 1 with h1 | h1
    · rw [simonenkoUpper_of_le_one hℓ0 hℓm hnorm_pos.le h1] at hsim_hi
      have hle := hJ_sandwich.1.trans hsim_hi
      have hr := Real.rpow_le_rpow (by positivity) hle (one_div_pos.2 hℓ0).le
      rw [← Real.rpow_mul hnorm_pos.le, mul_one_div_cancel hℓ0.ne', Real.rpow_one] at hr
      exact (min_le_left _ _).trans hr
    · rw [simonenkoUpper_of_one_le hℓm h1.le] at hsim_hi
      have hle := hJ_sandwich.1.trans hsim_hi
      have hr := Real.rpow_le_rpow (by positivity) hle (one_div_pos.2 hm0).le
      rw [← Real.rpow_mul hnorm_pos.le, mul_one_div_cancel hm0.ne', Real.rpow_one] at hr
      exact (min_le_right _ _).trans hr
  · rcases le_or_gt ‖χB‖ 1 with h1 | h1
    · rw [simonenkoLower_of_le_one hℓ0 hℓm hnorm_pos.le h1] at hsim_lo
      have hle := hsim_lo.trans hJ_sandwich.2
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hnorm_pos.le _) hle (one_div_pos.2 hm0).le
      rw [← Real.rpow_mul hnorm_pos.le, mul_one_div_cancel hm0.ne', Real.rpow_one] at hr
      exact hr.trans (le_max_right _ _)
    · rw [simonenkoLower_of_one_le hℓm h1.le] at hsim_lo
      have hle := hsim_lo.trans hJ_sandwich.2
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hnorm_pos.le _) hle (one_div_pos.2 hℓ0).le
      rw [← Real.rpow_mul hnorm_pos.le, mul_one_div_cancel hℓ0.ne', Real.rpow_one] at hr
      exact hr.trans (le_max_left _ _)


end
end
end Papers.arxiv_2302_09073
