/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Murmann, Marcel Schmidt, "Harris'
   criterion and Hardy inequalites on graphs", arXiv:2303.07092,
   https://arxiv.org/abs/2303.07092v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07092.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import TauCeti.Analysis.Convex.Uniform.Basic
public import TauCeti.MeasureTheory.Function.Lp.UniformConvex

import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Topology.Instances.ENNReal

/-!
# Discrete Sobolev Spaces $H^{1,p}(X, m)$ and $H_0^{1,p}(X, m)$

Formalizes contraction inequalities (Lemma 3.1), pointwise lower semicontinuity of $\mathcal{Q}$
(Lemma 3.2), the isometric embedding $H^{1,p}(X, m) \hookrightarrow L^p(X \cup E, \mu)$, and the
Banach, uniform convexity, and reflexivity properties of $H^{1,p}(X, m)$ and $H_0^{1,p}(X, m)$
(Proposition 3.3) from Sections 2 and 3 of *Harris' criterion and Hardy inequalities on graphs*
(`arXiv:2303.07092`).

## Main declarations

* `Papers.arxiv_2303_07092.pEnergyENN_comp_le_of_lipschitzWith`, `pEnergyENN_abs_le`,
  `pEnergy_abs_le`, `pEnergyENN_le_liminf`, `pEnergyENN_inf_rpow_le`, `pEnergy_inf_rpow_le`.
* `Papers.arxiv_2303_07092.SobolevIndex`, `EdgeIndex`, `sobolevMeasure`, `edgeMeasure`,
  `sobolevEmbedFun`, `edgeEmbedFun`, `eLpNorm_sobolevEmbedFun_rpow`, `memLp_sobolevEmbedFun_iff`,
  `eLpNorm_edgeEmbedFun`, `memLp_edgeEmbedFun_iff`.
* `Papers.arxiv_2303_07092.InH1p`, `H1p`, `H1p.norm_rpow_eq`, `H1p.instCompleteSpace`,
  `H1p.uniformConvexSpace`, `H1p.surjective_inclusionInDoubleDual`, `CcSubmodule`, `H01p`,
  `H01p.instCompleteSpace`, `H01p.uniformConvexSpace`, `H01p.surjective_inclusionInDoubleDual`,
  `InH01p`, `inH01p_iff_mem_H01p`, `inH01p_of_finite_support`.

## Source correspondence

* Section 2 (lines 311–320) and Section 3 (lines 530–586): Lemmas 3.1, 3.2, Proposition 3.3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2303_07092

private lemma tsum_ofReal_lt_top_iff' {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑' x, ENNReal.ofReal (f x)) < ⊤ ↔ Summable f := by
  have hcoe : (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ ((Real.toNNReal (f x) : ℝ≥0) : ℝ≥0∞) :=
    rfl
  rw [hcoe, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  simp_rw [Real.coe_toNNReal _ (hf _)]

private lemma lipschitzWith_abs : LipschitzWith 1 (abs : ℝ → ℝ) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa [Real.dist_eq] using abs_abs_sub_abs_le a b

private lemma add_le_two_mul_max' (a b : ℝ) : a + b ≤ 2 * max a b := by
  linarith [le_max_left a b, le_max_right a b]

private lemma tsum_liminf_le_liminf_tsum' {ι : Type*} (g : ℕ → ι → ℝ≥0∞) :
    ∑' i, Filter.liminf (fun n ↦ g n i) atTop ≤ Filter.liminf (fun n ↦ ∑' i, g n i) atTop := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  calc ∑ i ∈ s, Filter.liminf (fun n ↦ g n i) atTop
      ≤ Filter.liminf (fun n ↦ ∑ i ∈ s, g n i) atTop :=
        ENNReal.sum_liminf_le_liminf_sum s (fun i n ↦ g n i)
    _ ≤ Filter.liminf (fun n ↦ ∑' i, g n i) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall fun _ ↦ sum_le_tsum s)

section ContractionAndLSC

variable {X : Type*}

/-! ### Contraction properties (Lemma 3.1) and pointwise lower semicontinuity (Lemma 3.2) -/

/-- Lemma 3.1 (first part): `Q(C ∘ f) ≤ L^p Q(f)` for an `L`-Lipschitz map `C : ℝ → ℝ`. -/
lemma pEnergyENN_comp_le_of_lipschitzWith (G : WeightedGraph X) {p : ℝ} (hp : 0 ≤ p)
    {L : ℝ≥0} {C : ℝ → ℝ} (hC : LipschitzWith L C) (f : X → ℝ) :
    pEnergyENN G p (C ∘ f) ≤ ENNReal.ofReal ((L : ℝ) ^ p) * pEnergyENN G p f := by
  rw [pEnergyENN_def, pEnergyENN_def, mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun xy ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg L.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlip : |C (f xy.1) - C (f xy.2)| ≤ (L : ℝ) * |f xy.1 - f xy.2| := by
    simpa [Real.dist_eq] using hC.dist_le_mul (f xy.1) (f xy.2)
  have hrpow : |C (f xy.1) - C (f xy.2)| ^ p ≤ ((L : ℝ) * |f xy.1 - f xy.2|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) hlip hp
  rw [Real.mul_rpow L.coe_nonneg (abs_nonneg _)] at hrpow
  calc G.b xy.1 xy.2 * |C (f xy.1) - C (f xy.2)| ^ p
      ≤ G.b xy.1 xy.2 * ((L : ℝ) ^ p * |f xy.1 - f xy.2| ^ p) :=
        mul_le_mul_of_nonneg_left hrpow (G.b_nonneg _ _)
    _ = (L : ℝ) ^ p * (G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p) := by ring

lemma pEnergy_comp_le_of_lipschitzWith (G : WeightedGraph X) {p : ℝ} (hp : 0 ≤ p)
    {L : ℝ≥0} {C : ℝ → ℝ} (hC : LipschitzWith L C) {f : X → ℝ} (hf : HasFiniteEnergy G p f) :
    pEnergy G p (C ∘ f) ≤ (L : ℝ) ^ p * pEnergy G p f := by
  have hENN := pEnergyENN_comp_le_of_lipschitzWith G hp hC f
  rw [hasFiniteEnergy_def] at hf
  have htop : ENNReal.ofReal ((L : ℝ) ^ p) * pEnergyENN G p f ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne
  calc pEnergy G p (C ∘ f)
      ≤ (ENNReal.ofReal ((L : ℝ) ^ p) * pEnergyENN G p f).toReal := ENNReal.toReal_mono htop hENN
    _ = (L : ℝ) ^ p * pEnergy G p f := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg L.coe_nonneg _),
          pEnergy_def]

lemma hasFiniteEnergy_comp_of_lipschitzWith (G : WeightedGraph X) {p : ℝ} (hp : 0 ≤ p)
    {L : ℝ≥0} {C : ℝ → ℝ} (hC : LipschitzWith L C) {f : X → ℝ} (hf : HasFiniteEnergy G p f) :
    HasFiniteEnergy G p (C ∘ f) := by
  rw [hasFiniteEnergy_def] at hf ⊢
  exact lt_of_le_of_lt (pEnergyENN_comp_le_of_lipschitzWith G hp hC f)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

/-- Lemma 3.1 (second part, extended form): `Q(|f|) ≤ Q(f)`. -/
lemma pEnergyENN_abs_le (G : WeightedGraph X) {p : ℝ} (hp : 0 ≤ p) (f : X → ℝ) :
    pEnergyENN G p (fun x ↦ |f x|) ≤ pEnergyENN G p f := by
  simpa [Function.comp_def] using pEnergyENN_comp_le_of_lipschitzWith G hp lipschitzWith_abs f

/-- Lemma 3.1 (second part, real form): `Q(|f|) ≤ Q(f)` for `f` of finite energy. -/
lemma pEnergy_abs_le (G : WeightedGraph X) {p : ℝ} (hp : 0 ≤ p) {f : X → ℝ}
    (hf : HasFiniteEnergy G p f) :
    pEnergy G p (fun x ↦ |f x|) ≤ pEnergy G p f := by
  simpa [Function.comp_def] using pEnergy_comp_le_of_lipschitzWith G hp lipschitzWith_abs hf

lemma hasFiniteEnergy_add (G : WeightedGraph X) {p : ℝ} (hp : 1 ≤ p) {f g : X → ℝ}
    (hf : HasFiniteEnergy G p f) (hg : HasFiniteEnergy G p g) :
    HasFiniteEnergy G p (f + g) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [hasFiniteEnergy_iff_summable G hp0] at hf hg ⊢
  refine Summable.of_nonneg_of_le
    (fun xy ↦ mul_nonneg (G.b_nonneg _ _) (Real.rpow_nonneg (abs_nonneg _) _))
    (fun xy ↦ ?_) ((hf.mul_left (2 ^ p)).add (hg.mul_left (2 ^ p)))
  have htri : |(f + g) xy.1 - (f + g) xy.2| ≤ |f xy.1 - f xy.2| + |g xy.1 - g xy.2| := by
    calc |(f xy.1 + g xy.1) - (f xy.2 + g xy.2)|
        = |(f xy.1 - f xy.2) + (g xy.1 - g xy.2)| := by ring_nf
      _ ≤ |f xy.1 - f xy.2| + |g xy.1 - g xy.2| := abs_add_le _ _
  have hpow : |(f + g) xy.1 - (f + g) xy.2| ^ p ≤
      (2 * max |f xy.1 - f xy.2| |g xy.1 - g xy.2|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) (htri.trans (add_le_two_mul_max' _ _)) hp0.le
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _))] at hpow
  have hmax : max |f xy.1 - f xy.2| |g xy.1 - g xy.2| ^ p ≤
      |f xy.1 - f xy.2| ^ p + |g xy.1 - g xy.2| ^ p := by
    rcases le_total |f xy.1 - f xy.2| |g xy.1 - g xy.2| with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  calc G.b xy.1 xy.2 * |(f + g) xy.1 - (f + g) xy.2| ^ p
      ≤ G.b xy.1 xy.2 * (2 ^ p * (|f xy.1 - f xy.2| ^ p + |g xy.1 - g xy.2| ^ p)) :=
        mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_left hmax
          (Real.rpow_nonneg zero_le_two _))) (G.b_nonneg _ _)
    _ = 2 ^ p * (G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p) +
          2 ^ p * (G.b xy.1 xy.2 * |g xy.1 - g xy.2| ^ p) := by ring

lemma hasFiniteEnergy_smul (G : WeightedGraph X) {p : ℝ} (hp : 0 < p) (c : ℝ) {f : X → ℝ}
    (hf : HasFiniteEnergy G p f) : HasFiniteEnergy G p (c • f) := by
  rw [hasFiniteEnergy_iff_summable G hp] at hf ⊢
  have heq : (fun xy : X × X ↦ G.b xy.1 xy.2 * |(c • f) xy.1 - (c • f) xy.2| ^ p) =
      fun xy : X × X ↦ |c| ^ p * (G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p) := by
    ext xy
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
      Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
    ring
  rw [heq]
  exact hf.mul_left _

lemma hasFiniteEnergy_neg (G : WeightedGraph X) {p : ℝ} (hp : 0 < p) {f : X → ℝ}
    (hf : HasFiniteEnergy G p f) : HasFiniteEnergy G p (-f) := by
  simpa using hasFiniteEnergy_smul G hp (-1) hf

lemma hasFiniteEnergy_sub (G : WeightedGraph X) {p : ℝ} (hp : 1 ≤ p) {f g : X → ℝ}
    (hf : HasFiniteEnergy G p f) (hg : HasFiniteEnergy G p g) :
    HasFiniteEnergy G p (f - g) := by
  rw [sub_eq_add_neg]
  exact hasFiniteEnergy_add G hp hf (hasFiniteEnergy_neg G (lt_of_lt_of_le zero_lt_one hp) hg)

/-- Lemma 3.2: `pEnergyENN` is lower semicontinuous with respect to pointwise convergence. -/
lemma pEnergyENN_le_liminf (G : WeightedGraph X) {p : ℝ} (hp : 0 < p)
    {fSeq : ℕ → X → ℝ} {f : X → ℝ} (htend : ∀ x, Tendsto (fun n ↦ fSeq n x) atTop (𝓝 (f x))) :
    pEnergyENN G p f ≤ Filter.liminf (fun n ↦ pEnergyENN G p (fSeq n)) atTop := by
  rw [pEnergyENN_def]
  have hterm : ∀ xy : X × X, ENNReal.ofReal (G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p) ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal (G.b xy.1 xy.2 * |fSeq n xy.1 - fSeq n xy.2| ^ p))
        atTop := fun xy ↦ by
    have hlim : Tendsto (fun n ↦ ENNReal.ofReal (G.b xy.1 xy.2 * |fSeq n xy.1 - fSeq n xy.2| ^ p))
        atTop (𝓝 (ENNReal.ofReal (G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      refine Tendsto.const_mul _ ?_
      have hdiff : Tendsto (fun n ↦ |fSeq n xy.1 - fSeq n xy.2|) atTop (𝓝 |f xy.1 - f xy.2|) :=
        ((htend xy.1).sub (htend xy.2)).abs
      exact (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hdiff
    exact hlim.liminf_eq.symm.le
  have hsum : ∑' xy : X × X, ENNReal.ofReal (G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p) ≤
      Filter.liminf (fun n ↦ ∑' xy : X × X,
        ENNReal.ofReal (G.b xy.1 xy.2 * |fSeq n xy.1 - fSeq n xy.2| ^ p)) atTop := by
    calc ∑' xy : X × X, ENNReal.ofReal (G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p)
        ≤ ∑' xy : X × X, Filter.liminf (fun n ↦
            ENNReal.ofReal (G.b xy.1 xy.2 * |fSeq n xy.1 - fSeq n xy.2| ^ p)) atTop :=
          tsum_le_tsum hterm
      _ ≤ Filter.liminf (fun n ↦ ∑' xy : X × X,
            ENNReal.ofReal (G.b xy.1 xy.2 * |fSeq n xy.1 - fSeq n xy.2| ^ p)) atTop :=
          tsum_liminf_le_liminf_tsum' _
  have ha_top : (ENNReal.ofReal p)⁻¹ ≠ ⊤ := by
    rw [ne_eq, ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero]
    exact not_le.mpr hp
  calc (ENNReal.ofReal p)⁻¹ *
        ∑' xy : X × X, ENNReal.ofReal (G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p)
      ≤ (ENNReal.ofReal p)⁻¹ * Filter.liminf (fun n ↦ ∑' xy : X × X,
          ENNReal.ofReal (G.b xy.1 xy.2 * |fSeq n xy.1 - fSeq n xy.2| ^ p)) atTop :=
        mul_le_mul_right hsum _
    _ = Filter.liminf (fun n ↦ pEnergyENN G p (fSeq n)) atTop := by
        simpa only [pEnergyENN_def] using
          (ENNReal.liminf_const_mul_of_ne_top (u := fun n ↦ ∑' xy : X × X,
            ENNReal.ofReal (G.b xy.1 xy.2 * |fSeq n xy.1 - fSeq n xy.2| ^ p))
            ha_top).symm

end ContractionAndLSC

/-! ### Isometric $L^p$ model for $H^{1,p}(X, m)$ and $\mathcal{D}$ -/

section LpEmbedding

variable {X : Type*}

/-- Index type `X ⊔ E` for the isometric embedding of `H^{1,p}(X, m)` into `L^p(X ∪ E, μ)`. -/
structure SobolevIndex (G : WeightedGraph X) where
  /-- Underlying vertex or directed edge. -/
  toSum : X ⊕ {e : X × X // G.Adj e.1 e.2}

@[instance_reducible]
def sobolevMeasurableSpace (G : WeightedGraph X) : MeasurableSpace (SobolevIndex G) := ⊤

attribute [instance] sobolevMeasurableSpace

lemma sobolevDiscreteMeasurableSpace (G : WeightedGraph X) :
    DiscreteMeasurableSpace (SobolevIndex G) :=
  ⟨fun _ ↦ trivial⟩

attribute [instance] sobolevDiscreteMeasurableSpace

/-- Directed edge index type `E = {(x, y) ∈ X × X | b(x, y) > 0}`. -/
structure EdgeIndex (G : WeightedGraph X) where
  /-- Underlying directed edge `(x, y)` with `0 < b x y`. -/
  toSubtype : {e : X × X // G.Adj e.1 e.2}

@[instance_reducible]
def edgeMeasurableSpace (G : WeightedGraph X) : MeasurableSpace (EdgeIndex G) := ⊤

attribute [instance] edgeMeasurableSpace

lemma edgeDiscreteMeasurableSpace (G : WeightedGraph X) :
    DiscreteMeasurableSpace (EdgeIndex G) :=
  ⟨fun _ ↦ trivial⟩

attribute [instance] edgeDiscreteMeasurableSpace

/-- Weight function `μ` on `X ⊔ E`: `m(x)` on vertices and `b(x, y) / p` on directed edges. -/
def sobolevWeight (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) : SobolevIndex G → ℝ≥0∞
  | ⟨.inl x⟩ => ENNReal.ofReal (m x)
  | ⟨.inr e⟩ => ENNReal.ofReal (G.b e.1.1 e.1.2 / p)

lemma sobolevWeight_inl (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) (x : X) :
    sobolevWeight G m p ⟨.inl x⟩ = ENNReal.ofReal (m x) :=
  rfl

lemma sobolevWeight_inr (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    (e : {e : X × X // G.Adj e.1 e.2}) :
    sobolevWeight G m p ⟨.inr e⟩ = ENNReal.ofReal (G.b e.1.1 e.1.2 / p) :=
  rfl

/-- Measure `μ = ∑_i w(i) δ_i` on `SobolevIndex G`. -/
def sobolevMeasure (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) : Measure (SobolevIndex G) :=
  Measure.sum fun i ↦ sobolevWeight G m p i • Measure.dirac i

lemma sobolevMeasure_def (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) :
    sobolevMeasure G m p = Measure.sum fun i ↦ sobolevWeight G m p i • Measure.dirac i :=
  rfl

/-- Edge-only weight `b(x, y) / p` on `EdgeIndex G`. -/
def edgeWeight (G : WeightedGraph X) (p : ℝ) (e : EdgeIndex G) : ℝ≥0∞ :=
  ENNReal.ofReal (G.b e.1.1.1 e.1.1.2 / p)

lemma edgeWeight_def (G : WeightedGraph X) (p : ℝ) (e : EdgeIndex G) :
    edgeWeight G p e = ENNReal.ofReal (G.b e.1.1.1 e.1.1.2 / p) :=
  rfl

/-- Edge-only measure `μ_E = ∑_e (b(e) / p) δ_e` on `EdgeIndex G` for the `Q`-seminorm. -/
def edgeMeasure (G : WeightedGraph X) (p : ℝ) : Measure (EdgeIndex G) :=
  Measure.sum fun e ↦ edgeWeight G p e • Measure.dirac e

lemma edgeMeasure_def (G : WeightedGraph X) (p : ℝ) :
    edgeMeasure G p = Measure.sum fun e ↦ edgeWeight G p e • Measure.dirac e :=
  rfl

/-- Map `ι(f)` sending `x ↦ f x` and `(x, y) ↦ f x - f y`. -/
def sobolevEmbedFun (G : WeightedGraph X) (f : X → ℝ) : SobolevIndex G → ℝ
  | ⟨.inl x⟩ => f x
  | ⟨.inr e⟩ => f e.1.1 - f e.1.2

lemma sobolevEmbedFun_inl (G : WeightedGraph X) (f : X → ℝ) (x : X) :
    sobolevEmbedFun G f ⟨.inl x⟩ = f x :=
  rfl

lemma sobolevEmbedFun_inr (G : WeightedGraph X) (f : X → ℝ) (e : {e : X × X // G.Adj e.1 e.2}) :
    sobolevEmbedFun G f ⟨.inr e⟩ = f e.1.1 - f e.1.2 :=
  rfl

/-- Edge difference map `e ↦ f e.1 - f e.2`. -/
def edgeEmbedFun (G : WeightedGraph X) (f : X → ℝ) (e : EdgeIndex G) : ℝ :=
  f e.1.1.1 - f e.1.1.2

lemma edgeEmbedFun_def (G : WeightedGraph X) (f : X → ℝ) (e : EdgeIndex G) :
    edgeEmbedFun G f e = f e.1.1.1 - f e.1.1.2 :=
  rfl

lemma sobolevWeight_pos (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 0 < p)
    (i : SobolevIndex G) : 0 < sobolevWeight G m p i := by
  rcases i with ⟨x | e⟩
  · exact ENNReal.ofReal_pos.mpr (hm x)
  · exact ENNReal.ofReal_pos.mpr (div_pos ((WeightedGraph.adj_def G e.1.1 e.1.2).mp e.2) hp)

lemma lintegral_sobolevMeasure (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    (g : SobolevIndex G → ℝ≥0∞) :
    ∫⁻ i, g i ∂(sobolevMeasure G m p) = ∑' i, sobolevWeight G m p i * g i := by
  rw [sobolevMeasure, lintegral_sum_measure]
  refine tsum_congr fun i ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

lemma lintegral_edgeMeasure (G : WeightedGraph X) (p : ℝ) (g : EdgeIndex G → ℝ≥0∞) :
    ∫⁻ e, g e ∂(edgeMeasure G p) = ∑' e, edgeWeight G p e * g e := by
  rw [edgeMeasure, lintegral_sum_measure]
  refine tsum_congr fun e ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

lemma sobolevMeasure_ae_eq_iff (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {p : ℝ} (hp : 0 < p) {g₁ g₂ : SobolevIndex G → ℝ} :
    g₁ =ᵐ[sobolevMeasure G m p] g₂ ↔ g₁ = g₂ := by
  constructor
  · intro h
    ext i
    by_contra hne
    have h0 : sobolevMeasure G m p {i} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hne) h
    have hpos : 0 < sobolevMeasure G m p {i} := by
      rw [sobolevMeasure, Measure.sum_apply _ (measurableSet_singleton i)]
      refine lt_of_lt_of_le (sobolevWeight_pos G hm hp i) ?_
      have hle := le_tsum (fun j ↦ (sobolevWeight G m p j • Measure.dirac j) {i}) i
      simpa using hle
    exact hpos.ne' h0
  · intro h
    subst h
    rfl

lemma eLpNorm_sobolevEmbedFun_rpow (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 ≤ m x)
    {p : ℝ} (hp : 0 < p) (f : X → ℝ) :
    eLpNorm (sobolevEmbedFun G f) (ENNReal.ofReal p) (sobolevMeasure G m p) ^ p =
      ellPEnergy m p f + pEnergyENN G p f := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable (sobolevEmbedFun G f) (sobolevMeasure G m p) :=
    (Measurable.of_discrete).stronglyMeasurable.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas, ENNReal.toReal_ofReal hp.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one, lintegral_sobolevMeasure]
  let eEquiv : SobolevIndex G ≃ X ⊕ {e : X × X // G.Adj e.1 e.2} :=
    ⟨SobolevIndex.toSum, SobolevIndex.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  have heq1 : (∑' i : SobolevIndex G,
      sobolevWeight G m p i * ‖sobolevEmbedFun G f i‖ₑ ^ p) =
      ∑' i : X ⊕ {e : X × X // G.Adj e.1 e.2}, match i with
        | .inl x => ENNReal.ofReal (|f x| ^ p * m x)
        | .inr e => ENNReal.ofReal (p⁻¹ * (G.b e.1.1 e.1.2 * |f e.1.1 - f e.1.2| ^ p)) := by
    rw [← eEquiv.tsum_eq]
    refine tsum_congr fun i ↦ ?_
    rcases i with x | e
    · dsimp only [eEquiv, Equiv.coe_fn_symm_mk]
      rw [sobolevWeight_inl, sobolevEmbedFun_inl, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ← ENNReal.ofReal_mul (hm x)]
      congr 1
      ring
    · dsimp only [eEquiv, Equiv.coe_fn_symm_mk]
      rw [sobolevWeight_inr, sobolevEmbedFun_inr, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
        ← ENNReal.ofReal_mul (div_nonneg (G.b_nonneg _ _) hp.le)]
      congr 1
      ring
  have hsum_split :
      (∑' i : X ⊕ {e : X × X // G.Adj e.1 e.2}, match i with
        | .inl x => ENNReal.ofReal (|f x| ^ p * m x)
        | .inr e => ENNReal.ofReal (p⁻¹ * (G.b e.1.1 e.1.2 * |f e.1.1 - f e.1.2| ^ p))) =
      (∑' x : X, ENNReal.ofReal (|f x| ^ p * m x)) +
      ∑' e : {e : X × X // G.Adj e.1 e.2},
        ENNReal.ofReal (p⁻¹ * (G.b e.1.1 e.1.2 * |f e.1.1 - f e.1.2| ^ p)) :=
    (CompleteLattice.summable (f := fun x ↦ ENNReal.ofReal (|f x| ^ p * m x))).tsum_sum
      (CompleteLattice.summable (f := fun e : {e : X × X // G.Adj e.1 e.2} ↦
        ENNReal.ofReal (p⁻¹ * (G.b e.1.1 e.1.2 * |f e.1.1 - f e.1.2| ^ p))))
  rw [heq1, hsum_split, ellPEnergy_def]
  congr 1
  rw [pEnergyENN_def, ← ENNReal.ofReal_inv_of_pos hp]
  rw [← (tsum_subtype_eq_of_support_subset (s := {xy : X × X | G.Adj xy.1 xy.2})
    (fun xy hxy ↦ by
      simp only [Function.mem_support, ne_eq] at hxy
      by_contra hnot
      exact hxy (by simp [G.b_eq_zero_of_not_adj hnot])))]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun e ↦ ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]

lemma memLp_sobolevEmbedFun_iff (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 ≤ m x)
    {p : ℝ} (hp : 0 < p) (f : X → ℝ) :
    MemLp (sobolevEmbedFun G f) (ENNReal.ofReal p) (sobolevMeasure G m p) ↔
      HasFiniteEnergy G p f ∧ MemEllP m p f := by
  have hpow : (eLpNorm (sobolevEmbedFun G f) (ENNReal.ofReal p) (sobolevMeasure G m p) < ⊤) ↔
      (eLpNorm (sobolevEmbedFun G f) (ENNReal.ofReal p) (sobolevMeasure G m p) ^ p < ⊤) := by
    constructor
    · intro h
      exact ENNReal.rpow_lt_top_of_nonneg hp.le h.ne
    · intro h
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos hp] at h
      exact lt_irrefl ⊤ h
  rw [memLp_iff, hpow, eLpNorm_sobolevEmbedFun_rpow G hm hp f, ENNReal.add_lt_top, and_comm,
    hasFiniteEnergy_def, memEllP_def]

lemma eLpNorm_edgeEmbedFun_rpow (G : WeightedGraph X) {p : ℝ} (hp : 0 < p) (f : X → ℝ) :
    eLpNorm (edgeEmbedFun G f) (ENNReal.ofReal p) (edgeMeasure G p) ^ p = pEnergyENN G p f := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable (edgeEmbedFun G f) (edgeMeasure G p) :=
    (Measurable.of_discrete).stronglyMeasurable.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas, ENNReal.toReal_ofReal hp.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one, lintegral_edgeMeasure]
  let eEquiv : EdgeIndex G ≃ {xy : X × X // G.Adj xy.1 xy.2} :=
    ⟨EdgeIndex.toSubtype, EdgeIndex.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  have heq : ∑' e : EdgeIndex G, edgeWeight G p e * ‖edgeEmbedFun G f e‖ₑ ^ p =
      ∑' e : {xy : X × X // G.Adj xy.1 xy.2},
        edgeWeight G p ⟨e⟩ * ‖edgeEmbedFun G f ⟨e⟩‖ₑ ^ p := by
    rw [← eEquiv.tsum_eq]
    refine tsum_congr fun ⟨e⟩ ↦ rfl
  rw [heq, pEnergyENN_def, ← ENNReal.ofReal_inv_of_pos hp]
  rw [← (tsum_subtype_eq_of_support_subset (s := {xy : X × X | G.Adj xy.1 xy.2})
    (fun xy hxy ↦ by
      simp only [Function.mem_support, ne_eq] at hxy
      by_contra hnot
      exact hxy (by simp [G.b_eq_zero_of_not_adj hnot])))]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun e ↦ ?_
  rw [edgeWeight_def, edgeEmbedFun_def, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
    ← ENNReal.ofReal_mul (div_nonneg (G.b_nonneg _ _) hp.le),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
  congr 1
  ring

lemma eLpNorm_edgeEmbedFun (G : WeightedGraph X) {p : ℝ} (hp : 0 < p) (f : X → ℝ) :
    eLpNorm (edgeEmbedFun G f) (ENNReal.ofReal p) (edgeMeasure G p) =
      pEnergyENN G p f ^ (1 / p) := by
  calc eLpNorm (edgeEmbedFun G f) (ENNReal.ofReal p) (edgeMeasure G p)
      = (eLpNorm (edgeEmbedFun G f) (ENNReal.ofReal p) (edgeMeasure G p) ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ = pEnergyENN G p f ^ (1 / p) := by rw [eLpNorm_edgeEmbedFun_rpow G hp f]

lemma memLp_edgeEmbedFun_iff (G : WeightedGraph X) {p : ℝ} (hp : 0 < p) (f : X → ℝ) :
    MemLp (edgeEmbedFun G f) (ENNReal.ofReal p) (edgeMeasure G p) ↔ HasFiniteEnergy G p f := by
  have hpow : (eLpNorm (edgeEmbedFun G f) (ENNReal.ofReal p) (edgeMeasure G p) < ⊤) ↔
      (eLpNorm (edgeEmbedFun G f) (ENNReal.ofReal p) (edgeMeasure G p) ^ p < ⊤) := by
    constructor
    · intro h
      exact ENNReal.rpow_lt_top_of_nonneg hp.le h.ne
    · intro h
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos hp] at h
      exact lt_irrefl ⊤ h
  rw [memLp_iff, hpow, eLpNorm_edgeEmbedFun_rpow G hp f, hasFiniteEnergy_def]

/-- Lemma 3.1 (third part, extended form): `Q(f ∧ g)^{1/p} ≤ Q(f)^{1/p} + Q(g)^{1/p}`. -/
lemma pEnergyENN_inf_rpow_le (G : WeightedGraph X) {p : ℝ} (hp : 1 ≤ p) (f g : X → ℝ) :
    pEnergyENN G p (fun x ↦ min (f x) (g x)) ^ (1 / p) ≤
      pEnergyENN G p f ^ (1 / p) + pEnergyENN G p g ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  by_cases hf : HasFiniteEnergy G p f
  · by_cases hg : HasFiniteEnergy G p g
    · let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
      have hsub : HasFiniteEnergy G p (f - g) := hasFiniteEnergy_sub G hp hf hg
      have habs : HasFiniteEnergy G p (fun x ↦ |f x - g x|) :=
        hasFiniteEnergy_comp_of_lipschitzWith G hp0.le lipschitzWith_abs hsub
      have hadd : HasFiniteEnergy G p (f + g) := hasFiniteEnergy_add G hp hf hg
      have hmin_eq : (fun x ↦ min (f x) (g x)) =
          (1 / 2 : ℝ) • ((f + g) - fun x ↦ |f x - g x|) := by
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply]
        have h1 := min_add_max (f x) (g x)
        have h2 := max_sub_min_eq_abs (f x) (g x)
        rw [abs_sub_comm] at h2
        linarith
      have hmin : HasFiniteEnergy G p (fun x ↦ min (f x) (g x)) := by
        rw [hmin_eq]
        exact hasFiniteEnergy_smul G hp0 _ (hasFiniteEnergy_sub G hp hadd habs)
      let toE := fun (u : X → ℝ) (hu : HasFiniteEnergy G p u) ↦
        ((memLp_edgeEmbedFun_iff G hp0 u).mpr hu).toLp (edgeEmbedFun G u)
      have hnorm : ∀ (u : X → ℝ) (hu : HasFiniteEnergy G p u),
          ‖toE u hu‖ = pEnergy G p u ^ (1 / p) := fun u hu ↦ by
        rw [Lp.norm_toLp, eLpNorm_edgeEmbedFun G hp0 u, ← ENNReal.toReal_rpow, pEnergy_def]
      have hEq : toE (fun x ↦ min (f x) (g x)) hmin =
          (1 / 2 : ℝ) • ((toE f hf + toE g hg) - toE (fun x ↦ |f x - g x|) habs) := by
        have hmem_f := (memLp_edgeEmbedFun_iff G hp0 f).mpr hf
        have hmem_g := (memLp_edgeEmbedFun_iff G hp0 g).mpr hg
        have hmem_abs := (memLp_edgeEmbedFun_iff G hp0 (fun x ↦ |f x - g x|)).mpr habs
        have hmem_min := (memLp_edgeEmbedFun_iff G hp0 (fun x ↦ min (f x) (g x))).mpr hmin
        dsimp only [toE]
        rw [← MemLp.toLp_add hmem_f hmem_g, ← MemLp.toLp_sub (hmem_f.add hmem_g) hmem_abs,
          ← MemLp.toLp_const_smul (1 / 2 : ℝ) ((hmem_f.add hmem_g).sub hmem_abs)]
        refine (MemLp.toLp_eq_toLp_iff hmem_min _).mpr (Filter.Eventually.of_forall fun e ↦ ?_)
        simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, edgeEmbedFun_def]
        have hx1 := min_add_max (f e.1.1.1) (g e.1.1.1)
        have hx2 := max_sub_min_eq_abs (f e.1.1.1) (g e.1.1.1)
        have hy1 := min_add_max (f e.1.1.2) (g e.1.1.2)
        have hy2 := max_sub_min_eq_abs (f e.1.1.2) (g e.1.1.2)
        rw [abs_sub_comm] at hx2 hy2
        linarith
      have hsub_norm : ‖toE (fun x ↦ |f x - g x|) habs‖ ≤ ‖toE f hf‖ + ‖toE g hg‖ := by
        rw [hnorm _ habs, hnorm _ hf, hnorm _ hg]
        have h1 : pEnergy G p (fun x ↦ |f x - g x|) ≤ pEnergy G p (f - g) :=
          pEnergy_abs_le G hp0.le hsub
        have h2 : pEnergy G p (f - g) ^ (1 / p) ≤ pEnergy G p f ^ (1 / p) +
            pEnergy G p g ^ (1 / p) := by
          have heq : toE (f - g) hsub = toE f hf - toE g hg := by
            have hmem_f := (memLp_edgeEmbedFun_iff G hp0 f).mpr hf
            have hmem_g := (memLp_edgeEmbedFun_iff G hp0 g).mpr hg
            have hmem_sub := (memLp_edgeEmbedFun_iff G hp0 (f - g)).mpr hsub
            dsimp only [toE]
            rw [← MemLp.toLp_sub hmem_f hmem_g]
            refine (MemLp.toLp_eq_toLp_iff hmem_sub _).mpr (Filter.Eventually.of_forall fun e ↦ ?_)
            simp only [Pi.sub_apply, edgeEmbedFun_def]
            ring
          calc pEnergy G p (f - g) ^ (1 / p)
              = ‖toE (f - g) hsub‖ := (hnorm _ hsub).symm
            _ = ‖toE f hf - toE g hg‖ := by rw [heq]
            _ ≤ ‖toE f hf‖ + ‖toE g hg‖ := norm_sub_le _ _
            _ = pEnergy G p f ^ (1 / p) + pEnergy G p g ^ (1 / p) := by rw [hnorm _ hf, hnorm _ hg]
        exact (Real.rpow_le_rpow (pEnergy_nonneg _ _ _) h1 (one_div_nonneg.mpr hp0.le)).trans h2
      have hreal : pEnergy G p (fun x ↦ min (f x) (g x)) ^ (1 / p) ≤
          pEnergy G p f ^ (1 / p) + pEnergy G p g ^ (1 / p) := by
        calc pEnergy G p (fun x ↦ min (f x) (g x)) ^ (1 / p)
            = ‖toE (fun x ↦ min (f x) (g x)) hmin‖ := (hnorm _ hmin).symm
          _ = ‖(1 / 2 : ℝ) • ((toE f hf + toE g hg) - toE (fun x ↦ |f x - g x|) habs)‖ := by
              rw [hEq]
          _ = (1 / 2 : ℝ) * ‖(toE f hf + toE g hg) - toE (fun x ↦ |f x - g x|) habs‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          _ ≤ (1 / 2 : ℝ) * (‖toE f hf + toE g hg‖ + ‖toE (fun x ↦ |f x - g x|) habs‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
          _ ≤ (1 / 2 : ℝ) * ((‖toE f hf‖ + ‖toE g hg‖) + (‖toE f hf‖ + ‖toE g hg‖)) :=
              mul_le_mul_of_nonneg_left (add_le_add (norm_add_le _ _) hsub_norm) (by positivity)
          _ = ‖toE f hf‖ + ‖toE g hg‖ := by ring
          _ = pEnergy G p f ^ (1 / p) + pEnergy G p g ^ (1 / p) := by rw [hnorm _ hf, hnorm _ hg]
      rw [hasFiniteEnergy_def] at hf hg hmin
      have hlt1 : pEnergyENN G p (fun x ↦ min (f x) (g x)) ^ (1 / p) ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) hmin.ne).ne
      have hlt2 : pEnergyENN G p f ^ (1 / p) + pEnergyENN G p g ^ (1 / p) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr
          ⟨(ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) hf.ne).ne,
           (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) hg.ne).ne⟩
      rw [← ENNReal.toReal_le_toReal hlt1 hlt2, ENNReal.toReal_add
        (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) hf.ne).ne
        (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) hg.ne).ne,
        ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
      simpa only [pEnergy_def] using hreal
    · rw [hasFiniteEnergy_def] at hg
      have htop : pEnergyENN G p g = ⊤ := top_le_iff.mp (not_lt.mp hg)
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0), add_top]
      exact le_top
  · rw [hasFiniteEnergy_def] at hf
    have htop : pEnergyENN G p f = ⊤ := top_le_iff.mp (not_lt.mp hf)
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0), top_add]
    exact le_top

lemma pEnergy_inf_rpow_le (G : WeightedGraph X) {p : ℝ} (hp : 1 ≤ p) {f g : X → ℝ}
    (hf : HasFiniteEnergy G p f) (hg : HasFiniteEnergy G p g) :
    pEnergy G p (fun x ↦ min (f x) (g x)) ^ (1 / p) ≤
      pEnergy G p f ^ (1 / p) + pEnergy G p g ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1p : 0 < 1 / p := one_div_pos.mpr hp0
  rw [hasFiniteEnergy_def] at hf hg
  have hmin : HasFiniteEnergy G p (fun x ↦ min (f x) (g x)) := by
    rw [hasFiniteEnergy_def]
    have h1 := pEnergyENN_inf_rpow_le G hp f g
    have htop : pEnergyENN G p f ^ (1 / p) + pEnergyENN G p g ^ (1 / p) < ⊤ :=
      ENNReal.add_lt_top.mpr
        ⟨ENNReal.rpow_lt_top_of_nonneg h1p.le hf.ne,
         ENNReal.rpow_lt_top_of_nonneg h1p.le hg.ne⟩
    have hlt := lt_of_le_of_lt h1 htop
    by_contra hnot
    have heq : pEnergyENN G p (fun x ↦ min (f x) (g x)) = ⊤ := top_le_iff.mp (not_lt.mp hnot)
    rw [heq, ENNReal.top_rpow_of_pos h1p] at hlt
    exact lt_irrefl ⊤ hlt
  have hENN := pEnergyENN_inf_rpow_le G hp f g
  rw [hasFiniteEnergy_def] at hmin
  rw [← ENNReal.toReal_le_toReal
      (ENNReal.rpow_lt_top_of_nonneg h1p.le hmin.ne).ne
      (ENNReal.add_ne_top.mpr
        ⟨(ENNReal.rpow_lt_top_of_nonneg h1p.le hf.ne).ne,
         (ENNReal.rpow_lt_top_of_nonneg h1p.le hg.ne).ne⟩),
    ENNReal.toReal_add
      (ENNReal.rpow_lt_top_of_nonneg h1p.le hf.ne).ne
      (ENNReal.rpow_lt_top_of_nonneg h1p.le hg.ne).ne,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hENN
  simpa only [pEnergy_def] using hENN

end LpEmbedding

/-! ### Discrete Sobolev spaces $H^{1,p}(X, m)$ and $H_0^{1,p}(X, m)$ -/

section SobolevSpaces

variable {X : Type*}

/-- Predicate `f ∈ H^{1,p}(X, m) = D ∩ ℓ^p(X, m)`. -/
def InH1p (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) (f : X → ℝ) : Prop :=
  HasFiniteEnergy G p f ∧ MemEllP m p f

lemma inH1p_def (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) (f : X → ℝ) :
    InH1p G m p f ↔ HasFiniteEnergy G p f ∧ MemEllP m p f :=
  Iff.rfl

/-- First-order discrete Sobolev space `H^{1,p}(X, m) = D ∩ ℓ^p(X, m)`. -/
@[ext]
structure H1p (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) where
  /-- Underlying vertex function `X → ℝ`. -/
  toFun : X → ℝ
  /-- Finite `p`-energy condition `f ∈ D`. -/
  hasFiniteEnergy : HasFiniteEnergy G p toFun
  /-- Finite `ℓ^p(X, m)` norm condition `f ∈ ℓ^p(X, m)`. -/
  memEllP : MemEllP m p toFun

namespace H1p

instance (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) : CoeFun (H1p G m p) (fun _ ↦ X → ℝ) :=
  ⟨H1p.toFun⟩

@[simp]
lemma coe_mk (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) (f : X → ℝ)
    (hf₁ : HasFiniteEnergy G p f) (hf₂ : MemEllP m p f) :
    ((⟨f, hf₁, hf₂⟩ : H1p G m p) : X → ℝ) = f :=
  rfl

lemma memEllP_add {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) {p : ℝ} (hp : 1 ≤ p) {f g : X → ℝ}
    (hf : MemEllP m p f) (hg : MemEllP m p g) : MemEllP m p (f + g) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hsum : ∀ {u}, (∀ x, 0 ≤ m x) → MemEllP m p u → Summable fun x ↦ |u x| ^ p * m x := by
    intro u hm0 hu
    rw [memEllP_def, ellPEnergy_def, tsum_ofReal_lt_top_iff' (fun x ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm0 x))] at hu
    exact hu
  have hf' := hsum hm hf
  have hg' := hsum hm hg
  rw [memEllP_def, ellPEnergy_def, tsum_ofReal_lt_top_iff' (fun x ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm x))]
  refine Summable.of_nonneg_of_le
    (fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm x)) (fun x ↦ ?_)
    ((hf'.mul_left (2 ^ p)).add (hg'.mul_left (2 ^ p)))
  have htri : |f x + g x| ≤ 2 * max |f x| |g x| :=
    (abs_add_le _ _).trans (add_le_two_mul_max' _ _)
  have hpow : |f x + g x| ^ p ≤ 2 ^ p * max |f x| |g x| ^ p := by
    simpa [Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _))] using
      Real.rpow_le_rpow (abs_nonneg _) htri hp0.le
  have hmax : max |f x| |g x| ^ p ≤ |f x| ^ p + |g x| ^ p := by
    rcases le_total |f x| |g x| with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  calc |(f + g) x| ^ p * m x
      ≤ (2 ^ p * (|f x| ^ p + |g x| ^ p)) * m x :=
        mul_le_mul_of_nonneg_right (hpow.trans (mul_le_mul_of_nonneg_left hmax
          (Real.rpow_nonneg zero_le_two _))) (hm x)
    _ = 2 ^ p * (|f x| ^ p * m x) + 2 ^ p * (|g x| ^ p * m x) := by ring

lemma memEllP_smul (m : X → ℝ) {p : ℝ} (_hp : 0 < p) (c : ℝ) {f : X → ℝ}
    (hf : MemEllP m p f) : MemEllP m p (c • f) := by
  have heq : ellPEnergy m p (c • f) = ENNReal.ofReal (|c| ^ p) * ellPEnergy m p f := by
    rw [ellPEnergy_def, ellPEnergy_def, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg c) _)]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
    ring
  rw [memEllP_def] at hf ⊢
  rw [heq]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

lemma memEllP_zero (m : X → ℝ) {p : ℝ} (hp : 0 < p) : MemEllP m p 0 := by
  simp [memEllP_def, ellPEnergy_def, Real.zero_rpow hp.ne']

lemma hasFiniteEnergy_zero (G : WeightedGraph X) {p : ℝ} (hp : 0 < p) :
    HasFiniteEnergy G p 0 := by
  simp [hasFiniteEnergy_def, pEnergyENN_def, Real.zero_rpow hp.ne']

lemma memEllP_of_finite_support (m : X → ℝ) {p : ℝ} (hp : 0 < p) {f : X → ℝ}
    (hf : Set.Finite (Function.support f)) : MemEllP m p f := by
  rw [memEllP_def, ellPEnergy_def]
  have hsub : Function.support (fun x ↦ ENNReal.ofReal (|f x| ^ p * m x)) ⊆ Function.support f := by
    intro x hx
    simp only [Function.mem_support, ne_eq] at hx ⊢
    intro h0
    apply hx
    simp [h0, Real.zero_rpow hp.ne']
  have hfin : Set.Finite (Function.support (fun x ↦ ENNReal.ofReal (|f x| ^ p * m x))) :=
    hf.subset hsub
  rw [tsum_eq_sum (s := hfin.toFinset) (fun x hx ↦ by
    by_contra hne
    exact hx (hfin.mem_toFinset.mpr hne))]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

lemma hasFiniteEnergy_of_finite_support (G : WeightedGraph X) {p : ℝ} (hp : 0 < p) {f : X → ℝ}
    (hf : Set.Finite (Function.support f)) : HasFiniteEnergy G p f := by
  rw [hasFiniteEnergy_iff_summable G hp]
  classical
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
    by_cases hne : hf.toFinset.Nonempty
    · obtain ⟨x₀, _, hx₀⟩ := hf.toFinset.exists_max_image (fun x ↦ |f x|) hne
      refine ⟨|f x₀|, abs_nonneg _, fun x ↦ ?_⟩
      by_cases hx : x ∈ hf.toFinset
      · exact hx₀ x hx
      · have hx0 : f x = 0 := by simpa using hf.mem_toFinset.not.mp hx
        simp [hx0, abs_nonneg]
    · refine ⟨0, le_rfl, fun x ↦ ?_⟩
      have hx : x ∉ hf.toFinset := fun h ↦ hne ⟨x, h⟩
      have hx0 : f x = 0 := by simpa using hf.mem_toFinset.not.mp hx
      simp [hx0]
  obtain ⟨M, _, hM⟩ := hbdd
  have hle : ∀ x y, G.b x y * |f x - f y| ^ p ≤ G.b x y * (2 * M) ^ p := fun x y ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (G.b_nonneg x y)
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
    calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM x) (hM y)
      _ = 2 * M := by ring
  have hrow_sum : ∀ x, Summable fun y ↦ G.b x y * |f x - f y| ^ p := fun x ↦
    Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (G.b_nonneg _ _) (Real.rpow_nonneg (abs_nonneg _) _))
      (hle x) ((G.summable_b x).mul_right _)
  have hsupp_split : ∀ xy : X × X, G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p ≤
      (if xy.1 ∈ hf.toFinset then G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p else 0) +
      (if xy.2 ∈ hf.toFinset then G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p else 0) := by
    intro ⟨x, y⟩
    by_cases hx : x ∈ hf.toFinset
    · simp only [hx, ↓reduceIte]
      split_ifs <;>
        linarith [mul_nonneg (G.b_nonneg x y) (Real.rpow_nonneg (abs_nonneg (f x - f y)) p)]
    · by_cases hy : y ∈ hf.toFinset
      · simp only [hx, hy, ↓reduceIte, zero_add, le_refl]
      · have hx0 : f x = 0 := by simpa using hf.mem_toFinset.not.mp hx
        have hy0 : f y = 0 := by simpa using hf.mem_toFinset.not.mp hy
        simp [hx, hy, hx0, hy0, Real.zero_rpow hp.ne']
  have hs1 : Summable fun xy : X × X ↦
      if xy.1 ∈ hf.toFinset then G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p else 0 := by
    rw [summable_prod_of_nonneg]
    · refine ⟨fun x ↦ ?_, ?_⟩
      · by_cases hx : x ∈ hf.toFinset
        · simpa [hx] using hrow_sum x
        · simp [hx, summable_zero]
      · refine summable_of_ne_finset_zero (s := hf.toFinset) fun x hx ↦ ?_
        simp [hx]
    · intro ⟨x, y⟩
      dsimp only
      split_ifs
      · exact mul_nonneg (G.b_nonneg _ _) (Real.rpow_nonneg (abs_nonneg _) _)
      · exact le_rfl
  have hs2 : Summable fun xy : X × X ↦
      if xy.2 ∈ hf.toFinset then G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p else 0 := by
    have heq : (fun xy : X × X ↦
        if xy.2 ∈ hf.toFinset then G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p else 0) =
        (fun xy : X × X ↦
          if xy.1 ∈ hf.toFinset then G.b xy.1 xy.2 * |f xy.1 - f xy.2| ^ p else 0) ∘
          Prod.swap := by
      ext ⟨x, y⟩
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, G.b_symm x y, abs_sub_comm]
    rw [heq]
    exact (Equiv.prodComm X X).summable_iff.mpr hs1
  exact Summable.of_nonneg_of_le
    (fun xy ↦ mul_nonneg (G.b_nonneg _ _) (Real.rpow_nonneg (abs_nonneg _) _))
    hsupp_split (hs1.add hs2)

lemma hasFiniteEnergy_nsmul (G : WeightedGraph X) {p : ℝ} (hp : 1 ≤ p) (n : ℕ)
    {f : X → ℝ} (hf : HasFiniteEnergy G p f) : HasFiniteEnergy G p (n • f) := by
  have heq : (n • f : X → ℝ) = (n : ℝ) • f := by
    ext x
    simp
  rw [heq]
  exact hasFiniteEnergy_smul G (lt_of_lt_of_le zero_lt_one hp) (n : ℝ) hf

lemma memEllP_nsmul (m : X → ℝ) {p : ℝ} (hp : 1 ≤ p) (n : ℕ) {f : X → ℝ}
    (hf : MemEllP m p f) : MemEllP m p (n • f) := by
  have heq : (n • f : X → ℝ) = (n : ℝ) • f := by
    ext x
    simp
  rw [heq]
  exact memEllP_smul m (lt_of_lt_of_le zero_lt_one hp) (n : ℝ) hf

lemma hasFiniteEnergy_zsmul (G : WeightedGraph X) {p : ℝ} (hp : 1 ≤ p) (n : ℤ)
    {f : X → ℝ} (hf : HasFiniteEnergy G p f) : HasFiniteEnergy G p (n • f) := by
  have heq : (n • f : X → ℝ) = (n : ℝ) • f := by
    ext x
    simp
  rw [heq]
  exact hasFiniteEnergy_smul G (lt_of_lt_of_le zero_lt_one hp) (n : ℝ) hf

lemma memEllP_zsmul (m : X → ℝ) {p : ℝ} (hp : 1 ≤ p) (n : ℤ) {f : X → ℝ}
    (hf : MemEllP m p f) : MemEllP m p (n • f) := by
  have heq : (n • f : X → ℝ) = (n : ℝ) • f := by
    ext x
    simp
  rw [heq]
  exact memEllP_smul m (lt_of_lt_of_le zero_lt_one hp) (n : ℝ) hf

/-- Vector-space `AddCommGroup` structure on `H^{1,p}(X, m)` for `1 ≤ p` and `m > 0`. -/
@[instance_reducible]
scoped instance instAddCommGroup (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [hm : Fact (∀ x, 0 < m x)] [hp : Fact (1 ≤ p)] : AddCommGroup (H1p G m p) where
  add f g := ⟨f + g, hasFiniteEnergy_add G hp.out f.2 g.2,
    memEllP_add (fun x ↦ (hm.out x).le) hp.out f.3 g.3⟩
  add_assoc a b c := by ext x; exact add_assoc (a x) (b x) (c x)
  zero := ⟨0, hasFiniteEnergy_zero G (lt_of_lt_of_le zero_lt_one hp.out),
    memEllP_zero m (lt_of_lt_of_le zero_lt_one hp.out)⟩
  zero_add a := by ext x; exact zero_add (a x)
  add_zero a := by ext x; exact add_zero (a x)
  neg f := ⟨-f, hasFiniteEnergy_neg G (lt_of_lt_of_le zero_lt_one hp.out) f.2,
    by simpa using memEllP_smul m (lt_of_lt_of_le zero_lt_one hp.out) (-1) f.3⟩
  sub f g := ⟨f - g, hasFiniteEnergy_sub G hp.out f.2 g.2, by
    simpa only [sub_eq_add_neg] using memEllP_add (fun x ↦ (hm.out x).le) hp.out f.3
      (by simpa using memEllP_smul m (lt_of_lt_of_le zero_lt_one hp.out) (-1) g.3)⟩
  nsmul n f := ⟨n • f, hasFiniteEnergy_nsmul G hp.out n f.2, memEllP_nsmul m hp.out n f.3⟩
  zsmul n f := ⟨n • f, hasFiniteEnergy_zsmul G hp.out n f.2, memEllP_zsmul m hp.out n f.3⟩
  nsmul_zero f := by ext x; exact zero_smul ℕ (f x)
  nsmul_succ n f := by ext x; exact succ_nsmul (f x) n
  zsmul_zero' f := by ext x; exact zero_smul ℤ (f x)
  zsmul_succ' n f := by
    ext x
    change ((n.succ : ℤ) • f.toFun x) = ((n : ℤ) • f.toFun x) + f.toFun x
    simp only [zsmul_eq_mul, Int.natCast_succ, Int.cast_add, Int.cast_one]
    ring
  zsmul_neg' n f := by
    ext x
    change (Int.negSucc n • f.toFun x) = -(↑(n + 1) • f.toFun x)
    simp only [Int.negSucc_eq, zsmul_eq_mul, nsmul_eq_mul, Int.cast_neg, Int.cast_add,
      Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one]
    ring
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg (a x) (b x)
  neg_add_cancel a := by ext x; exact neg_add_cancel (a x)
  add_comm a b := by ext x; exact add_comm (a x) (b x)

/-- `ℝ`-module structure on `H^{1,p}(X, m)` for `1 ≤ p` and `m > 0`. -/
@[instance_reducible]
scoped instance instModule (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [Fact (∀ x, 0 < m x)] [hp : Fact (1 ≤ p)] : Module ℝ (H1p G m p) where
  smul c f := ⟨c • f, hasFiniteEnergy_smul G (lt_of_lt_of_le zero_lt_one hp.out) c f.2,
    memEllP_smul m (lt_of_lt_of_le zero_lt_one hp.out) c f.3⟩
  one_smul f := by ext x; exact one_smul ℝ (f x)
  mul_smul r s f := by ext x; exact mul_smul r s (f x)
  smul_zero r := by ext x; exact smul_zero r
  smul_add r f g := by ext x; exact smul_add r (f x) (g x)
  add_smul r s f := by ext x; exact add_smul r s (f x)
  zero_smul f := by ext x; exact zero_smul ℝ (f x)

open scoped H1p

@[simp]
lemma coe_add (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) [Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)]
    (f g : H1p G m p) : ((f + g : H1p G m p) : X → ℝ) = f + g :=
  rfl

@[simp]
lemma coe_sub (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) [Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)]
    (f g : H1p G m p) : ((f - g : H1p G m p) : X → ℝ) = f - g :=
  rfl

@[simp]
lemma coe_zero (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) [Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)] :
    ((0 : H1p G m p) : X → ℝ) = 0 :=
  rfl

@[simp]
lemma coe_neg (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) [Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)]
    (f : H1p G m p) : ((-f : H1p G m p) : X → ℝ) = -f :=
  rfl

@[simp]
lemma coe_smul (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) [Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)]
    (c : ℝ) (f : H1p G m p) : ((c • f : H1p G m p) : X → ℝ) = c • f :=
  rfl

/-- Canonical linear embedding `ι : H^{1,p}(X, m) → L^p(X ∪ E, μ)`. -/
def toLpLinearMap (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [hm : Fact (∀ x, 0 < m x)] [hp : Fact (1 ≤ p)] :
    H1p G m p →ₗ[ℝ] Lp ℝ (ENNReal.ofReal p) (sobolevMeasure G m p) :=
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.out⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp.out
  { toFun := fun f ↦
      ((memLp_sobolevEmbedFun_iff G (fun x ↦ (hm.out x).le) hp0 f).mpr ⟨f.2, f.3⟩).toLp
        (sobolevEmbedFun G f)
    map_add' := fun f g ↦ by
      have hmem_f := (memLp_sobolevEmbedFun_iff G (fun x ↦ (hm.out x).le) hp0 f).mpr ⟨f.2, f.3⟩
      have hmem_g := (memLp_sobolevEmbedFun_iff G (fun x ↦ (hm.out x).le) hp0 g).mpr ⟨g.2, g.3⟩
      have hmem_fg := (memLp_sobolevEmbedFun_iff G (fun x ↦ (hm.out x).le) hp0
        (f + g : H1p G m p)).mpr ⟨(f + g).2, (f + g).3⟩
      rw [← MemLp.toLp_add hmem_f hmem_g]
      refine (MemLp.toLp_eq_toLp_iff hmem_fg (hmem_f.add hmem_g)).mpr
        (Filter.Eventually.of_forall fun i ↦ ?_)
      rcases i with ⟨x | e⟩
      · simp [sobolevEmbedFun_inl]
      · simp only [sobolevEmbedFun_inr, coe_add, Pi.add_apply]
        ring
    map_smul' := fun c f ↦ by
      have hmem_f := (memLp_sobolevEmbedFun_iff G (fun x ↦ (hm.out x).le) hp0 f).mpr ⟨f.2, f.3⟩
      have hmem_cf := (memLp_sobolevEmbedFun_iff G (fun x ↦ (hm.out x).le) hp0
        (c • f : H1p G m p)).mpr ⟨(c • f).2, (c • f).3⟩
      rw [RingHom.id_apply, ← MemLp.toLp_const_smul c hmem_f]
      refine (MemLp.toLp_eq_toLp_iff hmem_cf (hmem_f.const_smul c)).mpr
        (Filter.Eventually.of_forall fun i ↦ ?_)
      rcases i with ⟨x | e⟩
      · simp [sobolevEmbedFun_inl]
      · simp only [sobolevEmbedFun_inr, coe_smul, Pi.smul_apply, smul_eq_mul]
        ring }

lemma toLpLinearMap_injective (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [hm : Fact (∀ x, 0 < m x)] [hp : Fact (1 ≤ p)] :
    Function.Injective (toLpLinearMap G m p) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.out⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp.out
  intro f g hfg
  have hmem_f := (memLp_sobolevEmbedFun_iff G (fun x ↦ (hm.out x).le) hp0 f).mpr ⟨f.2, f.3⟩
  have hmem_g := (memLp_sobolevEmbedFun_iff G (fun x ↦ (hm.out x).le) hp0 g).mpr ⟨g.2, g.3⟩
  have hae : sobolevEmbedFun G f =ᵐ[sobolevMeasure G m p] sobolevEmbedFun G g :=
    (MemLp.toLp_eq_toLp_iff hmem_f hmem_g).mp hfg
  have hfun : sobolevEmbedFun G f = sobolevEmbedFun G g :=
    (sobolevMeasure_ae_eq_iff G hm.out hp0).mp hae
  ext x
  exact congrFun hfun ⟨.inl x⟩

/-- Normed additive commutative group structure on `H^{1,p}(X, m)` induced by the embedding into
`L^p(X ∪ E, μ)`. -/
@[instance_reducible]
scoped instance instNormedAddCommGroup (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [hm : Fact (∀ x, 0 < m x)] [hp : Fact (1 ≤ p)] : NormedAddCommGroup (H1p G m p) :=
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.out⟩
  NormedAddCommGroup.induced (H1p G m p) (Lp ℝ (ENNReal.ofReal p) (sobolevMeasure G m p))
    (toLpLinearMap G m p) (toLpLinearMap_injective G m p)

/-- Real normed vector space structure on `H^{1,p}(X, m)` induced by the embedding into
`L^p(X ∪ E, μ)`. -/
@[instance_reducible]
scoped instance instNormedSpace (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [hm : Fact (∀ x, 0 < m x)] [hp : Fact (1 ≤ p)] : NormedSpace ℝ (H1p G m p) :=
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.out⟩
  NormedSpace.induced ℝ (H1p G m p) (Lp ℝ (ENNReal.ofReal p) (sobolevMeasure G m p))
    (toLpLinearMap G m p)

/-- Isometric linear embedding `H^{1,p}(X, m) →ₗᵢ[ℝ] L^p(X ∪ E, μ)`. -/
def toLpIsometry (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [Fact (∀ x, 0 < m x)] [hp : Fact (1 ≤ p)] :
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.out⟩
    H1p G m p →ₗᵢ[ℝ] Lp ℝ (ENNReal.ofReal p) (sobolevMeasure G m p) :=
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.out⟩
  { toLpLinearMap G m p with
    norm_map' := fun _ ↦ rfl }

/-- Explicit formula `‖f‖^p = Q(f) + ‖f‖_p^p` for `f ∈ H^{1,p}(X, m)`. -/
lemma norm_rpow_eq (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [hm : Fact (∀ x, 0 < m x)] [hp : Fact (1 ≤ p)] (f : H1p G m p) :
    ‖f‖ ^ p = pEnergy G p f + ellPNorm m p f ^ p := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.out⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp.out
  have hnorm_eq : ‖f‖ = ‖toLpLinearMap G m p f‖ := rfl
  have hf2 : pEnergyENN G p f ≠ ⊤ := ((hasFiniteEnergy_def G p f).mp f.2).ne
  have hf3 : ellPEnergy m p f ≠ ⊤ := ((memEllP_def m p f).mp f.3).ne
  rw [hnorm_eq]
  dsimp only [toLpLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Lp.norm_toLp, ENNReal.toReal_rpow,
    eLpNorm_sobolevEmbedFun_rpow G (fun x ↦ (hm.out x).le) hp0,
    ENNReal.toReal_add hf3 hf2, add_comm, pEnergy_def,
    ellPNorm_rpow_eq_tsum (fun x ↦ (hm.out x).le) hp0
      ((memEllP_iff_summable hm.out p f).mp f.3)]
  congr 1
  rw [ellPEnergy_eq_ofReal_tsum (fun x ↦ (hm.out x).le) p
    ((memEllP_iff_summable hm.out p f).mp f.3),
    ENNReal.toReal_ofReal (tsum_nonneg fun x ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm.out x).le)]

lemma term_le_norm_rpow (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [hm : Fact (∀ x, 0 < m x)] [hp : Fact (1 ≤ p)] (f : H1p G m p) (x : X) :
    |f x| ^ p * m x ≤ ‖f‖ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp.out
  have hsum : Summable fun y ↦ |f y| ^ p * m y := (memEllP_iff_summable hm.out p f).mp f.3
  have h1 : |f x| ^ p * m x ≤ ∑' y, |f y| ^ p * m y :=
    hsum.le_tsum x fun y _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm.out y).le
  have h2 : ∑' y, |f y| ^ p * m y = ellPNorm m p f ^ p :=
    (ellPNorm_rpow_eq_tsum (fun y ↦ (hm.out y).le) hp0 hsum).symm
  rw [norm_rpow_eq]
  exact h1.trans (h2 ▸ le_add_of_nonneg_left (pEnergy_nonneg _ _ _))

lemma abs_apply_le_div_norm (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [hm : Fact (∀ x, 0 < m x)] [hp : Fact (1 ≤ p)] (f : H1p G m p) (x : X) :
    |f x| ≤ (m x) ^ (-(1 / p)) * ‖f‖ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp.out
  have h1 := term_le_norm_rpow G m p f x
  have h2 : |f x| ^ p ≤ (m x)⁻¹ * ‖f‖ ^ p := by
    rw [inv_mul_eq_div, le_div_iff₀ (hm.out x)]
    exact h1
  have h3 : (|f x| ^ p) ^ (1 / p) ≤ ((m x)⁻¹ * ‖f‖ ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h2 (one_div_nonneg.mpr hp0.le)
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (inv_nonneg.mpr (hm.out x).le) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.inv_rpow (hm.out x).le, ← Real.rpow_neg (hm.out x).le] at h3
  exact h3

lemma tendsto_apply_of_tendsto {α : Type*} {𝓕 : Filter α} (G : WeightedGraph X) (m : X → ℝ)
    (p : ℝ) [hm : Fact (∀ x, 0 < m x)] [hp : Fact (1 ≤ p)] {fSeq : α → H1p G m p}
    {f : H1p G m p} (htend : Tendsto fSeq 𝓕 (𝓝 f)) (x : X) :
    Tendsto (fun a ↦ fSeq a x) 𝓕 (𝓝 (f x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at htend ⊢
  have hmul : Tendsto (fun a ↦ (m x) ^ (-(1 / p)) * ‖fSeq a - f‖) 𝓕 (𝓝 0) := by
    simpa using htend.const_mul ((m x) ^ (-(1 / p)))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) hmul
  have hle := abs_apply_le_div_norm G m p (fSeq a - f) x
  simpa only [Real.norm_eq_abs, coe_sub, Pi.sub_apply] using hle

/-- Completeness of `H^{1,p}(X, m)` for `1 ≤ p`. -/
scoped instance instCompleteSpace (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [hm : Fact (∀ x, 0 < m x)] [hp : Fact (1 ≤ p)] : CompleteSpace (H1p G m p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun fSeq hfSeq ↦ ?_
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.out⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp.out
  have hLpCauchy : CauchySeq (fun n ↦ toLpIsometry G m p (fSeq n)) := by
    rw [Metric.cauchySeq_iff] at hfSeq ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hfSeq ε hε
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    simpa only [LinearIsometry.dist_map] using hN n hn k hk
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hLpCauchy
  have hpointCauchy : ∀ x : X, CauchySeq (fun n ↦ fSeq n x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc := Metric.cauchySeq_iff.mp hfSeq (ε * (m x) ^ (1 / p))
      (mul_pos hε (Real.rpow_pos_of_pos (hm.out x) _))
    obtain ⟨N, hN⟩ := hc
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    have hdist : dist (fSeq n) (fSeq k) < ε * (m x) ^ (1 / p) := hN n hn k hk
    rw [dist_eq_norm] at hdist
    have hle := abs_apply_le_div_norm G m p (fSeq n - fSeq k) x
    simp only [coe_sub, Pi.sub_apply] at hle
    have hmul : (m x) ^ (-(1 / p)) * ‖fSeq n - fSeq k‖ <
        (m x) ^ (-(1 / p)) * (ε * (m x) ^ (1 / p)) :=
      mul_lt_mul_of_pos_left hdist (Real.rpow_pos_of_pos (hm.out x) _)
    have hcancel : (m x) ^ (-(1 / p)) * (ε * (m x) ^ (1 / p)) = ε := by
      rw [mul_left_comm, ← Real.rpow_add (hm.out x), neg_add_cancel, Real.rpow_zero, mul_one]
    rw [Real.dist_eq]
    linarith
  choose f hf using fun x ↦ cauchySeq_tendsto_of_complete (hpointCauchy x)
  have hemb_tend : ∀ i : SobolevIndex G,
      Tendsto (fun n ↦ sobolevEmbedFun G (fSeq n) i) atTop (𝓝 (sobolevEmbedFun G f i)) := by
    rintro ⟨x | e⟩
    · exact hf x
    · exact (hf e.1.1).sub (hf e.1.2)
  have hdiff_le : ∀ n : ℕ, ∀ i : SobolevIndex G,
      sobolevWeight G m p i * ENNReal.ofReal (|sobolevEmbedFun G (fSeq n) i - g i| ^ p) ≤
        ENNReal.ofReal (‖toLpIsometry G m p (fSeq n) - g‖ ^ p) := by
    intro n i
    have hmem_n : MemLp (sobolevEmbedFun G (fSeq n)) (ENNReal.ofReal p) (sobolevMeasure G m p) :=
      (memLp_sobolevEmbedFun_iff G (fun x ↦ (hm.out x).le) hp0 (fSeq n)).mpr
        ⟨(fSeq n).2, (fSeq n).3⟩
    have h1 : sobolevEmbedFun G (fSeq n) =ᵐ[sobolevMeasure G m p]
        ⇑(toLpIsometry G m p (fSeq n)) := by
      change sobolevEmbedFun G (fSeq n) =ᵐ[sobolevMeasure G m p]
        ⇑(hmem_n.toLp (sobolevEmbedFun G (fSeq n)))
      exact (MemLp.coeFn_toLp hmem_n).symm
    have hae : (fun j ↦ sobolevEmbedFun G (fSeq n) j - g j) =ᵐ[sobolevMeasure G m p]
        ⇑(toLpIsometry G m p (fSeq n) - g) := by
      have h2 := Lp.coeFn_sub (toLpIsometry G m p (fSeq n)) g
      filter_upwards [h1, h2] with j hj1 hj2
      simp only [hj2, Pi.sub_apply, hj1]
    have heLp : eLpNorm (⇑(toLpIsometry G m p (fSeq n) - g)) (ENNReal.ofReal p)
        (sobolevMeasure G m p) ^ p =
        eLpNorm (fun j ↦ sobolevEmbedFun G (fSeq n) j - g j) (ENNReal.ofReal p)
          (sobolevMeasure G m p) ^ p :=
      eLpNorm_congr_ae hae.symm ▸ rfl
    have hnorm : ENNReal.ofReal (‖toLpIsometry G m p (fSeq n) - g‖ ^ p) =
        eLpNorm (⇑(toLpIsometry G m p (fSeq n) - g)) (ENNReal.ofReal p)
          (sobolevMeasure G m p) ^ p := by
      rw [Lp.norm_def, ENNReal.toReal_rpow,
        ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg hp0.le
          (Lp.eLpNorm_ne_top _)).ne]
    rw [hnorm, heLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top (Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable),
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one, lintegral_sobolevMeasure]
    have hterm : sobolevWeight G m p i * ENNReal.ofReal (|sobolevEmbedFun G (fSeq n) i - g i| ^ p) =
        sobolevWeight G m p i * ‖sobolevEmbedFun G (fSeq n) i - g i‖ₑ ^ p := by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [hterm]
    exact le_tsum (fun j ↦ sobolevWeight G m p j * ‖sobolevEmbedFun G (fSeq n) j - g j‖ₑ ^ p) i
  have hg_eq : ∀ i : SobolevIndex G, sobolevEmbedFun G f i = g i := by
    intro i
    have h0 : Tendsto (fun n ↦ |sobolevEmbedFun G (fSeq n) i - g i|) atTop (𝓝 0) := by
      have hnorm0 : Tendsto (fun n ↦ ‖toLpIsometry G m p (fSeq n) - g‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hg
      have hpow0 : Tendsto (fun n ↦ ‖toLpIsometry G m p (fSeq n) - g‖ ^ p) atTop (𝓝 0) := by
        have hcomp := (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hnorm0
        simpa [Function.comp_def, Real.zero_rpow hp0.ne'] using hcomp
      have hwpos : 0 < sobolevWeight G m p i := sobolevWeight_pos G hm.out hp0 i
      have hwne : sobolevWeight G m p i ≠ ⊤ := by
        rcases i with ⟨x | e⟩
        · rw [sobolevWeight_inl]; exact ENNReal.ofReal_ne_top
        · rw [sobolevWeight_inr]; exact ENNReal.ofReal_ne_top
      have hle_real : ∀ n, |sobolevEmbedFun G (fSeq n) i - g i| ^ p ≤
          (sobolevWeight G m p i).toReal⁻¹ * ‖toLpIsometry G m p (fSeq n) - g‖ ^ p := by
        intro n
        have hENN := hdiff_le n i
        have hw_toReal : 0 < (sobolevWeight G m p i).toReal := ENNReal.toReal_pos hwpos.ne' hwne
        have hENN' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
          ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] at hENN'
        rwa [inv_mul_eq_div, le_div_iff₀' hw_toReal]
      have hp0_lim : Tendsto (fun n ↦ |sobolevEmbedFun G (fSeq n) i - g i| ^ p) atTop (𝓝 0) :=
        squeeze_zero (fun n ↦ Real.rpow_nonneg (abs_nonneg _) _) hle_real
          (by simpa using hpow0.const_mul (sobolevWeight G m p i).toReal⁻¹)
      have hcomp :=
        (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).continuousAt.tendsto.comp hp0_lim
      have hcomp' : Tendsto (fun n ↦ (|sobolevEmbedFun G (fSeq n) i - g i| ^ p) ^ (1 / p))
          atTop (𝓝 0) := by
        have h0' : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow (one_div_pos.mpr hp0).ne'
        rw [← h0']
        exact hcomp
      refine hcomp'.congr fun n ↦ ?_
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have h1 : Tendsto (fun n ↦ |sobolevEmbedFun G (fSeq n) i - g i|) atTop
        (𝓝 |sobolevEmbedFun G f i - g i|) := ((hemb_tend i).sub tendsto_const_nhds).abs
    have habs_zero : |sobolevEmbedFun G f i - g i| = 0 := tendsto_nhds_unique h1 h0
    exact sub_eq_zero.mp (abs_eq_zero.mp habs_zero)
  have hmem_emb : MemLp (sobolevEmbedFun G f) (ENNReal.ofReal p) (sobolevMeasure G m p) :=
    (Lp.memLp g).ae_eq (Filter.Eventually.of_forall fun i ↦ (hg_eq i).symm)
  have hf_in : HasFiniteEnergy G p f ∧ MemEllP m p f :=
    (memLp_sobolevEmbedFun_iff G (fun x ↦ (hm.out x).le) hp0 f).mp hmem_emb
  refine ⟨⟨f, hf_in.1, hf_in.2⟩, ?_⟩
  have htoLp_eq : toLpLinearMap G m p ⟨f, hf_in.1, hf_in.2⟩ = g := by
    rw [Lp.ext_iff]
    change ⇑(hmem_emb.toLp (sobolevEmbedFun G f)) =ᵐ[sobolevMeasure G m p] g
    exact (MemLp.coeFn_toLp hmem_emb).trans (Filter.Eventually.of_forall hg_eq)
  rw [Metric.tendsto_nhds] at hg ⊢
  intro ε hε
  filter_upwards [hg ε hε] with n hn
  have hdist : dist (toLpIsometry G m p (fSeq n)) g < ε := hn
  rw [dist_eq_norm] at hdist ⊢
  have hnorm_eq : ‖fSeq n - ⟨f, hf_in.1, hf_in.2⟩‖ =
      ‖toLpIsometry G m p (fSeq n) - g‖ := by
    calc ‖fSeq n - ⟨f, hf_in.1, hf_in.2⟩‖
        = ‖toLpLinearMap G m p (fSeq n - ⟨f, hf_in.1, hf_in.2⟩)‖ := rfl
      _ = ‖toLpLinearMap G m p (fSeq n) - toLpLinearMap G m p ⟨f, hf_in.1, hf_in.2⟩‖ := by
          rw [map_sub]
      _ = ‖toLpIsometry G m p (fSeq n) - g‖ := by rw [htoLp_eq]; rfl
  rwa [hnorm_eq]

/-- Proposition 3.3 (part 1): `H^{1,p}(X, m)` is uniformly convex for `1 < p < ∞`. -/
theorem uniformConvexSpace (G : WeightedGraph X) (m : X → ℝ) {p : ℝ}
    [Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)] (hp : 1 < p) :
    UniformConvexSpace (H1p G m p) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hp)).mpr hp
  have huc : UniformConvexSpace (Lp ℝ (ENNReal.ofReal p) (sobolevMeasure G m p)) :=
    MeasureTheory.Lp.uniformConvexSpace hp1 ENNReal.ofReal_ne_top
  refine ⟨fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ := huc.uniform_convex hε
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  have hx' : ‖toLpLinearMap G m p x‖ = 1 := hx
  have hy' : ‖toLpLinearMap G m p y‖ = 1 := hy
  have hxy' : ε ≤ ‖toLpLinearMap G m p x - toLpLinearMap G m p y‖ := by
    rw [← map_sub]
    exact hxy
  have hres := h hx' hy' hxy'
  rw [← map_add] at hres
  exact hres

/-- Proposition 3.3 (reflexivity of `H^{1,p}(X, m)`). -/
theorem surjective_inclusionInDoubleDual (G : WeightedGraph X) (m : X → ℝ) {p : ℝ}
    [Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)] (hp : 1 < p) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (H1p G m p)) := by
  let : UniformConvexSpace (H1p G m p) := uniformConvexSpace G m hp
  exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

end H1p

open scoped H1p

/-- Submodule `C_c(X) ⊆ H^{1,p}(X, m)` of finitely supported functions. -/
def CcSubmodule (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)] : Submodule ℝ (H1p G m p) where
  carrier := {f | Set.Finite (Function.support f.1)}
  add_mem' {a b} ha hb := by
    change (Function.support ((a + b : H1p G m p) : X → ℝ)).Finite
    rw [H1p.coe_add]
    exact (ha.union hb).subset (Function.support_add a.1 b.1)
  zero_mem' := by
    change (Function.support ((0 : H1p G m p) : X → ℝ)).Finite
    rw [H1p.coe_zero]
    simp
  smul_mem' c f hf := by
    change (Function.support ((c • f : H1p G m p) : X → ℝ)).Finite
    rw [H1p.coe_smul]
    exact hf.subset (Function.support_const_smul_subset c f.1)

lemma mem_ccSubmodule_iff (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)] (f : H1p G m p) :
    f ∈ CcSubmodule G m p ↔ Set.Finite (Function.support f.1) :=
  Iff.rfl

/-- `H_0^{1,p}(X, m)` as the closure of `C_c(X)` in `H^{1,p}(X, m)`. -/
def H01p (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)] : Submodule ℝ (H1p G m p) :=
  (CcSubmodule G m p).topologicalClosure

lemma h01p_def (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)] :
    H01p G m p = (CcSubmodule G m p).topologicalClosure :=
  rfl

namespace H01p

/-- Proposition 3.3 (part 2): `H_0^{1,p}(X, m)` is complete for `1 ≤ p`. -/
scoped instance instCompleteSpace (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)] : CompleteSpace (H01p G m p) := by
  rw [h01p_def]
  exact (CcSubmodule G m p).isClosed_topologicalClosure.completeSpace_coe

/-- Proposition 3.3 (part 3): `H_0^{1,p}(X, m)` is uniformly convex for `1 < p < ∞`. -/
theorem uniformConvexSpace (G : WeightedGraph X) (m : X → ℝ) {p : ℝ}
    [Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)] (hp : 1 < p) :
    UniformConvexSpace (H01p G m p) := by
  let : UniformConvexSpace (H1p G m p) := H1p.uniformConvexSpace G m hp
  exact Submodule.uniformConvexSpace (H01p G m p)

/-- Proposition 3.3 (reflexivity of `H_0^{1,p}(X, m)`). -/
theorem surjective_inclusionInDoubleDual (G : WeightedGraph X) (m : X → ℝ) {p : ℝ}
    [Fact (∀ x, 0 < m x)] [Fact (1 ≤ p)] (hp : 1 < p) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (H01p G m p)) := by
  let : UniformConvexSpace (H01p G m p) := uniformConvexSpace G m hp
  let : CompleteSpace (H01p G m p) := instCompleteSpace G m p
  exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

end H01p

/-- Predicate `f ∈ H_0^{1,p}(X, m)`: `f ∈ H^{1,p}(X, m)` and lies in the Sobolev-norm closure
of finitely supported functions. -/
def InH01p (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) (f : X → ℝ) : Prop :=
  InH1p G m p f ∧ ∃ φ : ℕ → X → ℝ,
    (∀ n, Set.Finite (Function.support (φ n))) ∧
    (∀ n, InH1p G m p (φ n)) ∧
    Tendsto (fun n ↦ pEnergy G p (f - φ n) + ellPNorm m p (f - φ n) ^ p) atTop (𝓝 0)

lemma inH01p_def (G : WeightedGraph X) (m : X → ℝ) (p : ℝ) (f : X → ℝ) :
    InH01p G m p f ↔ InH1p G m p f ∧ ∃ φ : ℕ → X → ℝ,
      (∀ n, Set.Finite (Function.support (φ n))) ∧
      (∀ n, InH1p G m p (φ n)) ∧
      Tendsto (fun n ↦ pEnergy G p (f - φ n) + ellPNorm m p (f - φ n) ^ p) atTop (𝓝 0) :=
  Iff.rfl

lemma inH01p_iff_mem_H01p (G : WeightedGraph X) (m : X → ℝ) (p : ℝ)
    [hm : Fact (∀ x, 0 < m x)] [hp : Fact (1 ≤ p)] (f : X → ℝ) :
    InH01p G m p f ↔ ∃ hf : InH1p G m p f, (⟨f, hf.1, hf.2⟩ : H1p G m p) ∈ H01p G m p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp.out
  constructor
  · rintro ⟨hf, φ, hsupp, hφ, hlim⟩
    refine ⟨hf, ?_⟩
    rw [h01p_def]
    change (⟨f, hf.1, hf.2⟩ : H1p G m p) ∈ ((CcSubmodule G m p).topologicalClosure : Set _)
    rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    have hpow : Tendsto (fun n ↦ (pEnergy G p (f - φ n) + ellPNorm m p (f - φ n) ^ p) ^ (1 / p))
        atTop (𝓝 0) := by
      have hcomp :=
        (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).continuousAt.tendsto.comp hlim
      have h0' : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow (one_div_pos.mpr hp0).ne'
      rw [← h0']
      exact hcomp
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hpow ε hε).exists
    refine ⟨⟨φ n, (hφ n).1, (hφ n).2⟩, (mem_ccSubmodule_iff G m p _).mpr (hsupp n), ?_⟩
    have hnorm : ‖(⟨f, hf.1, hf.2⟩ : H1p G m p) - ⟨φ n, (hφ n).1, (hφ n).2⟩‖ =
        (pEnergy G p (f - φ n) + ellPNorm m p (f - φ n) ^ p) ^ (1 / p) := by
      have hpow_eq :
          ‖(⟨f, hf.1, hf.2⟩ : H1p G m p) - ⟨φ n, (hφ n).1, (hφ n).2⟩‖ ^ p =
            pEnergy G p (f - φ n) + ellPNorm m p (f - φ n) ^ p := by
        simpa only [H1p.coe_sub, H1p.coe_mk] using
          H1p.norm_rpow_eq G m p (⟨f, hf.1, hf.2⟩ - ⟨φ n, (hφ n).1, (hφ n).2⟩)
      rw [← Real.rpow_rpow_inv (norm_nonneg _) hp0.ne', hpow_eq, one_div]
    rw [dist_eq_norm, hnorm]
    simpa [Real.dist_eq, abs_of_nonneg (Real.rpow_nonneg (add_nonneg (pEnergy_nonneg _ _ _)
      (Real.rpow_nonneg (ellPNorm_nonneg _ _ _) _)) _)] using hn
  · rintro ⟨hf, hmem⟩
    refine ⟨hf, ?_⟩
    rw [h01p_def] at hmem
    change (⟨f, hf.1, hf.2⟩ : H1p G m p) ∈ ((CcSubmodule G m p).topologicalClosure : Set _) at hmem
    rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
    have hseq : ∀ n : ℕ, ∃ y ∈ CcSubmodule G m p,
        dist (⟨f, hf.1, hf.2⟩ : H1p G m p) y < 1 / ((n : ℝ) + 1) :=
      fun n ↦ hmem (1 / ((n : ℝ) + 1)) (by positivity)
    choose φ hφ_mem hφ_dist using hseq
    refine ⟨fun n ↦ (φ n).1, fun n ↦ (mem_ccSubmodule_iff G m p (φ n)).mp (hφ_mem n),
      fun n ↦ ⟨(φ n).2, (φ n).3⟩, ?_⟩
    have hnorm0 : Tendsto (fun n ↦ ‖(⟨f, hf.1, hf.2⟩ : H1p G m p) - φ n‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [← dist_eq_norm]
      exact (hφ_dist n).le
    have hpow0 : Tendsto (fun n ↦ ‖(⟨f, hf.1, hf.2⟩ : H1p G m p) - φ n‖ ^ p) atTop (𝓝 0) := by
      have hcomp := (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hnorm0
      simpa [Function.comp_def, Real.zero_rpow hp0.ne'] using hcomp
    refine hpow0.congr fun n ↦ ?_
    simpa only [H1p.coe_sub, H1p.coe_mk] using H1p.norm_rpow_eq G m p (⟨f, hf.1, hf.2⟩ - φ n)

lemma inH01p_of_finite_support (G : WeightedGraph X) (m : X → ℝ) {p : ℝ} (hp : 1 ≤ p)
    {f : X → ℝ} (hf : Set.Finite (Function.support f)) : InH01p G m p f := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hin : InH1p G m p f :=
    ⟨H1p.hasFiniteEnergy_of_finite_support G hp0 hf, H1p.memEllP_of_finite_support m hp0 hf⟩
  refine ⟨hin, fun _ ↦ f, fun _ ↦ hf, fun _ ↦ hin, ?_⟩
  have hz : ∀ n : ℕ, pEnergy G p (f - f) + ellPNorm m p (f - f) ^ p = 0 := fun _ ↦ by
    simp [sub_self, pEnergy_def, pEnergyENN_def, ellPNorm_def, ellPEnergy_def,
      Real.zero_rpow hp0.ne', Real.zero_rpow (inv_pos.mpr hp0).ne']
  exact tendsto_const_nhds.congr fun n ↦ (hz n).symm

end SobolevSpaces

end Papers.arxiv_2303_07092
