module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Kenis, Emanuel Laude, Panagiotis
   Patrinos, "Convex relaxations for large-scale graphically structured nonconvex problems with
   spherical constraints: An optimal transport approach", arXiv:2308.00079,
   https://arxiv.org/abs/2308.00079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00079.Basic
public import TauCeti.MeasureTheory.OptimalTransport.CTransform.Basic

import PaperLib.Optimization.Convex.FenchelRockafellar
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous

/-!
# Strong Duality, Dual Attainment, and Kantorovich–Rubinstein Reduction

This file proves the main duality and attainment results of Section 2.2 (and Appendices B–C) of
Kenis, Laude, and Patrinos (2023), *Convex relaxations for large-scale graphically structured
nonconvex problems with spherical constraints: An optimal transport approach* (`arXiv:2308.00079`):

* `strong_duality_and_primal_existence` (Theorem 2.2, `thm:duality_general`):
  strong duality `(R-P) = (R-D)` and existence of a primal minimizer `μStar` via
  Fenchel–Rockafellar duality (`TauCeti.exists_fenchelDual_attainment`), Riesz–Markov–Kakutani
  representation (`RealRMK.rieszMeasure`), and Kantorovich duality for lower-semicontinuous costs.
* `cTransform_eq_cTransformSymm_of_symm` (Definition 2.3 remark): coincidence of the `c`-transform
  and symmetric `c`-transform for symmetric costs.
* `dual_maximizer_existence_cConcave` and `dual_maximizer_existence_cConcave_dist`
  (Theorem 2.4, `thm:duality_existence`): existence of a `c`-concave dual maximizer inheriting the
  continuity moduli of the pairwise costs via Arzelà–Ascoli compactness.
* `metric_duality_and_attainment` and `metric_duality_and_attainment_dist`
  (Corollary 2.5, `thm:duality_metric`): reduced Kantorovich–Rubinstein dual `(mR-D) = (R-P)`
  together with primal and `1`-Lipschitz dual attainment.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology CompactlySupported
open MeasureTheory Set Filter

namespace Papers.arxiv_2308_00079

/-! ### Part 1: Strong duality and primal existence (Theorem 2.2) -/

section StrongDualityHelpers

private lemma ereal_coe_ennreal_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ((ENNReal.ofReal x : ℝ≥0∞) : EReal) = (x : EReal) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hx]

private lemma ereal_neg_iSup {ι : Sort*} (f : ι → EReal) : -(⨆ i, f i) = ⨅ i, (-f i) := by
  refine le_antisymm (le_iInf fun i ↦ EReal.neg_le_neg_iff.mpr (le_iSup f i)) ?_
  rw [← neg_neg (⨅ i, (-f i))]
  refine EReal.neg_le_neg_iff.mpr (iSup_le fun i ↦ ?_)
  rw [← neg_neg (f i)]
  exact EReal.neg_le_neg_iff.mpr (iInf_le (fun j ↦ -f j) i)

private lemma bddBelow_sub_continuous {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] {f : Ω → ℝ} (hf : LowerSemicontinuous f) (α : C(Ω, ℝ)) :
    BddBelow (range fun x : Ω ↦ f x - α x) := by
  have hlsc : LowerSemicontinuous (fun x ↦ f x - α x) := by
    simpa [sub_eq_add_neg] using hf.add α.continuous.neg.lowerSemicontinuous
  obtain ⟨x₀, hx₀⟩ := exists_isMinOn_of_lsc hlsc
  exact ⟨f x₀ - α x₀, forall_mem_range.mpr hx₀⟩

private lemma negSupportReal_le {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    {f : Ω → ℝ} (hf : LowerSemicontinuous f) (α : C(Ω, ℝ)) (x : Ω) :
    negSupportReal α f ≤ f x - α x := by
  rw [negSupportReal_def]; exact ciInf_le (bddBelow_sub_continuous hf α) x

private lemma real_iInf_add_const_aux {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    (hbd : BddBelow (range f)) (c : ℝ) : (⨅ i, (f i + c)) = (⨅ i, f i) + c := by
  refine le_antisymm ?_ (le_ciInf fun i ↦ add_le_add_left (ciInf_le hbd i) c)
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun i ↦ sub_le_iff_le_add.mpr (ciInf_le ?_ i)
  obtain ⟨m, hm⟩ := hbd
  exact ⟨m + c, forall_mem_range.mpr fun j ↦ add_le_add_left (hm ⟨j, rfl⟩) c⟩

private lemma lowerSemicontinuous_ofReal_sub {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : LowerSemicontinuous f) (m : ℝ) :
    LowerSemicontinuous (fun x ↦ ENNReal.ofReal (f x - m)) := by
  have hsub : LowerSemicontinuous (fun x ↦ f x - m) := by
    simpa [sub_eq_add_neg] using hf.add (lowerSemicontinuous_const (z := -m))
  intro x y hy
  by_cases hy0 : y = 0
  · subst hy0
    have hpos : 0 < f x - m := ENNReal.ofReal_pos.mp hy
    filter_upwards [hsub x 0 hpos] with z hz
    exact ENNReal.ofReal_pos.mpr hz
  · have hy_lt : y < ⊤ := lt_of_lt_of_le hy le_top
    have hlt_real : y.toReal < f x - m := by
      have h1 : ENNReal.ofReal y.toReal < ENNReal.ofReal (f x - m) := by
        rwa [ENNReal.ofReal_toReal hy_lt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by
        by_contra hle; push Not at hle
        rw [ENNReal.ofReal_eq_zero.mpr hle] at h1; exact not_lt_zero h1)).mp h1
    filter_upwards [hsub x y.toReal hlt_real] with z hz
    rw [← ENNReal.ofReal_toReal hy_lt.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hz)).mpr hz

private lemma ereal_iSup_add_iSup_le {α β : Type*} [Nonempty α] [Nonempty β]
    (a : α → EReal) (b : β → EReal) (ha : ∀ x, a x ≠ ⊥) (hb : ∀ y, b y ≠ ⊥) :
    (⨆ x, a x) + (⨆ y, b y) ≤ ⨆ p : α × β, (a p.1 + b p.2) := by
  obtain ⟨x₀⟩ := ‹Nonempty α›; obtain ⟨y₀⟩ := ‹Nonempty β›
  cases hS : (⨆ p : α × β, (a p.1 + b p.2)) with
  | top => exact le_top
  | bot =>
    exfalso
    have h1 : a x₀ + b y₀ ≤ ⊥ := hS ▸ le_iSup (fun p : α × β ↦ a p.1 + b p.2) (x₀, y₀)
    rcases EReal.add_eq_bot_iff.mp (le_bot_iff.mp h1) with h | h
    · exact ha x₀ h
    · exact hb y₀ h
  | coe r =>
    have hpair : ∀ x y, a x + b y ≤ (r : EReal) := fun x y ↦
      hS ▸ le_iSup (fun p : α × β ↦ a p.1 + b p.2) (x, y)
    have ha_top : ∀ x, a x ≠ ⊤ := fun x ht ↦ by
      have h := hpair x y₀; rw [ht, EReal.top_add_of_ne_bot (hb y₀)] at h; simp at h
    have hb_top : ∀ y, b y ≠ ⊤ := fun y ht ↦ by
      have h := hpair x₀ y; rw [ht, EReal.add_top_of_ne_bot (ha x₀)] at h; simp at h
    have hsupA_le : ∀ y, (⨆ x, a x) ≤ ((r - (b y).toReal : ℝ) : EReal) := fun y ↦ iSup_le fun x ↦ by
      have hx := EReal.coe_toReal (ha_top x) (ha x); have hy := EReal.coe_toReal (hb_top y) (hb y)
      have h1 := hpair x y; rw [← hx, ← hy, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      rw [← hx, EReal.coe_le_coe_iff]; linarith
    have hA_coe := EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hsupA_le y₀))
      (ne_bot_of_le_ne_bot (ha x₀) (le_iSup a x₀))
    have hsupB_le : (⨆ y, b y) ≤ ((r - (⨆ x, a x).toReal : ℝ) : EReal) := iSup_le fun y ↦ by
      have hy := EReal.coe_toReal (hb_top y) (hb y); have h1 := hsupA_le y
      rw [← hA_coe, EReal.coe_le_coe_iff] at h1; rw [← hy, EReal.coe_le_coe_iff]; linarith
    calc (⨆ x, a x) + (⨆ y, b y)
        ≤ (((⨆ x, a x).toReal : ℝ) : EReal) + ((r - (⨆ x, a x).toReal : ℝ) : EReal) := by
          rw [hA_coe]; exact add_le_add le_rfl hsupB_le
      _ = (r : EReal) := by rw [← EReal.coe_add]; congr 1; ring

private lemma sum_iSup_subtype_le {ι : Type*} (s : Finset ι) {α : Type*}
    [Nonempty α] (P : ι → α → Prop) (hne : ∀ i ∈ s, ∃ x : α, P i x) (v : ι → α → ℝ) :
    ∑ i ∈ s, (⨆ x : {a : α // P i a}, (v i x.1 : EReal)) ≤
      ⨆ (f : ι → α) (_ : ∀ i ∈ s, P i (f i)), ((∑ i ∈ s, v i (f i) : ℝ) : EReal) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, EReal.coe_zero]
    exact le_iSup₂ (f := fun (_ : ι → α) (_ : ∀ i ∈ (∅ : Finset ι), P i _) ↦ (0 : EReal))
      (fun _ ↦ a₀) (by simp)
  | insert a t ha ih =>
    have hnea := hne a (Finset.mem_insert_self a t)
    have hnet : ∀ i ∈ t, ∃ x : α, P i x := fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)
    have : Nonempty {x : α // P a x} := ⟨⟨hnea.choose, hnea.choose_spec⟩⟩
    have : Nonempty {g : ι → α // ∀ i ∈ t, P i (g i)} := by
      choose x hx using fun i : t ↦ hnet i.1 i.2
      exact ⟨⟨fun i ↦ if h : i ∈ t then x ⟨i, h⟩ else a₀, fun i hi ↦ by simp [hi, hx ⟨i, hi⟩]⟩⟩
    rw [Finset.sum_insert ha]
    have hih : ∑ i ∈ t, (⨆ x : {x : α // P i x}, (v i x.1 : EReal)) ≤
        ⨆ g : {g : ι → α // ∀ i ∈ t, P i (g i)}, ((∑ i ∈ t, v i (g.1 i) : ℝ) : EReal) :=
      (ih hnet).trans (iSup₂_le fun g hg ↦ le_iSup (fun g' : {g : ι → α // ∀ i ∈ t, P i (g i)} ↦
        ((∑ i ∈ t, v i (g'.1 i) : ℝ) : EReal)) ⟨g, hg⟩)
    refine (add_le_add_right hih _).trans
      ((ereal_iSup_add_iSup_le _ _ (fun _ ↦ EReal.coe_ne_bot _)
        (fun _ ↦ EReal.coe_ne_bot _)).trans (iSup_le fun ⟨⟨xa, hxa⟩, ⟨g, hg⟩⟩ ↦ ?_))
    let f : ι → α := Function.update g a xa
    have hf : ∀ i ∈ insert a t, P i (f i) := fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hit
      · simpa [f] using hxa
      · simpa [f, show i ≠ a from fun heq ↦ ha (heq ▸ hit)] using hg i hit
    refine le_trans ?_ (le_iSup₂ (f := fun (f' : ι → α) (_ : ∀ i ∈ insert a t, P i (f' i)) ↦
      ((∑ i ∈ insert a t, v i (f' i) : ℝ) : EReal)) f hf)
    rw [Finset.sum_insert ha, EReal.coe_add]
    have hft_eq : ∑ i ∈ t, v i (f i) = ∑ i ∈ t, v i (g i) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [f, show i ≠ a from fun heq ↦ ha (heq ▸ hi)]
    simp [f, hft_eq]

private def dualLinearCLM {V Ω : Type*} [DecidableEq V] [TopologicalSpace Ω] [CompactSpace Ω]
    (E : Finset (V × V)) :
    ((V × V → C(Ω, ℝ)) × (V × V → C(Ω, ℝ))) →L[ℝ] (V → C(Ω, ℝ)) :=
  ContinuousLinearMap.pi fun u ↦
    -(∑ e ∈ E.filter (fun e ↦ e.1 = u),
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V × V ↦ C(Ω, ℝ)) e).comp
          (ContinuousLinearMap.fst ℝ (V × V → C(Ω, ℝ)) (V × V → C(Ω, ℝ)))) -
      ∑ e ∈ E.filter (fun e ↦ e.2 = u),
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V × V ↦ C(Ω, ℝ)) e).comp
          (ContinuousLinearMap.snd ℝ (V × V → C(Ω, ℝ)) (V × V → C(Ω, ℝ)))

private lemma dualLinearCLM_apply {V Ω : Type*} [DecidableEq V] [TopologicalSpace Ω]
    [CompactSpace Ω] (E : Finset (V × V)) (φ ψ : V × V → C(Ω, ℝ)) (u : V) :
    dualLinearCLM E (φ, ψ) u = dualLinearOp E φ ψ u := by
  ext x; simp [dualLinearCLM, dualLinearOp_apply]

private def piSingleCLM {V Ω : Type*} [DecidableEq V] [TopologicalSpace Ω]
    (u : V) : C(Ω, ℝ) →L[ℝ] (V → C(Ω, ℝ)) :=
  ContinuousLinearMap.pi fun v ↦
    if v = u then ContinuousLinearMap.id ℝ C(Ω, ℝ) else 0

private lemma piSingleCLM_apply {V Ω : Type*} [DecidableEq V] [TopologicalSpace Ω]
    (u v : V) (h : C(Ω, ℝ)) : piSingleCLM u h v = if v = u then h else 0 := by
  by_cases hv : v = u <;> simp [piSingleCLM, hv]

private lemma sum_piSingleCLM {V Ω : Type*} [Fintype V] [DecidableEq V] [TopologicalSpace Ω]
    (α : V → C(Ω, ℝ)) : ∑ u : V, piSingleCLM u (α u) = α := by
  ext v x; simp [piSingleCLM_apply]

private lemma otCost_le_iSup_dualConstraintSet {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {c : Ω × Ω → ℝ}
    (hc : LowerSemicontinuous c) (μ ν : ProbabilityMeasure Ω) :
    otCost c μ ν ≤
      ⨆ (φ : C(Ω, ℝ)) (ψ : C(Ω, ℝ)) (_ : (φ, ψ) ∈ dualConstraintSet c),
        ((∫ x, φ x ∂μ.toMeasure + ∫ y, ψ y ∂ν.toMeasure : ℝ) : EReal) := by
  obtain ⟨m, hm⟩ := bddBelow_of_lsc hc
  set D : EReal :=
    ⨆ (φ : C(Ω, ℝ)) (ψ : C(Ω, ℝ)) (_ : (φ, ψ) ∈ dualConstraintSet c),
      ((∫ x, φ x ∂μ.toMeasure + ∫ y, ψ y ∂ν.toMeasure : ℝ) : EReal)
  have hm_le_D : (m : EReal) ≤ D := by
    have hfeas0 : (ContinuousMap.const Ω m, (0 : C(Ω, ℝ))) ∈ dualConstraintSet c := by
      rw [mem_dualConstraintSet]; intro x y; simpa using hm (x, y)
    refine le_trans ?_ (le_iSup_of_le (ContinuousMap.const Ω m)
      (le_iSup_of_le (0 : C(Ω, ℝ)) (le_iSup_of_le hfeas0 le_rfl)))
    simp [integral_const]
  cases hD : D with
  | top => exact le_top
  | bot => exfalso; rw [hD] at hm_le_D; simp at hm_le_D
  | coe r =>
    rw [hD, EReal.coe_le_coe_iff] at hm_le_D
    rw [otCost_eq_add_transportCost (measurable_of_lsc hc) hm μ ν]
    have hr_split : (r : EReal) = (m : EReal) + ((ENNReal.ofReal (r - m) : ℝ≥0∞) : EReal) := by
      rw [ereal_coe_ennreal_ofReal_nonneg (sub_nonneg.mpr hm_le_D), ← EReal.coe_add]; congr 1; ring
    rw [hr_split]
    refine add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_) _
    rw [TauCeti.transportCost_eq_sSup_ofReal_kantorovichDualValue_continuous_of_lowerSemicontinuous
      (lowerSemicontinuous_ofReal_sub hc m)]
    refine sSup_le ?_; rintro q ⟨φ, ψ, hφ, hψ, hfeas, rfl⟩
    have hfeas_real : ∀ x y : Ω, φ x + ψ y ≤ c (x, y) - m :=
      (TauCeti.dualFeasible_ofReal_iff (fun z ↦ sub_nonneg.mpr (hm z)) φ ψ).mp hfeas
    let φ' : C(Ω, ℝ) := ⟨fun x ↦ φ x + m, hφ.add continuous_const⟩
    let ψ' : C(Ω, ℝ) := ⟨ψ, hψ⟩
    have hfeas' : (φ', ψ') ∈ dualConstraintSet c := by
      rw [mem_dualConstraintSet]; intro x y
      dsimp only [φ', ψ', ContinuousMap.coe_mk]; linarith [hfeas_real x y]
    have hleD : ((∫ x, φ' x ∂μ.toMeasure + ∫ y, ψ' y ∂ν.toMeasure : ℝ) : EReal) ≤ (r : EReal) :=
      hD ▸ le_iSup_of_le φ' (le_iSup_of_le ψ' (le_iSup_of_le hfeas' le_rfl))
    rw [EReal.coe_le_coe_iff] at hleD
    have hint_shift : ∫ x, φ' x ∂μ.toMeasure = (∫ x, φ x ∂μ.toMeasure) + m := by
      change ∫ x, (φ x + m) ∂μ.toMeasure = (∫ x, φ x ∂μ.toMeasure) + m
      rw [integral_add (hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const m), integral_const]; simp
    rw [TauCeti.kantorovichDualValue_def]; refine ENNReal.ofReal_le_ofReal ?_
    have hψ_eq : ∫ y, ψ' y ∂ν.toMeasure = ∫ y, ψ y ∂ν.toMeasure := rfl
    linarith [hleD, hint_shift, hψ_eq]

end StrongDualityHelpers

/-- **Strong duality and primal attainment** (Theorem 2.2, `thm:duality_general`,
`content.tex:129-131`, Appendix B `content_supplementary.tex:49-122`): for a compact nonempty
metric space `Ω` and lower semicontinuous unary and pairwise costs `fV, fE`, the local marginal
polytope relaxation `(R-P)` equals its dual `(R-D)` and attains its minimum at some
`μStar : V → ProbabilityMeasure Ω`. -/
theorem strong_duality_and_primal_existence {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MetricSpace Ω] [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (E : Finset (V × V)) {fV : V → Ω → ℝ} {fE : V × V → Ω × Ω → ℝ}
    (hfV : ∀ u, LowerSemicontinuous (fV u)) (hfE : ∀ e ∈ E, LowerSemicontinuous (fE e)) :
    localMarginalVal E fV fE = localMarginalDualVal E fV fE ∧
      ∃ μStar : V → ProbabilityMeasure Ω,
        localMarginalEnergy E fV fE μStar = localMarginalVal E fV fE := by
  classical
  let X := (V × V → C(Ω, ℝ)) × (V × V → C(Ω, ℝ))
  let Y := V → C(Ω, ℝ)
  let A : X →L[ℝ] Y := dualLinearCLM E
  let K : Set X := {p : X | ∀ e ∈ E, (p.1 e, p.2 e) ∈ dualConstraintSet (fE e)}
  let f : X → EReal := fun p ↦ if p ∈ K then 0 else ⊤
  let gReal : Y → ℝ := fun α ↦ ∑ u : V, -negSupportReal (α u) (fV u)
  let g : Y → EReal := fun α ↦ (gReal α : EReal)
  have hg_dualObj : ∀ φ ψ : V × V → C(Ω, ℝ), g (A (φ, ψ)) = -dualObjective E fV φ ψ := by
    intro φ ψ
    rw [dualObjective_def]
    simp_rw [fun u ↦ neg_probSupportFun_eq_negSupportReal (dualLinearOp E φ ψ u) (hfV u)]
    rw [← ereal_coe_finset_sum, ← EReal.coe_neg, ← Finset.sum_neg_distrib]
    change ((∑ u : V, -negSupportReal (A (φ, ψ) u) (fV u) : ℝ) : EReal) = _
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [dualLinearCLM_apply]
  have hprimal_eq : TauCeti.fenchelPrimalVal f g A = -localMarginalDualVal E fV fE := by
    rw [TauCeti.fenchelPrimalVal_def, localMarginalDualVal_def, ereal_neg_iSup]
    simp_rw [ereal_neg_iSup]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun φ ↦ le_iInf fun ψ ↦ le_iInf fun hfeas ↦ (iInf_le _ (φ, ψ)).trans ?_
      have hmem : (φ, ψ) ∈ K := hfeas
      simp [f, hmem, hg_dualObj φ ψ]
    · refine le_iInf fun ⟨φ, ψ⟩ ↦ ?_
      by_cases hmem : (φ, ψ) ∈ K
      · refine (iInf_le _ φ).trans ((iInf_le _ ψ).trans ((iInf_le _ hmem).trans ?_))
        simp [f, hmem, hg_dualObj φ ψ]
      · simp only [f, hmem, ↓reduceIte]
        rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  choose mE hmE using fun e : E ↦ bddBelow_of_lsc (hfE e.1 e.2)
  let φ₀ : V × V → C(Ω, ℝ) := fun e ↦ if h : e ∈ E then ContinuousMap.const Ω (mE ⟨e, h⟩) else 0
  let ψ₀ : V × V → C(Ω, ℝ) := fun _ ↦ 0
  have hx₀_mem : (φ₀, ψ₀) ∈ K := fun e he ↦ by
    rw [mem_dualConstraintSet]; intro x y; simpa [φ₀, ψ₀, he] using hmE ⟨e, he⟩ (x, y)
  have hf_conv : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} := by
    intro ⟨p₁, r₁⟩ hp₁ ⟨p₂, r₂⟩ hp₂ a b ha hb hab
    have hparse : ∀ (p : X) (r : ℝ), f p ≤ (r : EReal) → p ∈ K ∧ 0 ≤ r := fun p r hp ↦ by
      by_cases hm : p ∈ K
      · exact ⟨hm, by simpa [f, hm] using hp⟩
      · simp [f, hm] at hp
    obtain ⟨hp₁K, hp₁r⟩ := hparse p₁ r₁ hp₁; obtain ⟨hp₂K, hp₂r⟩ := hparse p₂ r₂ hp₂
    have hmem_comb : a • p₁ + b • p₂ ∈ K := fun e he ↦ by
      rw [mem_dualConstraintSet]; intro x y
      have h1 := mul_le_mul_of_nonneg_left (mem_dualConstraintSet.mp (hp₁K e he) x y) ha
      have h2 := mul_le_mul_of_nonneg_left (mem_dualConstraintSet.mp (hp₂K e he) x y) hb
      have h3 : a * fE e (x, y) + b * fE e (x, y) = fE e (x, y) := by rw [← add_mul, hab, one_mul]
      dsimp only at h1 h2
      change (a * p₁.1 e x + b * p₂.1 e x) + (a * p₁.2 e y + b * p₂.2 e y) ≤ fE e (x, y)
      linarith
    change f (a • p₁ + b • p₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
    simp only [f, hmem_comb, ↓reduceIte]
    exact EReal.coe_le_coe_iff.mpr (add_nonneg (mul_nonneg ha hp₁r) (mul_nonneg hb hp₂r))
  have hg_conv : Convex ℝ {p : Y × ℝ | g p.1 ≤ p.2} := by
    intro ⟨α₁, r₁⟩ h₁ ⟨α₂, r₂⟩ h₂ a b ha hb hab
    have h₁' : gReal α₁ ≤ r₁ := EReal.coe_le_coe_iff.mp h₁
    have h₂' : gReal α₂ ≤ r₂ := EReal.coe_le_coe_iff.mp h₂
    change ((gReal (a • α₁ + b • α₂) : ℝ) : EReal) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]
    have hterm : ∀ u : V, -negSupportReal ((a • α₁ + b • α₂) u) (fV u) ≤
        a * (-negSupportReal (α₁ u) (fV u)) + b * (-negSupportReal (α₂ u) (fV u)) := fun u ↦ by
      have hle : a * negSupportReal (α₁ u) (fV u) + b * negSupportReal (α₂ u) (fV u) ≤
          negSupportReal ((a • α₁ + b • α₂) u) (fV u) := by
        rw [negSupportReal_def ((a • α₁ + b • α₂) u)]
        refine le_ciInf fun x ↦ ?_
        have h1 := negSupportReal_le (hfV u) (α₁ u) x
        have h2 := negSupportReal_le (hfV u) (α₂ u) x
        have h3 : a * fV u x + b * fV u x = fV u x := by rw [← add_mul, hab, one_mul]
        change a * negSupportReal (α₁ u) (fV u) + b * negSupportReal (α₂ u) (fV u) ≤
          fV u x - (a * α₁ u x + b * α₂ u x)
        nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
      linarith
    calc gReal (a • α₁ + b • α₂)
        ≤ ∑ u : V, (a * (-negSupportReal (α₁ u) (fV u)) + b * (-negSupportReal (α₂ u) (fV u))) :=
          Finset.sum_le_sum fun u _ ↦ hterm u
      _ = a * gReal α₁ + b * gReal α₂ := by
          simp only [gReal, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ a * r₁ + b * r₂ :=
          add_le_add (mul_le_mul_of_nonneg_left h₁' ha) (mul_le_mul_of_nonneg_left h₂' hb)
  have hq : TauCeti.HasFenchelQualification f g A := by
    rw [TauCeti.hasFenchelQualification_iff]
    refine ⟨fun p ↦ by by_cases hm : p ∈ K <;> simp [f, hm],
      fun _ ↦ EReal.coe_ne_bot _, (φ₀, ψ₀), Metric.ball (A (φ₀, ψ₀)) 1,
      gReal (A (φ₀, ψ₀)) + (Fintype.card V : ℝ),
      Metric.ball_mem_nhds _ zero_lt_one, by simp [f, hx₀_mem], fun α hα ↦ ?_⟩
    rw [EReal.coe_le_coe_iff]
    have hnorm : ‖α - A (φ₀, ψ₀)‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hα
    have hterm : ∀ u : V,
        -negSupportReal (α u) (fV u) ≤ -negSupportReal (A (φ₀, ψ₀) u) (fV u) + 1 := fun u ↦ by
      have hle : negSupportReal (A (φ₀, ψ₀) u) (fV u) - 1 ≤ negSupportReal (α u) (fV u) := by
        rw [negSupportReal_def (α u)]
        refine le_ciInf fun x ↦ ?_
        have h1 := negSupportReal_le (hfV u) (A (φ₀, ψ₀) u) x
        have h2 : |α u x - A (φ₀, ψ₀) u x| ≤ 1 := by
          have ha1 := ContinuousMap.norm_coe_le_norm ((α - A (φ₀, ψ₀)) u) x
          have ha2 : ‖(α - A (φ₀, ψ₀)) u‖ ≤ ‖α - A (φ₀, ψ₀)‖ := norm_le_pi_norm _ u
          have ha3 : ‖(α - A (φ₀, ψ₀)) u x‖ = |α u x - A (φ₀, ψ₀) u x| := Real.norm_eq_abs _
          linarith
        linarith [le_of_abs_le h2]
      linarith
    calc gReal α
        ≤ ∑ u : V, (-negSupportReal (A (φ₀, ψ₀) u) (fV u) + 1) :=
          Finset.sum_le_sum fun u _ ↦ hterm u
      _ = gReal (A (φ₀, ψ₀)) + (Fintype.card V : ℝ) := by simp [gReal, Finset.sum_add_distrib]
  have hdual_ne_top : localMarginalDualVal E fV fE ≠ ⊤ :=
    ne_top_of_le_ne_top (localMarginalVal_ne_top_and_ne_bot E hfV hfE).1
      (localMarginalDualVal_le_localMarginalVal E hfV hfE)
  have hp_bot : TauCeti.fenchelPrimalVal f g A ≠ ⊥ := by
    rw [hprimal_eq]; intro hbot; exact hdual_ne_top (EReal.neg_eq_bot_iff.mp hbot)
  obtain ⟨yStar, _, hyStar⟩ := TauCeti.exists_fenchelDual_attainment hf_conv hg_conv hq hp_bot
  rw [hprimal_eq] at hyStar
  have hdual_eq : localMarginalDualVal E fV fE =
      TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar.comp A) +
        TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar := by
    simpa using congrArg Neg.neg hyStar
  have hf_conj_ne_bot :=
    TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing (f := f) (x := (φ₀, ψ₀))
      (by simp [f, hx₀_mem]) (-yStar.comp A)
  have hg_conj_ne_bot :=
    TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing (f := g) (x := (0 : Y))
      (EReal.coe_ne_top _) yStar
  have hg_conj_ne_top : TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar ≠ ⊤ := by
    intro htop; rw [htop, EReal.add_top_of_ne_bot hf_conj_ne_bot] at hdual_eq
    exact hdual_ne_top hdual_eq
  let Λ : V → StrongDual ℝ C(Ω, ℝ) := fun u ↦ yStar.comp (piSingleCLM u)
  have hyStar_sum : ∀ α : Y, yStar α = ∑ u : V, Λ u (α u) := fun α ↦ by
    conv_lhs => rw [← sum_piSingleCLM α]
    rw [map_sum]; rfl
  obtain ⟨M_g, hM_g⟩ : ∃ M_g : ℝ,
      TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar = (M_g : EReal) :=
    ⟨(TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar).toReal,
      (EReal.coe_toReal hg_conj_ne_top hg_conj_ne_bot).symm⟩
  have hΛ_bound : ∀ (u : V) (h : C(Ω, ℝ)),
      Λ u h - (-negSupportReal h (fV u)) ≤
        M_g + ∑ v ∈ Finset.univ.erase u, (-negSupportReal (0 : C(Ω, ℝ)) (fV v)) := by
    intro u h
    let α : Y := piSingleCLM u h
    have hle := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing g α yStar
    rw [hM_g] at hle
    have hgα : gReal α = -negSupportReal h (fV u) +
        ∑ v ∈ Finset.univ.erase u, (-negSupportReal (0 : C(Ω, ℝ)) (fV v)) := by
      simp only [gReal]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      congr 1
      · simp [α, piSingleCLM_apply]
      · exact Finset.sum_congr rfl fun v hv ↦ by
          simp [α, piSingleCLM_apply, (Finset.mem_erase.mp hv).1]
    rw [TauCeti.strongDualPairing_apply] at hle
    change ((Λ u h : ℝ) : EReal) - (gReal α : EReal) ≤ (M_g : EReal) at hle
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hgα] at hle; linarith
  have hΛ_one : ∀ u : V, Λ u (ContinuousMap.const Ω 1) = 1 := fun u ↦ by
    let B : ℝ := M_g + ∑ v ∈ Finset.univ.erase u, (-negSupportReal (0 : C(Ω, ℝ)) (fV v))
    have hconst_ns : ∀ t : ℝ,
        -negSupportReal (ContinuousMap.const Ω t) (fV u) =
          t - negSupportReal (0 : C(Ω, ℝ)) (fV u) := fun t ↦ by
      have hsub : (fun x : Ω ↦ fV u x - ContinuousMap.const Ω t x) =
          fun x ↦ (fV u x - (0 : C(Ω, ℝ)) x) + (-t) := funext fun x ↦ by simp [sub_eq_add_neg]
      have hinf : negSupportReal (ContinuousMap.const Ω t) (fV u) =
          negSupportReal (0 : C(Ω, ℝ)) (fV u) + (-t) := by
        rw [negSupportReal_def, negSupportReal_def, hsub]
        exact real_iInf_add_const_aux (bddBelow_sub_continuous (hfV u) 0) (-t)
      linarith
    have hlin : ∀ t : ℝ, t * (Λ u (ContinuousMap.const Ω 1) - 1) ≤
        B - negSupportReal (0 : C(Ω, ℝ)) (fV u) := fun t ↦ by
      have h1 := hΛ_bound u (t • ContinuousMap.const Ω 1)
      have hsmul : t • ContinuousMap.const Ω (1 : ℝ) = ContinuousMap.const Ω t := by ext x; simp
      rw [map_smul, smul_eq_mul, hsmul, hconst_ns t] at h1; linarith
    set d := Λ u (ContinuousMap.const Ω 1) - 1
    by_contra hne
    let C := B - negSupportReal (0 : C(Ω, ℝ)) (fV u)
    have hbad := hlin ((|C| + 1) / d)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne)] at hbad
    linarith [le_abs_self C]
  have hΛ_nonneg : ∀ (u : V) (h : C(Ω, ℝ)), (∀ x, 0 ≤ h x) → 0 ≤ Λ u h := fun u h hh ↦ by
    let B : ℝ := M_g + ∑ v ∈ Finset.univ.erase u, (-negSupportReal (0 : C(Ω, ℝ)) (fV v))
    have hneg_le : ∀ t : ℝ, 0 ≤ t →
        -negSupportReal ((-t) • h) (fV u) ≤ -negSupportReal (0 : C(Ω, ℝ)) (fV u) := fun t ht ↦ by
      have hle : negSupportReal (0 : C(Ω, ℝ)) (fV u) ≤ negSupportReal ((-t) • h) (fV u) := by
        rw [negSupportReal_def ((-t) • h)]
        refine le_ciInf fun x ↦ ?_
        have h1 := negSupportReal_le (hfV u) 0 x
        have h2 : 0 ≤ t * h x := mul_nonneg ht (hh x)
        change negSupportReal (0 : C(Ω, ℝ)) (fV u) ≤ fV u x - (-t * h x)
        simp only [ContinuousMap.zero_apply, sub_zero] at h1; linarith
      linarith
    by_contra hlt; push Not at hlt
    let C := B - negSupportReal (0 : C(Ω, ℝ)) (fV u)
    let t : ℝ := max 0 ((|C| + 1) / (-Λ u h))
    have h1 := hΛ_bound u ((-t) • h)
    have h2 := hneg_le t (le_max_left _ _)
    rw [map_smul, smul_eq_mul] at h1
    have h3 : |C| + 1 ≤ t * (-Λ u h) := (div_le_iff₀ (neg_pos.mpr hlt)).mp (le_max_right _ _)
    linarith [le_abs_self C]
  let Λpos : V → (C_c(Ω, ℝ) →ₚ[ℝ] ℝ) := fun u ↦
    { toFun := fun φ ↦ Λ u φ.toContinuousMap
      map_add' := fun φ₁ φ₂ ↦ map_add (Λ u) φ₁.toContinuousMap φ₂.toContinuousMap
      map_smul' := fun r φ ↦ map_smul (Λ u) r φ.toContinuousMap
      monotone' := fun φ₁ φ₂ hle ↦ by
        have hdiff := hΛ_nonneg u (φ₂.toContinuousMap - φ₁.toContinuousMap)
          fun x ↦ sub_nonneg.mpr (hle x)
        rw [map_sub] at hdiff; linarith }
  let μRaw : V → Measure Ω := fun u ↦ RealRMK.rieszMeasure (Λpos u)
  have hμRaw_int : ∀ (u : V) (h : C(Ω, ℝ)), ∫ x, h x ∂(μRaw u) = Λ u h := fun u h ↦
    RealRMK.integral_rieszMeasure (Λpos u) ⟨h, HasCompactSupport.of_compactSpace _⟩
  have hμRaw_prob : ∀ u : V, IsProbabilityMeasure (μRaw u) := fun u ↦ by
    constructor
    have hint1 : ∫ x, (ContinuousMap.const Ω (1 : ℝ)) x ∂(μRaw u) = 1 := by
      rw [hμRaw_int u (ContinuousMap.const Ω 1), hΛ_one u]
    have hint1' : ∫ _ : Ω, (1 : ℝ) ∂(μRaw u) = (μRaw u univ).toReal := by
      simp [integral_const, Measure.real]
    exact (ENNReal.toReal_eq_one_iff (μRaw u univ)).mp (hint1'.symm.trans hint1)
  let μStar : V → ProbabilityMeasure Ω := fun u ↦ ⟨μRaw u, hμRaw_prob u⟩
  have hg_conj_ge : ∑ u : V, erealIntegral (μStar u).toMeasure (fV u) ≤
      TauCeti.fenchelConjugate TauCeti.strongDualPairing g yStar := by
    have hterm : ∀ u : V, erealIntegral (μStar u).toMeasure (fV u) ≤
        ⨆ h : {h : C(Ω, ℝ) // True},
          ((Λ u h.1 - (-negSupportReal h.1 (fV u)) : ℝ) : EReal) := fun u ↦ by
      rw [erealIntegral_eq_iSup_continuous_le (μStar u) (hfV u)]
      refine iSup₂_le fun φ hφ ↦ le_trans ?_
        (le_iSup (fun h : {h : C(Ω, ℝ) // True} ↦
          ((Λ u h.1 - (-negSupportReal h.1 (fV u)) : ℝ) : EReal)) ⟨φ, trivial⟩)
      rw [EReal.coe_le_coe_iff, ← hμRaw_int u φ]
      have hns_nonneg : 0 ≤ negSupportReal φ (fV u) := by
        rw [negSupportReal_def]; exact le_ciInf fun x ↦ sub_nonneg.mpr (hφ x)
      change ∫ x, φ x ∂(μRaw u) ≤ ∫ x, φ x ∂(μRaw u) - (-negSupportReal φ (fV u))
      linarith
    refine (Finset.sum_le_sum fun u _ ↦ hterm u).trans
      ((sum_iSup_subtype_le Finset.univ (fun _ _ ↦ True) (fun _ _ ↦ ⟨0, trivial⟩)
        (fun u h ↦ Λ u h - (-negSupportReal h (fV u)))).trans (iSup₂_le fun α _ ↦ ?_))
    refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing g α yStar)
    rw [TauCeti.strongDualPairing_apply]
    change ((∑ u : V, (Λ u (α u) - (-negSupportReal (α u) (fV u))) : ℝ) : EReal) ≤
      ((yStar α : ℝ) : EReal) - (gReal α : EReal)
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hyStar_sum α]
    simp only [gReal, Finset.sum_sub_distrib, le_rfl]
  have hf_conj_ge : ∑ e ∈ E, otCost (fE e) (μStar e.1) (μStar e.2) ≤
      TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-yStar.comp A) := by
    have hterm : ∀ e ∈ E, otCost (fE e) (μStar e.1) (μStar e.2) ≤
        ⨆ p : {p : C(Ω, ℝ) × C(Ω, ℝ) // p ∈ dualConstraintSet (fE e)},
          ((∫ x, p.1.1 x ∂(μStar e.1).toMeasure + ∫ y, p.1.2 y ∂(μStar e.2).toMeasure : ℝ) :
            EReal) := fun e he ↦
      (otCost_le_iSup_dualConstraintSet (hfE e he) (μStar e.1) (μStar e.2)).trans
        (iSup_le fun φ ↦ iSup_le fun ψ ↦ iSup_le fun hfeas ↦
          le_iSup (fun p : {p : C(Ω, ℝ) × C(Ω, ℝ) // p ∈ dualConstraintSet (fE e)} ↦
            ((∫ x, p.1.1 x ∂(μStar e.1).toMeasure + ∫ y, p.1.2 y ∂(μStar e.2).toMeasure : ℝ) :
              EReal)) ⟨(φ, ψ), hfeas⟩)
    refine (Finset.sum_le_sum hterm).trans
      ((sum_iSup_subtype_le E (fun e p ↦ p ∈ dualConstraintSet (fE e))
        (fun e he ↦ ⟨(φ₀ e, ψ₀ e), hx₀_mem e he⟩)
        (fun e p ↦ ∫ x, p.1 x ∂(μStar e.1).toMeasure + ∫ y, p.2 y ∂(μStar e.2).toMeasure)).trans
        (iSup₂_le fun pair hpair ↦ ?_))
    let φ : V × V → C(Ω, ℝ) := fun e ↦ (pair e).1
    let ψ : V × V → C(Ω, ℝ) := fun e ↦ (pair e).2
    have hmemK : (φ, ψ) ∈ K := hpair
    refine le_trans ?_
      (TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f (φ, ψ) (-yStar.comp A))
    simp only [f, hmemK, ↓reduceIte, sub_zero, TauCeti.strongDualPairing_apply,
      ContinuousLinearMap.comp_apply, neg_apply, EReal.coe_le_coe_iff]
    rw [hyStar_sum (A (φ, ψ)), ← Finset.sum_neg_distrib]
    have hrewrite :
        ∑ u : V, -Λ u (A (φ, ψ) u) =
          ∑ u : V, -(∫ x, dualLinearOp E φ ψ u x ∂(μStar u).toMeasure) :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [dualLinearCLM_apply, ← hμRaw_int u (dualLinearOp E φ ψ u)]; rfl
    rw [hrewrite, sum_dualLinearOp_integral]
  have henergy_le_dual : localMarginalEnergy E fV fE μStar ≤ localMarginalDualVal E fV fE := by
    rw [localMarginalEnergy_def, hdual_eq, add_comm]
    exact add_le_add hf_conj_ge hg_conj_ge
  have hval_le_energy : localMarginalVal E fV fE ≤ localMarginalEnergy E fV fE μStar := by
    rw [localMarginalVal_def]; exact iInf_le _ μStar
  have hdual_le_val := localMarginalDualVal_le_localMarginalVal E hfV hfE
  exact ⟨le_antisymm (hval_le_energy.trans henergy_le_dual) hdual_le_val,
    ⟨μStar, le_antisymm (henergy_le_dual.trans hdual_le_val) hval_le_energy⟩⟩

/-! ### Part 2: Existence of `c`-concave dual maximizers (Theorem 2.4) -/

/-- Definition 2.3 remark (`content.tex:143`): when `c` is symmetric (`c (x, y) = c (y, x)`), the
`c`-transform and symmetric `c`-transform coincide. -/
theorem cTransform_eq_cTransformSymm_of_symm {Ω : Type*} {c : Ω × Ω → ℝ}
    (hc : ∀ x y : Ω, c (x, y) = c (y, x)) (f : Ω → EReal) :
    TauCeti.cTransform c f = TauCeti.cTransformSymm c f := by
  funext y
  simp [TauCeti.cTransform_apply, TauCeti.cTransformSymm_apply, hc]

section DualExistenceHelpers

private lemma modulus_lt_of_nonneg {ω : ℝ → ℝ} {t ε δ : ℝ} (ht0 : 0 ≤ t) (ht : t < δ)
    (h0 : ω 0 = 0) (hωδ : ∀ ⦃x : ℝ⦄, dist x 0 < δ → dist (ω x) (ω 0) < ε) : ω t < ε := by
  have h1 := hωδ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]; exact ht)
  rw [h0, Real.dist_eq, sub_zero] at h1; exact lt_of_le_of_lt (le_abs_self _) h1

private lemma continuous_of_hasModulusOfContinuity {Ω : Type*} [TopologicalSpace Ω]
    {d : Ω × Ω → ℝ} (hd_cont : Continuous d) (hd_nonneg : ∀ p, 0 ≤ d p)
    (hd_self : ∀ x, d (x, x) = 0) {ω : ℝ → ℝ} {g : Ω → ℝ}
    (hg : HasModulusOfContinuity d ω g) : Continuous g := by
  obtain ⟨_, hcont0, h0, hmod⟩ := hasModulusOfContinuity_iff.mp hg
  rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hωδ⟩ := Metric.continuousAt_iff.mp hcont0 ε hε
  have hmem : {y : Ω | d (x₀, y) < δ} ∈ 𝓝 x₀ :=
    (isOpen_Iio.preimage (hd_cont.comp (continuous_const.prodMk continuous_id))).mem_nhds
      (by simpa [hd_self x₀] using hδ)
  refine Filter.mem_of_superset hmem fun y hy ↦ ?_
  change dist (g y) (g x₀) < ε; rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (hmod x₀ y) (modulus_lt_of_nonneg (hd_nonneg _) hy h0 hωδ)

private lemma continuous_of_hasProdModulusOfContinuity {Ω : Type*} [TopologicalSpace Ω]
    {d : Ω × Ω → ℝ} (hd_cont : Continuous d) (hd_nonneg : ∀ p, 0 ≤ d p)
    (hd_self : ∀ x, d (x, x) = 0) {ω : ℝ → ℝ} {c : Ω × Ω → ℝ}
    (hc : HasProdModulusOfContinuity d ω c) : Continuous c := by
  obtain ⟨_, hcont0, h0, hmod1, hmod2⟩ := hasProdModulusOfContinuity_iff.mp hc
  rw [continuous_iff_continuousAt]; intro ⟨x₀, y₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hωδ⟩ := Metric.continuousAt_iff.mp hcont0 (ε / 2) (half_pos hε)
  have hU1 : IsOpen {p : Ω × Ω | d (p.1, x₀) < δ} :=
    isOpen_Iio.preimage (hd_cont.comp (continuous_fst.prodMk continuous_const))
  have hU2 : IsOpen {p : Ω × Ω | d (p.2, y₀) < δ} :=
    isOpen_Iio.preimage (hd_cont.comp (continuous_snd.prodMk continuous_const))
  have hmem : {p : Ω × Ω | d (p.1, x₀) < δ} ∩ {p : Ω × Ω | d (p.2, y₀) < δ} ∈ 𝓝 (x₀, y₀) :=
    (hU1.inter hU2).mem_nhds ⟨by simpa [hd_self x₀] using hδ, by simpa [hd_self y₀] using hδ⟩
  refine Filter.mem_of_superset hmem fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
  change dist (c (x, y)) (c (x₀, y₀)) < ε; rw [Real.dist_eq]
  calc |c (x, y) - c (x₀, y₀)|
      = |(c (x, y) - c (x₀, y)) + (c (x₀, y) - c (x₀, y₀))| := by ring_nf
    _ ≤ |c (x, y) - c (x₀, y)| + |c (x₀, y) - c (x₀, y₀)| := abs_add_le _ _
    _ ≤ ω (d (x, x₀)) + ω (d (y, y₀)) := add_le_add (hmod1 x x₀ y) (hmod2 x₀ y y₀)
    _ < ε / 2 + ε / 2 := add_lt_add (modulus_lt_of_nonneg (hd_nonneg _) hx h0 hωδ)
        (modulus_lt_of_nonneg (hd_nonneg _) hy h0 hωδ)
    _ = ε := add_halves ε

private lemma isCompact_modulus_Icc {Ω : Type*} [TopologicalSpace Ω]
    {d : Ω × Ω → ℝ} (hd_cont : Continuous d) (hd_nonneg : ∀ p, 0 ≤ d p)
    (hd_self : ∀ x, d (x, x) = 0) {ω : ℝ → ℝ} (hmono : MonotoneOn ω (Ici 0))
    (hcont0 : ContinuousAt ω 0) (h0 : ω 0 = 0) (a b : ℝ) :
    IsCompact {g : C(Ω, ℝ) | HasModulusOfContinuity d ω g ∧ ∀ x : Ω, g x ∈ Icc a b} := by
  let S : Set C(Ω, ℝ) := {g : C(Ω, ℝ) | HasModulusOfContinuity d ω g ∧ ∀ x : Ω, g x ∈ Icc a b}
  let T : Set (Ω → ℝ) := {f : Ω → ℝ | HasModulusOfContinuity d ω f ∧ ∀ x : Ω, f x ∈ Icc a b}
  have himg : ContinuousMap.toFun '' S = T := by
    ext f
    refine ⟨by rintro ⟨g, hg, rfl⟩; exact hg, fun ⟨hf_mod, hf_bd⟩ ↦
      ⟨⟨f, continuous_of_hasModulusOfContinuity hd_cont hd_nonneg hd_self hf_mod⟩,
        ⟨hf_mod, hf_bd⟩, rfl⟩⟩
  have hT_closed : IsClosed T := by
    have hT_eq : T = (⋂ x : Ω, ⋂ y : Ω, {f : Ω → ℝ | |f x - f y| ≤ ω (d (x, y))}) ∩
        (⋂ x : Ω, {f : Ω → ℝ | f x ∈ Icc a b}) := by
      ext f
      simp only [T, hasModulusOfContinuity_iff, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨⟨_, _, _, hm⟩, hb⟩ ↦ ⟨hm, hb⟩,
        fun ⟨hm, hb⟩ ↦ ⟨⟨hmono, hcont0, h0, hm⟩, hb⟩⟩
    rw [hT_eq]
    exact IsClosed.inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_Iic.preimage (((continuous_apply x).sub (continuous_apply y)).abs))
      (isClosed_iInter fun x ↦ isClosed_Icc.preimage (continuous_apply x))
  refine ArzelaAscoli.isCompact_of_equicontinuous S
    (himg ▸ IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hT_closed
      (fun f hf x _ ↦ hf.2 x)) ?_
  intro x₀; rw [Metric.equicontinuousAt_iff_right]; intro ε hε
  obtain ⟨δ, hδ, hωδ⟩ := Metric.continuousAt_iff.mp hcont0 ε hε
  have hmem : {y : Ω | d (x₀, y) < δ} ∈ 𝓝 x₀ :=
    (isOpen_Iio.preimage (hd_cont.comp (continuous_const.prodMk continuous_id))).mem_nhds
      (by simpa [hd_self x₀] using hδ)
  refine Filter.mem_of_superset hmem fun y hy ⟨g, hg⟩ ↦ ?_
  rw [Real.dist_eq]
  exact lt_of_le_of_lt ((hasModulusOfContinuity_iff.mp hg.1).2.2.2 x₀ y)
    (modulus_lt_of_nonneg (hd_nonneg _) hy h0 hωδ)

private lemma hasModulusOfContinuity_iInf_sub_left {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [Nonempty Ω] {d : Ω × Ω → ℝ} (hd_cont : Continuous d)
    (hd_nonneg : ∀ p, 0 ≤ d p) (hd_self : ∀ x, d (x, x) = 0) {ω : ℝ → ℝ} {c : Ω × Ω → ℝ}
    (hc : HasProdModulusOfContinuity d ω c) (φ : C(Ω, ℝ)) :
    HasModulusOfContinuity d ω (fun y : Ω ↦ ⨅ x : Ω, (c (x, y) - φ x)) := by
  have hc_cont := continuous_of_hasProdModulusOfContinuity hd_cont hd_nonneg hd_self hc
  obtain ⟨hmono, hcont0, h0, _, hmod2⟩ := hasProdModulusOfContinuity_iff.mp hc
  have hbd : ∀ y : Ω, BddBelow (range fun x : Ω ↦ c (x, y) - φ x) := fun y ↦
    bddBelow_sub_continuous
      (hc_cont.comp (continuous_id.prodMk continuous_const)).lowerSemicontinuous φ
  rw [hasModulusOfContinuity_iff]
  refine ⟨hmono, hcont0, h0, fun y₁ y₂ ↦ ?_⟩
  have h1 : (⨅ x : Ω, (c (x, y₁) - φ x)) - ω (d (y₁, y₂)) ≤ ⨅ x : Ω, (c (x, y₂) - φ x) :=
    le_ciInf fun x ↦ by linarith [ciInf_le (hbd y₁) x, le_of_abs_le (hmod2 x y₁ y₂)]
  have h2 : (⨅ x : Ω, (c (x, y₂) - φ x)) - ω (d (y₁, y₂)) ≤ ⨅ x : Ω, (c (x, y₁) - φ x) :=
    le_ciInf fun x ↦ by linarith [ciInf_le (hbd y₂) x, neg_le_of_abs_le (hmod2 x y₁ y₂)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma hasModulusOfContinuity_iInf_sub_right {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [Nonempty Ω] {d : Ω × Ω → ℝ} (hd_cont : Continuous d)
    (hd_nonneg : ∀ p, 0 ≤ d p) (hd_self : ∀ x, d (x, x) = 0) {ω : ℝ → ℝ} {c : Ω × Ω → ℝ}
    (hc : HasProdModulusOfContinuity d ω c) (ψ : C(Ω, ℝ)) :
    HasModulusOfContinuity d ω (fun x : Ω ↦ ⨅ y : Ω, (c (x, y) - ψ y)) := by
  have hc_cont := continuous_of_hasProdModulusOfContinuity hd_cont hd_nonneg hd_self hc
  obtain ⟨hmono, hcont0, h0, hmod1, _⟩ := hasProdModulusOfContinuity_iff.mp hc
  have hbd : ∀ x : Ω, BddBelow (range fun y : Ω ↦ c (x, y) - ψ y) := fun x ↦
    bddBelow_sub_continuous
      (hc_cont.comp (continuous_const.prodMk continuous_id)).lowerSemicontinuous ψ
  rw [hasModulusOfContinuity_iff]
  refine ⟨hmono, hcont0, h0, fun x₁ x₂ ↦ ?_⟩
  have h1 : (⨅ y : Ω, (c (x₁, y) - ψ y)) - ω (d (x₁, x₂)) ≤ ⨅ y : Ω, (c (x₂, y) - ψ y) :=
    le_ciInf fun y ↦ by linarith [ciInf_le (hbd x₁) y, le_of_abs_le (hmod1 x₁ x₂ y)]
  have h2 : (⨅ y : Ω, (c (x₂, y) - ψ y)) - ω (d (x₁, x₂)) ≤ ⨅ y : Ω, (c (x₁, y) - ψ y) :=
    le_ciInf fun y ↦ by linarith [ciInf_le (hbd x₂) y, neg_le_of_abs_le (hmod1 x₁ x₂ y)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma dualObjective_mono {V Ω : Type*} [Fintype V] [DecidableEq V] [MetricSpace Ω]
    [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω] (E : Finset (V × V))
    {fV : V → Ω → ℝ} (hfV : ∀ u, LowerSemicontinuous (fV u))
    {φ₁ ψ₁ φ₂ ψ₂ : V × V → C(Ω, ℝ)} (hφ : ∀ e ∈ E, ∀ x, φ₁ e x ≤ φ₂ e x)
    (hψ : ∀ e ∈ E, ∀ y, ψ₁ e y ≤ ψ₂ e y) :
    dualObjective E fV φ₁ ψ₁ ≤ dualObjective E fV φ₂ ψ₂ := by
  rw [dualObjective_def, dualObjective_def]
  simp_rw [fun u ↦ neg_probSupportFun_eq_negSupportReal (dualLinearOp E φ₁ ψ₁ u) (hfV u),
    fun u ↦ neg_probSupportFun_eq_negSupportReal (dualLinearOp E φ₂ ψ₂ u) (hfV u)]
  refine Finset.sum_le_sum fun u _ ↦ EReal.coe_le_coe_iff.mpr ?_
  rw [negSupportReal_def (dualLinearOp E φ₂ ψ₂ u)]
  refine le_ciInf fun x ↦ ?_
  have h1 := negSupportReal_le (hfV u) (dualLinearOp E φ₁ ψ₁ u) x
  have hA : dualLinearOp E φ₂ ψ₂ u x ≤ dualLinearOp E φ₁ ψ₁ u x := by
    simp only [dualLinearOp_apply]
    have hsum1 := Finset.sum_le_sum (s := E.filter fun e ↦ e.1 = u)
      fun e he ↦ hφ e (Finset.mem_filter.mp he).1 x
    have hsum2 := Finset.sum_le_sum (s := E.filter fun e ↦ e.2 = u)
      fun e he ↦ hψ e (Finset.mem_filter.mp he).1 x
    linarith
  linarith

private lemma dualObjective_shift_const {V Ω : Type*} [Fintype V] [DecidableEq V] [MetricSpace Ω]
    [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω] (E : Finset (V × V))
    {fV : V → Ω → ℝ} (hfV : ∀ u, LowerSemicontinuous (fV u))
    (φ ψ : V × V → C(Ω, ℝ)) (c : V × V → ℝ) :
    dualObjective E fV (fun e ↦ φ e - ContinuousMap.const Ω (c e))
      (fun e ↦ ψ e + ContinuousMap.const Ω (c e)) = dualObjective E fV φ ψ := by
  rw [dualObjective_def, dualObjective_def]
  simp_rw [fun u ↦ neg_probSupportFun_eq_negSupportReal _ (hfV u), ← ereal_coe_finset_sum]
  congr 1
  have hshift : ∀ u : V,
      negSupportReal (dualLinearOp E (fun e ↦ φ e - ContinuousMap.const Ω (c e))
        (fun e ↦ ψ e + ContinuousMap.const Ω (c e)) u) (fV u) =
      negSupportReal (dualLinearOp E φ ψ u) (fV u) +
        (∑ e ∈ E.filter (fun e ↦ e.2 = u), c e - ∑ e ∈ E.filter (fun e ↦ e.1 = u), c e) := by
    intro u; rw [negSupportReal_def, negSupportReal_def]
    have hpt : (fun x : Ω ↦ fV u x - dualLinearOp E (fun e ↦ φ e - ContinuousMap.const Ω (c e))
        (fun e ↦ ψ e + ContinuousMap.const Ω (c e)) u x) =
        fun x ↦ (fV u x - dualLinearOp E φ ψ u x) +
          (∑ e ∈ E.filter (fun e ↦ e.2 = u), c e - ∑ e ∈ E.filter (fun e ↦ e.1 = u), c e) := by
      ext x; simp [dualLinearOp_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
    rw [hpt]
    exact real_iInf_add_const_aux (bddBelow_sub_continuous (hfV u) (dualLinearOp E φ ψ u)) _
  simp_rw [hshift, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 := Finset.sum_fiberwise_of_maps_to (s := E) (g := Prod.fst) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _) c
  have h2 := Finset.sum_fiberwise_of_maps_to (s := E) (g := Prod.snd) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _) c
  rw [h1, h2, sub_self, add_zero]

private lemma continuous_negSupportReal {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    {f : Ω → ℝ} (hf : LowerSemicontinuous f) :
    Continuous (fun α : C(Ω, ℝ) ↦ negSupportReal α f) := by
  rw [Metric.continuous_iff]; intro α ε hε; refine ⟨ε, hε, fun β hβ ↦ ?_⟩
  have hle : ∀ γ₁ γ₂ : C(Ω, ℝ),
      negSupportReal γ₁ f - negSupportReal γ₂ f ≤ ‖γ₁ - γ₂‖ := fun γ₁ γ₂ ↦ by
    have h1 : negSupportReal γ₁ f - ‖γ₁ - γ₂‖ ≤ negSupportReal γ₂ f := by
      rw [negSupportReal_def γ₂]; refine le_ciInf fun x ↦ ?_
      have hx := negSupportReal_le hf γ₁ x
      have hnorm : |γ₁ x - γ₂ x| ≤ ‖γ₁ - γ₂‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (γ₁ - γ₂) x
      linarith [neg_le_of_abs_le hnorm]
    linarith
  rw [Real.dist_eq]; rw [dist_eq_norm] at hβ
  have h1 := hle β α; have h2 := hle α β; rw [norm_sub_rev] at h2
  exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith, h1⟩) hβ

private lemma continuous_eval_at {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] (x : Ω) :
    Continuous (fun g : C(Ω, ℝ) ↦ g x) := by
  rw [Metric.continuous_iff]; intro g ε hε; refine ⟨ε, hε, fun h hh ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hh
  have h1 : |h x - g x| ≤ ‖h - g‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (h - g) x
  exact lt_of_le_of_lt h1 hh

end DualExistenceHelpers

/-- **Existence of `c`-concave dual maximizers** (Theorem 2.4, `thm:duality_existence`,
`content.tex:146-148`, Appendix C `content_supplementary.tex:124-156`): parameterized by a
continuous distance function `d : Ω × Ω → ℝ` (`0 ≤ d`, `d(x, x) = 0`), if each pairwise cost `fE e`
admits modulus of continuity `ω e` with respect to `d` and each `fV u` is lower semicontinuous,
then `(R-D)` attains its maximum at a `c`-concave pair `(φStar, ψStar)` with `ψStar_e = φStar_e^c`
inheriting the continuity moduli `ω e`. -/
theorem dual_maximizer_existence_cConcave {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MetricSpace Ω] [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (E : Finset (V × V)) (d : Ω × Ω → ℝ) (hd_cont : Continuous d) (hd_nonneg : ∀ p, 0 ≤ d p)
    (hd_self : ∀ x, d (x, x) = 0) (ω : V × V → ℝ → ℝ)
    {fV : V → Ω → ℝ} {fE : V × V → Ω × Ω → ℝ}
    (hfV : ∀ u, LowerSemicontinuous (fV u))
    (hfE_mod : ∀ e ∈ E, HasProdModulusOfContinuity d (ω e) (fE e)) :
    ∃ φStar ψStar : V × V → C(Ω, ℝ),
      (∀ e ∈ E, (φStar e, ψStar e) ∈ dualConstraintSet (fE e)) ∧
      dualObjective E fV φStar ψStar = localMarginalDualVal E fV fE ∧
      (∀ e ∈ E, TauCeti.IsCConcave (fE e) (fun x ↦ (φStar e x : EReal))) ∧
      (∀ e ∈ E, ∀ y : Ω,
        (ψStar e y : EReal) = TauCeti.cTransform (fE e) (fun x ↦ (φStar e x : EReal)) y) ∧
      (∀ e ∈ E, HasModulusOfContinuity d (ω e) (φStar e) ∧
        HasModulusOfContinuity d (ω e) (ψStar e)) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  obtain ⟨D, hD⟩ := isCompact_univ.bddAbove_image hd_cont.continuousOn
  have hD_ge : ∀ p : Ω × Ω, d p ≤ D := fun p ↦ hD ⟨p, mem_univ _, rfl⟩
  have hfE_cont : ∀ e ∈ E, Continuous (fE e) := fun e he ↦
    continuous_of_hasProdModulusOfContinuity hd_cont hd_nonneg hd_self (hfE_mod e he)
  choose M_e hM_e using fun e : E ↦
    isCompact_univ.bddAbove_image (hfE_cont e.1 e.2).abs.continuousOn
  let M : V × V → ℝ := fun e ↦ if h : e ∈ E then M_e ⟨e, h⟩ else 0
  have hM_bound : ∀ e ∈ E, ∀ p : Ω × Ω, |fE e p| ≤ M e := fun e he p ↦ by
    simpa [M, he] using hM_e ⟨e, he⟩ ⟨p, mem_univ _, rfl⟩
  let cTransPsi : (V × V → C(Ω, ℝ)) → V × V → C(Ω, ℝ) := fun φ e ↦
    if he : e ∈ E then
      ⟨fun y ↦ ⨅ x : Ω, (fE e (x, y) - φ e x),
        continuous_of_hasModulusOfContinuity hd_cont hd_nonneg hd_self
          (hasModulusOfContinuity_iInf_sub_left hd_cont hd_nonneg hd_self (hfE_mod e he) (φ e))⟩
    else 0
  let cTransPhi : (V × V → C(Ω, ℝ)) → V × V → C(Ω, ℝ) := fun φ e ↦
    if he : e ∈ E then
      ⟨fun x ↦ ⨅ y : Ω, (fE e (x, y) - cTransPsi φ e y),
        continuous_of_hasModulusOfContinuity hd_cont hd_nonneg hd_self
          (hasModulusOfContinuity_iInf_sub_right hd_cont hd_nonneg hd_self
            (hfE_mod e he) (cTransPsi φ e))⟩
    else 0
  have hbd_left : ∀ (e : V × V) (he : e ∈ E) (φ : C(Ω, ℝ)) (y : Ω),
      BddBelow (range fun x : Ω ↦ fE e (x, y) - φ x) := fun e he φ y ↦
    bddBelow_sub_continuous
      ((hfE_cont e he).comp (continuous_id.prodMk continuous_const)).lowerSemicontinuous φ
  have hbd_right : ∀ (e : V × V) (he : e ∈ E) (ψ : C(Ω, ℝ)) (x : Ω),
      BddBelow (range fun y : Ω ↦ fE e (x, y) - ψ y) := fun e he ψ x ↦
    bddBelow_sub_continuous
      ((hfE_cont e he).comp (continuous_const.prodMk continuous_id)).lowerSemicontinuous ψ
  have hcTrans_psi_eq : ∀ (φ : V × V → C(Ω, ℝ)) (e : V × V) (he : e ∈ E) (y : Ω),
      (cTransPsi φ e y : EReal) = TauCeti.cTransform (fE e) (fun x ↦ (φ e x : EReal)) y := by
    intro φ e he y; simp only [cTransPsi, he, ↓reduceDIte, ContinuousMap.coe_mk]
    exact (TauCeti.cTransform_coe (fE e) (φ e) y (hbd_left e he (φ e) y)).symm
  have hcTrans_phi_eq : ∀ (φ : V × V → C(Ω, ℝ)) (e : V × V) (he : e ∈ E) (x : Ω),
      (cTransPhi φ e x : EReal) =
        TauCeti.cTransformSymm (fE e) (fun y ↦ (cTransPsi φ e y : EReal)) x := by
    intro φ e he x; simp only [cTransPhi, he, ↓reduceDIte, ContinuousMap.coe_mk]
    exact (TauCeti.cTransformSymm_coe (fE e) (cTransPsi φ e) x
      (hbd_right e he (cTransPsi φ e) x)).symm
  have hcTrans_feas : ∀ (φ : V × V → C(Ω, ℝ)) (e : V × V) (he : e ∈ E),
      (cTransPhi φ e, cTransPsi φ e) ∈ dualConstraintSet (fE e) := fun φ e he ↦ by
    rw [mem_dualConstraintSet]; intro x y
    have h1 := TauCeti.cTransformSymm_add_le (fE e) (fun z ↦ (cTransPsi φ e z : EReal)) x y
    rwa [← hcTrans_phi_eq φ e he x, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  have hcTrans_mod : ∀ (φ : V × V → C(Ω, ℝ)) (e : V × V) (he : e ∈ E),
      HasModulusOfContinuity d (ω e) (cTransPhi φ e) ∧
        HasModulusOfContinuity d (ω e) (cTransPsi φ e) := fun φ e he ↦
    ⟨by simpa only [cTransPhi, he, ↓reduceDIte, ContinuousMap.coe_mk] using
        hasModulusOfContinuity_iInf_sub_right hd_cont hd_nonneg hd_self
          (hfE_mod e he) (cTransPsi φ e),
     by simpa only [cTransPsi, he, ↓reduceDIte, ContinuousMap.coe_mk] using
        hasModulusOfContinuity_iInf_sub_left hd_cont hd_nonneg hd_self (hfE_mod e he) (φ e)⟩
  have hcTrans_conc : ∀ (φ : V × V → C(Ω, ℝ)) (e : V × V) (he : e ∈ E),
      TauCeti.IsCConcave (fE e) (fun x ↦ (cTransPhi φ e x : EReal)) ∧
        ∀ y : Ω, (cTransPsi φ e y : EReal) =
          TauCeti.cTransform (fE e) (fun x ↦ (cTransPhi φ e x : EReal)) y := fun φ e he ↦ by
    have hfun_phi : (fun x ↦ (cTransPhi φ e x : EReal)) =
        TauCeti.cTransformSymm (fE e) (fun y ↦ (cTransPsi φ e y : EReal)) :=
      funext (hcTrans_phi_eq φ e he)
    have hfun_psi : (fun y ↦ (cTransPsi φ e y : EReal)) =
        TauCeti.cTransform (fE e) (fun x ↦ (φ e x : EReal)) := funext (hcTrans_psi_eq φ e he)
    refine ⟨hfun_phi ▸ TauCeti.isCConcave_cTransformSymm (fE e) _, fun y ↦ ?_⟩
    rw [hcTrans_psi_eq φ e he y, hfun_phi, hfun_psi]
    exact (congrFun (TauCeti.cTransform_cTransformSymm_cTransform (fE e)
      (fun x ↦ (φ e x : EReal))) y).symm
  have hcTrans_ge : ∀ (φ ψ : V × V → C(Ω, ℝ)) (_ : ∀ e ∈ E, (φ e, ψ e) ∈ dualConstraintSet (fE e)),
      (∀ e ∈ E, ∀ x, φ e x ≤ cTransPhi φ e x) ∧ (∀ e ∈ E, ∀ y, ψ e y ≤ cTransPsi φ e y) := by
    intro φ ψ hfeas
    refine ⟨fun e he x ↦ ?_, fun e he y ↦ ?_⟩
    · have hle := TauCeti.le_cTransformSymm_cTransform (fE e) (fun z ↦ (φ e z : EReal)) x
      have hfun_psi : TauCeti.cTransform (fE e) (fun z ↦ (φ e z : EReal)) =
          fun y ↦ (cTransPsi φ e y : EReal) := (funext (hcTrans_psi_eq φ e he)).symm
      rwa [hfun_psi, ← hcTrans_phi_eq φ e he x, EReal.coe_le_coe_iff] at hle
    · have hle : (fun z ↦ (ψ e z : EReal)) ≤ TauCeti.cTransform (fE e) (fun z ↦ (φ e z : EReal)) :=
        TauCeti.le_cTransform_iff.mpr fun x' y' ↦ by
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]
          exact mem_dualConstraintSet.mp (hfeas e he) x' y'
      have hy := hle y
      rwa [← hcTrans_psi_eq φ e he y, EReal.coe_le_coe_iff] at hy
  let K1 : V × V → Set C(Ω, ℝ) := fun e ↦
    if e ∈ E then
      {g : C(Ω, ℝ) | HasModulusOfContinuity d (ω e) g ∧ ∀ x : Ω, g x ∈ Icc (-(ω e D)) (ω e D)}
    else {0}
  let K2 : V × V → Set C(Ω, ℝ) := fun e ↦
    if e ∈ E then
      {g : C(Ω, ℝ) | HasModulusOfContinuity d (ω e) g ∧
        ∀ y : Ω, g y ∈ Icc (-M e - ω e D) (M e)}
    else {0}
  let S : Set ((V × V → C(Ω, ℝ)) × (V × V → C(Ω, ℝ))) :=
    ((Set.univ.pi K1) ×ˢ (Set.univ.pi K2)) ∩
      {p | ∀ e ∈ E, (p.1 e, p.2 e) ∈ dualConstraintSet (fE e)}
  have hKprod_compact : IsCompact ((Set.univ.pi K1) ×ˢ (Set.univ.pi K2)) := by
    refine (isCompact_univ_pi fun e ↦ ?_).prod (isCompact_univ_pi fun e ↦ ?_)
    · by_cases he : e ∈ E
      · obtain ⟨hm, hc0, h0, _⟩ := hasProdModulusOfContinuity_iff.mp (hfE_mod e he)
        simpa [K1, he] using
          isCompact_modulus_Icc hd_cont hd_nonneg hd_self hm hc0 h0 (-(ω e D)) (ω e D)
      · simp [K1, he]
    · by_cases he : e ∈ E
      · obtain ⟨hm, hc0, h0, _⟩ := hasProdModulusOfContinuity_iff.mp (hfE_mod e he)
        simpa [K2, he] using
          isCompact_modulus_Icc hd_cont hd_nonneg hd_self hm hc0 h0 (-M e - ω e D) (M e)
      · simp [K2, he]
  have hfeas_closed :
      IsClosed {p : (V × V → C(Ω, ℝ)) × (V × V → C(Ω, ℝ)) |
        ∀ e ∈ E, (p.1 e, p.2 e) ∈ dualConstraintSet (fE e)} := by
    have heq : {p : (V × V → C(Ω, ℝ)) × (V × V → C(Ω, ℝ)) |
        ∀ e ∈ E, (p.1 e, p.2 e) ∈ dualConstraintSet (fE e)} =
        ⋂ e ∈ E, ⋂ x : Ω, ⋂ y : Ω, {p | p.1 e x + p.2 e y ≤ fE e (x, y)} := by
      ext p; simp only [mem_ofPred_eq, mem_dualConstraintSet, mem_iInter]
    rw [heq]
    refine isClosed_biInter fun e _ ↦ isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
    exact isClosed_Iic.preimage
      (((continuous_eval_at x).comp ((continuous_apply e).comp continuous_fst)).add
        ((continuous_eval_at y).comp ((continuous_apply e).comp continuous_snd)))
  have hS_compact : IsCompact S := hKprod_compact.inter_right hfeas_closed
  have himprove : ∀ φ ψ : V × V → C(Ω, ℝ),
      (∀ e ∈ E, (φ e, ψ e) ∈ dualConstraintSet (fE e)) →
      ∃ p ∈ S, dualObjective E fV φ ψ ≤ dualObjective E fV p.1 p.2 := by
    intro φ ψ hfeas
    let cShift : V × V → ℝ := fun e ↦ if e ∈ E then cTransPhi φ e x₀ else 0
    let φ' : V × V → C(Ω, ℝ) := fun e ↦
      if e ∈ E then cTransPhi φ e - ContinuousMap.const Ω (cShift e) else 0
    let ψ' : V × V → C(Ω, ℝ) := fun e ↦
      if e ∈ E then cTransPsi φ e + ContinuousMap.const Ω (cShift e) else 0
    have hmemS : (φ', ψ') ∈ S := by
      refine ⟨⟨fun e _ ↦ ?_, fun e _ ↦ ?_⟩, fun e he ↦ ?_⟩
      · by_cases he : e ∈ E
        · simp only [K1, φ', he, ↓reduceIte, mem_ofPred_eq, hasModulusOfContinuity_iff]
          obtain ⟨hm, hc0, h0, hmod⟩ := hasModulusOfContinuity_iff.mp (hcTrans_mod φ e he).1
          refine ⟨⟨hm, hc0, h0, fun x y ↦ by simpa using hmod x y⟩, fun x ↦ ?_⟩
          have h0x : (cTransPhi φ e - ContinuousMap.const Ω (cShift e)) x =
              cTransPhi φ e x - cTransPhi φ e x₀ := by simp [cShift, he]
          rw [h0x]
          exact abs_le.mp ((hmod x x₀).trans (hm (hd_nonneg (x, x₀))
            ((hd_nonneg (x, x₀)).trans (hD_ge (x, x₀))) (hD_ge (x, x₀))))
        · simp [K1, φ', he]
      · by_cases he : e ∈ E
        · simp only [K2, ψ', he, ↓reduceIte, mem_ofPred_eq, hasModulusOfContinuity_iff]
          obtain ⟨hm, hc0, h0, hmod⟩ := hasModulusOfContinuity_iff.mp (hcTrans_mod φ e he).2
          have hmod_phi := (hasModulusOfContinuity_iff.mp (hcTrans_mod φ e he).1).2.2.2
          refine ⟨⟨hm, hc0, h0, fun x y ↦ by simpa using hmod x y⟩, fun y ↦ ?_⟩
          have hval : (cTransPsi φ e + ContinuousMap.const Ω (cShift e)) y =
              cTransPsi φ e y + cTransPhi φ e x₀ := by simp [cShift, he]
          rw [hval]
          refine ⟨?_, ?_⟩
          · have hct := (hcTrans_conc φ e he).2 y
            rw [TauCeti.cTransform_coe (fE e) (cTransPhi φ e) y
              (hbd_left e he (cTransPhi φ e) y), EReal.coe_eq_coe_iff] at hct
            have hle : -M e - ω e D - cTransPhi φ e x₀ ≤ cTransPsi φ e y := by
              rw [hct]
              refine le_ciInf fun x ↦ ?_
              have h2 : |cTransPhi φ e x - cTransPhi φ e x₀| ≤ ω e D :=
                (hmod_phi x x₀).trans (hm (hd_nonneg (x, x₀))
                  ((hd_nonneg (x, x₀)).trans (hD_ge (x, x₀))) (hD_ge (x, x₀)))
              linarith [neg_le_of_abs_le (hM_bound e he (x, y)), le_of_abs_le h2]
            linarith
          · have h1 := mem_dualConstraintSet.mp (hcTrans_feas φ e he) x₀ y
            have h2 := le_of_abs_le (hM_bound e he (x₀, y))
            linarith
        · simp [K2, ψ', he]
      · rw [mem_dualConstraintSet]; intro x y
        simp only [φ', ψ', he, ↓reduceIte, ContinuousMap.sub_apply, ContinuousMap.add_apply,
          ContinuousMap.const_apply]
        linarith [mem_dualConstraintSet.mp (hcTrans_feas φ e he) x y]
    refine ⟨(φ', ψ'), hmemS, ?_⟩
    have hstep1 := dualObjective_mono E hfV (hcTrans_ge φ ψ hfeas).1 (hcTrans_ge φ ψ hfeas).2
    have hstep2 := (dualObjective_shift_const E hfV (cTransPhi φ) (cTransPsi φ) cShift).symm
    have hstep3 : dualObjective E fV (fun e ↦ cTransPhi φ e - ContinuousMap.const Ω (cShift e))
        (fun e ↦ cTransPsi φ e + ContinuousMap.const Ω (cShift e)) = dualObjective E fV φ' ψ' :=
      le_antisymm
        (dualObjective_mono E hfV (fun e he _ ↦ by simp [φ', he]) (fun e he _ ↦ by simp [ψ', he]))
        (dualObjective_mono E hfV (fun e he _ ↦ by simp [φ', he]) (fun e he _ ↦ by simp [ψ', he]))
    exact hstep1.trans (le_of_eq (hstep2.trans hstep3))
  have hS_nonempty : S.Nonempty := by
    obtain ⟨p, hp, _⟩ := himprove (fun e ↦ ContinuousMap.const Ω (-M e)) (fun _ ↦ 0) fun e he ↦ by
      rw [mem_dualConstraintSet]; intro x y; simp only [ContinuousMap.const_apply,
        ContinuousMap.zero_apply, add_zero]; linarith [neg_le_of_abs_le (hM_bound e he (x, y))]
    exact ⟨p, hp⟩
  let dualObjReal : ((V × V → C(Ω, ℝ)) × (V × V → C(Ω, ℝ))) → ℝ := fun p ↦
    ∑ u : V, negSupportReal (dualLinearCLM E p u) (fV u)
  have hdualObjReal_eq : ∀ p : (V × V → C(Ω, ℝ)) × (V × V → C(Ω, ℝ)),
      dualObjective E fV p.1 p.2 = (dualObjReal p : EReal) := fun ⟨φ, ψ⟩ ↦ by
    rw [dualObjective_def]
    simp_rw [fun u ↦ neg_probSupportFun_eq_negSupportReal (dualLinearOp E φ ψ u) (hfV u),
      ← ereal_coe_finset_sum]
    congr 1; exact Finset.sum_congr rfl fun u _ ↦ by rw [dualLinearCLM_apply]
  have hdualObjReal_cont : Continuous dualObjReal :=
    Finset.induction_on (motive := fun s ↦
        Continuous (fun p : (V × V → C(Ω, ℝ)) × (V × V → C(Ω, ℝ)) ↦
          ∑ u ∈ s, negSupportReal (dualLinearCLM E p u) (fV u)))
      Finset.univ (by simpa using continuous_const) fun a t ha ih ↦ by
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_negSupportReal (hfV a)).comp
          ((continuous_apply a).comp (dualLinearCLM E).continuous)).add ih
  obtain ⟨⟨φ₁, ψ₁⟩, hmem₁, hmax₁⟩ :=
    hS_compact.exists_isMaxOn hS_nonempty hdualObjReal_cont.continuousOn
  have hfeas₁ : ∀ e ∈ E, (φ₁ e, ψ₁ e) ∈ dualConstraintSet (fE e) := hmem₁.2
  have hopt₁ : dualObjective E fV φ₁ ψ₁ = localMarginalDualVal E fV fE := by
    refine le_antisymm (localMarginalDualVal_def E fV fE ▸
      le_iSup_of_le φ₁ (le_iSup_of_le ψ₁ (le_iSup_of_le hfeas₁ le_rfl))) ?_
    rw [localMarginalDualVal_def]; refine iSup_le fun φ ↦ iSup_le fun ψ ↦ iSup_le fun hfeas ↦ ?_
    obtain ⟨p, hpS, hpge⟩ := himprove φ ψ hfeas
    refine hpge.trans ?_
    rw [hdualObjReal_eq p, hdualObjReal_eq (φ₁, ψ₁), EReal.coe_le_coe_iff]; exact hmax₁ hpS
  have hoptStar : dualObjective E fV (cTransPhi φ₁) (cTransPsi φ₁) =
      localMarginalDualVal E fV fE :=
    le_antisymm (localMarginalDualVal_def E fV fE ▸
      le_iSup_of_le (cTransPhi φ₁) (le_iSup_of_le (cTransPsi φ₁)
        (le_iSup_of_le (hcTrans_feas φ₁) le_rfl)))
      (hopt₁ ▸ dualObjective_mono E hfV (hcTrans_ge φ₁ ψ₁ hfeas₁).1 (hcTrans_ge φ₁ ψ₁ hfeas₁).2)
  exact ⟨cTransPhi φ₁, cTransPsi φ₁, hcTrans_feas φ₁, hoptStar,
    fun e he ↦ (hcTrans_conc φ₁ e he).1, fun e he ↦ (hcTrans_conc φ₁ e he).2, hcTrans_mod φ₁⟩

/-- Specialization of `dual_maximizer_existence_cConcave` (Theorem 2.4) to the ambient metric
`dist` on a compact nonempty metric space `Ω`. -/
theorem dual_maximizer_existence_cConcave_dist {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MetricSpace Ω] [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (E : Finset (V × V)) (ω : V × V → ℝ → ℝ)
    {fV : V → Ω → ℝ} {fE : V × V → Ω × Ω → ℝ}
    (hfV : ∀ u, LowerSemicontinuous (fV u))
    (hfE_mod : ∀ e ∈ E, HasProdModulusOfContinuity (fun p : Ω × Ω ↦ dist p.1 p.2) (ω e) (fE e)) :
    ∃ φStar ψStar : V × V → C(Ω, ℝ),
      (∀ e ∈ E, (φStar e, ψStar e) ∈ dualConstraintSet (fE e)) ∧
      dualObjective E fV φStar ψStar = localMarginalDualVal E fV fE ∧
      (∀ e ∈ E, TauCeti.IsCConcave (fE e) (fun x ↦ (φStar e x : EReal))) ∧
      (∀ e ∈ E, ∀ y : Ω,
        (ψStar e y : EReal) = TauCeti.cTransform (fE e) (fun x ↦ (φStar e x : EReal)) y) ∧
      (∀ e ∈ E,
        HasModulusOfContinuity (fun p : Ω × Ω ↦ dist p.1 p.2) (ω e) (φStar e) ∧
        HasModulusOfContinuity (fun p : Ω × Ω ↦ dist p.1 p.2) (ω e) (ψStar e)) :=
  dual_maximizer_existence_cConcave E (fun p : Ω × Ω ↦ dist p.1 p.2) continuous_dist
    (fun _ ↦ dist_nonneg) dist_self ω hfV hfE_mod

/-! ### Part 3: Kantorovich–Rubinstein metric dual (Corollary 2.5) -/

/-- **Kantorovich–Rubinstein duality and attainment** (Corollary 2.5, `thm:duality_metric`,
`content.tex:165-167`): for any continuous pseudometric `d : Ω × Ω → ℝ` on a compact nonempty
metric space `Ω` and lower semicontinuous unary costs `fV`, the local marginal polytope relaxation
`(R-P)` with pairwise costs `d` equals the reduced `1`-Lipschitz dual `(mR-D)`, and both primal
and dual optimal values are attained. -/
theorem metric_duality_and_attainment {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MetricSpace Ω] [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (E : Finset (V × V)) (d : Ω × Ω → ℝ) (hd_cont : Continuous d)
    (hd_self : ∀ x, d (x, x) = 0) (hd_symm : ∀ x y, d (x, y) = d (y, x))
    (hd_tri : ∀ x y z, d (x, z) ≤ d (x, y) + d (y, z))
    {fV : V → Ω → ℝ} (hfV : ∀ u, LowerSemicontinuous (fV u)) :
    localMarginalVal E fV (fun _ ↦ d) = metricDualVal E fV d ∧
      (∃ μStar : V → ProbabilityMeasure Ω,
        localMarginalEnergy E fV (fun _ ↦ d) μStar = localMarginalVal E fV (fun _ ↦ d)) ∧
      (∃ φStar : V × V → C(Ω, ℝ),
        (∀ e ∈ E, IsOneLipschitz d (φStar e)) ∧
        metricDualObjective E fV φStar = metricDualVal E fV d) := by
  have hd_nonneg : ∀ p : Ω × Ω, 0 ≤ d p := fun ⟨x, y⟩ ↦ by
    have h1 := hd_tri x y x; rw [hd_self x, hd_symm y x] at h1; linarith
  have hd_mod : HasProdModulusOfContinuity d id d := by
    rw [hasProdModulusOfContinuity_iff]
    refine ⟨monotoneOn_id, continuousAt_id, rfl, fun x₁ x₂ y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩
    · dsimp only [id]
      exact abs_le.mpr ⟨by linarith [hd_tri x₂ x₁ y, hd_symm x₂ x₁], by linarith [hd_tri x₁ x₂ y]⟩
    · dsimp only [id]
      exact abs_le.mpr ⟨by linarith [hd_tri x y₁ y₂], by linarith [hd_tri x y₂ y₁, hd_symm y₂ y₁]⟩
  obtain ⟨hstrong, hprimal_ex⟩ :=
    strong_duality_and_primal_existence E hfV (fun _ _ ↦ hd_cont.lowerSemicontinuous)
  obtain ⟨φStar, ψStar, _, hopt, _, hct, hmod⟩ :=
    dual_maximizer_existence_cConcave E d hd_cont hd_nonneg hd_self (fun _ ↦ id) hfV
      (fun _ _ ↦ hd_mod)
  have hlip : ∀ e ∈ E, IsOneLipschitz d (φStar e) := fun e he ↦
    isOneLipschitz_iff.mpr (hasModulusOfContinuity_iff.mp (hmod e he).1).2.2.2
  have hpsi_neg : ∀ e ∈ E, ∀ y : Ω, ψStar e y = -φStar e y := fun e he y ↦
    le_antisymm
      (by have h1 := (hct e he y).le.trans
            (TauCeti.cTransform_le d (fun x ↦ (φStar e x : EReal)) y y)
          rwa [hd_self y, EReal.coe_zero, zero_sub, ← EReal.coe_neg, EReal.coe_le_coe_iff] at h1)
      (by have h1 : ((-(φStar e y) : ℝ) : EReal) ≤
              TauCeti.cTransform d (fun x ↦ (φStar e x : EReal)) y :=
            TauCeti.le_cTransform fun x ↦ by
              rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
              linarith [le_of_abs_le (isOneLipschitz_iff.mp (hlip e he) x y)]
          rwa [← hct e he y, EReal.coe_le_coe_iff] at h1)
  have hdiv_eq : ∀ u : V, graphDivOp E φStar u = dualLinearOp E φStar ψStar u := fun u ↦ by
    ext x; rw [graphDivOp_apply, dualLinearOp_apply]
    have hsum : ∑ e ∈ E.filter (fun e ↦ e.2 = u), ψStar e x =
        -∑ e ∈ E.filter (fun e ↦ e.2 = u), φStar e x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e he ↦ hpsi_neg e (Finset.mem_filter.mp he).1 x
    rw [hsum, sub_neg_eq_add]
  have hobj_eq : metricDualObjective E fV φStar = dualObjective E fV φStar ψStar := by
    rw [metricDualObjective_def, dualObjective_def]
    exact Finset.sum_congr rfl fun u _ ↦ by simp_rw [hdiv_eq u]
  have hmetric_le : metricDualVal E fV d ≤ localMarginalDualVal E fV (fun _ ↦ d) := by
    rw [metricDualVal_def, localMarginalDualVal_def]
    refine iSup_le fun φ ↦ iSup_le fun hφ ↦ ?_
    have hfeas : ∀ e ∈ E, (φ e, -φ e) ∈ dualConstraintSet d := fun e he ↦ by
      rw [mem_dualConstraintSet]; intro x y; simp only [ContinuousMap.neg_apply]
      linarith [le_of_abs_le (isOneLipschitz_iff.mp (hφ e he) x y)]
    refine le_trans ?_
      (le_iSup_of_le φ (le_iSup_of_le (fun e ↦ -φ e) (le_iSup_of_le hfeas le_rfl)))
    rw [metricDualObjective_def, dualObjective_def]
    exact le_of_eq (Finset.sum_congr rfl fun u _ ↦ by simp_rw [graphDivOp_eq_dualLinearOp E φ u])
  have hdual_le_metric : localMarginalDualVal E fV (fun _ ↦ d) ≤ metricDualVal E fV d := by
    rw [← hopt, ← hobj_eq, metricDualVal_def]
    exact le_iSup_of_le φStar (le_iSup_of_le hlip le_rfl)
  have hmetric_eq := le_antisymm hmetric_le hdual_le_metric
  exact ⟨hstrong.trans hmetric_eq.symm, hprimal_ex,
    ⟨φStar, hlip, hobj_eq.trans (hopt.trans hmetric_eq.symm)⟩⟩

/-- Specialization of `metric_duality_and_attainment` (Corollary 2.5) to the ambient metric `dist`
on a compact nonempty metric space `Ω`. -/
theorem metric_duality_and_attainment_dist {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MetricSpace Ω] [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (E : Finset (V × V)) {fV : V → Ω → ℝ} (hfV : ∀ u, LowerSemicontinuous (fV u)) :
    localMarginalVal E fV (fun _ p ↦ dist p.1 p.2) =
      metricDualVal E fV (fun p ↦ dist p.1 p.2) ∧
      (∃ μStar : V → ProbabilityMeasure Ω,
        localMarginalEnergy E fV (fun _ p ↦ dist p.1 p.2) μStar =
          localMarginalVal E fV (fun _ p ↦ dist p.1 p.2)) ∧
      (∃ φStar : V × V → C(Ω, ℝ),
        (∀ e ∈ E, IsOneLipschitz (fun p ↦ dist p.1 p.2) (φStar e)) ∧
        metricDualObjective E fV φStar = metricDualVal E fV (fun p ↦ dist p.1 p.2)) :=
  metric_duality_and_attainment E (fun p : Ω × Ω ↦ dist p.1 p.2) continuous_dist dist_self
    dist_comm dist_triangle hfV

end Papers.arxiv_2308_00079

end
