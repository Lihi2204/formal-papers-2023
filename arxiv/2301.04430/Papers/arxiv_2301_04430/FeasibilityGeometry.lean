module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parikshit Hegde, Gustavo de Veciana, Aryan
   Mokhtari, "Network Adaptive Federated Learning: Congestion and Lossy Compression",
   arXiv:2301.04430 (v1), https://arxiv.org/abs/2301.04430. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2301_04430.NACFLAndQSGD

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Feasibility Set Geometry, Lower-Envelope Delay Curve, and Extreme-Point Reduction

Compactness, stochastic-policy barycenter representation, deterministic constrained optimality,
strict convexity/monotonicity of `optDelayCurve`, lower-frontier/extreme-point equivalences on
`convFeasibleSet`, and non-extreme FFW fixed-point exclusion (`arXiv:2301.04430v1`, under standard
Lean axioms).

## Source correspondence
- `app:1_user_1_state`, `prop:constr_det_pol_opt`, `prop:1c1ns_equiv`, `prop:non_ext_pt`
  (`main.tex` L1650–1735): `mem_convFeasibleSet_iff_probMeasure`, `optDelayCurve_subsingleton`,
  `oneC1NS_equiv_tfae`, `not_isFFWFixedPoint_of_not_mem_extremePoints`.
- `prop:mcmns_det_opt`, `eq:extreme_curve`, `prop:opt_delay_convexity`, `prop:mcmns_equiv`,
  `prop:mcmns_non_ext_pt` (`main.tex` L1901–2081): `optDelayCurve`, `strictConvexOn_optDelayCurve`,
  `mcmns_lower_equiv_tfae`, `mcmns_equiv_tfae`, `eq_optDelayCurve_of_isFFWFixedPoint`.

## Formalization notes
`StrictCommDelayAssump` and `StrictPseudoconvexStationaryAssump` strengthen Assumptions 3 and 5,
and `mcmns_equiv_tfae` uses the chord bound `optDelayChord` on `convFeasibleSet`
(`README.md#formalization-notes`).
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2301_04430
open Finset Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Compactness and Stochastic Representation of `feasibleSet` and `convFeasibleSet` -/
private lemma convexHull_prod_eq_fin3 {S : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ S) :
    convexHull ℝ S = (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ × ℝ) ↦ ∑ i : Fin 3, p.1 i • p.2 i) ''
      ((Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) ∩ {w | ∑ i : Fin 3, w i = 1}) ×ˢ
        Set.pi Set.univ (fun _ : Fin 3 ↦ S)) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) fun y ⟨⟨w, z⟩, ⟨⟨hw_Icc, hw_sum⟩, hz⟩, hy_eq⟩ ↦
    hy_eq ▸ (convex_convexHull ℝ S).sum_mem (fun i _ ↦ (hw_Icc i trivial).1) hw_sum
      fun i _ ↦ subset_convexHull ℝ S (hz i trivial)
  obtain ⟨ι, hfin, z, w, hz, haff, hw_pos, hw_sum, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
  let _ : Fintype ι := hfin; classical
  have hcard : Fintype.card ι ≤ 3 := by
    have h1 := haff.card_le_finrank_succ; have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
      2 := (Submodule.finrank_le _).trans_eq (by simp [Module.finrank_prod]); omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin 3) (by simpa using hcard)
  let w' : Fin 3 → ℝ := fun j ↦ ∑ i : ι, if e i = j then w i else 0
  let z' : Fin 3 → ℝ × ℝ := fun j ↦ if h : ∃ i : ι, e i = j then z h.choose else x₀
  have hw'0 (j : Fin 3) : 0 ≤ w' j :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact (hw_pos i).le; exact le_rfl]
  have hw'e (i : ι) : w' (e i) = w i := by
    dsimp [w']; rw [Finset.sum_eq_single i (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (e.injective h) hne) (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
  have hz'e (i : ι) : z' (e i) = z i := by
    dsimp [z']; split_ifs with hex
    exacts [congrArg z (e.injective hex.choose_spec), absurd ⟨i, rfl⟩ hex]
  have hw'z {j : Fin 3} (hj : j ∉ Finset.univ.map e) : w' j = 0 := Finset.sum_eq_zero fun i _ ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, h⟩) hj
  have hw's : ∑ j : Fin 3, w' j = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ _) fun _ _ hj ↦ hw'z hj, Finset.sum_map]
    simpa [hw'e] using hw_sum
  refine ⟨(w', z'), ⟨⟨fun j _ ↦ ⟨hw'0 j, hw's ▸ Finset.single_le_sum (fun k _ ↦ hw'0 k)
    (Finset.mem_univ j)⟩, hw's⟩, fun j _ ↦ by
      dsimp [z']; split_ifs with hex <;> [exact hz ⟨hex.choose, rfl⟩; exact hx₀]⟩, ?_⟩
  dsimp only; rw [← Finset.sum_subset (Finset.subset_univ _) fun _ _ hj ↦ by
    rw [hw'z hj, zero_smul], Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hw'e, hz'e]
private lemma isCompact_convexHull_prod {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩; · simp
  exact convexHull_prod_eq_fin3 hx₀ ▸ (((isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq (by fun_prop) (by fun_prop))).prod (isCompact_univ_pi fun _ ↦ hS)).image
    (by fun_prop)
private def clampPolicy {C : Type*} {m : ℕ} (q_max : ℝ) (π : C → Fin m → ℝ) : C → Fin m → ℝ :=
  fun c j ↦ max 0 (min q_max (π c j))
private lemma continuous_clampPolicy {C : Type*} {m : ℕ} (q_max : ℝ) :
    Continuous (clampPolicy (C := C) (m := m) q_max) := continuous_pi fun c ↦ continuous_pi fun j ↦
  continuous_const.max (continuous_const.min ((continuous_apply j).comp (continuous_apply c)))
private lemma clampPolicy_mem {C : Type*} {m : ℕ} {q_max : ℝ} (hq : 0 ≤ q_max)
    (π : C → Fin m → ℝ) : IsStationaryPolicy q_max (clampPolicy q_max π) :=
  fun _ _ ↦ ⟨le_max_left _ _, max_le hq (min_le_left _ _)⟩
private lemma clampPolicy_eq_of_mem {C : Type*} {m : ℕ} {q_max : ℝ} {π : C → Fin m → ℝ}
    (hπ : IsStationaryPolicy q_max π) : clampPolicy q_max π = π := by
  ext c j; simp [clampPolicy, min_eq_right (hπ c j).2, max_eq_right (hπ c j).1]
private lemma ae_mem_stationaryPolicy_of_prob {C : Type*} [Finite C] {m : ℕ} {q_max : ℝ}
    {P : Measure (C → Fin m → ℝ)} [IsProbabilityMeasure P]
    (hP : P {π | IsStationaryPolicy q_max π} = 1) : ∀ᵐ π ∂P, IsStationaryPolicy q_max π := by
  rw [ae_iff, show {π : C → Fin m → ℝ | ¬ IsStationaryPolicy q_max π} =
    {π | IsStationaryPolicy q_max π}ᶜ from rfl, measure_compl
    (isCompact_stationaryPolicySet q_max).isClosed.measurableSet (measure_ne_top P _),
    measure_univ, hP, tsub_self]
private lemma integrable_of_continuousOn_stationaryPolicy {C : Type*} [Finite C] {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] {q_max : ℝ} (hq : 0 ≤ q_max) {f : (C → Fin m → ℝ) → E}
    (hf : ContinuousOn f {π | IsStationaryPolicy q_max π}) {P : Measure (C → Fin m → ℝ)}
    [IsProbabilityMeasure P] (hP : P {π | IsStationaryPolicy q_max π} = 1) : Integrable f P := by
  have hg := hf.comp_continuous (continuous_clampPolicy q_max) (clampPolicy_mem hq)
  obtain ⟨B, hB⟩ :=
    ((isCompact_stationaryPolicySet q_max).image_of_continuousOn hf).isBounded.exists_norm_le
  exact (Integrable.of_bound hg.aestronglyMeasurable B <| Filter.Eventually.of_forall
    fun π ↦ hB _ ⟨clampPolicy q_max π, clampPolicy_mem hq π, rfl⟩).congr
      ((ae_mem_stationaryPolicy_of_prob hP).mono fun _ hπ ↦ congrArg f (clampPolicy_eq_of_mem hπ))
section TopologyAndProbMeasure
variable {C : Type*} [Fintype C] {m : ℕ} {q_max : ℝ} {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ}
variable {d_dur : (Fin m → ℝ) → C → ℝ}
/-- When `0 ≤ q_max`, the deterministic feasible set `feasibleSet` is nonempty. -/
theorem feasibleSet_nonempty (hq : 0 ≤ q_max) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) : (feasibleSet q_max N h d_dur μ).Nonempty :=
  ⟨(tildeR N h μ 0, tildeD d_dur μ 0), 0, fun _ _ ↦ ⟨le_rfl, hq⟩, rfl⟩
omit [Fintype C] in
private lemma continuous_vecMap_clamp (hass : ErrorSuffStatAssump m q_max N h) :
    Continuous (fun (π : C → Fin m → ℝ) c ↦ vecMap h (clampPolicy q_max π c)) :=
  continuous_pi fun c ↦ continuous_pi fun j ↦ hass.h_cont.comp_continuous
    (((continuous_apply j).comp (continuous_apply c)).comp (continuous_clampPolicy q_max))
    fun π ↦ clampPolicy_mem hass.hq_max.le π c j
private lemma continuous_tildeR_clamp (hass : ErrorSuffStatAssump m q_max N h) (μ : C → ℝ) :
    Continuous (fun π : C → Fin m → ℝ ↦ tildeR N h μ (clampPolicy q_max π)) :=
  continuous_finsetSum Finset.univ fun c _ ↦ continuous_const.mul
    (hass.hN.continuous.comp ((continuous_apply c).comp (continuous_vecMap_clamp hass)))
private lemma continuousOn_tildeR (hass : ErrorSuffStatAssump m q_max N h) (μ : C → ℝ) :
    ContinuousOn (tildeR N h μ) {π : C → Fin m → ℝ | IsStationaryPolicy q_max π} :=
  (continuous_tildeR_clamp hass μ).continuousOn.congr fun _ hπ ↦
    congrArg (tildeR N h μ) (clampPolicy_eq_of_mem hπ).symm
private lemma continuousOn_tildeD (hq : 0 ≤ q_max) (hd : CommDelayAssump m q_max h d_dur)
    (μ : C → ℝ) : ContinuousOn (tildeD d_dur μ) {π : C → Fin m → ℝ | IsStationaryPolicy q_max π} :=
  (continuous_finsetSum Finset.univ fun c _ ↦ continuous_const.mul <|
    (hd.cont c).comp_continuous ((continuous_apply c).comp (continuous_clampPolicy q_max))
      fun π ↦ clampPolicy_mem hq π c).continuousOn.congr
    fun _ hπ ↦ congrArg (tildeD d_dur μ) (clampPolicy_eq_of_mem hπ).symm
/-- Compactness of the deterministic feasible set `feasibleSet`. -/
theorem isCompact_feasibleSet (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (μ : C → ℝ) :
    IsCompact (feasibleSet q_max N h d_dur μ) :=
  (Set.ext fun _ ↦ ⟨fun ⟨π, hπ, hp⟩ ↦ ⟨π, hπ, hp.symm⟩, fun ⟨π, hπ, hp⟩ ↦ ⟨π, hπ, hp.symm⟩⟩ :
    feasibleSet q_max N h d_dur μ =
      (fun π ↦ (tildeR N h μ π, tildeD d_dur μ π)) '' {π | IsStationaryPolicy q_max π}) ▸
    (isCompact_stationaryPolicySet q_max).image_of_continuousOn
      ((continuousOn_tildeR hass μ).prodMk (continuousOn_tildeD hass.hq_max.le hd μ))
/-- Compactness of the convexified feasible set `convFeasibleSet` in `ℝ × ℝ`. -/
theorem isCompact_convFeasibleSet (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (μ : C → ℝ) :
    IsCompact (convFeasibleSet q_max N h d_dur μ) :=
  isCompact_convexHull_prod (isCompact_feasibleSet hass hd μ)
/-- Stochastic-policy barycenter characterization of `convFeasibleSet`. -/
theorem mem_convFeasibleSet_iff_probMeasure (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (μ : C → ℝ) {p : ℝ × ℝ} :
    p ∈ convFeasibleSet q_max N h d_dur μ ↔ ∃ P : Measure (C → Fin m → ℝ),
      IsProbabilityMeasure P ∧ P {π | IsStationaryPolicy q_max π} = 1 ∧
        p = (∫ π, tildeR N h μ π ∂P, ∫ π, tildeD d_dur μ π ∂P) := by
  have hS := (isCompact_stationaryPolicySet (C := C) (m := m) q_max).isClosed.measurableSet
  refine ⟨fun hp ↦ ?_, fun ⟨P, hP_prob, hP_supp, hp_eq⟩ ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := feasibleSet_nonempty hass.hq_max.le N h d_dur μ
    rw [convFeasibleSet_def, convexHull_prod_eq_fin3 hx₀] at hp
    obtain ⟨⟨w, z⟩, ⟨⟨hw_Icc, hw1⟩, hz⟩, hp_eq⟩ := hp; subst hp_eq
    choose π_of hπ_of hz_eq using fun i : Fin 3 ↦ hz i trivial; dsimp only at hz_eq
    let P : Measure (C → Fin m → ℝ) := ∑ i : Fin 3, ENNReal.ofReal (w i) • Measure.dirac (π_of i)
    have hP_one {s : Set (C → Fin m → ℝ)} (hs : MeasurableSet s)
        (hm : ∀ i : Fin 3, π_of i ∈ s) : P s = 1 := by
      dsimp [P]; rw [Fin.sum_univ_three, add_apply, add_apply]
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator_of_mem (hm _),
        Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add (hw_Icc 0 trivial).1 (hw_Icc 1 trivial).1, ← ENNReal.ofReal_add
        (add_nonneg (hw_Icc 0 trivial).1 (hw_Icc 1 trivial).1) (hw_Icc 2 trivial).1,
        ← Fin.sum_univ_three w, hw1, ENNReal.ofReal_one]
    have hint (f : (C → Fin m → ℝ) → ℝ) : ∫ π, f π ∂P = ∑ i : Fin 3, w i * f (π_of i) := by
      rw [integral_finsetSum_measure fun i _ ↦
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw_Icc i trivial).1,
          smul_eq_mul]
    refine ⟨P, ⟨hP_one .univ fun _ ↦ trivial⟩, hP_one hS hπ_of, ?_⟩; rw [hint, hint]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> exact Finset.sum_congr rfl fun i _ ↦ by rw [hz_eq i]
  · subst hp_eq; let F : (C → Fin m → ℝ) → ℝ × ℝ := fun π ↦ (tildeR N h μ π, tildeD d_dur μ π)
    have hF_int : Integrable F P :=
      (integrable_of_continuousOn_stationaryPolicy hass.hq_max.le (continuousOn_tildeR hass μ)
        hP_supp).prodMk (integrable_of_continuousOn_stationaryPolicy hass.hq_max.le
        (continuousOn_tildeD hass.hq_max.le hd μ) hP_supp)
    have hmem := (convex_convFeasibleSet q_max N h d_dur μ).integral_mem
      (isCompact_convFeasibleSet hass hd μ).isClosed ((ae_mem_stationaryPolicy_of_prob hP_supp).mono
        fun π hπ ↦ subset_convFeasibleSet q_max N h d_dur μ ⟨π, hπ, rfl⟩) hF_int
    have hF_eq : ∫ π, F π ∂P = (∫ π, tildeR N h μ π ∂P, ∫ π, tildeD d_dur μ π ∂P) :=
      Prod.ext ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hF_int).symm
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hF_int).symm
    rwa [hF_eq] at hmem
end TopologyAndProbMeasure
/-- Every `x ∈ convFeasibleSet` satisfies `rMin N h ≤ x.1 ≤ rMax N h q_max` and `0 < x.1, x.2`. -/
theorem pos_of_mem_convFeasibleSet {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ} {q_max : ℝ}
    {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} {M : Matrix C C ℝ}
    {μ : C → ℝ} (hass : ErrorSuffStatAssump m q_max N h) (hd : CommDelayAssump m q_max h d_dur)
    (hM : MarkovNetworkAssump C M μ) {x : ℝ × ℝ} (hx : x ∈ convFeasibleSet q_max N h d_dur μ) :
    rMin N h ≤ x.1 ∧ x.1 ≤ rMax N h q_max ∧ 0 < x.1 ∧ 0 < x.2 := by
  obtain ⟨d_min, d_max, hd_pos, _, hdb⟩ := hd.bounded_pos
  have hsum_bdd {lo hi : ℝ} {g : C → ℝ} (hg : ∀ c, g c ∈ Set.Icc lo hi) :
      (∑ c : C, μ c * g c) ∈ Set.Icc lo hi :=
    ⟨(one_mul lo).symm.trans_le <| hM.sum_mu ▸ (Finset.sum_mul _ _ lo).trans_le
      (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hg c).1 (hM.mu_nonneg c)),
     (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hg c).2 (hM.mu_nonneg c)).trans_eq
      ((Finset.sum_mul _ _ hi).symm.trans (by rw [hM.sum_mu, one_mul]))⟩
  have hbox : x ∈ Set.Icc (rMin N h) (rMax N h q_max) ×ˢ Set.Icc d_min d_max :=
    convexHull_min (fun _ hmem ↦ by
      rcases hmem with ⟨π, hπ, rfl⟩
      exact ⟨hsum_bdd fun c ↦ hass.norm_vecMap_mem_Icc (hπ c), hsum_bdd fun c ↦ hdb (π c) (hπ c) c⟩)
      ((convex_Icc _ _).prod (convex_Icc _ _)) hx
  exact ⟨hbox.1.1, hbox.1.2, hass.rMin_pos.trans_le hbox.1.1, hd_pos.trans_le hbox.2.1⟩

/-! ### 2. Lower-Envelope Delay Curve `optDelayCurve` and Constrained Deterministic Optimality -/
/-- Lower-envelope expected round duration `d̄(r) = inf {tildeD π : π stationary, tildeR π = r}`. -/
def optDelayCurve {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) : ℝ :=
  sInf ((tildeD d_dur μ) '' {π | IsStationaryPolicy q_max π ∧ tildeR N h μ π = r})
theorem optDelayCurve_def {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) :
    optDelayCurve q_max N h d_dur μ r =
      sInf ((tildeD d_dur μ) '' {π | IsStationaryPolicy q_max π ∧ tildeR N h μ π = r}) := rfl
/-- Affine chord joining `(rMin, optDelayCurve rMin)` and `(rMax, optDelayCurve rMax)`. -/
def optDelayChord {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ) (h : ℝ → ℝ)
    (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) : ℝ :=
  let a := rMin N h; let b := rMax N h q_max; let f := optDelayCurve q_max N h d_dur μ
  ((b - r) / (b - a)) * f a + ((r - a) / (b - a)) * f b
theorem optDelayChord_def {C : Type*} [Fintype C] {m : ℕ} (q_max : ℝ) (N : (Fin m → ℝ) → ℝ)
    (h : ℝ → ℝ) (d_dur : (Fin m → ℝ) → C → ℝ) (μ : C → ℝ) (r : ℝ) :
    optDelayChord q_max N h d_dur μ r =
      ((rMax N h q_max - r) / (rMax N h q_max - rMin N h)) *
        optDelayCurve q_max N h d_dur μ (rMin N h) +
      ((r - rMin N h) / (rMax N h q_max - rMin N h)) *
        optDelayCurve q_max N h d_dur μ (rMax N h q_max) := rfl

section DelayCurveAndDetOpt
variable {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ} {q_max : ℝ}
variable {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} {M : Matrix C C ℝ}
variable {μ : C → ℝ}
private lemma bddBelow_tildeD_image (hd : CommDelayAssump m q_max h d_dur)
    (hM : MarkovNetworkAssump C M μ) {S : Set (C → Fin m → ℝ)}
    (hS : ∀ π ∈ S, IsStationaryPolicy q_max π) : BddBelow ((tildeD d_dur μ) '' S) :=
  ⟨0, by rintro _ ⟨π, hπ, rfl⟩; exact Finset.sum_nonneg fun c _ ↦
    mul_nonneg (hM.mu_nonneg c) (hd.pos (hS π hπ c) c).le⟩
private lemma convexOn_boxR (hass : ErrorSuffStatAssump m q_max N h)
    (hM : MarkovNetworkAssump C M μ) :
    ConvexOn ℝ (RPolicyBox C m h q_max) (fun rv : C → Fin m → ℝ ↦ ∑ c : C, μ c * N (rv c)) :=
  ⟨convex_rPolicyBox C m h q_max, fun _ _ _ _ a b ha hb hab ↦ by
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ ↦ (mul_le_mul_of_nonneg_left
      (hass.hN.convexOn_univ.2 trivial trivial ha hb hab) (hM.mu_nonneg c)).trans_eq
        (by simp [smul_eq_mul]; ring)⟩
private lemma convexOn_transDelay (hd : CommDelayAssump m q_max h d_dur)
    (hM : MarkovNetworkAssump C M μ) : ConvexOn ℝ (RPolicyBox C m h q_max)
      (fun rv : C → Fin m → ℝ ↦ ∑ c : C, μ c * d_dur (vecInv q_max h (rv c)) c) :=
  ⟨convex_rPolicyBox C m h q_max, fun x hx y hy a b ha hb hab ↦ by
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ ↦ (mul_le_mul_of_nonneg_left
      ((hd.convex c).2 (hx c) (hy c) ha hb hab) (hM.mu_nonneg c)).trans_eq
        (by simp [smul_eq_mul]; ring)⟩
private lemma strictConvexOn_transDelay (hd : StrictCommDelayAssump m q_max h d_dur)
    (hM : MarkovNetworkAssump C M μ) : StrictConvexOn ℝ (RPolicyBox C m h q_max)
      (fun rv : C → Fin m → ℝ ↦ ∑ c : C, μ c * d_dur (vecInv q_max h (rv c)) c) := by
  refine ⟨convex_rPolicyBox C m h q_max, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : C, x c₀ ≠ y c₀ := by by_contra! hall; exact hxy (funext hall)
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun c _ ↦ (mul_le_mul_of_nonneg_left
    ((hd.commDelay.convex c).2 (hx c) (hy c) ha.le hb.le hab) (hM.mu_nonneg c)).trans_eq
      (by simp [smul_eq_mul]; ring)) ⟨c₀, Finset.mem_univ c₀,
    (mul_lt_mul_of_pos_left ((hd.strictConvex c₀).2 (hx c₀) (hy c₀) hc₀ ha hb hab)
      (hM.mu_pos c₀)).trans_eq (by simp [smul_eq_mul]; ring)⟩
omit [DecidableEq C] in
private lemma continuous_transDelay (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (μ : C → ℝ) :
    Continuous (fun rv : C → Fin m → ℝ ↦ ∑ c : C, μ c * d_dur (vecInv q_max h (rv c)) c) :=
  continuous_finsetSum Finset.univ fun c _ ↦ continuous_const.mul <|
    (hd.cont c).comp_continuous (hass.continuous_vecInv.comp (continuous_apply c))
      fun rv ↦ hass.vecInv_mem_compVecSet (rv c)
private lemma exists_increase_to_tildeR (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    {rv₀ : C → Fin m → ℝ} (hrv₀ : rv₀ ∈ RPolicyBox C m h q_max) {r : ℝ}
    (hlo : (∑ c : C, μ c * N (rv₀ c)) ≤ r) (hhi : r ≤ rMax N h q_max) :
    ∃ π : C → Fin m → ℝ, IsStationaryPolicy q_max π ∧ tildeR N h μ π = r ∧
      tildeD d_dur μ π ≤ ∑ c : C, μ c * d_dur (vecInv q_max h (rv₀ c)) c := by
  let γ : ℝ → C → Fin m → ℝ := fun t ↦ (1 - t) • rv₀ + t • (fun _ : C ↦ fun _ : Fin m ↦ h q_max)
  have hγ_cont : Continuous fun t : ℝ ↦ ∑ c : C, μ c * N (γ t c) :=
    continuous_finsetSum Finset.univ fun c _ ↦ continuous_const.mul
      (hass.hN.continuous.comp (by dsimp [γ]; fun_prop))
  obtain ⟨t, ht, ht_eq⟩ := intermediate_value_Icc zero_le_one hγ_cont.continuousOn
    ⟨by simpa [γ] using hlo, by simpa [γ, ← rMax_def, ← Finset.sum_mul, hM.sum_mu] using hhi⟩
  have hγt : γ t ∈ RPolicyBox C m h q_max := (convex_rPolicyBox C m h q_max) hrv₀
    (fun _ _ ↦ ⟨hass.h_zero_lt_h_q_max.le, le_rfl⟩) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  refine ⟨fun c ↦ vecInv q_max h (γ t c), fun c ↦ hass.vecInv_mem_compVecSet (γ t c),
    (tildeR_vecInv_eq_on_rPolicyBox hass μ hγt).trans ht_eq, Finset.sum_le_sum fun c _ ↦
      mul_le_mul_of_nonneg_left (hd.anti c (rv₀ c) (hrv₀ c) (γ t c) (hγt c) fun j ↦ ?_)
        (hM.mu_nonneg c)⟩
  simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [(hrv₀ c j).2, ht.1]
/-- Attainment of `optDelayCurve` by a deterministic stationary policy on `[rMin, rMax]`. -/
theorem exists_policy_optDelayCurve (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max)) : ∃ π : C → Fin m → ℝ,
      IsStationaryPolicy q_max π ∧ tildeR N h μ π = r ∧
        tildeD d_dur μ π = optDelayCurve q_max N h d_dur μ r := by
  let A : Set (C → Fin m → ℝ) := {π | IsStationaryPolicy q_max π ∧ tildeR N h μ π = r}
  have hA_ne : A.Nonempty := by
    obtain ⟨π, hπ, hR, _⟩ := exists_increase_to_tildeR hass hd hM
      (fun _ _ ↦ ⟨le_rfl, hass.h_zero_lt_h_q_max.le⟩)
      (by simpa [← rMin_def, ← Finset.sum_mul, hM.sum_mu] using hr.1) hr.2
    exact ⟨π, hπ, hR⟩
  have hA_eq : A =
      {π | IsStationaryPolicy q_max π} ∩ {π | tildeR N h μ (clampPolicy q_max π) = r} :=
    Set.ext fun π ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1,
        (congrArg (tildeR N h μ) (clampPolicy_eq_of_mem h1)).trans h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, (congrArg (tildeR N h μ) (clampPolicy_eq_of_mem h1)).symm.trans h2⟩⟩
  have hA_comp : IsCompact A := hA_eq ▸ (isCompact_stationaryPolicySet q_max).inter_right
    (isClosed_eq (continuous_tildeR_clamp hass μ) continuous_const)
  have himg := hA_comp.image_of_continuousOn
    ((continuousOn_tildeD hass.hq_max.le hd μ).mono fun _ h ↦ h.1)
  obtain ⟨π, ⟨hπ, hR⟩, hD⟩ := himg.isClosed.csInf_mem (hA_ne.image _) himg.bddBelow
  exact ⟨π, hπ, hR, hD⟩
/-- Every point `(r, optDelayCurve r)` for `r ∈ [rMin, rMax]` belongs to `feasibleSet`. -/
theorem optDelayCurve_mem_feasibleSet (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max)) :
    (r, optDelayCurve q_max N h d_dur μ r) ∈ feasibleSet q_max N h d_dur μ := by
  obtain ⟨π, hπ, hR, hD⟩ := exists_policy_optDelayCurve hass hd hM hr
  exact ⟨π, hπ, Prod.ext hR.symm hD.symm⟩
/-- `optDelayCurve (tildeR π) ≤ tildeD π` for every deterministic stationary policy `π`. -/
theorem optDelayCurve_le_tildeD (hd : CommDelayAssump m q_max h d_dur)
    (hM : MarkovNetworkAssump C M μ) {π : C → Fin m → ℝ} (hπ : IsStationaryPolicy q_max π) :
    optDelayCurve q_max N h d_dur μ (tildeR N h μ π) ≤ tildeD d_dur μ π :=
  csInf_le (bddBelow_tildeD_image hd hM fun _ h ↦ h.1) ⟨π, ⟨hπ, rfl⟩, rfl⟩
private lemma stochastic_barycenter_step (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    {P : Measure (C → Fin m → ℝ)} [IsProbabilityMeasure P]
    (hP_supp : P {π' | IsStationaryPolicy q_max π'} = 1) :
    let Φ : (C → Fin m → ℝ) → C → Fin m → ℝ := fun π' c ↦ vecMap h (π' c)
    let r_bar : C → Fin m → ℝ := ⨍ π', Φ π' ∂P
    r_bar ∈ RPolicyBox C m h q_max ∧ (∑ c : C, μ c * N (r_bar c)) ≤ ∫ π', tildeR N h μ π' ∂P ∧
      (∑ c : C, μ c * d_dur (vecInv q_max h (r_bar c)) c) ≤ ∫ π', tildeD d_dur μ π' ∂P ∧
      (StrictCommDelayAssump m q_max h d_dur → ¬ (Φ =ᵐ[P] Function.const _ r_bar) →
        (∑ c : C, μ c * d_dur (vecInv q_max h (r_bar c)) c) < ∫ π', tildeD d_dur μ π' ∂P) := by
  intro Φ r_bar; set B := RPolicyBox C m h q_max
  have hB : IsClosed B := (isCompact_rPolicyBox C m h q_max).isClosed
  have hr_eq : r_bar = ∫ π', Φ π' ∂P := average_eq_integral P Φ
  have hΦ_int := integrable_of_continuousOn_stationaryPolicy hass.hq_max.le
    ((continuous_vecMap_clamp hass).continuousOn.congr fun _ hπ' ↦
      congrArg Φ (clampPolicy_eq_of_mem hπ').symm) hP_supp
  have hΦ_ae : ∀ᵐ π' ∂P, Φ π' ∈ B :=
    (ae_mem_stationaryPolicy_of_prob hP_supp).mono fun π' hπ' c ↦ hass.vecMap_mem_rVecSet (hπ' c)
  have hgR_c : ContinuousOn (fun rv : C → Fin m → ℝ ↦ ∑ c : C, μ c * N (rv c)) B :=
    (continuous_finsetSum Finset.univ fun c _ ↦
      continuous_const.mul (hass.hN.continuous.comp (continuous_apply c))).continuousOn
  have hgR_int :=
    integrable_of_continuousOn_stationaryPolicy hass.hq_max.le (continuousOn_tildeR hass μ) hP_supp
  let gD : (C → Fin m → ℝ) → ℝ := fun rv ↦ ∑ c : C, μ c * d_dur (vecInv q_max h (rv c)) c
  have hgD_ae : gD ∘ Φ =ᵐ[P] tildeD d_dur μ := (ae_mem_stationaryPolicy_of_prob hP_supp).mono
    fun π' hπ' ↦ Finset.sum_congr rfl fun c _ ↦ by dsimp [Φ]; rw [hass.vecInv_vecMap (hπ' c)]
  have hgD_int := (integrable_of_continuousOn_stationaryPolicy hass.hq_max.le
    (continuousOn_tildeD hass.hq_max.le hd μ) hP_supp).congr hgD_ae.symm
  refine ⟨hr_eq ▸ (convex_rPolicyBox C m h q_max).integral_mem hB hΦ_ae hΦ_int,
    hr_eq ▸ (convexOn_boxR hass hM).map_integral_le hgR_c hB hΦ_ae hΦ_int hgR_int,
    hr_eq ▸ ((convexOn_transDelay hd hM).map_integral_le
      (continuous_transDelay hass hd μ).continuousOn hB hΦ_ae hΦ_int hgD_int).trans_eq
      (integral_congr_ae hgD_ae), fun hds hnot_c ↦ ?_⟩
  rcases (strictConvexOn_transDelay hds hM).ae_eq_const_or_map_average_lt
    (continuous_transDelay hass hd μ).continuousOn hB hΦ_ae hΦ_int hgD_int with hc | hlt
  · exact absurd hc hnot_c
  · exact hlt.trans_eq ((average_eq_integral P (gD ∘ Φ)).trans (integral_congr_ae hgD_ae))
/-- Deterministic stationary optimality under a fixed expected-rounds constraint. -/
theorem exists_detPolicy_min_of_constraint (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max)) : ∃ π : C → Fin m → ℝ,
      IsStationaryPolicy q_max π ∧ tildeR N h μ π = r ∧
        ∀ P : Measure (C → Fin m → ℝ), IsProbabilityMeasure P →
          P {π' | IsStationaryPolicy q_max π'} = 1 → ∫ π', tildeR N h μ π' ∂P = r →
            tildeD d_dur μ π ≤ ∫ π', tildeD d_dur μ π' ∂P ∧
              r * tildeD d_dur μ π ≤ (∫ π', tildeR N h μ π' ∂P) * (∫ π', tildeD d_dur μ π' ∂P) := by
  obtain ⟨π, hπ, hR, hD_opt⟩ := exists_policy_optDelayCurve hass hd hM hr
  refine ⟨π, hπ, hR, fun P _ hP_supp hP_R ↦ ?_⟩
  obtain ⟨hr_mem, hr_le, hd_le, _⟩ := stochastic_barycenter_step hass hd hM hP_supp
  obtain ⟨π₁, hπ₁, hR₁, hD₁⟩ :=
    exists_increase_to_tildeR hass hd hM hr_mem (hr_le.trans_eq hP_R) hr.2
  have hle := (hD_opt.trans_le (hR₁ ▸ optDelayCurve_le_tildeD hd hM hπ₁)).trans (hD₁.trans hd_le)
  exact ⟨hle, by rw [hP_R]; exact mul_le_mul_of_nonneg_left hle (hass.rMin_pos.le.trans hr.1)⟩
/-- Strict deterministic dominance under `StrictCommDelayAssump` for non-constant policies. -/
theorem exists_detPolicy_strict_min_of_constraint (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max)) : ∃ π : C → Fin m → ℝ,
      IsStationaryPolicy q_max π ∧ tildeR N h μ π = r ∧
        ∀ P : Measure (C → Fin m → ℝ), IsProbabilityMeasure P →
          P {π' | IsStationaryPolicy q_max π'} = 1 → ∫ π', tildeR N h μ π' ∂P = r →
          (∀ rv₀ : C → Fin m → ℝ, ¬ ((fun π' c ↦ vecMap h (π' c)) =ᵐ[P] Function.const _ rv₀)) →
            tildeD d_dur μ π < ∫ π', tildeD d_dur μ π' ∂P ∧
              r * tildeD d_dur μ π < (∫ π', tildeR N h μ π' ∂P) * (∫ π', tildeD d_dur μ π' ∂P) := by
  obtain ⟨π, hπ, hR, hD_opt⟩ := exists_policy_optDelayCurve hass hd.commDelay hM hr
  refine ⟨π, hπ, hR, fun P _ hP_supp hP_R hnot_const ↦ ?_⟩
  obtain ⟨hr_mem, hr_le, _, hd_lt_fn⟩ := stochastic_barycenter_step hass hd.commDelay hM hP_supp
  obtain ⟨π₁, hπ₁, hR₁, hD₁⟩ :=
    exists_increase_to_tildeR hass hd.commDelay hM hr_mem (hr_le.trans_eq hP_R) hr.2
  have hlt := ((hD_opt.trans_le (hR₁ ▸ optDelayCurve_le_tildeD hd.commDelay hM hπ₁)).trans
    hD₁).trans_lt (hd_lt_fn hd (hnot_const _))
  exact ⟨hlt, by rw [hP_R]; exact mul_lt_mul_of_pos_left hlt (hass.rMin_pos.trans_le hr.1)⟩
/-- Every `(r, d) ∈ convFeasibleSet` lies above `optDelayCurve r ≤ d`. -/
theorem optDelayCurve_le_of_mem_convFeasibleSet (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {x : ℝ × ℝ}
    (hx : x ∈ convFeasibleSet q_max N h d_dur μ) : optDelayCurve q_max N h d_dur μ x.1 ≤ x.2 := by
  have hpos := pos_of_mem_convFeasibleSet hass hd hM hx
  obtain ⟨P, hP_prob, hP_supp, hxeq⟩ := (mem_convFeasibleSet_iff_probMeasure hass hd μ).mp hx
  obtain ⟨π, hπ, hR, hmin⟩ := exists_detPolicy_min_of_constraint hass hd hM ⟨hpos.1, hpos.2.1⟩
  exact (hR ▸ optDelayCurve_le_tildeD hd hM hπ).trans
    ((congrArg Prod.snd hxeq).symm ▸ (hmin P hP_prob hP_supp (congrArg Prod.fst hxeq).symm).1)

/-! ### 3. Monotonicity, Strict Convexity, Continuity, and 1C1NS Formula of `optDelayCurve` -/

/-- Inequality-constrained reformulation of `optDelayCurve` over `tildeR π ≤ r`. -/
theorem optDelayCurve_eq_sInf_le (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max)) : optDelayCurve q_max N h d_dur μ r =
      sInf ((tildeD d_dur μ) '' {π | IsStationaryPolicy q_max π ∧ tildeR N h μ π ≤ r}) := by
  obtain ⟨π₀, hπ₀, hR₀, _⟩ := exists_policy_optDelayCurve hass hd hM hr
  refine le_antisymm (le_csInf ⟨tildeD d_dur μ π₀, π₀, ⟨hπ₀, hR₀.le⟩, rfl⟩ ?_)
    (csInf_le_csInf (bddBelow_tildeD_image hd hM fun _ h ↦ h.1)
      ⟨tildeD d_dur μ π₀, π₀, ⟨hπ₀, hR₀⟩, rfl⟩ (Set.image_mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩))
  rintro _ ⟨π, ⟨hπ, hle⟩, rfl⟩
  obtain ⟨π', hπ', hR', hD'⟩ := exists_increase_to_tildeR hass hd hM
    (fun c ↦ hass.vecMap_mem_rVecSet (hπ c)) hle hr.2
  exact (hR' ▸ optDelayCurve_le_tildeD hd hM hπ').trans
    (hD'.trans_eq (Finset.sum_congr rfl fun c _ ↦ by rw [hass.vecInv_vecMap (hπ c)]))
/-- `optDelayCurve` is antitone on `[rMin N h, rMax N h q_max]`. -/
theorem antitoneOn_optDelayCurve (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) :
    AntitoneOn (optDelayCurve q_max N h d_dur μ) (Set.Icc (rMin N h) (rMax N h q_max)) := by
  intro r₁ hr₁ r₂ hr₂ hle
  rw [optDelayCurve_eq_sInf_le hass hd hM hr₁, optDelayCurve_eq_sInf_le hass hd hM hr₂]
  obtain ⟨π₁, hπ₁, hR₁, _⟩ := exists_policy_optDelayCurve hass hd hM hr₁
  exact csInf_le_csInf (bddBelow_tildeD_image hd hM fun _ h ↦ h.1)
    ⟨tildeD d_dur μ π₁, π₁, ⟨hπ₁, hR₁.le⟩, rfl⟩ (Set.image_mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hle⟩)
private lemma optDelayCurve_comb_policy (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r₁ r₂ a b : ℝ}
    (hr₁ : r₁ ∈ Set.Icc (rMin N h) (rMax N h q_max))
    (hr₂ : r₂ ∈ Set.Icc (rMin N h) (rMax N h q_max)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ rv₁ ∈ RPolicyBox C m h q_max, ∃ rv₂ ∈ RPolicyBox C m h q_max, (r₁ ≠ r₂ → rv₁ ≠ rv₂) ∧
      (∑ c : C, μ c * d_dur (vecInv q_max h (rv₁ c)) c) = optDelayCurve q_max N h d_dur μ r₁ ∧
      (∑ c : C, μ c * d_dur (vecInv q_max h (rv₂ c)) c) = optDelayCurve q_max N h d_dur μ r₂ ∧
      optDelayCurve q_max N h d_dur μ (a • r₁ + b • r₂) ≤
        ∑ c : C, μ c * d_dur (vecInv q_max h ((a • rv₁ + b • rv₂) c)) c := by
  obtain ⟨π₁, hπ₁, hR₁, hD₁⟩ := exists_policy_optDelayCurve hass hd hM hr₁
  obtain ⟨π₂, hπ₂, hR₂, hD₂⟩ := exists_policy_optDelayCurve hass hd hM hr₂
  let rv₁ := fun c ↦ vecMap h (π₁ c); let rv₂ := fun c ↦ vecMap h (π₂ c)
  let rv := a • rv₁ + b • rv₂
  have hrv₁ : rv₁ ∈ RPolicyBox C m h q_max := fun c ↦ hass.vecMap_mem_rVecSet (hπ₁ c)
  have hrv₂ : rv₂ ∈ RPolicyBox C m h q_max := fun c ↦ hass.vecMap_mem_rVecSet (hπ₂ c)
  have hrv : rv ∈ RPolicyBox C m h q_max := (convex_rPolicyBox C m h q_max) hrv₁ hrv₂ ha hb hab
  have hR_le : tildeR N h μ (fun c ↦ vecInv q_max h (rv c)) ≤ a • r₁ + b • r₂ :=
    (tildeR_vecInv_eq_on_rPolicyBox hass μ hrv).trans_le
      (((convexOn_boxR hass hM).2 hrv₁ hrv₂ ha hb hab).trans_eq (by rw [← hR₁, ← hR₂]; rfl))
  refine ⟨rv₁, hrv₁, rv₂, hrv₂, fun hne heq ↦ hne (by
      rw [← hR₁, ← hR₂, tildeR_apply, tildeR_apply]
      exact Finset.sum_congr rfl fun c _ ↦ congrArg (fun v ↦ μ c * N v) (congrFun heq c)),
    (Finset.sum_congr rfl fun c _ ↦ by rw [hass.vecInv_vecMap (hπ₁ c)]).trans hD₁,
    (Finset.sum_congr rfl fun c _ ↦ by rw [hass.vecInv_vecMap (hπ₂ c)]).trans hD₂, ?_⟩
  rw [optDelayCurve_eq_sInf_le hass hd hM ((convex_Icc _ _) hr₁ hr₂ ha hb hab)]
  exact csInf_le (bddBelow_tildeD_image hd hM fun _ h ↦ h.1)
    ⟨fun c ↦ vecInv q_max h (rv c), ⟨fun c ↦ hass.vecInv_mem_compVecSet (rv c), hR_le⟩, rfl⟩
/-- `optDelayCurve` is convex on `[rMin N h, rMax N h q_max]` under `CommDelayAssump`. -/
theorem convexOn_optDelayCurve (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) :
    ConvexOn ℝ (Set.Icc (rMin N h) (rMax N h q_max)) (optDelayCurve q_max N h d_dur μ) := by
  refine ⟨convex_Icc _ _, fun r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨rv₁, hrv₁, rv₂, hrv₂, _, heq₁, heq₂, hle⟩ :=
    optDelayCurve_comb_policy hass hd hM hr₁ hr₂ ha hb hab
  have hcv := (convexOn_transDelay hd hM).2 hrv₁ hrv₂ ha hb hab
  dsimp only at hcv; rw [heq₁, heq₂] at hcv; exact hle.trans hcv
/-- `optDelayCurve` is strictly convex on `[rMin N h, rMax N h q_max]`. -/
theorem strictConvexOn_optDelayCurve (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) :
    StrictConvexOn ℝ (Set.Icc (rMin N h) (rMax N h q_max)) (optDelayCurve q_max N h d_dur μ) := by
  refine ⟨convex_Icc _ _, fun r₁ hr₁ r₂ hr₂ hne a b ha hb hab ↦ ?_⟩
  obtain ⟨rv₁, hrv₁, rv₂, hrv₂, hne_imp, heq₁, heq₂, hle⟩ :=
    optDelayCurve_comb_policy hass hd.commDelay hM hr₁ hr₂ ha.le hb.le hab
  have hcv := (strictConvexOn_transDelay hd hM).2 hrv₁ hrv₂ (hne_imp hne) ha hb hab
  dsimp only at hcv; rw [heq₁, heq₂] at hcv; exact hle.trans_lt hcv
/-- `optDelayCurve` is strictly decreasing on `[rMin N h, rMax N h q_max]`. -/
theorem strictAntiOn_optDelayCurve (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) :
    StrictAntiOn (optDelayCurve q_max N h d_dur μ) (Set.Icc (rMin N h) (rMax N h q_max)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  refine lt_of_le_of_ne (antitoneOn_optDelayCurve hass hd.commDelay hM hr₁ hr₂ hlt.le) fun heq ↦ ?_
  have hmid := (strictConvexOn_optDelayCurve hass hd hM).2 hr₁ hr₂ hlt.ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hge := antitoneOn_optDelayCurve hass hd.commDelay hM ((convex_Icc _ _) hr₁ hr₂
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) hr₂
    (by change (1 / 2 : ℝ) * r₁ + (1 / 2 : ℝ) * r₂ ≤ r₂; linarith)
  simp only [smul_eq_mul] at hmid hge; linarith
omit [DecidableEq C] in
private lemma optDelayChord_comb (hass : ErrorSuffStatAssump m q_max N h) (u : ℝ) :
    ((rMax N h q_max - u) / (rMax N h q_max - rMin N h)) •
        (rMin N h, optDelayCurve q_max N h d_dur μ (rMin N h)) +
      (1 - (rMax N h q_max - u) / (rMax N h q_max - rMin N h)) •
        (rMax N h q_max, optDelayCurve q_max N h d_dur μ (rMax N h q_max)) =
      (u, optDelayChord q_max N h d_dur μ u) := by
  have hba : (rMax N h q_max - rMin N h) ≠ 0 := (sub_pos.mpr hass.rMin_lt_rMax).ne'
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, optDelayChord_def] <;> field_simp [hba] <;> ring
private lemma optDelayCurve_le_chord (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max)) :
    optDelayCurve q_max N h d_dur μ r ≤ optDelayChord q_max N h d_dur μ r := by
  set a := rMin N h; set b := rMax N h q_max; set θ := (b - r) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hass.rMin_lt_rMax
  have h1 := congrArg Prod.fst (optDelayChord_comb (d_dur := d_dur) (μ := μ) hass r)
  have h2 := congrArg Prod.snd (optDelayChord_comb (d_dur := d_dur) (μ := μ) hass r)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at h1 h2
  have hθ1 : 0 ≤ 1 - θ := by
    rw [show 1 - θ = (r - a) / (b - a) by dsimp [θ]; field_simp [hba.ne']; ring]
    exact div_nonneg (sub_nonneg.mpr hr.1) hba.le
  have hcv := (convexOn_optDelayCurve hass hd hM).2 ⟨le_rfl, hass.rMin_lt_rMax.le⟩
    ⟨hass.rMin_lt_rMax.le, le_rfl⟩ (div_nonneg (sub_nonneg.mpr hr.2) hba.le) hθ1
    (add_sub_cancel θ 1)
  dsimp only [a, b, θ] at hcv; rwa [h1, h2] at hcv
/-- Continuity of `optDelayCurve` on `[rMin N h, rMax N h q_max]`. -/
theorem continuousOn_optDelayCurve (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) :
    ContinuousOn (optDelayCurve q_max N h d_dur μ) (Set.Icc (rMin N h) (rMax N h q_max)) := by
  set f := optDelayCurve q_max N h d_dur μ; set a := rMin N h; set b := rMax N h q_max
  have hab : a < b := hass.rMin_lt_rMax; have hba : 0 < b - a := sub_pos.mpr hab
  have hanti := antitoneOn_optDelayCurve hass hd hM
  refine (convexOn_optDelayCurve hass hd hM).continuousOn_Icc ?_ ?_
  · rw [Metric.continuousWithinAt_iff]; intro ε _
    let K : Set (ℝ × ℝ) := feasibleSet q_max N h d_dur μ ∩ (Set.univ ×ˢ Set.Iic (f a - ε / 2))
    have hK : IsClosed (Prod.fst '' K) := (((isCompact_feasibleSet hass hd μ).inter_right
      (isClosed_univ.prod isClosed_Iic)).image continuous_fst).isClosed
    have ha_not : a ∉ Prod.fst '' K := by
      rintro ⟨⟨_, d⟩, ⟨⟨π, hπ, hpeq⟩, _, hd_le⟩, rfl⟩; change d ≤ f a - ε / 2 at hd_le
      have hfd : f a ≤ d := by
        dsimp [f]; rw [show a = tildeR N h μ π from congrArg Prod.fst hpeq,
          show d = tildeD d_dur μ π from congrArg Prod.snd hpeq]
        exact optDelayCurve_le_tildeD hd hM hπ
      linarith
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl a ha_not
    refine ⟨min δ₁ (b - a), lt_min hδ₁ hba, fun r hr_mem hr_dist ↦ ?_⟩
    have hr_lt_b : r < b := by
      have := hr_dist.trans_le (min_le_right _ _); rw [Real.dist_eq, abs_lt] at this; linarith
    have hr_Icc : r ∈ Set.Icc a b := ⟨hr_mem, hr_lt_b.le⟩
    have hgt : f a - ε / 2 < f r := by
      by_contra! hle'; exact hball (hr_dist.trans_le (min_le_left _ _))
        ⟨(r, f r), ⟨optDelayCurve_mem_feasibleSet hass hd hM hr_Icc, trivial, hle'⟩, rfl⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [hanti ⟨le_rfl, hab.le⟩ hr_Icc hr_mem]⟩
  · have hch_c : ContinuousWithinAt (optDelayChord q_max N h d_dur μ) (Set.Iic b) b :=
      (by unfold optDelayChord; fun_prop : Continuous _).continuousWithinAt
    have hch_b : optDelayChord q_max N h d_dur μ b = f b := by
      simpa [b] using (congrArg Prod.snd (optDelayChord_comb (d_dur := d_dur) (μ := μ) hass b)).symm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hch_b ▸ hch_c.tendsto) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hab)] with r hr ha_lt
      exact hanti ⟨(Set.mem_Ioi.mp ha_lt).le, hr⟩ ⟨hab.le, le_rfl⟩ hr
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hab)] with r hr ha_lt
      exact optDelayCurve_le_chord hass hd hM ⟨(Set.mem_Ioi.mp ha_lt).le, hr⟩
end DelayCurveAndDetOpt
section OneC1NSDelayCurve
variable {C : Type*} [Fintype C] [DecidableEq C] [Subsingleton C] {q_max : ℝ}
variable {N : (Fin 1 → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin 1 → ℝ) → C → ℝ} {M : Matrix C C ℝ}
variable {μ : C → ℝ}
omit [DecidableEq C] [Subsingleton C] in
private lemma rMin_rMax_eq_1c1ns (hass : ErrorSuffStatAssump 1 q_max N h)
    (hN1 : ∀ v : Fin 1 → ℝ, N v = |v 0|) : rMin N h = h 0 ∧ rMax N h q_max = h q_max :=
  ⟨(rMin_def N h).trans ((hN1 _).trans (abs_of_pos hass.h_pos)),
   (rMax_def N h q_max).trans ((hN1 _).trans (abs_of_pos hass.h_q_max_pos))⟩
omit [Subsingleton C] in
/-- Deterministic constrained optimality specialized to `m = 1`. -/
theorem exists_detPolicy_min_of_constraint_1c1ns (hass : ErrorSuffStatAssump 1 q_max N h)
    (hd : CommDelayAssump 1 q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hN1 : ∀ v : Fin 1 → ℝ, N v = |v 0|) {r : ℝ} (hr : r ∈ Set.Icc (h 0) (h q_max)) :
    ∃ π : C → Fin 1 → ℝ, IsStationaryPolicy q_max π ∧ tildeR N h μ π = r ∧
      ∀ P : Measure (C → Fin 1 → ℝ), IsProbabilityMeasure P →
        P {π' | IsStationaryPolicy q_max π'} = 1 → ∫ π', tildeR N h μ π' ∂P = r →
          tildeD d_dur μ π ≤ ∫ π', tildeD d_dur μ π' ∂P ∧
            r * tildeD d_dur μ π ≤ (∫ π', tildeR N h μ π' ∂P) * (∫ π', tildeD d_dur μ π' ∂P) := by
  obtain ⟨hmin, hmax⟩ := rMin_rMax_eq_1c1ns hass hN1
  exact exists_detPolicy_min_of_constraint hass hd hM ⟨hmin.symm ▸ hr.1, hmax.symm ▸ hr.2⟩
omit [DecidableEq C] in
/-- Explicit formula `optDelayCurve r = d_dur (fun _ ↦ scalarInv q_max h r) c` for 1C1NS. -/
theorem optDelayCurve_subsingleton (hass : ErrorSuffStatAssump 1 q_max N h)
    (hN1 : ∀ v : Fin 1 → ℝ, N v = |v 0|) (c : C) (hμ : μ c = 1) {r : ℝ}
    (hr : r ∈ Set.Icc (h 0) (h q_max)) :
    optDelayCurve q_max N h d_dur μ r = d_dur (fun _ ↦ scalarInv q_max h r) c := by
  let π₀ : C → Fin 1 → ℝ := fun _ _ ↦ scalarInv q_max h r
  have hπ₀ : IsStationaryPolicy q_max π₀ :=
    fun _ _ ↦ scalarInv_mem_Icc hass.hq_max.le hass.h_cont hass.h_mono r
  have hset : {π | IsStationaryPolicy q_max π ∧ tildeR N h μ π = r} = {π₀} := Set.ext fun π ↦
    ⟨fun ⟨hπ, hR⟩ ↦ Set.mem_singleton_iff.mpr <| by
      rw [tildeR_apply, Fintype.sum_subsingleton _ c, hμ, one_mul, hN1] at hR
      have hp0 : 0 < h (π c 0) := hass.h_pos.trans_le (hass.vecMap_mem_rVecSet (hπ c) 0).1
      change |h (π c 0)| = r at hR; rw [abs_of_pos hp0] at hR
      ext c' j; rw [Subsingleton.elim c' c, Fin.eq_zero j]
      exact hass.h_mono.injOn (hπ c 0) (hπ₀ c 0)
        (hR.trans (apply_scalarInv_self hass.hq_max.le hass.h_cont hass.h_mono hr).symm),
     fun hp ↦ by
      rw [Set.mem_singleton_iff.mp hp]; refine ⟨hπ₀, ?_⟩
      rw [tildeR_apply, Fintype.sum_subsingleton _ c, hμ, one_mul, hN1]
      change |h (scalarInv q_max h r)| = r
      rw [apply_scalarInv_self hass.hq_max.le hass.h_cont hass.h_mono hr,
        abs_of_pos (hass.h_pos.trans_le hr.1)]⟩
  rw [optDelayCurve_def, hset, Set.image_singleton, csInf_singleton, tildeD_apply,
    Fintype.sum_subsingleton _ c, hμ, one_mul]
end OneC1NSDelayCurve

/-! ### 4. Lower-Frontier / Extreme-Point Equivalences and Non-Extreme Fixed-Point Exclusion -/

section EquivalencesAndFixedPointExclusion
variable {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ} {q_max : ℝ}
variable {N : (Fin m → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin m → ℝ) → C → ℝ} {M : Matrix C C ℝ}
variable {μ : C → ℝ}
private lemma optDelayCurve_mem_cf (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max)) :
    (r, optDelayCurve q_max N h d_dur μ r) ∈ convFeasibleSet q_max N h d_dur μ :=
  subset_convFeasibleSet _ _ _ _ _ (optDelayCurve_mem_feasibleSet hass hd hM hr)
omit [DecidableEq C] in
/-- Extreme points of `convFeasibleSet` belong to `feasibleSet`. -/
theorem extremePoints_convFeasibleSet_subset_feasibleSet :
    (convFeasibleSet q_max N h d_dur μ).extremePoints ℝ ⊆ feasibleSet q_max N h d_dur μ :=
  extremePoints_convexHull_subset
/-- Every point on `optDelayCurve` over `[rMin, rMax]` is an extreme point of `convFeasibleSet`. -/
theorem optDelayCurve_mem_extremePoints_convFeasibleSet (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {r : ℝ}
    (hr : r ∈ Set.Icc (rMin N h) (rMax N h q_max)) :
    (r, optDelayCurve q_max N h d_dur μ r) ∈
      (convFeasibleSet q_max N h d_dur μ).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨optDelayCurve_mem_cf hass hd.commDelay hM hr, ?_⟩
  rintro y hy z hz ⟨u, v, hu, hv, huv, hseg⟩
  have hy_p := pos_of_mem_convFeasibleSet hass hd.commDelay hM hy
  have hz_p := pos_of_mem_convFeasibleSet hass hd.commDelay hM hz
  have hy_f := optDelayCurve_le_of_mem_convFeasibleSet hass hd.commDelay hM hy
  have hz_f := optDelayCurve_le_of_mem_convFeasibleSet hass hd.commDelay hM hz
  have h1 : u * y.1 + v * z.1 = r := congrArg Prod.fst hseg
  have h2 : u * y.2 + v * z.2 = optDelayCurve q_max N h d_dur μ r := congrArg Prod.snd hseg
  have hyeq : y.1 = z.1 := by
    by_contra hne
    have hlt := (strictConvexOn_optDelayCurve hass hd hM).2 ⟨hy_p.1, hy_p.2.1⟩
      ⟨hz_p.1, hz_p.2.1⟩ hne hu hv huv
    simp only [smul_eq_mul, h1] at hlt; nlinarith
  have hyr : y.1 = r := by nlinarith
  exact Prod.ext hyr (by subst hyr; rw [← hyeq] at hz_f; nlinarith)
/-- Unconditional 3-way equivalence characterizing `optDelayCurve` on `convFeasibleSet`. -/
theorem mcmns_lower_equiv_tfae (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) (x : ℝ × ℝ) :
    List.TFAE
      [∃ r ∈ Set.Icc (rMin N h) (rMax N h q_max), x = (r, optDelayCurve q_max N h d_dur μ r),
       x ∈ convFeasibleSet q_max N h d_dur μ ∧
         ∀ d', (x.1, d') ∈ convFeasibleSet q_max N h d_dur μ → x.2 ≤ d',
       x ∈ convFeasibleSet q_max N h d_dur μ ∧
         ∀ d', (x.1, d') ∈ convFeasibleSet q_max N h d_dur μ → x.1 * x.2 ≤ x.1 * d'] := by
  set CF := convFeasibleSet q_max N h d_dur μ; set f := optDelayCurve q_max N h d_dur μ
  set P₁ := ∃ r ∈ Set.Icc (rMin N h) (rMax N h q_max), x = (r, f r)
  have h21 : (x ∈ CF ∧ ∀ d', (x.1, d') ∈ CF → x.2 ≤ d') ↔ P₁ :=
    ⟨fun ⟨hx, hmin⟩ ↦ by
      have hp := pos_of_mem_convFeasibleSet hass hd hM hx
      exact ⟨x.1, ⟨hp.1, hp.2.1⟩, Prod.ext rfl (le_antisymm
        (hmin (f x.1) (optDelayCurve_mem_cf hass hd hM ⟨hp.1, hp.2.1⟩))
        (optDelayCurve_le_of_mem_convFeasibleSet hass hd hM hx))⟩,
     fun ⟨r, hr, hxeq⟩ ↦ ⟨hxeq ▸ optDelayCurve_mem_cf hass hd hM hr, fun d' hd' ↦ by
       simpa [hxeq] using optDelayCurve_le_of_mem_convFeasibleSet hass hd hM hd'⟩⟩
  have h32 : (x ∈ CF ∧ ∀ d', (x.1, d') ∈ CF → x.1 * x.2 ≤ x.1 * d') ↔
      (x ∈ CF ∧ ∀ d', (x.1, d') ∈ CF → x.2 ≤ d') :=
    ⟨fun ⟨hx, hm⟩ ↦ ⟨hx, fun d' hd' ↦ le_of_mul_le_mul_left (hm d' hd')
      (pos_of_mem_convFeasibleSet hass hd hM hx).2.2.1⟩,
     fun ⟨hx, hm⟩ ↦ ⟨hx, fun d' hd' ↦ mul_le_mul_of_nonneg_left (hm d' hd')
       (pos_of_mem_convFeasibleSet hass hd hM hx).2.2.1.le⟩⟩
  refine List.tfae_of_forall (b := P₁) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl; exacts [Iff.rfl, h21, h32.trans h21]
/-- 5-way equivalence between `optDelayCurve`, ray minimality, vertical / product minimality, and
extreme points of `convFeasibleSet` under the upper-chord bound `optDelayChord`. -/
theorem mcmns_equiv_tfae (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hchord : ∀ z ∈ feasibleSet q_max N h d_dur μ, z.2 ≤ optDelayChord q_max N h d_dur μ z.1)
    (x : ℝ × ℝ) :
    List.TFAE
      [∃ r ∈ Set.Icc (rMin N h) (rMax N h q_max), x = (r, optDelayCurve q_max N h d_dur μ r),
       x ∈ convFeasibleSet q_max N h d_dur μ ∧
         ∀ α ∈ Set.Ioo (0 : ℝ) 1, α • x ∉ convFeasibleSet q_max N h d_dur μ,
       x ∈ convFeasibleSet q_max N h d_dur μ ∧
         ∀ d', (x.1, d') ∈ convFeasibleSet q_max N h d_dur μ → x.2 ≤ d',
       x ∈ convFeasibleSet q_max N h d_dur μ ∧
         ∀ d', (x.1, d') ∈ convFeasibleSet q_max N h d_dur μ → x.1 * x.2 ≤ x.1 * d',
       x ∈ (convFeasibleSet q_max N h d_dur μ).extremePoints ℝ] := by
  set CF := convFeasibleSet q_max N h d_dur μ; set f := optDelayCurve q_max N h d_dur μ
  set ch := optDelayChord q_max N h d_dur μ; set a := rMin N h; set b := rMax N h q_max
  set P₁ := ∃ r ∈ Set.Icc a b, x = (r, f r)
  have hab : a < b := hass.rMin_lt_rMax; have hba : 0 < b - a := sub_pos.mpr hab
  have hch_id (u : ℝ) := optDelayChord_comb (d_dur := d_dur) (μ := μ) hass u
  have hlow := mcmns_lower_equiv_tfae hass hd.commDelay hM x
  have hch_CF : CF ⊆ {z : ℝ × ℝ | z.2 ≤ ch z.1} :=
    convexHull_min hchord fun u hu v hv s t _ _ hst ↦ by
      change u.2 ≤ ch u.1 at hu; change v.2 ≤ ch v.1 at hv
      change s * u.2 + t * v.2 ≤ ch (s * u.1 + t * v.1)
      have hc : ch (s * u.1 + t * v.1) = s * ch u.1 + t * ch v.1 := by
        rw [eq_sub_of_add_eq' hst]; dsimp [ch]; rw [optDelayChord_def, optDelayChord_def,
          optDelayChord_def]; dsimp only [a, b] at hba; field_simp [hba.ne']; ring
      nlinarith
  have hpa : (a, f a) ∈ CF := optDelayCurve_mem_cf hass hd.commDelay hM ⟨le_rfl, hab.le⟩
  have hpb : (b, f b) ∈ CF := optDelayCurve_mem_cf hass hd.commDelay hM ⟨hab.le, le_rfl⟩
  have hfb_le : f b ≤ f a :=
    antitoneOn_optDelayCurve hass hd.commDelay hM ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  have hstrict_chord (hx : x ∈ CF) (hlt : f x.1 < x.2) :
      let θ := (b - x.1) / (b - a)
      0 < θ ∧ 0 < 1 - θ ∧ a < x.1 ∧ a * ch x.1 < x.1 * f a := by
    intro θ; have hp := pos_of_mem_convFeasibleSet hass hd.commDelay hM hx
    have hxc : x.2 ≤ ch x.1 := hch_CF hx
    have h1 : θ * a + (1 - θ) * b = x.1 := congrArg Prod.fst (hch_id x.1)
    have h2 : θ * f a + (1 - θ) * f b = ch x.1 := congrArg Prod.snd (hch_id x.1)
    have hb_lt : x.1 < b := lt_of_le_of_ne hp.2.1 fun heq ↦ by
      have hθz : θ = 0 := by dsimp [θ]; rw [heq, sub_self, zero_div]
      have h1' : f x.1 < x.2 := hlt; rw [heq] at h1' hxc h2; rw [hθz] at h2; linarith
    have ha_lt : a < x.1 := lt_of_le_of_ne hp.1 fun heq ↦ by
      have hθo : θ = 1 := by dsimp [θ]; rw [← heq, div_self hba.ne']
      have h1' : f x.1 < x.2 := hlt; rw [← heq] at h1' hxc h2; rw [hθo] at h2; linarith
    have hθ0 : 0 < θ := div_pos (sub_pos.mpr hb_lt) hba
    have hθ1 : 0 < 1 - θ := by
      rw [show 1 - θ = (x.1 - a) / (b - a) by dsimp [θ]; field_simp [hba.ne']; ring]
      exact div_pos (sub_pos.mpr ha_lt) hba
    have hfb_pos : 0 < f b := (pos_of_mem_convFeasibleSet hass hd.commDelay hM hpb).2.2.2
    exact ⟨hθ0, hθ1, ha_lt, by
      nlinarith [mul_pos hθ1 (show 0 < b * f a - a * f b by nlinarith [hass.rMin_pos])]⟩
  have h21 : (x ∈ CF ∧ ∀ α ∈ Set.Ioo (0 : ℝ) 1, α • x ∉ CF) ↔ P₁ := by
    refine ⟨fun ⟨hx, hray⟩ ↦ ?_, fun ⟨r, hr, hxeq⟩ ↦ ?_⟩
    · have hp := pos_of_mem_convFeasibleSet hass hd.commDelay hM hx
      refine ⟨x.1, ⟨hp.1, hp.2.1⟩, Prod.ext rfl (le_antisymm ?_
        (optDelayCurve_le_of_mem_convFeasibleSet hass hd.commDelay hM hx))⟩
      by_contra! hlt; obtain ⟨_, _, ha_lt, hach⟩ := hstrict_chord hx hlt
      have hxc : x.2 ≤ ch x.1 := hch_CF hx
      have hga : (x.2 / x.1) * a - f a < 0 := by
        rw [div_mul_eq_mul_div, sub_neg, div_lt_iff₀ hp.2.2.1]; nlinarith [hass.rMin_pos]
      have hcont : ContinuousOn (fun s ↦ (x.2 / x.1) * s - f s) (Set.Icc a x.1) :=
        (continuousOn_const.mul continuousOn_id).sub
          ((continuousOn_optDelayCurve hass hd.commDelay hM).mono (Set.Icc_subset_Icc_right hp.2.1))
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Ioo ha_lt.le hcont
        ⟨hga, by rw [div_mul_cancel₀ _ hp.2.2.1.ne']; linarith⟩
      dsimp only at hs0
      exact hray (s / x.1) ⟨div_pos (hass.rMin_pos.trans hs.1) hp.2.2.1,
        (div_lt_one hp.2.2.1).mpr hs.2⟩ (by
        rw [show (s / x.1) • x = (s, f s) from Prod.ext (div_mul_cancel₀ s hp.2.2.1.ne') (by
          change (s / x.1) * x.2 = f s; linarith [show (x.2 / x.1) * s = (s / x.1) * x.2 by ring])]
        exact optDelayCurve_mem_cf hass hd.commDelay hM ⟨hs.1.le, hs.2.le.trans hp.2.1⟩)
    · refine ⟨hxeq ▸ optDelayCurve_mem_cf hass hd.commDelay hM hr, fun α hα hmem ↦ ?_⟩
      have hp := pos_of_mem_convFeasibleSet hass hd.commDelay hM hmem
      have hle := optDelayCurve_le_of_mem_convFeasibleSet hass hd.commDelay hM hmem
      rw [hxeq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul] at hp hle
      dsimp only at hp hle
      have hfr_pos := (pos_of_mem_convFeasibleSet hass hd.commDelay hM
        (optDelayCurve_mem_cf hass hd.commDelay hM hr)).2.2.2
      nlinarith [antitoneOn_optDelayCurve hass hd.commDelay hM ⟨hp.1, hp.2.1⟩ hr
        (by nlinarith [hass.rMin_pos.trans_le hr.1, hα.2]), hα.2]
  have h51 : x ∈ CF.extremePoints ℝ ↔ P₁ := by
    refine ⟨fun hx ↦ ?_, fun ⟨r, hr, hxeq⟩ ↦
      hxeq ▸ optDelayCurve_mem_extremePoints_convFeasibleSet hass hd hM hr⟩
    have hp := pos_of_mem_convFeasibleSet hass hd.commDelay hM hx.1
    refine ⟨x.1, ⟨hp.1, hp.2.1⟩, Prod.ext rfl (le_antisymm ?_
      (optDelayCurve_le_of_mem_convFeasibleSet hass hd.commDelay hM hx.1))⟩
    by_contra! hlt; have hxc : x.2 ≤ ch x.1 := hch_CF hx.1
    obtain ⟨hθ0, hθ1, ha_lt, _⟩ := hstrict_chord hx.1 hlt
    have hch_seg : (x.1, ch x.1) ∈ openSegment ℝ (a, f a) (b, f b) :=
      ⟨(b - x.1) / (b - a), 1 - (b - x.1) / (b - a), hθ0, hθ1, by ring, hch_id x.1⟩
    have hch_mem : (x.1, ch x.1) ∈ CF := (hch_id x.1) ▸
      (convex_convFeasibleSet q_max N h d_dur μ) hpa hpb hθ0.le hθ1.le (by ring)
    let s := (ch x.1 - x.2) / (ch x.1 - f x.1)
    have hd_pos : 0 < ch x.1 - f x.1 := sub_pos.mpr (hlt.trans_le hxc)
    have hs1 : 0 ≤ 1 - s := by
      rw [show 1 - s = (x.2 - f x.1) / (ch x.1 - f x.1) by dsimp [s]; field_simp [hd_pos.ne']; ring]
      exact div_nonneg (sub_nonneg.mpr hlt.le) hd_pos.le
    have hx_seg : x ∈ segment ℝ (x.1, f x.1) (x.1, ch x.1) :=
      ⟨s, 1 - s, div_nonneg (sub_nonneg.mpr hxc) hd_pos.le, hs1, by ring, Prod.ext
        (by change s * x.1 + (1 - s) * x.1 = x.1; ring)
        (by change s * f x.1 + (1 - s) * ch x.1 = x.2; dsimp [s]; field_simp [hd_pos.ne']; ring)⟩
    rcases (mem_extremePoints_iff_forall_segment.mp hx).2 (x.1, f x.1)
      (optDelayCurve_mem_cf hass hd.commDelay hM ⟨hp.1, hp.2.1⟩) (x.1, ch x.1) hch_mem hx_seg
      with heq | heq
    · exact hlt.ne (congrArg Prod.snd heq)
    · rw [heq] at hch_seg; exact ha_lt.ne (congrArg Prod.fst (hx.2 hpa hpb hch_seg))
  refine List.tfae_of_forall (b := P₁) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [Iff.rfl, h21, hlow.out 2 1, hlow.out 3 1, h51]
/-- Extreme-point characterization under `StrictCommDelayAssump` and `optDelayChord`. -/
theorem mem_extremePoints_convFeasibleSet_iff (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hchord : ∀ z ∈ feasibleSet q_max N h d_dur μ, z.2 ≤ optDelayChord q_max N h d_dur μ z.1)
    {x : ℝ × ℝ} : x ∈ (convFeasibleSet q_max N h d_dur μ).extremePoints ℝ ↔
      ∃ r ∈ Set.Icc (rMin N h) (rMax N h q_max), x = (r, optDelayCurve q_max N h d_dur μ r) :=
  (mcmns_equiv_tfae hass hd hM hchord x).out 5 1
/-- Every FFW fixed point on `convFeasibleSet` lies on `optDelayCurve` unconditionally. -/
theorem eq_optDelayCurve_of_isFFWFixedPoint (hass : ErrorSuffStatAssump m q_max N h)
    (hd : CommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {x : ℝ × ℝ}
    (hx : IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ) x) :
    x.1 ∈ Set.Icc (rMin N h) (rMax N h q_max) ∧ x = (x.1, optDelayCurve q_max N h d_dur μ x.1) := by
  have hp := pos_of_mem_convFeasibleSet hass hd hM hx.1
  have hv := hx.2 _ (optDelayCurve_mem_cf hass hd hM ⟨hp.1, hp.2.1⟩)
  simp only [pairDot_apply, gradProdObj_apply] at hv
  exact ⟨⟨hp.1, hp.2.1⟩, Prod.ext rfl (le_antisymm (le_of_mul_le_mul_left (by linarith) hp.2.2.1)
    (optDelayCurve_le_of_mem_convFeasibleSet hass hd hM hx.1))⟩
/-- Non-extreme points of `convFeasibleSet` cannot be FFW fixed points (`StrictCommDelayAssump`). -/
theorem not_isFFWFixedPoint_of_not_mem_extremePoints (hass : ErrorSuffStatAssump m q_max N h)
    (hd : StrictCommDelayAssump m q_max h d_dur) (hM : MarkovNetworkAssump C M μ) {x : ℝ × ℝ}
    (_hx : x ∈ convFeasibleSet q_max N h d_dur μ)
    (hnot : x ∉ (convFeasibleSet q_max N h d_dur μ).extremePoints ℝ) :
    ¬ IsFFWFixedPoint (convFeasibleSet q_max N h d_dur μ) x := fun hfp ↦ by
  obtain ⟨hr, hxeq⟩ := eq_optDelayCurve_of_isFFWFixedPoint hass hd.commDelay hM hfp
  exact hnot (hxeq ▸ optDelayCurve_mem_extremePoints_convFeasibleSet hass hd hM hr)
end EquivalencesAndFixedPointExclusion

section OneC1NSEquiv
variable {C : Type*} [Fintype C] [DecidableEq C] [Subsingleton C] {q_max : ℝ}
variable {N : (Fin 1 → ℝ) → ℝ} {h : ℝ → ℝ} {d_dur : (Fin 1 → ℝ) → C → ℝ} {M : Matrix C C ℝ}
variable {μ : C → ℝ}
private lemma chord_bound_1c1ns (hass : ErrorSuffStatAssump 1 q_max N h)
    (hd : CommDelayAssump 1 q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hN1 : ∀ v : Fin 1 → ℝ, N v = |v 0|) :
    ∀ z ∈ feasibleSet q_max N h d_dur μ, z.2 ≤ optDelayChord q_max N h d_dur μ z.1 := by
  obtain ⟨c₀⟩ := hM.nonempty; obtain ⟨hmin, hmax⟩ := rMin_rMax_eq_1c1ns hass hN1
  have hμ : μ c₀ = 1 := (Fintype.sum_subsingleton μ c₀).symm.trans hM.sum_mu
  rintro _ ⟨π, hπ, rfl⟩
  have hR : tildeR N h μ π = h (π c₀ 0) := by
    rw [tildeR_apply, Fintype.sum_subsingleton _ c₀, hμ, one_mul, hN1]
    exact abs_of_pos (hass.h_pos.trans_le (hass.vecMap_mem_rVecSet (hπ c₀) 0).1)
  have hr_Icc : tildeR N h μ π ∈ Set.Icc (rMin N h) (rMax N h q_max) := by
    rw [hR, hmin, hmax]; exact hass.vecMap_mem_rVecSet (hπ c₀) 0
  have hD : tildeD d_dur μ π = optDelayCurve q_max N h d_dur μ (tildeR N h μ π) := by
    rw [optDelayCurve_subsingleton hass hN1 c₀ hμ ⟨hmin ▸ hr_Icc.1, hmax ▸ hr_Icc.2⟩,
      tildeD_apply, Fintype.sum_subsingleton _ c₀, hμ, one_mul, hR]
    congr 1; ext j; rw [Fin.eq_zero j]
    exact (scalarInv_apply_self hass.hq_max.le hass.h_mono (hπ c₀ 0)).symm
  exact hD ▸ optDelayCurve_le_chord hass hd hM hr_Icc
/-- Unconditional 5-way equivalence for 1C1NS (`m = 1`, `[Subsingleton C]`). -/
theorem oneC1NS_equiv_tfae (hass : ErrorSuffStatAssump 1 q_max N h)
    (hd : StrictCommDelayAssump 1 q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hN1 : ∀ v : Fin 1 → ℝ, N v = |v 0|) (x : ℝ × ℝ) :
    List.TFAE
      [∃ r ∈ Set.Icc (rMin N h) (rMax N h q_max), x = (r, optDelayCurve q_max N h d_dur μ r),
       x ∈ convFeasibleSet q_max N h d_dur μ ∧
         ∀ α ∈ Set.Ioo (0 : ℝ) 1, α • x ∉ convFeasibleSet q_max N h d_dur μ,
       x ∈ convFeasibleSet q_max N h d_dur μ ∧
         ∀ d', (x.1, d') ∈ convFeasibleSet q_max N h d_dur μ → x.2 ≤ d',
       x ∈ convFeasibleSet q_max N h d_dur μ ∧
         ∀ d', (x.1, d') ∈ convFeasibleSet q_max N h d_dur μ → x.1 * x.2 ≤ x.1 * d',
       x ∈ (convFeasibleSet q_max N h d_dur μ).extremePoints ℝ] :=
  mcmns_equiv_tfae hass hd hM (chord_bound_1c1ns hass hd.commDelay hM hN1) x
/-- Extreme-point characterization for 1C1NS (`m = 1`, `[Subsingleton C]`). -/
theorem mem_extremePoints_convFeasibleSet_1c1ns_iff (hass : ErrorSuffStatAssump 1 q_max N h)
    (hd : StrictCommDelayAssump 1 q_max h d_dur) (hM : MarkovNetworkAssump C M μ)
    (hN1 : ∀ v : Fin 1 → ℝ, N v = |v 0|) {x : ℝ × ℝ} :
    x ∈ (convFeasibleSet q_max N h d_dur μ).extremePoints ℝ ↔
      ∃ r ∈ Set.Icc (rMin N h) (rMax N h q_max), x = (r, optDelayCurve q_max N h d_dur μ r) :=
  (oneC1NS_equiv_tfae hass hd hM hN1 x).out 5 1
end OneC1NSEquiv
end Papers.arxiv_2301_04430
