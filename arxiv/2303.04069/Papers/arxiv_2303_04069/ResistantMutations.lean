module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Céline Bonnet, Hélène Leman, "Site
   frequency spectrum of a rescued population under rare resistant mutations", arXiv:2303.04069,
   https://arxiv.org/abs/2303.04069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04069.AncestralResistant
public import Papers.arxiv_2303_04069.SFSAnalyticLimits

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Resistant-Origin Site Frequency Spectrum (`Section 4.1`, Eqs. (14)–(17), Lemmas 4.1–4.2)

Formalizes Section 4.1 of `arXiv:2303.04069v1` (`2023-03-07`, `main.tex:461-648`) under standard
Lean axioms: joint measurability and Tonelli integrability of `popSFSResistant` and
exact decomposition `𝔼[S̄_i^N(t_N)] = P(N, i) + R(N, i)`,
uniform multi-ancestral bound and `Lemma 4.1`,
large-frequency pointwise bound and `Lemma 4.2(i)`–`(ii)`, and the sign disproof for the literal
`\label{def:K}` integrand.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_04069

open Real MeasureTheory Filter Set ProbabilityTheory Asymptotics
open scoped ENNReal MeasureTheory Topology Asymptotics

/-! ### Definitions, joint measurability, integrability, and stochastic decomposition -/

/-- Expected resistant-clade SFS contribution at elapsed time `u ≥ 0` (and `0` for `u < 0`). -/
noncomputable def resSingleExp (b₁ d₁ ω : ℝ) (i : ℕ) (u : ℝ) : ℝ :=
  if 0 ≤ u then ω * Real.exp (lambda1 b₁ d₁ * u) *
    sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * u)) else 0

theorem resSingleExp_def : resSingleExp = fun (b₁ d₁ ω : ℝ) (i : ℕ) (u : ℝ) ↦ if 0 ≤ u then
    ω * Real.exp (lambda1 b₁ d₁ * u) * sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * u))
  else 0 := by rfl

@[simp, grind =]
theorem resSingleExp_apply (b₁ d₁ ω : ℝ) (i : ℕ) (u : ℝ) : resSingleExp b₁ d₁ ω i u =
    if 0 ≤ u then ω * Real.exp (lambda1 b₁ d₁ * u) *
      sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * u)) else 0 := by rfl

theorem resSingleExp_of_neg {b₁ d₁ ω : ℝ} (i : ℕ) {u : ℝ} (hu : u < 0) :
    resSingleExp b₁ d₁ ω i u = 0 := by
  rw [resSingleExp_apply, ite_eq_right_iff.mpr fun h ↦ (hu.not_ge h).elim]

theorem resSingleExp_nonneg {b₁ d₁ ω : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω)
    (i : ℕ) (u : ℝ) : 0 ≤ resSingleExp b₁ d₁ ω i u := by
  rw [resSingleExp_apply]; split_ifs with hu
  · exact mul_nonneg (mul_nonneg hω (Real.exp_pos _).le)
      (sfsPartialIntegral_bounds hd₁ hb₁ i (Real.one_le_exp (mul_nonneg (lambda1_pos hb₁).le hu))).1
  · exact le_rfl

theorem resSingleExp_le {b₁ d₁ ω : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω)
    (i : ℕ) {u T : ℝ} (huT : u ≤ T) :
    resSingleExp b₁ d₁ ω i u ≤ ω * (b₁ / lambda1 b₁ d₁) * Real.exp (lambda1 b₁ d₁ * T) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
  rw [resSingleExp_apply]; split_ifs with hu
  · have hexp1 : 1 ≤ Real.exp (lambda1 b₁ d₁ * u) := Real.one_le_exp (mul_nonneg hlam1.le hu)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left huT hlam1.le)) hω)
      ((sfsPartialIntegral_bounds hd₁ hb₁ i hexp1).2.trans (sfsShapeIntegral_le hd₁ hb₁ i))
      (sfsPartialIntegral_bounds hd₁ hb₁ i hexp1).1
      (mul_nonneg hω (Real.exp_pos _).le)).trans_eq (by ring)
  · positivity

/-- Measurability of `resSingleExp b₁ d₁ ω i`. -/
@[fun_prop]
theorem measurable_resSingleExp {b₁ d₁ : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (ω : ℝ) (i : ℕ) :
    Measurable (resSingleExp b₁ d₁ ω i) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
  have hdb : d₁ / b₁ < 1 := (div_lt_one hb₁pos).mpr hb₁
  let g : ℝ → ℝ := fun y ↦ (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (i - 1)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := ContinuousOn.mul (ContinuousOn.div (by fun_prop)
    (by fun_prop) fun y hy ↦ by linarith [mul_le_of_le_one_right (div_nonneg hd₁ hb₁pos.le) hy.2])
    (continuous_pow (i - 1)).continuousOn
  have hprim : ContinuousOn (fun u : ℝ ↦ ∫ y in (0 : ℝ)..u, g y) (Set.Icc 0 1) := by
    rw [← Set.uIcc_of_le zero_le_one]; exact intervalIntegral.continuousOn_primitive_interval
      (by rw [Set.uIcc_of_le zero_le_one]; exact hg_cont.integrableOn_Icc (μ := volume))
  have hsfs : ContinuousOn (sfsPartialIntegral b₁ d₁ i) (Set.Ici 1) := by
    rw [show sfsPartialIntegral b₁ d₁ i =
        (fun u : ℝ ↦ ∫ y in (0 : ℝ)..u, g y) ∘ (fun x : ℝ ↦ (x - 1) / (x - d₁ / b₁)) from
      funext fun x ↦ sfsPartialIntegral_apply b₁ d₁ i x]
    exact hprim.comp (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ (hx : 1 ≤ _) ↦ by
      linarith) fun _ (hx : 1 ≤ _) ↦ have hd : 0 < _ - d₁ / b₁ := by linarith
      ⟨div_nonneg (sub_nonneg.mpr hx) hd.le, (div_le_one hd).mpr (by linarith)⟩
  let f : ℝ → ℝ := fun u ↦ ω * Real.exp (lambda1 b₁ d₁ * max 0 u) *
    sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * max 0 u))
  have hf_cont : Continuous f := Continuous.mul (Continuous.mul continuous_const (by fun_prop))
    (hsfs.comp_continuous (by fun_prop)
      fun u ↦ Real.one_le_exp (mul_nonneg hlam1.le (le_max_left 0 u)))
  rw [show resSingleExp b₁ d₁ ω i = fun u ↦ if 0 ≤ u then f u else 0 from
    funext fun u ↦ by by_cases hu : 0 ≤ u <;> simp [resSingleExp_apply, f, hu]]
  exact Measurable.ite measurableSet_Ici hf_cont.measurable measurable_const

/-- Multi-ancestral resistant remainder on events with at least two ancestral resistant cells. -/
noncomputable def resistantMultiRemainder
    (b₀ d₀ b₁ d₁ ω γ α t : ℝ) (ν : Measure ℕ) (N i : ℕ) : ℝ := by
  classical
  exact (N : ℝ) * ∫ η in {η | 2 ≤ ancestralResistantCount η},
    (if h : (ancestralResistantSet η).Finite then ∑ u ∈ h.toFinset,
      resSingleExp b₁ d₁ ω i (timeScale t N - sensBirthTime η u) else 0)
    ∂sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν

theorem resistantMultiRemainder_def : resistantMultiRemainder =
    fun (b₀ d₀ b₁ d₁ ω γ α t : ℝ) (ν : Measure ℕ) (N i : ℕ) ↦ by
      classical
      exact (N : ℝ) * ∫ η in {η | 2 ≤ ancestralResistantCount η},
        (if h : (ancestralResistantSet η).Finite then ∑ u ∈ h.toFinset,
          resSingleExp b₁ d₁ ω i (timeScale t N - sensBirthTime η u) else 0)
        ∂sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν := by rfl

theorem resistantMultiRemainder_apply (b₀ d₀ b₁ d₁ ω γ α t : ℝ) (ν : Measure ℕ) (N i : ℕ) :
    resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i = by
      classical
      exact (N : ℝ) * ∫ η in {η | 2 ≤ ancestralResistantCount η},
        (if h : (ancestralResistantSet η).Finite then ∑ u ∈ h.toFinset,
          resSingleExp b₁ d₁ ω i (timeScale t N - sensBirthTime η u) else 0)
        ∂sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν := by rfl

theorem resistantMultiRemainder_nonneg {b₀ d₀ b₁ d₁ ω : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (hω : 0 ≤ ω) (γ α t : ℝ) (ν : Measure ℕ) (N i : ℕ) :
    0 ≤ resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i := by
  classical
  rw [resistantMultiRemainder_apply]; refine mul_nonneg (Nat.cast_nonneg N) (setIntegral_nonneg
    (measurable_ancestralResistantCount measurableSet_Ici) fun η _ ↦ ?_)
  split_ifs <;> [exact Finset.sum_nonneg fun u _ ↦ resSingleExp_nonneg hd₁ hb₁ hω i _; exact le_rfl]

private lemma tsum_indicator_set_eq {Ω α : Type*} (S : Ω → Set α) (ω : Ω) : by
    classical
    exact (∑' u : α, {ω' | u ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) =
      if (S ω).Finite then ((S ω).ncard : ℝ≥0∞) else ⊤ := by
  classical
  rw [show (fun u : α ↦ {ω' | u ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) =
      (S ω).indicator (fun _ ↦ (1 : ℝ≥0∞)) by ext u; by_cases h : u ∈ S ω <;> simp [h]]
  split_ifs with hfin
  · rw [tsum_eq_sum (s := hfin.toFinset) fun u hu ↦ Set.indicator_of_notMem (by simpa using hu) _,
      Finset.sum_congr rfl fun u hu ↦ Set.indicator_of_mem (hfin.mem_toFinset.mp hu) _,
      Finset.sum_const, nsmul_one, Set.ncard_eq_toFinset_card _ hfin]
  · refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (r : ℝ)
    obtain ⟨F, hFS, hcard⟩ := Set.Infinite.exists_subset_card_eq hfin k
    exact ((ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_natCast k ▸
      ENNReal.ofReal_le_ofReal hk.le : (r : ℝ≥0∞) ≤ k)).trans ((show (k : ℝ≥0∞) =
        ∑ u ∈ F, (S ω).indicator (fun _ ↦ (1 : ℝ≥0∞)) u by
          rw [Finset.sum_congr rfl fun u hu ↦ Set.indicator_of_mem (hFS hu) _,
            Finset.sum_const, hcard, nsmul_one]) ▸ sum_le_tsum F)

private lemma measurable_ncard_of_set {Ω α : Type*} [MeasurableSpace Ω] [Countable α]
    {S : Ω → Set α} (hS : ∀ u, MeasurableSet {ω | u ∈ S ω}) :
    Measurable (fun ω ↦ (S ω).ncard) := by
  classical
  have heq : (fun ω ↦ (S ω).ncard) =
      fun ω ↦ ⌊(∑' u : α, {ω' | u ∈ S ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω).toReal⌋₊ := by
    ext ω; rw [tsum_indicator_set_eq]
    split_ifs with h <;> [simp; (rw [Set.Infinite.ncard h]; simp)]
  exact heq ▸ Nat.measurable_floor.comp
    (ENNReal.measurable_toReal.comp (Measurable.tsum fun u ↦ measurable_const.indicator (hS u)))

private lemma measurable_finsetSum_enn_of_set {Ω α : Type*} [MeasurableSpace Ω] [Countable α]
    {S : Ω → Set α} (hS : ∀ u, MeasurableSet {ω | u ∈ S ω}) {v : α → Ω → ℝ≥0∞}
    (hv : ∀ u, Measurable (v u)) : by
    classical
    exact Measurable fun ω ↦ if h : (S ω).Finite then ∑ u ∈ h.toFinset, v u ω else 0 := by
  classical
  have hfin_m : MeasurableSet {ω | (S ω).Finite} :=
    (show {ω | (S ω).Finite} = (fun ω ↦ ∑' u : α, {ω' | u ∈ S ω'}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω) ⁻¹' Set.Iio ⊤ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, tsum_indicator_set_eq]
      split_ifs with h <;> simp [h, ENNReal.natCast_lt_top]) ▸
    (Measurable.tsum fun u ↦ measurable_const.indicator (hS u)) measurableSet_Iio
  have heq : (fun ω ↦ if h : (S ω).Finite then ∑ u ∈ h.toFinset, v u ω else 0) =
      {ω | (S ω).Finite}.indicator fun ω ↦ ∑' u : α, {ω' | u ∈ S ω'}.indicator (v u) ω := by
    ext ω; by_cases hfin : (S ω).Finite
    · simp only [Set.indicator_of_mem (show ω ∈ {ω | (S ω).Finite} from hfin), hfin, ↓reduceDIte]
      rw [tsum_eq_sum (s := hfin.toFinset) fun u hu ↦
        Set.indicator_of_notMem (by simpa [hfin.mem_toFinset] using hu) _]
      exact Finset.sum_congr rfl fun u hu ↦
        (Set.indicator_of_mem (s := {ω' | u ∈ S ω'}) (hfin.mem_toFinset.mp hu) _).symm
    · simp [hfin]
  exact heq ▸ (Measurable.tsum fun u ↦ (hv u).indicator (hS u)).indicator hfin_m

private lemma measurableSet_mem_ancestralResistantSet (u : List ℕ) :
    MeasurableSet {η : SensTreeConfig | u ∈ ancestralResistantSet η} :=
  (show {η : SensTreeConfig | u ∈ ancestralResistantSet η} =
    (fun η ↦ ancestralResistant η u) ⁻¹' {true} by ext η; simp) ▸
    measurable_ancestralResistant u (.singleton true)

private lemma measurable_ctNeutralSFS_uncurry (i : ℕ) :
    Measurable fun p : (List ℕ → ℝ × Bool × ℕ) × ℝ ↦ ctNeutralSFS p.1 i p.2 := by
  classical
  let Ω := (List ℕ → ℝ × Bool × ℕ) × ℝ
  have hborn : ∀ u : List ℕ, MeasurableSet {p : Ω | u ∈ ctBornSet p.1 p.2} := fun u ↦ by
    simp only [mem_ctBornSet_iff, Set.ofPred_and]
    exact (((measurable_ctBinaryAlive u).comp measurable_fst) (.singleton true)).inter
      (measurableSet_le ((measurable_ctBirthTime u).comp measurable_fst) measurable_snd)
  have hsub : ∀ u : List ℕ, Measurable fun p : Ω ↦ ctSubtreePopSize p.1 u p.2 := fun u ↦ by
    simp_rw [ctSubtreePopSize_def]
    refine measurable_ncard_of_set (S := fun p : Ω ↦ {v | u <+: v ∧ ctAliveAt p.1 p.2 v}) fun v ↦ ?_
    by_cases huv : u <+: v
    · rw [show {p : Ω | v ∈ {a | u <+: a ∧ ctAliveAt p.1 p.2 a}} =
          ((fun ω ↦ ctBinaryAlive ω v) ∘ Prod.fst ⁻¹' {true}) ∩
          ({p : Ω | ctBirthTime p.1 v ≤ p.2} ∩
            {p : Ω | p.2 < ctBirthTime p.1 v + ctHoldingTime p.1 v}) by
        ext p; simp [huv, ctAliveAt_iff]]
      exact (((measurable_ctBinaryAlive v).comp measurable_fst) (.singleton true)).inter
        ((measurableSet_le ((measurable_ctBirthTime v).comp measurable_fst) measurable_snd).inter
          (measurableSet_lt measurable_snd
            (((measurable_ctBirthTime v).add (measurable_ctHoldingTime v)).comp measurable_fst)))
    · simp [huv]
  let v : List ℕ → Ω → ℝ≥0∞ := fun u p ↦
    if u ≠ [] ∧ ctSubtreePopSize p.1 u p.2 = i then ((p.1 u).2.2 : ℝ≥0∞) else 0
  have hv : ∀ u, Measurable (v u) := fun u ↦ Measurable.ite (by
      by_cases hne : u ≠ []
      · simpa [hne] using measurableSet_eq_fun (hsub u) measurable_const
      · simp [hne]) ((measurable_from_nat (α := ℝ≥0∞)).comp (measurable_snd.comp
    (measurable_snd.comp ((measurable_pi_apply u).comp measurable_fst)))) measurable_const
  exact (show (fun p : Ω ↦ ctNeutralSFS p.1 i p.2) = fun p ↦ ⌊(if h : (ctBornSet p.1 p.2).Finite
      then ∑ u ∈ h.toFinset, v u p else 0).toReal⌋₊ by
    ext p; by_cases hfin : (ctBornSet p.1 p.2).Finite
    · simp only [hfin, ↓reduceDIte, ctNeutralSFS_of_finite hfin, v, ← Finset.sum_filter,
        ← Nat.cast_sum, ENNReal.toReal_natCast, Nat.floor_natCast]
    · simp [hfin, ctNeutralSFS_of_infinite hfin]) ▸ Nat.measurable_floor.comp
    (ENNReal.measurable_toReal.comp
      (measurable_finsetSum_enn_of_set (S := fun p : Ω ↦ ctBornSet p.1 p.2) hborn hv))

/-- Measurability of `sfsResistantCell · i t` on `RescueConfig`. -/
@[fun_prop]
theorem measurable_sfsResistantCell (i : ℕ) (t : ℝ) :
    Measurable fun ω : RescueConfig ↦ sfsResistantCell ω i t := by
  classical
  have hQ : ∀ u : List ℕ, MeasurableSet {ω : RescueConfig | u ∈ ancestralResistantSet ω.1} :=
    fun u ↦ (measurableSet_mem_ancestralResistantSet u).preimage measurable_fst
  have hv : ∀ u : List ℕ, Measurable fun ω : RescueConfig ↦
      (ctNeutralSFS (ctBinaryShift u ω.2) i (t - sensBirthTime ω.1 u) : ℝ≥0∞) := fun u ↦
    (measurable_from_nat (α := ℝ≥0∞)).comp ((measurable_ctNeutralSFS_uncurry i).comp
      (((measurable_ctBinaryShift u).comp measurable_snd).prodMk
        (measurable_const.sub ((measurable_sensBirthTime u).comp measurable_fst))))
  exact (show (fun ω : RescueConfig ↦ sfsResistantCell ω i t) = fun ω ↦ ⌊(if h :
      (ancestralResistantSet ω.1).Finite then ∑ u ∈ h.toFinset,
        (ctNeutralSFS (ctBinaryShift u ω.2) i (t - sensBirthTime ω.1 u) : ℝ≥0∞)
      else 0).toReal⌋₊ by
    ext ω; by_cases hfin : (ancestralResistantSet ω.1).Finite
    · simp only [hfin, ↓reduceDIte, sfsResistantCell_of_finite hfin, ← Nat.cast_sum,
        ENNReal.toReal_natCast, Nat.floor_natCast]
    · simp [hfin, sfsResistantCell_of_infinite hfin]) ▸ Nat.measurable_floor.comp
    (ENNReal.measurable_toReal.comp
      (measurable_finsetSum_enn_of_set (S := fun ω : RescueConfig ↦ ancestralResistantSet ω.1)
        hQ hv))

/-- Measurability of `popSFSResistant · i t` on `Fin N → RescueConfig`. -/
@[fun_prop]
theorem measurable_popSFSResistant {N : ℕ} (i : ℕ) (t : ℝ) :
    Measurable fun ωs : Fin N → RescueConfig ↦ popSFSResistant ωs i t := by
  rw [show (fun ωs : Fin N → RescueConfig ↦ popSFSResistant ωs i t) = fun ωs ↦
      ∑ j : Fin N, sfsResistantCell (ωs j) i t from funext fun ωs ↦ popSFSResistant_apply ωs i t]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_sfsResistantCell i t).comp (measurable_pi_apply j)

private lemma mp_integral_comp' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq] at hg ⊢; exact (integral_map hmp.measurable.aemeasurable hg).symm

private lemma mp_eval_rescuePop (b₀ d₀ b₁ d₁ γ_N : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (N : ℕ) (j : Fin N) :
    MeasurePreserving (fun ωs : Fin N → RescueConfig ↦ ωs j)
      (rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N) (rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν) := by
  rw [rescuePopMeasure_def]; exact measurePreserving_eval _ j

private lemma pos_of_inLargeFamilyRange {r T : ℝ} {x₁ x₂ : ℝ≥0∞} {i : ℕ}
    (h : inLargeFamilyRange r T x₁ x₂ i) : 1 ≤ i :=
  Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simpa using ((inLargeFamilyRange_iff _ _ _ _ _).mp h).1

private lemma integral_ctNeutralSFS_shift_eq_zero_of_neg {b₁ d₁ : ℝ} (ν : Measure ℕ)
    (i : ℕ) (u : List ℕ) {s : ℝ} (hs : s < 0) :
    ∫ ω₂, (ctNeutralSFS (ctBinaryShift u ω₂) i s : ℝ) ∂ctBinaryTreeMeasure b₁ d₁ ν = 0 := by
  have hzero : ∀ ω₂, (ctNeutralSFS (ctBinaryShift u ω₂) i s : ℝ) = 0 := fun ω₂ ↦ by
    have hemp : ctBornSet (ctBinaryShift u ω₂) s = ∅ := by
      ext v; simp only [mem_ctBornSet_iff, mem_empty_iff_false, iff_false, not_and]
      intro _; linarith [ctBirthTime_nonneg (ctBinaryShift u ω₂) v]
    have hfin : (ctBornSet (ctBinaryShift u ω₂) s).Finite := hemp ▸ finite_empty
    have hto : hfin.toFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      rw [Set.Finite.mem_toFinset, hemp] at hv; exact hv
    rw [ctNeutralSFS_of_finite hfin i, hto]; simp
  simp [hzero]

theorem integral_ctNeutralSFS_shift_eq_resSingleExp {b₁ d₁ ω : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) {i : ℕ} (hi : 1 ≤ i) (u : List ℕ) (s : ℝ) :
    ∫ ω₂, (ctNeutralSFS (ctBinaryShift u ω₂) i s : ℝ) ∂ctBinaryTreeMeasure b₁ d₁ ν =
      resSingleExp b₁ d₁ ω i s := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [integral_ctNeutralSFS_shift_eq_zero_of_neg ν i u hs, resSingleExp_of_neg i hs]
  · rw [mp_integral_comp' (measurePreserving_ctBinaryShift b₁ d₁ ν u)
        (g := fun ω ↦ (ctNeutralSFS ω i s : ℝ))
        (measurable_from_nat.comp (measurable_ctNeutralSFS i s)).aestronglyMeasurable,
      integral_singleResistantSFS hd₁ hb₁ ν hν_int hν_mean hs hi,
      resSingleExp_apply, ite_eq_left_iff.mpr fun h ↦ (h hs).elim]

private lemma lintegral_ctNeutralSFS_shift_le {b₁ d₁ ω : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) (i : ℕ) (u : List ℕ) {s T : ℝ} (hsT : s ≤ T) :
    (∫⁻ ω₂, (ctNeutralSFS (ctBinaryShift u ω₂) i s : ℝ≥0∞) ∂ctBinaryTreeMeasure b₁ d₁ ν) ≤
      ENNReal.ofReal (max 0 T * (ω * b₁ * Real.exp (lambda1 b₁ d₁ * T))) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
  have hω : 0 ≤ ω := by linarith [integral_nonneg (μ := ν) fun k : ℕ ↦ Nat.cast_nonneg (α := ℝ) k]
  have hmp := measurePreserving_ctBinaryShift b₁ d₁ ν u
  have hint : Integrable (fun ω₂ ↦ (ctNeutralSFS (ctBinaryShift u ω₂) i s : ℝ))
      (ctBinaryTreeMeasure b₁ d₁ ν) := (hmp.integrable_comp (measurable_from_nat.comp
    (measurable_ctNeutralSFS i s)).aestronglyMeasurable).mpr
    (integrable_ctNeutralSFS hb₁pos hd₁ ν hν_int i s)
  rw [show (fun ω₂ ↦ (ctNeutralSFS (ctBinaryShift u ω₂) i s : ℝ≥0∞)) = fun ω₂ ↦
      ENNReal.ofReal (ctNeutralSFS (ctBinaryShift u ω₂) i s : ℝ) from
      funext fun _ ↦ (ENNReal.ofReal_natCast _).symm,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_; rcases lt_or_ge s 0 with hs | hs
  · rw [integral_ctNeutralSFS_shift_eq_zero_of_neg ν i u hs]; positivity
  · rw [mp_integral_comp' hmp (g := fun ω ↦ (ctNeutralSFS ω i s : ℝ))
        (measurable_from_nat.comp (measurable_ctNeutralSFS i s)).aestronglyMeasurable,
      integral_ctNeutralSFS_eq_intervalIntegral hb₁pos hd₁ ν hν_int hν_mean hs i]
    by_cases hint_lhs : IntervalIntegrable (fun a : ℝ ↦ ω * b₁ * Real.exp ((b₁ - d₁) * a) *
        (ctBinaryTreeMeasure b₁ d₁ ν).real {ω' | ctPopSize ω' (s - a) = i}) volume 0 s
    · refine (intervalIntegral.integral_mono_on hs hint_lhs intervalIntegrable_const
          fun a ha ↦ ?_).trans (by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hsT.trans (le_max_right 0 T)) (by positivity))
      rw [← lambda1_apply]
      exact (mul_le_mul_of_nonneg_left measureReal_le_one (by positivity)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (ha.2.trans hsT) hlam1.le)) (by positivity))
    · rw [intervalIntegral.integral_undef hint_lhs]; positivity

private lemma lintegral_sfsResistantCell_of_finite (Q : Measure (List ℕ → ℝ × Bool × ℕ))
    {η : SensTreeConfig} (hfin : (ancestralResistantSet η).Finite) (i : ℕ) (t : ℝ) :
    (∫⁻ ω₂, (sfsResistantCell (η, ω₂) i t : ℝ≥0∞) ∂Q) = ∑ u ∈ hfin.toFinset,
      ∫⁻ ω₂, (ctNeutralSFS (ctBinaryShift u ω₂) i (t - sensBirthTime η u) : ℝ≥0∞) ∂Q := by
  rw [show (fun ω₂ ↦ (sfsResistantCell (η, ω₂) i t : ℝ≥0∞)) = fun ω₂ ↦ ∑ u ∈ hfin.toFinset,
      (ctNeutralSFS (ctBinaryShift u ω₂) i (t - sensBirthTime η u) : ℝ≥0∞) from
    funext fun ω₂ ↦ by rw [sfsResistantCell_of_finite hfin, Nat.cast_sum],
    lintegral_finsetSum (f := fun u ω₂ ↦
      (ctNeutralSFS (ctBinaryShift u ω₂) i (t - sensBirthTime η u) : ℝ≥0∞)) hfin.toFinset
      fun u _ ↦ ((measurable_from_nat (α := ℝ≥0∞)).comp
        ((measurable_ctNeutralSFS i _).comp (measurable_ctBinaryShift u)))]

/-- Integrability of `sfsResistantCell · i t` under `rescueCellMeasure`. -/
theorem integrable_sfsResistantCell {b₀ d₀ b₁ d₁ ω γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hγ : γ_N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) (i : ℕ) (t : ℝ) :
    Integrable (fun ωc : RescueConfig ↦ (sfsResistantCell ωc i t : ℝ))
      (rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν) := by
  let S := sensTreeMeasure b₀ d₀ γ_N ν; let Q := ctBinaryTreeMeasure b₁ d₁ ν
  let C := max 0 t * (ω * b₁ * Real.exp (lambda1 b₁ d₁ * t))
  refine ⟨(measurable_from_nat.comp (measurable_sfsResistantCell i t)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  simp_rw [ENNReal.ofReal_natCast]; rw [rescueCellMeasure_def, lintegral_prod
    (fun ωc : RescueConfig ↦ (sfsResistantCell ωc i t : ℝ≥0∞))
    (measurable_from_nat.comp (measurable_sfsResistantCell i t)).aemeasurable]
  have hle_ae : (fun η : SensTreeConfig ↦ ∫⁻ ω₂, (sfsResistantCell (η, ω₂) i t : ℝ≥0∞) ∂Q) ≤ᵐ[S]
      fun η ↦ (ancestralResistantCount η : ℝ≥0∞) * ENNReal.ofReal C := by
    filter_upwards [ae_finite_ancestralResistantSet hb₀ hd₀ hγ ν] with η hfin
    rw [lintegral_sfsResistantCell_of_finite Q hfin i t]
    exact (Finset.sum_le_sum fun u _ ↦ lintegral_ctNeutralSFS_shift_le hd₁ hb₁ ν hν_int hν_mean i
      u (sub_le_self t (sensBirthTime_nonneg η u))).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin,
          ← ancestralResistantCount_apply])
  have hint_count : ∫⁻ η, (ancestralResistantCount η : ℝ≥0∞) ∂S < ⊤ := by
    have h := (integrable_ancestralResistantCount hb₀ hd₀ hγ ν).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)] at h
    simpa only [ENNReal.ofReal_natCast] using h
  have hm_cnt : Measurable fun η : SensTreeConfig ↦ (ancestralResistantCount η : ℝ≥0∞) :=
    (measurable_from_nat (α := ℝ≥0∞)).comp measurable_ancestralResistantCount
  exact (lintegral_mono_ae hle_ae).trans_lt (by
    rw [lintegral_mul_const (ENNReal.ofReal C) hm_cnt]
    exact ENNReal.mul_lt_top hint_count ENNReal.ofReal_lt_top)

/-- Integrability of `popSFSResistant · i t` under `rescuePopMeasure`. -/
theorem integrable_popSFSResistant {b₀ d₀ b₁ d₁ ω γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hγ : γ_N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) (N i : ℕ) (t : ℝ) :
    Integrable (fun ωs : Fin N → RescueConfig ↦ (popSFSResistant ωs i t : ℝ))
      (rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N) := by
  rw [show (fun ωs : Fin N → RescueConfig ↦ (popSFSResistant ωs i t : ℝ)) =
      fun ωs ↦ ∑ j : Fin N, (sfsResistantCell (ωs j) i t : ℝ) from
    funext fun ωs ↦ by simp [popSFSResistant_apply]]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    ((mp_eval_rescuePop b₀ d₀ b₁ d₁ γ_N ν N j).integrable_comp (measurable_from_nat.comp
      (measurable_sfsResistantCell i t)).aestronglyMeasurable).mpr
      (integrable_sfsResistantCell hb₀ hd₀ hd₁ hb₁ hγ ν hν_int hν_mean i t)

private noncomputable def resSingleSum (b₁ d₁ ω : ℝ) (i : ℕ) (T : ℝ) (η : SensTreeConfig) : ℝ := by
  classical
  exact if h : (ancestralResistantSet η).Finite then
    ∑ u ∈ h.toFinset, resSingleExp b₁ d₁ ω i (T - sensBirthTime η u) else 0

private lemma resSingleSum_nonneg {b₁ d₁ ω : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω)
    (i : ℕ) (T : ℝ) (η : SensTreeConfig) : 0 ≤ resSingleSum b₁ d₁ ω i T η := by
  classical
  dsimp only [resSingleSum]
  split_ifs <;> [exact Finset.sum_nonneg fun u _ ↦ resSingleExp_nonneg hd₁ hb₁ hω i _; exact le_rfl]

private lemma resSingleSum_le_mul_count {b₁ d₁ ω : ℝ} (i : ℕ) (T C : ℝ) (hC : 0 ≤ C)
    (hpt : ∀ η u, resSingleExp b₁ d₁ ω i (T - sensBirthTime η u) ≤ C) (η : SensTreeConfig) :
    resSingleSum b₁ d₁ ω i T η ≤ (ancestralResistantCount η : ℝ) * C := by
  classical
  dsimp only [resSingleSum]; split_ifs with hfin
  · exact (Finset.sum_le_sum fun u _ ↦ hpt η u).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin,
        ← ancestralResistantCount_apply])
  · exact mul_nonneg (Nat.cast_nonneg _) hC

private lemma measurable_resSingleSum {b₁ d₁ : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (ω : ℝ)
    (i : ℕ) (T : ℝ) : Measurable (resSingleSum b₁ d₁ ω i T) := by
  classical
  have hv : ∀ u : List ℕ, Measurable fun η : SensTreeConfig ↦
      ENNReal.ofReal (resSingleExp b₁ d₁ 1 i (T - sensBirthTime η u)) := fun u ↦
    ENNReal.measurable_ofReal.comp ((measurable_resSingleExp hd₁ hb₁ 1 i).comp
      (measurable_const.sub (measurable_sensBirthTime u)))
  have h1 : resSingleSum b₁ d₁ ω i T = fun η ↦ ω * (if h : (ancestralResistantSet η).Finite then
      ∑ u ∈ h.toFinset, ENNReal.ofReal (resSingleExp b₁ d₁ 1 i (T - sensBirthTime η u))
      else 0).toReal := funext fun η ↦ by
    dsimp only [resSingleSum]; split_ifs with hfin
    · rw [← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ resSingleExp_nonneg hd₁ hb₁ zero_le_one i _,
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun u _ ↦
          resSingleExp_nonneg hd₁ hb₁ zero_le_one i _), Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by simp only [resSingleExp_apply]; split_ifs <;> ring
    · simp
  rw [h1]; exact measurable_const.mul (ENNReal.measurable_toReal.comp
    (measurable_finsetSum_enn_of_set measurableSet_mem_ancestralResistantSet hv))

private lemma integrable_resSingleSum {b₀ d₀ b₁ d₁ ω γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω) (hγ : γ_N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (i : ℕ) (T : ℝ) :
    Integrable (resSingleSum b₁ d₁ ω i T) (sensTreeMeasure b₀ d₀ γ_N ν) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
  let C := ω * (b₁ / lambda1 b₁ d₁) * Real.exp (lambda1 b₁ d₁ * T)
  refine ((integrable_ancestralResistantCount hb₀ hd₀ hγ ν).const_mul C).mono'
    (measurable_resSingleSum hd₁ hb₁ ω i T).aestronglyMeasurable (Eventually.of_forall fun η ↦ ?_)
  rw [Real.norm_of_nonneg (resSingleSum_nonneg hd₁ hb₁ hω i T η), mul_comm C]
  exact resSingleSum_le_mul_count i T C (by dsimp only [C]; positivity)
    (fun η u ↦ resSingleExp_le hd₁ hb₁ hω i (sub_le_self T (sensBirthTime_nonneg η u))) η

/-- Single-founder expectation of `sfsResistantCell` reduced to `sensTreeMeasure`. -/
theorem integral_sfsResistantCell {b₀ d₀ b₁ d₁ ω γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hγ : γ_N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) {i : ℕ} (hi : 1 ≤ i) (t : ℝ) : by
    classical
    exact ∫ ωc : RescueConfig, (sfsResistantCell ωc i t : ℝ)
        ∂rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν =
      ∫ η : SensTreeConfig, (if h : (ancestralResistantSet η).Finite then
        ∑ u ∈ h.toFinset, resSingleExp b₁ d₁ ω i (t - sensBirthTime η u) else 0)
        ∂sensTreeMeasure b₀ d₀ γ_N ν := by
  classical
  let S := sensTreeMeasure b₀ d₀ γ_N ν; let Q := ctBinaryTreeMeasure b₁ d₁ ν
  have hω : 0 ≤ ω := by linarith [integral_nonneg (μ := ν) fun k : ℕ ↦ Nat.cast_nonneg (α := ℝ) k]
  have hF_nn := resSingleSum_nonneg hd₁ hb₁ hω i t
  change _ = ∫ η, resSingleSum b₁ d₁ ω i t η ∂S
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      (integral_nonneg hF_nn),
    ofReal_integral_eq_lintegral_ofReal (integrable_sfsResistantCell hb₀ hd₀ hd₁ hb₁ hγ ν hν_int
      hν_mean i t) (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
    ofReal_integral_eq_lintegral_ofReal (integrable_resSingleSum hb₀ hd₀ hd₁ hb₁ hω hγ ν
      (γ_N := γ_N) i t) (Eventually.of_forall hF_nn)]
  simp_rw [ENNReal.ofReal_natCast]; rw [rescueCellMeasure_def, lintegral_prod
    (fun ωc : RescueConfig ↦ (sfsResistantCell ωc i t : ℝ≥0∞))
    (measurable_from_nat.comp (measurable_sfsResistantCell i t)).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_finite_ancestralResistantSet hb₀ hd₀ hγ ν] with η hfin
  rw [lintegral_sfsResistantCell_of_finite Q hfin i t, Finset.sum_congr rfl fun u _ ↦ by
      have hint_u : Integrable (fun ω₂ ↦ (ctNeutralSFS (ctBinaryShift u ω₂) i
          (t - sensBirthTime η u) : ℝ)) Q := ((measurePreserving_ctBinaryShift b₁ d₁ ν u
        ).integrable_comp (measurable_from_nat.comp (measurable_ctNeutralSFS i _
        )).aestronglyMeasurable).mpr (integrable_ctNeutralSFS (lt_of_le_of_lt hd₁ hb₁) hd₁ ν
          hν_int i _)
      rw [show (fun ω₂ ↦ (ctNeutralSFS (ctBinaryShift u ω₂) i (t - sensBirthTime η u) : ℝ≥0∞)) =
          fun ω₂ ↦ ENNReal.ofReal (ctNeutralSFS (ctBinaryShift u ω₂) i (t - sensBirthTime η u) : ℝ)
          from funext fun _ ↦ (ENNReal.ofReal_natCast _).symm,
        ← ofReal_integral_eq_lintegral_ofReal hint_u (Eventually.of_forall fun _ ↦
          Nat.cast_nonneg _),
        integral_ctNeutralSFS_shift_eq_resSingleExp hd₁ hb₁ ν hν_int hν_mean hi u _],
    ← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ resSingleExp_nonneg hd₁ hb₁ hω i _]
  simp only [resSingleSum, hfin, ↓reduceDIte]

/-- Exact stochastic decomposition of the resistant population SFS expectation into single-origin
and multi-ancestral terms for `1 ≤ i`, `0 ≤ t`, `1 ≤ N`, and `γ_N ∈ [0, 1)`. -/
theorem integral_popSFSResistant_eq_add {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2)
    {t : ℝ} (ht : 0 ≤ t) {i N : ℕ} (hi : 1 ≤ i) (hN : 1 ≤ N)
    (hγN : gammaSeq γ α N ∈ Set.Ico (0 : ℝ) 1) :
    ∫ ωs : Fin N → RescueConfig, (popSFSResistant ωs i (timeScale t N) : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N =
      resistantSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i +
        resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i := by
  classical
  let γ_N := gammaSeq γ α N; let S := sensTreeMeasure b₀ d₀ γ_N ν; let tN := timeScale t N
  have htN : 0 ≤ tN := timeScale_nonneg ht hN
  have hω : 0 ≤ ω := by linarith [integral_nonneg (μ := ν) fun k : ℕ ↦ Nat.cast_nonneg (α := ℝ) k]
  let F := resSingleSum b₁ d₁ ω i tN; have hF_nn := resSingleSum_nonneg hd₁ hb₁ hω i tN
  have hF_int := integrable_resSingleSum hb₀ hd₀ hd₁ hb₁ hω hγN ν (γ_N := γ_N) i tN
  have hpop_eq : ∫ ωs : Fin N → RescueConfig, (popSFSResistant ωs i tN : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N = (N : ℝ) * ∫ η, F η ∂S := by
    have hcell_int := integrable_sfsResistantCell hb₀ hd₀ hd₁ hb₁ hγN ν hν_int hν_mean i tN
    rw [show (fun ωs : Fin N → RescueConfig ↦ (popSFSResistant ωs i tN : ℝ)) = fun ωs ↦
        ∑ j : Fin N, (sfsResistantCell (ωs j) i tN : ℝ) from
        funext fun ωs ↦ by simp [popSFSResistant_apply],
      integral_finsetSum (f := fun j (ωs : Fin N → RescueConfig) ↦
          (sfsResistantCell (ωs j) i tN : ℝ)) Finset.univ fun j _ ↦
        ((mp_eval_rescuePop b₀ d₀ b₁ d₁ γ_N ν N j).integrable_comp (measurable_from_nat.comp
          (measurable_sfsResistantCell i tN)).aestronglyMeasurable).mpr hcell_int,
      Finset.sum_congr rfl fun j _ ↦ show (∫ ωs : Fin N → RescueConfig,
          (sfsResistantCell (ωs j) i tN : ℝ) ∂rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N) =
          ∫ η, F η ∂S by
        rw [mp_integral_comp' (mp_eval_rescuePop b₀ d₀ b₁ d₁ γ_N ν N j)
            (g := fun ωc ↦ (sfsResistantCell ωc i tN : ℝ))
            (measurable_from_nat.comp (measurable_sfsResistantCell i tN)).aestronglyMeasurable,
          integral_sfsResistantCell hb₀ hd₀ hd₁ hb₁ hγN ν hν_int hν_mean hi tN]; rfl,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  let A₀ := ancestralEvent 0; let A₁ := ancestralEvent 1
  let A₂ := {η : SensTreeConfig | 2 ≤ ancestralResistantCount η}
  have hA₁ : MeasurableSet A₁ := measurableSet_ancestralEvent 1
  have hA₂ : MeasurableSet A₂ := measurable_ancestralResistantCount measurableSet_Ici
  have hzero_A₀ : ∫ η in A₀, F η ∂S = 0 := setIntegral_eq_zero_of_forall_eq_zero fun η hη ↦ by
    dsimp only [F, resSingleSum]; split_ifs with hfin
    · have hem : hfin.toFinset = ∅ := Finset.card_eq_zero.mp (by
        rw [← Set.ncard_eq_toFinset_card _ hfin, ← ancestralResistantCount_apply]
        exact mem_ancestralEvent_iff.mp hη)
      rw [hem]; simp
    · rfl
  have hsplit : ∫ η, F η ∂S = (∫ η in A₁, F η ∂S) + ∫ η in A₂, F η ∂S := by
    have hunion : A₀ ∪ A₁ ∪ A₂ = Set.univ := by
      ext η; simp only [Set.mem_union, Set.mem_univ, iff_true, A₀, A₁, A₂, mem_ancestralEvent_iff,
        Set.mem_ofPred_eq]; omega
    rw [← setIntegral_univ, ← hunion, setIntegral_union (Set.disjoint_left.mpr fun η h01 h2 ↦ by
          rcases h01 with h0 | h1 <;> have := mem_ancestralEvent_iff.mp ‹_› <;>
            exact absurd h2 (by dsimp [A₂]; omega)) hA₂ hF_int.integrableOn hF_int.integrableOn,
      setIntegral_union (Set.disjoint_left.mpr fun η h0 h1 ↦ by
          have := mem_ancestralEvent_iff.mp h0; have := mem_ancestralEvent_iff.mp h1; omega)
        hA₁ hF_int.integrableOn hF_int.integrableOn, hzero_A₀, zero_add]
  have hsingle : (N : ℝ) * ∫ η in A₁, F η ∂S = resistantSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i := by
    rcases eq_or_lt_of_le hγN.1 with hγ0 | hγ_pos
    · have hγ_zero : γ = 0 := (div_eq_zero_iff.mp (by rw [← gammaSeq_apply, ← hγ0] :
          γ / (N : ℝ) ^ α = 0)).resolve_right (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) α).ne'
      have hS_zero : S A₁ = 0 := ((ENNReal.toReal_eq_zero_iff _).mp (by
        change S.real A₁ = 0
        rw [show S.real A₁ = (sensTreeMeasure b₀ d₀ γ_N ν).real (ancestralEvent 1) from rfl,
          sensTreeMeasure_real_ancestralEvent_one hb₀ hd₀ hγN ν, ← hγ0]; simp)).resolve_right
        (measure_ne_top _ _)
      rw [Measure.restrict_eq_zero.mpr hS_zero, integral_zero_measure, mul_zero,
        resistantSingleTerm_apply, hγ_zero]; simp
    · have hγ_oo : γ_N ∈ Set.Ioo 0 1 := ⟨hγ_pos, hγN.2⟩
      let r := delta0 b₀ d₀ * genParam b₀ d₀ γ_N
      have hr : 0 < r := mul_pos (delta0_pos hb₀ hd₀) (genParam_bounds hb₀ hd₀ hγ_oo).1
      have := isProbabilityMeasure_expMeasure hr
      let g : ℝ → ℝ := fun s ↦ resSingleExp b₁ d₁ ω i (tN - s)
      have hg_nn : ∀ s, 0 ≤ g s := fun s ↦ resSingleExp_nonneg hd₁ hb₁ hω i _
      have hg_meas : Measurable g :=
        (measurable_resSingleExp hd₁ hb₁ ω i).comp (measurable_const.sub measurable_id)
      have hg_int : Integrable g (expMeasure r) :=
        (integrable_const (ω * (b₁ / lambda1 b₁ d₁) * Real.exp (lambda1 b₁ d₁ * tN))).mono'
          hg_meas.aestronglyMeasurable (by
            filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with s hs
            rw [Real.norm_of_nonneg (hg_nn s)]; exact resSingleExp_le hd₁ hb₁ hω i (by linarith))
      have hint_A₁ : (∫ η in A₁, F η ∂S) = S.real A₁ * ∫ s, g s ∂expMeasure r := by
        rw [← ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg hA₁ fun η _ ↦ hF_nn η)
            (mul_nonneg measureReal_nonneg (integral_nonneg hg_nn)),
          ofReal_integral_eq_lintegral_ofReal hF_int.integrableOn
            (Eventually.of_forall fun η ↦ hF_nn η), ENNReal.ofReal_mul measureReal_nonneg,
          ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn)]
        have hae_tsum : ∀ᵐ η ∂(S.restrict A₁), ENNReal.ofReal (F η) = ∑' u : List ℕ,
            (ancestralResistantSet η).indicator
              (fun u ↦ ENNReal.ofReal (resSingleExp b₁ d₁ ω i (tN - sensBirthTime η u))) u := by
          filter_upwards [ae_restrict_of_ae (ae_finite_ancestralResistantSet hb₀ hd₀ hγN ν)]
            with η hfin
          simp only [F, resSingleSum, hfin, ↓reduceDIte]
          rw [ENNReal.ofReal_sum_of_nonneg fun u _ ↦ resSingleExp_nonneg hd₁ hb₁ hω i _,
            tsum_eq_sum (s := hfin.toFinset) fun u hu ↦
              Set.indicator_of_notMem (by simpa [hfin.mem_toFinset] using hu) _]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [Set.indicator_of_mem (hfin.mem_toFinset.mp hu)]
        rw [lintegral_congr_ae hae_tsum, setLIntegral_ancestralResistant_single_tsum hb₀ hd₀ hγN ν
            (f := fun _ s ↦ ENNReal.ofReal (g s)) fun _ ↦ ENNReal.measurable_ofReal.comp hg_meas,
          show (fun p : SensTreeConfig × List ℕ ↦ ENNReal.ofReal (g (ancestralTime p))) =
            fun p ↦ (ENNReal.ofReal ∘ g) (ancestralTime p) from rfl,
          setLIntegral_ancestralEvent_one_time hb₀ hd₀ hγN ν
            (ENNReal.measurable_ofReal.comp hg_meas)]; rfl
      have hexp_eq : ∫ s, g s ∂expMeasure r = ∫ s in (0 : ℝ)..tN,
          ω * Real.exp (lambda1 b₁ d₁ * (tN - s)) *
            sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * (tN - s))) *
            (r * Real.exp (-(r * s))) := by
        rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
        have hint_Ioi := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr g
          ).mp hg_int
        have hIoi_split : Set.Ioi (0 : ℝ) = Set.Ioc 0 tN ∪ Set.Ioi tN := by
          ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
          exact ⟨fun hs0 ↦ (le_or_gt s tN).elim (fun h ↦ Or.inl ⟨hs0, h⟩) Or.inr,
            by rintro (⟨h, _⟩ | h) <;> linarith⟩
        rw [hIoi_split, setIntegral_union (Set.disjoint_left.mpr fun s (hs1 : s ∈ Set.Ioc 0 tN)
              (hs2 : s ∈ Set.Ioi tN) ↦ not_le_of_gt hs2 hs1.2) measurableSet_Ioi
            (hint_Ioi.mono_set (hIoi_split ▸ Set.subset_union_left))
            (hint_Ioi.mono_set (hIoi_split ▸ Set.subset_union_right)),
          setIntegral_eq_zero_of_forall_eq_zero (t := Set.Ioi tN) fun s hs ↦ by
            dsimp only [g]; rw [resSingleExp_of_neg i (sub_lt_zero.mpr hs), smul_zero],
          add_zero, ← intervalIntegral.integral_of_le htN]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [Set.uIcc_of_le htN] at hs
        have hnn : 0 ≤ tN - s := sub_nonneg.mpr hs.2
        simp only [smul_eq_mul, g, resSingleExp_apply, hnn, ↓reduceIte]; ring
      rw [hint_A₁, hexp_eq, show S.real A₁ = (sensTreeMeasure b₀ d₀ γ_N ν).real
          (ancestralEvent 1) from rfl, sensTreeMeasure_real_ancestralEvent_one hb₀ hd₀ hγN ν,
        resistantSingleTerm_eq_exp_integral hb₀ hd₀ hN hγ_oo i]
      dsimp only [γ_N, r, tN]; ring
  rw [hpop_eq, hsplit, mul_add, hsingle, resistantMultiRemainder_apply]; rfl

/-! ### Multi-ancestral remainder bounds and fixed-frequency asymptotic -/

private lemma mul_exp_timeScale (r t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * Real.exp (r * timeScale t N) = (N : ℝ) ^ (1 + r * t) := by
  rw [exp_mul_timeScale r t hN, Real.rpow_add (Nat.cast_pos.mpr hN), Real.rpow_one]

private lemma tsum_two_le_nonneg (S : Measure SensTreeConfig) :
    0 ≤ ∑' k : ℕ, if 2 ≤ k then (k : ℝ) * S.real (ancestralEvent k) else 0 :=
  tsum_nonneg fun k ↦ by
    split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg; exact le_rfl]

private lemma setIntegral_ancestralResistantCount_two_le {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∫ η in {η | 2 ≤ ancestralResistantCount η}, (ancestralResistantCount η : ℝ)
        ∂sensTreeMeasure b₀ d₀ γ_N ν = ∑' k : ℕ, if 2 ≤ k then
      (k : ℝ) * (sensTreeMeasure b₀ d₀ γ_N ν).real (ancestralEvent k) else 0 := by
  let B : ℕ → Set SensTreeConfig := fun k ↦ if 2 ≤ k then ancestralEvent k else ∅
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ by
    dsimp [B]; split_ifs <;> [exact measurableSet_ancestralEvent k; exact MeasurableSet.empty]
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun k₁ k₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro η h1 h2; dsimp [B] at h1 h2; split_ifs at h1 h2
    · exact hne ((mem_ancestralEvent_iff.mp h1).symm.trans (mem_ancestralEvent_iff.mp h2))
    all_goals contradiction
  have hB_union : (⋃ k : ℕ, B k) = {η | 2 ≤ ancestralResistantCount η} := by
    ext η; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; constructor
    · rintro ⟨k, hk⟩; dsimp [B] at hk; split_ifs at hk with hk2
      · rw [mem_ancestralEvent_iff.mp hk]; exact hk2
      · exact hk.elim
    · intro h2; refine ⟨ancestralResistantCount η, ?_⟩
      dsimp [B]; rw [ite_eq_left_iff.mpr fun h ↦ (h h2).elim]; exact mem_ancestralEvent_iff.mpr rfl
  rw [← hB_union, MeasureTheory.integral_iUnion hB_meas hB_disj
    (integrable_ancestralResistantCount hb₀ hd₀ hγ ν).integrableOn]
  refine tsum_congr fun k ↦ ?_; dsimp [B]; split_ifs
  · have heq : Set.EqOn (fun η ↦ (ancestralResistantCount η : ℝ)) (fun _ ↦ (k : ℝ))
        (ancestralEvent k) := fun η hη ↦ by dsimp only; rw [mem_ancestralEvent_iff.mp hη]
    rw [setIntegral_congr_fun (measurableSet_ancestralEvent k) heq, setIntegral_const,
      smul_eq_mul, mul_comm]
  · simp

private lemma resistantMultiRemainder_le_of_sfs_bound {b₀ d₀ b₁ d₁ ω γ α t : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω) {N i : ℕ} (hN : 1 ≤ N)
    (hγN : gammaSeq γ α N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {c : ℝ} (hc : 0 ≤ c) (hsfs : ∀ x : ℝ, 1 ≤ x → sfsPartialIntegral b₁ d₁ i x ≤ c) :
    resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i ≤
      ω * c * (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t) * (∑' k : ℕ, if 2 ≤ k then
        (k : ℝ) * (sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν).real (ancestralEvent k) else 0) := by
  classical
  have hlam1 := lambda1_pos hb₁
  let A₂ := {η : SensTreeConfig | 2 ≤ ancestralResistantCount η}
  let C := ω * c * Real.exp (lambda1 b₁ d₁ * timeScale t N)
  have hint_le := integral_mono_ae ((integrable_resSingleSum hb₀ hd₀ hd₁ hb₁ hω hγN ν
      (γ_N := gammaSeq γ α N) i (timeScale t N)).integrableOn (s := A₂))
    (((integrable_ancestralResistantCount hb₀ hd₀ hγN ν).mul_const C).integrableOn (s := A₂))
    (Eventually.of_forall fun η ↦ resSingleSum_le_mul_count i (timeScale t N) C (by positivity)
      (fun η u ↦ by
        rw [resSingleExp_apply]; split_ifs with hu
        · have hexp1 : 1 ≤ Real.exp (lambda1 b₁ d₁ * (timeScale t N - sensBirthTime η u)) :=
            Real.one_le_exp (mul_nonneg hlam1.le hu)
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (sub_le_self _ (sensBirthTime_nonneg η u)) hlam1.le)) hω)
            (hsfs _ hexp1) (sfsPartialIntegral_bounds hd₁ hb₁ i hexp1).1
            (mul_nonneg hω (Real.exp_pos _).le)).trans_eq (by dsimp only [C]; ring)
        · positivity) η)
  rw [integral_mul_const, setIntegral_ancestralResistantCount_two_le hb₀ hd₀ hγN ν] at hint_le
  rw [resistantMultiRemainder_apply]
  exact (mul_le_mul_of_nonneg_left hint_le (Nat.cast_nonneg N)).trans_eq (by
    dsimp only [C]; rw [← mul_exp_timeScale (lambda1 b₁ d₁) t hN]; ring)

private lemma isBigO_mul_rpow_tsum_two_le {b₀ d₀ γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hα : 0 < α) (hγ : 0 < γ) (ν : Measure ℕ) [IsProbabilityMeasure ν] (c e : ℝ) :
    (fun N : ℕ ↦ c * (N : ℝ) ^ e * ∑' k : ℕ, if 2 ≤ k then
        (k : ℝ) * (sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν).real (ancestralEvent k) else 0)
      =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (e - 2 * α) := by
  let c₀ : ℝ := 2 * b₀ * delta0 b₀ d₀ ^ 2 / lambda0 b₀ d₀ ^ 3
  have hbo : (fun N : ℕ ↦ ∑' k : ℕ, if 2 ≤ k then (k : ℝ) *
        (sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν).real (ancestralEvent k) else 0)
      =O[atTop] fun N ↦ gammaSeq γ α N ^ 2 :=
    ((tsum_two_le_mul_sensTreeMeasure_real_ancestralEvent_isLittleO hb₀ hd₀ hα hγ ν).isBigO.add
      ((isBigO_refl _ _).const_mul_left c₀)).congr'
      (Eventually.of_forall fun N ↦ by dsimp only [c₀]; ring) EventuallyEq.rfl
  have hgamma : (fun N : ℕ ↦ gammaSeq γ α N ^ 2) =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-2 * α) :=
    Asymptotics.IsBigO.of_bound (γ ^ 2) (eventually_ge_atTop 1 |>.mono fun N hN ↦ by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [gammaSeq_apply, div_pow, ← Real.rpow_natCast ((N : ℝ) ^ α) 2, ← Real.rpow_mul hNpos.le,
        div_eq_mul_inv, ← Real.rpow_neg hNpos.le, show -(α * (2 : ℕ)) = -2 * α by ring,
        Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (Real.rpow_pos_of_pos hNpos _).le, mul_comm (γ ^ 2)])
  refine (((isBigO_refl (fun N : ℕ ↦ (N : ℝ) ^ e) atTop).const_mul_left c).mul
    (hbo.trans hgamma)).congr' EventuallyEq.rfl (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
  dsimp only; rw [← Real.rpow_add (Nat.cast_pos.mpr hN), show e + -2 * α = e - 2 * α by ring]

private lemma isBigO_of_le_mul_rpow_tsum_two_le {b₀ d₀ γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hα : 0 < α) (hγ : 0 < γ) (ν : Measure ℕ) [IsProbabilityMeasure ν] {f : ℕ → ℝ} (c e : ℝ)
    (hnn : ∀ N, 0 ≤ f N) (hle : ∀ N, 1 ≤ N → gammaSeq γ α N ∈ Set.Ico (0 : ℝ) 1 →
      f N ≤ c * (N : ℝ) ^ e * ∑' k : ℕ, if 2 ≤ k then
        (k : ℝ) * (sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν).real (ancestralEvent k) else 0) :
    f =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (e - 2 * α) := by
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans (isBigO_mul_rpow_tsum_two_le hb₀ hd₀ hα hγ ν c e)
  filter_upwards [eventually_ge_atTop 1, eventually_gammaSeq_mem_Ioo hα hγ] with N hN hγN
  have hNle := hle N hN ⟨hγN.1.le, hγN.2⟩
  rw [one_mul, Real.norm_of_nonneg (hnn N), Real.norm_of_nonneg ((hnn N).trans hNle)]; exact hNle

private lemma limsup_div_rpow_lt_top {f : ℕ → ℝ} {e : ℝ}
    (hnn : ∀ᶠ N in atTop, 0 ≤ f N) (hbo : f =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ e) :
    Filter.limsup (fun N : ℕ ↦ ((f N / (N : ℝ) ^ e : ℝ) : EReal)) atTop < ⊤ := by
  rcases hbo.bound with ⟨C, hC⟩
  refine (Filter.limsup_le_of_le (h := show ∀ᶠ N : ℕ in atTop,
      ((f N / (N : ℝ) ^ e : ℝ) : EReal) ≤ (C : EReal) by
    filter_upwards [hC, hnn, eventually_ge_atTop 1] with N hCN hN0 hN
    have hDpos : 0 < (N : ℝ) ^ e := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) e
    rw [Real.norm_of_nonneg hDpos.le, Real.norm_of_nonneg hN0] at hCN
    rw [EReal.coe_le_coe_iff]; exact (div_le_iff₀ hDpos).mpr hCN)).trans_lt (EReal.coe_lt_top C)

private lemma rpow_sub_two_mul_isLittleO (c : ℝ) {α : ℝ} (hα : 0 < α) :
    (fun N : ℕ ↦ (N : ℝ) ^ (c - 2 * α)) =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ (c - α) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine (tendsto_rpow_neg_atTop hα).congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
    dsimp only; rw [← Real.rpow_sub (Nat.cast_pos.mpr hN)]; congr 1; ring
  · filter_upwards [eventually_ge_atTop 1] with N hN h0
    exact absurd h0 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _).ne'

private lemma isEquivalent_of_tendsto_div_add_isLittleO {E P R D : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hP : Tendsto (fun N ↦ P N / D N) atTop (𝓝 L)) (hR : R =o[atTop] D)
    (hE : ∀ᶠ N in atTop, E N = P N + R N) : E ~[atTop] fun N ↦ L * D N :=
  Asymptotics.isEquivalent_of_tendsto_one ((show Tendsto (fun N ↦ ((P N + R N) / D N) / L)
      atTop (𝓝 1) by
    simpa only [add_div, add_zero, div_self hL.ne'] using
      (hP.add hR.tendsto_div_nhds_zero).div_const L).congr'
    (hE.mono fun N hEN ↦ by rw [Pi.div_apply, hEN]; ring))

/-- Uniform multi-ancestral bound on `R(N, i)` valid for all `i : ℕ`. -/
theorem resistantMultiRemainder_fixed_le {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω) {t : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hγN : gammaSeq γ α N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] (i : ℕ) :
    resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i ≤
      ω * (b₁ / lambda1 b₁ d₁) * (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t) * (∑' k : ℕ, if 2 ≤ k then
        (k : ℝ) * (sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν).real (ancestralEvent k) else 0) :=
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
  resistantMultiRemainder_le_of_sfs_bound hb₀ hd₀ hd₁ hb₁ hω hN hγN ν (by positivity)
    fun _ hx ↦ (sfsPartialIntegral_bounds hd₁ hb₁ i hx).2.trans (sfsShapeIntegral_le hd₁ hb₁ i)

private lemma sup_Ici_one_resistantMultiRemainder_bounds {b₀ d₀ b₁ d₁ ω γ α : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω)
    {t : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hγN : gammaSeq γ α N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    let M := ω * (b₁ / lambda1 b₁ d₁) * (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t) *
      (∑' k : ℕ, if 2 ≤ k then
        (k : ℝ) * (sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν).real (ancestralEvent k) else 0)
    (∀ i : ℕ, 1 ≤ i → resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i ≤
        ⨆ j ∈ Set.Ici (1 : ℕ), resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N j) ∧
      0 ≤ (⨆ j ∈ Set.Ici (1 : ℕ), resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N j) ∧
      (⨆ j ∈ Set.Ici (1 : ℕ), resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N j) ≤ M := by
  intro M; have hM := resistantMultiRemainder_fixed_le hb₀ hd₀ hd₁ hb₁ hω (t := t) hN hγN ν
  have hM_nn : 0 ≤ M := (resistantMultiRemainder_nonneg hd₁ hb₁ hω γ α t ν N 1).trans (hM 1)
  have hle_i : ∀ i : ℕ,
      (⨆ (_ : i ∈ Set.Ici (1 : ℕ)), resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i) ≤ M :=
    fun i ↦ by by_cases hi : i ∈ Set.Ici (1 : ℕ) <;> [rw [ciSup_pos hi]; simp [hi, hM_nn]] <;>
      [exact hM i]
  have hmem : ∀ {i : ℕ}, 1 ≤ i → resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i ≤
      ⨆ j ∈ Set.Ici (1 : ℕ), resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N j := fun {i} hi ↦ by
    have h1 := le_ciSup ⟨M, Set.forall_mem_range.mpr hle_i⟩ i
    rwa [ciSup_pos (show i ∈ Set.Ici (1 : ℕ) from hi)] at h1
  exact ⟨fun i hi ↦ hmem hi,
    (resistantMultiRemainder_nonneg hd₁ hb₁ hω γ α t ν N 1).trans (hmem le_rfl), ciSup_le hle_i⟩

/-- Uniform `O(N^{1 + λ₁ t - 2α})` bound on `sup_{i ≥ 1} R(N, i)`. -/
theorem isBigO_sup_resistantMultiRemainder_fixed {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω) (hγ : 0 < γ) (hα : 0 < α)
    {t : ℝ} (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (fun N : ℕ ↦ ⨆ i ∈ Set.Ici (1 : ℕ),
        resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - 2 * α) := by
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans (isBigO_mul_rpow_tsum_two_le hb₀ hd₀ hα hγ ν
    (ω * (b₁ / lambda1 b₁ d₁)) (1 + lambda1 b₁ d₁ * t))
  filter_upwards [eventually_ge_atTop 1, eventually_gammaSeq_mem_Ioo hα hγ] with N hN hγN
  have h := (sup_Ici_one_resistantMultiRemainder_bounds hb₀ hd₀ hd₁ hb₁ hω (t := t) hN
    ⟨hγN.1.le, hγN.2⟩ ν).2
  rw [one_mul, Real.norm_of_nonneg h.1, Real.norm_of_nonneg (h.1.trans h.2)]; exact h.2

/-- Finite limsup bound on `sup_{i ≥ 1} R(N, i) / N^{1 + λ₁ t - 2α}`. -/
theorem limsup_sup_resistantMultiRemainder_fixed_lt_top {b₀ d₀ b₁ d₁ ω γ α : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω)
    (hγ : 0 < γ) (hα : 0 < α) {t : ℝ} (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Filter.limsup (fun N : ℕ ↦ ((⨆ i ∈ Set.Ici (1 : ℕ),
      resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i /
        (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - 2 * α) : ℝ) : EReal)) atTop < ⊤ := by
  refine (Filter.limsup_le_limsup (f := atTop) ?_).trans_lt (limsup_div_rpow_lt_top
    (eventually_ge_atTop 1 |>.and (eventually_gammaSeq_mem_Ioo hα hγ) |>.mono fun N ⟨hN, hγN⟩ ↦
      (sup_Ici_one_resistantMultiRemainder_bounds hb₀ hd₀ hd₁ hb₁ hω (t := t) hN ⟨hγN.1.le, hγN.2⟩
        ν).2.1) (isBigO_sup_resistantMultiRemainder_fixed hb₀ hd₀ hd₁ hb₁ hω hγ hα ν))
  filter_upwards [eventually_ge_atTop 1, eventually_gammaSeq_mem_Ioo hα hγ] with N hN hγN
  have hDpos : 0 < (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - 2 * α) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  rcases sup_Ici_one_resistantMultiRemainder_bounds hb₀ hd₀ hd₁ hb₁ hω (t := t) hN ⟨hγN.1.le, hγN.2⟩
    ν with ⟨hmem, hsup_nn, _⟩
  rw [EReal.coe_le_coe_iff]; refine ciSup_le fun i ↦ ?_; by_cases hi : i ∈ Set.Ici (1 : ℕ)
  · rw [ciSup_pos hi]; exact div_le_div_of_nonneg_right (hmem i hi) hDpos.le
  · simpa [hi] using div_nonneg hsup_nn (by simpa [lambda1_apply] using hDpos.le)

/-- Fixed-frequency multi-ancestral remainder is `o(N^{1 + λ₁ t - α})` for `α > 0`. -/
theorem isLittleO_resistantMultiRemainder_fixed {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω) (hγ : 0 < γ) (hα : 0 < α)
    {t : ℝ} (ν : Measure ℕ) [IsProbabilityMeasure ν] {i : ℕ} (hi : 1 ≤ i) :
    (fun N : ℕ ↦ resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i) =o[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α) := by
  refine ((Asymptotics.IsBigO.of_bound 1 ?_).trans
    (isBigO_sup_resistantMultiRemainder_fixed hb₀ hd₀ hd₁ hb₁ hω hγ hα ν)).trans_isLittleO
    (rpow_sub_two_mul_isLittleO (1 + lambda1 b₁ d₁ * t) hα)
  filter_upwards [eventually_ge_atTop 1, eventually_gammaSeq_mem_Ioo hα hγ] with N hN hγN
  have hmem := (sup_Ici_one_resistantMultiRemainder_bounds hb₀ hd₀ hd₁ hb₁ hω (t := t) hN
    ⟨hγN.1.le, hγN.2⟩ ν).1 i hi
  have hnn := resistantMultiRemainder_nonneg (b₀ := b₀) (d₀ := d₀) hd₁ hb₁ hω γ α t ν N i
  rw [one_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans hmem)]; exact hmem

/-- Fixed-frequency asymptotic equivalence for the expected resistant-origin site frequency
spectrum at `1 ≤ i` and `0 < t`. -/
theorem lemma_Sbieq {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁)
    (hb₁ : d₁ < b₁) (hω : 0 < ω) (hγ : 0 < γ) (hα : 0 < α) {t : ℝ} (ht : 0 < t)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) {i : ℕ} (hi : 1 ≤ i) :
    (fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig, (popSFSResistant ωs i (timeScale t N) : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
      fun N : ℕ ↦ sfsShapeIntegral b₁ d₁ i *
        (2 * b₀ * γ * ω / (lambda1 b₁ d₁ + lambda0 b₀ d₀)) *
        (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α) := by
  have hlam0 := lambda0_pos hd₀; have hlam1 := lambda1_pos hb₁
  have hI := sfsShapeIntegral_pos hd₁ hb₁ hi
  let L := sfsShapeIntegral b₁ d₁ i * (2 * b₀ * γ * ω / (lambda1 b₁ d₁ + lambda0 b₀ d₀))
  have hP : Tendsto (fun N : ℕ ↦ resistantSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i /
      (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t - α)) atTop (𝓝 L) := by
    have h := tendsto_resistantSingleTerm_fixed (ω := ω) hb₀ hd₀ hd₁ hb₁ hγ hα ht hi
    rwa [show 2 * b₀ * ω * γ * sfsShapeIntegral b₁ d₁ i / (lambda0 b₀ d₀ + lambda1 b₁ d₁) = L by
      dsimp only [L]; ring] at h
  refine isEquivalent_of_tendsto_div_add_isLittleO (by positivity) hP
    (isLittleO_resistantMultiRemainder_fixed hb₀ hd₀ hd₁ hb₁ hω.le hγ hα ν hi) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_gammaSeq_mem_Ioo hα hγ] with N hN hγN
  exact integral_popSFSResistant_eq_add hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean ht.le hi hN
    ⟨hγN.1.le, hγN.2⟩

/-! ### Large-family pointwise and interval bounds, asymptotics, and literal-kernel sign disproof -/

/-- Uniform inverse-quadratic decay bound on `sfsPartialIntegral` for `1 ≤ i` and `1 ≤ x`. -/
theorem sfsPartialIntegral_le_div_mul_succ {b₁ d₁ : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    {i : ℕ} (hi : 1 ≤ i) {x : ℝ} (hx : 1 ≤ x) :
    sfsPartialIntegral b₁ d₁ i x ≤ (b₁ / lambda1 b₁ d₁) / ((i : ℝ) * ((i : ℝ) + 1)) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
  let r := (x - 1) / (x - d₁ / b₁)
  have hdb : d₁ / b₁ < 1 := (div_lt_one hb₁pos).mpr hb₁
  have hden : 0 < x - d₁ / b₁ := by linarith
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hx) hden.le
  have hr1 : r < 1 := (div_lt_one hden).mpr (by linarith)
  have hy0 : 0 ≤ (i : ℝ) * (1 - r) := mul_nonneg (Nat.cast_nonneg i) (sub_nonneg.mpr hr1.le)
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hrpow : r ^ i ≤ Real.exp (-((i : ℝ) * (1 - r))) := by
    calc r ^ i ≤ (Real.exp (-(1 - r))) ^ i :=
          pow_le_pow_left₀ hr0 (by linarith [Real.add_one_le_exp (-(1 - r))]) i
      _ = Real.exp (-((i : ℝ) * (1 - r))) := by rw [← Real.exp_nat_mul]; ring_nf
  have h1 : 1 + (i : ℝ) * (1 - r) ≤ Real.exp ((i : ℝ) * (1 - r)) := by
    linarith [Real.add_one_le_exp ((i : ℝ) * (1 - r))]
  have hnum : r ^ i * (1 + (i : ℝ) * (1 - r)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hrpow (by positivity)).trans
      ((mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]))
  have htele_eq : r ^ i / (i : ℝ) - r ^ (i + 1) / ((i : ℝ) + 1) =
      (r ^ i * (1 + (i : ℝ) * (1 - r))) / ((i : ℝ) * ((i : ℝ) + 1)) := by
    rw [pow_succ]; field_simp [hi_pos.ne', (by positivity : (i : ℝ) + 1 ≠ 0)]; ring
  exact (sfsPartialIntegral_le_telescoping hd₁ hb₁ hi hx).trans ((by rw [htele_eq] :
      _ * (r ^ i / (i : ℝ) - r ^ (i + 1) / ((i : ℝ) + 1)) = _).trans_le
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (by positivity))
      (div_nonneg hb₁pos.le hlam1.le)).trans_eq (by ring)))

private lemma resistantMultiRemainder_le_div_mul_succ {b₀ d₀ b₁ d₁ ω γ α : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω)
    (t : ℝ) {N : ℕ} (hN : 1 ≤ N) (hγN : gammaSeq γ α N ∈ Set.Ico (0 : ℝ) 1)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {i : ℕ} (hi : 1 ≤ i) :
    resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i ≤
      (ω * (b₁ / lambda1 b₁ d₁) * (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t) * (∑' k : ℕ, if 2 ≤ k then
        (k : ℝ) * (sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν).real (ancestralEvent k) else 0)) /
        ((i : ℝ) * ((i : ℝ) + 1)) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
  exact (resistantMultiRemainder_le_of_sfs_bound hb₀ hd₀ hd₁ hb₁ hω hN hγN ν (by positivity)
    fun _ hx ↦ sfsPartialIntegral_le_div_mul_succ hd₁ hb₁ hi hx).trans_eq (by ring)

/-- Uniform large-frequency bound on `R(N, i)` for `x N^{λ₁ t} ≤ i`. -/
theorem resistantMultiRemainder_largePoint_le {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω) {t x : ℝ} (hx : 0 < x)
    {N i : ℕ} (hN : 1 ≤ N) (hi : 1 ≤ i) (hxi : x * (N : ℝ) ^ (lambda1 b₁ d₁ * t) ≤ (i : ℝ))
    (hγN : gammaSeq γ α N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i ≤
      (ω * b₁ / (lambda1 b₁ d₁ * x ^ 2)) * (N : ℝ) ^ (1 - lambda1 b₁ d₁ * t) *
        (∑' k : ℕ, if 2 ≤ k then
          (k : ℝ) * (sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν).real (ancestralEvent k) else 0) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_nn := tsum_two_le_nonneg (sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν)
  have hsq_le : x ^ 2 * (N : ℝ) ^ (2 * (lambda1 b₁ d₁ * t)) ≤ (i : ℝ) * ((i : ℝ) + 1) :=
    (show x ^ 2 * (N : ℝ) ^ (2 * (lambda1 b₁ d₁ * t)) = (x * (N : ℝ) ^ (lambda1 b₁ d₁ * t)) ^ 2 by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hNpos.le]; ring_nf
    ).trans_le ((pow_le_pow_left₀ (by positivity) hxi 2).trans
      (by nlinarith [Nat.cast_nonneg (α := ℝ) i]))
  have hrpow : (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t) / (N : ℝ) ^ (2 * (lambda1 b₁ d₁ * t)) =
      (N : ℝ) ^ (1 - lambda1 b₁ d₁ * t) := by rw [← Real.rpow_sub hNpos]; congr 1; ring
  exact (resistantMultiRemainder_le_div_mul_succ hb₀ hd₀ hd₁ hb₁ hω t hN hγN ν hi).trans
    ((div_le_div_of_nonneg_left (by positivity)
      (mul_pos (sq_pos_of_pos hx) (Real.rpow_pos_of_pos hNpos _)) hsq_le).trans_eq (by
        rw [← hrpow]
        field_simp [hlam1.ne', hx.ne', (Real.rpow_pos_of_pos hNpos (2 * (lambda1 b₁ d₁ * t))).ne']))

private lemma isBigO_resistantMultiRemainder_largePoint {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω) (hγ : 0 < γ) (hα : 0 < α)
    (t : ℝ) {x : ℝ} (hx : 0 < x) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (fun N : ℕ ↦ resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N
        (Nat.ceil (x * (N : ℝ) ^ (lambda1 b₁ d₁ * t)) + 1)) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (1 - lambda1 b₁ d₁ * t - 2 * α) :=
  isBigO_of_le_mul_rpow_tsum_two_le hb₀ hd₀ hα hγ ν (ω * b₁ / (lambda1 b₁ d₁ * x ^ 2))
    (1 - lambda1 b₁ d₁ * t)
    (fun N ↦ resistantMultiRemainder_nonneg hd₁ hb₁ hω γ α t ν N _) fun N hN hγN ↦
      resistantMultiRemainder_largePoint_le hb₀ hd₀ hd₁ hb₁ hω hx hN (Nat.le_add_left 1 _)
        (by have := Nat.le_ceil (x * (N : ℝ) ^ (lambda1 b₁ d₁ * t)); push_cast; linarith) hγN ν

/-- Finite limsup bound on `R(N, i_N) / N^{1 - λ₁ t - 2α}` for `i_N = ⌈x N^{λ₁ t}⌉ + 1`. -/
theorem limsup_resistantMultiRemainder_largePoint_lt_top {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω) (hγ : 0 < γ) (hα : 0 < α)
    (t : ℝ) {x : ℝ} (hx : 0 < x) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Filter.limsup (fun N : ℕ ↦ ((resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N
      (Nat.ceil (x * (N : ℝ) ^ (lambda1 b₁ d₁ * t)) + 1) /
        (N : ℝ) ^ (1 - lambda1 b₁ d₁ * t - 2 * α) : ℝ) : EReal)) atTop < ⊤ :=
  limsup_div_rpow_lt_top (Eventually.of_forall fun N ↦
    resistantMultiRemainder_nonneg hd₁ hb₁ hω γ α t ν N _)
    (isBigO_resistantMultiRemainder_largePoint hb₀ hd₀ hd₁ hb₁ hω hγ hα t hx ν)

/-- Large-frequency pointwise asymptotic equivalence for the resistant-origin SFS at
`i_N = ⌈x N^{λ₁ t}⌉ + 1` with `0 < t` and `0 < x`. -/
theorem lemma_Sbxeq_point {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁)
    (hb₁ : d₁ < b₁) (hω : 0 < ω) (hγ : 0 < γ) (hα : 0 < α) {t x : ℝ} (ht : 0 < t) (hx : 0 < x)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) :
    (fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig, (popSFSResistant ωs
        (Nat.ceil (x * (N : ℝ) ^ (lambda1 b₁ d₁ * t)) + 1) (timeScale t N) : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
      fun N : ℕ ↦ b₀ * γ * ω * lambda1 b₁ d₁ * resistantLargeKernelDeriv b₀ d₀ b₁ d₁ x *
        (N : ℝ) ^ (1 - lambda1 b₁ d₁ * t - α) := by
  have hlam1 := lambda1_pos hb₁; have hK' := resistantLargeKernelDeriv_pos hd₀ hd₁ hb₁ hx
  refine isEquivalent_of_tendsto_div_add_isLittleO (by positivity)
    (tendsto_resistantSingleTerm_largePoint hb₀ hd₀ hd₁ hb₁ hω hγ hα ht hx)
    ((isBigO_resistantMultiRemainder_largePoint hb₀ hd₀ hd₁ hb₁ hω.le hγ hα t hx ν
      ).trans_isLittleO (rpow_sub_two_mul_isLittleO (1 - lambda1 b₁ d₁ * t) hα)) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_gammaSeq_mem_Ioo hα hγ] with N hN hγN
  exact integral_popSFSResistant_eq_add hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean ht.le
    (Nat.le_add_left 1 _) hN ⟨hγN.1.le, hγN.2⟩

private lemma summable_of_le_div_mul_succ {f : ℕ → ℝ} {C : ℝ} {m : ℕ} (hm : 1 ≤ m) (hC : 0 ≤ C)
    (hnn : ∀ i, 0 ≤ f i) (hle : ∀ i, m ≤ i → f i ≤ C / ((i : ℝ) * ((i : ℝ) + 1))) :
    Summable fun i : ℕ ↦ if m ≤ i then f i else 0 :=
  Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> [exact hnn i; exact le_rfl]) (fun i ↦ by
    split_ifs with him
    · have hi : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (hm.trans him)
      exact (hle i him).trans ((div_le_div_of_nonneg_left hC (sq_pos_of_pos hi)
        (by nlinarith)).trans_eq (by ring))
    · positivity) ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left C)

private lemma summable_resistantMultiRemainder_of_ge {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω) {t : ℝ} {N m : ℕ} (hm : 1 ≤ m)
    (hN : 1 ≤ N) (hγN : gammaSeq γ α N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] : Summable fun i : ℕ ↦
      if m ≤ i then resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i else 0 :=
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
  have := tsum_two_le_nonneg (sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν)
  summable_of_le_div_mul_succ hm (by positivity)
    (fun i ↦ resistantMultiRemainder_nonneg hd₁ hb₁ hω γ α t ν N i)
    fun i hi ↦ resistantMultiRemainder_le_div_mul_succ hb₀ hd₀ hd₁ hb₁ hω t hN hγN ν (hm.trans hi)

private lemma tsum_resSingleExp_tail_le {b₁ d₁ ω : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω)
    {m : ℕ} (hm : 1 ≤ m) {s T : ℝ} (hsT : s ≤ T) :
    (∑' i : ℕ, ENNReal.ofReal (if m ≤ i then resSingleExp b₁ d₁ ω i s else 0)) ≤
      ENNReal.ofReal (ω * Real.exp (lambda1 b₁ d₁ * T) * (b₁ / (lambda1 b₁ d₁ * (m : ℝ)))) := by
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
  rcases lt_or_ge s 0 with hs | hs
  · have hz : ∀ i, ENNReal.ofReal (if m ≤ i then resSingleExp b₁ d₁ ω i s else 0) = 0 := fun i ↦ by
      split_ifs <;> [rw [resSingleExp_of_neg i hs, ENNReal.ofReal_zero]; rw [ENNReal.ofReal_zero]]
    simp_rw [hz]; simp
  · have hexp1 : 1 ≤ Real.exp (lambda1 b₁ d₁ * s) := Real.one_le_exp (mul_nonneg hlam1.le hs)
    have hsumm : Summable fun i : ℕ ↦ if m ≤ i then resSingleExp b₁ d₁ ω i s else 0 :=
      ((summable_of_le_div_mul_succ hm (by positivity)
          (fun i ↦ (sfsPartialIntegral_bounds hd₁ hb₁ i hexp1).1)
          fun i hi ↦ sfsPartialIntegral_le_div_mul_succ hd₁ hb₁ (hm.trans hi) hexp1).mul_left
        (ω * Real.exp (lambda1 b₁ d₁ * s))).congr fun i ↦ by
        split_ifs <;> simp [resSingleExp_apply, hs, mul_assoc]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by
      split_ifs <;> [exact resSingleExp_nonneg hd₁ hb₁ hω i _; exact le_rfl]) hsumm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (∑' i : ℕ, if m ≤ i then resSingleExp b₁ d₁ ω i s else 0) =
        ω * Real.exp (lambda1 b₁ d₁ * s) * ∑' i : ℕ,
          if m ≤ i then sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * s)) else 0 by
      rw [← tsum_mul_left]; refine tsum_congr fun i ↦ ?_; split_ifs <;>
        simp [resSingleExp_apply, hs]]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hsT hlam1.le)) hω)
      (tsum_sfsPartialIntegral_tail_le hd₁ hb₁ hm hexp1) (tsum_nonneg fun i ↦ by
        split_ifs <;> [exact (sfsPartialIntegral_bounds hd₁ hb₁ i hexp1).1; exact le_rfl])
      (mul_nonneg hω (Real.exp_pos _).le)

private lemma tsum_resistantMultiRemainder_ge_le {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω) {t : ℝ}
    {N m : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hγN : gammaSeq γ α N ∈ Set.Ico (0 : ℝ) 1)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (∑' i : ℕ, if m ≤ i then resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i else 0) ≤
      ω * (b₁ / (lambda1 b₁ d₁ * (m : ℝ))) * (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t) * (∑' k : ℕ,
        if 2 ≤ k then (k : ℝ) * (sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν).real (ancestralEvent k)
        else 0) := by
  classical
  let S := sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν; let tN := timeScale t N
  let A₂ := {η : SensTreeConfig | 2 ≤ ancestralResistantCount η}
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁
  have hlam1 := lambda1_pos hb₁; have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let F : ℕ → SensTreeConfig → ℝ := fun i η ↦ if m ≤ i then resSingleSum b₁ d₁ ω i tN η else 0
  have hF_nn : ∀ i η, 0 ≤ F i η := fun i η ↦ by
    dsimp [F]; split_ifs <;> [exact resSingleSum_nonneg hd₁ hb₁ hω i tN η; exact le_rfl]
  let B := ω * Real.exp (lambda1 b₁ d₁ * tN) * (b₁ / (lambda1 b₁ d₁ * (m : ℝ)))
  have hB : 0 ≤ B := by positivity
  have hpoint : ∀ η, (∑' i : ℕ, ENNReal.ofReal (F i η)) ≤
      ENNReal.ofReal ((ancestralResistantCount η : ℝ) * B) := fun η ↦ by
    by_cases hfin : (ancestralResistantSet η).Finite
    · rw [show (∑' i : ℕ, ENNReal.ofReal (F i η)) = ∑ u ∈ hfin.toFinset, ∑' i : ℕ,
          ENNReal.ofReal (if m ≤ i then resSingleExp b₁ d₁ ω i (tN - sensBirthTime η u) else 0) by
        rw [← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
        refine tsum_congr fun i ↦ ?_; dsimp [F]; split_ifs
        · simp only [resSingleSum, hfin, ↓reduceDIte,
            ENNReal.ofReal_sum_of_nonneg fun u _ ↦ resSingleExp_nonneg hd₁ hb₁ hω i _]
        · simp]
      exact (Finset.sum_le_sum fun u _ ↦ tsum_resSingleExp_tail_le hd₁ hb₁ hω hm
          (sub_le_self tN (sensBirthTime_nonneg η u))).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin,
          ← ancestralResistantCount_apply, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)])
    · have hz : ∀ i, ENNReal.ofReal (F i η) = 0 := fun i ↦ by
        dsimp [F]; split_ifs <;> simp [resSingleSum, hfin]
      simp [hz]
  have hsumm_F : Summable fun i : ℕ ↦ ∫ η in A₂, F i η ∂S :=
    ((summable_resistantMultiRemainder_of_ge (t := t) hb₀ hd₀ hd₁ hb₁ hω hm hN hγN ν).mul_left
      (1 / (N : ℝ))).congr fun i ↦ by
        dsimp [F]; split_ifs
        · rw [resistantMultiRemainder_apply]
          change 1 / (N : ℝ) * ((N : ℝ) * ∫ η in A₂, resSingleSum b₁ d₁ ω i tN η ∂S) =
            ∫ η in A₂, resSingleSum b₁ d₁ ω i tN η ∂S
          field_simp [hNpos.ne']
        · simp
  have htsum_real : (∑' i : ℕ, ∫ η in A₂, F i η ∂S) ≤
      (∑' k : ℕ, if 2 ≤ k then (k : ℝ) * S.real (ancestralEvent k) else 0) * B := by
    have hFm : ∀ i, Measurable (F i) := fun i ↦ by
      dsimp [F]; split_ifs
      · exact measurable_resSingleSum hd₁ hb₁ ω i tN
      · exact measurable_const
    have hFi : ∀ i, IntegrableOn (F i) A₂ S := fun i ↦ by
      dsimp [F]; split_ifs
      · exact (integrable_resSingleSum hb₀ hd₀ hd₁ hb₁ hω hγN ν (γ_N := gammaSeq γ α N) i tN
          ).integrableOn
      · exact integrableOn_zero
    have h_eq : ENNReal.ofReal (∑' i : ℕ, ∫ η in A₂, F i η ∂S) =
        ∑' i : ℕ, ENNReal.ofReal (∫ η in A₂, F i η ∂S) :=
      ENNReal.ofReal_tsum_of_nonneg (fun i ↦ setIntegral_nonneg
        (measurable_ancestralResistantCount measurableSet_Ici) fun η _ ↦ hF_nn i η) hsumm_F
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (tsum_two_le_nonneg S) hB), h_eq,
      show (∑' i : ℕ, ENNReal.ofReal (∫ η in A₂, F i η ∂S)) =
          ∫⁻ η in A₂, (∑' i : ℕ, ENNReal.ofReal (F i η)) ∂S by
        rw [lintegral_tsum (f := fun i η ↦ ENNReal.ofReal (F i η))
          fun i ↦ (ENNReal.measurable_ofReal.comp (hFm i)).aemeasurable]
        exact tsum_congr fun i ↦ ofReal_integral_eq_lintegral_ofReal (hFi i)
          (Eventually.of_forall fun η ↦ hF_nn i η)]
    refine (lintegral_mono hpoint).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal
      (((integrable_ancestralResistantCount hb₀ hd₀ hγN ν).mul_const B).integrableOn (s := A₂))
      (Eventually.of_forall fun η ↦ mul_nonneg (Nat.cast_nonneg _) hB),
      integral_mul_const, setIntegral_ancestralResistantCount_two_le hb₀ hd₀ hγN ν]
  rw [show (∑' i : ℕ, if m ≤ i then resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i else 0) =
      (N : ℝ) * ∑' i : ℕ, ∫ η in A₂, F i η ∂S by
    rw [← tsum_mul_left]; refine tsum_congr fun i ↦ ?_; dsimp [F]
    split_ifs <;> [rw [resistantMultiRemainder_apply]; simp]; rfl]
  exact (mul_le_mul_of_nonneg_left htsum_real hNpos.le).trans_eq (by
    dsimp only [B, tN]; rw [← mul_exp_timeScale (lambda1 b₁ d₁) t hN]; ring)

private lemma summable_resistantMultiRemainder_range {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω) (t : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (hγN : gammaSeq γ α N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (x₁ x₂ : ℝ≥0∞) : by
    classical
    exact Summable fun i : ℕ ↦
      if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i then
        resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i else 0 := by
  classical
  refine Summable.of_nonneg_of_le (fun i ↦ by
      split_ifs <;> [exact resistantMultiRemainder_nonneg hd₁ hb₁ hω γ α t ν N i; exact le_rfl])
    (fun i ↦ ?_) (summable_resistantMultiRemainder_of_ge (t := t) hb₀ hd₀ hd₁ hb₁ hω
      (le_refl 1) hN hγN ν)
  split_ifs with hr hi1
  · exact le_rfl
  · exact absurd (pos_of_inLargeFamilyRange hr) hi1
  · exact resistantMultiRemainder_nonneg hd₁ hb₁ hω γ α t ν N i
  · exact le_rfl

/-- Uniform bound on the multi-ancestral remainder summed over the large-family range `(x₁, x₂)`. -/
theorem tsum_resistantMultiRemainder_range_le {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω) {t : ℝ}
    {N : ℕ} (hN : 1 ≤ N) (hγN : gammaSeq γ α N ∈ Set.Ico (0 : ℝ) 1)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) : by
    classical
    exact (∑' i : ℕ, if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i then
        resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i else 0) ≤
      (ω * b₁ / (lambda1 b₁ d₁ * x₁.toReal)) * (N : ℝ) * (∑' k : ℕ, if 2 ≤ k then
        (k : ℝ) * (sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν).real (ancestralEvent k) else 0) := by
  classical
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁; have hlam1 := lambda1_pos hb₁
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hx₁top : x₁ ≠ ⊤ := hx₁₂.ne_top
  have hx₁r : 0 < x₁.toReal := ENNReal.toReal_pos hx₁.ne' hx₁top
  let m := Nat.floor (x₁.toReal * (N : ℝ) ^ (lambda1 b₁ d₁ * t)) + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 _
  have hm_gt : x₁.toReal * (N : ℝ) ^ (lambda1 b₁ d₁ * t) < (m : ℝ) := by
    simpa [m, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (x₁.toReal * (N : ℝ) ^ (lambda1 b₁ d₁ * t))
  have hrange_imp : ∀ i : ℕ,
      inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i → m ≤ i := fun i hi ↦ by
    have hlt := ((inLargeFamilyRange_iff _ _ _ _ _).mp hi).1
    rw [exp_mul_timeScale (lambda1 b₁ d₁) t hN, ← ENNReal.ofReal_toReal hx₁top,
      ← ENNReal.ofReal_mul hx₁r.le, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (pos_of_inLargeFamilyRange hi))] at hlt
    exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr hlt)
  have htsum_le := (summable_resistantMultiRemainder_range hb₀ hd₀ hd₁ hb₁ hω t hN hγN ν x₁
      x₂).tsum_le_tsum (fun i ↦ by
        split_ifs with hr hm_i
        · exact le_rfl
        · exact absurd (hrange_imp i hr) hm_i
        · exact resistantMultiRemainder_nonneg hd₁ hb₁ hω γ α t ν N i
        · exact le_rfl)
      (summable_resistantMultiRemainder_of_ge hb₀ hd₀ hd₁ hb₁ hω hm hN hγN ν)
  have hdiv_m : (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t) / (m : ℝ) ≤ (N : ℝ) / x₁.toReal := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm) hx₁r, Real.rpow_add hNpos, Real.rpow_one]
    exact (by ring : _ = (N : ℝ) * (x₁.toReal * (N : ℝ) ^ (lambda1 b₁ d₁ * t))).trans_le
      (mul_le_mul_of_nonneg_left hm_gt.le hNpos.le)
  have hcoeff : ω * (b₁ / (lambda1 b₁ d₁ * (m : ℝ))) * (N : ℝ) ^ (1 + lambda1 b₁ d₁ * t) ≤
      (ω * b₁ / (lambda1 b₁ d₁ * x₁.toReal)) * (N : ℝ) :=
    (by ring : _ = (ω * b₁ / lambda1 b₁ d₁) * ((N : ℝ) ^ (1 + lambda1 b₁ d₁ * t) / (m : ℝ))
      ).trans_le ((mul_le_mul_of_nonneg_left hdiv_m (by positivity)).trans_eq (by ring))
  exact htsum_le.trans ((tsum_resistantMultiRemainder_ge_le hb₀ hd₀ hd₁ hb₁ hω hm hN hγN ν).trans
    (mul_le_mul_of_nonneg_right hcoeff (tsum_two_le_nonneg _)))

private lemma isBigO_tsum_resistantMultiRemainder_range {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 ≤ ω) (hγ : 0 < γ) (hα : 0 < α)
    {t : ℝ} (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) : by
    classical
    exact (fun N : ℕ ↦ ∑' i : ℕ,
        if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i then
          resistantMultiRemainder b₀ d₀ b₁ d₁ ω γ α t ν N i else 0) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (1 - 2 * α) := by
  classical
  exact isBigO_of_le_mul_rpow_tsum_two_le hb₀ hd₀ hα hγ ν (ω * b₁ / (lambda1 b₁ d₁ * x₁.toReal))
    1 (fun N ↦ tsum_nonneg fun i ↦ by
      split_ifs <;> [exact resistantMultiRemainder_nonneg hd₁ hb₁ hω γ α t ν N i; exact le_rfl])
    fun N hN hγN ↦ (tsum_resistantMultiRemainder_range_le hb₀ hd₀ hd₁ hb₁ hω hN hγN ν hx₁
      hx₁₂).trans_eq (by rw [Real.rpow_one])

private lemma ae_exists_upper_popSFSResistant {b₀ d₀ b₁ d₁ : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {γ_N : ℝ} (hγ : γ_N ∈ Set.Ico (0 : ℝ) 1) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (N : ℕ) (T : ℝ) :
    ∀ᵐ ωs ∂rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N,
      ∃ M : ℕ, ∀ i : ℕ, M < i → popSFSResistant ωs i T = 0 := by
  classical
  have hcell : ∀ᵐ ωc ∂rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν,
      ∃ M : ℕ, ∀ i : ℕ, M < i → sfsResistantCell ωc i T = 0 := by
    let S := sensTreeMeasure b₀ d₀ γ_N ν; let Q := ctBinaryTreeMeasure b₁ d₁ ν
    have hQ_all : ∀ᵐ ω₂ ∂Q, ∀ u : List ℕ, (ctBornSet (ctBinaryShift u ω₂) T).Finite :=
      ae_all_iff.mpr fun u ↦ (measurePreserving_ctBinaryShift b₁ d₁ ν u).quasiMeasurePreserving.ae
        (ae_finite_ctBornSet (lt_of_le_of_lt hd₁ hb₁) hd₁ ν T)
    rw [rescueCellMeasure_def]
    filter_upwards [(⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩ :
        MeasurePreserving Prod.fst (S.prod Q) S).quasiMeasurePreserving.ae
        (ae_finite_ancestralResistantSet hb₀ hd₀ hγ ν),
      (⟨measurable_snd, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩ :
        MeasurePreserving Prod.snd (S.prod Q) Q).quasiMeasurePreserving.ae hQ_all]
      with ωc hfin hborn
    have hborn_u : ∀ u : List ℕ,
        (ctBornSet (ctBinaryShift u ωc.2) (T - sensBirthTime ωc.1 u)).Finite := fun u ↦
      (hborn u).subset fun v hv ↦ mem_ctBornSet_iff.mpr ⟨(mem_ctBornSet_iff.mp hv).1,
        (mem_ctBornSet_iff.mp hv).2.trans (sub_le_self T (sensBirthTime_nonneg ωc.1 u))⟩
    let M := hfin.toFinset.sup fun u ↦ (hborn_u u).toFinset.sup fun v ↦
      ctSubtreePopSize (ctBinaryShift u ωc.2) v (T - sensBirthTime ωc.1 u)
    refine ⟨M, fun i hi ↦ ?_⟩; rw [sfsResistantCell_of_finite hfin]
    refine Finset.sum_eq_zero fun u hu ↦ ?_; rw [ctNeutralSFS_of_finite (hborn_u u) i]
    refine Finset.sum_eq_zero fun v hv ↦ ?_; rw [Finset.mem_filter] at hv
    have hv_le : ctSubtreePopSize (ctBinaryShift u ωc.2) v (T - sensBirthTime ωc.1 u) ≤ M :=
      (Finset.le_sup (f := fun v ↦ ctSubtreePopSize (ctBinaryShift u ωc.2) v
        (T - sensBirthTime ωc.1 u)) hv.1).trans
        (Finset.le_sup (f := fun u ↦ (hborn_u u).toFinset.sup fun v ↦
          ctSubtreePopSize (ctBinaryShift u ωc.2) v (T - sensBirthTime ωc.1 u)) hu)
    omega
  filter_upwards [ae_all_iff.mpr fun j : Fin N ↦
    (mp_eval_rescuePop b₀ d₀ b₁ d₁ γ_N ν N j).quasiMeasurePreserving.ae hcell] with ωs hj
  choose M hM using hj; refine ⟨Finset.univ.sup M, fun i hi ↦ ?_⟩; rw [popSFSResistant_apply]
  exact Finset.sum_eq_zero fun j _ ↦ hM j i ((Finset.le_sup (Finset.mem_univ j)).trans_lt hi)

/-- Combined integrability and `tsum` expectation decomposition for `popSFSResistantInterval`. -/
theorem integrable_popSFSResistantInterval_and_integral_eq {b₀ d₀ b₁ d₁ ω γ α : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) {t : ℝ} (ht : 0 ≤ t) {N : ℕ}
    (hγN : gammaSeq γ α N ∈ Set.Ico (0 : ℝ) 1) (x₁ x₂ : ℝ≥0∞) : by
    classical
    exact Integrable (fun ωs : Fin N → RescueConfig ↦
        (popSFSResistantInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ))
        (rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ∧
      ∫ ωs : Fin N → RescueConfig,
          (popSFSResistantInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ)
          ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N =
        ∑' i : ℕ, if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i then
          ∫ ωs : Fin N → RescueConfig, (popSFSResistant ωs i (timeScale t N) : ℝ)
            ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N else 0 := by
  classical
  let P_pop := rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N; let tN := timeScale t N
  have hω : 0 ≤ ω := by linarith [integral_nonneg (μ := ν) fun k : ℕ ↦ Nat.cast_nonneg (α := ℝ) k]
  let term_enn : ℕ → (Fin N → RescueConfig) → ℝ≥0∞ := fun i ωs ↦
    if inLargeFamilyRange (lambda1 b₁ d₁) tN x₁ x₂ i then (popSFSResistant ωs i tN : ℝ≥0∞) else 0
  have hterm_meas : ∀ i, Measurable (term_enn i) := fun i ↦ by
    dsimp [term_enn]; split_ifs
    · exact (measurable_from_nat (α := ℝ≥0∞)).comp (measurable_popSFSResistant i tN)
    · exact measurable_const
  let g_enn : (Fin N → RescueConfig) → ℝ≥0∞ := fun ωs ↦ ∑' i : ℕ, term_enn i ωs
  have hae_both : ∀ᵐ ωs ∂P_pop,
      (popSFSResistantInterval ωs (lambda1 b₁ d₁) tN x₁ x₂ : ℝ≥0∞) = g_enn ωs := by
    filter_upwards [ae_exists_upper_popSFSResistant hb₀ hd₀ hd₁ hb₁ hγN ν N tN] with ωs ⟨M, hM⟩
    rw [show popSFSResistantInterval ωs (lambda1 b₁ d₁) tN x₁ x₂ = ∑ i ∈ Finset.range (M + 1),
        if inLargeFamilyRange (lambda1 b₁ d₁) tN x₁ x₂ i then popSFSResistant ωs i tN else 0 by
      rw [popSFSResistantInterval_apply]; exact tsum_eq_sum fun i hi ↦ by
        simp only [Finset.mem_range, not_lt] at hi; rw [hM i hi]; split_ifs <;> rfl]
    dsimp [g_enn, term_enn]; rw [tsum_eq_sum (s := Finset.range (M + 1)) fun i hi ↦ by
      simp only [Finset.mem_range, not_lt] at hi; rw [hM i hi]; split_ifs <;> simp, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
  let term_int : ℕ → ℝ := fun i ↦ if inLargeFamilyRange (lambda1 b₁ d₁) tN x₁ x₂ i then
      ∫ ωs : Fin N → RescueConfig, (popSFSResistant ωs i tN : ℝ) ∂P_pop else 0
  have hterm_nn : ∀ i, 0 ≤ term_int i := fun i ↦ by
    dsimp [term_int]; split_ifs <;> [exact integral_nonneg fun _ ↦ Nat.cast_nonneg _; exact le_rfl]
  have hterm_summ : Summable term_int := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [show term_int = 0 from funext fun i ↦ by
        dsimp [term_int]; split_ifs <;> simp [popSFSResistant_apply]]; exact summable_zero
    · refine Summable.of_nonneg_of_le hterm_nn (fun i ↦ ?_)
        ((summable_resistantSingleTerm_of_range (b₀ := b₀) (d₀ := d₀) (ω := ω) (γ := γ) (α := α)
          hd₁ hb₁ ht N x₁ x₂).add (summable_resistantMultiRemainder_of_ge (t := t) hb₀ hd₀ hd₁ hb₁
          hω (le_refl 1) hN hγN ν))
      dsimp only [term_int, tN]; split_ifs with hrange hi1
      · exact (integral_popSFSResistant_eq_add hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean ht hi1 hN hγN).le
      · exact absurd (pos_of_inLargeFamilyRange hrange) hi1
      · rw [zero_add]
        exact resistantMultiRemainder_nonneg (b₀ := b₀) (d₀ := d₀) hd₁ hb₁ hω γ α t ν N i
      · norm_num
  have hlint_eq : (∫⁻ ωs, g_enn ωs ∂P_pop) = ENNReal.ofReal (∑' i : ℕ, term_int i) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hterm_nn hterm_summ]
    dsimp [g_enn]; rw [lintegral_tsum fun i ↦ (hterm_meas i).aemeasurable]
    refine tsum_congr fun i ↦ ?_; dsimp [term_enn, term_int]; split_ifs
    · have hint_i := integrable_popSFSResistant hb₀ hd₀ hd₁ hb₁ hγN ν hν_int hν_mean N i tN
      rw [show (fun ωs ↦ (popSFSResistant ωs i tN : ℝ≥0∞)) = fun ωs ↦ ENNReal.ofReal
          (popSFSResistant ωs i tN : ℝ) from funext fun _ ↦ (ENNReal.ofReal_natCast _).symm,
        ofReal_integral_eq_lintegral_ofReal hint_i (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    · simp
  have hae_eq : (fun ωs ↦ (popSFSResistantInterval ωs (lambda1 b₁ d₁) tN x₁ x₂ : ℝ)) =ᵐ[P_pop]
      fun ωs ↦ (g_enn ωs).toReal :=
    hae_both.mono fun ωs h ↦ by dsimp only; rw [← h, ENNReal.toReal_natCast]
  have hae_ofReal : (fun ωs ↦ ENNReal.ofReal
      (popSFSResistantInterval ωs (lambda1 b₁ d₁) tN x₁ x₂ : ℝ)) =ᵐ[P_pop] g_enn :=
    hae_both.mono fun ωs h ↦ by dsimp only; rw [ENNReal.ofReal_natCast, h]
  have hint_int : Integrable (fun ωs : Fin N → RescueConfig ↦
      (popSFSResistantInterval ωs (lambda1 b₁ d₁) tN x₁ x₂ : ℝ)) P_pop :=
    ⟨(ENNReal.measurable_toReal.comp (Measurable.tsum hterm_meas)).aestronglyMeasurable.congr
      hae_eq.symm, by
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
          lintegral_congr_ae hae_ofReal, hlint_eq]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hint_int, ?_⟩
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      (tsum_nonneg hterm_nn),
    ofReal_integral_eq_lintegral_ofReal hint_int (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
    lintegral_congr_ae hae_ofReal, hlint_eq]

/-- Integrability of `popSFSResistantInterval` under `rescuePopMeasure`. -/
theorem integrable_popSFSResistantInterval {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hγN : gammaSeq γ α N ∈ Set.Ico (0 : ℝ) 1) (x₁ x₂ : ℝ≥0∞) :
    Integrable (fun ωs : Fin N → RescueConfig ↦
      (popSFSResistantInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ))
      (rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) :=
  (integrable_popSFSResistantInterval_and_integral_eq hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean ht hγN
    x₁ x₂).1

/-- Expectation of `popSFSResistantInterval` expressed as a convergent `tsum` over frequency
classes in `(x₁ N^{λ₁ t}, x₂ N^{λ₁ t})`. -/
theorem integral_popSFSResistantInterval_eq_tsum {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hγN : gammaSeq γ α N ∈ Set.Ico (0 : ℝ) 1) (x₁ x₂ : ℝ≥0∞) : by
    classical
    exact ∫ ωs : Fin N → RescueConfig,
        (popSFSResistantInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N =
      ∑' i : ℕ, if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i then
        ∫ ωs : Fin N → RescueConfig, (popSFSResistant ωs i (timeScale t N) : ℝ)
          ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N else 0 :=
  (integrable_popSFSResistantInterval_and_integral_eq hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean ht hγN
    x₁ x₂).2

/-- Large-family interval asymptotic equivalence for the resistant-origin SFS on `(x₁, x₂)`
with `0 < t` and `0 < x₁ < x₂ ≤ ∞`. -/
theorem lemma_Sbxeq_interval {b₀ d₀ b₁ d₁ ω γ α : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 < ω) (hγ : 0 < γ) (hα : 0 < α) {t : ℝ} (ht : 0 < t)
    {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) :
    (fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig,
        (popSFSResistantInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
      fun N : ℕ ↦ b₀ * γ * ω * lambda1 b₁ d₁ *
        (resistantLargeKernelENN b₀ d₀ b₁ d₁ x₁ - resistantLargeKernelENN b₀ d₀ b₁ d₁ x₂) *
        (N : ℝ) ^ (1 - α) := by
  classical
  have hlam1 := lambda1_pos hb₁; have hKdiff := resistantLargeKernelENN_sub_pos hd₀ hd₁ hb₁ hx₁ hx₁₂
  refine isEquivalent_of_tendsto_div_add_isLittleO (by positivity)
    (tendsto_resistantSingleTerm_largeInterval (ω := ω) (α := α) (t := t)
      hb₀ hd₀ hd₁ hb₁ hω hγ hα ht hx₁ hx₁₂)
    ((isBigO_tsum_resistantMultiRemainder_range (t := t) hb₀ hd₀ hd₁ hb₁ hω.le hγ hα ν
      hx₁ hx₁₂).trans_isLittleO (rpow_sub_two_mul_isLittleO 1 hα)) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_gammaSeq_mem_Ioo hα hγ] with N hN hγN
  rw [integral_popSFSResistantInterval_eq_tsum hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean
      ht.le ⟨hγN.1.le, hγN.2⟩ x₁ x₂,
    ← (summable_resistantSingleTerm_of_range (b₀ := b₀) (d₀ := d₀) (ω := ω) (γ := γ) (α := α)
      hd₁ hb₁ ht.le N x₁ x₂).tsum_add (summable_resistantMultiRemainder_range hb₀ hd₀ hd₁ hb₁
      hω.le t hN ⟨hγN.1.le, hγN.2⟩ ν x₁ x₂)]
  refine tsum_congr fun i ↦ ?_; split_ifs with hrange
  · exact integral_popSFSResistant_eq_add hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean ht.le
      (pos_of_inLargeFamilyRange hrange) hN ⟨hγN.1.le, hγN.2⟩
  · simp

/-- Quantitative sign disproof for the literal kernel integrand: the signed literal coefficient is
strictly negative for `0 < x₁ < x₂` and therefore cannot be the limit of the nonnegative
normalized expectation. -/
theorem theorem_K_literal_sign_disproof {b₀ d₀ b₁ d₁ ω γ α t : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (hω : 0 < ω) (hγ : 0 < γ) (ν : Measure ℕ)
    {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) :
    b₀ * γ * ω * lambda1 b₁ d₁ *
        (resistantLargeKernelLiteralENN b₀ d₀ b₁ d₁ x₁ -
          resistantLargeKernelLiteralENN b₀ d₀ b₁ d₁ x₂) < 0 ∧
      ¬ Tendsto
        (fun N : ℕ ↦ (∫ ωs : Fin N → RescueConfig,
            (popSFSResistantInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ)
            ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) / (N : ℝ) ^ (1 - α))
        atTop (𝓝 (b₀ * γ * ω * lambda1 b₁ d₁ *
          (resistantLargeKernelLiteralENN b₀ d₀ b₁ d₁ x₁ -
            resistantLargeKernelLiteralENN b₀ d₀ b₁ d₁ x₂))) := by
  have hlam1 := lambda1_pos hb₁
  have hneg : b₀ * γ * ω * lambda1 b₁ d₁ * (resistantLargeKernelLiteralENN b₀ d₀ b₁ d₁ x₁ -
      resistantLargeKernelLiteralENN b₀ d₀ b₁ d₁ x₂) < 0 :=
    mul_neg_of_pos_of_neg (by positivity)
      (resistantLargeKernelLiteralENN_sub_neg hd₀ hd₁ hb₁ hx₁ hx₁₂)
  refine ⟨hneg, fun hlim ↦ ?_⟩
  linarith [ge_of_tendsto hlim (eventually_ge_atTop 1 |>.mono fun N hN ↦
    div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _).le)]

end Papers.arxiv_2303_04069
