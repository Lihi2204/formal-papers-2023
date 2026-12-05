module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Kelvin Rivera-Lopez, "The
   permuton limit of random recursive separable permutations", arXiv:2306.04278,
   https://arxiv.org/abs/2306.04278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04278.Defs
public import Papers.arxiv_2306_04278.ExpectedDensities

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Binomial

/-!
# Mutual Singularity of Recursive and Brownian Separable Permutons

This module formalizes Section 4.4 and Section 1.2 (`prop:singularity`) of Valentin Féray and
Kelvin Rivera-Lopez, *The permuton limit of random recursive separable permutations*
(`arXiv:2306.04278`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under
standard Lean axioms:

1. **Law measures on `Permuton`**: `recPermutonLawMeas` (distribution of `μ^{rec}_p`) and
   `brownianPermutonLawMeas` (distribution of `μ^{Br}_p`).
2. **Comparing different parameters `p ≠ q` (`lem:number-of-descents` and its corollary)**:
   proves that `des(σ^{(n),p}) ~ Binomial(n - 1, 1 - p)` (`map_des_recSepPerm_eq_binomial`),
   deduces almost-sure convergence of the sampled descent density `D_n` to `1 - p` for both
   `μ^{rec}_p` and `μ^{Br}_p`, and concludes pairwise mutual singularity when `p ≠ q`.
3. **Corner-mass Borel measurability and comparison at the same `p ∈ (0, 1)`**: proves Borel
   measurability of `{μ : Permuton | 0 < μ.toMeasure K}` for any closed `K ⊆ ℝ × ℝ` via Portmanteau
   upper semicontinuity and countable `F_σ` unions, derives Borel measurability of `BL_ε` and
   `TL_ε`, proves `P(μ^{rec}_p ∈ BL_ε ∩ TL_ε) ≤ 2 * ε` (`lem:corners_recursive`), recalls
   `P(μ^{Br}_p ∈ BL_ε ∩ TL_ε) = 1` (`lem:corners_Brownian`), and deduces mutual singularity of
   `μ^{rec}_p` and `μ^{Br}_p` (`prop:singularity`).

## Main declarations

* `Papers.«arxiv-2306.04278».recPermutonLawMeas`,
  `Papers.«arxiv-2306.04278».brownianPermutonLawMeas`
* `Papers.«arxiv-2306.04278».map_des_recSepPerm_eq_binomial`,
  `Papers.«arxiv-2306.04278».ae_tendsto_descentDensity_recPermuton`,
  `Papers.«arxiv-2306.04278».ae_tendsto_descentDensity_brownianSeparable`,
  `Papers.«arxiv-2306.04278».mutuallySingular_rec_brownian_ne`
* `Papers.«arxiv-2306.04278».measurableSet_measure_closed_pos`,
  `Papers.«arxiv-2306.04278».measurableSet_bottomLeftCornerSet`,
  `Papers.«arxiv-2306.04278».measurableSet_topLeftCornerSet`
* `Papers.«arxiv-2306.04278».measure_corners_recursive_le`,
  `Papers.«arxiv-2306.04278».measureReal_corners_recursive_le`,
  `Papers.«arxiv-2306.04278».ae_corners_brownian`,
  `Papers.«arxiv-2306.04278».measure_corners_brownian`,
  `Papers.«arxiv-2306.04278».mutuallySingular_rec_brownian_same`,
  `Papers.«arxiv-2306.04278».prop_singularity`
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2306_04278

/-! ### 1. Permuton Law Measures -/

/-- Distribution of the recursive separable permuton `μ^{rec}_p` on `Permuton`. -/
def recPermutonLawMeas (p : unitInterval) : Measure Permuton :=
  (recProbMeasure p).map fun ω ↦ recPermuton ω.1 ω.2

/-- Definitional unfolding of `recPermutonLawMeas`. -/
theorem recPermutonLawMeas_def (p : unitInterval) :
    recPermutonLawMeas p = (recProbMeasure p).map fun ω ↦ recPermuton ω.1 ω.2 := by
  rfl

/-- `recPermutonLawMeas p` is a probability measure on `Permuton`. -/
instance instIsProbabilityMeasureRecPermutonLawMeas (p : unitInterval) :
    IsProbabilityMeasure (recPermutonLawMeas p) := by
  rw [recPermutonLawMeas_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_recPermuton.aemeasurable).mpr
    inferInstance

/-- Distribution of the biased Brownian separable permuton `μ^{Br}_p` on `Permuton`. -/
def brownianPermutonLawMeas (p : unitInterval) : Measure Permuton :=
  (brownianSeparableProductMeasure p).map fun ω ↦ brownianSeparablePermuton ω.1 ω.2

/-- Definitional unfolding of `brownianPermutonLawMeas`. -/
theorem brownianPermutonLawMeas_def (p : unitInterval) :
    brownianPermutonLawMeas p =
      (brownianSeparableProductMeasure p).map fun ω ↦ brownianSeparablePermuton ω.1 ω.2 := by
  rfl

/-- `brownianPermutonLawMeas p` is a probability measure on `Permuton`. -/
instance instIsProbabilityMeasureBrownianPermutonLawMeas (p : unitInterval) :
    IsProbabilityMeasure (brownianPermutonLawMeas p) := by
  rw [brownianPermutonLawMeas_def]
  exact (Measure.isProbabilityMeasure_map_iff
    measurable_brownianSeparablePermuton.aemeasurable).mpr inferInstance

/-! ### 2. Comparing Different Parameters `p ≠ q` -/

private lemma recTreePath_minusCount_succ (c : ΩMarkov) (m : ℕ) :
    (recTreePath c (m + 1)).minusCount =
      (recTreePath c m).minusCount + if (c m).2 then 0 else 1 := by
  rw [recTreePath_succ, ← SignedIncBinTree.des_evalPerm,
    SignedIncBinTree.evalPerm_inflateLeaf, PatternPerm.des_inflate,
    SignedIncBinTree.des_evalPerm]

private lemma bernoulliMeasure_singleton_bool (p : unitInterval) (s : Bool) :
    bernoulliMeasure true false p {s} =
      if s then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)) := by
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by simp) (Set.mem_singleton false), ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]
    congr 1
  · simp only [↓reduceIte]
    rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true)
      (Set.mem_singleton true) (by simp), ENNReal.ofReal_eq_coe_nnreal p.2.1]
    congr 1

private lemma map_recTreePath_minusCount (p : unitInterval) (m : ℕ) :
    (recMarkovMeasure p).map (fun c : ΩMarkov ↦ (recTreePath c m).minusCount) =
      ProbabilityTheory.binomial m (unitInterval.symm p) := by
  induction m with
  | zero =>
    have h0 : (fun c : ΩMarkov ↦ (recTreePath c 0).minusCount) = fun _ ↦ 0 := by
      funext c
      rw [← SignedIncBinTree.des_evalPerm, evalPerm_recTreePath, recSepPermPath_zero,
        PatternPerm.des_perm1]
    rw [h0, Measure.map_const, measure_univ, one_smul, ProbabilityTheory.binomial_zero]
  | succ m ih =>
    let step : ℕ × Bool → ℕ := fun x ↦ x.1 + if x.2 then 0 else 1
    have hstep_meas : Measurable step := Measurable.of_discrete
    have hm_tree : Measurable (fun c : ΩMarkov ↦ recTreePath c m) := measurable_recTreePath m
    have hm_pair : Measurable (fun c : ΩMarkov ↦ (recTreePath c m, c m)) :=
      hm_tree.prodMk (measurable_pi_apply m)
    have hcomp1 : (fun c : ΩMarkov ↦ (recTreePath c (m + 1)).minusCount) =
        step ∘ (Prod.map SignedIncBinTree.minusCount Prod.snd ∘
          fun c : ΩMarkov ↦ (recTreePath c m, c m)) := by
      funext c
      simp [step, recTreePath_minusCount_succ]
    have hprod_law :
        ((recMarkovMeasure p).map (fun c : ΩMarkov ↦ (recTreePath c m, c m))).map
          (Prod.map SignedIncBinTree.minusCount Prod.snd) =
          (ProbabilityTheory.binomial m (unitInterval.symm p)).prod
            (bernoulliMeasure true false p) := by
      have hprob1 : IsProbabilityMeasure
          ((recMarkovMeasure p).map fun c : ΩMarkov ↦ recTreePath c m) :=
        (Measure.isProbabilityMeasure_map_iff hm_tree.aemeasurable).mpr inferInstance
      have hprob2 : IsProbabilityMeasure
          ((uniformOn (Set.univ : Set (Fin (m + 1)))).prod (bernoulliMeasure true false p)) := by
        have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (m + 1)))) :=
          isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
        infer_instance
      rw [map_recTreePath_prod_coord p m,
        ← Measure.map_prod_map _ _ Measurable.of_discrete measurable_snd,
        Measure.map_map Measurable.of_discrete hm_tree,
        show (SignedIncBinTree.minusCount ∘ fun c : ΩMarkov ↦ recTreePath c m) =
          fun c : ΩMarkov ↦ (recTreePath c m).minusCount from rfl,
        ih, Measure.map_snd_prod, measure_univ, one_smul]
    rw [hcomp1, ← Measure.map_map hstep_meas
        ((Measurable.of_discrete.prodMap measurable_snd).comp hm_pair),
      ← Measure.map_map (Measurable.of_discrete.prodMap measurable_snd) hm_pair, hprod_law]
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [Measure.map_apply hstep_meas (measurableSet_singleton k),
      ProbabilityTheory.binomial_singleton]
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have hsymm : (unitInterval.symm p : ℝ) = 1 - (p : ℝ) := rfl
    cases k with
    | zero =>
      have hpre : step ⁻¹' {0} = ({0} : Set ℕ) ×ˢ ({true} : Set Bool) := by
        ext ⟨a, b⟩
        cases b <;> simp [step]
      rw [hpre, Measure.prod_prod, ProbabilityTheory.binomial_singleton,
        bernoulliMeasure_singleton_bool]
      simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
        hsymm, sub_sub_cancel]
      rw [← ENNReal.ofReal_mul (pow_nonneg hp0 m), pow_succ]
    | succ r =>
      have hpre : step ⁻¹' {r + 1} =
          (({r + 1} : Set ℕ) ×ˢ ({true} : Set Bool)) ∪
            (({r} : Set ℕ) ×ˢ ({false} : Set Bool)) := by
        ext ⟨a, b⟩
        cases b <;> simp [step]
      have hdisj : Disjoint (({r + 1} : Set ℕ) ×ˢ ({true} : Set Bool))
          (({r} : Set ℕ) ×ˢ ({false} : Set Bool)) := by
        rw [Set.disjoint_iff]
        rintro ⟨a, b⟩ ⟨⟨_, hb1⟩, ⟨_, hb2⟩⟩
        simp only [Set.mem_singleton_iff] at hb1 hb2
        exact Bool.noConfusion (hb1.symm.trans hb2)
      rw [hpre, measure_union hdisj
          (MeasurableSet.prod (measurableSet_singleton _) (measurableSet_singleton _)),
        Measure.prod_prod, Measure.prod_prod,
        ProbabilityTheory.binomial_singleton, ProbabilityTheory.binomial_singleton,
        bernoulliMeasure_singleton_bool, bernoulliMeasure_singleton_bool]
      simp only [↓reduceIte, Bool.false_eq_true, hsymm, sub_sub_cancel]
      have hnn1 : 0 ≤ (m.choose (r + 1) : ℝ) * (1 - (p : ℝ)) ^ (r + 1) * (p : ℝ) ^ (m - (r + 1)) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp1 _)) (pow_nonneg hp0 _)
      have hnn2 : 0 ≤ (m.choose r : ℝ) * (1 - (p : ℝ)) ^ r * (p : ℝ) ^ (m - r) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp1 _)) (pow_nonneg hp0 _)
      rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul hnn2,
        ← ENNReal.ofReal_add (mul_nonneg hnn1 hp0) (mul_nonneg hnn2 hp1)]
      congr 1
      rcases lt_trichotomy r m with hrm | rfl | hmr
      · have hm1 : m + 1 - (r + 1) = m - r := by omega
        have hm2 : m - (r + 1) + 1 = m - r := by omega
        have hp_pow : (p : ℝ) ^ (m - (r + 1)) * (p : ℝ) = (p : ℝ) ^ (m - r) := by
          rw [← pow_succ, hm2]
        have hq_pow : (1 - (p : ℝ)) ^ r * (1 - (p : ℝ)) = (1 - (p : ℝ)) ^ (r + 1) :=
          (pow_succ _ _).symm
        rw [hm1, mul_assoc _ ((p : ℝ) ^ (m - (r + 1))) (p : ℝ), hp_pow,
          mul_assoc _ ((1 - (p : ℝ)) ^ r) _,
          mul_comm ((1 - (p : ℝ)) ^ r) ((p : ℝ) ^ (m - r)), ← mul_assoc,
          mul_assoc _ ((1 - (p : ℝ)) ^ r) (1 - (p : ℝ)), hq_pow,
          Nat.choose_succ_succ m r, Nat.cast_add]
        ring
      · simp [pow_succ]
      · simp [Nat.choose_eq_zero_of_lt (by omega : m < r + 1),
          Nat.choose_eq_zero_of_lt hmr, Nat.choose_eq_zero_of_lt (by omega : m + 1 < r + 1)]

/-- Under `recMarkovMeasure p`, the descent count of `recSepPerm c n` (`0 < n`) has the
`Binomial(n - 1, 1 - p)` distribution. -/
theorem map_des_recSepPerm_eq_binomial (p : unitInterval) {n : ℕ} (hn : 0 < n) :
    ((recMarkovMeasure p).map (fun c ↦ recSepPerm c n)).map PatternPerm.des =
      ProbabilityTheory.binomial (n - 1) (unitInterval.symm p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_eq_add_one]
  have hcomp : PatternPerm.des ∘ (fun c : ΩMarkov ↦ recSepPerm c (m + 1)) =
      fun c : ΩMarkov ↦ (recTreePath c m).minusCount := by
    funext c
    simp only [Function.comp_apply, recSepPerm_succ, ← evalPerm_recTreePath,
      SignedIncBinTree.des_evalPerm]
  rw [Measure.map_map Measurable.of_discrete (measurable_recSepPerm (m + 1)), hcomp,
    Nat.add_sub_cancel, map_recTreePath_minusCount]

/-- Almost surely under `recProbMeasure p`, the normalized sampled descent density of
`recPermuton ω.1 ω.2` converges to `1 - p`. -/
theorem ae_tendsto_descentDensity_recPermuton (p : unitInterval) :
    ∀ᵐ ω ∂(recProbMeasure p),
      Tendsto (fun n ↦ (recPermuton ω.1 ω.2).descentDensity (n + 2)) atTop (𝓝 (1 - (p : ℝ))) := by
  have hbin : ∀ n : ℕ, (hn : 2 ≤ n) →
      (Permuton.annealedSampledPermLaw (recProbMeasure p)
        (fun ω ↦ recPermuton ω.1 ω.2) n (by omega)).map PatternPerm.des =
        ProbabilityTheory.binomial (n - 1) (unitInterval.symm p) := fun n hn ↦ by
    rw [annealedSampledPermLaw_recPermuton p (by omega),
      map_des_recSepPerm_eq_binomial p (by omega)]
  simpa using Permuton.ae_tendsto_descentDensity_of_map_des_eq_binomial
    measurable_recPermuton (unitInterval.symm p) hbin

/-- Almost surely under `recPermutonLawMeas p`, the normalized sampled descent density converges
to `1 - p`. -/
theorem ae_tendsto_descentDensity_recPermutonLawMeas (p : unitInterval) :
    ∀ᵐ μ ∂(recPermutonLawMeas p),
      Tendsto (fun n ↦ μ.descentDensity (n + 2)) atTop (𝓝 (1 - (p : ℝ))) := by
  rw [recPermutonLawMeas_def, ae_map_iff measurable_recPermuton.aemeasurable
    (Permuton.measurableSet_setOf_tendsto_descentDensity (1 - (p : ℝ)))]
  exact ae_tendsto_descentDensity_recPermuton p

/-- Almost surely under `brownianSeparableProductMeasure p`, the normalized sampled descent
density of `brownianSeparablePermuton ω.1 ω.2` converges to `1 - p`. -/
theorem ae_tendsto_descentDensity_brownianSeparable (p : unitInterval) :
    ∀ᵐ ω ∂(brownianSeparableProductMeasure p),
      Tendsto (fun n ↦ (brownianSeparablePermuton ω.1 ω.2).descentDensity (n + 2)) atTop
        (𝓝 (1 - (p : ℝ))) :=
  Permuton.ae_tendsto_descentDensity_of_fourth_moment_le measurable_brownianSeparablePermuton
    (C := 3) fun _ hn ↦
      integral_sampledPermLaw_des_fourthMoment_le_brownianSeparablePermuton p (by omega)

/-- Almost surely under `brownianPermutonLawMeas p`, the normalized sampled descent density
converges to `1 - p`. -/
theorem ae_tendsto_descentDensity_brownianPermutonLawMeas (p : unitInterval) :
    ∀ᵐ μ ∂(brownianPermutonLawMeas p),
      Tendsto (fun n ↦ μ.descentDensity (n + 2)) atTop (𝓝 (1 - (p : ℝ))) := by
  rw [brownianPermutonLawMeas_def, ae_map_iff measurable_brownianSeparablePermuton.aemeasurable
    (Permuton.measurableSet_setOf_tendsto_descentDensity (1 - (p : ℝ)))]
  exact ae_tendsto_descentDensity_brownianSeparable p

/-- For distinct parameters `(p : ℝ) ≠ (q : ℝ)` in `[0, 1]`, the distributions of `μ^{rec}_p` and
`μ^{Br}_p` are mutually singular with those of `μ^{rec}_q` and `μ^{Br}_q`. -/
theorem mutuallySingular_rec_brownian_ne {p q : unitInterval} (hpq : (p : ℝ) ≠ (q : ℝ)) :
    (recPermutonLawMeas p).MutuallySingular (recPermutonLawMeas q) ∧
    (recPermutonLawMeas p).MutuallySingular (brownianPermutonLawMeas q) ∧
    (brownianPermutonLawMeas p).MutuallySingular (recPermutonLawMeas q) ∧
    (brownianPermutonLawMeas p).MutuallySingular (brownianPermutonLawMeas q) := by
  have hne : 1 - (p : ℝ) ≠ 1 - (q : ℝ) := fun h ↦ hpq (by linarith)
  exact ⟨Permuton.mutuallySingular_of_ae_tendsto_descentDensity
      (ae_tendsto_descentDensity_recPermutonLawMeas p)
      (ae_tendsto_descentDensity_recPermutonLawMeas q) hne,
    Permuton.mutuallySingular_of_ae_tendsto_descentDensity
      (ae_tendsto_descentDensity_recPermutonLawMeas p)
      (ae_tendsto_descentDensity_brownianPermutonLawMeas q) hne,
    Permuton.mutuallySingular_of_ae_tendsto_descentDensity
      (ae_tendsto_descentDensity_brownianPermutonLawMeas p)
      (ae_tendsto_descentDensity_recPermutonLawMeas q) hne,
    Permuton.mutuallySingular_of_ae_tendsto_descentDensity
      (ae_tendsto_descentDensity_brownianPermutonLawMeas p)
      (ae_tendsto_descentDensity_brownianPermutonLawMeas q) hne⟩

/-! ### 3. Borel Measurability of Corner Events -/

/-- For every closed set `K ⊆ ℝ × ℝ`, the event `{μ : Permuton | 0 < μ.toMeasure K}` is Borel
measurable. -/
theorem measurableSet_measure_closed_pos {K : Set (ℝ × ℝ)} (hK : IsClosed K) :
    MeasurableSet {μ : Permuton | 0 < μ.toMeasure K} := by
  have hclosed : ∀ c : ℝ≥0∞, IsClosed {μ : Permuton | c ≤ μ.toMeasure K} := fun c ↦ by
    refine IsSeqClosed.isClosed fun {μs} {μ} hmem hlim ↦ ?_
    have hlim' : Tendsto (fun n ↦ (μs n).toProbMeasure) atTop (𝓝 μ.toProbMeasure) :=
      (Permuton.isClosedEmbedding_toProbMeasure.continuous.tendsto μ).comp hlim
    have hupper := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim' hK
    have hlower : c ≤ atTop.limsup fun n ↦ ((μs n).toProbMeasure : Measure (ℝ × ℝ)) K := by
      calc c = atTop.limsup (fun _ : ℕ ↦ c) := (limsup_const c).symm
        _ ≤ atTop.limsup fun n ↦ ((μs n).toProbMeasure : Measure (ℝ × ℝ)) K :=
          Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ by
            rw [Permuton.toMeasure_toProbMeasure]
            exact hmem n)
    rw [Permuton.toMeasure_toProbMeasure] at hupper
    exact hlower.trans hupper
  have heq : {μ : Permuton | 0 < μ.toMeasure K} =
      ⋃ m : ℕ, {μ : Permuton | (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ μ.toMeasure K} := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hpos
      by_cases htop : μ.toMeasure K = ⊤
      · exact ⟨0, htop ▸ le_top⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hpos.ne' htop)
        refine ⟨m, ?_⟩
        rw [one_div] at hm
        have hle := ENNReal.ofReal_le_ofReal hm.le
        rwa [ENNReal.ofReal_toReal htop, ENNReal.ofReal_inv_of_pos (by positivity),
          ← Nat.cast_add_one, ENNReal.ofReal_natCast] at hle
    · rintro ⟨m, hm⟩
      exact lt_of_lt_of_le (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)) hm
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦ (hclosed _).measurableSet

/-- For every `ε : ℝ`, `bottomLeftCornerSet ε` is Borel measurable in `Permuton`. -/
theorem measurableSet_bottomLeftCornerSet (ε : ℝ) :
    MeasurableSet (bottomLeftCornerSet ε) := by
  have hset : bottomLeftCornerSet ε =
      {μ : Permuton | 0 < μ.toMeasure (Set.Icc 0 ε ×ˢ Set.Icc 0 ε)} := by
    ext μ; exact mem_bottomLeftCornerSet_iff
  rw [hset]
  exact measurableSet_measure_closed_pos (isClosed_Icc.prod isClosed_Icc)

/-- For every `ε : ℝ`, `topLeftCornerSet ε` is Borel measurable in `Permuton`. -/
theorem measurableSet_topLeftCornerSet (ε : ℝ) :
    MeasurableSet (topLeftCornerSet ε) := by
  have hset : topLeftCornerSet ε =
      {μ : Permuton | 0 < μ.toMeasure (Set.Icc 0 ε ×ˢ Set.Icc (1 - ε) 1)} := by
    ext μ; exact mem_topLeftCornerSet_iff
  rw [hset]
  exact measurableSet_measure_closed_pos (isClosed_Icc.prod isClosed_Icc)

/-! ### 4. Comparing Recursive and Brownian Permutons at the Same `p ∈ (0, 1)` -/

private lemma recPermuton_notMem_topLeft_of_goodEvent {u : ℕ → ℝ} {s : ℕ → Bool}
    (hu : u ∈ goodEvent) {ε : ℝ} (hε : 0 < ε) (hu1 : u 1 ∈ Set.Ioo ε (1 - ε))
    (hs1 : s 1 = true) : recPermuton u s ∉ topLeftCornerSet ε := by
  rw [mem_topLeftCornerSet_iff, toMeasure_recPermuton_of_goodEvent hu s, graphMeasure_def,
    Measure.map_apply (measurable_id'.prodMk (measurable_recPhi u s))
      (measurableSet_Icc.prod measurableSet_Icc)]
  have hemp : (fun x : ℝ ↦ (x, recPhi u s x)) ⁻¹'
      (Set.Icc (0 : ℝ) ε ×ˢ Set.Icc (1 - ε) 1) = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro ⟨hx0, hxε⟩ hlo _
    have hsub : {y : ℝ | recRel u s y x} ⊆ Set.Iic (u 1) := by
      intro y hy
      by_contra hnot
      rw [Set.mem_Iic, not_le] at hnot
      have hxy : x < y := lt_trans (hxε.trans_lt hu1.1) hnot
      have hu_mem : u 1 ∈ recInterval y x := by
        rw [recInterval_def, Set.mem_Ioc, min_eq_right hxy.le, max_eq_left hxy.le]
        exact ⟨hxε.trans_lt hu1.1, hnot.le⟩
      have hidx : recFirstIdx u y x = (1 : ℕ) :=
        le_antisymm (recFirstIdx_le_of_mem u le_rfl hu_mem) (one_le_recFirstIdx u y x)
      rcases (recRel_def u s y x).mp hy with ⟨_, _, n, hn, ⟨hyx, _⟩ | ⟨_, hsn⟩⟩
      · exact hxy.not_gt hyx
      · have hn1 : n = 1 := ENat.natCast_inj.mp (hn.symm.trans hidx)
        subst hn1
        exact Bool.noConfusion (hs1.symm.trans hsn)
    have hphi_le : recPhi u s x ≤ u 1 := by
      rw [recPhi_def, orderLevelFun_def]
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans_eq ?_
      exact measureReal_Iic_unitUniformMeasure_of_mem_Icc
        ⟨(hε.trans hu1.1).le, (hu1.2.trans (sub_lt_self 1 hε)).le⟩
    linarith [hu1.2]
  rw [hemp, measure_empty]
  exact lt_irrefl 0

private lemma recPermuton_notMem_bottomLeft_of_goodEvent {u : ℕ → ℝ} {s : ℕ → Bool}
    (hu : u ∈ goodEvent) {ε : ℝ} (hε : 0 < ε) (hu1 : u 1 ∈ Set.Ioo ε (1 - ε))
    (hs1 : s 1 = false) : recPermuton u s ∉ bottomLeftCornerSet ε := by
  rw [mem_bottomLeftCornerSet_iff, toMeasure_recPermuton_of_goodEvent hu s, graphMeasure_def,
    Measure.map_apply (measurable_id'.prodMk (measurable_recPhi u s))
      (measurableSet_Icc.prod measurableSet_Icc)]
  have hemp : (fun x : ℝ ↦ (x, recPhi u s x)) ⁻¹'
      (Set.Icc (0 : ℝ) ε ×ˢ Set.Icc (0 : ℝ) ε) = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro ⟨hx0, hxε⟩ _ hphi
    have hu_mem_Icc : u 1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hε.trans hu1.1).le, (hu1.2.trans (sub_lt_self 1 hε)).le⟩
    have hx_mem_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, (hxε.trans hu1.1.le).trans hu_mem_Icc.2⟩
    have hsub : Set.Icc (u 1) 1 ⊆ {y : ℝ | recRel u s y x} := by
      intro y hy
      have hxy : x < y := lt_of_lt_of_le (hxε.trans_lt hu1.1) hy.1
      have hum : u 1 ∈ recInterval y x := by
        rw [recInterval_def, Set.mem_Ioc, min_eq_right hxy.le, max_eq_left hxy.le]
        exact ⟨hxε.trans_lt hu1.1, hy.1⟩
      have hidx : recFirstIdx u y x = (1 : ℕ) :=
        le_antisymm (recFirstIdx_le_of_mem u le_rfl hum) (one_le_recFirstIdx u y x)
      exact (recRel_def u s y x).mpr
        ⟨⟨hu_mem_Icc.1.trans hy.1, hy.2⟩, hx_mem_Icc, 1, hidx, Or.inr ⟨hxy, hs1⟩⟩
    have hmeas_Icc : unitUniformMeasure.real (Set.Icc (u 1) 1) = 1 - u 1 := by
      rw [measureReal_def, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc hu_mem_Icc.1 le_rfl), Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hu_mem_Icc.2)]
    have hle : 1 - u 1 ≤ recPhi u s x := by
      rw [← hmeas_Icc, recPhi_def, orderLevelFun_def]
      exact measureReal_mono hsub (measure_ne_top _ _)
    linarith [hu1.2]
  rw [hemp, measure_empty]
  exact lt_irrefl 0

/-- For every `p : unitInterval` and `ε > 0`,
`P(μ^{rec}_p ∈ BL_ε ∩ TL_ε) ≤ ENNReal.ofReal (2 * ε)`. -/
theorem measure_corners_recursive_le (p : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    recPermutonLawMeas p (bottomLeftCornerSet ε ∩ topLeftCornerSet ε) ≤ ENNReal.ofReal (2 * ε) := by
  have hmeas_inter : MeasurableSet (bottomLeftCornerSet ε ∩ topLeftCornerSet ε) :=
    (measurableSet_bottomLeftCornerSet ε).inter (measurableSet_topLeftCornerSet ε)
  rw [recPermutonLawMeas_def, Measure.map_apply measurable_recPermuton hmeas_inter]
  have hsub :
      (fun ω : ΩSeq ↦ recPermuton ω.1 ω.2) ⁻¹' (bottomLeftCornerSet ε ∩ topLeftCornerSet ε) ⊆
        {ω : ΩSeq | ω.1 ∉ goodEvent} ∪ {ω : ΩSeq | ω.1 1 ∉ Set.Ioo ε (1 - ε)} := by
    intro ω hω
    by_cases hu : ω.1 ∈ goodEvent
    · refine Or.inr fun hu1 ↦ ?_
      cases hs1 : ω.2 1
      · exact recPermuton_notMem_bottomLeft_of_goodEvent hu hε hu1 hs1 hω.1
      · exact recPermuton_notMem_topLeft_of_goodEvent hu hε hu1 hs1 hω.2
    · exact Or.inl hu
  have hnull : recProbMeasure p {ω : ΩSeq | ω.1 ∉ goodEvent} = 0 := ae_iff.mp (ae_goodEvent p)
  have hm_eval : Measurable (fun ω : ΩSeq ↦ ω.1 1) :=
    (measurable_pi_apply 1).comp measurable_fst
  have hmap_u1 : (recProbMeasure p).map (fun ω : ΩSeq ↦ ω.1 1) = unitUniformMeasure := by
    rw [show (fun ω : ΩSeq ↦ ω.1 1) = (fun u : ℕ → ℝ ↦ u 1) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply 1) measurable_fst, map_fst_recProbMeasure p,
      Measure.infinitePi_map_eval]
  have hu_le : unitUniformMeasure (Set.Ioo ε (1 - ε))ᶜ ≤ ENNReal.ofReal (2 * ε) := by
    rw [unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ioo.compl]
    have hcov : (Set.Ioo ε (1 - ε))ᶜ ∩ Set.Icc (0 : ℝ) 1 ⊆
        Set.Icc (0 : ℝ) ε ∪ Set.Icc (1 - ε) 1 := by
      rintro x ⟨hxnot, hx0, hx1⟩
      by_cases hxe : x ≤ ε
      · exact Or.inl ⟨hx0, hxe⟩
      · refine Or.inr ⟨?_, hx1⟩
        rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hxnot
        exact hxnot.resolve_left (not_le.mpr (not_le.mp hxe))
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    rw [Real.volume_Icc, Real.volume_Icc, sub_zero, sub_sub_cancel,
      ← ENNReal.ofReal_add hε.le hε.le, ← two_mul]
  calc recProbMeasure p
        ((fun ω : ΩSeq ↦ recPermuton ω.1 ω.2) ⁻¹' (bottomLeftCornerSet ε ∩ topLeftCornerSet ε))
      ≤ recProbMeasure p ({ω : ΩSeq | ω.1 ∉ goodEvent} ∪
          {ω : ΩSeq | ω.1 1 ∉ Set.Ioo ε (1 - ε)}) := measure_mono hsub
    _ ≤ recProbMeasure p {ω : ΩSeq | ω.1 ∉ goodEvent} +
          recProbMeasure p {ω : ΩSeq | ω.1 1 ∉ Set.Ioo ε (1 - ε)} := measure_union_le _ _
    _ = recProbMeasure p ((fun ω : ΩSeq ↦ ω.1 1) ⁻¹' (Set.Ioo ε (1 - ε))ᶜ) := by
        rw [hnull, zero_add]; rfl
    _ = unitUniformMeasure (Set.Ioo ε (1 - ε))ᶜ := by
        rw [← hmap_u1, Measure.map_apply hm_eval measurableSet_Ioo.compl]
    _ ≤ ENNReal.ofReal (2 * ε) := hu_le

/-- Real-valued bound `P(μ^{rec}_p ∈ BL_ε ∩ TL_ε) ≤ 2 * ε` for `ε > 0`. -/
theorem measureReal_corners_recursive_le (p : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    (recPermutonLawMeas p).real (bottomLeftCornerSet ε ∩ topLeftCornerSet ε) ≤ 2 * ε :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (measure_corners_recursive_le p hε)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Almost surely under `brownianSeparableProductMeasure p` (`0 < p < 1`),
`brownianSeparablePermuton` assigns positive mass to both `[0, ε]^2` and `[0, ε] × [1 - ε, 1]`. -/
theorem ae_corners_brownian (p : unitInterval) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂(brownianSeparableProductMeasure p),
      brownianSeparablePermuton ω.1 ω.2 ∈ bottomLeftCornerSet ε ∧
        brownianSeparablePermuton ω.1 ω.2 ∈ topLeftCornerSet ε :=
  (ae_pos_BL_and_TL_brownianSeparablePermuton hp₀ hp₁ hε).mono fun _ h ↦
    ⟨mem_bottomLeftCornerSet_iff.mpr h.1, mem_topLeftCornerSet_iff.mpr h.2⟩

/-- Almost surely under `brownianPermutonLawMeas p` (`0 < p < 1`), a sample lies in
`BL_ε ∩ TL_ε`. -/
theorem ae_corners_brownianPermutonLawMeas (p : unitInterval) (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ μ ∂(brownianPermutonLawMeas p), μ ∈ bottomLeftCornerSet ε ∩ topLeftCornerSet ε := by
  have hp : MeasurableSet {μ : Permuton | μ ∈ bottomLeftCornerSet ε ∩ topLeftCornerSet ε} :=
    (measurableSet_bottomLeftCornerSet ε).inter (measurableSet_topLeftCornerSet ε)
  rw [brownianPermutonLawMeas_def, ae_map_iff measurable_brownianSeparablePermuton.aemeasurable hp]
  exact (ae_corners_brownian p hp₀ hp₁ hε).mono fun _ h ↦ h

/-- For `0 < p < 1` and `ε > 0`, `brownianPermutonLawMeas p` gives probability `1` to `BL_ε`,
`TL_ε`, and `BL_ε ∩ TL_ε`. -/
theorem measure_corners_brownian (p : unitInterval) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    brownianPermutonLawMeas p (bottomLeftCornerSet ε) = 1 ∧
    brownianPermutonLawMeas p (topLeftCornerSet ε) = 1 ∧
    brownianPermutonLawMeas p (bottomLeftCornerSet ε ∩ topLeftCornerSet ε) = 1 := by
  have hae := ae_corners_brownianPermutonLawMeas p hp₀ hp₁ hε
  have hcompl : ∀ {A : Set Permuton}, MeasurableSet A →
      (∀ᵐ μ ∂(brownianPermutonLawMeas p), μ ∈ A) → brownianPermutonLawMeas p A = 1 :=
    fun {A} hA h ↦ by
      have h0 : brownianPermutonLawMeas p Aᶜ = 0 := ae_iff.mp h
      have hsum := measure_add_measure_compl hA (μ := brownianPermutonLawMeas p)
      rw [h0, add_zero, measure_univ] at hsum
      exact hsum
  exact ⟨hcompl (measurableSet_bottomLeftCornerSet ε) (hae.mono fun _ h ↦ h.1),
    hcompl (measurableSet_topLeftCornerSet ε) (hae.mono fun _ h ↦ h.2),
    hcompl ((measurableSet_bottomLeftCornerSet ε).inter (measurableSet_topLeftCornerSet ε)) hae⟩

/-- For every `p ∈ (0, 1)`, the distributions of the recursive separable permuton `μ^{rec}_p` and
the Brownian separable permuton `μ^{Br}_p` are mutually singular. -/
theorem mutuallySingular_rec_brownian_same (p : unitInterval) (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) :
    (recPermutonLawMeas p).MutuallySingular (brownianPermutonLawMeas p) := by
  let E : Set Permuton :=
    ⋂ n : ℕ, bottomLeftCornerSet (1 / (n + 1 : ℝ)) ∩ topLeftCornerSet (1 / (n + 1 : ℝ))
  have hE_meas : MeasurableSet E := MeasurableSet.iInter fun n ↦
    (measurableSet_bottomLeftCornerSet _).inter (measurableSet_topLeftCornerSet _)
  have hrec_le : ∀ n : ℕ, recPermutonLawMeas p E ≤ ENNReal.ofReal (2 * (1 / (n + 1 : ℝ))) :=
    fun n ↦ (measure_mono (Set.iInter_subset _ n)).trans
      (measure_corners_recursive_le p (by positivity))
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * (1 / (n + 1 : ℝ)))) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
      simpa only [one_div, mul_zero, Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have hrec_zero : recPermutonLawMeas p E = 0 :=
    le_antisymm (ge_of_tendsto htend (Eventually.of_forall hrec_le)) bot_le
  have hbr_zero : brownianPermutonLawMeas p Eᶜ = 0 := by
    rw [show Eᶜ = ⋃ n : ℕ, (bottomLeftCornerSet (1 / (n + 1 : ℝ)) ∩
        topLeftCornerSet (1 / (n + 1 : ℝ)))ᶜ from Set.compl_iInter _]
    refine measure_iUnion_null fun n ↦ ?_
    exact ae_iff.mp (ae_corners_brownianPermutonLawMeas p hp₀ hp₁ (by positivity))
  exact ⟨E, hE_meas, hrec_zero, hbr_zero⟩

/-- For distinct parameters `p ≠ q` in `(0, 1)`, the four permuton distributions `μ^{rec}_p`,
`μ^{rec}_q`, `μ^{Br}_p`, and `μ^{Br}_q` are pairwise mutually singular. -/
theorem prop_singularity {p q : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) (hpq : (p : ℝ) ≠ (q : ℝ)) :
    (recPermutonLawMeas p).MutuallySingular (recPermutonLawMeas q) ∧
    (recPermutonLawMeas p).MutuallySingular (brownianPermutonLawMeas p) ∧
    (recPermutonLawMeas p).MutuallySingular (brownianPermutonLawMeas q) ∧
    (recPermutonLawMeas q).MutuallySingular (brownianPermutonLawMeas p) ∧
    (recPermutonLawMeas q).MutuallySingular (brownianPermutonLawMeas q) ∧
    (brownianPermutonLawMeas p).MutuallySingular (brownianPermutonLawMeas q) := by
  obtain ⟨h1, h2, h3, h4⟩ := mutuallySingular_rec_brownian_ne hpq
  exact ⟨h1, mutuallySingular_rec_brownian_same p hp₀ hp₁, h2, h3.symm,
    mutuallySingular_rec_brownian_same q hq₀ hq₁, h4⟩

end Papers.arxiv_2306_04278
