module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.InfinitelyDivisible
public import Papers.arxiv_2305_18634.AlphaStarCgf
public import Papers.arxiv_2305_18634.Defs
public import Papers.arxiv_2305_18634.MomentsAndSelfDecomp

import PaperLib.Probability.LevyProcess.ConvSemigroup
import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
import PaperLib.Probability.LevyProcess.RealExponentialMoments
import PaperLib.Probability.Moments.Cumulant
import TauCeti.Probability.Distributions.CompoundPoisson.Moments

/-!
# Sato Proposition 25.4 Moment Characterization for $L_\alpha$ and $L^*_\alpha$

Formalization of Sato Proposition 25.4 moment finiteness equivalences for infinitely divisible
distributions, $L_\alpha$, and $L^*_\alpha(\nu, \gamma)$ from Section 2
(`\label{sec: alpha times SD}`) of Grabchak and Zhang (`arXiv:2305.18634`) using standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2305.18634».lintegral_rpow_norm_infDivDist_lt_top_iff`:
  Sato Proposition 25.4 for $\mathrm{ID}(A, M, b)$.
- `Papers.«arxiv-2305.18634».lintegral_rpow_norm_isAlphaSelfDecomposable_lt_top_iff`:
  moment finiteness equivalence for $L_\alpha$ in terms of the BDLM $\nu$.
- `Papers.«arxiv-2305.18634».lintegral_rpow_norm_alphaStarLaw_lt_top_iff`:
  moment finiteness equivalence for $L^*_\alpha(\nu, \gamma)$ in terms of $\nu$.

## Source correspondence

- `GrabchakZhangArXiv.tex` lines 139–143 (Sato Proposition 25.4 moment characterization).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2305_18634

public section

/-- Characterization of `Integrable (fun x ↦ ‖x‖ ^ p) μ` via finiteness of the Lebesgue integral
of `ENNReal.ofReal (‖x‖ ^ p)` for `0 < p`. -/
theorem integrable_rpow_norm_iff_lintegral_lt_top {d : ℕ} (μ : Measure (Vec d))
    {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : Vec d ↦ ‖x‖ ^ p) μ ↔
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂μ) < ∞ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨by fun_prop, ?_⟩⟩
  · refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) h.2
    rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  · simpa only [HasFiniteIntegral,
      Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using h

/-- Characterization of `MemLp id (ENNReal.ofReal p) μ` via finiteness of the Lebesgue integral
of `ENNReal.ofReal (‖x‖ ^ p)` for `0 < p`. -/
theorem memLp_ofReal_iff_lintegral_lt_top {d : ℕ} (μ : Measure (Vec d))
    {p : ℝ} (hp : 0 < p) :
    MemLp (id : Vec d → Vec d) (ENNReal.ofReal p) μ ↔
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂μ) < ∞ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← integrable_norm_rpow_iff aestronglyMeasurable_id hp0 hp_top,
    ENNReal.toReal_ofReal hp.le]
  simpa only [id_eq] using integrable_rpow_norm_iff_lintegral_lt_top μ hp

private lemma lintegral_rpow_norm_smallJump_lt_top {d : ℕ}
    (τ : ProbabilityTheory.LevyTriplet d) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x : Vec d, ENNReal.ofReal (‖x‖ ^ p) ∂
      (ProbabilityTheory.levyKhintchineSemigroup (τ.smallJump 1) 1)) < ∞ := by
  let μs := ProbabilityTheory.levyKhintchineSemigroup (τ.smallJump 1) 1
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : (∫⁻ x : Vec 0, ENNReal.ofReal (‖x‖ ^ p) ∂μs) = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.zero_apply]
      rw [Subsingleton.elim x 0, norm_zero, Real.zero_rpow hp.ne', ENNReal.ofReal_zero]
    rw [hzero]
    exact ENNReal.zero_lt_top
  · have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hcoord : ∀ (i : Fin d) (m : ℕ), Integrable (fun x : Vec d ↦ (x i) ^ (2 * m)) μs := by
      intro i m
      let L : Vec d →ₗ[ℝ] Vec 1 :=
        { toFun := fun x ↦ ProbabilityTheory.realEquivEuc1 (x i)
          map_add' := fun x y ↦ by simp [map_add]
          map_smul' := fun r x ↦ by
            change ProbabilityTheory.realEquivEuc1 (r • x i) =
              r • ProbabilityTheory.realEquivEuc1 (x i)
            rw [map_smul] }
      let σ := (τ.smallJump 1).mapLinear L
      let ρ := ProbabilityTheory.RealLevyTriplet.ofLevyTriplet σ
      have hL_cont : Continuous L :=
        ProbabilityTheory.realEquivEuc1.continuous.comp (PiLp.continuous_apply 2 _ i)
      have hmap_eq : ProbabilityTheory.realLevyMeasure ρ = μs.map (fun x : Vec d ↦ x i) := by
        rw [ProbabilityTheory.realLevyMeasure_def,
          ProbabilityTheory.RealLevyTriplet.toLevyTriplet_ofLevyTriplet,
          ← ProbabilityTheory.levyKhintchineSemigroup_map_linearMap,
          Measure.map_map ProbabilityTheory.realEquivEuc1.symm.continuous.measurable
            hL_cont.measurable]
        congr 1
      have hbig0 : ρ.levyMeasure {r : ℝ | 1 < |r|} = 0 := by
        have hS : MeasurableSet {r : ℝ | 1 < |r|} :=
          measurableSet_lt measurable_const continuous_abs.measurable
        have hle1 : ρ.levyMeasure {r : ℝ | 1 < |r|} ≤
            ProbabilityTheory.smallJumpMeasure τ.levyMeasure 1 {x : Vec d | 1 < ‖x‖} := by
          rw [ProbabilityTheory.RealLevyTriplet.ofLevyTriplet_levyMeasure,
            ProbabilityTheory.LevyTriplet.mapLinear_levyMeasure,
            ProbabilityTheory.LevyTriplet.smallJump_levyMeasure,
            Measure.map_apply ProbabilityTheory.realEquivEuc1.symm.continuous.measurable hS]
          refine (Measure.restrict_apply_le _ _).trans ?_
          rw [Measure.map_apply hL_cont.measurable
            (ProbabilityTheory.realEquivEuc1.symm.continuous.measurable hS)]
          refine measure_mono fun x hx ↦ ?_
          have hxi : 1 < |x i| := by simpa [L] using hx
          exact lt_of_lt_of_le hxi (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
        have hsmall0 :
            ProbabilityTheory.smallJumpMeasure τ.levyMeasure 1 {x : Vec d | 1 < ‖x‖} = 0 := by
          by_cases hfin : τ.levyMeasure Set.univ < ⊤
          · simp [ProbabilityTheory.smallJumpMeasure_of_lt_top hfin]
          · rw [ProbabilityTheory.smallJumpMeasure_of_eq_top (top_unique (not_lt.mp hfin)),
              Measure.restrict_apply (measurableSet_lt measurable_const measurable_norm)]
            have hemp : {x : Vec d | 1 < ‖x‖} ∩ {z : Vec d | ‖z‖ < 1} = ∅ := by
              ext x
              exact ⟨fun ⟨(h1 : 1 < ‖x‖), (h2 : ‖x‖ < 1)⟩ ↦ absurd h1 (not_lt.mpr h2.le),
                False.elim⟩
            simp [hemp]
        exact le_antisymm (hle1.trans_eq hsmall0) bot_le
      have hint_exp : ∀ q : ℝ, q ∈ integrableExpSet id (ProbabilityTheory.realLevyMeasure ρ) := by
        intro q
        simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq,
          ProbabilityTheory.integrable_exp_mul_realLevyMeasure_iff]
        rw [IntegrableOn, Measure.restrict_eq_zero.mpr hbig0]
        exact integrable_zero_measure
      have hzero_int :
          (0 : ℝ) ∈ interior (integrableExpSet id (ProbabilityTheory.realLevyMeasure ρ)) := by
        rw [eq_univ_of_forall hint_exp, interior_univ]
        trivial
      have hpow := ProbabilityTheory.integrable_pow_of_zero_mem_interior_integrableExpSet
        hzero_int (2 * m)
      rw [hmap_eq] at hpow
      exact (integrable_map_measure (continuous_pow (2 * m)).aestronglyMeasurable
        (PiLp.continuous_apply 2 _ i).aemeasurable).mp hpow
    let m : ℕ := Nat.ceil (p / 2) + 1
    have hp_le : p ≤ ((2 * m : ℕ) : ℝ) := by
      have hceil : p / 2 ≤ (Nat.ceil (p / 2) : ℝ) := Nat.le_ceil (p / 2)
      dsimp only [m]
      push_cast
      linarith
    have hsum_int : Integrable (fun x : Vec d ↦ ∑ i : Fin d, (x i) ^ (2 * m)) μs := by
      have heq : (fun x : Vec d ↦ ∑ i : Fin d, (x i) ^ (2 * m)) =
          ∑ i : Fin d, (fun x : Vec d ↦ (x i) ^ (2 * m)) := by ext x; simp
      rw [heq]
      exact Finset.sum_induction _ (fun g ↦ Integrable g μs)
        (fun _ _ ha hb ↦ ha.add hb) (integrable_zero _ _ _) (fun i _ ↦ hcoord i m)
    have hint_rhs :
        Integrable (fun x : Vec d ↦ (1 : ℝ) + (d : ℝ) ^ m * ∑ i : Fin d, (x i) ^ (2 * m)) μs :=
      (integrable_const (1 : ℝ)).add (hsum_int.const_mul ((d : ℝ) ^ m))
    have hbound : ∀ x : Vec d, ‖x‖ ^ p ≤ 1 + (d : ℝ) ^ m * ∑ i : Fin d, (x i) ^ (2 * m) := by
      intro x
      rcases le_total ‖x‖ 1 with hx | hx
      · refine (Real.rpow_le_one (norm_nonneg x) hx hp.le).trans (le_add_of_nonneg_right ?_)
        exact mul_nonneg (pow_nonneg (Nat.cast_nonneg d) _)
          (Finset.sum_nonneg fun i _ ↦ by rw [mul_comm, pow_mul]; exact sq_nonneg _)
      · have h1 : ‖x‖ ^ p ≤ ‖x‖ ^ ((2 * m : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx hp_le
        rw [Real.rpow_natCast] at h1
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
          (fun i : Fin d ↦ (x i) ^ 2) Finset.univ_nonempty
        have hsq : ‖x‖ ^ 2 ≤ (d : ℝ) * (x i₀) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ i : Fin d, ‖x i‖ ^ 2
              = ∑ i : Fin d, (x i) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
            _ ≤ ∑ _ : Fin d, (x i₀) ^ 2 := Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)
            _ = (d : ℝ) * (x i₀) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        have hpow_le : ‖x‖ ^ (2 * m) ≤ (d : ℝ) ^ m * ∑ i : Fin d, (x i) ^ (2 * m) := by
          calc ‖x‖ ^ (2 * m)
              = (‖x‖ ^ 2) ^ m := by rw [pow_mul]
            _ ≤ ((d : ℝ) * (x i₀) ^ 2) ^ m := pow_le_pow_left₀ (sq_nonneg _) hsq m
            _ = (d : ℝ) ^ m * (x i₀) ^ (2 * m) := by rw [mul_pow, ← pow_mul]
            _ ≤ (d : ℝ) ^ m * ∑ i : Fin d, (x i) ^ (2 * m) :=
                mul_le_mul_of_nonneg_left (Finset.single_le_sum
                  (f := fun i : Fin d ↦ (x i) ^ (2 * m))
                  (fun i _ ↦ by rw [mul_comm, pow_mul]; exact sq_nonneg _)
                  (Finset.mem_univ i₀)) (pow_nonneg (Nat.cast_nonneg d) _)
        exact h1.trans (hpow_le.trans (le_add_of_nonneg_left zero_le_one))
    rw [← integrable_rpow_norm_iff_lintegral_lt_top μs hp]
    refine hint_rhs.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    exact hbound x

private lemma lintegral_rpow_norm_bigJump_lt_top_iff {d : ℕ} (M : Measure (Vec d))
    (hM : ProbabilityTheory.IsLevyMeasure M) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂(ProbabilityTheory.bigJumpMeasure M 1)) < ∞ ↔
      (∫⁻ x in {x : Vec d | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ p) ∂M) < ∞ := by
  have hm_le : MeasurableSet {x : Vec d | ‖x‖ ≤ 1} :=
    measurableSet_le measurable_norm measurable_const
  have hm_gt : MeasurableSet {x : Vec d | 1 < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hm_eq : MeasurableSet {x : Vec d | ‖x‖ = 1} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  by_cases hfin : M Set.univ < ⊤
  · rw [ProbabilityTheory.bigJumpMeasure_of_lt_top hfin]
    have hsplit : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂M) =
        (∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖ ^ p) ∂M) +
          (∫⁻ x in {x : Vec d | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ p) ∂M) := by
      rw [← lintegral_union hm_gt
        (Set.disjoint_left.mpr fun _ (h1 : ‖_‖ ≤ 1) (h2 : 1 < ‖_‖) ↦ not_lt_of_ge h1 h2)]
      have hu : {x : Vec d | ‖x‖ ≤ 1} ∪ {x : Vec d | 1 < ‖x‖} = Set.univ := by
        ext x; simp [le_or_gt]
      rw [hu, setLIntegral_univ]
    have hle1_fin : (∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖ ^ p) ∂M) < ∞ := by
      calc ∫⁻ x in {x : Vec d | ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖ ^ p) ∂M
          ≤ ∫⁻ _ in {x : Vec d | ‖x‖ ≤ 1}, (1 : ℝ≥0∞) ∂M :=
            setLIntegral_mono' hm_le fun _ hx ↦
              ENNReal.ofReal_le_one.mpr (Real.rpow_le_one (norm_nonneg _) hx hp.le)
        _ = M {x : Vec d | ‖x‖ ≤ 1} := setLIntegral_one _
        _ ≤ M Set.univ := measure_mono (subset_univ _)
        _ < ∞ := hfin
    rw [hsplit, ENNReal.add_lt_top, and_iff_right hle1_fin]
  · rw [ProbabilityTheory.bigJumpMeasure_of_eq_top (top_unique (not_lt.mp hfin))]
    have hu : {x : Vec d | 1 ≤ ‖x‖} = {x : Vec d | ‖x‖ = 1} ∪ {x : Vec d | 1 < ‖x‖} := by
      ext x; simp [le_iff_eq_or_lt, eq_comm]
    have hsplit : (∫⁻ x in {x : Vec d | 1 ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ p) ∂M) =
        (∫⁻ x in {x : Vec d | ‖x‖ = 1}, ENNReal.ofReal (‖x‖ ^ p) ∂M) +
          (∫⁻ x in {x : Vec d | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ p) ∂M) := by
      rw [hu, lintegral_union hm_gt
        (Set.disjoint_left.mpr fun _ (h1 : ‖_‖ = 1) (h2 : 1 < ‖_‖) ↦ ne_of_lt h2 h1.symm)]
    have h1_fin : (∫⁻ x in {x : Vec d | ‖x‖ = 1}, ENNReal.ofReal (‖x‖ ^ p) ∂M) < ∞ := by
      have _ := hM.isFiniteMeasure_restrict_norm_ge zero_lt_one
      calc ∫⁻ x in {x : Vec d | ‖x‖ = 1}, ENNReal.ofReal (‖x‖ ^ p) ∂M
          = ∫⁻ _ in {x : Vec d | ‖x‖ = 1}, (1 : ℝ≥0∞) ∂M :=
            setLIntegral_congr_fun hm_eq fun x (hx : ‖x‖ = 1) ↦ by
              rw [hx, Real.one_rpow, ENNReal.ofReal_one]
        _ = M {x : Vec d | ‖x‖ = 1} := setLIntegral_one _
        _ ≤ M {x : Vec d | 1 ≤ ‖x‖} :=
            measure_mono fun _ (hx : ‖_‖ = 1) ↦ show 1 ≤ ‖_‖ from hx.symm.le
        _ < ∞ := by
            have := measure_lt_top (M.restrict {x : Vec d | 1 ≤ ‖x‖}) Set.univ
            simpa using this
    rw [hsplit, ENNReal.add_lt_top, and_iff_right h1_fin]

private lemma lintegral_rpow_norm_compoundPoissonSemigroup_lt_top_iff {d : ℕ}
    (M : Measure (Vec d)) (hM : ProbabilityTheory.IsLevyMeasure M) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂
      (ProbabilityTheory.compoundPoissonSemigroup (ProbabilityTheory.bigJumpMeasure M 1) 1)) < ∞ ↔
      (∫⁻ x in {x : Vec d | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ p) ∂M) < ∞ := by
  let B := ProbabilityTheory.bigJumpMeasure M 1
  have hB_fin : IsFiniteMeasure B :=
    ProbabilityTheory.isFiniteMeasure_bigJumpMeasure hM zero_lt_one
  rw [← lintegral_rpow_norm_bigJump_lt_top_iff M hM hp]
  by_cases hBz : B = 0
  · change (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂
        (ProbabilityTheory.compoundPoissonSemigroup B 1)) < ∞ ↔
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂B) < ∞
    rw [hBz, ProbabilityTheory.compoundPoissonSemigroup_zero_measure]
    simp
  · have hBuniv0 : B Set.univ ≠ 0 := Measure.measure_univ_eq_zero.not.mpr hBz
    have hB0 : (B Set.univ).toNNReal ≠ 0 := by
      intro h
      apply hBuniv0
      rw [← ENNReal.coe_toNNReal (measure_lt_top B Set.univ).ne, h]
      rfl
    have _ : IsProbabilityMeasure (ProbabilityTheory.cond B Set.univ) :=
      ProbabilityTheory.cond_isProbabilityMeasure_of_finite hBuniv0 (measure_lt_top B Set.univ).ne
    have hcp : MemLp (id : Vec d → Vec d) (ENNReal.ofReal p)
        (ProbabilityTheory.compoundPoissonSemigroup B 1) ↔
        MemLp (id : Vec d → Vec d) (ENNReal.ofReal p) (ProbabilityTheory.cond B Set.univ) := by
      rw [ProbabilityTheory.compoundPoissonSemigroup_def, mul_one,
        TauCeti.Probability.memLp_id_compoundPoissonMeasure_iff]
      all_goals first
        | exact ENNReal.ofReal_ne_top
        | exact hB0
    rw [← memLp_ofReal_iff_lintegral_lt_top _ hp, hcp, memLp_ofReal_iff_lintegral_lt_top _ hp]
    have hcond : ProbabilityTheory.cond B Set.univ = (B Set.univ)⁻¹ • B := by
      simp [ProbabilityTheory.cond]
    rw [hcond, lintegral_smul_measure]
    have hinv0 : (B Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_lt_top B Set.univ).ne
    have hinv_top : (B Set.univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hBuniv0
    constructor
    · intro hlt
      by_contra hge
      have htop : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂B) = ⊤ := top_unique (not_lt.mp hge)
      rw [htop, smul_eq_mul, ENNReal.mul_top hinv0] at hlt
      exact absurd hlt (lt_irrefl ⊤)
    · exact fun h ↦ ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hinv_top) h

private lemma lintegral_rpow_norm_conv_lt_top_iff {d : ℕ} (μ₁ μ₂ : Measure (Vec d))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {p : ℝ} (hp : 0 < p)
    (hμ₂ : (∫⁻ y, ENNReal.ofReal (‖y‖ ^ p) ∂μ₂) < ∞) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ p) ∂(μ₁ ∗ μ₂)) < ∞ ↔
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂μ₁) < ∞ := by
  have hm : Measurable (fun x : Vec d ↦ ENNReal.ofReal (‖x‖ ^ p)) :=
    ENNReal.measurable_ofReal.comp (measurable_norm.pow_const p)
  have hadd_le : ∀ x y : Vec d,
      ENNReal.ofReal (‖x + y‖ ^ p) ≤
        ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (‖x‖ ^ p) + ENNReal.ofReal (‖y‖ ^ p)) := by
    intro x y
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : ‖x + y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
      calc ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
        _ ≤ max ‖x‖ ‖y‖ + max ‖x‖ ‖y‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max ‖x‖ ‖y‖ := by ring
    calc ‖x + y‖ ^ p
        ≤ (2 * max ‖x‖ ‖y‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) h1 hp.le
      _ = 2 ^ p * (max ‖x‖ ‖y‖) ^ p :=
          Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg _))
      _ ≤ 2 ^ p * (‖x‖ ^ p + ‖y‖ ^ p) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total ‖x‖ ‖y‖ with hxy | hxy
          · rw [max_eq_right hxy]
            exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
          · rw [max_eq_left hxy]
            exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  have hc2 : ENNReal.ofReal (2 ^ p) ≠ ⊤ := ENNReal.ofReal_ne_top
  constructor
  · intro hconv
    rw [Measure.conv_comm, Measure.lintegral_conv hm] at hconv
    have hae : ∀ᵐ y ∂μ₂, (∫⁻ x, ENNReal.ofReal (‖y + x‖ ^ p) ∂μ₁) < ∞ :=
      ae_lt_top ((hm.comp (measurable_fst.add measurable_snd)).lintegral_prod_right') hconv.ne
    obtain ⟨y₀, hy₀⟩ := hae.exists
    calc ∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂μ₁
        = ∫⁻ x, ENNReal.ofReal (‖(y₀ + x) + (-y₀)‖ ^ p) ∂μ₁ := by
          refine lintegral_congr fun x ↦ by simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (2 ^ p) *
            (ENNReal.ofReal (‖y₀ + x‖ ^ p) + ENNReal.ofReal (‖-y₀‖ ^ p)) ∂μ₁ :=
          lintegral_mono fun x ↦ hadd_le (y₀ + x) (-y₀)
      _ = ENNReal.ofReal (2 ^ p) *
            ((∫⁻ x, ENNReal.ofReal (‖y₀ + x‖ ^ p) ∂μ₁) + ENNReal.ofReal (‖y₀‖ ^ p)) := by
          rw [lintegral_const_mul' _ _ hc2]
          congr 1
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
            norm_neg]
      _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc2)
          (ENNReal.add_lt_top.mpr ⟨hy₀, ENNReal.ofReal_lt_top⟩)
  · intro hμ₁
    rw [Measure.lintegral_conv hm]
    have hc1 : ∀ x : Vec d,
        (∫⁻ y, ENNReal.ofReal (2 ^ p) *
          (ENNReal.ofReal (‖x‖ ^ p) + ENNReal.ofReal (‖y‖ ^ p)) ∂μ₂) =
        ENNReal.ofReal (2 ^ p) *
          (ENNReal.ofReal (‖x‖ ^ p) + ∫⁻ y, ENNReal.ofReal (‖y‖ ^ p) ∂μ₂) := by
      intro x
      rw [lintegral_const_mul' _ _ hc2,
        lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖x + y‖ ^ p) ∂μ₂ ∂μ₁
        ≤ ∫⁻ x, ENNReal.ofReal (2 ^ p) *
            (ENNReal.ofReal (‖x‖ ^ p) + ∫⁻ y, ENNReal.ofReal (‖y‖ ^ p) ∂μ₂) ∂μ₁ := by
          refine lintegral_mono fun x ↦ ?_
          rw [← hc1 x]
          exact lintegral_mono fun y ↦ hadd_le x y
      _ = ENNReal.ofReal (2 ^ p) *
            ((∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂μ₁) + ∫⁻ y, ENNReal.ofReal (‖y‖ ^ p) ∂μ₂) := by
          rw [lintegral_const_mul' _ _ hc2]
          congr 1
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc2) (ENNReal.add_lt_top.mpr ⟨hμ₁, hμ₂⟩)

/-- **Sato Proposition 25.4** (`GrabchakZhangArXiv.tex` lines 139–143):
an infinitely divisible distribution $\mathrm{ID}(A, M, b)$ has finite $p$-th absolute moment
($p > 0$) if and only if $\int_{\|x\| > 1} \|x\|^p\,M(\mathrm{d}x) < \infty$. -/
theorem lintegral_rpow_norm_infDivDist_lt_top_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) {M : Measure (Vec d)} (hM : ProbabilityTheory.IsLevyMeasure M)
    (b : Vec d) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂(infDivDist A hA M hM b)) < ∞ ↔
      (∫⁻ x in {x : Vec d | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ p) ∂M) < ∞ := by
  let τ := levyTripletOfID A hA M hM b
  have _ : IsFiniteMeasure (ProbabilityTheory.bigJumpMeasure M 1) :=
    ProbabilityTheory.isFiniteMeasure_bigJumpMeasure hM zero_lt_one
  rw [infDivDist_def,
    ProbabilityTheory.levyKhintchineSemigroup_eq_conv_bigJump τ zero_lt_one 1,
    levyTripletOfID_levyMeasure,
    lintegral_rpow_norm_conv_lt_top_iff _ _ hp (lintegral_rpow_norm_smallJump_lt_top τ hp),
    lintegral_rpow_norm_compoundPoissonSemigroup_lt_top_iff M hM hp]

/-- Moment finiteness characterization for $L_\alpha$ (`GrabchakZhangArXiv.tex` lines 139–143):
for $0 < \alpha$ and $0 < p$, $\mu = \mathrm{ID}(A, M_\alpha, b) \in L_\alpha$ with BDLM $\nu$
has finite $p$-th absolute moment iff $\int_{\|x\| > 1} \|x\|^p\,\nu(\mathrm{d}x) < \infty$. -/
theorem lintegral_rpow_norm_isAlphaSelfDecomposable_lt_top_iff {d : ℕ} {α p : ℝ}
    (hα : 0 < α) (hp : 0 < p) (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosSemidef)
    {ν : Measure (Vec d)} (hν : IsBDLM α ν)
    (hM : ProbabilityTheory.IsLevyMeasure (bdlmMeasure α ν)) (b : Vec d) :
    (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂(infDivDist A hA (bdlmMeasure α ν) hM b)) < ∞ ↔
      (∫⁻ x in {x : Vec d | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ p) ∂ν) < ∞ := by
  rw [lintegral_rpow_norm_infDivDist_lt_top_iff A hA hM b hp,
    lintegral_rpow_norm_restrict_gt_one_bdlmMeasure_lt_top_iff hα hp hν]

/-- Moment finiteness characterization for $L^*_\alpha(\nu, \gamma)$
(`GrabchakZhangArXiv.tex` lines 139–143): for $0 < \alpha$ and $0 < p$, $L^*_\alpha(\nu, \gamma)$
has finite $p$-th absolute moment if and only if
$\int_{\|x\| > 1} \|x\|^p\,\nu(\mathrm{d}x) < \infty$. -/
theorem lintegral_rpow_norm_alphaStarLaw_lt_top_iff {d : ℕ} {α p : ℝ} (hα : 0 < α)
    (hp : 0 < p) {ν : Measure (Vec d)} (hν : IsFiniteBDLM α ν)
    (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d) :
    (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂(alphaStarLaw α ν hM γ)) < ∞ ↔
      (∫⁻ x in {x : Vec d | 1 < ‖x‖}, ENNReal.ofReal (‖x‖ ^ p) ∂ν) < ∞ := by
  rw [alphaStarLaw_def, finVarInfDivDist_eq_infDivDist hM γ]
  exact lintegral_rpow_norm_isAlphaSelfDecomposable_lt_top_iff hα hp 0 Matrix.PosSemidef.zero
    (isFiniteBDLM_iff.mp hν).2 (hasFiniteVarLevyMeasure_iff.mp hM).1 _

end

end Papers.arxiv_2305_18634
