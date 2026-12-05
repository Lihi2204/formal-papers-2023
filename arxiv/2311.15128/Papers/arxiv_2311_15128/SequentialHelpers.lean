module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection With Post-Change Density Estimation", arXiv:2311.15128,
   https://arxiv.org/abs/2311.15128, DOI: https://doi.org/10.1109/tit.2024.3418379. Original
   paper copyright (c) 2024 Yuchen Liang, Venugopal V. Veeravalli, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15128.Estimators
public import Papers.arxiv_2311_15128.Metrics

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sequential Probability, Filtration, Likelihood-Ratio, and Asymptotic Helpers

General sequential probability, filtration, stopping-time, likelihood-ratio change-of-measure,
blocking expectation lower-bound, and asymptotic limit lemmas shared across the classical
benchmarks and non-parametric GLR-CuSum analysis, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_15128.estimator_congr`,
  `Papers.arxiv_2311_15128.probReal_le_one'`,
  `Papers.arxiv_2311_15128.sInf_natCast_le_iff`,
  `Papers.arxiv_2311_15128.sInf_natCast_lt_iff`.
* `Papers.arxiv_2311_15128.ae_pos_seqObs_iid`,
  `Papers.arxiv_2311_15128.indep_shift_inter_cp`,
  `Papers.arxiv_2311_15128.lintegral_toENNReal_eq_tsum`,
  `Papers.arxiv_2311_15128.probReal_ge_split_add`,
  `Papers.arxiv_2311_15128.obsFiltration_eq_comap_range`,
  `Papers.arxiv_2311_15128.measurable_of_isStoppingTime`.
* `Papers.arxiv_2311_15128.measure_le_mul_of_prefix_rnDeriv`,
  `Papers.arxiv_2311_15128.exists_shift_block_prob_le`,
  `Papers.arxiv_2311_15128.tendsto_floor_log_mul_exp`,
  `Papers.arxiv_2311_15128.lintegral_ge_of_sup_block_prob_le`.

## Source correspondence

From `main.tex`:

* `\label{lem:fa_loo_0}` (lines 417–431, 1150–1192): blocking false-alarm and expectation
  lower-bound helpers (`lintegral_ge_of_sup_block_prob_le`, `exists_shift_block_prob_le`,
  `measure_le_mul_of_prefix_rnDeriv`, `tendsto_floor_log_mul_exp`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- Congruence for sample-size-indexed families `T w s` when `w₁ = w₂` and `s₁, s₂` agree
pointwise on valid indices. -/
theorem estimator_congr {α β : Type*} (T : (w : ℕ) → (Fin w → α) → β)
    {w₁ w₂ : ℕ} (hw : w₁ = w₂) {s₁ : Fin w₁ → α} {s₂ : Fin w₂ → α}
    (hs : ∀ (j : ℕ) (h₁ : j < w₁) (h₂ : j < w₂), s₁ ⟨j, h₁⟩ = s₂ ⟨j, h₂⟩) :
    T w₁ s₁ = T w₂ s₂ := by subst hw; congr 1; ext ⟨j, hj⟩; exact hs j hj hj

/-- Under any probability measure `P`, the real-valued probability `P.real s` is at most `1`. -/
theorem probReal_le_one' {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {s : Set Ω} : P.real s ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P))).trans_eq ENNReal.toReal_one

/-- Characterization of `sInf (Nat.cast '' {n | P n}) ≤ N` in `WithTop ℕ` as `∃ n ≤ N, P n`. -/
theorem sInf_natCast_le_iff {P : ℕ → Prop} {N : ℕ} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n | P n}) ≤ (N : WithTop ℕ) ↔ ∃ n ≤ N, P n := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hnN, hn⟩ ↦ ?_⟩
  · by_contra! hall
    have hle : ((N + 1 : ℕ) : WithTop ℕ) ≤ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n | P n}) := by
      refine le_sInf ?_; rintro _ ⟨n, hn, rfl⟩
      exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun hleN ↦ hall n hleN hn))
    exact not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self N)) (hle.trans h)
  · exact (sInf_le (Set.mem_image_of_mem _ hn)).trans (WithTop.coe_le_coe.mpr hnN)

/-- Characterization of `sInf (Nat.cast '' {n | P n}) < N` in `WithTop ℕ` as `∃ n < N, P n`. -/
theorem sInf_natCast_lt_iff {P : ℕ → Prop} {N : ℕ} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n | P n}) < (N : WithTop ℕ) ↔ ∃ n < N, P n := by
  cases N with
  | zero =>
    simp only [Nat.cast_zero, not_lt_zero, false_iff, not_exists, not_and]
    intro _ hn; exact False.elim hn
  | succ N =>
    have hiff : sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n | P n}) < ((N + 1 : ℕ) : WithTop ℕ) ↔
        sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n | P n}) ≤ (N : WithTop ℕ) := by
      cases sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n | P n}) with
      | top => simp
      | coe k =>
        change (k : WithTop ℕ) < ((N + 1 : ℕ) : WithTop ℕ) ↔ (k : WithTop ℕ) ≤ (N : WithTop ℕ)
        rw [Nat.cast_lt, Nat.cast_le]; omega
    rw [hiff, sInf_natCast_le_iff]
    exact ⟨fun ⟨n, hn, hp⟩ ↦ ⟨n, Nat.lt_succ_of_le hn, hp⟩,
      fun ⟨n, hn, hp⟩ ↦ ⟨n, Nat.le_of_lt_succ hn, hp⟩⟩

/-- Lifting almost-everywhere strict positivity of `q` under `densityMeasure μ p` to
`seqObs d i` under `iidSeqMeasure μ p`. -/
theorem ae_pos_seqObs_iid {μ : Measure (ObsSpace d)} {p q : ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) (hq : Measurable q)
    (hq_ae : ∀ᵐ x ∂densityMeasure μ p, 0 < q x) (i : ℕ) :
    ∀ᵐ ω ∂iidSeqMeasure μ p, 0 < q (seqObs d i ω) := by
  rw [← ae_map_iff (measurable_seqObs d i).aemeasurable
    (measurableSet_lt measurable_const hq), map_seqObs_iidSeqMeasure hp i]
  exact hq_ae

/-- Factorization of `changePointMeasure μ p₀ p₁ ν` on intersections of an
`obsFiltration d (m - 1)`-measurable event with a `seqShift (m - 1)` preimage. -/
theorem indep_shift_inter_cp {μ : Measure (ObsSpace d)} {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (ν m : ℕ)
    {A B₀ : Set (TrajSpace d)} (hA : MeasurableSet[obsFiltration d (m - 1)] A)
    (hB₀ : MeasurableSet B₀) :
    changePointMeasure μ p₀ p₁ ν (A ∩ seqShift (m - 1) ⁻¹' B₀) =
      changePointMeasure μ p₀ p₁ ν A *
        changePointMeasure μ p₀ p₁ ν (seqShift (m - 1) ⁻¹' B₀) := by
  have hind := (indep_obsFiltration_seqShift_changePointMeasure hp₀ hp₁ ν m)
    |>.indepSet_of_measurableSet hA
      (MeasurableSpace.measurableSet_comap.mpr ⟨B₀, hB₀, rfl⟩)
  exact hind.measure_inter_eq_mul

/-- Layer-cake tail-sum formula `∫⁻ ω, ENat.toENNReal (τ ω) ∂P = ∑' j, P {ω | j + 1 ≤ τ ω}`
for any measurable `τ : Ω → WithTop ℕ`. -/
theorem lintegral_toENNReal_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {τ : Ω → WithTop ℕ} (hτ : Measurable τ) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂P = ∑' j : ℕ, P {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
  have hpoint (ω : Ω) :
      ENat.toENNReal (τ ω) =
        ∑' j : ℕ, ({ω' | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator (1 : Ω → ℝ≥0∞) ω := by
    cases h : τ ω with
    | top =>
      have hmem (j : ℕ) : ω ∈ {ω' | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω'} := by
        simp only [mem_ofPred_eq, h, le_top]
      simp_rw [indicator_of_mem (hmem _), Pi.one_apply]
      exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    | coe n =>
      have hiff (j : ℕ) : ω ∈ {ω' | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω'} ↔ j < n := by
        simp only [mem_ofPred_eq, h]
        change ((j + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) ↔ j < n
        rw [Nat.cast_le]; omega
      have hterm (j : ℕ) :
          ({ω' | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator (1 : Ω → ℝ≥0∞) ω =
            if j < n then 1 else 0 := by
        split_ifs with hj
        · exact indicator_of_mem ((hiff j).mpr hj) _
        · exact indicator_of_notMem (mt (hiff j).mp hj) _
      simp_rw [hterm]
      rw [tsum_eq_sum (s := Finset.range n) fun j hj ↦
        ite_eq_right_iff.mpr fun hjlt ↦ absurd (Finset.mem_range.mpr hjlt) hj,
        Finset.sum_boole, Finset.filter_true_of_mem fun j hj ↦ Finset.mem_range.mp hj,
        Finset.card_range]
      exact (ENat.toENNReal_coe n).symm
  simp_rw [hpoint]
  exact (lintegral_tsum fun j ↦
    (measurable_const.indicator (measurableSet_le measurable_const hτ)).aemeasurable).trans
    (tsum_congr fun j ↦ lintegral_indicator_one (measurableSet_le measurable_const hτ))

/-- Tail probability decomposition `P.real {a ≤ τ} = P.real {a ≤ τ < a + b} + P.real {a + b ≤ τ}`
for a measurable `WithTop ℕ`-valued random variable under a probability measure. -/
theorem probReal_ge_split_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → WithTop ℕ} (hτ : Measurable τ) (a b : ℕ) :
    P.real {ω | (a : WithTop ℕ) ≤ τ ω} =
      P.real {ω | (a : WithTop ℕ) ≤ τ ω ∧ τ ω < ((a + b : ℕ) : WithTop ℕ)} +
      P.real {ω | ((a + b : ℕ) : WithTop ℕ) ≤ τ ω} := by
  have hs : {ω | (a : WithTop ℕ) ≤ τ ω} =
      {ω | (a : WithTop ℕ) ≤ τ ω ∧ τ ω < ((a + b : ℕ) : WithTop ℕ)} ∪
      {ω | ((a + b : ℕ) : WithTop ℕ) ≤ τ ω} := by
    ext ω; simp only [mem_union, mem_ofPred_eq]
    exact ⟨fun h ↦ (lt_or_ge _ _).imp (fun hlt ↦ ⟨h, hlt⟩) id,
      Or.rec And.left (le_trans (by exact_mod_cast Nat.le_add_right a b))⟩
  rw [hs]
  exact measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2 h1.2)
    (measurableSet_le measurable_const hτ) (measure_ne_top P _) (measure_ne_top P _)

/-- Representation of `obsFiltration d m` as the comap of coordinate restriction to
`Finset.range m`. -/
theorem obsFiltration_eq_comap_range (d m : ℕ) :
    obsFiltration d m = MeasurableSpace.comap (Finset.range m).restrict inferInstance := by
  refine le_antisymm ?_ ?_
  · rw [obsFiltration_def, prefixFiltration_def]; refine iSup₂_le fun k hk ↦ ?_
    have heq : (fun ω : TrajSpace d ↦ ω k) =
        (fun g : Finset.range m → ObsSpace d ↦ g ⟨k, Finset.mem_range.mpr hk⟩) ∘
          (Finset.range m).restrict := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  · exact (@Measurable.of_eval _ _ _ (obsFiltration d m) _ _ fun i : Finset.range m ↦
      measurable_eval_obsFiltration (Finset.mem_range.mp i.2)).comap_le

/-- Any stopping time with respect to `obsFiltration d` is measurable on `TrajSpace d`. -/
theorem measurable_of_isStoppingTime {τ : TrajSpace d → WithTop ℕ}
    (hτ : IsStoppingTime (obsFiltration d) τ) : Measurable τ :=
  measurable_of_Iic fun k ↦ match k with
    | ⊤ => by simp
    | (n : ℕ) => (obsFiltration d).le n _ (hτ n)

/-- Prefix likelihood-ratio change-of-measure bound: if on an `obsFiltration d M`-measurable
event `E` the post-change likelihood ratio `∏_{i=ν}^M (p₁(X_i)/p₀(X_i))` is bounded by `C`
whenever all factors are positive, then `ℙ_ν(E) ≤ C * ℙ_∞(E)`. -/
theorem measure_le_mul_of_prefix_rnDeriv {μ : Measure (ObsSpace d)} {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁) (hfin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    {ν M : ℕ} (hν : 1 ≤ ν) (_hM : ν ≤ M) {C : ℝ}
    {E : Set (TrajSpace d)} (hE_meas : MeasurableSet[obsFiltration d M] E)
    (hE_bd : ∀ ω ∈ E,
      (∀ i ∈ Finset.Icc ν M, 0 < p₀ (seqObs d i ω) ∧ 0 < p₁ (seqObs d i ω)) →
      ∏ i ∈ Finset.Icc ν M, p₁ (seqObs d i ω) / p₀ (seqObs d i ω) ≤ C) :
    changePointMeasure μ p₀ p₁ ν E ≤ ENNReal.ofReal C * iidSeqMeasure μ p₀ E := by
  let _ := hp₀.isProbabilityMeasure_densityMeasure
  let _ := hp₁.isProbabilityMeasure_densityMeasure
  let _ := hp₀.isProbabilityMeasure_iidSeqMeasure
  let _ := isProbabilityMeasure_changePointMeasure hp₀ hp₁ ν
  have hnull_p0 : ∀ᵐ x ∂μ, p₀ x ≤ 0 → p₁ x ≤ 0 := by
    have hs : MeasurableSet {x : ObsSpace d | p₀ x ≤ 0} :=
      measurableSet_le hp₀.measurable measurable_const
    have h0 : densityMeasure μ p₀ {x | p₀ x ≤ 0} = 0 := by
      rw [densityMeasure_def, withDensity_apply _ hs]
      exact (setLIntegral_congr_fun hs fun _ hx ↦ ENNReal.ofReal_eq_zero.mpr hx).trans
        lintegral_zero
    have h1 := absolutelyContinuous_of_densityKLDiv_ne_top hfin h0
    rw [densityMeasure_def, withDensity_apply _ hs,
      lintegral_eq_zero_iff' hp₁.measurable.ennreal_ofReal.aemeasurable, EventuallyEq, ae_iff]
      at h1
    simp only [Pi.zero_apply] at h1
    have hm_set : MeasurableSet {a : ObsSpace d | ¬ENNReal.ofReal (p₁ a) = 0} :=
      (measurableSet_eq_fun hp₁.measurable.ennreal_ofReal
        (measurable_const : Measurable fun _ : ObsSpace d ↦ (0 : ℝ≥0∞))).compl
    rw [Measure.restrict_apply hm_set] at h1
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) h1
    simp only [mem_inter_iff, mem_ofPred_eq, not_imp, not_le] at hx ⊢
    exact ⟨(ENNReal.ofReal_pos.mpr hx.2).ne', hx.1⟩
  have hpos_p0_ae : ∀ᵐ ω ∂iidSeqMeasure μ p₀,
      ∀ i ∈ Finset.Icc ν M, 0 < p₀ (seqObs d i ω) := by
    have hball : ∀ᵐ ω ∂iidSeqMeasure μ p₀,
        ∀ i ∈ (Finset.Icc ν M : Set ℕ), 0 < p₀ (seqObs d i ω) := by
      rw [ae_ball_iff (Finset.countable_toSet _)]; intro i _
      exact ae_pos_seqObs_iid hp₀ hp₀.measurable (ae_pos_of_isProbDensity hp₀) i
    simpa only [Finset.mem_coe] using hball
  have hE_full : MeasurableSet E := (obsFiltration d).le M E hE_meas
  rw [obsFiltration_eq_comap_range] at hE_meas
  obtain ⟨S, hS_meas, rfl⟩ := hE_meas
  let G0 : (Fin M → ObsSpace d) → ℝ≥0∞ :=
    ({y : Fin M → ObsSpace d |
      (fun i : Finset.range M ↦ y ⟨i.1, Finset.mem_range.mp i.2⟩) ∈ S}).indicator 1
  have hG0_meas : Measurable G0 := measurable_const.indicator (hS_meas.preimage
    (@Measurable.of_eval (Fin M → ObsSpace d) (Finset.range M) _ _ _ _ fun i ↦
      measurable_pi_apply (⟨i.1, Finset.mem_range.mp i.2⟩ : Fin M)))
  have hprefix_ind (K : ℕ) : ∀ {G : (Fin K → ObsSpace d) → ℝ≥0∞}, Measurable G →
      ∫⁻ ω, G (fun j : Fin K ↦ ω j.1) ∂changePointMeasure μ p₀ p₁ ν ≤
        ∫⁻ ω, G (fun j : Fin K ↦ ω j.1) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin K ↦ ν ≤ j.1 + 1),
            ENNReal.ofReal (p₁ (ω j.1) / p₀ (ω j.1))) ∂iidSeqMeasure μ p₀ := by
    induction K with
    | zero =>
      intro G _
      simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.prod_empty, mul_one]
      have heq1 : (fun ω : TrajSpace d ↦ G (fun j : Fin 0 ↦ ω j.1)) =
          fun _ ↦ G Fin.elim0 := funext fun _ ↦ congrArg G (funext fun j ↦ Fin.elim0 j)
      rw [heq1, lintegral_const, measure_univ, mul_one, lintegral_const, measure_univ, mul_one]
    | succ K ih =>
      intro G hG_meas
      let join (z : (Fin K → ObsSpace d) × ObsSpace d) : Fin (K + 1) → ObsSpace d :=
        Fin.snoc z.1 z.2
      have hjoin_meas : Measurable join := Measurable.of_eval fun j : Fin (K + 1) ↦
        Fin.lastCases (motive := fun j : Fin (K + 1) ↦
          Measurable (fun z : (Fin K → ObsSpace d) × ObsSpace d ↦ join z j))
          (by
            rw [show (fun z : (Fin K → ObsSpace d) × ObsSpace d ↦ join z (Fin.last K)) =
              Prod.snd from funext fun z ↦ by simp [join]]
            exact measurable_snd)
          (fun i ↦ by
            rw [show (fun z : (Fin K → ObsSpace d) × ObsSpace d ↦
              join z (Fin.castSucc i)) = (fun f : Fin K → ObsSpace d ↦ f i) ∘ Prod.fst from
                funext fun z ↦ by simp [join]]
            exact (measurable_pi_apply i).comp measurable_fst) j
      have hstep_measure (P : Measure (TrajSpace d)) [IsProbabilityMeasure P]
          (q : ObsSpace d → ℝ) (hq : IsProbDensity μ q)
          (hind : IndepFun (fun ω (j : Fin K) ↦ ω j.1) (fun ω ↦ ω K) P)
          (hmapK : P.map (fun ω ↦ ω K) = densityMeasure μ q)
          {H : (Fin (K + 1) → ObsSpace d) → ℝ≥0∞} (hH_meas : Measurable H) :
          ∫⁻ ω, H (fun j : Fin (K + 1) ↦ ω j.1) ∂P =
            ∫⁻ ω, (∫⁻ x, H (join (fun j : Fin K ↦ ω j.1, x)) ∂densityMeasure μ q) ∂P := by
        let _ := hq.isProbabilityMeasure_densityMeasure
        let f : TrajSpace d → Fin K → ObsSpace d := fun ω j ↦ ω j.1
        let g : TrajSpace d → ObsSpace d := fun ω ↦ ω K
        have hf : Measurable f := Measurable.of_eval fun j : Fin K ↦ measurable_pi_apply j.1
        have hg : Measurable g := measurable_pi_apply K
        have hcomp : (fun ω : TrajSpace d ↦ H (fun j : Fin (K + 1) ↦ ω j.1)) =
            fun ω ↦ (H ∘ join) (f ω, g ω) := by
          ext ω : 1; change H (fun j : Fin (K + 1) ↦ ω j.1) = H (Fin.snoc (f ω) (g ω))
          congr 1; ext j : 1; exact Fin.lastCases (by simp [g]) (fun i ↦ by simp [f]) j
        rw [hcomp, ← lintegral_map (hH_meas.comp hjoin_meas) (hf.prodMk hg),
          IndepFun.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable hind,
          hmapK, lintegral_prod _ (hH_meas.comp hjoin_meas).aemeasurable,
          lintegral_map (hH_meas.comp hjoin_meas).lintegral_prod_right' hf]
        rfl
      have hcp_ind : IndepFun (fun ω (j : Fin K) ↦ ω j.1) (fun ω ↦ ω K)
          (changePointMeasure μ p₀ p₁ ν) :=
        ((iIndepFun_changePointMeasure hp₀ hp₁ ν).indepFun_finset (Finset.range K) {K}
          (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) measurable_pi_apply).comp
          (Measurable.of_eval fun j : Fin K ↦
            measurable_pi_apply (⟨j.1, Finset.mem_range.mpr j.2⟩ : Finset.range K))
          (measurable_pi_apply (⟨K, Finset.mem_singleton_self K⟩ : ({K} : Finset ℕ)))
      have hiid_ind : IndepFun (fun ω (j : Fin K) ↦ ω j.1) (fun ω ↦ ω K)
          (iidSeqMeasure μ p₀) :=
        ((iIndepFun_iidSeqMeasure hp₀).indepFun_finset (Finset.range K) {K}
          (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) measurable_pi_apply).comp
          (Measurable.of_eval fun j : Fin K ↦
            measurable_pi_apply (⟨j.1, Finset.mem_range.mpr j.2⟩ : Finset.range K))
          (measurable_pi_apply (⟨K, Finset.mem_singleton_self K⟩ : ({K} : Finset ℕ)))
      let W (y : Fin (K + 1) → ObsSpace d) : ℝ≥0∞ :=
        G y * ∏ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ ν ≤ j.1 + 1),
          ENNReal.ofReal (p₁ (y j) / p₀ (y j))
      have hW_meas : Measurable W :=
        hG_meas.mul (Finset.measurable_prod _ fun j _ ↦
          ((hp₁.measurable.comp (measurable_pi_apply j)).div
            (hp₀.measurable.comp (measurable_pi_apply j))).ennreal_ofReal)
      have hprod_split (u : Fin K → ObsSpace d) (x : ObsSpace d) :
          (∏ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ ν ≤ j.1 + 1),
            ENNReal.ofReal (p₁ (join (u, x) j) / p₀ (join (u, x) j))) =
          (if ν ≤ K + 1 then ENNReal.ofReal (p₁ x / p₀ x) else 1) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin K ↦ ν ≤ j.1 + 1),
              ENNReal.ofReal (p₁ (u j) / p₀ (u j))) := by
        rw [Finset.prod_filter, Fin.prod_univ_succAbove _ (Fin.last K)]
        have hlast : (if ν ≤ (Fin.last K).1 + 1 then
            ENNReal.ofReal (p₁ (join (u, x) (Fin.last K)) / p₀ (join (u, x) (Fin.last K)))
            else 1) = if ν ≤ K + 1 then ENNReal.ofReal (p₁ x / p₀ x) else 1 := by simp [join]
        have hcast : (∏ i : Fin K, if ν ≤ ((Fin.last K).succAbove i).1 + 1 then
            ENNReal.ofReal (p₁ (join (u, x) ((Fin.last K).succAbove i)) /
              p₀ (join (u, x) ((Fin.last K).succAbove i))) else 1) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin K ↦ ν ≤ j.1 + 1),
              ENNReal.ofReal (p₁ (u j) / p₀ (u j)) := by
          rw [← Finset.prod_filter]
          exact Finset.prod_congr (by ext j; simp) fun j _ ↦ by simp [join]
        rw [hlast, hcast]
      by_cases hνK : ν ≤ K + 1
      · have hqK : (changePointMeasure μ p₀ p₁ ν).map (fun ω ↦ ω K) = densityMeasure μ p₁ := by
          rw [map_eval_changePointMeasure hp₀ hp₁ ν K]; split_ifs with h <;> [omega; rfl]
        rw [hstep_measure (changePointMeasure μ p₀ p₁ ν) p₁ hp₁ hcp_ind hqK hG_meas,
          hstep_measure (iidSeqMeasure μ p₀) p₀ hp₀ hiid_ind (map_eval_iidSeqMeasure hp₀ K)
            hW_meas]
        refine (ih (hG_meas.comp hjoin_meas).lintegral_prod_right').trans
          (lintegral_mono fun ω ↦ ?_)
        dsimp only [W, Function.comp_def]
        have hmG : Measurable fun x : ObsSpace d ↦ G (join (fun j : Fin K ↦ ω j.1, x)) :=
          (hG_meas.comp hjoin_meas).comp (measurable_const.prodMk measurable_id)
        have hmW : Measurable fun x : ObsSpace d ↦
            G (join (fun j : Fin K ↦ ω j.1, x)) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ ν ≤ j.1 + 1),
                ENNReal.ofReal (p₁ (join (fun j : Fin K ↦ ω j.1, x) j) /
                  p₀ (join (fun j : Fin K ↦ ω j.1, x) j)) :=
          hmG.mul (Finset.measurable_prod _ fun j _ ↦
            ((hp₁.measurable.comp ((measurable_pi_apply j).comp
              (hjoin_meas.comp (measurable_const.prodMk measurable_id)))).div
              (hp₀.measurable.comp ((measurable_pi_apply j).comp
              (hjoin_meas.comp (measurable_const.prodMk measurable_id))))).ennreal_ofReal)
        have hm1 : Measurable fun x : ObsSpace d ↦
            ENNReal.ofReal (p₁ x) * G (join (fun j : Fin K ↦ ω j.1, x)) :=
          hp₁.measurable.ennreal_ofReal.mul hmG
        rw [lintegral_densityMeasure hp₁.measurable hmG,
          lintegral_densityMeasure hp₀.measurable hmW,
          ← lintegral_mul_const _ hm1]
        refine lintegral_mono_ae ?_
        filter_upwards [hnull_p0] with x hx
        rw [hprod_split _ x, ite_eq_left_iff.mpr fun h ↦ absurd hνK h]
        have hle_pt : ENNReal.ofReal (p₁ x) ≤
            ENNReal.ofReal (p₀ x) * ENNReal.ofReal (p₁ x / p₀ x) := by
          rcases lt_or_ge 0 (p₀ x) with hpos | hnonpos
          · rw [← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ hpos.ne']
          · rw [ENNReal.ofReal_eq_zero.mpr (hx hnonpos)]; exact zero_le
        have hstep := mul_le_mul' hle_pt (le_refl (G (join (fun j : Fin K ↦ ω j.1, x)) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin K ↦ ν ≤ j.1 + 1),
            ENNReal.ofReal (p₁ (ω j.1) / p₀ (ω j.1))))
        simpa only [mul_assoc, mul_left_comm] using hstep
      · have hqK : (changePointMeasure μ p₀ p₁ ν).map (fun ω ↦ ω K) = densityMeasure μ p₀ := by
          rw [map_eval_changePointMeasure hp₀ hp₁ ν K]; split_ifs with h <;> [rfl; omega]
        rw [hstep_measure (changePointMeasure μ p₀ p₁ ν) p₀ hp₀ hcp_ind hqK hG_meas,
          hstep_measure (iidSeqMeasure μ p₀) p₀ hp₀ hiid_ind (map_eval_iidSeqMeasure hp₀ K)
            hW_meas]
        refine (ih (hG_meas.comp hjoin_meas).lintegral_prod_right').trans
          (lintegral_mono fun ω ↦ ?_)
        dsimp only [W, Function.comp_def]
        have hmG : Measurable fun x : ObsSpace d ↦ G (join (fun j : Fin K ↦ ω j.1, x)) :=
          (hG_meas.comp hjoin_meas).comp (measurable_const.prodMk measurable_id)
        rw [← lintegral_mul_const _ hmG]
        refine lintegral_mono fun x ↦ ?_
        rw [hprod_split _ x, ite_eq_right_iff.mpr fun h ↦ absurd h hνK, one_mul, mul_comm]
  have hindM := hprefix_ind M hG0_meas
  have hG0_eval (ω : TrajSpace d) :
      G0 (fun j : Fin M ↦ ω j.1) = ((Finset.range M).restrict ⁻¹' S).indicator 1 ω := by
    dsimp only [G0]
    by_cases hω : ω ∈ (Finset.range M).restrict ⁻¹' S
    · have hω' : (fun j : Fin M ↦ ω j.1) ∈ {y : Fin M → ObsSpace d |
          (fun i : Finset.range M ↦ y ⟨i.1, Finset.mem_range.mp i.2⟩) ∈ S} := hω
      rw [indicator_of_mem hω', indicator_of_mem hω, Pi.one_apply, Pi.one_apply]
    · have hω' : (fun j : Fin M ↦ ω j.1) ∉ {y : Fin M → ObsSpace d |
          (fun i : Finset.range M ↦ y ⟨i.1, Finset.mem_range.mp i.2⟩) ∈ S} := hω
      rw [indicator_of_notMem hω', indicator_of_notMem hω]
  simp_rw [hG0_eval] at hindM
  rw [lintegral_indicator_one hE_full] at hindM
  refine hindM.trans ?_
  rw [← lintegral_indicator_one hE_full,
    ← lintegral_const_mul _ (measurable_one.indicator hE_full)]
  refine lintegral_mono_ae ?_
  filter_upwards [hpos_p0_ae] with ω hpos₀
  by_cases hω : ω ∈ (Finset.range M).restrict ⁻¹' S
  · rw [indicator_of_mem hω, Pi.one_apply, one_mul, mul_one]
    by_cases hpos₁ : ∀ i ∈ Finset.Icc ν M, 0 < p₁ (seqObs d i ω)
    · have hpos : ∀ i ∈ Finset.Icc ν M, 0 < p₀ (seqObs d i ω) ∧ 0 < p₁ (seqObs d i ω) :=
        fun i hi ↦ ⟨hpos₀ i hi, hpos₁ i hi⟩
      have hbi : ∏ j ∈ Finset.univ.filter (fun j : Fin M ↦ ν ≤ j.1 + 1),
          ENNReal.ofReal (p₁ (ω j.1) / p₀ (ω j.1)) =
          ∏ i ∈ Finset.Icc ν M, ENNReal.ofReal (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) :=
        Finset.prod_bij (fun (j : Fin M) _ ↦ j.1 + 1)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hj).2, by omega⟩)
          (fun j₁ _ j₂ _ h ↦ by ext; omega)
          (fun i hi ↦ by
            obtain ⟨hνi, hiM⟩ := Finset.mem_Icc.mp hi
            exact ⟨⟨i - 1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              by dsimp only; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hbi, ← ENNReal.ofReal_prod_of_nonneg fun i hi ↦
        div_nonneg (hpos i hi).2.le (hpos i hi).1.le]
      exact ENNReal.ofReal_le_ofReal (hE_bd ω hω hpos)
    · push Not at hpos₁
      obtain ⟨i₀, hi₀, hi₀_le⟩ := hpos₁
      have hi₀_Icc := Finset.mem_Icc.mp hi₀
      let j₀ : Fin M := ⟨i₀ - 1, by omega⟩
      have hj₀ : j₀ ∈ Finset.univ.filter (fun j : Fin M ↦ ν ≤ j.1 + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [j₀]; omega⟩
      have hfac0 : ENNReal.ofReal (p₁ (ω j₀.1) / p₀ (ω j₀.1)) = 0 :=
        ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hi₀_le (hpos₀ i₀ hi₀).le)
      rw [Finset.prod_eq_zero hj₀ hfac0]
      exact zero_le
  · rw [indicator_of_notMem hω, zero_mul, mul_zero]

/-- Pigeonhole block existence: if `E[τ] ≥ α⁻¹` and `n * α < 1`, then there is a start index
`ν ≥ 1` with `0 < P.real {ν ≤ τ}` and `P.real {ν ≤ τ < ν + n} ≤ n * α * P.real {ν ≤ τ}`. -/
theorem exists_shift_block_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → WithTop ℕ} (hτ : Measurable τ) {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : 0 < α) (hnα : (n : ℝ) * α < 1)
    (hexp : (ENNReal.ofReal α)⁻¹ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P) :
    ∃ ν : ℕ, 1 ≤ ν ∧ 0 < P.real {ω | (ν : WithTop ℕ) ≤ τ ω} ∧
      P.real {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + n : ℕ) : WithTop ℕ)} ≤
        (n : ℝ) * α * P.real {ω | (ν : WithTop ℕ) ≤ τ ω} := by
  by_contra! hall
  have hdec (k : ℕ) :
      P.real {ω | ((1 + k * n : ℕ) : WithTop ℕ) ≤ τ ω} ≤ (1 - (n : ℝ) * α) ^ k := by
    induction k with
    | zero =>
      simp only [zero_mul, add_zero, pow_zero]
      exact probReal_le_one' P
    | succ k ih =>
      let ν := 1 + k * n
      have hsum := probReal_ge_split_add (P := P) hτ ν n
      have heq_idx : 1 + (k + 1) * n = ν + n := by dsimp only [ν]; ring
      rw [heq_idx]
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := {ω | (ν : WithTop ℕ) ≤ τ ω})) with
        h0 | hpos
      · have h0' : P.real {ω | ((ν + n : ℕ) : WithTop ℕ) ≤ τ ω} = 0 := by
          linarith [measureReal_nonneg (μ := P)
            (s := {ω | (ν : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν + n : ℕ) : WithTop ℕ)}),
            measureReal_nonneg (μ := P) (s := {ω | ((ν + n : ℕ) : WithTop ℕ) ≤ τ ω})]
        rw [h0']; exact pow_nonneg (by linarith) (k + 1)
      · have hgt := hall ν (by omega) hpos
        have hstep : P.real {ω | ((ν + n : ℕ) : WithTop ℕ) ≤ τ ω} ≤
            (1 - (n : ℝ) * α) * P.real {ω | (ν : WithTop ℕ) ≤ τ ω} := by linarith
        exact hstep.trans ((mul_le_mul_of_nonneg_left ih (by linarith)).trans_eq (by ring))
  have hgroup : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P =
      ∑' k : ℕ, ∑ r ∈ Finset.range n, P {ω | ((1 + k * n + r : ℕ) : WithTop ℕ) ≤ τ ω} := by
    let e : ℕ × Fin n ≃ ℕ :=
      { toFun := fun p ↦ p.1 * n + p.2.1
        invFun := fun j ↦ (j / n, ⟨j % n, Nat.mod_lt j (by omega)⟩)
        left_inv := fun ⟨q, ⟨r, hr⟩⟩ ↦ Prod.ext
          (by dsimp only; rw [mul_comm, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt hr,
            add_zero])
          (Fin.ext (by dsimp only; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]))
        right_inv := fun j ↦ by dsimp only; rw [mul_comm, Nat.div_add_mod] }
    rw [lintegral_toENNReal_eq_tsum hτ, ← e.tsum_eq, tsum_prod']
    refine tsum_congr fun k ↦ ?_
    rw [tsum_fintype]
    have hre : (∑ i : Fin n, P {ω | ((e (k, i) + 1 : ℕ) : WithTop ℕ) ≤ τ ω}) =
        ∑ i : Fin n, P {ω | ((1 + k * n + i.1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq : e (k, i) + 1 = 1 + k * n + i.1 := by simp only [e, Equiv.coe_fn_mk]; omega
      rw [heq]
    rw [hre, Fin.sum_univ_eq_sum_range (fun r : ℕ ↦
      P {ω | ((1 + k * n + r : ℕ) : WithTop ℕ) ≤ τ ω}) n]
  have hblock_le (k : ℕ) :
      (∑ r ∈ Finset.range n, P {ω | ((1 + k * n + r : ℕ) : WithTop ℕ) ≤ τ ω}) ≤
        (n : ℝ≥0∞) * P {ω | ((1 + k * n : ℕ) : WithTop ℕ) ≤ τ ω} := by
    calc (∑ r ∈ Finset.range n, P {ω | ((1 + k * n + r : ℕ) : WithTop ℕ) ≤ τ ω})
        ≤ ∑ _r ∈ Finset.range n, P {ω | ((1 + k * n : ℕ) : WithTop ℕ) ≤ τ ω} :=
          Finset.sum_le_sum fun r _ ↦ measure_mono fun ω hω ↦
            le_trans (WithTop.coe_le_coe.mpr (Nat.le_add_right (1 + k * n) r)) hω
      _ = (n : ℝ≥0∞) * P {ω | ((1 + k * n : ℕ) : WithTop ℕ) ≤ τ ω} := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1_strict : (∫⁻ ω, ENat.toENNReal (τ ω) ∂P) < (ENNReal.ofReal α)⁻¹ := by
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := {ω | ((1 : ℕ) : WithTop ℕ) ≤ τ ω}))
      with h0 | hpos
    · have h0_all (k : ℕ) : P {ω | ((1 + k * n : ℕ) : WithTop ℕ) ≤ τ ω} = 0 :=
        measure_mono_null (fun ω hω ↦
          le_trans (WithTop.coe_le_coe.mpr (by omega : 1 ≤ 1 + k * n)) hω)
          ((measureReal_eq_zero_iff (measure_ne_top P _)).mp h0.symm)
      rw [hgroup, tsum_eq_zero_iff.mpr fun k ↦
        nonpos_iff_eq_zero.mp ((hblock_le k).trans (by rw [h0_all k, mul_zero]))]
      exact ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
    · have hgt0 := hall 1 le_rfl hpos
      have hsplit0 := probReal_ge_split_add (P := P) hτ 1 n
      have h1_lt : P.real {ω | ((1 + n : ℕ) : WithTop ℕ) ≤ τ ω} < 1 - (n : ℝ) * α := by
        have h1_le : P.real {ω | ((1 : ℕ) : WithTop ℕ) ≤ τ ω} ≤ 1 := probReal_le_one' P
        nlinarith
      have hdec_strict (k : ℕ) :
          P.real {ω | ((1 + (k + 1) * n : ℕ) : WithTop ℕ) ≤ τ ω} <
            (1 - (n : ℝ) * α) ^ (k + 1) := by
        induction k with
        | zero => simpa using h1_lt
        | succ k ih =>
          let ν := 1 + (k + 1) * n
          have heq_idx : 1 + (k + 2) * n = ν + n := by dsimp only [ν]; ring
          rw [heq_idx]
          rcases eq_or_lt_of_le
              (measureReal_nonneg (μ := P) (s := {ω | (ν : WithTop ℕ) ≤ τ ω})) with
            h0 | hpos'
          · have h0' : P.real {ω | ((ν + n : ℕ) : WithTop ℕ) ≤ τ ω} = 0 :=
              le_antisymm ((measureReal_mono (fun ω hω ↦
                le_trans (WithTop.coe_le_coe.mpr (Nat.le_add_right ν n)) hω)
                (measure_ne_top P _)).trans h0.symm.le) measureReal_nonneg
            rw [h0']; exact pow_pos (by linarith) (k + 2)
          · have hgt' := hall ν (by omega) hpos'
            have hsplit' := probReal_ge_split_add (P := P) hτ ν n
            have hstep' : P.real {ω | ((ν + n : ℕ) : WithTop ℕ) ≤ τ ω} ≤
                (1 - (n : ℝ) * α) * P.real {ω | (ν : WithTop ℕ) ≤ τ ω} := by linarith
            exact hstep'.trans_lt ((mul_lt_mul_of_pos_left ih (by linarith)).trans_eq (by ring))
      have hterm_le (k : ℕ) :
          (∑ r ∈ Finset.range n, P {ω | ((1 + k * n + r : ℕ) : WithTop ℕ) ≤ τ ω}) ≤
            ENNReal.ofReal ((n : ℝ) * (1 - (n : ℝ) * α) ^ k) := by
        refine (hblock_le k).trans ?_
        rw [← ENNReal.ofReal_natCast n, ← ofReal_measureReal,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hdec k) (Nat.cast_nonneg n))
      have hterm1_lt :
          (∑ r ∈ Finset.range n, P {ω | ((1 + 1 * n + r : ℕ) : WithTop ℕ) ≤ τ ω}) <
            ENNReal.ofReal ((n : ℝ) * (1 - (n : ℝ) * α) ^ 1) := by
        refine (hblock_le 1).trans_lt ?_
        rw [← ENNReal.ofReal_natCast n, ← ofReal_measureReal,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        exact (ENNReal.ofReal_lt_ofReal_iff
          (mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos (by linarith) 1))).mpr
          (mul_lt_mul_of_pos_left (hdec_strict 0) (Nat.cast_pos.mpr (by omega)))
      have htsum_eq :
          (∑' k : ℕ, ENNReal.ofReal ((n : ℝ) * (1 - (n : ℝ) * α) ^ k)) =
            (ENNReal.ofReal α)⁻¹ := by
        have hr_nn : 0 ≤ 1 - (n : ℝ) * α := by linarith
        simp_rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_pow hr_nn,
          ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        have hsub : 1 - ENNReal.ofReal (1 - (n : ℝ) * α) = ENNReal.ofReal ((n : ℝ) * α) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr_nn, sub_sub_cancel]
        rw [hsub, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.mul_inv
          (Or.inl (Nat.cast_ne_zero.mpr (by omega))) (Or.inl (ENNReal.natCast_ne_top n)),
          ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
            (ENNReal.natCast_ne_top n), one_mul]
      have hsum_ne_top : (∑' k : ℕ, ∑ r ∈ Finset.range n,
          P {ω | ((1 + k * n + r : ℕ) : WithTop ℕ) ≤ τ ω}) ≠ ⊤ :=
        ne_top_of_le_ne_top
          (by rw [htsum_eq]; exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hα).ne')
          (tsum_le_tsum hterm_le)
      rw [hgroup, ← htsum_eq]
      exact ENNReal.tsum_lt_tsum hsum_ne_top hterm_le hterm1_lt
  exact not_lt.mpr hexp h1_strict

/-- Vanishing limit
`⌊(1 - δ₁) * |log α| / I⌋ * α * exp((1 - δ₁ / 2) * ⌊(1 - δ₁) * |log α| / I⌋ * I) → 0`
as `α → 0⁺` for `0 < I` and `δ₁ ∈ (0, 1)`. -/
theorem tendsto_floor_log_mul_exp {I δ₁ : ℝ} (hI : 0 < I) (hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun α : ℝ ↦
      (Nat.floor ((1 - δ₁) * |Real.log α| / I) : ℝ) * α *
        Real.exp ((1 - δ₁ / 2) * (Nat.floor ((1 - δ₁) * |Real.log α| / I) : ℝ) * I))
      (𝓝[>] 0) (𝓝 0) := by
  have hmul_pow : Tendsto (fun α : ℝ ↦ α ^ δ₁ * |Real.log (α ^ δ₁)|) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ u * Real.log u) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hp : Tendsto (fun α : ℝ ↦ α ^ δ₁) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [Real.zero_rpow hδ₁.1.ne'] using
          ((Real.continuous_rpow_const hδ₁.1.le).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun α hα ↦ Real.rpow_pos_of_pos hα _)
    refine Tendsto.congr' ?_ (by simpa using (h0.comp hp).neg)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with α hα
    rw [abs_of_neg (Real.log_neg (Real.rpow_pos_of_pos hα.1 _)
      (Real.rpow_lt_one hα.1.le hα.2 hδ₁.1))]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hmul_pow.const_mul ((1 - δ₁) / (I * δ₁))) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with α hα
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hα.1.le) (Real.exp_nonneg _)
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with α hα
    have habs : |Real.log α| = -Real.log α := abs_of_neg (Real.log_neg hα.1 hα.2)
    have hn_le : (Nat.floor ((1 - δ₁) * |Real.log α| / I) : ℝ) ≤ (1 - δ₁) * |Real.log α| / I :=
      Nat.floor_le (div_nonneg (mul_nonneg (sub_nonneg.mpr hδ₁.2.le) (abs_nonneg _)) hI.le)
    have hle1 : (Nat.floor ((1 - δ₁) * |Real.log α| / I) : ℝ) * I ≤ (1 - δ₁) * |Real.log α| :=
      (le_div_iff₀ hI).mp hn_le
    have hle2 : (1 - δ₁ / 2) * (Nat.floor ((1 - δ₁) * |Real.log α| / I) : ℝ) * I ≤
        -(1 - δ₁) * Real.log α := by
      calc (1 - δ₁ / 2) * (Nat.floor ((1 - δ₁) * |Real.log α| / I) : ℝ) * I
          = (1 - δ₁ / 2) * ((Nat.floor ((1 - δ₁) * |Real.log α| / I) : ℝ) * I) := by ring
        _ ≤ 1 * ((1 - δ₁) * |Real.log α|) :=
            mul_le_mul (by linarith [hδ₁.1]) hle1 (mul_nonneg (Nat.cast_nonneg _) hI.le)
              zero_le_one
        _ = -(1 - δ₁) * Real.log α := by rw [habs]; ring
    have hexp_le :
        α * Real.exp ((1 - δ₁ / 2) * (Nat.floor ((1 - δ₁) * |Real.log α| / I) : ℝ) * I) ≤
          α ^ δ₁ := by
      calc α * Real.exp ((1 - δ₁ / 2) * (Nat.floor ((1 - δ₁) * |Real.log α| / I) : ℝ) * I)
          ≤ α * Real.exp (-(1 - δ₁) * Real.log α) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle2) hα.1.le
        _ = α * α ^ (-(1 - δ₁)) := by rw [Real.rpow_def_of_pos hα.1]; ring_nf
        _ = α ^ (1 + -(1 - δ₁)) := by
            rw [← Real.rpow_one_add' hα.1.le (by linarith [hδ₁.1])]
        _ = α ^ δ₁ := by ring_nf
    have hlog_pow : |Real.log (α ^ δ₁)| = δ₁ * |Real.log α| := by
      rw [Real.log_rpow hα.1, abs_mul, abs_of_pos hδ₁.1]
    have halg : ((1 - δ₁) * |Real.log α| / I) * (α ^ δ₁) =
        (1 - δ₁) / (I * δ₁) * (α ^ δ₁ * (δ₁ * |Real.log α|)) := by
      rw [mul_div_right_comm, ← mul_div_mul_right _ _ hδ₁.1.ne']; ring
    calc (Nat.floor ((1 - δ₁) * |Real.log α| / I) : ℝ) * α *
            Real.exp ((1 - δ₁ / 2) * (Nat.floor ((1 - δ₁) * |Real.log α| / I) : ℝ) * I)
        = (Nat.floor ((1 - δ₁) * |Real.log α| / I) : ℝ) *
            (α * Real.exp ((1 - δ₁ / 2) *
              (Nat.floor ((1 - δ₁) * |Real.log α| / I) : ℝ) * I)) := by ring
      _ ≤ ((1 - δ₁) * |Real.log α| / I) * (α ^ δ₁) :=
          mul_le_mul hn_le hexp_le (mul_nonneg hα.1.le (Real.exp_nonneg _))
            (div_nonneg (mul_nonneg (sub_nonneg.mpr hδ₁.2.le) (abs_nonneg _)) hI.le)
      _ = (1 - δ₁) / (I * δ₁) * (α ^ δ₁ * |Real.log (α ^ δ₁)|) := by rw [halg, hlog_pow]

/-- Blocking expectation lower bound: if `τ ≥ 2` and
`∀ ℓ > 1, P.real {ω | ℓ ≤ τ ω ∧ τ ω < ℓ + m} ≤ p` with `0 < p ≤ 1 / 4`, then
`ENNReal.ofReal ((m : ℝ) / (4 * p)) ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P`. -/
theorem lintegral_ge_of_sup_block_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → WithTop ℕ} (hτ : Measurable τ)
    (hτ2 : ∀ ω, (2 : WithTop ℕ) ≤ τ ω) {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4)
    (hblock : ∀ ℓ : ℕ, 1 < ℓ →
      P.real {ω | (ℓ : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ℓ + m : ℕ) : WithTop ℕ)} ≤ p) :
    ENNReal.ofReal ((m : ℝ) / (4 * p)) ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := by
  let K : ℕ := Nat.floor p⁻¹
  have hK_le : (K : ℝ) ≤ p⁻¹ := Nat.floor_le (inv_nonneg.mpr hp0.le)
  have hK_gt : p⁻¹ - 1 < (K : ℝ) := Nat.sub_one_lt_floor p⁻¹
  have htail (j : ℕ) : 1 - (j : ℝ) * p ≤ P.real {ω | ((2 + j * m : ℕ) : WithTop ℕ) ≤ τ ω} := by
    induction j with
    | zero =>
      have huniv : {ω | ((2 + 0 * m : ℕ) : WithTop ℕ) ≤ τ ω} = univ := by
        ext ω; simp [hτ2 ω]
      rw [huniv]; simp
    | succ j ih =>
      let ℓ := 2 + j * m
      have hsum := probReal_ge_split_add (P := P) hτ ℓ m
      have hblk := hblock ℓ (by omega)
      have heq_idx : 2 + (j + 1) * m = ℓ + m := by dsimp only [ℓ]; ring
      rw [heq_idx, Nat.cast_add_one]; linarith
  have hsum_real : (m : ℝ) / (4 * p) ≤
      ∑ j ∈ Finset.range K, (m : ℝ) * P.real {ω | ((2 + (j + 1) * m : ℕ) : WithTop ℕ) ≤ τ ω} := by
    have hclosed : (∑ j ∈ Finset.range K, (1 - ((j + 1 : ℕ) : ℝ) * p)) =
        (K : ℝ) * (2 - ((K : ℝ) + 1) * p) / 2 := by
      induction K with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_add_one]; ring
    have hp_inv : 4 ≤ p⁻¹ := by rw [le_inv_comm₀ zero_lt_four hp0]; linarith
    have hfactor1 : 3 / (4 * p) ≤ (K : ℝ) := by
      calc 3 / (4 * p) = p⁻¹ - p⁻¹ / 4 := by field_simp [hp0.ne']; ring
        _ ≤ p⁻¹ - 1 := by linarith
        _ ≤ (K : ℝ) := hK_gt.le
    have hfactor2 : 3 / 4 ≤ 2 - ((K : ℝ) + 1) * p := by
      have hKp : (K : ℝ) * p ≤ 1 := (le_div_iff₀ hp0).mp (by simpa [one_div] using hK_le)
      nlinarith
    have hquad : 1 / (4 * p) ≤ (K : ℝ) * (2 - ((K : ℝ) + 1) * p) / 2 := by
      have hprod : (3 / (4 * p)) * (3 / 4) ≤ (K : ℝ) * (2 - ((K : ℝ) + 1) * p) :=
        mul_le_mul hfactor1 hfactor2 (by norm_num) (by positivity)
      calc 1 / (4 * p) ≤ 9 / (32 * p) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        _ = ((3 / (4 * p)) * (3 / 4)) / 2 := by ring
        _ ≤ (K : ℝ) * (2 - ((K : ℝ) + 1) * p) / 2 :=
            div_le_div_of_nonneg_right hprod zero_le_two
    calc (m : ℝ) / (4 * p) = (m : ℝ) * (1 / (4 * p)) := by ring
      _ ≤ (m : ℝ) * ((K : ℝ) * (2 - ((K : ℝ) + 1) * p) / 2) :=
          mul_le_mul_of_nonneg_left hquad (Nat.cast_pos.mpr hm).le
      _ = ∑ j ∈ Finset.range K, (m : ℝ) * (1 - ((j + 1 : ℕ) : ℝ) * p) := by
          rw [← Finset.mul_sum, hclosed]
      _ ≤ ∑ j ∈ Finset.range K,
            (m : ℝ) * P.real {ω | ((2 + (j + 1) * m : ℕ) : WithTop ℕ) ≤ τ ω} :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (htail (j + 1)) (Nat.cast_nonneg m)
  refine (ENNReal.ofReal_le_ofReal hsum_real).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg m) measureReal_nonneg]
  have hsum_eq : (∑ j ∈ Finset.range K,
      ENNReal.ofReal ((m : ℝ) * P.real {ω | ((2 + (j + 1) * m : ℕ) : WithTop ℕ) ≤ τ ω})) =
      ∑ j ∈ Finset.range K, (m : ℝ≥0∞) * P {ω | ((2 + (j + 1) * m : ℕ) : WithTop ℕ) ≤ τ ω} := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast, ofReal_measureReal]
  rw [hsum_eq, lintegral_toENNReal_eq_tsum hτ]
  let S_idx : Finset ℕ := (Finset.range K).biUnion fun j ↦
    (Finset.range m).image fun s ↦ 1 + j * m + s
  have hdisj_idx : ∀ j ∈ Finset.range K, ∀ j' ∈ Finset.range K, j ≠ j' →
      Disjoint ((Finset.range m).image fun s ↦ 1 + j * m + s)
        ((Finset.range m).image fun s ↦ 1 + j' * m + s) := by
    intro j _ j' _ hne
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s', hs', heq⟩ := Finset.mem_image.mp hx'
    rw [Finset.mem_range] at hs hs'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j + 1) * m ≤ j' * m := Nat.mul_le_mul_right m hlt
      rw [Nat.add_mul, one_mul] at this; omega
    · have : (j' + 1) * m ≤ j * m := Nat.mul_le_mul_right m hgt
      rw [Nat.add_mul, one_mul] at this; omega
  calc (∑ j ∈ Finset.range K, (m : ℝ≥0∞) * P {ω | ((2 + (j + 1) * m : ℕ) : WithTop ℕ) ≤ τ ω})
      ≤ ∑ j ∈ Finset.range K, ∑ s ∈ Finset.range m,
          P {ω | ((1 + j * m + s + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hmul : (m : ℝ≥0∞) * P {ω | ((2 + (j + 1) * m : ℕ) : WithTop ℕ) ≤ τ ω} =
            ∑ _s ∈ Finset.range m, P {ω | ((2 + (j + 1) * m : ℕ) : WithTop ℕ) ≤ τ ω} := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hmul]
        refine Finset.sum_le_sum fun s hs ↦ measure_mono fun ω hω ↦ ?_
        have hs' := Finset.mem_range.mp hs
        have hle_nat : 1 + j * m + s + 1 ≤ 2 + (j + 1) * m := by
          rw [Nat.add_mul, one_mul]; omega
        exact le_trans (WithTop.coe_le_coe.mpr hle_nat) hω
    _ = ∑ j ∈ Finset.range K, ∑ n ∈ (Finset.range m).image (fun s ↦ 1 + j * m + s),
          P {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω} :=
        Finset.sum_congr rfl fun j _ ↦
          (Finset.sum_image (f := fun n ↦ P {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω})
            fun _ _ _ _ h ↦ by omega).symm
    _ = ∑ n ∈ S_idx, P {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω} :=
        (Finset.sum_biUnion hdisj_idx).symm
    _ ≤ ∑' n : ℕ, P {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω} :=
        sum_le_tsum S_idx

end Papers.arxiv_2311_15128

end
