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

public import Papers.arxiv_2311_15128.NWLA

import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Shifted Subcycle Wald Identity and Unreflected NWLA-CuSum Stopping Time

Formalization under standard Lean axioms of the shifted subcycle Wald identity for `w`-dependent
sliding-window increments and finite-expectation analysis of `τ_u(b)` from Liang and Veeravalli
(2024): stopping-time measurability (`isStoppingTime_sInf_gt_ge`,
`isStoppingTime_nwlaUnreflectedStoppingTime`), `(w + 1)`-subcycle Wald identity up to `τ + w + 1`
(`integral_subcycle_shifted_sum_eq`, `integral_nwlaUnreflectedWalk_add_succ_eq`,
`integral_nwla_logRatio_sq_add_succ_eq`), and finite expectation `E_1[τ_u(b)] < ∞`
(`lintegral_nwlaUnreflectedStoppingTime_ne_top`).

## Main declarations

* `Papers.arxiv_2311_15128.isStoppingTime_sInf_gt_ge`,
  `Papers.arxiv_2311_15128.isStoppingTime_nwlaUnreflectedStoppingTime`.
* `Papers.arxiv_2311_15128.integral_subcycle_shifted_sum_eq`,
  `Papers.arxiv_2311_15128.lintegral_nwlaUnreflectedStoppingTime_ne_top`,
  `Papers.arxiv_2311_15128.integral_nwlaUnreflectedWalk_add_succ_eq`.
* `Papers.arxiv_2311_15128.nwlaIncrement_self_sq_eq`,
  `Papers.arxiv_2311_15128.integral_nwla_logRatio_sq_add_succ_eq`.

## Source correspondence

From `main.tex`: Lemma IV.4 (`\label{lem:wla_stop}`, lines
773–802) and Lemma IV.5 (`\label{lem:delay_wla}`, `\eqref{eq:extended_wald}`,
`\eqref{eq:extended_wald_l2}`, lines 1497–1544).

## Formalization Notes

Optional sampling for `Y_i = E_1[U_i - (i - w) Î | ℱ_{i-w}]` requires the shifted index
`τ_u(b) + w + 1` rather than `τ_u(b)`; see `README.md#formalization-notes`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)

section ShiftedSubcycleWald

variable {d : ℕ} {μ : Measure (ObsSpace d)}

private lemma nwlaIncrement_seqShift' (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    {w n : ℕ} (hwn : w < n) (s : ℕ) (ω : TrajSpace d) :
    nwlaIncrement p₀ T w n (seqShift s ω) = nwlaIncrement p₀ T w (s + n) ω := by
  have hwin : windowEstimate T w n (seqShift s ω) = windowEstimate T w (s + n) ω := by
    ext x; rw [windowEstimate_apply, windowEstimate_apply]
    refine congrArg (fun u ↦ T w u x) (funext fun j : Fin w ↦ ?_)
    change (seqShift s ω) (n - w + j.1 - 1) = ω (s + n - w + j.1 - 1)
    rw [seqShift_apply]; congr 1; omega
  have hobs : seqObs d n (seqShift s ω) = seqObs d (s + n) ω := by
    change (seqShift s ω) (n - 1) = ω (s + n - 1); rw [seqShift_apply]; congr 1; omega
  rw [nwlaIncrement_apply, nwlaIncrement_apply, hwin, hobs]

private lemma measurable_nwlaIncrement_obsFiltration' {p₀ : ObsSpace d → ℝ}
    (hp₀ : Measurable p₀) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w n : ℕ} (hw : 1 ≤ w) (hwn : w < n) :
    Measurable[obsFiltration d n] (nwlaIncrement p₀ T w n) := by
  have hobs : Measurable[obsFiltration d n] (seqObs d n) :=
    measurable_seqObs_obsFiltration (by omega) le_rfl
  have htup : Measurable[obsFiltration d n]
      (fun ω : TrajSpace d ↦ fun j : Fin w ↦ seqObs d (n - w + j.1) ω) :=
    @Measurable.of_eval _ _ _ (obsFiltration d n) _ _ fun j ↦
      measurable_seqObs_obsFiltration (by omega) (by omega)
  exact Real.measurable_log.comp
    (((hT.measurable_uncurry hw).comp (htup.prodMk hobs)).div (hp₀.comp hobs))

private lemma measurable_nwlaIncrement' {p₀ : ObsSpace d → ℝ} (hp₀ : Measurable p₀)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w n : ℕ} (hw : 1 ≤ w) (hwn : w < n) :
    Measurable (nwlaIncrement p₀ T w n) :=
  (measurable_nwlaIncrement_obsFiltration' hp₀ hT hw hwn).mono
    ((obsFiltration d).le n) le_rfl

private lemma measurable_nwlaUnreflectedWalk_obsFiltration {p₀ : ObsSpace d → ℝ}
    (hp₀ : Measurable p₀) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w) (n : ℕ) :
    Measurable[obsFiltration d n] (nwlaUnreflectedWalk p₀ T w n) := by
  induction n with
  | zero => exact @measurable_const ℝ (TrajSpace d) _ (obsFiltration d 0) 0
  | succ k ih =>
    by_cases hkw : k + 1 ≤ w
    · rw [show nwlaUnreflectedWalk p₀ T w (k + 1) = fun _ ↦ 0 from
        funext fun ω ↦ nwlaUnreflectedWalk_of_le p₀ T hkw ω]
      exact @measurable_const ℝ (TrajSpace d) _ (obsFiltration d (k + 1)) 0
    · rw [show nwlaUnreflectedWalk p₀ T w (k + 1) =
          fun ω ↦ nwlaUnreflectedWalk p₀ T w k ω + nwlaIncrement p₀ T w (k + 1) ω from
        funext fun ω ↦ nwlaUnreflectedWalk_succ_of_gt p₀ T (not_le.mp hkw) ω]
      exact (ih.mono ((obsFiltration d).mono (Nat.le_succ k)) le_rfl).add
        (measurable_nwlaIncrement_obsFiltration' hp₀ hT hw (not_le.mp hkw))

/-- Any hitting time `inf {n > w₀ : b ≤ u n ω}` of an `obsFiltration d`-adapted process `u` is
an `obsFiltration d`-stopping time. -/
theorem isStoppingTime_sInf_gt_ge {u : ℕ → TrajSpace d → ℝ}
    (hu : ∀ n, Measurable[obsFiltration d n] (u n)) (w₀ : ℕ) (b : ℝ) :
    IsStoppingTime (obsFiltration d)
      (fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | w₀ < n ∧ b ≤ u n ω})) := by
  intro m
  let τ : TrajSpace d → WithTop ℕ :=
    fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | w₀ < n ∧ b ≤ u n ω})
  change MeasurableSet[obsFiltration d m] {ω | τ ω ≤ (m : WithTop ℕ)}
  have heq : {ω : TrajSpace d | τ ω ≤ (m : WithTop ℕ)} =
      ⋃ k ∈ Finset.Ioc w₀ m, {ω | b ≤ u k ω} := by
    ext ω; simp only [τ, mem_ofPred_eq, mem_iUnion, Finset.mem_Ioc]; constructor
    · intro hle; by_contra! hall
      have hgt : ((m + 1 : ℕ) : WithTop ℕ) ≤ τ ω := by
        refine le_sInf ?_; rintro _ ⟨k, ⟨hwk, hkU⟩, rfl⟩
        exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun hkm ↦
          not_le_of_gt (hall k ⟨hwk, hkm⟩) hkU))
      exact (not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m))) (hgt.trans hle)
    · rintro ⟨k, ⟨hwk, hkm⟩, hkU⟩
      exact (sInf_le <| Set.mem_image_of_mem _
        (show w₀ < k ∧ b ≤ u k ω from ⟨hwk, hkU⟩)).trans (WithTop.coe_le_coe.mpr hkm)
  rw [heq]
  exact MeasurableSet.biUnion (Finset.Ioc w₀ m).countable_toSet fun k hk ↦
    ((obsFiltration d).mono (Finset.mem_Ioc.mp hk).2) _ (measurableSet_Ici.preimage (hu k))

/-- `nwlaUnreflectedStoppingTime p₀ T w b` is an `obsFiltration d`-stopping time. -/
theorem isStoppingTime_nwlaUnreflectedStoppingTime {p₀ : ObsSpace d → ℝ}
    (hp₀ : Measurable p₀) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w) (b : ℝ) :
    IsStoppingTime (obsFiltration d) (nwlaUnreflectedStoppingTime p₀ T w b) :=
  isStoppingTime_sInf_gt_ge (measurable_nwlaUnreflectedWalk_obsFiltration hp₀ hT hw) w b

private lemma sum_subcycle_partition {M : Type*} [AddCommMonoid M] (w m : ℕ) (f : ℕ → M) :
    ∑ j : Fin (w + 1), ∑ ℓ ∈ Finset.range ((m + w + 1 - j.1) / (w + 1)),
        f ((w + 1) * ℓ + j.1) =
      ∑ i ∈ Finset.range (m + 1), f i := by
  let g : Fin (w + 1) → ℕ → M := fun j ℓ ↦ f ((w + 1) * ℓ + j.1)
  change ∑ j ∈ (Finset.univ : Finset (Fin (w + 1))),
    ∑ ℓ ∈ Finset.range ((m + w + 1 - j.1) / (w + 1)), g j ℓ = _
  rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun p _ ↦ (w + 1) * p.2 + p.1.1)
    (fun i _ ↦ ⟨⟨i % (w + 1), Nat.mod_lt i (Nat.succ_pos w)⟩, i / (w + 1)⟩)
    (fun p hp ↦ ?_) (fun i hi ↦ ?_) (fun p _ ↦ ?_) (fun i _ ↦ ?_) (fun _ _ ↦ rfl)
  · rcases Finset.mem_sigma.mp hp with ⟨_, hℓ⟩
    rw [Finset.mem_range] at hℓ ⊢
    have hmul : (p.2 + 1) * (w + 1) ≤ m + w + 1 - p.1.1 :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos w)).mp hℓ
    have h_eq : (p.2 + 1) * (w + 1) = (w + 1) * p.2 + (w + 1) := by ring
    have hp1 : p.1.1 < w + 1 := p.1.2
    omega
  · rw [Finset.mem_range] at hi
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
    dsimp only
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (Nat.succ_pos w), Nat.succ_eq_add_one,
      Nat.add_mul, one_mul, mul_comm (i / (w + 1)) (w + 1)]
    have hmod := Nat.div_add_mod i (w + 1)
    have hlt := Nat.mod_lt i (Nat.succ_pos w)
    omega
  · refine Sigma.ext ?_ (heq_of_eq ?_)
    · apply Fin.ext; dsimp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.2]
    · simp only
      rw [Nat.mul_add_div (Nat.succ_pos w), Nat.div_eq_of_lt p.1.2, add_zero]
  · simp only [Nat.div_add_mod]

private lemma sum_subcycle_card (w m : ℕ) :
    ∑ j : Fin (w + 1), (m + w + 1 - j.1) / (w + 1) = m + 1 := by
  simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] using
    sum_subcycle_partition w m (fun _ ↦ (1 : ℕ))

/-- **Subcycle shifted Wald identity**: for any `obsFiltration d`-stopping time `τ` with
`E_1[τ] < ∞` and measurable `g : ℝ → ℝ` satisfying `g (nwlaIncrement q T w (w + 1)) ∈ L¹(ℙ_1)`,
the shifted sum `∑_{i=0}^{τ} g (nwlaIncrement q T w (w + 1 + i))` is `ℙ_1`-integrable and has
expectation `E_1[g (nwlaIncrement q T w (w + 1))] * (E_1[τ] + 1)`. -/
theorem integral_subcycle_shifted_sum_eq {p₁ q : ObsSpace d → ℝ}
    (hp₁ : IsProbDensity μ p₁) (hq : Measurable q)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w)
    {g : ℝ → ℝ} (hg : Measurable g)
    (hint : Integrable (fun ω ↦ g (nwlaIncrement q T w (w + 1) ω)) (iidSeqMeasure μ p₁))
    {τ : TrajSpace d → WithTop ℕ} (hτ : IsStoppingTime (obsFiltration d) τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂iidSeqMeasure μ p₁ ≠ ⊤) :
    Integrable (fun ω ↦ ∑ i ∈ Finset.range ((τ ω).untopA + 1),
      g (nwlaIncrement q T w (w + 1 + i) ω)) (iidSeqMeasure μ p₁) ∧
    ∫ ω, (∑ i ∈ Finset.range ((τ ω).untopA + 1),
      g (nwlaIncrement q T w (w + 1 + i) ω)) ∂iidSeqMeasure μ p₁ =
      (∫ ω, g (nwlaIncrement q T w (w + 1) ω) ∂iidSeqMeasure μ p₁) *
        ((∫⁻ ω, ENat.toENNReal (τ ω) ∂iidSeqMeasure μ p₁).toReal + 1) := by
  let P₁ := iidSeqMeasure μ p₁
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  let X : ℕ → TrajSpace d → ℝ := fun k ω ↦ g (nwlaIncrement q T w (w + 1 + k) ω)
  have hX_eq_shift (k : ℕ) : X k = (fun ω ↦ g (nwlaIncrement q T w (w + 1) ω)) ∘ seqShift k := by
    ext ω; dsimp only [X, Function.comp_apply]
    rw [nwlaIncrement_seqShift' q T (by omega), add_comm k (w + 1)]
  have hX_meas (k : ℕ) : Measurable (X k) :=
    hg.comp (measurable_nwlaIncrement' hq hT hw (by omega))
  have hae_fin : ∀ᵐ ω ∂P₁, τ ω ≠ ⊤ := hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_int
  let subIdx (j : Fin (w + 1)) (t : WithTop ℕ) : WithTop ℕ := match t with
    | ⊤ => ⊤
    | (m : ℕ) => (((m + w + 1 - j.1) / (w + 1) : ℕ) : WithTop ℕ)
  have hsub (j : Fin (w + 1)) :
      Integrable (fun ω ↦ ∑ ℓ ∈ Finset.range (((τ ω).untopA + w + 1 - j.1) / (w + 1)),
        X ((w + 1) * ℓ + j.1) ω) P₁ ∧
      (∫ ω, (∑ ℓ ∈ Finset.range (((τ ω).untopA + w + 1 - j.1) / (w + 1)),
        X ((w + 1) * ℓ + j.1) ω) ∂P₁) =
        (∫ ω, X 0 ω ∂P₁) * (∫⁻ ω, ENat.toENNReal (subIdx j (τ ω)) ∂P₁).toReal ∧
      (∫⁻ ω, ENat.toENNReal (subIdx j (τ ω)) ∂P₁) ≠ ⊤ := by
    let ℋ : Filtration ℕ (inferInstance : MeasurableSpace (TrajSpace d)) :=
      { seq := fun ℓ ↦ obsFiltration d ((w + 1) * ℓ + j.1)
        mono' := fun _ _ hℓ ↦
          (obsFiltration d).mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ hℓ) _)
        le' := fun ℓ ↦ (obsFiltration d).le _ }
    let Y : ℕ → TrajSpace d → ℝ := fun ℓ ω ↦ X ((w + 1) * ℓ + j.1) ω
    let σ : TrajSpace d → WithTop ℕ := fun ω ↦ subIdx j (τ ω)
    have hY_sm (ℓ : ℕ) : StronglyMeasurable[ℋ (ℓ + 1)] (Y ℓ) := by
      have hidx : (w + 1) * ℓ + j.1 + w + 1 ≤ (w + 1) * (ℓ + 1) + j.1 := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      exact (hg.comp (measurable_nwlaIncrement_obsFiltration' hq hT hw (by omega))).mono
        ((obsFiltration d).mono (by change w + 1 + ((w + 1) * ℓ + j.1) ≤ _; omega)) le_rfl
        |>.stronglyMeasurable
    have hY_indep (ℓ : ℕ) : Indep (ℋ ℓ) (MeasurableSpace.comap (Y ℓ) inferInstance) P₁ := by
      have hle : MeasurableSpace.comap (Y ℓ) inferInstance ≤
          MeasurableSpace.comap (seqShift ((w + 1) * ℓ + j.1)) inferInstance := by
        rw [show Y ℓ = (fun ω ↦ g (nwlaIncrement q T w (w + 1) ω)) ∘
            seqShift ((w + 1) * ℓ + j.1) from hX_eq_shift _]
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          (hg.comp (measurable_nwlaIncrement' hq hT hw (Nat.lt_succ_self w))).comap_le
      exact indep_of_indep_of_le_right
        (indep_obsFiltration_seqShift_iidSeqMeasure hp₁ ((w + 1) * ℓ + j.1)) hle
    have hY_id (ℓ : ℕ) : IdentDistrib (Y ℓ) (Y 0) P₁ P₁ := by
      have hid (k : ℕ) : IdentDistrib (X k) (X 0) P₁ P₁ := by
        rw [hX_eq_shift k, show X 0 = fun ω ↦ g (nwlaIncrement q T w (w + 1) ω) from by
          ext ω; simp [X]]
        exact IdentDistrib.comp ⟨(measurable_seqShift k).aemeasurable, aemeasurable_id,
          by simpa using map_seqShift_iidSeqMeasure hp₁ k⟩
          (hg.comp (measurable_nwlaIncrement' hq hT hw (Nat.lt_succ_self w)))
      exact (hid _).trans (hid _).symm
    have hY0_int : Integrable (Y 0) P₁ := by
      have heq : Y 0 = (fun ω ↦ g (nwlaIncrement q T w (w + 1) ω)) ∘ seqShift j.1 := by
        ext ω; dsimp only [Y, X, Function.comp_apply]
        rw [Nat.mul_zero, zero_add, nwlaIncrement_seqShift' q T (by omega), add_comm j.1 (w + 1)]
      rw [heq]
      refine (integrable_map_measure
        (hg.comp (measurable_nwlaIncrement' hq hT hw (Nat.lt_succ_self w))).aestronglyMeasurable
        (measurable_seqShift j.1).aemeasurable).mp ?_
      rw [map_seqShift_iidSeqMeasure hp₁ j.1]; exact hint
    have hσ_st : IsStoppingTime ℋ σ := by
      intro L
      let M : ℕ := (w + 1) * L + j.1
      have hset : {ω : TrajSpace d | σ ω ≤ (L : WithTop ℕ)} = {ω | τ ω < (M : WithTop ℕ)} := by
        ext ω; simp only [mem_ofPred_eq, σ, subIdx]
        cases τ ω with
        | top => simp
        | coe m =>
          change (((m + w + 1 - j.1) / (w + 1) : ℕ) : WithTop ℕ) ≤ (L : WithTop ℕ) ↔
            (m : WithTop ℕ) < (M : WithTop ℕ)
          norm_cast
          rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos w), Nat.succ_eq_add_one,
            Nat.add_sub_cancel]
          dsimp only [M]; have hj := j.2; omega
      change MeasurableSet[ℋ L] {ω | σ ω ≤ (L : WithTop ℕ)}
      rw [hset]
      change MeasurableSet[obsFiltration d M] {ω | τ ω < (M : WithTop ℕ)}
      rcases eq_or_ne M 0 with hM0 | hMne
      · have hemp : {ω : TrajSpace d | τ ω < (M : WithTop ℕ)} = ∅ := by
          ext ω; simp [hM0]
        rw [hemp]; exact @MeasurableSet.empty _ (obsFiltration d M)
      · have heq : {ω : TrajSpace d | τ ω < (M : WithTop ℕ)} =
            {ω | τ ω ≤ ((M - 1 : ℕ) : WithTop ℕ)} := by
          ext ω; simp only [mem_ofPred_eq]; cases τ ω with
          | top => simp
          | coe m =>
            have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hMne
            change ((m : WithTop ℕ) < (M : WithTop ℕ)) ↔
              ((m : WithTop ℕ) ≤ ((M - 1 : ℕ) : WithTop ℕ))
            rw [Nat.cast_lt, Nat.cast_le]
            omega
        rw [heq]; exact ((obsFiltration d).mono (Nat.sub_le M 1)) _ (hτ (M - 1))
    have hσ_le : ∀ ω, ENat.toENNReal (σ ω) ≤ ENat.toENNReal (τ ω) + 1 := fun ω ↦ by
      dsimp only [σ, subIdx]; cases τ ω with
      | top => simp
      | coe m =>
        change (((m + w + 1 - j.1) / (w + 1) : ℕ) : ℝ≥0∞) ≤ (m : ℝ≥0∞) + 1
        have hsub_le : m + w + 1 - j.1 ≤ m + w + 1 := Nat.sub_le _ _
        have hdiv : (m + w + 1 - j.1) / (w + 1) ≤ m + 1 := by
          rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos w)]; nlinarith
        exact_mod_cast hdiv
    have hσ_int : ∫⁻ ω, ENat.toENNReal (σ ω) ∂P₁ ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hτ_int, ENNReal.one_ne_top⟩) ?_
      calc ∫⁻ ω, ENat.toENNReal (σ ω) ∂P₁
          ≤ ∫⁻ ω, (ENat.toENNReal (τ ω) + 1) ∂P₁ := lintegral_mono hσ_le
        _ = (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₁) + 1 := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, one_mul]
    have hint_sv := integrable_stoppedValue_partialSumProcess_of_indep
      hY_sm hY_indep hY_id hY0_int hσ_st hσ_int
    have heq_sv := integral_stoppedValue_partialSumProcess_of_indep
      hY_sm hY_indep hY_id hY0_int hσ_st hσ_int
    have hae_sv : stoppedValue (partialSumProcess Y) σ =ᵐ[P₁]
        fun ω ↦ ∑ ℓ ∈ Finset.range (((τ ω).untopA + w + 1 - j.1) / (w + 1)),
          X ((w + 1) * ℓ + j.1) ω := by
      filter_upwards [hae_fin] with ω hω
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
      have hσ_eq : σ ω = (((m + w + 1 - j.1) / (w + 1) : ℕ) : WithTop ℕ) := by
        dsimp only [σ, subIdx]; rw [← hm]
      have hσ_ut : (σ ω).untopA = (m + w + 1 - j.1) / (w + 1) := by rw [hσ_eq]; rfl
      have hm_ut : (τ ω).untopA = m := by rw [← hm]; rfl
      change partialSumProcess Y (σ ω).untopA ω = _
      rw [hσ_ut, hm_ut, partialSumProcess_def]
    have hY0_eq : ∫ ω, Y 0 ω ∂P₁ = ∫ ω, X 0 ω ∂P₁ := by
      have heq : (fun ω ↦ Y 0 ω) = fun ω ↦ X 0 (seqShift j.1 ω) := by
        ext ω; dsimp only [Y, X]; rw [Nat.mul_zero, zero_add, add_zero,
          nwlaIncrement_seqShift' q T (by omega), add_comm j.1 (w + 1)]
      rw [heq, ← integral_map (measurable_seqShift j.1).aemeasurable
        (hX_meas 0).aestronglyMeasurable, map_seqShift_iidSeqMeasure hp₁ j.1]
    refine ⟨hint_sv.congr hae_sv, ?_, hσ_int⟩
    rw [← integral_congr_ae hae_sv]
    exact heq_sv.trans (congrArg (· * _) hY0_eq)
  have hsum_int : Integrable (fun ω ↦ ∑ i ∈ Finset.range ((τ ω).untopA + 1), X i ω) P₁ := by
    have heq_sum : (fun ω ↦ ∑ i ∈ Finset.range ((τ ω).untopA + 1), X i ω) =
        fun ω ↦ ∑ j : Fin (w + 1),
          ∑ ℓ ∈ Finset.range (((τ ω).untopA + w + 1 - j.1) / (w + 1)),
            X ((w + 1) * ℓ + j.1) ω := by
      ext ω; exact (sum_subcycle_partition w (τ ω).untopA (fun i ↦ X i ω)).symm
    rw [heq_sum]
    exact integrable_finsetSum Finset.univ fun j _ ↦ (hsub j).1
  have hsum_enn : (∑ j : Fin (w + 1), ∫⁻ ω, ENat.toENNReal (subIdx j (τ ω)) ∂P₁) =
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₁) + 1 := by
    have hmeas_j (j : Fin (w + 1)) : Measurable (fun ω ↦ ENat.toENNReal (subIdx j (τ ω))) :=
      (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal (subIdx j t))).comp
        hτ.measurable'
    rw [← lintegral_finsetSum Finset.univ fun j _ ↦ hmeas_j j]
    have hae_sum : (fun ω ↦ ∑ j : Fin (w + 1), ENat.toENNReal (subIdx j (τ ω))) =ᵐ[P₁]
        fun ω ↦ ENat.toENNReal (τ ω) + 1 := by
      filter_upwards [hae_fin] with ω hω
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
      have hterm_sum :
          (∑ j : Fin (w + 1), ENat.toENNReal (subIdx j (τ ω))) =
            ∑ j : Fin (w + 1), (((m + w + 1 - j.1) / (w + 1) : ℕ) : ℝ≥0∞) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hm' : (m : WithTop ℕ) = τ ω := hm
        rw [← hm']
        change ENat.toENNReal (((m + w + 1 - j.1) / (w + 1) : ℕ) : ℕ∞) = _
        exact ENat.toENNReal_coe _
      have hrhs_enn : ENat.toENNReal (τ ω) = (m : ℝ≥0∞) := by
        have hm' : (m : WithTop ℕ) = τ ω := hm
        rw [← hm']
        change ENat.toENNReal (m : ℕ∞) = (m : ℝ≥0∞)
        exact ENat.toENNReal_coe m
      rw [hterm_sum, hrhs_enn]
      norm_cast
      exact sum_subcycle_card w m
    rw [lintegral_congr_ae hae_sum, lintegral_add_right _ measurable_const, lintegral_const,
      measure_univ, one_mul]
  have hsum_real : (∑ j : Fin (w + 1), (∫⁻ ω, ENat.toENNReal (subIdx j (τ ω)) ∂P₁).toReal) =
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₁).toReal + 1 := by
    rw [← ENNReal.toReal_sum fun j _ ↦ (hsub j).2.2, hsum_enn,
      ENNReal.toReal_add hτ_int ENNReal.one_ne_top, ENNReal.toReal_one]
  refine ⟨hsum_int, ?_⟩
  have heq_sum : (fun ω ↦ ∑ i ∈ Finset.range ((τ ω).untopA + 1), X i ω) =
      fun ω ↦ ∑ j : Fin (w + 1), ∑ ℓ ∈ Finset.range (((τ ω).untopA + w + 1 - j.1) / (w + 1)),
        X ((w + 1) * ℓ + j.1) ω := by
    ext ω; exact (sum_subcycle_partition w (τ ω).untopA (fun i ↦ X i ω)).symm
  rw [heq_sum, integral_finsetSum Finset.univ fun j _ ↦ (hsub j).1]
  simp_rw [(hsub _).2.1, ← Finset.mul_sum, hsum_real]
  rfl

/-- **Finite expectation of the unreflected stopping time**: when `Î > 0` and
`Ẑ^w_{w + 1} ∈ L¹(ℙ_1)`, `E_1[τ_u(b)] < ∞` for every `b : ℝ`. -/
theorem lintegral_nwlaUnreflectedStoppingTime_ne_top {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : Measurable p₀) (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w)
    (hdrift : 0 < nwlaMeanDrift μ p₀ p₁ T w)
    (hint : Integrable (nwlaIncrement p₀ T w (w + 1)) (iidSeqMeasure μ p₁)) (b : ℝ) :
    ∫⁻ ω, ENat.toENNReal (nwlaUnreflectedStoppingTime p₀ T w b ω) ∂iidSeqMeasure μ p₁ ≠ ⊤ := by
  let P₁ := iidSeqMeasure μ p₁
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  let Ihat := nwlaMeanDrift μ p₀ p₁ T w
  have ht_trunc : Tendsto (fun M : ℕ ↦ ∫ ω, min (nwlaIncrement p₀ T w (w + 1) ω) (M : ℝ) ∂P₁)
      atTop (𝓝 Ihat) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ |nwlaIncrement p₀ T w (w + 1) ω|)
      (fun M ↦ ((measurable_nwlaIncrement' hp₀ hT hw (Nat.lt_succ_self w)).min
        measurable_const).aestronglyMeasurable) hint.abs
      (fun M ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        rcases le_total (nwlaIncrement p₀ T w (w + 1) ω) (M : ℝ) with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, abs_of_nonneg (Nat.cast_nonneg M),
            abs_of_nonneg ((Nat.cast_nonneg M).trans h)]
          exact h)
      (Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (Nat.ceil (nwlaIncrement p₀ T w (w + 1) ω))] with M hM
        exact (min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hM))).symm))
  obtain ⟨M, hMI, _⟩ := ((ht_trunc.eventually (Ioi_mem_nhds (by linarith : Ihat / 2 < Ihat))).mono
    (fun _ h ↦ h.le) |>.and (eventually_ge_atTop 1)).exists
  let gM : ℝ → ℝ := fun x ↦ min x (M : ℝ)
  have hgM_meas : Measurable gM := measurable_id.min measurable_const
  have hgM_int : Integrable (fun ω ↦ gM (nwlaIncrement p₀ T w (w + 1) ω)) P₁ :=
    hint.abs.mono' (hgM_meas.comp (measurable_nwlaIncrement' hp₀ hT hw
      (Nat.lt_succ_self w))).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; dsimp only [gM]
    rcases le_total (nwlaIncrement p₀ T w (w + 1) ω) (M : ℝ) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, abs_of_nonneg (Nat.cast_nonneg M),
        abs_of_nonneg ((Nat.cast_nonneg M).trans h)]
      exact h)
  let UM : ℕ → TrajSpace d → ℝ := fun n ω ↦
    if n ≤ w then 0 else ∑ i ∈ Finset.range (n - w), gM (nwlaIncrement p₀ T w (w + 1 + i) ω)
  let τM : TrajSpace d → WithTop ℕ :=
    fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | w < n ∧ b ≤ UM n ω})
  have hUM_le (n : ℕ) (ω : TrajSpace d) : UM n ω ≤ nwlaUnreflectedWalk p₀ T w n ω := by
    dsimp only [UM]
    split_ifs with hnw
    · rw [nwlaUnreflectedWalk_of_le p₀ T hnw]
    · have heq : n = w + (n - w) := by omega
      conv_rhs => rw [heq, nwlaUnreflectedWalk_add_eq_partialSumProcess, partialSumProcess_def]
      exact Finset.sum_le_sum fun i _ ↦ min_le_left _ _
  have hτ_le : nwlaUnreflectedStoppingTime p₀ T w b ≤ τM := fun ω ↦ by
    refine le_sInf ?_; rintro _ ⟨n, ⟨hwn, hbn⟩, rfl⟩
    exact sInf_le (Set.mem_image_of_mem _ ⟨hwn, hbn.trans (hUM_le n ω)⟩)
  have hUM_meas (n : ℕ) : Measurable[obsFiltration d n] (UM n) := by
    dsimp only [UM]; split_ifs with hnw
    · exact @measurable_const ℝ (TrajSpace d) _ (obsFiltration d n) 0
    · exact Finset.measurable_sum _ fun i hi ↦
        (hgM_meas.comp (measurable_nwlaIncrement_obsFiltration' hp₀ hT hw (by omega))).mono
          ((obsFiltration d).mono (by rw [Finset.mem_range] at hi; omega)) le_rfl
  have hτM_st : IsStoppingTime (obsFiltration d) τM := isStoppingTime_sInf_gt_ge hUM_meas w b
  let C : ℝ := (max b 0 + ((w + 2 : ℕ) : ℝ) * (M : ℝ)) / (Ihat / 2)
  have htrunc_le (N : ℕ) :
      ∫⁻ ω, ENat.toENNReal (min (τM ω) (N : WithTop ℕ)) ∂P₁ ≤ ENNReal.ofReal C := by
    let σ : TrajSpace d → WithTop ℕ := fun ω ↦ min (τM ω) (N : WithTop ℕ)
    have hσ_st : IsStoppingTime (obsFiltration d) σ := hτM_st.min_const N
    have hσ_le : ∀ ω, σ ω ≤ (N : WithTop ℕ) := fun ω ↦ min_le_right _ _
    have hσ_int : ∫⁻ ω, ENat.toENNReal (σ ω) ∂P₁ ≠ ⊤ := by
      have hle : ∫⁻ ω, ENat.toENNReal (σ ω) ∂P₁ ≤ (N : ℝ≥0∞) := by
        calc ∫⁻ ω, ENat.toENNReal (σ ω) ∂P₁
            ≤ ∫⁻ _, (N : ℝ≥0∞) ∂P₁ := lintegral_mono fun ω ↦ ENat.toENNReal_mono (hσ_le ω)
          _ = (N : ℝ≥0∞) := by simp
      exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) hle
    obtain ⟨hsum_int, hsum_eq⟩ := integral_subcycle_shifted_sum_eq hp₁ hp₀ hT hw hgM_meas
      hgM_int hσ_st hσ_int
    have hpt_le (ω : TrajSpace d) :
        ∑ i ∈ Finset.range ((σ ω).untopA + 1), gM (nwlaIncrement p₀ T w (w + 1 + i) ω) ≤
          max b 0 + ((w + 2 : ℕ) : ℝ) * (M : ℝ) := by
      have hσ_top : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hσ_le ω)
      obtain ⟨m, hm_eq⟩ := WithTop.ne_top_iff_exists.mp hσ_top
      have hm_eq' : (m : WithTop ℕ) = σ ω := hm_eq
      have hm_ut : (σ ω).untopA = m := by rw [← hm_eq']; rfl
      have hm_lt_b : UM (m - 1) ω ≤ max b 0 := by
        by_cases hmw : m - 1 ≤ w
        · simp only [UM, hmw, ↓reduceIte, le_max_right]
        · have hlt_τM : ((m - 1 : ℕ) : WithTop ℕ) < τM ω := by
            have hm_le_τM : (m : WithTop ℕ) ≤ τM ω := by
              rw [hm_eq']; exact min_le_left _ _
            exact lt_of_lt_of_le (by norm_cast; omega) hm_le_τM
          have hnot : ¬ b ≤ UM (m - 1) ω := fun hbUM ↦
            not_le_of_gt hlt_τM (sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ)
              ⟨by omega, hbUM⟩))
          exact (not_le.mp hnot).le.trans (le_max_left b 0)
      have hsplit_sum :
          ∑ i ∈ Finset.range (m + 1), gM (nwlaIncrement p₀ T w (w + 1 + i) ω) =
            UM (m - 1) ω + ∑ i ∈ Finset.Ico (m - 1 - w) (m + 1),
              gM (nwlaIncrement p₀ T w (w + 1 + i) ω) := by
        have hsub : m - 1 - w ≤ m + 1 := by omega
        rw [← Finset.sum_range_add_sum_Ico _ hsub]
        congr 1
        dsimp only [UM]; split_ifs with hmw
        · have : m - 1 - w = 0 := by omega
          simp [this]
        · rfl
      have htail_le :
          ∑ i ∈ Finset.Ico (m - 1 - w) (m + 1), gM (nwlaIncrement p₀ T w (w + 1 + i) ω) ≤
            ((w + 2 : ℕ) : ℝ) * (M : ℝ) := by
        have hcard : (Finset.Ico (m - 1 - w) (m + 1)).card ≤ w + 2 := by
          rw [Nat.card_Ico]; omega
        calc ∑ i ∈ Finset.Ico (m - 1 - w) (m + 1), gM (nwlaIncrement p₀ T w (w + 1 + i) ω)
            ≤ ∑ _i ∈ Finset.Ico (m - 1 - w) (m + 1), (M : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
          _ = ((Finset.Ico (m - 1 - w) (m + 1)).card : ℝ) * (M : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((w + 2 : ℕ) : ℝ) * (M : ℝ) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg M)
      change ∑ i ∈ Finset.range ((σ ω).untopA + 1), _ ≤ _
      rw [hm_ut, hsplit_sum]; exact add_le_add hm_lt_b htail_le
    have hint_upper :
        (∫ ω, gM (nwlaIncrement p₀ T w (w + 1) ω) ∂P₁) *
          ((∫⁻ ω, ENat.toENNReal (σ ω) ∂P₁).toReal + 1) ≤
          max b 0 + ((w + 2 : ℕ) : ℝ) * (M : ℝ) := by
      rw [← hsum_eq]
      exact (integral_mono_ae hsum_int (integrable_const _) (Eventually.of_forall hpt_le)).trans_eq
        (by simp [probReal_univ])
    have hdrift_half : Ihat / 2 ≤ ∫ ω, gM (nwlaIncrement p₀ T w (w + 1) ω) ∂P₁ := hMI
    have hreal_le : (∫⁻ ω, ENat.toENNReal (σ ω) ∂P₁).toReal ≤ C := by
      have hnn : 0 ≤ (∫⁻ ω, ENat.toENNReal (σ ω) ∂P₁).toReal + 1 := by positivity
      have hmul : (Ihat / 2) * (∫⁻ ω, ENat.toENNReal (σ ω) ∂P₁).toReal ≤
          (Ihat / 2) * ((∫⁻ ω, ENat.toENNReal (σ ω) ∂P₁).toReal + 1) := by
        nlinarith [hdrift]
      have hmul2 : (Ihat / 2) * ((∫⁻ ω, ENat.toENNReal (σ ω) ∂P₁).toReal + 1) ≤
          max b 0 + ((w + 2 : ℕ) : ℝ) * (M : ℝ) :=
        (mul_le_mul_of_nonneg_right hdrift_half hnn).trans hint_upper
      exact (le_div_iff₀' (by linarith : 0 < Ihat / 2)).mpr (hmul.trans hmul2)
    change ∫⁻ ω, ENat.toENNReal (σ ω) ∂P₁ ≤ ENNReal.ofReal C
    rw [← ENNReal.ofReal_toReal hσ_int]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have htend := hτM_st.tendsto_lintegral_min_toENNReal P₁
  have hτM_le : ∫⁻ ω, ENat.toENNReal (τM ω) ∂P₁ ≤ ENNReal.ofReal C :=
    le_of_tendsto htend (Eventually.of_forall htrunc_le)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((lintegral_mono fun ω ↦ ENat.toENNReal_mono (hτ_le ω)).trans hτM_le)

/-- **Shifted Wald identity for NWLA unreflected walk**: for `w ≥ 1`, `Î > 0`, and
`Ẑ^w_{w + 1} ∈ L¹(ℙ_1)`, `E_1[U_{τ_u + w + 1}] = Î * (E_1[τ_u] + 1)`. -/
theorem integral_nwlaUnreflectedWalk_add_succ_eq {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : Measurable p₀) (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w)
    (hdrift : 0 < nwlaMeanDrift μ p₀ p₁ T w)
    (hint : Integrable (nwlaIncrement p₀ T w (w + 1)) (iidSeqMeasure μ p₁)) (b : ℝ) :
    Integrable (fun ω ↦ nwlaUnreflectedWalk p₀ T w
      ((nwlaUnreflectedStoppingTime p₀ T w b ω).untopA + w + 1) ω) (iidSeqMeasure μ p₁) ∧
    ∫ ω, nwlaUnreflectedWalk p₀ T w
      ((nwlaUnreflectedStoppingTime p₀ T w b ω).untopA + w + 1) ω ∂iidSeqMeasure μ p₁ =
      nwlaMeanDrift μ p₀ p₁ T w *
        ((∫⁻ ω, ENat.toENNReal (nwlaUnreflectedStoppingTime p₀ T w b ω)
          ∂iidSeqMeasure μ p₁).toReal + 1) := by
  have hτ_st := isStoppingTime_nwlaUnreflectedStoppingTime hp₀ hT hw b
  have hτ_int := lintegral_nwlaUnreflectedStoppingTime_ne_top hp₀ hp₁ hT hw hdrift hint b
  have heq : (fun ω ↦ nwlaUnreflectedWalk p₀ T w
      ((nwlaUnreflectedStoppingTime p₀ T w b ω).untopA + w + 1) ω) =
      fun ω ↦ ∑ i ∈ Finset.range ((nwlaUnreflectedStoppingTime p₀ T w b ω).untopA + 1),
        nwlaIncrement p₀ T w (w + 1 + i) ω := by
    ext ω
    rw [show (nwlaUnreflectedStoppingTime p₀ T w b ω).untopA + w + 1 =
        w + ((nwlaUnreflectedStoppingTime p₀ T w b ω).untopA + 1) by omega,
      nwlaUnreflectedWalk_add_eq_partialSumProcess, partialSumProcess_def]
  rw [heq]
  simpa only [id_eq, ← nwlaMeanDrift_def] using
    integral_subcycle_shifted_sum_eq hp₁ hp₀ hT hw measurable_id hint hτ_st hτ_int

/-- **Squared log-ratio equivalence**: `(nwlaIncrement p₁ T w n ω) ^ 2` equals
`(Real.log (p₁ (seqObs d n ω) / windowEstimate T w n ω (seqObs d n ω))) ^ 2`. -/
theorem nwlaIncrement_self_sq_eq (p₁ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w n : ℕ) (ω : TrajSpace d) :
    (nwlaIncrement p₁ T w n ω) ^ 2 =
      (Real.log (p₁ (seqObs d n ω) / windowEstimate T w n ω (seqObs d n ω))) ^ 2 := by
  rw [nwlaIncrement_apply,
    ← inv_div (windowEstimate T w n ω (seqObs d n ω)) (p₁ (seqObs d n ω)),
    Real.log_inv, neg_sq]

/-- **Shifted Wald identity for squared log-ratio errors**: for `w ≥ 1`, `Î > 0`,
`Ẑ^w_{w + 1} ∈ L¹(ℙ_1)`, and `(log (p̂^w_{w + 1}(X_{w + 1}) / p₁(X_{w + 1})))^2 ∈ L¹(ℙ_1)`,
`E_1[∑_{i=0}^{τ_u} L_{w+1+i}^2] = E_1[L_{w+1}^2] * (E_1[τ_u] + 1)`. -/
theorem integral_nwla_logRatio_sq_add_succ_eq {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : Measurable p₀) (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w)
    (hdrift : 0 < nwlaMeanDrift μ p₀ p₁ T w)
    (hint : Integrable (nwlaIncrement p₀ T w (w + 1)) (iidSeqMeasure μ p₁))
    (hint_sq : Integrable (fun ω ↦ (nwlaIncrement p₁ T w (w + 1) ω) ^ 2)
      (iidSeqMeasure μ p₁)) (b : ℝ) :
    Integrable (fun ω ↦
      ∑ i ∈ Finset.range ((nwlaUnreflectedStoppingTime p₀ T w b ω).untopA + 1),
        (nwlaIncrement p₁ T w (w + 1 + i) ω) ^ 2) (iidSeqMeasure μ p₁) ∧
    ∫ ω, (∑ i ∈ Finset.range ((nwlaUnreflectedStoppingTime p₀ T w b ω).untopA + 1),
      (nwlaIncrement p₁ T w (w + 1 + i) ω) ^ 2) ∂iidSeqMeasure μ p₁ =
      (∫ ω, (nwlaIncrement p₁ T w (w + 1) ω) ^ 2 ∂iidSeqMeasure μ p₁) *
        ((∫⁻ ω, ENat.toENNReal (nwlaUnreflectedStoppingTime p₀ T w b ω)
          ∂iidSeqMeasure μ p₁).toReal + 1) :=
  integral_subcycle_shifted_sum_eq hp₁ hp₁.measurable hT hw
    (measurable_id.pow_const 2) hint_sq
    (isStoppingTime_nwlaUnreflectedStoppingTime hp₀ hT hw b)
    (lintegral_nwlaUnreflectedStoppingTime_ne_top hp₀ hp₁ hT hw hdrift hint b)

end ShiftedSubcycleWald

end Papers.arxiv_2311_15128

end
