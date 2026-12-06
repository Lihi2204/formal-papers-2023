module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venugopal V. Veeravalli, Georgios
   Fellouris, George V. Moustakides, "Quickest Change Detection with Controlled Sensing",
   arXiv:2310.17223 (v1), https://arxiv.org/abs/2310.17223. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17223.WindowedDriftBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ConditionalExpectation

/-!
# Statement Discrepancies and Concrete Counterexamples (`README.md#formalization-notes`)

This module formalizes concrete counterexamples to three literal statements in *Quickest Change
Detection with Controlled Sensing* (`arXiv:2310.17223v1`) on genuine finite-alphabet models
satisfying `SupportEquiv`, `AssumpA1Cross`, `AssumpA1`, `AssumpA2`, and `AssumpA3`:

1. **Exploration schedule upper-bound-only (`sampling`, `paper.tex:504-509`)**:
   `unidentifiableOptModel`, `unidentifiableOptModel_assumptions`, `SamplingUpperOnly`, and
   `counterexample_sampling_upper_only` show that satisfying only the upper bound
   `SamplingUpperOnly` (`𝒩 = ∅`) violates `lem:cons` even when `ν + 2 * w ≤ n` (`n = 27`).
2. **Literal Lemma 3 (`lem:cons`, `paper.tex:664-670`) & Lemma 4 (`lemma:LB on Exp`) at
   `n = w + 1`**: `counterexModel`, `counterexModel_assumptions`, and
   `counterexample_lem_cons_and_lb_exp_at_w_succ` show that even on a `WindowExploreSet`, both
   `lem:cons` and `lemma:LB on Exp` fail at `n = w + 1`.
3. **Literal Lemma 2 (`lem:worst-case-bd`, `paper.tex:602-608`)**:
   `slowFastModel`, `switchPolicy`, `slowFastModel_assumptions`, and `counterexample_worst_case_bd`
   show that `⨆ a₁, E_{1,A}^θ[T | A_1 = a₁] < 𝒥_θ(A, T)` for a time-varying policy.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2310.17223».SamplingUpperOnly`,
  `Papers.«arxiv-2310.17223».unidentifiableOptModel`,
  `Papers.«arxiv-2310.17223».unidentifiableOptModel_assumptions`,
  `Papers.«arxiv-2310.17223».counterexample_sampling_upper_only`.
* `Papers.«arxiv-2310.17223».counterexModel`,
  `Papers.«arxiv-2310.17223».counterexModel_assumptions`,
  `Papers.«arxiv-2310.17223».counterexample_lem_cons_and_lb_exp_at_w_succ`.
* `Papers.«arxiv-2310.17223».slowFastModel`, `Papers.«arxiv-2310.17223».switchPolicy`,
  `Papers.«arxiv-2310.17223».slowFastModel_assumptions`,
  `Papers.«arxiv-2310.17223».counterexample_worst_case_bd`.
-/

open Filter InformationTheory MeasureTheory PaperLib.MeasureTheory PaperLib.ProbabilityTheory
  Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Topology

public section

namespace Papers.arxiv_2310_17223

/-! ### Shared finite-alphabet and trajectory probability helpers -/

section Helpers

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private lemma enat_toENNReal_eq_tsum_indicator' (t : WithTop ℕ) :
    ENat.toENNReal t = ∑' m : ℕ, if (m : WithTop ℕ) < t then (1 : ℝ≥0∞) else 0 := by
  cases t with
  | top =>
    have hlt : ∀ m : ℕ, (m : WithTop ℕ) < (⊤ : WithTop ℕ) := fun _ ↦ WithTop.coe_lt_top _
    simp only [hlt, ↓reduceIte]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe k =>
    have hcoe : ENat.toENNReal (WithTop.some k) = (k : ℝ≥0∞) := ENat.toENNReal_coe k
    have hsum : (∑ m ∈ Finset.range k,
        if (m : WithTop ℕ) < (WithTop.some k) then (1 : ℝ≥0∞) else 0) = (k : ℝ≥0∞) := by
      rw [Finset.sum_congr rfl fun m hm ↦
        ite_eq_left (by simpa [Finset.mem_range] using hm)]
      simp
    rw [hcoe, tsum_eq_sum (s := Finset.range k) fun m hm ↦ by
      simp [Nat.le_of_not_lt (Finset.mem_range.not.mp hm)], hsum]

private lemma lintegral_enat_toENNReal_eq_tsum' {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {τ : Ω → WithTop ℕ} (hτ : Measurable τ) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂P = ∑' m : ℕ, P {ω | (m : WithTop ℕ) < τ ω} := by
  have hmeas (m : ℕ) : MeasurableSet {ω | (m : WithTop ℕ) < τ ω} :=
    measurableSet_lt measurable_const hτ
  have hpt : ∀ ω, ENat.toENNReal (τ ω) =
      ∑' m : ℕ, {x | (m : WithTop ℕ) < τ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := fun ω ↦ by
    rw [enat_toENNReal_eq_tsum_indicator']
    congr 1 with m
    by_cases h : (m : WithTop ℕ) < τ ω <;> simp [h]
  simp_rw [hpt]
  rw [lintegral_tsum fun m ↦ (measurable_const.indicator (hmeas m)).aemeasurable]
  refine tsum_congr fun m ↦ ?_
  rw [lintegral_indicator (hmeas m), setLIntegral_const, one_mul]

private def boolDensity (p q : ℝ) : Bool → ℝ := fun x ↦ if x then p else q

private lemma count_lintegral_boolDensity {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) :
    ∫⁻ x : Bool, ENNReal.ofReal (boolDensity p q x) ∂Measure.count = 1 := by
  rw [lintegral_fintype, Fintype.sum_bool]
  simp only [Measure.count_singleton, mul_one, boolDensity, ↓reduceIte, Bool.false_eq_true]
  rw [← ENNReal.ofReal_add hp hq, hpq, ENNReal.ofReal_one]

private lemma bool_preStepMeasure_singleton {𝔸 Θ : Type*}
    (M : DensityModel (Measure.count : Measure Bool) 𝔸 Θ) (a : 𝔸) (x : Bool) :
    M.preStepMeasure a {x} = ENNReal.ofReal (M.fPre a x) := by
  rw [DensityModel.preStepMeasure_def, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac]

private lemma bool_postStepMeasure_singleton {𝔸 Θ : Type*}
    (M : DensityModel (Measure.count : Measure Bool) 𝔸 Θ) (θ : Θ) (a : 𝔸) (x : Bool) :
    M.postStepMeasure θ a {x} = ENNReal.ofReal (M.fPost θ a x) := by
  rw [DensityModel.postStepMeasure_def, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac]

private lemma bool_crossLLRMean_eq {𝔸 Θ : Type*}
    (M : DensityModel (Measure.count : Measure Bool) 𝔸 Θ) (θ u : Θ) (a : 𝔸) :
    crossLLRMean M θ u a =
      M.fPost θ a true * Real.log (M.fPost u a true / M.fPre a true) +
        M.fPost θ a false * Real.log (M.fPost u a false / M.fPre a false) := by
  rw [crossLLRMean_eq_integral_lam, integral_count, Fintype.sum_bool]

private lemma bool_klStep_eq {𝔸 Θ : Type*}
    (M : DensityModel (Measure.count : Measure Bool) 𝔸 Θ) (hsupp : M.SupportEquiv)
    (hA1 : AssumpA1 M) (θ : Θ) (a : 𝔸) :
    klStep M θ a =
      M.fPost θ a true * Real.log (M.fPost θ a true / M.fPre a true) +
        M.fPost θ a false * Real.log (M.fPost θ a false / M.fPre a false) := by
  rw [(klStep_ne_top_and_eq_integral hsupp hA1 θ a).2, ← crossLLRMean_def]
  exact bool_crossLLRMean_eq M θ θ a

private lemma bool_bhatCoeff_eq {𝔸 Θ : Type*}
    (M : DensityModel (Measure.count : Measure Bool) 𝔸 Θ) (hsupp : M.SupportEquiv)
    (θ θ' : Θ) (a : 𝔸) :
    bhatCoeff M θ θ' a =
      Real.sqrt (M.fPost θ a true * M.fPost θ' a true) +
        Real.sqrt (M.fPost θ a false * M.fPost θ' a false) := by
  rw [bhatCoeff_eq_integral_lam M hsupp θ θ' a, integral_count, Fintype.sum_bool]

private lemma log_sq_le_of_bounds {t c d : ℝ} (hc : 0 < c) (hlo : c ≤ t) (hhi : t ≤ d) :
    Real.log t ^ 2 ≤ max (d - 1) (c⁻¹ - 1) ^ 2 := by
  have ht : 0 < t := hc.trans_le hlo
  have h1 : Real.log t ≤ d - 1 := (Real.log_le_sub_one_of_pos ht).trans (by linarith)
  have h2 : -(c⁻¹ - 1) ≤ Real.log t := by
    have hinv : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    have hinv_le : t⁻¹ ≤ c⁻¹ := inv_anti₀ hc hlo
    rw [Real.log_inv] at hinv; linarith
  have hmax : |Real.log t| ≤ max (d - 1) (c⁻¹ - 1) :=
    abs_le.mpr ⟨by linarith [le_max_right (d - 1) (c⁻¹ - 1)], h1.trans (le_max_left _ _)⟩
  have hsq : |Real.log t| ^ 2 ≤ max (d - 1) (c⁻¹ - 1) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hmax 2
  rwa [sq_abs] at hsq

private lemma bool_assumpA1Cross_of_bound {𝔸 Θ : Type*}
    (M : DensityModel (Measure.count : Measure Bool) 𝔸 Θ) {V : ℝ}
    (hbd : ∀ (u : Θ) (a : 𝔸) (x : Bool), Real.log (M.fPost u a x / M.fPre a x) ^ 2 < V) :
    AssumpA1Cross M := by
  rw [assumpA1Cross_iff]
  refine ⟨V, fun θ u a ↦ ⟨Integrable.of_finite, ?_⟩⟩
  let m := max (Real.log (M.fPost u a true / M.fPre a true) ^ 2)
    (Real.log (M.fPost u a false / M.fPre a false) ^ 2)
  have hpt : ∀ x : Bool, Real.log (M.fPost u a x / M.fPre a x) ^ 2 ≤ m := by
    rintro (_ | _) <;> [exact le_max_right _ _; exact le_max_left _ _]
  calc ∫ x, Real.log (M.fPost u a x / M.fPre a x) ^ 2 ∂(M.postStepMeasure θ a)
      ≤ ∫ _ : Bool, m ∂(M.postStepMeasure θ a) :=
        integral_mono Integrable.of_finite (integrable_const m) hpt
    _ = m := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ < V := max_lt (hbd u a true) (hbd u a false)

private lemma bool_klStep_pos_of_true_ne {𝔸 Θ : Type*}
    (M : DensityModel (Measure.count : Measure Bool) 𝔸 Θ) (hsupp : M.SupportEquiv)
    (hA1 : AssumpA1 M) {θ : Θ} {a : 𝔸} (hne : M.fPost θ a true ≠ M.fPre a true) :
    0 < klStep M θ a := by
  have hfin := (klStep_ne_top_and_eq_integral hsupp hA1 θ a).1
  have hne_meas : M.postStepMeasure θ a ≠ M.preStepMeasure a := fun heq ↦ by
    have htrue := congrArg (fun μ : Measure Bool ↦ (μ {true}).toReal) heq
    rw [bool_postStepMeasure_singleton, bool_preStepMeasure_singleton,
      ENNReal.toReal_ofReal (M.fPost_nonneg θ a true),
      ENNReal.toReal_ofReal (M.fPre_nonneg a true)] at htrue
    exact hne htrue
  rw [klStep_def]
  exact ENNReal.toReal_pos (by rw [ne_eq, klDiv_eq_zero_iff]; exact hne_meas) hfin

private lemma bool_klPost_pos_of_true_ne {𝔸 Θ : Type*}
    (M : DensityModel (Measure.count : Measure Bool) 𝔸 Θ) (hsupp : M.SupportEquiv)
    (hA1c : AssumpA1Cross M) {θ θ' : Θ} {a : 𝔸}
    (hne : M.fPost θ a true ≠ M.fPost θ' a true) :
    0 < klPost M θ θ' a := by
  have hfin := (klPost_ne_top_and_crossLLRMean_eq hsupp hA1c θ θ' a).1
  have hne_meas : M.postStepMeasure θ a ≠ M.postStepMeasure θ' a := fun heq ↦ by
    have htrue := congrArg (fun μ : Measure Bool ↦ (μ {true}).toReal) heq
    rw [bool_postStepMeasure_singleton, bool_postStepMeasure_singleton,
      ENNReal.toReal_ofReal (M.fPost_nonneg θ a true),
      ENNReal.toReal_ofReal (M.fPost_nonneg θ' a true)] at htrue
    exact hne htrue
  rw [klPost_def]
  exact ENNReal.toReal_pos (by rw [ne_eq, klDiv_eq_zero_iff]; exact hne_meas) hfin

private lemma trajMeasure_unifAction_randVar_eq {𝓧 𝔸 : Type*}
    [MeasurableSpace 𝓧] [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (stepLaw : ℕ → 𝔸 → Measure 𝓧) [∀ n a, IsProbabilityMeasure (stepLaw n a)]
    (A : ControlPolicy 𝓧 𝔸) (k : ℕ) (a₀ : 𝔸) :
    Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ)
        (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
        {ω | unifAction 𝔸 (randVar k ω) = a₀} = (Fintype.card 𝔸 : ℝ≥0∞)⁻¹ := by
  rw [show {ω : PathSpace 𝓧 | unifAction 𝔸 (randVar k ω) = a₀} =
      (unifAction 𝔸 ∘ randVar k) ⁻¹' {a₀} from rfl,
    ← Measure.map_apply (measurable_unifAction.comp (measurable_randVar k))
      (measurableSet_singleton a₀),
    ← Measure.map_map measurable_unifAction (measurable_randVar k),
    map_randVar_trajMeasure stepLaw A k, map_unifAction_uniform,
    uniformOn_univ, Measure.count_singleton, one_div]

private lemma trajMeasure_forall_range_unifAction_eq {𝓧 𝔸 : Type*}
    [MeasurableSpace 𝓧] [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (stepLaw : ℕ → 𝔸 → Measure 𝓧) [∀ n a, IsProbabilityMeasure (stepLaw n a)]
    (A : ControlPolicy 𝓧 𝔸) (a₀ : 𝔸) (k : ℕ) :
    Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ)
        (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
        {ω | ∀ i ∈ Finset.range k, unifAction 𝔸 (randVar i ω) = a₀} =
      (Fintype.card 𝔸 : ℝ≥0∞)⁻¹ ^ k := by
  induction k with
  | zero =>
    rw [show {ω : PathSpace 𝓧 | ∀ i ∈ Finset.range 0, unifAction 𝔸 (randVar i ω) = a₀} =
        Set.univ from by ext ω; simp, measure_univ, pow_zero]
  | succ k ih =>
    let E : Set (PathSpace 𝓧) := {ω | ∀ i ∈ Finset.range k, unifAction 𝔸 (randVar i ω) = a₀}
    let F : Set (PathSpace 𝓧) := {ω | unifAction 𝔸 (randVar k ω) = a₀}
    have hsplit : {ω : PathSpace 𝓧 | ∀ i ∈ Finset.range (k + 1),
        unifAction 𝔸 (randVar i ω) = a₀} = E ∩ F := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_range, E, F]
      exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩,
        fun ⟨h1, h2⟩ i hi ↦ (Nat.lt_succ_iff.mp hi).eq_or_lt.elim (· ▸ h2) (h1 i)⟩
    have hE_meas : MeasurableSet[preRandSigma 𝓧 k] E := by
      cases k with
      | zero => rw [show E = Set.univ from by ext ω; simp [E]]; exact MeasurableSet.univ
      | succ m =>
        let _ : MeasurableSpace (PathSpace 𝓧) := preRandSigma 𝓧 (m + 1)
        rw [show E = ⋂ i ∈ Finset.range (m + 1), {ω | unifAction 𝔸 (randVar i ω) = a₀} from by
          ext ω; simp [E]]
        refine Finset.measurableSet_biInter _ fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hr_meas : Measurable[preRandSigma 𝓧 (m + 1)] (randVar (𝓧 := 𝓧) i) := by
          rw [preRandSigma_succ, show randVar (𝓧 := 𝓧) i = fun ω ↦ (frestrictLe
              (π := fun _ : ℕ ↦ 𝓧 × ℝ) m ω ⟨i, Finset.mem_Iic.2 him⟩).2 from by
            ext ω; rw [randVar_apply, frestrictLe_apply]]
          exact measurable_snd.comp
            ((measurable_pi_apply _).comp (measurable_fst.comp (comap_measurable _)))
        exact (measurable_unifAction.comp hr_meas) (measurableSet_singleton a₀)
    have hF_meas : MeasurableSet[MeasurableSpace.comap (randVar k) inferInstance] F :=
      ⟨unifAction 𝔸 ⁻¹' {a₀}, measurable_unifAction (measurableSet_singleton a₀), rfl⟩
    have hind := indep_preRandSigma_randVar_trajMeasure stepLaw A k
    rw [Indep_iff] at hind
    rw [hsplit, hind E F hE_meas hF_meas,
      ih, trajMeasure_unifAction_randVar_eq stepLaw A k a₀, pow_succ]

private lemma trajMeasure_forall_Icc_wcc_unifAction_eq {𝓧 𝔸 Θ : Type*}
    [MeasurableSpace 𝓧] [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    {lam : Measure 𝓧} (M : DensityModel lam 𝔸 Θ) (w : ℕ) (𝒩 : Set ℕ)
    (stepLaw : ℕ → 𝔸 → Measure 𝓧) [∀ n a, IsProbabilityMeasure (stepLaw n a)]
    (a₀ : 𝔸) :
    Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ) (initUniformLaw (𝓧 := 𝓧))
        (trajStepKernel stepLaw (wccPolicy M w 𝒩))
        {ω | ∀ j ∈ Finset.Icc 1 w, (wccPolicy M w 𝒩).act j ω = a₀} =
      (Fintype.card 𝔸 : ℝ≥0∞)⁻¹ ^ w := by
  have hset : {ω : PathSpace 𝓧 | ∀ j ∈ Finset.Icc 1 w, (wccPolicy M w 𝒩).act j ω = a₀} =
      {ω | ∀ i ∈ Finset.range w, unifAction 𝔸 (randVar i ω) = a₀} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_Icc, Finset.mem_range]
    refine ⟨fun h i hi ↦ ?_, fun h j hj ↦ ?_⟩
    · have hact := wccPolicy_act_of_le_or_mem M w 𝒩 (by omega : 1 ≤ i + 1) (Or.inl (by omega)) ω
      rw [Nat.add_sub_cancel] at hact; exact hact ▸ h (i + 1) ⟨by omega, by omega⟩
    · rw [wccPolicy_act_of_le_or_mem M w 𝒩 hj.1 (Or.inl hj.2) ω]; exact h (j - 1) (by omega)
  rw [hset]
  exact trajMeasure_forall_range_unifAction_eq stepLaw (wccPolicy M w 𝒩) a₀ w

private lemma trajMeasure_inter_obs_eq {𝓧 𝔸 : Type*}
    [MeasurableSpace 𝓧] [Nonempty 𝓧] [Finite 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Nonempty 𝔸]
    (stepLaw : ℕ → 𝔸 → Measure 𝓧) [∀ n a, IsProbabilityMeasure (stepLaw n a)]
    (A : ControlPolicy 𝓧 𝔸) (k : ℕ) {E : Set (PathSpace 𝓧)}
    (hE : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) k] E)
    {a₀ : 𝔸} (hA : ∀ ω ∈ E, A.act (k + 1) ω = a₀)
    {S : Set 𝓧} (hS : MeasurableSet S) :
    Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ)
        (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
        (E ∩ {ω | obs (k + 1) ω ∈ S}) =
      stepLaw (k + 1) a₀ S *
        Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ)
          (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A) E := by
  set P := Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ)
    (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
  let φ : 𝔸 → 𝓧 → ℝ := fun _ x ↦ S.indicator (fun _ ↦ (1 : ℝ)) x
  have hφ_meas (a : 𝔸) : Measurable (φ a) := measurable_const.indicator hS
  have hφ_int (a : 𝔸) : Integrable (φ a) (stepLaw (k + 1) a) := (integrable_const 1).indicator hS
  have hE_meas : MeasurableSet E := (Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ)).le k _ hE
  have hobs_meas : MeasurableSet {ω : PathSpace 𝓧 | obs (k + 1) ω ∈ S} :=
    measurable_obs (k + 1) hS
  have hind_eq : (fun ω ↦ φ (A.act (k + 1) ω) (obs (k + 1) ω)) =
      {ω : PathSpace 𝓧 | obs (k + 1) ω ∈ S}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; dsimp only [φ]
    by_cases h : obs (k + 1) ω ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show ω ∈ {ω | obs (k + 1) ω ∈ S} from h)]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (show ω ∉ {ω | obs (k + 1) ω ∈ S} from h)]
  have hcond := condExp_piLE_step_trajMeasure stepLaw A k φ hφ_meas hφ_int
  have hint : Integrable (fun ω ↦ φ (A.act (k + 1) ω) (obs (k + 1) ω)) P :=
    integrable_step_trajMeasure stepLaw A k φ hφ_meas hφ_int
  have hLHS : ∫ ω in E, φ (A.act (k + 1) ω) (obs (k + 1) ω) ∂P =
      (P (E ∩ {ω | obs (k + 1) ω ∈ S})).toReal := by
    rw [hind_eq, setIntegral_indicator hobs_meas, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def]
  have hRHS : ∫ ω in E, φ (A.act (k + 1) ω) (obs (k + 1) ω) ∂P =
      (stepLaw (k + 1) a₀ S * P E).toReal := by
    rw [← setIntegral_condExp ((Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ)).le k) hint hE]
    have hae : ∀ᵐ ω ∂P, ω ∈ E →
        P[fun ω' ↦ φ (A.act (k + 1) ω') (obs (k + 1) ω') |
          Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) k] ω = (stepLaw (k + 1) a₀ S).toReal := by
      filter_upwards [hcond] with ω hω hmem
      rw [hω, hA ω hmem]
      simp only [φ, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    rw [setIntegral_congr_ae hE_meas hae, setIntegral_const, smul_eq_mul, measureReal_def,
      mul_comm, ENNReal.toReal_mul]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp (hLHS.symm.trans hRHS)

private lemma measurableSet_obs_eq_piLE {𝓧 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSingletonClass 𝓧] {m n : ℕ} (hmn : m ≤ n) (hn : 1 ≤ n) (x : 𝓧) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) n] {ω | obs m ω = x} := by
  rw [← obsFiltration_of_pos hn]
  exact (measurable_obs_of_le hmn hn) (measurableSet_singleton x)

private lemma measurableSet_forall_Icc_obs_eq_piLE {𝓧 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSingletonClass 𝓧] {lo n : ℕ} (hlo : 1 ≤ lo) (hn : lo ≤ n) (x : 𝓧) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) n]
      {ω | ∀ j ∈ Finset.Icc lo n, obs j ω = x} := by
  let _ : MeasurableSpace (PathSpace 𝓧) := Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) n
  rw [show {ω : PathSpace 𝓧 | ∀ j ∈ Finset.Icc lo n, obs j ω = x} =
      ⋂ j ∈ Finset.Icc lo n, {ω | obs j ω = x} from by ext ω; simp]
  exact Finset.measurableSet_biInter _ fun j hj ↦
    measurableSet_obs_eq_piLE (Finset.mem_Icc.mp hj).2 (hlo.trans hn) x

private lemma measurableSet_forall_Icc_act_eq_obsFiltration {𝓧 𝔸 : Type*}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Nonempty 𝔸]
    (A : ControlPolicy 𝓧 𝔸) {k n : ℕ} (hkn : k ≤ n) (a₀ : 𝔸) :
    MeasurableSet[obsFiltration 𝓧 n] {ω | ∀ j ∈ Finset.Icc 1 k, A.act j ω = a₀} := by
  let _ : MeasurableSpace (PathSpace 𝓧) := obsFiltration 𝓧 n
  rw [show {ω : PathSpace 𝓧 | ∀ j ∈ Finset.Icc 1 k, A.act j ω = a₀} =
      ⋂ j ∈ Finset.Icc 1 k, {ω | A.act j ω = a₀} from by ext ω; simp]
  exact Finset.measurableSet_biInter _ fun j hj ↦
    (A.measurable_act_of_le (Finset.mem_Icc.mp hj).1 ((Finset.mem_Icc.mp hj).2.trans hkn))
      (measurableSet_singleton a₀)

private lemma trajMeasure_wcc_act_obs_eq {𝓧 𝔸 Θ : Type*}
    [MeasurableSpace 𝓧] [Nonempty 𝓧] [MeasurableSingletonClass 𝓧]
    [Fintype 𝔸] [Nonempty 𝔸] [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    [Fintype Θ] [Nonempty Θ]
    {lam : Measure 𝓧} (M : DensityModel lam 𝔸 Θ) {w : ℕ} (𝒩 : Set ℕ)
    (stepLaw : ℕ → 𝔸 → Measure 𝓧) [∀ n a, IsProbabilityMeasure (stepLaw n a)]
    (a₀ : 𝔸) (x₀ : 𝓧) (p : ℝ≥0∞) (hp : ∀ m, 1 ≤ m → m ≤ w → stepLaw m a₀ {x₀} = p)
    {k : ℕ} (hkw : k ≤ w) :
    Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ) (initUniformLaw (𝓧 := 𝓧))
        (trajStepKernel stepLaw (wccPolicy M w 𝒩))
        {ω | ∀ j ∈ Finset.Icc 1 k, (wccPolicy M w 𝒩).act j ω = a₀ ∧ obs j ω = x₀} =
      (p * (Fintype.card 𝔸 : ℝ≥0∞)⁻¹) ^ k := by
  set A := wccPolicy (𝓧 := 𝓧) M w 𝒩
  induction k with
  | zero =>
    rw [show {ω : PathSpace 𝓧 | ∀ j ∈ Finset.Icc 1 0, A.act j ω = a₀ ∧ obs j ω = x₀} =
        Set.univ from by ext ω; simp, measure_univ, pow_zero]
  | succ k ih =>
    have hk_le : k ≤ w := Nat.le_of_succ_le hkw
    let E_k : Set (PathSpace 𝓧) := {ω | ∀ j ∈ Finset.Icc 1 k, A.act j ω = a₀ ∧ obs j ω = x₀}
    let F_k : Set (PathSpace 𝓧) := {ω | unifAction 𝔸 (randVar k ω) = a₀}
    have hEk_split : {ω : PathSpace 𝓧 | ∀ j ∈ Finset.Icc 1 (k + 1),
        A.act j ω = a₀ ∧ obs j ω = x₀} =
        (E_k ∩ F_k) ∩ {ω | obs (k + 1) ω ∈ ({x₀} : Set 𝓧)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_singleton_iff,
        Finset.mem_Icc, E_k, F_k]
      have hact_k1 : A.act (k + 1) ω = unifAction 𝔸 (randVar k ω) := by
        simpa using wccPolicy_act_of_le_or_mem M w 𝒩 (by omega) (Or.inl hkw) ω
      refine ⟨fun h ↦ ⟨⟨fun j hj ↦ h j ⟨hj.1, hj.2.trans (Nat.le_succ k)⟩,
          hact_k1 ▸ (h (k + 1) ⟨by omega, le_rfl⟩).1⟩, (h (k + 1) ⟨by omega, le_rfl⟩).2⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ j hj ↦ ?_⟩
      rcases (Nat.le_iff_lt_or_eq.mp hj.2) with hlt | rfl
      · exact h1 j ⟨hj.1, Nat.lt_succ_iff.mp hlt⟩
      · exact ⟨hact_k1.trans h2, h3⟩
    have hEk_meas : MeasurableSet[preRandSigma 𝓧 k] E_k := by
      cases k with
      | zero => rw [show E_k = Set.univ from by ext ω; simp [E_k]]; exact MeasurableSet.univ
      | succ m =>
        let _ : MeasurableSpace (PathSpace 𝓧) := preRandSigma 𝓧 (m + 1)
        rw [show E_k = ⋂ j ∈ Finset.Icc 1 (m + 1),
          {ω | A.act j ω = a₀ ∧ obs j ω = x₀} from by ext ω; simp [E_k]]
        refine Finset.measurableSet_biInter _ fun j hj ↦ ?_
        have hj' := Finset.mem_Icc.mp hj
        exact ((measurable_act_preRandSigma_of_le A hj'.1 hj'.2)
            (measurableSet_singleton a₀)).inter
          ((measurable_obs_preRandSigma_of_le hj'.2 (by omega)) (measurableSet_singleton x₀))
    have hFk_meas : MeasurableSet[MeasurableSpace.comap (randVar k) inferInstance] F_k :=
      ⟨unifAction 𝔸 ⁻¹' {a₀}, measurable_unifAction (measurableSet_singleton a₀), rfl⟩
    have hEF_pi : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) k] (E_k ∩ F_k) := by
      have hpre_le : preRandSigma 𝓧 k ≤ Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) k := by
        cases k with
        | zero => rw [preRandSigma_zero]; exact bot_le
        | succ m => exact (preRandSigma_le_obsFiltration (m + 1)).trans_eq (obsFiltration_succ m)
      have hFk_pi : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) k] F_k := by
        rw [Filtration.piLE_eq_comap_frestrictLe]
        let S : Set (Π _ : Finset.Iic k, 𝓧 × ℝ) :=
          {x | unifAction 𝔸 (x ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 = a₀}
        exact ⟨S, (measurable_unifAction.comp (measurable_snd.comp (measurable_pi_apply _)))
          (measurableSet_singleton a₀), by ext ω; simp [S, F_k, randVar_apply, frestrictLe_apply]⟩
      exact (hpre_le _ hEk_meas).inter hFk_pi
    have hact_on : ∀ ω ∈ E_k ∩ F_k, A.act (k + 1) ω = a₀ := fun ω ⟨_, hω⟩ ↦ by
      simpa [F_k] using (wccPolicy_act_of_le_or_mem M w 𝒩 (by omega) (Or.inl hkw) ω).trans hω
    have hind := indep_preRandSigma_randVar_trajMeasure stepLaw A k
    rw [Indep_iff] at hind
    rw [hEk_split, trajMeasure_inter_obs_eq stepLaw A k hEF_pi hact_on (measurableSet_singleton x₀),
      hind E_k F_k hEk_meas hFk_meas,
      ih hk_le, trajMeasure_unifAction_randVar_eq stepLaw A k a₀, hp (k + 1) (by omega) hkw]
    ring

end Helpers

/-! ### Counterexample 1: Exploration schedule upper-bound-only (`sampling`) -/

section Counterexample1

/-- Upper-bound-only exploration schedule (`sampling`, `paper.tex:504-509`), omitting the
matching lower bound in `WindowExploreSet`. -/
def SamplingUpperOnly (w q : ℕ) (𝒩 : Set ℕ) : Prop :=
  (∀ n ∈ 𝒩, w + 1 ≤ n) ∧
    ∀ n : ℕ, 1 ≤ n → ((Set.Icc (w + 1) (w + n) ∩ 𝒩).ncard : ℝ) ≤ (n : ℝ) / w * q

/-- Definitional characterization of `SamplingUpperOnly`. -/
theorem samplingUpperOnly_iff (w q : ℕ) (𝒩 : Set ℕ) :
    SamplingUpperOnly w q 𝒩 ↔
      (∀ n ∈ 𝒩, w + 1 ≤ n) ∧
        ∀ n : ℕ, 1 ≤ n → ((Set.Icc (w + 1) (w + n) ∩ 𝒩).ncard : ℝ) ≤ (n : ℝ) / w * q := by
  rfl

/-- Concrete `2`-channel `2`-hypothesis Bernoulli model where channel `0` gives highest KL
divergence (`optAction = 0` for all `ϑ`) yet identical post-change distributions for `θ = 0, 1`,
while channel `1` distinguishes `θ = 0` (`Bern(1/4)`) from `θ = 1` (`Bern(3/4)`). -/
noncomputable def unidentifiableOptModel :
    DensityModel (Measure.count : Measure Bool) (Fin 2) (Fin 2) where
  fPre _ := boolDensity (1 / 2) (1 / 2)
  fPost θ a :=
    if a = 0 then boolDensity (99 / 100) (1 / 100)
    else if θ = 0 then boolDensity (1 / 4) (3 / 4) else boolDensity (3 / 4) (1 / 4)
  measurable_fPre _ := measurable_of_finite _
  measurable_fPost _ _ := measurable_of_finite _
  fPre_nonneg _ x := by cases x <;> simp [boolDensity]
  fPost_nonneg θ a x := by
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases θ with rfl | rfl <;>
      cases x <;> simp [boolDensity] <;> norm_num
  lintegral_fPre _ := count_lintegral_boolDensity (by norm_num) (by norm_num) (by norm_num)
  lintegral_fPost θ a := by
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases θ with rfl | rfl <;>
      simp only [↓reduceIte, fin2_one_ne_zero] <;>
      exact count_lintegral_boolDensity (by norm_num) (by norm_num) (by norm_num)

/-- `unidentifiableOptModel` jointly satisfies `SupportEquiv`, `AssumpA1Cross`, `AssumpA1`,
`AssumpA2`, and `AssumpA3`. -/
theorem unidentifiableOptModel_assumptions :
    unidentifiableOptModel.SupportEquiv ∧
      AssumpA1Cross unidentifiableOptModel ∧
      AssumpA1 unidentifiableOptModel ∧
      AssumpA2 unidentifiableOptModel ∧
      AssumpA3 unidentifiableOptModel := by
  let M := unidentifiableOptModel
  have hsupp : M.SupportEquiv := (DensityModel.supportEquiv_iff M).mpr fun θ a x ↦ by
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases θ with rfl | rfl <;>
      cases x <;> simp [M, unidentifiableOptModel, boolDensity]
  have hA1c : AssumpA1Cross M := bool_assumpA1Cross_of_bound M (V := 10 ^ 4) fun u a x ↦ by
    have hbd : (1 / 50 : ℝ) ≤ M.fPost u a x / M.fPre a x ∧
        M.fPost u a x / M.fPre a x ≤ (50 : ℝ) := by
      rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases u with rfl | rfl <;>
        cases x <;> simp [M, unidentifiableOptModel, boolDensity] <;> norm_num
    exact (log_sq_le_of_bounds (by norm_num) hbd.1 hbd.2).trans_lt (by norm_num)
  have hA1 : AssumpA1 M := hA1c.to_assumpA1
  have hA2 : AssumpA2 M := (assumpA2_iff M).mpr fun θ ↦ ⟨0, bool_klStep_pos_of_true_ne M hsupp hA1
    (by simp [M, unidentifiableOptModel, boolDensity]; norm_num)⟩
  have hA3 : AssumpA3 M := (assumpA3_iff M).mpr fun θ θ' hne ↦ ⟨1,
    bool_klPost_pos_of_true_ne M hsupp hA1c (by
      rcases fin2_cases θ with rfl | rfl <;> rcases fin2_cases θ' with rfl | rfl <;>
        simp [M, unidentifiableOptModel, boolDensity] at hne ⊢ <;> norm_num)⟩
  exact ⟨hsupp, hA1c, hA1, hA2, hA3⟩

private lemma unidentifiableOptModel_optAction_eq_zero (ϑ : Fin 2) :
    optAction unidentifiableOptModel ϑ = 0 := by
  let M := unidentifiableOptModel
  obtain ⟨hsupp, _, hA1, _, _⟩ := unidentifiableOptModel_assumptions
  have hkl0 : (0.45 : ℝ) < klStep M ϑ 0 := by
    rw [bool_klStep_eq M hsupp hA1]
    simp only [M, unidentifiableOptModel, boolDensity, ↓reduceIte, Bool.false_eq_true]
    have h1 : (1 / 2 : ℝ) < Real.log ((99 / 100 : ℝ) / (1 / 2)) := by
      have hexp : Real.exp 1 < ((99 / 100 : ℝ) / (1 / 2)) ^ 2 :=
        Real.exp_one_lt_d9.trans (by norm_num)
      have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
      rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog; linarith
    have h2 : (-4 : ℝ) < Real.log ((1 / 100 : ℝ) / (1 / 2)) := by
      have hlt : ((1 / 100 : ℝ) / (1 / 2))⁻¹ < Real.exp 4 := by
        have h27 : (2.7 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
          pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul, show (4 : ℕ) * 1 = (4 : ℝ) by norm_num] at h27
        exact (by norm_num : ((1 / 100 : ℝ) / (1 / 2))⁻¹ < (2.7 : ℝ) ^ 4).trans h27
      have hlog := Real.log_lt_log (by norm_num) hlt
      rw [Real.log_inv, Real.log_exp] at hlog; linarith
    linarith
  have hkl1 : klStep M ϑ 1 ≤ (1 / 4 : ℝ) := by
    rw [bool_klStep_eq M hsupp hA1]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have hlog := Real.log_lt_log (Real.exp_pos 1)
        (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < (2 : ℝ) ^ 2))
      rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog; linarith
    have hlog32 : Real.log ((3 / 4 : ℝ) / (1 / 2)) ≤ (1 / 2 : ℝ) :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hlog12 : Real.log ((1 / 4 : ℝ) / (1 / 2)) < (-1 / 2 : ℝ) := by
      rw [show (1 / 4 : ℝ) / (1 / 2) = 2⁻¹ by norm_num, Real.log_inv]; linarith
    rcases fin2_cases ϑ with rfl | rfl <;>
      simp only [M, unidentifiableOptModel, boolDensity, ↓reduceIte, Bool.false_eq_true,
        fin2_one_ne_zero] <;> linarith
  have hmax : (0.45 : ℝ) < klStep M ϑ (optAction M ϑ) := by
    rw [klStep_optAction]; exact hkl0.trans_le (klStep_le_maxKL M ϑ 0)
  rcases fin2_cases (optAction M ϑ) with h | h
  · exact h
  · rw [h] at hmax; linarith

private lemma unidentifiableOptModel_maxBhat_lt :
    maxBhatCoeff unidentifiableOptModel < (15 / 16 : ℝ) := by
  let M := unidentifiableOptModel
  have hsupp := unidentifiableOptModel_assumptions.1
  rw [maxBhatCoeff_def, Finset.sup'_lt_iff]
  intro ⟨θ, θ'⟩ hp
  have hne : θ ≠ θ' := (Finset.mem_filter.mp hp).2
  rw [avgBhatCoeff_def]
  have hb0 : bhatCoeff M θ θ' 0 = 1 := by
    rw [bool_bhatCoeff_eq M hsupp]
    simp only [M, unidentifiableOptModel, boolDensity, ↓reduceIte, Bool.false_eq_true]
    rw [Real.sqrt_mul_self (by norm_num), Real.sqrt_mul_self (by norm_num)]; norm_num
  have hb1 : bhatCoeff M θ θ' 1 < (7 / 8 : ℝ) := by
    rw [bool_bhatCoeff_eq M hsupp]
    have hsqrt : Real.sqrt ((3 / 16 : ℝ)) < (7 / 16 : ℝ) :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    rcases fin2_cases θ with rfl | rfl <;> rcases fin2_cases θ' with rfl | rfl
    · exact absurd rfl hne
    · simp only [M, unidentifiableOptModel, boolDensity, ↓reduceIte, Bool.false_eq_true,
        fin2_one_ne_zero]
      rw [show (1 / 4 : ℝ) * (3 / 4) = 3 / 16 by norm_num,
        show (3 / 4 : ℝ) * (1 / 4) = 3 / 16 by norm_num]; linarith
    · simp only [M, unidentifiableOptModel, boolDensity, ↓reduceIte, Bool.false_eq_true,
        fin2_one_ne_zero]
      rw [show (3 / 4 : ℝ) * (1 / 4) = 3 / 16 by norm_num,
        show (1 / 4 : ℝ) * (3 / 4) = 3 / 16 by norm_num]; linarith
    · exact absurd rfl hne
  have hsum : ∑ a : Fin 2, bhatCoeff M θ θ' a = bhatCoeff M θ θ' 0 + bhatCoeff M θ θ' 1 := by
    simp [Fin.sum_univ_two]
  have hcard2 : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  rw [hsum, hb0, hcard2]; linarith

/-- **Counterexample 1 (Exploration schedule upper-bound-only `sampling`, `paper.tex:504-509`)**:
`𝒩 = ∅` satisfies `SamplingUpperOnly 13 12 ∅` with `12 < 13`, yet for `unidentifiableOptModel`
at `n = 27` (`1 + 2 * 13 ≤ 27`), on `E₀ = {ω | ∀ j ∈ Icc 1 13, A_star.act j ω = 0}`, all
subsequent actions stay at `0`, making `θ = 0` and `θ = 1` observationally identical and forcing
`mleθ` to err with probability `≥ 1/2 > ρ^12` on `E₀` for at least one `θ : Fin 2`. -/
theorem counterexample_sampling_upper_only :
    let M := unidentifiableOptModel
    let A_star := wccPolicy M 13 (∅ : Set ℕ)
    let E₀ : Set (PathSpace Bool) := {ω | ∀ j ∈ Finset.Icc 1 13, A_star.act j ω = 0}
    SamplingUpperOnly 13 12 (∅ : Set ℕ) ∧ 12 < 13 ∧
      (∀ θ : Fin 2, 0 < Ppost M 1 θ A_star E₀) ∧
      ∃ θ : Fin 2,
        ((Fintype.card (Fin 2) : ℝ) - 1) * maxBhatCoeff M ^ 12 *
            (Ppost M 1 θ A_star E₀).toReal <
          (Ppost M 1 θ A_star (E₀ ∩ {ω | mleθ M A_star 13 27 ω ≠ θ})).toReal := by
  dsimp only
  set M := unidentifiableOptModel
  set A_star := wccPolicy M 13 (∅ : Set ℕ)
  set E₀ : Set (PathSpace Bool) := {ω | ∀ j ∈ Finset.Icc 1 13, A_star.act j ω = 0}
  have hsupp := unidentifiableOptModel_assumptions.1
  have hS : SamplingUpperOnly 13 12 ∅ :=
    ⟨fun _ h ↦ False.elim h, fun n _ ↦ by
      rw [Set.inter_empty, Set.ncard_empty, Nat.cast_zero]; positivity⟩
  have hPE₀ (θ : Fin 2) : Ppost M 1 θ A_star E₀ = (2 : ℝ≥0∞)⁻¹ ^ 13 := by
    rw [Ppost_def]
    simpa [E₀, A_star, Fintype.card_fin] using
      trajMeasure_forall_Icc_wcc_unifAction_eq M 13 ∅ (M.postStepLaw 1 θ) 0
  have hPE₀_pos (θ : Fin 2) : 0 < Ppost M 1 θ A_star E₀ := by
    rw [hPE₀ θ]; exact pos_iff_ne_zero.mpr (pow_ne_zero 13 (by simp))
  have hact_all : ∀ ω ∈ E₀, ∀ m, 1 ≤ m → A_star.act m ω = 0 := fun ω hω m hm ↦ by
    by_cases hm13 : m ≤ 13
    · exact hω m (Finset.mem_Icc.mpr ⟨hm, hm13⟩)
    · rw [wccPolicy_act_of_gt_of_notMem M (by omega : 1 ≤ 13) (not_le.mp hm13) (by simp)]
      exact unidentifiableOptModel_optAction_eq_zero _
  have hE₀_meas : MeasurableSet[obsFiltration Bool 26] E₀ :=
    measurableSet_forall_Icc_act_eq_obsFiltration A_star (by omega : 13 ≤ 26) 0
  have hlaw_eq (C : Set (PathSpace Bool)) (hCE : C ⊆ E₀)
      (hC : MeasurableSet[obsFiltration Bool 26] C) :
      Ppost M 1 0 A_star C = Ppost M 1 1 A_star C := by
    rw [Ppost_eq_lintegral_exp_llr hsupp 0 A_star (by omega : 1 ≤ 1) 25 hC,
      Ppost_eq_lintegral_exp_llr hsupp 1 A_star (by omega : 1 ≤ 1) 25 hC]
    refine setLIntegral_congr_fun ((obsFiltration Bool).le 26 _ hC) fun ω hω ↦ ?_
    congr 2; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [hact_all ω (hCE hω) m hm.1]
    simp [unidentifiableOptModel]
  let S₀ : Set (PathSpace Bool) := {ω | mleθ M A_star 13 27 ω ≠ 0}
  let S₁ : Set (PathSpace Bool) := {ω | mleθ M A_star 13 27 ω ≠ 1}
  have hS₁_meas : MeasurableSet[obsFiltration Bool 26] (E₀ ∩ S₁) :=
    hE₀_meas.inter (measurableSet_mleθ_eq_obsFiltration M A_star (by omega : 13 < 27) 1).compl
  have hcover : E₀ ⊆ (E₀ ∩ S₀) ∪ (E₀ ∩ S₁) := fun ω hω ↦ by
    by_cases h0 : mleθ M A_star 13 27 ω = 0
    · exact Or.inr ⟨hω, by simp [S₁, h0]⟩
    · exact Or.inl ⟨hω, h0⟩
  have hsum_ge : (Ppost M 1 0 A_star E₀).toReal ≤
      (Ppost M 1 0 A_star (E₀ ∩ S₀)).toReal + (Ppost M 1 1 A_star (E₀ ∩ S₁)).toReal := by
    have hle : Ppost M 1 0 A_star E₀ ≤
        Ppost M 1 0 A_star (E₀ ∩ S₀) + Ppost M 1 1 A_star (E₀ ∩ S₁) := by
      rw [← hlaw_eq (E₀ ∩ S₁) Set.inter_subset_left hS₁_meas]
      exact (measure_mono hcover).trans (measure_union_le _ _)
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
  have hρ12 : ((Fintype.card (Fin 2) : ℝ) - 1) * maxBhatCoeff M ^ 12 < (1 / 2 : ℝ) := by
    have hcard : (Fintype.card (Fin 2) : ℝ) - 1 = 1 := by norm_num
    have hpow : maxBhatCoeff M ^ 12 < (15 / 16 : ℝ) ^ 12 :=
      pow_lt_pow_left₀ unidentifiableOptModel_maxBhat_lt
        (maxBhatCoeff_bounds M).1 (by norm_num)
    rw [hcard, one_mul]; exact hpow.trans (by norm_num)
  have hPE₀_real_pos : 0 < (Ppost M 1 0 A_star E₀).toReal :=
    ENNReal.toReal_pos (hPE₀_pos 0).ne' (measure_ne_top _ _)
  have hPE₀_eq_real : (Ppost M 1 1 A_star E₀).toReal = (Ppost M 1 0 A_star E₀).toReal := by
    rw [hPE₀ 0, hPE₀ 1]
  refine ⟨hS, by omega, hPE₀_pos, ?_⟩
  by_contra hcontra
  push Not at hcontra
  have h0 := hcontra 0
  have h1 := hcontra 1
  rw [hPE₀_eq_real] at h1
  have hbnd : ((Fintype.card (Fin 2) : ℝ) - 1) * maxBhatCoeff M ^ 12 *
      (Ppost M 1 0 A_star E₀).toReal < (1 / 2 : ℝ) * (Ppost M 1 0 A_star E₀).toReal :=
    mul_lt_mul_of_pos_right hρ12 hPE₀_real_pos
  linarith

end Counterexample1

/-! ### Counterexample 2: Literal `lem:cons` and `lemma:LB on Exp` at `n = w + 1` -/

section Counterexample2

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp

private lemma fin3_one_ne_zero : (1 : Fin 3) ≠ 0 := by decide

private lemma fin3_two_ne_zero : (2 : Fin 3) ≠ 0 := by decide

/-- Concrete `3`-action, `2`-hypothesis Bernoulli witness showing that both literal Lemma 3
(`lem:cons`) and literal Lemma 4 (`lemma:LB on Exp`) fail at `n = w + 1`. -/
noncomputable def counterexModel :
    DensityModel (Measure.count : Measure Bool) (Fin 3) (Fin 2) where
  fPre a := if a = 0 then boolDensity (1 / 2) (1 / 2) else boolDensity (1 / 1000) (999 / 1000)
  fPost θ a :=
    if a = 0 then (if θ = 0 then boolDensity (99 / 100) (1 / 100) else boolDensity (4 / 5) (1 / 5))
    else if θ = 0 then boolDensity (1 / 1000) (999 / 1000)
    else boolDensity (999 / 1000) (1 / 1000)
  measurable_fPre _ := measurable_of_finite _
  measurable_fPost _ _ := measurable_of_finite _
  fPre_nonneg a x := by
    rcases fin3_cases a with rfl | rfl | rfl <;> cases x <;> simp [boolDensity] <;> norm_num
  fPost_nonneg θ a x := by
    rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin2_cases θ with rfl | rfl <;>
      cases x <;> simp [boolDensity] <;> norm_num
  lintegral_fPre a := by
    rcases fin3_cases a with rfl | rfl | rfl <;>
      simp only [↓reduceIte, fin3_one_ne_zero, fin3_two_ne_zero] <;>
      exact count_lintegral_boolDensity (by norm_num) (by norm_num) (by norm_num)
  lintegral_fPost θ a := by
    rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin2_cases θ with rfl | rfl <;>
      simp only [↓reduceIte, fin3_one_ne_zero, fin3_two_ne_zero, fin2_one_ne_zero] <;>
      exact count_lintegral_boolDensity (by norm_num) (by norm_num) (by norm_num)

/-- `counterexModel` jointly satisfies `SupportEquiv`, `AssumpA1Cross`, `AssumpA1`, `AssumpA2`,
and `AssumpA3`. -/
theorem counterexModel_assumptions :
    counterexModel.SupportEquiv ∧
      AssumpA1Cross counterexModel ∧
      AssumpA1 counterexModel ∧
      AssumpA2 counterexModel ∧
      AssumpA3 counterexModel := by
  let M := counterexModel
  have hsupp : M.SupportEquiv := (DensityModel.supportEquiv_iff M).mpr fun θ a x ↦ by
    rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin2_cases θ with rfl | rfl <;>
      cases x <;> simp [M, counterexModel, boolDensity, fin3_two_ne_zero]
  have hA1c : AssumpA1Cross M := bool_assumpA1Cross_of_bound M (V := 10 ^ 7) fun u a x ↦ by
    have hbd : (1 / 1000 : ℝ) ≤ M.fPost u a x / M.fPre a x ∧
        M.fPost u a x / M.fPre a x ≤ (1000 : ℝ) := by
      rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin2_cases u with rfl | rfl <;>
        cases x <;> simp [M, counterexModel, boolDensity, fin3_two_ne_zero] <;> norm_num
    exact (log_sq_le_of_bounds (by norm_num) hbd.1 hbd.2).trans_lt (by norm_num)
  have hA1 : AssumpA1 M := hA1c.to_assumpA1
  have hA2 : AssumpA2 M := (assumpA2_iff M).mpr fun θ ↦ by
    rcases fin2_cases θ with rfl | rfl
    · exact ⟨0, bool_klStep_pos_of_true_ne M hsupp hA1
        (by simp [M, counterexModel, boolDensity]; norm_num)⟩
    · exact ⟨1, bool_klStep_pos_of_true_ne M hsupp hA1
        (by simp [M, counterexModel, boolDensity]; norm_num)⟩
  have hA3 : AssumpA3 M := (assumpA3_iff M).mpr fun θ θ' hne ↦ ⟨1,
    bool_klPost_pos_of_true_ne M hsupp hA1c (by
      rcases fin2_cases θ with rfl | rfl <;> rcases fin2_cases θ' with rfl | rfl <;>
        simp [M, counterexModel, boolDensity] at hne ⊢ <;> norm_num)⟩
  exact ⟨hsupp, hA1c, hA1, hA2, hA3⟩

private lemma counterexModel_maxBhat_lt :
    maxBhatCoeff counterexModel < (47 / 125 : ℝ) := by
  let M := counterexModel
  have hsupp := counterexModel_assumptions.1
  rw [maxBhatCoeff_def, Finset.sup'_lt_iff]
  intro ⟨θ, θ'⟩ hp
  have hne : θ ≠ θ' := (Finset.mem_filter.mp hp).2
  rw [avgBhatCoeff_def]
  have hb0 : bhatCoeff M θ θ' 0 ≤ 1 := bhatCoeff_le_one M θ θ' 0
  have hsqrt : Real.sqrt ((999 / 1000000 : ℝ)) < (4 / 125 : ℝ) :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hb_side (a : Fin 3) (ha : a = 1 ∨ a = 2) : bhatCoeff M θ θ' a < (8 / 125 : ℝ) := by
    rw [bool_bhatCoeff_eq M hsupp]
    rcases ha with rfl | rfl <;>
      rcases fin2_cases θ with rfl | rfl <;> rcases fin2_cases θ' with rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | (simp only [M, counterexModel, boolDensity, ↓reduceIte, Bool.false_eq_true,
           fin3_one_ne_zero, fin3_two_ne_zero, fin2_one_ne_zero]
         rw [show (1 / 1000 : ℝ) * (999 / 1000) = 999 / 1000000 by norm_num,
           show (999 / 1000 : ℝ) * (1 / 1000) = 999 / 1000000 by norm_num]
         linarith)
  have hsum : ∑ a : Fin 3, bhatCoeff M θ θ' a =
      bhatCoeff M θ θ' 0 + bhatCoeff M θ θ' 1 + bhatCoeff M θ θ' 2 := by
    simp [Fin.sum_univ_three, add_assoc]
  have hcard3 : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  rw [hsum, hcard3]
  linarith [hb_side 1 (Or.inl rfl), hb_side 2 (Or.inr rfl)]

private lemma counterexModel_optAction_zero : optAction counterexModel 0 = 0 := by
  let M := counterexModel
  obtain ⟨hsupp, _, hA1, _, _⟩ := counterexModel_assumptions
  have hkl1 : klStep M 0 1 = 0 := by
    rw [bool_klStep_eq M hsupp hA1]
    simp [M, counterexModel, boolDensity]
  have hkl2 : klStep M 0 2 = 0 := by
    rw [bool_klStep_eq M hsupp hA1]
    simp [M, counterexModel, boolDensity, fin3_two_ne_zero]
  have hkl0 : 0 < klStep M 0 0 :=
    bool_klStep_pos_of_true_ne M hsupp hA1 (by simp [M, counterexModel, boolDensity]; norm_num)
  have hopt_pos : 0 < klStep M 0 (optAction M 0) := by
    rw [klStep_optAction]; exact hkl0.trans_le (klStep_le_maxKL M 0 0)
  rcases fin3_cases (optAction M 0) with h | h | h
  · exact h
  · rw [h, hkl1] at hopt_pos; exact absurd hopt_pos (lt_irrefl 0)
  · rw [h, hkl2] at hopt_pos; exact absurd hopt_pos (lt_irrefl 0)

private lemma log_999_bounds : (6.4 : ℝ) < Real.log 999 ∧ Real.log 999 < (7 : ℝ) := by
  have h1 := Real.log_lt_log (by positivity) (by norm_num : (5 : ℝ) ^ 4 < 999)
  have h2 := Real.log_lt_log (by norm_num) (by norm_num : (999 : ℝ) < 10 ^ 3)
  rw [Real.log_pow, Nat.cast_ofNat] at h1 h2
  rw [Real.log_ten_eq] at h2
  exact ⟨by linarith [Real.log_five_gt_d9], by linarith [Real.log_five_lt_d9, Real.log_two_lt_d9]⟩

private lemma counterexModel_drift_bounds :
    (-1 : ℝ) < crossLLRMean counterexModel 1 0 0 ∧
      crossLLRMean counterexModel 1 0 0 < 0 ∧
      (6 : ℝ) < maxKL counterexModel 1 ∧
      maxKL counterexModel 1 < (7 : ℝ) ∧
      klStep counterexModel 1 0 < (1 : ℝ) ∧
      (6 : ℝ) < klStep counterexModel 1 1 ∧
      klStep counterexModel 1 2 = klStep counterexModel 1 1 ∧
      crossLLRMean counterexModel 1 0 1 = 0 ∧
      crossLLRMean counterexModel 1 0 2 = 0 := by
  let M := counterexModel
  obtain ⟨hsupp, _, hA1, _, _⟩ := counterexModel_assumptions
  have hc0 : crossLLRMean M 1 0 0 =
      (4 / 5 : ℝ) * Real.log (99 / 50) + (1 / 5 : ℝ) * Real.log (1 / 50) := by
    rw [bool_crossLLRMean_eq M 1 0 0]
    simp only [M, counterexModel, boolDensity, ↓reduceIte, Bool.false_eq_true, fin2_one_ne_zero]
    norm_num
  have hlog99_hi : Real.log (99 / 50 : ℝ) < Real.log 2 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hlog99_nn : 0 ≤ Real.log (99 / 50 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog50 : Real.log 50 = Real.log 2 + 2 * Real.log 5 := by
    rw [show (50 : ℝ) = 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Nat.cast_ofNat]
  have hlog1_50 : Real.log (1 / 50 : ℝ) = -(Real.log 2 + 2 * Real.log 5) := by
    rw [one_div, Real.log_inv, hlog50]
  have hc0_lo : (-1 : ℝ) < crossLLRMean M 1 0 0 := by
    rw [hc0, hlog1_50]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hc0_hi : crossLLRMean M 1 0 0 < 0 := by
    rw [hc0, hlog1_50]; linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9]
  have hkl10_hi : klStep M 1 0 < 1 := by
    rw [bool_klStep_eq M hsupp hA1]
    simp only [M, counterexModel, boolDensity, ↓reduceIte, Bool.false_eq_true, fin2_one_ne_zero]
    have h1 : Real.log ((4 / 5 : ℝ) / (1 / 2)) ≤ (3 / 5 : ℝ) :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h2 : Real.log ((1 / 5 : ℝ) / (1 / 2)) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    linarith
  have hkl11_eq : klStep M 1 1 = (998 / 1000 : ℝ) * Real.log 999 := by
    rw [bool_klStep_eq M hsupp hA1]
    simp only [M, counterexModel, boolDensity, ↓reduceIte, Bool.false_eq_true, fin3_one_ne_zero,
      fin2_one_ne_zero]
    rw [show (999 / 1000 : ℝ) / (1 / 1000) = 999 by norm_num,
      show (1 / 1000 : ℝ) / (999 / 1000) = 999⁻¹ by norm_num, Real.log_inv]
    ring
  have hkl12_eq : klStep M 1 2 = klStep M 1 1 := by
    rw [bool_klStep_eq M hsupp hA1, bool_klStep_eq M hsupp hA1]
    simp [M, counterexModel, boolDensity, fin3_two_ne_zero]
  have hkl11_lo : (6 : ℝ) < klStep M 1 1 := by rw [hkl11_eq]; linarith [log_999_bounds.1]
  have hkl11_hi : klStep M 1 1 < (7 : ℝ) := by rw [hkl11_eq]; linarith [log_999_bounds.2]
  have hmax_eq : maxKL M 1 = klStep M 1 1 := by
    rw [maxKL_def]
    refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_)
      (Finset.le_sup' (fun a ↦ klStep M 1 a) (Finset.mem_univ 1))
    rcases fin3_cases a with rfl | rfl | rfl
    · linarith
    · exact le_rfl
    · rw [hkl12_eq]
  have hc11 : crossLLRMean M 1 0 1 = 0 := by
    rw [bool_crossLLRMean_eq M 1 0 1]
    simp [M, counterexModel, boolDensity]
  have hc12 : crossLLRMean M 1 0 2 = 0 := by
    rw [bool_crossLLRMean_eq M 1 0 2]
    simp [M, counterexModel, boolDensity, fin3_two_ne_zero]
  exact ⟨hc0_lo, hc0_hi, hmax_eq ▸ hkl11_lo, hmax_eq ▸ hkl11_hi, hkl10_hi, hkl11_lo,
    hkl12_eq, hc11, hc12⟩

/-- **Counterexample 2 (`lem:cons` & `lemma:LB on Exp` at `n = w + 1`, `paper.tex:664-771`)**:
for `counterexModel`, `w = 3`, `q = 2`, `𝒩 = periodicExploreSet 3 2` (which satisfies both
`WindowExploreSet 3 2 𝒩` and `SamplingUpperOnly 3 2 𝒩`), `n = 4 ∉ 𝒩`, `θ = 1`, and
`E₀ = {ω | ∀ j ∈ Icc 1 3, A_star.act j ω = 0}`, both literal Lemma 3 and literal Lemma 4 fail at
`n = w + 1` even though both Lemma 4 lower bounds are strictly positive. -/
theorem counterexample_lem_cons_and_lb_exp_at_w_succ :
    let M := counterexModel
    let 𝒩 := periodicExploreSet 3 2
    let A_star := wccPolicy M 3 𝒩
    let E₀ : Set (PathSpace Bool) := {ω | ∀ j ∈ Finset.Icc 1 3, A_star.act j ω = 0}
    WindowExploreSet 3 2 𝒩 ∧ SamplingUpperOnly 3 2 𝒩 ∧ 3 < 4 ∧ 4 ∉ 𝒩 ∧
      MeasurableSet[obsFiltration Bool 3] E₀ ∧
      Ppost M 1 1 A_star E₀ = (27 : ℝ≥0∞)⁻¹ ∧ 0 < Ppost M 1 1 A_star E₀ ∧
      ((Fintype.card (Fin 2) : ℝ) - 1) * maxBhatCoeff M ^ 2 * (Ppost M 1 1 A_star E₀).toReal <
        (Ppost M 1 1 A_star (E₀ ∩ {ω | mleθ M A_star 3 4 ω ≠ 1})).toReal ∧
      (0 < maxKL M 1 - optDriftPenalty M 1 * maxBhatCoeff M ^ 2 ∧
        0 < (Fintype.card (Fin 3) : ℝ)⁻¹ * ∑ a : Fin 3,
          (klStep M 1 a - actDriftPenalty M 1 a * maxBhatCoeff M ^ 2)) ∧
      ∫ ω in E₀, llrStep M (mleθ M A_star 3 4 ω) A_star 4 ω ∂(Ppost M 1 1 A_star) <
        (maxKL M 1 - optDriftPenalty M 1 * maxBhatCoeff M ^ 2) *
          (Ppost M 1 1 A_star E₀).toReal := by
  dsimp only
  set M := counterexModel
  set 𝒩 := periodicExploreSet 3 2
  set A_star := wccPolicy M 3 𝒩
  set E₀ : Set (PathSpace Bool) := {ω | ∀ j ∈ Finset.Icc 1 3, A_star.act j ω = 0}
  obtain ⟨hsupp, hA1c, _, _, _⟩ := counterexModel_assumptions
  have hWin : WindowExploreSet 3 2 𝒩 := periodicExploreSet_isWindowExploreSet (by omega) (by omega)
  have hSamp : SamplingUpperOnly 3 2 𝒩 :=
    ⟨fun _ h ↦ by
      rw [show 𝒩 = periodicExploreSet 3 2 from rfl, periodicExploreSet_def] at h
      exact h.1,
      fun n _ ↦ periodicExploreSet_ncard_Icc_le (by omega) (by omega) n⟩
  have hnot4 : 4 ∉ 𝒩 := by
    rw [show 𝒩 = periodicExploreSet 3 2 from rfl, periodicExploreSet_def]; simp
  have hE₀_meas3 : MeasurableSet[obsFiltration Bool 3] E₀ :=
    measurableSet_forall_Icc_act_eq_obsFiltration A_star le_rfl 0
  have hPE₀ : Ppost M 1 1 A_star E₀ = (27 : ℝ≥0∞)⁻¹ := by
    rw [Ppost_def]
    have h := trajMeasure_forall_Icc_wcc_unifAction_eq M 3 𝒩 (M.postStepLaw 1 1) 0
    simp only [Fintype.card_fin, ← ENNReal.inv_pow] at h
    norm_num at h; simpa [A_star, E₀] using h
  have hPE₀_pos : 0 < Ppost M 1 1 A_star E₀ := by
    rw [hPE₀]; exact ENNReal.inv_pos.mpr (by norm_num)
  have hPE₀_real : (Ppost M 1 1 A_star E₀).toReal = (1 / 27 : ℝ) := by
    rw [hPE₀, ENNReal.toReal_inv]; norm_num
  let E_true : Set (PathSpace Bool) :=
    {ω | ∀ j ∈ Finset.Icc 1 3, A_star.act j ω = 0 ∧ obs j ω = true}
  have hE_true_sub : E_true ⊆ E₀ := fun _ h j hj ↦ (h j hj).1
  have hE_true_eq : E_true = E₀ ∩ {ω | ∀ j ∈ Finset.Icc 1 3, obs j ω = true} := by
    ext ω; simp [E_true, E₀, forall_and]
  have hE_true_meas3 : MeasurableSet[obsFiltration Bool 3] E_true := by
    rw [hE_true_eq, obsFiltration_of_pos (by omega : 1 ≤ 3)]
    have hE₀_pi : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Bool × ℝ) 3] E₀ := by
      rwa [← obsFiltration_of_pos (by omega : 1 ≤ 3)]
    exact hE₀_pi.inter
      (measurableSet_forall_Icc_obs_eq_piLE (lo := 1) (n := 3) le_rfl (by omega) true)
  have hE_true_meas : MeasurableSet E_true := (obsFiltration Bool).le 3 _ hE_true_meas3
  have hE_true_prob : Ppost M 1 1 A_star E_true = ENNReal.ofReal (64 / 3375) := by
    rw [Ppost_def]
    have hp : ∀ m, 1 ≤ m → m ≤ 3 → M.postStepLaw 1 1 m 0 {true} = ENNReal.ofReal (4 / 5) := by
      intro m hm _
      rw [DensityModel.postStepLaw_apply, ite_eq_right (by omega), bool_postStepMeasure_singleton]
      simp [M, counterexModel, boolDensity]
    have h := trajMeasure_wcc_act_obs_eq M 𝒩 (M.postStepLaw 1 1) 0 true
      (ENNReal.ofReal (4 / 5)) hp le_rfl
    have h3 : (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 3) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, one_div]; norm_num
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h
    rw [h3, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_pow (by norm_num)] at h
    norm_num at h; simpa [A_star, E_true] using h
  have hE_true_real : (Ppost M 1 1 A_star E_true).toReal = (64 / 3375 : ℝ) := by
    rw [hE_true_prob, ENNReal.toReal_ofReal (by norm_num)]
  have hmle_true : ∀ ω ∈ E_true, mleθ M A_star 3 4 ω = 0 := fun ω hω ↦ by
    refine mleθ_eq_of_strict_max M A_star 3 4 ω fun ϑ hne ↦ ?_
    rcases fin2_cases ϑ with rfl | rfl
    · exact absurd rfl hne
    · rw [windowLogLik_apply, windowLogLik_apply]
      have hcongr (u : Fin 2) : ∑ m ∈ Finset.Icc (4 - 3) (4 - 1),
          Real.log (M.fPost u (A_star.act m ω) (obs m ω)) =
          ∑ _m ∈ Finset.Icc 1 3, Real.log (M.fPost u 0 true) :=
        Finset.sum_congr rfl fun m hm ↦ by
          have hm' : m ∈ Finset.Icc 1 3 := by simpa using hm
          rw [(hω m hm').1, (hω m hm').2]
      have hlog : Real.log (4 / 5 : ℝ) < Real.log (99 / 100 : ℝ) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [hcongr 1, hcongr 0, Finset.sum_const, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        nsmul_eq_mul]
      simp only [M, counterexModel, boolDensity, ↓reduceIte, fin2_one_ne_zero]
      norm_num; linarith
  have hcons_fail : ((Fintype.card (Fin 2) : ℝ) - 1) * maxBhatCoeff M ^ 2 *
      (Ppost M 1 1 A_star E₀).toReal <
      (Ppost M 1 1 A_star (E₀ ∩ {ω | mleθ M A_star 3 4 ω ≠ 1})).toReal := by
    have hsub : E_true ⊆ E₀ ∩ {ω | mleθ M A_star 3 4 ω ≠ 1} := fun ω hω ↦
      ⟨hE_true_sub hω, fun h1 ↦ absurd (h1 ▸ hmle_true ω hω) (by decide)⟩
    have hle_err : (64 / 3375 : ℝ) ≤
        (Ppost M 1 1 A_star (E₀ ∩ {ω | mleθ M A_star 3 4 ω ≠ 1})).toReal := by
      rw [← hE_true_real]; exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hρ2 : maxBhatCoeff M ^ 2 < (47 / 125 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ counterexModel_maxBhat_lt (maxBhatCoeff_bounds M).1 (by norm_num)
    have hcard : (Fintype.card (Fin 2) : ℝ) - 1 = 1 := by norm_num
    rw [hcard, one_mul, hPE₀_real]; linarith
  obtain ⟨hc0_lo, hc0_hi, hmax_lo, hmax_hi, hkl10_hi, hkl11_lo, hkl12_eq, hc11, hc12⟩ :=
    counterexModel_drift_bounds
  have hminOpt : minCrossLLROpt M 1 = crossLLRMean M 1 0 0 := by
    refine le_antisymm ?_ ?_
    · have hle := minCrossLLROpt_le M 1 (by decide : (0 : Fin 2) ≠ 1)
      rwa [show optAction M 0 = 0 from counterexModel_optAction_zero] at hle
    · rw [minCrossLLROpt_def]
      refine Finset.le_inf' _ _ fun u hu ↦ ?_
      rcases fin2_cases u with rfl | rfl
      · rw [counterexModel_optAction_zero]
      · simp at hu
  have hminAct (a : Fin 3) : minCrossLLR M 1 a = crossLLRMean M 1 0 a := by
    refine le_antisymm (minCrossLLR_le M 1 a (by decide : (0 : Fin 2) ≠ 1)) ?_
    rw [minCrossLLR_def]
    refine Finset.le_inf' _ _ fun u hu ↦ ?_
    rcases fin2_cases u with rfl | rfl
    · exact le_rfl
    · simp at hu
  have hJ_eq : optDriftPenalty M 1 = maxKL M 1 - crossLLRMean M 1 0 0 := by
    rw [optDriftPenalty_def, hminOpt]; norm_num
  have hJ_nn : 0 ≤ optDriftPenalty M 1 := optDriftPenalty_nonneg hsupp hA1c 1
  have hJ_hi : optDriftPenalty M 1 < 8 := by rw [hJ_eq]; linarith
  have hρ2_hi : maxBhatCoeff M ^ 2 < (4 / 25 : ℝ) :=
    (pow_lt_pow_left₀ counterexModel_maxBhat_lt (maxBhatCoeff_bounds M).1 (by norm_num)).trans
      (by norm_num)
  have hρ2_nn : 0 ≤ maxBhatCoeff M ^ 2 := sq_nonneg _
  have hLB1 : 0 < maxKL M 1 - optDriftPenalty M 1 * maxBhatCoeff M ^ 2 := by
    have hmul : optDriftPenalty M 1 * maxBhatCoeff M ^ 2 ≤ 8 * (4 / 25 : ℝ) :=
      mul_le_mul hJ_hi.le hρ2_hi.le hρ2_nn (by norm_num)
    linarith
  have hLB2 : 0 < (Fintype.card (Fin 3) : ℝ)⁻¹ * ∑ a : Fin 3,
      (klStep M 1 a - actDriftPenalty M 1 a * maxBhatCoeff M ^ 2) := by
    have hK (a : Fin 3) : actDriftPenalty M 1 a = klStep M 1 a - crossLLRMean M 1 0 a := by
      rw [actDriftPenalty_def, hminAct]; norm_num
    have hK0_nn : 0 ≤ actDriftPenalty M 1 0 := actDriftPenalty_nonneg hsupp hA1c 1 0
    have hK0_hi : actDriftPenalty M 1 0 < 2 := by rw [hK 0]; linarith
    have h0 : (-8 / 25 : ℝ) ≤ klStep M 1 0 - actDriftPenalty M 1 0 * maxBhatCoeff M ^ 2 := by
      have hmul : actDriftPenalty M 1 0 * maxBhatCoeff M ^ 2 ≤ 2 * (4 / 25 : ℝ) :=
        mul_le_mul hK0_hi.le hρ2_hi.le hρ2_nn (by norm_num)
      linarith [klStep_nonneg M 1 0]
    have h1 : (4 : ℝ) ≤ klStep M 1 1 - actDriftPenalty M 1 1 * maxBhatCoeff M ^ 2 := by
      rw [hK 1, hc11, sub_zero]; nlinarith
    have h2 : (4 : ℝ) ≤ klStep M 1 2 - actDriftPenalty M 1 2 * maxBhatCoeff M ^ 2 := by
      rw [hK 2, hc12, sub_zero, hkl12_eq]; nlinarith
    have hsum : (0 : ℝ) < ∑ a : Fin 3,
        (klStep M 1 a - actDriftPenalty M 1 a * maxBhatCoeff M ^ 2) := by
      rw [Fin.sum_univ_three]; linarith
    exact mul_pos (inv_pos.mpr (by norm_num)) hsum
  have hdrift_fail :
      ∫ ω in E₀, llrStep M (mleθ M A_star 3 4 ω) A_star 4 ω ∂(Ppost M 1 1 A_star) <
        (maxKL M 1 - optDriftPenalty M 1 * maxBhatCoeff M ^ 2) *
          (Ppost M 1 1 A_star E₀).toReal := by
    set P := Ppost M 1 1 A_star
    let f : PathSpace Bool → ℝ := fun ω ↦ llrStep M (mleθ M A_star 3 4 ω) A_star 4 ω
    have hf_int : Integrable f P := integrable_llrStep_mle hA1c 1 A_star (by omega) (by omega)
    let E_rem := E₀ \ E_true
    have hE_rem_meas3 : MeasurableSet[obsFiltration Bool 3] E_rem :=
      hE₀_meas3.diff hE_true_meas3
    have hE_rem_meas : MeasurableSet E_rem := (obsFiltration Bool).le 3 _ hE_rem_meas3
    have hint_split : ∫ ω in E₀, f ω ∂P =
        (∫ ω in E_true, f ω ∂P) + ∫ ω in E_rem, f ω ∂P := by
      rw [show E₀ = E_true ∪ E_rem from (Set.union_sdiff_cancel hE_true_sub).symm,
        setIntegral_union disjoint_sdiff_self_right hE_rem_meas hf_int.integrableOn
          hf_int.integrableOn]
    let φ : Fin 3 → Bool → ℝ := fun a x ↦ Real.log (M.fPost 0 a x / M.fPre a x)
    have hφ_meas (a : Fin 3) : Measurable (φ a) :=
      ((M.measurable_fPost 0 a).div (M.measurable_fPre a)).log
    have hφ_int (a : Fin 3) : Integrable (φ a) (M.postStepLaw 1 1 4 a) := Integrable.of_finite
    have hcond_φ := condExp_piLE_step_trajMeasure (M.postStepLaw 1 1) A_star 3 φ hφ_meas hφ_int
    rw [← Ppost_def, ← obsFiltration_succ 2] at hcond_φ
    have hint_φ : Integrable (fun ω ↦ φ (A_star.act 4 ω) (obs 4 ω)) P := by
      simpa only [P, ← Ppost_def] using
        integrable_step_trajMeasure (M.postStepLaw 1 1) A_star 3 φ hφ_meas hφ_int
    have hact4_true : ∀ ω ∈ E_true, A_star.act 4 ω = 0 := fun ω hω ↦ by
      rw [wccPolicy_act_of_gt_of_notMem M (by omega : 1 ≤ 3) (by omega : 3 < 4) hnot4 ω,
        hmle_true ω hω, counterexModel_optAction_zero]
    have hf_true_eq : Set.EqOn f (fun ω ↦ φ (A_star.act 4 ω) (obs 4 ω)) E_true := fun ω hω ↦ by
      simp only [f, φ, llrStep_apply, hmle_true ω hω]
    have hInt_true : ∫ ω in E_true, f ω ∂P ≤ 0 := by
      rw [setIntegral_congr_fun hE_true_meas hf_true_eq,
        ← setIntegral_condExp ((obsFiltration Bool).le 3) hint_φ hE_true_meas3]
      have hae_true : ∀ᵐ ω ∂P, ω ∈ E_true →
          P[fun ω' ↦ φ (A_star.act 4 ω') (obs 4 ω') | obsFiltration Bool 3] ω =
            crossLLRMean M 1 0 0 := by
        filter_upwards [hcond_φ] with ω hω hmem
        rw [hω, hact4_true ω hmem, DensityModel.postStepLaw_apply, ite_eq_right (by omega),
          ← crossLLRMean_def]
      rw [setIntegral_congr_ae hE_true_meas hae_true, setIntegral_const, smul_eq_mul,
        measureReal_def]
      exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg hc0_hi.le
    have hce_rem := condExp_llrStep_mle_le_maxKL hsupp hA1c 1 A_star (by omega : 1 ≤ 3)
      (by omega : 1 ≤ 4) (by omega : 3 < 4)
    have hInt_rem : ∫ ω in E_rem, f ω ∂P ≤ (P E_rem).toReal * maxKL M 1 := by
      rw [← setIntegral_condExp ((obsFiltration Bool).le 3) hf_int hE_rem_meas3]
      calc ∫ ω in E_rem, P[f | obsFiltration Bool 3] ω ∂P
          ≤ ∫ _ in E_rem, maxKL M 1 ∂P :=
            setIntegral_mono_ae integrable_condExp.integrableOn (integrable_const _).integrableOn
              hce_rem
        _ = (P E_rem).toReal * maxKL M 1 := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def]
    have hPE_rem_real : (P E_rem).toReal = (61 / 125 : ℝ) * (1 / 27) := by
      rw [show E_rem = E₀ \ E_true from rfl,
        measure_sdiff hE_true_sub hE_true_meas.nullMeasurableSet (measure_ne_top P E_true),
        ENNReal.toReal_sub_of_le (measure_mono hE_true_sub) (measure_ne_top P E₀),
        hPE₀_real, hE_true_real]
      norm_num
    have hLHS_le : ∫ ω in E₀, f ω ∂P ≤ (61 / 125 : ℝ) * (1 / 27) * maxKL M 1 := by
      rw [hPE_rem_real] at hInt_rem; linarith [hint_split, hInt_true, hInt_rem]
    have hRHS_gt : (61 / 125 : ℝ) * (1 / 27) * maxKL M 1 <
        (maxKL M 1 - optDriftPenalty M 1 * maxBhatCoeff M ^ 2) * (P E₀).toReal := by
      have hmul : optDriftPenalty M 1 * maxBhatCoeff M ^ 2 ≤ 8 * (4 / 25 : ℝ) :=
        mul_le_mul hJ_hi.le hρ2_hi.le hρ2_nn (by norm_num)
      rw [hPE₀_real]; linarith
    exact hLHS_le.trans_lt hRHS_gt
  exact ⟨hWin, hSamp, by omega, hnot4, hE₀_meas3, hPE₀, hPE₀_pos, hcons_fail,
    ⟨hLB1, hLB2⟩, hdrift_fail⟩

end Counterexample2

/-! ### Counterexample 3: Literal Lemma 2 (`lem:worst-case-bd`, `paper.tex:602-608`) -/

section Counterexample3

/-- Concrete `2`-action, `2`-hypothesis Bernoulli model where action `0` gives rapid detection
(`fPre 0 = (9/10, 1/10)`, `fPost 0 0 = (1/10, 9/10)`, `fPost 1 0 = (1/5, 4/5)`) while action `1`
gives slow detection (`fPre 1 = (1/2, 1/2)`, `fPost 0 1 = (11/20, 9/20)`,
`fPost 1 1 = (9/20, 11/20)`). -/
noncomputable def slowFastModel :
    DensityModel (Measure.count : Measure Bool) (Fin 2) (Fin 2) where
  fPre a := if a = 0 then boolDensity (9 / 10) (1 / 10) else boolDensity (1 / 2) (1 / 2)
  fPost θ a :=
    if a = 0 then (if θ = 0 then boolDensity (1 / 10) (9 / 10) else boolDensity (1 / 5) (4 / 5))
    else (if θ = 0 then boolDensity (11 / 20) (9 / 20) else boolDensity (9 / 20) (11 / 20))
  measurable_fPre _ := measurable_of_finite _
  measurable_fPost _ _ := measurable_of_finite _
  fPre_nonneg a x := by
    rcases fin2_cases a with rfl | rfl <;> cases x <;> simp [boolDensity]; norm_num
  fPost_nonneg θ a x := by
    rcases fin2_cases a with rfl | rfl <;>
      (rcases fin2_cases θ with rfl | rfl <;> cases x <;> simp [boolDensity] <;> norm_num)
  lintegral_fPre a := by
    rcases fin2_cases a with rfl | rfl <;> simp only [↓reduceIte, fin2_one_ne_zero] <;>
      exact count_lintegral_boolDensity (by norm_num) (by norm_num) (by norm_num)
  lintegral_fPost θ a := by
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases θ with rfl | rfl <;>
      simp only [↓reduceIte, fin2_one_ne_zero] <;>
      exact count_lintegral_boolDensity (by norm_num) (by norm_num) (by norm_num)

/-- Time-varying deterministic-after-step-1 policy selecting fast action `0` on `n < 10 ∨ 40 ≤ n`
and slow action `1` on `10 ≤ n ≤ 39`, with uniform initial action `A₁ = unifAction (Fin 2) U₀`. -/
noncomputable def switchPolicy : ControlPolicy Bool (Fin 2) where
  initAct := unifAction (Fin 2)
  measurable_initAct := measurable_unifAction
  map_initAct_uniform := map_unifAction_uniform
  stepAct k _ := if k + 2 < 10 ∨ 40 ≤ k + 2 then 0 else 1
  measurable_stepAct _ := measurable_const

private lemma switchPolicy_act_eq {m : ℕ} (hm : 2 ≤ m) (ω : PathSpace Bool) :
    switchPolicy.act m ω = if m < 10 ∨ 40 ≤ m then 0 else 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [ControlPolicy.act_add_two]; rfl

/-- `slowFastModel` jointly satisfies `SupportEquiv`, `AssumpA1Cross`, `AssumpA1`, `AssumpA2`,
and `AssumpA3`. -/
theorem slowFastModel_assumptions :
    slowFastModel.SupportEquiv ∧
      AssumpA1Cross slowFastModel ∧
      AssumpA1 slowFastModel ∧
      AssumpA2 slowFastModel ∧
      AssumpA3 slowFastModel := by
  let M := slowFastModel
  have hsupp : M.SupportEquiv := (DensityModel.supportEquiv_iff M).mpr fun θ a x ↦ by
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases θ with rfl | rfl <;>
      cases x <;> simp [M, slowFastModel, boolDensity]
  have hA1c : AssumpA1Cross M := bool_assumpA1Cross_of_bound M (V := 100) fun u a x ↦ by
    have hbd : (1 / 9 : ℝ) ≤ M.fPost u a x / M.fPre a x ∧
        M.fPost u a x / M.fPre a x ≤ (9 : ℝ) := by
      rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases u with rfl | rfl <;>
        cases x <;> simp [M, slowFastModel, boolDensity] <;> norm_num
    exact (log_sq_le_of_bounds (by norm_num) hbd.1 hbd.2).trans_lt (by norm_num)
  have hA1 : AssumpA1 M := hA1c.to_assumpA1
  have hA2 : AssumpA2 M := (assumpA2_iff M).mpr fun θ ↦ ⟨0, bool_klStep_pos_of_true_ne M hsupp hA1
    (by rcases fin2_cases θ with rfl | rfl <;>
      simp [M, slowFastModel, boolDensity] <;> norm_num)⟩
  have hA3 : AssumpA3 M := (assumpA3_iff M).mpr fun θ θ' hne ↦ ⟨0,
    bool_klPost_pos_of_true_ne M hsupp hA1c (by
      rcases fin2_cases θ with rfl | rfl <;> rcases fin2_cases θ' with rfl | rfl <;>
        simp [M, slowFastModel, boolDensity] at hne ⊢)⟩
  exact ⟨hsupp, hA1c, hA1, hA2, hA3⟩

private lemma switch_pre_Icc_true_prob {m : ℕ} (hm : 1 ≤ m) (hm9 : m ≤ 9) :
    Ppost slowFastModel 10 0 switchPolicy {ω | ∀ j ∈ Finset.Icc 2 m, obs j ω = true} =
      ENNReal.ofReal (9 / 10) ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hm1
    · rw [show {ω : PathSpace Bool | ∀ j ∈ Finset.Icc 2 1, obs j ω = true} = Set.univ by
        ext; simp, measure_univ, Nat.sub_self, pow_zero]
    · have hm1' : 1 ≤ m := hm1
      have hsplit : {ω : PathSpace Bool | ∀ j ∈ Finset.Icc 2 (m + 1), obs j ω = true} =
          {ω | ∀ j ∈ Finset.Icc 2 m, obs j ω = true} ∩
            {ω | obs (m + 1) ω ∈ ({true} : Set Bool)} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_singleton_iff,
          Finset.mem_Icc]
        refine ⟨fun h ↦ ⟨fun j hj ↦ h j ⟨hj.1, hj.2.trans (Nat.le_succ m)⟩,
            h (m + 1) ⟨by omega, le_rfl⟩⟩, fun ⟨h1, h2⟩ j hj ↦ ?_⟩
        rcases (Nat.le_iff_lt_or_eq.mp hj.2) with hlt | rfl
        · exact h1 j ⟨hj.1, Nat.lt_succ_iff.mp hlt⟩
        · exact h2
      have hmeas : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Bool × ℝ) m]
          {ω | ∀ j ∈ Finset.Icc 2 m, obs j ω = true} := by
        rcases eq_or_lt_of_le hm1' with rfl | hm2
        · rw [show {ω : PathSpace Bool | ∀ j ∈ Finset.Icc 2 1, obs j ω = true} = Set.univ by
            ext; simp]
          exact MeasurableSet.univ
        · exact measurableSet_forall_Icc_obs_eq_piLE (by omega) hm2 true
      have hact : ∀ ω ∈ {ω : PathSpace Bool | ∀ j ∈ Finset.Icc 2 m, obs j ω = true},
          switchPolicy.act (m + 1) ω = 0 := fun ω _ ↦ by
        rw [switchPolicy_act_eq (by omega : 2 ≤ m + 1) ω, ite_eq_left (Or.inl (by omega))]
      have hstep : slowFastModel.postStepLaw 10 0 (m + 1) 0 {true} = ENNReal.ofReal (9 / 10) := by
        rw [DensityModel.postStepLaw_apply, ite_eq_left (by omega : m + 1 < 10),
          bool_preStepMeasure_singleton]
        simp [slowFastModel, boolDensity]
      rw [Ppost_def, hsplit,
        trajMeasure_inter_obs_eq (slowFastModel.postStepLaw 10 0) switchPolicy m
          hmeas hact (measurableSet_singleton true),
        ← Ppost_def, ih hm1' (Nat.le_of_succ_le hm9),
        hstep, ← pow_succ', Nat.sub_add_cancel hm1', Nat.add_sub_cancel]

private lemma measurableSet_switch_act1_piLE (a₁ : Fin 2) (k : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Bool × ℝ) k]
      {ω : PathSpace Bool | switchPolicy.act 1 ω = a₁} := by
  have hpi0 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Bool × ℝ) 0]
      {ω : PathSpace Bool | switchPolicy.act 1 ω = a₁} := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    let S : Set (Π _ : Finset.Iic 0, Bool × ℝ) :=
      {x | unifAction (Fin 2) (x ⟨0, Finset.mem_Iic.2 le_rfl⟩).2 = a₁}
    exact ⟨S, (measurable_unifAction.comp (measurable_snd.comp (measurable_pi_apply _)))
      (measurableSet_singleton a₁), by ext ω; simp [S, switchPolicy, ControlPolicy.act_one,
        randVar_apply, frestrictLe_apply]⟩
  exact (Filtration.piLE (X := fun _ : ℕ ↦ Bool × ℝ)).mono (Nat.zero_le k) _ hpi0

private lemma switch_post_B_prob (a₁ : Fin 2) :
    Ppost slowFastModel 1 0 switchPolicy {ω | switchPolicy.act 1 ω = a₁} = (2 : ℝ≥0∞)⁻¹ := by
  have hm : Measurable (switchPolicy.act 1) :=
    (switchPolicy.measurable_act_of_le le_rfl le_rfl).mono ((obsFiltration Bool).le 1) le_rfl
  rw [show {ω : PathSpace Bool | switchPolicy.act 1 ω = a₁} = switchPolicy.act 1 ⁻¹' {a₁} from rfl,
    ← Measure.map_apply hm (measurableSet_singleton a₁),
    map_act_one_Ppost slowFastModel 1 0 switchPolicy, uniformOn_univ, Measure.count_singleton,
    one_div]
  simp

private lemma switch_post_B_obs2_prob (a₁ : Fin 2) :
    Ppost slowFastModel 1 0 switchPolicy
        ({ω | switchPolicy.act 1 ω = a₁} ∩ {ω | obs 2 ω = true}) =
      ENNReal.ofReal (1 / 10) * (2 : ℝ≥0∞)⁻¹ := by
  have hact : ∀ ω ∈ {ω : PathSpace Bool | switchPolicy.act 1 ω = a₁},
      switchPolicy.act 2 ω = 0 := fun ω _ ↦ by
    rw [switchPolicy_act_eq (by omega) ω, ite_eq_left (Or.inl (by omega))]
  have hstep : slowFastModel.postStepLaw 1 0 2 0 {true} = ENNReal.ofReal (1 / 10) := by
    rw [DensityModel.postStepLaw_apply, ite_eq_right (by omega), bool_postStepMeasure_singleton]
    simp [slowFastModel, boolDensity]
  rw [Ppost_def]
  change Kernel.trajMeasure (X := fun _ : ℕ ↦ Bool × ℝ) (initUniformLaw (𝓧 := Bool))
      (trajStepKernel (slowFastModel.postStepLaw 1 0) switchPolicy)
      ({ω | switchPolicy.act 1 ω = a₁} ∩ {ω | obs (1 + 1) ω ∈ ({true} : Set Bool)}) = _
  rw [trajMeasure_inter_obs_eq (slowFastModel.postStepLaw 1 0) switchPolicy 1
      (measurableSet_switch_act1_piLE a₁ 1) hact (measurableSet_singleton true),
    ← Ppost_def, switch_post_B_prob a₁, hstep]

private lemma switch_post_B_Icc40_prob (a₁ : Fin 2) (k : ℕ) :
    Ppost slowFastModel 1 0 switchPolicy
        ({ω | switchPolicy.act 1 ω = a₁} ∩
          {ω | ∀ j ∈ Finset.Icc 40 (40 + k), obs j ω = true}) =
      ENNReal.ofReal (1 / 10) ^ (k + 1) * (2 : ℝ≥0∞)⁻¹ := by
  let B : Set (PathSpace Bool) := {ω | switchPolicy.act 1 ω = a₁}
  induction k with
  | zero =>
    have hact : ∀ ω ∈ B, switchPolicy.act (39 + 1) ω = 0 := fun ω _ ↦ by
      rw [switchPolicy_act_eq (by omega) ω, ite_eq_left (Or.inr (by omega))]
    have hstep : slowFastModel.postStepLaw 1 0 40 0 {true} = ENNReal.ofReal (1 / 10) := by
      rw [DensityModel.postStepLaw_apply, ite_eq_right (by omega), bool_postStepMeasure_singleton]
      simp [slowFastModel, boolDensity]
    rw [show B ∩ {ω | ∀ j ∈ Finset.Icc 40 (40 + 0), obs j ω = true} =
        B ∩ {ω | obs 40 ω ∈ ({true} : Set Bool)} by ext ω; simp,
      Ppost_def, trajMeasure_inter_obs_eq (slowFastModel.postStepLaw 1 0) switchPolicy 39
        (measurableSet_switch_act1_piLE a₁ 39) hact (measurableSet_singleton true),
      ← Ppost_def, switch_post_B_prob a₁, hstep, zero_add, pow_one]
  | succ k ih =>
    have hsplit : B ∩ {ω | ∀ j ∈ Finset.Icc 40 (40 + (k + 1)), obs j ω = true} =
        (B ∩ {ω | ∀ j ∈ Finset.Icc 40 (40 + k), obs j ω = true}) ∩
          {ω | obs (40 + k + 1) ω ∈ ({true} : Set Bool)} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Finset.mem_Icc]
      refine ⟨fun ⟨hB, h⟩ ↦ ⟨⟨hB, fun j hj ↦ h j ⟨hj.1, hj.2.trans (by omega)⟩⟩,
          h (40 + k + 1) ⟨by omega, by omega⟩⟩, fun ⟨⟨hB, h1⟩, h2⟩ ↦ ⟨hB, fun j hj ↦ ?_⟩⟩
      rcases (Nat.le_iff_lt_or_eq.mp hj.2) with hlt | rfl
      · exact h1 j ⟨hj.1, by omega⟩
      · exact h2
    have hmeas : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Bool × ℝ) (40 + k)]
        (B ∩ {ω | ∀ j ∈ Finset.Icc 40 (40 + k), obs j ω = true}) :=
      (measurableSet_switch_act1_piLE a₁ (40 + k)).inter
        (measurableSet_forall_Icc_obs_eq_piLE (by omega) (by omega) true)
    have hact : ∀ ω ∈ B ∩ {ω | ∀ j ∈ Finset.Icc 40 (40 + k), obs j ω = true},
        switchPolicy.act (40 + k + 1) ω = 0 := fun ω _ ↦ by
      rw [switchPolicy_act_eq (by omega) ω, ite_eq_left (Or.inr (by omega))]
    have hstep : slowFastModel.postStepLaw 1 0 (40 + k + 1) 0 {true} = ENNReal.ofReal (1 / 10) := by
      rw [DensityModel.postStepLaw_apply, ite_eq_right (by omega), bool_postStepMeasure_singleton]
      simp [slowFastModel, boolDensity]
    rw [hsplit, Ppost_def, trajMeasure_inter_obs_eq (slowFastModel.postStepLaw 1 0) switchPolicy
        (40 + k) hmeas hact (measurableSet_singleton true), ← Ppost_def, ih, hstep]
    ring

/-- **Counterexample 3 (Literal Lemma 2 `lem:worst-case-bd`, `paper.tex:602-608`)**:
for `slowFastModel`, `switchPolicy`, `w = 1`, `b = 2`, and `θ = 0`, Lorden's minimax cost
satisfies `ENNReal.ofReal 20 ≤ 𝒥_0(A, T)` (witnessed at change-point `ν = 10` on
`{∀ j ∈ Icc 2 9, obs j = true}`), whereas every `ν = 1` conditional expectation
`E_{1,A}^0[T | A₁ = a₁]` is at most `10` (`< 𝒥_0(A, T)`). -/
theorem counterexample_worst_case_bd :
    let M := slowFastModel
    let A := switchPolicy
    let T := wccStoppingTime M A 1 2
    ENNReal.ofReal 20 ≤ lordenCost M 0 A T ∧
      (⨆ a₁ : Fin 2, ∫⁻ ω, ENat.toENNReal (T ω) ∂((Ppost M 1 0 A)[|{ω | A.act 1 ω = a₁}])) ≤
        ENNReal.ofReal 10 ∧
      (⨆ a₁ : Fin 2, ∫⁻ ω, ENat.toENNReal (T ω) ∂((Ppost M 1 0 A)[|{ω | A.act 1 ω = a₁}])) <
        lordenCost M 0 A T := by
  dsimp only
  set M := slowFastModel
  set A := switchPolicy
  set T := wccStoppingTime M A 1 2
  have hLorden : ENNReal.ofReal 20 ≤ lordenCost M 0 A T := by
    let P := Ppost M 10 0 A
    let E : Set (PathSpace Bool) := {ω | ∀ j ∈ Finset.Icc 2 9, obs j ω = true}
    have hE_meas9 : MeasurableSet[obsFiltration Bool 9] E := by
      rw [obsFiltration_of_pos (by omega : 1 ≤ 9)]
      exact measurableSet_forall_Icc_obs_eq_piLE (lo := 2) (n := 9) (by omega) (by omega) true
    have hPE_eq : P E = ENNReal.ofReal (9 / 10) ^ 8 := switch_pre_Icc_true_prob (by omega) le_rfl
    have hPE_pos : 0 < P E := hPE_eq ▸
      pos_iff_ne_zero.mpr (pow_ne_zero 8 (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
    have hPE_ne_top : P E ≠ ⊤ := measure_ne_top P E
    have hE_stat_le9 : ∀ ω ∈ E, ∀ n, 1 ≤ n → n ≤ 9 → wccStat M A 1 n ω ≤ 0 := by
      intro ω hω n hn1 hn9
      induction n with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn1) with rfl | hk1
        · rw [wccStat_self]
        · have hk_le : wccStat M A 1 k ω ≤ 0 := ih hk1 (Nat.le_of_succ_le hn9)
          rw [wccStat_succ_of_gt M A (by omega : 1 < k + 1), max_eq_right hk_le, zero_add,
            llrStep_apply, switchPolicy_act_eq (by omega) ω, ite_eq_left (Or.inl (by omega)),
            hω (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hn9⟩)]
          refine Real.log_nonpos (div_nonneg (M.fPost_nonneg _ _ _) (M.fPre_nonneg _ _)) ?_
          rcases fin2_cases (mleθ M A 1 (k + 1) ω) with h0 | h0 <;>
            (rw [h0]; simp [M, slowFastModel, boolDensity]; norm_num)
    have hE_stat_add : ∀ ω ∈ E, ∀ k, k ≤ 19 → wccStat M A 1 (9 + k) ω ≤ (k : ℝ) / 10 := by
      intro ω hω k hk19
      induction k with
      | zero => simpa using hE_stat_le9 ω hω 9 (by omega) le_rfl
      | succ k ih =>
        have hprev := ih (Nat.le_of_succ_le hk19)
        have hstep_le : llrStep M (mleθ M A 1 (9 + k + 1) ω) A (9 + k + 1) ω ≤ (1 / 10 : ℝ) := by
          rw [llrStep_apply, switchPolicy_act_eq (by omega) ω,
            ite_eq_right (by push Not; exact ⟨by omega, by omega⟩)]
          have hrat (u : Fin 2) (x : Bool) : 0 < M.fPost u 1 x / M.fPre 1 x ∧
              M.fPost u 1 x / M.fPre 1 x ≤ (11 / 10 : ℝ) := by
            rcases fin2_cases u with rfl | rfl <;> cases x <;>
              simp [M, slowFastModel, boolDensity] <;> norm_num
          exact (Real.log_le_sub_one_of_pos (hrat _ _).1).trans (by linarith [(hrat
            (mleθ M A 1 (9 + k + 1) ω) (obs (9 + k + 1) ω)).2])
        rw [show 9 + (k + 1) = (9 + k) + 1 by omega, wccStat_succ_of_gt M A (by omega)]
        have hmax_le : max (wccStat M A 1 (9 + k) ω) 0 ≤ (k : ℝ) / 10 :=
          max_le hprev (by positivity)
        push_cast; linarith
    have hT_ge29 : ∀ ω ∈ E, ((29 : ℕ) : WithTop ℕ) ≤ T ω := fun ω hω ↦ by
      by_contra hlt
      have hle28 : T ω ≤ ((28 : ℕ) : WithTop ℕ) := by
        cases hτ : T ω with
        | top => rw [hτ] at hlt; exact absurd le_top hlt
        | coe m =>
          have hm29 : ¬ 29 ≤ m := fun h ↦ hlt (hτ ▸ WithTop.coe_le_coe.mpr h)
          exact WithTop.coe_le_coe.mpr (by omega)
      obtain ⟨k, hk1, hk28, hkb⟩ := wccStoppingTime_le_iff.mp hle28
      have hstat_lt : wccStat M A 1 k ω < 2 := by
        by_cases hk9 : k ≤ 9
        · exact (hE_stat_le9 ω hω k (by omega) hk9).trans_lt (by norm_num)
        · have hle := hE_stat_add ω hω (k - 9) (by omega)
          rw [show 9 + (k - 9) = k by omega] at hle
          have hcast : ((k - 9 : ℕ) : ℝ) ≤ 19 := by exact_mod_cast (show k - 9 ≤ 19 by omega)
          linarith
      linarith
    have hmul_le : ENNReal.ofReal 20 * P E ≤ lordenCost M 0 A T * P E := by
      calc ENNReal.ofReal 20 * P E
          = ∫⁻ _ in E, ENNReal.ofReal 20 ∂P := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ω in E, (ENat.toENNReal (T ω) - ((10 - 1 : ℕ) : ℝ≥0∞)) ∂P := by
            refine setLIntegral_mono_ae' ((obsFiltration Bool).le 9 _ hE_meas9)
              (ae_of_all P fun ω hω ↦ ?_)
            have h29 := hT_ge29 ω hω
            cases hτ : T ω with
            | top =>
              change ENNReal.ofReal 20 ≤ ENat.toENNReal (⊤ : ℕ∞) - ((10 - 1 : ℕ) : ℝ≥0∞)
              rw [ENat.toENNReal_top, ENNReal.top_sub (ENNReal.natCast_ne_top 9)]; exact le_top
            | coe m =>
              have hm29 : 29 ≤ m := WithTop.coe_le_coe.mp (hτ ▸ h29)
              have hm_eq : ((m - 9 : ℕ) : ℝ≥0∞) + (9 : ℝ≥0∞) = (m : ℝ≥0∞) := by
                exact_mod_cast (show m - 9 + 9 = m by omega)
              have hcoe : ENat.toENNReal (WithTop.some m) = (m : ℝ≥0∞) := ENat.toENNReal_coe m
              rw [hcoe, show ((10 - 1 : ℕ) : ℝ≥0∞) = 9 by norm_num, ← hm_eq,
                ENNReal.add_sub_cancel_right (by norm_num : (9 : ℝ≥0∞) ≠ ⊤),
                show ENNReal.ofReal 20 = (20 : ℝ≥0∞) by norm_num]
              exact_mod_cast (by omega : 20 ≤ m - 9)
        _ ≤ essSup P⁻[fun ω ↦ ENat.toENNReal (T ω) - ((10 - 1 : ℕ) : ℝ≥0∞) |
              obsFiltration Bool 9] P * P E :=
            le_essSup_condLExp ((obsFiltration Bool).le 9)
              (fun ω ↦ ENat.toENNReal (T ω) - ((10 - 1 : ℕ) : ℝ≥0∞)) hE_meas9
        _ ≤ lordenCost M 0 A T * P E := by
            gcongr; rw [lordenCost_def, lordenDelay_def]
            exact le_iSup_of_le 10 (le_iSup_of_le (by omega) le_rfl)
    exact (ENNReal.mul_le_mul_iff_left hPE_pos.ne' hPE_ne_top).mp hmul_le
  have hUpper : (⨆ a₁ : Fin 2,
      ∫⁻ ω, ENat.toENNReal (T ω) ∂((Ppost M 1 0 A)[|{ω | A.act 1 ω = a₁}])) ≤
      ENNReal.ofReal 10 := by
    refine iSup_le fun a₁ ↦ ?_
    let B : Set (PathSpace Bool) := {ω | A.act 1 ω = a₁}
    let Q := (Ppost M 1 0 A)[|B]
    have hB_meas : MeasurableSet B := (obsFiltration Bool).le 1 _
      (A.measurable_act_of_le le_rfl le_rfl (measurableSet_singleton a₁))
    have hPB : Ppost M 1 0 A B = (2 : ℝ≥0∞)⁻¹ := switch_post_B_prob a₁
    have : IsProbabilityMeasure Q := cond_isProbabilityMeasure (by rw [hPB]; simp)
    have hT_meas : Measurable T := (isStoppingTime_wccStoppingTime M A 1 2).measurable'
    have hlog8_gt : (2 : ℝ) < Real.log 8 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_two_gt_d9]
    have hobs_of_lt_T : ∀ (ω : PathSpace Bool) (j : ℕ),
        1 < j → (j : WithTop ℕ) < T ω → (j < 10 ∨ 40 ≤ j) → obs j ω = true :=
      fun ω j hj1 hjT hj_cond ↦ by
        by_contra hfalse
        have hobs_f : obs j ω = false := Bool.eq_false_iff.mpr hfalse
        have hstat_lt := wccStat_lt_of_lt_wccStoppingTime hj1 hjT
        have hj_eq : j = (j - 1) + 1 := by omega
        have hllr_ge : Real.log 8 ≤ llrStep M (mleθ M A 1 j ω) A j ω := by
          rw [llrStep_apply, switchPolicy_act_eq (by omega) ω, ite_eq_left hj_cond, hobs_f]
          refine Real.log_le_log (by norm_num) ?_
          rcases fin2_cases (mleθ M A 1 j ω) with h0 | h0 <;>
            (rw [h0]; simp [M, slowFastModel, boolDensity]; norm_num)
        have hstat_ge : Real.log 8 ≤ wccStat M A 1 j ω := by
          rw [hj_eq, wccStat_succ_of_gt M A (by omega : 1 < j - 1 + 1), ← hj_eq]
          linarith [le_max_right (wccStat M A 1 (j - 1) ω) 0]
        linarith
    have hQ_m2 : ∀ (m : ℕ), 2 ≤ m → m < 40 →
        Q {ω | (m : WithTop ℕ) < T ω} ≤ (1 / 10 : ℝ≥0∞) := fun m hm2 _ ↦ by
      have hsub : {ω : PathSpace Bool | (m : WithTop ℕ) < T ω} ⊆ {ω | obs 2 ω = true} :=
        fun ω hω ↦ hobs_of_lt_T ω 2 (by omega)
          (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hm2) hω) (Or.inl (by omega))
      calc Q {ω | (m : WithTop ℕ) < T ω} ≤ Q {ω | obs 2 ω = true} := measure_mono hsub
        _ = (Ppost M 1 0 A B)⁻¹ * Ppost M 1 0 A (B ∩ {ω | obs 2 ω = true}) :=
            cond_apply hB_meas _ _
        _ = ENNReal.ofReal (1 / 10) := by
            rw [switch_post_B_obs2_prob a₁, hPB, inv_inv, mul_comm _ (2 : ℝ≥0∞)⁻¹, ← mul_assoc,
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
        _ = (1 / 10 : ℝ≥0∞) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]; norm_num
    have hQ_40 (k : ℕ) : Q {ω | ((k + 40 : ℕ) : WithTop ℕ) < T ω} ≤ (1 / 10 : ℝ≥0∞) ^ k := by
      have hsub : {ω : PathSpace Bool | ((k + 40 : ℕ) : WithTop ℕ) < T ω} ⊆
          {ω | ∀ j ∈ Finset.Icc 40 (40 + k), obs j ω = true} := fun ω hω j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact hobs_of_lt_T ω j (by omega)
          (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (by omega : j ≤ k + 40)) hω) (Or.inr hj.1)
      calc Q {ω | ((k + 40 : ℕ) : WithTop ℕ) < T ω}
          ≤ Q {ω | ∀ j ∈ Finset.Icc 40 (40 + k), obs j ω = true} := measure_mono hsub
        _ = (Ppost M 1 0 A B)⁻¹ *
              Ppost M 1 0 A (B ∩ {ω | ∀ j ∈ Finset.Icc 40 (40 + k), obs j ω = true}) :=
            cond_apply hB_meas _ _
        _ = ENNReal.ofReal (1 / 10) ^ (k + 1) := by
            rw [switch_post_B_Icc40_prob a₁ k, hPB, inv_inv, mul_comm _ (2 : ℝ≥0∞)⁻¹,
              ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
        _ = (1 / 10 : ℝ≥0∞) ^ (k + 1) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]; norm_num
        _ ≤ (1 / 10 : ℝ≥0∞) ^ k := by
            rw [pow_succ]; exact mul_le_of_le_one_right zero_le (by norm_num)
    have hsum40 : ∑ m ∈ Finset.range 40, Q {ω | (m : WithTop ℕ) < T ω} ≤ (6 : ℝ≥0∞) := by
      have hle_split : ∀ m ∈ Finset.range 40,
          Q {ω | (m : WithTop ℕ) < T ω} ≤ if m < 2 then (1 : ℝ≥0∞) else (1 / 10 : ℝ≥0∞) := by
        intro m hm; split_ifs with hm2
        · exact prob_le_one
        · exact hQ_m2 m (not_lt.mp hm2) (Finset.mem_range.mp hm)
      refine (Finset.sum_le_sum hle_split).trans ?_
      rw [show (40 : ℕ) = 2 + 38 by norm_num, Finset.sum_range_add,
        Finset.sum_congr rfl (fun m hm ↦ ite_eq_left (Finset.mem_range.mp hm)),
        Finset.sum_congr rfl (fun k _ ↦ ite_eq_right (by omega : ¬ 2 + k < 2))]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
      rw [show (38 : ℝ≥0∞) * (1 / 10) = ENNReal.ofReal 38 * ENNReal.ofReal (1 / 10) by
          rw [ENNReal.ofReal_ofNat, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
            ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by norm_num),
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have htsum_tail : ∑' k : ℕ, Q {ω | ((k + 40 : ℕ) : WithTop ℕ) < T ω} ≤ (2 : ℝ≥0∞) := by
      refine (tsum_le_tsum hQ_40).trans ?_
      rw [ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 1 / 10 = ENNReal.ofReal (9 / 10) by
          rw [show (1 / 10 : ℝ≥0∞) = ENNReal.ofReal (1 / 10) by
              rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
            show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
            ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num,
        ← ENNReal.ofReal_inv_of_pos (by norm_num), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hsplit := (CompleteLattice.summable
      (f := fun n ↦ Q {ω | ((n + 40 : ℕ) : WithTop ℕ) < T ω})).sum_add_tsum_nat_add'
      (k := 40) (f := fun m ↦ Q {ω | (m : WithTop ℕ) < T ω})
    rw [lintegral_enat_toENNReal_eq_tsum' hT_meas, ← hsplit]
    exact (add_le_add hsum40 htsum_tail).trans (by norm_num)
  have hStrict : (⨆ a₁ : Fin 2,
      ∫⁻ ω, ENat.toENNReal (T ω) ∂((Ppost M 1 0 A)[|{ω | A.act 1 ω = a₁}])) <
      lordenCost M 0 A T :=
    hUpper.trans_lt (lt_of_lt_of_le (by
      rw [show ENNReal.ofReal 10 = (10 : ℝ≥0∞) by norm_num,
        show ENNReal.ofReal 20 = (20 : ℝ≥0∞) by norm_num]; norm_num) hLorden)
  exact ⟨hLorden, hUpper, hStrict⟩

end Counterexample3

end Papers.arxiv_2310_17223
