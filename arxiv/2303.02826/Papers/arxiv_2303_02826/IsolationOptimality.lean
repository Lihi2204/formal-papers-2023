module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yousef Oleyaeimotlagh, Taposh Banerjee,
   Ahmad Taha, Eugene John, "Quickest Change Detection in Statistically Periodic Processes with
   Unknown Post-Change Distribution", arXiv:2303.02826 (v1), https://arxiv.org/abs/2303.02826v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2303_02826.JointIsolation

import PaperLib.Statistics.Sequential.Ville
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Joint Detection-Isolation Admissibility and Asymptotic Minimax Optimality

Finite-sample pre-change average run length (ARL) and post-change fault-isolation misclassification
bounds via Shiryaev–Roberts optional stopping, together with the universal multi-class minimax
lower bound and first-order asymptotic minimax optimality of both unwindowed and window-limited
multi-class joint detection-classification rules under standard Lean axioms.

## Main declarations

* `jointIsolation_arl_ge`, `windowJointIsolation_arl_ge`, `jointIsolation_misclassification_le`,
  `windowJointIsolation_misclassification_le`, `jointIsolation_mem_isolationConstraintClass`,
  `windowJointIsolation_mem_isolationConstraintClass`, `jointIsolation_admissible`,
  `windowJointIsolation_admissible`: finite-sample false-alarm and fault-isolation error bounds
  and asymptotic admissibility in `C_β` at threshold `A = log (4 M β)`.
* `maxWorstCaseLordenDelay_lower_bound`, `liminf_window_div_log_gt`,
  `maxWorstCaseLordenDelay_jointIsolation_lt_top`, `windowJointIsolation_asymptotic_optimality`,
  `jointIsolation_asymptotic_optimality`: universal multi-class minimax lower bound and
  first-order asymptotic optimality `~ log β / I*`.

## Source correspondence & errata

* `arXiv:2303.02826v1`,  (`main.tex:759-810`) and
  (`main.tex:812-936`).
* Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2303_02826

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Topology Asymptotics
open scoped ENNReal NNReal Nat

/-! ### Finite-sample ARL and fault-isolation error bounds (`main.tex:791-816`) -/

section IsolationAdmissibility

private lemma coe_withTop_eq_natCast : ∀ m : ℕ, ((m : WithTop ℕ) : ℕ∞) = (m : ℕ∞)
  | 0 => rfl
  | m + 1 => congrArg (· + 1) (coe_withTop_eq_natCast m)

private lemma mem_of_sInf_image_natCast_eq {E : Set ℕ} {n : ℕ}
    (h : sInf ((Nat.cast : ℕ → ℕ∞) '' E) = (n : ℕ∞)) : n ∈ E := by
  by_contra hn
  have hgt : ((n + 1 : ℕ) : ℕ∞) ≤ sInf ((Nat.cast : ℕ → ℕ∞) '' E) :=
    le_sInf fun _ ⟨m, hmE, hm⟩ ↦ hm ▸ Nat.cast_le.mpr (by
      have hle : n ≤ m := Nat.cast_le.mp (h ▸ sInf_le (mem_image_of_mem _ hmE))
      have : m ≠ n := fun hmn ↦ hn (hmn ▸ hmE); omega)
  have := Nat.cast_le.mp (hgt.trans_eq h); omega

private lemma isFiniteMeasure_trim_obs {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure (ℕ → 𝒳)}
    [IsProbabilityMeasure P] (k : ℕ) : IsFiniteMeasure (P.trim ((obsFiltration 𝒳).le k)) :=
  ⟨by rw [trim_measurableSet_eq ((obsFiltration 𝒳).le k) .univ]; exact measure_lt_top P _⟩

private lemma infinitePi_inter_eq_mul_obs {𝒳 : Type*} [MeasurableSpace 𝒳] (Q : ℕ → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (Q i)] (k : ℕ) {F B : Set (ℕ → 𝒳)}
    (hF : MeasurableSet[obsFiltration 𝒳 (k - 1)] F) (hB : MeasurableSet B) :
    Measure.infinitePi Q (F ∩ (fun ω j ↦ ω (k + j)) ⁻¹' B) =
      Measure.infinitePi Q F * Measure.infinitePi Q ((fun ω j ↦ ω (k + j)) ⁻¹' B) := by
  obtain ⟨F₀, hF₀, rfl⟩ := measurableSet_obsFiltration_iff.mp hF
  have hdisj : Disjoint (Set.Iio k) (Set.Ici k) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (mem_Iio.mp h1).not_ge (mem_Ici.mp h2)
  exact ((TauCeti.Probability.indepFun_domRestrict_infinitePi Q hdisj).comp
    (Measurable.of_eval (f := fun (z : Set.Iio k → 𝒳) (i : Finset.Icc 1 (k - 1)) ↦
      z ⟨i.1, by have := Finset.mem_Icc.mp i.2; simp; omega⟩) fun _ ↦ measurable_pi_apply _)
    (Measurable.of_eval (f := fun (z : Set.Ici k → 𝒳) (j : ℕ) ↦ z ⟨k + j, by simp⟩)
      fun _ ↦ measurable_pi_apply _)).measure_inter_preimage_eq_mul _ _ hF₀ hB

private lemma sr_optional_stopping_sum_bound {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    {P : Measure (ℕ → 𝒳)} [IsProbabilityMeasure P] (S : Finset ι)
    {L : ι → ℕ → (ℕ → 𝒳) → ℝ}
    (hL_meas : ∀ r ∈ S, ∀ n, StronglyMeasurable[obsFiltration 𝒳 (n + 1)] (L r n))
    (hL_int : ∀ r ∈ S, ∀ n, Integrable (L r n) P) (hL_nn : ∀ r ∈ S, ∀ n ω, 0 ≤ L r n ω)
    (hL_cond : ∀ r ∈ S, ∀ n, P[L r n | obsFiltration 𝒳 n] ≤ᵐ[P] 1)
    {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ) {F : Set (ℕ → 𝒳)}
    (hF_meas : ∀ K : ℕ, MeasurableSet {ω | ω ∈ F ∧ τ ω ≤ (K : ℕ∞)}) {B : ℝ}
    (hFB : ∀ ω ∈ F, ∀ n : ℕ, τ ω = (n : ℕ∞) →
      B ≤ ∑ r ∈ S, shiryaevRobertsProcess (L r) 0 n ω) :
    ENNReal.ofReal B * P {ω | ω ∈ F ∧ τ ω ≠ ⊤} ≤
      (S.card : ℝ≥0∞) * ∫⁻ ω, (τ ω).toENNReal ∂P := by
  let FK (K : ℕ) : Set (ℕ → 𝒳) := {ω | ω ∈ F ∧ τ ω ≤ (K : ℕ∞)}
  have hFK_mono : Monotone FK := fun _ _ hK ω hω ↦ ⟨hω.1, hω.2.trans (Nat.cast_le.mpr hK)⟩
  have hFK_union : (⋃ K : ℕ, FK K) = {ω | ω ∈ F ∧ τ ω ≠ ⊤} := by
    ext ω; simp only [mem_iUnion, FK, mem_ofPred_eq]
    refine ⟨fun ⟨K, hFω, hK⟩ ↦ ⟨hFω, ne_top_of_le_ne_top (ENat.natCast_ne_top K) hK⟩,
      fun ⟨hFω, hne⟩ ↦ ?_⟩
    lift τ ω to ℕ using hne with n; exact ⟨n, hFω, le_rfl⟩
  rw [← hFK_union, tendsto_nhds_unique (MeasureTheory.tendsto_measure_iUnion_atTop hFK_mono)
    (tendsto_atTop_iSup fun _ _ hK ↦ measure_mono (hFK_mono hK)), ENNReal.mul_iSup]
  refine iSup_le fun K ↦ ?_
  let τK (ω : ℕ → 𝒳) : WithTop ℕ := min (τ ω) (WithTop.some K)
  have hτK_stop : IsStoppingTime (obsFiltration 𝒳) τK := hτ.isStoppingTime.min_const K
  have hτK_le (ω : ℕ → 𝒳) : τK ω ≤ WithTop.some K := min_le_right _ _
  have hut_meas : Measurable (fun ω ↦ (((τK ω).untopA : ℕ) : ℝ)) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopA : ℕ) : ℝ))).comp hτK_stop.measurable'
  have hut_int : Integrable (fun ω ↦ (((τK ω).untopA : ℕ) : ℝ)) P :=
    Integrable.of_bound hut_meas.aestronglyMeasurable (K : ℝ) (Eventually.of_forall fun ω ↦ by
      have hle : (τK ω).untopA ≤ K := (WithTop.untopA_le_iff
        (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := K)) (hτK_le ω))).mpr (hτK_le ω)
      exact (Real.norm_of_nonneg (Nat.cast_nonneg _)).trans_le (Nat.cast_le.mpr hle))
  let R (r : ι) : ℕ → (ℕ → 𝒳) → ℝ := shiryaevRobertsProcess (L r) 0
  have hR_int (r : ι) (hr : r ∈ S) : Integrable (stoppedValue (R r) τK) P :=
    integrable_stoppedValue ℕ hτK_stop (integrable_shiryaevRobertsProcess le_rfl (hL_meas r hr)
      (hL_int r hr) (fun n ↦ Eventually.of_forall (hL_nn r hr n)) (hL_cond r hr)) hτK_le
  have hR_le (r : ι) (hr : r ∈ S) :
      ∫ ω, stoppedValue (R r) τK ω ∂P ≤ ∫ ω, (((τK ω).untopA : ℕ) : ℝ) ∂P := by
    let D (n : ℕ) (ω : ℕ → 𝒳) : ℝ := R r n ω - (0 + (n : ℝ))
    have hopt := (supermartingale_shiryaevRobertsProcess_sub_drift le_rfl (hL_meas r hr)
      (hL_int r hr) (fun n ↦ Eventually.of_forall (hL_nn r hr n))
      (hL_cond r hr)).expected_stoppedValue_le hτK_stop hτK_le
    rw [show (fun ω ↦ stoppedValue D τK ω) = fun ω ↦
        stoppedValue (R r) τK ω - (((τK ω).untopA : ℕ) : ℝ) from
      funext fun _ ↦ by simp [stoppedValue, D],
      show ∫ ω, D 0 ω ∂P = 0 by simp [D, R], integral_sub (hR_int r hr) hut_int] at hopt; linarith
  have hsum_int_and_eq : ∀ T₀ : Finset ι, (∀ r ∈ T₀, Integrable (stoppedValue (R r) τK) P) →
      Integrable (fun ω ↦ ∑ r ∈ T₀, stoppedValue (R r) τK ω) P ∧
        ∫ ω, (∑ r ∈ T₀, stoppedValue (R r) τK ω) ∂P =
          ∑ r ∈ T₀, ∫ ω, stoppedValue (R r) τK ω ∂P := by
    classical
    intro T₀
    induction T₀ using Finset.cons_induction with
    | empty => intro _; simp
    | cons a t _ ih =>
      intro ht; obtain ⟨hint_t, heq_t⟩ := ih fun r hr ↦ ht r (Finset.mem_cons_of_mem hr)
      have ha_int := ht a (Finset.mem_cons_self a t); simp_rw [Finset.sum_cons]
      exact ⟨ha_int.add hint_t, (integral_add ha_int hint_t).trans (congrArg _ heq_t)⟩
  obtain ⟨hsum_int, hsum_eq⟩ := hsum_int_and_eq S hR_int
  have hFK_pt : ∀ ω ∈ FK K, B ≤ ∑ r ∈ S, stoppedValue (R r) τK ω := by
    rintro ω ⟨hFω, hleK⟩
    cases hτw : τ ω with
    | top => exact absurd (hτw ▸ hleK) (not_le_of_gt (ENat.natCast_lt_top K))
    | coe n =>
      have hτK_eq : τK ω = WithTop.some n := by
        change min (τ ω) (WithTop.some K) = WithTop.some n; rw [hτw, ← coe_withTop_eq_natCast n]
        exact min_eq_left (WithTop.coe_le_coe.mpr (Nat.cast_le.mp (hτw ▸ hleK)))
      simp_rw [show ∀ r : ι, stoppedValue (R r) τK ω = R r n ω from fun r ↦ by
        change R r (τK ω).untopA ω = R r n ω; rw [hτK_eq]; rfl]
      exact hFB ω hFω n hτw
  have hut_le (ω : ℕ → 𝒳) : ENNReal.ofReal (((τK ω).untopA : ℕ) : ℝ) ≤ (τ ω).toENNReal := by
    cases h : τ ω with
    | top => simp
    | coe m =>
      have hm : τK ω = WithTop.some (min m K) := by
        change min (τ ω) (WithTop.some K) = WithTop.some (min m K)
        rw [h, ← coe_withTop_eq_natCast m]; rfl
      rw [show (τK ω).untopA = min m K by rw [hm]; rfl, ENNReal.ofReal_natCast,
        ENat.toENNReal_coe]; exact Nat.cast_le.mpr (min_le_left m K)
  calc ENNReal.ofReal B * P (FK K)
      = ∫⁻ _ in FK K, ENNReal.ofReal B ∂P := (setLIntegral_const (FK K) _).symm
    _ ≤ ∫⁻ ω in FK K, ENNReal.ofReal (∑ r ∈ S, stoppedValue (R r) τK ω) ∂P :=
        setLIntegral_mono' (hF_meas K) fun ω hω ↦ ENNReal.ofReal_le_ofReal (hFK_pt ω hω)
    _ ≤ ∫⁻ ω, ENNReal.ofReal (∑ r ∈ S, stoppedValue (R r) τK ω) ∂P := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ ω, (∑ r ∈ S, stoppedValue (R r) τK ω) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hsum_int (Eventually.of_forall fun ω ↦
          Finset.sum_nonneg fun r hr ↦
            shiryaevRobertsProcess_nonneg le_rfl (hL_nn r hr · ω) _)).symm
    _ ≤ ENNReal.ofReal ((S.card : ℝ) * ∫ ω, (((τK ω).untopA : ℕ) : ℝ) ∂P) :=
        ENNReal.ofReal_le_ofReal (hsum_eq.symm ▸
          (Finset.sum_le_card_nsmul S _ _ fun r hr ↦ hR_le r hr).trans_eq (nsmul_eq_mul _ _))
    _ = (S.card : ℝ≥0∞) * ∫⁻ ω, ENNReal.ofReal (((τK ω).untopA : ℕ) : ℝ) ∂P := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ofReal_integral_eq_lintegral_ofReal hut_int
            (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    _ ≤ (S.card : ℝ≥0∞) * ∫⁻ ω, (τ ω).toENNReal ∂P := by gcongr; exact hut_le _

variable {T M : ℕ} [NeZero T] {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma exp_le_sr_of_isolationClassStat_ge {μ : Measure 𝒳} {g₀ : Fin T → 𝒳 → ℝ}
    {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) {r : Fin M} {m : Fin (M + 1)} (hm : m ≠ r.succ)
    {n : ℕ} (hn : 1 ≤ n) {A : ℝ} {ω : ℕ → 𝒳} (hA : A ≤ isolationClassStat g₀ g r n ω) :
    Real.exp A ≤ shiryaevRobertsProcess (fun j ω' ↦
      g r (slotIdx T (j + 1)) (ω' (j + 1)) /
        allRegimeDensity g₀ g m (slotIdx T (j + 1)) (ω' (j + 1))) 0 n ω := by
  rw [isolationClassStat_of_one_le g₀ g r hn ω] at hA
  obtain ⟨k, hk, hk_eq⟩ := Finset.exists_mem_eq_sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    fun k ↦ (Finset.univ.erase r.succ).inf'
      ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero r).symm, Finset.mem_univ 0⟩⟩ fun m' ↦
        ∑ i ∈ Finset.Icc k n,
          Real.log (g r (slotIdx T i) (ω i) / allRegimeDensity g₀ g m' (slotIdx T i) (ω i))
  have hsum_ge : A ≤ ∑ i ∈ Finset.Icc k n,
      Real.log (g r (slotIdx T i) (ω i) / allRegimeDensity g₀ g m (slotIdx T i) (ω i)) :=
    (hA.trans_eq hk_eq).trans (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩))
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  have hm_pos (t : ℕ) : 0 < allRegimeDensity g₀ g m (slotIdx T t) (ω t) := by
    rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨s, rfl⟩
    · exact (hg₀ _).pos _
    · exact (hg s _).pos _
  have hexp_le : Real.exp A ≤ ∏ i ∈ Finset.Icc k n,
      (g r (slotIdx T i) (ω i) / allRegimeDensity g₀ g m (slotIdx T i) (ω i)) := by
    refine (Real.exp_le_exp.mpr hsum_ge).trans_eq ?_; rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (div_pos ((hg r _).pos _) (hm_pos i))
  rw [shiryaevRobertsProcess_zero_headStart_eq_sum_prod_Ico]
  refine hexp_le.trans ((?_ : ∏ i ∈ Finset.Icc k n, _ = ∏ j ∈ Finset.Ico (k - 1) n, _).trans_le
    (Finset.single_le_sum (f := fun k' ↦ ∏ j ∈ Finset.Ico k' n,
      (g r (slotIdx T (j + 1)) (ω (j + 1)) /
        allRegimeDensity g₀ g m (slotIdx T (j + 1)) (ω (j + 1))))
      (fun _ _ ↦ Finset.prod_nonneg fun j _ ↦ (div_pos ((hg r _).pos _) (hm_pos (j + 1))).le)
      (Finset.mem_range.mpr (by omega))))
  symm
  exact Finset.prod_nbij (fun j ↦ j + 1)
    (fun j hj ↦ by have := Finset.mem_Ico.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ by dsimp only at h; omega)
    (fun i hi ↦ ⟨i - 1,
      by have := Finset.mem_Icc.mp hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      by dsimp only; have := (Finset.mem_Icc.mp hi).1; omega⟩) (fun _ _ ↦ rfl)

private lemma preChangeLaw_eq_changePointLaw_one {μ : Measure 𝒳} (g₀ : Fin T → 𝒳 → ℝ) :
    preChangeLaw μ g₀ = changePointLaw μ g₀ g₀ 1 := by
  rw [preChangeLaw_def, changePointLaw_def]; congr 1; funext k; split_ifs <;> rfl

private lemma ratio_sr_hypotheses_changePointLaw_one {μ : Measure 𝒳} {f q p : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (hq : ∀ i, IsPosDensity μ (q i))
    (hp : ∀ i, IsPosDensity μ (p i)) (n : ℕ) :
    let P₁ := changePointLaw μ f q 1
    let L := fun ω : ℕ → 𝒳 ↦ p (slotIdx T (n + 1)) (ω (n + 1)) /
      q (slotIdx T (n + 1)) (ω (n + 1))
    StronglyMeasurable[obsFiltration 𝒳 (n + 1)] L ∧
      Integrable L P₁ ∧ (∀ ω, 0 ≤ L ω) ∧ P₁[L | obsFiltration 𝒳 n] ≤ᵐ[P₁] 1 := by
  let P₁ := changePointLaw μ f q 1
  let _ : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_changePointLaw hf (fun i ↦ (hq i).isDensity) 1
  let ratio (x : 𝒳) : ℝ := p (slotIdx T (n + 1)) x / q (slotIdx T (n + 1)) x
  have hrm : Measurable ratio := (hp _).measurable.div (hq _).measurable
  have hmap : P₁.map (fun ω : ℕ → 𝒳 ↦ ω (n + 1)) = densityMeasure μ (q (slotIdx T (n + 1))) :=
    ((isIPIDWithLaw_changePointLaw_one hf (fun i ↦ (hq i).isDensity)).2 (n + 1) (by omega)).2.map_eq
  have hsm : StronglyMeasurable[obsFiltration 𝒳 (n + 1)] (fun ω : ℕ → 𝒳 ↦ ratio (ω (n + 1))) := by
    have hev := measurable_eval_obsFiltration (𝒳 := 𝒳) (i := n + 1) (n := n + 1) (by omega) le_rfl
    let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 (n + 1)
    exact (hrm.comp hev).stronglyMeasurable
  have hint : Integrable (fun ω : ℕ → 𝒳 ↦ ratio (ω (n + 1))) P₁ := by
    refine (integrable_map_measure hrm.aestronglyMeasurable
      (measurable_pi_apply (n + 1)).aemeasurable).mp ?_
    rw [hmap, integrable_densityMeasure_iff (hq _).isDensity]
    exact (hp _).isDensity.integrable.congr
      (Eventually.of_forall fun x ↦ (mul_div_cancel₀ _ ((hq _).pos x).ne').symm)
  have hmean : ∫ ω, ratio (ω (n + 1)) ∂P₁ = 1 := by
    rw [← integral_map (measurable_pi_apply (n + 1)).aemeasurable hrm.aestronglyMeasurable,
      hmap, integral_densityMeasure (hq _).isDensity,
      show (fun x ↦ q (slotIdx T (n + 1)) x • ratio x) = p (slotIdx T (n + 1)) from
        funext fun x ↦ mul_div_cancel₀ _ ((hq _).pos x).ne', (hp _).isDensity.integral_eq_one]
  have hcond : P₁[fun ω ↦ ratio (ω (n + 1)) | obsFiltration 𝒳 n] ≤ᵐ[P₁] 1 := by
    let m₁ := MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω (n + 1)) inferInstance
    have hm₁ : m₁ ≤ MeasurableSpace.pi := fun _ ⟨s, hs, h⟩ ↦
      h ▸ hs.preimage (measurable_pi_apply (n + 1))
    have _ := isFiniteMeasure_trim_obs (P := P₁) n
    have hind : Indep m₁ (obsFiltration 𝒳 n) P₁ := by
      rw [ProbabilityTheory.Indep_iff]; rintro _ _ ⟨s, hs, rfl⟩ ht₂
      let Q (k : ℕ) : Measure 𝒳 := if k = 0 then densityMeasure μ (f 0)
        else if k < 1 then densityMeasure μ (f (slotIdx T k))
        else densityMeasure μ (q (slotIdx T k))
      let _ (k : ℕ) : IsProbabilityMeasure (Q k) := by
        dsimp [Q]; split_ifs <;> [exact (hf _).isProbabilityMeasure_densityMeasure;
          exact (hf _).isProbabilityMeasure_densityMeasure;
          exact (hq _).isDensity.isProbabilityMeasure_densityMeasure]
      rw [show P₁ = Measure.infinitePi Q from changePointLaw_def μ f q 1,
        show (fun ω : ℕ → 𝒳 ↦ ω (n + 1)) ⁻¹' s = (fun ω j ↦ ω ((n + 1) + j)) ⁻¹'
          ((fun y : ℕ → 𝒳 ↦ y 0) ⁻¹' s) by ext; simp, Set.inter_comm,
        infinitePi_inter_eq_mul_obs Q (n + 1) ht₂ (hs.preimage (measurable_pi_apply 0)), mul_comm]
    exact (MeasureTheory.condExp_indep_eq hm₁ ((obsFiltration 𝒳).le n)
      (hrm.stronglyMeasurable.comp_measurable (comap_measurable _)) hind).mono
      fun _ hω ↦ by dsimp only [Function.comp_def, Pi.one_apply] at hω ⊢; rw [hω, hmean]
  exact ⟨hsm, hint, fun ω ↦ (div_pos ((hp _).pos _) ((hq _).pos _)).le, hcond⟩

variable [NeZero M]

/-- Finite-sample pre-change average run length lower bound `\mathrm{E}_\infty[\tau_{dc}] \ge \beta`
at threshold `A = \log(4 M \beta)`. -/
theorem jointIsolation_arl_ge {μ : Measure 𝒳} {g₀ : Fin T → 𝒳 → ℝ} {g : Fin M → Fin T → 𝒳 → ℝ}
    (hg₀ : ∀ i, IsPosDensity μ (g₀ i)) (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) (β : ℝ) :
    ENNReal.ofReal β ≤ preChangeARL μ g₀
      (jointIsolationStoppingTime g₀ g (Real.log (4 * (M : ℝ) * β))) := by
  rcases le_or_gt β 0 with hβ | hβ
  · rw [ENNReal.ofReal_of_nonpos hβ]; exact zero_le
  · set A := Real.log (4 * (M : ℝ) * β); set τ := jointIsolationStoppingTime g₀ g A
    let P₀ := changePointLaw μ g₀ g₀ 1
    let _ : IsProbabilityMeasure P₀ := isProbabilityMeasure_changePointLaw
      (fun i ↦ (hg₀ i).isDensity) (fun i ↦ (hg₀ i).isDensity) 1
    by_cases htop : preChangeARL μ g₀ τ = ⊤
    · rw [htop]; exact le_top
    · have hτ : IsObsStoppingTime τ := (isObsDecisionPair_jointIsolation
        (fun i ↦ (hg₀ i).measurable) (fun ℓ i ↦ (hg ℓ i).measurable) A).isObsStoppingTime
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
      have hsub (r : Fin M) (n : ℕ) :=
        ratio_sr_hypotheses_changePointLaw_one (fun i ↦ (hg₀ i).isDensity) hg₀ (hg r) n
      let L (r : Fin M) (n : ℕ) (ω : ℕ → 𝒳) : ℝ :=
        g r (slotIdx T (n + 1)) (ω (n + 1)) / g₀ (slotIdx T (n + 1)) (ω (n + 1))
      have hsr := sr_optional_stopping_sum_bound (P := P₀) (S := Finset.univ) (L := L)
        (fun r _ n ↦ (hsub r n).1) (fun r _ n ↦ (hsub r n).2.1)
        (fun r _ n ↦ (hsub r n).2.2.1) (fun r _ n ↦ (hsub r n).2.2.2) hτ (F := Set.univ)
        (fun K ↦ by
          rw [show {ω | ω ∈ (Set.univ : Set (ℕ → 𝒳)) ∧ τ ω ≤ (K : ℕ∞)} =
            {ω | τ ω ≤ (K : ℕ∞)} by ext; simp]
          exact (obsFiltration 𝒳).le K _ (coe_withTop_eq_natCast K ▸ hτ.isStoppingTime K))
        (B := 4 * (M : ℝ) * β) fun ω _ n hτn ↦ by
          obtain ⟨r, hr_eq⟩ := exists_isolationClassStoppingTime_eq g₀ g A ω
          have hmem := mem_of_sInf_image_natCast_eq
            (isolationClassStoppingTime_def g₀ g r A ω ▸ hr_eq.trans hτn)
          have hexp := exp_le_sr_of_isolationClassStat_ge hg₀ hg (Fin.succ_ne_zero r).symm
            hmem.1 hmem.2
          rw [Real.exp_log (by positivity : 0 < 4 * (M : ℝ) * β)] at hexp
          exact hexp.trans (Finset.single_le_sum
            (f := fun s : Fin M ↦ shiryaevRobertsProcess (L s) 0 n ω)
            (fun s _ ↦ shiryaevRobertsProcess_nonneg le_rfl (fun k ↦ (hsub s k).2.2.1 ω) n)
            (Finset.mem_univ r))
      have htop' : ∫⁻ ω, (τ ω).toENNReal ∂P₀ ≠ ⊤ := by
        rwa [preChangeARL_def, preChangeLaw_eq_changePointLaw_one] at htop
      have hprob_one : P₀ {ω | ω ∈ (Set.univ : Set (ℕ → 𝒳)) ∧ τ ω ≠ ⊤} = 1 := by
        have hae : ({ω | ω ∈ (Set.univ : Set (ℕ → 𝒳)) ∧ τ ω ≠ ⊤} : Set (ℕ → 𝒳)) =ᵐ[P₀]
            Set.univ := by
          filter_upwards [ae_lt_top ((measurable_of_countable ENat.toENNReal).comp hτ.measurable)
            htop'] with ω hlt
          simp [show τ ω ≠ ⊤ from fun htop_w ↦ hlt.ne (by simp [htop_w])]
        rw [measure_congr hae, measure_univ]
      dsimp only [P₀] at hsr
      rw [hprob_one, mul_one, Finset.card_univ, Fintype.card_fin,
        ← preChangeLaw_eq_changePointLaw_one, ← preChangeARL_def,
        show 4 * (M : ℝ) * β = (M : ℝ) * (4 * β) by ring,
        ENNReal.ofReal_mul hM_pos.le, ENNReal.ofReal_natCast] at hsr
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
        ((ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr (NeZero.ne M))
          (ENNReal.natCast_ne_top M)).mp hsr)

/-- Finite-sample pre-change average run length lower bound
`\mathrm{E}_\infty[\tilde{\tau}_{dc}] \ge \beta` for window-limited joint isolation with any window
length `L : ℕ`. -/
theorem windowJointIsolation_arl_ge {μ : Measure 𝒳} {g₀ : Fin T → 𝒳 → ℝ}
    {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) (L : ℕ) (β : ℝ) :
    ENNReal.ofReal β ≤ preChangeARL μ g₀
      (windowJointIsolationStoppingTime g₀ g L (Real.log (4 * (M : ℝ) * β))) := by
  refine (jointIsolation_arl_ge hg₀ hg β).trans ?_; rw [preChangeARL_def, preChangeARL_def]
  exact lintegral_mono fun ω ↦ ENat.toENNReal_mono
    (jointIsolationStoppingTime_le_windowJointIsolationStoppingTime g₀ g L _ ω)

private lemma misclassification_le_of_stat_ge {μ : Measure 𝒳} {g₀ : Fin T → 𝒳 → ℝ}
    {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) {τ : (ℕ → 𝒳) → ℕ∞} {δ : (ℕ → 𝒳) → Fin M}
    (hpair : IsObsDecisionPair τ δ) {β : ℝ} (hβ : 0 < β)
    (hstat : ∀ ω (n : ℕ), τ ω = (n : ℕ∞) →
      1 ≤ n ∧ Real.log (4 * (M : ℝ) * β) ≤ isolationClassStat g₀ g (δ ω) n ω)
    (ℓ : Fin M) :
    changePointLaw μ g₀ (g ℓ) 1 {ω | τ ω ≠ ⊤ ∧ δ ω ≠ ℓ} ≤
      ENNReal.ofReal (1 / (4 * β)) * ∫⁻ ω, (τ ω).toENNReal ∂changePointLaw μ g₀ (g ℓ) 1 := by
  let P₁ := changePointLaw μ g₀ (g ℓ) 1
  let _ : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_changePointLaw (fun i ↦ (hg₀ i).isDensity) (fun i ↦ (hg ℓ i).isDensity) 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hsub (r : Fin M) (n : ℕ) :=
    ratio_sr_hypotheses_changePointLaw_one (fun i ↦ (hg₀ i).isDensity) (hg ℓ) (hg r) n
  let L (r : Fin M) (n : ℕ) (ω : ℕ → 𝒳) : ℝ :=
    g r (slotIdx T (n + 1)) (ω (n + 1)) / g ℓ (slotIdx T (n + 1)) (ω (n + 1))
  let S : Finset (Fin M) := Finset.univ.erase ℓ
  have hFK_meas (K : ℕ) : MeasurableSet {ω | ω ∈ {ω' : ℕ → 𝒳 | δ ω' ≠ ℓ} ∧ τ ω ≤ (K : ℕ∞)} := by
    have heq : {ω | ω ∈ {ω' : ℕ → 𝒳 | δ ω' ≠ ℓ} ∧ τ ω ≤ (K : ℕ∞)} =
        ⋃ n ∈ Finset.range (K + 1), ⋃ r ∈ S, {ω | τ ω = (n : ℕ∞) ∧ δ ω = r} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, S, Finset.mem_erase,
        Finset.mem_univ, and_true, exists_prop]
      refine ⟨fun ⟨hne, hle⟩ ↦ ?_, fun ⟨n, hn, r, hr, hτn, hδr⟩ ↦ ⟨hδr ▸ hr, ?_⟩⟩
      · cases hτw : τ ω with
        | top => exact absurd (hτw ▸ hle) (not_le_of_gt (ENat.natCast_lt_top K))
        | coe n => exact ⟨n, Nat.lt_succ_of_le (Nat.cast_le.mp (hτw ▸ hle)), δ ω, hne, rfl, rfl⟩
      · rw [hτn]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp hn)
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun n _ ↦ Finset.measurableSet_biUnion _ fun r _ ↦
      (obsFiltration 𝒳).le n _ (hpair.measurableSet_eq n r)
  have hsr := sr_optional_stopping_sum_bound (P := P₁) (S := S) (L := L)
    (fun r _ n ↦ (hsub r n).1) (fun r _ n ↦ (hsub r n).2.1)
    (fun r _ n ↦ (hsub r n).2.2.1) (fun r _ n ↦ (hsub r n).2.2.2)
    hpair.isObsStoppingTime hFK_meas (B := 4 * (M : ℝ) * β) fun ω (hne : δ ω ≠ ℓ) n hτn ↦ by
      obtain ⟨hn1, hA⟩ := hstat ω n hτn
      have hexp := exp_le_sr_of_isolationClassStat_ge hg₀ hg
        (fun h ↦ hne (Fin.succ_inj.mp h).symm) hn1 hA
      rw [Real.exp_log (by positivity : 0 < 4 * (M : ℝ) * β)] at hexp
      exact hexp.trans (Finset.single_le_sum
        (f := fun s : Fin M ↦ shiryaevRobertsProcess (L s) 0 n ω)
        (fun s _ ↦ shiryaevRobertsProcess_nonneg le_rfl (fun k ↦ (hsub s k).2.2.1 ω) n)
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ (δ ω)⟩))
  have hset : {ω | ω ∈ {ω' : ℕ → 𝒳 | δ ω' ≠ ℓ} ∧ τ ω ≠ ⊤} = {ω | τ ω ≠ ⊤ ∧ δ ω ≠ ℓ} := by
    ext ω; simp [and_comm]
  have hstep : (S.card : ℝ≥0∞) * ∫⁻ ω, (τ ω).toENNReal ∂P₁ ≤
      (M : ℝ≥0∞) * ∫⁻ ω, (τ ω).toENNReal ∂P₁ := by
    have hcard : (S.card : ℝ≥0∞) ≤ (M : ℝ≥0∞) :=
      Nat.cast_le.mpr (Finset.card_erase_le.trans_eq (by simp))
    gcongr
  have hleM : ENNReal.ofReal (4 * (M : ℝ) * β) * P₁ {ω | τ ω ≠ ⊤ ∧ δ ω ≠ ℓ} ≤
      ENNReal.ofReal (4 * (M : ℝ) * β) *
        (ENNReal.ofReal (1 / (4 * β)) * ∫⁻ ω, (τ ω).toENNReal ∂P₁) := by
    rw [← hset]; refine hsr.trans (hstep.trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      show (4 * (M : ℝ) * β) * (1 / (4 * β)) = (M : ℝ) by field_simp, ENNReal.ofReal_natCast]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top).mp hleM

/-- Finite-sample post-change fault-isolation error bound
`\mathrm{P}_1^{(\ell)}(\tau_{dc} < \infty, \delta_{dc} \ne \ell) \le (4 \beta)^{-1}
\mathrm{E}_1^{(\ell)}[\tau_{dc}]` at threshold `A = \log(4 M \beta)` for `0 < \beta`. -/
theorem jointIsolation_misclassification_le {μ : Measure 𝒳} {g₀ : Fin T → 𝒳 → ℝ}
    {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) {β : ℝ} (hβ : 0 < β) (ℓ : Fin M) :
    changePointLaw μ g₀ (g ℓ) 1
        {ω | jointIsolationStoppingTime g₀ g (Real.log (4 * (M : ℝ) * β)) ω ≠ ⊤ ∧
          jointIsolationDecision g₀ g (Real.log (4 * (M : ℝ) * β)) ω ≠ ℓ} ≤
      ENNReal.ofReal (1 / (4 * β)) *
        ∫⁻ ω, (jointIsolationStoppingTime g₀ g (Real.log (4 * (M : ℝ) * β)) ω).toENNReal
          ∂changePointLaw μ g₀ (g ℓ) 1 :=
  misclassification_le_of_stat_ge hg₀ hg (isObsDecisionPair_jointIsolation
    (fun i ↦ (hg₀ i).measurable) (fun r i ↦ (hg r i).measurable) _) hβ (fun ω _ hτn ↦
      mem_of_sInf_image_natCast_eq (isolationClassStoppingTime_def g₀ g _ _ ω ▸
        (isolationClassStoppingTime_jointIsolationDecision g₀ g _ ω).trans hτn)) ℓ

/-- Finite-sample post-change fault-isolation error bound
`\mathrm{P}_1^{(\ell)}(\tilde{\tau}_{dc} < \infty, \tilde{\delta}_{dc} \ne \ell) \le (4 \beta)^{-1}
\mathrm{E}_1^{(\ell)}[\tilde{\tau}_{dc}]` for window-limited joint isolation with any window
`L : ℕ` and `0 < \beta`. -/
theorem windowJointIsolation_misclassification_le {μ : Measure 𝒳} {g₀ : Fin T → 𝒳 → ℝ}
    {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) (L : ℕ) {β : ℝ} (hβ : 0 < β) (ℓ : Fin M) :
    changePointLaw μ g₀ (g ℓ) 1
        {ω | windowJointIsolationStoppingTime g₀ g L (Real.log (4 * (M : ℝ) * β)) ω ≠ ⊤ ∧
          windowJointIsolationDecision g₀ g L (Real.log (4 * (M : ℝ) * β)) ω ≠ ℓ} ≤
      ENNReal.ofReal (1 / (4 * β)) *
        ∫⁻ ω, (windowJointIsolationStoppingTime g₀ g L (Real.log (4 * (M : ℝ) * β)) ω).toENNReal
          ∂changePointLaw μ g₀ (g ℓ) 1 := by
  refine misclassification_le_of_stat_ge hg₀ hg (isObsDecisionPair_windowJointIsolation
    (fun i ↦ (hg₀ i).measurable) (fun r i ↦ (hg r i).measurable) L _) hβ (fun ω n hτn ↦ ?_) ℓ
  obtain ⟨hn1, hA⟩ := mem_of_sInf_image_natCast_eq
    (windowIsolationClassStoppingTime_def g₀ g L _ _ ω ▸
      (windowIsolationClassStoppingTime_achieves_min g₀ g L _ ω).trans hτn)
  exact ⟨hn1, hA.trans (windowIsolationClassStat_le_isolationClassStat g₀ g L _ n ω)⟩

/-- Membership of `(jointIsolationStoppingTime, jointIsolationDecision)` at threshold
`\log(4 M \beta)` in `isolationConstraintClass μ g₀ g β (1 / (4 * β))` for every `0 < β`. -/
theorem jointIsolation_mem_isolationConstraintClass {μ : Measure 𝒳} {g₀ : Fin T → 𝒳 → ℝ}
    {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) {β : ℝ} (hβ : 0 < β) :
    (jointIsolationStoppingTime g₀ g (Real.log (4 * (M : ℝ) * β)),
      jointIsolationDecision g₀ g (Real.log (4 * (M : ℝ) * β))) ∈
      isolationConstraintClass μ g₀ g β (1 / (4 * β)) :=
  mem_isolationConstraintClass_iff.mpr ⟨isObsDecisionPair_jointIsolation
    (fun i ↦ (hg₀ i).measurable) (fun r i ↦ (hg r i).measurable) _,
    jointIsolation_arl_ge hg₀ hg β, jointIsolation_misclassification_le hg₀ hg hβ⟩

/-- Membership of `(windowJointIsolationStoppingTime, windowJointIsolationDecision)` at threshold
`\log(4 M \beta)` in `isolationConstraintClass μ g₀ g β (1 / (4 * β))` for every `L : ℕ` and
`0 < β`. -/
theorem windowJointIsolation_mem_isolationConstraintClass {μ : Measure 𝒳} {g₀ : Fin T → 𝒳 → ℝ}
    {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) (L : ℕ) {β : ℝ} (hβ : 0 < β) :
    (windowJointIsolationStoppingTime g₀ g L (Real.log (4 * (M : ℝ) * β)),
      windowJointIsolationDecision g₀ g L (Real.log (4 * (M : ℝ) * β))) ∈
      isolationConstraintClass μ g₀ g β (1 / (4 * β)) :=
  mem_isolationConstraintClass_iff.mpr ⟨isObsDecisionPair_windowJointIsolation
    (fun i ↦ (hg₀ i).measurable) (fun r i ↦ (hg r i).measurable) L _,
    windowJointIsolation_arl_ge hg₀ hg L β, windowJointIsolation_misclassification_le hg₀ hg L hβ⟩

private lemma isEquivalent_log_inv_one_div_four_mul :
    Asymptotics.IsEquivalent atTop (fun β : ℝ ↦ Real.log (1 / (4 * β))⁻¹) Real.log := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim : Tendsto (fun β : ℝ ↦ Real.log 4 * (Real.log β)⁻¹ + 1) atTop
      (nhds (Real.log 4 * 0 + 1)) :=
    ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log 4)).add
      tendsto_const_nhds
  rw [mul_zero, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with β hβ
  have hlog : Real.log β ≠ 0 := (Real.log_pos hβ).ne'
  rw [Pi.div_apply, one_div, inv_inv, Real.log_mul (by norm_num) (by linarith : β ≠ 0), add_div,
    div_self hlog, div_eq_mul_inv]

/-- Asymptotic false-alarm and fault-isolation admissibility of `(τ_{dc}, δ_{dc})` at threshold
`A = \log(4 M \beta)`. -/
theorem jointIsolation_admissible {μ : Measure 𝒳} {g₀ : Fin T → 𝒳 → ℝ}
    {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) :
    IsAsymptoticIsolationAdmissible μ g₀ g
      (fun β ↦ jointIsolationStoppingTime g₀ g (Real.log (4 * (M : ℝ) * β)))
      (fun β ↦ jointIsolationDecision g₀ g (Real.log (4 * (M : ℝ) * β))) := by
  rw [isAsymptoticIsolationAdmissible_def]
  refine ⟨fun _ ↦ 0, fun β ↦ 1 / (4 * β), tendsto_const_nhds, ?_,
    isEquivalent_log_inv_one_div_four_mul, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    simpa only [add_zero, mul_one] using jointIsolation_mem_isolationConstraintClass hg₀ hg hβ

/-- Asymptotic false-alarm and fault-isolation admissibility of window-limited
`(\tilde{\tau}_{dc}, \tilde{\delta}_{dc})` at threshold `A = \log(4 M \beta)` for any window
schedule `L : ℝ → ℕ`. -/
theorem windowJointIsolation_admissible {μ : Measure 𝒳} {g₀ : Fin T → 𝒳 → ℝ}
    {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) (L : ℝ → ℕ) :
    IsAsymptoticIsolationAdmissible μ g₀ g
      (fun β ↦ windowJointIsolationStoppingTime g₀ g (L β) (Real.log (4 * (M : ℝ) * β)))
      (fun β ↦ windowJointIsolationDecision g₀ g (L β) (Real.log (4 * (M : ℝ) * β))) := by
  rw [isAsymptoticIsolationAdmissible_def]
  refine ⟨fun _ ↦ 0, fun β ↦ 1 / (4 * β), tendsto_const_nhds, ?_,
    isEquivalent_log_inv_one_div_four_mul, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    simpa only [add_zero, mul_one] using
      windowJointIsolation_mem_isolationConstraintClass hg₀ hg (L β) hβ

end IsolationAdmissibility

/-! ### Asymptotic minimax optimality of joint detection-classification (`main.tex:812-936`) -/

section IsolationMinimaxOptimality

private lemma measurableSet_obs_ge {𝒳 : Type*} [MeasurableSpace 𝒳] {τ : (ℕ → 𝒳) → ℕ∞}
    (hτ : IsObsStoppingTime τ) {k : ℕ} (hk : 1 ≤ k) :
    MeasurableSet[obsFiltration 𝒳 (k - 1)] {ω | ((k : ℕ) : ℕ∞) ≤ τ ω} := by
  have hm : MeasurableSet[obsFiltration 𝒳 (k - 1)] {ω | τ ω ≤ ((k - 1 : ℕ) : ℕ∞)} :=
    coe_withTop_eq_natCast (k - 1) ▸ hτ.isStoppingTime (k - 1)
  let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 (k - 1)
  exact (show {ω | ((k : ℕ) : ℕ∞) ≤ τ ω} = {ω | τ ω ≤ ((k - 1 : ℕ) : ℕ∞)}ᶜ by
    ext ω; simp only [mem_ofPred_eq, mem_compl_iff]
    cases τ ω with | top => simp [ENat.natCast_ne_top] | coe j => norm_cast; omega) ▸ hm.compl

private lemma tendsto_sum_finset_ennreal {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds 0) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons i s _ ih =>
    simp_rw [Finset.sum_cons]
    simpa using (hf i (Finset.mem_cons_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

variable {T M : ℕ} [NeZero T] {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma changePointLaw_inter_preimage_eq_mul_obs {μ : Measure 𝒳} {f g₁ : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, IsDensity μ (f i)) (hg₁ : ∀ i, IsDensity μ (g₁ i)) (ν k : ℕ) {F B : Set (ℕ → 𝒳)}
    (hF : MeasurableSet[obsFiltration 𝒳 (k - 1)] F) (hB : MeasurableSet B) :
    changePointLaw μ f g₁ ν (F ∩ (fun ω j ↦ ω (k + j)) ⁻¹' B) =
      changePointLaw μ f g₁ ν F * changePointLaw μ f g₁ ν ((fun ω j ↦ ω (k + j)) ⁻¹' B) := by
  let Q (n : ℕ) : Measure 𝒳 := if n = 0 then densityMeasure μ (f 0)
    else if n < ν then densityMeasure μ (f (slotIdx T n)) else densityMeasure μ (g₁ (slotIdx T n))
  let _ (n : ℕ) : IsProbabilityMeasure (Q n) := by
    dsimp [Q]; split_ifs <;> [exact (hf _).isProbabilityMeasure_densityMeasure;
      exact (hf _).isProbabilityMeasure_densityMeasure;
      exact (hg₁ _).isProbabilityMeasure_densityMeasure]
  rw [show changePointLaw μ f g₁ ν = Measure.infinitePi Q from changePointLaw_def μ f g₁ ν]
  exact infinitePi_inter_eq_mul_obs Q k hF hB

private lemma lintegral_one_le_worstCaseLordenDelay {μ : Measure 𝒳} {g₀ g₁ : Fin T → 𝒳 → ℝ}
    (hg₀ : ∀ i, IsDensity μ (g₀ i)) (hg₁ : ∀ i, IsDensity μ (g₁ i)) {τ : (ℕ → 𝒳) → ℕ∞}
    (hτ : IsObsStoppingTime τ) :
    ∫⁻ ω, (τ ω).toENNReal ∂changePointLaw μ g₀ g₁ 1 ≤ worstCaseLordenDelay μ g₀ g₁ τ := by
  let P₁ := changePointLaw μ g₀ g₁ 1
  let _ : IsProbabilityMeasure P₁ := isProbabilityMeasure_changePointLaw hg₀ hg₁ 1
  have h1 : essSupCondLordenDelay μ g₀ g₁ 1 τ ≤ worstCaseLordenDelay μ g₀ g₁ τ := by
    rw [worstCaseLordenDelay_def]; exact le_iSup (fun k ↦ essSupCondLordenDelay μ g₀ g₁ (k + 1) τ) 0
  have h2 := (essSupCondLordenDelay_le_iff hg₀ hg₁ hτ.measurable).mp h1 Set.univ
    (@MeasurableSet.univ _ (obsFiltration 𝒳 0))
  rw [setLIntegral_univ, measure_univ, mul_one] at h2
  exact (lintegral_congr fun ω ↦ by cases τ ω <;> [rfl; norm_cast]).trans_le h2

private lemma contradiction_of_postChange_delay_le {μ : Measure 𝒳} {g₀ : Fin T → 𝒳 → ℝ}
    {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsDensity μ (g₀ i))
    (hg : ∀ s i, IsPosDensity μ (g s i)) {ℓ r : Fin M} (hrℓ : r ≠ ℓ)
    {τ' : (ℕ → 𝒳) → ℕ∞} {δ' : (ℕ → 𝒳) → Fin M} (hpair : IsObsDecisionPair τ' δ')
    {N : ℕ} (hN : 1 ≤ N) {ε B a : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (ha₀ : 0 ≤ a)
    (hW_ℓ : ∫⁻ ω, (τ' ω).toENNReal ∂changePointLaw μ g₀ (g ℓ) 1 ≤
      ENNReal.ofReal ((1 - ε) * (N : ℝ)))
    (hW_r : ∫⁻ ω, (τ' ω).toENNReal ∂changePointLaw μ g₀ (g r) 1 ≤
      ENNReal.ofReal ((1 - ε) * (N : ℝ)))
    (hmis_ℓ : changePointLaw μ g₀ (g ℓ) 1 {ω | τ' ω ≠ ⊤ ∧ δ' ω ≠ ℓ} ≤
      ENNReal.ofReal a * ∫⁻ ω, (τ' ω).toENNReal ∂changePointLaw μ g₀ (g ℓ) 1)
    (hmis_r : changePointLaw μ g₀ (g r) 1 {ω | τ' ω ≠ ⊤ ∧ δ' ω ≠ r} ≤
      ENNReal.ofReal a * ∫⁻ ω, (τ' ω).toENNReal ∂changePointLaw μ g₀ (g r) 1)
    (hBad : changePointLaw μ g₀ (g ℓ) 1
      {ω | B ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun t ↦
        ∑ i ∈ Finset.Icc 1 (1 + t),
          Real.log (g ℓ (slotIdx T i) (ω i) / g r (slotIdx T i) (ω i)))} ≤
        ENNReal.ofReal (ε / 4))
    (ha1 : a * (N : ℝ) ≤ ε / 4) (ha2 : Real.exp B * (a * (N : ℝ)) < ε / 2) : False := by
  let Pℓ := changePointLaw μ g₀ (g ℓ) 1; let Pr := changePointLaw μ g₀ (g r) 1
  let _ : IsProbabilityMeasure Pℓ :=
    isProbabilityMeasure_changePointLaw hg₀ (fun i ↦ (hg ℓ i).isDensity) 1
  let _ : IsProbabilityMeasure Pr :=
    isProbabilityMeasure_changePointLaw hg₀ (fun i ↦ (hg r i).isDensity) 1
  let Hgt : Set (ℕ → 𝒳) := {ω | ((N + 1 : ℕ) : ℕ∞) ≤ τ' ω}
  have hHgt_amb : MeasurableSet Hgt :=
    (obsFiltration 𝒳).le N _ (measurableSet_obs_ge hpair.isObsStoppingTime (by omega))
  have hPℓ_Hgt : Pℓ Hgt ≤ ENNReal.ofReal (1 - ε) := by
    refine (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top N)).mp ?_
    calc (N : ℝ≥0∞) * Pℓ Hgt = ∫⁻ _ in Hgt, (N : ℝ≥0∞) ∂Pℓ := by simp
      _ ≤ ∫⁻ ω in Hgt, (τ' ω).toENNReal ∂Pℓ := setLIntegral_mono' hHgt_amb fun ω hω ↦ by
          simpa using ENat.toENNReal_mono ((Nat.cast_le.mpr (Nat.le_succ N)).trans hω)
      _ ≤ ENNReal.ofReal ((1 - ε) * (N : ℝ)) := (setLIntegral_le_lintegral _ _).trans hW_ℓ
      _ = (N : ℝ≥0∞) * ENNReal.ofReal (1 - ε) := by
          rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_natCast, mul_comm]
  have haN_le (s : Fin M) (hmis : changePointLaw μ g₀ (g s) 1 {ω | τ' ω ≠ ⊤ ∧ δ' ω ≠ s} ≤
      ENNReal.ofReal a * ∫⁻ ω, (τ' ω).toENNReal ∂changePointLaw μ g₀ (g s) 1)
      (hW : ∫⁻ ω, (τ' ω).toENNReal ∂changePointLaw μ g₀ (g s) 1 ≤
        ENNReal.ofReal ((1 - ε) * (N : ℝ))) :
      changePointLaw μ g₀ (g s) 1 {ω | τ' ω ≠ ⊤ ∧ δ' ω ≠ s} ≤ ENNReal.ofReal (a * (N : ℝ)) := by
    refine hmis.trans ((mul_le_mul_right hW (ENNReal.ofReal a)).trans ?_)
    rw [← ENNReal.ofReal_mul ha₀]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Nat.cast_nonneg N) (by linarith)) ha₀)
  have hPℓ_mis : Pℓ {ω | τ' ω ≠ ⊤ ∧ δ' ω ≠ ℓ} ≤ ENNReal.ofReal (ε / 4) :=
    (haN_le ℓ hmis_ℓ hW_ℓ).trans (ENNReal.ofReal_le_ofReal ha1)
  have hPr_mis : Pr {ω | τ' ω ≠ ⊤ ∧ δ' ω ≠ r} ≤ ENNReal.ofReal (a * (N : ℝ)) := haN_le r hmis_r hW_r
  let Bad : Set (ℕ → 𝒳) := {ω | B ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
    (fun t ↦ ∑ i ∈ Finset.Icc 1 (1 + t),
      Real.log (g ℓ (slotIdx T i) (ω i) / g r (slotIdx T i) (ω i)))}
  let E (t : ℕ) : Set (ℕ → 𝒳) := {ω | τ' ω = ((1 + t : ℕ) : ℕ∞) ∧ δ' ω = ℓ} ∩
    {ω | ∑ i ∈ Finset.Icc 1 (1 + t),
      Real.log (g ℓ (slotIdx T i) (ω i) / g r (slotIdx T i) (ω i)) ≤ B}
  have hE_obs (t : ℕ) : MeasurableSet[obsFiltration 𝒳 (1 + t)] (E t) := by
    have hm1 := hpair.measurableSet_eq (1 + t) ℓ
    let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 (1 + t)
    refine hm1.inter (measurableSet_le (Finset.measurable_sum _ fun i hi ↦ ?_) measurable_const)
    have hev := measurable_eval_obsFiltration (𝒳 := 𝒳)
      (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
    exact (((hg ℓ _).measurable.comp hev).div ((hg r _).measurable.comp hev)).log
  have hE_amb (t : ℕ) : MeasurableSet (E t) := (obsFiltration 𝒳).le (1 + t) _ (hE_obs t)
  have hE_disj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) E := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦
      hne (Nat.add_left_cancel (Nat.cast_injective (h1.1.1.symm.trans h2.1.1)))
  have huniv_sub : (Set.univ : Set (ℕ → 𝒳)) ⊆
      (Hgt ∪ {ω | τ' ω ≠ ⊤ ∧ δ' ω ≠ ℓ}) ∪ (Bad ∪ ⋃ t ∈ Finset.range N, E t) := by
    intro ω _
    by_cases hgt : ((N + 1 : ℕ) : ℕ∞) ≤ τ' ω
    · exact Or.inl (Or.inl hgt)
    · cases hτw : τ' ω with
      | top => rw [hτw] at hgt; exact absurd le_top hgt
      | coe m =>
        have hm1 : 1 ≤ m := Nat.cast_le.mp (hτw ▸ hpair.isObsStoppingTime.one_le ω)
        have hmN : m ≤ N := by have : ¬ N + 1 ≤ m := mt Nat.cast_le.mpr (hτw ▸ hgt); omega
        by_cases hδ : δ' ω = ℓ
        · by_cases hb : ω ∈ Bad
          · exact Or.inr (Or.inl hb)
          · refine Or.inr (Or.inr (mem_biUnion (Finset.mem_range.mpr (by omega : m - 1 < N))
              ⟨⟨by rw [hτw, Nat.add_sub_of_le hm1], hδ⟩, ?_⟩))
            simp only [Bad, mem_ofPred_eq, not_le] at hb
            exact (Finset.le_sup' (f := fun s ↦ ∑ i ∈ Finset.Icc 1 (1 + s),
              Real.log (g ℓ (slotIdx T i) (ω i) / g r (slotIdx T i) (ω i)))
              (Finset.mem_range.mpr (by omega : m - 1 < N + 1))).trans hb.le
        · exact Or.inl (Or.inr ⟨by simp [hτw], hδ⟩)
  have hsum_ge : ENNReal.ofReal (ε / 2) ≤ ∑ t ∈ Finset.range N, Pℓ (E t) := by
    have h1 : (1 : ℝ≥0∞) ≤ Pℓ Hgt + Pℓ {ω | τ' ω ≠ ⊤ ∧ δ' ω ≠ ℓ} +
        (Pℓ Bad + ∑ t ∈ Finset.range N, Pℓ (E t)) :=
      measure_univ.symm.trans_le ((measure_mono huniv_sub).trans ((measure_union_le _ _).trans
        ((add_le_add (measure_union_le _ _) (measure_union_le _ _)).trans
          (add_le_add_right (add_le_add_right (measure_biUnion_finset_le _ _) _) _))))
    have h2 : Pℓ Hgt + Pℓ {ω | τ' ω ≠ ⊤ ∧ δ' ω ≠ ℓ} + Pℓ Bad ≤ ENNReal.ofReal (1 - ε / 2) := by
      refine (add_le_add (add_le_add hPℓ_Hgt hPℓ_mis) hBad).trans_eq ?_
      rw [← ENNReal.ofReal_add (by linarith) (by positivity),
        ← ENNReal.ofReal_add (by linarith) (by positivity)]; ring_nf
    have h3 : ENNReal.ofReal (1 - ε / 2) + ENNReal.ofReal (ε / 2) ≤
        ENNReal.ofReal (1 - ε / 2) + ∑ t ∈ Finset.range N, Pℓ (E t) := by
      rw [← ENNReal.ofReal_add (by linarith) (by positivity), sub_add_cancel, ENNReal.ofReal_one]
      exact h1.trans (by rw [← add_assoc]; gcongr)
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h3
  have hPℓ_Et (t : ℕ) : Pℓ (E t) ≤ ENNReal.ofReal (Real.exp B) * Pr (E t) := by
    rw [changePointLaw_one_apply_eq_setLIntegral hg₀ (hg ℓ) (hg r) (hE_obs t)]
    refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (Real.exp B)) (hE_amb t)
      fun ω hω ↦ ENNReal.ofReal_le_ofReal ?_).trans_eq (by simp [Pr])
    rw [show ∏ i ∈ Finset.Icc 1 (1 + t), (g ℓ (slotIdx T i) (ω i) / g r (slotIdx T i) (ω i)) =
        Real.exp (∑ i ∈ Finset.Icc 1 (1 + t),
          Real.log (g ℓ (slotIdx T i) (ω i) / g r (slotIdx T i) (ω i))) by
      rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ ↦
        (Real.exp_log (div_pos ((hg ℓ _).pos _) ((hg r _).pos _))).symm]
    exact Real.exp_le_exp.mpr hω.2
  have hbiU_mis : (⋃ t ∈ Finset.range N, E t) ⊆ {ω | τ' ω ≠ ⊤ ∧ δ' ω ≠ r} := fun ω hω ↦ by
    obtain ⟨t, _, ⟨hτt, hδt⟩, _⟩ := mem_iUnion₂.mp hω; exact ⟨by simp [hτt], hδt ▸ hrℓ.symm⟩
  have hsum_le : ∑ t ∈ Finset.range N, Pℓ (E t) ≤ ENNReal.ofReal (Real.exp B * (a * (N : ℝ))) := by
    calc ∑ t ∈ Finset.range N, Pℓ (E t)
        ≤ ∑ t ∈ Finset.range N, ENNReal.ofReal (Real.exp B) * Pr (E t) :=
          Finset.sum_le_sum fun t _ ↦ hPℓ_Et t
      _ = ENNReal.ofReal (Real.exp B) * Pr (⋃ t ∈ Finset.range N, E t) := by
          rw [← Finset.mul_sum, measure_biUnion_finset hE_disj fun t _ ↦ hE_amb t]
      _ ≤ ENNReal.ofReal (Real.exp B) * Pr {ω | τ' ω ≠ ⊤ ∧ δ' ω ≠ r} := by gcongr
      _ ≤ ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (a * (N : ℝ)) := by gcongr
      _ = ENNReal.ofReal (Real.exp B * (a * (N : ℝ))) :=
          (ENNReal.ofReal_mul (Real.exp_pos B).le).symm
  exact ha2.not_ge ((ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.exp_pos B).le (mul_nonneg ha₀ (Nat.cast_nonneg N)))).mp
      (hsum_ge.trans hsum_le))

variable [NeZero M]

/-- Universal asymptotic minimax lower bound across every asymptotically admissible joint
detection-classification family `(τ, δ)` when `0 < I^* < \infty`. -/
theorem maxWorstCaseLordenDelay_lower_bound {μ : Measure 𝒳} [SigmaFinite μ]
    {g₀ : Fin T → 𝒳 → ℝ} {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) (hpos : 0 < minIsolationKLDiv μ g₀ g)
    (hfin : minIsolationKLDiv μ g₀ g ≠ ⊤) {τ : ℝ → (ℕ → 𝒳) → ℕ∞}
    {δ : ℝ → (ℕ → 𝒳) → Fin M} (hadm : IsAsymptoticIsolationAdmissible μ g₀ g τ δ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ β : ℝ in atTop,
      ENNReal.ofReal ((1 - η) * (Real.log β / (minIsolationKLDiv μ g₀ g).toReal)) ≤
        maxWorstCaseLordenDelay μ g₀ g (τ β) := by
  set Istar := (minIsolationKLDiv μ g₀ g).toReal
  have hI_pos : 0 < Istar := ENNReal.toReal_pos hpos.ne' hfin
  rcases le_or_gt 1 η with hη1 | hη1
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (div_nonneg (Real.log_nonneg hβ) hI_pos.le))]; exact zero_le
  · obtain ⟨ℓ, m, hm_ne, hm_eq⟩ := exists_eq_minIsolationKLDiv μ g₀ g
    rw [isAsymptoticIsolationAdmissible_def] at hadm
    obtain ⟨o, a, ho, ha_pos, ha_eqv, hmem⟩ := hadm
    rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨r, rfl⟩
    · rw [isolationKLDiv_zero] at hm_eq
      have hpos₀ : 0 < periodicKLDiv μ (g ℓ) g₀ := hm_eq ▸ hpos
      have hfin₀ : periodicKLDiv μ (g ℓ) g₀ ≠ ⊤ := hm_eq ▸ hfin
      have hI_eq : (periodicKLDiv μ (g ℓ) g₀).toReal = Istar := congrArg ENNReal.toReal hm_eq
      have hlim_half := (tendsto_iInf_worstCaseLordenDelay_div hg₀ (hg ℓ) hpos₀ hfin₀).comp
        (tendsto_id.atTop_div_const zero_lt_two)
      have ho_gt : ∀ᶠ β in atTop, -1 / 2 < o β := (tendsto_order.mp ho).1 (-1 / 2) (by norm_num)
      filter_upwards [eventually_gt_atTop (max 2 ((2 : ℝ) ^ (2 / η))),
        (tendsto_order.mp hlim_half).1 (1 - η / 2) (by linarith), ho_gt, hmem]
        with β hβ hJβ hoβ hmβ
      have hβ_gt2 : 2 < β := lt_of_le_of_lt (le_max_left _ _) hβ; have hβ_pos : 0 < β := by linarith
      have hlog_half_pos : 0 < Real.log (β / 2) := Real.log_pos (by linarith)
      have hlog_cmp : (1 - η) * (Real.log β / Istar) ≤
          (1 - η / 2) * (Real.log (β / 2) / Istar) := by
        have h2_lt : Real.log 2 < (η / 2) * Real.log β := by
          have hlp := Real.log_lt_log (Real.rpow_pos_of_pos zero_lt_two _)
            (lt_of_le_of_lt (le_max_right _ _) hβ)
          rw [Real.log_rpow zero_lt_two, div_mul_eq_mul_div] at hlp
          have := (div_lt_iff₀ hη).mp hlp; linarith
        have hnum : (1 - η) * Real.log β ≤ (1 - η / 2) * (Real.log β - Real.log 2) := by
          nlinarith [Real.log_pos (by linarith : (1 : ℝ) < 2)]
        rw [Real.log_div hβ_pos.ne' two_ne_zero]
        simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hnum hI_pos.le
      obtain ⟨hpair, hARL, _⟩ := mem_isolationConstraintClass_iff.mp hmβ
      let J := ⨅ τ' ∈ {τ' | IsObsStoppingTime τ' ∧ ENNReal.ofReal (β / 2) ≤ preChangeARL μ g₀ τ'},
        worstCaseLordenDelay μ g₀ (g ℓ) τ'
      have hJ_le : J ≤ maxWorstCaseLordenDelay μ g₀ g (τ β) :=
        (iInf₂_le (τ β) ⟨hpair.isObsStoppingTime,
          (ENNReal.ofReal_le_ofReal (by nlinarith)).trans hARL⟩).trans
          (worstCaseLordenDelay_le_maxWorstCaseLordenDelay μ g₀ g (τ β) ℓ)
      rw [hI_eq] at hJβ
      exact ((ENNReal.ofReal_le_ofReal (hlog_cmp.trans ((lt_div_iff₀
        (div_pos hlog_half_pos hI_pos)).mp hJβ).le)).trans ENNReal.ofReal_toReal_le).trans hJ_le
    · let ε := min (η / 4) (1 / 8); have hε_le : ε ≤ 1 / 8 := min_le_right _ _
      have hε_pos : 0 < ε := by positivity
      have hε_η : 4 * ε ≤ η := by have := min_le_left (η / 4) (1 / 8); linarith
      have hrℓ : r ≠ ℓ := fun h ↦ hm_ne (congrArg Fin.succ h); rw [isolationKLDiv_succ] at hm_eq
      have hpos_r : 0 < periodicKLDiv μ (g ℓ) (g r) := hm_eq ▸ hpos
      have hfin_r : periodicKLDiv μ (g ℓ) (g r) ≠ ⊤ := hm_eq ▸ hfin
      have hI_eq : (periodicKLDiv μ (g ℓ) (g r)).toReal = Istar := congrArg ENNReal.toReal hm_eq
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp (tendsto_iSup_prob_sup_sum_llr_ge
        (fun i ↦ (hg₀ i).isDensity) (hg r) (hg ℓ) hpos_r hfin_r (δ := ε) hε_pos)).2
        (ENNReal.ofReal (ε / 4)) (ENNReal.ofReal_pos.mpr (by positivity)))
      obtain ⟨u, hu_lim, ha_eq⟩ := Asymptotics.isEquivalent_iff_exists_eq_mul.mp ha_eqv
      have hu_gt : ∀ᶠ β in atTop, 1 - ε < u β := (tendsto_order.mp hu_lim).1 (1 - ε) (by linarith)
      let x₀ := max (max (Istar * (((max N₀ 1 + 1 : ℕ) : ℝ) / (1 - 3 * ε)))
        (Istar / (3 * ε ^ 2))) (16 / (ε ^ 3 * Istar))
      filter_upwards [eventually_gt_atTop (max 2 (Real.exp x₀)), ha_pos, ha_eq, hu_gt, hmem]
        with β hβ haβ ha_mul huβ hmβ
      have hβ_gt2 : 2 < β := lt_of_le_of_lt (le_max_left _ _) hβ; have hβ_pos : 0 < β := by linarith
      let x := Real.log β; let L := x / Istar; let N := ⌊(1 - 3 * ε) * L⌋₊
      have hx_gt : x₀ < x := by
        rw [← Real.exp_lt_exp, Real.exp_log hβ_pos]; exact lt_of_le_of_lt (le_max_right _ _) hβ
      have hx_pos : 0 < x := Real.log_pos (by linarith)
      have hL_pos : 0 < L := div_pos hx_pos hI_pos
      have hN_ge : max N₀ 1 ≤ N := Nat.le_floor (by
        have := (div_lt_iff₀ (by linarith : 0 < 1 - 3 * ε)).mp ((lt_div_iff₀' hI_pos).mpr
          (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hx_gt))
        dsimp [L]; push_cast at this ⊢; linarith)
      obtain ⟨hpair, _, hmis⟩ := mem_isolationConstraintClass_iff.mp hmβ
      refine (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by linarith : 1 - η ≤ 1 - 4 * ε) hL_pos.le)).trans ?_
      by_contra hlt; push Not at hlt
      have hN_lower : (1 - 4 * ε) * L ≤ (1 - ε) * (N : ℝ) := by
        have := Nat.lt_floor_add_one ((1 - 3 * ε) * L)
        have hL2 : 1 < 3 * ε ^ 2 * L := by
          dsimp [L]; rw [show 3 * ε ^ 2 * (x / Istar) = (3 * ε ^ 2 * x) / Istar by ring,
            lt_div_iff₀ hI_pos]
          linarith [(div_lt_iff₀ (by positivity : 0 < 3 * ε ^ 2)).mp
            (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hx_gt)]
        nlinarith
      have hW_bound (s : Fin M) : ∫⁻ ω, (τ β ω).toENNReal ∂changePointLaw μ g₀ (g s) 1 ≤
          ENNReal.ofReal ((1 - ε) * (N : ℝ)) :=
        (lintegral_one_le_worstCaseLordenDelay (fun i ↦ (hg₀ i).isDensity)
          (fun i ↦ (hg s i).isDensity) hpair.isObsStoppingTime).trans
          ((worstCaseLordenDelay_le_maxWorstCaseLordenDelay μ g₀ g (τ β) s).trans
            (hlt.le.trans (ENNReal.ofReal_le_ofReal hN_lower)))
      let B := Istar * (1 + ε) * (N : ℝ)
      have hN_le_L : (N : ℝ) ≤ (1 - 3 * ε) * L := Nat.floor_le (mul_nonneg (by linarith) hL_pos.le)
      have hN_le_x : (N : ℝ) ≤ x / Istar :=
        hN_le_L.trans (mul_le_of_le_one_left hL_pos.le (by linarith))
      have hB_le : B ≤ (1 - 2 * ε) * x := by
        have h1 := mul_le_mul_of_nonneg_left hN_le_L (by positivity : 0 ≤ Istar * (1 + ε))
        rw [show Istar * (1 + ε) * ((1 - 3 * ε) * L) = (1 - 2 * ε - 3 * ε ^ 2) * x by
          dsimp [L]; have := hI_pos.ne'; field_simp; ring] at h1; nlinarith [sq_nonneg ε]
      have ha_le : a β ≤ Real.exp (-(1 - ε) * x) := by
        have hlog_inv : (1 - ε) * x ≤ Real.log (a β)⁻¹ := by
          simpa only [Pi.mul_apply, x] using
            (mul_le_mul_of_nonneg_right huβ.le hx_pos.le).trans_eq ha_mul.symm
        rw [Real.log_inv] at hlog_inv
        simpa only [Real.exp_log haβ] using Real.exp_le_exp.mpr (by linarith : Real.log (a β) ≤ _)
      have hexp_decay : Real.exp (-ε * x) * (x / Istar) < ε / 4 := by
        have h2 := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity : 0 < ε ^ 3 * Istar)).mp
          (lt_of_le_of_lt (le_max_right _ _) hx_gt)) hx_pos
        have h3 : x / Istar < (ε / 4) * ((ε * x / 2) ^ 2) := (div_lt_iff₀ hI_pos).mpr
          (by linarith [show x * (ε ^ 3 * Istar) * x =
            16 * ((ε / 4) * ((ε * x / 2) ^ 2) * Istar) by ring])
        have hsq : (ε * x / 2) ^ 2 ≤ Real.exp (ε * x) := by
          have hp := pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (ε * x / 2)] : ε * x / 2 ≤ Real.exp (ε * x / 2)) 2
          rwa [show (Real.exp (ε * x / 2)) ^ 2 = Real.exp (ε * x) by
            rw [sq, ← Real.exp_add]; ring_nf] at hp
        calc Real.exp (-ε * x) * (x / Istar)
            < Real.exp (-ε * x) * ((ε / 4) * Real.exp (ε * x)) :=
              mul_lt_mul_of_pos_left (h3.trans_le (mul_le_mul_of_nonneg_left hsq (by positivity)))
                (Real.exp_pos _)
          _ = ε / 4 := by
              rw [mul_comm (ε / 4), ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel,
                Real.exp_zero, one_mul]
      have ha1 : a β * (N : ℝ) ≤ ε / 4 :=
        (mul_le_mul (ha_le.trans (Real.exp_le_exp.mpr (by nlinarith))) hN_le_x
          (Nat.cast_nonneg N) (Real.exp_pos _).le).trans hexp_decay.le
      have ha2 : Real.exp B * (a β * (N : ℝ)) < ε / 2 := by
        have hBa : Real.exp B * a β ≤ Real.exp (-ε * x) :=
          (mul_le_mul_of_nonneg_left ha_le (Real.exp_pos _).le).trans
            ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.mpr (by linarith)))
        exact (mul_assoc _ _ _).symm.trans_lt
          ((mul_le_mul hBa hN_le_x (Nat.cast_nonneg N) (Real.exp_pos _).le).trans_lt
            (hexp_decay.trans_le (by linarith : ε / 4 ≤ ε / 2)))
      have hBad : changePointLaw μ g₀ (g ℓ) 1
          {ω | B ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun t ↦
            ∑ i ∈ Finset.Icc 1 (1 + t),
              Real.log (g ℓ (slotIdx T i) (ω i) / g r (slotIdx T i) (ω i)))} ≤
          ENNReal.ofReal (ε / 4) := by
        have hk0 := (le_iSup (fun j : ℕ ↦ changePointLaw μ g₀ (g ℓ) (j + 1)
          {ω | (periodicKLDiv μ (g ℓ) (g r)).toReal * (1 + ε) * (N : ℝ) ≤
            (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun t ↦
              ∑ i ∈ Finset.Icc (j + 1) (j + 1 + t),
                Real.log (g ℓ (slotIdx T i) (ω i) / g r (slotIdx T i) (ω i)))}) 0).trans
          (hN₀ N ((le_max_left N₀ 1).trans hN_ge)).le
        simpa only [zero_add, hI_eq] using hk0
      exact contradiction_of_postChange_delay_le (fun i ↦ (hg₀ i).isDensity) hg hrℓ hpair
        ((le_max_right N₀ 1).trans hN_ge) hε_pos (by linarith) haβ.le
        (hW_bound ℓ) (hW_bound r) (hmis ℓ) (hmis r) hBad ha1 ha2

omit [NeZero T] in
/-- Explicit ceiling and floor window schedules
`L_\beta = \lceil (\log \beta / I^*)(1 + \varepsilon) \rceil_+` and
`L_\beta = \lfloor (\log \beta / I^*)(1 + \varepsilon) \rfloor_+` satisfy the asymptotic window
condition `\liminf_{\beta \to \infty} L_\beta / \log \beta > 1 / I^*` for every `\varepsilon > 0`.
-/
theorem liminf_window_div_log_gt {μ : Measure 𝒳} {g₀ : Fin T → 𝒳 → ℝ}
    {g : Fin M → Fin T → 𝒳 → ℝ} (hpos : 0 < minIsolationKLDiv μ g₀ g)
    (hfin : minIsolationKLDiv μ g₀ g ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ((1 / (minIsolationKLDiv μ g₀ g).toReal : ℝ) : EReal) <
      Filter.liminf (fun β : ℝ ↦
        ((((⌈(Real.log β / (minIsolationKLDiv μ g₀ g).toReal) * (1 + ε)⌉₊ : ℕ) : ℝ) /
          Real.log β) : EReal)) atTop ∧
    ((1 / (minIsolationKLDiv μ g₀ g).toReal : ℝ) : EReal) <
      Filter.liminf (fun β : ℝ ↦
        ((((⌊(Real.log β / (minIsolationKLDiv μ g₀ g).toReal) * (1 + ε)⌋₊ : ℕ) : ℝ) /
          Real.log β) : EReal)) atTop := by
  set Istar := (minIsolationKLDiv μ g₀ g).toReal
  have hI_pos : 0 < Istar := ENNReal.toReal_pos hpos.ne' hfin
  have haux {L : ℝ → ℕ} {c : ℝ} (hc : 1 / Istar < c)
      (hev : ∀ᶠ β : ℝ in atTop, c ≤ (L β : ℝ) / Real.log β) :
      ((1 / Istar : ℝ) : EReal) <
        Filter.liminf (fun β : ℝ ↦ (((L β : ℝ) / Real.log β) : EReal)) atTop :=
    (EReal.coe_lt_coe_iff.mpr hc).trans_le
      ((Filter.liminf_const (f := (atTop : Filter ℝ)) (c : EReal)).symm.trans_le
        (Filter.liminf_le_liminf (hev.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h)))
  refine ⟨haux (c := (1 + ε) / Istar) ((div_lt_div_iff_of_pos_right hI_pos).mpr (by linarith)) ?_,
    haux (c := (1 + ε / 2) / Istar) ((div_lt_div_iff_of_pos_right hI_pos).mpr (by linarith)) ?_⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with β hβ
    rw [le_div_iff₀ (Real.log_pos hβ),
      show (1 + ε) / Istar * Real.log β = (Real.log β / Istar) * (1 + ε) by ring]
    exact Nat.le_ceil _
  · filter_upwards [eventually_gt_atTop (max 2 (Real.exp (2 * Istar / ε)))] with β hβ
    have hβ_gt2 : 2 < β := lt_of_le_of_lt (le_max_left _ _) hβ
    have hgt : 2 * Istar / ε < Real.log β := by
      rw [← Real.exp_lt_exp, Real.exp_log (by linarith : 0 < β)]
      exact lt_of_le_of_lt (le_max_right _ _) hβ
    have h1 : 1 < (Real.log β / Istar) * (ε / 2) := by
      rw [show (Real.log β / Istar) * (ε / 2) = (ε * Real.log β) / (2 * Istar) by ring,
        one_lt_div (by positivity)]; linarith [(div_lt_iff₀ hε).mp hgt]
    rw [le_div_iff₀ (Real.log_pos (by linarith)),
      show (1 + ε / 2) / Istar * Real.log β = (Real.log β / Istar) * (1 + ε / 2) by ring]
    have hfl := Nat.lt_floor_add_one ((Real.log β / Istar) * (1 + ε)); linarith

private noncomputable def isolationBlockTailProb (μ : Measure 𝒳) (g₀ : Fin T → 𝒳 → ℝ)
    (g : Fin M → Fin T → 𝒳 → ℝ) (ℓ : Fin M) (N : ℕ) (c : ℝ) : ℝ≥0∞ :=
  ∑ m ∈ Finset.univ.erase ℓ.succ, ⨆ (ν : ℕ) (_ : 1 ≤ ν) (k : ℕ) (_ : ν ≤ k),
    changePointLaw μ g₀ (g ℓ) ν {ω | (∑ i ∈ Finset.Ico k (k + N),
      Real.log (g ℓ (slotIdx T i) (ω i) /
        allRegimeDensity g₀ g m (slotIdx T i) (ω i))) / (N : ℝ) ≤ c}

private lemma worstCaseLordenDelay_windowJointIsolation_le {μ : Measure 𝒳}
    {g₀ : Fin T → 𝒳 → ℝ} {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) {L N : ℕ} (hN : 1 ≤ N) (hNL : N - 1 ≤ L)
    {A c : ℝ} (hAc : A ≤ c * (N : ℝ)) (ℓ : Fin M) :
    worstCaseLordenDelay μ g₀ (g ℓ) (windowJointIsolationStoppingTime g₀ g L A) ≤
      (N : ℝ≥0∞) * (1 - isolationBlockTailProb μ g₀ g ℓ N c)⁻¹ := by
  let q := isolationBlockTailProb μ g₀ g ℓ N c; let τ := windowJointIsolationStoppingTime g₀ g L A
  have hτ : IsObsStoppingTime τ := (isObsDecisionPair_windowJointIsolation
    (fun i ↦ (hg₀ i).measurable) (fun r i ↦ (hg r i).measurable) L A).isObsStoppingTime
  rw [worstCaseLordenDelay_def]; refine iSup_le fun k₀ ↦ ?_
  let ν := k₀ + 1; have hν : 1 ≤ ν := Nat.le_add_left 1 k₀
  rw [essSupCondLordenDelay_le_iff (fun i ↦ (hg₀ i).isDensity) (fun i ↦ (hg ℓ i).isDensity)
    hτ.measurable]; intro A₀ hA₀
  let Pν := changePointLaw μ g₀ (g ℓ) ν; let k (r : ℕ) : ℕ := ν + r * N
  let H (r : ℕ) : Set (ℕ → 𝒳) := {ω | ((k r : ℕ) : ℕ∞) ≤ τ ω}
  have hk_pos (r : ℕ) : 1 ≤ k r := by dsimp [k]; omega
  have hH_meas (r : ℕ) := measurableSet_obs_ge hτ (hk_pos r)
  have hAH_meas (r : ℕ) : MeasurableSet[obsFiltration 𝒳 (k r - 1)] (A₀ ∩ H r) := by
    have hA₀' := ((obsFiltration 𝒳).mono (by dsimp [k]; omega : ν - 1 ≤ k r - 1)) _ hA₀
    let _ : MeasurableSpace (ℕ → 𝒳) := obsFiltration 𝒳 (k r - 1); exact hA₀'.inter (hH_meas r)
  have hm_meas (m : Fin (M + 1)) (i : Fin T) : Measurable (allRegimeDensity g₀ g m i) :=
    Fin.cases (hg₀ i).measurable (fun s ↦ (hg s i).measurable) m
  have hrec (r : ℕ) : Pν (A₀ ∩ H r) ≤ Pν A₀ * q ^ r := by
    induction r with
    | zero => rw [pow_zero, mul_one]; exact measure_mono inter_subset_left
    | succ r ih =>
      let Cm (m : Fin (M + 1)) : Set (ℕ → 𝒳) :=
        {y | (∑ j ∈ Finset.range N, Real.log (g ℓ (slotIdx T (k r + j)) (y j) /
          allRegimeDensity g₀ g m (slotIdx T (k r + j)) (y j))) / (N : ℝ) ≤ c}
      have hCm_meas (m : Fin (M + 1)) : MeasurableSet (Cm m) := measurableSet_le
        ((Finset.measurable_sum _ fun j _ ↦
          (((hg ℓ _).measurable.comp (measurable_pi_apply j)).div
            ((hm_meas m _).comp (measurable_pi_apply j))).log).div measurable_const)
        measurable_const
      let C : Set (ℕ → 𝒳) := ⋃ m ∈ Finset.univ.erase ℓ.succ, Cm m
      have hsub : A₀ ∩ H (r + 1) ⊆ (A₀ ∩ H r) ∩ (fun ω j ↦ ω (k r + j)) ⁻¹' C := by
        rintro ω ⟨hωA, (hωH1 : ((k (r + 1) : ℕ) : ℕ∞) ≤ τ ω)⟩
        refine ⟨⟨hωA, (Nat.cast_le.mpr (by dsimp [k]; nlinarith)).trans hωH1⟩, ?_⟩
        have hτ_le_ℓ : τ ω ≤ windowIsolationClassStoppingTime g₀ g L ℓ A ω := by
          dsimp [τ]; rw [windowJointIsolationStoppingTime_def]
          exact Finset.inf'_le _ (Finset.mem_univ ℓ)
        let nr := k r + N - 1; have hnr1 : 1 ≤ nr := by have := hk_pos r; dsimp [nr]; omega
        have hlt_A : windowIsolationClassStat g₀ g L ℓ nr ω < A := by
          by_contra hge; push Not at hge
          have hmem_nr : nr ∈ {n : ℕ | 1 ≤ n ∧ A ≤ windowIsolationClassStat g₀ g L ℓ n ω} :=
            ⟨hnr1, hge⟩
          have hbad := Nat.cast_le.mp ((hωH1.trans hτ_le_ℓ).trans
            (windowIsolationClassStoppingTime_def g₀ g L ℓ A ω ▸
              sInf_le (mem_image_of_mem (Nat.cast : ℕ → ℕ∞) hmem_nr)))
          have : k (r + 1) = k r + N := by dsimp [k]; ring
          dsimp [nr] at hbad; omega
        rw [windowIsolationClassStat_of_one_le g₀ g L ℓ hnr1 ω] at hlt_A
        have hkr_mem : k r ∈ Finset.Icc (max 1 (nr - L)) nr := by
          rw [Finset.mem_Icc]
          exact ⟨max_le (hk_pos r) (by dsimp [nr]; omega), by dsimp [nr]; omega⟩
        obtain ⟨m, hm_er, hm_eq⟩ := Finset.exists_mem_eq_inf'
          ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero ℓ).symm, Finset.mem_univ 0⟩⟩
          (fun m ↦ ∑ i ∈ Finset.Icc (k r) nr, Real.log (g ℓ (slotIdx T i) (ω i) /
            allRegimeDensity g₀ g m (slotIdx T i) (ω i)))
        have hsum_m : ∑ i ∈ Finset.Icc (k r) nr, Real.log (g ℓ (slotIdx T i) (ω i) /
            allRegimeDensity g₀ g m (slotIdx T i) (ω i)) ≤ c * (N : ℝ) :=
          hm_eq ▸ (((Finset.le_sup' (f := fun k' ↦ (Finset.univ.erase ℓ.succ).inf'
            ⟨0, Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero ℓ).symm, Finset.mem_univ 0⟩⟩ fun m ↦
              ∑ i ∈ Finset.Icc k' nr, Real.log (g ℓ (slotIdx T i) (ω i) /
                allRegimeDensity g₀ g m (slotIdx T i) (ω i))) hkr_mem).trans hlt_A.le).trans hAc)
        rw [show Finset.Icc (k r) nr = Finset.Ico (k r) (k r + N) by
          ext i; simp only [Finset.mem_Icc, Finset.mem_Ico, nr]; omega,
          Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left] at hsum_m
        exact mem_preimage.mpr (mem_biUnion hm_er
          ((div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < N))).mpr hsum_m))
      have hq_le : Pν ((fun ω j ↦ ω (k r + j)) ⁻¹' C) ≤ q := by
        rw [show (fun ω : ℕ → 𝒳 ↦ fun j ↦ ω (k r + j)) ⁻¹' C =
            ⋃ m ∈ Finset.univ.erase ℓ.succ, (fun ω j ↦ ω (k r + j)) ⁻¹' Cm m by ext ω; simp [C]]
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
        rw [show (fun ω : ℕ → 𝒳 ↦ fun j ↦ ω (k r + j)) ⁻¹' Cm m =
          {ω | (∑ i ∈ Finset.Ico (k r) (k r + N), Real.log (g ℓ (slotIdx T i) (ω i) /
            allRegimeDensity g₀ g m (slotIdx T i) (ω i))) / (N : ℝ) ≤ c} by
          ext ω; simp [Cm, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]]
        exact le_iSup_of_le ν (le_iSup_of_le hν (le_iSup_of_le (k r)
          (le_iSup_of_le (by dsimp [k]; omega) le_rfl)))
      refine (measure_mono hsub).trans ((changePointLaw_inter_preimage_eq_mul_obs
        (fun i ↦ (hg₀ i).isDensity) (fun i ↦ (hg ℓ i).isDensity) ν (k r) (hAH_meas r)
        (Finset.measurableSet_biUnion _ fun m _ ↦ hCm_meas m)).trans_le
        ((by gcongr : _ ≤ (Pν A₀ * q ^ r) * q).trans_eq (by rw [mul_assoc, pow_succ])))
  have hpt (ω : ℕ → 𝒳) : (τ ω + 1 - (ν : ℕ∞)).toENNReal ≤
      ∑' r : ℕ, (N : ℝ≥0∞) * (H r).indicator 1 ω := by
    cases hτw : τ ω with
    | top =>
      rw [show (fun r : ℕ ↦ (N : ℝ≥0∞) * (H r).indicator 1 ω) = fun _ ↦ (N : ℝ≥0∞) by
          ext; simp [H, hτw],
        ENNReal.tsum_const_eq_top_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
      exact le_top
    | coe m =>
      rw [show ((m : ℕ) : ℕ∞) + 1 - (ν : ℕ∞) = ((m + 1 - ν : ℕ) : ℕ∞) by norm_cast,
        ENat.toENNReal_coe]
      rcases lt_or_ge m ν with hlt | hge; · simp [show m + 1 - ν = 0 by omega]
      let R := (m - ν) / N + 1
      have hle_RN : m + 1 - ν ≤ R * N := by
        have hd := Nat.div_add_mod (m - ν) N; have := Nat.mod_lt (m - ν) (by omega : 0 < N)
        dsimp [R]; rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
      refine (Nat.cast_le.mpr hle_RN).trans ((by simp [nsmul_eq_mul] :
        ((R * N : ℕ) : ℝ≥0∞) = ∑ _r ∈ Finset.range R, (N : ℝ≥0∞)).trans_le ?_)
      refine (Finset.sum_congr rfl fun r hr ↦ ?_).trans_le (sum_le_tsum (Finset.range R))
      have : r * N ≤ m - ν := (Nat.mul_le_mul_right N
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).trans (Nat.div_mul_le_self (m - ν) N)
      have hmem : ω ∈ H r := by
        change ((ν + r * N : ℕ) : ℕ∞) ≤ τ ω; rw [hτw]; exact Nat.cast_le.mpr (by omega)
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
  calc ∫⁻ ω in A₀, (τ ω + 1 - (ν : ℕ∞)).toENNReal ∂Pν
      ≤ ∫⁻ ω in A₀, ∑' r : ℕ, (N : ℝ≥0∞) * (H r).indicator 1 ω ∂Pν := lintegral_mono hpt
    _ = ∑' r : ℕ, ∫⁻ ω in A₀, (N : ℝ≥0∞) * (H r).indicator 1 ω ∂Pν := lintegral_tsum fun r ↦
        (measurable_const.mul (measurable_const.indicator
          ((obsFiltration 𝒳).le (k r - 1) _ (hH_meas r)))).aemeasurable
    _ = ∑' r : ℕ, (N : ℝ≥0∞) * Pν (A₀ ∩ H r) := tsum_congr fun r ↦ by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N),
          lintegral_indicator_one ((obsFiltration 𝒳).le (k r - 1) _ (hH_meas r)),
          Measure.restrict_apply ((obsFiltration 𝒳).le (k r - 1) _ (hH_meas r)), inter_comm]
    _ ≤ ∑' r : ℕ, (N : ℝ≥0∞) * (Pν A₀ * q ^ r) := tsum_le_tsum fun r ↦ by gcongr; exact hrec r
    _ = ((N : ℝ≥0∞) * (1 - q)⁻¹) * Pν A₀ := by
        simp_rw [← mul_assoc]; rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_assoc,
          mul_comm (Pν A₀), ← mul_assoc]

/-- Finiteness of `maxWorstCaseLordenDelay` for the unwindowed joint isolation stopping time at
every threshold `A : ℝ` when `0 < I^* < \infty`. -/
theorem maxWorstCaseLordenDelay_jointIsolation_lt_top {μ : Measure 𝒳} [SigmaFinite μ]
    {g₀ : Fin T → 𝒳 → ℝ} {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) (hpos : 0 < minIsolationKLDiv μ g₀ g)
    (hfin : minIsolationKLDiv μ g₀ g ≠ ⊤) (A : ℝ) :
    maxWorstCaseLordenDelay μ g₀ g (jointIsolationStoppingTime g₀ g A) < ⊤ := by
  set Istar := (minIsolationKLDiv μ g₀ g).toReal
  have hI_pos : 0 < Istar := ENNReal.toReal_pos hpos.ne' hfin
  have hc_lt : ENNReal.ofReal (Istar / 2) < minIsolationKLDiv μ g₀ g := by
    rw [← ENNReal.ofReal_toReal hfin]; exact (ENNReal.ofReal_lt_ofReal_iff hI_pos).mpr (by linarith)
  have htot : Tendsto (fun N : ℕ ↦ ∑ ℓ : Fin M, isolationBlockTailProb μ g₀ g ℓ N (Istar / 2))
      atTop (nhds 0) :=
    tendsto_sum_finset_ennreal Finset.univ fun ℓ _ ↦
      tendsto_sum_finset_ennreal (Finset.univ.erase ℓ.succ) fun m hm ↦
        tendsto_iSup_prob_sum_llr_div_le_minIsolationKLDiv hg₀ hg ℓ (Finset.mem_erase.mp hm).1 hc_lt
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp htot).2 (1 / 2 : ℝ≥0∞) (by norm_num))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (A / (Istar / 2)); let N := max (max N₁ N₂) 1
  have hAc : A ≤ (Istar / 2) * (N : ℝ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < Istar / 2)).mp
      (hN₂.trans_le (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans (le_max_left _ 1)))); linarith
  have hmono := maxWorstCaseLordenDelay_mono (fun i ↦ (hg₀ i).isDensity)
    (fun r i ↦ (hg r i).isDensity)
    (isObsDecisionPair_jointIsolation (fun i ↦ (hg₀ i).measurable)
      (fun r i ↦ (hg r i).measurable) A).isObsStoppingTime.measurable
    (isObsDecisionPair_windowJointIsolation (fun i ↦ (hg₀ i).measurable)
      (fun r i ↦ (hg r i).measurable) N A).isObsStoppingTime.measurable
    (jointIsolationStoppingTime_le_windowJointIsolationStoppingTime g₀ g N A)
  refine hmono.trans_lt ?_; rw [maxWorstCaseLordenDelay_def, Finset.sup'_lt_iff]; intro ℓ _
  refine (worstCaseLordenDelay_windowJointIsolation_le hg₀ hg (le_max_right _ _) (Nat.sub_le N 1)
    hAc ℓ).trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) ?_)
  rw [ENNReal.inv_lt_top]
  have hq_le : isolationBlockTailProb μ g₀ g ℓ N (Istar / 2) ≤ 1 / 2 :=
    (Finset.single_le_sum (f := fun r : Fin M ↦ isolationBlockTailProb μ g₀ g r N (Istar / 2))
      (fun _ _ ↦ zero_le) (Finset.mem_univ ℓ)).trans
      (hN₁ N ((le_max_left _ _).trans (le_max_left _ _))).le
  exact (by norm_num : (0 : ℝ≥0∞) < 1 - (1 / 2 : ℝ≥0∞)).trans_le (tsub_le_tsub_left hq_le 1)

private lemma eventually_windowJointIsolation_upper_bound {μ : Measure 𝒳} [SigmaFinite μ]
    {g₀ : Fin T → 𝒳 → ℝ} {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) (hpos : 0 < minIsolationKLDiv μ g₀ g)
    (hfin : minIsolationKLDiv μ g₀ g ≠ ⊤) {L : ℝ → ℕ}
    (hL : ((1 / (minIsolationKLDiv μ g₀ g).toReal : ℝ) : EReal) <
      Filter.liminf (fun β : ℝ ↦ (((L β : ℝ) / Real.log β) : EReal)) atTop)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ β : ℝ in atTop,
      maxWorstCaseLordenDelay μ g₀ g
        (windowJointIsolationStoppingTime g₀ g (L β) (Real.log (4 * (M : ℝ) * β))) ≤
        ENNReal.ofReal ((1 + η) * (Real.log β / (minIsolationKLDiv μ g₀ g).toReal)) := by
  set Istar := (minIsolationKLDiv μ g₀ g).toReal
  have hI_pos : 0 < Istar := ENNReal.toReal_pos hpos.ne' hfin
  have hex_c₀ : ∃ c₀ : ℝ, 1 / Istar < c₀ ∧
      (c₀ : EReal) < Filter.liminf (fun β : ℝ ↦ (((L β : ℝ) / Real.log β) : EReal)) atTop := by
    generalize hz : Filter.liminf (fun β : ℝ ↦ (((L β : ℝ) / Real.log β) : EReal)) atTop = z
      at hL ⊢
    induction z using EReal.rec with
    | bot => exact absurd hL (not_lt_of_ge bot_le)
    | coe r =>
      have hr : 1 / Istar < r := EReal.coe_lt_coe_iff.mp hL
      exact ⟨(1 / Istar + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨1 / Istar + 1, by linarith, EReal.coe_lt_top _⟩
  obtain ⟨c₀, hc₀_gt, hc₀_lim⟩ := hex_c₀
  have hc₀_pos : 0 < c₀ := (div_pos zero_lt_one hI_pos).trans hc₀_gt
  have hc₀I : 1 < c₀ * Istar := (div_lt_iff₀ hI_pos).mp hc₀_gt
  have hev_L : ∀ᶠ β : ℝ in atTop, c₀ < (L β : ℝ) / Real.log β :=
    (Filter.eventually_lt_of_lt_liminf hc₀_lim).mono fun _ h ↦ EReal.coe_lt_coe_iff.mp h
  let ε := min (min (η / 6) (1 / 4)) ((1 - 1 / (c₀ * Istar)) / 2)
  have hε_pos : 0 < ε := by
    have : 0 < 1 - 1 / (c₀ * Istar) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hc₀I)
    positivity
  have hε_le : ε ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_η : 6 * ε ≤ η := by
    have : ε ≤ η / 6 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h1ε2_pos : 0 < 1 - ε / 2 := by linarith
  have hrate_lt_c₀ : 1 / ((1 - ε) * Istar) < c₀ := by
    have hε_c : ε ≤ (1 - 1 / (c₀ * Istar)) / 2 := min_le_right _ _
    have hgt : 1 / (c₀ * Istar) < 1 - ε := by
      have : 0 < 1 - 1 / (c₀ * Istar) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hc₀I)
      linarith
    rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ (by positivity : 0 < c₀ * Istar)).mp hgt
    linarith [show (1 - ε) * (c₀ * Istar) = c₀ * ((1 - ε) * Istar) by ring]
  have hc_lt : ENNReal.ofReal ((1 - ε) * Istar) < minIsolationKLDiv μ g₀ g := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hI_pos).mpr (by nlinarith)
  have htot : Tendsto
      (fun N : ℕ ↦ ∑ ℓ : Fin M, isolationBlockTailProb μ g₀ g ℓ N ((1 - ε) * Istar))
      atTop (nhds 0) :=
    tendsto_sum_finset_ennreal Finset.univ fun ℓ _ ↦
      tendsto_sum_finset_ennreal (Finset.univ.erase ℓ.succ) fun m hm ↦
        tendsto_iSup_prob_sum_llr_div_le_minIsolationKLDiv hg₀ hg ℓ (Finset.mem_erase.mp hm).1 hc_lt
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp htot).2
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (by positivity)))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  let log4M := |Real.log (4 * (M : ℝ))| + 1
  let b₀ := max (max (((1 - ε) * Istar) * ((max N₀ 1 : ℕ) : ℝ)) (log4M / (ε / 4)))
    (max (log4M / ((c₀ - 1 / ((1 - ε) * Istar)) * ((1 - ε) * Istar)))
      (((1 - ε) * Istar) * (4 / ε)))
  filter_upwards [eventually_gt_atTop (max 2 (Real.exp b₀)), hev_L] with β hβ hLβ
  have hβ_gt2 : 2 < β := lt_of_le_of_lt (le_max_left _ _) hβ; have hβ_pos : 0 < β := by linarith
  have hlog_pos : 0 < Real.log β := Real.log_pos (by linarith)
  have hb₀_lt : b₀ < Real.log β := by
    rw [← Real.exp_lt_exp, Real.exp_log hβ_pos]; exact lt_of_le_of_lt (le_max_right _ _) hβ
  set A := Real.log (4 * (M : ℝ) * β)
  have hA_eq : A = Real.log (4 * (M : ℝ)) + Real.log β := Real.log_mul (by positivity) hβ_pos.ne'
  have hlog4M_lt : |Real.log (4 * (M : ℝ))| < log4M := by dsimp [log4M]; linarith
  have hA_ge_log : Real.log β ≤ A := by
    have : 1 ≤ 4 * (M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (NeZero.pos M); linarith
    have := Real.log_nonneg this; linarith
  let x := A / ((1 - ε) * Istar); let N := ⌈x⌉₊
  have hx_pos : 0 < x := div_pos (hlog_pos.trans_le hA_ge_log) (by positivity)
  have hN_ge : max N₀ 1 ≤ N := Nat.cast_le.mp (((le_div_iff₀' (by positivity)).mpr
    (((le_max_left _ _).trans (le_max_left _ _)).trans (hb₀_lt.le.trans hA_ge_log))).trans
    (Nat.le_ceil x))
  have hx_le_L : x ≤ (L β : ℝ) := by
    have hdiff_pos : 0 < c₀ - 1 / ((1 - ε) * Istar) := sub_pos.mpr hrate_lt_c₀
    have h1 := (div_lt_iff₀ (mul_pos hdiff_pos (by positivity))).mp
      (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hb₀_lt)
    have h2 : A < c₀ * ((1 - ε) * Istar) * Real.log β := by
      have habs := le_abs_self (Real.log (4 * (M : ℝ)))
      have hprod : (c₀ - 1 / ((1 - ε) * Istar)) * ((1 - ε) * Istar) * Real.log β =
          c₀ * ((1 - ε) * Istar) * Real.log β - Real.log β := by
        have := (mul_pos h1ε_pos hI_pos).ne'; field_simp
      linarith
    have hx_lt_c₀ : x < c₀ * Real.log β := by
      dsimp [x]; rw [div_lt_iff₀ (by positivity)]
      linarith [show c₀ * Real.log β * ((1 - ε) * Istar) =
        c₀ * ((1 - ε) * Istar) * Real.log β by ring]
    exact hx_lt_c₀.le.trans ((lt_div_iff₀ hlog_pos).mp hLβ).le
  have hNL : N - 1 ≤ L β := (Nat.sub_le N 1).trans (Nat.ceil_le.mpr hx_le_L)
  have hAc : A ≤ ((1 - ε) * Istar) * (N : ℝ) := (div_le_iff₀' (by positivity)).mp (Nat.le_ceil x)
  have hA_le : A ≤ (1 + ε / 4) * Real.log β := by
    have := (div_lt_iff₀ (by positivity : 0 < ε / 4)).mp
      (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hb₀_lt)
    have := le_abs_self (Real.log (4 * (M : ℝ))); linarith
  have hx_ge_inv : 4 / ε ≤ x := (le_div_iff₀' (by positivity)).mpr
    (((le_max_right _ _).trans (le_max_right _ _)).trans (hb₀_lt.le.trans hA_ge_log))
  have hN_lt : (N : ℝ) < (1 + ε / 4) * x := by
    have := Nat.ceil_lt_add_one hx_pos.le; have := (div_le_iff₀' hε_pos).mp hx_ge_inv; linarith
  have hcoef : (1 + ε / 4) * (1 + ε / 4) / ((1 - ε) * (1 - ε / 2)) ≤ 1 + η := by
    rw [div_le_iff₀ (mul_pos h1ε_pos h1ε2_pos)]; nlinarith [sq_nonneg ε]
  rw [maxWorstCaseLordenDelay_def]; refine Finset.sup'_le Finset.univ_nonempty _ fun ℓ _ ↦ ?_
  have hW_le := worstCaseLordenDelay_windowJointIsolation_le hg₀ hg
    ((le_max_right N₀ 1).trans hN_ge) hNL hAc ℓ
  have hq_le : isolationBlockTailProb μ g₀ g ℓ N ((1 - ε) * Istar) ≤ ENNReal.ofReal (ε / 2) :=
    (Finset.single_le_sum
      (f := fun r : Fin M ↦ isolationBlockTailProb μ g₀ g r N ((1 - ε) * Istar))
      (fun _ _ ↦ zero_le) (Finset.mem_univ ℓ)).trans
      (hN₀ N ((le_max_left N₀ 1).trans hN_ge)).le
  have hinv_le : (1 - isolationBlockTailProb μ g₀ g ℓ N ((1 - ε) * Istar))⁻¹ ≤
      ENNReal.ofReal ((1 - ε / 2)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos h1ε2_pos]
    exact ENNReal.inv_le_inv.mpr ((by
      rw [ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one] :
      ENNReal.ofReal (1 - ε / 2) ≤ 1 - ENNReal.ofReal (ε / 2)).trans
      (tsub_le_tsub_left hq_le 1))
  have hreal_le : (N : ℝ) * (1 - ε / 2)⁻¹ ≤ (1 + η) * (Real.log β / Istar) := by
    have h1 : (N : ℝ) * (1 - ε / 2)⁻¹ ≤ ((1 + ε / 4) * x) * (1 - ε / 2)⁻¹ :=
      mul_le_mul_of_nonneg_right hN_lt.le (inv_nonneg.mpr h1ε2_pos.le)
    have hle := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA_le (by positivity : 0 ≤ 1 + ε / 4))
      (mul_pos h1ε_pos hI_pos).le) (inv_nonneg.mpr h1ε2_pos.le)
    have hmul_eq :
        (1 + ε / 4) * ((1 + ε / 4) * Real.log β) / ((1 - ε) * Istar) * (1 - ε / 2)⁻¹ =
          ((1 + ε / 4) * (1 + ε / 4) / ((1 - ε) * (1 - ε / 2))) * (Real.log β / Istar) := by
      have := h1ε_pos.ne'; have := hI_pos.ne'; have := h1ε2_pos.ne'; field_simp
    exact (h1.trans_eq (by dsimp [x]; ring)).trans ((hle.trans_eq hmul_eq).trans
      (mul_le_mul_of_nonneg_right hcoef (div_nonneg hlog_pos.le hI_pos.le)))
  refine hW_le.trans ((mul_le_mul_right hinv_le (N : ℝ≥0∞)).trans ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  exact ENNReal.ofReal_le_ofReal hreal_le

private lemma eventually_iInf_constraintClass_lower_bound {μ : Measure 𝒳} [SigmaFinite μ]
    {g₀ : Fin T → 𝒳 → ℝ} {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) (hpos : 0 < minIsolationKLDiv μ g₀ g)
    (hfin : minIsolationKLDiv μ g₀ g ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ β : ℝ in atTop,
      ENNReal.ofReal ((1 - η) * (Real.log β / (minIsolationKLDiv μ g₀ g).toReal)) ≤
        ⨅ p ∈ isolationConstraintClass μ g₀ g β (1 / (4 * β)),
          maxWorstCaseLordenDelay μ g₀ g p.1 := by
  classical
  set b := fun β : ℝ ↦ ENNReal.ofReal ((1 - η) * (Real.log β / (minIsolationKLDiv μ g₀ g).toReal))
  by_contra hnot
  have hfreq : ∃ᶠ β : ℝ in atTop,
      ∃ p ∈ isolationConstraintClass μ g₀ g β (1 / (4 * β)),
        maxWorstCaseLordenDelay μ g₀ g p.1 < b β := by
    rw [Filter.not_eventually] at hnot
    refine hnot.mono fun β hβ ↦ ?_; by_contra hall; push Not at hall; exact hβ (le_iInf₂ hall)
  let P (β : ℝ) : Prop := ∃ p ∈ isolationConstraintClass μ g₀ g β (1 / (4 * β)),
    maxWorstCaseLordenDelay μ g₀ g p.1 < b β
  let pair (β : ℝ) : ((ℕ → 𝒳) → ℕ∞) × ((ℕ → 𝒳) → Fin M) :=
    if h : P β then Classical.choose h
    else (jointIsolationStoppingTime g₀ g (Real.log (4 * (M : ℝ) * β)),
      jointIsolationDecision g₀ g (Real.log (4 * (M : ℝ) * β)))
  have hadm : IsAsymptoticIsolationAdmissible μ g₀ g (fun β ↦ (pair β).1)
      (fun β ↦ (pair β).2) := by
    rw [isAsymptoticIsolationAdmissible_def]
    refine ⟨fun _ ↦ 0, fun β ↦ 1 / (4 * β), tendsto_const_nhds, ?_,
      isEquivalent_log_inv_one_div_four_mul, ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ using by positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      simp only [add_zero, mul_one, Prod.mk.eta, pair]; split_ifs with h
      · exact (Classical.choose_spec h).1
      · exact jointIsolation_mem_isolationConstraintClass hg₀ hg hβ
  have hlb := maxWorstCaseLordenDelay_lower_bound hg₀ hg hpos hfin hadm hη
  have hfreq_lt : ∃ᶠ β : ℝ in atTop, maxWorstCaseLordenDelay μ g₀ g (pair β).1 < b β :=
    hfreq.mono fun β h ↦ by
      dsimp only [pair]; rw [dite_eq_left h]; exact (Classical.choose_spec h).2
  obtain ⟨β, hge, hlt⟩ := (hlb.and_frequently hfreq_lt).exists; exact hlt.not_ge hge

private lemma isEquivalent_of_ennreal_bounds {W : ℝ → ℝ≥0∞} {Istar : ℝ} (hI : 0 < Istar)
    (hlb : ∀ {η : ℝ}, 0 < η → ∀ᶠ β : ℝ in atTop,
      ENNReal.ofReal ((1 - η) * (Real.log β / Istar)) ≤ W β)
    (hub : ∀ {η : ℝ}, 0 < η → ∀ᶠ β : ℝ in atTop,
      W β ≤ ENNReal.ofReal ((1 + η) * (Real.log β / Istar))) :
    Asymptotics.IsEquivalent atTop (fun β : ℝ ↦ (W β).toReal)
      (fun β : ℝ ↦ Real.log β / Istar) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_; rw [tendsto_order]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · let η := min ((1 - c) / 2) (1 / 2); have hη_pos : 0 < η := by positivity
    have hη1 : η ≤ (1 - c) / 2 := min_le_left _ _; have hη2 : η ≤ 1 / 2 := min_le_right _ _
    filter_upwards [hlb hη_pos, hub (zero_lt_one (α := ℝ)), eventually_gt_atTop (1 : ℝ)]
      with β hlo hhi hβ1
    have htar : 0 < Real.log β / Istar := div_pos (Real.log_pos hβ1) hI
    have hto := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi) hlo
    rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith) htar.le)] at hto; rw [Pi.div_apply]
    exact (by linarith : c < 1 - η).trans_le ((le_div_iff₀ htar).mpr hto)
  · let η := (c - 1) / 2; have hη_pos : 0 < η := by dsimp only [η]; linarith
    filter_upwards [hub hη_pos, eventually_gt_atTop (1 : ℝ)] with β hhi hβ1
    have htar : 0 < Real.log β / Istar := div_pos (Real.log_pos hβ1) hI
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
    rw [ENNReal.toReal_ofReal (mul_nonneg (by dsimp only [η]; linarith) htar.le)] at hto
    rw [Pi.div_apply]; exact ((div_le_iff₀ htar).mpr hto).trans_lt (by dsimp only [η]; linarith)

private lemma limsup_div_le_one_of_bounds {W₁ W₂ : ℝ → ℝ≥0∞} {Istar : ℝ} (hI : 0 < Istar)
    (hub : ∀ {η : ℝ}, 0 < η → ∀ᶠ β : ℝ in atTop,
      W₁ β ≤ ENNReal.ofReal ((1 + η) * (Real.log β / Istar)))
    (hlb : ∀ {η : ℝ}, 0 < η → ∀ᶠ β : ℝ in atTop,
      ENNReal.ofReal ((1 - η) * (Real.log β / Istar)) ≤ W₂ β) :
    Filter.limsup (fun β : ℝ ↦ W₁ β / W₂ β) atTop ≤ 1 := by
  set L := Filter.limsup (fun β : ℝ ↦ W₁ β / W₂ β) atTop
  have hle_all : ∀ δ : ℝ, 0 < δ → L ≤ ENNReal.ofReal (1 + δ) := by
    intro δ hδ
    let η := min (δ / 4) (1 / 4); have hη_pos : 0 < η := by positivity
    have hη1 : η ≤ δ / 4 := min_le_left _ _; have hη2 : η ≤ 1 / 4 := min_le_right _ _
    refine Filter.limsup_le_of_le (h := ?_)
    filter_upwards [hub hη_pos, hlb hη_pos, eventually_gt_atTop (1 : ℝ)] with β h1 h2 hβ1
    have htar : 0 < Real.log β / Istar := div_pos (Real.log_pos hβ1) hI
    have hlo_pos : 0 < (1 - η) * (Real.log β / Istar) := mul_pos (by linarith) htar
    have hW₂_ne0 : W₂ β ≠ 0 := ((ENNReal.ofReal_pos.mpr hlo_pos).trans_le h2).ne'
    rw [ENNReal.div_le_iff_le_mul (Or.inl hW₂_ne0)
      (Or.inr (ENNReal.ofReal_pos.mpr (by linarith)).ne')]
    have hreal : (1 + η) * (Real.log β / Istar) ≤ (1 + δ) * ((1 - η) * (Real.log β / Istar)) := by
      have hcoef : 1 + η ≤ (1 + δ) * (1 - η) := by nlinarith [sq_nonneg η]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef htar.le
    refine h1.trans ((ENNReal.ofReal_le_ofReal hreal).trans ?_)
    rw [ENNReal.ofReal_mul (by positivity)]; gcongr
  by_contra hgt; push Not at hgt
  have hlt_top : L < ⊤ := (hle_all 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top
  have h1_lt : 1 < L.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hlt_top.ne).mpr hgt; simpa using this
  have hbad :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_all ((L.toReal - 1) / 2) (by linarith))
  rw [ENNReal.toReal_ofReal (by linarith)] at hbad; linarith

private lemma asymptoticMinimaxOptimal_of_bounds {μ : Measure 𝒳} [SigmaFinite μ]
    {g₀ : Fin T → 𝒳 → ℝ} {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) (hpos : 0 < minIsolationKLDiv μ g₀ g)
    (hfin : minIsolationKLDiv μ g₀ g ≠ ⊤)
    {τ : ℝ → (ℕ → 𝒳) → ℕ∞} {δ : ℝ → (ℕ → 𝒳) → Fin M}
    (hadm : IsAsymptoticIsolationAdmissible μ g₀ g τ δ)
    (hmem : ∀ β : ℝ, 0 < β → (τ β, δ β) ∈ isolationConstraintClass μ g₀ g β (1 / (4 * β)))
    (hub : ∀ {η : ℝ}, 0 < η → ∀ᶠ β : ℝ in atTop,
      maxWorstCaseLordenDelay μ g₀ g (τ β) ≤
        ENNReal.ofReal ((1 + η) * (Real.log β / (minIsolationKLDiv μ g₀ g).toReal))) :
    ((fun β : ℝ ↦ (maxWorstCaseLordenDelay μ g₀ g (τ β)).toReal)
      ~[atTop] fun β : ℝ ↦ Real.log β / (minIsolationKLDiv μ g₀ g).toReal) ∧
    ((fun β : ℝ ↦ (⨅ p ∈ isolationConstraintClass μ g₀ g β (1 / (4 * β)),
        maxWorstCaseLordenDelay μ g₀ g p.1).toReal)
      ~[atTop] fun β : ℝ ↦ Real.log β / (minIsolationKLDiv μ g₀ g).toReal) ∧
    (∀ (τ' : ℝ → (ℕ → 𝒳) → ℕ∞) (δ' : ℝ → (ℕ → 𝒳) → Fin M),
      IsAsymptoticIsolationAdmissible μ g₀ g τ' δ' →
      Filter.limsup (fun β : ℝ ↦
        maxWorstCaseLordenDelay μ g₀ g (τ β) / maxWorstCaseLordenDelay μ g₀ g (τ' β))
        atTop ≤ 1) := by
  have hI : 0 < (minIsolationKLDiv μ g₀ g).toReal := ENNReal.toReal_pos hpos.ne' hfin
  refine ⟨isEquivalent_of_ennreal_bounds hI
      (fun hη ↦ maxWorstCaseLordenDelay_lower_bound hg₀ hg hpos hfin hadm hη) hub,
    isEquivalent_of_ennreal_bounds hI
      (fun hη ↦ eventually_iInf_constraintClass_lower_bound hg₀ hg hpos hfin hη)
      (fun hη ↦ by
        filter_upwards [hub hη, eventually_gt_atTop (0 : ℝ)] with β hβ hβ0
        exact (iInf₂_le _ (hmem β hβ0)).trans hβ),
    fun τ' δ' hτδ ↦ limsup_div_le_one_of_bounds hI hub
      (fun hη ↦ maxWorstCaseLordenDelay_lower_bound hg₀ hg hpos hfin hτδ hη)⟩

/-- First-order asymptotic minimax optimality of window-limited joint detection-classification
`(\tilde{\tau}_{dc}, \tilde{\delta}_{dc})` at threshold `A = \log(4 M \beta)` whenever
`0 < I^* < \infty` and `\liminf_{\beta \to \infty} L_\beta / \log \beta > 1 / I^*`. -/
theorem windowJointIsolation_asymptotic_optimality {μ : Measure 𝒳} [SigmaFinite μ]
    {g₀ : Fin T → 𝒳 → ℝ} {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) (hpos : 0 < minIsolationKLDiv μ g₀ g)
    (hfin : minIsolationKLDiv μ g₀ g ≠ ⊤) {L : ℝ → ℕ}
    (hL : ((1 / (minIsolationKLDiv μ g₀ g).toReal : ℝ) : EReal) <
      Filter.liminf (fun β : ℝ ↦ (((L β : ℝ) / Real.log β) : EReal)) atTop) :
    IsAsymptoticIsolationAdmissible μ g₀ g
      (fun β ↦ windowJointIsolationStoppingTime g₀ g (L β) (Real.log (4 * (M : ℝ) * β)))
      (fun β ↦ windowJointIsolationDecision g₀ g (L β) (Real.log (4 * (M : ℝ) * β))) ∧
    (∀ᶠ β : ℝ in atTop, maxWorstCaseLordenDelay μ g₀ g
      (windowJointIsolationStoppingTime g₀ g (L β) (Real.log (4 * (M : ℝ) * β))) < ⊤) ∧
    ((fun β : ℝ ↦ (maxWorstCaseLordenDelay μ g₀ g
        (windowJointIsolationStoppingTime g₀ g (L β) (Real.log (4 * (M : ℝ) * β)))).toReal)
      ~[atTop] fun β : ℝ ↦ Real.log β / (minIsolationKLDiv μ g₀ g).toReal) ∧
    ((fun β : ℝ ↦ (⨅ p ∈ isolationConstraintClass μ g₀ g β (1 / (4 * β)),
        maxWorstCaseLordenDelay μ g₀ g p.1).toReal)
      ~[atTop] fun β : ℝ ↦ Real.log β / (minIsolationKLDiv μ g₀ g).toReal) ∧
    (∀ (τ : ℝ → (ℕ → 𝒳) → ℕ∞) (δ : ℝ → (ℕ → 𝒳) → Fin M),
      IsAsymptoticIsolationAdmissible μ g₀ g τ δ →
      Filter.limsup (fun β : ℝ ↦
        maxWorstCaseLordenDelay μ g₀ g
          (windowJointIsolationStoppingTime g₀ g (L β) (Real.log (4 * (M : ℝ) * β))) /
          maxWorstCaseLordenDelay μ g₀ g (τ β)) atTop ≤ 1) := by
  have hadm := windowJointIsolation_admissible hg₀ hg L
  have hub {η : ℝ} (hη : 0 < η) :=
    eventually_windowJointIsolation_upper_bound hg₀ hg hpos hfin hL hη
  exact ⟨hadm, (hub zero_lt_one).mono fun _ h ↦ h.trans_lt ENNReal.ofReal_lt_top,
    asymptoticMinimaxOptimal_of_bounds hg₀ hg hpos hfin hadm
      (fun β hβ ↦ windowJointIsolation_mem_isolationConstraintClass hg₀ hg (L β) hβ) hub⟩

/-- First-order asymptotic minimax optimality of unwindowed joint detection-classification
`(\tau_{dc}, \delta_{dc})` at threshold `A = \log(4 M \beta)` when `0 < I^* < \infty`. -/
theorem jointIsolation_asymptotic_optimality {μ : Measure 𝒳} [SigmaFinite μ]
    {g₀ : Fin T → 𝒳 → ℝ} {g : Fin M → Fin T → 𝒳 → ℝ} (hg₀ : ∀ i, IsPosDensity μ (g₀ i))
    (hg : ∀ ℓ i, IsPosDensity μ (g ℓ i)) (hpos : 0 < minIsolationKLDiv μ g₀ g)
    (hfin : minIsolationKLDiv μ g₀ g ≠ ⊤) :
    IsAsymptoticIsolationAdmissible μ g₀ g
      (fun β ↦ jointIsolationStoppingTime g₀ g (Real.log (4 * (M : ℝ) * β)))
      (fun β ↦ jointIsolationDecision g₀ g (Real.log (4 * (M : ℝ) * β))) ∧
    (∀ β : ℝ, maxWorstCaseLordenDelay μ g₀ g
      (jointIsolationStoppingTime g₀ g (Real.log (4 * (M : ℝ) * β))) < ⊤) ∧
    ((fun β : ℝ ↦ (maxWorstCaseLordenDelay μ g₀ g
        (jointIsolationStoppingTime g₀ g (Real.log (4 * (M : ℝ) * β)))).toReal)
      ~[atTop] fun β : ℝ ↦ Real.log β / (minIsolationKLDiv μ g₀ g).toReal) ∧
    ((fun β : ℝ ↦ (⨅ p ∈ isolationConstraintClass μ g₀ g β (1 / (4 * β)),
        maxWorstCaseLordenDelay μ g₀ g p.1).toReal)
      ~[atTop] fun β : ℝ ↦ Real.log β / (minIsolationKLDiv μ g₀ g).toReal) ∧
    (∀ (τ : ℝ → (ℕ → 𝒳) → ℕ∞) (δ : ℝ → (ℕ → 𝒳) → Fin M),
      IsAsymptoticIsolationAdmissible μ g₀ g τ δ →
      Filter.limsup (fun β : ℝ ↦
        maxWorstCaseLordenDelay μ g₀ g
          (jointIsolationStoppingTime g₀ g (Real.log (4 * (M : ℝ) * β))) /
          maxWorstCaseLordenDelay μ g₀ g (τ β)) atTop ≤ 1) := by
  let L₀ (β : ℝ) : ℕ := ⌈(Real.log β / (minIsolationKLDiv μ g₀ g).toReal) * (1 + 1)⌉₊
  have hL₀ := (liminf_window_div_log_gt (g₀ := g₀) hpos hfin zero_lt_one).1
  have hadm := jointIsolation_admissible hg₀ hg
  have hub {η : ℝ} (hη : 0 < η) : ∀ᶠ β : ℝ in atTop,
      maxWorstCaseLordenDelay μ g₀ g
        (jointIsolationStoppingTime g₀ g (Real.log (4 * (M : ℝ) * β))) ≤
        ENNReal.ofReal ((1 + η) * (Real.log β / (minIsolationKLDiv μ g₀ g).toReal)) :=
    (eventually_windowJointIsolation_upper_bound hg₀ hg hpos hfin hL₀ hη).mono fun β hβ ↦
      (maxWorstCaseLordenDelay_mono (fun i ↦ (hg₀ i).isDensity) (fun r i ↦ (hg r i).isDensity)
        (isObsDecisionPair_jointIsolation (fun i ↦ (hg₀ i).measurable)
          (fun r i ↦ (hg r i).measurable) _).isObsStoppingTime.measurable
        (isObsDecisionPair_windowJointIsolation (fun i ↦ (hg₀ i).measurable)
          (fun r i ↦ (hg r i).measurable) (L₀ β) _).isObsStoppingTime.measurable
        (jointIsolationStoppingTime_le_windowJointIsolationStoppingTime g₀ g (L₀ β) _)).trans hβ
  exact ⟨hadm, fun β ↦ maxWorstCaseLordenDelay_jointIsolation_lt_top hg₀ hg hpos hfin _,
    asymptoticMinimaxOptimal_of_bounds hg₀ hg hpos hfin hadm
      (fun β hβ ↦ jointIsolation_mem_isolationConstraintClass hg₀ hg hβ) hub⟩

end IsolationMinimaxOptimality

end Papers.arxiv_2303_02826
