module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher DuPre, "Yet Another
   Quantitative Harris Theorem", arXiv:2303.04239v1, https://arxiv.org/abs/2303.04239v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04239.ReturnStopping

/-!
# Return-Time Moment Transfer (Corollary A.2 of `arXiv:2303.04239`)

Formalization of Corollary A.2 (`MainCor`, L112–130) of Christopher DuPre,
*Yet Another Quantitative Harris Theorem* (`arXiv:2303.04239`):

* `mainCor_on_set`, `lintegral_weightedReturnSum_le_on_set`: sharp repair of Corollary A.2 for
  `x ∈ C` under the exact stated hypotheses, with explicit constants `mainCorRate` and
  `mainCorSetConst`.
* `mainCor_global`, `lintegral_weightedReturnSum_le_global`: global `∀ x : S` transfer under an
  additional global `τ_C` return-time bound, with explicit constant `mainCorConst`.
* `mainCor_of_drift`: direct combination of Theorem A.1 (`cReturnTimes`) and `mainCor_global`
  under `IsFosterDrift` + `IsQuantPetite` + `∀ x ∈ C, V x ≤ M_C`, with explicit `mainCorDriftRate`
  and `mainCorDriftConst`.
-/

noncomputable section

namespace Papers.arxiv_2303_04239

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

public section

section CorollaryA2Theorems

variable {S : Type*} [MeasurableSpace S]

private lemma sqrt_pow_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, Real.sqrt (x ^ n) = Real.sqrt x ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), sqrt_pow_nonneg hx n, pow_succ]

/-- Extended-real sharp on-set Corollary A.2: for every `x ∈ C` and
`r₂ ∈ (1, mainCorRate r₁ M₀ c N₀)`, `∫⁻ ω, weightedSumUpTo V r₂ (firstReturnTime B ω) ω ∂ℙ_x`
is bounded above by `ENNReal.ofReal (mainCorSetConst M₀ c N₀ r₂)`. -/
theorem lintegral_weightedReturnSum_le_on_set (κ : Kernel S S) [IsMarkovKernel κ]
    {V : S → ℝ} (hVm : Measurable V) (hV1 : ∀ x, 1 ≤ V x)
    {C B : Set S} (hC : MeasurableSet C) (hB : MeasurableSet B)
    {r₁ M₀ c : ℝ} {N₀ : ℕ} (hr₁ : 1 < r₁) (_hM₀ : 0 ≤ M₀) (hN₀ : 1 ≤ N₀) (hc : 0 < c)
    (hret_C : ∀ x ∈ C, ∫⁻ ω, weightedSumUpTo V r₁ (firstReturnTime C ω) ω
      ∂markovChainLaw (Measure.dirac x) κ ≤ ENNReal.ofReal M₀)
    (hpet : IsQuantPetite κ C B N₀ c)
    {r₂ : ℝ} (hr₂1 : 1 < r₂) (hr₂_lt : r₂ < mainCorRate r₁ M₀ c N₀)
    {x : S} (hx : x ∈ C) :
    ∫⁻ ω, weightedSumUpTo V r₂ (firstReturnTime B ω) ω
        ∂markovChainLaw (Measure.dirac x) κ ≤
      ENNReal.ofReal (mainCorSetConst M₀ c N₀ r₂) := by
  set P := markovChainLaw (Measure.dirac x) κ
  have hr₂0 : 0 ≤ r₂ := zero_le_one.trans hr₂1.le
  have hM_ge1 : 1 ≤ max M₀ 1 := le_max_right M₀ 1
  have hM_pos : 0 < max M₀ 1 := zero_lt_one.trans_le hM_ge1
  have hr₂_sq_lt_r₁ : r₂ ^ 2 < r₁ := by
    have hlt : r₂ < Real.sqrt r₁ := by
      rw [mainCorRate_def] at hr₂_lt
      exact lt_of_lt_of_le hr₂_lt (min_le_left _ _)
    have hsq := mul_self_lt_mul_self hr₂0 hlt
    rwa [Real.mul_self_sqrt (zero_le_one.trans hr₁.le), ← sq] at hsq
  have hfin_C : ∀ y ∈ C, ∀ᵐ ω ∂markovChainLaw (Measure.dirac y) κ, firstReturnTime C ω ≠ ⊤ :=
    fun y hy ↦ ae_firstReturnTime_ne_top_of_sum_le hVm hV1 hC hr₁ (hret_C y hy)
  have hfin_all : ∀ k : ℕ, ∀ᵐ ω ∂P, nthReturn C k ω ≠ ⊤ := fun k ↦
    (ae_nthReturn_ne_top_and_mem_of_mem hC hfin_C k hx).mono fun _ h ↦ h.1
  have hae_fin_all : ∀ᵐ ω ∂P, ∀ k : ℕ, nthReturn C k ω ≠ ⊤ := ae_all_iff.mpr hfin_all
  let Ak : ℕ → Set (ℕ → S) := fun k ↦ {w : ℕ → S | nthReturn C k w < firstReturnTime B w}
  have hAk_stop (k : ℕ) : MeasurableSet[(isStoppingTime_nthReturn hC k).measurableSpace] (Ak k) :=
    measurableSet_stopping_lt (isStoppingTime_nthReturn hC k) (isStoppingTime_firstReturnTime hB)
  have hAk_meas (k : ℕ) : MeasurableSet (Ak k) :=
    (isStoppingTime_nthReturn hC k).measurableSpace_le _ (hAk_stop k)
  let gC : (ℕ → S) → ℝ≥0∞ := fun w ↦ weightedSumUpTo V r₂ (firstReturnTime C w) w
  have hgC_meas : Measurable gC :=
    measurable_weightedSumUpTo hVm r₂ (measurable_firstReturnTime hC)
  let Δ : ℕ → (ℕ → S) → ℝ≥0∞ := fun k w ↦
    (ENNReal.ofReal r₂) ^ (nthReturn C k w).untopD 0 *
      gC (stoppedValue (fun n ↦ (shift S)^[n]) (nthReturn C k) w)
  have hΔ_meas (k : ℕ) : Measurable (Ak k |>.indicator (Δ k)) := by
    have hm_untop : Measurable fun w : ℕ → S ↦ (nthReturn C k w).untopD 0 :=
      (measurable_of_countable fun t : WithTop ℕ ↦ t.untopD 0).comp
        (isStoppingTime_nthReturn hC k).measurable'
    have hm_pow : Measurable fun w : ℕ → S ↦ (ENNReal.ofReal r₂) ^ (nthReturn C k w).untopD 0 :=
      (measurable_of_countable fun m : ℕ ↦ (ENNReal.ofReal r₂) ^ m).comp hm_untop
    have hm_θ : Measurable (stoppedValue (fun n ↦ (shift S)^[n]) (nthReturn C k)) :=
      measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
        (isStoppingTime_nthReturn hC k).measurable'
    exact (hm_pow.mul (hgC_meas.comp hm_θ)).indicator (hAk_meas k)
  have hle_sum : ∫⁻ ω, weightedSumUpTo V r₂ (firstReturnTime B ω) ω ∂P ≤
      ∑' k : ℕ, ∫⁻ ω in Ak k, Δ k ω ∂P := by
    calc ∫⁻ ω, weightedSumUpTo V r₂ (firstReturnTime B ω) ω ∂P
        ≤ ∫⁻ ω, ∑' k : ℕ, (Ak k).indicator (Δ k) ω ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae_fin_all] with ω hω
          exact weightedSumUpTo_firstReturnTime_le_tsum_nthReturn C B hr₂0 hω
      _ = ∑' k : ℕ, ∫⁻ ω, (Ak k).indicator (Δ k) ω ∂P :=
          lintegral_tsum fun k ↦ (hΔ_meas k).aemeasurable
      _ = ∑' k : ℕ, ∫⁻ ω in Ak k, Δ k ω ∂P :=
          tsum_congr fun k ↦ lintegral_indicator (hAk_meas k) _
  have hr₂_le_r₁ : r₂ ≤ r₁ := by nlinarith
  have hC_bound_r2 : ∀ y ∈ C, ∫⁻ w, gC w ∂markovChainLaw (Measure.dirac y) κ ≤
      ENNReal.ofReal (max M₀ 1) := fun y hy ↦ by
    calc ∫⁻ w, gC w ∂markovChainLaw (Measure.dirac y) κ
        ≤ ∫⁻ w, weightedSumUpTo V r₁ (firstReturnTime C w) w
            ∂markovChainLaw (Measure.dirac y) κ :=
          lintegral_mono fun w ↦ weightedSumUpTo_mono_rate (fun z ↦ zero_le_one.trans (hV1 z))
            hr₂0 hr₂_le_r₁ _ w
      _ ≤ ENNReal.ofReal M₀ := hret_C y hy
      _ ≤ ENNReal.ofReal (max M₀ 1) := ENNReal.ofReal_le_ofReal (le_max_left M₀ 1)
  set M : ℝ := max M₀ 1
  set q : ℝ := mainCorEscapeCap c
  set θ : ℝ := mainCorContraction M₀ c N₀ r₂
  have hq0 : 0 < q := mainCorEscapeCap_pos c
  have hq1 : q < 1 := mainCorEscapeCap_lt_one hc
  have hθ0 : 0 ≤ θ := mainCorContraction_nonneg M₀ c N₀ r₂
  have hθ1 : θ < 1 := mainCorContraction_lt_one hc hN₀ hr₂1 hr₂_lt
  have hY_C (k : ℕ) : ∀ᵐ ω ∂P,
      ω ∈ Ak k → stoppedValue (fun n w ↦ w n) (nthReturn C k) ω ∈ C := by
    filter_upwards [ae_nthReturn_ne_top_and_mem_of_mem hC hfin_C k hx] with ω hω _
    exact hω.2
  have hΔ_bound (k : ℕ) :
      ∫⁻ ω in Ak k, Δ k ω ∂P ≤
        ENNReal.ofReal M * ∫⁻ ω in Ak k, (ENNReal.ofReal r₂) ^ (nthReturn C k ω).untopD 0 ∂P :=
    setLIntegral_nthReturn_mul_le κ hC k x (hAk_stop k) (fun _ h ↦ ne_top_of_lt h)
      (hY_C k) r₂ hgC_meas hC_bound_r2
  let F : ℕ → Set (ℕ → S) := fun k ↦ {ω : ℕ → S | nthReturn C k ω ≠ ⊤}
  have hF_stop (k : ℕ) : MeasurableSet[(isStoppingTime_nthReturn hC k).measurableSpace] (F k) := by
    have heq : F k = ⋃ m : ℕ, {ω : ℕ → S | nthReturn C k ω = WithTop.some m} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, F]
      rw [WithTop.ne_top_iff_exists]
      exact exists_congr fun m ↦ eq_comm
    rw [heq]
    exact MeasurableSet.iUnion fun m ↦ measurableSet_stopping_eq (isStoppingTime_nthReturn hC k) m
  have hF_meas (k : ℕ) : MeasurableSet (F k) :=
    (isStoppingTime_nthReturn hC k).measurableSpace_le _ (hF_stop k)
  let g₂ : (ℕ → S) → ℝ≥0∞ := fun w ↦ (ENNReal.ofReal (r₂ ^ 2)) ^ (firstReturnTime C w).untopD 0
  have hg₂_meas : Measurable g₂ :=
    (measurable_of_countable fun t : WithTop ℕ ↦
      (ENNReal.ofReal (r₂ ^ 2)) ^ t.untopD 0).comp (measurable_firstReturnTime hC)
  have hg₂_bound : ∀ y ∈ C, ∫⁻ w, g₂ w ∂markovChainLaw (Measure.dirac y) κ ≤
      ENNReal.ofReal (1 + (r₂ ^ 2 - 1) * M) := fun y hy ↦ by
    set Py := markovChainLaw (Measure.dirac y) κ
    have hr₂_sq_ge1 : 1 ≤ r₂ ^ 2 := one_le_pow₀ hr₂1.le
    have hw_sq_le : ∫⁻ w, weightedSumUpTo V (r₂ ^ 2) (firstReturnTime C w) w ∂Py ≤
        ENNReal.ofReal M := by
      calc ∫⁻ w, weightedSumUpTo V (r₂ ^ 2) (firstReturnTime C w) w ∂Py
          ≤ ∫⁻ w, weightedSumUpTo V r₁ (firstReturnTime C w) w ∂Py :=
            lintegral_mono fun w ↦ weightedSumUpTo_mono_rate (fun z ↦ zero_le_one.trans (hV1 z))
              (sq_nonneg r₂) hr₂_sq_lt_r₁.le _ w
        _ ≤ ENNReal.ofReal M₀ := hret_C y hy
        _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (le_max_left M₀ 1)
    have hpt : g₂ ≤ᵐ[Py] fun w ↦ 1 + ENNReal.ofReal (r₂ ^ 2 - 1) *
        weightedSumUpTo V (r₂ ^ 2) (firstReturnTime C w) w := by
      filter_upwards [hfin_C y hy] with w hw
      exact ennreal_pow_le_one_add_mul_weightedSumUpTo hV1 hr₂_sq_ge1 hw w
    have hm_w := measurable_weightedSumUpTo hVm (r₂ ^ 2) (measurable_firstReturnTime hC)
    calc ∫⁻ w, g₂ w ∂Py
        ≤ ∫⁻ w, 1 + ENNReal.ofReal (r₂ ^ 2 - 1) *
            weightedSumUpTo V (r₂ ^ 2) (firstReturnTime C w) w ∂Py := lintegral_mono_ae hpt
      _ = 1 + ENNReal.ofReal (r₂ ^ 2 - 1) *
            ∫⁻ w, weightedSumUpTo V (r₂ ^ 2) (firstReturnTime C w) w ∂Py := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ hm_w]
      _ ≤ 1 + ENNReal.ofReal (r₂ ^ 2 - 1) * ENNReal.ofReal M :=
          add_le_add_right (mul_le_mul_right hw_sq_le _) _
      _ = ENNReal.ofReal (1 + (r₂ ^ 2 - 1) * M) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (sub_nonneg.mpr hr₂_sq_ge1),
            ← ENNReal.ofReal_add zero_le_one (mul_nonneg (sub_nonneg.mpr hr₂_sq_ge1) hM_pos.le)]
  have hJ_bound : ∀ k : ℕ,
      ∫⁻ ω in F k, (ENNReal.ofReal (r₂ ^ 2)) ^ (nthReturn C k ω).untopD 0 ∂P ≤
        (ENNReal.ofReal (1 + (r₂ ^ 2 - 1) * M)) ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [nthReturn_zero, WithTop.untopD_zero, pow_zero, setLIntegral_const, one_mul]
      exact prob_le_one
    | succ k ih =>
      have hFk_sub : F (k + 1) ⊆ F k := fun ω hfin hk_top ↦ by
        apply hfin
        rw [nthReturn_succ, hk_top, WithTop.recTopCoe_top]
      have hY_F : ∀ᵐ ω ∂P, ω ∈ F k → stoppedValue (fun n w ↦ w n) (nthReturn C k) ω ∈ C := by
        filter_upwards [ae_nthReturn_ne_top_and_mem_of_mem hC hfin_C k hx] with ω hω _
        exact hω.2
      have hstep := setLIntegral_nthReturn_mul_le κ hC k x (hF_stop k) (fun _ h ↦ h)
        hY_F (r₂ ^ 2) hg₂_meas hg₂_bound
      have hsplit : ∀ ω ∈ F (k + 1),
          (ENNReal.ofReal (r₂ ^ 2)) ^ (nthReturn C (k + 1) ω).untopD 0 =
            (ENNReal.ofReal (r₂ ^ 2)) ^ (nthReturn C k ω).untopD 0 *
              g₂ (stoppedValue (fun n ↦ (shift S)^[n]) (nthReturn C k) ω) := by
        intro ω hfin
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (hFk_sub hfin)
        have hret_ne : firstReturnTime C ((shift S)^[m] ω) ≠ ⊤ := fun htop ↦ hfin (by
          rw [nthReturn_succ, ← hm, WithTop.recTopCoe_coe, htop, add_top])
        obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hret_ne
        have hsucc : nthReturn C (k + 1) ω = WithTop.some (m + d) := by
          rw [nthReturn_succ, ← hm, WithTop.recTopCoe_coe, ← hd, Nat.cast_withTop,
            ← WithTop.coe_add]
        have hu1 : (nthReturn C (k + 1) ω).untopD 0 = m + d := by rw [hsucc]; rfl
        have hu2 : (nthReturn C k ω).untopD 0 = m := by rw [← hm]; rfl
        have huA : (nthReturn C k ω).untopA = m := by rw [← hm]; rfl
        have hu3 : (firstReturnTime C ((shift S)^[m] ω)).untopD 0 = d := by rw [← hd]; rfl
        dsimp only [g₂, stoppedValue]
        rw [hu1, hu2, huA, hu3, pow_add]
      calc ∫⁻ ω in F (k + 1), (ENNReal.ofReal (r₂ ^ 2)) ^ (nthReturn C (k + 1) ω).untopD 0 ∂P
          = ∫⁻ ω in F (k + 1), (ENNReal.ofReal (r₂ ^ 2)) ^ (nthReturn C k ω).untopD 0 *
              g₂ (stoppedValue (fun n ↦ (shift S)^[n]) (nthReturn C k) ω) ∂P :=
            setLIntegral_congr_fun (hF_meas (k + 1)) hsplit
        _ ≤ ∫⁻ ω in F k, (ENNReal.ofReal (r₂ ^ 2)) ^ (nthReturn C k ω).untopD 0 *
              g₂ (stoppedValue (fun n ↦ (shift S)^[n]) (nthReturn C k) ω) ∂P :=
            lintegral_mono_set hFk_sub
        _ ≤ ENNReal.ofReal (1 + (r₂ ^ 2 - 1) * M) *
              ∫⁻ ω in F k, (ENNReal.ofReal (r₂ ^ 2)) ^ (nthReturn C k ω).untopD 0 ∂P := hstep
        _ ≤ ENNReal.ofReal (1 + (r₂ ^ 2 - 1) * M) *
              (ENNReal.ofReal (1 + (r₂ ^ 2 - 1) * M)) ^ k := mul_le_mul_right ih _
        _ = (ENNReal.ofReal (1 + (r₂ ^ 2 - 1) * M)) ^ (k + 1) := (pow_succ' _ k).symm
  have hAk_shift (k : ℕ) :
      Ak (k + N₀) = Ak k ∩ stoppedValue (fun n ↦ (shift S)^[n]) (nthReturn C k) ⁻¹' Ak N₀ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Ak]
    constructor
    · intro hlt
      have hk : nthReturn C k ω < firstReturnTime B ω :=
        lt_of_le_of_lt (nthReturn_monotone C ω (Nat.le_add_right k N₀)) hlt
      have hk_fin : nthReturn C k ω ≠ ⊤ := ne_top_of_lt hk
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hk_fin
      have huA : (nthReturn C k ω).untopA = m := by rw [← hm]; rfl
      have hB := firstReturnTime_eq_add_of_gt_nthReturn hk_fin hk
      have hT := nthReturn_add C k N₀ ω
      rw [← hm, WithTop.recTopCoe_coe] at hT
      rw [huA] at hB
      rw [hT, hB] at hlt
      have hlt_shift : nthReturn C N₀ ((shift S)^[m] ω) <
          firstReturnTime B ((shift S)^[m] ω) :=
        (WithTop.add_lt_add_iff_left (WithTop.natCast_ne_top m)).mp hlt
      refine ⟨hk, ?_⟩
      dsimp only [stoppedValue]
      rwa [huA]
    · rintro ⟨hk, hsh⟩
      have hk_fin : nthReturn C k ω ≠ ⊤ := ne_top_of_lt hk
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hk_fin
      have huA : (nthReturn C k ω).untopA = m := by rw [← hm]; rfl
      have hB := firstReturnTime_eq_add_of_gt_nthReturn hk_fin hk
      have hT := nthReturn_add C k N₀ ω
      rw [← hm, WithTop.recTopCoe_coe] at hT
      rw [huA] at hB
      dsimp only [stoppedValue] at hsh
      rw [huA] at hsh
      rw [hT, hB]
      exact (WithTop.add_lt_add_iff_left (WithTop.natCast_ne_top m)).mpr hsh
  have hAk_step (k : ℕ) : P (Ak (k + N₀)) ≤ ENNReal.ofReal q * P (Ak k) := by
    let g₁ : (ℕ → S) → ℝ≥0∞ := (Ak N₀).indicator fun _ ↦ 1
    have hg₁_m : Measurable g₁ := measurable_const.indicator (hAk_meas N₀)
    have hg₁_bound : ∀ y ∈ C, ∫⁻ w, g₁ w ∂markovChainLaw (Measure.dirac y) κ ≤
        ENNReal.ofReal q := fun y hy ↦ by
      set Py := markovChainLaw (Measure.dirac y) κ
      rw [lintegral_indicator (hAk_meas N₀), setLIntegral_const, one_mul]
      have hsub : Ak N₀ ⊆ {w : ℕ → S | firstReturnTime B w ≤ (N₀ : WithTop ℕ)}ᶜ := by
        intro w hw hle
        exact not_le_of_gt (lt_of_le_of_lt (natCast_le_nthReturn C N₀ w) hw) hle
      have hle_meas : MeasurableSet {w : ℕ → S | firstReturnTime B w ≤ (N₀ : WithTop ℕ)} :=
        Filtration.le _ N₀ _ ((isStoppingTime_firstReturnTime hB).measurableSet_le N₀)
      calc Py (Ak N₀)
          ≤ Py {w : ℕ → S | firstReturnTime B w ≤ (N₀ : WithTop ℕ)}ᶜ := measure_mono hsub
        _ = 1 - Py {w : ℕ → S | firstReturnTime B w ≤ (N₀ : WithTop ℕ)} :=
            prob_compl_eq_one_sub hle_meas
        _ ≤ 1 - ENNReal.ofReal c := tsub_le_tsub_left (hpet.le_prob hy) 1
        _ = ENNReal.ofReal (1 - c) := by rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hc.le]
        _ ≤ ENNReal.ofReal q := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hmin_le : 1 - c ≤ 1 - min c 1 := sub_le_sub_left (min_le_left c 1) 1
            refine hmin_le.trans ?_
            rw [show q = mainCorEscapeCap c from rfl, mainCorEscapeCap_def]
            exact le_max_left _ _
    have hsm := setLIntegral_nthReturn_mul_le κ hC k x (hAk_stop k) (fun _ h ↦ ne_top_of_lt h)
      (hY_C k) 1 hg₁_m hg₁_bound
    have hlhs_eq :
        ∫⁻ ω in Ak k, (ENNReal.ofReal 1) ^ (nthReturn C k ω).untopD 0 *
            g₁ (stoppedValue (fun n ↦ (shift S)^[n]) (nthReturn C k) ω) ∂P =
          P (Ak (k + N₀)) := by
      simp only [ENNReal.ofReal_one, one_pow, one_mul]
      rw [← lintegral_indicator (hAk_meas k), ← lintegral_indicator_one (hAk_meas (k + N₀)),
        hAk_shift k]
      refine lintegral_congr fun ω ↦ ?_
      by_cases h1 : ω ∈ Ak k <;> by_cases h2 : stoppedValue (fun n ↦ (shift S)^[n])
          (nthReturn C k) ω ∈ Ak N₀ <;> simp [g₁, h1, h2]
    have hrhs_eq :
        ∫⁻ ω in Ak k, (ENNReal.ofReal 1) ^ (nthReturn C k ω).untopD 0 ∂P = P (Ak k) := by
      simp
    rwa [hlhs_eq, hrhs_eq] at hsm
  have hAk_pow (j m : ℕ) : P (Ak (j + m * N₀)) ≤ (ENNReal.ofReal q) ^ m := by
    induction m with
    | zero => simp only [zero_mul, add_zero, pow_zero]; exact prob_le_one
    | succ m ih =>
      rw [add_mul, one_mul, ← add_assoc]
      calc P (Ak (j + m * N₀ + N₀))
          ≤ ENNReal.ofReal q * P (Ak (j + m * N₀)) := hAk_step (j + m * N₀)
        _ ≤ ENNReal.ofReal q * (ENNReal.ofReal q) ^ m := mul_le_mul_right ih _
        _ = (ENNReal.ofReal q) ^ (m + 1) := (pow_succ' _ m).symm
  have hA_val_nn : 0 ≤ 1 + (r₂ ^ 2 - 1) * M := by
    have : 1 ≤ r₂ ^ 2 := one_le_pow₀ hr₂1.le
    nlinarith [hM_ge1]
  have hsqrt_le : Real.sqrt (1 + (r₂ ^ 2 - 1) * M) ≤ 1 + (r₂ - 1) * M := by
    rw [Real.sqrt_le_iff]
    refine ⟨by nlinarith [hM_ge1], ?_⟩
    have hdiff : 0 ≤ (r₂ - 1) ^ 2 * M * (M - 1) := by
      have h1 : 0 ≤ (r₂ - 1) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ M - 1 := sub_nonneg.mpr hM_ge1
      positivity
    linarith [show (1 + (r₂ - 1) * M) ^ 2 - (1 + (r₂ ^ 2 - 1) * M) =
      (r₂ - 1) ^ 2 * M * (M - 1) by ring]
  have hCS (j m : ℕ) :
      ∫⁻ ω in Ak (j + m * N₀), Δ (j + m * N₀) ω ∂P ≤
        ENNReal.ofReal (M * (1 + (r₂ - 1) * M) ^ j * θ ^ m) := by
    set k := j + m * N₀
    let u : (ℕ → S) → ℝ≥0∞ :=
      (F k).indicator fun ω ↦ (ENNReal.ofReal r₂) ^ (nthReturn C k ω).untopD 0
    let v : (ℕ → S) → ℝ≥0∞ := (Ak k).indicator fun _ ↦ 1
    have hm_u : Measurable u :=
      ((measurable_of_countable fun t : WithTop ℕ ↦ (ENNReal.ofReal r₂) ^ t.untopD 0).comp
        (isStoppingTime_nthReturn hC k).measurable').indicator (hF_meas k)
    have hm_v : Measurable v := measurable_const.indicator (hAk_meas k)
    have hprod_eq :
        ∫⁻ ω in Ak k, (ENNReal.ofReal r₂) ^ (nthReturn C k ω).untopD 0 ∂P =
          ∫⁻ ω, (u * v) ω ∂P := by
      rw [← lintegral_indicator (hAk_meas k)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hA : ω ∈ Ak k
      · have hF : ω ∈ F k := ne_top_of_lt hA
        simp [u, v, hA, hF]
      · simp [u, v, hA]
    have hu_sq : ∫⁻ ω, u ω ^ (2 : ℝ) ∂P ≤ (ENNReal.ofReal (1 + (r₂ ^ 2 - 1) * M)) ^ k := by
      have hu2 : (fun ω ↦ u ω ^ (2 : ℝ)) =
          (F k).indicator fun ω ↦ (ENNReal.ofReal (r₂ ^ 2)) ^ (nthReturn C k ω).untopD 0 := by
        funext ω
        rw [ENNReal.rpow_two]
        by_cases hF : ω ∈ F k
        · simp only [u, Set.indicator_of_mem hF]
          rw [← pow_mul, mul_comm _ 2, pow_mul, ENNReal.ofReal_pow hr₂0 2]
        · simp [u, hF]
      rw [hu2, lintegral_indicator (hF_meas k)]
      exact hJ_bound k
    have hv_sq : ∫⁻ ω, v ω ^ (2 : ℝ) ∂P = P (Ak k) := by
      have hv2 : (fun ω ↦ v ω ^ (2 : ℝ)) = (Ak k).indicator fun _ ↦ 1 := by
        funext ω
        rw [ENNReal.rpow_two]
        by_cases hA : ω ∈ Ak k <;> simp [v, hA]
      rw [hv2, lintegral_indicator (hAk_meas k), setLIntegral_const, one_mul]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
      hm_u.aemeasurable hm_v.aemeasurable
    rw [← hprod_eq, hv_sq] at hholder
    have hfac1 : (∫⁻ ω, u ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt (1 + (r₂ ^ 2 - 1) * M) ^ k) := by
      calc (∫⁻ ω, u ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)
          ≤ ((ENNReal.ofReal (1 + (r₂ ^ 2 - 1) * M)) ^ k) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hu_sq (by norm_num)
        _ = (ENNReal.ofReal ((1 + (r₂ ^ 2 - 1) * M) ^ k)) ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.ofReal_pow hA_val_nn k]
        _ = ENNReal.ofReal (((1 + (r₂ ^ 2 - 1) * M) ^ k) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hA_val_nn k) (by norm_num)
        _ = ENNReal.ofReal (Real.sqrt (1 + (r₂ ^ 2 - 1) * M) ^ k) := by
            rw [← Real.sqrt_eq_rpow, sqrt_pow_nonneg hA_val_nn k]
    have hfac2 : (P (Ak k)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((Real.sqrt q) ^ m) := by
      calc (P (Ak k)) ^ (1 / 2 : ℝ)
          ≤ ((ENNReal.ofReal q) ^ m) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow (hAk_pow j m) (by norm_num)
        _ = (ENNReal.ofReal (q ^ m)) ^ (1 / 2 : ℝ) := by rw [← ENNReal.ofReal_pow hq0.le m]
        _ = ENNReal.ofReal ((q ^ m) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hq0.le m) (by norm_num)
        _ = ENNReal.ofReal ((Real.sqrt q) ^ m) := by
            rw [← Real.sqrt_eq_rpow, sqrt_pow_nonneg hq0.le m]
    have hcomb : Real.sqrt (1 + (r₂ ^ 2 - 1) * M) ^ k * (Real.sqrt q) ^ m ≤
        (1 + (r₂ - 1) * M) ^ j * θ ^ m := by
      have hθ_eq : θ = Real.sqrt (1 + (r₂ ^ 2 - 1) * M) ^ N₀ * Real.sqrt q := by
        rw [show θ = mainCorContraction M₀ c N₀ r₂ from rfl, mainCorContraction_def,
          Real.sqrt_mul (pow_nonneg hA_val_nn N₀), sqrt_pow_nonneg hA_val_nn N₀]
      calc Real.sqrt (1 + (r₂ ^ 2 - 1) * M) ^ (j + m * N₀) * (Real.sqrt q) ^ m
          = Real.sqrt (1 + (r₂ ^ 2 - 1) * M) ^ j *
              ((Real.sqrt (1 + (r₂ ^ 2 - 1) * M) ^ N₀ * Real.sqrt q) ^ m) := by
            rw [pow_add, mul_comm m N₀, pow_mul, mul_pow, mul_assoc]
        _ = Real.sqrt (1 + (r₂ ^ 2 - 1) * M) ^ j * θ ^ m := by rw [← hθ_eq]
        _ ≤ (1 + (r₂ - 1) * M) ^ j * θ ^ m :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le j)
              (pow_nonneg hθ0 m)
    calc ∫⁻ ω in Ak k, Δ k ω ∂P
        ≤ ENNReal.ofReal M * ∫⁻ ω in Ak k, (ENNReal.ofReal r₂) ^ (nthReturn C k ω).untopD 0 ∂P :=
          hΔ_bound k
      _ ≤ ENNReal.ofReal M *
            (ENNReal.ofReal (Real.sqrt (1 + (r₂ ^ 2 - 1) * M) ^ k) *
              ENNReal.ofReal ((Real.sqrt q) ^ m)) :=
          mul_le_mul_right (hholder.trans (mul_le_mul' hfac1 hfac2)) _
      _ = ENNReal.ofReal (M * (Real.sqrt (1 + (r₂ ^ 2 - 1) * M) ^ k * (Real.sqrt q) ^ m)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg _) k),
            ← ENNReal.ofReal_mul hM_pos.le]
      _ ≤ ENNReal.ofReal (M * ((1 + (r₂ - 1) * M) ^ j * θ ^ m)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcomb hM_pos.le)
      _ = ENNReal.ofReal (M * (1 + (r₂ - 1) * M) ^ j * θ ^ m) := by ring_nf
  refine hle_sum.trans (ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_)
  have hsub_range : Finset.range N ⊆ Finset.range (N * N₀) :=
    Finset.range_mono (Nat.le_mul_of_pos_right N hN₀)
  have hbij :
      (∑ k ∈ Finset.range (N * N₀), ∫⁻ ω in Ak k, Δ k ω ∂P) =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N₀,
          ∫⁻ ω in Ak (p.2 + p.1 * N₀), Δ (p.2 + p.1 * N₀) ω ∂P := by
    refine (Finset.sum_bij (fun p _ ↦ p.2 + p.1 * N₀) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun k hk ↦ ?_) (fun _ _ ↦ rfl)).symm
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_range]
      nlinarith
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
      have hdiv : p₁.1 = p₂.1 := by
        have h1 : (p₁.2 + p₁.1 * N₀) / N₀ = p₁.1 := by
          rw [add_comm, mul_comm p₁.1 N₀, Nat.mul_add_div hN₀, Nat.div_eq_of_lt hp₁.2, add_zero]
        have h2 : (p₂.2 + p₂.1 * N₀) / N₀ = p₂.1 := by
          rw [add_comm, mul_comm p₂.1 N₀, Nat.mul_add_div hN₀, Nat.div_eq_of_lt hp₂.2, add_zero]
        rw [← h1, ← h2, heq]
      have hrem : p₁.2 = p₂.2 := by rw [hdiv] at heq; omega
      exact Prod.ext hdiv hrem
    · rw [Finset.mem_range] at hk
      refine ⟨(k / N₀, k % N₀), Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        ((Nat.div_lt_iff_lt_mul hN₀).mpr hk), Finset.mem_range.mpr (Nat.mod_lt k hN₀)⟩, ?_⟩
      simpa [mul_comm N₀ (k / N₀), add_comm] using Nat.div_add_mod k N₀
  have hreal_bound :
      (∑ p ∈ Finset.range N ×ˢ Finset.range N₀, M * (1 + (r₂ - 1) * M) ^ p.2 * θ ^ p.1) ≤
        mainCorSetConst M₀ c N₀ r₂ := by
    rw [Finset.sum_product]
    have hfactor :
        (∑ m ∈ Finset.range N, ∑ j ∈ Finset.range N₀, M * (1 + (r₂ - 1) * M) ^ j * θ ^ m) =
          (M * ∑ j ∈ Finset.range N₀, (1 + (r₂ - 1) * M) ^ j) * ∑ m ∈ Finset.range N, θ ^ m := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hgeom : ∑ m ∈ Finset.range N, θ ^ m ≤ (1 - θ)⁻¹ := by
      have hden : 0 < 1 - θ := sub_pos.mpr hθ1
      rw [← one_div, le_div_iff₀ hden, geom_sum_mul_neg θ N]
      linarith [pow_nonneg hθ0 N]
    have hS0 : 0 ≤ M * ∑ j ∈ Finset.range N₀, (1 + (r₂ - 1) * M) ^ j :=
      mul_nonneg hM_pos.le (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by nlinarith [hM_ge1]) _)
    rw [hfactor, mainCorSetConst_def, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hgeom hS0
  calc ∑ k ∈ Finset.range N, ∫⁻ ω in Ak k, Δ k ω ∂P
      ≤ ∑ k ∈ Finset.range (N * N₀), ∫⁻ ω in Ak k, Δ k ω ∂P :=
        Finset.sum_le_sum_of_subset hsub_range
    _ = ∑ p ∈ Finset.range N ×ˢ Finset.range N₀,
          ∫⁻ ω in Ak (p.2 + p.1 * N₀), Δ (p.2 + p.1 * N₀) ω ∂P := hbij
    _ ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N₀,
          ENNReal.ofReal (M * (1 + (r₂ - 1) * M) ^ p.2 * θ ^ p.1) :=
        Finset.sum_le_sum fun p _ ↦ hCS p.2 p.1
    _ = ENNReal.ofReal
          (∑ p ∈ Finset.range N ×ˢ Finset.range N₀, M * (1 + (r₂ - 1) * M) ^ p.2 * θ ^ p.1) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro p _
        exact mul_nonneg (mul_nonneg hM_pos.le (pow_nonneg (by nlinarith [hM_ge1]) _))
          (pow_nonneg hθ0 _)
    _ ≤ ENNReal.ofReal (mainCorSetConst M₀ c N₀ r₂) := ENNReal.ofReal_le_ofReal hreal_bound

private lemma mainCor_conclusion_of_lintegral_le (κ : Kernel S S) [IsMarkovKernel κ]
    {V : S → ℝ} (hVm : Measurable V) (hV1 : ∀ x, 1 ≤ V x)
    {B : Set S} (hB : MeasurableSet B) {r₂ bound : ℝ} (hr₂1 : 1 < r₂) (hbound : 0 ≤ bound)
    (x : S)
    (hle : ∫⁻ ω, weightedSumUpTo V r₂ (firstReturnTime B ω) ω
      ∂markovChainLaw (Measure.dirac x) κ ≤ ENNReal.ofReal bound) :
    (∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, firstReturnTime B ω ≠ ⊤) ∧
      Integrable (fun ω ↦ r₂ ^ (firstReturnTime B ω).untopD 0)
        (markovChainLaw (Measure.dirac x) κ) ∧
      Integrable (realWeightedReturnSum V B r₂) (markovChainLaw (Measure.dirac x) κ) ∧
      ((∫ ω, r₂ ^ (firstReturnTime B ω).untopD 0 ∂markovChainLaw (Measure.dirac x) κ) - 1) /
        (r₂ - 1) ≤ ∫ ω, realWeightedReturnSum V B r₂ ω ∂markovChainLaw (Measure.dirac x) κ ∧
      ∫ ω, realWeightedReturnSum V B r₂ ω ∂markovChainLaw (Measure.dirac x) κ ≤ bound := by
  set P := markovChainLaw (Measure.dirac x) κ
  have hlt_top : ∫⁻ ω, weightedSumUpTo V r₂ (firstReturnTime B ω) ω ∂P < ⊤ :=
    hle.trans_lt ENNReal.ofReal_lt_top
  have hm_sum : Measurable fun ω : ℕ → S ↦ weightedSumUpTo V r₂ (firstReturnTime B ω) ω :=
    measurable_weightedSumUpTo hVm r₂ (measurable_firstReturnTime hB)
  have hae_fin : ∀ᵐ ω ∂P, firstReturnTime B ω ≠ ⊤ := by
    filter_upwards [ae_lt_top hm_sum hlt_top.ne] with ω hω htop
    rw [htop, weightedSumUpTo_eq_top_of_ge hV1 hr₂1.le ω] at hω
    exact lt_irrefl ⊤ hω
  have hV0 : ∀ y, 0 ≤ V y := fun y ↦ zero_le_one.trans (hV1 y)
  have hr₂0 : 0 ≤ r₂ := zero_le_one.trans hr₂1.le
  have hae_eq : ∀ᵐ ω ∂P,
      ENNReal.ofReal (realWeightedReturnSum V B r₂ ω) =
        weightedSumUpTo V r₂ (firstReturnTime B ω) ω := by
    filter_upwards [hae_fin] with ω hfin
    exact (weightedSumUpTo_eq_ofReal_realWeightedReturnSum hV0 hr₂0 hfin).symm
  have hm_real := measurable_realWeightedReturnSum hVm hB r₂
  have hint_sum : Integrable (realWeightedReturnSum V B r₂) P := by
    refine ⟨hm_real.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have henorm : (fun ω ↦ ‖realWeightedReturnSum V B r₂ ω‖ₑ) =ᵐ[P]
        fun ω ↦ weightedSumUpTo V r₂ (firstReturnTime B ω) ω := by
      filter_upwards [hae_eq] with ω hω
      rw [Real.eNorm_eq_ofReal (realWeightedReturnSum_nonneg hV0 B hr₂0 ω), hω]
    rwa [lintegral_congr_ae henorm]
  have hm_pow : Measurable fun ω : ℕ → S ↦ r₂ ^ (firstReturnTime B ω).untopD 0 :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ r₂ ^ t.untopD 0)).comp
      (measurable_firstReturnTime hB)
  have hpow_le : ∀ᵐ ω ∂P,
      ‖r₂ ^ (firstReturnTime B ω).untopD 0‖ ≤ 1 + (r₂ - 1) * realWeightedReturnSum V B r₂ ω := by
    filter_upwards [hae_fin] with ω hfin
    rw [Real.norm_of_nonneg (pow_nonneg hr₂0 _)]
    exact real_pow_le_one_add_mul_realWeightedReturnSum hV1 hr₂1 hfin
  have hint_pow : Integrable (fun ω ↦ r₂ ^ (firstReturnTime B ω).untopD 0) P :=
    ((integrable_const 1).add (hint_sum.const_mul (r₂ - 1))).mono' hm_pow.aestronglyMeasurable
      hpow_le
  have hbound_real : ∫ ω, realWeightedReturnSum V B r₂ ω ∂P ≤ bound := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((lintegral_congr_ae hae_eq).trans_le hle)
    rw [← integral_toReal hm_real.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at htr
    have hid : (fun ω ↦ (ENNReal.ofReal (realWeightedReturnSum V B r₂ ω)).toReal) =
        realWeightedReturnSum V B r₂ := funext fun ω ↦
      ENNReal.toReal_ofReal (realWeightedReturnSum_nonneg hV0 B hr₂0 ω)
    rwa [hid, ENNReal.toReal_ofReal hbound] at htr
  have hlow_real : ((∫ ω, r₂ ^ (firstReturnTime B ω).untopD 0 ∂P) - 1) / (r₂ - 1) ≤
      ∫ ω, realWeightedReturnSum V B r₂ ω ∂P := by
    have hpt : (fun ω ↦ (r₂ ^ (firstReturnTime B ω).untopD 0 - 1) / (r₂ - 1)) ≤ᵐ[P]
        realWeightedReturnSum V B r₂ := by
      filter_upwards [hae_fin] with ω hfin
      exact real_pow_sub_one_div_le_realWeightedReturnSum hV1 hr₂1 hfin
    have hint_sub : Integrable (fun ω ↦ (r₂ ^ (firstReturnTime B ω).untopD 0 - 1) / (r₂ - 1)) P :=
      (hint_pow.sub (integrable_const 1)).div_const (r₂ - 1)
    have hmono := integral_mono_ae hint_sub hint_sum hpt
    rwa [integral_div, integral_sub hint_pow (integrable_const 1), integral_const,
      smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at hmono
  exact ⟨hae_fin, hint_pow, hint_sum, hlow_real, hbound_real⟩

/-- **Sharp on-set Corollary A.2 (`MainCor` on `C`)**: for every `x ∈ C` and
`r₂ ∈ (1, mainCorRate r₁ M₀ c N₀)`, `τ_B` is a.s. finite and satisfies the moment transfer bound
with effective constant `mainCorSetConst M₀ c N₀ r₂`. -/
theorem mainCor_on_set (κ : Kernel S S) [IsMarkovKernel κ]
    {V : S → ℝ} (hVm : Measurable V) (hV1 : ∀ x, 1 ≤ V x)
    {C B : Set S} (hC : MeasurableSet C) (hB : MeasurableSet B)
    {r₁ M₀ c : ℝ} {N₀ : ℕ} (hr₁ : 1 < r₁) (hM₀ : 0 ≤ M₀) (hN₀ : 1 ≤ N₀) (hc : 0 < c)
    (hret_C : ∀ x ∈ C, ∫⁻ ω, weightedSumUpTo V r₁ (firstReturnTime C ω) ω
      ∂markovChainLaw (Measure.dirac x) κ ≤ ENNReal.ofReal M₀)
    (hpet : IsQuantPetite κ C B N₀ c)
    {r₂ : ℝ} (hr₂1 : 1 < r₂) (hr₂_lt : r₂ < mainCorRate r₁ M₀ c N₀)
    {x : S} (hx : x ∈ C) :
    let P := markovChainLaw (Measure.dirac x) κ
    (∀ᵐ ω ∂P, firstReturnTime B ω ≠ ⊤) ∧ Integrable (realWeightedReturnSum V B r₂) P ∧
      Integrable (fun ω ↦ r₂ ^ (firstReturnTime B ω).untopD 0) P ∧ ((∫ ω, r₂ ^
        (firstReturnTime B ω).untopD 0 ∂P) - 1) / (r₂ - 1) ≤ ∫ ω, realWeightedReturnSum V B
        r₂ ω ∂P ∧ ∫ ω, realWeightedReturnSum V B r₂ ω ∂P ≤ mainCorSetConst M₀ c N₀ r₂ :=
  let h := mainCor_conclusion_of_lintegral_le κ hVm hV1 hB hr₂1
    (mainCorSetConst_nonneg hc hN₀ hr₂1 hr₂_lt) x
    (lintegral_weightedReturnSum_le_on_set κ hVm hV1 hC hB hr₁ hM₀ hN₀ hc hret_C hpet
      hr₂1 hr₂_lt hx)
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **Extended-real global repaired Corollary A.2**: under the hypotheses of Corollary A.2 plus a
global bound `∫⁻ ω, weightedSumUpTo V r₁ (τ_C ω) ω ∂ℙ_x ≤ ENNReal.ofReal (M₁ * V x)`, the
transfer bound holds for every `x : S` with explicit constant `mainCorConst M₀ M₁ c N₀ r₂`. -/
theorem lintegral_weightedReturnSum_le_global (κ : Kernel S S) [IsMarkovKernel κ]
    {V : S → ℝ} (hVm : Measurable V) (hV1 : ∀ x, 1 ≤ V x)
    {C B : Set S} (hC : MeasurableSet C) (hB : MeasurableSet B)
    {r₁ M₀ M₁ c : ℝ} {N₀ : ℕ} (hr₁ : 1 < r₁) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hN₀ : 1 ≤ N₀) (hc : 0 < c)
    (hret_C : ∀ x ∈ C, ∫⁻ ω, weightedSumUpTo V r₁ (firstReturnTime C ω) ω
      ∂markovChainLaw (Measure.dirac x) κ ≤ ENNReal.ofReal M₀)
    (hret_global : ∀ x : S, ∫⁻ ω, weightedSumUpTo V r₁ (firstReturnTime C ω) ω
      ∂markovChainLaw (Measure.dirac x) κ ≤ ENNReal.ofReal (M₁ * V x))
    (hpet : IsQuantPetite κ C B N₀ c)
    {r₂ : ℝ} (hr₂1 : 1 < r₂) (hr₂_lt : r₂ < mainCorRate r₁ M₀ c N₀) (x : S) :
    ∫⁻ ω, weightedSumUpTo V r₂ (firstReturnTime B ω) ω
        ∂markovChainLaw (Measure.dirac x) κ ≤
      ENNReal.ofReal (mainCorConst M₀ M₁ c N₀ r₂ * V x) := by
  set P := markovChainLaw (Measure.dirac x) κ
  have hr₂0 : 0 ≤ r₂ := zero_le_one.trans hr₂1.le
  have hr₂_sq_lt_r₁ : r₂ ^ 2 < r₁ := by
    have hlt : r₂ < Real.sqrt r₁ := by
      rw [mainCorRate_def] at hr₂_lt
      exact lt_of_lt_of_le hr₂_lt (min_le_left _ _)
    have hsq := mul_self_lt_mul_self hr₂0 hlt
    rwa [Real.mul_self_sqrt (zero_le_one.trans hr₁.le), ← sq] at hsq
  have hr₂_le_r₁ : r₂ ≤ r₁ := by nlinarith
  have hV0 : ∀ z, 0 ≤ V z := fun z ↦ zero_le_one.trans (hV1 z)
  have hC_glob_r2 : ∫⁻ ω, weightedSumUpTo V r₂ (firstReturnTime C ω) ω ∂P ≤
      ENNReal.ofReal (M₁ * V x) := by
    calc ∫⁻ ω, weightedSumUpTo V r₂ (firstReturnTime C ω) ω ∂P
        ≤ ∫⁻ ω, weightedSumUpTo V r₁ (firstReturnTime C ω) ω ∂P :=
          lintegral_mono fun ω ↦ weightedSumUpTo_mono_rate hV0 hr₂0 hr₂_le_r₁ _ ω
      _ ≤ ENNReal.ofReal (M₁ * V x) := hret_global x
  have hfin_C : ∀ᵐ ω ∂P, firstReturnTime C ω ≠ ⊤ :=
    ae_firstReturnTime_ne_top_of_sum_le hVm hV1 hC hr₁ (hret_global x)
  let A₁ : Set (ℕ → S) := {w : ℕ → S | nthReturn C 1 w < firstReturnTime B w}
  have hA₁_stop : MeasurableSet[(isStoppingTime_nthReturn hC 1).measurableSpace] A₁ :=
    measurableSet_stopping_lt (isStoppingTime_nthReturn hC 1) (isStoppingTime_firstReturnTime hB)
  have hA₁_meas : MeasurableSet A₁ := (isStoppingTime_nthReturn hC 1).measurableSpace_le _ hA₁_stop
  let gB : (ℕ → S) → ℝ≥0∞ := fun w ↦ weightedSumUpTo V r₂ (firstReturnTime B w) w
  have hgB_m : Measurable gB := measurable_weightedSumUpTo hVm r₂ (measurable_firstReturnTime hB)
  have hpt_split : ∀ ω : ℕ → S,
      weightedSumUpTo V r₂ (firstReturnTime B ω) ω ≤
        weightedSumUpTo V r₂ (firstReturnTime C ω) ω +
          A₁.indicator (fun w ↦ (ENNReal.ofReal r₂) ^ (nthReturn C 1 w).untopD 0 *
            gB (stoppedValue (fun n ↦ (shift S)^[n]) (nthReturn C 1) w)) ω := by
    intro ω
    by_cases hCB : nthReturn C 1 ω < firstReturnTime B ω
    · rw [Set.indicator_of_mem hCB]
      have hfin1 : nthReturn C 1 ω ≠ ⊤ := ne_top_of_lt hCB
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin1
      have hu : (nthReturn C 1 ω).untopD 0 = m := by rw [← hm]; rfl
      have huA : (nthReturn C 1 ω).untopA = m := by rw [← hm]; rfl
      have hB_eq := firstReturnTime_eq_add_of_gt_nthReturn hfin1 hCB
      rw [huA] at hB_eq
      have hC_eq : firstReturnTime C ω = (m : WithTop ℕ) := by
        rw [← nthReturn_one C ω, ← hm, Nat.cast_withTop]
      dsimp only [gB, stoppedValue]
      rw [hB_eq, weightedSumUpTo_add_coe hr₂0 m, hC_eq, hu, huA]
    · rw [Set.indicator_of_notMem hCB, add_zero]
      have hle : firstReturnTime B ω ≤ firstReturnTime C ω := by
        simpa [nthReturn_one] using le_of_not_gt hCB
      exact weightedSumUpTo_mono V r₂ hle ω
  have hY_C : ∀ᵐ ω ∂P,
      ω ∈ A₁ → stoppedValue (fun n w ↦ w n) (nthReturn C 1) ω ∈ C :=
    ae_of_all P fun ω hmem ↦ stoppedValue_nthReturn_succ_mem (ne_top_of_lt hmem)
  have hB_on_C : ∀ y ∈ C, ∫⁻ w, gB w ∂markovChainLaw (Measure.dirac y) κ ≤
      ENNReal.ofReal (mainCorSetConst M₀ c N₀ r₂) := fun y hy ↦
    lintegral_weightedReturnSum_le_on_set κ hVm hV1 hC hB hr₁ hM₀ hN₀ hc hret_C hpet
      hr₂1 hr₂_lt hy
  have hsm := setLIntegral_nthReturn_mul_le κ hC 1 x hA₁_stop (fun _ h ↦ ne_top_of_lt h)
    hY_C r₂ hgB_m hB_on_C
  have hpow_C :
      ∫⁻ ω in A₁, (ENNReal.ofReal r₂) ^ (nthReturn C 1 ω).untopD 0 ∂P ≤
        ENNReal.ofReal ((1 + (r₂ - 1) * M₁) * V x) := by
    have hpt_pow : (A₁.indicator fun ω ↦ (ENNReal.ofReal r₂) ^ (nthReturn C 1 ω).untopD 0) ≤ᵐ[P]
        fun ω ↦ 1 + ENNReal.ofReal (r₂ - 1) * weightedSumUpTo V r₂ (firstReturnTime C ω) ω := by
      filter_upwards [hfin_C] with ω hfin
      by_cases hA : ω ∈ A₁
      · rw [Set.indicator_of_mem hA, nthReturn_one]
        exact ennreal_pow_le_one_add_mul_weightedSumUpTo hV1 hr₂1.le hfin ω
      · rw [Set.indicator_of_notMem hA]
        exact bot_le
    calc ∫⁻ ω in A₁, (ENNReal.ofReal r₂) ^ (nthReturn C 1 ω).untopD 0 ∂P
        = ∫⁻ ω, A₁.indicator (fun ω ↦ (ENNReal.ofReal r₂) ^ (nthReturn C 1 ω).untopD 0) ω ∂P :=
          (lintegral_indicator hA₁_meas _).symm
      _ ≤ ∫⁻ ω, 1 + ENNReal.ofReal (r₂ - 1) * weightedSumUpTo V r₂ (firstReturnTime C ω) ω ∂P :=
          lintegral_mono_ae hpt_pow
      _ = 1 + ENNReal.ofReal (r₂ - 1) * ∫⁻ ω, weightedSumUpTo V r₂ (firstReturnTime C ω) ω ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _
              (measurable_weightedSumUpTo hVm r₂ (measurable_firstReturnTime hC))]
      _ ≤ 1 + ENNReal.ofReal (r₂ - 1) * ENNReal.ofReal (M₁ * V x) :=
          add_le_add_right (mul_le_mul_right hC_glob_r2 _) _
      _ = ENNReal.ofReal (1 + (r₂ - 1) * (M₁ * V x)) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (sub_nonneg.mpr hr₂1.le),
            ← ENNReal.ofReal_add zero_le_one
              (mul_nonneg (sub_nonneg.mpr hr₂1.le) (mul_nonneg hM₁ (hV0 x)))]
      _ ≤ ENNReal.ofReal ((1 + (r₂ - 1) * M₁) * V x) := by
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [hV1 x]
  have hm_term : Measurable fun w : ℕ → S ↦ A₁.indicator
      (fun w ↦ (ENNReal.ofReal r₂) ^ (nthReturn C 1 w).untopD 0 *
        gB (stoppedValue (fun n ↦ (shift S)^[n]) (nthReturn C 1) w)) w :=
    ((measurable_of_countable fun t : WithTop ℕ ↦ (ENNReal.ofReal r₂) ^ t.untopD 0).comp
      (isStoppingTime_nthReturn hC 1).measurable' |>.mul
      (hgB_m.comp (measurable_stoppedValue_of_countable
        (fun n ↦ measurable_shift_iterate n)
        (isStoppingTime_nthReturn hC 1).measurable'))).indicator hA₁_meas
  have hDset_nn := mainCorSetConst_nonneg hc hN₀ hr₂1 hr₂_lt
  calc ∫⁻ ω, weightedSumUpTo V r₂ (firstReturnTime B ω) ω ∂P
      ≤ ∫⁻ ω, weightedSumUpTo V r₂ (firstReturnTime C ω) ω +
          A₁.indicator (fun w ↦ (ENNReal.ofReal r₂) ^ (nthReturn C 1 w).untopD 0 *
            gB (stoppedValue (fun n ↦ (shift S)^[n]) (nthReturn C 1) w)) ω ∂P :=
        lintegral_mono hpt_split
    _ = ∫⁻ ω, weightedSumUpTo V r₂ (firstReturnTime C ω) ω ∂P +
          ∫⁻ ω in A₁, (ENNReal.ofReal r₂) ^ (nthReturn C 1 ω).untopD 0 *
            gB (stoppedValue (fun n ↦ (shift S)^[n]) (nthReturn C 1) ω) ∂P := by
        rw [lintegral_add_right _ hm_term, lintegral_indicator hA₁_meas]
    _ ≤ ENNReal.ofReal (M₁ * V x) +
          ENNReal.ofReal (mainCorSetConst M₀ c N₀ r₂) *
            ENNReal.ofReal ((1 + (r₂ - 1) * M₁) * V x) :=
        add_le_add hC_glob_r2 (hsm.trans (mul_le_mul_right hpow_C _))
    _ = ENNReal.ofReal (mainCorConst M₀ M₁ c N₀ r₂ * V x) := by
        rw [← ENNReal.ofReal_mul hDset_nn,
          ← ENNReal.ofReal_add (mul_nonneg hM₁ (hV0 x))
            (mul_nonneg hDset_nn (mul_nonneg (by nlinarith) (hV0 x))),
          mainCorConst_def]
        congr 1
        ring

/-- **Global repaired Corollary A.2 (`MainCor`)**: under the hypotheses of Corollary A.2 plus a
global bound on `τ_C`, every `x : S` and `r₂ ∈ (1, mainCorRate r₁ M₀ c N₀)` satisfy the
moment-transfer bound with explicit constant `mainCorConst M₀ M₁ c N₀ r₂`. -/
theorem mainCor_global (κ : Kernel S S) [IsMarkovKernel κ]
    {V : S → ℝ} (hVm : Measurable V) (hV1 : ∀ x, 1 ≤ V x)
    {C B : Set S} (hC : MeasurableSet C) (hB : MeasurableSet B)
    {r₁ M₀ M₁ c : ℝ} {N₀ : ℕ} (hr₁ : 1 < r₁) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hN₀ : 1 ≤ N₀) (hc : 0 < c)
    (hret_C : ∀ x ∈ C, ∫⁻ ω, weightedSumUpTo V r₁ (firstReturnTime C ω) ω
      ∂markovChainLaw (Measure.dirac x) κ ≤ ENNReal.ofReal M₀)
    (hret_global : ∀ x : S, ∫⁻ ω, weightedSumUpTo V r₁ (firstReturnTime C ω) ω
      ∂markovChainLaw (Measure.dirac x) κ ≤ ENNReal.ofReal (M₁ * V x))
    (hpet : IsQuantPetite κ C B N₀ c)
    {r₂ : ℝ} (hr₂1 : 1 < r₂) (hr₂_lt : r₂ < mainCorRate r₁ M₀ c N₀)
    (x : S) :
    let P := markovChainLaw (Measure.dirac x) κ
    (∀ᵐ ω ∂P, firstReturnTime B ω ≠ ⊤) ∧ Integrable (realWeightedReturnSum V B r₂) P ∧
      Integrable (fun ω ↦ r₂ ^ (firstReturnTime B ω).untopD 0) P ∧ ((∫ ω, r₂ ^
        (firstReturnTime B ω).untopD 0 ∂P) - 1) / (r₂ - 1) ≤ ∫ ω, realWeightedReturnSum V B
        r₂ ω ∂P ∧ ∫ ω, realWeightedReturnSum V B r₂ ω ∂P ≤ mainCorConst M₀ M₁ c N₀ r₂ * V x :=
  let h := mainCor_conclusion_of_lintegral_le κ hVm hV1 hB hr₂1
    (mul_nonneg (mainCorConst_nonneg hc hN₀ hM₁ hr₂1 hr₂_lt) (zero_le_one.trans (hV1 x))) x
    (lintegral_weightedReturnSum_le_global κ hVm hV1 hC hB hr₁ hM₀ hM₁ hN₀ hc hret_C
      hret_global hpet hr₂1 hr₂_lt x)
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **Combined Drift + Petiteness Transfer (Theorem A.1 + Corollary A.2)**: given
`IsFosterDrift κ V lam b C`, `IsQuantPetite κ C B N₀ c`, and `∀ x ∈ C, V x ≤ M_C`, for every
`r₂ ∈ (1, mainCorDriftRate lam b c M_C N₀)` and every `x : S`, `firstReturnTime B` has geometric
moments controlled by `mainCorDriftConst lam b c M_C N₀ r₂ * V x`. -/
theorem mainCor_of_drift (κ : Kernel S S) [IsMarkovKernel κ]
    {V : S → ℝ} {lam b : ℝ} {C B : Set S}
    (hdr : IsFosterDrift κ V lam b C) (hB : MeasurableSet B)
    {N₀ : ℕ} {c M_C : ℝ} (hpet : IsQuantPetite κ C B N₀ c)
    (hMC_nn : 0 ≤ M_C) (hMC : ∀ x ∈ C, V x ≤ M_C)
    {r₂ : ℝ} (hr₂1 : 1 < r₂) (hr₂_lt : r₂ < mainCorDriftRate lam b c M_C N₀)
    (x : S) :
    let P := markovChainLaw (Measure.dirac x) κ
    (∀ᵐ ω ∂P, firstReturnTime B ω ≠ ⊤) ∧ Integrable (realWeightedReturnSum V B r₂) P ∧
      Integrable (fun ω ↦ r₂ ^ (firstReturnTime B ω).untopD 0) P ∧ ((∫ ω, r₂ ^
        (firstReturnTime B ω).untopD 0 ∂P) - 1) / (r₂ - 1) ≤ ∫ ω, realWeightedReturnSum V B
        r₂ ω ∂P ∧
      ∫ ω, realWeightedReturnSum V B r₂ ω ∂P ≤ mainCorDriftConst lam b c M_C N₀ r₂ * V x := by
  rw [mainCorDriftRate_def] at hr₂_lt
  rw [mainCorDriftConst_def]
  have hr₁1 : 1 < mainCorDriftR1 lam := one_lt_mainCorDriftR1 hdr.lam_pos hdr.lam_lt_one
  have hrlam : lam * mainCorDriftR1 lam < 1 := mul_mainCorDriftR1_lt_one hdr.lam_pos hdr.lam_lt_one
  have hM₁ : 0 ≤ mainCorDriftM1 lam b :=
    mainCorDriftM1_nonneg hdr.lam_pos hdr.lam_lt_one hdr.b_nonneg
  have hM₀ : 0 ≤ mainCorDriftM1 lam b * M_C := mul_nonneg hM₁ hMC_nn
  have hglob : ∀ y : S, ∫⁻ ω, weightedSumUpTo V (mainCorDriftR1 lam) (firstReturnTime C ω) ω
      ∂markovChainLaw (Measure.dirac y) κ ≤ ENNReal.ofReal (mainCorDriftM1 lam b * V y) :=
    fun y ↦ by
      rw [mainCorDriftM1_def]
      exact lintegral_weightedReturnSum_le_of_fosterDrift κ hdr hr₁1 hrlam y
  have honC : ∀ y ∈ C, ∫⁻ ω, weightedSumUpTo V (mainCorDriftR1 lam) (firstReturnTime C ω) ω
      ∂markovChainLaw (Measure.dirac y) κ ≤ ENNReal.ofReal (mainCorDriftM1 lam b * M_C) :=
    fun y hy ↦ (hglob y).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hMC y hy) hM₁))
  exact mainCor_global κ hdr.measurable hdr.one_le hdr.measurableSet hB hr₁1 hM₀ hM₁
    hpet.one_le hpet.c_pos honC hglob hpet hr₂1 hr₂_lt x

end CorollaryA2Theorems

end

end Papers.arxiv_2303_04239
