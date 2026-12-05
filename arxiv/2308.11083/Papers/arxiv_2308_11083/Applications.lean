module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Los, Thomas Sauerwald, "An
   Improved Drift Theorem for Balanced Allocations", arXiv:2308.11083,
   https://arxiv.org/abs/2308.11083, DOI: https://doi.org/10.1145/3673900. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11083.DriftTheorem
public import Papers.arxiv_2308_11083.Processes

/-!
# Applications of the Improved Drift Theorem

Formalizes Sections 6.1–6.5 and Appendix B of `arXiv:2308.11083`: $(1+\beta)$, $d$-Choice,
tail-count bounds, weighted $\mathrm{Graphical}(G)$, $\mathrm{Quantile}(\delta)$,
$\mathrm{TwinningWithQuantile}$, $\mathrm{QuantileWithPenalty}$, and unit-weight
$\mathcal{D}_0/\mathcal{D}_1$ sequential processes.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2308_11083

open Finset TauCeti MeasureTheory ProbabilityTheory Filter

/-! ### 1. Shared Markov Extraction and Single-Ball Trajectory Helpers -/

section Helpers

private lemma measureReal_maxAbsNormLoad_le_of_coshPot_mul_n {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hn : 2 ≤ n)
    {γ A : ℝ} (hγ : 0 < γ) (hA : 1 ≤ A) {X : Ω → Fin n → ℝ}
    (hint : Integrable (fun ω ↦ coshPot γ (X ω)) P) (hM : ∫ ω, coshPot γ (X ω) ∂P ≤ A * n) :
    1 - (n : ℝ)⁻¹ ^ 2 ≤ P.real {ω | maxAbsNormLoad (X ω) ≤
      ((Real.log A / Real.log 2 + 3) / γ) * Real.log (n : ℝ)} := by
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; have hlog2 := Real.log_pos one_lt_two
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); have hA_pos : 0 < A := by linarith
  have hB1 : 1 ≤ A * (n : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by linarith); nlinarith
  have hA_term : Real.log A ≤ (Real.log A / Real.log 2) * Real.log (n : ℝ) :=
    (by field_simp [hlog2.ne'] : Real.log A = (Real.log A / Real.log 2) * Real.log 2).trans_le
      (mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two hn2)
        (div_nonneg (Real.log_nonneg hA) hlog2.le))
  have hlogB : Real.log (A * (n : ℝ) ^ 3) / γ ≤
      ((Real.log A / Real.log 2 + 3) / γ) * Real.log (n : ℝ) := by
    rw [Real.log_mul hA_pos.ne' (pow_ne_zero 3 hn_pos.ne'), Real.log_pow]
    have hnum : Real.log A + ((3 : ℕ) : ℝ) * Real.log (n : ℝ) ≤
        (Real.log A / Real.log 2 + 3) * Real.log (n : ℝ) := by push_cast; linarith
    exact (div_le_div_of_nonneg_right hnum hγ.le).trans_eq (by ring)
  have hmark := measureReal_maxAbsNormLoad_le_of_integral_coshPot_le hγ hB1 hint hM
  rw [show A * (n : ℝ) / (A * (n : ℝ) ^ 3) = (n : ℝ)⁻¹ ^ 2 by
    field_simp [hA_pos.ne', hn_pos.ne']] at hmark
  exact hmark.trans (measureReal_mono fun _ hω ↦ hω.trans hlogB)

private lemma singleBallWeightedTraj_coshPot_le {n : ℕ} {E₀ : Type*} [MeasurableSpace E₀]
    (κ : Measure E₀) [IsProbabilityMeasure κ] {δ ε C S γ : ℝ} {μ : Measure ℝ}
    (hgrid : IsGridQuantile n δ) (hε : ε ∈ Set.Ioo 0 1) (hC : 1 ≤ C) (hμ : IsFiniteMgfWeight S μ)
    (hγ : γ ∈ Set.Ioc 0 (ε * δ / (16 * C * S))) {sel : ℕ → (Fin n → ℝ) → E₀ → Fin n}
    (hsel : ∀ t, Measurable (Function.uncurry (sel t))) {p : ℕ → (Fin n → ℝ) → Fin n → ℝ}
    (hp : ∀ t x, IsProbVec (p t x)) (hc1 : ∀ t x, IsCondC1 δ ε (p t x))
    (hc2 : ∀ t x, IsCondC2 C (p t x))
    (hp_law : ∀ t x r, κ.real {e | binRank x (sel t x e) = r} = p t x r) (m : ℕ) :
    Integrable (fun ω ↦ coshPot γ (singleBallWeightedTraj sel m ω)) (iidMeasure (κ.prod μ)) ∧
      ∫ ω, coshPot γ (singleBallWeightedTraj sel m ω) ∂(iidMeasure (κ.prod μ)) ≤
        (8 * driftMainConst δ / δ) * (n : ℝ) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let B : ℕ → (Fin n → ℝ) → E₀ × ℝ → Fin n := fun t x ew ↦ sel t x ew.1
  have hB : ∀ t, Measurable (Function.uncurry (B t)) :=
    fun t ↦ (hsel t).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hind : ∀ t x, IndepFun (B t x) Prod.snd (κ.prod μ) := fun t x ↦ by
    rw [IndepFun_iff]; rintro _ _ ⟨s', _, rfl⟩ ⟨t', _, rfl⟩
    rw [show (B t x) ⁻¹' s' = {e | sel t x e ∈ s'} ×ˢ Set.univ by ext ⟨_, _⟩; simp [B],
      show (Prod.snd : E₀ × ℝ → ℝ) ⁻¹' t' = Set.univ ×ˢ t' by ext ⟨_, _⟩; simp,
      Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, Measure.prod_prod]; simp
  obtain ⟨hint, _, hexp⟩ := coshPot_drift_and_integral_le_of_weighted_step (κ.prod μ) hgrid hε hC
    hμ hγ hB measurable_snd ⟨measurable_snd.aemeasurable, by rw [← Measure.snd, Measure.snd_prod]⟩
    hind hp hc1 hc2 fun t x r ↦ by
      rw [show {ew : E₀ × ℝ | binRank x (B t x ew) = r} =
          {e : E₀ | binRank x (sel t x e) = r} ×ˢ Set.univ by ext ⟨_, _⟩; simp [B],
        measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def, hp_law]
  simpa only [singleBallWeightedTraj_def] using ⟨hint m, hexp m⟩

private lemma singleBallWeightedTraj_coshPot_le_of_isCondC1 {n : ℕ} {E₀ : Type*}
    [MeasurableSpace E₀] (κ : Measure E₀) [IsProbabilityMeasure κ] {δ ε C S γ : ℝ}
    {μ : Measure ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hnδ : 1 ≤ (n : ℝ) * δ) (hε : ε ∈ Set.Ioo 0 1)
    (hC : 1 ≤ C) (hμ : IsFiniteMgfWeight S μ) (hγ : γ ∈ Set.Ioc 0 (ε * (δ / 2) / (16 * C * S)))
    {sel : ℕ → (Fin n → ℝ) → E₀ → Fin n} (hsel : ∀ t, Measurable (Function.uncurry (sel t)))
    {p : ℕ → (Fin n → ℝ) → Fin n → ℝ} (hp : ∀ t x, IsProbVec (p t x))
    (hc1 : ∀ t x, IsCondC1 δ ε (p t x)) (hc2 : ∀ t x, IsCondC2 C (p t x))
    (hp_law : ∀ t x r, κ.real {e | binRank x (sel t x e) = r} = p t x r) (m : ℕ) :
    Integrable (fun ω ↦ coshPot γ (singleBallWeightedTraj sel m ω)) (iidMeasure (κ.prod μ)) ∧
      ∫ ω, coshPot γ (singleBallWeightedTraj sel m ω) ∂(iidMeasure (κ.prod μ)) ≤
        (16 * driftMainRealConst δ / δ) * (n : ℝ) := by
  obtain ⟨hgrid, hgt, _⟩ := isGridQuantile_gridQuantileOf hδ.2 hnδ; have hS := hμ.pos
  obtain ⟨hint, hexp⟩ := singleBallWeightedTraj_coshPot_le κ hgrid hε hC hμ ⟨hγ.1, hγ.2.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgt.le hε.1.le) (by positivity))⟩
    hsel hp (fun t x ↦ ((hc1 t x).to_gridQuantile (hp t x) hnδ).2.2) hc2 hp_law m
  refine ⟨hint, hexp.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n))⟩
  have hc_le : driftMainConst (gridQuantileOf n δ) ≤ driftMainRealConst δ := by
    rw [driftMainConst_def, driftMainRealConst_def]; gcongr
    exact driftKeyConst_gridQuantileOf_le hδ hnδ
  rw [div_le_div_iff₀ hgrid.pos hδ.1]; nlinarith [driftMainRealConst_pos δ]

end Helpers

/-! ### 2. The $(1 + \beta)$-Process, $d$-Choice, and Tail-Count Bounds (Section 6.1) -/

section OnePlusBetaAndDChoice

private lemma isCondC1_onePlusBeta_small {n : ℕ} (hn : 2 ≤ n) {β ε : ℝ} (hβ : β ∈ Set.Ioc 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (hp0 : onePlusBetaProbVec n β ⟨0, by omega⟩ ≤ (1 - ε) / (n : ℝ)) :
    IsCondC1 (1 / (n : ℝ)) ε (onePlusBetaProbVec n β) := by
  have hd0 := isCondD0_onePlusBetaProbVec (by omega : 0 < n) ⟨hβ.1.le, hβ.2⟩
  simpa only [Nat.cast_one] using isCondC1_of_isCondD0_of_isCondD1
    (isGridQuantile_iff.mpr ⟨1, le_rfl, by omega, by simp⟩) hd0
    ((isCondD1_iff_of_monotone_of_eq_div (n := n) (k₀ := 1) (ε := ε)
      hd0.monotone le_rfl (by omega)).mpr ⟨hε, hp0⟩)

private noncomputable def onePlusBetaExpConst : ℝ :=
  max (16 * driftMainConst (1 / 2))
    (max (24 * driftMainConst (1 / 3)) (64 * driftMainRealConst (1 / 4)))
private lemma one_le_onePlusBetaExpConst : 1 ≤ onePlusBetaExpConst :=
  (by linarith [four_le_driftMainConst (1 / 2)] : 1 ≤ 16 * driftMainConst (1 / 2)).trans
    (le_max_left _ _)
private lemma log_onePlusBetaExpConst_pos :
    0 < Real.log onePlusBetaExpConst / Real.log 2 + 3 := by
  have := Real.log_nonneg one_le_onePlusBetaExpConst; have := Real.log_pos one_lt_two; positivity

private lemma threeCase_coshPot_le {n : ℕ} (hn : 2 ≤ n) {E₀ : Type*} [MeasurableSpace E₀]
    (κ : Measure E₀) [IsProbabilityMeasure κ] {C S γ : ℝ} {μ : Measure ℝ}
    (hC : 1 ≤ C) (hμ : IsFiniteMgfWeight S μ) (hγ_pos : 0 < γ)
    {sel : (Fin n → ℝ) → E₀ → Fin n} (hsel : Measurable (Function.uncurry sel))
    {p : Fin n → ℝ} (hp : IsProbVec p) (hc2 : IsCondC2 C p)
    (hlaw : ∀ x r, κ.real {e | binRank x (sel x e) = r} = p r)
    (h23 : n ≤ 3 → ∃ ε ∈ Set.Ioo (0 : ℝ) 1, γ ≤ ε * (1 / n) / (16 * C * S) ∧ IsCondC1 (1 / n) ε p)
    (h4 : 4 ≤ n → ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      γ ≤ ε * (1 / 8) / (16 * C * S) ∧ IsCondC1 (1 / 4) ε p) (m : ℕ) :
    Integrable (fun ω ↦ coshPot γ (singleBallWeightedTraj (fun _ ↦ sel) m ω))
        (iidMeasure (κ.prod μ)) ∧
      ∫ ω, coshPot γ (singleBallWeightedTraj (fun _ ↦ sel) m ω) ∂(iidMeasure (κ.prod μ)) ≤
        onePlusBetaExpConst * (n : ℝ) := by
  by_cases hn3 : n ≤ 3
  · obtain ⟨ε, hε, hγ_le, hc1⟩ := h23 hn3
    obtain ⟨hint, hexp⟩ := singleBallWeightedTraj_coshPot_le κ (isGridQuantile_iff.mpr
      ⟨1, le_rfl, by omega, by simp⟩) hε hC hμ ⟨hγ_pos, hγ_le⟩ (fun _ ↦ hsel)
      (fun _ _ ↦ hp) (fun _ _ ↦ hc1) (fun _ _ ↦ hc2) (fun _ ↦ hlaw) m
    refine ⟨hint, hexp.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n))⟩
    rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl
    · exact le_of_eq_of_le (by push_cast; ring) (le_max_left _ _)
    · exact le_of_eq_of_le (by push_cast; ring) ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨ε, hε, hγ_le, hc1⟩ := h4 (by omega)
    have hn4 : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr (by omega)
    obtain ⟨hint, hexp⟩ := singleBallWeightedTraj_coshPot_le_of_isCondC1 κ (by norm_num)
      (by linarith) hε hC hμ ⟨hγ_pos, hγ_le.trans_eq (by ring)⟩ (fun _ ↦ hsel)
      (fun _ _ ↦ hp) (fun _ _ ↦ hc1) (fun _ _ ↦ hc2) (fun _ ↦ hlaw) m
    exact ⟨hint, hexp.trans (mul_le_mul_of_nonneg_right (le_of_eq_of_le (by ring)
      ((le_max_right _ _).trans (le_max_right _ _))) (Nat.cast_nonneg n))⟩

private lemma onePlusBeta_coshPot_le {n : ℕ} (hn : 2 ≤ n) {β S : ℝ} {μ : Measure ℝ}
    (hβ : β ∈ Set.Ioc 0 1) (hμ : IsFiniteMgfWeight S μ) (m : ℕ) :
    let P := iidMeasure ((((unifFinMeasure n (by omega)).prod
      (unifFinMeasure n (by omega))).prod (bernoulliRealMeasure β ⟨hβ.1.le, hβ.2⟩)).prod μ)
    Integrable (fun ω ↦ coshPot (β / (512 * S)) (onePlusBetaTraj n m ω)) P ∧
      ∫ ω, coshPot (β / (512 * S)) (onePlusBetaTraj n m ω) ∂P ≤ onePlusBetaExpConst * n := by
  have hS := hμ.pos; have : IsProbabilityMeasure (bernoulliRealMeasure β ⟨hβ.1.le, hβ.2⟩) :=
    instIsProbabilityMeasureBernoulliRealMeasure _ _
  have hsel : Measurable (Function.uncurry fun (x : Fin n → ℝ) (pb : (Fin n × Fin n) × Bool) ↦
      if pb.2 then chooseLighterHigherIndex x pb.1.1 pb.1.2 else pb.1.1) :=
    Measurable.ite (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)
      (measurable_chooseLighterHigherIndex.comp (measurable_fst.prodMk
        ((Measurable.of_discrete (f := fun pb : (Fin n × Fin n) × Bool ↦ pb.1)).comp
          measurable_snd)))
      ((Measurable.of_discrete (f := fun pb : (Fin n × Fin n) × Bool ↦ pb.1.1)).comp
        measurable_snd)
  rw [onePlusBetaTraj_def]
  refine threeCase_coshPot_le hn _ (by norm_num) hμ (div_pos hβ.1 (by positivity)) hsel
    (isCondD0_onePlusBetaProbVec (by omega) ⟨hβ.1.le, hβ.2⟩).isProbVec
    (isCondC2_onePlusBetaProbVec ⟨hβ.1.le, hβ.2⟩)
    (fun x r ↦ rankProb_onePlusBeta (by omega) ⟨hβ.1.le, hβ.2⟩ x r) (fun hn3 ↦ by
      have hε : β / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
      have : (n : ℝ) ≤ 3 := Nat.cast_le.mpr hn3
      refine ⟨β / 2, hε, (show (β / 2) * (1 / (n : ℝ)) / (16 * 2 * S) = β / (64 * n * S) by ring)
        ▸ div_le_div_of_nonneg_left hβ.1.le (by positivity) (by nlinarith),
        isCondC1_onePlusBeta_small hn hβ hε ?_⟩
      rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl <;>
        { rw [onePlusBetaProbVec_apply]; norm_num; linarith [hβ.1, hβ.2] })
    (fun _ ↦ ⟨β / 2, ⟨by linarith [hβ.1], by linarith [hβ.2]⟩, (div_le_div_iff₀ (by positivity)
      (by positivity)).mpr (by nlinarith [hβ.1, hS]), isCondC1_onePlusBetaProbVec (by omega) hβ⟩) m

/-- For any $n \ge 1$, $\beta \in (0, 1]$, and finite-MGF weight $\mu$ ($S \ge 1$),
`maxAbsNormLoad` of $(1 + \beta)$ at step $m$ is $O(S \log n / \beta)$ with probability
at least $1 - n^{-2}$. -/
theorem onePlusBeta_maxAbsNormLoad_le :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {n : ℕ} (hn : 1 ≤ n) {β S : ℝ} {μ : Measure ℝ}
      (hβ : β ∈ Set.Ioc 0 1), IsFiniteMgfWeight S μ → ∀ m : ℕ,
      1 - (n : ℝ)⁻¹ ^ 2 ≤ (iidMeasure ((((unifFinMeasure n hn).prod
        (unifFinMeasure n hn)).prod (bernoulliRealMeasure β ⟨hβ.1.le, hβ.2⟩)).prod μ)).real
        {ω | maxAbsNormLoad (onePlusBetaTraj n m ω) ≤ κ * S * Real.log (n : ℝ) / β} := by
  let c : ℝ := 512 * (Real.log onePlusBetaExpConst / Real.log 2 + 3)
  refine ⟨c, by linarith [log_onePlusBetaExpConst_pos], fun {n} hn {β S} {μ} hβ hμ m ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2; · simp
  · have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    have : IsProbabilityMeasure (bernoulliRealMeasure β ⟨hβ.1.le, hβ.2⟩) :=
      instIsProbabilityMeasureBernoulliRealMeasure _ _
    have hS := hμ.pos; obtain ⟨hint, hexp⟩ := onePlusBeta_coshPot_le hn2 hβ hμ m
    simpa only [show ((Real.log onePlusBetaExpConst / Real.log 2 + 3) / (β / (512 * S))) *
        Real.log (n : ℝ) = c * S * Real.log (n : ℝ) / β by
      dsimp [c]; field_simp [hS.ne', hβ.1.ne']] using
      measureReal_maxAbsNormLoad_le_of_coshPot_mul_n hn2 (div_pos hβ.1 (by positivity))
        one_le_onePlusBetaExpConst hint hexp

/-- For any $n \ge 1$, $d \ge 2$, and finite-MGF weight $\mu$ ($S \ge 1$), `maxAbsNormLoad` of
$d$-Choice at step $m$ is $O(S d \log n)$ with probability at least $1 - n^{-2}$. -/
theorem dChoice_maxAbsNormLoad_le :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) {S : ℝ} {μ : Measure ℝ},
      IsFiniteMgfWeight S μ → ∀ m : ℕ, 1 - (n : ℝ)⁻¹ ^ 2 ≤
        (iidMeasure ((Measure.pi fun _ : Fin d ↦ unifFinMeasure n hn).prod μ)).real
          {ω | maxAbsNormLoad (dChoiceTraj n (Nat.le_of_succ_le hd) m ω) ≤
            κ * S * (d : ℝ) * Real.log (n : ℝ)} := by
  let c : ℝ := 256 * (Real.log onePlusBetaExpConst / Real.log 2 + 3)
  refine ⟨c, by linarith [log_onePlusBetaExpConst_pos], fun {n d} hn hd {S} {μ} hμ m ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2; · simp
  · have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure; have hS := hμ.pos
    have hd_r : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    have hsel : Measurable (Function.uncurry fun (x : Fin n → ℝ) (cand : Fin d → Fin n) ↦
        chooseLighterDChoice (Nat.le_of_succ_le hd) x cand) := by
      simp_rw [Function.uncurry_def, chooseLighterDChoice_def]
      exact measurable_of_binRank_cases measurable_fst
        (g := fun σ (p : (Fin n → ℝ) × (Fin d → Fin n)) ↦
          σ.symm (univ.sup' ⟨⟨0, Nat.le_of_succ_le hd⟩, mem_univ _⟩ fun j ↦ σ (p.2 j)))
        fun σ ↦ (Measurable.of_discrete (f := fun cand : Fin d → Fin n ↦
          σ.symm (univ.sup' ⟨⟨0, Nat.le_of_succ_le hd⟩, mem_univ _⟩ fun j ↦ σ (cand j)))).comp
          measurable_snd
    have hp := isProbVec_dChoiceProbVec hn (Nat.le_of_succ_le hd)
    have hmaj2 : PrefixMajorizes (onePlusBetaProbVec n 1) (dChoiceProbVec n d) := by
      rw [onePlusBetaProbVec_one, ← dChoiceProbVec_two]
      exact prefixMajorizes_dChoiceProbVec hn (by omega : 1 ≤ 2) hd
    rw [dChoiceTraj_def]
    obtain ⟨hint, hexp⟩ := threeCase_coshPot_le hn2
      (Measure.pi fun _ : Fin d ↦ unifFinMeasure n hn) (by linarith) hμ
      (show 0 < 1 / (256 * (d : ℝ) * S) by positivity) hsel hp
      (isCondC2_dChoiceProbVec (by omega)) (fun x r ↦ rankProb_dChoice hn _ x r) (fun hn3 ↦ by
        have hε : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
        have : (n : ℝ) ≤ 3 := Nat.cast_le.mpr hn3; have hdS : 0 < (d : ℝ) * S := by positivity
        refine ⟨1 / 2, hε, (show (1 / 2 : ℝ) * (1 / n) / (16 * d * S) = 1 / (32 * n * d * S) by
          ring) ▸ div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith),
          IsCondC1.of_prefixMajorizes hp (isCondD0_onePlusBetaProbVec (by omega)
            ⟨zero_le_one, le_rfl⟩).isProbVec hmaj2
            (isCondC1_onePlusBeta_small hn2 ⟨zero_lt_one, le_rfl⟩ hε ?_)⟩
        rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl <;>
          { rw [onePlusBetaProbVec_apply]; norm_num })
      (fun _ ↦ ⟨1 / 2, by norm_num, (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        (by nlinarith [hd_r, hS]), isCondC1_dChoiceProbVec hn hd⟩) m
    simpa only [show ((Real.log onePlusBetaExpConst / Real.log 2 + 3) /
        (1 / (256 * (d : ℝ) * S))) * Real.log (n : ℝ) = c * S * (d : ℝ) * Real.log (n : ℝ) by
      dsimp [c]; field_simp [hS.ne', (by positivity : (d : ℝ) ≠ 0)]] using
      measureReal_maxAbsNormLoad_le_of_coshPot_mul_n hn2
        (show 0 < 1 / (256 * (d : ℝ) * S) by positivity) one_le_onePlusBetaExpConst hint hexp

private lemma onePlusBeta_card_setup {n : ℕ} (hn : 2 ≤ n) {β S : ℝ} {μ : Measure ℝ}
    (hβ : β ∈ Set.Ioc 0 1) (hμ : IsFiniteMgfWeight S μ) {η : ℝ} (hη : η ∈ Set.Ioo 0 1) (m : ℕ) :
    let P := iidMeasure ((((unifFinMeasure n (by omega)).prod
      (unifFinMeasure n (by omega))).prod (bernoulliRealMeasure β ⟨hβ.1.le, hβ.2⟩)).prod μ)
    0 ≤ β / (512 * S) ∧ 0 < (onePlusBetaExpConst / η) * n ∧
      onePlusBetaExpConst * n / ((onePlusBetaExpConst / η) * n) = η ∧
      Integrable (fun ω ↦ coshPot (β / (512 * S)) (onePlusBetaTraj n m ω)) P ∧
      ∫ ω, coshPot (β / (512 * S)) (onePlusBetaTraj n m ω) ∂P ≤ onePlusBetaExpConst * n := by
  have := hμ.pos; have := hβ.1; have hn0 : (0 : ℝ) < n := by positivity
  have := one_le_onePlusBetaExpConst; have := hη.1
  obtain ⟨hint, hexp⟩ := onePlusBeta_coshPot_le hn hβ hμ m
  exact ⟨by positivity, by positivity, by field_simp, hint, hexp⟩

/-- Tail-count upper bound on overloaded bins for the $(1 + \beta)$-process. -/
theorem onePlusBeta_card_overload_le :
    ∃ C₀ c₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ ∀ {n : ℕ} (hn : 2 ≤ n) {β S : ℝ} {μ : Measure ℝ}
      (hβ : β ∈ Set.Ioc 0 1), IsFiniteMgfWeight S μ → ∀ {η : ℝ}, η ∈ Set.Ioo 0 1 →
      ∀ (z : ℝ) (m : ℕ), 1 - η ≤ (iidMeasure ((((unifFinMeasure n (by omega)).prod
        (unifFinMeasure n (by omega))).prod (bernoulliRealMeasure β ⟨hβ.1.le, hβ.2⟩)).prod
        μ)).real {ω | ((univ.filter fun i : Fin n ↦ z ≤ normLoad (onePlusBetaTraj n m ω) i).card :
          ℝ) ≤ (C₀ / η) * (n : ℝ) * Real.exp (-(c₀ * β / S) * z)} := by
  refine ⟨onePlusBetaExpConst, 1 / 512, by linarith [one_le_onePlusBetaExpConst],
    by norm_num, fun {n} hn {β S} {μ} hβ hμ {η} hη z m ↦ ?_⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure (bernoulliRealMeasure β ⟨hβ.1.le, hβ.2⟩) :=
    instIsProbabilityMeasureBernoulliRealMeasure _ _
  obtain ⟨hγ, hB, hdiv, hint, hexp⟩ := onePlusBeta_card_setup hn hβ hμ hη m
  simpa only [hdiv, show -(β / (512 * S)) * z = -(1 / 512 * β / S) * z by ring] using
    measureReal_card_overload_le_of_integral_coshPot_le (z := z) hγ hB hint hexp

/-- Tail-count upper bound on underloaded bins for the $(1 + \beta)$-process. -/
theorem onePlusBeta_card_underload_le :
    ∃ C₀ c₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ ∀ {n : ℕ} (hn : 2 ≤ n) {β S : ℝ} {μ : Measure ℝ}
      (hβ : β ∈ Set.Ioc 0 1), IsFiniteMgfWeight S μ → ∀ {η : ℝ}, η ∈ Set.Ioo 0 1 →
      ∀ (z : ℝ) (m : ℕ), 1 - η ≤ (iidMeasure ((((unifFinMeasure n (by omega)).prod
        (unifFinMeasure n (by omega))).prod (bernoulliRealMeasure β ⟨hβ.1.le, hβ.2⟩)).prod
        μ)).real {ω | ((univ.filter fun i : Fin n ↦
          normLoad (onePlusBetaTraj n m ω) i ≤ -z).card : ℝ) ≤
          (C₀ / η) * (n : ℝ) * Real.exp (-(c₀ * β / S) * z)} := by
  refine ⟨onePlusBetaExpConst, 1 / 512, by linarith [one_le_onePlusBetaExpConst],
    by norm_num, fun {n} hn {β S} {μ} hβ hμ {η} hη z m ↦ ?_⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure (bernoulliRealMeasure β ⟨hβ.1.le, hβ.2⟩) :=
    instIsProbabilityMeasureBernoulliRealMeasure _ _
  obtain ⟨hγ, hB, hdiv, hint, hexp⟩ := onePlusBeta_card_setup hn hβ hμ hη m
  simpa only [hdiv, show -(β / (512 * S)) * z = -(1 / 512 * β / S) * z by ring] using
    measureReal_card_underload_le_of_integral_coshPot_le (z := z) hγ hB hint hexp

end OnePlusBetaAndDChoice

/-! ### 3. Graphical Balanced Allocation with Weights (Section 6.2) -/

section GraphicalApplications

/-- Positive graph conductance implies $n \ge 2$ and $d \ge 1$. -/
theorem two_le_and_one_le_of_graphConductance_pos {n d : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hφ : 0 < graphConductance G d) : 2 ≤ n ∧ 1 ≤ d := by
  by_contra h; rw [graphConductance_def, dite_eq_right h] at hφ; exact lt_irrefl 0 hφ

/-- For any $d$-regular graph $G$ on `Fin n` with $\phi(G) > 0$ and finite-MGF weight $\mu$
($S \ge 1$), `maxAbsNormLoad` of $\mathrm{Graphical}(G)$ is $O(S \log n / \phi(G))$ with
probability at least $1 - n^{-2}$. -/
theorem graphical_maxAbsNormLoad_le :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
      (hreg : G.IsRegularOfDegree d) (hφ : 0 < graphConductance G d) {S : ℝ} {μ : Measure ℝ},
      IsFiniteMgfWeight S μ → ∀ m : ℕ,
      let h := two_le_and_one_le_of_graphConductance_pos hφ
      let hne := interedges_univ_nonempty_of_isRegularOfDegree (by have := h.1; omega) h.2 hreg
      1 - (n : ℝ)⁻¹ ^ 2 ≤ (iidMeasure ((unifEdgeMeasure G hne).prod μ)).real
        {ω | maxAbsNormLoad (graphicalTraj G m ω) ≤
          κ * S * Real.log (n : ℝ) / graphConductance G d} := by
  let A : ℝ := 32 * driftMainRealConst (1 / 2); let c : ℝ := 256 * (Real.log A / Real.log 2 + 3)
  have hA1 : 1 ≤ A := by dsimp [A]; linarith [four_le_driftMainRealConst (1 / 2)]
  refine ⟨c, by have := Real.log_nonneg hA1; have := Real.log_pos one_lt_two; positivity,
    fun {n d} {G} _ hreg hφ {S} {μ} hμ m ↦ ?_⟩; intro h hne
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let φ := graphConductance G d; let ε := min φ (1 / 2); have hS := hμ.pos; let γ := ε / (128 * S)
  have hε : ε ∈ Set.Ioo 0 1 :=
    ⟨lt_min hφ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hγ : 0 < γ := div_pos hε.1 (by positivity)
  have hsel : Measurable (Function.uncurry fun (x : Fin n → ℝ)
      (e : {p : Fin n × Fin n // G.Adj p.1 p.2}) ↦ chooseLighterHigherIndex x e.1.1 e.1.2) :=
    measurable_chooseLighterHigherIndex.comp (measurable_fst.prodMk ((Measurable.of_discrete
      (f := fun e : {p : Fin n × Fin n // G.Adj p.1 p.2} ↦ (e.1.1, e.1.2))).comp measurable_snd))
  obtain ⟨hint, hexp⟩ := singleBallWeightedTraj_coshPot_le_of_isCondC1 (unifEdgeMeasure G hne)
    (by norm_num) (by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr h.1; linarith) hε
    (by norm_num : (1 : ℝ) ≤ 2) hμ ⟨hγ, le_of_eq (by dsimp [γ]; ring)⟩ (fun _ ↦ hsel)
    (fun _ x ↦ isProbVec_graphicalProbVec h.1 h.2 hreg x)
    (fun _ x ↦ isCondC1_graphicalProbVec_min h.1 h.2 hreg hφ x)
    (fun _ x ↦ isCondC2_graphicalProbVec hreg x) (fun _ x r ↦ rankProb_graphical G hne x r) m
  rw [← graphicalTraj_def] at hint hexp
  refine (measureReal_maxAbsNormLoad_le_of_coshPot_mul_n h.1 hγ hA1 hint
    (hexp.trans_eq (by dsimp [A]; ring))).trans (measureReal_mono fun ω hω ↦ ?_)
  have hinv : 1 / γ ≤ 256 * S / φ := by
    dsimp [γ]; rw [one_div_div, div_le_div_iff₀ hε.1 hφ]
    have hφ_le : φ / 2 ≤ ε := le_min (by linarith) (by linarith [graphConductance_le_one hreg])
    linarith [mul_le_mul_of_nonneg_left hφ_le (by positivity : 0 ≤ 256 * S)]
  have hfac : 0 ≤ (Real.log A / Real.log 2 + 3) * Real.log (n : ℝ) := by
    have := Real.log_nonneg hA1; have := Real.log_pos one_lt_two
    have := Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ n)); positivity
  exact (hω.trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left hinv hfac).trans_eq (by dsimp [c]; ring))

/-- Concrete complete-graph expander witness with unit-rate exponential weights `expMeasure 1`. -/
theorem graphical_top_expMeasure_maxAbsNormLoad_le :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {n : ℕ} (hn : 2 ≤ n) (m : ℕ),
      let hne := interedges_univ_nonempty_of_isRegularOfDegree (by omega)
        (by omega : 1 ≤ n - 1) (isRegularOfDegree_top n)
      1 - (n : ℝ)⁻¹ ^ 2 ≤
        (iidMeasure ((unifEdgeMeasure (⊤ : SimpleGraph (Fin n)) hne).prod (expMeasure 1))).real
          {ω | maxAbsNormLoad (graphicalTraj (⊤ : SimpleGraph (Fin n)) m ω) ≤
            κ * Real.log (n : ℝ)} := by
  obtain ⟨κ₀, hκ₀, hmain⟩ := graphical_maxAbsNormLoad_le; let S := finiteMgfParam (1 / 2) 2
  have hμ := isFiniteMgfZeta_expMeasure_one.isFiniteMgfWeight_finiteMgfParam
  refine ⟨2 * κ₀ * S, by have := hμ.pos; positivity, fun {n} hn m ↦ ?_⟩; intro hne
  have : IsProbabilityMeasure (expMeasure 1) := hμ.isProbabilityMeasure
  have hφ_pos : 0 < graphConductance (⊤ : SimpleGraph (Fin n)) (n - 1) :=
    lt_trans (by norm_num) (one_half_lt_graphConductance_top hn)
  refine (hmain (isRegularOfDegree_top n) hφ_pos hμ m).trans (measureReal_mono fun ω hω ↦ ?_)
  have : 0 ≤ κ₀ * S * Real.log (n : ℝ) := by
    have := hμ.pos; have := Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ n)); positivity
  exact hω.trans ((div_le_iff₀ hφ_pos).mpr (by nlinarith [one_half_lt_graphConductance_top hn]))

end GraphicalApplications

/-! ### 4. The $\mathrm{Quantile}(\delta)$ Process (Section 6.3) -/

section QuantileProcess

private lemma prefixSum_eq_add_filter_mid {n k k₁ : ℕ} (hk : k ≤ k₁) (hk₁ : k₁ ≤ n)
    (f : Fin n → ℝ) :
    let mid := univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < k₁
    prefixSum k₁ f = prefixSum k f + ∑ i ∈ mid, f i ∧ mid.card = k₁ - k := by
  intro mid
  have hpart : (univ.filter fun i : Fin n ↦ i.1 < k₁) =
      (univ.filter fun i : Fin n ↦ i.1 < k) ∪ mid := by
    ext i; simp only [mid, mem_union, mem_filter, mem_univ, true_and]; omega
  have hdisj : Disjoint (univ.filter fun i : Fin n ↦ i.1 < k) mid :=
    disjoint_filter.mpr fun _ _ _ (_ : k ≤ _ ∧ _) ↦ by omega
  have hu := card_filter_val_lt (n := n) hk₁
  rw [hpart, card_union_of_disjoint hdisj, card_filter_val_lt (hk.trans hk₁)] at hu
  exact ⟨by rw [prefixSum_def, hpart, sum_union hdisj, ← prefixSum_def], by omega⟩

private lemma prefixSum_mono_avg_le {n k k₁ : ℕ} {p : Fin n → ℝ} (hmono : Monotone p)
    (hk : k ≤ k₁) (hk₁ : k₁ ≤ n) : (k₁ : ℝ) * prefixSum k p ≤ (k : ℝ) * prefixSum k₁ p := by
  rcases Nat.eq_zero_or_pos k with rfl | _; · simp [prefixSum_zero]
  rcases eq_or_lt_of_le hk with rfl | hk_lt; · exact le_rfl
  have hkn : k < n := lt_of_lt_of_le hk_lt hk₁
  obtain ⟨hsplit, hcard⟩ := prefixSum_eq_add_filter_mid hk hk₁ p
  have hl : prefixSum k p ≤ (k : ℝ) * p ⟨k, hkn⟩ := (prefixSum_def k p).symm ▸
    ((sum_le_sum fun _ hi ↦ hmono (Fin.le_def.mpr (mem_filter.mp hi).2.le)).trans_eq
      (by rw [sum_const, card_filter_val_lt hkn.le, nsmul_eq_mul]))
  have hr : ((k₁ - k : ℕ) : ℝ) * p ⟨k, hkn⟩ ≤ ∑ i ∈ univ.filter (fun i : Fin n ↦
      k ≤ i.1 ∧ i.1 < k₁), p i := (by rw [sum_const, hcard, nsmul_eq_mul] :
    ((k₁ - k : ℕ) : ℝ) * p ⟨k, hkn⟩ = ∑ _i ∈ _, p ⟨k, hkn⟩).trans_le
    (sum_le_sum fun _ hi ↦ hmono (Fin.le_def.mpr (mem_filter.mp hi).2.1))
  rw [hsplit, show (k₁ : ℝ) = k + ((k₁ - k : ℕ) : ℝ) by
    exact_mod_cast (show k₁ = k + (k₁ - k) by omega)]
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (k₁ - k)),
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) k)]

/-- For $n \ge 6$ and $1 / n \le \delta \le 1 / 3$, `quantileProbVec n δ` satisfies Condition
$\mathcal{C}_1$ at $\tilde{\delta} = \lfloor n / 3 \rfloor / n \in [1/6, 1/3]$ with
$\varepsilon = \delta$. -/
theorem quantileProbVec_isCondC1_third {n : ℕ} (hn : 6 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 (1 / 3))
    (hnδ : 1 / (n : ℝ) ≤ δ) :
    IsCondC1 (((n / 3 : ℕ) : ℝ) / (n : ℝ)) δ (quantileProbVec n δ) := by
  let k₁ : ℕ := n / 3; have hk₁_lt : k₁ < n := (by dsimp [k₁]; omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hδ_lt1 : δ < 1 := by linarith [hδ.2]
  have hgrid₁ : IsGridQuantile n ((k₁ : ℝ) / n) :=
    isGridQuantile_iff.mpr ⟨k₁, by dsimp [k₁]; omega, hk₁_lt, rfl⟩
  have h3k₁ : (3 : ℝ) * k₁ ≤ n := by exact_mod_cast (show 3 * k₁ ≤ n by dsimp [k₁]; omega)
  have hδ₁_le : (k₁ : ℝ) / n ≤ 1 / 3 := by rw [div_le_iff₀ hn_pos]; linarith
  obtain ⟨_, hgt_n, _⟩ := isGridQuantile_gridQuantileOf hδ_lt1 ((div_le_iff₀' hn_pos).mp hnδ)
  let k₀ := Nat.floor ((n : ℝ) * δ); let δ_n := gridQuantileOf n δ
  have hk₀_le_k₁ : k₀ ≤ k₁ := by
    by_contra hgt; push Not at hgt; have := Nat.floor_le (mul_nonneg hn_pos.le hδ.1.le)
    have : (n : ℝ) < 3 * ((k₁ + 1 : ℕ) : ℝ) :=
      by exact_mod_cast (show n < 3 * (k₁ + 1) by dsimp [k₁]; omega)
    nlinarith [hδ.2, hn_pos, (Nat.cast_le.mpr hgt : ((k₁ + 1 : ℕ) : ℝ) ≤ k₀)]
  have hd0 := isCondD0_quantileProbVec (n := n) (by omega) ⟨hδ.1.le, hδ_lt1.le⟩
  have hcond_iff : ∀ i : Fin n, ((i.1 + 1 : ℝ) ≤ (n : ℝ) * δ ↔ i.1 < k₀) := fun i ↦
    ⟨fun h ↦ by have := Nat.le_floor (by exact_mod_cast h); omega,
      fun h ↦ (by exact_mod_cast Nat.succ_le_of_lt h : (i.1 + 1 : ℝ) ≤ k₀).trans
        (Nat.floor_le (mul_nonneg hn_pos.le hδ.1.le))⟩
  have hk₁_pref :
      prefixSum k₁ (quantileProbVec n δ) = (k₁ : ℝ) / n - (1 - (k₁ : ℝ) / n) * δ_n := by
    obtain ⟨hsplit, hcard⟩ := prefixSum_eq_add_filter_mid hk₀_le_k₁ hk₁_lt.le (quantileProbVec n δ)
    rw [hsplit, prefixSum_def, (sum_congr rfl fun i hi ↦ by
        rw [quantileProbVec_apply, ite_eq_left ((hcond_iff i).mpr (mem_filter.mp hi).2)]).trans
        (by rw [sum_const, card_filter_val_lt (hk₀_le_k₁.trans hk₁_lt.le), nsmul_eq_mul]),
      (sum_congr rfl fun i hi ↦ by rw [quantileProbVec_apply, ite_eq_right
        (by rw [hcond_iff]; exact not_lt.mpr (mem_filter.mp hi).2.1)]).trans
        (by rw [sum_const, hcard, nsmul_eq_mul]), Nat.cast_sub hk₀_le_k₁]
    simp only [δ_n, gridQuantileOf_def]; field_simp [hn_pos.ne']; ring
  have hmul₁ : (n : ℝ) * ((k₁ : ℝ) / n) = k₁ := mul_div_cancel₀ _ hn_pos.ne'
  refine isCondC1_iff.mpr ⟨hgrid₁.mem_Ioo, ⟨hδ.1, hδ_lt1⟩, fun k _ hkle ↦ ?_, fun m hm1 _ ↦ ?_⟩
  · rw [hmul₁] at hkle
    have havg := prefixSum_mono_avg_le hd0.monotone (by exact_mod_cast hkle : k ≤ k₁) hk₁_lt.le
    have hpref : prefixSum k₁ (quantileProbVec n δ) ≤ (1 - δ) * ((k₁ : ℝ) / n) := by
      rw [hk₁_pref]; nlinarith [hδ.1, hδ₁_le, hgt_n]
    have hk₁_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr (by dsimp [k₁]; omega)
    nlinarith [havg.trans (mul_le_mul_of_nonneg_left hpref (Nat.cast_nonneg k)),
      show (k₁ : ℝ) * ((1 - δ) * k / n) = (k : ℝ) * ((1 - δ) * ((k₁ : ℝ) / n)) by ring]
  · rw [hmul₁] at hm1; have hkm : k₁ ≤ m := (by exact_mod_cast hm1)
    rw [(suffixSum_def m _).trans ((sum_congr rfl fun i hi ↦ by rw [quantileProbVec_apply,
      ite_eq_right (by rw [hcond_iff]; have := (mem_filter.mp hi).2; omega)]).trans
      (by rw [sum_const, card_filter_val_ge n m, nsmul_eq_mul]))]
    have hratio : (k₁ : ℝ) / n / (1 - (k₁ : ℝ) / n) ≤ 1 / 2 :=
      (div_le_iff₀ (sub_pos.mpr hgrid₁.lt_one)).mpr (by linarith)
    have hcoef : 1 + δ * ((k₁ : ℝ) / n) / (1 - (k₁ : ℝ) / n) ≤ 1 + δ_n := by
      rw [mul_div_assoc]; nlinarith [mul_le_mul_of_nonneg_left hratio hδ.1.le, hgt_n]
    exact ((mul_le_mul_of_nonneg_right hcoef (div_nonneg (Nat.cast_nonneg (n - m))
      hn_pos.le)).trans_eq (by ring)).trans_eq' (by ring)

private lemma quantile_exists_grid_floor_one {n : ℕ} (hn2 : 2 ≤ n) (hn5 : n ≤ 5) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) (hnδ_mul : 1 ≤ (n : ℝ) * δ) (hlt2 : (n : ℝ) * δ < 2) :
    ∃ δ' ε' : ℝ, IsGridQuantile n δ' ∧ δ' ∈ Set.Icc (1 / 6 : ℝ) (2 / 3) ∧
      ε' ∈ Set.Ioo 0 1 ∧ min δ (1 - δ) ≤ ε' ∧ IsCondC1 δ' ε' (quantileProbVec n δ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk0 : Nat.floor ((n : ℝ) * δ) = 1 := le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr (by norm_num; exact hlt2)))
    (Nat.le_floor (by simpa using hnδ_mul))
  have hgrid : IsGridQuantile n ((1 : ℝ) / n) :=
    isGridQuantile_iff.mpr ⟨1, le_rfl, by omega, by simp⟩
  have hinv_ge : (1 / 6 : ℝ) ≤ 1 / n := (div_le_div_iff₀ (by norm_num) hn_pos).mpr
    (by linarith [show (n : ℝ) ≤ 6 by exact_mod_cast (by omega : n ≤ 6)])
  have hinv_le : (1 : ℝ) / n ≤ 1 / 2 := (div_le_div_iff₀ hn_pos (by norm_num)).mpr
    (by linarith [show (2 : ℝ) ≤ n from Nat.cast_le.mpr hn2])
  have hmin : min δ (1 - δ) ≤ 1 / 2 :=
    if h : δ ≤ 1 / 2 then (min_le_left _ _).trans h else (min_le_right _ _).trans (by linarith)
  refine ⟨1 / n, 1 - 1 / n, hgrid, ⟨hinv_ge, by linarith⟩, hgrid.one_sub.mem_Ioo,
    hmin.trans (by linarith), ?_⟩
  rw [quantileProbVec_eq_gridQuantileOf (by omega) hδ.1.le, gridQuantileOf_def, hk0, Nat.cast_one]
  exact isCondC1_quantileProbVec hgrid

private lemma quantile_exists_grid_isCondC1 {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hnδ : 1 / (n : ℝ) ≤ δ) :
    ∃ δ' ε' : ℝ, IsGridQuantile n δ' ∧ δ' ∈ Set.Icc (1 / 6 : ℝ) (2 / 3) ∧
      ε' ∈ Set.Ioo 0 1 ∧ min δ (1 - δ) ≤ ε' ∧ IsCondC1 δ' ε' (quantileProbVec n δ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnδ_mul : 1 ≤ (n : ℝ) * δ := (div_le_iff₀' hn_pos).mp hnδ
  obtain ⟨hgrid_n, _, hle_n⟩ := isGridQuantile_gridQuantileOf hδ.2 hnδ_mul
  let k₀ := Nat.floor ((n : ℝ) * δ)
  have hn6k : ∀ c : ℕ, c ≤ 3 → (n : ℝ) < (c : ℝ) * (k₀ + 1) → 1 / 6 ≤ gridQuantileOf n δ := by
    intro c hc hlt; rw [gridQuantileOf_def, le_div_iff₀ hn_pos]
    have : n < c * (k₀ + 1) := by exact_mod_cast hlt
    have hk01 : 1 ≤ k₀ := Nat.le_floor (by simpa using hnδ_mul)
    linarith [show (n : ℝ) ≤ 6 * k₀ by exact_mod_cast (by nlinarith : n ≤ 6 * k₀)]
  have hself : 1 / 6 ≤ gridQuantileOf n δ → gridQuantileOf n δ ≤ 2 / 3 →
      min δ (1 - δ) ≤ 1 - gridQuantileOf n δ →
      ∃ δ' ε' : ℝ, IsGridQuantile n δ' ∧ δ' ∈ Set.Icc (1 / 6 : ℝ) (2 / 3) ∧
        ε' ∈ Set.Ioo 0 1 ∧ min δ (1 - δ) ≤ ε' ∧ IsCondC1 δ' ε' (quantileProbVec n δ) :=
    fun hg1 hg2 hm ↦ ⟨gridQuantileOf n δ, 1 - gridQuantileOf n δ, hgrid_n, ⟨hg1, hg2⟩,
      hgrid_n.one_sub.mem_Ioo, hm,
      (quantileProbVec_eq_gridQuantileOf (by omega : 0 < n) hδ.1.le).symm ▸
        isCondC1_quantileProbVec hgrid_n⟩
  have hk₁_info : ∀ (hn3 : 3 ≤ n), IsGridQuantile n (((n / 3 : ℕ) : ℝ) / n) ∧ 1 ≤ n / 3 ∧
      n / 3 < n ∧ (1 / 6 : ℝ) ≤ ((n / 3 : ℕ) : ℝ) / n ∧ ((n / 3 : ℕ) : ℝ) / n ≤ 1 / 3 ∧
      (3 : ℝ) * (n / 3 : ℕ) ≤ n := fun hn3 ↦ by
    have h6 : (n : ℝ) ≤ 6 * (n / 3 : ℕ) := by exact_mod_cast (show n ≤ 6 * (n / 3) by omega)
    have h3 : (3 : ℝ) * (n / 3 : ℕ) ≤ n := by exact_mod_cast (show 3 * (n / 3) ≤ n by omega)
    exact ⟨isGridQuantile_iff.mpr ⟨n / 3, by omega, by omega, rfl⟩, by omega, by omega,
      (le_div_iff₀ hn_pos).mpr (by linarith), (div_le_iff₀ hn_pos).mpr (by linarith), h3⟩
  by_cases hhalf : δ ≤ 1 / 2
  · by_cases hthird : δ ≤ 1 / 3
    · by_cases hn6 : 6 ≤ n
      · obtain ⟨hg1, _, _, hlo, hhi, _⟩ := hk₁_info (by omega)
        exact ⟨_, δ, hg1, ⟨hlo, hhi.trans (by norm_num)⟩, hδ, min_le_left _ _,
          quantileProbVec_isCondC1_third hn6 ⟨hδ.1, hthird⟩ hnδ⟩
      · have hn5 : (n : ℝ) ≤ 5 := by exact_mod_cast (show n ≤ 5 by omega)
        exact quantile_exists_grid_floor_one hn (by omega) hδ hnδ_mul (by nlinarith)
    · exact hself (hn6k 3 le_rfl (by push_cast; nlinarith [Nat.lt_floor_add_one ((n : ℝ) * δ)]))
        (by linarith) ((min_le_left _ _).trans (by linarith))
  · by_cases htwothird : δ ≤ 2 / 3
    · exact hself (hn6k 2 (by omega)
        (by push_cast; nlinarith [Nat.lt_floor_add_one ((n : ℝ) * δ)]))
        (by linarith) ((min_le_right _ _).trans (by linarith))
    · rcases eq_or_lt_of_le hn with rfl | hn3
      · exact quantile_exists_grid_floor_one le_rfl (by omega) hδ hnδ_mul
          (by push_cast; linarith [hδ.2])
      · obtain ⟨hg1, hk1, hlt, hlo, hhi, h3⟩ := hk₁_info hn3
        have hd0 := isCondD0_quantileProbVec (n := n) (by omega) ⟨hδ.1.le, hδ.2.le⟩
        have hp_le : quantileProbVec n δ ⟨n / 3 - 1, by omega⟩ ≤ (1 - (1 - δ)) / n := by
          have hidx : ((⟨n / 3 - 1, by omega⟩ : Fin n).1 + 1 : ℝ) ≤ (n : ℝ) * δ := by
            change ((n / 3 - 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) * δ
            rw [← Nat.cast_add_one, Nat.sub_add_cancel hk1]; nlinarith
          rw [quantileProbVec_apply, ite_eq_left hidx]
          exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
        exact ⟨_, 1 - δ, hg1, ⟨hlo, hhi.trans (by norm_num)⟩, ⟨by linarith [hδ.2],
          by linarith [hδ.1]⟩, min_le_right _ _, isCondC1_of_isCondD0_of_isCondD1 hg1 hd0
            ((isCondD1_iff_of_monotone_of_eq_div (ε := 1 - δ) hd0.monotone hk1 hlt).mpr
              ⟨⟨by linarith [hδ.2], by linarith [hδ.1]⟩, hp_le⟩)⟩

private lemma quantile_maxAbsNormLoad_le_min :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {n : ℕ} (hn : 2 ≤ n) {δ S : ℝ} {μ : Measure ℝ},
      δ ∈ Set.Ioo 0 1 → 1 / (n : ℝ) ≤ δ → IsFiniteMgfWeight S μ → ∀ m : ℕ,
      1 - (n : ℝ)⁻¹ ^ 2 ≤ (iidMeasure
        (((unifFinMeasure n (by omega)).prod (unifFinMeasure n (by omega))).prod μ)).real
        {ω | maxAbsNormLoad (quantileTraj n δ m ω) ≤
          κ * S * Real.log (n : ℝ) / min δ (1 - δ)} := by
  let A : ℝ := 48 * (24 * Real.exp 9); let c : ℝ := 192 * (Real.log A / Real.log 2 + 3)
  have hA1 : 1 ≤ A := (by dsimp [A]; linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 9)])
  refine ⟨c, by have := Real.log_nonneg hA1; have := Real.log_pos one_lt_two; positivity,
    fun {n} hn {δ S} {μ} hδ hnδ hμ m ↦ ?_⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨δ', ε', hgrid', hδ'_mem, hε'_mem, hmin_le, hc1'⟩ :=
    quantile_exists_grid_isCondC1 hn hδ hnδ
  have hS := hμ.pos; let γ := min δ (1 - δ) / (192 * S)
  have hmin_pos := lt_min hδ.1 (sub_pos.mpr hδ.2)
  have hγ_pos : 0 < γ := div_pos hmin_pos (by positivity)
  have hγ_mem : γ ∈ Set.Ioc 0 (ε' * δ' / (16 * 2 * S)) := ⟨hγ_pos, by
    dsimp [γ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hS, mul_le_mul hmin_le hδ'_mem.1 (by norm_num) hε'_mem.1.le]⟩
  have hsel : Measurable (Function.uncurry fun (x : Fin n → ℝ) (p : Fin n × Fin n) ↦
      if (n : ℝ) * δ < ((binRank x p.1).1 + 1 : ℝ) then p.1 else p.2) :=
    Measurable.ite (measurableSet_lt measurable_const ((Measurable.of_discrete
      (f := fun q : Fin n ↦ (q.1 + 1 : ℝ))).comp (measurable_of_binRank_cases measurable_fst
        (g := fun σ (p : (Fin n → ℝ) × Fin n × Fin n) ↦ σ p.2.1)
        fun σ ↦ (Measurable.of_discrete (f := σ)).comp (measurable_fst.comp measurable_snd))))
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  obtain ⟨hint, hexp⟩ := singleBallWeightedTraj_coshPot_le
    ((unifFinMeasure n (by omega)).prod (unifFinMeasure n (by omega))) hgrid' hε'_mem
    (by norm_num : (1 : ℝ) ≤ 2) hμ hγ_mem (fun _ ↦ hsel)
    (fun _ _ ↦ (isCondD0_quantileProbVec (by omega) ⟨hδ.1.le, hδ.2.le⟩).isProbVec)
    (fun _ _ ↦ hc1') (fun _ _ ↦ isCondC2_quantileProbVec ⟨hδ.1.le, hδ.2.le⟩)
    (fun _ x r ↦ rankProb_quantile (by omega) ⟨hδ.1.le, hδ.2.le⟩ x r) m
  rw [← quantileTraj_def] at hint hexp
  have hexp' : ∫ ω, coshPot γ (quantileTraj n δ m ω) ∂(iidMeasure
      (((unifFinMeasure n (by omega)).prod (unifFinMeasure n (by omega))).prod μ)) ≤ A * n := by
    refine hexp.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n))
    have harg_le : 1 / (2 * δ' * (1 - δ')) ≤ 9 := (div_le_iff₀
      (by nlinarith [hδ'_mem.1, hδ'_mem.2])).mpr (by nlinarith [hδ'_mem.1, hδ'_mem.2])
    have hkey_le : driftKeyConst δ' ≤ 12 * Real.exp 9 :=
      (driftKeyConst_def _ ▸ (div_le_iff₀ (by linarith [hδ'_mem.2])).mpr
        (by nlinarith [hδ'_mem.2, Real.exp_le_exp.mpr harg_le, Real.exp_pos 9]))
    have : driftMainConst δ' ≤ 24 * Real.exp 9 := driftMainConst_def _ ▸ by
      linarith [max_le (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 9)] :
        (2 : ℝ) ≤ 12 * Real.exp 9) hkey_le]
    rw [div_le_iff₀ hgrid'.pos]; nlinarith [hδ'_mem.1, show A = 48 * (24 * Real.exp 9) from rfl]
  simpa only [show ((Real.log A / Real.log 2 + 3) / γ) * Real.log (n : ℝ) =
      c * S * Real.log (n : ℝ) / min δ (1 - δ) by
    dsimp [c, γ]; field_simp [hS.ne', hmin_pos.ne']] using
    measureReal_maxAbsNormLoad_le_of_coshPot_mul_n hn hγ_pos hA1 hint hexp'

/-- For $n \ge 1$, $\delta \in [1 / n, 1 / 2]$, and finite-MGF weight $\mu$ ($S \ge 1$),
`maxAbsNormLoad` of $\mathrm{Quantile}(\delta)$ is $O(S \log n / \delta)$ with probability
at least $1 - n^{-2}$. -/
theorem quantile_maxAbsNormLoad_le_of_le_half :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {n : ℕ} (hn : 1 ≤ n) {δ S : ℝ} {μ : Measure ℝ},
      δ ∈ Set.Ioo 0 1 → 1 / (n : ℝ) ≤ δ → δ ≤ 1 / 2 → IsFiniteMgfWeight S μ → ∀ m : ℕ,
      1 - (n : ℝ)⁻¹ ^ 2 ≤ (iidMeasure
        (((unifFinMeasure n hn).prod (unifFinMeasure n hn)).prod μ)).real
        {ω | maxAbsNormLoad (quantileTraj n δ m ω) ≤ κ * S * Real.log (n : ℝ) / δ} := by
  obtain ⟨κ, hκ, hmain⟩ := quantile_maxAbsNormLoad_le_min
  refine ⟨κ, hκ, fun {n} hn {δ S} {μ} hδ hnδ hhalf hμ m ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2; · simp
  · simpa only [min_eq_left (by linarith : δ ≤ 1 - δ)] using hmain hn2 hδ hnδ hμ m

/-- For $n \ge 1$, $\delta \in (1 / 2, 1)$, and finite-MGF weight $\mu$ ($S \ge 1$),
`maxAbsNormLoad` of $\mathrm{Quantile}(\delta)$ is $O(S \log n / (1 - \delta))$ with
probability at least $1 - n^{-2}$. -/
theorem quantile_maxAbsNormLoad_le_of_half_lt :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {n : ℕ} (hn : 1 ≤ n) {δ S : ℝ} {μ : Measure ℝ},
      δ ∈ Set.Ioo (1 / 2) 1 → IsFiniteMgfWeight S μ → ∀ m : ℕ,
      1 - (n : ℝ)⁻¹ ^ 2 ≤ (iidMeasure
        (((unifFinMeasure n hn).prod (unifFinMeasure n hn)).prod μ)).real
        {ω | maxAbsNormLoad (quantileTraj n δ m ω) ≤ κ * S * Real.log (n : ℝ) / (1 - δ)} := by
  obtain ⟨κ, hκ, hmain⟩ := quantile_maxAbsNormLoad_le_min
  refine ⟨κ, hκ, fun {n} hn {δ S} {μ} hδ hμ m ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2; · simp
  · have hnδ : 1 / (n : ℝ) ≤ δ := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2
      linarith [one_div_le_one_div_of_le zero_lt_two this, hδ.1]
    simpa only [min_eq_right (by linarith [hδ.1] : 1 - δ ≤ δ)] using
      hmain hn2 ⟨by linarith [hδ.1], hδ.2⟩ hnδ hμ m

/-- Combined upper bound for $\mathrm{Quantile}(\delta)$ across all $\delta \in [1 / n, 1)$ with
a single universal constant $\kappa > 0$. -/
theorem quantile_maxAbsNormLoad_le :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {n : ℕ} (hn : 1 ≤ n) {δ S : ℝ} {μ : Measure ℝ},
      δ ∈ Set.Ioo 0 1 → 1 / (n : ℝ) ≤ δ → IsFiniteMgfWeight S μ → ∀ m : ℕ,
      1 - (n : ℝ)⁻¹ ^ 2 ≤ (iidMeasure
        (((unifFinMeasure n hn).prod (unifFinMeasure n hn)).prod μ)).real
        {ω | maxAbsNormLoad (quantileTraj n δ m ω) ≤
          if δ ≤ 1 / 2 then κ * S * Real.log (n : ℝ) / δ
          else κ * S * Real.log (n : ℝ) / (1 - δ)} := by
  obtain ⟨κ, hκ, hmain⟩ := quantile_maxAbsNormLoad_le_min
  refine ⟨κ, hκ, fun {n} hn {δ S} {μ} hδ hnδ hμ m ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2; · simp
  · by_cases hhalf : δ ≤ 1 / 2
    · simpa only [ite_eq_left hhalf, min_eq_left (by linarith : δ ≤ 1 - δ)] using
        hmain hn2 hδ hnδ hμ m
    · simpa only [ite_eq_right hhalf, min_eq_right (by linarith : 1 - δ ≤ δ)] using
        hmain hn2 hδ hnδ hμ m

end QuantileProcess

/-! ### 5. `TwinningWithQuantile` and `QuantileWithPenalty` (Sections 6.4–6.5) -/

section BoundedStepQuantile

private noncomputable def boundedQuantileConst (δ : ℝ) : ℝ :=
  (Real.log (16 * driftMainRealConst δ / δ) / Real.log 2 + 3) / ((1 - δ) * (δ / 2) / 40)
private lemma boundedQuantileConst_pos {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    0 < boundedQuantileConst δ := by
  have hA1 : 1 ≤ 16 * driftMainRealConst δ / δ :=
    (le_div_iff₀ hδ.1).mpr (by linarith [four_le_driftMainRealConst δ, hδ.2])
  have := Real.log_nonneg hA1; have := Real.log_pos one_lt_two; have := hδ.1; have := hδ.2
  dsimp [boundedQuantileConst]; positivity
private lemma measurable_binRank_snd {n : ℕ} {E : Type*} [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (f : E → Fin n) :
    Measurable (fun q : (Fin n → ℝ) × E ↦ binRank q.1 (f q.2)) :=
  measurable_of_binRank_cases measurable_fst (g := fun σ (p : (Fin n → ℝ) × E) ↦ σ (f p.2))
    fun σ ↦ (Measurable.of_discrete (f := fun e : E ↦ σ (f e))).comp measurable_snd

private lemma bounded_step_quantile_maxAbsNormLoad_le {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hnδ : 1 / (n : ℝ) ≤ δ) {step : (Fin n → ℝ) → E → Fin n → ℝ}
    (hstep_meas : Measurable (Function.uncurry step))
    (hmom : ∀ x r, (∀ e, |normLoad (step x e) ((binRank x).symm r) - sortedNormLoad x r| ≤ 2) ∧
      (∫ e, (normLoad (step x e) ((binRank x).symm r) - sortedNormLoad x r) ∂ν =
        quantileProbVec n δ r - 1 / n) ∧
      (∫ e, (normLoad (step x e) ((binRank x).symm r) - sortedNormLoad x r) ^ 2 ∂ν ≤ 5 / n))
    (m : ℕ) :
    let X := iidTraj (0 : Fin n → ℝ) fun _ x e ↦ step x e
    1 - (n : ℝ)⁻¹ ^ 2 ≤ (iidMeasure ν).real
      {ω | maxAbsNormLoad (X m ω) ≤ boundedQuantileConst δ * Real.log (n : ℝ)} := by
  intro X; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hbd : ∀ x e r, |stepNormLoadChange x (step x e) r| ≤ 2 :=
    fun x e r ↦ by rw [stepNormLoadChange_apply]; exact (hmom x r).1 e
  obtain ⟨hgrid, hgt, _⟩ := isGridQuantile_gridQuantileOf hδ.2 ((div_le_iff₀' hn_pos).mp hnδ)
  let δ_n := gridQuantileOf n δ; let A := 16 * driftMainRealConst δ / δ
  let γ := (1 - δ) * (δ / 2) / 40
  have hγ_pos : 0 < γ := by dsimp [γ]; have := hδ.1; have := hδ.2; positivity
  have hγ_grid : γ ∈ Set.Ioc 0 ((1 - δ_n) * δ_n / (8 * 5)) := ⟨hγ_pos, by
    dsimp [γ, δ_n]; linarith [mul_le_mul (by linarith : 1 - δ ≤ 1 - gridQuantileOf n δ) hgt.le
      (by linarith [hδ.1]) (by linarith [hgrid.lt_one])]⟩
  have hX_meas : ∀ t, Measurable[iidFiltration E t] (X t) :=
    fun t ↦ measurable_iidTraj_prefix 0 (fun _ ↦ hstep_meas) t
  have hX_full : ∀ t, Measurable (X t) := fun t ↦ (hX_meas t).mono ((iidFiltration E).le t) le_rfl
  have hstep : ∀ x e, maxAbsNormLoad (step x e) ≤ maxAbsNormLoad x + 2 := fun x e ↦ by
    rw [maxAbsNormLoad_eq_sup'_normLoad (by omega)]; refine sup'_le _ _ fun i _ ↦ ?_
    have hnorm : normLoad (step x e) i = sortedNormLoad x (binRank x i) +
        stepNormLoadChange x (step x e) (binRank x i) := by
      rw [stepNormLoadChange_apply, Equiv.symm_apply_apply, sortedNormLoad_binRank]; ring
    rw [hnorm]; linarith [abs_add_le (sortedNormLoad x (binRank x i))
      (stepNormLoadChange x (step x e) (binRank x i)),
      abs_sortedNormLoad_le_maxAbsNormLoad x (binRank x i), hbd x e (binRank x i)]
  have hX_bound : ∀ t ω, maxAbsNormLoad (X t ω) ≤ 2 * t := fun t ω ↦ by
    induction t with
    | zero => simp [X]
    | succ t ih => have hst := hstep (X t ω) (ω t); dsimp only [X] at hst ih ⊢
                   rw [iidTraj_succ]; push_cast; linarith
  have hpot := fun t ↦ integrable_potentials_of_bounded (iidMeasure ν) (hX_full t) (hX_bound t) γ
  have hc1_vec : IsProbVec (quantileProbVec n δ) ∧ IsCondC1 δ_n (1 - δ_n) (quantileProbVec n δ) :=
    (quantileProbVec_eq_gridQuantileOf (by omega : 0 < n) hδ.1.le).symm ▸
      ⟨(isCondD0_quantileProbVec (by omega) ⟨hgrid.pos.le, hgrid.lt_one.le⟩).isProbVec,
        isCondC1_quantileProbVec hgrid⟩
  have hZ_moments : ∀ t, ∀ᵐ ω ∂(iidMeasure ν), ∀ r : Fin n,
      ((iidMeasure ν)[fun ω' ↦ stepNormLoadChange (X t ω') (X (t + 1) ω') r |
        iidFiltration E t]) ω = quantileProbVec n δ r - 1 / n ∧
      ((iidMeasure ν)[fun ω' ↦ (stepNormLoadChange (X t ω') (X (t + 1) ω') r) ^ 2 |
        iidFiltration E t]) ω ≤ 5 / n := fun t ↦ eventually_all.mpr fun r ↦ by
    let φ₁ : (Fin n → ℝ) × E → ℝ := fun q ↦ stepNormLoadChange q.1 (step q.1 q.2) r
    have hφ₁ : Measurable φ₁ :=
      (measurable_stepNormLoadChange r).comp (measurable_fst.prodMk hstep_meas)
    have hpair : Measurable (fun ω ↦ (X t ω, ω t)) := (hX_full t).prodMk (measurable_pi_apply t)
    simp_rw [X, iidTraj_succ]
    filter_upwards [condExp_iidFiltration_eval_ae_eq ν (hX_meas t) hφ₁.stronglyMeasurable
        (Integrable.of_bound (hφ₁.comp hpair).aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦
          by rw [Real.norm_eq_abs]; exact hbd (X t ω) (ω t) r)),
      condExp_iidFiltration_eval_ae_eq ν (hX_meas t) (hφ₁.pow_const 2).stronglyMeasurable
        (Integrable.of_bound ((hφ₁.pow_const 2).comp hpair).aestronglyMeasurable 4
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            nlinarith [abs_nonneg (φ₁ (X t ω, ω t)), hbd (X t ω) (ω t) r]))] with ω hω1 hω2
    exact ⟨hω1.trans (by simp only [φ₁, stepNormLoadChange_apply]; exact (hmom (X t ω) r).2.1),
      hω2.trans_le (by simp only [φ₁, stepNormLoadChange_apply]; exact (hmom (X t ω) r).2.2)⟩
  have hbd_ae : ∀ t, ∀ᵐ ω ∂(iidMeasure ν),
      ∀ r : Fin n, γ * |stepNormLoadChange (X t ω) (X (t + 1) ω) r| ≤ 1 := fun t ↦
    Eventually.of_forall fun ω r ↦ by
      simp only [X, iidTraj_succ]; have : γ ≤ 1 / 2 := by dsimp [γ]; nlinarith [hδ.1, hδ.2]
      nlinarith [hbd (X t ω) (ω t) r]
  have hms : ∀ {u v b : ℝ}, u ≤ v → b ≤ 5 / n →
      u * γ + b * γ ^ 2 ≤ v * 1 * γ + 5 * 1 * (γ ^ 2 / n) := fun h1 h2 ↦ by
    have h3 : (5 / (n : ℝ)) * γ ^ 2 = 5 * 1 * (γ ^ 2 / n) := by ring
    nlinarith [mul_le_mul_of_nonneg_right h1 hγ_pos.le,
      mul_le_mul_of_nonneg_right h2 (sq_nonneg γ)]
  have hΦ_drift : ∀ t, (iidMeasure ν)[fun ω ↦ overloadPot γ (X (t + 1) ω) -
      overloadPot γ (X t ω) | iidFiltration E t] ≤ᵐ[iidMeasure ν] fun ω ↦ ∑ r,
      overloadPotBin γ (X t ω) r * ((quantileProbVec n δ r - 1 / n) * 1 * γ +
        5 * 1 * (γ ^ 2 / n)) := fun t ↦ by
    filter_upwards [(condExp_overloadPot_sub_le_of_bounded ((iidFiltration E).le t) hγ_pos
      (hX_meas t) (hX_full (t + 1)).aemeasurable (hpot t).1 (hbd_ae t)).2,
      hZ_moments t] with ω hω hmom
    exact hω.trans (sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
      (hms (hmom r).1.le (hmom r).2) (overloadPotBin_pos γ (X t ω) r).le)
  have hΨ_drift : ∀ t, (iidMeasure ν)[fun ω ↦ underloadPot γ (X (t + 1) ω) -
      underloadPot γ (X t ω) | iidFiltration E t] ≤ᵐ[iidMeasure ν] fun ω ↦ ∑ r,
      underloadPotBin γ (X t ω) r * ((1 / n - quantileProbVec n δ r) * 1 * γ +
        5 * 1 * (γ ^ 2 / n)) := fun t ↦ by
    filter_upwards [(condExp_underloadPot_sub_le_of_bounded ((iidFiltration E).le t) hγ_pos
      (hX_meas t) (hX_full (t + 1)).aemeasurable (hpot t).2.1 (hbd_ae t)).2,
      hZ_moments t] with ω hω hmom
    exact hω.trans (sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
      (hms (by linarith [(hmom r).1]) (hmom r).2) (underloadPotBin_pos γ (X t ω) r).le)
  obtain ⟨_, hexp⟩ := coshPot_drift_and_integral_le_of_zero (iidFiltration E) hgrid
    hgrid.one_sub.mem_Ioo (by norm_num : (0 : ℝ) < 5) zero_lt_one hγ_grid (iidTraj_zero_def 0 _)
    (fun t ↦ (hpot t).1) (fun t ↦ (hpot t).2.1) (fun _ ↦ Eventually.of_forall fun _ ↦ hc1_vec)
    hΦ_drift hΨ_drift
  have hA_le : 8 * driftMainConst δ_n / δ_n ≤ 16 * driftMainRealConst δ / δ := by
    have hc_le : driftMainConst δ_n ≤ driftMainRealConst δ := by
      rw [driftMainConst_def, driftMainRealConst_def]; gcongr
      exact driftKeyConst_gridQuantileOf_le hδ ((div_le_iff₀' hn_pos).mp hnδ)
    rw [div_le_div_iff₀ hgrid.pos hδ.1]; nlinarith [driftMainRealConst_pos δ]
  exact measureReal_maxAbsNormLoad_le_of_coshPot_mul_n hn hγ_pos ((le_div_iff₀ hδ.1).mpr
    (by linarith [four_le_driftMainRealConst δ, hδ.2])) (hpot m).2.2
    ((hexp m).trans (mul_le_mul_of_nonneg_right hA_le (Nat.cast_nonneg n)))

/-- For any $\delta \in (0, 1)$, `maxAbsNormLoad` of $\mathrm{TwinningWithQuantile}(\delta)$ is
$O(\log n)$ with probability at least $1 - n^{-2}$ for all $n \ge 2$ with $1 / n \le \delta$. -/
theorem twinningWithQuantile_maxAbsNormLoad_le :
    ∀ {δ : ℝ}, δ ∈ Set.Ioo 0 1 → ∃ κ > 0, ∀ {n : ℕ} (hn : 2 ≤ n) (hnδ : 1 / (n : ℝ) ≤ δ) (m : ℕ),
      1 - (n : ℝ)⁻¹ ^ 2 ≤ (iidMeasure (unifFinMeasure n (by omega))).real
        {ω | maxAbsNormLoad (twinningWithQuantileTraj n δ m ω) ≤ κ * Real.log (n : ℝ)} := by
  intro δ hδ; refine ⟨boundedQuantileConst δ, boundedQuantileConst_pos hδ, fun {n} hn hnδ m ↦ ?_⟩
  have hstep_m : Measurable (Function.uncurry (twinningWithQuantileStep (n := n) δ)) := by
    change Measurable fun q : (Fin n → ℝ) × Fin n ↦ twinningWithQuantileStep δ q.1 q.2
    simp_rw [twinningWithQuantileStep_def]
    exact measurable_function_update_add.comp (measurable_fst.prodMk (measurable_snd.prodMk
      ((Measurable.of_discrete (f := fun r : Fin n ↦
        if (n : ℝ) * δ < (r.1 + 1 : ℝ) then (2 : ℝ) else 1)).comp (measurable_binRank_snd id))))
  rw [twinningWithQuantileTraj_def]
  exact bounded_step_quantile_maxAbsNormLoad_le (unifFinMeasure n (by omega)) hn hδ hnδ
    (step := twinningWithQuantileStep δ) hstep_m
    (twinningWithQuantile_step_moments (by omega) ⟨hδ.1.le, hδ.2.le⟩) m

/-- For any $\delta \in (0, 1)$, `maxAbsNormLoad` of $\mathrm{QuantileWithPenalty}(\delta)$ is
$O(\log n)$ with probability at least $1 - n^{-2}$ for all $n \ge 2$ with $1 / n \le \delta$. -/
theorem quantileWithPenalty_maxAbsNormLoad_le :
    ∀ {δ : ℝ}, δ ∈ Set.Ioo 0 1 → ∃ κ > 0, ∀ {n : ℕ} (hn : 2 ≤ n) (hnδ : 1 / (n : ℝ) ≤ δ) (m : ℕ),
      1 - (n : ℝ)⁻¹ ^ 2 ≤ (iidMeasure
        ((unifFinMeasure n (by omega)).prod (unifFinMeasure n (by omega)))).real
        {ω | maxAbsNormLoad (quantileWithPenaltyTraj n δ m ω) ≤ κ * Real.log (n : ℝ)} := by
  intro δ hδ; refine ⟨boundedQuantileConst δ, boundedQuantileConst_pos hδ, fun {n} hn hnδ m ↦ ?_⟩
  have hstep_m : Measurable (Function.uncurry (quantileWithPenaltyStep (n := n) δ)) := by
    change Measurable fun q : (Fin n → ℝ) × (Fin n × Fin n) ↦ quantileWithPenaltyStep δ q.1 q.2
    simp_rw [quantileWithPenaltyStep_def]
    exact Measurable.ite (measurableSet_lt measurable_const
      ((Measurable.of_discrete (f := fun r : Fin n ↦ (r.1 + 1 : ℝ))).comp
        (measurable_binRank_snd Prod.fst)))
      (measurable_function_update_add.comp (measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk measurable_const)))
      (measurable_function_update_add.comp (measurable_fst.prodMk
        ((measurable_snd.comp measurable_snd).prodMk measurable_const)))
  rw [quantileWithPenaltyTraj_def]
  exact bounded_step_quantile_maxAbsNormLoad_le
    ((unifFinMeasure n (by omega)).prod (unifFinMeasure n (by omega))) hn hδ hnδ
    (step := quantileWithPenaltyStep δ) hstep_m
    (quantileWithPenalty_step_moments (by omega) ⟨hδ.1.le, hδ.2.le⟩) m

end BoundedStepQuantile

/-! ### 6. Unit-Weight Processes Satisfying $\mathcal{D}_0$ and $\mathcal{D}_1$ (Appendix B) -/

section AppendixBRemark

/-- For any $\delta \in (0, 1)$, there is $\kappa(\delta) > 0$ such that any unit-weight
sequential process `unitSeqTraj` whose allocation vectors satisfy $\mathcal{D}_0$ and
$\mathcal{D}_1(\delta, \varepsilon)$ has `maxAbsNormLoad` at most $\kappa \log n / \varepsilon$
with probability at least $1 - n^{-2}$ for all $n \delta \ge 1$ and $m \ge 0$. -/
theorem unitSeqTraj_maxAbsNormLoad_le_of_isCondD0_of_isCondD1 {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {n : ℕ} (hnδ : 1 ≤ (n : ℝ) * δ) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
      {pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ},
      (∀ t x, IsCondD0 (pStep t x)) → (∀ t x, IsCondD1 δ ε (pStep t x)) → ∀ m : ℕ,
      1 - (n : ℝ)⁻¹ ^ 2 ≤ (iidMeasure unif01Measure).real
        {ω | maxAbsNormLoad (unitSeqTraj
          (Nat.pos_of_ne_zero fun hn0 ↦ by subst hn0; norm_num at hnδ) pStep m ω) ≤
          κ * Real.log (n : ℝ) / ε} := by
  let A := 16 * driftMainRealConst δ / δ; let C_bnd := 1 / (1 - δ)
  have h1sub : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hA1 : 1 ≤ A := (le_div_iff₀ hδ.1).mpr (by linarith [four_le_driftMainRealConst δ, hδ.2])
  have hC1 : 1 ≤ C_bnd := (one_le_div h1sub).mpr (by linarith [hδ.1])
  let κ := (Real.log A / Real.log 2 + 3) * (32 * C_bnd / δ)
  refine ⟨κ, (by have := Real.log_nonneg hA1; have := Real.log_pos one_lt_two
                 have := hδ.1; positivity), fun {n} hnδ {ε} hε {pStep} hd0 hd1 m ↦ ?_⟩
  have hn2 : 2 ≤ n := by
    by_contra h; rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · norm_num at hnδ
    · norm_num at hnδ; linarith [hδ.2]
  have hn_pos : 0 < n := (by omega); let δ_n := gridQuantileOf n δ
  obtain ⟨hgrid_n, hgt_n, hle_n⟩ := isGridQuantile_gridQuantileOf hδ.2 hnδ
  have hmaj : ∀ t (_ : Fin n → ℝ) y, PrefixMajorizes (worstCaseProbVec δ_n ε) (pStep t y) :=
    fun t _ y ↦ prefixMajorizes_worstCaseProbVec_of_isCondC1 hgrid_n (hd0 t y).isProbVec
      (isCondC1_of_isCondD0_of_isCondD1 hgrid_n (hd0 t y) (isCondD1_iff.mpr ⟨hgrid_n.mem_Ioo, hε,
        fun i hi ↦ (hd1 t y).le i
          (hi.trans (mul_le_mul_of_nonneg_left hle_n (Nat.cast_nonneg n)))⟩))
  have hq_c2 : ∀ (_ : ℕ) (_ : Fin n → ℝ), IsCondC2 C_bnd (worstCaseProbVec δ_n ε) :=
    fun _ _ ↦ isCondC2_iff.mpr ⟨hC1, fun i ↦
      ((isCondC2_worstCaseProbVec hgrid_n.mem_Ioo hε.1.le).le i).trans
        (div_le_div_of_nonneg_right (by
          have hε_le : ε * δ_n ≤ δ_n := mul_le_of_le_one_left hgrid_n.pos.le hε.2.le
          have hfrac : ε * δ_n / (1 - δ_n) ≤ δ / (1 - δ) :=
            (div_le_div_iff₀ (sub_pos.mpr hgrid_n.lt_one) h1sub).mpr
              (by dsimp [δ_n] at hε_le ⊢; nlinarith [hε_le, hle_n, h1sub])
          have hCeq : C_bnd = 1 + δ / (1 - δ) := by dsimp [C_bnd]; field_simp [h1sub.ne']; ring
          dsimp [δ_n] at hε_le hfrac ⊢; nlinarith [hε_le, hle_n, hfrac]) (Nat.cast_nonneg n))⟩
  let B : ℕ → (Fin n → ℝ) → ℝ → Fin n := fun _ x u ↦
    (binRank x).symm (invCdfRank hn_pos (worstCaseProbVec δ_n ε) u)
  have hB : ∀ t, Measurable (Function.uncurry (B t)) := fun _ ↦
    measurable_of_binRank_cases measurable_fst (g := fun σ (pu : (Fin n → ℝ) × ℝ) ↦
      σ.symm (invCdfRank hn_pos (worstCaseProbVec δ_n ε) pu.2)) fun σ ↦
        (measurable_to_countable' (f := σ.symm) fun _ ↦ MeasurableSet.of_discrete).comp
          ((measurable_invCdfRank hn_pos).comp (measurable_const.prodMk measurable_snd))
  let γ := ε * (δ / 2) / (16 * C_bnd * 1)
  have hγ_pos : 0 < γ := (by dsimp [γ]; have := hε.1; have := hδ.1; positivity)
  obtain ⟨hint, _, hexp⟩ := coshPot_drift_and_integral_le_of_weighted_step unif01Measure hgrid_n
    hε hC1 isFiniteMgfWeight_dirac_one ⟨hγ_pos, div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgt_n.le hε.1.le) (by positivity)⟩ hB measurable_const
    ⟨measurable_const.aemeasurable, by rw [Measure.map_const, measure_univ, one_smul]⟩
    (fun _ _ ↦ indepFun_const_right _ 1) (fun _ _ ↦ isProbVec_worstCaseProbVec hgrid_n hε)
    (fun _ _ ↦ isCondC1_worstCaseProbVec hgrid_n hε) hq_c2
    (fun _ x r ↦ rankProb_seqWeighted hn_pos x (isProbVec_worstCaseProbVec hgrid_n hε) r)
  have hA_le : 8 * driftMainConst δ_n / δ_n ≤ A := by
    have hc_le : driftMainConst δ_n ≤ driftMainRealConst δ := by
      rw [driftMainConst_def, driftMainRealConst_def]; gcongr
      exact driftKeyConst_gridQuantileOf_le hδ hnδ
    rw [div_le_div_iff₀ hgrid_n.pos hδ.1]; nlinarith [driftMainRealConst_pos δ]
  have hint' : Integrable (fun ω ↦
      coshPot γ (unitSeqTraj hn_pos (fun _ _ ↦ worstCaseProbVec δ_n ε) m ω))
      (iidMeasure unif01Measure) := by
    rw [unitSeqTraj_def]; exact hint m
  have hexp' : ∫ ω, coshPot γ (unitSeqTraj hn_pos (fun _ _ ↦ worstCaseProbVec δ_n ε) m ω)
      ∂(iidMeasure unif01Measure) ≤ A * n := by
    rw [unitSeqTraj_def]
    exact (hexp m).trans (mul_le_mul_of_nonneg_right hA_le (Nat.cast_nonneg n))
  have hmark := measureReal_maxAbsNormLoad_le_of_coshPot_mul_n hn2 hγ_pos hA1 hint' hexp'
  rw [show ((Real.log A / Real.log 2 + 3) / γ) * Real.log (n : ℝ) = κ * Real.log (n : ℝ) / ε by
    dsimp [κ, γ]; field_simp [hε.1.ne', hδ.1.ne']; ring] at hmark
  exact hmark.trans (measureReal_allocGap_le_unitSeqTraj hn_pos hmaj m _).2

end AppendixBRemark

end Papers.arxiv_2308_11083
