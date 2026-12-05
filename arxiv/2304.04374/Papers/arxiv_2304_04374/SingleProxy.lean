module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AmirEmad Ghassami, Yunshu Zhang, Ilya
   Shpitser, Eric Tchetgen Tchetgen, "Partial Identification of Causal Effects Using Proxy
   Variables", arXiv:2304.04374 (v1), https://arxiv.org/abs/2304.04374v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04374.Defs

/-!
# Partial Identification of Causal Effects Using an Outcome Confounding Proxy

Formalization of Subsection 2.1 (, lines 108--239) and Appendix
proofs (lines 830--888) of *Partial Identification of Causal Effects Using Proxy Variables*
(`arXiv:2304.04374v1`) under standard Lean axioms: Theorem , ETT bounds,
Corollary , ATE bounds, and Remarks 1--4.

## Formalization Notes

None in Subsection 2.1.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Papers.arxiv_2304_04374
public section
variable {Ω 𝒲 𝒳 𝒰 : Type*} [MeasurableSpace Ω]

section Helpers
variable {μ : Measure Ω} {Y : Ω → ℝ} {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}
private theorem msA (hA : Measurable A) (b : Bool) : MeasurableSet {ω | A ω = b} :=
  hA (measurableSet_singleton b)
private theorem msAX (hA : Measurable A) (hX : ∀ x, MeasurableSet {ω | X ω = x}) (b : Bool)
    (x : 𝒳) : MeasurableSet {ω | A ω = b ∧ X ω = x} := (msA hA b).inter (hX x)
private theorem msWX (hW : ∀ w, MeasurableSet {ω | W ω = w})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (w : 𝒲) (x : 𝒳) :
    MeasurableSet {ω | W ω = w ∧ X ω = x} := (hW w).inter (hX x)
private theorem msAXU (hA : Measurable A) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hU : ∀ u, MeasurableSet {ω | U ω = u}) (b : Bool) (x : 𝒳) (u : 𝒰) :
    MeasurableSet {ω | A ω = b ∧ X ω = x ∧ U ω = u} := (msA hA b).inter ((hX x).inter (hU u))
omit [MeasurableSpace Ω] in
private theorem set_pair_eq_inter (X : Ω → 𝒳) (U : Ω → 𝒰) (x : 𝒳) (u : 𝒰) :
    {ω | (X ω, U ω) = (x, u)} = {ω | X ω = x ∧ U ω = u} := by ext ω; simp
omit [MeasurableSpace Ω] in
private theorem set_pair_inter_arm_eq (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰) (b : Bool)
    (x : 𝒳) (u : 𝒰) : {ω | (X ω, U ω) = (x, u)} ∩ A ⁻¹' {b} =
      {ω | A ω = b ∧ X ω = x ∧ U ω = u} := by
  ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_preimage,
    Set.mem_singleton_iff]; tauto
private theorem const_le_condPotentialOutcomeMean [IsFiniteMeasure μ] {Ypot : Bool → Ω → ℝ}
    {a : Bool} {c : ℝ} (hA : Measurable A) (hAna : μ {ω | A ω = !a} ≠ 0)
    (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}])) (hc : ∀ ω, c ≤ Ypot a ω) :
    c ≤ condPotentialOutcomeMean μ Ypot A a (!a) := by
  have := cond_isProbabilityMeasure (μ := μ) hAna
  rw [condPotentialOutcomeMean_def, ← condExpEvent_const (μ := μ) c hAna]
  exact condExpEvent_mono (msA hA (!a)) (integrable_const c) hYa_int fun ω _ ↦ hc ω
private theorem condPotentialOutcomeMean_le_const [IsFiniteMeasure μ] {Ypot : Bool → Ω → ℝ}
    {a : Bool} {c : ℝ} (hA : Measurable A) (hAna : μ {ω | A ω = !a} ≠ 0)
    (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}])) (hc : ∀ ω, Ypot a ω ≤ c) :
    condPotentialOutcomeMean μ Ypot A a (!a) ≤ c := by
  have := cond_isProbabilityMeasure (μ := μ) hAna
  rw [condPotentialOutcomeMean_def, ← condExpEvent_const (μ := μ) c hAna]
  exact condExpEvent_mono (msA hA (!a)) hYa_int (integrable_const c) fun ω _ ↦ hc ω
private theorem const_mul_le_condPotentialOutcomeMean_mul [IsFiniteMeasure μ] {Ypot : Bool → Ω → ℝ}
    {a : Bool} {c : ℝ} (hA : Measurable A) (hYa_int : Integrable (Ypot a) μ)
    (hc : ∀ ω, c ≤ Ypot a ω) : c * μ.real {ω | A ω = !a} ≤
      condPotentialOutcomeMean μ Ypot A a (!a) * μ.real {ω | A ω = !a} := by
  by_cases h : μ {ω | A ω = !a} = 0
  · simp [measureReal_def, h]
  · exact mul_le_mul_of_nonneg_right (const_le_condPotentialOutcomeMean hA h
      (integrable_cond hYa_int _) hc) measureReal_nonneg
private theorem condPotentialOutcomeMean_mul_le_const_mul [IsFiniteMeasure μ] {Ypot : Bool → Ω → ℝ}
    {a : Bool} {c : ℝ} (hA : Measurable A) (hYa_int : Integrable (Ypot a) μ)
    (hc : ∀ ω, Ypot a ω ≤ c) : condPotentialOutcomeMean μ Ypot A a (!a) * μ.real {ω | A ω = !a} ≤
      c * μ.real {ω | A ω = !a} := by
  by_cases h : μ {ω | A ω = !a} = 0
  · simp [measureReal_def, h]
  · exact mul_le_mul_of_nonneg_right (condPotentialOutcomeMean_le_const hA h
      (integrable_cond hYa_int _) hc) measureReal_nonneg
private theorem condExpEvent_outcomeBridge_stratum_eq_sum (μ : Measure Ω) [Fintype 𝒲]
    (h : 𝒲 → Bool → 𝒳 → ℝ) (a b : Bool) (x : 𝒳) (hA : Measurable A)
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x', MeasurableSet {ω | X ω = x'}) :
    condExpEvent μ (fun ω ↦ h (W ω) a (X ω)) {ω | A ω = b ∧ X ω = x} =
      ∑ w : 𝒲, h w a x * condProbEvent μ {ω | W ω = w} {ω | A ω = b ∧ X ω = x} := by
  rw [condExpEvent_congr_on (msAX hA hX b x) (g := fun ω ↦ h (W ω) a x) (fun _ hω ↦ by rw [hω.2]),
    condExpEvent_comp_eq_sum μ W hW (fun w ↦ h w a x)]
private theorem measure_arm_stratum_ne_zero_of_posW {a : Bool} {w : 𝒲} {x : 𝒳}
    (hposW : 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    μ {ω | A ω = a ∧ X ω = x} ≠ 0 := fun hμ ↦ by
  simp [condProbEvent_def, measureReal_def, cond_eq_zero_of_meas_eq_zero hμ] at hposW
private theorem condProbEvent_arm_given_X_ne_zero_of_posW [IsFiniteMeasure μ] {a : Bool} {w : 𝒲}
    {x : 𝒳} (hX : MeasurableSet {ω | X ω = x})
    (hposW : 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    condProbEvent μ {ω | A ω = a} {ω | X ω = x} ≠ 0 := fun h0 ↦ by
  have hmul := condProbEvent_mul_measureReal μ {ω | A ω = a} hX
  rw [h0, zero_mul, show {ω | X ω = x} ∩ {ω | A ω = a} = {ω | A ω = a ∧ X ω = x} from by
    ext ω; simp [and_comm], measureReal_def] at hmul
  exact measure_arm_stratum_ne_zero_of_posW hposW
    ((ENNReal.toReal_eq_zero_iff _).mp hmul.symm |>.resolve_right (measure_ne_top μ _))
private theorem condExpEvent_mul_add_obs_eq_sum [IsFiniteMeasure μ] [Fintype 𝒳] (r : 𝒳 → ℝ)
    (a : Bool) (hA : Measurable A) (hY_int : Integrable Y μ)
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) :
    condExpEvent μ (fun ω ↦ r (X ω) * condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω})
        {ω | A ω = !a} * μ.real {ω | A ω = !a} +
      condExpEvent μ Y {ω | A ω = a} * μ.real {ω | A ω = a} =
    ∑ x : 𝒳, (r x * μ.real {ω | A ω = !a ∧ X ω = x} + μ.real {ω | A ω = a ∧ X ω = x}) *
      condExpEvent μ Y {ω | A ω = a ∧ X ω = x} := by
  rw [condExpEvent_comp_eq_sum μ X hX (fun x ↦ r x * condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}),
    Finset.sum_mul, condExpEvent_eq_sum_fibers X hX (msA hA a) (integrable_cond hY_int _),
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hprob : ∀ b, condProbEvent μ {ω | X ω = x} {ω | A ω = b} * μ.real {ω | A ω = b} =
      μ.real {ω | A ω = b ∧ X ω = x} := fun b ↦
    (condProbEvent_mul_measureReal μ _ (msA hA b)).trans (congrArg μ.real (by ext ω; simp))
  rw [show {ω | A ω = a} ∩ {ω | X ω = x} = {ω | A ω = a ∧ X ω = x} from by ext ω; simp,
    mul_assoc (r x * _), hprob (!a), mul_assoc (condExpEvent μ Y _), hprob a]; ring
private theorem outcomeProxy_marginal_ipw_stratum_bounds [IsFiniteMeasure μ] [Fintype 𝒲]
    [Nonempty 𝒲] (a : Bool) (x : 𝒳) (hA : Measurable A) (hW : ∀ w, MeasurableSet {ω | W ω = w})
    (hX : ∀ x', MeasurableSet {ω | X ω = x'})
    (hposW : ∀ w, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    (1 / (Finset.univ.sup' Finset.univ_nonempty fun w ↦
      condProbEvent μ {ω' | A ω' = a} {ω' | W ω' = w ∧ X ω' = x})) *
        μ.real {ω | A ω = a ∧ X ω = x} ≤
      outcomeProxyMinRatio μ W A X a x * μ.real {ω | A ω = !a ∧ X ω = x} +
        μ.real {ω | A ω = a ∧ X ω = x} ∧
    outcomeProxyMaxRatio μ W A X a x * μ.real {ω | A ω = !a ∧ X ω = x} +
        μ.real {ω | A ω = a ∧ X ω = x} ≤
      (1 / (Finset.univ.inf' Finset.univ_nonempty fun w ↦
        condProbEvent μ {ω' | A ω' = a} {ω' | W ω' = w ∧ X ω' = x})) *
        μ.real {ω | A ω = a ∧ X ω = x} := by
  let q : 𝒲 → ℝ := fun w ↦ condProbEvent μ {ω | W ω = w} {ω | A ω = !a ∧ X ω = x} /
    condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}
  let p : 𝒲 → ℝ := fun w ↦ condProbEvent μ {ω' | A ω' = a} {ω' | W ω' = w ∧ X ω' = x}
  have hmul : ∀ w b, condProbEvent μ {ω | W ω = w} {ω | A ω = b ∧ X ω = x} *
      μ.real {ω | A ω = b ∧ X ω = x} = μ.real ({ω | W ω = w ∧ X ω = x} ∩ {ω | A ω = b}) :=
    fun w b ↦ (condProbEvent_mul_measureReal μ _ (msAX hA hX b x)).trans (congrArg μ.real (by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto))
  have hpos : ∀ w, 0 < p w := fun w ↦ lt_of_le_of_ne (condProbEvent_nonneg μ _ _) (Ne.symm fun hz ↦
    (hmul w a ▸ mul_pos (hposW w) (measureReal_def .. ▸ ENNReal.toReal_pos
      (measure_arm_stratum_ne_zero_of_posW (hposW w)) (measure_ne_top μ _))).ne' (by
        dsimp only [p] at hz; rw [← condProbEvent_mul_measureReal μ _ (msWX hW hX w x),
          hz, zero_mul]))
  have hbayes : ∀ w, q w * μ.real {ω | A ω = !a ∧ X ω = x} + μ.real {ω | A ω = a ∧ X ω = x} =
      (1 / p w) * μ.real {ω | A ω = a ∧ X ω = x} := fun w ↦ by
    have hpart : μ.real ({ω | W ω = w ∧ X ω = x} ∩ {ω | A ω = !a}) +
        μ.real ({ω | W ω = w ∧ X ω = x} ∩ {ω | A ω = a}) = μ.real {ω | W ω = w ∧ X ω = x} := by
      rw [measureReal_eq_sum_fibers A (msA hA) (msWX hW hX w x)]; cases a <;> simp [add_comm]
    rw [div_mul_eq_mul_div, div_add' _ _ _ (hposW w).ne', one_div_mul_eq_div,
      div_eq_div_iff (hposW w).ne' (hpos w).ne']
    have hkey := congrArg (· * p w) (hmul w (!a) ▸ hmul w a ▸ hpart)
    rw [mul_comm (μ.real _), condProbEvent_mul_measureReal μ _ (msWX hW hX w x), ← hmul w a] at hkey
    simpa only [mul_comm, mul_left_comm] using hkey
  obtain ⟨w₁, _, hw₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty q
  obtain ⟨w₂, _, hw₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
  rw [outcomeProxyMinRatio_def, outcomeProxyMaxRatio_def, hw₁, hw₂, hbayes w₁, hbayes w₂]
  exact ⟨mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (hpos w₁)
      (Finset.le_sup' p (Finset.mem_univ w₁))) measureReal_nonneg,
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le ((Finset.lt_inf'_iff
      Finset.univ_nonempty).mpr fun w _ ↦ hpos w)
      (Finset.inf'_le p (Finset.mem_univ w₂))) measureReal_nonneg⟩
end Helpers

/-- Outcome bridge identification $\mathbb{E}[Y^{(A=a)} \mid A = 1-a] =
\mathbb{E}[h(W, a, X) \mid A = 1-a]$ under Assumptions --.
-/
theorem condPotentialOutcomeMean_eq_condExpEvent_outcomeBridge {μ : Measure Ω} [IsFiniteMeasure μ]
    [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲] [Finite 𝒲] [Finite 𝒳] [Finite 𝒰]
    {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}
    {h : 𝒲 → Bool → 𝒳 → ℝ} (hProxy : IsOutcomeConfoundingProxy μ W A X U)
    (hBridge : IsOutcomeBridgeFunction μ Y W A X U h)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (a : Bool) (hA : Measurable A)
    (hYa_meas : Measurable (Ypot a)) (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    condPotentialOutcomeMean μ Ypot A a (!a) =
      condExpEvent μ (fun ω ↦ h (W ω) a (X ω)) {ω | A ω = !a} := by
  cases nonempty_fintype 𝒲; cases nonempty_fintype 𝒳; cases nonempty_fintype 𝒰
  have hXU : ∀ p : 𝒳 × 𝒰, MeasurableSet {ω | (X ω, U ω) = p} :=
    fun ⟨x, u⟩ ↦ set_pair_eq_inter X U x u ▸ (hX x).inter (hU u)
  rw [condPotentialOutcomeMean_eq_sum_latent hModel a hA hYa_meas hYa_int hX hU,
    condExpEvent_eq_sum_fibers (fun ω ↦ (X ω, U ω)) hXU (msA hA (!a)) (integrable_comp_of_finite
      (fun ω ↦ (W ω, X ω)) (fun ⟨w, x⟩ ↦ set_pair_eq_inter W X w x ▸ msWX hW hX w x)
      (fun p ↦ h p.1 a p.2)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [show {ω | A ω = !a} ∩ {ω | (X ω, U ω) = (x, u)} = {ω | A ω = !a ∧ X ω = x ∧ U ω = u} from by
    ext ω; simp, set_pair_eq_inter]
  by_cases hprob : condProbEvent μ {ω | X ω = x ∧ U ω = u} {ω | A ω = !a} = 0
  · simp [hprob]
  · have hμ_xu : μ {ω | X ω = x ∧ U ω = u} ≠ 0 := fun hz ↦ hprob (by
      rw [condProbEvent_eq_div μ (msA hA (!a)), measureReal_def,
        measure_mono_null Set.inter_subset_right hz, ENNReal.toReal_zero, zero_div])
    have hcongr : ∀ b, condExpEvent μ (fun ω ↦ h (W ω) a (X ω))
        {ω | A ω = b ∧ X ω = x ∧ U ω = u} =
        ∑ w : 𝒲, h w a x * condProbEvent μ {ω | W ω = w} {ω | A ω = b ∧ X ω = x ∧ U ω = u} :=
      fun b ↦ by rw [condExpEvent_congr_on (msAXU hA hX hU b x u) (g := fun ω ↦ h (W ω) a x)
        (fun _ hω ↦ by rw [hω.2.1]), condExpEvent_comp_eq_sum μ W hW (fun w ↦ h w a x)]
    rw [(isOutcomeBridgeFunction_iff.mp hBridge).2 a x u, hcongr a, hcongr (!a)]
    refine congrArg (· * _) (Finset.sum_congr rfl fun w _ ↦ congrArg (h w a x * ·) ?_)
    have hw : ∀ b, condProbEvent μ (W ⁻¹' {w}) {ω | A ω = b ∧ X ω = x ∧ U ω = u} =
        condProbEvent μ (W ⁻¹' {w}) {ω | (X ω, U ω) = (x, u)} := fun b ↦ by
      simpa only [set_pair_inter_arm_eq] using condProbEvent_eq_of_condIndepGiven
        (isOutcomeConfoundingProxy_iff.mp hProxy) hA (x, u) (hXU (x, u))
        (measurableSet_singleton w) (measurableSet_singleton b)
        (by rw [set_pair_eq_inter]; exact (hModel.positivity b x u hμ_xu).ne')
    exact (hw a).trans (hw (!a)).symm

/-- Non-negativity $\mathbb{E}[Y \mid A = a, X = x] \ge 0$ implied by a non-negative outcome
bridge function. -/
theorem condExpEvent_obs_nonneg_of_hasOutcomeBridge {μ : Measure Ω} [IsFiniteMeasure μ]
    [Finite 𝒲] [Finite 𝒳] [Finite 𝒰] {Y : Ω → ℝ} {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳}
    {U : Ω → 𝒰} (hHasBridge : HasOutcomeBridgeFunction μ Y W A X U) (a : Bool) (x : 𝒳)
    (hA : Measurable A) (hY_int : Integrable Y (μ[|{ω | A ω = a ∧ X ω = x}]))
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x', MeasurableSet {ω | X ω = x'})
    (hU : ∀ u, MeasurableSet {ω | U ω = u}) :
    0 ≤ condExpEvent μ Y {ω | A ω = a ∧ X ω = x} := by
  cases nonempty_fintype 𝒲; rcases hasOutcomeBridgeFunction_iff.mp hHasBridge with ⟨h, hBridge⟩
  rw [condExpEvent_eq_condExpEvent_outcomeBridge hBridge a x hA hY_int hW hX hU,
    condExpEvent_outcomeBridge_stratum_eq_sum μ h a a x hA hW hX]
  exact Finset.sum_nonneg fun w _ ↦
    mul_nonneg ((isOutcomeBridgeFunction_iff.mp hBridge).1 w a x) (condProbEvent_nonneg μ _ _)

/-- Lower bound on $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$. -/
noncomputable def outcomeProxyCondLowerBound [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (Y : Ω → ℝ) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMin : ℝ) : ℝ :=
  max yMin (condExpEvent μ (fun ω ↦ outcomeProxyMinRatio μ W A X a (X ω) *
    condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a})
/-- Definitional unfolding of `outcomeProxyCondLowerBound`. -/
theorem outcomeProxyCondLowerBound_def [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω) (Y : Ω → ℝ)
    (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMin : ℝ) :
    outcomeProxyCondLowerBound μ Y W A X a yMin = max yMin (condExpEvent μ (fun ω ↦
      outcomeProxyMinRatio μ W A X a (X ω) * condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω})
      {ω | A ω = !a}) := by rfl

/-- Upper bound on $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$. -/
noncomputable def outcomeProxyCondUpperBound [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (Y : Ω → ℝ) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMax : ℝ) : ℝ :=
  min yMax (condExpEvent μ (fun ω ↦ outcomeProxyMaxRatio μ W A X a (X ω) *
    condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a})
/-- Definitional unfolding of `outcomeProxyCondUpperBound`. -/
theorem outcomeProxyCondUpperBound_def [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω) (Y : Ω → ℝ)
    (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMax : ℝ) :
    outcomeProxyCondUpperBound μ Y W A X a yMax = min yMax (condExpEvent μ (fun ω ↦
      outcomeProxyMaxRatio μ W A X a (X ω) * condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω})
      {ω | A ω = !a}) := by rfl

/-- Lower bound on $\mathbb{E}[Y^{(A=a)}]$. -/
noncomputable def outcomeProxyMarginalLowerBound [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (Y : Ω → ℝ) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMin : ℝ) : ℝ :=
  max (yMin * μ.real {ω | A ω = !a} + condExpEvent μ Y {ω | A ω = a} * μ.real {ω | A ω = a})
    (∫ ω, ({ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω / (Finset.univ.sup' Finset.univ_nonempty
      fun w ↦ condProbEvent μ {ω' | A ω' = a} {ω' | W ω' = w ∧ X ω' = X ω})) * Y ω ∂μ)
/-- Definitional unfolding of `outcomeProxyMarginalLowerBound`. -/
theorem outcomeProxyMarginalLowerBound_def [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω) (Y : Ω → ℝ)
    (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMin : ℝ) :
    outcomeProxyMarginalLowerBound μ Y W A X a yMin = max
      (yMin * μ.real {ω | A ω = !a} + condExpEvent μ Y {ω | A ω = a} * μ.real {ω | A ω = a})
      (∫ ω, ({ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω / (Finset.univ.sup' Finset.univ_nonempty
        fun w ↦ condProbEvent μ {ω' | A ω' = a} {ω' | W ω' = w ∧ X ω' = X ω})) * Y ω ∂μ) := by rfl

/-- Upper bound on $\mathbb{E}[Y^{(A=a)}]$. -/
noncomputable def outcomeProxyMarginalUpperBound [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω)
    (Y : Ω → ℝ) (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMax : ℝ) : ℝ :=
  min (yMax * μ.real {ω | A ω = !a} + condExpEvent μ Y {ω | A ω = a} * μ.real {ω | A ω = a})
    (∫ ω, ({ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω / (Finset.univ.inf' Finset.univ_nonempty
      fun w ↦ condProbEvent μ {ω' | A ω' = a} {ω' | W ω' = w ∧ X ω' = X ω})) * Y ω ∂μ)
/-- Definitional unfolding of `outcomeProxyMarginalUpperBound`. -/
theorem outcomeProxyMarginalUpperBound_def [Fintype 𝒲] [Nonempty 𝒲] (μ : Measure Ω) (Y : Ω → ℝ)
    (W : Ω → 𝒲) (A : Ω → Bool) (X : Ω → 𝒳) (a : Bool) (yMax : ℝ) :
    outcomeProxyMarginalUpperBound μ Y W A X a yMax = min
      (yMax * μ.real {ω | A ω = !a} + condExpEvent μ Y {ω | A ω = a} * μ.real {ω | A ω = a})
      (∫ ω, ({ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω / (Finset.univ.inf' Finset.univ_nonempty
        fun w ↦ condProbEvent μ {ω' | A ω' = a} {ω' | W ω' = w ∧ X ω' = X ω})) * Y ω ∂μ) := by rfl

/-- Decomposition of $\int \frac{\mathbf{1}_{\{A = a\}}}{c(X)} Y$ across finite strata of $X$. -/
theorem integral_indicator_div_mul_eq_sum {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype 𝒳]
    {Y : Ω → ℝ} {A : Ω → Bool} {X : Ω → 𝒳} (c : 𝒳 → ℝ) (a : Bool)
    (hA : Measurable A) (hY : Integrable Y μ) (hX : ∀ x, MeasurableSet {ω | X ω = x}) :
    (∫ ω, ({ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω / c (X ω)) * Y ω ∂μ) =
      ∑ x : 𝒳, ((1 / c x) * μ.real {ω | A ω = a ∧ X ω = x}) *
        condExpEvent μ Y {ω | A ω = a ∧ X ω = x} := by
  classical
  have hsum : (fun ω ↦ ({ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω / c (X ω)) * Y ω) =
      fun ω ↦ ∑ x : 𝒳, {ω' | A ω' = a ∧ X ω' = x}.indicator (fun ω' ↦ (1 / c x) * Y ω') ω := by
    ext ω; by_cases ha : A ω = a <;> simp [ha, Set.indicator_apply, div_eq_mul_inv, mul_comm]
  rw [hsum, integral_finsetSum Finset.univ fun x _ ↦
    (hY.const_mul (1 / c x)).indicator (msAX hA hX a x)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_indicator (msAX hA hX a x), integral_const_mul, ← condExpEvent_mul_measureReal]; ring

/-- Equivalence between $\mathbb{E}[\frac{I(A=a)}{c(X)} Y]$ and the $g$-formula weighting form
$\mathbb{E}[\frac{p(A=a \mid X)}{c(X)} \mathbb{E}[Y \mid A=a, X]]$. -/
theorem integral_indicator_div_mul_eq_gFormula_form {μ : Measure Ω} [IsFiniteMeasure μ]
    [Finite 𝒳] {Y : Ω → ℝ} {A : Ω → Bool} {X : Ω → 𝒳} (c : 𝒳 → ℝ) (a : Bool)
    (hA : Measurable A) (hY : Integrable Y μ) (hX : ∀ x, MeasurableSet {ω | X ω = x}) :
    (∫ ω, ({ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω / c (X ω)) * Y ω ∂μ) =
      ∫ ω, (condProbEvent μ {ω' | A ω' = a} {ω' | X ω' = X ω} / c (X ω)) *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω} ∂μ := by
  cases nonempty_fintype 𝒳
  rw [integral_indicator_div_mul_eq_sum c a hA hY hX, integral_comp_eq_sum X hX fun x ↦
    (condProbEvent μ {ω' | A ω' = a} {ω' | X ω' = x} / c x) *
      condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hprob := condProbEvent_mul_measureReal μ {ω | A ω = a} (hX x)
  rw [show {ω | X ω = x} ∩ {ω | A ω = a} = {ω | A ω = a ∧ X ω = x} from by ext ω; simp [and_comm]]
    at hprob; rw [← hprob]; ring

section OutcomeProxyBounds
variable {μ : Measure Ω} [IsFiniteMeasure μ] [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
  [Fintype 𝒲] [Nonempty 𝒲] [Finite 𝒳] [Finite 𝒰]
  {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}
  {yMin yMax : ℝ} (hProxy : IsOutcomeConfoundingProxy μ W A X U)
  (hHasBridge : HasOutcomeBridgeFunction μ Y W A X U)
  (hModel : IsLatentExchangeableModel μ Ypot Y A X U)

section CondBounds
variable (a : Bool) (hA : Measurable A) (hYa_meas : Measurable (Ypot a))
  (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
  (hY_int : ∀ x, Integrable Y (μ[|{ω | A ω = a ∧ X ω = x}]))
  (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
  (hU : ∀ u, MeasurableSet {ω | U ω = u})
include hProxy hHasBridge hModel a hA hYa_meas hYa_int hY_int hW hX hU

private theorem outcomeProxy_ratio_bounds_aux
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    condExpEvent μ (fun ω ↦ outcomeProxyMinRatio μ W A X a (X ω) *
      condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} ≤
      condPotentialOutcomeMean μ Ypot A a (!a) ∧
    condPotentialOutcomeMean μ Ypot A a (!a) ≤
      condExpEvent μ (fun ω ↦ outcomeProxyMaxRatio μ W A X a (X ω) *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} := by
  cases nonempty_fintype 𝒳; rcases hasOutcomeBridgeFunction_iff.mp hHasBridge with ⟨h, hBridge⟩
  let q : 𝒳 → 𝒲 → ℝ := fun x w ↦ condProbEvent μ {ω | W ω = w} {ω | A ω = !a ∧ X ω = x} /
    condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}
  have hYeq : ∀ x, condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x} =
      ∑ w : 𝒲, h w a x * condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x} := fun x ↦ by
    rw [condExpEvent_eq_condExpEvent_outcomeBridge hBridge a x hA (hY_int x) hW hX hU,
      condExpEvent_outcomeBridge_stratum_eq_sum μ h a a x hA hW hX]
  have hstr : ∀ x, condExpEvent μ (fun ω ↦ h (W ω) a (X ω)) ({ω | A ω = !a} ∩ {ω | X ω = x}) =
      ∑ w : 𝒲, q x w * (h w a x * condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :=
    fun x ↦ by
      rw [show {ω | A ω = !a} ∩ {ω | X ω = x} = {ω | A ω = !a ∧ X ω = x} from by ext ω; simp,
        condExpEvent_outcomeBridge_stratum_eq_sum μ h a (!a) x hA hW hX]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [mul_left_comm, div_mul_cancel₀ _ (hposW w x).ne']
  rw [condPotentialOutcomeMean_eq_condExpEvent_outcomeBridge hProxy hBridge hModel a hA hYa_meas
      hYa_int hW hX hU, condExpEvent_eq_sum_fibers X hX (msA hA (!a)) (integrable_comp_of_finite
      (fun ω ↦ (W ω, X ω)) (fun ⟨w, x⟩ ↦ set_pair_eq_inter W X w x ▸ msWX hW hX w x)
      (fun p ↦ h p.1 a p.2)), condExpEvent_comp_eq_sum μ X hX (fun x ↦
      outcomeProxyMinRatio μ W A X a x * condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}),
    condExpEvent_comp_eq_sum μ X hX (fun x ↦ outcomeProxyMaxRatio μ W A X a x *
      condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x})]
  refine ⟨Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right ?_ (condProbEvent_nonneg μ _ _),
    Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right ?_ (condProbEvent_nonneg μ _ _)⟩
  · rw [hstr x, hYeq x, Finset.mul_sum, outcomeProxyMinRatio_def]; exact Finset.sum_le_sum fun w _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le (q x) (Finset.mem_univ w))
        (mul_nonneg ((isOutcomeBridgeFunction_iff.mp hBridge).1 w a x) (hposW w x).le)
  · rw [hstr x, hYeq x, Finset.mul_sum, outcomeProxyMaxRatio_def]; exact Finset.sum_le_sum fun w _ ↦
      mul_le_mul_of_nonneg_right (Finset.le_sup' (q x) (Finset.mem_univ w))
        (mul_nonneg ((isOutcomeBridgeFunction_iff.mp hBridge).1 w a x) (hposW w x).le)

/-- Ratio lower bound on $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$ before intersecting with $y_{\min}$.
-/
theorem condExpEvent_outcomeProxyMinRatio_le_condPotentialOutcomeMean
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    condExpEvent μ (fun ω ↦ outcomeProxyMinRatio μ W A X a (X ω) *
      condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} ≤
      condPotentialOutcomeMean μ Ypot A a (!a) :=
  (outcomeProxy_ratio_bounds_aux hProxy hHasBridge hModel a hA hYa_meas hYa_int hY_int
    hW hX hU hposW).1

/-- Ratio upper bound on $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$ before intersecting with $y_{\max}$.
-/
theorem condPotentialOutcomeMean_le_condExpEvent_outcomeProxyMaxRatio
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    condPotentialOutcomeMean μ Ypot A a (!a) ≤
      condExpEvent μ (fun ω ↦ outcomeProxyMaxRatio μ W A X a (X ω) *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} :=
  (outcomeProxy_ratio_bounds_aux hProxy hHasBridge hModel a hA hYa_meas hYa_int hY_int
    hW hX hU hposW).2

/-- Lower bound of  for $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$. -/
theorem outcomeProxyCondLowerBound_le_condPotentialOutcomeMean (hAna : μ {ω | A ω = !a} ≠ 0)
    (hyMin : ∀ ω, yMin ≤ Ypot a ω)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    outcomeProxyCondLowerBound μ Y W A X a yMin ≤ condPotentialOutcomeMean μ Ypot A a (!a) := by
  rw [outcomeProxyCondLowerBound_def]
  exact max_le (const_le_condPotentialOutcomeMean hA hAna hYa_int hyMin)
    (condExpEvent_outcomeProxyMinRatio_le_condPotentialOutcomeMean hProxy hHasBridge hModel a hA
      hYa_meas hYa_int hY_int hW hX hU hposW)

/-- Upper bound of  for $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$. -/
theorem condPotentialOutcomeMean_le_outcomeProxyCondUpperBound (hAna : μ {ω | A ω = !a} ≠ 0)
    (hyMax : ∀ ω, Ypot a ω ≤ yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    condPotentialOutcomeMean μ Ypot A a (!a) ≤ outcomeProxyCondUpperBound μ Y W A X a yMax := by
  rw [outcomeProxyCondUpperBound_def]
  exact le_min (condPotentialOutcomeMean_le_const hA hAna hYa_int hyMax)
    (condPotentialOutcomeMean_le_condExpEvent_outcomeProxyMaxRatio hProxy hHasBridge hModel a hA
      hYa_meas hYa_int hY_int hW hX hU hposW)

/-- Two-sided bounds for $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$. -/
theorem outcomeProxy_condPotentialOutcomeMean_bounds (hAna : μ {ω | A ω = !a} ≠ 0)
    (hyMin : ∀ ω, yMin ≤ Ypot a ω) (hyMax : ∀ ω, Ypot a ω ≤ yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    outcomeProxyCondLowerBound μ Y W A X a yMin ≤ condPotentialOutcomeMean μ Ypot A a (!a) ∧
      condPotentialOutcomeMean μ Ypot A a (!a) ≤ outcomeProxyCondUpperBound μ Y W A X a yMax :=
  ⟨outcomeProxyCondLowerBound_le_condPotentialOutcomeMean hProxy hHasBridge hModel a hA
      hYa_meas hYa_int hY_int hW hX hU hAna hyMin hposW,
    condPotentialOutcomeMean_le_outcomeProxyCondUpperBound hProxy hHasBridge hModel a hA
      hYa_meas hYa_int hY_int hW hX hU hAna hyMax hposW⟩
end CondBounds

include hProxy hHasBridge hModel in
/-- Two-sided bounds for $\theta_{\mathrm{ETT}}$. -/
theorem outcomeProxy_effectOnTreated_bounds (hA : Measurable A)
    (hY0_meas : Measurable (Ypot false)) (hY0_int : Integrable (Ypot false) (μ[|{ω | A ω = true}]))
    (hY_int : ∀ x, Integrable Y (μ[|{ω | A ω = false ∧ X ω = x}]))
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hU : ∀ u, MeasurableSet {ω | U ω = u}) (hA1 : μ {ω | A ω = true} ≠ 0)
    (hyMin : ∀ ω, yMin ≤ Ypot false ω) (hyMax : ∀ ω, Ypot false ω ≤ yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = false ∧ X ω = x}) :
    condExpEvent μ Y {ω | A ω = true} - outcomeProxyCondUpperBound μ Y W A X false yMax ≤
      effectOnTreated μ Ypot A ∧
    effectOnTreated μ Ypot A ≤
      condExpEvent μ Y {ω | A ω = true} - outcomeProxyCondLowerBound μ Y W A X false yMin := by
  have hB := outcomeProxy_condPotentialOutcomeMean_bounds hProxy hHasBridge hModel false hA
    hY0_meas hY0_int hY_int hW hX hU hA1 hyMin hyMax hposW
  simp only [Bool.not_false] at hB
  rw [effectOnTreated_def, condPotentialOutcomeMean_self_eq hModel true hA]
  exact ⟨by linarith [hB.2], by linarith [hB.1]⟩

section MarginalBounds
variable (a : Bool) (hA : Measurable A) (hYa_meas : Measurable (Ypot a))
  (hYa_int : Integrable (Ypot a) μ) (hY_int : Integrable Y μ)
  (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
  (hU : ∀ u, MeasurableSet {ω | U ω = u})
include hProxy hHasBridge hModel a hA hYa_meas hYa_int hY_int hW hX hU

/-- Lower bound of  for $\mathbb{E}[Y^{(A=a)}]$. -/
theorem outcomeProxyMarginalLowerBound_le_marginalPotentialOutcomeMean
    (hyMin : ∀ ω, yMin ≤ Ypot a ω)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    outcomeProxyMarginalLowerBound μ Y W A X a yMin ≤ marginalPotentialOutcomeMean μ Ypot a := by
  cases nonempty_fintype 𝒳
  rw [outcomeProxyMarginalLowerBound_def, marginalPotentialOutcomeMean_eq_add_obs hModel a hA
    hYa_int]
  refine max_le (add_le_add (const_mul_le_condPotentialOutcomeMean_mul hA hYa_int hyMin) le_rfl)
    (le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right
      (condExpEvent_outcomeProxyMinRatio_le_condPotentialOutcomeMean hProxy hHasBridge hModel a hA
        hYa_meas (integrable_cond hYa_int _) (fun _ ↦ integrable_cond hY_int _) hW hX hU hposW)
      measureReal_nonneg) le_rfl))
  rw [integral_indicator_div_mul_eq_sum (fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun w ↦
        condProbEvent μ {ω' | A ω' = a} {ω' | W ω' = w ∧ X ω' = x}) a hA hY_int hX,
    condExpEvent_mul_add_obs_eq_sum (outcomeProxyMinRatio μ W A X a) a hA hY_int hX]
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
    (outcomeProxy_marginal_ipw_stratum_bounds a x hA hW hX (fun w ↦ hposW w x)).1
    (condExpEvent_obs_nonneg_of_hasOutcomeBridge hHasBridge a x hA (integrable_cond hY_int _)
      hW hX hU)

/-- Upper bound of  for $\mathbb{E}[Y^{(A=a)}]$. -/
theorem marginalPotentialOutcomeMean_le_outcomeProxyMarginalUpperBound
    (hyMax : ∀ ω, Ypot a ω ≤ yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    marginalPotentialOutcomeMean μ Ypot a ≤ outcomeProxyMarginalUpperBound μ Y W A X a yMax := by
  cases nonempty_fintype 𝒳
  rw [outcomeProxyMarginalUpperBound_def, marginalPotentialOutcomeMean_eq_add_obs hModel a hA
    hYa_int]
  refine le_min (add_le_add (condPotentialOutcomeMean_mul_le_const_mul hA hYa_int hyMax) le_rfl)
    (le_trans (add_le_add (mul_le_mul_of_nonneg_right
      (condPotentialOutcomeMean_le_condExpEvent_outcomeProxyMaxRatio hProxy hHasBridge hModel a hA
        hYa_meas (integrable_cond hYa_int _) (fun _ ↦ integrable_cond hY_int _) hW hX hU hposW)
      measureReal_nonneg) le_rfl) ?_)
  rw [integral_indicator_div_mul_eq_sum (fun x ↦ Finset.univ.inf' Finset.univ_nonempty fun w ↦
        condProbEvent μ {ω' | A ω' = a} {ω' | W ω' = w ∧ X ω' = x}) a hA hY_int hX,
    condExpEvent_mul_add_obs_eq_sum (outcomeProxyMaxRatio μ W A X a) a hA hY_int hX]
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
    (outcomeProxy_marginal_ipw_stratum_bounds a x hA hW hX (fun w ↦ hposW w x)).2
    (condExpEvent_obs_nonneg_of_hasOutcomeBridge hHasBridge a x hA (integrable_cond hY_int _)
      hW hX hU)

/-- Two-sided bounds for $\mathbb{E}[Y^{(A=a)}]$. -/
theorem outcomeProxy_marginalPotentialOutcomeMean_bounds (hyMin : ∀ ω, yMin ≤ Ypot a ω)
    (hyMax : ∀ ω, Ypot a ω ≤ yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    outcomeProxyMarginalLowerBound μ Y W A X a yMin ≤ marginalPotentialOutcomeMean μ Ypot a ∧
      marginalPotentialOutcomeMean μ Ypot a ≤ outcomeProxyMarginalUpperBound μ Y W A X a yMax :=
  ⟨outcomeProxyMarginalLowerBound_le_marginalPotentialOutcomeMean hProxy hHasBridge hModel a
      hA hYa_meas hYa_int hY_int hW hX hU hyMin hposW,
    marginalPotentialOutcomeMean_le_outcomeProxyMarginalUpperBound hProxy hHasBridge hModel a
      hA hYa_meas hYa_int hY_int hW hX hU hyMax hposW⟩
end MarginalBounds

include hProxy hHasBridge hModel in
/-- Two-sided bounds for $\theta_{\mathrm{ATE}}$ from . -/
theorem outcomeProxy_averageTreatmentEffect_bounds (hA : Measurable A)
    (hYpot_meas : ∀ a, Measurable (Ypot a)) (hYpot_int : ∀ a, Integrable (Ypot a) μ)
    (hY_int : Integrable Y μ) (hW : ∀ w, MeasurableSet {ω | W ω = w})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u})
    (hyMin : ∀ a ω, yMin ≤ Ypot a ω) (hyMax : ∀ a ω, Ypot a ω ≤ yMax)
    (hposW : ∀ a w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    outcomeProxyMarginalLowerBound μ Y W A X true yMin -
      outcomeProxyMarginalUpperBound μ Y W A X false yMax ≤ averageTreatmentEffect μ Ypot ∧
    averageTreatmentEffect μ Ypot ≤ outcomeProxyMarginalUpperBound μ Y W A X true yMax -
      outcomeProxyMarginalLowerBound μ Y W A X false yMin := by
  have h1 := outcomeProxy_marginalPotentialOutcomeMean_bounds hProxy hHasBridge hModel true hA
    (hYpot_meas true) (hYpot_int true) hY_int hW hX hU (hyMin true) (hyMax true) (hposW true)
  have h0 := outcomeProxy_marginalPotentialOutcomeMean_bounds hProxy hHasBridge hModel false hA
    (hYpot_meas false) (hYpot_int false) hY_int hW hX hU (hyMin false) (hyMax false) (hposW false)
  rw [averageTreatmentEffect_def]; exact ⟨by linarith [h1.1, h0.2], by linarith [h1.2, h0.1]⟩
end OutcomeProxyBounds

section Remarks
variable {μ : Measure Ω} [IsFiniteMeasure μ]
  {Ypot : Bool → Ω → ℝ} {Y : Ω → ℝ} {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰}
  {yMin yMax : ℝ}

/-- Under $W \perp\!\!\!\perp A \mid X$, `outcomeProxyMinRatio` and `outcomeProxyMaxRatio` both
collapse to `1` (Remark 1). -/
theorem outcomeProxyRatio_eq_one_of_condIndepGiven [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] [Fintype 𝒲] [Nonempty 𝒲] (hCI : CondIndepGiven μ W A X)
    (a : Bool) (x : 𝒳) (hA : Measurable A) (hX : MeasurableSet {ω | X ω = x})
    (hpos_a : condProbEvent μ (A ⁻¹' {a}) {ω | X ω = x} ≠ 0)
    (hpos_na : condProbEvent μ (A ⁻¹' {!a}) {ω | X ω = x} ≠ 0)
    (hposW : ∀ w, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    outcomeProxyMinRatio μ W A X a x = 1 ∧ outcomeProxyMaxRatio μ W A X a x = 1 := by
  have hrat : ∀ w : 𝒲, condProbEvent μ {ω | W ω = w} {ω | A ω = !a ∧ X ω = x} /
      condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x} = 1 := fun w ↦ by
    have hw : ∀ b, condProbEvent μ (A ⁻¹' {b}) {ω | X ω = x} ≠ 0 →
        condProbEvent μ (W ⁻¹' {w}) {ω | A ω = b ∧ X ω = x} =
          condProbEvent μ (W ⁻¹' {w}) {ω | X ω = x} := fun b hb ↦ by
      simpa only [show {ω | X ω = x} ∩ A ⁻¹' {b} = {ω | A ω = b ∧ X ω = x} from by
        ext ω; simp [and_comm]] using condProbEvent_eq_of_condIndepGiven hCI hA x hX
          (measurableSet_singleton w) (measurableSet_singleton b) hb
    change condProbEvent μ (W ⁻¹' {w}) _ / condProbEvent μ (W ⁻¹' {w}) _ = 1
    rw [(hw (!a) hpos_na).trans (hw a hpos_a).symm]; exact div_self (hposW w).ne'
  exact ⟨by simp [outcomeProxyMinRatio_def, hrat], by simp [outcomeProxyMaxRatio_def, hrat]⟩

/-- Unconfounded collapse of  under $W \perp\!\!\!\perp A \mid X$: both
bounds equal $\mathbb{E}[\mathbb{E}[Y \mid A = a, X] \mid A = 1 - a]$ (Remark 1). -/
theorem outcomeProxyCondBounds_eq_of_condIndepGiven [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] [Fintype 𝒲] [Nonempty 𝒲] [Finite 𝒳]
    (hCI : CondIndepGiven μ W A X) (a : Bool) (hA : Measurable A)
    (hY_int : ∀ x, Integrable Y (μ[|{ω | A ω = a ∧ X ω = x}]))
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hAna : μ {ω | A ω = !a} ≠ 0)
    (hY_mem : ∀ ω, Y ω ∈ Set.Icc yMin yMax)
    (hpos_na : ∀ x, condProbEvent μ (A ⁻¹' {!a}) {ω | X ω = x} ≠ 0)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    outcomeProxyCondLowerBound μ Y W A X a yMin =
      condExpEvent μ (fun ω ↦ condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} ∧
    outcomeProxyCondUpperBound μ Y W A X a yMax =
      condExpEvent μ (fun ω ↦ condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} := by
  have hrat := fun x ↦ outcomeProxyRatio_eq_one_of_condIndepGiven hCI a x hA (hX x)
    (condProbEvent_arm_given_X_ne_zero_of_posW (hX x) (hposW (Classical.arbitrary 𝒲) x))
    (hpos_na x) (fun w ↦ hposW w x)
  have hbd := condExpEvent_bounds_of_mem_Icc (msA hA (!a)) hAna
    (integrable_comp_of_finite X hX fun x ↦ condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x})
    (fun ω _ ↦ condExpEvent_bounds_of_mem_Icc (msAX hA hX a (X ω))
      (measure_arm_stratum_ne_zero_of_posW (hposW (Classical.arbitrary 𝒲) (X ω)))
      (hY_int (X ω)) (fun ω' _ ↦ hY_mem ω'))
  rw [outcomeProxyCondLowerBound_def, outcomeProxyCondUpperBound_def]
  simp only [fun ω ↦ (hrat (X ω)).1, fun ω ↦ (hrat (X ω)).2, one_mul]
  exact ⟨max_eq_right hbd.1, min_eq_right hbd.2⟩

/-- Unconfounded collapse of  under $W \perp\!\!\!\perp A \mid X$: both
bounds equal the $g$-formula $\mathbb{E}[\mathbb{E}[Y \mid A = a, X]]$ and the IPW formula
$\mathbb{E}[\frac{I(A = a)}{p(A = a \mid X)} Y]$ (Remark 1). -/
theorem outcomeProxyMarginalBounds_eq_gFormula_and_ipw_of_condIndepGiven [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] [Fintype 𝒲] [Nonempty 𝒲] [Finite 𝒳]
    (hCI : CondIndepGiven μ W A X) (a : Bool) (hA : Measurable A) (hY_int : Integrable Y μ)
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hY_mem : ∀ ω, Y ω ∈ Set.Icc yMin yMax)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    outcomeProxyMarginalLowerBound μ Y W A X a yMin =
      ∫ ω, condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω} ∂μ ∧
    outcomeProxyMarginalUpperBound μ Y W A X a yMax =
      ∫ ω, condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω} ∂μ ∧
    outcomeProxyMarginalLowerBound μ Y W A X a yMin =
      ∫ ω, ({ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω /
        condProbEvent μ {ω' | A ω' = a} {ω' | X ω' = X ω}) * Y ω ∂μ ∧
    outcomeProxyMarginalUpperBound μ Y W A X a yMax =
      ∫ ω, ({ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω /
        condProbEvent μ {ω' | A ω' = a} {ω' | X ω' = X ω}) * Y ω ∂μ := by
  cases nonempty_fintype 𝒳
  have hcond_eq : ∀ w x, condProbEvent μ {ω' | A ω' = a} {ω' | W ω' = w ∧ X ω' = x} =
      condProbEvent μ {ω' | A ω' = a} {ω' | X ω' = x} := fun w x ↦ by
    have hw_ne : condProbEvent μ (W ⁻¹' {w}) {ω | X ω = x} ≠ 0 := fun h0 ↦ by
      have hmul := condProbEvent_mul_measureReal μ {ω' | W ω' = w} (hX x)
      rw [show condProbEvent μ {ω' | W ω' = w} {ω | X ω = x} = 0 from h0, zero_mul] at hmul
      have hpos := hposW w x
      rw [condProbEvent_eq_div μ (msAX hA hX a x),
        le_antisymm (hmul ▸ measureReal_mono fun _ hω ↦ ⟨hω.1.2, hω.2⟩) measureReal_nonneg,
        zero_div] at hpos; exact lt_irrefl 0 hpos
    rw [show {ω' | W ω' = w ∧ X ω' = x} = {ω' | X ω' = x} ∩ {ω' | W ω' = w} from by
      ext ω; simp [and_comm], ← condProbEvent_cond _ (hX x) (hW w), condProbEvent_eq_div _ (hW w),
      ← condProbEvent_def, ← condProbEvent_def]
    exact (condProbEvent_inter_eq_mul_of_condIndepGiven hCI x (measurableSet_singleton w)
      (measurableSet_singleton a) ▸ mul_div_cancel_left₀ _ hw_ne :
      condProbEvent μ (W ⁻¹' {w} ∩ A ⁻¹' {a}) {ω | X ω = x} /
        condProbEvent μ (W ⁻¹' {w}) {ω | X ω = x} = _)
  have hipw_eq_g : (∫ ω, ({ω' | A ω' = a}.indicator (fun _ ↦ (1 : ℝ)) ω /
      condProbEvent μ {ω' | A ω' = a} {ω' | X ω' = X ω}) * Y ω ∂μ) =
      ∫ ω, condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω} ∂μ :=
    (integral_indicator_div_mul_eq_gFormula_form (fun x ↦ condProbEvent μ {ω' | A ω' = a}
      {ω' | X ω' = x}) a hA hY_int hX).trans (integral_congr_ae (Filter.Eventually.of_forall
      fun ω ↦ by dsimp only; rw [div_self (condProbEvent_arm_given_X_ne_zero_of_posW (hX (X ω))
        (hposW (Classical.arbitrary 𝒲) (X ω))), one_mul]))
  have hstratum := fun x ↦ condExpEvent_bounds_of_mem_Icc (msAX hA hX a x)
    (measure_arm_stratum_ne_zero_of_posW (hposW (Classical.arbitrary 𝒲) x))
    (integrable_cond hY_int _) (fun ω _ ↦ hY_mem ω)
  have hg_expand : (∫ ω, condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω} ∂μ) =
      (∑ x : 𝒳, condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x} * μ.real {ω | A ω = !a ∧ X ω = x}) +
        condExpEvent μ Y {ω | A ω = a} * μ.real {ω | A ω = a} := by
    rw [condExpEvent_mul_measureReal, setIntegral_eq_sum_fibers X hX (msA hA a) hY_int.integrableOn,
      ← Finset.sum_add_distrib, integral_comp_eq_sum X hX fun x ↦
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show {ω | A ω = a} ∩ {ω | X ω = x} = {ω | A ω = a ∧ X ω = x} from by ext ω; simp,
      ← condExpEvent_mul_measureReal, measureReal_eq_sum_fibers A (msA hA) (hX x)]
    have h1 : ∀ b, {ω | X ω = x} ∩ {ω | A ω = b} = {ω | A ω = b ∧ X ω = x} :=
      fun b ↦ by ext ω; simp [and_comm]
    cases a <;> simp [h1, mul_add, add_comm]
  have htriv : ∀ c : ℝ, c * μ.real {ω | A ω = !a} =
      ∑ x : 𝒳, c * μ.real {ω | A ω = !a ∧ X ω = x} := fun c ↦ by
    rw [measureReal_eq_sum_fibers X hX (msA hA (!a)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ congrArg (c * ·) (congrArg μ.real (by ext ω; simp))
  have hlo : outcomeProxyMarginalLowerBound μ Y W A X a yMin =
      ∫ ω, condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω} ∂μ := by
    rw [outcomeProxyMarginalLowerBound_def]; simp only [hcond_eq, Finset.sup'_const, hipw_eq_g]
    exact max_eq_right (hg_expand ▸ htriv yMin ▸ add_le_add (Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_right (hstratum x).1 measureReal_nonneg) le_rfl)
  have hhi : outcomeProxyMarginalUpperBound μ Y W A X a yMax =
      ∫ ω, condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω} ∂μ := by
    rw [outcomeProxyMarginalUpperBound_def]; simp only [hcond_eq, Finset.inf'_const, hipw_eq_g]
    exact min_eq_right (hg_expand ▸ htriv yMax ▸ add_le_add (Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_right (hstratum x).2 measureReal_nonneg) le_rfl)
  exact ⟨hlo, hhi, hlo.trans hipw_eq_g.symm, hhi.trans hipw_eq_g.symm⟩

/-- Outcome bridge function bounded below by $h'_m \le h(w, a, x)$ (Remark 2). -/
def IsBoundedBelowOutcomeBridgeFunction (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲) (A : Ω → Bool)
    (X : Ω → 𝒳) (U : Ω → 𝒰) (h : 𝒲 → Bool → 𝒳 → ℝ) (h'm : ℝ) : Prop :=
  (∀ w a x, h'm ≤ h w a x) ∧ ∀ a x u, condExpEvent μ Y {ω | A ω = a ∧ X ω = x ∧ U ω = u} =
    condExpEvent μ (fun ω ↦ h (W ω) a (X ω)) {ω | A ω = a ∧ X ω = x ∧ U ω = u}
/-- Definitional unfolding of `IsBoundedBelowOutcomeBridgeFunction`. -/
theorem isBoundedBelowOutcomeBridgeFunction_def (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲)
    (A : Ω → Bool) (X : Ω → 𝒳) (U : Ω → 𝒰) (h : 𝒲 → Bool → 𝒳 → ℝ) (h'm : ℝ) :
    IsBoundedBelowOutcomeBridgeFunction μ Y W A X U h h'm = ((∀ w a x, h'm ≤ h w a x) ∧ ∀ a x u,
      condExpEvent μ Y {ω | A ω = a ∧ X ω = x ∧ U ω = u} =
        condExpEvent μ (fun ω ↦ h (W ω) a (X ω)) {ω | A ω = a ∧ X ω = x ∧ U ω = u}) := by rfl
/-- Characterization of `IsBoundedBelowOutcomeBridgeFunction`. -/
@[simp, grind =] theorem isBoundedBelowOutcomeBridgeFunction_iff {μ : Measure Ω} {Y : Ω → ℝ}
    {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰} {h : 𝒲 → Bool → 𝒳 → ℝ} {h'm : ℝ} :
    IsBoundedBelowOutcomeBridgeFunction μ Y W A X U h h'm ↔ (∀ w a x, h'm ≤ h w a x) ∧ ∀ a x u,
      condExpEvent μ Y {ω | A ω = a ∧ X ω = x ∧ U ω = u} =
        condExpEvent μ (fun ω ↦ h (W ω) a (X ω)) {ω | A ω = a ∧ X ω = x ∧ U ω = u} := Iff.rfl

/-- Non-negative shifted outcome bridge $h(w, a, x) + |\min(h'_m, 0)|$ (Remark 2). -/
theorem isOutcomeBridgeFunction_add_abs_min {h : 𝒲 → Bool → 𝒳 → ℝ} {h'm : ℝ}
    (hBridge : IsBoundedBelowOutcomeBridgeFunction μ Y W A X U h h'm)
    (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    [Finite 𝒲] [Finite 𝒳] (hY_int : ∀ a x u, Integrable Y (μ[|{ω | A ω = a ∧ X ω = x ∧ U ω = u}])) :
    IsOutcomeBridgeFunction μ (fun ω ↦ Y ω + |min h'm 0|) W A X U
      (fun w a x ↦ h w a x + |min h'm 0|) := by
  refine isOutcomeBridgeFunction_iff.mpr ⟨fun w a x ↦ by
    linarith [min_le_left h'm 0, neg_abs_le (min h'm 0), hBridge.1 w a x], fun a x u ↦ ?_⟩
  by_cases hμ : μ {ω | A ω = a ∧ X ω = x ∧ U ω = u} = 0
  · simp [condExpEvent_def, cond_eq_zero_of_meas_eq_zero hμ]
  · have := cond_isProbabilityMeasure (μ := μ) hμ
    rw [condExpEvent_def, condExpEvent_def, integral_add (hY_int a x u) (integrable_const _),
      integral_add (integrable_comp_of_finite (fun ω ↦ (W ω, X ω)) (fun ⟨w, x'⟩ ↦
        set_pair_eq_inter W X w x' ▸ msWX hW hX w x') (fun p ↦ h p.1 a p.2)) (integrable_const _)]
    exact congrArg (· + _) (by simpa only [condExpEvent_def] using hBridge.2 a x u)

/-- Weakened control-arm outcome bridge condition $\mathbb{E}[Y \mid A = 0, X, U] =
\mathbb{E}[h(W, X) \mid X, U]$ (Remark 3). -/
def IsControlOutcomeBridgeFunction (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲) (A : Ω → Bool)
    (X : Ω → 𝒳) (U : Ω → 𝒰) (h : 𝒲 → 𝒳 → ℝ) : Prop :=
  (∀ w x, 0 ≤ h w x) ∧ ∀ x u, condExpEvent μ Y {ω | A ω = false ∧ X ω = x ∧ U ω = u} =
    condExpEvent μ (fun ω ↦ h (W ω) (X ω)) {ω | X ω = x ∧ U ω = u}
/-- Definitional unfolding of `IsControlOutcomeBridgeFunction`. -/
theorem isControlOutcomeBridgeFunction_def (μ : Measure Ω) (Y : Ω → ℝ) (W : Ω → 𝒲) (A : Ω → Bool)
    (X : Ω → 𝒳) (U : Ω → 𝒰) (h : 𝒲 → 𝒳 → ℝ) :
    IsControlOutcomeBridgeFunction μ Y W A X U h = ((∀ w x, 0 ≤ h w x) ∧ ∀ x u,
      condExpEvent μ Y {ω | A ω = false ∧ X ω = x ∧ U ω = u} =
        condExpEvent μ (fun ω ↦ h (W ω) (X ω)) {ω | X ω = x ∧ U ω = u}) := by rfl
/-- Characterization of `IsControlOutcomeBridgeFunction`. -/
@[simp, grind =] theorem isControlOutcomeBridgeFunction_iff {μ : Measure Ω} {Y : Ω → ℝ}
    {W : Ω → 𝒲} {A : Ω → Bool} {X : Ω → 𝒳} {U : Ω → 𝒰} {h : 𝒲 → 𝒳 → ℝ} :
    IsControlOutcomeBridgeFunction μ Y W A X U h ↔ (∀ w x, 0 ≤ h w x) ∧ ∀ x u,
      condExpEvent μ Y {ω | A ω = false ∧ X ω = x ∧ U ω = u} =
        condExpEvent μ (fun ω ↦ h (W ω) (X ω)) {ω | X ω = x ∧ U ω = u} := Iff.rfl

variable [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲] [Fintype 𝒲] [Nonempty 𝒲]
  [Finite 𝒳] [Finite 𝒰]
/-- Shifted bounds for $\mathbb{E}[Y^{(A=a)} \mid A = 1-a]$ with lower-bounded bridge $h \ge h'_m$
(Remark 2). -/
theorem boundedBelowOutcomeProxy_condPotentialOutcomeMean_bounds {h : 𝒲 → Bool → 𝒳 → ℝ} {h'm : ℝ}
    (hProxy : IsOutcomeConfoundingProxy μ W A X U)
    (hBridge : IsBoundedBelowOutcomeBridgeFunction μ Y W A X U h h'm)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (a : Bool) (hA : Measurable A)
    (hYa_meas : Measurable (Ypot a)) (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hY_int : Integrable Y μ) (hW : ∀ w, MeasurableSet {ω | W ω = w})
    (hX : ∀ x, MeasurableSet {ω | X ω = x}) (hU : ∀ u, MeasurableSet {ω | U ω = u})
    (hAna : μ {ω | A ω = !a} ≠ 0)
    (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = a ∧ X ω = x}) :
    condExpEvent μ (fun ω ↦ outcomeProxyMinRatio μ W A X a (X ω) *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} + |min h'm 0| *
      (condExpEvent μ (fun ω ↦ outcomeProxyMinRatio μ W A X a (X ω)) {ω | A ω = !a} - 1) ≤
      condPotentialOutcomeMean μ Ypot A a (!a) ∧
    condPotentialOutcomeMean μ Ypot A a (!a) ≤
      condExpEvent μ (fun ω ↦ outcomeProxyMaxRatio μ W A X a (X ω) *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} + |min h'm 0| *
      (condExpEvent μ (fun ω ↦ outcomeProxyMaxRatio μ W A X a (X ω)) {ω | A ω = !a} - 1) := by
  let hm : ℝ := |min h'm 0|
  have hBounds := outcomeProxy_ratio_bounds_aux (Ypot := fun b ω ↦ Ypot b ω + hm) hProxy
    (hasOutcomeBridgeFunction_iff.mpr ⟨fun w b x ↦ h w b x + hm,
      isOutcomeBridgeFunction_add_abs_min hBridge hW hX fun _ _ _ ↦ integrable_cond hY_int _⟩)
    ⟨fun b ↦ (hModel.condIndep_outcome b).comp (measurable_id.add measurable_const) measurable_id,
      hModel.positivity, fun ω b hb ↦ by rw [hModel.consistency ω b hb]⟩
    a hA (hYa_meas.add measurable_const) (hYa_int.add (integrable_const hm))
    (fun _ ↦ (integrable_cond hY_int _).add (integrable_const hm)) hW hX hU hposW
  have hadd : ∀ (f : Ω → ℝ) (s : Set Ω), μ s ≠ 0 → Integrable f (μ[|s]) →
      condExpEvent μ (fun ω ↦ f ω + hm) s = condExpEvent μ f s + hm := fun _ s hs hf ↦ by
    have := cond_isProbabilityMeasure (μ := μ) hs
    rw [condExpEvent_def, condExpEvent_def, integral_add hf (integrable_const hm), integral_const,
      probReal_univ, one_smul]
  have hRatio : ∀ r : 𝒳 → ℝ, condExpEvent μ (fun ω ↦ r (X ω) *
      condExpEvent μ (fun ω' ↦ Y ω' + hm) {ω' | A ω' = a ∧ X ω' = X ω}) {ω | A ω = !a} =
      condExpEvent μ (fun ω ↦ r (X ω) * condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω})
        {ω | A ω = !a} + hm * condExpEvent μ (fun ω ↦ r (X ω)) {ω | A ω = !a} := fun r ↦ by
    have hfun : (fun ω ↦ r (X ω) * condExpEvent μ (fun ω' ↦ Y ω' + hm)
        {ω' | A ω' = a ∧ X ω' = X ω}) = fun ω ↦ r (X ω) *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = X ω} + hm * r (X ω) := funext fun ω ↦ by
      rw [hadd Y _ (measure_arm_stratum_ne_zero_of_posW (hposW (Classical.arbitrary 𝒲) (X ω)))
        (integrable_cond hY_int _)]; ring
    rw [condExpEvent_def, hfun, integral_add (integrable_comp_of_finite X hX fun x ↦ r x *
        condExpEvent μ Y {ω' | A ω' = a ∧ X ω' = x}) (integrable_comp_of_finite X hX fun x ↦
        hm * r x), integral_const_mul, ← condExpEvent_def, ← condExpEvent_def]
  rw [show condPotentialOutcomeMean μ (fun b ω ↦ Ypot b ω + hm) A a (!a) =
      condPotentialOutcomeMean μ Ypot A a (!a) + hm from by
      rw [condPotentialOutcomeMean_def, condPotentialOutcomeMean_def]; exact hadd _ _ hAna hYa_int,
    hRatio (outcomeProxyMinRatio μ W A X a), hRatio (outcomeProxyMaxRatio μ W A X a)] at hBounds
  exact ⟨by linarith [hBounds.1], by linarith [hBounds.2]⟩

section ControlBridgeBounds
variable {h : 𝒲 → 𝒳 → ℝ} (hProxy : IsOutcomeConfoundingProxy μ W A X U)
  (hControl : IsControlOutcomeBridgeFunction μ Y W A X U h)
  (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (hA : Measurable A)
  (hY0_meas : Measurable (Ypot false)) (hY0_int : Integrable (Ypot false) (μ[|{ω | A ω = true}]))
  (hY_int : ∀ x, Integrable Y (μ[|{ω | A ω = false ∧ X ω = x}]))
  (hW : ∀ w, MeasurableSet {ω | W ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
  (hU : ∀ u, MeasurableSet {ω | U ω = u}) (hA1 : μ {ω | A ω = true} ≠ 0)
  (hyMin : ∀ ω, yMin ≤ Ypot false ω) (hyMax : ∀ ω, Ypot false ω ≤ yMax)
  (hposW : ∀ w x, 0 < condProbEvent μ {ω | W ω = w} {ω | A ω = false ∧ X ω = x})
include hProxy hControl hModel hA hY0_meas hY0_int hY_int hW hX hU hA1 hyMin hyMax hposW

/-- Two-sided bounds for $\mathbb{E}[Y^{(A=0)} \mid A = 1]$ under `IsControlOutcomeBridgeFunction`
(Remark 3). -/
theorem controlOutcomeProxy_condPotentialOutcomeMean_bounds :
    outcomeProxyCondLowerBound μ Y W A X false yMin ≤
      condPotentialOutcomeMean μ Ypot A false true ∧
    condPotentialOutcomeMean μ Ypot A false true ≤
      outcomeProxyCondUpperBound μ Y W A X false yMax := by
  let Y_aux : Ω → ℝ := fun ω ↦ if A ω = false then Y ω else 0
  let Ypot_aux : Bool → Ω → ℝ := fun b ↦ Bool.rec (Ypot false) (fun _ ↦ 0) b
  let h_aux : 𝒲 → Bool → 𝒳 → ℝ := fun w b x ↦ if b = false then h w x else 0
  have hBridge_aux : IsOutcomeBridgeFunction μ Y_aux W A X U h_aux := by
    refine isOutcomeBridgeFunction_iff.mpr
      ⟨fun w b x ↦ by cases b <;> simp [h_aux, hControl.1 w x], fun b x u ↦ ?_⟩
    cases b
    · rw [condExpEvent_congr_on (msAXU hA hX hU false x u) (g := Y)
        (fun _ hω ↦ by simp [Y_aux, hω.1])]
      change condExpEvent μ Y _ = condExpEvent μ (fun ω ↦ h (W ω) (X ω)) _
      by_cases hμ_xu : μ {ω | X ω = x ∧ U ω = u} = 0
      · have h0 : μ {ω | A ω = false ∧ X ω = x ∧ U ω = u} = 0 :=
          measure_mono_null (fun _ hω ↦ hω.2) hμ_xu
        simp [condExpEvent_def, cond_eq_zero_of_meas_eq_zero h0]
      · have hxu : MeasurableSet {ω | X ω = x ∧ U ω = u} := (hX x).inter (hU u)
        rw [hControl.2 x u, condExpEvent_congr_on hxu (g := fun ω ↦ h (W ω) x)
            (fun _ hω ↦ by rw [hω.1]), condExpEvent_congr_on (msAXU hA hX hU false x u)
            (g := fun ω ↦ h (W ω) x) (fun _ hω ↦ by rw [hω.2.1]),
          condExpEvent_comp_eq_sum μ W hW (fun w ↦ h w x),
          condExpEvent_comp_eq_sum μ W hW (fun w ↦ h w x)]
        refine Finset.sum_congr rfl fun w _ ↦ congrArg (h w x * ·) ?_
        have hw := condProbEvent_eq_of_condIndepGiven (isOutcomeConfoundingProxy_iff.mp hProxy) hA
          (x, u) (set_pair_eq_inter X U x u ▸ hxu) (measurableSet_singleton w)
          (measurableSet_singleton false)
          (by rw [set_pair_eq_inter]; exact (hModel.positivity false x u hμ_xu).ne')
        rw [set_pair_inter_arm_eq, set_pair_eq_inter] at hw; exact hw.symm
    · exact condExpEvent_congr_on (msAXU hA hX hU true x u) fun _ hω ↦ by simp [Y_aux, h_aux, hω.1]
  simpa only [outcomeProxyCondLowerBound_def, outcomeProxyCondUpperBound_def,
      show ∀ x, condExpEvent μ Y_aux {ω | A ω = false ∧ X ω = x} =
        condExpEvent μ Y {ω | A ω = false ∧ X ω = x} from fun x ↦
        condExpEvent_congr_on (msAX hA hX false x) fun _ hω ↦ by simp [Y_aux, hω.1],
      show condPotentialOutcomeMean μ Ypot_aux A false (!false) =
        condPotentialOutcomeMean μ Ypot A false true from by
        rw [condPotentialOutcomeMean_def, condPotentialOutcomeMean_def]; rfl]
    using outcomeProxy_condPotentialOutcomeMean_bounds (Ypot := Ypot_aux) hProxy
      (hasOutcomeBridgeFunction_iff.mpr ⟨h_aux, hBridge_aux⟩)
      ⟨fun b ↦ Bool.rec (hModel.condIndep_outcome false)
          ((hModel.condIndep_outcome false).comp measurable_const measurable_id) b,
        hModel.positivity, fun ω b hb ↦ by
          cases b <;> simp [Ypot_aux, Y_aux, hb, hModel.consistency ω false]⟩
      false hA hY0_meas hY0_int (fun x ↦ (hY_int x).congr
        (ae_cond_of_forall_mem (msAX hA hX false x) fun _ hω ↦ by simp [Y_aux, hω.1]))
      hW hX hU hA1 hyMin hyMax hposW

/-- Two-sided bounds for $\theta_{\mathrm{ETT}}$ under `IsControlOutcomeBridgeFunction`
(Remark 3). -/
theorem controlOutcomeProxy_effectOnTreated_bounds :
    condExpEvent μ Y {ω | A ω = true} - outcomeProxyCondUpperBound μ Y W A X false yMax ≤
      effectOnTreated μ Ypot A ∧
    effectOnTreated μ Ypot A ≤
      condExpEvent μ Y {ω | A ω = true} - outcomeProxyCondLowerBound μ Y W A X false yMin := by
  have hB := controlOutcomeProxy_condPotentialOutcomeMean_bounds hProxy hControl hModel hA
    hY0_meas hY0_int hY_int hW hX hU hA1 hyMin hyMax hposW
  rw [effectOnTreated_def, condPotentialOutcomeMean_self_eq hModel true hA]
  exact ⟨by linarith [hB.2], by linarith [hB.1]⟩
end ControlBridgeBounds

/-- Multi-proxy intersection bounds over a finite family of outcome confounding proxies $W_k$
(Remark 4). -/
theorem multiOutcomeProxy_condPotentialOutcomeMean_bounds {𝒦 : Type*} [Fintype 𝒦] [Nonempty 𝒦]
    {W : 𝒦 → Ω → 𝒲} (hProxy : ∀ k, IsOutcomeConfoundingProxy μ (W k) A X U)
    (hHasBridge : ∀ k, HasOutcomeBridgeFunction μ Y (W k) A X U)
    (hModel : IsLatentExchangeableModel μ Ypot Y A X U) (a : Bool) (hA : Measurable A)
    (hYa_meas : Measurable (Ypot a)) (hYa_int : Integrable (Ypot a) (μ[|{ω | A ω = !a}]))
    (hY_int : ∀ x, Integrable Y (μ[|{ω | A ω = a ∧ X ω = x}]))
    (hW : ∀ k w, MeasurableSet {ω | W k ω = w}) (hX : ∀ x, MeasurableSet {ω | X ω = x})
    (hU : ∀ u, MeasurableSet {ω | U ω = u}) (hAna : μ {ω | A ω = !a} ≠ 0)
    (hyMin : ∀ ω, yMin ≤ Ypot a ω) (hyMax : ∀ ω, Ypot a ω ≤ yMax)
    (hposW : ∀ k w x, 0 < condProbEvent μ {ω | W k ω = w} {ω | A ω = a ∧ X ω = x}) :
    (Finset.univ.sup' Finset.univ_nonempty fun k ↦
      outcomeProxyCondLowerBound μ Y (W k) A X a yMin) ≤ condPotentialOutcomeMean μ Ypot A a (!a) ∧
    condPotentialOutcomeMean μ Ypot A a (!a) ≤
      (Finset.univ.inf' Finset.univ_nonempty fun k ↦
        outcomeProxyCondUpperBound μ Y (W k) A X a yMax) := by
  have hB := fun k ↦ outcomeProxy_condPotentialOutcomeMean_bounds (hProxy k) (hHasBridge k) hModel
    a hA hYa_meas hYa_int hY_int (hW k) hX hU hAna hyMin hyMax (hposW k)
  exact ⟨(Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun k _ ↦ (hB k).1,
    (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ ↦ (hB k).2⟩
end Remarks
end
end Papers.arxiv_2304_04374
