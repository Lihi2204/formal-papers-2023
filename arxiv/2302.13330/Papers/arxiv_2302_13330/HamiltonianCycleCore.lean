module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.DifferentialEquationMethod
public import Papers.arxiv_2302_13330.HamiltonianDeferred
public import Papers.arxiv_2302_13330.HamiltonianODECore
public import Papers.arxiv_2302_13330.PerfectMatchingCore

/-!
# Section 5.1 State Process, Chernoff Red-Load Tail, and Per-Tuple Fiber Step Expectation

Valid-history state process `(X, Y, R)`, Chernoff red-load boundedness (`hamGood_compl_prob_le`),
and exact fiber-averaged one-step expectation per sampled `k`-tuple (`ham_fiber_step_avg`) under
standard Lean axioms for *Power of $k$ Choices in the Semi-Random Graph Process* by Paweł Prałat
and Harjas Singh (`arXiv:2302.13330`).

## Main declarations

* `hamYHist`, `hamTrajY`, `hamBeta`, `hamDelta`, `hamStepGood`, `hamGood`: Section 5.1 state process
  and step-boundedness events.
* `ham_fiber_bad_prob_le`, `hamGood_compl_prob_le`: Chernoff red-load tail probability bounds.
* `ham_fiber_step_avg`: exact fiber-average step expectation across Cases A--E.

## Source correspondence

Source file: `main.tex`:
* Section 5.1 (`\label{sec:ham_upperbound}`, lines 522--648).

## Formalization Notes

* None in Section 5.1.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter Graph MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: State Process `hamTrajY`, Good Event `hamGood`, and Chernoff Tail -/

section GoodEventAndChernoff

/-- History-level `(X(t), Y(t), R(t))` guarded by `hamValidHist` (so bounded in `[0, n]` on all
histories). -/
noncomputable def hamYHist {n t : ℕ} [NeZero n] (j : Fin 3)
    (hist : Fin t → Fin n × Fin n) : ℝ :=
  if hamValidHist hist then
    match j with
    | 0 => hamX hist
    | 1 => hamY hist
    | 2 => hamR hist
  else 0

theorem hamYHist_of_valid {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hv : hamValidHist hist) (j : Fin 3) :
    hamYHist j hist = match j with | 0 => hamX hist | 1 => hamY hist | 2 => hamR hist := by
  unfold hamYHist; rw [ite_eq_left hv]; fin_cases j <;> rfl

theorem hamYHist_of_not_valid {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hnv : ¬ hamValidHist hist) (j : Fin 3) :
    hamYHist j hist = 0 := by
  unfold hamYHist; exact ite_eq_right hnv

/-- Trajectory-level `(X(t), Y(t), R(t))` process on `ℕ → StepSample n k`. -/
noncomputable def hamTrajY (n k : ℕ) [NeZero n] : Fin 3 → ℕ → (ℕ → StepSample n k) → ℝ :=
  fun j t ω ↦ hamYHist j (SemiRandomStrategy.trajEdgePrefix t ω)

theorem hamTrajY_apply {n k : ℕ} [NeZero n] (j : Fin 3) (t : ℕ) (ω : ℕ → StepSample n k) :
    hamTrajY n k j t ω = hamYHist j (SemiRandomStrategy.trajEdgePrefix t ω) := (rfl)

theorem hamDeferredEquiv_hamYHist_eq {n t : ℕ} [NeZero n] (j : Fin 3)
    {h₁ h₂ : Fin t → Fin n × Fin n} (heq : hamDeferredEquiv t h₁ h₂) :
    hamYHist j h₁ = hamYHist j h₂ := by
  by_cases hv₁ : hamValidHist h₁
  · have hv₂ := (hamDeferredEquiv_valid_iff heq).mp hv₁
    rw [hamYHist_of_valid hv₁, hamYHist_of_valid hv₂]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact hamDeferredEquiv_hamX_eq heq
    · exact hamDeferredEquiv_hamY_eq heq
    · exact hamDeferredEquiv_hamR_eq heq
  · have hv₂ : ¬ hamValidHist h₂ := fun h2 ↦ hv₁ ((hamDeferredEquiv_valid_iff heq).mpr h2)
    unfold hamYHist; rw [ite_eq_right hv₁, ite_eq_right hv₂]

theorem stronglyAdapted_hamTrajY (n k : ℕ) [NeZero n] (j : Fin 3) :
    StronglyAdapted (hamDeferredFiltration n k) (hamTrajY n k j) := fun t ↦ by
  let f : Quotient (hamDeferredSetoid n t) → ℝ :=
    Quotient.lift (hamYHist j) fun _ _ heq ↦
      hamDeferredEquiv_hamYHist_eq j ((hamDeferredSetoid_r _ _).mp heq)
  have hm : Measurable[hamDeferredFiltration n k t] (hamTrajY n k j t) := by
    rw [hamDeferredFiltration_seq]
    refine fun A _ ↦ ⟨f ⁻¹' A, trivial, ?_⟩
    ext ω
    simp [f, hamDeferredKey_apply, hamTrajY]
  exact hm.stronglyMeasurable

theorem hamYHist_bounds {n t : ℕ} [NeZero n] (j : Fin 3) (hist : Fin t → Fin n × Fin n) :
    0 ≤ hamYHist j hist ∧ hamYHist j hist ≤ n := by
  by_cases hv : hamValidHist hist
  · rw [hamYHist_of_valid hv]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact hamX_bounds hv
    · exact hamY_bounds hv
    · exact ⟨(hamR_bounds hv).1, (hamR_bounds hv).2.1.trans (hamX_bounds hv).2⟩
  · simp [hamYHist, hv]

theorem hamTrajY_abs_step_le {n k : ℕ} [NeZero n] (j : Fin 3) (t : ℕ) (ω : ℕ → StepSample n k) :
    |hamTrajY n k j (t + 1) ω - hamTrajY n k j t ω| ≤ n := by
  obtain ⟨h10, h1n⟩ := hamYHist_bounds j (SemiRandomStrategy.trajEdgePrefix (t + 1) ω)
  obtain ⟨h00, h0n⟩ := hamYHist_bounds j (SemiRandomStrategy.trajEdgePrefix t ω)
  exact abs_le.mpr ⟨by dsimp [hamTrajY]; linarith, by dsimp [hamTrajY]; linarith⟩

/-- Step bound `β(n) = (log n)^2`. -/
noncomputable def hamBeta (n : ℕ) : ℝ := (Real.log n) ^ 2
theorem hamBeta_def (n : ℕ) : hamBeta n = (Real.log n) ^ 2 := (rfl)

/-- Trend error bound `δ_k(n, ε) = (60 k 3^k + 25) / (ε^2 n)`. -/
noncomputable def hamDelta (k n : ℕ) (ε : ℝ) : ℝ :=
  (60 * (k : ℝ) * (3 : ℝ) ^ k + 25) / (ε ^ 2 * n)
theorem hamDelta_def (k n : ℕ) (ε : ℝ) :
    hamDelta k n ε = (60 * (k : ℝ) * (3 : ℝ) ^ k + 25) / (ε ^ 2 * n) := (rfl)

/-- Single-step good event `|Y_j(t + 1) - Y_j(t)| ≤ (log n)^2` for `j ∈ {0, 1, 2}`. -/
def hamStepGood (n k t : ℕ) [NeZero n] : Set (ℕ → StepSample n k) :=
  {ω | ∀ j : Fin 3, |hamTrajY n k j (t + 1) ω - hamTrajY n k j t ω| ≤ hamBeta n}

@[simp, grind =]
theorem hamStepGood_iff {n k t : ℕ} [NeZero n] {ω : ℕ → StepSample n k} :
    ω ∈ hamStepGood n k t ↔
      ∀ j : Fin 3, |hamTrajY n k j (t + 1) ω - hamTrajY n k j t ω| ≤ hamBeta n := (Iff.rfl)

/-- Uniform good event up to `3 * n` inside `{hamY 0 t / n < 1 - ε / 3}`. -/
def hamGood (n k : ℕ) [NeZero n] (ε : ℝ) : Set (ℕ → StepSample n k) :=
  {ω | ∀ t < 3 * n, hamTrajY n k 0 t ω / n < 1 - ε / 3 → ω ∈ hamStepGood n k t}

theorem hamStepGood_measurable (n k t : ℕ) [NeZero n] :
    MeasurableSet[(hamDeferredFiltration n k) (t + 1)] (hamStepGood n k t) := by
  rw [show hamStepGood n k t = ⋂ j : Fin 3,
      {ω | |hamTrajY n k j (t + 1) ω - hamTrajY n k j t ω| ≤ hamBeta n} from by ext ω; simp]
  exact MeasurableSet.iInter fun j ↦ measurableSet_le (continuous_abs.measurable.comp
    ((stronglyAdapted_hamTrajY n k j (t + 1)).measurable.sub
      (((stronglyAdapted_hamTrajY n k j t).mono
        ((hamDeferredFiltration n k).mono (Nat.le_succ t))).measurable))) measurable_const

theorem hamGood_subset_stepGood {n k t : ℕ} [NeZero n] {ε : ℝ} {ω : ℕ → StepSample n k}
    (hω : ω ∈ hamGood n k ε)
    (ht : (t : WithTop ℕ) < domainExitTime n (hamODEDomain ε) (hamTrajY n k) ω) :
    ω ∈ hamStepGood n k t := by
  have hmem := (lt_domainExitTime_iff.mp ht) t le_rfl
  rw [scaledState_apply, mem_hamODEDomain] at hmem
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  exact hω t (by exact_mod_cast (div_lt_iff₀ hn_pos).mp hmem.2.1) hmem.2.2.2.1

theorem hamDeferredKey_out_equiv {n k t : ℕ} [NeZero n] (ω : ℕ → StepSample n k) :
    hamDeferredEquiv t (hamDeferredKey (n := n) (k := k) t ω).out
      (SemiRandomStrategy.trajEdgePrefix t ω) :=
  (hamDeferredSetoid_r _ _).mp <| Quotient.exact <|
    (Quotient.out_eq (hamDeferredKey (n := n) (k := k) t ω)).trans (hamDeferredKey_apply t ω)

/-- Canonical valid edge history in the deferred fiber of `hist` with red-target map `f`. -/
noncomputable abbrev hamFib {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist)
    (f : hamRedFinset (hamStateOfHist hist) → hamOutFinset (hamStateOfHist hist)) :
    Fin t → Fin n × Fin n :=
  ((hamFiberEquiv hvalid).symm f).1

private lemma hamStep_abs_le_of_hitCount_le {n t : ℕ} [NeZero n]
    {hist : Fin t → Fin n × Fin n} (hvalid : hamValidHist hist)
    (f : hamRedFinset (hamStateOfHist hist) → hamOutFinset (hamStateOfHist hist))
    {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hgood : ∀ v ∈ hamOutFinset (hamStateOfHist hist), (pmHits f v : ℝ) ≤ B₀)
    {u v : Fin n} (hleg : (hamStateOfHist (hamFib hvalid f)).isLegalEdge u v = true) (j : Fin 3) :
    let h_f := hamFib hvalid f
    let h' := Fin.snoc (α := fun _ ↦ Fin n × Fin n) h_f (u, v)
    |hamYHist j h' - hamYHist j h_f| ≤ max 2 (2 * B₀ + 1) := by
  dsimp only
  set h_f := hamFib hvalid f
  set h' := Fin.snoc (α := fun _ ↦ Fin n × Fin n) h_f (u, v)
  have hv_f : hamValidHist h_f :=
    (hamDeferredEquiv_valid_iff ((hamFiberEquiv hvalid).symm f).2).mpr hvalid
  have hv' : hamValidHist h' := (hamValidHist_snoc h_f (u, v)).mpr ⟨hv_f, hleg⟩
  rw [hamYHist_of_valid hv', hamYHist_of_valid hv_f]
  have hall_load : ∀ w : Fin n, ((hamStateOfHist h_f).redLoad w : ℝ) ≤ B₀ := fun w ↦ by
    rw [hamFiberEquiv_symm_redLoad hvalid f w]
    change (pmHits f w : ℝ) ≤ B₀
    by_cases hw : w ∈ hamOutFinset (hamStateOfHist hist)
    · exact hgood w hw
    · have h0 : pmHits f w = 0 := Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun g _ h ↦ hw (h ▸ (f g).2))
      rw [h0, Nat.cast_zero]; exact hB₀
  set st_f := hamStateOfHist h_f
  have h2_le : (2 : ℝ) ≤ max 2 (2 * B₀ + 1) := le_max_left _ _
  have hB_le : 2 * B₀ + 1 ≤ max 2 (2 * B₀ + 1) := le_max_right _ _
  by_cases hU : st_f.isUnsat u = true
  · have hvU : st_f.isUnsat v = true := by simpa [HamState.isLegalEdge_def, hU] using hleg
    obtain ⟨dx, dy, dr⟩ := hamStep_caseA_delta (t := t) hU hvU
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [dx, abs_zero]; linarith
    · rw [dy]; split_ifs <;> [rw [abs_zero]; rw [abs_of_pos two_pos]] <;> linarith
    · rw [dr, abs_zero]; linarith
  · have hUf := Bool.eq_false_iff.mpr hU
    by_cases hM : st_f.isMatched u = true
    · have hv_hd : v = st_f.path.head (hamValidHist_state_spec hv_f).1 := by
        rcases List.exists_cons_of_ne_nil
          (show st_f.path ≠ [] from (hamValidHist_state_spec hv_f).1) with ⟨hd, _, hp⟩
        have hvh : v = hd := by simpa [HamState.isLegalEdge_def, hUf, hM, hp] using hleg
        have hhd : st_f.path.head (hamValidHist_state_spec hv_f).1 = hd := by
          generalize_proofs pf; revert pf; rw [hp]; intro _; rfl
        exact hvh.trans hhd.symm
      obtain ⟨w, _, _, _, dx, dy, dr⟩ := hamStep_caseB_delta hv_f hUf hM hv_hd
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · rw [dx, abs_of_pos two_pos]; exact h2_le
      · rw [dy, abs_neg, abs_of_pos two_pos]; exact h2_le
      · rw [dr, abs_neg, Nat.cast_add, abs_of_nonneg (by positivity)]
        linarith [hall_load u, hall_load w]
    · have hMf := Bool.eq_false_iff.mpr hM
      by_cases hG : st_f.isGreen u = true
      · have hct : st_f.caseCTarget u = some v := by
          simpa [HamState.isLegalEdge_def, hUf, hMf, hG] using hleg
        obtain ⟨_, z, _, _, _, hcU, hcM⟩ := hamStep_caseC_delta hv_f hUf hMf hG hct
        by_cases hzU : st_f.isUnsat z = true
        · obtain ⟨_, dx, dy, dr⟩ := hcU hzU
          rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
          · rw [dx, abs_one]; linarith
          · rw [dy, abs_zero]; linarith
          · rw [dr, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; linarith [hall_load z]
        · obtain ⟨q, _, _, _, _, _, dx, dy, dr⟩ := hcM (Bool.eq_false_iff.mpr hzU)
          rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
          · rw [dx, abs_of_pos two_pos]; exact h2_le
          · rw [dy, abs_neg, abs_of_pos two_pos]; exact h2_le
          · rw [dr, abs_neg, Nat.cast_add, abs_of_nonneg (by positivity)]
            linarith [hall_load z, hall_load q]
      · have hGf := Bool.eq_false_iff.mpr hG
        by_cases hP : (st_f.isPermissible u && decide (st_f.path.length < n)) = true
        · obtain ⟨dx, dy, dr⟩ := hamStep_caseD_delta (v := v) hv_f hUf hMf hGf hP
          rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
          · rw [dx, abs_zero]; linarith
          · rw [dy, abs_zero]; linarith
          · rw [dr, abs_one]; linarith
        · obtain ⟨dx, dy, dr⟩ :=
            hamStep_caseE_delta (v := v) hUf hMf hGf (Bool.eq_false_iff.mpr hP)
          rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
            [rw [dx]; rw [dy]; rw [dr]] <;> rw [abs_zero] <;> linarith

theorem ham_fiber_bad_prob_le {n k : ℕ} [NeZero n] [NeZero k] {ε : ℝ}
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (hlog : 28 ≤ Real.log n)
    (hlog2 : 27 / ε ≤ (Real.log n) ^ 2) {t : ℕ} (q : Quotient (hamDeferredSetoid n t))
    (hX : hamYHist 0 q.out / n < 1 - ε / 3) :
    (hamAdaptiveStrategy n k).trajMeasure.real (hamDeferredKey t ⁻¹' {q} ∩ (hamStepGood n k t)ᶜ) ≤
      (hamAdaptiveStrategy n k).trajMeasure.real (hamDeferredKey t ⁻¹' {q}) *
        (n : ℝ) ^ (-6 : ℝ) := by
  classical
  let S := hamAdaptiveStrategy n k
  by_cases hμq : S.trajMeasure (hamDeferredKey (n := n) (k := k) t ⁻¹' {q}) = 0
  · dsimp only [S] at hμq ⊢
    rw [Measure.real_def, Measure.real_def,
      measure_mono_null Set.inter_subset_left hμq, hμq, ENNReal.toReal_zero, zero_mul]
  let g : (Fin (t + 1) → Fin n × Fin n) → ℝ := fun h1 ↦
    if ∀ j : Fin 3, |hamYHist j h1 - hamYHist j (fun s ↦ h1 s.castSucc)| ≤ hamBeta n
    then 0 else 1
  obtain ⟨hvalid, hfib⟩ := hamFiber_integral_eq_sum q hμq g
  let hist := q.out
  let R_set := hamRedFinset (hamStateOfHist hist)
  let O_set := hamOutFinset (hamStateOfHist hist)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hnd := (hamValidHist_state_spec hvalid).2.1
  have hX_le : (hamStateOfHist hist).path.length ≤ n := by
    have := (hamX_bounds hvalid).2; rw [hamX_def] at this; exact_mod_cast this
  have hO_gt : (ε / 3) * n < (O_set.card : ℝ) := by
    rw [hamYHist_of_valid hvalid 0] at hX
    have := (div_lt_iff₀ hn_pos).mp hX
    have hOc : (O_set.card : ℝ) = n - hamX hist := by
      rw [card_hamOutFinset hnd, Nat.cast_sub hX_le, hamX_def]
    linarith
  have hO_ne : O_set.Nonempty := Finset.card_pos.mp
    (by exact_mod_cast (by positivity : (0 : ℝ) < (ε / 3) * n).trans hO_gt)
  have hR_le : (R_set.card : ℝ) ≤ n := by
    rw [card_hamRedFinset hvalid]
    have := (hamR_bounds hvalid).2.1.trans (hamX_bounds hvalid).2
    rw [hamR_def] at this; exact_mod_cast this
  have hO_le : (O_set.card : ℝ) ≤ n := by
    rw [card_hamOutFinset hnd]; exact_mod_cast Nat.sub_le n _
  let μ₀ := 3 / ε; let t₀ := (Real.log n) ^ 2 / 3
  have hμ₀_bd : (R_set.card : ℝ) / O_set.card ≤ μ₀ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hO_ne.card_pos)]
    exact hR_le.trans ((show (n : ℝ) = (3 / ε) * ((ε / 3) * n) by
      field_simp [hε0.ne']).trans_le (mul_le_mul_of_nonneg_left hO_gt.le (by positivity)))
  have hβ_ge : max 2 (2 * (μ₀ + t₀) + 1) ≤ hamBeta n := by
    refine max_le (by rw [hamBeta_def]; nlinarith only [hlog]) ?_
    have h3e : 3 ≤ 9 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    rw [hamBeta_def, show 2 * (μ₀ + t₀) + 1 = (18 / ε + 3) / 3 + (2 / 3) * (Real.log n) ^ 2 by
      dsimp [μ₀, t₀]; ring]
    linarith [show 18 / ε + 3 ≤ (Real.log n) ^ 2 by linarith [show 27 / ε = 18 / ε + 9 / ε by ring]]
  have hexp_le : Real.exp (-t₀ ^ 2 / (2 * (μ₀ + t₀ / 3))) ≤ (n : ℝ) ^ (-7 : ℝ) := by
    have hμ_t : μ₀ ≤ t₀ / 3 := by dsimp [μ₀, t₀]; linarith [show 3 / ε = (27 / ε) / 9 by ring]
    have hnum_le : 7 * Real.log n ≤ t₀ ^ 2 / (2 * (μ₀ + t₀ / 3)) := by
      rw [le_div_iff₀ (by positivity)]
      have ht₀ : 0 ≤ t₀ := by dsimp [t₀]; positivity
      have hlog0 : 0 ≤ 7 * Real.log n := by linarith only [hlog]
      have hden0 : 0 ≤ 2 * (μ₀ + t₀ / 3) := by dsimp [μ₀, t₀]; positivity
      have hden_le : 2 * (μ₀ + t₀ / 3) ≤ (4 / 3) * t₀ := by linarith only [hμ_t]
      have h7t : 7 * Real.log n ≤ (3 / 4) * t₀ := by dsimp [t₀]; nlinarith only [hlog]
      nlinarith only [ht₀, hlog0, hden0, hden_le, h7t]
    calc Real.exp (-t₀ ^ 2 / (2 * (μ₀ + t₀ / 3)))
        ≤ Real.exp (-(7 * Real.log n)) := Real.exp_le_exp.mpr
            (by linarith [show -t₀ ^ 2 / (2 * (μ₀ + t₀ / 3)) =
              -(t₀ ^ 2 / (2 * (μ₀ + t₀ / 3))) by ring])
      _ = (n : ℝ) ^ (-7 : ℝ) := by
          rw [Real.rpow_def_of_pos hn_pos, show Real.log n * (-7 : ℝ) = -(7 * Real.log n) by ring]
  have hbad_n : ((Finset.univ.filter fun f : R_set → O_set ↦
      ∃ v ∈ O_set, μ₀ + t₀ ≤ (pmHits f v : ℝ)).card : ℝ) / (Fintype.card (R_set → O_set) : ℝ) ≤
      (n : ℝ) ^ (-6 : ℝ) := (pm_badTargets_card_le R_set O_set hO_ne hμ₀_bd (by positivity)).trans
    ((mul_le_mul hO_le hexp_le (by positivity) (by positivity)).trans_eq (by
      rw [show (n : ℝ) * (n : ℝ) ^ (-7 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-7 : ℝ) by simp,
        ← Real.rpow_add hn_pos]; norm_num))
  have hint_lhs : ∫ ω in hamDeferredKey (n := n) (k := k) t ⁻¹' {q},
      g (SemiRandomStrategy.trajEdgePrefix (t + 1) ω) ∂S.trajMeasure =
      S.trajMeasure.real (hamDeferredKey t ⁻¹' {q} ∩ (hamStepGood n k t)ᶜ) := by
    have hind : (fun ω ↦ g (SemiRandomStrategy.trajEdgePrefix (t + 1) ω)) =
        (hamStepGood n k t)ᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      have hc : (∀ j : Fin 3, |hamYHist j (SemiRandomStrategy.trajEdgePrefix (t + 1) ω) -
          hamYHist j (fun s ↦ SemiRandomStrategy.trajEdgePrefix (t + 1) ω s.castSucc)| ≤
          hamBeta n) ↔ ω ∈ hamStepGood n k t := by
        rw [show (fun s : Fin t ↦ SemiRandomStrategy.trajEdgePrefix (t + 1) ω s.castSucc) =
          SemiRandomStrategy.trajEdgePrefix t ω from funext fun _ ↦ by simp]; exact Iff.rfl
      dsimp only [g]; by_cases h1 : ω ∈ hamStepGood n k t
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn (hc.mpr h1)).elim,
          Set.indicator_of_notMem (not_not.mpr h1)]
      · rw [ite_eq_right_iff.mpr fun hp ↦ (h1 (hc.mp hp)).elim, Set.indicator_of_mem h1]
    rw [hind, setIntegral_indicator ((hamDeferredFiltration n k).le (t + 1) _
      (hamStepGood_measurable n k t).compl), setIntegral_const, smul_eq_mul, mul_one]
  have hone_le : ∀ f : R_set → O_set, S.oneStepExp g ((hamFiberEquiv hvalid).symm f).1 ≤
      if ∃ v ∈ O_set, μ₀ + t₀ ≤ (pmHits f v : ℝ) then 1 else 0 := fun f ↦ by
    by_cases hbad : ∃ v ∈ O_set, μ₀ + t₀ ≤ (pmHits f v : ℝ)
    · simp only [hbad, ↓reduceIte, SemiRandomStrategy.oneStepExp_def]
      have hpmf1 : ∀ sq : Fin k → Fin n,
          ∑ iv : Fin k × Fin n, (S.choose t ((hamFiberEquiv hvalid).symm f).1 sq iv).toReal = 1 :=
        fun sq ↦ by
          have hts := (S.choose t ((hamFiberEquiv hvalid).symm f).1 sq).tsum_coe
          rw [tsum_fintype] at hts
          rw [← ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, hts, ENNReal.toReal_one]
      refine (Finset.sum_le_sum fun sq _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun iv _ ↦
        mul_le_of_le_one_right ENNReal.toReal_nonneg (by dsimp [g]; split_ifs <;> norm_num))
        (by positivity)).trans_eq ?_
      simp_rw [hpmf1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact mul_inv_cancel₀ (pow_ne_zero k hn_pos.ne')
    · simp only [hbad, ↓reduceIte, SemiRandomStrategy.oneStepExp_def]; push Not at hbad
      refine Finset.sum_nonpos fun sq _ ↦ mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Finset.sum_nonpos fun iv _ ↦ ?_)
      by_cases hch0 : S.choose t ((hamFiberEquiv hvalid).symm f).1 sq iv = 0
      · rw [hch0, ENNReal.toReal_zero, zero_mul]
      · refine mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg ?_
        have hv_f : hamValidHist (hamFib hvalid f) :=
          (hamDeferredEquiv_valid_iff ((hamFiberEquiv hvalid).symm f).2).mpr hvalid
        have hv' := hamValidHist_snoc_of_choose hv_f (by simpa [S] using hch0)
        have hleg := ((hamValidHist_snoc _ _).mp hv').2
        have hg0 : g (Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hamFib hvalid f)
            (sq iv.1, iv.2)) = 0 := by
          dsimp [g]; rw [ite_eq_left_iff]; intro hnot; exfalso; apply hnot; intro j
          rw [show (fun s : Fin t ↦ (Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hamFib hvalid f)
            (sq iv.1, iv.2)) s.castSucc) = hamFib hvalid f from funext fun _ ↦ by simp]
          exact (hamStep_abs_le_of_hitCount_le hvalid f (by positivity)
            (fun v hv ↦ (hbad v hv).le) hleg j).trans hβ_ge
        change g (Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hamFib hvalid f) (sq iv.1, iv.2)) ≤ 0
        rw [hg0]
  rw [hint_lhs] at hfib
  have hpos : 0 < (hamAdaptiveStrategy n k).trajMeasure.real (hamDeferredKey t ⁻¹' {q}) :=
    ENNReal.toReal_pos hμq (measure_ne_top _ _)
  rw [← inv_mul_le_iff₀ hpos, hfib]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦ hone_le f)
    (by positivity)).trans ((?_ : _ = _).le.trans hbad_n)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_inv_mul]

theorem hamGood_compl_prob_le {n k : ℕ} [NeZero n] [NeZero k] (hn : 3 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (hlog : 28 ≤ Real.log n)
    (hlog2 : 27 / ε ≤ (Real.log n) ^ 2) :
    (hamAdaptiveStrategy n k).trajMeasure.real (hamGood n k ε)ᶜ ≤ (n : ℝ) ^ (-2 : ℝ) := by
  classical
  let S := hamAdaptiveStrategy n k
  let Qgood (t : ℕ) := Finset.univ.filter fun q : Quotient (hamDeferredSetoid n t) ↦
    hamYHist 0 q.out / n < 1 - ε / 3
  have hsub : (hamGood n k ε)ᶜ ⊆ ⋃ t ∈ Finset.range (3 * n), ⋃ q ∈ Qgood t,
      (hamDeferredKey (n := n) (k := k) t ⁻¹' {q} ∩ (hamStepGood n k t)ᶜ) := by
    rintro ω hω; simp only [hamGood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨t, ht, hX, hbad⟩ := hω
    exact Set.mem_biUnion (Finset.mem_range.mpr ht) (Set.mem_biUnion (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by
        simpa [hamTrajY, hamDeferredEquiv_hamYHist_eq 0 (hamDeferredKey_out_equiv ω)] using hX⟩)
      ⟨rfl, hbad⟩)
  have ht_bd (t : ℕ) : S.trajMeasure.real (⋃ q ∈ Qgood t,
      (hamDeferredKey (n := n) (k := k) t ⁻¹' {q} ∩ (hamStepGood n k t)ᶜ)) ≤
      (n : ℝ) ^ (-6 : ℝ) := by
    have hsum1 : ∑ q ∈ Qgood t,
        S.trajMeasure.real (hamDeferredKey (n := n) (k := k) t ⁻¹' {q} ∩ (hamStepGood n k t)ᶜ) ≤
        (∑ q ∈ Qgood t, S.trajMeasure.real (hamDeferredKey t ⁻¹' {q})) * (n : ℝ) ^ (-6 : ℝ) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun q hq ↦
        ham_fiber_bad_prob_le hε0 hε_le hlog hlog2 q (Finset.mem_filter.mp hq).2
    have hsum2 : (∑ q ∈ Qgood t, S.trajMeasure.real (hamDeferredKey t ⁻¹' {q})) ≤ 1 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ by positivity).trans_eq ?_
      have huni : S.trajMeasure (⋃ q ∈ (Finset.univ : Finset (Quotient (hamDeferredSetoid n t))),
          hamDeferredKey (n := n) (k := k) t ⁻¹' {q}) =
          ∑ q : Quotient (hamDeferredSetoid n t), S.trajMeasure (hamDeferredKey t ⁻¹' {q}) :=
        measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
          hne (h1.symm.trans h2))
          (fun _ _ ↦ MeasurableSet.of_discrete.preimage (measurable_hamDeferredKey t))
      simp_rw [Measure.real_def]
      rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, ← huni,
        show (⋃ q ∈ (Finset.univ : Finset (Quotient (hamDeferredSetoid n t))),
          hamDeferredKey (n := n) (k := k) t ⁻¹' {q}) = Set.univ from by ext ω; simp,
        measure_univ, ENNReal.toReal_one]
    exact (measureReal_biUnion_finset_le _ _).trans
      (hsum1.trans ((mul_le_mul_of_nonneg_right hsum2 (by positivity)).trans_eq (one_mul _)))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  calc S.trajMeasure.real (hamGood n k ε)ᶜ
      ≤ ∑ t ∈ Finset.range (3 * n), S.trajMeasure.real (⋃ q ∈ Qgood t,
          (hamDeferredKey (n := n) (k := k) t ⁻¹' {q} ∩ (hamStepGood n k t)ᶜ)) :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ (3 * (n : ℝ)) * (n : ℝ) ^ (-6 : ℝ) := (Finset.sum_le_sum fun t _ ↦ ht_bd t).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat])
    _ ≤ ((n : ℝ) ^ (2 : ℝ)) * (n : ℝ) ^ (-6 : ℝ) := by
        gcongr; rw [Real.rpow_two]; nlinarith only [show (3 : ℝ) ≤ n by exact_mod_cast hn]
    _ = (n : ℝ) ^ (-4 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    _ ≤ (n : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)

end GoodEventAndChernoff

/-! ### Section 2: Exact Fiber-Average One-Step Expectations and Trends `(9)--(11)` -/

section FiberTrends

private lemma sum_map_uniformFinsetPMF {n k : ℕ} (i₀ : Fin k)
    {S : Finset (Fin n)} (hS : S.Nonempty) (φ : Fin k × Fin n → ℝ) :
    ∑ iv : Fin k × Fin n, (((uniformFinsetPMF S hS).map fun v ↦ (i₀, v)) iv).toReal * φ iv =
      (S.card : ℝ)⁻¹ * ∑ v ∈ S, φ (i₀, v) := by
  have hval : ∀ iv : Fin k × Fin n,
      (((uniformFinsetPMF S hS).map fun v ↦ (i₀, v)) iv).toReal =
        if iv.1 = i₀ ∧ iv.2 ∈ S then (S.card : ℝ)⁻¹ else 0 := fun iv ↦ by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single iv.2
      (fun v _ hne ↦ by simp [Prod.ext_iff, Ne.symm hne])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    by_cases hi : iv.1 = i₀
    · have hiv : iv = (i₀, iv.2) := Prod.ext hi rfl
      rw [ite_eq_left hiv, uniformFinsetPMF_apply]
      by_cases hm : iv.2 ∈ S <;> simp [hi, hm]
    · have hiv : iv ≠ (i₀, iv.2) := fun h ↦ hi (congrArg Prod.fst h)
      rw [ite_eq_right hiv, ENNReal.toReal_zero, ite_eq_right (fun h ↦ hi h.1)]
  simp_rw [hval, ite_mul, zero_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hne])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim), Finset.mul_sum]
  simp only [true_and, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma sum_pure_pmf {n k : ℕ} (i₀ : Fin k) (trg : Fin n) (φ : Fin k × Fin n → ℝ) :
    ∑ iv : Fin k × Fin n, ((PMF.pure (i₀, trg) : PMF (Fin k × Fin n)) iv).toReal * φ iv =
      φ (i₀, trg) := by
  rw [Finset.sum_eq_single (i₀, trg)
    (fun iv _ hne ↦ by simp [PMF.pure_apply, hne])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  simp [PMF.pure_apply]

private lemma avg_pmHits_const {n : ℕ} (G O : Finset (Fin n)) (o₀ : O) :
    ((Fintype.card (G → O) : ℝ))⁻¹ * ∑ f : G → O, (pmHits f o₀.1 : ℝ) =
      (G.card : ℝ) / O.card := by
  classical
  have _ : Nonempty O := ⟨o₀⟩
  simp_rw [show ∀ f : G → O, (pmHits f o₀.1 : ℝ) = ∑ g : G, if f g = o₀ then (1 : ℝ) else 0
    from fun f ↦ by
      rw [pmHits_def, Finset.card_filter, ← Finset.univ_eq_attach]; push_cast
      exact Finset.sum_congr rfl fun g _ ↦ by simp only [Subtype.ext_iff]]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [fun g : G ↦ (avg_fiber_indicator_eq g (fun _ : G → O ↦ o₀) (fun _ _ ↦ rfl)).trans
    (by rw [Fintype.card_coe])]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, div_eq_mul_inv]

private lemma avg_eval_coord {G O : Type*} [Fintype G] [Fintype O] [DecidableEq G] [Nonempty O]
    (g₀ : G) (ψ : O → ℝ) :
    ((Fintype.card (G → O) : ℝ))⁻¹ * ∑ f : G → O, ψ (f g₀) =
      (Fintype.card O : ℝ)⁻¹ * ∑ o : O, ψ o := by
  classical
  have hexp : ∀ f : G → O, ψ (f g₀) = ∑ o : O, ψ o * (if f g₀ = o then (1 : ℝ) else 0) :=
    fun f ↦ by
      rw [Finset.sum_eq_single (f g₀) (fun o _ hne ↦ by simp [hne.symm])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      simp
  simp_rw [hexp]; rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((Fintype.card (G → O) : ℝ))⁻¹, mul_assoc,
    avg_fiber_indicator_eq g₀ (fun _ : G → O ↦ o) (fun _ _ ↦ rfl), mul_comm]

private lemma avg_two_coord_ind {G O : Type*} [Fintype G] [Fintype O]
    [DecidableEq G] [DecidableEq O] [Nonempty O] {g₀ g : G} (hne : g ≠ g₀) (o₀ o₁ : O) :
    ((Fintype.card (G → O) : ℝ))⁻¹ *
      ∑ f : G → O, (if f g₀ = o₀ ∧ f g = o₁ then (1 : ℝ) else 0) =
        (Fintype.card O : ℝ)⁻¹ * (Fintype.card O : ℝ)⁻¹ := by
  let Φ : {f : G → O // f g₀ = o₀ ∧ f g = o₁} × O ≃ {f : G → O // f g₀ = o₀} :=
    { toFun := fun p ↦ ⟨Function.update p.1.1 g p.2, by
        simp [Function.update_of_ne hne.symm, p.1.2.1]⟩
      invFun := fun b ↦ (⟨Function.update b.1 g o₁,
        ⟨by simp [Function.update_of_ne hne.symm, b.2], by simp⟩⟩, b.1 g)
      left_inv := fun ⟨⟨f, _, hfg⟩, _⟩ ↦ Prod.ext (Subtype.ext <| by
        ext x; by_cases hx : x = g <;> simp [hx, hfg]) (by simp)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| by ext x; by_cases hx : x = g <;> simp [hx] }
  have hO_pos : (0 : ℝ) < Fintype.card O := Nat.cast_pos.mpr Fintype.card_pos
  have hF_pos : (0 : ℝ) < Fintype.card (G → O) := by positivity
  have hc1 : ((Finset.univ.filter fun f : G → O ↦ f g₀ = o₀ ∧ f g = o₁).card : ℝ) *
      Fintype.card O = (Finset.univ.filter fun f : G → O ↦ f g₀ = o₀).card := by
    exact_mod_cast (by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_prod,
        Fintype.card_congr Φ])
  have hc2 := avg_fiber_indicator_eq g₀ (fun _ : G → O ↦ o₀) (fun _ _ ↦ rfl)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hc2 ⊢
  field_simp [hO_pos.ne', hF_pos.ne'] at hc2 ⊢
  nlinarith only [hc1, hc2]

private lemma avg_cond_pmHits {n : ℕ} (G O : Finset (Fin n)) [Nonempty O]
    (g₀ : G) (o₀ : O) {w : Fin n} (hw : w ∈ O) :
    ((Fintype.card (G → O) : ℝ))⁻¹ *
      ∑ f : G → O, (if f g₀ = o₀ then (pmHits f w : ℝ) else 0) =
        (O.card : ℝ)⁻¹ * ((if o₀.1 = w then 1 else 0) + ((G.card : ℝ) - 1) / O.card) := by
  classical
  let o₁ : O := ⟨w, hw⟩
  have hexp : ∀ f : G → O, (if f g₀ = o₀ then (pmHits f w : ℝ) else 0) =
      ∑ g : G, if f g₀ = o₀ ∧ f g = o₁ then (1 : ℝ) else 0 := fun f ↦ by
    rw [pmHits_def, Finset.card_filter, ← Finset.univ_eq_attach]
    by_cases hf0 : f g₀ = o₀
    · simp only [hf0, ↓reduceIte, true_and]; push_cast
      exact Finset.sum_congr rfl fun g _ ↦ by simp only [o₁, Subtype.ext_iff]
    · simp [hf0]
  simp_rw [hexp]; rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ g : G, ((Fintype.card (G → O) : ℝ))⁻¹ *
      ∑ f : G → O, (if f g₀ = o₀ ∧ f g = o₁ then (1 : ℝ) else 0) =
      if g = g₀ then (O.card : ℝ)⁻¹ * (if o₀.1 = w then 1 else 0)
      else (O.card : ℝ)⁻¹ * (O.card : ℝ)⁻¹ := fun g ↦ by
    by_cases hg : g = g₀
    · rw [ite_eq_left hg]; subst hg
      by_cases how : o₀.1 = w
      · have hoo : o₀ = o₁ := Subtype.ext how
        rw [ite_eq_left how, mul_one]
        simp_rw [hoo, and_self]
        simpa [Fintype.card_coe] using avg_fiber_indicator_eq g (fun _ : G → O ↦ o₁) (fun _ _ ↦ rfl)
      · have hoo : o₀ ≠ o₁ := fun h ↦ how (congrArg Subtype.val h)
        rw [ite_eq_right how, mul_zero,
          Finset.sum_eq_zero fun f _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hoo (h1.symm.trans h2),
          mul_zero]
    · rw [ite_eq_right hg]
      simpa [Fintype.card_coe] using avg_two_coord_ind hg o₀ o₁
  rw [Finset.sum_congr rfl fun g _ ↦ hterm g, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    show Finset.univ.filter (fun g : G ↦ g = g₀) = {g₀} from by ext; simp,
    Finset.card_singleton, one_nsmul, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ g₀), Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, Nat.cast_sub (Finset.card_pos.mpr ⟨g₀.1, g₀.2⟩), Nat.cast_one]
  ring

private lemma finRange_find?_some' {k : ℕ} (p : Fin k → Bool) (h : ∃ i, p i = true) :
    ∃ i₀, (List.finRange k).find? p = some i₀ ∧ p i₀ = true := by
  cases hf : (List.finRange k).find? p with
  | none => exact absurd h (not_exists.mpr fun i ↦ List.find?_eq_none.mp hf i (List.mem_finRange i))
  | some i₀ => exact ⟨i₀, rfl, List.find?_some hf⟩

private lemma hamFib_state_congr {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist)
    (f : hamRedFinset (hamStateOfHist hist) → hamOutFinset (hamStateOfHist hist)) :
    let st := hamStateOfHist hist
    let st_f := hamStateOfHist (hamFib hvalid f)
    hamValidHist (hamFib hvalid f) ∧ st_f.path = st.path ∧ st_f.pairs = st.pairs ∧
      (∀ v, st_f.isUnsat v = st.isUnsat v) ∧ (∀ v, st_f.isMatched v = st.isMatched v) ∧
      (∀ v, st_f.isGreen v = st.isGreen v) ∧ (∀ v, st_f.isPermissible v = st.isPermissible v) ∧
      (∀ v, st_f.redNeighbor v = st.redNeighbor v) := by
  have heq := ((hamFiberEquiv hvalid).symm f).2
  have hv_f := (hamDeferredEquiv_valid_iff heq).mpr hvalid
  obtain ⟨hp, hpr, hrm⟩ := hamDeferredEquiv_state_eq heq
  have hred : ∀ x, (hamStateOfHist (hamFib hvalid f)).isRed x =
      (hamStateOfHist hist).isRed x := fun x ↦ by
    rw [HamState.isRed_def, HamState.isRed_def, ← Option.isSome_map (f := Prod.snd),
      ← Option.isSome_map (f := Prod.snd), hrm]
  have hc := hamState_predicates_congr hp hpr hred
  exact ⟨hv_f, hp, hpr, hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem ham_fiber_step_avg {n k t : ℕ} [NeZero n] [NeZero k]
    {hist : Fin t → Fin n × Fin n} (hvalid : hamValidHist hist)
    (hX_lt : (hamStateOfHist hist).path.length < n) (j : Fin 3) (sq : Fin k → Fin n) :
    let st := hamStateOfHist hist
    let R_set := hamRedFinset st; let O_set := hamOutFinset st
    let U_set := Finset.univ.filter fun v : Fin n ↦ st.isUnsat v
    let M_set := Finset.univ.filter fun v : Fin n ↦ st.isMatched v
    ((Fintype.card (R_set → O_set) : ℝ))⁻¹ * ∑ f : R_set → O_set, ∑ iv : Fin k × Fin n,
        ((hamAdaptiveStrategy n k).choose t (hamFib hvalid f) sq iv).toReal *
          (hamYHist j (Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hamFib hvalid f) (sq iv.1, iv.2)) -
            hamYHist j hist) =
      if ∃ i, st.isUnsat (sq i) = true then
        (if j = 1 then 2 * (1 - (U_set.card : ℝ)⁻¹) else 0)
      else if ∃ i, st.isMatched (sq i) = true then
        (match j with
          | 0 => 2
          | 1 => -2
          | 2 => -2 * (R_set.card : ℝ) / O_set.card)
      else if ∃ i, st.isGreen (sq i) = true then
        (match j with
          | 0 => ((U_set.card : ℝ) + 2 * M_set.card) / O_set.card
          | 1 => -2 * (M_set.card : ℝ) / O_set.card
          | 2 => -1 - ((U_set.card : ℝ) + 2 * M_set.card) *
              ((R_set.card : ℝ) - 1) / (O_set.card : ℝ) ^ 2)
      else if ∃ i, st.isPermissible (sq i) = true then
        (if j = 2 then 1 else 0)
      else 0 := by
  classical
  dsimp only
  set st := hamStateOfHist hist
  set R_set := hamRedFinset st; set O_set := hamOutFinset st
  set U_set := Finset.univ.filter fun v : Fin n ↦ st.isUnsat v
  set M_set := Finset.univ.filter fun v : Fin n ↦ st.isMatched v
  have hnd := (hamValidHist_state_spec hvalid).2.1
  have hO_pos_nat : 0 < O_set.card := by
    rw [card_hamOutFinset hnd]
    have hlen : st.path.length = (hamStateOfHist hist).path.length := rfl
    omega
  have hO_ne : O_set.Nonempty := Finset.card_pos.mp hO_pos_nat
  let _ : Nonempty O_set := ⟨⟨hO_ne.choose, hO_ne.choose_spec⟩⟩
  have hO_pos : (0 : ℝ) < O_set.card := Nat.cast_pos.mpr hO_pos_nat
  have hF : (Fintype.card (R_set → O_set) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hY_fib : ∀ f : R_set → O_set, hamYHist j (hamFib hvalid f) = hamYHist j hist :=
    fun f ↦ hamDeferredEquiv_hamYHist_eq j ((hamFiberEquiv hvalid).symm f).2
  by_cases hA : ∃ i, st.isUnsat (sq i) = true
  · rw [ite_eq_left hA]
    obtain ⟨i₀, hfA, hi₀⟩ := finRange_find?_some' _ hA
    have hu_mem : sq i₀ ∈ U_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
    have hU_ne : U_set.Nonempty := ⟨sq i₀, hu_mem⟩
    have hU_pos : (0 : ℝ) < U_set.card := Nat.cast_pos.mpr hU_ne.card_pos
    have hper_f : ∀ f : R_set → O_set, ∑ iv : Fin k × Fin n,
        ((hamAdaptiveStrategy n k).choose t (hamFib hvalid f) sq iv).toReal *
          (hamYHist j (Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hamFib hvalid f) (sq iv.1, iv.2)) -
            hamYHist j hist) =
        if j = 1 then 2 * (1 - (U_set.card : ℝ)⁻¹) else 0 := fun f ↦ by
      obtain ⟨hv_f, _, _, hUf, _, _, _, _⟩ := hamFib_state_congr hvalid f
      have hfA' : (List.finRange k).find? (fun i ↦ (hamStateOfHist (hamFib hvalid f)).isUnsat
          (sq i)) = some i₀ := by simpa [hUf] using hfA
      have hU_eq : (Finset.univ.filter fun v : Fin n ↦
          (hamStateOfHist (hamFib hvalid f)).isUnsat v) = U_set := by ext v; simp [U_set, st, hUf]
      rw [hamAdaptiveStrategy_choose, hamChoicePMF_def, ite_eq_left hv_f, hamStepPMF_def, hfA']
      dsimp only; simp_rw [hU_eq]; rw [dite_eq_left hU_ne, sum_map_uniformFinsetPMF]
      have hstep_v : ∀ v ∈ U_set,
          hamYHist j (Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hamFib hvalid f) (sq i₀, v)) -
            hamYHist j hist =
            if j = 1 then (if sq i₀ = v then 0 else 2) else 0 := fun v hv ↦ by
        have hv_u : (hamStateOfHist (hamFib hvalid f)).isUnsat v = true :=
          (hUf v).trans (Finset.mem_filter.mp hv).2
        have hu_u : (hamStateOfHist (hamFib hvalid f)).isUnsat (sq i₀) = true :=
          (hUf (sq i₀)).trans hi₀
        have hv' : hamValidHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hamFib hvalid f)
            (sq i₀, v)) := (hamValidHist_snoc _ _).mpr
          ⟨hv_f, by simp [HamState.isLegalEdge_def, hu_u, hv_u]⟩
        rw [← hY_fib f, hamYHist_of_valid hv', hamYHist_of_valid hv_f]
        obtain ⟨dx, dy, dr⟩ := hamStep_caseA_delta (t := t) hu_u hv_u
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
          simp [dx, dy, dr]
      rw [Finset.sum_congr rfl hstep_v]
      split_ifs with hj1
      · rw [Finset.sum_congr rfl fun v _ ↦ (by
            by_cases h : sq i₀ = v <;> [simp [h]; simp [h, Ne.symm h]] :
            (if sq i₀ = v then (0 : ℝ) else 2) = 2 - if v = sq i₀ then 2 else 0),
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
        simp only [hu_mem, ↓reduceIte]; field_simp [hU_pos.ne']
      · simp
    rw [Finset.sum_congr rfl fun f _ ↦ hper_f f, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, inv_mul_cancel_left₀ hF]
  · have hAf : ∀ i, st.isUnsat (sq i) = false := fun i ↦ Bool.eq_false_iff.mpr fun h ↦ hA ⟨i, h⟩
    by_cases hB : ∃ i, st.isMatched (sq i) = true
    · rw [ite_eq_right hA, ite_eq_left hB]
      obtain ⟨i₀, hfB, hi₀⟩ := finRange_find?_some' _ hB
      rcases List.exists_cons_of_ne_nil (hamValidHist_state_spec hvalid).1 with ⟨hd, tl, hp_eq⟩
      obtain ⟨w₀, hfp_w₀, hw₀_ne, hw₀_M, _, _, _⟩ :=
        hamStep_caseB_delta (v := hd) hvalid (hAf i₀) hi₀ (by simp [hp_eq])
      have hu_O : sq i₀ ∈ O_set := by
        rw [mem_hamOutFinset]
        exact fun hp ↦ (hamValidHist_state_spec hvalid).2.2.2.1 (sq i₀) hp
          (by simpa [HamState.isMatched_def] using hi₀)
      have hw_O : w₀ ∈ O_set := by
        rw [mem_hamOutFinset]
        exact fun hp ↦ (hamValidHist_state_spec hvalid).2.2.2.1 w₀ hp
          (by simpa [HamState.isMatched_def] using hw₀_M)
      have hper_f : ∀ f : R_set → O_set, ∑ iv : Fin k × Fin n,
          ((hamAdaptiveStrategy n k).choose t (hamFib hvalid f) sq iv).toReal *
            (hamYHist j (Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hamFib hvalid f) (sq iv.1, iv.2)) -
              hamYHist j hist) =
          if j = 0 then 2 else if j = 1 then -2
          else -((pmHits f (sq i₀) : ℝ) + pmHits f w₀) := fun f ↦ by
        obtain ⟨hv_f, hp_f, hpr_f, hUf, hMf, _, _, _⟩ := hamFib_state_congr hvalid f
        have hfA' : (List.finRange k).find? (fun i ↦ (hamStateOfHist (hamFib hvalid f)).isUnsat
            (sq i)) = none := List.find?_eq_none.mpr fun i _ ↦ by simpa [hUf] using hAf i
        have hfB' : (List.finRange k).find? (fun i ↦ (hamStateOfHist (hamFib hvalid f)).isMatched
            (sq i)) = some i₀ := by simpa [hMf] using hfB
        rw [hamAdaptiveStrategy_choose, hamChoicePMF_def, ite_eq_left hv_f, hamStepPMF_def,
          hfA', hfB']
        dsimp only; rw [hp_f, hp_eq]; dsimp only; rw [sum_pure_pmf]
        have hu_u : (hamStateOfHist (hamFib hvalid f)).isUnsat (sq i₀) = false :=
          (hUf _).trans (hAf i₀)
        have hu_m : (hamStateOfHist (hamFib hvalid f)).isMatched (sq i₀) = true :=
          (hMf _).trans hi₀
        obtain ⟨w', hfp_w', _, _, dx, dy, dr⟩ :=
          hamStep_caseB_delta (v := hd) hv_f hu_u hu_m (by simp [hp_f, hp_eq])
        rw [hpr_f] at hfp_w'
        have hw' : w' = w₀ := Option.some.inj (hfp_w'.symm.trans hfp_w₀)
        subst w'
        have hv' : hamValidHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hamFib hvalid f)
            (sq i₀, hd)) := (hamValidHist_snoc _ _).mpr
          ⟨hv_f, by simp [HamState.isLegalEdge_def, hu_u, hu_m, hp_f, hp_eq]⟩
        rw [← hY_fib f, hamYHist_of_valid hv', hamYHist_of_valid hv_f]
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · simp only [Fin.isValue, ↓reduceIte]; exact dx
        · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]; exact dy
        · have h20 : (2 : Fin 3) ≠ 0 := by decide
          have h21 : (2 : Fin 3) ≠ 1 := by decide
          simp only [h20, h21, ↓reduceIte]
          rw [dr, Nat.cast_add, hamFiberEquiv_symm_redLoad hvalid f (sq i₀),
            hamFiberEquiv_symm_redLoad hvalid f w₀]
      simp_rw [hper_f]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simp only [Fin.isValue, ↓reduceIte]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hF]
      · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hF]
      · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
        simp_rw [neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_add, mul_neg]
        rw [avg_pmHits_const R_set O_set ⟨sq i₀, hu_O⟩, avg_pmHits_const R_set O_set ⟨w₀, hw_O⟩]
        ring
    · have hBf : ∀ i, st.isMatched (sq i) = false :=
        fun i ↦ Bool.eq_false_iff.mpr fun h ↦ hB ⟨i, h⟩
      by_cases hC : ∃ i, st.isGreen (sq i) = true
      · rw [ite_eq_right hA, ite_eq_right hB, ite_eq_left hC]
        obtain ⟨i₀, hfC, hi₀⟩ := finRange_find?_some' _ hC
        obtain ⟨y₀, hy₀_rn, hy₀_red, _⟩ := redNeighbor_some_of_isGreen hi₀
        let g₀ : R_set := ⟨y₀, (mem_hamRedFinset st y₀).mpr hy₀_red⟩
        have hM_part : ∀ o : O_set, st.isUnsat o.1 = false →
            ∃ q₀ : Fin n, findPartner st.pairs o.1 = some q₀ ∧ q₀ ≠ o.1 ∧ q₀ ∈ O_set :=
          fun o hoU ↦ by
            have ho_np : o.1 ∉ st.path := (mem_hamOutFinset st o.1).mp o.2
            have ho_m : o.1 ∈ st.matchedList := by
              by_contra hm; simp [HamState.isUnsat_def, HamState.isMatched_def, ho_np, hm] at hoU
            have hp_nd : (st.pairs.map Prod.fst ++ st.pairs.map Prod.snd).Nodup := by
              simpa only [HamState.matchedList_def] using (hamValidHist_state_spec hvalid).2.2.1
            obtain ⟨q₀, hfp, hqo, _, hq_m⟩ := findPartner_some_of_mem hp_nd
              (by simpa only [HamState.matchedList_def] using ho_m)
            refine ⟨q₀, hfp, hqo, (mem_hamOutFinset st q₀).mpr fun hqp ↦
              (hamValidHist_state_spec hvalid).2.2.2.1 q₀ hqp
                (by rw [HamState.matchedList_def]; exact hq_m)⟩
        have hper_f : ∀ f : R_set → O_set, ∑ iv : Fin k × Fin n,
            ((hamAdaptiveStrategy n k).choose t (hamFib hvalid f) sq iv).toReal *
              (hamYHist j (Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hamFib hvalid f)
                  (sq iv.1, iv.2)) - hamYHist j hist) =
            if st.isUnsat (f g₀).1 = true then
              (if j = 0 then 1 else if j = 1 then 0 else -(pmHits f (f g₀).1 : ℝ))
            else
              (if j = 0 then 2 else if j = 1 then -2
              else -((pmHits f (f g₀).1 : ℝ) +
                (match findPartner st.pairs (f g₀).1 with
                  | some q₀ => (pmHits f q₀ : ℝ) | none => 0))) := fun f ↦ by
          obtain ⟨hv_f, _, hpr_f, hUf, hMf, hGf, _, hrn_f⟩ := hamFib_state_congr hvalid f
          have hfA' : (List.finRange k).find? (fun i ↦ (hamStateOfHist (hamFib hvalid f)).isUnsat
              (sq i)) = none := List.find?_eq_none.mpr fun i _ ↦ by simpa [hUf] using hAf i
          have hfB' : (List.finRange k).find? (fun i ↦ (hamStateOfHist (hamFib hvalid f)).isMatched
              (sq i)) = none := List.find?_eq_none.mpr fun i _ ↦ by simpa [hMf] using hBf i
          have hfC' : (List.finRange k).find? (fun i ↦ (hamStateOfHist (hamFib hvalid f)).isGreen
              (sq i)) = some i₀ := by simpa [hGf] using hfC
          have hu_G : (hamStateOfHist (hamFib hvalid f)).isGreen (sq i₀) = true :=
            (hGf _).trans hi₀
          obtain ⟨_, _, trg, _, _, _, htrg, hleg_c⟩ := caseCTarget_some_of_isGreen hv_f hu_G
          rw [hamAdaptiveStrategy_choose, hamChoicePMF_def, ite_eq_left hv_f, hamStepPMF_def,
            hfA', hfB', hfC']
          dsimp only; rw [htrg]; dsimp only; rw [sum_pure_pmf]
          have hu_U : (hamStateOfHist (hamFib hvalid f)).isUnsat (sq i₀) = false :=
            (hUf _).trans (hAf i₀)
          have hu_M : (hamStateOfHist (hamFib hvalid f)).isMatched (sq i₀) = false :=
            (hMf _).trans (hBf i₀)
          obtain ⟨y', z', s₀', hy'_rn, hre_y', hcU, hcM⟩ :=
            hamStep_caseC_delta hv_f hu_U hu_M hu_G htrg
          rw [hrn_f] at hy'_rn
          have hy' : y' = y₀ := Option.some.inj (hy'_rn.symm.trans hy₀_rn)
          subst y'
          have hz_eq : z' = (f g₀).1 := Option.some.inj <|
            (by simp [hre_y'] :
              ((hamStateOfHist (hamFib hvalid f)).redEdge y₀).map Prod.fst = some z').symm.trans
              (hamFiberEquiv_symm_redEdge_fst hvalid f g₀)
          subst z'
          have hv' : hamValidHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hamFib hvalid f)
              (sq i₀, trg)) := (hamValidHist_snoc _ _).mpr ⟨hv_f, hleg_c⟩
          rw [← hY_fib f, hamYHist_of_valid hv', hamYHist_of_valid hv_f]
          by_cases hzU : st.isUnsat (f g₀).1 = true
          · obtain ⟨_, dx, dy, dr⟩ := hcU ((hUf _).trans hzU)
            rw [ite_eq_left hzU]
            rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
            · simp only [Fin.isValue, ↓reduceIte]; exact dx
            · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]; exact dy
            · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
              rw [dr, hamFiberEquiv_symm_redLoad hvalid f (f g₀).1]
          · have hzUf := Bool.eq_false_iff.mpr hzU
            obtain ⟨q', hfp_q', _, _, _, _, dx, dy, dr⟩ := hcM ((hUf _).trans hzUf)
            rw [hpr_f] at hfp_q'
            have hfp_st : findPartner st.pairs (f g₀).1 = some q' := hfp_q'
            rw [ite_eq_right hzU, hfp_st]
            rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
            · simp only [Fin.isValue, ↓reduceIte]; exact dx
            · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]; exact dy
            · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
              rw [dr, Nat.cast_add, hamFiberEquiv_symm_redLoad hvalid f (f g₀).1,
                hamFiberEquiv_symm_redLoad hvalid f q']
        simp_rw [hper_f]
        have hpart_O : U_set ∪ M_set = O_set ∧ Disjoint U_set M_set := by
          refine ⟨by
            ext v; simp only [Finset.mem_union, U_set, M_set, O_set, mem_hamOutFinset,
              Finset.mem_filter, Finset.mem_univ, true_and, HamState.isUnsat_def,
              Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
            by_cases hm : st.isMatched v = true
            · have hnp : v ∉ st.path := fun hp ↦ (hamValidHist_state_spec hvalid).2.2.2.1 v hp
                (by simpa [HamState.isMatched_def] using hm)
              simp [hm, hnp]
            · simp [Bool.eq_false_iff.mpr hm],
            Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by
              simp [HamState.isUnsat_def, h2] at h1⟩
        have hsum_O : ∀ (a b : ℝ), ∑ o : O_set, (if st.isUnsat o.1 = true then a else b) =
            (U_set.card : ℝ) * a + (M_set.card : ℝ) * b := fun a b ↦ by
          have hb1 : ∑ o : O_set, (if st.isUnsat o.1 = true then a else b) =
              ∑ v ∈ O_set, (if st.isUnsat v = true then a else b) := by
            rw [← Finset.sum_coe_sort O_set]
          rw [hb1, ← hpart_O.1, Finset.sum_union hpart_O.2,
            Finset.sum_congr rfl (fun v hv ↦ ite_eq_left (Finset.mem_filter.mp hv).2),
            Finset.sum_congr rfl (fun v hv ↦ ite_eq_right fun h ↦
              Finset.disjoint_left.mp hpart_O.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) hv),
            Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · simp only [Fin.isValue, ↓reduceIte]
          rw [avg_eval_coord g₀ (fun o : O_set ↦ if st.isUnsat o.1 = true then (1 : ℝ) else 2),
            Fintype.card_coe, hsum_O]; ring
        · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
          rw [avg_eval_coord g₀ (fun o : O_set ↦ if st.isUnsat o.1 = true then (0 : ℝ) else -2),
            Fintype.card_coe, hsum_O]; ring
        · have h20 : (2 : Fin 3) ≠ 0 := by decide
          have h21 : (2 : Fin 3) ≠ 1 := by decide
          simp only [h20, h21, ↓reduceIte]
          rw [Finset.sum_congr rfl fun f _ ↦ (show _ = ∑ o : O_set, if f g₀ = o then
                (if st.isUnsat o.1 = true then -(pmHits f o.1 : ℝ)
                else -((pmHits f o.1 : ℝ) +
                  match findPartner st.pairs o.1 with
                  | some q₀ => (pmHits f q₀ : ℝ) | none => 0))
              else 0 from by
            rw [Finset.sum_eq_single (f g₀) (fun o _ hne ↦ by simp [hne.symm])
              (fun hm ↦ (hm (Finset.mem_univ _)).elim), ite_eq_left rfl]),
            Finset.sum_comm, Finset.mul_sum]
          have ho_eval : ∀ o : O_set, ((Fintype.card (R_set → O_set) : ℝ))⁻¹ * ∑ f : R_set → O_set,
              (if f g₀ = o then
                (if st.isUnsat o.1 = true then -(pmHits f o.1 : ℝ)
                else -((pmHits f o.1 : ℝ) +
                  match findPartner st.pairs o.1 with
                  | some q₀ => (pmHits f q₀ : ℝ) | none => 0))
              else 0) =
              if st.isUnsat o.1 = true then
                -(O_set.card : ℝ)⁻¹ * (1 + ((R_set.card : ℝ) - 1) / O_set.card)
              else
                -(O_set.card : ℝ)⁻¹ * (1 + 2 * ((R_set.card : ℝ) - 1) / O_set.card) := fun o ↦ by
            by_cases hoU : st.isUnsat o.1 = true
            · rw [ite_eq_left hoU, Finset.sum_congr rfl fun f _ ↦ (show
                  (if f g₀ = o then
                    (if st.isUnsat o.1 = true then -(pmHits f o.1 : ℝ)
                    else -((pmHits f o.1 : ℝ) +
                      match findPartner st.pairs o.1 with
                      | some q₀ => (pmHits f q₀ : ℝ) | none => 0))
                  else 0) =
                  -(if f g₀ = o then (pmHits f o.1 : ℝ) else 0) from by
                rw [ite_eq_left hoU]; split_ifs <;> ring)]
              rw [Finset.sum_neg_distrib, mul_neg, avg_cond_pmHits R_set O_set g₀ o o.2,
                ite_eq_left rfl]
              ring
            · have hoUf := Bool.eq_false_iff.mpr hoU
              obtain ⟨q₀, hfp, hqo, hqO⟩ := hM_part o hoUf
              rw [ite_eq_right hoU, Finset.sum_congr rfl fun f _ ↦ (show
                  (if f g₀ = o then
                    (if st.isUnsat o.1 = true then -(pmHits f o.1 : ℝ)
                    else -((pmHits f o.1 : ℝ) +
                      match findPartner st.pairs o.1 with
                      | some q₀ => (pmHits f q₀ : ℝ) | none => 0))
                  else 0) =
                  -(if f g₀ = o then (pmHits f o.1 : ℝ) else 0) -
                    (if f g₀ = o then (pmHits f q₀ : ℝ) else 0) from by
                rw [ite_eq_right hoU, hfp]; split_ifs <;> ring)]
              rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_sub, mul_neg,
                avg_cond_pmHits R_set O_set g₀ o o.2, avg_cond_pmHits R_set O_set g₀ o hqO,
                ite_eq_left rfl, ite_eq_right hqo.symm]
              ring
          rw [Finset.sum_congr rfl fun o _ ↦ ho_eval o, hsum_O]
          change _ = -1 - ((U_set.card : ℝ) + 2 * M_set.card) *
            ((R_set.card : ℝ) - 1) / (O_set.card : ℝ) ^ 2
          have hUO_eq : (U_set.card : ℝ) + M_set.card = O_set.card := by
            exact_mod_cast (hpart_O.1 ▸ (Finset.card_union_of_disjoint hpart_O.2).symm)
          field_simp [hO_pos.ne']; nlinarith only [hUO_eq]
      · have hCf : ∀ i, st.isGreen (sq i) = false :=
          fun i ↦ Bool.eq_false_iff.mpr fun h ↦ hC ⟨i, h⟩
        by_cases hD : ∃ i, st.isPermissible (sq i) = true
        · rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, ite_eq_left hD]
          obtain ⟨i₀, hfD, hi₀⟩ := finRange_find?_some' (fun i ↦ st.isPermissible (sq i) &&
              decide (st.path.length < n))
            (let ⟨i, hi⟩ := hD; ⟨i, by simp [hi, hX_lt]⟩)
          have hper_f : ∀ f : R_set → O_set, ∑ iv : Fin k × Fin n,
              ((hamAdaptiveStrategy n k).choose t (hamFib hvalid f) sq iv).toReal *
                (hamYHist j (Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hamFib hvalid f)
                    (sq iv.1, iv.2)) - hamYHist j hist) =
              if j = 2 then 1 else 0 := fun f ↦ by
            obtain ⟨hv_f, hp_f, _, hUf, hMf, hGf, hPf, _⟩ := hamFib_state_congr hvalid f
            have hfA' : (List.finRange k).find?
                (fun i ↦ (hamStateOfHist (hamFib hvalid f)).isUnsat (sq i)) = none :=
              List.find?_eq_none.mpr fun i _ ↦ by simpa [hUf] using hAf i
            have hfB' : (List.finRange k).find?
                (fun i ↦ (hamStateOfHist (hamFib hvalid f)).isMatched (sq i)) = none :=
              List.find?_eq_none.mpr fun i _ ↦ by simpa [hMf] using hBf i
            have hfC' : (List.finRange k).find?
                (fun i ↦ (hamStateOfHist (hamFib hvalid f)).isGreen (sq i)) = none :=
              List.find?_eq_none.mpr fun i _ ↦ by simpa [hGf] using hCf i
            have hfD' : (List.finRange k).find?
                (fun i ↦ (hamStateOfHist (hamFib hvalid f)).isPermissible (sq i) &&
                  decide ((hamStateOfHist (hamFib hvalid f)).path.length < n)) = some i₀ := by
              simpa [hPf, hp_f] using hfD
            have hOut_eq : (Finset.univ.filter fun v : Fin n ↦
                !(v ∈ (hamStateOfHist (hamFib hvalid f)).path)) = O_set := by
              ext v; simp [O_set, mem_hamOutFinset, st, hp_f]
            rw [hamAdaptiveStrategy_choose, hamChoicePMF_def, ite_eq_left hv_f, hamStepPMF_def,
              hfA', hfB', hfC', hfD']
            dsimp only; simp_rw [hOut_eq]; rw [dite_eq_left hO_ne, sum_map_uniformFinsetPMF]
            have hstep_v : ∀ v ∈ O_set,
                hamYHist j (Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hamFib hvalid f) (sq i₀, v)) -
                  hamYHist j hist = if j = 2 then 1 else 0 := fun v hv ↦ by
              have hu_U : (hamStateOfHist (hamFib hvalid f)).isUnsat (sq i₀) = false :=
                (hUf _).trans (hAf i₀)
              have hu_M : (hamStateOfHist (hamFib hvalid f)).isMatched (sq i₀) = false :=
                (hMf _).trans (hBf i₀)
              have hu_G : (hamStateOfHist (hamFib hvalid f)).isGreen (sq i₀) = false :=
                (hGf _).trans (hCf i₀)
              have hu_P : ((hamStateOfHist (hamFib hvalid f)).isPermissible (sq i₀) &&
                  decide ((hamStateOfHist (hamFib hvalid f)).path.length < n)) = true := by
                simpa [hPf, hp_f] using hi₀
              have hv_np : v ∉ (hamStateOfHist (hamFib hvalid f)).path := by
                rw [hp_f]; exact (mem_hamOutFinset st v).mp hv
              have hv' : hamValidHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hamFib hvalid f)
                  (sq i₀, v)) := (hamValidHist_snoc _ _).mpr
                ⟨hv_f, by simp [HamState.isLegalEdge_def, hu_U, hu_M, hu_G, hu_P, hv_np]⟩
              rw [← hY_fib f, hamYHist_of_valid hv', hamYHist_of_valid hv_f]
              obtain ⟨dx, dy, dr⟩ := hamStep_caseD_delta (v := v) hv_f hu_U hu_M hu_G hu_P
              rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
                simp [dx, dy, dr]
            rw [Finset.sum_congr rfl hstep_v, Finset.sum_const, nsmul_eq_mul,
              inv_mul_cancel_left₀ hO_pos.ne']
          rw [Finset.sum_congr rfl fun f _ ↦ hper_f f, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, inv_mul_cancel_left₀ hF]
        · rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, ite_eq_right hD]
          have hDf : ∀ i, st.isPermissible (sq i) = false :=
            fun i ↦ Bool.eq_false_iff.mpr fun h ↦ hD ⟨i, h⟩
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun f _ ↦ ?_)
          obtain ⟨hv_f, hp_f, _, hUf, hMf, hGf, hPf, _⟩ := hamFib_state_congr hvalid f
          have hfA' : (List.finRange k).find?
              (fun i ↦ (hamStateOfHist (hamFib hvalid f)).isUnsat (sq i)) = none :=
            List.find?_eq_none.mpr fun i _ ↦ by simpa [hUf] using hAf i
          have hfB' : (List.finRange k).find?
              (fun i ↦ (hamStateOfHist (hamFib hvalid f)).isMatched (sq i)) = none :=
            List.find?_eq_none.mpr fun i _ ↦ by simpa [hMf] using hBf i
          have hfC' : (List.finRange k).find?
              (fun i ↦ (hamStateOfHist (hamFib hvalid f)).isGreen (sq i)) = none :=
            List.find?_eq_none.mpr fun i _ ↦ by simpa [hGf] using hCf i
          have hfD' : (List.finRange k).find?
              (fun i ↦ (hamStateOfHist (hamFib hvalid f)).isPermissible (sq i) &&
                decide ((hamStateOfHist (hamFib hvalid f)).path.length < n)) = none :=
            List.find?_eq_none.mpr fun i _ ↦ by simp [hPf, st, hDf i]
          rw [hamAdaptiveStrategy_choose, hamChoicePMF_def, ite_eq_left hv_f, hamStepPMF_def,
            hfA', hfB', hfC', hfD']
          dsimp only; rw [sum_pure_pmf]
          let z0 : Fin k := ⟨0, NeZero.pos k⟩
          have hu_U : (hamStateOfHist (hamFib hvalid f)).isUnsat (sq z0) = false :=
            (hUf _).trans (hAf z0)
          have hu_M : (hamStateOfHist (hamFib hvalid f)).isMatched (sq z0) = false :=
            (hMf _).trans (hBf z0)
          have hu_G : (hamStateOfHist (hamFib hvalid f)).isGreen (sq z0) = false :=
            (hGf _).trans (hCf z0)
          have hu_P : ((hamStateOfHist (hamFib hvalid f)).isPermissible (sq z0) &&
              decide ((hamStateOfHist (hamFib hvalid f)).path.length < n)) = false := by
            simp [hPf, st, hDf z0]
          have hv' : hamValidHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hamFib hvalid f)
              (sq z0, sq z0)) := (hamValidHist_snoc _ _).mpr
            ⟨hv_f, by simp [HamState.isLegalEdge_def, hu_U, hu_M, hu_G, hu_P]⟩
          rw [← hY_fib f, hamYHist_of_valid hv', hamYHist_of_valid hv_f]
          obtain ⟨dx, dy, dr⟩ := hamStep_caseE_delta (v := sq z0) hu_U hu_M hu_G hu_P
          rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
            simp [dx, dy, dr]


end FiberTrends

end Papers.arxiv_2302_13330
