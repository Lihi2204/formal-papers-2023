module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2311_08796.MultiWalker.Model

import TauCeti.Probability.Process.PathLaw.FiniteMarginals

/-!
# Interacting Edge-Reinforced Random Walks on $\mathbb{Z}$: Law Uniqueness and Invariances

Finite-cylinder probabilities, uniqueness of the path-space law (`map_eq_canonical`), one-step
conditional expectations (`condExp_next_step`, `condExp_next_step_of_bounded`), spatial,
permutation, and conditioned time-shift invariances (`translate`, `neg`, `permute`, `cond_shift`),
and prefix conditioning decompositions for the $K$-walker interacting ERRW on $\mathbb{Z}$
(Gantert--Michel--Reis, `arXiv:2311.08796v1`, §4.1).
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2311_08796

/-! ### Finite-Cylinder Formula and Path-Space Law Uniqueness -/

/-- Probability assigned by scheme `W` and initial state `x₀` to a finite path prefix `γ` of
length `n + 1`. -/
noncomputable def finitePathProb {K : ℕ} (W : ℤ → ℕ → ℝ) (x₀ : Fin K → ℤ) :
    ∀ n, (Fin (n + 1) → Fin K → ℤ) → ℝ
  | 0, γ => if γ 0 = x₀ then 1 else 0
  | n + 1, γ => finitePathProb W x₀ n (Fin.init γ) *
      stepTransitionProb W (prefixCrossingCount (Fin.init γ))
        (γ (Fin.last n).castSucc) (γ (Fin.last (n + 1)))
/-- Unfolding identity for `finitePathProb` at time `0`. -/
@[simp] theorem finitePathProb_zero {K : ℕ} (W : ℤ → ℕ → ℝ) (x₀ : Fin K → ℤ)
    (γ : Fin 1 → Fin K → ℤ) : finitePathProb W x₀ 0 γ = if γ 0 = x₀ then 1 else 0 := by rfl
/-- One-step recursion for `finitePathProb`. -/
@[simp] theorem finitePathProb_succ {K : ℕ} (W : ℤ → ℕ → ℝ) (x₀ : Fin K → ℤ) (n : ℕ)
    (γ : Fin (n + 2) → Fin K → ℤ) :
    finitePathProb W x₀ (n + 1) γ = finitePathProb W x₀ n (Fin.init γ) *
      stepTransitionProb W (prefixCrossingCount (Fin.init γ))
        (γ (Fin.last n).castSucc) (γ (Fin.last (n + 1))) := by rfl
/-- Nonnegativity of `finitePathProb` under a valid reinforcement scheme. -/
theorem finitePathProb_nonneg {K : ℕ} {W : ℤ → ℕ → ℝ} (hW : IsReinforcementScheme W)
    (x₀ : Fin K → ℤ) : ∀ n (γ : Fin (n + 1) → Fin K → ℤ), 0 ≤ finitePathProb W x₀ n γ
  | 0, γ => by simp; split_ifs <;> norm_num
  | n + 1, γ => mul_nonneg (finitePathProb_nonneg hW x₀ n (Fin.init γ))
      (stepTransitionProb_nonneg hW _ _ _)

private theorem comap_comp_equiv_eq {Ω : Type*} (f : Ω → ℤ) (e : ℤ ≃ ℤ) :
    MeasurableSpace.comap (fun ω ↦ e (f ω)) inferInstance =
      MeasurableSpace.comap f inferInstance := by
  refine le_antisymm (((measurable_of_countable (f := e)).comp (comap_measurable f)).comap_le) ?_
  have hle : Measurable[MeasurableSpace.comap (fun ω ↦ e (f ω)) inferInstance]
      (fun ω ↦ e.symm (e (f ω))) :=
    (measurable_of_countable (f := e.symm)).comp (comap_measurable (fun ω ↦ e (f ω)))
  exact (by convert hle using 1; ext ω; simp :
    Measurable[MeasurableSpace.comap (fun ω ↦ e (f ω)) inferInstance] f).comap_le

/-- Spatial translation leaves the natural joint filtration unchanged. -/
theorem multiHistory_translate {K : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (z₀ : ℤ) :
    multiHistory (fun i m ω ↦ X i m ω + z₀) (fun i m ↦ (hX i m).add_const z₀) =
      multiHistory X hX := by
  refine Filtration.ext (funext fun n ↦ ?_)
  have hc : ∀ i m, MeasurableSpace.comap (fun ω ↦ X i m ω + z₀) inferInstance =
      MeasurableSpace.comap (X i m) inferInstance :=
    fun i m ↦ comap_comp_equiv_eq (X i m) (Equiv.addRight z₀)
  simp_rw [multiHistory_apply, hc]

/-- Spatial reflection leaves the natural joint filtration unchanged. -/
theorem multiHistory_neg {K : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) :
    multiHistory (fun i m ω ↦ -X i m ω) (fun i m ↦ (hX i m).neg) = multiHistory X hX := by
  refine Filtration.ext (funext fun n ↦ ?_)
  have hc : ∀ i m, MeasurableSpace.comap (fun ω ↦ -X i m ω) inferInstance =
      MeasurableSpace.comap (X i m) inferInstance :=
    fun i m ↦ comap_comp_equiv_eq (X i m) (Equiv.neg ℤ)
  simp_rw [multiHistory_apply, hc]

/-- Permuting walker indices leaves the natural joint filtration unchanged. -/
theorem multiHistory_permute {K : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (e : Equiv.Perm (Fin K)) :
    multiHistory (fun i m ω ↦ X (e i) m ω) (fun i m ↦ hX (e i) m) = multiHistory X hX := by
  refine Filtration.ext (funext fun n ↦ ?_)
  have hsup : ∀ m, (⨆ i : Fin K, MeasurableSpace.comap (X (e i) m) inferInstance) =
      ⨆ j : Fin K, MeasurableSpace.comap (X j m) inferInstance := fun m ↦ le_antisymm
    (iSup_le fun i ↦ le_iSup (fun j ↦ MeasurableSpace.comap (X j m) inferInstance) (e i))
    (iSup_le fun j ↦ by
      simpa [e.apply_symm_apply] using le_iSup
        (fun i ↦ MeasurableSpace.comap (X (e i) m) inferInstance) (e.symm j))
  simp_rw [multiHistory_apply, hsup]

/-- Shifting forward by `n₀` yields a sub-σ-algebra at `m` contained in `𝒢_{n₀ + m}`. -/
theorem multiHistory_shift_le {K : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n₀ m : ℕ) :
    multiHistory (fun i k ω ↦ X i (n₀ + k) ω) (fun i k ↦ hX i (n₀ + k)) m ≤
      multiHistory X hX (n₀ + m) := by
  rw [multiHistory_apply, multiHistory_apply]
  exact iSup₂_le fun k hk ↦ iSup_le fun i ↦ le_iSup₂_of_le (n₀ + k) (Nat.add_le_add_left hk n₀)
    (le_iSup (fun j ↦ MeasurableSpace.comap (X j (n₀ + k)) inferInstance) i)

namespace IsMultiWalkerERRW
variable {K : ℕ} [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ} {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [NeZero K] mΩ in
private theorem eq_snoc_of_mem_stepEvent (X : Fin K → ℕ → Ω → ℤ) (n : ℕ) (i : Fin K) (b : Bool)
    {ω : Ω} (h1 : X i (n + 1) ω = if b then X i n ω + 1 else X i n ω - 1)
    (h2 : ∀ j ≠ i, X j (n + 1) ω = X j n ω) :
    multiPrefix X (n + 1) ω = Fin.snoc (α := fun _ ↦ Fin K → ℤ) (multiPrefix X n ω)
      (stepTarget (fun j ↦ X j n ω) (i, b)) := by
  ext m j; refine Fin.lastCases ?_ (fun r ↦ by simp [Fin.snoc_castSucc]) m
  by_cases hj : j = i <;> [subst hj; skip] <;> simp_all [stepTarget_def]

private theorem measure_prefix_step_of_right_or_left (h : IsMultiWalkerERRW W x₀ X P)
    {n : ℕ} (γ₀ : Fin (n + 1) → Fin K → ℤ) (i : Fin K) (b : Bool) :
    let x := γ₀ (Fin.last n); let y := stepTarget x (i, b)
    let A₀ : Set Ω := {ω | ∀ m : Fin (n + 1), ∀ j, X j m ω = γ₀ m j}
    let A₁ : Set Ω := {ω | ∀ m : Fin (n + 2), ∀ j,
      X j m ω = Fin.snoc (α := fun _ ↦ Fin K → ℤ) γ₀ y m j}
    P A₁ = P A₀ * ENNReal.ofReal (stepTransitionProb W (prefixCrossingCount γ₀) x y) := by
  intro x y A₀ A₁
  let E : Set Ω := {ω | X i (n + 1) ω = (if b then X i n ω + 1 else X i n ω - 1) ∧
    ∀ j ≠ i, X j (n + 1) ω = X j n ω}
  have hA₁_eq : A₁ = A₀ ∩ E := by
    ext ω; simp only [A₁, A₀, E, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun hω ↦ ?_, fun ⟨h0, hi, hne⟩ m j ↦ ?_⟩
    · have h0 : ∀ m : Fin (n + 1), ∀ j, X j m ω = γ₀ m j := fun m j ↦ by
        simpa [Fin.snoc_castSucc] using hω m.castSucc j
      refine ⟨h0, ?_, fun j hj ↦ ?_⟩ <;> [have h1 := hω (Fin.last (n + 1)) i;
          have h1 := hω (Fin.last (n + 1)) j] <;>
        [have h2 := h0 (Fin.last n) i; have h2 := h0 (Fin.last n) j]
      · simp only [Fin.snoc_last, Fin.val_last, y, stepTarget_def, Function.update_self] at h1 h2
        rw [h1, h2]
      · simp only [Fin.snoc_last, Fin.val_last, y, stepTarget_def,
          Function.update_of_ne hj] at h1 h2
        rw [h1, h2]
    · simpa [multiPrefix_apply, (funext fun r ↦ funext fun s ↦ by
          simpa [multiPrefix_apply] using h0 r s : multiPrefix X n ω = γ₀),
        (funext fun s ↦ h0 (Fin.last n) s : (fun s ↦ X s n ω) = x), y] using
        congrFun (congrFun (eq_snoc_of_mem_stepEvent X n i b hi hne) m) j
  have hE_meas : MeasurableSet E := by
    cases b <;> [simpa [E, sub_eq_add_neg] using h.measurableSet_stepEvent n i (-1);
      simpa [E] using h.measurableSet_stepEvent n i 1]
  have hA₀_meas := h.measurableSet_prefixEvent γ₀
  have hcond : P[E.indicator (1 : Ω → ℝ) | multiHistory X h.measurable_X n] =ᵐ[P] fun ω ↦
      stepBranchProb W (fun z ↦ multiCrossingCount X n z ω) (fun j ↦ X j n ω) (i, b) := by
    cases b <;> [simpa [E, stepBranchProb_def, multiEdgeWeight_def] using h.condProb_left n i;
      simpa [E, stepBranchProb_def, multiEdgeWeight_def] using h.condProb_right n i]
  have h_real : P.real A₁ = P.real A₀ * stepTransitionProb W (prefixCrossingCount γ₀) x y := by
    rw [show P.real A₁ = ∫ ω in A₀, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P from by
        rw [setIntegral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one, hA₁_eq],
      ← setIntegral_condExp (μ := P) ((multiHistory X h.measurable_X).le n)
        ((integrable_const (1 : ℝ)).indicator hE_meas) hA₀_meas,
      show ∫ ω in A₀, P[E.indicator (fun _ ↦ (1 : ℝ)) | multiHistory X h.measurable_X n] ω ∂P =
          ∫ _ω in A₀, stepTransitionProb W (prefixCrossingCount γ₀) x y ∂P from by
        refine setIntegral_congr_ae ((multiHistory X h.measurable_X).le n _ hA₀_meas) ?_
        filter_upwards [hcond] with ω hω hωA₀
        change P[E.indicator (1 : Ω → ℝ) | multiHistory X h.measurable_X n] ω = _; rw [hω]
        have hw : ∀ z, multiCrossingCount X n z ω = prefixCrossingCount γ₀ z := fun z ↦ by
          rw [← prefixCrossingCount_multiPrefix]; congr 1; ext r j
          rw [multiPrefix_apply]; exact hωA₀ r j
        simp only [y, stepTransitionProb_stepTarget,
          (funext fun j ↦ hωA₀ (Fin.last n) j : (fun j ↦ X j n ω) = x), hw],
      setIntegral_const, smul_eq_mul]
  rw [show P A₁ = ENNReal.ofReal (P.real A₁) from
      by rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)],
    h_real, ENNReal.ofReal_mul measureReal_nonneg, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- Finite-cylinder probability formula for any `K`-walker interacting ERRW. -/
theorem measure_prefix_eq_finitePathProb (h : IsMultiWalkerERRW W x₀ X P) :
    ∀ {n : ℕ} (γ : Fin (n + 1) → Fin K → ℤ),
      P {ω | ∀ m : Fin (n + 1), ∀ i, X i m ω = γ m i} = ENNReal.ofReal (finitePathProb W x₀ n γ)
  | 0, γ => by
    by_cases hγ : γ 0 = x₀
    · have hae : {ω | ∀ m : Fin 1, ∀ i, X i m ω = γ m i} =ᵐ[P] Set.univ := by
        filter_upwards [h.init_pos] with ω hω
        exact ⟨fun _ ↦ trivial, fun _ m i ↦ by
          rw [Fin.fin_one_eq_zero m]; simpa [hω i] using (congrFun hγ i).symm⟩
      rw [measure_congr hae, measure_univ, finitePathProb_zero, ite_eq_left_iff.mpr (fun h ↦
        absurd hγ h), ENNReal.ofReal_one]
    · have hae : {ω | ∀ m : Fin 1, ∀ i, X i m ω = γ m i} =ᵐ[P] (∅ : Set Ω) := by
        filter_upwards [h.init_pos] with ω hω
        exact ⟨fun hω' ↦ hγ (funext fun i ↦ (hω' 0 i).symm.trans (hω i)), False.elim⟩
      rw [measure_congr hae, measure_empty, finitePathProb_zero, ite_eq_right_iff.mpr (fun h ↦
        absurd h hγ), ENNReal.ofReal_zero]
  | n + 1, γ => by
    let γ₀ := Fin.init γ; let x := γ₀ (Fin.last n); let y := γ (Fin.last (n + 1))
    have hγ_eq : γ = Fin.snoc (α := fun _ ↦ Fin K → ℤ) γ₀ y := by
      ext m i; refine Fin.lastCases (by simp [y]) (fun r ↦ by simp [γ₀, Fin.init]) m
    have h_ih := h.measure_prefix_eq_finitePathProb γ₀
    by_cases hy : ∃ p : Fin K × Bool, y = stepTarget x p
    · obtain ⟨⟨i, b⟩, hy_eq⟩ := hy; have hstep := h.measure_prefix_step_of_right_or_left γ₀ i b
      dsimp only at hstep; rw [← hy_eq] at hstep; rw [hγ_eq]
      change P {ω | ∀ m : Fin (n + 2), ∀ j,
        X j m ω = Fin.snoc (α := fun _ ↦ Fin K → ℤ) γ₀ y m j} = _
      rw [hstep, h_ih, finitePathProb_succ,
        ← ENNReal.ofReal_mul (finitePathProb_nonneg h.scheme x₀ n _), Fin.init_snoc,
        show Fin.snoc (α := fun _ ↦ Fin K → ℤ) γ₀ y (Fin.last n).castSucc = x by simp [x],
        Fin.snoc_last]
    · have hnot : ¬∃ i : Fin K, (y i = x i + 1 ∨ y i = x i - 1) ∧ ∀ j ≠ i, y j = x j := by
        rintro ⟨i, hi | hi, hj⟩ <;> [exact hy ⟨(i, true), funext fun j ↦ by
          rw [stepTarget_def]; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]⟩;
          exact hy ⟨(i, false), funext fun j ↦ by
          rw [stepTarget_def]; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]⟩]
      have hae : {ω | ∀ m : Fin (n + 2), ∀ i, X i m ω = γ m i} =ᵐ[P] (∅ : Set Ω) := by
        filter_upwards [h.step_support n] with ω ⟨i, hi, hne⟩
        refine ⟨fun hω ↦ hnot ⟨i, ?_, fun j hj ↦ ?_⟩, False.elim⟩
        · have h1 := hω (Fin.last (n + 1)) i; have h0 := hω (Fin.last n).castSucc i
          simp only [Fin.val_last, Fin.val_castSucc] at h1 h0
          change γ (Fin.last (n + 1)) i = γ (Fin.last n).castSucc i + 1 ∨
            γ (Fin.last (n + 1)) i = γ (Fin.last n).castSucc i - 1; rw [← h1, ← h0]; exact hi
        · have h1 := hω (Fin.last (n + 1)) j; have h0 := hω (Fin.last n).castSucc j
          simp only [Fin.val_last, Fin.val_castSucc] at h1 h0
          change γ (Fin.last (n + 1)) j = γ (Fin.last n).castSucc j
          rw [← h1, ← h0]; exact hne j hj
      have hstep0 : stepTransitionProb W (prefixCrossingCount (Fin.init γ))
          (γ (Fin.last n).castSucc) (γ (Fin.last (n + 1))) = 0 :=
        stepTransitionProb_eq_zero_of_not_step _ _ hnot
      rw [measure_congr hae, measure_empty, finitePathProb_succ, hstep0, mul_zero,
        ENNReal.ofReal_zero]

/-- Uniqueness of the path-space law: every `K`-walker ERRW has the canonical Ionescu--Tulcea
law. -/
theorem map_eq_canonical (h : IsMultiWalkerERRW W x₀ X P) :
    P.map (fun ω n i ↦ X i n ω) = multiWalkerERRWMeasure K W h.scheme x₀ := by
  have hX_path : Measurable (fun ω n i ↦ X i n ω) :=
    measurable_pi_iff.mpr fun n ↦ measurable_pi_iff.mpr fun i ↦ h.measurable_X i n
  have h_succ : ∀ n : ℕ,
      (P.map (fun ω m i ↦ X i m ω)).map (TauCeti.Probability.prefixProj (Fin K → ℤ) (n + 1)) =
        (multiWalkerERRWMeasure K W h.scheme x₀).map
          (TauCeti.Probability.prefixProj (Fin K → ℤ) (n + 1)) := by
    intro n; refine Measure.ext_of_singleton fun γ ↦ ?_
    rw [Measure.map_map (TauCeti.Probability.measurable_prefixProj _) hX_path,
      Measure.map_apply ((TauCeti.Probability.measurable_prefixProj _).comp hX_path)
        (measurableSet_singleton γ),
      show (TauCeti.Probability.prefixProj (Fin K → ℤ) (n + 1) ∘ fun ω m i ↦ X i m ω) ⁻¹' {γ} =
        {ω | ∀ m : Fin (n + 1), ∀ i, X i m ω = γ m i} from by
        ext ω; simp [TauCeti.Probability.prefixProj_apply, funext_iff],
      h.measure_prefix_eq_finitePathProb γ,
      Measure.map_apply (TauCeti.Probability.measurable_prefixProj _) (measurableSet_singleton γ),
      show (TauCeti.Probability.prefixProj (Fin K → ℤ) (n + 1)) ⁻¹' {γ} =
        {ω | ∀ m : Fin (n + 1), ∀ i, multiCoord i m ω = γ m i} from by
        ext ω; simp [TauCeti.Probability.prefixProj_apply, multiCoord_apply, funext_iff],
      (isMultiWalkerERRW_canonical K W h.scheme x₀).measure_prefix_eq_finitePathProb γ]
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ ?_
  let trunc : (Fin (n + 1) → Fin K → ℤ) → (Fin n → Fin K → ℤ) := fun γ m ↦ γ m.castSucc
  have htrunc : Measurable trunc := measurable_pi_iff.mpr fun m ↦ measurable_pi_apply m.castSucc
  rw [show TauCeti.Probability.prefixProj (Fin K → ℤ) n =
      trunc ∘ TauCeti.Probability.prefixProj (Fin K → ℤ) (n + 1) from by ext x m i; rfl,
    ← Measure.map_map htrunc (TauCeti.Probability.measurable_prefixProj _), h_succ n,
    Measure.map_map htrunc (TauCeti.Probability.measurable_prefixProj _)]

/-! ### Conditional Expectations and Law Invariances -/

/-- One-step conditional expectation formula for any integrable function of the prefix up to time
`n + 1`. -/
theorem condExp_next_step (h : IsMultiWalkerERRW W x₀ X P) {n : ℕ}
    {f : (Fin (n + 2) → Fin K → ℤ) → ℝ}
    (hf : Integrable (fun ω ↦ f (multiPrefix X (n + 1) ω)) P) :
    P[fun ω ↦ f (multiPrefix X (n + 1) ω) | multiHistory X h.measurable_X n] =ᵐ[P]
      fun ω ↦ (1 / (K : ℝ)) * ∑ i : Fin K,
        (multiEdgeWeight W X n (X i n ω) ω /
          (multiEdgeWeight W X n (X i n ω - 1) ω + multiEdgeWeight W X n (X i n ω) ω) *
          f (Fin.snoc (multiPrefix X n ω) (Function.update (fun j ↦ X j n ω) i (X i n ω + 1))) +
         multiEdgeWeight W X n (X i n ω - 1) ω /
          (multiEdgeWeight W X n (X i n ω - 1) ω + multiEdgeWeight W X n (X i n ω) ω) *
          f (Fin.snoc (multiPrefix X n ω)
            (Function.update (fun j ↦ X j n ω) i (X i n ω - 1)))) := by
  let E (b : Bool) (i : Fin K) : Set Ω := {ω | X i (n + 1) ω =
    (if b then X i n ω + 1 else X i n ω - 1) ∧ ∀ j ≠ i, X j (n + 1) ω = X j n ω}
  let g (b : Bool) (i : Fin K) (ω : Ω) : ℝ := f (Fin.snoc (α := fun _ ↦ Fin K → ℤ)
    (multiPrefix X n ω) (stepTarget (fun j ↦ X j n ω) (i, b)))
  have hE_meas (b : Bool) (i : Fin K) : MeasurableSet (E b i) := by
    cases b <;> [simpa [E, sub_eq_add_neg] using h.measurableSet_stepEvent n i (-1);
      simpa [E] using h.measurableSet_stepEvent n i 1]
  have h_decomp : (fun ω ↦ f (multiPrefix X (n + 1) ω)) =ᵐ[P] ∑ i : Fin K,
      (g true i * (E true i).indicator (1 : Ω → ℝ) +
        g false i * (E false i).indicator (1 : Ω → ℝ)) := by
    filter_upwards [h.step_support n] with ω ⟨i₀, hi₀, hne₀⟩
    have hdisj : ∀ b i, i ≠ i₀ → ω ∉ E b i := fun b i hii hω ↦ by
      have h1 := hω.1; have h2 := hne₀ i hii
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 <;> omega
    simp only [Finset.sum_apply, Pi.add_apply, Pi.mul_apply]; rw [Finset.sum_eq_single i₀]
    · rcases hi₀ with hi₀ | hi₀ <;>
        [have hT : ω ∈ E true i₀ := ⟨hi₀, hne₀⟩; have hF : ω ∈ E false i₀ := ⟨hi₀, hne₀⟩]
      · have hF : ω ∉ E false i₀ := fun hω ↦ by have h1 := hω.1; simp at h1; omega
        simp [hT, hF, g, eq_snoc_of_mem_stepEvent X n i₀ true hi₀ hne₀]
      · have hT : ω ∉ E true i₀ := fun hω ↦ by have h1 := hω.1; simp at h1; omega
        simp [hT, hF, g, eq_snoc_of_mem_stepEvent X n i₀ false hi₀ hne₀]
    · intro i _ hii; simp [hdisj true i hii, hdisj false i hii]
    · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
  have hg_sm (b : Bool) (i : Fin K) :
      StronglyMeasurable[multiHistory X h.measurable_X n] (g b i) := by
    let φ : (Fin (n + 1) → Fin K → ℤ) → ℝ := fun γ ↦
      f (Fin.snoc (α := fun _ ↦ Fin K → ℤ) γ (stepTarget (γ (Fin.last n)) (i, b)))
    rw [show g b i = φ ∘ multiPrefix X n from by
      ext ω; simp [g, φ, show multiPrefix X n ω (Fin.last n) = fun j ↦ X j n ω from
        funext fun j ↦ by simp [Fin.val_last]]]
    exact ((measurable_of_countable (f := φ)).comp
      (measurable_multiPrefix_history h.measurable_X n)).stronglyMeasurable
  have hg_int (b : Bool) (i : Fin K) : Integrable (g b i * (E b i).indicator (1 : Ω → ℝ)) P := by
    rw [show g b i * (E b i).indicator (1 : Ω → ℝ) =
        (E b i).indicator (fun ω ↦ f (multiPrefix X (n + 1) ω)) from by
      ext ω; by_cases hω : ω ∈ E b i <;>
        [simp [hω, g, eq_snoc_of_mem_stepEvent X n i b hω.1 hω.2]; simp [hω]]]
    exact hf.indicator (hE_meas b i)
  have h3 : ∀ i : Fin K, P[g true i * (E true i).indicator (1 : Ω → ℝ) +
        g false i * (E false i).indicator (1 : Ω → ℝ) | multiHistory X h.measurable_X n] =ᵐ[P]
      g true i * P[(E true i).indicator (1 : Ω → ℝ) | multiHistory X h.measurable_X n] +
        g false i * P[(E false i).indicator (1 : Ω → ℝ) | multiHistory X h.measurable_X n] :=
    fun i ↦ (condExp_add (hg_int true i) (hg_int false i) _).trans (EventuallyEq.add
      (condExp_mul_of_stronglyMeasurable_left (hg_sm true i) (hg_int true i)
        ((integrable_const 1).indicator (hE_meas true i)))
      (condExp_mul_of_stronglyMeasurable_left (hg_sm false i) (hg_int false i)
        ((integrable_const 1).indicator (hE_meas false i))))
  filter_upwards [condExp_congr_ae (m := multiHistory X h.measurable_X n) h_decomp,
    condExp_finsetSum (μ := P) (s := Finset.univ)
      (fun i _ ↦ (hg_int true i).add (hg_int false i)) (multiHistory X h.measurable_X n),
    ae_all_iff.mpr h3, ae_all_iff.mpr (h.condProb_right n),
    ae_all_iff.mpr (h.condProb_left n)] with ω hω1 hω2 hω3 hωR hωL
  rw [hω1, hω2]; simp only [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hR : P[(E true i).indicator (1 : Ω → ℝ) | multiHistory X h.measurable_X n] ω = _ := hωR i
  have hL : P[(E false i).indicator (1 : Ω → ℝ) | multiHistory X h.measurable_X n] ω = _ := hωL i
  rw [hω3 i]; dsimp only [Pi.add_apply, Pi.mul_apply] at *; rw [hR, hL]
  simp only [g, stepTarget_def, ↓reduceIte, Bool.false_eq_true]; ring

/-- One-step conditional expectation formula for any bounded function of the prefix up to time
`n + 1`. -/
theorem condExp_next_step_of_bounded (h : IsMultiWalkerERRW W x₀ X P) {n : ℕ}
    {f : (Fin (n + 2) → Fin K → ℤ) → ℝ} {C : ℝ} (hf_bound : ∀ γ, |f γ| ≤ C) :
    P[fun ω ↦ f (multiPrefix X (n + 1) ω) | multiHistory X h.measurable_X n] =ᵐ[P]
      fun ω ↦ (1 / (K : ℝ)) * ∑ i : Fin K,
        (multiEdgeWeight W X n (X i n ω) ω /
          (multiEdgeWeight W X n (X i n ω - 1) ω + multiEdgeWeight W X n (X i n ω) ω) *
          f (Fin.snoc (multiPrefix X n ω) (Function.update (fun j ↦ X j n ω) i (X i n ω + 1))) +
         multiEdgeWeight W X n (X i n ω - 1) ω /
          (multiEdgeWeight W X n (X i n ω - 1) ω + multiEdgeWeight W X n (X i n ω) ω) *
          f (Fin.snoc (multiPrefix X n ω)
            (Function.update (fun j ↦ X j n ω) i (X i n ω - 1)))) :=
  h.condExp_next_step (Integrable.of_bound ((measurable_of_countable (f := f)).comp
    (measurable_multiPrefix h.measurable_X (n + 1))).aestronglyMeasurable
    C (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hf_bound _))

omit [NeZero K] mΩ in
private theorem multiEdgeWeight_translate_pair (W : ℤ → ℕ → ℝ) (X : Fin K → ℕ → Ω → ℤ)
    (z₀ : ℤ) (n : ℕ) (i : Fin K) (ω : Ω) :
    multiEdgeWeight (fun z k ↦ W (z - z₀) k) (fun i m ω ↦ X i m ω + z₀) n
        (X i n ω + z₀ - 1) ω = multiEdgeWeight W X n (X i n ω - 1) ω ∧
      multiEdgeWeight (fun z k ↦ W (z - z₀) k) (fun i m ω ↦ X i m ω + z₀) n
        (X i n ω + z₀) ω = multiEdgeWeight W X n (X i n ω) ω := by
  simp only [multiEdgeWeight_def, multiCrossingCount_translate]
  exact ⟨by rw [show X i n ω + z₀ - 1 - z₀ = X i n ω - 1 by omega],
    by rw [show X i n ω + z₀ - z₀ = X i n ω by omega]⟩

omit [NeZero K] mΩ in
private theorem multiEdgeWeight_neg_eq (W : ℤ → ℕ → ℝ) (X : Fin K → ℕ → Ω → ℤ)
    (n : ℕ) (i : Fin K) (ω : Ω) :
    multiEdgeWeight (fun z k ↦ W (-z - 1) k) (fun i m ω ↦ -X i m ω) n (-X i n ω) ω =
      multiEdgeWeight W X n (X i n ω - 1) ω ∧
    multiEdgeWeight (fun z k ↦ W (-z - 1) k) (fun i m ω ↦ -X i m ω) n (-X i n ω - 1) ω =
      multiEdgeWeight W X n (X i n ω) ω := by
  simp only [multiEdgeWeight_def, multiCrossingCount_neg]
  exact ⟨by rw [show - -X i n ω - 1 = X i n ω - 1 by omega],
    by rw [show -(-X i n ω - 1) - 1 = X i n ω by omega]⟩

omit [NeZero K] mΩ in
private theorem stepEvent_translate_eq (X : Fin K → ℕ → Ω → ℤ) (z₀ : ℤ) (n : ℕ) (i : Fin K)
    (d : ℤ) : {ω | X i (n + 1) ω + z₀ = X i n ω + z₀ + d ∧
        ∀ j ≠ i, X j (n + 1) ω + z₀ = X j n ω + z₀} =
      {ω | X i (n + 1) ω = X i n ω + d ∧ ∀ j ≠ i, X j (n + 1) ω = X j n ω} := by
  ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> rintro ⟨h1, h2⟩ <;>
    refine ⟨by omega, fun j hj ↦ ?_⟩ <;> have := h2 j hj <;> omega

omit [NeZero K] mΩ in
private theorem stepEvent_neg_eq (X : Fin K → ℕ → Ω → ℤ) (n : ℕ) (i : Fin K) (d : ℤ) :
    {ω | -X i (n + 1) ω = -X i n ω + d ∧ ∀ j ≠ i, -X j (n + 1) ω = -X j n ω} =
      {ω | X i (n + 1) ω = X i n ω - d ∧ ∀ j ≠ i, X j (n + 1) ω = X j n ω} := by
  ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> rintro ⟨h1, h2⟩ <;>
    refine ⟨by omega, fun j hj ↦ ?_⟩ <;> have := h2 j hj <;> omega

omit [NeZero K] mΩ in
private theorem stepEvent_permute_eq (X : Fin K → ℕ → Ω → ℤ) (e : Equiv.Perm (Fin K))
    (n : ℕ) (i : Fin K) (d : ℤ) :
    {ω | X (e i) (n + 1) ω = X (e i) n ω + d ∧ ∀ j ≠ i, X (e j) (n + 1) ω = X (e j) n ω} =
      {ω | X (e i) (n + 1) ω = X (e i) n ω + d ∧ ∀ j ≠ e i, X j (n + 1) ω = X j n ω} := by
  ext ω; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro _
  refine ⟨fun hall j hj ↦ ?_, fun hall j hj ↦ hall (e j) fun h' ↦ hj (e.injective h')⟩
  simpa [e.apply_symm_apply] using hall (e.symm j) fun h' ↦ hj (e.symm_apply_eq.mp h')

/-- Spatial translation invariance: shifting all walkers by `z₀` yields an ERRW with shifted
initial position `x₀ + z₀` and shifted reinforcement scheme `fun z k ↦ W (z - z₀) k`. -/
theorem translate (h : IsMultiWalkerERRW W x₀ X P) (z₀ : ℤ) :
    IsMultiWalkerERRW (fun z k ↦ W (z - z₀) k) (fun i ↦ x₀ i + z₀)
      (fun i n ω ↦ X i n ω + z₀) P where
  scheme := h.scheme.translate z₀; measurable_X i n := (h.measurable_X i n).add_const z₀
  init_pos := by filter_upwards [h.init_pos] with ω hω i; simp [hω i]
  step_support n := by
    filter_upwards [h.step_support n] with ω ⟨i, hi, hne⟩
    refine ⟨i, ?_, fun j hj ↦ by simp [hne j hj]⟩
    rcases hi with hi | hi <;> [left; right] <;> omega
  condProb_right n i := by
    rw [stepEvent_translate_eq X z₀ n i 1, multiHistory_translate h.measurable_X z₀]
    filter_upwards [h.condProb_right n i] with ω hω
    obtain ⟨hw1, hw0⟩ := multiEdgeWeight_translate_pair W X z₀ n i ω; rw [hw1, hw0]; exact hω
  condProb_left n i := by
    rw [show {ω | X i (n + 1) ω + z₀ = X i n ω + z₀ - 1 ∧
        ∀ j ≠ i, X j (n + 1) ω + z₀ = X j n ω + z₀} =
        {ω | X i (n + 1) ω = X i n ω - 1 ∧ ∀ j ≠ i, X j (n + 1) ω = X j n ω} from by
        simpa [sub_eq_add_neg] using stepEvent_translate_eq X z₀ n i (-1),
      multiHistory_translate h.measurable_X z₀]
    filter_upwards [h.condProb_left n i] with ω hω
    obtain ⟨hw1, hw0⟩ := multiEdgeWeight_translate_pair W X z₀ n i ω; rw [hw1, hw0]; exact hω

/-- Spatial reflection invariance: negating all walkers yields an ERRW with negated initial
position `-x₀` and reflected reinforcement scheme `fun z k ↦ W (-z - 1) k`. -/
theorem neg (h : IsMultiWalkerERRW W x₀ X P) :
    IsMultiWalkerERRW (fun z k ↦ W (-z - 1) k) (fun i ↦ -x₀ i) (fun i n ω ↦ -X i n ω) P where
  scheme := h.scheme.neg; measurable_X i n := (h.measurable_X i n).neg
  init_pos := by filter_upwards [h.init_pos] with ω hω i; simp [hω i]
  step_support n := by
    filter_upwards [h.step_support n] with ω ⟨i, hi, hne⟩
    refine ⟨i, ?_, fun j hj ↦ by simp [hne j hj]⟩
    rcases hi with hi | hi <;> [right; left] <;> omega
  condProb_right n i := by
    rw [stepEvent_neg_eq X n i 1, multiHistory_neg h.measurable_X]
    filter_upwards [h.condProb_left n i] with ω hω
    obtain ⟨hw1, hw0⟩ := multiEdgeWeight_neg_eq W X n i ω
    rw [hw1, hw0, add_comm (multiEdgeWeight W X n (X i n ω) ω)]; exact hω
  condProb_left n i := by
    rw [show {ω | -X i (n + 1) ω = -X i n ω - 1 ∧ ∀ j ≠ i, -X j (n + 1) ω = -X j n ω} =
        {ω | X i (n + 1) ω = X i n ω + 1 ∧ ∀ j ≠ i, X j (n + 1) ω = X j n ω} from by
        simpa [sub_eq_add_neg] using stepEvent_neg_eq X n i (-1),
      multiHistory_neg h.measurable_X]
    filter_upwards [h.condProb_right n i] with ω hω
    obtain ⟨hw1, hw0⟩ := multiEdgeWeight_neg_eq W X n i ω
    rw [hw1, hw0, add_comm (multiEdgeWeight W X n (X i n ω) ω)]; exact hω

/-- Walker-permutation invariance: relabeling walkers by `e : Equiv.Perm (Fin K)` yields an ERRW
with initial positions `x₀ ∘ e` and the same reinforcement scheme `W`. -/
theorem permute (h : IsMultiWalkerERRW W x₀ X P) (e : Equiv.Perm (Fin K)) :
    IsMultiWalkerERRW W (fun i ↦ x₀ (e i)) (fun i n ω ↦ X (e i) n ω) P where
  scheme := h.scheme
  measurable_X i n := h.measurable_X (e i) n
  init_pos := by filter_upwards [h.init_pos] with ω hω i; exact hω (e i)
  step_support n := by
    filter_upwards [h.step_support n] with ω ⟨i, hi, hne⟩
    refine ⟨e.symm i, by simpa [e.apply_symm_apply] using hi, fun j hj ↦ ?_⟩
    exact hne (e j) fun h' ↦ hj (e.eq_symm_apply.mpr h')
  condProb_right n i := by
    rw [stepEvent_permute_eq X e n i 1, multiHistory_permute h.measurable_X e]
    filter_upwards [h.condProb_right n (e i)] with ω hω
    simpa only [multiEdgeWeight_permute] using hω
  condProb_left n i := by
    rw [show {ω | X (e i) (n + 1) ω = X (e i) n ω - 1 ∧
        ∀ j ≠ i, X (e j) (n + 1) ω = X (e j) n ω} =
        {ω | X (e i) (n + 1) ω = X (e i) n ω - 1 ∧
          ∀ j ≠ e i, X j (n + 1) ω = X j n ω} from by
        simpa [sub_eq_add_neg] using stepEvent_permute_eq X e n i (-1),
      multiHistory_permute h.measurable_X e]
    filter_upwards [h.condProb_left n (e i)] with ω hω
    simpa only [multiEdgeWeight_permute] using hω

private theorem cond_shift_condProb (h : IsMultiWalkerERRW W x₀ X P) (n₀ : ℕ)
    (γ : Fin (n₀ + 1) → Fin K → ℤ)
    (hγ : 0 < P {ω | ∀ m : Fin (n₀ + 1), ∀ i, X i m ω = γ m i}) (m : ℕ) (i : Fin K) (b : Bool) :
    let A : Set Ω := {ω | ∀ r : Fin (n₀ + 1), ∀ j, X j r ω = γ r j}
    let Q : Measure Ω := P[|A]; let Y : Fin K → ℕ → Ω → ℤ := fun j k ω ↦ X j (n₀ + k) ω
    let W' : ℤ → ℕ → ℝ := fun z k ↦ W z (prefixCrossingCount γ z + k)
    let E : Set Ω := {ω | Y i (m + 1) ω = (if b then Y i m ω + 1 else Y i m ω - 1) ∧
      ∀ j ≠ i, Y j (m + 1) ω = Y j m ω}
    Q[E.indicator (1 : Ω → ℝ) |
        multiHistory Y (fun j k ↦ h.measurable_X j (n₀ + k)) m] =ᵐ[Q]
      fun ω ↦ stepBranchProb W' (fun z ↦ multiCrossingCount Y m z ω)
        (fun j ↦ Y j m ω) (i, b) := by
  intro A Q Y W' E
  have hQ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure hγ.ne'
  let ℱY := multiHistory Y (fun j k ↦ h.measurable_X j (n₀ + k))
  let ℱX := multiHistory X h.measurable_X
  have hE_meas : MeasurableSet E := by
    cases b
    · simpa [E, Y, sub_eq_add_neg, Nat.add_assoc] using h.measurableSet_stepEvent (n₀ + m) i (-1)
    · simpa [E, Y, Nat.add_assoc] using h.measurableSet_stepEvent (n₀ + m) i 1
  let g : Ω → ℝ := fun ω ↦
    stepBranchProb W' (fun z ↦ multiCrossingCount Y m z ω) (fun j ↦ Y j m ω) (i, b)
  have hg_sm : StronglyMeasurable[ℱY m] g := by
    have hR :=
      measurable_multiEdgeWeight_at_history W' (fun j k ↦ h.measurable_X j (n₀ + k)) m i 0
    have hL :=
      measurable_multiEdgeWeight_at_history W' (fun j k ↦ h.measurable_X j (n₀ + k)) m i (-1)
    simp only [add_zero, ← sub_eq_add_neg] at hR hL
    have hnum : Measurable[ℱY m] (fun ω ↦ if b then multiEdgeWeight W' Y m (Y i m ω) ω
          else multiEdgeWeight W' Y m (Y i m ω - 1) ω) := by cases b <;> simpa using ‹_›
    have hg_eq : g = fun ω ↦ (1 / (K : ℝ)) *
        ((if b then multiEdgeWeight W' Y m (Y i m ω) ω
          else multiEdgeWeight W' Y m (Y i m ω - 1) ω) /
        (multiEdgeWeight W' Y m (Y i m ω - 1) ω + multiEdgeWeight W' Y m (Y i m ω) ω)) := by
      ext ω; simp [g, stepBranchProb_def, multiEdgeWeight_def]
    rw [hg_eq]
    exact (measurable_const.mul (hnum.div (hL.add hR))).stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱY.le m)
    ((integrable_const 1).indicator hE_meas)
    (fun _ _ _ ↦ (Integrable.of_bound (hg_sm.mono (ℱY.le m)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        have hW' := h.scheme.shiftCount (prefixCrossingCount γ)
        rw [Real.norm_eq_abs, abs_of_nonneg (stepBranchProb_nonneg hW' _ _ _)]
        exact stepBranchProb_le_one hW' _ _ _)).integrableOn)
    ?_ hg_sm.aestronglyMeasurable).symm
  intro s hs _
  have hsA_X : MeasurableSet[ℱX (n₀ + m)] (s ∩ A) := (multiHistory_shift_le h.measurable_X n₀ m
    _ hs).inter (ℱX.mono (Nat.le_add_right n₀ m) _ (h.measurableSet_prefixEvent γ))
  have h_scale : ∀ f : Ω → ℝ,
      ∫ ω in s, f ω ∂Q = (P A).toReal⁻¹ * ∫ ω in s ∩ A, f ω ∂P := fun f ↦ by
    simp only [Q, ProbabilityTheory.cond]; rw [Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_inv, smul_eq_mul, Measure.restrict_restrict (ℱY.le m _ hs)]
  have hcondX : P[E.indicator (1 : Ω → ℝ) | ℱX (n₀ + m)] =ᵐ[P] fun ω ↦ stepBranchProb W
      (fun z ↦ multiCrossingCount X (n₀ + m) z ω) (fun j ↦ X j (n₀ + m) ω) (i, b) := by
    cases b <;> [simpa [E, Y, stepBranchProb_def, multiEdgeWeight_def, Nat.add_assoc] using
      h.condProb_left (n₀ + m) i;
      simpa [E, Y, stepBranchProb_def, multiEdgeWeight_def, Nat.add_assoc] using
      h.condProb_right (n₀ + m) i]
  rw [h_scale g, h_scale (E.indicator (fun _ ↦ (1 : ℝ)))]; congr 1
  calc ∫ ω in s ∩ A, g ω ∂P
      = ∫ ω in s ∩ A, P[E.indicator (1 : Ω → ℝ) | ℱX (n₀ + m)] ω ∂P := by
        refine setIntegral_congr_ae (ℱX.le (n₀ + m) _ hsA_X) ?_
        filter_upwards [hcondX] with ω hω hωsA
        have hcross : ∀ z, prefixCrossingCount γ z = multiCrossingCount X n₀ z ω := fun z ↦ by
          rw [← prefixCrossingCount_multiPrefix X n₀ z ω]; congr 1; ext r j
          rw [multiPrefix_apply]; exact (hωsA.2 r j).symm
        simp only [g, stepBranchProb_def, Y, W', multiCrossingCount_add, hcross, hω]
    _ = ∫ ω in s ∩ A, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
        setIntegral_condExp (ℱX.le (n₀ + m)) ((integrable_const 1).indicator hE_meas) hsA_X

/-- Conditioned time-shift invariance: given a prefix `γ` of length `n₀ + 1` occurring with
positive probability, under `P[|A_γ]` the shifted process `fun i m ω ↦ X i (n₀ + m) ω` is a
`K`-walker ERRW starting at `γ (Fin.last n₀)` with crossing offsets `prefixCrossingCount γ`. -/
theorem cond_shift (h : IsMultiWalkerERRW W x₀ X P) (n₀ : ℕ) (γ : Fin (n₀ + 1) → Fin K → ℤ)
    (hγ : 0 < P {ω | ∀ m : Fin (n₀ + 1), ∀ i, X i m ω = γ m i}) : @IsMultiWalkerERRW K _ Ω mΩ
      (fun z k ↦ W z (prefixCrossingCount γ z + k)) (γ (Fin.last n₀))
      (fun i m ω ↦ X i (n₀ + m) ω) (P[|{ω | ∀ m : Fin (n₀ + 1), ∀ i, X i m ω = γ m i}])
      (ProbabilityTheory.cond_isProbabilityMeasure hγ.ne') := by
  have hQ : IsProbabilityMeasure (P[|{ω | ∀ m : Fin (n₀ + 1), ∀ i, X i m ω = γ m i}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hγ.ne'
  refine ⟨h.scheme.shiftCount (prefixCrossingCount γ), fun i m ↦ h.measurable_X i (n₀ + m),
    ?_, ?_, ?_, ?_⟩
  · let A := {ω | ∀ m : Fin (n₀ + 1), ∀ i, X i m ω = γ m i}
    have hA_meas := (multiHistory X h.measurable_X).le n₀ _ (h.measurableSet_prefixEvent γ)
    have hae : ∀ᵐ ω ∂P[|A], ω ∈ A := by
      rw [ae_iff, cond_apply hA_meas, show A ∩ {a | a ∉ A} = ∅ from Set.inter_compl_self A,
        measure_empty, mul_zero]
    filter_upwards [hae] with ω hω i; simpa [Fin.val_last] using hω (Fin.last n₀) i
  · intro m; filter_upwards [ProbabilityTheory.cond_absolutelyContinuous (μ := P)
      (s := {ω | ∀ r : Fin (n₀ + 1), ∀ i, X i r ω = γ r i}) (h.step_support (n₀ + m))] with ω hω
    simpa [Nat.add_assoc] using hω
  · intro m i; filter_upwards [h.cond_shift_condProb n₀ γ hγ m i true] with ω hω
    simpa [stepBranchProb_def, multiEdgeWeight_def] using hω
  · intro m i; filter_upwards [h.cond_shift_condProb n₀ γ hγ m i false] with ω hω
    simpa [stepBranchProb_def, multiEdgeWeight_def] using hω

omit [NeZero K] mΩ in
private theorem prefixEvent_pairwise_disjoint (X : Fin K → ℕ → Ω → ℤ) (n₀ : ℕ) :
    Pairwise fun γ₁ γ₂ : Fin (n₀ + 1) → Fin K → ℤ ↦
      Disjoint {ω | ∀ m : Fin (n₀ + 1), ∀ i, X i m ω = γ₁ m i}
        {ω | ∀ m : Fin (n₀ + 1), ∀ i, X i m ω = γ₂ m i} := fun _ _ hne ↦
  Set.disjoint_left.mpr fun _ h1 h2 ↦
    hne (funext fun m ↦ funext fun i ↦ (h1 m i).symm.trans (h2 m i))

/-- Decomposition of an event's probability over positive-probability prefixes at time `n₀`. -/
theorem measure_eq_tsum_cond_prefix (h : IsMultiWalkerERRW W x₀ X P) (n₀ : ℕ)
    {E : Set Ω} (hE : MeasurableSet E) :
    P E = ∑' γ : Fin (n₀ + 1) → Fin K → ℤ, P {ω | ∀ m : Fin (n₀ + 1), ∀ i, X i m ω = γ m i} *
      (P[|{ω | ∀ m : Fin (n₀ + 1), ∀ i, X i m ω = γ m i}]) E := by
  let A (γ : Fin (n₀ + 1) → Fin K → ℤ) : Set Ω := {ω | ∀ m : Fin (n₀ + 1), ∀ i, X i m ω = γ m i}
  have hA_meas : ∀ γ, MeasurableSet (A γ) := fun γ ↦
    (multiHistory X h.measurable_X).le n₀ _ (h.measurableSet_prefixEvent γ)
  have hdisj : Pairwise fun γ₁ γ₂ ↦ Disjoint (E ∩ A γ₁) (E ∩ A γ₂) := fun _ _ hne ↦
    (prefixEvent_pairwise_disjoint X n₀ hne).mono Set.inter_subset_right Set.inter_subset_right
  have hunion : E = ⋃ γ : Fin (n₀ + 1) → Fin K → ℤ, E ∩ A γ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, A, Set.mem_ofPred_eq]
    exact ⟨fun hω ↦ ⟨multiPrefix X n₀ ω, hω, fun _ _ ↦ by rw [multiPrefix_apply]⟩,
      fun ⟨_, hω, _⟩ ↦ hω⟩
  conv_lhs => rw [hunion]; rw [measure_iUnion hdisj fun γ ↦ hE.inter (hA_meas γ)]
  exact tsum_congr fun γ ↦ by rw [mul_comm, cond_mul_eq_inter (hA_meas γ), Set.inter_comm]

/-- If a measurable event holds almost surely under `P[|A_γ]` for every positive-probability
trajectory prefix `γ` of length `n₀ + 1`, then it holds `P`-almost surely. -/
theorem ae_of_forall_cond_prefix (h : IsMultiWalkerERRW W x₀ X P) (n₀ : ℕ)
    {E : Set Ω} (hE : MeasurableSet E) (hcond : ∀ γ : Fin (n₀ + 1) → Fin K → ℤ,
      0 < P {ω | ∀ m : Fin (n₀ + 1), ∀ i, X i m ω = γ m i} →
      (P[|{ω | ∀ m : Fin (n₀ + 1), ∀ i, X i m ω = γ m i}]) E = 1) : P E = 1 := by
  let A (γ : Fin (n₀ + 1) → Fin K → ℤ) : Set Ω := {ω | ∀ m : Fin (n₀ + 1), ∀ i, X i m ω = γ m i}
  have huniv : (Set.univ : Set Ω) = ⋃ γ : Fin (n₀ + 1) → Fin K → ℤ, A γ := by
    ext ω; simp only [Set.mem_univ, Set.mem_iUnion, A, Set.mem_ofPred_eq, true_iff]
    exact ⟨multiPrefix X n₀ ω, fun _ _ ↦ by rw [multiPrefix_apply]⟩
  rw [h.measure_eq_tsum_cond_prefix n₀ hE]
  calc ∑' γ, P (A γ) * (P[|A γ]) E
      = ∑' γ, P (A γ) := tsum_congr fun γ ↦ by
        by_cases hpos : 0 < P (A γ) <;> [rw [hcond γ hpos, mul_one];
          rw [nonpos_iff_eq_zero.mp (not_lt.mp hpos), zero_mul]]
    _ = P (⋃ γ, A γ) := (measure_iUnion (prefixEvent_pairwise_disjoint X n₀) fun γ ↦
        (multiHistory X h.measurable_X).le n₀ _ (h.measurableSet_prefixEvent γ)).symm
    _ = 1 := by rw [← huniv, measure_univ]

end IsMultiWalkerERRW

end Papers.arxiv_2311_08796

end
