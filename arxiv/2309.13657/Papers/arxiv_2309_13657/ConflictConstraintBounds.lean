module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "A Probabilistic
   Model for Data Redundancy in the Feature Domain", arXiv:2309.13657 (v1),
   https://arxiv.org/abs/2309.13657. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13657.FeatureRedundancyModel
public import Papers.arxiv_2309_13657.MutuallyGoodSampling

import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Markov Conflict Bound, Conflict Constraint Bridge, and Upper Bound on $q_i$

This module formalizes the conflict-set probability and constraint-fraction bounds from Section 2
(`main.tex`, lines 276–298) of Ghurumuruhan Ganesan, *"A Probabilistic Model for Data Redundancy in
the Feature Domain"* (`arXiv:2309.13657v1`), under standard Lean axioms:

1. **Markov bound for $E_\tau$ (`\label{e_tau}`, equation (2.5))**:
   - `measureReal_eventConflictBounded_ge`: $\mathbb{P}(E_\tau) \ge 1 - m^{-\gamma}$ when
     $\tau = \mathbb{E}[\max_v \#\mathcal{T}(v)] > 0$.
2. **Conflict constraint & bridge to nice feature sets (`\label{g_def_two}`, equation (2.6))**:
   - `constraintViolationSet_conflictConstraint_eq`,
     `isExteriorGoodnessConstraint_conflictConstraint`,
     `isStepExtensibleConstraint_conflictConstraint`,
     `isNiceFeatureSet_of_isMutuallyGood_isConstrainedSet`, and
     `IsBernoulliEdgeFamily.measureReal_compl_offDiag_zero_or_one`.
3. **Upper bound on $q_i$ (`\label{q_def}`, equation (2.7)) and discrepancy witness**:
   - `badFractionAll_conflictConstraint_le`: on $E_\tau$ with $\tau \ge 1$ and $m^\gamma \ge 1$,
     $q_i \le \frac{2 i \tau}{m^{1 - \gamma}}$.
   - `counterexample_raw_conflictConstraint_q_def`: finite witness demonstrating both the
     branch inversion in `(2.6)` and the self-inclusion factor of $2$ in `(2.7)`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Finset SimpleGraph
open scoped ProbabilityTheory NNReal ENNReal

namespace Papers.arxiv_2309_13657

/-! ### Section 1: Markov Inequality Bound for $E_\tau$ (`\label{e_tau}`, equation (2.5)) -/

/-- **Markov inequality bound for $E_\tau$** (`\label{e_tau}`, equation (2.5), `main.tex`,
lines 277–280): if `1 ≤ m`, `M ω = maxConflictCard (T ω)` is integrable with `τ = P[M] > 0`,
then for every `γ : ℝ`, `1 - 1 / (m : ℝ) ^ γ ≤ P.real (eventConflictBounded m T τ γ)`. -/
theorem measureReal_eventConflictBounded_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (T : Ω → Fin m → Finset (Fin m)) {γ : ℝ}
    (hm : 1 ≤ m) (hint : Integrable (fun ω ↦ (maxConflictCard (T ω) : ℝ)) P)
    (hτ : 0 < P[fun ω ↦ (maxConflictCard (T ω) : ℝ)]) :
    1 - 1 / (m : ℝ) ^ γ ≤
      P.real (eventConflictBounded m T P[fun ω ↦ (maxConflictCard (T ω) : ℝ)] γ) := by
  set τ : ℝ := P[fun ω ↦ (maxConflictCard (T ω) : ℝ)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmγ_pos : (0 : ℝ) < (m : ℝ) ^ γ := Real.rpow_pos_of_pos hm_pos γ
  have h_markov :
      (τ * (m : ℝ) ^ γ) *
        P.real {ω | τ * (m : ℝ) ^ γ ≤ (maxConflictCard (T ω) : ℝ)} ≤ τ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ Nat.cast_nonneg _) hint _
  have h_ge_le :
      P.real {ω | τ * (m : ℝ) ^ γ ≤ (maxConflictCard (T ω) : ℝ)} ≤ 1 / (m : ℝ) ^ γ := by
    rw [le_div_iff₀ hmγ_pos]
    calc
      P.real {ω | τ * (m : ℝ) ^ γ ≤ (maxConflictCard (T ω) : ℝ)} * (m : ℝ) ^ γ
        = ((τ * (m : ℝ) ^ γ) *
            P.real {ω | τ * (m : ℝ) ^ γ ≤ (maxConflictCard (T ω) : ℝ)}) / τ := by
            field_simp [hτ.ne']
      _ ≤ τ / τ := by gcongr
      _ = 1 := div_self hτ.ne'
  have hcov : (Set.univ : Set Ω) ⊆
      eventConflictBounded m T τ γ ∪
        {ω | τ * (m : ℝ) ^ γ ≤ (maxConflictCard (T ω) : ℝ)} := fun ω _ ↦ by
    rw [Set.mem_union, mem_eventConflictBounded, Set.mem_ofPred_eq]
    exact le_total _ _
  have huniv : (1 : ℝ) ≤
      P.real (eventConflictBounded m T τ γ) +
        P.real {ω | τ * (m : ℝ) ^ γ ≤ (maxConflictCard (T ω) : ℝ)} := by
    calc
      (1 : ℝ) = P.real Set.univ := by simp
      _ ≤ P.real (eventConflictBounded m T τ γ ∪
            {ω | τ * (m : ℝ) ^ γ ≤ (maxConflictCard (T ω) : ℝ)}) := measureReal_mono hcov
      _ ≤ P.real (eventConflictBounded m T τ γ) +
            P.real {ω | τ * (m : ℝ) ^ γ ≤ (maxConflictCard (T ω) : ℝ)} :=
          measureReal_union_le _ _
  linarith

/-! ### Section 2: Conflict Constraint & Bridge to Nice Feature Sets -/

/-- The violation set `h(J)` of `conflictConstraint T` with target `{1}` equals
`J ∪ J.biUnion T = ⋃ v ∈ J, (T v ∪ {v})`. -/
theorem constraintViolationSet_conflictConstraint_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T : V → Finset V) (J : Finset V) :
    constraintViolationSet (conflictConstraint T) ({1} : Set ℕ) J = J ∪ J.biUnion T := by
  ext x
  simp only [mem_constraintViolationSet, Set.mem_singleton_iff, conflictConstraint_eq_one_iff,
    Finset.mem_union, Finset.mem_biUnion]
  by_cases hx : x ∈ J <;> simp [hx]

/-- Every subset `J` is contained in its violation set under `conflictConstraint T`, so
`IsExteriorGoodnessConstraint` holds for any goodness function `f`. -/
theorem isExteriorGoodnessConstraint_conflictConstraint {V : Type*} [Fintype V] [DecidableEq V]
    (f : Finset V → Finset V) (T : V → Finset V) :
    IsExteriorGoodnessConstraint f (conflictConstraint T) ({1} : Set ℕ) :=
  isExteriorGoodnessConstraint_of_subset_constraintViolationSet f fun J ↦ by
    rw [constraintViolationSet_conflictConstraint_eq]
    exact Finset.subset_union_left

/-- When conflict sets are consistent (`IsConsistentConflict T`), `(conflictConstraint T, {1})`
is step-extensible (`IsStepExtensibleConstraint`). -/
theorem isStepExtensibleConstraint_conflictConstraint {V : Type*} [Fintype V] [DecidableEq V]
    {T : V → Finset V} (hT : IsConsistentConflict T) :
    IsStepExtensibleConstraint (conflictConstraint T) ({1} : Set ℕ) := by
  rw [isStepExtensibleConstraint_def]
  intro J x hJ hx_viol _
  rw [mem_constraintViolationSet, Set.mem_singleton_iff, conflictConstraint_eq_one_iff] at hx_viol
  have hx_viol' := not_not.mp hx_viol
  rw [isConstrainedSet_def] at hJ ⊢
  intro y hy
  rw [Finset.mem_insert] at hy
  rw [Set.mem_singleton_iff, conflictConstraint_eq_one_iff]
  refine ⟨fun h ↦ (Finset.mem_erase.mp h).1 rfl, fun v hv ↦ ?_⟩
  rw [Finset.mem_erase, Finset.mem_insert] at hv
  rcases hy with rfl | hyJ
  · rcases hv.2 with rfl | hvJ
    · exact (hv.1 rfl).elim
    · exact hx_viol'.2 v hvJ
  · rcases hv.2 with rfl | hvJ
    · exact fun hmem ↦ hx_viol'.2 y hyJ ((hT.mem_comm y v).mp hmem)
    · have hy_orig := hJ y hyJ
      rw [Set.mem_singleton_iff, conflictConstraint_eq_one_iff] at hy_orig
      exact hy_orig.2 v (Finset.mem_erase.mpr ⟨hv.1, hvJ⟩)

/-- **Bridge from mutually good constrained sets to nice feature sets**: any subset `D : Finset V`
that is mutually good with respect to `graphGoodness (correlationGraph x)` and `{1}`-constrained
with respect to `conflictConstraint T`, under `{0, 1}`-valued off-diagonal indicators `x`, is a
nice feature set (`IsNiceFeatureSet x T D`). -/
theorem isNiceFeatureSet_of_isMutuallyGood_isConstrainedSet {V : Type*} [Fintype V]
    [DecidableEq V] {x : Sym2 V → ℕ} {T : V → Finset V} {D : Finset V}
    (hx01 : ∀ u v : V, u ≠ v → x s(u, v) = 0 ∨ x s(u, v) = 1)
    (hgood : IsMutuallyGood (graphGoodness (correlationGraph x)) D)
    (hcon : IsConstrainedSet (conflictConstraint T) ({1} : Set ℕ) D) :
    IsNiceFeatureSet x T D := by
  rw [isMutuallyGood_graphGoodness_iff_isIndepSet, SimpleGraph.isIndepSet_iff] at hgood
  rw [isNiceFeatureSet_def]
  refine ⟨fun u hu v hv huv ↦ ?_, fun u hu v hv huv ↦ ?_⟩
  · have hadj := hgood hu hv huv
    dsimp only at hadj
    rw [correlationGraph_adj, not_and] at hadj
    exact (hx01 u v huv).resolve_right (hadj huv)
  · rw [isConstrainedSet_def] at hcon
    have hy := hcon u hu
    simp only [Set.mem_singleton_iff, conflictConstraint_eq_one_iff, Finset.mem_erase, ne_eq,
      not_and] at hy
    exact hy.2 v ⟨huv.symm, hv⟩

/-- For any `IsBernoulliEdgeFamily`, the off-diagonal edge indicators take values in `{0, 1}`
almost surely (their complement has zero probability). -/
theorem IsBernoulliEdgeFamily.measureReal_compl_offDiag_zero_or_one {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {p : unitInterval} {P : Measure Ω} {X : Sym2 (Fin m) → Ω → ℕ}
    (hX : IsBernoulliEdgeFamily m p P X) :
    P.real {ω | ¬ ∀ u v : Fin m, u ≠ v → X s(u, v) ω = 0 ∨ X s(u, v) ω = 1} = 0 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let E := (⊤ : SimpleGraph (Fin m)).edgeFinset
  have hsub : {ω | ¬ ∀ u v : Fin m, u ≠ v → X s(u, v) ω = 0 ∨ X s(u, v) ω = 1} ⊆
      ⋃ e ∈ E, {ω | X e ω ∈ ({0, 1} : Set ℕ)ᶜ} := by
    intro ω hω
    push Not at hω
    rcases hω with ⟨u, v, huv, h0, h1⟩
    refine Set.mem_biUnion (x := s(u, v)) ?_ ?_
    · simp [E, huv]
    · simp [h0, h1]
  have hsingle : ∀ e ∈ E, P.real {ω | X e ω ∈ ({0, 1} : Set ℕ)ᶜ} = 0 := fun e he ↦ by
    have hlaw := hX.hasLaw_offDiag e he
    have hm : MeasurableSet ({0, 1} : Set ℕ)ᶜ :=
      (MeasurableSet.insert (measurableSet_singleton 1) 0).compl
    rw [measureReal_def, show {ω | X e ω ∈ ({0, 1} : Set ℕ)ᶜ} = X e ⁻¹' ({0, 1} : Set ℕ)ᶜ from rfl,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm, hlaw.map_eq,
      bernoulliMeasure_apply_of_notMem_of_notMem p hm (by simp) (by simp)]
    simp
  refine le_antisymm ?_ measureReal_nonneg
  calc
    P.real {ω | ¬ ∀ u v : Fin m, u ≠ v → X s(u, v) ω = 0 ∨ X s(u, v) ω = 1}
      ≤ P.real (⋃ e ∈ E, {ω | X e ω ∈ ({0, 1} : Set ℕ)ᶜ}) :=
          measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ e ∈ E, P.real {ω | X e ω ∈ ({0, 1} : Set ℕ)ᶜ} := measureReal_biUnion_finset_le _ _
    _ = 0 := Finset.sum_eq_zero hsingle

/-! ### Section 3: Upper Bound on $q_i$ (`\label{q_def}`, equation (2.7)) & Discrepancy Witness -/

/-- **Upper bound on $q_i$ (`\label{q_def}`, equation (2.7), `main.tex`, lines 295–298)**:
when `maxConflictCard T ≤ τ * m ^ γ` with `1 ≤ m`, `1 ≤ τ`, and `1 ≤ m ^ γ`, every subset `J` of
cardinality at most `i` has `#h(J) ≤ 2 * i * τ * m ^ γ`, so
`badFractionAll (conflictConstraint T) {1} i ≤ (2 * i * τ) / m ^ (1 - γ)`. -/
theorem badFractionAll_conflictConstraint_le {m : ℕ} {T : Fin m → Finset (Fin m)}
    {τ γ : ℝ} (hm : 1 ≤ m) (hτ : 1 ≤ τ) (hmγ : 1 ≤ (m : ℝ) ^ γ)
    (hmax : (maxConflictCard T : ℝ) ≤ τ * (m : ℝ) ^ γ) (i : ℕ) :
    badFractionAll (conflictConstraint T) ({1} : Set ℕ) i ≤
      (2 * (i : ℝ) * τ) / (m : ℝ) ^ (1 - γ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1γ_pos : (0 : ℝ) < (m : ℝ) ^ (1 - γ) := Real.rpow_pos_of_pos hm_pos (1 - γ)
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [badFractionAll_le_iff, Fintype.card_fin]
  intro J hJ
  have hcard_nat :
      #(constraintViolationSet (conflictConstraint T) ({1} : Set ℕ) J) ≤
        #J + ∑ v ∈ J, #(T v) := by
    rw [constraintViolationSet_conflictConstraint_eq]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hbound :
      (#(constraintViolationSet (conflictConstraint T) ({1} : Set ℕ) J) : ℝ) ≤
        2 * (i : ℝ) * τ * (m : ℝ) ^ γ := by
    calc
      (#(constraintViolationSet (conflictConstraint T) ({1} : Set ℕ) J) : ℝ)
        ≤ (#J : ℝ) + ∑ v ∈ J, (#(T v) : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (#J : ℝ) + ∑ _v ∈ J, τ * (m : ℝ) ^ γ := by
          gcongr with v _
          exact (Nat.cast_le.mpr (card_le_maxConflictCard T v)).trans hmax
      _ = (#J : ℝ) * (1 + τ * (m : ℝ) ^ γ) := by simp; ring
      _ ≤ (i : ℝ) * (2 * τ * (m : ℝ) ^ γ) := by
          have h1 : 1 ≤ τ * (m : ℝ) ^ γ := by nlinarith
          have hi' : (#J : ℝ) ≤ (i : ℝ) := by exact_mod_cast hJ
          nlinarith
      _ = 2 * (i : ℝ) * τ * (m : ℝ) ^ γ := by ring
  calc
    (#(constraintViolationSet (conflictConstraint T) ({1} : Set ℕ) J) : ℝ)
      ≤ 2 * (i : ℝ) * τ * (m : ℝ) ^ γ := hbound
    _ = ((2 * (i : ℝ) * τ) / (m : ℝ) ^ (1 - γ)) * ((m : ℝ) ^ (1 - γ) * (m : ℝ) ^ γ) := by
        field_simp
    _ = ((2 * (i : ℝ) * τ) / (m : ℝ) ^ (1 - γ)) * (m : ℝ) := by
        rw [← Real.rpow_add hm_pos, sub_add_cancel, Real.rpow_one]

/-- **Counterexample to the literal `(2.6)` branch assignment and unshifted `(2.7)` bound**:
on `Fin 4` with consistent, loop-free conflict sets `T v = {v + 2}`
(`maxConflictCard T = 1 ≤ 4 ^ (1 / 4)`):
1. The raw `(2.6)` constraint `g_raw x J = if x ∈ J ∨ ∃ v ∈ J, x ∈ T v then 1 else 0` with
   target `{1}` accepts `{0, 2}` as `{1}`-constrained even though `2 ∈ T 0` (violating
   conflict-freedom).
2. Under the corrected `conflictConstraint T`, `q_1` exceeds the literal unshifted `(2.7)` RHS
   `1 * τ / m ^ (1 - γ) = 4 ^ (1 / 4) / 4`: in fact
   `(1 : ℝ) * 1 / (4 : ℝ) ^ (1 - 1 / 4 : ℝ) < badFractionConstrained (conflictConstraint T) {1} 1`
   and `< badFractionAll (conflictConstraint T) {1} 1`. -/
theorem counterexample_raw_conflictConstraint_q_def :
    let T : Fin 4 → Finset (Fin 4) := fun v ↦ {v + 2}
    let g_raw : Fin 4 → Finset (Fin 4) → ℕ :=
      fun x J ↦ if x ∈ J ∨ ∃ v ∈ J, x ∈ T v then 1 else 0
    IsConsistentConflict T ∧
      IsLoopFreeConflict T ∧
      maxConflictCard T = 1 ∧
      (maxConflictCard T : ℝ) ≤ (1 : ℝ) * (4 : ℝ) ^ (1 / 4 : ℝ) ∧
      IsConstrainedSet g_raw ({1} : Set ℕ) ({0, 2} : Finset (Fin 4)) ∧
      ((2 : Fin 4) ∈ T 0) ∧
      (1 : ℝ) * 1 / (4 : ℝ) ^ (1 - 1 / 4 : ℝ) <
        badFractionConstrained (conflictConstraint T) ({1} : Set ℕ) 1 ∧
      (1 : ℝ) * 1 / (4 : ℝ) ^ (1 - 1 / 4 : ℝ) <
        badFractionAll (conflictConstraint T) ({1} : Set ℕ) 1 := by
  intro T g_raw
  have hT_cons : IsConsistentConflict T := by
    rw [isConsistentConflict_def]
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  have hT_loop : IsLoopFreeConflict T := by
    rw [isLoopFreeConflict_def]
    intro v
    fin_cases v <;> decide
  have hmax : maxConflictCard T = 1 := by
    rw [maxConflictCard_def]
    decide
  have hmax_le : (maxConflictCard T : ℝ) ≤ (1 : ℝ) * (4 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hmax, Nat.cast_one, one_mul]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  have hcon_raw : IsConstrainedSet g_raw ({1} : Set ℕ) ({0, 2} : Finset (Fin 4)) := by
    rw [isConstrainedSet_def]
    intro y hy
    fin_cases y <;> simp [g_raw, T] at hy ⊢
  have hviol_card :
      #(constraintViolationSet (conflictConstraint T) ({1} : Set ℕ) ({0} : Finset (Fin 4))) =
        2 := by
    rw [constraintViolationSet_conflictConstraint_eq]
    decide
  have h0_con :
      IsConstrainedSet (conflictConstraint T) ({1} : Set ℕ) ({0} : Finset (Fin 4)) := by
    rw [isConstrainedSet_def]
    intro y hy
    rcases Finset.mem_singleton.mp hy with rfl
    simp
  have hq_ge : (2 : ℝ) / 4 ≤ badFractionConstrained (conflictConstraint T) ({1} : Set ℕ) 1 := by
    have h := le_badFractionConstrained_mul_card (U := Fin 4) (g := conflictConstraint T)
      (B := ({1} : Set ℕ)) (i := 1) (I := ({0} : Finset (Fin 4))) (by simp) h0_con
    rw [Fintype.card_fin, hviol_card] at h
    push_cast at h
    linarith
  have h4_lt : (4 : ℝ) ^ (1 / 4 : ℝ) < 2 := by
    have hpow : ((4 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) < (2 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow
  have h_gap : (1 : ℝ) * 1 / (4 : ℝ) ^ (1 - 1 / 4 : ℝ) < 2 / 4 := by
    have h4_eq : (4 : ℝ) = (4 : ℝ) ^ (1 / 4 : ℝ) * (4 : ℝ) ^ (1 - 1 / 4 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    have hpos : (0 : ℝ) < (4 : ℝ) ^ (1 - 1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have hq_con_lt :
      (1 : ℝ) * 1 / (4 : ℝ) ^ (1 - 1 / 4 : ℝ) <
        badFractionConstrained (conflictConstraint T) ({1} : Set ℕ) 1 :=
    h_gap.trans_le hq_ge
  exact ⟨hT_cons, hT_loop, hmax, hmax_le, hcon_raw, by decide, hq_con_lt,
    hq_con_lt.trans_le (badFractionConstrained_le_badFractionAll _ _ _)⟩

end Papers.arxiv_2309_13657
