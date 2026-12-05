module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "On the exact survival
   probability by setting discrete random variables in E. Sparre Andersen's model",
   arXiv:2306.16897, https://arxiv.org/abs/2306.16897, DOI:
   https://doi.org/10.3934/puqr.2023020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16897.Model

import Papers.arxiv_2306_16897.LawInvariance

/-!
# Infinite-Support and Bounded-Step Survival Recurrences

Infinite-support and finite-support survival recurrences for the integer-valued discrete-time
renewal risk model.

## Main declarations

- `summable_intSurvProb_mul_stepPmf`, `intSurvProb_eq_tsum_stepPmf`, `intSurvProb_zero_eq_tsum`,
  `intSurvProb_eq_sum_stepPmf`, `intSurvProb_recurrence_eq`: infinite-support and bounded-step
  survival recurrences.

## Source correspondence

All references are to `sn-article.tex`:
- Lemma `\ref{lem:reccurence}`, `\eqref{eq:main_rec}`, `\eqref{eq:ult_rec}`,
  `\eqref{eq:reccurence}` (lines 188–209, 401–403, 416–429): `summable_intSurvProb_mul_stepPmf`,
  `intSurvProb_eq_tsum_stepPmf`, `intSurvProb_zero_eq_tsum`, `intSurvProb_eq_sum_stepPmf`,
  `intSurvProb_recurrence_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16897

open Filter MeasureTheory Topology ProbabilityTheory
open scoped ENNReal MeasureTheory


section SurvivalRecurrence

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma intSurvProb_tsum_aux (P : Measure Ω) {X Y : ℕ → Ω → ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (u : ℕ) :
    Summable (fun r : ℕ ↦
        intSurvProb P X Y (r + 1) * stepPmf P (X 0) (Y 0) ((u : ℤ) - (r + 1 : ℕ))) ∧
      intSurvProb P X Y u = ∑' r : ℕ,
        intSurvProb P X Y (r + 1) * stepPmf P (X 0) (Y 0) ((u : ℤ) - (r + 1 : ℕ)) := by
  have := hX.isProbabilityMeasure
  obtain ⟨hZ, hidZ⟩ := stepZ_iid hX hY hXY hidX hidY
  let Z : ℕ → Ω → ℤ := fun n ω ↦ (X n ω : ℤ) - (Y n ω : ℤ)
  have hmZ : ∀ n, AEMeasurable (Z n) P := fun n ↦ (hidZ n).aemeasurable_fst
  let W : Ω → ℕ → ℤ := fun ω n ↦ Z (n + 1) ω
  have hmW : AEMeasurable W P := aemeasurable_pi_iff.2 fun n ↦ hmZ (n + 1)
  have hind : IndepFun (Z 0) W P := indepFun_head_tail_of_iIndepFun hZ hmZ
  have hshift : P.map W = P.map (fun ω n ↦ Z n ω) := map_tail_eq_of_iid hZ hidZ
  let A : Set Ω := {ω | ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), Z i ω < (u : ℤ)}
  let E : ℕ → Set Ω := fun r ↦
    {ω | Z 0 ω = (u : ℤ) - ((r + 1 : ℕ) : ℤ) ∧
      ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), W ω j < ((r + 1 : ℕ) : ℤ)}
  have hU : A = ⋃ r : ℕ, E r := by
    ext ω; simp only [A, E, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun ⟨r, h0, hm⟩ n ↦ ?_⟩
    · have h0 : Z 0 ω < (u : ℤ) := by simpa using h 0
      refine ⟨((u : ℤ) - Z 0 ω - 1).toNat, by omega, fun m ↦ ?_⟩
      have hm := h (m + 1)
      rw [Finset.sum_range_succ'] at hm
      dsimp [W]; omega
    · cases n with
      | zero => simp [h0]
      | succ m =>
        rw [Finset.sum_range_succ']
        have hm' := hm m
        dsimp [W] at hm'; omega
  have hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (E r₁) (E r₂) := fun r₁ r₂ hne ↦
    Set.disjoint_left.2 fun _ h1 h2 ↦ by
      simp only [E, Set.mem_ofPred_eq] at h1 h2
      exact hne (by omega)
  let S : ℕ → Set (ℕ → ℤ) := fun r ↦
    {w | ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), w j < ((r + 1 : ℕ) : ℤ)}
  have hS (r : ℕ) : MeasurableSet (S r) := by
    have heq : S r = ⋂ m : ℕ, {w : ℕ → ℤ | ∑ j ∈ Finset.range (m + 1), w j < ((r + 1 : ℕ) : ℤ)} :=
      by ext; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun m ↦
      measurableSet_lt (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j) measurable_const
  have hE_eq (r : ℕ) :
      E r = (fun ω ↦ (Z 0 ω, W ω)) ⁻¹' (({(u : ℤ) - ((r + 1 : ℕ) : ℤ)} : Set ℤ) ×ˢ S r) := by
    ext ω; simp [E, S]
  have hmE (r : ℕ) : NullMeasurableSet (E r) P := by
    rw [hE_eq r]
    exact ((hmZ 0).prodMk hmW).nullMeasurable ((measurableSet_singleton _).prod (hS r))
  have hP_E (r : ℕ) : (P (E r)).toReal =
      intSurvProb P X Y (r + 1) * stepPmf P (X 0) (Y 0) ((u : ℤ) - (r + 1 : ℕ)) := by
    rw [hE_eq r, ← Measure.map_apply_of_aemeasurable ((hmZ 0).prodMk hmW)
        ((measurableSet_singleton _).prod (hS r)),
      hind.map_prod_eq_prod_map_map (hmZ 0) hmW, Measure.prod_prod, ENNReal.toReal_mul, mul_comm]
    congr 1
    · rw [hshift, Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.2 hmZ) (hS r),
        intSurvProb_def, measureReal_def]; rfl
    · rw [Measure.map_apply_of_aemeasurable (hmZ 0) (measurableSet_singleton _),
        stepPmf_def, measureReal_def]; rfl
  have hP_U : P A = ∑' r : ℕ, P (E r) := by
    rw [hU]; exact measure_iUnion₀ hdisj.aedisjoint hmE
  have hsum_ne : (∑' r : ℕ, P (E r)) ≠ ⊤ := by
    rw [← hP_U]; exact measure_ne_top P A
  refine ⟨(ENNReal.summable_toReal hsum_ne).congr fun r ↦ hP_E r, ?_⟩
  rw [intSurvProb_def, measureReal_def]
  change (P A).toReal = _
  rw [hP_U, ENNReal.tsum_toReal_eq (fun r ↦ measure_ne_top P (E r))]
  exact tsum_congr hP_E

/-- Summability of the infinite-support survival recurrence series for mutually independent i.i.d.
claims `X` and integer premium steps `Y`. -/
theorem summable_intSurvProb_mul_stepPmf (P : Measure Ω) {X Y : ℕ → Ω → ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (u : ℕ) :
    Summable fun r : ℕ ↦
      intSurvProb P X Y (r + 1) * stepPmf P (X 0) (Y 0) ((u : ℤ) - (r + 1 : ℕ)) :=
  (intSurvProb_tsum_aux P hX hY hXY hidX hidY u).1

/-- Infinite-support survival recurrence:
`intSurvProb P X Y u = ∑' r : ℕ, intSurvProb P X Y (r + 1) * stepPmf P (X 0) (Y 0) (u - (r + 1))`.
-/
theorem intSurvProb_eq_tsum_stepPmf (P : Measure Ω) {X Y : ℕ → Ω → ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (u : ℕ) :
    intSurvProb P X Y u =
      ∑' r : ℕ, intSurvProb P X Y (r + 1) * stepPmf P (X 0) (Y 0) ((u : ℤ) - (r + 1 : ℕ)) :=
  (intSurvProb_tsum_aux P hX hY hXY hidX hidY u).2

/-- Infinite-support survival recurrence at initial surplus `u = 0`:
`intSurvProb P X Y 0 = ∑' r : ℕ, intSurvProb P X Y (r + 1) * stepPmf P (X 0) (Y 0) (-(r + 1))`. -/
theorem intSurvProb_zero_eq_tsum (P : Measure Ω) {X Y : ℕ → Ω → ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P) :
    intSurvProb P X Y 0 =
      ∑' r : ℕ, intSurvProb P X Y (r + 1) * stepPmf P (X 0) (Y 0) (-(r + 1 : ℤ)) := by
  simpa [neg_add] using intSurvProb_eq_tsum_stepPmf P hX hY hXY hidX hidY 0

/-- Bounded-step survival recurrence: when `Y 0 ≤ m` almost surely, `intSurvProb P X Y u`
equals the finite sum over `i ∈ [1, u + m]`. -/
theorem intSurvProb_eq_sum_stepPmf (P : Measure Ω) {X Y : ℕ → Ω → ℕ} {m : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ m) (u : ℕ) :
    intSurvProb P X Y u =
      ∑ i ∈ Finset.Icc 1 (u + m),
        intSurvProb P X Y i * stepPmf P (X 0) (Y 0) ((u : ℤ) - (i : ℤ)) := by
  rw [intSurvProb_eq_tsum_stepPmf P hX hY hXY hidX hidY u, tsum_eq_sum (s := Finset.range (u + m))]
  · refine Finset.sum_bij (fun r _ ↦ r + 1)
      (fun r hr ↦ Finset.mem_Icc.2 ⟨Nat.le_add_left 1 r, by rw [Finset.mem_range] at hr; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i - 1, Finset.mem_range.2 (by rw [Finset.mem_Icc] at hi; omega),
        by rw [Finset.mem_Icc] at hi; omega⟩)
      (fun r _ ↦ by simp)
  · intro r hr
    rw [Finset.mem_range, not_lt] at hr
    rw [stepPmf_eq_zero_of_lt hm (by omega), mul_zero]

/-- Rearranged bounded-step survival recurrence for `m ≤ u`, `1 ≤ u`, and
`stepPmf P (X 0) (Y 0) (-m) ≠ 0`. -/
theorem intSurvProb_recurrence_eq (P : Measure Ω) {X Y : ℕ → Ω → ℕ} {m : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ m) {u : ℕ} (hm_le : m ≤ u) (hu : 1 ≤ u)
    (hf : stepPmf P (X 0) (Y 0) (-(m : ℤ)) ≠ 0) :
    intSurvProb P X Y u =
      (1 / stepPmf P (X 0) (Y 0) (-(m : ℤ))) *
        (intSurvProb P X Y (u - m) -
          ∑ i ∈ Finset.Icc 1 (u - 1),
            intSurvProb P X Y i * stepPmf P (X 0) (Y 0) ((u : ℤ) - (m : ℤ) - (i : ℤ))) := by
  have hrec := intSurvProb_eq_sum_stepPmf P hX hY hXY hidX hidY hm (u - m)
  rw [Nat.sub_add_cancel hm_le] at hrec
  have hsplit : Finset.Icc 1 u = insert u (Finset.Icc 1 (u - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega)] at hrec
  have heq_sub : ((u - m : ℕ) : ℤ) - (u : ℤ) = -(m : ℤ) := by omega
  have hsum_eq : ∑ i ∈ Finset.Icc 1 (u - 1),
      intSurvProb P X Y i * stepPmf P (X 0) (Y 0) (((u - m : ℕ) : ℤ) - (i : ℤ)) =
      ∑ i ∈ Finset.Icc 1 (u - 1),
        intSurvProb P X Y i * stepPmf P (X 0) (Y 0) ((u : ℤ) - (m : ℤ) - (i : ℤ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show ((u - m : ℕ) : ℤ) - (i : ℤ) = (u : ℤ) - (m : ℤ) - (i : ℤ) by omega]
  rw [heq_sub, hsum_eq] at hrec
  have hsub : intSurvProb P X Y (u - m) -
      ∑ i ∈ Finset.Icc 1 (u - 1),
        intSurvProb P X Y i * stepPmf P (X 0) (Y 0) ((u : ℤ) - (m : ℤ) - (i : ℤ)) =
      intSurvProb P X Y u * stepPmf P (X 0) (Y 0) (-(m : ℤ)) := by linarith
  rw [hsub, one_div, mul_comm (intSurvProb P X Y u), ← mul_assoc, inv_mul_cancel₀ hf, one_mul]

end SurvivalRecurrence

end Papers.arxiv_2306_16897
