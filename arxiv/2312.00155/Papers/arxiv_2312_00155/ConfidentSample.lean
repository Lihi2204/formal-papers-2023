module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjing Chen, Shuo Xing, Victoria G.
   Crawford, "A Threshold Greedy Algorithm for Noisy Submodular Maximization", arXiv:2312.00155,
   https://arxiv.org/abs/2312.00155. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00155.Concentration
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith

/-!
# Confident Sample (`CS`) Adaptive Stopping Subroutine

Formalization of the `Confident Sample` (`CS`) subroutine from *A Threshold Greedy Algorithm for
Noisy Submodular Maximization* (`arXiv:2312.00155`, `main.tex`,
lines 101–102, 145, 320–323, 348).

## Main definitions

* `Papers.arxiv_2312_00155.csEarlyStop`: prefix early-stopping scan across sample counts
  `1, …, k`.
* `Papers.arxiv_2312_00155.confidentSample`: the `Confident Sample` (`CS`) subroutine returning
  `(decision, samplesUsed)`.

## Main results

* `Papers.arxiv_2312_00155.confidentSample_samples_le`: `CS` never takes more than `N₂` samples.
* `Papers.arxiv_2312_00155.confidentSample_sound_true`, `confidentSample_sound_false`: on the
  combined anytime + fixed-size clean event, `true ⇒ w - ε ≤ m` and `false ⇒ m ≤ w + ε`.
* `Papers.arxiv_2312_00155.confidentSample_samples_le_instBound`: on the anytime clean event,
  whenever `m ≠ w`, `CS` uses at most `min (instSampleBound R δ M (|m - w| / 2)) N₂` samples
  (`main.tex:322`).
* `Papers.arxiv_2312_00155.measurableSet_confidentSample_true`: measurability of the `CS`
  decision event in the sample stream and threshold.
-/

public section

namespace Papers.arxiv_2312_00155

/-! ## `Confident Sample` (`CS`) adaptive stopping subroutine -/

/-- Early-stopping scan of `Confident Sample` (`CS`) across prefix sample sizes `1, …, k`:
stops at the smallest `t ≤ k` where either `w ≤ μ̂_t - C_t` (returning `some (true, t)`) or
`μ̂_t + C_t ≤ w` (returning `some (false, t)`), and returns `none` if undecided through `k`. -/
noncomputable def csEarlyStop {N₂ : ℕ} (stream : Fin N₂ → ℝ) (w : ℝ) (C : ℕ → ℝ) :
    (k : ℕ) → k ≤ N₂ → Option (Bool × ℕ)
  | 0, _ => none
  | k + 1, hk =>
    match csEarlyStop stream w C k (Nat.le_of_succ_le hk) with
    | some res => some res
    | none =>
      let μhat := streamPrefixMean stream (k + 1) hk
      if w ≤ μhat - C (k + 1) then some (true, k + 1)
      else if μhat + C (k + 1) ≤ w then some (false, k + 1)
      else none

/-- **`Confident Sample` (`CS`, `main.tex:101, 145, 320–323, 348`)**:
Runs adaptive early-stopping up to `N₂` samples; if no early stop fires by `t = N₂`, decides
`w ≤ μ̂_{N₂}` and reports `N₂` samples used. -/
noncomputable def confidentSample {N₂ : ℕ} (stream : Fin N₂ → ℝ) (w : ℝ) (C : ℕ → ℝ) :
    Bool × ℕ :=
  match csEarlyStop stream w C N₂ le_rfl with
  | some res => res
  | none =>
    (decide (w ≤ streamPrefixMean stream N₂ le_rfl), N₂)

private lemma csEarlyStop_samples_bound {N₂ : ℕ} (stream : Fin N₂ → ℝ) (w : ℝ) (C : ℕ → ℝ)
    (k : ℕ) (hk : k ≤ N₂) {b : Bool} {t : ℕ}
    (h : csEarlyStop stream w C k hk = some (b, t)) :
    0 < t ∧ t ≤ k := by
  induction k with
  | zero =>
    simp [csEarlyStop] at h
  | succ k ih =>
    simp only [csEarlyStop] at h
    cases hprev : csEarlyStop stream w C k (Nat.le_of_succ_le hk) with
    | some res =>
      rw [hprev] at h
      have hEq : res = (b, t) := Option.some.inj h
      subst hEq
      obtain ⟨ht0, htk⟩ := ih (Nat.le_of_succ_le hk) hprev
      exact ⟨ht0, Nat.le_succ_of_le htk⟩
    | none =>
      rw [hprev] at h
      dsimp only at h
      split_ifs at h with h1 h2
      · have hEq : (true, k + 1) = (b, t) := Option.some.inj h
        have ht : t = k + 1 := (Prod.mk.inj hEq).2.symm
        omega
      · have hEq : (false, k + 1) = (b, t) := Option.some.inj h
        have ht : t = k + 1 := (Prod.mk.inj hEq).2.symm
        omega

/-- `confidentSample` never takes more than `N₂` samples. -/
theorem confidentSample_samples_le {N₂ : ℕ} (stream : Fin N₂ → ℝ) (w : ℝ) (C : ℕ → ℝ) :
    (confidentSample stream w C).2 ≤ N₂ := by
  simp only [confidentSample]
  cases h : csEarlyStop stream w C N₂ le_rfl with
  | none => exact le_rfl
  | some res =>
    rcases res with ⟨b, t⟩
    exact (csEarlyStop_samples_bound stream w C N₂ le_rfl h).2

private lemma csEarlyStop_mono_some {N₂ : ℕ} (stream : Fin N₂ → ℝ) (w : ℝ) (C : ℕ → ℝ)
    {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ N₂) {res : Bool × ℕ}
    (h : csEarlyStop stream w C k (hkm.trans hm) = some res) :
    csEarlyStop stream w C m hm = some res := by
  induction hkm with
  | refl => exact h
  | step _ ih =>
    simp only [csEarlyStop, ih (Nat.le_of_succ_le hm) h]

private lemma csEarlyStop_sound {N₂ : ℕ} (stream : Fin N₂ → ℝ) (w : ℝ) (C : ℕ → ℝ)
    (k : ℕ) (hk : k ≤ N₂) {b : Bool} {t : ℕ}
    (h : csEarlyStop stream w C k hk = some (b, t)) :
    ∃ (_ : 0 < t) (htk : t ≤ k),
      (b = true → w ≤ streamPrefixMean stream t (htk.trans hk) - C t) ∧
      (b = false → streamPrefixMean stream t (htk.trans hk) + C t ≤ w) := by
  induction k with
  | zero => simp [csEarlyStop] at h
  | succ k ih =>
    simp only [csEarlyStop] at h
    cases hprev : csEarlyStop stream w C k (Nat.le_of_succ_le hk) with
    | some res =>
      rw [hprev] at h
      have hEq : res = (b, t) := Option.some.inj h
      subst hEq
      obtain ⟨ht0, htk, ht, hf⟩ := ih (Nat.le_of_succ_le hk) hprev
      exact ⟨ht0, Nat.le_succ_of_le htk, ht, hf⟩
    | none =>
      rw [hprev] at h
      dsimp only at h
      split_ifs at h with h1 h2
      · have hEq : (true, k + 1) = (b, t) := Option.some.inj h
        rcases Prod.mk.inj hEq with ⟨hb, ht⟩
        subst hb; subst ht
        exact ⟨Nat.succ_pos k, le_rfl, fun _ ↦ h1, fun hf ↦ by cases hf⟩
      · have hEq : (false, k + 1) = (b, t) := Option.some.inj h
        rcases Prod.mk.inj hEq with ⟨hb, ht⟩
        subst hb; subst ht
        exact ⟨Nat.succ_pos k, le_rfl, (fun ht' ↦ Bool.noConfusion ht'), (fun _ ↦ h2)⟩

/-- On the combined anytime + fixed-size clean event, returning `true` from `confidentSample`
certifies `w - ε ≤ m`. -/
theorem confidentSample_sound_true {N₂ : ℕ} {stream : Fin N₂ → ℝ} {w m ε : ℝ} {C : ℕ → ℝ}
    (hε : 0 ≤ ε)
    (hany : ∀ (t : ℕ) (_ : 0 < t) (htN : t ≤ N₂), |streamPrefixMean stream t htN - m| ≤ C t)
    (hfix : |streamPrefixMean stream N₂ le_rfl - m| ≤ ε)
    (htrue : (confidentSample stream w C).1 = true) :
    w - ε ≤ m := by
  simp only [confidentSample] at htrue
  cases h : csEarlyStop stream w C N₂ le_rfl with
  | some res =>
    rcases res with ⟨b, t⟩
    rw [h] at htrue
    dsimp only at htrue
    subst htrue
    obtain ⟨ht0, htN, hge, _⟩ := csEarlyStop_sound stream w C N₂ le_rfl h
    have habs := (abs_le.mp (hany t ht0 htN)).2
    have hge' := hge rfl
    linarith
  | none =>
    rw [h] at htrue
    dsimp only at htrue
    have hw : w ≤ streamPrefixMean stream N₂ le_rfl := of_decide_eq_true htrue
    have habs := (abs_le.mp hfix).2
    linarith

/-- On the combined anytime + fixed-size clean event, returning `false` from `confidentSample`
certifies `m ≤ w + ε`. -/
theorem confidentSample_sound_false {N₂ : ℕ} {stream : Fin N₂ → ℝ} {w m ε : ℝ} {C : ℕ → ℝ}
    (hε : 0 ≤ ε)
    (hany : ∀ (t : ℕ) (_ : 0 < t) (htN : t ≤ N₂), |streamPrefixMean stream t htN - m| ≤ C t)
    (hfix : |streamPrefixMean stream N₂ le_rfl - m| ≤ ε)
    (hfalse : (confidentSample stream w C).1 = false) :
    m ≤ w + ε := by
  simp only [confidentSample] at hfalse
  cases h : csEarlyStop stream w C N₂ le_rfl with
  | some res =>
    rcases res with ⟨b, t⟩
    rw [h] at hfalse
    dsimp only at hfalse
    subst hfalse
    obtain ⟨ht0, htN, _, hle⟩ := csEarlyStop_sound stream w C N₂ le_rfl h
    have habs := (abs_le.mp (hany t ht0 htN)).1
    have hle' := hle rfl
    linarith
  | none =>
    rw [h] at hfalse
    dsimp only at hfalse
    have hw : ¬ (w ≤ streamPrefixMean stream N₂ le_rfl) := of_decide_eq_false hfalse
    have habs := (abs_le.mp hfix).1
    linarith

/-- If at sample size `1 ≤ t ≤ N₂` the anytime error bound holds and `C t ≤ |m - w| / 2`, then
`confidentSample` stops at or before `t` samples. -/
theorem confidentSample_samples_le_of_radius_le {N₂ t : ℕ} {stream : Fin N₂ → ℝ} {w m : ℝ}
    {C : ℕ → ℝ} (ht0 : 0 < t) (htN : t ≤ N₂)
    (hclean : |streamPrefixMean stream t htN - m| ≤ C t)
    (hrad : C t ≤ |m - w| / 2) :
    (confidentSample stream w C).2 ≤ t := by
  have hstop : ∃ res, csEarlyStop stream w C t htN = some res := by
    cases t with
    | zero => omega
    | succ k =>
      simp only [csEarlyStop]
      cases hprev : csEarlyStop stream w C k (Nat.le_of_succ_le htN) with
      | some res => exact ⟨res, rfl⟩
      | none =>
        have hlo := (abs_le.mp hclean).1
        have hhi := (abs_le.mp hclean).2
        rcases le_or_gt w m with hwm | hmw
        · have habs : |m - w| = m - w := abs_of_nonneg (sub_nonneg.mpr hwm)
          have hcond : w ≤ streamPrefixMean stream (k + 1) htN - C (k + 1) := by linarith
          exact ⟨(true, k + 1), by simp only [hcond, ↓reduceIte]⟩
        · have habs : |m - w| = w - m := by
            rw [abs_of_neg (sub_neg.mpr hmw)]; ring
          by_cases hcond1 : w ≤ streamPrefixMean stream (k + 1) htN - C (k + 1)
          · exact ⟨(true, k + 1), by simp only [hcond1, ↓reduceIte]⟩
          · have hcond2 : streamPrefixMean stream (k + 1) htN + C (k + 1) ≤ w := by linarith
            exact ⟨(false, k + 1), by simp only [hcond1, hcond2, ↓reduceIte]⟩
  obtain ⟨⟨b, s⟩, hs⟩ := hstop
  have hfull := csEarlyStop_mono_some stream w C htN le_rfl hs
  have hs_le : s ≤ t := (csEarlyStop_samples_bound stream w C t htN hs).2
  simp only [confidentSample, hfull]
  exact hs_le

/-- **Instance-dependent per-call sample complexity of `Confident Sample` (`main.tex:322`)**:
On the anytime clean event, whenever `m ≠ w` (so `φ = |m - w| / 2 > 0`), `confidentSample` uses
at most `min (instSampleBound R δ M (|m - w| / 2)) N₂` samples. -/
theorem confidentSample_samples_le_instBound {N₂ M : ℕ} {stream : Fin N₂ → ℝ} {R δ w m : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 0 < M) (hne : m ≠ w)
    (hany : ∀ (t : ℕ) (_ : 0 < t) (htN : t ≤ N₂),
      |streamPrefixMean stream t htN - m| ≤ anytimeConfidenceRadius R δ M t) :
    (confidentSample stream w (anytimeConfidenceRadius R δ M)).2 ≤
      min (instSampleBound R δ M (|m - w| / 2)) N₂ := by
  refine le_min ?_ (confidentSample_samples_le stream w _)
  set t₀ := instSampleBound R δ M (|m - w| / 2)
  by_cases htN : t₀ ≤ N₂
  · have hφ : 0 < |m - w| / 2 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) two_pos
    have ht0 : 0 < t₀ := one_le_instSampleBound R δ M _
    have hrad : anytimeConfidenceRadius R δ M t₀ ≤ |m - w| / 2 :=
      anytimeConfidenceRadius_le_of_ge hR hδ hδ1 hM hφ le_rfl
    exact confidentSample_samples_le_of_radius_le ht0 htN (hany t₀ ht0 htN) hrad
  · exact (confidentSample_samples_le stream w _).trans (le_of_not_ge htN)

/-! ## Measurability of `confidentSample` decisions -/

private lemma measurableSet_csEarlyStop {H : Type*} [MeasurableSpace H] {N₂ : ℕ}
    {streamFn : H → Fin N₂ → ℝ} (hstream : ∀ i : Fin N₂, Measurable (fun h ↦ streamFn h i))
    {wFn : H → ℝ} (hw : Measurable wFn) (C : ℕ → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ N₂),
      (∀ b t, MeasurableSet {h | csEarlyStop (streamFn h) (wFn h) C k hk = some (b, t)}) ∧
      MeasurableSet {h | csEarlyStop (streamFn h) (wFn h) C k hk = none} := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun b t ↦ ?_, ?_⟩
    · simp only [csEarlyStop, reduceCtorEq]
      exact MeasurableSet.empty
    · simp only [csEarlyStop]
      exact MeasurableSet.univ
  | succ k ih =>
    intro hk
    obtain ⟨ih_some, ih_none⟩ := ih (Nat.le_of_succ_le hk)
    have hμ : Measurable (fun h ↦ streamPrefixMean (streamFn h) (k + 1) hk) :=
      measurable_streamPrefixMean hstream (k + 1) hk
    have hA : MeasurableSet {h | wFn h ≤ streamPrefixMean (streamFn h) (k + 1) hk - C (k + 1)} :=
      measurableSet_le hw (hμ.sub measurable_const)
    have hB : MeasurableSet {h | streamPrefixMean (streamFn h) (k + 1) hk + C (k + 1) ≤ wFn h} :=
      measurableSet_le (hμ.add measurable_const) hw
    constructor
    · intro b t
      have hEq :
          {h | csEarlyStop (streamFn h) (wFn h) C (k + 1) hk = some (b, t)} =
            {h | csEarlyStop (streamFn h) (wFn h) C k (Nat.le_of_succ_le hk) = some (b, t)} ∪
            ({h | csEarlyStop (streamFn h) (wFn h) C k (Nat.le_of_succ_le hk) = none} ∩
              (if b = true ∧ t = k + 1 then
                {h | wFn h ≤ streamPrefixMean (streamFn h) (k + 1) hk - C (k + 1)}
              else if b = false ∧ t = k + 1 then
                {h | ¬ (wFn h ≤ streamPrefixMean (streamFn h) (k + 1) hk - C (k + 1))} ∩
                {h | streamPrefixMean (streamFn h) (k + 1) hk + C (k + 1) ≤ wFn h}
              else ∅)) := by
        ext h
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, csEarlyStop]
        cases hprev : csEarlyStop (streamFn h) (wFn h) C k (Nat.le_of_succ_le hk) with
        | some res =>
          simp only [reduceCtorEq, false_and, or_false]
        | none =>
          simp only [reduceCtorEq, false_or, true_and]
          by_cases h1 : wFn h ≤ streamPrefixMean (streamFn h) (k + 1) hk - C (k + 1)
          · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
            cases b <;> by_cases ht : t = k + 1 <;> simp [ht, h1, eq_comm]
          · by_cases h2 : streamPrefixMean (streamFn h) (k + 1) hk + C (k + 1) ≤ wFn h
            · simp only [h1, h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
              cases b <;> by_cases ht : t = k + 1 <;> simp [ht, h1, h2, eq_comm, lt_of_not_ge h1]
            · simp only [h1, h2, ↓reduceIte, reduceCtorEq]
              cases b <;> by_cases ht : t = k + 1 <;> simp [ht, h1, h2]
      rw [hEq]
      refine (ih_some b t).union (ih_none.inter ?_)
      split_ifs
      · exact hA
      · exact hA.compl.inter hB
      · exact MeasurableSet.empty
    · have hEq :
          {h | csEarlyStop (streamFn h) (wFn h) C (k + 1) hk = none} =
            {h | csEarlyStop (streamFn h) (wFn h) C k (Nat.le_of_succ_le hk) = none} ∩
            {h | ¬ (wFn h ≤ streamPrefixMean (streamFn h) (k + 1) hk - C (k + 1))} ∩
            {h | ¬ (streamPrefixMean (streamFn h) (k + 1) hk + C (k + 1) ≤ wFn h)} := by
        ext h
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, csEarlyStop]
        cases hprev : csEarlyStop (streamFn h) (wFn h) C k (Nat.le_of_succ_le hk) with
        | some res => simp
        | none =>
          dsimp only
          split_ifs <;> simp [*]
      rw [hEq]
      exact (ih_none.inter hA.compl).inter hB.compl

/-- Measurability of the acceptance event `{h | (confidentSample (streamFn h) (wFn h) C).1 = true}`
for measurable sample streams and thresholds. -/
theorem measurableSet_confidentSample_true {H : Type*} [MeasurableSpace H] {N₂ : ℕ}
    {streamFn : H → Fin N₂ → ℝ} (hstream : ∀ i : Fin N₂, Measurable (fun h ↦ streamFn h i))
    {wFn : H → ℝ} (hw : Measurable wFn) (C : ℕ → ℝ) :
    MeasurableSet {h | (confidentSample (streamFn h) (wFn h) C).1 = true} := by
  obtain ⟨hsome, hnone⟩ := measurableSet_csEarlyStop hstream hw C N₂ le_rfl
  have hμ : Measurable (fun h ↦ streamPrefixMean (streamFn h) N₂ le_rfl) :=
    measurable_streamPrefixMean hstream N₂ le_rfl
  have hEq :
      {h | (confidentSample (streamFn h) (wFn h) C).1 = true} =
        (⋃ t ∈ Finset.Icc 1 N₂,
          {h | csEarlyStop (streamFn h) (wFn h) C N₂ le_rfl = some (true, t)}) ∪
        ({h | csEarlyStop (streamFn h) (wFn h) C N₂ le_rfl = none} ∩
          {h | wFn h ≤ streamPrefixMean (streamFn h) N₂ le_rfl}) := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_Icc,
      Set.mem_inter_iff, confidentSample]
    cases hcs : csEarlyStop (streamFn h) (wFn h) C N₂ le_rfl with
    | none =>
      simp only [reduceCtorEq, exists_false, false_or, true_and, decide_eq_true_eq]
    | some res =>
      rcases res with ⟨b, t⟩
      simp only [reduceCtorEq, false_and, or_false, Option.some.injEq, Prod.mk.injEq]
      constructor
      · intro hb
        subst hb
        obtain ⟨ht0, htN⟩ := csEarlyStop_samples_bound (streamFn h) (wFn h) C N₂ le_rfl hcs
        exact ⟨t, ⟨ht0, htN⟩, rfl, rfl⟩
      · rintro ⟨_, _, hb, _⟩
        exact hb
  rw [hEq]
  exact (Finset.measurableSet_biUnion _ fun t _ ↦ hsome true t).union
    (hnone.inter (measurableSet_le hw hμ))

end Papers.arxiv_2312_00155
