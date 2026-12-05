module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Slade Sanderson, "Ergodic
   properties of a parameterised family of symmetric golden maps: the matching phenomenon
   revisited", arXiv:2301.08623, https://arxiv.org/abs/2301.08623. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08623.JumpMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Part 1a): Digit Frequencies, Equation (14), and Birkhoff Ergodic Limits

This module formalizes the frequency definitions and Birkhoff ergodic theorem connections in
Subsection 3.2 (and boundary `α = 1` discussion at the start of Section 3) of Dajani and Sanderson
(arXiv:2301.08623):
- `freqS` (`f_S`) and `freqT` (`f_T`), positivity `freqS_pos`, upper bound `freqS_le_one`,
  boundary values `freqS_one` and `freqT_one`, and Equation (14) (`freqT_eq`),
- ergodicity of `T 1` on `(0, 1]` (`ergodic_T_one_Ioc`),
- Birkhoff ergodic theorem connection showing that for every `α ∈ [1, β]`, the asymptotic
  relative frequency of `0` in Lebesgue-a.e. `S_α`- and `T_α`-expansion equals `freqS α`
  (`ae_tendsto_freqS`, `ae_tendsto_sSeq_zero_freqS`) and `freqT α`
  (`ae_tendsto_freqT`, `ae_tendsto_tSeq_zero_freqT`).

## Source correspondence
Compiled LaTeX lines 859–867 and 941–954 (`freq_T_and_freq_S`) of
`arXiv:2301.08623`
`ergodic_properties_of_a_parameterised_family_of_symmetric_golden_maps.tex`
(arXiv:2301.08623v1).
-/

public section

namespace Papers.arxiv_2301_08623

open Set Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Frequency functions `f_S` and `f_T` and Equation (14) -/

/-- Asymptotic frequency `f_S(α) = ν_α(J_0)` of the digit `0` in generic `S_α`-expansions. -/
@[expose] noncomputable def freqS (α : ℝ) : ℝ := (nuMeasure α).real J_zero

/-- Asymptotic frequency `f_T(α) = μ_α(J_0)` of the digit `0` in generic `T_α`-expansions. -/
@[expose] noncomputable def freqT (α : ℝ) : ℝ := (muMeasure α).real J_zero

/-- Definitional unfolding lemma for `freqS`. -/
lemma freqS_def (α : ℝ) : freqS α = (nuMeasure α).real J_zero := rfl

/-- Definitional unfolding lemma for `freqT`. -/
lemma freqT_def (α : ℝ) : freqT α = (muMeasure α).real J_zero := rfl

/-- Boundary frequency `f_S(1) = (5 + √5) / 10`. -/
theorem freqS_one : freqS 1 = (5 + Real.sqrt 5) / 10 := nuMeasure_one_J_zero

/-- Boundary frequency `f_T(1) = 1 / β`. -/
theorem freqT_one : freqT 1 = 1 / β := muMeasure_one_J_zero

/-- Positivity `0 < f_S(α)` for every `α ∈ [1, β]`. -/
theorem freqS_pos {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) : 0 < freqS α :=
  nuMeasure_J_zero_pos hα

/-- Upper bound `f_S(α) ≤ 1` for every `α ∈ [1, β]`. -/
theorem freqS_le_one {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) : freqS α ≤ 1 := by
  have : IsProbabilityMeasure (nuMeasure α) := isProbabilityMeasure_nuMeasure hα
  exact measureReal_le_one

private lemma nuMeasure_compl_Icc (α : ℝ) : nuMeasure α (Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [nuMeasure_def, withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

private lemma nuMeasure_inter_Icc' (α : ℝ) (A : Set ℝ) :
    nuMeasure α (A ∩ Icc (-1 : ℝ) 1) = nuMeasure α A :=
  measure_congr (ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr inter_subset_left, measure_empty],
    measure_mono_null (t := (Icc (-1 : ℝ) 1)ᶜ) (fun _ h hn => h.2 ⟨h.1, hn⟩)
      (nuMeasure_compl_Icc α)⟩)

/-- Equation (14) (`freq_T_and_freq_S`): `f_T(α) = 2 - 1 / f_S(α)` for all `α ∈ [1, β]`. -/
theorem freqT_eq {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) : freqT α = 2 - 1 / freqS α := by
  by_cases h1 : α = 1
  · subst h1
    rw [freqT_one, freqS_one]
    have hβdef : β = (1 + Real.sqrt 5) / 2 := rfl
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hden : 5 + Real.sqrt 5 ≠ 0 := by positivity
    have hβ := β_ne_zero
    rw [one_div_div, eq_sub_iff_add_eq, div_add_div _ _ hβ hden,
      div_eq_iff (mul_ne_zero hβ hden), hβdef]
    nlinarith [hs5]
  · have hα' : α ∈ Ioc (1 : ℝ) β := ⟨lt_of_le_of_ne hα.1 (Ne.symm h1), hα.2⟩
    have : IsProbabilityMeasure (nuMeasure α) := isProbabilityMeasure_nuMeasure hα
    have hmp := measurePreserving_S_nuMeasure hα
    have hJ0_pos : 0 < (nuMeasure α).real J_zero := nuMeasure_J_zero_pos hα
    have hS_pm : (S α) ⁻¹' J_zero ∩ J_pm = J_pm := inter_eq_right.mpr
      fun _ hx => S_mem_J_zero_of_mem_J_pm hα hx
    have hsum1 : nuMeasure α ((S α) ⁻¹' J_zero ∩ J_zero) + nuMeasure α J_pm =
        nuMeasure α J_zero := by
      have hmS := measurableSet_J_zero.preimage (measurable_S α)
      conv_lhs => rw [← hS_pm]
      rw [← measure_union (Disjoint.mono inter_subset_right inter_subset_right
          disjoint_J_zero_J_pm) (hmS.inter measurableSet_J_pm), ← inter_union_distrib_left,
        J_zero_union_J_pm, nuMeasure_inter_Icc',
        hmp.measure_preimage measurableSet_J_zero.nullMeasurableSet]
    have hsum2 : nuMeasure α J_zero + nuMeasure α J_pm = 1 := by
      rw [← measure_union disjoint_J_zero_J_pm measurableSet_J_pm, J_zero_union_J_pm,
        ← univ_inter (Icc (-1 : ℝ) 1), nuMeasure_inter_Icc', measure_univ]
    have hreal1 : (nuMeasure α).real ((S α) ⁻¹' J_zero ∩ J_zero) + (nuMeasure α).real J_pm =
        (nuMeasure α).real J_zero := by
      have h := congrArg ENNReal.toReal hsum1
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
      exact h
    have hreal2 : (nuMeasure α).real J_zero + (nuMeasure α).real J_pm = 1 := by
      have h := congrArg ENNReal.toReal hsum2
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h
      exact h
    have hnum : (nuMeasure α).real ((S α) ⁻¹' J_zero ∩ J_zero) =
        2 * (nuMeasure α).real J_zero - 1 := by linarith
    rw [← freqS_def] at hJ0_pos
    rw [freqT_def, Measure.real_def, muMeasure_apply_eq hα' measurableSet_J_zero,
      ENNReal.toReal_div, ← Measure.real_def, ← Measure.real_def, hnum, ← freqS_def]
    field_simp [hJ0_pos.ne']

/-! ### Ergodicity of `T 1` on `(0, 1]` -/

private noncomputable def t1Branch (b : Bool) : Set ℝ :=
  if b then Ioc (1 / β) 1 else Ioc 0 (1 / β)

private lemma t1Branch_disjoint : Disjoint (t1Branch false) (t1Branch true) :=
  disjoint_left.mpr fun _ h1 h2 => by
    simp only [t1Branch, Bool.false_eq_true, ↓reduceIte, mem_Ioc] at h1 h2; linarith

private lemma t1Branch_union : t1Branch false ∪ t1Branch true = Ioc (0 : ℝ) 1 := by
  ext x; simp only [t1Branch, Bool.false_eq_true, ↓reduceIte, mem_union, mem_Ioc]
  exact ⟨fun h => h.elim (fun h1 => ⟨h1.1, h1.2.trans inv_β_lt_one.le⟩)
      (fun h2 => ⟨inv_β_pos.trans h2.1, h2.2⟩),
    fun h => by by_cases hle : x ≤ 1 / β <;> [exact Or.inl ⟨h.1, hle⟩;
      exact Or.inr ⟨lt_of_not_ge hle, h.2⟩]⟩

private lemma T_one_apply_branch {b : Bool} {x : ℝ} (hx : x ∈ t1Branch b) :
    T 1 x = if b then β ^ 2 * x - β else β * x := by
  cases b
  · simp only [t1Branch, Bool.false_eq_true, ↓reduceIte, mem_Ioc] at hx ⊢
    exact T_of_mem_J_zero ⟨by linarith [hx.1, inv_β_pos], hx.2⟩
  · simp only [t1Branch, ↓reduceIte, mem_Ioc] at hx ⊢
    simpa [mul_one] using T_of_mem_J_pos (α := 1) hx

private lemma T_one_mem_Ioc_iff {b : Bool} {a k x : ℝ} (ha : 0 ≤ a) (hsub : a + k ≤ 1) :
    (x ∈ t1Branch b ∧ (if b then β ^ 2 * x - β else β * x) ∈ Ioc a (a + k)) ↔
      (if b then β ^ 2 * x - β else β * x) ∈ Ioc a (a + k) := by
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, mem_Ioc] at h
    simp only [t1Branch, Bool.false_eq_true, ↓reduceIte, mem_Ioc]
    refine ⟨by nlinarith [ha.trans_lt h.1, β_pos], ?_⟩
    rw [le_div_iff₀' β_pos]; linarith [h.2, hsub]
  · simp only [↓reduceIte, mem_Ioc] at h
    simp only [t1Branch, ↓reduceIte, mem_Ioc]
    refine ⟨?_, ?_⟩
    · have h1 : β < β ^ 2 * x := by linarith [h.1]
      rw [div_lt_iff₀ β_pos]
      exact lt_of_mul_lt_mul_left (by nlinarith [sq β] : β * 1 < β * (x * β)) β_pos.le
    · have h2 : β ^ 2 * x ≤ β + 1 := by linarith [h.2, hsub]
      rw [β_sq] at h2; nlinarith [one_lt_β]

private def t1Cyl : List Bool → Set ℝ
  | [] => Ioc 0 1
  | b :: bs => {x ∈ t1Branch b | T 1 x ∈ t1Cyl bs}

private noncomputable def t1Left : List Bool → ℝ
  | [] => 0
  | false :: bs => t1Left bs / β
  | true :: bs => (t1Left bs + β) / β ^ 2

private def t1Pow : List Bool → ℕ
  | [] => 0
  | false :: bs => t1Pow bs + 1
  | true :: bs => t1Pow bs + 2

private lemma t1Cyl_props (bs : List Bool) :
    0 ≤ t1Left bs ∧
    t1Left bs + 1 / β ^ (t1Pow bs) ≤ 1 ∧
    bs.length ≤ t1Pow bs ∧
    t1Cyl bs = Ioc (t1Left bs) (t1Left bs + 1 / β ^ (t1Pow bs)) ∧
    ∀ x ∈ t1Cyl bs, (T 1)^[bs.length] x = β ^ (t1Pow bs) * (x - t1Left bs) := by
  induction bs with
  | nil => simp [t1Left, t1Pow, t1Cyl]
  | cons b bs ih =>
    rcases ih with ⟨ha, hsub, hlen, hcyl, haff⟩
    have hβ := β_ne_zero
    have hβ2 : 0 < β ^ 2 := sq_pos_of_pos β_pos
    have hpow_pos : 0 < β ^ t1Pow bs := pow_pos β_pos _
    cases b
    · have hdiv_eq : t1Left bs / β + 1 / (β ^ t1Pow bs * β) =
          (t1Left bs + 1 / β ^ t1Pow bs) / β := by field_simp
      refine ⟨div_nonneg ha β_pos.le, ?_, by simp [t1Pow]; omega, ?_, ?_⟩
      · simp only [t1Left, t1Pow, pow_succ]
        rw [hdiv_eq, div_le_iff₀ β_pos]; linarith [hsub, one_lt_β]
      · ext x; simp only [t1Cyl, mem_ofPred_eq]
        constructor
        · rintro ⟨hx, hTx⟩
          rw [T_one_apply_branch hx, hcyl] at hTx
          simp only [Bool.false_eq_true, ↓reduceIte, mem_Ioc] at hTx
          simp only [t1Left, t1Pow, mem_Ioc, pow_succ]
          exact ⟨(div_lt_iff₀' β_pos).mpr hTx.1,
            by rw [hdiv_eq, le_div_iff₀ β_pos]; linarith [hTx.2]⟩
        · intro hx
          simp only [t1Left, t1Pow, mem_Ioc, pow_succ] at hx
          have hmem : (if false then β ^ 2 * x - β else β * x) ∈
              Ioc (t1Left bs) (t1Left bs + 1 / β ^ t1Pow bs) := by
            simp only [Bool.false_eq_true, ↓reduceIte, mem_Ioc]
            refine ⟨(div_lt_iff₀' β_pos).mp hx.1, ?_⟩
            rw [hdiv_eq, le_div_iff₀ β_pos] at hx; linarith [hx.2]
          have hpair := (T_one_mem_Ioc_iff ha hsub).mpr hmem
          refine ⟨hpair.1, ?_⟩
          rw [T_one_apply_branch hpair.1, hcyl]
          simpa using hpair.2
      · intro x hx
        have hx' := hx; simp only [t1Cyl, mem_ofPred_eq] at hx'
        rw [List.length_cons, Function.iterate_succ_apply, haff _ hx'.2,
          T_one_apply_branch hx'.1]
        simp only [Bool.false_eq_true, ↓reduceIte, t1Pow, t1Left, pow_succ']
        field_simp
    · have hdiv_eq : (t1Left bs + β) / β ^ 2 + 1 / (β ^ t1Pow bs * β ^ 2) =
          (t1Left bs + 1 / β ^ t1Pow bs + β) / β ^ 2 := by field_simp; ring
      refine ⟨div_nonneg (add_nonneg ha β_pos.le) hβ2.le, ?_, by simp [t1Pow]; omega, ?_, ?_⟩
      · simp only [t1Left, t1Pow]; rw [pow_add, hdiv_eq, div_le_iff₀ hβ2, one_mul, β_sq]; linarith
      · ext x; simp only [t1Cyl, mem_ofPred_eq]
        constructor
        · rintro ⟨hx, hTx⟩
          rw [T_one_apply_branch hx, hcyl] at hTx
          simp only [↓reduceIte, mem_Ioc] at hTx
          simp only [t1Left, t1Pow, mem_Ioc]; rw [pow_add]
          refine ⟨(div_lt_iff₀' hβ2).mpr (by linarith [hTx.1]), ?_⟩
          rw [hdiv_eq, le_div_iff₀ hβ2]; linarith [hTx.2]
        · intro hx
          simp only [t1Left, t1Pow, mem_Ioc] at hx; rw [pow_add] at hx
          have hmem : (if true then β ^ 2 * x - β else β * x) ∈
              Ioc (t1Left bs) (t1Left bs + 1 / β ^ t1Pow bs) := by
            simp only [↓reduceIte, mem_Ioc]
            refine ⟨by linarith [(div_lt_iff₀' hβ2).mp hx.1], ?_⟩
            rw [hdiv_eq, le_div_iff₀ hβ2] at hx; linarith [hx.2]
          have hpair := (T_one_mem_Ioc_iff ha hsub).mpr hmem
          refine ⟨hpair.1, ?_⟩
          rw [T_one_apply_branch hpair.1, hcyl]
          simpa using hpair.2
      · intro x hx
        have hx' := hx; simp only [t1Cyl, mem_ofPred_eq] at hx'
        rw [List.length_cons, Function.iterate_succ_apply, haff _ hx'.2,
          T_one_apply_branch hx'.1]
        simp only [↓reduceIte, t1Pow, t1Left]; rw [pow_add]
        field_simp; ring

private lemma t1Cyl_subset_Ioc (bs : List Bool) : t1Cyl bs ⊆ Ioc (0 : ℝ) 1 := by
  obtain ⟨ha, hsub, _, hcyl, _⟩ := t1Cyl_props bs
  rw [hcyl]; exact fun _ hx => ⟨ha.trans_lt hx.1, hx.2.trans hsub⟩

private lemma t1Cyl_pairwiseDisjoint :
    ∀ n : ℕ, {bs : List Bool | bs.length = n}.PairwiseDisjoint t1Cyl
  | 0 => fun bs₁ hbs₁ bs₂ hbs₂ hne => by
      have h1 : bs₁ = [] := List.eq_nil_of_length_eq_zero hbs₁
      have h2 : bs₂ = [] := List.eq_nil_of_length_eq_zero hbs₂
      exact absurd (h1.trans h2.symm) hne
  | n + 1 => fun bs₁ hbs₁ bs₂ hbs₂ hne => by
      cases bs₁ with
      | nil => exact absurd hbs₁ (by simp)
      | cons b₁ bs₁' =>
        cases bs₂ with
        | nil => exact absurd hbs₂ (by simp)
        | cons b₂ bs₂' =>
          change (b₁ :: bs₁').length = n + 1 at hbs₁
          change (b₂ :: bs₂').length = n + 1 at hbs₂
          have hbs₁' : bs₁'.length = n := by simp only [List.length_cons] at hbs₁; omega
          have hbs₂' : bs₂'.length = n := by simp only [List.length_cons] at hbs₂; omega
          by_cases hb : b₁ = b₂
          · subst hb
            have hne' : bs₁' ≠ bs₂' := fun h => hne (congrArg (b₁ :: ·) h)
            have hdis := t1Cyl_pairwiseDisjoint n hbs₁' hbs₂' hne'
            rw [Function.onFun, Set.disjoint_left] at hdis ⊢
            rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact hdis h1 h2
          · rw [Function.onFun, Set.disjoint_left]
            rintro x ⟨h1, _⟩ ⟨h2, _⟩
            cases b₁ <;> cases b₂
            · exact hb rfl
            · exact disjoint_left.mp t1Branch_disjoint h1 h2
            · exact disjoint_left.mp t1Branch_disjoint h2 h1
            · exact hb rfl

private lemma iUnion_t1Cyl_eq_Ioc (n : ℕ) :
    (⋃ bs ∈ {bs : List Bool | bs.length = n}, t1Cyl bs) = Ioc (0 : ℝ) 1 := by
  ext x; simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  refine ⟨fun ⟨bs, _, h⟩ => t1Cyl_subset_Ioc bs h, fun hx => ?_⟩
  induction n generalizing x with
  | zero => exact ⟨[], rfl, hx⟩
  | succ n ih =>
    have hx' : x ∈ t1Branch false ∪ t1Branch true := t1Branch_union ▸ hx
    have step (b : Bool) (hxb : x ∈ t1Branch b) :
        ∃ bs : List Bool, bs.length = n + 1 ∧ x ∈ t1Cyl bs := by
      have hTx : T 1 x ∈ Ioc (0 : ℝ) 1 := by
        rw [T_one_apply_branch hxb]
        cases b
        · simp only [t1Branch, Bool.false_eq_true, ↓reduceIte, mem_Ioc] at hxb ⊢
          refine ⟨mul_pos β_pos hxb.1, ?_⟩
          have := mul_le_mul_of_nonneg_left hxb.2 β_pos.le
          rwa [mul_one_div_cancel β_ne_zero] at this
        · simp only [t1Branch, ↓reduceIte, mem_Ioc] at hxb ⊢
          refine ⟨?_, ?_⟩
          · have h := mul_lt_mul_of_pos_left hxb.1 (pow_pos β_pos 2)
            rw [pow_two, mul_assoc, mul_one_div_cancel β_ne_zero, mul_one] at h; linarith
          · nlinarith [β_sq]
      obtain ⟨bs, hbs_len, hTbs⟩ := ih (T 1 x) hTx
      exact ⟨b :: bs, by simp [hbs_len], hxb, hTbs⟩
    rcases hx' with h | h
    · exact step false h
    · exact step true h

private def boolWords (n : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin n → Bool)).image List.ofFn

private lemma mem_boolWords_iff {n : ℕ} {bs : List Bool} :
    bs ∈ boolWords n ↔ bs.length = n := by
  simp only [boolWords, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨f, hf⟩ => hf ▸ List.length_ofFn, fun h => ?_⟩
  subst h; exact ⟨fun i => bs[i], List.ofFn_getElem⟩

/-- Ergodicity of `T 1` with respect to `volume.restrict (Ioc 0 1)`. -/
theorem ergodic_T_one_Ioc : Ergodic (T 1) (volume.restrict (Ioc (0 : ℝ) 1)) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.restrict_apply .univ, univ_inter, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  have hmp : MeasurePreserving (T 1) μ μ := by
    refine ⟨measurable_T 1, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply (measurable_T 1) hA,
      Measure.restrict_apply (hA.preimage (measurable_T 1)), Measure.restrict_apply hA]
    have hsplit : (T 1) ⁻¹' A ∩ Ioc (0 : ℝ) 1 =
        ((T 1) ⁻¹' A ∩ t1Branch false) ∪ ((T 1) ⁻¹' A ∩ t1Branch true) := by
      rw [← t1Branch_union, inter_union_distrib_left]
    have hm1 : MeasurableSet (t1Branch true) := measurableSet_Ioc
    have hpre0 : (T 1) ⁻¹' A ∩ t1Branch false = (fun x => β * x) ⁻¹' (A ∩ Ioc (0 : ℝ) 1) := by
      ext x; simp only [mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨hA', hxb⟩ => by
          rw [T_one_apply_branch hxb] at hA'
          simp only [t1Branch, Bool.false_eq_true, ↓reduceIte, mem_Ioc] at hxb
          refine ⟨hA', mul_pos β_pos hxb.1, ?_⟩
          have := mul_le_mul_of_nonneg_left hxb.2 β_pos.le
          rwa [mul_one_div_cancel β_ne_zero] at this,
        fun ⟨hA', hx1, hx2⟩ => by
          have hxb : x ∈ t1Branch false := by
            simp only [t1Branch, Bool.false_eq_true, ↓reduceIte, mem_Ioc]
            exact ⟨by nlinarith [hx1, β_pos], (le_div_iff₀' β_pos).mpr hx2⟩
          rw [T_one_apply_branch hxb]; exact ⟨hA', hxb⟩⟩
    have hpre1 : (T 1) ⁻¹' A ∩ t1Branch true =
        (fun x => β ^ 2 * x + (-β)) ⁻¹' (A ∩ Ioc (0 : ℝ) 1) := by
      ext x; simp only [mem_inter_iff, mem_preimage, ← sub_eq_add_neg]
      exact ⟨fun ⟨hA', hxb⟩ => by
          rw [T_one_apply_branch hxb] at hA'
          simp only [t1Branch, ↓reduceIte, mem_Ioc] at hxb
          refine ⟨hA', sub_pos.mpr ?_, ?_⟩
          · have h := mul_lt_mul_of_pos_left hxb.1 (pow_pos β_pos 2)
            have h1 : β ^ 2 * (1 / β) = β := by field_simp
            linarith
          · nlinarith [hxb.2, β_sq],
        fun ⟨hA', hx1, hx2⟩ => by
          have hxb : x ∈ t1Branch true := by
            simp only [t1Branch, ↓reduceIte, mem_Ioc]
            refine ⟨?_, ?_⟩
            · have h : β < β ^ 2 * x := by linarith
              rw [div_lt_iff₀ β_pos]
              exact lt_of_mul_lt_mul_left (by nlinarith [sq β] : β * 1 < β * (x * β)) β_pos.le
            · have h2 : β ^ 2 * x ≤ β + 1 := by linarith
              rw [β_sq] at h2; nlinarith [one_lt_β]
          rw [T_one_apply_branch hxb]; exact ⟨hA', hxb⟩⟩
    rw [hsplit, measure_union
        (Disjoint.mono inter_subset_right inter_subset_right t1Branch_disjoint)
        ((hA.preimage (measurable_T 1)).inter hm1),
      hpre0, hpre1, Real.volume_preimage_mul_left β_ne_zero,
      show (fun x : ℝ => β ^ 2 * x + (-β)) ⁻¹' (A ∩ Ioc (0 : ℝ) 1) =
          (fun x : ℝ => β ^ 2 * x) ⁻¹' ((fun y : ℝ => y + (-β)) ⁻¹' (A ∩ Ioc (0 : ℝ) 1)) from rfl,
      Real.volume_preimage_mul_left (pow_ne_zero 2 β_ne_zero), measure_preimage_add_right,
      abs_of_pos (inv_pos.mpr β_pos), abs_of_pos (inv_pos.mpr (pow_pos β_pos 2)),
      ← add_mul, ← one_div, ← one_div,
      ← ENNReal.ofReal_add (one_div_nonneg.mpr β_pos.le)
        (one_div_nonneg.mpr (pow_nonneg β_pos.le 2)),
      inv_β_add_inv_β_sq, ENNReal.ofReal_one, one_mul]
  refine Ergodic.of_preimage_eq hmp fun A hA hinv => ?_
  have hinv_iter (N : ℕ) : (T 1)^[N] ⁻¹' A = A :=
    Nat.rec rfl (fun _ ih => by rw [Function.iterate_succ', preimage_comp, hinv, ih]) N
  set v : ℝ≥0∞ := volume (A ∩ Ioc (0 : ℝ) 1) with hv_def
  have hv_le : v ≤ 1 := (measure_mono inter_subset_right).trans (by simp [Real.volume_Ioc])
  let μ₁ : Measure ℝ := μ.restrict A
  let μ₂ : Measure ℝ := v • μ
  have : IsFiniteMeasure μ₁ := ⟨by
    simp only [μ₁, μ, Measure.restrict_apply .univ, univ_inter, Measure.restrict_apply hA]
    exact lt_of_le_of_lt hv_le ENNReal.one_lt_top⟩
  have hcyl_eq (bs : List Bool) : μ₁ (t1Cyl bs) = μ₂ (t1Cyl bs) := by
    obtain ⟨_, _, _, hcyl, haff⟩ := t1Cyl_props bs
    have hCm : MeasurableSet (t1Cyl bs) := hcyl ▸ measurableSet_Ioc
    have hCsub : t1Cyl bs ⊆ Ioc (0 : ℝ) 1 := t1Cyl_subset_Ioc bs
    have hkp : 0 < β ^ (t1Pow bs) := pow_pos β_pos _
    have hiff (x : ℝ) : x ∈ t1Cyl bs ↔ β ^ (t1Pow bs) * (x - t1Left bs) ∈ Ioc (0 : ℝ) 1 := by
      rw [hcyl, mem_Ioc, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ => ⟨mul_pos hkp (sub_pos.mpr h1),
          by nlinarith [mul_one_div_cancel hkp.ne']⟩,
        fun ⟨h1, h2⟩ => ⟨by nlinarith, by have := (le_div_iff₀' hkp).mpr h2; linarith⟩⟩
    have hpre : t1Cyl bs ∩ A =
        (fun x : ℝ => β ^ (t1Pow bs) * (x - t1Left bs)) ⁻¹' (A ∩ Ioc (0 : ℝ) 1) := by
      ext x
      refine ⟨fun ⟨hxC, hxA⟩ => ⟨?_, (hiff x).mp hxC⟩, fun ⟨hTxA, hTxI⟩ => ?_⟩
      · dsimp only; rwa [← haff x hxC, ← mem_preimage, hinv_iter bs.length]
      · have hxC := (hiff x).mpr hTxI
        exact ⟨hxC, by dsimp only at hTxA; rwa [← haff x hxC, ← mem_preimage,
          hinv_iter bs.length] at hTxA⟩
    have hvol_pre : volume
        ((fun x : ℝ => β ^ (t1Pow bs) * (x - t1Left bs)) ⁻¹' (A ∩ Ioc (0 : ℝ) 1)) =
        ENNReal.ofReal (1 / β ^ (t1Pow bs)) * v := by
      rw [show (fun x : ℝ => β ^ (t1Pow bs) * (x - t1Left bs)) ⁻¹' (A ∩ Ioc (0 : ℝ) 1) =
          (fun x : ℝ => x + (-t1Left bs)) ⁻¹'
            ((fun y : ℝ => β ^ (t1Pow bs) * y) ⁻¹' (A ∩ Ioc (0 : ℝ) 1)) from
          by ext x; simp [sub_eq_add_neg],
        measure_preimage_add_right volume (-t1Left bs),
        Real.volume_preimage_mul_left hkp.ne', abs_of_pos (inv_pos.mpr hkp), one_div]
    rw [Measure.restrict_apply hCm, Measure.restrict_apply (hCm.inter hA), inter_right_comm,
      inter_eq_left.mpr hCsub, smul_apply, smul_eq_mul, Measure.restrict_apply hCm,
      inter_eq_left.mpr hCsub, hpre, hvol_pre, hcyl, Real.volume_Ioc, add_sub_cancel_left,
      mul_comm]
  have hIoc_sub {u w : ℝ} (hu : 0 ≤ u) (_ : u < w) (hw : w ≤ 1) :
      μ₁ (Ioc u w) = μ₂ (Ioc u w) := by
    have happrox (n : ℕ) :
        μ₁ (Ioc u w) ≤ μ₂ (Ioc u w) + ENNReal.ofReal (2 * (1 / β) ^ n) ∧
        μ₂ (Ioc u w) ≤ μ₁ (Ioc u w) + ENNReal.ofReal (2 * (1 / β) ^ n) := by
      classical
      let F : Finset (List Bool) := (boolWords n).filter fun bs => t1Cyl bs ⊆ Ioc u w
      let S_n : Set ℝ := ⋃ bs ∈ F, t1Cyl bs
      have hdisj : (↑F : Set (List Bool)).PairwiseDisjoint t1Cyl :=
        (t1Cyl_pairwiseDisjoint n).subset fun bs hbs =>
          mem_boolWords_iff.mp (Finset.mem_filter.mp hbs).1
      have hm_cyl (bs : List Bool) : MeasurableSet (t1Cyl bs) :=
        (t1Cyl_props bs).2.2.2.1 ▸ measurableSet_Ioc
      have hS_eq : μ₁ S_n = μ₂ S_n := by
        rw [measure_biUnion_finset hdisj fun bs _ => hm_cyl bs,
          measure_biUnion_finset hdisj fun bs _ => hm_cyl bs]
        exact Finset.sum_congr rfl fun bs _ => hcyl_eq bs
      have hS_sub : S_n ⊆ Ioc u w := iUnion₂_subset fun bs hbs => (Finset.mem_filter.mp hbs).2
      have hS_meas : MeasurableSet S_n := Finset.measurableSet_biUnion F fun bs _ => hm_cyl bs
      have hdiff_sub : Ioc u w \ S_n ⊆ Ioc u (u + (1 / β) ^ n) ∪ Ioc (w - (1 / β) ^ n) w := by
        intro x ⟨hxuw, hxnot⟩
        have hmem := (iUnion_t1Cyl_eq_Ioc n).symm ▸
          show x ∈ Ioc (0 : ℝ) 1 from ⟨hu.trans_lt hxuw.1, hxuw.2.trans hw⟩
        rcases mem_iUnion.mp hmem with ⟨bs, hxbs⟩
        rcases mem_iUnion.mp hxbs with ⟨hbs_eq, hxbs⟩
        change bs.length = n at hbs_eq
        obtain ⟨y, hyg, hynot⟩ := Set.not_subset.mp fun hs =>
          hxnot (mem_biUnion (Finset.mem_filter.mpr ⟨mem_boolWords_iff.mpr hbs_eq, hs⟩) hxbs)
        obtain ⟨_, _, hlen_pow, hcyl, _⟩ := t1Cyl_props bs
        have hxg' : x ∈ Ioc (t1Left bs) (t1Left bs + 1 / β ^ (t1Pow bs)) := hcyl ▸ hxbs
        have hyg' : y ∈ Ioc (t1Left bs) (t1Left bs + 1 / β ^ (t1Pow bs)) := hcyl ▸ hyg
        have hpow : 1 / β ^ (t1Pow bs) ≤ (1 / β) ^ n := one_div_pow β n ▸
          div_le_div_of_nonneg_left zero_le_one (pow_pos β_pos n)
            (pow_le_pow_right₀ one_lt_β.le (hbs_eq ▸ hlen_pow))
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hynot
        rcases hynot with hylt | hyge
        · exact Or.inl ⟨hxuw.1, by linarith [hxg'.2, hyg'.1]⟩
        · exact Or.inr ⟨by linarith [hxg'.1, hyg'.2], hxuw.2⟩
      have hvol_diff : volume (Ioc u w \ S_n) ≤ ENNReal.ofReal (2 * (1 / β) ^ n) := by
        have hpos : 0 ≤ (1 / β) ^ n := pow_nonneg inv_β_pos.le n
        refine (measure_mono hdiff_sub).trans ((measure_union_le _ _).trans_eq ?_)
        simp only [Real.volume_Ioc, add_sub_cancel_left, sub_sub_cancel,
          ← ENNReal.ofReal_add hpos hpos, two_mul]
      have hbnd (ν₁ ν₂ : Measure ℝ) (hν₁ : ∀ s, ν₁ s ≤ volume s) (hS : ν₁ S_n = ν₂ S_n) :
          ν₁ (Ioc u w) ≤ ν₂ (Ioc u w) + ENNReal.ofReal (2 * (1 / β) ^ n) := by
        conv_lhs => rw [← union_sdiff_cancel hS_sub]
        rw [measure_union disjoint_sdiff_self_right (measurableSet_Ioc.diff hS_meas), hS]
        exact add_le_add (measure_mono hS_sub) ((hν₁ _).trans hvol_diff)
      exact ⟨hbnd μ₁ μ₂ (fun s => (Measure.restrict_le_self _).trans (Measure.restrict_le_self s))
          hS_eq,
        hbnd μ₂ μ₁ (fun s => (mul_le_of_le_one_left bot_le hv_le).trans
          (Measure.restrict_le_self s)) hS_eq.symm⟩
    have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (1 / β) ^ n)) atTop (𝓝 0) :=
      ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one inv_β_pos.le inv_β_lt_one).const_mul 2
    exact le_antisymm
      (ge_of_tendsto (by simpa using htend.const_add (μ₂ (Ioc u w)))
        (Eventually.of_forall fun n => (happrox n).1))
      (ge_of_tendsto (by simpa using htend.const_add (μ₁ (Ioc u w)))
        (Eventually.of_forall fun n => (happrox n).2))
  have hμ_eq : μ₁ = μ₂ := Measure.ext_of_Ico_finite μ₁ μ₂
    (by simp only [μ₁, μ₂, μ, Measure.restrict_apply .univ, univ_inter, Measure.restrict_apply hA,
      smul_apply, smul_eq_mul, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one, hv_def])
    fun a b _ => by
      have hac1 : μ₁ ≪ volume :=
        Measure.AbsolutelyContinuous.trans (Measure.restrict_le_self.trans
          Measure.restrict_le_self).absolutelyContinuous Measure.AbsolutelyContinuous.rfl
      have hac2 : μ₂ ≪ volume := Measure.AbsolutelyContinuous.mk fun s _ hs => by
        simp [μ₂, μ, Measure.restrict_apply', measure_mono_null inter_subset_left hs]
      have hco (ν : Measure ℝ) (hν : ν ≪ volume) : ν (Ico a b) = ν (Ioc a b) :=
        measure_congr (ae_eq_set.mpr
          ⟨hν (measure_mono_null (fun x ⟨hx1, hx2⟩ => by
              simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx2
              rcases hx2 with h | h
              · exact le_antisymm h hx1.1
              · exact False.elim (lt_asymm hx1.2 h)) (measure_singleton a)),
           hν (measure_mono_null (fun x ⟨hx1, hx2⟩ => by
              simp only [mem_Ico, not_and_or, not_le, not_lt] at hx2
              rcases hx2 with h | h
              · exact False.elim (lt_asymm hx1.1 h)
              · exact le_antisymm hx1.2 h) (measure_singleton b))⟩)
      have h1 : μ₁ (Ioc a b) = μ₁ (Ioc a b ∩ Ioc (0 : ℝ) 1) := by
        simp only [μ₁, μ, Measure.restrict_apply' hA, Measure.restrict_apply' measurableSet_Ioc]
        congr 1; ext x; simp only [mem_inter_iff]; tauto
      have h2 : μ₂ (Ioc a b) = μ₂ (Ioc a b ∩ Ioc (0 : ℝ) 1) := by
        simp only [μ₂, μ, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Ioc]
        congr 2; ext x; simp only [mem_inter_iff]; tauto
      rw [hco μ₁ hac1, hco μ₂ hac2, h1, h2, Ioc_inter_Ioc]
      by_cases hlt : max a 0 < min b 1
      · exact hIoc_sub (le_max_right a 0) hlt (min_le_right b 1)
      · rw [Ioc_eq_empty hlt, measure_empty, measure_empty]
  have hvv : v = v * v := by
    simpa [μ₁, μ₂, μ, Measure.restrict_apply hA, hv_def] using
      congrArg (fun ν : Measure ℝ => ν A) hμ_eq
  have hv01 : v = 0 ∨ v = 1 := (eq_or_ne v 0).imp_right fun h0 =>
    ((ENNReal.mul_right_inj h0 (lt_of_le_of_lt hv_le ENNReal.one_lt_top).ne).mp
      (by simpa using hvv)).symm
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  rcases hv01 with h0 | h1
  · left; rw [Measure.restrict_apply hA]; exact h0
  · right; have hsum : v + volume (Aᶜ ∩ Ioc (0 : ℝ) 1) = 1 := by
      rw [hv_def, ← measure_union (disjoint_compl_right.mono inter_subset_left inter_subset_left)
        (hA.compl.inter measurableSet_Ioc), ← union_inter_distrib_right, union_compl_self,
        univ_inter, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
    rw [Measure.restrict_apply hA.compl]
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa [h1] using hsum)

/-! ### Birkhoff ergodic theorem connection for all `α ∈ [1, β]` -/

private lemma birkhoff_S_eq_sSeq (α x : ℝ) (n : ℕ) :
    birkhoffAverage ℝ (S α) (J_zero.indicator (1 : ℝ → ℝ)) n x =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if sSeq α x i = 0 then (1 : ℝ) else 0 := by
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [sSeq_def]
  by_cases h : (S α)^[i] x ∈ J_zero
  · rw [indicator_of_mem h, digitT_of_mem_J_zero h]; simp
  · rw [indicator_of_notMem h, ite_eq_right (mt digitT_eq_zero_iff.mp h)]

private lemma birkhoff_T_eq_tSeq (α x : ℝ) (n : ℕ) :
    birkhoffAverage ℝ (T α) (J_zero.indicator (1 : ℝ → ℝ)) n x =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if tSeq α x i = 0 then (1 : ℝ) else 0 := by
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [tSeq_def]
  by_cases h : (T α)^[i] x ∈ J_zero
  · rw [indicator_of_mem h, digitT_of_mem_J_zero h]; simp
  · rw [indicator_of_notMem h, ite_eq_right (mt digitT_eq_zero_iff.mp h)]

private lemma parryMeasure_β_eq_zero_iff' {E : Set ℝ} (hE : MeasurableSet E) :
    Dynamics.parryMeasure β E = 0 ↔ volume (E ∩ Ico (0 : ℝ) 1) = 0 := by
  rw [Dynamics.parryMeasure_def, withDensity_apply _ hE, Measure.restrict_restrict hE]
  refine ⟨fun h0 => ?_, fun h0 => nonpos_iff_eq_zero.mp <|
    (setLIntegral_mono' (hE.inter measurableSet_Ico) fun x hx =>
      ENNReal.ofReal_le_ofReal (Dynamics.parryDensity_le one_lt_β hx.2.1)).trans
      (by rw [setLIntegral_const, h0, mul_zero])⟩
  have hle : ENNReal.ofReal ((β - 1) / β) * volume (E ∩ Ico 0 1) ≤ 0 := h0 ▸
    setLIntegral_const _ _ ▸ setLIntegral_mono' (hE.inter measurableSet_Ico) fun x hx =>
      ENNReal.ofReal_le_ofReal (Dynamics.le_parryDensity_of_mem_Ico one_lt_β hx.2)
  exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle)).resolve_left
    (ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr one_lt_β) β_pos)).ne'

private lemma ae_reflect_of_Ioo_pos {P : ℝ → Prop}
    (hpos : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), P x)
    (hsym : ∀ x, P x → P (-x)) :
    ∀ᵐ x ∂(volume.restrict (Icc (-1 : ℝ) 1)), P x := by
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hpos
  obtain ⟨N, hNsub, _, hNvol⟩ := exists_measurable_superset_of_null hpos
  have hneg : ∀ᵐ x ∂(volume.restrict (Ioo (-1 : ℝ) 0)), P x := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
    have hsub : {x | ¬P x} ∩ Ioo (-1 : ℝ) 0 ⊆ (fun x : ℝ => (-1 : ℝ) * x) ⁻¹' N := by
      intro x ⟨hnP, hx1, hx0⟩
      rw [mem_preimage, show (-1 : ℝ) * x = -x by ring]
      exact hNsub ⟨fun hP => hnP (by simpa using hsym (-x) hP), by linarith, by linarith⟩
    refine measure_mono_null hsub ?_
    rw [Real.volume_preimage_mul_left (by norm_num), hNvol, mul_zero]
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hneg
  rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
  have hsub_cc : {x | ¬P x} ∩ Icc (-1 : ℝ) 1 ⊆
      ({x | ¬P x} ∩ Ioo (-1 : ℝ) 0) ∪ ({x | ¬P x} ∩ Ioo (0 : ℝ) 1) ∪ ({-1, 0, 1} : Set ℝ) := by
    intro x ⟨hnP, hx1, hx2⟩
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · rcases eq_or_lt_of_le hx1 with rfl | hgt1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl ⟨hnP, hgt1, hlt⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rcases eq_or_lt_of_le hx2 with rfl | hlt1
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inr ⟨hnP, hgt, hlt1⟩)
  exact measure_mono_null hsub_cc (measure_union_null (measure_union_null hneg hpos)
    (Set.Finite.measure_zero (Set.toFinite _) volume))

/-- Birkhoff ergodic theorem for `S_α` across all `α ∈ [1, β]`: the asymptotic average of
`1_{J_0} ∘ S_α^i` equals `freqS α` for Lebesgue-a.e. `x ∈ [-1, 1]`. -/
theorem ae_tendsto_freqS {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    ∀ᵐ x ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      Tendsto (fun n => birkhoffAverage ℝ (S α) (J_zero.indicator (1 : ℝ → ℝ)) n x)
        atTop (𝓝 (freqS α)) := by
  by_cases h1 : α = 1
  · subst h1
    have : IsProbabilityMeasure (Dynamics.parryMeasure β) :=
      Dynamics.isProbabilityMeasure_parryMeasure one_lt_β
    have hparry := ergodic_B_parryMeasure.ae_tendsto_birkhoffAverage_indicator_prob
      (A := Ico (0 : ℝ) (1 / β)) measurableSet_Ico
    have havoid : ∀ᵐ x ∂(Dynamics.parryMeasure β), ∀ i : ℕ, B^[i] x ≠ 1 / β := by
      rw [ae_iff]
      have hset : {x | ¬∀ i : ℕ, B^[i] x ≠ 1 / β} = ⋃ i : ℕ, (B^[i]) ⁻¹' {1 / β} := by
        ext x; simp
      rw [hset]
      refine measure_iUnion_null fun i => ?_
      have hmpB := (Dynamics.measurePreserving_betaMap_parryMeasure one_lt_β).iterate i
      rw [show B = Dynamics.betaMap β from funext B_def,
        hmpB.measure_preimage (measurableSet_singleton (1 / β)).nullMeasurableSet]
      exact (parryMeasure_β_eq_zero_iff' (measurableSet_singleton _)).mpr
        (measure_mono_null inter_subset_left (measure_singleton _))
    have hac : volume.restrict (Ioo (0 : ℝ) 1) ≪ Dynamics.parryMeasure β :=
      Measure.AbsolutelyContinuous.mk fun E hE h0 => by
        rw [Measure.restrict_apply hE]
        exact measure_mono_null (inter_subset_inter_right E Ioo_subset_Ico_self)
          ((parryMeasure_β_eq_zero_iff' hE).mp h0)
    have hpos : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        Tendsto (fun n => birkhoffAverage ℝ (S 1) (J_zero.indicator (1 : ℝ → ℝ)) n x)
          atTop (𝓝 (freqS 1)) := by
      filter_upwards [hac hparry, hac havoid, ae_restrict_mem measurableSet_Ioo] with
        x hx_tend hx_ne hxIoo
      rw [freqS_one, ← parryMeasure_β_Ico_inv_β]
      have hstep : ∀ i : ℕ, B^[i] x ∈ Ico (0 : ℝ) 1 ∧ (S 1)^[i] x = B^[i] x := by
        intro i; induction i with
        | zero => exact ⟨⟨hxIoo.1.le, hxIoo.2⟩, rfl⟩
        | succ i ih =>
          rcases ih with ⟨hiB, hieq⟩
          have hne := hx_ne i
          refine ⟨by rw [Function.iterate_succ_apply']; exact B_mem_Ico _, ?_⟩
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hieq,
            B_eq_of_mem_Icc ⟨hiB.1, hiB.2.le⟩]
          by_cases hlt : B^[i] x < 1 / β
          · rw [S_of_mem_J_zero ⟨by linarith [hiB.1, inv_β_pos], hlt.le⟩, digitB_def,
              ite_eq_left hlt]; norm_num
          · push Not at hlt
            have hgt : 1 / β < B^[i] x := lt_of_le_of_ne hlt hne.symm
            rw [S_of_mem_J_pos ⟨hgt, hiB.2.le⟩, digitB_def, ite_eq_right (not_lt.mpr hlt)]; norm_num
      refine hx_tend.congr fun n => ?_
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      have hiB := (hstep i).1
      rw [(hstep i).2]
      by_cases hlt : B^[i] x < 1 / β
      · rw [indicator_of_mem (show B^[i] x ∈ Ico 0 (1 / β) from ⟨hiB.1, hlt⟩),
          indicator_of_mem (show B^[i] x ∈ J_zero from ⟨by linarith [hiB.1, inv_β_pos], hlt.le⟩)]
      · push Not at hlt
        have hgt : 1 / β < B^[i] x := lt_of_le_of_ne hlt (hx_ne i).symm
        rw [indicator_of_notMem (fun (h : B^[i] x ∈ Ico 0 (1 / β)) => hgt.not_gt h.2),
          indicator_of_notMem (fun (h : B^[i] x ∈ J_zero) => hgt.not_ge h.2)]
    refine ae_reflect_of_Ioo_pos hpos fun x hx => ?_
    refine hx.congr fun n => ?_
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [S_iterate_neg]
    by_cases hm : (S 1)^[i] x ∈ J_zero
    · rw [indicator_of_mem (neg_mem_J_zero_iff.mpr hm), indicator_of_mem hm]; rfl
    · rw [indicator_of_notMem (mt neg_mem_J_zero_iff.mp hm), indicator_of_notMem hm]
  · have hα' : α ∈ Ioc (1 : ℝ) β := ⟨lt_of_le_of_ne hα.1 (Ne.symm h1), hα.2⟩
    have : IsProbabilityMeasure (nuMeasure α) := isProbabilityMeasure_nuMeasure hα
    exact (nuMeasure_equiv_volume hα).2
      ((ergodic_S_nuMeasure hα').ae_tendsto_birkhoffAverage_indicator_prob measurableSet_J_zero)

/-- For every `α ∈ [1, β]` and Lebesgue-a.e. `x ∈ [-1, 1]`, the asymptotic relative frequency of
the digit `0` in the `S_α`-expansion `(s_{α,j}(x))_{j ≥ 1}` equals `freqS α`. -/
theorem ae_tendsto_sSeq_zero_freqS {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    ∀ᵐ x ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      Tendsto (fun n : ℕ =>
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if sSeq α x i = 0 then (1 : ℝ) else 0)
        atTop (𝓝 (freqS α)) :=
  (ae_tendsto_freqS hα).mono fun x hx => hx.congr fun n => birkhoff_S_eq_sSeq α x n

/-- Birkhoff ergodic theorem for `T_α` across all `α ∈ [1, β]`: the asymptotic average of
`1_{J_0} ∘ T_α^i` equals `freqT α` for Lebesgue-a.e. `x ∈ [-1, 1]`. -/
theorem ae_tendsto_freqT {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    ∀ᵐ x ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      Tendsto (fun n => birkhoffAverage ℝ (T α) (J_zero.indicator (1 : ℝ → ℝ)) n x)
        atTop (𝓝 (freqT α)) := by
  by_cases h1 : α = 1
  · subst h1
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    have : IsProbabilityMeasure μ := ⟨by
      rw [Measure.restrict_apply .univ, univ_inter, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
    have hbir := ergodic_T_one_Ioc.ae_tendsto_birkhoffAverage_indicator_prob
      (A := Ioc (0 : ℝ) (1 / β)) measurableSet_Ioc
    have hμreal : μ.real (Ioc (0 : ℝ) (1 / β)) = freqT 1 := by
      rw [Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right inv_β_lt_one.le), Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal inv_β_pos.le, freqT_one]
    have hpos : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        Tendsto (fun n => birkhoffAverage ℝ (T 1) (J_zero.indicator (1 : ℝ → ℝ)) n x)
          atTop (𝓝 (freqT 1)) := by
      have hacT : volume.restrict (Ioo (0 : ℝ) 1) ≪ μ :=
        Measure.AbsolutelyContinuous.mk fun E hE h0 => by
          rw [Measure.restrict_apply hE] at h0 ⊢
          exact measure_mono_null (inter_subset_inter_right E Ioo_subset_Ioc_self) h0
      filter_upwards [hacT hbir, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
      rw [hμreal] at hx
      have hstep : ∀ i : ℕ, (T 1)^[i] x ∈ Ioc (0 : ℝ) 1 := by
        intro i; induction i with
        | zero => exact ⟨hxIoo.1, hxIoo.2.le⟩
        | succ i ih =>
          rw [Function.iterate_succ_apply']
          by_cases hle' : (T 1)^[i] x ≤ 1 / β
          · rw [T_of_mem_J_zero ⟨by linarith [ih.1, inv_β_pos], hle'⟩]
            refine ⟨mul_pos β_pos ih.1, ?_⟩
            have := mul_le_mul_of_nonneg_left hle' β_pos.le
            rwa [mul_one_div_cancel β_ne_zero] at this
          · push Not at hle'
            rw [T_of_mem_J_pos ⟨hle', ih.2⟩, mul_one]
            refine ⟨?_, by nlinarith [β_sq, ih.2]⟩
            have h := mul_lt_mul_of_pos_left hle' (pow_pos β_pos 2)
            rw [pow_two, mul_assoc, mul_one_div_cancel β_ne_zero, mul_one] at h; linarith
      refine hx.congr fun n => ?_
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      have hiT := hstep i
      by_cases hle' : (T 1)^[i] x ≤ 1 / β
      · rw [indicator_of_mem (show (T 1)^[i] x ∈ Ioc 0 (1 / β) from ⟨hiT.1, hle'⟩),
          indicator_of_mem (show (T 1)^[i] x ∈ J_zero from ⟨by linarith [hiT.1, inv_β_pos], hle'⟩)]
      · push Not at hle'
        rw [indicator_of_notMem (fun (h : (T 1)^[i] x ∈ Ioc 0 (1 / β)) => hle'.not_ge h.2),
          indicator_of_notMem (fun (h : (T 1)^[i] x ∈ J_zero) => hle'.not_ge h.2)]
    refine ae_reflect_of_Ioo_pos hpos fun x hx => ?_
    refine hx.congr fun n => ?_
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [T_iterate_neg]
    by_cases hm : (T 1)^[i] x ∈ J_zero
    · rw [indicator_of_mem (neg_mem_J_zero_iff.mpr hm), indicator_of_mem hm]; rfl
    · rw [indicator_of_notMem (mt neg_mem_J_zero_iff.mp hm), indicator_of_notMem hm]
  · have hα' : α ∈ Ioc (1 : ℝ) β := ⟨lt_of_le_of_ne hα.1 (Ne.symm h1), hα.2⟩
    have : IsProbabilityMeasure (muMeasure α) := isProbabilityMeasure_muMeasure hα
    exact (muMeasure_equiv_volume hα).2
      ((ergodic_T_muMeasure hα').ae_tendsto_birkhoffAverage_indicator_prob measurableSet_J_zero)

/-- For every `α ∈ [1, β]` and Lebesgue-a.e. `x ∈ [-1, 1]`, the asymptotic relative frequency of
the digit `0` in the `T_α`-expansion `(t_{α,j}(x))_{j ≥ 1}` equals `freqT α`. -/
theorem ae_tendsto_tSeq_zero_freqT {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) :
    ∀ᵐ x ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      Tendsto (fun n : ℕ =>
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if tSeq α x i = 0 then (1 : ℝ) else 0)
        atTop (𝓝 (freqT α)) :=
  (ae_tendsto_freqT hα).mono fun x hx => hx.congr fun n => birkhoff_T_eq_tSeq α x n

end Papers.arxiv_2301_08623
