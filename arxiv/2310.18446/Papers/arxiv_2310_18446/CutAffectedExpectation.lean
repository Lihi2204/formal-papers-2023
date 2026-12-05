module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Xu, Hu Ding, "A Novel Skip
   Orthogonal List for Dynamic Optimal Transport Problem", arXiv:2310.18446 (v1),
   https://arxiv.org/abs/2310.18446, DOI: https://doi.org/10.1609/aaai.v38i18.30073. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18446.CutAffectedLayers

/-!
# Linear Expected Bounds for Diagonal and Off-Diagonal Cut-Affected Nodes

Formalization of the corrected expectation bounds for `diagCutAffected` (`≤ 2*(1+p)/(p*(1-p))*n`)
and `offDiagCutAffected` (`≤ (1+p)/(p*(1-p))*(n+m)`) under `canonicalSkipMeasure`, together with the
concrete discrepancy witness `diagCut_paper_bound_counterexample` (`n = 10`, `p = 1/10`) showing
why the `p ↔ 1 - p` swap in `appendix.tex:261, 295` underestimates the true diagonal expectation.

## Main declarations

- `Papers.arxiv_2310_18446.expected_diagCutAffected_le`
- `Papers.arxiv_2310_18446.diagCut_paper_bound_counterexample`
- `Papers.arxiv_2310_18446.expected_offDiagCutAffected_le`

## Source correspondence

- `appendix.tex` (`arXiv:2310.18446v1`, Appendix B.1, lines
  247–317): corrected `O(n)` and `O(n + m)` expected cut-affected node bounds for `C₁₁, C₂₂` and
  `C₁₂, C₂₁`.

## Formalization Notes

See `README.md#formalization-notes` and `diagCut_paper_bound_counterexample` for the `p` vs.
`1 - p` probability swap in the level-`0` run-length term of `appendix.tex:261, 295, 311`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_18446

open Finset Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

section CutAffectedExpectations

private lemma erase_const_false_eq_filter_nonempty (n : ℕ) :
    Finset.univ.erase (fun _ : Fin n ↦ false) = Finset.univ.filter fun b : Fin n → Bool ↦
      (Finset.univ.filter fun i : Fin n ↦ b i = true).Nonempty := by
  classical
  ext b; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
    Finset.filter_nonempty_iff, true_and, ne_eq, funext_iff]
  exact ⟨fun h ↦ by
      by_contra hall; push Not at hall
      exact h fun i ↦ Bool.eq_false_iff.mpr (hall i),
    fun ⟨i, hi⟩ hall ↦ by simp [hall i] at hi⟩

private lemma sum_bool_diagCutLayer (m : ℕ) (p : ℝ) :
    ∑ b : Fin (m + 1) → Bool,
        (∏ i : Fin (m + 1), if b i then p else 1 - p) * (diagCutLayer b : ℝ) =
      (1 - p) ^ (m + 1) * (2 * ((m + 1 : ℕ) : ℝ) - 1) +
      ∑ k ∈ Finset.Icc 1 (m + 1), (1 - p) ^ (k - 1) * p *
        (((m + 1 : ℕ) : ℝ) ^ 2 - (((m + 1 - k : ℕ) : ℝ)) ^ 2) := by
  let b₀ : Fin (m + 1) → Bool := fun _ ↦ false
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]
  have hb₀ : (∏ i : Fin (m + 1), if b₀ i then p else 1 - p) * (diagCutLayer b₀ : ℝ) =
      (1 - p) ^ (m + 1) * (2 * ((m + 1 : ℕ) : ℝ) - 1) := by
    rw [diagCutLayer_of_empty (by omega) (by simp [b₀])]
    simp [b₀, Nat.cast_sub (by omega : 1 ≤ 2 * (m + 1))]
  rw [hb₀, erase_const_false_eq_filter_nonempty]; congr 1
  refine (Finset.sum_congr rfl fun b hb ↦ ?_).trans (sum_bool_nonempty_max_weight m p
    (fun k ↦ ((m + 1 : ℕ) : ℝ) ^ 2 - (((m + 1 - k : ℕ) : ℝ)) ^ 2))
  have hne := (Finset.mem_filter.mp hb).2
  rw [diagCutLayer_of_nonempty hne, dite_eq_left hne]
  have hle := le_of_lt ((Finset.univ.filter fun i : Fin (m + 1) ↦ b i = true).max' hne).isLt
  rw [show m + 1 - (m + 1 - ((Finset.univ.filter fun i : Fin (m + 1) ↦ b i = true).max' hne).1) =
    ((Finset.univ.filter fun i : Fin (m + 1) ↦ b i = true).max' hne).1 by omega,
    Nat.cast_sub (Nat.pow_le_pow_left hle 2)]; push_cast; ring

private lemma diagCutAffected_congr {n₁ n₂ : ℕ} (hn : n₁ = n₂) (ω₁ : Fin n₁ → ℕ)
    (ω₂ : Fin n₂ → ℕ) (hω : ∀ i : Fin n₁, ω₁ i = ω₂ ⟨i.1, hn ▸ i.isLt⟩) :
    diagCutAffected n₁ ω₁ = diagCutAffected n₂ ω₂ := by subst hn; congr 1; exact funext hω

private lemma offDiagCutAffected_congr {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (ω₁ : Fin a₁ → ℕ) (ω₁' : Fin a₂ → ℕ) (ω₂ : Fin b₁ → ℕ) (ω₂' : Fin b₂ → ℕ)
    (h1 : ∀ i : Fin a₁, ω₁ i = ω₁' ⟨i.1, ha ▸ i.isLt⟩)
    (h2 : ∀ j : Fin b₁, ω₂ j = ω₂' ⟨j.1, hb ▸ j.isLt⟩) :
    offDiagCutAffected a₁ b₁ ω₁ ω₂ = offDiagCutAffected a₂ b₂ ω₁' ω₂' := by
  subst ha hb; congr 1 <;> exact funext ‹_›

private lemma orderEmbOfFin_congr {α : Type*} [LinearOrder α] {S₁ S₂ : Finset α}
    (hS : S₁ = S₂) (j : Fin #S₁) :
    S₁.orderEmbOfFin rfl j = S₂.orderEmbOfFin rfl ⟨j.1, hS ▸ j.isLt⟩ := by subst hS; rfl

private lemma filter_ite_add_one {n : ℕ} (b : Fin n → Bool) (η : Fin n → ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ 1 ≤ if b i then η i + 1 else 0) =
      Finset.univ.filter fun i : Fin n ↦ b i = true := by
  ext i; cases hbi : b i <;> simp [hbi]

private lemma decide_ite_add_one {n : ℕ} (b : Fin n → Bool) (η : Fin n → ℕ) :
    (fun i : Fin n ↦ decide (1 ≤ if b i then η i + 1 else 0)) = b :=
  funext fun i ↦ by cases hbi : b i <;> simp

/-- Sharp linear complexity bound for diagonal cut-affected nodes under `canonicalSkipMeasure`:
`𝔼[diagCutAffected n] ≤ 2 * (1 + p) / (p * (1 - p)) * n`. -/
theorem expected_diagCutAffected_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (n : ℕ) :
    ∫ ω : Fin n → ℕ, (diagCutAffected n ω : ℝ) ∂canonicalSkipMeasure (Fin n) p ≤
      2 * (1 + p) / (p * (1 - p)) * (n : ℝ) := by
  let E (k : ℕ) : ℝ := ∫ ω : Fin k → ℕ, (diagCutAffected k ω : ℝ) ∂canonicalSkipMeasure (Fin k) p
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  refine diag_rec_bound (sub_nonneg.mpr hp₁.le) (sub_lt_self 1 hp₀) hp₀.le hp₁
    (by exact (show 2 + 2 / (1 - (1 - p)) = (2 * (1 + p) / (p * (1 - p))) * (1 - p) by
          field_simp [hp₀.ne', h1p.ne']; ring).le)
    E (by simp [E]) (fun m ↦ ?_) n
  have hstep := integral_canonicalSkipMeasure_step (Fin (m + 1)) hp₀ hp₁
    (integrable_diagCutAffected (m + 1) hp₀ hp₁)
  have hterm : ∀ b : Fin (m + 1) → Bool,
      (∫ η : Fin (m + 1) → ℕ,
        (diagCutAffected (m + 1) (fun i ↦ if b i then η i + 1 else 0) : ℝ)
        ∂canonicalSkipMeasure (Fin (m + 1)) p) ≤
      (diagCutLayer b : ℝ) + E #(Finset.univ.filter fun i : Fin (m + 1) ↦ b i = true) := fun b ↦ by
    let S := Finset.univ.filter fun i : Fin (m + 1) ↦ b i = true
    have hfun : ∀ η : Fin (m + 1) → ℕ,
        (diagCutAffected (m + 1) (fun i ↦ if b i then η i + 1 else 0) : ℝ) ≤
        (diagCutLayer b : ℝ) + (diagCutAffected (#S) (η ∘ S.orderEmbOfFin rfl) : ℝ) := fun η ↦ by
      have hS_eq : (Finset.univ.filter fun i : Fin (m + 1) ↦
          1 ≤ if b i then η i + 1 else 0) = S := filter_ite_add_one b η
      by_cases hS : S.Nonempty
      · have hc := congrArg Finset.card hS_eq
        rw [diagCutAffected_succ_of_nonempty (hS_eq ▸ hS), decide_ite_add_one, Nat.cast_add]
        refine le_of_eq (congrArg (fun k : ℕ ↦ (diagCutLayer b : ℝ) + (k : ℝ))
          (diagCutAffected_congr hc _ _ fun j ↦ ?_))
        have hj := (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨j.1, hc ▸ j.isLt⟩)).2
        simp only [Function.comp_apply, orderEmbOfFin_congr hS_eq j, hj, ↓reduceIte,
          Nat.add_sub_cancel]
      · rw [diagCutAffected_succ_of_empty (hS_eq ▸ hS), diagCutLayer_of_empty (by omega) hS]
        exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hrhs_int : Integrable (fun η : Fin (m + 1) → ℕ ↦
        (diagCutLayer b : ℝ) + (diagCutAffected (#S) (η ∘ S.orderEmbOfFin rfl) : ℝ))
        (canonicalSkipMeasure (Fin (m + 1)) p) :=
      (integrable_const _).add (integrable_comp_of_inj (S.orderEmbOfFin rfl).injective
        (integrable_diagCutAffected (#S) hp₀ hp₁))
    refine (MeasureTheory.integral_mono
      (hrhs_int.mono' (Measurable.aestronglyMeasurable Measurable.of_discrete)
        (ae_of_all _ fun η ↦ by rw [Real.norm_natCast]; exact hfun η))
      hrhs_int hfun).trans_eq ?_
    rw [MeasureTheory.integral_add (integrable_const _)
      (integrable_comp_of_inj (S.orderEmbOfFin rfl).injective
        (integrable_diagCutAffected (#S) hp₀ hp₁)),
      MeasureTheory.integral_const, probReal_univ, one_smul,
      integral_comp_of_inj (S.orderEmbOfFin rfl).injective p (fun ζ ↦ (diagCutAffected (#S) ζ : ℝ))]
  have hw : ∀ b : Fin (m + 1) → Bool, 0 ≤ ∏ i : Fin (m + 1), if b i then p else 1 - p := fun _ ↦
    Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith
  have hsum_le := hstep ▸ Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hterm b) (hw b)
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum_le
  have hrec := sum_bool_prod_card (m + 1) p E
  rw [sum_fin_succ_split, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
    one_mul, mul_one] at hrec
  rw [sum_bool_diagCutLayer m p, hrec] at hsum_le; simp_rw [sub_sub_cancel 1 p]; linarith

/-- Counterexample (`n = 10`, `p = 1/10`) showing `appendix.tex:300`'s constant
`(4 - 2*p)/(1 - p)^2` underestimates the true expectation under `canonicalSkipMeasure`. -/
theorem diagCut_paper_bound_counterexample :
    (4 - 2 * ((1 : ℝ) / 10)) / (1 - (1 : ℝ) / 10) ^ 2 * 10 <
      ∫ ω : Fin 10 → ℕ, (diagCutAffected 10 ω : ℝ)
        ∂canonicalSkipMeasure (Fin 10) ((1 : ℝ) / 10) := by
  have hp₀ : (0 : ℝ) < 1 / 10 := by norm_num
  have hp₁ : (1 : ℝ) / 10 < 1 := by norm_num
  have hpt : ∀ ω : Fin 10 → ℕ,
      (diagCutLayer (fun i : Fin 10 ↦ decide (1 ≤ ω i)) : ℝ) ≤ (diagCutAffected 10 ω : ℝ) := by
    intro ω; exact_mod_cast (by
      let S := Finset.univ.filter fun i : Fin 10 ↦ 1 ≤ ω i
      by_cases hS : S.Nonempty
      · rw [diagCutAffected_succ_of_nonempty hS]; exact Nat.le_add_right _ _
      · rw [diagCutAffected_succ_of_empty hS,
          diagCutLayer_of_empty (by omega) (by simpa [S] using hS)])
  have hint_l : Integrable (fun ω : Fin 10 → ℕ ↦
      (diagCutLayer (fun i : Fin 10 ↦ decide (1 ≤ ω i)) : ℝ))
      (canonicalSkipMeasure (Fin 10) ((1 : ℝ) / 10)) :=
    (integrable_diagCutAffected 10 hp₀ hp₁).mono'
      (Measurable.aestronglyMeasurable Measurable.of_discrete)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_natCast]; exact hpt ω)
  have hmono := MeasureTheory.integral_mono hint_l (integrable_diagCutAffected 10 hp₀ hp₁) hpt
  have hstep := integral_canonicalSkipMeasure_step (Fin 10) hp₀ hp₁ hint_l
  have hconst : ∀ b : Fin 10 → Bool,
      (∫ η : Fin 10 → ℕ,
        (diagCutLayer (fun i : Fin 10 ↦ decide (1 ≤ if b i then η i + 1 else 0)) : ℝ)
        ∂canonicalSkipMeasure (Fin 10) ((1 : ℝ) / 10)) = (diagCutLayer b : ℝ) := fun b ↦ by
    simp_rw [decide_ite_add_one]; rw [MeasureTheory.integral_const, probReal_univ, one_smul]
  simp_rw [hconst] at hstep; rw [hstep, sum_bool_diagCutLayer 9 ((1 : ℝ) / 10)] at hmono
  have hnum : (4 - 2 * ((1 : ℝ) / 10)) / (1 - (1 : ℝ) / 10) ^ 2 * 10 <
      (1 - (1 : ℝ) / 10) ^ (9 + 1) * (2 * ((9 + 1 : ℕ) : ℝ) - 1) +
      ∑ k ∈ Finset.Icc 1 (9 + 1), (1 - (1 : ℝ) / 10) ^ (k - 1) * ((1 : ℝ) / 10) *
        (((9 + 1 : ℕ) : ℝ) ^ 2 - (((9 + 1 - k : ℕ) : ℝ)) ^ 2) := by
    rw [show Finset.Icc 1 (9 + 1) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]; norm_num
  exact hnum.trans_le hmono

private lemma sum_bool_offDiagCutLayer_le (a b : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∑ b₁ : Fin (a + 1) → Bool, ∑ b₂ : Fin (b + 1) → Bool,
      (∏ i : Fin (a + 1), if b₁ i then p else 1 - p) *
        (∏ j : Fin (b + 1), if b₂ j then p else 1 - p) * (offDiagCutLayer b₁ b₂ : ℝ) ≤
      (1 + 1 / p) * (((a + 1 : ℕ) : ℝ) + (b + 1 : ℕ)) := by
  let run {m : ℕ} (u : Fin (m + 1) → Bool) : ℕ :=
    if h : (Finset.univ.filter fun i : Fin (m + 1) ↦ u i = true).Nonempty then
      (m + 1) - ((Finset.univ.filter fun i : Fin (m + 1) ↦ u i = true).max' h).1 else 0
  have hrun_sum : ∀ (m : ℕ), ∑ u : Fin (m + 1) → Bool,
      (∏ i : Fin (m + 1), if u i then p else 1 - p) * (run u : ℝ) ≤ 1 / p := fun m ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin (m + 1) ↦ false))]
    have hz : (∏ i : Fin (m + 1), if (fun _ : Fin (m + 1) ↦ false) i then p else 1 - p) *
        (run (fun _ : Fin (m + 1) ↦ false) : ℝ) = 0 := by simp [run]
    rw [hz, zero_add, erase_const_false_eq_filter_nonempty,
      sum_bool_nonempty_max_weight m p (fun k ↦ (k : ℝ))]
    have hs := sum_geom_run_mul_le (m + 1) (sub_nonneg.mpr hp₁.le) (sub_lt_self 1 hp₀)
    rwa [show 1 - (1 - p) = p by ring] at hs
  have hpt : ∀ (b₁ : Fin (a + 1) → Bool) (b₂ : Fin (b + 1) → Bool),
      (offDiagCutLayer b₁ b₂ : ℝ) ≤
        ((a + 1 : ℕ) : ℝ) + (b + 1 : ℕ) + ((b + 1 : ℕ) : ℝ) * (run b₁ : ℝ) +
          ((a + 1 : ℕ) : ℝ) * (run b₂ : ℝ) := fun b₁ b₂ ↦ by
    exact_mod_cast (by
      let S₁ := Finset.univ.filter fun i : Fin (a + 1) ↦ b₁ i = true
      let S₂ := Finset.univ.filter fun j : Fin (b + 1) ↦ b₂ j = true
      dsimp only [run]
      by_cases h₁ : S₁.Nonempty <;> by_cases h₂ : S₂.Nonempty
      · rw [offDiagCutLayer_of_nonempty (by omega) (by omega) h₁ h₂, dite_eq_left h₁,
          dite_eq_left h₂]
        have hle1 := le_of_lt (S₁.max' h₁).isLt; have hle2 := le_of_lt (S₂.max' h₂).isLt
        nlinarith [Nat.sub_add_cancel (Nat.mul_le_mul hle1 hle2), Nat.sub_add_cancel hle1,
          Nat.sub_add_cancel hle2]
      · rw [offDiagCutLayer_of_empty_right (by omega) (by omega) h₁ h₂]; omega
      · rw [offDiagCutLayer_of_empty_left (by omega) (by omega) _ h₁]; omega
      · rw [offDiagCutLayer_of_empty_left (by omega) (by omega) _ h₁]; omega :
      offDiagCutLayer b₁ b₂ ≤ (a + 1) + (b + 1) + (b + 1) * run b₁ + (a + 1) * run b₂)
  have hw : ∀ {m} (u : Fin m → Bool), 0 ≤ ∏ i : Fin m, if u i then p else 1 - p := fun _ ↦
    Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith
  refine (Finset.sum_le_sum fun b₁ _ ↦ Finset.sum_le_sum fun b₂ _ ↦
    mul_le_mul_of_nonneg_left (hpt b₁ b₂) (mul_nonneg (hw b₁) (hw b₂))).trans ?_
  let W₁ (x : Fin (a + 1) → Bool) : ℝ := ∏ i : Fin (a + 1), if x i then p else 1 - p
  let W₂ (y : Fin (b + 1) → Bool) : ℝ := ∏ j : Fin (b + 1), if y j then p else 1 - p
  have hW₁ : ∑ x : Fin (a + 1) → Bool, W₁ x = 1 := prod_bool_all_eq_one (a + 1) p
  have hW₂ : ∑ y : Fin (b + 1) → Bool, W₂ y = 1 := prod_bool_all_eq_one (b + 1) p
  have hpt_W : ∀ x y, W₁ x * W₂ y * (((a + 1 : ℕ) : ℝ) + (b + 1 : ℕ) +
      ((b + 1 : ℕ) : ℝ) * (run x : ℝ) + ((a + 1 : ℕ) : ℝ) * (run y : ℝ)) =
      W₁ x * W₂ y * (((a + 1 : ℕ) : ℝ) + (b + 1 : ℕ)) +
      W₁ x * W₂ y * (((b + 1 : ℕ) : ℝ) * (run x : ℝ)) +
      W₁ x * W₂ y * (((a + 1 : ℕ) : ℝ) * (run y : ℝ)) := fun x y ↦ by ring
  change ∑ x, ∑ y, W₁ x * W₂ y * (((a + 1 : ℕ) : ℝ) + (b + 1 : ℕ) +
      ((b + 1 : ℕ) : ℝ) * (run x : ℝ) + ((a + 1 : ℕ) : ℝ) * (run y : ℝ)) ≤ _
  simp_rw [hpt_W, Finset.sum_add_distrib]
  have hs1 : ∑ x, ∑ y, W₁ x * W₂ y * (((a + 1 : ℕ) : ℝ) + (b + 1 : ℕ)) =
      ((a + 1 : ℕ) : ℝ) + (b + 1 : ℕ) := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hW₂, mul_one]; rw [hW₁, one_mul]
  have hs2 : ∑ x, ∑ y, W₁ x * W₂ y * (((b + 1 : ℕ) : ℝ) * (run x : ℝ)) ≤
      ((b + 1 : ℕ) : ℝ) * (1 / p) := by
    have hrw : ∀ x y, W₁ x * W₂ y * (((b + 1 : ℕ) : ℝ) * (run x : ℝ)) =
        ((b + 1 : ℕ) : ℝ) * (W₁ x * (run x : ℝ) * W₂ y) := fun _ _ ↦ by ring
    simp_rw [hrw, ← Finset.mul_sum, hW₂, mul_one]
    exact mul_le_mul_of_nonneg_left (hrun_sum a) (Nat.cast_nonneg _)
  have hs3 : ∑ x, ∑ y, W₁ x * W₂ y * (((a + 1 : ℕ) : ℝ) * (run y : ℝ)) ≤
      ((a + 1 : ℕ) : ℝ) * (1 / p) := by
    have hrw : ∀ x y, W₁ x * W₂ y * (((a + 1 : ℕ) : ℝ) * (run y : ℝ)) =
        ((a + 1 : ℕ) : ℝ) * (W₁ x * (W₂ y * (run y : ℝ))) := fun _ _ ↦ by ring
    simp_rw [hrw, ← Finset.mul_sum]
    rw [← Finset.sum_mul, hW₁, one_mul]
    exact mul_le_mul_of_nonneg_left (hrun_sum b) (Nat.cast_nonneg _)
  linarith [show (((a + 1 : ℕ) : ℝ) + (b + 1 : ℕ)) + ((b + 1 : ℕ) : ℝ) * (1 / p) +
    ((a + 1 : ℕ) : ℝ) * (1 / p) = (1 + 1 / p) * (((a + 1 : ℕ) : ℝ) + (b + 1 : ℕ)) by ring]

/-- Sharp linear complexity bound for off-diagonal cut-affected nodes under `canonicalSkipMeasure`:
`𝔼[offDiagCutAffected n m] ≤ (1 + p) / (p * (1 - p)) * (n + m)`. -/
theorem expected_offDiagCutAffected_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (n m : ℕ) :
    ∫ ω : Fin n ⊕ Fin m → ℕ, (offDiagCutAffected n m (ω ∘ Sum.inl) (ω ∘ Sum.inr) : ℝ)
        ∂canonicalSkipMeasure (Fin n ⊕ Fin m) p ≤
      (1 + p) / (p * (1 - p)) * ((n : ℝ) + m) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  let E (u v : ℕ) : ℝ := ∫ ω : Fin u ⊕ Fin v → ℕ,
    (offDiagCutAffected u v (ω ∘ Sum.inl) (ω ∘ Sum.inr) : ℝ) ∂canonicalSkipMeasure (Fin u ⊕ Fin v) p
  refine offDiag_rec_bound (L := 1 + 1 / p) hp₀.le hp₁ (by positivity)
    (by exact (show 1 + 1 / p = ((1 + p) / (p * (1 - p))) * (1 - p) by
          field_simp [hp₀.ne', h1p.ne']; ring).le)
    E (fun _ _ h0 ↦ by simp [E, offDiagCutAffected_eq_zero _ _ h0])
    (fun u v hu hv ↦ ?_) n m
  rcases Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero hu) with ⟨a, rfl⟩
  rcases Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero hv) with ⟨b, rfl⟩
  let pairB := (Equiv.sumArrowEquivProdArrow (Fin (a + 1)) (Fin (b + 1)) Bool).symm
  have hstep := integral_canonicalSkipMeasure_step (Fin (a + 1) ⊕ Fin (b + 1)) hp₀ hp₁
    (integrable_offDiagCutAffected (a + 1) (b + 1) hp₀ hp₁)
  rw [← pairB.sum_comp, Fintype.sum_prod_type] at hstep
  have hterm : ∀ (b₁ : Fin (a + 1) → Bool) (b₂ : Fin (b + 1) → Bool),
      (∏ s : Fin (a + 1) ⊕ Fin (b + 1), if pairB (b₁, b₂) s then p else 1 - p) *
      (∫ η : Fin (a + 1) ⊕ Fin (b + 1) → ℕ,
        (offDiagCutAffected (a + 1) (b + 1)
          ((fun s ↦ if pairB (b₁, b₂) s then η s + 1 else 0) ∘ Sum.inl)
          ((fun s ↦ if pairB (b₁, b₂) s then η s + 1 else 0) ∘ Sum.inr) : ℝ)
        ∂canonicalSkipMeasure (Fin (a + 1) ⊕ Fin (b + 1)) p) =
      (∏ i : Fin (a + 1), if b₁ i then p else 1 - p) *
        (∏ j : Fin (b + 1), if b₂ j then p else 1 - p) *
        ((offDiagCutLayer b₁ b₂ : ℝ) +
          E #(Finset.univ.filter fun i : Fin (a + 1) ↦ b₁ i = true)
            #(Finset.univ.filter fun j : Fin (b + 1) ↦ b₂ j = true)) := by
    intro b₁ b₂; rw [Fintype.prod_sum_type]; congr 1
    let S₁ := Finset.univ.filter fun i : Fin (a + 1) ↦ b₁ i = true
    let S₂ := Finset.univ.filter fun j : Fin (b + 1) ↦ b₂ j = true
    let φ : Fin #S₁ ⊕ Fin #S₂ → Fin (a + 1) ⊕ Fin (b + 1) :=
      Sum.map (S₁.orderEmbOfFin rfl) (S₂.orderEmbOfFin rfl)
    have hφ : Function.Injective φ :=
      (S₁.orderEmbOfFin rfl).injective.sumMap (S₂.orderEmbOfFin rfl).injective
    have hfun : ∀ η : Fin (a + 1) ⊕ Fin (b + 1) → ℕ,
        (offDiagCutAffected (a + 1) (b + 1)
          ((fun s ↦ if pairB (b₁, b₂) s then η s + 1 else 0) ∘ Sum.inl)
          ((fun s ↦ if pairB (b₁, b₂) s then η s + 1 else 0) ∘ Sum.inr) : ℝ) =
        (offDiagCutLayer b₁ b₂ : ℝ) +
          (offDiagCutAffected (#S₁) (#S₂) ((η ∘ φ) ∘ Sum.inl) ((η ∘ φ) ∘ Sum.inr) : ℝ) := by
      intro η; change (offDiagCutAffected (a + 1) (b + 1)
        (fun i ↦ if b₁ i then η (Sum.inl i) + 1 else 0)
        (fun j ↦ if b₂ j then η (Sum.inr j) + 1 else 0) : ℝ) = _
      have hS₁ : (Finset.univ.filter fun i : Fin (a + 1) ↦
          1 ≤ if b₁ i then η (Sum.inl i) + 1 else 0) = S₁ := filter_ite_add_one b₁ (η ∘ Sum.inl)
      have hS₂ : (Finset.univ.filter fun j : Fin (b + 1) ↦
          1 ≤ if b₂ j then η (Sum.inr j) + 1 else 0) = S₂ := filter_ite_add_one b₂ (η ∘ Sum.inr)
      by_cases h₁ : S₁.Nonempty
      · by_cases h₂ : S₂.Nonempty
        · have hc₁ := congrArg Finset.card hS₁; have hc₂ := congrArg Finset.card hS₂
          rw [offDiagCutAffected_succ_succ_of_nonempty (hS₁ ▸ h₁) (hS₂ ▸ h₂),
            decide_ite_add_one, decide_ite_add_one, Nat.cast_add]; congr 2
          refine offDiagCutAffected_congr hc₁ hc₂ _ _ _ _ (fun i ↦ ?_) (fun j ↦ ?_)
          · have hi := (Finset.mem_filter.mp (S₁.orderEmbOfFin_mem rfl ⟨i.1, hc₁ ▸ i.isLt⟩)).2
            dsimp only [φ, Function.comp_apply, Sum.map_inl]
            simp only [orderEmbOfFin_congr hS₁ i, hi, ↓reduceIte, Nat.add_sub_cancel]
          · have hj := (Finset.mem_filter.mp (S₂.orderEmbOfFin_mem rfl ⟨j.1, hc₂ ▸ j.isLt⟩)).2
            dsimp only [φ, Function.comp_apply, Sum.map_inr]
            simp only [orderEmbOfFin_congr hS₂ j, hj, ↓reduceIte, Nat.add_sub_cancel]
        · rw [offDiagCutAffected_succ_succ_of_empty_right _ (hS₁ ▸ h₁) (hS₂ ▸ h₂),
            offDiagCutLayer_of_empty_right (by omega) (by omega) h₁ h₂,
            offDiagCutAffected_eq_zero _ _ (Or.inr (Finset.card_eq_zero.mpr
              (Finset.not_nonempty_iff_eq_empty.mp h₂))), Nat.cast_zero, add_zero]
      · rw [offDiagCutAffected_succ_succ_of_empty_left _ (hS₁ ▸ h₁),
          offDiagCutLayer_of_empty_left (by omega) (by omega) _ h₁,
          offDiagCutAffected_eq_zero _ _ (Or.inl (Finset.card_eq_zero.mpr
            (Finset.not_nonempty_iff_eq_empty.mp h₁))), Nat.cast_zero, add_zero]
    simp_rw [hfun]
    rw [MeasureTheory.integral_add (integrable_const _)
      (integrable_comp_of_inj hφ (integrable_offDiagCutAffected (#S₁) (#S₂) hp₀ hp₁)),
      MeasureTheory.integral_const, probReal_univ, one_smul,
      integral_comp_of_inj hφ p (fun ζ ↦ (offDiagCutAffected (#S₁) (#S₂)
        (ζ ∘ Sum.inl) (ζ ∘ Sum.inr) : ℝ))]
  simp_rw [hterm, mul_add, Finset.sum_add_distrib] at hstep
  have hrec2 : ∑ b₁ : Fin (a + 1) → Bool, ∑ b₂ : Fin (b + 1) → Bool,
      (∏ i : Fin (a + 1), if b₁ i then p else 1 - p) *
        (∏ j : Fin (b + 1), if b₂ j then p else 1 - p) *
        E #(Finset.univ.filter fun i : Fin (a + 1) ↦ b₁ i = true)
          #(Finset.univ.filter fun j : Fin (b + 1) ↦ b₂ j = true) =
      (∑ i : Fin (a + 2), ∑ j : Fin (b + 2), if i.1 = a + 1 ∧ j.1 = b + 1 then 0
        else ((a + 1).choose i.1 : ℝ) * ((b + 1).choose j.1 : ℝ) * p ^ (i.1 + j.1) *
          (1 - p) ^ (a + 1 + (b + 1) - i.1 - j.1) * E i.1 j.1) +
      p ^ (a + 1 + (b + 1)) * E (a + 1) (b + 1) := by
    have hin : ∀ b₁ : Fin (a + 1) → Bool, ∑ b₂ : Fin (b + 1) → Bool,
        (∏ i : Fin (a + 1), if b₁ i then p else 1 - p) *
          (∏ j : Fin (b + 1), if b₂ j then p else 1 - p) *
          E #(Finset.univ.filter fun i : Fin (a + 1) ↦ b₁ i = true)
            #(Finset.univ.filter fun j : Fin (b + 1) ↦ b₂ j = true) =
        (∏ i : Fin (a + 1), if b₁ i then p else 1 - p) *
          ∑ j : Fin (b + 2), ((b + 1).choose j.1 : ℝ) * p ^ j.1 * (1 - p) ^ (b + 1 - j.1) *
            E #(Finset.univ.filter fun i : Fin (a + 1) ↦ b₁ i = true) j.1 := fun b₁ ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
      refine (sum_bool_prod_card (b + 1) p _).trans ((Fin.sum_univ_eq_sum_range _ _).symm.trans
        (Finset.sum_congr rfl fun _ _ ↦ by ring))
    simp_rw [hin]; rw [Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum .., Finset.sum_comm]
    have hsplit : (∑ i : Fin (a + 2), ∑ j : Fin (b + 2), if i.1 = a + 1 ∧ j.1 = b + 1 then (0 : ℝ)
        else ((a + 1).choose i.1 : ℝ) * ((b + 1).choose j.1 : ℝ) * p ^ (i.1 + j.1) *
          (1 - p) ^ (a + 1 + (b + 1) - i.1 - j.1) * E i.1 j.1) +
        p ^ (a + 1 + (b + 1)) * E (a + 1) (b + 1) =
      ∑ j : Fin (b + 2), ∑ i : Fin (a + 2),
        ((a + 1).choose i.1 : ℝ) * ((b + 1).choose j.1 : ℝ) * p ^ (i.1 + j.1) *
          (1 - p) ^ (a + 1 + (b + 1) - i.1 - j.1) * E i.1 j.1 := by
      rw [← sum_fin_prod_last_indicator (a + 1) (b + 1)
        (p ^ (a + 1 + (b + 1)) * E (a + 1) (b + 1)), ← Finset.sum_add_distrib, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_distrib.symm.trans
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hi := Nat.lt_succ_iff.mp i.isLt; have hj := Nat.lt_succ_iff.mp j.isLt
      split_ifs with hij
      · simp [hij.1, hij.2, Nat.choose_self, pow_add]
      · rw [show a + 1 + (b + 1) - j.1 - i.1 = (a + 1 - j.1) + (b + 1 - i.1) by omega,
          pow_add, pow_add]; ring
    rw [hsplit]
    refine Finset.sum_congr rfl fun j _ ↦
      (sum_bool_prod_card (a + 1) p (fun k ↦ ((b + 1).choose j.1 : ℝ) * p ^ j.1 *
        (1 - p) ^ (b + 1 - j.1) * E k j.1)).trans
        ((Fin.sum_univ_eq_sum_range _ _).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_))
    have hi := Nat.lt_succ_iff.mp i.isLt; have hj := Nat.lt_succ_iff.mp j.isLt
    rw [show a + 1 + (b + 1) - i.1 - j.1 = (a + 1 - i.1) + (b + 1 - j.1) by omega,
      pow_add, pow_add]; ring
  change E (a + 1) (b + 1) = _ at hstep
  have hlay := sum_bool_offDiagCutLayer_le a b hp₀ hp₁
  rw [hrec2] at hstep; linarith

end CutAffectedExpectations

end Papers.arxiv_2310_18446
