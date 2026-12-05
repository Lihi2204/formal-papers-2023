module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Monteiro Paes, Ananda Theertha
   Suresh, Alex Beutel, Flavio P. Calmon, Ahmad Beirami, "Multi-Group Fairness Evaluation via
   Conditional Value-at-Risk Testing", arXiv:2312.03867 (v2), https://arxiv.org/abs/2312.03867,
   DOI: https://doi.org/10.1109/JSAIT.2024.3397741. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03867.Definitions
public import Papers.arxiv_2312_03867.MaxGapConverse

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Classical CVaR Bridge and `apx_cvar_fcvar` Analysis (`arXiv:2312.03867v2`)

Formalization of the v2 additions connecting CVaR multi-group fairness (`def:CVaRFairness`) to the
classical Rockafellar–Uryasev conditional tail expectation (`main.tex` lines 735–745, 781–794;
`theoretical.tex` lines 1384–1405).

## Main results

1. **Classical strict quantile & CVaR**: `IsStrictQuantile` and `classicalCVaR`, with API lemmas
   `isStrictQuantile_def`, `isStrictQuantile_iff`, `IsStrictQuantile.sum_ge_eq`,
   `IsStrictQuantile.sum_ge_pos`, `classicalCVaR_def`, and `classicalCVaR_apply`.
2. **Counterexamples refuting un-repaired `apx_cvar_fcvar` and `main.tex:786–788`**:
   - `erratum_apx_cvar_fcvar_uniform_beta_counterexample`: on uniform weights `w ≡ 1/4` with
     `α = 3/4` and injective `Δ`, `Qα = {0}` has weight `1 - α`, yet taking `β = 1 - α = 1/4`
     and strict `β`-quantile `qβ = 3/16` gives `classicalCVaR Δ w qβ = 19/48 ≠ 9/16 = F_CVaR_α`.
   - `erratum_apx_cvar_fcvar_counterexample`: on non-uniform weights `w = (1/5, 1/5, 3/10, 3/10)`
     with `α = 3/5` and injective `Δ`, the unique maximizer `Qα = {0, 1}` has weight `1 - α` yet
     is not a superlevel set, neither an `α`-quantile nor a `(1 - α)`-quantile exists, and
     `classicalCVaR` at `Qα.inf'`, `113/250`, and `221/500` all differ from `F_CVaR_α = 447/1000`.
3. **Sharp repaired bridge theorems**:
   - `cvarFairness_eq_classicalCVaR_of_superlevel`: whenever a maximizer `Q` of weight `1 - α` is
     a superlevel set `{g | q ≤ Δ g}`, `q` is a strict `α`-quantile and `classicalCVaR Δ w q =
     cvarFairness α w P group L`.
   - `cvarFairness_eq_classicalCVaR_uniform`: for uniform weights `w g = |𝒢|⁻¹` and injective `Δ`,
     any nonempty maximizer `Q` of weight `1 - α` is a superlevel set at `q = Q.inf' Δ`, yielding
     both `IsStrictQuantile Δ w α q` and `classicalCVaR Δ w q = cvarFairness α w P group L`.
-/

public section

namespace Papers.arxiv_2312_03867

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset

section ClassicalCVaRDefinitions

/-- Strict `α`-quantile predicate (`main.tex`, lines 735–739): `q` is an `α`-quantile of `W` under
group weights `w` when `∑_{q ≤ W g} w_g ≥ 1 - α` and `∑_{W g < q} w_g ≥ α`. -/
def IsStrictQuantile {G : Type*} [Fintype G] (W w : G → ℝ) (α q : ℝ) : Prop :=
  (1 - α ≤ ∑ g : G, if q ≤ W g then w g else 0) ∧
    (α ≤ ∑ g : G, if W g < q then w g else 0)

lemma isStrictQuantile_def {G : Type*} [Fintype G] (W w : G → ℝ) (α q : ℝ) :
    IsStrictQuantile W w α q =
      ((1 - α ≤ ∑ g : G, if q ≤ W g then w g else 0) ∧
        (α ≤ ∑ g : G, if W g < q then w g else 0)) := by rfl

@[simp]
lemma isStrictQuantile_iff {G : Type*} [Fintype G] {W w : G → ℝ} {α q : ℝ} :
    IsStrictQuantile W w α q ↔
      (1 - α ≤ ∑ g : G, if q ≤ W g then w g else 0) ∧
        (α ≤ ∑ g : G, if W g < q then w g else 0) := Iff.rfl

/-- Under `IsProbDist w`, any strict `α`-quantile `q` forces the upper-tail mass
`∑_{q ≤ W g} w_g` to equal `1 - α` exactly. -/
lemma IsStrictQuantile.sum_ge_eq {G : Type*} [Fintype G] {W w : G → ℝ} {α q : ℝ}
    (hq : IsStrictQuantile W w α q) (hw : IsProbDist w) :
    (∑ g : G, if q ≤ W g then w g else 0) = 1 - α := by
  have hsplit : (∑ g : G, if q ≤ W g then w g else 0) +
      (∑ g : G, if W g < q then w g else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hw.sum_eq_one]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hle : q ≤ W g
    · simp [hle, not_lt.mpr hle]
    · simp [hle, lt_of_not_ge hle]
  linarith [hq.1, hq.2]

/-- When `IsProbDist w` and `α < 1`, any strict `α`-quantile `q` has strictly positive upper-tail
weight `0 < ∑_{q ≤ W g} w_g`. -/
lemma IsStrictQuantile.sum_ge_pos {G : Type*} [Fintype G] {W w : G → ℝ} {α q : ℝ}
    (hq : IsStrictQuantile W w α q) (hw : IsProbDist w) (hα : α < 1) :
    0 < ∑ g : G, if q ≤ W g then w g else 0 := by
  rw [hq.sum_ge_eq hw]
  exact sub_pos.mpr hα

/-- Classical conditional tail expectation `𝔼_w[W | W ≥ q]` at threshold `q` (`eq:CVaROG`). -/
noncomputable def classicalCVaR {G : Type*} [Fintype G] (W w : G → ℝ) (q : ℝ) : ℝ :=
  (∑ g : G, if q ≤ W g then w g * W g else 0) /
    (∑ g : G, if q ≤ W g then w g else 0)

lemma classicalCVaR_def {G : Type*} [Fintype G] (W w : G → ℝ) :
    classicalCVaR W w = fun q ↦
      (∑ g : G, if q ≤ W g then w g * W g else 0) /
        (∑ g : G, if q ≤ W g then w g else 0) := by rfl

lemma classicalCVaR_apply {G : Type*} [Fintype G] (W w : G → ℝ) (q : ℝ) :
    classicalCVaR W w q =
      (∑ g : G, if q ≤ W g then w g * W g else 0) /
        (∑ g : G, if q ≤ W g then w g else 0) := by rfl

end ClassicalCVaRDefinitions

section Counterexamples

private lemma fin4_injective_of_lt {f : Fin 4 → ℝ} (a b c d : Fin 4)
    (hab : f a < f b) (hbc : f b < f c) (hcd : f c < f d)
    (hcov : ∀ g : Fin 4, g = a ∨ g = b ∨ g = c ∨ g = d) : Function.Injective f := by
  have hac : f a < f c := hab.trans hbc
  have had : f a < f d := hac.trans hcd
  have hbd : f b < f d := hbc.trans hcd
  intro x y hxy
  rcases hcov x with rfl | rfl | rfl | rfl <;> rcases hcov y with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd hxy hab.ne
  · exact absurd hxy hac.ne
  · exact absurd hxy had.ne
  · exact absurd hxy.symm hab.ne
  · rfl
  · exact absurd hxy hbc.ne
  · exact absurd hxy hbd.ne
  · exact absurd hxy.symm hac.ne
  · exact absurd hxy.symm hbc.ne
  · rfl
  · exact absurd hxy hcd.ne
  · exact absurd hxy.symm had.ne
  · exact absurd hxy.symm hbd.ne
  · exact absurd hxy.symm hcd.ne
  · rfl

/-- **Counterexample 1 (`theoretical.tex:1384–1405`)**: even for
uniform weights `w ≡ 1/4` and injective `Δ` with unique maximizer `Qα = {0}` of weight `1 - α`,
setting `β = 1 - α = 1/4` yields a strict `β`-quantile `qβ = 3/16` with
`classicalCVaR Δ w qβ = 19/48 ≠ 9/16 = cvarFairness α w P ...`. -/
theorem erratum_apx_cvar_fcvar_uniform_beta_counterexample :
    let G := Fin 4
    let w : G → ℝ := fun _ ↦ 1 / 4
    let α : ℝ := 3 / 4
    let Qα : Finset G := {0}
    let qβ : ℝ := 3 / 16
    ∃ P : PMF (AuditOutcome Unit G),
      let Δ := groupFairnessGap P AuditOutcome.group predIndicator w
      IsProbDist w ∧ (∀ g : G, 0 < w g) ∧
      Qα ∈ cvarFeasibleSubsets w α ∧ ∑ g ∈ Qα, w g = 1 - α ∧
      (∀ Q ∈ cvarFeasibleSubsets w α, Q ≠ Qα →
        ∑ g ∈ Q, w g * Δ g < ∑ g ∈ Qα, w g * Δ g) ∧
      Function.Injective Δ ∧
      IsStrictQuantile Δ w (1 - α) qβ ∧
      classicalCVaR Δ w qβ = 19 / 48 ∧
      cvarFairness α w P AuditOutcome.group predIndicator = 9 / 16 ∧
      classicalCVaR Δ w qβ ≠ cvarFairness α w P AuditOutcome.group predIndicator := by
  intro G w α Qα qβ
  let p : G → ℝ := ![1, 1 / 2, 1 / 4, 0]
  have hp0 : p 0 = 1 := rfl
  have hp1 : p 1 = 1 / 2 := rfl
  have hp2 : p 2 = 1 / 4 := rfl
  have hp3 : p 3 = 0 := rfl
  have hp : ∀ g : G, p g ∈ Set.Icc (0 : ℝ) 1 := fun g ↦ by
    fin_cases g
    · change p 0 ∈ Set.Icc (0 : ℝ) 1; rw [hp0]; exact ⟨by norm_num, by norm_num⟩
    · change p 1 ∈ Set.Icc (0 : ℝ) 1; rw [hp1]; exact ⟨by norm_num, by norm_num⟩
    · change p 2 ∈ Set.Icc (0 : ℝ) 1; rw [hp2]; exact ⟨by norm_num, by norm_num⟩
    · change p 3 ∈ Set.Icc (0 : ℝ) 1; rw [hp3]; exact ⟨by norm_num, by norm_num⟩
  let P := auditBinaryPMF () p hp
  refine ⟨P, ?_⟩
  dsimp only
  let Δ := groupFairnessGap P AuditOutcome.group predIndicator w
  have hq (g : G) : condGroupQoS P AuditOutcome.group predIndicator g = p g :=
    condGroupQoS_auditBinaryPMF () p hp g
  have hw_prob : IsProbDist w := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [w],
    by rw [Fin.sum_univ_four]; norm_num [w]⟩
  have havg : avgQualityOfService P AuditOutcome.group predIndicator w = 7 / 16 := by
    rw [avgQualityOfService_def, Fin.sum_univ_four]
    simp_rw [hq]
    rw [hp0, hp1, hp2, hp3]
    dsimp [w]
    norm_num
  have hΔ0 : Δ 0 = 9 / 16 := by dsimp [Δ]; rw [groupFairnessGap_def, havg, hq, hp0]; norm_num
  have hΔ1 : Δ 1 = 1 / 16 := by dsimp [Δ]; rw [groupFairnessGap_def, havg, hq, hp1]; norm_num
  have hΔ2 : Δ 2 = 3 / 16 := by dsimp [Δ]; rw [groupFairnessGap_def, havg, hq, hp2]; norm_num
  have hΔ3 : Δ 3 = 7 / 16 := by dsimp [Δ]; rw [groupFairnessGap_def, havg, hq, hp3]; norm_num
  have hQα_mem : Qα ∈ cvarFeasibleSubsets w α := by
    rw [mem_cvarFeasibleSubsets_iff, Finset.sum_singleton]; dsimp [w, α]; norm_num
  have hQα_mass : ∑ g ∈ Qα, w g = 1 - α := by
    rw [Finset.sum_singleton]; dsimp [w, α]; norm_num
  have hQα_strict : ∀ Q ∈ cvarFeasibleSubsets w α, Q ≠ Qα →
      ∑ g ∈ Q, w g * Δ g < ∑ g ∈ Qα, w g * Δ g := by
    intro Q hQ hne
    rw [mem_cvarFeasibleSubsets_iff] at hQ
    have hcard : Q.card ≤ 1 := by
      have hsum : ∑ _g ∈ Q, (1 / 4 : ℝ) ≤ 1 / 4 := by dsimp [w, α] at hQ; linarith
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      exact_mod_cast (by linarith : (Q.card : ℝ) ≤ 1)
    rcases Q.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
    · rw [Finset.sum_empty, Finset.sum_singleton, hΔ0]; dsimp [w]; norm_num
    · have hQ_eq : Q = {g} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hg, fun x hx ↦ Finset.card_le_one.mp hcard x hx g hg⟩
      subst hQ_eq
      have hg0 : g ≠ 0 := fun h ↦ hne (by subst h; rfl)
      fin_cases g
      · exact absurd rfl hg0
      · rw [Finset.sum_singleton, Finset.sum_singleton]
        change w 1 * Δ 1 < w 0 * Δ 0
        rw [hΔ1, hΔ0]; dsimp [w]; norm_num
      · rw [Finset.sum_singleton, Finset.sum_singleton]
        change w 2 * Δ 2 < w 0 * Δ 0
        rw [hΔ2, hΔ0]; dsimp [w]; norm_num
      · rw [Finset.sum_singleton, Finset.sum_singleton]
        change w 3 * Δ 3 < w 0 * Δ 0
        rw [hΔ3, hΔ0]; dsimp [w]; norm_num
  have hinj : Function.Injective Δ := fin4_injective_of_lt 1 2 3 0
    (by rw [hΔ1, hΔ2]; norm_num) (by rw [hΔ2, hΔ3]; norm_num) (by rw [hΔ3, hΔ0]; norm_num)
    (fun g ↦ by fin_cases g <;> simp)
  have hquant : IsStrictQuantile Δ w (1 - α) qβ := by
    rw [isStrictQuantile_iff, Fin.sum_univ_four, Fin.sum_univ_four, hΔ0, hΔ1, hΔ2, hΔ3]
    dsimp [w, α, qβ]
    norm_num
  have hcvar_cl : classicalCVaR Δ w qβ = 19 / 48 := by
    rw [classicalCVaR_apply, Fin.sum_univ_four, Fin.sum_univ_four, hΔ0, hΔ1, hΔ2, hΔ3]
    dsimp [w, qβ]
    norm_num
  have hcvar_f : cvarFairness α w P AuditOutcome.group predIndicator = 9 / 16 := by
    have hα : α < 1 := by dsimp [α]; norm_num
    rw [cvarFairness_eq_of_lt_one hα]
    have hsup : (cvarFeasibleSubsets w α).sup' (cvarFeasibleSubsets_nonempty w hα.le)
        (fun A ↦ ∑ g ∈ A, w g * Δ g) = ∑ g ∈ Qα, w g * Δ g := by
      refine le_antisymm (Finset.sup'_le _ _ fun Q hQ ↦ ?_)
        (Finset.le_sup' (fun A ↦ ∑ g ∈ A, w g * Δ g) hQα_mem)
      by_cases h : Q = Qα
      · rw [h]
      · exact (hQα_strict Q hQ h).le
    rw [hsup, Finset.sum_singleton, hΔ0]
    dsimp [w, α]
    norm_num
  exact ⟨hw_prob, fun _ ↦ by norm_num [w], hQα_mem, hQα_mass, hQα_strict, hinj, hquant,
    hcvar_cl, hcvar_f, by rw [hcvar_cl, hcvar_f]; norm_num⟩

/-- **Counterexample 2 (`theoretical.tex:1384–1405`, and
`main.tex:786–788`)**: for non-uniform weights `w = ![1/5, 1/5, 3/10, 3/10]` with `α = 3/5` and
injective `Δ`, `Qα = {0, 1}` has weight `1 - α` and strictly maximizes `∑_{g ∈ Q} w_g Δ(g)`, yet:
(a) `Qα` is not a superlevel set (`Δ 2 = 137/250 > 221/500 = Δ 0` with `2 ∉ Qα`);
(b) no strict `(1 - α)`-quantile exists;
(c) no strict `α`-quantile exists;
(d) `classicalCVaR Δ w (Qα.inf' hne Δ) = 429/875 ≠ 447/1000 = cvarFairness α w P ...`;
(e) `classicalCVaR` at `113/250` (`Δ 1`) and `221/500` (`Δ 0`) both differ from `cvarFairness`. -/
theorem erratum_apx_cvar_fcvar_counterexample :
    let G := Fin 4
    let w : G → ℝ := ![1 / 5, 1 / 5, 3 / 10, 3 / 10]
    let α : ℝ := 3 / 5
    let Qα : Finset G := {0, 1}
    let hne : Qα.Nonempty := Finset.insert_nonempty 0 {1}
    ∃ P : PMF (AuditOutcome Unit G),
      let Δ := groupFairnessGap P AuditOutcome.group predIndicator w
      IsProbDist w ∧ (∀ g : G, 0 < w g) ∧
      Qα ∈ cvarFeasibleSubsets w α ∧ ∑ g ∈ Qα, w g = 1 - α ∧
      (∀ Q ∈ cvarFeasibleSubsets w α, Q ≠ Qα →
        ∑ g ∈ Q, w g * Δ g < ∑ g ∈ Qα, w g * Δ g) ∧
      Function.Injective Δ ∧
      (¬ ∀ g : G, g ∈ Qα ↔ Qα.inf' hne Δ ≤ Δ g) ∧
      (¬ ∃ q : ℝ, IsStrictQuantile Δ w (1 - α) q) ∧
      (¬ ∃ q : ℝ, IsStrictQuantile Δ w α q) ∧
      (classicalCVaR Δ w (Qα.inf' hne Δ) = 429 / 875 ∧
        cvarFairness α w P AuditOutcome.group predIndicator = 447 / 1000 ∧
        classicalCVaR Δ w (Qα.inf' hne Δ) ≠
          cvarFairness α w P AuditOutcome.group predIndicator) ∧
      (classicalCVaR Δ w (113 / 250) ≠ cvarFairness α w P AuditOutcome.group predIndicator ∧
        classicalCVaR Δ w (221 / 500) ≠
          cvarFairness α w P AuditOutcome.group predIndicator) := by
  intro G w α Qα hne
  let p : G → ℝ := ![1 / 100, 0, 1, 1 / 2]
  have hp0 : p 0 = 1 / 100 := rfl
  have hp1 : p 1 = 0 := rfl
  have hp2 : p 2 = 1 := rfl
  have hp3 : p 3 = 1 / 2 := rfl
  have hp : ∀ g : G, p g ∈ Set.Icc (0 : ℝ) 1 := fun g ↦ by
    fin_cases g
    · change p 0 ∈ Set.Icc (0 : ℝ) 1; rw [hp0]; exact ⟨by norm_num, by norm_num⟩
    · change p 1 ∈ Set.Icc (0 : ℝ) 1; rw [hp1]; exact ⟨by norm_num, by norm_num⟩
    · change p 2 ∈ Set.Icc (0 : ℝ) 1; rw [hp2]; exact ⟨by norm_num, by norm_num⟩
    · change p 3 ∈ Set.Icc (0 : ℝ) 1; rw [hp3]; exact ⟨by norm_num, by norm_num⟩
  let P := auditBinaryPMF () p hp
  refine ⟨P, ?_⟩
  dsimp only
  let Δ := groupFairnessGap P AuditOutcome.group predIndicator w
  have hq (g : G) : condGroupQoS P AuditOutcome.group predIndicator g = p g :=
    condGroupQoS_auditBinaryPMF () p hp g
  have hw0 : w 0 = 1 / 5 := rfl
  have hw1 : w 1 = 1 / 5 := rfl
  have hw2 : w 2 = 3 / 10 := rfl
  have hw3 : w 3 = 3 / 10 := rfl
  have hw_pos : ∀ g : G, 0 < w g := fun g ↦ by
    fin_cases g
    · change 0 < w 0; rw [hw0]; norm_num
    · change 0 < w 1; rw [hw1]; norm_num
    · change 0 < w 2; rw [hw2]; norm_num
    · change 0 < w 3; rw [hw3]; norm_num
  have hw_prob : IsProbDist w := isProbDist_iff.mpr ⟨fun g ↦ (hw_pos g).le,
    by rw [Fin.sum_univ_four, hw0, hw1, hw2, hw3]; norm_num⟩
  have havg : avgQualityOfService P AuditOutcome.group predIndicator w = 113 / 250 := by
    rw [avgQualityOfService_def, Fin.sum_univ_four]
    simp_rw [hq]
    rw [hw0, hw1, hw2, hw3, hp0, hp1, hp2, hp3]
    norm_num
  have hΔ0 : Δ 0 = 221 / 500 := by dsimp [Δ]; rw [groupFairnessGap_def, havg, hq, hp0]; norm_num
  have hΔ1 : Δ 1 = 113 / 250 := by dsimp [Δ]; rw [groupFairnessGap_def, havg, hq, hp1]; norm_num
  have hΔ2 : Δ 2 = 137 / 250 := by dsimp [Δ]; rw [groupFairnessGap_def, havg, hq, hp2]; norm_num
  have hΔ3 : Δ 3 = 12 / 250 := by dsimp [Δ]; rw [groupFairnessGap_def, havg, hq, hp3]; norm_num
  have hQα_mass : ∑ g ∈ Qα, w g = 1 - α := by
    rw [Finset.sum_pair (by decide), hw0, hw1]; dsimp [α]; norm_num
  have hQα_mem : Qα ∈ cvarFeasibleSubsets w α := mem_cvarFeasibleSubsets_iff.mpr hQα_mass.le
  have hQα_obj : ∑ g ∈ Qα, w g * Δ g = 447 / 2500 := by
    rw [Finset.sum_pair (by decide), hw0, hw1, hΔ0, hΔ1]; norm_num
  have hQα_strict : ∀ Q ∈ cvarFeasibleSubsets w α, Q ≠ Qα →
      ∑ g ∈ Q, w g * Δ g < ∑ g ∈ Qα, w g * Δ g := by
    intro Q hQ hneQ
    rw [mem_cvarFeasibleSubsets_iff] at hQ
    have hw_nn (g : G) : 0 ≤ w g := hw_prob.nonneg g
    have hterm_nn (g : G) : 0 ≤ w g * Δ g :=
      mul_nonneg (hw_nn g) (groupFairnessGap_nonneg _ _ _ _ g)
    have hdisj (a b : G) (hab : a ≠ b) (ha : a ∈ Q) (hb : b ∈ Q) : w a + w b ≤ ∑ g ∈ Q, w g := by
      have hsub : ({a, b} : Finset G) ⊆ Q := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc w a + w b = ∑ g ∈ ({a, b} : Finset G), w g := by rw [Finset.sum_pair hab]
        _ ≤ ∑ g ∈ Q, w g := Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ ↦ hw_nn g
    by_cases h2 : (2 : G) ∈ Q
    · have h0 : (0 : G) ∉ Q := fun h0 ↦ by
        have := (hdisj 0 2 (by decide) h0 h2).trans hQ
        rw [hw0, hw2] at this; dsimp [α] at this; norm_num at this
      have h1 : (1 : G) ∉ Q := fun h1 ↦ by
        have := (hdisj 1 2 (by decide) h1 h2).trans hQ
        rw [hw1, hw2] at this; dsimp [α] at this; norm_num at this
      have h3 : (3 : G) ∉ Q := fun h3 ↦ by
        have := (hdisj 2 3 (by decide) h2 h3).trans hQ
        rw [hw2, hw3] at this; dsimp [α] at this; norm_num at this
      have hQ_eq : Q = {2} := by
        ext g; fin_cases g
        · exact iff_of_false h0 (by decide)
        · exact iff_of_false h1 (by decide)
        · exact iff_of_true h2 (by decide)
        · exact iff_of_false h3 (by decide)
      rw [hQ_eq, Finset.sum_singleton, hw2, hΔ2, hQα_obj]; norm_num
    · by_cases h3 : (3 : G) ∈ Q
      · have h0 : (0 : G) ∉ Q := fun h0 ↦ by
          have := (hdisj 0 3 (by decide) h0 h3).trans hQ
          rw [hw0, hw3] at this; dsimp [α] at this; norm_num at this
        have h1 : (1 : G) ∉ Q := fun h1 ↦ by
          have := (hdisj 1 3 (by decide) h1 h3).trans hQ
          rw [hw1, hw3] at this; dsimp [α] at this; norm_num at this
        have hQ_eq : Q = {3} := by
          ext g; fin_cases g
          · exact iff_of_false h0 (by decide)
          · exact iff_of_false h1 (by decide)
          · exact iff_of_false h2 (by decide)
          · exact iff_of_true h3 (by decide)
        rw [hQ_eq, Finset.sum_singleton, hw3, hΔ3, hQα_obj]; norm_num
      · have h01 : ¬ ((0 : G) ∈ Q ∧ (1 : G) ∈ Q) := fun ⟨h0, h1⟩ ↦ hneQ <| by
          ext g; fin_cases g
          · exact iff_of_true h0 (by decide)
          · exact iff_of_true h1 (by decide)
          · exact iff_of_false h2 (by decide)
          · exact iff_of_false h3 (by decide)
        rcases not_and_or.mp h01 with h0 | h1
        · have hsub : Q ⊆ {1} := fun g hg ↦ by
            fin_cases g
            · exact absurd hg h0
            · exact Finset.mem_singleton_self 1
            · exact absurd hg h2
            · exact absurd hg h3
          calc ∑ g ∈ Q, w g * Δ g
              ≤ ∑ g ∈ ({1} : Finset G), w g * Δ g :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ ↦ hterm_nn g
            _ < ∑ g ∈ Qα, w g * Δ g := by rw [Finset.sum_singleton, hw1, hΔ1, hQα_obj]; norm_num
        · have hsub : Q ⊆ {0} := fun g hg ↦ by
            fin_cases g
            · exact Finset.mem_singleton_self 0
            · exact absurd hg h1
            · exact absurd hg h2
            · exact absurd hg h3
          calc ∑ g ∈ Q, w g * Δ g
              ≤ ∑ g ∈ ({0} : Finset G), w g * Δ g :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ ↦ hterm_nn g
            _ < ∑ g ∈ Qα, w g * Δ g := by rw [Finset.sum_singleton, hw0, hΔ0, hQα_obj]; norm_num
  have hinj : Function.Injective Δ := fin4_injective_of_lt 3 0 1 2
    (by rw [hΔ3, hΔ0]; norm_num) (by rw [hΔ0, hΔ1]; norm_num) (by rw [hΔ1, hΔ2]; norm_num)
    (fun g ↦ by fin_cases g <;> simp)
  have hinf : Qα.inf' hne Δ = 221 / 500 := by
    refine le_antisymm ?_ (Finset.le_inf' hne Δ fun g hg ↦ ?_)
    · calc Qα.inf' hne Δ ≤ Δ 0 := Finset.inf'_le Δ (Finset.mem_insert_self 0 {1})
        _ = 221 / 500 := hΔ0
    · simp only [Qα, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · rw [hΔ0]
      · rw [hΔ1]; norm_num
  have h_no_superlevel : ¬ ∀ g : G, g ∈ Qα ↔ Qα.inf' hne Δ ≤ Δ g := by
    intro hall
    have h2mem : (2 : G) ∈ Qα := (hall 2).mpr (by rw [hinf, hΔ2]; norm_num)
    simp only [Qα, Finset.mem_insert, Finset.mem_singleton] at h2mem
    rcases h2mem with h | h <;> exact absurd h (by decide)
  have h_no_qsum : ∀ q : ℝ, (∑ g : G, if q ≤ Δ g then w g else 0) ≠ 2 / 5 ∧
      (∑ g : G, if q ≤ Δ g then w g else 0) ≠ 3 / 5 := by
    intro q
    rw [Fin.sum_univ_four, hw0, hw1, hw2, hw3, hΔ0, hΔ1, hΔ2, hΔ3]
    constructor <;> (split_ifs <;> linarith)
  have h_no_beta : ¬ ∃ q : ℝ, IsStrictQuantile Δ w (1 - α) q := by
    rintro ⟨q, hq_quant⟩
    have hsum := hq_quant.sum_ge_eq hw_prob
    dsimp [α] at hsum; norm_num at hsum
    exact (h_no_qsum q).2 hsum
  have h_no_alpha : ¬ ∃ q : ℝ, IsStrictQuantile Δ w α q := by
    rintro ⟨q, hq_quant⟩
    have hsum := hq_quant.sum_ge_eq hw_prob
    dsimp [α] at hsum; norm_num at hsum
    exact (h_no_qsum q).1 hsum
  have hcvar_221 : classicalCVaR Δ w (221 / 500) = 429 / 875 := by
    rw [classicalCVaR_apply, Fin.sum_univ_four, Fin.sum_univ_four,
      hw0, hw1, hw2, hw3, hΔ0, hΔ1, hΔ2, hΔ3]
    norm_num
  have hcvar_113 : classicalCVaR Δ w (113 / 250) = 637 / 1250 := by
    rw [classicalCVaR_apply, Fin.sum_univ_four, Fin.sum_univ_four,
      hw0, hw1, hw2, hw3, hΔ0, hΔ1, hΔ2, hΔ3]
    norm_num
  have hcvar_inf : classicalCVaR Δ w (Qα.inf' hne Δ) = 429 / 875 := by
    rw [hinf, hcvar_221]
  have hcvar_f : cvarFairness α w P AuditOutcome.group predIndicator = 447 / 1000 := by
    have hα : α < 1 := by dsimp [α]; norm_num
    rw [cvarFairness_eq_of_lt_one hα]
    have hsup : (cvarFeasibleSubsets w α).sup' (cvarFeasibleSubsets_nonempty w hα.le)
        (fun A ↦ ∑ g ∈ A, w g * Δ g) = ∑ g ∈ Qα, w g * Δ g := by
      refine le_antisymm (Finset.sup'_le _ _ fun Q hQ ↦ ?_)
        (Finset.le_sup' (fun A ↦ ∑ g ∈ A, w g * Δ g) hQα_mem)
      by_cases h : Q = Qα
      · rw [h]
      · exact (hQα_strict Q hQ h).le
    rw [hsup, hQα_obj]; dsimp [α]; norm_num
  exact ⟨hw_prob, hw_pos, hQα_mem, hQα_mass, hQα_strict, hinj,
    h_no_superlevel, h_no_beta, h_no_alpha,
    ⟨hcvar_inf, hcvar_f, by rw [hcvar_inf, hcvar_f]; norm_num⟩,
    ⟨by rw [hcvar_113, hcvar_f]; norm_num, by rw [hcvar_221, hcvar_f]; norm_num⟩⟩

end Counterexamples

section RepairedBridge

/-- **Repaired classical CVaR bridge (`apx_cvar_fcvar`, general weights)**: whenever an optimal
subset `Q ∈ cvarFeasibleSubsets w α` has total weight `∑_{g ∈ Q} w_g = 1 - α` and equals the
superlevel set `{g | q ≤ Δ(g)}` for some threshold `q : ℝ`, `q` is a strict `α`-quantile of `Δ`
under `w` and `classicalCVaR Δ w q = cvarFairness α w P group L`. -/
theorem cvarFairness_eq_classicalCVaR_of_superlevel {Z G : Type*} [Fintype Z] [Fintype G]
    {α : ℝ} (hα : α < 1) {w : G → ℝ} (hw : IsProbDist w) {P : PMF Z} {group : Z → G}
    {L : Z → ℝ} {Q : Finset G}
    (hQ_max : (cvarFeasibleSubsets w α).sup' (cvarFeasibleSubsets_nonempty w hα.le)
      (fun A ↦ ∑ g ∈ A, w g * groupFairnessGap P group L w g) =
      ∑ g ∈ Q, w g * groupFairnessGap P group L w g)
    (hQ_mass : ∑ g ∈ Q, w g = 1 - α)
    {q : ℝ} (hq_iff : ∀ g : G, g ∈ Q ↔ q ≤ groupFairnessGap P group L w g) :
    IsStrictQuantile (groupFairnessGap P group L w) w α q ∧
      classicalCVaR (groupFairnessGap P group L w) w q = cvarFairness α w P group L := by
  classical
  set Δ := groupFairnessGap P group L w
  have hsum_w : (∑ g : G, if q ≤ Δ g then w g else 0) = 1 - α := by
    calc (∑ g : G, if q ≤ Δ g then w g else 0)
        = ∑ g : G, if g ∈ Q then w g else 0 :=
          Finset.sum_congr rfl fun g _ ↦ if_congr (hq_iff g).symm rfl rfl
      _ = ∑ g ∈ Q, w g := by rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = 1 - α := hQ_mass
  have hsum_lt : (∑ g : G, if Δ g < q then w g else 0) = α := by
    have hsplit : (∑ g : G, if q ≤ Δ g then w g else 0) +
        (∑ g : G, if Δ g < q then w g else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hw.sum_eq_one]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      by_cases hle : q ≤ Δ g
      · simp [hle, not_lt.mpr hle]
      · simp [hle, lt_of_not_ge hle]
    linarith
  have hquant : IsStrictQuantile Δ w α q := ⟨hsum_w.ge, hsum_lt.ge⟩
  have hsum_obj : (∑ g : G, if q ≤ Δ g then w g * Δ g else 0) = ∑ g ∈ Q, w g * Δ g := by
    calc (∑ g : G, if q ≤ Δ g then w g * Δ g else 0)
        = ∑ g : G, if g ∈ Q then w g * Δ g else 0 :=
          Finset.sum_congr rfl fun g _ ↦ if_congr (hq_iff g).symm rfl rfl
      _ = ∑ g ∈ Q, w g * Δ g := by rw [Finset.sum_ite_mem, Finset.univ_inter]
  refine ⟨hquant, ?_⟩
  rw [classicalCVaR_apply, hsum_obj, hsum_w, cvarFairness_eq_of_lt_one hα, hQ_max, div_eq_inv_mul]

/-- **Repaired classical CVaR bridge (`apx_cvar_fcvar`, uniform weights)**: when group weights are
uniform (`w_g = |𝒢|⁻¹`), `Δ` is injective, and `Q` is a nonempty maximizer of weight `1 - α`, `Q`
is automatically the superlevel set `{g | q ≤ Δ(g)}` above `q = Q.inf' hQ_ne Δ`, `q` is a strict
`α`-quantile of `Δ` under `w`, and `classicalCVaR Δ w q = cvarFairness α w P group L`. -/
theorem cvarFairness_eq_classicalCVaR_uniform {Z G : Type*} [Fintype Z] [Fintype G]
    {α : ℝ} (hα : α < 1) {w : G → ℝ} (hw_unif : ∀ g : G, w g = (Fintype.card G : ℝ)⁻¹)
    {P : PMF Z} {group : Z → G} {L : Z → ℝ} {Q : Finset G}
    (hQ_max : (cvarFeasibleSubsets w α).sup' (cvarFeasibleSubsets_nonempty w hα.le)
      (fun A ↦ ∑ g ∈ A, w g * groupFairnessGap P group L w g) =
      ∑ g ∈ Q, w g * groupFairnessGap P group L w g)
    (hQ_mass : ∑ g ∈ Q, w g = 1 - α)
    (h_inj : Function.Injective (groupFairnessGap P group L w))
    (hQ_ne : Q.Nonempty) :
    let q := Q.inf' hQ_ne (groupFairnessGap P group L w)
    (∀ g : G, g ∈ Q ↔ q ≤ groupFairnessGap P group L w g) ∧
      IsStrictQuantile (groupFairnessGap P group L w) w α q ∧
      classicalCVaR (groupFairnessGap P group L w) w q = cvarFairness α w P group L := by
  classical
  dsimp only
  have ⟨g_ne, _⟩ := hQ_ne
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨g_ne⟩)
  have hw : IsProbDist w := by
    rw [isProbDist_iff]
    refine ⟨fun g ↦ ?_, ?_⟩
    · rw [hw_unif g]; positivity
    · simp_rw [hw_unif]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  set Δ := groupFairnessGap P group L w
  set q := Q.inf' hQ_ne Δ
  have hq_iff : ∀ g : G, g ∈ Q ↔ q ≤ Δ g := by
    intro g
    refine ⟨fun hg ↦ Finset.inf'_le Δ hg, fun hle ↦ ?_⟩
    by_contra hg_not_mem
    obtain ⟨g₀, hg₀_mem, hg₀_eq⟩ := Finset.exists_mem_eq_inf' hQ_ne Δ
    change Q.inf' hQ_ne Δ ≤ Δ g at hle
    rw [hg₀_eq] at hle
    have hne : g ≠ g₀ := fun h ↦ hg_not_mem (h ▸ hg₀_mem)
    have hlt : Δ g₀ < Δ g := lt_of_le_of_ne hle (Ne.symm (h_inj.ne hne))
    let Q' : Finset G := insert g (Q.erase g₀)
    have hg_not_er : g ∉ Q.erase g₀ := fun h ↦ hg_not_mem (Finset.mem_of_mem_erase h)
    have hQ'_card : Q'.card = Q.card := by
      rw [Finset.card_insert_of_notMem hg_not_er, Finset.card_erase_of_mem hg₀_mem]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr hQ_ne)
    have hQ'_sum : ∑ x ∈ Q', w x = 1 - α := by
      have hsum_eq (S : Finset G) : ∑ x ∈ S, w x = (S.card : ℝ) * (Fintype.card G : ℝ)⁻¹ := by
        simp_rw [hw_unif]; rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq Q', hQ'_card, ← hsum_eq Q, hQ_mass]
    have hQ'_mem : Q' ∈ cvarFeasibleSubsets w α := mem_cvarFeasibleSubsets_iff.mpr hQ'_sum.le
    have hw_pos : 0 < (Fintype.card G : ℝ)⁻¹ := inv_pos.mpr hcard_pos
    have hQ'_gt : ∑ x ∈ Q, w x * Δ x < ∑ x ∈ Q', w x * Δ x := by
      rw [← Finset.add_sum_erase Q (fun x ↦ w x * Δ x) hg₀_mem]
      dsimp [Q']
      rw [Finset.sum_insert hg_not_er, hw_unif g, hw_unif g₀]
      linarith [mul_lt_mul_of_pos_left hlt hw_pos]
    have hQ'_le : ∑ x ∈ Q', w x * Δ x ≤ ∑ x ∈ Q, w x * Δ x := by
      rw [← hQ_max]
      exact Finset.le_sup' (fun A : Finset G ↦ ∑ x ∈ A, w x * Δ x) hQ'_mem
    linarith
  exact ⟨hq_iff, cvarFairness_eq_classicalCVaR_of_superlevel hα hw hQ_max hQ_mass hq_iff⟩

end RepairedBridge

end Papers.arxiv_2312_03867
