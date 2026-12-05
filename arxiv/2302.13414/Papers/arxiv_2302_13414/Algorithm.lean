module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, "Newton-type algorithms for
inverse optimization II: weighted span objective", arXiv:2302.13414 (2023-02-26),
https://arxiv.org/abs/2302.13414. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2302_13414.AlgorithmSpecs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trace Invariants and Core Algorithm Lemmas (Section 3.4 & Appendix A)

Formalization of step nonnegativity, interval invariance, trace invariants (`AlgoStateInv`),
Lemma 4 (`lemma_inv_min_cost_span_correction`), Lemma 9
(`lemma_inv_min_cost_span_deltas_stay_in_the_intervals`), and Claims 14–16 for Algorithm 1 from
Section 3.4 and Appendix A of Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga,
*Newton-type algorithms for inverse optimization II: weighted span objective* (`arXiv:2302.13414`,
2023-02-26).

## Main declarations

- `Papers.arxiv_2302_13414.AlgoStateInv`: trace invariant bundling interval containment, `d₀ ≤ d`,
  oracle consistency, and cached `(X, Y, Z)` invariants.
- `Papers.arxiv_2302_13414.algoTrace_invariant`, `Papers.arxiv_2302_13414.algoTrace_mono_d`:
  inductive preservation of `AlgoStateInv` and monotonicity of `d` along `algoTrace`.
- `Papers.arxiv_2302_13414.lemma_inv_min_cost_span_correction`: single-step correction equality
  `c_{i+1}(F*) = c_{i+1}(F_i)` (Lemma 4).
- `Papers.arxiv_2302_13414.claim_inv_min_cost_span_correction_for_a_pair`,
  `Papers.arxiv_2302_13414.claim_inv_min_cost_span_correction_for_a_pair_v2`,
  `Papers.arxiv_2302_13414.claim_inv_min_cost_span_nonneg_of_delta`: Claims 14–16.
- `Papers.arxiv_2302_13414.lemma_inv_min_cost_span_deltas_stay_in_the_intervals_interval`,
  `Papers.arxiv_2302_13414.lemma_inv_min_cost_span_deltas_stay_in_the_intervals`: interval
  containment and boundary tightness along traces (Lemma 9).

## Source correspondence

- `main_part_2.tex`: Section 3.4
  (, line 805;
  , line 840), Appendix A.1
  (lines 1421–1486), Appendix A.2
  (, line 1516;
  , line 1544;
  , line 1557), Appendix A.7 (lines 2059–2389).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13414

/-! ### Step nonnegativity and interval-invariance helpers -/

section InvariantsAndClaims

variable {S : Type*} [DecidableEq S]

private lemma botLe_of_le {l : WithBot ℝ} {x y : ℝ} (hx : botLe l x) (hxy : x ≤ y) :
    botLe l y := hx.trans (WithBot.coe_le_coe.mpr hxy)

private lemma leTop_of_le {u : WithTop ℝ} {x y : ℝ} (hxy : x ≤ y) (hy : leTop y u) :
    leTop x u := (WithTop.coe_le_coe.mpr hxy).trans hy

private lemma f7_pos_of_Z {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F' Z : Finset S}
    {ci : S → ℝ} (hF' : mu w S₀ F' < mu w S₀ FStar) (hZ : mu w S₀ FStar < mu w S₀ Z)
    (hlt : setCost ci F' < setCost ci FStar) (heqZ : setCost ci FStar = setCost ci Z) :
    0 < f7 w S₀ FStar ci F' Z := by
  have hnum : 0 < (setCost ci FStar - setCost ci F') / (mu w S₀ FStar - mu w S₀ F') -
      (setCost ci FStar - setCost ci Z) / (mu w S₀ FStar - mu w S₀ Z) := by
    rw [← heqZ, sub_self, zero_div, sub_zero]
    exact div_pos (sub_pos.mpr hlt) (sub_pos.mpr hF')
  rw [f7_def]; exact div_pos hnum (f7_denom_pos hw hF' hZ)

private lemma f7_pos_of_X {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar X F''' : Finset S}
    {ci : S → ℝ} (hX : mu w S₀ X < mu w S₀ FStar) (hF''' : mu w S₀ FStar < mu w S₀ F''')
    (hlt : setCost ci F''' < setCost ci FStar) (heqX : setCost ci FStar = setCost ci X) :
    0 < f7 w S₀ FStar ci X F''' := by
  have hnum : 0 < (setCost ci FStar - setCost ci X) / (mu w S₀ FStar - mu w S₀ X) -
      (setCost ci FStar - setCost ci F''') / (mu w S₀ FStar - mu w S₀ F''') := by
    rw [← heqX, sub_self, zero_div, zero_sub, neg_pos]
    exact div_neg_of_pos_of_neg (sub_pos.mpr hlt) (sub_neg.mpr hF''')
  rw [f7_def]; exact div_pos hnum (f7_denom_pos hw hX hF''')

private lemma f5_pos_of_lt_f3 {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    {ci : S → ℝ} {uin d D : ℝ} (hmu : mu w S₀ F < mu w S₀ FStar)
    (hsub : ¬ (F \ S₀ ⊆ FStar \ S₀)) (hlt : uin - d - D < f3 w S₀ FStar ci F) :
    0 < f5 w S₀ FStar uin ci d D F := by
  have hden : 0 < mu w S₀ (F \ FStar) := mu_sdiff_pos_of_not_subset hw hsub
  have hA : 0 < mu w S₀ FStar - mu w S₀ F := sub_pos.mpr hmu
  have hf3 := f3_mul ci hA.ne'
  rw [f5_def]
  exact div_pos (by nlinarith) hden

private lemma f6_pos_of_lt_f3 {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    {ci : S → ℝ} {uout D : ℝ} (hmu : mu w S₀ F < mu w S₀ FStar)
    (hlt : uout - D < f3 w S₀ FStar ci F) :
    0 < f6 w S₀ FStar uout ci D F := by
  have hden : 0 < mu w S₀ (FStar \ F) := mu_sdiff_pos_of_mu_lt hw hmu
  have hA : 0 < mu w S₀ FStar - mu w S₀ F := sub_pos.mpr hmu
  have hf3 := f3_mul ci hA.ne'
  rw [f6_def]
  exact div_pos (by nlinarith) hden

private lemma f9_pos_of_f3_lt {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    {ci : S → ℝ} {lout D : ℝ} (hmu : mu w S₀ FStar < mu w S₀ F)
    (hsub : ¬ (FStar \ S₀ ⊆ F \ S₀)) (hlt : f3 w S₀ FStar ci F < lout - D) :
    0 < f9 w S₀ FStar lout ci D F := by
  have hden : 0 < mu w S₀ (FStar \ F) := mu_sdiff_pos_of_not_subset hw hsub
  have hB : mu w S₀ FStar - mu w S₀ F < 0 := sub_neg.mpr hmu
  have hf3 := f3_mul ci hB.ne
  rw [f9_def]
  exact div_pos (by nlinarith) hden

private lemma f11_pos_of_f3_lt {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    {ci : S → ℝ} {lin d D : ℝ} (hmu : mu w S₀ FStar < mu w S₀ F)
    (hlt : f3 w S₀ FStar ci F < lin - d - D) :
    0 < f11 w S₀ FStar lin ci d D F := by
  have hden : 0 < mu w S₀ (F \ FStar) := mu_sdiff_pos_of_mu_gt hw hmu
  have hB : mu w S₀ FStar - mu w S₀ F < 0 := sub_neg.mpr hmu
  have hf3 := f3_mul ci hB.ne
  rw [f11_def]
  exact div_pos (by nlinarith) hden

private lemma f8_lt_f3_of_f7_pos {S₀ FStar F Z : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {ci : S → ℝ} (hmu : mu w S₀ F < mu w S₀ FStar) (hf7 : 0 < f7 w S₀ FStar ci F Z) :
    f8 w S₀ FStar ci F Z < f3 w S₀ FStar ci F := by
  have hA : 0 < mu w S₀ FStar - mu w S₀ F := sub_pos.mpr hmu
  have hpos : 0 < mu w S₀ (FStar \ F) := mu_sdiff_pos_of_mu_lt hw hmu
  rw [f8_def, f3_def]
  exact div_lt_div_of_pos_right (sub_lt_self _ (mul_pos hf7 hpos)) hA

private lemma f3_lt_f12_of_f7_pos {S₀ FStar X F : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {ci : S → ℝ} (hmu : mu w S₀ FStar < mu w S₀ F) (hsub : ¬ (FStar \ S₀ ⊆ F \ S₀))
    (hf7 : 0 < f7 w S₀ FStar ci X F) :
    f3 w S₀ FStar ci F < f12 w S₀ FStar ci X F := by
  have hB : mu w S₀ FStar - mu w S₀ F < 0 := sub_neg.mpr hmu
  have hpos : 0 < mu w S₀ (FStar \ F) := mu_sdiff_pos_of_not_subset hw hsub
  have hdiff : f12 w S₀ FStar ci X F - f3 w S₀ FStar ci F =
      -(f7 w S₀ FStar ci X F * mu w S₀ (FStar \ F)) / (mu w S₀ FStar - mu w S₀ F) := by
    rw [f12_def, f3_def]
    field_simp [hB.ne]
    ring
  rw [← sub_pos, hdiff]
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (mul_pos hf7 hpos)) hB

private lemma f3_lt_f7_add_f12 {S₀ FStar X F : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {ci : S → ℝ} (hmu : mu w S₀ FStar < mu w S₀ F) (hf7 : 0 < f7 w S₀ FStar ci X F) :
    f3 w S₀ FStar ci F < f7 w S₀ FStar ci X F + f12 w S₀ FStar ci X F := by
  have hB : mu w S₀ FStar - mu w S₀ F < 0 := sub_neg.mpr hmu
  have hpos : 0 < mu w S₀ (F \ FStar) := mu_sdiff_pos_of_mu_gt hw hmu
  have hmu' : mu w S₀ FStar - mu w S₀ F - mu w S₀ (FStar \ F) = -mu w S₀ (F \ FStar) := by
    linarith [mu_sub_mu w S₀ FStar F]
  have hmul : f7 w S₀ FStar ci X F * (mu w S₀ FStar - mu w S₀ F - mu w S₀ (FStar \ F)) =
      -(f7 w S₀ FStar ci X F * mu w S₀ (F \ FStar)) := by
    rw [hmu']; ring
  have hdiff : f7 w S₀ FStar ci X F + f12 w S₀ FStar ci X F - f3 w S₀ FStar ci F =
      f7 w S₀ FStar ci X F * (-mu w S₀ (F \ FStar)) / (mu w S₀ FStar - mu w S₀ F) := by
    rw [f12_def, f3_def]
    field_simp [hB.ne]
    linarith [hmul]
  rw [← sub_pos, hdiff]
  exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hf7 (neg_lt_zero.mpr hpos)) hB

private lemma f6_add_sub_lt_f3 {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    {ci : S → ℝ} {uout D : ℝ} (hmu : mu w S₀ F < mu w S₀ FStar)
    (hsub : ¬ (F \ S₀ ⊆ FStar \ S₀)) (hlt : uout - D < f3 w S₀ FStar ci F) :
    f6 w S₀ FStar uout ci D F + (uout - D) < f3 w S₀ FStar ci F := by
  have hA : 0 < mu w S₀ FStar - mu w S₀ F := sub_pos.mpr hmu
  have hpos1 : 0 < mu w S₀ (FStar \ F) := mu_sdiff_pos_of_mu_lt hw hmu
  have hpos2 : 0 < mu w S₀ (F \ FStar) := mu_sdiff_pos_of_not_subset hw hsub
  have hmu' : mu w S₀ (FStar \ F) - (mu w S₀ FStar - mu w S₀ F) = mu w S₀ (F \ FStar) := by
    linarith [mu_sub_mu w S₀ FStar F]
  have hdiff : f3 w S₀ FStar ci F - (f6 w S₀ FStar uout ci D F + (uout - D)) =
      (f3 w S₀ FStar ci F - (uout - D)) * mu w S₀ (F \ FStar) / mu w S₀ (FStar \ F) := by
    have hf3 := f3_mul ci hA.ne'
    have hf6 := f6_mul hw hmu uout ci D (F := F)
    have hmul : (f3 w S₀ FStar ci F - (uout - D)) *
        (mu w S₀ (FStar \ F) - (mu w S₀ FStar - mu w S₀ F)) =
        (f3 w S₀ FStar ci F - (uout - D)) * mu w S₀ (F \ FStar) := by
      rw [hmu']
    field_simp [hpos1.ne']
    linarith [hf3, hf6, hmul]
  rw [← sub_pos, hdiff]
  exact div_pos (mul_pos (sub_pos.mpr hlt) hpos2) hpos1

private lemma f7_add_f8_lt_f3 {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F Z : Finset S}
    {ci : S → ℝ} (hmu : mu w S₀ F < mu w S₀ FStar) (hsub : ¬ (F \ S₀ ⊆ FStar \ S₀))
    (hf7 : 0 < f7 w S₀ FStar ci F Z) :
    f7 w S₀ FStar ci F Z + f8 w S₀ FStar ci F Z < f3 w S₀ FStar ci F := by
  have hA : 0 < mu w S₀ FStar - mu w S₀ F := sub_pos.mpr hmu
  have hpos : 0 < mu w S₀ (F \ FStar) := mu_sdiff_pos_of_not_subset hw hsub
  have hmu' : mu w S₀ (FStar \ F) - (mu w S₀ FStar - mu w S₀ F) = mu w S₀ (F \ FStar) := by
    linarith [mu_sub_mu w S₀ FStar F]
  have hmul : f7 w S₀ FStar ci F Z *
      (mu w S₀ (FStar \ F) - (mu w S₀ FStar - mu w S₀ F)) =
      f7 w S₀ FStar ci F Z * mu w S₀ (F \ FStar) := by
    rw [hmu']
  have hdiff : f3 w S₀ FStar ci F - (f7 w S₀ FStar ci F Z + f8 w S₀ FStar ci F Z) =
      f7 w S₀ FStar ci F Z * mu w S₀ (F \ FStar) / (mu w S₀ FStar - mu w S₀ F) := by
    rw [f8_def, f3_def]
    field_simp [hA.ne']
    linarith [hmul]
  rw [← sub_pos, hdiff]
  exact div_pos (mul_pos hf7 hpos) hA

private lemma f3_lt_f10_of_f3_lt {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    {ci : S → ℝ} {lin d D : ℝ} (hmu : mu w S₀ FStar < mu w S₀ F)
    (hsub : ¬ (FStar \ S₀ ⊆ F \ S₀)) (hlt : f3 w S₀ FStar ci F < lin - d - D) :
    f3 w S₀ FStar ci F < f10 w S₀ FStar lin ci d D F := by
  have hB : mu w S₀ FStar - mu w S₀ F < 0 := sub_neg.mpr hmu
  have hpos1 : 0 < mu w S₀ (FStar \ F) := mu_sdiff_pos_of_not_subset hw hsub
  have hpos2 : 0 < mu w S₀ (F \ FStar) := mu_sdiff_pos_of_mu_gt hw hmu
  have hmu' : mu w S₀ (F \ FStar) + (mu w S₀ FStar - mu w S₀ F) = mu w S₀ (FStar \ F) := by
    linarith [mu_sub_mu w S₀ FStar F]
  have hdiff : f10 w S₀ FStar lin ci d D F - f3 w S₀ FStar ci F =
      ((lin - d - D) - f3 w S₀ FStar ci F) * mu w S₀ (FStar \ F) / mu w S₀ (F \ FStar) := by
    have hf3 := f3_mul ci hB.ne
    rw [f10_def]
    field_simp [hpos2.ne']
    rw [mul_comm (mu w S₀ (FStar \ F)) (lin - d - D - f3 w S₀ FStar ci F)]
    have hmul : (lin - d - D - f3 w S₀ FStar ci F) * mu w S₀ (FStar \ F) =
        (lin - d - D) * mu w S₀ (F \ FStar) - f3 w S₀ FStar ci F * mu w S₀ (F \ FStar) +
          (lin - d - D) * (mu w S₀ FStar - mu w S₀ F) -
          f3 w S₀ FStar ci F * (mu w S₀ FStar - mu w S₀ F) := by
      rw [← hmu']; ring
    rw [hmul, hf3, ← hmu']
    ring
  rw [← sub_pos, hdiff]
  exact div_pos (mul_pos (sub_pos.mpr hlt) hpos1) hpos2

private lemma step_nonneg_of_delta {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} (hw : ∀ s, 0 < w s) {st : AlgoState S}
    (hZ : ∀ Z, st.Z = some Z →
      mu w b.S₀ FStar < mu w b.S₀ Z ∧
        setCost (curCost b FStar c w st.d st.D) FStar =
          setCost (curCost b FStar c w st.d st.D) Z)
    (hX : ∀ X, st.X = some X →
      mu w b.S₀ X < mu w b.S₀ FStar ∧
        setCost (curCost b FStar c w st.d st.D) FStar =
          setCost (curCost b FStar c w st.d st.D) X)
    {case : AlgoCase} {δ Δ : ℝ} {next : AlgoState S}
    (hstep : algoStep oracle b FStar c w st = .cont case δ Δ next) :
    0 ≤ δ ∧ (δ = 0 ↔ case = .c2_1_1 ∨ case = .c4_1_1) ∧
      (case = .c2_1_1 → 0 < Δ) ∧ (case = .c4_1_1 → Δ < 0) := by
  have hlt := (algoStep_cont_next_eq hstep).1
  have hspec := algoStep_cont_spec hstep
  let ci := curCost b FStar c w st.d st.D
  have hpos : ∀ {hne2 : case ≠ .c2_1_1} {hne4 : case ≠ .c4_1_1}, 0 < δ →
      0 ≤ δ ∧ (δ = 0 ↔ case = .c2_1_1 ∨ case = .c4_1_1) ∧
        (case = .c2_1_1 → 0 < Δ) ∧ (case = .c4_1_1 → Δ < 0) := by
    intro hne2 hne4 hδ
    refine ⟨hδ.le, ⟨fun h0 ↦ absurd h0 hδ.ne', fun h0 ↦ ?_⟩,
      fun h0 ↦ absurd h0 hne2, fun h0 ↦ absurd h0 hne4⟩
    rcases h0 with rfl | rfl <;> contradiction
  cases case with
  | c1_eq_infeasible | c1_2_2 | c2_1_2_2 | c2_2_2_2 | c3_1_2_2 | c3_2_2_2
  | c4_1_2_2 | c4_2_2_2 | c5_1_2_2 | c5_2_2_2 => exact False.elim hspec
  | c1_1 =>
    rcases hspec with ⟨hmu, hne, rfl, _⟩
    exact hpos (hne2 := by decide) (hne4 := by decide)
      (div_pos (sub_pos.mpr hlt) (mu_sdiff_pos_of_ne_of_mu_eq hw hmu hne))
  | c1_2_1 =>
    rcases hspec with ⟨hmu, hne, _, _, _, rfl, _⟩
    exact hpos (hne2 := by decide) (hne4 := by decide)
      (div_pos (sub_pos.mpr hlt) (mu_sdiff_pos_of_ne_of_mu_eq hw hmu hne))
  | c2_1_1 =>
    rcases hspec with ⟨hmu, _, rfl, rfl, _⟩
    have hΔ : 0 < f3 w b.S₀ FStar ci st.F := div_pos (sub_pos.mpr hlt) (sub_pos.mpr hmu)
    exact ⟨le_rfl, ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩, fun _ ↦ hΔ,
      fun h0 ↦ absurd h0 (by decide)⟩
  | c2_1_2_1 =>
    rcases hspec with ⟨hmu, _, _, uin, _, hltIn, hsub, rfl, _⟩
    exact hpos (hne2 := by decide) (hne4 := by decide)
      (f5_pos_of_lt_f3 hw hmu hsub (by linarith))
  | c2_2_1 =>
    rcases hspec with ⟨hmu, _, uout, _, hltOut, rfl, _⟩
    exact hpos (hne2 := by decide) (hne4 := by decide)
      (f6_pos_of_lt_f3 hw hmu (by linarith))
  | c2_2_2_1 =>
    rcases hspec with ⟨hmu, _, uout, uin, _, _, hltOut, hltIn, hsub, rfl, _⟩
    have hf6 := f6_add_sub_lt_f3 hw hmu hsub (ci := ci) (uout := uout) (D := st.D) (by linarith)
    exact hpos (hne2 := by decide) (hne4 := by decide)
      (f5_pos_of_lt_f3 hw hmu hsub (ci := ci) (by linarith))
  | c3_1_1 =>
    rcases hspec with ⟨hmu, Z, hz, rfl, _⟩
    obtain ⟨hZmu, hZeq⟩ := hZ Z hz
    exact hpos (hne2 := by decide) (hne4 := by decide) (f7_pos_of_Z hw hmu hZmu hlt hZeq)
  | c3_1_2_1 =>
    rcases hspec with ⟨hmu, Z, hz, _, uin, _, hltIn, hsub, rfl, _⟩
    obtain ⟨hZmu, hZeq⟩ := hZ Z hz
    have hf78 := f7_add_f8_lt_f3 hw hmu hsub (f7_pos_of_Z hw hmu hZmu hlt hZeq)
    exact hpos (hne2 := by decide) (hne4 := by decide)
      (f5_pos_of_lt_f3 hw hmu hsub (ci := ci) (by linarith))
  | c3_2_1 =>
    rcases hspec with ⟨hmu, Z, hz, uout, _, hltOut, rfl, _⟩
    obtain ⟨hZmu, hZeq⟩ := hZ Z hz
    have hf8 := f8_lt_f3_of_f7_pos hw hmu (f7_pos_of_Z hw hmu hZmu hlt hZeq)
    exact hpos (hne2 := by decide) (hne4 := by decide)
      (f6_pos_of_lt_f3 hw hmu (ci := ci) (by linarith))
  | c3_2_2_1 =>
    rcases hspec with ⟨hmu, Z, hz, uout, uin, _, _, hltOut, hltIn, hsub, rfl, _⟩
    obtain ⟨hZmu, hZeq⟩ := hZ Z hz
    have hf8 := f8_lt_f3_of_f7_pos hw hmu (f7_pos_of_Z hw hmu hZmu hlt hZeq)
    have hf6 := f6_add_sub_lt_f3 hw hmu hsub (ci := ci) (uout := uout) (D := st.D) (by linarith)
    exact hpos (hne2 := by decide) (hne4 := by decide)
      (f5_pos_of_lt_f3 hw hmu hsub (ci := ci) (by linarith))
  | c4_1_1 =>
    rcases hspec with ⟨hmu, _, rfl, rfl, _⟩
    have hΔ : f3 w b.S₀ FStar ci st.F < 0 :=
      div_neg_of_pos_of_neg (sub_pos.mpr hlt) (sub_neg.mpr hmu)
    exact ⟨le_rfl, ⟨fun _ ↦ Or.inr rfl, fun _ ↦ rfl⟩,
      fun h0 ↦ absurd h0 (by decide), fun _ ↦ hΔ⟩
  | c4_1_2_1 =>
    rcases hspec with ⟨hmu, _, _, lout, _, hltOut, hsub, rfl, _⟩
    exact hpos (hne2 := by decide) (hne4 := by decide)
      (f9_pos_of_f3_lt hw hmu hsub (by linarith))
  | c4_2_1 =>
    rcases hspec with ⟨hmu, _, lin, _, hltIn, rfl, _⟩
    exact hpos (hne2 := by decide) (hne4 := by decide) (f11_pos_of_f3_lt hw hmu (by linarith))
  | c4_2_2_1 =>
    rcases hspec with ⟨hmu, _, lin, lout, _, _, hltIn, hltOut, hsub, rfl, _⟩
    have hf10 := f3_lt_f10_of_f3_lt hw hmu hsub (ci := ci) (lin := lin) (d := st.d) (D := st.D)
      (by linarith)
    exact hpos (hne2 := by decide) (hne4 := by decide)
      (f9_pos_of_f3_lt hw hmu hsub (ci := ci) (by linarith))
  | c5_1_1 =>
    rcases hspec with ⟨hmu, X, hx, rfl, _⟩
    obtain ⟨hXmu, hXeq⟩ := hX X hx
    exact hpos (hne2 := by decide) (hne4 := by decide) (f7_pos_of_X hw hXmu hmu hlt hXeq)
  | c5_1_2_1 =>
    rcases hspec with ⟨hmu, X, hx, _, lout, _, hltOut, hsub, rfl, _⟩
    obtain ⟨hXmu, hXeq⟩ := hX X hx
    have hf12 := f3_lt_f12_of_f7_pos hw hmu hsub (f7_pos_of_X hw hXmu hmu hlt hXeq)
    exact hpos (hne2 := by decide) (hne4 := by decide)
      (f9_pos_of_f3_lt hw hmu hsub (ci := ci) (by linarith))
  | c5_2_1 =>
    rcases hspec with ⟨hmu, X, hx, lin, _, hltIn, rfl, _⟩
    obtain ⟨hXmu, hXeq⟩ := hX X hx
    have hf712 := f3_lt_f7_add_f12 hw hmu (f7_pos_of_X hw hXmu hmu hlt hXeq)
    exact hpos (hne2 := by decide) (hne4 := by decide)
      (f11_pos_of_f3_lt hw hmu (ci := ci) (by linarith))
  | c5_2_2_1 =>
    rcases hspec with ⟨hmu, X, hx, lin, lout, _, _, hltIn, hltOut, hsub, rfl, _⟩
    obtain ⟨hXmu, hXeq⟩ := hX X hx
    have hf712 := f3_lt_f7_add_f12 hw hmu (f7_pos_of_X hw hXmu hmu hlt hXeq)
    have hf10 := f3_lt_f10_of_f3_lt hw hmu hsub (ci := ci) (lin := lin) (d := st.d) (D := st.D)
      (by linarith)
    exact hpos (hne2 := by decide) (hne4 := by decide)
      (f9_pos_of_f3_lt hw hmu hsub (ci := ci) (by linarith))

private lemma botLe_of_botLeTop_coe {l : WithBot ℝ} {u : ℝ} (h : botLeTop l (u : WithTop ℝ)) :
    botLe l u := by cases l with | bot => simp | coe a => simpa using h

private lemma leTop_of_botLeTop_coe {l : ℝ} {u : WithTop ℝ} (h : botLeTop (l : WithBot ℝ) u) :
    leTop l u := by cases u with | top => simp | coe b => simpa using h

private lemma step_f4_lt_val {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    {ci : S → ℝ} {uin d D valSum val : ℝ} (hmu : mu w S₀ F < mu w S₀ FStar)
    (hsub : ¬ (F \ S₀ ⊆ FStar \ S₀)) (hlt : uin - d - D < valSum)
    (hval : valSum * mu w S₀ (FStar \ F) =
      setCost ci FStar - setCost ci F + val * mu w S₀ (F \ FStar)) :
    f4 w S₀ FStar uin ci d D F < val := by
  have hpos1 : 0 < mu w S₀ (FStar \ F) := mu_sdiff_pos_of_mu_lt hw hmu
  have hpos2 : 0 < mu w S₀ (F \ FStar) := mu_sdiff_pos_of_not_subset hw hsub
  have hdiff : val - f4 w S₀ FStar uin ci d D F =
      (valSum - (uin - d - D)) * mu w S₀ (FStar \ F) / mu w S₀ (F \ FStar) := by
    rw [f4_def]
    field_simp [hpos2.ne']
    linarith [hval]
  rw [← sub_pos, hdiff]
  exact div_pos (mul_pos (sub_pos.mpr hlt) hpos1) hpos2

private lemma step_valSum_lt_f9_add {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    {ci : S → ℝ} {lout D valSum val : ℝ} (hmu : mu w S₀ FStar < mu w S₀ F)
    (hsub : ¬ (FStar \ S₀ ⊆ F \ S₀)) (hlt : val < lout - D)
    (hval : valSum * mu w S₀ (FStar \ F) =
      setCost ci FStar - setCost ci F + val * mu w S₀ (F \ FStar)) :
    valSum < f9 w S₀ FStar lout ci D F + (lout - D) := by
  have hpos1 : 0 < mu w S₀ (FStar \ F) := mu_sdiff_pos_of_not_subset hw hsub
  have hpos2 : 0 < mu w S₀ (F \ FStar) := mu_sdiff_pos_of_mu_gt hw hmu
  have hmu' : mu w S₀ (FStar \ F) - (mu w S₀ FStar - mu w S₀ F) = mu w S₀ (F \ FStar) := by
    linarith [mu_sub_mu w S₀ FStar F]
  have hmul : (lout - D) * (mu w S₀ (FStar \ F) - (mu w S₀ FStar - mu w S₀ F)) =
      (lout - D) * mu w S₀ (F \ FStar) := by
    rw [hmu']
  have hdiff : f9 w S₀ FStar lout ci D F + (lout - D) - valSum =
      ((lout - D) - val) * mu w S₀ (F \ FStar) / mu w S₀ (FStar \ F) := by
    rw [f9_def]
    field_simp [hpos1.ne']
    linarith [hval, hmul]
  rw [← sub_pos, hdiff]
  exact div_pos (mul_pos (sub_pos.mpr hlt) hpos2) hpos1

private lemma step_inBound_failUin {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) {st next : AlgoState S} {uin : ℝ}
    (huin : b.uin = (uin : WithTop ℝ)) (hsub : ¬ (st.F \ b.S₀ ⊆ FStar \ b.S₀))
    (hlout : botLe b.lout (st.D + f4 w b.S₀ FStar uin (curCost b FStar c w st.d st.D)
      st.d st.D st.F))
    (hnd : next.d = st.d + f5 w b.S₀ FStar uin (curCost b FStar c w st.d st.D) st.d st.D st.F)
    (hnD : next.D = st.D + f4 w b.S₀ FStar uin (curCost b FStar c w st.d st.D) st.d st.D st.F)
    (huout : leTop next.D b.uout) :
    inBound b.lin b.uin (next.d + next.D) ∧ inBound b.lout b.uout next.D ∧
      ((next.d + next.D : ℝ) : WithTop ℝ) = b.uin := by
  have hsum : next.d + next.D = uin := by
    rw [hnd, hnD]
    linarith [f4_add_f5 hw hsub uin (curCost b FStar c w st.d st.D) st.d st.D]
  refine ⟨⟨?_, ?_⟩, ⟨?_, huout⟩, ?_⟩
  · rw [hsum]
    exact botLe_of_botLeTop_coe (by simpa [huin] using hb.1)
  · rw [hsum, huin, leTop_coe]
  · rw [hnD]; exact hlout
  · rw [hsum, huin]

private lemma step_inBound_failOut {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) {st next : AlgoState S} {lout : ℝ}
    (hlout : b.lout = (lout : WithBot ℝ))
    (huin : leTop (st.d + f9 w b.S₀ FStar lout (curCost b FStar c w st.d st.D) st.D st.F +
      lout) b.uin)
    (hnd : next.d = st.d + f9 w b.S₀ FStar lout (curCost b FStar c w st.d st.D) st.D st.F)
    (hnD : next.D = st.D + (lout - st.D)) (hlin : botLe b.lin (next.d + next.D)) :
    inBound b.lin b.uin (next.d + next.D) ∧ inBound b.lout b.uout next.D := by
  have hDeq : next.D = lout := by rw [hnD]; ring
  have hsum : next.d + next.D =
      st.d + f9 w b.S₀ FStar lout (curCost b FStar c w st.d st.D) st.D st.F + lout := by
    rw [hnd, hDeq]
  refine ⟨⟨hlin, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hsum]; exact huin
  · rw [hDeq, hlout, botLe_coe]
  · rw [hDeq]; exact leTop_of_botLeTop_coe (by simpa [hlout] using hb.2.1)

private lemma step_inBound_linTight {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) {st next : AlgoState S} {lin : ℝ}
    (hlin : b.lin = (lin : WithBot ℝ))
    (hin1 : botLe b.lin (st.d + st.D)) (hout2 : leTop st.D b.uout)
    (hlt : setCost (curCost b FStar c w st.d st.D) st.F <
      setCost (curCost b FStar c w st.d st.D) FStar)
    (hmu : mu w b.S₀ FStar < mu w b.S₀ st.F)
    (hlout : botLe b.lout (st.D + f10 w b.S₀ FStar lin (curCost b FStar c w st.d st.D)
      st.d st.D st.F))
    (hnd : next.d = st.d + f11 w b.S₀ FStar lin (curCost b FStar c w st.d st.D)
      st.d st.D st.F)
    (hnD : next.D = st.D + f10 w b.S₀ FStar lin (curCost b FStar c w st.d st.D)
      st.d st.D st.F) :
    inBound b.lin b.uin (next.d + next.D) ∧ inBound b.lout b.uout next.D ∧
      ((next.d + next.D : ℝ) : WithBot ℝ) = b.lin := by
  have hsum : next.d + next.D = lin := by
    rw [hnd, hnD]
    linarith [f10_add_f11 hw hmu lin (curCost b FStar c w st.d st.D) st.d st.D]
  have hlin_le : lin ≤ st.d + st.D := by simpa [hlin, botLe_coe] using hin1
  have hpos : 0 < mu w b.S₀ (st.F \ FStar) := mu_sdiff_pos_of_mu_gt hw hmu
  have hf10 : f10 w b.S₀ FStar lin (curCost b FStar c w st.d st.D) st.d st.D st.F ≤ 0 := by
    rw [f10_def]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hpos.le
    have h1 : setCost (curCost b FStar c w st.d st.D) st.F -
        setCost (curCost b FStar c w st.d st.D) FStar < 0 := sub_neg.mpr hlt
    have h2 : (lin - st.d - st.D) * mu w b.S₀ (FStar \ st.F) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (mu_nonneg hw _ _)
    linarith
  refine ⟨⟨by rw [hsum, hlin, botLe_coe],
      by rw [hsum]; exact leTop_of_botLeTop_coe (by simpa [hlin] using hb.1)⟩,
    ⟨by rw [hnD]; exact hlout, leTop_of_le (by rw [hnD]; linarith) hout2⟩, by rw [hsum, hlin]⟩

private lemma step_deltas_stay_in_intervals {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s)
    {st : AlgoState S} (hin : inBound b.lin b.uin (st.d + st.D))
    (hout : inBound b.lout b.uout st.D)
    (hZ : ∀ Z, st.Z = some Z →
      mu w b.S₀ FStar < mu w b.S₀ Z ∧
        setCost (curCost b FStar c w st.d st.D) FStar =
          setCost (curCost b FStar c w st.d st.D) Z)
    (hX : ∀ X, st.X = some X →
      mu w b.S₀ X < mu w b.S₀ FStar ∧
        setCost (curCost b FStar c w st.d st.D) FStar =
          setCost (curCost b FStar c w st.d st.D) X)
    {case : AlgoCase} {δ Δ : ℝ} {next : AlgoState S}
    (hstep : algoStep oracle b FStar c w st = .cont case δ Δ next) :
    inBound b.lin b.uin (next.d + next.D) ∧ inBound b.lout b.uout next.D ∧
      ((case = .c2_1_2_1 ∨ case = .c2_2_2_1 ∨ case = .c3_1_2_1 ∨ case = .c3_2_2_1) →
        ((next.d + next.D : ℝ) : WithTop ℝ) = b.uin) ∧
      ((case = .c4_2_1 ∨ case = .c5_2_1) →
        ((next.d + next.D : ℝ) : WithBot ℝ) = b.lin) := by
  have ⟨hlt, hd', hD', _, _⟩ := algoStep_cont_next_eq hstep
  have ⟨hδ0, _, h211, h411⟩ := step_nonneg_of_delta hw hZ hX hstep
  have hspec := algoStep_cont_spec hstep
  let ci := curCost b FStar c w st.d st.D
  have hnoU : ∀ (h1 : case ≠ .c2_1_2_1) (h2 : case ≠ .c2_2_2_1)
      (h3 : case ≠ .c3_1_2_1) (h4 : case ≠ .c3_2_2_1),
      (case = .c2_1_2_1 ∨ case = .c2_2_2_1 ∨ case = .c3_1_2_1 ∨ case = .c3_2_2_1) →
        ((next.d + next.D : ℝ) : WithTop ℝ) = b.uin :=
    fun h1 h2 h3 h4 h ↦ by rcases h with rfl | rfl | rfl | rfl <;> contradiction
  have hnoL : ∀ (h1 : case ≠ .c4_2_1) (h2 : case ≠ .c5_2_1),
      (case = .c4_2_1 ∨ case = .c5_2_1) → ((next.d + next.D : ℝ) : WithBot ℝ) = b.lin :=
    fun h1 h2 h ↦ by rcases h with rfl | rfl <;> contradiction
  cases case with
  | c1_eq_infeasible | c1_2_2 | c2_1_2_2 | c2_2_2_2 | c3_1_2_2 | c3_2_2_2
  | c4_1_2_2 | c4_2_2_2 | c5_1_2_2 | c5_2_2_2 => exact False.elim hspec
  | c1_1 =>
    rcases hspec with ⟨_, _, rfl, rfl, htop, _⟩
    have hDeq : next.D = st.D := by rw [hD', add_zero]
    have hsum : st.d + st.D ≤ next.d + next.D := by rw [hd', hDeq]; linarith
    refine ⟨⟨botLe_of_le hin.1 hsum, ?_⟩, by rwa [hDeq],
      hnoU (by decide) (by decide) (by decide) (by decide), hnoL (by decide) (by decide)⟩
    have hsum_eq : next.d + next.D =
        st.d + st.D + f1 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F := by
      rw [hd', hDeq]; ring
    rw [hsum_eq]; exact htop
  | c1_2_1 =>
    rcases hspec with ⟨_, _, uin, huin, hltIn, rfl, rfl, hlout, _⟩
    have hsum : next.d + next.D = uin := by rw [hd', hD', f1_def, f2_def]; ring
    have hDlt : next.D < st.D := by
      rw [hD', f2_def]
      change st.D + (uin - st.d - st.D - f1 w b.S₀ FStar ci st.F) < st.D
      linarith [hltIn]
    refine ⟨⟨by rw [hsum]; exact botLe_of_botLeTop_coe (by simpa [huin] using hb.1),
        by rw [hsum, huin, leTop_coe]⟩,
      ⟨by rw [hD']; exact hlout, leTop_of_le hDlt.le hout.2⟩,
      hnoU (by decide) (by decide) (by decide) (by decide), hnoL (by decide) (by decide)⟩
  | c2_1_1 =>
    rcases hspec with ⟨_, _, rfl, rfl, hOut, hIn, _⟩
    have hΔ := h211 rfl
    refine ⟨⟨botLe_of_le hin.1 (by rw [hd', hD']; linarith), ?_⟩,
      ⟨botLe_of_le hout.1 (by rw [hD']; linarith), by rw [hD']; exact hOut⟩,
      hnoU (by decide) (by decide) (by decide) (by decide), hnoL (by decide) (by decide)⟩
    have hsum_eq : next.d + next.D =
        st.d + st.D + f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F := by
      rw [hd', hD']; ring
    rw [hsum_eq]; exact hIn
  | c2_1_2_1 =>
    rcases hspec with ⟨hmu, _, hOut, uin, huin, hltIn, hsub, rfl, rfl, hlout, _⟩
    have hlt3 : f4 w b.S₀ FStar uin ci st.d st.D st.F < f3 w b.S₀ FStar ci st.F := by
      refine step_f4_lt_val hw hmu hsub (ci := ci) (valSum := f3 w b.S₀ FStar ci st.F)
        (val := f3 w b.S₀ FStar ci st.F) (by linarith) ?_
      have hf3 := f3_mul ci (sub_ne_zero.mpr hmu.ne')
      have hmu' := mu_sub_mu w b.S₀ FStar st.F
      nlinarith
    obtain ⟨h1, h2, h3⟩ := step_inBound_failUin hb hw huin hsub hlout hd' hD'
      (leTop_of_le (by rw [hD']; linarith) hOut)
    exact ⟨h1, h2, fun _ ↦ h3, hnoL (by decide) (by decide)⟩
  | c2_2_1 =>
    rcases hspec with ⟨_, _, uout, huout, _, rfl, rfl, hIn, _⟩
    have hDeq : next.D = uout := by rw [hD']; ring
    have hDle : st.D ≤ uout := by simpa [huout, leTop_coe] using hout.2
    have hsum : st.d + st.D ≤ next.d + next.D := by rw [hd', hDeq]; linarith
    refine ⟨⟨botLe_of_le hin.1 hsum, ?_⟩,
      ⟨by rw [hDeq]; exact botLe_of_botLeTop_coe (by simpa [huout] using hb.2.1),
        by rw [hDeq, huout, leTop_coe]⟩,
      hnoU (by decide) (by decide) (by decide) (by decide), hnoL (by decide) (by decide)⟩
    have hsum_eq : next.d + next.D =
        st.d + f6 w b.S₀ FStar uout (curCost b FStar c w st.d st.D) st.D st.F + uout := by
      rw [hd', hDeq]
    rw [hsum_eq]; exact hIn
  | c2_2_2_1 =>
    rcases hspec with ⟨hmu, _, uout, uin, huout, huin, _, hltIn, hsub, rfl, rfl, hlout, _⟩
    have hlt4 : f4 w b.S₀ FStar uin ci st.d st.D st.F < uout - st.D := by
      refine step_f4_lt_val hw hmu hsub (ci := ci)
        (valSum := f6 w b.S₀ FStar uout ci st.D st.F + (uout - st.D))
        (val := uout - st.D) (by linarith) ?_
      have h6 := f6_mul hw hmu uout ci st.D (F := st.F)
      have hmu' := mu_sub_mu w b.S₀ FStar st.F
      change f6 w b.S₀ FStar uout ci st.D st.F * mu w b.S₀ (FStar \ st.F) = _ at h6
      rw [hmu', mul_sub] at h6
      rw [add_mul]; linarith
    obtain ⟨h1, h2, h3⟩ := step_inBound_failUin hb hw huin hsub hlout hd' hD'
      (by rw [hD', huout, leTop_coe]; linarith)
    exact ⟨h1, h2, fun _ ↦ h3, hnoL (by decide) (by decide)⟩
  | c3_1_1 =>
    rcases hspec with ⟨hmu, Z, hz, rfl, rfl, hOut, hIn, _⟩
    obtain ⟨hZmu, hZeq⟩ := hZ Z hz
    have hf8 := (claim_inv_min_cost_span_reformulating_Delta_iplusone hw ci hmu hZmu).1
    have hΔ0 : 0 ≤ f8 w b.S₀ FStar ci st.F Z := by
      rw [hf8, hZeq, sub_self, zero_sub]
      exact div_nonneg_of_nonpos (neg_nonpos.mpr (mul_nonneg hδ0 (mu_nonneg hw _ _)))
        (sub_neg.mpr hZmu).le
    refine ⟨⟨botLe_of_le hin.1 (by rw [hd', hD']; linarith), ?_⟩,
      ⟨botLe_of_le hout.1 (by rw [hD']; linarith), by rw [hD']; exact hOut⟩,
      hnoU (by decide) (by decide) (by decide) (by decide), hnoL (by decide) (by decide)⟩
    have hsum_eq : next.d + next.D =
        st.d + st.D + f7 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F Z +
          f8 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F Z := by
      rw [hd', hD']; ring
    rw [hsum_eq]; exact hIn
  | c3_1_2_1 =>
    rcases hspec with ⟨hmu, Z, hz, hOut, uin, huin, hltIn, hsub, rfl, rfl, hlout, _⟩
    have hlt4 : f4 w b.S₀ FStar uin ci st.d st.D st.F < f8 w b.S₀ FStar ci st.F Z := by
      refine step_f4_lt_val hw hmu hsub (ci := ci)
        (valSum := f7 w b.S₀ FStar ci st.F Z + f8 w b.S₀ FStar ci st.F Z)
        (val := f8 w b.S₀ FStar ci st.F Z) (by linarith) ?_
      have h8 := f8_mul ci hmu (F''' := Z)
      have hmu' := mu_sub_mu w b.S₀ FStar st.F
      change f8 w b.S₀ FStar ci st.F Z * (mu w b.S₀ FStar - mu w b.S₀ st.F) = _ at h8
      rw [hmu', mul_sub] at h8
      rw [add_mul]; linarith
    obtain ⟨h1, h2, h3⟩ := step_inBound_failUin hb hw huin hsub hlout hd' hD'
      (leTop_of_le (by rw [hD']; linarith) hOut)
    exact ⟨h1, h2, fun _ ↦ h3, hnoL (by decide) (by decide)⟩
  | c3_2_1 =>
    rcases hspec with ⟨_, _, _, uout, huout, _, rfl, rfl, hIn, _⟩
    have hDeq : next.D = uout := by rw [hD']; ring
    have hDle : st.D ≤ uout := by simpa [huout, leTop_coe] using hout.2
    have hsum : st.d + st.D ≤ next.d + next.D := by rw [hd', hDeq]; linarith
    refine ⟨⟨botLe_of_le hin.1 hsum, ?_⟩,
      ⟨by rw [hDeq]; exact botLe_of_botLeTop_coe (by simpa [huout] using hb.2.1),
        by rw [hDeq, huout, leTop_coe]⟩,
      hnoU (by decide) (by decide) (by decide) (by decide), hnoL (by decide) (by decide)⟩
    have hsum_eq : next.d + next.D =
        st.d + f6 w b.S₀ FStar uout (curCost b FStar c w st.d st.D) st.D st.F + uout := by
      rw [hd', hDeq]
    rw [hsum_eq]; exact hIn
  | c3_2_2_1 =>
    rcases hspec with ⟨hmu, _, _, uout, uin, huout, huin, _, hltIn, hsub, rfl, rfl, hlout, _⟩
    have hlt4 : f4 w b.S₀ FStar uin ci st.d st.D st.F < uout - st.D := by
      refine step_f4_lt_val hw hmu hsub (ci := ci)
        (valSum := f6 w b.S₀ FStar uout ci st.D st.F + (uout - st.D))
        (val := uout - st.D) (by linarith) ?_
      have h6 := f6_mul hw hmu uout ci st.D (F := st.F)
      have hmu' := mu_sub_mu w b.S₀ FStar st.F
      change f6 w b.S₀ FStar uout ci st.D st.F * mu w b.S₀ (FStar \ st.F) = _ at h6
      rw [hmu', mul_sub] at h6
      rw [add_mul]; linarith
    obtain ⟨h1, h2, h3⟩ := step_inBound_failUin hb hw huin hsub hlout hd' hD'
      (by rw [hD', huout, leTop_coe]; linarith)
    exact ⟨h1, h2, fun _ ↦ h3, hnoL (by decide) (by decide)⟩
  | c4_1_1 =>
    rcases hspec with ⟨_, _, rfl, rfl, hIn, hOut, _⟩
    have hΔ := h411 rfl
    refine ⟨⟨?_, leTop_of_le (by rw [hd', hD']; linarith) hin.2⟩,
      ⟨by rw [hD']; exact hOut, leTop_of_le (by rw [hD']; linarith) hout.2⟩,
      hnoU (by decide) (by decide) (by decide) (by decide), hnoL (by decide) (by decide)⟩
    have hsum_eq : next.d + next.D =
        st.d + st.D + f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F := by
      rw [hd', hD']; ring
    rw [hsum_eq]; exact hIn
  | c4_1_2_1 =>
    rcases hspec with ⟨hmu, _, hIn, lout, hlout, hltOut, hsub, rfl, rfl, huin, _⟩
    have hlt3 : f3 w b.S₀ FStar ci st.F <
        f9 w b.S₀ FStar lout ci st.D st.F + (lout - st.D) := by
      refine step_valSum_lt_f9_add hw hmu hsub (ci := ci) (valSum := f3 w b.S₀ FStar ci st.F)
        (val := f3 w b.S₀ FStar ci st.F) (by linarith) ?_
      have hf3 := f3_mul ci (sub_ne_zero.mpr hmu.ne)
      have hmu' := mu_sub_mu w b.S₀ FStar st.F
      nlinarith
    have hlin : botLe b.lin (next.d + next.D) :=
      botLe_of_le hIn (by rw [hd', hD']; linarith)
    obtain ⟨h1, h2⟩ := step_inBound_failOut hb hlout huin hd' hD' hlin
    exact ⟨h1, h2, hnoU (by decide) (by decide) (by decide) (by decide),
      hnoL (by decide) (by decide)⟩
  | c4_2_1 =>
    rcases hspec with ⟨hmu, _, lin, hlin, _, rfl, rfl, hlout, _⟩
    obtain ⟨h1, h2, h3⟩ := step_inBound_linTight hb hw hlin hin.1 hout.2 hlt hmu hlout hd' hD'
    exact ⟨h1, h2, hnoU (by decide) (by decide) (by decide) (by decide), fun _ ↦ h3⟩
  | c4_2_2_1 =>
    rcases hspec with ⟨hmu, _, lin, lout, hlin, hlout, _, hltOut, hsub, rfl, rfl, huin, _⟩
    have hlt9 : lin - st.d - st.D < f9 w b.S₀ FStar lout ci st.D st.F + (lout - st.D) := by
      refine step_valSum_lt_f9_add hw hmu hsub (ci := ci) (valSum := lin - st.d - st.D)
        (val := f10 w b.S₀ FStar lin ci st.d st.D st.F) (by linarith) ?_
      have hf10 := f10_def w b.S₀ FStar lin ci st.d st.D st.F
      have hdiv : f10 w b.S₀ FStar lin ci st.d st.D st.F * mu w b.S₀ (st.F \ FStar) =
          setCost ci st.F - setCost ci FStar +
            (lin - st.d - st.D) * mu w b.S₀ (FStar \ st.F) := by
        rw [hf10, div_mul_cancel₀ _ (mu_sdiff_pos_of_mu_gt hw hmu).ne']
      linarith
    have hlin' : botLe b.lin (next.d + next.D) := by
      rw [hlin, botLe_coe, hd', hD']; linarith
    obtain ⟨h1, h2⟩ := step_inBound_failOut hb hlout huin hd' hD' hlin'
    exact ⟨h1, h2, hnoU (by decide) (by decide) (by decide) (by decide),
      hnoL (by decide) (by decide)⟩
  | c5_1_1 =>
    rcases hspec with ⟨hmu, X, hx, rfl, rfl, hIn, hOut, _⟩
    obtain ⟨hXmu, hXeq⟩ := hX X hx
    have hf12 := (claim_inv_min_cost_span_reformulating_Delta_iplusone hw ci hXmu hmu).2
    have hΔ0 : f12 w b.S₀ FStar ci X st.F ≤ 0 := by
      rw [hf12, hXeq, sub_self, zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hδ0 (mu_nonneg hw _ _)))
        (sub_pos.mpr hXmu).le
    have hsum0 : f7 w b.S₀ FStar ci X st.F + f12 w b.S₀ FStar ci X st.F ≤ 0 := by
      have hden : 0 < mu w b.S₀ FStar - mu w b.S₀ X := sub_pos.mpr hXmu
      have heq : f7 w b.S₀ FStar ci X st.F + f12 w b.S₀ FStar ci X st.F =
          -(f7 w b.S₀ FStar ci X st.F * mu w b.S₀ (X \ FStar)) /
            (mu w b.S₀ FStar - mu w b.S₀ X) := by
        rw [hf12, hXeq, sub_self, zero_sub]
        have hmu' : mu w b.S₀ FStar - mu w b.S₀ X - mu w b.S₀ (FStar \ X) =
            -mu w b.S₀ (X \ FStar) := by
          linarith [mu_sub_mu w b.S₀ FStar X]
        field_simp [hden.ne']
        nlinarith [hmu']
      rw [heq]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hδ0 (mu_nonneg hw _ _)))
        hden.le
    refine ⟨⟨?_, leTop_of_le (by rw [hd', hD']; linarith) hin.2⟩,
      ⟨by rw [hD']; exact hOut, leTop_of_le (by rw [hD']; linarith) hout.2⟩,
      hnoU (by decide) (by decide) (by decide) (by decide), hnoL (by decide) (by decide)⟩
    have hsum_eq : next.d + next.D =
        st.d + st.D + f7 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F +
          f12 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F := by
      rw [hd', hD']; ring
    rw [hsum_eq]; exact hIn
  | c5_1_2_1 =>
    rcases hspec with ⟨hmu, X, hx, hIn, lout, hlout, hltOut, hsub, rfl, rfl, huin, _⟩
    have hlt12 : f7 w b.S₀ FStar ci X st.F + f12 w b.S₀ FStar ci X st.F <
        f9 w b.S₀ FStar lout ci st.D st.F + (lout - st.D) := by
      refine step_valSum_lt_f9_add hw hmu hsub (ci := ci)
        (valSum := f7 w b.S₀ FStar ci X st.F + f12 w b.S₀ FStar ci X st.F)
        (val := f12 w b.S₀ FStar ci X st.F) (by linarith) ?_
      have h12 := f12_mul ci hmu (F' := X)
      have hmu' := mu_sub_mu w b.S₀ FStar st.F
      change f12 w b.S₀ FStar ci X st.F * (mu w b.S₀ FStar - mu w b.S₀ st.F) = _ at h12
      rw [hmu', mul_sub] at h12
      rw [add_mul]; linarith
    have hlin : botLe b.lin (next.d + next.D) :=
      botLe_of_le hIn (by rw [hd', hD']; linarith)
    obtain ⟨h1, h2⟩ := step_inBound_failOut hb hlout huin hd' hD' hlin
    exact ⟨h1, h2, hnoU (by decide) (by decide) (by decide) (by decide),
      hnoL (by decide) (by decide)⟩
  | c5_2_1 =>
    rcases hspec with ⟨hmu, X, hx, lin, hlin, _, rfl, rfl, hlout, _⟩
    obtain ⟨h1, h2, h3⟩ := step_inBound_linTight hb hw hlin hin.1 hout.2 hlt hmu hlout hd' hD'
    exact ⟨h1, h2, hnoU (by decide) (by decide) (by decide) (by decide), fun _ ↦ h3⟩
  | c5_2_2_1 =>
    rcases hspec with ⟨hmu, X, hx, lin, lout, hlin, hlout, _, hltOut, hsub, rfl, rfl, huin, _⟩
    have hlt9 : lin - st.d - st.D < f9 w b.S₀ FStar lout ci st.D st.F + (lout - st.D) := by
      refine step_valSum_lt_f9_add hw hmu hsub (ci := ci) (valSum := lin - st.d - st.D)
        (val := f10 w b.S₀ FStar lin ci st.d st.D st.F) (by linarith) ?_
      have hf10 := f10_def w b.S₀ FStar lin ci st.d st.D st.F
      have hdiv : f10 w b.S₀ FStar lin ci st.d st.D st.F * mu w b.S₀ (st.F \ FStar) =
          setCost ci st.F - setCost ci FStar +
            (lin - st.d - st.D) * mu w b.S₀ (FStar \ st.F) := by
        rw [hf10, div_mul_cancel₀ _ (mu_sdiff_pos_of_mu_gt hw hmu).ne']
      linarith
    have hlin' : botLe b.lin (next.d + next.D) := by
      rw [hlin, botLe_coe, hd', hD']; linarith
    obtain ⟨h1, h2⟩ := step_inBound_failOut hb hlout huin hd' hD' hlin'
    exact ⟨h1, h2, hnoU (by decide) (by decide) (by decide) (by decide),
      hnoL (by decide) (by decide)⟩

private lemma step_setCost_next_eq {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S}
    {FStar : Finset S} {c w : S → ℝ} (hw : ∀ s, 0 < w s) {st next : AlgoState S}
    (hin : inBound b.lin b.uin (st.d + st.D)) (hout : inBound b.lout b.uout st.D)
    (hin' : inBound b.lin b.uin (next.d + next.D)) (hout' : inBound b.lout b.uout next.D)
    (hZ : ∀ Z, st.Z = some Z →
      mu w b.S₀ FStar < mu w b.S₀ Z ∧
        setCost (curCost b FStar c w st.d st.D) FStar =
          setCost (curCost b FStar c w st.d st.D) Z)
    (hX : ∀ X, st.X = some X →
      mu w b.S₀ X < mu w b.S₀ FStar ∧
        setCost (curCost b FStar c w st.d st.D) FStar =
          setCost (curCost b FStar c w st.d st.D) X)
    {case : AlgoCase} {δ Δ : ℝ}
    (hstep : algoStep oracle b FStar c w st = .cont case δ Δ next) :
    setCost (curCost b FStar c w next.d next.D) FStar =
        setCost (curCost b FStar c w next.d next.D) st.F ∧
      (∀ Z, st.Z = some Z → next.Z = some Z →
        setCost (curCost b FStar c w next.d next.D) FStar =
          setCost (curCost b FStar c w next.d next.D) Z) ∧
      (∀ X, st.X = some X → next.X = some X →
        setCost (curCost b FStar c w next.d next.D) FStar =
          setCost (curCost b FStar c w next.d next.D) X) := by
  have ⟨_, hd', hD', _, _⟩ := algoStep_cont_next_eq hstep
  have hspec := algoStep_cont_spec hstep
  let ci := curCost b FStar c w st.d st.D
  let ci' := curCost b FStar c w next.d next.D
  have hstepF : setCost ci' FStar - setCost ci' st.F =
      setCost ci FStar - setCost ci st.F -
        δ * mu w b.S₀ (FStar \ st.F) - Δ * (mu w b.S₀ FStar - mu w b.S₀ st.F) := by
    dsimp only [ci', ci]
    rw [setCost_curCost_sub_step FStar st.F c hw hin hout hin' hout', hd', hD']
    ring
  have hEqF : setCost ci' FStar = setCost ci' st.F := by
    rw [← sub_eq_zero, hstepF]
    cases case with
    | c1_eq_infeasible | c1_2_2 | c2_1_2_2 | c2_2_2_2 | c3_1_2_2 | c3_2_2_2
    | c4_1_2_2 | c4_2_2_2 | c5_1_2_2 | c5_2_2_2 => exact False.elim hspec
    | c1_1 =>
      rcases hspec with ⟨hmu, hne, rfl, rfl, _⟩
      rw [f1_mul hw _ hmu hne, hmu]; ring
    | c1_2_1 =>
      rcases hspec with ⟨hmu, hne, _, _, _, rfl, rfl, _⟩
      rw [f1_mul hw _ hmu hne, hmu]; ring
    | c2_1_1 =>
      rcases hspec with ⟨hmu, _, rfl, rfl, _⟩
      rw [f3_mul _ (sub_ne_zero.mpr hmu.ne')]; ring
    | c2_1_2_1 =>
      rcases hspec with ⟨hmu, _, _, uin, _, _, hsub, rfl, rfl, _⟩
      linarith [f4_mul_add_f5_mul hw hsub uin ci st.d st.D (F := st.F)]
    | c2_2_1 =>
      rcases hspec with ⟨hmu, _, uout, _, _, rfl, rfl, _⟩
      linarith [f6_mul hw hmu uout ci st.D (F := st.F)]
    | c2_2_2_1 =>
      rcases hspec with ⟨hmu, _, uout, uin, _, _, _, _, hsub, rfl, rfl, _⟩
      linarith [f4_mul_add_f5_mul hw hsub uin ci st.d st.D (F := st.F)]
    | c3_1_1 =>
      rcases hspec with ⟨hmu, Z, _, rfl, rfl, _⟩
      linarith [f8_mul (w := w) (S₀ := b.S₀) (FStar := FStar) (F' := st.F) (F''' := Z) ci hmu]
    | c3_1_2_1 =>
      rcases hspec with ⟨hmu, _, _, _, uin, _, _, hsub, rfl, rfl, _⟩
      linarith [f4_mul_add_f5_mul hw hsub uin ci st.d st.D (F := st.F)]
    | c3_2_1 =>
      rcases hspec with ⟨hmu, _, _, uout, _, _, rfl, rfl, _⟩
      linarith [f6_mul hw hmu uout ci st.D (F := st.F)]
    | c3_2_2_1 =>
      rcases hspec with ⟨hmu, _, _, uout, uin, _, _, _, _, hsub, rfl, rfl, _⟩
      linarith [f4_mul_add_f5_mul hw hsub uin ci st.d st.D (F := st.F)]
    | c4_1_1 =>
      rcases hspec with ⟨hmu, _, rfl, rfl, _⟩
      rw [f3_mul _ (sub_ne_zero.mpr hmu.ne)]; ring
    | c4_1_2_1 =>
      rcases hspec with ⟨hmu, _, _, lout, _, _, hsub, rfl, rfl, _⟩
      linarith [f9_mul hw hsub lout ci st.D (F := st.F)]
    | c4_2_1 =>
      rcases hspec with ⟨hmu, _, lin, _, _, rfl, rfl, _⟩
      linarith [f10_mul_add_f11_mul hw hmu lin ci st.d st.D (F := st.F)]
    | c4_2_2_1 =>
      rcases hspec with ⟨hmu, _, lin, lout, _, _, _, _, hsub, rfl, rfl, _⟩
      linarith [f9_mul hw hsub lout ci st.D (F := st.F)]
    | c5_1_1 =>
      rcases hspec with ⟨hmu, X, _, rfl, rfl, _⟩
      linarith [f12_mul (w := w) (S₀ := b.S₀) (FStar := FStar) (F' := X) (F''' := st.F) ci hmu]
    | c5_1_2_1 =>
      rcases hspec with ⟨hmu, _, _, _, lout, _, _, hsub, rfl, rfl, _⟩
      linarith [f9_mul hw hsub lout ci st.D (F := st.F)]
    | c5_2_1 =>
      rcases hspec with ⟨hmu, _, _, lin, _, _, rfl, rfl, _⟩
      linarith [f10_mul_add_f11_mul hw hmu lin ci st.d st.D (F := st.F)]
    | c5_2_2_1 =>
      rcases hspec with ⟨hmu, _, _, lin, lout, _, _, _, _, hsub, rfl, rfl, _⟩
      linarith [f9_mul hw hsub lout ci st.D (F := st.F)]
  refine ⟨hEqF, ?_, ?_⟩
  · intro Z hz hnz
    rcases algoStep_cont_Z_mem hstep with hnone | ⟨_, hZF⟩ | ⟨rfl, _, _⟩
    · rw [hnone] at hnz; cases hnz
    · rw [hZF, Option.some.injEq] at hnz; subst hnz; exact hEqF
    · rcases hspec with ⟨hmu, Z', hz', rfl, rfl, _⟩
      rw [hz] at hz'; cases hz'
      obtain ⟨hZmu, hZeq⟩ := hZ Z hz
      have hf8 := (claim_inv_min_cost_span_reformulating_Delta_iplusone hw ci hmu hZmu).1
      rw [← sub_eq_zero]
      change setCost ci' FStar - setCost ci' Z = 0
      dsimp only [ci', ci]
      rw [setCost_curCost_sub_step FStar Z c hw hin hout hin' hout', hd', hD']
      rw [add_sub_cancel_left, add_sub_cancel_left, hf8]
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hZmu.ne)]
      linarith [hZeq]
  · intro X hx hnx
    rcases algoStep_cont_X_mem hstep with hnone | ⟨_, hXF⟩ | ⟨rfl, _, _⟩
    · rw [hnone] at hnx; cases hnx
    · rw [hXF, Option.some.injEq] at hnx; subst hnx; exact hEqF
    · rcases hspec with ⟨hmu, X', hx', rfl, rfl, _⟩
      rw [hx] at hx'; cases hx'
      obtain ⟨hXmu, hXeq⟩ := hX X hx
      have hf12 := (claim_inv_min_cost_span_reformulating_Delta_iplusone hw ci hXmu hmu).2
      rw [← sub_eq_zero]
      change setCost ci' FStar - setCost ci' X = 0
      dsimp only [ci', ci]
      rw [setCost_curCost_sub_step FStar X c hw hin hout hin' hout', hd', hD']
      rw [add_sub_cancel_left, add_sub_cancel_left, hf12]
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hXmu.ne')]
      linarith [hXeq]

end InvariantsAndClaims

/-! ### Trace invariants, Lemmas 4 & 9, Claims 14–16, and infeasibility soundness -/

section TraceAndSoundness

variable {S : Type*} [DecidableEq S]

/-- Inductive trace invariant maintained at every running state of `algoTrace`. -/
def AlgoStateInv (ℱ : Set (Finset S)) (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) (st : AlgoState S) : Prop :=
  inBound b.lin b.uin (st.d + st.D) ∧
    inBound b.lout b.uout st.D ∧
    initDelta b ≤ st.d ∧
    st.F = oracle (curCost b FStar c w st.d st.D) ∧
    (∀ X, st.X = some X →
      X ∈ ℱ ∧ mu w b.S₀ X < mu w b.S₀ FStar ∧
        setCost (curCost b FStar c w st.d st.D) FStar =
          setCost (curCost b FStar c w st.d st.D) X) ∧
    (∀ Y, st.Y = some Y →
      Y ∈ ℱ ∧ mu w b.S₀ Y = mu w b.S₀ FStar ∧ Y \ b.S₀ ≠ FStar \ b.S₀ ∧
        setCost (curCost b FStar c w st.d st.D) FStar ≤
          setCost (curCost b FStar c w st.d st.D) Y) ∧
    (∀ Z, st.Z = some Z →
      Z ∈ ℱ ∧ mu w b.S₀ FStar < mu w b.S₀ Z ∧
        setCost (curCost b FStar c w st.d st.D) FStar =
          setCost (curCost b FStar c w st.d st.D) Z)

lemma algoStateInv_def (ℱ : Set (Finset S)) (oracle : (S → ℝ) → Finset S) (b : SpecLUBounds S)
    (FStar : Finset S) (c w : S → ℝ) (st : AlgoState S) :
    AlgoStateInv ℱ oracle b FStar c w st =
      (inBound b.lin b.uin (st.d + st.D) ∧
        inBound b.lout b.uout st.D ∧
        initDelta b ≤ st.d ∧
        st.F = oracle (curCost b FStar c w st.d st.D) ∧
        (∀ X, st.X = some X →
          X ∈ ℱ ∧ mu w b.S₀ X < mu w b.S₀ FStar ∧
            setCost (curCost b FStar c w st.d st.D) FStar =
              setCost (curCost b FStar c w st.d st.D) X) ∧
        (∀ Y, st.Y = some Y →
          Y ∈ ℱ ∧ mu w b.S₀ Y = mu w b.S₀ FStar ∧ Y \ b.S₀ ≠ FStar \ b.S₀ ∧
            setCost (curCost b FStar c w st.d st.D) FStar ≤
              setCost (curCost b FStar c w st.d st.D) Y) ∧
        (∀ Z, st.Z = some Z →
          Z ∈ ℱ ∧ mu w b.S₀ FStar < mu w b.S₀ Z ∧
            setCost (curCost b FStar c w st.d st.D) FStar =
              setCost (curCost b FStar c w st.d st.D) Z)) := rfl

@[simp, grind =] lemma algoStateInv_iff {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ} {st : AlgoState S} :
    AlgoStateInv ℱ oracle b FStar c w st ↔
      inBound b.lin b.uin (st.d + st.D) ∧
        inBound b.lout b.uout st.D ∧
        initDelta b ≤ st.d ∧
        st.F = oracle (curCost b FStar c w st.d st.D) ∧
        (∀ X, st.X = some X →
          X ∈ ℱ ∧ mu w b.S₀ X < mu w b.S₀ FStar ∧
            setCost (curCost b FStar c w st.d st.D) FStar =
              setCost (curCost b FStar c w st.d st.D) X) ∧
        (∀ Y, st.Y = some Y →
          Y ∈ ℱ ∧ mu w b.S₀ Y = mu w b.S₀ FStar ∧ Y \ b.S₀ ≠ FStar \ b.S₀ ∧
            setCost (curCost b FStar c w st.d st.D) FStar ≤
              setCost (curCost b FStar c w st.d st.D) Y) ∧
        (∀ Z, st.Z = some Z →
          Z ∈ ℱ ∧ mu w b.S₀ FStar < mu w b.S₀ Z ∧
            setCost (curCost b FStar c w st.d st.D) FStar =
              setCost (curCost b FStar c w st.d st.D) Z) := Iff.rfl

private lemma algoStateInv_step {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {st : AlgoState S} (hinv : AlgoStateInv ℱ oracle b FStar c w st)
    {case : AlgoCase} {δ Δ : ℝ} {next : AlgoState S}
    (hstep : algoStep oracle b FStar c w st = .cont case δ Δ next) :
    AlgoStateInv ℱ oracle b FStar c w next := by
  obtain ⟨hin, hout, hd0, hF, hX, hY, hZ⟩ := hinv
  have hZ' : ∀ Z, st.Z = some Z →
      mu w b.S₀ FStar < mu w b.S₀ Z ∧
        setCost (curCost b FStar c w st.d st.D) FStar =
          setCost (curCost b FStar c w st.d st.D) Z := fun Z hz ↦ ⟨(hZ Z hz).2.1, (hZ Z hz).2.2⟩
  have hX' : ∀ X, st.X = some X →
      mu w b.S₀ X < mu w b.S₀ FStar ∧
        setCost (curCost b FStar c w st.d st.D) FStar =
          setCost (curCost b FStar c w st.d st.D) X := fun X hx ↦ ⟨(hX X hx).2.1, (hX X hx).2.2⟩
  obtain ⟨_, hd', hD', hnextF, _⟩ := algoStep_cont_next_eq hstep
  obtain ⟨hδ0, _, _, _⟩ := step_nonneg_of_delta hw hZ' hX' hstep
  obtain ⟨hin', hout', _, _⟩ := step_deltas_stay_in_intervals hb hw hin hout hZ' hX' hstep
  obtain ⟨hEqF, hEqZ, hEqX⟩ :=
    step_setCost_next_eq hw hin hout hin' hout' hZ' hX' hstep
  have hstF_mem : st.F ∈ ℱ := by rw [hF]; exact (hor _).1
  refine ⟨hin', hout', hd0.trans (by rw [hd']; linarith), hnextF, ?_, ?_, ?_⟩
  · intro X hnx
    rcases algoStep_cont_X_mem hstep with hnone | ⟨hmu, hXF⟩ | ⟨_, _, hXX⟩
    · rw [hnone] at hnx; cases hnx
    · rw [hXF, Option.some.injEq] at hnx; subst hnx; exact ⟨hstF_mem, hmu, hEqF⟩
    · have hx : st.X = some X := by rw [← hXX, hnx]
      exact ⟨(hX X hx).1, (hX X hx).2.1, hEqX X hx hnx⟩
  · intro Y hny
    rcases algoStep_cont_Y_mem hstep with ⟨_, hmu, hne, hYF⟩ | hYY
    · rw [hYF, Option.some.injEq] at hny; subst hny; exact ⟨hstF_mem, hmu, hne, hEqF.le⟩
    · have hy : st.Y = some Y := by rw [← hYY, hny]
      obtain ⟨hYmem, hYmu, hYne, hYle⟩ := hY Y hy
      refine ⟨hYmem, hYmu, hYne, ?_⟩
      rw [← sub_nonpos, setCost_curCost_sub_step FStar Y c hw hin hout hin' hout', hd', hD']
      have h1 : setCost (curCost b FStar c w st.d st.D) FStar -
          setCost (curCost b FStar c w st.d st.D) Y ≤ 0 := sub_nonpos.mpr hYle
      have h2 : 0 ≤ δ * mu w b.S₀ (FStar \ Y) := mul_nonneg hδ0 (mu_nonneg hw _ _)
      rw [add_sub_cancel_left, add_sub_cancel_left, hYmu, sub_self, mul_zero, sub_zero]
      linarith
  · intro Z hnz
    rcases algoStep_cont_Z_mem hstep with hnone | ⟨hmu, hZF⟩ | ⟨_, _, hZZ⟩
    · rw [hnone] at hnz; cases hnz
    · rw [hZF, Option.some.injEq] at hnz; subst hnz; exact ⟨hstF_mem, hmu, hEqF⟩
    · have hz : st.Z = some Z := by rw [← hZZ, hnz]
      exact ⟨(hZ Z hz).1, (hZ Z hz).2.1, hEqZ Z hz hnz⟩

/-- Preservation of `AlgoStateInv` along `algoTrace`, and bound-satisfaction when `.optimal`. -/
theorem algoTrace_invariant {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle) (i : ℕ) :
    (∀ st, algoTrace oracle b FStar c w i = .running st → AlgoStateInv ℱ oracle b FStar c w st) ∧
      (∀ d D, algoTrace oracle b FStar c w i = .optimal d D →
        inBound b.lin b.uin (d + D) ∧ inBound b.lout b.uout D ∧ initDelta b ≤ d ∧
          (FStar ∈ ℱ →
            IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w)
              (canonDev FStar w (b.lower FStar w) (b.upper FStar w) d D))) := by
  induction i with
  | zero =>
    refine ⟨fun st h ↦ ?_, fun d D h ↦ by simp at h⟩
    rw [algoTrace_zero, AlgoRunState.running.injEq] at h
    subst h
    exact ⟨initDelta_add_initDeltaShift_inBound_interval hb, initDeltaShift_inBound_interval hb,
      le_rfl, rfl, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | succ i ih =>
    obtain ⟨ihR, ihO⟩ := ih
    refine ⟨fun st' h ↦ ?_, fun d D h ↦ ?_⟩
    · rw [algoTrace_succ] at h
      cases ht : algoTrace oracle b FStar c w i with
      | optimal _ _ => rw [ht] at h; simp at h
      | infeasible => rw [ht] at h; simp at h
      | running st =>
        rw [ht] at h
        dsimp only at h
        cases hs : algoStep oracle b FStar c w st with
        | optimal _ _ => rw [hs] at h; simp at h
        | infeasible _ => rw [hs] at h; simp at h
        | cont case δ Δ next =>
          rw [hs] at h
          dsimp only at h
          rw [AlgoRunState.running.injEq] at h
          subst h
          exact algoStateInv_step hb hw hor (ihR st ht) hs
    · rw [algoTrace_succ] at h
      cases ht : algoTrace oracle b FStar c w i with
      | optimal _ _ =>
        rw [ht] at h; dsimp only at h; rw [AlgoRunState.optimal.injEq] at h
        rcases h with ⟨rfl, rfl⟩; exact ihO _ _ ht
      | infeasible => rw [ht] at h; simp at h
      | running st =>
        rw [ht] at h; dsimp only at h
        cases hs : algoStep oracle b FStar c w st with
        | cont _ _ _ _ => rw [hs] at h; simp at h
        | infeasible _ => rw [hs] at h; simp at h
        | optimal d' D' =>
          rw [hs] at h; dsimp only at h; rw [AlgoRunState.optimal.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hcost, rfl, rfl⟩ := algoStep_optimal_iff.mp hs
          obtain ⟨hin, hout, hd0, hF, _⟩ := ihR st ht
          refine ⟨hin, hout, hd0, fun hFStar ↦ ?_⟩
          refine ⟨⟨hFStar, fun F hFmem ↦ ?_⟩,
            inBound_canonDev FStar w (botLeTop_specInterval hb FStar hw) _ _⟩
          have hopt := (hor (curCost b FStar c w st.d st.D)).2 F hFmem
          rw [← hF] at hopt
          exact hcost.trans hopt

/-- Monotonicity of `st.d` across any two running indices `i ≤ j` of `algoTrace`. -/
theorem algoTrace_mono_d {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle) :
    ∀ {i j : ℕ}, i ≤ j → ∀ {sti stj : AlgoState S},
      algoTrace oracle b FStar c w i = .running sti →
      algoTrace oracle b FStar c w j = .running stj →
      sti.d ≤ stj.d
  | i, 0, hij, sti, stj, hi, hj => by
    obtain rfl : i = 0 := Nat.le_zero.mp hij
    rw [hi, AlgoRunState.running.injEq] at hj
    rw [hj]
  | i, j + 1, hij, sti, stj, hi, hj => by
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · rw [hi, AlgoRunState.running.injEq] at hj
      rw [hj]
    · have hij' : i ≤ j := Nat.lt_succ_iff.mp hlt
      rw [algoTrace_succ] at hj
      cases ht : algoTrace oracle b FStar c w j with
      | optimal _ _ => rw [ht] at hj; simp at hj
      | infeasible => rw [ht] at hj; simp at hj
      | running st =>
        rw [ht] at hj
        dsimp only at hj
        cases hs : algoStep oracle b FStar c w st with
        | optimal _ _ => rw [hs] at hj; simp at hj
        | infeasible _ => rw [hs] at hj; simp at hj
        | cont case δ Δ next =>
          rw [hs] at hj
          dsimp only at hj
          rw [AlgoRunState.running.injEq] at hj
          subst hj
          have hinv := (algoTrace_invariant hb hw hor j).1 st ht
          have ⟨hδ0, _⟩ := step_nonneg_of_delta hw
            (fun Z hz ↦ ⟨(hinv.2.2.2.2.2.2 Z hz).2.1, (hinv.2.2.2.2.2.2 Z hz).2.2⟩)
            (fun X hx ↦ ⟨(hinv.2.2.2.2.1 X hx).2.1, (hinv.2.2.2.2.1 X hx).2.2⟩) hs
          have hdi := algoTrace_mono_d hb hw hor hij' hi ht
          rw [(algoStep_cont_next_eq hs).2.1]
          linarith

/-- At any running state `st` of `algoTrace` where `algoStep` continues to `next`, the updated
modified cost `curCost b FStar c w next.d next.D` assigns equal set cost to `FStar` and `st.F`. -/
theorem lemma_inv_min_cost_span_correction {ℱ : Set (Finset S)} {oracle : (S → ℝ) → Finset S}
    {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {i : ℕ} {st next : AlgoState S} {case : AlgoCase} {δ Δ : ℝ}
    (hi : algoTrace oracle b FStar c w i = .running st)
    (hstep : algoStep oracle b FStar c w st = .cont case δ Δ next) :
    setCost (curCost b FStar c w next.d next.D) FStar =
      setCost (curCost b FStar c w next.d next.D) st.F := by
  have hinv := (algoTrace_invariant hb hw hor i).1 st hi
  have hinv' := algoStateInv_step hb hw hor hinv hstep
  exact (step_setCost_next_eq hw hinv.1 hinv.2.1 hinv'.1 hinv'.2.1
    (fun Z hz ↦ ⟨(hinv.2.2.2.2.2.2 Z hz).2.1, (hinv.2.2.2.2.2.2 Z hz).2.2⟩)
    (fun X hx ↦ ⟨(hinv.2.2.2.2.1 X hx).2.1, (hinv.2.2.2.2.1 X hx).2.2⟩) hstep).1

/-- Cached sets `Z` and `X` remain tied in modified cost with `FStar` across any continuing
transition of `algoStep` that preserves a cached set in `next.Z` or `next.X`. -/
theorem claim_inv_min_cost_span_correction_for_a_pair {ℱ : Set (Finset S)}
    {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {i : ℕ} {st : AlgoState S} (hi : algoTrace oracle b FStar c w i = .running st) :
    (mu w b.S₀ st.F < mu w b.S₀ FStar →
      ∀ Z, st.Z = some Z →
        ∀ next case δ Δ, algoStep oracle b FStar c w st = .cont case δ Δ next →
          ∀ Z', next.Z = some Z' →
            setCost (curCost b FStar c w next.d next.D) FStar =
              setCost (curCost b FStar c w next.d next.D) Z') ∧
    (mu w b.S₀ FStar < mu w b.S₀ st.F →
      ∀ X, st.X = some X →
        ∀ next case δ Δ, algoStep oracle b FStar c w st = .cont case δ Δ next →
          ∀ X', next.X = some X' →
            setCost (curCost b FStar c w next.d next.D) FStar =
              setCost (curCost b FStar c w next.d next.D) X') := by
  have hinv := (algoTrace_invariant hb hw hor i).1 st hi
  refine ⟨fun _ Z _ next case δ Δ hstep Z' hnZ ↦ ?_, fun _ X _ next case δ Δ hstep X' hnX ↦ ?_⟩
  · exact ((algoStateInv_step hb hw hor hinv hstep).2.2.2.2.2.2 Z' hnZ).2.2
  · exact ((algoStateInv_step hb hw hor hinv hstep).2.2.2.2.1 X' hnX).2.2

/-- At every running state `st` of `algoTrace`, any cached set `Z` in `st.Z` or `X` in `st.X` has
the same current modified cost `curCost b FStar c w st.d st.D` as `FStar`. -/
theorem claim_inv_min_cost_span_correction_for_a_pair_v2 {ℱ : Set (Finset S)}
    {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {i : ℕ} {st : AlgoState S} (hi : algoTrace oracle b FStar c w i = .running st) :
    (∀ Z, st.Z = some Z →
      setCost (curCost b FStar c w st.d st.D) FStar =
        setCost (curCost b FStar c w st.d st.D) Z) ∧
    (∀ X, st.X = some X →
      setCost (curCost b FStar c w st.d st.D) FStar =
        setCost (curCost b FStar c w st.d st.D) X) := by
  have hinv := (algoTrace_invariant hb hw hor i).1 st hi
  exact ⟨fun Z hz ↦ (hinv.2.2.2.2.2.2 Z hz).2.2, fun X hx ↦ (hinv.2.2.2.2.1 X hx).2.2⟩

/-- Along any continuing step of `algoTrace`, `0 ≤ initDelta b` and `0 ≤ δ`, with `δ = 0` iff
`case = .c2_1_1` or `case = .c4_1_1`, `0 < Δ` when `case = .c2_1_1`, and `Δ < 0` when
`case = .c4_1_1`. -/
theorem claim_inv_min_cost_span_nonneg_of_delta {ℱ : Set (Finset S)}
    {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {i : ℕ} {st : AlgoState S} (hi : algoTrace oracle b FStar c w i = .running st)
    {case : AlgoCase} {δ Δ : ℝ} {next : AlgoState S}
    (hstep : algoStep oracle b FStar c w st = .cont case δ Δ next) :
    0 ≤ initDelta b ∧ 0 ≤ δ ∧ (δ = 0 ↔ case = .c2_1_1 ∨ case = .c4_1_1) ∧
      (case = .c2_1_1 → 0 < Δ) ∧ (case = .c4_1_1 → Δ < 0) := by
  have hinv := (algoTrace_invariant hb hw hor i).1 st hi
  exact ⟨initDelta_nonneg b,
    step_nonneg_of_delta hw
      (fun Z hz ↦ ⟨(hinv.2.2.2.2.2.2 Z hz).2.1, (hinv.2.2.2.2.2.2 Z hz).2.2⟩)
      (fun X hx ↦ ⟨(hinv.2.2.2.2.1 X hx).2.1, (hinv.2.2.2.2.1 X hx).2.2⟩) hstep⟩

/-- Under `IsSpecInterval b`, every running state `st` of `algoTrace` and any continuing successor
`next` satisfy `inBound b.lin b.uin (d + D)` and `inBound b.lout b.uout D`, attaining exact upper
bound `b.uin` in `.c2_1_2_1/.c2_2_2_1/.c3_1_2_1/.c3_2_2_1` and lower bound `b.lin` in
`.c4_2_1/.c5_2_1`. -/
theorem lemma_inv_min_cost_span_deltas_stay_in_the_intervals_interval {ℱ : Set (Finset S)}
    {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecInterval b) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {i : ℕ} {st : AlgoState S} (hi : algoTrace oracle b FStar c w i = .running st) :
    inBound b.lin b.uin (st.d + st.D) ∧ inBound b.lout b.uout st.D ∧
      (∀ {case : AlgoCase} {δ Δ : ℝ} {next : AlgoState S},
        algoStep oracle b FStar c w st = .cont case δ Δ next →
        inBound b.lin b.uin (next.d + next.D) ∧ inBound b.lout b.uout next.D ∧
          ((case = .c2_1_2_1 ∨ case = .c2_2_2_1 ∨ case = .c3_1_2_1 ∨ case = .c3_2_2_1) →
            ((next.d + next.D : ℝ) : WithTop ℝ) = b.uin) ∧
          ((case = .c4_2_1 ∨ case = .c5_2_1) →
            ((next.d + next.D : ℝ) : WithBot ℝ) = b.lin)) := by
  have hinv := (algoTrace_invariant hb hw hor i).1 st hi
  refine ⟨hinv.1, hinv.2.1, fun hstep ↦ ?_⟩
  exact step_deltas_stay_in_intervals hb hw hinv.1 hinv.2.1
    (fun Z hz ↦ ⟨(hinv.2.2.2.2.2.2 Z hz).2.1, (hinv.2.2.2.2.2.2 Z hz).2.2⟩)
    (fun X hx ↦ ⟨(hinv.2.2.2.2.1 X hx).2.1, (hinv.2.2.2.2.1 X hx).2.2⟩) hstep

/-- Under `IsSpecLU b FStar`, every running state `st` of `algoTrace` and any continuing successor
`next` keep `d + D` inside `[b.lin, b.uin]` and `D` inside `[b.lout, b.uout]`, with exact equality
at `b.uin` in `.c2_1_2_1/.c2_2_2_1/.c3_1_2_1/.c3_2_2_1` and at `b.lin` in `.c4_2_1/.c5_2_1`. -/
theorem lemma_inv_min_cost_span_deltas_stay_in_the_intervals {ℱ : Set (Finset S)}
    {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    (hb : IsSpecLU b FStar) (hw : ∀ s, 0 < w s) (hor : IsMinOracle ℱ oracle)
    {i : ℕ} {st : AlgoState S} (hi : algoTrace oracle b FStar c w i = .running st) :
    inBound b.lin b.uin (st.d + st.D) ∧ inBound b.lout b.uout st.D ∧
      (∀ {case : AlgoCase} {δ Δ : ℝ} {next : AlgoState S},
        algoStep oracle b FStar c w st = .cont case δ Δ next →
        inBound b.lin b.uin (next.d + next.D) ∧ inBound b.lout b.uout next.D ∧
          ((case = .c2_1_2_1 ∨ case = .c2_2_2_1 ∨ case = .c3_1_2_1 ∨ case = .c3_2_2_1) →
            ((next.d + next.D : ℝ) : WithTop ℝ) = b.uin) ∧
          ((case = .c4_2_1 ∨ case = .c5_2_1) →
            ((next.d + next.D : ℝ) : WithBot ℝ) = b.lin)) :=
  lemma_inv_min_cost_span_deltas_stay_in_the_intervals_interval hb.isSpecInterval hw hor hi

end TraceAndSoundness

end Papers.arxiv_2302_13414
