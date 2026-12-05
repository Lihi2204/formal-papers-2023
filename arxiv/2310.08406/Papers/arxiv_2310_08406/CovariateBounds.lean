module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Numair Sani, Atalanti A. Mastakouri,
   "Tightening Bounds on Probabilities of Causation By Merging Datasets", arXiv:2310.08406 (v1),
   https://arxiv.org/abs/2310.08406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08406.MaxOperatorDelta
public import Papers.arxiv_2310_08406.MaxOperatorGamma
public import Papers.arxiv_2310_08406.ScmRealization

/-!
# Covariate-Stratified Bounds and Experimental-Observational Merging

This module formalizes Section 6 of `arXiv:2310.08406v1` under standard Lean axioms:
Theorem 4 (`thm:covariate-instrument-bounds`, Eq. `eq:trident-bounds-main`), the Dawid Eq. (2)
rewrites over discrete confounders $C$, Lemma 5 (`lem:joint-bound-tightening-conditions`,
containment and exact strict-tightening conditions), and Theorem 6
(`thm:experimental-observational-bounds`) with repaired lower bound, exact minimax attainment
via constructive SCM realizations, and upper-bound tightening characterizations.

## Main declarations

- `thm4_covariate_instrument_bounds`
- `trident_dawidLowerBound_C_eq`, `trident_dawidUpperDefect_C_eq`, `trident_dawidUpper_C_eq`
- `lem5_containment`, `lem5_lower_strict_iff`, `lem5_upper_strict_iff`
- `thm6_experimental_observational_bounds`, `thm6_experimental_observational_sharp`
- `thm6_lower_eq_dawidLowerBound_C`, `thm6_upper_le_dawidUpper_C`,
  `mergedTrident_upper_lt_dawid_iff`, `exists_stratum_extreme_not_all_of_thm6_tighter`

## Source correspondence

- `sections/merging-observational-experimental.tex`: Theorem 4, Lemma 5, Theorem 6, and
  tightening discussion (L65).
- `Appendix/appendix_main.tex`: Proofs of Theorem 4, Lemma 5, and Theorem 6 (L2015--2238).

## Formalization Notes

- In Theorem 6 (`\label{thm:experimental-observational-bounds}`,
  `sections/merging-observational-experimental.tex` L58), $P^T(Z = 0 \mid X = 1, C)$ in $\Delta$
  is a typographical slip for $P^T(Z = 1 \mid X = 0, C)$ (which equals Dawid's Eq. (2) lower
  bound as noted in L65; formalized with the repaired `T.pTC false c` term).
- In Lemma 5 (`\label{lem:joint-bound-tightening-conditions}`, L34), "sometimes, but not all
  the time, greater" requires both strict inequalities in a stratum $c$ (formalized in
  `lem5_lower_strict_iff` and `lem5_upper_strict_iff`).
- In Section 6 (L65), the prose condition "at least one $p^E_{1iC}$, but not all, is greater
  than ... or less than ..." is necessary (`exists_stratum_extreme_not_all_of_thm6_tighter`),
  while `mergedTrident_upper_lt_dawid_iff` gives the exact necessary and sufficient condition.
-/

namespace Papers.arxiv_2310_08406

open MeasureTheory ProbabilityTheory Set

public section

section PrivateHelpers

private lemma sub_max_zero_sub_eq_min (a b : ℝ) : a - max 0 (a - b) = min a b := by
  rw [max_def, min_def]
  split_ifs <;> linarith

private lemma sub_max_add_eq_min (pT11 pT10 A B : ℝ) :
    pT11 - max A (pT11 + pT10 - 1 + B) = min (pT11 - A) ((1 - pT10) - B) := by
  rw [max_def, min_def]
  split_ifs <;> linarith

private lemma max_zero_sum_le_sum_max_zero {ι : Type*} [Fintype ι] {w d : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    max 0 (∑ i : ι, w i * d i) ≤ ∑ i : ι, w i * max 0 (d i) :=
  max_le (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (le_max_left 0 _))
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_max_right 0 _) (hw i))

private lemma sum_pos_iff_exists_pos_of_nonneg {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) :
    0 < ∑ i : ι, f i ↔ ∃ i, 0 < f i := by
  constructor
  · intro hpos
    by_contra hne
    push Not at hne
    have hle : ∑ i : ι, f i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hne i
    linarith
  · rintro ⟨i, hi⟩
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ ↦ hf j) (Finset.mem_univ i))

private lemma weighted_sum_lt_iff_exists_lt {ι : Type*} [Fintype ι] {w f g : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hfg : ∀ i, f i ≤ g i) :
    (∑ i : ι, w i * f i) < (∑ i : ι, w i * g i) ↔ ∃ i, f i < g i := by
  have hdiff : (∑ i : ι, w i * g i) - (∑ i : ι, w i * f i) = ∑ i : ι, w i * (g i - f i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← sub_pos, hdiff,
    sum_pos_iff_exists_pos_of_nonneg fun i ↦ mul_nonneg (hw i).le (sub_nonneg.mpr (hfg i))]
  refine exists_congr fun i ↦ ?_
  rw [mul_pos_iff_of_pos_left (hw i), sub_pos]

private lemma max_zero_sum_lt_sum_max_zero_iff {ι : Type*} [Fintype ι] {w d : ι → ℝ}
    (hw : ∀ i, 0 < w i) :
    max 0 (∑ i : ι, w i * d i) < (∑ i : ι, w i * max 0 (d i)) ↔
      (∃ i, 0 < d i) ∧ (∃ j, d j < 0) := by
  let A : ℝ := ∑ i : ι, w i * max 0 (d i)
  let B : ℝ := ∑ i : ι, w i * max 0 (-d i)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (le_max_left 0 _)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (le_max_left 0 _)
  have hsum : ∑ i : ι, w i * d i = A - B := by
    have hsplit (i : ι) : d i = max 0 (d i) - max 0 (-d i) := by
      rcases le_total 0 (d i) with hi | hi
      · rw [max_eq_right hi, max_eq_left (by linarith), sub_zero]
      · rw [max_eq_left hi, max_eq_right (by linarith), zero_sub, neg_neg]
    calc ∑ i : ι, w i * d i
        = ∑ i : ι, (w i * max 0 (d i) - w i * max 0 (-d i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← mul_sub, ← hsplit i]
      _ = A - B := by rw [Finset.sum_sub_distrib]
  have hAB : max 0 (A - B) < A ↔ 0 < A ∧ 0 < B := by
    constructor
    · intro hlt
      exact ⟨lt_of_le_of_lt (le_max_left 0 _) hlt,
        by have := lt_of_le_of_lt (le_max_right 0 _) hlt; linarith⟩
    · rintro ⟨hA, hB⟩
      exact max_lt hA (by linarith)
  have hA_iff : 0 < A ↔ ∃ i, 0 < d i := by
    rw [show A = ∑ i : ι, w i * max 0 (d i) from rfl,
      sum_pos_iff_exists_pos_of_nonneg fun i ↦ mul_nonneg (hw i).le (le_max_left 0 _)]
    refine exists_congr fun i ↦ ?_
    rw [mul_pos_iff_of_pos_left (hw i), lt_max_iff]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ absurd h0 (lt_irrefl 0)) id, Or.inr⟩
  have hB_iff : 0 < B ↔ ∃ j, d j < 0 := by
    rw [show B = ∑ j : ι, w j * max 0 (-d j) from rfl,
      sum_pos_iff_exists_pos_of_nonneg fun j ↦ mul_nonneg (hw j).le (le_max_left 0 _)]
    refine exists_congr fun j ↦ ?_
    rw [mul_pos_iff_of_pos_left (hw j), lt_max_iff, neg_pos]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ absurd h0 (lt_irrefl 0)) id, Or.inr⟩
  change max 0 (∑ i : ι, w i * d i) < A ↔ _
  rw [hsum, hAB, hA_iff, hB_iff]

private lemma trident_pTC_diff_eq {N M_dim : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {𝒰 : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰 v)] (S : TridentSCM N M_dim Ω 𝒰)
    (c : Fin (M_dim + 1)) :
    S.pTC true c - S.pTC false c =
      ∑ i : Fin (N + 1), S.pY i * (S.zCond true i c - S.zCond false i c) := by
  rw [S.pTC_eq_sum true c, S.pTC_eq_sum false c, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm

private lemma trident_pTC_compl_diff_eq {N M_dim : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {𝒰 : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰 v)] (S : TridentSCM N M_dim Ω 𝒰)
    (c : Fin (M_dim + 1)) :
    S.pTC true c - (1 - S.pTC false c) =
      ∑ i : Fin (N + 1), S.pY i * (S.zCond true i c - (1 - S.zCond false i c)) := by
  have hsum : ∑ i : Fin (N + 1), S.pY i = 1 := S.standing_bounds.2.2.1
  rw [S.pTC_eq_sum true c, S.pTC_eq_sum false c]
  calc (∑ i, S.pY i * S.zCond true i c) - (1 - ∑ i, S.pY i * S.zCond false i c)
      = (∑ i, S.pY i * S.zCond true i c) -
          ((∑ i, S.pY i) - ∑ i, S.pY i * S.zCond false i c) := by rw [hsum]
    _ = ∑ i, S.pY i * (S.zCond true i c - (1 - S.zCond false i c)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma trident_pTC_bounds {N M_dim : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {𝒰 : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰 v)] (S : TridentSCM N M_dim Ω 𝒰)
    (b : Bool) (c : Fin (M_dim + 1)) :
    0 ≤ S.pTC b c ∧ S.pTC b c ≤ 1 := by
  have := S.prob
  have : IsProbabilityMeasure (S.P[|{ω | S.X ω = b ∧ S.C ω = c}]) :=
    cond_isProbabilityMeasure (S.pos_inter_X_C b c)
  rw [S.pTC_def]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

private lemma phiTerm_pos_iff {qx pyi pEi : ℝ} (hq0 : 0 < qx) (hq1 : qx < 1)
    (hpy : 0 < pyi) :
    0 < phiTerm qx pyi pEi ↔ max (1 - qx) qx < pEi := by
  have hm_pos : 0 < min (1 - qx) qx := lt_min (sub_pos.mpr hq1) hq0
  rw [phiTerm_def]
  split_ifs with h
  · constructor
    · intro hpos
      refine lt_of_le_of_ne h ?_
      intro heq
      rw [← heq, sub_self, mul_zero, zero_div] at hpos
      exact lt_irrefl 0 hpos
    · intro hlt
      exact div_pos (mul_pos hpy (sub_pos.mpr hlt)) hm_pos
  · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun hlt ↦ absurd hlt.le h⟩

private lemma thetaTerm_pos_iff {qx pyi pEi : ℝ} (hq0 : 0 < qx) (hq1 : qx < 1)
    (hpy : 0 < pyi) :
    0 < thetaTerm qx pyi pEi ↔ pEi < min (1 - qx) qx := by
  have hm_pos : 0 < min (1 - qx) qx := lt_min (sub_pos.mpr hq1) hq0
  rw [thetaTerm_def]
  split_ifs with h
  · constructor
    · intro hpos
      refine lt_of_le_of_ne h ?_
      intro heq
      rw [heq, sub_self, mul_zero, zero_div] at hpos
      exact lt_irrefl 0 hpos
    · intro hlt
      exact div_pos (mul_pos hpy (sub_pos.mpr hlt)) hm_pos
  · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun hlt ↦ absurd hlt.le h⟩

private lemma min_sub_lt_min_iff {a b A B : ℝ} :
    min (a - A) (b - B) < min a b ↔ (0 < A ∧ a - A < b) ∨ (0 < B ∧ b - B < a) := by
  constructor
  · intro hlt
    rcases min_lt_iff.mp hlt with ha | hb
    · exact Or.inl ⟨by linarith [(lt_min_iff.mp ha).1], (lt_min_iff.mp ha).2⟩
    · exact Or.inr ⟨by linarith [(lt_min_iff.mp hb).2], (lt_min_iff.mp hb).1⟩
  · rintro (⟨hA_pos, hab⟩ | ⟨hB_pos, hba⟩)
    · exact lt_of_le_of_lt (min_le_left _ _) (lt_min (by linarith) hab)
    · exact lt_of_le_of_lt (min_le_right _ _) (lt_min hba (by linarith))

end PrivateHelpers

section Theorem4AndDawidC

/-- **Theorem 4 (`thm:covariate-instrument-bounds`, `eq:trident-bounds-main`)**:
Given $P(Z, X, Y, C)$ from `TridentSCM`, $\sum_c P(C = c)\Delta_c \le \mathrm{PNS} \le
p^T_{11} - \sum_c P(C = c)\Gamma_c$. -/
theorem thm4_covariate_instrument_bounds {N M_dim : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {𝒰 : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰 v)] (S : TridentSCM N M_dim Ω 𝒰) :
    (∑ c : Fin (M_dim + 1), S.pC c * deltaOfCond N S.pY (fun b i ↦ S.zCond b i c)) ≤ S.pns ∧
      S.pns ≤ S.pT true -
        ∑ c : Fin (M_dim + 1), S.pC c * gammaOfCond N S.pY (fun b i ↦ S.zCond b i c) :=
  S.dawid_bounds_YC

/-- Rewrites the Dawid Eq. (2) lower bound over $C$ in terms of `TridentSCM.pC` and
`TridentSCM.pTC`: $\Delta_C = \sum_c p_c \max(0, p^T_{11c} - p^T_{10c})$. -/
theorem trident_dawidLowerBound_C_eq {N M_dim : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {𝒰 : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰 v)] (S : TridentSCM N M_dim Ω 𝒰) :
    dawidLowerBound S.P S.X S.Z S.C =
      ∑ c : Fin (M_dim + 1), S.pC c * max 0 (S.pTC true c - S.pTC false c) := by
  rw [dawidLowerBound_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← S.pC_def, ← S.pTC_def true c, ← S.pTC_def false c]

/-- Rewrites the Dawid Eq. (2) upper-bound defect over $C$ in terms of `TridentSCM.pC` and
`TridentSCM.pTC`: $\Gamma_C = \sum_c p_c \max(0, p^T_{11c} - (1 - p^T_{10c}))$. -/
theorem trident_dawidUpperDefect_C_eq {N M_dim : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {𝒰 : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰 v)] (S : TridentSCM N M_dim Ω 𝒰) :
    dawidUpperDefect S.P S.X S.Z S.C =
      ∑ c : Fin (M_dim + 1), S.pC c * max 0 (S.pTC true c - (1 - S.pTC false c)) := by
  have := S.prob
  rw [dawidUpperDefect_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have : IsProbabilityMeasure (S.P[|{ω | S.X ω = false ∧ S.C ω = c}]) :=
    cond_isProbabilityMeasure (S.pos_inter_X_C false c)
  have hcompl :
      (S.P[|{ω | S.X ω = false ∧ S.C ω = c}]).real {ω | S.Z ω = false} =
        1 - S.pTC false c := by
    rw [S.pTC_def false c]
    exact prob_real_false_eq_one_sub _ S.measurable_Z
  rw [← S.pC_def, ← S.pTC_def true c, hcompl]

/-- Rewrites the Dawid Eq. (2) upper bound over $C$ as
$p^T_{11} - \Gamma_C = \sum_c p_c \min(p^T_{11c}, 1 - p^T_{10c})$. -/
theorem trident_dawidUpper_C_eq {N M_dim : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {𝒰 : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰 v)] (S : TridentSCM N M_dim Ω 𝒰) :
    S.pT true - dawidUpperDefect S.P S.X S.Z S.C =
      ∑ c : Fin (M_dim + 1), S.pC c * min (S.pTC true c) (1 - S.pTC false c) := by
  rw [S.pT_eq_sum_C true, trident_dawidUpperDefect_C_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← mul_sub, sub_max_zero_sub_eq_min]

end Theorem4AndDawidC

section Lemma5

/-- **Lemma 5 (`lem:joint-bound-tightening-conditions`, containment)**: the joint
$(Y, C)$-stratified bounds of Theorem 4 are always contained inside the $C$-stratified Dawid
Eq. (2) bounds. -/
theorem lem5_containment {N M_dim : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {𝒰 : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰 v)] (S : TridentSCM N M_dim Ω 𝒰) :
    dawidLowerBound S.P S.X S.Z S.C ≤
        ∑ c : Fin (M_dim + 1), S.pC c * deltaOfCond N S.pY (fun b i ↦ S.zCond b i c) ∧
      S.pT true -
          ∑ c : Fin (M_dim + 1), S.pC c * gammaOfCond N S.pY (fun b i ↦ S.zCond b i c) ≤
        S.pT true - dawidUpperDefect S.P S.X S.Z S.C := by
  constructor
  · rw [trident_dawidLowerBound_C_eq]
    refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_
      (S.standing_bounds.2.2.2.1 c).le
    rw [trident_pTC_diff_eq, deltaOfCond_def]
    exact max_zero_sum_le_sum_max_zero fun i ↦ (S.standing_bounds.2.1 i).le
  · rw [sub_le_sub_iff_left, trident_dawidUpperDefect_C_eq]
    refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_
      (S.standing_bounds.2.2.2.1 c).le
    rw [trident_pTC_compl_diff_eq, gammaOfCond_def]
    exact max_zero_sum_le_sum_max_zero fun i ↦ (S.standing_bounds.2.1 i).le

/-- **Lemma 5 (`lem:joint-bound-tightening-conditions`, strict lower bound)**: the Theorem 4
lower bound strictly tightens the Dawid Eq. (2) lower bound iff there exists a stratum $c$ in
which $P(Z = 1 \mid X = 1, Y = i, C = c) - P(Z = 1 \mid X = 0, Y = i, C = c)$ takes both
strictly positive and strictly negative values. -/
theorem lem5_lower_strict_iff {N M_dim : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {𝒰 : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰 v)] (S : TridentSCM N M_dim Ω 𝒰) :
    dawidLowerBound S.P S.X S.Z S.C <
        ∑ c : Fin (M_dim + 1), S.pC c * deltaOfCond N S.pY (fun b i ↦ S.zCond b i c) ↔
      ∃ c : Fin (M_dim + 1),
        (∃ i : Fin (N + 1), S.zCond false i c < S.zCond true i c) ∧
        (∃ j : Fin (N + 1), S.zCond true j c < S.zCond false j c) := by
  rw [trident_dawidLowerBound_C_eq]
  have hpC : ∀ c, 0 < S.pC c := S.standing_bounds.2.2.2.1
  have hpY : ∀ i, 0 < S.pY i := S.standing_bounds.2.1
  have hle : ∀ c : Fin (M_dim + 1),
      max 0 (S.pTC true c - S.pTC false c) ≤ deltaOfCond N S.pY (fun b i ↦ S.zCond b i c) :=
    fun c ↦ by
      rw [trident_pTC_diff_eq, deltaOfCond_def]
      exact max_zero_sum_le_sum_max_zero fun i ↦ (hpY i).le
  rw [weighted_sum_lt_iff_exists_lt hpC hle]
  refine exists_congr fun c ↦ ?_
  rw [trident_pTC_diff_eq, deltaOfCond_def, max_zero_sum_lt_sum_max_zero_iff hpY]
  simp only [sub_pos, sub_neg]

/-- **Lemma 5 (`lem:joint-bound-tightening-conditions`, strict upper bound)**: the Theorem 4
upper bound strictly tightens the Dawid Eq. (2) upper bound iff there exists a stratum $c$ in
which $P(Z = 1 \mid X = 1, Y = i, C = c) - P(Z = 0 \mid X = 0, Y = i, C = c)$ takes both
strictly positive and strictly negative values. -/
theorem lem5_upper_strict_iff {N M_dim : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {𝒰 : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰 v)] (S : TridentSCM N M_dim Ω 𝒰) :
    S.pT true - ∑ c : Fin (M_dim + 1), S.pC c * gammaOfCond N S.pY (fun b i ↦ S.zCond b i c) <
        S.pT true - dawidUpperDefect S.P S.X S.Z S.C ↔
      ∃ c : Fin (M_dim + 1),
        (∃ i : Fin (N + 1), 1 - S.zCond false i c < S.zCond true i c) ∧
        (∃ j : Fin (N + 1), S.zCond true j c < 1 - S.zCond false j c) := by
  rw [sub_lt_sub_iff_left, trident_dawidUpperDefect_C_eq]
  have hpC : ∀ c, 0 < S.pC c := S.standing_bounds.2.2.2.1
  have hpY : ∀ i, 0 < S.pY i := S.standing_bounds.2.1
  have hle : ∀ c : Fin (M_dim + 1),
      max 0 (S.pTC true c - (1 - S.pTC false c)) ≤
        gammaOfCond N S.pY (fun b i ↦ S.zCond b i c) := fun c ↦ by
    rw [trident_pTC_compl_diff_eq, gammaOfCond_def]
    exact max_zero_sum_le_sum_max_zero fun i ↦ (hpY i).le
  rw [weighted_sum_lt_iff_exists_lt hpC hle]
  refine exists_congr fun c ↦ ?_
  rw [trident_pTC_compl_diff_eq, gammaOfCond_def, max_zero_sum_lt_sum_max_zero_iff hpY]
  simp only [sub_pos, sub_neg]

end Lemma5

section Theorem6

/-- **Theorem 6 (`thm:experimental-observational-bounds`)**: merging an unconfounded target
`TridentSCM` `T` and a confounded external `ConfoundedTridentSCM` `E` under `IsMergedTrident T E
δX` gives the stratified Dawid lower bound (repaired to `T.pTC false c`) and the tightened
experimental-observational upper bound on `T.pns`. -/
theorem thm6_experimental_observational_bounds {N M_dim : ℕ} {ΩT ΩE : Type*}
    [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : TridentSCM N M_dim ΩT 𝒰T} {E : ConfoundedTridentSCM N M_dim ΩE 𝒰E}
    {δX : Fin (M_dim + 1) → ℝ} (hm : IsMergedTrident T E δX) :
    (∑ c : Fin (M_dim + 1), T.pC c * max 0 (T.pTC true c - T.pTC false c)) ≤ T.pns ∧
      T.pns ≤
        ∑ c : Fin (M_dim + 1), T.pC c *
          min (T.pTC true c - ∑ i : Fin (N + 1),
              phiTerm (T.pX + δX c) (T.pY i) (E.pE i c))
            ((1 - T.pTC false c) - ∑ i : Fin (N + 1),
              thetaTerm (T.pX + δX c) (T.pY i) (E.pE i c)) := by
  have hm_iff := (isMergedTrident_iff T E δX).mp hm
  constructor
  · exact (trident_dawidLowerBound_C_eq T).symm.le.trans
      ((lem5_containment T).1.trans (thm4_covariate_instrument_bounds T).1)
  · have hup := (thm4_covariate_instrument_bounds T).2
    rw [T.pT_eq_sum_C true, ← Finset.sum_sub_distrib] at hup
    refine hup.trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (T.standing_bounds.2.2.2.1 c).le
    have hqx : 0 < T.pX + δX c ∧ T.pX + δX c < 1 := by
      rw [← hm_iff.2.2.1 c]
      exact E.pX_cond_pos_lt_one c
    have hgam := max_phi_theta_le_gammaOfCond hqx.1 hqx.2
      (fun i ↦ (T.standing_bounds.2.1 i).le) T.standing_bounds.2.2.1
      (isCompatibleCond_of_isMergedTrident hm c)
    have hmin := sub_le_sub_left hgam (T.pTC true c)
    rwa [sub_max_add_eq_min] at hmin

/-- Exact minimax attainment for **Theorem 6 (`thm:experimental-observational-bounds`)**: for any
merged pair `(T, E)` and choice `isLower : Bool`, there exist compatible realizations
`T' : TridentSCM` and `E' : ConfoundedTridentSCM` satisfying `IsMergedTrident T' E' δX`, matching
all observed target and external marginals `(pX, pY, pC, pTC, pX_cond, pE)`, and attaining the
exact Theorem 6 lower (`isLower = true`) or upper (`isLower = false`) bound on `T'.pns`. -/
theorem thm6_experimental_observational_sharp {N M_dim : ℕ} {ΩT ΩE : Type*}
    [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : TridentSCM N M_dim ΩT 𝒰T} {E : ConfoundedTridentSCM N M_dim ΩE 𝒰E}
    {δX : Fin (M_dim + 1) → ℝ} (hm : IsMergedTrident T E δX) (isLower : Bool) :
    ∃ (ΩT' ΩE' : Type) (_ : MeasurableSpace ΩT') (_ : MeasurableSpace ΩE')
      (𝒰T' 𝒰E' : Fin 4 → Type) (_ : ∀ v, MeasurableSpace (𝒰T' v))
      (_ : ∀ v, MeasurableSpace (𝒰E' v))
      (T' : TridentSCM N M_dim ΩT' 𝒰T') (E' : ConfoundedTridentSCM N M_dim ΩE' 𝒰E'),
      IsMergedTrident T' E' δX ∧
        T'.pX = T.pX ∧ (∀ i, T'.pY i = T.pY i) ∧ (∀ c, T'.pC c = T.pC c) ∧
        (∀ b c, T'.pTC b c = T.pTC b c) ∧
        (∀ c, E'.pX_cond c = E.pX_cond c) ∧ (∀ i c, E'.pE i c = E.pE i c) ∧
        T'.pns =
          if isLower then
            ∑ c : Fin (M_dim + 1), T.pC c * max 0 (T.pTC true c - T.pTC false c)
          else
            ∑ c : Fin (M_dim + 1), T.pC c *
              min (T.pTC true c - ∑ i : Fin (N + 1),
                  phiTerm (T.pX + δX c) (T.pY i) (E.pE i c))
                ((1 - T.pTC false c) - ∑ i : Fin (N + 1),
                  thetaTerm (T.pX + δX c) (T.pY i) (E.pE i c)) := by
  have hm_iff := (isMergedTrident_iff T E δX).mp hm
  have hst := T.standing_bounds
  have hqx : ∀ c, 0 < T.pX + δX c ∧ T.pX + δX c < 1 := fun c ↦ by
    rw [← hm_iff.2.2.1 c]
    exact E.pX_cond_pos_lt_one c
  have hex_c (c : Fin (M_dim + 1)) :
      ∃ zc : Bool → Fin (N + 1) → ℝ,
        IsCompatibleCond N (T.pX + δX c) T.pY (T.pTC false c) (T.pTC true c)
          (fun i ↦ E.pE i c) zc ∧
        (if isLower then
          deltaOfCond N T.pY zc = max 0 (T.pTC true c - T.pTC false c)
        else
          gammaOfCond N T.pY zc =
            max (∑ i : Fin (N + 1), phiTerm (T.pX + δX c) (T.pY i) (E.pE i c))
              (T.pTC true c + T.pTC false c - 1 +
                ∑ i : Fin (N + 1), thetaTerm (T.pX + δX c) (T.pY i) (E.pE i c))) := by
    have hcomp₀ := isCompatibleCond_of_isMergedTrident hm c
    cases isLower
    · rcases exists_isCompatibleCond_gammaOfCond_eq (hqx c).1 (hqx c).2 hst.2.1 hst.2.2.1
        hcomp₀ with ⟨zc, hzc, hgam⟩
      exact ⟨zc, hzc, by simpa using hgam⟩
    · rcases exists_isCompatibleCond_deltaOfCond_eq (hqx c).1 (hqx c).2 hst.2.1 hcomp₀ with
        ⟨zc, hzc, hdel⟩
      exact ⟨zc, hzc, by simpa using hdel⟩
  cases isLower
  · let z : Bool → Fin (N + 1) → Fin (M_dim + 1) → ℝ :=
      fun b i c ↦ Classical.choose (hex_c c) b i
    have hz_comp (c : Fin (M_dim + 1)) :=
      (isCompatibleCond_iff N (T.pX + δX c) T.pY (T.pTC false c) (T.pTC true c)
        (fun i ↦ E.pE i c) (fun b i ↦ z b i c)).mp (Classical.choose_spec (hex_c c)).1
    have hz_gam (c : Fin (M_dim + 1)) :
        gammaOfCond N T.pY (fun b i ↦ z b i c) =
          max (∑ i : Fin (N + 1), phiTerm (T.pX + δX c) (T.pY i) (E.pE i c))
            (T.pTC true c + T.pTC false c - 1 +
              ∑ i : Fin (N + 1), thetaTerm (T.pX + δX c) (T.pY i) (E.pE i c)) := by
      simpa using (Classical.choose_spec (hex_c c)).2
    have hz01 (b : Bool) (i : Fin (N + 1)) (c : Fin (M_dim + 1)) :
        0 ≤ z b i c ∧ z b i c ≤ 1 :=
      (hz_comp c).1 b i
    rcases exists_tridentSCM_realization hst.1.1 hst.1.2 hst.2.1 hst.2.2.1 hst.2.2.2.1
      hst.2.2.2.2.1 hz01 false with
      ⟨ΩT', hΩT', 𝒰T', h𝒰T', T', hT'pX, hT'pY, hT'pC, hT'z, hT'pns⟩
    rcases exists_confoundedTridentSCM_realization hqx hst.2.1 hst.2.2.1 hst.2.2.2.1
      hst.2.2.2.2.1 hz01 with
      ⟨ΩE', hΩE', 𝒰E', h𝒰E', E', hE'pY, hE'pC, hE'pX, hE'z⟩
    have hm' : IsMergedTrident T' E' δX := by
      rw [isMergedTrident_iff]
      refine ⟨fun i ↦ (hE'pY i).trans (hT'pY i).symm, fun c ↦ (hE'pC c).trans (hT'pC c).symm,
        fun c ↦ by rw [hE'pX c, hT'pX], fun b i c ↦ ?_⟩
      rw [← E'.zCond_eq_Z_joint b i c, ← T'.zCond_eq_Z_joint b i c, hE'z b i c, hT'z b i c]
    have hT'pTC (b : Bool) (c : Fin (M_dim + 1)) : T'.pTC b c = T.pTC b c := by
      rw [T'.pTC_eq_sum b c]
      simp_rw [hT'pY, hT'z]
      cases b
      · exact (hz_comp c).2.1
      · exact (hz_comp c).2.2.1
    have hE'pE (i : Fin (N + 1)) (c : Fin (M_dim + 1)) : E'.pE i c = E.pE i c := by
      rw [E'.pE_eq_weighted i c, hE'pX c, hE'z true i c, hE'z false i c]
      exact (hz_comp c).2.2.2 i
    have hpns_eq : T'.pns =
        ∑ c : Fin (M_dim + 1), T.pC c *
          min (T.pTC true c - ∑ i : Fin (N + 1), phiTerm (T.pX + δX c) (T.pY i) (E.pE i c))
            ((1 - T.pTC false c) -
              ∑ i : Fin (N + 1), thetaTerm (T.pX + δX c) (T.pY i) (E.pE i c)) := by
      simp only [Bool.false_eq_true, ↓reduceIte] at hT'pns
      rw [hT'pns, T'.pT_eq_sum_C true, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hT'pC c, hT'pTC true c, ← mul_sub, hz_gam c, sub_max_add_eq_min]
    exact ⟨ΩT', ΩE', hΩT', hΩE', 𝒰T', 𝒰E', h𝒰T', h𝒰E', T', E', hm', hT'pX, hT'pY, hT'pC,
      hT'pTC, fun c ↦ (hE'pX c).trans (hm_iff.2.2.1 c).symm, hE'pE, by simpa using hpns_eq⟩
  · let z : Bool → Fin (N + 1) → Fin (M_dim + 1) → ℝ :=
      fun b i c ↦ Classical.choose (hex_c c) b i
    have hz_comp (c : Fin (M_dim + 1)) :=
      (isCompatibleCond_iff N (T.pX + δX c) T.pY (T.pTC false c) (T.pTC true c)
        (fun i ↦ E.pE i c) (fun b i ↦ z b i c)).mp (Classical.choose_spec (hex_c c)).1
    have hz_del (c : Fin (M_dim + 1)) :
        deltaOfCond N T.pY (fun b i ↦ z b i c) = max 0 (T.pTC true c - T.pTC false c) := by
      simpa using (Classical.choose_spec (hex_c c)).2
    have hz01 (b : Bool) (i : Fin (N + 1)) (c : Fin (M_dim + 1)) :
        0 ≤ z b i c ∧ z b i c ≤ 1 :=
      (hz_comp c).1 b i
    rcases exists_tridentSCM_realization hst.1.1 hst.1.2 hst.2.1 hst.2.2.1 hst.2.2.2.1
      hst.2.2.2.2.1 hz01 true with
      ⟨ΩT', hΩT', 𝒰T', h𝒰T', T', hT'pX, hT'pY, hT'pC, hT'z, hT'pns⟩
    rcases exists_confoundedTridentSCM_realization hqx hst.2.1 hst.2.2.1 hst.2.2.2.1
      hst.2.2.2.2.1 hz01 with
      ⟨ΩE', hΩE', 𝒰E', h𝒰E', E', hE'pY, hE'pC, hE'pX, hE'z⟩
    have hm' : IsMergedTrident T' E' δX := by
      rw [isMergedTrident_iff]
      refine ⟨fun i ↦ (hE'pY i).trans (hT'pY i).symm, fun c ↦ (hE'pC c).trans (hT'pC c).symm,
        fun c ↦ by rw [hE'pX c, hT'pX], fun b i c ↦ ?_⟩
      rw [← E'.zCond_eq_Z_joint b i c, ← T'.zCond_eq_Z_joint b i c, hE'z b i c, hT'z b i c]
    have hT'pTC (b : Bool) (c : Fin (M_dim + 1)) : T'.pTC b c = T.pTC b c := by
      rw [T'.pTC_eq_sum b c]
      simp_rw [hT'pY, hT'z]
      cases b
      · exact (hz_comp c).2.1
      · exact (hz_comp c).2.2.1
    have hE'pE (i : Fin (N + 1)) (c : Fin (M_dim + 1)) : E'.pE i c = E.pE i c := by
      rw [E'.pE_eq_weighted i c, hE'pX c, hE'z true i c, hE'z false i c]
      exact (hz_comp c).2.2.2 i
    have hpns_eq : T'.pns =
        ∑ c : Fin (M_dim + 1), T.pC c * max 0 (T.pTC true c - T.pTC false c) := by
      simp only [↓reduceIte] at hT'pns
      rw [hT'pns]
      refine Finset.sum_congr rfl fun c _ ↦ by rw [hz_del c]
    exact ⟨ΩT', ΩE', hΩT', hΩE', 𝒰T', 𝒰E', h𝒰T', h𝒰E', T', E', hm', hT'pX, hT'pY, hT'pC,
      hT'pTC, fun c ↦ (hE'pX c).trans (hm_iff.2.2.1 c).symm, hE'pE, by simpa using hpns_eq⟩

end Theorem6

section TighteningConditions

/-- The Theorem 6 lower bound equals the $C$-stratified Dawid Eq. (2) lower bound. -/
theorem thm6_lower_eq_dawidLowerBound_C {N M_dim : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {𝒰 : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰 v)] (T : TridentSCM N M_dim Ω 𝒰) :
    (∑ c : Fin (M_dim + 1), T.pC c * max 0 (T.pTC true c - T.pTC false c)) =
      dawidLowerBound T.P T.X T.Z T.C :=
  (trident_dawidLowerBound_C_eq T).symm

/-- The Theorem 6 upper bound is always less than or equal to the $C$-stratified Dawid Eq. (2)
upper bound. -/
theorem thm6_upper_le_dawidUpper_C {N M_dim : ℕ} {ΩT ΩE : Type*}
    [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : TridentSCM N M_dim ΩT 𝒰T} {E : ConfoundedTridentSCM N M_dim ΩE 𝒰E}
    {δX : Fin (M_dim + 1) → ℝ} (hm : IsMergedTrident T E δX) :
    (∑ c : Fin (M_dim + 1), T.pC c *
      min (T.pTC true c - ∑ i : Fin (N + 1),
          phiTerm (T.pX + δX c) (T.pY i) (E.pE i c))
        ((1 - T.pTC false c) - ∑ i : Fin (N + 1),
          thetaTerm (T.pX + δX c) (T.pY i) (E.pE i c))) ≤
      T.pT true - dawidUpperDefect T.P T.X T.Z T.C := by
  have hm_iff := (isMergedTrident_iff T E δX).mp hm
  rw [trident_dawidUpper_C_eq]
  refine Finset.sum_le_sum fun c _ ↦
    mul_le_mul_of_nonneg_left ?_ (T.standing_bounds.2.2.2.1 c).le
  have hqx : 0 < T.pX + δX c ∧ T.pX + δX c < 1 := by
    rw [← hm_iff.2.2.1 c]
    exact E.pX_cond_pos_lt_one c
  have hphi : 0 ≤ ∑ i : Fin (N + 1), phiTerm (T.pX + δX c) (T.pY i) (E.pE i c) :=
    Finset.sum_nonneg fun i _ ↦ phiTerm_nonneg hqx.1 hqx.2 (T.standing_bounds.2.1 i).le
  have htheta : 0 ≤ ∑ i : Fin (N + 1), thetaTerm (T.pX + δX c) (T.pY i) (E.pE i c) :=
    Finset.sum_nonneg fun i _ ↦ thetaTerm_nonneg hqx.1 hqx.2 (T.standing_bounds.2.1 i).le
  exact min_le_min (sub_le_self _ hphi) (sub_le_self _ htheta)

/-- Exact characterization of when the Theorem 6 upper bound strictly tightens the
$C$-stratified Dawid Eq. (2) upper bound. -/
theorem mergedTrident_upper_lt_dawid_iff {N M_dim : ℕ} {ΩT ΩE : Type*}
    [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : TridentSCM N M_dim ΩT 𝒰T} {E : ConfoundedTridentSCM N M_dim ΩE 𝒰E}
    {δX : Fin (M_dim + 1) → ℝ} (hm : IsMergedTrident T E δX) :
    (∑ c : Fin (M_dim + 1), T.pC c *
        min (T.pTC true c - ∑ i : Fin (N + 1),
            phiTerm (T.pX + δX c) (T.pY i) (E.pE i c))
          ((1 - T.pTC false c) - ∑ i : Fin (N + 1),
            thetaTerm (T.pX + δX c) (T.pY i) (E.pE i c))) <
        T.pT true - dawidUpperDefect T.P T.X T.Z T.C ↔
      ∃ c : Fin (M_dim + 1),
        ((∃ i : Fin (N + 1), max (1 - (T.pX + δX c)) (T.pX + δX c) < E.pE i c) ∧
          T.pTC true c - ∑ i : Fin (N + 1),
            phiTerm (T.pX + δX c) (T.pY i) (E.pE i c) < 1 - T.pTC false c) ∨
        ((∃ i : Fin (N + 1), E.pE i c < min (1 - (T.pX + δX c)) (T.pX + δX c)) ∧
          (1 - T.pTC false c) - ∑ i : Fin (N + 1),
            thetaTerm (T.pX + δX c) (T.pY i) (E.pE i c) < T.pTC true c) := by
  have hm_iff := (isMergedTrident_iff T E δX).mp hm
  rw [trident_dawidUpper_C_eq]
  have hpC : ∀ c, 0 < T.pC c := T.standing_bounds.2.2.2.1
  have hpY : ∀ i, 0 < T.pY i := T.standing_bounds.2.1
  have hqx : ∀ c, 0 < T.pX + δX c ∧ T.pX + δX c < 1 := fun c ↦ by
    rw [← hm_iff.2.2.1 c]
    exact E.pX_cond_pos_lt_one c
  have hphi_nn (c : Fin (M_dim + 1)) :
      0 ≤ ∑ i : Fin (N + 1), phiTerm (T.pX + δX c) (T.pY i) (E.pE i c) :=
    Finset.sum_nonneg fun i _ ↦ phiTerm_nonneg (hqx c).1 (hqx c).2 (hpY i).le
  have htheta_nn (c : Fin (M_dim + 1)) :
      0 ≤ ∑ i : Fin (N + 1), thetaTerm (T.pX + δX c) (T.pY i) (E.pE i c) :=
    Finset.sum_nonneg fun i _ ↦ thetaTerm_nonneg (hqx c).1 (hqx c).2 (hpY i).le
  have hle : ∀ c : Fin (M_dim + 1),
      min (T.pTC true c - ∑ i : Fin (N + 1), phiTerm (T.pX + δX c) (T.pY i) (E.pE i c))
          ((1 - T.pTC false c) -
            ∑ i : Fin (N + 1), thetaTerm (T.pX + δX c) (T.pY i) (E.pE i c)) ≤
        min (T.pTC true c) (1 - T.pTC false c) :=
    fun c ↦ min_le_min (sub_le_self _ (hphi_nn c)) (sub_le_self _ (htheta_nn c))
  rw [weighted_sum_lt_iff_exists_lt hpC hle]
  refine exists_congr fun c ↦ ?_
  rw [min_sub_lt_min_iff]
  have hphi_pos :
      (0 < ∑ i : Fin (N + 1), phiTerm (T.pX + δX c) (T.pY i) (E.pE i c)) ↔
        ∃ i : Fin (N + 1), max (1 - (T.pX + δX c)) (T.pX + δX c) < E.pE i c := by
    rw [sum_pos_iff_exists_pos_of_nonneg fun i ↦ phiTerm_nonneg (hqx c).1 (hqx c).2 (hpY i).le]
    exact exists_congr fun i ↦ phiTerm_pos_iff (hqx c).1 (hqx c).2 (hpY i)
  have htheta_pos :
      (0 < ∑ i : Fin (N + 1), thetaTerm (T.pX + δX c) (T.pY i) (E.pE i c)) ↔
        ∃ i : Fin (N + 1), E.pE i c < min (1 - (T.pX + δX c)) (T.pX + δX c) := by
    rw [sum_pos_iff_exists_pos_of_nonneg fun i ↦ thetaTerm_nonneg (hqx c).1 (hqx c).2 (hpY i).le]
    exact exists_congr fun i ↦ thetaTerm_pos_iff (hqx c).1 (hqx c).2 (hpY i)
  rw [hphi_pos, htheta_pos]

/-- Strict upper-bound tightening in Theorem 6 (`sections/merging-observational-experimental.tex`,
L65) implies the existence of a stratum $c$ with an extreme $p^E_{1ic}$ where not all $p^E_{1ic}$
lie on the same extreme side. -/
theorem exists_stratum_extreme_not_all_of_thm6_tighter {N M_dim : ℕ} {ΩT ΩE : Type*}
    [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : TridentSCM N M_dim ΩT 𝒰T} {E : ConfoundedTridentSCM N M_dim ΩE 𝒰E}
    {δX : Fin (M_dim + 1) → ℝ} (hm : IsMergedTrident T E δX)
    (htight :
      (∑ c : Fin (M_dim + 1), T.pC c *
          min (T.pTC true c - ∑ i : Fin (N + 1),
              phiTerm (T.pX + δX c) (T.pY i) (E.pE i c))
            ((1 - T.pTC false c) - ∑ i : Fin (N + 1),
              thetaTerm (T.pX + δX c) (T.pY i) (E.pE i c))) <
        T.pT true - dawidUpperDefect T.P T.X T.Z T.C) :
    ∃ c : Fin (M_dim + 1),
      (∃ i : Fin (N + 1),
        max (1 - (T.pX + δX c)) (T.pX + δX c) < E.pE i c ∨
        E.pE i c < min (1 - (T.pX + δX c)) (T.pX + δX c)) ∧
      ¬ (∀ i : Fin (N + 1), max (1 - (T.pX + δX c)) (T.pX + δX c) ≤ E.pE i c) ∧
      ¬ (∀ i : Fin (N + 1), E.pE i c ≤ min (1 - (T.pX + δX c)) (T.pX + δX c)) := by
  have hm_iff := (isMergedTrident_iff T E δX).mp hm
  rcases (mergedTrident_upper_lt_dawid_iff hm).mp htight with
    ⟨c, ⟨⟨i, hi⟩, hlt⟩ | ⟨⟨i, hi⟩, hlt⟩⟩
  · have hqx : 0 < T.pX + δX c ∧ T.pX + δX c < 1 := by
      rw [← hm_iff.2.2.1 c]
      exact E.pX_cond_pos_lt_one c
    have hcompat := compatibility_identity (isCompatibleCond_of_isMergedTrident hm c)
    have hpT10 := trident_pTC_bounds T false c
    have hpT11 := trident_pTC_bounds T true c
    refine ⟨c, ⟨i, Or.inl hi⟩, ?_, ?_⟩
    · intro hall
      have hmin := min_phi_theta_eq_pT00_of_all_ge hqx.1 hqx.2 T.standing_bounds.2.2.1 hcompat
        hpT10.2 hpT11.2 hall
      have hle : 1 - T.pTC false c ≤
          T.pTC true c - ∑ j : Fin (N + 1), phiTerm (T.pX + δX c) (T.pY j) (E.pE j c) := by
        rw [← hmin]
        exact min_le_left _ _
      linarith
    · intro hall
      have hmin_max : min (1 - (T.pX + δX c)) (T.pX + δX c) ≤
          max (1 - (T.pX + δX c)) (T.pX + δX c) := min_le_max
      linarith [hall i]
  · have hqx : 0 < T.pX + δX c ∧ T.pX + δX c < 1 := by
      rw [← hm_iff.2.2.1 c]
      exact E.pX_cond_pos_lt_one c
    have hcompat := compatibility_identity (isCompatibleCond_of_isMergedTrident hm c)
    have hpT10 := trident_pTC_bounds T false c
    have hpT11 := trident_pTC_bounds T true c
    refine ⟨c, ⟨i, Or.inr hi⟩, ?_, ?_⟩
    · intro hall
      have hmin_max : min (1 - (T.pX + δX c)) (T.pX + δX c) ≤
          max (1 - (T.pX + δX c)) (T.pX + δX c) := min_le_max
      linarith [hall i]
    · intro hall
      have hmin := min_phi_theta_eq_pT11_of_all_le hqx.1 hqx.2 T.standing_bounds.2.2.1 hcompat
        hpT10.1 hpT11.1 hall
      have hle : T.pTC true c ≤
          (1 - T.pTC false c) -
            ∑ j : Fin (N + 1), thetaTerm (T.pX + δX c) (T.pY j) (E.pE j c) := by
        rw [← hmin]
        exact min_le_right _ _
      linarith

end TighteningConditions

end

end Papers.arxiv_2310_08406
