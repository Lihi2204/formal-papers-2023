module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Li, J. Deka, K. Deka, D. Li, "An
   Algorithm for the Constrained Longest Common Subsequence and Substring Problem",
   arXiv:2308.01322, https://arxiv.org/abs/2308.01322. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01322.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Section 2 Recursions, Counterexamples, and Base Cases (`arXiv:2308.01322`)

Formalization of Section 2 (`main.tex:91-235`) and the boundary/base-case recurrences of
Section 3 (`main.tex:243-260`) of R. Li, J. Deka, K. Deka, and D. Li,
*An Algorithm for the Constrained Longest Common Subsequence and Substring Problem*
(`arXiv:2308.01322`).

## Main results

- **Claim 1 (`main.tex:108-117`)**: `claim1`, `claim1_witness`, `optCLCSSeqSStrLen_take_eq_sup_pos`,
  and `optCLCSSeqSStrLen_take_eq_sup` (covering all `0 ≤ k ≤ P.length`).
- **Claim 2 (`main.tex:119-193`)**:
  - Cases 1–2 (`claim2_case1`, `claim2_case2`) faithfully proved, and Cases 3–4 plus repaired
    Case 5 unified into the strictly sharper `claim2_ne` (depending only on `x_i ≠ y_j`, together
    with the exhaustive 5-case partition `claim2_case_partition`).
  - Case 5 (`main.tex:130, 189-191`): literal claim ("this case does not happen") refuted by
    `claim2_case5_counterexample` (`X = [0, 1, 0]`, `Y = [0, 1]`, `P = [0]`,
    `(i, j, k) = (3, 2, 1)`, `Z = [0, 1]`), with sharp repair `claim2_ne`
    (`|Z[i, j, k]| = |Z[i - 1, j, k]|`) and unified `WithBot ℕ` recurrence `claim2_repaired`.
- **Claim 3 (`main.tex:198-234`)**: `claim3_case1`, `claim3_case2`, and `claim3_ne` (unifying
  Cases [3], [4], and the Case 5 companion under `x_i ≠ y_j`).
- **Boundary and `k = 0` recurrences (`main.tex:243-260`)**:
  - Exact boundary formulas (`optSuffixLen_zero_left_zero`, `optSuffixLen_zero_right_zero`,
    `optSuffixLen_zero_left_pos`, `optSuffixLen_zero_right_pos`).
  - Counterexample `section3_lt_r_counterexample` to the literal `i < r ∨ j < r` infeasibility
    statement (`main.tex:243`) and sharp repair `optSuffixLen_eq_bot_of_lt_k` (`i < k ∨ j < k`).
  - Complete unconditional proofs of the `k = 0` LCSSeqSStr recurrence (`optSuffixLen_k_zero_eq`,
    `optSuffixLen_k_zero_ne`, `main.tex:251-253`).
-/

public section

namespace Papers.arxiv_2308_01322

universe u

variable {α : Type u}

/-! ### Private prefix decomposition helper -/

private theorem take_eq_take_pred_append {L : List α} {i : ℕ} (hi1 : 1 ≤ i) (hil : i ≤ L.length) :
    L.take i = L.take (i - 1) ++ [L[i - 1]'(by omega)] := by
  have h1 : i = (i - 1) + 1 := by omega
  conv_lhs => rw [h1]
  exact List.take_succ_eq_append_getElem (by omega)

private theorem withBot_coe_add_one (a : ℕ) :
    ((a + 1 : ℕ) : WithBot ℕ) = (a : WithBot ℕ) + 1 := rfl

/-! ### Claim 1 (`main.tex:108-117`) -/

/-- Witness step in the proof of Claim 1 (`main.tex:114-115`): any valid `U` for `(X, Y, P_k)`
with `1 ≤ k ≤ P.length` admits indices `1 ≤ s ≤ X.length` and `1 ≤ t ≤ Y.length` with
`X[s - 1] = Y[t - 1]` such that `U` satisfies conditions (1)–(3) for `(s, t, k)`. -/
theorem claim1_witness {X Y P U : List α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length) (hU : IsCommonSubseqSubstr X Y (P.take k) U) :
    ∃ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ X.length) (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ Y.length),
      X[s - 1]'(by omega) = Y[t - 1]'(by omega) ∧
      IsSuffixCandidate X Y P s t k U := by
  have hne : U ≠ [] := hU.ne_nil_of_take_pos hk1 hkr
  rcases exists_pos_sublist_take_of_sublist hU.1 hne with ⟨s, hs1, hsle, hsub, hlastX⟩
  rcases exists_pos_isSuffix_take_of_isInfix hU.2.1 hne with ⟨t, ht1, htle, hsuf, hlastY⟩
  refine ⟨s, hs1, hsle, t, ht1, htle, hlastX.symm.trans hlastY, hsub, hsuf, hU.2.2⟩

/-- General `WithBot ℕ` form of Claim 1 for fixed `1 ≤ k ≤ P.length`: whether a valid solution
exists or not, `optCLCSSeqSStrLen X Y (P.take k)` equals the supremum of `optSuffixLen X Y P i j k`
over `1 ≤ i ≤ X.length` and `1 ≤ j ≤ Y.length`. -/
theorem optCLCSSeqSStrLen_take_eq_sup_pos (X Y P : List α) {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length) :
    optCLCSSeqSStrLen X Y (P.take k) =
      (Finset.Icc 1 X.length ×ˢ Finset.Icc 1 Y.length).sup
        (fun p ↦ optSuffixLen X Y P p.1 p.2 k) := by
  apply le_antisymm
  · by_cases hex : ∃ U : List α, IsCommonSubseqSubstr X Y (P.take k) U
    · rcases hex with ⟨U₀, hU₀⟩
      rcases exists_isOptimalCLCSSeqSStr_of_isCommonSubseqSubstr hU₀ with ⟨U, hU⟩
      rw [hU.optCLCSSeqSStrLen_eq]
      rcases claim1_witness hk1 hkr hU.1 with ⟨s, hs1, hsle, t, ht1, htle, _, hcand⟩
      have hmem : (s, t) ∈ Finset.Icc 1 X.length ×ˢ Finset.Icc 1 Y.length :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hsle⟩, Finset.mem_Icc.mpr ⟨ht1, htle⟩⟩
      exact le_trans hcand.coe_length_le_optSuffixLen
        (Finset.le_sup (f := fun p : ℕ × ℕ ↦ optSuffixLen X Y P p.1 p.2 k) hmem)
    · rw [optCLCSSeqSStrLen_eq_bot_iff.mpr hex]
      exact bot_le
  · refine Finset.sup_le fun p _ ↦ ?_
    by_cases hex : ∃ Z : List α, IsSuffixCandidate X Y P p.1 p.2 k Z
    · rcases hex with ⟨Z₀, hZ₀⟩
      rcases exists_isOptimalSuffix_of_isSuffixCandidate hZ₀ with ⟨Z, hZ⟩
      rw [hZ.optSuffixLen_eq]
      exact hZ.1.to_isCommonSubseqSubstr.coe_length_le_optCLCSSeqSStrLen
    · rw [optSuffixLen_eq_bot_iff.mpr hex]
      exact bot_le

/-- **Claim 1 (`main.tex:108-117`)**: If `U` is a longest string that is a subsequence of `X`,
a substring of `Y`, and contains `P_k` (`1 ≤ k ≤ P.length`) as a subsequence, then `|U|` equals
`max { |Z[i, j, k]| : 1 ≤ i ≤ m, 1 ≤ j ≤ n }` (in `WithBot ℕ`, with infeasible entries equal to
`⊥`). -/
theorem claim1 {X Y P U : List α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length) (hU : IsOptimalCLCSSeqSStr X Y (P.take k) U) :
    (U.length : WithBot ℕ) =
      (Finset.Icc 1 X.length ×ˢ Finset.Icc 1 Y.length).sup
        (fun p ↦ optSuffixLen X Y P p.1 p.2 k) := by
  rw [← hU.optCLCSSeqSStrLen_eq]
  exact optCLCSSeqSStrLen_take_eq_sup_pos X Y P hk1 hkr

/-- General `WithBot ℕ` form of Claim 1 over `0 ≤ i ≤ m` and `0 ≤ j ≤ n`, valid for ALL
`0 ≤ k ≤ P.length` (including the empty-constraint case `k = 0` and empty strings `X` or `Y`,
matching Section 3's scan loop at `main.tex:278`). -/
theorem optCLCSSeqSStrLen_take_eq_sup (X Y P : List α) (k : ℕ) :
    optCLCSSeqSStrLen X Y (P.take k) =
      (Finset.Icc 0 X.length ×ˢ Finset.Icc 0 Y.length).sup
        (fun p ↦ optSuffixLen X Y P p.1 p.2 k) := by
  apply le_antisymm
  · by_cases hex : ∃ U : List α, IsCommonSubseqSubstr X Y (P.take k) U
    · rcases hex with ⟨U₀, hU₀⟩
      rcases exists_isOptimalCLCSSeqSStr_of_isCommonSubseqSubstr hU₀ with ⟨U, hU⟩
      rw [hU.optCLCSSeqSStrLen_eq]
      rcases isInfix_iff_exists_isSuffix_take.mp hU.1.2.1 with ⟨j, hj, hsuf⟩
      have hcand : IsSuffixCandidate X Y P X.length j k U := by
        refine ⟨?_, hsuf, hU.1.2.2⟩
        simpa using hU.1.1
      have hmem : (X.length, j) ∈ Finset.Icc 0 X.length ×ˢ Finset.Icc 0 Y.length :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩,
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj⟩⟩
      exact le_trans hcand.coe_length_le_optSuffixLen
        (Finset.le_sup (f := fun p : ℕ × ℕ ↦ optSuffixLen X Y P p.1 p.2 k) hmem)
    · rw [optCLCSSeqSStrLen_eq_bot_iff.mpr hex]
      exact bot_le
  · refine Finset.sup_le fun p _ ↦ ?_
    by_cases hex : ∃ Z : List α, IsSuffixCandidate X Y P p.1 p.2 k Z
    · rcases hex with ⟨Z₀, hZ₀⟩
      rcases exists_isOptimalSuffix_of_isSuffixCandidate hZ₀ with ⟨Z, hZ⟩
      rw [hZ.optSuffixLen_eq]
      exact hZ.1.to_isCommonSubseqSubstr.coe_length_le_optCLCSSeqSStrLen
    · rw [optSuffixLen_eq_bot_iff.mpr hex]
      exact bot_le

/-- Specialization of `optCLCSSeqSStrLen_take_eq_sup` to `k = P.length` (`main.tex:275`). -/
theorem optCLCSSeqSStrLen_eq_sup (X Y P : List α) :
    optCLCSSeqSStrLen X Y P =
      (Finset.Icc 0 X.length ×ˢ Finset.Icc 0 Y.length).sup
        (fun p ↦ optSuffixLen X Y P p.1 p.2 P.length) := by
  simpa using optCLCSSeqSStrLen_take_eq_sup X Y P P.length

/-! ### Candidate-set step equivalences for `i, j, k ≥ 1` -/

/-- Exact candidate characterization in Case 1 (`x_i = y_j = p_k`): `Z` is valid for `(i, j, k)`
iff `Z = Z' ++ [y_j]` for a valid candidate `Z'` for `(i - 1, j - 1, k - 1)`. -/
theorem isSuffixCandidate_case1_iff {X Y P Z : List α} {i j k : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ X.length) (hj1 : 1 ≤ j) (hjn : j ≤ Y.length)
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length)
    (hxy : X[i - 1]'(by omega) = Y[j - 1]'(by omega))
    (hyp : Y[j - 1]'(by omega) = P[k - 1]'(by omega)) :
    IsSuffixCandidate X Y P i j k Z ↔
      ∃ Z' : List α, Z = Z' ++ [Y[j - 1]'(by omega)] ∧
        IsSuffixCandidate X Y P (i - 1) (j - 1) (k - 1) Z' := by
  have hX := take_eq_take_pred_append hi1 him
  have hY := take_eq_take_pred_append hj1 hjn
  have hP := take_eq_take_pred_append hk1 hkr
  constructor
  · intro hZ
    have hne : Z ≠ [] := hZ.ne_nil_of_pos hk1 hkr
    have hsuf := hZ.2.1
    rw [hY] at hsuf
    rcases (isSuffix_append_singleton_iff hne).mp hsuf with ⟨Z', rfl, hsuf'⟩
    have hsubX := hZ.1
    rw [hX, hxy] at hsubX
    have hsubP := hZ.2.2
    rw [hP, ← hyp] at hsubP
    exact ⟨Z', rfl, sublist_of_append_singleton_eq hsubX, hsuf',
      sublist_of_append_singleton_eq hsubP⟩
  · rintro ⟨Z', rfl, hsubX, hsuf, hsubP⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hX, hxy]
      exact hsubX.append (List.Sublist.refl _)
    · rw [hY]
      exact (isSuffix_append_singleton_iff (List.append_ne_nil_of_right_ne_nil _
        (List.cons_ne_nil _ _))).mpr ⟨Z', rfl, hsuf⟩
    · rw [hP, ← hyp]
      exact hsubP.append (List.Sublist.refl _)

/-- Exact candidate characterization in Case 2 (`x_i = y_j ≠ p_k`): `Z` is valid for `(i, j, k)`
iff `Z = Z' ++ [y_j]` for a valid candidate `Z'` for `(i - 1, j - 1, k)`. -/
theorem isSuffixCandidate_case2_iff {X Y P Z : List α} {i j k : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ X.length) (hj1 : 1 ≤ j) (hjn : j ≤ Y.length)
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length)
    (hxy : X[i - 1]'(by omega) = Y[j - 1]'(by omega))
    (hyp : Y[j - 1]'(by omega) ≠ P[k - 1]'(by omega)) :
    IsSuffixCandidate X Y P i j k Z ↔
      ∃ Z' : List α, Z = Z' ++ [Y[j - 1]'(by omega)] ∧
        IsSuffixCandidate X Y P (i - 1) (j - 1) k Z' := by
  have hX := take_eq_take_pred_append hi1 him
  have hY := take_eq_take_pred_append hj1 hjn
  have hP := take_eq_take_pred_append hk1 hkr
  constructor
  · intro hZ
    have hne : Z ≠ [] := hZ.ne_nil_of_pos hk1 hkr
    have hsuf := hZ.2.1
    rw [hY] at hsuf
    rcases (isSuffix_append_singleton_iff hne).mp hsuf with ⟨Z', rfl, hsuf'⟩
    have hsubX := hZ.1
    rw [hX, hxy] at hsubX
    have hsubP := hZ.2.2
    rw [hP] at hsubP
    have hsubP' : (P.take (k - 1) ++ [P[k - 1]'(by omega)]).Sublist Z' :=
      sublist_of_append_singleton_ne hsubP (Ne.symm hyp)
    rw [← hP] at hsubP'
    exact ⟨Z', rfl, sublist_of_append_singleton_eq hsubX, hsuf', hsubP'⟩
  · rintro ⟨Z', rfl, hsubX, hsuf, hsubP⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hX, hxy]
      exact hsubX.append (List.Sublist.refl _)
    · rw [hY]
      exact (isSuffix_append_singleton_iff (List.append_ne_nil_of_right_ne_nil _
        (List.cons_ne_nil _ _))).mpr ⟨Z', rfl, hsuf⟩
    · exact hsubP.trans (List.sublist_append_left Z' _)

/-- Exact candidate characterization whenever `x_i ≠ y_j` (covering Cases 3, 4, and the repaired
Case 5 uniformly): `Z` is valid for `(i, j, k)` iff `Z` is valid for `(i - 1, j, k)`. -/
theorem isSuffixCandidate_ne_iff {X Y P Z : List α} {i j k : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ X.length) (hj1 : 1 ≤ j) (hjn : j ≤ Y.length)
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length)
    (hxy : X[i - 1]'(by omega) ≠ Y[j - 1]'(by omega)) :
    IsSuffixCandidate X Y P i j k Z ↔ IsSuffixCandidate X Y P (i - 1) j k Z := by
  have hX := take_eq_take_pred_append hi1 him
  have hY := take_eq_take_pred_append hj1 hjn
  constructor
  · intro hZ
    have hne : Z ≠ [] := hZ.ne_nil_of_pos hk1 hkr
    have hsuf := hZ.2.1
    rw [hY] at hsuf
    rcases (isSuffix_append_singleton_iff hne).mp hsuf with ⟨Z', hZeq, _⟩
    have hsubX := hZ.1
    rw [hZeq, hX] at hsubX
    have hsubX' : (Z' ++ [Y[j - 1]'(by omega)]).Sublist (X.take (i - 1)) :=
      sublist_of_append_singleton_ne hsubX (Ne.symm hxy)
    rw [← hZeq] at hsubX'
    exact ⟨hsubX', hZ.2.1, hZ.2.2⟩
  · intro hZ
    refine ⟨?_, hZ.2.1, hZ.2.2⟩
    rw [hX]
    exact hZ.1.trans (List.sublist_append_left _ _)

/-! ### `optSuffixLen` exact recurrences in `WithBot ℕ` -/

/-- Exact `WithBot ℕ` recurrence for Case 1 (`x_i = y_j = p_k`). -/
theorem optSuffixLen_case1 (X Y P : List α) {i j k : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ X.length) (hj1 : 1 ≤ j) (hjn : j ≤ Y.length)
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length)
    (hxy : X[i - 1]'(by omega) = Y[j - 1]'(by omega))
    (hyp : Y[j - 1]'(by omega) = P[k - 1]'(by omega)) :
    optSuffixLen X Y P i j k = optSuffixLen X Y P (i - 1) (j - 1) (k - 1) + 1 := by
  by_cases hex : ∃ W : List α, IsSuffixCandidate X Y P (i - 1) (j - 1) (k - 1) W
  · rcases hex with ⟨W₀, hW₀⟩
    rcases exists_isOptimalSuffix_of_isSuffixCandidate hW₀ with ⟨W, hW⟩
    have hopt : IsOptimalSuffix X Y P i j k (W ++ [Y[j - 1]'(by omega)]) := by
      refine ⟨(isSuffixCandidate_case1_iff hi1 him hj1 hjn hk1 hkr hxy hyp).mpr ⟨W, rfl, hW.1⟩,
        fun Z hZ ↦ ?_⟩
      rcases (isSuffixCandidate_case1_iff hi1 him hj1 hjn hk1 hkr hxy hyp).mp hZ with
        ⟨Z', rfl, hZ'⟩
      have hle := hW.2 Z' hZ'
      simp only [List.length_append, List.length_singleton]
      omega
    rw [hopt.optSuffixLen_eq, hW.optSuffixLen_eq]
    simp only [List.length_append, List.length_singleton]
    exact withBot_coe_add_one W.length
  · have hno : ¬ ∃ Z : List α, IsSuffixCandidate X Y P i j k Z := by
      rintro ⟨Z, hZ⟩
      rcases (isSuffixCandidate_case1_iff hi1 him hj1 hjn hk1 hkr hxy hyp).mp hZ with
        ⟨Z', _, hZ'⟩
      exact hex ⟨Z', hZ'⟩
    rw [optSuffixLen_eq_bot_iff.mpr hno, optSuffixLen_eq_bot_iff.mpr hex, WithBot.bot_add]

/-- Exact `WithBot ℕ` recurrence for Case 2 (`x_i = y_j ≠ p_k`). -/
theorem optSuffixLen_case2 (X Y P : List α) {i j k : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ X.length) (hj1 : 1 ≤ j) (hjn : j ≤ Y.length)
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length)
    (hxy : X[i - 1]'(by omega) = Y[j - 1]'(by omega))
    (hyp : Y[j - 1]'(by omega) ≠ P[k - 1]'(by omega)) :
    optSuffixLen X Y P i j k = optSuffixLen X Y P (i - 1) (j - 1) k + 1 := by
  by_cases hex : ∃ U : List α, IsSuffixCandidate X Y P (i - 1) (j - 1) k U
  · rcases hex with ⟨U₀, hU₀⟩
    rcases exists_isOptimalSuffix_of_isSuffixCandidate hU₀ with ⟨U, hU⟩
    have hopt : IsOptimalSuffix X Y P i j k (U ++ [Y[j - 1]'(by omega)]) := by
      refine ⟨(isSuffixCandidate_case2_iff hi1 him hj1 hjn hk1 hkr hxy hyp).mpr ⟨U, rfl, hU.1⟩,
        fun Z hZ ↦ ?_⟩
      rcases (isSuffixCandidate_case2_iff hi1 him hj1 hjn hk1 hkr hxy hyp).mp hZ with
        ⟨Z', rfl, hZ'⟩
      have hle := hU.2 Z' hZ'
      simp only [List.length_append, List.length_singleton]
      omega
    rw [hopt.optSuffixLen_eq, hU.optSuffixLen_eq]
    simp only [List.length_append, List.length_singleton]
    exact withBot_coe_add_one U.length
  · have hno : ¬ ∃ Z : List α, IsSuffixCandidate X Y P i j k Z := by
      rintro ⟨Z, hZ⟩
      rcases (isSuffixCandidate_case2_iff hi1 him hj1 hjn hk1 hkr hxy hyp).mp hZ with
        ⟨Z', _, hZ'⟩
      exact hex ⟨Z', hZ'⟩
    rw [optSuffixLen_eq_bot_iff.mpr hno, optSuffixLen_eq_bot_iff.mpr hex, WithBot.bot_add]

/-- Exact `WithBot ℕ` recurrence whenever `x_i ≠ y_j` (Cases 3, 4, and repaired Case 5). -/
theorem optSuffixLen_ne (X Y P : List α) {i j k : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ X.length) (hj1 : 1 ≤ j) (hjn : j ≤ Y.length)
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length)
    (hxy : X[i - 1]'(by omega) ≠ Y[j - 1]'(by omega)) :
    optSuffixLen X Y P i j k = optSuffixLen X Y P (i - 1) j k := by
  have hiff : ∀ Z : List α, IsSuffixCandidate X Y P i j k Z ↔
      IsSuffixCandidate X Y P (i - 1) j k Z :=
    fun _ ↦ isSuffixCandidate_ne_iff hi1 him hj1 hjn hk1 hkr hxy
  by_cases hex : ∃ V : List α, IsSuffixCandidate X Y P (i - 1) j k V
  · rcases hex with ⟨V₀, hV₀⟩
    rcases exists_isOptimalSuffix_of_isSuffixCandidate hV₀ with ⟨V, hV⟩
    have hopt : IsOptimalSuffix X Y P i j k V :=
      ⟨(hiff V).mpr hV.1, fun Z hZ ↦ hV.2 Z ((hiff Z).mp hZ)⟩
    rw [hopt.optSuffixLen_eq, hV.optSuffixLen_eq]
  · have hno : ¬ ∃ Z : List α, IsSuffixCandidate X Y P i j k Z := by
      rintro ⟨Z, hZ⟩
      exact hex ⟨Z, (hiff Z).mp hZ⟩
    rw [optSuffixLen_eq_bot_iff.mpr hno, optSuffixLen_eq_bot_iff.mpr hex]

/-! ### Claim 2 (`main.tex:119-193`): Cases 1–4, Case 5 Counterexample, and Sharp Repair -/

/-- **Claim 2, Case 1 (`main.tex:122, 136-147`)**: When `x_i = y_j = p_k` and `Z` is optimal for
`(i, j, k)`, an optimal `W` exists for `(i - 1, j - 1, k - 1)` and `|Z| = |W| + 1`. -/
theorem claim2_case1 {X Y P Z : List α} {i j k : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ X.length) (hj1 : 1 ≤ j) (hjn : j ≤ Y.length)
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length)
    (hZ : IsOptimalSuffix X Y P i j k Z)
    (hxy : X[i - 1]'(by omega) = Y[j - 1]'(by omega))
    (hyp : Y[j - 1]'(by omega) = P[k - 1]'(by omega)) :
    ∃ W : List α, IsOptimalSuffix X Y P (i - 1) (j - 1) (k - 1) W ∧
      Z.length = W.length + 1 := by
  rcases (isSuffixCandidate_case1_iff hi1 him hj1 hjn hk1 hkr hxy hyp).mp hZ.1 with ⟨Z', _, hZ'⟩
  rcases exists_isOptimalSuffix_of_isSuffixCandidate hZ' with ⟨W, hW⟩
  refine ⟨W, hW, ?_⟩
  have hlen := optSuffixLen_case1 X Y P hi1 him hj1 hjn hk1 hkr hxy hyp
  rw [hZ.optSuffixLen_eq, hW.optSuffixLen_eq, ← withBot_coe_add_one] at hlen
  exact WithBot.coe_injective hlen

/-- **Claim 2, Case 2 (`main.tex:124, 149-160`)**: When `x_i = y_j ≠ p_k` and `Z` is optimal for
`(i, j, k)`, an optimal `U` exists for `(i - 1, j - 1, k)` and `|Z| = |U| + 1`. -/
theorem claim2_case2 {X Y P Z : List α} {i j k : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ X.length) (hj1 : 1 ≤ j) (hjn : j ≤ Y.length)
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length)
    (hZ : IsOptimalSuffix X Y P i j k Z)
    (hxy : X[i - 1]'(by omega) = Y[j - 1]'(by omega))
    (hyp : Y[j - 1]'(by omega) ≠ P[k - 1]'(by omega)) :
    ∃ U : List α, IsOptimalSuffix X Y P (i - 1) (j - 1) k U ∧
      Z.length = U.length + 1 := by
  rcases (isSuffixCandidate_case2_iff hi1 him hj1 hjn hk1 hkr hxy hyp).mp hZ.1 with ⟨Z', _, hZ'⟩
  rcases exists_isOptimalSuffix_of_isSuffixCandidate hZ' with ⟨U, hU⟩
  refine ⟨U, hU, ?_⟩
  have hlen := optSuffixLen_case2 X Y P hi1 him hj1 hjn hk1 hkr hxy hyp
  rw [hZ.optSuffixLen_eq, hU.optSuffixLen_eq, ← withBot_coe_add_one] at hlen
  exact WithBot.coe_injective hlen

/-- Exhaustive five-case partition of `(x_i, y_j, p_k)` (`main.tex:132-133`): Case 1
(`x_i = y_j = p_k`), Case 2 (`x_i = y_j ≠ p_k`), Case 3 (`x_i ≠ y_j, x_i ≠ p_k, y_j = p_k`),
Case 4 (`x_i ≠ y_j, x_i ≠ p_k, y_j ≠ p_k`), and Case 5 (`x_i ≠ y_j, x_i = p_k, y_j ≠ p_k`). -/
theorem claim2_case_partition (x y p : α) :
    (x = y ∧ y = p) ∨ (x = y ∧ y ≠ p) ∨
    (x ≠ y ∧ x ≠ p ∧ y = p) ∨ (x ≠ y ∧ x ≠ p ∧ y ≠ p) ∨ (x ≠ y ∧ x = p ∧ y ≠ p) := by
  by_cases hxy : x = y
  · by_cases hyp : y = p
    · exact Or.inl ⟨hxy, hyp⟩
    · exact Or.inr (Or.inl ⟨hxy, hyp⟩)
  · by_cases hxp : x = p
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hxy, hxp, fun hyp ↦ hxy (hxp.trans hyp.symm)⟩)))
    · by_cases hyp : y = p
      · exact Or.inr (Or.inr (Or.inl ⟨hxy, hxp, hyp⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hxy, hxp, hyp⟩)))

/-- **Claim 2, Cases 3, 4, and sharp repair of Case 5 (`main.tex:126-130, 162-191`)**:
Whenever `x_i ≠ y_j` (strictly generalizing Cases 3 and 4 regardless of `p_k`, and providing the
sharp repair for Case 5), if `Z` is optimal for `(i, j, k)`, then an optimal `V` exists for
`(i - 1, j, k)` (in fact `V = Z`) with `|Z| = |V|`. -/
theorem claim2_ne {X Y P Z : List α} {i j k : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ X.length) (hj1 : 1 ≤ j) (hjn : j ≤ Y.length)
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length)
    (hZ : IsOptimalSuffix X Y P i j k Z)
    (hxy : X[i - 1]'(by omega) ≠ Y[j - 1]'(by omega)) :
    ∃ V : List α, IsOptimalSuffix X Y P (i - 1) j k V ∧ Z.length = V.length := by
  have hV : IsOptimalSuffix X Y P (i - 1) j k Z :=
    ⟨(isSuffixCandidate_ne_iff hi1 him hj1 hjn hk1 hkr hxy).mp hZ.1,
      fun W hW ↦ hZ.2 W ((isSuffixCandidate_ne_iff hi1 him hj1 hjn hk1 hkr hxy).mpr hW)⟩
  exact ⟨Z, hV, rfl⟩

/-- **Counterexample to Claim 2, Case 5 (`main.tex:130, 189-191`)**:
The source paper asserts that Case 5 (`x_i ≠ y_j`, `x_i = p_k`, `y_j ≠ p_k`) cannot happen when
`Z[i, j, k]` exists. In fact, on the binary strings `X = [0, 1, 0]`, `Y = [0, 1]`, `P = [0]` at
`(i, j, k) = (3, 2, 1)`, all standing and Case 5 hypotheses hold (`x_3 = 0 ≠ 1 = y_2`,
`x_3 = 0 = p_1`, `y_2 = 1 ≠ 0 = p_1`), yet `Z = [0, 1]` satisfies conditions (1)–(4) for
`Z[3, 2, 1]`. -/
theorem claim2_case5_counterexample :
    ∃ (X Y P Z : List (Fin 2)) (i j k : ℕ)
      (hi : 1 ≤ i ∧ i ≤ X.length) (hj : 1 ≤ j ∧ j ≤ Y.length) (hk : 1 ≤ k ∧ k ≤ P.length),
      X[i - 1]'(by omega) ≠ Y[j - 1]'(by omega) ∧
      X[i - 1]'(by omega) = P[k - 1]'(by omega) ∧
      Y[j - 1]'(by omega) ≠ P[k - 1]'(by omega) ∧
      IsOptimalSuffix X Y P i j k Z := by
  refine ⟨[0, 1, 0], [0, 1], [0], [0, 1], 3, 2, 1,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    by decide, by decide, by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp only [List.take_succ_cons, List.take_zero]
      exact List.Sublist.cons_cons 0 (List.Sublist.cons_cons 1 (List.nil_sublist [0]))
    · simp
    · simp only [List.take_succ_cons, List.take_zero]
      exact List.Sublist.cons_cons 0 (List.nil_sublist [1])
  · intro W hW
    have hle := hW.length_le_right
    simpa using hle

/-- Explicit negation of the literal Case 5 impossibility statement (`main.tex:130, 189-191`). -/
theorem not_claim2_case5_impossible :
    ¬ (∀ (X Y P Z : List (Fin 2)) (i j k : ℕ)
      (hi : 1 ≤ i ∧ i ≤ X.length) (hj : 1 ≤ j ∧ j ≤ Y.length) (hk : 1 ≤ k ∧ k ≤ P.length),
      IsOptimalSuffix X Y P i j k Z →
      X[i - 1]'(by omega) ≠ Y[j - 1]'(by omega) →
      X[i - 1]'(by omega) = P[k - 1]'(by omega) →
      Y[j - 1]'(by omega) ≠ P[k - 1]'(by omega) → False) := by
  intro h
  rcases claim2_case5_counterexample with ⟨X, Y, P, Z, i, j, k, hi, hj, hk, hxy, hxp, hyp, hopt⟩
  exact h X Y P Z i j k hi hj hk hopt hxy hxp hyp

/-- **Unified repaired Claim 2 recurrence in `WithBot ℕ`**: For all `1 ≤ i ≤ m`, `1 ≤ j ≤ n`,
and `1 ≤ k ≤ r`, `optSuffixLen` satisfies the three-way recurrence unifying Cases 1, 2, and 3–5. -/
theorem claim2_repaired [DecidableEq α] (X Y P : List α) {i j k : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ X.length) (hj1 : 1 ≤ j) (hjn : j ≤ Y.length)
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length) :
    optSuffixLen X Y P i j k =
      if X[i - 1]'(by omega) = Y[j - 1]'(by omega) then
        if Y[j - 1]'(by omega) = P[k - 1]'(by omega) then
          optSuffixLen X Y P (i - 1) (j - 1) (k - 1) + 1
        else
          optSuffixLen X Y P (i - 1) (j - 1) k + 1
      else
        optSuffixLen X Y P (i - 1) j k := by
  split_ifs with hxy hyp
  · exact optSuffixLen_case1 X Y P hi1 him hj1 hjn hk1 hkr hxy hyp
  · exact optSuffixLen_case2 X Y P hi1 him hj1 hjn hk1 hkr hxy hyp
  · exact optSuffixLen_ne X Y P hi1 him hj1 hjn hk1 hkr hxy

/-! ### Claim 3 (`main.tex:198-234`): Non-existence propagation -/

/-- **Claim 3 [1] (`main.tex:201-202, 218-220`)**: If no candidate exists for `(i, j, k)` and
`x_i = y_j = p_k`, then no candidate exists for `(i - 1, j - 1, k - 1)`. -/
theorem claim3_case1 {X Y P : List α} {i j k : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ X.length) (hj1 : 1 ≤ j) (hjn : j ≤ Y.length)
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length)
    (hno : ¬ ∃ Z : List α, IsSuffixCandidate X Y P i j k Z)
    (hxy : X[i - 1]'(by omega) = Y[j - 1]'(by omega))
    (hyp : Y[j - 1]'(by omega) = P[k - 1]'(by omega)) :
    ¬ ∃ W : List α, IsSuffixCandidate X Y P (i - 1) (j - 1) (k - 1) W := by
  rintro ⟨W, hW⟩
  exact hno ⟨W ++ [Y[j - 1]'(by omega)],
    (isSuffixCandidate_case1_iff hi1 him hj1 hjn hk1 hkr hxy hyp).mpr ⟨W, rfl, hW⟩⟩

/-- **Claim 3 [2] (`main.tex:204-205, 222-224`)**: If no candidate exists for `(i, j, k)` and
`x_i = y_j ≠ p_k`, then no candidate exists for `(i - 1, j - 1, k)`. -/
theorem claim3_case2 {X Y P : List α} {i j k : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ X.length) (hj1 : 1 ≤ j) (hjn : j ≤ Y.length)
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length)
    (hno : ¬ ∃ Z : List α, IsSuffixCandidate X Y P i j k Z)
    (hxy : X[i - 1]'(by omega) = Y[j - 1]'(by omega))
    (hyp : Y[j - 1]'(by omega) ≠ P[k - 1]'(by omega)) :
    ¬ ∃ W : List α, IsSuffixCandidate X Y P (i - 1) (j - 1) k W := by
  rintro ⟨W, hW⟩
  exact hno ⟨W ++ [Y[j - 1]'(by omega)],
    (isSuffixCandidate_case2_iff hi1 him hj1 hjn hk1 hkr hxy hyp).mpr ⟨W, rfl, hW⟩⟩

/-- **Claim 3 [3], [4], and Case 5 companion (`main.tex:207-211, 226-232`)**:
Whenever `x_i ≠ y_j` (strictly generalizing [3] and [4] regardless of `p_k`, and supplying the
Case 5 companion), if no candidate exists for `(i, j, k)`, then no candidate exists for
`(i - 1, j, k)`. -/
theorem claim3_ne {X Y P : List α} {i j k : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ X.length) (hj1 : 1 ≤ j) (hjn : j ≤ Y.length)
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length)
    (hno : ¬ ∃ Z : List α, IsSuffixCandidate X Y P i j k Z)
    (hxy : X[i - 1]'(by omega) ≠ Y[j - 1]'(by omega)) :
    ¬ ∃ W : List α, IsSuffixCandidate X Y P (i - 1) j k W := by
  rintro ⟨W, hW⟩
  exact hno ⟨W, (isSuffixCandidate_ne_iff hi1 him hj1 hjn hk1 hkr hxy).mpr hW⟩

/-! ### Section 3 Boundary Conditions, `i < k ∨ j < k` Repair, and `k = 0` Recurrence -/

/-- Boundary rule (`main.tex:247-248`): `M[0][j][0] = 0`. -/
theorem optSuffixLen_zero_left_zero (X Y P : List α) (j : ℕ) :
    optSuffixLen X Y P 0 j 0 = (0 : ℕ) := by
  have hopt : IsOptimalSuffix X Y P 0 j 0 [] := by
    refine ⟨isSuffixCandidate_nil_zero X Y P 0 j, fun W hW ↦ ?_⟩
    have hle := hW.length_le_left
    simp only [Nat.zero_min, Nat.le_zero] at hle
    simp [hle]
  simpa using hopt.optSuffixLen_eq

/-- Boundary rule (`main.tex:247-248`): `M[i][0][0] = 0`. -/
theorem optSuffixLen_zero_right_zero (X Y P : List α) (i : ℕ) :
    optSuffixLen X Y P i 0 0 = (0 : ℕ) := by
  have hopt : IsOptimalSuffix X Y P i 0 0 [] := by
    refine ⟨isSuffixCandidate_nil_zero X Y P i 0, fun W hW ↦ ?_⟩
    have hle := hW.length_le_right
    simp only [Nat.zero_min, Nat.le_zero] at hle
    simp [hle]
  simpa using hopt.optSuffixLen_eq

/-- Boundary rule (`main.tex:256`): `M[0][j][k] = -∞` for `1 ≤ k ≤ P.length`. -/
theorem optSuffixLen_zero_left_pos (X Y P : List α) (j : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length) :
    optSuffixLen X Y P 0 j k = ⊥ := by
  rw [optSuffixLen_eq_bot_iff]
  rintro ⟨Z, hZ⟩
  have h1 := hZ.min_le_length
  have h2 := hZ.length_le_left
  omega

/-- Boundary rule (`main.tex:259`): `M[i][0][k] = -∞` for `1 ≤ k ≤ P.length`. -/
theorem optSuffixLen_zero_right_pos (X Y P : List α) (i : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ P.length) :
    optSuffixLen X Y P i 0 k = ⊥ := by
  rw [optSuffixLen_eq_bot_iff]
  rintro ⟨Z, hZ⟩
  have h1 := hZ.min_le_length
  have h2 := hZ.length_le_right
  omega

/-- **Sharp repair of `main.tex:243`**: Whenever `k ≤ P.length` and `i < k ∨ j < k`, no string
can be a subsequence of `X_i`, a suffix of `Y_j`, and contain `P_k` as a subsequence, so
`optSuffixLen X Y P i j k = ⊥`. -/
theorem optSuffixLen_eq_bot_of_lt_k (X Y P : List α) {i j k : ℕ}
    (hkr : k ≤ P.length) (hlt : i < k ∨ j < k) :
    optSuffixLen X Y P i j k = ⊥ := by
  rw [optSuffixLen_eq_bot_iff]
  rintro ⟨Z, hZ⟩
  have hmin := hZ.min_le_length
  have hleL := hZ.length_le_left
  have hleR := hZ.length_le_right
  omega

/-- **Counterexample to the literal `i < r ∨ j < r` remark (`main.tex:243`)**:
Line 243 asserts that if `i < r` or `j < r` (where `r = |P|`), no candidate exists for
`(i, j, k)`. On `X = Y = P = [0, 1]` (`r = 2`) at `(i, j, k) = (1, 1, 1)`, we have `i < r`
and `j < r`, yet `Z = [0]` is an optimal suffix candidate for `(1, 1, 1)` of length `1`. -/
theorem section3_lt_r_counterexample :
    ∃ (X Y P Z : List (Fin 2)) (i j k : ℕ),
      1 ≤ i ∧ i ≤ X.length ∧ 1 ≤ j ∧ j ≤ Y.length ∧ 1 ≤ k ∧ k ≤ P.length ∧
      i < P.length ∧ j < P.length ∧ IsOptimalSuffix X Y P i j k Z := by
  refine ⟨[0, 1], [0, 1], [0, 1], [0], 1, 1, 1,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp
  · intro W hW
    have hle := hW.length_le_right
    simpa using hle

/-- **Section 3, `k = 0` matching rule (`main.tex:251-253`, LCSSeqSStr)**:
When `1 ≤ i ≤ m`, `1 ≤ j ≤ n`, `k = 0`, and `x_i = y_j`,
`optSuffixLen X Y P i j 0 = optSuffixLen X Y P (i - 1) (j - 1) 0 + 1`. -/
theorem optSuffixLen_k_zero_eq (X Y P : List α) {i j : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ X.length) (hj1 : 1 ≤ j) (hjn : j ≤ Y.length)
    (hxy : X[i - 1]'(by omega) = Y[j - 1]'(by omega)) :
    optSuffixLen X Y P i j 0 = optSuffixLen X Y P (i - 1) (j - 1) 0 + 1 := by
  have hX := take_eq_take_pred_append hi1 him
  have hY := take_eq_take_pred_append hj1 hjn
  rcases exists_isOptimalSuffix_of_isSuffixCandidate
    (isSuffixCandidate_nil_zero X Y P (i - 1) (j - 1)) with ⟨W, hW⟩
  have hopt : IsOptimalSuffix X Y P i j 0 (W ++ [Y[j - 1]'(by omega)]) := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, by simp⟩
      · rw [hX, hxy]
        exact hW.1.1.append (List.Sublist.refl _)
      · rw [hY]
        exact (isSuffix_append_singleton_iff (List.append_ne_nil_of_right_ne_nil _
          (List.cons_ne_nil _ _))).mpr ⟨W, rfl, hW.1.2.1⟩
    · intro Z hZ
      rcases List.eq_nil_or_concat Z with rfl | ⟨Z', c, rfl⟩
      · simp
      · rw [List.concat_eq_append] at hZ ⊢
        have hsuf := hZ.2.1
        rw [hY] at hsuf
        rcases (isSuffix_append_singleton_iff
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).mp hsuf with
          ⟨Z'', hZeq, hsuf''⟩
        have hsubX := hZ.1
        rw [hZeq, hX, hxy] at hsubX
        have hZ'' : IsSuffixCandidate X Y P (i - 1) (j - 1) 0 Z'' :=
          ⟨sublist_of_append_singleton_eq hsubX, hsuf'', by simp⟩
        have hle := hW.2 Z'' hZ''
        have hlenEq : (Z' ++ [c]).length = (Z'' ++ [Y[j - 1]'(by omega)]).length :=
          congrArg List.length hZeq
        simp only [List.length_append, List.length_singleton] at hlenEq ⊢
        omega
  rw [hopt.optSuffixLen_eq, hW.optSuffixLen_eq]
  simp only [List.length_append, List.length_singleton]
  exact withBot_coe_add_one W.length

/-- **Section 3, `k = 0` mismatch rule (`main.tex:251-253`, LCSSeqSStr)**:
When `1 ≤ i ≤ m`, `1 ≤ j ≤ n`, `k = 0`, and `x_i ≠ y_j`,
`optSuffixLen X Y P i j 0 = optSuffixLen X Y P (i - 1) j 0`. -/
theorem optSuffixLen_k_zero_ne (X Y P : List α) {i j : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ X.length) (hj1 : 1 ≤ j) (hjn : j ≤ Y.length)
    (hxy : X[i - 1]'(by omega) ≠ Y[j - 1]'(by omega)) :
    optSuffixLen X Y P i j 0 = optSuffixLen X Y P (i - 1) j 0 := by
  have hX := take_eq_take_pred_append hi1 him
  have hY := take_eq_take_pred_append hj1 hjn
  have hiff : ∀ Z : List α, IsSuffixCandidate X Y P i j 0 Z ↔
      IsSuffixCandidate X Y P (i - 1) j 0 Z := by
    intro Z
    constructor
    · intro hZ
      rcases List.eq_nil_or_concat Z with rfl | ⟨Z', c, rfl⟩
      · exact isSuffixCandidate_nil_zero X Y P (i - 1) j
      · rw [List.concat_eq_append] at hZ ⊢
        have hsuf := hZ.2.1
        rw [hY] at hsuf
        rcases (isSuffix_append_singleton_iff
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).mp hsuf with
          ⟨Z'', hZeq, _⟩
        have hsubX := hZ.1
        rw [hZeq, hX] at hsubX
        have hsubX' : (Z'' ++ [Y[j - 1]'(by omega)]).Sublist (X.take (i - 1)) :=
          sublist_of_append_singleton_ne hsubX (Ne.symm hxy)
        rw [← hZeq] at hsubX'
        exact ⟨hsubX', hZ.2.1, by simp⟩
    · intro hZ
      refine ⟨?_, hZ.2.1, by simp⟩
      rw [hX]
      exact hZ.1.trans (List.sublist_append_left _ _)
  rcases exists_isOptimalSuffix_of_isSuffixCandidate
    (isSuffixCandidate_nil_zero X Y P (i - 1) j) with ⟨V, hV⟩
  have hopt : IsOptimalSuffix X Y P i j 0 V :=
    ⟨(hiff V).mpr hV.1, fun Z hZ ↦ hV.2 Z ((hiff Z).mp hZ)⟩
  rw [hopt.optSuffixLen_eq, hV.optSuffixLen_eq]

end Papers.arxiv_2308_01322
