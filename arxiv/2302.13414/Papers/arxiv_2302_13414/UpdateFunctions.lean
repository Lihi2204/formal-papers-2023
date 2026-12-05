module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, "Newton-type algorithms for
inverse optimization II: weighted span objective", arXiv:2302.13414 (2023-02-26),
https://arxiv.org/abs/2302.13414. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2302_13414.Feasibility

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Current Modified Cost and Update Functions `f1`–`f12` (Section 3.4 & Appendix A.2)

Formalization of the modified cost function `curCost` (`c_{[d, D]}`), the twelve step-size and
shift update functions `f1`–`f12`, their denominator positivity and algebraic identities, and
Claim 13 (`claim_inv_min_cost_span_reformulating_Delta_iplusone`) from Kristóf Bérczi, Lydia Mirabel
Mendoza-Cadena, and Kitti Varga, *Newton-type algorithms for inverse optimization II: weighted span
objective* (`arXiv:2302.13414`, 2023-02-26).

## Main declarations

- `Papers.arxiv_2302_13414.curCost`, `Papers.arxiv_2302_13414.setCost_curCost_sub`,
  `Papers.arxiv_2302_13414.setCost_curCost_sub_step`: current modified cost `c - canonDev ... d D`
  and its `(SPEC-LU)` set-cost difference identities.
- `Papers.arxiv_2302_13414.f1`–`Papers.arxiv_2302_13414.f12`: step-size and shift update
  functions for Algorithm 1.
- `Papers.arxiv_2302_13414.mu_sdiff_pos_of_not_subset`,
  `Papers.arxiv_2302_13414.mu_sdiff_pos_of_ne_of_mu_eq`,
  `Papers.arxiv_2302_13414.mu_sdiff_pos_of_mu_lt`,
  `Papers.arxiv_2302_13414.mu_sdiff_pos_of_mu_gt`, `Papers.arxiv_2302_13414.f7_denom_ge_one`,
  `Papers.arxiv_2302_13414.f7_denom_pos`, `Papers.arxiv_2302_13414.f7_denom_ne_zero`:
  strict positivity and nonzero denominator lemmas.
- `Papers.arxiv_2302_13414.claim_inv_min_cost_span_reformulating_Delta_iplusone`: equivalence of
  the `f8` and `f12` single-set quotient formulas (Claim 13).

## Source correspondence

- `main_part_2.tex`, Section 3.4 (`sec:subproblem`, lines 525–589):
  `curCost`, `f1`–`f12`.
- `main_part_2.tex`, Appendix A.2
  (, lines 1494–1514):
  `claim_inv_min_cost_span_reformulating_Delta_iplusone`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13414

/-! ### Current modified cost `curCost` -/

section CurCost

variable {S : Type*} [DecidableEq S]

/-- Current modified cost `c_{[d, D]} = c - p_{[d, D | ℓ, u | w]}` under `(SPEC-LU)` bounds. -/
noncomputable def curCost (b : SpecLUBounds S) (FStar : Finset S) (c w : S → ℝ)
    (d D : ℝ) (s : S) : ℝ :=
  c s - canonDev FStar w (b.lower FStar w) (b.upper FStar w) d D s

lemma curCost_def (b : SpecLUBounds S) (FStar : Finset S) (c w : S → ℝ) (d D : ℝ) (s : S) :
    curCost b FStar c w d D s =
      c s - canonDev FStar w (b.lower FStar w) (b.upper FStar w) d D s := rfl

@[simp, grind =] lemma curCost_of_mem_S₀ (b : SpecLUBounds S) (FStar : Finset S)
    (c w : S → ℝ) (d D : ℝ) {s : S} (hs : s ∈ b.S₀) :
    curCost b FStar c w d D s = c s := by
  rw [curCost_def, canonDev_specLU_of_mem_S₀ b FStar w d D hs, sub_zero]

/-- On `s ∈ F* \ b.S₀`, `curCost` equals `c s - (d + D) / w s` when `d + D ∈ [lin, uin]`. -/
lemma curCost_of_mem_FStar {b : SpecLUBounds S} {FStar : Finset S} (c : S → ℝ)
    {w : S → ℝ} (hw : ∀ s, 0 < w s) {d D : ℝ} (hin : inBound b.lin b.uin (d + D))
    {s : S} (hs : s ∈ FStar \ b.S₀) :
    curCost b FStar c w d D s = c s - (d + D) / w s := by
  rw [curCost_def, canonDev_specLU_of_mem_FStar hw hin hs]

/-- On `s ∉ F* ∪ b.S₀`, `curCost` equals `c s - D / w s` when `D ∈ [lout, uout]`. -/
lemma curCost_of_notMem {b : SpecLUBounds S} {FStar : Finset S} (c : S → ℝ)
    {w : S → ℝ} (hw : ∀ s, 0 < w s) {d D : ℝ} (hout : inBound b.lout b.uout D)
    {s : S} (hs : s ∉ FStar ∪ b.S₀) :
    curCost b FStar c w d D s = c s - D / w s := by
  rw [curCost_def, canonDev_specLU_of_notMem hw hout hs]

/-- Cost-difference identity for `curCost` under `(SPEC-LU)` bounds when `d + D ∈ [lin, uin]`
and `D ∈ [lout, uout]`. -/
theorem setCost_curCost_sub {b : SpecLUBounds S} (FStar F : Finset S) (c : S → ℝ)
    {w : S → ℝ} (hw : ∀ s, 0 < w s) {d D : ℝ} (hin : inBound b.lin b.uin (d + D))
    (hout : inBound b.lout b.uout D) :
    setCost (curCost b FStar c w d D) FStar - setCost (curCost b FStar c w d D) F =
      setCost c FStar - setCost c F - d * mu w b.S₀ (FStar \ F) -
        D * (mu w b.S₀ FStar - mu w b.S₀ F) :=
  setCost_sub_canonDev_specLU FStar F c hw hin hout

/-- Incremental cost-difference identity relating `curCost` at `(d', D')` and `(d, D)` when
both parameter pairs lie inside the `(SPEC-LU)` intervals. -/
theorem setCost_curCost_sub_step {b : SpecLUBounds S} (FStar F : Finset S) (c : S → ℝ)
    {w : S → ℝ} (hw : ∀ s, 0 < w s) {d D d' D' : ℝ}
    (hin : inBound b.lin b.uin (d + D)) (hout : inBound b.lout b.uout D)
    (hin' : inBound b.lin b.uin (d' + D')) (hout' : inBound b.lout b.uout D') :
    setCost (curCost b FStar c w d' D') FStar - setCost (curCost b FStar c w d' D') F =
      setCost (curCost b FStar c w d D) FStar - setCost (curCost b FStar c w d D) F -
        (d' - d) * mu w b.S₀ (FStar \ F) - (D' - D) * (mu w b.S₀ FStar - mu w b.S₀ F) := by
  rw [setCost_curCost_sub FStar F c hw hin' hout', setCost_curCost_sub FStar F c hw hin hout]
  ring

end CurCost

/-! ### Update functions `f1`–`f12`, denominators, and Claim 13 -/

section UpdateFunctions

variable {S : Type*} [DecidableEq S]

/-- Step-size update `f₁(c, F'')` when `μ(F'') = μ(F*)`. -/
noncomputable def f1 (w : S → ℝ) (S₀ FStar : Finset S) (c : S → ℝ) (F : Finset S) : ℝ :=
  (setCost c FStar - setCost c F) / mu w S₀ (FStar \ F)

/-- Shift update `f₂(c, d, D, F'')` when `μ(F'') = μ(F*)` and `uin` is exceeded. -/
noncomputable def f2 (w : S → ℝ) (S₀ FStar : Finset S) (uin : ℝ) (c : S → ℝ) (d D : ℝ)
    (F : Finset S) : ℝ :=
  uin - d - D - (setCost c FStar - setCost c F) / mu w S₀ (FStar \ F)

/-- Shift update `f₃(c, F)` eliminating a single small or large bad set `F`. -/
noncomputable def f3 (w : S → ℝ) (S₀ FStar : Finset S) (c : S → ℝ) (F : Finset S) : ℝ :=
  (setCost c FStar - setCost c F) / (mu w S₀ FStar - mu w S₀ F)

/-- Shift update `f₄(c, d, D, F')` when `F' \ S₀ ⊈ F* \ S₀` and `uin` is tight. -/
noncomputable def f4 (w : S → ℝ) (S₀ FStar : Finset S) (uin : ℝ) (c : S → ℝ) (d D : ℝ)
    (F : Finset S) : ℝ :=
  (setCost c F - setCost c FStar + (uin - d - D) * mu w S₀ (FStar \ F)) / mu w S₀ (F \ FStar)

/-- Step-size update `f₅(c, d, D, F')` paired with `f₄` when `uin` is tight. -/
noncomputable def f5 (w : S → ℝ) (S₀ FStar : Finset S) (uin : ℝ) (c : S → ℝ) (d D : ℝ)
    (F : Finset S) : ℝ :=
  (setCost c FStar - setCost c F - (uin - d - D) * (mu w S₀ FStar - mu w S₀ F)) /
    mu w S₀ (F \ FStar)

/-- Step-size update `f₆(c, D, F')` when `uout` is tight for a small bad set `F'`. -/
noncomputable def f6 (w : S → ℝ) (S₀ FStar : Finset S) (uout : ℝ) (c : S → ℝ) (D : ℝ)
    (F : Finset S) : ℝ :=
  (setCost c FStar - setCost c F - (uout - D) * (mu w S₀ FStar - mu w S₀ F)) /
    mu w S₀ (FStar \ F)

/-- Step-size update `f₇(c, F', F''')` simultaneously eliminating small `F'` and large `F'''`. -/
noncomputable def f7 (w : S → ℝ) (S₀ FStar : Finset S) (c : S → ℝ) (F' F''' : Finset S) : ℝ :=
  ((setCost c FStar - setCost c F') / (mu w S₀ FStar - mu w S₀ F') -
    (setCost c FStar - setCost c F''') / (mu w S₀ FStar - mu w S₀ F''')) /
    (mu w S₀ (FStar \ F') / (mu w S₀ FStar - mu w S₀ F') -
      mu w S₀ (FStar \ F''') / (mu w S₀ FStar - mu w S₀ F'''))

/-- Shift update `f₈(c, F', F''')` paired with `f₇` via the small set `F'`. -/
noncomputable def f8 (w : S → ℝ) (S₀ FStar : Finset S) (c : S → ℝ) (F' F''' : Finset S) : ℝ :=
  (setCost c FStar - setCost c F' - f7 w S₀ FStar c F' F''' * mu w S₀ (FStar \ F')) /
    (mu w S₀ FStar - mu w S₀ F')

/-- Step-size update `f₉(c, D, F''')` when `lout` is tight for a large bad set `F'''`. -/
noncomputable def f9 (w : S → ℝ) (S₀ FStar : Finset S) (lout : ℝ) (c : S → ℝ) (D : ℝ)
    (F : Finset S) : ℝ :=
  (setCost c FStar - setCost c F - (lout - D) * (mu w S₀ FStar - mu w S₀ F)) /
    mu w S₀ (FStar \ F)

/-- Shift update `f₁₀(c, d, D, F''')` when `lin` is tight for a large bad set `F'''`. -/
noncomputable def f10 (w : S → ℝ) (S₀ FStar : Finset S) (lin : ℝ) (c : S → ℝ) (d D : ℝ)
    (F : Finset S) : ℝ :=
  (setCost c F - setCost c FStar + (lin - d - D) * mu w S₀ (FStar \ F)) / mu w S₀ (F \ FStar)

/-- Step-size update `f₁₁(c, d, D, F''')` paired with `f₁₀` when `lin` is tight. -/
noncomputable def f11 (w : S → ℝ) (S₀ FStar : Finset S) (lin : ℝ) (c : S → ℝ) (d D : ℝ)
    (F : Finset S) : ℝ :=
  (setCost c FStar - setCost c F - (lin - d - D) * (mu w S₀ FStar - mu w S₀ F)) /
    mu w S₀ (F \ FStar)

/-- Shift update `f₁₂(c, F', F''')` paired with `f₇` via the large set `F'''`. -/
noncomputable def f12 (w : S → ℝ) (S₀ FStar : Finset S) (c : S → ℝ) (F' F''' : Finset S) : ℝ :=
  (setCost c FStar - setCost c F''' - f7 w S₀ FStar c F' F''' * mu w S₀ (FStar \ F''')) /
    (mu w S₀ FStar - mu w S₀ F''')

lemma f1_def (w : S → ℝ) (S₀ FStar : Finset S) (c : S → ℝ) (F : Finset S) :
    f1 w S₀ FStar c F = (setCost c FStar - setCost c F) / mu w S₀ (FStar \ F) := rfl

lemma f2_def (w : S → ℝ) (S₀ FStar : Finset S) (uin : ℝ) (c : S → ℝ) (d D : ℝ) (F : Finset S) :
    f2 w S₀ FStar uin c d D F =
      uin - d - D - (setCost c FStar - setCost c F) / mu w S₀ (FStar \ F) := rfl

lemma f3_def (w : S → ℝ) (S₀ FStar : Finset S) (c : S → ℝ) (F : Finset S) :
    f3 w S₀ FStar c F = (setCost c FStar - setCost c F) / (mu w S₀ FStar - mu w S₀ F) := rfl

lemma f4_def (w : S → ℝ) (S₀ FStar : Finset S) (uin : ℝ) (c : S → ℝ) (d D : ℝ) (F : Finset S) :
    f4 w S₀ FStar uin c d D F =
      (setCost c F - setCost c FStar + (uin - d - D) * mu w S₀ (FStar \ F)) /
        mu w S₀ (F \ FStar) := rfl

lemma f5_def (w : S → ℝ) (S₀ FStar : Finset S) (uin : ℝ) (c : S → ℝ) (d D : ℝ) (F : Finset S) :
    f5 w S₀ FStar uin c d D F =
      (setCost c FStar - setCost c F - (uin - d - D) * (mu w S₀ FStar - mu w S₀ F)) /
        mu w S₀ (F \ FStar) := rfl

lemma f6_def (w : S → ℝ) (S₀ FStar : Finset S) (uout : ℝ) (c : S → ℝ) (D : ℝ) (F : Finset S) :
    f6 w S₀ FStar uout c D F =
      (setCost c FStar - setCost c F - (uout - D) * (mu w S₀ FStar - mu w S₀ F)) /
        mu w S₀ (FStar \ F) := rfl

lemma f7_def (w : S → ℝ) (S₀ FStar : Finset S) (c : S → ℝ) (F' F''' : Finset S) :
    f7 w S₀ FStar c F' F''' =
      ((setCost c FStar - setCost c F') / (mu w S₀ FStar - mu w S₀ F') -
        (setCost c FStar - setCost c F''') / (mu w S₀ FStar - mu w S₀ F''')) /
        (mu w S₀ (FStar \ F') / (mu w S₀ FStar - mu w S₀ F') -
          mu w S₀ (FStar \ F''') / (mu w S₀ FStar - mu w S₀ F''')) := rfl

lemma f8_def (w : S → ℝ) (S₀ FStar : Finset S) (c : S → ℝ) (F' F''' : Finset S) :
    f8 w S₀ FStar c F' F''' =
      (setCost c FStar - setCost c F' - f7 w S₀ FStar c F' F''' * mu w S₀ (FStar \ F')) /
        (mu w S₀ FStar - mu w S₀ F') := rfl

lemma f9_def (w : S → ℝ) (S₀ FStar : Finset S) (lout : ℝ) (c : S → ℝ) (D : ℝ) (F : Finset S) :
    f9 w S₀ FStar lout c D F =
      (setCost c FStar - setCost c F - (lout - D) * (mu w S₀ FStar - mu w S₀ F)) /
        mu w S₀ (FStar \ F) := rfl

lemma f10_def (w : S → ℝ) (S₀ FStar : Finset S) (lin : ℝ) (c : S → ℝ) (d D : ℝ) (F : Finset S) :
    f10 w S₀ FStar lin c d D F =
      (setCost c F - setCost c FStar + (lin - d - D) * mu w S₀ (FStar \ F)) /
        mu w S₀ (F \ FStar) := rfl

lemma f11_def (w : S → ℝ) (S₀ FStar : Finset S) (lin : ℝ) (c : S → ℝ) (d D : ℝ) (F : Finset S) :
    f11 w S₀ FStar lin c d D F =
      (setCost c FStar - setCost c F - (lin - d - D) * (mu w S₀ FStar - mu w S₀ F)) /
        mu w S₀ (F \ FStar) := rfl

lemma f12_def (w : S → ℝ) (S₀ FStar : Finset S) (c : S → ℝ) (F' F''' : Finset S) :
    f12 w S₀ FStar c F' F''' =
      (setCost c FStar - setCost c F''' - f7 w S₀ FStar c F' F''' * mu w S₀ (FStar \ F''')) /
        (mu w S₀ FStar - mu w S₀ F''') := rfl

/-! #### Denominator positivity and nonzero lemmas -/

/-- If `A \ S₀ ⊈ B \ S₀`, then `0 < μ(A \ B)`. -/
theorem mu_sdiff_pos_of_not_subset {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ A B : Finset S}
    (h : ¬ (A \ S₀ ⊆ B \ S₀)) : 0 < mu w S₀ (A \ B) := by
  rw [Finset.not_subset] at h
  obtain ⟨s, hsA, hsB⟩ := h
  refine mu_pos hw ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · exact (Finset.mem_sdiff.mp hsA).1
  · intro hB
    exact hsB (Finset.mem_sdiff.mpr ⟨hB, (Finset.mem_sdiff.mp hsA).2⟩)
  · exact (Finset.mem_sdiff.mp hsA).2

/-- If `μ(F) = μ(F*)` and `F \ S₀ ≠ F* \ S₀`, then `0 < μ(F* \ F)`. -/
theorem mu_sdiff_pos_of_ne_of_mu_eq {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    (heq : mu w S₀ F = mu w S₀ FStar) (hne : F \ S₀ ≠ FStar \ S₀) :
    0 < mu w S₀ (FStar \ F) := by
  have hdiff : mu w S₀ (FStar \ F) = mu w S₀ (F \ FStar) := by
    linarith [mu_sub_mu w S₀ FStar F]
  by_cases h1 : FStar \ S₀ ⊆ F \ S₀
  · by_cases h2 : F \ S₀ ⊆ FStar \ S₀
    · exact absurd (Finset.Subset.antisymm h2 h1) hne
    · rw [hdiff]
      exact mu_sdiff_pos_of_not_subset hw h2
  · exact mu_sdiff_pos_of_not_subset hw h1

/-- If `μ(F) = μ(F*)` and `F \ S₀ ≠ F* \ S₀`, then `0 < μ(F \ F*)`. -/
theorem mu_sdiff_pos_of_ne_of_mu_eq' {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    (heq : mu w S₀ F = mu w S₀ FStar) (hne : F \ S₀ ≠ FStar \ S₀) :
    0 < mu w S₀ (F \ FStar) := by
  have hdiff : mu w S₀ (FStar \ F) = mu w S₀ (F \ FStar) := by
    linarith [mu_sub_mu w S₀ FStar F]
  rw [← hdiff]
  exact mu_sdiff_pos_of_ne_of_mu_eq hw heq hne

/-- If `μ(F) < μ(F*)`, then `0 < μ(F* \ F)`. -/
theorem mu_sdiff_pos_of_mu_lt {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    (hlt : mu w S₀ F < mu w S₀ FStar) : 0 < mu w S₀ (FStar \ F) := by
  have hsub := mu_sub_mu w S₀ FStar F
  linarith [mu_nonneg hw S₀ (F \ FStar)]

/-- If `μ(F*) < μ(F)`, then `0 < μ(F \ F*)`. -/
theorem mu_sdiff_pos_of_mu_gt {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    (hgt : mu w S₀ FStar < mu w S₀ F) : 0 < mu w S₀ (F \ FStar) := by
  have hsub := mu_sub_mu w S₀ FStar F
  linarith [mu_nonneg hw S₀ (FStar \ F)]

/-- When `μ(F') < μ(F*) < μ(F''')`, the denominator of `f₇` is at least `1`. -/
theorem f7_denom_ge_one {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F' F''' : Finset S}
    (hF' : mu w S₀ F' < mu w S₀ FStar) (hF''' : mu w S₀ FStar < mu w S₀ F''') :
    1 ≤ mu w S₀ (FStar \ F') / (mu w S₀ FStar - mu w S₀ F') -
      mu w S₀ (FStar \ F''') / (mu w S₀ FStar - mu w S₀ F''') := by
  have hA : 0 < mu w S₀ FStar - mu w S₀ F' := sub_pos.mpr hF'
  have hB : 0 < mu w S₀ F''' - mu w S₀ FStar := sub_pos.mpr hF'''
  have h1 : 1 ≤ mu w S₀ (FStar \ F') / (mu w S₀ FStar - mu w S₀ F') := by
    rw [le_div_iff₀ hA, one_mul, mu_sub_mu w S₀ FStar F']
    linarith [mu_nonneg hw S₀ (F' \ FStar)]
  have h2 : 0 ≤ -(mu w S₀ (FStar \ F''') / (mu w S₀ FStar - mu w S₀ F''')) := by
    have heq : -(mu w S₀ (FStar \ F''') / (mu w S₀ FStar - mu w S₀ F''')) =
        mu w S₀ (FStar \ F''') / (mu w S₀ F''' - mu w S₀ FStar) := by
      have hnz : mu w S₀ FStar - mu w S₀ F''' ≠ 0 := sub_ne_zero.mpr hF'''.ne
      have hnz' : mu w S₀ F''' - mu w S₀ FStar ≠ 0 := hB.ne'
      field_simp
      ring
    rw [heq]
    exact div_nonneg (mu_nonneg hw S₀ _) hB.le
  linarith

/-- Strict positivity of the denominator of `f₇` when `μ(F') < μ(F*) < μ(F''')`. -/
theorem f7_denom_pos {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F' F''' : Finset S}
    (hF' : mu w S₀ F' < mu w S₀ FStar) (hF''' : mu w S₀ FStar < mu w S₀ F''') :
    0 < mu w S₀ (FStar \ F') / (mu w S₀ FStar - mu w S₀ F') -
      mu w S₀ (FStar \ F''') / (mu w S₀ FStar - mu w S₀ F''') :=
  lt_of_lt_of_le zero_lt_one (f7_denom_ge_one hw hF' hF''')

/-- Nonzero denominator of `f₇` when `μ(F') < μ(F*) < μ(F''')`. -/
theorem f7_denom_ne_zero {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F' F''' : Finset S}
    (hF' : mu w S₀ F' < mu w S₀ FStar) (hF''' : mu w S₀ FStar < mu w S₀ F''') :
    mu w S₀ (FStar \ F') / (mu w S₀ FStar - mu w S₀ F') -
      mu w S₀ (FStar \ F''') / (mu w S₀ FStar - mu w S₀ F''') ≠ 0 :=
  (f7_denom_pos hw hF' hF''').ne'

/-! #### Algebraic identities for `f1`–`f12` and Claim 13 -/

/-- If `A \ S₀ ⊆ B \ S₀`, then `μ(A \ B) = 0`. -/
lemma mu_sdiff_empty_of_subset {w : S → ℝ} {S₀ A B : Finset S} (hsub : A \ S₀ ⊆ B \ S₀) :
    mu w S₀ (A \ B) = 0 := by
  have h0 : (A \ B) \ S₀ = ∅ := by
    ext s; simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
    intro hsAB hs₀
    exact hsAB.2 (Finset.mem_sdiff.mp (hsub (Finset.mem_sdiff.mpr ⟨hsAB.1, hs₀⟩))).1
  rw [mu_def, h0, invWeightSum_empty]

/-- Clearing the denominator in `f1`. -/
lemma f1_mul {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S} (c : S → ℝ)
    (heq : mu w S₀ F = mu w S₀ FStar) (hne : F \ S₀ ≠ FStar \ S₀) :
    f1 w S₀ FStar c F * mu w S₀ (FStar \ F) = setCost c FStar - setCost c F := by
  rw [f1_def, div_mul_cancel₀ _ (mu_sdiff_pos_of_ne_of_mu_eq hw heq hne).ne']

/-- Clearing the denominator in `f3`. -/
lemma f3_mul {S₀ FStar F : Finset S} {w : S → ℝ} (c : S → ℝ)
    (hne : mu w S₀ FStar - mu w S₀ F ≠ 0) :
    f3 w S₀ FStar c F * (mu w S₀ FStar - mu w S₀ F) = setCost c FStar - setCost c F := by
  rw [f3_def, div_mul_cancel₀ _ hne]

/-- Sum identity `f4 + f5 = uin - d - D`. -/
lemma f4_add_f5 {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    (hsub : ¬ (F \ S₀ ⊆ FStar \ S₀)) (uin : ℝ) (c : S → ℝ) (d D : ℝ) :
    f4 w S₀ FStar uin c d D F + f5 w S₀ FStar uin c d D F = uin - d - D := by
  have hpos := mu_sdiff_pos_of_not_subset hw hsub
  have hmu := mu_sub_mu w S₀ FStar F
  rw [f4_def, f5_def]
  field_simp [hpos.ne']
  rw [hmu]
  ring

/-- Combined cancellation identity for `(f4, f5)`. -/
lemma f4_mul_add_f5_mul {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    (hsub : ¬ (F \ S₀ ⊆ FStar \ S₀)) (uin : ℝ) (c : S → ℝ) (d D : ℝ) :
    f4 w S₀ FStar uin c d D F * (mu w S₀ FStar - mu w S₀ F) +
      f5 w S₀ FStar uin c d D F * mu w S₀ (FStar \ F) = setCost c FStar - setCost c F := by
  have hpos := mu_sdiff_pos_of_not_subset hw hsub
  have hmu := mu_sub_mu w S₀ FStar F
  rw [f4_def, f5_def]
  field_simp [hpos.ne']
  rw [hmu]
  ring

/-- Clearing the denominator in `f6`. -/
lemma f6_mul {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    (hlt : mu w S₀ F < mu w S₀ FStar) (uout : ℝ) (c : S → ℝ) (D : ℝ) :
    f6 w S₀ FStar uout c D F * mu w S₀ (FStar \ F) =
      setCost c FStar - setCost c F - (uout - D) * (mu w S₀ FStar - mu w S₀ F) := by
  rw [f6_def, div_mul_cancel₀ _ (mu_sdiff_pos_of_mu_lt hw hlt).ne']

/-- When `F \ S₀ ⊆ F* \ S₀` and `μ(F) < μ(F*)`, `f6 + (uout - D) = f3`. -/
lemma f6_add_sub_eq_f3_of_subset {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    (hlt : mu w S₀ F < mu w S₀ FStar) (hsub : F \ S₀ ⊆ FStar \ S₀)
    (uout : ℝ) (c : S → ℝ) (D : ℝ) :
    f6 w S₀ FStar uout c D F + (uout - D) = f3 w S₀ FStar c F := by
  have hpos := mu_sdiff_pos_of_mu_lt hw hlt
  have hmu : mu w S₀ FStar - mu w S₀ F = mu w S₀ (FStar \ F) := by
    linarith [mu_sub_mu w S₀ FStar F, mu_sdiff_empty_of_subset (w := w) hsub]
  rw [f6_def, f3_def, hmu]
  field_simp [hpos.ne']
  ring

/-- Clearing the denominator in `f8`. -/
lemma f8_mul {S₀ FStar F' F''' : Finset S} {w : S → ℝ} (c : S → ℝ)
    (hF' : mu w S₀ F' < mu w S₀ FStar) :
    f8 w S₀ FStar c F' F''' * (mu w S₀ FStar - mu w S₀ F') =
      setCost c FStar - setCost c F' - f7 w S₀ FStar c F' F''' * mu w S₀ (FStar \ F') := by
  rw [f8_def, div_mul_cancel₀ _ (sub_ne_zero.mpr hF'.ne')]

/-- Clearing the denominator in `f9`. -/
lemma f9_mul {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    (hsub : ¬ (FStar \ S₀ ⊆ F \ S₀)) (lout : ℝ) (c : S → ℝ) (D : ℝ) :
    f9 w S₀ FStar lout c D F * mu w S₀ (FStar \ F) =
      setCost c FStar - setCost c F - (lout - D) * (mu w S₀ FStar - mu w S₀ F) := by
  rw [f9_def, div_mul_cancel₀ _ (mu_sdiff_pos_of_not_subset hw hsub).ne']

/-- Sum identity `f10 + f11 = lin - d - D`. -/
lemma f10_add_f11 {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    (hgt : mu w S₀ FStar < mu w S₀ F) (lin : ℝ) (c : S → ℝ) (d D : ℝ) :
    f10 w S₀ FStar lin c d D F + f11 w S₀ FStar lin c d D F = lin - d - D := by
  have hpos := mu_sdiff_pos_of_mu_gt hw hgt
  have hmu := mu_sub_mu w S₀ FStar F
  rw [f10_def, f11_def]
  field_simp [hpos.ne']
  rw [hmu]
  ring

/-- Combined cancellation identity for `(f10, f11)`. -/
lemma f10_mul_add_f11_mul {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    (hgt : mu w S₀ FStar < mu w S₀ F) (lin : ℝ) (c : S → ℝ) (d D : ℝ) :
    f10 w S₀ FStar lin c d D F * (mu w S₀ FStar - mu w S₀ F) +
      f11 w S₀ FStar lin c d D F * mu w S₀ (FStar \ F) = setCost c FStar - setCost c F := by
  have hpos := mu_sdiff_pos_of_mu_gt hw hgt
  have hmu := mu_sub_mu w S₀ FStar F
  rw [f10_def, f11_def]
  field_simp [hpos.ne']
  rw [hmu]
  ring

/-- Clearing the denominator in `f12`. -/
lemma f12_mul {S₀ FStar F' F''' : Finset S} {w : S → ℝ} (c : S → ℝ)
    (hF''' : mu w S₀ FStar < mu w S₀ F''') :
    f12 w S₀ FStar c F' F''' * (mu w S₀ FStar - mu w S₀ F''') =
      setCost c FStar - setCost c F''' -
        f7 w S₀ FStar c F' F''' * mu w S₀ (FStar \ F''') := by
  rw [f12_def, div_mul_cancel₀ _ (sub_ne_zero.mpr hF'''.ne)]

/-- When `F' \ S₀ ⊆ F* \ S₀` and `μ(F') < μ(F*)`, `f7 + f8 = f3`. -/
lemma f7_add_f8_eq_f3_of_subset {S₀ FStar F' F''' : Finset S} {w : S → ℝ} (c : S → ℝ)
    (hF' : mu w S₀ F' < mu w S₀ FStar) (hsub : F' \ S₀ ⊆ FStar \ S₀) :
    f7 w S₀ FStar c F' F''' + f8 w S₀ FStar c F' F''' = f3 w S₀ FStar c F' := by
  have hnz : mu w S₀ FStar - mu w S₀ F' ≠ 0 := sub_ne_zero.mpr hF'.ne'
  have hmu : mu w S₀ (FStar \ F') = mu w S₀ FStar - mu w S₀ F' := by
    linarith [mu_sub_mu w S₀ FStar F', mu_sdiff_empty_of_subset (w := w) hsub]
  rw [f8_def, f3_def, hmu]
  field_simp [hnz]
  ring

/-- When `F* \ S₀ ⊆ F \ S₀` and `μ(F*) < μ(F)`, `f10 = f3`. -/
lemma f10_eq_f3_of_subset {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ FStar F : Finset S}
    (hgt : mu w S₀ FStar < mu w S₀ F) (hsub : FStar \ S₀ ⊆ F \ S₀)
    (lin : ℝ) (c : S → ℝ) (d D : ℝ) :
    f10 w S₀ FStar lin c d D F = f3 w S₀ FStar c F := by
  have hpos := mu_sdiff_pos_of_mu_gt hw hgt
  have h0 : mu w S₀ (FStar \ F) = 0 := mu_sdiff_empty_of_subset hsub
  have hmu : mu w S₀ FStar - mu w S₀ F = -mu w S₀ (F \ FStar) := by
    linarith [mu_sub_mu w S₀ FStar F]
  rw [f10_def, f3_def, h0, hmu]
  field_simp [hpos.ne']
  ring

/-- When `F* \ S₀ ⊆ F''' \ S₀`, `f12 = f3`. -/
lemma f12_eq_f3_of_subset {S₀ FStar F' F''' : Finset S} {w : S → ℝ} (c : S → ℝ)
    (hsub : FStar \ S₀ ⊆ F''' \ S₀) :
    f12 w S₀ FStar c F' F''' = f3 w S₀ FStar c F''' := by
  have h0 : mu w S₀ (FStar \ F''') = 0 := mu_sdiff_empty_of_subset hsub
  rw [f12_def, f3_def, h0, mul_zero, sub_zero]

/-- When `μ(F') < μ(F*) < μ(F''')`, the shift updates `f8` and `f12` coincide and admit both
single-set quotient representations in terms of `f7`. -/
theorem claim_inv_min_cost_span_reformulating_Delta_iplusone {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {S₀ FStar F' F''' : Finset S} (c : S → ℝ)
    (hF' : mu w S₀ F' < mu w S₀ FStar) (hF''' : mu w S₀ FStar < mu w S₀ F''') :
    f8 w S₀ FStar c F' F''' =
      (setCost c FStar - setCost c F''' -
          f7 w S₀ FStar c F' F''' * mu w S₀ (FStar \ F''')) /
        (mu w S₀ FStar - mu w S₀ F''') ∧
    f12 w S₀ FStar c F' F''' =
      (setCost c FStar - setCost c F' -
          f7 w S₀ FStar c F' F''' * mu w S₀ (FStar \ F')) /
        (mu w S₀ FStar - mu w S₀ F') := by
  have hD : mu w S₀ (FStar \ F') / (mu w S₀ FStar - mu w S₀ F') -
      mu w S₀ (FStar \ F''') / (mu w S₀ FStar - mu w S₀ F''') ≠ 0 :=
    f7_denom_ne_zero hw hF' hF'''
  have hcross : f8 w S₀ FStar c F' F''' = f12 w S₀ FStar c F' F''' := by
    rw [← sub_eq_zero]
    have hsplit : f8 w S₀ FStar c F' F''' - f12 w S₀ FStar c F' F''' =
        ((setCost c FStar - setCost c F') / (mu w S₀ FStar - mu w S₀ F') -
          (setCost c FStar - setCost c F''') / (mu w S₀ FStar - mu w S₀ F''')) -
          f7 w S₀ FStar c F' F''' *
            (mu w S₀ (FStar \ F') / (mu w S₀ FStar - mu w S₀ F') -
              mu w S₀ (FStar \ F''') / (mu w S₀ FStar - mu w S₀ F''')) := by
      rw [f8_def, f12_def]
      ring
    rw [hsplit, f7_def, div_mul_cancel₀ _ hD, sub_self]
  exact ⟨hcross.trans (f12_def w S₀ FStar c F' F'''),
    hcross.symm.trans (f8_def w S₀ FStar c F' F''')⟩

end UpdateFunctions

end Papers.arxiv_2302_13414
