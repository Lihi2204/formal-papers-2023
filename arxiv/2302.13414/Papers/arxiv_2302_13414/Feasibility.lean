module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, "Newton-type algorithms for
inverse optimization II: weighted span objective", arXiv:2302.13414 (2023-02-26),
https://arxiv.org/abs/2302.13414. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2302_13414.OptimalDeviation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized Bound Constraints and Feasibility Characterization (Sections 3.2–3.3)

Formalization of the modified `(SPEC-LU)` bound constraints, the reduced reciprocal-weight measure
$\mu(X) = \frac{1}{w}(X \setminus S_0)$, the feasibility characterization for `(SPEC-LU)`
subproblems (Section 3.3), and the bounded-parameter optimal canonical vector lemma from
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, *Newton-type algorithms for
inverse optimization II: weighted span objective* (`arXiv:2302.13414`, 2023-02-26).

## Main declarations

- `Papers.arxiv_2302_13414.SpecLUBounds`, `Papers.arxiv_2302_13414.SpecLUBounds.lower`,
  `Papers.arxiv_2302_13414.SpecLUBounds.upper`: parameters `(S₀, lin, lout, uin, uout)` and
  coordinatewise lower/upper bounds for `(SPEC-LU)`.
- `Papers.arxiv_2302_13414.mu`: reduced reciprocal-weight sum
  $\mu(X) = \sum_{s \in X \setminus S_0} w(s)^{-1}$.
- `Papers.arxiv_2302_13414.IsSpecLU`, `Papers.arxiv_2302_13414.IsPaperSpecLU`,
  `Papers.arxiv_2302_13414.botLeTop_specLU`: repaired `(SPEC-LU)` conditions, literal printed
  conditions with double weight scaling, and interval nonemptiness `ℓ ≤ u`.
- `Papers.arxiv_2302_13414.setCost_sub_canonDev_specLU`,
  `Papers.arxiv_2302_13414.weightedSpan_canonDev_specLU_le`,
  `Papers.arxiv_2302_13414.weightedSpan_canonDev_specLU_eq`: cost-difference and weighted-span
  identities for canonical deviation vectors under `(SPEC-LU)` bounds.
- `Papers.arxiv_2302_13414.m1Set`, `Papers.arxiv_2302_13414.m2Set`,
  `Papers.arxiv_2302_13414.m3Set`, `Papers.arxiv_2302_13414.m4Set`,
  `Papers.arxiv_2302_13414.m1Prime`, `Papers.arxiv_2302_13414.m2Prime`,
  `Papers.arxiv_2302_13414.m3Prime`, `Papers.arxiv_2302_13414.m4Prime`,
  `Papers.arxiv_2302_13414.lem_inv_min_cost_span_ns_cond_a`,
  `Papers.arxiv_2302_13414.lem_inv_min_cost_span_ns_cond_b`,
  `Papers.arxiv_2302_13414.lem_inv_min_cost_span_ns_cond_c`,
  `Papers.arxiv_2302_13414.lem_inv_min_cost_span_ns_cond_d`,
  `Papers.arxiv_2302_13414.lem_inv_min_cost_span_ns_cond_for_infeas`: necessary and sufficient
  conditions for feasibility of `(SPEC-LU)` subproblems (Section 3.3).
- `Papers.arxiv_2302_13414.lemma_inv_min_cost_span_opt_dev_vector_v2`: existence of an optimal
  canonical deviation vector with parameters satisfying `lout ≤ Δ ≤ uout` and `lin ≤ δ + Δ ≤ uin`.

## Source correspondence

- `main_part_2.tex`, Section 3.2 (`sec:bounds`, lines 367–405):
  `SpecLUBounds`, `IsSpecLU`, `IsPaperSpecLU`, `mu`.
- `main_part_2.tex`, Section 3.3 (`sec:feasibility`,
  ): `m1Set`–`m4Set`, `m1Prime`–`m4Prime`,
  `lem_inv_min_cost_span_ns_cond_a`–`d`, `lem_inv_min_cost_span_ns_cond_for_infeas`.
- `main_part_2.tex`, Section 3.4 & Appendix A.6
  (, lines 834–836, 2049–2056):
  `lemma_inv_min_cost_span_opt_dev_vector_v2`.

## Formalization Notes

- In `(SPEC-LU)` (`main_part_2.tex`, lines 396–398), the printed inequalities multiply `lout`,
  `lin`, `uout`, `uin` by weights `w(s)` even though `ℓ(s)` and `u(s)` already divide by `w(s)`;
  `IsSpecLU` uses the intended unweighted comparisons `lout ≤ lin` and `uout ≤ uin`, while
  `IsPaperSpecLU` records the literal printed condition.
- In Lemma `\ref{lem:inv_min_cost_span_n&s_cond_for_infeas}`(d) (`main_part_2.tex`, lines
  448–458), `canonDev` must use `(max 0 m4' - min 0 m3')` and `(min 0 m3')` rather than
  `m4' - m3'` and `m3'` so that the parameter order `0 ≤ δ` holds and cross-differences remain
  controlled when `m4' < 0` or `m3' > 0`.
- In Lemma `\ref{lemma:inv_min_cost_span_opt_dev_vector_v2}` (`main_part_2.tex`, lines 2052–2056),
  when `F* \ S₀` or `(S \ F*) \ S₀` is empty, `Δ' ≤ uout` or `lin ≤ δ' + Δ'` may fail before
  clamping `(δ' + Δ')` and `Δ'` to `[lin, uin]` and `[lout, uout]`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13414

/-! ### Section 3.2: `(SPEC-LU)` bound parameters and reduced measure `μ` -/

section SpecLU

variable {S : Type*}

/-- Parameters defining normalized `(SPEC-LU)` box constraints on `S`. -/
@[ext] structure SpecLUBounds (S : Type*) where
  /-- Fixed-zero subset `S₀ ⊆ S` where `ℓ(s) = u(s) = 0`. -/
  S₀ : Finset S
  /-- Scaled lower bound on `F* \ S₀`. -/
  lin : WithBot ℝ
  /-- Scaled lower bound on `(S \ F*) \ S₀`. -/
  lout : WithBot ℝ
  /-- Scaled upper bound on `F* \ S₀`. -/
  uin : WithTop ℝ
  /-- Scaled upper bound on `(S \ F*) \ S₀`. -/
  uout : WithTop ℝ

/-- Lower bound function `ℓ : S → WithBot ℝ` induced by `b : SpecLUBounds S`. -/
noncomputable def SpecLUBounds.lower [DecidableEq S] (b : SpecLUBounds S)
    (FStar : Finset S) (w : S → ℝ) (s : S) : WithBot ℝ :=
  if s ∈ b.S₀ then ((0 : ℝ) : WithBot ℝ)
  else if s ∈ FStar then scaleBot (w s)⁻¹ b.lin else scaleBot (w s)⁻¹ b.lout

/-- Upper bound function `u : S → WithTop ℝ` induced by `b : SpecLUBounds S`. -/
noncomputable def SpecLUBounds.upper [DecidableEq S] (b : SpecLUBounds S)
    (FStar : Finset S) (w : S → ℝ) (s : S) : WithTop ℝ :=
  if s ∈ b.S₀ then ((0 : ℝ) : WithTop ℝ)
  else if s ∈ FStar then scaleTop (w s)⁻¹ b.uin else scaleTop (w s)⁻¹ b.uout

lemma SpecLUBounds.lower_def [DecidableEq S] (b : SpecLUBounds S)
    (FStar : Finset S) (w : S → ℝ) (s : S) :
    b.lower FStar w s =
      if s ∈ b.S₀ then ((0 : ℝ) : WithBot ℝ)
      else if s ∈ FStar then scaleBot (w s)⁻¹ b.lin else scaleBot (w s)⁻¹ b.lout := rfl

lemma SpecLUBounds.upper_def [DecidableEq S] (b : SpecLUBounds S)
    (FStar : Finset S) (w : S → ℝ) (s : S) :
    b.upper FStar w s =
      if s ∈ b.S₀ then ((0 : ℝ) : WithTop ℝ)
      else if s ∈ FStar then scaleTop (w s)⁻¹ b.uin else scaleTop (w s)⁻¹ b.uout := rfl

@[simp, grind =] lemma SpecLUBounds.lower_of_mem_S₀ [DecidableEq S] (b : SpecLUBounds S)
    (FStar : Finset S) (w : S → ℝ) {s : S} (hs : s ∈ b.S₀) :
    b.lower FStar w s = ((0 : ℝ) : WithBot ℝ) := by
  simp [lower_def, hs]

@[simp, grind =] lemma SpecLUBounds.lower_of_mem_FStar [DecidableEq S] (b : SpecLUBounds S)
    (FStar : Finset S) (w : S → ℝ) {s : S} (hs₀ : s ∉ b.S₀) (hsF : s ∈ FStar) :
    b.lower FStar w s = scaleBot (w s)⁻¹ b.lin := by
  simp [lower_def, hs₀, hsF]

@[simp, grind =] lemma SpecLUBounds.lower_of_notMem [DecidableEq S] (b : SpecLUBounds S)
    (FStar : Finset S) (w : S → ℝ) {s : S} (hs₀ : s ∉ b.S₀) (hsF : s ∉ FStar) :
    b.lower FStar w s = scaleBot (w s)⁻¹ b.lout := by
  simp [lower_def, hs₀, hsF]

@[simp, grind =] lemma SpecLUBounds.upper_of_mem_S₀ [DecidableEq S] (b : SpecLUBounds S)
    (FStar : Finset S) (w : S → ℝ) {s : S} (hs : s ∈ b.S₀) :
    b.upper FStar w s = ((0 : ℝ) : WithTop ℝ) := by
  simp [upper_def, hs]

@[simp, grind =] lemma SpecLUBounds.upper_of_mem_FStar [DecidableEq S] (b : SpecLUBounds S)
    (FStar : Finset S) (w : S → ℝ) {s : S} (hs₀ : s ∉ b.S₀) (hsF : s ∈ FStar) :
    b.upper FStar w s = scaleTop (w s)⁻¹ b.uin := by
  simp [upper_def, hs₀, hsF]

@[simp, grind =] lemma SpecLUBounds.upper_of_notMem [DecidableEq S] (b : SpecLUBounds S)
    (FStar : Finset S) (w : S → ℝ) {s : S} (hs₀ : s ∉ b.S₀) (hsF : s ∉ FStar) :
    b.upper FStar w s = scaleTop (w s)⁻¹ b.uout := by
  simp [upper_def, hs₀, hsF]

/-- Reduced reciprocal-weight sum `μ(X) = (1/w)(X \ S₀)`. -/
noncomputable def mu [DecidableEq S] (w : S → ℝ) (S₀ X : Finset S) : ℝ :=
  invWeightSum w (X \ S₀)

lemma mu_def [DecidableEq S] (w : S → ℝ) (S₀ X : Finset S) :
    mu w S₀ X = invWeightSum w (X \ S₀) := rfl

@[simp, grind =] lemma mu_empty [DecidableEq S] (w : S → ℝ) (S₀ : Finset S) :
    mu w S₀ ∅ = 0 := by
  simp [mu_def]

/-- `mu w S₀ X` is nonnegative when weights are positive. -/
theorem mu_nonneg [DecidableEq S] {w : S → ℝ} (hw : ∀ s, 0 < w s) (S₀ X : Finset S) :
    0 ≤ mu w S₀ X :=
  invWeightSum_nonneg hw (X \ S₀)

/-- `mu w S₀ X` is strictly positive when `X \ S₀` is nonempty and weights are positive. -/
theorem mu_pos [DecidableEq S] {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ X : Finset S}
    (hX : (X \ S₀).Nonempty) : 0 < mu w S₀ X :=
  invWeightSum_pos hw hX

/-- `mu w S₀ X = 0` iff `X ⊆ S₀` when weights are positive. -/
theorem mu_eq_zero_iff [DecidableEq S] {w : S → ℝ} (hw : ∀ s, 0 < w s) {S₀ X : Finset S} :
    mu w S₀ X = 0 ↔ X ⊆ S₀ := by
  rw [mu_def, invWeightSum_eq_zero_iff hw, Finset.sdiff_eq_empty_iff_subset]

/-- Monotonicity of `mu w S₀` under subset inclusion. -/
theorem mu_le_of_subset [DecidableEq S] {w : S → ℝ} (hw : ∀ s, 0 < w s) (S₀ : Finset S)
    {A B : Finset S} (h : A ⊆ B) : mu w S₀ A ≤ mu w S₀ B :=
  invWeightSum_le_of_subset hw (Finset.sdiff_subset_sdiff h Finset.Subset.rfl)

private lemma sdiff_sdiff_eq_sdiff [DecidableEq S] (A B S₀ : Finset S) :
    (A \ S₀) \ (B \ S₀) = (A \ B) \ S₀ := by
  ext s
  simp only [Finset.mem_sdiff]
  tauto

/-- Symmetric difference identity for `mu`: `mu A - mu B = mu (A \ B) - mu (B \ A)`. -/
theorem mu_sub_mu [DecidableEq S] (w : S → ℝ) (S₀ A B : Finset S) :
    mu w S₀ A - mu w S₀ B = mu w S₀ (A \ B) - mu w S₀ (B \ A) := by
  simp only [mu_def]
  rw [invWeightSum_sub_invWeightSum w (A \ S₀) (B \ S₀), sdiff_sdiff_eq_sdiff,
    sdiff_sdiff_eq_sdiff]

/-- Splitting `mu w S₀ A` into `(A ∩ B)` and `(A \ B)`. -/
theorem mu_inter_add_sdiff [DecidableEq S] (w : S → ℝ) (S₀ A B : Finset S) :
    mu w S₀ (A ∩ B) + mu w S₀ (A \ B) = mu w S₀ A := by
  simp only [mu_def]
  have h1 : (A ∩ B) \ S₀ = (A \ S₀) ∩ (B \ S₀) := by
    ext s; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [h1, ← sdiff_sdiff_eq_sdiff A B S₀, invWeightSum_inter_add_sdiff]

/-- Repaired `(SPEC-LU)` conditions on `b : SpecLUBounds S` relative to `F*`. -/
def IsSpecLU [DecidableEq S] (b : SpecLUBounds S) (FStar : Finset S) : Prop :=
  botLeTop b.lin b.uin ∧
    botLeTop b.lout b.uout ∧
    ((b.S₀ ∩ FStar).Nonempty → ((0 : ℝ) : WithBot ℝ) ≤ b.lin) ∧
    ((b.S₀ \ FStar).Nonempty → b.uout ≤ ((0 : ℝ) : WithTop ℝ)) ∧
    b.lout ≤ b.lin ∧
    b.uout ≤ b.uin

lemma isSpecLU_def [DecidableEq S] (b : SpecLUBounds S) (FStar : Finset S) :
    IsSpecLU b FStar =
      (botLeTop b.lin b.uin ∧
        botLeTop b.lout b.uout ∧
        ((b.S₀ ∩ FStar).Nonempty → ((0 : ℝ) : WithBot ℝ) ≤ b.lin) ∧
        ((b.S₀ \ FStar).Nonempty → b.uout ≤ ((0 : ℝ) : WithTop ℝ)) ∧
        b.lout ≤ b.lin ∧
        b.uout ≤ b.uin) := rfl

@[simp, grind =] lemma isSpecLU_iff [DecidableEq S] {b : SpecLUBounds S} {FStar : Finset S} :
    IsSpecLU b FStar ↔
      botLeTop b.lin b.uin ∧
        botLeTop b.lout b.uout ∧
        ((b.S₀ ∩ FStar).Nonempty → ((0 : ℝ) : WithBot ℝ) ≤ b.lin) ∧
        ((b.S₀ \ FStar).Nonempty → b.uout ≤ ((0 : ℝ) : WithTop ℝ)) ∧
        b.lout ≤ b.lin ∧
        b.uout ≤ b.uin := Iff.rfl

/-- Weight-scaled `(SPEC-LU)` predicate multiplying `lout`, `lin`, `uout`, `uin` by the extremal
weights `max_{S \ F*} w` and `min_{F*} w`. -/
def IsPaperSpecLU [Fintype S] [DecidableEq S] (b : SpecLUBounds S) (FStar : Finset S)
    (w : S → ℝ) : Prop :=
  botLeTop b.lin b.uin ∧
    botLeTop b.lout b.uout ∧
    ((b.S₀ ∩ FStar).Nonempty → ((0 : ℝ) : WithBot ℝ) ≤ b.lin) ∧
    ((b.S₀ \ FStar).Nonempty → b.uout ≤ ((0 : ℝ) : WithTop ℝ)) ∧
    (∀ (hF : FStar.Nonempty) (hc : (Finset.univ \ FStar).Nonempty),
      scaleBot ((Finset.univ \ FStar).sup' hc w) b.lout ≤
          scaleBot (FStar.inf' hF w) b.lin ∧
        scaleTop ((Finset.univ \ FStar).sup' hc w) b.uout ≤
          scaleTop (FStar.inf' hF w) b.uin)

lemma isPaperSpecLU_def [Fintype S] [DecidableEq S] (b : SpecLUBounds S) (FStar : Finset S)
    (w : S → ℝ) :
    IsPaperSpecLU b FStar w =
      (botLeTop b.lin b.uin ∧
        botLeTop b.lout b.uout ∧
        ((b.S₀ ∩ FStar).Nonempty → ((0 : ℝ) : WithBot ℝ) ≤ b.lin) ∧
        ((b.S₀ \ FStar).Nonempty → b.uout ≤ ((0 : ℝ) : WithTop ℝ)) ∧
        (∀ (hF : FStar.Nonempty) (hc : (Finset.univ \ FStar).Nonempty),
          scaleBot ((Finset.univ \ FStar).sup' hc w) b.lout ≤
              scaleBot (FStar.inf' hF w) b.lin ∧
            scaleTop ((Finset.univ \ FStar).sup' hc w) b.uout ≤
              scaleTop (FStar.inf' hF w) b.uin)) := rfl

@[simp, grind =] lemma isPaperSpecLU_iff [Fintype S] [DecidableEq S] {b : SpecLUBounds S}
    {FStar : Finset S} {w : S → ℝ} :
    IsPaperSpecLU b FStar w ↔
      botLeTop b.lin b.uin ∧
        botLeTop b.lout b.uout ∧
        ((b.S₀ ∩ FStar).Nonempty → ((0 : ℝ) : WithBot ℝ) ≤ b.lin) ∧
        ((b.S₀ \ FStar).Nonempty → b.uout ≤ ((0 : ℝ) : WithTop ℝ)) ∧
        (∀ (hF : FStar.Nonempty) (hc : (Finset.univ \ FStar).Nonempty),
          scaleBot ((Finset.univ \ FStar).sup' hc w) b.lout ≤
              scaleBot (FStar.inf' hF w) b.lin ∧
            scaleTop ((Finset.univ \ FStar).sup' hc w) b.uout ≤
              scaleTop (FStar.inf' hF w) b.uin) := Iff.rfl

private lemma botLeTop_scale {r : ℝ} (hr : 0 < r) {l : WithBot ℝ} {u : WithTop ℝ}
    (hlu : botLeTop l u) : botLeTop (scaleBot r l) (scaleTop r u) := by
  cases l <;> cases u
  · simp
  · simp
  · simp
  · simp only [scaleBot_coe, scaleTop_coe, botLeTop_coe_coe] at hlu ⊢
    exact mul_le_mul_of_nonneg_left hlu hr.le

/-- Every `(SPEC-LU)` instance satisfies coordinatewise bound consistency `ℓ(s) ≤ u(s)`. -/
theorem botLeTop_specLU [DecidableEq S] {b : SpecLUBounds S} {FStar : Finset S}
    (hb : IsSpecLU b FStar) {w : S → ℝ} (hw : ∀ s, 0 < w s) (s : S) :
    botLeTop (b.lower FStar w s) (b.upper FStar w s) := by
  by_cases hs₀ : s ∈ b.S₀
  · rw [SpecLUBounds.lower_of_mem_S₀ _ _ _ hs₀, SpecLUBounds.upper_of_mem_S₀ _ _ _ hs₀,
      botLeTop_coe_coe]
  · by_cases hsF : s ∈ FStar
    · simp only [SpecLUBounds.lower_of_mem_FStar _ _ _ hs₀ hsF,
        SpecLUBounds.upper_of_mem_FStar _ _ _ hs₀ hsF]
      exact botLeTop_scale (inv_pos.mpr (hw s)) hb.1
    · simp only [SpecLUBounds.lower_of_notMem _ _ _ hs₀ hsF,
        SpecLUBounds.upper_of_notMem _ _ _ hs₀ hsF]
      exact botLeTop_scale (inv_pos.mpr (hw s)) hb.2.1

end SpecLU

/-! ### Canonical deviation evaluation and span under `(SPEC-LU)` -/

section CanonSpecLU

variable {S : Type*}

/-- On `s ∈ b.S₀`, `canonDev` with `(SPEC-LU)` bounds vanishes. -/
theorem canonDev_specLU_of_mem_S₀ [DecidableEq S] (b : SpecLUBounds S) (FStar : Finset S)
    (w : S → ℝ) (δ Δ : ℝ) {s : S} (hs : s ∈ b.S₀) :
    canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ s = 0 := by
  rw [canonDev_def, SpecLUBounds.lower_of_mem_S₀ _ _ _ hs,
    SpecLUBounds.upper_of_mem_S₀ _ _ _ hs]
  exact clampBound_zero_zero _

/-- On `s ∈ F* \ b.S₀`, `canonDev` evaluates to `(δ + Δ) / w s` when `δ + Δ ∈ [lin, uin]`. -/
theorem canonDev_specLU_of_mem_FStar [DecidableEq S] {b : SpecLUBounds S} {FStar : Finset S}
    {w : S → ℝ} (hw : ∀ s, 0 < w s) {δ Δ : ℝ} (hin : inBound b.lin b.uin (δ + Δ))
    {s : S} (hs : s ∈ FStar \ b.S₀) :
    canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ s = (δ + Δ) / w s := by
  obtain ⟨hsF, hs₀⟩ := Finset.mem_sdiff.mp hs
  rw [canonDev_of_mem w (b.lower FStar w) (b.upper FStar w) δ Δ hsF,
    SpecLUBounds.lower_of_mem_FStar _ _ _ hs₀ hsF,
    SpecLUBounds.upper_of_mem_FStar _ _ _ hs₀ hsF]
  refine clampBound_eq_self_of_inBound ⟨?_, ?_⟩
  · rw [botLe_scaleBot_iff (inv_pos.mpr (hw s)), div_inv_eq_mul, div_mul_cancel₀ _ (hw s).ne']
    exact hin.1
  · rw [leTop_scaleTop_iff (inv_pos.mpr (hw s)), div_inv_eq_mul, div_mul_cancel₀ _ (hw s).ne']
    exact hin.2

/-- On `s ∉ F* ∪ b.S₀`, `canonDev` evaluates to `Δ / w s` when `Δ ∈ [lout, uout]`. -/
theorem canonDev_specLU_of_notMem [DecidableEq S] {b : SpecLUBounds S} {FStar : Finset S}
    {w : S → ℝ} (hw : ∀ s, 0 < w s) {δ Δ : ℝ} (hout : inBound b.lout b.uout Δ)
    {s : S} (hs : s ∉ FStar ∪ b.S₀) :
    canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ s = Δ / w s := by
  have hsF : s ∉ FStar := fun h ↦ hs (Finset.mem_union_left _ h)
  have hs₀ : s ∉ b.S₀ := fun h ↦ hs (Finset.mem_union_right _ h)
  rw [canonDev_of_notMem w (b.lower FStar w) (b.upper FStar w) δ Δ hsF,
    SpecLUBounds.lower_of_notMem _ _ _ hs₀ hsF,
    SpecLUBounds.upper_of_notMem _ _ _ hs₀ hsF]
  refine clampBound_eq_self_of_inBound ⟨?_, ?_⟩
  · rw [botLe_scaleBot_iff (inv_pos.mpr (hw s)), div_inv_eq_mul, div_mul_cancel₀ _ (hw s).ne']
    exact hout.1
  · rw [leTop_scaleTop_iff (inv_pos.mpr (hw s)), div_inv_eq_mul, div_mul_cancel₀ _ (hw s).ne']
    exact hout.2

/-- Cost-difference identity for `canonDev` under `(SPEC-LU)` bounds when `δ + Δ ∈ [lin, uin]`
and `Δ ∈ [lout, uout]`. -/
theorem setCost_sub_canonDev_specLU [DecidableEq S] {b : SpecLUBounds S}
    (FStar F : Finset S) (c : S → ℝ) {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {δ Δ : ℝ} (hin : inBound b.lin b.uin (δ + Δ)) (hout : inBound b.lout b.uout Δ) :
    setCost (fun s ↦ c s - canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ s) FStar -
        setCost (fun s ↦ c s - canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ s) F =
      setCost c FStar - setCost c F - δ * mu w b.S₀ (FStar \ F) -
        Δ * (mu w b.S₀ FStar - mu w b.S₀ F) := by
  let p := canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ
  have hdisj : ∀ A : Finset S, Disjoint (A ∩ b.S₀) (A \ b.S₀) := fun A ↦
    Finset.disjoint_left.mpr fun s hs1 hs2 ↦
      (Finset.mem_sdiff.mp hs2).2 (Finset.mem_inter.mp hs1).2
  have hsplit : ∀ A : Finset S, (A ∩ b.S₀) ∪ (A \ b.S₀) = A := fun A ↦ by
    ext s; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hp_in : setCost p (FStar \ F) = (δ + Δ) * mu w b.S₀ (FStar \ F) := by
    conv_lhs => rw [← hsplit (FStar \ F), setCost_def, Finset.sum_union (hdisj (FStar \ F))]
    have h0 : ∑ s ∈ (FStar \ F) ∩ b.S₀, p s = 0 :=
      Finset.sum_eq_zero fun s hs ↦
        canonDev_specLU_of_mem_S₀ b FStar w δ Δ (Finset.mem_inter.mp hs).2
    have h1 : ∑ s ∈ (FStar \ F) \ b.S₀, p s = (δ + Δ) * mu w b.S₀ (FStar \ F) := by
      simp only [mu_def, invWeightSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      obtain ⟨hs1, hs₀⟩ := Finset.mem_sdiff.mp hs
      have hsF : s ∈ FStar \ b.S₀ := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs1).1, hs₀⟩
      dsimp only [p]
      rw [canonDev_specLU_of_mem_FStar hw hin hsF, div_eq_mul_inv]
    rw [h0, h1, zero_add]
  have hp_out : setCost p (F \ FStar) = Δ * mu w b.S₀ (F \ FStar) := by
    conv_lhs => rw [← hsplit (F \ FStar), setCost_def, Finset.sum_union (hdisj (F \ FStar))]
    have h0 : ∑ s ∈ (F \ FStar) ∩ b.S₀, p s = 0 :=
      Finset.sum_eq_zero fun s hs ↦
        canonDev_specLU_of_mem_S₀ b FStar w δ Δ (Finset.mem_inter.mp hs).2
    have h1 : ∑ s ∈ (F \ FStar) \ b.S₀, p s = Δ * mu w b.S₀ (F \ FStar) := by
      simp only [mu_def, invWeightSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      obtain ⟨hs1, hs₀⟩ := Finset.mem_sdiff.mp hs
      have hsU : s ∉ FStar ∪ b.S₀ := by
        rw [Finset.mem_union]
        rintro (hF | hS)
        · exact (Finset.mem_sdiff.mp hs1).2 hF
        · exact hs₀ hS
      dsimp only [p]
      rw [canonDev_specLU_of_notMem hw hout hsU, div_eq_mul_inv]
    rw [h0, h1, zero_add]
  simp only [setCost_sub]
  have hp_sub : setCost p FStar - setCost p F = setCost p (FStar \ F) - setCost p (F \ FStar) :=
    setCost_sub_setCost p FStar F
  rw [hp_in, hp_out] at hp_sub
  have hmu_sub : mu w b.S₀ FStar - mu w b.S₀ F =
      mu w b.S₀ (FStar \ F) - mu w b.S₀ (F \ FStar) := mu_sub_mu w b.S₀ FStar F
  have hdiff : setCost c FStar - setCost p FStar - (setCost c F - setCost p F) =
      setCost c FStar - setCost c F - (setCost p FStar - setCost p F) := by ring
  dsimp only [p] at hdiff hp_sub
  rw [hdiff, hp_sub, hmu_sub]
  ring

/-- Upper bound `weightedSpan w p ≤ δ` for `canonDev` under `(SPEC-LU)` bounds. -/
theorem weightedSpan_canonDev_specLU_le [Fintype S] [Nonempty S] [DecidableEq S]
    {b : SpecLUBounds S} {FStar : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {δ Δ : ℝ} (hδ : 0 ≤ δ) (hin : inBound b.lin b.uin (δ + Δ))
    (hout : inBound b.lout b.uout Δ) (hS₀ : b.S₀.Nonempty → Δ ≤ 0 ∧ 0 ≤ δ + Δ) :
    weightedSpan w (canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ) ≤ δ := by
  let p := canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ
  have hbounds : ∀ s, Δ ≤ w s * p s ∧ w s * p s ≤ δ + Δ := fun s ↦ by
    by_cases hs₀ : s ∈ b.S₀
    · have hp0 : p s = 0 := canonDev_specLU_of_mem_S₀ b FStar w δ Δ hs₀
      have h0 := hS₀ ⟨s, hs₀⟩
      simp [hp0, h0.1, h0.2]
    · by_cases hsF : s ∈ FStar
      · have hp1 : p s = (δ + Δ) / w s :=
          canonDev_specLU_of_mem_FStar hw hin (Finset.mem_sdiff.mpr ⟨hsF, hs₀⟩)
        rw [hp1, mul_div_cancel₀ _ (hw s).ne']
        exact ⟨by linarith, le_rfl⟩
      · have hsU : s ∉ FStar ∪ b.S₀ := by
          rw [Finset.mem_union]; tauto
        have hp2 : p s = Δ / w s := canonDev_specLU_of_notMem hw hout hsU
        rw [hp2, mul_div_cancel₀ _ (hw s).ne']
        exact ⟨le_rfl, by linarith⟩
  have hspan := weightedSpan_le_of_bounds (fun s ↦ (hbounds s).1) (fun s ↦ (hbounds s).2)
  linarith

/-- Exact formula `weightedSpan w p = δ` when both `F* \ S₀` and `(S \ F*) \ S₀` are nonempty. -/
theorem weightedSpan_canonDev_specLU_eq [Fintype S] [Nonempty S] [DecidableEq S]
    {b : SpecLUBounds S} {FStar : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    (h1 : (FStar \ b.S₀).Nonempty) (h2 : ((Finset.univ \ FStar) \ b.S₀).Nonempty)
    {δ Δ : ℝ} (hδ : 0 ≤ δ) (hin : inBound b.lin b.uin (δ + Δ))
    (hout : inBound b.lout b.uout Δ) (hS₀ : b.S₀.Nonempty → Δ ≤ 0 ∧ 0 ≤ δ + Δ) :
    weightedSpan w (canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ) = δ := by
  apply le_antisymm (weightedSpan_canonDev_specLU_le hw hδ hin hout hS₀)
  obtain ⟨s₁, hs₁⟩ := h1
  obtain ⟨s₂, hs₂⟩ := h2
  have hs₂U : s₂ ∉ FStar ∪ b.S₀ := by
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hs₂
    rw [Finset.mem_union]
    tauto
  have hlb := sub_le_weightedSpan w
    (canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ) s₁ s₂
  rw [canonDev_specLU_of_mem_FStar hw hin hs₁, canonDev_specLU_of_notMem hw hout hs₂U,
    mul_div_cancel₀ _ (hw s₁).ne', mul_div_cancel₀ _ (hw s₂).ne'] at hlb
  linarith

end CanonSpecLU

/-! ### Section 3.3: Feasibility characterization for `(SPEC-LU)` subproblems -/

section Feasibility

variable {S : Type*}

/-- Candidate upper bounds on `Δ` when `uin` is finite and `lout = ⊥`. -/
noncomputable def m1Set [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c w : S → ℝ) (S₀ : Finset S) (uin : ℝ) : Set ℝ :=
  { r : ℝ | ∃ F ∈ ℱ, ¬ (F \ S₀ ⊆ FStar \ S₀) ∧
    r = (setCost c F - setCost c FStar + uin * mu w S₀ (FStar \ F)) / mu w S₀ (F \ FStar) }

/-- Candidate lower bounds on `δ + Δ` when `uin = ⊤` and `lout` is finite. -/
noncomputable def m2Set [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c w : S → ℝ) (S₀ : Finset S) (lout : ℝ) : Set ℝ :=
  { r : ℝ | ∃ F ∈ ℱ, ¬ (FStar \ S₀ ⊆ F \ S₀) ∧
    r = (setCost c FStar - setCost c F + lout * mu w S₀ (F \ FStar)) / mu w S₀ (FStar \ F) }

/-- Candidate upper bounds on `Δ` when `uin = ⊤` and `lout = ⊥`. -/
noncomputable def m3Set [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c w : S → ℝ) (S₀ : Finset S) : Set ℝ :=
  { r : ℝ | ∃ F ∈ ℱ, ¬ (F \ S₀ ⊆ FStar \ S₀) ∧
    r = (setCost c F - setCost c FStar) / mu w S₀ (F \ FStar) }

/-- Candidate lower bounds on `δ + Δ` when `uin = ⊤` and `lout = ⊥`. -/
noncomputable def m4Set [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c w : S → ℝ) (S₀ : Finset S) : Set ℝ :=
  { r : ℝ | ∃ F ∈ ℱ, ¬ (FStar \ S₀ ⊆ F \ S₀) ∧
    r = (setCost c FStar - setCost c F) / mu w S₀ (FStar \ F) }

/-- Minimum of `m1Set`, defaulting to `0` when `m1Set` is empty. -/
noncomputable def m1Prime [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c w : S → ℝ) (S₀ : Finset S) (uin : ℝ) : ℝ := by
  classical
  exact if (m1Set ℱ FStar c w S₀ uin).Nonempty then sInf (m1Set ℱ FStar c w S₀ uin) else 0

/-- Maximum of `m2Set`, defaulting to `0` when `m2Set` is empty. -/
noncomputable def m2Prime [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c w : S → ℝ) (S₀ : Finset S) (lout : ℝ) : ℝ := by
  classical
  exact if (m2Set ℱ FStar c w S₀ lout).Nonempty then sSup (m2Set ℱ FStar c w S₀ lout) else 0

/-- Minimum of `m3Set`, defaulting to `0` when `m3Set` is empty. -/
noncomputable def m3Prime [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c w : S → ℝ) (S₀ : Finset S) : ℝ := by
  classical
  exact if (m3Set ℱ FStar c w S₀).Nonempty then sInf (m3Set ℱ FStar c w S₀) else 0

/-- Maximum of `m4Set`, defaulting to `0` when `m4Set` is empty. -/
noncomputable def m4Prime [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c w : S → ℝ) (S₀ : Finset S) : ℝ := by
  classical
  exact if (m4Set ℱ FStar c w S₀).Nonempty then sSup (m4Set ℱ FStar c w S₀) else 0

lemma m1Set_def [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S) (c w : S → ℝ)
    (S₀ : Finset S) (uin : ℝ) :
    m1Set ℱ FStar c w S₀ uin =
      { r : ℝ | ∃ F ∈ ℱ, ¬ (F \ S₀ ⊆ FStar \ S₀) ∧
        r = (setCost c F - setCost c FStar + uin * mu w S₀ (FStar \ F)) /
          mu w S₀ (F \ FStar) } := rfl

lemma m2Set_def [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S) (c w : S → ℝ)
    (S₀ : Finset S) (lout : ℝ) :
    m2Set ℱ FStar c w S₀ lout =
      { r : ℝ | ∃ F ∈ ℱ, ¬ (FStar \ S₀ ⊆ F \ S₀) ∧
        r = (setCost c FStar - setCost c F + lout * mu w S₀ (F \ FStar)) /
          mu w S₀ (FStar \ F) } := rfl

lemma m3Set_def [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S) (c w : S → ℝ)
    (S₀ : Finset S) :
    m3Set ℱ FStar c w S₀ =
      { r : ℝ | ∃ F ∈ ℱ, ¬ (F \ S₀ ⊆ FStar \ S₀) ∧
        r = (setCost c F - setCost c FStar) / mu w S₀ (F \ FStar) } := rfl

lemma m4Set_def [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S) (c w : S → ℝ)
    (S₀ : Finset S) :
    m4Set ℱ FStar c w S₀ =
      { r : ℝ | ∃ F ∈ ℱ, ¬ (FStar \ S₀ ⊆ F \ S₀) ∧
        r = (setCost c FStar - setCost c F) / mu w S₀ (FStar \ F) } := rfl

lemma m1Prime_eq_sInf [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S) (c w : S → ℝ)
    (S₀ : Finset S) (uin : ℝ) (h : (m1Set ℱ FStar c w S₀ uin).Nonempty) :
    m1Prime ℱ FStar c w S₀ uin = sInf (m1Set ℱ FStar c w S₀ uin) := by
  classical
  simp [m1Prime, h]

lemma m1Prime_eq_zero [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S) (c w : S → ℝ)
    (S₀ : Finset S) (uin : ℝ) (h : ¬ (m1Set ℱ FStar c w S₀ uin).Nonempty) :
    m1Prime ℱ FStar c w S₀ uin = 0 := by
  classical
  simp [m1Prime, h]

lemma m2Prime_eq_sSup [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S) (c w : S → ℝ)
    (S₀ : Finset S) (lout : ℝ) (h : (m2Set ℱ FStar c w S₀ lout).Nonempty) :
    m2Prime ℱ FStar c w S₀ lout = sSup (m2Set ℱ FStar c w S₀ lout) := by
  classical
  simp [m2Prime, h]

lemma m2Prime_eq_zero [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S) (c w : S → ℝ)
    (S₀ : Finset S) (lout : ℝ) (h : ¬ (m2Set ℱ FStar c w S₀ lout).Nonempty) :
    m2Prime ℱ FStar c w S₀ lout = 0 := by
  classical
  simp [m2Prime, h]

lemma m3Prime_eq_sInf [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S) (c w : S → ℝ)
    (S₀ : Finset S) (h : (m3Set ℱ FStar c w S₀).Nonempty) :
    m3Prime ℱ FStar c w S₀ = sInf (m3Set ℱ FStar c w S₀) := by
  classical
  simp [m3Prime, h]

lemma m3Prime_eq_zero [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S) (c w : S → ℝ)
    (S₀ : Finset S) (h : ¬ (m3Set ℱ FStar c w S₀).Nonempty) :
    m3Prime ℱ FStar c w S₀ = 0 := by
  classical
  simp [m3Prime, h]

lemma m4Prime_eq_sSup [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S) (c w : S → ℝ)
    (S₀ : Finset S) (h : (m4Set ℱ FStar c w S₀).Nonempty) :
    m4Prime ℱ FStar c w S₀ = sSup (m4Set ℱ FStar c w S₀) := by
  classical
  simp [m4Prime, h]

lemma m4Prime_eq_zero [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S) (c w : S → ℝ)
    (S₀ : Finset S) (h : ¬ (m4Set ℱ FStar c w S₀).Nonempty) :
    m4Prime ℱ FStar c w S₀ = 0 := by
  classical
  simp [m4Prime, h]

private lemma set_image_bddBelow [Finite S] (ℱ : Set (Finset S)) (P : Finset S → Prop)
    (f : Finset S → ℝ) : BddBelow { r : ℝ | ∃ F ∈ ℱ, P F ∧ r = f F } := by
  let _ : Fintype S := Fintype.ofFinite S
  refine ⟨Finset.univ.inf' ⟨∅, Finset.mem_univ ∅⟩ f, ?_⟩
  rintro r ⟨F, _, _, rfl⟩
  exact Finset.inf'_le f (Finset.mem_univ F)

private lemma set_image_bddAbove [Finite S] (ℱ : Set (Finset S)) (P : Finset S → Prop)
    (f : Finset S → ℝ) : BddAbove { r : ℝ | ∃ F ∈ ℱ, P F ∧ r = f F } := by
  let _ : Fintype S := Fintype.ofFinite S
  refine ⟨Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ f, ?_⟩
  rintro r ⟨F, _, _, rfl⟩
  exact Finset.le_sup' f (Finset.mem_univ F)

private lemma m1Prime_le [Finite S] [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c w : S → ℝ) (S₀ : Finset S) (uin : ℝ) {F : Finset S} (hF : F ∈ ℱ)
    (hsub : ¬ (F \ S₀ ⊆ FStar \ S₀)) :
    m1Prime ℱ FStar c w S₀ uin ≤
      (setCost c F - setCost c FStar + uin * mu w S₀ (FStar \ F)) / mu w S₀ (F \ FStar) := by
  have hmem : (setCost c F - setCost c FStar + uin * mu w S₀ (FStar \ F)) /
      mu w S₀ (F \ FStar) ∈ m1Set ℱ FStar c w S₀ uin := ⟨F, hF, hsub, rfl⟩
  rw [m1Prime_eq_sInf _ _ _ _ _ _ ⟨_, hmem⟩]
  exact csInf_le (set_image_bddBelow ℱ _ _) hmem

private lemma le_m2Prime [Finite S] [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c w : S → ℝ) (S₀ : Finset S) (lout : ℝ) {F : Finset S} (hF : F ∈ ℱ)
    (hsub : ¬ (FStar \ S₀ ⊆ F \ S₀)) :
    (setCost c FStar - setCost c F + lout * mu w S₀ (F \ FStar)) / mu w S₀ (FStar \ F) ≤
      m2Prime ℱ FStar c w S₀ lout := by
  have hmem : (setCost c FStar - setCost c F + lout * mu w S₀ (F \ FStar)) /
      mu w S₀ (FStar \ F) ∈ m2Set ℱ FStar c w S₀ lout := ⟨F, hF, hsub, rfl⟩
  rw [m2Prime_eq_sSup _ _ _ _ _ _ ⟨_, hmem⟩]
  exact le_csSup (set_image_bddAbove ℱ _ _) hmem

private lemma m3Prime_le [Finite S] [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c w : S → ℝ) (S₀ : Finset S) {F : Finset S} (hF : F ∈ ℱ)
    (hsub : ¬ (F \ S₀ ⊆ FStar \ S₀)) :
    m3Prime ℱ FStar c w S₀ ≤ (setCost c F - setCost c FStar) / mu w S₀ (F \ FStar) := by
  have hmem : (setCost c F - setCost c FStar) / mu w S₀ (F \ FStar) ∈
      m3Set ℱ FStar c w S₀ := ⟨F, hF, hsub, rfl⟩
  rw [m3Prime_eq_sInf _ _ _ _ _ ⟨_, hmem⟩]
  exact csInf_le (set_image_bddBelow ℱ _ _) hmem

private lemma le_m4Prime [Finite S] [DecidableEq S] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c w : S → ℝ) (S₀ : Finset S) {F : Finset S} (hF : F ∈ ℱ)
    (hsub : ¬ (FStar \ S₀ ⊆ F \ S₀)) :
    (setCost c FStar - setCost c F) / mu w S₀ (FStar \ F) ≤ m4Prime ℱ FStar c w S₀ := by
  have hmem : (setCost c FStar - setCost c F) / mu w S₀ (FStar \ F) ∈
      m4Set ℱ FStar c w S₀ := ⟨F, hF, hsub, rfl⟩
  rw [m4Prime_eq_sSup _ _ _ _ _ ⟨_, hmem⟩]
  exact le_csSup (set_image_bddAbove ℱ _ _) hmem

private lemma sum_eq_sum_sdiff_of_zero_on_S₀ [DecidableEq S] (S₀ A : Finset S)
    (q : S → ℝ) (hq₀ : ∀ s ∈ S₀, q s = 0) :
    setCost q A = ∑ s ∈ A \ S₀, q s := by
  have hdisj : Disjoint (A ∩ S₀) (A \ S₀) :=
    Finset.disjoint_left.mpr fun s hs1 hs2 ↦
      (Finset.mem_sdiff.mp hs2).2 (Finset.mem_inter.mp hs1).2
  have hunion : (A ∩ S₀) ∪ (A \ S₀) = A := by
    ext s; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  conv_lhs => rw [← hunion, setCost_def, Finset.sum_union hdisj]
  have hz : ∑ s ∈ A ∩ S₀, q s = 0 :=
    Finset.sum_eq_zero fun s hs ↦ hq₀ s (Finset.mem_inter.mp hs).2
  rw [hz, zero_add]

private lemma setCost_sub_eq_of_zero_on_S₀ [DecidableEq S] (S₀ FStar F : Finset S)
    (c q : S → ℝ) (hq₀ : ∀ s ∈ S₀, q s = 0) :
    setCost (fun s ↦ c s - q s) FStar - setCost (fun s ↦ c s - q s) F =
      setCost c FStar - setCost c F - ∑ s ∈ (FStar \ F) \ S₀, q s +
        ∑ s ∈ (F \ FStar) \ S₀, q s := by
  simp only [setCost_sub]
  have hq_sub := setCost_sub_setCost q FStar F
  rw [sum_eq_sum_sdiff_of_zero_on_S₀ S₀ (FStar \ F) q hq₀,
    sum_eq_sum_sdiff_of_zero_on_S₀ S₀ (F \ FStar) q hq₀] at hq_sub
  linarith

private lemma feasible_zero_on_S₀ [DecidableEq S] {b : SpecLUBounds S} {FStar : Finset S}
    {w p : S → ℝ} (hp : ∀ s, inBound (b.lower FStar w s) (b.upper FStar w s) (p s))
    {s : S} (hs : s ∈ b.S₀) : p s = 0 := by
  have hps := hp s
  simp only [SpecLUBounds.lower_of_mem_S₀ _ _ _ hs, SpecLUBounds.upper_of_mem_S₀ _ _ _ hs,
    inBound_iff, botLe_coe, leTop_coe] at hps
  exact le_antisymm hps.2 hps.1

private lemma mem_sdiff_sdiff_of_not_subset [DecidableEq S] {A B S₀ : Finset S}
    (h : ¬ (A \ S₀ ⊆ B \ S₀)) : ((A \ B) \ S₀).Nonempty := by
  rw [Finset.not_subset] at h
  obtain ⟨s, hsA, hsB⟩ := h
  refine ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · exact (Finset.mem_sdiff.mp hsA).1
  · intro hB
    exact hsB (Finset.mem_sdiff.mpr ⟨hB, (Finset.mem_sdiff.mp hsA).2⟩)
  · exact (Finset.mem_sdiff.mp hsA).2

private lemma sdiff_sdiff_eq_empty_of_subset [DecidableEq S] {A B S₀ : Finset S}
    (h : A \ S₀ ⊆ B \ S₀) : (A \ B) \ S₀ = ∅ := by
  ext s
  simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
  intro hsAB hs₀
  exact hsAB.2 (Finset.mem_sdiff.mp (h (Finset.mem_sdiff.mpr ⟨hsAB.1, hs₀⟩))).1

private lemma canonDev_specLU_eq_uin [DecidableEq S] {b : SpecLUBounds S} {FStar : Finset S}
    {w : S → ℝ} (hb : IsSpecLU b FStar) (hw : ∀ s, 0 < w s)
    {uin : ℝ} (huin : b.uin = (uin : WithTop ℝ)) (δ Δ : ℝ) (hsum : δ + Δ = uin)
    {s : S} (hs : s ∈ FStar \ b.S₀) :
    canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ s = uin / w s := by
  obtain ⟨hsF, hs₀⟩ := Finset.mem_sdiff.mp hs
  rw [canonDev_of_mem w (b.lower FStar w) (b.upper FStar w) δ Δ hsF,
    SpecLUBounds.lower_of_mem_FStar _ _ _ hs₀ hsF,
    SpecLUBounds.upper_of_mem_FStar _ _ _ hs₀ hsF, hsum, huin, scaleTop_coe]
  have hlu : botLeTop (scaleBot (w s)⁻¹ b.lin) (((w s)⁻¹ * uin : ℝ) : WithTop ℝ) := by
    have := botLeTop_scale (inv_pos.mpr (hw s)) hb.1
    rwa [huin, scaleTop_coe] at this
  rw [div_eq_mul_inv, mul_comm uin (w s)⁻¹]
  exact clampBound_eq_coe_of_top_le hlu le_rfl

private lemma canonDev_specLU_eq_lout [DecidableEq S] {b : SpecLUBounds S} {FStar : Finset S}
    {w : S → ℝ} (hb : IsSpecLU b FStar) (hw : ∀ s, 0 < w s)
    {lout : ℝ} (hlout : b.lout = (lout : WithBot ℝ)) (δ Δ : ℝ) (hΔ : Δ = lout)
    {s : S} (hsF : s ∉ FStar) (hs₀ : s ∉ b.S₀) :
    canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ s = lout / w s := by
  rw [canonDev_of_notMem w (b.lower FStar w) (b.upper FStar w) δ Δ hsF,
    SpecLUBounds.lower_of_notMem _ _ _ hs₀ hsF,
    SpecLUBounds.upper_of_notMem _ _ _ hs₀ hsF, hΔ, hlout, scaleBot_coe]
  have hlu : botLeTop (((w s)⁻¹ * lout : ℝ) : WithBot ℝ) (scaleTop (w s)⁻¹ b.uout) := by
    have := botLeTop_scale (inv_pos.mpr (hw s)) hb.2.1
    rwa [hlout, scaleBot_coe] at this
  rw [div_eq_mul_inv, mul_comm lout (w s)⁻¹]
  exact clampBound_eq_coe_of_le_bot hlu le_rfl

private lemma canonDev_specLU_le_of_lout_bot [DecidableEq S] {b : SpecLUBounds S}
    {FStar : Finset S} (w : S → ℝ) (hlout : b.lout = ⊥)
    (δ Δ : ℝ) {s : S} (hsF : s ∉ FStar) (hs₀ : s ∉ b.S₀) :
    canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ s ≤ Δ / w s := by
  rw [canonDev_of_notMem w (b.lower FStar w) (b.upper FStar w) δ Δ hsF,
    SpecLUBounds.lower_of_notMem _ _ _ hs₀ hsF, hlout, scaleBot_bot]
  exact clampBound_le_of_botLe (botLe_bot _)

private lemma le_canonDev_specLU_of_uin_top [DecidableEq S] {b : SpecLUBounds S}
    {FStar : Finset S} (w : S → ℝ) (huin : b.uin = ⊤)
    (δ Δ : ℝ) {s : S} (hsF : s ∈ FStar) (hs₀ : s ∉ b.S₀) :
    (δ + Δ) / w s ≤ canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ s := by
  rw [canonDev_of_mem w (b.lower FStar w) (b.upper FStar w) δ Δ hsF,
    SpecLUBounds.upper_of_mem_FStar _ _ _ hs₀ hsF, huin, scaleTop_top]
  exact le_clampBound_of_leTop (leTop_top _)

private lemma sum_canonDev_le_of_lout_bot [DecidableEq S] {b : SpecLUBounds S}
    (FStar F : Finset S) (w : S → ℝ) (hlout : b.lout = ⊥) (δ Δ : ℝ) :
    ∑ s ∈ (F \ FStar) \ b.S₀,
        canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ s ≤
      Δ * mu w b.S₀ (F \ FStar) := by
  simp only [mu_def, invWeightSum_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  obtain ⟨hsFF, hs₀⟩ := Finset.mem_sdiff.mp hs
  have hle := canonDev_specLU_le_of_lout_bot w hlout δ Δ (Finset.mem_sdiff.mp hsFF).2 hs₀
  rwa [div_eq_mul_inv] at hle

private lemma le_sum_canonDev_of_uin_top [DecidableEq S] {b : SpecLUBounds S}
    (FStar F : Finset S) (w : S → ℝ) (huin : b.uin = ⊤) (δ Δ : ℝ) :
    (δ + Δ) * mu w b.S₀ (FStar \ F) ≤
      ∑ s ∈ (FStar \ F) \ b.S₀,
        canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ s := by
  simp only [mu_def, invWeightSum_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  obtain ⟨hsFF, hs₀⟩ := Finset.mem_sdiff.mp hs
  have hge := le_canonDev_specLU_of_uin_top w huin δ Δ (Finset.mem_sdiff.mp hsFF).1 hs₀
  rwa [div_eq_mul_inv] at hge

private lemma sum_le_sum_canonDev_of_uin [DecidableEq S] {b : SpecLUBounds S}
    {FStar : Finset S} {w p : S → ℝ} (hb : IsSpecLU b FStar) (hw : ∀ s, 0 < w s)
    {uin : ℝ} (huin : b.uin = (uin : WithTop ℝ))
    (hp : ∀ s, inBound (b.lower FStar w s) (b.upper FStar w s) (p s))
    (F : Finset S) (δ Δ : ℝ) (hsum : δ + Δ = uin) :
    ∑ s ∈ (FStar \ F) \ b.S₀, p s ≤
      ∑ s ∈ (FStar \ F) \ b.S₀,
        canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ s := by
  refine Finset.sum_le_sum fun s hs ↦ ?_
  obtain ⟨hsFF, hs₀⟩ := Finset.mem_sdiff.mp hs
  have hsF := (Finset.mem_sdiff.mp hsFF).1
  rw [canonDev_specLU_eq_uin hb hw huin δ Δ hsum (Finset.mem_sdiff.mpr ⟨hsF, hs₀⟩)]
  have hps := (hp s).2
  rwa [SpecLUBounds.upper_of_mem_FStar _ _ _ hs₀ hsF, huin, scaleTop_coe, leTop_coe,
    inv_mul_eq_div] at hps

private lemma sum_canonDev_le_sum_of_lout [DecidableEq S] {b : SpecLUBounds S}
    {FStar : Finset S} {w p : S → ℝ} (hb : IsSpecLU b FStar) (hw : ∀ s, 0 < w s)
    {lout : ℝ} (hlout : b.lout = (lout : WithBot ℝ))
    (hp : ∀ s, inBound (b.lower FStar w s) (b.upper FStar w s) (p s))
    (F : Finset S) (δ Δ : ℝ) (hΔ : Δ = lout) :
    ∑ s ∈ (F \ FStar) \ b.S₀,
        canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ s ≤
      ∑ s ∈ (F \ FStar) \ b.S₀, p s := by
  refine Finset.sum_le_sum fun s hs ↦ ?_
  obtain ⟨hsFF, hs₀⟩ := Finset.mem_sdiff.mp hs
  have hsF := (Finset.mem_sdiff.mp hsFF).2
  rw [canonDev_specLU_eq_lout hb hw hlout δ Δ hΔ hsF hs₀]
  have hps := (hp s).1
  rwa [SpecLUBounds.lower_of_notMem _ _ _ hs₀ hsF, hlout, scaleBot_coe, botLe_coe,
    inv_mul_eq_div] at hps

private lemma specLU_feasible_iff_of_le [DecidableEq S] {ℱ : Set (Finset S)}
    {FStar : Finset S} {c w : S → ℝ} {b : SpecLUBounds S} (hb : IsSpecLU b FStar)
    (hw : ∀ s, 0 < w s) (δ Δ : ℝ)
    (hstep : ∀ p : S → ℝ, IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w) p →
      ∀ F ∈ ℱ,
        setCost c FStar - setCost c F - ∑ s ∈ (FStar \ F) \ b.S₀, p s +
          ∑ s ∈ (F \ FStar) \ b.S₀, p s ≤ 0 →
        setCost c FStar - setCost c F -
          ∑ s ∈ (FStar \ F) \ b.S₀,
            canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ s +
          ∑ s ∈ (F \ FStar) \ b.S₀,
            canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ s ≤ 0) :
    IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) ↔
      IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w)
        (canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ) := by
  let q := canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨⟨hp.1.1, fun F hF ↦ ?_⟩,
      inBound_canonDev FStar w (botLeTop_specLU hb hw) _ _⟩,
    fun hq ↦ ⟨q, hq⟩⟩
  have hq₀ : ∀ s ∈ b.S₀, q s = 0 := fun s hs ↦ canonDev_specLU_of_mem_S₀ _ _ _ _ _ hs
  have hp₀ : ∀ s ∈ b.S₀, p s = 0 := fun s hs ↦ feasible_zero_on_S₀ hp.2 hs
  have hpF : setCost (fun s ↦ c s - p s) FStar - setCost (fun s ↦ c s - p s) F ≤ 0 :=
    sub_nonpos.mpr (hp.1.2 F hF)
  rw [setCost_sub_eq_of_zero_on_S₀ b.S₀ FStar F c p hp₀] at hpF
  rw [← sub_nonpos, setCost_sub_eq_of_zero_on_S₀ b.S₀ FStar F c q hq₀]
  exact hstep p hp F hF hpF

/-- When `b.uin` and `b.lout` are finite reals `uin` and `lout`, feasibility of the `(SPEC-LU)`
problem is equivalent to feasibility of `canonDev FStar w (b.lower FStar w) (b.upper FStar w)` at
`(uin - lout, lout)`. -/
theorem lem_inv_min_cost_span_ns_cond_a [DecidableEq S]
    {ℱ : Set (Finset S)} {FStar : Finset S} {c w : S → ℝ}
    {b : SpecLUBounds S} (hb : IsSpecLU b FStar) (hw : ∀ s, 0 < w s)
    {uin lout : ℝ} (huin : b.uin = (uin : WithTop ℝ))
    (hlout : b.lout = (lout : WithBot ℝ)) :
    IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) ↔
      IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w)
        (canonDev FStar w (b.lower FStar w) (b.upper FStar w) (uin - lout) lout) := by
  refine specLU_feasible_iff_of_le hb hw (uin - lout) lout fun p hp F _ hpF ↦ ?_
  have h1 := sum_le_sum_canonDev_of_uin hb hw huin hp.2 F (uin - lout) lout (by ring)
  have h2 := sum_canonDev_le_sum_of_lout hb hw hlout hp.2 F (uin - lout) lout rfl
  linarith

/-- When `b.uin` is a finite real `uin` and `b.lout = ⊥`, feasibility of the `(SPEC-LU)` problem
is equivalent to feasibility of `canonDev FStar w (b.lower FStar w) (b.upper FStar w)` at
`(uin - m1', m1')`. -/
theorem lem_inv_min_cost_span_ns_cond_b [Finite S] [DecidableEq S]
    {ℱ : Set (Finset S)} {FStar : Finset S} {c w : S → ℝ}
    {b : SpecLUBounds S} (hb : IsSpecLU b FStar) (hw : ∀ s, 0 < w s)
    {uin : ℝ} (huin : b.uin = (uin : WithTop ℝ)) (hlout : b.lout = ⊥) :
    let m1' := m1Prime ℱ FStar c w b.S₀ uin
    IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) ↔
      IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w)
        (canonDev FStar w (b.lower FStar w) (b.upper FStar w) (uin - m1') m1') := by
  intro m1'
  refine specLU_feasible_iff_of_le hb hw (uin - m1') m1' fun p hp F hF hpF ↦ ?_
  by_cases hsub : F \ b.S₀ ⊆ FStar \ b.S₀
  · have hempty : (F \ FStar) \ b.S₀ = ∅ := sdiff_sdiff_eq_empty_of_subset hsub
    rw [hempty, Finset.sum_empty] at hpF ⊢
    have h1 := sum_le_sum_canonDev_of_uin hb hw huin hp.2 F (uin - m1') m1' (by ring)
    linarith
  · have hmu : 0 < mu w b.S₀ (F \ FStar) := mu_pos hw (mem_sdiff_sdiff_of_not_subset hsub)
    have hm1 := (le_div_iff₀ hmu).mp (m1Prime_le ℱ FStar c w b.S₀ uin hF hsub)
    have hsum1 : ∑ s ∈ (FStar \ F) \ b.S₀,
          canonDev FStar w (b.lower FStar w) (b.upper FStar w) (uin - m1') m1' s =
        uin * mu w b.S₀ (FStar \ F) := by
      simp only [mu_def, invWeightSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      obtain ⟨hsFF, hs₀⟩ := Finset.mem_sdiff.mp hs
      rw [canonDev_specLU_eq_uin hb hw huin (uin - m1') m1' (by ring)
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hsFF).1, hs₀⟩), div_eq_mul_inv]
    have hsum2 := sum_canonDev_le_of_lout_bot FStar F w hlout (uin - m1') m1'
    linarith

/-- When `b.uin = ⊤` and `b.lout` is a finite real `lout`, feasibility of the `(SPEC-LU)` problem
is equivalent to feasibility of `canonDev FStar w (b.lower FStar w) (b.upper FStar w)` at
`(m2' - lout, lout)`. -/
theorem lem_inv_min_cost_span_ns_cond_c [Finite S] [DecidableEq S]
    {ℱ : Set (Finset S)} {FStar : Finset S} {c w : S → ℝ}
    {b : SpecLUBounds S} (hb : IsSpecLU b FStar) (hw : ∀ s, 0 < w s)
    (huin : b.uin = ⊤) {lout : ℝ} (hlout : b.lout = (lout : WithBot ℝ)) :
    let m2' := m2Prime ℱ FStar c w b.S₀ lout
    IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) ↔
      IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w)
        (canonDev FStar w (b.lower FStar w) (b.upper FStar w) (m2' - lout) lout) := by
  intro m2'
  refine specLU_feasible_iff_of_le hb hw (m2' - lout) lout fun p hp F hF hpF ↦ ?_
  by_cases hsub : FStar \ b.S₀ ⊆ F \ b.S₀
  · have hempty : (FStar \ F) \ b.S₀ = ∅ := sdiff_sdiff_eq_empty_of_subset hsub
    rw [hempty, Finset.sum_empty] at hpF ⊢
    have h2 := sum_canonDev_le_sum_of_lout hb hw hlout hp.2 F (m2' - lout) lout rfl
    linarith
  · have hmu : 0 < mu w b.S₀ (FStar \ F) := mu_pos hw (mem_sdiff_sdiff_of_not_subset hsub)
    have hm2 := (div_le_iff₀ hmu).mp (le_m2Prime ℱ FStar c w b.S₀ lout hF hsub)
    have hsum1 := le_sum_canonDev_of_uin_top FStar F w huin (m2' - lout) lout
    rw [sub_add_cancel] at hsum1
    have hsum2 : ∑ s ∈ (F \ FStar) \ b.S₀,
          canonDev FStar w (b.lower FStar w) (b.upper FStar w) (m2' - lout) lout s =
        lout * mu w b.S₀ (F \ FStar) := by
      simp only [mu_def, invWeightSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      obtain ⟨hsFF, hs₀⟩ := Finset.mem_sdiff.mp hs
      rw [canonDev_specLU_eq_lout hb hw hlout (m2' - lout) lout rfl
        (Finset.mem_sdiff.mp hsFF).2 hs₀, div_eq_mul_inv]
    linarith

/-- When `b.uin = ⊤` and `b.lout = ⊥`, feasibility of the `(SPEC-LU)` problem is equivalent to
feasibility of `canonDev FStar w (b.lower FStar w) (b.upper FStar w)` at
`(max 0 m4' - min 0 m3', min 0 m3')`. -/
theorem lem_inv_min_cost_span_ns_cond_d [Finite S] [DecidableEq S]
    {ℱ : Set (Finset S)} {FStar : Finset S} {c w : S → ℝ}
    {b : SpecLUBounds S} (hb : IsSpecLU b FStar) (hw : ∀ s, 0 < w s)
    (huin : b.uin = ⊤) (hlout : b.lout = ⊥) :
    let m3' := m3Prime ℱ FStar c w b.S₀
    let m4' := m4Prime ℱ FStar c w b.S₀
    IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) ↔
      IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w)
        (canonDev FStar w (b.lower FStar w) (b.upper FStar w)
          (max 0 m4' - min 0 m3') (min 0 m3')) := by
  intro m3' m4'
  let x := max 0 m4'
  let y := min 0 m3'
  refine specLU_feasible_iff_of_le hb hw (x - y) y fun _ _ F hF hpF ↦ ?_
  have hq_nonpos_out : ∑ s ∈ (F \ FStar) \ b.S₀,
      canonDev FStar w (b.lower FStar w) (b.upper FStar w) (x - y) y s ≤ 0 := by
    have h1 := sum_canonDev_le_of_lout_bot FStar F w hlout (x - y) y
    have h2 : y * mu w b.S₀ (F \ FStar) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (min_le_left 0 m3') (mu_nonneg hw _ _)
    exact h1.trans h2
  by_cases hsub1 : FStar \ b.S₀ ⊆ F \ b.S₀
  · have hempty1 : (FStar \ F) \ b.S₀ = ∅ := sdiff_sdiff_eq_empty_of_subset hsub1
    rw [hempty1, Finset.sum_empty] at hpF ⊢
    by_cases hsub2 : F \ b.S₀ ⊆ FStar \ b.S₀
    · have hempty2 : (F \ FStar) \ b.S₀ = ∅ := sdiff_sdiff_eq_empty_of_subset hsub2
      rw [hempty2, Finset.sum_empty] at hpF ⊢
      exact hpF
    · have hmu2 : 0 < mu w b.S₀ (F \ FStar) := mu_pos hw (mem_sdiff_sdiff_of_not_subset hsub2)
      have h1 := (le_div_iff₀ hmu2).mp (m3Prime_le ℱ FStar c w b.S₀ hF hsub2)
      have h2 := mul_le_mul_of_nonneg_right (min_le_right 0 m3') hmu2.le
      have hsum2 := sum_canonDev_le_of_lout_bot FStar F w hlout (x - y) y
      linarith
  · have hmu1 : 0 < mu w b.S₀ (FStar \ F) := mu_pos hw (mem_sdiff_sdiff_of_not_subset hsub1)
    have h1 := (div_le_iff₀ hmu1).mp (le_m4Prime ℱ FStar c w b.S₀ hF hsub1)
    have h2 := mul_le_mul_of_nonneg_right (le_max_right 0 m4') hmu1.le
    have hsum1 := le_sum_canonDev_of_uin_top FStar F w huin (x - y) y
    rw [sub_add_cancel] at hsum1
    linarith

/-- Unified feasibility characterization for `(SPEC-LU)` subproblems across all four finiteness
regimes of `(b.uin, b.lout)`, testing feasibility of a single canonical deviation vector in each
regime. -/
theorem lem_inv_min_cost_span_ns_cond_for_infeas [Finite S] [DecidableEq S]
    {ℱ : Set (Finset S)} {FStar : Finset S} {c w : S → ℝ}
    {b : SpecLUBounds S} (hb : IsSpecLU b FStar) (hw : ∀ s, 0 < w s) :
    (∀ uin lout : ℝ, b.uin = (uin : WithTop ℝ) → b.lout = (lout : WithBot ℝ) →
      (IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) ↔
        IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w)
          (canonDev FStar w (b.lower FStar w) (b.upper FStar w) (uin - lout) lout))) ∧
    (∀ uin : ℝ, b.uin = (uin : WithTop ℝ) → b.lout = ⊥ →
      let m1' := m1Prime ℱ FStar c w b.S₀ uin
      IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) ↔
        IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w)
          (canonDev FStar w (b.lower FStar w) (b.upper FStar w) (uin - m1') m1')) ∧
    (∀ lout : ℝ, b.uin = ⊤ → b.lout = (lout : WithBot ℝ) →
      let m2' := m2Prime ℱ FStar c w b.S₀ lout
      IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) ↔
        IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w)
          (canonDev FStar w (b.lower FStar w) (b.upper FStar w) (m2' - lout) lout)) ∧
    (b.uin = ⊤ → b.lout = ⊥ →
      let m3' := m3Prime ℱ FStar c w b.S₀
      let m4' := m4Prime ℱ FStar c w b.S₀
      IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) ↔
        IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w)
          (canonDev FStar w (b.lower FStar w) (b.upper FStar w)
            (max 0 m4' - min 0 m3') (min 0 m3'))) :=
  ⟨fun _ _ huin hlout ↦ lem_inv_min_cost_span_ns_cond_a hb hw huin hlout,
   fun _ huin hlout ↦ lem_inv_min_cost_span_ns_cond_b hb hw huin hlout,
   fun _ huin hlout ↦ lem_inv_min_cost_span_ns_cond_c hb hw huin hlout,
   fun huin hlout ↦ lem_inv_min_cost_span_ns_cond_d hb hw huin hlout⟩

end Feasibility

/-! ### Bounded canonical parameters for `(SPEC-LU)` optimal vectors -/

section BoundedOptimalVector

variable {S : Type*}

private lemma clampBound_scale {r : ℝ} (hr : 0 ≤ r) (l : WithBot ℝ) (u : WithTop ℝ)
    (z : ℝ) : clampBound (scaleBot r l) (scaleTop r u) (r * z) = r * clampBound l u z := by
  cases l with
  | bot =>
    cases u with
    | top => simp
    | coe b =>
      simp only [scaleBot_bot, scaleTop_coe, clampBound_bot_coe, mul_min_of_nonneg _ _ hr]
  | coe a =>
    cases u with
    | top =>
      simp only [scaleBot_coe, scaleTop_top, clampBound_coe_top, mul_max_of_nonneg _ _ hr]
    | coe b =>
      simp only [scaleBot_coe, scaleTop_coe, clampBound_coe_coe,
        mul_min_of_nonneg _ _ hr, mul_max_of_nonneg _ _ hr]

private lemma clampBound_le_clampBound_of_le {l₁ l₂ : WithBot ℝ} {u₁ u₂ : WithTop ℝ}
    (hl : l₁ ≤ l₂) (hu : u₁ ≤ u₂) (h1 : botLeTop l₁ u₁) (h2 : botLeTop l₂ u₂) (z : ℝ) :
    clampBound l₁ u₁ z ≤ clampBound l₂ u₂ z := by
  by_cases hlz : botLe l₁ z
  · have hx1_le_z : clampBound l₁ u₁ z ≤ z := clampBound_le_of_botLe hlz
    cases u₂ with
    | top => exact hx1_le_z.trans (le_clampBound_of_leTop (leTop_top z))
    | coe b₂ =>
      have hx1_le_b2 : clampBound l₁ u₁ z ≤ b₂ :=
        (leTop_coe _ _).mp (_root_.le_trans (inBound_clampBound h1 z).2 hu)
      have hmin : clampBound l₁ u₁ z ≤ min z b₂ := le_min hx1_le_z hx1_le_b2
      cases l₂ with
      | bot => exact hmin
      | coe a₂ => exact hmin.trans (le_max_right a₂ _)
  · cases l₁ with
    | bot => exact absurd (botLe_bot z) hlz
    | coe a₁ =>
      rw [botLe_coe, not_le] at hlz
      rw [clampBound_eq_coe_of_le_bot h1 hlz.le]
      exact WithBot.coe_le_coe.mp (hl.trans (inBound_clampBound h2 z).1)

/-- For any feasible `(SPEC-LU)` problem with positive weights, there exist `δ, Δ : ℝ` with
`0 ≤ δ`, `inBound b.lout b.uout Δ`, and `inBound b.lin b.uin (δ + Δ)` such that
`canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ` is an optimal deviation vector. -/
theorem lemma_inv_min_cost_span_opt_dev_vector_v2 [Fintype S] [Nonempty S] [DecidableEq S]
    {ℱ : Set (Finset S)} {FStar : Finset S} {c w : S → ℝ}
    {b : SpecLUBounds S} (hw : ∀ s, 0 < w s) (hb : IsSpecLU b FStar)
    (hfeas : IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w)) :
    ∃ δ Δ : ℝ, 0 ≤ δ ∧ inBound b.lout b.uout Δ ∧ inBound b.lin b.uin (δ + Δ) ∧
      IsOptimalDeviation ℱ FStar c w (b.lower FStar w) (b.upper FStar w)
        (canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ) := by
  obtain ⟨δ', Δ', hopt, hinf, hsup, _, _⟩ := cor_inv_min_cost_span_opt_dev_vector hw hfeas
  have hle' : Δ' ≤ δ' + Δ' := by
    obtain ⟨s₀, hs₀⟩ := Finset.univ_nonempty (α := S)
    have hinf_le := Finset.inf'_le
      (fun s ↦ w s * canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ' Δ' s) hs₀
    have hle_sup := Finset.le_sup'
      (fun s ↦ w s * canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ' Δ' s) hs₀
    linarith [hinf_le, hle_sup, hinf, hsup]
  let Δ := clampBound b.lout b.uout Δ'
  let x := clampBound b.lin b.uin (δ' + Δ')
  let δ := x - Δ
  have hΔx : Δ ≤ x :=
    (clampBound_mono b.lout b.uout hle').trans
      (clampBound_le_clampBound_of_le hb.2.2.2.2.1 hb.2.2.2.2.2 hb.2.1 hb.1 (δ' + Δ'))
  have hin : inBound b.lin b.uin (δ + Δ) := by
    simpa [δ] using inBound_clampBound hb.1 (δ' + Δ')
  have hout : inBound b.lout b.uout Δ := inBound_clampBound hb.2.1 Δ'
  have hcanon : canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ Δ =
      canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ' Δ' := by
    funext s
    by_cases hs₀ : s ∈ b.S₀
    · rw [canonDev_specLU_of_mem_S₀ _ _ _ _ _ hs₀, canonDev_specLU_of_mem_S₀ _ _ _ _ _ hs₀]
    · by_cases hsF : s ∈ FStar
      · rw [canonDev_specLU_of_mem_FStar hw hin (Finset.mem_sdiff.mpr ⟨hsF, hs₀⟩),
          canonDev_of_mem w (b.lower FStar w) (b.upper FStar w) δ' Δ' hsF,
          SpecLUBounds.lower_of_mem_FStar _ _ _ hs₀ hsF,
          SpecLUBounds.upper_of_mem_FStar _ _ _ hs₀ hsF]
        conv_rhs => rw [div_eq_mul_inv, mul_comm _ (w s)⁻¹]
        rw [clampBound_scale (inv_pos.mpr (hw s)).le b.lin b.uin (δ' + Δ')]
        change (δ + Δ) / w s = (w s)⁻¹ * x
        rw [div_eq_mul_inv, mul_comm _ (w s)⁻¹]
        congr 1
        ring
      · have hsU : s ∉ FStar ∪ b.S₀ := by rw [Finset.mem_union]; tauto
        rw [canonDev_specLU_of_notMem hw hout hsU,
          canonDev_of_notMem w (b.lower FStar w) (b.upper FStar w) δ' Δ' hsF,
          SpecLUBounds.lower_of_notMem _ _ _ hs₀ hsF,
          SpecLUBounds.upper_of_notMem _ _ _ hs₀ hsF]
        conv_rhs => rw [div_eq_mul_inv, mul_comm _ (w s)⁻¹]
        rw [clampBound_scale (inv_pos.mpr (hw s)).le b.lout b.uout Δ',
          div_eq_mul_inv, mul_comm _ (w s)⁻¹]
  refine ⟨δ, Δ, sub_nonneg.mpr hΔx, hout, hin, ?_⟩
  rwa [hcanon]

end BoundedOptimalVector

end Papers.arxiv_2302_13414
