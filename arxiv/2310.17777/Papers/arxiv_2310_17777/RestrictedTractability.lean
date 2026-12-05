module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onyekachi Emenike, Fred J. Hickernell,
   Peter Kritzer, "A unified treatment of tractability for approximation problems defined on
   Hilbert spaces", arXiv:2310.17777, https://arxiv.org/abs/2310.17777v1, DOI:
   https://doi.org/10.1016/j.jco.2024.101856. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17777.Defs

import Mathlib.Analysis.PSeries

/-!
# Restricted-Domain Tractability of Linear Approximation Problems

This module formalizes Section 5 of Emenike, Hickernell, and Kritzer
(*A Unified Treatment of Tractability for Approximation Problems Defined on Hilbert Spaces*),
characterizing strong `T`-tractability and `T`-tractability on a restricted error-dimension domain
`\Omega = \{(\varepsilon^{-1}, d) : \varepsilon \in (\mathscr{E}(d), \infty), \ d \in
\mathbb{N}\}`.

Given `E : ℕ+ → ℝ` with `0 ≤ E d`, we define the restricted domain
`Papers.arxiv_2310_17777.restDomain`, the dimensionwise cutoff
`Papers.arxiv_2310_17777.upperBoundU`, and the active index set
`Papers.arxiv_2310_17777.restIdxSet`, establish the complexity inclusion into `{0} ∪ (PNat.val
'' restIdxSet sol E d)`, and prove the summability characterizations of restricted strong
`T`-tractability and restricted `T`-tractability together with their parameter closures and
optimal parameter sets.

## Main declarations

* Restricted domain, cutoff, and index set: `Papers.arxiv_2310_17777.restDomain`,
  `Papers.arxiv_2310_17777.restDomain_def`, `Papers.arxiv_2310_17777.upperBoundU`,
  `Papers.arxiv_2310_17777.upperBoundU_def`, `Papers.arxiv_2310_17777.upperBoundU_of_pos`,
  `Papers.arxiv_2310_17777.upperBoundU_of_nonpos`, `Papers.arxiv_2310_17777.restIdxSet`,
  `Papers.arxiv_2310_17777.restIdxSet_def`, `Papers.arxiv_2310_17777.mem_restIdxSet_iff`,
  `Papers.arxiv_2310_17777.mem_restDomain_singVal_iff`,
  `Papers.arxiv_2310_17777.infoComplexity_le_upperBoundU`,
  `Papers.arxiv_2310_17777.infoComplexity_eq_zero_of_upperBoundU_zero`,
  `Papers.arxiv_2310_17777.infoComplexity_mem_insert_zero_restIdxSet`.
* Restricted tractability definitions, summability conditions, and closures:
  `Papers.arxiv_2310_17777.IsRestrictedStronglyTractable`,
  `Papers.arxiv_2310_17777.isRestrictedStronglyTractable_def`,
  `Papers.arxiv_2310_17777.IsRestrictedTractable`,
  `Papers.arxiv_2310_17777.isRestrictedTractable_def`,
  `Papers.arxiv_2310_17777.IsRestrictedStronglyTractable.mono`,
  `Papers.arxiv_2310_17777.IsRestrictedTractable.mono`,
  `Papers.arxiv_2310_17777.IsRestrictedStronglyTractable.isRestrictedTractable`,
  `Papers.arxiv_2310_17777.restStronglyTractableClosure`,
  `Papers.arxiv_2310_17777.restStronglyTractableClosure_def`,
  `Papers.arxiv_2310_17777.restTractableClosure`,
  `Papers.arxiv_2310_17777.restTractableClosure_def`,
  `Papers.arxiv_2310_17777.RestStrongTractSumCond`,
  `Papers.arxiv_2310_17777.restStrongTractSumCond_def`,
  `Papers.arxiv_2310_17777.RestTractSumCond`, `Papers.arxiv_2310_17777.restTractSumCond_def`,
  `Papers.arxiv_2310_17777.restStrongTractSumClosure`,
  `Papers.arxiv_2310_17777.restStrongTractSumClosure_def`,
  `Papers.arxiv_2310_17777.restTractSumClosure`,
  `Papers.arxiv_2310_17777.restTractSumClosure_def`.
* Restricted strong `T`-tractability characterization:
  `Papers.arxiv_2310_17777.isRestrictedStronglyTractable_of_sumCond`,
  `Papers.arxiv_2310_17777.restStrongTractSumCond_smul_of_isRestrictedStronglyTractable`,
  `Papers.arxiv_2310_17777.exists_isRestrictedStronglyTractable_iff`,
  `Papers.arxiv_2310_17777.restStronglyTractableClosure_eq`,
  `Papers.arxiv_2310_17777.optRestrictedStronglyTractableParams_eq`.
* Restricted `T`-tractability characterization:
  `Papers.arxiv_2310_17777.isRestrictedTractable_of_sumCond`,
  `Papers.arxiv_2310_17777.restTractSumCond_smul_of_isRestrictedTractable`,
  `Papers.arxiv_2310_17777.exists_isRestrictedTractable_iff`,
  `Papers.arxiv_2310_17777.restTractableClosure_eq`,
  `Papers.arxiv_2310_17777.optRestrictedTractableParams_eq`.

## Source correspondence

* `Submission_231023_arxiv.tex` (`arXiv:2310.17777v1`): Section 5:
  - Restricted domain and cutoff:
    `Papers.arxiv_2310_17777.restDomain`, `Papers.arxiv_2310_17777.upperBoundU`,
    `Papers.arxiv_2310_17777.restIdxSet`, `Papers.arxiv_2310_17777.mem_restIdxSet_iff`,
    `Papers.arxiv_2310_17777.infoComplexity_le_upperBoundU`,
    `Papers.arxiv_2310_17777.infoComplexity_eq_zero_of_upperBoundU_zero`,
    `Papers.arxiv_2310_17777.infoComplexity_mem_insert_zero_restIdxSet`.
  - Restricted tractability and optimal parameter sets: `IsRestrictedStronglyTractable`,
    `Papers.arxiv_2310_17777.IsRestrictedTractable`,
    `Papers.arxiv_2310_17777.restStronglyTractableClosure`,
    `Papers.arxiv_2310_17777.restTractableClosure`.
  - Restricted strong `T`-tractability characterization: `RestStrongTractSumCond`,
    `Papers.arxiv_2310_17777.isRestrictedStronglyTractable_of_sumCond`,
    `Papers.arxiv_2310_17777.restStrongTractSumCond_smul_of_isRestrictedStronglyTractable`,
    `Papers.arxiv_2310_17777.exists_isRestrictedStronglyTractable_iff`,
    `Papers.arxiv_2310_17777.restStronglyTractableClosure_eq`,
    `Papers.arxiv_2310_17777.optRestrictedStronglyTractableParams_eq`.
  - Restricted `T`-tractability characterization: `Papers.arxiv_2310_17777.RestTractSumCond`,
    `Papers.arxiv_2310_17777.isRestrictedTractable_of_sumCond`,
    `Papers.arxiv_2310_17777.restTractSumCond_smul_of_isRestrictedTractable`,
    `Papers.arxiv_2310_17777.exists_isRestrictedTractable_iff`,
    `Papers.arxiv_2310_17777.restTractableClosure_eq`,
    `Papers.arxiv_2310_17777.optRestrictedTractableParams_eq`.

## Formalization Notes

* In `\eqref{eq:comprestr}`, the source asserts `\mathrm{comp}(\varepsilon, d) \in \mathcal{I}_d`
  whenever `\mathscr{U}(d) > 0`; however, for `\varepsilon \ge \lambda_{1,d}`,
  `\mathrm{comp}(\varepsilon, d) = 0 \notin \mathcal{I}_d`. The corrected inclusion is
  `\mathrm{comp}(\varepsilon, d) \in \{0\} \cup \mathcal{I}_d`
  (`Papers.arxiv_2310_17777.infoComplexity_mem_insert_zero_restIdxSet`).
* The equivalence `(\lambda_{i,d}^{-1}, d) \in \Omega \iff i \in \mathcal{I}_d` relies on the
  Section 1 standing hypothesis that `sol d` has infinitely many positive singular values when
  `\mathscr{E}(d) = 0` (`Papers.arxiv_2310_17777.mem_restIdxSet_iff`).
* In the necessity proofs of `\label{thm_main_rest_strong_tract}` and
  `\label{thm_main_rest_tract}`, the integer index map `i(\varepsilon, d, p)` may skip values when
  `T(\cdot, d, p)` has jump discontinuities or stays bounded at `p = 0`, and in
  `\label{thm_main_rest_tract}` the lower-limit derivation writes `C_{p'}` in place of `C_p`.
  Passing to `\lambda_{i,d}^{-1}` via right-continuity
  (`Papers.arxiv_2310_17777.nat_le_mul_apply_of_rightContinuous`) establishes the summability
  bound directly for all `i \in \mathcal{I}_d`, giving the condition already with `L = 1`.
-/

public section

namespace Papers.arxiv_2310_17777

/-! ### 1. Restricted Domain, Upper Bound, and Index Set -/

section Domain

/-- The restricted domain `\Omega = \{(x, d) : 0 < x \wedge \mathscr{E}(d) < x^{-1}\}`
representing pairs `(\varepsilon^{-1}, d)` with `\varepsilon \in (\mathscr{E}(d), \infty)`. -/
def restDomain (E : ℕ+ → ℝ) : Set (ℝ × ℕ+) :=
  {q | 0 < q.1 ∧ E q.2 < q.1⁻¹}

/-- Definitional characterization of membership in `restDomain`. -/
theorem restDomain_def (E : ℕ+ → ℝ) (q : ℝ × ℕ+) :
    q ∈ restDomain E ↔ 0 < q.1 ∧ E q.2 < q.1⁻¹ := by
  rw [restDomain, Set.mem_ofPred_eq]

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

/-- Dimensionwise upper bound `\mathscr{U}(d)` on the active singular-value indices: equals
`(sol d).infoComplexity (E d)` when `0 < E d`, and `⊤` when `E d ≤ 0`. -/
noncomputable def upperBoundU (sol : ∀ d : ℕ+, F d →L[𝕜] G d) (E : ℕ+ → ℝ) (d : ℕ+) :
    WithTop ℕ :=
  if 0 < E d then ((sol d).infoComplexity (E d) : ℕ) else ⊤

/-- Definitional formula for `upperBoundU`. -/
theorem upperBoundU_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) (E : ℕ+ → ℝ) (d : ℕ+) :
    upperBoundU sol E d =
      if 0 < E d then ((sol d).infoComplexity (E d) : WithTop ℕ) else ⊤ := by
  rw [upperBoundU]

/-- When `0 < E d`, `upperBoundU sol E d` equals `((sol d).infoComplexity (E d) : WithTop ℕ)`. -/
theorem upperBoundU_of_pos {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {E : ℕ+ → ℝ} {d : ℕ+}
    (hEd : 0 < E d) :
    upperBoundU sol E d = ((sol d).infoComplexity (E d) : WithTop ℕ) := by
  rw [upperBoundU_def, ite_eq_left_iff]
  exact fun h ↦ absurd hEd h

/-- When `E d ≤ 0`, `upperBoundU sol E d` equals `⊤`. -/
theorem upperBoundU_of_nonpos {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {E : ℕ+ → ℝ} {d : ℕ+}
    (hEd : E d ≤ 0) :
    upperBoundU sol E d = ⊤ := by
  rw [upperBoundU_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hEd.not_gt

/-- Active index set `\mathcal{I}_d = \{i \in \mathbb{N}_+ : i \le \mathscr{U}(d)\}` for
dimension `d`. -/
def restIdxSet (sol : ∀ d : ℕ+, F d →L[𝕜] G d) (E : ℕ+ → ℝ) (d : ℕ+) : Set ℕ+ :=
  {i : ℕ+ | ((i : ℕ) : WithTop ℕ) ≤ upperBoundU sol E d}

/-- Definitional characterization of membership in `restIdxSet`. -/
theorem restIdxSet_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) (E : ℕ+ → ℝ) (d i : ℕ+) :
    i ∈ restIdxSet sol E d ↔ ((i : ℕ) : WithTop ℕ) ≤ upperBoundU sol E d := by
  rw [restIdxSet, Set.mem_ofPred_eq]

/-- An index `i : ℕ+` belongs to `restIdxSet sol E d` if and only if `E d < singVal sol d i`,
assuming `0 ≤ E d`, `sol d` is compact, and `sol d` has infinitely many positive singular
values. -/
theorem mem_restIdxSet_iff {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {E : ℕ+ → ℝ} {d i : ℕ+}
    (hEd : 0 ≤ E d) (hcomp : IsCompactOperator (sol d))
    (hpos : Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    i ∈ restIdxSet sol E d ↔ E d < singVal sol d i := by
  rw [restIdxSet_def]
  rcases hEd.lt_or_eq with hposE | hzeroE
  · rw [upperBoundU_of_pos hposE, Nat.cast_le]
    have hpred : (i : ℕ) ≤ (sol d).infoComplexity (E d) ↔
        (i : ℕ) - 1 < (sol d).infoComplexity (E d) := by
      have hipos : 0 < (i : ℕ) := i.pos
      omega
    have hsucc : Nat.succPNat ((i : ℕ) - 1) = i := PNat.succPNat_natPred i
    rw [hpred, lt_infoComplexity_iff_singVal hcomp hposE ((i : ℕ) - 1), hsucc]
  · rw [upperBoundU_of_nonpos hzeroE.symm.le, ← hzeroE]
    have hsing : 0 < singVal sol d i := (singVal_pos_iff_infinite sol d).mpr hpos i
    simp [hsing]

/-- Equivalence between `((singVal sol d i)⁻¹, d) ∈ restDomain E` and `i ∈ restIdxSet sol E d`
for a compact operator `sol d` with infinitely many positive singular values when `0 ≤ E d`. -/
theorem mem_restDomain_singVal_iff {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {E : ℕ+ → ℝ} {d i : ℕ+}
    (hEd : 0 ≤ E d) (hcomp : IsCompactOperator (sol d))
    (hpos : Set.Infinite {n : ℕ | 0 < (sol d).singularValue n}) :
    ((singVal sol d i)⁻¹, d) ∈ restDomain E ↔ i ∈ restIdxSet sol E d := by
  rw [restDomain_def, mem_restIdxSet_iff hEd hcomp hpos]
  have hsing : 0 < singVal sol d i := (singVal_pos_iff_infinite sol d).mpr hpos i
  simp [inv_pos.mpr hsing]

/-- On the restricted domain (`E d < ε` with `0 ≤ E d`), `(sol d).infoComplexity ε` is bounded
above by `upperBoundU sol E d`. -/
theorem infoComplexity_le_upperBoundU {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {E : ℕ+ → ℝ} {d : ℕ+}
    (hEd : 0 ≤ E d) (hcomp : IsCompactOperator (sol d)) {ε : ℝ} (hε : E d < ε) :
    ((sol d).infoComplexity ε : WithTop ℕ) ≤ upperBoundU sol E d := by
  rcases hEd.lt_or_eq with hposE | hzeroE
  · rw [upperBoundU_of_pos hposE, Nat.cast_le]
    exact ContinuousLinearMap.infoComplexity_antitoneOn hcomp.tendsto_singularValue
      hposE (hposE.trans hε) hε.le
  · rw [upperBoundU_of_nonpos hzeroE.symm.le]
    exact le_top

/-- When `upperBoundU sol E d = 0`, `(sol d).infoComplexity ε = 0` for all `ε > E d`. -/
theorem infoComplexity_eq_zero_of_upperBoundU_zero {sol : ∀ d : ℕ+, F d →L[𝕜] G d}
    {E : ℕ+ → ℝ} {d : ℕ+} (hcomp : IsCompactOperator (sol d)) {ε : ℝ} (hε : E d < ε)
    (hU : upperBoundU sol E d = 0) :
    (sol d).infoComplexity ε = 0 := by
  by_cases hposE : 0 < E d
  · have hle : ((sol d).infoComplexity ε : WithTop ℕ) ≤ upperBoundU sol E d :=
      infoComplexity_le_upperBoundU hposE.le hcomp hε
    rw [hU] at hle
    exact Nat.eq_zero_of_le_zero (Nat.cast_le.mp hle)
  · rw [upperBoundU_of_nonpos (not_lt.mp hposE)] at hU
    exact absurd hU WithTop.top_ne_coe

/-- For a compact operator `sol d` and `0 ≤ E d < ε`, `(sol d).infoComplexity ε` belongs to
`insert 0 (PNat.val '' restIdxSet sol E d)`. -/
theorem infoComplexity_mem_insert_zero_restIdxSet {sol : ∀ d : ℕ+, F d →L[𝕜] G d}
    {E : ℕ+ → ℝ} {d : ℕ+} (hEd : 0 ≤ E d) (hcomp : IsCompactOperator (sol d))
    {ε : ℝ} (hε : E d < ε) :
    (sol d).infoComplexity ε ∈ insert 0 (PNat.val '' restIdxSet sol E d) := by
  rcases Nat.eq_zero_or_pos ((sol d).infoComplexity ε) with hc0 | hcpos
  · exact Set.mem_insert_iff.mpr (Or.inl hc0)
  · let c : ℕ+ := ⟨(sol d).infoComplexity ε, hcpos⟩
    refine Set.mem_insert_of_mem 0 ⟨c, ?_, rfl⟩
    rw [restIdxSet_def]
    exact infoComplexity_le_upperBoundU hEd hcomp hε

end Domain

/-! ### 2. Restricted Tractability, Summability Conditions, and Closures -/

section Definitions

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

/-- A sequence of linear solution operators `sol` is strongly `T`-tractable on the restricted
domain specified by `E` with parameter `p` if `p ≥ 0` and there exists `C > 0` independent of `ε`
and `d` such that `comp(ε, d) ≤ C * T(ε⁻¹, 1, p)` for all `d : ℕ+` and `ε > max 0 (E d)`. -/
def IsRestrictedStronglyTractable (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (E : ℕ+ → ℝ) (p : Fin s → ℝ) : Prop :=
  paramNonneg p ∧
    ∃ C > 0, ∀ (ε : ℝ) (d : ℕ+), E d < ε → 0 < ε →
      ((sol d).infoComplexity ε : ℝ) ≤ C * T ε⁻¹ 1 p

/-- Definitional equivalence for `IsRestrictedStronglyTractable`. -/
theorem isRestrictedStronglyTractable_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (E : ℕ+ → ℝ) (p : Fin s → ℝ) :
    IsRestrictedStronglyTractable sol T E p ↔
      paramNonneg p ∧ ∃ C > 0, ∀ (ε : ℝ) (d : ℕ+), E d < ε → 0 < ε →
        ((sol d).infoComplexity ε : ℝ) ≤ C * T ε⁻¹ 1 p := by
  rw [IsRestrictedStronglyTractable]

/-- A sequence of linear solution operators `sol` is `T`-tractable on the restricted domain
specified by `E` with parameter `p` if `p ≥ 0` and there exists `C > 0` independent of `ε` and `d`
such that `comp(ε, d) ≤ C * T(ε⁻¹, d, p)` for all `d : ℕ+` and `ε > max 0 (E d)`. -/
def IsRestrictedTractable (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (E : ℕ+ → ℝ) (p : Fin s → ℝ) : Prop :=
  paramNonneg p ∧
    ∃ C > 0, ∀ (ε : ℝ) (d : ℕ+), E d < ε → 0 < ε →
      ((sol d).infoComplexity ε : ℝ) ≤ C * T ε⁻¹ d p

/-- Definitional equivalence for `IsRestrictedTractable`. -/
theorem isRestrictedTractable_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (E : ℕ+ → ℝ) (p : Fin s → ℝ) :
    IsRestrictedTractable sol T E p ↔
      paramNonneg p ∧ ∃ C > 0, ∀ (ε : ℝ) (d : ℕ+), E d < ε → 0 < ε →
        ((sol d).infoComplexity ε : ℝ) ≤ C * T ε⁻¹ d p := by
  rw [IsRestrictedTractable]

/-- Restricted strong `T`-tractability is monotone upward in `p` under a base tractability
function. -/
theorem IsRestrictedStronglyTractable.mono {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsBaseTractabilityFun T) {E : ℕ+ → ℝ}
    {p₁ p₂ : Fin s → ℝ} (htract : IsRestrictedStronglyTractable sol T E p₁)
    (hle : paramLe p₁ p₂) :
    IsRestrictedStronglyTractable sol T E p₂ := by
  rw [isRestrictedStronglyTractable_def] at htract ⊢
  rcases htract with ⟨hp₁, C, hC, hbound⟩
  refine ⟨paramNonneg_of_paramLe hp₁ hle, C, hC, fun ε d hEd hε ↦ (hbound ε d hEd hε).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  exact hT.mono (inv_pos.mpr hε) le_rfl le_rfl ((paramNonneg_def _).mp hp₁)
    ((paramLe_def _ _).mp hle)

/-- Restricted `T`-tractability is monotone upward in `p` under a base tractability function. -/
theorem IsRestrictedTractable.mono {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsBaseTractabilityFun T) {E : ℕ+ → ℝ}
    {p₁ p₂ : Fin s → ℝ} (htract : IsRestrictedTractable sol T E p₁)
    (hle : paramLe p₁ p₂) :
    IsRestrictedTractable sol T E p₂ := by
  rw [isRestrictedTractable_def] at htract ⊢
  rcases htract with ⟨hp₁, C, hC, hbound⟩
  refine ⟨paramNonneg_of_paramLe hp₁ hle, C, hC, fun ε d hEd hε ↦ (hbound ε d hEd hε).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  exact hT.mono (inv_pos.mpr hε) le_rfl le_rfl ((paramNonneg_def _).mp hp₁)
    ((paramLe_def _ _).mp hle)

/-- Restricted strong `T`-tractability implies restricted `T`-tractability under a base
tractability function. -/
theorem IsRestrictedStronglyTractable.isRestrictedTractable {sol : ∀ d : ℕ+, F d →L[𝕜] G d}
    {s : ℕ+} {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsBaseTractabilityFun T) {E : ℕ+ → ℝ}
    {p : Fin s → ℝ} (hstrong : IsRestrictedStronglyTractable sol T E p) :
    IsRestrictedTractable sol T E p := by
  rw [isRestrictedStronglyTractable_def] at hstrong
  rw [isRestrictedTractable_def]
  rcases hstrong with ⟨hp, C, hC, hbound⟩
  refine ⟨hp, C, hC, fun ε d hEd hε ↦ (hbound ε d hEd hε).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  exact hT.mono (inv_pos.mpr hε) le_rfl d.pos ((paramNonneg_def _).mp hp) fun _ ↦ le_rfl

/-- Closure `\mathcal{P}_{\mathrm{rstrct}}` of parameter vectors `pStar ≥ 0` such that every
`p > pStar` witnesses `IsRestrictedStronglyTractable sol T E p`. -/
def restStronglyTractableClosure (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (E : ℕ+ → ℝ) : Set (Fin s → ℝ) :=
  {pStar | paramNonneg pStar ∧ ∀ p, paramLt pStar p → IsRestrictedStronglyTractable sol T E p}

/-- Definitional characterization of membership in `restStronglyTractableClosure`. -/
theorem restStronglyTractableClosure_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (E : ℕ+ → ℝ) (pStar : Fin s → ℝ) :
    pStar ∈ restStronglyTractableClosure sol T E ↔
      paramNonneg pStar ∧ ∀ p, paramLt pStar p → IsRestrictedStronglyTractable sol T E p := by
  rw [restStronglyTractableClosure, Set.mem_ofPred_eq]

/-- Closure `\mathcal{P}_{\mathrm{rtrct}}` of parameter vectors `pStar ≥ 0` such that every
`p > pStar` witnesses `IsRestrictedTractable sol T E p`. -/
def restTractableClosure (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (E : ℕ+ → ℝ) : Set (Fin s → ℝ) :=
  {pStar | paramNonneg pStar ∧ ∀ p, paramLt pStar p → IsRestrictedTractable sol T E p}

/-- Definitional characterization of membership in `restTractableClosure`. -/
theorem restTractableClosure_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (E : ℕ+ → ℝ) (pStar : Fin s → ℝ) :
    pStar ∈ restTractableClosure sol T E ↔
      paramNonneg pStar ∧ ∀ p, paramLt pStar p → IsRestrictedTractable sol T E p := by
  rw [restTractableClosure, Set.mem_ofPred_eq]

/-- Restricted singular-value summability condition for restricted strong `T`-tractability:
`p ≥ 0` and there exists `L : ℕ+` such that the restricted sums of
`(T (singVal sol d i)⁻¹ 1 p)⁻¹` from `L` to `upperBoundU sol E d` converge for every `d` and
remain uniformly bounded in `d`. -/
def RestStrongTractSumCond (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (E : ℕ+ → ℝ) (p : Fin s → ℝ) : Prop :=
  paramNonneg p ∧
    ∃ L : ℕ+,
      (∀ d : ℕ+,
        RestSummable (fun i ↦ (T (singVal sol d i)⁻¹ 1 p)⁻¹) L (upperBoundU sol E d)) ∧
      BddAbove (Set.range fun d : ℕ+ ↦
        restSum (fun i ↦ (T (singVal sol d i)⁻¹ 1 p)⁻¹) L (upperBoundU sol E d))

/-- Definitional equivalence for `RestStrongTractSumCond`. -/
theorem restStrongTractSumCond_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (E : ℕ+ → ℝ) (p : Fin s → ℝ) :
    RestStrongTractSumCond sol T E p ↔
      paramNonneg p ∧
        ∃ L : ℕ+,
          (∀ d : ℕ+,
            RestSummable (fun i ↦ (T (singVal sol d i)⁻¹ 1 p)⁻¹) L (upperBoundU sol E d)) ∧
          BddAbove (Set.range fun d : ℕ+ ↦
            restSum (fun i ↦ (T (singVal sol d i)⁻¹ 1 p)⁻¹) L (upperBoundU sol E d)) := by
  rw [RestStrongTractSumCond]

/-- Restricted singular-value summability condition for restricted `T`-tractability: `p ≥ 0` and
there exists `L > 0` such that the restricted sums of `(T (singVal sol d i)⁻¹ d p)⁻¹` from
`⌈L * TZero T d p⌉` to `upperBoundU sol E d` converge for every `d` and remain uniformly bounded
in `d`. -/
def RestTractSumCond (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (E : ℕ+ → ℝ) (p : Fin s → ℝ) : Prop :=
  paramNonneg p ∧
    ∃ L > (0 : ℝ),
      (∀ d : ℕ+,
        RestSummable (fun i ↦ (T (singVal sol d i)⁻¹ d p)⁻¹)
          (Nat.ceil (L * TZero T d p)) (upperBoundU sol E d)) ∧
      BddAbove (Set.range fun d : ℕ+ ↦
        restSum (fun i ↦ (T (singVal sol d i)⁻¹ d p)⁻¹)
          (Nat.ceil (L * TZero T d p)) (upperBoundU sol E d))

/-- Definitional equivalence for `RestTractSumCond`. -/
theorem restTractSumCond_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (E : ℕ+ → ℝ) (p : Fin s → ℝ) :
    RestTractSumCond sol T E p ↔
      paramNonneg p ∧
        ∃ L > (0 : ℝ),
          (∀ d : ℕ+,
            RestSummable (fun i ↦ (T (singVal sol d i)⁻¹ d p)⁻¹)
              (Nat.ceil (L * TZero T d p)) (upperBoundU sol E d)) ∧
          BddAbove (Set.range fun d : ℕ+ ↦
            restSum (fun i ↦ (T (singVal sol d i)⁻¹ d p)⁻¹)
              (Nat.ceil (L * TZero T d p)) (upperBoundU sol E d)) := by
  rw [RestTractSumCond]

/-- Closure `\widetilde{\mathcal{P}}_{\mathrm{rstrct}}` of parameter vectors `pStar ≥ 0` such
that every `p > pStar` satisfies `RestStrongTractSumCond sol T E p`. -/
def restStrongTractSumClosure (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (E : ℕ+ → ℝ) : Set (Fin s → ℝ) :=
  {pStar | paramNonneg pStar ∧ ∀ p, paramLt pStar p → RestStrongTractSumCond sol T E p}

/-- Definitional characterization of membership in `restStrongTractSumClosure`. -/
theorem restStrongTractSumClosure_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (E : ℕ+ → ℝ) (pStar : Fin s → ℝ) :
    pStar ∈ restStrongTractSumClosure sol T E ↔
      paramNonneg pStar ∧ ∀ p, paramLt pStar p → RestStrongTractSumCond sol T E p := by
  rw [restStrongTractSumClosure, Set.mem_ofPred_eq]

/-- Closure `\widetilde{\mathcal{P}}_{\mathrm{rtrct}}` of parameter vectors `pStar ≥ 0` such that
every `p > pStar` satisfies `RestTractSumCond sol T E p`. -/
def restTractSumClosure (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (E : ℕ+ → ℝ) : Set (Fin s → ℝ) :=
  {pStar | paramNonneg pStar ∧ ∀ p, paramLt pStar p → RestTractSumCond sol T E p}

/-- Definitional characterization of membership in `restTractSumClosure`. -/
theorem restTractSumClosure_def (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+}
    (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) (E : ℕ+ → ℝ) (pStar : Fin s → ℝ) :
    pStar ∈ restTractSumClosure sol T E ↔
      paramNonneg pStar ∧ ∀ p, paramLt pStar p → RestTractSumCond sol T E p := by
  rw [restTractSumClosure, Set.mem_ofPred_eq]

end Definitions

/-! ### 3. Restricted Strong Tractability and Restricted Tractability Characterizations -/

section Characterizations

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ+ → Type*}
  [∀ d, NormedAddCommGroup (F d)] [∀ d, InnerProductSpace 𝕜 (F d)]
  [∀ d, NormedAddCommGroup (G d)] [∀ d, InnerProductSpace 𝕜 (G d)]

private lemma infoComplexity_le_of_restBound
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsBaseTractabilityFun T)
    {p : Fin s → ℝ} (hp : paramNonneg p)
    {d d' : ℕ+} (hcomp : IsCompactOperator (sol d))
    (hpos : Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    {E : ℕ+ → ℝ} (hEd : 0 ≤ E d) {ε : ℝ} (hEε : E d < ε)
    {N : ℕ} (hN : 1 ≤ N)
    (hsummable : RestSummable (fun i ↦ (T (singVal sol d i)⁻¹ d' p)⁻¹) N (upperBoundU sol E d)) :
    ((sol d).infoComplexity ε : ℝ) ≤
      T ε⁻¹ d' p * ((N : ℝ) / TZero T d' p + (TZero T d' p)⁻¹ +
        restSum (fun i ↦ (T (singVal sol d i)⁻¹ d' p)⁻¹) N (upperBoundU sol E d)) := by
  have hε : 0 < ε := hEd.trans_lt hEε
  have hp' : ∀ j, 0 ≤ p j := (paramNonneg_def _).mp hp
  have hsing_pos : ∀ i : ℕ+, 0 < singVal sol d i :=
    (singVal_pos_iff_infinite sol d).mpr hpos
  have hterm_nonneg : ∀ i : ℕ+, N ≤ (i : ℕ) → ((i : ℕ) : WithTop ℕ) ≤ upperBoundU sol E d →
      0 ≤ (T (singVal sol d i)⁻¹ d' p)⁻¹ := fun i _ _ ↦
    (inv_pos.mpr (hT.pos (inv_pos.mpr (hsing_pos i)) hp')).le
  have hrest_nonneg : 0 ≤
      restSum (fun i ↦ (T (singVal sol d i)⁻¹ d' p)⁻¹) N (upperBoundU sol E d) :=
    restSum_nonneg hterm_nonneg
  have hT0_pos : 0 < TZero T d' p := hT.TZero_pos d' hp'
  have hT0_le : TZero T d' p ≤ T ε⁻¹ d' p := hT.TZero_le_apply (inv_pos.mpr hε) d' hp'
  have hTε_pos : 0 < T ε⁻¹ d' p := hT0_pos.trans_le hT0_le
  have hU : ((sol d).infoComplexity ε : WithTop ℕ) ≤ upperBoundU sol E d :=
    infoComplexity_le_upperBoundU hEd hcomp hEε
  rcases le_or_gt (N : WithTop ℕ) (upperBoundU sol E d) with hNU | hUN
  · have hbound := infoComplexity_le_of_restSum_bound hT hp hcomp hε hN hU
      (fun i _ _ ↦ hsing_pos i) hsummable
    refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hTε_pos.le)
    have hdiv : (N : ℝ) / T ε⁻¹ d' p ≤ (N : ℝ) / TZero T d' p :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) hT0_pos hT0_le
    linarith [inv_pos.mpr hT0_pos]
  · cases hUeq : upperBoundU sol E d with
    | top =>
      rw [hUeq] at hUN
      exact absurd hUN not_top_lt
    | coe u =>
      rw [hUeq] at hUN hU hrest_nonneg
      have hu_lt : u < N := Nat.cast_lt.mp hUN
      rcases Nat.eq_zero_or_pos u with rfl | hu_pos
      · have hc0 : (sol d).infoComplexity ε = 0 :=
          infoComplexity_eq_zero_of_upperBoundU_zero hcomp hEε hUeq
        rw [hc0, Nat.cast_zero]
        refine mul_nonneg hTε_pos.le ?_
        exact add_nonneg
          (add_nonneg (div_nonneg (Nat.cast_nonneg N) hT0_pos.le) (inv_nonneg.mpr hT0_pos.le))
          hrest_nonneg
      · have hbound := infoComplexity_le_of_restSum_bound hT hp (d' := d') hcomp hε hu_pos hU
          (fun i _ _ ↦ hsing_pos i)
          (restSummable_nat (fun i ↦ (T (singVal sol d i)⁻¹ d' p)⁻¹) u u)
        refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hTε_pos.le)
        let up : ℕ+ := ⟨u, hu_pos⟩
        have hself : restSum (fun i ↦ (T (singVal sol d i)⁻¹ d' p)⁻¹) u (WithTop.some u) =
            (T (singVal sol d up)⁻¹ d' p)⁻¹ :=
          restSum_self _ hu_pos
        rw [hself]
        have hTlam_le : (T (singVal sol d up)⁻¹ d' p)⁻¹ ≤ (TZero T d' p)⁻¹ :=
          inv_anti₀ hT0_pos
            (hT.TZero_le_apply (inv_pos.mpr (hsing_pos up)) d' hp')
        have hdiv_le : (u : ℝ) / T ε⁻¹ d' p ≤ (N : ℝ) / TZero T d' p := by
          have huN : (u : ℝ) ≤ (N : ℝ) := by exact_mod_cast hu_lt.le
          exact div_le_div₀ (Nat.cast_nonneg N) huN hT0_pos hT0_le
        linarith

private lemma restSummable_and_restSum_le_of_bound
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+}
    {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ} (hT : IsTractabilityFun T)
    {E : ℕ+ → ℝ} (hE : ∀ d, 0 ≤ E d)
    (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    {p : Fin s → ℝ} (hp : paramNonneg p)
    {C K τ : ℝ} (hC : 0 < C) (hK : 0 < K) (hτ : 1 < τ)
    (hpow : ∀ (x : ℝ) (d' : ℕ+), 0 < x → T x d' p ^ τ ≤ K * T x d' (τ • p))
    (d' : ℕ+ → ℕ+)
    (hbound : ∀ (ε : ℝ) (d : ℕ+), E d < ε → 0 < ε →
      ((sol d).infoComplexity ε : ℝ) ≤ C * T ε⁻¹ (d' d) p)
    (N : ℕ+ → ℕ) :
    (∀ d : ℕ+, RestSummable (fun i ↦ (T (singVal sol d i)⁻¹ (d' d) (τ • p))⁻¹)
      (N d) (upperBoundU sol E d)) ∧
    BddAbove (Set.range fun d : ℕ+ ↦
      restSum (fun i ↦ (T (singVal sol d i)⁻¹ (d' d) (τ • p))⁻¹)
        (N d) (upperBoundU sol E d)) := by
  have hp' : ∀ j, 0 ≤ p j := (paramNonneg_def _).mp hp
  have hpτ' : ∀ j, 0 ≤ (τ • p) j := (paramNonneg_def _).mp (paramNonneg_smul (by linarith) hp)
  have hdom_sum : Summable fun i : ℕ+ ↦ (K * C ^ τ) * ((i : ℝ) ^ τ)⁻¹ := by
    have hnat : Summable fun n : ℕ ↦ ((n : ℝ) ^ τ)⁻¹ := Real.summable_nat_rpow_inv.mpr hτ
    exact (hnat.comp_injective PNat.coe_injective).mul_left (K * C ^ τ)
  have hpoint : ∀ d i : ℕ+,
      (if N d ≤ (i : ℕ) ∧ ((i : ℕ) : WithTop ℕ) ≤ upperBoundU sol E d
        then (T (singVal sol d i)⁻¹ (d' d) (τ • p))⁻¹ else 0) ≤
      (K * C ^ τ) * ((i : ℝ) ^ τ)⁻¹ := by
    intro d i
    split_ifs with hcond
    · have hi_mem : i ∈ restIdxSet sol E d := (restIdxSet_def sol E d i).mpr hcond.2
      have hEi : E d < singVal sol d i :=
        (mem_restIdxSet_iff (hE d) (hcomp d) (hpos d)).mp hi_mem
      have hlam_pos : 0 < singVal sol d i := (hE d).trans_lt hEi
      have hinv_pos : 0 < (singVal sol d i)⁻¹ := inv_pos.mpr hlam_pos
      have hrc : ContinuousWithinAt (fun t ↦ T t (d' d) p)
          (Set.Ici (singVal sol d i)⁻¹) (singVal sol d i)⁻¹ :=
        hT.rightContinuous (d' d) p (singVal sol d i)⁻¹ hp' hinv_pos
      have hi_le : (i : ℝ) ≤ C * T (singVal sol d i)⁻¹ (d' d) p :=
        nat_le_mul_apply_of_rightContinuous (hcomp d) (hE d) hEi hrc
          fun ε h1 _ ↦ hbound ε d h1 ((hE d).trans_lt h1)
      have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr i.pos
      have hdiv_le : (i : ℝ) / C ≤ T (singVal sol d i)⁻¹ (d' d) p :=
        (div_le_iff₀ hC).mpr (by linarith)
      have hrpow_le : ((i : ℝ) / C) ^ τ ≤ K * T (singVal sol d i)⁻¹ (d' d) (τ • p) :=
        (Real.rpow_le_rpow (div_nonneg hipos.le hC.le) hdiv_le (by linarith)).trans
          (hpow (singVal sol d i)⁻¹ (d' d) hinv_pos)
      have hdiv_pos : 0 < ((i : ℝ) / C) ^ τ :=
        Real.rpow_pos_of_pos (div_pos hipos hC) τ
      have hinv_le : (K * T (singVal sol d i)⁻¹ (d' d) (τ • p))⁻¹ ≤
          (((i : ℝ) / C) ^ τ)⁻¹ := inv_anti₀ hdiv_pos hrpow_le
      have hrhs_eq : (((i : ℝ) / C) ^ τ)⁻¹ = C ^ τ * ((i : ℝ) ^ τ)⁻¹ := by
        rw [Real.div_rpow hipos.le hC.le, inv_div, div_eq_mul_inv]
      have hlhs_eq : (T (singVal sol d i)⁻¹ (d' d) (τ • p))⁻¹ =
          K * (K * T (singVal sol d i)⁻¹ (d' d) (τ • p))⁻¹ := by
        rw [mul_inv, mul_inv_cancel_left₀ hK.ne']
      calc (T (singVal sol d i)⁻¹ (d' d) (τ • p))⁻¹
        _ = K * (K * T (singVal sol d i)⁻¹ (d' d) (τ • p))⁻¹ := hlhs_eq
        _ ≤ K * (((i : ℝ) / C) ^ τ)⁻¹ := mul_le_mul_of_nonneg_left hinv_le hK.le
        _ = (K * C ^ τ) * ((i : ℝ) ^ τ)⁻¹ := by rw [hrhs_eq, mul_assoc]
    · exact mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg hC.le τ))
        (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) τ))
  have hsumm : ∀ d : ℕ+,
      RestSummable (fun i ↦ (T (singVal sol d i)⁻¹ (d' d) (τ • p))⁻¹)
        (N d) (upperBoundU sol E d) := by
    intro d
    rw [restSummable_def]
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (hpoint d) hdom_sum
    split_ifs
    · have hsing : 0 < singVal sol d i := (singVal_pos_iff_infinite sol d).mpr (hpos d) i
      exact (inv_pos.mpr (hT.pos (inv_pos.mpr hsing) hpτ')).le
    · exact le_rfl
  refine ⟨hsumm, ⟨∑' i : ℕ+, (K * C ^ τ) * ((i : ℝ) ^ τ)⁻¹, ?_⟩⟩
  rintro _ ⟨d, rfl⟩
  dsimp only
  rw [restSum_def]
  have hs := hsumm d
  rw [restSummable_def] at hs
  exact hs.tsum_le_tsum (hpoint d) hdom_sum

/-- Sufficiency for restricted strong `T`-tractability: `RestStrongTractSumCond sol T E p`
implies `IsRestrictedStronglyTractable sol T E p`. -/
theorem isRestrictedStronglyTractable_of_sumCond
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+} {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ}
    {E : ℕ+ → ℝ} {p : Fin s → ℝ}
    (hT : IsTractabilityFun T) (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    (hE : ∀ d, 0 ≤ E d) (hsum : RestStrongTractSumCond sol T E p) :
    IsRestrictedStronglyTractable sol T E p := by
  rw [restStrongTractSumCond_def] at hsum
  rcases hsum with ⟨hp, L, hsummable, S, hS⟩
  have hp' : ∀ j, 0 ≤ p j := (paramNonneg_def _).mp hp
  have hT0_pos : 0 < TZero T 1 p := hT.TZero_pos 1 hp'
  have hS_nonneg : 0 ≤ S := by
    have h1_nonneg :
        0 ≤ restSum (fun i ↦ (T (singVal sol 1 i)⁻¹ 1 p)⁻¹) L (upperBoundU sol E 1) :=
      restSum_nonneg fun i _ _ ↦ (inv_pos.mpr
        (hT.pos (inv_pos.mpr ((singVal_pos_iff_infinite sol 1).mpr (hpos 1) i)) hp')).le
    exact h1_nonneg.trans (hS ⟨1, rfl⟩)
  let C : ℝ := (L : ℝ) / TZero T 1 p + (TZero T 1 p)⁻¹ + S
  have hC_pos : 0 < C := by positivity
  rw [isRestrictedStronglyTractable_def]
  refine ⟨hp, C, hC_pos, fun ε d hEd _ ↦ ?_⟩
  have hε : 0 < ε := (hE d).trans_lt hEd
  have hTε_pos : 0 < T ε⁻¹ 1 p := hT.pos (inv_pos.mpr hε) hp'
  have hbound := infoComplexity_le_of_restBound hT.toIsBaseTractabilityFun hp (hcomp d) (hpos d)
    (hE d) hEd L.pos (hsummable d)
  refine hbound.trans ((mul_le_mul_of_nonneg_left ?_ hTε_pos.le).trans_eq (mul_comm _ _))
  have hrest_le :
      restSum (fun i ↦ (T (singVal sol d i)⁻¹ 1 p)⁻¹) L (upperBoundU sol E d) ≤ S :=
    hS ⟨d, rfl⟩
  dsimp only [C]
  linarith

/-- Necessity for restricted strong `T`-tractability: `IsRestrictedStronglyTractable sol T E p`
implies `RestStrongTractSumCond sol T E (τ • p)` for every `τ > 1`. -/
theorem restStrongTractSumCond_smul_of_isRestrictedStronglyTractable
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+} {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ}
    {E : ℕ+ → ℝ} {p : Fin s → ℝ} {τ : ℝ}
    (hT : IsTractabilityFun T) (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    (hE : ∀ d, 0 ≤ E d) (hτ : 1 < τ)
    (htract : IsRestrictedStronglyTractable sol T E p) :
    RestStrongTractSumCond sol T E (τ • p) := by
  rw [isRestrictedStronglyTractable_def] at htract
  rcases htract with ⟨hp, C, hC, hbound⟩
  obtain ⟨K, hK, hpow⟩ := hT.pow_le p τ ((paramNonneg_def _).mp hp) hτ.le
  rw [restStrongTractSumCond_def]
  refine ⟨paramNonneg_smul (by linarith) hp, 1, ?_⟩
  exact restSummable_and_restSum_le_of_bound hT hE hcomp hpos hp hC hK hτ hpow (fun _ ↦ 1) hbound
    (fun _ ↦ 1)

/-- Restricted strong `T`-tractability holds for some parameter `p ≥ 0` if and only if the
restricted strong summability condition holds for some parameter `p ≥ 0`. -/
theorem exists_isRestrictedStronglyTractable_iff
    (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+} (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ)
    (E : ℕ+ → ℝ) (hT : IsTractabilityFun T) (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    (hE : ∀ d, 0 ≤ E d) :
    (∃ p, IsRestrictedStronglyTractable sol T E p) ↔
      (∃ p, RestStrongTractSumCond sol T E p) := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨(2 : ℝ) • p, ?_⟩
    exact restStrongTractSumCond_smul_of_isRestrictedStronglyTractable
      hT hcomp hpos hE (by norm_num) hp
  · rintro ⟨p, hp⟩
    exact ⟨p, isRestrictedStronglyTractable_of_sumCond hT hcomp hpos hE hp⟩

/-- The restricted strong tractability closure `restStronglyTractableClosure sol T E` equals
`restStrongTractSumClosure sol T E`. -/
theorem restStronglyTractableClosure_eq
    (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+} (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ)
    (E : ℕ+ → ℝ) (hT : IsTractabilityFun T) (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    (hE : ∀ d, 0 ≤ E d) :
    restStronglyTractableClosure sol T E = restStrongTractSumClosure sol T E := by
  ext pStar
  rw [restStronglyTractableClosure_def, restStrongTractSumClosure_def]
  constructor
  · rintro ⟨hpStar, htract⟩
    refine ⟨hpStar, fun p' hlt ↦ ?_⟩
    obtain ⟨p, τ, hτ, _, h1, _, rfl⟩ := exists_paramLt_smul_eq hpStar hlt
    exact restStrongTractSumCond_smul_of_isRestrictedStronglyTractable hT hcomp hpos hE hτ
      (htract p h1)
  · rintro ⟨hpStar, hsum⟩
    exact ⟨hpStar, fun p hlt ↦ isRestrictedStronglyTractable_of_sumCond hT hcomp hpos hE
      (hsum p hlt)⟩

/-- Optimal restricted strong `T`-tractability parameter set equality:
`optParams (restStronglyTractableClosure sol T E)` equals
`optParams (restStrongTractSumClosure sol T E)`. -/
theorem optRestrictedStronglyTractableParams_eq
    (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+} (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ)
    (E : ℕ+ → ℝ) (hT : IsTractabilityFun T) (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    (hE : ∀ d, 0 ≤ E d) :
    optParams (restStronglyTractableClosure sol T E) =
      optParams (restStrongTractSumClosure sol T E) := by
  rw [restStronglyTractableClosure_eq sol T E hT hcomp hpos hE]

/-- Sufficiency for restricted `T`-tractability: `RestTractSumCond sol T E p` implies
`IsRestrictedTractable sol T E p`. -/
theorem isRestrictedTractable_of_sumCond
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+} {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ}
    {E : ℕ+ → ℝ} {p : Fin s → ℝ}
    (hT : IsTractabilityFun T) (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    (hE : ∀ d, 0 ≤ E d) (hsum : RestTractSumCond sol T E p) :
    IsRestrictedTractable sol T E p := by
  rw [restTractSumCond_def] at hsum
  rcases hsum with ⟨hp, L, hL, hsummable, S, hS⟩
  have hp' : ∀ j, 0 ≤ p j := (paramNonneg_def _).mp hp
  have hT01_pos : 0 < TZero T 1 p := hT.TZero_pos 1 hp'
  have hS_nonneg : 0 ≤ S := by
    have h1_nonneg :
        0 ≤ restSum (fun i ↦ (T (singVal sol 1 i)⁻¹ 1 p)⁻¹)
          (Nat.ceil (L * TZero T 1 p)) (upperBoundU sol E 1) :=
      restSum_nonneg fun i _ _ ↦ (inv_pos.mpr
        (hT.pos (inv_pos.mpr ((singVal_pos_iff_infinite sol 1).mpr (hpos 1) i)) hp')).le
    exact h1_nonneg.trans (hS ⟨1, rfl⟩)
  let C : ℝ := L + 2 * (TZero T 1 p)⁻¹ + S
  have hC_pos : 0 < C := by positivity
  rw [isRestrictedTractable_def]
  refine ⟨hp, C, hC_pos, fun ε d hEd _ ↦ ?_⟩
  have hε : 0 < ε := (hE d).trans_lt hEd
  have hT0d_pos : 0 < TZero T d p := hT.TZero_pos d hp'
  have hTε_pos : 0 < T ε⁻¹ d p := hT.pos (inv_pos.mpr hε) hp'
  have hN_pos : 1 ≤ Nat.ceil (L * TZero T d p) := Nat.ceil_pos.mpr (mul_pos hL hT0d_pos)
  have hbound := infoComplexity_le_of_restBound hT.toIsBaseTractabilityFun hp (hcomp d) (hpos d)
    (hE d) hEd hN_pos (hsummable d)
  have hceil_lt : (Nat.ceil (L * TZero T d p) : ℝ) < L * TZero T d p + 1 :=
    Nat.ceil_lt_add_one (mul_pos hL hT0d_pos).le
  have hdiv_le : (Nat.ceil (L * TZero T d p) : ℝ) / TZero T d p ≤ L + (TZero T d p)⁻¹ := by
    rw [div_le_iff₀ hT0d_pos]
    nlinarith [mul_inv_cancel₀ hT0d_pos.ne']
  have hinv_le : (TZero T d p)⁻¹ ≤ (TZero T 1 p)⁻¹ :=
    inv_anti₀ hT01_pos (hT.TZero_mono d.pos hp' fun _ ↦ le_rfl)
  refine hbound.trans ?_
  rw [mul_comm C (T ε⁻¹ d p)]
  refine mul_le_mul_of_nonneg_left ?_ hTε_pos.le
  have hrest_le : restSum (fun i ↦ (T (singVal sol d i)⁻¹ d p)⁻¹)
      (Nat.ceil (L * TZero T d p)) (upperBoundU sol E d) ≤ S := hS ⟨d, rfl⟩
  linarith

/-- Necessity for restricted `T`-tractability: `IsRestrictedTractable sol T E p` implies
`RestTractSumCond sol T E (τ • p)` for every `τ > 1`. -/
theorem restTractSumCond_smul_of_isRestrictedTractable
    {sol : ∀ d : ℕ+, F d →L[𝕜] G d} {s : ℕ+} {T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ}
    {E : ℕ+ → ℝ} {p : Fin s → ℝ} {τ : ℝ}
    (hT : IsTractabilityFun T) (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    (hE : ∀ d, 0 ≤ E d) (hτ : 1 < τ)
    (htract : IsRestrictedTractable sol T E p) :
    RestTractSumCond sol T E (τ • p) := by
  rw [isRestrictedTractable_def] at htract
  rcases htract with ⟨hp, C, hC, hbound⟩
  obtain ⟨K, hK, hpow⟩ := hT.pow_le p τ ((paramNonneg_def _).mp hp) hτ.le
  rw [restTractSumCond_def]
  refine ⟨paramNonneg_smul (by linarith) hp, 1, zero_lt_one, ?_⟩
  exact restSummable_and_restSum_le_of_bound hT hE hcomp hpos hp hC hK hτ hpow id hbound
    (fun d ↦ Nat.ceil (1 * TZero T d (τ • p)))

/-- Restricted `T`-tractability holds for some parameter `p ≥ 0` if and only if the restricted
summability condition holds for some parameter `p ≥ 0`. -/
theorem exists_isRestrictedTractable_iff
    (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+} (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ)
    (E : ℕ+ → ℝ) (hT : IsTractabilityFun T) (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    (hE : ∀ d, 0 ≤ E d) :
    (∃ p, IsRestrictedTractable sol T E p) ↔ (∃ p, RestTractSumCond sol T E p) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨(2 : ℝ) • p,
      restTractSumCond_smul_of_isRestrictedTractable hT hcomp hpos hE (by norm_num) hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, isRestrictedTractable_of_sumCond hT hcomp hpos hE hp⟩

/-- The closure `restTractableClosure sol T E` equals `restTractSumClosure sol T E`. -/
theorem restTractableClosure_eq
    (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+} (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ)
    (E : ℕ+ → ℝ) (hT : IsTractabilityFun T) (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    (hE : ∀ d, 0 ≤ E d) :
    restTractableClosure sol T E = restTractSumClosure sol T E := by
  ext pStar
  rw [restTractableClosure_def, restTractSumClosure_def]
  constructor
  · rintro ⟨hpStar, htract⟩
    refine ⟨hpStar, fun p' hlt ↦ ?_⟩
    obtain ⟨p, τ, hτ, _, h1, _, rfl⟩ := exists_paramLt_smul_eq hpStar hlt
    exact restTractSumCond_smul_of_isRestrictedTractable hT hcomp hpos hE hτ (htract p h1)
  · rintro ⟨hpStar, hsum⟩
    exact ⟨hpStar, fun p hlt ↦ isRestrictedTractable_of_sumCond hT hcomp hpos hE (hsum p hlt)⟩

/-- Optimal restricted `T`-tractability parameter set equality:
`optParams (restTractableClosure sol T E) = optParams (restTractSumClosure sol T E)`. -/
theorem optRestrictedTractableParams_eq
    (sol : ∀ d : ℕ+, F d →L[𝕜] G d) {s : ℕ+} (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ)
    (E : ℕ+ → ℝ) (hT : IsTractabilityFun T) (hcomp : ∀ d, IsCompactOperator (sol d))
    (hpos : ∀ d, Set.Infinite {n : ℕ | 0 < (sol d).singularValue n})
    (hE : ∀ d, 0 ≤ E d) :
    optParams (restTractableClosure sol T E) = optParams (restTractSumClosure sol T E) := by
  rw [restTractableClosure_eq sol T E hT hcomp hpos hE]

end Characterizations

end Papers.arxiv_2310_17777
