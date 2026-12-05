module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaerdan Shataer, Amos S. Lawless, Nancy K.
   Nichols, "The Conditioning of Hybrid Variational Data Assimilation", arXiv:2306.11869,
   https://arxiv.org/abs/2306.11869. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11869.SpectralBounds
public import Papers.arxiv_2306_11869.ProblemFormulation
public import PaperLib.NumericalAnalysis.LinearAlgebra.HessianConditioning
public import Mathlib.Topology.Order.Basic

/-!
# Condition Number Bounds for Unpreconditioned Hybrid 4D-Var

Upper and lower spectral condition number bounds for unpreconditioned Hybrid 3D-Var / 4D-Var
on `PaperLib`/`TauCeti` spectral carriers (`Matrix.IsHermitian.maxEigenvalue`,
`Matrix.IsHermitian.minEigenvalue`, `Matrix.l2CondNumber`), formalizing §3.1 (Theorem 3) and
§3.2 (Lemmas 1–2, Theorem 4, Corollary 1) of Shataer, Lawless, and Nichols,
*"The Conditioning of Hybrid Variational Data Assimilation"* (`arXiv:2306.11869v1`).

## Source correspondence

* **§3.1 Theorem 3** (`\label{thm jemima 1}`, Eq. `(\ref{ineq 2})`): `tabeart_3dvar_cond_{le,ge*}`.
* **§3.2 Lemma 1** (`\label{lemma 1}`, Eq. `(\ref{bound lambdaB})`):
  `hybridCov_maxEigenvalue_bounds`, `hybridCov_minEigenvalue_bounds`.
* **§3.2 Lemma 2** (`\label{lemma kappaB}`, Eq. `(\ref{bound kappaB})`): `lowerCondB`, `upperCondB`,
  `hybridCov_cond_bounds`, `tendsto_lowerCondB_atTop`, `tendsto_hybridCov_cond_atTop`.
* **§3.2 Theorem 4** (`\label{thm unpreconditioned main}`,
  Eq. `(\ref{ineq unpreconditioned main})`): `upperMinEigenvalueB`,
  `unpreconditioned_4dvar_cond_*`, `tendsto_unpreconditioned_4dvar_upper_atTop`.
* **§3.2 Corollary 1** (`\label{coro 2}`, Eq. `(\ref{ineq coro 2})`): `IsRowSelectionOp`,
  `unpreconditioned_3dvar_sparse_obs_cond_{le,ge,bounds}`.

## Formalization notes

* **Rank deficiency (Theorems 3–4)**: Eqs. `(\ref{ineq 2})` and `(\ref{ineq unpreconditioned main})`
  use `λₙ(M) = 0` for `M = H₀ᵀ R₀⁻¹ H₀` (or `Ĥᵀ R̂⁻¹ Ĥ`), which can fail if `p ≥ n` with full
  column rank. We prove unconditional bounds (`*_ge_general`) plus the paper bounds under
  `λₙ(M) = 0`, `p < n`, or `p * (N + 1) < n`.
* **Distinct columns (Corollary 1)**: Eq. `(\ref{ineq coro 2})` uses
  `λ₁(H₀ᵀ R₀⁻¹ H₀) = σ_{R₀}^{-2}`, requiring distinct nonzero columns (`H₀ H₀ᵀ = I_p`,
  `IsRowSelectionOp H₀`, satisfied by `H^{(1)}`, `H^{(2)}`, `H^{(4)}`).
  `unpreconditioned_3dvar_sparse_obs_cond_le` holds for all `[NeZero p] [NeZero n]` without
  `p < n`; `_ge` and `_bounds` assume `p < n`.
-/

public section

namespace Papers.arxiv_2306_11869

open Filter Matrix Topology

section TabeartThreeDVarBounds

/-- Rank-deficiency criterion for `Uᵀ K U` when `U : Matrix (Fin k) (Fin n) ℝ` has `k < n`. -/
theorem minEigenvalue_conjTranspose_mul_mul_eq_zero_of_lt {k n : ℕ} [NeZero n] (hk : k < n)
    {K : Matrix (Fin k) (Fin k) ℝ} (hK : K.PosSemidef) (U : Matrix (Fin k) (Fin n) ℝ) :
    (hK.conjTranspose_mul_mul_same U).isHermitian.minEigenvalue = 0 := by
  refine (hK.conjTranspose_mul_mul_same U).minEigenvalue_eq_zero_of_rank_lt ?_
  calc (Uᴴ * K * U).rank ≤ U.rank := Matrix.rank_mul_le_right _ _
    _ ≤ k := Matrix.rank_le_height U
    _ < Fintype.card (Fin n) := by simpa using hk

/-- Upper bound in Theorem 3 (`\label{thm jemima 1}`, Eq. `(\ref{ineq 2})`, Tabeart et al. 2018):
`κ(B⁻¹ + H₀ᵀ R₀⁻¹ H₀) ≤ (1 + λₙ(B) λ₁(H₀ᵀ R₀⁻¹ H₀)) κ(B)` for SPD `B` and `R₀`. -/
theorem tabeart_3dvar_cond_le {p n : ℕ} [NeZero n] {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (H₀ : Matrix (Fin p) (Fin n) ℝ) {R₀ : Matrix (Fin p) (Fin p) ℝ} (hR₀ : R₀.PosDef) :
    (B⁻¹ + H₀ᵀ * R₀⁻¹ * H₀).l2CondNumber ≤ (1 + hB.isHermitian.minEigenvalue *
      (hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀).isHermitian.maxEigenvalue) *
      B.l2CondNumber :=
  hB.l2CondNumber_inv_add_conjTranspose_mul_mul_le H₀ hR₀

/-- Unconditional lower bound in Theorem 3 without rank assumptions. -/
theorem tabeart_3dvar_cond_ge_general {p n : ℕ} [NeZero n] {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (H₀ : Matrix (Fin p) (Fin n) ℝ)
    {R₀ : Matrix (Fin p) (Fin p) ℝ} (hR₀ : R₀.PosDef) :
    max ((1 + hB.isHermitian.maxEigenvalue *
          (hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀).isHermitian.maxEigenvalue) /
          (B.l2CondNumber * (1 + hB.isHermitian.minEigenvalue *
            (hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀).isHermitian.minEigenvalue)))
        (B.l2CondNumber * (1 + hB.isHermitian.minEigenvalue *
          (hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀).isHermitian.minEigenvalue) /
          (1 + hB.isHermitian.maxEigenvalue *
            (hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀).isHermitian.maxEigenvalue)) ≤
      (B⁻¹ + H₀ᵀ * R₀⁻¹ * H₀).l2CondNumber :=
  hB.l2CondNumber_inv_add_conjTranspose_mul_mul_ge_general H₀ hR₀

/-- Lower bound in Theorem 3 (`\label{thm jemima 1}`, Eq. `(\ref{ineq 2})`) under
`λₙ(H₀ᵀ R₀⁻¹ H₀) = 0`. -/
theorem tabeart_3dvar_cond_ge {p n : ℕ} [NeZero n] {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (H₀ : Matrix (Fin p) (Fin n) ℝ) {R₀ : Matrix (Fin p) (Fin p) ℝ} (hR₀ : R₀.PosDef)
    (hRank : (hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀).isHermitian.minEigenvalue = 0) :
    max ((1 + hB.isHermitian.maxEigenvalue *
          (hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀).isHermitian.maxEigenvalue) /
          B.l2CondNumber)
        (B.l2CondNumber / (1 + hB.isHermitian.maxEigenvalue *
          (hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀).isHermitian.maxEigenvalue)) ≤
      (B⁻¹ + H₀ᵀ * R₀⁻¹ * H₀).l2CondNumber :=
  hB.l2CondNumber_inv_add_conjTranspose_mul_mul_ge H₀ hR₀ hRank

/-- Specialization of `tabeart_3dvar_cond_ge` when `p < n`, ensuring `λₙ(H₀ᵀ R₀⁻¹ H₀) = 0`. -/
theorem tabeart_3dvar_cond_ge_of_obs_lt_state {p n : ℕ} [NeZero n] (hp : p < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) (H₀ : Matrix (Fin p) (Fin n) ℝ)
    {R₀ : Matrix (Fin p) (Fin p) ℝ} (hR₀ : R₀.PosDef) :
    max ((1 + hB.isHermitian.maxEigenvalue *
          (hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀).isHermitian.maxEigenvalue) /
          B.l2CondNumber)
        (B.l2CondNumber / (1 + hB.isHermitian.maxEigenvalue *
          (hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀).isHermitian.maxEigenvalue)) ≤
      (B⁻¹ + H₀ᵀ * R₀⁻¹ * H₀).l2CondNumber :=
  tabeart_3dvar_cond_ge hB H₀ hR₀
    (minEigenvalue_conjTranspose_mul_mul_eq_zero_of_lt hp hR₀.inv.posSemidef H₀)

end TabeartThreeDVarBounds

private lemma maxEigenvalue_congr {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by subst h; rfl

section HybridBackgroundBounds

private lemma hybridCov_weyl_terms {n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.IsHermitian) (hPf : Pf.PosSemidef) (hPf_rank : Pf.rank < n)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    let hA₁ := hB₀.smul (star_trivial (1 - β)); let hA₂ := hPf.isHermitian.smul (star_trivial β)
    hA₁.maxEigenvalue = (1 - β) * hB₀.maxEigenvalue ∧
    hA₁.minEigenvalue = (1 - β) * hB₀.minEigenvalue ∧
    hA₂.maxEigenvalue = β * hPf.isHermitian.maxEigenvalue ∧ hA₂.minEigenvalue = 0 := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁
  refine ⟨maxEigenvalue_smul_of_nonneg hB₀ h1β _, minEigenvalue_smul_of_nonneg hB₀ h1β _,
    maxEigenvalue_smul_of_nonneg hPf.isHermitian hβ₀ _, ?_⟩
  rw [minEigenvalue_smul_of_nonneg hPf.isHermitian hβ₀ _,
    hPf.minEigenvalue_eq_zero_of_rank_lt (by simpa using hPf_rank), mul_zero]

/-- Lemma 1 (`\label{lemma 1}`, Eq. `(\ref{bound lambdaB})`): largest eigenvalue bounds for `B`. -/
theorem hybridCov_maxEigenvalue_bounds {n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.IsHermitian) (hPf : Pf.PosSemidef) (hPf_rank : Pf.rank < n)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    max ((1 - β) * hB₀.maxEigenvalue)
        (β * hPf.isHermitian.maxEigenvalue + (1 - β) * hB₀.minEigenvalue) ≤
      (hybridCov_isHermitian hB₀ hPf.isHermitian β).maxEigenvalue ∧
    (hybridCov_isHermitian hB₀ hPf.isHermitian β).maxEigenvalue ≤
      (1 - β) * hB₀.maxEigenvalue + β * hPf.isHermitian.maxEigenvalue := by
  obtain ⟨hmax₁, hmin₁, hmax₂, hmin₂⟩ := hybridCov_weyl_terms hB₀ hPf hPf_rank hβ₀ hβ₁
  have hlo := weyl_le_maxEigenvalue (hB₀.smul (star_trivial (1 - β)))
    (hPf.isHermitian.smul (star_trivial β))
  have hhi := weyl_maxEigenvalue_le (hB₀.smul (star_trivial (1 - β)))
    (hPf.isHermitian.smul (star_trivial β))
  rw [← maxEigenvalue_congr (hybridCov_def B₀ Pf β)
    (hybridCov_isHermitian hB₀ hPf.isHermitian β) _] at hlo hhi
  rw [hmax₁, hmin₁, hmax₂, hmin₂, add_zero, add_comm ((1 - β) * hB₀.minEigenvalue)] at hlo
  rw [hmax₁, hmax₂] at hhi; exact ⟨hlo, hhi⟩

/-- Lemma 1 (`\label{lemma 1}`, Eq. `(\ref{bound lambdaB})`): smallest eigenvalue bounds for `B`. -/
theorem hybridCov_minEigenvalue_bounds {n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.IsHermitian) (hPf : Pf.PosSemidef) (hPf_rank : Pf.rank < n)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    (1 - β) * hB₀.minEigenvalue ≤ (hybridCov_isHermitian hB₀ hPf.isHermitian β).minEigenvalue ∧
    (hybridCov_isHermitian hB₀ hPf.isHermitian β).minEigenvalue ≤ min ((1 - β) * hB₀.maxEigenvalue)
      (β * hPf.isHermitian.maxEigenvalue + (1 - β) * hB₀.minEigenvalue) := by
  obtain ⟨hmax₁, hmin₁, hmax₂, hmin₂⟩ := hybridCov_weyl_terms hB₀ hPf hPf_rank hβ₀ hβ₁
  have hlo := weyl_minEigenvalue_ge (hB₀.smul (star_trivial (1 - β)))
    (hPf.isHermitian.smul (star_trivial β))
  have hhi := weyl_le_minEigenvalue (hB₀.smul (star_trivial (1 - β)))
    (hPf.isHermitian.smul (star_trivial β))
  rw [← Matrix.IsHermitian.minEigenvalue_congr (hybridCov_def B₀ Pf β)
    (hybridCov_isHermitian hB₀ hPf.isHermitian β) _] at hlo hhi
  rw [hmin₁, hmin₂, add_zero] at hlo
  rw [hmax₁, hmin₁, hmax₂, hmin₂, add_zero, min_comm,
    add_comm ((1 - β) * hB₀.minEigenvalue)] at hhi; exact ⟨hlo, hhi⟩

/-- Lower bound `γ_{κ(B)}` on `κ(B)` for `B = (1 - β) B₀ + β P_f`. -/
noncomputable def lowerCondB {n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) (β : ℝ) : ℝ :=
  let t := B₀.l2CondNumber⁻¹ +
    (β * hPf.isHermitian.maxEigenvalue) / ((1 - β) * hB₀.isHermitian.maxEigenvalue)
  max t t⁻¹

/-- Unfolding lemma for `lowerCondB`. -/
theorem lowerCondB_def {n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) (β : ℝ) :
    lowerCondB hB₀ hPf β = max (B₀.l2CondNumber⁻¹ + (β * hPf.isHermitian.maxEigenvalue) /
      ((1 - β) * hB₀.isHermitian.maxEigenvalue)) ((B₀.l2CondNumber⁻¹ +
      (β * hPf.isHermitian.maxEigenvalue) / ((1 - β) * hB₀.isHermitian.maxEigenvalue))⁻¹) := by rfl

/-- Upper bound `Γ_{κ(B)}` on `κ(B)` for `B = (1 - β) B₀ + β P_f`. -/
noncomputable def upperCondB {n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) (β : ℝ) : ℝ :=
  B₀.l2CondNumber *
    (1 + (β * hPf.isHermitian.maxEigenvalue) / ((1 - β) * hB₀.isHermitian.maxEigenvalue))

/-- Unfolding lemma for `upperCondB`. -/
theorem upperCondB_def {n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) (β : ℝ) :
    upperCondB hB₀ hPf β = B₀.l2CondNumber * (1 + (β * hPf.isHermitian.maxEigenvalue) /
      ((1 - β) * hB₀.isHermitian.maxEigenvalue)) := by rfl

private lemma hybridCov_ratio_nonneg {n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    0 ≤ (β * hPf.isHermitian.maxEigenvalue) / ((1 - β) * hB₀.isHermitian.maxEigenvalue) :=
  div_nonneg (mul_nonneg hβ₀ (maxEigenvalue_nonneg hPf))
    (mul_nonneg (sub_nonneg.mpr hβ₁.le) (maxEigenvalue_pos hB₀).le)

/-- Strict positivity of `lowerCondB` for `0 ≤ β < 1`. -/
theorem lowerCondB_pos {n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    0 < lowerCondB hB₀ hPf β :=
  (lowerCondB_def hB₀ hPf β).symm ▸ lt_of_lt_of_le (add_pos_of_pos_of_nonneg
    (inv_pos.mpr (condNumber_pos hB₀)) (hybridCov_ratio_nonneg hB₀ hPf hβ₀ hβ₁)) (le_max_left _ _)

/-- Strict positivity of `upperCondB` for `0 ≤ β < 1`. -/
theorem upperCondB_pos {n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    0 < upperCondB hB₀ hPf β :=
  (upperCondB_def hB₀ hPf β).symm ▸ mul_pos (condNumber_pos hB₀)
    (add_pos_of_pos_of_nonneg zero_lt_one (hybridCov_ratio_nonneg hB₀ hPf hβ₀ hβ₁))

/-- Monotonicity between `lowerCondB` and `upperCondB` for `0 ≤ β < 1`: `γ_{κ(B)} ≤ Γ_{κ(B)}`. -/
theorem lowerCondB_le_upperCondB {n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    lowerCondB hB₀ hPf β ≤ upperCondB hB₀ hPf β := by
  let r := (β * hPf.isHermitian.maxEigenvalue) / ((1 - β) * hB₀.isHermitian.maxEigenvalue)
  have hr : 0 ≤ r := hybridCov_ratio_nonneg hB₀ hPf hβ₀ hβ₁
  have hκ₁ := hB₀.one_le_l2CondNumber; have hκ_pos := lt_of_lt_of_le zero_lt_one hκ₁
  rw [lowerCondB_def, upperCondB_def]
  refine max_le (le_trans (by simpa using add_le_add_left (inv_le_one_of_one_le₀ hκ₁) r)
    (mul_le_mul_of_nonneg_right hκ₁ (add_nonneg zero_le_one hr))) ?_
  exact le_trans (by simpa using inv_anti₀ (inv_pos.mpr hκ_pos) (le_add_of_nonneg_right hr))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr) hκ_pos.le)

/-- Lemma 2 (`\label{lemma kappaB}`, Eq. `(\ref{bound kappaB})`): two-sided condition number bounds
for `B = (1 - β) B₀ + β P_f` when `Pf.rank < n` and `0 ≤ β < 1`. -/
theorem hybridCov_cond_bounds {n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) (hPf_rank : Pf.rank < n)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    lowerCondB hB₀ hPf β ≤ (hybridCov B₀ Pf β).l2CondNumber ∧
    (hybridCov B₀ Pf β).l2CondNumber ≤ upperCondB hB₀ hPf β := by
  let hB := hybridCov_posDef hB₀ hPf hβ₀ hβ₁
  obtain ⟨hmax_ge, hmax_le⟩ :=
    hybridCov_maxEigenvalue_bounds hB₀.isHermitian hPf hPf_rank hβ₀ hβ₁.le
  obtain ⟨hmin_ge, hmin_le⟩ :=
    hybridCov_minEigenvalue_bounds hB₀.isHermitian hPf hPf_rank hβ₀ hβ₁.le
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hB₀_max := maxEigenvalue_pos hB₀; have hB₀_min := minEigenvalue_pos hB₀
  have hB_min := minEigenvalue_pos hB; have hB_max_nn := (maxEigenvalue_pos hB).le
  have h_sum_eq : B₀.l2CondNumber⁻¹ + (β * hPf.isHermitian.maxEigenvalue) /
      ((1 - β) * hB₀.isHermitian.maxEigenvalue) = (β * hPf.isHermitian.maxEigenvalue +
      (1 - β) * hB₀.isHermitian.minEigenvalue) / ((1 - β) * hB₀.isHermitian.maxEigenvalue) := by
    rw [hB₀.l2CondNumber_eq_div_eigenvalues]; field_simp [h1β.ne', hB₀_max.ne', hB₀_min.ne']; ring
  rw [lowerCondB_def, upperCondB_def, hB.l2CondNumber_eq_div_eigenvalues]
  refine ⟨max_le ?_ ?_, ?_⟩
  · rw [h_sum_eq]; exact div_le_div₀ hB_max_nn (le_trans (le_max_right _ _) hmax_ge) hB_min
      (le_trans hmin_le (min_le_left _ _))
  · rw [h_sum_eq, inv_div]; exact div_le_div₀ hB_max_nn (le_trans (le_max_left _ _) hmax_ge)
      hB_min (le_trans hmin_le (min_le_right _ _))
  · refine (div_le_div₀ (add_nonneg (mul_nonneg h1β.le hB₀_max.le)
      (mul_nonneg hβ₀ (maxEigenvalue_nonneg hPf))) hmax_le (mul_pos h1β hB₀_min) hmin_ge).trans_eq
      ?_
    rw [hB₀.l2CondNumber_eq_div_eigenvalues]; field_simp [h1β.ne', hB₀_max.ne', hB₀_min.ne']

/-- Divergence of `γ_{κ(B)}` to `+∞` as `β → 1⁻` whenever `λ₁(P_f) > 0`. -/
theorem tendsto_lowerCondB_atTop {n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) (hPf_pos : 0 < hPf.isHermitian.maxEigenvalue) :
    Tendsto (fun β : ℝ ↦ lowerCondB hB₀ hPf β) (nhdsWithin 1 (Set.Iio 1)) atTop := by
  have h1β : Tendsto (fun β : ℝ ↦ 1 - β) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub
      tendsto_id : Tendsto _ (nhds (1 : ℝ)) _).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with β hβ using sub_pos.mpr hβ⟩
  have hadd := tendsto_atTop_add_const_left (nhdsWithin 1 (Set.Iio 1)) B₀.l2CondNumber⁻¹
    (Filter.Tendsto.const_mul_atTop (div_pos hPf_pos (maxEigenvalue_pos hB₀))
      (Filter.Tendsto.pos_mul_atTop zero_lt_one (tendsto_id.mono_left nhdsWithin_le_nhds)
        (tendsto_inv_nhdsGT_zero.comp h1β)))
  refine tendsto_atTop_mono (fun β ↦ (lowerCondB_def hB₀ hPf β).symm ▸ le_max_left _ _)
    (hadd.congr fun β ↦ by simp only [Function.comp_apply, id_eq, div_eq_mul_inv, mul_inv]; ring)

private lemma ioo_mem_nhdsWithin_Iio_one : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin 1 (Set.Iio 1) :=
  (Set.Ioi_inter_Iio (a := (0 : ℝ)) (b := 1)) ▸
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin

/-- Divergence of `κ(B)` to `+∞` as `β → 1⁻` when `Pf.rank < n` and `λ₁(P_f) > 0`. -/
theorem tendsto_hybridCov_cond_atTop {n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) (hPf_rank : Pf.rank < n)
    (hPf_pos : 0 < hPf.isHermitian.maxEigenvalue) :
    Tendsto (fun β : ℝ ↦ (hybridCov B₀ Pf β).l2CondNumber)
      (nhdsWithin 1 (Set.Iio 1)) atTop := by
  refine tendsto_atTop_mono' (nhdsWithin 1 (Set.Iio 1)) ?_
    (tendsto_lowerCondB_atTop hB₀ hPf hPf_pos)
  filter_upwards [ioo_mem_nhdsWithin_Iio_one] with β hβ
  exact (hybridCov_cond_bounds hB₀ hPf hPf_rank hβ.1.le hβ.2).1

end HybridBackgroundBounds

section UnpreconditionedFourDVarBounds

/-- Upper bound `Γ_{λₙ(B)}` on `λₙ(B)`. -/
noncomputable def upperMinEigenvalueB {n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) (β : ℝ) : ℝ :=
  min ((1 - β) * hB₀.isHermitian.minEigenvalue + β * hPf.isHermitian.maxEigenvalue)
    ((1 - β) * hB₀.isHermitian.maxEigenvalue)

/-- Unfolding lemma for `upperMinEigenvalueB`. -/
theorem upperMinEigenvalueB_def {n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) (β : ℝ) :
    upperMinEigenvalueB hB₀ hPf β =
      min ((1 - β) * hB₀.isHermitian.minEigenvalue + β * hPf.isHermitian.maxEigenvalue)
        ((1 - β) * hB₀.isHermitian.maxEigenvalue) := by rfl

/-- Upper bound in Theorem 4 (`\label{thm unpreconditioned main}`,
Eq. `(\ref{ineq unpreconditioned main})`) for unpreconditioned Hybrid 4D-Var `S_{4D}`. -/
theorem unpreconditioned_4dvar_cond_le {N p n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) (hPf_rank : Pf.rank < n)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M0 : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef) :
    (hessian4D B₀ Pf β H M0 R).l2CondNumber ≤ upperCondB hB₀ hPf β +
      ((1 - β) * hB₀.isHermitian.maxEigenvalue + β * hPf.isHermitian.maxEigenvalue) *
        (obsGramian_posSemidef H M0 hR).isHermitian.maxEigenvalue := by
  let hB := hybridCov_posDef hB₀ hPf hβ₀ hβ₁; let hK := obsGramian_posSemidef H M0 hR
  have h_eq : (1 + hB.isHermitian.minEigenvalue * hK.isHermitian.maxEigenvalue) *
      (hybridCov B₀ Pf β).l2CondNumber = (hybridCov B₀ Pf β).l2CondNumber +
      hB.isHermitian.maxEigenvalue * hK.isHermitian.maxEigenvalue := by
    rw [hB.l2CondNumber_eq_div_eigenvalues]; field_simp [(minEigenvalue_pos hB).ne']
  exact ((hB.l2CondNumber_inv_add_conjTranspose_mul_mul_le (stackedObsOp H M0)
    (blockDiagObsCov_posDef hR)).trans_eq h_eq).trans (add_le_add
    (hybridCov_cond_bounds hB₀ hPf hPf_rank hβ₀ hβ₁).2 (mul_le_mul_of_nonneg_right
      (hybridCov_maxEigenvalue_bounds hB₀.isHermitian hPf hPf_rank hβ₀ hβ₁.le).2
      (maxEigenvalue_nonneg hK)))

/-- Unconditional lower bound in Theorem 4 without assuming
`λₙ(Ĥᵀ R̂⁻¹ Ĥ) = 0`. -/
theorem unpreconditioned_4dvar_cond_ge_general {N p n : ℕ} [NeZero n]
    {B₀ Pf : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef)
    (hPf_rank : Pf.rank < n) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ) (M0 : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef) :
    max ((1 / upperCondB hB₀ hPf β + (1 - β) * hB₀.isHermitian.minEigenvalue *
            (obsGramian_posSemidef H M0 hR).isHermitian.maxEigenvalue) /
          (1 + upperMinEigenvalueB hB₀ hPf β *
            (obsGramian_posSemidef H M0 hR).isHermitian.minEigenvalue))
        (max ((1 + (1 - β) * hB₀.isHermitian.minEigenvalue *
              (obsGramian_posSemidef H M0 hR).isHermitian.minEigenvalue) /
            (1 / lowerCondB hB₀ hPf β + upperMinEigenvalueB hB₀ hPf β *
              (obsGramian_posSemidef H M0 hR).isHermitian.maxEigenvalue)) 1) ≤
      (hessian4D B₀ Pf β H M0 R).l2CondNumber := by
  let hB := hybridCov_posDef hB₀ hPf hβ₀ hβ₁
  let hK := (blockDiagObsCov_posDef hR).inv.posSemidef.conjTranspose_mul_mul_same
    (stackedObsOp H M0)
  have hB_min_pos := minEigenvalue_pos hB; have hB_max_pos := maxEigenvalue_pos hB
  have hK_max_nn := maxEigenvalue_nonneg hK; have hK_min_nn := minEigenvalue_nonneg hK
  have h_tab := hB.l2CondNumber_inv_add_conjTranspose_mul_mul_ge_general
    (stackedObsOp H M0) (blockDiagObsCov_posDef hR)
  obtain ⟨hB_min_ge, hB_min_le⟩ :=
    hybridCov_minEigenvalue_bounds hB₀.isHermitian hPf hPf_rank hβ₀ hβ₁.le
  obtain ⟨hB_cond_ge, hB_cond_le⟩ := hybridCov_cond_bounds hB₀ hPf hPf_rank hβ₀ hβ₁
  have hB_min_le_upper : hB.isHermitian.minEigenvalue ≤ upperMinEigenvalueB hB₀ hPf β := by
    rwa [upperMinEigenvalueB_def, min_comm, add_comm ((1 - β) * hB₀.isHermitian.minEigenvalue)]
  have h_quot : (1 + hB.isHermitian.maxEigenvalue * hK.isHermitian.maxEigenvalue) /
      (hybridCov B₀ Pf β).l2CondNumber = (hybridCov B₀ Pf β).l2CondNumber⁻¹ +
        hB.isHermitian.minEigenvalue * hK.isHermitian.maxEigenvalue := by
    rw [hB.l2CondNumber_eq_div_eigenvalues]; field_simp [hB_max_pos.ne', hB_min_pos.ne']
  refine max_le ?_ (max_le ?_ (hessian4D_posDef hB₀ hPf hβ₀ hβ₁ H M0 hR).one_le_l2CondNumber)
  · refine le_trans ?_ ((le_max_left _ _).trans h_tab); rw [div_mul_eq_div_div, h_quot]
    exact div_le_div₀
      (add_nonneg (inv_nonneg.mpr (condNumber_pos hB).le) (mul_nonneg hB_min_pos.le hK_max_nn))
      (add_le_add (by rw [one_div]; exact inv_anti₀ (condNumber_pos hB) hB_cond_le)
        (mul_le_mul_of_nonneg_right hB_min_ge hK_max_nn))
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hB_min_pos.le hK_min_nn))
      (add_le_add_right (mul_le_mul_of_nonneg_right hB_min_le_upper hK_min_nn) 1)
  · refine le_trans ?_ ((le_max_right _ _).trans h_tab)
    rw [show (hybridCov B₀ Pf β).l2CondNumber * (1 + hB.isHermitian.minEigenvalue *
        hK.isHermitian.minEigenvalue) / (1 + hB.isHermitian.maxEigenvalue *
        hK.isHermitian.maxEigenvalue) = (1 + hB.isHermitian.minEigenvalue *
        hK.isHermitian.minEigenvalue) / ((1 + hB.isHermitian.maxEigenvalue *
        hK.isHermitian.maxEigenvalue) / (hybridCov B₀ Pf β).l2CondNumber) from by
        rw [div_div_eq_mul_div, mul_comm], h_quot]
    exact div_le_div₀ (add_nonneg zero_le_one (mul_nonneg hB_min_pos.le hK_min_nn))
      (add_le_add_right (mul_le_mul_of_nonneg_right hB_min_ge hK_min_nn) 1)
      (add_pos_of_pos_of_nonneg (inv_pos.mpr (condNumber_pos hB))
        (mul_nonneg hB_min_pos.le hK_max_nn))
      (add_le_add (by rw [one_div]; exact inv_anti₀ (lowerCondB_pos hB₀ hPf hβ₀ hβ₁) hB_cond_ge)
        (mul_le_mul_of_nonneg_right hB_min_le_upper hK_max_nn))

/-- Lower bound in Theorem 4 (`\label{thm unpreconditioned main}`,
Eq. `(\ref{ineq unpreconditioned main})`) under `Pf.rank < n` and `λₙ(Ĥᵀ R̂⁻¹ Ĥ) = 0`. -/
theorem unpreconditioned_4dvar_cond_ge {N p n : ℕ} [NeZero n] {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) (hPf_rank : Pf.rank < n)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M0 : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef)
    (hRank : (obsGramian_posSemidef H M0 hR).isHermitian.minEigenvalue = 0) :
    max (1 / upperCondB hB₀ hPf β + (1 - β) * hB₀.isHermitian.minEigenvalue *
          (obsGramian_posSemidef H M0 hR).isHermitian.maxEigenvalue)
        (max ((1 / lowerCondB hB₀ hPf β + upperMinEigenvalueB hB₀ hPf β *
          (obsGramian_posSemidef H M0 hR).isHermitian.maxEigenvalue)⁻¹) 1) ≤
      (hessian4D B₀ Pf β H M0 R).l2CondNumber := by
  simpa only [hRank, mul_zero, add_zero, div_one, one_div] using
    unpreconditioned_4dvar_cond_ge_general hB₀ hPf hPf_rank hβ₀ hβ₁ H M0 hR

/-- Specialization of `unpreconditioned_4dvar_cond_ge` when `p * (N + 1) < n`. -/
theorem unpreconditioned_4dvar_cond_ge_of_obs_lt_state {N p n : ℕ} [NeZero n]
    (hp : p * (N + 1) < n) {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) (hPf_rank : Pf.rank < n)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M0 : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef) :
    max (1 / upperCondB hB₀ hPf β + (1 - β) * hB₀.isHermitian.minEigenvalue *
          (obsGramian_posSemidef H M0 hR).isHermitian.maxEigenvalue)
        (max ((1 / lowerCondB hB₀ hPf β + upperMinEigenvalueB hB₀ hPf β *
          (obsGramian_posSemidef H M0 hR).isHermitian.maxEigenvalue)⁻¹) 1) ≤
      (hessian4D B₀ Pf β H M0 R).l2CondNumber := by
  refine unpreconditioned_4dvar_cond_ge hB₀ hPf hPf_rank hβ₀ hβ₁ H M0 hR
    ((obsGramian_posSemidef H M0 hR).minEigenvalue_eq_zero_of_rank_lt (lt_of_le_of_lt
      ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _))
      (by simpa [Nat.mul_comm] using hp)))

/-- Divergence of the unpreconditioned Hybrid 4D-Var upper bound in Theorem 4 to `+∞` as
`β → 1⁻` whenever `λ₁(P_f) > 0`. -/
theorem tendsto_unpreconditioned_4dvar_upper_atTop {N p n : ℕ} [NeZero n]
    {B₀ Pf : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef)
    (hPf_pos : 0 < hPf.isHermitian.maxEigenvalue) (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M0 : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef) :
    Tendsto (fun β : ℝ ↦ upperCondB hB₀ hPf β +
        ((1 - β) * hB₀.isHermitian.maxEigenvalue + β * hPf.isHermitian.maxEigenvalue) *
          (obsGramian_posSemidef H M0 hR).isHermitian.maxEigenvalue)
      (nhdsWithin 1 (Set.Iio 1)) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_lowerCondB_atTop hB₀ hPf hPf_pos)
  filter_upwards [ioo_mem_nhdsWithin_Iio_one] with β hβ
  exact le_add_of_le_of_nonneg (lowerCondB_le_upperCondB hB₀ hPf hβ.1.le hβ.2)
    (mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hβ.2.le) (maxEigenvalue_pos hB₀).le)
      (mul_nonneg hβ.1.le hPf_pos.le)) (maxEigenvalue_nonneg (obsGramian_posSemidef H M0 hR)))

end UnpreconditionedFourDVarBounds

section SparseThreeDVarCorollary

/-- A row-selection observation operator `H₀ ∈ ℝ^{p × n}`, in which each row
selects a distinct state coordinate with unit weight via an injective map `idx : Fin p → Fin n`. -/
@[expose] def IsRowSelectionOp {p n : ℕ} (H₀ : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  ∃ idx : Fin p → Fin n, Function.Injective idx ∧
    H₀ = Matrix.of fun i j ↦ if j = idx i then 1 else 0

/-- A row-selection observation operator has orthonormal rows: `H₀ * H₀ᵀ = I_p`. -/
theorem IsRowSelectionOp.mul_transpose_eq_one {p n : ℕ} {H₀ : Matrix (Fin p) (Fin n) ℝ}
    (hH₀ : IsRowSelectionOp H₀) : H₀ * H₀ᵀ = 1 := by
  obtain ⟨idx, hidx, rfl⟩ := hH₀; ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  exact (Finset.sum_eq_single (idx i) (fun j _ hj ↦ by simp [hj])
    (fun hi ↦ absurd (Finset.mem_univ _) hi)).trans (by simp [hidx.eq_iff])

/-- For a row-selection operator `H₀` (`[NeZero p] [NeZero n]`) and isotropic observation error
covariance `R₀ = σ_{R₀}² I_p` (`σ_{R₀} ≠ 0`), `λ₁(H₀ᵀ R₀⁻¹ H₀) = (σ_{R₀}²)⁻¹`. -/
theorem IsRowSelectionOp.maxEigenvalue_transpose_mul_inv_mul {p n : ℕ} [NeZero p] [NeZero n]
    {H₀ : Matrix (Fin p) (Fin n) ℝ} (hH₀ : IsRowSelectionOp H₀)
    {σR : ℝ} (hσ : σR ≠ 0) {R₀ : Matrix (Fin p) (Fin p) ℝ}
    (hR₀_eq : R₀ = (σR ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) (hR₀ : R₀.PosDef) :
    (hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀).isHermitian.maxEigenvalue = (σR ^ 2)⁻¹ := by
  have hR₀_inv : R₀⁻¹ = (σR ^ 2)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := Matrix.inv_eq_right_inv
    (by rw [hR₀_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hσ), one_smul])
  have hmat : H₀ᴴ * R₀⁻¹ * H₀ = (σR ^ 2)⁻¹ • (H₀ᴴ * H₀) := by
    rw [hR₀_inv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have h1 : (1 : Matrix (Fin p) (Fin p) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hH1_eig : (h1.conjTranspose_mul_mul_same H₀).isHermitian.maxEigenvalue =
      (Matrix.posSemidef_conjTranspose_mul_self H₀).isHermitian.maxEigenvalue :=
    maxEigenvalue_congr (by rw [Matrix.mul_one]) _ _
  have hHH_max : (Matrix.posSemidef_self_mul_conjTranspose H₀).isHermitian.maxEigenvalue = 1 :=
    (maxEigenvalue_congr (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH₀.mul_transpose_eq_one) _ Matrix.isHermitian_one).trans Matrix.IsHermitian.maxEigenvalue_one
  have hle := h1.maxEigenvalue_conjTranspose_mul_mul_le H₀
  have hge := (le_max_left _ _).trans (h1.maxEigenvalue_conjTranspose_mul_mul_ge H₀)
  rw [hH1_eig, hHH_max, maxEigenvalue_congr rfl h1.isHermitian Matrix.isHermitian_one,
    Matrix.IsHermitian.maxEigenvalue_one, mul_one] at hle
  rw [hH1_eig, hHH_max, Matrix.IsHermitian.minEigenvalue_congr rfl h1.isHermitian
    Matrix.isHermitian_one, Matrix.IsHermitian.minEigenvalue_one, one_mul] at hge
  rw [maxEigenvalue_congr hmat _ ((Matrix.posSemidef_conjTranspose_mul_self H₀).isHermitian.smul
      (star_trivial (σR ^ 2)⁻¹)),
    maxEigenvalue_smul_of_nonneg (Matrix.posSemidef_conjTranspose_mul_self H₀).isHermitian
      (inv_nonneg.mpr (sq_nonneg σR)) _, le_antisymm hle hge, mul_one]

private lemma sparse3DVar_obsGramian_maxEigenvalue {p n : ℕ} [NeZero p] [NeZero n]
    {H₀ : Matrix (Fin p) (Fin n) ℝ} (hH₀ : IsRowSelectionOp H₀) {σR : ℝ} (hσ : σR ≠ 0)
    {R₀ : Matrix (Fin p) (Fin p) ℝ} (hR₀_eq : R₀ = (σR ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))
    (hR₀ : R₀.PosDef) : (obsGramian_posSemidef (fun _ : Fin 1 ↦ H₀) (fun _ : Fin 1 ↦ 1)
      (fun _ ↦ hR₀)).isHermitian.maxEigenvalue = (σR ^ 2)⁻¹ := by
  have hmat : (stackedObsOp (fun _ : Fin 1 ↦ H₀) (fun _ : Fin 1 ↦ 1))ᵀ *
      (blockDiagObsCov (fun _ : Fin 1 ↦ R₀))⁻¹ *
      stackedObsOp (fun _ : Fin 1 ↦ H₀) (fun _ : Fin 1 ↦ 1) = H₀ᴴ * R₀⁻¹ * H₀ := by
    rw [stackedObsOp_transpose_mul_inv_mul _ _ (fun _ ↦ hR₀), Fin.sum_univ_one, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (maxEigenvalue_congr hmat _ _).trans (hH₀.maxEigenvalue_transpose_mul_inv_mul hσ hR₀_eq hR₀)

/-- Upper bound in Corollary 1 (`\label{coro 2}`, Eq. `(\ref{ineq coro 2})`): holds for all
`[NeZero p] [NeZero n]` and `IsRowSelectionOp H₀` without requiring `p < n`. -/
theorem unpreconditioned_3dvar_sparse_obs_cond_le {p n : ℕ} [NeZero p] [NeZero n]
    {B₀ Pf : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef)
    (hPf_rank : Pf.rank < n) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {H₀ : Matrix (Fin p) (Fin n) ℝ} (hH₀ : IsRowSelectionOp H₀) {σR : ℝ} (hσ : σR ≠ 0)
    {R₀ : Matrix (Fin p) (Fin p) ℝ} (hR₀_eq : R₀ = (σR ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))
    (hR₀ : R₀.PosDef) : (hessian3D B₀ Pf β H₀ R₀).l2CondNumber ≤ upperCondB hB₀ hPf β +
      ((1 - β) * hB₀.isHermitian.maxEigenvalue + β * hPf.isHermitian.maxEigenvalue) / σR ^ 2 := by
  have hle := unpreconditioned_4dvar_cond_le hB₀ hPf hPf_rank hβ₀ hβ₁
    (fun _ : Fin 1 ↦ H₀) (fun _ : Fin 1 ↦ 1) (fun _ ↦ hR₀)
  rwa [hessian4D_zero_eq_hessian3D B₀ Pf β _ _ rfl hR₀,
    sparse3DVar_obsGramian_maxEigenvalue hH₀ hσ hR₀_eq hR₀, ← div_eq_mul_inv] at hle

/-- Lower bound in Corollary 1 (`\label{coro 2}`, Eq. `(\ref{ineq coro 2})`) under `p < n`. -/
theorem unpreconditioned_3dvar_sparse_obs_cond_ge {p n : ℕ} [NeZero p] [NeZero n]
    (hp_lt : p < n) {B₀ Pf : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef)
    (hPf_rank : Pf.rank < n) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {H₀ : Matrix (Fin p) (Fin n) ℝ} (hH₀ : IsRowSelectionOp H₀) {σR : ℝ} (hσ : σR ≠ 0)
    {R₀ : Matrix (Fin p) (Fin p) ℝ} (hR₀_eq : R₀ = (σR ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))
    (hR₀ : R₀.PosDef) :
    max (1 / upperCondB hB₀ hPf β + ((1 - β) * hB₀.isHermitian.minEigenvalue) / σR ^ 2)
        ((1 / lowerCondB hB₀ hPf β + upperMinEigenvalueB hB₀ hPf β / σR ^ 2)⁻¹) ≤
      (hessian3D B₀ Pf β H₀ R₀).l2CondNumber := by
  have hge := unpreconditioned_4dvar_cond_ge_of_obs_lt_state (by simpa using hp_lt)
    hB₀ hPf hPf_rank hβ₀ hβ₁ (fun _ : Fin 1 ↦ H₀) (fun _ : Fin 1 ↦ 1) (fun _ ↦ hR₀)
  rw [hessian4D_zero_eq_hessian3D B₀ Pf β _ _ rfl hR₀,
    sparse3DVar_obsGramian_maxEigenvalue hH₀ hσ hR₀_eq hR₀] at hge
  simp only [← div_eq_mul_inv] at hge
  exact le_trans (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hge

/-- Corollary 1 (`\label{coro 2}`, Eq. `(\ref{ineq coro 2})`): two-sided bounds for Hybrid 3D-Var
`S_{3D} = ((1 - β) B₀ + β P_f)⁻¹ + H₀ᵀ R₀⁻¹ H₀` under `p < n`, independent of `p`. -/
theorem unpreconditioned_3dvar_sparse_obs_cond_bounds {p n : ℕ} [NeZero p] [NeZero n]
    (hp_lt : p < n) {B₀ Pf : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef)
    (hPf_rank : Pf.rank < n) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {H₀ : Matrix (Fin p) (Fin n) ℝ} (hH₀ : IsRowSelectionOp H₀) {σR : ℝ} (hσ : σR ≠ 0)
    {R₀ : Matrix (Fin p) (Fin p) ℝ} (hR₀_eq : R₀ = (σR ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))
    (hR₀ : R₀.PosDef) :
    max (1 / upperCondB hB₀ hPf β + ((1 - β) * hB₀.isHermitian.minEigenvalue) / σR ^ 2)
        ((1 / lowerCondB hB₀ hPf β + upperMinEigenvalueB hB₀ hPf β / σR ^ 2)⁻¹) ≤
      (hessian3D B₀ Pf β H₀ R₀).l2CondNumber ∧
    (hessian3D B₀ Pf β H₀ R₀).l2CondNumber ≤ upperCondB hB₀ hPf β +
      ((1 - β) * hB₀.isHermitian.maxEigenvalue + β * hPf.isHermitian.maxEigenvalue) / σR ^ 2 :=
  ⟨unpreconditioned_3dvar_sparse_obs_cond_ge hp_lt hB₀ hPf hPf_rank hβ₀ hβ₁ hH₀ hσ hR₀_eq hR₀,
    unpreconditioned_3dvar_sparse_obs_cond_le hB₀ hPf hPf_rank hβ₀ hβ₁ hH₀ hσ hR₀_eq hR₀⟩

end SparseThreeDVarCorollary

end Papers.arxiv_2306_11869
