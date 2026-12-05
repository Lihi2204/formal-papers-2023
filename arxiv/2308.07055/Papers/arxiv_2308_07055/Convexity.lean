module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On solutions of an
   ill-posed Stefan problem", arXiv:2308.07055, https://arxiv.org/abs/2308.07055. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07055.Hessian

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Strict Convexity of the Variational Energy and Uniqueness of Self-Similar Solutions

This module formalizes `Theorem 3` and `Theorem 4` from Section 3 of Evgeny Yu. Panov,
*"On solutions of an ill-posed Stefan problem"* (`arXiv:2308.07055`), together with
intended-domain non-vacuity, coercivity-sharpness, and source-erratum witnesses:

1. **Strict convexity condition and `Theorem 3`**:
   `StrictConvexCond`, `splitLatentMinus`, `splitLatentPlus`, `repaired_19_pos`, and
   `strictConvexOn_stefanEnergy`, proved via `Convex.strictConvexOn_of_hessian_pos`.
2. **Existence and uniqueness (`Theorem 4`)**:
   `coercivityCond_of_strictConvexCond`, `eq_of_freeBoundaryEq_of_strictConvexCond`,
   `existsUnique_freeBoundaryEq_of_strictConvexCond`, and
   `existsUnique_classical_selfSimilar_of_strictConvexCond`.
3. **Non-vacuity, sharpness, and `\label{19}` erratum witness**:
   `nonVacuousParams` (`n = 2`, negative Stefan numbers `d = ![-1, -1]`) jointly satisfying
   `StrictConvexCond`, `CoercivityCond`, strict convexity, and unique existence (`Theorem 4`);
   `nonCoerciveParams` proving sublevel unboundedness when `\label{coer1}` fails; and
   `erratum_19_counterexample` refuting the `d_n / 2` formula in alongside
   `repaired_19_pos`.

## Main declarations

* `Papers.arxiv_2308_07055.StrictConvexCond`, `strictConvexOn_stefanEnergy`: `Theorem 3`.
* `Papers.arxiv_2308_07055.splitLatentMinus`, `splitLatentPlus`, `repaired_19_pos`: latent-heat
  split and repaired positivity for.
* `Papers.arxiv_2308_07055.coercivityCond_of_strictConvexCond`,
  `Papers.arxiv_2308_07055.existsUnique_freeBoundaryEq_of_strictConvexCond`,
  `Papers.arxiv_2308_07055.existsUnique_classical_selfSimilar_of_strictConvexCond`: `Theorem 4`.
* `Papers.arxiv_2308_07055.nonVacuousParams_witness`,
  `Papers.arxiv_2308_07055.nonCoerciveParams_unbounded`,
  `Papers.arxiv_2308_07055.erratum_19_counterexample`: non-vacuity, sharpness, and `\label{19}`
  counterexample.

## Source correspondence (`main.tex`, `arXiv:2308.07055`)

* Section 3, `Theorem 3` (`\label{th3}`, repaired `\label{19}`):
  `StrictConvexCond`, `strictConvexOn_stefanEnergy`, `repaired_19_pos`.
* Section 3, `Theorem 4`:
  `coercivityCond_of_strictConvexCond`, `existsUnique_freeBoundaryEq_of_strictConvexCond`,
  `existsUnique_classical_selfSimilar_of_strictConvexCond`.

## Formalization Notes

In `main.tex` line 339, the proof of `Theorem 3`
writes `P_n''(ξ_{0n}) = β_n^- + d_n / 2 > 0` in place of `P_n''(ξ_{0n}) = β_n^- + d_n^- / 2 > 0`.
See `erratum_19_counterexample` and `repaired_19_pos`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_07055

open Filter Set
open scoped InnerProductSpace Topology

/-! ### Strict convexity condition and `Theorem 3` -/

/-- Sufficient strict-convexity condition in 0-based indexing:
`0 ≤ min (κ_{j+1} (u_{j+2} - u_{j+1})) (κ_j (u_{j+1} - u_j)) + 2 d_j` for all `j : Fin n`. -/
def StrictConvexCond {n : ℕ} (P : StefanParams n) : Prop :=
  ∀ j : Fin n,
    0 ≤ min (P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc))
      (P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc)) + 2 * P.d j

@[simp, grind =]
theorem strictConvexCond_iff {n : ℕ} (P : StefanParams n) :
    StrictConvexCond P ↔
      ∀ j : Fin n,
        0 ≤ min (P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc))
          (P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc)) + 2 * P.d j :=
  Iff.rfl

/-- Weight `d_j^- = d_j * β_{j+1}^- / (β_{j+1}^- + β_j^+)` from. -/
def splitLatentMinus {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : ℝ :=
  P.d j * betaMinus P ξ j / (betaMinus P ξ j + betaPlus P ξ j)

/-- Unfolding formula for `splitLatentMinus`. -/
theorem splitLatentMinus_def {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    splitLatentMinus P ξ j = P.d j * betaMinus P ξ j / (betaMinus P ξ j + betaPlus P ξ j) := rfl

/-- Weight `d_j^+ = d_j * β_j^+ / (β_{j+1}^- + β_j^+)` from. -/
def splitLatentPlus {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : ℝ :=
  P.d j * betaPlus P ξ j / (betaMinus P ξ j + betaPlus P ξ j)

/-- Unfolding formula for `splitLatentPlus`. -/
theorem splitLatentPlus_def {n : ℕ} (P : StefanParams n) (ξ : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    splitLatentPlus P ξ j = P.d j * betaPlus P ξ j / (betaMinus P ξ j + betaPlus P ξ j) := rfl

/-- Repaired split inequalities and:
under `StrictConvexCond P`, `d_j^- + d_j^+ = d_j`,
`0 < β_{j+1}^- + d_j^- / 2`, and `0 < β_j^+ + d_j^+ / 2` for every `ξ ∈ Ω` and `j : Fin n`
(in particular `P_0''(ξ_{01}) = β_0^+ + d_1^+ / 2 > 0` and
`P_n''(ξ_{0n}) = β_n^- + d_n^- / 2 > 0`). -/
theorem repaired_19_pos {n : ℕ} (P : StefanParams n) (hsc : StrictConvexCond P)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ stefanDomain n) (j : Fin n) :
    splitLatentMinus P ξ j + splitLatentPlus P ξ j = P.d j ∧
      0 < betaMinus P ξ j + splitLatentMinus P ξ j / 2 ∧
      0 < betaPlus P ξ j + splitLatentPlus P ξ j / 2 := by
  have hbm := betaMinus_pos P hξ j
  have hbp := betaPlus_pos P hξ j
  have hsum_pos : 0 < betaMinus P ξ j + betaPlus P ξ j := add_pos hbm hbp
  have hcor := min_kappa_lt_betaMinus_add_betaPlus P hξ j
  have h18 := hsc j
  have htot : 0 < betaMinus P ξ j + betaPlus P ξ j + P.d j / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [splitLatentMinus_def, splitLatentPlus_def]
    field_simp [hsum_pos.ne']
  · rw [splitLatentMinus_def]
    have hfac : betaMinus P ξ j + P.d j * betaMinus P ξ j / (betaMinus P ξ j + betaPlus P ξ j) / 2 =
        betaMinus P ξ j * (betaMinus P ξ j + betaPlus P ξ j + P.d j / 2) /
          (betaMinus P ξ j + betaPlus P ξ j) := by
      field_simp [hsum_pos.ne']
    rw [hfac]
    positivity
  · rw [splitLatentPlus_def]
    have hfac : betaPlus P ξ j + P.d j * betaPlus P ξ j / (betaMinus P ξ j + betaPlus P ξ j) / 2 =
        betaPlus P ξ j * (betaMinus P ξ j + betaPlus P ξ j + P.d j / 2) /
          (betaMinus P ξ j + betaPlus P ξ j) := by
      field_simp [hsum_pos.ne']
    rw [hfac]
    positivity

/-- **`Theorem 3`**: under `StrictConvexCond P`, `stefanEnergy P` is
strictly convex on `stefanDomain n`. -/
theorem strictConvexOn_stefanEnergy {n : ℕ} (P : StefanParams n) (hsc : StrictConvexCond P) :
    StrictConvexOn ℝ (stefanDomain n) (stefanEnergy P) := by
  refine Convex.strictConvexOn_of_hessian_pos (isOpen_stefanDomain n) (convex_stefanDomain n)
    (contDiffOn_stefanEnergy P (m := 2)) fun ξ hξ v hv ↦ ?_
  rw [fderiv_fderiv_stefanEnergy_diag P hξ v]
  have hne_coord : ∃ j₀ : Fin n, v.ofLp j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (by ext j; exact hall j)
  obtain ⟨j₀, hj₀⟩ := hne_coord
  have hdiag_pos : ∀ j : Fin n, 0 < P.d j / 2 + betaMinus P ξ j + betaPlus P ξ j := fun j ↦ by
    have h18 := hsc j
    have h17 := min_kappa_lt_betaMinus_add_betaPlus P hξ j
    linarith
  have hsum1 : 0 < ∑ j : Fin n, (P.d j / 2 + betaMinus P ξ j + betaPlus P ξ j) * v.ofLp j ^ 2 := by
    refine lt_of_lt_of_le (mul_pos (hdiag_pos j₀) (sq_pos_of_ne_zero hj₀)) ?_
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hdiag_pos j).le (sq_nonneg _))
      (Finset.mem_univ j₀)
  have hsum2 : 0 ≤ ∑ k : Fin (n - 1), gammaTerm P ξ ⟨k.val + 1, by omega⟩ *
      (v.ofLp ⟨k.val + 1, by omega⟩ - v.ofLp ⟨k.val, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (gammaTerm_nonneg P hξ _) (sq_nonneg _)
  linarith

/-! ### Implication `(18) → Coercivity` and `Theorem 4` -/

/-- Condition implies the coercivity conditions and. -/
theorem coercivityCond_of_strictConvexCond {n : ℕ} (P : StefanParams n)
    (hsc : StrictConvexCond P) : CoercivityCond P := by
  have h1 : ∀ j : Fin n,
      0 < P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) + P.d j := by
    intro j
    have h18 := hsc j
    have hku : 0 < P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) := by
      have := P.kappa_mul_u_diff_pos j.castSucc; rwa [Fin.succ_castSucc] at this
    have hmin : min (P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc))
        (P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc)) ≤
        P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) := min_le_right _ _
    linarith
  have h2 : ∀ j : Fin n, 0 < P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) + P.d j := by
    intro j
    have h18 := hsc j
    have hku := P.kappa_mul_u_diff_pos j.succ
    have hmin : min (P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc))
        (P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc)) ≤
        P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) := min_le_left _ _
    linarith
  rw [coercivityCond_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [upperCoercivitySum_def]
    exact Finset.sum_nonneg fun i _ ↦ (h1 i).le
  · rw [lowerCoercivitySum_def]
    exact Finset.sum_nonneg fun i _ ↦ (h2 i).le

private lemma eq_of_strictConvexOn_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} {f : E → ℝ} (hf_sc : StrictConvexOn ℝ U f)
    {x₀ y₀ : E} (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ U)
    (hdx : HasFDerivAt f (0 : E →L[ℝ] ℝ) x₀) (hdy : HasFDerivAt f (0 : E →L[ℝ] ℝ) y₀) :
    x₀ = y₀ := by
  by_contra hne
  let z : E := (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y₀
  have hz_mem : z ∈ U := hf_sc.1 hx₀ hy₀ (by norm_num) (by norm_num) (by norm_num)
  have hz_lt : f z < (1 / 2 : ℝ) * f x₀ + (1 / 2 : ℝ) * f y₀ :=
    hf_sc.2 hx₀ hy₀ hne (by norm_num) (by norm_num) (by norm_num)
  have h_le_of_fderiv :
      ∀ {a b : E}, a ∈ U → b ∈ U → HasFDerivAt f (0 : E →L[ℝ] ℝ) a → f a ≤ f b := by
    intro a b ha hb hda
    by_contra hlt
    push Not at hlt
    have hne_ab : b ≠ a := by rintro rfl; exact (lt_irrefl _) hlt
    have hnorm_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_ab)
    let ε : ℝ := (f a - f b) / (2 * ‖b - a‖)
    have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
    have hlo : ∀ᶠ y : E in 𝓝 0, ‖f (a + y) - f a‖ ≤ ε * ‖y‖ := by
      simpa only [zero_apply, sub_zero] using
        (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hda) hε)
    have ht_zero : Tendsto (fun t : ℝ ↦ t • (b - a)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ t • (b - a)) := continuous_id.smul continuous_const
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hIoo : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t ∈ Ioo (0 : ℝ) 1 ∧ ‖f (a + t • (b - a)) - f a‖ ≤ ε * ‖t • (b - a)‖ :=
      hIoo.and (ht_zero.eventually hlo)
    obtain ⟨t, ht, hbound⟩ := hev.exists
    have hpt : a + t • (b - a) = (1 - t) • a + t • b := by
      rw [sub_smul, one_smul]; module
    have hconv := hf_sc.convexOn.2 ha hb (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)
      (ht.1.le : (0 : ℝ) ≤ t) (by ring : (1 - t) + t = 1)
    rw [← hpt, smul_eq_mul, smul_eq_mul] at hconv
    have hfa_le : t * (f a - f b) ≤ ‖f (a + t • (b - a)) - f a‖ := by
      have h1 : t * (f a - f b) ≤ f a - f (a + t • (b - a)) := by linarith
      exact h1.trans ((Real.le_norm_self _).trans_eq (norm_sub_rev _ _))
    have hnorm_t : ε * ‖t • (b - a)‖ = t * (f a - f b) / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      dsimp only [ε]
      field_simp [hnorm_pos.ne']
    have hdiff : 0 < t * (f a - f b) := mul_pos ht.1 (sub_pos.mpr hlt)
    linarith
  have hxz : f x₀ ≤ f z := h_le_of_fderiv hx₀ hz_mem hdx
  have hyz : f y₀ ≤ f z := h_le_of_fderiv hy₀ hz_mem hdy
  linarith

/-- Uniqueness of critical points of `stefanEnergy P` on `stefanDomain n` under
`StrictConvexCond P`. -/
theorem eq_of_freeBoundaryEq_of_strictConvexCond {n : ℕ} (P : StefanParams n)
    (hsc : StrictConvexCond P) {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n)}
    (hξ₁ : ξ₁ ∈ stefanDomain n) (hξ₂ : ξ₂ ∈ stefanDomain n)
    (hfb₁ : StefanFreeBoundaryEq P ξ₁) (hfb₂ : StefanFreeBoundaryEq P ξ₂) : ξ₁ = ξ₂ := by
  have hd₁ : HasFDerivAt (stefanEnergy P) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ξ₁ := by
    have hg := hasGradientAt_stefanEnergy P hξ₁
    have h0 : (EuclideanSpace.equiv (Fin n) ℝ).symm (stefanEnergyGradCoord P ξ₁) = 0 := by
      ext j; exact (stefanFreeBoundaryEq_iff_gradCoord P ξ₁).mp hfb₁ j
    rw [h0] at hg
    simpa using hg.hasFDerivAt
  have hd₂ : HasFDerivAt (stefanEnergy P) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ξ₂ := by
    have hg := hasGradientAt_stefanEnergy P hξ₂
    have h0 : (EuclideanSpace.equiv (Fin n) ℝ).symm (stefanEnergyGradCoord P ξ₂) = 0 := by
      ext j; exact (stefanFreeBoundaryEq_iff_gradCoord P ξ₂).mp hfb₂ j
    rw [h0] at hg
    simpa using hg.hasFDerivAt
  exact eq_of_strictConvexOn_fderiv_eq_zero (strictConvexOn_stefanEnergy P hsc) hξ₁ hξ₂ hd₁ hd₂

/-- **`Theorem 4`, free-boundary formulation**:
under `StrictConvexCond P`, there exists a unique `ξ₀ ∈ stefanDomain n` solving
the free-boundary system `StefanFreeBoundaryEq P ξ₀`. -/
theorem existsUnique_freeBoundaryEq_of_strictConvexCond {n : ℕ} (P : StefanParams n)
    (hsc : StrictConvexCond P) :
    ∃! ξ₀ : EuclideanSpace ℝ (Fin n), ξ₀ ∈ stefanDomain n ∧ StefanFreeBoundaryEq P ξ₀ := by
  obtain ⟨ξ₀, hξ₀, hfb₀⟩ :=
    exists_freeBoundaryEq_of_coercivity P (coercivityCond_of_strictConvexCond P hsc)
  exact ⟨ξ₀, ⟨hξ₀, hfb₀⟩, fun ξ ⟨hξ, hfb⟩ ↦
    eq_of_freeBoundaryEq_of_strictConvexCond P hsc hξ hξ₀ hfb hfb₀⟩

/-- **`Theorem 4`, classical Stefan–Riemann formulation**:
under `StrictConvexCond P`, there exists a unique `ξ₀ ∈ stefanDomain n` whose
self-similar profile solves,,. -/
theorem existsUnique_classical_selfSimilar_of_strictConvexCond {n : ℕ} (P : StefanParams n)
    (hsc : StrictConvexCond P) :
    ∃! ξ₀ : EuclideanSpace ℝ (Fin n),
      ξ₀ ∈ stefanDomain n ∧
        IsClassicalStefanSolution P (stefanSelfSimilar P ξ₀)
          (fun j t ↦ ξ₀.ofLp j * Real.sqrt t) := by
  obtain ⟨ξ₀, ⟨hξ₀, hfb₀⟩, huniq⟩ := existsUnique_freeBoundaryEq_of_strictConvexCond P hsc
  refine ⟨ξ₀, ⟨hξ₀, (isClassicalStefanSolution_selfSimilar_iff P hξ₀).mpr hfb₀⟩, ?_⟩
  intro ξ ⟨hξ, hsol⟩
  exact huniq ξ ⟨hξ, (isClassicalStefanSolution_selfSimilar_iff P hξ).mp hsol⟩

/-! ### Non-vacuity, coercivity-sharpness, and `\label{19}` erratum witnesses -/

/-- Genuine 2-transition (`n = 2`) multi-phase parameters with negative Stefan numbers
`d = ![-1, -1]` satisfying both `StrictConvexCond` and `CoercivityCond`. -/
def nonVacuousParams : StefanParams 2 where
  hn := by norm_num
  u := ![0, 2, 4, 6]
  u_strictMono := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
  a := ![1, 1, 1]
  a_pos := fun i ↦ by fin_cases i <;> norm_num
  k := ![1, 1, 1]
  k_pos := fun i ↦ by fin_cases i <;> norm_num
  d := ![-1, -1]

/-- Joint non-vacuity check: `nonVacuousParams` (`n = 2`, `d 0 < 0`, `d 1 < 0`) satisfies
`StrictConvexCond`, `CoercivityCond`, strict convexity, and unique existence (`Theorem 4`). -/
theorem nonVacuousParams_witness :
    StrictConvexCond nonVacuousParams ∧
      CoercivityCond nonVacuousParams ∧
      StrictConvexOn ℝ (stefanDomain 2) (stefanEnergy nonVacuousParams) ∧
      (∃! ξ₀ : EuclideanSpace ℝ (Fin 2),
        ξ₀ ∈ stefanDomain 2 ∧
          IsClassicalStefanSolution nonVacuousParams (stefanSelfSimilar nonVacuousParams ξ₀)
            (fun j t ↦ ξ₀.ofLp j * Real.sqrt t)) := by
  have hsc : StrictConvexCond nonVacuousParams := fun j ↦ by
    fin_cases j <;> simp [nonVacuousParams, StefanParams.kappa_def] <;> norm_num
  exact ⟨hsc, coercivityCond_of_strictConvexCond nonVacuousParams hsc,
    strictConvexOn_stefanEnergy nonVacuousParams hsc,
    existsUnique_classical_selfSimilar_of_strictConvexCond nonVacuousParams hsc⟩

/-- Sharpness witness for `Lemma 1` / `Theorem 1`: `n = 1` parameters with `d_0 = -2` where
`upperCoercivitySum P 0 = -1 < 0`, so every sublevel set `sublevelSet P c` is unbounded. -/
def nonCoerciveParams : StefanParams 1 where
  hn := le_rfl
  u := ![0, 1, 2]
  u_strictMono := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  a := ![1, 1]
  a_pos := fun i ↦ by fin_cases i <;> norm_num
  k := ![1, 1]
  k_pos := fun i ↦ by fin_cases i <;> norm_num
  d := ![-2]

/-- Coercivity sharpness: `nonCoerciveParams` violates `CoercivityCond` and has unbounded
sublevel sets `sublevelSet nonCoerciveParams c` for all `c : ℝ`. -/
theorem nonCoerciveParams_unbounded (c : ℝ) :
    ¬ CoercivityCond nonCoerciveParams ∧
      ¬ Bornology.IsBounded (sublevelSet nonCoerciveParams c) := by
  have hneg : upperCoercivitySum nonCoerciveParams 0 < 0 := by
    rw [upperCoercivitySum_def]
    simp [nonCoerciveParams, StefanParams.kappa_def]
  have hnot : ¬ CoercivityCond nonCoerciveParams :=
    fun h ↦ absurd ((coercivityCond_iff nonCoerciveParams).mp h |>.1 0) (not_le.mpr hneg)
  exact ⟨hnot, fun hbdd ↦ hnot ((exists_isBounded_sublevelSet_iff nonCoerciveParams).mp ⟨c, hbdd⟩)⟩

/-- Genuine `n = 1` Stefan parameters (`u = ![0, 2, 4]`, `a = 1`, `k = 1`, `d = ![-1]`)
satisfying `StrictConvexCond` used to refute the `d_n / 2` claim in.
-/
def erratum19Params : StefanParams 1 where
  hn := le_rfl
  u := ![0, 2, 4]
  u_strictMono := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
    norm_num
  a := ![1, 1]
  a_pos := fun i ↦ by fin_cases i <;> norm_num
  k := ![1, 1]
  k_pos := fun i ↦ by fin_cases i <;> norm_num
  d := ![-1]

/-- Point `ξ₀ = (-4)` in `stefanDomain 1` where `β₁⁻ + d₀ / 2 < 0`. -/
def erratum19Point : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ -4)

/-- **Erratum counterexample for** (`main.tex`, `arXiv:2308.07055`, line 339):
`erratum19Params` satisfies `StrictConvexCond` and `erratum19Point ∈ stefanDomain 1`,
yet `betaMinus erratum19Params erratum19Point 0 + erratum19Params.d 0 / 2 < 0`
(whereas `betaMinus erratum19Params erratum19Point 0 + splitLatentMinus ... / 2 > 0`). -/
theorem erratum_19_counterexample :
    StrictConvexCond erratum19Params ∧
      erratum19Point ∈ stefanDomain 1 ∧
      betaMinus erratum19Params erratum19Point 0 + erratum19Params.d 0 / 2 < 0 := by
  have hsc : StrictConvexCond erratum19Params := fun j ↦ by
    fin_cases j
    simp [erratum19Params, StefanParams.kappa_def]
    norm_num
  have hdom : erratum19Point ∈ stefanDomain 1 := mem_stefanDomain_iff.mpr fun j ↦ Fin.elim0 j
  have hbm : betaMinus erratum19Params erratum19Point 0 =
      2 * deriv stefanCDF (-4) / (1 - stefanCDF (-4)) *
        (2 + deriv stefanCDF (-4) / (1 - stefanCDF (-4))) := by
    rw [betaMinus_def]
    have hL : intervalLeftCDFDeriv erratum19Params erratum19Point (0 : Fin 1).succ =
        deriv stefanCDF (-4) := by
      rw [intervalLeftCDFDeriv_pos _ _ (by simp)]
      simp [erratum19Point, erratum19Params]
    have hR : intervalRightCDFDeriv erratum19Params erratum19Point (0 : Fin 1).succ = 0 := by
      have hs : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [hs, intervalRightCDFDeriv_last]
    have hcd : cdfDiff erratum19Params erratum19Point (0 : Fin 1).succ =
        1 - stefanCDF (-4) := by
      have hs : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [hs, cdfDiff_last]
      simp [erratum19Point, erratum19Params]
    have hku : erratum19Params.kappa (0 : Fin 1).succ *
        (erratum19Params.u (0 : Fin 1).succ.succ -
          erratum19Params.u (0 : Fin 1).succ.castSucc) = 2 := by
      simp [erratum19Params, StefanParams.kappa_def]; norm_num
    have hcoord : erratum19Point.ofLp 0 / erratum19Params.a (0 : Fin 1).succ = -4 := by
      simp [erratum19Point, erratum19Params]
    rw [hL, hR, hcd, hku, hcoord]
    ring
  have hF_half : (1 / 2 : ℝ) < 1 - stefanCDF (-4) := by
    rw [← stefanCDF_neg, neg_neg, ← stefanCDF_zero]
    exact stefanCDF_strictMono (by norm_num)
  have hexp4 : (16 : ℝ) < Real.exp 4 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hpow : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    exact hpow
  have hexp_neg4 : Real.exp (-4) < 1 / 16 := by
    rw [Real.exp_neg]
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 16) hexp4
    simpa [one_div] using h
  have hpi_gt : (1 : ℝ) < Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
  have hF'_lt : deriv stefanCDF (-4) < 1 / 32 := by
    rw [deriv_stefanCDF]
    have hnum : Real.exp (-(-4 : ℝ) ^ 2 / 4) = Real.exp (-4) := by norm_num
    rw [hnum]
    have hden : (2 : ℝ) < 2 * Real.sqrt Real.pi := by linarith
    calc Real.exp (-4) / (2 * Real.sqrt Real.pi)
        < (1 / 16 : ℝ) / (2 * Real.sqrt Real.pi) :=
          div_lt_div_of_pos_right hexp_neg4 (by linarith)
      _ < (1 / 16 : ℝ) / 2 :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) hden
      _ = 1 / 32 := by norm_num
  have hrat_pos : 0 < deriv stefanCDF (-4) / (1 - stefanCDF (-4)) :=
    div_pos (deriv_stefanCDF_pos _) (sub_pos.mpr (stefanCDF_lt_one _))
  have hrat_lt : deriv stefanCDF (-4) / (1 - stefanCDF (-4)) < 1 / 16 := by
    calc deriv stefanCDF (-4) / (1 - stefanCDF (-4))
        < (1 / 32 : ℝ) / (1 - stefanCDF (-4)) :=
          div_lt_div_of_pos_right hF'_lt (by linarith)
      _ < (1 / 32 : ℝ) / (1 / 2) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) hF_half
      _ = 1 / 16 := by norm_num
  have hbm_lt : betaMinus erratum19Params erratum19Point 0 < 33 / 128 := by
    let r := deriv stefanCDF (-4) / (1 - stefanCDF (-4))
    have hr_pos : 0 < r := hrat_pos
    have hr_lt : r < 1 / 16 := hrat_lt
    have hbm' : betaMinus erratum19Params erratum19Point 0 = 2 * r * (2 + r) := by
      rw [hbm]; dsimp [r]; ring
    rw [hbm']
    nlinarith
  have hd0 : erratum19Params.d 0 = -1 := by simp [erratum19Params]
  exact ⟨hsc, hdom, by linarith⟩

end Papers.arxiv_2308_07055

end

