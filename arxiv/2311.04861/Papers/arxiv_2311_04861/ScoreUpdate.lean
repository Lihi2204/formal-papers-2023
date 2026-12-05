module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Betül Durak, Kim Laine, Simon Langowski,
   Radames Cruz Moreno, Robert Sim, Shrey Jain, "Sandi: A System for Accountability and
   Applications in Direct Communication (Extended Abstract)", arXiv:2311.04861,
   https://arxiv.org/abs/2311.04861. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Sandi Score Update Function and Structural Properties

Formalizes the score update function $\mathsf{upd}_{\mathsf{k},\mathsf{b}}^{\mathsf{M}}$ from
Section 4, Equation (1) (`eq:our_upd`, `main.tex:378-395`) of Durak et al. (`arXiv:2311.04861`),
together with the structural properties that drive the sender optimality theory (Section 4),
automatic reputation recovery (Section 1.3), and parameter monotonicity (Section 5.3).

## Main definitions

* `Papers.arxiv_2311_04861.SandiScoreParams`: valid score parameters `(M, b, k)` with `0 ≤ M`,
  `0 < b ≤ 1`, and `1 ≤ k`.
* `Papers.arxiv_2311_04861.sandiUpd`: the piecewise score update function
  $\mathsf{upd}_{\mathsf{k},\mathsf{b}}^{\mathsf{M}}(\mathsf{sc}, \mathsf{x})$ (`eq:our_upd`).
* `Papers.arxiv_2311_04861.IsAdmissibleScoreUpdate`: abstract properties of a score update
  function sufficient for the optimality theorem (monotonicity in score, antitonicity in reports,
  upper-bound invariance, linear penalty above tolerance `k`, shift dominance, and report-score
  conservation).
* `Papers.arxiv_2311_04861.iterUpd`: `n`-epoch iteration of a score update under a fixed report
  count.

## Main results

* `Papers.arxiv_2311_04861.sandiUpd_isAdmissible`: `sandiUpd` satisfies every property of
  `IsAdmissibleScoreUpdate`.
* `Papers.arxiv_2311_04861.sandiUpd_mono_upperBound`, `sandiUpd_mono_recoveryRate`,
  `sandiUpd_mono_tolerance`: increasing `M`, `b`, or `k` benefits the sender (`main.tex:458`).
* `Papers.arxiv_2311_04861.sandiUpd_full_recovery`: starting from any score `sc ≤ M`, receiving
  strictly fewer than `k` reports per epoch recovers the score to `M` in finitely many epochs
  (`main.tex:179`).
* `Papers.arxiv_2311_04861.sandiUpd_shift_fails_of_one_lt_b` and
  `Papers.arxiv_2311_04861.sandiUpd_conservation_fails_of_one_lt_b`: sharpness of the upper
  bound `b ≤ 1` on the recovery rate.
-/

public section

namespace Papers.arxiv_2311_04861

/-- Parameters `(M, b, k)` for the Sandi score update function (`main.tex:388-391`):
upper score bound `M ≥ 0`, recovery rate `b ∈ (0, 1]`, and integer tolerance level `k ≥ 1`. -/
@[ext]
structure SandiScoreParams where
  /-- Upper bound `M` on the sender's score. -/
  upperBound : ℝ
  /-- Recovery rate `b ∈ (0, 1]` per epoch when `< k` reports occur at nonnegative score. -/
  recoveryRate : ℝ
  /-- Tolerance level `k ≥ 1`: report threshold per epoch below which score does not decrease. -/
  tolerance : ℕ
  /-- The score upper bound is nonnegative so the nonnegative recovery regime `[0, M]` is valid. -/
  upperBound_nonneg : 0 ≤ upperBound
  /-- The recovery rate is strictly positive. -/
  recoveryRate_pos : 0 < recoveryRate
  /-- The recovery rate is at most `1`. -/
  recoveryRate_le_one : recoveryRate ≤ 1
  /-- The tolerance level is at least `1`. -/
  one_le_tolerance : 1 ≤ tolerance

/-- The Sandi score update function $\mathsf{upd}_{\mathsf{k},\mathsf{b}}^{\mathsf{M}}(\mathsf{sc},
\mathsf{x})$ (`main.tex:380-386`, `eq:our_upd`). Defined on real report values `x : ℝ` so it
applies both to integer report counts `(x : ℕ)` and to differentially private noisy counts
`x + N` (`main.tex:403`). -/
noncomputable def sandiUpd (M b : ℝ) (k : ℕ) (sc x : ℝ) : ℝ :=
  if (k : ℝ) ≤ x then sc - x + (k : ℝ)
  else if 0 ≤ sc then min (sc + b) M
  else min (sc - x + (k : ℝ)) 0

/-- Evaluation of `sandiUpd` in the first branch `x ≥ k`. -/
theorem sandiUpd_of_ge {M b sc x : ℝ} {k : ℕ} (hx : (k : ℝ) ≤ x) :
    sandiUpd M b k sc x = sc - x + (k : ℝ) := by
  simp [sandiUpd, hx]

/-- Evaluation of `sandiUpd` in the second branch `x < k` and `sc ≥ 0`. -/
theorem sandiUpd_of_lt_of_nonneg {M b sc x : ℝ} {k : ℕ} (hx : x < (k : ℝ)) (hsc : 0 ≤ sc) :
    sandiUpd M b k sc x = min (sc + b) M := by
  have hnot : ¬ (k : ℝ) ≤ x := not_le.mpr hx
  simp [sandiUpd, hnot, hsc]

/-- Evaluation of `sandiUpd` in the third branch `x < k` and `sc < 0`. -/
theorem sandiUpd_of_lt_of_neg {M b sc x : ℝ} {k : ℕ} (hx : x < (k : ℝ)) (hsc : sc < 0) :
    sandiUpd M b k sc x = min (sc - x + (k : ℝ)) 0 := by
  have hnotx : ¬ (k : ℝ) ≤ x := not_le.mpr hx
  have hnots : ¬ 0 ≤ sc := not_le.mpr hsc
  simp [sandiUpd, hnotx, hnots]

/-- Unified formula for `sandiUpd` when `sc < 0` across all `x : ℝ`. -/
theorem sandiUpd_of_neg {M b sc x : ℝ} {k : ℕ} (hsc : sc < 0) :
    sandiUpd M b k sc x = min (sc - x + (k : ℝ)) 0 := by
  by_cases hx : (k : ℝ) ≤ x
  · rw [sandiUpd_of_ge hx, min_eq_left]
    linarith
  · exact sandiUpd_of_lt_of_neg (not_le.mp hx) hsc

/-- Receiving exactly `k` reports leaves the score unchanged. -/
@[simp]
theorem sandiUpd_tolerance (M b sc : ℝ) (k : ℕ) :
    sandiUpd M b k sc (k : ℝ) = sc := by
  rw [sandiUpd_of_ge le_rfl]
  ring

/-- Upper-bound invariance: if `sc ≤ M` and `0 ≤ M`, then `sandiUpd M b k sc x ≤ M`. -/
theorem sandiUpd_le_upperBound {M b sc x : ℝ} {k : ℕ} (hM : 0 ≤ M) (hsc : sc ≤ M) :
    sandiUpd M b k sc x ≤ M := by
  by_cases hx : (k : ℝ) ≤ x
  · rw [sandiUpd_of_ge hx]
    linarith
  · by_cases h0 : 0 ≤ sc
    · rw [sandiUpd_of_lt_of_nonneg (not_le.mp hx) h0]
      exact min_le_right _ _
    · rw [sandiUpd_of_lt_of_neg (not_le.mp hx) (not_le.mp h0)]
      exact le_trans (min_le_right _ _) hM

/-- Monotonicity of `sandiUpd` in the current score `sc` (valid for all `sc₁ ≤ sc₂` when
`0 ≤ M` and `0 ≤ b`). -/
@[gcongr]
theorem sandiUpd_mono_score {M b sc₁ sc₂ x : ℝ} {k : ℕ}
    (hM : 0 ≤ M) (hb : 0 ≤ b) (h : sc₁ ≤ sc₂) :
    sandiUpd M b k sc₁ x ≤ sandiUpd M b k sc₂ x := by
  by_cases hx : (k : ℝ) ≤ x
  · rw [sandiUpd_of_ge hx, sandiUpd_of_ge hx]
    linarith
  · have hlt : x < (k : ℝ) := not_le.mp hx
    by_cases h1 : 0 ≤ sc₁
    · have h2 : 0 ≤ sc₂ := le_trans h1 h
      rw [sandiUpd_of_lt_of_nonneg hlt h1, sandiUpd_of_lt_of_nonneg hlt h2]
      exact min_le_min_right M (by linarith)
    · by_cases h2 : 0 ≤ sc₂
      · rw [sandiUpd_of_lt_of_neg hlt (not_le.mp h1), sandiUpd_of_lt_of_nonneg hlt h2]
        exact le_trans (min_le_right _ _) (le_min (by linarith) hM)
      · rw [sandiUpd_of_lt_of_neg hlt (not_le.mp h1), sandiUpd_of_lt_of_neg hlt (not_le.mp h2)]
        exact min_le_min_right 0 (by linarith)

/-- Antitonicity of `sandiUpd` in the report count `x` on the valid score domain `sc ≤ M`. -/
theorem sandiUpd_anti_reports {M b sc x₁ x₂ : ℝ} {k : ℕ}
    (hb : 0 ≤ b) (hsc : sc ≤ M) (hx : x₁ ≤ x₂) :
    sandiUpd M b k sc x₂ ≤ sandiUpd M b k sc x₁ := by
  by_cases h0 : sc < 0
  · rw [sandiUpd_of_neg h0, sandiUpd_of_neg h0]
    exact min_le_min_right 0 (by linarith)
  · have hnonneg : 0 ≤ sc := not_lt.mp h0
    by_cases h1 : (k : ℝ) ≤ x₁
    · have h2 : (k : ℝ) ≤ x₂ := le_trans h1 hx
      rw [sandiUpd_of_ge h1, sandiUpd_of_ge h2]
      linarith
    · by_cases h2 : (k : ℝ) ≤ x₂
      · rw [sandiUpd_of_ge h2, sandiUpd_of_lt_of_nonneg (not_le.mp h1) hnonneg]
        exact le_min (by linarith) (by linarith)
      · rw [sandiUpd_of_lt_of_nonneg (not_le.mp h1) hnonneg,
            sandiUpd_of_lt_of_nonneg (not_le.mp h2) hnonneg]

/-- Receiving fewer than `k` reports does not reduce the sender's score (`main.tex:390,445`). -/
theorem self_le_sandiUpd_of_lt {M b sc x : ℝ} {k : ℕ}
    (hb : 0 ≤ b) (hsc : sc ≤ M) (hx : x < (k : ℝ)) :
    sc ≤ sandiUpd M b k sc x := by
  by_cases h0 : 0 ≤ sc
  · rw [sandiUpd_of_lt_of_nonneg hx h0]
    exact le_min (by linarith) hsc
  · rw [sandiUpd_of_lt_of_neg hx (not_le.mp h0)]
    exact le_min (by linarith) (le_of_lt (not_le.mp h0))

/-- One-step shift dominance: raising the starting score by `1` and taking `1` extra integer
report yields at least as high a next-epoch score, provided `0 ≤ M` and `0 ≤ b ≤ 1`. -/
theorem sandiUpd_le_shift_one {M b sc : ℝ} {k x : ℕ}
    (hM : 0 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    sandiUpd M b k sc (x : ℝ) ≤ sandiUpd M b k (sc + 1) ((x + 1 : ℕ) : ℝ) := by
  have hx1 : ((x + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := by push_cast; rfl
  rw [hx1]
  by_cases hge : k ≤ x
  · have h1 : (k : ℝ) ≤ (x : ℝ) := by exact_mod_cast hge
    have h2 : (k : ℝ) ≤ (x : ℝ) + 1 := by linarith
    rw [sandiUpd_of_ge h1, sandiUpd_of_ge h2]
    linarith
  · have hlt : x < k := not_le.mp hge
    have hltR : (x : ℝ) < (k : ℝ) := by exact_mod_cast hlt
    by_cases hge2 : k ≤ x + 1
    · have h2 : (k : ℝ) ≤ (x : ℝ) + 1 := by exact_mod_cast hge2
      have hx_eq : (x : ℝ) + 1 = (k : ℝ) := by
        have : x + 1 = k := by omega
        exact_mod_cast this
      rw [sandiUpd_of_ge h2]
      by_cases h0 : 0 ≤ sc
      · rw [sandiUpd_of_lt_of_nonneg hltR h0]
        calc min (sc + b) M ≤ sc + b := min_le_left _ _
          _ ≤ sc + 1 := by linarith
          _ = sc + 1 - ((x : ℝ) + 1) + (k : ℝ) := by linarith
      · rw [sandiUpd_of_lt_of_neg hltR (not_le.mp h0)]
        calc min (sc - (x : ℝ) + (k : ℝ)) 0 ≤ sc - (x : ℝ) + (k : ℝ) := min_le_left _ _
          _ = sc + 1 - ((x : ℝ) + 1) + (k : ℝ) := by ring
    · have hlt2 : (x : ℝ) + 1 < (k : ℝ) := by
        have : x + 1 < k := not_le.mp hge2
        exact_mod_cast this
      by_cases h0 : 0 ≤ sc
      · rw [sandiUpd_of_lt_of_nonneg hltR h0, sandiUpd_of_lt_of_nonneg hlt2 (by linarith)]
        exact min_le_min_right M (by linarith)
      · by_cases h1 : 0 ≤ sc + 1
        · rw [sandiUpd_of_lt_of_neg hltR (not_le.mp h0), sandiUpd_of_lt_of_nonneg hlt2 h1]
          exact le_trans (min_le_right _ _) (le_min (by linarith) hM)
        · rw [sandiUpd_of_lt_of_neg hltR (not_le.mp h0),
              sandiUpd_of_lt_of_neg hlt2 (not_le.mp h1)]
          exact min_le_min_right 0 (by linarith)

/-- Multi-step shift dominance: deferring `d` integer reports to a later epoch never lowers the
resulting score when `0 ≤ M` and `0 ≤ b ≤ 1`. -/
theorem sandiUpd_shift_le {M b sc : ℝ} {k x d : ℕ}
    (hM : 0 ≤ M) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    sandiUpd M b k (sc - (d : ℝ)) (x : ℝ) ≤ sandiUpd M b k sc ((x + d : ℕ) : ℝ) := by
  induction d generalizing sc x with
  | zero =>
    simp
  | succ d ih =>
    have hstep : sandiUpd M b k (sc - ((d + 1 : ℕ) : ℝ)) (x : ℝ) ≤
        sandiUpd M b k (sc - (d : ℝ)) ((x + 1 : ℕ) : ℝ) := by
      have heq : sc - ((d + 1 : ℕ) : ℝ) + 1 = sc - (d : ℝ) := by push_cast; ring
      have h1 := sandiUpd_le_shift_one (sc := sc - ((d + 1 : ℕ) : ℝ)) (k := k) (x := x)
        hM hb0 hb1
      rwa [heq] at h1
    have hrec : sandiUpd M b k (sc - (d : ℝ)) ((x + 1 : ℕ) : ℝ) ≤
        sandiUpd M b k sc (((x + 1) + d : ℕ) : ℝ) := ih
    have hidx : (x + 1) + d = x + (d + 1) := by omega
    rw [hidx] at hrec
    exact le_trans hstep hrec

/-- Report-score conservation law: for every integer report count `x` and `b ≤ 1`,
`sandiUpd M b k sc x + x ≤ sc + k`. -/
theorem sandiUpd_add_reports_le {M b sc : ℝ} {k x : ℕ} (hb1 : b ≤ 1) :
    sandiUpd M b k sc (x : ℝ) + (x : ℝ) ≤ sc + (k : ℝ) := by
  by_cases hx : k ≤ x
  · have hge : (k : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    rw [sandiUpd_of_ge hge]
    linarith
  · have hlt : x < k := not_le.mp hx
    have hltR : (x : ℝ) < (k : ℝ) := by exact_mod_cast hlt
    have hx1 : (x : ℝ) + 1 ≤ (k : ℝ) := by
      have : x + 1 ≤ k := hlt
      exact_mod_cast this
    by_cases h0 : 0 ≤ sc
    · rw [sandiUpd_of_lt_of_nonneg hltR h0]
      have hmin : min (sc + b) M ≤ sc + b := min_le_left _ _
      linarith
    · rw [sandiUpd_of_lt_of_neg hltR (not_le.mp h0)]
      have hmin : min (sc - (x : ℝ) + (k : ℝ)) 0 ≤ sc - (x : ℝ) + (k : ℝ) := min_le_left _ _
      linarith

/-- Increasing the upper bound `M` monotonically benefits the sender (`main.tex:458`). -/
@[gcongr]
theorem sandiUpd_mono_upperBound {M₁ M₂ b sc x : ℝ} {k : ℕ} (hM : M₁ ≤ M₂) :
    sandiUpd M₁ b k sc x ≤ sandiUpd M₂ b k sc x := by
  by_cases hx : (k : ℝ) ≤ x
  · rw [sandiUpd_of_ge hx, sandiUpd_of_ge hx]
  · by_cases h0 : 0 ≤ sc
    · rw [sandiUpd_of_lt_of_nonneg (not_le.mp hx) h0,
          sandiUpd_of_lt_of_nonneg (not_le.mp hx) h0]
      exact min_le_min_left (sc + b) hM
    · rw [sandiUpd_of_lt_of_neg (not_le.mp hx) (not_le.mp h0),
          sandiUpd_of_lt_of_neg (not_le.mp hx) (not_le.mp h0)]

/-- Increasing the recovery rate `b` monotonically benefits the sender (`main.tex:458`). -/
@[gcongr]
theorem sandiUpd_mono_recoveryRate {M b₁ b₂ sc x : ℝ} {k : ℕ} (hb : b₁ ≤ b₂) :
    sandiUpd M b₁ k sc x ≤ sandiUpd M b₂ k sc x := by
  by_cases hx : (k : ℝ) ≤ x
  · rw [sandiUpd_of_ge hx, sandiUpd_of_ge hx]
  · by_cases h0 : 0 ≤ sc
    · rw [sandiUpd_of_lt_of_nonneg (not_le.mp hx) h0,
          sandiUpd_of_lt_of_nonneg (not_le.mp hx) h0]
      exact min_le_min_right M (by linarith)
    · rw [sandiUpd_of_lt_of_neg (not_le.mp hx) (not_le.mp h0),
          sandiUpd_of_lt_of_neg (not_le.mp hx) (not_le.mp h0)]

/-- Increasing the tolerance level `k` monotonically benefits the sender on `sc ≤ M`
(`main.tex:458`). -/
theorem sandiUpd_mono_tolerance {M b sc x : ℝ} {k₁ k₂ : ℕ}
    (hb : 0 ≤ b) (hsc : sc ≤ M) (hk : k₁ ≤ k₂) :
    sandiUpd M b k₁ sc x ≤ sandiUpd M b k₂ sc x := by
  have hkR : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk
  by_cases h0 : sc < 0
  · rw [sandiUpd_of_neg h0, sandiUpd_of_neg h0]
    exact min_le_min_right 0 (by linarith)
  · have hnonneg : 0 ≤ sc := not_lt.mp h0
    by_cases h2 : (k₂ : ℝ) ≤ x
    · have h1 : (k₁ : ℝ) ≤ x := le_trans hkR h2
      rw [sandiUpd_of_ge h1, sandiUpd_of_ge h2]
      linarith
    · rw [sandiUpd_of_lt_of_nonneg (not_le.mp h2) hnonneg]
      by_cases h1 : (k₁ : ℝ) ≤ x
      · rw [sandiUpd_of_ge h1]
        exact le_min (by linarith) (by linarith)
      · rw [sandiUpd_of_lt_of_nonneg (not_le.mp h1) hnonneg]

/-- Natural structural properties of an abstract score update function `upd : ℝ → ℕ → ℝ`
with score upper bound `M` and tolerance level `k` (`main.tex:394-395`). Any score update
satisfying these properties yields the threshold-`≤ k` optimality theorem. -/
structure IsAdmissibleScoreUpdate (upd : ℝ → ℕ → ℝ) (M : ℝ) (k : ℕ) : Prop where
  /-- Scores at or below `M` stay at or below `M`. -/
  upper_bound : ∀ ⦃sc⦄, sc ≤ M → ∀ x, upd sc x ≤ M
  /-- Higher current score produces a higher or equal next-epoch score on `(-∞, M]`. -/
  mono_score : ∀ ⦃sc₁ sc₂⦄, sc₁ ≤ sc₂ → sc₂ ≤ M → ∀ x, upd sc₁ x ≤ upd sc₂ x
  /-- More reports produce a lower or equal next-epoch score on `(-∞, M]`. -/
  anti_reports : ∀ ⦃sc⦄, sc ≤ M → ∀ ⦃x₁ x₂⦄, x₁ ≤ x₂ → upd sc x₂ ≤ upd sc x₁
  /-- At or above tolerance `k`, each extra report deducts `1` from the score. -/
  above_tolerance : ∀ ⦃sc⦄, sc ≤ M → ∀ ⦃x⦄, k ≤ x → upd sc x = sc - (x : ℝ) + (k : ℝ)
  /-- Shift dominance: deferring `d` reports preserves or improves the resulting score. -/
  shift_le : ∀ ⦃sc⦄, sc ≤ M → ∀ (x d : ℕ), upd (sc - (d : ℝ)) x ≤ upd sc (x + d)
  /-- Report-score conservation: next score plus reports cannot exceed current score plus `k`. -/
  conservation : ∀ ⦃sc⦄, sc ≤ M → ∀ (x : ℕ), upd sc x + (x : ℝ) ≤ sc + (k : ℝ)

/-- Receiving `k` reports is a fixed point of any admissible score update on `(-∞, M]`. -/
theorem IsAdmissibleScoreUpdate.fixed_at_tolerance {upd : ℝ → ℕ → ℝ} {M : ℝ} {k : ℕ}
    (h : IsAdmissibleScoreUpdate upd M k) {sc : ℝ} (hsc : sc ≤ M) :
    upd sc k = sc := by
  rw [h.above_tolerance hsc le_rfl]
  ring

/-- The Sandi score update function (`eq:our_upd`) satisfies all natural admissibility properties
for every valid parameter tuple `p : SandiScoreParams` (`main.tex:394`). -/
theorem sandiUpd_isAdmissible (p : SandiScoreParams) :
    IsAdmissibleScoreUpdate (fun sc (x : ℕ) ↦ sandiUpd p.upperBound p.recoveryRate p.tolerance sc x)
      p.upperBound p.tolerance where
  upper_bound _ hsc _ := sandiUpd_le_upperBound p.upperBound_nonneg hsc
  mono_score _ _ h12 _ _ :=
    sandiUpd_mono_score p.upperBound_nonneg p.recoveryRate_pos.le h12
  anti_reports _ hsc _ _ hx :=
    sandiUpd_anti_reports p.recoveryRate_pos.le hsc (by exact_mod_cast hx)
  above_tolerance _ _ _ hx := sandiUpd_of_ge (by exact_mod_cast hx)
  shift_le _ _ _ _ :=
    sandiUpd_shift_le p.upperBound_nonneg p.recoveryRate_pos.le p.recoveryRate_le_one
  conservation _ _ _ := sandiUpd_add_reports_le p.recoveryRate_le_one

/-- `n`-fold iteration of a score update under a constant report count `x` per epoch. -/
def iterUpd (upd : ℝ → ℕ → ℝ) (sc : ℝ) (x : ℕ) : ℕ → ℝ
  | 0 => sc
  | n + 1 => upd (iterUpd upd sc x n) x

/-- Zero iterations leave the score unchanged. -/
@[simp]
theorem iterUpd_zero (upd : ℝ → ℕ → ℝ) (sc : ℝ) (x : ℕ) :
    iterUpd upd sc x 0 = sc := by
  rfl

/-- Step equation for `iterUpd`. -/
@[simp]
theorem iterUpd_succ (upd : ℝ → ℕ → ℝ) (sc : ℝ) (x n : ℕ) :
    iterUpd upd sc x (n + 1) = upd (iterUpd upd sc x n) x := by
  rfl

/-- Iteration preserves the score upper bound `M` under `sandiUpd`. -/
theorem iterUpd_sandiUpd_le_upperBound (p : SandiScoreParams) {sc : ℝ} (hsc : sc ≤ p.upperBound)
    (x n : ℕ) :
    iterUpd (fun s r ↦ sandiUpd p.upperBound p.recoveryRate p.tolerance s r) sc x n ≤
      p.upperBound := by
  induction n with
  | zero => exact hsc
  | succ n ih => exact sandiUpd_le_upperBound p.upperBound_nonneg ih

/-- Lower bound during negative-score recovery: while receiving `x < k` reports per epoch,
after `n` epochs the score is at least `min (sc + n * (k - x)) 0`. -/
theorem iterUpd_sandiUpd_recovery_neg (p : SandiScoreParams) {sc : ℝ} {x : ℕ}
    (hx : x < p.tolerance) (n : ℕ) :
    min (sc + (n : ℝ) * ((p.tolerance : ℝ) - (x : ℝ))) 0 ≤
      iterUpd (fun s r ↦ sandiUpd p.upperBound p.recoveryRate p.tolerance s r) sc x n := by
  have hxR : (x : ℝ) < (p.tolerance : ℝ) := by exact_mod_cast hx
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [iterUpd_succ]
    set s := iterUpd (fun s r ↦ sandiUpd p.upperBound p.recoveryRate p.tolerance s r) sc x n
    by_cases hs : 0 ≤ s
    · rw [sandiUpd_of_lt_of_nonneg hxR hs]
      have hpos : 0 ≤ s + p.recoveryRate := by linarith [p.recoveryRate_pos]
      exact le_trans (min_le_right _ _) (le_min hpos p.upperBound_nonneg)
    · rw [sandiUpd_of_lt_of_neg hxR (not_le.mp hs)]
      have hle : sc + (n : ℝ) * ((p.tolerance : ℝ) - (x : ℝ)) ≤ s := by
        rcases min_le_iff.mp ih with h | h
        · exact h
        · exact absurd h hs
      refine min_le_min_right 0 ?_
      push_cast
      linarith

/-- Lower bound during nonnegative-score recovery: starting from `0 ≤ sc ≤ M` and receiving
`x < k` reports per epoch, after `n` epochs the score equals `min (sc + n * b) M`. -/
theorem iterUpd_sandiUpd_recovery_nonneg (p : SandiScoreParams) {sc : ℝ}
    (h0 : 0 ≤ sc) (hsc : sc ≤ p.upperBound) {x : ℕ} (hx : x < p.tolerance) (n : ℕ) :
    iterUpd (fun s r ↦ sandiUpd p.upperBound p.recoveryRate p.tolerance s r) sc x n =
      min (sc + (n : ℝ) * p.recoveryRate) p.upperBound := by
  have hxR : (x : ℝ) < (p.tolerance : ℝ) := by exact_mod_cast hx
  induction n with
  | zero =>
    simp [min_eq_left hsc]
  | succ n ih =>
    rw [iterUpd_succ, ih]
    have hnonneg : 0 ≤ min (sc + (n : ℝ) * p.recoveryRate) p.upperBound :=
      le_min (by nlinarith [p.recoveryRate_pos]) p.upperBound_nonneg
    rw [sandiUpd_of_lt_of_nonneg hxR hnonneg]
    have hb : 0 ≤ p.recoveryRate := p.recoveryRate_pos.le
    by_cases hcap : sc + (n : ℝ) * p.recoveryRate ≤ p.upperBound
    · rw [min_eq_left hcap]
      congr 1
      push_cast
      ring
    · have hgt : p.upperBound < sc + (n : ℝ) * p.recoveryRate := not_le.mp hcap
      rw [min_eq_right hgt.le, min_eq_right (by linarith), min_eq_right]
      push_cast
      linarith

/-- Automatic full reputation recovery (`main.tex:179`): starting from any score `sc ≤ M`
(including arbitrarily negative scores), receiving strictly fewer than `k` reports per epoch
recovers the score to the maximum `M` in finitely many epochs and keeps it at `M` thereafter. -/
theorem sandiUpd_full_recovery (p : SandiScoreParams) {sc : ℝ} (hsc : sc ≤ p.upperBound)
    {x : ℕ} (hx : x < p.tolerance) :
    ∃ N : ℕ, ∀ n ≥ N,
      iterUpd (fun s r ↦ sandiUpd p.upperBound p.recoveryRate p.tolerance s r) sc x n =
        p.upperBound := by
  set f := fun s (r : ℕ) ↦ sandiUpd p.upperBound p.recoveryRate p.tolerance s r
  have hkx_pos : (0 : ℝ) < (p.tolerance : ℝ) - (x : ℝ) := by
    have : (x : ℝ) < (p.tolerance : ℝ) := by exact_mod_cast hx
    linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((-sc) / ((p.tolerance : ℝ) - (x : ℝ)))
  have hstep1 : 0 ≤ iterUpd f sc x N₁ := by
    have hlow := iterUpd_sandiUpd_recovery_neg p (sc := sc) hx N₁
    have hmul : -sc < (N₁ : ℝ) * ((p.tolerance : ℝ) - (x : ℝ)) :=
      (div_lt_iff₀ hkx_pos).mp hN₁
    have hmin : min (sc + (N₁ : ℝ) * ((p.tolerance : ℝ) - (x : ℝ))) 0 = 0 :=
      min_eq_right (by linarith)
    rw [hmin] at hlow
    exact hlow
  have hle1 : iterUpd f sc x N₁ ≤ p.upperBound := iterUpd_sandiUpd_le_upperBound p hsc x N₁
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (p.upperBound / p.recoveryRate)
  refine ⟨N₁ + N₂, fun n hn ↦ ?_⟩
  have hshift : ∀ m : ℕ, iterUpd f sc x (N₁ + m) = iterUpd f (iterUpd f sc x N₁) x m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [← Nat.add_assoc, iterUpd_succ, iterUpd_succ, ihm]
  have hn_eq : n = N₁ + (n - N₁) := by omega
  rw [hn_eq, hshift (n - N₁), iterUpd_sandiUpd_recovery_nonneg p hstep1 hle1 hx (n - N₁)]
  apply min_eq_right
  have hN₂le : (N₂ : ℝ) ≤ ((n - N₁ : ℕ) : ℝ) := by
    have : N₂ ≤ n - N₁ := by omega
    exact_mod_cast this
  have hmul2 : p.upperBound < (N₂ : ℝ) * p.recoveryRate :=
    (div_lt_iff₀ p.recoveryRate_pos).mp hN₂
  nlinarith [p.recoveryRate_pos]

/-- Sharpness of `b ≤ 1`: if `b > 1` and `b ≤ M`, shift dominance fails at `sc = 0, x = k - 1`. -/
theorem sandiUpd_shift_fails_of_one_lt_b {M b : ℝ} {k : ℕ}
    (hb : 1 < b) (hM : b ≤ M) (hk : 1 ≤ k) :
    sandiUpd M b k (0 + 1) (((k - 1) + 1 : ℕ) : ℝ) < sandiUpd M b k 0 ((k - 1 : ℕ) : ℝ) := by
  have hk_eq : (k - 1) + 1 = k := by omega
  rw [hk_eq, sandiUpd_tolerance]
  have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by
    have : k - 1 < k := by omega
    exact_mod_cast this
  rw [sandiUpd_of_lt_of_nonneg hlt le_rfl]
  simp only [zero_add, min_eq_left hM]
  linarith

/-- Sharpness of `b ≤ 1`: if `b > 1` and `b ≤ M`, report-score conservation fails at
`sc = 0, x = k - 1`. -/
theorem sandiUpd_conservation_fails_of_one_lt_b {M b : ℝ} {k : ℕ}
    (hb : 1 < b) (hM : b ≤ M) (hk : 1 ≤ k) :
    (0 : ℝ) + (k : ℝ) < sandiUpd M b k 0 ((k - 1 : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) := by
  have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by
    have : k - 1 < k := by omega
    exact_mod_cast this
  have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  rw [sandiUpd_of_lt_of_nonneg hlt le_rfl, hksub]
  simp only [zero_add, min_eq_left hM]
  linarith

/-- Concrete non-degenerate parameter witness (`M = 10`, `b = 1/2`, `k = 3`). -/
noncomputable def exampleScoreParams : SandiScoreParams where
  upperBound := 10
  recoveryRate := 1 / 2
  tolerance := 3
  upperBound_nonneg := by norm_num
  recoveryRate_pos := by norm_num
  recoveryRate_le_one := by norm_num
  one_le_tolerance := by norm_num

/-- Non-vacuity witness: `exampleScoreParams` yields an admissible Sandi score update. -/
theorem sandiUpd_isAdmissible_nonvacuous :
    IsAdmissibleScoreUpdate
      (fun sc (x : ℕ) ↦ sandiUpd exampleScoreParams.upperBound
        exampleScoreParams.recoveryRate exampleScoreParams.tolerance sc x)
      exampleScoreParams.upperBound exampleScoreParams.tolerance :=
  sandiUpd_isAdmissible exampleScoreParams

end Papers.arxiv_2311_04861
