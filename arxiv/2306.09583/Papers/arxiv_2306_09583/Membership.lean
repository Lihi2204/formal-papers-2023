module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Nkongolo, "Fuzzy Feature Selection
   with Key-based Cryptographic Transformations", arXiv:2306.09583v1,
   https://arxiv.org/abs/2306.09583v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fuzzy Membership Functions, Centroid Defuzzification, and Additive Relevance

Formalizes the triangular/shoulder fuzzy membership functions $\mu_{\mathrm{Low}}$,
$\mu_{\mathrm{Medium}}$, and $\mu_{\mathrm{High}}$, centroid defuzzification
$R_i = \frac{\sum_{j=1}^n y_j \mu_j}{\sum_{j=1}^n \mu_j}$, the 3-set fuzzy inference system, and
the additive relevance function $\mathrm{Relevance}(\mu_{\mathrm{MF}}(x_i)) = \sum_{j=1}^m \mu_j$
from Mike Nkongolo, *Fuzzy Feature Selection with Key-based Cryptographic Transformations*
(`arXiv:2306.09583v1`, sections on 3-set fuzzy inference, fuzzy membership functions, additive
relevance, and Algorithm 3).

## Main definitions

* `Papers.arxiv_2306_09583.muLow`: left-shoulder descending linear membership function.
* `Papers.arxiv_2306_09583.muMed`: continuous triangular membership function (repairing the
  overlapping zero-guard in the printed $\mu_{\mathrm{Medium}}$ equations and Algorithm 3).
* `Papers.arxiv_2306_09583.muMedLiteralSeq`: literal sequential reading of the printed
  $\mu_{\mathrm{Medium}}$ piecewise formula.
* `Papers.arxiv_2306_09583.muHigh`: right-shoulder ascending linear membership function.
* `Papers.arxiv_2306_09583.TriangularFuzzySpec`: 3-set triangular fuzzy specification and its
  aligned Ruspini partition `TriangularFuzzySpec.ruspini`.
* `Papers.arxiv_2306_09583.centroidDefuzz`: discrete centroid defuzzification bridged to
  Mathlib's `Finset.centerMass`.
* `Papers.arxiv_2306_09583.fuzzyInference3`: 3-set Low/Medium/High centroid fuzzy inference.
* `Papers.arxiv_2306_09583.additiveRelevance`: additive feature relevance function.

## Main results

* `muMed_literal_branch_conflict` and `not_continuousAt_muMedLiteralSeq`: formal witnesses for the
  overlapping zero-guard `x ≥ b_Medium` in the printed $\mu_{\mathrm{Medium}}$ equations.
* `continuous_muLow`, `continuous_muMed`, `continuous_muHigh`, `muLow_mem_Icc`, `muMed_mem_Icc`,
  `muHigh_mem_Icc`, `ruspini_sum_eq_one`: analytic and partition-of-unity properties.
* `centroidDefuzz_eq_centerMass`, `centroidDefuzz_mem_convexHull`,
  `strictMonoOn_fuzzyInference3_ruspini`: convex-combination and strict-monotonicity properties.
* `strictMono_additiveRelevance` and `additiveRelevance_ruspini_eq_one`: strict monotonicity on
  the product order and constancy on aligned Ruspini partitions.
-/

public section

namespace Papers.arxiv_2306_09583

/-! ### Triangular and Shoulder Fuzzy Membership Functions -/

/-- Left-shoulder descending linear membership function $\mu_{\mathrm{Low}}(x)$
(`arXiv:2306.09583v1`, Fuzzy Membership Functions and Algorithm 3): equals `1` for `x ≤ a`,
interpolates linearly from `1` to `0` on `(a, c)`, and equals `0` for `x ≥ c`. -/
noncomputable def muLow (a c x : ℝ) : ℝ :=
  if x ≤ a then 1 else if x < c then (c - x) / (c - a) else 0

/-- Continuous triangular membership function $\mu_{\mathrm{Medium}}(x)$ with knots `a < b < c`,
repairing the overlapping zero-guard `x ≥ b_Medium` in the printed equations (`arXiv:2306.09583v1`,
Fuzzy Membership Functions and Algorithm 3) to `x ≥ c`. -/
noncomputable def muMed (a b c x : ℝ) : ℝ :=
  if x ≤ a ∨ c ≤ x then 0
  else if x < b then (x - a) / (b - a)
  else (c - x) / (c - b)

/-- Literal sequential evaluation of the piecewise formula for $\mu_{\mathrm{Medium}}(x)$ as printed
in `arXiv:2306.09583v1` (Fuzzy Membership Functions and Algorithm 3), where the first branch
triggers on `x ≤ a ∨ b ≤ x`. -/
noncomputable def muMedLiteralSeq (a b c x : ℝ) : ℝ :=
  if x ≤ a ∨ b ≤ x then 0
  else if x < b then (x - a) / (b - a)
  else if x < c then (c - x) / (c - b)
  else 0

/-- Right-shoulder ascending linear membership function $\mu_{\mathrm{High}}(x)$
(`arXiv:2306.09583v1`, Fuzzy Membership Functions and Algorithm 3): equals `0` for `x ≤ b`,
interpolates linearly from `0` to `1` on `(b, c)`, and equals `1` for `x ≥ c`. -/
noncomputable def muHigh (b c x : ℝ) : ℝ :=
  if x ≤ b then 0 else if x < c then (x - b) / (c - b) else 1

/-! ### Witnesses for the Printed Piecewise Guard of $\mu_{\mathrm{Medium}}$ -/

/-- For every `b < c` and every `x ∈ [b, c)`, both the first branch (`x ≤ a ∨ b ≤ x`, value `0`)
and third branch (`b ≤ x ∧ x < c`, value `(c - x) / (c - b)`) of the printed formula for
$\mu_{\mathrm{Medium}}$ (`arXiv:2306.09583v1`, Fuzzy Membership Functions and Algorithm 3) are
active simultaneously and disagree strictly. -/
theorem muMed_literal_branch_conflict {a b c x : ℝ} (hbc : b < c)
    (hxb : b ≤ x) (hxc : x < c) :
    (x ≤ a ∨ b ≤ x) ∧ (b ≤ x ∧ x < c) ∧ (0 : ℝ) ≠ (c - x) / (c - b) := by
  have hnum : 0 < c - x := sub_pos.mpr hxc
  have hden : 0 < c - b := sub_pos.mpr hbc
  exact ⟨Or.inr hxb, ⟨hxb, hxc⟩, ne_of_lt (div_pos hnum hden)⟩

/-- At the triangle peak `x = b` (`b < c`), the third branch in Algorithm 3 evaluates to `1`
whereas the overlapping first branch (`x ≥ b`) evaluates to `0`. -/
theorem muMed_literal_peak_conflict {b c : ℝ} (hbc : b < c) :
    (c - b) / (c - b) = 1 ∧ (0 : ℝ) ≠ (c - b) / (c - b) := by
  have hne : c - b ≠ 0 := sub_ne_zero.mpr (ne_of_gt hbc)
  exact ⟨div_self hne, by rw [div_self hne]; norm_num⟩

/-- Under sequential evaluation of the printed formula (`muMedLiteralSeq`), the guard `b ≤ x` in the
first clause makes the third clause unreachable and forces `muMedLiteralSeq a b c x = 0` for all
`x ≥ b`. -/
theorem muMedLiteralSeq_eq_zero_of_ge {a b c x : ℝ} (hbx : b ≤ x) :
    muMedLiteralSeq a b c x = 0 := by
  simp [muMedLiteralSeq, hbx]

/-- Under sequential evaluation of the printed formula, `muMedLiteralSeq a b c x` is strictly less
than `1` for every `x : ℝ`, so full membership `1` is never attained. -/
theorem muMedLiteralSeq_lt_one {a b c x : ℝ} (hab : a < b) :
    muMedLiteralSeq a b c x < 1 := by
  unfold muMedLiteralSeq
  split_ifs with h1 h2
  · norm_num
  · rw [div_lt_one (sub_pos.mpr hab)]
    linarith
  · push Not at h1
    linarith
  · norm_num

/-- Under sequential evaluation of the printed formula (`arXiv:2306.09583v1`, Fuzzy Membership
Functions and Algorithm 3), `muMedLiteralSeq` is discontinuous at `x = b` whenever `a < b`:
approaching `b` from the left yields values close to `1`, while the value at `b` is `0`. -/
theorem not_continuousAt_muMedLiteralSeq {a b c : ℝ} (hab : a < b) :
    ¬ ContinuousAt (muMedLiteralSeq a b c) b := by
  intro hcont
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hclose⟩ := hcont (1 / 2) (by norm_num)
  set ε : ℝ := min (δ / 2) ((b - a) / 4)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le_ba : ε ≤ (b - a) / 4 := min_le_right _ _
  have hdist : dist (b - ε) b < δ := by
    rw [Real.dist_eq]
    have hsub : b - ε - b = -ε := by ring
    rw [hsub, abs_neg, abs_of_pos hε_pos]
    exact hε_lt_δ
  have hval_at_b : muMedLiteralSeq a b c b = 0 := muMedLiteralSeq_eq_zero_of_ge le_rfl
  have hval_left : muMedLiteralSeq a b c (b - ε) = (b - ε - a) / (b - a) := by
    unfold muMedLiteralSeq
    have h1 : ¬ (b - ε ≤ a ∨ b ≤ b - ε) := by
      push Not
      exact ⟨by linarith, by linarith⟩
    have h2 : b - ε < b := by linarith
    simp only [h1, h2, ↓reduceIte]
  have hspec := hclose hdist
  rw [hval_at_b, hval_left, Real.dist_eq, sub_zero] at hspec
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hge : (3 / 4 : ℝ) ≤ (b - ε - a) / (b - a) := by
    rw [le_div_iff₀ hba_pos]
    linarith
  have habs_ge : (3 / 4 : ℝ) ≤ |(b - ε - a) / (b - a)| :=
    hge.trans (le_abs_self _)
  linarith

/-! ### Closed-Form Identities, Bounds, Monotonicity, and Continuity -/

/-- Closed-form clamping identity for `muLow` when `a < c`. -/
theorem muLow_eq_clamp {a c : ℝ} (hac : a < c) (x : ℝ) :
    muLow a c x = max 0 (min 1 ((c - x) / (c - a))) := by
  have hca : 0 < c - a := sub_pos.mpr hac
  unfold muLow
  split_ifs with h1 h2
  · have hge : 1 ≤ (c - x) / (c - a) := (one_le_div hca).mpr (by linarith)
    rw [min_eq_left hge, max_eq_right (by norm_num)]
  · have hlt1 : (c - x) / (c - a) ≤ 1 := (div_le_one hca).mpr (by linarith)
    have hge0 : 0 ≤ (c - x) / (c - a) := div_nonneg (by linarith) hca.le
    rw [min_eq_right hlt1, max_eq_right hge0]
  · have hle0 : (c - x) / (c - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hca.le
    rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]

/-- Closed-form clamping identity for `muHigh` when `b < c`. -/
theorem muHigh_eq_clamp {b c : ℝ} (hbc : b < c) (x : ℝ) :
    muHigh b c x = max 0 (min 1 ((x - b) / (c - b))) := by
  have hcb : 0 < c - b := sub_pos.mpr hbc
  unfold muHigh
  split_ifs with h1 h2
  · have hle0 : (x - b) / (c - b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hcb.le
    rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
  · have hlt1 : (x - b) / (c - b) ≤ 1 := (div_le_one hcb).mpr (by linarith)
    have hge0 : 0 ≤ (x - b) / (c - b) := div_nonneg (by linarith) hcb.le
    rw [min_eq_right hlt1, max_eq_right hge0]
  · have hge1 : 1 ≤ (x - b) / (c - b) := (one_le_div hcb).mpr (by linarith)
    rw [min_eq_left hge1, max_eq_right (by norm_num)]

/-- Closed-form triangular identity for `muMed` when `a < b < c`. -/
theorem muMed_eq_max_min {a b c : ℝ} (hab : a < b) (hbc : b < c) (x : ℝ) :
    muMed a b c x = max 0 (min ((x - a) / (b - a)) ((c - x) / (c - b))) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcb : 0 < c - b := sub_pos.mpr hbc
  unfold muMed
  split_ifs with h1 h2
  · rcases h1 with hxa | hcx
    · have hle : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
      exact (max_eq_left ((min_le_left _ _).trans hle)).symm
    · have hle : (c - x) / (c - b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hcb.le
      exact (max_eq_left ((min_le_right _ _).trans hle)).symm
  · push Not at h1
    have hleft_le : (x - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
    have hright_ge : 1 ≤ (c - x) / (c - b) := (one_le_div hcb).mpr (by linarith)
    have hleft_ge : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith) hba.le
    rw [min_eq_left (hleft_le.trans hright_ge), max_eq_right hleft_ge]
  · push Not at h1 h2
    have hleft_ge : 1 ≤ (x - a) / (b - a) := (one_le_div hba).mpr (by linarith)
    have hright_le : (c - x) / (c - b) ≤ 1 := (div_le_one hcb).mpr (by linarith)
    have hright_ge : 0 ≤ (c - x) / (c - b) := div_nonneg (by linarith) hcb.le
    rw [min_eq_right (hright_le.trans hleft_ge), max_eq_right hright_ge]

/-- `muLow a c x` lies in `[0, 1]` whenever `a < c`. -/
theorem muLow_mem_Icc {a c : ℝ} (hac : a < c) (x : ℝ) :
    muLow a c x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [muLow_eq_clamp hac]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `muHigh b c x` lies in `[0, 1]` whenever `b < c`. -/
theorem muHigh_mem_Icc {b c : ℝ} (hbc : b < c) (x : ℝ) :
    muHigh b c x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [muHigh_eq_clamp hbc]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `muMed a b c x` lies in `[0, 1]` whenever `a < b < c`. -/
theorem muMed_mem_Icc {a b c : ℝ} (hab : a < b) (hbc : b < c) (x : ℝ) :
    muMed a b c x ∈ Set.Icc (0 : ℝ) 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcb : 0 < c - b := sub_pos.mpr hbc
  unfold muMed
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · push Not at h1
    exact ⟨div_nonneg (by linarith) hba.le, (div_le_one hba).mpr (by linarith)⟩
  · push Not at h1 h2
    exact ⟨div_nonneg (by linarith) hcb.le, (div_le_one hcb).mpr (by linarith)⟩

/-- Boundary values of `muLow`. -/
theorem muLow_of_le {a c x : ℝ} (h : x ≤ a) : muLow a c x = 1 := by
  simp [muLow, h]

/-- Right-tail zero value of `muLow`. -/
theorem muLow_of_ge {a c x : ℝ} (hac : a < c) (h : c ≤ x) : muLow a c x = 0 := by
  have h1 : ¬ x ≤ a := by linarith
  have h2 : ¬ x < c := not_lt.mpr h
  simp [muLow, h1, h2]

/-- Boundary value of `muMed` on the left tail `x ≤ a`. -/
theorem muMed_of_le {a b c x : ℝ} (h : x ≤ a) : muMed a b c x = 0 := by
  simp [muMed, h]

/-- Boundary value of `muMed` on the right tail `c ≤ x`. -/
theorem muMed_of_ge {a b c x : ℝ} (h : c ≤ x) : muMed a b c x = 0 := by
  simp [muMed, h]

/-- Peak value `muMed a b c b = 1` for `a < b < c`. -/
theorem muMed_peak {a b c : ℝ} (hab : a < b) (hbc : b < c) : muMed a b c b = 1 := by
  have h1 : ¬ (b ≤ a ∨ c ≤ b) := by
    push Not
    exact ⟨hab, hbc⟩
  have hne : c - b ≠ 0 := sub_ne_zero.mpr (ne_of_gt hbc)
  simp [muMed, h1, div_self hne]

/-- Unique maximum characterization of `muMed`: `muMed a b c x = 1 ↔ x = b`. -/
theorem muMed_eq_one_iff {a b c : ℝ} (hab : a < b) (hbc : b < c) (x : ℝ) :
    muMed a b c x = 1 ↔ x = b := by
  constructor
  · intro h
    have hba : 0 < b - a := sub_pos.mpr hab
    have hcb : 0 < c - b := sub_pos.mpr hbc
    unfold muMed at h
    split_ifs at h with h1 h2
    · norm_num at h
    · push Not at h1
      rw [div_eq_one_iff_eq hba.ne'] at h
      linarith
    · push Not at h1 h2
      rw [div_eq_one_iff_eq hcb.ne'] at h
      linarith
  · rintro rfl
    exact muMed_peak hab hbc

/-- Left-tail zero value of `muHigh`. -/
theorem muHigh_of_le {b c x : ℝ} (h : x ≤ b) : muHigh b c x = 0 := by
  simp [muHigh, h]

/-- Right-tail unit value of `muHigh`. -/
theorem muHigh_of_ge {b c x : ℝ} (hbc : b < c) (h : c ≤ x) : muHigh b c x = 1 := by
  have h1 : ¬ x ≤ b := by linarith
  have h2 : ¬ x < c := not_lt.mpr h
  simp [muHigh, h1, h2]

/-- `muLow a c` is continuous on `ℝ` whenever `a < c`. -/
@[fun_prop]
theorem continuous_muLow {a c : ℝ} (hac : a < c) : Continuous (muLow a c) := by
  have heq : muLow a c = fun x ↦ max 0 (min 1 ((c - x) / (c - a))) :=
    funext (muLow_eq_clamp hac)
  rw [heq]
  exact continuous_const.max
    (continuous_const.min ((continuous_const.sub continuous_id).div_const (c - a)))

/-- `muHigh b c` is continuous on `ℝ` whenever `b < c`. -/
@[fun_prop]
theorem continuous_muHigh {b c : ℝ} (hbc : b < c) : Continuous (muHigh b c) := by
  have heq : muHigh b c = fun x ↦ max 0 (min 1 ((x - b) / (c - b))) :=
    funext (muHigh_eq_clamp hbc)
  rw [heq]
  exact continuous_const.max
    (continuous_const.min ((continuous_id.sub continuous_const).div_const (c - b)))

/-- `muMed a b c` is continuous on `ℝ` whenever `a < b < c`. -/
@[fun_prop]
theorem continuous_muMed {a b c : ℝ} (hab : a < b) (hbc : b < c) : Continuous (muMed a b c) := by
  have heq : muMed a b c = fun x ↦ max 0 (min ((x - a) / (b - a)) ((c - x) / (c - b))) :=
    funext (muMed_eq_max_min hab hbc)
  rw [heq]
  exact continuous_const.max
    (((continuous_id.sub continuous_const).div_const (b - a)).min
      ((continuous_const.sub continuous_id).div_const (c - b)))

/-- `muLow a c` is antitone on `ℝ` when `a < c`. -/
theorem antitone_muLow {a c : ℝ} (hac : a < c) : Antitone (muLow a c) := by
  intro x y hxy
  rw [muLow_eq_clamp hac, muLow_eq_clamp hac]
  have hca : 0 < c - a := sub_pos.mpr hac
  have hdiv : (c - y) / (c - a) ≤ (c - x) / (c - a) :=
    div_le_div_of_nonneg_right (by linarith) hca.le
  exact max_le_max_left 0 (min_le_min_left 1 hdiv)

/-- `muHigh b c` is monotone on `ℝ` when `b < c`. -/
theorem monotone_muHigh {b c : ℝ} (hbc : b < c) : Monotone (muHigh b c) := by
  intro x y hxy
  rw [muHigh_eq_clamp hbc, muHigh_eq_clamp hbc]
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hdiv : (x - b) / (c - b) ≤ (y - b) / (c - b) :=
    div_le_div_of_nonneg_right (by linarith) hcb.le
  exact max_le_max_left 0 (min_le_min_left 1 hdiv)

/-- `muLow a c` is strictly antitone on `[a, c]`. -/
theorem strictAntiOn_muLow {a c : ℝ} (hac : a < c) : StrictAntiOn (muLow a c) (Set.Icc a c) := by
  intro x hx y hy hxy
  have hca : 0 < c - a := sub_pos.mpr hac
  have hx_eq : muLow a c x = (c - x) / (c - a) := by
    rw [muLow_eq_clamp hac]
    have h1 : (c - x) / (c - a) ≤ 1 := (div_le_one hca).mpr (by linarith [hx.1])
    have h0 : 0 ≤ (c - x) / (c - a) := div_nonneg (by linarith [hx.2]) hca.le
    rw [min_eq_right h1, max_eq_right h0]
  have hy_eq : muLow a c y = (c - y) / (c - a) := by
    rw [muLow_eq_clamp hac]
    have h1 : (c - y) / (c - a) ≤ 1 := (div_le_one hca).mpr (by linarith [hy.1])
    have h0 : 0 ≤ (c - y) / (c - a) := div_nonneg (by linarith [hy.2]) hca.le
    rw [min_eq_right h1, max_eq_right h0]
  rw [hx_eq, hy_eq]
  exact div_lt_div_of_pos_right (by linarith) hca

/-- `muHigh b c` is strictly monotone on `[b, c]`. -/
theorem strictMonoOn_muHigh {b c : ℝ} (hbc : b < c) :
    StrictMonoOn (muHigh b c) (Set.Icc b c) := by
  intro x hx y hy hxy
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hx_eq : muHigh b c x = (x - b) / (c - b) := by
    rw [muHigh_eq_clamp hbc]
    have h1 : (x - b) / (c - b) ≤ 1 := (div_le_one hcb).mpr (by linarith [hx.2])
    have h0 : 0 ≤ (x - b) / (c - b) := div_nonneg (by linarith [hx.1]) hcb.le
    rw [min_eq_right h1, max_eq_right h0]
  have hy_eq : muHigh b c y = (y - b) / (c - b) := by
    rw [muHigh_eq_clamp hbc]
    have h1 : (y - b) / (c - b) ≤ 1 := (div_le_one hcb).mpr (by linarith [hy.2])
    have h0 : 0 ≤ (y - b) / (c - b) := div_nonneg (by linarith [hy.1]) hcb.le
    rw [min_eq_right h1, max_eq_right h0]
  rw [hx_eq, hy_eq]
  exact div_lt_div_of_pos_right (by linarith) hcb

/-- `muMed a b c` is strictly monotone on the left leg `[a, b]`. -/
theorem strictMonoOn_muMed_left {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    StrictMonoOn (muMed a b c) (Set.Icc a b) := by
  intro x hx y hy hxy
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have eval_left : ∀ z ∈ Set.Icc a b, muMed a b c z = (z - a) / (b - a) := by
    intro z hz
    rw [muMed_eq_max_min hab hbc]
    have hle1 : (z - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith [hz.2])
    have hge1 : 1 ≤ (c - z) / (c - b) := (one_le_div hcb).mpr (by linarith [hz.2])
    have hge0 : 0 ≤ (z - a) / (b - a) := div_nonneg (by linarith [hz.1]) hba.le
    rw [min_eq_left (hle1.trans hge1), max_eq_right hge0]
  rw [eval_left x hx, eval_left y hy]
  exact div_lt_div_of_pos_right (by linarith) hba

/-- `muMed a b c` is strictly antitone on the right leg `[b, c]`. -/
theorem strictAntiOn_muMed_right {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    StrictAntiOn (muMed a b c) (Set.Icc b c) := by
  intro x hx y hy hxy
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have eval_right : ∀ z ∈ Set.Icc b c, muMed a b c z = (c - z) / (c - b) := by
    intro z hz
    rw [muMed_eq_max_min hab hbc]
    have hge1 : 1 ≤ (z - a) / (b - a) := (one_le_div hba).mpr (by linarith [hz.1])
    have hle1 : (c - z) / (c - b) ≤ 1 := (div_le_one hcb).mpr (by linarith [hz.1])
    have hge0 : 0 ≤ (c - z) / (c - b) := div_nonneg (by linarith [hz.2]) hcb.le
    rw [min_eq_right (hle1.trans hge1), max_eq_right hge0]
  rw [eval_right x hx, eval_right y hy]
  exact div_lt_div_of_pos_right (by linarith) hcb

/-! ### Three-Set Triangular Fuzzy Specification & Ruspini Partition -/

/-- Parameters of a 3-set (Low, Medium, High) triangular/shoulder fuzzy membership system
(`arXiv:2306.09583v1`, 3-set fuzzy inference and Fuzzy Membership Functions). -/
@[ext]
structure TriangularFuzzySpec where
  /-- Left knot of `Low`. -/
  aLow : ℝ
  /-- Right knot of `Low`. -/
  cLow : ℝ
  /-- Left knot of `Medium`. -/
  aMed : ℝ
  /-- Peak knot of `Medium`. -/
  bMed : ℝ
  /-- Right knot of `Medium`. -/
  cMed : ℝ
  /-- Left knot of `High`. -/
  bHigh : ℝ
  /-- Right knot of `High`. -/
  cHigh : ℝ
  /-- Ordering `aLow < cLow`. -/
  aLow_lt_cLow : aLow < cLow
  /-- Ordering `aMed < bMed`. -/
  aMed_lt_bMed : aMed < bMed
  /-- Ordering `bMed < cMed`. -/
  bMed_lt_cMed : bMed < cMed
  /-- Ordering `bHigh < cHigh`. -/
  bHigh_lt_cHigh : bHigh < cHigh

namespace TriangularFuzzySpec

/-- Evaluate the `Low` membership function of `spec`. -/
noncomputable def low (spec : TriangularFuzzySpec) (x : ℝ) : ℝ :=
  muLow spec.aLow spec.cLow x

/-- Evaluate the `Medium` membership function of `spec`. -/
noncomputable def medium (spec : TriangularFuzzySpec) (x : ℝ) : ℝ :=
  muMed spec.aMed spec.bMed spec.cMed x

/-- Evaluate the `High` membership function of `spec`. -/
noncomputable def high (spec : TriangularFuzzySpec) (x : ℝ) : ℝ :=
  muHigh spec.bHigh spec.cHigh x

/-- Fuzzification vector `(μ_Low(x), μ_Medium(x), μ_High(x))` (`arXiv:2306.09583v1`, 3-set
fuzzification). -/
noncomputable def memberships (spec : TriangularFuzzySpec) (x : ℝ) : Fin 3 → ℝ :=
  ![spec.low x, spec.medium x, spec.high x]

/-- The `0`-th entry of `spec.memberships x` is `spec.low x`. -/
@[simp]
theorem memberships_zero (spec : TriangularFuzzySpec) (x : ℝ) :
    spec.memberships x 0 = spec.low x := by
  rfl

/-- The `1`-st entry of `spec.memberships x` is `spec.medium x`. -/
@[simp]
theorem memberships_one (spec : TriangularFuzzySpec) (x : ℝ) :
    spec.memberships x 1 = spec.medium x := by
  rfl

/-- The `2`-nd entry of `spec.memberships x` is `spec.high x`. -/
@[simp]
theorem memberships_two (spec : TriangularFuzzySpec) (x : ℝ) :
    spec.memberships x 2 = spec.high x := by
  rfl

/-- Every entry of `spec.memberships x` lies in `[0, 1]`. -/
theorem memberships_mem_Icc (spec : TriangularFuzzySpec) (x : ℝ) (j : Fin 3) :
    spec.memberships x j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases j
  · exact muLow_mem_Icc spec.aLow_lt_cLow x
  · exact muMed_mem_Icc spec.aMed_lt_bMed spec.bMed_lt_cMed x
  · exact muHigh_mem_Icc spec.bHigh_lt_cHigh x

/-- Construct an aligned 3-set Ruspini triangular partition from knots `a < b < c`. -/
def ruspini (a b c : ℝ) (hab : a < b) (hbc : b < c) : TriangularFuzzySpec where
  aLow := a
  cLow := b
  aMed := a
  bMed := b
  cMed := c
  bHigh := b
  cHigh := c
  aLow_lt_cLow := hab
  aMed_lt_bMed := hab
  bMed_lt_cMed := hbc
  bHigh_lt_cHigh := hbc

/-- Low membership function of an aligned Ruspini partition. -/
@[simp]
theorem ruspini_low {a b c : ℝ} (hab : a < b) (hbc : b < c) (x : ℝ) :
    (ruspini a b c hab hbc).low x = muLow a b x := by
  rfl

/-- Medium membership function of an aligned Ruspini partition. -/
@[simp]
theorem ruspini_medium {a b c : ℝ} (hab : a < b) (hbc : b < c) (x : ℝ) :
    (ruspini a b c hab hbc).medium x = muMed a b c x := by
  rfl

/-- High membership function of an aligned Ruspini partition. -/
@[simp]
theorem ruspini_high {a b c : ℝ} (hab : a < b) (hbc : b < c) (x : ℝ) :
    (ruspini a b c hab hbc).high x = muHigh b c x := by
  rfl

/-- Partition-of-unity identity for an aligned 3-set Ruspini triangular partition. -/
theorem ruspini_sum_eq_one {a b c : ℝ} (hab : a < b) (hbc : b < c) (x : ℝ) :
    (ruspini a b c hab hbc).low x + (ruspini a b c hab hbc).medium x +
      (ruspini a b c hab hbc).high x = 1 := by
  simp only [ruspini, low, medium, high, muLow, muMed, muHigh]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc.ne'
  by_cases hxa : x ≤ a
  · have hxb : x ≤ b := hxa.trans hab.le
    simp [hxa, hxb]
  · push Not at hxa
    by_cases hxb : x < b
    · have hxc : ¬ c ≤ x := by linarith
      have hxble : x ≤ b := hxb.le
      simp only [not_le.mpr hxa, ↓reduceIte, hxb, hxc, or_self, hxble, add_zero]
      field_simp [hba]
      ring
    · push Not at hxb
      by_cases hxc : x < c
      · have hxa' : ¬ x ≤ a := by linarith
        have hxb' : ¬ x < b := not_lt.mpr hxb
        have hcx' : ¬ c ≤ x := not_le.mpr hxc
        by_cases heq : x = b
        · subst heq
          simp only [hxa', hxb', hcx', or_self, ↓reduceIte, le_refl, zero_add, add_zero]
          exact div_self hcb
        · have hbx_lt : b < x := lt_of_le_of_ne hxb (Ne.symm heq)
          have hxb_not_le : ¬ x ≤ b := not_le.mpr hbx_lt
          simp only [hxa', hxb', hcx', or_self, ↓reduceIte, hxb_not_le, hxc, zero_add]
          field_simp [hcb]
          ring
      · push Not at hxc
        have hxa' : ¬ x ≤ a := by linarith
        have hxb' : ¬ x < b := by linarith
        have hxb_not_le : ¬ x ≤ b := by linarith
        have hxc' : ¬ x < c := not_lt.mpr hxc
        simp [hxa', hxb', hxc, hxb_not_le, hxc']

/-- Sum form of the Ruspini partition-of-unity identity over `Fin 3`. -/
theorem sum_ruspini_memberships_eq_one {a b c : ℝ} (hab : a < b) (hbc : b < c) (x : ℝ) :
    ∑ j : Fin 3, (ruspini a b c hab hbc).memberships x j = 1 := by
  simp only [Fin.sum_univ_three, memberships, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact ruspini_sum_eq_one hab hbc x

end TriangularFuzzySpec

/-! ### Centroid Defuzzification -/

/-- Discrete centroid defuzzification formula $R_i = \frac{\sum_{j \in s} y_j \mu_j}{\sum_{j \in s}
\mu_j}$ (`arXiv:2306.09583v1`, 3-set fuzzy inference defuzzification equation). Well-definedness
requires `0 < ∑ j ∈ s, μ j`. -/
noncomputable def centroidDefuzz {ι : Type*} (s : Finset ι) (y μ : ι → ℝ) : ℝ :=
  (∑ j ∈ s, y j * μ j) / (∑ j ∈ s, μ j)

/-- Bridge to Mathlib's canonical `Finset.centerMass`: `centroidDefuzz s y μ = s.centerMass μ y`. -/
theorem centroidDefuzz_eq_centerMass {ι : Type*} (s : Finset ι) (y μ : ι → ℝ) :
    centroidDefuzz s y μ = s.centerMass μ y := by
  unfold centroidDefuzz Finset.centerMass
  rw [smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- When all membership degrees are nonnegative with strictly positive total mass, the centroid
defuzzification lies in the convex hull of the consequent scores (`Finset.centerMass_mem_convexHull`
bridge). -/
theorem centroidDefuzz_mem_convexHull {ι : Type*} {s : Finset ι} {y μ : ι → ℝ} {S : Set ℝ}
    (hμ : ∀ j ∈ s, 0 ≤ μ j) (hsum : 0 < ∑ j ∈ s, μ j) (hy : ∀ j ∈ s, y j ∈ S) :
    centroidDefuzz s y μ ∈ convexHull ℝ S := by
  rw [centroidDefuzz_eq_centerMass]
  exact s.centerMass_mem_convexHull hμ hsum hy

/-- Lower bound: if `m ≤ y j` for all `j ∈ s`, then `m ≤ centroidDefuzz s y μ`. -/
theorem le_centroidDefuzz {ι : Type*} {s : Finset ι} {y μ : ι → ℝ} {m : ℝ}
    (hμ : ∀ j ∈ s, 0 ≤ μ j) (hsum : 0 < ∑ j ∈ s, μ j) (hm : ∀ j ∈ s, m ≤ y j) :
    m ≤ centroidDefuzz s y μ := by
  unfold centroidDefuzz
  rw [le_div_iff₀ hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hm j hj) (hμ j hj)

/-- Upper bound: if `y j ≤ M` for all `j ∈ s`, then `centroidDefuzz s y μ ≤ M`. -/
theorem centroidDefuzz_le {ι : Type*} {s : Finset ι} {y μ : ι → ℝ} {M : ℝ}
    (hμ : ∀ j ∈ s, 0 ≤ μ j) (hsum : 0 < ∑ j ∈ s, μ j) (hM : ∀ j ∈ s, y j ≤ M) :
    centroidDefuzz s y μ ≤ M := by
  unfold centroidDefuzz
  rw [div_le_iff₀ hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hM j hj) (hμ j hj)

/-- Range containment: `centroidDefuzz s y μ ∈ [m, M]` whenever `y j ∈ [m, M]` for all `j ∈ s`. -/
theorem centroidDefuzz_mem_Icc {ι : Type*} {s : Finset ι} {y μ : ι → ℝ} {m M : ℝ}
    (hμ : ∀ j ∈ s, 0 ≤ μ j) (hsum : 0 < ∑ j ∈ s, μ j) (hy : ∀ j ∈ s, y j ∈ Set.Icc m M) :
    centroidDefuzz s y μ ∈ Set.Icc m M :=
  ⟨le_centroidDefuzz hμ hsum fun j hj ↦ (hy j hj).1,
    centroidDefuzz_le hμ hsum fun j hj ↦ (hy j hj).2⟩

/-- Positive scale invariance of centroid defuzzification in the membership weights. -/
theorem centroidDefuzz_scale {ι : Type*} (s : Finset ι) (y μ : ι → ℝ) {c : ℝ} (hc : c ≠ 0) :
    centroidDefuzz s y (fun j ↦ c * μ j) = centroidDefuzz s y μ := by
  unfold centroidDefuzz
  have hnum : ∑ j ∈ s, y j * (c * μ j) = c * ∑ j ∈ s, y j * μ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hden : ∑ j ∈ s, c * μ j = c * ∑ j ∈ s, μ j := by
    rw [← Finset.mul_sum]
  rw [hnum, hden, mul_div_mul_left _ _ hc]

/-- Affine equivariance of centroid defuzzification in the consequent values when `∑ μ ≠ 0`. -/
theorem centroidDefuzz_affine {ι : Type*} (s : Finset ι) (y μ : ι → ℝ) (α β : ℝ)
    (hsum : ∑ j ∈ s, μ j ≠ 0) :
    centroidDefuzz s (fun j ↦ α * y j + β) μ = α * centroidDefuzz s y μ + β := by
  unfold centroidDefuzz
  have hnum : ∑ j ∈ s, (α * y j + β) * μ j =
      α * (∑ j ∈ s, y j * μ j) + β * (∑ j ∈ s, μ j) := by
    calc ∑ j ∈ s, (α * y j + β) * μ j
        = ∑ j ∈ s, (α * (y j * μ j) + β * μ j) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j ∈ s, α * (y j * μ j)) + ∑ j ∈ s, β * μ j := Finset.sum_add_distrib
      _ = α * (∑ j ∈ s, y j * μ j) + β * (∑ j ∈ s, μ j) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hnum, add_div, mul_div_assoc, mul_div_cancel_right₀ β hsum]

/-- Monotonicity of centroid defuzzification in the consequent scores. -/
@[gcongr]
theorem centroidDefuzz_mono_consequent {ι : Type*} {s : Finset ι} {y₁ y₂ μ : ι → ℝ}
    (hμ : ∀ j ∈ s, 0 ≤ μ j) (hsum : 0 < ∑ j ∈ s, μ j) (hy : ∀ j ∈ s, y₁ j ≤ y₂ j) :
    centroidDefuzz s y₁ μ ≤ centroidDefuzz s y₂ μ := by
  unfold centroidDefuzz
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hy j hj) (hμ j hj))
    hsum.le

/-- When memberships form a partition of unity (`∑ j ∈ s, μ j = 1`), centroid defuzzification
reduces directly to the weighted sum `∑ j ∈ s, y j * μ j`. -/
theorem centroidDefuzz_eq_sum_of_sum_eq_one {ι : Type*} {s : Finset ι} {y μ : ι → ℝ}
    (hsum : ∑ j ∈ s, μ j = 1) :
    centroidDefuzz s y μ = ∑ j ∈ s, y j * μ j := by
  unfold centroidDefuzz
  rw [hsum, div_one]

/-! ### Three-Set Fuzzy Inference System -/

/-- Three-set centroid fuzzy inference system mapping crisp feature value `x` to crisp relevance
score `R` using Rules 1–3 and centroid defuzzification (`arXiv:2306.09583v1`) with consequent
scores `yLow`, `yMed`, `yHigh`. -/
noncomputable def fuzzyInference3 (spec : TriangularFuzzySpec)
    (yLow yMed yHigh x : ℝ) : ℝ :=
  centroidDefuzz Finset.univ ![yLow, yMed, yHigh] (spec.memberships x)

/-- Explicit linear-combination form of `fuzzyInference3` on an aligned Ruspini partition. -/
theorem fuzzyInference3_ruspini_eq {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (yLow yMed yHigh x : ℝ) :
    fuzzyInference3 (TriangularFuzzySpec.ruspini a b c hab hbc) yLow yMed yHigh x =
      yLow * muLow a b x + yMed * muMed a b c x + yHigh * muHigh b c x := by
  unfold fuzzyInference3
  rw [centroidDefuzz_eq_sum_of_sum_eq_one
    (TriangularFuzzySpec.sum_ruspini_memberships_eq_one hab hbc x)]
  simp [Fin.sum_univ_three, TriangularFuzzySpec.memberships, TriangularFuzzySpec.ruspini,
    TriangularFuzzySpec.low, TriangularFuzzySpec.medium, TriangularFuzzySpec.high]

/-- On an aligned Ruspini partition with `yLow ≤ yMed ≤ yHigh`, `fuzzyInference3` maps `ℝ` into
`[yLow, yHigh]`. -/
theorem fuzzyInference3_ruspini_mem_Icc {a b c : ℝ} (hab : a < b) (hbc : b < c)
    {yLow yMed yHigh : ℝ} (h12 : yLow ≤ yMed) (h23 : yMed ≤ yHigh) (x : ℝ) :
    fuzzyInference3 (TriangularFuzzySpec.ruspini a b c hab hbc) yLow yMed yHigh x ∈
      Set.Icc yLow yHigh := by
  unfold fuzzyInference3
  refine centroidDefuzz_mem_Icc (fun j _ ↦ ?_) ?_ (fun j _ ↦ ?_)
  · exact (TriangularFuzzySpec.memberships_mem_Icc _ x j).1
  · rw [TriangularFuzzySpec.sum_ruspini_memberships_eq_one hab hbc x]
    norm_num
  · fin_cases j
    · exact ⟨le_rfl, h12.trans h23⟩
    · exact ⟨h12, h23⟩
    · exact ⟨h12.trans h23, le_rfl⟩

/-- Continuity of `fuzzyInference3` on an aligned Ruspini partition. -/
@[fun_prop]
theorem continuous_fuzzyInference3_ruspini {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (yLow yMed yHigh : ℝ) :
    Continuous (fuzzyInference3 (TriangularFuzzySpec.ruspini a b c hab hbc) yLow yMed yHigh) := by
  have heq :
      fuzzyInference3 (TriangularFuzzySpec.ruspini a b c hab hbc) yLow yMed yHigh =
        fun x ↦ yLow * muLow a b x + yMed * muMed a b c x + yHigh * muHigh b c x :=
    funext (fuzzyInference3_ruspini_eq hab hbc yLow yMed yHigh)
  rw [heq]
  exact ((continuous_const.mul (continuous_muLow hab)).add
    (continuous_const.mul (continuous_muMed hab hbc))).add
    (continuous_const.mul (continuous_muHigh hbc))

/-- Explicit affine formula for `fuzzyInference3` on the left interval `[a, b]` of a Ruspini
partition. -/
private theorem fuzzyInference3_ruspini_left {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (yLow yMed yHigh : ℝ) {x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    fuzzyInference3 (TriangularFuzzySpec.ruspini a b c hab hbc) yLow yMed yHigh x =
      yLow + (yMed - yLow) * ((x - a) / (b - a)) := by
  rw [fuzzyInference3_ruspini_eq hab hbc]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hL : muLow a b x = (b - x) / (b - a) := by
    rw [muLow_eq_clamp hab]
    have hle1 : (b - x) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
    have hge0 : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith) hba.le
    rw [min_eq_right hle1, max_eq_right hge0]
  have hM : muMed a b c x = (x - a) / (b - a) := by
    rw [muMed_eq_max_min hab hbc]
    have hle1 : (x - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
    have hge1 : 1 ≤ (c - x) / (c - b) := (one_le_div hcb).mpr (by linarith)
    have hge0 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith) hba.le
    rw [min_eq_left (hle1.trans hge1), max_eq_right hge0]
  have hH : muHigh b c x = 0 := muHigh_of_le hxb
  rw [hL, hM, hH]
  have hba_ne : b - a ≠ 0 := hba.ne'
  field_simp [hba_ne]
  ring

/-- Explicit affine formula for `fuzzyInference3` on the right interval `[b, c]` of a Ruspini
partition. -/
private theorem fuzzyInference3_ruspini_right {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (yLow yMed yHigh : ℝ) {x : ℝ} (hbx : b ≤ x) (hxc : x ≤ c) :
    fuzzyInference3 (TriangularFuzzySpec.ruspini a b c hab hbc) yLow yMed yHigh x =
      yMed + (yHigh - yMed) * ((x - b) / (c - b)) := by
  rw [fuzzyInference3_ruspini_eq hab hbc]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hL : muLow a b x = 0 := muLow_of_ge hab hbx
  have hM : muMed a b c x = (c - x) / (c - b) := by
    rw [muMed_eq_max_min hab hbc]
    have hge1 : 1 ≤ (x - a) / (b - a) := (one_le_div hba).mpr (by linarith)
    have hle1 : (c - x) / (c - b) ≤ 1 := (div_le_one hcb).mpr (by linarith)
    have hge0 : 0 ≤ (c - x) / (c - b) := div_nonneg (by linarith) hcb.le
    rw [min_eq_right (hle1.trans hge1), max_eq_right hge0]
  have hH : muHigh b c x = (x - b) / (c - b) := by
    rw [muHigh_eq_clamp hbc]
    have hle1 : (x - b) / (c - b) ≤ 1 := (div_le_one hcb).mpr (by linarith)
    have hge0 : 0 ≤ (x - b) / (c - b) := div_nonneg (by linarith) hcb.le
    rw [min_eq_right hle1, max_eq_right hge0]
  rw [hL, hM, hH]
  have hcb_ne : c - b ≠ 0 := hcb.ne'
  field_simp [hcb_ne]
  ring

/-- On an aligned Ruspini partition with strictly ordered consequents `yLow < yMed < yHigh`, the
3-set centroid fuzzy inference function is strictly increasing on `[a, c]`. -/
theorem strictMonoOn_fuzzyInference3_ruspini {a b c : ℝ} (hab : a < b) (hbc : b < c)
    {yLow yMed yHigh : ℝ} (h12 : yLow < yMed) (h23 : yMed < yHigh) :
    StrictMonoOn (fuzzyInference3 (TriangularFuzzySpec.ruspini a b c hab hbc) yLow yMed yHigh)
      (Set.Icc a c) := by
  intro x hx y hy hxy
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcb : 0 < c - b := sub_pos.mpr hbc
  by_cases hyb : y ≤ b
  · have hxb : x ≤ b := hxy.le.trans hyb
    rw [fuzzyInference3_ruspini_left hab hbc yLow yMed yHigh hx.1 hxb,
      fuzzyInference3_ruspini_left hab hbc yLow yMed yHigh hy.1 hyb]
    have hdiv : (x - a) / (b - a) < (y - a) / (b - a) :=
      div_lt_div_of_pos_right (by linarith) hba
    have hmul : (yMed - yLow) * ((x - a) / (b - a)) < (yMed - yLow) * ((y - a) / (b - a)) :=
      mul_lt_mul_of_pos_left hdiv (sub_pos.mpr h12)
    linarith
  · push Not at hyb
    by_cases hbx : b ≤ x
    · rw [fuzzyInference3_ruspini_right hab hbc yLow yMed yHigh hbx hx.2,
        fuzzyInference3_ruspini_right hab hbc yLow yMed yHigh hyb.le hy.2]
      have hdiv : (x - b) / (c - b) < (y - b) / (c - b) :=
        div_lt_div_of_pos_right (by linarith) hcb
      have hmul : (yHigh - yMed) * ((x - b) / (c - b)) < (yHigh - yMed) * ((y - b) / (c - b)) :=
        mul_lt_mul_of_pos_left hdiv (sub_pos.mpr h23)
      linarith
    · push Not at hbx
      rw [fuzzyInference3_ruspini_left hab hbc yLow yMed yHigh hx.1 hbx.le,
        fuzzyInference3_ruspini_right hab hbc yLow yMed yHigh hyb.le hy.2]
      have hleft : (x - a) / (b - a) < 1 := (div_lt_one hba).mpr (by linarith)
      have hright : 0 < (y - b) / (c - b) := div_pos (by linarith) hcb
      have h1 : yLow + (yMed - yLow) * ((x - a) / (b - a)) < yMed := by
        nlinarith
      have h2 : yMed < yMed + (yHigh - yMed) * ((y - b) / (c - b)) := by
        nlinarith
      exact h1.trans h2

/-- On an aligned Ruspini partition with `yLow ≤ yMed ≤ yHigh`, `fuzzyInference3` is monotone on
all of `ℝ`. -/
theorem monotone_fuzzyInference3_ruspini {a b c : ℝ} (hab : a < b) (hbc : b < c)
    {yLow yMed yHigh : ℝ} (h12 : yLow ≤ yMed) (h23 : yMed ≤ yHigh) :
    Monotone (fuzzyInference3 (TriangularFuzzySpec.ruspini a b c hab hbc) yLow yMed yHigh) := by
  intro x y hxy
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have eval_le_a : ∀ z ≤ a,
      fuzzyInference3 (TriangularFuzzySpec.ruspini a b c hab hbc) yLow yMed yHigh z = yLow := by
    intro z hz
    rw [fuzzyInference3_ruspini_eq hab hbc, muLow_of_le hz, muMed_of_le hz,
      muHigh_of_le (hz.trans hab.le)]
    ring
  have eval_ge_c : ∀ z, c ≤ z →
      fuzzyInference3 (TriangularFuzzySpec.ruspini a b c hab hbc) yLow yMed yHigh z = yHigh := by
    intro z hz
    rw [fuzzyInference3_ruspini_eq hab hbc, muLow_of_ge hab (hbc.le.trans hz), muMed_of_ge hz,
      muHigh_of_ge hbc hz]
    ring
  by_cases hxa : x ≤ a
  · rw [eval_le_a x hxa]
    exact (fuzzyInference3_ruspini_mem_Icc hab hbc h12 h23 y).1
  · by_cases hcy : c ≤ y
    · rw [eval_ge_c y hcy]
      exact (fuzzyInference3_ruspini_mem_Icc hab hbc h12 h23 x).2
    · push Not at hxa hcy
      have hx_mem : x ∈ Set.Icc a c := ⟨hxa.le, (hxy.trans hcy.le)⟩
      have hy_mem : y ∈ Set.Icc a c := ⟨(hxa.le.trans hxy), hcy.le⟩
      by_cases hyb : y ≤ b
      · have hxb : x ≤ b := hxy.trans hyb
        rw [fuzzyInference3_ruspini_left hab hbc yLow yMed yHigh hx_mem.1 hxb,
          fuzzyInference3_ruspini_left hab hbc yLow yMed yHigh hy_mem.1 hyb]
        have hdiv : (x - a) / (b - a) ≤ (y - a) / (b - a) :=
          div_le_div_of_nonneg_right (by linarith) hba.le
        have hmul : (yMed - yLow) * ((x - a) / (b - a)) ≤ (yMed - yLow) * ((y - a) / (b - a)) :=
          mul_le_mul_of_nonneg_left hdiv (sub_nonneg.mpr h12)
        linarith
      · push Not at hyb
        by_cases hbx : b ≤ x
        · rw [fuzzyInference3_ruspini_right hab hbc yLow yMed yHigh hbx hx_mem.2,
            fuzzyInference3_ruspini_right hab hbc yLow yMed yHigh hyb.le hy_mem.2]
          have hdiv : (x - b) / (c - b) ≤ (y - b) / (c - b) :=
            div_le_div_of_nonneg_right (by linarith) hcb.le
          have hmul :
              (yHigh - yMed) * ((x - b) / (c - b)) ≤ (yHigh - yMed) * ((y - b) / (c - b)) :=
            mul_le_mul_of_nonneg_left hdiv (sub_nonneg.mpr h23)
          linarith
        · push Not at hbx
          rw [fuzzyInference3_ruspini_left hab hbc yLow yMed yHigh hx_mem.1 hbx.le,
            fuzzyInference3_ruspini_right hab hbc yLow yMed yHigh hyb.le hy_mem.2]
          have hleft : (x - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
          have hright : 0 ≤ (y - b) / (c - b) := div_nonneg (by linarith) hcb.le
          nlinarith

/-! ### Additive Relevance Function -/

/-- Additive relevance function $\mathrm{Relevance}(\mu_{\mathrm{MF}}(x_i)) = \sum_{j=1}^m
\mu_{\mathrm{MF}_j}(x_i)$ (`arXiv:2306.09583v1`, Relevance Function equation). -/
def additiveRelevance {ι : Type*} [Fintype ι] (μ : ι → ℝ) : ℝ :=
  ∑ j : ι, μ j

/-- Three-set specialization of `additiveRelevance`. -/
theorem additiveRelevance_fin_three (μ : Fin 3 → ℝ) :
    additiveRelevance μ = μ 0 + μ 1 + μ 2 := by
  unfold additiveRelevance
  rw [Fin.sum_univ_three]

/-- Nonnegativity of `additiveRelevance` when all memberships are nonnegative. -/
theorem additiveRelevance_nonneg {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) : 0 ≤ additiveRelevance μ :=
  Finset.sum_nonneg fun j _ ↦ hμ j

/-- Upper bound `additiveRelevance μ ≤ Fintype.card ι` when all memberships lie in `[0, 1]`. -/
theorem additiveRelevance_le_card {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : ∀ j, μ j ≤ 1) : additiveRelevance μ ≤ Fintype.card ι := by
  calc additiveRelevance μ
      = ∑ j : ι, μ j := rfl
    _ ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hμ j
    _ = Fintype.card ι := by simp

/-- Monotonicity of `additiveRelevance` with respect to the product partial order on `ι → ℝ`. -/
@[gcongr]
theorem additiveRelevance_mono {ι : Type*} [Fintype ι] {μ₁ μ₂ : ι → ℝ} (h : μ₁ ≤ μ₂) :
    additiveRelevance μ₁ ≤ additiveRelevance μ₂ :=
  Finset.sum_le_sum fun j _ ↦ h j

/-- Strict monotonicity of `additiveRelevance` with respect to the product partial order on `ι → ℝ`:
if `μ₁ ≤ μ₂` coordinatewise and `μ₁ j₀ < μ₂ j₀` for some fuzzy set `j₀`, then
`additiveRelevance μ₁ < additiveRelevance μ₂`. -/
theorem strictMono_additiveRelevance {ι : Type*} [Fintype ι] :
    StrictMono (additiveRelevance (ι := ι)) := by
  intro μ₁ μ₂ hlt
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp hlt
  have hex : ∃ j ∈ (Finset.univ : Finset ι), μ₁ j < μ₂ j := by
    by_contra hno
    push Not at hno
    apply hne
    funext j
    exact le_antisymm (hle j) (hno j (Finset.mem_univ j))
  exact Finset.sum_lt_sum (fun j _ ↦ hle j) hex

/-- On an aligned 3-set Ruspini triangular partition, the raw additive relevance sum
$\sum_{j=1}^3 \mu_j(x)$ is identically `1` for every input `x : ℝ`. -/
theorem additiveRelevance_ruspini_eq_one {a b c : ℝ} (hab : a < b) (hbc : b < c) (x : ℝ) :
    additiveRelevance ((TriangularFuzzySpec.ruspini a b c hab hbc).memberships x) = 1 :=
  TriangularFuzzySpec.sum_ruspini_memberships_eq_one hab hbc x

end Papers.arxiv_2306_09583
