module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaewoo Park, Chenghao Quan, Hyungon Moon,
   Jongeun Lee, "Hyperdimensional Computing as a Rescue for Efficient Privacy-Preserving Machine
   Learning-as-a-Service", arXiv:2310.06840, https://arxiv.org/abs/2310.06840. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperdimensional Computing Model and Similarity-Search Reductions

This module formalizes Section III.A (`main.tex:200–237`) and the Euclidean similarity-search
reductions of Section IV.B (`main.tex:402–427`) of Park, Quan, Moon, and Lee,
*Hyperdimensional Computing as a Rescue for Efficient Privacy-Preserving Machine
Learning-as-a-Service* (`arXiv:2310.06840`).

## Main definitions

* `Hypervector D`: `D`-dimensional real hypervectors as `EuclideanSpace ℝ (Fin D)`.
* `randomProjectionEncode`: random projection encoder `cos (B *ᵥ x + b) ⊙ sin (B *ᵥ x)`
  (Eq. (1), `main.tex:210`).
* `accumulateClass` / `accumulateClasses`: single-pass class hypervector accumulation
  (Eq. (2), `main.tex:219`).
* `cosineSimilarity`: cosine similarity `δ(h, c) = ⟪h, c⟫ / (‖h‖ * ‖c‖)`
  (Eq. (3), `main.tex:226`).
* `iterativeUpdateCorrect` / `iterativeUpdateMispredicted`: OnlineHD iterative training updates
  (Eqs. (4)–(5), `main.tex:234–236`).
* `normalizeHypervector`, `classMatrix`, `mvmScores`, `classifyByScores`: class normalization,
  stacked class hypervector matrix `M`, matrix-vector multiplication score vector, and
  deterministic argmax classification (Eqs. (6)–(8), `main.tex:405–426`).

## Main results

* `abs_cosineSimilarity_le_one`: Cauchy–Schwarz bound `|δ(h, c)| ≤ 1`.
* `cosineSimilarity_iterativeUpdateCorrect_ge`: iterative training increases (or preserves)
  cosine similarity with the correct class hypervector.
* `cosineSimilarity_eq_normalized_div_queryNorm`: Eq. (6) (`main.tex:408`).
* `cosineSimilarity_le_iff_normalized_inner_le` and `isMaxOn_cosineSimilarity_iff_normalized_inner`:
  eliminating division by `‖h_q‖` preserves all pairwise comparisons and maximizers
  (`main.tex:411–412`).
* `mvmScores_classMatrix_apply` and `classifyCosine_eq_classifyMVM`: equivalence between
  cosine-similarity classification and matrix-vector multiplication `h_qᵀ · M`
  (Eqs. (7)–(8), `main.tex:419–426`).
-/

public section

namespace Papers.arxiv_2310_06840

/-- A `D`-dimensional real hypervector, represented in Mathlib's canonical Euclidean `L²` space
`EuclideanSpace ℝ (Fin D)` (`main.tex:202`). -/
abbrev Hypervector (D : ℕ) : Type := EuclideanSpace ℝ (Fin D)

/-- Random projection encoding of an input feature vector `x ∈ ℝ^K` into a `D`-dimensional
hypervector using base matrix `B` and bias vector `b`:
`H_i = cos((B x)_i + b_i) * sin((B x)_i)` (Eq. (1), `main.tex:210`). -/
noncomputable def randomProjectionEncode {D K : ℕ}
    (B : Matrix (Fin D) (Fin K) ℝ) (b : Fin D → ℝ) (x : Fin K → ℝ) : Hypervector D :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm fun i ↦
    Real.cos (B.mulVec x i + b i) * Real.sin (B.mulVec x i)

/-- Coordinate formula for `randomProjectionEncode` (Eq. (1), `main.tex:210`). -/
@[simp]
theorem randomProjectionEncode_apply {D K : ℕ}
    (B : Matrix (Fin D) (Fin K) ℝ) (b : Fin D → ℝ) (x : Fin K → ℝ) (i : Fin D) :
    (randomProjectionEncode B b x).ofLp i =
      Real.cos (B.mulVec x i + b i) * Real.sin (B.mulVec x i) := by
  rfl

/-- Every coordinate of a random-projection encoded hypervector lies in `[-1, 1]`. -/
theorem abs_randomProjectionEncode_le_one {D K : ℕ}
    (B : Matrix (Fin D) (Fin K) ℝ) (b : Fin D → ℝ) (x : Fin K → ℝ) (i : Fin D) :
    |(randomProjectionEncode B b x).ofLp i| ≤ 1 := by
  rw [randomProjectionEncode_apply, abs_mul]
  have hcos : |Real.cos (B.mulVec x i + b i)| ≤ 1 := Real.abs_cos_le_one _
  have hsin : |Real.sin (B.mulVec x i)| ≤ 1 := Real.abs_sin_le_one _
  nlinarith [abs_nonneg (Real.cos (B.mulVec x i + b i)), abs_nonneg (Real.sin (B.mulVec x i))]

/-- The Euclidean `L²` norm of a random-projection encoded hypervector in dimension `D` is at
most `√D`. -/
theorem norm_randomProjectionEncode_le {D K : ℕ}
    (B : Matrix (Fin D) (Fin K) ℝ) (b : Fin D → ℝ) (x : Fin K → ℝ) :
    ‖randomProjectionEncode B b x‖ ≤ Real.sqrt D := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    ∑ i : Fin D, ‖(randomProjectionEncode B b x).ofLp i‖ ^ 2
      ≤ ∑ _i : Fin D, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs]
        have h := abs_randomProjectionEncode_le_one B b x i
        nlinarith [abs_nonneg ((randomProjectionEncode B b x).ofLp i)]
    _ = (D : ℝ) := by simp

/-- Single-pass class hypervector accumulation over an index set `s` of training samples
belonging to a class: `C^l = ∑_{j ∈ s} H_j^l` (Eq. (2), `main.tex:219`). -/
def accumulateClass {D : ℕ} {ι : Type*} (s : Finset ι) (samples : ι → Hypervector D) :
    Hypervector D :=
  ∑ j ∈ s, samples j

/-- Single-pass class hypervectors for all `L` classes from a labeled training set
(Eq. (2), `main.tex:219`). -/
def accumulateClasses {D L : ℕ} {ι : Type*} [DecidableEq (Fin L)]
    (s : Finset ι) (label : ι → Fin L) (samples : ι → Hypervector D) (l : Fin L) :
    Hypervector D :=
  accumulateClass (s.filter fun j ↦ label j = l) samples

/-- Cosine similarity between two `D`-dimensional hypervectors:
`δ(h, c) = ⟪h, c⟫ / (‖h‖ * ‖c‖)` (Eq. (3), `main.tex:226`). -/
noncomputable def cosineSimilarity {D : ℕ} (h c : Hypervector D) : ℝ :=
  inner ℝ h c / (‖h‖ * ‖c‖)

/-- Cosine similarity is symmetric. -/
theorem cosineSimilarity_comm {D : ℕ} (h c : Hypervector D) :
    cosineSimilarity h c = cosineSimilarity c h := by
  unfold cosineSimilarity
  rw [real_inner_comm, mul_comm]

/-- Cauchy–Schwarz bound: `|δ(h, c)| ≤ 1` for all hypervectors `h, c`. -/
theorem abs_cosineSimilarity_le_one {D : ℕ} (h c : Hypervector D) :
    |cosineSimilarity h c| ≤ 1 := by
  unfold cosineSimilarity
  by_cases h0 : ‖h‖ * ‖c‖ = 0
  · simp [h0]
  · have hpos : 0 < ‖h‖ * ‖c‖ := lt_of_le_of_ne (mul_nonneg (norm_nonneg h) (norm_nonneg c))
      (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_real_inner_le_norm h c

/-- Upper bound `δ(h, c) ≤ 1`. -/
theorem cosineSimilarity_le_one {D : ℕ} (h c : Hypervector D) :
    cosineSimilarity h c ≤ 1 :=
  (abs_le.mp (abs_cosineSimilarity_le_one h c)).2

/-- Lower bound `-1 ≤ δ(h, c)`. -/
theorem neg_one_le_cosineSimilarity {D : ℕ} (h c : Hypervector D) :
    -1 ≤ cosineSimilarity h c :=
  (abs_le.mp (abs_cosineSimilarity_le_one h c)).1

/-- A nonzero hypervector has cosine similarity `1` with itself. -/
theorem cosineSimilarity_self {D : ℕ} {h : Hypervector D} (hh : h ≠ 0) :
    cosineSimilarity h h = 1 := by
  unfold cosineSimilarity
  rw [real_inner_self_eq_norm_mul_norm]
  have hpos : 0 < ‖h‖ * ‖h‖ := mul_pos (norm_pos_iff.mpr hh) (norm_pos_iff.mpr hh)
  exact div_self hpos.ne'

/-- Cosine similarity is invariant under positive rescaling of the second argument. -/
theorem cosineSimilarity_smul_right {D : ℕ} (h c : Hypervector D) {α : ℝ} (hα : 0 < α) :
    cosineSimilarity h (α • c) = cosineSimilarity h c := by
  unfold cosineSimilarity
  rw [inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hα]
  have hαne : α ≠ 0 := hα.ne'
  field_simp

/-- Cosine similarity is invariant under positive rescaling of the first argument. -/
theorem cosineSimilarity_smul_left {D : ℕ} (h c : Hypervector D) {α : ℝ} (hα : 0 < α) :
    cosineSimilarity (α • h) c = cosineSimilarity h c := by
  rw [cosineSimilarity_comm, cosineSimilarity_smul_right c h hα, cosineSimilarity_comm]

/-- Iterative training update for the correct class hypervector `C^l` on a mispredicted query
`h_q` with learning rate `η`: `C^l ← C^l + η (1 - δ(h_q, C^l)) h_q` (Eq. (4), `main.tex:234`). -/
noncomputable def iterativeUpdateCorrect {D : ℕ} (η : ℝ) (hq c : Hypervector D) :
    Hypervector D :=
  c + (η * (1 - cosineSimilarity hq c)) • hq

/-- Iterative training update for the mispredicted class hypervector `C^m` on a query `h_q` with
learning rate `η`: `C^m ← C^m - η (1 - δ(h_q, C^m)) h_q` (Eq. (5), `main.tex:236`). -/
noncomputable def iterativeUpdateMispredicted {D : ℕ} (η : ℝ) (hq c : Hypervector D) :
    Hypervector D :=
  c - (η * (1 - cosineSimilarity hq c)) • hq

/-- Updating the correct class hypervector with `η ≥ 0` cannot decrease its inner product with
the query hypervector (Eq. (4), `main.tex:234`). -/
theorem inner_iterativeUpdateCorrect_ge {D : ℕ} {η : ℝ} (hη : 0 ≤ η) (hq c : Hypervector D) :
    inner ℝ hq c ≤ inner ℝ hq (iterativeUpdateCorrect η hq c) := by
  unfold iterativeUpdateCorrect
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have h1 : 0 ≤ 1 - cosineSimilarity hq c := sub_nonneg.mpr (cosineSimilarity_le_one hq c)
  have hterm : 0 ≤ η * (1 - cosineSimilarity hq c) * ‖hq‖ ^ 2 := by positivity
  linarith

/-- Updating the mispredicted class hypervector with `η ≥ 0` cannot increase its inner product
with the query hypervector (Eq. (5), `main.tex:236`). -/
theorem inner_iterativeUpdateMispredicted_le {D : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hq c : Hypervector D) :
    inner ℝ hq (iterativeUpdateMispredicted η hq c) ≤ inner ℝ hq c := by
  unfold iterativeUpdateMispredicted
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have h1 : 0 ≤ 1 - cosineSimilarity hq c := sub_nonneg.mpr (cosineSimilarity_le_one hq c)
  have hterm : 0 ≤ η * (1 - cosineSimilarity hq c) * ‖hq‖ ^ 2 := by positivity
  linarith

private theorem cosineSimilarity_add_smul_ge {D : ℕ} {hq c : Hypervector D} {t : ℝ}
    (hhq : hq ≠ 0) (hc : c ≠ 0) (ht : 0 ≤ t) (hnew : c + t • hq ≠ 0) :
    cosineSimilarity hq c ≤ cosineSimilarity hq (c + t • hq) := by
  have hhq_pos : 0 < ‖hq‖ := norm_pos_iff.mpr hhq
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hnew_pos : 0 < ‖c + t • hq‖ := norm_pos_iff.mpr hnew
  set a : ℝ := inner ℝ hq c / ‖hq‖
  set r : ℝ := ‖c‖
  set s : ℝ := t * ‖hq‖
  have hr : 0 < r := hc_pos
  have hs : 0 ≤ s := mul_nonneg ht hhq_pos.le
  have ha_abs : |a| ≤ r := by
    rw [abs_div, abs_of_pos hhq_pos, div_le_iff₀ hhq_pos, mul_comm]
    exact abs_real_inner_le_norm hq c
  have ha_sq : a ^ 2 ≤ r ^ 2 := by
    have := sq_le_sq.mpr (show |a| ≤ |r| by rwa [abs_of_pos hr])
    exact this
  have hcos_old : cosineSimilarity hq c = a / r := by
    unfold cosineSimilarity
    rw [show a = inner ℝ hq c / ‖hq‖ from rfl, div_div]
  have hinner_new : inner ℝ hq (c + t • hq) / ‖hq‖ = a + s := by
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, add_div]
    have hhq_ne : ‖hq‖ ≠ 0 := hhq_pos.ne'
    congr 1
    dsimp [s]
    field_simp
  have hcos_new : cosineSimilarity hq (c + t • hq) = (a + s) / ‖c + t • hq‖ := by
    unfold cosineSimilarity
    rw [← div_div, hinner_new]
  have hnorm_sq : ‖c + t • hq‖ ^ 2 = r ^ 2 + 2 * a * s + s ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
      inner_smul_right, real_inner_comm]
    have hmul : inner ℝ hq c = a * ‖hq‖ := by
      dsimp [a]
      field_simp [hhq_pos.ne']
    rw [hmul]
    dsimp [r, s]
    ring
  rw [hcos_old, hcos_new, div_le_div_iff₀ hr hnew_pos]
  by_cases ha_nonneg : 0 ≤ a
  · have has_nonneg : 0 ≤ a + s := by linarith
    have hsq : (a * ‖c + t • hq‖) ^ 2 ≤ ((a + s) * r) ^ 2 := by
      rw [mul_pow, hnorm_sq]
      have hdiff : ((a + s) * r) ^ 2 - a ^ 2 * (r ^ 2 + 2 * a * s + s ^ 2) =
          s * (r ^ 2 - a ^ 2) * (2 * a + s) := by ring
      have hnonneg : 0 ≤ s * (r ^ 2 - a ^ 2) * (2 * a + s) := by
        have h1 : 0 ≤ r ^ 2 - a ^ 2 := sub_nonneg.mpr ha_sq
        have h2 : 0 ≤ 2 * a + s := by linarith
        positivity
      linarith
    nlinarith [mul_nonneg ha_nonneg hnew_pos.le, mul_nonneg has_nonneg hr.le]
  · push Not at ha_nonneg
    by_cases has_nonneg : 0 ≤ a + s
    · have hlhs : a * ‖c + t • hq‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha_nonneg.le hnew_pos.le
      have hrhs : 0 ≤ (a + s) * r := mul_nonneg has_nonneg hr.le
      linarith
    · push Not at has_nonneg
      have hsq : ((a + s) * r) ^ 2 ≤ (a * ‖c + t • hq‖) ^ 2 := by
        rw [mul_pow, mul_pow, hnorm_sq]
        have hdiff : a ^ 2 * (r ^ 2 + 2 * a * s + s ^ 2) - (a + s) ^ 2 * r ^ 2 =
            s * (r ^ 2 - a ^ 2) * (-(2 * a + s)) := by ring
        have hnonneg : 0 ≤ s * (r ^ 2 - a ^ 2) * (-(2 * a + s)) := by
          have h1 : 0 ≤ r ^ 2 - a ^ 2 := sub_nonneg.mpr ha_sq
          have h2 : 0 ≤ -(2 * a + s) := by linarith
          positivity
        linarith
      have h1 : a * ‖c + t • hq‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha_nonneg.le hnew_pos.le
      have h2 : (a + s) * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg has_nonneg.le hr.le
      nlinarith

/-- Updating the correct class hypervector with `η ≥ 0` cannot decrease its cosine similarity
with the query hypervector, provided the updated vector remains nonzero
(Eq. (4), `main.tex:234`). -/
theorem cosineSimilarity_iterativeUpdateCorrect_ge {D : ℕ} {η : ℝ} {hq c : Hypervector D}
    (hη : 0 ≤ η) (hhq : hq ≠ 0) (hc : c ≠ 0) (hnew : iterativeUpdateCorrect η hq c ≠ 0) :
    cosineSimilarity hq c ≤ cosineSimilarity hq (iterativeUpdateCorrect η hq c) := by
  have ht : 0 ≤ η * (1 - cosineSimilarity hq c) :=
    mul_nonneg hη (sub_nonneg.mpr (cosineSimilarity_le_one hq c))
  exact cosineSimilarity_add_smul_ge hhq hc ht hnew

/-- `L²`-normalized class hypervector `C'^l = C^l / ‖C^l‖` (`main.tex:405`). -/
noncomputable def normalizeHypervector {D : ℕ} (c : Hypervector D) : Hypervector D :=
  ‖c‖⁻¹ • c

/-- Every nonzero class hypervector has unit norm after normalization (`main.tex:405`). -/
theorem norm_normalizeHypervector {D : ℕ} {c : Hypervector D} (hc : c ≠ 0) :
    ‖normalizeHypervector c‖ = 1 := by
  unfold normalizeHypervector
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)

/-- Inner product with a normalized hypervector equals the unnormalized inner product divided by
its norm (`main.tex:405–408`). -/
theorem inner_normalizeHypervector_right {D : ℕ} (h c : Hypervector D) :
    inner ℝ h (normalizeHypervector c) = inner ℝ h c / ‖c‖ := by
  unfold normalizeHypervector
  rw [inner_smul_right, div_eq_inv_mul]

/-- **Eliminating class-norm division** (Eq. (6), `main.tex:408`): storing normalized class
hypervectors `C'^l = C^l / ‖C^l‖` rewrites cosine similarity as
`δ(h_q, C^l) = ⟪h_q, C'^l⟫ / ‖h_q‖`. -/
theorem cosineSimilarity_eq_normalized_div_queryNorm {D : ℕ}
    (hq : Hypervector D) {c : Hypervector D} (hc : c ≠ 0) :
    cosineSimilarity hq c = inner ℝ hq (normalizeHypervector c) / ‖hq‖ := by
  unfold cosineSimilarity normalizeHypervector
  rw [inner_smul_right]
  have hc_ne : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  field_simp

/-- **Eliminating query-norm division (weak order)** (`main.tex:411–412`): because `‖h_q‖ > 0`
is common across all classes, pairwise comparison of cosine similarities is equivalent to
pairwise comparison of dot products with normalized class hypervectors. -/
theorem cosineSimilarity_le_iff_normalized_inner_le {D : ℕ}
    {hq c₁ c₂ : Hypervector D} (hhq : hq ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    cosineSimilarity hq c₁ ≤ cosineSimilarity hq c₂ ↔
      inner ℝ hq (normalizeHypervector c₁) ≤ inner ℝ hq (normalizeHypervector c₂) := by
  rw [cosineSimilarity_eq_normalized_div_queryNorm hq hc₁,
    cosineSimilarity_eq_normalized_div_queryNorm hq hc₂]
  exact div_le_div_iff_of_pos_right (norm_pos_iff.mpr hhq)

/-- **Eliminating query-norm division (strict order)** (`main.tex:411–412`). -/
theorem cosineSimilarity_lt_iff_normalized_inner_lt {D : ℕ}
    {hq c₁ c₂ : Hypervector D} (hhq : hq ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    cosineSimilarity hq c₁ < cosineSimilarity hq c₂ ↔
      inner ℝ hq (normalizeHypervector c₁) < inner ℝ hq (normalizeHypervector c₂) := by
  rw [cosineSimilarity_eq_normalized_div_queryNorm hq hc₁,
    cosineSimilarity_eq_normalized_div_queryNorm hq hc₂]
  exact div_lt_div_iff_of_pos_right (norm_pos_iff.mpr hhq)

/-- **Classification maximizer invariance** (`main.tex:411–412`): a label `l*` maximizes cosine
similarity across all classes if and only if it maximizes the normalized inner product
`⟪h_q, C'^l⟫`. -/
theorem isMaxOn_cosineSimilarity_iff_normalized_inner {D L : ℕ}
    {hq : Hypervector D} {C : Fin L → Hypervector D}
    (hhq : hq ≠ 0) (hC : ∀ l, C l ≠ 0) (lStar : Fin L) :
    IsMaxOn (fun l ↦ cosineSimilarity hq (C l)) Set.univ lStar ↔
      IsMaxOn (fun l ↦ inner ℝ hq (normalizeHypervector (C l))) Set.univ lStar := by
  simp only [isMaxOn_univ_iff]
  constructor
  · intro h l
    exact (cosineSimilarity_le_iff_normalized_inner_le hhq (hC l) (hC lStar)).mp (h l)
  · intro h l
    exact (cosineSimilarity_le_iff_normalized_inner_le hhq (hC l) (hC lStar)).mpr (h l)

private noncomputable def argmaxPrefix {L : ℕ} (scores : Fin L → ℝ) :
    (m : ℕ) → m < L → Fin L
  | 0, hm => ⟨0, hm⟩
  | m + 1, hm => by
    classical
    let prev := argmaxPrefix scores m (Nat.lt_of_succ_lt hm)
    exact if scores prev < scores ⟨m + 1, hm⟩ then ⟨m + 1, hm⟩ else prev

private theorem argmaxPrefix_ge {L : ℕ} (scores : Fin L → ℝ) :
    ∀ (m : ℕ) (hm : m < L) (j : Fin L), j.val ≤ m →
      scores j ≤ scores (argmaxPrefix scores m hm)
  | 0, hm, j, hj => by
    have hj0 : j = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
    subst hj0
    exact le_rfl
  | m + 1, hm, j, hj => by
    dsimp [argmaxPrefix]
    split_ifs with hlt
    · rcases Nat.lt_or_eq_of_le hj with hltj | heqj
      · have hprev := argmaxPrefix_ge scores m (Nat.lt_of_succ_lt hm) j (Nat.lt_succ_iff.mp hltj)
        exact le_trans hprev hlt.le
      · have hjEq : j = ⟨m + 1, hm⟩ := Fin.ext heqj
        rw [hjEq]
    · rcases Nat.lt_or_eq_of_le hj with hltj | heqj
      · exact argmaxPrefix_ge scores m (Nat.lt_of_succ_lt hm) j (Nat.lt_succ_iff.mp hltj)
      · have hjEq : j = ⟨m + 1, hm⟩ := Fin.ext heqj
        rw [hjEq]
        exact le_of_not_gt hlt

private theorem argmaxPrefix_congr_lt {L : ℕ} {s₁ s₂ : Fin L → ℝ}
    (hord : ∀ i j, s₁ i < s₁ j ↔ s₂ i < s₂ j) :
    ∀ (m : ℕ) (hm : m < L), argmaxPrefix s₁ m hm = argmaxPrefix s₂ m hm
  | 0, _ => rfl
  | m + 1, hm => by
    dsimp [argmaxPrefix]
    rw [argmaxPrefix_congr_lt hord m (Nat.lt_of_succ_lt hm)]
    simp only [hord]

/-- Deterministic argmax classifier over `Fin L` (`L > 0`), returning the smallest label attaining
the maximum similarity score (`main.tex:223`). -/
noncomputable def classifyByScores {L : ℕ} [NeZero L] (scores : Fin L → ℝ) : Fin L :=
  argmaxPrefix scores (L - 1) (Nat.sub_lt (NeZero.pos L) Nat.one_pos)

/-- `classifyByScores` always returns a global maximizer over all class labels. -/
theorem classifyByScores_isMaxOn {L : ℕ} [NeZero L] (scores : Fin L → ℝ) :
    IsMaxOn scores Set.univ (classifyByScores scores) := by
  rw [isMaxOn_univ_iff]
  intro j
  exact argmaxPrefix_ge scores (L - 1) (Nat.sub_lt (NeZero.pos L) Nat.one_pos) j
    (Nat.le_sub_one_of_lt j.isLt)

/-- Any two score functions with identical strict pairwise order produce the same predicted label
under `classifyByScores`. -/
theorem classifyByScores_congr_lt {L : ℕ} [NeZero L] {s₁ s₂ : Fin L → ℝ}
    (hord : ∀ i j, s₁ i < s₁ j ↔ s₂ i < s₂ j) :
    classifyByScores s₁ = classifyByScores s₂ :=
  argmaxPrefix_congr_lt hord (L - 1) (Nat.sub_lt (NeZero.pos L) Nat.one_pos)

/-- If `lStar` strictly dominates all other class scores, `classifyByScores` returns `lStar`. -/
theorem classifyByScores_eq_of_strict_max {L : ℕ} [NeZero L] {scores : Fin L → ℝ}
    {lStar : Fin L} (hmax : ∀ l, l ≠ lStar → scores l < scores lStar) :
    classifyByScores scores = lStar := by
  by_contra hne
  have hge : scores lStar ≤ scores (classifyByScores scores) :=
    (isMaxOn_univ_iff.mp (classifyByScores_isMaxOn scores)) lStar
  exact not_lt_of_ge hge (hmax (classifyByScores scores) hne)

/-- Cosine-similarity classification equals normalized inner-product classification
(`main.tex:411–412`). -/
theorem classifyCosine_eq_classifyNormalizedInner {D L : ℕ} [NeZero L]
    {hq : Hypervector D} {C : Fin L → Hypervector D}
    (hhq : hq ≠ 0) (hC : ∀ l, C l ≠ 0) :
    classifyByScores (fun l ↦ cosineSimilarity hq (C l)) =
      classifyByScores (fun l ↦ inner ℝ hq (normalizeHypervector (C l))) :=
  classifyByScores_congr_lt fun l₁ l₂ ↦
    cosineSimilarity_lt_iff_normalized_inner_lt hhq (hC l₁) (hC l₂)

/-- Stacked normalized class hypervector matrix `M = [C'^1 ⋯ C'^L] ∈ ℝ^{D × L}`
(Eq. (7), `main.tex:419–424`). -/
noncomputable def classMatrix {D L : ℕ} (C : Fin L → Hypervector D) :
    Matrix (Fin D) (Fin L) ℝ :=
  Matrix.of fun i l ↦ (normalizeHypervector (C l)).ofLp i

/-- Matrix-vector multiplication score vector `δ(h_q, M) = h_qᵀ · M`
(Eq. (8), `main.tex:425`). -/
noncomputable def mvmScores {D L : ℕ} (hq : Hypervector D) (M : Matrix (Fin D) (Fin L) ℝ) :
    Fin L → ℝ :=
  Matrix.vecMul hq.ofLp M

/-- Coordinate identity for `mvmScores`: the `l`-th entry of `h_qᵀ · M` equals `⟪h_q, C'^l⟫`
(Eqs. (7)–(8), `main.tex:419–426`). -/
theorem mvmScores_classMatrix_apply {D L : ℕ}
    (hq : Hypervector D) (C : Fin L → Hypervector D) (l : Fin L) :
    mvmScores hq (classMatrix C) l = inner ℝ hq (normalizeHypervector (C l)) := by
  unfold mvmScores classMatrix Matrix.vecMul
  rw [dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Matrix.of_apply, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Cosine-similarity classification equals MVM classification using the normalized class matrix
`M` (Eqs. (6)–(8), `main.tex:405–426`). -/
theorem classifyCosine_eq_classifyMVM {D L : ℕ} [NeZero L]
    {hq : Hypervector D} {C : Fin L → Hypervector D}
    (hhq : hq ≠ 0) (hC : ∀ l, C l ≠ 0) :
    classifyByScores (fun l ↦ cosineSimilarity hq (C l)) =
      classifyByScores (mvmScores hq (classMatrix C)) := by
  rw [classifyCosine_eq_classifyNormalizedInner hhq hC]
  congr 1
  funext l
  exact (mvmScores_classMatrix_apply hq C l).symm

end Papers.arxiv_2310_06840

end
