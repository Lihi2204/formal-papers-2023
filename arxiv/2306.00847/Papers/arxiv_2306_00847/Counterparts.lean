module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taehyeong Kim, "On a Kurzweil type theorem
   via ubiquity", arXiv:2306.00847v2 (v1: 2023-06-01), https://arxiv.org/abs/2306.00847, DOI:
   https://doi.org/10.4064/aa230609-27-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2306_00847.Basic
public import Papers.arxiv_2306_00847.TransferenceAndWeyl

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Diophantine Exponents and Inhomogeneous Badly Approximable Targets

This module formalizes the Section 1 counterparts (`w(A, b)`, `\hat{w}(A)`, Theorem 1.6, and
Remark 1.7(1)–(2)) and Section 5 (`Proposition 5.1` and the proof of Theorem 1.6) of Taehyeong Kim,
*On a Kurzweil type theorem via ubiquity* (`arXiv:2306.00847v2`).

## Main declarations

* `inhomogExponent`, `uniformHomogExponent`: inhomogeneous Diophantine exponent `w(A, b)` and
  uniform homogeneous Diophantine exponent `\hat{w}(A)`.
* `uniformHomogExponent_transpose_eq_top_of_not_maxRank`: if `\mathrm{rk}_{\mathbb{Z}}({}^t A
  \mathbb{Z}^m + \mathbb{Z}^n) < m + n`, then `\hat{w}({}^t A) = \infty`.
* `isSingularMatrix_transpose_of_uniformHomogExponent_gt`: `\hat{w}({}^t A) > m / n` implies
  `{}^t A` is singular.
* `IsBestApproxSeq`, `exists_isBestApproxSeq`: best approximation sequences for `{}^t A` under
  maximal transpose rank.
* `counterGamma`, `avoidanceSet`, `distIntVec_dot_le`, `avoidanceSet_subset_badApproxSetDelta`:
  bilinear transference inequality and inclusion `B_\alpha(\{\gamma_k\}) \subseteq
  \mathrm{Bad}_A((\alpha - n) / m)`.
* `volume_badApproxSetDelta_eq_one_of_summable_counterGamma`,
  `volume_Icc_sdiff_badApproxSetDelta_eq_zero_of_summable_counterGamma`: full Lebesgue measure of
  `\mathrm{Bad}_A(\delta)` in `[0, 1]^m` when `\sum_{k \ge 1} \gamma_k < \infty`.
* `isSingularMatrix_transpose_of_summable_counterGamma`,
  `summable_counterGamma_of_uniformHomogExponent_gt`: singularity of `{}^t A` under
  `\sum_{k \ge 1} \gamma_k < \infty` and convergence of `\sum_{k \ge 1} \gamma_k` when
  `\hat{w}({}^t A) > m / n`.

## Source correspondence

* `main.tex` (Section 1, lines 510–543):
  - Diophantine exponents and rank observation: `inhomogExponent`, `uniformHomogExponent`,
    `uniformHomogExponent_transpose_eq_top_of_not_maxRank`,
    `isSingularMatrix_transpose_of_uniformHomogExponent_gt`.
  - `\label{thm_counter}` and Remark 1.7(1)–(2):
    `volume_badApproxSetDelta_eq_one_of_summable_counterGamma`,
    `volume_Icc_sdiff_badApproxSetDelta_eq_zero_of_summable_counterGamma`,
    `isSingularMatrix_transpose_of_summable_counterGamma`,
    `summable_counterGamma_of_uniformHomogExponent_gt`.
* `main.tex` (Section 5, lines 743–790):
  - `\label{Prop_subset}`: `avoidanceSet_subset_badApproxSetDelta`.
  - Proof of `\label{thm_counter}`: `volume_badApproxSetDelta_eq_one_of_summable_counterGamma`.
-/

@[expose] public section

namespace Papers.arxiv_2306_00847

open scoped ENNReal Matrix NNReal Real Topology
open Filter Function MeasureTheory Set

noncomputable section

/-! ### Section 1: Diophantine exponents and transpose-rank observation -/

/-- The inhomogeneous Diophantine exponent `w(A, b)` of `A ∈ M_{m,n}(ℝ)` at `b ∈ ℝᵐ`, defined as
the supremum of `w ∈ ℝ` for which `‖A q - b‖_ℤ < X^(-w)` and `‖q‖ < X` admit an integer solution
`q ∈ ℤⁿ` for arbitrarily large `X ≥ 1`. -/
def inhomogExponent {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : ℝ≥0∞ :=
  sSup {w : ℝ≥0∞ | ∃ w₀ : ℝ, (w = ENNReal.ofReal w₀) ∧
    ∀ X₀ : ℝ, ∃ X ≥ X₀, 1 ≤ X ∧ ∃ q : Fin n → ℤ,
      distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) < X ^ (-w₀) ∧ ‖q‖ < X}

/-- Definitional unfolding of `inhomogExponent`. -/
theorem inhomogExponent_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    inhomogExponent A b =
      sSup {w : ℝ≥0∞ | ∃ w₀ : ℝ, (w = ENNReal.ofReal w₀) ∧
        ∀ X₀ : ℝ, ∃ X ≥ X₀, 1 ≤ X ∧ ∃ q : Fin n → ℤ,
          distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) < X ^ (-w₀) ∧ ‖q‖ < X} :=
  rfl

/-- The uniform homogeneous Diophantine exponent `\hat{w}(A)` of `A ∈ M_{m,n}(ℝ)`, defined as the
supremum of `w ∈ ℝ` for which `‖A q‖_ℤ < X^(-w)` and `0 < ‖q‖ < X` admit an integer solution
`q ∈ ℤⁿ \ {0}` for all sufficiently large `X ≥ 1`. -/
def uniformHomogExponent {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ≥0∞ :=
  sSup {w : ℝ≥0∞ | ∃ w₀ : ℝ, (w = ENNReal.ofReal w₀) ∧
    ∃ X₀ : ℝ, ∀ X ≥ X₀, 1 ≤ X → ∃ q : Fin n → ℤ,
      q ≠ 0 ∧ distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) < X ^ (-w₀) ∧ ‖q‖ < X}

/-- Definitional unfolding of `uniformHomogExponent`. -/
theorem uniformHomogExponent_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    uniformHomogExponent A =
      sSup {w : ℝ≥0∞ | ∃ w₀ : ℝ, (w = ENNReal.ofReal w₀) ∧
        ∃ X₀ : ℝ, ∀ X ≥ X₀, 1 ≤ X → ∃ q : Fin n → ℤ,
          q ≠ 0 ∧ distIntVec (A *ᵥ (fun j ↦ (q j : ℝ))) < X ^ (-w₀) ∧ ‖q‖ < X} :=
  rfl

/-- If `\mathrm{rk}_{\mathbb{Z}}({}^t A \mathbb{Z}^m + \mathbb{Z}^n) < m + n`, then
`\hat{w}({}^t A) = \infty`. -/
theorem uniformHomogExponent_transpose_eq_top_of_not_maxRank {m n : ℕ}
    (_hm : 1 ≤ m) (_hn : 1 ≤ n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ¬HasMaximalTransposeRank A) :
    uniformHomogExponent A.transpose = ⊤ := by
  rw [hasMaximalTransposeRank_def] at hA
  push Not at hA
  obtain ⟨c, d, hrel, hnot⟩ := hA
  have hc_ne : c ≠ 0 := by
    intro hc0
    refine hnot hc0 (funext fun j ↦ ?_)
    have hj := hrel j
    simp only [hc0, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add,
      Int.cast_eq_zero] at hj
    exact hj
  have hdist_zero : distIntVec (A.transpose *ᵥ (fun i ↦ (c i : ℝ))) = 0 := by
    refine le_antisymm ?_ (distIntVec_nonneg _)
    rw [distIntVec_le_iff le_rfl]
    intro j
    have hj_eq : (A.transpose *ᵥ (fun i ↦ (c i : ℝ))) j = ((-d j : ℤ) : ℝ) := by
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Int.cast_neg]
      have hj := hrel j
      have hcomm : ∑ i : Fin m, A i j * (c i : ℝ) = ∑ i : Fin m, (c i : ℝ) * A i j :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      linarith
    have hcoe : (((-d j : ℤ) : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨-d j, by simp⟩
    rw [hj_eq, hcoe, norm_zero]
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  refine le_sSup ⟨(r : ℝ), ENNReal.ofReal_coe_nnreal.symm, ‖c‖ + 1, fun X hX hX1 ↦ ?_⟩
  refine ⟨c, hc_ne, ?_, by linarith⟩
  rw [hdist_zero]
  exact Real.rpow_pos_of_pos (zero_lt_one.trans_le hX1) _

/-- If `\hat{w}({}^t A) > m / n`, then `{}^t A` is singular. -/
theorem isSingularMatrix_transpose_of_uniformHomogExponent_gt {m n : ℕ}
    (_hm : 1 ≤ m) (hn : 1 ≤ n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hw : ENNReal.ofReal ((m : ℝ) / (n : ℝ)) < uniformHomogExponent A.transpose) :
    IsSingularMatrix A.transpose := by
  obtain ⟨w, ⟨w₀, rfl, X₀, hX₀⟩, hw_lt⟩ := lt_sSup_iff.mp hw
  have hw₀_gt : (m : ℝ) / (n : ℝ) < w₀ := by
    by_contra hle
    push Not at hle
    by_cases hw₀_nonpos : w₀ ≤ 0
    · rw [ENNReal.ofReal_of_nonpos hw₀_nonpos] at hw_lt
      exact not_lt_zero hw_lt
    · push Not at hw₀_nonpos
      rw [ENNReal.ofReal_lt_ofReal_iff hw₀_nonpos] at hw_lt
      linarith
  set γ : ℝ := w₀ - (m : ℝ) / (n : ℝ)
  have hγ : 0 < γ := sub_pos.mpr hw₀_gt
  intro ε hε
  obtain ⟨X₁, hX₁⟩ :=
    ((tendsto_rpow_neg_atTop hγ).eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨max X₀ (max X₁ 1), fun X hX hX1 ↦ ?_⟩
  obtain ⟨q, hq_ne, hq_dist, hq_norm⟩ := hX₀ X ((le_max_left _ _).trans hX) hX1
  refine ⟨q, hq_ne, hq_norm, ?_⟩
  have hX_pos : 0 < X := zero_lt_one.trans_le hX1
  have hexp_split : X ^ (-w₀) = X ^ (-γ) * X ^ (-(m : ℝ) / (n : ℝ)) := by
    rw [← Real.rpow_add hX_pos]
    congr 1
    dsimp [γ]
    ring
  have hX_ge_X₁ : X₁ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hγ_lt : X ^ (-γ) < ε := hX₁ X hX_ge_X₁
  have hpow_pos : 0 < X ^ (-(m : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hX_pos _
  have _ := hn
  calc
    distIntVec (A.transpose *ᵥ (fun i ↦ (q i : ℝ))) < X ^ (-w₀) := hq_dist
    _ = X ^ (-γ) * X ^ (-(m : ℝ) / (n : ℝ)) := hexp_split
    _ ≤ ε * X ^ (-(m : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right hγ_lt.le hpow_pos.le

/-! ### Best approximations for `{}^t A` -/

/-- A sequence `(y_k)_{k \in \mathbb{N}}` in `\mathbb{Z}^m` is a sequence of best approximations
for `B \in M_{n, m}(\mathbb{R})` if each `y_k \neq 0`, `(\|y_k\|)` is strictly increasing,
`(\|B y_k\|_\mathbb{Z})` is strictly decreasing, and `\|B y_k\|_\mathbb{Z} \le \|B z\|_\mathbb{Z}`
for every nonzero `z \in \mathbb{Z}^m` with `\|z\| < \|y_{k+1}\|`. -/
def IsBestApproxSeq {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (y : ℕ → Fin m → ℤ) : Prop :=
  (∀ k, y k ≠ 0) ∧
  StrictMono (fun k ↦ ‖y k‖) ∧
  StrictAnti (fun k ↦ distIntVec (B *ᵥ (fun i ↦ (y k i : ℝ)))) ∧
  ∀ k, ∀ z : Fin m → ℤ, z ≠ 0 → ‖z‖ < ‖y (k + 1)‖ →
    distIntVec (B *ᵥ (fun i ↦ (y k i : ℝ))) ≤ distIntVec (B *ᵥ (fun i ↦ (z i : ℝ)))

/-- Definitional unfolding of `IsBestApproxSeq`. -/
theorem isBestApproxSeq_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (y : ℕ → Fin m → ℤ) :
    IsBestApproxSeq B y ↔
      (∀ k, y k ≠ 0) ∧
      StrictMono (fun k ↦ ‖y k‖) ∧
      StrictAnti (fun k ↦ distIntVec (B *ᵥ (fun i ↦ (y k i : ℝ)))) ∧
      ∀ k, ∀ z : Fin m → ℤ, z ≠ 0 → ‖z‖ < ‖y (k + 1)‖ →
        distIntVec (B *ᵥ (fun i ↦ (y k i : ℝ))) ≤ distIntVec (B *ᵥ (fun i ↦ (z i : ℝ))) :=
  Iff.rfl

private def natNormVec {m : ℕ} (z : Fin m → ℤ) : ℕ :=
  Finset.univ.sup fun i ↦ (z i).natAbs

private lemma norm_eq_natNormVec {m : ℕ} (z : Fin m → ℤ) : ‖z‖ = (natNormVec z : ℝ) := by
  rw [Pi.norm_def, natNormVec]
  have hsup : ∀ s : Finset (Fin m),
      ((s.sup fun i ↦ (z i).natAbs : ℕ) : ℝ≥0) = s.sup fun i ↦ ‖z i‖₊ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      simp only [Finset.sup_insert, Nat.cast_max, ih]
      congr 1
      ext
      simp [coe_nnNorm, Int.norm_eq_abs]
  exact (congr_arg NNReal.toReal (hsup Finset.univ)).symm

private lemma natNormVec_eq_zero_iff {m : ℕ} (z : Fin m → ℤ) : natNormVec z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hn : ‖z‖ = 0 := by rw [norm_eq_natNormVec, h, Nat.cast_zero]
    exact norm_eq_zero.mp hn
  · rintro rfl
    simp [natNormVec]

private def nonzeroBox {m : ℕ} (R : ℕ) : Finset (Fin m → ℤ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun z ↦ z ≠ 0)

private lemma mem_nonzeroBox_iff {m : ℕ} {R : ℕ} {z : Fin m → ℤ} :
    z ∈ nonzeroBox R ↔ z ≠ 0 ∧ natNormVec z ≤ R := by
  simp only [nonzeroBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine and_comm.trans (and_congr_right fun _ ↦ ?_)
  constructor
  · intro h
    refine Finset.sup_le fun i _ ↦ ?_
    have hi := abs_le.mpr (h i)
    rw [← Int.natCast_natAbs] at hi
    exact Int.ofNat_le.mp hi
  · intro h i
    rw [← abs_le]
    have hi : (z i).natAbs ≤ R :=
      (Finset.le_sup (f := fun j ↦ (z j).natAbs) (Finset.mem_univ i)).trans h
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hi

private lemma distIntVec_transpose_pos_of_maxRank {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : HasMaximalTransposeRank A) {z : Fin m → ℤ} (hz : z ≠ 0) :
    0 < distIntVec (A.transpose *ᵥ (fun i ↦ (z i : ℝ))) := by
  refine lt_of_le_of_ne (distIntVec_nonneg _) fun h0 ↦ hz ?_
  have hle : distIntVec (A.transpose *ᵥ (fun i ↦ (z i : ℝ))) ≤ 0 := h0.symm.le
  rw [distIntVec_le_iff le_rfl] at hle
  have hd : ∀ j : Fin n, ∃ k : ℤ, ∑ i : Fin m, (z i : ℝ) * A i j + (k : ℝ) = 0 := by
    intro j
    have hj := norm_le_zero_iff.mp (hle j)
    rw [AddCircle.coe_eq_zero_iff] at hj
    obtain ⟨k, hk⟩ := hj
    refine ⟨-k, ?_⟩
    have hmul : (A.transpose *ᵥ (fun i ↦ (z i : ℝ))) j = ∑ i : Fin m, (z i : ℝ) * A i j := by
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [← hmul, ← hk]
    push_cast
    ring
  choose d hd using hd
  exact (hA z d hd).1

private lemma exists_distIntVec_transpose_lt {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : Fin m → ℤ, z ≠ 0 ∧ distIntVec (A.transpose *ᵥ (fun i ↦ (z i : ℝ))) < ε := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hexp : 0 < (Fintype.card (Fin m) : ℝ) / (Fintype.card (Fin n) : ℝ) := by
    simp only [Fintype.card_fin]
    positivity
  obtain ⟨Q, hQ1, hQ_lt⟩ :=
    ((eventually_gt_atTop (1 : ℝ)).and
      ((tendsto_rpow_neg_atTop hexp).eventually (gt_mem_nhds hε))).exists
  obtain ⟨z, p, hz_ne, _, hp_le⟩ := A.transpose.dirichlet_linearForms hQ1
  refine ⟨z, hz_ne, ?_⟩
  have hdist_le : distIntVec (A.transpose *ᵥ (fun i ↦ (z i : ℝ))) ≤
      Q ^ (-(Fintype.card (Fin m) : ℝ) / (Fintype.card (Fin n) : ℝ)) := by
    have hnonneg : 0 ≤ Q ^ (-(Fintype.card (Fin m) : ℝ) / (Fintype.card (Fin n) : ℝ)) :=
      Real.rpow_nonneg (zero_lt_one.trans hQ1).le _
    rw [distIntVec_le_iff hnonneg]
    intro j
    rw [UnitAddCircle.norm_eq]
    have hround := round_le ((A.transpose *ᵥ (fun i ↦ (z i : ℝ))) j) (p j)
    have hpj : |(A.transpose *ᵥ (fun i ↦ (z i : ℝ))) j - (p j : ℝ)| ≤
        Q ^ (-(Fintype.card (Fin m) : ℝ) / (Fintype.card (Fin n) : ℝ)) := by
      simpa [Matrix.mulVec, dotProduct] using hp_le j
    exact hround.trans hpj
  rw [neg_div] at hdist_le
  exact hdist_le.trans_lt hQ_lt

/-- Every matrix `A \in M_{m, n}(\mathbb{R})` (`m, n \ge 1`) with maximal transpose rank
`\mathrm{rk}_{\mathbb{Z}}({}^t A \mathbb{Z}^m + \mathbb{Z}^n) = m + n` admits a sequence of best
approximations `(y_k)_{k \in \mathbb{N}}` in `\mathbb{Z}^m` for `{}^t A`. -/
theorem exists_isBestApproxSeq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasMaximalTransposeRank A) :
    ∃ y : ℕ → Fin m → ℤ, IsBestApproxSeq A.transpose y := by
  classical
  let rem : (Fin m → ℤ) → ℝ := fun z ↦ distIntVec (A.transpose *ᵥ (fun i ↦ (z i : ℝ)))
  have hbox1_ne : (nonzeroBox (m := m) 1).Nonempty := by
    refine ⟨Pi.single ⟨0, hm⟩ 1, mem_nonzeroBox_iff.mpr ⟨?_, ?_⟩⟩
    · intro h0
      have := congr_fun h0 ⟨0, hm⟩
      simp at this
    · refine Finset.sup_le fun i _ ↦ ?_
      by_cases hi : i = ⟨0, hm⟩
      · subst hi; simp
      · simp [hi]
  let y0 : Fin m → ℤ := (Finset.exists_min_image (nonzeroBox 1) rem hbox1_ne).choose
  have hy0_spec := (Finset.exists_min_image (nonzeroBox 1) rem hbox1_ne).choose_spec
  have hy0_ne : y0 ≠ 0 := (mem_nonzeroBox_iff.mp hy0_spec.1).1
  have hy0_min : ∀ z : Fin m → ℤ, z ≠ 0 → ‖z‖ ≤ ‖y0‖ → rem y0 ≤ rem z := by
    intro z hz hle
    have hz_nat : natNormVec z ≤ 1 := by
      have h1 : (natNormVec z : ℝ) ≤ (natNormVec y0 : ℝ) := by
        simpa [norm_eq_natNormVec] using hle
      exact (Nat.cast_le.mp h1).trans (mem_nonzeroBox_iff.mp hy0_spec.1).2
    exact hy0_spec.2 z (mem_nonzeroBox_iff.mpr ⟨hz, hz_nat⟩)
  -- Inductive step constructing the next best approximation from the current one.
  have hstep : ∀ yk : Fin m → ℤ,
      (yk ≠ 0 ∧ ∀ z : Fin m → ℤ, z ≠ 0 → ‖z‖ ≤ ‖yk‖ → rem yk ≤ rem z) →
      ∃ yk1 : Fin m → ℤ,
        (yk1 ≠ 0 ∧ ∀ z : Fin m → ℤ, z ≠ 0 → ‖z‖ ≤ ‖yk1‖ → rem yk1 ≤ rem z) ∧
        ‖yk‖ < ‖yk1‖ ∧ rem yk1 < rem yk ∧
        ∀ z : Fin m → ℤ, z ≠ 0 → ‖z‖ < ‖yk1‖ → rem yk ≤ rem z := by
    intro yk ⟨hyk_ne, hyk_min⟩
    have hrem_pos : 0 < rem yk := distIntVec_transpose_pos_of_maxRank hA hyk_ne
    have hex_N : ∃ N : ℕ, ∃ z : Fin m → ℤ, z ≠ 0 ∧ natNormVec z = N ∧ rem z < rem yk := by
      obtain ⟨z, hz_ne, hz_lt⟩ := exists_distIntVec_transpose_lt hm hn A hrem_pos
      exact ⟨natNormVec z, z, hz_ne, rfl, hz_lt⟩
    let Nstar : ℕ := Nat.find hex_N
    have hNstar_spec := Nat.find_spec hex_N
    let shell : Finset (Fin m → ℤ) :=
      (nonzeroBox Nstar).filter (fun z ↦ natNormVec z = Nstar)
    have hshell_ne : shell.Nonempty := by
      obtain ⟨z₀, hz₀_ne, hz₀_norm, _⟩ := hNstar_spec
      exact ⟨z₀, Finset.mem_filter.mpr ⟨mem_nonzeroBox_iff.mpr ⟨hz₀_ne, hz₀_norm.le⟩, hz₀_norm⟩⟩
    obtain ⟨yk1, hyk1_mem, hyk1_min⟩ := Finset.exists_min_image shell rem hshell_ne
    have hyk1_box := (Finset.mem_filter.mp hyk1_mem).1
    have hyk1_norm_eq : natNormVec yk1 = Nstar := (Finset.mem_filter.mp hyk1_mem).2
    have hyk1_ne : yk1 ≠ 0 := (mem_nonzeroBox_iff.mp hyk1_box).1
    have hrem_lt : rem yk1 < rem yk := by
      obtain ⟨z₀, hz₀_ne, hz₀_norm, hz₀_lt⟩ := hNstar_spec
      have hz₀_mem : z₀ ∈ shell :=
        Finset.mem_filter.mpr ⟨mem_nonzeroBox_iff.mpr ⟨hz₀_ne, hz₀_norm.le⟩, hz₀_norm⟩
      exact (hyk1_min z₀ hz₀_mem).trans_lt hz₀_lt
    have hbefore : ∀ z : Fin m → ℤ, z ≠ 0 → ‖z‖ < ‖yk1‖ → rem yk ≤ rem z := by
      intro z hz hlt
      have hlt_nat : natNormVec z < Nstar := by
        rw [← hyk1_norm_eq]
        have hlt' : (natNormVec z : ℝ) < (natNormVec yk1 : ℝ) := by
          simpa [norm_eq_natNormVec] using hlt
        exact Nat.cast_lt.mp hlt'
      have hnot := Nat.find_min hex_N hlt_nat
      push Not at hnot
      exact hnot z hz rfl
    have hnorm_lt : ‖yk‖ < ‖yk1‖ := by
      by_contra hle
      push Not at hle
      exact not_lt_of_ge (hyk_min yk1 hyk1_ne hle) hrem_lt
    have hyk1_min_le : ∀ z : Fin m → ℤ, z ≠ 0 → ‖z‖ ≤ ‖yk1‖ → rem yk1 ≤ rem z := by
      intro z hz hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hrem_lt.le.trans (hbefore z hz hlt)
      · have hz_norm : natNormVec z = Nstar := by
          rw [← hyk1_norm_eq]
          have heq' : (natNormVec z : ℝ) = (natNormVec yk1 : ℝ) := by
            simpa [norm_eq_natNormVec] using heq
          exact Nat.cast_injective heq'
        have hz_mem : z ∈ shell :=
          Finset.mem_filter.mpr ⟨mem_nonzeroBox_iff.mpr ⟨hz, hz_norm.le⟩, hz_norm⟩
        exact hyk1_min z hz_mem
    exact ⟨yk1, ⟨hyk1_ne, hyk1_min_le⟩, hnorm_lt, hrem_lt, hbefore⟩
  let P : Type :=
    {z : Fin m → ℤ // z ≠ 0 ∧ ∀ w : Fin m → ℤ, w ≠ 0 → ‖w‖ ≤ ‖z‖ → rem z ≤ rem w}
  let stepFn : P → P := fun p ↦ ⟨(hstep p.1 p.2).choose, (hstep p.1 p.2).choose_spec.1⟩
  let seq : ℕ → P := Nat.rec ⟨y0, hy0_ne, hy0_min⟩ (fun _ p ↦ stepFn p)
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2.1, ?_, ?_, ?_⟩
  · exact strictMono_nat_of_lt_succ fun k ↦ (hstep (seq k).1 (seq k).2).choose_spec.2.1
  · exact strictAnti_nat_of_succ_lt fun k ↦ (hstep (seq k).1 (seq k).2).choose_spec.2.2.1
  · intro k z hz hlt
    exact (hstep (seq k).1 (seq k).2).choose_spec.2.2.2 z hz hlt

/-! ### Section 5: Avoidance sets, `Prop_subset`, `thm_counter`, and Remark 1.7(1)–(2) -/

/-- The sequence `\gamma_k` defined for `k \ge 1` (corresponding to `k + 1 \ge 2` in 1-based
indexing) by `\gamma_k = \max((Y_{k+1}^{m/n} M_k)^{n/(m+n)}, (Y_{k+2}^{m/n} M_{k+1})^{n/(m+n)})`,
with `\gamma_0 = 0`. -/
def counterGamma {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (y : ℕ → Fin m → ℤ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else max
    ((‖y k‖ ^ ((m : ℝ) / (n : ℝ)) * distIntVec (B *ᵥ (fun i ↦ (y (k - 1) i : ℝ)))) ^
      ((n : ℝ) / ((m : ℝ) + (n : ℝ))))
    ((‖y (k + 1)‖ ^ ((m : ℝ) / (n : ℝ)) * distIntVec (B *ᵥ (fun i ↦ (y k i : ℝ)))) ^
      ((n : ℝ) / ((m : ℝ) + (n : ℝ))))

/-- Definitional unfolding of `counterGamma`. -/
theorem counterGamma_def {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (y : ℕ → Fin m → ℤ) (k : ℕ) :
    counterGamma B y k =
      if k = 0 then 0
      else max
        ((‖y k‖ ^ ((m : ℝ) / (n : ℝ)) * distIntVec (B *ᵥ (fun i ↦ (y (k - 1) i : ℝ)))) ^
          ((n : ℝ) / ((m : ℝ) + (n : ℝ))))
        ((‖y (k + 1)‖ ^ ((m : ℝ) / (n : ℝ)) * distIntVec (B *ᵥ (fun i ↦ (y k i : ℝ)))) ^
          ((n : ℝ) / ((m : ℝ) + (n : ℝ)))) :=
  rfl

@[simp]
theorem counterGamma_zero {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (y : ℕ → Fin m → ℤ) :
    counterGamma B y 0 = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem counterGamma_of_ne_zero {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (y : ℕ → Fin m → ℤ)
    {k : ℕ} (hk : k ≠ 0) :
    counterGamma B y k =
      max
        ((‖y k‖ ^ ((m : ℝ) / (n : ℝ)) * distIntVec (B *ᵥ (fun i ↦ (y (k - 1) i : ℝ)))) ^
          ((n : ℝ) / ((m : ℝ) + (n : ℝ))))
        ((‖y (k + 1)‖ ^ ((m : ℝ) / (n : ℝ)) * distIntVec (B *ᵥ (fun i ↦ (y k i : ℝ)))) ^
          ((n : ℝ) / ((m : ℝ) + (n : ℝ)))) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hk

@[simp]
theorem counterGamma_nonneg {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) (y : ℕ → Fin m → ℤ) (k : ℕ) :
    0 ≤ counterGamma B y k := by
  rw [counterGamma_def]
  split_ifs
  · exact le_rfl
  · exact le_max_of_le_left (Real.rpow_nonneg
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (distIntVec_nonneg _)) _)

/-- The avoidance set `B_\alpha(\{\gamma_k\}) = \{b \in [0, 1]^m : \|b \cdot y_k\|_\mathbb{Z} >
\alpha \gamma_k \text{ for all sufficiently large } k\}`. -/
def avoidanceSet {m : ℕ} (y : ℕ → Fin m → ℤ) (γ : ℕ → ℝ) (α : ℝ) : Set (Fin m → ℝ) :=
  {b ∈ Set.Icc (0 : Fin m → ℝ) 1 |
    ∀ᶠ k in Filter.atTop, α * γ k < distIntVec (fun _ : Fin 1 ↦ ∑ i, b i * (y k i : ℝ))}

/-- Definitional unfolding of `avoidanceSet`. -/
theorem avoidanceSet_def {m : ℕ} (y : ℕ → Fin m → ℤ) (γ : ℕ → ℝ) (α : ℝ) :
    avoidanceSet y γ α =
      {b ∈ Set.Icc (0 : Fin m → ℝ) 1 |
        ∀ᶠ k in Filter.atTop, α * γ k < distIntVec (fun _ : Fin 1 ↦ ∑ i, b i * (y k i : ℝ))} :=
  rfl

/-- Bilinear transference inequality relating `\|b \cdot y\|_\mathbb{Z}`, `\|A q - b\|_\mathbb{Z}`,
and `\|{}^t A y\|_\mathbb{Z}`:
`\|b \cdot y\|_\mathbb{Z} \le m \|y\| \|A q - b\|_\mathbb{Z} + n \|q\| \|{}^t A y\|_\mathbb{Z}`. -/
theorem distIntVec_dot_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (q : Fin n → ℤ) (y : Fin m → ℤ) :
    distIntVec (fun _ : Fin 1 ↦ ∑ i : Fin m, b i * (y i : ℝ)) ≤
      (m : ℝ) * ‖y‖ * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) +
        (n : ℝ) * ‖q‖ * distIntVec (A.transpose *ᵥ (fun i ↦ (y i : ℝ))) := by
  let p : Fin m → ℤ := fun i ↦ round ((A *ᵥ (fun j ↦ (q j : ℝ)) - b) i)
  let r : Fin n → ℤ := fun j ↦ round ((A.transpose *ᵥ (fun i ↦ (y i : ℝ))) j)
  let K : ℤ := ∑ j : Fin n, q j * r j - ∑ i : Fin m, p i * y i
  have h1d_le : distIntVec (fun _ : Fin 1 ↦ ∑ i : Fin m, b i * (y i : ℝ)) ≤
      |(∑ i : Fin m, b i * (y i : ℝ)) - (K : ℝ)| := by
    rw [distIntVec_le_iff (abs_nonneg _)]
    intro _
    rw [UnitAddCircle.norm_eq]
    exact round_le _ K
  have hid : (∑ i : Fin m, b i * (y i : ℝ)) - (K : ℝ) =
      (∑ j : Fin n, (q j : ℝ) * ((A.transpose *ᵥ (fun i ↦ (y i : ℝ))) j - (r j : ℝ))) -
        (∑ i : Fin m, ((A *ᵥ (fun j ↦ (q j : ℝ)) - b) i - (p i : ℝ)) * (y i : ℝ)) := by
    simp only [K, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.sub_apply]
    push_cast
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    have hswap : (∑ j : Fin n, ∑ i : Fin m, (q j : ℝ) * (A i j * (y i : ℝ))) =
        ∑ i : Fin m, ∑ j : Fin n, A i j * (q j : ℝ) * (y i : ℝ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap]
    ring
  have hterm1 : |∑ j : Fin n, (q j : ℝ) * ((A.transpose *ᵥ (fun i ↦ (y i : ℝ))) j - (r j : ℝ))| ≤
      (n : ℝ) * ‖q‖ * distIntVec (A.transpose *ᵥ (fun i ↦ (y i : ℝ))) := by
    calc
      |∑ j : Fin n, (q j : ℝ) * ((A.transpose *ᵥ (fun i ↦ (y i : ℝ))) j - (r j : ℝ))| ≤
          ∑ j : Fin n, |(q j : ℝ) * ((A.transpose *ᵥ (fun i ↦ (y i : ℝ))) j - (r j : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, ‖q‖ * distIntVec (A.transpose *ᵥ (fun i ↦ (y i : ℝ))) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        have hqj : |(q j : ℝ)| ≤ ‖q‖ := by
          simpa [Int.norm_eq_abs] using norm_le_pi_norm q j
        have hrj : |(A.transpose *ᵥ (fun i ↦ (y i : ℝ))) j - (r j : ℝ)| ≤
            distIntVec (A.transpose *ᵥ (fun i ↦ (y i : ℝ))) := by
          dsimp only [r]
          rw [← UnitAddCircle.norm_eq]
          exact norm_le_pi_norm (torusProj (A.transpose *ᵥ (fun i ↦ (y i : ℝ)))) j
        exact mul_le_mul hqj hrj (abs_nonneg _) (norm_nonneg q)
      _ = (n : ℝ) * ‖q‖ * distIntVec (A.transpose *ᵥ (fun i ↦ (y i : ℝ))) := by
        simp [Finset.sum_const, mul_assoc]
  have hterm2 : |∑ i : Fin m, ((A *ᵥ (fun j ↦ (q j : ℝ)) - b) i - (p i : ℝ)) * (y i : ℝ)| ≤
      (m : ℝ) * ‖y‖ * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) := by
    calc
      |∑ i : Fin m, ((A *ᵥ (fun j ↦ (q j : ℝ)) - b) i - (p i : ℝ)) * (y i : ℝ)| ≤
          ∑ i : Fin m, |((A *ᵥ (fun j ↦ (q j : ℝ)) - b) i - (p i : ℝ)) * (y i : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) * ‖y‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        have hyi : |(y i : ℝ)| ≤ ‖y‖ := by
          simpa [Int.norm_eq_abs] using norm_le_pi_norm y i
        have hpi : |(A *ᵥ (fun j ↦ (q j : ℝ)) - b) i - (p i : ℝ)| ≤
            distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) := by
          dsimp only [p]
          rw [← UnitAddCircle.norm_eq]
          exact norm_le_pi_norm (torusProj (A *ᵥ (fun j ↦ (q j : ℝ)) - b)) i
        exact mul_le_mul hpi hyi (abs_nonneg _) (distIntVec_nonneg _)
      _ = (m : ℝ) * ‖y‖ * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) := by
        simp [Finset.sum_const]
        ring
  calc
    distIntVec (fun _ : Fin 1 ↦ ∑ i : Fin m, b i * (y i : ℝ)) ≤
        |(∑ i : Fin m, b i * (y i : ℝ)) - (K : ℝ)| := h1d_le
    _ ≤ |∑ j : Fin n, (q j : ℝ) * ((A.transpose *ᵥ (fun i ↦ (y i : ℝ))) j - (r j : ℝ))| +
          |∑ i : Fin m, ((A *ᵥ (fun j ↦ (q j : ℝ)) - b) i - (p i : ℝ)) * (y i : ℝ)| := by
        rw [hid, sub_eq_add_neg]
        simpa [abs_neg] using abs_add_le
          (∑ j : Fin n, (q j : ℝ) * ((A.transpose *ᵥ (fun i ↦ (y i : ℝ))) j - (r j : ℝ)))
          (-(∑ i : Fin m, ((A *ᵥ (fun j ↦ (q j : ℝ)) - b) i - (p i : ℝ)) * (y i : ℝ)))
    _ ≤ (n : ℝ) * ‖q‖ * distIntVec (A.transpose *ᵥ (fun i ↦ (y i : ℝ))) +
          (m : ℝ) * ‖y‖ * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) := add_le_add hterm1 hterm2
    _ = (m : ℝ) * ‖y‖ * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) +
          (n : ℝ) * ‖q‖ * distIntVec (A.transpose *ᵥ (fun i ↦ (y i : ℝ))) := add_comm _ _

private lemma tendsto_norm_of_isBestApproxSeq {m n : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {y : ℕ → Fin m → ℤ} (hy : IsBestApproxSeq B y) :
    Tendsto (fun k : ℕ ↦ ‖y k‖) atTop atTop := by
  have hnat_mono : StrictMono (fun k ↦ natNormVec (y k)) := by
    intro a b hab
    have hlt : (natNormVec (y a) : ℝ) < (natNormVec (y b) : ℝ) := by
      simpa [norm_eq_natNormVec] using hy.2.1 hab
    exact Nat.cast_lt.mp hlt
  refine tendsto_atTop_mono (fun k : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
  rw [norm_eq_natNormVec]
  exact Nat.cast_le.mpr (hnat_mono.id_le k)

/-- Inclusion `B_\alpha(\{\gamma_k\}) \subseteq \mathrm{Bad}_A((\alpha - n) / m)` for every
`\alpha \in \mathbb{R}` and best approximation sequence `y` of `{}^t A`. -/
theorem avoidanceSet_subset_badApproxSetDelta {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) {y : ℕ → Fin m → ℤ}
    (hy : IsBestApproxSeq A.transpose y) (α : ℝ) :
    avoidanceSet y (counterGamma A.transpose y) α ⊆
      badApproxSetDelta A ((α - (n : ℝ)) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmn_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by positivity
  by_cases hα_le : α ≤ (n : ℝ)
  · intro b hb
    refine ⟨hb.1, fun hmem ↦ ?_⟩
    obtain ⟨q, hq⟩ := hmem.2.nonempty
    have hδ_le : (α - (n : ℝ)) / (m : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hm_pos.le
    have hle0 : ((α - (n : ℝ)) / (m : ℝ)) * ‖q‖ ^ (-(n : ℝ) / (m : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hδ_le (Real.rpow_nonneg (norm_nonneg q) _)
    have hlt : distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) <
        ((α - (n : ℝ)) / (m : ℝ)) * ‖q‖ ^ (-(n : ℝ) / (m : ℝ)) := hq
    linarith [distIntVec_nonneg (A *ᵥ (fun j ↦ (q j : ℝ)) - b)]
  · push Not at hα_le
    set δ : ℝ := (α - (n : ℝ)) / (m : ℝ)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hα_le) hm_pos
    set Y : ℕ → ℝ := fun k ↦ ‖y k‖
    set M : ℕ → ℝ := fun k ↦ distIntVec (A.transpose *ᵥ (fun i ↦ (y k i : ℝ)))
    set γ : ℕ → ℝ := counterGamma A.transpose y
    have hY_ge_one : ∀ k : ℕ, 1 ≤ Y k := by
      intro k
      dsimp only [Y]
      rw [norm_eq_natNormVec]
      have hne : natNormVec (y k) ≠ 0 := (natNormVec_eq_zero_iff (y k)).not.mpr (hy.1 k)
      exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hne)
    have hY_pos : ∀ k : ℕ, 0 < Y k := fun k ↦ zero_lt_one.trans_le (hY_ge_one k)
    have hM_pos : ∀ k : ℕ, 0 < M k := fun k ↦
      lt_of_le_of_lt (distIntVec_nonneg _) (hy.2.2.1 (Nat.lt_succ_self k))
    have hγ_ge_right : ∀ {k : ℕ}, 1 ≤ k →
        (Y (k + 1) ^ ((m : ℝ) / (n : ℝ)) * M k) ^ ((n : ℝ) / ((m : ℝ) + (n : ℝ))) ≤ γ k := by
      intro k hk
      dsimp only [γ, Y, M]
      rw [counterGamma_of_ne_zero A.transpose y (by omega)]
      exact le_max_right _ _
    have hγ_pos : ∀ {k : ℕ}, 1 ≤ k → 0 < γ k := by
      intro k hk
      refine lt_of_lt_of_le ?_ (hγ_ge_right hk)
      exact Real.rpow_pos_of_pos
        (mul_pos (Real.rpow_pos_of_pos (hY_pos (k + 1)) _) (hM_pos k)) _
    let U : ℕ → ℝ := fun k ↦ (Y k / γ k) ^ ((m : ℝ) / (n : ℝ))
    let V : ℕ → ℝ := fun k ↦ γ k / M k
    have hY_tendsto : Tendsto Y atTop atTop := tendsto_norm_of_isBestApproxSeq hy
    have hV_tendsto : Tendsto V atTop atTop := by
      set p : ℝ := (n : ℝ) / ((m : ℝ) + (n : ℝ))
      set qexp : ℝ := (m : ℝ) / ((m : ℝ) + (n : ℝ))
      have hqexp_pos : 0 < qexp := div_pos hm_pos hmn_pos
      have hM0_pos : 0 < M 0 ^ (-qexp) := Real.rpow_pos_of_pos (hM_pos 0) _
      have hV_lb : ∀ k ≥ 1, Y (k + 1) ^ qexp * M 0 ^ (-qexp) ≤ V k := by
        intro k hk
        have h1 := div_le_div_of_nonneg_right (hγ_ge_right hk) (hM_pos k).le
        have hpow_eq : (Y (k + 1) ^ ((m : ℝ) / (n : ℝ)) * M k) ^ p / M k =
            Y (k + 1) ^ qexp * M k ^ (-qexp) := by
          rw [Real.mul_rpow (Real.rpow_nonneg (hY_pos _).le _) (hM_pos k).le,
            ← Real.rpow_mul (hY_pos _).le, div_eq_mul_inv, ← Real.rpow_neg_one (M k),
            mul_assoc, ← Real.rpow_add (hM_pos k)]
          have he1 : (m : ℝ) / (n : ℝ) * p = qexp := by
            dsimp only [p, qexp]
            field_simp [hn_pos.ne', hmn_pos.ne']
          have he2 : p + -1 = -qexp := by
            dsimp only [p, qexp]
            field_simp [hmn_pos.ne']
            ring
          rw [he1, he2]
        have hM_le : M 0 ^ (-qexp) ≤ M k ^ (-qexp) :=
          Real.rpow_le_rpow_of_nonpos (hM_pos k) (hy.2.2.1.antitone (Nat.zero_le k))
            (neg_nonpos.mpr hqexp_pos.le)
        calc
          Y (k + 1) ^ qexp * M 0 ^ (-qexp) ≤ Y (k + 1) ^ qexp * M k ^ (-qexp) :=
            mul_le_mul_of_nonneg_left hM_le (Real.rpow_nonneg (hY_pos _).le _)
          _ = (Y (k + 1) ^ ((m : ℝ) / (n : ℝ)) * M k) ^ p / M k := hpow_eq.symm
          _ ≤ V k := h1
      have htend1 : Tendsto (fun k : ℕ ↦ Y (k + 1) ^ qexp * M 0 ^ (-qexp)) atTop atTop :=
        ((tendsto_rpow_atTop hqexp_pos).comp
          (hY_tendsto.comp (tendsto_add_atTop_nat 1))).atTop_mul_const hM0_pos
      rw [tendsto_atTop] at htend1 ⊢
      intro B
      filter_upwards [htend1 B, eventually_ge_atTop 1] with k hk hk1
      exact hk.trans (hV_lb k hk1)
    have hU_succ_le_V : ∀ {k : ℕ}, 1 ≤ k → U (k + 1) ≤ V k := by
      intro k hk
      set p : ℝ := (n : ℝ) / ((m : ℝ) + (n : ℝ))
      have hγk1 : (Y (k + 1) ^ ((m : ℝ) / (n : ℝ)) * M k) ^ p ≤ γ (k + 1) := by
        dsimp only [γ, Y, M]
        rw [counterGamma_of_ne_zero A.transpose y (Nat.succ_ne_zero k), Nat.succ_sub_one]
        exact le_max_left (α := ℝ) _ _
      have hbase_pos : 0 < (Y (k + 1) ^ ((m : ℝ) / (n : ℝ)) * M k) ^ p :=
        Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos (hY_pos (k + 1)) _) (hM_pos k)) _
      have hγk1_pos : 0 < γ (k + 1) := hγ_pos (by omega)
      have hdiv_le : Y (k + 1) / γ (k + 1) ≤
          Y (k + 1) / (Y (k + 1) ^ ((m : ℝ) / (n : ℝ)) * M k) ^ p :=
        div_le_div_of_nonneg_left (G₀ := ℝ) (hY_pos (k + 1)).le hbase_pos hγk1
      have hrpow_le : U (k + 1) ≤
          (Y (k + 1) / (Y (k + 1) ^ ((m : ℝ) / (n : ℝ)) * M k) ^ p) ^ ((m : ℝ) / (n : ℝ)) :=
        Real.rpow_le_rpow (div_nonneg (hY_pos (k + 1)).le hγk1_pos.le) hdiv_le
          (div_nonneg hm_pos.le hn_pos.le)
      have heq_rhs :
          (Y (k + 1) / (Y (k + 1) ^ ((m : ℝ) / (n : ℝ)) * M k) ^ p) ^ ((m : ℝ) / (n : ℝ)) =
            (Y (k + 1) ^ ((m : ℝ) / (n : ℝ)) * M k) ^ p / M k := by
        set A₀ : ℝ := Y (k + 1) ^ ((m : ℝ) / (n : ℝ)) * M k
        have hA₀_pos : 0 < A₀ := mul_pos (Real.rpow_pos_of_pos (hY_pos (k + 1)) _) (hM_pos k)
        have hBp_pos : 0 < A₀ ^ p := Real.rpow_pos_of_pos hA₀_pos p
        rw [Real.div_rpow (hY_pos (k + 1)).le hBp_pos.le,
          div_eq_div_iff (Real.rpow_pos_of_pos hBp_pos _).ne' (hM_pos k).ne']
        nth_rw 1 [← Real.rpow_one (A₀ ^ p)]
        rw [← Real.rpow_add hBp_pos, ← Real.rpow_mul hA₀_pos.le]
        have hexp1 : p * (1 + (m : ℝ) / (n : ℝ)) = 1 := by
          dsimp only [p]
          field_simp [hn_pos.ne', hmn_pos.ne']
          ring
        rw [hexp1, Real.rpow_one]
      exact hrpow_le.trans ((heq_rhs.le).trans
        (div_le_div_of_nonneg_right (hγ_ge_right hk) (hM_pos k).le))
    intro b hb
    refine ⟨hb.1, fun hmem ↦ ?_⟩
    obtain ⟨K₀, hK₀⟩ := (hb.2.and (eventually_ge_atTop 1)).exists_forall_of_atTop
    let R : ℕ := ⌈max (U K₀) 1⌉₊
    let box : Finset (Fin n → ℤ) :=
      Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)
    have hdiff := hmem.2.sdiff (Finset.finite_toSet box)
    obtain ⟨q, hq_approx, hq_not_small⟩ := hdiff.nonempty
    have hq_ge : max (U K₀) 1 ≤ ‖q‖ := by
      by_contra hlt
      push Not at hlt
      apply hq_not_small
      simp only [box, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
      intro j
      rw [← abs_le]
      have hqj : |(q j : ℝ)| ≤ (R : ℝ) := by
        have h1 : |(q j : ℝ)| ≤ ‖q‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm q j
        exact h1.trans (hlt.le.trans (Nat.le_ceil _))
      exact_mod_cast hqj
    have hq_norm_pos : 0 < ‖q‖ := zero_lt_one.trans_le ((le_max_right _ _).trans hq_ge)
    have hex_V : ∃ k : ℕ, K₀ ≤ k ∧ ‖q‖ < V k := by
      obtain ⟨k, hk⟩ := ((hV_tendsto.eventually (eventually_gt_atTop ‖q‖)).and
        (eventually_ge_atTop K₀)).exists
      exact ⟨k, hk.2, hk.1⟩
    let k : ℕ := Nat.find hex_V
    have hk_spec : K₀ ≤ k ∧ ‖q‖ < V k := Nat.find_spec hex_V
    have hk_ge_1 : 1 ≤ k := (hK₀ K₀ le_rfl).2.trans hk_spec.1
    have hUk_le : U k ≤ ‖q‖ := by
      rcases eq_or_lt_of_le hk_spec.1 with hk_eq_K₀ | hlt_k
      · rw [← hk_eq_K₀]
        exact (le_max_left _ _).trans hq_ge
      · obtain ⟨k', hk'_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hnot := Nat.find_min hex_V (show k' < k by omega)
        push Not at hnot
        have hVk' : V k' ≤ ‖q‖ := hnot (by omega)
        have hk'_pos : 1 ≤ k' := by
          have hk0_pos : 1 ≤ K₀ := (hK₀ K₀ le_rfl).2
          omega
        rw [hk'_eq]
        exact (hU_succ_le_V hk'_pos).trans hVk'
    have hdot := distIntVec_dot_le A b q (y k)
    have hαγ : α * γ k < distIntVec (fun _ : Fin 1 ↦ ∑ i, b i * (y k i : ℝ)) :=
      (hK₀ k hk_spec.1).1
    have hVkM : (n : ℝ) * ‖q‖ * M k < (n : ℝ) * γ k := by
      have h1 : ‖q‖ * M k < V k * M k := mul_lt_mul_of_pos_right hk_spec.2 (hM_pos k)
      have h2 : V k * M k = γ k := div_mul_cancel₀ _ (hM_pos k).ne'
      rw [h2] at h1
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left h1 hn_pos
    have hstep1 :
        (α - (n : ℝ)) * γ k < (m : ℝ) * Y k * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) := by
      have hcomb : α * γ k < (m : ℝ) * Y k * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) +
          (n : ℝ) * γ k := by
        have hdot' : distIntVec (fun _ : Fin 1 ↦ ∑ i, b i * (y k i : ℝ)) ≤
            (m : ℝ) * Y k * distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) + (n : ℝ) * ‖q‖ * M k := hdot
        linarith
      linarith
    have hUk_pow : Y k / γ k ≤ ‖q‖ ^ ((n : ℝ) / (m : ℝ)) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (hY_pos k).le
        (hγ_pos hk_ge_1).le) _) hUk_le (div_nonneg hn_pos.le hm_pos.le)
      rw [← Real.rpow_mul (div_nonneg (hY_pos k).le (hγ_pos hk_ge_1).le)] at h1
      have hexp1 : (m : ℝ) / (n : ℝ) * ((n : ℝ) / (m : ℝ)) = 1 := by
        field_simp [hm_pos.ne', hn_pos.ne']
      rwa [hexp1, Real.rpow_one] at h1
    have hstep2 : δ < distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) * ‖q‖ ^ ((n : ℝ) / (m : ℝ)) := by
      have hmY_pos : 0 < (m : ℝ) * Y k := mul_pos hm_pos (hY_pos k)
      have hdiv1 : δ * (γ k / Y k) < distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) := by
        have hdiv0 : ((α - (n : ℝ)) * γ k) / ((m : ℝ) * Y k) <
            distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) :=
          (div_lt_iff₀ hmY_pos).mpr (by linarith [hstep1])
        calc
          δ * (γ k / Y k) = ((α - (n : ℝ)) * γ k) / ((m : ℝ) * Y k) := by
            dsimp only [δ]
            field_simp [hm_pos.ne', (hY_pos k).ne']
          _ < distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) := hdiv0
      have hprod1 : 1 ≤ (γ k / Y k) * ‖q‖ ^ ((n : ℝ) / (m : ℝ)) := by
        calc
          1 = (γ k / Y k) * (Y k / γ k) := by
            field_simp [(hγ_pos hk_ge_1).ne', (hY_pos k).ne']
          _ ≤ (γ k / Y k) * ‖q‖ ^ ((n : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hUk_pow (div_nonneg (hγ_pos hk_ge_1).le (hY_pos k).le)
      calc
        δ = δ * 1 := (mul_one δ).symm
        _ ≤ δ * ((γ k / Y k) * ‖q‖ ^ ((n : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod1 hδ_pos.le
        _ = (δ * (γ k / Y k)) * ‖q‖ ^ ((n : ℝ) / (m : ℝ)) := by ring
        _ < distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) * ‖q‖ ^ ((n : ℝ) / (m : ℝ)) :=
          mul_lt_mul_of_pos_right hdiv1 (Real.rpow_pos_of_pos hq_norm_pos _)
    have hcontra : δ * ‖q‖ ^ (-(n : ℝ) / (m : ℝ)) < distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) := by
      have hneg_pos : 0 < ‖q‖ ^ (-(n : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos hq_norm_pos _
      have hmul := mul_lt_mul_of_pos_right hstep2 hneg_pos
      have hexp0 : ‖q‖ ^ ((n : ℝ) / (m : ℝ)) * ‖q‖ ^ (-(n : ℝ) / (m : ℝ)) = 1 := by
        rw [← Real.rpow_add hq_norm_pos]
        have he0 : (n : ℝ) / (m : ℝ) + -(n : ℝ) / (m : ℝ) = 0 := by ring
        rw [he0, Real.rpow_zero]
      rwa [mul_assoc, hexp0, mul_one] at hmul
    exact not_lt_of_gt hcontra hq_approx

private lemma volume_affine_Icc_slice_le {c s r : ℝ} (hc : 1 ≤ |c|) (hr : 0 ≤ r) :
    volume {t ∈ Set.Icc (0 : ℝ) 1 |
      distIntVec (fun _ : Fin 1 ↦ c * t + s) ≤ r} ≤ ENNReal.ofReal (6 * r) := by
  by_cases hr_half : 1 / 2 ≤ r
  · calc
      volume {t ∈ Set.Icc (0 : ℝ) 1 | distIntVec (fun _ : Fin 1 ↦ c * t + s) ≤ r} ≤
          volume (Set.Icc (0 : ℝ) 1) := measure_mono (fun _ ht ↦ ht.1)
      _ = ENNReal.ofReal 1 := by simp [Real.volume_Icc]
      _ ≤ ENNReal.ofReal (6 * r) := ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hr_half
    have hc_pos : 0 < |c| := zero_lt_one.trans_le hc
    have hc_ne : c ≠ 0 := abs_pos.mp hc_pos
    let L : ℝ := min 0 c + s
    let R : ℝ := max 0 c + s
    let J : Finset ℤ := Finset.Icc ⌈L - r⌉ ⌊R + r⌋
    let seg : ℤ → Set ℝ := fun N ↦ {t : ℝ | |(c * t + s) - (N : ℝ)| ≤ r}
    have hsub : {t ∈ Set.Icc (0 : ℝ) 1 | distIntVec (fun _ : Fin 1 ↦ c * t + s) ≤ r} ⊆
        ⋃ N ∈ J, seg N := by
      intro t ⟨ht01, hdist⟩
      set N : ℤ := round (c * t + s)
      have habs : |(c * t + s) - (N : ℝ)| ≤ r := by
        rw [distIntVec_le_iff hr] at hdist
        have h0 := hdist 0
        rwa [UnitAddCircle.norm_eq] at h0
      have hct_bounds : L ≤ c * t + s ∧ c * t + s ≤ R := by
        dsimp only [L, R]
        rcases le_total 0 c with hc0 | hc0
        · rw [min_eq_left hc0, max_eq_right hc0]
          exact ⟨by nlinarith [ht01.1], by nlinarith [ht01.2]⟩
        · rw [min_eq_right hc0, max_eq_left hc0]
          exact ⟨by nlinarith [ht01.2], by nlinarith [ht01.1]⟩
      have hN_bounds := abs_le.mp habs
      have hN_mem : N ∈ J := by
        rw [Finset.mem_Icc]
        exact ⟨Int.ceil_le.mpr (by linarith [hct_bounds.1, hN_bounds.2]),
          Int.le_floor.mpr (by linarith [hct_bounds.2, hN_bounds.1])⟩
      exact mem_iUnion₂.mpr ⟨N, hN_mem, habs⟩
    have hseg_vol : ∀ N : ℤ, volume (seg N) ≤ ENNReal.ofReal (2 * r / |c|) := by
      intro N
      rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos'
      · have hseg_eq : seg N = Set.Icc (((N : ℝ) - s + r) / c) (((N : ℝ) - s - r) / c) := by
          ext t
          simp only [seg, mem_ofPred_eq, abs_le, mem_Icc, div_le_iff_of_neg hc_neg,
            le_div_iff_of_neg hc_neg]
          constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [hseg_eq, Real.volume_Icc, abs_of_neg hc_neg]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        field_simp [hc_neg.ne]
        ring
      · have hseg_eq : seg N = Set.Icc (((N : ℝ) - s - r) / c) (((N : ℝ) - s + r) / c) := by
          ext t
          simp only [seg, mem_ofPred_eq, abs_le, mem_Icc, div_le_iff₀ hc_pos',
            le_div_iff₀ hc_pos']
          constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [hseg_eq, Real.volume_Icc, abs_of_pos hc_pos']
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        field_simp [hc_pos'.ne']
        ring
    have hRL : R - L = |c| := by
      dsimp only [R, L]
      rcases le_total 0 c with hc0 | hc0
      · rw [min_eq_left hc0, max_eq_right hc0, abs_of_nonneg hc0]
        ring
      · rw [min_eq_right hc0, max_eq_left hc0, abs_of_nonpos hc0]
        ring
    have hcard_le : (J.card : ℝ) ≤ 3 * |c| := by
      dsimp only [J]
      rw [Int.card_Icc]
      have hcast : (((⌊R + r⌋ + 1 - ⌈L - r⌉).toNat : ℕ) : ℝ) ≤
          max ((⌊R + r⌋ + 1 - ⌈L - r⌉ : ℤ) : ℝ) 0 := by
        exact_mod_cast le_of_eq (Int.ofNat_toNat (⌊R + r⌋ + 1 - ⌈L - r⌉))
      refine hcast.trans (max_le ?_ (by positivity))
      push_cast
      have hfl : (⌊R + r⌋ : ℝ) ≤ R + r := Int.floor_le _
      have hce : L - r ≤ (⌈L - r⌉ : ℝ) := Int.le_ceil _
      linarith
    calc
      volume {t ∈ Set.Icc (0 : ℝ) 1 | distIntVec (fun _ : Fin 1 ↦ c * t + s) ≤ r} ≤
          volume (⋃ N ∈ J, seg N) := measure_mono hsub
      _ ≤ ∑ N ∈ J, volume (seg N) := measure_biUnion_finset_le J seg
      _ ≤ ∑ _N ∈ J, ENNReal.ofReal (2 * r / |c|) := Finset.sum_le_sum fun N _ ↦ hseg_vol N
      _ = ENNReal.ofReal ((J.card : ℝ) * (2 * r / |c|)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((3 * |c|) * (2 * r / |c|)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard_le (by positivity))
      _ = ENNReal.ofReal (6 * r) := by
        congr 1
        field_simp [hc_ne]
        ring

private lemma volume_badSlice_le {m : ℕ} (hm : 1 ≤ m) {y : Fin m → ℤ} (hy : y ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) :
    volume {b ∈ Set.Icc (0 : Fin m → ℝ) 1 |
      distIntVec (fun _ : Fin 1 ↦ ∑ i, b i * (y i : ℝ)) ≤ r} ≤ ENNReal.ofReal (6 * r) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Function.ne_iff] at hy
  obtain ⟨i₀, hi₀⟩ := hy
  have hc_ge_one : 1 ≤ |(y i₀ : ℝ)| := by
    have : (1 : ℤ) ≤ |y i₀| := Int.one_le_abs hi₀
    exact_mod_cast this
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) i₀
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) i₀
  let E : Set (Fin (m' + 1) → ℝ) :=
    {b ∈ Set.Icc (0 : Fin (m' + 1) → ℝ) 1 |
      distIntVec (fun _ : Fin 1 ↦ ∑ i, b i * (y i : ℝ)) ≤ r}
  have hE_meas : MeasurableSet E := by
    have hcont : Continuous (fun b : Fin (m' + 1) → ℝ ↦
        distIntVec (fun _ : Fin 1 ↦ ∑ i, b i * (y i : ℝ))) := by
      simp only [distIntVec_def]
      refine continuous_norm.comp (continuous_pi fun _ ↦ ?_)
      exact (AddCircle.continuous_mk' 1).comp (by fun_prop)
    exact isClosed_Icc.measurableSet.inter (isClosed_le hcont continuous_const).measurableSet
  have hvol_eq : volume E = (volume.prod volume) (e.symm ⁻¹' E) := by
    have h1 := hmp.measure_preimage (e.symm.measurable hE_meas).nullMeasurableSet
    have hpre_eq : e ⁻¹' (e.symm ⁻¹' E) = E := by
      ext b
      simp
    rwa [hpre_eq] at h1
  rw [hvol_eq, Measure.prod_apply_symm (e.symm.measurable hE_meas)]
  have hslice_le : ∀ b' : Fin m' → ℝ,
      volume ((fun t : ℝ ↦ (t, b')) ⁻¹' (e.symm ⁻¹' E)) ≤
        (Set.Icc (0 : Fin m' → ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (6 * r)) b' := by
    intro b'
    by_cases hb' : b' ∈ Set.Icc (0 : Fin m' → ℝ) 1
    · rw [Set.indicator_of_mem hb']
      have hpre_sub : ((fun t : ℝ ↦ (t, b')) ⁻¹' (e.symm ⁻¹' E)) ⊆
          {t ∈ Set.Icc (0 : ℝ) 1 |
            distIntVec (fun _ : Fin 1 ↦
              (y i₀ : ℝ) * t + ∑ j : Fin m', b' j * (y (i₀.succAbove j) : ℝ)) ≤ r} := by
        intro t ht
        simp only [E, mem_preimage, mem_ofPred_eq, mem_Icc, Pi.le_def, Pi.zero_apply,
          Pi.one_apply] at ht
        have he_i₀ : (e.symm (t, b')) i₀ = t := by
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hsum_split : ∑ i : Fin (m' + 1), (e.symm (t, b')) i * (y i : ℝ) =
            (y i₀ : ℝ) * t + ∑ j : Fin m', b' j * (y (i₀.succAbove j) : ℝ) := by
          rw [Fin.sum_univ_succAbove _ i₀, he_i₀]
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, mul_comm]
        rw [hsum_split] at ht
        exact ⟨⟨by simpa [he_i₀] using ht.1.1 i₀, by simpa [he_i₀] using ht.1.2 i₀⟩, ht.2⟩
      exact (measure_mono hpre_sub).trans (volume_affine_Icc_slice_le hc_ge_one hr)
    · rw [Set.indicator_of_notMem hb']
      have hemp : ((fun t : ℝ ↦ (t, b')) ⁻¹' (e.symm ⁻¹' E)) = ∅ := by
        ext t
        simp only [E, mem_preimage, mem_empty_iff_false, iff_false]
        rintro ⟨hb_Icc, -⟩
        apply hb'
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using hb_Icc.1 (i₀.succAbove j)
        · simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using hb_Icc.2 (i₀.succAbove j)
      rw [hemp, measure_empty]
  calc
    ∫⁻ b' : Fin m' → ℝ, volume ((fun t : ℝ ↦ (t, b')) ⁻¹' (e.symm ⁻¹' E)) ≤
        ∫⁻ b' : Fin m' → ℝ,
          (Set.Icc (0 : Fin m' → ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (6 * r)) b' :=
      lintegral_mono hslice_le
    _ = ENNReal.ofReal (6 * r) := by
      rw [lintegral_indicator isClosed_Icc.measurableSet, setLIntegral_const]
      simp [Real.volume_Icc_pi]

/-- If `\sum_{k \ge 1} \gamma_k < \infty` for a sequence of best approximations `y` of `{}^t A`,
then for every `\delta > 0`, `\mathrm{Bad}_A(\delta)` has full Lebesgue measure `1` in
`[0, 1]^m`. -/
theorem volume_badApproxSetDelta_eq_one_of_summable_counterGamma {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    {y : ℕ → Fin m → ℤ} (hy : IsBestApproxSeq A.transpose y)
    (hsum : Summable (counterGamma A.transpose y)) {δ : ℝ} (hδ : 0 < δ) :
    volume (badApproxSetDelta A δ) = 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let α : ℝ := (m : ℝ) * δ + (n : ℝ)
  have hα : 0 < α := by positivity
  have hα_eq : (α - (n : ℝ)) / (m : ℝ) = δ := by
    dsimp only [α]
    field_simp [hm_pos.ne']
    ring
  let γ : ℕ → ℝ := counterGamma A.transpose y
  let E : ℕ → Set (Fin m → ℝ) := fun k ↦
    {b ∈ Set.Icc (0 : Fin m → ℝ) 1 |
      distIntVec (fun _ : Fin 1 ↦ ∑ i, b i * (y k i : ℝ)) ≤ α * γ k}
  have hcompl_sub :
      Set.Icc (0 : Fin m → ℝ) 1 \ avoidanceSet y γ α ⊆ Filter.limsup E Filter.atTop := by
    intro b ⟨hb01, hnot_av⟩
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, mem_iInter, mem_iUnion]
    intro N
    rw [avoidanceSet_def, mem_ofPred_eq, not_and_or, Filter.eventually_atTop] at hnot_av
    rcases hnot_av with hnot01 | hnot_ev
    · exact absurd hb01 hnot01
    · push Not at hnot_ev
      obtain ⟨k, hkN, hkle⟩ := hnot_ev N
      exact ⟨k, hkN, hb01, hkle⟩
  have hsum_scaled : Summable (fun k : ℕ ↦ 6 * α * γ k) := hsum.mul_left (6 * α)
  have hvol_E : ∀ k : ℕ, volume (E k) ≤ ENNReal.ofReal (6 * α * γ k) := by
    intro k
    have h1 := volume_badSlice_le hm (hy.1 k)
      (mul_nonneg hα.le (counterGamma_nonneg A.transpose y k))
    rwa [← mul_assoc] at h1
  have htsum_ne_top : (∑' k : ℕ, volume (E k)) ≠ ⊤ :=
    ne_top_of_le_ne_top hsum_scaled.tsum_ofReal_ne_top (tsum_le_tsum hvol_E)
  have hcompl_zero : volume (Set.Icc (0 : Fin m → ℝ) 1 \ avoidanceSet y γ α) = 0 :=
    measure_mono_null hcompl_sub (MeasureTheory.measure_limsup_atTop_eq_zero htsum_ne_top)
  have hav_vol : volume (avoidanceSet y γ α) = 1 := by
    have hav_sub : avoidanceSet y γ α ⊆ Set.Icc (0 : Fin m → ℝ) 1 := fun _ hb ↦ hb.1
    have hmeas_av : MeasurableSet (avoidanceSet y γ α) := by
      have heq : avoidanceSet y γ α =
          Set.Icc (0 : Fin m → ℝ) 1 \ (Set.Icc (0 : Fin m → ℝ) 1 \ avoidanceSet y γ α) := by
        ext b
        simp only [Set.mem_sdiff]
        tauto
      rw [heq]
      refine isClosed_Icc.measurableSet.diff ?_
      have hdiff_eq : Set.Icc (0 : Fin m → ℝ) 1 \ avoidanceSet y γ α =
          Filter.limsup E Filter.atTop := by
        refine subset_antisymm hcompl_sub ?_
        intro b hb
        rw [Filter.limsup_eq_iInf_iSup_of_nat] at hb
        simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, mem_iInter, mem_iUnion] at hb
        obtain ⟨k, _, hbk⟩ := hb 0
        refine ⟨hbk.1, fun hav ↦ ?_⟩
        obtain ⟨N, hN⟩ := hav.2.exists_forall_of_atTop
        obtain ⟨k', hk'N, hbk'⟩ := hb N
        exact not_lt_of_ge hbk'.2 (hN k' hk'N)
      rw [hdiff_eq, Filter.limsup_eq_iInf_iSup_of_nat]
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
      refine MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun k ↦
        MeasurableSet.iUnion fun _ ↦ ?_
      have hcont : Continuous (fun b : Fin m → ℝ ↦
          distIntVec (fun _ : Fin 1 ↦ ∑ i, b i * (y k i : ℝ))) := by
        simp only [distIntVec_def]
        refine continuous_norm.comp (continuous_pi fun _ ↦ ?_)
        exact (AddCircle.continuous_mk' 1).comp (by fun_prop)
      exact isClosed_Icc.measurableSet.inter (isClosed_le hcont continuous_const).measurableSet
    have hdiff_add := MeasureTheory.measure_sdiff_add_inter
      (μ := (volume : Measure (Fin m → ℝ))) (Set.Icc (0 : Fin m → ℝ) 1) hmeas_av
    rw [inter_eq_right.mpr hav_sub, hcompl_zero, zero_add] at hdiff_add
    simpa [Real.volume_Icc_pi] using hdiff_add
  have hsub_bad : avoidanceSet y γ α ⊆ badApproxSetDelta A δ := by
    rw [← hα_eq]
    exact avoidanceSet_subset_badApproxSetDelta hm hn A hy α
  refine le_antisymm ?_ (hav_vol ▸ measure_mono hsub_bad)
  calc
    volume (badApproxSetDelta A δ) ≤ volume (Set.Icc (0 : Fin m → ℝ) 1) :=
      measure_mono (fun _ hb ↦ hb.1)
    _ = 1 := by simp [Real.volume_Icc_pi]

/-- Under the hypotheses of `volume_badApproxSetDelta_eq_one_of_summable_counterGamma`, the
complement `[0, 1]^m \ \mathrm{Bad}_A(\delta)` has Lebesgue measure zero. -/
theorem volume_Icc_sdiff_badApproxSetDelta_eq_zero_of_summable_counterGamma {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    {y : ℕ → Fin m → ℤ} (hy : IsBestApproxSeq A.transpose y)
    (hsum : Summable (counterGamma A.transpose y)) {δ : ℝ} (hδ : 0 < δ) :
    volume (Set.Icc (0 : Fin m → ℝ) 1 \ badApproxSetDelta A δ) = 0 := by
  have hvol_bad := volume_badApproxSetDelta_eq_one_of_summable_counterGamma hm hn A hy hsum hδ
  have hmeas_bad : MeasurableSet (badApproxSetDelta A δ) := by
    have hpsi_meas : MeasurableSet (psiApproximableSet A (badApproxWeight m n δ)) := by
      have heq : psiApproximableSet A (badApproxWeight m n δ) =
          Set.Icc (0 : Fin m → ℝ) 1 ∩
            ⋂ N : ℕ, ⋃ q ∈ {q : Fin n → ℤ | N ≤ natNormVec q},
              {b : Fin m → ℝ | distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b) <
                badApproxWeight m n δ ‖q‖} := by
        ext b
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, exists_prop]
        refine and_congr_right fun _ ↦ ⟨fun hinf N ↦ ?_, fun hall ↦ ?_⟩
        · let box : Finset (Fin n → ℤ) :=
            Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
          obtain ⟨q, hq_lt, hq_not_box⟩ := (hinf.sdiff (Finset.finite_toSet box)).nonempty
          refine ⟨q, ?_, hq_lt⟩
          by_contra hlt_N
          push Not at hlt_N
          apply hq_not_box
          simp only [box, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
          intro j
          rw [← abs_le]
          have hj : (q j).natAbs ≤ N :=
            (Finset.le_sup (f := fun i ↦ (q i).natAbs) (Finset.mem_univ j)).trans
              (Nat.le_of_lt hlt_N)
          rw [← Int.natCast_natAbs]
          exact Int.ofNat_le.mpr hj
        · by_contra hfin
          rw [Set.not_infinite] at hfin
          let R : ℕ := hfin.toFinset.sup natNormVec + 1
          obtain ⟨q, hqR, hq_lt⟩ := hall R
          have hmem : q ∈ hfin.toFinset := hfin.mem_toFinset.mpr hq_lt
          have hle : natNormVec q ≤ hfin.toFinset.sup natNormVec := Finset.le_sup hmem
          omega
      rw [heq]
      refine isClosed_Icc.measurableSet.inter (MeasurableSet.iInter fun N ↦ ?_)
      refine MeasurableSet.biUnion (Set.to_countable _) fun q _ ↦ ?_
      have hcont : Continuous (fun b : Fin m → ℝ ↦
          distIntVec (A *ᵥ (fun j ↦ (q j : ℝ)) - b)) := by
        simp only [distIntVec_def]
        exact continuous_norm.comp (continuous_pi fun i ↦
          (AddCircle.continuous_mk' 1).comp (continuous_const.sub (continuous_apply i)))
      exact (isOpen_lt hcont continuous_const).measurableSet
    exact isClosed_Icc.measurableSet.diff hpsi_meas
  have hdiff_add := MeasureTheory.measure_sdiff_add_inter
    (μ := (volume : Measure (Fin m → ℝ))) (Set.Icc (0 : Fin m → ℝ) 1) hmeas_bad
  have hsub_Icc : badApproxSetDelta A δ ⊆ Set.Icc (0 : Fin m → ℝ) 1 := fun _ hb ↦ hb.1
  rw [inter_eq_right.mpr hsub_Icc, hvol_bad, Real.volume_Icc_pi] at hdiff_add
  simp only [Pi.one_apply, Pi.zero_apply, sub_zero, ENNReal.ofReal_one,
    Finset.prod_const_one] at hdiff_add
  have hsub1 := ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top hdiff_add.symm
  simpa using hsub1.symm

/-- If `\sum_{k \ge 1} \gamma_k < \infty`, then `Y_{k+1}^{m/n} M_k \to 0` as `k \to \infty`, and
hence `{}^t A` is singular. -/
theorem isSingularMatrix_transpose_of_summable_counterGamma {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    {y : ℕ → Fin m → ℤ} (hy : IsBestApproxSeq A.transpose y)
    (hsum : Summable (counterGamma A.transpose y)) :
    IsSingularMatrix A.transpose := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmn_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by positivity
  set p : ℝ := (n : ℝ) / ((m : ℝ) + (n : ℝ))
  have hp_pos : 0 < p := div_pos hn_pos hmn_pos
  set M : ℕ → ℝ := fun k ↦ distIntVec (A.transpose *ᵥ (fun i ↦ (y k i : ℝ)))
  have hprod_tendsto :
      Tendsto (fun k : ℕ ↦ ‖y (k + 1)‖ ^ ((m : ℝ) / (n : ℝ)) * M k) atTop (nhds 0) := by
    have hpow_tendsto :
        Tendsto (fun k : ℕ ↦ (counterGamma A.transpose y k) ^ p⁻¹) atTop (nhds ((0 : ℝ) ^ p⁻¹)) :=
      (Real.continuous_rpow_const (inv_nonneg.mpr hp_pos.le)).tendsto 0 |>.comp
        hsum.tendsto_atTop_zero
    rw [Real.zero_rpow (inv_ne_zero hp_pos.ne')] at hpow_tendsto
    refine squeeze_zero' (Eventually.of_forall fun k ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (distIntVec_nonneg _)) ?_ hpow_tendsto
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hnonneg : 0 ≤ ‖y (k + 1)‖ ^ ((m : ℝ) / (n : ℝ)) * M k :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (distIntVec_nonneg _)
    have hle : (‖y (k + 1)‖ ^ ((m : ℝ) / (n : ℝ)) * M k) ^ p ≤ counterGamma A.transpose y k := by
      rw [counterGamma_of_ne_zero A.transpose y (by omega)]
      exact le_max_right (α := ℝ) _ _
    calc
      ‖y (k + 1)‖ ^ ((m : ℝ) / (n : ℝ)) * M k =
          ((‖y (k + 1)‖ ^ ((m : ℝ) / (n : ℝ)) * M k) ^ p) ^ p⁻¹ :=
        (Real.rpow_rpow_inv hnonneg hp_pos.ne').symm
      _ ≤ (counterGamma A.transpose y k) ^ p⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg hnonneg p) hle (inv_nonneg.mpr hp_pos.le)
  have hY_tendsto : Tendsto (fun k : ℕ ↦ ‖y k‖) atTop atTop := tendsto_norm_of_isBestApproxSeq hy
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := (hprod_tendsto.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  refine ⟨max ‖y (K₀ + 1)‖ 1, fun X hX hX1 ↦ ?_⟩
  have hex_k : ∃ k : ℕ, K₀ + 1 ≤ k ∧ X ≤ ‖y k‖ := by
    obtain ⟨k, hk⟩ := ((hY_tendsto.eventually (eventually_ge_atTop X)).and
      (eventually_ge_atTop (K₀ + 1))).exists
    exact ⟨k, hk.2, hk.1⟩
  let k' : ℕ := Nat.find hex_k
  have hk'_spec : K₀ + 1 ≤ k' ∧ X ≤ ‖y k'‖ := Nat.find_spec hex_k
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k' ≠ 0)
  rw [Nat.succ_eq_add_one] at hk_eq
  have hk_ge_K₀ : K₀ ≤ k := by omega
  have hYk_lt_X : ‖y k‖ < X := by
    rcases eq_or_lt_of_le hk'_spec.1 with hk'_eq | hk'_gt
    · have hk_eq' : k = K₀ := Nat.succ.inj (hk_eq.symm.trans hk'_eq.symm)
      subst hk_eq'
      exact (hy.2.1 (Nat.lt_succ_self k)).trans_le ((le_max_left _ _).trans hX)
    · have hnot := Nat.find_min hex_k (show k < k' by omega)
      push Not at hnot
      exact hnot (by omega)
  have hX_le_Yk1 : X ≤ ‖y (k + 1)‖ := hk_eq ▸ hk'_spec.2
  refine ⟨y k, hy.1 k, hYk_lt_X, ?_⟩
  have hYk1_pos : 0 < ‖y (k + 1)‖ := (zero_lt_one.trans_le hX1).trans_le hX_le_Yk1
  have hMk_le : M k ≤ (ε / 2) * ‖y (k + 1)‖ ^ (-(m : ℝ) / (n : ℝ)) := by
    have hprod_lt : ‖y (k + 1)‖ ^ ((m : ℝ) / (n : ℝ)) * M k < ε / 2 := hK₀ k hk_ge_K₀
    have hneg_pos : 0 < ‖y (k + 1)‖ ^ (-(m : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hYk1_pos _
    have hmul := mul_lt_mul_of_pos_right hprod_lt hneg_pos
    have hexp0 : ‖y (k + 1)‖ ^ ((m : ℝ) / (n : ℝ)) * ‖y (k + 1)‖ ^ (-(m : ℝ) / (n : ℝ)) = 1 := by
      rw [← Real.rpow_add hYk1_pos]
      have he0 : (m : ℝ) / (n : ℝ) + -(m : ℝ) / (n : ℝ) = 0 := by ring
      rw [he0, Real.rpow_zero]
    calc
      M k = (‖y (k + 1)‖ ^ ((m : ℝ) / (n : ℝ)) * M k) * ‖y (k + 1)‖ ^ (-(m : ℝ) / (n : ℝ)) := by
        rw [mul_comm (‖y (k + 1)‖ ^ ((m : ℝ) / (n : ℝ))), mul_assoc, hexp0, mul_one]
      _ ≤ (ε / 2) * ‖y (k + 1)‖ ^ (-(m : ℝ) / (n : ℝ)) := hmul.le
  have hrpow_cmp : ‖y (k + 1)‖ ^ (-(m : ℝ) / (n : ℝ)) ≤ X ^ (-(m : ℝ) / (n : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hX1) hX_le_Yk1
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm_pos.le) hn_pos.le)
  calc
    distIntVec (A.transpose *ᵥ (fun i ↦ (y k i : ℝ))) = M k := rfl
    _ ≤ (ε / 2) * ‖y (k + 1)‖ ^ (-(m : ℝ) / (n : ℝ)) := hMk_le
    _ ≤ (ε / 2) * X ^ (-(m : ℝ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hrpow_cmp (half_pos hε).le
    _ < ε * X ^ (-(m : ℝ) / (n : ℝ)) :=
      mul_lt_mul_of_pos_right (half_lt_self hε)
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hX1) _)

private lemma abs_sub_lt_of_coordBox_eq {x z Y : ℝ}
    (hx : |x| < 2 * Y) (hz : |z| < 2 * Y)
    (h : (if x < -Y then (0 : Fin 4) else if x < 0 then 1 else if x < Y then 2 else 3) =
         (if z < -Y then 0 else if z < 0 then 1 else if z < Y then 2 else 3)) :
    |z - x| < Y := by
  rw [abs_lt] at hx hz ⊢
  by_cases hx1 : x < -Y
  · have hz1 : z < -Y := by
      simp only [hx1, ↓reduceIte] at h
      split_ifs at h with hz1 <;> first | exact hz1 | exact absurd h (by decide)
    exact ⟨by linarith, by linarith⟩
  · simp only [hx1, ↓reduceIte] at h
    by_cases hx2 : x < 0
    · have hz2 : ¬(z < -Y) ∧ z < 0 := by
        split_ifs at h with hz1 hz2 <;>
          first | exact ⟨hz1, hz2⟩ | exact absurd h (by decide)
      exact ⟨by linarith, by linarith⟩
    · simp only [hx2, ↓reduceIte] at h
      by_cases hx3 : x < Y
      · have hz3 : ¬(z < 0) ∧ z < Y := by
          split_ifs at h with hz1 hz2 hz3 <;>
            first | exact ⟨hz2, hz3⟩ | exact absurd h (by decide)
        exact ⟨by linarith, by linarith⟩
      · simp only [hx3, ↓reduceIte] at h
        have hz4 : ¬(z < Y) := by
          split_ifs at h with hz1 hz2 hz3 <;>
            first | exact hz3 | exact absurd h (by decide)
        exact ⟨by linarith, by linarith⟩

private lemma abs_sub_lt_of_same_sign {u v M : ℝ}
    (hu : |u| ≤ M) (hv : |v| < M)
    (hsign : (if 0 < u then (0 : Fin 3) else if u < 0 then 1 else 2) =
             (if 0 < v then 0 else if v < 0 then 1 else 2)) :
    |v - u| < M := by
  rw [abs_le] at hu
  rw [abs_lt] at hv ⊢
  by_cases hu_pos : 0 < u
  · have hv_pos : 0 < v := by
      simp only [hu_pos, ↓reduceIte] at hsign
      split_ifs at hsign with hv1 hv2
      · exact hv1
      · exact absurd hsign (by decide)
      · exact absurd hsign (by decide)
    exact ⟨by linarith [hu.1, hu.2, hv.1, hv.2], by linarith [hu.1, hu.2, hv.1, hv.2]⟩
  · simp only [hu_pos, ↓reduceIte] at hsign
    by_cases hu_neg : u < 0
    · have hv_neg : v < 0 := by
        simp only [hu_neg, ↓reduceIte] at hsign
        split_ifs at hsign with hv1 hv2
        · exact absurd hsign (by decide)
        · exact hv2
        · exact absurd hsign (by decide)
      exact ⟨by linarith [hu.1, hu.2, hv.1, hv.2], by linarith [hu.1, hu.2, hv.1, hv.2]⟩
    · have hu0 : u = 0 := by linarith
      simp only [hu_neg, ↓reduceIte] at hsign
      have hv0 : v = 0 := by
        split_ifs at hsign with hv1 hv2
        · exact absurd hsign (by decide)
        · exact absurd hsign (by decide)
        · linarith
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

private lemma geometric_growth_of_isBestApproxSeq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {y : ℕ → Fin m → ℤ}
    (hy : IsBestApproxSeq A.transpose y) :
    ∃ (K₁ : ℕ) (S : ℕ), 1 ≤ S ∧ ∀ t : ℕ, (2 : ℝ) ^ t * ‖y K₁‖ ≤ ‖y (K₁ + t * S)‖ := by
  let S : ℕ := 4 ^ m * 3 ^ n
  have hS_pos : 1 ≤ S := Nat.mul_pos (Nat.one_le_pow m 4 (by omega))
    (Nat.one_le_pow n 3 (by omega))
  have hdouble : ∀ k : ℕ, 2 * ‖y k‖ ≤ ‖y (k + S)‖ := by
    intro k
    by_contra hlt
    push Not at hlt
    set Yk : ℝ := ‖y k‖
    set Mk : ℝ := distIntVec (A.transpose *ᵥ (fun i ↦ (y k i : ℝ)))
    let rem : ℕ → Fin n → ℝ := fun t j ↦
      (A.transpose *ᵥ (fun i ↦ (y t i : ℝ))) j -
        (round ((A.transpose *ᵥ (fun i ↦ (y t i : ℝ))) j) : ℝ)
    let color : Fin (S + 1) → (Fin m → Fin 4) × (Fin n → Fin 3) := fun r ↦
      (fun i ↦ if (y (k + r.1) i : ℝ) < -Yk then 0
        else if (y (k + r.1) i : ℝ) < 0 then 1
        else if (y (k + r.1) i : ℝ) < Yk then 2 else 3,
       fun j ↦ if 0 < rem (k + r.1) j then 0 else if rem (k + r.1) j < 0 then 1 else 2)
    have hcard : Fintype.card ((Fin m → Fin 4) × (Fin n → Fin 3)) < Fintype.card (Fin (S + 1)) := by
      simp [S, Fintype.card_fin]
    obtain ⟨r₁, r₂, hr_ne, hcol_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt color hcard
    have hr12 : r₁.1 ≠ r₂.1 := Fin.val_ne_of_ne hr_ne
    obtain ⟨a, b, hab_lt, ha_ge, hb_le, hcol_ab⟩ :
        ∃ a b : ℕ, a < b ∧ k ≤ a ∧ b ≤ k + S ∧
          (∀ i : Fin m,
            (if (y a i : ℝ) < -Yk then (0 : Fin 4)
              else if (y a i : ℝ) < 0 then 1
              else if (y a i : ℝ) < Yk then 2 else 3) =
            (if (y b i : ℝ) < -Yk then 0
              else if (y b i : ℝ) < 0 then 1
              else if (y b i : ℝ) < Yk then 2 else 3)) ∧
          (∀ j : Fin n,
            (if 0 < rem a j then (0 : Fin 3) else if rem a j < 0 then 1 else 2) =
            (if 0 < rem b j then 0 else if rem b j < 0 then 1 else 2)) := by
      rcases lt_or_gt_of_ne hr12 with h12 | h21
      · refine ⟨k + r₁.1, k + r₂.1, by omega, by omega, by omega, ?_, ?_⟩
        · intro i; exact congr_fun (congrArg Prod.fst hcol_eq) i
        · intro j; exact congr_fun (congrArg Prod.snd hcol_eq) j
      · refine ⟨k + r₂.1, k + r₁.1, by omega, by omega, by omega, ?_, ?_⟩
        · intro i; exact congr_fun (congrArg Prod.fst hcol_eq.symm) i
        · intro j; exact congr_fun (congrArg Prod.snd hcol_eq.symm) j
    let z : Fin m → ℤ := fun i ↦ y b i - y a i
    have hz_ne : z ≠ 0 := by
      intro hz0
      have hyab : y a = y b := by
        ext i
        have h0 := congr_fun hz0 i
        dsimp only [z, Pi.zero_apply] at h0
        omega
      exact ne_of_lt (hy.2.1 hab_lt) (congrArg norm hyab)
    have hz_norm_lt : ‖z‖ < ‖y (k + 1)‖ := by
      have hYk_pos : 0 < Yk := norm_pos_iff.mpr (hy.1 k)
      have hz_lt_Yk : ‖z‖ < Yk := by
        rw [pi_norm_lt_iff hYk_pos]
        intro i
        have hb_norm_lt : ‖y b‖ < 2 * Yk := (hy.2.1.monotone hb_le).trans_lt hlt
        have ha_lt : |(y a i : ℝ)| < 2 * Yk := by
          have h1 : |(y a i : ℝ)| ≤ ‖y a‖ := by
            simpa [Int.norm_eq_abs] using norm_le_pi_norm (y a) i
          exact h1.trans_lt ((hy.2.1 hab_lt).trans hb_norm_lt)
        have hb_lt : |(y b i : ℝ)| < 2 * Yk := by
          have h1 : |(y b i : ℝ)| ≤ ‖y b‖ := by
            simpa [Int.norm_eq_abs] using norm_le_pi_norm (y b) i
          exact h1.trans_lt hb_norm_lt
        have hcast : (z i : ℝ) = (y b i : ℝ) - (y a i : ℝ) := by simp [z]
        rw [Int.norm_eq_abs, hcast]
        exact abs_sub_lt_of_coordBox_eq ha_lt hb_lt (hcol_ab.1 i)
      exact hz_lt_Yk.trans (hy.2.1 (Nat.lt_succ_self k))
    have hrem_norm : ∀ t : ℕ, ∀ j : Fin n,
        |rem t j| ≤ distIntVec (A.transpose *ᵥ (fun i ↦ (y t i : ℝ))) := by
      intro t j
      dsimp only [rem]
      rw [← UnitAddCircle.norm_eq]
      exact norm_le_pi_norm (torusProj (A.transpose *ᵥ (fun i ↦ (y t i : ℝ)))) j
    have hdist_z_lt : distIntVec (A.transpose *ᵥ (fun i ↦ (z i : ℝ))) < Mk := by
      rw [distIntVec_lt_iff (lt_of_le_of_lt (distIntVec_nonneg _) (hy.2.2.1 (Nat.lt_succ_self k)))]
      intro j
      set r_diff : ℤ := round ((A.transpose *ᵥ (fun i ↦ (y b i : ℝ))) j) -
        round ((A.transpose *ᵥ (fun i ↦ (y a i : ℝ))) j)
      have hround_le := round_le ((A.transpose *ᵥ (fun i ↦ (z i : ℝ))) j) r_diff
      rw [UnitAddCircle.norm_eq]
      have hdiff_eq : (A.transpose *ᵥ (fun i ↦ (z i : ℝ))) j - (r_diff : ℝ) =
          rem b j - rem a j := by
        simp only [z, r_diff, rem, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Int.cast_sub,
          mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hdiff_eq] at hround_le
      have hrema : |rem a j| ≤ Mk :=
        (hrem_norm a j).trans (hy.2.2.1.antitone ha_ge)
      have hremb : |rem b j| < Mk :=
        (hrem_norm b j).trans_lt ((hy.2.2.1 hab_lt).trans_le (hy.2.2.1.antitone ha_ge))
      exact hround_le.trans_lt (abs_sub_lt_of_same_sign hrema hremb (hcol_ab.2 j))
    exact not_le_of_gt hdist_z_lt (hy.2.2.2 k z hz_ne hz_norm_lt)
  refine ⟨0, S, hS_pos, fun t ↦ ?_⟩
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := hdouble (0 + t * S)
    have hidx : 0 + t * S + S = 0 + (t + 1) * S := by ring
    rw [hidx] at hstep
    calc
      (2 : ℝ) ^ (t + 1) * ‖y 0‖ = 2 * ((2 : ℝ) ^ t * ‖y 0‖) := by ring
      _ ≤ 2 * ‖y (0 + t * S)‖ := mul_le_mul_of_nonneg_left ih zero_le_two
      _ ≤ ‖y (0 + (t + 1) * S)‖ := hstep

private lemma summable_of_block_sum_le {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) {S : ℕ} (hS : 1 ≤ S)
    (hblock : Summable (fun q : ℕ ↦ ∑ j ∈ Finset.range S, f (q * S + j))) :
    Summable f := by
  have hS_pos : 0 < S := by omega
  refine summable_of_sum_range_le hf
    (c := ∑' q : ℕ, ∑ j ∈ Finset.range S, f (q * S + j)) fun N ↦ ?_
  let P : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range S
  let φ : ℕ × ℕ → ℕ := fun p ↦ p.1 * S + p.2
  have hinj : Set.InjOn φ P := by
    rintro ⟨q₁, j₁⟩ hp₁ ⟨q₂, j₂⟩ hp₂ heq
    simp only [P, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp₁ hp₂
    dsimp only [φ] at heq
    rw [mul_comm q₁ S, mul_comm q₂ S] at heq
    have hdiv := congrArg (· / S) heq
    rw [Nat.mul_add_div hS_pos, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt hp₁.2,
      Nat.div_eq_of_lt hp₂.2] at hdiv
    have hq_eq : q₁ = q₂ := by omega
    subst hq_eq
    have hj_eq : j₁ = j₂ := by omega
    exact Prod.ext rfl hj_eq
  have hsub_B : Finset.range N ⊆ P.image φ := by
    intro m0 hm0
    rw [Finset.mem_range] at hm0
    rw [Finset.mem_image]
    refine ⟨(m0 / S, m0 % S), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr (Nat.mod_lt m0 hS_pos)⟩, ?_⟩
    · exact Nat.lt_succ_of_le ((Nat.div_le_self m0 S).trans hm0.le)
    · dsimp only [φ]
      have hdm := Nat.mod_add_div m0 S
      linarith
  calc
    ∑ m0 ∈ Finset.range N, f m0 ≤ ∑ m0 ∈ P.image φ, f m0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_B (fun m0 _ _ ↦ hf m0)
    _ = ∑ q ∈ Finset.range (N + 1), ∑ j ∈ Finset.range S, f (q * S + j) := by
      rw [Finset.sum_image hinj, Finset.sum_product]
    _ ≤ ∑' q : ℕ, ∑ j ∈ Finset.range S, f (q * S + j) :=
      hblock.sum_le_tsum (Finset.range (N + 1)) fun q _ ↦
        Finset.sum_nonneg fun j _ ↦ hf _

private lemma summable_counterGamma_of_bestApprox_exp_lt_one {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    {y : ℕ → Fin m → ℤ} (hy : IsBestApproxSeq A.transpose y)
    (hexp : ∃ γ₀ > 0, ∀ᶠ k in Filter.atTop,
      ‖y (k + 1)‖ ^ ((m : ℝ) / (n : ℝ) + γ₀) *
        distIntVec (A.transpose *ᵥ (fun i ↦ (y k i : ℝ))) < 1) :
    Summable (counterGamma A.transpose y) := by
  obtain ⟨γ₀, hγ₀, hev⟩ := hexp
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmn_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by positivity
  set p : ℝ := (n : ℝ) / ((m : ℝ) + (n : ℝ))
  have hp_pos : 0 < p := div_pos hn_pos hmn_pos
  have hY_ge_one : ∀ k : ℕ, 1 ≤ ‖y k‖ := by
    intro k
    rw [norm_eq_natNormVec]
    have hne : natNormVec (y k) ≠ 0 := (natNormVec_eq_zero_iff (y k)).not.mpr (hy.1 k)
    exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hne)
  have hY_pos : ∀ k : ℕ, 0 < ‖y k‖ := fun k ↦ zero_lt_one.trans_le (hY_ge_one k)
  obtain ⟨K₀, hK₀⟩ := hev.exists_forall_of_atTop
  have hterm_le : ∀ k ≥ K₀,
      (‖y (k + 1)‖ ^ ((m : ℝ) / (n : ℝ)) *
        distIntVec (A.transpose *ᵥ (fun i ↦ (y k i : ℝ)))) ^ p ≤ ‖y (k + 1)‖ ^ (-γ₀ * p) := by
    intro k hk
    have hlt := hK₀ k hk
    have hneg_pos : 0 < ‖y (k + 1)‖ ^ (-γ₀) := Real.rpow_pos_of_pos (hY_pos (k + 1)) _
    have hmul := mul_lt_mul_of_pos_right hlt hneg_pos
    rw [one_mul] at hmul
    have heq : (‖y (k + 1)‖ ^ ((m : ℝ) / (n : ℝ) + γ₀) *
          distIntVec (A.transpose *ᵥ (fun i ↦ (y k i : ℝ)))) * ‖y (k + 1)‖ ^ (-γ₀) =
        ‖y (k + 1)‖ ^ ((m : ℝ) / (n : ℝ)) *
          distIntVec (A.transpose *ᵥ (fun i ↦ (y k i : ℝ))) := by
      rw [mul_comm (‖y (k + 1)‖ ^ ((m : ℝ) / (n : ℝ) + γ₀)), mul_assoc,
        ← Real.rpow_add (hY_pos (k + 1))]
      have he : (m : ℝ) / (n : ℝ) + γ₀ + -γ₀ = (m : ℝ) / (n : ℝ) := by ring
      rw [he, mul_comm]
    rw [heq] at hmul
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (hY_pos (k + 1)).le _) (distIntVec_nonneg _))
      hmul.le hp_pos.le
    rwa [← Real.rpow_mul (hY_pos (k + 1)).le] at hpow
  obtain ⟨K₁, S, hS_pos, hgeom⟩ := geometric_growth_of_isBestApproxSeq A hy
  let K : ℕ := max (max (K₀ + 1) K₁) 1
  have hγ_le_geom : ∀ k ≥ K,
      counterGamma A.transpose y k ≤
        ‖y K₁‖ ^ (-γ₀ * p) * ((2 : ℝ) ^ (-γ₀ * p)) ^ ((k - K₁) / S) := by
    intro k hk
    have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
    have hkK₀ : K₀ + 1 ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
    have hkK₁ : K₁ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
    have hγ_le_Y : counterGamma A.transpose y k ≤ ‖y k‖ ^ (-γ₀ * p) := by
      rw [counterGamma_of_ne_zero A.transpose y (by omega)]
      have hsub1 : k - 1 + 1 = k := Nat.sub_add_cancel hk1
      refine max_le ?_ ((hterm_le k (by omega)).trans ?_)
      · have h1 := hterm_le (k - 1) (by omega)
        rwa [hsub1] at h1
      · exact Real.rpow_le_rpow_of_nonpos (hY_pos k) (hy.2.1 (Nat.lt_succ_self k)).le (by nlinarith)
    set t : ℕ := (k - K₁) / S
    have ht_le : K₁ + t * S ≤ k := by
      have hdiv_mul : t * S ≤ k - K₁ := Nat.div_mul_le_self (k - K₁) S
      omega
    have hYt_le : (2 : ℝ) ^ t * ‖y K₁‖ ≤ ‖y k‖ :=
      (hgeom t).trans (hy.2.1.monotone ht_le)
    have h2t_pos : 0 < (2 : ℝ) ^ t * ‖y K₁‖ := mul_pos (by positivity) (hY_pos K₁)
    have hrpow_le : ‖y k‖ ^ (-γ₀ * p) ≤ ((2 : ℝ) ^ t * ‖y K₁‖) ^ (-γ₀ * p) :=
      Real.rpow_le_rpow_of_nonpos h2t_pos hYt_le (by nlinarith)
    refine hγ_le_Y.trans (hrpow_le.trans_eq ?_)
    rw [Real.mul_rpow (by positivity) (hY_pos K₁).le, ← Real.rpow_natCast (2 : ℝ) t,
      ← Real.rpow_mul zero_le_two, mul_comm (t : ℝ), Real.rpow_mul zero_le_two,
      Real.rpow_natCast, mul_comm]
  rw [← summable_nat_add_iff K]
  set r : ℝ := (2 : ℝ) ^ (-γ₀ * p)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)
  have hsum_blocks : Summable (fun q : ℕ ↦ (S : ℝ) * (‖y K₁‖ ^ (-γ₀ * p) * r ^ q)) :=
    ((summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _).mul_left _
  have hsum_grouped :
      Summable (fun q : ℕ ↦ ∑ j ∈ Finset.range S, counterGamma A.transpose y (q * S + j + K)) := by
    refine Summable.of_nonneg_of_le
      (fun q ↦ Finset.sum_nonneg fun j _ ↦ counterGamma_nonneg A.transpose y _)
      (fun q ↦ ?_) hsum_blocks
    calc
      ∑ j ∈ Finset.range S, counterGamma A.transpose y (q * S + j + K) ≤
          ∑ _j ∈ Finset.range S, ‖y K₁‖ ^ (-γ₀ * p) * r ^ q := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hk_ge : K ≤ q * S + j + K := by omega
        refine (hγ_le_geom (q * S + j + K) hk_ge).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hY_pos K₁).le _)
        have hq_le : q ≤ (q * S + j + K - K₁) / S := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < S)]
          have hKK₁ : K₁ ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans le_rfl)
          omega
        exact pow_le_pow_of_le_one hr_nonneg hr_lt_one.le hq_le
      _ = (S : ℝ) * (‖y K₁‖ ^ (-γ₀ * p) * r ^ q) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  exact summable_of_block_sum_le
    (fun m0 ↦ counterGamma_nonneg A.transpose y (m0 + K)) hS_pos hsum_grouped

/-- If `\hat{w}({}^t A) > m / n` and `y` is a sequence of best approximations for `{}^t A`,
then `\sum_{k \ge 1} \gamma_k < \infty`. -/
theorem summable_counterGamma_of_uniformHomogExponent_gt {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    {y : ℕ → Fin m → ℤ} (hy : IsBestApproxSeq A.transpose y)
    (hw : ENNReal.ofReal ((m : ℝ) / (n : ℝ)) < uniformHomogExponent A.transpose) :
    Summable (counterGamma A.transpose y) := by
  obtain ⟨w, ⟨w₀, rfl, X₀, hX₀⟩, hw_lt⟩ := lt_sSup_iff.mp hw
  have hw₀_gt : (m : ℝ) / (n : ℝ) < w₀ := by
    by_contra! hle
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hw_lt
  refine summable_counterGamma_of_bestApprox_exp_lt_one hm hn A hy
    ⟨w₀ - (m : ℝ) / (n : ℝ), sub_pos.mpr hw₀_gt, ?_⟩
  filter_upwards [((tendsto_norm_of_isBestApproxSeq hy).comp
    (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop (max X₀ 1))] with k hk
  obtain ⟨z, hz_ne, hz_dist, hz_norm⟩ :=
    hX₀ ‖y (k + 1)‖ ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk)
  have hM_lt : distIntVec (A.transpose *ᵥ (fun i ↦ (y k i : ℝ))) < ‖y (k + 1)‖ ^ (-w₀) :=
    (hy.2.2.2 k z hz_ne hz_norm).trans_lt hz_dist
  have hY_pos : 0 < ‖y (k + 1)‖ := zero_lt_one.trans_le ((le_max_right _ _).trans hk)
  rw [add_sub_cancel]
  calc
    ‖y (k + 1)‖ ^ w₀ * distIntVec (A.transpose *ᵥ (fun i ↦ (y k i : ℝ))) <
        ‖y (k + 1)‖ ^ w₀ * ‖y (k + 1)‖ ^ (-w₀) :=
      mul_lt_mul_of_pos_left hM_lt (Real.rpow_pos_of_pos hY_pos w₀)
    _ = 1 := by rw [← Real.rpow_add hY_pos, add_neg_cancel, Real.rpow_zero]

end

end Papers.arxiv_2306_00847
