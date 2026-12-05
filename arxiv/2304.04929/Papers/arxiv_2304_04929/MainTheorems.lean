module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, Dinh Tuan Huynh, Song-Yan
   Xie, "Universal Entire Curves in Projective Spaces with Slow Growth", arXiv:2304.04929,
   https://arxiv.org/abs/2304.04929, DOI: https://doi.org/10.1007/s12220-023-01368-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.ProjectiveCurve
public import PaperLib.Analysis.Nevanlinna.ShimizuAhlfors
public import Papers.arxiv_2304_04929.Defs
public import Papers.arxiv_2304_04929.GrowthEstimate
public import Papers.arxiv_2304_04929.Separation
public import Papers.arxiv_2304_04929.Universality

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Main Theorems: Universal Entire Curves with Slow Growth and Directional Hypercyclicity

This module formalizes Section 3.4 and the two main results of Chen–Huynh–Xie
(`arXiv:2304.04929`):

1. **Recursive center construction (`\eqref{algorithm}`, `a_k ∈ ((k + 1)! · ℤ₊) · e^{i ρ_k}`)**:
   given any admissible growth rate $\phi : (0, \infty) \to (0, \infty)$ (replaced by its
   monotone minorant $\hat{\phi}$) and any countable set of directions $E \subset \mathbb{R}$, we
   recursively construct centers $(a_k)_{k \in \mathbb{N}}$ satisfying all separation,
   origin-disc, and growth hypotheses of Lemmas 3.1–3.5 simultaneously.
2. **Theorem 1.3 (`exists_isUniversalCurve_hypercyclic_slowGrowth`)**: for
   every dimension $n \in \mathbb{N}$ (strictly generalizing $n \ge 1$), every admissible growth
   rate $\phi$, and every countable set $E \subset \mathbb{R}$ (strictly generalizing
   $E \subset [0, 2\pi)$), there exists an entire curve $h : \mathbb{C} \to \mathbb{CP}^n$ that
   is universal, satisfies $T(r, h) \le \phi(r) \log r$ for all $r \ge 1$, and is hypercyclic for
   the translation operator $T_a(f)(z) = f(z + a)$ for every nonzero $a \in \mathbb{C}$ of the
   form $a = r e^{i\theta}$ with $r > 0$ and $\theta \in E$.
3. **Theorem 1.2 (`exists_isUniversalCurve_shimizuAhlforsChar_le`)**:
   optimal answer to Dinh–Sibony's Question 1.1: for every $n \in \mathbb{N}$
   and every admissible growth rate $\phi$, there exists a universal entire curve $h$ with
   $T(r, h) \le \phi(r) \log r$ for all $r \ge 1$.
4. **Joint non-vacuity benchmark**: concrete instantiation of Theorem 1.3 on $n = 2$,
   $\phi(r) = r + 1$, and $E = \{0, 1\} \subset [0, 2\pi)$.

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), every theorem in this
module is proved directly from `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2304_04929.exists_isUniversalCurve_hypercyclic_slowGrowth`
* `Papers.arxiv_2304_04929.exists_isUniversalCurve_shimizuAhlforsChar_le`
* `Papers.arxiv_2304_04929.isAdmissibleGrowthRate_add_one`
* `Papers.arxiv_2304_04929.exists_isUniversalCurve_hypercyclic_slowGrowth_example`

## Source correspondence

* Section 3.4 (`universal-mero.tex`, lines 465–500): recursive construction of $(a_k)$ and proof
  of `\label{thm-main2}` (`exists_isUniversalCurve_hypercyclic_slowGrowth`).
* Section 1, Theorem 1.2 (`universal-mero.tex`, lines 79–84):
  `exists_isUniversalCurve_shimizuAhlforsChar_le`.
* Section 1, Theorem 1.3 (`universal-mero.tex`, lines 96–101):
  `exists_isUniversalCurve_hypercyclic_slowGrowth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_04929

open scoped Topology

/-! ### 1. Recursive Algorithm Sequence Construction -/

section AlgorithmSequence

private noncomputable def algoReqZero (R B : ℕ → ℝ) (ε₀ r₀ : ℝ) : ℝ :=
  max (max (R 0 / ε₀ + r₀ + 1) (3 * R 0 + max 3 (Real.exp 1))) (B 0 + R 0)

private noncomputable def algoReqSucc (R B : ℕ → ℝ) (ε₀ r₀ : ℝ) (k prevN : ℕ) : ℝ :=
  let prevNorm : ℝ := ((Nat.factorial (k + 1) * (prevN + 1) : ℕ) : ℝ)
  max (max (R (k + 1) / ε₀ + r₀ + 1) (3 * R (k + 1) + max 3 (Real.exp 1)))
    (max (B (k + 1) + R (k + 1))
      (prevNorm + R (k + 1) + R k +
        (∑ i ∈ Finset.range (k + 1), R i) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1 + 1)))

private noncomputable def algoMultSeq (R B : ℕ → ℝ) (ε₀ r₀ : ℝ) : ℕ → ℕ
  | 0 => Nat.ceil (max (algoReqZero R B ε₀ r₀) 0 / (Nat.factorial 1 : ℝ))
  | k + 1 =>
      let prevN : ℕ := algoMultSeq R B ε₀ r₀ k
      Nat.ceil (max (algoReqSucc R B ε₀ r₀ k prevN) 0 / (Nat.factorial (k + 2) : ℝ))

private lemma algoMultSeq_zero (R B : ℕ → ℝ) (ε₀ r₀ : ℝ) :
    algoMultSeq R B ε₀ r₀ 0 =
      Nat.ceil (max (algoReqZero R B ε₀ r₀) 0 / (Nat.factorial 1 : ℝ)) :=
  rfl

private lemma algoMultSeq_succ (R B : ℕ → ℝ) (ε₀ r₀ : ℝ) (k : ℕ) :
    algoMultSeq R B ε₀ r₀ (k + 1) =
      Nat.ceil (max (algoReqSucc R B ε₀ r₀ k (algoMultSeq R B ε₀ r₀ k)) 0 /
        (Nat.factorial (k + 2) : ℝ)) :=
  rfl

private lemma factorial_mul_ceil_gt (m : ℕ) (req : ℝ) :
    req < ((Nat.factorial m * (Nat.ceil (max req 0 / (Nat.factorial m : ℝ)) + 1) : ℕ) : ℝ) := by
  have hf_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hceil : max req 0 / (Nat.factorial m : ℝ) <
      (Nat.ceil (max req 0 / (Nat.factorial m : ℝ)) : ℝ) + 1 := by
    linarith [Nat.le_ceil (max req 0 / (Nat.factorial m : ℝ))]
  have hmul := mul_lt_mul_of_pos_left hceil hf_pos
  rw [mul_div_cancel₀ _ hf_pos.ne'] at hmul
  have hcast :
      ((Nat.factorial m * (Nat.ceil (max req 0 / (Nat.factorial m : ℝ)) + 1) : ℕ) : ℝ) =
        (Nat.factorial m : ℝ) *
          ((Nat.ceil (max req 0 / (Nat.factorial m : ℝ)) : ℝ) + 1) := by
    push_cast; ring
  rw [hcast]
  exact (le_max_left req 0).trans_lt hmul

private lemma factorial_mul_algoMultSeq_gt (R B : ℕ → ℝ) (ε₀ r₀ : ℝ) :
    (∀ k : ℕ,
      max (max (R k / ε₀ + r₀ + 1) (3 * R k + max 3 (Real.exp 1))) (B k + R k) <
        ((Nat.factorial (k + 1) * (algoMultSeq R B ε₀ r₀ k + 1) : ℕ) : ℝ)) ∧
    (∀ k : ℕ,
      ((Nat.factorial (k + 1) * (algoMultSeq R B ε₀ r₀ k + 1) : ℕ) : ℝ) + R (k + 1) + R k +
        (∑ i ∈ Finset.range (k + 1), R i) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1 + 1) <
        ((Nat.factorial (k + 2) * (algoMultSeq R B ε₀ r₀ (k + 1) + 1) : ℕ) : ℝ)) := by
  constructor
  · intro k
    cases k with
    | zero =>
      rw [algoMultSeq_zero]
      exact factorial_mul_ceil_gt 1 (algoReqZero R B ε₀ r₀)
    | succ k =>
      rw [algoMultSeq_succ]
      have h := factorial_mul_ceil_gt (k + 2)
        (algoReqSucc R B ε₀ r₀ k (algoMultSeq R B ε₀ r₀ k))
      have hleft :
          max (max (R (k + 1) / ε₀ + r₀ + 1) (3 * R (k + 1) + max 3 (Real.exp 1)))
            (B (k + 1) + R (k + 1)) ≤
          algoReqSucc R B ε₀ r₀ k (algoMultSeq R B ε₀ r₀ k) := by
        dsimp only [algoReqSucc]
        exact max_le (le_max_left _ _)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      exact hleft.trans_lt h
  · intro k
    rw [algoMultSeq_succ]
    have h := factorial_mul_ceil_gt (k + 2)
      (algoReqSucc R B ε₀ r₀ k (algoMultSeq R B ε₀ r₀ k))
    have hright :
        ((Nat.factorial (k + 1) * (algoMultSeq R B ε₀ r₀ k + 1) : ℕ) : ℝ) +
          R (k + 1) + R k +
          (∑ i ∈ Finset.range (k + 1), R i) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1 + 1) ≤
        algoReqSucc R B ε₀ r₀ k (algoMultSeq R B ε₀ r₀ k) := by
      dsimp only [algoReqSucc]
      exact (le_max_right _ _).trans (le_max_right _ _)
    exact hright.trans_lt h

end AlgorithmSequence

/-! ### 2. Main Theorems: Theorem 1.3 and Theorem 1.2 -/

section MainTheorems

/-- **Theorem 1.3**: for any $n \in \mathbb{N}$ (generalizing $n \ge 1$),
any admissible growth rate $\phi : (0, \infty) \to (0, \infty)$, and any countable set
$E \subset \mathbb{R}$ (generalizing $E \subset [0, 2\pi)$), there exists a universal entire
curve $h : \mathbb{C} \to \mathbb{CP}^n$ with $T(r, h) \le \phi(r) \log r$ for all $r \ge 1$
that is simultaneously hypercyclic for every translation operator $T_a$ with $a \ne 0$ of the form
$a = r e^{i\theta}$ ($r > 0$, $\theta \in E$). -/
theorem exists_isUniversalCurve_hypercyclic_slowGrowth (n : ℕ) {φ : ℝ → ℝ}
    (hφ : IsAdmissibleGrowthRate φ) {E : Set ℝ} (hE : E.Countable) :
    ∃ h : ValueDistribution.EntireCurve n,
      IsUniversalCurve h ∧
      (∀ r ≥ 1, ValueDistribution.shimizuAhlforsChar h r ≤ φ r * Real.log r) ∧
      (∀ a : ℂ, a ≠ 0 →
        (∃ θ ∈ E, ∃ r : ℝ, 0 < r ∧ a = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) →
        IsHypercyclicTranslation a h) := by
  let φ_hat : ℝ → ℝ := monotoneMinorant φ
  obtain ⟨hφ_hat, hφ_mono, hφ_le⟩ := hφ.monotoneMinorant
  have hφ_pos : ∀ r > 0, 0 < φ_hat r := fun _ hr ↦ hφ_hat.pos hr
  have hφ_tend : Filter.Tendsto φ_hat Filter.atTop Filter.atTop := hφ_hat.tendsto_atTop
  let P : ℕ → Fin (n + 1) → Polynomial ℂ := modelTupleEnum n E
  let ρ : ℕ → ℝ := modelAngleEnum n E
  let g : ℕ → Fin n → ℂ → ℂ := fun k ↦ polyModelTuple (P k)
  let δ : ℕ → ℝ := fun k ↦ canonDecayDelta (P k)
  let C : ℕ → ℝ := fun k ↦ canonDecayC (P k)
  let R : ℕ → ℝ := modelRadius δ C
  have hg : IsModelDecayBound g δ C :=
    isModelDecayBound_of_dominantTuples fun k ↦
      ((isRationalCurveTuple_def (P k)).mp (isRationalCurveTuple_modelTupleEnum n E k)).2
  have hR_pos : ∀ k : ℕ, 0 < R k := fun k ↦ modelRadius_pos (hg.delta_pos k) (hg.C_pos k)
  obtain ⟨r₁, hr₁⟩ :=
    (Filter.tendsto_atTop_atTop.mp hφ_tend) (Real.sqrt ((n : ℝ) + 1) + 1)
  let r₀ : ℝ := max (Real.exp 1) r₁ + 1
  have hr₀_exp : Real.exp 1 < r₀ := by
    dsimp [r₀]
    linarith [le_max_left (Real.exp 1) r₁]
  have hr₀_gt1 : 1 < r₀ := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hr₀_exp
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt1
  have hr₀ : ∀ r > r₀, Real.sqrt ((n : ℝ) + 1) < φ_hat r * Real.log r := fun r hr ↦ by
    have hr_ge : r₁ ≤ r := (le_max_right (Real.exp 1) r₁).trans (by dsimp [r₀] at hr; linarith)
    have hφr : Real.sqrt ((n : ℝ) + 1) + 1 ≤ φ_hat r := hr₁ r hr_ge
    have hexp : Real.exp 1 < r := hr₀_exp.trans hr
    have hlog1 : 1 < Real.log r := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp
    have hsqrt_nn : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
    nlinarith
  let ε₀ : ℝ := smallDiscEps φ_hat n r₀
  have hε₀_pos : 0 < ε₀ := smallDiscEps_pos (hφ_pos 1 zero_lt_one) n hr₀_pos
  have hε₀_le1 : ε₀ ≤ 1 := smallDiscEps_le_one φ_hat n r₀
  have hB_ex : ∀ k : ℕ, ∃ B : ℝ, ∀ r ≥ B,
      2 * ((∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i) + Real.sqrt ((n : ℝ) + 1)) + 1 ≤
        φ_hat r := fun k ↦
    (Filter.tendsto_atTop_atTop.mp hφ_tend) _
  choose B hB using hB_ex
  let N_seq : ℕ → ℕ := algoMultSeq R B ε₀ r₀
  let a : ℕ → ℂ := fun k ↦
    (((Nat.factorial (k + 1) * (N_seq k + 1) : ℕ) : ℝ) : ℂ) *
      Complex.exp ((ρ k : ℂ) * Complex.I)
  have ha_norm : ∀ k : ℕ, ‖a k‖ = ((Nat.factorial (k + 1) * (N_seq k + 1) : ℕ) : ℝ) := fun k ↦ by
    dsimp [a]
    rw [norm_mul, Complex.norm_natCast]
    simp
  obtain ⟨hbound_main, hbound_sep⟩ := factorial_mul_algoMultSeq_gt R B ε₀ r₀
  have horig : ∀ k : ℕ, R k / ε₀ + r₀ + 1 < ‖a k‖ := fun k ↦ by
    rw [ha_norm k]
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (hbound_main k)
  have hrad_gt1 : ∀ k : ℕ, R k + 1 < ‖a k‖ := fun k ↦ by
    have hdiv : R k ≤ R k / ε₀ :=
      (le_div_iff₀ hε₀_pos).mpr (mul_le_of_le_one_right (hR_pos k).le hε₀_le1)
    linarith [horig k]
  have ha_sep : IsWellSeparatedCenters (modelRadius δ C) a := by
    refine ⟨hR_pos, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hlt := hbound_sep m
    rw [← ha_norm m, ← ha_norm (m + 1)] at hlt
    change ‖a m‖ + modelRadius δ C (m + 1) + modelRadius δ C m +
        (∑ i ∈ Finset.range (m + 1), modelRadius δ C i) * ((m + 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ (m + 1 + 1) <
      ‖a (m + 1)‖ at hlt
    linarith
  have hgrowth_cond : ∀ k : ℕ,
      ((∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i) + Real.sqrt ((n : ℝ) + 1)) *
        (Real.log (‖a k‖ + R k) / Real.log (‖a k‖ - R k)) <
      φ_hat (‖a k‖ - R k) := fun k ↦ by
    have hm := hbound_main k
    rw [← ha_norm k] at hm
    have h1 : 3 * R k + max 3 (Real.exp 1) < ‖a k‖ :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hm
    have h2 : B k + R k < ‖a k‖ := (le_max_right _ _).trans_lt hm
    have hRk : 0 < R k := hR_pos k
    have hsub_gt3 : 3 < ‖a k‖ - R k := by linarith [le_max_left (3 : ℝ) (Real.exp 1)]
    have hsub_exp : Real.exp 1 < ‖a k‖ - R k := by
      linarith [le_max_right (3 : ℝ) (Real.exp 1)]
    have hsub_pos : 0 < ‖a k‖ - R k := by linarith
    have hlog_gt1 : 1 < Real.log (‖a k‖ - R k) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hsub_exp
    have hlog_pos : 0 < Real.log (‖a k‖ - R k) := zero_lt_one.trans hlog_gt1
    have hsum_pos : 0 < ‖a k‖ + R k := by linarith
    have hsum_lt_dbl : ‖a k‖ + R k < 2 * (‖a k‖ - R k) := by
      linarith [le_max_left (3 : ℝ) (Real.exp 1)]
    have hdbl_lt_sq : 2 * (‖a k‖ - R k) < (‖a k‖ - R k) ^ 2 := by
      rw [sq]
      exact mul_lt_mul_of_pos_right (by linarith) hsub_pos
    have hlog_lt : Real.log (‖a k‖ + R k) < 2 * Real.log (‖a k‖ - R k) := by
      have h := Real.log_lt_log hsum_pos (hsum_lt_dbl.trans hdbl_lt_sq)
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hratio_lt2 : Real.log (‖a k‖ + R k) / Real.log (‖a k‖ - R k) < 2 :=
      (div_lt_iff₀ hlog_pos).mpr hlog_lt
    let S_k : ℝ :=
      (∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i) + Real.sqrt ((n : ℝ) + 1)
    have hS_pos : 0 < S_k := by
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), modelPoleCount g δ C i :=
        Finset.sum_nonneg fun i _ ↦ modelPoleCount_nonneg g δ C i
      have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      dsimp [S_k]
      linarith
    have hprod_lt : S_k * (Real.log (‖a k‖ + R k) / Real.log (‖a k‖ - R k)) < 2 * S_k := by
      nlinarith
    have hφ_ge := hB k (‖a k‖ - R k) (by linarith)
    change 2 * S_k + 1 ≤ φ_hat (‖a k‖ - R k) at hφ_ge
    dsimp [S_k] at hprod_lt
    linarith
  have hgs : IsGrowthSeparated g δ C a φ_hat := ⟨ha_sep, hrad_gt1, hgrowth_cond⟩
  let h : ValueDistribution.EntireCurve n := patchedCurve hg hgs.1
  refine ⟨h, ?_, ?_, ?_⟩
  · refine isUniversalCurve_patchedCurve hg hgs.1 fun p hp_rat hp_cop k₀ ↦ ?_
    obtain ⟨θ₀, hθ₀⟩ := dirSet_nonempty E
    obtain ⟨k, hk, hkp, _⟩ :=
      exists_ge_modelTupleEnum_eq n hE hp_rat hp_cop hθ₀ k₀
    exact ⟨k, hk, by dsimp [g, P]; rw [hkp]⟩
  · intro r hr
    have hle := shimizuAhlforsChar_patchedCurve_le hφ_pos hφ_mono hr₀_exp hr₀ hg hgs horig hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr
    exact hle.trans (mul_le_mul_of_nonneg_right (hφ_le r hr_pos) hlog_nn)
  · have hhyp := isHypercyclicTranslation_patchedCurve E hg hgs.1 fun p hp_rat hp_cop θ hθ k₀ ↦ by
      obtain ⟨k, hk, hkp, hkρ⟩ :=
        exists_ge_modelTupleEnum_eq n hE hp_rat hp_cop (subset_dirSet E hθ) k₀
      refine ⟨k, hk, by dsimp [g, P]; rw [hkp], N_seq k, ?_⟩
      change (((Nat.factorial (k + 1) * (N_seq k + 1) : ℕ) : ℝ) : ℂ) *
          Complex.exp ((θ : ℂ) * Complex.I) =
        a k
      dsimp [a, ρ]
      rw [hkρ]
    rintro z _ ⟨θ, hθ, r, hr, rfl⟩
    exact hhyp θ hθ r hr

/-- **Theorem 1.2**: for any $n \in \mathbb{N}$ (generalizing $n \ge 1$) and
any admissible growth rate $\phi : (0, \infty) \to (0, \infty)$, there exists a universal entire
curve $h : \mathbb{C} \to \mathbb{CP}^n$ satisfying the slow-growth bound
$T(r, h) \le \phi(r) \log r$ for all $r \ge 1$. -/
theorem exists_isUniversalCurve_shimizuAhlforsChar_le (n : ℕ) {φ : ℝ → ℝ}
    (hφ : IsAdmissibleGrowthRate φ) :
    ∃ h : ValueDistribution.EntireCurve n,
      IsUniversalCurve h ∧
      (∀ r ≥ 1, ValueDistribution.shimizuAhlforsChar h r ≤ φ r * Real.log r) := by
  obtain ⟨h, huniv, hgrowth, _⟩ :=
    exists_isUniversalCurve_hypercyclic_slowGrowth n hφ Set.countable_empty
  exact ⟨h, huniv, hgrowth⟩

end MainTheorems

/-! ### 3. Joint Non-Vacuity Verification -/

section NonVacuity

/-- The growth function `r ↦ r + 1` is an admissible growth rate on `(0, ∞)`. -/
theorem isAdmissibleGrowthRate_add_one : IsAdmissibleGrowthRate (fun r : ℝ ↦ r + 1) := by
  rw [isAdmissibleGrowthRate_iff]
  refine ⟨fun r hr ↦ by linarith, (continuous_id.add continuous_const).continuousOn, ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro B
  exact ⟨B, fun r hr ↦ by linarith⟩

/-- Concrete joint witness verifying all hypotheses of Theorem 1.3 simultaneously on $n = 2$,
$\phi(r) = r + 1$, and $E = \{0, 1\} \subset [0, 2\pi)$. -/
theorem exists_isUniversalCurve_hypercyclic_slowGrowth_example :
    ({0, 1} : Set ℝ) ⊆ Set.Ico 0 (2 * Real.pi) ∧
      ∃ h : ValueDistribution.EntireCurve 2,
        IsUniversalCurve h ∧
        (∀ r ≥ 1, ValueDistribution.shimizuAhlforsChar h r ≤ (r + 1) * Real.log r) ∧
        IsHypercyclicTranslation (2 : ℂ) h ∧
        IsHypercyclicTranslation (Complex.exp Complex.I) h := by
  have hE_sub : ({0, 1} : Set ℝ) ⊆ Set.Ico 0 (2 * Real.pi) := by
    intro θ hθ
    rcases hθ with rfl | rfl
    · exact ⟨le_rfl, by linarith [Real.two_le_pi]⟩
    · exact ⟨zero_le_one, by linarith [Real.two_le_pi]⟩
  have hE_cnt : ({0, 1} : Set ℝ).Countable :=
    (Set.countable_singleton 1).insert 0
  obtain ⟨h, huniv, hgrowth, hhyp⟩ :=
    exists_isUniversalCurve_hypercyclic_slowGrowth 2 isAdmissibleGrowthRate_add_one hE_cnt
  refine ⟨hE_sub, h, huniv, hgrowth, ?_, ?_⟩
  · exact hhyp (2 : ℂ) (by norm_num) ⟨0, by simp, 2, by norm_num, by simp⟩
  · exact hhyp (Complex.exp Complex.I) (Complex.exp_ne_zero Complex.I)
      ⟨1, by simp, 1, zero_lt_one, by simp⟩

end NonVacuity

end Papers.arxiv_2304_04929
