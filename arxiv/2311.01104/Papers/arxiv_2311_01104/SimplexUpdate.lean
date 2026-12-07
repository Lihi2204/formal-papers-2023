module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiacai Liu, Wenye Li, Dachao Lin, Ke Wei,
   Zhihua Zhang, "On the Convergence of Projected Policy Gradient for Any Constant Step Sizes",
   arXiv:2311.01104 (v6), https://arxiv.org/abs/2311.01104v6. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Papers.arxiv_2311_01104.Basic

import PaperLib.Probability.ProbabilityMassFunction.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Probability Simplex Projection, Policy Gradient, Prototype Update, and Support Properties

Simplex projection lemmas, directional policy gradient differentiation, and policy-update mechanics
from Sections 1, 2.2, and 2.3 of `arXiv:2311.01104v6`, formulated on `Optimization.projSimplex` and
`PMF`:
- KKT water-filling characterization of `projSimplexPMF` (Lemma 2.6 / `\ref{proj}`);
- translation / shift invariance (Remark `\ref{proj_property_1}`);
- the gap property characterizing zeroed coordinates of `projSimplexPMF`
  (Lemma 2.7 / `\ref{proj_property_2}`);
- the policy gradient directional derivative (`1.Introduction.tex:50`), prototype policy update
  `\eqref{policy update of PPG and PQD}`, projected policy gradient (PPG, `\eqref{simplex PG}`,
  `\eqref{simplex_pg_proximal_view}`), and projected Q-ascent (PQA, `\eqref{projected Q-descent}`);
- support-set three-case trichotomy (Lemma 2.8 / `\ref{three cases of support set}`),
  step-size anti-monotonicity (Lemma 2.9 / `\ref{inclusion relationship of support set}`),
  advantage lower bound on the updated support (Lemma 2.10 /
  `\ref{lemma: advantage lower bound for support actions}`), and policy-improvement monotonicity
  `V^π ≤ V^{π^+}` and `Q^π ≤ Q^{π^+}`.

## Main declarations

- `Papers.arxiv_2311_01104.projSimplexPMF`,
  `Papers.arxiv_2311_01104.exists_projSimplexPMF_eq_max_add`,
  `Papers.arxiv_2311_01104.projSimplexPMF_add_const`,
  `Papers.arxiv_2311_01104.projSimplexPMF_eq_zero_on_iff_gap`: simplex projection API and
  Section 2.2 lemmas.
- `Papers.arxiv_2311_01104.mixPolicy`,
  `Papers.arxiv_2311_01104.hasDerivWithinAt_weightedVal_mixPolicy`,
  `Papers.arxiv_2311_01104.prototypeStep`, `Papers.arxiv_2311_01104.prototypeUpdate`,
  `Papers.arxiv_2311_01104.ppgStep`, `Papers.arxiv_2311_01104.ppgSeq`,
  `Papers.arxiv_2311_01104.pqaStep`, `Papers.arxiv_2311_01104.pqaSeq`: policy gradient
  directional derivative, prototype, PPG, and PQA updates and iteration sequences.
- `Papers.arxiv_2311_01104.supportSet`, `Papers.arxiv_2311_01104.nonPolicyOptProb`,
  `Papers.arxiv_2311_01104.supportSet_trichotomy`,
  `Papers.arxiv_2311_01104.supportSet_anti`,
  `Papers.arxiv_2311_01104.advantage_ge_max_sub_of_mem_supportSet`: Section 2.3 support lemmas.
- `Papers.arxiv_2311_01104.stateVal_le_stateVal_prototypeUpdate`,
  `Papers.arxiv_2311_01104.actionVal_le_actionVal_prototypeUpdate`: one-step monotonicity of state
  and action values.

## Source correspondence

Corresponds to `1.Introduction.tex`
(policy gradient formula at L50, `\eqref{simplex_pg_proximal_view}`, `\eqref{simplex PG}`,
`\eqref{projected Q-descent}`) and
`2.Preliminary.tex` (Lemmas `\ref{proj}`, `\ref{proj_property_2}`,
`\ref{three cases of support set}`, `\ref{inclusion relationship of support set}`,
`\ref{lemma: advantage lower bound for support actions}`, Remark `\ref{proj_property_1}`, and
`\eqref{policy update of PPG and PQD}`).

## Formalization Notes

None in Section 2.2 or Section 2.3 (in the proof of `\ref{inclusion relationship of support set}`,
the strict `> 0` inequality in the penultimate display is replaced by the sufficient `≥ 0`
inequality).
-/

public section
noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2311_01104

section SimplexProjection

variable {A : Type*}

/-- Embed a `PMF A` as a point in `EuclideanSpace ℝ A`. -/
def pmfToLp (p : PMF A) : EuclideanSpace ℝ A :=
  WithLp.toLp 2 (fun a ↦ (p a).toReal)

lemma pmfToLp_def (p : PMF A) :
    pmfToLp p = WithLp.toLp 2 (fun a ↦ (p a).toReal) := by rfl

@[simp, grind =]
lemma pmfToLp_apply (p : PMF A) (a : A) :
    pmfToLp p a = (p a).toReal := by rfl

lemma pmfToLp_mem_stdSimplex [Fintype A] (p : PMF A) :
    pmfToLp p ∈ Optimization.stdSimplex A :=
  Optimization.mem_stdSimplex_iff.mpr
    ⟨fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one p⟩

private lemma pmf_ext_of_toReal {p q : PMF A} (h : ∀ a : A, (p a).toReal = (q a).toReal) :
    p = q := by
  ext a
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p a) (PMF.apply_ne_top q a)).mp (h a)

variable [Fintype A] [Nonempty A]

/-- Euclidean projection of `v : A → ℝ` onto the probability simplex `Δ(A)` as a `PMF A`. -/
def projSimplexPMF (v : A → ℝ) : PMF A :=
  (ProbabilityTheory.isProbDist_iff.mpr
    ⟨Optimization.projSimplex_nonneg (WithLp.toLp 2 v),
      Optimization.sum_projSimplex (WithLp.toLp 2 v)⟩).toPMF

lemma projSimplexPMF_def (v : A → ℝ) :
    projSimplexPMF v =
      (ProbabilityTheory.isProbDist_iff.mpr
        ⟨Optimization.projSimplex_nonneg (WithLp.toLp 2 v),
          Optimization.sum_projSimplex (WithLp.toLp 2 v)⟩).toPMF := by rfl

@[simp, grind =]
lemma projSimplexPMF_toReal_apply (v : A → ℝ) (a : A) :
    (projSimplexPMF v a).toReal = Optimization.projSimplex (WithLp.toLp 2 v) a := by
  rw [projSimplexPMF_def, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]

lemma pmfToLp_projSimplexPMF (v : A → ℝ) :
    pmfToLp (projSimplexPMF v) = Optimization.projSimplex (WithLp.toLp 2 v) := by
  ext a
  simp only [pmfToLp_apply, projSimplexPMF_toReal_apply]

/-- Variational inequality characterization of `projSimplexPMF v`. -/
lemma projSimplexPMF_eq_iff {v : A → ℝ} {p : PMF A} :
    p = projSimplexPMF v ↔
      ∀ q : PMF A, ∑ a : A, (v a - (p a).toReal) * ((q a).toReal - (p a).toReal) ≤ 0 := by
  have hiff : p = projSimplexPMF v ↔
      pmfToLp p = Optimization.projSimplex (WithLp.toLp 2 v) := by
    constructor
    · intro h; subst h; exact pmfToLp_projSimplexPMF v
    · intro h
      refine pmf_ext_of_toReal fun a ↦ ?_
      rw [← pmfToLp_apply, h, ← projSimplexPMF_toReal_apply]
  rw [hiff, Optimization.eq_projSimplex_iff]
  constructor
  · intro ⟨_, hvi⟩ q
    have hle := hvi (pmfToLp q) (pmfToLp_mem_stdSimplex q)
    simpa only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      pmfToLp_apply, mul_comm] using hle
  · intro h
    refine ⟨pmfToLp_mem_stdSimplex p, fun y hy ↦ ?_⟩
    obtain ⟨hnn, hsum⟩ := Optimization.mem_stdSimplex_iff.mp hy
    let q : PMF A := (ProbabilityTheory.isProbDist_iff.mpr ⟨hnn, hsum⟩).toPMF
    have hq : ∀ a, (q a).toReal = y a := fun a ↦
      ProbabilityTheory.IsProbDist.toReal_toPMF_apply _ a
    have hle := h q
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      pmfToLp_apply]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_)) hle
    rw [hq a, mul_comm]

lemma projSimplexPMF_variational (v : A → ℝ) (q : PMF A) :
    ∑ a : A, (v a - (projSimplexPMF v a).toReal) *
        ((q a).toReal - (projSimplexPMF v a).toReal) ≤ 0 :=
  projSimplexPMF_eq_iff.mp rfl q

/-- Quadratic argmax characterization of `projSimplexPMF v`. -/
lemma projSimplexPMF_eq_iff_argmax {v : A → ℝ} {p : PMF A} :
    p = projSimplexPMF v ↔
      ∀ q : PMF A,
        ∑ a : A, v a * (q a).toReal - (1 / 2 : ℝ) * ∑ a : A, (q a).toReal ^ 2 ≤
          ∑ a : A, v a * (p a).toReal - (1 / 2 : ℝ) * ∑ a : A, (p a).toReal ^ 2 := by
  rw [projSimplexPMF_eq_iff]
  have hid : ∀ q : PMF A,
      (∑ a : A, v a * (p a).toReal - (1 / 2 : ℝ) * ∑ a : A, (p a).toReal ^ 2) -
        (∑ a : A, v a * (q a).toReal - (1 / 2 : ℝ) * ∑ a : A, (q a).toReal ^ 2) =
        (1 / 2 : ℝ) * ∑ a : A, ((q a).toReal - (p a).toReal) ^ 2 -
          ∑ a : A, (v a - (p a).toReal) * ((q a).toReal - (p a).toReal) := fun q ↦ by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  constructor
  · intro hvi q
    have hdiff := hid q
    have hsq : 0 ≤ (1 / 2 : ℝ) * ∑ a : A, ((q a).toReal - (p a).toReal) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith [hvi q]
  · intro hmax q
    by_contra hpos
    push Not at hpos
    set D : ℝ := ∑ a : A, (v a - (p a).toReal) * ((q a).toReal - (p a).toReal)
    set Q : ℝ := ∑ a : A, ((q a).toReal - (p a).toReal) ^ 2
    have hQnn : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hDpos : 0 < D := hpos
    by_cases hQ0 : Q = 0
    · have hall : ∀ a : A, (q a).toReal = (p a).toReal := fun a ↦ by
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hQ0 a
          (Finset.mem_univ a)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hterm)
      have hD0 : D = 0 := Finset.sum_eq_zero fun a _ ↦ by rw [hall a, sub_self, mul_zero]
      linarith
    · have hQpos : 0 < Q := lt_of_le_of_ne hQnn (Ne.symm hQ0)
      let t : ℝ := min (1 / 2 : ℝ) (D / Q)
      have ht_pos : 0 < t := lt_min (by positivity) (div_pos hDpos hQpos)
      have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hdist : ProbabilityTheory.IsProbDist
          (fun a ↦ (1 - t) * (p a).toReal + t * (q a).toReal) := by
        rw [ProbabilityTheory.isProbDist_iff]
        refine ⟨fun a ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr ht_le1) ENNReal.toReal_nonneg)
            (mul_nonneg ht_pos.le ENNReal.toReal_nonneg), ?_⟩
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one]
        ring
      let qt : PMF A := hdist.toPMF
      have hqt : ∀ a, (qt a).toReal = (p a).toReal + t * ((q a).toReal - (p a).toReal) :=
        fun a ↦ by
          rw [ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
          ring
      have hdiff_qt := hid qt
      have hsub_le : (∑ a : A, v a * (p a).toReal - (1 / 2 : ℝ) * ∑ a : A, (p a).toReal ^ 2) -
          (∑ a : A, v a * (qt a).toReal - (1 / 2 : ℝ) * ∑ a : A, (qt a).toReal ^ 2) ≥ 0 :=
        sub_nonneg.mpr (hmax qt)
      have hqt_D : ∑ a : A, (v a - (p a).toReal) * ((qt a).toReal - (p a).toReal) = t * D := by
        simp only [hqt, add_sub_cancel_left]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      have hqt_Q : ∑ a : A, ((qt a).toReal - (p a).toReal) ^ 2 = t ^ 2 * Q := by
        simp only [hqt, add_sub_cancel_left]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hqt_D, hqt_Q] at hdiff_qt
      have hle_DQ : t * Q ≤ D := by
        calc
          t * Q ≤ (D / Q) * Q := mul_le_mul_of_nonneg_right (min_le_right _ _) hQnn
          _ = D := div_mul_cancel₀ _ hQpos.ne'
      have hlt : t * D - (1 / 2 : ℝ) * (t ^ 2 * Q) > 0 := by
        have h1 : (1 / 2 : ℝ) * (t ^ 2 * Q) = (1 / 2 : ℝ) * t * (t * Q) := by ring
        nlinarith
      linarith

/-- KKT water-filling characterization of simplex projection:
`projSimplexPMF(v)_a = max 0 (v_a + λ)` for some `λ ∈ ℝ` with `∑ a, max 0 (v_a + λ) = 1`. -/
lemma exists_projSimplexPMF_eq_max_add (v : A → ℝ) :
    ∃ lam : ℝ, (∀ a : A, (projSimplexPMF v a).toReal = max 0 (v a + lam)) ∧
      ∑ a : A, (projSimplexPMF v a).toReal = 1 := by
  obtain ⟨lam₀, hmax, hsum⟩ := Optimization.exists_projSimplex_eq_max (WithLp.toLp 2 v)
  refine ⟨-lam₀, fun a ↦ ?_, ?_⟩
  · rw [projSimplexPMF_toReal_apply, hmax a]
    rfl
  · simp only [projSimplexPMF_toReal_apply, hsum]

/-- Uniqueness converse for KKT water-filling: any `p : PMF A` of the form
`p a = max 0 (v a + λ)` equals `projSimplexPMF v`. -/
lemma eq_projSimplexPMF_of_eq_max_add {v : A → ℝ} {p : PMF A} {lam : ℝ}
    (hp : ∀ a : A, (p a).toReal = max 0 (v a + lam)) :
    p = projSimplexPMF v := by
  have heq : pmfToLp p = Optimization.projSimplex (WithLp.toLp 2 v) := by
    refine Optimization.eq_projSimplex_of_eq_max (lam := -lam) (fun a ↦ ?_) ?_
    · rw [pmfToLp_apply, hp a]
      congr 1
      change v a + lam = v a - -lam
      ring
    · simp only [pmfToLp_apply, PMF.sum_toReal_eq_one]
  refine pmf_ext_of_toReal fun a ↦ ?_
  rw [← pmfToLp_apply, heq, ← projSimplexPMF_toReal_apply]

/-- Shift invariance `Proj_Δ(v + c • 1) = Proj_Δ(v)` of projection onto the probability simplex. -/
lemma projSimplexPMF_add_const (v : A → ℝ) (c : ℝ) :
    projSimplexPMF (fun a ↦ v a + c) = projSimplexPMF v := by
  obtain ⟨lam, hmax, _⟩ := exists_projSimplexPMF_eq_max_add v
  symm
  refine eq_projSimplexPMF_of_eq_max_add (lam := lam - c) fun a ↦ ?_
  rw [hmax a]
  ring_nf

lemma projSimplexPMF_pos_gt_zero {v : A → ℝ} {a a' : A}
    (ha : 0 < (projSimplexPMF v a).toReal) (ha' : (projSimplexPMF v a').toReal = 0) :
    v a' < v a := by
  obtain ⟨lam, hmax, _⟩ := exists_projSimplexPMF_eq_max_add v
  rw [hmax a] at ha
  rw [hmax a'] at ha'
  have h1 : 0 < v a + lam := by
    rcases le_total (v a + lam) 0 with h | h
    · rw [max_eq_left h] at ha; exact absurd ha (lt_irrefl _)
    · rwa [max_eq_right h] at ha
  have h2 : v a' + lam ≤ 0 := max_eq_left_iff.mp ha'
  linarith

/-- Single-coordinate zero characterization of projection onto the probability simplex. -/
lemma projSimplexPMF_toReal_eq_zero_iff_sum_max_ge_one (v : A → ℝ) (a' : A) :
    (projSimplexPMF v a').toReal = 0 ↔ 1 ≤ ∑ a : A, max 0 (v a - v a') := by
  obtain ⟨lam, hmax, hsum⟩ := exists_projSimplexPMF_eq_max_add v
  have h1 : (projSimplexPMF v a').toReal = 0 ↔ lam ≤ -v a' := by
    rw [hmax a', max_eq_left_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1]
  constructor
  · intro hlam
    calc
      (1 : ℝ) = ∑ a : A, (projSimplexPMF v a).toReal := hsum.symm
      _ = ∑ a : A, max 0 (v a + lam) := Finset.sum_congr rfl fun a _ ↦ hmax a
      _ ≤ ∑ a : A, max 0 (v a - v a') :=
            Finset.sum_le_sum fun a _ ↦ max_le_max_left 0 (by linarith)
  · intro hge
    by_contra hlt
    push Not at hlt
    have hpos_exists : ∃ a₀ : A, 0 < v a₀ + lam := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ a : A, (projSimplexPMF v a).toReal = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [hmax a, max_eq_left (hnone a)]
      linarith [hsum]
    obtain ⟨a₀, ha₀⟩ := hpos_exists
    have hlt_a₀ : max 0 (v a₀ - v a') < max 0 (v a₀ + lam) := by
      rw [max_eq_right ha₀.le, max_lt_iff]
      exact ⟨ha₀, by linarith⟩
    have hle_all : ∀ a ∈ (Finset.univ : Finset A), max 0 (v a - v a') ≤ max 0 (v a + lam) :=
      fun a _ ↦ max_le_max_left 0 (by linarith)
    have hsum_lt : ∑ a : A, max 0 (v a - v a') < ∑ a : A, max 0 (v a + lam) :=
      Finset.sum_lt_sum hle_all ⟨a₀, Finset.mem_univ a₀, hlt_a₀⟩
    have hsum_eq : ∑ a : A, max 0 (v a + lam) = 1 := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun a _ ↦ (hmax a).symm
    linarith

lemma projSimplexPMF_toReal_eq_zero_iff_sum_erase_ge_one [DecidableEq A] (v : A → ℝ) (a' : A) :
    (projSimplexPMF v a').toReal = 0 ↔
      1 ≤ ∑ a ∈ Finset.univ.erase a', max 0 (v a - v a') := by
  rw [projSimplexPMF_toReal_eq_zero_iff_sum_max_ge_one]
  have hsplit : ∑ a : A, max 0 (v a - v a') =
      max 0 (v a' - v a') + ∑ a ∈ Finset.univ.erase a', max 0 (v a - v a') :=
    (Finset.add_sum_erase Finset.univ (fun a ↦ max 0 (v a - v a')) (Finset.mem_univ a')).symm
  rw [hsplit, sub_self, max_self, zero_add]

/-- Gap property: for a partition `𝒜 = B ∪ C` into disjoint subsets `B` and `C` with `C`
nonempty, `projSimplexPMF v` vanishes on `C` iff `∑ a ∈ B, max 0 (v a - max_{a' ∈ C} v a') ≥ 1`. -/
lemma projSimplexPMF_eq_zero_on_iff_gap (v : A → ℝ) {B C : Finset A}
    (hdisj : Disjoint B C) (hcover : ∀ a : A, a ∈ B ∨ a ∈ C) (hC : C.Nonempty) :
    (∀ a' ∈ C, (projSimplexPMF v a').toReal = 0) ↔
      1 ≤ ∑ a ∈ B, max 0 (v a - C.sup' hC v) := by
  classical
  obtain ⟨aStar, haStar_mem, haStar_eq⟩ := Finset.exists_mem_eq_sup' hC v
  have hunion : B ∪ C = Finset.univ := Finset.eq_univ_iff_forall.mpr fun a ↦ by
    simpa only [Finset.mem_union] using hcover a
  have hsum_split : ∑ a : A, max 0 (v a - v aStar) = ∑ a ∈ B, max 0 (v a - C.sup' hC v) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hC0 : ∑ a ∈ C, max 0 (v a - v aStar) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hle : v a ≤ v aStar := by rw [← haStar_eq]; exact Finset.le_sup' v ha
      exact max_eq_left (sub_nonpos.mpr hle)
    rw [hC0, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [haStar_eq]
  constructor
  · intro hz
    have h0 := (projSimplexPMF_toReal_eq_zero_iff_sum_max_ge_one v aStar).mp (hz aStar haStar_mem)
    rwa [hsum_split] at h0
  · intro hge a' ha'
    rw [projSimplexPMF_toReal_eq_zero_iff_sum_max_ge_one]
    have hle : v a' ≤ v aStar := by rw [← haStar_eq]; exact Finset.le_sup' v ha'
    refine (hsum_split ▸ hge).trans ?_
    exact Finset.sum_le_sum fun a _ ↦ max_le_max_left 0 (by linarith)

end SimplexProjection

section PrototypePPGAndPQA

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)

/-- Single-state prototype policy update `π^+_s(η_s) = Proj_Δ(π_s + η_s A^π_s)`. -/
def prototypeStep (π : S → PMF A) (ηs : ℝ) (s : S) : PMF A :=
  projSimplexPMF fun a ↦ (π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a

lemma prototypeStep_def (π : S → PMF A) (ηs : ℝ) (s : S) :
    prototypeStep P r hγ₀ hγ₁ π ηs s =
      projSimplexPMF fun a ↦ (π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a := by rfl

lemma prototypeStep_eq_actionVal (π : S → PMF A) (ηs : ℝ) (s : S) :
    prototypeStep P r hγ₀ hγ₁ π ηs s =
      projSimplexPMF fun a ↦ (π s a).toReal + ηs * actionVal P r hγ₀ hγ₁ π s a := by
  rw [prototypeStep_def, ← projSimplexPMF_add_const _ (ηs * stateVal P r hγ₀ hγ₁ π s)]
  refine congrArg projSimplexPMF (funext fun a ↦ ?_)
  rw [advantage_apply]
  ring

lemma exists_prototypeStep_eq_max_add (π : S → PMF A) (ηs : ℝ) (s : S) :
    ∃ lam : ℝ,
      (∀ a : A, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal =
        max 0 ((π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a + lam)) ∧
      ∑ a : A, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal = 1 :=
  exists_projSimplexPMF_eq_max_add _

/-- Full-policy prototype update with state-dependent step size `η : S → ℝ`. -/
def prototypeUpdate (π : S → PMF A) (η : S → ℝ) (s : S) : PMF A :=
  prototypeStep P r hγ₀ hγ₁ π (η s) s

lemma prototypeUpdate_def (π : S → PMF A) (η : S → ℝ) (s : S) :
    prototypeUpdate P r hγ₀ hγ₁ π η s = prototypeStep P r hγ₀ hγ₁ π (η s) s := by rfl

/-- One step of Projected Policy Gradient (PPG):
`π^+_s = Proj_Δ(π_s + (η * d^π_μ(s) / (1 - γ)) * Q^π_s)`. -/
def ppgStep (μ : PMF S) (η : ℝ) (π : S → PMF A) (s : S) : PMF A :=
  prototypeStep P r hγ₀ hγ₁ π (η * stateVisitation P hγ₀ hγ₁ μ π s / (1 - γ)) s

lemma ppgStep_def (μ : PMF S) (η : ℝ) (π : S → PMF A) (s : S) :
    ppgStep P r hγ₀ hγ₁ μ η π s =
      prototypeStep P r hγ₀ hγ₁ π (η * stateVisitation P hγ₀ hγ₁ μ π s / (1 - γ)) s := by rfl

lemma ppgStep_eq_actionVal (μ : PMF S) (η : ℝ) (π : S → PMF A) (s : S) :
    ppgStep P r hγ₀ hγ₁ μ η π s =
      projSimplexPMF fun a ↦ (π s a).toReal +
        (η * stateVisitation P hγ₀ hγ₁ μ π s / (1 - γ)) * actionVal P r hγ₀ hγ₁ π s a := by
  rw [ppgStep_def, prototypeStep_eq_actionVal]

/-- Proximal policy-gradient argmax characterization of `ppgStep` in terms of the policy
gradient `(d^π_μ(s) / (1 - γ)) * Q^π(s, ·)`. -/
lemma ppgStep_eq_proximal_argmax (μ : PMF S) (η : ℝ) (π : S → PMF A) (s : S) :
    ∀ q : PMF A,
      η * ∑ a : A, (stateVisitation P hγ₀ hγ₁ μ π s / (1 - γ) *
          actionVal P r hγ₀ hγ₁ π s a) * ((q a).toReal - (π s a).toReal) -
        (1 / 2 : ℝ) * ∑ a : A, ((q a).toReal - (π s a).toReal) ^ 2 ≤
      η * ∑ a : A, (stateVisitation P hγ₀ hγ₁ μ π s / (1 - γ) *
          actionVal P r hγ₀ hγ₁ π s a) *
          ((ppgStep P r hγ₀ hγ₁ μ η π s a).toReal - (π s a).toReal) -
        (1 / 2 : ℝ) * ∑ a : A, ((ppgStep P r hγ₀ hγ₁ μ η π s a).toReal - (π s a).toReal) ^ 2 := by
  intro q
  have hvi := projSimplexPMF_variational
    (fun a ↦ (π s a).toReal +
      (η * stateVisitation P hγ₀ hγ₁ μ π s / (1 - γ)) * actionVal P r hγ₀ hγ₁ π s a) q
  rw [← ppgStep_eq_actionVal] at hvi
  set p := ppgStep P r hγ₀ hγ₁ μ η π s
  have h0 : 0 ≤ (1 / 2 : ℝ) * ∑ a : A, ((q a).toReal - (p a).toReal) ^ 2 -
      ∑ a : A, ((π s a).toReal +
        (η * stateVisitation P hγ₀ hγ₁ μ π s / (1 - γ)) * actionVal P r hγ₀ hγ₁ π s a -
        (p a).toReal) * ((q a).toReal - (p a).toReal) := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ a : A, ((q a).toReal - (p a).toReal) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hid :
      (1 / 2 : ℝ) * ∑ a : A, ((q a).toReal - (p a).toReal) ^ 2 -
        ∑ a : A, ((π s a).toReal +
          (η * stateVisitation P hγ₀ hγ₁ μ π s / (1 - γ)) * actionVal P r hγ₀ hγ₁ π s a -
          (p a).toReal) * ((q a).toReal - (p a).toReal) =
      (η * ∑ a : A, (stateVisitation P hγ₀ hγ₁ μ π s / (1 - γ) *
          actionVal P r hγ₀ hγ₁ π s a) * ((p a).toReal - (π s a).toReal) -
        (1 / 2 : ℝ) * ∑ a : A, ((p a).toReal - (π s a).toReal) ^ 2) -
      (η * ∑ a : A, (stateVisitation P hγ₀ hγ₁ μ π s / (1 - γ) *
          actionVal P r hγ₀ hγ₁ π s a) * ((q a).toReal - (π s a).toReal) -
        (1 / 2 : ℝ) * ∑ a : A, ((q a).toReal - (π s a).toReal) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  linarith

/-- Policy sequence generated by Projected Policy Gradient (PPG). -/
def ppgSeq (μ : PMF S) (η : ℕ → ℝ) (π₀ : S → PMF A) : ℕ → S → PMF A
  | 0 => π₀
  | k + 1 => ppgStep P r hγ₀ hγ₁ μ (η k) (ppgSeq μ η π₀ k)

lemma ppgSeq_zero (μ : PMF S) (η : ℕ → ℝ) (π₀ : S → PMF A) :
    ppgSeq P r hγ₀ hγ₁ μ η π₀ 0 = π₀ := by rfl

lemma ppgSeq_succ (μ : PMF S) (η : ℕ → ℝ) (π₀ : S → PMF A) (k : ℕ) :
    ppgSeq P r hγ₀ hγ₁ μ η π₀ (k + 1) =
      ppgStep P r hγ₀ hγ₁ μ (η k) (ppgSeq P r hγ₀ hγ₁ μ η π₀ k) := by rfl

/-- One step of Projected Q-Ascent (PQA): `π^+_s = Proj_Δ(π_s + η * Q^π_s)`. -/
def pqaStep (η : ℝ) (π : S → PMF A) (s : S) : PMF A :=
  prototypeStep P r hγ₀ hγ₁ π η s

lemma pqaStep_def (η : ℝ) (π : S → PMF A) (s : S) :
    pqaStep P r hγ₀ hγ₁ η π s = prototypeStep P r hγ₀ hγ₁ π η s := by rfl

lemma pqaStep_eq_actionVal (η : ℝ) (π : S → PMF A) (s : S) :
    pqaStep P r hγ₀ hγ₁ η π s =
      projSimplexPMF fun a ↦ (π s a).toReal + η * actionVal P r hγ₀ hγ₁ π s a := by
  rw [pqaStep_def, prototypeStep_eq_actionVal]

/-- Policy sequence generated by Projected Q-Ascent (PQA). -/
def pqaSeq (η : ℕ → ℝ) (π₀ : S → PMF A) : ℕ → S → PMF A
  | 0 => π₀
  | k + 1 => pqaStep P r hγ₀ hγ₁ (η k) (pqaSeq η π₀ k)

lemma pqaSeq_zero (η : ℕ → ℝ) (π₀ : S → PMF A) :
    pqaSeq P r hγ₀ hγ₁ η π₀ 0 = π₀ := by rfl

lemma pqaSeq_succ (η : ℕ → ℝ) (π₀ : S → PMF A) (k : ℕ) :
    pqaSeq P r hγ₀ hγ₁ η π₀ (k + 1) =
      pqaStep P r hγ₀ hγ₁ (η k) (pqaSeq P r hγ₀ hγ₁ η π₀ k) := by rfl

end PrototypePPGAndPQA

section SupportProperties

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)

/-- Probability mass `π_s(𝒜 \ 𝒜^π_s)` placed on actions outside the `π`-optimal action set. -/
def nonPolicyOptProb (π : S → PMF A) (s : S) : ℝ :=
  @Finset.sum A ℝ _ (@Finset.filter A (fun a ↦ a ∉ policyOptActions P r hγ₀ hγ₁ π s)
    (Classical.decPred _) Finset.univ) (fun a ↦ (π s a).toReal)

lemma nonPolicyOptProb_def (π : S → PMF A) (s : S) :
    nonPolicyOptProb P r hγ₀ hγ₁ π s =
      @Finset.sum A ℝ _ (@Finset.filter A (fun a ↦ a ∉ policyOptActions P r hγ₀ hγ₁ π s)
        (Classical.decPred _) Finset.univ) (fun a ↦ (π s a).toReal) := by rfl

lemma nonPolicyOptProb_eq_sum_sdiff [DecidableEq A] (π : S → PMF A) (s : S) :
    nonPolicyOptProb P r hγ₀ hγ₁ π s =
      ∑ a ∈ Finset.univ \ policyOptActions P r hγ₀ hγ₁ π s, (π s a).toReal := by
  rw [nonPolicyOptProb_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_sdiff]

lemma nonPolicyOptProb_nonneg (π : S → PMF A) (s : S) :
    0 ≤ nonPolicyOptProb P r hγ₀ hγ₁ π s := by
  classical
  rw [nonPolicyOptProb_eq_sum_sdiff]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

lemma nonPolicyOptProb_le_one (π : S → PMF A) (s : S) :
    nonPolicyOptProb P r hγ₀ hγ₁ π s ≤ 1 := by
  classical
  rw [nonPolicyOptProb_eq_sum_sdiff, ← PMF.sum_toReal_eq_one (π s)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    fun _ _ _ ↦ ENNReal.toReal_nonneg

lemma one_sub_nonPolicyOptProb_eq (π : S → PMF A) (s : S) :
    1 - nonPolicyOptProb P r hγ₀ hγ₁ π s =
      ∑ a ∈ policyOptActions P r hγ₀ hγ₁ π s, (π s a).toReal := by
  classical
  rw [nonPolicyOptProb_eq_sum_sdiff]
  have hsum : ∑ a ∈ policyOptActions P r hγ₀ hγ₁ π s, (π s a).toReal +
      ∑ a ∈ Finset.univ \ policyOptActions P r hγ₀ hγ₁ π s, (π s a).toReal = 1 := by
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ _), PMF.sum_toReal_eq_one]
  linarith

/-- Support set `ℬ_s(η_s) = {a ∈ 𝒜 | π^+_{s,a}(η_s) > 0}` of the prototype update. -/
def supportSet (π : S → PMF A) (ηs : ℝ) (s : S) : Finset A :=
  @Finset.filter A (fun a ↦ 0 < (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal)
    (Classical.decPred _) Finset.univ

lemma supportSet_def (π : S → PMF A) (ηs : ℝ) (s : S) :
    supportSet P r hγ₀ hγ₁ π ηs s =
      @Finset.filter A (fun a ↦ 0 < (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_supportSet_iff {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {π : S → PMF A} {ηs : ℝ} {s : S} {a : A} :
    a ∈ supportSet P r hγ₀ hγ₁ π ηs s ↔
      0 < (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal := by
  rw [supportSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ a, h⟩⟩

lemma not_mem_supportSet_iff {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {π : S → PMF A} {ηs : ℝ} {s : S} {a : A} :
    a ∉ supportSet P r hγ₀ hγ₁ π ηs s ↔
      (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal = 0 := by
  rw [mem_supportSet_iff]
  exact ⟨fun h ↦ le_antisymm (not_lt.mp h) ENNReal.toReal_nonneg, fun h ↦ by linarith⟩

lemma supportSet_nonempty (π : S → PMF A) (ηs : ℝ) (s : S) :
    (supportSet P r hγ₀ hγ₁ π ηs s).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h0 : ∀ a : A, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal = 0 := fun a ↦ by
    rw [← not_mem_supportSet_iff, h]
    exact Finset.notMem_empty a
  have hsum := PMF.sum_toReal_eq_one (prototypeStep P r hγ₀ hγ₁ π ηs s)
  simp [h0] at hsum

lemma sum_supportSet_toReal_eq_one (π : S → PMF A) (ηs : ℝ) (s : S) :
    ∑ a ∈ supportSet P r hγ₀ hγ₁ π ηs s, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal = 1 := by
  calc
    ∑ a ∈ supportSet P r hγ₀ hγ₁ π ηs s, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal
      = ∑ a : A, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal :=
          Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ not_mem_supportSet_iff.mp ha
    _ = 1 := PMF.sum_toReal_eq_one (prototypeStep P r hγ₀ hγ₁ π ηs s)

/-- If `supportSet` contains a `π`-suboptimal action for `η_s > 0`, then every `π`-optimal
action belongs to `supportSet`. -/
lemma policyOptActions_subset_supportSet_of_exists_not_mem {P : S → A → PMF S}
    {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {π : S → PMF A} {ηs : ℝ} {s : S} (hη : 0 < ηs)
    (hex : ∃ a' : A, a' ∈ supportSet P r hγ₀ hγ₁ π ηs s ∧
      a' ∉ policyOptActions P r hγ₀ hγ₁ π s) :
    policyOptActions P r hγ₀ hγ₁ π s ⊆ supportSet P r hγ₀ hγ₁ π ηs s := by
  classical
  obtain ⟨a', ha'_supp, ha'_not_opt⟩ := hex
  intro aHat haHat
  by_contra haHat_not
  rw [not_mem_supportSet_iff, prototypeStep_def,
    projSimplexPMF_toReal_eq_zero_iff_sum_max_ge_one] at haHat_not
  set v : A → ℝ := fun a ↦ (π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a
  set AHat : Finset A := Finset.univ.filter fun a ↦ v aHat ≤ v a
  have hpart : ∀ g : A → ℝ,
      ∑ a ∈ AHat, g a =
        ∑ a ∈ AHat ∩ policyOptActions P r hγ₀ hγ₁ π s, g a +
        ∑ a ∈ AHat \ policyOptActions P r hγ₀ hγ₁ π s, g a := fun g ↦ by
    have hu : AHat ∩ policyOptActions P r hγ₀ hγ₁ π s ∪
        AHat \ policyOptActions P r hγ₀ hγ₁ π s = AHat := by
      ext a
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hd : Disjoint (AHat ∩ policyOptActions P r hγ₀ hγ₁ π s)
        (AHat \ policyOptActions P r hγ₀ hγ₁ π s) :=
      disjoint_sdiff_self_right.mono_left Finset.inter_subset_right
    rw [← Finset.sum_union hd, hu]
  have hI_eq : ∑ a : A, max 0 (v a - v aHat) = ∑ a ∈ AHat, (v a - v aHat) := by
    rw [← Finset.sum_subset (Finset.subset_univ AHat)]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_filter] at ha
      exact max_eq_right (sub_nonneg.mpr ha.2)
    · intro a _ ha
      rw [Finset.mem_filter, not_and, not_le] at ha
      exact max_eq_left (sub_nonpos.mpr (ha (Finset.mem_univ a)).le)
  have hsplit : ∑ a ∈ AHat, (v a - v aHat) =
      ∑ a ∈ AHat ∩ policyOptActions P r hγ₀ hγ₁ π s, ((π s a).toReal - (π s aHat).toReal) +
      ∑ a ∈ AHat \ policyOptActions P r hγ₀ hγ₁ π s,
        ((π s a).toReal - (π s aHat).toReal +
          ηs * (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s aHat)) := by
    rw [hpart (fun a ↦ v a - v aHat)]
    congr 1
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hopt1 := mem_policyOptActions_iff.mp (Finset.mem_inter.mp ha).2
      have hopt2 := mem_policyOptActions_iff.mp haHat
      simp only [v, hopt1, hopt2]; ring
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [v]; ring
  have hI_lt_one : ∑ a : A, max 0 (v a - v aHat) < 1 := by
    rw [hI_eq, hsplit]
    by_cases hne : (AHat \ policyOptActions P r hγ₀ hγ₁ π s).Nonempty
    · have hlt : ∑ a ∈ AHat \ policyOptActions P r hγ₀ hγ₁ π s,
          ((π s a).toReal - (π s aHat).toReal +
            ηs * (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s aHat)) <
          ∑ a ∈ AHat \ policyOptActions P r hγ₀ hγ₁ π s, ((π s a).toReal - (π s aHat).toReal) := by
        refine Finset.sum_lt_sum (fun a ha ↦ ?_) ?_
        · have ha_not : a ∉ policyOptActions P r hγ₀ hγ₁ π s := (Finset.mem_sdiff.mp ha).2
          have hadv : advantage P r hγ₀ hγ₁ π s a < advantage P r hγ₀ hγ₁ π s aHat := by
            rw [mem_policyOptActions_iff.mp haHat]
            exact advantage_lt_sup'_of_not_mem ha_not
          have hneg : ηs * (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s aHat) < 0 :=
            mul_neg_of_pos_of_neg hη (sub_neg.mpr hadv)
          linarith
        · obtain ⟨b, hb⟩ := hne
          refine ⟨b, hb, ?_⟩
          have hb_not : b ∉ policyOptActions P r hγ₀ hγ₁ π s := (Finset.mem_sdiff.mp hb).2
          have hadv : advantage P r hγ₀ hγ₁ π s b < advantage P r hγ₀ hγ₁ π s aHat := by
            rw [mem_policyOptActions_iff.mp haHat]
            exact advantage_lt_sup'_of_not_mem hb_not
          have hneg : ηs * (advantage P r hγ₀ hγ₁ π s b - advantage P r hγ₀ hγ₁ π s aHat) < 0 :=
            mul_neg_of_pos_of_neg hη (sub_neg.mpr hadv)
          linarith
      have hsum_le : ∑ a ∈ AHat ∩ policyOptActions P r hγ₀ hγ₁ π s,
            ((π s a).toReal - (π s aHat).toReal) +
          ∑ a ∈ AHat \ policyOptActions P r hγ₀ hγ₁ π s,
            ((π s a).toReal - (π s aHat).toReal) ≤ 1 := by
        rw [← hpart (fun a ↦ (π s a).toReal - (π s aHat).toReal)]
        calc
          ∑ a ∈ AHat, ((π s a).toReal - (π s aHat).toReal)
            ≤ ∑ a ∈ AHat, (π s a).toReal :=
                Finset.sum_le_sum fun a _ ↦ sub_le_self _ ENNReal.toReal_nonneg
          _ ≤ ∑ a : A, (π s a).toReal :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun _ _ _ ↦ ENNReal.toReal_nonneg
          _ = 1 := PMF.sum_toReal_eq_one (π s)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty, add_zero]
      have hsub : AHat ∩ policyOptActions P r hγ₀ hγ₁ π s ⊆ policyOptActions P r hγ₀ hγ₁ π s :=
        Finset.inter_subset_right
      have hle_opt : ∑ a ∈ AHat ∩ policyOptActions P r hγ₀ hγ₁ π s,
          ((π s a).toReal - (π s aHat).toReal) ≤
          ∑ a ∈ policyOptActions P r hγ₀ hγ₁ π s, (π s a).toReal := by
        calc
          ∑ a ∈ AHat ∩ policyOptActions P r hγ₀ hγ₁ π s, ((π s a).toReal - (π s aHat).toReal)
            ≤ ∑ a ∈ AHat ∩ policyOptActions P r hγ₀ hγ₁ π s, (π s a).toReal :=
                Finset.sum_le_sum fun a _ ↦ sub_le_self _ ENNReal.toReal_nonneg
          _ ≤ ∑ a ∈ policyOptActions P r hγ₀ hγ₁ π s, (π s a).toReal :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
      have hopt_lt_one : ∑ a ∈ policyOptActions P r hγ₀ hγ₁ π s, (π s a).toReal < 1 := by
        have hle1 : ∑ a ∈ policyOptActions P r hγ₀ hγ₁ π s, (π s a).toReal ≤ 1 := by
          rw [← PMF.sum_toReal_eq_one (π s)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ ENNReal.toReal_nonneg
        refine lt_of_le_of_ne hle1 fun h1 ↦ ?_
        have hb0 : nonPolicyOptProb P r hγ₀ hγ₁ π s = 0 := by
          linarith [one_sub_nonPolicyOptProb_eq P r hγ₀ hγ₁ π s]
        rw [nonPolicyOptProb_eq_sum_sdiff] at hb0
        have ha'_0 : (π s a').toReal = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).mp hb0 a'
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a', ha'_not_opt⟩)
        have ha'_ge : 1 ≤ ∑ a : A, max 0 (v a - v a') := by
          have hadv_lt : advantage P r hγ₀ hγ₁ π s a' <
              Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π s b) :=
            advantage_lt_sup'_of_not_mem ha'_not_opt
          calc
            (1 : ℝ) = ∑ a ∈ policyOptActions P r hγ₀ hγ₁ π s, (π s a).toReal := h1.symm
            _ ≤ ∑ a ∈ policyOptActions P r hγ₀ hγ₁ π s, max 0 (v a - v a') := by
                  refine Finset.sum_le_sum fun a ha ↦ ?_
                  have ha_opt := mem_policyOptActions_iff.mp ha
                  have hpos : (π s a).toReal ≤ v a - v a' := by
                    simp only [v, ha'_0, zero_add, ha_opt]
                    nlinarith
                  exact hpos.trans (le_max_right _ _)
            _ ≤ ∑ a : A, max 0 (v a - v a') :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun _ _ _ ↦ le_max_left _ _
        rw [← projSimplexPMF_toReal_eq_zero_iff_sum_max_ge_one, ← prototypeStep_def,
          ← not_mem_supportSet_iff] at ha'_ge
        exact ha'_ge ha'_supp
      linarith
  linarith

/-- Support trichotomy for the prototype update: for any `η_s > 0`, `ℬ_s(η_s)` satisfies one of
`ℬ_s(η_s) ⊂ 𝒜^π_s`, `ℬ_s(η_s) = 𝒜^π_s`, or `ℬ_s(η_s) = 𝒜^π_s ∪ C` for a nonempty
`C ⊆ 𝒜 \ 𝒜^π_s`. -/
lemma supportSet_trichotomy {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} (π : S → PMF A) {ηs : ℝ} (hη : 0 < ηs) (s : S) :
    supportSet P r hγ₀ hγ₁ π ηs s ⊂ policyOptActions P r hγ₀ hγ₁ π s ∨
      supportSet P r hγ₀ hγ₁ π ηs s = policyOptActions P r hγ₀ hγ₁ π s ∨
      ∃ C : Finset A, (∀ a ∈ C, a ∉ policyOptActions P r hγ₀ hγ₁ π s) ∧ C.Nonempty ∧
        ∀ a : A, a ∈ supportSet P r hγ₀ hγ₁ π ηs s ↔
          a ∈ policyOptActions P r hγ₀ hγ₁ π s ∨ a ∈ C := by
  classical
  by_cases hsub : supportSet P r hγ₀ hγ₁ π ηs s ⊆ policyOptActions P r hγ₀ hγ₁ π s
  · rcases hsub.eq_or_ssubset with heq | hss
    · exact Or.inr (Or.inl heq)
    · exact Or.inl hss
  · rw [Finset.not_subset] at hsub
    obtain ⟨a', ha'_supp, ha'_not⟩ := hsub
    have hopt_sub : policyOptActions P r hγ₀ hγ₁ π s ⊆ supportSet P r hγ₀ hγ₁ π ηs s :=
      policyOptActions_subset_supportSet_of_exists_not_mem hη ⟨a', ha'_supp, ha'_not⟩
    refine Or.inr (Or.inr ⟨supportSet P r hγ₀ hγ₁ π ηs s \ policyOptActions P r hγ₀ hγ₁ π s,
      fun a ha ↦ (Finset.mem_sdiff.mp ha).2,
      ⟨a', Finset.mem_sdiff.mpr ⟨ha'_supp, ha'_not⟩⟩, fun a ↦ ?_⟩)
    rw [Finset.mem_sdiff]
    exact ⟨fun ha ↦ if ho : a ∈ policyOptActions P r hγ₀ hγ₁ π s
        then Or.inl ho else Or.inr ⟨ha, ho⟩,
      fun ha ↦ ha.elim (fun ho ↦ hopt_sub ho) (fun h ↦ h.1)⟩

/-- For `η_s > 0`, the updated support `ℬ_s(η_s)` always contains at least one `π`-optimal
action. -/
lemma exists_mem_policyOptActions_inter_supportSet {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} (π : S → PMF A) {ηs : ℝ} (hη : 0 < ηs) (s : S) :
    ∃ a : A, a ∈ supportSet P r hγ₀ hγ₁ π ηs s ∧ a ∈ policyOptActions P r hγ₀ hγ₁ π s := by
  rcases supportSet_trichotomy π hη s with hss | heq | ⟨_, _, _, hmem⟩
  · obtain ⟨a, ha⟩ := supportSet_nonempty P r hγ₀ hγ₁ π ηs s
    exact ⟨a, ha, hss.subset ha⟩
  · obtain ⟨a, ha⟩ := policyOptActions_nonempty P r hγ₀ hγ₁ π s
    exact ⟨a, heq ▸ ha, ha⟩
  · obtain ⟨a, ha⟩ := policyOptActions_nonempty P r hγ₀ hγ₁ π s
    exact ⟨a, (hmem a).mpr (Or.inl ha), ha⟩

/-- Step-size anti-monotonicity of the updated support: for `η₁ > η₂ > 0`,
`ℬ_s(η₁) ⊆ ℬ_s(η₂)`. -/
lemma supportSet_anti {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} (π : S → PMF A) {η₁ η₂ : ℝ}
    (hη₂ : 0 < η₂) (hη : η₂ < η₁) (s : S) :
    supportSet P r hγ₀ hγ₁ π η₁ s ⊆ supportSet P r hγ₀ hγ₁ π η₂ s := by
  classical
  set B₂ := supportSet P r hγ₀ hγ₁ π η₂ s
  set v₁ : A → ℝ := fun a ↦ (π s a).toReal + η₁ * advantage P r hγ₀ hγ₁ π s a
  set v₂ : A → ℝ := fun a ↦ (π s a).toReal + η₂ * advantage P r hγ₀ hγ₁ π s a
  intro a' ha'
  by_contra ha'₂
  have hdisj : Disjoint B₂ (Finset.univ \ B₂) := disjoint_sdiff_self_right
  have hcover : ∀ a : A, a ∈ B₂ ∨ a ∈ Finset.univ \ B₂ := fun a ↦ by
    rw [Finset.mem_sdiff]
    by_cases ha : a ∈ B₂
    · exact Or.inl ha
    · exact Or.inr ⟨Finset.mem_univ a, ha⟩
  have hC_ne : (Finset.univ \ B₂).Nonempty := ⟨a', Finset.mem_sdiff.mpr ⟨Finset.mem_univ a', ha'₂⟩⟩
  have hzero_on : ∀ b ∈ Finset.univ \ B₂, (projSimplexPMF v₂ b).toReal = 0 := fun b hb ↦ by
    rw [← prototypeStep_def, ← not_mem_supportSet_iff]
    exact (Finset.mem_sdiff.mp hb).2
  have hgap2 := (projSimplexPMF_eq_zero_on_iff_gap v₂ hdisj hcover hC_ne).mp hzero_on
  have hlt_all : ∀ a ∈ B₂, v₂ a' < v₂ a := fun a ha ↦ by
    have ha_pos : 0 < (projSimplexPMF v₂ a).toReal := mem_supportSet_iff.mp ha
    have ha'_zero : (projSimplexPMF v₂ a').toReal = 0 :=
      not_mem_supportSet_iff.mp ha'₂
    exact projSimplexPMF_pos_gt_zero ha_pos ha'_zero
  have hsum_v2 : 1 ≤ ∑ a ∈ B₂, (v₂ a - v₂ a') := by
    calc
      (1 : ℝ) ≤ ∑ a ∈ B₂, max 0 (v₂ a - (Finset.univ \ B₂).sup' hC_ne v₂) := hgap2
      _ ≤ ∑ a ∈ B₂, max 0 (v₂ a - v₂ a') := by
            refine Finset.sum_le_sum fun a _ ↦ max_le_max_left 0 ?_
            have hle : v₂ a' ≤ (Finset.univ \ B₂).sup' hC_ne v₂ :=
              Finset.le_sup' v₂ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a', ha'₂⟩)
            linarith
      _ = ∑ a ∈ B₂, (v₂ a - v₂ a') :=
            Finset.sum_congr rfl fun a ha ↦ max_eq_right (sub_pos.mpr (hlt_all a ha)).le
  have hpi_sum : ∑ a ∈ B₂, ((π s a).toReal - (π s a').toReal) ≤ 1 := by
    calc
      ∑ a ∈ B₂, ((π s a).toReal - (π s a').toReal)
        ≤ ∑ a ∈ B₂, (π s a).toReal :=
            Finset.sum_le_sum fun a _ ↦ sub_le_self _ ENNReal.toReal_nonneg
      _ ≤ ∑ a : A, (π s a).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ ENNReal.toReal_nonneg
      _ = 1 := PMF.sum_toReal_eq_one (π s)
  have hadv_nonneg :
      0 ≤ ∑ a ∈ B₂, (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a') := by
    have hexp : ∑ a ∈ B₂, (v₂ a - v₂ a') =
        ∑ a ∈ B₂, ((π s a).toReal - (π s a').toReal) +
        η₂ * ∑ a ∈ B₂, (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a') := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [v₂]; ring
    have hmul :
        0 ≤ η₂ * ∑ a ∈ B₂, (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a') := by
      linarith
    exact nonneg_of_mul_nonneg_right hmul hη₂
  have hsum_v1 : 1 ≤ ∑ a ∈ B₂, (v₁ a - v₁ a') := by
    have hexp : ∑ a ∈ B₂, (v₁ a - v₁ a') = ∑ a ∈ B₂, (v₂ a - v₂ a') +
        (η₁ - η₂) * ∑ a ∈ B₂, (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a') := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [v₁, v₂]; ring
    have hadd_nn : 0 ≤ (η₁ - η₂) *
        ∑ a ∈ B₂, (advantage P r hγ₀ hγ₁ π s a - advantage P r hγ₀ hγ₁ π s a') :=
      mul_nonneg (sub_pos.mpr hη).le hadv_nonneg
    linarith
  have ha'_zero1 : (projSimplexPMF v₁ a').toReal = 0 := by
    rw [projSimplexPMF_toReal_eq_zero_iff_sum_max_ge_one]
    calc
      (1 : ℝ) ≤ ∑ a ∈ B₂, (v₁ a - v₁ a') := hsum_v1
      _ ≤ ∑ a ∈ B₂, max 0 (v₁ a - v₁ a') := Finset.sum_le_sum fun a _ ↦ le_max_right _ _
      _ ≤ ∑ a : A, max 0 (v₁ a - v₁ a') :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ le_max_left _ _
  rw [← prototypeStep_def, ← not_mem_supportSet_iff] at ha'_zero1
  exact ha'_zero1 ha'

/-- Strict advantage lower bound for `π`-suboptimal actions in the updated support: if `η_s > 0`,
`a ∈ ℬ_s(η_s)`, and `a ∉ 𝒜^π_s`, then `max_{a'} A^π_{s,a'} - 2 π_s(𝒜 \ 𝒜^π_s) / η_s < A^π_{s,a}`. -/
lemma max_sub_lt_advantage_of_mem_supportSet_of_not_mem {P : S → A → PMF S}
    {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} (π : S → PMF A) {ηs : ℝ}
    (hη : 0 < ηs) {s : S} {a : A} (ha : a ∈ supportSet P r hγ₀ hγ₁ π ηs s)
    (ha_not : a ∉ policyOptActions P r hγ₀ hγ₁ π s) :
    Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π s b) -
        2 * nonPolicyOptProb P r hγ₀ hγ₁ π s / ηs <
      advantage P r hγ₀ hγ₁ π s a := by
  classical
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π s b)
  have hpos := mem_supportSet_iff.mp ha
  rw [prototypeStep_def] at hpos
  have hlt1 : ∑ a' : A, max 0 ((π s a').toReal + ηs * advantage P r hγ₀ hγ₁ π s a' -
      ((π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a)) < 1 := by
    by_contra hge
    push Not at hge
    rw [← projSimplexPMF_toReal_eq_zero_iff_sum_max_ge_one] at hge
    linarith
  have hopt_ne := policyOptActions_nonempty P r hγ₀ hγ₁ π s
  have hcard_pos : (0 : ℝ) < (policyOptActions P r hγ₀ hγ₁ π s).card :=
    Nat.cast_pos.mpr hopt_ne.card_pos
  have h1_le : (1 : ℝ) ≤ (policyOptActions P r hγ₀ hγ₁ π s).card :=
    Nat.one_le_cast.mpr hopt_ne.card_pos
  have hsub_sum : ∑ a' ∈ policyOptActions P r hγ₀ hγ₁ π s,
      ((π s a').toReal - (π s a).toReal + ηs * (M - advantage P r hγ₀ hγ₁ π s a)) < 1 := by
    calc
      ∑ a' ∈ policyOptActions P r hγ₀ hγ₁ π s,
          ((π s a').toReal - (π s a).toReal + ηs * (M - advantage P r hγ₀ hγ₁ π s a))
        = ∑ a' ∈ policyOptActions P r hγ₀ hγ₁ π s,
            ((π s a').toReal + ηs * advantage P r hγ₀ hγ₁ π s a' -
              ((π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a)) := by
            refine Finset.sum_congr rfl fun a' ha' ↦ ?_
            rw [mem_policyOptActions_iff.mp ha']
            ring
      _ ≤ ∑ a' ∈ policyOptActions P r hγ₀ hγ₁ π s,
            max 0 ((π s a').toReal + ηs * advantage P r hγ₀ hγ₁ π s a' -
              ((π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a)) :=
            Finset.sum_le_sum fun _ _ ↦ le_max_right _ _
      _ ≤ ∑ a' : A, max 0 ((π s a').toReal + ηs * advantage P r hγ₀ hγ₁ π s a' -
            ((π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ le_max_left _ _
      _ < 1 := hlt1
  have hsum_eval : ∑ a' ∈ policyOptActions P r hγ₀ hγ₁ π s,
      ((π s a').toReal - (π s a).toReal + ηs * (M - advantage P r hγ₀ hγ₁ π s a)) =
      (1 - nonPolicyOptProb P r hγ₀ hγ₁ π s) +
        ((policyOptActions P r hγ₀ hγ₁ π s).card : ℝ) *
          (ηs * (M - advantage P r hγ₀ hγ₁ π s a) - (π s a).toReal) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← one_sub_nonPolicyOptProb_eq P r hγ₀ hγ₁ π s]
    ring
  rw [hsum_eval] at hsub_sum
  have hcard_mul : ((policyOptActions P r hγ₀ hγ₁ π s).card : ℝ) *
      (ηs * (M - advantage P r hγ₀ hγ₁ π s a) - (π s a).toReal) <
      nonPolicyOptProb P r hγ₀ hγ₁ π s := by linarith
  have hdiv : ηs * (M - advantage P r hγ₀ hγ₁ π s a) - (π s a).toReal <
      nonPolicyOptProb P r hγ₀ hγ₁ π s / (policyOptActions P r hγ₀ hγ₁ π s).card :=
    (lt_div_iff₀ hcard_pos).mpr (by rw [mul_comm]; exact hcard_mul)
  have hdiv_le : nonPolicyOptProb P r hγ₀ hγ₁ π s /
      (policyOptActions P r hγ₀ hγ₁ π s).card ≤ nonPolicyOptProb P r hγ₀ hγ₁ π s :=
    div_le_self (nonPolicyOptProb_nonneg P r hγ₀ hγ₁ π s) h1_le
  have hpi_a_le : (π s a).toReal ≤ nonPolicyOptProb P r hγ₀ hγ₁ π s := by
    rw [nonPolicyOptProb_eq_sum_sdiff]
    exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha_not⟩)
  have hmul_lt : ηs * (M - advantage P r hγ₀ hγ₁ π s a) <
      2 * nonPolicyOptProb P r hγ₀ hγ₁ π s := by linarith
  have hgap_lt : M - advantage P r hγ₀ hγ₁ π s a <
      2 * nonPolicyOptProb P r hγ₀ hγ₁ π s / ηs :=
    (lt_div_iff₀ hη).mpr (by linarith)
  linarith

/-- Advantage lower bound on the updated support: for `η_s > 0` and every `a ∈ ℬ_s(η_s)`,
`A^π_{s,a} ≥ max_{a'} A^π_{s,a'} - 2 π_s(𝒜 \ 𝒜^π_s) / η_s`. -/
lemma advantage_ge_max_sub_of_mem_supportSet {P : S → A → PMF S} {r : S → A → S → ℝ}
    {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} (π : S → PMF A) {ηs : ℝ} (hη : 0 < ηs)
    {s : S} {a : A} (ha : a ∈ supportSet P r hγ₀ hγ₁ π ηs s) :
    Finset.univ.sup' Finset.univ_nonempty (fun b ↦ advantage P r hγ₀ hγ₁ π s b) -
        2 * nonPolicyOptProb P r hγ₀ hγ₁ π s / ηs ≤
      advantage P r hγ₀ hγ₁ π s a := by
  by_cases ha_opt : a ∈ policyOptActions P r hγ₀ hγ₁ π s
  · rw [mem_policyOptActions_iff.mp ha_opt]
    have hnn : 0 ≤ 2 * nonPolicyOptProb P r hγ₀ hγ₁ π s / ηs :=
      div_nonneg (mul_nonneg (by norm_num) (nonPolicyOptProb_nonneg P r hγ₀ hγ₁ π s)) hη.le
    linarith
  · exact (max_sub_lt_advantage_of_mem_supportSet_of_not_mem π hη ha ha_opt).le

end SupportProperties

section PolicyImprovementMonotonicity

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → S → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}

lemma norm_sq_prototypeStep_sub_le (π : S → PMF A) (ηs : ℝ) (s : S) :
    ∑ a : A, ((prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal - (π s a).toReal) ^ 2 ≤
      ηs * ∑ a : A, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal *
        advantage P r hγ₀ hγ₁ π s a := by
  have hvi := projSimplexPMF_variational
    (fun a ↦ (π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a) (π s)
  rw [← prototypeStep_def] at hvi
  have hzero : ∑ a : A, (π s a).toReal * advantage P r hγ₀ hγ₁ π s a = 0 :=
    sum_toReal_mul_advantage π s
  have hid :
      ∑ a : A, ((π s a).toReal + ηs * advantage P r hγ₀ hγ₁ π s a -
          (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal) *
          ((π s a).toReal - (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal) =
        ∑ a : A, ((prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal - (π s a).toReal) ^ 2 -
        ηs * ∑ a : A, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal *
          advantage P r hγ₀ hγ₁ π s a := by
    have h1 : ηs * ∑ a : A, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal *
        advantage P r hγ₀ hγ₁ π s a =
        ηs * ∑ a : A, ((prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal - (π s a).toReal) *
          advantage P r hγ₀ hγ₁ π s a := by
      simp only [sub_mul, Finset.sum_sub_distrib, hzero, sub_zero]
    rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  linarith

lemma prototypeStep_sum_mul_advantage_nonneg (π : S → PMF A) {ηs : ℝ} (hη : 0 ≤ ηs) (s : S) :
    0 ≤ ∑ a : A, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal *
      advantage P r hγ₀ hγ₁ π s a := by
  rcases hη.eq_or_lt with rfl | hpos
  · have hself : prototypeStep P r hγ₀ hγ₁ π 0 s = π s := by
      rw [prototypeStep_def]
      simp only [zero_mul, add_zero]
      exact pmf_ext_of_toReal fun a ↦ by
        rw [projSimplexPMF_toReal_apply, ← pmfToLp_apply, ← pmfToLp_def,
          Optimization.projSimplex_eq_self (pmfToLp_mem_stdSimplex (π s)), pmfToLp_apply]
    rw [hself]
    exact (sum_toReal_mul_advantage π s).ge
  · have hbound := norm_sq_prototypeStep_sub_le (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) π ηs s
    have hsq : 0 ≤ ∑ a : A, ((prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal - (π s a).toReal) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmul : 0 ≤ ηs * ∑ a : A, (prototypeStep P r hγ₀ hγ₁ π ηs s a).toReal *
        advantage P r hγ₀ hγ₁ π s a := hsq.trans hbound
    exact nonneg_of_mul_nonneg_right hmul hpos

lemma stateVal_le_stateVal_prototypeUpdate (π : S → PMF A) {η : S → ℝ}
    (hη : ∀ s, 0 ≤ η s) (s : S) :
    stateVal P r hγ₀ hγ₁ π s ≤
      stateVal P r hγ₀ hγ₁ (prototypeUpdate P r hγ₀ hγ₁ π η) s := by
  have hle : stateVal P r hγ₀ hγ₁ π ≤
      ProbabilityTheory.randPolicyBellmanOp P (expectedReward P r) γ
        (prototypeUpdate P r hγ₀ hγ₁ π η) (stateVal P r hγ₀ hγ₁ π) := by
    intro s'
    rw [ProbabilityTheory.randPolicyBellmanOp_apply]
    have hsum : 0 ≤ ∑ a : A, (prototypeUpdate P r hγ₀ hγ₁ π η s' a).toReal *
        advantage P r hγ₀ hγ₁ π s' a :=
      prototypeStep_sum_mul_advantage_nonneg π (hη s') s'
    have heq : ∑ a : A, (prototypeUpdate P r hγ₀ hγ₁ π η s' a).toReal *
          advantage P r hγ₀ hγ₁ π s' a =
        (∑ a : A, (prototypeUpdate P r hγ₀ hγ₁ π η s' a).toReal *
          actionVal P r hγ₀ hγ₁ π s' a) - stateVal P r hγ₀ hγ₁ π s' := by
      simp only [advantage_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        PMF.sum_toReal_eq_one, one_mul]
    simp_rw [← actionVal_def]
    linarith
  rw [stateVal_def, stateVal_def]
  exact ProbabilityTheory.le_randPolicyValue_of_le_randPolicyBellmanOp
    P (expectedReward P r) hγ₀ hγ₁ (prototypeUpdate P r hγ₀ hγ₁ π η)
    (by simpa only [← stateVal_def] using hle) s

lemma actionVal_le_actionVal_prototypeUpdate (π : S → PMF A) {η : S → ℝ}
    (hη : ∀ s, 0 ≤ η s) (s : S) (a : A) :
    actionVal P r hγ₀ hγ₁ π s a ≤
      actionVal P r hγ₀ hγ₁ (prototypeUpdate P r hγ₀ hγ₁ π η) s a := by
  rw [actionVal_def, actionVal_def]
  exact ProbabilityTheory.bellmanActionVal_mono P (expectedReward P r) hγ₀
    (stateVal_le_stateVal_prototypeUpdate π hη) s a

lemma stateVal_le_stateVal_ppgStep (μ : PMF S) {η : ℝ} (hη : 0 ≤ η)
    (π : S → PMF A) (s : S) :
    stateVal P r hγ₀ hγ₁ π s ≤ stateVal P r hγ₀ hγ₁ (ppgStep P r hγ₀ hγ₁ μ η π) s := by
  refine stateVal_le_stateVal_prototypeUpdate π (fun s' ↦ ?_) s
  exact div_nonneg (mul_nonneg hη (stateVisitation_nonneg μ π s')) (sub_pos.mpr hγ₁).le

lemma actionVal_le_actionVal_ppgStep (μ : PMF S) {η : ℝ} (hη : 0 ≤ η)
    (π : S → PMF A) (s : S) (a : A) :
    actionVal P r hγ₀ hγ₁ π s a ≤
      actionVal P r hγ₀ hγ₁ (ppgStep P r hγ₀ hγ₁ μ η π) s a := by
  rw [actionVal_def, actionVal_def]
  exact ProbabilityTheory.bellmanActionVal_mono P (expectedReward P r) hγ₀
    (stateVal_le_stateVal_ppgStep μ hη π) s a

lemma weightedVal_le_weightedVal_ppgStep (μ ρ : PMF S) {η : ℝ} (hη : 0 ≤ η)
    (π : S → PMF A) :
    weightedVal (stateVal P r hγ₀ hγ₁ π) ρ ≤
      weightedVal (stateVal P r hγ₀ hγ₁ (ppgStep P r hγ₀ hγ₁ μ η π)) ρ := by
  rw [weightedVal_def, weightedVal_def]
  exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (stateVal_le_stateVal_ppgStep μ hη π s) ENNReal.toReal_nonneg

lemma stateVal_le_stateVal_pqaStep {η : ℝ} (hη : 0 ≤ η) (π : S → PMF A) (s : S) :
    stateVal P r hγ₀ hγ₁ π s ≤ stateVal P r hγ₀ hγ₁ (pqaStep P r hγ₀ hγ₁ η π) s :=
  stateVal_le_stateVal_prototypeUpdate π (fun _ ↦ hη) s

lemma actionVal_le_actionVal_pqaStep {η : ℝ} (hη : 0 ≤ η) (π : S → PMF A) (s : S) (a : A) :
    actionVal P r hγ₀ hγ₁ π s a ≤
      actionVal P r hγ₀ hγ₁ (pqaStep P r hγ₀ hγ₁ η π) s a := by
  rw [actionVal_def, actionVal_def]
  exact ProbabilityTheory.bellmanActionVal_mono P (expectedReward P r) hγ₀
    (stateVal_le_stateVal_pqaStep hη π) s a

end PolicyImprovementMonotonicity

section PolicyGradientTheorem

private def clampUnit (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma clampUnit_mem_Icc (t : ℝ) : clampUnit t ∈ Set.Icc 0 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

private lemma clampUnit_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc 0 1) : clampUnit t = t := by
  rw [clampUnit, min_eq_right ht.2, max_eq_right ht.1]

section MixPolicy

variable {S A : Type*} [Fintype A]

/-- Convex policy interpolation `(1 - clamp(t)) • π + clamp(t) • π'` on the policy simplex,
coinciding with `(1 - t) • π + t • π'` for all `t ∈ [0, 1]`. -/
def mixPolicy (π π' : S → PMF A) (t : ℝ) (s : S) : PMF A :=
  ((ProbabilityTheory.isProbDist_iff
    (p := fun a ↦ (1 - clampUnit t) * (π s a).toReal + clampUnit t * (π' s a).toReal)).mpr
    ⟨fun a ↦ add_nonneg
        (mul_nonneg (sub_nonneg.mpr (clampUnit_mem_Icc t).2) ENNReal.toReal_nonneg)
        (mul_nonneg (clampUnit_mem_Icc t).1 ENNReal.toReal_nonneg),
      by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          PMF.sum_toReal_eq_one (π s), PMF.sum_toReal_eq_one (π' s)]
        ring⟩).toPMF

lemma mixPolicy_def (π π' : S → PMF A) (t : ℝ) (s : S) :
    (mixPolicy π π' t s).toProbDist = fun a ↦
      (1 - max 0 (min 1 t)) * (π s a).toReal + max 0 (min 1 t) * (π' s a).toReal := by
  ext a
  rw [PMF.toProbDist_apply, mixPolicy, ProbabilityTheory.IsProbDist.toReal_toPMF_apply, clampUnit]

lemma mixPolicy_toReal_of_mem_Icc (π π' : S → PMF A) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (s : S) (a : A) :
    (mixPolicy π π' t s a).toReal = (1 - t) * (π s a).toReal + t * (π' s a).toReal := by
  rw [mixPolicy, ProbabilityTheory.IsProbDist.toReal_toPMF_apply, clampUnit_of_mem_Icc ht]

@[simp, grind =]
lemma mixPolicy_zero (π π' : S → PMF A) : mixPolicy π π' 0 = π := by
  ext s a
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [mixPolicy_toReal_of_mem_Icc π π' ⟨le_rfl, zero_le_one⟩]
  ring

end MixPolicy

private def stateIndReward {S A : Type*} [DecidableEq S] (s₀ : S) : S → A → S → ℝ :=
  fun s _ _ ↦ if s = s₀ then 1 else 0

private lemma stateIndReward_mem_Icc {S A : Type*} [DecidableEq S]
    (s₀ s : S) (a : A) (s' : S) :
    stateIndReward s₀ s a s' ∈ Set.Icc 0 1 := by
  dsimp [stateIndReward]
  split_ifs <;> simp

section DerivWithinAt

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma weightedVal_stateIndReward_eq [DecidableEq S]
    (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : PMF S) (π : S → PMF A) (s₀ : S) :
    weightedVal (stateVal P (stateIndReward s₀) hγ₀ hγ₁ π) μ =
      (1 - γ)⁻¹ * stateVisitation P hγ₀ hγ₁ μ π s₀ := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  have hrew := ProbabilityTheory.sum_policyOccupancyFlow_mul_reward P
    (expectedReward P (stateIndReward s₀)) hγ₀ hγ₁ (fun s' ↦ (μ s').toReal) π
  have hexp : ∀ s a, expectedReward P (stateIndReward s₀) s a = if s = s₀ then 1 else 0 :=
    fun s a ↦ by
      rw [expectedReward_def]
      dsimp [stateIndReward]
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [weightedVal_def, stateVal_def, ← hrew]
  simp_rw [hexp, mul_ite, mul_one, mul_zero]
  have hite : ∀ s : S,
      (∑ a : A, if s = s₀ then
          ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s' ↦ (μ s').toReal) π (s, a)
        else 0) =
      if s = s₀ then
        ∑ a : A, ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁ (fun s' ↦ (μ s').toReal) π (s, a)
      else 0 := fun s ↦ by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun s _ ↦ hite s, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hnu : ∑ a : A, ProbabilityTheory.policyOccupancyFlow P hγ₀ hγ₁
      (fun s' ↦ (μ s').toReal) π (s₀, a) =
      ProbabilityTheory.stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (μ s').toReal) π s₀ := by
    simp only [ProbabilityTheory.policyOccupancyFlow_apply, ← Finset.mul_sum,
      PMF.sum_toReal_eq_one, mul_one]
  rw [hnu, stateVisitation_apply]
  field_simp [h1γ]

private lemma abs_stateVisitation_mixPolicy_sub_le
    (P : S → A → PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : PMF S) (π π' : S → PMF A) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (s₀ : S) :
    |stateVisitation P hγ₀ hγ₁ μ (mixPolicy π π' t) s₀ -
        stateVisitation P hγ₀ hγ₁ μ π s₀| ≤
      t * ((Fintype.card A : ℝ) / (1 - γ)) := by
  classical
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hid : stateVisitation P hγ₀ hγ₁ μ (mixPolicy π π' t) s₀ -
      stateVisitation P hγ₀ hγ₁ μ π s₀ =
      (1 - γ) * (weightedVal (stateVal P (stateIndReward s₀) hγ₀ hγ₁ (mixPolicy π π' t)) μ -
        weightedVal (stateVal P (stateIndReward s₀) hγ₀ hγ₁ π) μ) := by
    rw [weightedVal_stateIndReward_eq, weightedVal_stateIndReward_eq]
    field_simp [h1γ.ne']
  rw [hid, weightedVal_sub_weightedVal_eq_visitation, ← mul_assoc,
    mul_inv_cancel₀ h1γ.ne', one_mul]
  have hinner : ∀ s : S,
      ∑ a : A, (mixPolicy π π' t s a).toReal * advantage P (stateIndReward s₀) hγ₀ hγ₁ π s a =
      t * ∑ a : A, ((π' s a).toReal - (π s a).toReal) *
        advantage P (stateIndReward s₀) hγ₀ hγ₁ π s a := fun s ↦ by
    have h0 := sum_toReal_mul_advantage (P := P) (r := stateIndReward s₀)
      (hγ₀ := hγ₀) (hγ₁ := hγ₁) π s
    have h1 : ∑ a : A, (mixPolicy π π' t s a).toReal *
          advantage P (stateIndReward s₀) hγ₀ hγ₁ π s a =
        ∑ a : A, ((π s a).toReal * advantage P (stateIndReward s₀) hγ₀ hγ₁ π s a +
          t * (((π' s a).toReal - (π s a).toReal) *
            advantage P (stateIndReward s₀) hγ₀ hγ₁ π s a)) :=
      Finset.sum_congr rfl fun a _ ↦ by rw [mixPolicy_toReal_of_mem_Icc π π' ht]; ring
    rw [h1, Finset.sum_add_distrib, h0, zero_add, ← Finset.mul_sum]
  simp_rw [hinner]
  calc
    |∑ s : S, stateVisitation P hγ₀ hγ₁ μ (mixPolicy π π' t) s *
        (t * ∑ a : A, ((π' s a).toReal - (π s a).toReal) *
          advantage P (stateIndReward s₀) hγ₀ hγ₁ π s a)|
      ≤ ∑ s : S, stateVisitation P hγ₀ hγ₁ μ (mixPolicy π π' t) s *
          (t * ((Fintype.card A : ℝ) / (1 - γ))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (stateVisitation_nonneg μ _ s), abs_mul, abs_of_nonneg ht.1]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ht.1)
          (stateVisitation_nonneg μ _ s)
        calc
          |∑ a : A, ((π' s a).toReal - (π s a).toReal) *
              advantage P (stateIndReward s₀) hγ₀ hγ₁ π s a|
            ≤ ∑ a : A, 1 * (1 / (1 - γ)) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
              rw [abs_mul]
              have hp1 : (π' s a).toReal ≤ 1 := by
                rw [← PMF.sum_toReal_eq_one (π' s)]
                exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)
              have hp0 : (π s a).toReal ≤ 1 := by
                rw [← PMF.sum_toReal_eq_one (π s)]
                exact Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)
              have hdiff_le : |(π' s a).toReal - (π s a).toReal| ≤ 1 :=
                abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := π' s a)],
                  by linarith [ENNReal.toReal_nonneg (a := π s a)]⟩
              have hadv_mem := advantage_mem_Icc (P := P) (hγ₀ := hγ₀) (hγ₁ := hγ₁)
                (stateIndReward_mem_Icc s₀) π s a
              have hadv_le : |advantage P (stateIndReward s₀) hγ₀ hγ₁ π s a| ≤ 1 / (1 - γ) :=
                abs_le.mpr ⟨hadv_mem.1, hadv_mem.2⟩
              exact mul_le_mul hdiff_le hadv_le (abs_nonneg _) zero_le_one
          _ = (Fintype.card A : ℝ) / (1 - γ) := by
              simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ = t * ((Fintype.card A : ℝ) / (1 - γ)) := by
        rw [← Finset.sum_mul, sum_stateVisitation_eq_one, one_mul]

/-- Directional policy gradient theorem along `mixPolicy π π' t` on `[0, 1]` at `t = 0`:
the right-hand derivative of `t ↦ V^{(1-t)π + t π'}(μ)` equals
`∑ s, ∑ a, (d^π_μ(s) / (1 - γ) * Q^π(s, a)) * (π'(a | s) - π(a | s))`. -/
theorem hasDerivWithinAt_weightedVal_mixPolicy
    (P : S → A → PMF S) (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : PMF S) (π π' : S → PMF A) :
    HasDerivWithinAt
      (fun t : ℝ ↦ weightedVal (stateVal P r hγ₀ hγ₁ (mixPolicy π π' t)) μ)
      (∑ s : S, ∑ a : A,
        (stateVisitation P hγ₀ hγ₁ μ π s / (1 - γ) * actionVal P r hγ₀ hγ₁ π s a) *
          ((π' s a).toReal - (π s a).toReal))
      (Set.Icc 0 1) 0 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  set f : ℝ → ℝ := fun t ↦ weightedVal (stateVal P r hγ₀ hγ₁ (mixPolicy π π' t)) μ
  set G : ℝ := ∑ s : S, ∑ a : A,
    (stateVisitation P hγ₀ hγ₁ μ π s / (1 - γ) * actionVal P r hγ₀ hγ₁ π s a) *
      ((π' s a).toReal - (π s a).toReal)
  set Δs : S → ℝ := fun s ↦ ∑ a : A, ((π' s a).toReal - (π s a).toReal) *
    advantage P r hγ₀ hγ₁ π s a
  set M : ℝ := ∑ s : S, |Δs s|
  set C : ℝ := (1 - γ)⁻¹ * ((Fintype.card A : ℝ) / (1 - γ)) * M
  have hC_nn : 0 ≤ C := by
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  have hquad : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - f 0 - t * G| ≤ C * t ^ 2 := by
    intro t ht
    have hf0 : f 0 = weightedVal (stateVal P r hγ₀ hγ₁ π) μ := by simp [f]
    have hpd := weightedVal_sub_weightedVal_eq_visitation
      (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) μ (mixPolicy π π' t) π
    have hG_adv : G = (1 - γ)⁻¹ * ∑ s : S, stateVisitation P hγ₀ hγ₁ μ π s * Δs s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hV0 : ∑ a : A, stateVal P r hγ₀ hγ₁ π s * ((π' s a).toReal - (π s a).toReal) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib,
          PMF.sum_toReal_eq_one (π' s), PMF.sum_toReal_eq_one (π s), sub_self, mul_zero]
      have hQA : Δs s =
          ∑ a : A, actionVal P r hγ₀ hγ₁ π s a * ((π' s a).toReal - (π s a).toReal) := by
        calc
          Δs s = ∑ a : A, (actionVal P r hγ₀ hγ₁ π s a * ((π' s a).toReal - (π s a).toReal) -
              stateVal P r hγ₀ hγ₁ π s * ((π' s a).toReal - (π s a).toReal)) :=
            Finset.sum_congr rfl fun a _ ↦ by rw [advantage_apply]; ring
          _ = ∑ a : A, actionVal P r hγ₀ hγ₁ π s a * ((π' s a).toReal - (π s a).toReal) := by
            rw [Finset.sum_sub_distrib, hV0, sub_zero]
      rw [hQA, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [div_eq_mul_inv]; ring
    have hinner : ∀ s : S,
        ∑ a : A, (mixPolicy π π' t s a).toReal * advantage P r hγ₀ hγ₁ π s a = t * Δs s :=
      fun s ↦ by
        have h0 := sum_toReal_mul_advantage (P := P) (r := r) (hγ₀ := hγ₀) (hγ₁ := hγ₁) π s
        have h1 : ∑ a : A, (mixPolicy π π' t s a).toReal * advantage P r hγ₀ hγ₁ π s a =
            ∑ a : A, ((π s a).toReal * advantage P r hγ₀ hγ₁ π s a +
              t * (((π' s a).toReal - (π s a).toReal) * advantage P r hγ₀ hγ₁ π s a)) :=
          Finset.sum_congr rfl fun a _ ↦ by rw [mixPolicy_toReal_of_mem_Icc π π' ht]; ring
        rw [h1, Finset.sum_add_distrib, h0, zero_add, ← Finset.mul_sum]
    have hrem : f t - f 0 - t * G =
        t * ((1 - γ)⁻¹ * ∑ s : S,
          (stateVisitation P hγ₀ hγ₁ μ (mixPolicy π π' t) s - stateVisitation P hγ₀ hγ₁ μ π s) *
            Δs s) := by
      change weightedVal (stateVal P r hγ₀ hγ₁ (mixPolicy π π' t)) μ - f 0 - t * G = _
      rw [hf0, hpd, hG_adv]
      simp_rw [hinner]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hrem, abs_mul, abs_of_nonneg ht.1, abs_mul, abs_of_pos (inv_pos.mpr h1γ)]
    have hsum_le :
        |∑ s : S, (stateVisitation P hγ₀ hγ₁ μ (mixPolicy π π' t) s -
            stateVisitation P hγ₀ hγ₁ μ π s) * Δs s| ≤
        (t * ((Fintype.card A : ℝ) / (1 - γ))) * M := by
      calc
        |∑ s : S, (stateVisitation P hγ₀ hγ₁ μ (mixPolicy π π' t) s -
            stateVisitation P hγ₀ hγ₁ μ π s) * Δs s|
          ≤ ∑ s : S, (t * ((Fintype.card A : ℝ) / (1 - γ))) * |Δs s| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right
              (abs_stateVisitation_mixPolicy_sub_le P hγ₀ hγ₁ μ π π' ht s) (abs_nonneg _)
        _ = (t * ((Fintype.card A : ℝ) / (1 - γ))) * M := by rw [← Finset.mul_sum]
    calc
      t * ((1 - γ)⁻¹ * |∑ s : S,
          (stateVisitation P hγ₀ hγ₁ μ (mixPolicy π π' t) s -
            stateVisitation P hγ₀ hγ₁ μ π s) * Δs s|)
        ≤ t * ((1 - γ)⁻¹ * ((t * ((Fintype.card A : ℝ) / (1 - γ))) * M)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h1γ.le)) ht.1
      _ = C * t ^ 2 := by simp only [C]; ring
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
  refine ⟨min 1 (c / (C + 1)), lt_min zero_lt_one (div_pos hc (by linarith)), ?_⟩
  intro t ⟨ht_ball, ht_mem⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht_mem.1] at ht_ball
  simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs]
  have ht_lt_div : t < c / (C + 1) := lt_of_lt_of_le ht_ball (min_le_right _ _)
  have hCt_le : C * t ≤ c := by
    have h1 : (C + 1) * t ≤ c := by
      have h := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp ht_lt_div
      linarith
    nlinarith [ht_mem.1]
  calc
    |f t - f 0 - t * G| ≤ C * t ^ 2 := hquad t ht_mem
    _ = (C * t) * |t| := by rw [abs_of_nonneg ht_mem.1]; ring
    _ ≤ c * |t| := mul_le_mul_of_nonneg_right hCt_le (abs_nonneg t)

end DerivWithinAt

end PolicyGradientTheorem

end Papers.arxiv_2311_01104

end
end
