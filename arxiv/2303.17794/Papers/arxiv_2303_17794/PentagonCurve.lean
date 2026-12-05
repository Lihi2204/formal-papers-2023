module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Balacheff, Gil Solanes, Kroum
   Tzanev, "Projective transformations of convex bodies and volume product", arXiv:2303.17794,
   https://arxiv.org/abs/2303.17794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17794.PentagonMoments
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Implicit Curve of Critical Pentagons (`lemma:graphP`)

This module formalizes Lemma `\label{lemma:graphP}` from Section 4 (`\label{sec:pent}`) of
Balacheff–Solanes–Tzanev (`arXiv:2303.17794`), showing that the zero locus of
$f(q, b) - 1 = 0$ on $[-1/\sqrt{2}, 1/\sqrt{2}] \times [1/\sqrt{2}, \sqrt{2}]$ is the graph
of a smooth strictly decreasing function $b(q) = \mathrm{criticalCurve}(q)$, together with its
values at $-1/\sqrt{2}$, $0$, $1/\sqrt{2}$ and its derivative $b'(-1/\sqrt{2}) = -6$.

## Main declarations

- `Papers.«arxiv-2303.17794».existsUnique_criticalCurve`,
  `Papers.«arxiv-2303.17794».criticalCurve`,
  `criticalCurve_mem_Icc`,
  `Papers.«arxiv-2303.17794».criticalPoly_criticalCurve_eq_one`,
  `criticalCurve_eq_of_eq_one`,
  `criticalCurve_graph_eq`,
  `Papers.«arxiv-2303.17794».strictAntiOn_criticalCurve`,
  `Papers.«arxiv-2303.17794».contDiffOn_criticalCurve`,
  `criticalCurve_neg_inv_sqrt_two`,
  `criticalCurve_zero`,
  `criticalCurve_inv_sqrt_two`,
  `Papers.«arxiv-2303.17794».hasDerivWithinAt_criticalCurve_neg_inv_sqrt_two`.

## Source correspondence

Source paper: `arXiv:2303.17794`, Section 4 (`\label{sec:pent}`).

- `\label{lemma:graphP}`: `Papers.«arxiv-2303.17794».criticalCurve`, `criticalCurve_graph_eq`,
  `strictAntiOn_criticalCurve`, `contDiffOn_criticalCurve`,
  `criticalCurve_neg_inv_sqrt_two`, `criticalCurve_zero`, `criticalCurve_inv_sqrt_two`,
  `hasDerivWithinAt_criticalCurve_neg_inv_sqrt_two`.
-/

@[expose] public section

open Set
open scoped Topology

namespace Papers.arxiv_2303_17794

/-! ### 6. Partial derivatives and Lemma `lemma:graphP` -/

private def criticalPolyDq (q b : ℝ) : ℝ :=
  3 * b * q ^ 2 - 2 * (b ^ 2 + 1) * q + 2 * b ^ 5 + b
private def criticalPolyDb (q b : ℝ) : ℝ :=
  q ^ 3 - 2 * b * q ^ 2 + (10 * b ^ 4 + 1) * q + 12 * b ^ 3
private lemma hasDerivAt_criticalPoly_fst (q b : ℝ) :
    HasDerivAt (fun x ↦ criticalPoly x b) (criticalPolyDq q b) q := by
  have hsum := ((((((hasDerivAt_pow 3 q).mul_const b).sub
    ((hasDerivAt_pow 2 q).mul_const (b ^ 2))).sub (hasDerivAt_pow 2 q)).add
    (((hasDerivAt_id q).const_mul 2).mul_const (b ^ 5))).add
    ((hasDerivAt_id q).mul_const b)).add (hasDerivAt_const q (3 * b ^ 4))
  refine (hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [criticalPoly_def]))
    |>.congr_deriv ?_
  simp only [criticalPolyDq, Nat.cast_ofNat]; ring
private lemma hasDerivAt_criticalPoly_snd (q b : ℝ) :
    HasDerivAt (fun y ↦ criticalPoly q y) (criticalPolyDb q b) b := by
  have hsum := ((((((hasDerivAt_id b).const_mul (q ^ 3)).sub
    ((hasDerivAt_pow 2 b).const_mul (q ^ 2))).sub (hasDerivAt_const b (q ^ 2))).add
    ((hasDerivAt_pow 5 b).const_mul (2 * q))).add ((hasDerivAt_id b).const_mul q)).add
    ((hasDerivAt_pow 4 b).const_mul 3)
  refine (hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [criticalPoly_def]))
    |>.congr_deriv ?_
  simp only [criticalPolyDb, Nat.cast_ofNat]; ring
private lemma hasFDerivAt_criticalPoly (p : ℝ × ℝ) :
    HasFDerivAt (fun v : ℝ × ℝ ↦ criticalPoly v.1 v.2)
      (criticalPolyDq p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        criticalPolyDb p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hd1 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hd2 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hsum := ((((((hd1.pow 3).mul hd2).sub ((hd1.pow 2).mul (hd2.pow 2))).sub (hd1.pow 2)).add
    ((hd1.const_mul 2).mul (hd2.pow 5))).add (hd1.mul hd2)).add ((hd2.pow 4).const_mul 3)
  refine (hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦ by simp [criticalPoly_def]))
    |>.congr_fderiv ?_
  ext <;> simp [criticalPolyDq, criticalPolyDb] <;> ring
private lemma contDiff_criticalPoly :
    ContDiff ℝ ⊤ (fun v : ℝ × ℝ ↦ criticalPoly v.1 v.2) := by
  have h1 : ContDiff ℝ ⊤ (fun v : ℝ × ℝ ↦ v.1) := contDiff_fst
  have h2 : ContDiff ℝ ⊤ (fun v : ℝ × ℝ ↦ v.2) := contDiff_snd
  simp_rw [criticalPoly_def]
  exact ((((((h1.pow 3).mul h2).sub ((h1.pow 2).mul (h2.pow 2))).sub (h1.pow 2)).add
    ((contDiff_const.mul h1).mul (h2.pow 5))).add (h1.mul h2)).add
    (contDiff_const.mul (h2.pow 4))
private lemma criticalPolyDq_nonneg (q : ℝ) {b : ℝ}
    (hb : b ∈ Icc (1 / Real.sqrt 2) (Real.sqrt 2)) : 0 ≤ criticalPolyDq q b := by
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb.1
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb2 : 1 / 2 ≤ b ^ 2 := by
    have h1 : (1 / Real.sqrt 2) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) hb.1 2
    rwa [div_pow, one_pow, hsq2] at h1
  have hid : 3 * b * criticalPolyDq q b =
      (3 * b * q - (b ^ 2 + 1)) ^ 2 + (2 * b ^ 2 - 1) * (3 * b ^ 4 + b ^ 2 + 1) := by
    rw [criticalPolyDq]; ring
  nlinarith [hid, sq_nonneg (3 * b * q - (b ^ 2 + 1)),
    mul_nonneg (by linarith : 0 ≤ 2 * b ^ 2 - 1) (by positivity : 0 ≤ 3 * b ^ 4 + b ^ 2 + 1)]
private lemma criticalPolyDq_pos_of_ne {q b : ℝ}
    (hb : b ∈ Icc (1 / Real.sqrt 2) (Real.sqrt 2))
    (hne : (q, b) ≠ (1 / Real.sqrt 2, 1 / Real.sqrt 2)) : 0 < criticalPolyDq q b := by
  rcases eq_or_lt_of_le (criticalPolyDq_nonneg q hb) with h0 | hpos
  · exfalso
    have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb.1
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hb2 : 1 / 2 ≤ b ^ 2 := by
      have h1 : (1 / Real.sqrt 2) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) hb.1 2
      rwa [div_pow, one_pow, hsq2] at h1
    have hid : 0 = (3 * b * q - (b ^ 2 + 1)) ^ 2 + (2 * b ^ 2 - 1) * (3 * b ^ 4 + b ^ 2 + 1) := by
      rw [← mul_zero (3 * b), h0, criticalPolyDq]; ring
    have hterm1 : (3 * b * q - (b ^ 2 + 1)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (3 * b * q - (b ^ 2 + 1)),
        mul_nonneg (by linarith : 0 ≤ 2 * b ^ 2 - 1) (by positivity : 0 ≤ 3 * b ^ 4 + b ^ 2 + 1)]
    have hb2_eq : 2 * b ^ 2 = 1 := by nlinarith [show (0 : ℝ) < 3 * b ^ 4 + b ^ 2 + 1 by positivity]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hb_eq : b = 1 / Real.sqrt 2 := by
      have hfac : (b - 1 / Real.sqrt 2) * (b + 1 / Real.sqrt 2) = 0 := by
        field_simp [h2]; nlinarith [hsq2, hb2_eq]
      nlinarith [show 0 < b + 1 / Real.sqrt 2 by positivity]
    have hq_eq : q = 1 / Real.sqrt 2 := by
      have hlin : 3 * b * q = b ^ 2 + 1 := by nlinarith [hterm1]
      rw [hb_eq] at hlin; field_simp [h2] at hlin ⊢; nlinarith [hsq2]
    exact hne (Prod.ext hq_eq hb_eq)
  · exact hpos

private lemma criticalPolyDb_pos {q b : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2))
    (hb : b ∈ Icc (1 / Real.sqrt 2) (Real.sqrt 2)) : 0 < criticalPolyDb q b := by
  have h2_pos : 0 < Real.sqrt 2 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hstep : criticalPolyDb (-1 / Real.sqrt 2) b ≤ criticalPolyDb q b := by
    have hd (x : ℝ) : HasDerivAt (fun y ↦ criticalPolyDb y b)
        (3 * x ^ 2 - 4 * b * x + 10 * b ^ 4 + 1) x := by
      have hsum := (((hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).const_mul (2 * b))).add
        ((hasDerivAt_id x).const_mul (10 * b ^ 4 + 1))).add (hasDerivAt_const x (12 * b ^ 3))
      refine (hsum.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp [criticalPolyDb])) |>.congr_deriv ?_
      simp only [Nat.cast_ofNat]; ring
    refine (monotone_of_deriv_nonneg (fun x ↦ (hd x).differentiableAt) fun x ↦ ?_) hq.1
    rw [(hd x).deriv]
    have hid : 3 * (3 * x ^ 2 - 4 * b * x + 10 * b ^ 4 + 1) =
        (3 * x - 2 * b) ^ 2 + 2 * (3 * b ^ 2 - 1) ^ 2 + 12 * b ^ 4 + 8 * b ^ 2 + 1 := by ring
    nlinarith [sq_nonneg (3 * x - 2 * b), sq_nonneg (3 * b ^ 2 - 1),
      sq_nonneg b, sq_nonneg (b ^ 2)]
  have hbase : 0 < criticalPolyDb (-1 / Real.sqrt 2) b := by
    set u := Real.sqrt 2 * b - 1
    have hu0 : 0 ≤ u := by
      have := mul_le_mul_of_nonneg_left hb.1 h2_pos.le
      rw [mul_div_cancel₀ _ h2_pos.ne'] at this; linarith
    have hu1 : u ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hb.2 h2_pos.le; rw [← sq, hsq2] at this; linarith
    have hb_eq : b = (1 + u) / Real.sqrt 2 := by field_simp [h2_pos.ne']; linarith
    have hs4 : Real.sqrt 2 ^ 4 = 4 := by
      rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hsq2]; norm_num
    have hid : 2 * Real.sqrt 2 * criticalPolyDb (-1 / Real.sqrt 2) b =
        2 + 14 * u + 6 * u ^ 2 - 8 * u ^ 3 - 5 * u ^ 4 := by
      rw [criticalPolyDb, hb_eq]; field_simp [h2_pos.ne']; rw [hsq2, hs4]; ring
    have hpoly : 2 ≤ 2 + 14 * u + 6 * u ^ 2 - 8 * u ^ 3 - 5 * u ^ 4 := by
      have h1 : u ^ 3 ≤ u := by nlinarith [sq_nonneg u]
      have h2 : u ^ 4 ≤ u := by nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
      nlinarith [sq_nonneg u]
    nlinarith
  linarith

private lemma strictMono_criticalPoly_fst {b : ℝ}
    (hb : b ∈ Icc (1 / Real.sqrt 2) (Real.sqrt 2)) :
    StrictMono (fun q ↦ criticalPoly q b) := by
  have hmono : Monotone (fun q ↦ criticalPoly q b) :=
    monotone_of_deriv_nonneg (fun q ↦ (hasDerivAt_criticalPoly_fst q b).differentiableAt)
      fun q ↦ by rw [(hasDerivAt_criticalPoly_fst q b).deriv]; exact criticalPolyDq_nonneg q hb
  intro q₁ q₂ hlt
  set m := (q₁ + q₂) / 2
  have hm1 : q₁ < m := by dsimp [m]; linarith
  have hm2 : m < q₂ := by dsimp [m]; linarith
  by_cases h1 : 1 / Real.sqrt 2 ∈ Ioo q₁ m
  · have hlt2 : criticalPoly m b < criticalPoly q₂ b := by
      refine (strictMonoOn_of_deriv_pos (convex_Icc m q₂)
        (fun q _ ↦ (hasDerivAt_criticalPoly_fst q b).continuousAt.continuousWithinAt) fun q hq ↦ ?_)
        ⟨le_rfl, hm2.le⟩ ⟨hm2.le, le_rfl⟩ hm2
      rw [interior_Icc] at hq; rw [(hasDerivAt_criticalPoly_fst q b).deriv]
      exact criticalPolyDq_pos_of_ne hb fun heq ↦ by linarith [h1.2, hq.1, congrArg Prod.fst heq]
    linarith [hmono hm1.le]
  · have hlt1 : criticalPoly q₁ b < criticalPoly m b := by
      refine (strictMonoOn_of_deriv_pos (convex_Icc q₁ m)
        (fun q _ ↦ (hasDerivAt_criticalPoly_fst q b).continuousAt.continuousWithinAt) fun q hq ↦ ?_)
        ⟨le_rfl, hm1.le⟩ ⟨hm1.le, le_rfl⟩ hm1
      rw [interior_Icc] at hq; rw [(hasDerivAt_criticalPoly_fst q b).deriv]
      exact criticalPolyDq_pos_of_ne hb fun heq ↦ by
        have hqeq : q = 1 / Real.sqrt 2 := congrArg Prod.fst heq; exact h1 (hqeq ▸ hq)
    linarith [hmono hm2.le]

private lemma strictMonoOn_criticalPoly_snd {q : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    StrictMonoOn (fun b ↦ criticalPoly q b) (Icc (1 / Real.sqrt 2) (Real.sqrt 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun b _ ↦ (hasDerivAt_criticalPoly_snd q b).continuousAt.continuousWithinAt) fun b hb ↦ ?_
  rw [interior_Icc] at hb; rw [(hasDerivAt_criticalPoly_snd q b).deriv]
  exact criticalPolyDb_pos hq (Ioo_subset_Icc_self hb)

/-- Existence and uniqueness of $b \in [1/\sqrt{2}, \sqrt{2}]$ solving `criticalPoly q b = 1` for
every $q \in [-1/\sqrt{2}, 1/\sqrt{2}]$. -/
theorem existsUnique_criticalCurve {q : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    ∃! b ∈ Icc (1 / Real.sqrt 2) (Real.sqrt 2), criticalPoly q b = 1 := by
  have hle_b : (1 / Real.sqrt 2 : ℝ) ≤ Real.sqrt 2 := by
    have h2 : 0 < Real.sqrt 2 := by positivity
    rw [div_le_iff₀ h2, ← sq, Real.sq_sqrt (by norm_num)]; norm_num
  have hlo : criticalPoly q (1 / Real.sqrt 2) ≤ 1 := by
    linarith [(strictMono_criticalPoly_fst ⟨le_rfl, hle_b⟩).monotone hq.2,
      criticalPoly_dual_equilateral]
  have hhi : 1 ≤ criticalPoly q (Real.sqrt 2) := by
    linarith [(strictMono_criticalPoly_fst ⟨hle_b, le_rfl⟩).monotone hq.1,
      criticalPoly_equilateral]
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc hle_b
    (fun b _ ↦ (hasDerivAt_criticalPoly_snd q b).continuousAt.continuousWithinAt) ⟨hlo, hhi⟩
  exact ⟨b, ⟨hb, hfb⟩, fun b' ⟨hb', hfb'⟩ ↦
    (strictMonoOn_criticalPoly_snd hq).injOn hb' hb (hfb'.trans hfb.symm)⟩

/-- The implicit curve $b(q)$ of critical pentagons on $[-1/\sqrt{2}, 1/\sqrt{2}]$: for each
$q \in [-1/\sqrt{2}, 1/\sqrt{2}]$, `criticalCurve q` is the unique $b \in [1/\sqrt{2}, \sqrt{2}]$
satisfying `criticalPoly q b = 1` (and `0` outside this interval). -/
noncomputable def criticalCurve (q : ℝ) : ℝ :=
  if hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2) then
    (existsUnique_criticalCurve hq).exists.choose
  else 0
/-- For every $q \in [-1/\sqrt{2}, 1/\sqrt{2}]$, `criticalCurve q ∈ [1/√2, √2]`. -/
theorem criticalCurve_mem_Icc {q : ℝ} (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    criticalCurve q ∈ Icc (1 / Real.sqrt 2) (Real.sqrt 2) := by
  simp only [criticalCurve, hq, ↓reduceDIte]
  exact (existsUnique_criticalCurve hq).exists.choose_spec.1
/-- For every $q \in [-1/\sqrt{2}, 1/\sqrt{2}]$, `criticalPoly q (criticalCurve q) = 1`. -/
theorem criticalPoly_criticalCurve_eq_one {q : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    criticalPoly q (criticalCurve q) = 1 := by
  simp only [criticalCurve, hq, ↓reduceDIte]
  exact (existsUnique_criticalCurve hq).exists.choose_spec.2
/-- Uniqueness characterization of `criticalCurve`: if $q \in [-1/\sqrt{2}, 1/\sqrt{2}]$,
$b \in [1/\sqrt{2}, \sqrt{2}]$, and `criticalPoly q b = 1`, then `criticalCurve q = b`. -/
theorem criticalCurve_eq_of_eq_one {q b : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2))
    (hb : b ∈ Icc (1 / Real.sqrt 2) (Real.sqrt 2)) (hf : criticalPoly q b = 1) :
    criticalCurve q = b :=
  (existsUnique_criticalCurve hq).unique
    ⟨criticalCurve_mem_Icc hq, criticalPoly_criticalCurve_eq_one hq⟩ ⟨hb, hf⟩
/-- **Graph representation of critical pentagons**: the zero locus of `criticalPoly q b - 1` in
$[-1/\sqrt{2}, 1/\sqrt{2}] \times [1/\sqrt{2}, \sqrt{2}]$ coincides with the graph of
`Papers.«arxiv-2303.17794».criticalCurve`. -/
theorem criticalCurve_graph_eq :
    {p : ℝ × ℝ | p.1 ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2) ∧
        p.2 ∈ Icc (1 / Real.sqrt 2) (Real.sqrt 2) ∧ criticalPoly p.1 p.2 = 1} =
      (fun q ↦ (q, criticalCurve q)) '' Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2) := by
  ext ⟨q, b⟩; simp only [mem_ofPred_eq, mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨hq, hb, hf⟩ ↦ ⟨q, hq, rfl, criticalCurve_eq_of_eq_one hq hb hf⟩,
    fun ⟨q', hq', h1, h2⟩ ↦ by subst h1; subst h2; exact ⟨hq', criticalCurve_mem_Icc hq',
      criticalPoly_criticalCurve_eq_one hq'⟩⟩
/-- `criticalCurve` is strictly decreasing on $[-1/\sqrt{2}, 1/\sqrt{2}]$. -/
theorem strictAntiOn_criticalCurve :
    StrictAntiOn criticalCurve (Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hb₁ := criticalCurve_mem_Icc hq₁; have hb₂ := criticalCurve_mem_Icc hq₂
  by_contra hle; push Not at hle
  linarith [strictMono_criticalPoly_fst hb₁ hlt,
    (strictMonoOn_criticalPoly_snd hq₂).monotoneOn hb₁ hb₂ hle,
    criticalPoly_criticalCurve_eq_one hq₁, criticalPoly_criticalCurve_eq_one hq₂]

private lemma continuousOn_criticalCurve :
    ContinuousOn criticalCurve (Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) := by
  set Iq := Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)
  set Ib := Icc (1 / Real.sqrt 2) (Real.sqrt 2)
  intro q₀ hq₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  set b₀ := criticalCurve q₀; have hb₀ : b₀ ∈ Ib := criticalCurve_mem_Icc hq₀
  have hup : ∀ᶠ q in 𝓝[Iq] q₀, criticalCurve q < b₀ + ε := by
    by_cases htop : b₀ = Real.sqrt 2
    · exact eventually_nhdsWithin_of_forall fun q hq ↦ by linarith [(criticalCurve_mem_Icc hq).2]
    · set b₁ := min (Real.sqrt 2) (b₀ + ε / 2)
      have hb₁_gt : b₀ < b₁ := lt_min (lt_of_le_of_ne hb₀.2 htop) (by linarith)
      have hb₁ : b₁ ∈ Ib := ⟨le_trans hb₀.1 hb₁_gt.le, min_le_left _ _⟩
      have hf1 : 1 < criticalPoly q₀ b₁ := criticalPoly_criticalCurve_eq_one hq₀ ▸
        strictMonoOn_criticalPoly_snd hq₀ hb₀ hb₁ hb₁_gt
      filter_upwards [nhdsWithin_le_nhds
        ((hasDerivAt_criticalPoly_fst q₀ b₁).continuousAt.eventually (Ioi_mem_nhds hf1)),
        self_mem_nhdsWithin] with q hq_gt hq_mem
      have hlt_b : criticalCurve q < b₁ := by
        by_contra hge; push Not at hge
        linarith [(strictMonoOn_criticalPoly_snd hq_mem).monotoneOn hb₁
          (criticalCurve_mem_Icc hq_mem) hge, criticalPoly_criticalCurve_eq_one hq_mem]
      linarith [min_le_right (Real.sqrt 2) (b₀ + ε / 2)]
  have hlo : ∀ᶠ q in 𝓝[Iq] q₀, b₀ - ε < criticalCurve q := by
    by_cases hbot : b₀ = 1 / Real.sqrt 2
    · exact eventually_nhdsWithin_of_forall fun q hq ↦ by linarith [(criticalCurve_mem_Icc hq).1]
    · set b₁ := max (1 / Real.sqrt 2) (b₀ - ε / 2)
      have hb₁_lt : b₁ < b₀ := max_lt (lt_of_le_of_ne hb₀.1 (Ne.symm hbot)) (by linarith)
      have hb₁ : b₁ ∈ Ib := ⟨le_max_left _ _, le_trans hb₁_lt.le hb₀.2⟩
      have hf1 : criticalPoly q₀ b₁ < 1 := criticalPoly_criticalCurve_eq_one hq₀ ▸
        strictMonoOn_criticalPoly_snd hq₀ hb₁ hb₀ hb₁_lt
      filter_upwards [nhdsWithin_le_nhds
        ((hasDerivAt_criticalPoly_fst q₀ b₁).continuousAt.eventually (Iio_mem_nhds hf1)),
        self_mem_nhdsWithin] with q hq_lt hq_mem
      have hgt_b : b₁ < criticalCurve q := by
        by_contra hle; push Not at hle
        linarith [(strictMonoOn_criticalPoly_snd hq_mem).monotoneOn
          (criticalCurve_mem_Icc hq_mem) hb₁ hle, criticalPoly_criticalCurve_eq_one hq_mem]
      linarith [le_max_right (1 / Real.sqrt 2) (b₀ - ε / 2)]
  have hcomb : ∀ᶠ q in 𝓝[Iq] q₀, dist (criticalCurve q) b₀ < ε := by
    filter_upwards [hup, hlo] with q h1 h2
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hcomb
  rcases hcomb with ⟨δ, hδ, hball⟩; exact ⟨δ, hδ, fun x hx hxd ↦ hball ⟨hxd, hx⟩⟩

private lemma criticalPoly_snd_fderiv_isInvertible {q b : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2))
    (hb : b ∈ Icc (1 / Real.sqrt 2) (Real.sqrt 2)) :
    (fderiv ℝ (fun v : ℝ × ℝ ↦ criticalPoly v.1 v.2) (q, b) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  have hf := (hasFDerivAt_criticalPoly (q, b)).fderiv
  have hdb : criticalPolyDb q b ≠ 0 := (criticalPolyDb_pos hq hb).ne'
  let e : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ (criticalPolyDb q b) hdb).toContinuousLinearEquiv
  exact ⟨e, by ext; rw [hf]; simp [e]⟩

private lemma eventuallyEq_criticalCurve_implicitFunction {q₀ : ℝ}
    (hq₀ : q₀ ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    let F : ℝ × ℝ → ℝ := fun v ↦ criticalPoly v.1 v.2
    let u : ℝ × ℝ := (q₀, criticalCurve q₀)
    let cdf : ContDiffAt ℝ ⊤ F u := contDiff_criticalPoly.contDiffAt
    let if₂ := criticalPoly_snd_fderiv_isInvertible hq₀ (criticalCurve_mem_Icc hq₀)
    criticalCurve =ᶠ[𝓝[Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)] q₀]
      cdf.implicitFunction (by simp) if₂ := by
  intro F u cdf if₂
  have hev := cdf.eventually_apply_eq_iff_implicitFunction (by simp) if₂
  have htend : Filter.Tendsto (fun q ↦ (q, criticalCurve q))
      (𝓝[Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)] q₀) (𝓝 u) :=
    (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).prodMk_nhds
      (continuousOn_criticalCurve q₀ hq₀)
  filter_upwards [htend.eventually hev, self_mem_nhdsWithin] with q hiff hq
  have hFq : F (q, criticalCurve q) = F u := by
    simp only [F, u]
    rw [criticalPoly_criticalCurve_eq_one hq, criticalPoly_criticalCurve_eq_one hq₀]
  exact (hiff.mp hFq).symm

/-- `Papers.«arxiv-2303.17794».criticalCurve` is smooth ($C^\infty$, in fact real-analytic) on
$[-1/\sqrt{2}, 1/\sqrt{2}]$. -/
theorem contDiffOn_criticalCurve :
    ContDiffOn ℝ ⊤ criticalCurve (Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) := by
  intro q₀ hq₀
  let F : ℝ × ℝ → ℝ := fun v ↦ criticalPoly v.1 v.2
  let u : ℝ × ℝ := (q₀, criticalCurve q₀)
  let cdf : ContDiffAt ℝ ⊤ F u := contDiff_criticalPoly.contDiffAt
  let if₂ := criticalPoly_snd_fderiv_isInvertible hq₀ (criticalCurve_mem_Icc hq₀)
  exact ((cdf.contDiffAt_implicitFunction (by simp) if₂).contDiffWithinAt).congr_of_eventuallyEq
    (eventuallyEq_criticalCurve_implicitFunction hq₀)
    (cdf.implicitFunction_apply_self (by simp) if₂).symm

private lemma neg_inv_sqrt_two_le_inv_sqrt_two : (-1 / Real.sqrt 2 : ℝ) ≤ 1 / Real.sqrt 2 := by
  have h : 0 < 1 / Real.sqrt 2 := by positivity
  rw [neg_div]; linarith

private lemma inv_sqrt_two_le_sqrt_two : (1 / Real.sqrt 2 : ℝ) ≤ Real.sqrt 2 := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  rw [div_le_iff₀ h2, ← sq, Real.sq_sqrt (by norm_num)]; norm_num

/-- Value of `Papers.«arxiv-2303.17794».criticalCurve` at the equilateral endpoint $-1/\sqrt{2}$:
$b(-1/\sqrt{2}) = \sqrt{2}$. -/
theorem criticalCurve_neg_inv_sqrt_two :
    criticalCurve (-1 / Real.sqrt 2) = Real.sqrt 2 :=
  criticalCurve_eq_of_eq_one ⟨le_rfl, neg_inv_sqrt_two_le_inv_sqrt_two⟩
    ⟨inv_sqrt_two_le_sqrt_two, le_rfl⟩ criticalPoly_equilateral

/-- Value of `criticalCurve` at the saddle pentagon $q = 0$: $b(0) = 3^{-1/4}$. -/
theorem criticalCurve_zero :
    criticalCurve 0 = 1 / (3 : ℝ) ^ ((1 : ℝ) / 4) := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hq : (0 : ℝ) ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2) :=
    ⟨by rw [neg_div]; linarith [div_pos one_pos h2], by positivity⟩
  set b := (1 : ℝ) / (3 : ℝ) ^ ((1 : ℝ) / 4)
  have hb_pos : 0 < b := by positivity
  have hb4 : b ^ 4 = 1 / 3 := by
    simp only [b, one_div, inv_pow]
    have h3 : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    rw [show ((3 : ℝ) ^ (4 : ℝ)⁻¹) ^ 4 = 3 by simpa [one_div] using h3]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4_s2 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hsq2]; norm_num
  have hb_lo : 1 / Real.sqrt 2 ≤ b := by
    by_contra hlt; push Not at hlt
    have h4 := pow_lt_pow_left₀ hlt hb_pos.le (by norm_num : 4 ≠ 0)
    rw [hb4, div_pow, one_pow, h4_s2] at h4; linarith
  have hb_hi : b ≤ Real.sqrt 2 := by
    by_contra hlt; push Not at hlt
    have h4 := pow_lt_pow_left₀ hlt h2.le (by norm_num : 4 ≠ 0)
    rw [hb4, h4_s2] at h4; linarith
  exact criticalCurve_eq_of_eq_one hq ⟨hb_lo, hb_hi⟩ criticalPoly_saddle

/-- Value of `criticalCurve` at the dual equilateral endpoint $1/\sqrt{2}$:
$b(1/\sqrt{2}) = 1/\sqrt{2}$. -/
theorem criticalCurve_inv_sqrt_two :
    criticalCurve (1 / Real.sqrt 2) = 1 / Real.sqrt 2 :=
  criticalCurve_eq_of_eq_one ⟨neg_inv_sqrt_two_le_inv_sqrt_two, le_rfl⟩
    ⟨le_rfl, inv_sqrt_two_le_sqrt_two⟩ criticalPoly_dual_equilateral

/-- Derivative of `criticalCurve` at the equilateral endpoint $-1/\sqrt{2}$:
$b'(-1/\sqrt{2}) = -6$. -/
theorem hasDerivWithinAt_criticalCurve_neg_inv_sqrt_two :
    HasDerivWithinAt criticalCurve (-6) (Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2))
      (-1 / Real.sqrt 2) := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hq₀ : (-1 / Real.sqrt 2 : ℝ) ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2) :=
    ⟨le_rfl, neg_inv_sqrt_two_le_inv_sqrt_two⟩
  let F : ℝ × ℝ → ℝ := fun v ↦ criticalPoly v.1 v.2
  let u : ℝ × ℝ := (-1 / Real.sqrt 2, criticalCurve (-1 / Real.sqrt 2))
  let cdf : ContDiffAt ℝ ⊤ F u := contDiff_criticalPoly.contDiffAt
  let if₂ := criticalPoly_snd_fderiv_isInvertible hq₀ (criticalCurve_mem_Icc hq₀)
  have hderiv : HasDerivAt (cdf.implicitFunction (by simp) if₂) (-6) (-1 / Real.sqrt 2) := by
    have hf_eq := (hasFDerivAt_criticalPoly u).fderiv
    have hval : (-(fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).inverse ∘L
        (fderiv ℝ F u ∘L ContinuousLinearMap.inl ℝ ℝ ℝ)) 1 = -6 := by
      have hu2 : u.2 = Real.sqrt 2 := criticalCurve_neg_inv_sqrt_two
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs4 : Real.sqrt 2 ^ 4 = 4 := by
        rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hsq2]; norm_num
      have hs6 : Real.sqrt 2 ^ 6 = 8 := by
        rw [show Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 by ring, hsq2]; norm_num
      have hdq : criticalPolyDq u.1 u.2 = 27 * Real.sqrt 2 / 2 := by
        rw [show u.1 = -1 / Real.sqrt 2 from rfl, hu2, criticalPolyDq]
        field_simp [h2.ne']; rw [hsq2, hs6]; ring
      have hdb : criticalPolyDb u.1 u.2 = 9 * Real.sqrt 2 / 4 := by
        rw [show u.1 = -1 / Real.sqrt 2 from rfl, hu2, criticalPolyDb]
        field_simp [h2.ne']; rw [hsq2, hs4, hs6]; ring
      have hinl : (fderiv ℝ F u ∘L ContinuousLinearMap.inl ℝ ℝ ℝ) 1 = criticalPolyDq u.1 u.2 := by
        change fderiv ℝ F u (1, 0) = _; rw [hf_eq]; simp
      have hinr : (fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 6 = criticalPolyDq u.1 u.2 := by
        change fderiv ℝ F u (0, 6) = _; rw [hf_eq]; simp [hdb, hdq]; ring
      have hinv :
          (fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).inverse (criticalPolyDq u.1 u.2) = 6 :=
        (ContinuousLinearMap.IsInvertible.inverse_apply_eq if₂).mpr hinr.symm
      simp only [ContinuousLinearMap.comp_apply, neg_apply, hinl, hinv]
    have hfd := (cdf.hasStrictFDerivAt_implicitFunction (by simp) if₂).hasFDerivAt
    rw [hasFDerivAt_iff_hasDerivAt] at hfd; rwa [hval] at hfd
  exact hderiv.hasDerivWithinAt.congr_of_eventuallyEq
    (eventuallyEq_criticalCurve_implicitFunction hq₀)
    (cdf.implicitFunction_apply_self (by simp) if₂).symm


end Papers.arxiv_2303_17794
