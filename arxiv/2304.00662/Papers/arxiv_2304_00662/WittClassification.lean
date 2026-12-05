module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Laraiedh, Sergei Silvestrov,
   "Averaging operators on $q$-deformed Witt and $q$-deformed $W(2,2)$ algebras",
   arXiv:2304.00662 (v1), https://arxiv.org/abs/2304.00662, DOI:
   https://doi.org/10.1080/00927872.2025.2460101. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.HomAlgebra.Averaging
public import Papers.arxiv_2304_00662.W22DegZeroClassification

import Mathlib.Tactic

/-!
# Homogeneous Averaging Operators on the $q$-Deformed Witt Hom-Lie Algebra $\mathcal{V}^q$

Section 3 of Laraiedh and Silvestrov (`arXiv:2304.00662v1`, `main.tex` lines 986–1206):
- Homogeneous operators `wittShiftedOp`, `eq_wittShiftedOp_of_isHomogeneousOp`, Lemma
  `\label{commuteWitt}` (`commute_wittTwist_wittShiftedOp_iff`), and `\eqref{firsteqwittgeneral}`
  (`isAveragingOp_wittShiftedOp_iff`).
- Exact classifications for $q = 1, d = 0$ (`isAveragingOp_wittShiftedOp_one_zero_iff`, repairing
  `\label{propwitt1}`), $q = 1, d \neq 0$ (`isAveragingOp_wittShiftedOp_one_ne_zero_iff`,
  `wittShiftedOp_apply_zero_eq_zero_of_ne_zero`, `\label{propwitt2}`–`\label{propwitt3}`), and
  $q \neq 1, q^d = 1$ (`isAveragingOp_wittShiftedOp_of_ne_one_iff`, repairing `\label{propWitt}`),
  plus `paperWittOp1`..`3` and `isAveragingOp_of_isHomogeneousOp_witt_iff` (`\label{Thm2.14}`).
- Induced Hom-Leibniz brackets `paperWittLeibniz1`..`3` vs `HomBracket.averagingBracket`,
  multiplicativity criteria (lines 1132–1205), and concrete counterexamples over $\mathbb{Q}$.
-/

public section

namespace Papers.arxiv_2304_00662
namespace QDeformedWitt

/-! ### Homogeneous degree-$d$ operators, commutation, and scalar averaging equation -/

section ShiftedOperators
variable {K : Type*} [Field K]

variable (K) in
/-- Homogeneous degree-$d$ operator on `WittSpace K` sending $L_m \mapsto f(m + d) L_{m + d}$. -/
noncomputable def wittShiftedOp (d : ℤ) (f : ℤ → K) : Module.End K (WittSpace K) :=
  (wittBasis K).constr K fun m ↦ f (m + d) • wittL (m + d)
variable (K) in
/-- Definitional unfolding of `wittShiftedOp`. -/
theorem wittShiftedOp_def (d : ℤ) (f : ℤ → K) :
    wittShiftedOp K d f = (wittBasis K).constr K fun m ↦ f (m + d) • wittL (m + d) := by rfl
@[simp, grind =] theorem wittShiftedOp_L (d : ℤ) (f : ℤ → K) (m : ℤ) :
    wittShiftedOp K d f (wittL m) = f (m + d) • wittL (m + d) := by
  rw [wittShiftedOp, ← wittBasis_apply K m, (wittBasis K).constr_basis]
/-- Two degree-$d$ shifted operators on `WittSpace K` coincide iff their profiles coincide. -/
theorem wittShiftedOp_inj {d : ℤ} {f g : ℤ → K} :
    wittShiftedOp K d f = wittShiftedOp K d g ↔ f = g :=
  ⟨fun h ↦ funext fun k ↦ by simpa only [wittShiftedOp_L, sub_add_cancel, witt_smul_L_eq_iff]
    using LinearMap.congr_fun h (wittL (k - d)), fun h ↦ by rw [h]⟩
/-- A shifted operator `wittShiftedOp K d f` vanishes if and only if `f = 0`. -/
theorem wittShiftedOp_eq_zero_iff (d : ℤ) (f : ℤ → K) : wittShiftedOp K d f = 0 ↔ f = 0 := by
  rw [show (0 : Module.End K (WittSpace K)) = wittShiftedOp K d 0 from
    witt_ext_L fun m ↦ by simp, wittShiftedOp_inj]
variable (K) in
/-- Every `wittShiftedOp K d f` is homogeneous of degree $d$ with respect to `wittPiece K`. -/
theorem isHomogeneousOp_wittShiftedOp (d : ℤ) (f : ℤ → K) :
    HomBracket.IsHomogeneousOp (wittPiece K) (wittShiftedOp K d f) d :=
  HomBracket.isHomogeneousOp_basisPiece (wittBasis K) fun m ↦ by
    simpa only [wittBasis_apply] using wittShiftedOp_L (K := K) d f m
attribute [instance] isHomogeneousOp_wittShiftedOp

private theorem eq_wittShiftedOp_apply_of_isHomogeneousOp {P : Module.End K (WittSpace K)} {d : ℤ}
    (hP : HomBracket.IsHomogeneousOp (wittPiece K) P d) :
    P = wittShiftedOp K d (fun k ↦ P (wittL (k - d)) k) :=
  witt_ext_L fun m ↦ by simpa only [wittShiftedOp_L, add_sub_cancel_right] using
    eq_apply_smul_wittL_of_mem_wittPiece (hP.map_mem (wittL_mem_wittPiece K m))
/-- Every homogeneous degree-$d$ operator `P` equals `wittShiftedOp K d f` for a unique `f`. -/
theorem eq_wittShiftedOp_of_isHomogeneousOp {P : Module.End K (WittSpace K)} {d : ℤ}
    (hP : HomBracket.IsHomogeneousOp (wittPiece K) P d) :
    ∃! f : ℤ → K, P = wittShiftedOp K d f :=
  ⟨fun k ↦ P (wittL (k - d)) k, eq_wittShiftedOp_apply_of_isHomogeneousOp hP, fun _ hg ↦
    wittShiftedOp_inj.mp (hg.symm.trans (eq_wittShiftedOp_apply_of_isHomogeneousOp hP))⟩

private theorem commute_wittTwist_wittShiftedOp_iff_or {q : K} (hq : q ≠ 0) (d : ℤ) (f : ℤ → K) :
    (wittTwist K q).comp (wittShiftedOp K d f) = (wittShiftedOp K d f).comp (wittTwist K q) ↔
      f = 0 ∨ q ^ d = 1 := by
  refine ⟨fun hcomm ↦ ?_, ?_⟩
  · by_cases hqd : q ^ d = 1
    · exact Or.inr hqd
    · refine Or.inl (funext fun k ↦ ?_)
      have hk := LinearMap.congr_fun hcomm (wittL (k - d))
      simp only [LinearMap.comp_apply, wittShiftedOp_L, wittTwist_L, map_smul, smul_smul,
        sub_add_cancel, witt_smul_L_eq_iff] at hk
      have hexp : q ^ k = q ^ (k - d) * q ^ d := by rw [← zpow_add₀ hq, sub_add_cancel]
      exact (mul_eq_zero.mp (by linear_combination hk - f k * hexp :
        f k * (q ^ (k - d) * (q ^ d - 1)) = 0)).resolve_right
        (mul_ne_zero (zpow_ne_zero _ hq) (sub_ne_zero.mpr hqd))
  · rintro (rfl | hqd)
    · exact witt_ext_L fun m ↦ by simp
    · exact witt_ext_L fun m ↦ by simp only [LinearMap.comp_apply, wittShiftedOp_L, wittTwist_L,
        map_smul, smul_smul, zpow_add₀ hq, hqd, mul_one, mul_comm]
/-- For $q \neq 0$, nonzero `wittShiftedOp K d f` commutes with `wittTwist K q` iff $q^d = 1$. -/
theorem commute_wittTwist_wittShiftedOp_iff {q : K} (hq : q ≠ 0) {d : ℤ} {f : ℤ → K}
    (hP : wittShiftedOp K d f ≠ 0) :
    (wittTwist K q).comp (wittShiftedOp K d f) = (wittShiftedOp K d f).comp (wittTwist K q) ↔
      q ^ d = 1 :=
  (commute_wittTwist_wittShiftedOp_iff_or hq d f).trans
    (or_iff_right (mt (wittShiftedOp_eq_zero_iff d f).mpr hP))
/-- Any nonzero degree-$d$ averaging operator `wittShiftedOp K d f` ($q \neq 0$) has $q^d = 1$. -/
theorem zpow_eq_one_of_isAveragingOp_wittShiftedOp {q : K} (hq : q ≠ 0) {d : ℤ} {f : ℤ → K}
    (havg : HomBracket.IsAveragingOp (wittBracket K q) (wittTwist K q) (wittShiftedOp K d f))
    (hP : wittShiftedOp K d f ≠ 0) : q ^ d = 1 :=
  (commute_wittTwist_wittShiftedOp_iff hq hP).mp havg.comm_twist

/-- Exact scalar averaging criterion for `wittShiftedOp K d f` on $\mathcal{V}^q$ ($q \neq 0$). -/
theorem isAveragingOp_wittShiftedOp_iff {q : K} (hq : q ≠ 0) (d : ℤ) (f : ℤ → K) :
    HomBracket.IsAveragingOp (wittBracket K q) (wittTwist K q) (wittShiftedOp K d f) ↔
      (f = 0 ∨ q ^ d = 1) ∧ ∀ m n : ℤ,
        f m * (f n * (qBrace q m - qBrace q n) -
          f (m + n) * (qBrace q m - qBrace q (n - d))) = 0 := by
  rw [HomBracket.isAveragingOp_iff_of_isSkewSymmetric, commute_wittTwist_wittShiftedOp_iff_or hq]
  refine and_congr_right' ?_; let P := wittShiftedOp K d f; let B := wittBracket K q
  have hpair (m' n' : ℤ) :
      B (P (wittL m')) (P (wittL n')) = P (B (P (wittL m')) (wittL n')) ↔
        f (m' + d) * (f (n' + d) * (qBrace q (m' + d) - qBrace q (n' + d)) -
          f ((m' + d) + (n' + d)) * (qBrace q (m' + d) - qBrace q n')) = 0 := by
    simp only [B, P, wittShiftedOp_L, map_smul, LinearMap.smul_apply, wittBracket_L, smul_smul]
    rw [show m' + d + n' + d = (m' + d) + (n' + d) by omega, witt_smul_L_eq_iff]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  exact ⟨fun h m n ↦ by simpa only [sub_add_cancel] using (hpair (m - d) (n - d)).mp (h _ _),
    fun h x y ↦ LinearMap.congr_fun (LinearMap.congr_fun
      (witt_ext_L₂ (B₁ := B.compl₁₂ P P) (B₂ := (B.comp P).compr₂ P) fun m' n' ↦
        (hpair m' n').mpr (by simpa only [add_sub_cancel_right] using h (m' + d) (n' + d))) x) y⟩

/-! ### Case 1 ($q = 1$): Subcase 1 ($d = 0$) and Subcase 2 ($d \neq 0$) -/

/-- Specialization of `isAveragingOp_wittShiftedOp_iff` at $q = 1$. -/
theorem isAveragingOp_wittShiftedOp_one_iff (d : ℤ) (f : ℤ → K) :
    HomBracket.IsAveragingOp (wittBracket K 1) (wittTwist K 1) (wittShiftedOp K d f) ↔
      ∀ m n : ℤ,
        f m * (f n * ((m : K) - (n : K)) - f (m + n) * ((m : K) - (n : K) + (d : K))) = 0 := by
  rw [isAveragingOp_wittShiftedOp_iff one_ne_zero d f, and_iff_right (Or.inr (one_zpow d))]
  exact forall₂_congr fun m n ↦ by simp only [qBrace_one, Int.cast_sub]; ring_nf
/-- Necessary $n = 0$ polynomial identity $f(m)(m f(0) - (m + d) f(m)) = 0$ on $\mathcal{V}^1$. -/
theorem wittShiftedOp_one_apply_zero_eq {d : ℤ} {f : ℤ → K}
    (hP : HomBracket.IsAveragingOp (wittBracket K 1) (wittTwist K 1) (wittShiftedOp K d f))
    (m : ℤ) : f m * ((m : K) * f 0 - ((m : K) + (d : K)) * f m) = 0 := by
  have h := (isAveragingOp_wittShiftedOp_one_iff d f).mp hP m 0
  rw [Int.cast_zero, sub_zero, add_zero] at h; linear_combination h
/-- For `CharZero K`, any averaging `wittShiftedOp K 0 f` on $\mathcal{V}^1$ has
$f(m) \in \{0, f(0)\}$ for $m \neq 0$. -/
theorem wittShiftedOp_one_zero_apply_eq_zero_or_apply_zero [CharZero K] {f : ℤ → K}
    (hP : HomBracket.IsAveragingOp (wittBracket K 1) (wittTwist K 1) (wittShiftedOp K 0 f))
    {m : ℤ} (hm : m ≠ 0) : f m = 0 ∨ f m = f 0 := by
  have h := wittShiftedOp_one_apply_zero_eq hP m
  rw [Int.cast_zero, add_zero, ← mul_sub] at h
  rcases mul_eq_zero.mp h with hfm | hsub
  · exact Or.inl hfm
  · exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination hsub : (m : K) * (f 0 - f m) = 0)).resolve_left
      (Int.cast_ne_zero.mpr hm))).symm

private theorem mul_eq_iff_indicator_addSubgroup (f : ℤ → K) :
    (∀ {m n : ℤ}, m ≠ n → f m * f n = f m * f (m + n)) ↔
      ∃ (c : K) (S : AddSubgroup ℤ),
        ∀ m : ℤ, f m = @ite _ (m ∈ S) (Classical.propDecidable _) c 0 := by
  classical
  refine ⟨fun hmul ↦ ?_, fun ⟨c, S, hf⟩ m n _ ↦ ?_⟩
  · by_cases hex : ∃ m₀ : ℤ, m₀ ≠ 0 ∧ f m₀ ≠ 0
    · rcases hex with ⟨m₀, hm₀, hfm₀⟩
      obtain ⟨S, -, -, -, hf_eq⟩ := indicator_addSubgroup_of_mul_eq hmul hm₀ hfm₀
      exact ⟨f 0, S, hf_eq⟩
    · push Not at hex; refine ⟨f 0, ⊥, fun m ↦ ?_⟩; rw [AddSubgroup.mem_bot]
      by_cases hm : m = 0 <;> simp [hm, hex]
  · rw [hf m, hf n, hf (m + n)]; by_cases hm : m ∈ S <;> simp [hm, S.add_mem_cancel_left]
/-- Subgroup-indicator classification of degree-$0$ averaging operators on $\mathcal{V}^1$. -/
theorem isAveragingOp_wittShiftedOp_one_zero_iff [CharZero K] (f : ℤ → K) :
    HomBracket.IsAveragingOp (wittBracket K 1) (wittTwist K 1) (wittShiftedOp K 0 f) ↔
      ∃ (c : K) (S : AddSubgroup ℤ),
        ∀ m : ℤ, f m = @ite _ (m ∈ S) (Classical.propDecidable _) c 0 := by
  rw [isAveragingOp_wittShiftedOp_one_iff 0 f, ← mul_eq_iff_indicator_addSubgroup]
  refine ⟨fun h m n hmn ↦ ?_, fun h m n ↦ ?_⟩
  · have h0 := h m n; rw [Int.cast_zero, add_zero, ← sub_mul] at h0
    linear_combination (mul_eq_zero.mp (by linear_combination h0 :
      ((m : K) - (n : K)) * (f m * (f n - f (m + n))) = 0)).resolve_left
      (sub_ne_zero.mpr (Int.cast_injective.ne hmn))
  · rw [Int.cast_zero, add_zero]
    by_cases hmn : m = n
    · subst hmn; ring
    · linear_combination ((m : K) - (n : K)) * h hmn

private theorem isAveragingOp_wittShiftedOp_one_single (d : ℤ) (ν : K) :
    HomBracket.IsAveragingOp (wittBracket K 1) (wittTwist K 1)
      (wittShiftedOp K d (fun m ↦ if m + d = 0 then ν else 0)) := by
  rw [isAveragingOp_wittShiftedOp_one_iff]; intro m n
  by_cases hmd : m + d = 0
  · simp only [hmd, ↓reduceIte]; rw [show m = -d by omega]
    have h1 : (if n + d = 0 then ν else 0) * (((-d : ℤ) : K) - (n : K)) = 0 := by
      by_cases hnd : n + d = 0
      · rw [show n = -d by omega]; simp
      · simp [hnd]
    have h2 : (if -d + n + d = 0 then ν else 0) * (((-d : ℤ) : K) - (n : K) + (d : K)) = 0 := by
      rw [show -d + n + d = n by omega]; by_cases hn0 : n = 0 <;> simp [hn0]
    rw [h1, h2, sub_self, mul_zero]
  · simp [hmd]
/-- For $d \neq 0$ and $f(0) = 0$, `wittShiftedOp K d f` is averaging on $\mathcal{V}^1$ iff
$f(m) = \nu \delta_{m + d, 0}$. -/
theorem isAveragingOp_wittShiftedOp_one_of_ne_zero_of_apply_zero [CharZero K] {d : ℤ}
    (hd : d ≠ 0) {f : ℤ → K} (hf0 : f 0 = 0) :
    HomBracket.IsAveragingOp (wittBracket K 1) (wittTwist K 1) (wittShiftedOp K d f) ↔
      ∃ ν : K, ∀ m : ℤ, f m = if m + d = 0 then ν else 0 := by
  refine ⟨fun hP ↦ ⟨f (-d), fun m ↦ ?_⟩, fun ⟨ν, hν⟩ ↦
    funext hν ▸ isAveragingOp_wittShiftedOp_one_single d ν⟩
  by_cases hm0 : m = 0
  · subst hm0; simp [hd, hf0]
  · by_cases hmd : m + d = 0
    · rw [show m = -d by omega]; simp
    · simp only [hmd, ↓reduceIte]
      have h := wittShiftedOp_one_apply_zero_eq hP m; rw [hf0, mul_zero, zero_sub] at h
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp (by push_cast; linear_combination -h :
        (((m + d : ℤ) : K)) * (f m * f m) = 0)).resolve_left (Int.cast_ne_zero.mpr hmd))
/-- Every degree-$d$ ($d \neq 0$) averaging operator `wittShiftedOp K d f` on $\mathcal{V}^1$
satisfies $f(0) = 0$. -/
theorem wittShiftedOp_apply_zero_eq_zero_of_ne_zero [CharZero K] {d : ℤ} (hd : d ≠ 0) {f : ℤ → K}
    (hP : HomBracket.IsAveragingOp (wittBracket K 1) (wittTwist K 1) (wittShiftedOp K d f)) :
    f 0 = 0 := by
  have h := wittShiftedOp_one_apply_zero_eq hP 0
  rw [Int.cast_zero, zero_mul, zero_add, zero_sub] at h
  have hsq : (d : K) * (f 0 * f 0) = 0 := by linear_combination -h
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left (Int.cast_ne_zero.mpr hd))
/-- No `wittShiftedOp K d f` with $d \neq 0$ and $f(0) \neq 0$ is averaging on $\mathcal{V}^1$. -/
theorem not_isAveragingOp_wittShiftedOp_one_of_ne_zero_of_apply_zero_ne [CharZero K] {d : ℤ}
    (hd : d ≠ 0) {f : ℤ → K} (hf0 : f 0 ≠ 0) :
    ¬ HomBracket.IsAveragingOp (wittBracket K 1) (wittTwist K 1) (wittShiftedOp K d f) :=
  fun hP ↦ hf0 (wittShiftedOp_apply_zero_eq_zero_of_ne_zero hd hP)
/-- Complete classification of nonzero-degree ($d \neq 0$) averaging operators on
$\mathcal{V}^1$. -/
theorem isAveragingOp_wittShiftedOp_one_ne_zero_iff [CharZero K] {d : ℤ} (hd : d ≠ 0)
    (f : ℤ → K) :
    HomBracket.IsAveragingOp (wittBracket K 1) (wittTwist K 1) (wittShiftedOp K d f) ↔
      ∃ ν : K, ∀ m : ℤ, f m = if m + d = 0 then ν else 0 :=
  ⟨fun hP ↦ (isAveragingOp_wittShiftedOp_one_of_ne_zero_of_apply_zero hd
    (wittShiftedOp_apply_zero_eq_zero_of_ne_zero hd hP)).mp hP,
    fun h ↦ (isAveragingOp_wittShiftedOp_one_of_ne_zero_of_apply_zero hd
      (by rcases h with ⟨ν, hν⟩; simpa [hd] using hν 0)).mpr h⟩

/-! ### Case 2 ($q \neq 1$ and $q^d = 1$): exact root-of-unity & subgroup classification -/

private theorem isAveragingOp_wittShiftedOp_of_ne_one_iff_mul {q : K} (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) {d : ℤ} (hqd : q ^ d = 1) (f : ℤ → K) :
    HomBracket.IsAveragingOp (wittBracket K q) (wittTwist K q) (wittShiftedOp K d f) ↔
      ∀ {m n : ℤ}, q ^ (m - n) ≠ 1 → f m * f n = f m * f (m + n) := by
  rw [isAveragingOp_wittShiftedOp_iff hq0 d f, and_iff_right (Or.inr hqd)]
  refine ⟨fun h m n hmn ↦ ?_, fun h m n ↦ ?_⟩
  · have h0 := h m n; rw [qBrace_sub_of_zpow_eq_one hq0 hq1 hqd n, ← sub_mul] at h0
    linear_combination (mul_eq_zero.mp (by linear_combination h0 :
      (f m * (f n - f (m + n))) * (qBrace q m - qBrace q n) = 0)).resolve_right
      (sub_ne_zero.mpr (mt (qBrace_eq_iff hq0 hq1 m n).mp hmn))
  · rw [qBrace_sub_of_zpow_eq_one hq0 hq1 hqd n]
    by_cases hmn : q ^ (m - n) = 1
    · rw [(qBrace_eq_iff hq0 hq1 m n).mpr hmn, sub_self, mul_zero, mul_zero, sub_self, mul_zero]
    · linear_combination (qBrace q m - qBrace q n) * h hmn
/-- Classification of degree-$d$ averaging operators on $\mathcal{V}^q$ ($q \neq 0, 1$,
$q^d = 1$). -/
theorem isAveragingOp_wittShiftedOp_of_ne_one_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {d : ℤ}
    (hqd : q ^ d = 1) (f : ℤ → K) :
    HomBracket.IsAveragingOp (wittBracket K q) (wittTwist K q) (wittShiftedOp K d f) ↔
      (∀ m : ℤ, q ^ m ≠ 1 → f m = 0) ∨
        ∃ (c : K) (S : Set ℤ), c ≠ 0 ∧ 0 ∈ S ∧ (∃ m₀ ∈ S, q ^ m₀ ≠ 1) ∧
          (∀ m ∈ S, ∀ n : ℤ, q ^ (m - n) ≠ 1 → (n ∈ S ↔ m + n ∈ S)) ∧
          ∀ m : ℤ, f m = @ite _ (m ∈ S) (Classical.propDecidable _) c 0 := by
  classical
  rw [isAveragingOp_wittShiftedOp_of_ne_one_iff_mul hq0 hq1 hqd f]
  refine ⟨fun hmul ↦ ?_, ?_⟩
  · by_cases hall : ∀ m : ℤ, q ^ m ≠ 1 → f m = 0
    · exact Or.inl hall
    · push Not at hall; rcases hall with ⟨m₀, hqm₀, hfm₀⟩
      have hc0 : f 0 = f m₀ :=
        mul_left_cancel₀ hfm₀ (by simpa using hmul (m := m₀) (n := 0) (by simpa using hqm₀))
      set c := f 0; have hc : c ≠ 0 := hc0.symm ▸ hfm₀
      have hval_ne : ∀ {k : ℤ}, q ^ k ≠ 1 → f k ≠ 0 → f k = c := fun {k} hqk hfk ↦
        (mul_left_cancel₀ hfk (by simpa using hmul (m := k) (n := 0) (by simpa using hqk))).symm
      have hval_all : ∀ {k : ℤ}, f k ≠ 0 → f k = c := fun {k} hfk ↦ by
        by_cases hqk : q ^ k = 1
        · have heq : f k = f (m₀ + k) := mul_left_cancel₀ hfm₀
            (hmul (by rw [zpow_sub₀ hq0, hqk, div_one]; exact hqm₀))
          exact heq.trans (hval_ne (by rw [zpow_add₀ hq0, hqk, mul_one]; exact hqm₀) (heq ▸ hfk))
        · exact hval_ne hqk hfk
      let S : Set ℤ := {k : ℤ | f k ≠ 0}
      refine Or.inr ⟨c, S, hc, hc, ⟨m₀, hfm₀, hqm₀⟩, fun m hm n hmn ↦ ?_, fun m ↦ ?_⟩
      · change f n ≠ 0 ↔ f (m + n) ≠ 0; rw [mul_left_cancel₀ hm (hmul hmn)]
      · by_cases hm : m ∈ S
        · simp only [hm, ↓reduceIte]; exact hval_all hm
        · simp only [hm, ↓reduceIte]; exact not_not.mp hm
  · rintro (hall | ⟨c, S, -, -, -, hS, hf⟩) m n hmn
    · by_cases hqm : q ^ m = 1
      · have hqn : q ^ n ≠ 1 := fun hqn ↦
          hmn (by rw [zpow_sub₀ hq0, hqm, hqn, div_self one_ne_zero])
        simp [hall n hqn, hall (m + n) (by rw [zpow_add₀ hq0, hqm, one_mul]; exact hqn)]
      · simp [hall m hqm]
    · rw [hf m, hf n, hf (m + n)]
      by_cases hm : m ∈ S
      · have hiff := hS m hm n hmn; split_ifs <;> tauto
      · simp [hm]
/-- Non-root-of-unity case ($q \neq 0$ and $\forall m \neq 0,\; q^m \neq 1$) at $d = 0$. -/
theorem isAveragingOp_wittShiftedOp_of_zpow_ne_one_iff {q : K} (hq0 : q ≠ 0)
    (hgen : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (f : ℤ → K) :
    HomBracket.IsAveragingOp (wittBracket K q) (wittTwist K q) (wittShiftedOp K 0 f) ↔
      ∃ (c : K) (S : AddSubgroup ℤ),
        ∀ m : ℤ, f m = @ite _ (m ∈ S) (Classical.propDecidable _) c 0 := by
  rw [isAveragingOp_wittShiftedOp_of_ne_one_iff_mul hq0 (by simpa using hgen 1 one_ne_zero)
    (zpow_zero q) f, ← mul_eq_iff_indicator_addSubgroup]
  exact ⟨fun h _ _ hmn ↦ h (hgen _ (sub_ne_zero.mpr hmn)),
    fun h _ _ hqmn ↦ h fun hmn ↦ hqmn (by simp [hmn])⟩

/-! ### Explicit operator families $P_d^1, P_d^2, P_d^3$ and complete averaging criteria -/

variable (K) in
/-- Operator family $P_d^1$: $L_m \mapsto (\beta + \nu \delta_{m + 2d, 0}) L_{m + d}$. -/
noncomputable def paperWittOp1 (d : ℤ) (β ν : K) : Module.End K (WittSpace K) :=
  wittShiftedOp K d fun k ↦ β + if k + d = 0 then ν else 0
@[simp, grind =] theorem paperWittOp1_L (d : ℤ) (β ν : K) (m : ℤ) :
    paperWittOp1 K d β ν (wittL m) = (β + if m + 2 * d = 0 then ν else 0) • wittL (m + d) := by
  rw [paperWittOp1, wittShiftedOp_L, show m + d + d = m + 2 * d by omega]
variable (K) in
/-- Family $P_d^2$: $L_m \mapsto \mu \frac{m+d}{m+2d} \gamma \delta_{m+2d \neq 0} L_{m+d}$. -/
noncomputable def paperWittOp2 (d : ℤ) (μ γ : K) : Module.End K (WittSpace K) :=
  wittShiftedOp K d fun k ↦ if k + d = 0 then 0 else μ * ((k : K) / ((k : K) + (d : K))) * γ
@[simp, grind =] theorem paperWittOp2_L (d : ℤ) (μ γ : K) (m : ℤ) :
    paperWittOp2 K d μ γ (wittL m) =
      (if m + 2 * d = 0 then 0
        else μ * (((m : K) + (d : K)) / ((m : K) + 2 * (d : K))) * γ) • wittL (m + d) := by
  rw [paperWittOp2, wittShiftedOp_L, show m + d + d = m + 2 * d by omega, Int.cast_add,
    show (m : K) + (d : K) + (d : K) = (m : K) + 2 * (d : K) by ring]
variable (K) in
/-- Operator family $P_d^3$: $L_m \mapsto (\beta + \nu \delta_{q^m, 1}) L_{m + d}$. -/
noncomputable def paperWittOp3 (q : K) (d : ℤ) (β ν : K) : Module.End K (WittSpace K) :=
  wittShiftedOp K d fun k ↦ β + @ite _ (q ^ (k - d) = 1) (Classical.propDecidable _) ν 0
@[simp, grind =] theorem paperWittOp3_L (q : K) (d : ℤ) (β ν : K) (m : ℤ) :
    paperWittOp3 K q d β ν (wittL m) =
      (β + @ite _ (q ^ m = 1) (Classical.propDecidable _) ν 0) • wittL (m + d) := by
  rw [paperWittOp3, wittShiftedOp_L, add_sub_cancel_right]

/-- `paperWittOp1 K d β ν` is averaging iff $\beta = 0$ or $(d = 0 \land \nu = 0)$. -/
theorem isAveragingOp_paperWittOp1_iff [CharZero K] (d : ℤ) (β ν : K) :
    HomBracket.IsAveragingOp (wittBracket K 1) (wittTwist K 1) (paperWittOp1 K d β ν) ↔
      β = 0 ∨ (d = 0 ∧ ν = 0) := by
  rw [paperWittOp1]
  by_cases hd : d = 0
  · subst hd; simp only [true_and]; refine ⟨fun hP ↦ ?_, ?_⟩
    · rcases wittShiftedOp_one_zero_apply_eq_zero_or_apply_zero hP one_ne_zero with h1 | h10
      · exact Or.inl (by simpa using h1)
      · simp only [add_zero, one_ne_zero, ↓reduceIte] at h10
        exact Or.inr (by linear_combination -h10)
    · rintro (rfl | rfl) <;> rw [isAveragingOp_wittShiftedOp_one_zero_iff]
      · exact ⟨ν, ⊥, fun m ↦ by simp [AddSubgroup.mem_bot]⟩
      · exact ⟨β, ⊤, fun m ↦ by simp⟩
  · rw [isAveragingOp_wittShiftedOp_one_ne_zero_iff hd]; simp only [hd, false_and, or_false]
    exact ⟨fun ⟨_, hν'⟩ ↦ by simpa [hd] using hν' 0, fun hβ ↦ ⟨ν, fun m ↦ by simp [hβ]⟩⟩
/-- For $\mu \in \{0, 1\}$ and $\gamma \neq 0$, `paperWittOp2` is averaging iff $\mu = 0$. -/
theorem isAveragingOp_paperWittOp2_iff [CharZero K] (d : ℤ) {μ γ : K}
    (hμ : μ = 0 ∨ μ = 1) (hγ : γ ≠ 0) :
    HomBracket.IsAveragingOp (wittBracket K 1) (wittTwist K 1) (paperWittOp2 K d μ γ) ↔
      μ = 0 := by
  refine ⟨fun hP ↦ ?_, fun h0 ↦ ?_⟩
  · rcases hμ with rfl | rfl
    · rfl
    · exfalso; rw [paperWittOp2] at hP
      by_cases hd : d = 0
      · subst hd
        let g : ℤ → K := fun k ↦ if k + 0 = 0 then 0 else 1 * ((k : K) / ((k : K) + (0 : ℤ))) * γ
        have hg1 : g 1 = γ := by simp [g]
        have hgm1 : g (-1) = γ := by simp [g]
        have h := (isAveragingOp_wittShiftedOp_one_iff 0 g).mp hP 1 (-1)
        rw [add_neg_cancel, hg1, hgm1, show g 0 = 0 by simp [g]] at h
        exact hγ (mul_self_eq_zero.mp ((mul_eq_zero.mp
          (by push_cast at h; linear_combination h : (2 : K) * (γ * γ) = 0)).resolve_left
          two_ne_zero))
      · obtain ⟨ν', hν'⟩ := (isAveragingOp_wittShiftedOp_one_ne_zero_iff hd _).mp hP
        have h2d : d + d ≠ 0 := by omega
        have hdd := hν' d; simp only [h2d, ↓reduceIte, one_mul] at hdd
        exact mul_ne_zero (div_ne_zero (Int.cast_ne_zero.mpr hd) (by exact_mod_cast h2d)) hγ hdd
  · subst h0; rw [show paperWittOp2 K d 0 γ = 0 from witt_ext_L fun m ↦ by simp]
    exact HomBracket.isAveragingOp_zero _ _
/-- For $q \neq 0, 1$ and $q^d = 1$, `paperWittOp3` is averaging iff $\beta = 0 \lor \nu = 0$. -/
theorem isAveragingOp_paperWittOp3_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {d : ℤ}
    (hqd : q ^ d = 1) (β ν : K) :
    HomBracket.IsAveragingOp (wittBracket K q) (wittTwist K q) (paperWittOp3 K q d β ν) ↔
      β = 0 ∨ ν = 0 := by
  have heq : paperWittOp3 K q d β ν =
      wittShiftedOp K d (fun k ↦ β + @ite _ (q ^ k = 1) (Classical.propDecidable _) ν 0) := by
    rw [paperWittOp3, wittShiftedOp_inj]; funext k
    have hiff : q ^ (k - d) = 1 ↔ q ^ k = 1 := by rw [zpow_sub₀ hq0, hqd, div_one]
    congr 1; split_ifs <;> tauto
  rw [heq]; refine ⟨fun hP ↦ ?_, ?_⟩
  · have h := (isAveragingOp_wittShiftedOp_of_ne_one_iff_mul hq0 hq1 hqd _).mp hP
      (m := 1) (n := 0) (by simpa using hq1)
    simp only [zpow_one, hq1, zpow_zero, ↓reduceIte, add_zero] at h
    exact mul_eq_zero.mp (by linear_combination h : β * ν = 0)
  · rintro (rfl | rfl) <;> rw [isAveragingOp_wittShiftedOp_of_ne_one_iff hq0 hq1 hqd]
    · exact Or.inl fun m hm ↦ by simp [hm]
    · by_cases hβ : β = 0
      · subst hβ; exact Or.inl fun _ _ ↦ by simp
      · exact Or.inr ⟨β, Set.univ, hβ, trivial, ⟨1, trivial, by simpa using hq1⟩,
          fun _ _ _ _ ↦ by simp, fun m ↦ by simp⟩
/-- Master classification of degree-$d$ averaging operators on $\mathcal{V}^q$ ($q \neq 0$). -/
theorem isAveragingOp_of_isHomogeneousOp_witt_iff [CharZero K] {q : K} (hq0 : q ≠ 0) {d : ℤ}
    {P : Module.End K (WittSpace K)} (hP : HomBracket.IsHomogeneousOp (wittPiece K) P d) :
    HomBracket.IsAveragingOp (wittBracket K q) (wittTwist K q) P ↔
      P = 0 ∨
      (q = 1 ∧ d = 0 ∧ ∃ (c : K) (S : AddSubgroup ℤ),
        P = wittShiftedOp K 0 (fun m ↦ @ite _ (m ∈ S) (Classical.propDecidable _) c 0)) ∨
      (q = 1 ∧ d ≠ 0 ∧ ∃ ν : K, P = paperWittOp1 K d 0 ν) ∨
      (q ≠ 1 ∧ q ^ d = 1 ∧ ∃ f : ℤ → K, P = wittShiftedOp K d f ∧
        ((∀ m : ℤ, q ^ m ≠ 1 → f m = 0) ∨
          ∃ (c : K) (S : Set ℤ), c ≠ 0 ∧ 0 ∈ S ∧ (∃ m₀ ∈ S, q ^ m₀ ≠ 1) ∧
            (∀ m ∈ S, ∀ n : ℤ, q ^ (m - n) ≠ 1 → (n ∈ S ↔ m + n ∈ S)) ∧
            ∀ m : ℤ, f m = @ite _ (m ∈ S) (Classical.propDecidable _) c 0)) := by
  obtain ⟨f, rfl, -⟩ := eq_wittShiftedOp_of_isHomogeneousOp hP
  refine ⟨fun havg ↦ ?_, ?_⟩
  · by_cases hzero : wittShiftedOp K d f = 0
    · exact Or.inl hzero
    · have hqd : q ^ d = 1 := zpow_eq_one_of_isAveragingOp_wittShiftedOp hq0 havg hzero
      by_cases hq1 : q = 1
      · subst hq1; by_cases hd0 : d = 0
        · subst hd0; obtain ⟨c, S, hf⟩ := (isAveragingOp_wittShiftedOp_one_zero_iff f).mp havg
          exact Or.inr (Or.inl ⟨rfl, rfl, c, S, wittShiftedOp_inj.mpr (funext hf)⟩)
        · obtain ⟨ν, hf⟩ := (isAveragingOp_wittShiftedOp_one_ne_zero_iff hd0 f).mp havg
          refine Or.inr (Or.inr (Or.inl ⟨rfl, hd0, ν, ?_⟩))
          rw [paperWittOp1, wittShiftedOp_inj]; exact funext fun k ↦ by simpa using hf k
      · exact Or.inr (Or.inr (Or.inr ⟨hq1, hqd, f, rfl,
          (isAveragingOp_wittShiftedOp_of_ne_one_iff hq0 hq1 hqd f).mp havg⟩))
  · rintro (hzero | ⟨rfl, rfl, c, S, heq⟩ | ⟨rfl, _, ν, heq⟩ | ⟨hq1, hqd, _, heq, hg⟩)
    · rw [hzero]; exact HomBracket.isAveragingOp_zero _ _
    · rw [heq, isAveragingOp_wittShiftedOp_one_zero_iff]; exact ⟨c, S, fun _ ↦ rfl⟩
    · rw [heq, isAveragingOp_paperWittOp1_iff]; exact Or.inl rfl
    · rw [heq, isAveragingOp_wittShiftedOp_of_ne_one_iff hq0 hq1 hqd]; exact hg

/-! ### Induced Hom-Leibniz brackets and multiplicativity -/

private noncomputable def mkWittBilin (c : ℤ → ℤ → K) :
    WittSpace K →ₗ[K] WittSpace K →ₗ[K] WittSpace K :=
  (wittBasis K).constr K fun m ↦ (wittBasis K).constr K fun n ↦ c m n • wittL (m + n)
private theorem mkWittBilin_L (c : ℤ → ℤ → K) (m n : ℤ) :
    mkWittBilin c (wittL m) (wittL n) = c m n • wittL (m + n) := by
  rw [mkWittBilin, ← wittBasis_apply K m, ← wittBasis_apply K n,
    (wittBasis K).constr_basis, (wittBasis K).constr_basis]

variable (K) in
/-- First printed bracket $\{L_m, L_n\}^1 = (\beta + \nu \delta_{m + d, 0})(m - n) L_{m+n}$. -/
noncomputable def paperWittLeibniz1 (d : ℤ) (β ν : K) :
    WittSpace K →ₗ[K] WittSpace K →ₗ[K] WittSpace K :=
  mkWittBilin fun m n ↦ (β + if m + d = 0 then ν else 0) * ((m : K) - (n : K))
@[simp, grind =] theorem paperWittLeibniz1_L (d : ℤ) (β ν : K) (m n : ℤ) :
    paperWittLeibniz1 K d β ν (wittL m) (wittL n) =
      ((β + if m + d = 0 then ν else 0) * ((m : K) - (n : K))) • wittL (m + n) :=
  mkWittBilin_L _ m n
variable (K) in
/-- Second printed bracket
$\{L_m, L_n\}^2 = \mu \frac{m}{m + d} \gamma \delta_{m + d \neq 0} (m - n) L_{m+n}$. -/
noncomputable def paperWittLeibniz2 (d : ℤ) (μ γ : K) :
    WittSpace K →ₗ[K] WittSpace K →ₗ[K] WittSpace K :=
  mkWittBilin fun m n ↦
    (if m + d = 0 then 0 else μ * ((m : K) / ((m : K) + (d : K))) * γ) * ((m : K) - (n : K))
@[simp, grind =] theorem paperWittLeibniz2_L (d : ℤ) (μ γ : K) (m n : ℤ) :
    paperWittLeibniz2 K d μ γ (wittL m) (wittL n) =
      ((if m + d = 0 then 0 else μ * ((m : K) / ((m : K) + (d : K))) * γ) *
        ((m : K) - (n : K))) • wittL (m + n) :=
  mkWittBilin_L _ m n
variable (K) in
/-- Third printed bracket
$\{L_m, L_n\}^3 = (\beta + \nu \delta_{q^m, 1})(\{m\}_q - \{n\}_q) L_{m+n}$. -/
noncomputable def paperWittLeibniz3 (q β ν : K) :
    WittSpace K →ₗ[K] WittSpace K →ₗ[K] WittSpace K :=
  mkWittBilin fun m n ↦
    (β + @ite _ (q ^ m = 1) (Classical.propDecidable _) ν 0) * (qBrace q m - qBrace q n)
@[simp, grind =] theorem paperWittLeibniz3_L (q β ν : K) (m n : ℤ) :
    paperWittLeibniz3 K q β ν (wittL m) (wittL n) =
      ((β + @ite _ (q ^ m = 1) (Classical.propDecidable _) ν 0) *
        (qBrace q m - qBrace q n)) • wittL (m + n) :=
  mkWittBilin_L _ m n

/-- At $d = 0$, the induced bracket of `paperWittOp1 K 0 β ν` is `paperWittLeibniz1 K 0 β ν`. -/
theorem averagingBracket_paperWittOp1_zero_eq (β ν : K) :
    HomBracket.averagingBracket (wittBracket K 1) (paperWittOp1 K 0 β ν) =
      paperWittLeibniz1 K 0 β ν := witt_ext_L₂ fun m n ↦ by simp [smul_smul]
/-- At $d = 0$, the induced bracket of `paperWittOp2 K 0 μ γ` is `paperWittLeibniz2 K 0 μ γ`. -/
theorem averagingBracket_paperWittOp2_zero_eq (μ γ : K) :
    HomBracket.averagingBracket (wittBracket K 1) (paperWittOp2 K 0 μ γ) =
      paperWittLeibniz2 K 0 μ γ :=
  witt_ext_L₂ fun m n ↦ by by_cases hm : m = 0 <;> simp [hm, smul_smul]
/-- At $d = 0$, the induced bracket of `paperWittOp3 K q 0 β ν` is `paperWittLeibniz3 K q β ν`. -/
theorem averagingBracket_paperWittOp3_zero_eq (q β ν : K) :
    HomBracket.averagingBracket (wittBracket K q) (paperWittOp3 K q 0 β ν) =
      paperWittLeibniz3 K q β ν := witt_ext_L₂ fun m n ↦ by simp [smul_smul]

/-- Every averaging operator `P` on $\mathcal{V}^q$ ($q \neq 0$) induces a Hom-Leibniz algebra. -/
theorem isHomLeibniz_averagingBracket_witt {q : K} (hq0 : q ≠ 0) {P : Module.End K (WittSpace K)}
    (hP : HomBracket.IsAveragingOp (wittBracket K q) (wittTwist K q) P) :
    HomBracket.IsHomLeibniz (HomBracket.averagingBracket (wittBracket K q) P) (wittTwist K q) :=
  @HomBracket.IsAveragingOp.isHomLeibniz_averagingBracket K (WittSpace K) _ _ _
    (wittBracket K q) (wittTwist K q) P (isHomLie_witt hq0).toIsHomLeibniz hP
/-- When $\beta = 0$ or $(d = 0 \land \nu = 0)$, the induced bracket of `paperWittOp1` is
Hom-Leibniz. -/
theorem isHomLeibniz_averagingBracket_paperWittOp1 [CharZero K] {d : ℤ} {β ν : K}
    (h : β = 0 ∨ (d = 0 ∧ ν = 0)) :
    HomBracket.IsHomLeibniz
      (HomBracket.averagingBracket (wittBracket K 1) (paperWittOp1 K d β ν)) (wittTwist K 1) :=
  isHomLeibniz_averagingBracket_witt one_ne_zero ((isAveragingOp_paperWittOp1_iff d β ν).mpr h)
/-- When $q \neq 0, 1$, $q^d = 1$, and $\beta = 0 \lor \nu = 0$, the induced bracket of
`paperWittOp3` is Hom-Leibniz. -/
theorem isHomLeibniz_averagingBracket_paperWittOp3 {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {d : ℤ}
    (hqd : q ^ d = 1) {β ν : K} (h : β = 0 ∨ ν = 0) :
    HomBracket.IsHomLeibniz
      (HomBracket.averagingBracket (wittBracket K q) (paperWittOp3 K q d β ν)) (wittTwist K q) :=
  isHomLeibniz_averagingBracket_witt hq0 ((isAveragingOp_paperWittOp3_iff hq0 hq1 hqd β ν).mpr h)
/-- For $q \neq 0, 1$ and $\beta = 0 \lor \nu = 0$, `paperWittLeibniz3 K q β ν` is Hom-Leibniz. -/
theorem isHomLeibniz_paperWittLeibniz3 {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {β ν : K}
    (h : β = 0 ∨ ν = 0) :
    HomBracket.IsHomLeibniz (paperWittLeibniz3 K q β ν) (wittTwist K q) :=
  averagingBracket_paperWittOp3_zero_eq q β ν ▸
    isHomLeibniz_averagingBracket_paperWittOp3 hq0 hq1 (zpow_zero q) h

variable (K) in
/-- At $q = 1$, `wittTwist K 1` equals `(2 : K) • LinearMap.id`. -/
theorem wittTwist_one_eq : wittTwist K 1 = (2 : K) • LinearMap.id :=
  witt_ext_L fun n ↦ by
    rw [wittTwist_L, one_zpow, LinearMap.smul_apply, LinearMap.id_apply, ← two_smul K]; norm_num
/-- Over `CharZero K`, `B` is multiplicative with respect to `wittTwist K 1` iff `B = 0`. -/
theorem isMultiplicative_wittTwist_one_iff_eq_zero [CharZero K]
    (B : WittSpace K →ₗ[K] WittSpace K →ₗ[K] WittSpace K) :
    HomBracket.IsMultiplicative B (wittTwist K 1) ↔ B = 0 := by
  rw [HomBracket.isMultiplicative_iff, wittTwist_one_eq]
  refine ⟨fun h ↦ LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_, fun h ↦ by simp [h]⟩
  have hxy := h x y
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_smul,
    LinearMap.zero_apply] at hxy ⊢
  rw [← sub_eq_zero, ← sub_smul] at hxy
  exact (smul_eq_zero.mp ((show (2 : K) - 2 * 2 = -2 by ring) ▸ hxy)).resolve_left
    (neg_ne_zero.mpr two_ne_zero)

private theorem mkWittBilin_mul_sub_eq_zero_iff (f : ℤ → K) :
    mkWittBilin (fun m n ↦ f m * ((m : K) - (n : K))) = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun hf ↦ witt_ext_L₂ fun m n ↦ by simp [mkWittBilin_L, hf]⟩
  have hk := LinearMap.congr_fun (LinearMap.congr_fun h (wittL k)) (wittL (k - 1))
  simp only [mkWittBilin_L, LinearMap.zero_apply, witt_smul_L_eq_zero_iff, Pi.zero_apply] at hk ⊢
  push_cast at hk; linear_combination hk
private theorem averagingBracket_witt_one_wittShiftedOp_eq_zero_iff (d : ℤ) (f : ℤ → K) :
    HomBracket.averagingBracket (wittBracket K 1) (wittShiftedOp K d f) = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun hf ↦ witt_ext_L₂ fun m n ↦ by simp [hf]⟩
  have hk := LinearMap.congr_fun (LinearMap.congr_fun h (wittL (k - d))) (wittL (k - 1))
  simp only [HomBracket.averagingBracket_apply, wittShiftedOp_L, sub_add_cancel, map_smul,
    LinearMap.smul_apply, wittBracket_L, qBrace_one, smul_smul, LinearMap.zero_apply,
    witt_smul_L_eq_zero_iff, Pi.zero_apply] at hk ⊢
  push_cast at hk; linear_combination hk
private theorem paperWittOp1_profile_eq_zero_iff (d : ℤ) (β ν : K) :
    (fun k ↦ β + if k + d = 0 then ν else 0) = 0 ↔ β = 0 ∧ ν = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; ext; simp⟩
  have h1 := congrFun h (1 - d); have h2 := congrFun h (-d)
  simp only [Pi.zero_apply, sub_add_cancel, one_ne_zero, neg_add_cancel, ↓reduceIte, add_zero]
    at h1 h2
  exact ⟨h1, by linear_combination h2 - h1⟩
/-- Over any field, `paperWittLeibniz1 K d β ν` vanishes iff $\beta = 0$ and $\nu = 0$. -/
theorem paperWittLeibniz1_eq_zero_iff (d : ℤ) (β ν : K) :
    paperWittLeibniz1 K d β ν = 0 ↔ β = 0 ∧ ν = 0 :=
  (mkWittBilin_mul_sub_eq_zero_iff _).trans (paperWittOp1_profile_eq_zero_iff d β ν)
/-- `paperWittLeibniz1 K d β ν` is multiplicative wrt `wittTwist K 1` iff $\beta = 0 = \nu$. -/
theorem isMultiplicative_paperWittLeibniz1_iff [CharZero K] (d : ℤ) (β ν : K) :
    HomBracket.IsMultiplicative (paperWittLeibniz1 K d β ν) (wittTwist K 1) ↔ β = 0 ∧ ν = 0 :=
  (isMultiplicative_wittTwist_one_iff_eq_zero _).trans (paperWittLeibniz1_eq_zero_iff d β ν)
/-- Induced bracket of `paperWittOp1 K d β ν` is multiplicative iff $\beta = 0$ and $\nu = 0$. -/
theorem isMultiplicative_averagingBracket_paperWittOp1_iff [CharZero K] (d : ℤ) (β ν : K) :
    HomBracket.IsMultiplicative
      (HomBracket.averagingBracket (wittBracket K 1) (paperWittOp1 K d β ν)) (wittTwist K 1) ↔
      β = 0 ∧ ν = 0 :=
  (isMultiplicative_wittTwist_one_iff_eq_zero _).trans
    ((averagingBracket_witt_one_wittShiftedOp_eq_zero_iff d _).trans
      (paperWittOp1_profile_eq_zero_iff d β ν))

private theorem paperWittOp2_profile_eq_zero_iff [CharZero K] (d : ℤ) {μ γ : K} (hγ : γ ≠ 0) :
    (fun k ↦ if k + d = 0 then 0 else μ * ((k : K) / ((k : K) + (d : K))) * γ) = 0 ↔ μ = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; ext; simp⟩
  let m : ℤ := if d = -1 then 2 else 1
  have hm0 : m ≠ 0 := by dsimp [m]; split_ifs <;> omega
  have hmd : m + d ≠ 0 := by dsimp [m]; split_ifs <;> omega
  have hm := congrFun h m; simp only [Pi.zero_apply, hmd, ↓reduceIte] at hm
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hγ)).resolve_right
    (div_ne_zero (Int.cast_ne_zero.mpr hm0) (by exact_mod_cast hmd))
/-- Over characteristic zero ($\gamma \neq 0$), `paperWittLeibniz2 K d μ γ = 0 ↔ μ = 0`. -/
theorem paperWittLeibniz2_eq_zero_iff [CharZero K] (d : ℤ) {μ γ : K} (hγ : γ ≠ 0) :
    paperWittLeibniz2 K d μ γ = 0 ↔ μ = 0 :=
  (mkWittBilin_mul_sub_eq_zero_iff _).trans (paperWittOp2_profile_eq_zero_iff d hγ)
/-- For $\gamma \neq 0$, `paperWittLeibniz2 K d μ γ` is multiplicative iff $\mu = 0$. -/
theorem isMultiplicative_paperWittLeibniz2_iff [CharZero K] (d : ℤ) {μ γ : K} (hγ : γ ≠ 0) :
    HomBracket.IsMultiplicative (paperWittLeibniz2 K d μ γ) (wittTwist K 1) ↔ μ = 0 :=
  (isMultiplicative_wittTwist_one_iff_eq_zero _).trans (paperWittLeibniz2_eq_zero_iff d hγ)
/-- For $\gamma \neq 0$, induced bracket of `paperWittOp2 K d μ γ` is multiplicative iff
$\mu = 0$. -/
theorem isMultiplicative_averagingBracket_paperWittOp2_iff [CharZero K] (d : ℤ) {μ γ : K}
    (hγ : γ ≠ 0) :
    HomBracket.IsMultiplicative
      (HomBracket.averagingBracket (wittBracket K 1) (paperWittOp2 K d μ γ)) (wittTwist K 1) ↔
      μ = 0 :=
  (isMultiplicative_wittTwist_one_iff_eq_zero _).trans
    ((averagingBracket_witt_one_wittShiftedOp_eq_zero_iff d _).trans
      (paperWittOp2_profile_eq_zero_iff d hγ))

/-- For $q \neq 1$, `paperWittLeibniz3 K q β ν` vanishes iff $\beta = 0$ and $\nu = 0$. -/
theorem paperWittLeibniz3_eq_zero_iff {q : K} (hq1 : q ≠ 1) (β ν : K) :
    paperWittLeibniz3 K q β ν = 0 ↔ β = 0 ∧ ν = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; exact witt_ext_L₂ fun _ _ ↦ by simp⟩
  have h01 := LinearMap.congr_fun (LinearMap.congr_fun h (wittL 0)) (wittL 1)
  have h10 := LinearMap.congr_fun (LinearMap.congr_fun h (wittL 1)) (wittL 0)
  simp only [paperWittLeibniz3_L, zpow_zero, zpow_one, hq1, ↓reduceIte, add_zero, qBrace_zero,
    qBrace_one_index, sub_zero, zero_sub, mul_one, mul_neg, LinearMap.zero_apply,
    witt_smul_L_eq_zero_iff, neg_eq_zero] at h01 h10
  exact ⟨h10, by linear_combination h01 - h10⟩
private theorem paperWitt3_mult_scalar_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (β ν : K) :
    (∀ m n : ℤ,
      (β + @ite _ (q ^ m = 1) (Classical.propDecidable _) ν 0) *
        (qBrace q m - qBrace q n) * (1 + q ^ (m + n)) =
      (1 + q ^ m) * (1 + q ^ n) *
        ((β + @ite _ (q ^ m = 1) (Classical.propDecidable _) ν 0) *
          (qBrace q m - qBrace q n))) ↔
      q = -1 ∨ (β = 0 ∧ ν = 0) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hqm1 : q = -1
    · exact Or.inl hqm1
    · have h1q : 1 + q ≠ 0 := fun hz ↦ hqm1 (by linear_combination hz)
      have h01 := h 0 1; have h10 := h 1 0
      simp only [zpow_zero, zpow_one, hq1, ↓reduceIte, add_zero, zero_add, qBrace_zero,
        qBrace_one_index, sub_zero, zero_sub] at h01 h10
      have hβ : β = 0 :=
        (mul_eq_zero.mp (by linear_combination -h10 : β * (1 + q) = 0)).resolve_right h1q
      have hβν : β + ν = 0 :=
        (mul_eq_zero.mp (by linear_combination h01 : (β + ν) * (1 + q) = 0)).resolve_right h1q
      exact Or.inr ⟨hβ, by linear_combination hβν - hβ⟩
  · rintro (rfl | ⟨rfl, rfl⟩) m n
    · rw [qBrace_sub_qBrace_eq hq1, zpow_add₀ hq0]
      have hsq (k : ℤ) : ((-1 : K) ^ k) ^ 2 = 1 := by
        rw [← zpow_natCast _ 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, neg_one_sq,
          one_zpow]
      have hnum : ((-1 : K) ^ n - (-1 : K) ^ m) *
          ((1 + (-1 : K) ^ m * (-1 : K) ^ n) - (1 + (-1 : K) ^ m) * (1 + (-1 : K) ^ n)) = 0 := by
        linear_combination -hsq n + hsq m
      linear_combination (β + @ite _ ((-1 : K) ^ m = 1) (Classical.propDecidable _) ν 0) /
        (1 - (-1 : K)) * hnum
    · simp
/-- For $q \neq 0, 1$, `paperWittLeibniz3 K q β ν` is multiplicative iff $q = -1$ or
$\beta = \nu = 0$. -/
theorem isMultiplicative_paperWittLeibniz3_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (β ν : K) :
    HomBracket.IsMultiplicative (paperWittLeibniz3 K q β ν) (wittTwist K q) ↔
      q = -1 ∨ (β = 0 ∧ ν = 0) := by
  rw [HomBracket.isMultiplicative_iff_basis (wittBasis K), ← paperWitt3_mult_scalar_iff hq0 hq1]
  refine forall₂_congr fun m n ↦ ?_
  simp only [wittBasis_apply, wittTwist_L, paperWittLeibniz3_L, map_smul, LinearMap.smul_apply,
    smul_smul, witt_smul_L_eq_iff]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
/-- For $q \neq 0, 1$ and $q^d = 1$, induced bracket of `paperWittOp3` is multiplicative iff
$q = -1$ or $\beta = \nu = 0$. -/
theorem isMultiplicative_averagingBracket_paperWittOp3_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    {d : ℤ} (hqd : q ^ d = 1) (β ν : K) :
    HomBracket.IsMultiplicative
      (HomBracket.averagingBracket (wittBracket K q) (paperWittOp3 K q d β ν)) (wittTwist K q) ↔
      q = -1 ∨ (β = 0 ∧ ν = 0) := by
  rw [HomBracket.isMultiplicative_iff_basis (wittBasis K), ← paperWitt3_mult_scalar_iff hq0 hq1]
  refine forall₂_congr fun m n ↦ ?_
  simp only [wittBasis_apply, wittTwist_L, HomBracket.averagingBracket_apply, paperWittOp3_L,
    map_smul, LinearMap.smul_apply, wittBracket_L, qBrace_add_of_zpow_eq_one hq0 hq1 hqd,
    smul_smul, show m + d + n = m + n + d by omega, zpow_add₀ hq0 (m + n) d, hqd, mul_one,
    witt_smul_L_eq_iff]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
end ShiftedOperators

/-! ### Concrete counterexamples on `WittSpace ℚ` -/

section Counterexamples

private lemma not_isHomLeibniz_witt_of_ne
    {B : WittSpace ℚ →ₗ[ℚ] WittSpace ℚ →ₗ[ℚ] WittSpace ℚ} (u v w : WittSpace ℚ) (idx : ℤ)
    (hne : B (wittTwist ℚ 1 u) (B v w) idx ≠
      (B (B u v) (wittTwist ℚ 1 w) + B (wittTwist ℚ 1 v) (B u w)) idx) :
    ¬ HomBracket.IsHomLeibniz B (wittTwist ℚ 1) :=
  fun hL ↦ hne (congrArg (· idx) (hL.hom_leibniz u v w))

/-- At $q = 1, d = 0$ on `WittSpace ℚ`, $f(m) = 1 + \delta_{m, 0}$ is not averaging. -/
theorem not_isAveragingOp_witt_one_add_delta :
    ¬ HomBracket.IsAveragingOp (wittBracket ℚ 1) (wittTwist ℚ 1)
        (wittShiftedOp ℚ 0 (fun m : ℤ ↦ 1 + if m = 0 then (1 : ℚ) else 0)) := by
  intro h
  rcases wittShiftedOp_one_zero_apply_eq_zero_or_apply_zero h one_ne_zero with h1 | h10
  · norm_num at h1
  · norm_num at h10
/-- Indicator of $2\mathbb{Z}$ on `WittSpace ℚ`: averaging outside $\beta + \nu \delta_{m, 0}$. -/
theorem isAveragingOp_witt_even_indicator :
    HomBracket.IsAveragingOp (wittBracket ℚ 1) (wittTwist ℚ 1)
      (wittShiftedOp ℚ 0 (fun m : ℤ ↦ if (2 : ℤ) ∣ m then (1 : ℚ) else 0)) ∧
    ¬ ∃ β ν : ℚ, ∀ m : ℤ,
      (if (2 : ℤ) ∣ m then (1 : ℚ) else 0) = β + if m = 0 then ν else 0 := by
  classical
  refine ⟨?_, fun ⟨β, ν, h⟩ ↦ by have h1 := h 1; have h2 := h 2; norm_num at h1 h2; linarith⟩
  rw [isAveragingOp_wittShiftedOp_one_zero_iff]
  exact ⟨1, AddSubgroup.zmultiples (2 : ℤ), fun m ↦ by
    rw [Int.mem_zmultiples_iff]; split_ifs <;> rfl⟩
/-- `paperWittOp2 ℚ 1 1 1` is not an averaging operator on `WittSpace ℚ`. -/
theorem not_isAveragingOp_paperWittOp2_one :
    ¬ HomBracket.IsAveragingOp (wittBracket ℚ 1) (wittTwist ℚ 1) (paperWittOp2 ℚ 1 1 1) := by
  rw [isAveragingOp_paperWittOp2_iff 1 (Or.inr rfl) one_ne_zero]; exact one_ne_zero
/-- `paperWittOp2 ℚ 0 1 1` is not an averaging operator on `WittSpace ℚ`. -/
theorem not_isAveragingOp_paperWittOp2_zero :
    ¬ HomBracket.IsAveragingOp (wittBracket ℚ 1) (wittTwist ℚ 1) (paperWittOp2 ℚ 0 1 1) := by
  rw [isAveragingOp_paperWittOp2_iff 0 (Or.inr rfl) one_ne_zero]; exact one_ne_zero
/-- `paperWittOp3 ℚ (-1) 0 1 1` is not an averaging operator on `WittSpace ℚ`. -/
theorem not_isAveragingOp_paperWittOp3_neg_one_one_one :
    ¬ HomBracket.IsAveragingOp (wittBracket ℚ (-1)) (wittTwist ℚ (-1))
        (paperWittOp3 ℚ (-1) 0 1 1) := by
  rw [isAveragingOp_paperWittOp3_iff (by norm_num) (by norm_num) (zpow_zero (-1 : ℚ))]; norm_num

/-- At $q = -1, d = 0$, $f(m) = m \mathbf{1}_{2\mathbb{Z}}(m)$ is averaging outside
`paperWittOp3`. -/
theorem isAveragingOp_witt_neg_one_nonconst_even :
    let P := wittShiftedOp ℚ 0 (fun m : ℤ ↦ if Even m then (m : ℚ) else 0)
    HomBracket.IsAveragingOp (wittBracket ℚ (-1)) (wittTwist ℚ (-1)) P ∧
      ∀ β ν : ℚ, P ≠ paperWittOp3 ℚ (-1) 0 β ν := by
  classical
  refine ⟨?_, fun β ν h ↦ ?_⟩
  · rw [isAveragingOp_wittShiftedOp_of_ne_one_iff (by norm_num) (by norm_num)
      (zpow_zero (-1 : ℚ))]
    refine Or.inl fun m hm ↦ ?_
    have hnot : ¬ Even m := fun ⟨k, hk⟩ ↦ hm (by rw [hk, ← two_mul, zpow_mul, zpow_two]; norm_num)
    simp [hnot]
  · have h2 := congrArg (· 2) (LinearMap.congr_fun h (wittL 2))
    have h4 := congrArg (· 4) (LinearMap.congr_fun h (wittL 4))
    have hev2 : Even (2 : ℤ) := ⟨1, rfl⟩; have hev4 : Even (4 : ℤ) := ⟨2, rfl⟩
    simp only [wittShiftedOp_L, paperWittOp3_L, add_zero, hev2, hev4, ↓reduceIte,
      Finsupp.smul_apply, wittL_apply, smul_eq_mul, mul_one] at h2 h4
    norm_num at h2 h4; linarith

/-- At $q = -1, d = 0$, $\mathbf{1}_{\{0, 1\}}$ is averaging outside `paperWittOp3`. -/
theorem isAveragingOp_witt_neg_one_zero_one :
    let P := wittShiftedOp ℚ 0 (fun m : ℤ ↦ if m = 0 ∨ m = 1 then (1 : ℚ) else 0)
    HomBracket.IsAveragingOp (wittBracket ℚ (-1)) (wittTwist ℚ (-1)) P ∧
      ∀ β ν : ℚ, P ≠ paperWittOp3 ℚ (-1) 0 β ν := by
  classical
  refine ⟨?_, fun β ν h ↦ ?_⟩
  · rw [isAveragingOp_wittShiftedOp_of_ne_one_iff (by norm_num) (by norm_num)
      (zpow_zero (-1 : ℚ))]
    refine Or.inr ⟨1, {m : ℤ | m = 0 ∨ m = 1}, one_ne_zero, Or.inl rfl,
      ⟨1, Or.inr rfl, by norm_num⟩, fun m hm n hmn ↦ ?_, fun m ↦ by split_ifs <;> simp_all⟩
    rcases hm with rfl | rfl
    · simp
    · have hev : Even n := by
        by_contra hodd; rw [Int.not_even_iff_odd] at hodd; rcases hodd with ⟨k, rfl⟩
        exact hmn (by rw [show 1 - (2 * k + 1) = 2 * (-k) by omega, zpow_mul, zpow_two]; norm_num)
      rcases hev with ⟨k, rfl⟩; simp only [Set.mem_ofPred_eq]; omega
  · have h1 := congrArg (· 1) (LinearMap.congr_fun h (wittL 1))
    have h3 := congrArg (· 3) (LinearMap.congr_fun h (wittL 3))
    simp only [wittShiftedOp_L, paperWittOp3_L, add_zero, Finsupp.smul_apply, wittL_apply,
      smul_eq_mul] at h1 h3
    norm_num at h1 h3; linarith

/-- `paperWittOp1 ℚ 1 0 1` is averaging with Hom-Leibniz induced bracket, whereas
`paperWittLeibniz1 ℚ 1 0 1` fails `IsHomLeibniz`. -/
theorem not_isHomLeibniz_paperWittLeibniz1_one :
    HomBracket.IsAveragingOp (wittBracket ℚ 1) (wittTwist ℚ 1) (paperWittOp1 ℚ 1 0 1) ∧
    HomBracket.IsHomLeibniz
      (HomBracket.averagingBracket (wittBracket ℚ 1) (paperWittOp1 ℚ 1 0 1)) (wittTwist ℚ 1) ∧
    ¬ HomBracket.IsHomLeibniz (paperWittLeibniz1 ℚ 1 0 1) (wittTwist ℚ 1) :=
  ⟨(isAveragingOp_paperWittOp1_iff 1 0 1).mpr (Or.inl rfl),
    isHomLeibniz_averagingBracket_paperWittOp1 (Or.inl rfl),
    not_isHomLeibniz_witt_of_ne (wittL (-1)) (wittL 0) (wittL 1) 0 (by norm_num)⟩
/-- `paperWittLeibniz1 ℚ 0 1 1` fails `HomBracket.IsHomLeibniz` on $(L_1, L_{-1}, L_2)$. -/
theorem not_isHomLeibniz_paperWittLeibniz1_zero_one_one :
    ¬ HomBracket.IsHomLeibniz (paperWittLeibniz1 ℚ 0 1 1) (wittTwist ℚ 1) :=
  not_isHomLeibniz_witt_of_ne (wittL 1) (wittL (-1)) (wittL 2) 2 (by norm_num)
/-- `paperWittLeibniz2 ℚ 0 1 1` fails `HomBracket.IsHomLeibniz` on $(L_1, L_{-1}, L_2)$. -/
theorem not_isHomLeibniz_paperWittLeibniz2 :
    ¬ HomBracket.IsHomLeibniz (paperWittLeibniz2 ℚ 0 1 1) (wittTwist ℚ 1) :=
  not_isHomLeibniz_witt_of_ne (wittL 1) (wittL (-1)) (wittL 2) 2 (by norm_num)
/-- `paperWittLeibniz2 ℚ 1 1 1` fails `HomBracket.IsHomLeibniz` on $(L_1, L_{-2}, L_2)$. -/
theorem not_isHomLeibniz_paperWittLeibniz2_one :
    ¬ HomBracket.IsHomLeibniz (paperWittLeibniz2 ℚ 1 1 1) (wittTwist ℚ 1) :=
  not_isHomLeibniz_witt_of_ne (wittL 1) (wittL (-2)) (wittL 2) 1 (by norm_num)

/-- Degree-shift discrepancy witness at $q = -1$, $d = 2$ on `WittSpace ℚ`:
`averagingBracket` of $P_2^3$ maps $(L_0, L_1) \mapsto -L_3 \neq -L_1$. -/
theorem exists_witt_degree_shift_discrepancy :
    let P := paperWittOp3 ℚ (-1) 2 0 1
    P ≠ 0 ∧ HomBracket.IsHomogeneousOp (wittPiece ℚ) P 2 ∧
      HomBracket.IsAveragingOp (wittBracket ℚ (-1)) (wittTwist ℚ (-1)) P ∧
      HomBracket.averagingBracket (wittBracket ℚ (-1)) P (wittL 0) (wittL 1) = (-1 : ℚ) • wittL 3 ∧
      paperWittLeibniz3 ℚ (-1) 0 1 (wittL 0) (wittL 1) = (-1 : ℚ) • wittL 1 ∧
      HomBracket.averagingBracket (wittBracket ℚ (-1)) P ≠ paperWittLeibniz3 ℚ (-1) 0 1 := by
  dsimp only
  have hP0 : paperWittOp3 ℚ (-1) 2 0 1 ≠ 0 := fun h0 ↦
    wittL_ne_zero (K := ℚ) 2 (by have h := LinearMap.congr_fun h0 (wittL 0); simp at h)
  have hev3 : HomBracket.averagingBracket (wittBracket ℚ (-1))
      (paperWittOp3 ℚ (-1) 2 0 1) (wittL 0) (wittL 1) = (-1 : ℚ) • wittL 3 := by
    rw [HomBracket.averagingBracket_apply, paperWittOp3_L]
    simp [qBrace_two_index, qBrace_one_index]
  have hev1 : paperWittLeibniz3 ℚ (-1) 0 1 (wittL 0) (wittL 1) = (-1 : ℚ) • wittL 1 := by
    simp
  refine ⟨hP0, isHomogeneousOp_wittShiftedOp ℚ 2 _,
    (isAveragingOp_paperWittOp3_iff (by norm_num) (by norm_num) (by norm_num) 0 1).mpr
      (Or.inl rfl),
    hev3, hev1, fun h ↦ ?_⟩
  have h31 := congrArg (· 3) (hev3.symm.trans
    ((LinearMap.congr_fun (LinearMap.congr_fun h (wittL 0)) (wittL 1)).trans hev1))
  simp at h31

end Counterexamples

end QDeformedWitt
end Papers.arxiv_2304_00662
