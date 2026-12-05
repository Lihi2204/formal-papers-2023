/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Béla Nagy and Szilárd Gy. Révész, "On the weighted trigonometric Bojanov-Chebyshev extremal
problem", arXiv:2309.06083 (arXiv:2309.06083v1), https://arxiv.org/abs/2309.06083v1. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2309_06083/README.md. -/

public import PaperLib.Analysis.SumOfTranslates.Homeomorphism
public import PaperLib.Analysis.SumOfTranslates.TorusContinuity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Group.AddCircle

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.Deriv

/-!
# Partial Homeomorphism and Unweighted Torus Homeomorphism for Sum of Translates

This module formalizes Section 6 of Nagy and Révész (`arXiv:2309.06083v1`):

1. **Interval difference homeomorphism under $(PM_0)$ (`thm:diffperiodic`)**:
   `intervalDiffHomeomorph_of_periodicMonotone`, its local bi-Lipschitzness, and unique interval
   equioscillation `existsUnique_intervalEquioscillating_of_periodicMonotone`.
2. **Repaired partial torus difference homeomorphism (`thm:partial-homeo`)**:
   fixing $y_0 = a \in \mathbb{T}$, `partialTorusDiffHomeomorph` maps `partialTorusAdmissible K J a`
   onto $\mathbb{R}^n$ as a locally bi-Lipschitz homeomorphism via reduction to $(K_1, \dots, K_n)$
   with shifted field $J(r + \mathrm{lift}_0(a)) + K_0(r)$, yielding
   `existsUnique_partialTorusEquioscillating`.
3. **Unweighted torus difference homeomorphism (`thm:TLMS-homeo`)**:
   `tlmsDiffHomeomorph` on `tlmsOpenSimplex n`, derived from `partialTorusDiffHomeomorph` at
   $J = 0, a = 0$ via `isStrictConcaveKernel_of_contDiffOn_deriv2_neg`.

## Main declarations

* `Papers.arxiv_2309_06083.intervalDiffHomeomorph_of_periodicMonotone`,
  `Papers.arxiv_2309_06083.locally_lipschitz_intervalDiffHomeomorph_of_periodicMonotone`,
  `Papers.arxiv_2309_06083.locally_lipschitz_intervalDiffHomeomorph_of_periodicMonotone_symm`,
  `Papers.arxiv_2309_06083.existsUnique_intervalEquioscillating_of_periodicMonotone`.
* `Papers.arxiv_2309_06083.partialTorusAdmissible`,
  `Papers.arxiv_2309_06083.partialTorusDiffMap`,
  `Papers.arxiv_2309_06083.partialTorusAdmissible_subset_openTorusSimplex`,
  `Papers.arxiv_2309_06083.partialAdmissibleEquivInterval`,
  `Papers.arxiv_2309_06083.partialTorusDiffHomeomorph`,
  `Papers.arxiv_2309_06083.locally_lipschitz_partialTorusDiffHomeomorph`,
  `Papers.arxiv_2309_06083.locally_lipschitz_partialTorusDiffHomeomorph_symm`,
  `Papers.arxiv_2309_06083.existsUnique_partialTorusEquioscillating`.
* `Papers.arxiv_2309_06083.tlmsOpenSimplex`,
  `Papers.arxiv_2309_06083.isStrictConcaveKernel_of_contDiffOn_deriv2_neg`,
  `Papers.arxiv_2309_06083.finCons_zero_mem_partialTorusAdmissible_iff`,
  `Papers.arxiv_2309_06083.tlmsDiffHomeomorph`.

## Source correspondence

* `main.tex` (`arXiv:2309.06083v1`): Section 6.

## Formalization Notes

* In `thm:partial-homeo` (`main.tex`, lines 2042--2056 of
  `arXiv:2309.06083v1`), the statement omits singularity (`K j 0 = ⊥`) of $K_0, \dots, K_n$,
  whereas the proof (lines 2061, 2064, 2079) uses singularity throughout. We include
  `hKs : ∀ j, SumOfTranslates.IsSingularKernel (K j)` explicitly.
-/

public noncomputable section

open Filter Set
open scoped NNReal Topology

namespace Papers.arxiv_2309_06083

open SumOfTranslates

/-! ### Interval difference homeomorphism under $(PM_0)$ (`thm:diffperiodic`) -/

section DiffPeriodic

variable {n : ℕ} [NeZero n] {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
  (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
  (hKsc : ∀ j, IsStrictConcaveKernel (K j))
  (hPM : ∀ j, HasPeriodizedMonotonicity (K j) 0) (hJ : IsFieldFunOnIcc n J)
  (hJend : (J 0 = ⊥ ∧ Tendsto J (𝓝[>] 0) (𝓝 ⊥)) ∨ (J 1 = ⊥ ∧ Tendsto J (𝓝[<] 1) (𝓝 ⊥)))

include hK hKs hKsc hPM hJ hJend

/-- **Section 6 (`thm:diffperiodic`)**: for strictly concave, singular kernel functions
$K_1, \dots, K_n$ satisfying $(PM_0)$ and an $n$-field $J$ on $[0, 1]$ singular at $0$ or $1$,
`intervalDiffMap K J` is a homeomorphism onto $\mathbb{R}^n$. -/
@[expose] def intervalDiffHomeomorph_of_periodicMonotone :
    ↥(intervalAdmissibleSet K J) ≃ₜ (Fin n → ℝ) :=
  intervalDiffHomeomorph hK hKs hKsc hPM hJ hJend

/-- Forward evaluation of `intervalDiffHomeomorph_of_periodicMonotone`. -/
@[simp] theorem intervalDiffHomeomorph_of_periodicMonotone_apply
    (x : ↥(intervalAdmissibleSet K J)) :
    intervalDiffHomeomorph_of_periodicMonotone hK hKs hKsc hPM hJ hJend x =
      intervalDiffMap K J x.1 := rfl

/-- Inverse evaluation of `intervalDiffHomeomorph_of_periodicMonotone`. -/
@[simp] theorem intervalDiffHomeomorph_of_periodicMonotone_symm_apply (y : Fin n → ℝ) :
    intervalDiffMap K J
        ((intervalDiffHomeomorph_of_periodicMonotone hK hKs hKsc hPM hJ hJend).symm y).1 = y :=
  intervalDiffHomeomorph_symm_apply hK hKs hKsc hPM hJ hJend y

/-- `intervalDiffHomeomorph_of_periodicMonotone` is locally Lipschitz. -/
theorem locally_lipschitz_intervalDiffHomeomorph_of_periodicMonotone :
    LocallyLipschitz (intervalDiffHomeomorph_of_periodicMonotone hK hKs hKsc hPM hJ hJend) :=
  locally_lipschitz_intervalDiffHomeomorph hK hKs hKsc hPM hJ hJend

/-- The inverse of `intervalDiffHomeomorph_of_periodicMonotone` is locally Lipschitz. -/
theorem locally_lipschitz_intervalDiffHomeomorph_of_periodicMonotone_symm :
    LocallyLipschitz
      (intervalDiffHomeomorph_of_periodicMonotone hK hKs hKsc hPM hJ hJend).symm :=
  locally_lipschitz_intervalDiffHomeomorph_symm hK hKs hKsc hPM hJ hJend

/-- Existence and uniqueness of an equioscillating node system under $(PM_0)$ and endpoint
singularity of $J$. -/
theorem existsUnique_intervalEquioscillating_of_periodicMonotone :
    ∃! x : Fin n → ℝ, x ∈ intervalAdmissibleSet K J ∧
      ∀ j k : Fin (n + 1), intervalMax K J x j = intervalMax K J x k :=
  existsUnique_intervalEquioscillating hK hKs hKsc hPM hJ hJend

end DiffPeriodic

/-! ### Partial torus admissible domain, difference map, and interval reduction -/

/-- The partial torus admissible domain
$Y^*(a) = \{y \in \overline{L} \subset \mathbb{T}^{n+1} : y_0 = a,\,
\forall k,\, m_k^*(y) > -\infty\}$. -/
@[expose] def partialTorusAdmissible {n : ℕ} (K : Fin (n + 1) → ℝ → EReal)
    (J : ℝ → EReal) (a : UnitAddCircle) : Set (Fin (n + 1) → UnitAddCircle) :=
  {y ∈ closedTorusSimplex (n + 1) | y 0 = a ∧ ∀ k : Fin (n + 1), torusArcMax K J y k ≠ ⊥}

/-- Unfolding lemma for `partialTorusAdmissible`. -/
theorem partialTorusAdmissible_def {n : ℕ} (K : Fin (n + 1) → ℝ → EReal)
    (J : ℝ → EReal) (a : UnitAddCircle) : partialTorusAdmissible K J a =
      {y ∈ closedTorusSimplex (n + 1) |
        y 0 = a ∧ ∀ k : Fin (n + 1), torusArcMax K J y k ≠ ⊥} := rfl

/-- Membership characterization of `partialTorusAdmissible`. -/
@[simp, grind =] theorem mem_partialTorusAdmissible_iff {n : ℕ}
    {K : Fin (n + 1) → ℝ → EReal} {J : ℝ → EReal} {a : UnitAddCircle}
    {y : Fin (n + 1) → UnitAddCircle} : y ∈ partialTorusAdmissible K J a ↔
      y ∈ closedTorusSimplex (n + 1) ∧ y 0 = a ∧
        ∀ k : Fin (n + 1), torusArcMax K J y k ≠ ⊥ := Iff.rfl

/-- The torus arc-maximum difference map
$\Phi^*(y) = (m_1^*(y) - m_0^*(y), \dots, m_n^*(y) - m_{n-1}^*(y))$. -/
@[expose] def partialTorusDiffMap {n : ℕ} (K : Fin (n + 1) → ℝ → EReal) (J : ℝ → EReal)
    (y : Fin (n + 1) → UnitAddCircle) : Fin n → ℝ :=
  fun k ↦ (torusArcMax K J y k.succ).toReal - (torusArcMax K J y k.castSucc).toReal

/-- Unfolding lemma for `partialTorusDiffMap`. -/
theorem partialTorusDiffMap_def {n : ℕ} (K : Fin (n + 1) → ℝ → EReal) (J : ℝ → EReal)
    (y : Fin (n + 1) → UnitAddCircle) : partialTorusDiffMap K J y =
      fun k ↦ (torusArcMax K J y k.succ).toReal - (torusArcMax K J y k.castSucc).toReal := rfl

/-- Coordinate evaluation of `partialTorusDiffMap`. -/
@[simp, grind =] theorem partialTorusDiffMap_apply {n : ℕ} (K : Fin (n + 1) → ℝ → EReal)
    (J : ℝ → EReal) (y : Fin (n + 1) → UnitAddCircle) (k : Fin n) : partialTorusDiffMap K J y k =
      (torusArcMax K J y k.succ).toReal - (torusArcMax K J y k.castSucc).toReal := rfl

/-- For singular $K_0, \dots, K_n$, `partialTorusAdmissible K J a ⊆ openTorusSimplex (n + 1)`. -/
theorem partialTorusAdmissible_subset_openTorusSimplex {n : ℕ}
    {K : Fin (n + 1) → ℝ → EReal} {J : ℝ → EReal} {a : UnitAddCircle}
    (hKs : ∀ j, IsSingularKernel (K j)) :
    partialTorusAdmissible K J a ⊆ openTorusSimplex (n + 1) := fun _ hy ↦
  mem_openTorusSimplex_of_forall_torusArcMax_ne_bot hKs hy.1 hy.2.2

/-- The shifted kernels $K_1, \dots, K_n$ are kernel functions. -/
theorem isKernelFun_Ktilde {n : ℕ} {K : Fin (n + 1) → ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (j : Fin n) : IsKernelFun (fun r ↦ K j.succ r) := (hK j.succ).1

/-- The shifted kernels $K_1, \dots, K_n$ are singular. -/
theorem isSingularKernel_Ktilde {n : ℕ} {K : Fin (n + 1) → ℝ → EReal}
    (hKs : ∀ j, IsSingularKernel (K j)) (j : Fin n) :
    IsSingularKernel (fun r ↦ K j.succ r) := hKs j.succ

/-- The shifted kernels $K_1, \dots, K_n$ are strictly concave. -/
theorem isStrictConcaveKernel_Ktilde {n : ℕ} {K : Fin (n + 1) → ℝ → EReal}
    (hKsc : ∀ j, IsStrictConcaveKernel (K j)) (j : Fin n) :
    IsStrictConcaveKernel (fun r ↦ K j.succ r) := hKsc j.succ

/-- The shifted $1$-periodic kernels $K_1, \dots, K_n$ satisfy $(PM_0)$. -/
theorem hasPeriodizedMonotonicity_Ktilde {n : ℕ} {K : Fin (n + 1) → ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (j : Fin n) :
    HasPeriodizedMonotonicity (fun r ↦ K j.succ r) 0 := (hK j.succ).hasPeriodizedMonotonicity_zero

/-- The shifted field $J(r + \mathrm{lift}_0(a)) + K_0(r)$ is an $n$-field function on $[0, 1]$. -/
theorem isFieldFunOnIcc_Jtilde {n : ℕ} {K : Fin (n + 1) → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (hJ : IsPeriodicFieldFun (n + 1) J) (a : UnitAddCircle) :
    IsFieldFunOnIcc n (fun r ↦ J (r + torusLift0 a) + K 0 r) := by
  rw [isPeriodicFieldFun_def] at hJ; obtain ⟨hJ_per, ⟨BJ, hBJ⟩, ⟨s, hs, hcard⟩⟩ := hJ
  obtain ⟨BK, hBK⟩ := (hK 0).bddAbove
  refine ⟨⟨BJ + BK, fun r _ ↦ (add_le_add (hBJ _) (hBK r)).trans (EReal.coe_add _ _).symm.le⟩,
    Or.inl ?_⟩
  let f : ℝ → ℝ := fun t ↦ torusCutInv a (t : UnitAddCircle)
  have hcard_img : (s.image f).card = s.card := Finset.card_image_of_injOn fun t₁ ht₁ t₂ ht₂ h ↦
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
      (by simpa only [zero_add] using (hs t₁ ht₁).1)
      (by simpa only [zero_add] using (hs t₂ ht₂).1)).mp (by
      have hf : torusCutInv a (t₁ : UnitAddCircle) = torusCutInv a (t₂ : UnitAddCircle) := h
      rw [← torusCut_torusCutInv a ↑t₁, hf, torusCut_torusCutInv])
  refine ⟨(s.image f).erase 0, fun r hr ↦ ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hr)
    have hr_Ico := torusCutInv_mem_Ico a (t : UnitAddCircle)
    refine ⟨hr_Ico, EReal.add_ne_bot_iff.mpr ⟨?_, (hK 0).1.ne_bot_pos _
      ⟨lt_of_le_of_ne hr_Ico.1 (Finset.ne_of_mem_erase hr).symm, hr_Ico.2⟩⟩⟩
    have hcoe : ((f t + torusLift0 a : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
      rw [QuotientAddGroup.mk_add, coe_torusLift0]; exact torusCut_torusCutInv a (t : UnitAddCircle)
    have hper := torusFun_coe_of_periodic hJ_per (f t + torusLift0 a)
    rw [hcoe, torusFun_coe_of_periodic hJ_per t] at hper; exact hper ▸ (hs t ht).2
  · by_cases h0 : (0 : ℝ) ∈ s.image f
    · have := Finset.card_erase_add_one h0; omega
    · rw [Finset.erase_eq_self.mpr h0]; omega

/-- The shifted field $J(r + \mathrm{lift}_0(a)) + K_0(r)$ equals `⊥` at $0$ and tends to `⊥`
from the right at $0$. -/
theorem tendsto_Jtilde_zero {n : ℕ} {K : Fin (n + 1) → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hJ : IsPeriodicFieldFun (n + 1) J) (a : UnitAddCircle) :
    (J (0 + torusLift0 a) + K 0 0 = ⊥) ∧
      Tendsto (fun r ↦ J (r + torusLift0 a) + K 0 r) (𝓝[>] 0) (𝓝 ⊥) := by
  refine ⟨by rw [hKs 0, EReal.add_bot], ?_⟩
  obtain ⟨BJ, hBJ⟩ := hJ.2.1; rw [EReal.tendsto_nhds_bot_iff_real]; intro M
  have hK0 : Tendsto (K 0) (𝓝 0) (𝓝 ⊥) := by
    simpa [isSingularKernel_iff.mp (hKs 0)] using (hK 0).1.continuousAt_zero.tendsto
  filter_upwards [(hK0.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    (Iio_mem_nhds (EReal.bot_lt_coe (M - BJ - 1)))] with r hr
  exact (add_le_add (hBJ _) hr.le).trans_lt
    (by rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith)

private theorem mem_intervalSimplex_of_strictMono {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx_strict : StrictMono x) (hx0 : 0 < x 0)
    (hx1 : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ < 1) : x ∈ intervalSimplex n := by
  rw [mem_intervalSimplex_iff, Fin.strictMono_iff_lt_succ]; intro k
  by_cases hk0 : k.val = 0
  · obtain rfl : k = 0 := Fin.ext hk0
    rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl, extendedNode_zero,
      extendedNode_succ_of_lt x (k := 0) (NeZero.pos n)]; exact hx0
  · by_cases hkn : k.val = n
    · obtain rfl : k = Fin.last n := Fin.ext hkn
      rw [extendedNode_castSucc_of_ne_zero x hk0,
        show (Fin.last n).succ = Fin.last (n + 1) from rfl, extendedNode_last]; exact hx1
    · rw [extendedNode_castSucc_of_ne_zero x hk0,
        extendedNode_succ_of_lt x (by have := k.isLt; omega)]
      exact hx_strict (Fin.lt_def.mpr (by dsimp; omega))

private theorem liftedCyclicSimplex_cons {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx_strict : StrictMono x) (hx0 : 0 < x 0)
    (hx1 : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ < 1) (c : ℝ) :
    Fin.cons c (fun j ↦ x j + c) ∈ liftedCyclicSimplex (n + 1) := by
  rw [mem_liftedCyclicSimplex_iff]
  have hsm : StrictMono (Fin.cons c (fun j ↦ x j + c)) := fun i j hij ↦ by
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ k =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        linarith [hx_strict.monotone (Fin.zero_le k)]
    | succ k => cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ l => simp only [Fin.cons_succ]; linarith [hx_strict (Fin.succ_lt_succ_iff.mp hij)]
  refine ⟨hsm.monotone, fun _ ↦ ?_⟩
  have hn := NeZero.pos n
  have hlast : (⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) Nat.one_pos⟩ : Fin (n + 1)) =
      (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).succ := by ext; simp; omega
  rw [show (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 from rfl, hlast, Fin.cons_zero, Fin.cons_succ]
  linarith

private theorem exists_lifted_of_mem_openTorusSimplex {n : ℕ}
    {a : UnitAddCircle} {y : Fin (n + 1) → UnitAddCircle}
    (hy : y ∈ openTorusSimplex (n + 1)) (hy0 : y 0 = a) :
    ∃ x : Fin n → ℝ, (∀ j, x j ∈ Ioo (0 : ℝ) 1) ∧ StrictMono x ∧
      ∀ j, torusCut a (x j) = y j.succ := by
  obtain ⟨z, hz, hzy⟩ := mem_openTorusSimplex_iff.mp hy
  rw [mem_openLiftedCyclicSimplex_iff] at hz
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (show ((z 0 - torusLift0 a : ℝ) :
    UnitAddCircle) = 0 from by rw [QuotientAddGroup.mk_sub, coe_torusLift0, hzy 0, hy0, sub_self])
  have hz0_eq : z 0 - torusLift0 a - (m : ℝ) = 0 := by
    have : (m : ℤ) • (1 : ℝ) = (m : ℝ) := by simp [zsmul_eq_mul]
    linarith
  refine ⟨fun j ↦ z j.succ - torusLift0 a - (m : ℝ), fun j ↦ ?_,
    fun i j hij ↦ by dsimp; linarith [hz.1 (Fin.succ_lt_succ_iff.mpr hij)], fun j ↦ ?_⟩
  · have hwrap := hz.2 (Nat.succ_pos n)
    have hle : z j.succ ≤ z ⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) Nat.one_pos⟩ :=
      hz.1.monotone (Fin.le_def.mpr (by change j.val + 1 ≤ n + 1 - 1; have := j.isLt; omega))
    rw [show (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 from rfl] at hwrap
    exact ⟨by linarith [hz.1 (Fin.succ_pos j)], by linarith⟩
  · have hm0 : (((m : ℤ) : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩
    rw [torusCut_apply, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, coe_torusLift0,
      hzy j.succ, hm0, sub_zero, sub_add_cancel]

private theorem cut_cons_castSucc {n : ℕ} (a : UnitAddCircle) (x : Fin n → ℝ) (k : Fin (n + 1)) :
    torusCut a (extendedNode x k.castSucc) =
      (Fin.cons (α := fun _ ↦ UnitAddCircle) a fun j ↦ torusCut a (x j)) k := by
  cases k using Fin.cases with | zero => simp [torusCut_apply] | succ j => simp

private theorem cut_cons_succ {n : ℕ} [NeZero n] (a : UnitAddCircle) (x : Fin n → ℝ)
    (k : Fin (n + 1)) : torusCut a (extendedNode x k.succ) =
      (Fin.cons (α := fun _ ↦ UnitAddCircle) a fun j ↦ torusCut a (x j)) (k + 1) := by
  have h1v : (1 : Fin (n + 1)).val = 1 := by
    change 1 % (n + 1) = 1; exact Nat.mod_eq_of_lt (by have := NeZero.pos n; omega)
  by_cases hkn : k.val < n
  · rw [extendedNode_succ_of_lt x hkn, show k + 1 = (⟨k.val, hkn⟩ : Fin n).succ from Fin.ext (by
      rw [Fin.val_add, Fin.val_succ, h1v, Nat.mod_eq_of_lt (by omega)]), Fin.cons_succ]
  · obtain rfl : k = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := k.isLt; omega)
    rw [show (Fin.last n).succ = Fin.last (n + 1) from rfl, extendedNode_last,
      show Fin.last n + 1 = 0 from Fin.ext (by
        rw [Fin.val_add, Fin.val_last, h1v, Nat.mod_self, Fin.val_zero]),
      Fin.cons_zero, torusCut_apply, AddCircle.coe_period (1 : ℝ), zero_add]

private theorem intervalMax_eq_torusArcMax {n : ℕ} [NeZero n]
    {K : Fin (n + 1) → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hJ_per : Function.Periodic J 1) (a : UnitAddCircle) {x : Fin n → ℝ}
    (hx : x ∈ intervalSimplex n) (k : Fin (n + 1)) :
    intervalMax (fun j r ↦ K j.succ r) (fun r ↦ J (r + torusLift0 a) + K 0 r) x k =
      torusArcMax K J (Fin.cons a (fun j ↦ torusCut a (x j))) k := by
  set y : Fin (n + 1) → UnitAddCircle := Fin.cons a (fun j ↦ torusCut a (x j))
  have hx_strict := mem_intervalSimplex_iff.mp hx; have hx_Ioo := mem_Ioo_of_mem_intervalSimplex hx
  have hnd : y ∉ torusDiag (n + 1) := fun hd ↦ by
    have h01 := hd (0 : Fin n).succ 0
    simp only [y, Fin.cons_succ, Fin.cons_zero, torusCut_apply, add_eq_right] at h01
    exact (hx_Ioo 0).1.ne'
      ((AddCircle.coe_eq_zero_iff_of_mem_Ico (Ioo_subset_Ico_self (hx_Ioo 0))).mp h01)
  have d_Ico : extendedNode x k.succ - extendedNode x k.castSucc ∈ Ico (0 : ℝ) 1 := by
    refine ⟨sub_nonneg.mpr (hx_strict.monotone (Fin.castSucc_le_succ k)), ?_⟩
    by_cases hk0 : k.val = 0
    · obtain rfl : k = 0 := Fin.ext hk0
      rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl, extendedNode_zero,
        extendedNode_succ_of_lt x (k := 0) (NeZero.pos n), sub_zero]; exact (hx_Ioo 0).2
    · have hpos : 0 < extendedNode x k.castSucc := by
        rw [← extendedNode_zero x]; exact hx_strict (Fin.lt_def.mpr (by change 0 < k.val; omega))
      have hle1 : extendedNode x k.succ ≤ 1 := by
        rw [← extendedNode_last x]; exact hx_strict.monotone (Fin.le_last _)
      linarith
  have hshift : ∀ r : ℝ, torusCut (y k) (r - extendedNode x k.castSucc) = torusCut a r := fun r ↦ by
    have hck : y k = torusCut a (extendedNode x k.castSucc) := (cut_cons_castSucc a x k).symm
    rw [hck, torusCut_apply, torusCut_apply, torusCut_apply, ← add_assoc,
      ← QuotientAddGroup.mk_add, sub_add_cancel]
  have hcut_eq : torusCut (y k) (extendedNode x k.succ - extendedNode x k.castSucc) = y (k + 1) :=
    (hshift (extendedNode x k.succ)).trans (cut_cons_succ a x k)
  have himg : torusCut a '' intervalPiece x k = torusArc y k := by
    rw [torusArc_of_not_mem_diag (by have := NeZero.pos n; omega) hnd k, torusClosedArc_def,
      ← hcut_eq, torusCutInv_torusCut d_Ico, intervalPiece_def]
    ext t; simp only [mem_image, mem_Icc]; constructor
    · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
      exact ⟨r - extendedNode x k.castSucc, ⟨sub_nonneg.mpr hr1, sub_le_sub_right hr2 _⟩, hshift r⟩
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      exact ⟨s + extendedNode x k.castSucc, ⟨by linarith, by linarith⟩,
        by simpa [add_sub_cancel_right] using (hshift (s + extendedNode x k.castSucc)).symm⟩
  rw [intervalMax_def, torusArcMax_def, ← himg, iSup_image]
  congr 1 with r; congr 1 with _
  have hc : torusCut a r = ((r + torusLift0 a : ℝ) : UnitAddCircle) := by
    rw [torusCut_apply, QuotientAddGroup.mk_add, coe_torusLift0]
  rw [sumTranslates_apply, pureSumTranslates_apply, torusSumTranslates_apply,
    torusPureSumTranslates_apply, Fin.sum_univ_succ, ← add_assoc,
    show J (r + torusLift0 a) = torusFun J (torusCut a r) from hc ▸
      (torusFun_coe_of_periodic hJ_per _).symm,
    show K 0 r = torusFun (K 0) (torusCut a r - y 0) from by
      simp only [y, Fin.cons_zero, torusCut_apply, add_sub_cancel_right,
        torusFun_coe_of_periodic (hK 0).2],
    Finset.sum_congr rfl fun j _ ↦ show K j.succ (r - x j) =
        torusFun (K j.succ) (torusCut a r - y j.succ) from by
      simp only [y, Fin.cons_succ, torusCut_apply, add_sub_add_right_eq_sub,
        ← QuotientAddGroup.mk_sub, torusFun_coe_of_periodic (hK j.succ).2]]

private theorem torusCutInv_to_intervalAdmissible {n : ℕ} [NeZero n]
    {K : Fin (n + 1) → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hKs : ∀ j, IsSingularKernel (K j)) (hJ_per : Function.Periodic J 1) {a : UnitAddCircle}
    {y : Fin (n + 1) → UnitAddCircle} (hy : y ∈ partialTorusAdmissible K J a) :
    (fun j : Fin n ↦ torusCutInv a (y j.succ)) ∈
      intervalAdmissibleSet (fun j r ↦ K j.succ r) (fun r ↦ J (r + torusLift0 a) + K 0 r) := by
  obtain ⟨x, hx_Ioo, hx_strict, hx_cut⟩ := exists_lifted_of_mem_openTorusSimplex
    (partialTorusAdmissible_subset_openTorusSimplex hKs hy) hy.2.1
  have hx_eq : x = fun j ↦ torusCutInv a (y j.succ) :=
    funext fun j ↦ by rw [← hx_cut j, torusCutInv_torusCut (Ioo_subset_Ico_self (hx_Ioo j))]
  have hx_sim := mem_intervalSimplex_of_strictMono
    hx_strict (hx_Ioo 0).1 (hx_Ioo ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩).2
  have hcons : Fin.cons a (fun j ↦ torusCut a (x j)) = y := by
    ext i; cases i using Fin.cases with | zero => simp [hy.2.1] | succ j => simp [hx_cut j]
  rw [← hx_eq, mem_intervalAdmissibleSet_iff]
  refine ⟨hx_sim.monotone, fun k ↦ ?_⟩
  rw [intervalMax_eq_torusArcMax hK hJ_per a hx_sim k, hcons]; exact hy.2.2 k

private theorem cons_torusCut_to_partialTorusAdmissible {n : ℕ} [NeZero n]
    {K : Fin (n + 1) → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hKs : ∀ j, IsSingularKernel (K j)) (hJ_per : Function.Periodic J 1) {a : UnitAddCircle}
    {x : Fin n → ℝ} (hx : x ∈ intervalAdmissibleSet (fun j r ↦ K j.succ r)
      (fun r ↦ J (r + torusLift0 a) + K 0 r)) :
    Fin.cons a (fun j ↦ torusCut a (x j)) ∈ partialTorusAdmissible K J a := by
  have hx_sim := intervalAdmissibleSet_subset_intervalSimplex (isSingularKernel_Ktilde hKs) hx
  have hx_Ioo := mem_Ioo_of_mem_intervalSimplex hx_sim
  have hx_strict : StrictMono x := fun i j hij ↦ by
    simpa [extendedNode_castSucc_succ] using (mem_intervalSimplex_iff.mp hx_sim)
      (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hij))
  have hu_mem := liftedCyclicSimplex_cons hx_strict (hx_Ioo 0).1
    (hx_Ioo ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩).2 (torusLift0 a)
  rw [mem_partialTorusAdmissible_iff]
  refine ⟨mem_closedTorusSimplex_iff.mpr ⟨_, hu_mem, fun i ↦ ?_⟩, by simp, fun k ↦ ?_⟩
  · cases i using Fin.cases with
    | zero => simp [coe_torusLift0]
    | succ j => simp [QuotientAddGroup.mk_add, coe_torusLift0, torusCut_apply]
  · rw [← intervalMax_eq_torusArcMax hK hJ_per a hx_sim k]
    exact (mem_intervalAdmissibleSet_iff.mp hx).2 k

private theorem lipschitzWith_torusCut (a : UnitAddCircle) : LipschitzWith 1 (torusCut a) :=
  LipschitzWith.mk_one fun r₁ r₂ ↦ by
    rw [torusCut_apply, torusCut_apply, dist_eq_norm, add_sub_add_right_eq_sub,
      ← QuotientAddGroup.mk_sub, Real.dist_eq, ← Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm

private theorem exists_isometry_ball_torusCutInv (a t₀ : UnitAddCircle) (ht₀ : t₀ ≠ a) :
    ∃ δ > 0, LipschitzOnWith 1 (torusCutInv a) (Metric.ball t₀ δ) := by
  set r₀ := torusCutInv a t₀; have hr₀_Ico := torusCutInv_mem_Ico a t₀
  have hr₀_cut : (r₀ : UnitAddCircle) + a = t₀ := by
    simpa [torusCut_apply] using torusCut_torusCutInv a t₀
  let δ : ℝ := min (min r₀ (1 - r₀)) (1 / 4)
  refine ⟨δ, lt_min (lt_min (lt_of_le_of_ne hr₀_Ico.1 fun h0 ↦ ht₀ <| by
      simpa [← h0] using hr₀_cut.symm) (sub_pos.mpr hr₀_Ico.2)) (by norm_num),
    LipschitzOnWith.mk_one fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hrep : ∀ t ∈ Metric.ball t₀ δ,
      ∃ s : ℝ, |s| < δ ∧ torusCut a (r₀ + s) = t ∧ torusCutInv a t = r₀ + s := fun t ht ↦ by
    obtain ⟨s, hs_coe, hs_norm⟩ :=
      QuotientAddGroup.norm_lt_iff.mp (by simpa [dist_eq_norm] using ht)
    rw [Real.norm_eq_abs] at hs_norm
    have hcut : torusCut a (r₀ + s) = t := by
      rw [torusCut_apply, QuotientAddGroup.mk_add, add_right_comm, hr₀_cut, hs_coe, add_sub_cancel]
    have h1 : δ ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ ≤ 1 - r₀ := (min_le_left _ _).trans (min_le_right _ _)
    have hrs : r₀ + s ∈ Ico (0 : ℝ) 1 := ⟨by linarith [(abs_lt.mp hs_norm).1],
      by linarith [(abs_lt.mp hs_norm).2]⟩
    exact ⟨s, hs_norm, hcut, by rw [← hcut, torusCutInv_torusCut hrs]⟩
  obtain ⟨s₁, hs₁, hcut₁, hinv₁⟩ := hrep t₁ ht₁; obtain ⟨s₂, hs₂, hcut₂, hinv₂⟩ := hrep t₂ ht₂
  rw [hinv₁, hinv₂, Real.dist_eq, add_sub_add_left_eq_sub]
  have hle_half : |s₁ - s₂| ≤ |(1 : ℝ)| / 2 := by
    have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
    have htr := abs_sub_le s₁ 0 s₂
    rw [sub_zero, zero_sub, abs_neg] at htr; rw [abs_of_pos one_pos]; linarith
  rw [← hcut₁, ← hcut₂, dist_eq_norm, torusCut_apply, torusCut_apply, add_sub_add_right_eq_sub,
    ← QuotientAddGroup.mk_sub, add_sub_add_left_eq_sub,
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hle_half]

private def partialAdmissibleEquiv {n : ℕ} [NeZero n]
    {K : Fin (n + 1) → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hKs : ∀ j, IsSingularKernel (K j)) (hJ_per : Function.Periodic J 1) (a : UnitAddCircle) :
    ↥(partialTorusAdmissible K J a) ≃
      ↥(intervalAdmissibleSet (fun j r ↦ K j.succ r) (fun r ↦ J (r + torusLift0 a) + K 0 r)) where
  toFun y :=
    ⟨fun j ↦ torusCutInv a (y.1 j.succ), torusCutInv_to_intervalAdmissible hK hKs hJ_per y.2⟩
  invFun x := ⟨Fin.cons a (fun j ↦ torusCut a (x.1 j)),
    cons_torusCut_to_partialTorusAdmissible hK hKs hJ_per x.2⟩
  left_inv y := Subtype.ext <| by
    ext i; cases i using Fin.cases with
    | zero => simp [(mem_partialTorusAdmissible_iff.mp y.2).2.1]
    | succ j => simp [torusCut_torusCutInv]
  right_inv x := Subtype.ext <| by
    ext j; exact torusCutInv_torusCut (Ioo_subset_Ico_self (mem_Ioo_of_mem_intervalSimplex
      (intervalAdmissibleSet_subset_intervalSimplex (isSingularKernel_Ktilde hKs) x.2) j))

private theorem locally_lipschitz_partialAdmissibleEquiv {n : ℕ} [NeZero n]
    {K : Fin (n + 1) → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hKs : ∀ j, IsSingularKernel (K j)) (hJ_per : Function.Periodic J 1) (a : UnitAddCircle) :
    LocallyLipschitz (partialAdmissibleEquiv hK hKs hJ_per a) := by
  intro y₀
  have hne : ∀ j : Fin n, y₀.1 j.succ ≠ a := fun j heq ↦ by
    have hx := intervalAdmissibleSet_subset_intervalSimplex (isSingularKernel_Ktilde hKs)
      (partialAdmissibleEquiv hK hKs hJ_per a y₀).2
    have h0 : torusCutInv a (y₀.1 j.succ) = 0 := by
      rw [heq]; have hc : torusCut a 0 = a := by simp [torusCut_apply]
      nth_rw 2 [← hc]; exact torusCutInv_torusCut (left_mem_Ico.mpr zero_lt_one)
    exact (mem_Ioo_of_mem_intervalSimplex hx j).1.ne' h0
  choose δ hδ_pos hδ_lip using
    fun j : Fin n ↦ exists_isometry_ball_torusCutInv a (y₀.1 j.succ) (hne j)
  let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  refine ⟨1, Metric.ball y₀ δ₀, Metric.ball_mem_nhds y₀ ((Finset.lt_inf'_iff _).mpr
    fun j _ ↦ hδ_pos j), LipschitzOnWith.mk_one fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  rw [Subtype.dist_eq, dist_pi_le_iff dist_nonneg]; intro j
  have hmem : ∀ y ∈ Metric.ball y₀ δ₀, y.1 j.succ ∈ Metric.ball (y₀.1 j.succ) (δ j) :=
    fun y hy ↦ ((dist_le_pi_dist y.1 y₀.1 j.succ).trans_lt hy).trans_le
      (Finset.inf'_le δ (Finset.mem_univ j))
  have hL := (hδ_lip j).dist_le_mul _ (hmem y₁ hy₁) _ (hmem y₂ hy₂)
  rw [NNReal.coe_one, one_mul] at hL
  exact hL.trans (by rw [Subtype.dist_eq]; exact dist_le_pi_dist y₁.1 y₂.1 j.succ)

private theorem locally_lipschitz_partialAdmissibleEquiv_symm {n : ℕ} [NeZero n]
    {K : Fin (n + 1) → ℝ → EReal} {J : ℝ → EReal} (hK : ∀ j, IsPeriodicKernel (K j))
    (hKs : ∀ j, IsSingularKernel (K j)) (hJ_per : Function.Periodic J 1) (a : UnitAddCircle) :
    LocallyLipschitz (partialAdmissibleEquiv hK hKs hJ_per a).symm := by
  refine (LipschitzWith.mk_one fun x₁ x₂ ↦ ?_).locallyLipschitz
  rw [Subtype.dist_eq, dist_pi_le_iff dist_nonneg]; intro i; cases i using Fin.cases with
  | zero => simp [partialAdmissibleEquiv, dist_nonneg]
  | succ j =>
    change dist (torusCut a (x₁.1 j)) (torusCut a (x₂.1 j)) ≤ dist x₁ x₂
    have hL := (lipschitzWith_torusCut a).dist_le_mul (x₁.1 j) (x₂.1 j)
    rw [NNReal.coe_one, one_mul] at hL
    exact hL.trans (by rw [Subtype.dist_eq]; exact dist_le_pi_dist x₁.1 x₂.1 j)

/-- Homeomorphism between the partial torus admissible set $Y^*(a)$ and the reduced interval
admissible set $Y(\widetilde{K}, \widetilde{J})$. -/
def partialAdmissibleEquivInterval {n : ℕ} [NeZero n]
    {K : Fin (n + 1) → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hJ : IsPeriodicFieldFun (n + 1) J) (a : UnitAddCircle) :
    ↥(partialTorusAdmissible K J a) ≃ₜ
      ↥(intervalAdmissibleSet (fun j r ↦ K j.succ r) (fun r ↦ J (r + torusLift0 a) + K 0 r)) where
  toEquiv := partialAdmissibleEquiv hK hKs ((isPeriodicFieldFun_def _ J).mp hJ).1 a
  continuous_toFun := (locally_lipschitz_partialAdmissibleEquiv
    hK hKs ((isPeriodicFieldFun_def _ J).mp hJ).1 a).continuous
  continuous_invFun := (locally_lipschitz_partialAdmissibleEquiv_symm
    hK hKs ((isPeriodicFieldFun_def _ J).mp hJ).1 a).continuous

/-! ### Repaired partial torus homeomorphism (`thm:partial-homeo`) -/

section PartialHomeo

variable {n : ℕ} [NeZero n] {K : Fin (n + 1) → ℝ → EReal} {J : ℝ → EReal}
  (hK : ∀ j, IsPeriodicKernel (K j)) (hKs : ∀ j, IsSingularKernel (K j))
  (hKsc : ∀ j, IsStrictConcaveKernel (K j)) (hJ : IsPeriodicFieldFun (n + 1) J)
  (a : UnitAddCircle)

include hK hKs hKsc hJ a

/-- **Section 6 (`thm:partial-homeo`)**: for strictly concave, singular $1$-periodic kernels
$K_0, \dots, K_n$, a $1$-periodic $(n+1)$-field $J$, and a fixed node $a \in \mathbb{T}$, the
difference map `partialTorusDiffMap K J` is a homeomorphism from `partialTorusAdmissible K J a`
onto $\mathbb{R}^n$. -/
def partialTorusDiffHomeomorph : ↥(partialTorusAdmissible K J a) ≃ₜ (Fin n → ℝ) :=
  (partialAdmissibleEquivInterval hK hKs hJ a).trans (intervalDiffHomeomorph
    (isKernelFun_Ktilde hK) (isSingularKernel_Ktilde hKs) (isStrictConcaveKernel_Ktilde hKsc)
    (hasPeriodizedMonotonicity_Ktilde hK) (isFieldFunOnIcc_Jtilde hK hJ a)
    (Or.inl (tendsto_Jtilde_zero hK hKs hJ a)))

/-- Forward evaluation of `partialTorusDiffHomeomorph`. -/
@[simp] theorem partialTorusDiffHomeomorph_apply (y : ↥(partialTorusAdmissible K J a)) :
    partialTorusDiffHomeomorph hK hKs hKsc hJ a y = partialTorusDiffMap K J y.1 := by
  have hJ_per := (isPeriodicFieldFun_def _ J).mp hJ |>.1
  let e1 := partialAdmissibleEquivInterval hK hKs hJ a; let x := e1 y
  have hx_sim := intervalAdmissibleSet_subset_intervalSimplex (isSingularKernel_Ktilde hKs) x.2
  have hcons : Fin.cons a (fun j ↦ torusCut a (x.1 j)) = y.1 :=
    congrArg Subtype.val (e1.symm_apply_apply y)
  ext k; change intervalDiffMap _ _ x.1 k = partialTorusDiffMap K J y.1 k
  rw [intervalDiffMap_apply, partialTorusDiffMap_apply,
    intervalMax_eq_torusArcMax hK hJ_per a hx_sim k.succ,
    intervalMax_eq_torusArcMax hK hJ_per a hx_sim k.castSucc, hcons]

/-- Inverse evaluation of `partialTorusDiffHomeomorph`. -/
@[simp] theorem partialTorusDiffHomeomorph_symm_apply (v : Fin n → ℝ) :
    partialTorusDiffMap K J ((partialTorusDiffHomeomorph hK hKs hKsc hJ a).symm v).1 = v := by
  rw [← partialTorusDiffHomeomorph_apply hK hKs hKsc hJ a]
  exact (partialTorusDiffHomeomorph hK hKs hKsc hJ a).apply_symm_apply v

/-- `partialTorusDiffHomeomorph` is locally Lipschitz. -/
theorem locally_lipschitz_partialTorusDiffHomeomorph :
    LocallyLipschitz (partialTorusDiffHomeomorph hK hKs hKsc hJ a) :=
  (locally_lipschitz_intervalDiffHomeomorph (isKernelFun_Ktilde hK) (isSingularKernel_Ktilde hKs)
    (isStrictConcaveKernel_Ktilde hKsc) (hasPeriodizedMonotonicity_Ktilde hK)
    (isFieldFunOnIcc_Jtilde hK hJ a) (Or.inl (tendsto_Jtilde_zero hK hKs hJ a))).comp
    (locally_lipschitz_partialAdmissibleEquiv hK hKs ((isPeriodicFieldFun_def _ J).mp hJ).1 a)

/-- The inverse of `partialTorusDiffHomeomorph` is locally Lipschitz. -/
theorem locally_lipschitz_partialTorusDiffHomeomorph_symm :
    LocallyLipschitz (partialTorusDiffHomeomorph hK hKs hKsc hJ a).symm :=
  (locally_lipschitz_partialAdmissibleEquiv_symm hK hKs
    ((isPeriodicFieldFun_def _ J).mp hJ).1 a).comp
    (locally_lipschitz_intervalDiffHomeomorph_symm (isKernelFun_Ktilde hK)
      (isSingularKernel_Ktilde hKs) (isStrictConcaveKernel_Ktilde hKsc)
      (hasPeriodizedMonotonicity_Ktilde hK) (isFieldFunOnIcc_Jtilde hK hJ a)
      (Or.inl (tendsto_Jtilde_zero hK hKs hJ a)))

end PartialHomeo

private theorem partialTorusDiffMap_eq_zero_iff {n : ℕ}
    {K : Fin (n + 1) → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (hJ : IsPeriodicFieldFun (n + 1) J)
    {y : Fin (n + 1) → UnitAddCircle} (hy : y ∈ closedTorusSimplex (n + 1))
    (hne : ∀ k : Fin (n + 1), torusArcMax K J y k ≠ ⊥) :
    partialTorusDiffMap K J y = 0 ↔ IsTorusEquioscillating K J y := by
  have hcoe : ∀ k : Fin (n + 1), ((torusArcMax K J y k).toReal : EReal) = torusArcMax K J y k :=
    fun k ↦ EReal.coe_toReal (ne_top_of_le_ne_top (torusMaxSup_ne_top hK hJ.2.1 y)
      ((torusMaxSup_eq_iSup_torusArcMax K J hy).symm ▸ le_iSup _ k)) (hne k)
  constructor
  · intro hzero
    have h0 : ∀ k : Fin (n + 1), torusArcMax K J y k = torusArcMax K J y 0 := fun k ↦ by
      induction k using Fin.induction with
      | zero => rfl
      | succ k ih =>
        have hk := congrFun hzero k
        simp only [partialTorusDiffMap_apply, Pi.zero_apply, sub_eq_zero] at hk
        rw [← hcoe k.succ, hk, hcoe k.castSucc, ih]
    exact fun j k ↦ by rw [h0 j, h0 k]
  · intro heq; ext k; simp [partialTorusDiffMap_apply, heq k.succ k.castSucc]

/-- **Unique partial torus equioscillation (`thm:partial-homeo`)**: for each fixed $y_0 = a$,
there exists a unique equioscillating node system $y \in \overline{L}$ with $y_0 = a$. -/
theorem existsUnique_partialTorusEquioscillating {n : ℕ} [NeZero n]
    {K : Fin (n + 1) → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hKsc : ∀ j, IsStrictConcaveKernel (K j))
    (hJ : IsPeriodicFieldFun (n + 1) J) (a : UnitAddCircle) :
    ∃! y : Fin (n + 1) → UnitAddCircle,
      y ∈ closedTorusSimplex (n + 1) ∧ y 0 = a ∧ IsTorusEquioscillating K J y := by
  let e := partialTorusDiffHomeomorph hK hKs hKsc hJ a; let y₀ := e.symm 0
  have hy₀ := mem_partialTorusAdmissible_iff.mp y₀.2
  refine ⟨y₀.1, ⟨hy₀.1, hy₀.2.1, (partialTorusDiffMap_eq_zero_iff hK hJ hy₀.1 hy₀.2.2).mp
    (partialTorusDiffHomeomorph_symm_apply hK hKs hKsc hJ a 0)⟩, ?_⟩
  rintro y ⟨hy_sim, hy_a, hy_eq⟩
  have hy_nbot : ∀ k : Fin (n + 1), torusArcMax K J y k ≠ ⊥ := fun k hbot ↦
    torusMaxSup_ne_bot hK hJ y
      (by rw [torusMaxSup_eq_iSup_torusArcMax K J hy_sim]; simp [fun j ↦ (hy_eq j k).trans hbot])
  have hy_adm : y ∈ partialTorusAdmissible K J a :=
    mem_partialTorusAdmissible_iff.mpr ⟨hy_sim, hy_a, hy_nbot⟩
  have hinj : e ⟨y, hy_adm⟩ = e y₀ := by
    dsimp only [e, y₀]
    rw [partialTorusDiffHomeomorph_apply,
      (partialTorusDiffMap_eq_zero_iff hK hJ hy_sim hy_nbot).mpr hy_eq, e.apply_symm_apply]
  exact congrArg Subtype.val (e.injective hinj)

/-! ### Unweighted torus difference homeomorphism (`thm:TLMS-homeo`) -/

/-- The unweighted open simplex $S = \{y \in \mathbb{T}^n : 0 < y_1 < \dots < y_n < 1\}$
corresponding to fixing $y_0 = 0$. -/
@[expose] def tlmsOpenSimplex (n : ℕ) [NeZero n] : Set (Fin n → UnitAddCircle) :=
  {y | ∃ x : Fin n → ℝ, StrictMono x ∧ 0 < x 0 ∧
    x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ < 1 ∧ ∀ j, (x j : UnitAddCircle) = y j}

/-- Unfolding lemma for `tlmsOpenSimplex`. -/
theorem tlmsOpenSimplex_def (n : ℕ) [NeZero n] : tlmsOpenSimplex n =
    {y | ∃ x : Fin n → ℝ, StrictMono x ∧ 0 < x 0 ∧
      x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ < 1 ∧
      ∀ j, (x j : UnitAddCircle) = y j} := rfl

/-- Membership characterization of `tlmsOpenSimplex`. -/
@[simp, grind =] theorem mem_tlmsOpenSimplex_iff {n : ℕ} [NeZero n] {y : Fin n → UnitAddCircle} :
    y ∈ tlmsOpenSimplex n ↔ ∃ x : Fin n → ℝ, StrictMono x ∧ 0 < x 0 ∧
      x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ < 1 ∧
      ∀ j, (x j : UnitAddCircle) = y j := Iff.rfl

/-- A $1$-periodic kernel that is $C^2$ on $(0, 1)$ with strictly negative second derivative is a
strictly concave kernel function on both $(-1, 0)$ and $(0, 1)$. -/
theorem isStrictConcaveKernel_of_contDiffOn_deriv2_neg {K : ℝ → EReal}
    (hK : IsPeriodicKernel K) (hC2 : ContDiffOn ℝ 2 (fun t ↦ (K t).toReal) (Ioo (0 : ℝ) 1))
    (hneg : ∀ t ∈ Ioo (0 : ℝ) 1, deriv^[2] (fun s ↦ (K s).toReal) t < 0) :
    IsStrictConcaveKernel K := by
  let k : ℝ → ℝ := fun t ↦ (K t).toReal
  have hconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ -k t) := by
    refine strictConvexOn_of_deriv2_pos (convex_Ioo 0 1) hC2.continuousOn.neg fun t ht ↦ ?_
    rw [interior_Ioo] at ht
    have h2 : deriv^[2] (fun s ↦ -k s) t = -deriv^[2] k t := by
      change deriv (deriv (fun s ↦ -k s)) t = -deriv (deriv k) t
      rw [show deriv (fun s ↦ -k s) = fun s ↦ -deriv k s from funext fun s ↦ deriv.neg]
      exact deriv.neg
    rw [h2]; exact neg_pos.mpr (hneg t ht)
  have hsc_pos : StrictConcaveOn ℝ (Ioo (0 : ℝ) 1) k :=
    ⟨convex_Ioo 0 1, fun x hx y hy hxy a b ha hb hab ↦ by
      have h := hconv.2 hx hy hxy ha hb hab; simp only [smul_eq_mul, mul_neg] at h ⊢; linarith⟩
  refine ⟨⟨convex_Ioo (-1) 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩, hsc_pos⟩
  have hx' : x + 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : y + 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h := hsc_pos.2 hx' hy' (fun heq ↦ hxy (by linarith)) ha hb hab
  have hper : ∀ s : ℝ, k (s + 1) = k s := fun s ↦ by dsimp [k]; rw [hK.2 s]
  change a • k x + b • k y < k (a • x + b • y)
  rw [← hper x, ← hper y, ← hper (a • x + b • y), show a • x + b • y + 1 = a • (x + 1) +
    b • (y + 1) from by simp only [smul_eq_mul]; nlinarith]
  exact h

/-- For $J = 0$ and $a = 0$, appending $0$ identifies `tlmsOpenSimplex n` with
`partialTorusAdmissible K (fun _ ↦ (0 : EReal)) 0`. -/
theorem finCons_zero_mem_partialTorusAdmissible_iff {n : ℕ} [NeZero n]
    {K : Fin (n + 1) → ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    {y : Fin n → UnitAddCircle} :
    Fin.cons 0 y ∈ partialTorusAdmissible K (fun _ ↦ (0 : EReal)) 0 ↔ y ∈ tlmsOpenSimplex n := by
  constructor
  · intro hy
    obtain ⟨x, hx_Ioo, hx_strict, hx_cut⟩ := exists_lifted_of_mem_openTorusSimplex
      (a := (0 : UnitAddCircle)) (partialTorusAdmissible_subset_openTorusSimplex hKs hy) (by simp)
    exact ⟨x, hx_strict, (hx_Ioo 0).1, (hx_Ioo ⟨n - 1, Nat.sub_lt (NeZero.pos n)
      Nat.one_pos⟩).2, fun j ↦ by simpa [torusCut_apply] using hx_cut j⟩
  · rintro ⟨x, hx_strict, hx0, hx1, hxy⟩
    have hx_sim := mem_intervalSimplex_of_strictMono hx_strict hx0 hx1
    have hx_Ioo := mem_Ioo_of_mem_intervalSimplex hx_sim
    have hx_ext := mem_intervalSimplex_iff.mp hx_sim
    have hcons : (Fin.cons (α := fun _ ↦ UnitAddCircle) 0 fun j ↦ torusCut 0 (x j)) =
        Fin.cons 0 y := by
      ext i; cases i using Fin.cases with | zero => simp | succ j => simp [torusCut_apply, hxy j]
    rw [mem_partialTorusAdmissible_iff]
    refine ⟨mem_closedTorusSimplex_iff.mpr ⟨Fin.cons 0 x,
        by simpa using liftedCyclicSimplex_cons hx_strict hx0 hx1 0, fun i ↦ ?_⟩,
      by simp, fun k ↦ ?_⟩
    · cases i using Fin.cases with | zero => simp | succ j => simp [hxy j]
    · rw [← hcons, ← intervalMax_eq_torusArcMax hK (fun _ ↦ rfl) 0 hx_sim k]
      let r₀ : ℝ := (extendedNode x k.castSucc + extendedNode x k.succ) / 2
      have hk_lt := hx_ext (Fin.castSucc_lt_succ (i := k))
      have hr₀_Ioo : r₀ ∈ Ioo (0 : ℝ) 1 :=
        ⟨(extendedNode_zero x ▸ hx_ext.monotone (Fin.zero_le k.castSucc)).trans_lt
            (by dsimp [r₀]; linarith),
          (by dsimp [r₀]; linarith : r₀ < extendedNode x k.succ).trans_le
            (extendedNode_last x ▸ hx_ext.monotone (Fin.le_last k.succ))⟩
      have hF_nbot :
          sumTranslates (fun j r ↦ K j.succ r) (fun r ↦ (0 : EReal) + K 0 r) x r₀ ≠ ⊥ := by
        rw [sumTranslates_apply, zero_add, EReal.add_ne_bot_iff, pureSumTranslates_apply]
        refine ⟨(hK 0).1.ne_bot_pos _ hr₀_Ioo, ?_⟩; clear hcons
        induction (Finset.univ : Finset (Fin n)) using Finset.induction with
        | empty => simp
        | @insert j u hj ih =>
          rw [Finset.sum_insert hj, EReal.add_ne_bot_iff]; refine ⟨?_, ih⟩
          rcases le_or_gt j.castSucc.succ k.castSucc with hjk | hkj
          · have hlt : x j < r₀ := (extendedNode_castSucc_succ x j) ▸
              (hx_ext.monotone hjk).trans_lt (by dsimp [r₀]; linarith)
            exact (hK j.succ).1.ne_bot_pos _
              ⟨sub_pos.mpr hlt, by linarith [hr₀_Ioo.2, (hx_Ioo j).1]⟩
          · have hlt : r₀ < x j := (extendedNode_castSucc_succ x j) ▸
              (by dsimp [r₀]; linarith : r₀ < extendedNode x k.succ).trans_le
                (hx_ext.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hkj)))
            exact (hK j.succ).1.ne_bot_neg _
              ⟨by linarith [hr₀_Ioo.1, (hx_Ioo j).2], sub_neg.mpr hlt⟩
      exact fun hbot ↦ hF_nbot <| le_bot_iff.mp <| (le_iSup₂ (f := fun r _ ↦
        sumTranslates (fun j r ↦ K j.succ r) (fun r ↦ (0 : EReal) + K 0 r) x r) r₀
        ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩).trans_eq
        ((intervalMax_def _ _ _ _).symm ▸ hbot)

private theorem isPeriodicFieldFun_zero (n : ℕ) :
    IsPeriodicFieldFun (n + 1) (fun _ : ℝ ↦ (0 : EReal)) := by
  rw [isPeriodicFieldFun_def]; refine ⟨fun _ ↦ rfl, ⟨0, fun _ ↦ le_rfl⟩, ?_⟩
  have hpos : (0 : ℝ) < n + 2 := by positivity
  refine ⟨Finset.univ.image (fun k : Fin (n + 2) ↦ (k.val : ℝ) / (n + 2 : ℝ)), fun t ht ↦ ?_, by
    rw [Finset.card_image_of_injective _ fun i j heq ↦ Fin.ext <| by
      exact_mod_cast (div_left_inj₀ hpos.ne').mp heq]; simp⟩
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨⟨div_nonneg (Nat.cast_nonneg _) hpos.le,
    (div_lt_one hpos).mpr (by exact_mod_cast k.isLt)⟩, EReal.coe_ne_bot 0⟩

private def tlmsEmbedPartial {n : ℕ} [NeZero n] {K : Fin (n + 1) → ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (hKs : ∀ j, IsSingularKernel (K j)) :
    ↥(tlmsOpenSimplex n) ≃ₜ ↥(partialTorusAdmissible K (fun _ ↦ (0 : EReal)) 0) where
  toFun y := ⟨Fin.cons 0 y.1, (finCons_zero_mem_partialTorusAdmissible_iff hK hKs).mpr y.2⟩
  invFun z := ⟨fun j ↦ z.1 j.succ, (finCons_zero_mem_partialTorusAdmissible_iff hK hKs).mp <| by
    rw [show (Fin.cons 0 fun j ↦ z.1 j.succ) = z.1 from by
      ext i; cases i using Fin.cases with
      | zero => simp [(mem_partialTorusAdmissible_iff.mp z.2).2.1] | succ j => simp]
    exact z.2⟩
  left_inv y := Subtype.ext (by ext j; simp)
  right_inv z := Subtype.ext (by
    ext i; cases i using Fin.cases with
    | zero => simp [(mem_partialTorusAdmissible_iff.mp z.2).2.1] | succ j => simp)
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i ↦ by
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact continuous_const
    | succ j => simp only [Fin.cons_succ]; exact (continuous_apply j).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun j ↦ (continuous_apply j.succ).comp continuous_subtype_val) _

section TlmsHomeo

variable {n : ℕ} [NeZero n] {K : Fin (n + 1) → ℝ → EReal}
  (hK : ∀ j, IsPeriodicKernel (K j)) (hKs : ∀ j, IsSingularKernel (K j))
  (hC2 : ∀ j, ContDiffOn ℝ 2 (fun t ↦ (K j t).toReal) (Ioo (0 : ℝ) 1))
  (hneg : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, deriv^[2] (fun s ↦ (K j s).toReal) t < 0)

include hK hKs hC2 hneg

/-- **Section 6 (`thm:TLMS-homeo`)**: for singular $1$-periodic kernels $K_0, \dots, K_n$ belonging
to $C^2(0, 1)$ with $K_j'' < 0$, the difference mapping on `tlmsOpenSimplex n` (with $y_0 = 0$) is
a homeomorphism onto $\mathbb{R}^n$, obtained directly from `partialTorusDiffHomeomorph` at $J = 0$
and $a = 0$. -/
def tlmsDiffHomeomorph : ↥(tlmsOpenSimplex n) ≃ₜ (Fin n → ℝ) :=
  (tlmsEmbedPartial hK hKs).trans (partialTorusDiffHomeomorph hK hKs
    (fun j ↦ isStrictConcaveKernel_of_contDiffOn_deriv2_neg (hK j) (hC2 j) (hneg j))
    (isPeriodicFieldFun_zero n) 0)

/-- Forward evaluation of `tlmsDiffHomeomorph`. -/
@[simp] theorem tlmsDiffHomeomorph_apply (y : ↥(tlmsOpenSimplex n)) :
    tlmsDiffHomeomorph hK hKs hC2 hneg y =
      partialTorusDiffMap K (fun _ ↦ (0 : EReal)) (Fin.cons 0 y.1) :=
  partialTorusDiffHomeomorph_apply hK hKs
    (fun j ↦ isStrictConcaveKernel_of_contDiffOn_deriv2_neg (hK j) (hC2 j) (hneg j))
    (isPeriodicFieldFun_zero n) 0 (tlmsEmbedPartial hK hKs y)

/-- Inverse evaluation of `tlmsDiffHomeomorph`. -/
@[simp] theorem tlmsDiffHomeomorph_symm_apply (v : Fin n → ℝ) :
    partialTorusDiffMap K (fun _ ↦ (0 : EReal))
        (Fin.cons 0 ((tlmsDiffHomeomorph hK hKs hC2 hneg).symm v).1) = v := by
  rw [← tlmsDiffHomeomorph_apply hK hKs hC2 hneg]
  exact (tlmsDiffHomeomorph hK hKs hC2 hneg).apply_symm_apply v

end TlmsHomeo

end Papers.arxiv_2309_06083
