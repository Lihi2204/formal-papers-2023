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

public import PaperLib.Analysis.SumOfTranslates.Defs
public import Papers.arxiv_2309_06083.TrigPoly

import PaperLib.Analysis.SumOfTranslates.Continuity
import PaperLib.Analysis.SumOfTranslates.Extrema
import PaperLib.Analysis.SumOfTranslates.TorusContinuity
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The Weighted Trigonometric Bojanov--Chebyshev and Torus Minimax/Maximin Theorems

This module formalizes Sections 1 and 5 of Nagy and Révész (`arXiv:2309.06083v1`):

1. **Weighted trigonometric Bojanov--Chebyshev theorem (Section 1, `thm:Bojanov`)**:
   `HasCyclicReOrder`, `bojanovMinimax`, `bojanovMinimax_eq_exp_torusMinimax`, and
   `bojanovChebyshev_extremal`, proving existence of real, strictly cyclically ordered
   equioscillating extremal nodes.
2. **Minimax and maximin theorems (Section 5)**: strictly concave kernels
   (`torusMinimax_strictConcave`, `torusMaximin_strictConcave`), general singular concave kernels
   (`torusMinimax_general`, `torusMaximin_general`), and the nonsingular-kernel example
   (`nonsingExField`, `nonsingularKernel_counterexample`).

## Main declarations

* `Papers.arxiv_2309_06083.HasCyclicReOrder`, `Papers.arxiv_2309_06083.bojanovMinimax`,
  `Papers.arxiv_2309_06083.bojanovMinimax_eq_exp_torusMinimax`,
  `Papers.arxiv_2309_06083.bojanovChebyshev_extremal`.
* `Papers.arxiv_2309_06083.torusMinimax_strictConcave`,
  `Papers.arxiv_2309_06083.torusMaximin_strictConcave`,
  `Papers.arxiv_2309_06083.torusMinimax_general`,
  `Papers.arxiv_2309_06083.torusMaximin_general`.
* `Papers.arxiv_2309_06083.nonsingExField`,
  `Papers.arxiv_2309_06083.isPeriodicFieldFun_nonsingExField`,
  `Papers.arxiv_2309_06083.nonsingularKernel_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2309.06083v1`): Section 1 (`thm:Bojanov`)
  and Section 5 (`thm:minimax`, `thm:maximin`, `thm:genminimax`, `thm:maximin-nonstrict`, and
  Section 5.4 Example).

## Formalization Notes

None in this module.
-/

public noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2309_06083

/-! ### Weighted trigonometric Bojanov--Chebyshev theorem -/

/-- A complex node vector $z \in \mathbb{C}^n$ satisfies the cyclic real-part ordering condition
if there exists $c \in [0, 1)$ with
$c \le \mathrm{Re}\, z_0 \le \dots \le \mathrm{Re}\, z_{n-1} \le c + 1$. -/
def HasCyclicReOrder {n : ℕ} (z : Fin n → ℂ) : Prop :=
  ∃ c ∈ Ico (0 : ℝ) 1, Monotone (fun j ↦ (z j).re) ∧ ∀ j, (z j).re ∈ Icc c (c + 1)

/-- Characterization of `HasCyclicReOrder`. -/
@[simp, grind =]
theorem hasCyclicReOrder_iff {n : ℕ} {z : Fin n → ℂ} :
    HasCyclicReOrder z ↔
      ∃ c ∈ Ico (0 : ℝ) 1, Monotone (fun j ↦ (z j).re) ∧ ∀ j, (z j).re ∈ Icc c (c + 1) :=
  Iff.rfl

/-- The weighted trigonometric Bojanov--Chebyshev minimax value $M(w, \nu)$ over monic
generalized trigonometric polynomials with cyclically ordered real parts. -/
@[expose] def bojanovMinimax {n : ℕ} (w : ℝ → ℝ) (ν : Fin n → ℝ) : ℝ :=
  sInf { m | ∃ z : Fin n → ℂ, HasCyclicReOrder z ∧ m = weightedSupNorm w (monicGenTrigPoly ν z) }

/-- Unfolding lemma for `bojanovMinimax`. -/
theorem bojanovMinimax_def {n : ℕ} (w : ℝ → ℝ) (ν : Fin n → ℝ) :
    bojanovMinimax w ν =
      sInf { m | ∃ z : Fin n → ℂ,
        HasCyclicReOrder z ∧ m = weightedSupNorm w (monicGenTrigPoly ν z) } := rfl

private theorem ereal_toReal_coe_mul_eq' {c : ℝ} {x : EReal} (hc : 0 ≤ c) :
    ((c : EReal) * x).toReal = c * x.toReal := by
  rcases eq_or_ne x ⊥ with rfl | hnb
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp
    · simp [EReal.coe_mul_bot_of_pos hc_pos]
  · rcases eq_or_ne x ⊤ with rfl | hnt
    · rcases eq_or_lt_of_le hc with rfl | hc_pos
      · simp
      · simp [EReal.coe_mul_top_of_pos hc_pos]
    · have hx : x = (x.toReal : EReal) := (EReal.coe_toReal hnt hnb).symm
      conv_lhs => rw [hx, ← EReal.coe_mul, EReal.toReal_coe]

private theorem isKernelFun_const_mul' {c : ℝ} (hc : 0 < c) {K : ℝ → EReal}
    (hK : SumOfTranslates.IsKernelFun K) :
    SumOfTranslates.IsKernelFun (fun s ↦ (c : EReal) * K s) where
  ne_top t ht := (EReal.mul_ne_top _ _).mpr
    ⟨Or.inl (EReal.coe_ne_bot _), Or.inl (EReal.coe_nonneg.mpr hc.le),
     Or.inl (EReal.coe_ne_top _), Or.inr (hK.ne_top t ht)⟩
  ne_bot_neg t ht := by
    have hcoe : K t = ((K t).toReal : EReal) :=
      (EReal.coe_toReal (hK.ne_top t ⟨ht.1.le, ht.2.le.trans zero_le_one⟩)
        (hK.ne_bot_neg t ht)).symm
    rw [hcoe, ← EReal.coe_mul]
    exact EReal.coe_ne_bot _
  ne_bot_pos t ht := by
    have hcoe : K t = ((K t).toReal : EReal) :=
      (EReal.coe_toReal (hK.ne_top t ⟨by linarith [ht.1], ht.2.le⟩) (hK.ne_bot_pos t ht)).symm
    rw [hcoe, ← EReal.coe_mul]
    exact EReal.coe_ne_bot _
  concave_neg :=
    (hK.concave_neg.smul hc.le).congr fun t _ ↦ (ereal_toReal_coe_mul_eq' hc.le).symm
  concave_pos :=
    (hK.concave_pos.smul hc.le).congr fun t _ ↦ (ereal_toReal_coe_mul_eq' hc.le).symm
  continuousAt_zero := EReal.Tendsto.const_mul hK.continuousAt_zero
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  continuousWithinAt_neg_one := EReal.Tendsto.const_mul hK.continuousWithinAt_neg_one
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  continuousWithinAt_one := EReal.Tendsto.const_mul hK.continuousWithinAt_one
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))

private theorem isPeriodicKernel_weighted_logSin {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) :
    ∀ j, SumOfTranslates.IsPeriodicKernel
      (fun s ↦ (ν j : EReal) * SumOfTranslates.logSinKernel s) := fun j ↦
  ⟨isKernelFun_const_mul' (hν j) SumOfTranslates.isPeriodicKernel_logSinKernel.1,
    fun s ↦ by dsimp only; rw [SumOfTranslates.periodic_logSinKernel s]⟩

private theorem hasCyclicReOrder_sub_floor {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : x ∈ SumOfTranslates.liftedCyclicSimplex n) :
    HasCyclicReOrder (fun j ↦ ((x j - (⌊x 0⌋ : ℝ) : ℝ) : ℂ)) := by
  have hmono : Monotone x := (SumOfTranslates.mem_liftedCyclicSimplex_iff.mp hx).1
  have hwrap : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ≤ x 0 + 1 :=
    (SumOfTranslates.mem_liftedCyclicSimplex_iff.mp hx).2 (NeZero.pos n)
  refine ⟨Int.fract (x 0), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, fun j ↦ ?_⟩
  · intro i j hij; simp only [Complex.ofReal_re]; linarith [hmono hij]
  · simp only [Complex.ofReal_re, Int.fract]
    refine ⟨by linarith [hmono (Fin.zero_le j)], ?_⟩
    have hj : x j ≤ x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
      hmono (Fin.le_def.mpr (by have := j.isLt; dsimp; omega))
    linarith

private theorem exp_torusMaxSup_le_weighted {n : ℕ} [NeZero n] {w : ℝ → ℝ}
    (hw_per : Function.Periodic w 1) (hw_nonneg : ∀ t, 0 ≤ w t)
    (hw_bdd : ∃ B : ℝ, ∀ t, w t ≤ B)
    (hw_pos : ∃ s : Finset UnitAddCircle,
      (∀ y ∈ s, 0 < w (SumOfTranslates.torusLift0 y)) ∧ n < s.card)
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) (z : Fin n → ℂ) (hz : HasCyclicReOrder z) :
    Real.exp (SumOfTranslates.torusMinimax
        (fun j s ↦ (ν j : EReal) * SumOfTranslates.logSinKernel s) (weightField w)).toReal ≤
      weightedSupNorm w (monicGenTrigPoly ν z) := by
  let Kν : Fin n → ℝ → EReal := fun j s ↦ (ν j : EReal) * SumOfTranslates.logSinKernel s
  let J : ℝ → EReal := weightField w
  have hKν := isPeriodicKernel_weighted_logSin hν
  have hJ : SumOfTranslates.IsPeriodicFieldFun n J :=
    isPeriodicFieldFun_weightField hw_per hw_bdd hw_pos
  obtain ⟨c, _, hmono, hcc⟩ := hz
  let x : Fin n → ℝ := fun j ↦ (z j).re
  have hx_lifted : x ∈ SumOfTranslates.liftedCyclicSimplex n := by
    rw [SumOfTranslates.mem_liftedCyclicSimplex_iff]
    refine ⟨hmono, fun hn ↦ ?_⟩
    have hc1 := (hcc ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).2
    have hc0 := (hcc ⟨0, hn⟩).1
    have h0_eq : (⟨0, hn⟩ : Fin n) = 0 := rfl
    rw [h0_eq] at hc0
    dsimp [x]; linarith
  let y : Fin n → UnitAddCircle := fun j ↦ (x j : UnitAddCircle)
  have hy_mem : y ∈ SumOfTranslates.closedTorusSimplex n :=
    SumOfTranslates.mem_closedTorusSimplex_iff.mpr ⟨x, hx_lifted, fun _ ↦ rfl⟩
  have hle_sup : SumOfTranslates.torusMinimax Kν J ≤ SumOfTranslates.torusMaxSup Kν J y := by
    rw [SumOfTranslates.torusMinimax_def]; exact iInf₂_le y hy_mem
  have htoReal : (SumOfTranslates.torusMinimax Kν J).toReal ≤
      (SumOfTranslates.torusMaxSup Kν J y).toReal :=
    EReal.toReal_le_toReal hle_sup (SumOfTranslates.torusMinimax_ne_bot hKν hJ)
      (SumOfTranslates.torusMaxSup_ne_top hKν hJ.2.1 y)
  have hexp_eq := exp_torusMaxSup_weightField hw_per hw_nonneg hw_bdd hw_pos hν x
  exact (Real.exp_le_exp.mpr htoReal).trans (hexp_eq.le.trans
    (weightedSupNorm_monic_realPart_le hw_nonneg hw_bdd hν z))

/-- Under the hypotheses of the weighted trigonometric Bojanov--Chebyshev theorem,
$\exp(M^*(\overline{L}))$ equals the Bojanov--Chebyshev minimax value $M(w, \nu)$. -/
theorem bojanovMinimax_eq_exp_torusMinimax {n : ℕ} [NeZero n] {w : ℝ → ℝ}
    (hw_per : Function.Periodic w 1) (hw_nonneg : ∀ t, 0 ≤ w t)
    (hw_bdd : ∃ B : ℝ, ∀ t, w t ≤ B)
    (hw_pos : ∃ s : Finset UnitAddCircle,
      (∀ y ∈ s, 0 < w (SumOfTranslates.torusLift0 y)) ∧ n < s.card)
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) :
    bojanovMinimax w ν =
      Real.exp (SumOfTranslates.torusMinimax
        (fun j s ↦ (ν j : EReal) * SumOfTranslates.logSinKernel s) (weightField w)).toReal := by
  let Kν : Fin n → ℝ → EReal := fun j s ↦ (ν j : EReal) * SumOfTranslates.logSinKernel s
  let J : ℝ → EReal := weightField w
  have hJ := isPeriodicFieldFun_weightField hw_per hw_bdd hw_pos
  obtain ⟨y, hy_open, hy_min, _⟩ := SumOfTranslates.exists_torusMinimax_equioscillating
    hν SumOfTranslates.isPeriodicKernel_logSinKernel
    SumOfTranslates.isSingularKernel_logSinKernel hJ
  obtain ⟨x0, hx0_open, hx0_proj⟩ := SumOfTranslates.mem_openTorusSimplex_iff.mp hy_open
  have hx0_lifted : x0 ∈ SumOfTranslates.liftedCyclicSimplex n :=
    ⟨hx0_open.1.monotone, fun hn ↦ (hx0_open.2 hn).le⟩
  let x : Fin n → ℝ := fun j ↦ x0 j - (⌊x0 0⌋ : ℝ)
  have hx_ord : HasCyclicReOrder (fun j ↦ (x j : ℂ)) := hasCyclicReOrder_sub_floor hx0_lifted
  have hx_proj : (fun j ↦ (x j : UnitAddCircle)) = y := by
    ext j
    have hsub : (x j : UnitAddCircle) =
        (x0 j : UnitAddCircle) - (((⌊x0 0⌋ : ℤ) : ℝ) : UnitAddCircle) := by
      simp [x, QuotientAddGroup.mk_sub]
    have hper : (((⌊x0 0⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨⌊x0 0⌋, by simp⟩
    rw [hsub, hper, sub_zero, hx0_proj j]
  have hne : { m | ∃ z : Fin n → ℂ,
      HasCyclicReOrder z ∧ m = weightedSupNorm w (monicGenTrigPoly ν z) }.Nonempty :=
    ⟨_, _, hx_ord, rfl⟩
  refine le_antisymm ?_ ?_
  · have hmem : weightedSupNorm w (monicGenTrigPoly ν (fun j ↦ (x j : ℂ))) ∈
        { m | ∃ z : Fin n → ℂ,
          HasCyclicReOrder z ∧ m = weightedSupNorm w (monicGenTrigPoly ν z) } :=
      ⟨_, hx_ord, rfl⟩
    have hsup : weightedSupNorm w (monicGenTrigPoly ν (fun j ↦ (x j : ℂ))) =
        Real.exp (SumOfTranslates.torusMinimax Kν J).toReal := by
      rw [← exp_torusMaxSup_weightField hw_per hw_nonneg hw_bdd hw_pos hν x, hx_proj, hy_min]
    have hbdd : BddBelow { m | ∃ z : Fin n → ℂ,
        HasCyclicReOrder z ∧ m = weightedSupNorm w (monicGenTrigPoly ν z) } := by
      refine ⟨0, ?_⟩
      rintro m ⟨z, _, rfl⟩
      exact Real.sSup_nonneg fun _ ⟨_, hr⟩ ↦ hr ▸ mul_nonneg (hw_nonneg _) (abs_nonneg _)
    exact (csInf_le hbdd hmem).trans_eq hsup
  · rw [bojanovMinimax_def]
    refine le_csInf hne ?_
    rintro _ ⟨z, hz, rfl⟩
    exact exp_torusMaxSup_le_weighted hw_per hw_nonneg hw_bdd hw_pos hν z hz

/-- For $n \ge 1$, positive weights $\nu_0, \dots, \nu_{n-1} > 0$, and an upper bounded,
nonnegative, $1$-periodic weight $w$ attaining positive values at more than $n$ points of
$\mathbb{T}$, there exists a real extremal node configuration $x^* \in \mathbb{R}^n$ whose cyclic
order is strict ($c < x^*_0 < \dots < x^*_{n-1} < c + 1$ for some $c \in \mathbb{R}$), whose
projections to $\mathbb{T}$ are distinct and lie in $L$, which achieves `bojanovMinimax w ν`, and
which satisfies the equioscillation property across all $n$ cyclic arcs. -/
theorem bojanovChebyshev_extremal {n : ℕ} [NeZero n] {w : ℝ → ℝ}
    (hw_per : Function.Periodic w 1) (hw_nonneg : ∀ t, 0 ≤ w t)
    (hw_bdd : ∃ B : ℝ, ∀ t, w t ≤ B)
    (hw_pos : ∃ s : Finset UnitAddCircle,
      (∀ y ∈ s, 0 < w (SumOfTranslates.torusLift0 y)) ∧ n < s.card)
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j) :
    ∃ x : Fin n → ℝ,
      HasCyclicReOrder (fun j ↦ (x j : ℂ)) ∧
      (fun j ↦ (x j : UnitAddCircle)) ∈ SumOfTranslates.openTorusSimplex n ∧
      Function.Injective (fun j ↦ (x j : UnitAddCircle)) ∧
      (∃ c : ℝ, c < x 0 ∧ StrictMono x ∧
        x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ < c + 1) ∧
      weightedSupNorm w (monicGenTrigPoly ν (fun j ↦ (x j : ℂ))) = bojanovMinimax w ν ∧
      ∀ k : Fin n,
        sSup ((fun t ↦ w t * monicGenTrigPoly ν (fun j ↦ (x j : ℂ)) t) ''
          SumOfTranslates.liftedArc x k) = bojanovMinimax w ν := by
  let Kν : Fin n → ℝ → EReal := fun j s ↦ (ν j : EReal) * SumOfTranslates.logSinKernel s
  let J : ℝ → EReal := weightField w
  have hKν := isPeriodicKernel_weighted_logSin hν
  have hJ := isPeriodicFieldFun_weightField hw_per hw_bdd hw_pos
  obtain ⟨y, hy_open, hy_min, hy_equi⟩ := SumOfTranslates.exists_torusMinimax_equioscillating
    hν SumOfTranslates.isPeriodicKernel_logSinKernel
    SumOfTranslates.isSingularKernel_logSinKernel hJ
  obtain ⟨x0, hx0_open, hx0_proj⟩ := SumOfTranslates.mem_openTorusSimplex_iff.mp hy_open
  have hx0_lifted : x0 ∈ SumOfTranslates.liftedCyclicSimplex n :=
    ⟨hx0_open.1.monotone, fun hn ↦ (hx0_open.2 hn).le⟩
  let x : Fin n → ℝ := fun j ↦ x0 j - (⌊x0 0⌋ : ℝ)
  have hx_open : x ∈ SumOfTranslates.openLiftedCyclicSimplex n := by
    rw [SumOfTranslates.mem_openLiftedCyclicSimplex_iff]
    refine ⟨fun i j hij ↦ by dsimp [x]; linarith [hx0_open.1 hij], fun hn ↦ ?_⟩
    have hwrap0 := hx0_open.2 hn
    have h0_eq : (⟨0, hn⟩ : Fin n) = 0 := rfl
    rw [h0_eq] at hwrap0 ⊢
    change x0 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - (⌊x0 0⌋ : ℝ) <
      (x0 0 - (⌊x0 0⌋ : ℝ)) + 1
    linarith
  have hx_lifted : x ∈ SumOfTranslates.liftedCyclicSimplex n :=
    ⟨hx_open.1.monotone, fun hn ↦ (hx_open.2 hn).le⟩
  have hx_wrap : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ < x 0 + 1 := by
    simpa using hx_open.2 (NeZero.pos n)
  have hx_proj : (fun j ↦ (x j : UnitAddCircle)) = y := by
    ext j
    have hsub : (x j : UnitAddCircle) =
        (x0 j : UnitAddCircle) - (((⌊x0 0⌋ : ℤ) : ℝ) : UnitAddCircle) := by
      simp [x, QuotientAddGroup.mk_sub]
    have hper : (((⌊x0 0⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨⌊x0 0⌋, by simp⟩
    rw [hsub, hper, sub_zero, hx0_proj j]
  have hx_inj_le : ∀ a b : Fin n, a ≤ b →
      (x a : UnitAddCircle) = (x b : UnitAddCircle) → a = b := by
    intro a b hab heq
    have hdiff_nn : 0 ≤ x b - x a := sub_nonneg.mpr (hx_open.1.monotone hab)
    have hdiff_lt : x b - x a < 1 := by
      have ha0 : x 0 ≤ x a := hx_open.1.monotone (Fin.zero_le a)
      have hb_last : x b ≤ x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
        hx_open.1.monotone (Fin.le_def.mpr (by have := b.isLt; dsimp; omega))
      linarith
    have hcoe0 : ((x b - x a : ℝ) : UnitAddCircle) = 0 := by
      rw [QuotientAddGroup.mk_sub, heq, sub_self]
    have h0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨hdiff_nn, hdiff_lt⟩).mp hcoe0
    exact hx_open.1.injective (by linarith)
  have hx_inj : Function.Injective (fun j ↦ (x j : UnitAddCircle)) := fun i j hij ↦ by
    rcases le_total i j with hle | hle
    · exact hx_inj_le i j hle hij
    · exact (hx_inj_le j i hle hij.symm).symm
  have hM_eq := bojanovMinimax_eq_exp_torusMinimax hw_per hw_nonneg hw_bdd hw_pos hν
  have hsup_eq : weightedSupNorm w (monicGenTrigPoly ν (fun j ↦ (x j : ℂ))) =
      bojanovMinimax w ν := by
    rw [← exp_torusMaxSup_weightField hw_per hw_nonneg hw_bdd hw_pos hν x, hx_proj, hy_min, hM_eq]
  have hc_ex : ∃ c : ℝ, c < x 0 ∧ StrictMono x ∧
      x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ < c + 1 :=
    ⟨(x 0 + (x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ - 1)) / 2,
      by linarith, hx_open.1, by linarith⟩
  refine ⟨x, hasCyclicReOrder_sub_floor hx0_lifted, hx_proj ▸ hy_open, hx_inj, hc_ex, hsup_eq,
    fun k ↦ ?_⟩
  have hdiag : n = 1 ∨ y ∉ SumOfTranslates.torusDiag n := by
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · refine Or.inr fun hd ↦ ?_
      have hne01 : (0 : Fin n) ≠ ⟨1, by have := NeZero.pos n; omega⟩ := by
        intro h; have := congrArg Fin.val h; norm_num at this
      exact hne01 (hx_inj (by rw [hx_proj]; exact hd 0 ⟨1, by have := NeZero.pos n; omega⟩))
  have harc_eq_sup :
      SumOfTranslates.liftedArcMax Kν J x k = SumOfTranslates.torusMaxSup Kν J y := by
    rw [SumOfTranslates.liftedArcMax_eq_torusArcMax (fun j ↦ (hKν j).2) hJ.1 hx_lifted
      (hx_proj ▸ hdiag) k, hx_proj, SumOfTranslates.torusMaxSup_eq_iSup_torusArcMax _ _
      (SumOfTranslates.mem_closedTorusSimplex_iff.mpr ⟨x, hx_lifted, fun j ↦ congrFun hx_proj j⟩)]
    refine le_antisymm (le_iSup _ k) (iSup_le fun j ↦ (hy_equi j k).le)
  have hne_bot : SumOfTranslates.liftedArcMax Kν J x k ≠ ⊥ := by
    rw [harc_eq_sup]; exact SumOfTranslates.torusMaxSup_ne_bot hKν hJ y
  rw [← exp_liftedArcMax_weightField hw_nonneg hw_bdd hν hx_lifted k hne_bot, harc_eq_sup, hy_min,
    hM_eq]

/-! ### Minimax, maximin, and nonsingular counterexample -/

/-- For positive weights $\nu_j > 0$, a singular, strictly concave $1$-periodic kernel $K$, and a
$1$-periodic $n$-field $J$, there exists an open-simplex minimax point $y \in L$ which is
equioscillating. -/
theorem torusMinimax_strictConcave {n : ℕ} [NeZero n]
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j)
    {K : ℝ → EReal} (hK : SumOfTranslates.IsPeriodicKernel K)
    (hKs : SumOfTranslates.IsSingularKernel K)
    (hKsc : SumOfTranslates.IsStrictConcaveKernel K)
    {J : ℝ → EReal} (hJ : SumOfTranslates.IsPeriodicFieldFun n J) :
    ∃ y ∈ SumOfTranslates.openTorusSimplex n,
      SumOfTranslates.torusMaxSup (fun j s ↦ (ν j : EReal) * K s) J y =
        SumOfTranslates.torusMinimax (fun j s ↦ (ν j : EReal) * K s) J ∧
      SumOfTranslates.IsTorusEquioscillating (fun j s ↦ (ν j : EReal) * K s) J y :=
  SumOfTranslates.exists_torusMinimax_equioscillating_of_strictConcave hν hK hKs hKsc hJ

/-- For positive weights $\nu_j > 0$, a singular, strictly concave $1$-periodic kernel $K$, and a
$1$-periodic $n$-field $J$, there exists an open-simplex maximin point $z \in L$ which is
equioscillating. -/
theorem torusMaximin_strictConcave {n : ℕ} [NeZero n]
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j)
    {K : ℝ → EReal} (hK : SumOfTranslates.IsPeriodicKernel K)
    (hKs : SumOfTranslates.IsSingularKernel K)
    (hKsc : SumOfTranslates.IsStrictConcaveKernel K)
    {J : ℝ → EReal} (hJ : SumOfTranslates.IsPeriodicFieldFun n J) :
    ∃ z ∈ SumOfTranslates.openTorusSimplex n,
      SumOfTranslates.torusMaxInf (fun j s ↦ (ν j : EReal) * K s) J z =
        SumOfTranslates.torusMaximin (fun j s ↦ (ν j : EReal) * K s) J ∧
      SumOfTranslates.IsTorusEquioscillating (fun j s ↦ (ν j : EReal) * K s) J z :=
  SumOfTranslates.exists_torusMaximin_equioscillating_of_strictConcave hν hK hKs hKsc hJ

/-- For positive weights $\nu_j > 0$, a singular $1$-periodic kernel $K$ (not necessarily
strictly concave), and a $1$-periodic $n$-field $J$, there exists an open-simplex minimax point
$w^* \in L$ which is equioscillating. -/
theorem torusMinimax_general {n : ℕ} [NeZero n]
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j)
    {K : ℝ → EReal} (hK : SumOfTranslates.IsPeriodicKernel K)
    (hKs : SumOfTranslates.IsSingularKernel K)
    {J : ℝ → EReal} (hJ : SumOfTranslates.IsPeriodicFieldFun n J) :
    ∃ w ∈ SumOfTranslates.openTorusSimplex n,
      SumOfTranslates.torusMaxSup (fun j s ↦ (ν j : EReal) * K s) J w =
        SumOfTranslates.torusMinimax (fun j s ↦ (ν j : EReal) * K s) J ∧
      SumOfTranslates.IsTorusEquioscillating (fun j s ↦ (ν j : EReal) * K s) J w :=
  SumOfTranslates.exists_torusMinimax_equioscillating hν hK hKs hJ

/-- For positive weights $\nu_j > 0$, a singular $1$-periodic kernel $K$ (not necessarily
strictly concave), and a $1$-periodic $n$-field $J$, there exists an open-simplex maximin point
$z^* \in L$ which is equioscillating. -/
theorem torusMaximin_general {n : ℕ} [NeZero n]
    {ν : Fin n → ℝ} (hν : ∀ j, 0 < ν j)
    {K : ℝ → EReal} (hK : SumOfTranslates.IsPeriodicKernel K)
    (hKs : SumOfTranslates.IsSingularKernel K)
    {J : ℝ → EReal} (hJ : SumOfTranslates.IsPeriodicFieldFun n J) :
    ∃ z ∈ SumOfTranslates.openTorusSimplex n,
      SumOfTranslates.torusMaxInf (fun j s ↦ (ν j : EReal) * K s) J z =
        SumOfTranslates.torusMaximin (fun j s ↦ (ν j : EReal) * K s) J ∧
      SumOfTranslates.IsTorusEquioscillating (fun j s ↦ (ν j : EReal) * K s) J z :=
  SumOfTranslates.exists_torusMaximin_equioscillating hν hK hKs hJ

/-- External $1$-periodic $2$-field for the nonsingular-kernel counterexample:
$J(t) = 1 - 1/\ell$ when $\mathrm{fract}(t) = 1/\ell$ ($\ell \in \mathbb{N}, \ell \ge 2$), and
$J(t) = 0$ otherwise. -/
def nonsingExField (t : ℝ) : EReal := by
  classical
  exact if ∃ ℓ : ℕ, 2 ≤ ℓ ∧ Int.fract t = 1 / (ℓ : ℝ) then ((1 - Int.fract t : ℝ) : EReal) else 0

/-- `nonsingExField` is a $1$-periodic $2$-field function bounded in $[0, 1)$. -/
theorem isPeriodicFieldFun_nonsingExField :
    SumOfTranslates.IsPeriodicFieldFun 2 nonsingExField := by
  rw [SumOfTranslates.isPeriodicFieldFun_def]
  refine ⟨fun t ↦ ?_, ⟨1, fun t ↦ ?_⟩, ⟨{0, 1 / 2, 1 / 3}, fun t ht ↦ ?_, by norm_num⟩⟩
  · unfold nonsingExField
    rw [Int.fract_add_one]
  · unfold nonsingExField
    split_ifs
    · exact EReal.coe_le_coe_iff.mpr (by linarith [Int.fract_nonneg t])
    · norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> refine ⟨by norm_num, ?_⟩ <;>
      · unfold nonsingExField
        split_ifs
        · exact EReal.coe_ne_bot _
        · norm_num

private theorem nonsingExField_lt_one (t : ℝ) : nonsingExField t < 1 := by
  unfold nonsingExField
  split_ifs with h
  · obtain ⟨ℓ, hℓ, hf⟩ := h
    have hpos : 0 < Int.fract t := by rw [hf]; positivity
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  · norm_num

private theorem nonsingExField_le_sub_of_le_fract {a t : ℝ} (hat : a ≤ Int.fract t) :
    nonsingExField t ≤ ((1 - a : ℝ) : EReal) := by
  unfold nonsingExField
  split_ifs
  · exact EReal.coe_le_coe_iff.mpr (by linarith)
  · exact EReal.coe_le_coe_iff.mpr (by linarith [Int.fract_lt_one t])

private theorem nonsingExField_one : nonsingExField 1 = 0 := by
  unfold nonsingExField
  split_ifs with h
  · obtain ⟨ℓ, _, hf⟩ := h
    simp only [Int.fract_one] at hf
    have hpos : (0 : ℝ) < 1 / (ℓ : ℝ) := by positivity
    linarith
  · rfl

private theorem nonsingExField_inv (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    nonsingExField (1 / (ℓ : ℝ)) = ((1 - 1 / (ℓ : ℝ) : ℝ) : EReal) := by
  have hf : Int.fract (1 / (ℓ : ℝ)) = 1 / (ℓ : ℝ) :=
    Int.fract_eq_self.mpr ⟨by positivity, by
      rw [one_div, inv_lt_one_iff₀]; exact Or.inr (by exact_mod_cast (by omega : 1 < ℓ))⟩
  unfold nonsingExField
  split_ifs with h
  · rw [hf]
  · exfalso; exact h ⟨ℓ, hℓ, hf⟩

private theorem iSup_nonsingExField_of_small {S : Set UnitAddCircle} {δ : ℝ} (hδ : 0 < δ)
    (hS : ∀ ℓ : ℕ, 2 ≤ ℓ → 1 / (ℓ : ℝ) ≤ δ → ((1 / (ℓ : ℝ) : ℝ) : UnitAddCircle) ∈ S) :
    (⨆ t ∈ S, SumOfTranslates.torusFun nonsingExField t) = 1 := by
  refine le_antisymm (iSup₂_le fun t _ ↦ (nonsingExField_lt_one _).le) ?_
  refine le_of_forall_lt fun c hc ↦ ?_
  rcases eq_or_ne c ⊥ with rfl | hcb
  · refine lt_of_lt_of_le (EReal.bot_lt_coe (1 / 2 : ℝ)) ?_
    obtain ⟨ℓ, hℓ⟩ := exists_nat_gt (max (2 : ℝ) (1 / δ))
    have hℓ2 : 2 ≤ ℓ := Nat.le_of_lt (by exact_mod_cast (le_max_left 2 (1 / δ)).trans_lt hℓ)
    have hℓδ : 1 / (ℓ : ℝ) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := (le_max_right (2 : ℝ) (1 / δ)).trans_lt hℓ
      rw [div_lt_iff₀ hδ] at h1; linarith
    refine le_trans ?_ (le_iSup₂ (f := fun t _ ↦ SumOfTranslates.torusFun nonsingExField t)
      ((1 / (ℓ : ℝ) : ℝ) : UnitAddCircle) (hS ℓ hℓ2 hℓδ))
    rw [SumOfTranslates.torusFun_coe_of_periodic isPeriodicFieldFun_nonsingExField.1,
      nonsingExField_inv ℓ hℓ2, EReal.coe_le_coe_iff]
    have h2l : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ2
    have : 1 / (ℓ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2l
    linarith
  · have hct : c ≠ ⊤ := ne_top_of_lt hc
    lift c to ℝ using ⟨hct, hcb⟩
    have hc1 : c < 1 := EReal.coe_lt_coe_iff.mp hc
    obtain ⟨ℓ, hℓ⟩ := exists_nat_gt (max (max (2 : ℝ) (1 / δ)) (1 / (1 - c)))
    have hℓ2 : 2 ≤ ℓ := Nat.le_of_lt (by
      exact_mod_cast ((le_max_left 2 (1 / δ)).trans (le_max_left _ _)).trans_lt hℓ)
    have hℓδ : 1 / (ℓ : ℝ) ≤ δ := by
      have h1 := ((le_max_right (2 : ℝ) (1 / δ)).trans (le_max_left _ _)).trans_lt hℓ
      rw [div_lt_iff₀ hδ] at h1
      rw [div_le_iff₀ (by positivity)]; linarith
    have hℓc : c < 1 - 1 / (ℓ : ℝ) := by
      have h1 := (le_max_right _ (1 / (1 - c))).trans_lt hℓ
      rw [div_lt_iff₀ (sub_pos.mpr hc1)] at h1
      have hdiv : 1 / (ℓ : ℝ) < 1 - c := by rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hℓc) ?_
    rw [← nonsingExField_inv ℓ hℓ2,
      ← SumOfTranslates.torusFun_coe_of_periodic isPeriodicFieldFun_nonsingExField.1]
    exact le_iSup₂ (f := fun t _ ↦ SumOfTranslates.torusFun nonsingExField t)
      ((1 / (ℓ : ℝ) : ℝ) : UnitAddCircle) (hS ℓ hℓ2 hℓδ)

private theorem iSup_nonsingExField_Icc_pos {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) :
    (⨆ t ∈ ((↑) : ℝ → UnitAddCircle) '' Icc a b,
      SumOfTranslates.torusFun nonsingExField t) < 1 := by
  have hle : (⨆ t ∈ ((↑) : ℝ → UnitAddCircle) '' Icc a b,
      SumOfTranslates.torusFun nonsingExField t) ≤ ((1 - min a (1 / 2) : ℝ) : EReal) := by
    refine iSup₂_le ?_
    rintro _ ⟨r, hr, rfl⟩
    rw [SumOfTranslates.torusFun_coe_of_periodic isPeriodicFieldFun_nonsingExField.1]
    rcases eq_or_lt_of_le (hr.2.trans hb) with rfl | hr1
    · rw [nonsingExField_one]
      exact EReal.coe_le_coe_iff.mpr (by linarith [min_le_right a (1 / 2)])
    · have hf : Int.fract r = r := Int.fract_eq_self.mpr ⟨ha.le.trans hr.1, hr1⟩
      exact (nonsingExField_le_sub_of_le_fract (hf ▸ hr.1)).trans
        (EReal.coe_le_coe_iff.mpr (by linarith [min_le_left a (1 / 2)]))
  exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr
    (by linarith [lt_min ha (by norm_num : (0 : ℝ) < 1 / 2)]))

private theorem torusArc_two_diag' (y : Fin 2 → UnitAddCircle)
    (hy : y ∈ SumOfTranslates.torusDiag 2) (k : Fin 2) :
    SumOfTranslates.torusArc y k = if k.val + 1 = 2 then univ else {y k} := by
  classical
  have hdef : SumOfTranslates.torusArc y k =
      if (2 : ℕ) = 1 then univ else if y ∈ SumOfTranslates.torusDiag 2 then
        if k.val + 1 = 2 then univ else {y k}
      else SumOfTranslates.torusClosedArc (y k) (y (k + 1)) := rfl
  simp only [hdef, hy]
  split_ifs with h1 <;> simp_all

/-- For the nonsingular kernel $K \equiv 0$ and $J = \mathrm{nonsingExField}$ ($n = 2$), there
is no equioscillating node system, every node system achieves the minimax value
$M^*(\overline{L}) = 1$, and $m^*(\overline{L}) = 1$ is never attained on $\overline{L}$. -/
theorem nonsingularKernel_counterexample :
    (∀ y : Fin 2 → UnitAddCircle,
      ¬ SumOfTranslates.IsTorusEquioscillating
          (fun (_ : Fin 2) (_ : ℝ) ↦ (0 : EReal)) nonsingExField y) ∧
    (∀ y : Fin 2 → UnitAddCircle,
      SumOfTranslates.torusMaxSup (fun (_ : Fin 2) (_ : ℝ) ↦ (0 : EReal)) nonsingExField y = 1) ∧
    SumOfTranslates.torusMinimax (fun (_ : Fin 2) (_ : ℝ) ↦ (0 : EReal)) nonsingExField = 1 ∧
    SumOfTranslates.torusMaximin (fun (_ : Fin 2) (_ : ℝ) ↦ (0 : EReal)) nonsingExField = 1 ∧
    (∀ y ∈ SumOfTranslates.closedTorusSimplex 2,
      SumOfTranslates.torusMaxInf
        (fun (_ : Fin 2) (_ : ℝ) ↦ (0 : EReal)) nonsingExField y < 1) := by
  let K0 : Fin 2 → ℝ → EReal := fun _ _ ↦ 0
  have hF_eq : ∀ y t, SumOfTranslates.torusSumTranslates K0 nonsingExField y t =
      SumOfTranslates.torusFun nonsingExField t := fun y t ↦ by
    rw [SumOfTranslates.torusSumTranslates_apply, SumOfTranslates.torusPureSumTranslates_apply]
    have hp0 : ∑ j : Fin 2, SumOfTranslates.torusFun (K0 j) (t - y j) = 0 := by
      simp [K0, SumOfTranslates.torusFun_def]
    rw [hp0, add_zero]
  have hsup_eq1 : ∀ y : Fin 2 → UnitAddCircle,
      SumOfTranslates.torusMaxSup K0 nonsingExField y = 1 := fun y ↦ by
    rw [SumOfTranslates.torusMaxSup_def]
    simp_rw [hF_eq]
    simpa using iSup_nonsingExField_of_small zero_lt_one fun _ _ _ ↦ Set.mem_univ _
  have harc_dichotomy : ∀ y : Fin 2 → UnitAddCircle,
      (SumOfTranslates.torusArcMax K0 nonsingExField y 0 < 1 ∧
        SumOfTranslates.torusArcMax K0 nonsingExField y 1 = 1) ∨
      (SumOfTranslates.torusArcMax K0 nonsingExField y 0 = 1 ∧
        SumOfTranslates.torusArcMax K0 nonsingExField y 1 < 1) := by
    intro y
    have hcoe_arc : ∀ (a b : ℝ) (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1),
        a < b →
        SumOfTranslates.torusClosedArc (a : UnitAddCircle) (b : UnitAddCircle) =
          ((↑) : ℝ → UnitAddCircle) '' Icc a b ∧
        SumOfTranslates.torusClosedArc (b : UnitAddCircle) (a : UnitAddCircle) =
          ((↑) : ℝ → UnitAddCircle) '' Icc b (1 + a) := by
      intro a b ha hb hab
      have hba : b - a ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hab.le, by linarith [ha.1, hb.2]⟩
      have hab1 : 1 + a - b ∈ Ico (0 : ℝ) 1 := ⟨by linarith [ha.1, hb.2], by linarith⟩
      have hinv1 :
          SumOfTranslates.torusCutInv (a : UnitAddCircle) (b : UnitAddCircle) = b - a := by
        have hc : (b : UnitAddCircle) = SumOfTranslates.torusCut (a : UnitAddCircle) (b - a) := by
          rw [SumOfTranslates.torusCut_apply, ← QuotientAddGroup.mk_add, sub_add_cancel]
        rw [hc, SumOfTranslates.torusCutInv_torusCut hba]
      have hinv2 :
          SumOfTranslates.torusCutInv (b : UnitAddCircle) (a : UnitAddCircle) = 1 + a - b := by
        have hc : (a : UnitAddCircle) =
            SumOfTranslates.torusCut (b : UnitAddCircle) (1 + a - b) := by
          simp only [SumOfTranslates.torusCut_apply]
          rw [← QuotientAddGroup.mk_add, show 1 + a - b + b = a + 1 by ring,
            QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
        rw [hc, SumOfTranslates.torusCutInv_torusCut hab1]
      constructor <;> ext t <;> simp only [SumOfTranslates.torusClosedArc_def, hinv1, hinv2,
        mem_image, mem_Icc, SumOfTranslates.torusCut_apply]
      · constructor
        · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
          exact ⟨s + a, ⟨by linarith, by linarith⟩, by rw [QuotientAddGroup.mk_add]⟩
        · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
          exact ⟨r - a, ⟨by linarith, by linarith⟩, by rw [← QuotientAddGroup.mk_add]; simp⟩
      · constructor
        · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
          exact ⟨s + b, ⟨by linarith, by linarith⟩, by rw [QuotientAddGroup.mk_add]⟩
        · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
          exact ⟨r - b, ⟨by linarith, by linarith⟩, by rw [← QuotientAddGroup.mk_add]; simp⟩
    let a := SumOfTranslates.torusLift0 (y 0)
    let b := SumOfTranslates.torusLift0 (y 1)
    have ha : a ∈ Ico (0 : ℝ) 1 := SumOfTranslates.torusLift0_mem_Ico (y 0)
    have hb : b ∈ Ico (0 : ℝ) 1 := SumOfTranslates.torusLift0_mem_Ico (y 1)
    have ha' : a ∈ Ico (0 : ℝ) (0 + 1) := by simpa using ha
    have hb' : b ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hb
    have ha_coe : (a : UnitAddCircle) = y 0 := SumOfTranslates.coe_torusLift0 (y 0)
    have hb_coe : (b : UnitAddCircle) = y 1 := SumOfTranslates.coe_torusLift0 (y 1)
    rcases lt_trichotomy a b with hab | hab | hba
    · have hnd : y ∉ SumOfTranslates.torusDiag 2 := fun hd ↦ by
        have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico ha' hb').mp
          (ha_coe.trans ((hd 0 1).trans hb_coe.symm))
        linarith
      have harc0 : SumOfTranslates.torusArc y 0 = ((↑) : ℝ → UnitAddCircle) '' Icc a b := by
        rw [SumOfTranslates.torusArc_of_not_mem_diag (by decide) hnd 0,
          show (0 + 1 : Fin 2) = 1 from rfl, ← ha_coe, ← hb_coe]
        exact (hcoe_arc a b ha hb hab).1
      have harc1 : SumOfTranslates.torusArc y 1 = ((↑) : ℝ → UnitAddCircle) '' Icc b (1 + a) := by
        rw [SumOfTranslates.torusArc_of_not_mem_diag (by decide) hnd 1,
          show (1 + 1 : Fin 2) = 0 from rfl, ← ha_coe, ← hb_coe]
        exact (hcoe_arc a b ha hb hab).2
      rw [SumOfTranslates.torusArcMax_def, SumOfTranslates.torusArcMax_def, harc0, harc1]
      simp_rw [hF_eq]
      rcases eq_or_lt_of_le ha.1 with ha0 | ha_pos
      · refine Or.inr ⟨iSup_nonsingExField_of_small (by linarith) fun ℓ _ hℓ ↦
            ⟨1 / (ℓ : ℝ), ⟨by linarith [(by positivity : (0 : ℝ) ≤ 1 / (ℓ : ℝ))],
              by linarith⟩, rfl⟩,
          iSup_nonsingExField_Icc_pos (by linarith) (by linarith)⟩
      · refine Or.inl ⟨iSup_nonsingExField_Icc_pos ha_pos hb.2.le,
          iSup_nonsingExField_of_small ha_pos fun ℓ _ hℓ ↦ ⟨1 + 1 / (ℓ : ℝ),
            ⟨by linarith [hb.2, (by positivity : (0 : ℝ) ≤ 1 / (ℓ : ℝ))], by linarith⟩,
            by rw [QuotientAddGroup.mk_add,
              show ((1 : ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period 1, zero_add]⟩⟩
    · have hd : y ∈ SumOfTranslates.torusDiag 2 := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [← ha_coe, ← hb_coe, hab]
      have harc0 : SumOfTranslates.torusArc y 0 = {y 0} := by
        rw [torusArc_two_diag' y hd 0]; simp
      have harc1 : SumOfTranslates.torusArc y 1 = Set.univ := by
        rw [torusArc_two_diag' y hd 1]; simp
      refine Or.inl ⟨?_, ?_⟩
      · rw [SumOfTranslates.torusArcMax_def, harc0, iSup_singleton, hF_eq,
          SumOfTranslates.torusFun_def]
        exact nonsingExField_lt_one _
      · rw [SumOfTranslates.torusArcMax_def, harc1]; simp_rw [hF_eq]
        simpa using iSup_nonsingExField_of_small zero_lt_one fun _ _ _ ↦ Set.mem_univ _
    · have hnd : y ∉ SumOfTranslates.torusDiag 2 := fun hd ↦ by
        have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico ha' hb').mp
          (ha_coe.trans ((hd 0 1).trans hb_coe.symm))
        linarith
      have harc0 : SumOfTranslates.torusArc y 0 = ((↑) : ℝ → UnitAddCircle) '' Icc a (1 + b) := by
        rw [SumOfTranslates.torusArc_of_not_mem_diag (by decide) hnd 0,
          show (0 + 1 : Fin 2) = 1 from rfl, ← ha_coe, ← hb_coe]
        exact (hcoe_arc b a hb ha hba).2
      have harc1 : SumOfTranslates.torusArc y 1 = ((↑) : ℝ → UnitAddCircle) '' Icc b a := by
        rw [SumOfTranslates.torusArc_of_not_mem_diag (by decide) hnd 1,
          show (1 + 1 : Fin 2) = 0 from rfl, ← ha_coe, ← hb_coe]
        exact (hcoe_arc b a hb ha hba).1
      rw [SumOfTranslates.torusArcMax_def, SumOfTranslates.torusArcMax_def, harc0, harc1]
      simp_rw [hF_eq]
      rcases eq_or_lt_of_le hb.1 with hb0 | hb_pos
      · refine Or.inl ⟨iSup_nonsingExField_Icc_pos (by linarith) (by linarith),
          iSup_nonsingExField_of_small (by linarith) fun ℓ _ hℓ ↦
            ⟨1 / (ℓ : ℝ), ⟨by linarith [(by positivity : (0 : ℝ) ≤ 1 / (ℓ : ℝ))],
              by linarith⟩, rfl⟩⟩
      · refine Or.inr ⟨iSup_nonsingExField_of_small hb_pos fun ℓ _ hℓ ↦
            ⟨1 + 1 / (ℓ : ℝ),
              ⟨by linarith [ha.2, (by positivity : (0 : ℝ) ≤ 1 / (ℓ : ℝ))], by linarith⟩,
              by rw [QuotientAddGroup.mk_add,
                show ((1 : ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period 1, zero_add]⟩,
          iSup_nonsingExField_Icc_pos hb_pos ha.2.le⟩
  have hno_equi : ∀ y : Fin 2 → UnitAddCircle,
      ¬ SumOfTranslates.IsTorusEquioscillating K0 nonsingExField y := fun y hequi ↦ by
    rcases harc_dichotomy y with ⟨hlt, heq⟩ | ⟨heq, hlt⟩
    · rw [hequi 0 1, heq] at hlt; exact lt_irrefl _ hlt
    · rw [hequi 1 0, heq] at hlt; exact lt_irrefl _ hlt
  have hminimax : SumOfTranslates.torusMinimax K0 nonsingExField = 1 := by
    rw [SumOfTranslates.torusMinimax_def]
    simp_rw [hsup_eq1]
    have hne := SumOfTranslates.nonempty_closedTorusSimplex 2
    exact le_antisymm (iInf₂_le_of_le hne.some hne.some_mem le_rfl) (le_iInf₂ fun _ _ ↦ le_rfl)
  have hinf_lt : ∀ y : Fin 2 → UnitAddCircle, SumOfTranslates.torusMaxInf K0 nonsingExField y < 1 :=
    fun y ↦ by
      rw [SumOfTranslates.torusMaxInf_def]
      rcases harc_dichotomy y with ⟨hlt, _⟩ | ⟨_, hlt⟩
      · exact (iInf_le _ 0).trans_lt hlt
      · exact (iInf_le _ 1).trans_lt hlt
  have hmaximin : SumOfTranslates.torusMaximin K0 nonsingExField = 1 := by
    refine le_antisymm ?_ ?_
    · rw [SumOfTranslates.torusMaximin_def]
      exact iSup₂_le fun y _ ↦ (hinf_lt y).le
    · refine le_of_forall_lt fun c hc ↦ ?_
      rcases eq_or_ne c ⊥ with rfl | hcb
      · let y0 : Fin 2 → UnitAddCircle := fun _ ↦ 0
        have hy0 : y0 ∈ SumOfTranslates.closedTorusSimplex 2 :=
          SumOfTranslates.mem_closedTorusSimplex_iff.mpr
            ⟨fun _ ↦ 0, SumOfTranslates.mem_liftedCyclicSimplex_iff.mpr
              ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ by norm_num⟩, fun _ ↦ rfl⟩
        have hinf0 : (0 : EReal) ≤ SumOfTranslates.torusMaxInf K0 nonsingExField y0 := by
          rw [SumOfTranslates.torusMaxInf_def]
          refine le_iInf fun k ↦ ?_
          rw [SumOfTranslates.torusArcMax_def]
          refine le_trans ?_ (le_iSup₂ (f := fun t _ ↦ SumOfTranslates.torusSumTranslates
            K0 nonsingExField y0 t) (0 : UnitAddCircle) ?_)
          · rw [hF_eq, SumOfTranslates.torusFun_def,
              show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) by rfl,
              SumOfTranslates.torusLift0_coe_of_mem (by norm_num : (0 : ℝ) ∈ Ico 0 1)]
            classical
            dsimp [nonsingExField]; split_ifs
            · exact EReal.coe_le_coe_iff.mpr (by linarith [Int.fract_lt_one (0 : ℝ)])
            · exact le_rfl
          · have hd : y0 ∈ SumOfTranslates.torusDiag 2 := fun _ _ ↦ rfl
            rw [torusArc_two_diag' y0 hd k]
            fin_cases k
            · simp [y0]
            · simp
        exact (EReal.bot_lt_coe 0).trans_le (hinf0.trans (by
          rw [SumOfTranslates.torusMaximin_def]
          exact le_iSup₂ (f := fun y _ ↦ SumOfTranslates.torusMaxInf K0 nonsingExField y)
            y0 hy0))
      · have hct : c ≠ ⊤ := ne_top_of_lt hc
        lift c to ℝ using ⟨hct, hcb⟩
        have hc1 : c < 1 := EReal.coe_lt_coe_iff.mp hc
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - c))
        let ℓ := m + 2
        have hℓ2 : 2 ≤ ℓ := by omega
        let r : ℝ := 1 / (ℓ : ℝ)
        have hr_pos : 0 < r := by positivity
        have hr_lt : r < 1 := by
          dsimp [r]; rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < ℓ)
        have hc_lt : c < 1 - r := by
          have h1 : 1 / (1 - c) < (ℓ : ℝ) := hm.trans (by exact_mod_cast (by omega : m < ℓ))
          rw [div_lt_iff₀ (sub_pos.mpr hc1)] at h1
          have h2 : r < 1 - c := by dsimp [r]; rw [div_lt_iff₀ (by positivity)]; linarith
          linarith
        let ym : Fin 2 → UnitAddCircle := fun i ↦ if i = 0 then 0 else (r : UnitAddCircle)
        have hym : ym ∈ SumOfTranslates.closedTorusSimplex 2 :=
          SumOfTranslates.mem_closedTorusSimplex_iff.mpr
            ⟨fun i ↦ if i = 0 then 0 else r,
              SumOfTranslates.mem_liftedCyclicSimplex_iff.mpr
                ⟨fun i j hij ↦ by (fin_cases i <;> fin_cases j <;> simp at hij ⊢); linarith,
                  fun _ ↦ by simp; linarith⟩,
              fun i ↦ by fin_cases i <;> simp [ym]⟩
        have hnd : ym ∉ SumOfTranslates.torusDiag 2 := fun hd ↦ by
          have heq := (AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨hr_pos.le, hr_lt⟩).mp (hd 0 1).symm
          linarith
        have harc0 : SumOfTranslates.torusArc ym 0 = ((↑) : ℝ → UnitAddCircle) '' Icc 0 r := by
          rw [SumOfTranslates.torusArc_of_not_mem_diag (by decide) hnd 0,
            SumOfTranslates.torusClosedArc_def, show (0 + 1 : Fin 2) = 1 from rfl]
          have h0 : ym 0 = 0 := rfl
          have h1 : ym 1 = (r : UnitAddCircle) := rfl
          rw [h0, h1, SumOfTranslates.torusCutInv_def, sub_zero,
            SumOfTranslates.torusLift0_coe_of_mem ⟨hr_pos.le, hr_lt⟩]
          ext t; simp [SumOfTranslates.torusCut_apply]
        have hm0 : SumOfTranslates.torusArcMax K0 nonsingExField ym 0 = 1 := by
          rw [SumOfTranslates.torusArcMax_def, harc0]; simp_rw [hF_eq]
          exact iSup_nonsingExField_of_small hr_pos fun k _ hk ↦ ⟨1 / k, ⟨by positivity, hk⟩, rfl⟩
        have hm1 : ((1 - r : ℝ) : EReal) ≤ SumOfTranslates.torusArcMax K0 nonsingExField ym 1 := by
          rw [SumOfTranslates.torusArcMax_def]
          refine le_trans ?_ (le_iSup₂ (f := fun t _ ↦ SumOfTranslates.torusSumTranslates
            K0 nonsingExField ym t) (ym 1) ?_)
          · rw [hF_eq]
            have h1 : ym 1 = ((1 / (ℓ : ℝ) : ℝ) : UnitAddCircle) := rfl
            rw [h1, SumOfTranslates.torusFun_coe_of_periodic isPeriodicFieldFun_nonsingExField.1,
              nonsingExField_inv ℓ hℓ2]
          · rw [SumOfTranslates.torusArc_of_not_mem_diag (by decide) hnd 1,
              SumOfTranslates.torusClosedArc_def]
            exact ⟨0, ⟨le_rfl, (SumOfTranslates.torusCutInv_mem_Ico (ym 1) (ym 0)).1⟩, by
              simp [SumOfTranslates.torusCut_apply]⟩
        have hinf_ge :
            ((1 - r : ℝ) : EReal) ≤ SumOfTranslates.torusMaxInf K0 nonsingExField ym := by
          rw [SumOfTranslates.torusMaxInf_def]
          refine le_iInf fun k ↦ ?_
          fin_cases k
          · dsimp; rw [hm0]; exact EReal.coe_le_coe_iff.mpr (by linarith)
          · exact hm1
        exact (EReal.coe_lt_coe_iff.mpr hc_lt).trans_le (hinf_ge.trans (by
          rw [SumOfTranslates.torusMaximin_def]
          exact le_iSup₂ (f := fun y _ ↦ SumOfTranslates.torusMaxInf K0 nonsingExField y)
            ym hym))
  exact ⟨hno_equi, hsup_eq1, hminimax, hmaximin, fun y _ ↦ hinf_lt y⟩

end Papers.arxiv_2309_06083
