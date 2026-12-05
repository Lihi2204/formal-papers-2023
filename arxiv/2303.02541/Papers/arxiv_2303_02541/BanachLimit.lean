module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihao Sheng, Yongsheng Song, "Continuous
   Ergodic Capacities", arXiv:2303.02541v1, https://arxiv.org/abs/2303.02541v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.BanachLimit
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Appendix: Banach–Mazur Limits on Bounded Sequences (`arXiv:2303.02541`, Section 4)

This module formalizes Section 4 (Appendix) of Yihao Sheng and Yongsheng Song, *Continuous Ergodic
Capacities* (`arXiv:2303.02541`), connecting `SequenceSpace.IsBanachLimit` on
`lp (fun _ : ℕ ↦ ℝ) ∞` to bounded-sequence `liminf`/`limsup` bounds and uniform tail stability.

## Main declarations

* `Papers.«arxiv-2303.02541».BanachLimit`: alias of `SequenceSpace.IsBanachLimit` (Section 4
  Banach–Mazur limit predicate on `lp (fun _ : ℕ ↦ ℝ) ∞`).
* `Papers.«arxiv-2303.02541».le_banachLimit_limsup`,
  `Papers.«arxiv-2303.02541».liminf_le_banachLimit`,
  `Papers.«arxiv-2303.02541».banachLimit_eq_of_tendsto`: `liminf ≤ Λ(x) ≤ limsup` and agreement
  with classical limits on convergent sequences.
* `Papers.«arxiv-2303.02541».abs_banachLimit_sub_le_limsup_abs_sub`: uniform tail difference
  bound `|Λ(x) - Λ(y)| ≤ limsup_k |x_k - y_k|` (`\label{Rem-banachmazur}`).
* `Papers.«arxiv-2303.02541».exists_banachLimit`: existence of a Banach–Mazur limit.

## Source correspondence

* `main.tex` (Section 4, Appendix):
  - `\label{banachmazur}` (Banach–Mazur limit definition): `BanachLimit`, `banachLimit_iff`.
  - Section 4 lemma (`liminf x ≤ Λ(x) ≤ limsup x`): `liminf_le_banachLimit`,
    `le_banachLimit_limsup`, `banachLimit_eq_of_tendsto`.
  - `\label{Rem-banachmazur}` (`|Λ(x) - Λ(y)| ≤ lim_n sup_{k ≥ n} |x_k - y_k|`):
    `abs_banachLimit_sub_le_limsup_abs_sub`, `banachLimit_eq_of_tendsto_abs_sub_zero`.
  - Section 4 theorem (existence of Banach–Mazur limits): `exists_banachLimit`.
-/

@[expose] public section

open Filter SequenceSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2303_02541

/-- A continuous positive linear functional `Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)` is a
Banach–Mazur limit if it normalizes the constant-one sequence to `1` and is invariant under the
unilateral left shift. -/
abbrev BanachLimit (Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) : Prop :=
  IsBanachLimit Λ

/-- Characterization of `BanachLimit` via positivity, normalization, and shift invariance. -/
theorem banachLimit_iff {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} :
    BanachLimit Λ ↔
      (∀ ⦃x : lp (fun _ : ℕ ↦ ℝ) ∞⦄, 0 ≤ x → 0 ≤ Λ x) ∧
        Λ 1 = 1 ∧
        ∀ x : lp (fun _ : ℕ ↦ ℝ) ∞, Λ (lpShiftCLM x) = Λ x :=
  isBanachLimit_iff

private lemma isBoundedUnder_le_of_lp (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ x n) := by
  refine ⟨‖x‖, eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
  exact (le_abs_self (x n)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero x n)

private lemma isBoundedUnder_ge_of_lp (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ x n) := by
  refine ⟨-‖x‖, eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
  have hnorm : |x n| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x n
  exact neg_le_of_abs_le hnorm

/-- For every Banach–Mazur limit `Λ` and bounded real sequence `x ∈ ℓ^∞`, `Λ(x) ≤ limsup x`. -/
theorem le_banachLimit_limsup {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (hΛ : BanachLimit Λ)
    (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    Λ x ≤ limsup (fun n : ℕ ↦ x n) atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ n in atTop, x n ≤ limsup (fun k : ℕ ↦ x k) atTop + ε := by
    have hlt := eventually_lt_of_limsup_lt
      (lt_add_of_pos_right (limsup (fun k : ℕ ↦ x k) atTop) hε)
      (isBoundedUnder_le_of_lp x)
    exact hlt.mono fun _ h ↦ h.le
  exact hΛ.apply_le_of_eventually_le hev

/-- For every Banach–Mazur limit `Λ` and bounded real sequence `x ∈ ℓ^∞`, `liminf x ≤ Λ(x)`. -/
theorem liminf_le_banachLimit {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (hΛ : BanachLimit Λ)
    (x : lp (fun _ : ℕ ↦ ℝ) ∞) :
    liminf (fun n : ℕ ↦ x n) atTop ≤ Λ x := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ n in atTop, liminf (fun k : ℕ ↦ x k) atTop - ε ≤ x n := by
    have hgt := eventually_lt_of_lt_liminf
      (sub_lt_self (liminf (fun k : ℕ ↦ x k) atTop) hε)
      (isBoundedUnder_ge_of_lp x)
    exact hgt.mono fun _ h ↦ h.le
  linarith [hΛ.le_apply_of_eventually_le hev]

/-- Every Banach–Mazur limit agrees with the classical limit on convergent sequences. -/
theorem banachLimit_eq_of_tendsto {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (hΛ : BanachLimit Λ)
    {x : lp (fun _ : ℕ ↦ ℝ) ∞} {l : ℝ} (hx : Tendsto (fun n : ℕ ↦ x n) atTop (𝓝 l)) :
    Λ x = l :=
  hΛ.apply_eq_of_tendsto hx

/-- Tail difference stability of a Banach–Mazur limit:
`|Λ(x) - Λ(y)| ≤ limsup_k |x_k - y_k|` (`= lim_n sup_{k ≥ n} |x_k - y_k|`). -/
theorem abs_banachLimit_sub_le_limsup_abs_sub {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : BanachLimit Λ) (x y : lp (fun _ : ℕ ↦ ℝ) ∞) :
    |Λ x - Λ y| ≤ limsup (fun n : ℕ ↦ |x n - y n|) atTop := by
  have hdiff : Λ x - Λ y = Λ (x - y) := (map_sub Λ x y).symm
  have habs_fn : (fun n : ℕ ↦ |x n - y n|) = (fun n : ℕ ↦ |x - y| n) := by
    ext n
    simp
  rw [hdiff, habs_fn]
  exact (hΛ.abs_apply_le_apply_abs (x - y)).trans (le_banachLimit_limsup hΛ |x - y|)

/-- If `|x_n - y_n| → 0`, then `Λ(x) = Λ(y)` for every Banach–Mazur limit `Λ`. -/
theorem banachLimit_eq_of_tendsto_abs_sub_zero {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : BanachLimit Λ) {x y : lp (fun _ : ℕ ↦ ℝ) ∞}
    (hxy : Tendsto (fun n : ℕ ↦ |x n - y n|) atTop (𝓝 0)) :
    Λ x = Λ y := by
  have hle := abs_banachLimit_sub_le_limsup_abs_sub hΛ x y
  rw [hxy.limsup_eq] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- Banach–Mazur limits exist on `ℓ^∞`. -/
theorem exists_banachLimit :
    ∃ Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞), BanachLimit Λ :=
  exists_isBanachLimit

end Papers.arxiv_2303_02541
