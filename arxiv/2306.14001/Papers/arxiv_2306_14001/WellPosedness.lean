module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Kamburova, R. Marinov, N. Zlateva,
   "Saddle points in completely regular topological spaces", arXiv:2306.14001,
   https://arxiv.org/abs/2306.14001, DOI: https://doi.org/10.1007/s10013-024-00689-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14001.SaddleDefs
public import Papers.arxiv_2306_14001.MinimaxVariational

import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Sequences

/-!
# Optimizing Sequences and Well-Posedness of Saddle-Point Problems

Formalization under standard Lean axioms of optimizing sequences, saddle-point well-posedness,
and perturbation existence in Section 4 ("Well-posedness of saddle point problems", lines 329–426)
of Detelina Kamburova, Rumen Marinov, and Nadia Zlateva, *Saddle points in completely regular
topological spaces* (`arXiv:2306.14001v2`).

For an extended-real-valued function $f : X \times Y \to [-\infty, +\infty]$ on topological spaces
$X$ and $Y$, we define:
- Optimizing sequences for the supinf, infsup, and saddle-point problems
  (`IsSupInfOptimizingSeq`, `IsInfSupOptimizingSeq`, `IsSaddleOptimizingSeq`), together with
  Cavazzuti–Morgan maximinimizing sequences (`IsMaximinimizingSeq`,
  $w_f(y_n) - v_f(x_n) \to 0$).
- Well-posedness of the supinf, infsup, and saddle-point problems (`IsWellPosedSupInf`,
  `IsWellPosedInfSup`, `IsWellPosedSaddlePoint`), as well as sup-well-posedness of the supinf
  problem (`IsSupWellPosed`, Tychonoff well-posedness of $\sup_{x \in X} v_f(x)$) and
  inf-well-posedness of the infsup problem (`IsInfWellPosed`, Tychonoff well-posedness of
  $\inf_{y \in Y} w_f(y)$).

We establish:
- Every saddle-point optimizing sequence is maximinimizing and simultaneously optimizing for both
  the supinf and infsup problems; when $\Delta_f = 0$, saddle-point optimizing sequences coincide
  with sequences optimizing for both supinf and infsup problems.
- Equivalence of saddle-point well-posedness with sup-well-posedness, inf-well-posedness, and
  $\Delta_f = 0$, together with the implication from joint supinf/infsup well-posedness (under
  $\Delta_f = 0$) to saddle-point well-posedness, a sharpness witness
  (`supInf_and_infSup_wellPosed_not_saddle_witness`) confirming that $\Delta_f = 0$ is needed in
  that implication, and the Cavazzuti–Morgan witness
  (`wellPosedSaddlePoint_not_wellPosedSupInf_witness`) confirming that saddle-point well-posedness
  does not entail supinf or infsup well-posedness.
- Perturbation existence for saddle-point well-posedness at points $(x_0, y_0)$ with countably
  generated neighborhood filters (`exists_perturbation_saddlePoint_wellPosed`).

## Main declarations

- `Papers.arxiv_2306_14001.IsSupInfOptimizingSeq`,
  `Papers.arxiv_2306_14001.IsInfSupOptimizingSeq`,
  `Papers.arxiv_2306_14001.IsSaddleOptimizingSeq`,
  `Papers.arxiv_2306_14001.IsMaximinimizingSeq`.
- `Papers.arxiv_2306_14001.IsWellPosedSupInfAt`, `Papers.arxiv_2306_14001.IsWellPosedSupInf`,
  `Papers.arxiv_2306_14001.IsWellPosedInfSupAt`, `Papers.arxiv_2306_14001.IsWellPosedInfSup`,
  `Papers.arxiv_2306_14001.IsSupWellPosedAt`, `Papers.arxiv_2306_14001.IsSupWellPosed`,
  `Papers.arxiv_2306_14001.IsInfWellPosedAt`, `Papers.arxiv_2306_14001.IsInfWellPosed`,
  `Papers.arxiv_2306_14001.IsWellPosedSaddlePointAt`,
  `Papers.arxiv_2306_14001.IsWellPosedSaddlePoint`.
- `Papers.arxiv_2306_14001.eq_and_finite_of_dualityGap_eq_zero`,
  `Papers.arxiv_2306_14001.IsSaddleOptimizingSeq.isMaximinimizingSeq`,
  `Papers.arxiv_2306_14001.isSaddleOptimizingSeq_iff_supInf_and_infSup_of_dualityGap_eq_zero`.
- `Papers.arxiv_2306_14001.isWellPosedSaddlePointAt_and_dualityGap_eq_zero_iff`,
  `Papers.arxiv_2306_14001.isWellPosedSaddlePoint_iff_sup_and_inf_of_dualityGap_eq_zero`,
  `Papers.arxiv_2306_14001.isWellPosedSaddlePointAt_iff_of_finiteDom`,
  `Papers.arxiv_2306_14001.isWellPosedSaddlePoint_iff_sup_and_inf_and_dualityGap_eq_zero`,
  `isWellPosedSaddlePoint_iff_sup_and_inf_and_dualityGap_eq_zero_of_boundedProper`,
  `Papers.arxiv_2306_14001.isWellPosedSaddlePoint_of_supInf_and_infSup_of_dualityGap_eq_zero`,
  `Papers.arxiv_2306_14001.supInf_and_infSup_wellPosed_not_saddle_witness`,
  `Papers.arxiv_2306_14001.wellPosedSaddlePoint_not_wellPosedSupInf_witness`.
- `Papers.arxiv_2306_14001.exists_perturbation_saddlePoint_wellPosed`,
  `Papers.arxiv_2306_14001.saddle_point_variational_wellPosed`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.14001v2`, Section 4,
lines 329–426):

- Line 330 (supinf and infsup optimizing sequences):
  `Papers.arxiv_2306_14001.IsSupInfOptimizingSeq`,
  `Papers.arxiv_2306_14001.IsInfSupOptimizingSeq`.
- `\label{def_wp}` (line 333, saddle-point optimizing sequences):
  `Papers.arxiv_2306_14001.IsSaddleOptimizingSeq`.
- Line 342 (maximinimizing sequences and implications from saddle-point optimizing sequences):
  `Papers.arxiv_2306_14001.IsMaximinimizingSeq`,
  `Papers.arxiv_2306_14001.IsSaddleOptimizingSeq.isMaximinimizingSeq`,
  `Papers.arxiv_2306_14001.IsSaddleOptimizingSeq.isSupInfOptimizingSeq`,
  `Papers.arxiv_2306_14001.IsSaddleOptimizingSeq.isInfSupOptimizingSeq`.
- Lines 346–355, `\label{def_wpsp}` (well-posedness of supinf, infsup, sup-well-posed,
  inf-well-posed, and saddle-point problems):
  `Papers.arxiv_2306_14001.IsWellPosedSupInf`, `Papers.arxiv_2306_14001.IsWellPosedInfSup`,
  `Papers.arxiv_2306_14001.IsSupWellPosed`, `Papers.arxiv_2306_14001.IsInfWellPosed`,
  `Papers.arxiv_2306_14001.IsWellPosedSaddlePointAt`,
  `Papers.arxiv_2306_14001.IsWellPosedSaddlePoint`.
- Lines 357–370 (characterization of saddle-point well-posedness, equivalences under $\Delta_f = 0$,
  and non-implication of supinf/infsup well-posedness):
  `Papers.arxiv_2306_14001.isWellPosedSaddlePoint_iff_sup_and_inf_of_dualityGap_eq_zero`,
  `Papers.arxiv_2306_14001.isWellPosedSaddlePoint_iff_sup_and_inf_and_dualityGap_eq_zero`,
  `isWellPosedSaddlePoint_iff_sup_and_inf_and_dualityGap_eq_zero_of_boundedProper`,
  `Papers.arxiv_2306_14001.isSaddleOptimizingSeq_iff_supInf_and_infSup_of_dualityGap_eq_zero`,
  `Papers.arxiv_2306_14001.isWellPosedSaddlePoint_of_supInf_and_infSup_of_dualityGap_eq_zero`,
  `Papers.arxiv_2306_14001.supInf_and_infSup_wellPosed_not_saddle_witness`,
  `Papers.arxiv_2306_14001.wellPosedSaddlePoint_not_wellPosedSupInf_witness`.
- `\label{saddle_point_wp}` (line 374, perturbation existence for well-posed saddle-point problems):
  `Papers.arxiv_2306_14001.exists_perturbation_saddlePoint_wellPosed`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_14001

open Filter Set Topology TopologicalSpace VariationalAnalysis
open scoped BoundedContinuousFunction

/-! ### Private `EReal` convergence and algebra helpers -/

private lemma ereal_tendsto_iff_of_finite {α : Type*} {l : Filter α} {g : α → EReal} {c : ℝ} :
    Tendsto g l (𝓝 (c : EReal)) ↔
      (∀ᶠ a in l, g a ≠ ⊥ ∧ g a ≠ ⊤) ∧ Tendsto (fun a ↦ (g a).toReal) l (𝓝 c) := by
  constructor
  · intro h
    have hbot : ∀ᶠ a in l, (((c - 1 : ℝ) : EReal)) < g a :=
      h (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
    have htop : ∀ᶠ a in l, g a < (((c + 1 : ℝ) : EReal)) :=
      h (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
    have hfin : ∀ᶠ a in l, g a ≠ ⊥ ∧ g a ≠ ⊤ := by
      filter_upwards [hbot, htop] with a ha1 ha2
      exact ⟨(lt_of_le_of_lt bot_le ha1).ne', (lt_of_lt_of_le ha2 le_top).ne⟩
    refine ⟨hfin, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    have hlo : ∀ᶠ a in l, ((c - ε : ℝ) : EReal) < g a :=
      h (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
    have hhi : ∀ᶠ a in l, g a < ((c + ε : ℝ) : EReal) :=
      h (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))
    filter_upwards [hfin, hlo, hhi] with a ha hal hah
    have hga : ((g a).toReal : EReal) = g a := EReal.coe_toReal ha.2 ha.1
    rw [← hga, EReal.coe_lt_coe_iff] at hal hah
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hfin, hreal⟩
    have htend : Tendsto (fun a ↦ ((g a).toReal : EReal)) l (𝓝 (c : EReal)) :=
      EReal.tendsto_coe.mpr hreal
    refine htend.congr' ?_
    filter_upwards [hfin] with a ha
    exact EReal.coe_toReal ha.2 ha.1

private lemma ereal_sub_coe_wp (a : EReal) (b : ℝ) :
    a - (b : EReal) = a + ((-b : ℝ) : EReal) := by
  rw [EReal.coe_neg]; rfl

/-! ### Optimizing and maximinimizing sequences -/

section Sequences

variable {X Y : Type*}

/-- A sequence $z : \mathbb{N} \to X \times Y$ is optimizing for the supinf problem for $f$ if
$v_f(x_n) \to V_f$ and $f(x_n, y_n) \to V_f$. -/
def IsSupInfOptimizingSeq (f : X × Y → EReal) (z : ℕ → X × Y) : Prop :=
  Tendsto (fun n ↦ supInfMarginal f (z n).1) atTop (𝓝 (supInfVal f)) ∧
    Tendsto (fun n ↦ f (z n)) atTop (𝓝 (supInfVal f))

theorem isSupInfOptimizingSeq_def (f : X × Y → EReal) (z : ℕ → X × Y) :
    IsSupInfOptimizingSeq f z =
      (Tendsto (fun n ↦ supInfMarginal f (z n).1) atTop (𝓝 (supInfVal f)) ∧
        Tendsto (fun n ↦ f (z n)) atTop (𝓝 (supInfVal f))) := by rfl

@[grind =] theorem isSupInfOptimizingSeq_iff {f : X × Y → EReal} {z : ℕ → X × Y} :
    IsSupInfOptimizingSeq f z ↔
      Tendsto (fun n ↦ supInfMarginal f (z n).1) atTop (𝓝 (supInfVal f)) ∧
        Tendsto (fun n ↦ f (z n)) atTop (𝓝 (supInfVal f)) := by rfl

/-- A sequence $z : \mathbb{N} \to X \times Y$ is optimizing for the infsup problem for $f$ if
$w_f(y_n) \to W_f$ and $f(x_n, y_n) \to W_f$. -/
def IsInfSupOptimizingSeq (f : X × Y → EReal) (z : ℕ → X × Y) : Prop :=
  Tendsto (fun n ↦ infSupMarginal f (z n).2) atTop (𝓝 (infSupVal f)) ∧
    Tendsto (fun n ↦ f (z n)) atTop (𝓝 (infSupVal f))

theorem isInfSupOptimizingSeq_def (f : X × Y → EReal) (z : ℕ → X × Y) :
    IsInfSupOptimizingSeq f z =
      (Tendsto (fun n ↦ infSupMarginal f (z n).2) atTop (𝓝 (infSupVal f)) ∧
        Tendsto (fun n ↦ f (z n)) atTop (𝓝 (infSupVal f))) := by rfl

@[grind =] theorem isInfSupOptimizingSeq_iff {f : X × Y → EReal} {z : ℕ → X × Y} :
    IsInfSupOptimizingSeq f z ↔
      Tendsto (fun n ↦ infSupMarginal f (z n).2) atTop (𝓝 (infSupVal f)) ∧
        Tendsto (fun n ↦ f (z n)) atTop (𝓝 (infSupVal f)) := by rfl

/-- A sequence $z : \mathbb{N} \to X \times Y$ is optimizing for the saddle-point problem for $f$ if
$v_f(x_n) \to V_f$, $w_f(y_n) \to W_f$, and $\Delta_f = 0$. -/
def IsSaddleOptimizingSeq (f : X × Y → EReal) (z : ℕ → X × Y) : Prop :=
  Tendsto (fun n ↦ supInfMarginal f (z n).1) atTop (𝓝 (supInfVal f)) ∧
    Tendsto (fun n ↦ infSupMarginal f (z n).2) atTop (𝓝 (infSupVal f)) ∧
    dualityGap f = 0

theorem isSaddleOptimizingSeq_def (f : X × Y → EReal) (z : ℕ → X × Y) :
    IsSaddleOptimizingSeq f z =
      (Tendsto (fun n ↦ supInfMarginal f (z n).1) atTop (𝓝 (supInfVal f)) ∧
        Tendsto (fun n ↦ infSupMarginal f (z n).2) atTop (𝓝 (infSupVal f)) ∧
        dualityGap f = 0) := by rfl

@[grind =] theorem isSaddleOptimizingSeq_iff {f : X × Y → EReal} {z : ℕ → X × Y} :
    IsSaddleOptimizingSeq f z ↔
      Tendsto (fun n ↦ supInfMarginal f (z n).1) atTop (𝓝 (supInfVal f)) ∧
        Tendsto (fun n ↦ infSupMarginal f (z n).2) atTop (𝓝 (infSupVal f)) ∧
        dualityGap f = 0 := by rfl

/-- A sequence $z : \mathbb{N} \to X \times Y$ is maximinimizing for the saddle-point problem for
$f$ if $w_f(y_n) - v_f(x_n) \to 0$ as $n \to \infty$. -/
def IsMaximinimizingSeq (f : X × Y → EReal) (z : ℕ → X × Y) : Prop :=
  Tendsto (fun n ↦ infSupMarginal f (z n).2 - supInfMarginal f (z n).1) atTop (𝓝 0)

theorem isMaximinimizingSeq_def (f : X × Y → EReal) (z : ℕ → X × Y) :
    IsMaximinimizingSeq f z =
      Tendsto (fun n ↦ infSupMarginal f (z n).2 - supInfMarginal f (z n).1) atTop (𝓝 0) := by rfl

@[grind =] theorem isMaximinimizingSeq_iff {f : X × Y → EReal} {z : ℕ → X × Y} :
    IsMaximinimizingSeq f z ↔
      Tendsto (fun n ↦ infSupMarginal f (z n).2 - supInfMarginal f (z n).1) atTop (𝓝 0) := by rfl

/-- Vanishing duality gap `dualityGap f = 0` implies that `supInfVal f` and `infSupVal f` are
finite and equal. -/
theorem eq_and_finite_of_dualityGap_eq_zero {f : X × Y → EReal} (hgap : dualityGap f = 0) :
    supInfVal f = infSupVal f ∧ supInfVal f ≠ ⊥ ∧ supInfVal f ≠ ⊤ := by
  rw [dualityGap_def] at hgap
  cases hW : infSupVal f with
  | bot =>
    cases hV : supInfVal f <;> simp [hW, hV] at hgap
  | top =>
    cases hV : supInfVal f <;> simp [hW, hV] at hgap
  | coe rW =>
    cases hV : supInfVal f with
    | bot => simp [hW, hV] at hgap
    | top => simp [hW, hV] at hgap
    | coe rV =>
      rw [hW, hV, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hgap
      have heq : rV = rW := by linarith
      subst heq
      exact ⟨rfl, EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- Every optimizing sequence for the saddle-point problem for $f$ is maximinimizing. -/
theorem IsSaddleOptimizingSeq.isMaximinimizingSeq {f : X × Y → EReal} {z : ℕ → X × Y}
    (hz : IsSaddleOptimizingSeq f z) :
    IsMaximinimizingSeq f z := by
  obtain ⟨hv, hw, hgap⟩ := hz
  obtain ⟨hVW, hV_bot, hV_top⟩ := eq_and_finite_of_dualityGap_eq_zero hgap
  set c : ℝ := (supInfVal f).toReal
  have hcV : (c : EReal) = supInfVal f := EReal.coe_toReal hV_top hV_bot
  have hcW : (c : EReal) = infSupVal f := hcV.trans hVW
  rw [← hcV] at hv
  rw [← hcW] at hw
  obtain ⟨hv_fin, hv_real⟩ := ereal_tendsto_iff_of_finite.mp hv
  obtain ⟨hw_fin, hw_real⟩ := ereal_tendsto_iff_of_finite.mp hw
  rw [isMaximinimizingSeq_iff, ← EReal.coe_zero]
  have hsub : Tendsto (fun n ↦ (((infSupMarginal f (z n).2).toReal -
      (supInfMarginal f (z n).1).toReal : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) := by
    rw [EReal.tendsto_coe]
    simpa using hw_real.sub hv_real
  refine hsub.congr' ?_
  filter_upwards [hv_fin, hw_fin] with n hvn hwn
  rw [EReal.coe_sub, EReal.coe_toReal hwn.2 hwn.1, EReal.coe_toReal hvn.2 hvn.1]

/-- Every optimizing sequence for the saddle-point problem for $f$ is optimizing for the supinf
problem for $f$. -/
theorem IsSaddleOptimizingSeq.isSupInfOptimizingSeq {f : X × Y → EReal} {z : ℕ → X × Y}
    (hz : IsSaddleOptimizingSeq f z) :
    IsSupInfOptimizingSeq f z := by
  obtain ⟨hv, hw, hgap⟩ := hz
  obtain ⟨hVW, _, _⟩ := eq_and_finite_of_dualityGap_eq_zero hgap
  rw [← hVW] at hw
  refine ⟨hv, tendsto_of_tendsto_of_tendsto_of_le_of_le hv hw (fun n ↦ ?_) (fun n ↦ ?_)⟩
  · rw [supInfMarginal_def]; exact iInf_le (fun y ↦ f ((z n).1, y)) (z n).2
  · rw [infSupMarginal_def]; exact le_iSup (fun x ↦ f (x, (z n).2)) (z n).1

/-- Every optimizing sequence for the saddle-point problem for $f$ is optimizing for the infsup
problem for $f$. -/
theorem IsSaddleOptimizingSeq.isInfSupOptimizingSeq {f : X × Y → EReal} {z : ℕ → X × Y}
    (hz : IsSaddleOptimizingSeq f z) :
    IsInfSupOptimizingSeq f z := by
  obtain ⟨hv, hw, hgap⟩ := hz
  obtain ⟨hVW, _, _⟩ := eq_and_finite_of_dualityGap_eq_zero hgap
  rw [hVW] at hv
  refine ⟨hw, tendsto_of_tendsto_of_tendsto_of_le_of_le hv hw (fun n ↦ ?_) (fun n ↦ ?_)⟩
  · rw [supInfMarginal_def]; exact iInf_le (fun y ↦ f ((z n).1, y)) (z n).2
  · rw [infSupMarginal_def]; exact le_iSup (fun x ↦ f (x, (z n).2)) (z n).1

/-- When $\Delta_f = 0$, a sequence $z : \mathbb{N} \to X \times Y$ is optimizing for the
saddle-point problem if and only if it is optimizing for both the supinf and infsup problems. -/
theorem isSaddleOptimizingSeq_iff_supInf_and_infSup_of_dualityGap_eq_zero
    {f : X × Y → EReal} (hgap : dualityGap f = 0) {z : ℕ → X × Y} :
    IsSaddleOptimizingSeq f z ↔ IsSupInfOptimizingSeq f z ∧ IsInfSupOptimizingSeq f z :=
  ⟨fun h ↦ ⟨h.isSupInfOptimizingSeq, h.isInfSupOptimizingSeq⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2.1, hgap⟩⟩

end Sequences

/-! ### Well-posedness definitions and equivalences -/

section WellPosedDefs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The supinf problem for $f$ is well-posed at $p_0 \in X \times Y$ if $p_0$ is the unique
solution to the supinf problem and every supinf optimizing sequence converges to $p_0$. -/
def IsWellPosedSupInfAt (f : X × Y → EReal) (p₀ : X × Y) : Prop :=
  IsSupInfSol f p₀ ∧ (∀ p : X × Y, IsSupInfSol f p → p = p₀) ∧
    ∀ z : ℕ → X × Y, IsSupInfOptimizingSeq f z → Tendsto z atTop (𝓝 p₀)

theorem isWellPosedSupInfAt_def (f : X × Y → EReal) (p₀ : X × Y) :
    IsWellPosedSupInfAt f p₀ =
      (IsSupInfSol f p₀ ∧ (∀ p : X × Y, IsSupInfSol f p → p = p₀) ∧
        ∀ z : ℕ → X × Y, IsSupInfOptimizingSeq f z → Tendsto z atTop (𝓝 p₀)) := by rfl

@[grind =] theorem isWellPosedSupInfAt_iff {f : X × Y → EReal} {p₀ : X × Y} :
    IsWellPosedSupInfAt f p₀ ↔
      IsSupInfSol f p₀ ∧ (∀ p : X × Y, IsSupInfSol f p → p = p₀) ∧
        ∀ z : ℕ → X × Y, IsSupInfOptimizingSeq f z → Tendsto z atTop (𝓝 p₀) := by rfl

/-- The supinf problem for $f$ is well-posed if it admits a point $p_0$ at which it is
well-posed. -/
def IsWellPosedSupInf (f : X × Y → EReal) : Prop :=
  ∃ p₀ : X × Y, IsWellPosedSupInfAt f p₀

theorem isWellPosedSupInf_def (f : X × Y → EReal) :
    IsWellPosedSupInf f = ∃ p₀ : X × Y, IsWellPosedSupInfAt f p₀ := by rfl

@[grind =] theorem isWellPosedSupInf_iff {f : X × Y → EReal} :
    IsWellPosedSupInf f ↔ ∃ p₀ : X × Y, IsWellPosedSupInfAt f p₀ := by rfl

/-- The infsup problem for $f$ is well-posed at $p_0 \in X \times Y$ if $p_0$ is the unique
solution to the infsup problem and every infsup optimizing sequence converges to $p_0$. -/
def IsWellPosedInfSupAt (f : X × Y → EReal) (p₀ : X × Y) : Prop :=
  IsInfSupSol f p₀ ∧ (∀ p : X × Y, IsInfSupSol f p → p = p₀) ∧
    ∀ z : ℕ → X × Y, IsInfSupOptimizingSeq f z → Tendsto z atTop (𝓝 p₀)

theorem isWellPosedInfSupAt_def (f : X × Y → EReal) (p₀ : X × Y) :
    IsWellPosedInfSupAt f p₀ =
      (IsInfSupSol f p₀ ∧ (∀ p : X × Y, IsInfSupSol f p → p = p₀) ∧
        ∀ z : ℕ → X × Y, IsInfSupOptimizingSeq f z → Tendsto z atTop (𝓝 p₀)) := by rfl

@[grind =] theorem isWellPosedInfSupAt_iff {f : X × Y → EReal} {p₀ : X × Y} :
    IsWellPosedInfSupAt f p₀ ↔
      IsInfSupSol f p₀ ∧ (∀ p : X × Y, IsInfSupSol f p → p = p₀) ∧
        ∀ z : ℕ → X × Y, IsInfSupOptimizingSeq f z → Tendsto z atTop (𝓝 p₀) := by rfl

/-- The infsup problem for $f$ is well-posed if it admits a point $p_0$ at which it is
well-posed. -/
def IsWellPosedInfSup (f : X × Y → EReal) : Prop :=
  ∃ p₀ : X × Y, IsWellPosedInfSupAt f p₀

theorem isWellPosedInfSup_def (f : X × Y → EReal) :
    IsWellPosedInfSup f = ∃ p₀ : X × Y, IsWellPosedInfSupAt f p₀ := by rfl

@[grind =] theorem isWellPosedInfSup_iff {f : X × Y → EReal} :
    IsWellPosedInfSup f ↔ ∃ p₀ : X × Y, IsWellPosedInfSupAt f p₀ := by rfl

end WellPosedDefs

section MarginalWellPosedDefs

/-- The supinf problem for $f$ is sup-well-posed at $x_0 \in X$ if $\sup_{x \in X} v_f(x)$ has a
strong maximum at $x_0$. -/
def IsSupWellPosedAt {X Y : Type*} [TopologicalSpace X] (f : X × Y → EReal) (x₀ : X) : Prop :=
  IsStrongMaxAt (supInfMarginal f) x₀

theorem isSupWellPosedAt_def {X Y : Type*} [TopologicalSpace X]
    (f : X × Y → EReal) (x₀ : X) :
    IsSupWellPosedAt f x₀ = IsStrongMaxAt (supInfMarginal f) x₀ := by rfl

@[grind =] theorem isSupWellPosedAt_iff {X Y : Type*} [TopologicalSpace X]
    {f : X × Y → EReal} {x₀ : X} :
    IsSupWellPosedAt f x₀ ↔ IsStrongMaxAt (supInfMarginal f) x₀ := by rfl

/-- The supinf problem for $f$ is sup-well-posed if $\sup_{x \in X} v_f(x)$ is Tychonoff
well-posed. -/
def IsSupWellPosed {X Y : Type*} [TopologicalSpace X] (f : X × Y → EReal) : Prop :=
  IsTychonoffWellPosedMax (supInfMarginal f)

theorem isSupWellPosed_def {X Y : Type*} [TopologicalSpace X] (f : X × Y → EReal) :
    IsSupWellPosed f = IsTychonoffWellPosedMax (supInfMarginal f) := by rfl

@[grind =] theorem isSupWellPosed_iff {X Y : Type*} [TopologicalSpace X]
    {f : X × Y → EReal} :
    IsSupWellPosed f ↔ IsTychonoffWellPosedMax (supInfMarginal f) := by rfl

/-- The infsup problem for $f$ is inf-well-posed at $y_0 \in Y$ if $\inf_{y \in Y} w_f(y)$ has a
strong minimum at $y_0$. -/
def IsInfWellPosedAt {X Y : Type*} [TopologicalSpace Y] (f : X × Y → EReal) (y₀ : Y) : Prop :=
  IsStrongMinAt (infSupMarginal f) y₀

theorem isInfWellPosedAt_def {X Y : Type*} [TopologicalSpace Y]
    (f : X × Y → EReal) (y₀ : Y) :
    IsInfWellPosedAt f y₀ = IsStrongMinAt (infSupMarginal f) y₀ := by rfl

@[grind =] theorem isInfWellPosedAt_iff {X Y : Type*} [TopologicalSpace Y]
    {f : X × Y → EReal} {y₀ : Y} :
    IsInfWellPosedAt f y₀ ↔ IsStrongMinAt (infSupMarginal f) y₀ := by rfl

/-- The infsup problem for $f$ is inf-well-posed if $\inf_{y \in Y} w_f(y)$ is Tychonoff
well-posed. -/
def IsInfWellPosed {X Y : Type*} [TopologicalSpace Y] (f : X × Y → EReal) : Prop :=
  IsTychonoffWellPosedMin (infSupMarginal f)

theorem isInfWellPosed_def {X Y : Type*} [TopologicalSpace Y] (f : X × Y → EReal) :
    IsInfWellPosed f = IsTychonoffWellPosedMin (infSupMarginal f) := by rfl

@[grind =] theorem isInfWellPosed_iff {X Y : Type*} [TopologicalSpace Y]
    {f : X × Y → EReal} :
    IsInfWellPosed f ↔ IsTychonoffWellPosedMin (infSupMarginal f) := by rfl

end MarginalWellPosedDefs

section SaddleWellPosedDefs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The saddle-point problem for $f$ is well-posed at $p_0 \in X \times Y$ if $p_0$ is the unique
saddle point of $f$ and every optimizing sequence for the saddle-point problem converges to
$p_0$. -/
def IsWellPosedSaddlePointAt (f : X × Y → EReal) (p₀ : X × Y) : Prop :=
  IsSaddlePoint f p₀ ∧ (∀ p : X × Y, IsSaddlePoint f p → p = p₀) ∧
    ∀ z : ℕ → X × Y, IsSaddleOptimizingSeq f z → Tendsto z atTop (𝓝 p₀)

theorem isWellPosedSaddlePointAt_def (f : X × Y → EReal) (p₀ : X × Y) :
    IsWellPosedSaddlePointAt f p₀ =
      (IsSaddlePoint f p₀ ∧ (∀ p : X × Y, IsSaddlePoint f p → p = p₀) ∧
        ∀ z : ℕ → X × Y, IsSaddleOptimizingSeq f z → Tendsto z atTop (𝓝 p₀)) := by rfl

@[grind =] theorem isWellPosedSaddlePointAt_iff {f : X × Y → EReal} {p₀ : X × Y} :
    IsWellPosedSaddlePointAt f p₀ ↔
      IsSaddlePoint f p₀ ∧ (∀ p : X × Y, IsSaddlePoint f p → p = p₀) ∧
        ∀ z : ℕ → X × Y, IsSaddleOptimizingSeq f z → Tendsto z atTop (𝓝 p₀) := by rfl

/-- The saddle-point problem for $f$ is well-posed if it admits a point $p_0 \in X \times Y$ at
which it is well-posed. -/
def IsWellPosedSaddlePoint (f : X × Y → EReal) : Prop :=
  ∃ p₀ : X × Y, IsWellPosedSaddlePointAt f p₀

theorem isWellPosedSaddlePoint_def (f : X × Y → EReal) :
    IsWellPosedSaddlePoint f = ∃ p₀ : X × Y, IsWellPosedSaddlePointAt f p₀ := by rfl

@[grind =] theorem isWellPosedSaddlePoint_iff {f : X × Y → EReal} :
    IsWellPosedSaddlePoint f ↔ ∃ p₀ : X × Y, IsWellPosedSaddlePointAt f p₀ := by rfl

/-- Two-way characterization of well-posedness of the saddle-point problem at $(x_0, y_0)$ with
$\Delta_f = 0$: `IsWellPosedSaddlePointAt f (x₀, y₀) ∧ dualityGap f = 0` holds if and only if
`IsSupWellPosedAt f x₀`, `IsInfWellPosedAt f y₀`, and `dualityGap f = 0`. -/
theorem isWellPosedSaddlePointAt_and_dualityGap_eq_zero_iff {f : X × Y → EReal} {x₀ : X} {y₀ : Y} :
    (IsWellPosedSaddlePointAt f (x₀, y₀) ∧ dualityGap f = 0) ↔
      IsSupWellPosedAt f x₀ ∧ IsInfWellPosedAt f y₀ ∧ dualityGap f = 0 := by
  constructor
  · rintro ⟨⟨hsp, huniq, hseq⟩, hgap⟩
    obtain ⟨hV, hv, hw, hW⟩ := isSaddlePoint_iff_eq_chain.mp hsp
    have hVW : supInfVal f = infSupVal f := hV.trans (hv.trans (hw.trans hW))
    refine ⟨isSupWellPosedAt_iff.mpr (isStrongMaxAt_iff.mpr ⟨?_, ?_, ?_⟩),
      isInfWellPosedAt_iff.mpr (isStrongMinAt_iff.mpr ⟨?_, ?_, ?_⟩), hgap⟩
    · refine isMaxOn_iff.mpr fun x _ ↦ ?_
      rw [← hV, supInfVal_def]
      exact le_iSup (supInfMarginal f) x
    · intro x hx
      have hVx : supInfMarginal f x = supInfVal f := by
        rw [supInfVal_def]
        exact le_antisymm (le_iSup (supInfMarginal f) x) (iSup_le fun x' ↦ hx (mem_univ x'))
      have hsp_x : IsSaddlePoint f (x, y₀) := by
        refine isSaddlePoint_iff.mpr ⟨fun x' ↦ ?_, fun y' ↦ ?_⟩
        · have h1 : f (x', y₀) ≤ infSupMarginal f y₀ := by
            rw [infSupMarginal_def]; exact le_iSup (fun z ↦ f (z, y₀)) x'
          have h2 : infSupMarginal f y₀ = supInfMarginal f x := by
            rw [hW, ← hVW, hVx]
          have h3 : supInfMarginal f x ≤ f (x, y₀) := by
            rw [supInfMarginal_def]; exact iInf_le (fun z ↦ f (x, z)) y₀
          exact h1.trans (h2.le.trans h3)
        · have h1 : f (x, y₀) ≤ infSupMarginal f y₀ := by
            rw [infSupMarginal_def]; exact le_iSup (fun z ↦ f (z, y₀)) x
          have h2 : infSupMarginal f y₀ = supInfMarginal f x := by
            rw [hW, ← hVW, hVx]
          have h3 : supInfMarginal f x ≤ f (x, y') := by
            rw [supInfMarginal_def]; exact iInf_le (fun z ↦ f (x, z)) y'
          exact h1.trans (h2.le.trans h3)
      exact congrArg Prod.fst (huniq (x, y₀) hsp_x)
    · intro u hu
      rw [isMaximizingSeq_iff, ← supInfVal_def] at hu
      have hz : IsSaddleOptimizingSeq f (fun n ↦ (u n, y₀)) :=
        ⟨hu, by rw [← hW]; exact tendsto_const_nhds, hgap⟩
      exact (Prod.tendsto_iff (fun n ↦ (u n, y₀)) (x₀, y₀)).mp (hseq _ hz) |>.1
    · refine isMinOn_iff.mpr fun y _ ↦ ?_
      rw [hW, infSupVal_def]
      exact iInf_le (infSupMarginal f) y
    · intro y hy
      have hWy : infSupMarginal f y = infSupVal f := by
        rw [infSupVal_def]
        exact le_antisymm (le_iInf fun y' ↦ hy (mem_univ y')) (iInf_le (infSupMarginal f) y)
      have hsp_y : IsSaddlePoint f (x₀, y) := by
        refine isSaddlePoint_iff.mpr ⟨fun x' ↦ ?_, fun y' ↦ ?_⟩
        · have h1 : f (x', y) ≤ infSupMarginal f y := by
            rw [infSupMarginal_def]; exact le_iSup (fun z ↦ f (z, y)) x'
          have h2 : infSupMarginal f y = supInfMarginal f x₀ := by
            rw [hWy, ← hVW, hV]
          have h3 : supInfMarginal f x₀ ≤ f (x₀, y) := by
            rw [supInfMarginal_def]; exact iInf_le (fun z ↦ f (x₀, z)) y
          exact h1.trans (h2.le.trans h3)
        · have h1 : f (x₀, y) ≤ infSupMarginal f y := by
            rw [infSupMarginal_def]; exact le_iSup (fun z ↦ f (z, y)) x₀
          have h2 : infSupMarginal f y = supInfMarginal f x₀ := by
            rw [hWy, ← hVW, hV]
          have h3 : supInfMarginal f x₀ ≤ f (x₀, y') := by
            rw [supInfMarginal_def]; exact iInf_le (fun z ↦ f (x₀, z)) y'
          exact h1.trans (h2.le.trans h3)
      exact congrArg Prod.snd (huniq (x₀, y) hsp_y)
    · intro v hv
      rw [isMinimizingSeq_iff, ← infSupVal_def] at hv
      have hz : IsSaddleOptimizingSeq f (fun n ↦ (x₀, v n)) :=
        ⟨by rw [hV]; exact tendsto_const_nhds, hv, hgap⟩
      exact (Prod.tendsto_iff (fun n ↦ (x₀, v n)) (x₀, y₀)).mp (hseq _ hz) |>.2
  · rintro ⟨hsup, hinf, hgap⟩
    rw [isSupWellPosedAt_iff] at hsup
    rw [isInfWellPosedAt_iff] at hinf
    obtain ⟨hVW, _, _⟩ := eq_and_finite_of_dualityGap_eq_zero hgap
    have hVx₀ : supInfVal f = supInfMarginal f x₀ := by
      rw [supInfVal_def]; exact hsup.iSup_eq
    have hWy₀ : infSupVal f = infSupMarginal f y₀ := by
      rw [infSupVal_def]; exact hinf.iInf_eq
    have hsp₀ : IsSaddlePoint f (x₀, y₀) := by
      have hle1 : supInfMarginal f x₀ ≤ f (x₀, y₀) := by
        rw [supInfMarginal_def]; exact iInf_le (fun y ↦ f (x₀, y)) y₀
      have hle2 : f (x₀, y₀) ≤ infSupMarginal f y₀ := by
        rw [infSupMarginal_def]; exact le_iSup (fun x ↦ f (x, y₀)) x₀
      have heq_vw : supInfMarginal f x₀ = infSupMarginal f y₀ :=
        hVx₀.symm.trans (hVW.trans hWy₀)
      have hv_eq : supInfMarginal f x₀ = f (x₀, y₀) :=
        le_antisymm hle1 (hle2.trans_eq heq_vw.symm)
      exact isSaddlePoint_iff_eq_chain.mpr ⟨hVx₀, hv_eq, hv_eq.symm.trans heq_vw, hWy₀.symm⟩
    refine ⟨isWellPosedSaddlePointAt_iff.mpr ⟨hsp₀, ?_, ?_⟩, hgap⟩
    · rintro ⟨x, y⟩ hsp_xy
      obtain ⟨hVx, _, _, hWy⟩ := isSaddlePoint_iff_eq_chain.mp hsp_xy
      have hx_max : IsMaxOn (supInfMarginal f) univ x := isMaxOn_iff.mpr fun x' _ ↦ by
        rw [← hVx, supInfVal_def]; exact le_iSup (supInfMarginal f) x'
      have hy_min : IsMinOn (infSupMarginal f) univ y := isMinOn_iff.mpr fun y' _ ↦ by
        rw [hWy, infSupVal_def]; exact iInf_le (infSupMarginal f) y'
      exact Prod.ext (hsup.eq_of_isMaxOn hx_max) (hinf.eq_of_isMinOn hy_min)
    · intro z hz
      obtain ⟨hv, hw, _⟩ := hz
      have hu_max : IsMaximizingSeq (supInfMarginal f) (fun n ↦ (z n).1) := by
        rw [isMaximizingSeq_iff, ← supInfVal_def]; exact hv
      have hv_min : IsMinimizingSeq (infSupMarginal f) (fun n ↦ (z n).2) := by
        rw [isMinimizingSeq_iff, ← infSupVal_def]; exact hw
      exact (Prod.tendsto_iff z (x₀, y₀)).mpr
        ⟨hsup.tendsto_of_isMaximizingSeq hu_max, hinf.tendsto_of_isMinimizingSeq hv_min⟩

/-- When $\Delta_f = 0$, the saddle-point problem for $f$ is well-posed if and only if the supinf
problem is sup-well-posed and the infsup problem is inf-well-posed. -/
theorem isWellPosedSaddlePoint_iff_sup_and_inf_of_dualityGap_eq_zero {f : X × Y → EReal}
    (hgap : dualityGap f = 0) :
    IsWellPosedSaddlePoint f ↔ IsSupWellPosed f ∧ IsInfWellPosed f := by
  constructor
  · rintro ⟨⟨x₀, y₀⟩, hwp⟩
    obtain ⟨hs, hi, _⟩ :=
      isWellPosedSaddlePointAt_and_dualityGap_eq_zero_iff.mp ⟨hwp, hgap⟩
    exact ⟨isSupWellPosed_iff.mpr
        (isTychonoffWellPosedMax_iff.mpr ⟨x₀, isSupWellPosedAt_iff.mp hs⟩),
      isInfWellPosed_iff.mpr
        (isTychonoffWellPosedMin_iff.mpr ⟨y₀, isInfWellPosedAt_iff.mp hi⟩)⟩
  · rintro ⟨hs_ex, hi_ex⟩
    obtain ⟨x₀, hs⟩ := isTychonoffWellPosedMax_iff.mp (isSupWellPosed_iff.mp hs_ex)
    obtain ⟨y₀, hi⟩ := isTychonoffWellPosedMin_iff.mp (isInfWellPosed_iff.mp hi_ex)
    exact ⟨(x₀, y₀), (isWellPosedSaddlePointAt_and_dualityGap_eq_zero_iff.mpr
      ⟨isSupWellPosedAt_iff.mpr hs, isInfWellPosedAt_iff.mpr hi, hgap⟩).1⟩

/-- Whenever $(x_0, y_0)$ lies in `finiteDom f` if it is a saddle point (excluding the indeterminate
`EReal` subtraction $\pm\infty - (\pm\infty)$), `IsWellPosedSaddlePointAt f (x₀, y₀)` is equivalent
to `IsSupWellPosedAt f x₀ ∧ IsInfWellPosedAt f y₀ ∧ dualityGap f = 0`. -/
theorem isWellPosedSaddlePointAt_iff_of_finiteDom {f : X × Y → EReal} {x₀ : X} {y₀ : Y}
    (hfin : IsSaddlePoint f (x₀, y₀) → (x₀, y₀) ∈ finiteDom f) :
    IsWellPosedSaddlePointAt f (x₀, y₀) ↔
      IsSupWellPosedAt f x₀ ∧ IsInfWellPosedAt f y₀ ∧ dualityGap f = 0 := by
  rw [← isWellPosedSaddlePointAt_and_dualityGap_eq_zero_iff]
  exact ⟨fun h ↦ ⟨h, h.1.dualityGap_eq_zero (hfin h.1)⟩, And.left⟩

/-- Whenever every saddle point of $f$ has finite value (excluding indeterminate `EReal`
$\pm\infty - (\pm\infty)$), the saddle-point problem for $f$ is well-posed if and only if the supinf
problem is sup-well-posed, the infsup problem is inf-well-posed, and $\Delta_f = 0$. -/
theorem isWellPosedSaddlePoint_iff_sup_and_inf_and_dualityGap_eq_zero {f : X × Y → EReal}
    (hfin : ∀ p : X × Y, IsSaddlePoint f p → p ∈ finiteDom f) :
    IsWellPosedSaddlePoint f ↔
      IsSupWellPosed f ∧ IsInfWellPosed f ∧ dualityGap f = 0 := by
  constructor
  · rintro ⟨⟨x₀, y₀⟩, hwp⟩
    obtain ⟨hs, hi, hg⟩ :=
      (isWellPosedSaddlePointAt_iff_of_finiteDom (hfin (x₀, y₀))).mp hwp
    exact ⟨isSupWellPosed_iff.mpr
        (isTychonoffWellPosedMax_iff.mpr ⟨x₀, isSupWellPosedAt_iff.mp hs⟩),
      isInfWellPosed_iff.mpr
        (isTychonoffWellPosedMin_iff.mpr ⟨y₀, isInfWellPosedAt_iff.mp hi⟩), hg⟩
  · rintro ⟨hs_ex, hi_ex, hg⟩
    exact (isWellPosedSaddlePoint_iff_sup_and_inf_of_dualityGap_eq_zero hg).mpr ⟨hs_ex, hi_ex⟩

/-- Under `(A2)` and `(A4)` (in particular under `(A1)`–`(A4)`), the saddle-point problem for $f$
is well-posed if and only if the supinf problem is sup-well-posed, the infsup problem is
inf-well-posed, and $\Delta_f = 0$. -/
theorem isWellPosedSaddlePoint_iff_sup_and_inf_and_dualityGap_eq_zero_of_boundedProper
    {f : X × Y → EReal}
    (h2 : IsSupInfMarginalBoundedProper f) (h4 : IsInfSupMarginalBoundedProper f) :
    IsWellPosedSaddlePoint f ↔
      IsSupWellPosed f ∧ IsInfWellPosed f ∧ dualityGap f = 0 :=
  isWellPosedSaddlePoint_iff_sup_and_inf_and_dualityGap_eq_zero fun _ hp ↦
    hp.mem_finiteDom_of_boundedProper h2 h4

/-- When $\Delta_f = 0$, well-posedness of both the supinf and infsup problems for $f$ implies
well-posedness of the saddle-point problem for $f$. -/
theorem isWellPosedSaddlePoint_of_supInf_and_infSup_of_dualityGap_eq_zero
    {f : X × Y → EReal} (hgap : dualityGap f = 0)
    (hsup : IsWellPosedSupInf f) (hinf : IsWellPosedInfSup f) :
    IsWellPosedSaddlePoint f := by
  obtain ⟨⟨x₀, y₀⟩, hsol_sup, huniq_sup, hseq_sup⟩ := hsup
  obtain ⟨⟨_, y₁⟩, hsol_inf, _, _⟩ := hinf
  obtain ⟨hVW, _, _⟩ := eq_and_finite_of_dualityGap_eq_zero hgap
  have hv_x₀ : supInfMarginal f x₀ = supInfVal f := (isSupInfSol_iff.mp hsol_sup).2
  have hw_y₁ : infSupMarginal f y₁ = infSupVal f := (isInfSupSol_iff.mp hsol_inf).2
  have hsp_cross : IsSaddlePoint f (x₀, y₁) := by
    have hle1 : supInfMarginal f x₀ ≤ f (x₀, y₁) := by
      rw [supInfMarginal_def]; exact iInf_le (fun y ↦ f (x₀, y)) y₁
    have hle2 : f (x₀, y₁) ≤ infSupMarginal f y₁ := by
      rw [infSupMarginal_def]; exact le_iSup (fun x ↦ f (x, y₁)) x₀
    have heq_vw : supInfMarginal f x₀ = infSupMarginal f y₁ :=
      hv_x₀.trans (hVW.trans hw_y₁.symm)
    have hv_eq : supInfMarginal f x₀ = f (x₀, y₁) :=
      le_antisymm hle1 (hle2.trans_eq heq_vw.symm)
    exact isSaddlePoint_iff_eq_chain.mpr ⟨hv_x₀.symm, hv_eq, hv_eq.symm.trans heq_vw, hw_y₁⟩
  have heq_y : (x₀, y₁) = (x₀, y₀) := huniq_sup (x₀, y₁) hsp_cross.isSupInfSol
  have hy₁₀ : y₁ = y₀ := congrArg Prod.snd heq_y
  subst hy₁₀
  refine ⟨(x₀, y₁), isWellPosedSaddlePointAt_iff.mpr ⟨hsp_cross, ?_, ?_⟩⟩
  · intro p hp
    exact huniq_sup p hp.isSupInfSol
  · intro z hz
    exact hseq_sup z hz.isSupInfOptimizingSeq

/-- Concrete witness on $\mathrm{Bool} \times \mathrm{Bool}$ showing that without $\Delta_f = 0$,
both the supinf and infsup problems can be well-posed while $f$ has no saddle point (so the
saddle-point problem is not well-posed). -/
theorem supInf_and_infSup_wellPosed_not_saddle_witness :
    let f : Bool × Bool → EReal := fun p ↦
      match p.1, p.2 with
      | false, false => ((0 : ℝ) : EReal)
      | false, true => ((3 : ℝ) : EReal)
      | true, false => ((4 : ℝ) : EReal)
      | true, true => ((1 : ℝ) : EReal)
    IsSliceUpperSemicontinuous f ∧ IsSupInfMarginalBoundedProper f ∧
      IsSliceLowerSemicontinuous f ∧ IsInfSupMarginalBoundedProper f ∧
      dualityGap f = ((2 : ℝ) : EReal) ∧ IsWellPosedSupInf f ∧ IsWellPosedInfSup f ∧
      ¬ IsWellPosedSaddlePoint f := by
  dsimp only
  set f : Bool × Bool → EReal := fun p ↦
    match p.1, p.2 with
    | false, false => ((0 : ℝ) : EReal)
    | false, true => ((3 : ℝ) : EReal)
    | true, false => ((4 : ℝ) : EReal)
    | true, true => ((1 : ℝ) : EReal)
  have hv_false : supInfMarginal f false = ((0 : ℝ) : EReal) := by
    rw [supInfMarginal_def]
    refine le_antisymm ((iInf_le (fun y : Bool ↦ f (false, y)) false).trans_eq rfl)
      (le_iInf fun y ↦ ?_)
    cases y
    · rfl
    · change ((0 : ℝ) : EReal) ≤ ((3 : ℝ) : EReal); rw [EReal.coe_le_coe_iff]; norm_num
  have hv_true : supInfMarginal f true = ((1 : ℝ) : EReal) := by
    rw [supInfMarginal_def]
    refine le_antisymm ((iInf_le (fun y : Bool ↦ f (true, y)) true).trans_eq rfl)
      (le_iInf fun y ↦ ?_)
    cases y
    · change ((1 : ℝ) : EReal) ≤ ((4 : ℝ) : EReal); rw [EReal.coe_le_coe_iff]; norm_num
    · rfl
  have hV : supInfVal f = ((1 : ℝ) : EReal) := by
    rw [supInfVal_def]
    refine le_antisymm (iSup_le fun x ↦ ?_)
      (hv_true.symm.le.trans (le_iSup (supInfMarginal f) true))
    cases x
    · rw [hv_false, EReal.coe_le_coe_iff]; norm_num
    · rw [hv_true]
  have hw_false : infSupMarginal f false = ((4 : ℝ) : EReal) := by
    rw [infSupMarginal_def]
    refine le_antisymm (iSup_le fun x ↦ ?_)
      ((show ((4 : ℝ) : EReal) = f (true, false) from rfl).le.trans
        (le_iSup (fun x : Bool ↦ f (x, false)) true))
    cases x
    · change ((0 : ℝ) : EReal) ≤ ((4 : ℝ) : EReal); rw [EReal.coe_le_coe_iff]; norm_num
    · rfl
  have hw_true : infSupMarginal f true = ((3 : ℝ) : EReal) := by
    rw [infSupMarginal_def]
    refine le_antisymm (iSup_le fun x ↦ ?_)
      ((show ((3 : ℝ) : EReal) = f (false, true) from rfl).le.trans
        (le_iSup (fun x : Bool ↦ f (x, true)) false))
    cases x
    · rfl
    · change ((1 : ℝ) : EReal) ≤ ((3 : ℝ) : EReal); rw [EReal.coe_le_coe_iff]; norm_num
  have hW : infSupVal f = ((3 : ℝ) : EReal) := by
    rw [infSupVal_def]
    refine le_antisymm ((iInf_le (infSupMarginal f) true).trans_eq hw_true) (le_iInf fun y ↦ ?_)
    cases y
    · rw [hw_false, EReal.coe_le_coe_iff]; norm_num
    · rw [hw_true]
  have hgap : dualityGap f = ((2 : ℝ) : EReal) := by
    rw [dualityGap_def, hW, hV, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    norm_num
  have hA1 : IsSliceUpperSemicontinuous f :=
    isSliceUpperSemicontinuous_iff.mpr fun _ ↦ continuous_of_discreteTopology.upperSemicontinuous
  have hA2 : IsSupInfMarginalBoundedProper f := isSupInfMarginalBoundedProper_iff.mpr
    ⟨isRealBoundedAbove_iff.mpr ⟨1, fun x ↦ by
      cases x
      · rw [hv_false, EReal.coe_le_coe_iff]; norm_num
      · rw [hv_true, EReal.coe_le_coe_iff]⟩,
      isFiniteProper_iff.mpr ⟨true, by
        rw [mem_finiteDom, hv_true]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩⟩
  have hA3 : IsSliceLowerSemicontinuous f :=
    isSliceLowerSemicontinuous_iff.mpr fun _ ↦ continuous_of_discreteTopology.lowerSemicontinuous
  have hA4 : IsInfSupMarginalBoundedProper f := isInfSupMarginalBoundedProper_iff.mpr
    ⟨isRealBoundedBelow_iff.mpr ⟨3, fun y ↦ by
      cases y
      · rw [hw_false, EReal.coe_le_coe_iff]; norm_num
      · rw [hw_true, EReal.coe_le_coe_iff]⟩,
      isFiniteProper_iff.mpr ⟨true, by
        rw [mem_finiteDom, hw_true]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩⟩
  refine ⟨hA1, hA2, hA3, hA4, hgap, ?_, ?_, ?_⟩
  · refine ⟨(true, true), isWellPosedSupInfAt_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · exact isSupInfSol_iff.mpr ⟨hv_true.symm, hv_true.trans hV.symm⟩
    · rintro ⟨x, y⟩ hsol
      obtain ⟨h1, h2⟩ := isSupInfSol_iff.mp hsol
      cases x
      · rw [hv_false, hV, EReal.coe_eq_coe_iff] at h2; norm_num at h2
      · cases y
        · rw [hv_true] at h1
          change ((4 : ℝ) : EReal) = ((1 : ℝ) : EReal) at h1
          rw [EReal.coe_eq_coe_iff] at h1; norm_num at h1
        · rfl
    · intro z hz
      obtain ⟨hzv, hzf⟩ := isSupInfOptimizingSeq_iff.mp hz
      rw [hV] at hzv hzf
      have hev_x : ∀ᶠ n in atTop, ((0.5 : ℝ) : EReal) < supInfMarginal f (z n).1 :=
        hzv (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr (by norm_num)))
      have hev_f : ∀ᶠ n in atTop, f (z n) < ((2 : ℝ) : EReal) :=
        hzf (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by norm_num)))
      have hev_eq : ∀ᶠ n in atTop, z n = (true, true) := by
        filter_upwards [hev_x, hev_f] with n hnx hnf
        rcases hzn : z n with ⟨bx, by_⟩
        rw [hzn] at hnx hnf
        cases bx
        · rw [hv_false, EReal.coe_lt_coe_iff] at hnx; norm_num at hnx
        · cases by_
          · change ((4 : ℝ) : EReal) < ((2 : ℝ) : EReal) at hnf
            rw [EReal.coe_lt_coe_iff] at hnf; norm_num at hnf
          · rfl
      rw [nhds_discrete, tendsto_pure]
      exact hev_eq
  · refine ⟨(false, true), isWellPosedInfSupAt_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · exact isInfSupSol_iff.mpr ⟨hw_true.symm, hw_true.trans hW.symm⟩
    · rintro ⟨x, y⟩ hsol
      obtain ⟨h1, h2⟩ := isInfSupSol_iff.mp hsol
      cases y
      · rw [hw_false, hW, EReal.coe_eq_coe_iff] at h2; norm_num at h2
      · cases x
        · rfl
        · rw [hw_true] at h1
          change ((1 : ℝ) : EReal) = ((3 : ℝ) : EReal) at h1
          rw [EReal.coe_eq_coe_iff] at h1; norm_num at h1
    · intro z hz
      obtain ⟨hzw, hzf⟩ := isInfSupOptimizingSeq_iff.mp hz
      rw [hW] at hzw hzf
      have hev_y : ∀ᶠ n in atTop, infSupMarginal f (z n).2 < ((3.5 : ℝ) : EReal) :=
        hzw (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by norm_num)))
      have hev_f : ∀ᶠ n in atTop, ((2 : ℝ) : EReal) < f (z n) :=
        hzf (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr (by norm_num)))
      have hev_eq : ∀ᶠ n in atTop, z n = (false, true) := by
        filter_upwards [hev_y, hev_f] with n hny hnf
        rcases hzn : z n with ⟨bx, by_⟩
        rw [hzn] at hny hnf
        cases by_
        · rw [hw_false, EReal.coe_lt_coe_iff] at hny; norm_num at hny
        · cases bx
          · rfl
          · change ((2 : ℝ) : EReal) < ((1 : ℝ) : EReal) at hnf
            rw [EReal.coe_lt_coe_iff] at hnf; norm_num at hnf
      rw [nhds_discrete, tendsto_pure]
      exact hev_eq
  · rintro ⟨p, hp⟩
    have h0 := hp.1.dualityGap_eq_zero (hp.1.mem_finiteDom_of_boundedProper hA2 hA4)
    rw [hgap, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h0
    norm_num at h0

/-- Cavazzuti–Morgan witness on $[-1, 1] \times [-1, 1]$ confirming that well-posedness of the
saddle-point problem does not entail well-posedness of the corresponding supinf or infsup problem:
for $f(x, y) = x y$ on $[-1, 1] \times [-1, 1]$, we have $v_f(x) = -|x|$ and $w_f(y) = |y|$, so
`(A1)`–`(A4)` hold and the saddle-point problem is well-posed at $(0, 0)$, yet neither the supinf
problem nor the infsup problem is well-posed because $(0, 0)$ and $(0, 1)$ both solve the supinf
problem while $(0, 0)$ and $(1, 0)$ both solve the infsup problem. -/
theorem wellPosedSaddlePoint_not_wellPosedSupInf_witness :
    let I := Set.Icc (-1 : ℝ) 1
    let f : I × I → EReal := fun p ↦ (((p.1 : ℝ) * (p.2 : ℝ) : ℝ) : EReal)
    IsSliceUpperSemicontinuous f ∧ IsSupInfMarginalBoundedProper f ∧
      IsSliceLowerSemicontinuous f ∧ IsInfSupMarginalBoundedProper f ∧
      IsWellPosedSaddlePoint f ∧ ¬ IsWellPosedSupInf f ∧ ¬ IsWellPosedInfSup f := by
  dsimp only
  set I := Set.Icc (-1 : ℝ) 1
  set f : I × I → EReal := fun p ↦ (((p.1 : ℝ) * (p.2 : ℝ) : ℝ) : EReal)
  let z0 : I := ⟨0, by norm_num, by norm_num⟩
  let z1 : I := ⟨1, by norm_num, by norm_num⟩
  let zm1 : I := ⟨-1, by norm_num, by norm_num⟩
  have hv : ∀ x : I, supInfMarginal f x = ((-|(x : ℝ)| : ℝ) : EReal) := by
    intro x
    rw [supInfMarginal_def]
    refine le_antisymm ?_ (le_iInf fun y ↦ EReal.coe_le_coe_iff.mpr ?_)
    · by_cases hx : 0 ≤ (x : ℝ)
      · refine (iInf_le (fun y : I ↦ f (x, y)) zm1).trans_eq ?_
        change (((x : ℝ) * (-1) : ℝ) : EReal) = ((-|(x : ℝ)| : ℝ) : EReal)
        rw [abs_of_nonneg hx, EReal.coe_eq_coe_iff]; ring
      · push Not at hx
        refine (iInf_le (fun y : I ↦ f (x, y)) z1).trans_eq ?_
        change (((x : ℝ) * 1 : ℝ) : EReal) = ((-|(x : ℝ)| : ℝ) : EReal)
        rw [abs_of_neg hx, EReal.coe_eq_coe_iff]; ring
    · have h1 : |(x : ℝ) * (y : ℝ)| ≤ |(x : ℝ)| * 1 := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr y.2) (abs_nonneg _)
      linarith [neg_abs_le ((x : ℝ) * (y : ℝ))]
  have hw : ∀ y : I, infSupMarginal f y = ((|(y : ℝ)| : ℝ) : EReal) := by
    intro y
    rw [infSupMarginal_def]
    refine le_antisymm (iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
    · have h1 : |(x : ℝ) * (y : ℝ)| ≤ 1 * |(y : ℝ)| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr x.2) (abs_nonneg _)
      linarith [le_abs_self ((x : ℝ) * (y : ℝ))]
    · by_cases hy : 0 ≤ (y : ℝ)
      · refine (le_iSup (fun x : I ↦ f (x, y)) z1).trans_eq' ?_
        change ((1 * (y : ℝ) : ℝ) : EReal) = ((|(y : ℝ)| : ℝ) : EReal)
        rw [abs_of_nonneg hy, EReal.coe_eq_coe_iff]; ring
      · push Not at hy
        refine (le_iSup (fun x : I ↦ f (x, y)) zm1).trans_eq' ?_
        change (((-1) * (y : ℝ) : ℝ) : EReal) = ((|(y : ℝ)| : ℝ) : EReal)
        rw [abs_of_neg hy, EReal.coe_eq_coe_iff]; ring
  have hv_z0 : supInfMarginal f z0 = 0 := by
    rw [hv]; simp [z0]
  have hw_z0 : infSupMarginal f z0 = 0 := by
    rw [hw]; simp [z0]
  have hV : supInfVal f = 0 := by
    rw [supInfVal_def]
    refine le_antisymm (iSup_le fun x ↦ ?_)
      (hv_z0.symm.le.trans (le_iSup (supInfMarginal f) z0))
    rw [hv, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith [abs_nonneg (x : ℝ)]
  have hW : infSupVal f = 0 := by
    rw [infSupVal_def]
    refine le_antisymm ((iInf_le (infSupMarginal f) z0).trans_eq hw_z0)
      (le_iInf fun y ↦ ?_)
    rw [hw, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact abs_nonneg (y : ℝ)
  have hgap : dualityGap f = 0 := by rw [dualityGap_def, hW, hV]; simp
  have hA1 : IsSliceUpperSemicontinuous f := isSliceUpperSemicontinuous_iff.mpr fun y ↦ by
    have hcont : Continuous (fun x : I ↦ (((x : ℝ) * (y : ℝ) : ℝ) : EReal)) :=
      EReal.continuous_coe_iff.mpr (continuous_subtype_val.mul continuous_const)
    exact hcont.upperSemicontinuous
  have hA2 : IsSupInfMarginalBoundedProper f := isSupInfMarginalBoundedProper_iff.mpr
    ⟨isRealBoundedAbove_iff.mpr ⟨0, fun x ↦ by
      rw [hv, EReal.coe_le_coe_iff]; linarith [abs_nonneg (x : ℝ)]⟩,
      isFiniteProper_iff.mpr ⟨z0, by
        rw [mem_finiteDom, hv]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩⟩
  have hA3 : IsSliceLowerSemicontinuous f := isSliceLowerSemicontinuous_iff.mpr fun x ↦ by
    have hcont : Continuous (fun y : I ↦ (((x : ℝ) * (y : ℝ) : ℝ) : EReal)) :=
      EReal.continuous_coe_iff.mpr (continuous_const.mul continuous_subtype_val)
    exact hcont.lowerSemicontinuous
  have hA4 : IsInfSupMarginalBoundedProper f := isInfSupMarginalBoundedProper_iff.mpr
    ⟨isRealBoundedBelow_iff.mpr ⟨0, fun y ↦ by
      rw [hw, EReal.coe_le_coe_iff]; exact abs_nonneg (y : ℝ)⟩,
      isFiniteProper_iff.mpr ⟨z0, by
        rw [mem_finiteDom, hw]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩⟩
  have hsup_wp : IsSupWellPosedAt f z0 := by
    rw [isSupWellPosedAt_iff, isStrongMaxAt_iff_of_t1Space]
    refine ⟨isMaxOn_iff.mpr fun x _ ↦ ?_, fun u hu ↦ ?_⟩
    · rw [hv, hv_z0, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      linarith [abs_nonneg (x : ℝ)]
    · rw [isMaximizingSeq_iff, ← supInfVal_def, hV, ← EReal.coe_zero] at hu
      simp_rw [hv] at hu
      rw [EReal.tendsto_coe] at hu
      rw [tendsto_subtype_rng]
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      have hev := hu (Ioi_mem_nhds (show -ε < (0 : ℝ) by linarith))
      filter_upwards [hev] with n hn
      have hlt : -ε < -|(u n : ℝ)| := hn
      rw [Real.dist_eq]; dsimp [z0]; rw [sub_zero]
      linarith
  have hinf_wp : IsInfWellPosedAt f z0 := by
    rw [isInfWellPosedAt_iff, isStrongMinAt_iff_of_t1Space]
    refine ⟨isMinOn_iff.mpr fun y _ ↦ ?_, fun v hv_seq ↦ ?_⟩
    · rw [hw_z0, hw, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact abs_nonneg (y : ℝ)
    · rw [isMinimizingSeq_iff, ← infSupVal_def, hW, ← EReal.coe_zero] at hv_seq
      simp_rw [hw] at hv_seq
      rw [EReal.tendsto_coe] at hv_seq
      rw [tendsto_subtype_rng]
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      have hev := hv_seq (Iio_mem_nhds hε)
      filter_upwards [hev] with n hn
      have hlt : |(v n : ℝ)| < ε := hn
      rw [Real.dist_eq]; dsimp [z0]; rw [sub_zero]
      exact hlt
  refine ⟨hA1, hA2, hA3, hA4, ?_, ?_, ?_⟩
  · exact ⟨(z0, z0),
      (isWellPosedSaddlePointAt_and_dualityGap_eq_zero_iff.mpr ⟨hsup_wp, hinf_wp, hgap⟩).1⟩
  · rintro ⟨p₀, _, huniq, _⟩
    have hf00 : f (z0, z0) = 0 := by simp [f, z0]
    have hf01 : f (z0, z1) = 0 := by simp [f, z0]
    have hs0 : IsSupInfSol f (z0, z0) :=
      isSupInfSol_iff.mpr ⟨hf00.trans hv_z0.symm, hv_z0.trans hV.symm⟩
    have hs1 : IsSupInfSol f (z0, z1) :=
      isSupInfSol_iff.mpr ⟨hf01.trans hv_z0.symm, hv_z0.trans hV.symm⟩
    have heq : (z0, z0) = (z0, z1) := (huniq _ hs0).trans (huniq _ hs1).symm
    have h01 : (0 : ℝ) = 1 := congrArg (fun q : I × I ↦ (q.2 : ℝ)) heq
    norm_num at h01
  · rintro ⟨p₀, _, huniq, _⟩
    have hf00 : f (z0, z0) = 0 := by simp [f, z0]
    have hf10 : f (z1, z0) = 0 := by simp [f, z0]
    have hi0 : IsInfSupSol f (z0, z0) :=
      isInfSupSol_iff.mpr ⟨hf00.trans hw_z0.symm, hw_z0.trans hW.symm⟩
    have hi1 : IsInfSupSol f (z1, z0) :=
      isInfSupSol_iff.mpr ⟨hf10.trans hw_z0.symm, hw_z0.trans hW.symm⟩
    have heq : (z0, z0) = (z1, z0) := (huniq _ hi0).trans (huniq _ hi1).symm
    have h01 : (0 : ℝ) = 1 := congrArg (fun q : I × I ↦ (q.1 : ℝ)) heq
    norm_num at h01

end SaddleWellPosedDefs

/-! ### Perturbation theorem for well-posed saddle-point problems -/

section PerturbationWellPosed

/-- Perturbation theorem for saddle-point well-posedness: if $X$ and $Y$ are completely regular
spaces, $f : X \times Y \to [-\infty, +\infty]$ satisfies `(A2)` and `(A4)` (in particular under
`(A1)`–`(A4)`), $k \in C_b(X)$ and $r \in C_b(Y)$ satisfy $k(x_0) = r(y_0) = 0$ and $(x_0, y_0)$
is a saddle point of $f(x, y) - k(x) + r(y)$, and $x_0$ and $y_0$ have countably generated
neighborhood filters in $X$ and $Y$, then for every $\delta > 0$ there exist nonnegative bounded
continuous functions $k' : X \to \mathbb{R}_+$ and $r' : Y \to \mathbb{R}_+$ with
$k'(x_0) = r'(y_0) = 0$, $\|k'\|_\infty < \delta$, $\|r'\|_\infty < \delta$, such that for
$g(x, y) := f(x, y) - k(x) + r(y) - k'(x) + r'(y)$:
1. the supinf problem is sup-well-posed with unique sup-solution at $x_0$;
2. the infsup problem is inf-well-posed with unique inf-solution at $y_0$;
3. the saddle-point problem is well-posed with unique solution at $(x_0, y_0)$. -/
theorem exists_perturbation_saddlePoint_wellPosed
    {X Y : Type*} [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    {f : X × Y → EReal}
    (h2 : IsSupInfMarginalBoundedProper f) (h4 : IsInfSupMarginalBoundedProper f)
    {x₀ : X} {y₀ : Y} [(𝓝 x₀).IsCountablyGenerated] [(𝓝 y₀).IsCountablyGenerated]
    {k : X →ᵇ ℝ} {r : Y →ᵇ ℝ}
    (hk_x₀ : k x₀ = 0) (hr_y₀ : r y₀ = 0)
    (hsp : IsSaddlePoint (fun z : X × Y ↦ f z - (k z.1 : EReal) + (r z.2 : EReal)) (x₀, y₀))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k' : X →ᵇ ℝ) (r' : Y →ᵇ ℝ),
      (∀ x : X, 0 ≤ k' x) ∧ (∀ y : Y, 0 ≤ r' y) ∧
      k' x₀ = 0 ∧ r' y₀ = 0 ∧ ‖k'‖ < δ ∧ ‖r'‖ < δ ∧
      (let g : X × Y → EReal :=
        fun z ↦ f z - (k z.1 : EReal) + (r z.2 : EReal) - (k' z.1 : EReal) + (r' z.2 : EReal)
      IsSupWellPosedAt g x₀ ∧ IsInfWellPosedAt g y₀ ∧ IsWellPosedSaddlePointAt g (x₀, y₀)) := by
  obtain ⟨k', hk'_nn, hk'_x₀, hk'_lt, _, hk'_tendsto⟩ :=
    exists_boundedContinuous_pos_and_tendsto_of_nhds_countablyGenerated x₀ hδ
  obtain ⟨r', hr'_nn, hr'_y₀, hr'_lt, _, hr'_tendsto⟩ :=
    exists_boundedContinuous_pos_and_tendsto_of_nhds_countablyGenerated y₀ hδ
  refine ⟨k', r', hk'_nn, hr'_nn, hk'_x₀, hr'_y₀, hk'_lt, hr'_lt, ?_⟩
  dsimp only
  let f₀ : X × Y → EReal := fun z ↦ f z - (k z.1 : EReal) + (r z.2 : EReal)
  let g : X × Y → EReal := fun z ↦ f₀ z - (k' z.1 : EReal) + (r' z.2 : EReal)
  have hf₀_eq : f₀ = fun z : X × Y ↦ f z + ((-k) z.1 : EReal) + (r z.2 : EReal) := by
    funext z; simp [f₀, ereal_sub_coe_wp]
  have hf₀_A2 : IsSupInfMarginalBoundedProper f₀ := by
    rw [hf₀_eq]; exact isSupInfMarginalBoundedProper_add_separable h2 (-k) r
  have hf₀_A4 : IsInfSupMarginalBoundedProper f₀ := by
    rw [hf₀_eq]; exact isInfSupMarginalBoundedProper_add_separable h4 (-k) r
  have hf₀_dom : (x₀, y₀) ∈ finiteDom f₀ := hsp.mem_finiteDom_of_boundedProper hf₀_A2 hf₀_A4
  set c : ℝ := (f (x₀, y₀)).toReal
  have hf₀_at : f₀ (x₀, y₀) = f (x₀, y₀) := by simp [f₀, hk_x₀, hr_y₀]
  have hc : (c : EReal) = f (x₀, y₀) := by
    have hdom : (x₀, y₀) ∈ finiteDom f := by rwa [mem_finiteDom, ← hf₀_at, ← mem_finiteDom]
    exact coe_toReal_of_mem_finiteDom hdom
  have hg_at : g (x₀, y₀) = (c : EReal) := by simp [g, hf₀_at, hk'_x₀, hr'_y₀, hc]
  obtain ⟨hsp_max, hsp_min⟩ := isSaddlePoint_iff.mp hsp
  have hg_upper : ∀ x : X, g (x, y₀) ≤ ((c - k' x : ℝ) : EReal) := by
    intro x
    have h1 : f₀ (x, y₀) ≤ (c : EReal) := (hsp_max x).trans_eq (hf₀_at.trans hc.symm)
    calc
      g (x, y₀) = f₀ (x, y₀) - (k' x : EReal) := by simp [g, hr'_y₀]
      _ ≤ (c : EReal) - (k' x : EReal) := by
          rw [ereal_sub_coe_wp, ereal_sub_coe_wp]; exact add_le_add h1 le_rfl
      _ = ((c - k' x : ℝ) : EReal) := (EReal.coe_sub c (k' x)).symm
  have hg_lower : ∀ y : Y, ((c + r' y : ℝ) : EReal) ≤ g (x₀, y) := by
    intro y
    have h1 : (c : EReal) ≤ f₀ (x₀, y) := (hc.trans hf₀_at.symm).le.trans (hsp_min y)
    calc
      ((c + r' y : ℝ) : EReal) = (c : EReal) + (r' y : EReal) := EReal.coe_add c (r' y)
      _ ≤ f₀ (x₀, y) + (r' y : EReal) := add_le_add h1 le_rfl
      _ = g (x₀, y) := by simp [g, hk'_x₀]
  have hg_sp : IsSaddlePoint g (x₀, y₀) := by
    refine isSaddlePoint_iff.mpr ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [hg_at]
      exact (hg_upper x).trans (EReal.coe_le_coe_iff.mpr (by linarith [hk'_nn x]))
    · rw [hg_at]
      exact (EReal.coe_le_coe_iff.mpr (by linarith [hr'_nn y])).trans (hg_lower y)
  have hv_g_le : ∀ x : X, supInfMarginal g x ≤ ((c - k' x : ℝ) : EReal) := fun x ↦ by
    rw [supInfMarginal_def]
    exact (iInf_le (fun y ↦ g (x, y)) y₀).trans (hg_upper x)
  have hw_g_ge : ∀ y : Y, ((c + r' y : ℝ) : EReal) ≤ infSupMarginal g y := fun y ↦ by
    rw [infSupMarginal_def]
    exact (hg_lower y).trans (le_iSup (fun x ↦ g (x, y)) x₀)
  obtain ⟨hV_g, hv_g_x₀, hw_g_y₀, hW_g⟩ := isSaddlePoint_iff_eq_chain.mp hg_sp
  have hv_x₀_c : supInfMarginal g x₀ = (c : EReal) := hv_g_x₀.trans hg_at
  have hw_y₀_c : infSupMarginal g y₀ = (c : EReal) := hw_g_y₀.symm.trans hg_at
  have hV_c : supInfVal g = (c : EReal) := hV_g.trans hv_x₀_c
  have hW_c : infSupVal g = (c : EReal) := hW_g.symm.trans hw_y₀_c
  have hgap_g : dualityGap g = 0 := hg_sp.dualityGap_eq_zero
    (mem_finiteDom.mpr ⟨by rw [hg_at]; exact EReal.coe_ne_bot c,
      by rw [hg_at]; exact EReal.coe_ne_top c⟩)
  have hsup_wp : IsSupWellPosedAt g x₀ := by
    rw [isSupWellPosedAt_iff, isStrongMaxAt_iff_of_t1Space]
    refine ⟨isMaxOn_iff.mpr fun x _ ↦ ?_, fun u hu ↦ hk'_tendsto u ?_⟩
    · rw [hv_x₀_c]
      exact (hv_g_le x).trans (EReal.coe_le_coe_iff.mpr (by linarith [hk'_nn x]))
    · rw [isMaximizingSeq_iff, ← supInfVal_def, hV_c] at hu
      refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
      have hev := hu (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr (show c - η < c by linarith)))
      filter_upwards [hev] with n hn
      have hlt : ((c - η : ℝ) : EReal) < ((c - k' (u n) : ℝ) : EReal) :=
        lt_of_lt_of_le hn (hv_g_le (u n))
      rw [EReal.coe_lt_coe_iff] at hlt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hk'_nn (u n))]
      linarith
  have hinf_wp : IsInfWellPosedAt g y₀ := by
    rw [isInfWellPosedAt_iff, isStrongMinAt_iff_of_t1Space]
    refine ⟨isMinOn_iff.mpr fun y _ ↦ ?_, fun v hv_seq ↦ hr'_tendsto v ?_⟩
    · rw [hw_y₀_c]
      exact (EReal.coe_le_coe_iff.mpr (by linarith [hr'_nn y])).trans (hw_g_ge y)
    · rw [isMinimizingSeq_iff, ← infSupVal_def, hW_c] at hv_seq
      refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
      have hev := hv_seq (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (show c < c + η by linarith)))
      filter_upwards [hev] with n hn
      have hlt : ((c + r' (v n) : ℝ) : EReal) < ((c + η : ℝ) : EReal) :=
        lt_of_le_of_lt (hw_g_ge (v n)) hn
      rw [EReal.coe_lt_coe_iff] at hlt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr'_nn (v n))]
      linarith
  have hsp_wp : IsWellPosedSaddlePointAt g (x₀, y₀) :=
    (isWellPosedSaddlePointAt_and_dualityGap_eq_zero_iff.mpr ⟨hsup_wp, hinf_wp, hgap_g⟩).1
  exact ⟨hsup_wp, hinf_wp, hsp_wp⟩

/-- Combined saddle-point well-posedness variational principle directly under the hypotheses of the
minimax variational principle (`saddle_point_variational_principle`): under `(A1)`–`(A4)` on
completely regular spaces $X$ and $Y$, if $\varepsilon' > 0$, $\varepsilon'' > 0$, $\delta > 0$,
$v_f(x_0) > V_f - \varepsilon'$, $w_f(y_0) < W_f + \varepsilon''$, and $x_0, y_0$ have countably
generated neighborhood filters, then there exist nonnegative bounded continuous functions
$k, k' \in C_b(X)$ and $r, r' \in C_b(Y)$ vanishing at $x_0$ and $y_0$ with
$\|k\|_\infty < 2\varepsilon' + \varepsilon'' + \Delta_f$,
$\|r\|_\infty < \varepsilon' + 2\varepsilon'' + \Delta_f$, $\|k'\|_\infty < \delta$,
$\|r'\|_\infty < \delta$, such that $g = f - k + r - k' + r'$ is sup-well-posed at $x_0$,
inf-well-posed at $y_0$, and saddle-point well-posed at $(x_0, y_0)$. -/
theorem saddle_point_variational_wellPosed
    {X Y : Type*} [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    {f : X × Y → EReal}
    (h1 : IsSliceUpperSemicontinuous f) (h2 : IsSupInfMarginalBoundedProper f)
    (h3 : IsSliceLowerSemicontinuous f) (h4 : IsInfSupMarginalBoundedProper f)
    {ε' ε'' δ : ℝ} (hε' : 0 < ε') (hε'' : 0 < ε'') (hδ : 0 < δ)
    {x₀ : X} {y₀ : Y} [(𝓝 x₀).IsCountablyGenerated] [(𝓝 y₀).IsCountablyGenerated]
    (hx₀ : supInfVal f - (ε' : EReal) < supInfMarginal f x₀)
    (hy₀ : infSupMarginal f y₀ < infSupVal f + (ε'' : EReal)) :
    ∃ (k k' : X →ᵇ ℝ) (r r' : Y →ᵇ ℝ),
      (∀ x : X, 0 ≤ k x) ∧ (∀ x : X, 0 ≤ k' x) ∧
      (∀ y : Y, 0 ≤ r y) ∧ (∀ y : Y, 0 ≤ r' y) ∧
      k x₀ = 0 ∧ k' x₀ = 0 ∧ r y₀ = 0 ∧ r' y₀ = 0 ∧
      ‖k‖ < 2 * ε' + ε'' + (dualityGap f).toReal ∧
      ‖r‖ < ε' + 2 * ε'' + (dualityGap f).toReal ∧
      ‖k'‖ < δ ∧ ‖r'‖ < δ ∧
      IsSaddlePoint (fun z : X × Y ↦ f z - (k z.1 : EReal) + (r z.2 : EReal)) (x₀, y₀) ∧
      (let g : X × Y → EReal :=
        fun z ↦ f z - (k z.1 : EReal) + (r z.2 : EReal) - (k' z.1 : EReal) + (r' z.2 : EReal)
      IsSupWellPosedAt g x₀ ∧ IsInfWellPosedAt g y₀ ∧ IsWellPosedSaddlePointAt g (x₀, y₀)) := by
  obtain ⟨k, r, hk_nn, hr_nn, hk_x₀, hr_y₀, hk_lt, hr_lt, hsp⟩ :=
    saddle_point_variational_principle h1 h2 h3 h4 hε' hε'' hx₀ hy₀
  obtain ⟨k', r', hk'_nn, hr'_nn, hk'_x₀, hr'_y₀, hk'_lt, hr'_lt, hg_wp⟩ :=
    exists_perturbation_saddlePoint_wellPosed h2 h4 hk_x₀ hr_y₀ hsp hδ
  exact ⟨k, k', r, r', hk_nn, hk'_nn, hr_nn, hr'_nn, hk_x₀, hk'_x₀, hr_y₀, hr'_y₀,
    hk_lt, hr_lt, hk'_lt, hr'_lt, hsp, hg_wp⟩

end PerturbationWellPosed

end Papers.arxiv_2306_14001
