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

public import PaperLib.Optimization.VariationalStability.TychonoffWellPosedness

import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Saddle-Point Definitions, Assumptions, and Zero-Gap Examples

Formalization under standard Lean axioms of the foundational minimax definitions, standing
assumptions `(A1)`–`(A4)`, duality-gap finiteness, and zero-gap non-existence example in Section 3
("Variational principle for saddle points", lines 196–248) of Detelina Kamburova, Rumen Marinov,
and Nadia Zlateva, *Saddle points in completely regular topological spaces* (`arXiv:2306.14001v2`).

For an extended-real-valued function $f : X \times Y \to [-\infty, +\infty]$ on topological spaces
$X$ and $Y$, we define:
- The marginal value functions $v_f(x) := \inf_{y \in Y} f(x, y)$ (`supInfMarginal`) and
  $w_f(y) := \sup_{x \in X} f(x, y)$ (`infSupMarginal`), the optimal values
  $V_f := \sup_{x \in X} v_f(x)$ (`supInfVal`) and $W_f := \inf_{y \in Y} w_f(y)$ (`infSupVal`), and
  the minimax duality gap $\Delta_f := W_f - V_f$ (`dualityGap`).
- Solutions to the supinf and infsup problems (`IsSupInfSol`, `IsInfSupSol`), saddle points
  (`IsSaddlePoint`), and $\varepsilon$-saddle points (`IsEpsSaddlePoint`).
- The standing semicontinuity and boundedness/properness hypotheses `(A1)`–`(A4)`
  (`IsSliceUpperSemicontinuous`, `IsSupInfMarginalBoundedProper`, `IsSliceLowerSemicontinuous`,
  `IsInfSupMarginalBoundedProper`), marginal semicontinuity, finiteness of $V_f$, $W_f$, and
  $\Delta_f$, permanence of `(A1)`–`(A4)` under bounded continuous perturbations, and the concrete
  zero-gap non-existence example $f(x, y) = x - y$ on $(0, 1) \times (0, 1]$.

## Main declarations

- `Papers.arxiv_2306_14001.supInfMarginal`, `Papers.arxiv_2306_14001.supInfVal`,
  `Papers.arxiv_2306_14001.infSupMarginal`, `Papers.arxiv_2306_14001.infSupVal`,
  `Papers.arxiv_2306_14001.dualityGap`.
- `Papers.arxiv_2306_14001.IsSupInfSol`, `Papers.arxiv_2306_14001.IsInfSupSol`,
  `Papers.arxiv_2306_14001.IsSaddlePoint`, `Papers.arxiv_2306_14001.IsEpsSaddlePoint`.
- `Papers.arxiv_2306_14001.IsSliceUpperSemicontinuous`,
  `Papers.arxiv_2306_14001.IsSupInfMarginalBoundedProper`,
  `Papers.arxiv_2306_14001.IsSliceLowerSemicontinuous`,
  `Papers.arxiv_2306_14001.IsInfSupMarginalBoundedProper`.
- `Papers.arxiv_2306_14001.supInfVal_le_infSupVal`,
  `Papers.arxiv_2306_14001.dualityGap_nonneg`,
  `Papers.arxiv_2306_14001.dualityGap_nonneg_of_boundedProper`,
  `Papers.arxiv_2306_14001.isSaddlePoint_iff_eq_chain`,
  `Papers.arxiv_2306_14001.IsSaddlePoint.supInfVal_eq_apply`,
  `Papers.arxiv_2306_14001.IsSaddlePoint.infSupVal_eq_apply`,
  `Papers.arxiv_2306_14001.dualityGap_finite_of_boundedProper`,
  `Papers.arxiv_2306_14001.subExample_dualityGap_eq_zero_and_no_saddlePoint`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.14001v2`, Section 3,
lines 196–248 and line 313):

- Lines 197–212 (supinf and infsup solutions): `Papers.arxiv_2306_14001.IsSupInfSol`,
  `Papers.arxiv_2306_14001.IsInfSupSol`.
- `\label{v}`, lines 215–228 ($v_f$, $V_f$, $w_f$, $W_f$, $\Delta_f \ge 0$):
  `Papers.arxiv_2306_14001.supInfMarginal`, `Papers.arxiv_2306_14001.supInfVal`,
  `Papers.arxiv_2306_14001.infSupMarginal`, `Papers.arxiv_2306_14001.infSupVal`,
  `Papers.arxiv_2306_14001.dualityGap`, `Papers.arxiv_2306_14001.supInfVal_le_infSupVal`,
  `Papers.arxiv_2306_14001.dualityGap_nonneg`.
- Lines 230–234 (saddle points and characterization):
  `Papers.arxiv_2306_14001.IsSaddlePoint`,
  `Papers.arxiv_2306_14001.isSaddlePoint_iff_eq_chain`,
  `Papers.arxiv_2306_14001.IsSaddlePoint.isSupInfSol`,
  `Papers.arxiv_2306_14001.IsSaddlePoint.isInfSupSol`,
  `Papers.arxiv_2306_14001.IsSaddlePoint.dualityGap_eq_zero`.
- Line 236 (example $f(x, y) = x - y$ on $(0, 1) \times (0, 1]$ with $\Delta_f = 0$ and no saddle
  point): `Papers.arxiv_2306_14001.subExample_dualityGap_eq_zero_and_no_saddlePoint`.
- Lines 239–247 (assumptions `(A1)`–`(A4)` and finiteness of $\Delta_f$):
  `Papers.arxiv_2306_14001.IsSliceUpperSemicontinuous`,
  `Papers.arxiv_2306_14001.IsSupInfMarginalBoundedProper`,
  `Papers.arxiv_2306_14001.IsSliceLowerSemicontinuous`,
  `Papers.arxiv_2306_14001.IsInfSupMarginalBoundedProper`,
  `Papers.arxiv_2306_14001.dualityGap_finite_of_boundedProper`.
- Line 313 ($\varepsilon$-saddle point definition): `Papers.arxiv_2306_14001.IsEpsSaddlePoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_14001

open Filter Set Topology TopologicalSpace VariationalAnalysis
open scoped BoundedContinuousFunction

/-! ### Auxiliary `EReal` algebra and semicontinuity lemmas -/

private lemma ereal_iSup_neg {ι : Sort*} (g : ι → EReal) :
    (⨆ i, -g i) = -⨅ i, g i := by
  refine le_antisymm (iSup_le fun i ↦ EReal.neg_le_neg_iff.mpr (iInf_le g i)) ?_
  rw [EReal.neg_le]
  exact le_iInf fun i ↦ EReal.neg_le.mp (le_iSup (fun j ↦ -g j) i)

private lemma ereal_iInf_neg {ι : Sort*} (g : ι → EReal) :
    (⨅ i, -g i) = -⨆ i, g i := by
  have h := ereal_iSup_neg (fun i ↦ -g i)
  simp only [neg_neg] at h
  exact neg_injective (by rw [neg_neg, h])

private lemma ereal_add_coe_assoc (a : EReal) (b c : ℝ) :
    a + ((b + c : ℝ) : EReal) = a + (b : EReal) + (c : EReal) := by
  cases a <;> simp [← EReal.coe_add, add_assoc]

private lemma ereal_sub_coe (a : EReal) (b : ℝ) :
    a - (b : EReal) = a + ((-b : ℝ) : EReal) := by
  rw [EReal.coe_neg]; rfl

private lemma ereal_neg_add_coe (a : EReal) (b : ℝ) :
    -(a + (b : EReal)) = -a - (b : EReal) := by
  cases a <;> simp [← EReal.coe_add, ← EReal.coe_neg, sub_eq_add_neg, add_comm]

private lemma ereal_bot_add_of_ne_top {a : EReal} (ha : a ≠ ⊤) : (⊥ : EReal) + a = ⊥ := by
  cases a with
  | bot => rfl
  | coe _ => rfl
  | top => exact absurd rfl ha

private lemma ereal_iInf_add_coe {ι : Sort*} (g : ι → EReal) (c : ℝ) :
    (⨅ i, (g i + (c : EReal))) = (⨅ i, g i) + (c : EReal) := by
  refine le_antisymm ?_ (le_iInf fun i ↦ add_le_add (iInf_le g i) le_rfl)
  have h : (⨅ i, (g i + (c : EReal))) - (c : EReal) ≤ ⨅ i, g i := by
    refine le_iInf fun i ↦ ?_
    rw [ereal_sub_coe]
    calc
      (⨅ j, (g j + (c : EReal))) + ((-c : ℝ) : EReal)
          ≤ (g i + (c : EReal)) + ((-c : ℝ) : EReal) := add_le_add (iInf_le _ i) le_rfl
      _ = g i + (((c + (-c) : ℝ) : EReal)) := (ereal_add_coe_assoc (g i) c (-c)).symm
      _ = g i := by simp
  calc
    (⨅ i, (g i + (c : EReal)))
        = (⨅ i, (g i + (c : EReal))) + (((-c + c : ℝ) : EReal)) := by simp
    _ = ((⨅ i, (g i + (c : EReal))) - (c : EReal)) + (c : EReal) := by
        rw [ereal_add_coe_assoc, ← ereal_sub_coe]
    _ ≤ (⨅ i, g i) + (c : EReal) := add_le_add h le_rfl

private lemma ereal_iSup_add_coe {ι : Sort*} (g : ι → EReal) (c : ℝ) :
    (⨆ i, (g i + (c : EReal))) = (⨆ i, g i) + (c : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [ereal_bot_add_of_ne_top (EReal.coe_ne_top c)]
  · have h := ereal_iInf_add_coe (fun i ↦ -g i) (-c)
    have h1 : (fun i ↦ -g i + ((-c : ℝ) : EReal)) = fun i ↦ -(g i + (c : EReal)) := by
      funext i
      rw [ereal_neg_add_coe, ereal_sub_coe]
    rw [h1, ereal_iInf_neg, ereal_iInf_neg] at h
    have h2 : -⨆ i, (g i + (c : EReal)) = -((⨆ i, g i) + (c : EReal)) := by
      rw [h, ereal_neg_add_coe, ereal_sub_coe]
    exact neg_injective h2

private lemma ereal_sub_eq_coe_sub {a b : EReal} (ha_bot : a ≠ ⊥) (ha_top : a ≠ ⊤)
    (hb_bot : b ≠ ⊥) (hb_top : b ≠ ⊤) :
    a - b = ((a.toReal - b.toReal : ℝ) : EReal) := by
  lift a to ℝ using ⟨ha_top, ha_bot⟩
  lift b to ℝ using ⟨hb_top, hb_bot⟩
  simp [EReal.coe_sub]

private lemma upperSemicontinuous_iff_lowerSemicontinuous_neg {X : Type*} [TopologicalSpace X]
    {g : X → EReal} :
    UpperSemicontinuous g ↔ LowerSemicontinuous (-g) := by
  constructor
  · intro hg x y hy
    have hy' : g x < -y := by
      have := EReal.neg_lt_neg_iff.mpr hy
      simpa using this
    filter_upwards [hg x (-y) hy'] with z hz
    have := EReal.neg_lt_neg_iff.mpr hz
    simpa using this
  · intro hg x y hy
    have hy' : -y < (-g) x := by
      simpa using EReal.neg_lt_neg_iff.mpr hy
    filter_upwards [hg x (-y) hy'] with z hz
    have := EReal.neg_lt_neg_iff.mpr hz
    simpa using this

private lemma upperSemicontinuous_iInf {X Y : Type*} [TopologicalSpace X]
    {f : X → Y → EReal} (hf : ∀ y : Y, UpperSemicontinuous (fun x ↦ f x y)) :
    UpperSemicontinuous (fun x ↦ ⨅ y : Y, f x y) := by
  rw [upperSemicontinuous_iff_lowerSemicontinuous_neg]
  have hneg : (-(fun x ↦ ⨅ y : Y, f x y)) = fun x ↦ ⨆ y : Y, (-f x y) := by
    funext x
    exact (ereal_iSup_neg (f x)).symm
  rw [hneg]
  exact lowerSemicontinuous_iSup fun y ↦ upperSemicontinuous_iff_lowerSemicontinuous_neg.mp (hf y)

private lemma lowerSemicontinuous_add_coe_continuous {X : Type*} [TopologicalSpace X]
    {g : X → EReal} {φ : X → ℝ} (hg : LowerSemicontinuous g) (hφ : Continuous φ) :
    LowerSemicontinuous (fun x ↦ g x + (φ x : EReal)) := by
  intro x y hy
  change y < g x + (φ x : EReal) at hy
  cases hgx : g x with
  | bot =>
    rw [hgx, ereal_bot_add_of_ne_top (EReal.coe_ne_top _)] at hy
    exact absurd hy not_lt_bot
  | top =>
    cases y with
    | bot =>
      have hgt : (((1 - φ x : ℝ) : EReal)) < g x := by rw [hgx]; exact EReal.coe_lt_top _
      filter_upwards [hg x (((1 - φ x : ℝ) : EReal)) hgt] with z hgz
      change (⊥ : EReal) < g z + (φ z : EReal)
      cases hgz_val : g z with
      | bot =>
        change (((1 - φ x : ℝ) : EReal)) < g z at hgz
        rw [hgz_val] at hgz
        exact absurd hgz not_lt_bot
      | coe _ => rw [← EReal.coe_add]; exact EReal.bot_lt_coe _
      | top => rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact bot_lt_top
    | top => exact absurd hy not_top_lt
    | coe ry =>
      have hgt : (((ry - φ x + 1 : ℝ) : EReal)) < g x := by rw [hgx]; exact EReal.coe_lt_top _
      have hg_ev := hg x (((ry - φ x + 1 : ℝ) : EReal)) hgt
      have hφ_ev : ∀ᶠ z in 𝓝 x, φ x - 1 / 2 < φ z :=
        hφ.continuousAt (Ioi_mem_nhds (by linarith))
      filter_upwards [hg_ev, hφ_ev] with z hgz hφz
      change (((ry - φ x + 1 : ℝ) : EReal)) < g z at hgz
      change (ry : EReal) < g z + (φ z : EReal)
      cases hgz_val : g z with
      | bot => rw [hgz_val] at hgz; exact absurd hgz not_lt_bot
      | top =>
        rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact EReal.coe_lt_top _
      | coe rz =>
        rw [hgz_val, EReal.coe_lt_coe_iff] at hgz
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith
  | coe rx =>
    cases y with
    | bot =>
      have hgt : (((rx - 1 : ℝ) : EReal)) < g x := by rw [hgx, EReal.coe_lt_coe_iff]; linarith
      filter_upwards [hg x (((rx - 1 : ℝ) : EReal)) hgt] with z hgz
      change (((rx - 1 : ℝ) : EReal)) < g z at hgz
      change (⊥ : EReal) < g z + (φ z : EReal)
      cases hgz_val : g z with
      | bot => rw [hgz_val] at hgz; exact absurd hgz not_lt_bot
      | coe _ => rw [← EReal.coe_add]; exact EReal.bot_lt_coe _
      | top => rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact bot_lt_top
    | top => exact absurd hy not_top_lt
    | coe ry =>
      rw [hgx, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
      let η : ℝ := (rx + φ x - ry) / 2
      have hgt : (((rx - η : ℝ) : EReal)) < g x := by
        rw [hgx, EReal.coe_lt_coe_iff]; dsimp [η]; linarith
      have hg_ev := hg x (((rx - η : ℝ) : EReal)) hgt
      have hφ_ev : ∀ᶠ z in 𝓝 x, φ x - η < φ z :=
        hφ.continuousAt (Ioi_mem_nhds (by dsimp [η]; linarith))
      filter_upwards [hg_ev, hφ_ev] with z hgz hφz
      change (((rx - η : ℝ) : EReal)) < g z at hgz
      change (ry : EReal) < g z + (φ z : EReal)
      cases hgz_val : g z with
      | bot => rw [hgz_val] at hgz; exact absurd hgz not_lt_bot
      | top =>
        rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact EReal.coe_lt_top _
      | coe rz =>
        rw [hgz_val, EReal.coe_lt_coe_iff] at hgz
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
        dsimp [η] at hgz hφz
        linarith

/-! ### Value functions, duality gap, solutions, and saddle points -/

section MinimaxDefs

variable {X Y : Type*}

/-- The marginal infimum function $v_f(x) := \inf_{y \in Y} f(x, y)$ of $f : X \times Y \to
[-\infty, +\infty]$. -/
noncomputable def supInfMarginal (f : X × Y → EReal) (x : X) : EReal :=
  ⨅ y : Y, f (x, y)

theorem supInfMarginal_def (f : X × Y → EReal) (x : X) :
    supInfMarginal f x = ⨅ y : Y, f (x, y) := by rfl

/-- The optimal value $V_f := \sup_{x \in X} v_f(x) = \sup_{x \in X} \inf_{y \in Y} f(x, y)$ of
the supinf problem for $f$. -/
noncomputable def supInfVal (f : X × Y → EReal) : EReal :=
  ⨆ x : X, supInfMarginal f x

theorem supInfVal_def (f : X × Y → EReal) :
    supInfVal f = ⨆ x : X, supInfMarginal f x := by rfl

/-- The marginal supremum function $w_f(y) := \sup_{x \in X} f(x, y)$ of $f : X \times Y \to
[-\infty, +\infty]$. -/
noncomputable def infSupMarginal (f : X × Y → EReal) (y : Y) : EReal :=
  ⨆ x : X, f (x, y)

theorem infSupMarginal_def (f : X × Y → EReal) (y : Y) :
    infSupMarginal f y = ⨆ x : X, f (x, y) := by rfl

/-- The optimal value $W_f := \inf_{y \in Y} w_f(y) = \inf_{y \in Y} \sup_{x \in X} f(x, y)$ of
the infsup problem for $f$. -/
noncomputable def infSupVal (f : X × Y → EReal) : EReal :=
  ⨅ y : Y, infSupMarginal f y

theorem infSupVal_def (f : X × Y → EReal) :
    infSupVal f = ⨅ y : Y, infSupMarginal f y := by rfl

/-- The minimax duality gap $\Delta_f := W_f - V_f$ of $f : X \times Y \to [-\infty, +\infty]$. -/
noncomputable def dualityGap (f : X × Y → EReal) : EReal :=
  infSupVal f - supInfVal f

theorem dualityGap_def (f : X × Y → EReal) :
    dualityGap f = infSupVal f - supInfVal f := by rfl

/-- Weak minimax inequality: $\sup_{x \in X} \inf_{y \in Y} f(x, y) \le
\inf_{y \in Y} \sup_{x \in X} f(x, y)$ for every $f : X \times Y \to [-\infty, +\infty]$. -/
theorem supInfVal_le_infSupVal (f : X × Y → EReal) :
    supInfVal f ≤ infSupVal f :=
  iSup_le fun x ↦ le_iInf fun y ↦
    (iInf_le (fun y' ↦ f (x, y')) y).trans (le_iSup (fun x' ↦ f (x', y)) x)

/-- The minimax duality gap $\Delta_f = W_f - V_f$ is nonnegative whenever the indeterminate
$\pm\infty - (\pm\infty)$ cases ($V_f = W_f = \bot$ or $V_f = W_f = \top$) are excluded; in
particular whenever $V_f \ne \bot$ and $V_f \ne \top$ (or $W_f \ne \bot$ and $W_f \ne \top$). -/
theorem dualityGap_nonneg {f : X × Y → EReal}
    (hbot : supInfVal f ≠ ⊥ ∨ infSupVal f ≠ ⊥) (htop : supInfVal f ≠ ⊤ ∨ infSupVal f ≠ ⊤) :
    0 ≤ dualityGap f := by
  have hle : supInfVal f ≤ infSupVal f := supInfVal_le_infSupVal f
  rw [dualityGap_def]
  cases hW : infSupVal f with
  | bot =>
    cases hV : supInfVal f with
    | bot => simp [hW, hV] at hbot
    | coe _ => rw [hW, hV] at hle; exact absurd hle (by simp)
    | top => rw [hW, hV] at hle; exact absurd hle (by simp)
  | coe rW =>
    cases hV : supInfVal f with
    | bot =>
      change (0 : EReal) ≤ (rW : EReal) + ⊤
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot rW)]
      exact le_top
    | coe rV =>
      rw [hW, hV, EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      linarith
    | top => rw [hW, hV] at hle; exact absurd hle (by simp)
  | top =>
    cases hV : supInfVal f with
    | bot => exact le_top
    | coe rV =>
      change (0 : EReal) ≤ ⊤ + ((-rV : ℝ) : EReal)
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    | top => simp [hW, hV] at htop

/-- A point $(x_0, y_0) \in X \times Y$ is a solution to the supinf problem for $f$ if
$f(x_0, y_0) = v_f(x_0) = V_f$. -/
def IsSupInfSol (f : X × Y → EReal) (p : X × Y) : Prop :=
  f p = supInfMarginal f p.1 ∧ supInfMarginal f p.1 = supInfVal f

theorem isSupInfSol_def (f : X × Y → EReal) (p : X × Y) :
    IsSupInfSol f p = (f p = supInfMarginal f p.1 ∧ supInfMarginal f p.1 = supInfVal f) := by rfl

@[grind =] theorem isSupInfSol_iff {f : X × Y → EReal} {p : X × Y} :
    IsSupInfSol f p ↔ f p = supInfMarginal f p.1 ∧ supInfMarginal f p.1 = supInfVal f := by rfl

/-- A point $(x_0, y_0) \in X \times Y$ is a solution to the infsup problem for $f$ if
$f(x_0, y_0) = w_f(y_0) = W_f$. -/
def IsInfSupSol (f : X × Y → EReal) (p : X × Y) : Prop :=
  f p = infSupMarginal f p.2 ∧ infSupMarginal f p.2 = infSupVal f

theorem isInfSupSol_def (f : X × Y → EReal) (p : X × Y) :
    IsInfSupSol f p = (f p = infSupMarginal f p.2 ∧ infSupMarginal f p.2 = infSupVal f) := by rfl

@[grind =] theorem isInfSupSol_iff {f : X × Y → EReal} {p : X × Y} :
    IsInfSupSol f p ↔ f p = infSupMarginal f p.2 ∧ infSupMarginal f p.2 = infSupVal f := by rfl

/-- A point $(x_0, y_0) \in X \times Y$ is a saddle point of $f$ on $X \times Y$ if
$f(x, y_0) \le f(x_0, y_0) \le f(x_0, y)$ for all $x \in X$ and $y \in Y$. -/
def IsSaddlePoint (f : X × Y → EReal) (p : X × Y) : Prop :=
  (∀ x : X, f (x, p.2) ≤ f p) ∧ (∀ y : Y, f p ≤ f (p.1, y))

theorem isSaddlePoint_def (f : X × Y → EReal) (p : X × Y) :
    IsSaddlePoint f p = ((∀ x : X, f (x, p.2) ≤ f p) ∧ (∀ y : Y, f p ≤ f (p.1, y))) := by rfl

@[grind =] theorem isSaddlePoint_iff {f : X × Y → EReal} {p : X × Y} :
    IsSaddlePoint f p ↔ (∀ x : X, f (x, p.2) ≤ f p) ∧ (∀ y : Y, f p ≤ f (p.1, y)) := by rfl

/-- Characterization of saddle points via the minimax value chain: $(x_0, y_0)$ is a saddle point
of $f$ if and only if $V_f = v_f(x_0) = f(x_0, y_0) = w_f(y_0) = W_f$. -/
theorem isSaddlePoint_iff_eq_chain {f : X × Y → EReal} {p : X × Y} :
    IsSaddlePoint f p ↔
      supInfVal f = supInfMarginal f p.1 ∧
      supInfMarginal f p.1 = f p ∧
      f p = infSupMarginal f p.2 ∧
      infSupMarginal f p.2 = infSupVal f := by
  constructor
  · rintro ⟨hmax, hmin⟩
    have hv : supInfMarginal f p.1 = f p :=
      le_antisymm (iInf_le (fun y ↦ f (p.1, y)) p.2) (le_iInf hmin)
    have hw : infSupMarginal f p.2 = f p :=
      le_antisymm (iSup_le hmax) (le_iSup (fun x ↦ f (x, p.2)) p.1)
    have hVle : supInfVal f ≤ infSupVal f := supInfVal_le_infSupVal f
    have hv_le_V : supInfMarginal f p.1 ≤ supInfVal f := le_iSup (supInfMarginal f) p.1
    have hW_le_w : infSupVal f ≤ infSupMarginal f p.2 := iInf_le (infSupMarginal f) p.2
    have hV : supInfVal f = supInfMarginal f p.1 :=
      le_antisymm (hVle.trans (hW_le_w.trans (hw.trans hv.symm).le)) hv_le_V
    have hW : infSupMarginal f p.2 = infSupVal f :=
      le_antisymm ((hw.trans hv.symm).le.trans (hv_le_V.trans hVle)) hW_le_w
    exact ⟨hV, hv, hw.symm, hW⟩
  · rintro ⟨_, hv, hw, _⟩
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · exact (le_iSup (fun x' ↦ f (x', p.2)) x).trans hw.symm.le
    · exact hv.symm.le.trans (iInf_le (fun y' ↦ f (p.1, y')) y)

/-- Every saddle point of $f$ is a solution to the supinf problem for $f$. -/
theorem IsSaddlePoint.isSupInfSol {f : X × Y → EReal} {p : X × Y} (h : IsSaddlePoint f p) :
    IsSupInfSol f p := by
  obtain ⟨hV, hv, _, _⟩ := isSaddlePoint_iff_eq_chain.mp h
  exact ⟨hv.symm, hV.symm⟩

/-- Every saddle point of $f$ is a solution to the infsup problem for $f$. -/
theorem IsSaddlePoint.isInfSupSol {f : X × Y → EReal} {p : X × Y} (h : IsSaddlePoint f p) :
    IsInfSupSol f p := by
  obtain ⟨_, _, hw, hW⟩ := isSaddlePoint_iff_eq_chain.mp h
  exact ⟨hw, hW⟩

/-- At a saddle point $(x_0, y_0)$ of $f$, the supinf optimal value equals $f(x_0, y_0)$. -/
theorem IsSaddlePoint.supInfVal_eq_apply {f : X × Y → EReal} {p : X × Y}
    (h : IsSaddlePoint f p) :
    supInfVal f = f p := by
  obtain ⟨hV, hv, _, _⟩ := isSaddlePoint_iff_eq_chain.mp h
  exact hV.trans hv

/-- At a saddle point $(x_0, y_0)$ of $f$, the infsup optimal value equals $f(x_0, y_0)$. -/
theorem IsSaddlePoint.infSupVal_eq_apply {f : X × Y → EReal} {p : X × Y}
    (h : IsSaddlePoint f p) :
    infSupVal f = f p := by
  obtain ⟨_, _, hw, hW⟩ := isSaddlePoint_iff_eq_chain.mp h
  exact (hw.trans hW).symm

/-- At a saddle point $(x_0, y_0)$ of $f$, the optimal values of the supinf and infsup problems
coincide with $f(x_0, y_0)$. -/
theorem IsSaddlePoint.supInfVal_eq_infSupVal {f : X × Y → EReal} {p : X × Y}
    (h : IsSaddlePoint f p) :
    supInfVal f = infSupVal f :=
  h.supInfVal_eq_apply.trans h.infSupVal_eq_apply.symm

/-- At a finitely valued saddle point $(x_0, y_0) \in \mathrm{dom}\,f$, the duality gap vanishes
($\Delta_f = 0$). -/
theorem IsSaddlePoint.dualityGap_eq_zero {f : X × Y → EReal} {p : X × Y}
    (h : IsSaddlePoint f p) (hfin : p ∈ finiteDom f) :
    dualityGap f = 0 := by
  rw [dualityGap_def, h.infSupVal_eq_apply, h.supInfVal_eq_apply]
  exact EReal.sub_self hfin.2 hfin.1

/-- For a function $f : X \times Y \to [-\infty, +\infty]$ with $\Delta_f = 0$ and
$\varepsilon > 0$, a point $(x_0, y_0) \in X \times Y$ is an $\varepsilon$-saddle point of $f$ if
$v_f(x_0) > V_f - \varepsilon / 3$ and $w_f(y_0) < W_f + \varepsilon / 3$. -/
def IsEpsSaddlePoint (f : X × Y → EReal) (ε : ℝ) (p : X × Y) : Prop :=
  dualityGap f = 0 ∧ 0 < ε ∧
    supInfVal f - ((ε / 3 : ℝ) : EReal) < supInfMarginal f p.1 ∧
    infSupMarginal f p.2 < infSupVal f + ((ε / 3 : ℝ) : EReal)

theorem isEpsSaddlePoint_def (f : X × Y → EReal) (ε : ℝ) (p : X × Y) :
    IsEpsSaddlePoint f ε p =
      (dualityGap f = 0 ∧ 0 < ε ∧
        supInfVal f - ((ε / 3 : ℝ) : EReal) < supInfMarginal f p.1 ∧
        infSupMarginal f p.2 < infSupVal f + ((ε / 3 : ℝ) : EReal)) := by rfl

@[grind =] theorem isEpsSaddlePoint_iff {f : X × Y → EReal} {ε : ℝ} {p : X × Y} :
    IsEpsSaddlePoint f ε p ↔
      dualityGap f = 0 ∧ 0 < ε ∧
        supInfVal f - ((ε / 3 : ℝ) : EReal) < supInfMarginal f p.1 ∧
        infSupMarginal f p.2 < infSupVal f + ((ε / 3 : ℝ) : EReal) := by rfl

/-- Negating and flipping a bivariate function exchanges `supInfMarginal` and `infSupMarginal`. -/
@[simp] theorem supInfMarginal_neg_swap (f : X × Y → EReal) (y : Y) :
    supInfMarginal (fun q : Y × X ↦ -f (q.2, q.1)) y = -infSupMarginal f y :=
  ereal_iInf_neg (fun x ↦ f (x, y))

/-- Negating and flipping a bivariate function exchanges `infSupMarginal` and `supInfMarginal`. -/
@[simp] theorem infSupMarginal_neg_swap (f : X × Y → EReal) (x : X) :
    infSupMarginal (fun q : Y × X ↦ -f (q.2, q.1)) x = -supInfMarginal f x :=
  ereal_iSup_neg (fun y ↦ f (x, y))

/-- Negating and flipping exchanges `supInfVal` and `infSupVal`. -/
@[simp] theorem supInfVal_neg_swap (f : X × Y → EReal) :
    supInfVal (fun q : Y × X ↦ -f (q.2, q.1)) = -infSupVal f := by
  rw [supInfVal_def]
  simp_rw [supInfMarginal_neg_swap]
  exact ereal_iSup_neg (infSupMarginal f)

/-- Negating and flipping exchanges `infSupVal` and `supInfVal`. -/
@[simp] theorem infSupVal_neg_swap (f : X × Y → EReal) :
    infSupVal (fun q : Y × X ↦ -f (q.2, q.1)) = -supInfVal f := by
  rw [infSupVal_def]
  simp_rw [infSupMarginal_neg_swap]
  exact ereal_iInf_neg (supInfMarginal f)

/-- Negating and flipping exchanges `IsSupInfSol` and `IsInfSupSol`. -/
@[simp] theorem isSupInfSol_neg_swap_iff {f : X × Y → EReal} {x : X} {y : Y} :
    IsSupInfSol (fun q : Y × X ↦ -f (q.2, q.1)) (y, x) ↔ IsInfSupSol f (x, y) := by
  rw [isSupInfSol_iff, isInfSupSol_iff, supInfMarginal_neg_swap, supInfVal_neg_swap]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨neg_injective h1, neg_injective h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨congrArg Neg.neg h1, congrArg Neg.neg h2⟩⟩

end MinimaxDefs

/-! ### Standing assumptions `(A1)`–`(A4)` and finiteness of the duality gap -/

section Assumptions

variable {X Y : Type*}

/-- Assumption `(A1)`: for every $y \in Y$, the slice $x \mapsto f(x, y)$ is upper
semicontinuous on $X$. -/
def IsSliceUpperSemicontinuous [TopologicalSpace X] (f : X × Y → EReal) : Prop :=
  ∀ y : Y, UpperSemicontinuous (fun x : X ↦ f (x, y))

theorem isSliceUpperSemicontinuous_def [TopologicalSpace X] (f : X × Y → EReal) :
    IsSliceUpperSemicontinuous f = ∀ y : Y, UpperSemicontinuous (fun x : X ↦ f (x, y)) := by rfl

@[grind =] theorem isSliceUpperSemicontinuous_iff [TopologicalSpace X] {f : X × Y → EReal} :
    IsSliceUpperSemicontinuous f ↔ ∀ y : Y, UpperSemicontinuous (fun x : X ↦ f (x, y)) := by rfl

/-- Assumption `(A2)`: the marginal $v_f(x) = \inf_{y \in Y} f(x, y)$ is real-bounded above on $X$
and finitely proper (hence takes values in $\mathbb{R} \cup \{-\infty\}$). -/
def IsSupInfMarginalBoundedProper (f : X × Y → EReal) : Prop :=
  IsRealBoundedAbove (supInfMarginal f) ∧ IsFiniteProper (supInfMarginal f)

theorem isSupInfMarginalBoundedProper_def (f : X × Y → EReal) :
    IsSupInfMarginalBoundedProper f =
      (IsRealBoundedAbove (supInfMarginal f) ∧ IsFiniteProper (supInfMarginal f)) := by rfl

@[grind =] theorem isSupInfMarginalBoundedProper_iff {f : X × Y → EReal} :
    IsSupInfMarginalBoundedProper f ↔
      IsRealBoundedAbove (supInfMarginal f) ∧ IsFiniteProper (supInfMarginal f) := by rfl

/-- Assumption `(A3)`: for every $x \in X$, the slice $y \mapsto f(x, y)$ is lower
semicontinuous on $Y$. -/
def IsSliceLowerSemicontinuous [TopologicalSpace Y] (f : X × Y → EReal) : Prop :=
  ∀ x : X, LowerSemicontinuous (fun y : Y ↦ f (x, y))

theorem isSliceLowerSemicontinuous_def [TopologicalSpace Y] (f : X × Y → EReal) :
    IsSliceLowerSemicontinuous f = ∀ x : X, LowerSemicontinuous (fun y : Y ↦ f (x, y)) := by rfl

@[grind =] theorem isSliceLowerSemicontinuous_iff [TopologicalSpace Y] {f : X × Y → EReal} :
    IsSliceLowerSemicontinuous f ↔ ∀ x : X, LowerSemicontinuous (fun y : Y ↦ f (x, y)) := by rfl

/-- Assumption `(A4)`: the marginal $w_f(y) = \sup_{x \in X} f(x, y)$ is real-bounded below on $Y$
and finitely proper (hence takes values in $\mathbb{R} \cup \{+\infty\}$). -/
def IsInfSupMarginalBoundedProper (f : X × Y → EReal) : Prop :=
  IsRealBoundedBelow (infSupMarginal f) ∧ IsFiniteProper (infSupMarginal f)

theorem isInfSupMarginalBoundedProper_def (f : X × Y → EReal) :
    IsInfSupMarginalBoundedProper f =
      (IsRealBoundedBelow (infSupMarginal f) ∧ IsFiniteProper (infSupMarginal f)) := by rfl

@[grind =] theorem isInfSupMarginalBoundedProper_iff {f : X × Y → EReal} :
    IsInfSupMarginalBoundedProper f ↔
      IsRealBoundedBelow (infSupMarginal f) ∧ IsFiniteProper (infSupMarginal f) := by rfl

/-- Under `(A1)`, the marginal function $v_f$ is upper semicontinuous on $X$. -/
theorem IsSliceUpperSemicontinuous.upperSemicontinuous_supInfMarginal [TopologicalSpace X]
    {f : X × Y → EReal} (h1 : IsSliceUpperSemicontinuous f) :
    UpperSemicontinuous (supInfMarginal f) :=
  upperSemicontinuous_iInf fun y ↦ h1 y

/-- Under `(A3)`, the marginal function $w_f$ is lower semicontinuous on $Y$. -/
theorem IsSliceLowerSemicontinuous.lowerSemicontinuous_infSupMarginal [TopologicalSpace Y]
    {f : X × Y → EReal} (h3 : IsSliceLowerSemicontinuous f) :
    LowerSemicontinuous (infSupMarginal f) :=
  lowerSemicontinuous_iSup fun x ↦ h3 x

/-- Under `(A2)`, $V_f$ is finite (`≠ ⊥` and `≠ ⊤`). -/
theorem IsSupInfMarginalBoundedProper.supInfVal_finite {f : X × Y → EReal}
    (h2 : IsSupInfMarginalBoundedProper f) :
    supInfVal f ≠ ⊥ ∧ supInfVal f ≠ ⊤ :=
  ⟨h2.2.iSup_ne_bot, h2.1.iSup_ne_top⟩

/-- Under `(A4)`, $W_f$ is finite (`≠ ⊥` and `≠ ⊤`). -/
theorem IsInfSupMarginalBoundedProper.infSupVal_finite {f : X × Y → EReal}
    (h4 : IsInfSupMarginalBoundedProper f) :
    infSupVal f ≠ ⊥ ∧ infSupVal f ≠ ⊤ :=
  ⟨h4.1.iInf_ne_bot, h4.2.iInf_ne_top⟩

/-- Under `(A2)`, the coercion of `(supInfVal f).toReal` equals `supInfVal f`. -/
theorem IsSupInfMarginalBoundedProper.coe_toReal_supInfVal {f : X × Y → EReal}
    (h2 : IsSupInfMarginalBoundedProper f) :
    ((supInfVal f).toReal : EReal) = supInfVal f :=
  coe_toReal_iSup h2.2 h2.1

/-- Under `(A4)`, the coercion of `(infSupVal f).toReal` equals `infSupVal f`. -/
theorem IsInfSupMarginalBoundedProper.coe_toReal_infSupVal {f : X × Y → EReal}
    (h4 : IsInfSupMarginalBoundedProper f) :
    ((infSupVal f).toReal : EReal) = infSupVal f :=
  coe_toReal_iInf h4.2 h4.1

/-- Under `(A2)` and `(A4)`, the minimax duality gap $\Delta_f = W_f - V_f$ is finite (`≠ ⊥` and
`≠ ⊤`) and equals `((infSupVal f).toReal - (supInfVal f).toReal : EReal)`. -/
theorem dualityGap_finite_of_boundedProper {f : X × Y → EReal}
    (h2 : IsSupInfMarginalBoundedProper f) (h4 : IsInfSupMarginalBoundedProper f) :
    dualityGap f ≠ ⊥ ∧ dualityGap f ≠ ⊤ ∧
      dualityGap f = (((infSupVal f).toReal - (supInfVal f).toReal : ℝ) : EReal) := by
  have hEq : dualityGap f = (((infSupVal f).toReal - (supInfVal f).toReal : ℝ) : EReal) := by
    rw [dualityGap_def]
    exact ereal_sub_eq_coe_sub h4.infSupVal_finite.1 h4.infSupVal_finite.2
      h2.supInfVal_finite.1 h2.supInfVal_finite.2
  refine ⟨?_, ?_, hEq⟩ <;> rw [hEq]
  · exact EReal.coe_ne_bot _
  · exact EReal.coe_ne_top _

/-- Under `(A2)` and `(A4)`, coercing `(dualityGap f).toReal` recovers `dualityGap f`. -/
theorem coe_toReal_dualityGap_of_boundedProper {f : X × Y → EReal}
    (h2 : IsSupInfMarginalBoundedProper f) (h4 : IsInfSupMarginalBoundedProper f) :
    ((dualityGap f).toReal : EReal) = dualityGap f :=
  EReal.coe_toReal (dualityGap_finite_of_boundedProper h2 h4).2.1
    (dualityGap_finite_of_boundedProper h2 h4).1

/-- Under `(A2)` and `(A4)`, the minimax duality gap $\Delta_f$ is nonnegative. -/
theorem dualityGap_nonneg_of_boundedProper {f : X × Y → EReal}
    (h2 : IsSupInfMarginalBoundedProper f) (h4 : IsInfSupMarginalBoundedProper f) :
    0 ≤ dualityGap f :=
  dualityGap_nonneg (.inl h2.supInfVal_finite.1) (.inr h4.infSupVal_finite.2)

/-- Under `(A2)` and `(A4)`, `(dualityGap f).toReal` is nonnegative. -/
theorem toReal_dualityGap_nonneg_of_boundedProper {f : X × Y → EReal}
    (h2 : IsSupInfMarginalBoundedProper f) (h4 : IsInfSupMarginalBoundedProper f) :
    0 ≤ (dualityGap f).toReal := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_zero, coe_toReal_dualityGap_of_boundedProper h2 h4]
  exact dualityGap_nonneg_of_boundedProper h2 h4

/-- Under `(A2)` and `(A4)`, every saddle point $(x_0, y_0)$ of $f$ belongs to `finiteDom f`. -/
theorem IsSaddlePoint.mem_finiteDom_of_boundedProper {f : X × Y → EReal} {p : X × Y}
    (h : IsSaddlePoint f p) (h2 : IsSupInfMarginalBoundedProper f)
    (h4 : IsInfSupMarginalBoundedProper f) :
    p ∈ finiteDom f := by
  obtain ⟨hV, hv, hw, hW⟩ := isSaddlePoint_iff_eq_chain.mp h
  exact ⟨by rw [← hv, ← hV]; exact h2.supInfVal_finite.1,
    by rw [hw, hW]; exact h4.infSupVal_finite.2⟩

/-- Negating and flipping maps `(A3)` to `(A1)`. -/
theorem IsSliceLowerSemicontinuous.neg_swap [TopologicalSpace Y] {f : X × Y → EReal}
    (h3 : IsSliceLowerSemicontinuous f) :
    IsSliceUpperSemicontinuous (fun q : Y × X ↦ -f (q.2, q.1)) := by
  intro x
  rw [upperSemicontinuous_iff_lowerSemicontinuous_neg]
  have hEq : (-(fun y : Y ↦ -f (x, y))) = fun y : Y ↦ f (x, y) := funext fun _ ↦ neg_neg _
  rw [hEq]
  exact h3 x

/-- Negating and flipping maps `(A4)` to `(A2)`. -/
theorem IsInfSupMarginalBoundedProper.neg_swap {f : X × Y → EReal}
    (h4 : IsInfSupMarginalBoundedProper f) :
    IsSupInfMarginalBoundedProper (fun q : Y × X ↦ -f (q.2, q.1)) := by
  refine ⟨?_, ?_⟩
  · have hEq : supInfMarginal (fun q : Y × X ↦ -f (q.2, q.1)) = -infSupMarginal f :=
      funext (supInfMarginal_neg_swap f)
    rw [hEq, isRealBoundedAbove_neg_iff]
    exact h4.1
  · have hEq : supInfMarginal (fun q : Y × X ↦ -f (q.2, q.1)) = -infSupMarginal f :=
      funext (supInfMarginal_neg_swap f)
    rw [hEq, isFiniteProper_neg]
    exact h4.2

/-- Adding a joint bounded continuous perturbation $z \in C_b(X \times Y)$ preserves `(A1)`. -/
theorem isSliceUpperSemicontinuous_add_joint [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → EReal} (h1 : IsSliceUpperSemicontinuous f) (z : (X × Y) →ᵇ ℝ) :
    IsSliceUpperSemicontinuous (fun p : X × Y ↦ f p + (z p : EReal)) := by
  intro y
  rw [upperSemicontinuous_iff_lowerSemicontinuous_neg]
  have hEq : (-(fun x : X ↦ f (x, y) + (z (x, y) : EReal))) =
      fun x : X ↦ (-f (x, y)) + ((-z (x, y) : ℝ) : EReal) := by
    funext x
    change -(f (x, y) + (z (x, y) : EReal)) = (-f (x, y)) + ((-z (x, y) : ℝ) : EReal)
    rw [ereal_neg_add_coe, ereal_sub_coe]
  rw [hEq]
  have hz_cont : Continuous (fun x : X ↦ -z (x, y)) :=
    (z.continuous.comp (Continuous.prodMk_left y)).neg
  exact lowerSemicontinuous_add_coe_continuous
    (upperSemicontinuous_iff_lowerSemicontinuous_neg.mp (h1 y)) hz_cont

/-- Adding a joint bounded continuous perturbation $z \in C_b(X \times Y)$ preserves `(A3)`. -/
theorem isSliceLowerSemicontinuous_add_joint [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → EReal} (h3 : IsSliceLowerSemicontinuous f) (z : (X × Y) →ᵇ ℝ) :
    IsSliceLowerSemicontinuous (fun p : X × Y ↦ f p + (z p : EReal)) := by
  intro x
  have hz_cont : Continuous (fun y : Y ↦ z (x, y)) :=
    z.continuous.comp (Continuous.prodMk_right x)
  exact lowerSemicontinuous_add_coe_continuous (h3 x) hz_cont

/-- Marginal infimum of $f(x, y) + z(x, y)$ is bounded within $\pm \|z\|$ of $v_f(x)$. -/
theorem supInfMarginal_add_joint_bounds [TopologicalSpace X] [TopologicalSpace Y]
    (f : X × Y → EReal) (z : (X × Y) →ᵇ ℝ) (x : X) :
    supInfMarginal f x + ((-‖z‖ : ℝ) : EReal) ≤
        supInfMarginal (fun p : X × Y ↦ f p + (z p : EReal)) x ∧
      supInfMarginal (fun p : X × Y ↦ f p + (z p : EReal)) x ≤
        supInfMarginal f x + (‖z‖ : EReal) := by
  have hz_le : ∀ p : X × Y, -‖z‖ ≤ z p ∧ z p ≤ ‖z‖ := fun p ↦
    abs_le.mp (BoundedContinuousFunction.norm_coe_le_norm z p)
  constructor
  · refine le_iInf fun y ↦ ?_
    exact add_le_add (iInf_le (fun y' ↦ f (x, y')) y)
      (EReal.coe_le_coe_iff.mpr (hz_le (x, y)).1)
  · rcases isEmpty_or_nonempty Y with hY | hY
    · simp [supInfMarginal]
    · rw [supInfMarginal_def (f := f), ← ereal_iInf_add_coe (fun y ↦ f (x, y)) ‖z‖]
      refine le_iInf fun y ↦ (iInf_le _ y).trans ?_
      exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (hz_le (x, y)).2)

/-- Marginal supremum of $f(x, y) + z(x, y)$ is bounded within $\pm \|z\|$ of $w_f(y)$. -/
theorem infSupMarginal_add_joint_bounds [TopologicalSpace X] [TopologicalSpace Y]
    (f : X × Y → EReal) (z : (X × Y) →ᵇ ℝ) (y : Y) :
    infSupMarginal f y + ((-‖z‖ : ℝ) : EReal) ≤
        infSupMarginal (fun p : X × Y ↦ f p + (z p : EReal)) y ∧
      infSupMarginal (fun p : X × Y ↦ f p + (z p : EReal)) y ≤
        infSupMarginal f y + (‖z‖ : EReal) := by
  have hz_le : ∀ p : X × Y, -‖z‖ ≤ z p ∧ z p ≤ ‖z‖ := fun p ↦
    abs_le.mp (BoundedContinuousFunction.norm_coe_le_norm z p)
  constructor
  · rcases isEmpty_or_nonempty X with hX | hX
    · simp [infSupMarginal]
    · rw [infSupMarginal_def (f := f), ← ereal_iSup_add_coe (fun x ↦ f (x, y)) (-‖z‖)]
      refine iSup_le fun x ↦ le_trans ?_ (le_iSup _ x)
      exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (hz_le (x, y)).1)
  · refine iSup_le fun x ↦ ?_
    exact add_le_add (le_iSup (fun x' ↦ f (x', y)) x)
      (EReal.coe_le_coe_iff.mpr (hz_le (x, y)).2)

/-- Adding a joint bounded continuous perturbation $z \in C_b(X \times Y)$ preserves `(A2)`. -/
theorem isSupInfMarginalBoundedProper_add_joint [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → EReal} (h2 : IsSupInfMarginalBoundedProper f) (z : (X × Y) →ᵇ ℝ) :
    IsSupInfMarginalBoundedProper (fun p : X × Y ↦ f p + (z p : EReal)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := h2.1
    refine ⟨M + ‖z‖, fun x ↦ ?_⟩
    exact (supInfMarginal_add_joint_bounds f z x).2.trans
      (by rw [EReal.coe_add]; exact add_le_add (hM x) le_rfl)
  · obtain ⟨x₀, hx₀⟩ := h2.2
    refine ⟨x₀, ?_, ?_⟩
    · have hlo := (supInfMarginal_add_joint_bounds f z x₀).1
      have hne : supInfMarginal f x₀ + ((-‖z‖ : ℝ) : EReal) ≠ ⊥ := by
        rw [← coe_toReal_of_mem_finiteDom hx₀, ← EReal.coe_add]; exact EReal.coe_ne_bot _
      exact ne_bot_of_le_ne_bot hne hlo
    · have hhi := (supInfMarginal_add_joint_bounds f z x₀).2
      have hne : supInfMarginal f x₀ + (‖z‖ : EReal) ≠ ⊤ := by
        rw [← coe_toReal_of_mem_finiteDom hx₀, ← EReal.coe_add]; exact EReal.coe_ne_top _
      exact ne_top_of_le_ne_top hne hhi

/-- Adding a joint bounded continuous perturbation $z \in C_b(X \times Y)$ preserves `(A4)`. -/
theorem isInfSupMarginalBoundedProper_add_joint [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → EReal} (h4 : IsInfSupMarginalBoundedProper f) (z : (X × Y) →ᵇ ℝ) :
    IsInfSupMarginalBoundedProper (fun p : X × Y ↦ f p + (z p : EReal)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨m, hm⟩ := h4.1
    refine ⟨m - ‖z‖, fun y ↦ ?_⟩
    have h1 : (((m - ‖z‖ : ℝ) : EReal)) ≤ infSupMarginal f y + ((-‖z‖ : ℝ) : EReal) := by
      rw [sub_eq_add_neg, EReal.coe_add]
      exact add_le_add (hm y) le_rfl
    exact h1.trans (infSupMarginal_add_joint_bounds f z y).1
  · obtain ⟨y₀, hy₀⟩ := h4.2
    refine ⟨y₀, ?_, ?_⟩
    · have hlo := (infSupMarginal_add_joint_bounds f z y₀).1
      have hne : infSupMarginal f y₀ + ((-‖z‖ : ℝ) : EReal) ≠ ⊥ := by
        rw [← coe_toReal_of_mem_finiteDom hy₀, ← EReal.coe_add]; exact EReal.coe_ne_bot _
      exact ne_bot_of_le_ne_bot hne hlo
    · have hhi := (infSupMarginal_add_joint_bounds f z y₀).2
      have hne : infSupMarginal f y₀ + (‖z‖ : EReal) ≠ ⊤ := by
        rw [← coe_toReal_of_mem_finiteDom hy₀, ← EReal.coe_add]; exact EReal.coe_ne_top _
      exact ne_top_of_le_ne_top hne hhi

/-- Separable bounded continuous perturbation viewed as an element of $C_b(X \times Y)$. -/
noncomputable def separablePerturbBCF [TopologicalSpace X] [TopologicalSpace Y]
    (s : X →ᵇ ℝ) (u : Y →ᵇ ℝ) : (X × Y) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p : X × Y ↦ s p.1 + u p.2)
    ((s.continuous.comp continuous_fst).add (u.continuous.comp continuous_snd))
    (‖s‖ + ‖u‖)
    fun p ↦ (norm_add_le (s p.1) (u p.2)).trans
      (add_le_add (BoundedContinuousFunction.norm_coe_le_norm s p.1)
        (BoundedContinuousFunction.norm_coe_le_norm u p.2))

@[simp] theorem separablePerturbBCF_apply [TopologicalSpace X] [TopologicalSpace Y]
    (s : X →ᵇ ℝ) (u : Y →ᵇ ℝ) (p : X × Y) :
    separablePerturbBCF s u p = s p.1 + u p.2 := by rfl

/-- The supremum norm of `separablePerturbBCF s u` is at most `‖s‖ + ‖u‖`. -/
theorem norm_separablePerturbBCF_le [TopologicalSpace X] [TopologicalSpace Y]
    (s : X →ᵇ ℝ) (u : Y →ᵇ ℝ) :
    ‖separablePerturbBCF s u‖ ≤ ‖s‖ + ‖u‖ :=
  (BoundedContinuousFunction.norm_le (add_nonneg (norm_nonneg s) (norm_nonneg u))).mpr fun p ↦
    (norm_add_le (s p.1) (u p.2)).trans
      (add_le_add (BoundedContinuousFunction.norm_coe_le_norm s p.1)
        (BoundedContinuousFunction.norm_coe_le_norm u p.2))

/-- Adding separable bounded continuous perturbations $s(x) + u(y)$ preserves `(A1)`. -/
theorem isSliceUpperSemicontinuous_add_separable [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → EReal} (h1 : IsSliceUpperSemicontinuous f) (s : X →ᵇ ℝ) (u : Y →ᵇ ℝ) :
    IsSliceUpperSemicontinuous (fun p : X × Y ↦ f p + (s p.1 : EReal) + (u p.2 : EReal)) := by
  have hEq : (fun p : X × Y ↦ f p + (s p.1 : EReal) + (u p.2 : EReal)) =
      fun p : X × Y ↦ f p + (separablePerturbBCF s u p : EReal) :=
    funext fun p ↦ (ereal_add_coe_assoc (f p) (s p.1) (u p.2)).symm
  rw [hEq]
  exact isSliceUpperSemicontinuous_add_joint h1 (separablePerturbBCF s u)

/-- Adding separable bounded continuous perturbations $s(x) + u(y)$ preserves `(A2)`. -/
theorem isSupInfMarginalBoundedProper_add_separable [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → EReal} (h2 : IsSupInfMarginalBoundedProper f) (s : X →ᵇ ℝ) (u : Y →ᵇ ℝ) :
    IsSupInfMarginalBoundedProper (fun p : X × Y ↦ f p + (s p.1 : EReal) + (u p.2 : EReal)) := by
  have hEq : (fun p : X × Y ↦ f p + (s p.1 : EReal) + (u p.2 : EReal)) =
      fun p : X × Y ↦ f p + (separablePerturbBCF s u p : EReal) :=
    funext fun p ↦ (ereal_add_coe_assoc (f p) (s p.1) (u p.2)).symm
  rw [hEq]
  exact isSupInfMarginalBoundedProper_add_joint h2 (separablePerturbBCF s u)

/-- Adding separable bounded continuous perturbations $s(x) + u(y)$ preserves `(A3)`. -/
theorem isSliceLowerSemicontinuous_add_separable [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → EReal} (h3 : IsSliceLowerSemicontinuous f) (s : X →ᵇ ℝ) (u : Y →ᵇ ℝ) :
    IsSliceLowerSemicontinuous (fun p : X × Y ↦ f p + (s p.1 : EReal) + (u p.2 : EReal)) := by
  have hEq : (fun p : X × Y ↦ f p + (s p.1 : EReal) + (u p.2 : EReal)) =
      fun p : X × Y ↦ f p + (separablePerturbBCF s u p : EReal) :=
    funext fun p ↦ (ereal_add_coe_assoc (f p) (s p.1) (u p.2)).symm
  rw [hEq]
  exact isSliceLowerSemicontinuous_add_joint h3 (separablePerturbBCF s u)

/-- Adding separable bounded continuous perturbations $s(x) + u(y)$ preserves `(A4)`. -/
theorem isInfSupMarginalBoundedProper_add_separable [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → EReal} (h4 : IsInfSupMarginalBoundedProper f) (s : X →ᵇ ℝ) (u : Y →ᵇ ℝ) :
    IsInfSupMarginalBoundedProper (fun p : X × Y ↦ f p + (s p.1 : EReal) + (u p.2 : EReal)) := by
  have hEq : (fun p : X × Y ↦ f p + (s p.1 : EReal) + (u p.2 : EReal)) =
      fun p : X × Y ↦ f p + (separablePerturbBCF s u p : EReal) :=
    funext fun p ↦ (ereal_add_coe_assoc (f p) (s p.1) (u p.2)).symm
  rw [hEq]
  exact isInfSupMarginalBoundedProper_add_joint h4 (separablePerturbBCF s u)

end Assumptions

/-! ### Example with zero duality gap and no saddle point -/

section ZeroGapExample

/-- The bivariate function $f(x, y) = x - y$ on $(0, 1) \times (0, 1]$. -/
def subExampleFn (p : Set.Ioo (0 : ℝ) 1 × Set.Ioc (0 : ℝ) 1) : EReal :=
  (((p.1 : ℝ) - (p.2 : ℝ) : ℝ) : EReal)

theorem subExampleFn_def (p : Set.Ioo (0 : ℝ) 1 × Set.Ioc (0 : ℝ) 1) :
    subExampleFn p = (((p.1 : ℝ) - (p.2 : ℝ) : ℝ) : EReal) := by rfl

/-- The marginal infimum of $f(x, y) = x - y$ on $(0, 1) \times (0, 1]$ is $v_f(x) = x - 1$. -/
theorem supInfMarginal_subExampleFn (x : Set.Ioo (0 : ℝ) 1) :
    supInfMarginal subExampleFn x = (((x : ℝ) - 1 : ℝ) : EReal) := by
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  refine le_antisymm ?_ (le_iInf fun y ↦ ?_)
  · exact iInf_le (fun y ↦ subExampleFn (x, y)) ⟨1, h1⟩
  · exact EReal.coe_le_coe_iff.mpr (by linarith [y.2.2])

/-- The marginal supremum of $f(x, y) = x - y$ on $(0, 1) \times (0, 1]$ is $w_f(y) = 1 - y$. -/
theorem infSupMarginal_subExampleFn (y : Set.Ioc (0 : ℝ) 1) :
    infSupMarginal subExampleFn y = ((1 - (y : ℝ) : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr (by linarith [x.2.2])) ?_
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  cases c with
  | bot => exact bot_le
  | top => exact absurd hc not_top_lt
  | coe r =>
    rw [EReal.coe_lt_coe_iff] at hc
    let x0 : ℝ := max (1 / 2) (1 - (1 - (y : ℝ) - r) / 2)
    have hx0_pos : 0 < x0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hx0_lt : x0 < 1 := max_lt (by norm_num) (by linarith)
    have hr_le : r ≤ x0 - (y : ℝ) := by
      have : 1 - (1 - (y : ℝ) - r) / 2 ≤ x0 := le_max_right _ _
      linarith
    exact (EReal.coe_le_coe_iff.mpr hr_le).trans
      (le_iSup (fun x : Set.Ioo (0 : ℝ) 1 ↦ subExampleFn (x, y)) ⟨x0, hx0_pos, hx0_lt⟩)

/-- For $f(x, y) = x - y$ on $(0, 1) \times (0, 1]$, we have $V_f = W_f = 0$, $\Delta_f = 0$,
`(A1)`–`(A4)` hold, and $f$ has no saddle point on $(0, 1) \times (0, 1]$. -/
theorem subExample_dualityGap_eq_zero_and_no_saddlePoint :
    supInfVal subExampleFn = 0 ∧
      infSupVal subExampleFn = 0 ∧
      dualityGap subExampleFn = 0 ∧
      IsSliceUpperSemicontinuous subExampleFn ∧ IsSupInfMarginalBoundedProper subExampleFn ∧
      IsSliceLowerSemicontinuous subExampleFn ∧ IsInfSupMarginalBoundedProper subExampleFn ∧
      ∀ p : Set.Ioo (0 : ℝ) 1 × Set.Ioc (0 : ℝ) 1, ¬ IsSaddlePoint subExampleFn p := by
  have hV : supInfVal subExampleFn = 0 := by
    rw [supInfVal_def]
    simp_rw [supInfMarginal_subExampleFn]
    refine le_antisymm (iSup_le fun x ↦ by
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith [x.2.2]) ?_
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    cases c with
    | bot => exact bot_le
    | top => exact absurd hc not_top_lt
    | coe r =>
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hc
      let x0 : ℝ := max (1 / 2) (1 + r / 2)
      have hx0_mem : x0 ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
      have hr_le : r ≤ x0 - 1 := by
        have : 1 + r / 2 ≤ x0 := le_max_right _ _
        linarith
      exact (EReal.coe_le_coe_iff.mpr hr_le).trans
        (le_iSup (fun x : Set.Ioo (0 : ℝ) 1 ↦ (((x : ℝ) - 1 : ℝ) : EReal)) ⟨x0, hx0_mem⟩)
  have hW : infSupVal subExampleFn = 0 := by
    rw [infSupVal_def]
    simp_rw [infSupMarginal_subExampleFn]
    refine le_antisymm ?_ (le_iInf fun y ↦ by
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith [y.2.2])
    have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
    exact (iInf_le (fun y : Set.Ioc (0 : ℝ) 1 ↦ ((1 - (y : ℝ) : ℝ) : EReal)) ⟨1, h1⟩).trans_eq
      (by simp)
  have hgap : dualityGap subExampleFn = 0 := by rw [dualityGap_def, hV, hW]; simp
  have hA1 : IsSliceUpperSemicontinuous subExampleFn := fun y ↦ by
    have hcont : Continuous (fun x : Set.Ioo (0 : ℝ) 1 ↦ (((x : ℝ) - (y : ℝ) : ℝ) : EReal)) :=
      EReal.continuous_coe_iff.mpr (continuous_subtype_val.sub continuous_const)
    exact hcont.upperSemicontinuous
  have hA2 : IsSupInfMarginalBoundedProper subExampleFn := by
    refine ⟨⟨0, fun x ↦ ?_⟩, ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩⟩
    · rw [supInfMarginal_subExampleFn, EReal.coe_le_coe_iff]; linarith [x.2.2]
    · rw [mem_finiteDom, supInfMarginal_subExampleFn]
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have hA3 : IsSliceLowerSemicontinuous subExampleFn := fun x ↦ by
    have hcont : Continuous (fun y : Set.Ioc (0 : ℝ) 1 ↦ (((x : ℝ) - (y : ℝ) : ℝ) : EReal)) :=
      EReal.continuous_coe_iff.mpr (continuous_const.sub continuous_subtype_val)
    exact hcont.lowerSemicontinuous
  have hA4 : IsInfSupMarginalBoundedProper subExampleFn := by
    refine ⟨⟨0, fun y ↦ ?_⟩, ⟨⟨1, zero_lt_one, le_rfl⟩, ?_⟩⟩
    · rw [infSupMarginal_subExampleFn, EReal.coe_le_coe_iff]; linarith [y.2.2]
    · rw [mem_finiteDom, infSupMarginal_subExampleFn]
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  refine ⟨hV, hW, hgap, hA1, hA2, hA3, hA4, fun p hp ↦ ?_⟩
  have hx : (((p.1 : ℝ) - 1 : ℝ) : EReal) = 0 := by
    have hEq := (isSaddlePoint_iff_eq_chain.mp hp).1
    rw [hV, supInfMarginal_subExampleFn] at hEq
    exact hEq.symm
  rw [← EReal.coe_zero, EReal.coe_eq_coe_iff] at hx
  linarith [p.1.2.2]

end ZeroGapExample

end Papers.arxiv_2306_14001
