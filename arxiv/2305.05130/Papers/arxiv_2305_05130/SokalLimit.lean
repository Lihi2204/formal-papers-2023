module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juhoon Chung, "Zero Distribution of
   Generated Taylor Polynomials", arXiv:2305.05130 (v1), https://arxiv.org/abs/2305.05130v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# General Zero-Limit Sets and Sokal's Theorem 1.5

This module formalizes Section 5 of Juhoon Chung's preprint (arXiv:2305.05130v1): the zero set
in a domain `D ⊆ ℂ`, the upper and lower limit zero sets (`limsupZeroSet`, `liminfZeroSet`), the
inclusion `liminfZeroSet ⊆ limsupZeroSet` (Proposition 6.1), relative and global closedness of
`liminfZeroSet` (Proposition 6.0), the repaired version of Sokal's Theorem 1.5 characterizing
`limZeroSet` for analytic exponential sums `∑ k, α k z * β k z ^ m` on an open connected domain,
and two counterexamples to the verbatim hypotheses/conclusions stated in the source preprint.

All declarations live in `namespace Papers.arxiv_2305_05130` and depend only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `zeroSetIn`, `zeroSetIn_def`, `mem_zeroSetIn_iff`
- `limsupZeroSet`, `limsupZeroSet_def`, `mem_limsupZeroSet_iff`
- `liminfZeroSet`, `liminfZeroSet_def`, `mem_liminfZeroSet_iff`
- `limZeroSet`, `limZeroSet_def`, `limZeroSet_eq_limsup_of_eq`
- `liminfZeroSet_subset_limsupZeroSet`: Proposition `\ref{p6.1}`.
- `closure_inter_subset_liminfZeroSet`, `isClosed_subtype_liminfZeroSet`,
  `isClosed_liminfZeroSet_univ`: Proposition `\ref{p6.0}`.
- `sokal_zeroLimit`: repaired Sokal Theorem 1.5 (`\ref{t6.0}`).
- `t6_0_verbatim_counterexample_alpha_zero_at_tie`,
  `t6_0_verbatim_counterexample_identically_zero_alpha`,
  `t6_0_verbatim_counterexample_n_eq_one`: counterexamples to the verbatim statement of
  `\ref{t6.0}`.

## Source correspondence

* `Dr.Tran.tex`, lines 2932–2993 and 3137–3170
  (`arXiv:2305.05130v1`):
  * Definitions (1.5)–(1.7) & `lim Z(f_m)` (lines 2932–2950, 2971–2976): `zeroSetIn`,
    `limsupZeroSet`, `liminfZeroSet`, `limZeroSet`.
  * `\ref{p6.1}` (lines 2952–2958): `liminfZeroSet_subset_limsupZeroSet`.
  * `\ref{p6.0}` (lines 3137–3140): `closure_inter_subset_liminfZeroSet`,
    `isClosed_subtype_liminfZeroSet`, `isClosed_liminfZeroSet_univ`.
  * `\ref{t6.0}` (lines 2979–2993): `sokal_zeroLimit`,
    `t6_0_verbatim_counterexample_alpha_zero_at_tie`,
    `t6_0_verbatim_counterexample_identically_zero_alpha`,
    `t6_0_verbatim_counterexample_n_eq_one`.

## Formalization Notes

* In `\ref{t6.0}` (lines 2979–2993 of `Dr.Tran.tex`, `arXiv:2305.05130v1`), bullet 1 requires
  `α_i(z*), α_j(z*) ≠ 0`, which excludes ties where `α` vanishes at `z*`
  (`t6_0_verbatim_counterexample_alpha_zero_at_tie`), and the hypotheses omit `α_k ≢ 0`
  (`t6_0_verbatim_counterexample_identically_zero_alpha`) and `n ≥ 2`
  (`t6_0_verbatim_counterexample_n_eq_one`). The repaired statement `sokal_zeroLimit` requires
  `2 ≤ n` and `∀ k, ∃ z ∈ D, α k z ≠ 0`, drops the nonzero-`α` condition in bullet 1, and does
  not even require `β_k ≢ 0` once `2 ≤ n` and nondegeneracy hold.
-/

@[expose] public section

open scoped Topology
open Filter Metric Set

namespace Papers.arxiv_2305_05130

/-! ### Zero sets and limit zero sets -/

/-- The zero set of a complex function `f` inside a domain `D ⊆ ℂ`. -/
def zeroSetIn (D : Set ℂ) (f : ℂ → ℂ) : Set ℂ := {z ∈ D | f z = 0}

/-- Definitional unfolding of `zeroSetIn`. -/
theorem zeroSetIn_def (D : Set ℂ) (f : ℂ → ℂ) : zeroSetIn D f = {z ∈ D | f z = 0} := rfl

@[simp, grind =]
theorem mem_zeroSetIn_iff {D : Set ℂ} {f : ℂ → ℂ} {z : ℂ} :
    z ∈ zeroSetIn D f ↔ z ∈ D ∧ f z = 0 := Iff.rfl

/-- The upper limit zero set `limsup Z(f_m)` in a domain `D ⊆ ℂ`: points `z ∈ D` every
neighborhood of which meets `zeroSetIn D (f m)` for infinitely many `m`. -/
def limsupZeroSet (D : Set ℂ) (f : ℕ → ℂ → ℂ) : Set ℂ :=
  {z ∈ D | ∀ r : ℝ, 0 < r → ∀ N : ℕ, ∃ m > N, (Metric.ball z r ∩ zeroSetIn D (f m)).Nonempty}

/-- Definitional unfolding of `limsupZeroSet`. -/
theorem limsupZeroSet_def (D : Set ℂ) (f : ℕ → ℂ → ℂ) : limsupZeroSet D f =
    {z ∈ D | ∀ r : ℝ, 0 < r → ∀ N : ℕ, ∃ m > N, (Metric.ball z r ∩ zeroSetIn D (f m)).Nonempty} :=
  rfl

@[simp]
theorem mem_limsupZeroSet_iff {D : Set ℂ} {f : ℕ → ℂ → ℂ} {z : ℂ} : z ∈ limsupZeroSet D f ↔
    z ∈ D ∧ ∀ r : ℝ, 0 < r → ∀ N : ℕ, ∃ m > N, (Metric.ball z r ∩ zeroSetIn D (f m)).Nonempty :=
  Iff.rfl

/-- The lower limit zero set `liminf Z(f_m)` in a domain `D ⊆ ℂ`: points `z ∈ D` every
neighborhood of which meets `zeroSetIn D (f m)` for all sufficiently large `m`. -/
def liminfZeroSet (D : Set ℂ) (f : ℕ → ℂ → ℂ) : Set ℂ :=
  {z ∈ D | ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ m > N, (Metric.ball z r ∩ zeroSetIn D (f m)).Nonempty}

/-- Definitional unfolding of `liminfZeroSet`. -/
theorem liminfZeroSet_def (D : Set ℂ) (f : ℕ → ℂ → ℂ) : liminfZeroSet D f =
    {z ∈ D | ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ m > N, (Metric.ball z r ∩ zeroSetIn D (f m)).Nonempty} :=
  rfl

@[simp]
theorem mem_liminfZeroSet_iff {D : Set ℂ} {f : ℕ → ℂ → ℂ} {z : ℂ} : z ∈ liminfZeroSet D f ↔
    z ∈ D ∧ ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ m > N, (Metric.ball z r ∩ zeroSetIn D (f m)).Nonempty :=
  Iff.rfl

/-- The limit zero set `lim Z(f_m)` in `D`, defined as `liminfZeroSet D f` (used when
`liminfZeroSet D f = limsupZeroSet D f`). -/
def limZeroSet (D : Set ℂ) (f : ℕ → ℂ → ℂ) : Set ℂ := liminfZeroSet D f

/-- Definitional unfolding of `limZeroSet`. -/
theorem limZeroSet_def (D : Set ℂ) (f : ℕ → ℂ → ℂ) : limZeroSet D f = liminfZeroSet D f := rfl

/-- When `liminfZeroSet D f = limsupZeroSet D f`, `limZeroSet D f` equals `limsupZeroSet D f`. -/
theorem limZeroSet_eq_limsup_of_eq {D : Set ℂ} {f : ℕ → ℂ → ℂ}
    (h : liminfZeroSet D f = limsupZeroSet D f) : limZeroSet D f = limsupZeroSet D f := h

/-- The lower limit zero set is always contained in the upper limit zero set. -/
theorem liminfZeroSet_subset_limsupZeroSet (D : Set ℂ) (f : ℕ → ℂ → ℂ) :
    liminfZeroSet D f ⊆ limsupZeroSet D f := by
  intro z hz
  obtain ⟨hzD, hzlim⟩ := mem_liminfZeroSet_iff.mp hz
  refine mem_limsupZeroSet_iff.mpr ⟨hzD, fun r hr N ↦ ?_⟩
  obtain ⟨Nr, hNr⟩ := hzlim r hr
  exact ⟨max Nr N + 1, by omega, hNr (max Nr N + 1) (by omega)⟩

/-- Any limit point of `liminfZeroSet D f` that lies in `D` belongs to `liminfZeroSet D f`. -/
theorem closure_inter_subset_liminfZeroSet (D : Set ℂ) (f : ℕ → ℂ → ℂ) :
    closure (liminfZeroSet D f) ∩ D ⊆ liminfZeroSet D f := by
  intro x' ⟨hx'_cl, hx'D⟩
  refine mem_liminfZeroSet_iff.mpr ⟨hx'D, fun r hr ↦ ?_⟩
  obtain ⟨xstar, hxstar_ball, hxstar_mem⟩ := mem_closure_iff.mp hx'_cl
    (Metric.ball x' (r / 2)) Metric.isOpen_ball (Metric.mem_ball_self (half_pos hr))
  obtain ⟨N, hN⟩ := (mem_liminfZeroSet_iff.mp hxstar_mem).2 (r / 2) (half_pos hr)
  refine ⟨N, fun m hm ↦ ?_⟩
  obtain ⟨xm, hxm_ball, hxm_zero⟩ := hN m hm
  have hxm_x' : xm ∈ Metric.ball x' r := by
    rw [Metric.mem_ball] at hxm_ball hxstar_ball ⊢; linarith [dist_triangle xm xstar x']
  exact ⟨xm, hxm_x', hxm_zero⟩

/-- `liminfZeroSet D f` is closed in the subspace topology on `D`. -/
theorem isClosed_subtype_liminfZeroSet (D : Set ℂ) (f : ℕ → ℂ → ℂ) :
    IsClosed ((Subtype.val : D → ℂ) ⁻¹' liminfZeroSet D f) := by
  rw [← closure_subset_iff_isClosed]
  exact fun x hx ↦ closure_inter_subset_liminfZeroSet D f
    ⟨continuous_subtype_val.closure_preimage_subset _ hx, x.2⟩

/-- When `D = Set.univ`, `liminfZeroSet Set.univ f` is closed in `ℂ`. -/
theorem isClosed_liminfZeroSet_univ (f : ℕ → ℂ → ℂ) : IsClosed (liminfZeroSet Set.univ f) := by
  rw [← closure_subset_iff_isClosed]
  exact fun z hz ↦ closure_inter_subset_liminfZeroSet Set.univ f ⟨hz, trivial⟩

/-! ### Private analytic and topological helpers -/

private lemma continuousOn_fun_sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℝ} {U : Set ℂ}
    (hg : ∀ i ∈ s, ContinuousOn (g i) U) : ContinuousOn (fun w ↦ ∑ i ∈ s, g i w) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    rw [show (fun w ↦ ∑ i ∈ insert a s, g i w) = fun w ↦ g a w + ∑ i ∈ s, g i w from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_fun_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g : ι → ℂ → ℝ} {U : Set ℂ} (hg : ∀ i ∈ s, ContinuousOn (g i) U) :
    ContinuousOn (fun w ↦ s.sup' hs fun i ↦ g i w) U := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    rw [show (fun w ↦ (t.cons a hat).sup' (Finset.cons_nonempty hat) fun i ↦ g i w) =
        fun w ↦ max (g a w) (t.sup' hne fun i ↦ g i w) from
      funext fun _ ↦ Finset.sup'_cons hne _]
    exact (hg a (Finset.mem_cons_self a t)).sup (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma analyticAt_fun_sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ} {w : ℂ}
    (hg : ∀ i ∈ s, AnalyticAt ℂ (g i) w) : AnalyticAt ℂ (fun x ↦ ∑ i ∈ s, g i x) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private def MeetsBallsIn (U V : Set ℂ) : Prop :=
  IsOpen V ∧ ∀ c : ℂ, ∀ δ : ℝ, 0 < δ → Metric.ball c δ ⊆ U → (Metric.ball c δ ∩ V).Nonempty

private lemma MeetsBallsIn.inter {U V₁ V₂ : Set ℂ} (h₁ : MeetsBallsIn U V₁)
    (h₂ : MeetsBallsIn U V₂) : MeetsBallsIn U (V₁ ∩ V₂) := by
  refine ⟨h₁.1.inter h₂.1, fun c δ hδ hsub ↦ ?_⟩
  obtain ⟨x, hxball, hx₁⟩ := h₁.2 c δ hδ hsub
  obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter h₁.1) x ⟨hxball, hx₁⟩
  obtain ⟨y, hyball, hy₂⟩ := h₂.2 x δ' hδ' fun t ht ↦ hsub (hsub' ht).1
  exact ⟨y, (hsub' hyball).1, (hsub' hyball).2, hy₂⟩

private lemma meetsBallsIn_biInter {ι : Type*} (s : Finset ι) {U : Set ℂ} {V : ι → Set ℂ}
    (h : ∀ i ∈ s, MeetsBallsIn U (V i)) : MeetsBallsIn U (⋂ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
    exact ⟨isOpen_univ, fun c δ hδ _ ↦ ⟨c, Metric.mem_ball_self hδ, trivial⟩⟩
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact (h a (Finset.mem_insert_self a s)).inter (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma eqOn_of_meetsBallsIn {U V : Set ℂ} (hU : IsOpen U) (hV : MeetsBallsIn U V)
    {f₁ f₂ : ℂ → ℝ} (hf₁ : ContinuousOn f₁ U) (hf₂ : ContinuousOn f₂ U)
    (heq : ∀ w ∈ U ∩ V, f₁ w = f₂ w) : ∀ w ∈ U, f₁ w = f₂ w := by
  intro w hw
  by_contra hne
  let ε : ℝ := dist (f₁ w) (f₂ w) / 2
  have hε : 0 < ε := half_pos (dist_pos.mpr hne)
  have hev : ∀ᶠ y in 𝓝 w, y ∈ U ∧ dist (f₁ y) (f₁ w) < ε ∧ dist (f₂ y) (f₂ w) < ε :=
    Filter.Eventually.and (hU.mem_nhds hw)
      ((Metric.tendsto_nhds.mp (hf₁.continuousAt (hU.mem_nhds hw)) ε hε).and
        (Metric.tendsto_nhds.mp (hf₂.continuousAt (hU.mem_nhds hw)) ε hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨y, hyball, hyV⟩ := hV.2 w δ hδ fun t ht ↦ (hball (Metric.mem_ball.mp ht)).1
  obtain ⟨hyU, hd₁, hd₂⟩ := hball (Metric.mem_ball.mp hyball)
  have htri : dist (f₁ w) (f₂ w) ≤ dist (f₁ y) (f₁ w) + dist (f₂ y) (f₂ w) := by
    rw [dist_comm (f₁ y) (f₁ w), ← heq y ⟨hyU, hyV⟩]; exact dist_triangle (f₁ w) (f₁ y) (f₂ w)
  dsimp only [ε] at hd₁ hd₂
  linarith

private lemma meetsBallsIn_analytic_ne_zero {D U : Set ℂ} (hD_open : IsOpen D)
    (hD_conn : IsPreconnected D) (hUD : U ⊆ D) {p : ℂ → ℂ}
    (hp_an : AnalyticOnNhd ℂ p D) (hp_ne : ∃ z ∈ D, p z ≠ 0) :
    MeetsBallsIn U {w : ℂ | w ∈ D ∧ p w ≠ 0} := by
  refine ⟨isOpen_iff_mem_nhds.mpr fun w ⟨hwD, hwp⟩ ↦
      Filter.Eventually.and (hD_open.mem_nhds hwD) ((hp_an w hwD).continuousAt.eventually_ne hwp),
    fun c δ hδ hsub ↦ ?_⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hev0 : ∀ᶠ w in 𝓝 c, p w = 0 := by
    filter_upwards [Metric.ball_mem_nhds c hδ] with w hw
    by_contra hpw
    have hmem : w ∈ Metric.ball c δ ∩ {w : ℂ | w ∈ D ∧ p w ≠ 0} := ⟨hw, hUD (hsub hw), hpw⟩
    rwa [hemp] at hmem
  obtain ⟨z, hzD, hzp⟩ := hp_ne
  exact hzp (hp_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hD_conn (hUD (hsub (Metric.mem_ball_self hδ))) hev0 hzD)

private lemma meetsBallsIn_norm_analytic_ne {D U : Set ℂ} (hD_open : IsOpen D)
    (hD_conn : IsPreconnected D) (hUD : U ⊆ D) {p q : ℂ → ℂ}
    (hp_an : AnalyticOnNhd ℂ p D) (hq_an : AnalyticOnNhd ℂ q D)
    (hq_ne : ∃ z ∈ D, q z ≠ 0)
    (hnondeg : ∀ ω : ℂ, ‖ω‖ = 1 → ∃ z ∈ D, p z ≠ ω * q z) :
    MeetsBallsIn U {w : ℂ | w ∈ D ∧ ‖p w‖ ≠ ‖q w‖} := by
  have hV_open : IsOpen {w : ℂ | w ∈ D ∧ ‖p w‖ ≠ ‖q w‖} := by
    refine isOpen_iff_mem_nhds.mpr fun w ⟨hwD, hne⟩ ↦
      Filter.Eventually.and (hD_open.mem_nhds hwD) ?_
    have hcont := (hp_an w hwD).continuousAt.norm.sub (hq_an w hwD).continuousAt.norm
    filter_upwards [hcont.eventually_ne (sub_ne_zero.mpr hne)] with y hy
    exact sub_ne_zero.mp hy
  refine ⟨hV_open, fun c δ hδ hsub ↦ ?_⟩
  have hq_meets := meetsBallsIn_analytic_ne_zero hD_open hD_conn hUD hq_an hq_ne
  obtain ⟨c', hc'ball, hc'D, hc'q⟩ := hq_meets.2 c δ hδ hsub
  obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.inter hq_meets.1) c' ⟨hc'ball, hc'D, hc'q⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have heq_norm : ∀ w ∈ Metric.ball c' δ', ‖p w‖ = ‖q w‖ := fun w hw ↦ by_contra fun h ↦ by
    have hmem : w ∈ Metric.ball c δ ∩ {w : ℂ | w ∈ D ∧ ‖p w‖ ≠ ‖q w‖} :=
      ⟨(hsub' hw).1, (hsub' hw).2.1, h⟩
    rwa [hemp] at hmem
  let F : ℂ → ℂ := fun w ↦ p w / q w
  have hball_D : Metric.ball c' δ' ⊆ D := fun w hw ↦ (hsub' hw).2.1
  have hF_diff : DifferentiableOn ℂ F (Metric.ball c' δ') :=
    (hp_an.mono hball_D).differentiableOn.div (hq_an.mono hball_D).differentiableOn
      fun w hw ↦ (hsub' hw).2.2
  have hF_norm : ∀ w ∈ Metric.ball c' δ', ‖F w‖ = 1 := fun w hw ↦ by
    simp [F, heq_norm w hw, norm_ne_zero_iff.mpr (hsub' hw).2.2]
  have hc'_mem : c' ∈ Metric.ball c' δ' := Metric.mem_ball_self hδ'
  have hF_const : Set.EqOn F (Function.const ℂ (F c')) (Metric.ball c' δ') :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball c' δ').isPreconnected
      Metric.isOpen_ball hF_diff hc'_mem fun w hw ↦ by
        simp [Function.comp_apply, hF_norm w hw, hF_norm c' hc'_mem]
  have hev_eq : p =ᶠ[𝓝 c'] fun w ↦ F c' * q w := by
    filter_upwards [Metric.ball_mem_nhds c' hδ'] with w hw
    rw [← div_mul_cancel₀ (p w) (hsub' hw).2.2, show p w / q w = F c' from hF_const hw]
  obtain ⟨z, hzD, hzp⟩ := hnondeg (F c') (hF_norm c' hc'_mem)
  exact hzp (hp_an.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const.mul hq_an) hD_conn hc'D hev_eq hzD)

private lemma norm_limit_eq_of_unique_dominant {k : ℕ} (α β : Fin k → ℂ → ℂ) (w : ℂ)
    {ν : ℕ → ℕ} (hν : Tendsto ν Filter.atTop Filter.atTop) {u : ℕ → ℂ} {L_lim : ℝ}
    (hu : Tendsto (fun m ↦ ‖u m‖) Filter.atTop (𝓝 L_lim))
    (hpow : ∀ m, u m ^ ν m = ∑ l : Fin k, α l w * β l w ^ ν m)
    {jstar : Fin k} (hα_ne : α jstar w ≠ 0) (hβ_pos : 0 < ‖β jstar w‖)
    (hdom : ∀ l : Fin k, l ≠ jstar → ‖β l w‖ < ‖β jstar w‖) : L_lim = ‖β jstar w‖ := by
  classical
  let L : ℝ := ‖β jstar w‖
  rcases lt_trichotomy L_lim L with hlt | heq | hgt
  · exfalso
    let μ : ℝ := (L_lim + L) / 2
    have hL_lim_nn : 0 ≤ L_lim := ge_of_tendsto' hu fun m ↦ norm_nonneg _
    have hμ_gt : L_lim < μ := by dsimp [μ]; linarith
    have hu_le : ∀ᶠ m in Filter.atTop, ‖u m‖ ≤ μ :=
      (hu.eventually (gt_mem_nhds hμ_gt)).mono fun m hm ↦ hm.le
    have htail_zero : Tendsto
        (fun n : ℕ ↦ ∑ l ∈ Finset.univ.erase jstar, ‖α l w‖ * (‖β l w‖ / L) ^ n)
        Filter.atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := Finset.univ.erase jstar)]
      exact tendsto_finsetSum _ fun l hl ↦ by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg _) hβ_pos.le)
          ((div_lt_one hβ_pos).mpr (hdom l (Finset.ne_of_mem_erase hl)))).const_mul ‖α l w‖
    let a : ℝ := ‖α jstar w‖
    have ha_pos : 0 < a := norm_pos_iff.mpr hα_ne
    have htail_small := (htail_zero.comp hν).eventually (gt_mem_nhds (half_pos ha_pos))
    have hμ_nn : 0 ≤ μ := by dsimp [μ]; linarith
    have hμ_lt : μ < L := by dsimp [μ]; linarith
    have hμL_small := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hμ_nn hβ_pos.le)
      ((div_lt_one hβ_pos).mpr hμ_lt)).comp hν).eventually (gt_mem_nhds (half_pos ha_pos))
    obtain ⟨m, hm₁, hm₂, hm₃⟩ := (hu_le.and (htail_small.and hμL_small)).exists
    have hLpow_pos : 0 < L ^ ν m := pow_pos hβ_pos (ν m)
    dsimp only [Function.comp_apply] at hm₂ hm₃
    have hrem_lt : ‖∑ l ∈ Finset.univ.erase jstar, α l w * β l w ^ ν m‖ < (a / 2) * L ^ ν m := by
      refine ((norm_sum_le _ _).trans ?_).trans_lt (mul_lt_mul_of_pos_right hm₂ hLpow_pos)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ ↦ le_of_eq ?_
      rw [norm_mul, norm_pow, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hβ_pos.ne')]
    have hsplit : u m ^ ν m = α jstar w * β jstar w ^ ν m +
        ∑ l ∈ Finset.univ.erase jstar, α l w * β l w ^ ν m := by
      rw [hpow m, ← Finset.add_sum_erase _ _ (Finset.mem_univ jstar)]
    have hlow : (a / 2) * L ^ ν m ≤ ‖u m ^ ν m‖ := by
      have htri := norm_sub_norm_le (α jstar w * β jstar w ^ ν m)
        (-∑ l ∈ Finset.univ.erase jstar, α l w * β l w ^ ν m)
      rw [sub_neg_eq_add, ← hsplit, norm_neg, norm_mul, norm_pow] at htri
      dsimp [a, L]; linarith
    have hle : a / 2 ≤ (μ / L) ^ ν m := by
      rw [div_pow, le_div_iff₀ hLpow_pos]
      exact hlow.trans ((norm_pow _ _).le.trans (pow_le_pow_left₀ (norm_nonneg _) hm₁ (ν m)))
    dsimp [a, L] at hm₃ hle; linarith
  · exact heq
  · exfalso
    let μ : ℝ := (L + L_lim) / 2
    have hμ_gt : L < μ := by dsimp [μ]; linarith
    have hμ_lt : μ < L_lim := by dsimp [μ]; linarith
    have hμ_pos : 0 < μ := by dsimp [μ]; linarith [norm_nonneg (β jstar w)]
    have hu_ge := (hu.eventually (lt_mem_nhds hμ_lt)).mono fun m hm ↦ hm.le
    let A : ℝ := 1 + ∑ l : Fin k, ‖α l w‖
    have hLμ_zero : Tendsto (fun m ↦ A * (L / μ) ^ ν m) Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hβ_pos.le hμ_pos.le)
        ((div_lt_one hμ_pos).mpr hμ_gt)).comp hν).const_mul A
    obtain ⟨m, hm₁, hm₂⟩ := (hu_ge.and (hLμ_zero.eventually (gt_mem_nhds zero_lt_one))).exists
    have hupp : ‖u m ^ ν m‖ ≤ A * L ^ ν m := by
      rw [hpow m]
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun l ↦ ‖α l w‖ * L ^ ν m) fun l _ ↦ ?_).trans ?_)
      · rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (if hlj : l = jstar then hlj ▸ le_rfl else (hdom l hlj).le) _) (norm_nonneg _)
      · rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (pow_nonneg hβ_pos.le _)
    have hge : 1 ≤ A * (L / μ) ^ ν m := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hμ_pos (ν m)), one_mul]
      exact ((pow_le_pow_left₀ hμ_pos.le hm₁ (ν m)).trans_eq (norm_pow _ _).symm).trans hupp
    linarith [show A * (L / μ) ^ ν m < 1 from hm₂]

/-! ### Forward and backward steps of Sokal's theorem -/

private lemma exists_ne_fin {k : ℕ} (hk : 2 ≤ k) (j : Fin k) : ∃ i : Fin k, i ≠ j := by
  by_cases hj : j.val = 0
  · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩; have hval : 1 = j.val := congrArg Fin.val h; omega
  · exact ⟨⟨0, by omega⟩, fun h ↦ hj (congrArg Fin.val h).symm⟩

private lemma exists_nhds_strict_dominant {D : Set ℂ} (hD_open : IsOpen D)
    {k : ℕ} (hk : 2 ≤ k) (β : Fin k → ℂ → ℂ) (hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) D)
    {z : ℂ} (hzD : z ∈ D) {jstar : Fin k}
    (hstrict : ∀ i : Fin k, i ≠ jstar → ‖β i z‖ < ‖β jstar z‖) :
    ∃ (θ : ℝ) (r : ℝ), 0 < θ ∧ θ < 1 ∧ 0 < r ∧ Metric.ball z r ⊆ D ∧
      ∀ w ∈ Metric.ball z r, 0 < ‖β jstar w‖ ∧
        ∀ i ∈ Finset.univ.erase jstar, ‖β i w‖ < θ * ‖β jstar w‖ := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_ne_fin hk jstar
  have hM_pos : 0 < ‖β jstar z‖ := (norm_nonneg _).trans_lt (hstrict i₀ hi₀)
  have herase_ne : (Finset.univ.erase jstar).Nonempty :=
    ⟨i₀, Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i₀⟩⟩
  let m₁ : ℝ := (Finset.univ.erase jstar).sup' herase_ne fun i ↦ ‖β i z‖
  have hm₁_lt : m₁ < ‖β jstar z‖ :=
    (Finset.sup'_lt_iff herase_ne).mpr fun i hi ↦ hstrict i (Finset.ne_of_mem_erase hi)
  have hm₁_nn : 0 ≤ m₁ := (norm_nonneg _).trans
    (Finset.le_sup' (fun i ↦ ‖β i z‖) (Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i₀⟩))
  let θ : ℝ := (m₁ / ‖β jstar z‖ + 1) / 2
  have hdiv_lt : m₁ / ‖β jstar z‖ < 1 := (div_lt_one hM_pos).mpr hm₁_lt
  have hdiv_nn : 0 ≤ m₁ / ‖β jstar z‖ := div_nonneg hm₁_nn hM_pos.le
  have hθ_lt : θ < 1 := by dsimp [θ]; linarith
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hev_β0 : ∀ᶠ w in 𝓝 z, 0 < ‖β jstar w‖ :=
    (hβ_an jstar z hzD).continuousAt.norm.eventually (lt_mem_nhds hM_pos)
  have hev_dom : ∀ᶠ w in 𝓝 z, ∀ i ∈ Finset.univ.erase jstar, ‖β i w‖ < θ * ‖β jstar w‖ := by
    rw [Finset.eventually_all]
    intro i hi
    have hz_lt : ‖β i z‖ < θ * ‖β jstar z‖ :=
      (Finset.le_sup' (fun l ↦ ‖β l z‖) hi).trans_lt
        ((div_lt_iff₀ hM_pos).mp (by dsimp [θ]; linarith))
    exact (hβ_an i z hzD).continuousAt.norm.eventually_lt
      ((hβ_an jstar z hzD).continuousAt.norm.const_mul θ) hz_lt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (Filter.Eventually.and (hD_open.mem_nhds hzD) (hev_β0.and hev_dom))
  exact ⟨θ, r, hθ_pos, hθ_lt, hr, fun w hw ↦ (hball (Metric.mem_ball.mp hw)).1,
    fun w hw ↦ (hball (Metric.mem_ball.mp hw)).2⟩

private lemma sokal_forward {D : Set ℂ} (hD_open : IsOpen D) {k : ℕ} (hk : 2 ≤ k)
    (α β : Fin k → ℂ → ℂ) (hα_an : ∀ i, AnalyticOnNhd ℂ (α i) D)
    (hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) D) {z : ℂ} (hzD : z ∈ D)
    (hnot : ¬ ((∃ i j : Fin k, i ≠ j ∧ ‖β i z‖ = ‖β j z‖ ∧
        ∀ l : Fin k, ‖β l z‖ ≤ ‖β i z‖) ∨
      (∃ j : Fin k, (∀ i : Fin k, i ≠ j → ‖β i z‖ < ‖β j z‖) ∧ α j z = 0))) :
    z ∉ limsupZeroSet D (fun m w ↦ ∑ j : Fin k, α j w * β j w ^ m) := by
  classical
  obtain ⟨jstar, -, hjmax⟩ := Finset.exists_max_image Finset.univ
    (fun l : Fin k ↦ ‖β l z‖) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hstrict : ∀ i : Fin k, i ≠ jstar → ‖β i z‖ < ‖β jstar z‖ := fun i hij ↦
    (lt_or_eq_of_le (hjmax i (Finset.mem_univ i))).resolve_right fun heq ↦
      hnot (Or.inl ⟨i, jstar, hij, heq, fun l ↦ (hjmax l (Finset.mem_univ l)).trans_eq heq.symm⟩)
  have hα_ne : α jstar z ≠ 0 := fun hroot ↦ hnot (Or.inr ⟨jstar, hstrict, hroot⟩)
  obtain ⟨θ, r₁, hθ_pos, hθ_lt, hr₁, _, hdom_ball⟩ :=
    exists_nhds_strict_dominant hD_open hk β hβ_an hzD hstrict
  let c : ℝ := ‖α jstar z‖ / 2
  have hc_pos : 0 < c := half_pos (norm_pos_iff.mpr hα_ne)
  let A : ℝ := 1 + ∑ i : Fin k, ‖α i z‖
  have hA_pos : 0 < A := by
    have : 0 ≤ ∑ i : Fin k, ‖α i z‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [A]; linarith
  have hev_α0 : ∀ᶠ w in 𝓝 z, c < ‖α jstar w‖ :=
    (hα_an jstar z hzD).continuousAt.norm.eventually
      (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hα_ne)))
  have hev_A : ∀ᶠ w in 𝓝 z, ∀ i : Fin k, ‖α i w‖ < A := by
    rw [eventually_all]
    intro i
    have hle : ‖α i z‖ ≤ ∑ l : Fin k, ‖α l z‖ :=
      Finset.single_le_sum (f := fun l ↦ ‖α l z‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    exact (hα_an i z hzD).continuousAt.norm.eventually (gt_mem_nhds (by dsimp [A]; linarith))
  obtain ⟨r₂, hr₂, hα_ball⟩ := Metric.eventually_nhds_iff.mp (hev_α0.and hev_A)
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hpow_zero : Tendsto (fun m : ℕ ↦ (k : ℝ) * A * θ ^ m) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).const_mul ((k : ℝ) * A)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hpow_zero.eventually (gt_mem_nhds hc_pos))
  have hne_zero : ∀ m ≥ N₀, ∀ w ∈ Metric.ball z r, (∑ j : Fin k, α j w * β j w ^ m) ≠ 0 := by
    intro m hm w hw
    obtain ⟨hβw, hdomw⟩ := hdom_ball w (Metric.ball_subset_ball (min_le_left _ _) hw)
    obtain ⟨hαw, hAw⟩ := hα_ball ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _))
    have hrem : ‖∑ i ∈ Finset.univ.erase jstar, α i w * β i w ^ m‖ ≤
        (k : ℝ) * A * θ ^ m * ‖β jstar w‖ ^ m := by
      calc
        ‖∑ i ∈ Finset.univ.erase jstar, α i w * β i w ^ m‖
            ≤ ∑ i ∈ Finset.univ.erase jstar, ‖α i w‖ * ‖β i w‖ ^ m :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_mul, norm_pow])
        _ ≤ ∑ _i ∈ Finset.univ.erase jstar, A * (θ * ‖β jstar w‖) ^ m :=
              Finset.sum_le_sum fun i hi ↦ mul_le_mul (hAw i).le
                (pow_le_pow_left₀ (norm_nonneg _) (hdomw i hi).le m)
                (pow_nonneg (norm_nonneg _) m) hA_pos.le
        _ ≤ (k : ℝ) * (A * (θ * ‖β jstar w‖) ^ m) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast
                (Finset.card_le_univ (Finset.univ.erase jstar)).trans_eq (Fintype.card_fin k)
        _ = (k : ℝ) * A * θ ^ m * ‖β jstar w‖ ^ m := by rw [mul_pow]; ring
    have hlt_main : ‖∑ i ∈ Finset.univ.erase jstar, α i w * β i w ^ m‖ <
        ‖α jstar w * β jstar w ^ m‖ :=
      hrem.trans_lt ((mul_lt_mul_of_pos_right (hN₀ m hm) (pow_pos hβw m)).trans
        ((mul_lt_mul_of_pos_right hαw (pow_pos hβw m)).trans_eq (by rw [norm_mul, norm_pow])))
    intro heval0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jstar)] at heval0
    exact hlt_main.ne (by rw [eq_neg_of_add_eq_zero_left heval0, norm_neg])
  intro hz_mem
  obtain ⟨m, hm, w, hw_ball, hw_zero⟩ := (mem_limsupZeroSet_iff.mp hz_mem).2 r hr N₀
  exact hne_zero m (by omega) w hw_ball (mem_zeroSetIn_iff.mp hw_zero).2

private lemma extract_zero_free_ball_of_not_mem_liminfZeroSet {D : Set ℂ} (hD_open : IsOpen D)
    {f : ℕ → ℂ → ℂ} {z : ℂ} (hzD : z ∈ D) (hz : z ∉ liminfZeroSet D f) :
    ∃ (ψ : ℕ → ℕ) (r₀ : ℝ), StrictMono ψ ∧ (∀ m, 1 ≤ ψ m) ∧ 0 < r₀ ∧
      Metric.ball z r₀ ⊆ D ∧ ∀ m, ∀ w ∈ Metric.ball z r₀, f (ψ m) w ≠ 0 := by
  rw [mem_liminfZeroSet_iff, not_and] at hz
  have hnot_all := hz hzD
  push Not at hnot_all
  obtain ⟨r₁, hr₁, hr₁_disj⟩ := hnot_all
  obtain ⟨rD, hrD, hrD_sub⟩ := Metric.isOpen_iff.mp hD_open z hzD
  let r₀ : ℝ := min r₁ rD
  have hfreq : ∃ᶠ m in Filter.atTop, ∀ w ∈ Metric.ball z r₀, f m w ≠ 0 := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨m, hm, hm_emp⟩ := hr₁_disj N
    exact ⟨m, hm.le, fun w hw hw0 ↦ Set.eq_empty_iff_forall_notMem.mp hm_emp w
      ⟨Metric.ball_subset_ball (min_le_left _ _) hw,
        mem_zeroSetIn_iff.mpr ⟨hrD_sub (Metric.ball_subset_ball (min_le_right _ _) hw), hw0⟩⟩⟩
  obtain ⟨ψ₀, hψ₀_mono, hψ₀_ne⟩ := extraction_of_frequently_atTop hfreq
  refine ⟨fun m ↦ ψ₀ (m + 1), r₀, fun a b hab ↦ hψ₀_mono (Nat.add_lt_add_right hab 1),
    fun m ↦ (Nat.le_add_left 1 m).trans (hψ₀_mono.id_le (m + 1)), lt_min hr₁ hrD,
    (Metric.ball_subset_ball (min_le_right _ _)).trans hrD_sub, fun m ↦ hψ₀_ne (m + 1)⟩

private lemma sokal_backward_case_two {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conn : IsPreconnected D) {k : ℕ} (hk : 2 ≤ k) (α β : Fin k → ℂ → ℂ)
    (hα_an : ∀ i, AnalyticOnNhd ℂ (α i) D) (hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) D)
    (hα_ne : ∀ i, ∃ w ∈ D, α i w ≠ 0) {z : ℂ} (hzD : z ∈ D)
    {ψ : ℕ → ℕ} {r₀ : ℝ} (hψ_mono : StrictMono ψ) (hr₀ : 0 < r₀) (hr₀_sub : Metric.ball z r₀ ⊆ D)
    (hzero_free : ∀ m, ∀ w ∈ Metric.ball z r₀, (∑ j : Fin k, α j w * β j w ^ ψ m) ≠ 0)
    {jstar : Fin k} (hstrict : ∀ i : Fin k, i ≠ jstar → ‖β i z‖ < ‖β jstar z‖)
    (hroot : α jstar z = 0) : False := by
  classical
  have hα_punct : ∀ᶠ w in 𝓝[≠] z, α jstar w ≠ 0 := by
    rcases (hα_an jstar z hzD).eventually_eq_zero_or_eventually_ne_zero with hev0 | hpunct
    · exfalso
      obtain ⟨w, hwD, hwp⟩ := hα_ne jstar
      exact hwp ((hα_an jstar).eqOn_zero_of_preconnected_of_eventuallyEq_zero hD_conn hzD hev0 hwD)
    · exact hpunct
  obtain ⟨r₁, hr₁, hα_ne_ball⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hα_punct)
  obtain ⟨θ, r₂, hθ_pos, hθ_lt, hr₂, hr₂_sub, hdom_ball⟩ :=
    exists_nhds_strict_dominant hD_open hk β hβ_an hzD hstrict
  let r : ℝ := min r₀ (min r₁ r₂) / 2
  have hmin_pos : 0 < min r₀ (min r₁ r₂) := lt_min hr₀ (lt_min hr₁ hr₂)
  have hr_pos : 0 < r := half_pos hmin_pos
  have hr_lt₀ : r < r₀ := (half_lt_self hmin_pos).trans_le (min_le_left _ _)
  have hr_lt₁ : r < r₁ :=
    (half_lt_self hmin_pos).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr_lt₂ : r < r₂ :=
    (half_lt_self hmin_pos).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hcl_sub_D : Metric.closedBall z r ⊆ D := (Metric.closedBall_subset_ball hr_lt₀).trans hr₀_sub
  have hsphere_sub_D : Metric.sphere z r ⊆ D := Metric.sphere_subset_closedBall.trans hcl_sub_D
  have hsphere_ne : (Metric.sphere z r).Nonempty := ⟨z + (r : ℂ), by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]⟩
  obtain ⟨w_min, hw_min_mem, hw_min⟩ := (isCompact_sphere z r).exists_isMinOn hsphere_ne
    (f := fun w ↦ ‖α jstar w‖) ((hα_an jstar).continuousOn.norm.mono hsphere_sub_D)
  let δ : ℝ := ‖α jstar w_min‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (hα_ne_ball
    ((Metric.mem_sphere.mp hw_min_mem).trans_lt hr_lt₁) (ne_of_mem_sphere hw_min_mem hr_pos.ne'))
  obtain ⟨w_max, -, hw_max⟩ := (isCompact_sphere z r).exists_isMaxOn hsphere_ne
    (f := fun w ↦ ∑ i ∈ Finset.univ.erase jstar, ‖α i w‖)
    (continuousOn_fun_sum _ fun i _ ↦ (hα_an i).continuousOn.norm.mono hsphere_sub_D)
  let A : ℝ := 1 + ∑ i ∈ Finset.univ.erase jstar, ‖α i w_max‖
  have hpow_zero : Tendsto (fun m ↦ A * θ ^ ψ m) Filter.atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).comp
      hψ_mono.tendsto_atTop).const_mul A
  obtain ⟨m, hm⟩ := (hpow_zero.eventually (gt_mem_nhds hδ_pos)).exists
  let Gm : ℂ → ℂ := fun w ↦ ∑ i ∈ Finset.univ.erase jstar, α i w * (β i w / β jstar w) ^ ψ m
  have hGm_an : AnalyticOnNhd ℂ Gm (Metric.closedBall z r) := fun w hw ↦ by
    have hw_r₂ : w ∈ Metric.ball z r₂ := Metric.closedBall_subset_ball hr_lt₂ hw
    exact analyticAt_fun_sum _ fun i _ ↦ (hα_an i w (hr₂_sub hw_r₂)).mul
      (((hβ_an i w (hr₂_sub hw_r₂)).div (hβ_an jstar w (hr₂_sub hw_r₂))
        (norm_pos_iff.mp (hdom_ball w hw_r₂).1)).pow (ψ m))
  have hsphere_lt : ∀ w ∈ Metric.sphere z r, ‖Gm w‖ < ‖α jstar w‖ := fun w hw ↦ by
    obtain ⟨hβw_pos, hdomw⟩ :=
      hdom_ball w (Metric.mem_ball.mpr ((Metric.mem_sphere.mp hw).trans_lt hr_lt₂))
    have hsum_le : ∑ i ∈ Finset.univ.erase jstar, ‖α i w‖ ≤ A := by
      have := (hw_max hw).out; dsimp [A]; linarith
    calc ‖Gm w‖
        ≤ ∑ i ∈ Finset.univ.erase jstar, ‖α i w‖ * ‖β i w / β jstar w‖ ^ ψ m :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_mul, norm_pow])
      _ ≤ ∑ i ∈ Finset.univ.erase jstar, ‖α i w‖ * θ ^ ψ m := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
            (by rw [norm_div, div_le_iff₀ hβw_pos]; exact (hdomw i hi).le) _) (norm_nonneg _)
      _ = (∑ i ∈ Finset.univ.erase jstar, ‖α i w‖) * θ ^ ψ m := (Finset.sum_mul _ _ _).symm
      _ ≤ A * θ ^ ψ m := mul_le_mul_of_nonneg_right hsum_le (pow_nonneg hθ_pos.le _)
      _ < δ := hm
      _ ≤ ‖α jstar w‖ := hw_min hw
  obtain ⟨w, hw_ball, hw_add⟩ := (TauCeti.rouche_add_exists_eq_zero_iff
    ((hα_an jstar).mono hcl_sub_D) hGm_an hsphere_lt).mp ⟨z, Metric.mem_ball_self hr_pos, hroot⟩
  have hβw_ne : β jstar w ≠ 0 :=
    norm_pos_iff.mp (hdom_ball w (Metric.ball_subset_ball hr_lt₂.le hw_ball)).1
  have heval_eq : (∑ j : Fin k, α j w * β j w ^ ψ m) = (α jstar w + Gm w) * β jstar w ^ ψ m := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jstar), add_mul, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hβw_ne)])
  exact hzero_free m w (Metric.ball_subset_ball hr_lt₀.le hw_ball)
    (by rw [heval_eq, hw_add, zero_mul])

private lemma exists_montel_root_limit_analytic {D : Set ℂ} {k : ℕ} (α β : Fin k → ℂ → ℂ)
    (hα_an : ∀ i, AnalyticOnNhd ℂ (α i) D) (hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) D)
    (z : ℂ) {r : ℝ} (hr_pos : 0 < r) (hclosed : Metric.closedBall z r ⊆ D)
    {ψ : ℕ → ℕ} (hψ_ge : ∀ m, 1 ≤ ψ m)
    (hzero_free : ∀ m, ∀ w ∈ Metric.ball z r, (∑ j : Fin k, α j w * β j w ^ ψ m) ≠ 0) :
    ∃ (G : ℕ → ℂ → ℂ) (φ : ℕ → ℕ) (g : ℂ → ℂ),
      (∀ m, Set.EqOn (fun w ↦ G m w ^ ψ m)
        (fun w ↦ ∑ j : Fin k, α j w * β j w ^ ψ m) (Metric.ball z r)) ∧
      StrictMono φ ∧ DifferentiableOn ℂ g (Metric.ball z r) ∧
      TendstoLocallyUniformlyOn (fun m ↦ G (φ m)) g Filter.atTop (Metric.ball z r) := by
  let U : Set ℂ := Metric.ball z r
  have hU_sub_D : U ⊆ D := Metric.ball_subset_closedBall.trans hclosed
  let f : ℕ → ℂ → ℂ := fun n w ↦ ∑ j : Fin k, α j w * β j w ^ n
  have hsc : IsSimplyConnected U := by
    have : ContractibleSpace U :=
      (convex_ball z r).contractibleSpace ⟨z, Metric.mem_ball_self hr_pos⟩
    exact SimplyConnectedSpace.ofContractible _
  have hroot_exists : ∀ m : ℕ, ∃ gm : ℂ → ℂ,
      DifferentiableOn ℂ gm U ∧ Set.EqOn (fun w ↦ gm w ^ ψ m) (f (ψ m)) U := fun m ↦ by
    have hf_an : AnalyticOnNhd ℂ (f (ψ m)) U := fun w hw ↦
      analyticAt_fun_sum _ fun j _ ↦
        (hα_an j w (hU_sub_D hw)).mul ((hβ_an j w (hU_sub_D hw)).pow (ψ m))
    exact TauCeti.exists_differentiableOn_pow_eq hsc Metric.isOpen_ball hf_an.differentiableOn
      (by rintro ⟨w, hw, hw0⟩; exact hzero_free m w hw hw0) (by have := hψ_ge m; omega)
  choose G hG_diff hG_pow using hroot_exists
  obtain ⟨wα, -, hwα_max⟩ := (isCompact_closedBall z r).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hr_pos.le) (f := fun w ↦ ∑ l : Fin k, ‖α l w‖)
    (continuousOn_fun_sum _ fun l _ ↦ (hα_an l).continuousOn.norm.mono hclosed)
  obtain ⟨wβ, -, hwβ_max⟩ := (isCompact_closedBall z r).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hr_pos.le) (f := fun w ↦ ∑ l : Fin k, ‖β l w‖)
    (continuousOn_fun_sum _ fun l _ ↦ (hβ_an l).continuousOn.norm.mono hclosed)
  let Cα : ℝ := 1 + ∑ l : Fin k, ‖α l wα‖
  let Cβ : ℝ := 1 + ∑ l : Fin k, ‖β l wβ‖
  have hCα_ge : 1 ≤ Cα := by
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin k)))
      fun l _ ↦ norm_nonneg (α l wα)]
  have hCβ_ge : 1 ≤ Cβ := by
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin k)))
      fun l _ ↦ norm_nonneg (β l wβ)]
  let B : ℝ := Cα * Cβ
  have hG_bound : ∀ m : ℕ, ∀ w ∈ U, ‖G m w‖ ≤ B := by
    intro m w hw
    have hw_cl : w ∈ Metric.closedBall z r := Metric.ball_subset_closedBall hw
    have hsum_α : ∑ l : Fin k, ‖α l w‖ ≤ Cα := by have := (hwα_max hw_cl).out; dsimp [Cα]; linarith
    have h_each_β : ∀ l : Fin k, ‖β l w‖ ≤ Cβ := fun l ↦ by
      have h1 := Finset.single_le_sum (f := fun i ↦ ‖β i w‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ l)
      have h2 := (hwβ_max hw_cl).out; dsimp [Cβ]; linarith
    have hCβ_nn : 0 ≤ Cβ := zero_le_one.trans hCβ_ge
    have hpow_le : ‖G m w‖ ^ ψ m ≤ B ^ ψ m := by
      rw [← norm_pow, show G m w ^ ψ m = f (ψ m) w from hG_pow m hw]
      calc ‖f (ψ m) w‖
          ≤ ∑ l : Fin k, ‖α l w‖ * ‖β l w‖ ^ ψ m :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by rw [norm_mul, norm_pow])
        _ ≤ ∑ l : Fin k, ‖α l w‖ * Cβ ^ ψ m := Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h_each_β l) _)
              (norm_nonneg _)
        _ = (∑ l : Fin k, ‖α l w‖) * Cβ ^ ψ m := (Finset.sum_mul _ _ _).symm
        _ ≤ Cα * Cβ ^ ψ m := mul_le_mul_of_nonneg_right hsum_α (pow_nonneg hCβ_nn _)
        _ ≤ Cα ^ ψ m * Cβ ^ ψ m := mul_le_mul_of_nonneg_right
            (by simpa using pow_le_pow_right₀ hCα_ge (hψ_ge m)) (pow_nonneg hCβ_nn _)
        _ = B ^ ψ m := by rw [← mul_pow]
    exact le_of_pow_le_pow_left₀ (by have := hψ_ge m; omega)
      (mul_nonneg (zero_le_one.trans hCα_ge) hCβ_nn) hpow_le
  obtain ⟨φ, g, hφ_mono, hg_diff, hg_conv⟩ := TauCeti.montel Metric.isOpen_ball hG_diff
    (TauCeti.isLocallyBoundedOn_of_forall_norm_le hG_bound)
  exact ⟨G, φ, g, hG_pow, hφ_mono, hg_diff, hg_conv⟩

private lemma sokal_backward_case_one {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conn : IsPreconnected D) {k : ℕ} (α β : Fin k → ℂ → ℂ)
    (hα_an : ∀ i, AnalyticOnNhd ℂ (α i) D) (hβ_an : ∀ i, AnalyticOnNhd ℂ (β i) D)
    (hα_ne : ∀ i, ∃ w ∈ D, α i w ≠ 0)
    (hnondeg : ∀ i j, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 → ∃ w ∈ D, β i w ≠ ω * β j w)
    {z : ℂ} (hzD : z ∈ D) {ψ : ℕ → ℕ} {r₀ : ℝ} (hψ_mono : StrictMono ψ) (hψ_ge : ∀ m, 1 ≤ ψ m)
    (hr₀ : 0 < r₀) (hr₀_sub : Metric.ball z r₀ ⊆ D)
    (hzero_free : ∀ m, ∀ w ∈ Metric.ball z r₀, (∑ j : Fin k, α j w * β j w ^ ψ m) ≠ 0)
    {i₀ j₀ : Fin k} (hij₀ : i₀ ≠ j₀) (heq₀ : ‖β i₀ z‖ = ‖β j₀ z‖)
    (hmax₀ : ∀ l : Fin k, ‖β l z‖ ≤ ‖β i₀ z‖) : False := by
  classical
  let M : ℝ := ‖β i₀ z‖
  rcases eq_or_lt_of_le (norm_nonneg (β i₀ z)) with hM0 | hM_pos
  · have hall0 : ∀ l : Fin k, β l z = 0 := fun l ↦
      norm_eq_zero.mp (le_antisymm ((hmax₀ l).trans_eq hM0.symm) (norm_nonneg _))
    exact hzero_free 0 z (Metric.mem_ball_self hr₀)
      (by simp [hall0, zero_pow (by have := hψ_ge 0; omega : ψ 0 ≠ 0)])
  · let S : Finset (Fin k) := Finset.univ.filter fun l ↦ ‖β l z‖ = M
    have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq₀.symm⟩
    have hSne : S.Nonempty := ⟨i₀, hi₀S⟩
    have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    let m_sub : ℝ := Finset.univ.sup' huniv_ne fun l ↦ if l ∈ S then (0 : ℝ) else ‖β l z‖
    have hm_sub_nn : 0 ≤ m_sub := by
      simpa [hi₀S] using Finset.le_sup' (fun l ↦ if l ∈ S then (0 : ℝ) else ‖β l z‖)
        (Finset.mem_univ i₀)
    have hm_sub_lt : m_sub < M := by
      rw [Finset.sup'_lt_iff huniv_ne]
      intro l _; by_cases hlS : l ∈ S
      · simp only [hlS, ↓reduceIte]; exact hM_pos
      · simp only [hlS, ↓reduceIte]
        exact lt_of_le_of_ne (hmax₀ l) fun h ↦ hlS (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
    let M' : ℝ := (m_sub + M) / 2
    let M₁ : ℝ := (M' + M) / 2
    have hM'_pos : 0 < M' := by dsimp [M']; linarith
    have hM₁_gt : M' < M₁ := by dsimp [M', M₁]; linarith
    have hM₁_pos : 0 < M₁ := hM'_pos.trans hM₁_gt
    have hev_S : ∀ᶠ w in 𝓝 z, ∀ l ∈ S, M₁ < ‖β l w‖ := by
      rw [Finset.eventually_all]
      refine fun l hl ↦ (hβ_an l z hzD).continuousAt.norm.eventually (lt_mem_nhds ?_)
      dsimp only; rw [(Finset.mem_filter.mp hl).2]; dsimp [M', M₁]; linarith
    have hev_Sc : ∀ᶠ w in 𝓝 z, ∀ l ∉ S, ‖β l w‖ < M' := by
      have : ∀ᶠ w in 𝓝 z, ∀ l ∈ Sᶜ, ‖β l w‖ < M' := by
        rw [Finset.eventually_all]
        refine fun l hl ↦ (hβ_an l z hzD).continuousAt.norm.eventually (gt_mem_nhds ?_)
        have hle : ‖β l z‖ ≤ m_sub := by
          simpa [Finset.mem_compl.mp hl] using Finset.le_sup'
            (fun i ↦ if i ∈ S then (0 : ℝ) else ‖β i z‖) (Finset.mem_univ l)
        dsimp [M']; linarith
      exact this.mono fun w hw l hl ↦ hw l (Finset.mem_compl.mpr hl)
    obtain ⟨r₁, hr₁, hsep_ball⟩ := Metric.eventually_nhds_iff.mp (hev_S.and hev_Sc)
    let r : ℝ := min r₀ r₁ / 2
    have hr_pos : 0 < r := half_pos (lt_min hr₀ hr₁)
    have hr_lt₀ : r < r₀ := (half_lt_self (lt_min hr₀ hr₁)).trans_le (min_le_left _ _)
    have hr_lt₁ : r < r₁ := (half_lt_self (lt_min hr₀ hr₁)).trans_le (min_le_right _ _)
    let U : Set ℂ := Metric.ball z r
    have hU_sub_D : U ⊆ D := (Metric.ball_subset_ball hr_lt₀.le).trans hr₀_sub
    have hz_U : z ∈ U := Metric.mem_ball_self hr_pos
    have hS_lower : ∀ l ∈ S, ∀ w ∈ U, M₁ < ‖β l w‖ :=
      fun l hl w hw ↦ (hsep_ball ((Metric.mem_ball.mp hw).trans hr_lt₁)).1 l hl
    have hSc_upper : ∀ l ∉ S, ∀ w ∈ U, ‖β l w‖ < M' :=
      fun l hl w hw ↦ (hsep_ball ((Metric.mem_ball.mp hw).trans hr_lt₁)).2 l hl
    obtain ⟨G, φ, g, hG_pow, hφ_mono, hg_diff, hg_conv⟩ :=
      exists_montel_root_limit_analytic α β hα_an hβ_an z hr_pos
        ((Metric.closedBall_subset_ball hr_lt₀).trans hr₀_sub)
        hψ_ge fun m w hw ↦ hzero_free m w (Metric.ball_subset_ball hr_lt₀.le hw)
    let tiePairs : Finset (Fin k × Fin k) := (S ×ˢ S).filter fun p ↦ p.1 ≠ p.2
    let D₀ : Set ℂ := (⋂ l ∈ (Finset.univ : Finset (Fin k)), {w ∈ D | α l w ≠ 0}) ∩
        ⋂ p ∈ tiePairs, {w ∈ D | ‖β p.1 w‖ ≠ ‖β p.2 w‖}
    have hD₀_meets : MeetsBallsIn U D₀ := by
      refine (meetsBallsIn_biInter Finset.univ fun l _ ↦
        meetsBallsIn_analytic_ne_zero hD_open hD_conn hU_sub_D (hα_an l) (hα_ne l)).inter
          (meetsBallsIn_biInter tiePairs fun p hp ↦ ?_)
      have hp_mem := Finset.mem_filter.mp hp
      have hp2_ne : ∃ w ∈ D, β p.2 w ≠ 0 := ⟨z, hzD, norm_pos_iff.mp <| by
        rw [(Finset.mem_filter.mp (Finset.mem_product.mp hp_mem.1).2).2]; exact hM_pos⟩
      exact meetsBallsIn_norm_analytic_ne hD_open hD_conn hU_sub_D (hβ_an p.1) (hβ_an p.2)
        hp2_ne (hnondeg p.1 p.2 hp_mem.2)
    let Φ : ℂ → ℝ := fun w ↦ S.sup' hSne fun l ↦ ‖β l w‖
    have hg_eq_on_D₀ : ∀ w ∈ U ∩ D₀, ‖g w‖ = Φ w := by
      intro w ⟨hwU, hwD_α, hwD_pair⟩
      obtain ⟨jstar, hjstarS, hjstar_max⟩ := Finset.exists_max_image S (fun l ↦ ‖β l w‖) hSne
      dsimp only [Φ]
      rw [le_antisymm ((Finset.sup'_le_iff hSne _).mpr hjstar_max)
        (Finset.le_sup' (fun l ↦ ‖β l w‖) hjstarS)]
      have hdom_w : ∀ l : Fin k, l ≠ jstar → ‖β l w‖ < ‖β jstar w‖ := fun l hlj ↦ by
        by_cases hlS : l ∈ S
        · have hp_mem : (l, jstar) ∈ tiePairs := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hlS, hjstarS⟩, hlj⟩
          exact lt_of_le_of_ne (hjstar_max l hlS) ((mem_iInter₂.mp hwD_pair) (l, jstar) hp_mem).2
        · exact (hSc_upper l hlS w hwU).trans (hM₁_gt.trans (hS_lower jstar hjstarS w hwU))
      exact norm_limit_eq_of_unique_dominant α β w (hψ_mono.comp hφ_mono).tendsto_atTop
        (hg_conv.tendsto_at hwU).norm (fun m ↦ hG_pow (φ m) hwU)
        ((mem_iInter₂.mp hwD_α) jstar (Finset.mem_univ _)).2
        (hM₁_pos.trans (hS_lower jstar hjstarS w hwU)) hdom_w
    have hg_eq_Φ : ∀ w ∈ U, ‖g w‖ = Φ w :=
      eqOn_of_meetsBallsIn Metric.isOpen_ball hD₀_meets hg_diff.continuousOn.norm
        (continuousOn_fun_sup' hSne fun l _ ↦ (hβ_an l).continuousOn.norm.mono hU_sub_D)
        hg_eq_on_D₀
    have hg_ne_zero : ∀ w ∈ U, g w ≠ 0 := fun w hw ↦ norm_pos_iff.mp <| by
      rw [hg_eq_Φ w hw]
      dsimp only [Φ]
      exact (hM₁_pos.trans (hS_lower i₀ hi₀S w hw)).trans_le
        (Finset.le_sup' (fun l ↦ ‖β l w‖) hi₀S)
    have hΦ_z : Φ z = M := le_antisymm
      ((Finset.sup'_le_iff hSne _).mpr fun l hl ↦ ((Finset.mem_filter.mp hl).2).le)
      ((Finset.le_sup' (fun l ↦ ‖β l z‖) hi₀S).trans_eq' rfl)
    have hconst_of_mem : ∀ l ∈ S, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ w ∈ U, β l w = c * g w := fun l hlS ↦ by
      let q : ℂ → ℂ := fun w ↦ β l w / g w
      have hq_diff : DifferentiableOn ℂ q U :=
        ((hβ_an l).mono hU_sub_D).differentiableOn.div hg_diff hg_ne_zero
      have hq_z : ‖q z‖ = 1 := by
        rw [norm_div, (Finset.mem_filter.mp hlS).2, hg_eq_Φ z hz_U, hΦ_z, div_self hM_pos.ne']
      have hq_eq : Set.EqOn q (Function.const ℂ (q z)) U :=
        Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball z r).isPreconnected
          Metric.isOpen_ball hq_diff hz_U fun w hw ↦ by
            change ‖q w‖ ≤ ‖q z‖
            rw [hq_z, norm_div, div_le_one (norm_pos_iff.mpr (hg_ne_zero w hw)), hg_eq_Φ w hw]
            exact Finset.le_sup' (fun i ↦ ‖β i w‖) hlS
      exact ⟨q z, hq_z, fun w hw ↦ by
        rw [← div_mul_cancel₀ (β l w) (hg_ne_zero w hw), show β l w / g w = q z from hq_eq hw]⟩
    obtain ⟨c₁, hc₁_norm, hc₁_eq⟩ := hconst_of_mem i₀ hi₀S
    obtain ⟨c₂, hc₂_norm, hc₂_eq⟩ := hconst_of_mem j₀ hj₀S
    let ω : ℂ := c₁ / c₂
    have hc₂_ne : c₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hc₂_norm]; exact one_ne_zero)
    have hev_eq : β i₀ =ᶠ[𝓝 z] fun w ↦ ω * β j₀ w := by
      filter_upwards [Metric.ball_mem_nhds z hr_pos] with w hw
      rw [hc₁_eq w hw, hc₂_eq w hw, ← mul_assoc, div_mul_cancel₀ _ hc₂_ne]
    obtain ⟨w, hwD, hw_ne⟩ := hnondeg i₀ j₀ hij₀ ω (by rw [norm_div, hc₁_norm, hc₂_norm, div_one])
    exact hw_ne ((hβ_an i₀).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const.mul (hβ_an j₀)) hD_conn hzD hev_eq hwD)

/-! ### Repaired Sokal Theorem 1.5 and verbatim counterexamples -/

/-- **Sokal's Theorem 1.5 (repaired).** Let `D ⊆ ℂ` be open and connected, `n ≥ 2`, and let
`α, β : Fin n → ℂ → ℂ` be analytic on `D` such that each `α k` is not identically zero on `D` and
no two distinct `β i, β j` satisfy `β i = ω * β j` on `D` for a unimodular constant `ω`. For
`f m z = ∑ k, α k z * β k z ^ m` on `D`, `liminfZeroSet D f = limsupZeroSet D f`, and a point
`z ∈ D` lies in `limZeroSet D f` if and only if either at least two indices attain the maximum
modulus `‖β k z‖` (with no restriction that their `α` coefficients be nonzero), or a unique index
`i` strictly dominates all other moduli `‖β k z‖` and satisfies `α i z = 0`. -/
theorem sokal_zeroLimit {D : Set ℂ} (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    {n : ℕ} (hn : 2 ≤ n) (α β : Fin n → ℂ → ℂ)
    (hα_an : ∀ k, AnalyticOnNhd ℂ (α k) D) (hβ_an : ∀ k, AnalyticOnNhd ℂ (β k) D)
    (hα_ne : ∀ k, ∃ z ∈ D, α k z ≠ 0)
    (hnondeg : ∀ i j, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 → ∃ z ∈ D, β i z ≠ ω * β j z)
    {f : ℕ → ℂ → ℂ} (hf : ∀ m z, z ∈ D → f m z = ∑ k : Fin n, α k z * β k z ^ m) :
    liminfZeroSet D f = limsupZeroSet D f ∧
      ∀ z ∈ D, z ∈ limZeroSet D f ↔
        (∃ i j : Fin n, i ≠ j ∧ ‖β i z‖ = ‖β j z‖ ∧ ∀ k : Fin n, ‖β k z‖ ≤ ‖β i z‖) ∨
        (∃ i : Fin n, (∀ k : Fin n, k ≠ i → ‖β k z‖ < ‖β i z‖) ∧ α i z = 0) := by
  let gSeq : ℕ → ℂ → ℂ := fun m w ↦ ∑ k : Fin n, α k w * β k w ^ m
  have hzero_eq : ∀ m, zeroSetIn D (f m) = zeroSetIn D (gSeq m) := fun m ↦ by
    ext w; simp only [mem_zeroSetIn_iff]; exact and_congr_right fun hwD ↦ by simp [gSeq, hf m w hwD]
  have hlimsup_eq : limsupZeroSet D f = limsupZeroSet D gSeq := by
    ext w; simp only [mem_limsupZeroSet_iff, hzero_eq]
  have hliminf_eq : liminfZeroSet D f = liminfZeroSet D gSeq := by
    ext w; simp only [mem_liminfZeroSet_iff, hzero_eq]
  have hchar : ∀ z ∈ D,
      (z ∈ limsupZeroSet D gSeq →
        (∃ i j : Fin n, i ≠ j ∧ ‖β i z‖ = ‖β j z‖ ∧ ∀ k : Fin n, ‖β k z‖ ≤ ‖β i z‖) ∨
        (∃ i : Fin n, (∀ k : Fin n, k ≠ i → ‖β k z‖ < ‖β i z‖) ∧ α i z = 0)) ∧
      ((∃ i j : Fin n, i ≠ j ∧ ‖β i z‖ = ‖β j z‖ ∧ ∀ k : Fin n, ‖β k z‖ ≤ ‖β i z‖) ∨
        (∃ i : Fin n, (∀ k : Fin n, k ≠ i → ‖β k z‖ < ‖β i z‖) ∧ α i z = 0) →
        z ∈ liminfZeroSet D gSeq) := by
    intro z hzD
    refine ⟨fun hz_sup ↦ by_contra fun hnot ↦
        sokal_forward hD_open hn α β hα_an hβ_an hzD hnot hz_sup,
      fun hrhs ↦ by_contra fun hznot ↦ ?_⟩
    obtain ⟨ψ, r₀, hψ_mono, hψ_ge, hr₀, hr₀_sub, hzero_free⟩ :=
      extract_zero_free_ball_of_not_mem_liminfZeroSet hD_open hzD hznot
    rcases hrhs with ⟨i₀, j₀, hij₀, heq₀, hmax₀⟩ | ⟨jstar, hstrict, hroot⟩
    · exact sokal_backward_case_one hD_open hD_conn α β hα_an hβ_an hα_ne hnondeg hzD
        hψ_mono hψ_ge hr₀ hr₀_sub hzero_free hij₀ heq₀ hmax₀
    · exact sokal_backward_case_two hD_open hD_conn hn α β hα_an hβ_an hα_ne hzD
        hψ_mono hr₀ hr₀_sub hzero_free hstrict hroot
  have heq_sets : liminfZeroSet D f = limsupZeroSet D f := by
    refine Subset.antisymm (liminfZeroSet_subset_limsupZeroSet D f) fun z hz ↦ ?_
    have hzD : z ∈ D := (mem_limsupZeroSet_iff.mp hz).1
    rw [hlimsup_eq] at hz; rw [hliminf_eq]
    exact (hchar z hzD).2 ((hchar z hzD).1 hz)
  refine ⟨heq_sets, fun z hzD ↦ ?_⟩
  rw [limZeroSet_def, hliminf_eq]
  exact ⟨fun hz ↦ (hchar z hzD).1 (hlimsup_eq ▸ heq_sets ▸ hliminf_eq.symm ▸ hz), (hchar z hzD).2⟩

/-- Counterexample to the extraneous `α i z* ≠ 0 ∧ α j z* ≠ 0` restriction in bullet 1 of the
verbatim statement of `\ref{t6.0}` (lines 2979–2993 of the source preprint). With `α = ![id, id]`
and `β = ![z ↦ z + 1, z ↦ z - 1]` on `ℂ`, all hypotheses of Sokal's theorem hold, and
`0 ∈ liminfZeroSet Set.univ f ∩ limsupZeroSet Set.univ f`, yet bullet 1 (with `α ≠ 0`) and
bullet 2 both fail at `0`. -/
theorem t6_0_verbatim_counterexample_alpha_zero_at_tie :
    let α : Fin 2 → ℂ → ℂ := ![fun z ↦ z, fun z ↦ z]
    let β : Fin 2 → ℂ → ℂ := ![fun z ↦ z + 1, fun z ↦ z - 1]
    let f : ℕ → ℂ → ℂ := fun m z ↦ ∑ k : Fin 2, α k z * β k z ^ m
    (∀ k, AnalyticOnNhd ℂ (α k) Set.univ) ∧
      (∀ k, AnalyticOnNhd ℂ (β k) Set.univ) ∧
      (∀ k, ∃ z ∈ (Set.univ : Set ℂ), α k z ≠ 0) ∧
      (∀ k, ∃ z ∈ (Set.univ : Set ℂ), β k z ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 → ∃ z ∈ (Set.univ : Set ℂ), β i z ≠ ω * β j z) ∧
      (0 : ℂ) ∈ liminfZeroSet Set.univ f ∧
      (0 : ℂ) ∈ limsupZeroSet Set.univ f ∧
      ¬ ((∃ i j : Fin 2, i ≠ j ∧ ‖β i 0‖ = ‖β j 0‖ ∧
            (∀ k : Fin 2, ‖β k 0‖ ≤ ‖β i 0‖) ∧ α i 0 ≠ 0 ∧ α j 0 ≠ 0) ∨
          (∃ i : Fin 2, (∀ k : Fin 2, k ≠ i → ‖β k 0‖ < ‖β i 0‖) ∧ α i 0 = 0)) := by
  intro α β f
  have hα_an : ∀ k, AnalyticOnNhd ℂ (α k) Set.univ := fun k ↦ by
    fin_cases k <;> exact analyticOnNhd_id
  have hβ_an : ∀ k, AnalyticOnNhd ℂ (β k) Set.univ := fun k ↦ by
    fin_cases k <;> [exact analyticOnNhd_id.add analyticOnNhd_const;
      exact analyticOnNhd_id.sub analyticOnNhd_const]
  have hα_ne : ∀ k, ∃ z ∈ (Set.univ : Set ℂ), α k z ≠ 0 :=
    fun k ↦ ⟨1, trivial, by fin_cases k <;> simp [α]⟩
  have hβ_ne : ∀ k, ∃ z ∈ (Set.univ : Set ℂ), β k z ≠ 0 :=
    fun k ↦ ⟨2, trivial, by fin_cases k <;> (dsimp [β]; norm_num)⟩
  have hnondeg : ∀ i j, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 →
      ∃ z ∈ (Set.univ : Set ℂ), β i z ≠ ω * β j z := by
    intro i j hij ω hω
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨-1, trivial, fun h ↦ by
        have hn := congrArg norm h; simp [β, hω] at hn; norm_num at hn⟩
    · exact ⟨1, trivial, fun h ↦ by
        have hn := congrArg norm h; simp [β, hω] at hn; norm_num at hn⟩
    · exact absurd rfl hij
  have h0_inf : (0 : ℂ) ∈ liminfZeroSet Set.univ f := mem_liminfZeroSet_iff.mpr ⟨trivial,
    fun r hr ↦ ⟨0, fun m _ ↦ ⟨0, Metric.mem_ball_self hr,
      mem_zeroSetIn_iff.mpr ⟨trivial, by simp [f, α]⟩⟩⟩⟩
  refine ⟨hα_an, hβ_an, hα_ne, hβ_ne, hnondeg, h0_inf,
    liminfZeroSet_subset_limsupZeroSet Set.univ f h0_inf, ?_⟩
  rintro (⟨i, _, _, _, _, hiα, _⟩ | ⟨i, hstrict, _⟩)
  · fin_cases i <;> simp [α] at hiα
  · fin_cases i <;> [have := hstrict 1 (by decide); have := hstrict 0 (by decide)] <;>
      simp [β] at this

/-- Counterexample showing that omitting `α_k ≢ 0` makes the verbatim statement of `\ref{t6.0}`
(lines 2979–2993 of the source preprint) false: with `α = ![0, 1]`, `β = ![2, 1]`, and `f m z = 1`,
all verbatim hypotheses hold, `liminfZeroSet Set.univ f = limsupZeroSet Set.univ f = ∅`, yet
bullet 2 holds at `0` (`i = 0`). -/
theorem t6_0_verbatim_counterexample_identically_zero_alpha :
    let α : Fin 2 → ℂ → ℂ := ![fun _ ↦ 0, fun _ ↦ 1]
    let β : Fin 2 → ℂ → ℂ := ![fun _ ↦ 2, fun _ ↦ 1]
    let f : ℕ → ℂ → ℂ := fun _ _ ↦ 1
    (∀ k, AnalyticOnNhd ℂ (α k) Set.univ) ∧
      (∀ k, AnalyticOnNhd ℂ (β k) Set.univ) ∧
      (∀ k, ∃ z ∈ (Set.univ : Set ℂ), β k z ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 → ∃ z ∈ (Set.univ : Set ℂ), β i z ≠ ω * β j z) ∧
      (∀ m z, z ∈ (Set.univ : Set ℂ) → f m z = ∑ k : Fin 2, α k z * β k z ^ m) ∧
      liminfZeroSet Set.univ f = ∅ ∧
      limsupZeroSet Set.univ f = ∅ ∧
      (∃ i : Fin 2, (∀ k : Fin 2, k ≠ i → ‖β k 0‖ < ‖β i 0‖) ∧ α i 0 = 0) := by
  intro α β f
  have hα_an : ∀ k, AnalyticOnNhd ℂ (α k) Set.univ := fun k ↦ by
    fin_cases k <;> exact analyticOnNhd_const
  have hβ_an : ∀ k, AnalyticOnNhd ℂ (β k) Set.univ := fun k ↦ by
    fin_cases k <;> exact analyticOnNhd_const
  have hβ_ne : ∀ k, ∃ z ∈ (Set.univ : Set ℂ), β k z ≠ 0 :=
    fun k ↦ ⟨0, trivial, by fin_cases k <;> norm_num [β]⟩
  have hnondeg : ∀ i j, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 →
      ∃ z ∈ (Set.univ : Set ℂ), β i z ≠ ω * β j z := by
    intro i j hij ω hω
    refine ⟨0, trivial, fun heq ↦ ?_⟩
    have hnorm := congrArg norm heq
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | simp [β, hω] at hnorm
  have hf_eq : ∀ m z, z ∈ (Set.univ : Set ℂ) → f m z = ∑ k : Fin 2, α k z * β k z ^ m :=
    fun m z _ ↦ by simp [f, α, β, Fin.sum_univ_two]
  have hzero_emp : ∀ m, zeroSetIn Set.univ (f m) = ∅ := fun m ↦ by ext w; simp [f]
  have hinf_emp : liminfZeroSet Set.univ f = ∅ := by
    ext w; simp only [mem_liminfZeroSet_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ h; obtain ⟨N, hN⟩ := h 1 zero_lt_one; obtain ⟨x, _, hx⟩ := hN (N + 1) (by omega)
    rw [hzero_emp (N + 1)] at hx; exact hx
  have hsup_emp : limsupZeroSet Set.univ f = ∅ := by
    ext w; simp only [mem_limsupZeroSet_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ h; obtain ⟨m, _, x, _, hx⟩ := h 1 zero_lt_one 0
    rw [hzero_emp m] at hx; exact hx
  refine ⟨hα_an, hβ_an, hβ_ne, hnondeg, hf_eq, hinf_emp, hsup_emp,
    ⟨0, fun k hk ↦ ?_, by simp [α]⟩⟩
  fin_cases k <;> [exact absurd rfl hk; norm_num [β]]

/-- Counterexample showing that omitting `n ≥ 2` makes the verbatim statement of `\ref{t6.0}`
(lines 2979–2993 of the source preprint) false: with `n = 1`, `α = ![1]`, `β = ![id]`, and
`f m z = z ^ m`, every explicit hypothesis of `\ref{t6.0}` holds (including `α_k ≢ 0`,
`β_k ≢ 0`, and nondegeneracy), and `0 ∈ liminfZeroSet Set.univ f ∩ limsupZeroSet Set.univ f`,
yet neither bullet 1 nor bullet 2 holds at `0`. -/
theorem t6_0_verbatim_counterexample_n_eq_one :
    let α : Fin 1 → ℂ → ℂ := ![fun _ ↦ 1]
    let β : Fin 1 → ℂ → ℂ := ![fun z ↦ z]
    let f : ℕ → ℂ → ℂ := fun m z ↦ ∑ k : Fin 1, α k z * β k z ^ m
    (∀ k, AnalyticOnNhd ℂ (α k) Set.univ) ∧
      (∀ k, AnalyticOnNhd ℂ (β k) Set.univ) ∧
      (∀ k, ∃ z ∈ (Set.univ : Set ℂ), α k z ≠ 0) ∧
      (∀ k, ∃ z ∈ (Set.univ : Set ℂ), β k z ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 → ∃ z ∈ (Set.univ : Set ℂ), β i z ≠ ω * β j z) ∧
      (0 : ℂ) ∈ liminfZeroSet Set.univ f ∧
      (0 : ℂ) ∈ limsupZeroSet Set.univ f ∧
      ¬ ((∃ i j : Fin 1, i ≠ j ∧ ‖β i 0‖ = ‖β j 0‖ ∧
            (∀ k : Fin 1, ‖β k 0‖ ≤ ‖β i 0‖) ∧ α i 0 ≠ 0 ∧ α j 0 ≠ 0) ∨
          (∃ i : Fin 1, (∀ k : Fin 1, k ≠ i → ‖β k 0‖ < ‖β i 0‖) ∧ α i 0 = 0)) := by
  intro α β f
  have hα_an : ∀ k, AnalyticOnNhd ℂ (α k) Set.univ := fun k ↦ by
    fin_cases k; exact analyticOnNhd_const
  have hβ_an : ∀ k, AnalyticOnNhd ℂ (β k) Set.univ := fun k ↦ by
    fin_cases k; exact analyticOnNhd_id
  have hα_ne : ∀ k, ∃ z ∈ (Set.univ : Set ℂ), α k z ≠ 0 :=
    fun k ↦ ⟨0, trivial, by fin_cases k; simp [α]⟩
  have hβ_ne : ∀ k, ∃ z ∈ (Set.univ : Set ℂ), β k z ≠ 0 :=
    fun k ↦ ⟨1, trivial, by fin_cases k; simp [β]⟩
  have hnondeg : ∀ i j : Fin 1, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 →
      ∃ z ∈ (Set.univ : Set ℂ), β i z ≠ ω * β j z := fun i j hij _ _ ↦ by
    fin_cases i; fin_cases j
    exact absurd rfl hij
  have h0_inf : (0 : ℂ) ∈ liminfZeroSet Set.univ f := mem_liminfZeroSet_iff.mpr ⟨trivial,
    fun r hr ↦ ⟨0, fun m hm ↦ ⟨0, Metric.mem_ball_self hr, mem_zeroSetIn_iff.mpr
      ⟨trivial, by simp [f, α, β, zero_pow (by omega : m ≠ 0)]⟩⟩⟩⟩
  refine ⟨hα_an, hβ_an, hα_ne, hβ_ne, hnondeg, h0_inf,
    liminfZeroSet_subset_limsupZeroSet Set.univ f h0_inf, ?_⟩
  rintro (⟨i, j, hij, _⟩ | ⟨i, _, hiα⟩)
  · fin_cases i; fin_cases j; exact hij rfl
  · fin_cases i; simp [α] at hiα

end Papers.arxiv_2305_05130
