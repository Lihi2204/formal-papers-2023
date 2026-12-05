module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Castillo-Felisola, Bastian Grez, Jose
   Perdiguero, Aureliano Skirzewski, "Inflationary scenarios in an effective polynomial affine
   model of gravity", arXiv:2312.07312 (v1), https://arxiv.org/abs/2312.07312. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07312.VacuumParallel

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# FRW Vacuum Cosmologies with Parallel Ricci Tensor (`sec:parallel-R`, Table 1)

Formalization of the FRW reduction of the vacuum parallel-Ricci equations in Section 3.1.2
(`sec:parallel-R`, `aff_inflation.tex:382-431`) of *Inflationary scenarios in an effective
polynomial affine model of gravity* (`arXiv:2312.07312v1`) under standard Lean axioms: FRW
equivalence `eq:a-parallel-ricci`, global manifold bridge, all 6 valid and 3 impossible Table 1
entries, refutations of `κ = -1` uniqueness (`:398`) and `κ = 0 ⇒ a = 0` (`:427`), and the
general hyperbolic sine solution (`eq:a-sol-parallel-ricci`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2312_07312

/-! ### Private Calculus Helpers -/

private lemma contDiffAt_two_derivs {a : ℝ → ℝ} {t : ℝ} (ha : ContDiffAt ℝ 2 a t) :
    HasDerivAt a (deriv a t) t ∧ HasDerivAt (deriv a) (deriv (deriv a) t) t ∧
      ContinuousAt a t := by
  have hd0 := ha.differentiableAt (by simp)
  have hd1 := (ha.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  exact ⟨hd0.hasDerivAt, hd1.hasDerivAt, hd0.continuousAt⟩

private lemma contDiffAt_three_derivs {a : ℝ → ℝ} {t : ℝ} (ha : ContDiffAt ℝ 3 a t) :
    HasDerivAt a (deriv a t) t ∧ HasDerivAt (deriv a) (deriv (deriv a) t) t ∧
      HasDerivAt (deriv (deriv a)) (deriv (deriv (deriv a)) t) t ∧ ContinuousAt a t := by
  obtain ⟨h0, h1, hc⟩ := contDiffAt_two_derivs (ha.of_le (by norm_num))
  have hd2 := ((ha.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
    (by norm_num)).differentiableAt (by simp)
  exact ⟨h0, h1, hd2.hasDerivAt, hc⟩

private lemma frw_h_g_derivs {a : ℝ → ℝ} {t : ℝ} (ha : ContDiffAt ℝ 3 a t) (ha_ne : a t ≠ 0) :
    deriv (fun s ↦ deriv a s / a s) t =
        (deriv (deriv a) t * a t - deriv a t ^ 2) / a t ^ 2 ∧
      deriv (fun s ↦ deriv (fun r ↦ deriv a r / a r) s) t +
          2 * (deriv a t / a t) * deriv (fun s ↦ deriv a s / a s) t =
        deriv (fun s ↦ deriv (deriv a) s / a s) t ∧
      deriv (fun s ↦ a s * deriv a s) t = deriv a t ^ 2 + a t * deriv (deriv a) t ∧
      deriv (deriv (fun s ↦ a s * deriv a s)) t =
        3 * deriv a t * deriv (deriv a) t + a t * deriv (deriv (deriv a)) t := by
  obtain ⟨h0, h1, h2, hc⟩ := contDiffAt_three_derivs ha
  have hdiv : HasDerivAt (fun s ↦ deriv a s / a s)
      ((deriv (deriv a) t * a t - deriv a t * deriv a t) / a t ^ 2) t := h1.fun_div h0 ha_ne
  have hmul : HasDerivAt (fun s ↦ a s * deriv a s)
      (deriv a t * deriv a t + a t * deriv (deriv a) t) t := h0.fun_mul h1
  have ha_ev : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 3 a s := ha.eventually (by simp)
  have hdh_ev : deriv (fun s ↦ deriv a s / a s) =ᶠ[𝓝 t]
      fun s ↦ deriv (deriv a) s / a s - (deriv a s / a s) ^ 2 := by
    filter_upwards [ha_ev, hc.eventually_ne ha_ne] with s hs_cd hs_ne
    obtain ⟨hs0, hs1, _, _⟩ := contDiffAt_three_derivs hs_cd
    rw [(hs1.fun_div hs0 hs_ne).deriv]; field_simp [hs_ne]
  have hdg_ev : deriv (fun s ↦ a s * deriv a s) =ᶠ[𝓝 t]
      fun s ↦ deriv a s ^ 2 + a s * deriv (deriv a) s := by
    filter_upwards [ha_ev] with s hs_cd
    obtain ⟨hs0, hs1, _, _⟩ := contDiffAt_three_derivs hs_cd
    rw [(hs0.fun_mul hs1).deriv]; ring
  have hd_sub : HasDerivAt (fun s ↦ deriv (deriv a) s / a s - (deriv a s / a s) ^ 2)
      ((deriv (deriv (deriv a)) t * a t - deriv (deriv a) t * deriv a t) / a t ^ 2 -
        2 * (deriv a t / a t) ^ 1 * deriv (fun s ↦ deriv a s / a s) t) t := by
    convert (h2.fun_div h0 ha_ne).fun_sub (hdiv.pow 2) using 1
    rw [hdiv.deriv]; norm_num
  have hd_g2 : HasDerivAt (fun s ↦ deriv a s ^ 2 + a s * deriv (deriv a) s)
      (2 * deriv a t ^ 1 * deriv (deriv a) t +
        (deriv a t * deriv (deriv a) t + a t * deriv (deriv (deriv a)) t)) t := by
    convert (h1.pow 2).fun_add (h0.fun_mul h2)
  refine ⟨by rw [hdiv.deriv]; ring, ?_, by rw [hmul.deriv]; ring, ?_⟩
  · rw [hdh_ev.deriv_eq, hd_sub.deriv, hdiv.deriv, (h2.fun_div h0 ha_ne).deriv]
    field_simp [ha_ne]; ring
  · rw [hdg_ev.deriv_eq, hd_g2.deriv]; ring

private lemma deriv_mul_exp (c k : ℝ) :
    deriv (fun s ↦ c * Real.exp (k * s)) = fun s ↦ c * k * Real.exp (k * s) := funext fun s ↦
  HasDerivAt.deriv (by
    convert (((Real.hasDerivAt_exp (k * s)).comp s
      ((hasDerivAt_id' s).const_mul k)).const_mul c) using 1
    · ext y; simp only [Function.comp_def]
    · ring)

private lemma deriv_mul_sinh (c k t₀ : ℝ) :
    deriv (fun s ↦ c * Real.sinh (k * (s - t₀))) =
      fun s ↦ c * k * Real.cosh (k * (s - t₀)) := funext fun s ↦
  HasDerivAt.deriv (by
    convert (((Real.hasDerivAt_sinh (k * (s - t₀))).comp s
      (((hasDerivAt_id' s).sub_const t₀).const_mul k)).const_mul c) using 1
    · ext y; simp only [Function.comp_def]
    · ring)

private lemma deriv_mul_cosh (c k t₀ : ℝ) :
    deriv (fun s ↦ c * Real.cosh (k * (s - t₀))) =
      fun s ↦ c * k * Real.sinh (k * (s - t₀)) := funext fun s ↦
  HasDerivAt.deriv (by
    convert (((Real.hasDerivAt_cosh (k * (s - t₀))).comp s
      (((hasDerivAt_id' s).sub_const t₀).const_mul k)).const_mul c) using 1
    · ext y; simp only [Function.comp_def]
    · ring)

private lemma deriv_mul_sin (c k t₀ : ℝ) :
    deriv (fun s ↦ c * Real.sin (k * (s - t₀))) =
      fun s ↦ c * k * Real.cos (k * (s - t₀)) := funext fun s ↦
  HasDerivAt.deriv (by
    convert (((Real.hasDerivAt_sin (k * (s - t₀))).comp s
      (((hasDerivAt_id' s).sub_const t₀).const_mul k)).const_mul c) using 1
    · ext y; simp only [Function.comp_def]
    · ring)

private lemma deriv_mul_cos (c k t₀ : ℝ) :
    deriv (fun s ↦ c * Real.cos (k * (s - t₀))) =
      fun s ↦ -(c * k * Real.sin (k * (s - t₀))) := funext fun s ↦
  HasDerivAt.deriv (by
    convert (((Real.hasDerivAt_cos (k * (s - t₀))).comp s
      (((hasDerivAt_id' s).sub_const t₀).const_mul k)).const_mul c) using 1
    · ext y; simp only [Function.comp_def]
    · ring)

/-! ### FRW Parallel Ricci Equations and Table 1 (`aff_inflation.tex:382-431`) -/

section FRWParallelRicci

/-- FRW parallel-Ricci equations (`eq:a-parallel-ricci`, `aff_inflation.tex:386-390`). -/
def frwParallelRicciODEs (κ : ℝ) (a : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (fun s ↦ deriv (deriv a) s / a s) t = 0 ∧
    κ + deriv a t ^ 2 - a t * deriv (deriv a) t = 0 ∧
    4 * deriv a t * (κ + deriv a t ^ 2) / a t - 3 * deriv a t * deriv (deriv a) t -
      a t * deriv (deriv (deriv a)) t = 0

theorem frwParallelRicciODEs_def :
    frwParallelRicciODEs = fun κ a t ↦
      deriv (fun s ↦ deriv (deriv a) s / a s) t = 0 ∧
        κ + deriv a t ^ 2 - a t * deriv (deriv a) t = 0 ∧
        4 * deriv a t * (κ + deriv a t ^ 2) / a t - 3 * deriv a t * deriv (deriv a) t -
          a t * deriv (deriv (deriv a)) t = 0 := by rfl

@[simp, grind =]
theorem frwParallelRicciODEs_iff (κ : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    frwParallelRicciODEs κ a t ↔
      deriv (fun s ↦ deriv (deriv a) s / a s) t = 0 ∧
        κ + deriv a t ^ 2 - a t * deriv (deriv a) t = 0 ∧
        4 * deriv a t * (κ + deriv a t ^ 2) / a t - 3 * deriv a t * deriv (deriv a) t -
          a t * deriv (deriv (deriv a)) t = 0 := by rfl

private lemma parallelRicciODEs_frw_algebra {κ : ℝ} {a : ℝ → ℝ} {t : ℝ}
    (ha : ContDiffAt ℝ 3 a t) (ha_ne : a t ≠ 0) :
    let g : ℝ → ℝ := fun s ↦ a s * deriv a s
    let h : ℝ → ℝ := fun s ↦ deriv a s / a s
    deriv (deriv h) t + 2 * h t * deriv h t = deriv (fun s ↦ deriv (deriv a) s / a s) t ∧
      2 * g t * h t ^ 2 - 2 * κ * h t - h t * deriv g t + 3 * g t * deriv h t =
        (-2 * (deriv a t / a t)) * (κ + deriv a t ^ 2 - a t * deriv (deriv a) t) ∧
      2 * g t * h t ^ 2 + 4 * κ * h t + h t * deriv g t - g t * deriv h t - deriv (deriv g) t =
        4 * deriv a t * (κ + deriv a t ^ 2) / a t - 3 * deriv a t * deriv (deriv a) t -
          a t * deriv (deriv (deriv a)) t := by
  intro g h
  obtain ⟨hdh, h1, hdg, hd2g⟩ := frw_h_g_derivs ha ha_ne
  refine ⟨h1, ?_, ?_⟩
  · dsimp only [g, h]; rw [hdh, hdg]; field_simp [ha_ne]; ring
  · dsimp only [g, h]; rw [hdh, hdg, hd2g]; field_simp [ha_ne]; ring

/-- Unconditional implication: every `C^3` nonvanishing solution of `frwParallelRicciODEs` yields
`parallelRicciODEs` for `g = a a'`, `h = a' / a`. -/
theorem parallelRicciODEs_of_frwParallelRicciODEs {κ : ℝ} {a : ℝ → ℝ} {t : ℝ}
    (ha : ContDiffAt ℝ 3 a t) (ha_ne : a t ≠ 0) (hfrw : frwParallelRicciODEs κ a t) :
    parallelRicciODEs κ (fun s ↦ a s * deriv a s) (fun s ↦ deriv a s / a s) t := by
  obtain ⟨e1, e2, e3⟩ := parallelRicciODEs_frw_algebra (κ := κ) ha ha_ne
  rw [frwParallelRicciODEs_iff] at hfrw
  rw [parallelRicciODEs_iff, e1, e2, e3, hfrw.1, hfrw.2.1, hfrw.2.2, mul_zero]
  exact ⟨rfl, rfl, rfl⟩

/-- When `deriv a t ≠ 0`, `frwParallelRicciODEs` is equivalent to `parallelRicciODEs` for
`g = a a'`, `h = a' / a`. -/
theorem frwParallelRicciODEs_iff_parallelRicciODEs {κ : ℝ} {a : ℝ → ℝ} {t : ℝ}
    (ha : ContDiffAt ℝ 3 a t) (ha_ne : a t ≠ 0) (hda : deriv a t ≠ 0) :
    frwParallelRicciODEs κ a t ↔
      parallelRicciODEs κ (fun s ↦ a s * deriv a s) (fun s ↦ deriv a s / a s) t := by
  refine ⟨parallelRicciODEs_of_frwParallelRicciODEs ha ha_ne, fun hpar ↦ ?_⟩
  obtain ⟨e1, e2, e3⟩ := parallelRicciODEs_frw_algebra (κ := κ) ha ha_ne
  rw [parallelRicciODEs_iff, e1, e2, e3] at hpar
  have hfac : -2 * (deriv a t / a t) ≠ 0 := mul_ne_zero (by norm_num) (div_ne_zero hda ha_ne)
  exact ⟨hpar.1, eq_zero_of_ne_zero_of_mul_left_eq_zero hfac hpar.2.1, hpar.2.2⟩

/-- Global FRW parallel-Ricci manifold bridge: any smooth nonvanishing `a` solving
`frwParallelRicciODEs` gives an FRW metric whose Levi-Civita connection has parallel Ricci. -/
theorem isParallelBilin_frwMetric_ricci_of_frwParallelRicciODEs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    [Nonempty S] [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)]
    {κ : ℝ} (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha_ne : ∀ t, a t ≠ 0)
    (hfrw : ∀ t, frwParallelRicciODEs κ a t) :
    let g : ℝ → ℝ := fun s ↦ a s * deriv a s
    let h : ℝ → ℝ := fun s ↦ deriv a s / a s
    let hg : ContDiff ℝ ∞ g := ha.mul (ha.deriv' (n := ∞))
    let hh : ContDiff ℝ ∞ h := (ha.deriv' (n := ∞)).div ha ha_ne
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    (frwMetric (I := I) (S := S) a ha ha_ne).IsLeviCivitaConnection
        (cosmologicalConn (I := I) (S := S) 0 g h) ∧
      IsParallelBilin (cosmologicalConn (I := I) (S := S) 0 g h)
        (fun p ↦ ((cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor
          p).toContinuousBilinearMap) := by
  intro g h hg hh _
  exact ⟨(frwMetric_isLeviCivitaConnection (I := I) (S := S)
      (by rw [hdim]; norm_num : 1 ≤ Module.finrank ℝ E) ha ha_ne).mpr (fun _ ↦ ⟨rfl, rfl⟩),
    (isParallelBilin_cosmologicalConn_ricci_iff hg hh hdim hRic).mpr
      fun t ↦ parallelRicciODEs_of_frwParallelRicciODEs
        ((ha.of_le (by simp)).contDiffAt) (ha_ne t) (hfrw t)⟩

private lemma frwParallelRicciODEs_of_second_order {κ c : ℝ} {a : ℝ → ℝ} {t : ℝ}
    (ha_ne : a t ≠ 0) (ha_diff : Differentiable ℝ a) (hd2 : ∀ s, deriv (deriv a) s = c * a s)
    (hfried : κ + deriv a t ^ 2 - c * a t ^ 2 = 0) :
    deriv (deriv a) t / a t = c ∧ frwParallelRicciODEs κ a t := by
  have hev : (fun s ↦ deriv (deriv a) s / a s) =ᶠ[𝓝 t] fun _ ↦ c := by
    filter_upwards [ha_diff.continuous.continuousAt.eventually_ne ha_ne] with s hs
    rw [hd2 s]; field_simp [hs]
  have hd3 : deriv (deriv (deriv a)) t = c * deriv a t := by
    rw [show deriv (deriv a) = fun s ↦ c * a s from funext hd2]
    exact ((ha_diff t).hasDerivAt.const_mul c).deriv
  refine ⟨hev.self_of_nhds, ?_⟩
  rw [frwParallelRicciODEs_iff, hev.deriv_eq, deriv_const, hd2 t, hd3]
  have h1 : κ + deriv a t ^ 2 = c * a t ^ 2 := by linarith
  refine ⟨rfl, by linear_combination hfried, ?_⟩
  rw [h1]; field_simp [ha_ne]; ring

/-- **Table 1 (`κ = 1, Λ > 0` de Sitter)**: `a(t) = cosh(q t) / q` (`q > 0`) solves
`frwParallelRicciODEs 1` globally with `a'' / a = q²`. -/
theorem frwParallelRicciODEs_table1_pos_dS {q : ℝ} (hq : 0 < q) (t : ℝ) :
    let a : ℝ → ℝ := fun s ↦ Real.cosh (q * s) / q
    a t ≠ 0 ∧ deriv (deriv a) t / a t = q ^ 2 ∧ frwParallelRicciODEs 1 a t := by
  intro a
  have ha_eq : a = fun s ↦ (1 / q) * Real.cosh (q * (s - 0)) :=
    funext fun s ↦ by dsimp only [a]; simp [div_eq_mul_inv, mul_comm]
  have hane : a t ≠ 0 := div_ne_zero (Real.cosh_pos _).ne' hq.ne'
  have hda : deriv a = fun s ↦ Real.sinh (q * s) := by
    rw [ha_eq, deriv_mul_cosh]; funext s; simp [hq.ne']
  have hd2a : ∀ s, deriv (deriv a) s = q ^ 2 * a s := fun s ↦ by
    rw [hda, show (fun r ↦ Real.sinh (q * r)) = fun r ↦ 1 * Real.sinh (q * (r - 0)) from
      funext fun r ↦ by simp, deriv_mul_sinh]
    dsimp only [a]; simp only [sub_zero]; field_simp [hq.ne']
  refine ⟨hane, frwParallelRicciODEs_of_second_order (a := a) hane (by fun_prop) hd2a ?_⟩
  rw [hda]; dsimp only [a]; field_simp [hq.ne']
  rw [show Real.cosh (q * t) ^ 2 = Real.sinh (q * t) ^ 2 + 1 by
    linarith [Real.cosh_sq_sub_sinh_sq (q * t)]]; ring

/-- **Table 1 (`κ = 0, Λ = 0` Minkowski)**: `a(t) = 1` solves `frwParallelRicciODEs 0`. -/
theorem frwParallelRicciODEs_table1_zero_minkowski (t : ℝ) :
    let a : ℝ → ℝ := fun _ ↦ 1
    a t ≠ 0 ∧ deriv (deriv a) t / a t = 0 ∧ frwParallelRicciODEs 0 a t := by
  intro a
  have h1 : deriv a = fun _ ↦ 0 := funext fun s ↦ deriv_const s 1
  have h2 : deriv (deriv a) = fun _ ↦ 0 := by rw [h1]; exact funext fun s ↦ deriv_const s 0
  refine ⟨one_ne_zero, by rw [h2]; simp, ?_⟩
  rw [frwParallelRicciODEs_iff, h2, h1]; simp

/-- **Table 1 (`κ = 0, Λ > 0` de Sitter)**: `a(t) = exp(q t)` (`q > 0`) solves
`frwParallelRicciODEs 0` globally with `a'' / a = q²`. -/
theorem frwParallelRicciODEs_table1_zero_dS {q : ℝ} (hq : 0 < q) (t : ℝ) :
    let a : ℝ → ℝ := fun s ↦ Real.exp (q * s)
    a t ≠ 0 ∧ deriv (deriv a) t / a t = q ^ 2 ∧ frwParallelRicciODEs 0 a t := by
  intro a; have _ := hq
  have hda : deriv a = fun s ↦ q * Real.exp (q * s) := by
    simpa [one_mul] using deriv_mul_exp 1 q
  have hd2a : ∀ s, deriv (deriv a) s = q ^ 2 * a s := fun s ↦ by
    rw [hda, deriv_mul_exp]; dsimp only [a]; ring
  refine ⟨Real.exp_ne_zero _, frwParallelRicciODEs_of_second_order (a := a)
    (Real.exp_ne_zero _) (by fun_prop) hd2a ?_⟩
  rw [hda]; dsimp only [a]; ring

/-- **Table 1 (`κ = -1, Λ < 0` anti-de Sitter)**: `a(t) = sin(q t) / q` (`q > 0`) solves
`frwParallelRicciODEs (-1)` wherever `sin(q t) ≠ 0`, with `a'' / a = -q²`. -/
theorem frwParallelRicciODEs_table1_neg_AdS {q : ℝ} (hq : 0 < q) {t : ℝ}
    (hsin : Real.sin (q * t) ≠ 0) :
    let a : ℝ → ℝ := fun s ↦ Real.sin (q * s) / q
    a t ≠ 0 ∧ deriv (deriv a) t / a t = -(q ^ 2) ∧ frwParallelRicciODEs (-1) a t := by
  intro a
  have ha_eq : a = fun s ↦ (1 / q) * Real.sin (q * (s - 0)) :=
    funext fun s ↦ by dsimp only [a]; simp [div_eq_mul_inv, mul_comm]
  have hane : a t ≠ 0 := div_ne_zero hsin hq.ne'
  have hda : deriv a = fun s ↦ Real.cos (q * s) := by
    rw [ha_eq, deriv_mul_sin]; funext s; simp [hq.ne']
  have hd2a : ∀ s, deriv (deriv a) s = -(q ^ 2) * a s := fun s ↦ by
    rw [hda, show (fun r ↦ Real.cos (q * r)) = fun r ↦ 1 * Real.cos (q * (r - 0)) from
      funext fun r ↦ by simp, deriv_mul_cos]
    dsimp only [a]; simp only [sub_zero]; field_simp [hq.ne']
  refine ⟨hane, frwParallelRicciODEs_of_second_order (a := a) hane (by fun_prop) hd2a ?_⟩
  rw [hda]; dsimp only [a]; field_simp [hq.ne']
  rw [show Real.cos (q * t) ^ 2 = 1 - Real.sin (q * t) ^ 2 by
    linarith [Real.cos_sq_add_sin_sq (q * t)]]; ring

/-- **Table 1 (`κ = -1, Λ = 0` Minkowski)**: `a(t) = t` solves `frwParallelRicciODEs (-1)` for
all `t ≠ 0`. -/
theorem frwParallelRicciODEs_table1_neg_minkowski {t : ℝ} (ht : t ≠ 0) :
    let a : ℝ → ℝ := id
    a t ≠ 0 ∧ deriv (deriv a) t / a t = 0 ∧ frwParallelRicciODEs (-1) a t := by
  intro a
  have h1 : deriv a = fun _ ↦ 1 := deriv_id''
  have h2 : deriv (deriv a) = fun _ ↦ 0 := by rw [h1]; exact funext fun s ↦ deriv_const s 1
  refine ⟨ht, by rw [h2]; simp, ?_⟩
  rw [frwParallelRicciODEs_iff, h2, h1]; exact ⟨by simp, by norm_num, by simp⟩

/-- **Table 1 (`κ = -1, Λ > 0` de Sitter)**: `a(t) = sinh(q t) / q` (`q > 0`) solves
`frwParallelRicciODEs (-1)` for all `t ≠ 0`, with `a'' / a = q²`. -/
theorem frwParallelRicciODEs_table1_neg_dS {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : t ≠ 0) :
    let a : ℝ → ℝ := fun s ↦ Real.sinh (q * s) / q
    a t ≠ 0 ∧ deriv (deriv a) t / a t = q ^ 2 ∧ frwParallelRicciODEs (-1) a t := by
  intro a
  have ha_eq : a = fun s ↦ (1 / q) * Real.sinh (q * (s - 0)) :=
    funext fun s ↦ by dsimp only [a]; simp [div_eq_mul_inv, mul_comm]
  have hane : a t ≠ 0 := div_ne_zero (Real.sinh_ne_zero.mpr (mul_ne_zero hq.ne' ht)) hq.ne'
  have hda : deriv a = fun s ↦ Real.cosh (q * s) := by
    rw [ha_eq, deriv_mul_sinh]; funext s; simp [hq.ne']
  have hd2a : ∀ s, deriv (deriv a) s = q ^ 2 * a s := fun s ↦ by
    rw [hda, show (fun r ↦ Real.cosh (q * r)) = fun r ↦ 1 * Real.cosh (q * (r - 0)) from
      funext fun r ↦ by simp, deriv_mul_cosh]
    dsimp only [a]; simp only [sub_zero]; field_simp [hq.ne']
  refine ⟨hane, frwParallelRicciODEs_of_second_order (a := a) hane (by fun_prop) hd2a ?_⟩
  rw [hda]; dsimp only [a]; field_simp [hq.ne']
  rw [show Real.cosh (q * t) ^ 2 = Real.sinh (q * t) ^ 2 + 1 by
    linarith [Real.cosh_sq_sub_sinh_sq (q * t)]]; ring

/-- **Table 1 impossible entries (`κ = 1, Λ < 0` and `κ = 1, Λ = 0`)**:
no nonvanishing scale factor solves `frwParallelRicciODEs 1` with `a'' / a = c ≤ 0`. -/
theorem not_frwParallelRicciODEs_kappa_one_of_le_zero {c : ℝ} (hc : c ≤ 0) {a : ℝ → ℝ}
    {t : ℝ} (ha_ne : a t ≠ 0) (hc_eq : deriv (deriv a) t / a t = c) :
    ¬ frwParallelRicciODEs 1 a t := by
  intro hfrw
  have h19 := ((frwParallelRicciODEs_iff 1 a t).mp hfrw).2.1
  rw [(div_eq_iff ha_ne).mp hc_eq] at h19
  have hsq : c * a t ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg (a t))
  nlinarith [sq_nonneg (deriv a t)]

/-- **Table 1 impossible entry (`κ = 0, Λ < 0`)**:
no nonvanishing scale factor solves `frwParallelRicciODEs 0` with `a'' / a = c < 0`. -/
theorem not_frwParallelRicciODEs_kappa_zero_of_lt_zero {c : ℝ} (hc : c < 0) {a : ℝ → ℝ}
    {t : ℝ} (ha_ne : a t ≠ 0) (hc_eq : deriv (deriv a) t / a t = c) :
    ¬ frwParallelRicciODEs 0 a t := by
  intro hfrw
  have h19 := ((frwParallelRicciODEs_iff 0 a t).mp hfrw).2.1
  rw [(div_eq_iff ha_ne).mp hc_eq] at h19
  have hneg : c * a t ^ 2 < 0 := mul_neg_of_neg_of_pos hc (sq_pos_of_ne_zero ha_ne)
  nlinarith [sq_nonneg (deriv a t)]

/-- **Erratum disproof (`aff_inflation.tex:398`)**:
refutes the source's claim that real nontrivial FRW vacuum solutions require `κ = -1`, using both
the `κ = 1` de Sitter solution `cosh t` and the `κ = 0` de Sitter solution `exp t`. -/
theorem not_only_kappa_neg_one_frwParallelRicciODEs :
    (¬ ∀ κ : ℝ, ∀ a : ℝ → ℝ,
      ContDiff ℝ ∞ a → (∀ t, a t ≠ 0) → (∃ t₁ t₂, a t₁ ≠ a t₂) →
        (∀ t, frwParallelRicciODEs κ a t) → κ = -1) ∧
      (∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ (∀ t, a t ≠ 0) ∧ (∃ t₁ t₂, a t₁ ≠ a t₂) ∧
        ∀ t, frwParallelRicciODEs 1 a t) ∧
      (∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ (∀ t, a t ≠ 0) ∧ (∃ t₁ t₂, a t₁ ≠ a t₂) ∧
        ∀ t, frwParallelRicciODEs 0 a t) := by
  have hw1 : ContDiff ℝ ∞ Real.cosh ∧ (∀ t, Real.cosh t ≠ 0) ∧
      (∃ t₁ t₂, Real.cosh t₁ ≠ Real.cosh t₂) ∧ ∀ t, frwParallelRicciODEs 1 Real.cosh t := by
    refine ⟨Real.contDiff_cosh (n := ∞), fun t ↦ (Real.cosh_pos t).ne', ⟨0, 1, ?_⟩, fun t ↦ ?_⟩
    · intro heq
      have hsq := Real.cosh_sq_sub_sinh_sq 1
      have hs : Real.sinh 1 ≠ 0 := Real.sinh_ne_zero.mpr one_ne_zero
      nlinarith [Real.cosh_zero, Real.cosh_pos 1, sq_pos_of_ne_zero hs]
    · simpa using (frwParallelRicciODEs_table1_pos_dS one_pos t).2.2
  have hw0 : ContDiff ℝ ∞ Real.exp ∧ (∀ t, Real.exp t ≠ 0) ∧
      (∃ t₁ t₂, Real.exp t₁ ≠ Real.exp t₂) ∧ ∀ t, frwParallelRicciODEs 0 Real.exp t := by
    refine ⟨Real.contDiff_exp, Real.exp_ne_zero, ⟨0, 1, ?_⟩, fun t ↦ ?_⟩
    · rw [Real.exp_zero]; exact (Real.one_lt_exp_iff.mpr one_pos).ne
    · simpa using (frwParallelRicciODEs_table1_zero_dS one_pos t).2.2
  refine ⟨fun hall ↦ ?_, ⟨Real.cosh, hw1⟩, ⟨Real.exp, hw0⟩⟩
  have := hall 1 Real.cosh hw1.1 hw1.2.1 hw1.2.2.1 hw1.2.2.2
  norm_num at this

/-- **Erratum disproof (`eq:a-sol-parallel-ricci-improved`, `aff_inflation.tex:427`)**:
refutes the claim that `a = 0` is the only `κ = 0` FRW vacuum solution (both `a = 1` and `a = exp`
are everywhere nonvanishing global solutions). -/
theorem not_kappa_zero_frwParallelRicciODEs_only_zero :
    (¬ ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a → (∀ t, a t ≠ 0) →
      (∀ t, frwParallelRicciODEs 0 a t) → a = 0) ∧
      (∀ t, frwParallelRicciODEs 0 (fun _ ↦ 1) t) ∧
      (∀ t, frwParallelRicciODEs 0 Real.exp t) := by
  refine ⟨fun hall ↦ ?_, fun t ↦ (frwParallelRicciODEs_table1_zero_minkowski t).2.2,
    fun t ↦ by simpa using (frwParallelRicciODEs_table1_zero_dS one_pos t).2.2⟩
  have h0 := hall (fun _ ↦ 1) contDiff_const (fun _ ↦ one_ne_zero)
    (fun t ↦ (frwParallelRicciODEs_table1_zero_minkowski t).2.2)
  have : (1 : ℝ) = 0 := congrFun h0 0
  norm_num at this

/-- **Analytic FRW solution (`eq:a-sol-parallel-ricci`, `aff_inflation.tex:395`)**:
for `κ ≤ 0`, `c₁ ≠ 0`, `s² = 1`, `a(t) = s (√(-κ) / c₁) sinh(c₁ (t + c₂))` solves
`frwParallelRicciODEs` wherever `a t ≠ 0`. -/
theorem frwParallelRicciODEs_sinh_sol {κ c₁ s : ℝ} (hκ : κ ≤ 0) (hc₁ : c₁ ≠ 0)
    (hs : s ^ 2 = 1) (c₂ : ℝ) {t : ℝ}
    (ha_ne : s * (Real.sqrt (-κ) / c₁) * Real.sinh (c₁ * (t + c₂)) ≠ 0) :
    frwParallelRicciODEs κ
      (fun r ↦ s * (Real.sqrt (-κ) / c₁) * Real.sinh (c₁ * (r + c₂))) t := by
  let a : ℝ → ℝ := fun r ↦ s * (Real.sqrt (-κ) / c₁) * Real.sinh (c₁ * (r + c₂))
  have ha_eq : a = fun r ↦ (s * (Real.sqrt (-κ) / c₁)) * Real.sinh (c₁ * (r - -c₂)) :=
    funext fun r ↦ by dsimp only [a]; simp [sub_neg_eq_add]
  have hda : deriv a = fun r ↦ s * Real.sqrt (-κ) * Real.cosh (c₁ * (r + c₂)) := by
    rw [ha_eq, deriv_mul_sinh]; funext r; simp only [sub_neg_eq_add]; field_simp [hc₁]
  have hd2a : ∀ r, deriv (deriv a) r = c₁ ^ 2 * a r := fun r ↦ by
    rw [hda, show (fun x ↦ s * Real.sqrt (-κ) * Real.cosh (c₁ * (x + c₂))) =
      fun x ↦ (s * Real.sqrt (-κ)) * Real.cosh (c₁ * (x - -c₂)) from
      funext fun x ↦ by simp [sub_neg_eq_add], deriv_mul_cosh]
    dsimp only [a]; simp only [sub_neg_eq_add]; field_simp [hc₁]
  refine (frwParallelRicciODEs_of_second_order (a := a) ha_ne (by fun_prop) hd2a ?_).2
  rw [hda]; dsimp only [a]; field_simp [hc₁]
  have hsq : Real.sqrt (-κ) ^ 2 = -κ := Real.sq_sqrt (neg_nonneg.mpr hκ)
  have hch : Real.cosh (c₁ * (t + c₂)) ^ 2 = Real.sinh (c₁ * (t + c₂)) ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (c₁ * (t + c₂))]
  ring_nf; rw [hs, hsq, show c₁ * t + c₁ * c₂ = c₁ * (t + c₂) by ring, hch]; ring

end FRWParallelRicci

end Papers.arxiv_2312_07312
