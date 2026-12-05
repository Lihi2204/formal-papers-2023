module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Polychrou, "Functional separation
   solutions of the Sinh-Gordon type equations", arXiv:2310.06503 (v4),
   https://arxiv.org/abs/2310.06503, DOI: https://doi.org/10.4153/S0008439525100799. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2310_06503.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2310_06503.FuncSepBase

/-!
# Sufficiency Infrastructure and Cases 1–4 of Proposition `\label{Q forms}`

Local autonomous ODE existence wrappers, neighborhood-shrinking and composition-sum PDE reduction
lemmas, and local smooth non-degenerate functionally separated solutions for Cases 1–4 of
Proposition `\label{Q forms}` in Polychrou (`arXiv:2310.06503v4`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2310_06503.exists_smooth_ode3`: local smooth third-order autonomous ODE solver.
* `Papers.arxiv_2310_06503.isFuncSep_comp_add_explicit`: composition-sum PDE and functional
  separation verifier for `w(x, y) = g(A(x) + B(y))`.
* `Papers.arxiv_2310_06503.qforms_case1_sufficient` through
  `Papers.arxiv_2310_06503.qforms_case4_sufficient`: local smooth non-degenerate functionally
  separated solutions for Cases 1–4 and every `δ ∈ {1, i}`.
-/

public section

namespace Papers.arxiv_2310_06503

open Filter PlanarPDE Set
open scoped ContDiff Topology

/-! ### 1. Autonomous Smooth ODE Existence and Scalar Wrappers -/

private lemma exists_smooth_autonomous_ode_sol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x₀ : E) :
    ∃ ε > (0 : ℝ), ∃ α : ℝ → E,
      ContDiffOn ℝ (⊤ : ℕ∞) α (Ioo (-ε) ε) ∧ α 0 = x₀ ∧
      ∀ t ∈ Ioo (-ε) ε, HasDerivAt α (f (α t)) t := by
  have hf1 : ContDiffAt ℝ 1 f x₀ := (hf.of_le (by simp)).contDiffAt
  obtain ⟨ε, hε, a, r, L, K, _, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hf1
  obtain ⟨α, hα0, hderiv⟩ :=
    (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt (Metric.mem_closedBall_self r.coe_nonneg)
  have hf_unc : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (fun (_ : ℝ) ↦ f))
      (Icc (0 - ε) (0 + ε) ×ˢ Set.univ) := (hf.comp contDiff_snd).contDiffOn
  have hcd_Icc : ContDiffOn ℝ (⊤ : ℕ∞) α (Icc (0 - ε) (0 + ε)) :=
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (f := fun _ ↦ f) (u := Set.univ)
      hf_unc hderiv (fun _ _ ↦ Set.mem_univ _)
  refine ⟨ε, hε, α, by simpa [sub_eq_add_neg] using hcd_Icc.mono Ioo_subset_Icc_self, hα0, ?_⟩
  intro t ht
  have ht' : t ∈ Ioo (0 - ε) (0 + ε) := by simpa using ht
  exact (hderiv t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)

private lemma deriv_deriv_eq_iteratedDeriv_two (f : ℝ → ℝ) (u : ℝ) :
    deriv (deriv f) u = iteratedDeriv 2 f u := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma exists_smooth_ode2 {rhs : ℝ × ℝ → ℝ} (hrhs : ContDiff ℝ (⊤ : ℕ∞) rhs) (a₀ a₁ : ℝ) :
    ∃ ε > (0 : ℝ), ∃ A : ℝ → ℝ,
      ContDiffOn ℝ 2 A (Ioo (-ε) ε) ∧ ContinuousAt A 0 ∧ ContinuousAt (deriv A) 0 ∧
      A 0 = a₀ ∧ deriv A 0 = a₁ ∧
      ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt A (deriv A t) t ∧
        HasDerivAt (deriv A) (rhs (A t, deriv A t)) t ∧
        iteratedDeriv 2 A t = rhs (A t, deriv A t) := by
  obtain ⟨ε, hε, α, hα_cd, hα0, hα_d⟩ :=
    exists_smooth_autonomous_ode_sol (contDiff_snd.prodMk hrhs) (a₀, a₁)
  let A : ℝ → ℝ := fun t ↦ (α t).1
  let A₁ : ℝ → ℝ := fun t ↦ (α t).2
  have hA_d : ∀ t ∈ Ioo (-ε) ε, HasDerivAt A (A₁ t) t := fun t ht ↦ (hα_d t ht).fst
  have hA₁_eq : ∀ t ∈ Ioo (-ε) ε, deriv A t = A₁ t := fun t ht ↦ (hA_d t ht).deriv
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hA_cd : ContDiffOn ℝ 2 A (Ioo (-ε) ε) :=
    (contDiff_fst.comp_contDiffOn hα_cd).of_le (by simp)
  refine ⟨ε, hε, A, hA_cd,
    hA_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0_mem),
    (hA_cd.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds h0_mem),
    congrArg Prod.fst hα0, by rw [hA₁_eq 0 h0_mem]; exact congrArg Prod.snd hα0, fun t ht ↦ ?_⟩
  have hev : deriv A =ᶠ[𝓝 t] A₁ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hA₁_eq s hs
  have hA₁_d : HasDerivAt A₁ (rhs (α t)) t := (hα_d t ht).snd
  have hd2 : HasDerivAt (deriv A) (rhs (A t, deriv A t)) t := by
    rw [show (A t, deriv A t) = α t by rw [hA₁_eq t ht]]
    exact hA₁_d.congr_of_eventuallyEq hev
  exact ⟨by rw [hA₁_eq t ht]; exact hA_d t ht, hd2,
    by rw [← deriv_deriv_eq_iteratedDeriv_two, hd2.deriv]⟩

/-- Local smooth solution to a third-order autonomous ODE `A''' = rhs (A, A', A'')` on a
symmetric open interval `(-ε, ε)` around `0` with prescribed initial jet `(a₀, a₁, a₂)`. -/
theorem exists_smooth_ode3 {rhs : ℝ × ℝ × ℝ → ℝ} (hrhs : ContDiff ℝ (⊤ : ℕ∞) rhs)
    (a₀ a₁ a₂ : ℝ) :
    ∃ ε > (0 : ℝ), ∃ A : ℝ → ℝ,
      ContDiffOn ℝ 2 A (Ioo (-ε) ε) ∧
      ContinuousAt A 0 ∧ ContinuousAt (deriv A) 0 ∧ ContinuousAt (iteratedDeriv 2 A) 0 ∧
      A 0 = a₀ ∧ deriv A 0 = a₁ ∧ iteratedDeriv 2 A 0 = a₂ ∧
      ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt A (deriv A t) t ∧
        HasDerivAt (deriv A) (iteratedDeriv 2 A t) t ∧
        HasDerivAt (iteratedDeriv 2 A) (rhs (A t, deriv A t, iteratedDeriv 2 A t)) t := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ (p.2.1, p.2.2, rhs p)) :=
    (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).prodMk hrhs)
  obtain ⟨ε, hε, α, hα_cd, hα0, hα_d⟩ := exists_smooth_autonomous_ode_sol hf (a₀, a₁, a₂)
  let A : ℝ → ℝ := fun t ↦ (α t).1
  let A₁ : ℝ → ℝ := fun t ↦ (α t).2.1
  let A₂ : ℝ → ℝ := fun t ↦ (α t).2.2
  have hA_d : ∀ t ∈ Ioo (-ε) ε, HasDerivAt A (A₁ t) t := fun t ht ↦ (hα_d t ht).fst
  have hA₁_eq : ∀ t ∈ Ioo (-ε) ε, deriv A t = A₁ t := fun t ht ↦ (hA_d t ht).deriv
  have hA₁_d : ∀ t ∈ Ioo (-ε) ε, HasDerivAt A₁ (A₂ t) t := fun t ht ↦ (hα_d t ht).snd.fst
  have hA₂_eq : ∀ t ∈ Ioo (-ε) ε, iteratedDeriv 2 A t = A₂ t := fun t ht ↦ by
    have hev : deriv A =ᶠ[𝓝 t] A₁ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hA₁_eq s hs
    rw [← deriv_deriv_eq_iteratedDeriv_two, hev.deriv_eq, (hA₁_d t ht).deriv]
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hA_cd : ContDiffOn ℝ 2 A (Ioo (-ε) ε) :=
    (contDiff_fst.comp_contDiffOn hα_cd).of_le (by simp)
  have hA₂_c : ContinuousAt (iteratedDeriv 2 A) 0 := by
    have hev : iteratedDeriv 2 A =ᶠ[𝓝 (0 : ℝ)] A₂ := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with s hs using hA₂_eq s hs
    exact ((continuous_snd.comp continuous_snd).continuousAt.comp
      (hα_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0_mem))).congr hev.symm
  refine ⟨ε, hε, A, hA_cd,
    hA_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0_mem),
    (hA_cd.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds h0_mem), hA₂_c,
    congrArg Prod.fst hα0,
    by rw [hA₁_eq 0 h0_mem]; exact congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) hα0,
    by rw [hA₂_eq 0 h0_mem]; exact congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hα0, fun t ht ↦ ?_⟩
  have hev1 : deriv A =ᶠ[𝓝 t] A₁ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hA₁_eq s hs
  have hev2 : iteratedDeriv 2 A =ᶠ[𝓝 t] A₂ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hA₂_eq s hs
  have hA₂_d : HasDerivAt A₂ (rhs (α t)) t := (hα_d t ht).snd.snd
  refine ⟨by rw [hA₁_eq t ht]; exact hA_d t ht,
    by rw [hA₂_eq t ht]; exact (hA₁_d t ht).congr_of_eventuallyEq hev1, ?_⟩
  rw [show (A t, deriv A t, iteratedDeriv 2 A t) = α t by rw [hA₁_eq t ht, hA₂_eq t ht]]
  exact hA₂_d.congr_of_eventuallyEq hev2

/-! ### 2. Calculus, Neighborhood Shrinking, and Composition-Sum PDE Helpers -/

private lemma contAt_fst0 {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    ContinuousAt (fun p : ℝ × ℝ ↦ f p.1) (0, 0) :=
  ContinuousAt.comp (g := f) (f := Prod.fst) (x := ((0 : ℝ), (0 : ℝ))) hf continuousAt_fst

private lemma contAt_snd0 {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    ContinuousAt (fun p : ℝ × ℝ ↦ f p.2) (0, 0) :=
  ContinuousAt.comp (g := f) (f := Prod.snd) (x := ((0 : ℝ), (0 : ℝ))) hf continuousAt_snd

private lemma eq_zero_of_hasDerivAt_zero_Ioo {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℝ}
    (h0 : φ 0 = 0) (hd : ∀ t ∈ Ioo (-ε) ε, HasDerivAt φ 0 t) :
    ∀ t ∈ Ioo (-ε) ε, φ t = 0 := fun t ht ↦ by
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hd s hs).deriv) ht ⟨neg_lt_zero.mpr hε, hε⟩
  rw [hconst, h0]

/-- Uniqueness of a planar scalar function on `(-ε, ε) × (-ε, ε)` vanishing at `(0, 0)` with
both coordinate partial derivatives identically zero. -/
theorem eq_zero_of_hasDerivAt_zero_prod {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℝ → ℝ}
    (h0 : φ 0 0 = 0)
    (hdx : ∀ x ∈ Ioo (-ε) ε, ∀ y ∈ Ioo (-ε) ε, HasDerivAt (fun t ↦ φ t y) 0 x)
    (hdy : ∀ x ∈ Ioo (-ε) ε, ∀ y ∈ Ioo (-ε) ε, HasDerivAt (fun t ↦ φ x t) 0 y) :
    ∀ x ∈ Ioo (-ε) ε, ∀ y ∈ Ioo (-ε) ε, φ x y = 0 := fun x hx y hy ↦ by
  have hx0 : φ x 0 = 0 := eq_zero_of_hasDerivAt_zero_Ioo (φ := fun t ↦ φ t 0) hε h0
    (fun t ht ↦ hdx t ht 0 ⟨neg_lt_zero.mpr hε, hε⟩) x hx
  exact eq_zero_of_hasDerivAt_zero_Ioo (φ := fun t ↦ φ x t) hε hx0 (fun t ht ↦ hdy x hx t ht) y hy

/-- Extract a symmetric open square `Ioo (-r) r ×ˢ Ioo (-r) r` inside `(-ε, ε)²` on which an
eventually true property around `(0, 0)` holds everywhere. -/
theorem exists_pos_le_of_eventually_nhds_zero_prod {ε : ℝ} (hε : 0 < ε) {P : ℝ × ℝ → Prop}
    (hP : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), P p) :
    ∃ r > (0 : ℝ), r ≤ ε ∧ ∀ p ∈ Ioo (-r) r ×ˢ Ioo (-r) r, P p := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hP
  refine ⟨min ε ρ, lt_min hε hρ, min_le_left _ _, fun p hp ↦ hball ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  have h1 : |p.1| < ρ := abs_lt.mpr
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_right ε ρ)) hp.1.1,
      lt_of_lt_of_le hp.1.2 (min_le_right _ _)⟩
  have h2 : |p.2| < ρ := abs_lt.mpr
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_right ε ρ)) hp.2.1,
      lt_of_lt_of_le hp.2.2 (min_le_right _ _)⟩
  simpa [Real.dist_eq] using ⟨h1, h2⟩

private lemma exists_common_interval_of_eventually {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {P : ℝ × ℝ → Prop} (hP : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), P p) :
    ∃ r > (0 : ℝ), Ioo (-r) r ⊆ Ioo (-ε₁) ε₁ ∧ Ioo (-r) r ⊆ Ioo (-ε₂) ε₂ ∧
      ∀ p ∈ Ioo (-r) r ×ˢ Ioo (-r) r, P p := by
  obtain ⟨r, hr, hrε, hrP⟩ := exists_pos_le_of_eventually_nhds_zero_prod (lt_min hε₁ hε₂) hP
  exact ⟨r, hr,
    Ioo_subset_Ioo (neg_le_neg (hrε.trans (min_le_left _ _))) (hrε.trans (min_le_left _ _)),
    Ioo_subset_Ioo (neg_le_neg (hrε.trans (min_le_right _ _))) (hrε.trans (min_le_right _ _)), hrP⟩

/-- Promote explicit first- and second-derivative witnesses on an open set `V` to `ContDiffOn ℝ 2`
together with pointwise formulas for `deriv` and `iteratedDeriv 2`. -/
theorem contDiffOn_two_of_hasDerivAt {V : Set ℝ} (hV : IsOpen V) {g g₁ g₂ : ℝ → ℝ}
    (hd1 : ∀ u ∈ V, HasDerivAt g (g₁ u) u) (hd2 : ∀ u ∈ V, HasDerivAt g₁ (g₂ u) u)
    (hc2 : ContinuousOn g₂ V) :
    ContDiffOn ℝ 2 g V ∧ (∀ u ∈ V, deriv g u = g₁ u) ∧ (∀ u ∈ V, iteratedDeriv 2 g u = g₂ u) := by
  have hg1 : ∀ u ∈ V, deriv g u = g₁ u := fun u hu ↦ (hd1 u hu).deriv
  have hg2 : ∀ u ∈ V, iteratedDeriv 2 g u = g₂ u := fun u hu ↦ by
    have hev : deriv g =ᶠ[𝓝 u] g₁ := by
      filter_upwards [hV.mem_nhds hu] with s hs using hg1 s hs
    rw [← deriv_deriv_eq_iteratedDeriv_two, hev.deriv_eq, (hd2 u hu).deriv]
  have hcd1 : ContDiffOn ℝ 1 g₁ V := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hV]
    exact ⟨fun u hu ↦ (hd2 u hu).differentiableAt.differentiableWithinAt, by simp,
      (contDiffOn_zero.mpr hc2).congr (fun u hu ↦ (hd2 u hu).deriv)⟩
  have hcd2 : ContDiffOn ℝ 2 g V := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hV]
    exact ⟨fun u hu ↦ (hd1 u hu).differentiableAt.differentiableWithinAt, by simp, hcd1.congr hg1⟩
  exact ⟨hcd2, hg1, hg2⟩

private lemma boxOp_comp_add {I J V : Set ℝ} {δ : ℂ} {g A B : ℝ → ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) (hV : IsOpen V)
    (hg : ContDiffOn ℝ 2 g V) (hA : ContDiffOn ℝ 2 A I) (hB : ContDiffOn ℝ 2 B J)
    (hAB : ∀ p ∈ I ×ˢ J, A p.1 + B p.2 ∈ V) {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    partialFst (fun q : ℝ × ℝ ↦ g (A q.1 + B q.2)) p = deriv g (A p.1 + B p.2) * deriv A p.1 ∧
    partialSnd (fun q : ℝ × ℝ ↦ g (A q.1 + B q.2)) p = deriv g (A p.1 + B p.2) * deriv B p.2 ∧
    boxOp δ (fun q : ℝ × ℝ ↦ g (A q.1 + B q.2)) p =
      iteratedDeriv 2 g (A p.1 + B p.2) * (deriv A p.1 ^ 2 - unitImagSign δ * deriv B p.2 ^ 2) +
      deriv g (A p.1 +
        B p.2) * (iteratedDeriv 2 A p.1 - unitImagSign δ * iteratedDeriv 2 B p.2) := by
  have hg1 := hg.deriv_of_isOpen hV (m := 1) (by norm_num)
  have hA1 := hA.deriv_of_isOpen hI (m := 1) (by norm_num)
  have hB1 := hB.deriv_of_isOpen hJ (m := 1) (by norm_num)
  have hdg : ∀ u ∈ V, HasDerivAt g (deriv g u) u := fun u hu ↦
    ((hg.contDiffAt (hV.mem_nhds hu)).differentiableAt (by norm_num)).hasDerivAt
  have hdg' : ∀ u ∈ V, HasDerivAt (deriv g) (iteratedDeriv 2 g u) u := fun u hu ↦ by
    rw [← deriv_deriv_eq_iteratedDeriv_two]
    exact ((hg1.contDiffAt (hV.mem_nhds hu)).differentiableAt one_ne_zero).hasDerivAt
  have hdA : ∀ x ∈ I, HasDerivAt A (deriv A x) x := fun x hx ↦
    ((hA.contDiffAt (hI.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hdA' : ∀ x ∈ I, HasDerivAt (deriv A) (iteratedDeriv 2 A x) x := fun x hx ↦ by
    rw [← deriv_deriv_eq_iteratedDeriv_two]
    exact ((hA1.contDiffAt (hI.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt
  have hdB : ∀ y ∈ J, HasDerivAt B (deriv B y) y := fun y hy ↦
    ((hB.contDiffAt (hJ.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
  have hdB' : ∀ y ∈ J, HasDerivAt (deriv B) (iteratedDeriv 2 B y) y := fun y hy ↦ by
    rw [← deriv_deriv_eq_iteratedDeriv_two]
    exact ((hB1.contDiffAt (hJ.mem_nhds hy)).differentiableAt one_ne_zero).hasDerivAt
  have hfst : ∀ x ∈ I, deriv (fun t ↦ g (A t + B p.2)) x = deriv g (A x + B p.2) * deriv A x :=
    fun x hx ↦ ((hdg _ (hAB (x, p.2) ⟨hx, hp.2⟩)).comp x
      (by simpa using (hdA x hx).add_const (B p.2))).deriv
  have hsnd : ∀ y ∈ J, deriv (fun t ↦ g (A p.1 + B t)) y = deriv g (A p.1 + B y) * deriv B y :=
    fun y hy ↦ ((hdg _ (hAB (p.1, y) ⟨hp.1, hy⟩)).comp y
      (by simpa using (hdB y hy).const_add (A p.1))).deriv
  have hxx : iteratedPartialFst 2 (fun q : ℝ × ℝ ↦ g (A q.1 + B q.2)) p =
      iteratedDeriv 2 g (A p.1 + B p.2) * deriv A p.1 ^ 2 +
      deriv g (A p.1 + B p.2) * iteratedDeriv 2 A p.1 := by
    rw [iteratedPartialFst_def, ← deriv_deriv_eq_iteratedDeriv_two]
    have h1 : HasDerivAt (fun t ↦ A t + B p.2) (deriv A p.1) p.1 :=
      (hdA p.1 hp.1).add_const (B p.2)
    have hmul := ((hdg' (A p.1 + B p.2) (hAB p hp)).comp p.1 h1).mul (hdA' p.1 hp.1)
    have hev : deriv (fun t ↦ g (A t + B p.2)) =ᶠ[𝓝 p.1]
        ((deriv g ∘ fun t ↦ A t + B p.2) * deriv A) := by
      filter_upwards [hI.mem_nhds hp.1] with x hx using hfst x hx
    rw [hev.deriv_eq, hmul.deriv]; dsimp only [Function.comp_apply]; ring
  have hyy : iteratedPartialSnd 2 (fun q : ℝ × ℝ ↦ g (A q.1 + B q.2)) p =
      iteratedDeriv 2 g (A p.1 + B p.2) * deriv B p.2 ^ 2 +
      deriv g (A p.1 + B p.2) * iteratedDeriv 2 B p.2 := by
    rw [iteratedPartialSnd_def, ← deriv_deriv_eq_iteratedDeriv_two]
    have h1 : HasDerivAt (fun t ↦ A p.1 + B t) (deriv B p.2) p.2 :=
      (hdB p.2 hp.2).const_add (A p.1)
    have hmul := ((hdg' (A p.1 + B p.2) (hAB p hp)).comp p.2 h1).mul (hdB' p.2 hp.2)
    have hev : deriv (fun t ↦ g (A p.1 + B t)) =ᶠ[𝓝 p.2]
        ((deriv g ∘ fun t ↦ A p.1 + B t) * deriv B) := by
      filter_upwards [hJ.mem_nhds hp.2] with y hy using hsnd y hy
    rw [hev.deriv_eq, hmul.deriv]; dsimp only [Function.comp_apply]; ring
  refine ⟨by rw [partialFst_def]; exact hfst p.1 hp.1,
    by rw [partialSnd_def]; exact hsnd p.2 hp.2, ?_⟩
  rw [boxOp_apply, hxx, hyy]; ring

/-- Composition-sum PDE and functional-separation verifier: given local inverse `C^2` maps `f, g`
and `C^2` profiles `A, B` solving the reduced algebraic-differential identity, `w(x, y) = g(A(x) +
B(y))` is a non-degenerate `IsNonlinearWaveSol`, `IsFuncSepAdditive`, and `IsFuncSepCompatible`. -/
theorem isFuncSep_comp_add_explicit {I J U V : Set ℝ} {δ : ℂ} {Q f g A B : ℝ → ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ 2 f U) (hf' : ∀ u ∈ U, deriv f u ≠ 0) (hinj : Set.InjOn f U)
    (hg : ContDiffOn ℝ 2 g V) (hgU : MapsTo g V U) (hfg : ∀ u ∈ V, f (g u) = u)
    (hA : ContDiffOn ℝ 2 A I) (hB : ContDiffOn ℝ 2 B J)
    (hAB : ∀ p ∈ I ×ˢ J, A p.1 + B p.2 ∈ V)
    (hNondeg : ∀ p ∈ I ×ˢ J,
      deriv g (A p.1 + B p.2) ≠ 0 ∧ deriv A p.1 ≠ 0 ∧ deriv B p.2 ≠ 0)
    (hPDE : ∀ p ∈ I ×ˢ J,
      iteratedDeriv 2 g (A p.1 + B p.2) * (deriv A p.1 ^ 2 - unitImagSign δ * deriv B p.2 ^ 2) +
      deriv g (A p.1 + B p.2) * (iteratedDeriv 2 A p.1 - unitImagSign δ * iteratedDeriv 2 B p.2) =
      Q (g (A p.1 + B p.2))) :
    let w : ℝ × ℝ → ℝ := fun p ↦ g (A p.1 + B p.2)
    IsNonlinearWaveSol (I ×ˢ J) δ Q w ∧ IsFuncSepAdditive (I ×ˢ J) U f A B w ∧
      IsFuncSepCompatible (I ×ˢ J) (funcSepProfile f) w ∧
      ∀ p ∈ I ×ˢ J, partialFst w p * partialSnd w p ≠ 0 := by
  let w : ℝ × ℝ → ℝ := fun p ↦ g (A p.1 + B p.2)
  have hw_cd : ContDiffOn ℝ 2 w (I ×ˢ J) := hg.comp
    ((hA.comp (contDiffOn_fst (s := I ×ˢ J)) (fun _ hp ↦ hp.1)).add
      (hB.comp (contDiffOn_snd (s := I ×ˢ J)) (fun _ hp ↦ hp.2))) hAB
  have hadd : IsFuncSepAdditive (I ×ˢ J) U f A B w := by
    rw [isFuncSepAdditive_iff]
    exact ⟨hw_cd, hf, hf', hinj, fun p hp ↦ hgU (hAB p hp), fun p hp ↦ hfg _ (hAB p hp)⟩
  refine ⟨(isNonlinearWaveSol_iff _ _ _ _).mpr ⟨hw_cd, fun p hp ↦ by
      rw [(boxOp_comp_add (δ := δ) hI hJ hV hg hA hB hAB hp).2.2]; exact hPDE p hp⟩,
    hadd, isFuncSepCompatible_of_isFuncSepAdditive (hI.prod hJ) hU hadd, fun p hp ↦ ?_⟩
  obtain ⟨hfst, hsnd, _⟩ := boxOp_comp_add (δ := δ) hI hJ hV hg hA hB hAB hp
  obtain ⟨hdg, hdA, hdB⟩ := hNondeg p hp
  rw [hfst, hsnd]; exact mul_ne_zero (mul_ne_zero hdg hdA) (mul_ne_zero hdg hdB)

/-! ### 3. Sufficiency for Cases 1 through 4 -/

/-- Sufficiency for Case 1 of Proposition `\label{Q forms}`: `Q(w) = c₁ w + c₂` admits a local
non-degenerate functionally separated solution for every `δ ∈ {1, i}` and `c₁, c₂ ∈ ℝ`. -/
theorem qforms_case1_sufficient {δ : ℂ} (hδ : IsUnitImag δ) (c₁ c₂ : ℝ) :
    ∃ I J U : Set ℝ, ∃ f A B F : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      IsOpen I ∧ I.Nonempty ∧ IsOpen J ∧ J.Nonempty ∧ IsOpen U ∧
      IsNonlinearWaveSol (I ×ˢ J) δ (fun u ↦ c₁ * u + c₂) w ∧
      IsFuncSepAdditive (I ×ˢ J) U f A B w ∧ IsFuncSepCompatible (I ×ˢ J) F w ∧
      ∀ p ∈ I ×ˢ J, partialFst w p * partialSnd w p ≠ 0 := by
  set σ : ℝ := unitImagSign δ
  have hσ2 : σ ^ 2 = 1 := hδ.unitImagSign_sq
  obtain ⟨ε₁, hε₁, A, hA_cd, _, hA'_c, _, hA'0, hA_ode⟩ := exists_smooth_ode2
    (contDiff_const.mul contDiff_fst : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ c₁ * p.1)) 0 1
  obtain ⟨ε₂, hε₂, B, hB_cd, _, hB'_c, _, hB'0, hB_ode⟩ := exists_smooth_ode2
    (contDiff_const.mul ((contDiff_const.mul contDiff_fst).add contDiff_const) :
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ -σ * (c₁ * p.1 + c₂))) 0 1
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), deriv A p.1 ≠ 0 ∧ deriv B p.2 ≠ 0 :=
    ((contAt_fst0 hA'_c).eventually_ne (by rw [hA'0]; norm_num)).and
      ((contAt_snd0 hB'_c).eventually_ne (by rw [hB'0]; norm_num))
  obtain ⟨r, hr, hsub₁, hsub₂, hrP⟩ := exists_common_interval_of_eventually hε₁ hε₂ hev
  have hpack := isFuncSep_comp_add_explicit (I := Ioo (-r) r) (J := Ioo (-r) r)
    (U := Set.univ) (V := Set.univ) (δ := δ) (Q := fun u ↦ c₁ * u + c₂)
    (f := id) (g := id) (A := A) (B := B)
    isOpen_Ioo isOpen_Ioo isOpen_univ isOpen_univ
    contDiffOn_id (fun _ _ ↦ by simp) (Set.injOn_id _)
    contDiffOn_id (mapsTo_univ _ _) (fun _ _ ↦ rfl)
    (hA_cd.mono hsub₁) (hB_cd.mono hsub₂) (fun _ _ ↦ Set.mem_univ _)
    (fun p hp ↦ ⟨by simp, (hrP p hp).1, (hrP p hp).2⟩) (fun p hp ↦ by
      have hid2 : iteratedDeriv 2 (id : ℝ → ℝ) (A p.1 + B p.2) = 0 := by
        rw [← deriv_deriv_eq_iteratedDeriv_two,
          show deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) from funext deriv_id, deriv_const]
      rw [hid2, deriv_id, (hA_ode p.1 (hsub₁ hp.1)).2.2, (hB_ode p.2 (hsub₂ hp.2)).2.2]
      calc 0 * (deriv A p.1 ^ 2 - σ * deriv B p.2 ^ 2) +
            1 * (c₁ * A p.1 - σ * (-σ * (c₁ * B p.2 + c₂)))
          = c₁ * A p.1 + σ ^ 2 * (c₁ * B p.2 + c₂) := by ring
        _ = c₁ * (A p.1 + B p.2) + c₂ := by rw [hσ2]; ring)
  exact ⟨Ioo (-r) r, Ioo (-r) r, Set.univ, id, A, B, funcSepProfile id, _,
    isOpen_Ioo, ⟨0, neg_lt_zero.mpr hr, hr⟩, isOpen_Ioo, ⟨0, neg_lt_zero.mpr hr, hr⟩,
    isOpen_univ, hpack.1, hpack.2.1, hpack.2.2.1, hpack.2.2.2⟩

private lemma case3_cubic_id {σ c c₁ c₂ α₁ β₁ α₀ β₀ a b : ℝ}
    (hσ2 : σ ^ 2 = 1) (h1 : α₁ + σ * β₁ = 0) (h0 : α₀ - σ * β₀ = c * c₁) :
    ((-2 * c * c₂) * a ^ 3 + α₁ * a + α₀ - σ * ((2 * σ * c * c₂) * b ^ 3 + β₁ * b + β₀)) -
      (a + b) * ((3 / 2 : ℝ) * (-2 * c * c₂) * a ^ 2 + (1 / 2) * α₁ -
        σ * ((3 / 2 : ℝ) * (2 * σ * c * c₂) * b ^ 2 + (1 / 2) * β₁)) =
      c * (c₁ + c₂ * (a + b) ^ 3) := by
  have hβ1 : σ * β₁ = -α₁ := by linarith
  have hβ0 : σ * β₀ = α₀ - c * c₁ := by linarith
  calc (-2 * c * c₂ * a ^ 3 + α₁ * a + α₀ - σ * (2 * σ * c * c₂ * b ^ 3 + β₁ * b + β₀)) -
        (a + b) * ((3 / 2 : ℝ) * (-2 * c * c₂) * a ^ 2 + (1 / 2) * α₁ -
          σ * ((3 / 2 : ℝ) * (2 * σ * c * c₂) * b ^ 2 + (1 / 2) * β₁))
      = -2 * c * c₂ * a ^ 3 + α₁ * a + α₀ -
          (2 * σ ^ 2 * c * c₂ * b ^ 3 + (σ * β₁) * b + σ * β₀) -
        (a + b) * (-3 * c * c₂ * a ^ 2 + (1 / 2) * α₁ -
          (3 * σ ^ 2 * c * c₂ * b ^ 2 + (1 / 2) * (σ * β₁))) := by ring
    _ = c * (c₁ + c₂ * (a + b) ^ 3) := by rw [hσ2, hβ1, hβ0]; ring

private lemma case3_pde_alg {σ c c₁ c₂ α₁ β₁ α₀ β₀ a b : ℝ}
    (hc : c ≠ 0) (hu : a + b ≠ 0) (hσ2 : σ ^ 2 = 1)
    (h1 : α₁ + σ * β₁ = 0) (h0 : α₀ - σ * β₀ = c * c₁) :
    (c * (a + b) ^ 2)⁻¹ *
        (-2 * c * c₂ * a ^ 3 + α₁ * a + α₀ - σ * (2 * σ * c * c₂ * b ^ 3 + β₁ * b + β₀)) +
      -(c * (a + b))⁻¹ *
        ((3 / 2 : ℝ) * (-2 * c * c₂) * a ^ 2 + (1 / 2) * α₁ -
          σ * ((3 / 2 : ℝ) * (2 * σ * c * c₂) * b ^ 2 + (1 / 2) * β₁)) =
      c₁ * ((a + b) ^ 2)⁻¹ + c₂ * (a + b) := by
  have hnum := case3_cubic_id (c₂ := c₂) (a := a) (b := b) hσ2 h1 h0
  field_simp [hc, hu]; linear_combination 2 * hnum

private lemma case3_choose_params {σ c c₁ c₂ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ α₁ β₁ α₀ β₀ : ℝ, α₁ + σ * β₁ = 0 ∧ α₀ - σ * β₀ = c * c₁ ∧
      0 < -2 * c * c₂ + α₁ + α₀ ∧ 0 < 2 * σ * c * c₂ + β₁ + β₀ := by
  let M : ℝ := |-2 * c * c₂| + |2 * σ * c * c₂| + |c * c₁| + 1
  rcases hσ with rfl | rfl
  · refine ⟨0, 0, M + c * c₁, M, by ring, by ring, ?_, ?_⟩ <;>
      (have := neg_abs_le (-2 * c * c₂); have := neg_abs_le (2 * (1 : ℝ) * c * c₂)
       have := neg_abs_le (c * c₁); have := abs_nonneg (-2 * c * c₂)
       have := abs_nonneg (2 * (1 : ℝ) * c * c₂); have := abs_nonneg (c * c₁)
       dsimp only [M]; linarith)
  · refine ⟨M, M, c * c₁, 0, by ring, by ring, ?_, ?_⟩ <;>
      (have := neg_abs_le (-2 * c * c₂); have := neg_abs_le (2 * (-1 : ℝ) * c * c₂)
       have := neg_abs_le (c * c₁); have := abs_nonneg (-2 * c * c₂)
       have := abs_nonneg (2 * (-1 : ℝ) * c * c₂); have := abs_nonneg (c * c₁)
       dsimp only [M]; linarith)

/-- Sufficiency for Case 3 of Proposition `\label{Q forms}`:
`Q(w) = c₁ exp(2 c w) + c₂ exp(-c w)` admits a local non-degenerate functionally separated
solution for every `δ ∈ {1, i}` and `c, c₁, c₂ ∈ ℝ`. -/
theorem qforms_case3_sufficient {δ : ℂ} (hδ : IsUnitImag δ) (c c₁ c₂ : ℝ) :
    ∃ I J U : Set ℝ, ∃ f A B F : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      IsOpen I ∧ I.Nonempty ∧ IsOpen J ∧ J.Nonempty ∧ IsOpen U ∧
      IsNonlinearWaveSol (I ×ˢ J) δ (fun u ↦ c₁ * Real.exp (2 * c * u) + c₂ * Real.exp (-c * u))
        w ∧
      IsFuncSepAdditive (I ×ˢ J) U f A B w ∧ IsFuncSepCompatible (I ×ˢ J) F w ∧
      ∀ p ∈ I ×ˢ J, partialFst w p * partialSnd w p ≠ 0 := by
  by_cases hc : c = 0
  · subst hc
    rw [show (fun u : ℝ ↦ c₁ * Real.exp (2 * 0 * u) + c₂ * Real.exp (-0 * u)) =
        fun u ↦ 0 * u + (c₁ + c₂) by ext u; simp]
    exact qforms_case1_sufficient hδ 0 (c₁ + c₂)
  set σ : ℝ := unitImagSign δ
  have hσ2 : σ ^ 2 = 1 := hδ.unitImagSign_sq
  let α₃ : ℝ := -2 * c * c₂
  let β₃ : ℝ := 2 * σ * c * c₂
  obtain ⟨α₁, β₁, α₀, β₀, h1_rel, h0_rel, hPA_pos, hPB_pos⟩ :=
    case3_choose_params (c := c) (c₁ := c₁) (c₂ := c₂) hδ.unitImagSign_eq
  obtain ⟨ε₁, hε₁, A, hA_cd, hA_c, hA'_c, hA0, hA'0, hA_ode⟩ := exists_smooth_ode2
    ((contDiff_const.mul (contDiff_fst.pow 2)).add contDiff_const :
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (3 / 2 : ℝ) * α₃ * p.1 ^ 2 + (1 / 2) * α₁))
    1 (Real.sqrt (α₃ + α₁ + α₀))
  obtain ⟨ε₂, hε₂, B, hB_cd, hB_c, hB'_c, hB0, hB'0, hB_ode⟩ := exists_smooth_ode2
    ((contDiff_const.mul (contDiff_fst.pow 2)).add contDiff_const :
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (3 / 2 : ℝ) * β₃ * p.1 ^ 2 + (1 / 2) * β₁))
    1 (Real.sqrt (β₃ + β₁ + β₀))
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      0 < A p.1 + B p.2 ∧ deriv A p.1 ≠ 0 ∧ deriv B p.2 ≠ 0 :=
    (((contAt_fst0 hA_c).add (contAt_snd0 hB_c)).eventually
      (isOpen_Ioi.mem_nhds (by change (0 : ℝ) < A 0 + B 0; rw [hA0, hB0]; norm_num))).and
      (((contAt_fst0 hA'_c).eventually_ne
        (by rw [hA'0]; exact (Real.sqrt_pos.mpr hPA_pos).ne')).and
        ((contAt_snd0 hB'_c).eventually_ne
          (by rw [hB'0]; exact (Real.sqrt_pos.mpr hPB_pos).ne')))
  obtain ⟨r, hr, hsub₁, hsub₂, hrP⟩ := exists_common_interval_of_eventually hε₁ hε₂ hev
  have hIA : ∀ x ∈ Ioo (-r) r, deriv A x ^ 2 = α₃ * A x ^ 3 + α₁ * A x + α₀ := fun x hx ↦ by
    have hz := eq_zero_of_hasDerivAt_zero_Ioo hr
      (φ := fun t ↦ deriv A t ^ 2 - (α₃ * A t ^ 3 + α₁ * A t + α₀))
      (by rw [hA0, hA'0, Real.sq_sqrt hPA_pos.le]; ring)
      (fun t ht ↦ by
        obtain ⟨hdA, hdA', _⟩ := hA_ode t (hsub₁ ht)
        exact ((hdA'.pow 2).sub
          ((((hdA.pow 3).const_mul α₃).add (hdA.const_mul α₁)).add_const α₀)).congr_deriv (by ring))
      x hx
    linarith
  have hIB : ∀ y ∈ Ioo (-r) r, deriv B y ^ 2 = β₃ * B y ^ 3 + β₁ * B y + β₀ := fun y hy ↦ by
    have hz := eq_zero_of_hasDerivAt_zero_Ioo hr
      (φ := fun t ↦ deriv B t ^ 2 - (β₃ * B t ^ 3 + β₁ * B t + β₀))
      (by rw [hB0, hB'0, Real.sq_sqrt hPB_pos.le]; ring)
      (fun t ht ↦ by
        obtain ⟨hdB, hdB', _⟩ := hB_ode t (hsub₂ ht)
        exact ((hdB'.pow 2).sub
          ((((hdB.pow 3).const_mul β₃).add (hdB.const_mul β₁)).add_const β₀)).congr_deriv (by ring))
      y hy
    linarith
  let f : ℝ → ℝ := fun w ↦ Real.exp (-c * w)
  let g : ℝ → ℝ := fun u ↦ -(1 / c) * Real.log u
  have hg_props := contDiffOn_two_of_hasDerivAt (V := Ioi (0 : ℝ)) isOpen_Ioi
    (g := g) (g₁ := fun u ↦ -(c * u)⁻¹) (g₂ := fun u ↦ (c * u ^ 2)⁻¹)
    (fun u hu ↦ ((Real.hasDerivAt_log (ne_of_gt hu)).const_mul (-(1 / c))).congr_deriv
      (by field_simp [hc, ne_of_gt hu]))
    (fun u hu ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ c * t) c u := by simpa using (hasDerivAt_id u).const_mul c
      exact ((hd1.inv (mul_ne_zero hc (ne_of_gt hu))).neg).congr_deriv
        (by field_simp [hc, ne_of_gt hu]))
    (ContinuousOn.inv₀ (continuousOn_const.mul (continuousOn_id.pow 2))
      (fun u hu ↦ mul_ne_zero hc (pow_ne_zero 2 (ne_of_gt hu))))
  have hpack := isFuncSep_comp_add_explicit (I := Ioo (-r) r) (J := Ioo (-r) r)
    (U := Set.univ) (V := Ioi (0 : ℝ)) (δ := δ)
    (Q := fun u ↦ c₁ * Real.exp (2 * c * u) + c₂ * Real.exp (-c * u))
    (f := f) (g := g) (A := A) (B := B)
    isOpen_Ioo isOpen_Ioo isOpen_univ isOpen_Ioi
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
    (fun u _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) u := by
        simpa using (hasDerivAt_id u).const_mul (-c)
      have hdf : HasDerivAt f (Real.exp (-c * u) * (-c)) u :=
        (Real.hasDerivAt_exp (-c * u)).comp u hd1
      rw [hdf.deriv]
      exact mul_ne_zero (Real.exp_pos _).ne' (neg_ne_zero.mpr hc))
    (fun _ _ _ _ huv ↦ mul_left_cancel₀ (neg_ne_zero.mpr hc) (Real.exp_injective huv))
    hg_props.1 (mapsTo_univ _ _)
    (fun u hu ↦ by
      dsimp only [f, g]
      rw [show -c * (-(1 / c) * Real.log u) = Real.log u by field_simp [hc], Real.exp_log hu])
    (hA_cd.mono hsub₁) (hB_cd.mono hsub₂) (fun p hp ↦ (hrP p hp).1)
    (fun p hp ↦ by
      rw [hg_props.2.1 _ (hrP p hp).1]
      exact ⟨neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hc (hrP p hp).1.ne')),
        (hrP p hp).2.1, (hrP p hp).2.2⟩)
    (fun p hp ↦ by
      set u := A p.1 + B p.2
      have hu : 0 < u := (hrP p hp).1
      rw [hg_props.2.1 u hu, hg_props.2.2 u hu, hIA p.1 hp.1, hIB p.2 hp.2,
        (hA_ode p.1 (hsub₁ hp.1)).2.2, (hB_ode p.2 (hsub₂ hp.2)).2.2]
      have hexp1 : Real.exp (2 * c * g u) = (u ^ 2)⁻¹ := by
        dsimp only [g]
        rw [show 2 * c * (-(1 / c) * Real.log u) = -(2 * Real.log u) by field_simp [hc],
          Real.exp_neg, show 2 * Real.log u = Real.log (u ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log (pow_pos hu 2)]
      have hexp2 : Real.exp (-c * g u) = u := by
        dsimp only [g]
        rw [show -c * (-(1 / c) * Real.log u) = Real.log u by field_simp [hc], Real.exp_log hu]
      rw [hexp1, hexp2]; dsimp only [α₃, β₃, u]
      exact case3_pde_alg (σ := σ) (a := A p.1) (b := B p.2) hc hu.ne' hσ2 h1_rel h0_rel)
  exact ⟨Ioo (-r) r, Ioo (-r) r, Set.univ, f, A, B, funcSepProfile f, _,
    isOpen_Ioo, ⟨0, neg_lt_zero.mpr hr, hr⟩, isOpen_Ioo, ⟨0, neg_lt_zero.mpr hr, hr⟩,
    isOpen_univ, hpack.1, hpack.2.1, hpack.2.2.1, hpack.2.2.2⟩

/-- Sufficiency for Case 2 of Proposition `\label{Q forms}`:
`Q(w) = c₁ exp(2 w) + c₂ exp(-w)` admits a local non-degenerate functionally separated solution
for every `δ ∈ {1, i}` and `c₁, c₂ ∈ ℝ`. -/
theorem qforms_case2_sufficient {δ : ℂ} (hδ : IsUnitImag δ) (c₁ c₂ : ℝ) :
    ∃ I J U : Set ℝ, ∃ f A B F : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      IsOpen I ∧ I.Nonempty ∧ IsOpen J ∧ J.Nonempty ∧ IsOpen U ∧
      IsNonlinearWaveSol (I ×ˢ J) δ (fun u ↦ c₁ * Real.exp (2 * u) + c₂ * Real.exp (-u)) w ∧
      IsFuncSepAdditive (I ×ˢ J) U f A B w ∧ IsFuncSepCompatible (I ×ˢ J) F w ∧
      ∀ p ∈ I ×ˢ J, partialFst w p * partialSnd w p ≠ 0 := by
  rw [show (fun u : ℝ ↦ c₁ * Real.exp (2 * u) + c₂ * Real.exp (-u)) =
      fun u ↦ c₁ * Real.exp (2 * 1 * u) + c₂ * Real.exp (-1 * u) by ext u; ring_nf]
  exact qforms_case3_sufficient hδ 1 c₁ c₂

/-- Sufficiency for Case 4 of Proposition `\label{Q forms}`:
`Q(w) = c₁ w + c₂ w log w` admits a local non-degenerate functionally separated solution for
every `δ ∈ {1, i}` and `c₁, c₂ ∈ ℝ`. -/
theorem qforms_case4_sufficient {δ : ℂ} (hδ : IsUnitImag δ) (c₁ c₂ : ℝ) :
    ∃ I J U : Set ℝ, ∃ f A B F : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      IsOpen I ∧ I.Nonempty ∧ IsOpen J ∧ J.Nonempty ∧ IsOpen U ∧
      IsNonlinearWaveSol (I ×ˢ J) δ (fun u ↦ c₁ * u + c₂ * u * Real.log u) w ∧
      IsFuncSepAdditive (I ×ˢ J) U f A B w ∧ IsFuncSepCompatible (I ×ˢ J) F w ∧
      ∀ p ∈ I ×ˢ J, partialFst w p * partialSnd w p ≠ 0 := by
  set σ : ℝ := unitImagSign δ
  have hσ2 : σ ^ 2 = 1 := hδ.unitImagSign_sq
  obtain ⟨ε₁, hε₁, A, hA_cd, _, hA'_c, _, hA'0, hA_ode⟩ := exists_smooth_ode2
    (((contDiff_const.mul contDiff_fst).add contDiff_const).sub (contDiff_snd.pow 2) :
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ c₂ * p.1 + c₁ - p.2 ^ 2)) 0 1
  obtain ⟨ε₂, hε₂, B, hB_cd, _, hB'_c, _, hB'0, hB_ode⟩ := exists_smooth_ode2
    ((contDiff_const.mul contDiff_fst).sub (contDiff_snd.pow 2) :
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ -σ * c₂ * p.1 - p.2 ^ 2)) 0 1
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), deriv A p.1 ≠ 0 ∧ deriv B p.2 ≠ 0 :=
    ((contAt_fst0 hA'_c).eventually_ne (by rw [hA'0]; norm_num)).and
      ((contAt_snd0 hB'_c).eventually_ne (by rw [hB'0]; norm_num))
  obtain ⟨r, hr, hsub₁, hsub₂, hrP⟩ := exists_common_interval_of_eventually hε₁ hε₂ hev
  have hpack := isFuncSep_comp_add_explicit (I := Ioo (-r) r) (J := Ioo (-r) r)
    (U := Ioi 0) (V := Set.univ) (δ := δ) (Q := fun u ↦ c₁ * u + c₂ * u * Real.log u)
    (f := Real.log) (g := Real.exp) (A := A) (B := B)
    isOpen_Ioo isOpen_Ioo isOpen_Ioi isOpen_univ
    (Real.contDiffOn_log.mono (fun _ hx ↦ ne_of_gt hx))
    (fun u hu ↦ by rw [Real.deriv_log]; exact inv_ne_zero (ne_of_gt hu))
    Real.log_injOn_pos Real.contDiff_exp.contDiffOn (fun u _ ↦ Real.exp_pos u)
    (fun u _ ↦ Real.log_exp u) (hA_cd.mono hsub₁) (hB_cd.mono hsub₂)
    (fun _ _ ↦ Set.mem_univ _)
    (fun p hp ↦ ⟨by rw [Real.deriv_exp]; exact (Real.exp_pos _).ne', (hrP p hp).1, (hrP p hp).2⟩)
    (fun p hp ↦ by
      have hexp2 : iteratedDeriv 2 Real.exp (A p.1 + B p.2) = Real.exp (A p.1 + B p.2) := by
        rw [← deriv_deriv_eq_iteratedDeriv_two, Real.deriv_exp, Real.deriv_exp]
      rw [hexp2, Real.deriv_exp, Real.log_exp, (hA_ode p.1 (hsub₁ hp.1)).2.2,
        (hB_ode p.2 (hsub₂ hp.2)).2.2]
      calc Real.exp (A p.1 + B p.2) * (deriv A p.1 ^ 2 - σ * deriv B p.2 ^ 2) +
            Real.exp (A p.1 + B p.2) *
              (c₂ * A p.1 + c₁ - deriv A p.1 ^ 2 - σ * (-σ * c₂ * B p.2 - deriv B p.2 ^ 2))
          = Real.exp (A p.1 + B p.2) * (c₁ + c₂ * A p.1 + σ ^ 2 * c₂ * B p.2) := by ring
        _ = c₁ * Real.exp (A p.1 + B p.2) + c₂ * Real.exp (A p.1 + B p.2) * (A p.1 + B p.2) := by
            rw [hσ2]; ring)
  exact ⟨Ioo (-r) r, Ioo (-r) r, Ioi 0, Real.log, A, B, funcSepProfile Real.log, _,
    isOpen_Ioo, ⟨0, neg_lt_zero.mpr hr, hr⟩, isOpen_Ioo, ⟨0, neg_lt_zero.mpr hr, hr⟩,
    isOpen_Ioi, hpack.1, hpack.2.1, hpack.2.2.1, hpack.2.2.2⟩

end Papers.arxiv_2310_06503
