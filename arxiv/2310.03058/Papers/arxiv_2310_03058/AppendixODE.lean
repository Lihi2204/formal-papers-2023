module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Banerjee, Urvashi Verma, Satyam
   Narayan Srivastava, Rana D. Parshad, "An \"adaptive\" approach to control explosive aphid
   populations", arXiv:2310.03058 (v2), https://arxiv.org/abs/2310.03058v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.ODE.ExistUnique
public import Papers.arxiv_2310_03058.Defs

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Appendix ODE Existence, Uniqueness, and Maximal Continuation (`lem:class1`)

This module formalizes Section 7 (Appendix) Lemma `lem:class1` of `arXiv:2310.03058v2` under
standard Lean axioms, together with non-autonomous finite-dimensional Banach space ODE existence,
uniqueness, gluing, and maximal-continuation helpers used by downstream VNLM and Appendix modules.

## Main declarations

* `IsODESolOn`, `IsMaximalODESolOn`, `IsGlobalODESolOn`: forward classical solutions of
  non-autonomous ODEs $x'(t) = g(t, x(t))$ in a normed vector space.
* `exists_uniform_picardLindelof`, `ode_glue_sol`: uniform local Picard-Lindelöf step and
  solution gluing on finite-dimensional Banach spaces.
* `ode_local_existence_unique`, `maximal_ode_unbounded`, `exists_maximal_ode_or_unbounded`:
  local existence, uniqueness, maximal interval continuation, and blow-up alternative for $C^1$
  time-dependent vector fields on finite-dimensional Banach spaces.
* `appendix_local_existence_and_blowup_alternative`: Lemma `lem:class1` (`eq:class1`).

## Source correspondence

* `sn-article.tex` (`arXiv:2310.03058v2`), Section 7 (Appendix):
  Lemma `lem:class1` (`sn-article.tex:977-988`).
-/

public section

open Filter Set Metric
open scoped NNReal Topology

namespace Papers.arxiv_2310_03058

/-! ### Non-Autonomous Banach-Space ODEs and Maximal Continuation (`lem:class1`) -/

/-- Forward classical solution $X : [t_0, T) \to E$ of $X'(t) = g(t, X(t))$ with $X(t_0) = x_0$. -/
def IsODESolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (X : ℝ → E) (T : ℝ) : Prop :=
  t₀ < T ∧ X t₀ = x₀ ∧ ContinuousOn X (Ico t₀ T) ∧
    ∀ t ∈ Ico t₀ T, HasDerivWithinAt X (g t (X t)) (Ici t₀) t

/-- Unfolding lemma for `IsODESolOn`. -/
theorem isODESolOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (X : ℝ → E) (T : ℝ) :
    IsODESolOn g t₀ x₀ X T ↔
      t₀ < T ∧ X t₀ = x₀ ∧ ContinuousOn X (Ico t₀ T) ∧
        ∀ t ∈ Ico t₀ T, HasDerivWithinAt X (g t (X t)) (Ici t₀) t := Iff.rfl

/-- Maximal forward existence interval $[t_0, T)$ for `IsODESolOn`. -/
def IsMaximalODESolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (X : ℝ → E) (T : ℝ) : Prop :=
  IsODESolOn g t₀ x₀ X T ∧ ∀ T' X', IsODESolOn g t₀ x₀ X' T' → T' ≤ T

/-- Unfolding lemma for `IsMaximalODESolOn`. -/
theorem isMaximalODESolOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (X : ℝ → E) (T : ℝ) :
    IsMaximalODESolOn g t₀ x₀ X T ↔
      IsODESolOn g t₀ x₀ X T ∧ ∀ T' X', IsODESolOn g t₀ x₀ X' T' → T' ≤ T := Iff.rfl

/-- Global forward classical solution $X : [t_0, \infty) \to E$ of $X'(t) = g(t, X(t))$. -/
def IsGlobalODESolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (X : ℝ → E) : Prop :=
  X t₀ = x₀ ∧ ContinuousOn X (Ici t₀) ∧
    ∀ t ≥ t₀, HasDerivWithinAt X (g t (X t)) (Ici t₀) t

/-- Unfolding lemma for `IsGlobalODESolOn`. -/
theorem isGlobalODESolOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (X : ℝ → E) :
    IsGlobalODESolOn g t₀ x₀ X ↔
      X t₀ = x₀ ∧ ContinuousOn X (Ici t₀) ∧
        ∀ t ≥ t₀, HasDerivWithinAt X (g t (X t)) (Ici t₀) t := Iff.rfl

/-- Restricting `IsODESolOn` to a shorter interval $[t_0, T_1)$ with $t_0 < T_1 \le T_2$. -/
theorem IsODESolOn.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E → E} {t₀ T₁ T₂ : ℝ} {x₀ : E} {X : ℝ → E}
    (hsol : IsODESolOn g t₀ x₀ X T₂) (hT₁ : t₀ < T₁) (hle : T₁ ≤ T₂) :
    IsODESolOn g t₀ x₀ X T₁ := by
  obtain ⟨_, hx0, hc, hd⟩ := hsol
  have hsub : Ico t₀ T₁ ⊆ Ico t₀ T₂ := Ico_subset_Ico_right hle
  exact ⟨hT₁, hx0, hc.mono hsub, fun t ht ↦ hd t (hsub ht)⟩

/-- Restricting a global forward ODE solution to $[t_0, T)$ for any $T > t_0$. -/
theorem IsGlobalODESolOn.toIsODESolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E → E} {t₀ T : ℝ} {x₀ : E} {X : ℝ → E}
    (hglob : IsGlobalODESolOn g t₀ x₀ X) (hT : t₀ < T) :
    IsODESolOn g t₀ x₀ X T := by
  obtain ⟨hx0, hc, hd⟩ := hglob
  exact ⟨hT, hx0, hc.mono Ico_subset_Ici_self, fun t ht ↦ hd t ht.1⟩

/-- Equivalence between `IsSystemSol` and autonomous `IsODESolOn` at $t_0 = 0$. -/
theorem isSystemSol_iff_isODESolOn {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (X0 : Fin m → ℝ) (X : ℝ → Fin m → ℝ) (T : ℝ) :
    IsSystemSol f X0 X T ↔ IsODESolOn (fun _ ↦ f) 0 X0 X T := by
  rw [isSystemSol_def, isODESolOn_def]

/-- Equivalence between `IsMaximalSystemSol` and autonomous `IsMaximalODESolOn` at $t_0 = 0$. -/
theorem isMaximalSystemSol_iff_isMaximalODESolOn {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (X0 : Fin m → ℝ) (X : ℝ → Fin m → ℝ) (T : ℝ) :
    IsMaximalSystemSol f X0 X T ↔ IsMaximalODESolOn (fun _ ↦ f) 0 X0 X T := by
  rw [isMaximalSystemSol_def, isMaximalODESolOn_def]
  simp_rw [isSystemSol_iff_isODESolOn]

private lemma exists_lipschitzOnWith_box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : ℝ → E → E} (hg : ContDiff ℝ 1 (Function.uncurry g))
    {a b R : ℝ} (hab : a ≤ b) (hR : 0 ≤ R) (x₀ : E) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith K (g t) (closedBall x₀ R) := by
  let S : Set (ℝ × E) := Icc a b ×ˢ closedBall x₀ R
  have hS_ne : S.Nonempty :=
    ⟨(a, x₀), ⟨left_mem_Icc.mpr hab, mem_closedBall_self hR⟩⟩
  have hS_comp : IsCompact S := isCompact_Icc.prod (isCompact_closedBall x₀ R)
  have hS_conv : Convex ℝ S := (convex_Icc a b).prod (convex_closedBall x₀ R)
  have hcont : Continuous (fun p : ℝ × E ↦ ‖fderiv ℝ (Function.uncurry g) p‖₊) :=
    (hg.continuous_fderiv one_ne_zero).nnNorm
  obtain ⟨pmax, _, hpmax⟩ := hS_comp.exists_isMaxOn hS_ne hcont.continuousOn
  refine ⟨‖fderiv ℝ (Function.uncurry g) pmax‖₊, fun t ht ↦ ?_⟩
  have hlip : LipschitzOnWith ‖fderiv ℝ (Function.uncurry g) pmax‖₊ (Function.uncurry g) S :=
    hS_conv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun p _ ↦ hg.contDiffAt.differentiableAt one_ne_zero)
      (fun p hp ↦ hpmax hp)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hdist := hlip.dist_le_mul (t, x) ⟨ht, hx⟩ (t, y) ⟨ht, hy⟩
  simpa [Function.uncurry, Prod.dist_eq] using hdist

private lemma exists_norm_le_box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : ℝ → E → E} (hg : ContDiff ℝ 1 (Function.uncurry g))
    {a b R : ℝ} (hab : a ≤ b) (hR : 0 ≤ R) (x₀ : E) :
    ∃ L : ℝ≥0, ∀ t ∈ Icc a b, ∀ x ∈ closedBall x₀ R, ‖g t x‖ ≤ L := by
  let S : Set (ℝ × E) := Icc a b ×ˢ closedBall x₀ R
  have hS_ne : S.Nonempty :=
    ⟨(a, x₀), ⟨left_mem_Icc.mpr hab, mem_closedBall_self hR⟩⟩
  have hS_comp : IsCompact S := isCompact_Icc.prod (isCompact_closedBall x₀ R)
  obtain ⟨pmax, _, hpmax⟩ := hS_comp.exists_isMaxOn hS_ne hg.continuous.nnNorm.continuousOn
  refine ⟨‖Function.uncurry g pmax‖₊, fun t ht x hx ↦ ?_⟩
  have hle : ‖Function.uncurry g (t, x)‖₊ ≤ ‖Function.uncurry g pmax‖₊ := hpmax ⟨ht, hx⟩
  exact_mod_cast hle

/-- Uniform local Picard-Lindelöf existence on a compact box
$[a, b] \times \overline{B}(0, M_0)$ with uniform existence step $\delta > 0$. -/
theorem exists_uniform_picardLindelof {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : ℝ → E → E} (hg : ContDiff ℝ 1 (Function.uncurry g))
    {a b M0 r0 : ℝ} (hab : a ≤ b) (hM0 : 0 ≤ M0) (hr0 : 0 < r0) :
    ∃ δ > 0, ∀ t₀ ∈ Icc a b, ∀ x₀ ∈ closedBall (0 : E) M0,
      ∃ Y : ℝ → E, IsODESolOn g t₀ x₀ Y (t₀ + δ) ∧
        (∀ t ∈ Ico t₀ (t₀ + δ), Y t ∈ closedBall (0 : E) (M0 + r0)) ∧
        (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt Y (g t (Y t)) t) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_box hg (a := a - 1) (b := b + 1) (R := M0 + r0)
    (by linarith) (by positivity) 0
  obtain ⟨L, hL⟩ := exists_norm_le_box hg (a := a - 1) (b := b + 1) (R := M0 + r0)
    (by linarith) (by positivity) 0
  let δ : ℝ := min 1 (r0 / ((L : ℝ) + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ, fun t₀ ht₀ x₀ hx₀ ↦ ?_⟩
  have ht_sub : Icc (t₀ - δ) (t₀ + δ) ⊆ Icc (a - 1) (b + 1) := fun t ht ↦
    ⟨by linarith [ht.1, ht₀.1, min_le_left 1 (r0 / ((L : ℝ) + 1))],
     by linarith [ht.2, ht₀.2, min_le_left 1 (r0 / ((L : ℝ) + 1))]⟩
  have hball_sub : closedBall x₀ r0 ⊆ closedBall (0 : E) (M0 + r0) := by
    intro y hy
    rw [mem_closedBall, dist_zero_right] at hx₀ ⊢
    rw [mem_closedBall, dist_eq_norm] at hy
    calc ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_le_norm_sub_add y x₀
      _ ≤ r0 + M0 := add_le_add hy hx₀
      _ = M0 + r0 := add_comm _ _
  have hpl : IsPicardLindelof g (tmin := t₀ - δ) (tmax := t₀ + δ)
      ⟨t₀, by simp [le_of_lt hδ]⟩ x₀ ⟨r0, le_of_lt hr0⟩ 0 L K := by
    refine
      { lipschitzOnWith := fun t ht ↦ (hK t (ht_sub ht)).mono hball_sub
        continuousOn := fun x _ ↦
          (hg.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
        norm_le := fun t ht x hx ↦ hL t (ht_sub ht) x (hball_sub hx)
        mul_max_le := ?_ }
    simp only [add_sub_cancel_left, sub_sub_cancel, max_self]
    calc (L : ℝ) * δ ≤ (L : ℝ) * (r0 / ((L : ℝ) + 1)) := by
          gcongr
          exact min_le_right _ _
      _ = ((L : ℝ) / ((L : ℝ) + 1)) * r0 := by ring
      _ ≤ 1 * r0 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = r0 := one_mul _
      _ ≤ ↑(⟨r0, le_of_lt hr0⟩ : ℝ≥0) - ↑(0 : ℝ≥0) := by simp
  obtain ⟨Y, hY0, hYd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hIco_sub : Ico t₀ (t₀ + δ) ⊆ Icc (t₀ - δ) (t₀ + δ) := fun t ht ↦
    ⟨by linarith [ht.1], le_of_lt ht.2⟩
  have hY_cont : ContinuousOn Y (Icc t₀ (t₀ + δ)) :=
    (HasDerivWithinAt.continuousOn hYd).mono (fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩)
  have hY_ball : ∀ t ∈ Ico t₀ (t₀ + δ), Y t ∈ closedBall x₀ r0 := by
    by_contra! hex
    obtain ⟨t_out, ht_out_mem, ht_out_not⟩ := hex
    rw [mem_closedBall, dist_eq_norm, not_le] at ht_out_not
    let S_bad : Set ℝ := {s ∈ Icc t₀ (t₀ + δ) | r0 ≤ ‖Y s - x₀‖}
    have hS_ne : S_bad.Nonempty :=
      ⟨t_out, ⟨⟨ht_out_mem.1, le_of_lt ht_out_mem.2⟩, le_of_lt ht_out_not⟩⟩
    have hS_closed : IsClosed S_bad := by
      have hfn : ContinuousOn (fun s ↦ ‖Y s - x₀‖) (Icc t₀ (t₀ + δ)) :=
        (hY_cont.sub continuousOn_const).norm
      exact hfn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let τ : ℝ := sInf S_bad
    have hS_bdd : BddBelow S_bad := ⟨t₀, by rintro s ⟨⟨hs0, _⟩, _⟩; exact hs0⟩
    have hτ_mem : τ ∈ S_bad := hS_closed.csInf_mem hS_ne hS_bdd
    have hτ_ne0 : τ ≠ t₀ := by
      intro h0
      have hle : r0 ≤ ‖Y t₀ - x₀‖ := h0 ▸ hτ_mem.2
      rw [hY0, sub_self, norm_zero] at hle
      linarith
    have hτ_pos : t₀ < τ := lt_of_le_of_ne hτ_mem.1.1 (Ne.symm hτ_ne0)
    have h_before : ∀ s ∈ Ico t₀ τ, Y s ∈ closedBall x₀ r0 := by
      intro s hs
      by_contra hnot
      rw [mem_closedBall, dist_eq_norm, not_le] at hnot
      have hs_bad : s ∈ S_bad :=
        ⟨⟨hs.1, le_trans (le_of_lt hs.2) hτ_mem.1.2⟩, le_of_lt hnot⟩
      exact not_lt_of_ge (csInf_le hS_bdd hs_bad) hs.2
    have h_on_Icc : ∀ s ∈ Icc t₀ τ, Y s ∈ closedBall x₀ r0 := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · rw [mem_closedBall, dist_eq_norm]
        have hcont_at : ContinuousWithinAt (fun u ↦ ‖Y u - x₀‖) (Ico t₀ τ) τ :=
          ((hY_cont.sub continuousOn_const).norm.continuousWithinAt hτ_mem.1).mono
            (fun u hu ↦ ⟨hu.1, le_trans (le_of_lt hu.2) hτ_mem.1.2⟩)
        have : (nhdsWithin τ (Ico t₀ τ)).NeBot := right_nhdsWithin_Ico_neBot hτ_pos
        refine le_of_tendsto hcont_at ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        simpa [mem_closedBall, dist_eq_norm] using h_before u hu
      · exact h_before s ⟨hs.1, hlt⟩
    have hderiv_Icc : ∀ s ∈ Icc t₀ τ, HasDerivWithinAt Y (g s (Y s)) (Icc t₀ τ) s := by
      intro s hs
      exact (hYd s ⟨by linarith [hs.1], le_trans hs.2 hτ_mem.1.2⟩).mono
        (fun u hu ↦ ⟨by linarith [hu.1], le_trans hu.2 hτ_mem.1.2⟩)
    have hbound_Icc : ∀ s ∈ Icc t₀ τ, ‖g s (Y s)‖ ≤ (L : ℝ) := by
      intro s hs
      exact hL s (ht_sub ⟨by linarith [hs.1], le_trans hs.2 hτ_mem.1.2⟩) (Y s)
        (hball_sub (h_on_Icc s hs))
    have hmvt := (convex_Icc t₀ τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv_Icc hbound_Icc (left_mem_Icc.mpr (le_of_lt hτ_pos))
      (right_mem_Icc.mpr (le_of_lt hτ_pos))
    rw [hY0, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hτ_pos)] at hmvt
    have hLδ_lt : (L : ℝ) * (τ - t₀) < r0 := by
      calc (L : ℝ) * (τ - t₀) ≤ (L : ℝ) * δ := by
            gcongr
            linarith [hτ_mem.1.2]
        _ < ((L : ℝ) + 1) * δ := by
            gcongr
            linarith
        _ ≤ ((L : ℝ) + 1) * (r0 / ((L : ℝ) + 1)) := by
            gcongr
            exact min_le_right _ _
        _ = r0 := by
            field_simp [show (L : ℝ) + 1 ≠ 0 by positivity]
    linarith [hτ_mem.2]
  refine ⟨Y, ⟨by linarith, hY0, hY_cont.mono Ico_subset_Icc_self, fun t ht ↦ ?_⟩,
    fun t ht ↦ hball_sub (hY_ball t ht), fun t ht ↦ ?_⟩
  · have hnhds : Icc (t₀ - δ) (t₀ + δ) ∈ nhdsWithin t (Ici t₀) := by
      rw [mem_nhdsWithin]
      refine ⟨Ioo (t₀ - δ) (t₀ + δ), isOpen_Ioo, ⟨by linarith [ht.1], ht.2⟩, ?_⟩
      intro s hs
      exact ⟨le_of_lt hs.1.1, le_of_lt hs.1.2⟩
    exact (hYd t (hIco_sub ht)).mono_of_mem_nhdsWithin hnhds
  · exact (hYd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private lemma ode_eqOn_of_isODESolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : ℝ → E → E} (hg : ContDiff ℝ 1 (Function.uncurry g))
    {t₀ T : ℝ} {x₀ : E} {X₁ X₂ : ℝ → E}
    (h₁ : IsODESolOn g t₀ x₀ X₁ T) (h₂ : IsODESolOn g t₀ x₀ X₂ T) :
    EqOn X₁ X₂ (Ico t₀ T) := by
  intro t₁ ht₁
  rcases eq_or_lt_of_le ht₁.1 with rfl | ht₀_lt
  · rw [h₁.2.1, h₂.2.1]
  · have hsub : Icc t₀ t₁ ⊆ Ico t₀ T := Icc_subset_Ico_right ht₁.2
    have hc₁ : ContinuousOn X₁ (Icc t₀ t₁) := h₁.2.2.1.mono hsub
    have hc₂ : ContinuousOn X₂ (Icc t₀ t₁) := h₂.2.2.1.mono hsub
    have hcomp : IsCompact (X₁ '' Icc t₀ t₁ ∪ X₂ '' Icc t₀ t₁) :=
      (isCompact_Icc.image_of_continuousOn hc₁).union (isCompact_Icc.image_of_continuousOn hc₂)
    obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.exists_norm_le
    let R : ℝ := max R₀ 0
    have hR : 0 ≤ R := le_max_right _ _
    obtain ⟨K, hK⟩ := exists_lipschitzOnWith_box hg (le_of_lt ht₀_lt) hR 0
    have hmem₁ : ∀ t ∈ Ico t₀ t₁, X₁ t ∈ closedBall (0 : E) R := by
      intro t ht
      rw [mem_closedBall, dist_zero_right]
      exact (hR₀ (X₁ t) (Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)).trans (le_max_left _ _)
    have hmem₂ : ∀ t ∈ Ico t₀ t₁, X₂ t ∈ closedBall (0 : E) R := by
      intro t ht
      rw [mem_closedBall, dist_zero_right]
      exact (hR₀ (X₂ t) (Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩)).trans (le_max_left _ _)
    have heq := ODE_solution_unique_of_mem_Icc_right
      (fun t ht ↦ hK t (Ico_subset_Icc_self ht))
      hc₁ (fun t ht ↦ (h₁.2.2.2 t (hsub (Ico_subset_Icc_self ht))).mono (Ici_subset_Ici.mpr ht.1))
      hmem₁
      hc₂ (fun t ht ↦ (h₂.2.2.2 t (hsub (Ico_subset_Icc_self ht))).mono (Ici_subset_Ici.mpr ht.1))
      hmem₂
      (by rw [h₁.2.1, h₂.2.1])
    exact heq (right_mem_Icc.mpr (le_of_lt ht₀_lt))

/-- Concatenating two overlapping classical ODE solutions at an interior junction $s$. -/
theorem ode_glue_sol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E → E} {t₀ s T₁ T₂ : ℝ} {x₀ : E} {X₁ X₂ : ℝ → E}
    (ht₀s : t₀ < s) (hsT₁ : s < T₁) (hsT₂ : s < T₂)
    (h₁ : IsODESolOn g t₀ x₀ X₁ T₁) (h₂ : IsODESolOn g s (X₁ s) X₂ T₂) :
    IsODESolOn g t₀ x₀ (fun t ↦ if t < s then X₁ t else X₂ t) T₂ := by
  let Z : ℝ → E := fun t ↦ if t < s then X₁ t else X₂ t
  have hZ_left : EqOn Z X₁ (Icc t₀ s) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp [Z, h₂.2.1]
    · simp [Z, hlt]
  have hZ_right : EqOn Z X₂ (Ico s T₂) := by
    intro t ht
    simp [Z, not_lt.mpr ht.1]
  have hc_left : ContinuousOn Z (Icc t₀ s) :=
    (h₁.2.2.1.mono (Icc_subset_Ico_right hsT₁)).congr hZ_left
  have hc_right : ContinuousOn Z (Ico s T₂) :=
    h₂.2.2.1.congr hZ_right
  refine ⟨lt_trans ht₀s hsT₂, by simp [ht₀s, h₁.2.1], ?_, ?_⟩
  · intro t ht
    rcases lt_trichotomy t s with hlt | heq | hgt
    · have hnhds : Icc t₀ s ∈ nhdsWithin t (Ico t₀ T₂) := by
        rw [mem_nhdsWithin]
        refine ⟨Iio s, isOpen_Iio, hlt, fun u hu ↦ ⟨hu.2.1, le_of_lt hu.1⟩⟩
      exact (hc_left t ⟨ht.1, le_of_lt hlt⟩).mono_of_mem_nhdsWithin hnhds
    · rw [heq]
      have hunion : Icc t₀ s ∪ Ico s T₂ = Ico t₀ T₂ := by
        ext u
        simp only [mem_union, mem_Icc, mem_Ico]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, lt_of_le_of_lt h2 hsT₂⟩
          · exact ⟨le_trans (le_of_lt ht₀s) h1, h2⟩
        · rintro ⟨h1, h2⟩
          rcases le_or_gt u s with hle | hgt'
          · exact Or.inl ⟨h1, hle⟩
          · exact Or.inr ⟨le_of_lt hgt', h2⟩
      rw [← hunion]
      exact (hc_left s ⟨le_of_lt ht₀s, le_rfl⟩).union (hc_right s ⟨le_rfl, hsT₂⟩)
    · have hnhds : Ico s T₂ ∈ nhdsWithin t (Ico t₀ T₂) := by
        rw [mem_nhdsWithin]
        refine ⟨Ioi s, isOpen_Ioi, hgt, fun u hu ↦ ⟨le_of_lt hu.1, hu.2.2⟩⟩
      exact (hc_right t ⟨le_of_lt hgt, ht.2⟩).mono_of_mem_nhdsWithin hnhds
  · intro t ht
    rcases lt_trichotomy t s with hlt | heq | hgt
    · have hev : Z =ᶠ[𝓝 t] X₁ := by
        filter_upwards [Iio_mem_nhds hlt] with u hu
        simp [Z, show u < s from hu]
      have hder := (h₁.2.2.2 t ⟨ht.1, lt_trans hlt hsT₁⟩).congr_of_eventuallyEq
        (hev.filter_mono nhdsWithin_le_nhds) (by simp [Z, hlt])
      simpa [Z, hlt] using hder
    · rw [heq]
      have hder₁ : HasDerivAt X₁ (g s (X₁ s)) s :=
        (h₁.2.2.2 s ⟨le_of_lt ht₀s, hsT₁⟩).hasDerivAt (Ici_mem_nhds ht₀s)
      have hleft_nhds : Icc t₀ s ∈ nhdsWithin s (Iic s) := by
        rw [mem_nhdsWithin]
        refine ⟨Ioi t₀, isOpen_Ioi, ht₀s, fun u hu ↦ ⟨le_of_lt hu.1, hu.2⟩⟩
      have hder_left : HasDerivWithinAt Z (g s (Z s)) (Iic s) s := by
        have hev_l : Z =ᶠ[nhdsWithin s (Iic s)] X₁ := by
          rw [EventuallyEq, Filter.eventually_iff_exists_mem]
          exact ⟨Icc t₀ s, hleft_nhds, hZ_left⟩
        have h1 : HasDerivWithinAt Z (g s (X₁ s)) (Iic s) s :=
          hder₁.hasDerivWithinAt.congr_of_eventuallyEq hev_l (hZ_left ⟨le_of_lt ht₀s, le_rfl⟩)
        simpa [hZ_left ⟨le_of_lt ht₀s, le_rfl⟩] using h1
      have hright_nhds : Ico s T₂ ∈ nhdsWithin s (Ici s) := by
        rw [mem_nhdsWithin]
        refine ⟨Iio T₂, isOpen_Iio, hsT₂, fun u hu ↦ ⟨hu.2, hu.1⟩⟩
      have hder_right : HasDerivWithinAt Z (g s (Z s)) (Ici s) s := by
        have hev_r : Z =ᶠ[nhdsWithin s (Ici s)] X₂ := by
          rw [EventuallyEq, Filter.eventually_iff_exists_mem]
          exact ⟨Ico s T₂, hright_nhds, hZ_right⟩
        have h2 : HasDerivWithinAt Z (g s (X₂ s)) (Ici s) s :=
          (h₂.2.2.2 s ⟨le_rfl, hsT₂⟩).congr_of_eventuallyEq hev_r (hZ_right ⟨le_rfl, hsT₂⟩)
        simpa [hZ_right ⟨le_rfl, hsT₂⟩] using h2
      have hunion : Iic s ∪ Ici s = univ := Iic_union_Ici
      have hder_all : HasDerivAt Z (g s (Z s)) s := by
        rw [← hasDerivWithinAt_univ, ← hunion]
        exact hder_left.union hder_right
      exact hder_all.hasDerivWithinAt
    · have hder₂ : HasDerivAt X₂ (g t (X₂ t)) t :=
        (h₂.2.2.2 t ⟨le_of_lt hgt, ht.2⟩).hasDerivAt (Ici_mem_nhds hgt)
      have hev : Z =ᶠ[𝓝 t] X₂ := by
        filter_upwards [Ioi_mem_nhds hgt] with u hu
        simp [Z, not_lt.mpr (le_of_lt hu)]
      have hder' : HasDerivAt Z (g t (X₂ t)) t := hder₂.congr_of_eventuallyEq hev
      simpa [Z, not_lt.mpr (le_of_lt hgt)] using hder'.hasDerivWithinAt

/-- Local existence and uniqueness for $C^1$ non-autonomous ODEs on finite-dimensional Banach
spaces. -/
theorem ode_local_existence_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : ℝ → E → E} (hg : ContDiff ℝ 1 (Function.uncurry g))
    (t₀ : ℝ) (x₀ : E) :
    (∃ T > t₀, ∃ X : ℝ → E, IsODESolOn g t₀ x₀ X T) ∧
      (∀ T X₁ X₂, IsODESolOn g t₀ x₀ X₁ T → IsODESolOn g t₀ x₀ X₂ T → EqOn X₁ X₂ (Ico t₀ T)) := by
  refine ⟨?_, fun _ _ _ h₁ h₂ ↦ ode_eqOn_of_isODESolOn hg h₁ h₂⟩
  obtain ⟨δ, hδ, hstep⟩ := exists_uniform_picardLindelof hg (a := t₀) (b := t₀)
    (M0 := ‖x₀‖) (r0 := 1) le_rfl (norm_nonneg x₀) zero_lt_one
  obtain ⟨Y, hY, _, _⟩ := hstep t₀ (left_mem_Icc.mpr le_rfl) x₀ (by simp [mem_closedBall])
  exact ⟨t₀ + δ, by linarith, Y, hY⟩

/-- No bounded maximal forward solution exists on any finite interval $[t_0, T^*)$ for a $C^1$
non-autonomous ODE on a finite-dimensional Banach space. -/
theorem maximal_ode_unbounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : ℝ → E → E} (hg : ContDiff ℝ 1 (Function.uncurry g))
    {t₀ Tstar : ℝ} {x₀ : E} {X : ℝ → E}
    (hmax : IsMaximalODESolOn g t₀ x₀ X Tstar) :
    ¬ BddAbove (Set.range fun t : Ico t₀ Tstar ↦ ‖X t‖) := by
  intro hbdd
  obtain ⟨R₀, hR₀⟩ := hbdd
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hX_bdd : ∀ t ∈ Ico t₀ Tstar, ‖X t‖ ≤ R := fun t ht ↦
    (hR₀ ⟨⟨t, ht⟩, rfl⟩).trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := exists_norm_le_box hg (a := t₀) (b := Tstar + 1) (R := R + 1)
    (by linarith [hmax.1.1]) (by positivity) 0
  have hderiv_bdd : ∀ t ∈ Ico t₀ Tstar, ‖g t (X t)‖ ≤ (M : ℝ) := by
    intro t ht
    refine hM t ⟨ht.1, by linarith [ht.2]⟩ (X t) ?_
    rw [mem_closedBall, dist_zero_right]
    linarith [hX_bdd t ht]
  have hlip_X : ∀ t₁ ∈ Ico t₀ Tstar, ∀ t₂ ∈ Ico t₀ Tstar,
      ‖X t₁ - X t₂‖ ≤ (M : ℝ) * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    have hmvt := (convex_Ico t₀ Tstar).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hmax.1.2.2.2 t ht).mono Ico_subset_Ici_self) hderiv_bdd ht₂ ht₁
    simpa [Real.norm_eq_abs] using hmvt
  let u : ℕ → ℝ := fun n ↦ Tstar - (Tstar - t₀) / ((n : ℝ) + 2)
  have hu_mem : ∀ n : ℕ, u n ∈ Ico t₀ Tstar := by
    intro n
    have hpos : 0 < Tstar - t₀ := sub_pos.mpr hmax.1.1
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨?_, ?_⟩
    · have hdiv : (Tstar - t₀) / ((n : ℝ) + 2) < Tstar - t₀ := div_lt_self hpos hden
      dsimp only [u]
      linarith
    · have hdiv : 0 < (Tstar - t₀) / ((n : ℝ) + 2) := by positivity
      dsimp only [u]
      linarith
  have hu_tend : Tendsto u atTop (𝓝 Tstar) := by
    have h0 : Tendsto (fun n : ℕ ↦ (Tstar - t₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [u] using tendsto_const_nhds.sub h0
  have hcauchy : CauchySeq (fun n ↦ X (u n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_tend.cauchySeq (ε / ((M : ℝ) + 1)) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖X (u m) - X (u n)‖ ≤ (M : ℝ) * |u m - u n| := hlip_X (u m) (hu_mem m) (u n) (hu_mem n)
      _ ≤ ((M : ℝ) + 1) * dist (u m) (u n) := by
          rw [Real.dist_eq]
          gcongr
          linarith
      _ < ((M : ℝ) + 1) * (ε / ((M : ℝ) + 1)) := by
          gcongr
          exact hN m hm n hn
      _ = ε := by field_simp [show (M : ℝ) + 1 ≠ 0 by positivity]
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim_est : ∀ t ∈ Ico t₀ Tstar, ‖X t - xStar‖ ≤ (M : ℝ) * |t - Tstar| := by
    intro t ht
    have htend_lhs : Tendsto (fun n ↦ ‖X t - X (u n)‖) atTop (𝓝 ‖X t - xStar‖) :=
      (tendsto_const_nhds.sub hxStar).norm
    have htend_rhs : Tendsto (fun n ↦ (M : ℝ) * |t - u n|) atTop (𝓝 ((M : ℝ) * |t - Tstar|)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hu_tend).abs
    exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
      (Eventually.of_forall fun n ↦ hlip_X t ht (u n) (hu_mem n))
  have hxStar_norm : ‖xStar‖ ≤ R :=
    le_of_tendsto hxStar.norm (Eventually.of_forall fun n ↦ hX_bdd (u n) (hu_mem n))
  obtain ⟨ε, hε, hstep⟩ := exists_uniform_picardLindelof hg (a := Tstar) (b := Tstar)
    (M0 := R) (r0 := 1) le_rfl hR zero_lt_one
  obtain ⟨Y, hY, _, hY_two_sided⟩ := hstep Tstar (left_mem_Icc.mpr le_rfl) xStar
    (by rw [mem_closedBall, dist_zero_right]; exact hxStar_norm)
  let δ : ℝ := min ((Tstar - t₀) / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr hmax.1.1)) (half_pos hε)
  let s : ℝ := Tstar - δ
  have ht₀s : t₀ < s := by
    have : δ ≤ (Tstar - t₀) / 2 := min_le_left _ _
    dsimp only [s]
    linarith [hmax.1.1]
  have hsT : s < Tstar := by dsimp only [s]; linarith
  let X_ext : ℝ → E := fun t ↦ if t < Tstar then X t else xStar
  have hX_ext_est : ∀ t ∈ Icc s Tstar, ‖X_ext t - xStar‖ ≤ (M : ℝ) * |t - Tstar| := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp [X_ext]
    · simp only [X_ext, hlt, ↓reduceIte]
      exact hlim_est t ⟨le_trans (le_of_lt ht₀s) ht.1, hlt⟩
  have hX_ext_cont : ContinuousOn X_ext (Icc s Tstar) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with heq | hlt
    · rw [heq]
      rw [Metric.continuousWithinAt_iff]
      intro η hη
      refine ⟨η / ((M : ℝ) + 1), by positivity, fun u hu hdist ↦ ?_⟩
      rw [dist_eq_norm]
      simp only [X_ext, lt_irrefl, ↓reduceIte]
      calc ‖X_ext u - xStar‖ ≤ (M : ℝ) * |u - Tstar| := hX_ext_est u hu
        _ ≤ ((M : ℝ) + 1) * dist u Tstar := by
            rw [Real.dist_eq]
            gcongr
            linarith
        _ < ((M : ℝ) + 1) * (η / ((M : ℝ) + 1)) := by
            gcongr
        _ = η := by field_simp [show (M : ℝ) + 1 ≠ 0 by positivity]
    · have hnhds : Iio Tstar ∈ 𝓝 t := Iio_mem_nhds hlt
      have hev : X_ext =ᶠ[𝓝 t] X := by
        filter_upwards [hnhds] with u hu
        simp only [X_ext, show u < Tstar from hu, ↓reduceIte]
      have hc : ContinuousWithinAt X (Icc s Tstar) t :=
        (hmax.1.2.2.1 t ⟨le_trans (le_of_lt ht₀s) ht.1, hlt⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Iio Tstar, isOpen_Iio, hlt,
            fun u hu ↦ ⟨le_trans (le_of_lt ht₀s) hu.2.1, hu.1⟩⟩)
      exact hc.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) (by simp [X_ext, hlt])
  have hX_ext_left_Tstar : HasDerivWithinAt X_ext (g Tstar (X_ext Tstar)) (Iic Tstar) Tstar := by
    have hdiff_Ioo : DifferentiableOn ℝ X_ext (Ioo s Tstar) := by
      intro t ht
      have hlt : t < Tstar := ht.2
      have hev : X_ext =ᶠ[𝓝 t] X := by
        filter_upwards [Iio_mem_nhds hlt] with u hu
        simp [X_ext, show u < Tstar from hu]
      have hder : HasDerivAt X (g t (X t)) t :=
        (hmax.1.2.2.2 t ⟨le_trans (le_of_lt ht₀s) (le_of_lt ht.1), hlt⟩).hasDerivAt
          (Ici_mem_nhds (lt_of_lt_of_le ht₀s (le_of_lt ht.1)))
      have hder' : HasDerivAt X_ext (g t (X_ext t)) t := by
        simpa [X_ext, hlt] using hder.congr_of_eventuallyEq hev
      exact hder'.differentiableAt.differentiableWithinAt
    have htend_der : Tendsto (fun t ↦ deriv X_ext t) (nhdsWithin Tstar (Iio Tstar))
        (𝓝 (g Tstar (X_ext Tstar))) := by
      have hev_der : (fun t ↦ deriv X_ext t) =ᶠ[nhdsWithin Tstar (Iio Tstar)]
          (fun t ↦ g t (X_ext t)) := by
        rw [EventuallyEq, Filter.eventually_iff_exists_mem]
        refine ⟨Ioo s Tstar, Ioo_mem_nhdsLT hsT, fun t ht ↦ ?_⟩
        have hlt : t < Tstar := ht.2
        have hev : X_ext =ᶠ[𝓝 t] X := by
          filter_upwards [Iio_mem_nhds hlt] with u hu
          simp [X_ext, show u < Tstar from hu]
        have hder : HasDerivAt X (g t (X t)) t :=
          (hmax.1.2.2.2 t ⟨le_trans (le_of_lt ht₀s) (le_of_lt ht.1), hlt⟩).hasDerivAt
            (Ici_mem_nhds (lt_of_lt_of_le ht₀s (le_of_lt ht.1)))
        have hder' : HasDerivAt X_ext (g t (X_ext t)) t := by
          simpa [X_ext, hlt] using hder.congr_of_eventuallyEq hev
        exact hder'.deriv
      refine Tendsto.congr' hev_der.symm ?_
      have hcont_left : ContinuousWithinAt X_ext (Iio Tstar) Tstar :=
        (hX_ext_cont Tstar (right_mem_Icc.mpr (le_of_lt hsT))).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Ioi s, isOpen_Ioi, hsT,
            fun u hu ↦ ⟨le_of_lt hu.1, le_of_lt hu.2⟩⟩)
      have hpair : Tendsto (fun t ↦ (t, X_ext t)) (nhdsWithin Tstar (Iio Tstar))
          (𝓝 (Tstar, X_ext Tstar)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds hcont_left
      exact (hg.continuous.tendsto (Tstar, X_ext Tstar)).comp hpair
    exact hasDerivWithinAt_Iic_of_tendsto_deriv hdiff_Ioo
      ((hX_ext_cont Tstar (right_mem_Icc.mpr (le_of_lt hsT))).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsLT hsT) htend_der
  have hY_Ioo : ∀ t ∈ Icc s Tstar, HasDerivAt Y (g t (Y t)) t := by
    intro t ht
    refine hY_two_sided t ⟨?_, ?_⟩
    · have : δ ≤ ε / 2 := min_le_right _ _
      dsimp only [s] at ht
      linarith [ht.1, hε]
    · linarith [ht.2, hε]
  have hY_cont : ContinuousOn Y (Icc s Tstar) :=
    HasDerivAt.continuousOn hY_Ioo
  have hcomp_ext : IsCompact (X_ext '' Icc s Tstar ∪ Y '' Icc s Tstar) :=
    (isCompact_Icc.image_of_continuousOn hX_ext_cont).union
      (isCompact_Icc.image_of_continuousOn hY_cont)
  obtain ⟨R₁, hR₁⟩ := hcomp_ext.isBounded.exists_norm_le
  obtain ⟨K₁, hK₁⟩ := exists_lipschitzOnWith_box hg (le_of_lt hsT) (le_max_right R₁ 0) 0
  have heq_left := ODE_solution_unique_of_mem_Icc_left
    (fun t ht ↦ hK₁ t (Ioc_subset_Icc_self ht))
    hX_ext_cont
    (fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with heq | hlt
      · rw [heq]; exact hX_ext_left_Tstar
      · have hev : X_ext =ᶠ[𝓝 t] X := by
          filter_upwards [Iio_mem_nhds hlt] with u hu
          simp [X_ext, show u < Tstar from hu]
        have hder : HasDerivAt X (g t (X t)) t :=
          (hmax.1.2.2.2 t ⟨le_trans (le_of_lt ht₀s) (le_of_lt ht.1), hlt⟩).hasDerivAt
            (Ici_mem_nhds (lt_of_lt_of_le ht₀s (le_of_lt ht.1)))
        have hder' : HasDerivAt X_ext (g t (X_ext t)) t := by
          simpa [X_ext, hlt] using hder.congr_of_eventuallyEq hev
        exact hder'.hasDerivWithinAt)
    (fun t ht ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact (hR₁ (X_ext t) (Or.inl ⟨t, Ioc_subset_Icc_self ht, rfl⟩)).trans (le_max_left _ _))
    hY_cont
    (fun t ht ↦ (hY_Ioo t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact (hR₁ (Y t) (Or.inr ⟨t, Ioc_subset_Icc_self ht, rfl⟩)).trans (le_max_left _ _))
    (by simp [X_ext, hY.2.1])
  have hXs_eq : X s = Y s := by
    have h1 := heq_left (left_mem_Icc.mpr (le_of_lt hsT))
    simpa [X_ext, hsT] using h1
  have hY_all : ∀ t ∈ Ico s (Tstar + ε), HasDerivAt Y (g t (Y t)) t := by
    intro t ht
    have hδ_le : δ ≤ ε / 2 := min_le_right _ _
    refine hY_two_sided t ⟨?_, ht.2⟩
    dsimp only [s] at ht
    linarith [ht.1, hε]
  have hY_shift : IsODESolOn g s (X s) Y (Tstar + ε) := by
    rw [hXs_eq]
    refine ⟨by linarith [hsT, hε], rfl, ?_, fun t ht ↦ (hY_all t ht).hasDerivWithinAt⟩
    intro t ht
    exact (hY_all t ht).continuousAt.continuousWithinAt
  have hZ := ode_glue_sol ht₀s hsT (by linarith [hsT, hε]) hmax.1 hY_shift
  linarith [hmax.2 (Tstar + ε) _ hZ]

/-- Maximal-interval continuation dichotomy for $C^1$ non-autonomous ODEs on finite-dimensional
Banach spaces: either a global forward solution exists on $[t_0, \infty)$, or there exists a
maximal forward solution on $[t_0, T^*)$ whose norm is unbounded on $[t_0, T^*)$. -/
theorem exists_maximal_ode_or_unbounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : ℝ → E → E} (hg : ContDiff ℝ 1 (Function.uncurry g))
    (t₀ : ℝ) (x₀ : E) :
    (∃ X : ℝ → E, IsGlobalODESolOn g t₀ x₀ X) ∨
      ∃ Tstar > t₀, ∃ X : ℝ → E, IsMaximalODESolOn g t₀ x₀ X Tstar ∧
        ¬ BddAbove (Set.range fun t : Ico t₀ Tstar ↦ ‖X t‖) := by
  classical
  let S : Set ℝ := {T : ℝ | ∃ X : ℝ → E, IsODESolOn g t₀ x₀ X T}
  obtain ⟨T₁, hT₁, X₁, hX₁⟩ := (ode_local_existence_unique hg t₀ x₀).1
  have hS_ne : S.Nonempty := ⟨T₁, X₁, hX₁⟩
  by_cases hbdd : BddAbove S
  · right
    let Tstar : ℝ := sSup S
    have hTstar_gt : t₀ < Tstar := lt_of_lt_of_le hT₁ (le_csSup hbdd ⟨X₁, hX₁⟩)
    let a_seq : ℕ → ℝ := fun n ↦ Tstar - (Tstar - t₀) / ((n : ℝ) + 2)
    have ha_gt : ∀ n : ℕ, t₀ < a_seq n := by
      intro n
      have hpos : 0 < Tstar - t₀ := sub_pos.mpr hTstar_gt
      have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (Tstar - t₀) / ((n : ℝ) + 2) < Tstar - t₀ := div_lt_self hpos hden
      dsimp only [a_seq]
      linarith
    have ha_lt : ∀ n : ℕ, a_seq n < Tstar := by
      intro n
      have hpos : 0 < Tstar - t₀ := sub_pos.mpr hTstar_gt
      have hdiv : 0 < (Tstar - t₀) / ((n : ℝ) + 2) := by positivity
      dsimp only [a_seq]
      linarith
    have ha_tend : Tendsto a_seq atTop (𝓝 Tstar) := by
      have h0 : Tendsto (fun n : ℕ ↦ (Tstar - t₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [a_seq] using tendsto_const_nhds.sub h0
    have hex_n : ∀ n : ℕ, ∃ Y : ℝ → E, IsODESolOn g t₀ x₀ Y (a_seq n) := by
      intro n
      have hnot_ub : ¬ (∀ T ∈ S, T ≤ a_seq n) := fun hub ↦
        not_lt_of_ge (csSup_le hS_ne hub) (ha_lt n)
      push Not at hnot_ub
      obtain ⟨T_n, ⟨Y_n, hY_n⟩, hT_n_gt⟩ := hnot_ub
      exact ⟨Y_n, hY_n.mono (ha_gt n) (le_of_lt hT_n_gt)⟩
    choose Y hY using hex_n
    let idx : ℝ → ℕ := fun t ↦ if h : ∃ n : ℕ, t < a_seq n then Nat.find h else 0
    let Xstar : ℝ → E := fun t ↦ Y (idx t) t
    have hXstar_agree : ∀ n : ℕ, EqOn Xstar (Y n) (Ico t₀ (a_seq n)) := by
      intro n t ht
      have hex_t : ∃ k : ℕ, t < a_seq k := ⟨n, ht.2⟩
      have hidx_lt : t < a_seq (idx t) := by
        simp only [idx, dite_eq_left hex_t]
        exact Nat.find_spec hex_t
      have hidx_le : idx t ≤ n := by
        simp only [idx, dite_eq_left hex_t]
        exact Nat.find_min' hex_t ht.2
      have ha_mono : a_seq (idx t) ≤ a_seq n := by
        dsimp only [a_seq]
        gcongr
      exact ode_eqOn_of_isODESolOn hg (hY (idx t)) ((hY n).mono (ha_gt (idx t)) ha_mono)
        ⟨ht.1, hidx_lt⟩
    have hXstar_sol : IsODESolOn g t₀ x₀ Xstar Tstar := by
      refine ⟨hTstar_gt, ?_, ?_, ?_⟩
      · have h0 := hXstar_agree 0 ⟨le_rfl, ha_gt 0⟩
        rw [h0, (hY 0).2.1]
      · intro t ht
        obtain ⟨n, hn⟩ := ((tendsto_order.mp ha_tend).1 t ht.2).exists
        have hnhds : Ico t₀ (a_seq n) ∈ nhdsWithin t (Ico t₀ Tstar) := by
          rw [mem_nhdsWithin]
          refine ⟨Iio (a_seq n), isOpen_Iio, hn, fun u hu ↦ ⟨hu.2.1, hu.1⟩⟩
        have hev : Xstar =ᶠ[nhdsWithin t (Ico t₀ Tstar)] Y n := by
          rw [EventuallyEq, Filter.eventually_iff_exists_mem]
          exact ⟨Ico t₀ (a_seq n), hnhds, hXstar_agree n⟩
        exact (((hY n).2.2.1 t ⟨ht.1, hn⟩).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
          hev (hXstar_agree n ⟨ht.1, hn⟩)
      · intro t ht
        obtain ⟨n, hn⟩ := ((tendsto_order.mp ha_tend).1 t ht.2).exists
        have hnhds : Ico t₀ (a_seq n) ∈ nhdsWithin t (Ici t₀) := by
          rw [mem_nhdsWithin]
          refine ⟨Iio (a_seq n), isOpen_Iio, hn, fun u hu ↦ ⟨hu.2, hu.1⟩⟩
        have hev : Xstar =ᶠ[nhdsWithin t (Ici t₀)] Y n := by
          rw [EventuallyEq, Filter.eventually_iff_exists_mem]
          exact ⟨Ico t₀ (a_seq n), hnhds, hXstar_agree n⟩
        have hd := ((hY n).2.2.2 t ⟨ht.1, hn⟩).congr_of_eventuallyEq hev
          (hXstar_agree n ⟨ht.1, hn⟩)
        rwa [← hXstar_agree n ⟨ht.1, hn⟩] at hd
    have hXstar_max : IsMaximalODESolOn g t₀ x₀ Xstar Tstar :=
      ⟨hXstar_sol, fun T' X' hX' ↦ le_csSup hbdd ⟨X', hX'⟩⟩
    exact ⟨Tstar, hTstar_gt, Xstar, hXstar_max, maximal_ode_unbounded hg hXstar_max⟩
  · left
    have hex_n : ∀ n : ℕ, ∃ Y : ℝ → E, IsODESolOn g t₀ x₀ Y (t₀ + (n : ℝ) + 1) := by
      intro n
      have hnot_ub : ¬ (∀ T ∈ S, T ≤ t₀ + (n : ℝ) + 1) := fun hub ↦ hbdd ⟨_, hub⟩
      push Not at hnot_ub
      obtain ⟨T_n, ⟨Y_n, hY_n⟩, hT_n_gt⟩ := hnot_ub
      exact ⟨Y_n, hY_n.mono (by linarith [Nat.cast_nonneg (α := ℝ) n]) (le_of_lt hT_n_gt)⟩
    choose Y hY using hex_n
    let X_glob : ℝ → E := fun t ↦ Y ⌊max 0 (t - t₀)⌋₊ t
    have hX_agree : ∀ n : ℕ, EqOn X_glob (Y n) (Ico t₀ (t₀ + (n : ℝ) + 1)) := by
      intro n t ht
      let k : ℕ := ⌊max 0 (t - t₀)⌋₊
      have hk_lt : t < t₀ + (k : ℝ) + 1 := by
        have hlt_floor : max 0 (t - t₀) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith [le_max_right 0 (t - t₀)]
      rcases le_or_gt k n with hkn | hnk
      · exact ode_eqOn_of_isODESolOn hg (hY k)
          ((hY n).mono (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by gcongr))
          ⟨ht.1, hk_lt⟩
      · exact (ode_eqOn_of_isODESolOn hg (hY n)
          ((hY k).mono (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by gcongr))
          ⟨ht.1, ht.2⟩).symm
    refine ⟨X_glob, ?_, ?_, ?_⟩
    · have h0 := hX_agree 0 ⟨le_rfl, by linarith⟩
      rw [h0, (hY 0).2.1]
    · intro t ht
      let n : ℕ := ⌊max 0 (t - t₀)⌋₊
      have hn : t < t₀ + (n : ℝ) + 1 := by
        have hlt_floor : max 0 (t - t₀) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith [le_max_right 0 (t - t₀)]
      have hnhds : Ico t₀ (t₀ + (n : ℝ) + 1) ∈ nhdsWithin t (Ici t₀) := by
        rw [mem_nhdsWithin]
        refine ⟨Iio (t₀ + (n : ℝ) + 1), isOpen_Iio, hn, fun u hu ↦ ⟨hu.2, hu.1⟩⟩
      have hev : X_glob =ᶠ[nhdsWithin t (Ici t₀)] Y n := by
        rw [EventuallyEq, Filter.eventually_iff_exists_mem]
        exact ⟨Ico t₀ (t₀ + (n : ℝ) + 1), hnhds, hX_agree n⟩
      exact (((hY n).2.2.1 t ⟨ht, hn⟩).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq hev
        (hX_agree n ⟨ht, hn⟩)
    · intro t ht
      let n : ℕ := ⌊max 0 (t - t₀)⌋₊
      have hn : t < t₀ + (n : ℝ) + 1 := by
        have hlt_floor : max 0 (t - t₀) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith [le_max_right 0 (t - t₀)]
      have hnhds : Ico t₀ (t₀ + (n : ℝ) + 1) ∈ nhdsWithin t (Ici t₀) := by
        rw [mem_nhdsWithin]
        refine ⟨Iio (t₀ + (n : ℝ) + 1), isOpen_Iio, hn, fun u hu ↦ ⟨hu.2, hu.1⟩⟩
      have hev : X_glob =ᶠ[nhdsWithin t (Ici t₀)] Y n := by
        rw [EventuallyEq, Filter.eventually_iff_exists_mem]
        exact ⟨Ico t₀ (t₀ + (n : ℝ) + 1), hnhds, hX_agree n⟩
      have hd := ((hY n).2.2.2 t ⟨ht, hn⟩).congr_of_eventuallyEq hev (hX_agree n ⟨ht, hn⟩)
      rwa [← hX_agree n ⟨ht, hn⟩] at hd

/-- **Lemma `lem:class1`** (`sn-article.tex:977-988`): local existence, uniqueness, maximal
continuation, and blow-up alternative for autonomous $m \times m$ $C^1$ ODE systems
(`eq:class1`). -/
theorem appendix_local_existence_and_blowup_alternative {m : ℕ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} (hf : ContDiff ℝ 1 f) (X0 : Fin m → ℝ) :
    (∃ T > 0, ∃ X : ℝ → Fin m → ℝ, IsSystemSol f X0 X T) ∧
      (∀ T X₁ X₂, IsSystemSol f X0 X₁ T → IsSystemSol f X0 X₂ T → EqOn X₁ X₂ (Ico 0 T)) ∧
      ((∃ X : ℝ → Fin m → ℝ, IsGlobalODESolOn (fun _ ↦ f) 0 X0 X) ∨
        ∃ Tstar > 0, ∃ X : ℝ → Fin m → ℝ, IsMaximalSystemSol f X0 X Tstar ∧
          ¬ BddAbove (Set.range fun t : Ico 0 Tstar ↦ ‖X t‖)) ∧
      (∀ Tstar X, IsMaximalSystemSol f X0 X Tstar →
        ¬ BddAbove (Set.range fun t : Ico 0 Tstar ↦ ‖X t‖)) := by
  have hg : ContDiff ℝ 1 (Function.uncurry (fun (_ : ℝ) ↦ f)) :=
    hf.comp contDiff_snd
  obtain ⟨hloc, huniq⟩ := ode_local_existence_unique hg 0 X0
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨T, hT, X, hX⟩ := hloc
    exact ⟨T, hT, X, (isSystemSol_iff_isODESolOn f X0 X T).mpr hX⟩
  · intro T X₁ X₂ h₁ h₂
    exact huniq T X₁ X₂ ((isSystemSol_iff_isODESolOn f X0 X₁ T).mp h₁)
      ((isSystemSol_iff_isODESolOn f X0 X₂ T).mp h₂)
  · rcases exists_maximal_ode_or_unbounded hg 0 X0 with hglob | ⟨Tstar, hTstar, X, hmax, hunb⟩
    · exact Or.inl hglob
    · exact Or.inr ⟨Tstar, hTstar, X,
        (isMaximalSystemSol_iff_isMaximalODESolOn f X0 X Tstar).mpr hmax, hunb⟩
  · intro Tstar X hmax
    exact maximal_ode_unbounded hg ((isMaximalSystemSol_iff_isMaximalODESolOn f X0 X Tstar).mp hmax)

end Papers.arxiv_2310_03058
