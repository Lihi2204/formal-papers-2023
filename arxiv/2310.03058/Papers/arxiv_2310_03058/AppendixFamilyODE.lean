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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2310_03058.AppendixODE

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Appendix Uniform $L^\infty(\Omega)$ Family Existence and Blow-Up (`thm:class3`)

This module formalizes Section 7 (Appendix) Theorem `thm:class3` of `arXiv:2310.03058v2` under
standard Lean axioms.

## Main declarations

* `IsFamilySystemSol`, `IsMaximalFamilySystemSol`: classical $L^\infty(\Omega)$ solution families
  and maximal existence intervals $[0, T_{\max})$ for (`eq:class1`).
* `appendix_classical_existence_blowup_limit`: Theorem `thm:class3` (uniform $L^\infty(\Omega)$
  local existence, uniqueness, maximal alternative, and $L^\infty$ blow-up limit).

## Source correspondence

* `sn-article.tex` (`arXiv:2310.03058v2`), Section 7 (Appendix):
  Theorem `thm:class3` (`sn-article.tex:1004-1013`).
-/

public section

open Filter Set Metric
open scoped NNReal Topology

namespace Papers.arxiv_2310_03058

/-! ### Uniform Family Existence in $L^\infty(\Omega)$ and Blow-Up Limit (`thm:class3`) -/

/-- Classical $L^\infty(\Omega)$ solution family $X : [0, T) \times \Omega \to \mathbb{R}^m$ of
(`eq:class1`) (`thm:class3`). -/
def IsFamilySystemSol {m : ℕ} {Ω : Type*} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (X0 : Ω → Fin m → ℝ) (X : ℝ → Ω → Fin m → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ (∀ ω : Ω, IsSystemSol f (X0 ω) (fun t ↦ X t ω) T) ∧
    ∀ t ∈ Ico 0 T, BddAbove (Set.range fun ω : Ω ↦ ‖X t ω‖)

/-- Unfolding lemma for `IsFamilySystemSol`. -/
theorem isFamilySystemSol_def {m : ℕ} {Ω : Type*} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (X0 : Ω → Fin m → ℝ) (X : ℝ → Ω → Fin m → ℝ) (T : ℝ) :
    IsFamilySystemSol f X0 X T ↔
      0 < T ∧ (∀ ω : Ω, IsSystemSol f (X0 ω) (fun t ↦ X t ω) T) ∧
        ∀ t ∈ Ico 0 T, BddAbove (Set.range fun ω : Ω ↦ ‖X t ω‖) := Iff.rfl

/-- Maximal forward existence interval $[0, T_{\max})$ in $L^\infty(\Omega)$ for
`IsFamilySystemSol` (`thm:class3`). -/
def IsMaximalFamilySystemSol {m : ℕ} {Ω : Type*} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (X0 : Ω → Fin m → ℝ) (X : ℝ → Ω → Fin m → ℝ) (T : ℝ) : Prop :=
  IsFamilySystemSol f X0 X T ∧ ∀ T' X', IsFamilySystemSol f X0 X' T' → T' ≤ T

/-- Unfolding lemma for `IsMaximalFamilySystemSol`. -/
theorem isMaximalFamilySystemSol_def {m : ℕ} {Ω : Type*} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (X0 : Ω → Fin m → ℝ) (X : ℝ → Ω → Fin m → ℝ) (T : ℝ) :
    IsMaximalFamilySystemSol f X0 X T ↔
      IsFamilySystemSol f X0 X T ∧ ∀ T' X', IsFamilySystemSol f X0 X' T' → T' ≤ T := Iff.rfl

/-- **Theorem `thm:class3`** (`sn-article.tex:1004-1013`): for $C^1$ right-hand side $f$ and bounded
initial data $X_0 \in L^\infty(\Omega; \mathbb{R}^m)$, the system (`eq:class1`) admits a unique
classical solution family on $[0, T) \times \Omega$, and on any finite maximal existence interval
$[0, T_{\max})$ in $L^\infty(\Omega)$ the $L^\infty(\Omega)$ norm sum diverges as
$t \nearrow T_{\max}$:
$$\lim_{t \nearrow T_{\max}} \sum_{i=1}^m \sup_{\omega \in \Omega} |X_i(t, \omega)| = +\infty.$$ -/
theorem appendix_classical_existence_blowup_limit {m : ℕ} {Ω : Type*} [Nonempty Ω]
    {f : (Fin m → ℝ) → (Fin m → ℝ)} (hf : ContDiff ℝ 1 f)
    {X0 : Ω → Fin m → ℝ} (hX0_bdd : BddAbove (Set.range fun ω : Ω ↦ ‖X0 ω‖)) :
    (∃ T > 0, ∃ X : ℝ → Ω → Fin m → ℝ, IsFamilySystemSol f X0 X T) ∧
      (∀ T X₁ X₂, IsFamilySystemSol f X0 X₁ T → IsFamilySystemSol f X0 X₂ T →
        ∀ t ∈ Ico 0 T, ∀ ω : Ω, X₁ t ω = X₂ t ω) ∧
      ((∀ T > 0, ∃ X : ℝ → Ω → Fin m → ℝ, IsFamilySystemSol f X0 X T) ∨
        ∃ Tmax > 0, ∃ X : ℝ → Ω → Fin m → ℝ, IsMaximalFamilySystemSol f X0 X Tmax) ∧
      (∀ Tmax X, IsMaximalFamilySystemSol f X0 X Tmax →
        Tendsto (fun t ↦ ∑ i : Fin m, ⨆ ω : Ω, |X t ω i|)
          (nhdsWithin Tmax (Iio Tmax)) atTop) := by
  classical
  have hg : ContDiff ℝ 1 (Function.uncurry (fun (_ : ℝ) ↦ f)) :=
    hf.comp contDiff_snd
  have hex_uniform : ∀ (t₀ : ℝ) (Y0 : Ω → Fin m → ℝ),
      BddAbove (Set.range fun ω : Ω ↦ ‖Y0 ω‖) →
      ∃ δ > 0, ∃ Y : ℝ → Ω → Fin m → ℝ,
        (∀ ω : Ω, IsODESolOn (fun _ ↦ f) t₀ (Y0 ω) (fun t ↦ Y t ω) (t₀ + δ)) ∧
        (∀ t ∈ Ico t₀ (t₀ + δ), BddAbove (Set.range fun ω : Ω ↦ ‖Y t ω‖)) := by
    intro t₀ Y0 hY0_bdd
    obtain ⟨M₀, hM₀⟩ := hY0_bdd
    let M : ℝ := max M₀ 0
    have hM : 0 ≤ M := le_max_right _ _
    obtain ⟨δ, hδ, hstep⟩ := exists_uniform_picardLindelof hg (a := t₀) (b := t₀)
      (M0 := M) (r0 := 1) le_rfl hM zero_lt_one
    have hex_ω : ∀ ω : Ω, ∃ Yω : ℝ → Fin m → ℝ,
        IsODESolOn (fun _ ↦ f) t₀ (Y0 ω) Yω (t₀ + δ) ∧
          ∀ t ∈ Ico t₀ (t₀ + δ), Yω t ∈ closedBall (0 : Fin m → ℝ) (M + 1) := by
      intro ω
      obtain ⟨Yω, hYω, hYω_b, _⟩ := hstep t₀ (left_mem_Icc.mpr le_rfl) (Y0 ω)
        (by
          rw [mem_closedBall, dist_zero_right]
          exact (hM₀ (mem_range_self ω)).trans (le_max_left _ _))
      exact ⟨Yω, hYω, hYω_b⟩
    choose Yω hYω hYω_b using hex_ω
    refine ⟨δ, hδ, fun t ω ↦ Yω ω t, hYω, fun t ht ↦ ⟨M + 1, ?_⟩⟩
    rintro _ ⟨ω, rfl⟩
    have hmem := hYω_b ω t ht
    rw [mem_closedBall, dist_zero_right] at hmem
    exact hmem
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨T, hT, X, hX, hX_bdd⟩ := hex_uniform 0 X0 hX0_bdd
    rw [zero_add] at hX hX_bdd
    refine ⟨T, hT, X, hT,
      fun ω ↦ (isSystemSol_iff_isODESolOn f (X0 ω) (fun t ↦ X t ω) T).mpr (hX ω), hX_bdd⟩
  · intro T X₁ X₂ h₁ h₂ t ht ω
    obtain ⟨_, h₁_sol, _⟩ := (isFamilySystemSol_def f X0 X₁ T).mp h₁
    obtain ⟨_, h₂_sol, _⟩ := (isFamilySystemSol_def f X0 X₂ T).mp h₂
    exact (appendix_local_existence_and_blowup_alternative hf (X0 ω)).2.1 T
      (fun s ↦ X₁ s ω) (fun s ↦ X₂ s ω) (h₁_sol ω) (h₂_sol ω) ht
  · let S : Set ℝ := {T : ℝ | ∃ X : ℝ → Ω → Fin m → ℝ, IsFamilySystemSol f X0 X T}
    obtain ⟨T₁, hT₁, X₁, hX₁, hX₁_bdd⟩ := hex_uniform 0 X0 hX0_bdd
    rw [zero_add] at hX₁ hX₁_bdd
    have hX₁_fam : IsFamilySystemSol f X0 X₁ T₁ :=
      ⟨hT₁, fun ω ↦ (isSystemSol_iff_isODESolOn f (X0 ω) (fun t ↦ X₁ t ω) T₁).mpr (hX₁ ω),
        hX₁_bdd⟩
    have hS_ne : S.Nonempty := ⟨T₁, X₁, hX₁_fam⟩
    by_cases hbdd : BddAbove S
    · right
      let Tmax : ℝ := sSup S
      have hTmax_gt : 0 < Tmax := lt_of_lt_of_le hT₁ (le_csSup hbdd ⟨X₁, hX₁_fam⟩)
      let a_seq : ℕ → ℝ := fun n ↦ Tmax - Tmax / ((n : ℝ) + 2)
      have ha_gt : ∀ n : ℕ, 0 < a_seq n := by
        intro n
        have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiv : Tmax / ((n : ℝ) + 2) < Tmax := div_lt_self hTmax_gt hden
        dsimp only [a_seq]
        linarith
      have ha_lt : ∀ n : ℕ, a_seq n < Tmax := by
        intro n
        have hdiv : 0 < Tmax / ((n : ℝ) + 2) := by positivity
        dsimp only [a_seq]
        linarith
      have ha_tend : Tendsto a_seq atTop (𝓝 Tmax) := by
        have h0 : Tendsto (fun n : ℕ ↦ Tmax / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [a_seq] using tendsto_const_nhds.sub h0
      have hex_n : ∀ n : ℕ, ∃ Y : ℝ → Ω → Fin m → ℝ, IsFamilySystemSol f X0 Y (a_seq n) := by
        intro n
        have hnot_ub : ¬ (∀ T ∈ S, T ≤ a_seq n) := fun hub ↦
          not_lt_of_ge (csSup_le hS_ne hub) (ha_lt n)
        push Not at hnot_ub
        obtain ⟨T_n, ⟨Y_n, hY_n⟩, hT_n_gt⟩ := hnot_ub
        obtain ⟨_, hY_sol, hY_bdd⟩ := (isFamilySystemSol_def f X0 Y_n T_n).mp hY_n
        have hsub : Ico 0 (a_seq n) ⊆ Ico 0 T_n := Ico_subset_Ico_right (le_of_lt hT_n_gt)
        refine ⟨Y_n, ha_gt n, fun ω ↦ ?_, fun t ht ↦ hY_bdd t (hsub ht)⟩
        exact (isSystemSol_iff_isODESolOn f (X0 ω) (fun t ↦ Y_n t ω) (a_seq n)).mpr
          (((isSystemSol_iff_isODESolOn f (X0 ω) (fun t ↦ Y_n t ω) T_n).mp (hY_sol ω)).mono
            (ha_gt n) (le_of_lt hT_n_gt))
      choose Y hY using hex_n
      let idx : ℝ → ℕ := fun t ↦ if h : ∃ n : ℕ, t < a_seq n then Nat.find h else 0
      let Xmax : ℝ → Ω → Fin m → ℝ := fun t ω ↦ Y (idx t) t ω
      have hXmax_agree : ∀ n : ℕ, ∀ t ∈ Ico 0 (a_seq n), ∀ ω : Ω, Xmax t ω = Y n t ω := by
        intro n t ht ω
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
        obtain ⟨_, hYidx_sol, _⟩ := (isFamilySystemSol_def f X0 (Y (idx t)) (a_seq (idx t))).mp
          (hY (idx t))
        obtain ⟨_, hYn_sol, _⟩ := (isFamilySystemSol_def f X0 (Y n) (a_seq n)).mp (hY n)
        have hYn_res : IsSystemSol f (X0 ω) (fun s ↦ Y n s ω) (a_seq (idx t)) :=
          (isSystemSol_iff_isODESolOn f (X0 ω) (fun s ↦ Y n s ω) (a_seq (idx t))).mpr
            (((isSystemSol_iff_isODESolOn f (X0 ω) (fun s ↦ Y n s ω) (a_seq n)).mp
              (hYn_sol ω)).mono (ha_gt (idx t)) ha_mono)
        exact (appendix_local_existence_and_blowup_alternative hf (X0 ω)).2.1 (a_seq (idx t))
          (fun s ↦ Y (idx t) s ω) (fun s ↦ Y n s ω) (hYidx_sol ω) hYn_res ⟨ht.1, hidx_lt⟩
      have hXmax_fam : IsFamilySystemSol f X0 Xmax Tmax := by
        refine ⟨hTmax_gt, fun ω ↦ ?_, fun t ht ↦ ?_⟩
        · obtain ⟨n, hn⟩ := ((tendsto_order.mp ha_tend).1 0 hTmax_gt).exists
          obtain ⟨_, hYn_sol, _⟩ := (isFamilySystemSol_def f X0 (Y n) (a_seq n)).mp (hY n)
          obtain ⟨_, hYn0, _, _⟩ := (isSystemSol_def f (X0 ω) (fun s ↦ Y n s ω)
            (a_seq n)).mp (hYn_sol ω)
          rw [isSystemSol_def]
          refine ⟨hTmax_gt, ?_, ?_, ?_⟩
          · rw [hXmax_agree n 0 ⟨le_rfl, hn⟩ ω, hYn0]
          · intro s hs
            obtain ⟨k, hk⟩ := ((tendsto_order.mp ha_tend).1 s hs.2).exists
            obtain ⟨_, hYk_sol, _⟩ := (isFamilySystemSol_def f X0 (Y k) (a_seq k)).mp (hY k)
            obtain ⟨_, _, hYkc, _⟩ := (isSystemSol_def f (X0 ω) (fun u ↦ Y k u ω)
              (a_seq k)).mp (hYk_sol ω)
            have hnhds : Ico 0 (a_seq k) ∈ nhdsWithin s (Ico 0 Tmax) := by
              rw [mem_nhdsWithin]
              refine ⟨Iio (a_seq k), isOpen_Iio, hk, fun u hu ↦ ⟨hu.2.1, hu.1⟩⟩
            have hev : (fun u ↦ Xmax u ω) =ᶠ[nhdsWithin s (Ico 0 Tmax)] (fun u ↦ Y k u ω) := by
              rw [EventuallyEq, Filter.eventually_iff_exists_mem]
              exact ⟨Ico 0 (a_seq k), hnhds, fun u hu ↦ hXmax_agree k u hu ω⟩
            exact ((hYkc s ⟨hs.1, hk⟩).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq hev
              (hXmax_agree k s ⟨hs.1, hk⟩ ω)
          · intro s hs
            obtain ⟨k, hk⟩ := ((tendsto_order.mp ha_tend).1 s hs.2).exists
            obtain ⟨_, hYk_sol, _⟩ := (isFamilySystemSol_def f X0 (Y k) (a_seq k)).mp (hY k)
            obtain ⟨_, _, _, hYkd⟩ := (isSystemSol_def f (X0 ω) (fun u ↦ Y k u ω)
              (a_seq k)).mp (hYk_sol ω)
            have hnhds : Ico 0 (a_seq k) ∈ nhdsWithin s (Ici 0) := by
              rw [mem_nhdsWithin]
              refine ⟨Iio (a_seq k), isOpen_Iio, hk, fun u hu ↦ ⟨hu.2, hu.1⟩⟩
            have hev : (fun u ↦ Xmax u ω) =ᶠ[nhdsWithin s (Ici 0)] (fun u ↦ Y k u ω) := by
              rw [EventuallyEq, Filter.eventually_iff_exists_mem]
              exact ⟨Ico 0 (a_seq k), hnhds, fun u hu ↦ hXmax_agree k u hu ω⟩
            have hd := (hYkd s ⟨hs.1, hk⟩).congr_of_eventuallyEq hev
              (hXmax_agree k s ⟨hs.1, hk⟩ ω)
            rwa [← hXmax_agree k s ⟨hs.1, hk⟩ ω] at hd
        · obtain ⟨n, hn⟩ := ((tendsto_order.mp ha_tend).1 t ht.2).exists
          obtain ⟨_, _, hYn_bdd⟩ := (isFamilySystemSol_def f X0 (Y n) (a_seq n)).mp (hY n)
          have heq_fn : (fun ω : Ω ↦ ‖Xmax t ω‖) = (fun ω : Ω ↦ ‖Y n t ω‖) := by
            ext ω
            rw [hXmax_agree n t ⟨ht.1, hn⟩ ω]
          rw [heq_fn]
          exact hYn_bdd t ⟨ht.1, hn⟩
      refine ⟨Tmax, hTmax_gt, Xmax, hXmax_fam, fun T' X' hX' ↦ le_csSup hbdd ⟨X', hX'⟩⟩
    · left
      intro T hT
      have hnot_ub : ¬ (∀ T' ∈ S, T' ≤ T) := fun hub ↦ hbdd ⟨T, hub⟩
      push Not at hnot_ub
      obtain ⟨T', ⟨X', hX'⟩, hT_lt⟩ := hnot_ub
      obtain ⟨_, hX'_sol, hX'_bdd⟩ := (isFamilySystemSol_def f X0 X' T').mp hX'
      have hsub : Ico 0 T ⊆ Ico 0 T' := Ico_subset_Ico_right (le_of_lt hT_lt)
      refine ⟨X', hT, fun ω ↦ ?_, fun t ht ↦ hX'_bdd t (hsub ht)⟩
      exact (isSystemSol_iff_isODESolOn f (X0 ω) (fun t ↦ X' t ω) T).mpr
        (((isSystemSol_iff_isODESolOn f (X0 ω) (fun t ↦ X' t ω) T').mp (hX'_sol ω)).mono
          hT (le_of_lt hT_lt))
  · intro Tmax X hmax
    obtain ⟨hX_fam, hX_max⟩ := (isMaximalFamilySystemSol_def f X0 X Tmax).mp hmax
    obtain ⟨hTmax, hX_sol, hX_bdd⟩ := (isFamilySystemSol_def f X0 X Tmax).mp hX_fam
    by_contra hnot_tend
    rw [Filter.tendsto_atTop] at hnot_tend
    push Not at hnot_tend
    obtain ⟨B₀, hB₀⟩ := hnot_tend
    let B : ℝ := max B₀ 0
    have hB : 0 ≤ B := le_max_right _ _
    obtain ⟨δ, hδ, hstep⟩ := exists_uniform_picardLindelof hg (a := 0) (b := Tmax)
      (M0 := B) (r0 := 1) (le_of_lt hTmax) hB zero_lt_one
    have h_step_at : ∀ t₀ ∈ Icc 0 Tmax, ∀ Y0 : Ω → Fin m → ℝ,
        (∀ ω : Ω, ‖Y0 ω‖ ≤ B) →
        ∃ Y : ℝ → Ω → Fin m → ℝ,
          (∀ ω : Ω, IsODESolOn (fun _ ↦ f) t₀ (Y0 ω) (fun t ↦ Y t ω) (t₀ + δ)) ∧
          (∀ t ∈ Ico t₀ (t₀ + δ), BddAbove (Set.range fun ω : Ω ↦ ‖Y t ω‖)) := by
      intro t₀ ht₀ Y0 hY0
      have hex_ω : ∀ ω : Ω, ∃ Yω : ℝ → Fin m → ℝ,
          IsODESolOn (fun _ ↦ f) t₀ (Y0 ω) Yω (t₀ + δ) ∧
            ∀ t ∈ Ico t₀ (t₀ + δ), Yω t ∈ closedBall (0 : Fin m → ℝ) (B + 1) := by
        intro ω
        obtain ⟨Yω, hYω, hYω_b, _⟩ := hstep t₀ ht₀ (Y0 ω)
          (by rw [mem_closedBall, dist_zero_right]; exact hY0 ω)
        exact ⟨Yω, hYω, hYω_b⟩
      choose Yω hYω hYω_b using hex_ω
      refine ⟨fun t ω ↦ Yω ω t, hYω, fun t ht ↦ ⟨B + 1, ?_⟩⟩
      rintro _ ⟨ω, rfl⟩
      have hmem := hYω_b ω t ht
      rw [mem_closedBall, dist_zero_right] at hmem
      exact hmem
    let t_near : ℝ := max (Tmax / 2) (Tmax - δ / 2)
    have ht_near_lt : t_near < Tmax := max_lt (half_lt_self hTmax) (by linarith)
    have ht_near_pos : 0 < t_near := lt_of_lt_of_le (half_pos hTmax) (le_max_left _ _)
    obtain ⟨t₀, ht₀_mem, ht₀_lt⟩ := Filter.frequently_iff.mp hB₀ (Ioo_mem_nhdsLT ht_near_lt)
    have ht₀_le : ∑ i : Fin m, ⨆ ω : Ω, |X t₀ ω i| ≤ B₀ := le_of_lt ht₀_lt
    have ht₀_Ico : t₀ ∈ Ico 0 Tmax := ⟨le_of_lt (lt_trans ht_near_pos ht₀_mem.1), ht₀_mem.2⟩
    have ht₀_pos : 0 < t₀ := lt_trans ht_near_pos ht₀_mem.1
    have hX_t₀_norm : ∀ ω : Ω, ‖X t₀ ω‖ ≤ B := by
      intro ω
      rw [pi_norm_le_iff_of_nonneg hB]
      intro i
      rw [Real.norm_eq_abs]
      obtain ⟨M_t₀, hM_t₀⟩ := hX_bdd t₀ ht₀_Ico
      have hbdd_i : BddAbove (Set.range fun ω' : Ω ↦ |X t₀ ω' i|) := by
        refine ⟨max M_t₀ 0, ?_⟩
        rintro _ ⟨ω', rfl⟩
        calc |X t₀ ω' i| ≤ ‖X t₀ ω'‖ := norm_le_pi_norm (X t₀ ω') i
          _ ≤ M_t₀ := hM_t₀ (mem_range_self ω')
          _ ≤ max M_t₀ 0 := le_max_left _ _
      have hsup_nonneg : ∀ j : Fin m, 0 ≤ ⨆ ω' : Ω, |X t₀ ω' j| := by
        intro j
        obtain ⟨ω₀⟩ := ‹Nonempty Ω›
        exact le_trans (abs_nonneg _) (le_ciSup (by
          refine ⟨max M_t₀ 0, ?_⟩
          rintro _ ⟨ω', rfl⟩
          exact (norm_le_pi_norm (X t₀ ω') j).trans
            ((hM_t₀ (mem_range_self ω')).trans (le_max_left _ _))) ω₀)
      calc |X t₀ ω i| ≤ ⨆ ω' : Ω, |X t₀ ω' i| := le_ciSup hbdd_i ω
        _ ≤ ∑ j : Fin m, ⨆ ω' : Ω, |X t₀ ω' j| :=
            Finset.single_le_sum (fun j _ ↦ hsup_nonneg j) (Finset.mem_univ i)
        _ ≤ B₀ := ht₀_le
        _ ≤ B := le_max_left _ _
    obtain ⟨Y, hY_sol, hY_bdd⟩ := h_step_at t₀ ⟨le_of_lt ht₀_pos, le_of_lt ht₀_mem.2⟩ (X t₀)
      hX_t₀_norm
    let Z : ℝ → Ω → Fin m → ℝ := fun t ω ↦ if t < t₀ then X t ω else Y t ω
    have hZ_fam : IsFamilySystemSol f X0 Z (t₀ + δ) := by
      refine ⟨by linarith, fun ω ↦ ?_, fun t ht ↦ ?_⟩
      · have hglued := ode_glue_sol ht₀_pos ht₀_mem.2 (by linarith)
          ((isSystemSol_iff_isODESolOn f (X0 ω) (fun s ↦ X s ω) Tmax).mp (hX_sol ω))
          (hY_sol ω)
        exact (isSystemSol_iff_isODESolOn f (X0 ω) (fun s ↦ Z s ω) (t₀ + δ)).mpr hglued
      · by_cases hlt : t < t₀
        · have heq : (fun ω : Ω ↦ ‖Z t ω‖) = (fun ω : Ω ↦ ‖X t ω‖) := by
            ext ω
            simp [Z, hlt]
          rw [heq]
          exact hX_bdd t ⟨ht.1, lt_trans hlt ht₀_mem.2⟩
        · have hge : t₀ ≤ t := le_of_not_gt hlt
          have heq : (fun ω : Ω ↦ ‖Z t ω‖) = (fun ω : Ω ↦ ‖Y t ω‖) := by
            ext ω
            simp [Z, hlt]
          rw [heq]
          exact hY_bdd t ⟨hge, ht.2⟩
    have hle_Tmax : t₀ + δ ≤ Tmax := hX_max (t₀ + δ) Z hZ_fam
    have hTmax_lt : Tmax < t₀ + δ := by
      have : Tmax - δ / 2 ≤ t_near := le_max_right _ _
      linarith [ht₀_mem.1]
    linarith

end Papers.arxiv_2310_03058
