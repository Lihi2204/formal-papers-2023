module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleš Vavpetič, Emil Žagar, "Optimal
   approximation of spherical squares by tensor product quadratic B\'ezier patches",
   arXiv:2303.04434 (v1), https://arxiv.org/abs/2303.04434. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04434.AngleMonotonicity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Minimax Reduction and Center-Matching Analysis on the Angle Set

This module formalizes Lemmas 3.4–3.6, Corollary 3.7, and Lemma 3.8 (`lem:mimmaxfd`,
`lem:atpointzero`, `lem:speedincreasing`, `lem:greatergraph1`) from Section 3 of
`arXiv:2303.04434v1`.

## Main declarations

* `Papers.«arxiv-2303.04434».optimal_angle_minmax_eq_diagonal`: minimax reduction on `∠` to
  equioscillating `f_d` (Lemma 3.4).
* `Papers.«arxiv-2303.04434».atpointzero`, `Papers.«arxiv-2303.04434».speedincreasing`, and
  `Papers.«arxiv-2303.04434».max_sideError_diagonalError_of_eq_nonneg`: center-matching zero-value
  characterization, growth speed in `α`, and maximum at `u = 0` (Lemmas 3.5–3.6, Corollary 3.7).
* `Papers.«arxiv-2303.04434».greatergraph1` and
  `Papers.«arxiv-2303.04434».greatergraph1_strict`: comparison between off-curve and
  center-matched diagonal error functions (Lemma 3.8).

## Source correspondence

* Section 3 (`lem:mimmaxfd`, `lem:atpointzero`, `lem:speedincreasing`, `lem:greatergraph1`) of
  `arXiv:2303.04434v1`.
* In the proof of Lemma 3.6 (`lem:speedincreasing`), the intermediate polynomial `n` is formalized
  via `poly_id_lemma36` with coefficient `1` (rather than `2`) on
  `(√(1 - 2a^2) - √(1 - a^2))^2 (2 - 5u^2 + 5u^4 - 3u^6/2)`; Lemma 3.6 holds unchanged.
-/

public section

namespace Papers.arxiv_2303_04434

/-! ### Lemma 3.4 (`lem:mimmaxfd`): Minimax Reduction on `∠` to Equioscillating `f_d` -/

private lemma sInf_strictMono_of_Ioo {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (heven : ∀ u, f₂ (-u) = f₂ u) (hone : f₂ 1 = 0)
    (hIoo : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, f₁ u < f₂ u) (hm_neg : sInf (f₁ '' Set.Icc (-1 : ℝ) 1) < 0) :
    sInf (f₁ '' Set.Icc (-1 : ℝ) 1) < sInf (f₂ '' Set.Icc (-1 : ℝ) 1) := by
  obtain ⟨u₂, hu₂, hmin₂⟩ := exists_mem_Icc_eq_sInf hf₂
  rcases eq_or_lt_of_le hu₂.1 with rfl | hu₂_1; · rwa [← hmin₂, heven, hone]
  rcases eq_or_lt_of_le hu₂.2 with rfl | hu₂_2; · rwa [← hmin₂, hone]
  rw [← hmin₂]; exact lt_of_le_of_lt (sInf_le_apply hf₁ u₂ hu₂) (hIoo u₂ ⟨hu₂_1, hu₂_2⟩)

private lemma sSup_strictMono_of_Ioo {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (heven : ∀ u, f₁ (-u) = f₁ u) (hone : f₁ 1 = 0)
    (hIoo : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, f₁ u < f₂ u) (hM_pos : 0 < sSup (f₂ '' Set.Icc (-1 : ℝ) 1)) :
    sSup (f₁ '' Set.Icc (-1 : ℝ) 1) < sSup (f₂ '' Set.Icc (-1 : ℝ) 1) := by
  obtain ⟨u₁, hu₁, hmax₁⟩ := exists_mem_Icc_eq_sSup hf₁
  rcases eq_or_lt_of_le hu₁.1 with rfl | hu₁_1; · rwa [← hmax₁, heven, hone]
  rcases eq_or_lt_of_le hu₁.2 with rfl | hu₁_2; · rwa [← hmax₁, hone]
  rw [← hmax₁]; exact lt_of_lt_of_le (hIoo u₁ ⟨hu₁_1, hu₁_2⟩) (apply_le_sSup hf₂ u₁ hu₁)

private lemma sSup_sideError_strictMono_alpha {a α₁ α₂ : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα₁ : 0 < α₁) (hlt : α₁ < α₂) (hM_pos : 0 < sSup ((sideError a α₂) '' Set.Icc (-1 : ℝ) 1)) :
    sSup ((sideError a α₁) '' Set.Icc (-1 : ℝ) 1) <
      sSup ((sideError a α₂) '' Set.Icc (-1 : ℝ) 1) := by
  rw [sSup_sideError_eq_max ha] at hM_pos ⊢; rw [sSup_sideError_eq_max ha]
  have h0_lt := strictMonoOn_sideError_Ioo ha hα₁ hlt (u := 0) ⟨by norm_num, by norm_num⟩
  have hM₂ : 0 < sideError a α₂ 0 := by
    rcases lt_or_ge 0 (sideError a α₂ 0) with h | h; · exact h
    rw [max_eq_right h] at hM_pos; exact absurd hM_pos (lt_irrefl 0)
  rw [max_eq_left (le_of_lt hM₂)]; exact max_lt h0_lt hM₂

private lemma one_half_lt_of_sideError_zero_pos {a α : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα : 0 < α) (hs0 : 0 ≤ sideError a α 0) : 1 / 2 < α := by
  by_contra hle; push Not at hle
  have : sideError a α 0 ≤ sideError a (1 / 2) 0 := by
    rcases eq_or_lt_of_le hle with rfl | hlt; · exact le_rfl
    exact le_of_lt (strictMonoOn_sideError_alpha ha (u := 0) ⟨by norm_num, by norm_num⟩
      hα (by norm_num) hlt)
  rw [sideError_half] at this; nlinarith [sq_pos_of_pos ha.pos]

private lemma perturb_right_lt_bound {f g : ℝ → ℝ} {x₀ B : ℝ} (hx₀ : 0 < x₀)
    (hf_dec : ∀ x > x₀, f x < f x₀) (hf_le : f x₀ ≤ B) (hg_cont : Continuous g) (hg_lt : g x₀ < B) :
    ∀ δ > 0, ∃ x₁ > 0, |x₁ - x₀| < δ ∧ f x₁ < B ∧ g x₁ < B := by
  intro δ hδ; obtain ⟨δ₁, hδ₁, hg_c⟩ := nhds_of_lt_continuous hg_cont hg_lt
  let d := min δ δ₁ / 2; have hd : 0 < d := by positivity
  refine ⟨x₀ + d, by linarith, ?_, lt_of_lt_of_le (hf_dec _ (by linarith)) hf_le, hg_c _ ?_⟩ <;>
    · rw [add_sub_cancel_left, abs_of_pos hd]; dsimp only [d]
      linarith [min_le_left δ δ₁, min_le_right δ δ₁]

private lemma perturb_left_lt_bound {f g : ℝ → ℝ} {x₀ B : ℝ} (hx₀ : 0 < x₀)
    (hf_inc : ∀ x ∈ Set.Ioo 0 x₀, f x < f x₀) (hf_le : f x₀ ≤ B) (hg_cont : Continuous g)
    (hg_lt : g x₀ < B) : ∀ δ > 0, ∃ x₁ > 0, |x₁ - x₀| < δ ∧ f x₁ < B ∧ g x₁ < B := by
  intro δ hδ; obtain ⟨δ₁, hδ₁, hg_c⟩ := nhds_of_lt_continuous hg_cont hg_lt
  let d := min (x₀ / 2) (min δ δ₁) / 2; have hd : 0 < d := by positivity
  have hx₁ : 0 < x₀ - d := by dsimp only [d]; linarith [min_le_left (x₀ / 2) (min δ δ₁)]
  refine ⟨x₀ - d, hx₁, ?_, lt_of_lt_of_le (hf_inc _ ⟨hx₁, by linarith⟩) hf_le, hg_c _ ?_⟩ <;>
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hd]; dsimp only [d]
      linarith [min_le_right (x₀ / 2) (min δ δ₁), min_le_left δ δ₁, min_le_right δ δ₁]

private lemma not_optimal_of_perturb {a α β B : ℝ} (ha : IsAdmissibleSquareParam a)
    (hB : angleMaxSimplifiedError a α β = B)
    (hopt : ∀ α' > 0, ∀ β' > 0, angleMaxSimplifiedError a α β ≤ angleMaxSimplifiedError a α' β')
    (hstep1 : ∀ δ > 0, ∃ β₁ > 0, |β₁ - β| < δ ∧
      -sInf ((diagonalError a α β₁) '' Set.Icc (-1 : ℝ) 1) < B ∧
      sSup ((diagonalError a α β₁) '' Set.Icc (-1 : ℝ) 1) < B)
    (hstep2 : ∀ ε > 0, ∃ α₁ > 0, |α₁ - α| < ε ∧
      -sInf ((sideError a α₁) '' Set.Icc (-1 : ℝ) 1) < B ∧
      sSup ((sideError a α₁) '' Set.Icc (-1 : ℝ) 1) < B) : False := by
  have hd : Continuous (fun q : ℝ × ℝ × ℝ ↦ diagonalError a q.2.1 q.2.2 q.1) := by
    simp_rw [diagonalError_apply]; fun_prop
  obtain ⟨β₁, hβ₁, _, hmd₁, hMd₁⟩ := hstep1 1 zero_lt_one
  have hopen : IsOpen {q : ℝ × ℝ | -sInf ((diagonalError a q.1 q.2) '' Set.Icc (-1 : ℝ) 1) < B ∧
      sSup ((diagonalError a q.1 q.2) '' Set.Icc (-1 : ℝ) 1) < B} :=
    (isOpen_lt (continuous_sInf_Icc (g := fun (p : ℝ × ℝ) u ↦ diagonalError a p.1 p.2 u) hd).neg
        continuous_const).inter
      (isOpen_lt (continuous_sSup_Icc (g := fun (p : ℝ × ℝ) u ↦ diagonalError a p.1 p.2 u) hd)
        continuous_const)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (α, β₁) ⟨hmd₁, hMd₁⟩
  obtain ⟨α₁, hα₁, hdist_α, hms₁, hMs₁⟩ := hstep2 r hr
  obtain ⟨hmd₂, hMd₂⟩ := hball (a := (α₁, β₁)) (Metric.mem_ball.mpr (by
    simpa [Prod.dist_eq, Real.dist_eq] using hdist_α))
  have hE₁ := angleMaxSimplifiedError_eq_max_four ha α₁ β₁
  linarith [hopt α₁ hα₁ β₁ hβ₁, max_lt (max_lt hms₁ hMs₁) (max_lt hmd₂ hMd₂)]

/-- Lemma 3.4 (`lem:mimmaxfd`): for any optimal parameter pair `(α*, β*)` on `∠`, the minimum and
maximum of the simplified radial error on `∠` coincide with those of `f_d(·, α*, β*)` on
`[-1, 1]`, and `f_d(·, α*, β*)` equioscillates. -/
lemma optimal_angle_minmax_eq_diagonal {a αStar βStar : ℝ} (ha : IsAdmissibleSquareParam a)
    (hopt : IsOptimalAnglePair a αStar βStar) :
    sInf ((fun p : ℝ × ℝ ↦ simplifiedRadialError a αStar βStar p.1 p.2) '' angleSet) =
      sInf ((diagonalError a αStar βStar) '' Set.Icc (-1 : ℝ) 1) ∧
    sSup ((fun p : ℝ × ℝ ↦ simplifiedRadialError a αStar βStar p.1 p.2) '' angleSet) =
      sSup ((diagonalError a αStar βStar) '' Set.Icc (-1 : ℝ) 1) ∧
    sInf ((diagonalError a αStar βStar) '' Set.Icc (-1 : ℝ) 1) +
      sSup ((diagonalError a αStar βStar) '' Set.Icc (-1 : ℝ) 1) = 0 := by
  rw [isOptimalAnglePair_iff] at hopt; rcases hopt with ⟨hα, hβ, hmin⟩
  let ms := sInf ((sideError a αStar) '' Set.Icc (-1 : ℝ) 1)
  let Ms := sSup ((sideError a αStar) '' Set.Icc (-1 : ℝ) 1)
  let md := sInf ((diagonalError a αStar βStar) '' Set.Icc (-1 : ℝ) 1)
  let Md := sSup ((diagonalError a αStar βStar) '' Set.Icc (-1 : ℝ) 1)
  let B := max (max (-ms) Ms) (max (-md) Md)
  have hE := angleMaxSimplifiedError_eq_max_four ha αStar βStar
  have h0_icc : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1_icc : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have cs := continuous_sideError a αStar; have cd := continuous_diagonalError a αStar βStar
  have hms_le0 : ms ≤ 0 := sideError_one a αStar ▸ sInf_le_apply cs 1 h1_icc
  have hMs_ge0 : 0 ≤ Ms := sideError_one a αStar ▸ apply_le_sSup cs 1 h1_icc
  have hmd_le0 : md ≤ 0 := diagonalError_one ha αStar βStar ▸ sInf_le_apply cd 1 h1_icc
  have hMd_ge0 : 0 ≤ Md := diagonalError_one ha αStar βStar ▸ apply_le_sSup cd 1 h1_icc
  have hms_zero_of_ge : 1 / (2 * (1 - a ^ 2)) ≤ αStar → ms = 0 := by
    intro hα_ge; refine le_antisymm hms_le0 (le_csInf (unitIcc_nonempty.image _) ?_)
    have ha1 := ha.one_sub_sq_pos; have hup_pos : 0 < 1 / (2 * (1 - a ^ 2)) := by positivity
    have hpt0 : sideError a (1 / (2 * (1 - a ^ 2))) 0 ≤ sideError a αStar 0 := by
      rcases eq_or_lt_of_le hα_ge with rfl | hlt; · exact le_rfl
      exact le_of_lt (strictMonoOn_sideError_Ioo ha hup_pos hlt ⟨by norm_num, by norm_num⟩)
    have hpt : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
        sideError a (1 / (2 * (1 - a ^ 2))) w ≤ sideError a αStar w := by
      intro w hw; rcases eq_or_lt_of_le hα_ge with rfl | hlt; · exact le_rfl
      exact le_of_lt (strictMonoOn_sideError_Ioo ha hup_pos hlt ⟨by linarith [hw.1], hw.2⟩)
    rintro _ ⟨u, hu, rfl⟩
    have hle := even_le_on_Icc (sideError_neg a (1 / (2 * (1 - a ^ 2)))) (sideError_neg a αStar)
      hpt0 (by rw [sideError_one, sideError_one]) hpt u hu
    rw [sideError_upperEndpoint ha] at hle
    have : 0 ≤ a ^ 4 * (1 - u ^ 2) ^ 2 / (4 * (1 - a ^ 2)) := by positivity
    linarith
  have hα_upper_of_ms_neg : ms < 0 → αStar ≤ 1 / (2 - 2 * a ^ 2) := by
    intro h; by_contra hgt; push Not at hgt
    have : 1 / (2 * (1 - a ^ 2)) < αStar := by convert hgt using 2; ring
    linarith [hms_zero_of_ge (le_of_lt this)]
  have hMs_eq0_of_pos : 0 < Ms → Ms = sideError a αStar 0 := by
    intro hpos; dsimp only [Ms] at hpos ⊢; rw [sSup_sideError_eq_max ha] at hpos ⊢
    rcases lt_or_ge 0 (sideError a αStar 0) with h | h; · exact max_eq_left (le_of_lt h)
    rw [max_eq_right h] at hpos; exact absurd hpos (lt_irrefl 0)
  have hα_gt_half_of_Ms : 0 < Ms → 1 / 2 < αStar := fun hpos ↦
    one_half_lt_of_sideError_zero_pos ha hα (by linarith [hMs_eq0_of_pos hpos])
  have hmd_le_ms_of_pos_neg : 0 < Ms → ms < 0 → diagonalError a αStar βStar 0 ≤ Ms → md ≤ ms := by
    intro hMs_pos hms_neg hd0; have hMs_eq0 := hMs_eq0_of_pos hMs_pos
    exact sInf_le_sInf_of_forall_le cd cs (fun u hu ↦ diagonalError_le_sideError ha
      ⟨le_of_lt (hα_gt_half_of_Ms hMs_pos), hα_upper_of_ms_neg hms_neg⟩ hβ (by linarith) hu)
  let Pβ : Prop := ∀ δ > 0, ∃ β₁ > 0, |β₁ - βStar| < δ ∧
    -sInf ((diagonalError a αStar β₁) '' Set.Icc (-1 : ℝ) 1) < B ∧
    sSup ((diagonalError a αStar β₁) '' Set.Icc (-1 : ℝ) 1) < B
  let Pα : Prop := ∀ ε > 0, ∃ α₁ > 0, |α₁ - αStar| < ε ∧
    -sInf ((sideError a α₁) '' Set.Icc (-1 : ℝ) 1) < B ∧
    sSup ((sideError a α₁) '' Set.Icc (-1 : ℝ) 1) < B
  have hs_cont : Continuous (fun q : ℝ × ℝ ↦ sideError a q.2 q.1) := by
    simp_rw [sideError_apply]; fun_prop
  have hd_cont : Continuous (fun q : ℝ × ℝ ↦ diagonalError a αStar q.2 q.1) := by
    simp_rw [diagonalError_apply]; fun_prop
  have hβ_inc : md < 0 → Md < B → Pβ := fun hmd_neg hMd_lt ↦
    perturb_right_lt_bound (f := fun t ↦ -sInf ((diagonalError a αStar t) '' Set.Icc (-1 : ℝ) 1)) hβ
      (fun β' hlt ↦ neg_lt_neg (sInf_strictMono_of_Ioo cd (continuous_diagonalError a αStar β')
        (diagonalError_neg a αStar β') (diagonalError_one ha αStar β')
        (fun _ hu ↦ strictMonoOn_diagonalError_beta_Ioo hα hβ hlt hu) hmd_neg))
      (le_max_of_le_right (le_max_left _ _))
      (continuous_sSup_Icc (g := diagonalError a αStar) hd_cont) hMd_lt
  have hβ_dec : 0 < Md → -md < B → Pβ := fun hMd_pos hmd_lt δ hδ ↦ by
    obtain ⟨β₁, hβ₁, hd, hSup, hInf⟩ :=
      perturb_left_lt_bound (f := fun t ↦ sSup ((diagonalError a αStar t) '' Set.Icc (-1 : ℝ) 1)) hβ
        (fun β' hm ↦ sSup_strictMono_of_Ioo (continuous_diagonalError a αStar β') cd
          (diagonalError_neg a αStar β') (diagonalError_one ha αStar β')
          (fun _ hu ↦ strictMonoOn_diagonalError_beta_Ioo hα hm.1 hm.2 hu) hMd_pos)
        (le_max_of_le_right (le_max_right _ _))
        (continuous_sInf_Icc (g := diagonalError a αStar) hd_cont).neg hmd_lt δ hδ
    exact ⟨β₁, hβ₁, hd, hInf, hSup⟩
  have hβ_fix : -md < B → Md < B → Pβ := fun h1 h2 _ _ ↦ ⟨βStar, hβ, by simpa, h1, h2⟩
  have hα_dec : 0 < Ms → -ms < B → Pα := fun hMs_pos hms_lt ε hε ↦ by
    obtain ⟨α₁, hα₁, hd, hSup, hInf⟩ :=
      perturb_left_lt_bound (f := fun t ↦ sSup ((sideError a t) '' Set.Icc (-1 : ℝ) 1)) hα
        (fun α' hm ↦ sSup_sideError_strictMono_alpha ha hm.1 hm.2 hMs_pos)
        (le_max_of_le_left (le_max_right _ _))
        (continuous_sInf_Icc (g := sideError a) hs_cont).neg hms_lt ε hε
    exact ⟨α₁, hα₁, hd, hInf, hSup⟩
  have hα_inc : ms < 0 → Ms < B → Pα := fun hms_neg hMs_lt ↦
    perturb_right_lt_bound (f := fun t ↦ -sInf ((sideError a t) '' Set.Icc (-1 : ℝ) 1)) hα
      (fun α' hlt ↦ neg_lt_neg (sInf_strictMono_of_Ioo cs (continuous_sideError a α')
        (sideError_neg a α') (sideError_one a α')
        (fun _ hu ↦ strictMonoOn_sideError_Ioo ha hα hlt hu) hms_neg))
      (le_max_of_le_left (le_max_left _ _))
      (continuous_sSup_Icc (g := sideError a) hs_cont) hMs_lt
  have hd_le_Md := apply_le_sSup cd 0 h0_icc
  have hMs_le_Md : Ms ≤ Md := by
    by_contra hgt; push Not at hgt; have hMs_pos := lt_of_le_of_lt hMd_ge0 hgt
    have hMs_eq0 := hMs_eq0_of_pos hMs_pos; have hα_half := hα_gt_half_of_Ms hMs_pos
    have hMd_lt_B : Md < B := lt_of_lt_of_le hgt (le_max_of_le_left (le_max_right _ _))
    rcases eq_or_lt_of_le hmd_le0 with hmd0 | hmd_neg
    · have hms_eq0 : ms = 0 := by
        by_contra hne; have hms_neg := lt_of_le_of_ne hms_le0 hne
        linarith [hmd_le_ms_of_pos_neg hMs_pos hms_neg (by linarith)]
      exact not_optimal_of_perturb ha hE hmin (hβ_fix (by linarith) hMd_lt_B)
        (hα_dec hMs_pos (by linarith))
    · have hmd_lt_ms : md < ms := by
        by_contra hge; push Not at hge; have hms_neg := lt_of_le_of_lt hge hmd_neg
        have hms_lt0 : ms < sideError a αStar 0 := by linarith [sInf_le_apply cs 0 h0_icc]
        obtain ⟨u₀, hu₀_ioo, hmin_s⟩ := exists_Ioo_sInf_Icc cs
          (by rw [sideError_neg, sideError_one]; linarith) (by rw [sideError_one]; linarith)
        have habs_mem : |u₀| ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨abs_pos.mpr (by rintro rfl; linarith), abs_lt.mpr hu₀_ioo⟩
        have hd_lt := diagonalError_lt_sideError ha ⟨le_of_lt hα_half, hα_upper_of_ms_neg hms_neg⟩
          hβ (by linarith) habs_mem
        have hmd_le := sInf_le_apply cd u₀ ⟨le_of_lt hu₀_ioo.1, le_of_lt hu₀_ioo.2⟩
        rw [← sideError_abs] at hmin_s; rw [← diagonalError_abs] at hmd_le; linarith
      exact not_optimal_of_perturb ha hE hmin (hβ_inc hmd_neg hMd_lt_B)
        (hα_dec hMs_pos (lt_of_lt_of_le (by linarith) (le_max_of_le_right (le_max_left _ _))))
  have hmd_le_ms : md ≤ ms := by
    by_contra hgt; push Not at hgt; have hms_neg := lt_of_lt_of_le hgt hmd_le0
    have hB_ge_ms : -ms ≤ B := le_max_of_le_left (le_max_left _ _)
    have hB_ge_Md : Md ≤ B := le_max_of_le_right (le_max_right _ _)
    rcases lt_or_ge Md (-ms) with hMd_lt | hMd_ge
    · exact not_optimal_of_perturb ha hE hmin
        (hβ_fix (by linarith) (lt_of_lt_of_le hMd_lt hB_ge_ms))
        (hα_inc hms_neg (lt_of_le_of_lt hMs_le_Md (lt_of_lt_of_le hMd_lt hB_ge_ms)))
    · have hMd_pos : 0 < Md := by linarith
      have hMs_lt_Md : Ms < Md := lt_of_le_of_ne hMs_le_Md
        (fun h ↦ by linarith [hmd_le_ms_of_pos_neg (by linarith) hms_neg (by linarith)])
      exact not_optimal_of_perturb ha hE hmin (hβ_dec hMd_pos (by linarith))
        (hα_inc hms_neg (lt_of_lt_of_le hMs_lt_Md hB_ge_Md))
  have hequiosc : md + Md = 0 := by
    rcases lt_trichotomy (md + Md) 0 with hlt | heq | hgt
    · exfalso; have hmd_neg : md < 0 := by linarith
      have hB_eq : B = -md := by
        dsimp only [B]; rw [max_eq_left (by linarith : Md ≤ -md)]
        exact max_eq_right (max_le (by linarith) (by linarith))
      exact not_optimal_of_perturb ha hE hmin (hβ_inc hmd_neg (by linarith))
        (by rcases eq_or_lt_of_le hms_le0 with hms0 | hms_neg
            · exact fun _ _ ↦ ⟨αStar, hα, by simpa, by linarith, by linarith⟩
            · exact hα_inc hms_neg (by linarith))
    · exact heq
    · exfalso; have hMd_pos : 0 < Md := by linarith
      have hB_eq : B = Md := by
        dsimp only [B]; rw [max_eq_right (by linarith : -md ≤ Md)]
        exact max_eq_right (max_le (by linarith) hMs_le_Md)
      exact not_optimal_of_perturb ha hE hmin (hβ_dec hMd_pos (by linarith))
        (by rcases eq_or_lt_of_le hMs_ge0 with hMs0 | hMs_pos
            · exact fun _ _ ↦ ⟨αStar, hα, by simpa, by linarith, by linarith⟩
            · exact hα_dec hMs_pos (by linarith))
  refine ⟨?_, ?_, hequiosc⟩
  · rw [angle_image_eq_union ha, csInf_union (bddBelow_image_Icc cs) (unitIcc_nonempty.image _)
      (bddBelow_image_Icc cd) (unitIcc_nonempty.image _)]; exact min_eq_right hmd_le_ms
  · rw [angle_image_eq_union ha, csSup_union (bddAbove_image_Icc cs) (unitIcc_nonempty.image _)
      (bddAbove_image_Icc cd) (unitIcc_nonempty.image _)]; exact max_eq_right hMs_le_Md

/-! ### Lemmas 3.5–3.6 and Corollary 3.7 (`lem:atpointzero`, `lem:speedincreasing`) -/

/-- The unique positive parameter `α₀ = 1 / √(1 - a^2) - 1/2` solving `f_s(0, α) = 0`. -/
noncomputable def zeroCenterAlpha (a : ℝ) : ℝ := 1 / Real.sqrt (1 - a ^ 2) - 1 / 2

lemma zeroCenterAlpha_def : zeroCenterAlpha = fun a ↦ 1 / Real.sqrt (1 - a ^ 2) - 1 / 2 := by
  unfold zeroCenterAlpha; rfl

lemma zeroCenterAlpha_apply (a : ℝ) : zeroCenterAlpha a = 1 / Real.sqrt (1 - a ^ 2) - 1 / 2 := by
  unfold zeroCenterAlpha; rfl

lemma zeroCenterAlpha_pos {a : ℝ} (ha : IsAdmissibleSquareParam a) : 0 < zeroCenterAlpha a := by
  rw [zeroCenterAlpha_apply]
  have hs1_pos : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.mpr ha.one_sub_sq_pos
  have hs1_lt1 : Real.sqrt (1 - a ^ 2) < 1 := by
    simpa using Real.sqrt_lt_sqrt ha.one_sub_sq_nonneg
      (by nlinarith only [sq_pos_of_pos ha.pos] : 1 - a ^ 2 < 1)
  linarith [(one_lt_div hs1_pos).mpr hs1_lt1]

lemma sideError_zeroCenterAlpha_zero {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    sideError a (zeroCenterAlpha a) 0 = 0 := by
  rw [sideError_zero, zeroCenterAlpha_apply]
  have hs1_ne := (Real.sqrt_pos.mpr ha.one_sub_sq_pos).ne'
  field_simp; linear_combination -(4 : ℝ) * Real.sq_sqrt ha.one_sub_sq_nonneg

private lemma poly_id_lemma35_fs (a u s1 : ℝ) (hs1 : s1 ≠ 0) (hs1_sq : s1 ^ 2 = 1 - a ^ 2) :
    let α := (2 - s1) / (2 * s1)
    a ^ 2 * u ^ 2 + (1 - a ^ 2) * ((1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) ^ 2 - 1 =
      -(1 - s1) ^ 2 * u ^ 2 * (1 - u ^ 2) := by
  dsimp only; field_simp; linear_combination (-4 + 8 * u ^ 2 - 8 * u ^ 2 * s1 + 4 * u ^ 2 * s1 ^ 2
    - 4 * u ^ 4 + 8 * u ^ 4 * s1 - 4 * u ^ 4 * s1 ^ 2) * hs1_sq

private lemma poly_id_lemma35_fd (a u s1 s2 : ℝ) (ha1 : 1 - a ^ 2 ≠ 0) (hs1 : s1 ≠ 0)
    (hs1_sq : s1 ^ 2 = 1 - a ^ 2) (hs2_sq : s2 ^ 2 = 1 - 2 * a ^ 2) :
    let α := (2 - s1) / (2 * s1); let β := 2 * (1 + 2 * α) * s1 - (1 + 4 * α) * s2
    2 * (a * u * (1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) ^ 2
      + ((s2 * (1 + u ^ 2) ^ 2 + 4 * α * s2 * (1 - u ^ 4) + β * (1 - u ^ 2) ^ 2) / 4) ^ 2 - 1 =
      -(2 * u ^ 2 * (1 - u ^ 2) / (1 - a ^ 2)) *
        (2 * (1 - s1 - a ^ 2 / 2) * u ^ 2 * (u ^ 2 * (1 - a ^ 2) + a ^ 2 * (1 - u ^ 2))
          + (1 - u ^ 2) ^ 2 * (s2 - s1) ^ 2
          + (1 - s2 - a ^ 2) * u ^ 2 * (1 - u ^ 2) * (1 - a ^ 2)) := by
  dsimp only; field_simp
  linear_combination (-128 * u ^ 2 + 128 * u ^ 2 * s2 ^ 2 - 256 * u ^ 2 * s1 * s2 +
    128 * u ^ 2 * s1 ^ 2 + 128 * u ^ 4 - 384 * u ^ 4 * s2 ^ 2 + 768 * u ^ 4 * s1 * s2 -
    384 * u ^ 4 * s1 ^ 2 + 128 * u ^ 6 + 384 * u ^ 6 * s2 ^ 2 - 256 * u ^ 6 * s1 -
    768 * u ^ 6 * s1 * s2 + 384 * u ^ 6 * s1 ^ 2 - 192 * u ^ 8 - 64 * u ^ 8 * s2 ^ 2 +
    256 * u ^ 8 * s1 + 256 * u ^ 8 * s1 * s2 - 128 * u ^ 8 * s1 ^ 2 + 128 * a ^ 2 * u ^ 2 -
    256 * a ^ 2 * u ^ 4 * s1 - 384 * a ^ 2 * u ^ 6 + 768 * a ^ 2 * u ^ 6 * s1 +
    448 * a ^ 2 * u ^ 8 - 64 * a ^ 2 * u ^ 8 * s2 ^ 2 - 512 * a ^ 2 * u ^ 8 * s1 -
    128 * a ^ 4 * u ^ 8) * hs1_sq + (128 * u ^ 2 - 128 * u ^ 4 - 128 * u ^ 6 +
    256 * u ^ 6 * s1 + 192 * u ^ 8 - 256 * u ^ 8 * s1 - 128 * a ^ 2 * u ^ 2 + 128 * a ^ 2 * u ^ 4 +
    128 * a ^ 2 * u ^ 6 - 256 * a ^ 2 * u ^ 6 * s1 - 256 * a ^ 2 * u ^ 8 +
    256 * a ^ 2 * u ^ 8 * s1 + 64 * a ^ 4 * u ^ 8) * hs2_sq

/-- Lemma 3.5 (`lem:atpointzero`): if `f_s(0, α) = f_d(0, α, β) = 0` with `α, β > 0`, then
`α = 1 / √(1 - a^2) - 1/2`, `β = β_0(α)`, and `f_s(u, α) ≤ 0` and `f_d(u, α, β) ≤ 0` for all
`u ∈ [-1, 1]`. -/
lemma atpointzero {a α β : ℝ} (ha : IsAdmissibleSquareParam a) (hα : 0 < α) (hβ : 0 < β)
    (hs0 : sideError a α 0 = 0) (hd0 : diagonalError a α β 0 = 0) :
    α = 1 / Real.sqrt (1 - a ^ 2) - 1 / 2 ∧ β = equalCenterBeta a α ∧
    ∀ u ∈ Set.Icc (-1 : ℝ) 1, sideError a α u ≤ 0 ∧ diagonalError a α β u ≤ 0 := by
  have ha1 := ha.one_sub_sq_pos
  let s1 := Real.sqrt (1 - a ^ 2); let s2 := Real.sqrt (1 - 2 * a ^ 2)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr ha1
  have hs1_sq : s1 ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha.one_sub_sq_nonneg
  have hs2_sq : s2 ^ 2 = 1 - 2 * a ^ 2 := Real.sq_sqrt ha.one_sub_two_sq_nonneg
  have hα_eq : α = 1 / s1 - 1 / 2 := by
    rw [sideError_zero] at hs0
    have h1 : (s1 * ((1 + 2 * α) / 2)) ^ 2 = 1 ^ 2 := by rw [mul_pow, hs1_sq]; linarith
    have h2 : s1 * ((1 + 2 * α) / 2) = 1 := (sq_eq_sq₀ (by positivity) zero_le_one).mp h1
    have hs1_ne := hs1_pos.ne'; field_simp at h2 ⊢; linarith
  have hβ_eq : β = equalCenterBeta a α :=
    (diagonalError_zero_eq_sideError_zero_iff ha (le_of_lt hα) hβ).mp (hd0.trans hs0.symm)
  have hα_frac : α = (2 - s1) / (2 * s1) := by rw [hα_eq]; have hs1_ne := hs1_pos.ne'; field_simp
  refine ⟨hα_eq, hβ_eq, fun u hu ↦ ?_⟩
  have hu2 := sq_nonneg u; have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith only [hu.1, hu.2]
  have hfs_id := poly_id_lemma35_fs a u s1 hs1_pos.ne' hs1_sq; dsimp only at hfs_id
  rw [← hα_frac] at hfs_id
  have hfd_id := poly_id_lemma35_fd a u s1 s2 ha1.ne' hs1_pos.ne' hs1_sq hs2_sq
  dsimp only at hfd_id; rw [← hα_frac] at hfd_id
  have ha4 : 0 ≤ a ^ 4 := by positivity
  have hc1 : 0 ≤ 1 - s1 - a ^ 2 / 2 := by
    have : s1 ≤ 1 - a ^ 2 / 2 := by
      dsimp only [s1]; rw [Real.sqrt_le_iff]; refine ⟨by nlinarith only [ha.sq_le_half], ?_⟩
      linarith only [ha4, show (1 - a ^ 2 / 2) ^ 2 - (1 - a ^ 2) = a ^ 4 / 4 by ring]
    linarith
  have hc2 : 0 ≤ 1 - s2 - a ^ 2 := by
    have : s2 ≤ 1 - a ^ 2 := by
      dsimp only [s2]; rw [Real.sqrt_le_iff]; refine ⟨ha.one_sub_sq_nonneg, ?_⟩
      linarith only [ha4, show (1 - a ^ 2) ^ 2 - (1 - 2 * a ^ 2) = a ^ 4 by ring]
    linarith
  have ha2 := sq_nonneg a
  have hpos_term : 0 ≤ (2 * u ^ 2 * (1 - u ^ 2) / (1 - a ^ 2)) *
      (2 * (1 - s1 - a ^ 2 / 2) * u ^ 2 * (u ^ 2 * (1 - a ^ 2) + a ^ 2 * (1 - u ^ 2))
        + (1 - u ^ 2) ^ 2 * (s2 - s1) ^ 2
        + (1 - s2 - a ^ 2) * u ^ 2 * (1 - u ^ 2) * (1 - a ^ 2)) := by positivity
  rw [sideError_apply, hfs_id, hβ_eq, diagonalError_apply, equalCenterBeta_apply, hfd_id]
  have hfs_nonneg : 0 ≤ (1 - s1) ^ 2 * u ^ 2 * (1 - u ^ 2) := by positivity
  exact ⟨by linarith, by linarith⟩

private noncomputable def centerMatchedDiagDeriv (a u α : ℝ) : ℝ :=
  let s1 := Real.sqrt (1 - a ^ 2); let s2 := Real.sqrt (1 - 2 * a ^ 2); let β := equalCenterBeta a α
  (1 / 2 * s2 * β * (1 - u ^ 4) * (1 - u ^ 2) ^ 2 + 2 * α * (1 - 2 * a ^ 2) * (1 - u ^ 4) ^ 2
    + 4 * a ^ 2 * α * u ^ 2 * (1 - u ^ 2) ^ 2 + 1 / 2 * (1 - 2 * a ^ 2) * (1 - u ^ 8)
    + u ^ 2 * (1 - u ^ 4))
  + (1 / 8 * (1 - u ^ 2) ^ 2 * (β * (1 - u ^ 2) ^ 2 + s2 * (1 + u ^ 2) ^ 2
      + 4 * s2 * α * (1 - u ^ 4))) * (4 * (s1 - s2))

private lemma hasDerivAt_centerMatchedDiag {a : ℝ} (ha : IsAdmissibleSquareParam a) (u α : ℝ) :
    HasDerivAt (fun t ↦ diagonalError a t (equalCenterBeta a t) u)
      (centerMatchedDiagDeriv a u α) α := by
  simp_rw [diagonalError_apply]
  let s1 := Real.sqrt (1 - a ^ 2); let s2 := Real.sqrt (1 - 2 * a ^ 2)
  have h1 := ((((hasDerivAt_id' α).const_mul 2 |>.mul_const (1 - u ^ 2)).const_add
    (1 + u ^ 2)).const_mul (a * u)).div_const 2
  have hβ : HasDerivAt (equalCenterBeta a) (4 * (s1 - s2)) α := by
    rw [equalCenterBeta_def]
    refine ((((((hasDerivAt_id' α).const_mul 2).const_add 1).const_mul 2).mul_const s1).sub
      ((((hasDerivAt_id' α).const_mul 4).const_add 1).mul_const s2)).congr_deriv (by ring)
  have h2 := (((((hasDerivAt_id' α).const_mul 4).mul_const s2).mul_const (1 - u ^ 4)).const_add
    (s2 * (1 + u ^ 2) ^ 2) |>.add (hβ.mul_const ((1 - u ^ 2) ^ 2))).div_const 4
  have hs2_sq : s2 ^ 2 = 1 - 2 * a ^ 2 := Real.sq_sqrt ha.one_sub_two_sq_nonneg
  refine ((((h1.pow 2).const_mul 2).add (h2.pow 2)).sub_const 1).congr_deriv ?_
  dsimp only [centerMatchedDiagDeriv]; simp only [Pi.add_apply, equalCenterBeta_apply, mul_one]
  linear_combination (1 / 2 + 2 * α + u ^ 2 - 4 * u ^ 4 * α - u ^ 6
    - 1 / 2 * u ^ 8 + 2 * u ^ 8 * α) * hs2_sq

private lemma poly_id_lemma36 (a u α s1 s2 : ℝ)
    (hs1_sq : s1 ^ 2 = 1 - a ^ 2) (hs2_sq : s2 ^ 2 = 1 - 2 * a ^ 2) :
    let β := 2 * (1 + 2 * α) * s1 - (1 + 4 * α) * s2
    let d0 := (1 / 2 * s2 * β + 2 * α * (1 - 2 * a ^ 2) + 1 / 2 * (1 - 2 * a ^ 2))
      + (1 / 8 * (β + s2 + 4 * s2 * α)) * (4 * (s1 - s2))
    let du := (1 / 2 * s2 * β * (1 - u ^ 4) * (1 - u ^ 2) ^ 2
      + 2 * α * (1 - 2 * a ^ 2) * (1 - u ^ 4) ^ 2 + 4 * a ^ 2 * α * u ^ 2 * (1 - u ^ 2) ^ 2
      + 1 / 2 * (1 - 2 * a ^ 2) * (1 - u ^ 8) + u ^ 2 * (1 - u ^ 4))
      + (1 / 8 * (1 - u ^ 2) ^ 2 * (β * (1 - u ^ 2) ^ 2 + s2 * (1 + u ^ 2) ^ 2
        + 4 * s2 * α * (1 - u ^ 4))) * (4 * (s1 - s2))
    let k := (s2 - s1) ^ 2 * (1 - u ^ 2) * (2 * (1 - u ^ 2) ^ 2 + u ^ 2 + u ^ 4)
      + 2 * s2 * s1 * u ^ 2 * (1 - u ^ 4) + u ^ 6 * (1 - a ^ 2)
      + a ^ 2 * u ^ 2 * (1 - u ^ 2) * (3 - u ^ 2)
    let n := (s2 - s1) ^ 2 * (2 - 5 * u ^ 2 + 5 * u ^ 4 - 3 * u ^ 6 / 2)
      + s2 * s1 * u ^ 2 + a ^ 2 * (u ^ 2 - u ^ 4 + u ^ 6 / 2)
    d0 - du = 2 * u ^ 2 * (k * (α - 1 / 2) + n) := by
  dsimp only
  linear_combination (2 * u ^ 2 + 4 * u ^ 2 * α - u ^ 4 - 2 * u ^ 4 * α - 4 * u ^ 6 * α
      - u ^ 8 + 4 * u ^ 8 * α) * hs1_sq + (-u ^ 2 - 4 * u ^ 2 * α + u ^ 4 - 2 * u ^ 4 * α
    - u ^ 6 + 4 * u ^ 6 * α - 1 / 2 * u ^ 8) * hs2_sq

/-- Lemma 3.6 (`lem:speedincreasing`): along the center-matching curve `β = β_0(α)` in the
nonnegative regime `f_s(0, α) = f_d(0, α, β) ≥ 0`, we have `β = β_0(α)` and the rate of growth
in `α` is maximal at `u = 0`. -/
lemma speedincreasing {a α β : ℝ} (ha : IsAdmissibleSquareParam a) (hα : 0 < α) (hβ : 0 < β)
    (heq : diagonalError a α β 0 = sideError a α 0) (hs0 : 0 ≤ sideError a α 0) :
    β = equalCenterBeta a α ∧
    ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      deriv (fun t ↦ diagonalError a t (equalCenterBeta a t) 0) α ≥
        deriv (fun t ↦ diagonalError a t (equalCenterBeta a t) u) α := by
  refine ⟨(diagonalError_zero_eq_sideError_zero_iff ha (le_of_lt hα) hβ).mp heq, ?_⟩
  have hα_gt_half := one_half_lt_of_sideError_zero_pos ha hα hs0; intro u hu
  rw [(hasDerivAt_centerMatchedDiag ha 0 α).deriv, (hasDerivAt_centerMatchedDiag ha u α).deriv,
    ge_iff_le, ← sub_nonneg]
  have hid := poly_id_lemma36 a u α (Real.sqrt (1 - a ^ 2)) (Real.sqrt (1 - 2 * a ^ 2))
    (Real.sq_sqrt ha.one_sub_sq_nonneg) (Real.sq_sqrt ha.one_sub_two_sq_nonneg)
  dsimp only [centerMatchedDiagDeriv] at hid ⊢; simp_rw [equalCenterBeta_apply]
  simp only [zero_pow (by norm_num : 4 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 8 ≠ 0), sub_zero, add_zero, mul_zero, mul_one, one_pow]; rw [hid]
  have hu2 := sq_nonneg u; have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith only [hu.1, hu.2]
  have h1u4 : 0 ≤ 1 - u ^ 4 := by
    rw [show 1 - u ^ 4 = (1 - u ^ 2) * (1 + u ^ 2) by ring]; positivity
  have ha1 := ha.one_sub_sq_nonneg; have ha2 := sq_nonneg a
  have h3u : 0 ≤ 3 - u ^ 2 := by linarith
  have hα_sub : 0 ≤ α - 1 / 2 := by linarith
  have hpoly_u : 0 ≤ 2 - 5 * u ^ 2 + 5 * u ^ 4 - 3 * u ^ 6 / 2 := by
    rw [show 2 - 5 * u ^ 2 + 5 * u ^ 4 - 3 * u ^ 6 / 2 =
      ((1 - u ^ 2) * ((2 - 3 * u ^ 2 / 2) ^ 2 + 7 * u ^ 4 / 4) + u ^ 6) / 2 by ring]; positivity
  have hpoly_u2 : 0 ≤ u ^ 2 - u ^ 4 + u ^ 6 / 2 := by
    rw [show u ^ 2 - u ^ 4 + u ^ 6 / 2 = u ^ 2 * ((1 - u ^ 2 / 2) ^ 2 + u ^ 4 / 4) by ring]
    positivity
  positivity

/-- Corollary 3.7: if `f_s(0, α) = f_d(0, α, β) ≥ 0` with `α, β > 0`, then both `f_s(·, α)` and
`f_d(·, α, β)` attain their maximum on `[-1, 1]` at `u = 0`. -/
lemma max_sideError_diagonalError_of_eq_nonneg {a α β : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα : 0 < α) (hβ : 0 < β) (heq : diagonalError a α β 0 = sideError a α 0)
    (hs0 : 0 ≤ sideError a α 0) :
    ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      sideError a α u ≤ sideError a α 0 ∧ diagonalError a α β u ≤ sideError a α 0 := by
  let α₀ := zeroCenterAlpha a; have hα₀_pos : 0 < α₀ := zeroCenterAlpha_pos ha
  have hs_α₀ : sideError a α₀ 0 = 0 := sideError_zeroCenterAlpha_zero ha
  have hα₀_le_α : α₀ ≤ α := by
    by_contra hlt; push Not at hlt
    linarith [strictMonoOn_sideError_alpha ha (u := 0) ⟨by norm_num, by norm_num⟩ hα hα₀_pos hlt]
  have hβ_eq : β = equalCenterBeta a α :=
    (diagonalError_zero_eq_sideError_zero_iff ha (le_of_lt hα) hβ).mp heq
  intro u hu
  refine ⟨by have h := sideError_le_max_zero_one ha α hu; rwa [max_eq_left hs0] at h, ?_⟩
  let φ : ℝ → ℝ := (fun t ↦ diagonalError a t (equalCenterBeta a t) 0) -
    (fun t ↦ diagonalError a t (equalCenterBeta a t) u)
  have hcont_φ : Continuous φ := by
    dsimp only [φ]; simp_rw [diagonalError_apply, equalCenterBeta_apply]; fun_prop
  have hmono : MonotoneOn φ (Set.Icc α₀ α) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc α₀ α) hcont_φ.continuousOn
      (fun t _ ↦ ((hasDerivAt_centerMatchedDiag ha 0 t).sub
        (hasDerivAt_centerMatchedDiag ha u t)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Icc] at ht; dsimp only [φ]
    rw [((hasDerivAt_centerMatchedDiag ha 0 t).sub (hasDerivAt_centerMatchedDiag ha u t)).deriv]
    have ht_pos : 0 < t := lt_trans hα₀_pos ht.1
    have hβt_pos : 0 < equalCenterBeta a t := equalCenterBeta_pos ha (le_of_lt ht_pos)
    have hst0 : 0 ≤ sideError a t 0 := by
      have hlt : sideError a α₀ 0 < sideError a t 0 :=
        strictMonoOn_sideError_alpha ha (u := 0) ⟨by norm_num, by norm_num⟩ hα₀_pos ht_pos ht.1
      linarith
    have hsp := (speedincreasing ha ht_pos hβt_pos
      ((diagonalError_zero_eq_sideError_zero_iff ha (le_of_lt ht_pos) hβt_pos).mpr rfl) hst0).2
      u hu
    rw [(hasDerivAt_centerMatchedDiag ha 0 t).deriv,
      (hasDerivAt_centerMatchedDiag ha u t).deriv] at hsp; linarith
  have hφ_α₀ : 0 ≤ φ α₀ := by
    have hβ₀_pos := equalCenterBeta_pos ha (le_of_lt hα₀_pos)
    have hd₀_eq : diagonalError a α₀ (equalCenterBeta a α₀) 0 = 0 := by
      rw [(diagonalError_zero_eq_sideError_zero_iff ha (le_of_lt hα₀_pos) hβ₀_pos).mpr rfl, hs_α₀]
    obtain ⟨_, _, hle_u⟩ := atpointzero ha hα₀_pos hβ₀_pos hs_α₀ hd₀_eq
    dsimp only [φ, Pi.sub_apply]; linarith [(hle_u u hu).2]
  have hφ_α := hmono ⟨le_rfl, hα₀_le_α⟩ ⟨hα₀_le_α, le_rfl⟩ hα₀_le_α
  dsimp only [φ, Pi.sub_apply] at hφ_α₀ hφ_α; rw [hβ_eq] at heq ⊢; linarith

/-! ### Lemma 3.8 (`lem:greatergraph1`): Center-Matching Dominates Diagonal Error -/

private lemma poly_id_lemma38 (a u α r s1 s2 : ℝ) (ha1 : 1 - a ^ 2 ≠ 0)
    (hs1_sq : s1 ^ 2 = 1 - a ^ 2) (hs2_sq : s2 ^ 2 = 1 - 2 * a ^ 2) :
    let αc := (2 * r * s1 - 1 + a ^ 2) / (2 * (1 - a ^ 2))
    let βc := 2 * (1 + 2 * αc) * s1 - (1 + 4 * αc) * s2; let βα := 4 * r - (1 + 4 * α) * s2
    let d_curve :=
      2 * a ^ 2 * u ^ 2 * (1 + u ^ 2 + 2 * αc * (1 - u ^ 2)) * (s1 / (1 - a ^ 2) * (1 - u ^ 2))
      + 2 * ((s2 * (1 + u ^ 2) ^ 2 + 4 * αc * s2 * (1 - u ^ 4) + βc * (1 - u ^ 2) ^ 2) / 4) *
        ((4 * s1 / (1 - a ^ 2) * s2 * (1 - u ^ 4) +
          (4 * s1 ^ 2 / (1 - a ^ 2) - 4 * s1 * s2 / (1 - a ^ 2)) * (1 - u ^ 2) ^ 2) / 4)
    let d_fixed :=
      2 * ((s2 * (1 + u ^ 2) ^ 2 + 4 * α * s2 * (1 - u ^ 4) + βα * (1 - u ^ 2) ^ 2) / 4) *
        (4 * (1 - u ^ 2) ^ 2 / 4)
    let A1 := 2 * s2 * (1 - a ^ 2) * (1 - u ^ 2) ^ 2
    let A2 := 2 * (1 - u ^ 2) * (2 * (1 - u ^ 2) * s2 * s1 + 2 * u ^ 2 * (1 - 2 * a ^ 2) + a ^ 2)
    let A3 := 2 * s2 * s1 * 2 * (1 - u ^ 2) ^ 2 * (1 - s1)
      + 2 * (s1 * (u ^ 4 * (1 - 2 * a ^ 2) + a ^ 2 * u ^ 2)
        + (1 - u ^ 2) * ((1 - 2 * a ^ 2) * 2 * u ^ 2 + a ^ 2))
    d_curve - d_fixed =
      2 * u ^ 2 * (1 - u ^ 2) / (1 - a ^ 2) * (A1 * (3 / 2 - α) + A2 * (r - 1) + A3) := by
  dsimp only; field_simp
  linear_combination (8 * r + 8 * r * s1 ^ 2 + 32 * u ^ 2 * s2 - 32 * u ^ 2 * r +
    32 * u ^ 2 * r * s1 * s2 - 32 * u ^ 2 * r * s1 ^ 2 - 88 * u ^ 4 * s2 + 48 * u ^ 4 * r +
    32 * u ^ 4 * r * s2 ^ 2 - 96 * u ^ 4 * r * s1 * s2 + 48 * u ^ 4 * r * s1 ^ 2 +
    80 * u ^ 6 * s2 - 32 * u ^ 6 * r - 64 * u ^ 6 * r * s2 ^ 2 + 96 * u ^ 6 * r * s1 * s2 -
    32 * u ^ 6 * r * s1 ^ 2 - 24 * u ^ 8 * s2 + 8 * u ^ 8 * r + 32 * u ^ 8 * r * s2 ^ 2 -
    32 * u ^ 8 * r * s1 * s2 + 8 * u ^ 8 * r * s1 ^ 2 - 8 * a ^ 2 * r - 32 * a ^ 2 * u ^ 2 * s2 +
    48 * a ^ 2 * u ^ 2 * r + 88 * a ^ 2 * u ^ 4 * s2 - 80 * a ^ 2 * u ^ 4 * r -
    80 * a ^ 2 * u ^ 6 * s2 + 48 * a ^ 2 * u ^ 6 * r + 24 * a ^ 2 * u ^ 8 * s2 -
    8 * a ^ 2 * u ^ 8 * r) * hs1_sq + (32 * u ^ 4 * r + 16 * u ^ 6 * s1 - 64 * u ^ 6 * r -
    16 * u ^ 8 * s1 + 32 * u ^ 8 * r - 32 * a ^ 2 * u ^ 4 * r - 16 * a ^ 2 * u ^ 6 * s1 +
    64 * a ^ 2 * u ^ 6 * r + 16 * a ^ 2 * u ^ 8 * s1 - 32 * a ^ 2 * u ^ 8 * r) * hs2_sq

private noncomputable def ggA1 (a u : ℝ) : ℝ :=
  2 * Real.sqrt (1 - 2 * a ^ 2) * (1 - a ^ 2) * (1 - u ^ 2) ^ 2

private noncomputable def ggA2 (a u : ℝ) : ℝ :=
  2 * (1 - u ^ 2) * (2 * (1 - u ^ 2) * Real.sqrt (1 - 2 * a ^ 2) * Real.sqrt (1 - a ^ 2) +
    2 * u ^ 2 * (1 - 2 * a ^ 2) + a ^ 2)

private noncomputable def ggA3 (a u : ℝ) : ℝ :=
  2 * Real.sqrt (1 - 2 * a ^ 2) * Real.sqrt (1 - a ^ 2) * 2 * (1 - u ^ 2) ^ 2 *
      (1 - Real.sqrt (1 - a ^ 2)) +
    2 * (Real.sqrt (1 - a ^ 2) * (u ^ 4 * (1 - 2 * a ^ 2) + a ^ 2 * u ^ 2) +
      (1 - u ^ 2) * ((1 - 2 * a ^ 2) * 2 * u ^ 2 + a ^ 2))

private lemma ggA_nonneg {a u : ℝ} (ha : IsAdmissibleSquareParam a) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ ggA1 a u ∧ 0 ≤ ggA2 a u ∧ 0 ≤ ggA3 a u := by
  have ha1 := ha.one_sub_sq_nonneg; have ha12 := ha.one_sub_two_sq_nonneg
  have hu2 := sq_nonneg u; have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith only [hu.1, hu.2]
  have h1s : 0 ≤ 1 - Real.sqrt (1 - a ^ 2) := by
    rw [sub_nonneg, Real.sqrt_le_iff]; exact ⟨zero_le_one, by nlinarith only [sq_nonneg a]⟩
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [ggA1, ggA2, ggA3] <;> positivity

private lemma ggA3_pos {a u : ℝ} (ha : IsAdmissibleSquareParam a) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ggA3 a u := by
  have ha0 := ha.pos; have ha12 := ha.one_sub_two_sq_nonneg
  have hu0 := hu.1; have h1u : 0 < 1 - u ^ 2 := by nlinarith only [hu.1, hu.2]
  have h1s : 0 ≤ 1 - Real.sqrt (1 - a ^ 2) := by
    rw [sub_nonneg, Real.sqrt_le_iff]; exact ⟨zero_le_one, by nlinarith only [sq_nonneg a]⟩
  dsimp only [ggA3]; positivity

private noncomputable def greatergraph1DerivDiff (a α u r : ℝ) : ℝ :=
  2 * u ^ 2 * (1 - u ^ 2) / (1 - a ^ 2) * (ggA1 a u * (3 / 2 - α) + ggA2 a u * (r - 1) + ggA3 a u)

private lemma hasDerivAt_greatergraph1_diff {a : ℝ} (ha : IsAdmissibleSquareParam a) (α u r : ℝ) :
    let s1 := Real.sqrt (1 - a ^ 2); let s2 := Real.sqrt (1 - 2 * a ^ 2)
    let αc : ℝ → ℝ := fun t ↦ (2 * t * s1 - 1 + a ^ 2) / (2 * (1 - a ^ 2))
    let βc : ℝ → ℝ := fun t ↦ equalCenterBeta a (αc t)
    let βα : ℝ → ℝ := fun t ↦ 4 * t - (1 + 4 * α) * s2
    HasDerivAt (fun t ↦ diagonalError a (αc t) (βc t) u - diagonalError a α (βα t) u)
      (greatergraph1DerivDiff a α u r) r := by
  dsimp only; simp_rw [diagonalError_apply]; have h1a : 1 - a ^ 2 ≠ 0 := ha.one_sub_sq_pos.ne'
  let s1 := Real.sqrt (1 - a ^ 2); let s2 := Real.sqrt (1 - 2 * a ^ 2)
  have hs1_sq : s1 ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha.one_sub_sq_nonneg
  have hs2_sq : s2 ^ 2 = 1 - 2 * a ^ 2 := Real.sq_sqrt ha.one_sub_two_sq_nonneg
  have hαc : HasDerivAt (fun t ↦ (2 * t * s1 - 1 + a ^ 2) / (2 * (1 - a ^ 2)))
      (s1 / (1 - a ^ 2)) r := by
    refine (((((hasDerivAt_id' r).const_mul 2).mul_const s1).sub_const 1
      |>.add_const (a ^ 2)).div_const _).congr_deriv ?_; field_simp
  have hβc : HasDerivAt (fun t ↦ equalCenterBeta a ((2 * t * s1 - 1 + a ^ 2) / (2 * (1 - a ^ 2))))
      (4 * s1 ^ 2 / (1 - a ^ 2) - 4 * s1 * s2 / (1 - a ^ 2)) r := by
    simp_rw [equalCenterBeta_apply]
    refine (((((hαc.const_mul 2).const_add 1).const_mul 2).mul_const s1).sub
      (((hαc.const_mul 4).const_add 1).mul_const s2)).congr_deriv ?_; field_simp; ring
  have h1a_term := ((((hαc.const_mul 2).mul_const (1 - u ^ 2)).const_add (1 + u ^ 2)).const_mul
    (a * u)).div_const 2
  have h1b_term := (((((hαc.const_mul 4).mul_const s2).mul_const (1 - u ^ 4)).const_add
    (s2 * (1 + u ^ 2) ^ 2)).add (hβc.mul_const ((1 - u ^ 2) ^ 2))).div_const 4
  have hβα : HasDerivAt (fun t ↦ 4 * t - (1 + 4 * α) * s2) 4 r :=
    (((hasDerivAt_id' r).const_mul 4).sub_const ((1 + 4 * α) * s2)).congr_deriv (by ring)
  have h2b_term := ((hβα.mul_const ((1 - u ^ 2) ^ 2)).const_add
    (s2 * (1 + u ^ 2) ^ 2 + 4 * α * s2 * (1 - u ^ 4))).div_const 4
  refine (((((h1a_term.pow 2).const_mul 2).add (h1b_term.pow 2)).sub_const 1).sub
    (((h2b_term.pow 2).const_add
      (2 * (a * u * (1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) ^ 2)).sub_const 1)).congr_deriv ?_
  have hid := poly_id_lemma38 a u α r s1 s2 h1a hs1_sq hs2_sq
  dsimp only at hid; dsimp only [greatergraph1DerivDiff, ggA1, ggA2, ggA3] at hid ⊢
  simp only [equalCenterBeta_apply, Pi.add_apply, Nat.reduceSub, pow_one]
  dsimp only [s1, s2] at hid ⊢
  ring_nf at hid ⊢; linarith

private lemma greatergraph1_aux {a α β α' β' : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα : 0 < α) (hβ : 0 < β) (hα' : 0 < α') (hβ' : 0 < β')
    (hgt : diagonalError a α β 0 > sideError a α 0) (hs0 : 0 ≤ sideError a α 0)
    (hs' : sideError a α' 0 = diagonalError a α β 0)
    (hd' : diagonalError a α' β' 0 = diagonalError a α β 0) :
    (∀ u ∈ Set.Icc (-1 : ℝ) 1,
      diagonalError a α β u ≤ diagonalError a α' β' u ∧
      diagonalError a α' β' u ≤ diagonalError a α β 0) ∧
    (α < 3 / 2 → ∀ u ∈ Set.Ioo (0 : ℝ) 1, diagonalError a α β u < diagonalError a α' β' u) := by
  have ha1 := ha.one_sub_sq_pos
  let s1 := Real.sqrt (1 - a ^ 2); let s2 := Real.sqrt (1 - 2 * a ^ 2)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr ha1
  have hs1_sq : s1 ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha.one_sub_sq_nonneg
  let r₀ := Real.sqrt (1 + sideError a α 0); let r₁ := Real.sqrt (1 + diagonalError a α β 0)
  have hr₀_ge1 : 1 ≤ r₀ := Real.le_sqrt (by norm_num) (by linarith) |>.mpr (by linarith)
  have hr₀_lt_r₁ : r₀ < r₁ := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hr₀_sq : r₀ ^ 2 = 1 + sideError a α 0 := Real.sq_sqrt (by linarith)
  have hr₁_sq : r₁ ^ 2 = 1 + diagonalError a α β 0 := Real.sq_sqrt (by linarith)
  let αc : ℝ → ℝ := fun r ↦ (2 * r * s1 - 1 + a ^ 2) / (2 * (1 - a ^ 2))
  let βc : ℝ → ℝ := fun r ↦ equalCenterBeta a (αc r)
  let βα : ℝ → ℝ := fun r ↦ 4 * r - (1 + 4 * α) * s2
  have hαc_of_eq : ∀ {r t : ℝ}, 0 ≤ r → 0 < t → sideError a t 0 = r ^ 2 - 1 → αc r = t := by
    intro r t hr ht hst
    have h1 : (s1 * ((1 + 2 * t) / 2)) ^ 2 = r ^ 2 := by
      rw [mul_pow, hs1_sq]; rw [sideError_zero] at hst; linarith
    have h2 : s1 * ((1 + 2 * t) / 2) = r := (sq_eq_sq₀ (by positivity) hr).mp h1
    dsimp only [αc]; field_simp; linear_combination -2 * s1 * h2 + (1 + 2 * t) * hs1_sq
  have hα_r₀ : αc r₀ = α := hαc_of_eq (by linarith) hα (by linarith)
  have hα'_r₁ : αc r₁ = α' := hαc_of_eq (by linarith) hα' (by linarith)
  have hβ'_r₁ : βc r₁ = β' := by
    dsimp only [βc]; rw [hα'_r₁]
    exact ((diagonalError_zero_eq_sideError_zero_iff ha (le_of_lt hα') hβ').mp
      (hd'.trans hs'.symm)).symm
  have hβ_r₁ : βα r₁ = β := by
    have h1 : ((s2 * (1 + 4 * α) + β) / 4) ^ 2 = r₁ ^ 2 := by rw [hr₁_sq, diagonalError_zero]; ring
    have := (sq_eq_sq₀ (by positivity) (by linarith)).mp h1; dsimp only [βα]; linarith
  have hβ_r₀ : βc r₀ = βα r₀ := by
    dsimp only [βc, βα]; rw [equalCenterBeta_apply, hα_r₀]; dsimp only [s1, s2]
    have h1 : (Real.sqrt (1 - a ^ 2) * ((1 + 2 * α) / 2)) ^ 2 = r₀ ^ 2 := by
      rw [mul_pow, hs1_sq, hr₀_sq, sideError_zero]; ring
    have := (sq_eq_sq₀ (by positivity) (by linarith)).mp h1; linarith
  have hderiv_nonneg : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ r ∈ Set.Icc r₀ r₁,
      0 ≤ greatergraph1DerivDiff a α u r := by
    intro u hu r hr; dsimp only [greatergraph1DerivDiff]
    have hu2 := sq_nonneg u; have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith only [hu.1, hu.2]
    obtain ⟨hA1, hA2, hA3⟩ := ggA_nonneg ha hu; have hr_sub : 0 ≤ r - 1 := by linarith [hr.1]
    have hbracket : 0 ≤ ggA1 a u * (3 / 2 - α) + ggA2 a u * (r - 1) + ggA3 a u := by
      rcases le_or_gt α (3 / 2) with hα_le | hα_gt
      · exact add_nonneg (add_nonneg (mul_nonneg hA1 (sub_nonneg.mpr hα_le))
          (mul_nonneg hA2 hr_sub)) hA3
      · have hr₀_ge : s1 * (1 + 2 * α) / 2 ≤ r₀ := by
          have h1 : (s1 * ((1 + 2 * α) / 2)) ^ 2 = r₀ ^ 2 := by
            rw [mul_pow, hs1_sq, hr₀_sq, sideError_zero]; ring
          linarith [(sq_eq_sq₀ (by positivity) (by linarith)).mp h1]
        have hslope : 0 ≤ ggA2 a u * s1 - ggA1 a u := by
          dsimp only [ggA1, ggA2, s1, s2]; have ha12 := ha.one_sub_two_sq_nonneg
          rw [show (2 * (1 - u ^ 2) * (2 * (1 - u ^ 2) * Real.sqrt (1 - 2 * a ^ 2) *
              Real.sqrt (1 - a ^ 2) + 2 * u ^ 2 * (1 - 2 * a ^ 2) + a ^ 2)) *
              Real.sqrt (1 - a ^ 2) - 2 * Real.sqrt (1 - 2 * a ^ 2) * (1 - a ^ 2) *
              (1 - u ^ 2) ^ 2 =
              2 * (1 - u ^ 2) * (Real.sqrt (1 - 2 * a ^ 2) * (1 - a ^ 2) * (1 - u ^ 2) +
                (2 * u ^ 2 * (1 - 2 * a ^ 2) + a ^ 2) * Real.sqrt (1 - a ^ 2)) by
            linear_combination 4 * (1 - u ^ 2) ^ 2 * Real.sqrt (1 - 2 * a ^ 2) * hs1_sq]; positivity
        have hs1_21 : 0 ≤ 2 * s1 - 1 := by
          have : (2 / 3 : ℝ) < s1 := by
            dsimp only [s1]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
            exact Real.sqrt_lt_sqrt (by norm_num) (by have := ha.sq_le_half; linarith)
          linarith
        have h1 : 0 ≤ ggA1 a u * (3 / 2 - α) + ggA2 a u * (s1 * (1 + 2 * α) / 2 - 1) := by
          rw [show ggA1 a u * (3 / 2 - α) + ggA2 a u * (s1 * (1 + 2 * α) / 2 - 1) =
              ggA2 a u * (2 * s1 - 1) + (α - 3 / 2) * (ggA2 a u * s1 - ggA1 a u) by ring]
          exact add_nonneg (mul_nonneg hA2 hs1_21)
            (mul_nonneg (sub_nonneg.mpr (le_of_lt hα_gt)) hslope)
        have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right (le_trans hr₀_ge hr.1) 1) hA2
        exact add_nonneg (le_trans h1 (add_le_add_right h2 _)) hA3
    positivity
  have hmax_r₁ := max_sideError_diagonalError_of_eq_nonneg ha hα' hβ'
    (hd'.trans hs'.symm) (by linarith)
  have hcont_u : ∀ u, Continuous (fun t ↦
      diagonalError a (αc t) (βc t) u - diagonalError a α (βα t) u) := fun u ↦ by
    dsimp only [αc, βc, βα]; simp_rw [diagonalError_apply, equalCenterBeta_apply]; fun_prop
  refine ⟨fun u hu ↦ ?_, fun hα32 u hu ↦ ?_⟩
  · have hmono := monotoneOn_of_deriv_nonneg (convex_Icc r₀ r₁) (hcont_u u).continuousOn
      (fun r _ ↦ (hasDerivAt_greatergraph1_diff ha α u r).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Icc] at hr; rw [(hasDerivAt_greatergraph1_diff ha α u r).deriv]
        exact hderiv_nonneg u hu r ⟨le_of_lt hr.1, le_of_lt hr.2⟩)
    have hle := hmono ⟨le_rfl, le_of_lt hr₀_lt_r₁⟩ ⟨le_of_lt hr₀_lt_r₁, le_rfl⟩ (le_of_lt hr₀_lt_r₁)
    dsimp only at hle; rw [hα_r₀, hβ_r₀, sub_self, hα'_r₁, hβ'_r₁, hβ_r₁] at hle
    exact ⟨by linarith, by rw [← hs']; exact (hmax_r₁ u hu).2⟩
  · have hu_icc : u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], le_of_lt hu.2⟩
    have hstrict := strictMonoOn_of_deriv_pos (convex_Icc r₀ r₁) (hcont_u u).continuousOn
      (fun r hr ↦ by
        rw [interior_Icc] at hr; rw [(hasDerivAt_greatergraph1_diff ha α u r).deriv]
        dsimp only [greatergraph1DerivDiff]
        have h1u : 0 < 1 - u ^ 2 := by nlinarith only [hu.1, hu.2]
        obtain ⟨hA1, hA2, _⟩ := ggA_nonneg ha hu_icc; have hA3_pos := ggA3_pos ha hu
        have hu0 := hu.1; have h32 : 0 < 3 / 2 - α := by linarith
        have hr1 : 0 < r - 1 := by linarith [hr.1]
        positivity)
    have hlt := hstrict ⟨le_rfl, le_of_lt hr₀_lt_r₁⟩ ⟨le_of_lt hr₀_lt_r₁, le_rfl⟩ hr₀_lt_r₁
    dsimp only at hlt; rw [hα_r₀, hβ_r₀, sub_self, hα'_r₁, hβ'_r₁, hβ_r₁] at hlt; linarith

/-- Strict inequality in Lemma 3.8 (`lem:greatergraph1`) when `α < 3/2` and `u ∈ (0, 1)`. -/
lemma greatergraph1_strict {a α β α' β' : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα : 0 < α) (hβ : 0 < β) (hα' : 0 < α') (hβ' : 0 < β')
    (hgt : diagonalError a α β 0 > sideError a α 0) (hs0 : 0 ≤ sideError a α 0)
    (hs' : sideError a α' 0 = diagonalError a α β 0)
    (hd' : diagonalError a α' β' 0 = diagonalError a α β 0)
    (hα32 : α < 3 / 2) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    diagonalError a α β u < diagonalError a α' β' u :=
  (greatergraph1_aux ha hα hβ hα' hβ' hgt hs0 hs' hd').2 hα32 u hu

/-- Lemma 3.8 (`lem:greatergraph1`): if `f_d(0, α, β) > f_s(0, α) ≥ 0` and `(α', β')` satisfies
`f_s(0, α') = f_d(0, α, β) = f_d(0, α', β')`, then `f_d(u, α, β) ≤ f_d(u, α', β') ≤ f_d(0, α, β)`
for all `u ∈ [-1, 1]`. -/
lemma greatergraph1 {a α β α' β' : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα : 0 < α) (hβ : 0 < β) (hα' : 0 < α') (hβ' : 0 < β')
    (hgt : diagonalError a α β 0 > sideError a α 0) (hs0 : 0 ≤ sideError a α 0)
    (hs' : sideError a α' 0 = diagonalError a α β 0)
    (hd' : diagonalError a α' β' 0 = diagonalError a α β 0) :
    ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      diagonalError a α β u ≤ diagonalError a α' β' u ∧
      diagonalError a α' β' u ≤ diagonalError a α β 0 :=
  (greatergraph1_aux ha hα hβ hα' hβ' hgt hs0 hs' hd').1

end Papers.arxiv_2303_04434
