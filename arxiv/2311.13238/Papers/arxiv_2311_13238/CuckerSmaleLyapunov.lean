module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Hegselmann-Krause and Cucker-Smale type models with attractive-repulsive interaction",
   arXiv:2311.13238, https://arxiv.org/abs/2311.13238, DOI:
   https://doi.org/10.4310/CMS.250607103236. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2311_13238.Defs
public import Papers.arxiv_2311_13238.IntervalBounds
public import Papers.arxiv_2311_13238.CuckerSmalePrelim

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cucker--Smale Model with Attractive--Repulsive Interaction: Contraction & Lyapunov Estimates

Running maximum position diameter, running minimum communication weights, attractive-interval
velocity diameter contraction, and the piecewise-continuous Ha--Liu-type Lyapunov functionals
$\mathcal{D}(t)$ and $\mathcal{L}(t)$ (Section 7, lines 851--1096) for the Cucker--Smale model
with time-switching attractive--repulsive interaction on $\mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`), proved under standard Lean axioms.

## Main declarations

* **Running maximum position diameter & running minimum weights**:
  `csRunningMaxDiam_nonneg`, `csRunningMaxDiam_zero`, `ensembleDiam_le_csRunningMaxDiam`,
  `norm_sub_le_csRunningMaxDiam`, `csRunningMaxDiam_mono`, `continuousOn_csRunningMaxDiam`,
  `csRunningMaxDiam_sub_le_integral`, `csMinPsi_pos`, `csMinPsi_le_psi_norm_sub`,
  `csMinPsi_le_influenceSupNorm`, `antitoneOn_csMinPsi`, `continuousOn_csMinPsi`,
  `csSpatialWeight`, `csSpatialWeight_def`, `csSpatialWeight_csRunningMaxDiam`,
  `csSpatialWeight_pos`, `antitoneOn_csSpatialWeight`, `continuousOn_csSpatialWeight`,
  `intervalIntegrable_csSpatialWeight`, `csPhi_pos`, `antitoneOn_csPhi`, `continuousOn_csPhi`,
  `intervalIntegrable_csPhi`.
* **Positive-interval velocity diameter contraction**:
  `cs_integral_csPhi_subinterval_mem_Ioo`, `cs_posAlignment_diam_contraction_subinterval`,
  `cs_good_vel_diam_contraction`, `cs_integral_csPhi_mem_Ioo`,
  `cs_one_sub_integral_csPhi_mem_Ioo`.
* **Spatial dissipation & piecewise Lyapunov functionals $\mathcal{D}$ and $\mathcal{L}$**:
  `cs_spatialWeight_integral_le`, `csLyapunovD`, `csLyapunovD_def`, `csLyapunovD_zero`,
  `csLyapunovD_of_mem_good`, `csLyapunovD_of_mem_bad`, `csLyapunovD_nonneg`, `csLyapunovL`,
  `csLyapunovL_def`, `csLyapunovL_apply`, `csLyapunovL_nonneg`, `csLyapunovL_antitone_good`,
  `csLyapunovL_antitone_bad`, `csLyapunovL_good_zero_bound`, `csLyapunovL_good_bound`,
  `csLyapunovL_bad_bound`, `csLyapunovL_step_even`, `summable_log_inv_one_sub_bad_integral_csPhi`,
  `csLyapunovL_bounded`.

## Source correspondence

* `main.tex` (`arXiv:2311.13238v1`), Section 7 (`lines 851--1096`):
  - Definition 7.1: `csRunningMaxDiam`, `csMinPsi`, `csPhi`
    (defined in `Defs.lean`) and `csSpatialWeight`.
  - Remark 7.12 (`\eqref{infbou}`): `norm_sub_le_csRunningMaxDiam`, `csMinPsi_pos`,
    `csMinPsi_le_psi_norm_sub`.
  - Proposition 7.13 (`\label{L5cs}`, `\eqref{n-2cs}`):
    `cs_posAlignment_diam_contraction_subinterval`, `cs_good_vel_diam_contraction`.
  - Remark 7.14 (`lines 885--888`): `cs_integral_csPhi_mem_Ioo`,
    `cs_one_sub_integral_csPhi_mem_Ioo`.
  - Proof of Theorem 6.1 (`\eqref{maxcs}`, `\eqref{lia1}`--`\eqref{lia5}`):
    `csRunningMaxDiam_sub_le_integral`, `cs_spatialWeight_integral_le`, `csLyapunovD`,
    `csLyapunovL`, `csLyapunovL_good_bound`, `csLyapunovL_bad_bound`, `csLyapunovL_step_even`,
    `csLyapunovL_bounded`.

## Formalization Notes

None in the Lyapunov estimates of lines 851--1096 once the Cucker--Smale velocity-alignment system
`IsCSSolution` and repaired Proposition 7.9 (`cs_good_vel_inner_sub_decay`) are in place; Remark
7.14 (`cs_integral_csPhi_mem_Ioo`, `cs_one_sub_integral_csPhi_mem_Ioo`) explicitly records the
standing subinterval-length hypothesis $t_{2n+1} - t_{2n} \le T$ from `\eqref{boundbuoni}`.
-/

public section

namespace Papers.arxiv_2311_13238

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

/-! ### 1. Running Maximum Position Diameter and Running Minimum Weights -/

section RunningWeights

private lemma continuousOn_sSup_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (fun s ↦ sSup (f '' Set.Icc 0 s)) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  let B : ℝ := s₀ + 1
  have hfB : ContinuousOn f (Set.Icc 0 B) := hf.mono fun u hu ↦ hu.1
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hfB
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun s hs hdist ↦ ?_⟩
  have hs_le_B : s ≤ B := by
    have hlt : |s - s₀| < 1 := (Real.dist_eq s s₀ ▸ hdist).trans_le (min_le_right _ _)
    linarith [(abs_lt.mp hlt).2]
  have hs₀_le_B : s₀ ≤ B := by dsimp [B]; linarith
  have hstep : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ B → b - a < δ₁ →
      0 ≤ sSup (f '' Set.Icc 0 b) - sSup (f '' Set.Icc 0 a) ∧
        sSup (f '' Set.Icc 0 b) - sSup (f '' Set.Icc 0 a) ≤ ε / 2 := by
    intro a b ha hab hbB hba
    have hbdd_a : BddAbove (f '' Set.Icc 0 a) :=
      (isCompact_Icc.image_of_continuousOn (hf.mono fun u hu ↦ hu.1)).bddAbove
    have hbdd_b : BddAbove (f '' Set.Icc 0 b) :=
      (isCompact_Icc.image_of_continuousOn (hf.mono fun u hu ↦ hu.1)).bddAbove
    have hne_a : (f '' Set.Icc 0 a).Nonempty := ⟨f 0, 0, ⟨le_rfl, ha⟩, rfl⟩
    have hne_b : (f '' Set.Icc 0 b).Nonempty := ⟨f 0, 0, ⟨le_rfl, ha.trans hab⟩, rfl⟩
    have hmono : sSup (f '' Set.Icc 0 a) ≤ sSup (f '' Set.Icc 0 b) :=
      csSup_le_csSup hbdd_b hne_a (Set.image_mono (Set.Icc_subset_Icc_right hab))
    refine ⟨sub_nonneg.mpr hmono, sub_le_iff_le_add'.mpr (csSup_le hne_b ?_)⟩
    rintro _ ⟨u, hu, rfl⟩
    rcases le_or_gt u a with hua | hau
    · exact (le_csSup hbdd_a ⟨u, ⟨hu.1, hua⟩, rfl⟩).trans (by linarith)
    · have huB : u ∈ Set.Icc 0 B := ⟨hu.1, hu.2.trans hbB⟩
      have haB : a ∈ Set.Icc 0 B := ⟨ha, hab.trans hbB⟩
      have hdu : dist u a < δ₁ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hau)]
        exact (sub_le_sub_right hu.2 a).trans_lt hba
      have hfu : |f u - f a| < ε / 2 := by
        simpa [Real.dist_eq] using hδ₁_spec u huB a haB hdu
      have hfa : f a ≤ sSup (f '' Set.Icc 0 a) := le_csSup hbdd_a ⟨a, ⟨ha, le_rfl⟩, rfl⟩
      linarith [(abs_lt.mp hfu).2]
  have hlt_δ₁ : |s - s₀| < δ₁ := (Real.dist_eq s s₀ ▸ hdist).trans_le (min_le_left _ _)
  rw [Real.dist_eq]
  rcases le_total s₀ s with hle | hle
  · obtain ⟨h1, h2⟩ := hstep hs₀ hle hs_le_B (by linarith [abs_of_nonneg (sub_nonneg.mpr hle)])
    rw [abs_of_nonneg h1]
    linarith
  · obtain ⟨h1, h2⟩ := hstep hs hle hs₀_le_B (by linarith [abs_of_nonpos (sub_nonpos.mpr hle)])
    rw [abs_sub_comm, abs_of_nonneg h1]
    linarith

private lemma sInf_image_Icc_eq_neg_sSup {g : ℝ → ℝ} (hg : Continuous g) {r : ℝ} (hr : 0 ≤ r) :
    sInf (g '' Set.Icc 0 r) = -sSup ((fun u ↦ -g u) '' Set.Icc 0 r) := by
  have hne : (Set.Icc 0 r).Nonempty := ⟨0, le_rfl, hr⟩
  have hbdd_inf : BddBelow (g '' Set.Icc 0 r) := (isCompact_Icc.image hg).bddBelow
  have hbdd_sup : BddAbove ((fun u ↦ -g u) '' Set.Icc 0 r) :=
    (isCompact_Icc.image hg.neg).bddAbove
  refine le_antisymm ?_ ?_
  · rw [le_neg]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact neg_le_neg (csInf_le hbdd_inf ⟨u, hu, rfl⟩)
  · refine le_csInf (hne.image g) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact neg_le.mp (le_csSup hbdd_sup ⟨u, hu, rfl⟩)

private lemma continuousOn_sInf_Icc {g : ℝ → ℝ} (hg : Continuous g) :
    ContinuousOn (fun r ↦ sInf (g '' Set.Icc 0 r)) (Set.Ici 0) :=
  (continuousOn_sSup_Icc hg.neg.continuousOn).neg.congr fun _ hr ↦ sInf_image_Icc_eq_neg_sSup hg hr

private lemma sInf_psi_Icc_pos {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r) (hcont : Continuous ψ) {r : ℝ}
    (hr : 0 ≤ r) : 0 < sInf (ψ '' Set.Icc 0 r) := by
  have hne : (Set.Icc 0 r).Nonempty := ⟨0, le_rfl, hr⟩
  obtain ⟨u, -, hu⟩ := (isCompact_Icc.image hcont).sInf_mem (hne.image ψ)
  rw [← hu]
  exact hpos u

private lemma sInf_psi_Icc_le {ψ : ℝ → ℝ} (hcont : Continuous ψ) {r u : ℝ}
    (hu : u ∈ Set.Icc 0 r) : sInf (ψ '' Set.Icc 0 r) ≤ ψ u :=
  csInf_le (isCompact_Icc.image hcont).bddBelow ⟨u, hu, rfl⟩

private lemma antitoneOn_sInf_psi_Icc {ψ : ℝ → ℝ} (hcont : Continuous ψ) :
    AntitoneOn (fun r ↦ sInf (ψ '' Set.Icc 0 r)) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ _ hr₁₂
  exact csInf_le_csInf (isCompact_Icc.image hcont).bddBelow ⟨ψ 0, 0, ⟨le_rfl, hr₁⟩, rfl⟩
    (Set.image_mono (Set.Icc_subset_Icc_right hr₁₂))

variable {N d : ℕ}

/-- Nonnegativity of `csRunningMaxDiam x s` for every ensemble trajectory `x` and time `s`. -/
@[simp]
theorem csRunningMaxDiam_nonneg (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    0 ≤ csRunningMaxDiam x s := by
  rw [csRunningMaxDiam_def]
  rcases lt_or_ge s 0 with hs | hs
  · rw [Set.Icc_eq_empty (not_le.mpr hs), Set.image_empty, Real.sSup_empty]
  · by_cases hbdd : BddAbove (ensembleDiam x '' Set.Icc 0 s)
    · exact (ensembleDiam_nonneg x 0).trans (le_csSup hbdd ⟨0, ⟨le_rfl, hs⟩, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]

/-- At initial time `0`, `csRunningMaxDiam x 0 = ensembleDiam x 0`. -/
@[simp]
theorem csRunningMaxDiam_zero (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    csRunningMaxDiam x 0 = ensembleDiam x 0 := by
  rw [csRunningMaxDiam_def, Set.Icc_self, Set.image_singleton, csSup_singleton]

/-- For continuous trajectories `x` on `[0, ∞)` and `u ∈ [0, s]`,
`ensembleDiam x u ≤ csRunningMaxDiam x s`. -/
theorem ensembleDiam_le_csRunningMaxDiam {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) {u s : ℝ} (hu : u ∈ Set.Icc 0 s) :
    ensembleDiam x u ≤ csRunningMaxDiam x s := by
  rw [csRunningMaxDiam_def]
  have hbdd : BddAbove (ensembleDiam x '' Set.Icc 0 s) :=
    (isCompact_Icc.image_of_continuousOn
      ((continuousOn_ensembleDiam hx).mono fun r hr ↦ hr.1)).bddAbove
  exact le_csSup hbdd ⟨u, hu, rfl⟩

/-- Pointwise pairwise position distance bound `‖x i s - x j s‖ ≤ csRunningMaxDiam x s` for
`s ≥ 0`. -/
theorem norm_sub_le_csRunningMaxDiam {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) {s : ℝ} (hs : 0 ≤ s) (i j : Fin N) :
    ‖x i s - x j s‖ ≤ csRunningMaxDiam x s :=
  (norm_sub_le_ensembleDiam x i j s).trans (ensembleDiam_le_csRunningMaxDiam hx ⟨hs, le_rfl⟩)

/-- Monotonicity of `csRunningMaxDiam x` on `[0, ∞)` for continuous trajectories `x`. -/
theorem csRunningMaxDiam_mono {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) :
    MonotoneOn (csRunningMaxDiam x) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ _ hs₁₂
  rw [csRunningMaxDiam_def, csRunningMaxDiam_def]
  have hbdd : BddAbove (ensembleDiam x '' Set.Icc 0 s₂) :=
    (isCompact_Icc.image_of_continuousOn
      ((continuousOn_ensembleDiam hx).mono fun r hr ↦ hr.1)).bddAbove
  exact csSup_le_csSup hbdd ⟨ensembleDiam x 0, 0, ⟨le_rfl, hs₁⟩, rfl⟩
    (Set.image_mono (Set.Icc_subset_Icc_right hs₁₂))

/-- Continuity of `csRunningMaxDiam x` on `[0, ∞)` for continuous trajectories `x`. -/
theorem continuousOn_csRunningMaxDiam {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) :
    ContinuousOn (csRunningMaxDiam x) (Set.Ici 0) :=
  (continuousOn_sSup_Icc (continuousOn_ensembleDiam hx)).congr fun s _ ↦ csRunningMaxDiam_def x s

/-- Integral increment bound for the running maximum position diameter along any Cucker--Smale
solution: for `0 ≤ s₁ ≤ s₂`,
`csRunningMaxDiam x s₂ - csRunningMaxDiam x s₁ ≤ ∫ τ in s₁..s₂, ensembleDiam v τ`. -/
theorem csRunningMaxDiam_sub_le_integral {t : ℕ → ℝ} {ψ : ℝ → ℝ}
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsCSSolution t ψ x₀ v₀ x v) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    csRunningMaxDiam x s₂ - csRunningMaxDiam x s₁ ≤ ∫ τ in s₁..s₂, ensembleDiam v τ := by
  have hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) := fun i ↦ (isCSSolution_iff.mp hsol i).1
  have hv : ∀ i : Fin N, ContinuousOn (v i) (Set.Ici 0) := fun i ↦ (isCSSolution_iff.mp hsol i).2.1
  have hdv_cont : ContinuousOn (ensembleDiam v) (Set.Ici 0) := continuousOn_ensembleDiam hv
  have hs₂ : 0 ≤ s₂ := hs₁.trans hs₁₂
  have hint_nonneg : 0 ≤ ∫ τ in s₁..s₂, ensembleDiam v τ :=
    intervalIntegral.integral_nonneg hs₁₂ fun τ _ ↦ ensembleDiam_nonneg v τ
  rw [sub_le_iff_le_add', csRunningMaxDiam_def]
  refine csSup_le ⟨ensembleDiam x 0, 0, ⟨le_rfl, hs₂⟩, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  rcases le_or_gt u s₁ with hus₁ | hs₁u
  · exact (ensembleDiam_le_csRunningMaxDiam hx ⟨hu.1, hus₁⟩).trans (by linarith)
  · refine (ensembleDiam_le_iff (add_nonneg (csRunningMaxDiam_nonneg x s₁) hint_nonneg)).mpr
      fun i j ↦ ?_
    have hsub_u : Set.uIcc s₁ u ⊆ Set.Ici 0 := by
      rw [Set.uIcc_of_le hs₁u.le]
      exact fun τ hτ ↦ hs₁.trans hτ.1
    have hsub_u2 : Set.uIcc u s₂ ⊆ Set.Ici 0 := by
      rw [Set.uIcc_of_le hu.2]
      exact fun τ hτ ↦ hu.1.trans hτ.1
    have hg_cont : ContinuousOn (fun τ ↦ x i τ - x j τ) (Set.uIcc s₁ u) :=
      ((hx i).sub (hx j)).mono hsub_u
    have hg'_cont : ContinuousOn (fun τ ↦ v i τ - v j τ) (Set.uIcc s₁ u) :=
      ((hv i).sub (hv j)).mono hsub_u
    have hftc : ∫ τ in s₁..u, (v i τ - v j τ) = (x i u - x j u) - (x i s₁ - x j s₁) := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hg_cont (fun τ hτ ↦ ?_)
        hg'_cont.intervalIntegrable
      rw [min_eq_left hs₁u.le, max_eq_right hs₁u.le] at hτ
      have hτ_pos : 0 < τ := hs₁.trans_lt hτ.1
      exact (((isCSSolution_iff.mp hsol i).2.2.2.2.1 τ hτ_pos).sub
        ((isCSSolution_iff.mp hsol j).2.2.2.2.1 τ hτ_pos)).hasDerivWithinAt
    have hxu : x i u - x j u = (x i s₁ - x j s₁) + ∫ τ in s₁..u, (v i τ - v j τ) := by
      rw [hftc]; abel
    have hnorm_int : ‖∫ τ in s₁..u, (v i τ - v j τ)‖ ≤ ∫ τ in s₁..u, ensembleDiam v τ := by
      refine (intervalIntegral.norm_integral_le_integral_norm hs₁u.le).trans ?_
      exact intervalIntegral.integral_mono_on hs₁u.le hg'_cont.norm.intervalIntegrable
        (hdv_cont.mono hsub_u).intervalIntegrable fun τ _ ↦ norm_sub_le_ensembleDiam v i j τ
    have hint_split : (∫ τ in s₁..u, ensembleDiam v τ) + ∫ τ in u..s₂, ensembleDiam v τ =
        ∫ τ in s₁..s₂, ensembleDiam v τ :=
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hdv_cont.mono hsub_u).intervalIntegrable (hdv_cont.mono hsub_u2).intervalIntegrable
    have hint_rest : 0 ≤ ∫ τ in u..s₂, ensembleDiam v τ :=
      intervalIntegral.integral_nonneg hu.2 fun τ _ ↦ ensembleDiam_nonneg v τ
    calc ‖x i u - x j u‖
      _ ≤ ‖x i s₁ - x j s₁‖ + ‖∫ τ in s₁..u, (v i τ - v j τ)‖ := by
        rw [hxu]; exact norm_add_le _ _
      _ ≤ csRunningMaxDiam x s₁ + ∫ τ in s₁..s₂, ensembleDiam v τ := by
        linarith [norm_sub_le_csRunningMaxDiam hx hs₁ i j]

/-- Strict positivity `0 < csMinPsi ψ x s` for any positive continuous influence function `ψ`. -/
theorem csMinPsi_pos {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r) (hcont : Continuous ψ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    0 < csMinPsi ψ x s := by
  rw [csMinPsi_def]
  exact sInf_psi_Icc_pos hpos hcont (csRunningMaxDiam_nonneg x s)

/-- Lower bound `csMinPsi ψ x s ≤ ψ ‖x i s - x j s‖` for continuous trajectories `x` on `[0, ∞)`
and `s ≥ 0`. -/
theorem csMinPsi_le_psi_norm_sub {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0))
    {s : ℝ} (hs : 0 ≤ s) (i j : Fin N) :
    csMinPsi ψ x s ≤ ψ ‖x i s - x j s‖ := by
  rw [csMinPsi_def]
  exact sInf_psi_Icc_le hcont ⟨norm_nonneg _, norm_sub_le_csRunningMaxDiam hx hs i j⟩

/-- Upper bound `csMinPsi ψ x s ≤ influenceSupNorm ψ` for a bounded continuous function `ψ`. -/
theorem csMinPsi_le_influenceSupNorm {ψ : ℝ → ℝ} (hbdd : Bornology.IsBounded (Set.range ψ))
    (hcont : Continuous ψ) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    csMinPsi ψ x s ≤ influenceSupNorm ψ := by
  rw [csMinPsi_def]
  exact (sInf_psi_Icc_le hcont ⟨le_rfl, csRunningMaxDiam_nonneg x s⟩).trans
    (le_influenceSupNorm hbdd 0)

/-- `csMinPsi ψ x` is nonincreasing on `[0, ∞)` when `ψ` is continuous and `x` is continuous on
`[0, ∞)`. -/
theorem antitoneOn_csMinPsi {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) :
    AntitoneOn (csMinPsi ψ x) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  rw [csMinPsi_def, csMinPsi_def]
  exact antitoneOn_sInf_psi_Icc hcont (csRunningMaxDiam_nonneg x s₁)
    (csRunningMaxDiam_nonneg x s₂) (csRunningMaxDiam_mono hx hs₁ hs₂ hs₁₂)

/-- Continuity of `csMinPsi ψ x` on `[0, ∞)` when `ψ` is continuous and `x` is continuous on
`[0, ∞)`. -/
theorem continuousOn_csMinPsi {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) :
    ContinuousOn (csMinPsi ψ x) (Set.Ici 0) := by
  have hcomp : ContinuousOn (fun s ↦ sInf (ψ '' Set.Icc 0 (csRunningMaxDiam x s))) (Set.Ici 0) :=
    (continuousOn_sInf_Icc hcont).comp (continuousOn_csRunningMaxDiam hx)
      fun s _ ↦ csRunningMaxDiam_nonneg x s
  exact hcomp.congr fun s _ ↦ csMinPsi_def ψ x s

/-- Spatial Lyapunov integrand
$g(r) := \min\{e^{-K T} \inf_{\sigma \in [0, r]} \psi(\sigma),\; e^{-K T} / T\}$ associated to step
cap `T` and supremum bound `K`. -/
noncomputable def csSpatialWeight (K T : ℝ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  min (Real.exp (-K * T) * sInf (ψ '' Set.Icc 0 r)) (Real.exp (-K * T) / T)

/-- Defining equality for `csSpatialWeight`. -/
theorem csSpatialWeight_def (K T : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    csSpatialWeight K T ψ r =
      min (Real.exp (-K * T) * sInf (ψ '' Set.Icc 0 r)) (Real.exp (-K * T) / T) := by
  rfl

/-- Evaluating `csSpatialWeight K T ψ` at `csRunningMaxDiam x s` recovers `csPhi K T ψ x s`. -/
@[simp]
theorem csSpatialWeight_csRunningMaxDiam (K T : ℝ) (ψ : ℝ → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    csSpatialWeight K T ψ (csRunningMaxDiam x s) = csPhi K T ψ x s := by
  rw [csSpatialWeight_def, csPhi_def, csMinPsi_def]

/-- Strict positivity of `csSpatialWeight K T ψ r` for `T > 0`, `r ≥ 0`, and positive continuous
`ψ`. -/
theorem csSpatialWeight_pos {K T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hcont : Continuous ψ) {r : ℝ} (hr : 0 ≤ r) :
    0 < csSpatialWeight K T ψ r := by
  rw [csSpatialWeight_def]
  exact lt_min (mul_pos (Real.exp_pos _) (sInf_psi_Icc_pos hpos hcont hr))
    (div_pos (Real.exp_pos _) hT)

/-- `csSpatialWeight K T ψ` is nonincreasing on `[0, ∞)` for continuous `ψ`. -/
theorem antitoneOn_csSpatialWeight (K T : ℝ) {ψ : ℝ → ℝ} (hcont : Continuous ψ) :
    AntitoneOn (csSpatialWeight K T ψ) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rw [csSpatialWeight_def, csSpatialWeight_def]
  exact min_le_min_right _ (mul_le_mul_of_nonneg_left
    (antitoneOn_sInf_psi_Icc hcont hr₁ hr₂ hr₁₂) (Real.exp_nonneg _))

/-- Continuity of `csSpatialWeight K T ψ` on `[0, ∞)` for continuous `ψ`. -/
theorem continuousOn_csSpatialWeight (K T : ℝ) {ψ : ℝ → ℝ} (hcont : Continuous ψ) :
    ContinuousOn (csSpatialWeight K T ψ) (Set.Ici 0) :=
  ((continuousOn_const.mul (continuousOn_sInf_Icc hcont)).inf continuousOn_const).congr
    fun _ _ ↦ rfl

/-- Interval integrability of `csSpatialWeight K T ψ` between any two nonnegative endpoints
`a, b ≥ 0`. -/
theorem intervalIntegrable_csSpatialWeight (K T : ℝ) {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (csSpatialWeight K T ψ) volume a b := by
  refine ((continuousOn_csSpatialWeight K T hcont).mono ?_).intervalIntegrable
  intro r hr
  exact (le_min ha hb).trans hr.1

/-- Strict positivity of `csPhi K T ψ x s` for `T > 0` and positive continuous `ψ`. -/
theorem csPhi_pos {K T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r) (hcont : Continuous ψ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    0 < csPhi K T ψ x s := by
  rw [← csSpatialWeight_csRunningMaxDiam]
  exact csSpatialWeight_pos hT hpos hcont (csRunningMaxDiam_nonneg x s)

/-- `csPhi K T ψ x` is nonincreasing on `[0, ∞)` when `ψ` is continuous and `x` is continuous on
`[0, ∞)`. -/
theorem antitoneOn_csPhi (K T : ℝ) {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) :
    AntitoneOn (csPhi K T ψ x) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  rw [← csSpatialWeight_csRunningMaxDiam, ← csSpatialWeight_csRunningMaxDiam]
  exact antitoneOn_csSpatialWeight K T hcont (csRunningMaxDiam_nonneg x s₁)
    (csRunningMaxDiam_nonneg x s₂) (csRunningMaxDiam_mono hx hs₁ hs₂ hs₁₂)

/-- Continuity of `csPhi K T ψ x` on `[0, ∞)` when `ψ` is continuous and `x` is continuous on
`[0, ∞)`. -/
theorem continuousOn_csPhi (K T : ℝ) {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) :
    ContinuousOn (csPhi K T ψ x) (Set.Ici 0) :=
  ((continuousOn_csSpatialWeight K T hcont).comp (continuousOn_csRunningMaxDiam hx)
    fun s _ ↦ csRunningMaxDiam_nonneg x s).congr
    fun s _ ↦ (csSpatialWeight_csRunningMaxDiam K T ψ x s).symm

/-- Interval integrability of `csPhi K T ψ x` between any two nonnegative endpoints `a, b ≥ 0`. -/
theorem intervalIntegrable_csPhi (K T : ℝ) {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (csPhi K T ψ x) volume a b := by
  refine ((continuousOn_csPhi K T hcont hx).mono ?_).intervalIntegrable
  intro u hu
  exact (le_min ha hb).trans hu.1

end RunningWeights

/-! ### 2. Subinterval and Attractive-Step Velocity Diameter Contraction -/

section Contraction

variable {N d : ℕ}

/-- On any nontrivial subinterval `[a, b]` with `0 ≤ a < b` and `b - a ≤ T` (for `K > 0`), the
integral of `csPhi K T ψ x` lies strictly in `(0, 1)`. -/
theorem cs_integral_csPhi_subinterval_mem_Ioo {K T a b : ℝ} (hK : 0 < K) {ψ : ℝ → ℝ}
    (hpos : ∀ r, 0 < ψ r) (hcont : Continuous ψ) {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) (ha : 0 ≤ a) (hab : a < b)
    (hbT : b - a ≤ T) :
    (∫ s in a..b, csPhi K T ψ x s) ∈ Set.Ioo 0 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hT : 0 < T := hba.trans_le hbT
  have hb : 0 ≤ b := ha.trans hab.le
  have hint : IntervalIntegrable (csPhi K T ψ x) volume a b :=
    intervalIntegrable_csPhi K T hcont hx ha hb
  constructor
  · have hlow : (b - a) * csPhi K T ψ x b ≤ ∫ s in a..b, csPhi K T ψ x s := by
      have hc : ∫ _s in a..b, csPhi K T ψ x b = (b - a) * csPhi K T ψ x b := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hab.le continuousOn_const.intervalIntegrable hint
        fun s hs ↦ antitoneOn_csPhi K T hcont hx (ha.trans hs.1) hb hs.2
    exact (mul_pos hba (csPhi_pos hT hpos hcont x b)).trans_le hlow
  · have hupp : ∫ s in a..b, csPhi K T ψ x s ≤ (b - a) * (Real.exp (-K * T) / T) := by
      have hc : ∫ _s in a..b, (Real.exp (-K * T) / T) = (b - a) * (Real.exp (-K * T) / T) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hab.le hint continuousOn_const.intervalIntegrable
        fun s _ ↦ by rw [csPhi_def]; exact min_le_right _ _
    have hmul : (b - a) * (Real.exp (-K * T) / T) ≤ Real.exp (-K * T) := by
      calc (b - a) * (Real.exp (-K * T) / T)
        _ ≤ T * (Real.exp (-K * T) / T) :=
          mul_le_mul_of_nonneg_right hbT (div_pos (Real.exp_pos _) hT).le
        _ = Real.exp (-K * T) := mul_div_cancel₀ _ hT.ne'
    have hexp_lt : Real.exp (-K * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    exact (hupp.trans hmul).trans_lt hexp_lt

/-- Subinterval velocity diameter contraction under positive alignment on `[a, b]` (`0 ≤ a ≤ b`,
`b - a ≤ T`, `T > 0`):
`ensembleDiam v b ≤ (1 - ∫ s in a..b, csPhi (influenceSupNorm ψ) T ψ x s) * ensembleDiam v a`. -/
theorem cs_posAlignment_diam_contraction_subinterval (hN : 2 ≤ N) {ψ : ℝ → ℝ}
    (hpos : ∀ r, 0 < ψ r) (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ)
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0))
    {T a b : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b - a ≤ T)
    (hy : IsPosAlignmentOn (fun i j s ↦ ψ ‖x i s - x j s‖) v a b) :
    ensembleDiam v b ≤
      (1 - ∫ s in a..b, csPhi (influenceSupNorm ψ) T ψ x s) * ensembleDiam v a := by
  let K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hpos hbdd
  have hb : 0 ≤ b := ha.trans hab
  have hψ_cont : ContinuousOn (csMinPsi ψ x) (Set.Icc a b) :=
    (continuousOn_csMinPsi hcont hx).mono fun s hs ↦ ha.trans hs.1
  have hvar := posAlignment_diam_contraction_var hN hab hK hy hψ_cont fun i j s hs ↦
    ⟨(csMinPsi_pos hpos hcont x s).le,
      csMinPsi_le_psi_norm_sub hcont hx (ha.trans hs.1.le) i j, le_influenceSupNorm hbdd _⟩
  simp only [configDiam_apply_eq] at hvar
  refine hvar.trans (mul_le_mul_of_nonneg_right (max_le ?_ ?_) (ensembleDiam_nonneg v a))
  · refine sub_le_sub_left ?_ 1
    have hint : IntervalIntegrable (csPhi K T ψ x) volume a b :=
      intervalIntegrable_csPhi K T hcont hx ha hb
    have hupp : ∫ s in a..b, csPhi K T ψ x s ≤ (b - a) * (Real.exp (-K * T) / T) := by
      have hc : ∫ _s in a..b, (Real.exp (-K * T) / T) = (b - a) * (Real.exp (-K * T) / T) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hab hint continuousOn_const.intervalIntegrable
        fun s _ ↦ by rw [csPhi_def]; exact min_le_right _ _
    have hmul : (b - a) * (Real.exp (-K * T) / T) ≤ Real.exp (-K * T) := by
      calc (b - a) * (Real.exp (-K * T) / T)
        _ ≤ T * (Real.exp (-K * T) / T) :=
          mul_le_mul_of_nonneg_right hbT (div_pos (Real.exp_pos _) hT).le
        _ = Real.exp (-K * T) := mul_div_cancel₀ _ hT.ne'
    exact (hupp.trans hmul).trans (Real.exp_le_exp.mpr (by nlinarith))
  · refine sub_le_sub_left ?_ 1
    have hint1 : IntervalIntegrable (csPhi K T ψ x) volume a b :=
      intervalIntegrable_csPhi K T hcont hx ha hb
    have hint2 : IntervalIntegrable (fun s ↦ csMinPsi ψ x s * Real.exp (-K * (b - s)))
        volume a b :=
      (hψ_cont.mul
        (by fun_prop : Continuous fun s ↦ Real.exp (-K * (b - s))).continuousOn
        ).intervalIntegrable_of_Icc hab
    refine intervalIntegral.integral_mono_on hab hint1 hint2 fun s hs ↦ ?_
    have hexp_le : Real.exp (-K * T) ≤ Real.exp (-K * (b - s)) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2])
    calc csPhi K T ψ x s
      _ ≤ Real.exp (-K * T) * csMinPsi ψ x s := by rw [csPhi_def]; exact min_le_left _ _
      _ ≤ Real.exp (-K * (b - s)) * csMinPsi ψ x s :=
        mul_le_mul_of_nonneg_right hexp_le (csMinPsi_pos hpos hcont x s).le
      _ = csMinPsi ψ x s * Real.exp (-K * (b - s)) := mul_comm _ _

/-- Along any Cucker--Smale solution on an attractive interval `[t (2 * n), t (2 * n + 1)]` of
length `≤ T`, the velocity diameter contracts by at most
`1 - ∫ s in t (2 * n)..t (2 * n + 1), csPhi (influenceSupNorm ψ) T ψ x s`. -/
theorem cs_good_vel_diam_contraction (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ) {t : ℕ → ℝ}
    (ht : IsSwitchingSeq t) {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsCSSolution t ψ x₀ v₀ x v) {T : ℝ}
    {n : ℕ} (hlen : t (2 * n + 1) - t (2 * n) ≤ T) :
    ensembleDiam v (t (2 * n + 1)) ≤
      (1 - ∫ s in t (2 * n)..t (2 * n + 1), csPhi (influenceSupNorm ψ) T ψ x s) *
        ensembleDiam v (t (2 * n)) :=
  cs_posAlignment_diam_contraction_subinterval hN hpos hbdd hcont
    (fun i ↦ (isCSSolution_iff.mp hsol i).1) ((ht.good_pos n).trans_le hlen) (ht.nonneg (2 * n))
    (ht.strictMono (by omega)).le hlen (cs_posAlignment_good ht hsol n)

/-- When `t (2 * n + 1) - t (2 * n) ≤ T`, the damping integral
`∫ s in t (2 * n)..t (2 * n + 1), csPhi (influenceSupNorm ψ) T ψ x s` belongs to `(0, 1)`. -/
theorem cs_integral_csPhi_mem_Ioo {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ) {t : ℕ → ℝ}
    (ht : IsSwitchingSeq t) {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) {T : ℝ} {n : ℕ}
    (hlen : t (2 * n + 1) - t (2 * n) ≤ T) :
    (∫ s in t (2 * n)..t (2 * n + 1), csPhi (influenceSupNorm ψ) T ψ x s) ∈ Set.Ioo 0 1 :=
  cs_integral_csPhi_subinterval_mem_Ioo (influenceSupNorm_pos hpos hbdd) hpos hcont hx
    (ht.nonneg (2 * n)) (ht.strictMono (by omega)) hlen

/-- When `t (2 * n + 1) - t (2 * n) ≤ T`, the attractive-step contraction factor
`1 - ∫ s in t (2 * n)..t (2 * n + 1), csPhi (influenceSupNorm ψ) T ψ x s` belongs to `(0, 1)`. -/
theorem cs_one_sub_integral_csPhi_mem_Ioo {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ) {t : ℕ → ℝ}
    (ht : IsSwitchingSeq t) {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) {T : ℝ} {n : ℕ}
    (hlen : t (2 * n + 1) - t (2 * n) ≤ T) :
    (1 - ∫ s in t (2 * n)..t (2 * n + 1), csPhi (influenceSupNorm ψ) T ψ x s) ∈ Set.Ioo 0 1 := by
  obtain ⟨h0, h1⟩ := cs_integral_csPhi_mem_Ioo hpos hbdd hcont ht hx hlen
  exact ⟨by linarith, by linarith⟩

end Contraction

/-! ### 3. Spatial Dissipation Inequality and Piecewise Lyapunov Functionals -/

section Lyapunov

variable {N d : ℕ}

/-- Elementary change-of-variables dissipation bound along any Cucker--Smale solution: on any
interval `[a, b]` (`0 ≤ a ≤ b`) where `ensembleDiam v s ≤ D` (`0 ≤ D`),
`∫ r in csRunningMaxDiam x a..csRunningMaxDiam x b, csSpatialWeight K T ψ r ≤
D * ∫ s in a..b, csPhi K T ψ x s`. -/
theorem cs_spatialWeight_integral_le {t : ℕ → ℝ} {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hcont : Continuous ψ) {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsCSSolution t ψ x₀ v₀ x v)
    (K : ℝ) {T a b D : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hab : a ≤ b) (hD : 0 ≤ D)
    (hvD : ∀ s ∈ Set.Icc a b, ensembleDiam v s ≤ D) :
    ∫ r in csRunningMaxDiam x a..csRunningMaxDiam x b, csSpatialWeight K T ψ r ≤
      D * ∫ s in a..b, csPhi K T ψ x s := by
  have hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) := fun i ↦ (isCSSolution_iff.mp hsol i).1
  have hv : ∀ i : Fin N, ContinuousOn (v i) (Set.Ici 0) := fun i ↦ (isCSSolution_iff.mp hsol i).2.1
  have hdv_cont : ContinuousOn (ensembleDiam v) (Set.Ici 0) := continuousOn_ensembleDiam hv
  have hg_int : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ →
      IntervalIntegrable (csSpatialWeight K T ψ) volume r₁ r₂ := fun r₁ r₂ hr₁ hr₂ ↦
    intervalIntegrable_csSpatialWeight K T hcont hr₁ hr₂
  have hϕ_int : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → 0 ≤ s₂ →
      IntervalIntegrable (csPhi K T ψ x) volume s₁ s₂ := fun s₁ s₂ hs₁ hs₂ ↦
    intervalIntegrable_csPhi K T hcont hx hs₁ hs₂
  have hgrid_bound : ∀ m : ℕ,
      ∫ r in csRunningMaxDiam x a..csRunningMaxDiam x b, csSpatialWeight K T ψ r ≤
        (D * ∫ s in a..b, csPhi K T ψ x s) +
          (D * csPhi K T ψ x a * (b - a)) / ((m : ℝ) + 1) := by
    intro m
    let h : ℝ := (b - a) / ((m : ℝ) + 1)
    have hm_pos : 0 < (m : ℝ) + 1 := by positivity
    have hh_nonneg : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) hm_pos.le
    let ξ : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
    have hξ0 : ξ 0 = a := by simp [ξ]
    have hξm : ξ (m + 1) = b := by
      dsimp [ξ, h]
      push_cast
      rw [mul_div_cancel₀ _ hm_pos.ne']
      ring
    have hξ_step : ∀ k : ℕ, ξ (k + 1) - ξ k = h := fun k ↦ by dsimp [ξ]; push_cast; ring
    have hξ_le : ∀ k : ℕ, ξ k ≤ ξ (k + 1) := fun k ↦ by linarith [hξ_step k]
    have hξ_nonneg : ∀ k : ℕ, 0 ≤ ξ k := fun k ↦ by
      dsimp [ξ]; exact add_nonneg ha (mul_nonneg (Nat.cast_nonneg k) hh_nonneg)
    have hξ_le_b : ∀ k ≤ m + 1, ξ k ≤ b := by
      intro k hk
      rw [← hξm]
      dsimp [ξ]
      have hcast : (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk
      exact add_le_add_right (mul_le_mul_of_nonneg_right hcast hh_nonneg) a
    have htel_g : ∀ k : ℕ,
        ∫ r in csRunningMaxDiam x (ξ 0)..csRunningMaxDiam x (ξ k), csSpatialWeight K T ψ r =
          ∑ j ∈ Finset.range k,
            ∫ r in csRunningMaxDiam x (ξ j)..csRunningMaxDiam x (ξ (j + 1)),
              csSpatialWeight K T ψ r := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hg_int _ _ (csRunningMaxDiam_nonneg x _) (csRunningMaxDiam_nonneg x _))
          (hg_int _ _ (csRunningMaxDiam_nonneg x _) (csRunningMaxDiam_nonneg x _))).symm
    have htel_ϕ : ∀ k : ℕ,
        ∑ j ∈ Finset.range k, ∫ s in ξ j..ξ (j + 1), csPhi K T ψ x s =
          ∫ s in ξ 0..ξ k, csPhi K T ψ x s := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hϕ_int _ _ (hξ_nonneg 0) (hξ_nonneg k))
          (hϕ_int _ _ (hξ_nonneg k) (hξ_nonneg (k + 1)))
    have hpiece : ∀ j < m + 1,
        ∫ r in csRunningMaxDiam x (ξ j)..csRunningMaxDiam x (ξ (j + 1)), csSpatialWeight K T ψ r ≤
          D * (h * csPhi K T ψ x (ξ j)) := by
      intro j hj
      have hM_le : csRunningMaxDiam x (ξ j) ≤ csRunningMaxDiam x (ξ (j + 1)) :=
        csRunningMaxDiam_mono hx (hξ_nonneg j) (hξ_nonneg (j + 1)) (hξ_le j)
      have hM_inc : csRunningMaxDiam x (ξ (j + 1)) - csRunningMaxDiam x (ξ j) ≤ h * D := by
        refine (csRunningMaxDiam_sub_le_integral hsol (hξ_nonneg j) (hξ_le j)).trans ?_
        have hsub : Set.uIcc (ξ j) (ξ (j + 1)) ⊆ Set.Ici 0 := by
          rw [Set.uIcc_of_le (hξ_le j)]
          exact fun τ hτ ↦ (hξ_nonneg j).trans hτ.1
        have hc : ∫ _τ in ξ j..ξ (j + 1), D = h * D := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hξ_step j]
        rw [← hc]
        refine intervalIntegral.integral_mono_on (hξ_le j) (hdv_cont.mono hsub).intervalIntegrable
          continuousOn_const.intervalIntegrable fun τ hτ ↦ hvD τ ⟨?_, ?_⟩
        · exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh_nonneg)).trans hτ.1
        · exact hτ.2.trans (hξ_le_b (j + 1) hj)
      have hg_step :
          ∫ r in csRunningMaxDiam x (ξ j)..csRunningMaxDiam x (ξ (j + 1)), csSpatialWeight K T ψ r ≤
            (csRunningMaxDiam x (ξ (j + 1)) - csRunningMaxDiam x (ξ j)) * csPhi K T ψ x (ξ j) := by
        have hc : ∫ _r in csRunningMaxDiam x (ξ j)..csRunningMaxDiam x (ξ (j + 1)),
            csPhi K T ψ x (ξ j) =
            (csRunningMaxDiam x (ξ (j + 1)) - csRunningMaxDiam x (ξ j)) *
              csPhi K T ψ x (ξ j) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [← hc]
        refine intervalIntegral.integral_mono_on hM_le
          (hg_int _ _ (csRunningMaxDiam_nonneg x _) (csRunningMaxDiam_nonneg x _))
          continuousOn_const.intervalIntegrable fun r hr ↦ ?_
        rw [← csSpatialWeight_csRunningMaxDiam]
        exact antitoneOn_csSpatialWeight K T hcont (csRunningMaxDiam_nonneg x (ξ j))
          ((csRunningMaxDiam_nonneg x (ξ j)).trans hr.1) hr.1
      have hϕ_pos : 0 ≤ csPhi K T ψ x (ξ j) := (csPhi_pos hT hpos hcont x (ξ j)).le
      exact hg_step.trans ((mul_le_mul_of_nonneg_right hM_inc hϕ_pos).trans_eq (by ring))
    have hsum_ϕ : ∑ j ∈ Finset.range m, h * csPhi K T ψ x (ξ (j + 1)) ≤
        ∫ s in a..b, csPhi K T ψ x s := by
      have hle1 : ∑ j ∈ Finset.range m, h * csPhi K T ψ x (ξ (j + 1)) ≤
          ∑ j ∈ Finset.range m, ∫ s in ξ j..ξ (j + 1), csPhi K T ψ x s := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hc : ∫ _s in ξ j..ξ (j + 1), csPhi K T ψ x (ξ (j + 1)) =
            h * csPhi K T ψ x (ξ (j + 1)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hξ_step j]
        rw [← hc]
        exact intervalIntegral.integral_mono_on (hξ_le j) continuousOn_const.intervalIntegrable
          (hϕ_int _ _ (hξ_nonneg j) (hξ_nonneg (j + 1))) fun s hs ↦
            antitoneOn_csPhi K T hcont hx ((hξ_nonneg j).trans hs.1) (hξ_nonneg (j + 1)) hs.2
      rw [htel_ϕ m, hξ0] at hle1
      have hsplit : (∫ s in a..ξ m, csPhi K T ψ x s) + ∫ s in ξ m..b, csPhi K T ψ x s =
          ∫ s in a..b, csPhi K T ψ x s :=
        intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hϕ_int _ _ ha (hξ_nonneg m)) (hϕ_int _ _ (hξ_nonneg m) (ha.trans hab))
      have hrest : 0 ≤ ∫ s in ξ m..b, csPhi K T ψ x s :=
        intervalIntegral.integral_nonneg (hξ_le_b m (Nat.le_succ m))
          fun s _ ↦ (csPhi_pos hT hpos hcont x s).le
      linarith
    have hsum_all :
        ∫ r in csRunningMaxDiam x a..csRunningMaxDiam x b, csSpatialWeight K T ψ r ≤
          ∑ j ∈ Finset.range (m + 1), D * (h * csPhi K T ψ x (ξ j)) := by
      rw [← hξ0, ← hξm, htel_g (m + 1)]
      exact Finset.sum_le_sum fun j hj ↦ hpiece j (Finset.mem_range.mp hj)
    rw [← Finset.mul_sum, Finset.sum_range_succ', hξ0, mul_add] at hsum_all
    have hmul_D := mul_le_mul_of_nonneg_left
      (add_le_add_left hsum_ϕ (h * csPhi K T ψ x a)) hD
    have herr : D * (h * csPhi K T ψ x a) = (D * csPhi K T ψ x a * (b - a)) / ((m : ℝ) + 1) := by
      dsimp [h]; ring
    rw [herr] at hsum_all
    rw [mul_add, mul_add, herr] at hmul_D
    exact hsum_all.trans hmul_D
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let C : ℝ := D * csPhi K T ψ x a * (b - a)
  obtain ⟨m, hm⟩ := exists_nat_gt (C / ε)
  have hm_pos : 0 < (m : ℝ) + 1 := by positivity
  have hdiv_le : C / ((m : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    have h1 : C < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
    linarith
  exact (hgrid_bound m).trans (add_le_add_right hdiv_le _)

private lemma exists_mem_Ioc_step {t : ℕ → ℝ} (ht : IsSwitchingSeq t) {s : ℝ} (hs : 0 < s) :
    ∃ m : ℕ, s ∈ Set.Ioc (t m) (t (m + 1)) := by
  classical
  have hex : ∃ k : ℕ, s ≤ t k := (Filter.tendsto_atTop.mp ht.tendsto_atTop s).exists
  let k := Nat.find hex
  have hk_le : s ≤ t k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    refine Nat.pos_of_ne_zero fun hk0 ↦ ?_
    rw [hk0, ht.zero] at hk_le
    linarith
  refine ⟨k - 1, not_le.mp (Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos)), ?_⟩
  simpa [Nat.sub_add_cancel hk_pos] using hk_le

/-- Piecewise-continuous velocity-diameter majorant $\mathcal{D}(s)$: equal to `ensembleDiam v 0`
for `s ≤ 0` (in particular at `s = 0`), to
`(1 - ∫ u in t (2 * n)..s, csPhi K T ψ x u) * ensembleDiam v (t (2 * n))` on
`(t (2 * n), t (2 * n + 1)]`, and to
`(1 - ∫ u in t (2 * n + 1)..s, csPhi K T ψ x u) * ensembleDiam v (t (2 * n + 2))` on
`(t (2 * n + 1), t (2 * n + 2)]`. -/
noncomputable def csLyapunovD (K T : ℝ) (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ := by
  classical
  exact if h : 0 < s ∧ ∃ k : ℕ, s ≤ t k then
    let k := Nat.find h.2
    if k = 0 then ensembleDiam v 0
    else
      let m := k - 1
      (1 - ∫ u in t m..s, csPhi K T ψ x u) * ensembleDiam v (t (2 * ((m + 1) / 2)))
  else ensembleDiam v 0

/-- Defining equality for `csLyapunovD`. -/
theorem csLyapunovD_def (K T : ℝ) (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    csLyapunovD K T t ψ x v s =
      by
        classical
        exact if h : 0 < s ∧ ∃ k : ℕ, s ≤ t k then
          let k := Nat.find h.2
          if k = 0 then ensembleDiam v 0
          else
            let m := k - 1
            (1 - ∫ u in t m..s, csPhi K T ψ x u) * ensembleDiam v (t (2 * ((m + 1) / 2)))
        else ensembleDiam v 0 := by
  rfl

/-- At `s = 0`, `csLyapunovD K T t ψ x v 0 = ensembleDiam v 0`. -/
@[simp]
theorem csLyapunovD_zero (K T : ℝ) (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    csLyapunovD K T t ψ x v 0 = ensembleDiam v 0 := by
  rw [csLyapunovD_def]
  classical
  simp

private lemma csLyapunovD_of_mem_Ioc {t : ℕ → ℝ} (ht : IsSwitchingSeq t) (K T : ℝ) (ψ : ℝ → ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {m : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ioc (t m) (t (m + 1))) :
    csLyapunovD K T t ψ x v s =
      (1 - ∫ u in t m..s, csPhi K T ψ x u) * ensembleDiam v (t (2 * ((m + 1) / 2))) := by
  have hs_pos : 0 < s := (ht.nonneg m).trans_lt hs.1
  have hex : ∃ k : ℕ, s ≤ t k := ⟨m + 1, hs.2⟩
  have hcond : 0 < s ∧ ∃ k : ℕ, s ≤ t k := ⟨hs_pos, hex⟩
  have hfind : ∀ (h' : ∃ k : ℕ, s ≤ t k), Nat.find h' = m + 1 := fun h' ↦ by
    refine le_antisymm (Nat.find_min' h' hs.2) ?_
    by_contra hlt
    push Not at hlt
    have hle : t (Nat.find h') ≤ t m := ht.strictMono.monotone (Nat.le_of_lt_succ hlt)
    linarith [Nat.find_spec h', hs.1]
  rw [csLyapunovD_def]
  classical
  split_ifs
  simp [hfind]

/-- Formula for `csLyapunovD` on each left-open attractive step `(t (2 * n), t (2 * n + 1)]`. -/
theorem csLyapunovD_of_mem_good {t : ℕ → ℝ} (ht : IsSwitchingSeq t) (K T : ℝ) (ψ : ℝ → ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ioc (t (2 * n)) (t (2 * n + 1))) :
    csLyapunovD K T t ψ x v s =
      (1 - ∫ u in t (2 * n)..s, csPhi K T ψ x u) * ensembleDiam v (t (2 * n)) := by
  have h := csLyapunovD_of_mem_Ioc ht K T ψ x v hs
  have hdiv : 2 * ((2 * n + 1) / 2) = 2 * n := by omega
  rwa [hdiv] at h

/-- Formula for `csLyapunovD` on each left-open repulsive step `(t (2 * n + 1), t (2 * n + 2)]`. -/
theorem csLyapunovD_of_mem_bad {t : ℕ → ℝ} (ht : IsSwitchingSeq t) (K T : ℝ) (ψ : ℝ → ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ioc (t (2 * n + 1)) (t (2 * n + 2))) :
    csLyapunovD K T t ψ x v s =
      (1 - ∫ u in t (2 * n + 1)..s, csPhi K T ψ x u) * ensembleDiam v (t (2 * n + 2)) := by
  have h := csLyapunovD_of_mem_Ioc ht K T ψ x v hs
  have hdiv : 2 * ((2 * n + 1 + 1) / 2) = 2 * n + 2 := by omega
  rwa [hdiv] at h

/-- Nonnegativity of `csLyapunovD` on `[0, ∞)` when every step satisfies `t (m + 1) - t m ≤ T` and
`K > 0`. -/
theorem csLyapunovD_nonneg {K T : ℝ} (hK : 0 < K) {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    (hstep : ∀ m : ℕ, t (m + 1) - t m ≤ T) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hcont : Continuous ψ) {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0))
    (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ csLyapunovD K T t ψ x v s := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [csLyapunovD_zero]; exact ensembleDiam_nonneg v 0
  · obtain ⟨m, hm⟩ := exists_mem_Ioc_step ht hs_pos
    rw [csLyapunovD_of_mem_Ioc ht K T ψ x v hm]
    have hI := cs_integral_csPhi_subinterval_mem_Ioo hK hpos hcont hx (ht.nonneg m) hm.1
      ((sub_le_sub_right hm.2 (t m)).trans (hstep m))
    exact mul_nonneg (by linarith [hI.2]) (ensembleDiam_nonneg v _)

/-- Piecewise-continuous Ha--Liu-type Lyapunov functional
$\mathcal{L}(s) := \mathcal{D}(s) + \int_0^{\max_{u \in [0, s]} d_X(u)} g(r)\,dr$. -/
noncomputable def csLyapunovL (K T : ℝ) (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  csLyapunovD K T t ψ x v s + ∫ r in (0 : ℝ)..csRunningMaxDiam x s, csSpatialWeight K T ψ r

/-- Defining equality for `csLyapunovL`. -/
theorem csLyapunovL_def (K T : ℝ) (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    csLyapunovL K T t ψ x v s =
      csLyapunovD K T t ψ x v s +
        ∫ r in (0 : ℝ)..csRunningMaxDiam x s, csSpatialWeight K T ψ r := by
  rfl

/-- Pointwise evaluation of `csLyapunovL`. -/
theorem csLyapunovL_apply (K T : ℝ) (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    csLyapunovL K T t ψ x v s =
      csLyapunovD K T t ψ x v s +
        ∫ r in (0 : ℝ)..csRunningMaxDiam x s, csSpatialWeight K T ψ r := by
  rfl

/-- Nonnegativity of `csLyapunovL` on `[0, ∞)` when every step `t (m + 1) - t m ≤ T` and `K > 0`. -/
theorem csLyapunovL_nonneg {K T : ℝ} (hK : 0 < K) {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    (hstep : ∀ m : ℕ, t (m + 1) - t m ≤ T) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hcont : Continuous ψ) {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0))
    (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ csLyapunovL K T t ψ x v s := by
  rw [csLyapunovL_def]
  have hT : 0 < T := (ht.good_pos 0).trans_le (hstep 0)
  have hint : 0 ≤ ∫ r in (0 : ℝ)..csRunningMaxDiam x s, csSpatialWeight K T ψ r :=
    intervalIntegral.integral_nonneg (csRunningMaxDiam_nonneg x s)
      fun r hr ↦ (csSpatialWeight_pos hT hpos hcont hr.1).le
  exact add_nonneg (csLyapunovD_nonneg hK ht hstep hpos hcont hx v hs) hint

/-- `csLyapunovL` is nonincreasing on each left-open attractive step
`(t (2 * n), t (2 * n + 1)]`. -/
theorem csLyapunovL_antitone_good (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ) {t : ℕ → ℝ}
    (ht : IsSwitchingSeq t) {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsCSSolution t ψ x₀ v₀ x v)
    (K : ℝ) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    AntitoneOn (csLyapunovL K T t ψ x v) (Set.Ioc (t (2 * n)) (t (2 * n + 1))) := by
  have hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) := fun i ↦ (isCSSolution_iff.mp hsol i).1
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  have hs₁_nn : 0 ≤ s₁ := (ht.nonneg (2 * n)).trans hs₁.1.le
  have hs₂_nn : 0 ≤ s₂ := hs₁_nn.trans hs₁₂
  rw [csLyapunovL_def, csLyapunovL_def, csLyapunovD_of_mem_good ht K T ψ x v hs₁,
    csLyapunovD_of_mem_good ht K T ψ x v hs₂]
  have hϕ_split : (∫ u in t (2 * n)..s₁, csPhi K T ψ x u) + ∫ u in s₁..s₂, csPhi K T ψ x u =
      ∫ u in t (2 * n)..s₂, csPhi K T ψ x u :=
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (intervalIntegrable_csPhi K T hcont hx (ht.nonneg (2 * n)) hs₁_nn)
      (intervalIntegrable_csPhi K T hcont hx hs₁_nn hs₂_nn)
  have hg_split : (∫ r in (0 : ℝ)..csRunningMaxDiam x s₁, csSpatialWeight K T ψ r) +
      ∫ r in csRunningMaxDiam x s₁..csRunningMaxDiam x s₂, csSpatialWeight K T ψ r =
      ∫ r in (0 : ℝ)..csRunningMaxDiam x s₂, csSpatialWeight K T ψ r :=
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (intervalIntegrable_csSpatialWeight K T hcont le_rfl (csRunningMaxDiam_nonneg x s₁))
      (intervalIntegrable_csSpatialWeight K T hcont (csRunningMaxDiam_nonneg x s₁)
        (csRunningMaxDiam_nonneg x s₂))
  have hdiss : ∫ r in csRunningMaxDiam x s₁..csRunningMaxDiam x s₂, csSpatialWeight K T ψ r ≤
      ensembleDiam v (t (2 * n)) * ∫ u in s₁..s₂, csPhi K T ψ x u := by
    refine cs_spatialWeight_integral_le hpos hcont hsol K hT hs₁_nn hs₁₂
      (ensembleDiam_nonneg v _) fun s hs ↦ ?_
    have hs_good : s ∈ Set.Icc (t (2 * n)) (t (2 * n + 1)) :=
      ⟨hs₁.1.le.trans hs.1, hs.2.trans hs₂.2⟩
    exact (ensembleDiam_le_iff (ensembleDiam_nonneg v _)).mpr fun i j ↦
      cs_good_vel_norm_sub_le_diam hN hpos hbdd ht hsol n hs_good hs_good i j
  rw [← hϕ_split, ← hg_split]
  linarith

/-- `csLyapunovL` is nonincreasing on each left-open repulsive step
`(t (2 * n + 1), t (2 * n + 2)]`. -/
theorem csLyapunovL_antitone_bad (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ) {t : ℕ → ℝ}
    (ht : IsSwitchingSeq t) {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsCSSolution t ψ x₀ v₀ x v)
    (K : ℝ) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    AntitoneOn (csLyapunovL K T t ψ x v) (Set.Ioc (t (2 * n + 1)) (t (2 * n + 2))) := by
  have hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) := fun i ↦ (isCSSolution_iff.mp hsol i).1
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  have hs₁_nn : 0 ≤ s₁ := (ht.nonneg (2 * n + 1)).trans hs₁.1.le
  have hs₂_nn : 0 ≤ s₂ := hs₁_nn.trans hs₁₂
  rw [csLyapunovL_def, csLyapunovL_def, csLyapunovD_of_mem_bad ht K T ψ x v hs₁,
    csLyapunovD_of_mem_bad ht K T ψ x v hs₂]
  have hϕ_split : (∫ u in t (2 * n + 1)..s₁, csPhi K T ψ x u) + ∫ u in s₁..s₂, csPhi K T ψ x u =
      ∫ u in t (2 * n + 1)..s₂, csPhi K T ψ x u :=
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (intervalIntegrable_csPhi K T hcont hx (ht.nonneg (2 * n + 1)) hs₁_nn)
      (intervalIntegrable_csPhi K T hcont hx hs₁_nn hs₂_nn)
  have hg_split : (∫ r in (0 : ℝ)..csRunningMaxDiam x s₁, csSpatialWeight K T ψ r) +
      ∫ r in csRunningMaxDiam x s₁..csRunningMaxDiam x s₂, csSpatialWeight K T ψ r =
      ∫ r in (0 : ℝ)..csRunningMaxDiam x s₂, csSpatialWeight K T ψ r :=
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (intervalIntegrable_csSpatialWeight K T hcont le_rfl (csRunningMaxDiam_nonneg x s₁))
      (intervalIntegrable_csSpatialWeight K T hcont (csRunningMaxDiam_nonneg x s₁)
        (csRunningMaxDiam_nonneg x s₂))
  have hdiss : ∫ r in csRunningMaxDiam x s₁..csRunningMaxDiam x s₂, csSpatialWeight K T ψ r ≤
      ensembleDiam v (t (2 * n + 2)) * ∫ u in s₁..s₂, csPhi K T ψ x u := by
    refine cs_spatialWeight_integral_le hpos hcont hsol K hT hs₁_nn hs₁₂
      (ensembleDiam_nonneg v _) fun s hs ↦ ?_
    have hs_bad : s ∈ Set.Icc (t (2 * n + 1)) (t (2 * n + 2)) :=
      ⟨hs₁.1.le.trans hs.1, hs.2.trans hs₂.2⟩
    exact (ensembleDiam_le_iff (ensembleDiam_nonneg v _)).mpr fun i j ↦
      cs_bad_vel_norm_sub_le_diam hN hpos hbdd ht hsol n hs_bad hs_bad i j
  rw [← hϕ_split, ← hg_split]
  linarith

private lemma csLyapunovL_le_good_left (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ) {t : ℕ → ℝ}
    (ht : IsSwitchingSeq t) {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsCSSolution t ψ x₀ v₀ x v)
    (K : ℝ) {T : ℝ} (hT : 0 < T) {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ioc (t (2 * n)) (t (2 * n + 1))) :
    csLyapunovL K T t ψ x v s ≤
      ensembleDiam v (t (2 * n)) +
        ∫ r in (0 : ℝ)..csRunningMaxDiam x (t (2 * n)), csSpatialWeight K T ψ r := by
  rw [csLyapunovL_def, csLyapunovD_of_mem_good ht K T ψ x v hs]
  have hg_split :
      (∫ r in (0 : ℝ)..csRunningMaxDiam x (t (2 * n)), csSpatialWeight K T ψ r) +
        ∫ r in csRunningMaxDiam x (t (2 * n))..csRunningMaxDiam x s, csSpatialWeight K T ψ r =
      ∫ r in (0 : ℝ)..csRunningMaxDiam x s, csSpatialWeight K T ψ r :=
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (intervalIntegrable_csSpatialWeight K T hcont le_rfl (csRunningMaxDiam_nonneg x (t (2 * n))))
      (intervalIntegrable_csSpatialWeight K T hcont (csRunningMaxDiam_nonneg x (t (2 * n)))
        (csRunningMaxDiam_nonneg x s))
  have hdiss : ∫ r in csRunningMaxDiam x (t (2 * n))..csRunningMaxDiam x s,
      csSpatialWeight K T ψ r ≤
      ensembleDiam v (t (2 * n)) * ∫ u in t (2 * n)..s, csPhi K T ψ x u := by
    refine cs_spatialWeight_integral_le hpos hcont hsol K hT (ht.nonneg (2 * n)) hs.1.le
      (ensembleDiam_nonneg v _) fun u hu ↦ ?_
    have hu_good : u ∈ Set.Icc (t (2 * n)) (t (2 * n + 1)) := ⟨hu.1, hu.2.trans hs.2⟩
    exact (ensembleDiam_le_iff (ensembleDiam_nonneg v _)).mpr fun i j ↦
      cs_good_vel_norm_sub_le_diam hN hpos hbdd ht hsol n hu_good hu_good i j
  rw [← hg_split]
  linarith

/-- On the initial attractive interval `[0, t 1]`, `csLyapunovL` does not exceed its initial value
`csLyapunovL K T t ψ x v 0`. -/
theorem csLyapunovL_good_zero_bound (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ) {t : ℕ → ℝ}
    (ht : IsSwitchingSeq t) {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsCSSolution t ψ x₀ v₀ x v)
    (K : ℝ) {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : s ∈ Set.Icc 0 (t 1)) :
    csLyapunovL K T t ψ x v s ≤ csLyapunovL K T t ψ x v 0 := by
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · exact le_rfl
  · have h := csLyapunovL_le_good_left hN hpos hbdd hcont ht hsol K hT (n := 0)
      ⟨by simpa [ht.zero] using hs_pos, by simpa using hs.2⟩
    simpa [csLyapunovL_def, ht.zero] using h

/-- Attractive-interval Lyapunov jump bound: for `n ≥ 1` and `s ∈ [t (2 * n), t (2 * n + 1)]`,
`csLyapunovL s ≤ (1 / (1 - ∫ u in t (2 * n - 1)..t (2 * n), csPhi u)) * csLyapunovL (t (2 * n))`. -/
theorem csLyapunovL_good_bound (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ) {t : ℕ → ℝ}
    (ht : IsSwitchingSeq t) {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsCSSolution t ψ x₀ v₀ x v)
    {T : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hbad_T : t (2 * n) - t (2 * n - 1) ≤ T)
    {s : ℝ} (hs : s ∈ Set.Icc (t (2 * n)) (t (2 * n + 1))) :
    csLyapunovL (influenceSupNorm ψ) T t ψ x v s ≤
      (1 / (1 - ∫ u in t (2 * n - 1)..t (2 * n), csPhi (influenceSupNorm ψ) T ψ x u)) *
        csLyapunovL (influenceSupNorm ψ) T t ψ x v (t (2 * n)) := by
  let K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hpos hbdd
  have hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) := fun i ↦ (isCSSolution_iff.mp hsol i).1
  have hlt_prev : t (2 * n - 1) < t (2 * n) := ht.strictMono (by omega)
  have hT : 0 < T := (sub_pos.mpr hlt_prev).trans_le hbad_T
  have hI := cs_integral_csPhi_subinterval_mem_Ioo hK hpos hcont hx (ht.nonneg (2 * n - 1))
    hlt_prev hbad_T
  set q : ℝ := 1 - ∫ u in t (2 * n - 1)..t (2 * n), csPhi K T ψ x u
  have hq_pos : 0 < q := by dsimp [q]; linarith [hI.2]
  have hq_lt_one : q < 1 := by dsimp [q]; linarith [hI.1]
  have h1_lt_inv : 1 < 1 / q := (one_lt_div hq_pos).mpr hq_lt_one
  have hmem_bad : t (2 * n) ∈ Set.Ioc (t (2 * (n - 1) + 1)) (t (2 * (n - 1) + 2)) := by
    have h1 : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
    have h2 : 2 * (n - 1) + 2 = 2 * n := by omega
    rw [h1, h2]
    exact ⟨hlt_prev, le_rfl⟩
  have hDt2n : csLyapunovD K T t ψ x v (t (2 * n)) = q * ensembleDiam v (t (2 * n)) := by
    have h := csLyapunovD_of_mem_bad ht K T ψ x v hmem_bad
    have h1 : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
    have h2 : 2 * (n - 1) + 2 = 2 * n := by omega
    rw [h1, h2] at h
    exact h
  have hΨ_nn : 0 ≤ ∫ r in (0 : ℝ)..csRunningMaxDiam x (t (2 * n)), csSpatialWeight K T ψ r :=
    intervalIntegral.integral_nonneg (csRunningMaxDiam_nonneg x (t (2 * n)))
      fun r hr ↦ (csSpatialWeight_pos hT hpos hcont hr.1).le
  have hLt2n_nn : 0 ≤ csLyapunovL K T t ψ x v (t (2 * n)) := by
    rw [csLyapunovL_def, hDt2n]
    exact add_nonneg (mul_nonneg hq_pos.le (ensembleDiam_nonneg v _)) hΨ_nn
  rcases hs.1.eq_or_lt with rfl | hs_gt
  · exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h1_lt_inv.le hLt2n_nn)
  · have hleft := csLyapunovL_le_good_left hN hpos hbdd hcont ht hsol K hT ⟨hs_gt, hs.2⟩
    have hdV_eq : ensembleDiam v (t (2 * n)) = (1 / q) * csLyapunovD K T t ψ x v (t (2 * n)) := by
      rw [hDt2n]
      field_simp [hq_pos.ne']
    have hΨ_le : ∫ r in (0 : ℝ)..csRunningMaxDiam x (t (2 * n)), csSpatialWeight K T ψ r ≤
        (1 / q) * ∫ r in (0 : ℝ)..csRunningMaxDiam x (t (2 * n)), csSpatialWeight K T ψ r :=
      (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h1_lt_inv.le hΨ_nn)
    calc csLyapunovL K T t ψ x v s
      _ ≤ ensembleDiam v (t (2 * n)) +
            ∫ r in (0 : ℝ)..csRunningMaxDiam x (t (2 * n)), csSpatialWeight K T ψ r := hleft
      _ ≤ (1 / q) * csLyapunovD K T t ψ x v (t (2 * n)) +
            (1 / q) * ∫ r in (0 : ℝ)..csRunningMaxDiam x (t (2 * n)), csSpatialWeight K T ψ r := by
        rw [← hdV_eq]; linarith
      _ = (1 / q) * csLyapunovL K T t ψ x v (t (2 * n)) := by
        rw [csLyapunovL_def, mul_add]

/-- Repulsive-interval Lyapunov amplification bound: when `t (2 * n + 1) - t (2 * n) ≤ T` and
`t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / K`, for all `s ∈ [t (2 * n + 1), t (2 * n + 2)]`,
`csLyapunovL s ≤ badGrowthFactor K t n * csLyapunovL (t (2 * n + 1))`. -/
theorem csLyapunovL_bad_bound (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ) {t : ℕ → ℝ}
    (ht : IsSwitchingSeq t) {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsCSSolution t ψ x₀ v₀ x v)
    {T : ℝ} {n : ℕ} (hgood_T : t (2 * n + 1) - t (2 * n) ≤ T)
    (htn : t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    {s : ℝ} (hs : s ∈ Set.Icc (t (2 * n + 1)) (t (2 * n + 2))) :
    csLyapunovL (influenceSupNorm ψ) T t ψ x v s ≤
      badGrowthFactor (influenceSupNorm ψ) t n *
        csLyapunovL (influenceSupNorm ψ) T t ψ x v (t (2 * n + 1)) := by
  let K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hpos hbdd
  have hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) := fun i ↦ (isCSSolution_iff.mp hsol i).1
  have hT : 0 < T := (ht.good_pos n).trans_le hgood_T
  have hB_gt : 1 < badGrowthFactor K t n := one_lt_badGrowthFactor hK ht htn
  have hmem_good : t (2 * n + 1) ∈ Set.Ioc (t (2 * n)) (t (2 * n + 1)) :=
    ⟨ht.strictMono (by omega), le_rfl⟩
  have hDt2n1 : csLyapunovD K T t ψ x v (t (2 * n + 1)) =
      (1 - ∫ u in t (2 * n)..t (2 * n + 1), csPhi K T ψ x u) * ensembleDiam v (t (2 * n)) :=
    csLyapunovD_of_mem_good ht K T ψ x v hmem_good
  have h1_sub := cs_one_sub_integral_csPhi_mem_Ioo hpos hbdd hcont ht hx hgood_T
  have hΨ_nn :
      0 ≤ ∫ r in (0 : ℝ)..csRunningMaxDiam x (t (2 * n + 1)), csSpatialWeight K T ψ r :=
    intervalIntegral.integral_nonneg (csRunningMaxDiam_nonneg x (t (2 * n + 1)))
      fun r hr ↦ (csSpatialWeight_pos hT hpos hcont hr.1).le
  have hLt2n1_nn : 0 ≤ csLyapunovL K T t ψ x v (t (2 * n + 1)) := by
    rw [csLyapunovL_def, hDt2n1]
    exact add_nonneg (mul_nonneg h1_sub.1.le (ensembleDiam_nonneg v _)) hΨ_nn
  rcases hs.1.eq_or_lt with rfl | hs_gt
  · exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hB_gt.le hLt2n1_nn)
  · have hg_split :
        (∫ r in (0 : ℝ)..csRunningMaxDiam x (t (2 * n + 1)), csSpatialWeight K T ψ r) +
          ∫ r in csRunningMaxDiam x (t (2 * n + 1))..csRunningMaxDiam x s,
            csSpatialWeight K T ψ r =
        ∫ r in (0 : ℝ)..csRunningMaxDiam x s, csSpatialWeight K T ψ r :=
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (intervalIntegrable_csSpatialWeight K T hcont le_rfl
          (csRunningMaxDiam_nonneg x (t (2 * n + 1))))
        (intervalIntegrable_csSpatialWeight K T hcont (csRunningMaxDiam_nonneg x (t (2 * n + 1)))
          (csRunningMaxDiam_nonneg x s))
    have hdiss : ∫ r in csRunningMaxDiam x (t (2 * n + 1))..csRunningMaxDiam x s,
        csSpatialWeight K T ψ r ≤
        ensembleDiam v (t (2 * n + 2)) * ∫ u in t (2 * n + 1)..s, csPhi K T ψ x u := by
      refine cs_spatialWeight_integral_le hpos hcont hsol K hT (ht.nonneg (2 * n + 1)) hs_gt.le
        (ensembleDiam_nonneg v _) fun u hu ↦ ?_
      have hu_bad : u ∈ Set.Icc (t (2 * n + 1)) (t (2 * n + 2)) := ⟨hu.1, hu.2.trans hs.2⟩
      exact (ensembleDiam_le_iff (ensembleDiam_nonneg v _)).mpr fun i j ↦
        cs_bad_vel_norm_sub_le_diam hN hpos hbdd ht hsol n hu_bad hu_bad i j
    have hLs_le : csLyapunovL K T t ψ x v s ≤
        ensembleDiam v (t (2 * n + 2)) +
          ∫ r in (0 : ℝ)..csRunningMaxDiam x (t (2 * n + 1)), csSpatialWeight K T ψ r := by
      rw [csLyapunovL_def, csLyapunovD_of_mem_bad ht K T ψ x v ⟨hs_gt, hs.2⟩, ← hg_split]
      linarith
    have hdV_le : ensembleDiam v (t (2 * n + 2)) ≤
        badGrowthFactor K t n * csLyapunovD K T t ψ x v (t (2 * n + 1)) := by
      rw [hDt2n1]
      exact (cs_bad_vel_diam_growth hN hpos hbdd ht htn hsol).trans
        (mul_le_mul_of_nonneg_left
          (cs_good_vel_diam_contraction hN hpos hbdd hcont ht hsol hgood_T)
          (zero_lt_one.trans hB_gt).le)
    have hΨ_le : ∫ r in (0 : ℝ)..csRunningMaxDiam x (t (2 * n + 1)), csSpatialWeight K T ψ r ≤
        badGrowthFactor K t n *
          ∫ r in (0 : ℝ)..csRunningMaxDiam x (t (2 * n + 1)), csSpatialWeight K T ψ r :=
      (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hB_gt.le hΨ_nn)
    calc csLyapunovL K T t ψ x v s
      _ ≤ ensembleDiam v (t (2 * n + 2)) +
            ∫ r in (0 : ℝ)..csRunningMaxDiam x (t (2 * n + 1)), csSpatialWeight K T ψ r := hLs_le
      _ ≤ badGrowthFactor K t n * csLyapunovD K T t ψ x v (t (2 * n + 1)) +
            badGrowthFactor K t n *
              ∫ r in (0 : ℝ)..csRunningMaxDiam x (t (2 * n + 1)), csSpatialWeight K T ψ r :=
        add_le_add hdV_le hΨ_le
      _ = badGrowthFactor K t n * csLyapunovL K T t ψ x v (t (2 * n + 1)) := by
        rw [csLyapunovL_def, mul_add]

/-- Two-step even-grid Lyapunov bound: for `n ≥ 1`, combining the attractive jump bound and the
repulsive amplification bound controls `csLyapunovL (t (2 * n + 2))` in terms of
`csLyapunovL (t (2 * n))`. -/
theorem csLyapunovL_step_even (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ) {t : ℕ → ℝ}
    (ht : IsSwitchingSeq t) {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsCSSolution t ψ x₀ v₀ x v)
    {T : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hprev_bad_T : t (2 * n) - t (2 * n - 1) ≤ T)
    (hgood_T : t (2 * n + 1) - t (2 * n) ≤ T)
    (htn : t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ) :
    csLyapunovL (influenceSupNorm ψ) T t ψ x v (t (2 * n + 2)) ≤
      (badGrowthFactor (influenceSupNorm ψ) t n *
          (1 / (1 - ∫ u in t (2 * n - 1)..t (2 * n), csPhi (influenceSupNorm ψ) T ψ x u))) *
        csLyapunovL (influenceSupNorm ψ) T t ψ x v (t (2 * n)) := by
  have h1 := csLyapunovL_bad_bound hN hpos hbdd hcont ht hsol hgood_T htn
    ⟨(ht.strictMono (by omega)).le, le_rfl⟩
  have h2 := csLyapunovL_good_bound hN hpos hbdd hcont ht hsol hn hprev_bad_T
    ⟨(ht.strictMono (by omega)).le, le_rfl⟩
  have hB_pos := badGrowthFactor_pos (influenceSupNorm_pos hpos hbdd) ht htn
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 hB_pos.le)).trans_eq (mul_assoc _ _ _).symm

/-- Summability of `Real.log (1 / (1 - ∫ u in t (2 * p + 1)..t (2 * p + 2), csPhi K T ψ x u))`
when `Real.log 2 / K < T` and `Real.log (badGrowthFactor K t p)` is summable. -/
theorem summable_log_inv_one_sub_bad_integral_csPhi {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ) {t : ℕ → ℝ}
    (ht : IsSwitchingSeq t) {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) {T : ℝ}
    (hTK : Real.log 2 / influenceSupNorm ψ < T)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    (hsum : Summable fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p)) :
    Summable fun p : ℕ ↦
      Real.log
        (1 / (1 - ∫ u in t (2 * p + 1)..t (2 * p + 2), csPhi (influenceSupNorm ψ) T ψ x u)) := by
  let K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hpos hbdd
  have hbad : Summable fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1) :=
    summable_bad_of_summable_log_badGrowthFactor hK ht htn hsum
  let c : ℝ := Real.exp (-K * T) / T
  have htend : Filter.Tendsto (fun p : ℕ ↦ c * (t (2 * p + 2) - t (2 * p + 1)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hbad.tendsto_atTop_zero.const_mul c
  have hev : ∀ᶠ p : ℕ in Filter.atTop,
      ‖Real.log (1 / (1 - ∫ u in t (2 * p + 1)..t (2 * p + 2), csPhi K T ψ x u))‖ ≤
        (2 * c) * (t (2 * p + 2) - t (2 * p + 1)) := by
    filter_upwards [htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with p hp
    set I := ∫ u in t (2 * p + 1)..t (2 * p + 2), csPhi K T ψ x u
    have hI_mem := cs_integral_csPhi_subinterval_mem_Ioo hK hpos hcont hx (ht.nonneg (2 * p + 1))
      (ht.strictMono (by omega)) ((htn p).le.trans hTK.le)
    have hI_le : I ≤ c * (t (2 * p + 2) - t (2 * p + 1)) := by
      have hc_int : ∫ _u in t (2 * p + 1)..t (2 * p + 2), c =
          (t (2 * p + 2) - t (2 * p + 1)) * c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [mul_comm, ← hc_int]
      exact intervalIntegral.integral_mono_on (ht.strictMono (by omega)).le
        (intervalIntegrable_csPhi K T hcont hx (ht.nonneg (2 * p + 1)) (ht.nonneg (2 * p + 2)))
        continuousOn_const.intervalIntegrable fun u _ ↦ by rw [csPhi_def]; exact min_le_right _ _
    have hI_half : I ≤ 1 / 2 := hI_le.trans hp.le
    have h1I_pos : 0 < 1 - I := by linarith [hI_mem.2]
    have hinv_gt : 1 < 1 / (1 - I) := (one_lt_div h1I_pos).mpr (by linarith [hI_mem.1])
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hinv_gt.le)]
    have hsub_le : 1 / (1 - I) - 1 ≤ 2 * I := by
      rw [sub_le_iff_le_add, div_le_iff₀ h1I_pos]
      nlinarith [hI_mem.1, hI_half]
    calc Real.log (1 / (1 - I))
      _ ≤ 1 / (1 - I) - 1 := Real.log_le_sub_one_of_pos (zero_lt_one.trans hinv_gt)
      _ ≤ 2 * I := hsub_le
      _ ≤ 2 * (c * (t (2 * p + 2) - t (2 * p + 1))) := by linarith
      _ = (2 * c) * (t (2 * p + 2) - t (2 * p + 1)) := by ring
  exact Summable.of_norm_bounded_eventually_nat (hbad.mul_left (2 * c)) hev

/-- Uniform upper bound on the Lyapunov functional `csLyapunovL` for `s ≥ t 2` (and hence in
particular for all `s ≥ t 4`) when `Real.log 2 / K < T` and every attractive interval has length
`≤ T`. -/
theorem csLyapunovL_bounded (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ) {t : ℕ → ℝ}
    (ht : IsSwitchingSeq t) {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsCSSolution t ψ x₀ v₀ x v) {T : ℝ}
    (hTK : Real.log 2 / influenceSupNorm ψ < T)
    (hgood_T : ∀ n : ℕ, t (2 * n + 1) - t (2 * n) ≤ T)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    (hsum : Summable fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p))
    {s : ℝ} (hs : t 2 ≤ s) :
    csLyapunovL (influenceSupNorm ψ) T t ψ x v s ≤
      Real.exp
        (∑' p : ℕ,
          (Real.log (badGrowthFactor (influenceSupNorm ψ) t p) +
            Real.log
              (1 / (1 - ∫ u in t (2 * p + 1)..t (2 * p + 2),
                csPhi (influenceSupNorm ψ) T ψ x u)))) *
        csLyapunovL (influenceSupNorm ψ) T t ψ x v (t 2) := by
  let K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hpos hbdd
  have hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) := fun i ↦ (isCSSolution_iff.mp hsol i).1
  have hstep_T : ∀ m : ℕ, t (m + 1) - t m ≤ T := by
    intro m
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact hgood_T k
    · exact (htn k).le.trans hTK.le
  have hsum_I := summable_log_inv_one_sub_bad_integral_csPhi hpos hbdd hcont ht hx hTK htn hsum
  let a : ℕ → ℝ := fun p ↦ Real.log (badGrowthFactor K t p)
  let b : ℕ → ℝ := fun p ↦
    Real.log (1 / (1 - ∫ u in t (2 * p + 1)..t (2 * p + 2), csPhi K T ψ x u))
  have ha_nn : ∀ p : ℕ, 0 ≤ a p := fun p ↦
    Real.log_nonneg (one_lt_badGrowthFactor hK ht (htn p)).le
  have hb_nn : ∀ p : ℕ, 0 ≤ b p := fun p ↦ by
    have hI := cs_integral_csPhi_subinterval_mem_Ioo hK hpos hcont hx (ht.nonneg (2 * p + 1))
      (ht.strictMono (by omega)) ((htn p).le.trans hTK.le)
    exact Real.log_nonneg ((one_lt_div (by linarith [hI.2])).mpr (by linarith [hI.1])).le
  have hLt2_nn : 0 ≤ csLyapunovL K T t ψ x v (t 2) :=
    csLyapunovL_nonneg hK ht hstep_T hpos hcont hx v (ht.nonneg 2)
  have heven : ∀ k : ℕ,
      csLyapunovL K T t ψ x v (t (2 * (k + 1))) ≤
        Real.exp (∑ j ∈ Finset.range k, (a (j + 1) + b j)) *
          csLyapunovL K T t ψ x v (t 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hn1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hbad_prev : t (2 * (k + 1)) - t (2 * (k + 1) - 1) ≤ T := by
        have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [h1, h2]
        exact (htn k).le.trans hTK.le
      have hstep := csLyapunovL_step_even hN hpos hbdd hcont ht hsol hn1 hbad_prev
        (hgood_T (k + 1)) (htn (k + 1))
      have hB_pos : 0 < badGrowthFactor K t (k + 1) := badGrowthFactor_pos hK ht (htn (k + 1))
      have hI_mem := cs_integral_csPhi_subinterval_mem_Ioo hK hpos hcont hx
        (ht.nonneg (2 * (k + 1) - 1)) (ht.strictMono (by omega)) hbad_prev
      have hq_pos : 0 < 1 / (1 - ∫ u in t (2 * (k + 1) - 1)..t (2 * (k + 1)),
          csPhi K T ψ x u) := one_div_pos.mpr (by linarith [hI_mem.2])
      have hbk_eq : Real.log (1 / (1 - ∫ u in t (2 * (k + 1) - 1)..t (2 * (k + 1)),
          csPhi K T ψ x u)) = b k := by
        have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
        dsimp [b]
        rw [h1, h2]
      calc csLyapunovL K T t ψ x v (t (2 * (k + 2)))
        _ ≤ (badGrowthFactor K t (k + 1) *
              (1 / (1 - ∫ u in t (2 * (k + 1) - 1)..t (2 * (k + 1)), csPhi K T ψ x u))) *
              (Real.exp (∑ j ∈ Finset.range k, (a (j + 1) + b j)) *
                csLyapunovL K T t ψ x v (t 2)) :=
          hstep.trans (mul_le_mul_of_nonneg_left ih (mul_pos hB_pos hq_pos).le)
        _ = Real.exp (∑ j ∈ Finset.range (k + 1), (a (j + 1) + b j)) *
              csLyapunovL K T t ψ x v (t 2) := by
          rw [← Real.exp_log hB_pos, ← Real.exp_log hq_pos, hbk_eq, ← Real.exp_add,
            ← mul_assoc, ← Real.exp_add, Finset.sum_range_succ, add_comm]
  have hsum_le : ∀ k : ℕ,
      Real.exp (∑ j ∈ Finset.range k, (a (j + 1) + b j)) * csLyapunovL K T t ψ x v (t 2) ≤
        Real.exp (∑' p : ℕ, (a p + b p)) * csLyapunovL K T t ψ x v (t 2) := by
    intro k
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hLt2_nn
    rw [Finset.sum_add_distrib, hsum.tsum_add hsum_I]
    have ha_le : ∑ j ∈ Finset.range k, a (j + 1) ≤ ∑' p : ℕ, a p := by
      have hsub : ∑ j ∈ Finset.range k, a (j + 1) ≤ ∑ j ∈ Finset.range (k + 1), a j := by
        rw [Finset.sum_range_succ']
        linarith [ha_nn 0]
      exact hsub.trans (hsum.sum_le_tsum (Finset.range (k + 1)) fun p _ ↦ ha_nn p)
    have hb_le : ∑ j ∈ Finset.range k, b j ≤ ∑' p : ℕ, b p :=
      hsum_I.sum_le_tsum (Finset.range k) fun p _ ↦ hb_nn p
    exact add_le_add ha_le hb_le
  obtain ⟨n, htn_le, hs_lt⟩ := ht.exists_mem_Ico_even ((ht.nonneg 2).trans hs)
  have hn1 : 1 ≤ n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    rw [hn_eq] at hs_lt
    linarith [hs_lt]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have hbad_prev : t (2 * (k + 1)) - t (2 * (k + 1) - 1) ≤ T := by
    have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h1, h2]
    exact (htn k).le.trans hTK.le
  rcases le_or_gt s (t (2 * (k + 1) + 1)) with hs_good | hs_bad
  · have hg := csLyapunovL_good_bound hN hpos hbdd hcont ht hsol (Nat.succ_pos k) hbad_prev
      ⟨htn_le, hs_good⟩
    have hB_gt : 1 < badGrowthFactor K t (k + 1) := one_lt_badGrowthFactor hK ht (htn (k + 1))
    have hI_mem := cs_integral_csPhi_subinterval_mem_Ioo hK hpos hcont hx
      (ht.nonneg (2 * (k + 1) - 1)) (ht.strictMono (by omega)) hbad_prev
    have hq_pos : 0 < 1 / (1 - ∫ u in t (2 * (k + 1) - 1)..t (2 * (k + 1)), csPhi K T ψ x u) :=
      one_div_pos.mpr (by linarith [hI_mem.2])
    have hLt_nn : 0 ≤ csLyapunovL K T t ψ x v (t (2 * (k + 1))) :=
      csLyapunovL_nonneg hK ht hstep_T hpos hcont hx v (ht.nonneg _)
    have hbk_eq : Real.log (1 / (1 - ∫ u in t (2 * (k + 1) - 1)..t (2 * (k + 1)),
        csPhi K T ψ x u)) = b k := by
      have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
      dsimp [b]
      rw [h1, h2]
    have h1 : csLyapunovL K T t ψ x v s ≤
        (badGrowthFactor K t (k + 1) *
          (1 / (1 - ∫ u in t (2 * (k + 1) - 1)..t (2 * (k + 1)), csPhi K T ψ x u))) *
          csLyapunovL K T t ψ x v (t (2 * (k + 1))) := by
      refine hg.trans ?_
      rw [mul_assoc]
      exact (one_mul _).symm.trans_le
        (mul_le_mul_of_nonneg_right hB_gt.le (mul_nonneg hq_pos.le hLt_nn))
    have h2 : (badGrowthFactor K t (k + 1) *
          (1 / (1 - ∫ u in t (2 * (k + 1) - 1)..t (2 * (k + 1)), csPhi K T ψ x u))) *
          csLyapunovL K T t ψ x v (t (2 * (k + 1))) ≤
        Real.exp (∑ j ∈ Finset.range (k + 1), (a (j + 1) + b j)) *
          csLyapunovL K T t ψ x v (t 2) := by
      refine (mul_le_mul_of_nonneg_left (heven k)
        (mul_pos (zero_lt_one.trans hB_gt) hq_pos).le).trans_eq ?_
      rw [← Real.exp_log (zero_lt_one.trans hB_gt), ← Real.exp_log hq_pos, hbk_eq, ← Real.exp_add,
        ← mul_assoc, ← Real.exp_add, Finset.sum_range_succ, add_comm]
    exact (h1.trans h2).trans (hsum_le (k + 1))
  · have hb_step := csLyapunovL_bad_bound hN hpos hbdd hcont ht hsol (hgood_T (k + 1))
      (htn (k + 1)) ⟨hs_bad.le, hs_lt.le⟩
    have hg_step := csLyapunovL_good_bound hN hpos hbdd hcont ht hsol (Nat.succ_pos k) hbad_prev
      ⟨(ht.strictMono (by omega)).le, le_rfl⟩
    have hB_pos : 0 < badGrowthFactor K t (k + 1) := badGrowthFactor_pos hK ht (htn (k + 1))
    have hI_mem := cs_integral_csPhi_subinterval_mem_Ioo hK hpos hcont hx
      (ht.nonneg (2 * (k + 1) - 1)) (ht.strictMono (by omega)) hbad_prev
    have hq_pos : 0 < 1 / (1 - ∫ u in t (2 * (k + 1) - 1)..t (2 * (k + 1)), csPhi K T ψ x u) :=
      one_div_pos.mpr (by linarith [hI_mem.2])
    have hbk_eq : Real.log (1 / (1 - ∫ u in t (2 * (k + 1) - 1)..t (2 * (k + 1)),
        csPhi K T ψ x u)) = b k := by
      have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
      dsimp [b]
      rw [h1, h2]
    have hcomb : csLyapunovL K T t ψ x v s ≤
        Real.exp (∑ j ∈ Finset.range (k + 1), (a (j + 1) + b j)) *
          csLyapunovL K T t ψ x v (t 2) := by
      calc csLyapunovL K T t ψ x v s
        _ ≤ (badGrowthFactor K t (k + 1) *
              (1 / (1 - ∫ u in t (2 * (k + 1) - 1)..t (2 * (k + 1)), csPhi K T ψ x u))) *
              csLyapunovL K T t ψ x v (t (2 * (k + 1))) :=
          (hb_step.trans (mul_le_mul_of_nonneg_left hg_step hB_pos.le)).trans_eq
            (mul_assoc _ _ _).symm
        _ ≤ Real.exp (∑ j ∈ Finset.range (k + 1), (a (j + 1) + b j)) *
              csLyapunovL K T t ψ x v (t 2) := by
          refine (mul_le_mul_of_nonneg_left (heven k) (mul_pos hB_pos hq_pos).le).trans_eq ?_
          rw [← Real.exp_log hB_pos, ← Real.exp_log hq_pos, hbk_eq, ← Real.exp_add,
            ← mul_assoc, ← Real.exp_add, Finset.sum_range_succ, add_comm]
    exact hcomb.trans (hsum_le (k + 1))

end Lyapunov

end Papers.arxiv_2311_13238
