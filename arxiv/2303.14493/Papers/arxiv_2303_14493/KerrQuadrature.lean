module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I V Barashenkov, Frank Smuts, Alexander
   Chernyavsky, "Integrability and trajectory confinement in $\mathcal{PT}$-symmetric waveguide
   arrays", arXiv:2303.14493 (v1), https://arxiv.org/abs/2303.14493, DOI:
   https://doi.org/10.1088/1751-8121/acc3ce. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14493.KerrEquilibria

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Global Polar/Spin ODEs and Implicit Quadrature for the Kerr Dimer

Global existence and uniqueness on `ℝ` for the Kerr Bloch-sphere spin ODE and polar ODE system,
Newton's equation `Z' = -(1 / 2) U_ξ'(θ)`, time-reversal symmetry around turning points,
hemisphere emergence governed by the sign of `U_ξ'(θ₀)`, and the implicit quadrature
`\eqref{J7}` both away from and starting at nondegenerate turning points under standard Lean
axioms.

## Main declarations

- `hasDerivAt_Z_of_kerrPolarODE`: Newton's equation along polar ODE trajectories.
- `existsUnique_global_kerrSpin`, `kerrPolarODE_eq_of_init_eq`, `existsUnique_global_kerrPolarODE`:
  global existence and uniqueness on `ℝ` for the Kerr spin and polar ODE systems.
- `kerrPolarODE_time_reversal`, `kerrPolarODE_emerge_hemisphere`: time-reversal symmetry and
  hemisphere emergence from turning points.
- `kerrImplicitIntegral_eq_sub`, `kerrImplicitIntegral_from_turning`: implicit trajectory
  quadrature `\eqref{J7}` away from and starting at turning points.

## Source correspondence (`arXiv:2303.14493v1`, `BARASHENKOV_JPhysA_118177_CLEAN.tex`)

- Section 3.4 (L797–833): implicit quadrature `\eqref{J7}` (L808–819), hemisphere emergence
  (L826–830), and time-reversal symmetry (L832).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_14493

open Filter Metric Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Global Polar & Spin ODE Well-Posedness and Symmetries -/

private lemma kerrSpinVF_zero (γ R : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    kerrSpinVF γ R S 0 = -S 1 * S 2 - γ * S 0 * S 2 := by rw [kerrSpinVF_apply]; rfl

private lemma kerrSpinVF_one (γ R : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    kerrSpinVF γ R S 1 = -S 2 + S 0 * S 2 - γ * S 1 * S 2 := by rw [kerrSpinVF_apply]; rfl

private lemma kerrSpinVF_two (γ R : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    kerrSpinVF γ R S 2 = S 1 + γ * (R ^ 2 - S 2 ^ 2) := by rw [kerrSpinVF_apply]; rfl

private lemma fun_eq_of_hasDerivAt_eq {f₁ f₂ g : ℝ → ℝ}
    (h₁ : ∀ t : ℝ, HasDerivAt f₁ (g t) t) (h₂ : ∀ t : ℝ, HasDerivAt f₂ (g t) t)
    (h0 : f₁ 0 = f₂ 0) : f₁ = f₂ := funext fun τ ↦ by
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ f₁ s - f₂ s) 0 t := fun t ↦
    ((h₁ t).sub (h₂ t)).congr_deriv (sub_self (g t))
  have hc := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ (hd t).deriv) τ 0
  linarith only [hc, h0]

/-- Along any global polar ODE solution with `ξ = kerrConservedXi γ (η 0) (θ 0)`,
`Z` satisfies Newton's equation `HasDerivAt Z (-(1 / 2) * deriv (kerrPotential γ ξ) (θ τ)) τ`. -/
theorem hasDerivAt_Z_of_kerrPolarODE {γ : ℝ} {η θ Z : ℝ → ℝ}
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ) (τ : ℝ) :
    HasDerivAt Z
      (-(1 / 2) * deriv (kerrPotential γ (kerrConservedXi γ (η 0) (θ 0))) (θ τ)) τ := by
  have hξ : kerrConservedXi γ (η τ) (θ τ) = kerrConservedXi γ (η 0) (θ 0) :=
    kerrConservedXi_const isPreconnected_univ
      (fun t _ ↦ ⟨(hODE t).1.hasDerivWithinAt, (hODE t).2.1.hasDerivWithinAt⟩)
      (mem_univ 0) (mem_univ τ)
  rw [← hξ, ← kerrPolar_Z_rhs_eq_neg_half_deriv]
  exact (hODE τ).2.2

private lemma norm_sq_sub_radius_sq_zero_on_Ico {γ R c T : ℝ}
    {δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hδ0 : ‖δ 0‖ = R)
    (hδ : ∀ t ∈ Ico 0 T, HasDerivWithinAt δ (c • kerrSpinVF γ R (δ t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, ‖δ t‖ ^ 2 - R ^ 2 = 0 := fun t ht ↦ by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hδ0]
  have hcont : ContinuousOn δ (Icc 0 t) := fun s hs ↦
    (hδ s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt.mono Icc_subset_Ici_self
  let g : ℝ → ℝ := fun s ↦ 2 * γ * c * δ s 2
  have hg_cont : ContinuousOn g (Icc 0 t) := continuousOn_const.mul
    ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2).continuous.comp_continuousOn hcont)
  let A : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, g s
  have hA_cont : ContinuousOn A (Icc 0 t) := by
    have hg_int : MeasureTheory.IntegrableOn g (uIcc 0 t) MeasureTheory.volume := by
      rw [uIcc_of_le ht_pos.le]; exact hg_cont.integrableOn_Icc
    rw [← uIcc_of_le ht_pos.le]
    exact intervalIntegral.continuousOn_primitive_interval hg_int
  let h : ℝ → ℝ := fun u ↦ (‖δ u‖ ^ 2 - R ^ 2) * Real.exp (A u)
  have hh_cont : ContinuousOn h (Icc 0 t) :=
    (((continuous_norm.comp_continuousOn hcont).pow 2).sub continuousOn_const).mul hA_cont.rexp
  have hh_deriv : ∀ u ∈ Ioo 0 t, HasDerivAt h 0 u := fun u hu ↦ by
    have hδu := (hδ u ⟨hu.1.le, hu.2.trans ht.2⟩).hasDerivAt (Ici_mem_nhds hu.1)
    have hcomp (i : Fin 3) : HasDerivAt (fun s ↦ δ s i) (c * kerrSpinVF γ R (δ u) i) u :=
      (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u hδu
    have hf_d : HasDerivAt (fun u ↦ ‖δ u‖ ^ 2 - R ^ 2) (-g u * (‖δ u‖ ^ 2 - R ^ 2)) u := by
      convert ((((hcomp 0).pow 2).add ((hcomp 1).pow 2)).add ((hcomp 2).pow 2)).sub
        (hasDerivAt_const u (R ^ 2)) using 1
      · funext s; simp only [Pi.sub_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        rfl
      · simp only [g, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
          kerrSpinVF_zero, kerrSpinVF_one, kerrSpinVF_two]
        ring
    have hg_cu : ContinuousAt g u := hg_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)
    have hA_d : HasDerivAt A (g u) u := intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono (Icc_subset_Icc_right hu.2.le)).intervalIntegrable_of_Icc hu.1.le)
      ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu) hg_cu
    convert hf_d.mul hA_d.exp using 1; ring
  obtain ⟨u, _, hu_eq⟩ := exists_hasDerivAt_eq_slope h (fun _ ↦ 0) ht_pos hh_cont hh_deriv
  have heq : h t = 0 := by
    have hne : t - 0 ≠ 0 := sub_ne_zero.mpr ht_pos.ne'
    have h0 : h 0 = 0 := by simp [h, hδ0]
    field_simp [hne] at hu_eq; linarith only [hu_eq, h0]
  exact (mul_eq_zero.mp heq).resolve_right (Real.exp_ne_zero _)

/-- Global existence and uniqueness for the Bloch-sphere Kerr spin ODE `kerrSpinVF γ R` on `ℝ`
for any initial point `S₀` with `‖S₀‖ = R`. -/
theorem existsUnique_global_kerrSpin (γ R : ℝ) (S₀ : EuclideanSpace ℝ (Fin 3))
    (hS₀ : ‖S₀‖ = R) :
    ∃ S : ℝ → EuclideanSpace ℝ (Fin 3),
      S 0 = S₀ ∧ IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) ∧
      (∀ τ : ℝ, ‖S τ‖ = R) ∧
      ∀ T : ℝ → EuclideanSpace ℝ (Fin 3),
        T 0 = S₀ → IsIntegralCurve T (fun _ ↦ kerrSpinVF γ R) → T = S := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 (|R| + 1)
  have htrap (c T : ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 3)) (_ : 0 < T) (hδ0 : δ 0 = S₀)
      (hδ : ∀ t ∈ Ico 0 T, δ t ∈ univ ∧ HasDerivWithinAt δ (c • kerrSpinVF γ R (δ t)) (Ici 0) t) :
      ∀ t ∈ Ico 0 T, δ t ∈ K := fun t ht ↦ by
    have hsq := norm_sq_sub_radius_sq_zero_on_Ico (hδ0 ▸ hS₀) (fun s hs ↦ (hδ s hs).2) t ht
    have hnorm : ‖δ t‖ = |R| := (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
      (by rw [sq_abs]; linarith only [hsq])
    rw [mem_closedBall, dist_zero_right, hnorm]; linarith only
  obtain ⟨pf, hpf0, hpf_sol, hpf_uniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ ((contDiff_kerrSpinVF γ R).of_le (by simp)).contDiffOn (mem_univ S₀)
    (isCompact_closedBall 0 _) (subset_univ K)
    (fun T δ hT hδ0 hδ ↦ htrap 1 T δ hT hδ0 (by simpa [one_smul] using hδ))
  obtain ⟨pb, hpb0, hpb_sol, hpb_uniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ (((contDiff_kerrSpinVF γ R).neg).of_le (by simp)).contDiffOn (mem_univ S₀)
    (isCompact_closedBall 0 _) (subset_univ K)
    (fun T δ hT hδ0 hδ ↦ htrap (-1) T δ hT hδ0 (by simpa [neg_one_smul] using hδ))
  let S : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦ if 0 ≤ τ then pf τ else pb (-τ)
  have hS0 : S 0 = S₀ := by simp [S, hpf0]
  have hS_sol : IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) := fun τ ↦ by
    rcases lt_trichotomy τ 0 with hτ | rfl | hτ
    · have hrev : HasDerivAt (fun s ↦ pb (-s)) (kerrSpinVF γ R (pb (-τ))) τ := by
        convert (hpb_sol (-τ) (neg_nonneg.mpr hτ.le)).2.2.scomp τ (hasDerivAt_neg τ) using 1
        · funext s; rfl
        · rw [smul_neg, neg_smul, one_smul, neg_neg]
      rw [show S τ = pb (-τ) by simp [S, not_le.mpr hτ]]
      exact hrev.congr_of_eventuallyEq
        (Filter.mem_of_superset (Iio_mem_nhds hτ) fun s hs ↦ by simp [S, not_le.mpr hs])
    · have hright : HasDerivWithinAt S (kerrSpinVF γ R (S 0)) (Ici 0) 0 := by
        rw [hS0, ← hpf0]
        exact (hpf_sol 0 le_rfl).2.2.hasDerivWithinAt.congr
          (fun s hs ↦ by simp [S, mem_Ici.mp hs]) (by simp [S])
      have hleft : HasDerivWithinAt S (kerrSpinVF γ R (S 0)) (Iic 0) 0 := by
        have hpb_at0 : HasDerivAt pb (-kerrSpinVF γ R (pb (-0))) (-0) := by
          simpa using (hpb_sol 0 le_rfl).2.2
        have hrev : HasDerivWithinAt (fun s ↦ pb (-s)) (kerrSpinVF γ R (pb 0)) (Iic 0) 0 := by
          convert (hpb_at0.scomp 0 (hasDerivAt_neg (0 : ℝ))).hasDerivWithinAt using 1
          · funext s; rfl
          · rw [neg_zero, smul_neg, neg_smul, one_smul, neg_neg]
        rw [hS0, ← hpb0]
        refine hrev.congr (fun s hs ↦ ?_) (by simp [S, hpf0, hpb0])
        rcases eq_or_lt_of_le hs with rfl | hlt
        · simp [S, hpf0, hpb0]
        · simp [S, not_le.mpr hlt]
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · rw [show S τ = pf τ by simp [S, hτ.le]]
      exact (hpf_sol τ hτ.le).2.2.congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioi_mem_nhds hτ) fun s hs ↦ by simp [S, hs.le])
  refine ⟨S, hS0, hS_sol, fun τ ↦ norm_sq_eq_of_isIntegralCurve_kerrSpinVF hS_sol (hS0 ▸ hS₀) τ,
    fun T hT0 hT_sol ↦ funext fun τ ↦ ?_⟩
  rcases le_total 0 τ with hτ | hτ
  · rw [show S τ = pf τ by simp [S, hτ]]
    exact hpf_uniq T hT0 (fun s _ ↦ ⟨mem_univ _, (hT_sol s).hasDerivWithinAt⟩) hτ
  · have hT_neg := hpb_uniq (fun s ↦ T (-s)) (by simpa using hT0) fun s _ ↦ ⟨mem_univ _, by
      convert ((hT_sol (-s)).scomp s (hasDerivAt_neg s)).hasDerivWithinAt using 1
      · funext t; rfl
      · simp only [neg_one_smul]⟩
    rcases eq_or_lt_of_le hτ with rfl | hlt
    · rw [hT0, hS0]
    · rw [show S τ = pb (-τ) by simp [S, not_le.mpr hlt]]
      simpa using hT_neg (neg_nonneg.mpr hτ)

/-- Global uniqueness of polar ODE solutions on `ℝ` determined by `(η 0, θ 0, Z 0)`. -/
theorem kerrPolarODE_eq_of_init_eq {γ : ℝ} {η₁ θ₁ Z₁ η₂ θ₂ Z₂ : ℝ → ℝ}
    (hODE₁ : ∀ τ : ℝ, HasDerivAt η₁ (γ * Z₁ τ) τ ∧ HasDerivAt θ₁ (Z₁ τ) τ ∧
      HasDerivAt Z₁ ((kerrPolarToSpin γ (η₁ τ) (θ₁ τ)).2 + γ *
        ((kerrPolarToSpin γ (η₁ τ) (θ₁ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η₁ τ) (θ₁ τ)).2 ^ 2)) τ)
    (hODE₂ : ∀ τ : ℝ, HasDerivAt η₂ (γ * Z₂ τ) τ ∧ HasDerivAt θ₂ (Z₂ τ) τ ∧
      HasDerivAt Z₂ ((kerrPolarToSpin γ (η₂ τ) (θ₂ τ)).2 + γ *
        ((kerrPolarToSpin γ (η₂ τ) (θ₂ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η₂ τ) (θ₂ τ)).2 ^ 2)) τ)
    (hη : η₁ 0 = η₂ 0) (hθ : θ₁ 0 = θ₂ 0) (hZ : Z₁ 0 = Z₂ 0) :
    η₁ = η₂ ∧ θ₁ = θ₂ ∧ Z₁ = Z₂ := by
  let mkS (η θ Z : ℝ → ℝ) : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦
    !₂[(kerrPolarToSpin γ (η τ) (θ τ)).1, (kerrPolarToSpin γ (η τ) (θ τ)).2, Z τ]
  let S₁ := mkS η₁ θ₁ Z₁; let S₂ := mkS η₂ θ₂ Z₂; set R := ‖S₁ 0‖
  have hS_init : S₂ 0 = S₁ 0 := by simp [S₁, S₂, mkS, hη, hθ, hZ]
  have hcurve {η θ Z : ℝ → ℝ} (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧
      HasDerivAt θ (Z τ) τ ∧ HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 + (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
      (hnorm0 : ‖mkS η θ Z 0‖ = R) : IsIntegralCurve (mkS η θ Z) (fun _ ↦ kerrSpinVF γ R) :=
    fun τ ↦ by
      have hnorm : ‖mkS η θ Z τ‖ ^ 2 = R ^ 2 := by
        have h0 := norm_sq_eq_of_kerrPolarODE hODE 0 τ
        dsimp only at h0
        simpa only [mkS, hnorm0] using h0
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hnorm
      exact (hasDerivAt_kerrPolarToSpin (hODE τ).1 (hODE τ).2.1 (hODE τ).2.2).2
        (by simpa [mkS] using hnorm)
  obtain ⟨S, _, _, _, hS_uniq⟩ := existsUnique_global_kerrSpin γ R (S₁ 0) rfl
  have hS_eq : S₁ = S₂ := (hS_uniq S₁ rfl (hcurve hODE₁ rfl)).trans
    (hS_uniq S₂ hS_init (hcurve hODE₂ (by simp [S₁, R, mkS, hη, hθ, hZ]))).symm
  have hZ_eq : Z₁ = Z₂ := funext fun τ ↦ by
    simpa [S₁, S₂, mkS] using congrFun (congrArg (fun f t ↦ f t 2) hS_eq) τ
  have hθ_eq : θ₁ = θ₂ := fun_eq_of_hasDerivAt_eq (fun t ↦ (hODE₁ t).2.1)
    (fun t ↦ hZ_eq ▸ (hODE₂ t).2.1) hθ
  have hη_eq : η₁ = η₂ := fun_eq_of_hasDerivAt_eq (fun t ↦ (hODE₁ t).1)
    (fun t ↦ hZ_eq ▸ (hODE₂ t).1) hη
  exact ⟨hη_eq, hθ_eq, hZ_eq⟩

/-- Global existence and uniqueness for the Kerr polar ODE system on `ℝ` for arbitrary initial
conditions `(η₀, θ₀, Z₀)`. -/
theorem existsUnique_global_kerrPolarODE (γ η₀ θ₀ Z₀ : ℝ) :
    ∃ η θ Z : ℝ → ℝ,
      η 0 = η₀ ∧ θ 0 = θ₀ ∧ Z 0 = Z₀ ∧
      (∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
        HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
          ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
            (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ) ∧
      ∀ η' θ' Z' : ℝ → ℝ, η' 0 = η₀ → θ' 0 = θ₀ → Z' 0 = Z₀ →
        (∀ τ : ℝ, HasDerivAt η' (γ * Z' τ) τ ∧ HasDerivAt θ' (Z' τ) τ ∧
          HasDerivAt Z' ((kerrPolarToSpin γ (η' τ) (θ' τ)).2 + γ *
            ((kerrPolarToSpin γ (η' τ) (θ' τ)).1 ^ 2 +
              (kerrPolarToSpin γ (η' τ) (θ' τ)).2 ^ 2)) τ) →
        η' = η ∧ θ' = θ ∧ Z' = Z := by
  let S₀ : EuclideanSpace ℝ (Fin 3) :=
    !₂[(kerrPolarToSpin γ η₀ θ₀).1, (kerrPolarToSpin γ η₀ θ₀).2, Z₀]
  let R := Real.sqrt ((kerrPolarToSpin γ η₀ θ₀).1 ^ 2 + (kerrPolarToSpin γ η₀ θ₀).2 ^ 2 + Z₀ ^ 2)
  have hS₀ : ‖S₀‖ = R := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]; rfl
  obtain ⟨S, hS0, hS_sol, hS_norm, _⟩ := existsUnique_global_kerrSpin γ R S₀ hS₀
  let Z : ℝ → ℝ := fun τ ↦ S τ 2
  let θ : ℝ → ℝ := fun τ ↦ θ₀ + ∫ s in (0 : ℝ)..τ, Z s
  let η : ℝ → ℝ := fun τ ↦ η₀ + γ * ∫ s in (0 : ℝ)..τ, Z s
  have hZ_cont : Continuous Z :=
    (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2).continuous.comp hS_sol.continuous
  have hθ_d (τ : ℝ) : HasDerivAt θ (Z τ) τ := by
    simpa [θ] using (intervalIntegral.integral_hasDerivAt_right (hZ_cont.intervalIntegrable 0 τ)
      (hZ_cont.stronglyMeasurableAtFilter _ _) hZ_cont.continuousAt).const_add θ₀
  have hη_d (τ : ℝ) : HasDerivAt η (γ * Z τ) τ := by
    simpa [η] using ((intervalIntegral.integral_hasDerivAt_right (hZ_cont.intervalIntegrable 0 τ)
      (hZ_cont.stronglyMeasurableAtFilter _ _) hZ_cont.continuousAt).const_mul γ).const_add η₀
  let X_p : ℝ → ℝ := fun τ ↦ (kerrPolarToSpin γ (η τ) (θ τ)).1
  let Y_p : ℝ → ℝ := fun τ ↦ (kerrPolarToSpin γ (η τ) (θ τ)).2
  have hpos : 1 + γ ^ 2 ≠ 0 := by positivity
  have hXp_d (τ : ℝ) : HasDerivAt X_p (-Y_p τ * Z τ - γ * X_p τ * Z τ) τ := by
    convert (hasDerivAt_const τ (1 / (1 + γ ^ 2))).add
      ((hη_d τ).neg.exp.mul (hθ_d τ).cos) using 1
    · funext s; simp [X_p, kerrPolarToSpin_apply]
    · simp only [X_p, Y_p, kerrPolarToSpin_apply, Pi.neg_apply]; field_simp [hpos]; ring
  have hYp_d (τ : ℝ) : HasDerivAt Y_p (-Z τ + X_p τ * Z τ - γ * Y_p τ * Z τ) τ := by
    convert (hasDerivAt_const τ (-γ / (1 + γ ^ 2))).add
      ((hη_d τ).neg.exp.mul (hθ_d τ).sin) using 1
    · funext s; simp [Y_p, kerrPolarToSpin_apply]
    · simp only [X_p, Y_p, kerrPolarToSpin_apply, Pi.neg_apply]; field_simp [hpos]; ring
  have hcomp (i : Fin 3) (τ : ℝ) :
      HasDerivAt (fun s ↦ S s i) (kerrSpinVF γ R (S τ) i) τ :=
    (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt τ (hS_sol τ)
  let f : ℝ → ℝ := fun τ ↦ (X_p τ - S τ 0) ^ 2 + (Y_p τ - S τ 1) ^ 2
  have hf_d (τ : ℝ) : HasDerivAt f (-2 * γ * Z τ * f τ) τ := by
    have h0 := (hXp_d τ).sub (by simpa [kerrSpinVF_zero, Z] using hcomp 0 τ)
    have h1 := (hYp_d τ).sub (by simpa [kerrSpinVF_one, Z] using hcomp 1 τ)
    convert (h0.pow 2).add (h1.pow 2) using 1; simp only [f, Pi.sub_apply]; ring
  have hA_cont : Continuous (fun s ↦ 2 * γ * Z s) := continuous_const.mul hZ_cont
  let A : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, 2 * γ * Z s
  have hprod_d (τ : ℝ) : HasDerivAt (fun s ↦ f s * Real.exp (A s)) 0 τ := by
    have hA_d := intervalIntegral.integral_hasDerivAt_right (hA_cont.intervalIntegrable 0 τ)
      (hA_cont.stronglyMeasurableAtFilter _ _) hA_cont.continuousAt
    convert (hf_d τ).mul hA_d.exp using 1; ring
  have hXY_eq (τ : ℝ) : X_p τ = S τ 0 ∧ Y_p τ = S τ 1 := by
    have hc := is_const_of_deriv_eq_zero (fun t ↦ (hprod_d t).differentiableAt)
      (fun t ↦ (hprod_d t).deriv) τ 0
    have hf0 : f 0 = 0 := by simp [f, X_p, Y_p, η, θ, hS0, S₀]
    rw [hf0, zero_mul] at hc
    have hfz := (mul_eq_zero.mp hc).resolve_right (Real.exp_ne_zero _)
    have hsum := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hfz
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hsum.1), sub_eq_zero.mp (sq_eq_zero_iff.mp hsum.2)⟩
  have hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ := fun τ ↦ by
    refine ⟨hη_d τ, hθ_d τ, ?_⟩
    have hR_sq : R ^ 2 = S τ 0 ^ 2 + S τ 1 ^ 2 + S τ 2 ^ 2 := by
      have hnt := congrArg (· ^ 2) (hS_norm τ)
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hnt; exact hnt.symm
    have hk2 : kerrSpinVF γ R (S τ) 2 = Y_p τ + γ * (X_p τ ^ 2 + Y_p τ ^ 2) := by
      rw [kerrSpinVF_two, hR_sq, ← (hXY_eq τ).1, ← (hXY_eq τ).2]; ring
    exact (hcomp 2 τ).congr_deriv (by rw [hk2])
  exact ⟨η, θ, Z, by simp [η], by simp [θ], by simp [Z, hS0, S₀], hODE,
    fun η' θ' Z' hη'0 hθ'0 hZ'0 hODE' ↦ kerrPolarODE_eq_of_init_eq hODE' hODE
      (by simp [η, hη'0]) (by simp [θ, hθ'0]) (by simp [Z, hS0, S₀, hZ'0])⟩

/-- Time-reversal symmetry about a turning point `Z 0 = 0`: `η` and `θ` are even while `Z` is
odd in `τ`. -/
theorem kerrPolarODE_time_reversal {γ : ℝ} {η θ Z : ℝ → ℝ}
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hZ0 : Z 0 = 0) (τ : ℝ) :
    η (-τ) = η τ ∧ θ (-τ) = θ τ ∧ Z (-τ) = -Z τ := by
  let η₁ := fun t ↦ η (-t); let θ₁ := fun t ↦ θ (-t); let Z₁ := fun t ↦ -Z (-t)
  have hODE₁ : ∀ t : ℝ, HasDerivAt η₁ (γ * Z₁ t) t ∧ HasDerivAt θ₁ (Z₁ t) t ∧
      HasDerivAt Z₁ ((kerrPolarToSpin γ (η₁ t) (θ₁ t)).2 + γ *
        ((kerrPolarToSpin γ (η₁ t) (θ₁ t)).1 ^ 2 +
          (kerrPolarToSpin γ (η₁ t) (θ₁ t)).2 ^ 2)) t := fun t ↦ by
    refine ⟨?_, ?_, ?_⟩
    · convert (hODE (-t)).1.scomp t (hasDerivAt_neg t) using 1
      · funext s; rfl
      · dsimp [Z₁]; ring
    · convert (hODE (-t)).2.1.scomp t (hasDerivAt_neg t) using 1
      · funext s; rfl
      · dsimp [Z₁]; ring
    · convert ((hODE (-t)).2.2.scomp t (hasDerivAt_neg t)).neg using 1
      · funext s; rfl
      · dsimp [η₁, θ₁]; ring
  obtain ⟨hη_eq, hθ_eq, hZ_eq⟩ := kerrPolarODE_eq_of_init_eq hODE₁ hODE
    (by simp [η₁]) (by simp [θ₁]) (by simp [Z₁, hZ0])
  exact ⟨congrFun hη_eq τ, congrFun hθ_eq τ,
    by have h := congrFun hZ_eq τ; dsimp [Z₁] at h; linarith only [h]⟩

private lemma eventually_pos_of_deriv_pos_zero {Z θ : ℝ → ℝ} {θ₀ dZ : ℝ}
    (hZ0 : Z 0 = 0) (hZd : HasDerivAt Z dZ 0) (hdZ : 0 < dZ)
    (hθ0 : θ 0 = θ₀) (hθd : ∀ t : ℝ, HasDerivAt θ (Z t) t) :
    ∃ δ > 0, ∀ τ ∈ Set.Ioo 0 δ, 0 < Z τ ∧ θ₀ < θ τ := by
  have htend : Tendsto (fun τ ↦ (τ - 0)⁻¹ • (Z τ - Z 0)) (𝓝[≠] 0) (𝓝 dZ) :=
    hasDerivAt_iff_tendsto_slope.mp hZd
  have hpos_ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < Z τ := by
    have hmem := (htend.mono_left
      (nhdsWithin_mono 0 fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ hx.ne')).eventually (Ioi_mem_nhds hdZ)
    filter_upwards [hmem, self_mem_nhdsWithin] with τ hslope hτ_pos
    have hgt : 0 < τ := hτ_pos
    simp only [sub_zero, smul_eq_mul, hZ0] at hslope
    simpa [mul_inv_cancel_left₀ hgt.ne'] using mul_pos hgt hslope
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := hpos_ev
  refine ⟨δ, hδ_pos, fun τ hτ ↦ ?_⟩
  have hZ_pos : ∀ t ∈ Ioo 0 δ, 0 < Z t := fun t ht ↦
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2) ht.1
  have hmono : StrictMonoOn θ (Ico 0 δ) := strictMonoOn_of_deriv_pos (convex_Ico 0 δ)
    (fun t _ ↦ (hθd t).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [interior_Ico] at ht; rw [(hθd t).deriv]; exact hZ_pos t ht
  exact ⟨hZ_pos τ hτ, hθ0 ▸ hmono ⟨le_rfl, hδ_pos⟩ ⟨hτ.1.le, hτ.2⟩ hτ.1⟩

/-- Emergence into the northern (`Z > 0`, `θ > θ₀`) or southern (`Z < 0`, `θ < θ₀`) hemisphere
from a turning point `Z 0 = 0`, determined by the sign of `deriv (kerrPotential γ ξ) θ₀`. -/
theorem kerrPolarODE_emerge_hemisphere {γ θ₀ : ℝ} {η θ Z : ℝ → ℝ}
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hZ0 : Z 0 = 0) (hθ0 : θ 0 = θ₀) :
    let ξ := kerrConservedXi γ (η 0) θ₀
    (deriv (kerrPotential γ ξ) θ₀ < 0 →
      0 < deriv Z 0 ∧ ∃ δ > 0, ∀ τ ∈ Set.Ioo 0 δ, 0 < Z τ ∧ θ₀ < θ τ) ∧
    (0 < deriv (kerrPotential γ ξ) θ₀ →
      deriv Z 0 < 0 ∧ ∃ δ > 0, ∀ τ ∈ Set.Ioo 0 δ, Z τ < 0 ∧ θ τ < θ₀) := by
  intro ξ
  have hZd := hasDerivAt_Z_of_kerrPolarODE hODE 0
  have hZd_val : deriv Z 0 = -(1 / 2) * deriv (kerrPotential γ ξ) θ₀ := by rw [hZd.deriv, hθ0]
  refine ⟨fun hneg ↦ ?_, fun hpos_U ↦ ?_⟩
  · have hpos : 0 < deriv Z 0 := by rw [hZd_val]; linarith only [hneg]
    exact ⟨hpos, eventually_pos_of_deriv_pos_zero hZ0 (hZd.deriv ▸ hZd) hpos hθ0
      (fun t ↦ (hODE t).2.1)⟩
  · have hneg : deriv Z 0 < 0 := by rw [hZd_val]; linarith only [hpos_U]
    obtain ⟨δ, hδ_pos, hδ⟩ := eventually_pos_of_deriv_pos_zero (Z := fun t ↦ -Z t)
      (θ := fun t ↦ -θ t) (θ₀ := -θ₀) (by simp [hZ0]) (hZd.deriv ▸ hZd).neg (neg_pos.mpr hneg)
      (by simp [hθ0]) (fun t ↦ (hODE t).2.1.neg)
    exact ⟨hneg, δ, hδ_pos, fun τ hτ ↦
      ⟨by linarith only [(hδ τ hτ).1], by linarith only [(hδ τ hτ).2]⟩⟩

/-! ### 2. Implicit Quadrature `\eqref{J7}` -/

/-- Implicit quadrature `\eqref{J7}` away from turning points:
`τ₂ - τ₁ = σ * ∫ θ' in (θ τ₁)..(θ τ₂), 1 / √(R² - U_ξ(θ'))`. -/
theorem kerrImplicitIntegral_eq_sub {γ ξ R τ₁ τ₂ σ : ℝ} {θ : ℝ → ℝ}
    (hτ : τ₁ ≤ τ₂) (hσ : σ ∈ ({1, -1} : Set ℝ))
    (hθ : ∀ t ∈ Set.Icc τ₁ τ₂,
      HasDerivAt θ (σ * Real.sqrt (R ^ 2 - kerrPotential γ ξ (θ t))) t ∧
        kerrPotential γ ξ (θ t) < R ^ 2) :
    τ₂ - τ₁ =
      σ * ∫ θ' in θ τ₁..θ τ₂, 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ') := by
  let f : ℝ → ℝ := fun t ↦ σ * Real.sqrt (R ^ 2 - kerrPotential γ ξ (θ t))
  let g : ℝ → ℝ := fun θ' ↦ 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ')
  have hθ_uIcc : ∀ t ∈ uIcc τ₁ τ₂, HasDerivAt θ (f t) t := by
    rw [uIcc_of_le hτ]; exact fun t ht ↦ (hθ t ht).1
  have hf_cont : ContinuousOn f (uIcc τ₁ τ₂) := continuousOn_const.mul
    ((continuousOn_const.sub ((contDiff_kerrPotential γ ξ).continuous.comp_continuousOn
      fun t ht ↦ (hθ_uIcc t ht).continuousAt.continuousWithinAt)).sqrt)
  have hg_cont : ContinuousOn g (θ '' uIcc τ₁ τ₂) := by
    refine continuousOn_const.div
      ((continuousOn_const.sub (contDiff_kerrPotential γ ξ).continuous.continuousOn).sqrt) ?_
    rintro θ' ⟨t, ht, rfl⟩
    rw [uIcc_of_le hτ] at ht
    exact (Real.sqrt_pos.mpr (sub_pos.mpr (hθ t ht).2)).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv' hθ_uIcc hf_cont hg_cont
  have hLHS : (∫ t in τ₁..τ₂, (g ∘ θ) t * f t) = ∫ _ in τ₁..τ₂, σ := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hτ] at ht
    have hsq_ne := (Real.sqrt_pos.mpr (sub_pos.mpr (hθ t ht).2)).ne'
    simp only [Function.comp_apply, g, f]; field_simp [hsq_ne]
  rw [hLHS, intervalIntegral.integral_const, smul_eq_mul] at hsub
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  calc τ₂ - τ₁ = (σ * σ) * (τ₂ - τ₁) := by rw [hσ_sq, one_mul]
    _ = σ * ((τ₂ - τ₁) * σ) := by ring
    _ = σ * ∫ θ' in θ τ₁..θ τ₂, g θ' := by rw [hsub]

private lemma continuous_deriv_kerrPotential (γ ξ : ℝ) :
    Continuous (deriv (kerrPotential γ ξ)) := by
  have hfn : deriv (kerrPotential γ ξ) = fun θ ↦ -2 * Real.exp (-kerrEta γ ξ θ) *
      (γ * Real.exp (-kerrEta γ ξ θ) + Real.sin (θ + 2 * kerrBeta γ)) :=
    funext (deriv_kerrPotential γ ξ)
  rw [hfn]
  have hη : Continuous (kerrEta γ ξ) := by
    have : kerrEta γ ξ = fun θ ↦ γ * (θ + kerrBeta γ) + ξ := funext (kerrEta_apply γ ξ)
    rw [this]; fun_prop
  fun_prop

private lemma continuous_secondDeriv_kerrPotential (γ ξ : ℝ) :
    Continuous (deriv (deriv (kerrPotential γ ξ))) := by
  have hfn : deriv (deriv (kerrPotential γ ξ)) = fun θ ↦ 2 * Real.exp (-kerrEta γ ξ θ) *
      (2 * γ ^ 2 * Real.exp (-kerrEta γ ξ θ) +
        γ * Real.sin (θ + 2 * kerrBeta γ) - Real.cos (θ + 2 * kerrBeta γ)) :=
    funext fun θ ↦ (hasDerivAt_deriv_kerrPotential γ ξ θ).deriv
  rw [hfn]
  have hη : Continuous (kerrEta γ ξ) := by
    have : kerrEta γ ξ = fun θ ↦ γ * (θ + kerrBeta γ) + ξ := funext (kerrEta_apply γ ξ)
    rw [this]; fun_prop
  fun_prop

private lemma strictMono_or_anti_of_kerrSqrtODE {γ ξ R a b σ : ℝ} {θ : ℝ → ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hpot : ∀ t ∈ Set.Ioo a b, kerrPotential γ ξ (θ t) < R ^ 2)
    (hθ : ∀ t ∈ Set.Icc a b,
      HasDerivAt θ (σ * Real.sqrt (R ^ 2 - kerrPotential γ ξ (θ t))) t) :
    (σ = 1 ∧ StrictMonoOn θ (Icc a b)) ∨ (σ = -1 ∧ StrictAntiOn θ (Icc a b)) := by
  have hcont : ContinuousOn θ (Icc a b) := fun t ht ↦
    (hθ t ht).continuousAt.continuousWithinAt
  rcases hσ with rfl | rfl
  · left; refine ⟨rfl, strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun t ht ↦ ?_⟩
    rw [(hθ t (interior_subset ht)).deriv, one_mul]
    rw [interior_Icc] at ht; exact Real.sqrt_pos.mpr (sub_pos.mpr (hpot t ht))
  · right; refine ⟨rfl, strictAntiOn_of_deriv_neg (convex_Icc a b) hcont fun t ht ↦ ?_⟩
    rw [(hθ t (interior_subset ht)).deriv]
    rw [interior_Icc] at ht
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr (hpot t ht)))

private lemma deriv_kerrPotential_ne_zero_at_right_turning {γ ξ R τ σ : ℝ} {θ : ℝ → ℝ}
    (hτ : 0 < τ) (hσ : σ = 1 ∨ σ = -1)
    (hpot : ∀ t ∈ Set.Ioo 0 τ, kerrPotential γ ξ (θ t) < R ^ 2)
    (hpotτ : kerrPotential γ ξ (θ τ) = R ^ 2)
    (hθ : ∀ t ∈ Set.Icc 0 τ,
      HasDerivAt θ (σ * Real.sqrt (R ^ 2 - kerrPotential γ ξ (θ t))) t) :
    deriv (kerrPotential γ ξ) (θ τ) ≠ 0 := by
  intro hzero
  have hθ_strict := strictMono_or_anti_of_kerrSqrtODE hσ hpot hθ
  let a := min (θ 0) (θ τ); let b := max (θ 0) (θ τ)
  have hmem_ab : ∀ t ∈ Icc 0 τ, θ t ∈ Icc a b := fun t ht ↦ by
    rcases hθ_strict with ⟨_, hm⟩ | ⟨_, ha⟩
    · exact ⟨(min_le_left _ _).trans (hm.monotoneOn ⟨le_rfl, hτ.le⟩ ht ht.1),
        (hm.monotoneOn ht ⟨hτ.le, le_rfl⟩ ht.2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (ha.antitoneOn ht ⟨hτ.le, le_rfl⟩ ht.2),
        (ha.antitoneOn ⟨le_rfl, hτ.le⟩ ht ht.1).trans (le_max_left _ _)⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image
    ((continuous_secondDeriv_kerrPotential γ ξ).abs.continuousOn : ContinuousOn _ (Icc a b))
  let M := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hdiff_bound : ∀ t ∈ Icc 0 τ,
      R ^ 2 - kerrPotential γ ξ (θ t) ≤ M * (θ τ - θ t) ^ 2 := fun t ht ↦ by
    have hsub : uIcc (θ t) (θ τ) ⊆ Icc a b :=
      uIcc_subset_Icc (hmem_ab t ht) (hmem_ab τ ⟨hτ.le, le_rfl⟩)
    have hd_bdd : ∀ c ∈ uIcc (θ t) (θ τ),
        ‖deriv (kerrPotential γ ξ) c‖ ≤ M * |θ t - θ τ| := fun c hc ↦ by
      have hc_bound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
        (f := deriv (kerrPotential γ ξ)) (f' := deriv (deriv (kerrPotential γ ξ)))
        (C := M) (fun u _ ↦ ((hasDerivAt_deriv_kerrPotential γ ξ u).deriv ▸
          hasDerivAt_deriv_kerrPotential γ ξ u).hasDerivWithinAt)
        (fun u hu ↦ by
          simpa only [Real.norm_eq_abs] using (hM₀ ⟨u, hu, rfl⟩).trans (le_max_left M₀ 0))
        (convex_Icc a b) (hsub hc) (hmem_ab τ ⟨hτ.le, le_rfl⟩)
      have hc_dist : |θ τ - c| ≤ |θ t - θ τ| := by
        rw [abs_sub_comm (θ τ) c]; rw [mem_uIcc] at hc
        rw [abs_le]; rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith only [h1, neg_le_abs (θ t - θ τ)],
            by linarith only [h2, abs_nonneg (θ t - θ τ)]⟩
        · exact ⟨by linarith only [h1, abs_nonneg (θ t - θ τ)],
            by linarith only [h2, le_abs_self (θ t - θ τ)]⟩
      simp only [hzero, Real.norm_eq_abs, zero_sub, abs_neg] at hc_bound
      rw [Real.norm_eq_abs]
      exact hc_bound.trans (mul_le_mul_of_nonneg_left hc_dist hM_nn)
    have hU_bound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := kerrPotential γ ξ) (f' := deriv (kerrPotential γ ξ))
      (C := M * |θ t - θ τ|) (fun u _ ↦ ((hasDerivAt_kerrPotential γ ξ u).deriv ▸
        hasDerivAt_kerrPotential γ ξ u).hasDerivWithinAt)
      hd_bdd (convex_uIcc _ _) right_mem_uIcc left_mem_uIcc
    rw [hpotτ, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (θ t) (θ τ),
      abs_sub_comm (kerrPotential γ ξ (θ t)) (R ^ 2)] at hU_bound
    calc R ^ 2 - kerrPotential γ ξ (θ t)
        ≤ |R ^ 2 - kerrPotential γ ξ (θ t)| := le_abs_self _
      _ ≤ M * |θ τ - θ t| * |θ τ - θ t| := hU_bound
      _ = M * (θ τ - θ t) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  let c := Real.sqrt M; let w : ℝ → ℝ := fun t ↦ σ * (θ τ - θ t)
  have hw_nn : ∀ t ∈ Icc 0 τ, 0 ≤ w t := fun t ht ↦ by
    rcases hθ_strict with ⟨rfl, hm⟩ | ⟨rfl, ha⟩
    · have := hm.monotoneOn ht ⟨hτ.le, le_rfl⟩ ht.2; dsimp [w]; linarith only [this]
    · have := ha.antitoneOn ht ⟨hτ.le, le_rfl⟩ ht.2; dsimp [w]; linarith only [this]
  have hw_deriv : ∀ t ∈ Icc 0 τ,
      HasDerivAt w (-Real.sqrt (R ^ 2 - kerrPotential γ ξ (θ t))) t := fun t ht ↦ by
    have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    refine (((hasDerivAt_const t (θ τ)).sub (hθ t ht)).const_mul σ).congr_deriv ?_
    calc σ * (0 - σ * Real.sqrt (R ^ 2 - kerrPotential γ ξ (θ t)))
        = -(σ * σ) * Real.sqrt (R ^ 2 - kerrPotential γ ξ (θ t)) := by ring
      _ = -Real.sqrt (R ^ 2 - kerrPotential γ ξ (θ t)) := by rw [hσ_sq]; ring
  let u : ℝ → ℝ := fun t ↦ w t * Real.exp (c * t)
  have hu_cont : ContinuousOn u (Icc 0 τ) := fun t ht ↦
    ((hw_deriv t ht).continuousAt.mul
      ((continuous_const.mul continuous_id).rexp.continuousAt)).continuousWithinAt
  have hu_mono : MonotoneOn u (Icc 0 τ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 τ) hu_cont
      (fun t ht ↦ ((hw_deriv t (interior_subset ht)).mul
        (((hasDerivAt_id t).const_mul c).exp)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht_icc := interior_subset ht
    have hud := (hw_deriv t ht_icc).mul (by simpa using ((hasDerivAt_id t).const_mul c).exp)
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hsqrt_le : Real.sqrt (R ^ 2 - kerrPotential γ ξ (θ t)) ≤ c * w t := by
      have hsq := Real.sqrt_le_sqrt (hdiff_bound t ht_icc)
      rw [Real.sqrt_mul hM_nn, Real.sqrt_sq_eq_abs] at hsq
      have habs : |θ τ - θ t| = w t := by
        rw [← abs_of_nonneg (hw_nn t ht_icc)]; dsimp only [w]; rw [abs_mul, hσ_abs, one_mul]
      dsimp only [c]; rwa [habs] at hsq
    have hu_eq : u = w * fun s ↦ Real.exp (c * s) := rfl
    rw [hu_eq, hud.deriv]
    calc -Real.sqrt (R ^ 2 - kerrPotential γ ξ (θ t)) * Real.exp (c * t) +
          w t * (Real.exp (c * t) * c)
        = (c * w t - Real.sqrt (R ^ 2 - kerrPotential γ ξ (θ t))) * Real.exp (c * t) := by ring
      _ ≥ 0 := mul_nonneg (by linarith only [hsqrt_le]) (Real.exp_pos _).le
  have hu_half : u (τ / 2) ≤ u τ := hu_mono
    ⟨by linarith only [hτ], by linarith only [hτ]⟩ ⟨hτ.le, le_rfl⟩ (by linarith only [hτ])
  have hu_τ : u τ = 0 := by simp [u, w]
  rw [hu_τ] at hu_half
  have hw0 : w (τ / 2) = 0 := le_antisymm
    (nonpos_of_mul_nonpos_left hu_half (Real.exp_pos _))
    (hw_nn (τ / 2) ⟨by linarith only [hτ], by linarith only [hτ]⟩)
  have hθ_eq : θ (τ / 2) = θ τ := by
    rcases hσ with rfl | rfl <;> simp [w] at hw0 <;> linarith only [hw0]
  have hlt := hpot (τ / 2) ⟨by linarith only [hτ], by linarith only [hτ]⟩
  rw [hθ_eq, hpotτ] at hlt; exact lt_irrefl _ hlt

private lemma kerrImplicitIntegral_left_half {γ ξ R m σ θ₀ : ℝ} {θ : ℝ → ℝ}
    (hm : 0 < m) (hσ : σ = 1 ∨ σ = -1) (hθ0 : θ 0 = θ₀)
    (hpot0 : kerrPotential γ ξ θ₀ = R ^ 2) (hderiv0 : deriv (kerrPotential γ ξ) θ₀ ≠ 0)
    (hpot : ∀ t ∈ Set.Ioc 0 m, kerrPotential γ ξ (θ t) < R ^ 2)
    (hθ : ∀ t ∈ Set.Icc 0 m,
      HasDerivAt θ (σ * Real.sqrt (R ^ 2 - kerrPotential γ ξ (θ t))) t) :
    IntervalIntegrable (fun θ' ↦ 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ'))
      MeasureTheory.volume θ₀ (θ m) ∧
    m = σ * ∫ θ' in θ₀..θ m, 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ') := by
  let g : ℝ → ℝ := fun θ' ↦ 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ')
  have hθ_cont : ContinuousOn θ (Icc 0 m) := fun t ht ↦
    (hθ t ht).continuousAt.continuousWithinAt
  have hθ_strict := strictMono_or_anti_of_kerrSqrtODE hσ
    (fun t ht ↦ hpot t ⟨ht.1, ht.2.le⟩) hθ
  have hsign : 0 < σ * (θ m - θ₀) := by
    rcases hθ_strict with ⟨rfl, hmono⟩ | ⟨rfl, hanti⟩
    · have := hθ0 ▸ hmono ⟨le_rfl, hm.le⟩ ⟨hm.le, le_rfl⟩ hm; linarith only [this]
    · have := hθ0 ▸ hanti ⟨le_rfl, hm.le⟩ ⟨hm.le, le_rfl⟩ hm; linarith only [this]
  have hpot_uIcc_ne : ∀ θ' ∈ uIcc θ₀ (θ m), θ' ≠ θ₀ → kerrPotential γ ξ θ' < R ^ 2 := by
    intro θ' hθ' hne
    have hθ'0 : θ' ∈ uIcc (θ 0) (θ m) := hθ0 ▸ hθ'
    obtain ⟨t, ht_icc, rfl⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le hm.le]) hθ'0
    rw [uIcc_of_le hm.le] at ht_icc
    have ht_ne : t ≠ 0 := fun h ↦ hne (by subst h; exact hθ0)
    exact hpot t ⟨lt_of_le_of_ne ht_icc.1 ht_ne.symm, ht_icc.2⟩
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_deriv_neg : σ * deriv (kerrPotential γ ξ) θ₀ < 0 := by
    let φ : ℝ → ℝ := fun s ↦ kerrPotential γ ξ (θ₀ + σ * s)
    have hφ_d : HasDerivAt φ (σ * deriv (kerrPotential γ ξ) θ₀) 0 := by
      have hd := (hasDerivAt_kerrPotential γ ξ (θ₀ + σ * 0)).comp (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add θ₀)
      rw [mul_zero, add_zero] at hd
      convert hd using 1
      · funext s; simp [φ]
      · rw [(hasDerivAt_kerrPotential γ ξ θ₀).deriv]; ring
    have htend : Tendsto (fun s ↦ (s - 0)⁻¹ • (φ s - φ 0)) (𝓝[≠] 0)
        (𝓝 (σ * deriv (kerrPotential γ ξ) θ₀)) := hasDerivAt_iff_tendsto_slope.mp hφ_d
    have hle : σ * deriv (kerrPotential γ ξ) θ₀ ≤ 0 := by
      refine le_of_tendsto
        (htend.mono_left (nhdsWithin_mono 0 fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ hx.ne')) ?_
      have hs_top : σ * (θ m - θ₀) > 0 := hsign
      filter_upwards [Ioo_mem_nhdsGT hs_top] with s hs
      have hmem : θ₀ + σ * s ∈ uIcc θ₀ (θ m) := by
        rw [mem_uIcc]; rcases hσ with rfl | rfl
        · left; exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
        · right; exact ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
      have hlt := hpot_uIcc_ne (θ₀ + σ * s) hmem (by
        intro h; have : σ * s = 0 := by linarith only [h]
        rcases hσ with rfl | rfl <;> linarith only [this, hs.1])
      simp only [smul_eq_mul, sub_zero, φ, mul_zero, add_zero, hpot0]
      exact (mul_neg_of_pos_of_neg (inv_pos.mpr hs.1) (sub_neg.mpr hlt)).le
    have hne0 : σ * deriv (kerrPotential γ ξ) θ₀ ≠ 0 :=
      mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hderiv0
    exact lt_of_le_of_ne hle hne0
  have hU'_cont : Continuous (fun u ↦ σ * deriv (kerrPotential γ ξ) u) :=
    continuous_const.mul (continuous_deriv_kerrPotential γ ξ)
  have hev := (hU'_cont.continuousAt (x := θ₀)).tendsto.eventually
    (Iio_mem_nhds (by linarith only [hσ_deriv_neg] :
      σ * deriv (kerrPotential γ ξ) θ₀ < σ * deriv (kerrPotential γ ξ) θ₀ / 2))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hev
  have hlen_pos : 0 < |θ m - θ₀| := by
    have : θ m - θ₀ ≠ 0 := fun h ↦ by rw [h, mul_zero] at hsign; exact lt_irrefl _ hsign
    exact abs_pos.mpr this
  let δ := min (δ₀ / 2) (|θ m - θ₀| / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hlen_pos)
  let c := -(σ * deriv (kerrPotential γ ξ) θ₀) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith only [hσ_deriv_neg]
  let θ₁ := θ₀ + σ * δ
  have hθ₁_mem : (σ = 1 ∧ θ₀ < θ₁ ∧ θ₁ < θ m) ∨ (σ = -1 ∧ θ m < θ₁ ∧ θ₁ < θ₀) := by
    have hδ_le : δ ≤ |θ m - θ₀| / 2 := min_le_right _ _
    rcases hθ_strict with ⟨rfl, hmono⟩ | ⟨rfl, hanti⟩
    · have hlt := hθ0 ▸ hmono ⟨le_rfl, hm.le⟩ ⟨hm.le, le_rfl⟩ hm
      rw [abs_of_pos (sub_pos.mpr hlt)] at hδ_le
      left; exact ⟨rfl, by dsimp [θ₁]; linarith only [hδ_pos],
        by dsimp [θ₁]; linarith only [hδ_le, hlt]⟩
    · have hlt := hθ0 ▸ hanti ⟨le_rfl, hm.le⟩ ⟨hm.le, le_rfl⟩ hm
      rw [abs_of_neg (sub_neg.mpr hlt)] at hδ_le
      right; exact ⟨rfl, by dsimp [θ₁]; linarith only [hδ_le, hlt],
        by dsimp [θ₁]; linarith only [hδ_pos]⟩
  have hlower : ∀ θ' ∈ uIcc θ₀ θ₁, c * |θ' - θ₀| ≤ R ^ 2 - kerrPotential γ ξ θ' := by
    intro θ' hθ'
    rcases eq_or_ne θ' θ₀ with rfl | hne
    · rw [sub_self, abs_zero, mul_zero, hpot0, sub_self]
    let s := σ * (θ' - θ₀)
    have hs_mem : 0 < s ∧ s ≤ δ := by
      rw [mem_uIcc] at hθ'
      rcases hθ' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hσ with rfl | rfl <;> dsimp [s, θ₁] at *
      · exact ⟨by linarith only [lt_of_le_of_ne h1 (Ne.symm hne)], by linarith only [h2]⟩
      · exfalso; linarith only [h1, h2, hδ_pos]
      · exfalso; linarith only [h1, h2, hδ_pos]
      · exact ⟨by linarith only [lt_of_le_of_ne h2 hne], by linarith only [h1]⟩
    have hθ'eq : θ₀ + σ * s = θ' := by
      calc θ₀ + σ * (σ * (θ' - θ₀)) = θ₀ + (σ * σ) * (θ' - θ₀) := by ring
        _ = θ' := by rw [hσ_sq, one_mul]; ring
    have hs_abs : |θ' - θ₀| = s := by
      rw [← abs_of_pos hs_mem.1]; dsimp [s]; rw [abs_mul, hσ_abs, one_mul]
    obtain ⟨u, hu, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun t ↦ kerrPotential γ ξ (θ₀ + σ * t))
      (fun t ↦ σ * deriv (kerrPotential γ ξ) (θ₀ + σ * t)) hs_mem.1
      ((contDiff_kerrPotential γ ξ).continuous.comp
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
      fun t _ ↦ by
        convert (hasDerivAt_kerrPotential γ ξ (θ₀ + σ * t)).comp t
          (((hasDerivAt_id t).const_mul σ).const_add θ₀) using 1
        · funext r; rfl
        · rw [(hasDerivAt_kerrPotential γ ξ _).deriv]; ring
    have hdist : dist (θ₀ + σ * u) θ₀ < δ₀ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, hσ_abs, one_mul, abs_of_pos hu.1]
      have : δ ≤ δ₀ / 2 := min_le_left _ _
      linarith only [hu.2, hs_mem.2, this, hδ₀_pos]
    have hbound : σ * deriv (kerrPotential γ ξ) (θ₀ + σ * u) < -c := by
      simpa [c, neg_div] using hδ₀ hdist
    rw [mul_zero, add_zero, hθ'eq, hpot0, sub_zero, eq_div_iff hs_mem.1.ne'] at hslope
    have hmul := mul_le_mul_of_nonneg_right hbound.le hs_mem.1.le
    rw [hs_abs]; linarith only [hslope, hmul]
  have hg_int1 : IntervalIntegrable g MeasureTheory.volume θ₀ θ₁ := by
    let maj : ℝ → ℝ := fun θ' ↦ (1 / Real.sqrt c) * |θ' - θ₀| ^ (-(1 / 2 : ℝ))
    have hmaj_int : IntervalIntegrable maj MeasureTheory.volume θ₀ θ₁ := by
      rcases hσ with rfl | rfl
      · have hr : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) MeasureTheory.volume
            0 (θ₁ - θ₀) := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have hr' := (hr.comp_sub_right θ₀).const_mul (1 / Real.sqrt c)
        simp only [zero_add, sub_add_cancel] at hr'
        refine hr'.congr fun θ' hθ' ↦ ?_
        rw [uIoc_of_le (by dsimp [θ₁]; linarith only [hδ_pos])] at hθ'
        simp [maj, abs_of_pos (sub_pos.mpr hθ'.1)]
      · have hr : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) MeasureTheory.volume
            0 (θ₀ - θ₁) := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have hr' := (hr.comp_sub_left θ₀).const_mul (1 / Real.sqrt c)
        simp only [sub_zero, sub_sub_cancel] at hr'
        refine hr'.congr fun θ' hθ' ↦ ?_
        rw [uIoc_of_ge (by dsimp [θ₁]; linarith only [hδ_pos])] at hθ'
        simp [maj, abs_of_nonpos (sub_nonpos.mpr hθ'.2)]
    have hg_meas : MeasureTheory.AEStronglyMeasurable g
        (MeasureTheory.volume.restrict (uIoc θ₀ θ₁)) :=
      (((continuous_const (y := R ^ 2)).sub
        (contDiff_kerrPotential γ ξ).continuous).sqrt).measurable.inv.aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun x ↦ by simp [g, one_div])
    refine hmaj_int.mono_fun hg_meas ?_
    have hne_ae : ∀ᵐ θ' ∂MeasureTheory.volume, θ' ≠ θ₀ :=
      MeasureTheory.ae_iff.mpr (by simp)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
      MeasureTheory.ae_restrict_of_ae hne_ae] with θ' hθ' hne0
    have hpos_d : 0 < c * |θ' - θ₀| := mul_pos hc_pos (abs_pos.mpr (sub_ne_zero.mpr hne0))
    have hdiv := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpos_d)
      (Real.sqrt_le_sqrt (hlower θ' (uIoc_subset_uIcc hθ')))
    have hrew : 1 / Real.sqrt (c * |θ' - θ₀|) = maj θ' := by
      rw [Real.sqrt_mul hc_pos.le, Real.sqrt_eq_rpow |θ' - θ₀|, one_div, mul_inv,
        ← Real.rpow_neg (abs_nonneg _)]
      simp only [maj, one_div]
    have hg_nn : 0 ≤ g θ' := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hg_nn, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hrew ▸ hdiv
  have hg_int2 : IntervalIntegrable g MeasureTheory.volume θ₁ (θ m) := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div
      ((continuousOn_const.sub (contDiff_kerrPotential γ ξ).continuous.continuousOn).sqrt) ?_)
    intro θ' hθ'
    have hθ'mem : θ' ∈ uIcc θ₀ (θ m) := by
      rw [mem_uIcc] at hθ' ⊢
      rcases hθ₁_mem with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> rcases hθ' with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · left; exact ⟨by linarith only [h1, a1], a2⟩
      · exfalso; linarith only [a1, a2, h2]
      · exfalso; linarith only [a1, a2, h1]
      · right; exact ⟨a1, by linarith only [h2, a2]⟩
    have hθ'ne : θ' ≠ θ₀ := by
      intro h; subst h; rw [mem_uIcc] at hθ'
      rcases hθ₁_mem with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> rcases hθ' with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
        linarith only [h1, h2, a1, a2]
    exact (Real.sqrt_pos.mpr (sub_pos.mpr (hpot_uIcc_ne θ' hθ'mem hθ'ne))).ne'
  have hg_int := hg_int1.trans hg_int2
  refine ⟨hg_int, ?_⟩
  let h : ℝ → ℝ := fun x ↦ σ * ∫ θ' in x..θ m, g θ'
  have hh_cont : ContinuousOn h (uIcc θ₀ (θ m)) := by
    have hrew : h = fun x ↦ (-σ) * ∫ θ' in θ m..x, g θ' := funext fun x ↦ by
      dsimp only [h]; rw [intervalIntegral.integral_symm (θ m) x]; ring
    rw [hrew]
    exact continuousOn_const.mul
      (intervalIntegral.continuousOn_primitive_interval' hg_int right_mem_uIcc)
  have htend_θ : Tendsto θ (𝓝[>] 0) (𝓝[uIcc θ₀ (θ m)] θ₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc := hθ_cont 0 ⟨le_rfl, hm.le⟩
      have hnhds : Icc 0 m ∈ 𝓝[>] (0 : ℝ) := mem_of_superset (Ioo_mem_nhdsGT hm) Ioo_subset_Icc_self
      simpa [hθ0] using
        hc.tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hnhds))
    · filter_upwards [Ioo_mem_nhdsGT hm] with ε hε
      rw [mem_uIcc]
      rcases hθ_strict with ⟨_, hmono⟩ | ⟨_, hanti⟩
      · left; exact ⟨hθ0 ▸ hmono.monotoneOn ⟨le_rfl, hm.le⟩ ⟨hε.1.le, hε.2.le⟩ hε.1.le,
          hmono.monotoneOn ⟨hε.1.le, hε.2.le⟩ ⟨hm.le, le_rfl⟩ hε.2.le⟩
      · right; exact ⟨hanti.antitoneOn ⟨hε.1.le, hε.2.le⟩ ⟨hm.le, le_rfl⟩ hε.2.le,
          hθ0 ▸ hanti.antitoneOn ⟨le_rfl, hm.le⟩ ⟨hε.1.le, hε.2.le⟩ hε.1.le⟩
  have htend_rhs : Tendsto (fun ε : ℝ ↦ m - ε) (𝓝[>] 0) (𝓝 (h θ₀)) := by
    refine ((hh_cont θ₀ left_mem_uIcc).tendsto.comp htend_θ).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hm] with ε hε
    exact (kerrImplicitIntegral_eq_sub hε.2.le (by rcases hσ with rfl | rfl <;> simp)
      fun t ht ↦ ⟨hθ t ⟨hε.1.le.trans ht.1, ht.2⟩, hpot t ⟨hε.1.trans_le ht.1, ht.2⟩⟩).symm
  have hsub_cont : Continuous (fun ε : ℝ ↦ m - ε) := continuous_const.sub continuous_id
  have htend_lhs : Tendsto (fun ε : ℝ ↦ m - ε) (𝓝[>] 0) (𝓝 m) := by
    simpa using hsub_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Implicit quadrature `\eqref{J7}` starting at a turning point `θ 0 = θ₀` (`U_ξ(θ₀) = R²`,
`U_ξ'(θ₀) ≠ 0`): `θ' ↦ 1 / √(R² - U_ξ(θ'))` is `IntervalIntegrable` on `θ₀..(θ τ)` and
`τ = σ * ∫ θ' in θ₀..(θ τ), 1 / √(R² - U_ξ(θ'))`. -/
theorem kerrImplicitIntegral_from_turning {γ ξ R τ σ θ₀ : ℝ} {θ : ℝ → ℝ}
    (hτ : 0 < τ) (hσ : σ = 1 ∨ σ = -1) (hθ0 : θ 0 = θ₀)
    (hpot0 : kerrPotential γ ξ θ₀ = R ^ 2) (hderiv0 : deriv (kerrPotential γ ξ) θ₀ ≠ 0)
    (hpot : ∀ t ∈ Set.Ioo 0 τ, kerrPotential γ ξ (θ t) < R ^ 2)
    (hθ : ∀ t ∈ Set.Icc 0 τ,
      HasDerivAt θ (σ * Real.sqrt (R ^ 2 - kerrPotential γ ξ (θ t))) t) :
    IntervalIntegrable (fun θ' ↦ 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ'))
      MeasureTheory.volume θ₀ (θ τ) ∧
    τ = σ * ∫ θ' in θ₀..θ τ, 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ') := by
  let g : ℝ → ℝ := fun θ' ↦ 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ')
  have hm_pos : 0 < τ / 2 := half_pos hτ
  obtain ⟨hint1, heq1⟩ := kerrImplicitIntegral_left_half hm_pos hσ hθ0 hpot0 hderiv0
    (fun t ht ↦ hpot t ⟨ht.1, ht.2.trans_lt (by linarith only [hτ])⟩)
    (fun t ht ↦ hθ t ⟨ht.1, ht.2.trans (by linarith only [hτ])⟩)
  have hθ_cont : ContinuousOn θ (Icc 0 τ) := fun t ht ↦
    (hθ t ht).continuousAt.continuousWithinAt
  have hpotτ_le : kerrPotential γ ξ (θ τ) ≤ R ^ 2 := by
    have hcont : ContinuousAt (fun t ↦ kerrPotential γ ξ (θ t)) τ :=
      (contDiff_kerrPotential γ ξ).continuous.continuousAt.comp
        (hθ τ ⟨hτ.le, le_rfl⟩).continuousAt
    refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] τ ≤ 𝓝 τ)) ?_
    filter_upwards [Ioo_mem_nhdsLT hτ] with t ht; exact (hpot t ht).le
  obtain ⟨hint2, heq2⟩ : IntervalIntegrable g MeasureTheory.volume (θ (τ / 2)) (θ τ) ∧
      τ - τ / 2 = σ * ∫ θ' in θ (τ / 2)..θ τ, g θ' := by
    rcases lt_or_eq_of_le hpotτ_le with hlt | heq
    · have hlt_all : ∀ t ∈ Icc (τ / 2) τ, kerrPotential γ ξ (θ t) < R ^ 2 := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt_t
        · exact hlt
        · exact hpot t ⟨by linarith only [ht.1, hτ], hlt_t⟩
      have heq' := kerrImplicitIntegral_eq_sub (by linarith only [hτ] : τ / 2 ≤ τ)
        (by rcases hσ with rfl | rfl <;> simp)
        fun t ht ↦ ⟨hθ t ⟨by linarith only [ht.1, hτ], ht.2⟩, hlt_all t ht⟩
      have hg_cont : ContinuousOn g (uIcc (θ (τ / 2)) (θ τ)) := by
        refine continuousOn_const.div
          ((continuousOn_const.sub (contDiff_kerrPotential γ ξ).continuous.continuousOn).sqrt) ?_
        intro θ' hθ'
        obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc
          (by rw [uIcc_of_le (by linarith only [hτ])]
              exact hθ_cont.mono (Icc_subset_Icc_left (by linarith only [hτ])))
          hθ'
        rw [uIcc_of_le (by linarith only [hτ])] at ht
        exact (Real.sqrt_pos.mpr (sub_pos.mpr (hlt_all t ht))).ne'
      exact ⟨hg_cont.intervalIntegrable, heq'⟩
    · have hderivτ := deriv_kerrPotential_ne_zero_at_right_turning hτ hσ hpot heq hθ
      let θr : ℝ → ℝ := fun s ↦ θ (τ - s)
      have hθr_d : ∀ s ∈ Icc 0 (τ / 2),
          HasDerivAt θr ((-σ) * Real.sqrt (R ^ 2 - kerrPotential γ ξ (θr s))) s := fun s hs ↦ by
        have hd := (hθ (τ - s) ⟨by linarith only [hs.2, hτ], by linarith only [hs.1]⟩).comp s
          (by simpa using (hasDerivAt_id s).const_sub τ)
        convert hd using 1
        · funext r; rfl
        · dsimp only [θr]; ring
      obtain ⟨hint_r, heq_r⟩ := kerrImplicitIntegral_left_half hm_pos
        (by rcases hσ with rfl | rfl <;> simp) rfl (by simpa [θr] using heq)
        (by simpa [θr] using hderivτ)
        (fun s hs ↦ hpot (τ - s) ⟨by linarith only [hs.2, hτ], by linarith only [hs.1]⟩) hθr_d
      rw [sub_zero, show τ - τ / 2 = τ / 2 by ring] at hint_r heq_r
      refine ⟨hint_r.symm, ?_⟩
      rw [intervalIntegral.integral_symm (θ (τ / 2)) (θ τ)] at heq_r
      dsimp only [g]
      linarith only [heq_r]
  refine ⟨hint1.trans hint2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; linarith only [heq1, heq2]

end Papers.arxiv_2303_14493
