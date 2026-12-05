module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Fernanda Torres, "A
   nonautonomous $C^r-$topological equivalence involving contractions and unbounded
   nonlinearities", arXiv:2310.09936v1, https://arxiv.org/abs/2310.09936. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09936.Defs
public import Papers.arxiv_2310_09936.FlowExtension
public import Papers.arxiv_2310_09936.YFlowBounds
public import Papers.arxiv_2310_09936.LyapunovNorm
public import Papers.arxiv_2310_09936.LyapunovDeriv
public import Papers.arxiv_2310_09936.LyapunovDecay
public import Papers.arxiv_2310_09936.LyapunovCrossing
public import Papers.arxiv_2310_09936.CrossingBounds
public import Papers.arxiv_2310_09936.CrossingMaps
public import Papers.arxiv_2310_09936.CrossingAsymptotics
public import Papers.arxiv_2310_09936.CrossingLipschitz
public import Papers.arxiv_2310_09936.CrossingUnifCont

/-!
# Joint Continuity of Crossing Maps

This module establishes joint continuity on `ℝ × Vec n` for the crossing homeomorphisms `crossG`
and `crossH` for Álvaro Castañeda and Fernanda Torres, *A nonautonomous $C^r-$topological
equivalence involving contractions and unbounded nonlinearities* (`arXiv:2310.09936v1`), using
only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.continuous_of_unifCont`,
  `Papers.arxiv_2310_09936.continuous_crossG`,
  `Papers.arxiv_2310_09936.continuous_crossH`: joint continuity on `ℝ × Vec n`.
-/

public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2310_09936

/-! ### 1. Joint Continuity of `crossG` and `crossH` -/

theorem continuous_of_unifCont {n : ℕ} {H : ℝ → Vec n → Vec n}
    (huc : IsUniformInTimeContinuous H) (t : ℝ) (ht : 0 ≤ t) : Continuous (H t) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.continuousAt_iff.mpr fun ρ hρ ↦ ?_
  obtain ⟨δ, hδ, hb⟩ := (isUniformInTimeContinuous_iff H).mp huc x₀ ρ hρ
  exact ⟨δ, hδ, fun {x} hx ↦ by rw [dist_eq_norm] at hx ⊢; exact hb x hx t ht⟩

/-- Joint continuity of `crossG` on `ℝ × Vec n`. -/
theorem continuous_crossG {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) :
    Continuous (fun p : ℝ × Vec n ↦ crossG A f₀ α ε δ m p.1 p.2) := by
  have hc0 : Continuous (crossG A f₀ α ε δ m 0) :=
    continuous_of_unifCont
      (crossG_uniformInTimeContinuous hA hP2 hf0 hα hε hphi hδα hm hδm) 0 le_rfl
  have hcomp : (fun p : ℝ × Vec n ↦ crossG A f₀ α ε δ m p.1 p.2) =
      fun p : ℝ × Vec n ↦ phiExt A α ε p.1 0 (crossG A f₀ α ε δ m 0 (yFlow A f₀ α ε 0 p.1 p.2)) :=
    funext fun p ↦ by
      have h := crossG_yFlow hA hP2 hf0 hα hε hphi hδα hm hδm p.1 0 (yFlow A f₀ α ε 0 p.1 p.2)
      rwa [yFlow_comp hA.continuous_A.continuousOn hP2 hε p.1 0 p.1 p.2, yFlow_self] at h
  rw [hcomp]
  exact ((continuous_phiExt (α := α) hA.continuous_A.continuousOn hε).comp
    (continuous_fst.prodMk continuous_const)).clm_apply
    (hc0.comp ((continuous_yFlow hA.continuous_A.continuousOn hP2 hε).comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))))

/-- Joint continuity of `crossH` on `ℝ × Vec n`. -/
theorem continuous_crossH {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) :
    Continuous (fun p : ℝ × Vec n ↦ crossH A f₀ α ε δ m p.1 p.2) := by
  have hc0 : Continuous (crossH A f₀ α ε δ m 0) :=
    continuous_of_unifCont
      (crossH_uniformInTimeContinuous hA hP2 hf0 hα hε hphi hδ0 hδα hm hδm) 0 le_rfl
  have hcomp : (fun p : ℝ × Vec n ↦ crossH A f₀ α ε δ m p.1 p.2) =
      fun p : ℝ × Vec n ↦ yFlow A f₀ α ε p.1 0 (crossH A f₀ α ε δ m 0 (phiExt A α ε 0 p.1 p.2)) :=
    funext fun p ↦ by
      have h := crossH_phiExt hA hP2 hf0 hα hε hphi hδ0 hδα hm p.1 0 (phiExt A α ε 0 p.1 p.2)
      rwa [phiExt_apply_inv hA.continuous_A.continuousOn hε p.1 0 p.2] at h
  rw [hcomp]
  exact (continuous_yFlow hA.continuous_A.continuousOn hP2 hε).comp
    (continuous_fst.prodMk (continuous_const.prodMk
      (hc0.comp (((continuous_phiExt (α := α) hA.continuous_A.continuousOn hε).comp
        (continuous_const.prodMk continuous_fst)).clm_apply continuous_snd))))

end Papers.arxiv_2310_09936

end
