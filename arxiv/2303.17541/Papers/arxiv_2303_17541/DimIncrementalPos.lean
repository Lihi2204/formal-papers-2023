module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Fabian Taubert, "Nonlinear
   Approximation with Subsampled Rank-1 Lattices", arXiv:2303.17541v2,
   https://arxiv.org/abs/2303.17541v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_17541/README.md.
-/

public import Papers.arxiv_2303_17541.DimIncrementalSteps

/-!
# Positive-Dimension Union Bound for Multi-Step Sparse Fourier Recovery

Formalizes the union bound over all `d` coordinate detections and `d - 1` adaptive incremental
steps in the `1 ≤ d` regime (`measureReal_dimIncremental_recovery_pos`) for Theorem III.3 of
Bartel and Taubert (`arXiv:2303.17541v2`).

## Main declarations

- `Papers.arxiv_2303_17541.measureReal_dimIncremental_recovery_pos`: union-bound recovery
  guarantee in the `1 ≤ d` regime.

## Source correspondence

- `paper_expand.tex` (`arXiv:2303.17541v2`):
  - Section 3 (`\label{thm:overall}`, Theorem III.3, L305–358):
    `measureReal_dimIncremental_recovery_pos`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_17541

open MeasureTheory ProbabilityTheory

private lemma dimIncremental_B1_le {d r : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m))
    {ε δ δ' : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ)
    {I_δ Γ : Finset (Fin d → ℤ)}
    (hI_δ : ∀ m, m ∈ I_δ ↔ δ ≤ ‖UnitAddTorus.mFourierCoeff f m‖) (hΓ : I_δ ⊆ Γ)
    (hr_bound : 4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
        (∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2) *
        (Real.log (I_δ.card : ℝ) + Real.log (1 / ε)) ≤ (r : ℝ))
    {M_1 n_1 : Fin d → ℕ}
    {X_M_1 : ∀ c : Fin d, Ω → Fin (M_1 c) → UnitAddTorus (Fin 1)}
    {idx_1 : ∀ c : Fin d, Fin (n_1 c) → Ω → Fin (M_1 c)}
    {ξ_1 : Fin d → Fin r → Ω → UnitAddTorus (Fin (d - 1))}
    (hn_1_bound : ∀ c : Fin d, 12 * ((projFreqSet hd
        (Γ.image fun m ↦ m ∘ coordSwap hd c)).card : ℝ) *
      (Real.log ((projFreqSet hd (Γ.image fun m ↦ m ∘ coordSwap hd c)).card : ℝ) +
        Real.log (2 * (r : ℝ) / ε)) ≤ (n_1 c : ℝ))
    (hX_M_1_meas : ∀ c : Fin d, Measurable (X_M_1 c))
    (hrec_1 : ∀ c : Fin d, 1 - ε ≤ μ.real {ω | IsReconstructingOn (X_M_1 c ω)
      (projFreqSet hd (Γ.image fun m ↦ m ∘ coordSwap hd c))})
    (hind_idx_1 : ∀ c : Fin d, ProbabilityTheory.iIndepFun (idx_1 c) μ)
    (hunif_idx_1 : ∀ (c : Fin d) (j : Fin (n_1 c)),
      ProbabilityTheory.IsUniformFintype (idx_1 c j) μ)
    (hξ_1_meas : ∀ (c : Fin d) (i : Fin r), Measurable (ξ_1 c i))
    (hξ_1_ind : ∀ c : Fin d, ProbabilityTheory.iIndepFun (ξ_1 c) μ)
    (hξ_1_law : ∀ (c : Fin d) (i : Fin r),
      ProbabilityTheory.HasLaw (ξ_1 c i) (torusVolume (d - 1)) μ)
    (hind_joint_1 : ∀ c : Fin d, ProbabilityTheory.IndepFun
      (fun ω ↦ (X_M_1 c ω, fun i ↦ ξ_1 c i ω)) (fun ω j ↦ idx_1 c j ω) μ)
    (hδ'_1 : ∀ c : Fin d,
      δ' ≤ δ / Real.sqrt 2 - 4 * l2Norm (fun x ↦ f x - fourierProj I_δ f x) -
        2 * supNorm (fun y ↦ f (y ∘ coordSwap hd c) -
          projCylinder hd
            (projFreqSet hd (Γ.image fun m ↦ m ∘ coordSwap hd c))
            (fun x ↦ f (x ∘ coordSwap hd c)) y)) (c : Fin d) :
    μ.real {ω | projFreqSet hd (I_δ.image fun m ↦ m ∘ coordSwap hd c) ⊆
      detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
        (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω) c}ᶜ ≤ 3 * ε := by
  have hmeas : MeasurableSet {ω | projFreqSet hd
      (I_δ.image fun m ↦ m ∘ coordSwap hd c) ⊆
      detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
        (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω) c}ᶜ :=
    (measurableSet_comp₁_countable
      (measurable_detectedCoordSet hd Γ hf_cont δ' c (hX_M_1_meas c) (hunif_idx_1 c)
        (hξ_1_meas c))
      (fun S ↦ projFreqSet hd (I_δ.image fun m ↦ m ∘ coordSwap hd c) ⊆ S)).compl
  have h1 := measureReal_detectedCoordSet_subset hd c hf_cont hf_sum hε0 hδ0 hI_δ hΓ
    hr_bound (hn_1_bound c) (hX_M_1_meas c) (hrec_1 c) (hind_idx_1 c)
    (hunif_idx_1 c) (hξ_1_meas c) (hξ_1_ind c) (hξ_1_law c) (hind_joint_1 c) (hδ'_1 c)
  have hsub : {ω |
      projFreqSet hd (I_δ.image fun m ↦ m ∘ coordSwap hd c) ⊆
        detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
          (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω) c ∧
      detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
        (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω) c ⊆
        projFreqSet hd (Γ.image fun m ↦ m ∘ coordSwap hd c)} ⊆
      {ω | projFreqSet hd (I_δ.image fun m ↦ m ∘ coordSwap hd c) ⊆
        detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
          (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω) c}ᶜᶜ := by
    rw [compl_compl]; exact fun ω hω ↦ hω.1
  have h2 := h1.trans (measureReal_mono hsub)
  rw [probReal_compl_eq_one_sub hmeas] at h2; linarith

private lemma dimIncremental_B2_le {d r : ℕ} (hd : 1 ≤ d) (s : Fin (d - 1))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m))
    {ε δ δ' : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ)
    {I_δ Γ : Finset (Fin d → ℤ)}
    (hI_δ : ∀ m, m ∈ I_δ ↔ δ ≤ ‖UnitAddTorus.mFourierCoeff f m‖)
    (hr_bound : 4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
        (∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2) *
        (Real.log (I_δ.card : ℝ) + Real.log (1 / ε)) ≤ (r : ℝ))
    {M_1 n_1 : Fin d → ℕ}
    {X_M_1 : ∀ c : Fin d, Ω → Fin (M_1 c) → UnitAddTorus (Fin 1)}
    {idx_1 : ∀ c : Fin d, Fin (n_1 c) → Ω → Fin (M_1 c)}
    {ξ_1 : Fin d → Fin r → Ω → UnitAddTorus (Fin (d - 1))}
    (hX_M_1_meas : ∀ c : Fin d, Measurable (X_M_1 c))
    (hunif_idx_1 : ∀ (c : Fin d) (j : Fin (n_1 c)),
      ProbabilityTheory.IsUniformFintype (idx_1 c j) μ)
    (hξ_1_meas : ∀ (c : Fin d) (i : Fin r), Measurable (ξ_1 c i))
    {M_step n_step : ∀ s' : Fin (d - 1), Finset (Fin (s'.1 + 2) → ℤ) → ℕ}
    {X_step : ∀ (s' : Fin (d - 1)) (J₀ : Finset (Fin (s'.1 + 2) → ℤ)),
      Ω → Fin (M_step s' J₀) → UnitAddTorus (Fin (s'.1 + 2))}
    {idx_step : ∀ (s' : Fin (d - 1)) (J₀ : Finset (Fin (s'.1 + 2) → ℤ)),
      Fin (n_step s' J₀) → Ω → Fin (M_step s' J₀)}
    {ξ_step : ∀ s' : Fin (d - 1), Fin r → Ω → UnitAddTorus (Fin (d - (s'.1 + 2)))}
    (hn_step_bound : ∀ (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      12 * (J₀.card : ℝ) * (Real.log (J₀.card : ℝ) + Real.log (2 * (r : ℝ) / ε)) ≤
        (n_step s J₀ : ℝ))
    (hX_M_step_meas : ∀ (s' : Fin (d - 1)) (J₀ : Finset (Fin (s'.1 + 2) → ℤ)),
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s'.1 + 1) 1 d hd s'.isLt) Γ →
        Measurable (X_step s' J₀))
    (hrec_step : ∀ (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      1 - ε ≤ μ.real {ω | IsReconstructingOn (X_step s J₀ ω) J₀})
    (hind_idx_step : ∀ (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      ProbabilityTheory.iIndepFun (idx_step s J₀) μ)
    (hunif_idx_step : ∀ (s' : Fin (d - 1)) (J₀ : Finset (Fin (s'.1 + 2) → ℤ)),
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s'.1 + 1) 1 d hd s'.isLt) Γ →
      ∀ j : Fin (n_step s' J₀), ProbabilityTheory.IsUniformFintype (idx_step s' J₀ j) μ)
    (hξ_step_meas : ∀ (s' : Fin (d - 1)) (i : Fin r), Measurable (ξ_step s' i))
    (hξ_step_ind : ProbabilityTheory.iIndepFun (ξ_step s) μ)
    (hξ_step_law : ∀ i : Fin r,
      ProbabilityTheory.HasLaw (ξ_step s i) (torusVolume (d - (s.1 + 2))) μ)
    (hind_joint_step : ∀ (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      ProbabilityTheory.IndepFun
        (fun ω ↦ (X_step s J₀ ω, fun i ↦ ξ_step s i ω)) (fun ω j ↦ idx_step s J₀ j ω) μ)
    (hind_prev_step : ∀ (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      ProbabilityTheory.IndepFun
        (fun ω ↦ (detectedPrefixSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
          (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
          (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
          (fun s' i ↦ ξ_step s' i ω) s.1 (Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)),
          detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
            (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
            ⟨s.1 + 1, @Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt⟩))
        (fun ω ↦ (X_step s J₀ ω, (fun i ↦ ξ_step s i ω, fun j ↦ idx_step s J₀ j ω))) μ)
    (hδ'_step : ∀ (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      δ' ≤ δ / Real.sqrt 2 - 4 * l2Norm (fun x ↦ f x - fourierProj I_δ f x) -
        2 * supNorm (fun y ↦ f y -
          projCylinder (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) J₀ f y)) :
    μ.real {ω | projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆
        candFreqSet Γ s
          (detectedPrefixSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
            (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
            (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
            (fun s' i ↦ ξ_step s' i ω) s.1 (Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)))
          (detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
            (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
            ⟨s.1 + 1, @Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt⟩) ∧
      ¬ (projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆
        detectedPrefixSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
          (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
          (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
          (fun s' i ↦ ξ_step s' i ω) (s.1 + 1) (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt))} ≤
            3 * ε :=
  (@measureReal_detectedPrefixSet_step d r hd s Ω inferInstance μ inferInstance
    f hf_cont hf_sum ε δ δ'
    hε0 hδ0 I_δ Γ hI_δ hr_bound M_1 n_1 X_M_1 idx_1 ξ_1 hX_M_1_meas hunif_idx_1 hξ_1_meas
    M_step n_step X_step idx_step ξ_step hX_M_step_meas hunif_idx_step hξ_step_meas
    hn_step_bound hrec_step hind_idx_step hξ_step_ind hξ_step_law hind_joint_step
    hind_prev_step hδ'_step).2

private lemma dimIncremental_compl_sub {d r : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} {I_δ Γ : Finset (Fin d → ℤ)} (hΓ : I_δ ⊆ Γ)
    (f : UnitAddTorus (Fin d) → ℂ) (δ' : ℝ) {M_1 n_1 : Fin d → ℕ}
    (X_M_1 : ∀ c : Fin d, Ω → Fin (M_1 c) → UnitAddTorus (Fin 1))
    (idx_1 : ∀ c : Fin d, Fin (n_1 c) → Ω → Fin (M_1 c))
    (ξ_1 : Fin d → Fin r → Ω → UnitAddTorus (Fin (d - 1)))
    {M_step n_step : ∀ s : Fin (d - 1), Finset (Fin (s.1 + 2) → ℤ) → ℕ}
    (X_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      Ω → Fin (M_step s J₀) → UnitAddTorus (Fin (s.1 + 2)))
    (idx_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      Fin (n_step s J₀) → Ω → Fin (M_step s J₀))
    (ξ_step : ∀ s : Fin (d - 1), Fin r → Ω → UnitAddTorus (Fin (d - (s.1 + 2)))) :
    ((⋃ c : Fin d,
        {ω | projFreqSet hd (I_δ.image fun m ↦ m ∘ coordSwap hd c) ⊆
          detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
            (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω) c}ᶜ) ∪
      (⋃ s : Fin (d - 1),
        {ω | projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆
            candFreqSet Γ s
              (detectedPrefixSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
                (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
                (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
                (fun s' i ↦ ξ_step s' i ω) s.1 (Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)))
              (detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
                (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
                ⟨s.1 + 1, @Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt⟩) ∧
          ¬ (projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆
            detectedPrefixSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
              (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
              (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
              (fun s' i ↦ ξ_step s' i ω) (s.1 + 1) (@Nat.add_le_of_le_sub (s.1 +
                1) 1 d hd s.isLt))}))ᶜ ⊆
      {ω |
        I_δ ⊆ detectedFreqSet Γ f δ' (fun c' ↦ X_M_1 c' ω)
          (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
          (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
          (fun s' i ↦ ξ_step s' i ω) ∧
        detectedFreqSet Γ f δ' (fun c' ↦ X_M_1 c' ω)
          (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
          (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
          (fun s' i ↦ ξ_step s' i ω) ⊆ Γ} := fun ω hω ↦ by
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion,
    Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not] at hω
  exact ⟨subset_detectedFreqSet_of_good hd hΓ f δ' _ _ _ _ _ _ hω.1 hω.2,
    detectedFreqSet_subset Γ f δ' _ _ _ _ _ _⟩

/-- Helper for Theorem III.3 (`measureReal_dimIncremental_recovery`) in the `1 ≤ d` regime. -/
theorem measureReal_dimIncremental_recovery_pos {d r : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m))
    {ε δ δ' : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ)
    {I_δ Γ : Finset (Fin d → ℤ)}
    (hI_δ : ∀ m, m ∈ I_δ ↔ δ ≤ ‖UnitAddTorus.mFourierCoeff f m‖) (hΓ : I_δ ⊆ Γ)
    (hr_bound : 4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
        (∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2) *
        (Real.log (I_δ.card : ℝ) + Real.log (1 / ε)) ≤ (r : ℝ))
    {M_1 n_1 : Fin d → ℕ}
    {X_M_1 : ∀ c : Fin d, Ω → Fin (M_1 c) → UnitAddTorus (Fin 1)}
    {idx_1 : ∀ c : Fin d, Fin (n_1 c) → Ω → Fin (M_1 c)}
    {ξ_1 : Fin d → Fin r → Ω → UnitAddTorus (Fin (d - 1))}
    (hn_1_bound : ∀ c : Fin d, 12 * ((projFreqSet hd
        (Γ.image fun m ↦ m ∘ coordSwap hd c)).card : ℝ) *
      (Real.log ((projFreqSet hd (Γ.image fun m ↦ m ∘ coordSwap hd c)).card : ℝ) +
        Real.log (2 * (r : ℝ) / ε)) ≤ (n_1 c : ℝ))
    (hX_M_1_meas : ∀ c : Fin d, Measurable (X_M_1 c))
    (hrec_1 : ∀ c : Fin d, 1 - ε ≤ μ.real {ω | IsReconstructingOn (X_M_1 c ω)
      (projFreqSet hd (Γ.image fun m ↦ m ∘ coordSwap hd c))})
    (hind_idx_1 : ∀ c : Fin d, ProbabilityTheory.iIndepFun (idx_1 c) μ)
    (hunif_idx_1 : ∀ (c : Fin d) (j : Fin (n_1 c)),
      ProbabilityTheory.IsUniformFintype (idx_1 c j) μ)
    (hξ_1_meas : ∀ (c : Fin d) (i : Fin r), Measurable (ξ_1 c i))
    (hξ_1_ind : ∀ c : Fin d, ProbabilityTheory.iIndepFun (ξ_1 c) μ)
    (hξ_1_law : ∀ (c : Fin d) (i : Fin r),
      ProbabilityTheory.HasLaw (ξ_1 c i) (torusVolume (d - 1)) μ)
    (hind_joint_1 : ∀ c : Fin d, ProbabilityTheory.IndepFun
      (fun ω ↦ (X_M_1 c ω, fun i ↦ ξ_1 c i ω)) (fun ω j ↦ idx_1 c j ω) μ)
    (hδ'_1 : ∀ c : Fin d,
      δ' ≤ δ / Real.sqrt 2 - 4 * l2Norm (fun x ↦ f x - fourierProj I_δ f x) -
        2 * supNorm (fun y ↦ f (y ∘ coordSwap hd c) -
          projCylinder hd
            (projFreqSet hd (Γ.image fun m ↦ m ∘ coordSwap hd c))
            (fun x ↦ f (x ∘ coordSwap hd c)) y))
    {M_step n_step : ∀ s : Fin (d - 1), Finset (Fin (s.1 + 2) → ℤ) → ℕ}
    {X_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      Ω → Fin (M_step s J₀) → UnitAddTorus (Fin (s.1 + 2))}
    {idx_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      Fin (n_step s J₀) → Ω → Fin (M_step s J₀)}
    {ξ_step : ∀ s : Fin (d - 1), Fin r → Ω → UnitAddTorus (Fin (d - (s.1 + 2)))}
    (hn_step_bound : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      12 * (J₀.card : ℝ) * (Real.log (J₀.card : ℝ) + Real.log (2 * (r : ℝ) / ε)) ≤
        (n_step s J₀ : ℝ))
    (hX_M_step_meas : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ → Measurable (X_step s J₀))
    (hrec_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      1 - ε ≤ μ.real {ω | IsReconstructingOn (X_step s J₀ ω) J₀})
    (hind_idx_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      ProbabilityTheory.iIndepFun (idx_step s J₀) μ)
    (hunif_idx_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      ∀ j : Fin (n_step s J₀), ProbabilityTheory.IsUniformFintype (idx_step s J₀ j) μ)
    (hξ_step_meas : ∀ (s : Fin (d - 1)) (i : Fin r), Measurable (ξ_step s i))
    (hξ_step_ind : ∀ s : Fin (d - 1), ProbabilityTheory.iIndepFun (ξ_step s) μ)
    (hξ_step_law : ∀ (s : Fin (d - 1)) (i : Fin r),
      ProbabilityTheory.HasLaw (ξ_step s i) (torusVolume (d - (s.1 + 2))) μ)
    (hind_joint_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      ProbabilityTheory.IndepFun
        (fun ω ↦ (X_step s J₀ ω, fun i ↦ ξ_step s i ω)) (fun ω j ↦ idx_step s J₀ j ω) μ)
    (hind_prev_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      ProbabilityTheory.IndepFun
        (fun ω ↦ (detectedPrefixSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
          (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
          (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
          (fun s' i ↦ ξ_step s' i ω) s.1 (Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)),
          detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
            (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
            ⟨s.1 + 1, @Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt⟩))
        (fun ω ↦ (X_step s J₀ ω, (fun i ↦ ξ_step s i ω, fun j ↦ idx_step s J₀ j ω))) μ)
    (hδ'_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      δ' ≤ δ / Real.sqrt 2 - 4 * l2Norm (fun x ↦ f x - fourierProj I_δ f x) -
        2 * supNorm (fun y ↦ f y -
          projCylinder (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) J₀ f y)) :
    1 - 6 * (d : ℝ) * ε ≤ μ.real {ω |
      I_δ ⊆ detectedFreqSet Γ f δ' (fun c' ↦ X_M_1 c' ω)
        (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
        (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω) (fun s' i ↦ ξ_step s' i ω) ∧
      detectedFreqSet Γ f δ' (fun c' ↦ X_M_1 c' ω)
        (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
        (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
        (fun s' i ↦ ξ_step s' i ω) ⊆ Γ} := by
  have hcoord_meas : ∀ c : Fin d, Measurable (fun ω ↦
      detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
        (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω) c) := fun c ↦
    measurable_detectedCoordSet hd Γ hf_cont δ' c (hX_M_1_meas c) (hunif_idx_1 c) (hξ_1_meas c)
  have hpref_meas : ∀ (m : ℕ) (hm : m < d), Measurable (fun ω ↦
      detectedPrefixSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
        (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
        (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
        (fun s' i ↦ ξ_step s' i ω) m hm) :=
    @measurable_detectedPrefixSet d r hd Γ Ω inferInstance μ
      f hf_cont δ' M_1 n_1 X_M_1 idx_1 ξ_1
      hX_M_1_meas hunif_idx_1 hξ_1_meas M_step n_step X_step idx_step ξ_step
      hX_M_step_meas hunif_idx_step hξ_step_meas
  let B₁ : Fin d → Set Ω := fun c ↦
    {ω | projFreqSet hd (I_δ.image fun m ↦ m ∘ coordSwap hd c) ⊆
      detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
        (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω) c}ᶜ
  let B₂ : Fin (d - 1) → Set Ω := fun s ↦
    {ω | projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆
        candFreqSet Γ s
          (detectedPrefixSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
            (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
            (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
            (fun s' i ↦ ξ_step s' i ω) s.1 (Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)))
          (detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
            (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
            ⟨s.1 + 1, @Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt⟩) ∧
      ¬ (projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆
        detectedPrefixSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
          (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
          (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
          (fun s' i ↦ ξ_step s' i ω) (s.1 + 1) (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt))}
  have hB₁_meas : ∀ c : Fin d, MeasurableSet (B₁ c) := fun c ↦
    (measurableSet_comp₁_countable (hcoord_meas c)
      (fun S ↦ projFreqSet hd (I_δ.image fun m ↦ m ∘ coordSwap hd c) ⊆ S)).compl
  have hB₁_le : ∀ c : Fin d, μ.real (B₁ c) ≤ 3 * ε := fun c ↦
    @dimIncremental_B1_le d r hd Ω inferInstance μ inferInstance
      f hf_cont hf_sum ε δ δ' hε0 hδ0 I_δ Γ
      hI_δ hΓ hr_bound M_1 n_1 X_M_1 idx_1 ξ_1 hn_1_bound hX_M_1_meas hrec_1 hind_idx_1
      hunif_idx_1 hξ_1_meas hξ_1_ind hξ_1_law hind_joint_1 hδ'_1 c
  have hB₂_meas : ∀ s : Fin (d - 1), MeasurableSet (B₂ s) := fun s ↦
    (measurableSet_comp₂_countable
        (hpref_meas s.1 (Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)))
        (hcoord_meas ⟨s.1 + 1, @Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt⟩)
        (fun a b ↦ projFreqSet (@Nat.add_le_of_le_sub (s.1 +
          1) 1 d hd s.isLt) I_δ ⊆ candFreqSet Γ s a b)).inter
      (measurableSet_comp₁_countable (hpref_meas (s.1 + 1) (@Nat.add_le_of_le_sub (s.1 +
        1) 1 d hd s.isLt))
        (fun S ↦ ¬ (projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ S)))
  have hB₂_le : ∀ s : Fin (d - 1), μ.real (B₂ s) ≤ 3 * ε := fun s ↦
    @dimIncremental_B2_le d r hd s Ω inferInstance μ inferInstance
      f hf_cont hf_sum ε δ δ' hε0 hδ0 I_δ Γ
      hI_δ hr_bound M_1 n_1 X_M_1 idx_1 ξ_1 hX_M_1_meas hunif_idx_1 hξ_1_meas
      M_step n_step X_step idx_step ξ_step (hn_step_bound s) hX_M_step_meas (hrec_step s)
      (hind_idx_step s) hunif_idx_step hξ_step_meas (hξ_step_ind s) (hξ_step_law s)
      (hind_joint_step s) (hind_prev_step s) (hδ'_step s)
  have hU_bad_meas : MeasurableSet ((⋃ c : Fin d, B₁ c) ∪ (⋃ s : Fin (d - 1), B₂ s)) :=
    (MeasurableSet.iUnion hB₁_meas).union (MeasurableSet.iUnion hB₂_meas)
  have hu1 : μ.real (⋃ c : Fin d, B₁ c) ≤ (d : ℝ) * (3 * ε) :=
    (measureReal_iUnion_fintype_le B₁).trans
      ((Finset.sum_le_sum fun c _ ↦ hB₁_le c).trans_eq (by simp [Finset.sum_const]))
  have hu2 : μ.real (⋃ s : Fin (d - 1), B₂ s) ≤ ((d - 1 : ℕ) : ℝ) * (3 * ε) :=
    (measureReal_iUnion_fintype_le B₂).trans
      ((Finset.sum_le_sum fun s _ ↦ hB₂_le s).trans_eq (by simp [Finset.sum_const]))
  have hd_sub : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d 1)
  have hbad_le : μ.real ((⋃ c : Fin d, B₁ c) ∪ (⋃ s : Fin (d - 1), B₂ s)) ≤ 6 * (d : ℝ) * ε := by
    have hu := (measureReal_union_le (⋃ c : Fin d, B₁ c) (⋃ s : Fin (d - 1), B₂ s)).trans
      (add_le_add hu1 hu2)
    nlinarith
  calc 1 - 6 * (d : ℝ) * ε
      ≤ 1 - μ.real ((⋃ c : Fin d, B₁ c) ∪ (⋃ s : Fin (d - 1), B₂ s)) := by linarith
    _ = μ.real ((⋃ c : Fin d, B₁ c) ∪ (⋃ s : Fin (d - 1), B₂ s))ᶜ :=
        (probReal_compl_eq_one_sub hU_bad_meas).symm
    _ ≤ μ.real _ := measureReal_mono
        (@dimIncremental_compl_sub d r hd Ω I_δ Γ hΓ f δ' M_1 n_1 X_M_1 idx_1 ξ_1
          M_step n_step X_step idx_step ξ_step)

end Papers.arxiv_2303_17541
