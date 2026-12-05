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

public import Papers.arxiv_2303_17541.DimIncrementalPos

/-!
# Multi-Step Dimension-Incremental Sparse Fourier Recovery

Formalizes the global-$L^2$ probabilistic recovery guarantee for the full `d`-step
dimension-incremental sparse Fourier recovery algorithm (Theorem III.3) from
Section 3 of Bartel and Taubert (`arXiv:2303.17541v2`).

## Main declarations

- `Papers.arxiv_2303_17541.measureReal_dimIncremental_recovery`: Theorem III.3, establishing
  `I_δ ⊆ detectedFreqSet ⊆ Γ` with probability at least `1 - 6 d ε` under the global-$L^2$
  threshold conditions.
- `Papers.arxiv_2303_17541.measureReal_dimIncremental_recovery_of_tsum`: closed-form corollary
  with a single candidate-independent `tsum` tail threshold.

## Source correspondence

- `paper_expand.tex` (`arXiv:2303.17541v2`):
  - Section 3 (`\label{thm:overall}`, Theorem III.3, L305–358):
    `measureReal_dimIncremental_recovery`, `measureReal_dimIncremental_recovery_of_tsum`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_17541

open MeasureTheory ProbabilityTheory

/-- **Theorem III.3**: Full dimension-incremental sparse Fourier
recovery guarantee across all `d` coordinate detections and `d - 1` adaptive incremental steps,
yielding `I_δ ⊆ detectedFreqSet ⊆ Γ` with probability at least `1 - 6 d ε` under the global-$L^2$
threshold conditions. -/
theorem measureReal_dimIncremental_recovery {d r : ℕ}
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
    (hn_1_bound : ∀ (hd : 1 ≤ d) (c : Fin d), 12 * ((projFreqSet hd
        (Γ.image fun m ↦ m ∘ coordSwap hd c)).card : ℝ) *
      (Real.log ((projFreqSet hd (Γ.image fun m ↦ m ∘ coordSwap hd c)).card : ℝ) +
        Real.log (2 * (r : ℝ) / ε)) ≤ (n_1 c : ℝ))
    (hX_M_1_meas : ∀ c : Fin d, Measurable (X_M_1 c))
    (hrec_1 : ∀ (hd : 1 ≤ d) (c : Fin d), 1 - ε ≤ μ.real {ω | IsReconstructingOn (X_M_1 c ω)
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
    (hδ'_1 : ∀ (hd : 1 ≤ d) (c : Fin d),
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
    (hn_step_bound : ∀ (hd : 1 ≤ d) (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      12 * (J₀.card : ℝ) * (Real.log (J₀.card : ℝ) + Real.log (2 * (r : ℝ) / ε)) ≤
        (n_step s J₀ : ℝ))
    (hX_M_step_meas : ∀ (hd : 1 ≤ d) (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ → Measurable (X_step s J₀))
    (hrec_step : ∀ (hd : 1 ≤ d) (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      1 - ε ≤ μ.real {ω | IsReconstructingOn (X_step s J₀ ω) J₀})
    (hind_idx_step : ∀ (hd : 1 ≤ d) (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      ProbabilityTheory.iIndepFun (idx_step s J₀) μ)
    (hunif_idx_step : ∀ (hd : 1 ≤ d) (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      ∀ j : Fin (n_step s J₀), ProbabilityTheory.IsUniformFintype (idx_step s J₀ j) μ)
    (hξ_step_meas : ∀ (s : Fin (d - 1)) (i : Fin r), Measurable (ξ_step s i))
    (hξ_step_ind : ∀ s : Fin (d - 1), ProbabilityTheory.iIndepFun (ξ_step s) μ)
    (hξ_step_law : ∀ (s : Fin (d - 1)) (i : Fin r),
      ProbabilityTheory.HasLaw (ξ_step s i) (torusVolume (d - (s.1 + 2))) μ)
    (hind_joint_step : ∀ (hd : 1 ≤ d) (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      ProbabilityTheory.IndepFun
        (fun ω ↦ (X_step s J₀ ω, fun i ↦ ξ_step s i ω)) (fun ω j ↦ idx_step s J₀ j ω) μ)
    (hind_prev_step : ∀ (hd : 1 ≤ d) (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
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
    (hδ'_step : ∀ (hd : 1 ≤ d) (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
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
  by_cases hd : 1 ≤ d
  · exact @measureReal_dimIncremental_recovery_pos d r hd Ω inferInstance μ inferInstance
      f hf_cont hf_sum
      ε δ δ' hε0 hδ0 I_δ Γ hI_δ hΓ hr_bound M_1 n_1 X_M_1 idx_1 ξ_1
      (hn_1_bound hd) hX_M_1_meas (hrec_1 hd) hind_idx_1 hunif_idx_1 hξ_1_meas hξ_1_ind hξ_1_law
      hind_joint_1 (hδ'_1 hd) M_step n_step X_step idx_step ξ_step
      (hn_step_bound hd) (hX_M_step_meas hd) (hrec_step hd) (hind_idx_step hd)
      (hunif_idx_step hd) hξ_step_meas hξ_step_ind hξ_step_law
      (hind_joint_step hd) (hind_prev_step hd) (hδ'_step hd)
  · have hd0 : d = 0 := by omega
    rw [show {ω | I_δ ⊆ detectedFreqSet Γ f δ' (fun c' ↦ X_M_1 c' ω)
        (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
        (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω) (fun s' i ↦ ξ_step s' i ω) ∧
      detectedFreqSet Γ f δ' (fun c' ↦ X_M_1 c' ω)
        (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
        (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
        (fun s' i ↦ ξ_step s' i ω) ⊆ Γ} = Set.univ by
      ext ω
      simp only [Set.mem_ofPred_eq, detectedFreqSet_def, dite_eq_right hd, hΓ, subset_refl,
        and_self,
        Set.mem_univ], probReal_univ, hd0]
    norm_num

/-- Closed-form corollary of Theorem III.3 (`measureReal_dimIncremental_recovery`) using the
single `J₀`-independent threshold condition with `∑' m : {m // m ∉ I_δ}, ‖mFourierCoeff f m.1‖`. -/
theorem measureReal_dimIncremental_recovery_of_tsum {d r : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m))
    {ε δ δ' : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ)
    {I_δ Γ : Finset (Fin d → ℤ)}
    (hI_δ : ∀ m, m ∈ I_δ ↔ δ ≤ ‖UnitAddTorus.mFourierCoeff f m‖) (hΓ : I_δ ⊆ Γ)
    (hδ' : δ' ≤ δ / Real.sqrt 2 - 4 * l2Norm (fun x ↦ f x - fourierProj I_δ f x) -
      2 * ∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖)
    (hr_bound : 4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
        (∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2) *
        (Real.log (I_δ.card : ℝ) + Real.log (1 / ε)) ≤ (r : ℝ))
    {M_1 n_1 : Fin d → ℕ}
    {X_M_1 : ∀ c : Fin d, Ω → Fin (M_1 c) → UnitAddTorus (Fin 1)}
    {idx_1 : ∀ c : Fin d, Fin (n_1 c) → Ω → Fin (M_1 c)}
    {ξ_1 : Fin d → Fin r → Ω → UnitAddTorus (Fin (d - 1))}
    (hn_1_bound : ∀ (hd : 1 ≤ d) (c : Fin d), 12 * ((projFreqSet hd
        (Γ.image fun m ↦ m ∘ coordSwap hd c)).card : ℝ) *
      (Real.log ((projFreqSet hd (Γ.image fun m ↦ m ∘ coordSwap hd c)).card : ℝ) +
        Real.log (2 * (r : ℝ) / ε)) ≤ (n_1 c : ℝ))
    (hX_M_1_meas : ∀ c : Fin d, Measurable (X_M_1 c))
    (hrec_1 : ∀ (hd : 1 ≤ d) (c : Fin d), 1 - ε ≤ μ.real {ω | IsReconstructingOn (X_M_1 c ω)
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
    {M_step n_step : ∀ s : Fin (d - 1), Finset (Fin (s.1 + 2) → ℤ) → ℕ}
    {X_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      Ω → Fin (M_step s J₀) → UnitAddTorus (Fin (s.1 + 2))}
    {idx_step : ∀ (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      Fin (n_step s J₀) → Ω → Fin (M_step s J₀)}
    {ξ_step : ∀ s : Fin (d - 1), Fin r → Ω → UnitAddTorus (Fin (d - (s.1 + 2)))}
    (hn_step_bound : ∀ (hd : 1 ≤ d) (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      12 * (J₀.card : ℝ) * (Real.log (J₀.card : ℝ) + Real.log (2 * (r : ℝ) / ε)) ≤
        (n_step s J₀ : ℝ))
    (hX_M_step_meas : ∀ (hd : 1 ≤ d) (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ → Measurable (X_step s J₀))
    (hrec_step : ∀ (hd : 1 ≤ d) (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      1 - ε ≤ μ.real {ω | IsReconstructingOn (X_step s J₀ ω) J₀})
    (hind_idx_step : ∀ (hd : 1 ≤ d) (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      ProbabilityTheory.iIndepFun (idx_step s J₀) μ)
    (hunif_idx_step : ∀ (hd : 1 ≤ d) (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      ∀ j : Fin (n_step s J₀), ProbabilityTheory.IsUniformFintype (idx_step s J₀ j) μ)
    (hξ_step_meas : ∀ (s : Fin (d - 1)) (i : Fin r), Measurable (ξ_step s i))
    (hξ_step_ind : ∀ s : Fin (d - 1), ProbabilityTheory.iIndepFun (ξ_step s) μ)
    (hξ_step_law : ∀ (s : Fin (d - 1)) (i : Fin r),
      ProbabilityTheory.HasLaw (ξ_step s i) (torusVolume (d - (s.1 + 2))) μ)
    (hind_joint_step : ∀ (hd : 1 ≤ d) (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) I_δ ⊆ J₀ →
      J₀ ⊆ projFreqSet (@Nat.add_le_of_le_sub (s.1 + 1) 1 d hd s.isLt) Γ →
      ProbabilityTheory.IndepFun
        (fun ω ↦ (X_step s J₀ ω, fun i ↦ ξ_step s i ω)) (fun ω j ↦ idx_step s J₀ j ω) μ)
    (hind_prev_step : ∀ (hd : 1 ≤ d) (s : Fin (d - 1)) (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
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
        (fun ω ↦ (X_step s J₀ ω, (fun i ↦ ξ_step s i ω, fun j ↦ idx_step s J₀ j ω))) μ) :
    1 - 6 * (d : ℝ) * ε ≤ μ.real {ω |
      I_δ ⊆ detectedFreqSet Γ f δ' (fun c' ↦ X_M_1 c' ω)
        (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
        (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω) (fun s' i ↦ ξ_step s' i ω) ∧
      detectedFreqSet Γ f δ' (fun c' ↦ X_M_1 c' ω)
        (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
        (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
        (fun s' i ↦ ξ_step s' i ω) ⊆ Γ} := by
  refine @measureReal_dimIncremental_recovery d r Ω inferInstance μ inferInstance f hf_cont hf_sum
    ε δ δ' hε0 hδ0 I_δ Γ hI_δ hΓ hr_bound M_1 n_1 X_M_1 idx_1 ξ_1
    hn_1_bound hX_M_1_meas hrec_1 hind_idx_1 hunif_idx_1 hξ_1_meas hξ_1_ind hξ_1_law
    hind_joint_1 ?_ M_step n_step X_step idx_step ξ_step
    hn_step_bound hX_M_step_meas hrec_step hind_idx_step hunif_idx_step
    hξ_step_meas hξ_step_ind hξ_step_law hind_joint_step hind_prev_step ?_
  · intro hd c
    let σ := coordSwap hd c
    have hσ_inv : ∀ m : Fin d → ℤ, (m ∘ σ) ∘ σ = m := fun m ↦ by
      ext j; simp [σ, coordSwap_def, Equiv.swap_apply_self]
    have hinj_σ : Function.Injective (fun m : Fin d → ℤ ↦ m ∘ σ) := fun m₁ m₂ h ↦ by
      simpa [hσ_inv] using congr_arg (fun g ↦ g ∘ σ) h
    have hf_c_cont : Continuous (fun x : UnitAddTorus (Fin d) ↦ f (x ∘ σ)) :=
      hf_cont.comp (continuous_pi fun j ↦ continuous_apply (σ j))
    have hf_c_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff (fun x ↦ f (x ∘ σ)) m) := by
      convert hf_sum.comp_injective hinj_σ using 1; ext m; exact mFourierCoeff_comp_equiv σ f m
    have hsub_c : projFreqSet hd (I_δ.image fun m ↦ m ∘ σ) ⊆
        projFreqSet hd (Γ.image fun m ↦ m ∘ σ) := fun k hk ↦ by
      obtain ⟨m, hm, rfl⟩ := (mem_projFreqSet_iff hd).mp hk
      exact (mem_projFreqSet_iff hd).mpr ⟨m, Finset.image_subset_image hΓ hm, rfl⟩
    have hsup_le := supNorm_sub_projCylinder_le_tsum_tail hd hf_c_cont hf_c_sum hsub_c
    rw [comp_equiv_tail_sum_eq σ hσ_inv I_δ f] at hsup_le
    linarith
  · intro hd s J₀ hsub _
    linarith [supNorm_sub_projCylinder_le_tsum_tail (Nat.add_le_of_le_sub hd s.isLt)
      hf_cont hf_sum hsub]

end Papers.arxiv_2303_17541
