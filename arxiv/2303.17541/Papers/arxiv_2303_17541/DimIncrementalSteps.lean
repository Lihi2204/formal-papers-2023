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

public import Papers.arxiv_2303_17541.DimIncrementalDefs

/-!
# Stepwise Bounds for Dimension-Incremental Sparse Fourier Recovery

Formalizes the 1D coordinate detection bound (`measureReal_detectedCoordSet_subset`, Part 1 of
Theorem III.3) and the conditional adaptive prefix step bound (`measureReal_detectedPrefixSet_step`,
Part 2 of Theorem III.3) from Section 3 of Bartel and Taubert (`arXiv:2303.17541v2`).

## Main declarations

- `Papers.arxiv_2303_17541.measureReal_detectedCoordSet_subset`: Part 1 of Theorem III.3
  (`eq:overall` item 1) for each 1D coordinate detection `I_{\{c\}}`.
- `Papers.arxiv_2303_17541.measureReal_detectedPrefixSet_step`: Part 2 of Theorem III.3
  (`eq:overall` item 2) for each adaptive dimension-incremental prefix step.

## Source correspondence

- `paper_expand.tex` (`arXiv:2303.17541v2`):
  - Section 3 (`\label{thm:overall}`, Theorem III.3, L314–353):
    `measureReal_detectedCoordSet_subset`, `measureReal_detectedPrefixSet_step`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_17541

open MeasureTheory ProbabilityTheory

/-- **Theorem III.3, Part 1 (`\label{thm:overall}`, `eq:overall` item 1)**: For each coordinate
`c : Fin d`, `P_{\{c\}}(I_δ) ⊆ detectedCoordSet c ⊆ P_{\{c\}}(Γ)` with probability at least
`1 - 3 ε`. -/
theorem measureReal_detectedCoordSet_subset {d r : ℕ} (hd : 1 ≤ d) (c : Fin d)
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
    {X_M_1 : ∀ c' : Fin d, Ω → Fin (M_1 c') → UnitAddTorus (Fin 1)}
    {idx_1 : ∀ c' : Fin d, Fin (n_1 c') → Ω → Fin (M_1 c')}
    {ξ_1 : Fin d → Fin r → Ω → UnitAddTorus (Fin (d - 1))}
    (hn_1_bound : 12 * ((projFreqSet (by omega : 1 ≤ d)
        (Γ.image fun m ↦ m ∘ coordSwap hd c)).card : ℝ) *
      (Real.log ((projFreqSet (by omega : 1 ≤ d) (Γ.image fun m ↦ m ∘ coordSwap hd c)).card : ℝ) +
        Real.log (2 * (r : ℝ) / ε)) ≤ (n_1 c : ℝ))
    (hX_M_1_meas : Measurable (X_M_1 c))
    (hrec_1 : 1 - ε ≤ μ.real {ω | IsReconstructingOn (X_M_1 c ω)
      (projFreqSet (by omega : 1 ≤ d) (Γ.image fun m ↦ m ∘ coordSwap hd c))})
    (hind_idx_1 : ProbabilityTheory.iIndepFun (idx_1 c) μ)
    (hunif_idx_1 : ∀ j : Fin (n_1 c), ProbabilityTheory.IsUniformFintype (idx_1 c j) μ)
    (hξ_1_meas : ∀ i : Fin r, Measurable (ξ_1 c i))
    (hξ_1_ind : ProbabilityTheory.iIndepFun (ξ_1 c) μ)
    (hξ_1_law : ∀ i : Fin r, ProbabilityTheory.HasLaw (ξ_1 c i) (torusVolume (d - 1)) μ)
    (hind_joint_1 : ProbabilityTheory.IndepFun
      (fun ω ↦ (X_M_1 c ω, fun i ↦ ξ_1 c i ω)) (fun ω j ↦ idx_1 c j ω) μ)
    (hδ'_1 : δ' ≤ δ / Real.sqrt 2 - 4 * l2Norm (fun x ↦ f x - fourierProj I_δ f x) -
      2 * supNorm (fun y ↦ f (y ∘ coordSwap hd c) -
        projCylinder (by omega : 1 ≤ d)
          (projFreqSet (by omega : 1 ≤ d) (Γ.image fun m ↦ m ∘ coordSwap hd c))
          (fun x ↦ f (x ∘ coordSwap hd c)) y)) :
    1 - 3 * ε ≤ μ.real {ω |
      projFreqSet (by omega : 1 ≤ d) (I_δ.image fun m ↦ m ∘ coordSwap hd c) ⊆
        detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
          (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω) c ∧
      detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
        (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω) c ⊆
        projFreqSet (by omega : 1 ≤ d) (Γ.image fun m ↦ m ∘ coordSwap hd c)} := by
  let σ := coordSwap hd c
  have hσ_inv : ∀ m : Fin d → ℤ, (m ∘ σ) ∘ σ = m := fun m ↦ by
    ext j; simp [σ, coordSwap_def, Equiv.swap_apply_self]
  let f_c : UnitAddTorus (Fin d) → ℂ := fun x ↦ f (x ∘ σ)
  have hcoeff_c : ∀ m, UnitAddTorus.mFourierCoeff f_c m = UnitAddTorus.mFourierCoeff f (m ∘ σ) :=
    mFourierCoeff_comp_equiv σ f
  have hinj_σ : Function.Injective (fun m : Fin d → ℤ ↦ m ∘ σ) := fun m₁ m₂ h ↦ by
    simpa [hσ_inv] using congr_arg (fun g ↦ g ∘ σ) h
  let I_δ_c : Finset (Fin d → ℤ) := I_δ.image fun m ↦ m ∘ σ
  have hI_δ_c : ∀ m, m ∈ I_δ_c ↔ δ ≤ ‖UnitAddTorus.mFourierCoeff f_c m‖ := fun m ↦ by
    simp only [I_δ_c, Finset.mem_image, hcoeff_c, ← hI_δ]
    exact ⟨by rintro ⟨m₀, hm₀, rfl⟩; rwa [hσ_inv], fun hm ↦ ⟨m ∘ σ, hm, hσ_inv m⟩⟩
  have hr_bound_c : 4 * ((I_δ_c.card : ℝ) + (1 / δ ^ 2) *
      (∑' m : {m : Fin d → ℤ // m ∉ I_δ_c}, ‖UnitAddTorus.mFourierCoeff f_c m.1‖) ^ 2) *
      (Real.log (I_δ_c.card : ℝ) + Real.log (1 / ε)) ≤ (r : ℝ) := by
    rw [Finset.card_image_of_injective _ hinj_σ, comp_equiv_tail_sum_eq σ hσ_inv I_δ f]
    exact hr_bound
  let J_c : Finset (Fin 1 → ℤ) := projFreqSet (by omega : 1 ≤ d) (Γ.image fun m ↦ m ∘ σ)
  have hsub_proj_c : projFreqSet (by omega : 1 ≤ d) I_δ_c ⊆ J_c := fun k hk ↦ by
    obtain ⟨m, hm, rfl⟩ := (mem_projFreqSet_iff (by omega : 1 ≤ d)).mp hk
    exact (mem_projFreqSet_iff (by omega : 1 ≤ d)).mpr ⟨m, Finset.image_subset_image hΓ hm, rfl⟩
  have hδ'_c : δ' ≤ δ / Real.sqrt 2 - 4 * l2Norm (fun x ↦ f_c x - fourierProj I_δ_c f_c x) -
      2 * supNorm (fun y ↦ f_c y - projCylinder (by omega : 1 ≤ d) J_c f_c y) := by
    rw [l2Norm_sub_fourierProj_comp_equiv σ hσ_inv I_δ f]; exact hδ'_1
  have hdet := measureReal_approxProjFourierCoeff_detected_self (by omega : 1 ≤ d)
    (hf_cont.comp (continuous_pi fun j ↦ continuous_apply (σ j)))
    (by convert hf_sum.comp_injective hinj_σ using 1; ext m; exact hcoeff_c m)
    hε0 hδ0 hI_δ_c hsub_proj_c hδ'_c hr_bound_c hn_1_bound hX_M_1_meas hrec_1 hξ_1_meas hξ_1_ind
    hξ_1_law hind_idx_1 hunif_idx_1 hind_joint_1
  refine hdet.trans_eq (congr_arg μ.real ?_)
  ext ω; simp only [Set.mem_ofPred_eq, detectedCoordSet_def, thresholdProjSet_def,
    Finset.subset_iff, Finset.mem_filter]
  exact ⟨fun h ↦ ⟨fun k hk ↦ ⟨hsub_proj_c hk, h k hk⟩, fun k hk ↦ hk.1⟩, fun h k hk ↦ (h.1 hk).2⟩

/-- **Theorem III.3, Part 2 (`\label{thm:overall}`, `eq:overall` item 2)**: At adaptive
dimension-incremental step `s : Fin (d - 1)`, `detectedPrefixSet ... (s + 1) ⊆ projFreqSet _ Γ`
deterministically and the conditional failure event where `projFreqSet _ I_δ ⊆ candFreqSet ...`
yet `¬ (projFreqSet _ I_δ ⊆ detectedPrefixSet ... (s + 1))` has probability at most `3 ε`. -/
theorem measureReal_detectedPrefixSet_step {d r : ℕ} (hd : 1 ≤ d) (s : Fin (d - 1))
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
    (hX_M_step_meas : ∀ (s' : Fin (d - 1)) (J₀ : Finset (Fin (s'.1 + 2) → ℤ)),
      J₀ ⊆ projFreqSet (by omega : s'.1 + 2 ≤ d) Γ → Measurable (X_step s' J₀))
    (hunif_idx_step : ∀ (s' : Fin (d - 1)) (J₀ : Finset (Fin (s'.1 + 2) → ℤ)),
      J₀ ⊆ projFreqSet (by omega : s'.1 + 2 ≤ d) Γ →
      ∀ j : Fin (n_step s' J₀), ProbabilityTheory.IsUniformFintype (idx_step s' J₀ j) μ)
    (hξ_step_meas : ∀ (s' : Fin (d - 1)) (i : Fin r), Measurable (ξ_step s' i))
    (hn_step_bound : ∀ (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆ J₀ → J₀ ⊆ projFreqSet (by omega : s.1 + 2 ≤ d) Γ →
      12 * (J₀.card : ℝ) * (Real.log (J₀.card : ℝ) + Real.log (2 * (r : ℝ) / ε)) ≤
        (n_step s J₀ : ℝ))
    (hrec_step : ∀ (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆ J₀ → J₀ ⊆ projFreqSet (by omega : s.1 + 2 ≤ d) Γ →
      1 - ε ≤ μ.real {ω | IsReconstructingOn (X_step s J₀ ω) J₀})
    (hind_idx_step : ∀ (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆ J₀ → J₀ ⊆ projFreqSet (by omega : s.1 + 2 ≤ d) Γ →
      ProbabilityTheory.iIndepFun (idx_step s J₀) μ)
    (hξ_step_ind : ProbabilityTheory.iIndepFun (ξ_step s) μ)
    (hξ_step_law : ∀ i : Fin r,
      ProbabilityTheory.HasLaw (ξ_step s i) (torusVolume (d - (s.1 + 2))) μ)
    (hind_joint_step : ∀ (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆ J₀ → J₀ ⊆ projFreqSet (by omega : s.1 + 2 ≤ d) Γ →
      ProbabilityTheory.IndepFun
        (fun ω ↦ (X_step s J₀ ω, fun i ↦ ξ_step s i ω)) (fun ω j ↦ idx_step s J₀ j ω) μ)
    (hind_prev_step : ∀ (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆ J₀ → J₀ ⊆ projFreqSet (by omega : s.1 + 2 ≤ d) Γ →
      ProbabilityTheory.IndepFun
        (fun ω ↦ (detectedPrefixSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
          (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
          (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
          (fun s' i ↦ ξ_step s' i ω) s.1 (by omega),
          detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
            (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω) ⟨s.1 + 1, by omega⟩))
        (fun ω ↦ (X_step s J₀ ω, (fun i ↦ ξ_step s i ω, fun j ↦ idx_step s J₀ j ω))) μ)
    (hδ'_step : ∀ (J₀ : Finset (Fin (s.1 + 2) → ℤ)),
      projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆ J₀ → J₀ ⊆ projFreqSet (by omega : s.1 + 2 ≤ d) Γ →
      δ' ≤ δ / Real.sqrt 2 - 4 * l2Norm (fun x ↦ f x - fourierProj I_δ f x) -
        2 * supNorm (fun y ↦ f y - projCylinder (by omega : s.1 + 2 ≤ d) J₀ f y)) :
    (∀ ω, detectedPrefixSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
        (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
        (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
        (fun s' i ↦ ξ_step s' i ω) (s.1 + 1) (by omega) ⊆
        projFreqSet (by omega : s.1 + 2 ≤ d) Γ) ∧
      μ.real {ω |
        projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆
          candFreqSet Γ s
            (detectedPrefixSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
              (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
              (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
              (fun s' i ↦ ξ_step s' i ω) s.1 (by omega))
            (detectedCoordSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
              (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω) ⟨s.1 + 1, by omega⟩) ∧
        ¬ (projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆
          detectedPrefixSet hd Γ f δ' (fun c' ↦ X_M_1 c' ω)
            (fun c' j ↦ idx_1 c' j ω) (fun c' i ↦ ξ_1 c' i ω)
            (fun s' J ↦ X_step s' J ω) (fun s' J j ↦ idx_step s' J j ω)
            (fun s' i ↦ ξ_step s' i ω) (s.1 + 1) (by omega))} ≤ 3 * ε := by
  let X1ω := fun ω c' ↦ X_M_1 c' ω
  let i1ω := fun ω c' j ↦ idx_1 c' j ω
  let ξ1ω := fun ω c' i ↦ ξ_1 c' i ω
  let Xsω := fun ω s' J ↦ X_step s' J ω
  let isω := fun ω s' J j ↦ idx_step s' J j ω
  let ξsω := fun ω s' i ↦ ξ_step s' i ω
  refine ⟨fun ω ↦ @detectedPrefixSet_subset d r hd Γ f δ' M_1 n_1
    (X1ω ω) (i1ω ω) (ξ1ω ω) M_step n_step (Xsω ω) (isω ω) (ξsω ω) (s.1 + 1) (by omega), ?_⟩
  let coord : Ω → Finset (Fin 1 → ℤ) := fun ω ↦
    detectedCoordSet hd Γ f δ' (X1ω ω) (i1ω ω) (ξ1ω ω) ⟨s.1 + 1, by omega⟩
  let pref : Ω → Finset (Fin (s.1 + 1) → ℤ) := fun ω ↦
    @detectedPrefixSet d r hd Γ f δ' M_1 n_1 (X1ω ω) (i1ω ω) (ξ1ω ω)
      M_step n_step (Xsω ω) (isω ω) (ξsω ω) s.1 (by omega)
  have hcoord_meas : Measurable coord := measurable_detectedCoordSet hd Γ hf_cont δ'
    ⟨s.1 + 1, by omega⟩ (hX_M_1_meas ⟨s.1 + 1, by omega⟩) (hunif_idx_1 ⟨s.1 + 1, by omega⟩)
    (hξ_1_meas ⟨s.1 + 1, by omega⟩)
  have hpref_meas : Measurable pref := @measurable_detectedPrefixSet d r hd Γ Ω _ μ f hf_cont δ'
    M_1 n_1 X_M_1 idx_1 ξ_1 hX_M_1_meas hunif_idx_1 hξ_1_meas M_step n_step X_step idx_step ξ_step
    hX_M_step_meas hunif_idx_step hξ_step_meas s.1 (by omega)
  let P_good := (projFreqSet (by omega : s.1 + 2 ≤ d) Γ).powerset.filter
    (fun J₀ ↦ projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆ J₀)
  let evCand := fun J₀ : Finset (Fin (s.1 + 2) → ℤ) ↦ {ω | candFreqSet Γ s (pref ω) (coord ω) = J₀}
  let evFail := fun J₀ : Finset (Fin (s.1 + 2) → ℤ) ↦
    {ω | projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆
      thresholdProjSet (by omega : s.1 + 2 ≤ d) J₀
        (fun j ↦ X_step s J₀ ω (idx_step s J₀ j ω)) f δ' (fun i ↦ ξ_step s i ω)}ᶜ
  have hfail_meas : ∀ J₀ ∈ P_good, MeasurableSet (evFail J₀) := fun J₀ hJ₀ ↦ by
    have hJ₀_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ₀).1
    exact (measurableSet_comp₁_countable
      (measurable_thresholdProjSet (by omega : s.1 + 2 ≤ d) hf_cont J₀ δ'
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_eval_idx (hX_M_step_meas s J₀ hJ₀_sub)
          (hunif_idx_step s J₀ hJ₀_sub j).measurable_of_discrete)
        (hξ_step_meas s))
      (fun S ↦ projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆ S)).compl
  have hcand_meas : ∀ J₀ : Finset (Fin (s.1 + 2) → ℤ), MeasurableSet (evCand J₀) := fun J₀ ↦
    measurableSet_comp₂_countable hpref_meas hcoord_meas (fun a b ↦ candFreqSet Γ s a b = J₀)
  have hdecomp : {ω | projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆
        candFreqSet Γ s (pref ω) (coord ω) ∧
      ¬ (projFreqSet (by omega : s.1 + 2 ≤ d) I_δ ⊆
        @detectedPrefixSet d r hd Γ f δ' M_1 n_1 (X1ω ω) (i1ω ω) (ξ1ω ω)
          M_step n_step (Xsω ω) (isω ω) (ξsω ω) (s.1 + 1) (by omega))} =
      ⋃ J₀ ∈ P_good, (evCand J₀ ∩ evFail J₀) := by
    ext ω
    simp only [P_good, evCand, evFail, Finset.mem_filter, Finset.mem_powerset, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, exists_prop]
    have hsucc := @detectedPrefixSet_succ d r hd Γ f δ' M_1 n_1
      (X1ω ω) (i1ω ω) (ξ1ω ω) M_step n_step (Xsω ω) (isω ω) (ξsω ω) s.1 (by omega)
    exact ⟨fun ⟨hsub, hfail⟩ ↦ ⟨_, ⟨by rw [candFreqSet_def]; exact Finset.inter_subset_right,
      hsub⟩, rfl, by rwa [hsucc] at hfail⟩,
      by rintro ⟨_, ⟨_, hsub⟩, rfl, hfail⟩; exact ⟨hsub, by rwa [hsucc]⟩⟩
  rw [hdecomp]
  refine (measureReal_biUnion_finset (μ := μ) (s := P_good)
    (f := fun J₀ ↦ evCand J₀ ∩ evFail J₀)
    (fun J₁ _ J₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1))
    (fun J₀ hJ₀ ↦ (hcand_meas J₀).inter (hfail_meas J₀ hJ₀))).trans_le ?_
  have hprod_eq : ∀ J₀ ∈ P_good,
      μ.real (evCand J₀ ∩ evFail J₀) = μ.real (evCand J₀) * μ.real (evFail J₀) := fun J₀ hJ₀ ↦
    let hJ₀' := Finset.mem_filter.mp hJ₀
    step_cand_indep_fail s hf_cont δ' I_δ Γ J₀ pref coord
      (X_step s J₀) (idx_step s J₀) (ξ_step s)
      (hind_prev_step J₀ hJ₀'.2 (Finset.mem_powerset.mp hJ₀'.1))
  rw [Finset.sum_congr rfl hprod_eq]
  refine (Finset.sum_le_sum fun J₀ hJ₀ ↦ mul_le_mul_of_nonneg_left
    (b := μ.real (evFail J₀)) (c := 3 * ε) ?_ measureReal_nonneg).trans ?_
  · have hJ₀' := Finset.mem_filter.mp hJ₀
    have hJ₀_sub := Finset.mem_powerset.mp hJ₀'.1
    exact step_fail_prob_le (by omega : s.1 + 2 ≤ d) hf_cont hf_sum hε0 hδ0 hI_δ hJ₀'.2
      (hδ'_step J₀ hJ₀'.2 hJ₀_sub) hr_bound (hn_step_bound J₀ hJ₀'.2 hJ₀_sub)
      (hX_M_step_meas s J₀ hJ₀_sub) (hrec_step J₀ hJ₀'.2 hJ₀_sub) (hξ_step_meas s)
      hξ_step_ind hξ_step_law (hind_idx_step J₀ hJ₀'.2 hJ₀_sub) (hunif_idx_step s J₀ hJ₀_sub)
      (hind_joint_step J₀ hJ₀'.2 hJ₀_sub)
  · rw [← Finset.sum_mul]
    have hsum_cand : ∑ J₀ ∈ P_good, μ.real (evCand J₀) ≤ 1 :=
      (measureReal_biUnion_finset (μ := μ) (s := P_good) (f := fun J₀ ↦ evCand J₀)
        (fun J₁ _ J₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂))
        (fun J₀ _ ↦ hcand_meas J₀)).symm.trans_le
        (ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using measure_mono (μ := μ) (Set.subset_univ _)))
    exact (mul_le_mul_of_nonneg_right hsum_cand (by linarith)).trans_eq (one_mul _)

end Papers.arxiv_2303_17541
