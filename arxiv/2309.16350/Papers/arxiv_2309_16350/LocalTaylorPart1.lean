module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350 (v2), https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16350.LocalTaylorSteps

import Mathlib.Topology.Compactness.Compact

/-!
# Local Intrinsic Taylor Estimate from Part-1 Regularity (`th:main_loc`)

Proof of the local intrinsic Taylor bound under `LocalPart1Qual` on compact thickenings
(`localTaylor_of_step_compact`, `localTaylor_of_part1_compact`,
`localTaylor_homogeneous_of_part1_compact`, `localTaylor_galilean_of_part1_compact`) and open
neighborhoods `U, Ω₀` around any basepoint `ζ₀ ∈ Ω` (`localTaylor_of_part1_nbhd`,
`localTaylor_homogeneous_of_part1_nbhd`, `localTaylor_galilean_of_part1_nbhd`) for Section 5 of
`arXiv:2309.16350v2` under standard Lean axioms.

## Source correspondence

* `ManfrediniPagliaraniPolidoro_arxiv.tex` (`arXiv:2309.16350v2`):
  - Section 5, Theorem `th:main_loc` (Taylor formula, Steps I–II):
    `localTaylor_of_part1_compact`, `localTaylor_of_part1_nbhd`,
    `localTaylor_homogeneous_of_part1_nbhd`, `localTaylor_galilean_of_part1_nbhd`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16350

open Finset Filter KineticTransport Metric Set Topology
open scoped NNReal

variable {d : ℕ}

/-! ### 1. Local Steps I–II Engine on Compact Thickenings -/

private lemma abs_one_sub_le_one {s : ℝ} (hs : s ∈ Set.uIcc (0 : ℝ) 1) : |1 - s| ≤ 1 := by
  rw [Set.uIcc_of_le zero_le_one, Set.mem_Icc] at hs
  rw [abs_le]; constructor <;> linarith

/-- Abstract local Steps I–II intrinsic Taylor approximation on a thickening chain
`K_cap ⊆ K₁ ⊆ K₂ ⊆ Ω` with compact nonempty `K₂`, parametrized by a control functional `N`
bounding the homogeneous `K₂`-seminorm and spatial derivative steps. -/
theorem localTaylor_of_step_compact {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K_cap K₁ K₂ : Set (KolmogorovGroup B.toCLM)} {ρ ρ₁ θ α : ℝ}
    (hΩ : IsOpen Ω) (hK₂ : IsCompact K₂) (hK₂ne : K₂.Nonempty)
    (hK₂Ω : K₂ ⊆ Ω) (hρ : 0 < ρ)
    (hthick_cap : ∀ z ∈ K_cap, ∀ q : KolmogorovGroup B.toCLM, dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ →
      q ∈ K₁)
    (hρ₁ : 0 < ρ₁)
    (hthick₁ : ∀ z ∈ K₁, ∀ q : KolmogorovGroup B.toCLM, dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ₁ →
      q ∈ K₂)
    (hθ : 0 < θ) (hα : 0 < α)
    (N : ℝ → (KolmogorovGroup B.toCLM → ℝ) → ℝ)
    (hN_nn : ∀ a f, 0 ≤ N a f)
    (hsem_le_N : ∀ a f, localIntrinsicHolderSeminorm B Ω K₂ θ a f ≤ N a f)
    (hX_step : ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < α →
      ∃ C_γ ≥ (0 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ α u →
        N (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ≤ C_γ * N α u)
    (hx_loc_holder : ∃ δ_x > 0, ∃ C_x ≥ (0 : ℝ),
      ∀ {f : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ (α - (1 + θ) * ((Nat.ceil (α / (1 + θ)) - 1 : ℕ) : ℝ)) f →
        ∀ z ∈ K₁, ∀ h : VecSpace d, ‖h‖ ≤ δ_x →
          (⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ Ω ∧
            |f ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ - f z| ≤
              C_x * N (α - (1 + θ) * ((Nat.ceil (α / (1 + θ)) - 1 : ℕ) : ℝ)) f *
                ‖h‖ ^ ((α - (1 + θ) * ((Nat.ceil (α / (1 + θ)) - 1 : ℕ) : ℝ)) / (1 + θ))) :
    ∃ δ_q > 0, ∃ c > 0, ∀ {u : KolmogorovGroup B.toCLM → ℝ},
      InLocalIntrinsicHolder B Ω θ α u → LocalPart1Qual B Ω θ α u →
      ∀ z₀ ∈ K_cap, ∀ z ∈ K_cap, quasiDistB θ B z z₀ ≤ δ_q →
        |u z - intrinsicTaylorPolyB B θ α u z₀ z| ≤
          c * N α u * quasiDistB θ B z z₀ ^ α := by
  let δ₂ : ℝ := domainExitRadius B Ω K₂
  have hδ₂ : 0 < δ₂ := domainExitRadius_pos hΩ hK₂ hK₂ne hK₂Ω
  obtain ⟨δ_x, hδ_x, C_x, hC_x, hx_loc⟩ := hx_loc_holder
  let m : ℕ := Nat.ceil (α / (1 + θ)) - 1
  let S_m : Finset (Fin d → ℕ) :=
    (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun γ ↦ multiNorm γ = m)
  let SX : Finset (Fin d → ℕ) :=
    Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor (α / (1 + θ)) + 1))
  let SV_fun : (Fin d → ℕ) → Finset (Fin d → ℕ) := fun γ ↦
    Fintype.piFinset (fun _ : Fin d ↦
      Finset.range (Nat.floor (α - (1 + θ) * (multiNorm γ : ℝ)) + 1))
  let CX_fun : (Fin d → ℕ) → ℝ := fun γ ↦
    if hγ : (1 + θ) * (multiNorm γ : ℝ) < α then Classical.choose (hX_step γ hγ) else 0
  have hCX_spec : ∀ γ, (hγ : (1 + θ) * (multiNorm γ : ℝ) < α) →
      0 ≤ CX_fun γ ∧ ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ α u →
        N (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ≤ CX_fun γ * N α u := by
    intro γ hγ; dsimp only [CX_fun]; split_ifs
    exact Classical.choose_spec (hX_step γ hγ)
  have hCX_nn : ∀ γ, 0 ≤ CX_fun γ := fun γ ↦ by
    by_cases hγ : (1 + θ) * (multiNorm γ : ℝ) < α
    · exact (hCX_spec γ hγ).1
    · dsimp only [CX_fun]; split_ifs; rfl
  let CZ_fun : (Fin d → ℕ) → ℝ := fun γ ↦
    if hγ : (1 + θ) * (multiNorm γ : ℝ) < α then
      Classical.choose (abs_sub_taylorZB_of_pos_loc hB hΩ hK₂ hK₂ne hK₂Ω hθ (sub_pos.mpr hγ))
    else 0
  have hCZ_spec : ∀ γ, (hγ : (1 + θ) * (multiNorm γ : ℝ) < α) →
      0 < CZ_fun γ ∧ ∀ {u : KolmogorovGroup B.toCLM → ℝ},
          InLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (multiNorm γ : ℝ)) u →
          ∀ {z : KolmogorovGroup B.toCLM}, z ∈ K₂ → ∀ h : VecSpace d,
            (∀ s : ℝ, |s| ≤ 1 → ∀ k ≤ d,
              (⟨z.t, (z.ξ.1, z.ξ.2 + s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
                (h.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₂) →
            ‖h‖ < δ₂ →
            |u ⟨z.t, (z.ξ.1, z.ξ.2 + h)⟩ -
                ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦
                    Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1)).filter
                    (fun β ↦ multiNorm β ≤ Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1),
                  (partialVB B β u z / (multiFactorial β : ℝ)) * multiPow h β| ≤
              CZ_fun γ * localIntrinsicHolderSeminorm B Ω K₂ θ
                (α - (1 + θ) * (multiNorm γ : ℝ)) u * ‖h‖ ^ (α - (1 + θ) * (multiNorm γ : ℝ)) := by
    intro γ hγ; dsimp only [CZ_fun]; split_ifs
    exact Classical.choose_spec
      (abs_sub_taylorZB_of_pos_loc hB hΩ hK₂ hK₂ne hK₂Ω hθ (sub_pos.mpr hγ))
  let CY_fun : (Fin d → ℕ) → (Fin d → ℕ) → ℝ := fun γ β ↦
    if hγβ : (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) < α then
      Classical.choose (abs_sub_taylorYB_of_pos_loc (B := B) hΩ hK₂ hK₂ne hK₂Ω hθ
        (sub_pos.mpr hγβ))
    else 0
  have hCY_spec : ∀ γ β, (hγβ : (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) < α) →
      0 < CY_fun γ β ∧ ∀ {u : KolmogorovGroup B.toCLM → ℝ},
          InLocalIntrinsicHolder B Ω θ
            (α - ((1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ))) u →
          ∀ {z : KolmogorovGroup B.toCLM}, z ∈ K₂ → ∀ {τ : ℝ}, |τ| < δ₂ →
            |u (expYB B τ z) -
                ∑ j ∈ Finset.range ((Nat.ceil ((α - ((1 + θ) * (multiNorm γ : ℝ) +
                    (multiNorm β : ℝ))) / θ) - 1) + 1),
                  (τ ^ j / (j.factorial : ℝ)) * iterYBDeriv B j u z| ≤
              CY_fun γ β * localIntrinsicHolderSeminorm B Ω K₂ θ
                  (α - ((1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ))) u *
                |τ| ^ ((α - ((1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ))) / θ) := by
    intro γ β hγβ; dsimp only [CY_fun]; split_ifs
    exact Classical.choose_spec
      (abs_sub_taylorYB_of_pos_loc (B := B) hΩ hK₂ hK₂ne hK₂Ω hθ (sub_pos.mpr hγβ))
  have hCZ_nn : ∀ γ, 0 ≤ CZ_fun γ := fun γ ↦ by
    by_cases hγ : (1 + θ) * (multiNorm γ : ℝ) < α
    · exact (hCZ_spec γ hγ).1.le
    · dsimp only [CZ_fun]; split_ifs; rfl
  have hCY_nn : ∀ γ β, 0 ≤ CY_fun γ β := fun γ β ↦ by
    by_cases hγβ : (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) < α
    · exact (hCY_spec γ β hγβ).1.le
    · dsimp only [CY_fun]; split_ifs; rfl
  let C_m : ℝ := ∑ γ ∈ S_m, CX_fun γ
  have hCm_nn : 0 ≤ C_m := Finset.sum_nonneg fun γ _ ↦ hCX_nn γ
  let C₁ : ℝ := (∑ γ ∈ S_m, ((1 : ℝ) / (multiFactorial γ : ℝ))) * (C_x * C_m)
  let C₂ : ℝ := ∑ γ ∈ SX, (1 / (multiFactorial γ : ℝ)) * CZ_fun γ * CX_fun γ
  let C₃ : ℝ := ∑ γ ∈ SX, ∑ β ∈ SV_fun γ,
    (1 / ((multiFactorial γ : ℝ) * (multiFactorial β : ℝ))) * CY_fun γ β * CX_fun γ
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (mul_nonneg hC_x hCm_nn)
  have hC₂_nn : 0 ≤ C₂ := Finset.sum_nonneg fun γ _ ↦
    mul_nonneg (mul_nonneg (by positivity) (hCZ_nn γ)) (hCX_nn γ)
  have hC₃_nn : 0 ≤ C₃ := Finset.sum_nonneg fun γ _ ↦
    Finset.sum_nonneg fun β _ ↦
      mul_nonneg (mul_nonneg (by positivity) (hCY_nn γ β)) (hCX_nn γ)
  let δ_q : ℝ := min ((δ₂ / 2) ^ (1 / θ))
    (min ((min ρ δ_x) ^ (1 / (1 + θ))) (min (ρ / 2) (δ₂ / 2)))
  have hδq_pos : 0 < δ_q := by
    have h1 : 0 < 1 + θ := by linarith
    have h2 : 0 < min ρ δ_x := lt_min hρ hδ_x
    dsimp [δ_q]; positivity
  refine ⟨δ_q, hδq_pos, C₁ + C₂ + C₃ + 1, by linarith,
    fun {u} hu hu_part z₀ hz₀ z hz hqd ↦ ?_⟩
  let M : ℝ := N α u
  have hM : 0 ≤ M := hN_nn α u
  let R : ℝ := quasiDistB θ B z z₀
  have hR : 0 ≤ R := quasiDistB_nonneg θ B z z₀
  let z₁ : KolmogorovGroup B.toCLM := expYB B (z.t - z₀.t) z₀
  let z₂ : KolmogorovGroup B.toCLM := ⟨z₁.t, (z₁.ξ.1, z.ξ.2)⟩
  have hz₁t : z₁.t = z.t := by simp [z₁]
  have hz₂t : z₂.t = z.t := hz₁t
  have hz₂v : z₂.ξ.2 = z.ξ.2 := rfl
  let τ : ℝ := z.t - z₀.t
  let hx : VecSpace d := z.ξ.1 - z₁.ξ.1
  let hv : VecSpace d := z.ξ.2 - z₁.ξ.2
  have hinv_t : (z₀⁻¹ * z).t = τ := KolmogorovGroup.inv_mul_t z₀ z
  have hinv_ξ : (z₀⁻¹ * z).ξ = (hx, hv) := by
    have he := KolmogorovGroup.inv_expYB_sub_mul_ξ (B := B.toCLM) z₀ z
    have heq1 : KolmogorovGroup.expYB (z.t - z₀.t) z₀ = z₁ := rfl
    rw [heq1, KolmogorovGroup.inv_mul_ξ, hz₁t, sub_self, zero_smul, NormedSpace.exp_zero,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at he
    exact he.symm
  have hR_eq : R = |τ| ^ (1 / θ) + ‖hx‖ ^ (1 / (1 + θ)) + ‖hv‖ := by
    dsimp only [R]; rw [quasiDistB_eq_add, hinv_t, hinv_ξ, add_comm 1 θ]
  have hτ_bd : |τ| ≤ R ^ θ := by
    have hle : |τ| ^ (1 / θ) ≤ R := by
      have : 0 ≤ ‖hx‖ ^ (1 / (1 + θ)) := by positivity
      have : 0 ≤ ‖hv‖ := norm_nonneg _
      linarith [hR_eq]
    calc |τ| = (|τ| ^ (1 / θ)) ^ θ := by
          rw [← Real.rpow_mul (abs_nonneg τ), one_div_mul_cancel hθ.ne', Real.rpow_one]
      _ ≤ R ^ θ := Real.rpow_le_rpow (by positivity) hle hθ.le
  have hhx_bd : ‖hx‖ ≤ R ^ (1 + θ) := by
    have h1θ : 0 < 1 + θ := by linarith
    have hle : ‖hx‖ ^ (1 / (1 + θ)) ≤ R := by
      have : 0 ≤ |τ| ^ (1 / θ) := by positivity
      have : 0 ≤ ‖hv‖ := norm_nonneg _
      linarith [hR_eq]
    calc ‖hx‖ = (‖hx‖ ^ (1 / (1 + θ))) ^ (1 + θ) := by
          rw [← Real.rpow_mul (norm_nonneg hx), one_div_mul_cancel h1θ.ne', Real.rpow_one]
      _ ≤ R ^ (1 + θ) := Real.rpow_le_rpow (by positivity) hle h1θ.le
  have hhv_bd : ‖hv‖ ≤ R := by
    have : 0 ≤ |τ| ^ (1 / θ) := by positivity
    have : 0 ≤ ‖hx‖ ^ (1 / (1 + θ)) := by positivity
    linarith [hR_eq]
  have hτ_δ₂ : |τ| < δ₂ := by
    have h1 : |τ| ^ (1 / θ) ≤ (δ₂ / 2) ^ (1 / θ) := by
      have : 0 ≤ ‖hx‖ ^ (1 / (1 + θ)) := by positivity
      have : 0 ≤ ‖hv‖ := norm_nonneg _
      exact (by linarith [hR_eq] : |τ| ^ (1 / θ) ≤ R).trans (hqd.trans (min_le_left _ _))
    have h2 : |τ| ≤ δ₂ / 2 := by
      calc |τ| = (|τ| ^ (1 / θ)) ^ θ := by
            rw [← Real.rpow_mul (abs_nonneg τ), one_div_mul_cancel hθ.ne', Real.rpow_one]
        _ ≤ ((δ₂ / 2) ^ (1 / θ)) ^ θ := Real.rpow_le_rpow (by positivity) h1 hθ.le
        _ = δ₂ / 2 := by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ.ne',
            Real.rpow_one]
    exact h2.trans_lt (half_lt_self hδ₂)
  have hhx_min : ‖hx‖ ≤ min ρ δ_x := by
    have h1θ : 0 < 1 + θ := by linarith
    have h1 : ‖hx‖ ^ (1 / (1 + θ)) ≤ (min ρ δ_x) ^ (1 / (1 + θ)) := by
      have : 0 ≤ |τ| ^ (1 / θ) := by positivity
      have : 0 ≤ ‖hv‖ := norm_nonneg _
      exact (by linarith [hR_eq] : ‖hx‖ ^ (1 / (1 + θ)) ≤ R).trans
        (hqd.trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc ‖hx‖ = (‖hx‖ ^ (1 / (1 + θ))) ^ (1 + θ) := by
          rw [← Real.rpow_mul (norm_nonneg hx), one_div_mul_cancel h1θ.ne', Real.rpow_one]
      _ ≤ ((min ρ δ_x) ^ (1 / (1 + θ))) ^ (1 + θ) := Real.rpow_le_rpow (by positivity) h1 h1θ.le
      _ = min ρ δ_x := by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1θ.ne',
          Real.rpow_one]
  have hhx_ρ : ‖hx‖ ≤ ρ := hhx_min.trans (min_le_left _ _)
  have hhx_δx : ‖hx‖ ≤ δ_x := hhx_min.trans (min_le_right _ _)
  have hhv_ρ : ‖hv‖ ≤ ρ / 2 :=
    hhv_bd.trans (hqd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hhv_δ₂ : ‖hv‖ < δ₂ :=
    (hhv_bd.trans (hqd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))))).trans_lt (half_lt_self hδ₂)
  have hK₁K₂ : K₁ ⊆ K₂ := fun q hq ↦ hthick₁ q hq q (by simp [hρ₁.le])
  have hz₀_K₂ : z₀ ∈ K₂ := hK₁K₂ (hthick_cap z₀ hz₀ z₀ (by simp [hρ.le]))
  have hsegX_K₁ : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      (⟨z₂.t, (z₂.ξ.1 + s • hx, z₂.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ K₁ := fun s hs ↦ by
    refine hthick_cap z hz _ ?_
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, hz₂t, sub_self, abs_zero, max_le_iff]
    refine ⟨hρ.le, ?_⟩
    have hdiff : z.ξ - (⟨z₂.t, (z₂.ξ.1 + s • hx, z₂.ξ.2)⟩ : KolmogorovGroup B.toCLM).ξ =
        ((1 - s) • hx, 0) := by
      ext <;> simp [z₂, hx, sub_smul, one_smul]; abel
    rw [hdiff, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg hx) (abs_one_sub_le_one hs)).trans hhx_ρ
  have hz₂_K₁ : z₂ ∈ K₁ := by simpa using hsegX_K₁ 0 left_mem_uIcc
  have hsegV_K₁ : ∀ s : ℝ, |s| ≤ 1 → ∀ k ≤ d,
      (⟨z₁.t, (z₁.ξ.1, z₁.ξ.2 + s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
        (hv.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁ := fun s hs k _ ↦ by
    refine hthick_cap z hz _ ?_
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, hz₁t, sub_self, abs_zero, max_le_iff]
    refine ⟨hρ.le, ?_⟩
    let vk := ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k), (hv.ofLp i) • coordBasis i
    have hdiff : z.ξ - (⟨z₁.t, (z₁.ξ.1, z₁.ξ.2 + s • vk)⟩ : KolmogorovGroup B.toCLM).ξ =
        (hx, hv - s • vk) := by
      ext <;> simp [hx, hv, sub_eq_add_neg]; abel
    rw [hdiff]
    have h2 : ‖hv - s • vk‖ ≤ ρ := by
      have hvk : ‖vk‖ ≤ ‖hv‖ := norm_partial_coord_le hv k
      calc ‖hv - s • vk‖
        _ ≤ ‖hv‖ + ‖s • vk‖ := norm_sub_le _ _
        _ = ‖hv‖ + |s| * ‖vk‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖hv‖ + 1 * ‖hv‖ := add_le_add le_rfl (mul_le_mul hs hvk (norm_nonneg _) zero_le_one)
        _ ≤ ρ := by linarith
    exact (Prod.norm_mk _ _).le.trans (max_le hhx_ρ h2)
  have hz₁_K₂ : z₁ ∈ K₂ := hK₁K₂ (by simpa using hsegV_K₁ 0 (by simp) 0 (Nat.zero_le d))
  have hz₁_inv : (z₁⁻¹ * z).t = 0 ∧ (z₁⁻¹ * z).ξ = (hx, hv) := by
    refine ⟨by rw [KolmogorovGroup.inv_mul_t, hz₁t, sub_self], ?_⟩
    rw [KolmogorovGroup.inv_mul_ξ, hz₁t, sub_self, zero_smul, NormedSpace.exp_zero,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    rfl
  have hz₂_inv : (z₂⁻¹ * z).t = 0 ∧ (z₂⁻¹ * z).ξ = (hx, 0) := by
    rw [KolmogorovGroup.inv_mul_eq, hz₂t, sub_self, zero_smul, NormedSpace.exp_zero,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    exact ⟨rfl, by ext <;> simp [z₂, hx]⟩
  have hT_z₂ := intrinsicTaylorPolyB_eq_spatial_at (B := B) hθ hα u hz₂_inv.1 hz₂_inv.2
  have hT_z₁ := intrinsicTaylorPolyB_eq_spatial_vel_at (B := B) hθ hα u hz₁_inv.1 hz₁_inv.2
  have hT_z₀ := intrinsicTaylorPolyB_eq_full_split (B := B) hθ hα u hinv_t hinv_ξ
  have hI₁ : |u z - intrinsicTaylorPolyB B θ α u z₂ z| ≤ C₁ * M * R ^ α := by
    rw [hT_z₂]
    obtain ⟨_, hγX0, _, hαX⟩ := ceil_decomp_loc hα (by linarith : 0 < 1 + θ)
    have hm_lt : (1 + θ) * (m : ℝ) < α := by linarith
    have hsp := abs_sub_taylorXB_of_step hB hΩ (K₁ := K₁) ((hK₁K₂ : K₁ ⊆ K₂).trans hK₂Ω) hθ hα
      (by positivity : 0 ≤ C_x * C_m * M) hu_part.spatialPart1 hz₂t hz₂v hsegX_K₁
      (fun γ hγ_norm s hs ↦ ?_)
    · have hpow_hx : ‖z.ξ.1 - z₂.ξ.1‖ ^ (α / (1 + θ)) ≤ R ^ α := by
        rw [show z.ξ.1 - z₂.ξ.1 = hx from rfl]
        exact (Real.rpow_le_rpow (norm_nonneg _) hhx_bd
          (div_pos hα (by linarith)).le).trans_eq
          (by rw [← Real.rpow_mul hR]; congr 1; field_simp [(by linarith : 0 < 1 + θ).ne'])
      exact hsp.trans (mul_le_mul (by dsimp only [C₁, M]; exact le_of_eq (by ring)) hpow_hx
        (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hC₁_nn hM))
    · have hγ_mem : γ ∈ S_m := Finset.mem_filter.mpr
        ⟨Finset.mem_Iic.mpr fun j ↦ by
          dsimp only [m]; rw [← hγ_norm, multiNorm_apply]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j), hγ_norm⟩
      have hγ_lt : (1 + θ) * (multiNorm γ : ℝ) < α := by rwa [hγ_norm]
      have hpx_reg : InLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (m : ℝ)) (partialXB B γ u) := by
        have h := ((localSpatialPart1Qual_iff B Ω θ α u).mp hu_part.spatialPart1 γ hγ_lt).2
        rwa [hγ_norm] at h
      have hs_hx : ‖s • (z.ξ.1 - z₂.ξ.1)‖ ≤ δ_x := by
        rw [show z.ξ.1 - z₂.ξ.1 = hx from rfl, norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg hx) hs.2).trans hhx_δx
      have hbd := (hx_loc hpx_reg z₂ hz₂_K₁ (s • (z.ξ.1 - z₂.ξ.1)) hs_hx).2
      have hcx_le : CX_fun γ ≤ C_m :=
        Finset.single_le_sum (fun γ' _ ↦ hCX_nn γ') hγ_mem
      have hN_le : N (α - (1 + θ) * (m : ℝ)) (partialXB B γ u) ≤ C_m * M := by
        have hn := (hCX_spec γ hγ_lt).2 hu; rw [hγ_norm] at hn
        exact hn.trans (mul_le_mul_of_nonneg_right hcx_le hM)
      refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
      calc C_x * N (α - (1 + θ) * (m : ℝ)) (partialXB B γ u)
        _ ≤ C_x * (C_m * M) := mul_le_mul_of_nonneg_left hN_le hC_x
        _ = C_x * C_m * M := by ring
  have hI₂ : |intrinsicTaylorPolyB B θ α u z₂ z - intrinsicTaylorPolyB B θ α u z₁ z| ≤
      C₂ * M * R ^ α := by
    rw [hT_z₂, ← sum_piFinset_filter_eq_Iic_loc (by linarith : 0 < 1 + θ) hα le_rfl, hT_z₁,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ γ ∈ SX, |(if (1 + θ) * (multiNorm γ : ℝ) < α then
            (partialXB B γ u z₂ / (multiFactorial γ : ℝ)) * multiPow hx γ else 0) -
          (if (1 + θ) * (multiNorm γ : ℝ) < α then
            (multiPow hx γ / (multiFactorial γ : ℝ)) *
              ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦
                  Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1)).filter
                  (fun β ↦ multiNorm β ≤ Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1),
                (partialVB B β (partialXB B γ u) z₁ / (multiFactorial β : ℝ)) *
                  multiPow hv β else 0)|
      _ ≤ ∑ γ ∈ SX, (1 / (multiFactorial γ : ℝ)) * CZ_fun γ * CX_fun γ * M * R ^ α := by
        refine Finset.sum_le_sum fun γ _ ↦ ?_
        split_ifs with hγ
        · let Sβ := (Finset.Iic (fun _ : Fin d ↦
              Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1)).filter
            (fun β ↦ multiNorm β ≤ Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1)
          let polyZ := ∑ β ∈ Sβ,
            (partialVB B β (partialXB B γ u) z₁ / (multiFactorial β : ℝ)) * multiPow hv β
          have hfact :
              (partialXB B γ u z₂ / (multiFactorial γ : ℝ)) * multiPow hx γ -
                (multiPow hx γ / (multiFactorial γ : ℝ)) * polyZ =
              (multiPow hx γ / (multiFactorial γ : ℝ)) *
                (partialXB B γ u ⟨z₁.t, (z₁.ξ.1, z₁.ξ.2 + hv)⟩ - polyZ) := by
            have hz₂_eq : z₂ = ⟨z₁.t, (z₁.ξ.1, z₁.ξ.2 + hv)⟩ := by
              ext <;> simp [z₂, hv]
            rw [← hz₂_eq]; ring
          rw [hfact, abs_mul, abs_div, Nat.abs_cast]
          have hpx_reg :
              InLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) :=
            ((localSpatialPart1Qual_iff B Ω θ α u).mp hu_part.spatialPart1 γ hγ).2
          have hpx_sem : localIntrinsicHolderSeminorm B Ω K₂ θ
              (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ≤ CX_fun γ * M :=
            (hsem_le_N _ _).trans ((hCX_spec γ hγ).2 hu)
          have hrem := (hCZ_spec γ hγ).2 hpx_reg hz₁_K₂ hv
            (fun s hs k hk ↦ hK₁K₂ (hsegV_K₁ s hs k hk)) hhv_δ₂
          change |partialXB B γ u ⟨z₁.t, (z₁.ξ.1, z₁.ξ.2 + hv)⟩ - polyZ| ≤ _ at hrem
          calc (|multiPow hx γ| / (multiFactorial γ : ℝ)) *
                |partialXB B γ u ⟨z₁.t, (z₁.ξ.1, z₁.ξ.2 + hv)⟩ - polyZ|
            _ ≤ (|multiPow hx γ| / (multiFactorial γ : ℝ)) *
                  (CZ_fun γ * localIntrinsicHolderSeminorm B Ω K₂ θ
                      (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) *
                    ‖hv‖ ^ (α - (1 + θ) * (multiNorm γ : ℝ))) :=
              mul_le_mul_of_nonneg_left hrem (by positivity)
            _ ≤ (|multiPow hx γ| / (multiFactorial γ : ℝ)) *
                  (CZ_fun γ * (CX_fun γ * M) * ‖hv‖ ^ (α - (1 + θ) * (multiNorm γ : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpx_sem (hCZ_nn γ)) (by positivity)) (by positivity)
            _ = (1 / (multiFactorial γ : ℝ)) * CZ_fun γ * CX_fun γ * M *
                  (|multiPow hx γ| * ‖hv‖ ^ (α - (1 + θ) * (multiNorm γ : ℝ))) := by ring
            _ ≤ (1 / (multiFactorial γ : ℝ)) * CZ_fun γ * CX_fun γ * M * R ^ α :=
              mul_le_mul_of_nonneg_left (multiPow_rpow_le_loc hα hhx_bd γ (sub_pos.mpr hγ)
                (norm_nonneg hv) hhv_bd)
                (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hCZ_nn γ)) (hCX_nn γ)) hM)
        · simp only [sub_self, abs_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hCZ_nn γ))
            (hCX_nn γ)) hM) (Real.rpow_nonneg hR _)
      _ = C₂ * M * R ^ α := by simp only [C₂, Finset.sum_mul]
  have hI₃ : |intrinsicTaylorPolyB B θ α u z₁ z - intrinsicTaylorPolyB B θ α u z₀ z| ≤
      C₃ * M * R ^ α := by
    rw [hT_z₁, hT_z₀, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ γ ∈ SX, |(if (1 + θ) * (multiNorm γ : ℝ) < α then
            (multiPow hx γ / (multiFactorial γ : ℝ)) *
              ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦
                  Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1)).filter
                  (fun β ↦ multiNorm β ≤ Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1),
                (partialVB B β (partialXB B γ u) z₁ / (multiFactorial β : ℝ)) *
                  multiPow hv β else 0) -
          (if (1 + θ) * (multiNorm γ : ℝ) < α then
            ∑ β ∈ SV_fun γ, if (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) < α then
              (multiPow hx γ * multiPow hv β / ((multiFactorial γ : ℝ) *
                  (multiFactorial β : ℝ))) *
                ∑ k ∈ Finset.range ((Nat.ceil ((α - ((1 + θ) * (multiNorm γ : ℝ) +
                    (multiNorm β : ℝ))) / θ) - 1) + 1),
                  (τ ^ k / (k.factorial : ℝ)) *
                    iterYBDeriv B k (partialVB B β (partialXB B γ u)) z₀ else 0
          else 0)|
      _ ≤ ∑ γ ∈ SX, ∑ β ∈ SV_fun γ,
            (1 / ((multiFactorial γ : ℝ) * (multiFactorial β : ℝ))) * CY_fun γ β * CX_fun γ *
              M * R ^ α := by
        refine Finset.sum_le_sum fun γ _ ↦ ?_
        split_ifs with hγ
        · have heq_Iic := sum_piFinset_filter_eq_Iic_loc (d := d) (c := 1) zero_lt_one
            (sub_pos.mpr hγ) le_rfl
            (fun β ↦ (partialVB B β (partialXB B γ u) z₁ / (multiFactorial β : ℝ)) *
              multiPow hv β)
          simp only [div_one, one_mul] at heq_Iic
          have hbody :
              (∑ β ∈ (Finset.Iic (fun _ : Fin d ↦
                  Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1)).filter
                  (fun β ↦ multiNorm β ≤ Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1),
                (partialVB B β (partialXB B γ u) z₁ / (multiFactorial β : ℝ)) *
                  multiPow hv β) =
              ∑ β ∈ SV_fun γ, if (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) < α then
                (partialVB B β (partialXB B γ u) z₁ / (multiFactorial β : ℝ)) *
                  multiPow hv β else 0 := by
            rw [← heq_Iic]; simp only [SV_fun]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            simp only [lt_sub_iff_add_lt']
          rw [hbody, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
          split_ifs with hγβ
          · let polyY := ∑ k ∈ Finset.range ((Nat.ceil ((α - ((1 + θ) * (multiNorm γ : ℝ) +
                (multiNorm β : ℝ))) / θ) - 1) + 1),
              (τ ^ k / (k.factorial : ℝ)) * iterYBDeriv B k (partialVB B β (partialXB B γ u)) z₀
            have hfact :
                (multiPow hx γ / (multiFactorial γ : ℝ)) *
                    ((partialVB B β (partialXB B γ u) z₁ / (multiFactorial β : ℝ)) *
                      multiPow hv β) -
                  (multiPow hx γ * multiPow hv β / ((multiFactorial γ : ℝ) *
                      (multiFactorial β : ℝ))) * polyY =
                (multiPow hx γ * multiPow hv β / ((multiFactorial γ : ℝ) *
                    (multiFactorial β : ℝ))) *
                  (partialVB B β (partialXB B γ u) (expYB B τ z₀) - polyY) := by
              dsimp only [z₁, τ]; ring
            have hmf_pos : (0 : ℝ) < (multiFactorial γ : ℝ) * (multiFactorial β : ℝ) := by
              have h1 : (0 : ℝ) < (multiFactorial γ : ℝ) := by
                rw [multiFactorial_apply]
                exact_mod_cast Finset.prod_pos fun i _ ↦ Nat.factorial_pos (γ i)
              have h2 : (0 : ℝ) < (multiFactorial β : ℝ) := by
                rw [multiFactorial_apply]
                exact_mod_cast Finset.prod_pos fun i _ ↦ Nat.factorial_pos (β i)
              exact mul_pos h1 h2
            rw [hfact, abs_mul, abs_div, abs_mul, abs_of_pos hmf_pos]
            have hpx_reg :
                InLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (multiNorm γ : ℝ))
                  (partialXB B γ u) :=
              ((localSpatialPart1Qual_iff B Ω θ α u).mp hu_part.spatialPart1 γ hγ).2
            have hpv := localPartialVExists_of_inLocalIntrinsicHolder hθ hpx_reg
              (by linarith : (multiNorm β : ℝ) < α - (1 + θ) * (multiNorm γ : ℝ))
            have hexp_eq : α - ((1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ)) =
                α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) := by ring
            have hpv_reg : InLocalIntrinsicHolder B Ω θ
                (α - ((1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ)))
                (partialVB B β (partialXB B γ u)) :=
              hexp_eq.symm ▸ hpv.2.1
            have hpv_sem : localIntrinsicHolderSeminorm B Ω K₂ θ
                (α - ((1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ)))
                (partialVB B β (partialXB B γ u)) ≤ CX_fun γ * M := by
              have hs1 : localIntrinsicHolderSeminorm B Ω K₂ θ
                  (α - ((1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ)))
                  (partialVB B β (partialXB B γ u)) ≤
                  localIntrinsicHolderSeminorm B Ω K₂ θ (α - (1 + θ) * (multiNorm γ : ℝ))
                    (partialXB B γ u) :=
                hexp_eq.symm ▸ hpv.2.2.1 K₂
              exact hs1.trans ((hsem_le_N _ _).trans ((hCX_spec γ hγ).2 hu))
            have hrem := (hCY_spec γ β hγβ).2 hpv_reg hz₀_K₂ hτ_δ₂
            change |partialVB B β (partialXB B γ u) (expYB B τ z₀) - polyY| ≤ _ at hrem
            rw [hexp_eq] at hrem
            calc (|multiPow hx γ| * |multiPow hv β| /
                    ((multiFactorial γ : ℝ) * (multiFactorial β : ℝ))) *
                  |partialVB B β (partialXB B γ u) (expYB B τ z₀) - polyY|
              _ ≤ (|multiPow hx γ| * |multiPow hv β| /
                    ((multiFactorial γ : ℝ) * (multiFactorial β : ℝ))) *
                  (CY_fun γ β * (CX_fun γ * M) * |τ| ^ ((α - (1 + θ) * (multiNorm γ : ℝ) -
                    (multiNorm β : ℝ)) / θ)) := by
                refine mul_le_mul_of_nonneg_left (hrem.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hexp_eq ▸ hpv_sem) (hCY_nn γ β))
                  (by positivity))) (by positivity)
              _ = (1 / ((multiFactorial γ : ℝ) * (multiFactorial β : ℝ))) *
                    CY_fun γ β * CX_fun γ * M *
                    (|multiPow hx γ| * |multiPow hv β| * |τ| ^ ((α - (1 + θ) * (multiNorm γ : ℝ) -
                      (multiNorm β : ℝ)) / θ)) := by ring
              _ ≤ (1 / ((multiFactorial γ : ℝ) * (multiFactorial β : ℝ))) *
                    CY_fun γ β * CX_fun γ * M * R ^ α :=
                mul_le_mul_of_nonneg_left (step2_monomial_rpow_le_loc hθ hα hR hhx_bd hhv_bd
                  hτ_bd γ β (by linarith))
                  (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hCY_nn γ β)) (hCX_nn γ)) hM)
          · simp only [mul_zero, sub_self, abs_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hCY_nn γ β))
              (hCX_nn γ)) hM) (Real.rpow_nonneg hR _)
        · simp only [sub_self, abs_zero]
          exact Finset.sum_nonneg fun β _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (by positivity) (hCY_nn γ β)) (hCX_nn γ)) hM) (Real.rpow_nonneg hR _)
      _ = C₃ * M * R ^ α := by simp only [C₃, Finset.sum_mul]
  have htri : |u z - intrinsicTaylorPolyB B θ α u z₀ z| ≤
      |u z - intrinsicTaylorPolyB B θ α u z₂ z| +
        |intrinsicTaylorPolyB B θ α u z₂ z - intrinsicTaylorPolyB B θ α u z₁ z| +
        |intrinsicTaylorPolyB B θ α u z₁ z - intrinsicTaylorPolyB B θ α u z₀ z| := by
    have h12 : |u z - intrinsicTaylorPolyB B θ α u z₁ z| ≤
        |u z - intrinsicTaylorPolyB B θ α u z₂ z| +
          |intrinsicTaylorPolyB B θ α u z₂ z - intrinsicTaylorPolyB B θ α u z₁ z| := by
      simpa [sub_add_sub_cancel] using abs_add_le
        (u z - intrinsicTaylorPolyB B θ α u z₂ z)
        (intrinsicTaylorPolyB B θ α u z₂ z - intrinsicTaylorPolyB B θ α u z₁ z)
    have h123 : |u z - intrinsicTaylorPolyB B θ α u z₀ z| ≤
        |u z - intrinsicTaylorPolyB B θ α u z₁ z| +
          |intrinsicTaylorPolyB B θ α u z₁ z - intrinsicTaylorPolyB B θ α u z₀ z| := by
      simpa [sub_add_sub_cancel] using abs_add_le
        (u z - intrinsicTaylorPolyB B θ α u z₁ z)
        (intrinsicTaylorPolyB B θ α u z₁ z - intrinsicTaylorPolyB B θ α u z₀ z)
    linarith
  have hpow_nn : 0 ≤ R ^ α := Real.rpow_nonneg hR α
  nlinarith [mul_nonneg hM hpow_nn]

/-! ### 2. Continuity of `quasiDistB` and Compact/Neighborhood Part-1 Taylor Bounds -/

/-- Joint continuity of `(z₁, z₂) ↦ quasiDistB θ B z₁ z₂` on `KolmogorovGroup B.toCLM` for
`θ > 0`. -/
theorem continuous_quasiDistB {B : BlockDrift d} {θ : ℝ} (hθ : 0 < θ) :
    Continuous fun p : KolmogorovGroup B.toCLM × KolmogorovGroup B.toCLM ↦
      quasiDistB θ B p.1 p.2 := by
  have hdiff_t : Continuous fun p : KolmogorovGroup B.toCLM × KolmogorovGroup B.toCLM ↦
      p.1.t - p.2.t :=
    ((continuous_kolmogorovGroup_t B.toCLM).comp continuous_fst).sub
      ((continuous_kolmogorovGroup_t B.toCLM).comp continuous_snd)
  have hexp : Continuous fun p : KolmogorovGroup B.toCLM × KolmogorovGroup B.toCLM ↦
      (NormedSpace.exp ((p.1.t - p.2.t) • B.toCLM)) p.2.ξ := by
    have heq : (fun p : KolmogorovGroup B.toCLM × KolmogorovGroup B.toCLM ↦
          (NormedSpace.exp ((p.1.t - p.2.t) • B.toCLM)) p.2.ξ) =
        fun p ↦ (expYB B (p.1.t - p.2.t) p.2).ξ := funext fun _ ↦ rfl
    rw [heq]
    exact (continuous_kolmogorovGroup_ξ B.toCLM).comp
      ((continuous_expYB B).comp (hdiff_t.prodMk continuous_snd))
  have hrel_ξ : Continuous fun p : KolmogorovGroup B.toCLM × KolmogorovGroup B.toCLM ↦
      (p.2⁻¹ * p.1).ξ := by
    have heq : (fun p : KolmogorovGroup B.toCLM × KolmogorovGroup B.toCLM ↦ (p.2⁻¹ * p.1).ξ) =
        fun p ↦ p.1.ξ - (NormedSpace.exp ((p.1.t - p.2.t) • B.toCLM)) p.2.ξ :=
      funext fun p ↦ KolmogorovGroup.inv_mul_ξ p.2 p.1
    rw [heq]; exact ((continuous_kolmogorovGroup_ξ B.toCLM).comp continuous_fst).sub hexp
  have hrel_t : Continuous fun p : KolmogorovGroup B.toCLM × KolmogorovGroup B.toCLM ↦
      (p.2⁻¹ * p.1).t := by
    have heq : (fun p : KolmogorovGroup B.toCLM × KolmogorovGroup B.toCLM ↦ (p.2⁻¹ * p.1).t) =
        fun p ↦ p.1.t - p.2.t := funext fun p ↦ KolmogorovGroup.inv_mul_t p.2 p.1
    rw [heq]; exact hdiff_t
  have hfn : (fun p : KolmogorovGroup B.toCLM × KolmogorovGroup B.toCLM ↦
      quasiDistB θ B p.1 p.2) =
      fun p ↦ |(p.2⁻¹ * p.1).t| ^ (1 / θ) + ‖(p.2⁻¹ * p.1).ξ.1‖ ^ (1 / (θ + 1)) +
        ‖(p.2⁻¹ * p.1).ξ.2‖ :=
    funext fun p ↦ quasiDistB_eq_add θ B p.1 p.2
  rw [hfn]
  have h1 : Continuous fun p : KolmogorovGroup B.toCLM × KolmogorovGroup B.toCLM ↦
      |(p.2⁻¹ * p.1).t| ^ (1 / θ) :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / θ)).comp hrel_t.abs
  have h2 : Continuous fun p : KolmogorovGroup B.toCLM × KolmogorovGroup B.toCLM ↦
      ‖(p.2⁻¹ * p.1).ξ.1‖ ^ (1 / (θ + 1)) :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / (θ + 1))).comp
      (continuous_fst.comp hrel_ξ).norm
  exact (h1.add h2).add (continuous_snd.comp hrel_ξ).norm

/-- Compact-thickening local Taylor estimate under `LocalPart1Qual` and spatial derivative
inhomogeneous-norm bounds (`localTaylor_of_part1_compact`). -/
theorem localTaylor_of_part1_compact {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K_cap K₁ K₂ : Set (KolmogorovGroup B.toCLM)} {ρ ρ₁ θ α : ℝ}
    (hΩ : IsOpen Ω)
    (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty) (hK₂ : IsCompact K₂) (hK₂ne : K₂.Nonempty)
    (hK₂Ω : K₂ ⊆ Ω) (hρ : 0 < ρ)
    (hthick_cap : ∀ z ∈ K_cap, ∀ q : KolmogorovGroup B.toCLM, dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ →
      q ∈ K₁)
    (hρ₁ : 0 < ρ₁)
    (hthick₁ : ∀ z ∈ K₁, ∀ q : KolmogorovGroup B.toCLM, dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ₁ →
      q ∈ K₂)
    (hθ : 0 < θ) (hα : 0 < α)
    (hX_step : ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < α →
      ∃ C_γ ≥ (0 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ α u →
        localInhomogeneousNorm B Ω K₂ θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ≤
          C_γ * localInhomogeneousNorm B Ω K₂ θ α u) :
    ∃ δ_q > 0, ∃ c > 0, ∀ {u : KolmogorovGroup B.toCLM → ℝ},
      InLocalIntrinsicHolder B Ω θ α u → LocalPart1Qual B Ω θ α u →
      ∀ z₀ ∈ K_cap, ∀ z ∈ K_cap, quasiDistB θ B z z₀ ≤ δ_q →
        |u z - intrinsicTaylorPolyB B θ α u z₀ z| ≤
          c * localInhomogeneousNorm B Ω K₂ θ α u * quasiDistB θ B z z₀ ^ α := by
  obtain ⟨_, hγ0, hγ1θ, _⟩ := ceil_decomp_loc hα (by linarith : 0 < 1 + θ)
  obtain ⟨δ_x, hδ_x, C_x, hC_x, hx_loc⟩ :=
    local_holder_x_of_le_one_add_theta_on_thickening hB hΩ hK₁ hK₁ne hK₂ hK₂ne hK₂Ω hρ₁
      hthick₁ hθ hγ0 hγ1θ
  refine localTaylor_of_step_compact hB hΩ hK₂ hK₂ne hK₂Ω hρ
    hthick_cap hρ₁ hthick₁ hθ hα (fun a f ↦ localInhomogeneousNorm B Ω K₂ θ a f)
    (fun a f ↦ localInhomogeneousNorm_nonneg B Ω K₂ θ a f)
    (fun a f ↦ localIntrinsicHolderSeminorm_le_localInhomogeneousNorm B Ω K₂ θ a f) hX_step
    ⟨δ_x, hδ_x, C_x, hC_x, fun {f} hf z hz h hh ↦ ?_⟩
  exact (show θ + 1 = 1 + θ from add_comm θ 1) ▸ hx_loc hf z hz h hh

/-- Galilean compact-thickening local Taylor estimate under `LocalPart1Qual` using the homogeneous
seminorm `localIntrinsicHolderSeminorm` (`localTaylor_galilean_of_part1_compact`). -/
theorem localTaylor_galilean_of_part1_compact
    {Ω K_cap K₁ K₂ : Set (KolmogorovGroup (galileanBlockDrift d).toCLM)} {ρ ρ₁ θ α : ℝ}
    (hΩ : IsOpen Ω)
    (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty) (hK₂ : IsCompact K₂) (hK₂ne : K₂.Nonempty)
    (hK₂Ω : K₂ ⊆ Ω) (hρ : 0 < ρ)
    (hthick_cap : ∀ z ∈ K_cap, ∀ q : KolmogorovGroup (galileanBlockDrift d).toCLM,
      dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ → q ∈ K₁)
    (hρ₁ : 0 < ρ₁)
    (hthick₁ : ∀ z ∈ K₁, ∀ q : KolmogorovGroup (galileanBlockDrift d).toCLM,
      dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ₁ → q ∈ K₂)
    (hθ : 0 < θ) (hα : 0 < α)
    (hX_step : ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < α →
      ∀ {u : KolmogorovGroup (galileanBlockDrift d).toCLM → ℝ},
        InLocalIntrinsicHolder (galileanBlockDrift d) Ω θ α u →
        localIntrinsicHolderSeminorm (galileanBlockDrift d) Ω K₂ θ
          (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB (galileanBlockDrift d) γ u) ≤
          localIntrinsicHolderSeminorm (galileanBlockDrift d) Ω K₂ θ α u) :
    ∃ δ_q > 0, ∃ c > 0, ∀ {u : KolmogorovGroup (galileanBlockDrift d).toCLM → ℝ},
      InLocalIntrinsicHolder (galileanBlockDrift d) Ω θ α u →
      LocalPart1Qual (galileanBlockDrift d) Ω θ α u →
      ∀ z₀ ∈ K_cap, ∀ z ∈ K_cap, quasiDistB θ (galileanBlockDrift d) z z₀ ≤ δ_q →
        |u z - intrinsicTaylorPolyB (galileanBlockDrift d) θ α u z₀ z| ≤
          c * localIntrinsicHolderSeminorm (galileanBlockDrift d) Ω K₂ θ α u *
            quasiDistB θ (galileanBlockDrift d) z z₀ ^ α := by
  let B := galileanBlockDrift d
  have hB : B.NonDegenerate := galileanBlockDrift_nonDegenerate d
  obtain ⟨_, hγ0, hγ1θ, _⟩ := ceil_decomp_loc hα (by linarith : 0 < 1 + θ)
  obtain ⟨δ_x, hδ_x, C_x, hC_x, hx_loc⟩ :=
    local_holder_x_galilean_of_le_one_add_theta_on_thickening hΩ hK₁ hK₁ne hK₂ hK₂ne hK₂Ω hρ₁
      hthick₁ hθ hγ0 hγ1θ
  refine localTaylor_of_step_compact hB hΩ hK₂ hK₂ne hK₂Ω hρ
    hthick_cap hρ₁ hthick₁ hθ hα
    (fun a f ↦ localIntrinsicHolderSeminorm (galileanBlockDrift d) Ω K₂ θ a f)
    (fun a f ↦ localIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _) (fun _ _ ↦ le_rfl)
    (fun γ hγ ↦ ⟨1, zero_le_one, fun {_} hu ↦ by rw [one_mul]; exact hX_step γ hγ hu⟩)
    ⟨δ_x, hδ_x, C_x, hC_x, fun {f} hf z hz h hh ↦ ?_⟩
  exact (show θ + 1 = 1 + θ from add_comm θ 1) ▸ hx_loc hf z hz h hh

private lemma exists_domain_chain_nbhd {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω)
    {ζ₀ : KolmogorovGroup B.toCLM} (hζ₀ : ζ₀ ∈ Ω) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (R₀ : ℝ) (K_cap K₁ Ω₀ : Set (KolmogorovGroup B.toCLM)),
      0 < R₀ ∧ IsCompact K₁ ∧ K₁.Nonempty ∧
      IsOpen Ω₀ ∧ IsConnected Ω₀ ∧ IsCompact (closure Ω₀) ∧ (closure Ω₀).Nonempty ∧
      closure Ω₀ ⊆ Ω ∧
      (∀ z ∈ K_cap, ∀ q : KolmogorovGroup B.toCLM,
        dist (z.t, z.ξ) (q.t, q.ξ) ≤ R₀ / 8 → q ∈ K₁) ∧
      (∀ z ∈ K₁, ∀ q : KolmogorovGroup B.toCLM,
        dist (z.t, z.ξ) (q.t, q.ξ) ≤ R₀ / 4 → q ∈ closure Ω₀) ∧
      ∀ δ_q > 0, ∃ U : Set (KolmogorovGroup B.toCLM),
        IsOpen U ∧ IsConnected U ∧ ζ₀ ∈ U ∧ closure U ⊆ Ω₀ ∧ U ⊆ K_cap ∧
        ∀ z₀ ∈ U, ∀ z ∈ U, quasiDistB θ B z z₀ ≤ δ_q := by
  let e := homeomorphProdKolmogorovGroup B.toCLM
  obtain ⟨R₀, hR₀, hR₀_ball⟩ := Metric.isOpen_iff.mp (e.isOpenMap Ω hΩ) (e ζ₀) ⟨ζ₀, hζ₀, rfl⟩
  let K_cap : Set (KolmogorovGroup B.toCLM) := e ⁻¹' Metric.closedBall (e ζ₀) (R₀ / 8)
  let K₁ : Set (KolmogorovGroup B.toCLM) := e ⁻¹' Metric.closedBall (e ζ₀) (R₀ / 4)
  let Ω₀ : Set (KolmogorovGroup B.toCLM) := e ⁻¹' Metric.ball (e ζ₀) (R₀ / 2)
  have hcl_ball : ∀ r : ℝ, 0 < r →
      closure (e ⁻¹' Metric.ball (e ζ₀) r) = e ⁻¹' Metric.closedBall (e ζ₀) r := fun r hr ↦ by
    rw [← e.preimage_closure, closure_ball (e ζ₀) hr.ne']
  have hclΩ₀ : closure Ω₀ = e ⁻¹' Metric.closedBall (e ζ₀) (R₀ / 2) :=
    hcl_ball (R₀ / 2) (by positivity)
  have hpre_eq : ∀ s : Set (ℝ × (VecSpace d × VecSpace d)), e ⁻¹' s = e.symm '' s := fun s ↦
    Set.ext fun q ↦ ⟨fun hq ↦ ⟨e q, hq, e.symm_apply_apply q⟩,
      fun ⟨p, hp, hpq⟩ ↦ by simpa [← hpq] using hp⟩
  have hcomp_cb : ∀ r : ℝ, IsCompact (e ⁻¹' Metric.closedBall (e ζ₀) r) := fun r ↦ by
    rw [hpre_eq]; exact (isCompact_closedBall (e ζ₀) r).image e.symm.continuous
  refine ⟨R₀, K_cap, K₁, Ω₀, hR₀,
    hcomp_cb (R₀ / 4), ⟨ζ₀, Metric.mem_closedBall.mpr (by rw [dist_self]; positivity)⟩,
    Metric.isOpen_ball.preimage e.continuous, ?_,
    hclΩ₀ ▸ hcomp_cb (R₀ / 2), ⟨ζ₀, subset_closure (by simp [Ω₀, hR₀])⟩,
    fun z hz ↦ ?_, fun z hz q hd ↦ ?_, fun z hz q hd ↦ ?_, fun δ_q hδq ↦ ?_⟩
  · have hconn_b : IsConnected (Metric.ball (e ζ₀) (R₀ / 2)) :=
      (convex_ball (e ζ₀) (R₀ / 2)).isConnected (Metric.nonempty_ball.mpr (by positivity))
    have hΩ₀_eq : Ω₀ = e.symm '' Metric.ball (e ζ₀) (R₀ / 2) := hpre_eq _
    rw [hΩ₀_eq]; exact hconn_b.image e.symm e.symm.continuous.continuousOn
  · rw [hclΩ₀, Set.mem_preimage, Metric.mem_closedBall] at hz
    obtain ⟨w, hwΩ, hwe⟩ := hR₀_ball (Metric.mem_ball.mpr (by linarith))
    rwa [e.injective hwe] at hwΩ
  · rw [Set.mem_preimage, Metric.mem_closedBall, homeomorphProdKolmogorovGroup_apply] at hz ⊢
    exact (dist_triangle (q.t, q.ξ) (z.t, z.ξ) (e ζ₀)).trans (by rw [dist_comm]; linarith)
  · rw [Set.mem_preimage, Metric.mem_closedBall, homeomorphProdKolmogorovGroup_apply] at hz
    rw [hclΩ₀, Set.mem_preimage, Metric.mem_closedBall, homeomorphProdKolmogorovGroup_apply]
    exact (dist_triangle (q.t, q.ξ) (z.t, z.ξ) (e ζ₀)).trans (by rw [dist_comm]; linarith)
  · have hcont : ContinuousAt (fun p : (ℝ × (VecSpace d × VecSpace d)) ×
        (ℝ × (VecSpace d × VecSpace d)) ↦ quasiDistB θ B (e.symm p.1) (e.symm p.2))
        (e ζ₀, e ζ₀) :=
      (continuous_quasiDistB hθ).continuousAt.comp
        ((e.symm.continuous.comp continuous_fst).prodMk
          (e.symm.continuous.comp continuous_snd)).continuousAt
    have h0 : quasiDistB θ B (e.symm (e ζ₀)) (e.symm (e ζ₀)) = 0 := by
      simp [quasiDistB_self hθ]
    obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.continuousAt_iff.mp hcont δ_q hδq
    let r : ℝ := min (R₀ / 8) r₀
    have hr : 0 < r := lt_min (by positivity) hr₀
    let U : Set (KolmogorovGroup B.toCLM) := e ⁻¹' Metric.ball (e ζ₀) r
    have hconn_U : IsConnected U := by
      have hb := (convex_ball (e ζ₀) r).isConnected (Metric.nonempty_ball.mpr hr)
      have hU_eq : U = e.symm '' Metric.ball (e ζ₀) r := hpre_eq _
      rw [hU_eq]; exact hb.image e.symm e.symm.continuous.continuousOn
    refine ⟨U, Metric.isOpen_ball.preimage e.continuous, hconn_U, by simp [U, hr],
      fun q hq ↦ ?_, fun q hq ↦ ?_, fun z₀ hz₀ z hz ↦ ?_⟩
    · rw [hcl_ball r hr, Set.mem_preimage, Metric.mem_closedBall] at hq
      rw [Set.mem_preimage, Metric.mem_ball]
      exact hq.trans_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    · rw [Set.mem_preimage, Metric.mem_ball] at hq
      rw [Set.mem_preimage, Metric.mem_closedBall]
      exact hq.le.trans (min_le_left _ _)
    · have hdist : dist (e z, e z₀) (e ζ₀, e ζ₀) < r₀ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le hz (min_le_right _ _), lt_of_lt_of_le hz₀ (min_le_right _ _)⟩
      have hb := hr₀_ball hdist
      rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (quasiDistB_nonneg _ _ _ _)] at hb
      simpa [e] using hb.le

/-- Open-neighborhood local Taylor estimate under `LocalPart1Qual` around any basepoint
`ζ₀ ∈ Ω`, yielding bounded domains `U, Ω₀` with `ζ₀ ∈ U`, `closure U ⊆ Ω₀`, `closure Ω₀ ⊆ Ω`
and constant `c > 0` independent of `u`. -/
theorem localTaylor_of_part1_nbhd {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω)
    (ζ₀ : KolmogorovGroup B.toCLM) (hζ₀ : ζ₀ ∈ Ω) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (hX_step : ∀ (K : Set (KolmogorovGroup B.toCLM)), IsCompact K → K.Nonempty → K ⊆ Ω →
      ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < α →
      ∃ C_γ ≥ (0 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ α u →
        localInhomogeneousNorm B Ω K θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ≤
          C_γ * localInhomogeneousNorm B Ω K θ α u) :
    ∃ (U Ω₀ : Set (KolmogorovGroup B.toCLM)),
      IsOpen U ∧ IsOpen Ω₀ ∧ IsConnected U ∧ IsConnected Ω₀ ∧
      ζ₀ ∈ U ∧ closure U ⊆ Ω₀ ∧ IsCompact (closure Ω₀) ∧ closure Ω₀ ⊆ Ω ∧
      ∃ c > 0, ∀ {u : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ α u → LocalPart1Qual B Ω θ α u →
        ∀ z₀ ∈ U, ∀ z ∈ U,
          |u z - intrinsicTaylorPolyB B θ α u z₀ z| ≤
            c * localInhomogeneousNorm B Ω (closure Ω₀) θ α u * quasiDistB θ B z z₀ ^ α := by
  obtain ⟨R₀, K_cap, K₁, Ω₀, hR₀, hK₁, hK₁ne, hΩ₀_open, hΩ₀_conn,
    hK₂, hK₂ne, hK₂Ω, hth_cap, hth₁, hU_fn⟩ := exists_domain_chain_nbhd hΩ hζ₀ hθ
  obtain ⟨δ_q, hδq, c, hc, hbd⟩ := localTaylor_of_part1_compact hB hΩ hK₁ hK₁ne
    hK₂ hK₂ne hK₂Ω (by positivity) hth_cap (by positivity) hth₁ hθ hα
    (hX_step (closure Ω₀) hK₂ hK₂ne hK₂Ω)
  obtain ⟨U, hU_open, hU_conn, hζ₀U, hUΩ₀, hUK, hU_qd⟩ := hU_fn δ_q hδq
  exact ⟨U, Ω₀, hU_open, hΩ₀_open, hU_conn, hΩ₀_conn, hζ₀U, hUΩ₀, hK₂, hK₂Ω, c, hc,
    fun {_} hu hu_part z₀ hz₀ z hz ↦ hbd hu hu_part z₀ (hUK hz₀) z (hUK hz) (hU_qd z₀ hz₀ z hz)⟩

/-- Galilean open-neighborhood local Taylor estimate under `LocalPart1Qual` using the homogeneous
seminorm `localIntrinsicHolderSeminorm` on `closure Ω₀`. -/
theorem localTaylor_galilean_of_part1_nbhd
    {Ω : Set (KolmogorovGroup (galileanBlockDrift d).toCLM)} (hΩ : IsOpen Ω)
    (ζ₀ : KolmogorovGroup (galileanBlockDrift d).toCLM) (hζ₀ : ζ₀ ∈ Ω)
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (hX_step : ∀ (K : Set (KolmogorovGroup (galileanBlockDrift d).toCLM)),
      IsCompact K → K.Nonempty → K ⊆ Ω →
      ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < α →
      ∀ {u : KolmogorovGroup (galileanBlockDrift d).toCLM → ℝ},
        InLocalIntrinsicHolder (galileanBlockDrift d) Ω θ α u →
        localIntrinsicHolderSeminorm (galileanBlockDrift d) Ω K θ
          (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB (galileanBlockDrift d) γ u) ≤
          localIntrinsicHolderSeminorm (galileanBlockDrift d) Ω K θ α u) :
    ∃ (U Ω₀ : Set (KolmogorovGroup (galileanBlockDrift d).toCLM)),
      IsOpen U ∧ IsOpen Ω₀ ∧ IsConnected U ∧ IsConnected Ω₀ ∧
      ζ₀ ∈ U ∧ closure U ⊆ Ω₀ ∧ IsCompact (closure Ω₀) ∧ closure Ω₀ ⊆ Ω ∧
      ∃ c > 0, ∀ {u : KolmogorovGroup (galileanBlockDrift d).toCLM → ℝ},
        InLocalIntrinsicHolder (galileanBlockDrift d) Ω θ α u →
        LocalPart1Qual (galileanBlockDrift d) Ω θ α u →
        ∀ z₀ ∈ U, ∀ z ∈ U,
          |u z - intrinsicTaylorPolyB (galileanBlockDrift d) θ α u z₀ z| ≤
            c * localIntrinsicHolderSeminorm (galileanBlockDrift d) Ω (closure Ω₀) θ α u *
              quasiDistB θ (galileanBlockDrift d) z z₀ ^ α := by
  obtain ⟨R₀, K_cap, K₁, Ω₀, hR₀, hK₁, hK₁ne, hΩ₀_open, hΩ₀_conn,
    hK₂, hK₂ne, hK₂Ω, hth_cap, hth₁, hU_fn⟩ := exists_domain_chain_nbhd hΩ hζ₀ hθ
  obtain ⟨δ_q, hδq, c, hc, hbd⟩ := localTaylor_galilean_of_part1_compact hΩ hK₁ hK₁ne
    hK₂ hK₂ne hK₂Ω (by positivity) hth_cap (by positivity) hth₁ hθ hα
    (hX_step (closure Ω₀) hK₂ hK₂ne hK₂Ω)
  obtain ⟨U, hU_open, hU_conn, hζ₀U, hUΩ₀, hUK, hU_qd⟩ := hU_fn δ_q hδq
  exact ⟨U, Ω₀, hU_open, hΩ₀_open, hU_conn, hΩ₀_conn, hζ₀U, hUΩ₀, hK₂, hK₂Ω, c, hc,
    fun {_} hu hu_part z₀ hz₀ z hz ↦ hbd hu hu_part z₀ (hUK hz₀) z (hUK hz) (hU_qd z₀ hz₀ z hz)⟩

/-! ### 3. Homogeneous ($B_{11} = B_{21} = B_{22} = 0$, Arbitrary Invertible $B_{12}$) Estimates -/

private lemma foldr_XBi_homogeneous_seminorm_le_on {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {θ α C_step : ℝ} (h1θ : 0 < 1 + θ) (hC1 : 1 ≤ C_step)
    (hstep : ∀ {f : KolmogorovGroup B.toCLM → ℝ} {δ : ℝ}, 1 + θ < δ → δ ≤ α →
      InLocalIntrinsicHolder B Ω θ δ f →
        (∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (XBiDeriv B i f)) ∧
        (∀ i : Fin d, ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ)) (XBiDeriv B i f) ≤
            C_step * localIntrinsicHolderSeminorm B Ω K θ δ f))
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u) (idx : Fin d → ℕ) :
    ∀ l : List (Fin d), l.Nodup → (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α →
      InLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)))
          (l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u) ∧
        ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          localIntrinsicHolderSeminorm B Ω K θ (α - (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)))
            (l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u) ≤
            C_step ^ (∑ j ∈ l.toFinset, idx j) * localIntrinsicHolderSeminorm B Ω K θ α u := by
  intro l; induction l with
  | nil =>
    intro _ _
    simp only [List.toFinset_nil, Finset.sum_empty, mul_zero, sub_zero,
      pow_zero, one_mul, List.foldr_nil]
    exact ⟨hu, fun _ _ _ _ ↦ le_rfl⟩
  | cons i l ih =>
    intro hnd hlt; rw [List.nodup_cons] at hnd
    have hsum_eq : ∑ j ∈ (i :: l).toFinset, (idx j : ℝ) =
        (idx i : ℝ) + ∑ j ∈ l.toFinset, (idx j : ℝ) := by
      rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
    have hsum_nat : ∑ j ∈ (i :: l).toFinset, idx j = idx i + ∑ j ∈ l.toFinset, idx j := by
      rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
    have hlt' : (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α := by
      have : 0 ≤ (1 + θ) * (idx i : ℝ) := by positivity
      rw [hsum_eq, mul_add] at hlt; linarith
    obtain ⟨hreg0, hsem0⟩ := ih hnd.2 hlt'
    let f₀ := l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u
    let δ₀ := α - (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ))
    have hC0 : 0 ≤ C_step := zero_le_one.trans hC1
    have hstep_i : ∀ r : ℕ, r ≤ idx i →
        InLocalIntrinsicHolder B Ω θ (δ₀ - (1 + θ) * (r : ℝ)) ((XBiDeriv B i)^[r] f₀) ∧
        ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          localIntrinsicHolderSeminorm B Ω K θ (δ₀ - (1 + θ) * (r : ℝ)) ((XBiDeriv B i)^[r] f₀) ≤
            C_step ^ (r + ∑ j ∈ l.toFinset, idx j) *
              localIntrinsicHolderSeminorm B Ω K θ α u := by
      intro r; induction r with
      | zero => intro _; simpa [δ₀, f₀] using ⟨hreg0, hsem0⟩
      | succ r ihr =>
        intro hr; obtain ⟨hreg_r, hsem_r⟩ := ihr (Nat.le_of_succ_le hr)
        have hgt : 1 + θ < δ₀ - (1 + θ) * (r : ℝ) := by
          have hr1 : ((r : ℝ) + 1) ≤ (idx i : ℝ) := by exact_mod_cast hr
          rw [hsum_eq, mul_add] at hlt; dsimp [δ₀]; nlinarith
        have hle_α : δ₀ - (1 + θ) * (r : ℝ) ≤ α := by
          have : 0 ≤ (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)) :=
            mul_nonneg h1θ.le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          have : 0 ≤ (1 + θ) * (r : ℝ) := by positivity
          dsimp [δ₀]; linarith
        obtain ⟨hreg_n, hstep_n⟩ := hstep hgt hle_α hreg_r
        have heq_sub : δ₀ - (1 + θ) * (r : ℝ) - (1 + θ) = δ₀ - (1 + θ) * ((r + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [Function.iterate_succ_apply', ← heq_sub]
        refine ⟨hreg_n i, fun K hK hKne hKΩ ↦ ?_⟩
        have hsingle := hstep_n i K hK hKne hKΩ
        have hrpow : C_step ^ (r + 1 + ∑ j ∈ l.toFinset, idx j) =
            C_step * C_step ^ (r + ∑ j ∈ l.toFinset, idx j) := by
          rw [show r + 1 + ∑ j ∈ l.toFinset, idx j = (r + ∑ j ∈ l.toFinset, idx j) + 1 by ring,
            pow_succ']
        rw [hrpow, mul_assoc]
        exact hsingle.trans (mul_le_mul_of_nonneg_left (hsem_r K hK hKne hKΩ) hC0)
    obtain ⟨hreg_f, hsem_f⟩ := hstep_i (idx i) le_rfl
    have heq_tot :
        δ₀ - (1 + θ) * (idx i : ℝ) = α - (1 + θ) * (∑ j ∈ (i :: l).toFinset, (idx j : ℝ)) := by
      rw [hsum_eq]; dsimp [δ₀]; ring
    rw [List.foldr_cons, ← heq_tot, hsum_nat]; exact ⟨hreg_f, hsem_f⟩

/-- Homogeneous spatial seminorm bound `‖∂_x^γ u‖_{C^{α - (1 + ϑ)|γ|}(K)} ≤ C_step ^ |γ|
‖u‖_{C^α(K)}` on compact nonempty `K ⊆ Ω` from a single-step homogeneous spatial estimate. -/
theorem partialXB_homogeneous_seminorm_le_of_step_on {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {θ α C_step : ℝ} (hθ : 0 < θ) (hC1 : 1 ≤ C_step)
    (hstep : ∀ {f : KolmogorovGroup B.toCLM → ℝ} {δ : ℝ}, 1 + θ < δ → δ ≤ α →
      InLocalIntrinsicHolder B Ω θ δ f →
        (∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (XBiDeriv B i f)) ∧
        (∀ i : Fin d, ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ)) (XBiDeriv B i f) ≤
            C_step * localIntrinsicHolderSeminorm B Ω K θ δ f))
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u)
    {γ : Fin d → ℕ} (hγ : (1 + θ) * (multiNorm γ : ℝ) < α) :
    ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
      localIntrinsicHolderSeminorm B Ω K θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ≤
        C_step ^ (multiNorm γ) * localIntrinsicHolderSeminorm B Ω K θ α u := by
  have hmain := foldr_XBi_homogeneous_seminorm_le_on (by linarith : 0 < 1 + θ) hC1 hstep hu γ
    (List.finRange d) (List.nodup_finRange d)
    (by simpa [multiNorm_apply, List.toFinset_finRange] using hγ)
  have hpx : partialXB B γ u =
      (List.finRange d).foldr (fun i f ↦ (XBiDeriv B i)^[γ i] f) u :=
    funext fun z ↦ partialXB_apply B γ u z
  have hnorm_sum : (multiNorm γ : ℝ) = ∑ j ∈ (List.finRange d).toFinset, (γ j : ℝ) := by
    simp [multiNorm_apply, List.toFinset_finRange]
  have hnorm_nat : multiNorm γ = ∑ j ∈ (List.finRange d).toFinset, γ j := by
    simp [multiNorm_apply, List.toFinset_finRange]
  rw [hpx, hnorm_sum, hnorm_nat]; exact hmain.2

/-- Homogeneous compact-thickening local Taylor estimate for arbitrary invertible $B_{12}$ with
$B_{11} = B_{21} = B_{22} = 0$ under `LocalPart1Qual`, using only the homogeneous seminorm
`localIntrinsicHolderSeminorm`. -/
theorem localTaylor_homogeneous_of_part1_compact {B : BlockDrift d}
    (hB : B.NonDegenerate) (h11 : B.B₁₁ = 0) (h21 : B.B₂₁ = 0) (h22 : B.B₂₂ = 0)
    {Ω K_cap K₁ K₂ : Set (KolmogorovGroup B.toCLM)} {ρ ρ₁ θ α : ℝ}
    (hΩ : IsOpen Ω)
    (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty) (hK₂ : IsCompact K₂) (hK₂ne : K₂.Nonempty)
    (hK₂Ω : K₂ ⊆ Ω) (hρ : 0 < ρ)
    (hthick_cap : ∀ z ∈ K_cap, ∀ q : KolmogorovGroup B.toCLM,
      dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ → q ∈ K₁)
    (hρ₁ : 0 < ρ₁)
    (hthick₁ : ∀ z ∈ K₁, ∀ q : KolmogorovGroup B.toCLM,
      dist (z.t, z.ξ) (q.t, q.ξ) ≤ ρ₁ → q ∈ K₂)
    (hθ : 0 < θ) (hα : 0 < α)
    (hX_step : ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < α →
      ∃ C_γ ≥ (0 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ α u →
        localIntrinsicHolderSeminorm B Ω K₂ θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ≤
          C_γ * localIntrinsicHolderSeminorm B Ω K₂ θ α u) :
    ∃ δ_q > 0, ∃ c > 0, ∀ {u : KolmogorovGroup B.toCLM → ℝ},
      InLocalIntrinsicHolder B Ω θ α u →
      LocalPart1Qual B Ω θ α u →
      ∀ z₀ ∈ K_cap, ∀ z ∈ K_cap, quasiDistB θ B z z₀ ≤ δ_q →
        |u z - intrinsicTaylorPolyB B θ α u z₀ z| ≤
          c * localIntrinsicHolderSeminorm B Ω K₂ θ α u * quasiDistB θ B z z₀ ^ α := by
  obtain ⟨_, hγ0, hγ1θ, _⟩ := ceil_decomp_loc hα (by linarith : 0 < 1 + θ)
  obtain ⟨δ_x, hδ_x, C_x, hC_x, hx_loc⟩ :=
    local_holder_x_homogeneous_of_le_one_add_theta_on_thickening hB h11 h21 h22 hΩ hK₁ hK₁ne
      hK₂ hK₂ne hK₂Ω hρ₁ hthick₁ hθ hγ0 hγ1θ
  refine localTaylor_of_step_compact hB hΩ hK₂ hK₂ne hK₂Ω hρ
    hthick_cap hρ₁ hthick₁ hθ hα
    (fun a f ↦ localIntrinsicHolderSeminorm B Ω K₂ θ a f)
    (fun a f ↦ localIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _) (fun _ _ ↦ le_rfl)
    hX_step
    ⟨δ_x, hδ_x, C_x, hC_x, fun {f} hf z hz h hh ↦ ?_⟩
  exact (show θ + 1 = 1 + θ from add_comm θ 1) ▸ hx_loc hf z hz h hh

/-- Homogeneous open-neighborhood local Taylor estimate for arbitrary invertible $B_{12}$ with
$B_{11} = B_{21} = B_{22} = 0$ under `LocalPart1Qual`, using only the homogeneous seminorm
`localIntrinsicHolderSeminorm` on `closure Ω₀`. -/
theorem localTaylor_homogeneous_of_part1_nbhd {B : BlockDrift d}
    (hB : B.NonDegenerate) (h11 : B.B₁₁ = 0) (h21 : B.B₂₁ = 0) (h22 : B.B₂₂ = 0)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω)
    (ζ₀ : KolmogorovGroup B.toCLM) (hζ₀ : ζ₀ ∈ Ω) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (hX_step : ∀ (K : Set (KolmogorovGroup B.toCLM)),
      IsCompact K → K.Nonempty → K ⊆ Ω →
      ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < α →
      ∃ C_γ ≥ (0 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ α u →
        localIntrinsicHolderSeminorm B Ω K θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ≤
          C_γ * localIntrinsicHolderSeminorm B Ω K θ α u) :
    ∃ (U Ω₀ : Set (KolmogorovGroup B.toCLM)),
      IsOpen U ∧ IsOpen Ω₀ ∧ IsConnected U ∧ IsConnected Ω₀ ∧
      ζ₀ ∈ U ∧ closure U ⊆ Ω₀ ∧ IsCompact (closure Ω₀) ∧ closure Ω₀ ⊆ Ω ∧
      ∃ c > 0, ∀ {u : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ α u → LocalPart1Qual B Ω θ α u →
        ∀ z₀ ∈ U, ∀ z ∈ U,
          |u z - intrinsicTaylorPolyB B θ α u z₀ z| ≤
            c * localIntrinsicHolderSeminorm B Ω (closure Ω₀) θ α u *
              quasiDistB θ B z z₀ ^ α := by
  obtain ⟨R₀, K_cap, K₁, Ω₀, hR₀, hK₁, hK₁ne, hΩ₀_open, hΩ₀_conn,
    hK₂, hK₂ne, hK₂Ω, hth_cap, hth₁, hU_fn⟩ := exists_domain_chain_nbhd hΩ hζ₀ hθ
  obtain ⟨δ_q, hδq, c, hc, hbd⟩ := localTaylor_homogeneous_of_part1_compact hB h11 h21 h22 hΩ
    hK₁ hK₁ne hK₂ hK₂ne hK₂Ω (by positivity) hth_cap (by positivity) hth₁ hθ hα
    (hX_step (closure Ω₀) hK₂ hK₂ne hK₂Ω)
  obtain ⟨U, hU_open, hU_conn, hζ₀U, hUΩ₀, hUK, hU_qd⟩ := hU_fn δ_q hδq
  exact ⟨U, Ω₀, hU_open, hΩ₀_open, hU_conn, hΩ₀_conn, hζ₀U, hUΩ₀, hK₂, hK₂Ω, c, hc,
    fun {_} hu hu_part z₀ hz₀ z hz ↦ hbd hu hu_part z₀ (hUK hz₀) z (hUK hz) (hU_qd z₀ hz₀ z hz)⟩

end Papers.arxiv_2309_16350
