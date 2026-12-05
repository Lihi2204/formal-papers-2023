module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Chao Yin, Andrew Lucas,
   "Locality bounds for quantum dynamics at low energy", arXiv:2310.02856,
   https://arxiv.org/abs/2310.02856, DOI: https://doi.org/10.1103/PhysRevB.109.094310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02856.ManyBodyHubbard

import Mathlib.GroupTheory.Perm.Sign

/-!
# Attractive Bose–Hubbard Doublon Counterexample and Hubbard Model Witnesses

This module completes Section 4 (`main.tex` line 616) of `arXiv:2310.02856v1` in Lean under
standard Lean axioms:

* `erratum_attractive_boseHubbard_counterexample`: constructs an explicit finite-support bosonic
  doublon wavepacket on `ℓ²(Fin 2 → ℤ)` at attractive Hubbard coupling `U = -100 < 0` and
  low-energy cutoff `ℰ = 1 / 100000 > 0`, showing that its low-energy projection
  `φ = ℙ_ℰ ψ ∈ bosonicSubspace 2` is nonzero (`ℙ_ℰ φ = φ`) and strictly violates both the literal
  Eq. `\label{eq:vtypbound}` (`main.tex` line 592) and the sharp typical velocity bound
  (`boseHubbard_typical_velocity_bound`) at `t = 0`.
* `exists_boseHubbard_witness`: non-vacuity witness for `boseHubbard_typical_velocity_bound` at
  repulsive coupling `U = 1 ≥ 0`.
* `exists_fermiHubbard_witness`: non-vacuity witness for `fermiHubbard_typical_velocity_bound_any_U`
  using an antisymmetric two-fermion state at **attractive** coupling `U = -10 < 0`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 615–617 and
`\label{eq:vtypbound}` at line 592).

## Formalization Notes

* **Attractive Bose–Hubbard counterexample (`main.tex` line 616)**: `main.tex` asserts that
  `\label{eq:vtypbound}` applies to both the Bose–Hubbard and Fermi–Hubbard models with *either
  attractive or repulsive interactions*. While Pauli exclusion guarantees the bound for spinless
  fermions at every `U : ℝ` (`fermiHubbard_typical_velocity_bound_any_U`), attractive bosons
  (`U < 0`) support mobile negative-energy doublon states below `ℰ > 0` whose typical velocity is
  `Θ(1 / |U|)` even as `ℰ → 0⁺`, refuted by `erratum_attractive_boseHubbard_counterexample`.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal LinearPMap

namespace Papers.arxiv_2310_02856

/-! ### 1. General Self-Adjoint Spectral Tail Bound -/

section DoublonHelpers

private lemma norm_sub_lowEnergyProj_le_of_shift {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {E₀ ℰ : ℝ} (hE₀ : E₀ < ℰ) (u : H.domain) :
    (ℰ - E₀) * ‖(u : ℋ) - lowEnergyProj H hH ℰ (u : ℋ)‖ ≤ ‖H u - (E₀ : ℂ) • (u : ℋ)‖ := by
  set P := H.realSpectralPVM hH
  set ψ : ℋ := (u : ℋ)
  have hgap : 0 < ℰ - E₀ := sub_pos.mpr hE₀
  have hint_sq : Integrable (fun t : ℝ ↦ t ^ 2) (P.diag ψ) :=
    (H.mem_domain_iff_integrable_sq_realSpectralPVM hH ψ).mp u.2
  have hint_lin : Integrable (fun t : ℝ ↦ t) (P.diag ψ) := by
    refine ((integrable_const (1 : ℝ)).add hint_sq).mono' measurable_id.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  have hint_shift : Integrable (fun t : ℝ ↦ (t - E₀) ^ 2) (P.diag ψ) := by
    have heq : (fun t : ℝ ↦ (t - E₀) ^ 2) = fun t : ℝ ↦ t ^ 2 - 2 * E₀ * t + E₀ ^ 2 := by
      ext t; ring
    rw [heq]
    exact (hint_sq.sub (hint_lin.const_mul (2 * E₀))).add (integrable_const (E₀ ^ 2))
  have hinner_re : ∫ t : ℝ, t ∂(P.diag ψ) = (⟪ψ, H u⟫_ℂ).re := by
    have hre := congrArg Complex.re (H.inner_self_apply_eq_integral_realSpectralPVM hH u)
    rw [integral_complex_ofReal, Complex.ofReal_re] at hre
    exact hre.symm
  have hshift_int : ∫ t : ℝ, (t - E₀) ^ 2 ∂(P.diag ψ) = ‖H u - (E₀ : ℂ) • ψ‖ ^ 2 := by
    have heq : (fun t : ℝ ↦ (t - E₀) ^ 2) = fun t : ℝ ↦ t ^ 2 - 2 * E₀ * t + E₀ ^ 2 := by
      ext t; ring
    have hint_sub : Integrable (fun t : ℝ ↦ t ^ 2 - 2 * E₀ * t) (P.diag ψ) :=
      hint_sq.sub (hint_lin.const_mul (2 * E₀))
    have hint_mul : Integrable (fun t : ℝ ↦ 2 * E₀ * t) (P.diag ψ) :=
      hint_lin.const_mul (2 * E₀)
    rw [heq, integral_add hint_sub (integrable_const (E₀ ^ 2)),
      integral_sub hint_sq hint_mul, integral_const_mul, integral_const,
      smul_eq_mul, P.diag_real_univ, ← H.norm_sq_apply_eq_integral_realSpectralPVM hH u,
      hinner_re]
    have hnorm_sub : ‖H u - (E₀ : ℂ) • ψ‖ ^ 2 =
        ‖H u‖ ^ 2 - 2 * E₀ * (⟪ψ, H u⟫_ℂ).re + E₀ ^ 2 * ‖ψ‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        inner_smul_right, RCLike.re_to_complex]
      have hre_symm : ((E₀ : ℂ) * ⟪H u, ψ⟫_ℂ).re = E₀ * (⟪ψ, H u⟫_ℂ).re := by
        rw [← inner_conj_symm ψ (H u), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.conj_re]
      rw [hre_symm]
      ring
    rw [hnorm_sub]
    ring
  have hchi : ψ - lowEnergyProj H hH ℰ ψ = P.proj (Set.Iic ℰ)ᶜ measurableSet_Iic.compl ψ := by
    rw [lowEnergyProj_def, P.proj_compl (Set.Iic ℰ) measurableSet_Iic, sub_apply,
      ContinuousLinearMap.id_apply]
  have hchi_sq : ‖ψ - lowEnergyProj H hH ℰ ψ‖ ^ 2 = (P.diag ψ).real (Set.Iic ℰ)ᶜ := by
    rw [hchi, P.norm_sq_proj_apply (Set.Iic ℰ)ᶜ measurableSet_Iic.compl ψ, Measure.real_def]
  have hmono :
      ∫ t : ℝ, (Set.Iic ℰ)ᶜ.indicator (fun _ ↦ (ℰ - E₀) ^ 2) t ∂(P.diag ψ) ≤
        ∫ t : ℝ, (t - E₀) ^ 2 ∂(P.diag ψ) := by
    refine integral_mono ((integrable_const ((ℰ - E₀) ^ 2)).indicator measurableSet_Iic.compl)
      hint_shift fun t ↦ ?_
    by_cases ht : t ∈ (Set.Iic ℰ)ᶜ
    · rw [Set.indicator_of_mem ht]
      have hlt : ℰ < t := not_le.mp ht
      exact pow_le_pow_left₀ hgap.le (by linarith) 2
    · rw [Set.indicator_of_notMem ht]
      exact sq_nonneg _
  have hlhs :
      ∫ t : ℝ, (Set.Iic ℰ)ᶜ.indicator (fun _ ↦ (ℰ - E₀) ^ 2) t ∂(P.diag ψ) =
        ((ℰ - E₀) * ‖ψ - lowEnergyProj H hH ℰ ψ‖) ^ 2 := by
    rw [integral_indicator measurableSet_Iic.compl, MeasureTheory.setIntegral_const, smul_eq_mul,
      mul_comm, ← hchi_sq]
    ring
  rw [hlhs, hshift_int] at hmono
  exact (sq_le_sq₀ (mul_nonneg hgap.le (norm_nonneg _)) (norm_nonneg _)).mp hmono

private lemma perm_finTwo_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
  have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exfalso; exact (by decide : (0 : Fin 2) ≠ 1) (σ.injective (h0.trans h1.symm))
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; ext i; fin_cases i <;> simp [h0, h1]
  · exfalso; exact (by decide : (0 : Fin 2) ≠ 1) (σ.injective (h0.trans h1.symm))

private def bhBeta : ℂ := ((1 : ℂ) + Complex.I) / (100 : ℂ)

private def bhPsi0 (M : ℕ) : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  ∑ k ∈ Finset.range M, (Complex.I ^ k) • lpKet (Fin 2 → ℤ) ![((k : ℤ)), (k : ℤ)]

private def bhPsi1 (M : ℕ) : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  ∑ k ∈ Finset.range M, (Complex.I ^ k) • lpKet (Fin 2 → ℤ) ![((k : ℤ) + 1), (k : ℤ)]

private def bhPsi2 (M : ℕ) : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  ∑ k ∈ Finset.range M, (Complex.I ^ k) • lpKet (Fin 2 → ℤ) ![(k : ℤ), ((k : ℤ) + 1)]

private def bhDoublonPsi (M : ℕ) : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  bhPsi0 M + bhBeta • (bhPsi1 M + bhPsi2 M)

private lemma bhDoublonPsi_mem_bosonic (M : ℕ) :
    bhDoublonPsi M ∈ bosonicSubspace 2 := by
  have h0 : bhPsi0 M ∈ bosonicSubspace 2 := by
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    rw [mem_bosonicSubspace_iff]
    intro σ
    rw [manyBodyPerm_lpKet]
    congr 1
    ext i
    fin_cases i <;> (rcases perm_finTwo_cases σ with rfl | rfl <;> rfl)
  have h12 : bhPsi1 M + bhPsi2 M ∈ bosonicSubspace 2 := by
    have heq : bhPsi1 M + bhPsi2 M =
        ∑ k ∈ Finset.range M, (Complex.I ^ k) •
          (lpKet (Fin 2 → ℤ) ![((k : ℤ) + 1), (k : ℤ)] +
            lpKet (Fin 2 → ℤ) ![(k : ℤ), ((k : ℤ) + 1)]) := by
      simp_rw [smul_add, Finset.sum_add_distrib]; rfl
    rw [heq]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    rw [mem_bosonicSubspace_iff]
    intro σ
    rw [map_add, manyBodyPerm_lpKet, manyBodyPerm_lpKet]
    rcases perm_finTwo_cases σ with rfl | rfl
    · simp
    · have ha :
          (![((k : ℤ) + 1), (k : ℤ)] ∘ Equiv.swap (0 : Fin 2) 1) = ![(k : ℤ), (k : ℤ) + 1] := by
        ext i; fin_cases i <;> simp
      have hb :
          (![(k : ℤ), ((k : ℤ) + 1)] ∘ Equiv.swap (0 : Fin 2) 1) = ![(k : ℤ) + 1, (k : ℤ)] := by
        ext i; fin_cases i <;> simp
      rw [ha, hb, add_comm]
  exact Submodule.add_mem _ h0 (Submodule.smul_mem _ _ h12)

private lemma inner_sum_phase_lpKet (M₁ M₂ : ℕ) (g₁ g₂ : ℕ → (Fin 2 → ℤ)) :
    ⟪∑ k ∈ Finset.range M₁, (Complex.I ^ k) • lpKet (Fin 2 → ℤ) (g₁ k),
      ∑ l ∈ Finset.range M₂, (Complex.I ^ l) • lpKet (Fin 2 → ℤ) (g₂ l)⟫_ℂ =
      ∑ k ∈ Finset.range M₁, ∑ l ∈ Finset.range M₂,
        if g₁ k = g₂ l then conj (Complex.I ^ k) * Complex.I ^ l else 0 := by
  classical
  rw [sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, inner_lpKet_lpKet]
  split_ifs <;> ring

private lemma norm_sq_sum_phase_lpKet (M : ℕ) {g : ℕ → (Fin 2 → ℤ)} (hg : Function.Injective g) :
    ‖∑ k ∈ Finset.range M, (Complex.I ^ k) • lpKet (Fin 2 → ℤ) (g k)‖ ^ 2 = (M : ℝ) := by
  have h1 :
      ⟪∑ k ∈ Finset.range M, (Complex.I ^ k) • lpKet (Fin 2 → ℤ) (g k),
        ∑ k ∈ Finset.range M, (Complex.I ^ k) • lpKet (Fin 2 → ℤ) (g k)⟫_ℂ = (M : ℂ) := by
    rw [inner_sum_phase_lpKet]
    have hdiag (k : ℕ) :
        (∑ l ∈ Finset.range M,
          if g k = g l then conj (Complex.I ^ k) * Complex.I ^ l else 0) =
          if k ∈ Finset.range M then (1 : ℂ) else 0 := by
      by_cases hk : k ∈ Finset.range M
      · rw [ite_eq_left hk, Finset.sum_eq_single k]
        · rw [ite_eq_left rfl, Complex.conj_mul', norm_pow, Complex.norm_I, one_pow,
            Complex.ofReal_one, one_pow]
        · intro l _ hlk
          exact ite_eq_right (fun heq ↦ hlk (hg heq).symm)
        · intro hnot; exact False.elim (hnot hk)
      · rw [ite_eq_right hk, Finset.sum_eq_zero]
        intro l hl
        exact ite_eq_right (fun heq ↦ hk (by rw [hg heq]; exact hl))
    calc ∑ k ∈ Finset.range M,
            (∑ l ∈ Finset.range M,
              if g k = g l then conj (Complex.I ^ k) * Complex.I ^ l else 0)
        = ∑ k ∈ Finset.range M, (if k ∈ Finset.range M then (1 : ℂ) else 0) :=
          Finset.sum_congr rfl fun k _ ↦ hdiag k
      _ = ∑ _ ∈ Finset.range M, (1 : ℂ) :=
          Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk
      _ = (M : ℂ) := by simp
  rw [inner_self_eq_norm_sq_to_K] at h1
  exact Complex.ofReal_injective (by push_cast at h1 ⊢; exact h1)

private lemma inner_sum_phase_lpKet_eq_zero (M₁ M₂ : ℕ) {g₁ g₂ : ℕ → (Fin 2 → ℤ)}
    (hdisj : ∀ k l, g₁ k ≠ g₂ l) :
    ⟪∑ k ∈ Finset.range M₁, (Complex.I ^ k) • lpKet (Fin 2 → ℤ) (g₁ k),
      ∑ l ∈ Finset.range M₂, (Complex.I ^ l) • lpKet (Fin 2 → ℤ) (g₂ l)⟫_ℂ = 0 := by
  rw [inner_sum_phase_lpKet]
  simp [hdisj]

private lemma conj_bhBeta_mul_bhBeta :
    conj bhBeta * bhBeta = ((1 / 5000 : ℝ) : ℂ) := by
  dsimp only [bhBeta]
  have hc : conj (((1 : ℂ) + Complex.I) / (100 : ℂ)) = (1 - Complex.I) / 100 := by
    rw [map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]
    ring
  rw [hc]
  have hI : (1 - Complex.I) * (1 + Complex.I) = (2 : ℂ) := by
    calc (1 - Complex.I) * (1 + Complex.I) = 1 - Complex.I ^ 2 := by ring
      _ = 2 := by rw [Complex.I_sq]; norm_num
  rw [div_mul_div_comm, hI]
  norm_num

private lemma norm_bhDoublonPsi_sq (M : ℕ) :
    ‖bhDoublonPsi M‖ ^ 2 = (M : ℝ) * (2501 / 2500) := by
  have hg0 : Function.Injective (fun k : ℕ ↦ ![(k : ℤ), (k : ℤ)]) := fun k l h ↦ by
    have := congrFun h 0; simp at this; omega
  have hg1 : Function.Injective (fun k : ℕ ↦ ![((k : ℤ) + 1), (k : ℤ)]) := fun k l h ↦ by
    have := congrFun h 1; simp at this; omega
  have hg2 : Function.Injective (fun k : ℕ ↦ ![(k : ℤ), ((k : ℤ) + 1)]) := fun k l h ↦ by
    have := congrFun h 0; simp at this; omega
  have hd01 : ∀ k l : ℕ, ![(k : ℤ), (k : ℤ)] ≠ ![((l : ℤ) + 1), (l : ℤ)] := fun k l h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1; simp at h0 h1; omega
  have hd02 : ∀ k l : ℕ, ![(k : ℤ), (k : ℤ)] ≠ ![(l : ℤ), ((l : ℤ) + 1)] := fun k l h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1; simp at h0 h1; omega
  have hd12 : ∀ k l : ℕ, ![((k : ℤ) + 1), (k : ℤ)] ≠ ![(l : ℤ), ((l : ℤ) + 1)] := fun k l h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1; simp at h0 h1; omega
  have h01 : ⟪bhPsi0 M, bhPsi1 M⟫_ℂ = 0 := inner_sum_phase_lpKet_eq_zero M M hd01
  have h02 : ⟪bhPsi0 M, bhPsi2 M⟫_ℂ = 0 := inner_sum_phase_lpKet_eq_zero M M hd02
  have h12 : ⟪bhPsi1 M, bhPsi2 M⟫_ℂ = 0 := inner_sum_phase_lpKet_eq_zero M M hd12
  have h10 : ⟪bhPsi1 M, bhPsi0 M⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have h20 : ⟪bhPsi2 M, bhPsi0 M⟫_ℂ = 0 := by rw [← inner_conj_symm, h02, map_zero]
  have h21 : ⟪bhPsi2 M, bhPsi1 M⟫_ℂ = 0 := by rw [← inner_conj_symm, h12, map_zero]
  have hn0 : ⟪bhPsi0 M, bhPsi0 M⟫_ℂ = (M : ℂ) := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (norm_sq_sum_phase_lpKet M hg0)
    push_cast at h
    dsimp only [bhPsi0]
    rw [inner_self_eq_norm_sq_to_K]
    exact h
  have hn1 : ⟪bhPsi1 M, bhPsi1 M⟫_ℂ = (M : ℂ) := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (norm_sq_sum_phase_lpKet M hg1)
    push_cast at h
    dsimp only [bhPsi1]
    rw [inner_self_eq_norm_sq_to_K]
    exact h
  have hn2 : ⟪bhPsi2 M, bhPsi2 M⟫_ℂ = (M : ℂ) := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (norm_sq_sum_phase_lpKet M hg2)
    push_cast at h
    dsimp only [bhPsi2]
    rw [inner_self_eq_norm_sq_to_K]
    exact h
  have htot : ⟪bhDoublonPsi M, bhDoublonPsi M⟫_ℂ = (((M : ℝ) * (2501 / 2500) : ℝ) : ℂ) := by
    dsimp only [bhDoublonPsi]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      h01, h02, h10, h20, h12, h21, hn0, hn1, hn2]
    calc (M : ℂ) + conj bhBeta * (0 + 0) +
          bhBeta * (0 + conj bhBeta * ((M : ℂ) + 0) + (0 + conj bhBeta * (0 + (M : ℂ))))
        = (M : ℂ) + (conj bhBeta * bhBeta) * ((2 : ℂ) * (M : ℂ)) := by ring
      _ = (M : ℂ) + ((1 / 5000 : ℝ) : ℂ) * ((2 : ℂ) * (M : ℂ)) := by
          rw [conj_bhBeta_mul_bhBeta]
      _ = (((M : ℝ) * (2501 / 2500) : ℝ) : ℂ) := by push_cast; ring
  rw [inner_self_eq_norm_sq_to_K] at htot
  exact Complex.ofReal_injective (by push_cast at htot ⊢; exact htot)

private lemma norm_bhBeta_le : ‖bhBeta‖ ≤ (1 : ℝ) / 70 := by
  have hsqC : ((‖bhBeta‖ ^ 2 : ℝ) : ℂ) = ((1 / 5000 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', conj_bhBeta_mul_bhBeta]
  have hsq : ‖bhBeta‖ ^ 2 = (1 : ℝ) / 5000 := Complex.ofReal_injective hsqC
  nlinarith [norm_nonneg bhBeta]

private lemma bhShift0_inner (M : ℕ) (hM : 1 ≤ M) :
    let S₀p := lpShiftEquiv (manyBodyShiftEquiv 2 0).symm
    ⟪bhDoublonPsi M, S₀p (bhDoublonPsi M)⟫_ℂ =
      conj bhBeta * (M : ℂ) + bhBeta * (-(((M - 1 : ℕ) : ℂ)) * Complex.I) := by
  intro S₀p
  have hS0p_lpKet (a b : ℤ) :
      S₀p (lpKet (Fin 2 → ℤ) ![a, b]) = lpKet (Fin 2 → ℤ) ![a + 1, b] := by
    dsimp only [S₀p]
    rw [lpShiftEquiv_lpKet, Equiv.symm_symm, manyBodyShiftEquiv_apply]
    congr 1; ext i; fin_cases i <;> simp
  have hS0p_0 : S₀p (bhPsi0 M) = bhPsi1 M := by
    dsimp only [bhPsi0, bhPsi1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hS0p_lpKet]
  have hS0p_1 :
      S₀p (bhPsi1 M) =
        ∑ k ∈ Finset.range M, (Complex.I ^ k) • lpKet (Fin 2 → ℤ) ![((k : ℤ) + 2), (k : ℤ)] := by
    dsimp only [bhPsi1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hS0p_lpKet, show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring]
  have hS0p_2 :
      S₀p (bhPsi2 M) =
        ∑ k ∈ Finset.range M,
          (Complex.I ^ k) • lpKet (Fin 2 → ℤ) ![((k : ℤ) + 1), ((k : ℤ) + 1)] := by
    dsimp only [bhPsi2]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hS0p_lpKet]
  have hg1 : Function.Injective (fun k : ℕ ↦ ![((k : ℤ) + 1), (k : ℤ)]) := fun k l h ↦ by
    have := congrFun h 1; simp at this; omega
  have hd01 : ∀ k l : ℕ, ![(k : ℤ), (k : ℤ)] ≠ ![((l : ℤ) + 1), (l : ℤ)] := fun k l h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1; simp at h0 h1; omega
  have hd21 : ∀ k l : ℕ, ![(k : ℤ), ((k : ℤ) + 1)] ≠ ![((l : ℤ) + 1), (l : ℤ)] := fun k l h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1; simp at h0 h1; omega
  have hd0s1 : ∀ k l : ℕ, ![(k : ℤ), (k : ℤ)] ≠ ![((l : ℤ) + 2), (l : ℤ)] := fun k l h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1; simp at h0 h1; omega
  have hd1s1 : ∀ k l : ℕ, ![((k : ℤ) + 1), (k : ℤ)] ≠ ![((l : ℤ) + 2), (l : ℤ)] := fun k l h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1; simp at h0 h1; omega
  have hd2s1 : ∀ k l : ℕ, ![(k : ℤ), ((k : ℤ) + 1)] ≠ ![((l : ℤ) + 2), (l : ℤ)] := fun k l h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1; simp at h0 h1; omega
  have hd1s2 : ∀ k l : ℕ, ![((k : ℤ) + 1), (k : ℤ)] ≠ ![((l : ℤ) + 1), ((l : ℤ) + 1)] :=
      fun k l h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1; simp at h0 h1; omega
  have hd2s2 : ∀ k l : ℕ, ![(k : ℤ), ((k : ℤ) + 1)] ≠ ![((l : ℤ) + 1), ((l : ℤ) + 1)] :=
      fun k l h ↦ by
    have h0 := congrFun h 0; have h1 := congrFun h 1; simp at h0 h1; omega
  have h_0_s2 : ⟪bhPsi0 M, S₀p (bhPsi2 M)⟫_ℂ = -(((M - 1 : ℕ) : ℂ)) * Complex.I := by
    rw [hS0p_2, bhPsi0, inner_sum_phase_lpKet]
    have hcol (l : ℕ) (hl : l ∈ Finset.range M) :
        (∑ k ∈ Finset.range M,
          if (![(k : ℤ), (k : ℤ)] : Fin 2 → ℤ) = ![((l : ℤ) + 1), ((l : ℤ) + 1)] then
            conj (Complex.I ^ k) * Complex.I ^ l
          else 0) =
          if l + 1 < M then -Complex.I else 0 := by
      by_cases hlt : l + 1 < M
      · rw [ite_eq_left hlt, Finset.sum_eq_single (l + 1)]
        · have heq : (![((l + 1 : ℕ) : ℤ), ((l + 1 : ℕ) : ℤ)] : Fin 2 → ℤ) =
              ![((l : ℤ) + 1), ((l : ℤ) + 1)] := by
            ext i; fin_cases i <;> simp [Nat.cast_add]
          rw [ite_eq_left heq, pow_succ, map_mul, map_pow, Complex.conj_I,
            show (-Complex.I) ^ l * (-Complex.I) * Complex.I ^ l =
              (-Complex.I) * ((-Complex.I) * Complex.I) ^ l by ring,
            show (-Complex.I) * Complex.I = (1 : ℂ) by rw [neg_mul, Complex.I_mul_I, neg_neg],
            one_pow, mul_one]
        · intro k _ hk
          exact ite_eq_right (fun heq ↦ by have h0 := congrFun heq 0; simp at h0; omega)
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hlt))
      · rw [ite_eq_right hlt, Finset.sum_eq_zero]
        intro k hk
        rw [Finset.mem_range] at hk
        exact ite_eq_right (fun heq ↦ by have h0 := congrFun heq 0; simp at h0; omega)
    rw [Finset.sum_comm]
    calc ∑ l ∈ Finset.range M,
            (∑ k ∈ Finset.range M,
              if (![(k : ℤ), (k : ℤ)] : Fin 2 → ℤ) = ![((l : ℤ) + 1), ((l : ℤ) + 1)] then
                conj (Complex.I ^ k) * Complex.I ^ l
              else 0)
        = ∑ l ∈ Finset.range M, (if l + 1 < M then -Complex.I else 0) :=
          Finset.sum_congr rfl hcol
      _ = ∑ l ∈ Finset.range (M - 1), -Complex.I := by
          rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ]
          have hlast : ¬ ((M - 1) + 1 < (M - 1) + 1) := lt_irrefl _
          rw [ite_eq_right hlast, add_zero]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [Finset.mem_range] at hl
          exact ite_eq_left (by omega)
      _ = -(((M - 1 : ℕ) : ℂ)) * Complex.I := by simp [nsmul_eq_mul]
  have hn1 : ⟪bhPsi1 M, bhPsi1 M⟫_ℂ = (M : ℂ) := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (norm_sq_sum_phase_lpKet M hg1)
    push_cast at h
    dsimp only [bhPsi1]
    rw [inner_self_eq_norm_sq_to_K]
    exact h
  have h00 : ⟪bhPsi0 M, S₀p (bhPsi0 M)⟫_ℂ = 0 := by
    rw [hS0p_0]; exact inner_sum_phase_lpKet_eq_zero M M hd01
  have h10 : ⟪bhPsi1 M, S₀p (bhPsi0 M)⟫_ℂ = (M : ℂ) := by
    rw [hS0p_0, hn1]
  have h20 : ⟪bhPsi2 M, S₀p (bhPsi0 M)⟫_ℂ = 0 := by
    rw [hS0p_0]; exact inner_sum_phase_lpKet_eq_zero M M hd21
  have h01 : ⟪bhPsi0 M, S₀p (bhPsi1 M)⟫_ℂ = 0 := by
    rw [hS0p_1]; exact inner_sum_phase_lpKet_eq_zero M M hd0s1
  have h11 : ⟪bhPsi1 M, S₀p (bhPsi1 M)⟫_ℂ = 0 := by
    rw [hS0p_1]; exact inner_sum_phase_lpKet_eq_zero M M hd1s1
  have h21 : ⟪bhPsi2 M, S₀p (bhPsi1 M)⟫_ℂ = 0 := by
    rw [hS0p_1]; exact inner_sum_phase_lpKet_eq_zero M M hd2s1
  have h12 : ⟪bhPsi1 M, S₀p (bhPsi2 M)⟫_ℂ = 0 := by
    rw [hS0p_2]; exact inner_sum_phase_lpKet_eq_zero M M hd1s2
  have h22 : ⟪bhPsi2 M, S₀p (bhPsi2 M)⟫_ℂ = 0 := by
    rw [hS0p_2]; exact inner_sum_phase_lpKet_eq_zero M M hd2s2
  dsimp only [bhDoublonPsi]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, h00, h10, h20, h01, h11, h21, h_0_s2, h12, h22]
  ring

private lemma bhDoublonPsi_velocity (M : ℕ) (hM : 1 ≤ M) :
    let f : Fin 2 → ℤ → ℝ := fun _ _ ↦ 1
    let v₀ := manyBodyVelocity 2 1 f (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) 0
    ‖v₀‖ ≤ 2 ∧
      ‖⟪bhDoublonPsi M, v₀ (bhDoublonPsi M)⟫_ℂ‖ = (2 * (2 * (M : ℝ) - 1)) / 100 := by
  intro f v₀
  let S₀m := lpShiftEquiv (manyBodyShiftEquiv 2 0)
  let S₀p := lpShiftEquiv (manyBodyShiftEquiv 2 0).symm
  have hF_id :
      manyBodyHoppingWeight 2 f (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
          (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) 0 =
        ContinuousLinearMap.id ℂ (lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) := by
    refine ContinuousLinearMap.ext fun u ↦ lp.ext <| funext fun n ↦ ?_
    simp [f]
  have hv_eq : v₀ = Complex.I • (S₀p - S₀m) := by
    dsimp only [v₀]
    simp only [manyBodyVelocity_def, Nat.sub_self, pow_zero, Nat.cast_one, one_smul, hF_id,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    rw [adjoint_manyBodyDeriv, manyBodyDeriv_def]
    refine ContinuousLinearMap.ext fun u ↦ lp.ext <| funext fun n ↦ ?_
    simp only [add_apply, smul_apply, sub_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
      Pi.smul_apply, lp.coeFn_sub, Pi.sub_apply, smul_eq_mul, ContinuousLinearMap.id_apply,
      S₀p, S₀m]
    ring
  have hv_norm : ‖v₀‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun u ↦ ?_
    rw [hv_eq, smul_apply, norm_smul, Complex.norm_I, one_mul, sub_apply]
    calc ‖S₀p u - S₀m u‖ ≤ ‖S₀p u‖ + ‖S₀m u‖ := norm_sub_le _ _
      _ = 2 * ‖u‖ := by simp only [S₀p, S₀m, norm_lpShiftEquiv_apply]; ring
  have hadj : S₀m = ContinuousLinearMap.adjoint S₀p := by
    dsimp only [S₀m, S₀p]
    rw [adjoint_lpShiftEquiv, Equiv.symm_symm]
  have hinner :
      ⟪bhDoublonPsi M, v₀ (bhDoublonPsi M)⟫_ℂ =
        (((-(2 : ℝ) * (⟪bhDoublonPsi M, S₀p (bhDoublonPsi M)⟫_ℂ).im) : ℝ) : ℂ) := by
    have hconj : ⟪S₀p (bhDoublonPsi M), bhDoublonPsi M⟫_ℂ =
        conj ⟪bhDoublonPsi M, S₀p (bhDoublonPsi M)⟫_ℂ := (inner_conj_symm _ _).symm
    rw [hv_eq, smul_apply, sub_apply, inner_smul_right, inner_sub_right, hadj,
      ContinuousLinearMap.adjoint_inner_right, hconj]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im] <;> ring
  have him :
      (⟪bhDoublonPsi M, S₀p (bhDoublonPsi M)⟫_ℂ).im = -((2 * (M : ℝ) - 1) / 100) := by
    rw [bhShift0_inner M hM]
    dsimp only [bhBeta]
    simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.natCast_re,
      Complex.natCast_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by simp [Nat.cast_sub hM]
    rw [hcast]
    norm_num
    ring
  rw [hinner, him]
  refine ⟨hv_norm, ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg]
  · ring
  · have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
    linarith

private lemma hubbard_mem_domain_two (U : ℝ) (ψ : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) :
    ψ ∈ (manyBodyHamiltonian 2 1 (fun _ _ ↦ 1) (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (hubbardPotential 2 U)).domain := by
  rw [manyBodyHamiltonian_def, manyBodyHamiltonianOp_domain, mem_lpRealDiag_domain_iff]
  refine ((lp.memℓp ψ).norm.const_smul |U|).mono fun n ↦ ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul,
    hubbardPotential_two]
  split_ifs
  · exact le_rfl
  · rw [abs_zero, zero_mul]; exact mul_nonneg (abs_nonneg U) (norm_nonneg _)

private lemma bhDoublonPsi_ham_residual (M : ℕ) (hM : 1 ≤ M) :
    let f : Fin 2 → ℤ → ℝ := fun _ _ ↦ 1
    let H := manyBodyHamiltonian 2 1 f (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (hubbardPotential 2 (-100))
    ‖H ⟨bhDoublonPsi M, hubbard_mem_domain_two (-100) (bhDoublonPsi M)⟩ -
        ((-96 : ℝ) : ℂ) • bhDoublonPsi M‖ ≤
      4 + (8 / 70) * Real.sqrt (M : ℝ) := by
  intro f H
  let S₀m := lpShiftEquiv (manyBodyShiftEquiv 2 0)
  let S₀p := lpShiftEquiv (manyBodyShiftEquiv 2 0).symm
  let S₁m := lpShiftEquiv (manyBodyShiftEquiv 2 1)
  let S₁p := lpShiftEquiv (manyBodyShiftEquiv 2 1).symm
  let A : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
    S₀p + S₀m + S₁p + S₁m
  have hK_eq (ψ : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) :
      manyBodyKinetic 2 1 f (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
          (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ψ =
        (4 : ℂ) • ψ - A ψ := by
    refine lp.ext <| funext fun n ↦ ?_
    rw [manyBodyKinetic_def, sum_apply, Fin.sum_univ_two]
    have hF0 :
        manyBodyHoppingWeight 2 f (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
            (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) 0 =
          ContinuousLinearMap.id ℂ _ := by
      refine ContinuousLinearMap.ext fun u ↦ lp.ext <| funext fun m ↦ ?_; simp [f]
    have hF1 :
        manyBodyHoppingWeight 2 f (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
            (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) 1 =
          ContinuousLinearMap.id ℂ _ := by
      refine ContinuousLinearMap.ext fun u ↦ lp.ext <| funext fun m ↦ ?_; simp [f]
    simp only [pow_one, hF0, hF1, ContinuousLinearMap.id_comp]
    rw [adjoint_manyBodyDeriv, adjoint_manyBodyDeriv, manyBodyDeriv_def, manyBodyDeriv_def]
    have hs0 : manyBodyShiftEquiv 2 0 ((manyBodyShiftEquiv 2 0).symm n) = n :=
      (manyBodyShiftEquiv 2 0).apply_symm_apply n
    have hs1 : manyBodyShiftEquiv 2 1 ((manyBodyShiftEquiv 2 1).symm n) = n :=
      (manyBodyShiftEquiv 2 1).apply_symm_apply n
    simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, ContinuousLinearMap.comp_apply, smul_apply, sub_apply, add_apply,
      ContinuousLinearMap.id_apply, S₀p, S₀m, S₁p, S₁m, A, lpShiftEquiv_apply]
    have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [hs0, hs1]
    simp only [mul_sub, ← mul_assoc, hI, one_mul]
    ring
  have hS0p_0 : S₀p (bhPsi0 M) = bhPsi1 M := by
    dsimp only [bhPsi0, bhPsi1, S₀p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, lpShiftEquiv_lpKet, Equiv.symm_symm, manyBodyShiftEquiv_apply]
    congr 2; ext i; fin_cases i <;> simp
  have hS1p_0 : S₁p (bhPsi0 M) = bhPsi2 M := by
    dsimp only [bhPsi0, bhPsi2, S₁p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, lpShiftEquiv_lpKet, Equiv.symm_symm, manyBodyShiftEquiv_apply]
    congr 2; ext i; fin_cases i <;> simp
  have hS0m_0 :
      S₀m (bhPsi0 M) = Complex.I • bhPsi2 M + lpKet (Fin 2 → ℤ) ![(-1 : ℤ), 0] -
        (Complex.I ^ M) • lpKet (Fin 2 → ℤ) ![((M : ℤ) - 1), (M : ℤ)] := by
    dsimp only [bhPsi0, bhPsi2, S₀m]
    rw [map_sum]
    simp_rw [map_smul]
    have hsplit :
        (∑ k ∈ Finset.range M,
          (Complex.I ^ k) • lpShiftEquiv (manyBodyShiftEquiv 2 0)
            (lpKet (Fin 2 → ℤ) ![(k : ℤ), (k : ℤ)])) =
          lpKet (Fin 2 → ℤ) ![(-1 : ℤ), 0] +
            ∑ j ∈ Finset.range (M - 1),
              (Complex.I ^ (j + 1)) • lpKet (Fin 2 → ℤ) ![(j : ℤ), ((j : ℤ) + 1)] := by
      have hterm (k : ℕ) :
          (Complex.I ^ k) • lpShiftEquiv (manyBodyShiftEquiv 2 0)
            (lpKet (Fin 2 → ℤ) ![(k : ℤ), (k : ℤ)]) =
            (Complex.I ^ k) • lpKet (Fin 2 → ℤ) ![((k : ℤ) - 1), (k : ℤ)] := by
        rw [lpShiftEquiv_lpKet, manyBodyShiftEquiv_symm_apply]
        congr 2; ext i; fin_cases i <;> simp
      simp_rw [hterm]
      rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2; ext i; fin_cases i <;> simp [Nat.cast_add]
    have htail :
        (∑ j ∈ Finset.range M,
          (Complex.I ^ (j + 1)) • lpKet (Fin 2 → ℤ) ![(j : ℤ), ((j : ℤ) + 1)]) =
          (∑ j ∈ Finset.range (M - 1),
              (Complex.I ^ (j + 1)) • lpKet (Fin 2 → ℤ) ![(j : ℤ), ((j : ℤ) + 1)]) +
            (Complex.I ^ M) • lpKet (Fin 2 → ℤ) ![((M : ℤ) - 1), (M : ℤ)] := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ]
      congr 1
      congr 1
      · rw [show (M - 1) + 1 = M by omega]
      · congr 1; ext i; fin_cases i <;> simp [Nat.cast_sub hM]
    have hsm : Complex.I • ∑ j ∈ Finset.range M,
          (Complex.I ^ j) • lpKet (Fin 2 → ℤ) ![(j : ℤ), ((j : ℤ) + 1)] =
        ∑ j ∈ Finset.range M,
          (Complex.I ^ (j + 1)) • lpKet (Fin 2 → ℤ) ![(j : ℤ), ((j : ℤ) + 1)] := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, pow_succ']
    rw [hsplit, hsm, htail]
    abel
  have hS1m_0 :
      S₁m (bhPsi0 M) = Complex.I • bhPsi1 M + lpKet (Fin 2 → ℤ) ![(0 : ℤ), -1] -
        (Complex.I ^ M) • lpKet (Fin 2 → ℤ) ![(M : ℤ), ((M : ℤ) - 1)] := by
    dsimp only [bhPsi0, bhPsi1, S₁m]
    rw [map_sum]
    simp_rw [map_smul]
    have hsplit :
        (∑ k ∈ Finset.range M,
          (Complex.I ^ k) • lpShiftEquiv (manyBodyShiftEquiv 2 1)
            (lpKet (Fin 2 → ℤ) ![(k : ℤ), (k : ℤ)])) =
          lpKet (Fin 2 → ℤ) ![(0 : ℤ), -1] +
            ∑ j ∈ Finset.range (M - 1),
              (Complex.I ^ (j + 1)) • lpKet (Fin 2 → ℤ) ![((j : ℤ) + 1), (j : ℤ)] := by
      have hterm (k : ℕ) :
          (Complex.I ^ k) • lpShiftEquiv (manyBodyShiftEquiv 2 1)
            (lpKet (Fin 2 → ℤ) ![(k : ℤ), (k : ℤ)]) =
            (Complex.I ^ k) • lpKet (Fin 2 → ℤ) ![(k : ℤ), ((k : ℤ) - 1)] := by
        rw [lpShiftEquiv_lpKet, manyBodyShiftEquiv_symm_apply]
        congr 2; ext i; fin_cases i <;> simp
      simp_rw [hterm]
      rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2; ext i; fin_cases i <;> simp [Nat.cast_add]
    have htail :
        (∑ j ∈ Finset.range M,
          (Complex.I ^ (j + 1)) • lpKet (Fin 2 → ℤ) ![((j : ℤ) + 1), (j : ℤ)]) =
          (∑ j ∈ Finset.range (M - 1),
              (Complex.I ^ (j + 1)) • lpKet (Fin 2 → ℤ) ![((j : ℤ) + 1), (j : ℤ)]) +
            (Complex.I ^ M) • lpKet (Fin 2 → ℤ) ![(M : ℤ), ((M : ℤ) - 1)] := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ]
      congr 1
      congr 1
      · rw [show (M - 1) + 1 = M by omega]
      · congr 1; ext i; fin_cases i <;> simp [Nat.cast_sub hM]
    have hsm : Complex.I • ∑ j ∈ Finset.range M,
          (Complex.I ^ j) • lpKet (Fin 2 → ℤ) ![((j : ℤ) + 1), (j : ℤ)] =
        ∑ j ∈ Finset.range M,
          (Complex.I ^ (j + 1)) • lpKet (Fin 2 → ℤ) ![((j : ℤ) + 1), (j : ℤ)] := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, pow_succ']
    rw [hsplit, hsm, htail]
    abel
  have hV_val :
      lpRealDiag (hubbardPotential 2 (-100))
          ⟨bhDoublonPsi M, hubbard_mem_domain_two (-100) (bhDoublonPsi M)⟩ =
        (-100 : ℂ) • bhPsi0 M := by
    ext n
    rw [lpRealDiag_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hubbardPotential_two]
    dsimp only [bhDoublonPsi]
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_add, Pi.add_apply]
    by_cases hn : n 0 = n 1
    · rw [ite_eq_left hn]
      have h10 : bhPsi1 M n = 0 := by
        dsimp only [bhPsi1]; rw [lp.coeFn_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [lp.coeFn_smul, Pi.smul_apply, lpKet_apply, ite_eq_right (fun heq ↦ by
          have := congrArg (fun u : Fin 2 → ℤ ↦ u 0 - u 1) heq; simp at this; omega), smul_zero]
      have h20 : bhPsi2 M n = 0 := by
        dsimp only [bhPsi2]; rw [lp.coeFn_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [lp.coeFn_smul, Pi.smul_apply, lpKet_apply, ite_eq_right (fun heq ↦ by
          have := congrArg (fun u : Fin 2 → ℤ ↦ u 0 - u 1) heq; simp at this; omega), smul_zero]
      rw [h10, h20, add_zero, mul_zero, add_zero]
      push_cast; ring
    · rw [ite_eq_right hn, Complex.ofReal_zero, zero_mul]
      have h00 : bhPsi0 M n = 0 := by
        dsimp only [bhPsi0]; rw [lp.coeFn_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [lp.coeFn_smul, Pi.smul_apply, lpKet_apply, ite_eq_right (fun heq ↦ by
          have := congrArg (fun u : Fin 2 → ℤ ↦ u 0 - u 1) heq; simp at this; omega), smul_zero]
      rw [h00, mul_zero]
  let bdy := lpKet (Fin 2 → ℤ) ![(-1 : ℤ), 0] + lpKet (Fin 2 → ℤ) ![(0 : ℤ), -1] -
    (Complex.I ^ M) • lpKet (Fin 2 → ℤ) ![((M : ℤ) - 1), (M : ℤ)] -
    (Complex.I ^ M) • lpKet (Fin 2 → ℤ) ![(M : ℤ), ((M : ℤ) - 1)]
  have hA0 : A (bhPsi0 M) = (1 + Complex.I) • (bhPsi1 M + bhPsi2 M) + bdy := by
    dsimp only [A, bdy]
    simp only [add_apply]
    rw [hS0p_0, hS0m_0, hS1p_0, hS1m_0, add_smul, one_smul, smul_add]
    abel
  have hres_eq :
      H ⟨bhDoublonPsi M, hubbard_mem_domain_two (-100) (bhDoublonPsi M)⟩ -
          ((-96 : ℝ) : ℂ) • bhDoublonPsi M =
        -bdy - bhBeta • A (bhPsi1 M + bhPsi2 M) := by
    have hH_app :
        H ⟨bhDoublonPsi M, hubbard_mem_domain_two (-100) (bhDoublonPsi M)⟩ =
          manyBodyKinetic 2 1 f (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
              (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (bhDoublonPsi M) +
            (-100 : ℂ) • bhPsi0 M := by
      change manyBodyKinetic 2 1 f (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
          (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (bhDoublonPsi M) +
          lpRealDiag (hubbardPotential 2 (-100))
            ⟨bhDoublonPsi M, hubbard_mem_domain_two (-100) (bhDoublonPsi M)⟩ = _
      rw [hV_val]
    have hbetac : (100 : ℂ) • bhBeta • (bhPsi1 M + bhPsi2 M) =
        (1 + Complex.I) • (bhPsi1 M + bhPsi2 M) := by
      rw [smul_smul]
      congr 1
      dsimp only [bhBeta]
      field_simp
    rw [hH_app, hK_eq]
    dsimp only [bhDoublonPsi]
    rw [map_add, map_smul, hA0]
    calc (4 : ℂ) • (bhPsi0 M + bhBeta • (bhPsi1 M + bhPsi2 M)) -
            ((1 + Complex.I) • (bhPsi1 M + bhPsi2 M) + bdy +
              bhBeta • A (bhPsi1 M + bhPsi2 M)) +
            (-100 : ℂ) • bhPsi0 M -
            ((-96 : ℝ) : ℂ) • (bhPsi0 M + bhBeta • (bhPsi1 M + bhPsi2 M))
        = (100 : ℂ) • (bhBeta • (bhPsi1 M + bhPsi2 M)) -
            (1 + Complex.I) • (bhPsi1 M + bhPsi2 M) - bdy -
            bhBeta • A (bhPsi1 M + bhPsi2 M) := by
          push_cast; module
      _ = -bdy - bhBeta • A (bhPsi1 M + bhPsi2 M) := by rw [hbetac, sub_self, zero_sub]
  have hbdy_norm : ‖bdy‖ ≤ 4 := by
    dsimp only [bdy]
    calc ‖lpKet (Fin 2 → ℤ) ![(-1 : ℤ), 0] + lpKet (Fin 2 → ℤ) ![(0 : ℤ), -1] -
            (Complex.I ^ M) • lpKet (Fin 2 → ℤ) ![((M : ℤ) - 1), (M : ℤ)] -
            (Complex.I ^ M) • lpKet (Fin 2 → ℤ) ![(M : ℤ), ((M : ℤ) - 1)]‖
        ≤ ‖lpKet (Fin 2 → ℤ) ![(-1 : ℤ), 0] + lpKet (Fin 2 → ℤ) ![(0 : ℤ), -1] -
            (Complex.I ^ M) • lpKet (Fin 2 → ℤ) ![((M : ℤ) - 1), (M : ℤ)]‖ +
          ‖(Complex.I ^ M) • lpKet (Fin 2 → ℤ) ![(M : ℤ), ((M : ℤ) - 1)]‖ := norm_sub_le _ _
      _ ≤ (‖lpKet (Fin 2 → ℤ) ![(-1 : ℤ), 0] + lpKet (Fin 2 → ℤ) ![(0 : ℤ), -1]‖ +
            ‖(Complex.I ^ M) • lpKet (Fin 2 → ℤ) ![((M : ℤ) - 1), (M : ℤ)]‖) + 1 := by
          gcongr
          · exact norm_sub_le _ _
          · rw [norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_lpKet]
      _ ≤ ((‖lpKet (Fin 2 → ℤ) ![(-1 : ℤ), 0]‖ + ‖lpKet (Fin 2 → ℤ) ![(0 : ℤ), -1]‖) + 1) + 1 := by
          gcongr
          · exact norm_add_le _ _
          · rw [norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_lpKet]
      _ = 4 := by simp only [norm_lpKet]; norm_num
  have hA_norm (u : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) : ‖A u‖ ≤ 4 * ‖u‖ := by
    dsimp only [A]
    simp only [add_apply]
    calc ‖S₀p u + S₀m u + S₁p u + S₁m u‖
        ≤ ‖S₀p u + S₀m u + S₁p u‖ + ‖S₁m u‖ := norm_add_le _ _
      _ ≤ (‖S₀p u + S₀m u‖ + ‖S₁p u‖) + ‖S₁m u‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ((‖S₀p u‖ + ‖S₀m u‖) + ‖S₁p u‖) + ‖S₁m u‖ := by gcongr; exact norm_add_le _ _
      _ = 4 * ‖u‖ := by simp only [S₀p, S₀m, S₁p, S₁m, norm_lpShiftEquiv_apply]; ring
  have hg1 : Function.Injective (fun k : ℕ ↦ ![((k : ℤ) + 1), (k : ℤ)]) := fun k l h ↦ by
    have := congrFun h 1; simp at this; omega
  have hg2 : Function.Injective (fun k : ℕ ↦ ![(k : ℤ), ((k : ℤ) + 1)]) := fun k l h ↦ by
    have := congrFun h 0; simp at this; omega
  have hn1 : ‖bhPsi1 M‖ = Real.sqrt (M : ℝ) := by
    dsimp only [bhPsi1]
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_sum_phase_lpKet M hg1]
  have hn2 : ‖bhPsi2 M‖ = Real.sqrt (M : ℝ) := by
    dsimp only [bhPsi2]
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_sum_phase_lpKet M hg2]
  rw [hres_eq]
  calc ‖-bdy - bhBeta • A (bhPsi1 M + bhPsi2 M)‖
      ≤ ‖-bdy‖ + ‖bhBeta • A (bhPsi1 M + bhPsi2 M)‖ := norm_sub_le _ _
    _ = ‖bdy‖ + ‖bhBeta‖ * ‖A (bhPsi1 M + bhPsi2 M)‖ := by rw [norm_neg, norm_smul]
    _ ≤ 4 + (1 / 70) * (4 * ‖bhPsi1 M + bhPsi2 M‖) := by
        gcongr
        · exact norm_bhBeta_le
        · exact hA_norm _
    _ ≤ 4 + (1 / 70) * (4 * (‖bhPsi1 M‖ + ‖bhPsi2 M‖)) := by
        gcongr
        exact norm_add_le _ _
    _ = 4 + (8 / 70) * Real.sqrt (M : ℝ) := by rw [hn1, hn2]; ring

end DoublonHelpers

/-! ### 2. Attractive Bose–Hubbard Erratum Counterexample and Repulsive/Fermionic Witnesses -/

section CounterexampleAndWitnesses

/-- **Source erratum counterexample (`main.tex` line 616 and `\label{eq:vtypbound}` line 592)**:
for `N = 2`, `α = 1`, `f_sym ≡ 1` (`a = b = 1`), attractive Bose–Hubbard interaction `U = -100 < 0`,
and strictly positive energy threshold `ℰ = 1 / 100000 > 0`, there exists a nonzero bosonic
low-energy state `φ ∈ bosonicSubspace 2` (`lowEnergyProj H hH ℰ φ = φ`) that strictly violates
both the literal Eq. `\label{eq:vtypbound}` (`b * a^{1/α - 3/2} * (ℰ / N)^{1 - 1/(2α)} ‖φ‖²`) and
the sharp typical velocity bound (`2 α √b a^{(1-α)/(2α)} (ℰ / N)^{1 - 1/(2α)} ‖φ‖²`) at `t = 0`. -/
theorem erratum_attractive_boseHubbard_counterexample :
    let a : ℝ := 1
    let b : ℝ := 1
    let f_sym : ℤ → ℝ := fun _ ↦ 1
    let U : ℝ := -100
    let ℰ : ℝ := 1 / 100000
    let H := manyBodyHamiltonian 2 1 (fun _ ↦ f_sym) (a := a) (b := b) (by norm_num)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (hubbardPotential 2 U)
    let hH := isSelfAdjoint_manyBodyHamiltonian 2 1 (fun _ ↦ f_sym) (a := a) (b := b) (by norm_num)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (hubbardPotential 2 U)
    U < 0 ∧
      0 < ℰ ∧
      ∃ φ : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2,
        φ ≠ 0 ∧
        φ ∈ bosonicSubspace 2 ∧
        lowEnergyProj H hH ℰ φ = φ ∧
        b * a ^ (1 / (1 : ℝ) - 3 / 2) * (ℰ / (2 : ℝ)) ^ (1 - 1 / (2 * (1 : ℝ))) * ‖φ‖ ^ 2 <
          manyBodyTypicalVelocity 2 1 (fun _ ↦ f_sym) (a := a) (b := b) (by norm_num)
            (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (timeEvolution H hH 0 φ) ∧
        2 * (1 : ℝ) * Real.sqrt b * a ^ ((1 - (1 : ℝ)) / (2 * (1 : ℝ))) *
            (ℰ / (2 : ℝ)) ^ (1 - 1 / (2 * (1 : ℝ))) * ‖φ‖ ^ 2 <
          manyBodyTypicalVelocity 2 1 (fun _ ↦ f_sym) (a := a) (b := b) (by norm_num)
            (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (timeEvolution H hH 0 φ) := by
  intro a b f_sym U ℰ H hH
  let ψ := bhDoublonPsi 900
  let φ := lowEnergyProj H hH ℰ ψ
  let χ := ψ - φ
  let v₀ := manyBodyVelocity 2 1 (fun _ ↦ f_sym) (a := a) (b := b) (by norm_num)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) 0
  have hψ_bos : ψ ∈ bosonicSubspace 2 := bhDoublonPsi_mem_bosonic 900
  have hφ_bos : φ ∈ bosonicSubspace 2 :=
    lowEnergyProj_mem_bosonicSubspace 2 1 f_sym (a := a) (b := b) (by norm_num)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (hubbardPotential_perm_invariant 2 U) ℰ hψ_bos
  have hφ_fix : lowEnergyProj H hH ℰ φ = φ := lowEnergyProj_apply_self H hH ℰ ψ
  have hψ_sq : ‖ψ‖ ^ 2 = 900 * (2501 / 2500) := by
    simpa [ψ, Nat.cast_ofNat] using norm_bhDoublonPsi_sq 900
  have hψ_ge : (30 : ℝ) ≤ ‖ψ‖ := by nlinarith [norm_nonneg ψ]
  have hres := bhDoublonPsi_ham_residual 900 (by norm_num)
  have hsqrt900 : Real.sqrt ((900 : ℕ) : ℝ) = 30 := by
    rw [Nat.cast_ofNat, show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt900] at hres
  have htail := norm_sub_lowEnergyProj_le_of_shift hH (E₀ := -96) (ℰ := ℰ)
    (by norm_num [ℰ]) ⟨ψ, hubbard_mem_domain_two (-100) ψ⟩
  have hχ_le : ‖χ‖ ≤ 1 / 10 := by
    have h1 : (96 : ℝ) * ‖χ‖ ≤ (ℰ - -96) * ‖χ‖ :=
      mul_le_mul_of_nonneg_right (by dsimp only [ℰ]; norm_num) (norm_nonneg _)
    have h2 : 4 + (8 / 70 : ℝ) * 30 ≤ 96 * (1 / 10) := by norm_num
    nlinarith [htail.trans hres]
  have hφ_le : ‖φ‖ ≤ ‖ψ‖ := norm_lowEnergyProj_apply_le H hH ℰ ψ
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have h1 : ‖ψ‖ ≤ ‖χ‖ := by
      have : ψ = χ := by dsimp only [χ]; rw [h0, sub_zero]
      rw [this]
    linarith
  obtain ⟨hv_norm, hv_ψ⟩ := bhDoublonPsi_velocity 900 (by norm_num)
  have hv_err :
      ‖⟪ψ, v₀ ψ⟫_ℂ - ⟪φ, v₀ φ⟫_ℂ‖ ≤ 4 * ‖χ‖ * ‖ψ‖ := by
    have hsplit : ⟪ψ, v₀ ψ⟫_ℂ - ⟪φ, v₀ φ⟫_ℂ = ⟪χ, v₀ ψ⟫_ℂ + ⟪φ, v₀ χ⟫_ℂ := by
      have hψeq : ψ = φ + χ := by dsimp only [χ]; abel
      conv_lhs => rw [hψeq, inner_add_left, map_add, inner_add_right]
      rw [← map_add, ← hψeq, add_comm]
      ring
    rw [hsplit]
    calc ‖⟪χ, v₀ ψ⟫_ℂ + ⟪φ, v₀ χ⟫_ℂ‖
        ≤ ‖⟪χ, v₀ ψ⟫_ℂ‖ + ‖⟪φ, v₀ χ⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖χ‖ * ‖v₀ ψ‖ + ‖φ‖ * ‖v₀ χ‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ ‖χ‖ * (‖v₀‖ * ‖ψ‖) + ‖φ‖ * (‖v₀‖ * ‖χ‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (v₀.le_opNorm _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (v₀.le_opNorm _) (norm_nonneg _))
      _ ≤ ‖χ‖ * (2 * ‖ψ‖) + ‖ψ‖ * (2 * ‖χ‖) := by gcongr
      _ = 4 * ‖χ‖ * ‖ψ‖ := by ring
  have hv_φ_lb : (0.025 : ℝ) * ‖ψ‖ ^ 2 ≤ ‖⟪φ, v₀ φ⟫_ℂ‖ := by
    have htri : ‖⟪ψ, v₀ ψ⟫_ℂ‖ - ‖⟪ψ, v₀ ψ⟫_ℂ - ⟪φ, v₀ φ⟫_ℂ‖ ≤ ‖⟪φ, v₀ φ⟫_ℂ‖ := by
      simpa using norm_sub_norm_le ⟪ψ, v₀ ψ⟫_ℂ (⟪ψ, v₀ ψ⟫_ℂ - ⟪φ, v₀ φ⟫_ℂ)
    have hψ_v : 35.98 ≤ ‖⟪ψ, v₀ ψ⟫_ℂ‖ := by
      rw [hv_ψ, Nat.cast_ofNat]; norm_num
    have h_err2 : 4 * ‖χ‖ * ‖ψ‖ ≤ 0.014 * ‖ψ‖ ^ 2 := by
      have : 4 * ‖χ‖ ≤ 0.4 := by linarith
      nlinarith
    have h35 : 0.039 * ‖ψ‖ ^ 2 ≤ 35.98 := by
      rw [hψ_sq]; norm_num
    linarith
  have hv_typ_lb : (0.0125 : ℝ) * ‖φ‖ ^ 2 ≤
      manyBodyTypicalVelocity 2 1 (fun _ ↦ f_sym) (a := a) (b := b) (by norm_num)
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (timeEvolution H hH 0 φ) := by
    rw [timeEvolution_zero, ContinuousLinearMap.id_apply, manyBodyTypicalVelocity_apply,
      Fin.sum_univ_two]
    have h0 : 0 ≤ ‖⟪φ, manyBodyVelocity 2 1 (fun _ ↦ f_sym) (a := a) (b := b) (by norm_num)
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) 1 φ⟫_ℂ‖ := norm_nonneg _
    have hsq_φ : ‖φ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hφ_le 2
    nlinarith [hv_φ_lb, h0]
  have hℰ_rpow : (ℰ / (2 : ℝ)) ^ (1 - 1 / (2 * (1 : ℝ))) < 1 / 200 := by
    dsimp only [ℰ]
    rw [show (1 : ℝ) - 1 / (2 * (1 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hlt : (1 / 100000 : ℝ) / 2 < (1 / 200 : ℝ) ^ 2 := by norm_num
    calc Real.sqrt ((1 / 100000 : ℝ) / 2)
        < Real.sqrt ((1 / 200 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hlt
      _ = 1 / 200 := Real.sqrt_sq (by norm_num)
  have hφ_pos : 0 < ‖φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ_ne)
  have hrhs2_lt :
      2 * (1 : ℝ) * Real.sqrt b * a ^ ((1 - (1 : ℝ)) / (2 * (1 : ℝ))) *
          (ℰ / (2 : ℝ)) ^ (1 - 1 / (2 * (1 : ℝ))) * ‖φ‖ ^ 2 <
        (0.0125 : ℝ) * ‖φ‖ ^ 2 := by
    dsimp only [a, b]
    rw [Real.sqrt_one, Real.one_rpow]
    nlinarith
  have hrhs1_lt :
      b * a ^ (1 / (1 : ℝ) - 3 / 2) * (ℰ / (2 : ℝ)) ^ (1 - 1 / (2 * (1 : ℝ))) * ‖φ‖ ^ 2 <
        2 * (1 : ℝ) * Real.sqrt b * a ^ ((1 - (1 : ℝ)) / (2 * (1 : ℝ))) *
          (ℰ / (2 : ℝ)) ^ (1 - 1 / (2 * (1 : ℝ))) * ‖φ‖ ^ 2 := by
    dsimp only [a, b]
    rw [Real.sqrt_one, Real.one_rpow, Real.one_rpow]
    have hp : 0 < (ℰ / (2 : ℝ)) ^ (1 - 1 / (2 * (1 : ℝ))) :=
      Real.rpow_pos_of_pos (by dsimp only [ℰ]; norm_num) _
    nlinarith
  refine ⟨by dsimp only [U]; norm_num, by dsimp only [ℰ]; norm_num, φ, hφ_ne, hφ_bos, hφ_fix,
    hrhs1_lt.trans (hrhs2_lt.trans_le hv_typ_lb), hrhs2_lt.trans_le hv_typ_lb⟩

/-- **Intended-domain repulsive Bose–Hubbard witness**: for `N = 2`, `α = 1`, `f_sym ≡ 1`,
repulsive coupling `U = 1 ≥ 0`, and `ℰ = 10`, the bosonic site ket `|0, 0⟩` yields a nonzero
low-energy bosonic state satisfying `boseHubbard_typical_velocity_bound` for all `t : ℝ`. -/
theorem exists_boseHubbard_witness :
    let f_sym : ℤ → ℝ := fun _ ↦ 1
    let H := manyBodyHamiltonian 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (hubbardPotential 2 1)
    let hH := isSelfAdjoint_manyBodyHamiltonian 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ))
      (by norm_num) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (hubbardPotential 2 1)
    let ψ := lpKet (Fin 2 → ℤ) 0
    ψ ∈ bosonicSubspace 2 ∧
      lowEnergyProj H hH 10 ψ ≠ 0 ∧
      ∀ t : ℝ,
        lowEnergyProj H hH 10 ψ ∈ bosonicSubspace 2 ∧
        timeEvolution H hH t (lowEnergyProj H hH 10 ψ) ∈ bosonicSubspace 2 ∧
        manyBodyTypicalVelocity 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
            (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
            (timeEvolution H hH t (lowEnergyProj H hH 10 ψ)) ≤
          2 * (1 : ℝ) * Real.sqrt 1 * (1 : ℝ) ^ ((1 - (1 : ℝ)) / (2 * (1 : ℝ))) *
            ((10 : ℝ) / (2 : ℝ)) ^ (1 - 1 / (2 * (1 : ℝ))) *
            ‖lowEnergyProj H hH 10 ψ‖ ^ 2 := by
  intro f_sym H hH ψ
  have hψ_bos : ψ ∈ bosonicSubspace 2 := by
    rw [mem_bosonicSubspace_iff]
    intro σ
    dsimp only [ψ]
    rw [manyBodyPerm_lpKet]
    congr 1
  have hmem : ψ ∈ H.domain := hubbard_mem_domain_two 1 ψ
  have hlt : (⟪ψ, H ⟨ψ, hmem⟩⟫_ℂ).re < 10 * ‖ψ‖ ^ 2 := by
    have hV : lpRealDiag (hubbardPotential 2 1) ⟨ψ, hmem⟩ = ψ := by
      refine lp.ext <| funext fun n ↦ ?_
      rw [lpRealDiag_apply]
      dsimp only [ψ]
      by_cases h0 : n = 0
      · subst h0; rw [hubbardPotential_two]; simp
      · rw [lpKet_apply_ne h0, mul_zero]
    have hH_app : H ⟨ψ, hmem⟩ =
        manyBodyKinetic 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
          (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ψ + ψ := by
      change manyBodyKinetic 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
          (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ψ +
          lpRealDiag (hubbardPotential 2 1) ⟨ψ, hmem⟩ = _
      rw [hV]
    rw [hH_app, inner_add_right, Complex.add_re]
    have hnorm : ‖ψ‖ = 1 := norm_lpKet _ _
    have hK_le :
        (⟪ψ, manyBodyKinetic 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
            (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ψ⟫_ℂ).re ≤ 8 := by
      calc (⟪ψ, manyBodyKinetic 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
              (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ψ⟫_ℂ).re
          ≤ ‖⟪ψ, manyBodyKinetic 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
              (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ψ⟫_ℂ‖ :=
            (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ ≤ ‖ψ‖ * ‖manyBodyKinetic 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
              (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ψ‖ := norm_inner_le_norm _ _
        _ ≤ ‖ψ‖ * (‖manyBodyKinetic 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ))
              (by norm_num) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)‖ * ‖ψ‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ 8 := by
            rw [hnorm, one_mul, mul_one]
            exact (norm_manyBodyKinetic_le 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ))
              (by norm_num) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)).trans_eq (by norm_num)
    have hself_re : (⟪ψ, ψ⟫_ℂ).re = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
    rw [hself_re, hnorm, one_pow, mul_one]
    linarith
  refine ⟨hψ_bos, lowEnergyProj_ne_zero_of_re_inner_lt hH ⟨ψ, hmem⟩ hlt, fun t ↦ ?_⟩
  have hbd := boseHubbard_typical_velocity_bound (N := 2) (α := 1) (by norm_num) (by norm_num)
    f_sym (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (U := (1 : ℝ)) (by norm_num) (ℰ := 10) (by norm_num) hψ_bos t
  simpa only [Nat.cast_one, Nat.cast_ofNat] using hbd

/-- **Intended-domain attractive spinless Fermi–Hubbard witness**: for `N = 2`, `α = 1`,
`f_sym ≡ 1`, **attractive** coupling `U = -10 < 0`, and `ℰ = 10`, the antisymmetric two-fermion
state `|0, 1⟩ - |1, 0⟩ ∈ fermionicSubspace 2` yields a nonzero low-energy fermionic state
satisfying `fermiHubbard_typical_velocity_bound_any_U` for all `t : ℝ`. -/
theorem exists_fermiHubbard_witness :
    let f_sym : ℤ → ℝ := fun _ ↦ 1
    let U : ℝ := -10
    let H := manyBodyHamiltonian 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (hubbardPotential 2 U)
    let hH := isSelfAdjoint_manyBodyHamiltonian 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ))
      (by norm_num) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (hubbardPotential 2 U)
    let ψ := lpKet (Fin 2 → ℤ) ![0, 1] - lpKet (Fin 2 → ℤ) ![1, 0]
    U < 0 ∧
      ψ ∈ fermionicSubspace 2 ∧
      lowEnergyProj H hH 10 ψ ≠ 0 ∧
      ∀ t : ℝ,
        lowEnergyProj H hH 10 ψ ∈ fermionicSubspace 2 ∧
        timeEvolution H hH t (lowEnergyProj H hH 10 ψ) ∈ fermionicSubspace 2 ∧
        manyBodyTypicalVelocity 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
            (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
            (timeEvolution H hH t (lowEnergyProj H hH 10 ψ)) ≤
          2 * (1 : ℝ) * Real.sqrt 1 * (1 : ℝ) ^ ((1 - (1 : ℝ)) / (2 * (1 : ℝ))) *
            ((10 : ℝ) / (2 : ℝ)) ^ (1 - 1 / (2 * (1 : ℝ))) *
            ‖lowEnergyProj H hH 10 ψ‖ ^ 2 := by
  intro f_sym U H hH ψ
  have hψ_ferm : ψ ∈ fermionicSubspace 2 := by
    rw [mem_fermionicSubspace_iff]
    intro σ
    dsimp only [ψ]
    rw [map_sub, manyBodyPerm_lpKet, manyBodyPerm_lpKet]
    rcases perm_finTwo_cases σ with rfl | rfl
    · simp [Equiv.Perm.sign_one]
    · have ha : (![(0 : ℤ), 1] ∘ Equiv.swap (0 : Fin 2) 1) = ![(1 : ℤ), 0] := by
        ext i; fin_cases i <;> simp
      have hb : (![(1 : ℤ), 0] ∘ Equiv.swap (0 : Fin 2) 1) = ![(0 : ℤ), 1] := by
        ext i; fin_cases i <;> simp
      rw [ha, hb, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
      abel
  obtain ⟨hmem_U, hU_zero⟩ := fermionic_hubbardPotential_eq_zero U hψ_ferm
  have hmem : ψ ∈ H.domain := hmem_U
  have hnorm_sq : ‖ψ‖ ^ 2 = 2 := by
    have hne : (![(0 : ℤ), 1] : Fin 2 → ℤ) ≠ ![1, 0] := by
      intro h; have := congrFun h 0; simp at this
    have hin : ⟪lpKet (Fin 2 → ℤ) ![0, 1], lpKet (Fin 2 → ℤ) ![1, 0]⟫_ℂ = 0 := by
      rw [inner_lpKet_lpKet, ite_eq_right hne]
    have hin' : ⟪lpKet (Fin 2 → ℤ) ![1, 0], lpKet (Fin 2 → ℤ) ![0, 1]⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hin, map_zero]
    have h1 : ⟪ψ, ψ⟫_ℂ = 2 := by
      dsimp only [ψ]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hin, hin',
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_lpKet, norm_lpKet]
      norm_num
    rw [inner_self_eq_norm_sq_to_K] at h1
    exact Complex.ofReal_injective (by push_cast at h1 ⊢; exact h1)
  have hlt : (⟪ψ, H ⟨ψ, hmem⟩⟫_ℂ).re < 10 * ‖ψ‖ ^ 2 := by
    have hH_app : H ⟨ψ, hmem⟩ =
        manyBodyKinetic 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
          (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ψ := by
      have hu : lpRealDiag (hubbardPotential 2 U) ⟨ψ, hmem⟩ = 0 := hU_zero
      change manyBodyKinetic 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
          (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ψ +
          lpRealDiag (hubbardPotential 2 U) ⟨ψ, hmem⟩ = _
      rw [hu, add_zero]
    rw [hH_app]
    have hK_le :
        (⟪ψ, manyBodyKinetic 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
            (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ψ⟫_ℂ).re ≤ 8 * ‖ψ‖ ^ 2 := by
      calc (⟪ψ, manyBodyKinetic 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
              (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ψ⟫_ℂ).re
          ≤ ‖⟪ψ, manyBodyKinetic 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
              (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ψ⟫_ℂ‖ :=
            (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ ≤ ‖ψ‖ * ‖manyBodyKinetic 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
              (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ψ‖ := norm_inner_le_norm _ _
        _ ≤ ‖ψ‖ * (‖manyBodyKinetic 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ))
              (by norm_num) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)‖ * ‖ψ‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖ψ‖ * (8 * ‖ψ‖) := by
            gcongr
            exact (norm_manyBodyKinetic_le 2 1 (fun _ ↦ f_sym) (a := (1 : ℝ)) (b := (1 : ℝ))
              (by norm_num) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)).trans_eq (by norm_num)
        _ = 8 * ‖ψ‖ ^ 2 := by ring
    linarith [hnorm_sq]
  refine ⟨by dsimp only [U]; norm_num, hψ_ferm,
    lowEnergyProj_ne_zero_of_re_inner_lt hH ⟨ψ, hmem⟩ hlt, fun t ↦ ?_⟩
  have hbd := fermiHubbard_typical_velocity_bound_any_U (N := 2) (α := 1)
    (by norm_num) (by norm_num) f_sym (a := (1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) U (ℰ := 10) (by norm_num) hψ_ferm t
  simpa only [Nat.cast_one, Nat.cast_ofNat] using hbd

end CounterexampleAndWitnesses

end Papers.arxiv_2310_02856
end
