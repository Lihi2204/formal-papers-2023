module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Biljana Vojvodić, Nebojša Djurić, and
Vladimir Vladičić, "On recovering Dirac operators with two delays", arXiv:2308.08439 (v1),
https://arxiv.org/abs/2308.08439. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2308_08439.HadamardFactorization
public import Papers.arxiv_2308_08439.NonUniqueness
public import Papers.arxiv_2308_08439.PotentialRecovery
public import Papers.arxiv_2308_08439.SpectralAsymptotics

/-!
# End-to-End Inverse Spectral Theorems for Dirac Operators with Two Delays

This module synthesizes (under standard Lean axioms) the complete inverse spectral results of
`arXiv:2308.08439v1` (*On recovering Dirac operators with two delays*, by Biljana Vojvodić,
Nebojša Djurić, and Vladimir Vladičić) directly at the boundary value problem level
$D_j(P, Q, m)$ ($j \in \mathrm{Fin}\, 2$, $m \in \mathrm{Fin}\, 2$):

* **Delay-order swap symmetry (`S` region $a_2 < a_1$)**:
  `isDiracPotential_paritySign_smul`, `charFun_swap_delays`, `kernelK_swap_delays`,
  `kernelG_swap_delays`, `charFun_eq_of_divisor_eq_of_lt`, `kernels_ae_eq_of_charFun_eq_of_lt`.
* **Theorem 3.2 (Inverse spectral uniqueness including boundary $a_1 = \pi / 3$)**:
  `uniqueness_delay_bounds_iff`, `inverse_problem_uniqueness_of_bounds`,
  `inverse_problem_uniqueness_of_spectral_enum_bounds`, `inverse_problem_uniqueness_thm32`,
  `inverse_problem_uniqueness_of_spectral_enum_thm32`,
  `inverse_problem_uniqueness_of_mem_delayRegionR1`,
  `inverse_problem_uniqueness_of_spectral_enum_R1`.
* **Theorem 3.3 (General $(h, e_1)$ family & non-uniqueness including boundary $a_1 = \pi / 3$)**:
  `charFun_zero_familyPot_eq`, `charFun_one_familyPot_eq`, `familyPot_spectra_independent_of_param`,
  `familyPot_spectra_independent_thm33`, `familyPot_isoQuadrispectral_of_hankelDelayOp_eq`,
  `inverse_problem_nonuniqueness_of_bounds`, `inverse_problem_nonuniqueness_thm33`,
  `inverse_problem_nonuniqueness_of_mem_delayRegionR2`, `inverse_problem_uniqueness_iff_of_lt`.
* **Remark 3.1 (Uniqueness on $S_1$ and one-delay non-uniqueness on $S_2$ and the lower
  triangle)**:
  `inverse_problem_uniqueness_of_mem_delayRegionS1`,
  `inverse_problem_nonuniqueness_of_mem_delayRegionS2`.
* **Intended-domain joint non-vacuity witnesses (including boundary $a_1 = \pi / 3$)**:
  `nonvacuity_delayRegionR1_bvp`, `nonvacuity_delayRegionR2_bvp`,
  `nonvacuity_boundary_pi_div_three_bvp`, `nonvacuity_delayRegionS1_S2_bvp`.

## Source correspondence

* Section 3 (`\label{sec3}`, Theorem 3.2, Theorem 3.3, Remark 3.1, lines 412–822 of
  `DiracTwoDelays.tex`, `arXiv:2308.08439v1`).

## Formalization Notes

* All minor typographical discrepancies in `arXiv:2308.08439v1` are documented with compiling
  counterexamples in `PotentialRecovery.lean`, `SpectralAsymptotics.lean`, `FourierRecovery.lean`,
  and `HadamardFactorization.lean`.
-/

public section

namespace Papers.arxiv_2308_08439

/-! ### 1. Delay-Order Swap Symmetry for $a_2 < a_1$ -/

/-- Multiplying a Dirac potential by `paritySign m` preserves `IsDiracPotential a`. -/
theorem isDiracPotential_paritySign_smul {a : ℝ} {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : IsDiracPotential a P) (m : Fin 2) :
    IsDiracPotential a (paritySign m • P) := by
  rw [isDiracPotential_iff] at hP ⊢
  refine ⟨fun x hx ↦ ?_, ?_, ?_, fun x hx ↦ by simp [hP.2.2.2 x hx]⟩
  · have hP1 : potEntry1 (paritySign m • P) = paritySign m • potEntry1 P := by
      ext y; simp [potEntry1_apply]
    have hP2 : potEntry2 (paritySign m • P) = paritySign m • potEntry2 P := by
      ext y; simp [potEntry2_apply]
    rw [hP1, hP2, diracPotentialMatrix_smul, Pi.smul_apply, Pi.smul_apply, hP.1 x hx]
  · have hP1 : potEntry1 (paritySign m • P) = paritySign m • potEntry1 P := by
      ext y; simp [potEntry1_apply]
    rw [hP1]
    exact hP.2.1.const_smul (paritySign m)
  · have hP2 : potEntry2 (paritySign m • P) = paritySign m • potEntry2 P := by
      ext y; simp [potEntry2_apply]
    rw [hP2]
    exact hP.2.2.1.const_smul (paritySign m)

private lemma volterraDelayOp_smul_left (c : ℂ) (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a : ℝ)
    (lam : ℂ) (Z : ℝ → Fin 2 → ℂ) (x : ℝ) :
    volterraDelayOp (c • P) a lam Z x = c • volterraDelayOp P a lam Z x := by
  rw [volterraDelayOp_apply, volterraDelayOp_apply, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Pi.smul_apply, Matrix.smul_mul, Matrix.smul_mulVec]

private lemma twoDelayOp_swap_potentials (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ)
    (m : Fin 2) (lam : ℂ) (Z : ℝ → Fin 2 → ℂ) (x : ℝ) :
    twoDelayOp P Q a₁ a₂ m lam Z x =
      twoDelayOp Q (paritySign m • P) a₂ a₁ 0 lam Z x := by
  rw [twoDelayOp_apply, twoDelayOp_apply, paritySign_zero, one_smul,
    volterraDelayOp_smul_left, add_comm]

/-- Swapping `(P, a₁)` and `(Q, a₂)` while absorbing `paritySign m` into `P` leaves `charFun`
invariant. -/
theorem charFun_swap_delays (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ)
    (m j : Fin 2) (lam : ℂ) :
    charFun P Q a₁ a₂ m j lam = charFun Q (paritySign m • P) a₂ a₁ 0 j lam := by
  have hT : twoDelayOp P Q a₁ a₂ m lam = twoDelayOp Q (paritySign m • P) a₂ a₁ 0 lam := by
    funext Z x; exact twoDelayOp_swap_potentials P Q a₁ a₂ m lam Z x
  rw [charFun_apply, charFun_apply, fundamentalSol_apply, fundamentalSol_apply, hT]

/-- Characteristic kernel `kernelK` is invariant under swapping `(P, a₁)` and `(Q, a₂)` while
absorbing `paritySign m` into `P`. -/
theorem kernelK_swap_delays (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ)
    (m : Fin 2) (x : ℝ) :
    kernelK P Q a₁ a₂ m x = kernelK Q (paritySign m • P) a₂ a₁ 0 x := by
  have hP1 : potEntry1 (paritySign m • P) = paritySign m • potEntry1 P := by
    ext y; simp [potEntry1_apply]
  have hP2 : potEntry2 (paritySign m • P) = paritySign m • potEntry2 P := by
    ext y; simp [potEntry2_apply]
  have hK1 : kernelK1 P a₁ m x = kernelK2 (paritySign m • P) a₁ x := by
    rw [kernelK1_def, kernelK2_def, hP1, hP2]
    congr 2; ext y
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1; congr 1; ext z
    congr 1
    · rw [alpha1_def, alpha2_def]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      calc potEntry1 P t * potEntry2 P (t - z)
          = (paritySign m * paritySign m) * (potEntry1 P t * potEntry2 P (t - z)) := by
            rw [paritySign_sq, one_mul]
        _ = (paritySign m * potEntry1 P t) * (paritySign m * potEntry2 P (t - z)) := by ring
    · rw [alpha1_def, alpha2_def]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      calc potEntry2 P t * potEntry1 P (t - z)
          = (paritySign m * paritySign m) * (potEntry2 P t * potEntry1 P (t - z)) := by
            rw [paritySign_sq, one_mul]
        _ = (paritySign m * potEntry2 P t) * (paritySign m * potEntry1 P (t - z)) := by ring
  have hK2 : kernelK2 Q a₂ x = kernelK1 Q a₂ 0 x := by
    rw [kernelK2_def, kernelK1_def]; simp [alpha2_eq_alpha1]
  have hK12 : kernelK12 P Q a₁ a₂ m x = kernelK21 Q (paritySign m • P) a₂ a₁ 0 x := by
    rw [kernelK12_def, kernelK21_def, add_comm a₂ a₁, hP1, hP2]
    congr 2; ext y
    rw [paritySign_zero, one_mul, one_mul, alpha12QP_eq_alpha12PQ_swap,
      alpha12QP_eq_alpha12PQ_swap]
    simp only [alpha12PQ_def, Pi.smul_apply, smul_eq_mul]
    congr 1
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hK21 : kernelK21 P Q a₁ a₂ m x = kernelK12 Q (paritySign m • P) a₂ a₁ 0 x := by
    rw [kernelK21_def, kernelK12_def, add_comm a₂ a₁, hP1, hP2]
    congr 2; ext y
    rw [paritySign_zero, one_mul, one_mul, alpha12QP_eq_alpha12PQ_swap,
      alpha12QP_eq_alpha12PQ_swap]
    simp only [alpha12PQ_def, Pi.smul_apply, smul_eq_mul]
    congr 1
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [kernelK_def, kernelK_def, hK1, hK2, hK12, hK21]
  ring

/-- Characteristic kernel `kernelG` is invariant under swapping `(P, a₁)` and `(Q, a₂)` while
absorbing `paritySign m` into `P`. -/
theorem kernelG_swap_delays (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ)
    (m : Fin 2) (x : ℝ) :
    kernelG P Q a₁ a₂ m x = kernelG Q (paritySign m • P) a₂ a₁ 0 x := by
  have hP1 : potEntry1 (paritySign m • P) = paritySign m • potEntry1 P := by
    ext y; simp [potEntry1_apply]
  have hP2 : potEntry2 (paritySign m • P) = paritySign m • potEntry2 P := by
    ext y; simp [potEntry2_apply]
  have hG1 : kernelG1 P a₁ m x = kernelG2 (paritySign m • P) a₁ x := by
    rw [kernelG1_def, kernelG2_def, hP1, hP2]
    congr 2; ext y
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1; congr 1; ext z
    congr 1
    · rw [alpha1_def, alpha2_def]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      calc potEntry1 P t * potEntry1 P (t - z)
          = (paritySign m * paritySign m) * (potEntry1 P t * potEntry1 P (t - z)) := by
            rw [paritySign_sq, one_mul]
        _ = (paritySign m * potEntry1 P t) * (paritySign m * potEntry1 P (t - z)) := by ring
    · rw [alpha1_def, alpha2_def]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      calc potEntry2 P t * potEntry2 P (t - z)
          = (paritySign m * paritySign m) * (potEntry2 P t * potEntry2 P (t - z)) := by
            rw [paritySign_sq, one_mul]
        _ = (paritySign m * potEntry2 P t) * (paritySign m * potEntry2 P (t - z)) := by ring
  have hG2 : kernelG2 Q a₂ x = kernelG1 Q a₂ 0 x := by
    rw [kernelG2_def, kernelG1_def]; simp [alpha2_eq_alpha1]
  have hG12 : kernelG12 P Q a₁ a₂ m x = kernelG21 Q (paritySign m • P) a₂ a₁ 0 x := by
    rw [kernelG12_def, kernelG21_def, add_comm a₂ a₁, hP1, hP2]
    congr 2; ext y
    rw [paritySign_zero, neg_one_mul, one_mul, alpha12QP_eq_alpha12PQ_swap,
      alpha12QP_eq_alpha12PQ_swap]
    simp only [alpha12PQ_def, Pi.smul_apply, smul_eq_mul]
    congr 1
    · rw [neg_mul, ← intervalIntegral.integral_const_mul]
      refine congrArg Neg.neg (intervalIntegral.integral_congr fun t _ ↦ by ring)
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hG21 : kernelG21 P Q a₁ a₂ m x = kernelG12 Q (paritySign m • P) a₂ a₁ 0 x := by
    rw [kernelG21_def, kernelG12_def, add_comm a₂ a₁, hP1, hP2]
    congr 2; ext y
    rw [paritySign_zero, neg_one_mul, one_mul, alpha12QP_eq_alpha12PQ_swap,
      alpha12QP_eq_alpha12PQ_swap]
    simp only [alpha12PQ_def, Pi.smul_apply, smul_eq_mul]
    congr 1
    · rw [neg_mul, ← intervalIntegral.integral_const_mul]
      refine congrArg Neg.neg (intervalIntegral.integral_congr fun t _ ↦ by ring)
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [kernelG_def, kernelG_def, hG1, hG2, hG12, hG21]
  ring

/-- **Lemma 3.1 (complementary delay order $a_2 \le a_1$)**: For $\pi / 3 \le a_2 \le a_1 < \pi$,
equality of whole-plane zero divisors determines `charFun P Q a₁ a₂ m j` identically on
$\mathbb{C}$. -/
theorem charFun_eq_of_divisor_eq_of_lt
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₂ : Real.pi / 3 ≤ a₂) (ha₂₁ : a₂ ≤ a₁) (ha₁pi : a₁ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (m j : Fin 2)
    (hdiv : MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ =
      MeromorphicOn.divisor (charFun P' Q' a₁ a₂ m j) Set.univ) :
    charFun P Q a₁ a₂ m j = charFun P' Q' a₁ a₂ m j := by
  have heq1 : charFun P Q a₁ a₂ m j = charFun Q (paritySign m • P) a₂ a₁ 0 j := by
    ext lam; exact charFun_swap_delays P Q a₁ a₂ m j lam
  have heq2 : charFun P' Q' a₁ a₂ m j = charFun Q' (paritySign m • P') a₂ a₁ 0 j := by
    ext lam; exact charFun_swap_delays P' Q' a₁ a₂ m j lam
  rw [heq1, heq2] at hdiv ⊢
  exact charFun_eq_of_divisor_eq ha₂ ha₂₁ ha₁pi hQ (isDiracPotential_paritySign_smul hP m)
    hQ' (isDiracPotential_paritySign_smul hP' m) 0 j hdiv

/-- Fourier recovery uniqueness of `kernelK` and `kernelG` on $(a_2 / 2, \pi - a_2 / 2)$ when
$\pi / 3 \le a_2 \le a_1 < \pi$. -/
theorem kernels_ae_eq_of_charFun_eq_of_lt
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₂ : Real.pi / 3 ≤ a₂) (ha₂₁ : a₂ ≤ a₁) (ha₁pi : a₁ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (m : Fin 2)
    (h0 : charFun P Q a₁ a₂ m 0 = charFun P' Q' a₁ a₂ m 0)
    (h1 : charFun P Q a₁ a₂ m 1 = charFun P' Q' a₁ a₂ m 1) :
    kernelK P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2))]
        kernelK P' Q' a₁ a₂ m ∧
      kernelG P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2))]
        kernelG P' Q' a₁ a₂ m := by
  have h0' : charFun Q (paritySign m • P) a₂ a₁ 0 0 =
      charFun Q' (paritySign m • P') a₂ a₁ 0 0 := by
    ext lam
    rw [← charFun_swap_delays, ← charFun_swap_delays]
    exact congrFun h0 lam
  have h1' : charFun Q (paritySign m • P) a₂ a₁ 0 1 =
      charFun Q' (paritySign m • P') a₂ a₁ 0 1 := by
    ext lam
    rw [← charFun_swap_delays, ← charFun_swap_delays]
    exact congrFun h1 lam
  obtain ⟨hK, hG⟩ := kernels_ae_eq_of_charFun_eq ha₂ ha₂₁ ha₁pi hQ
    (isDiracPotential_paritySign_smul hP m) hQ' (isDiracPotential_paritySign_smul hP' m) 0 h0' h1'
  refine ⟨?_, ?_⟩
  · filter_upwards [hK] with x hx
    rw [kernelK_swap_delays P Q a₁ a₂ m x, kernelK_swap_delays P' Q' a₁ a₂ m x]
    exact hx
  · filter_upwards [hG] with x hx
    rw [kernelG_swap_delays P Q a₁ a₂ m x, kernelG_swap_delays P' Q' a₁ a₂ m x]
    exact hx

private lemma kernels_ae_eq_Ioo_zero_pi_of_le
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (m : Fin 2)
    (h0 : charFun P Q a₁ a₂ m 0 = charFun P' Q' a₁ a₂ m 0)
    (h1 : charFun P Q a₁ a₂ m 1 = charFun P' Q' a₁ a₂ m 1) :
    kernelK P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)]
        kernelK P' Q' a₁ a₂ m ∧
      kernelG P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)]
        kernelG P' Q' a₁ a₂ m := by
  have hpi := Real.pi_pos
  have ha₁0 : 0 ≤ a₁ := by linarith
  obtain ⟨hK, hG⟩ := kernels_ae_eq_of_charFun_eq ha₁ ha₁₂ ha₂pi hP hQ hP' hQ' m h0 h1
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo] at hK ⊢
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo] at hG ⊢
  refine ⟨?_, ?_⟩
  · filter_upwards [hK] with x hx _
    by_cases hx_in : x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)
    · exact hx hx_in
    · rw [kernelK_eq_zero_of_notMem_Ioo ha₁0 ha₁₂ m hx_in,
        kernelK_eq_zero_of_notMem_Ioo ha₁0 ha₁₂ m hx_in]
  · filter_upwards [hG] with x hx _
    by_cases hx_in : x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)
    · exact hx hx_in
    · rw [kernelG_eq_zero_of_notMem_Ioo ha₁0 ha₁₂ m hx_in,
        kernelG_eq_zero_of_notMem_Ioo ha₁0 ha₁₂ m hx_in]

private lemma kernels_ae_eq_Ioo_zero_pi_of_gt
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₂ : Real.pi / 3 ≤ a₂) (ha₂₁ : a₂ ≤ a₁) (ha₁pi : a₁ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (m : Fin 2)
    (h0 : charFun P Q a₁ a₂ m 0 = charFun P' Q' a₁ a₂ m 0)
    (h1 : charFun P Q a₁ a₂ m 1 = charFun P' Q' a₁ a₂ m 1) :
    kernelK P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)]
        kernelK P' Q' a₁ a₂ m ∧
      kernelG P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)]
        kernelG P' Q' a₁ a₂ m := by
  have h0' : charFun Q (paritySign m • P) a₂ a₁ 0 0 =
      charFun Q' (paritySign m • P') a₂ a₁ 0 0 := by
    ext lam
    rw [← charFun_swap_delays, ← charFun_swap_delays]
    exact congrFun h0 lam
  have h1' : charFun Q (paritySign m • P) a₂ a₁ 0 1 =
      charFun Q' (paritySign m • P') a₂ a₁ 0 1 := by
    ext lam
    rw [← charFun_swap_delays, ← charFun_swap_delays]
    exact congrFun h1 lam
  obtain ⟨hK, hG⟩ := kernels_ae_eq_Ioo_zero_pi_of_le ha₂ ha₂₁ ha₁pi hQ
    (isDiracPotential_paritySign_smul hP m) hQ' (isDiracPotential_paritySign_smul hP' m) 0 h0' h1'
  refine ⟨?_, ?_⟩
  · filter_upwards [hK] with x hx
    rw [kernelK_swap_delays P Q a₁ a₂ m x, kernelK_swap_delays P' Q' a₁ a₂ m x]
    exact hx
  · filter_upwards [hG] with x hx
    rw [kernelG_swap_delays P Q a₁ a₂ m x, kernelG_swap_delays P' Q' a₁ a₂ m x]
    exact hx

/-! ### 2. Theorem 3.2: Inverse Spectral Uniqueness Including Boundary $a_1 = \pi / 3$ -/

/-- Equivalence between the five-inequality delay region
$\pi / 3 \le a_1 < 2\pi / 5 < a_2 < \pi$, $\pi \le 2a_1 + a_2 / 2$ and its four irredundant
defining inequalities $\pi / 3 \le a_1 < 2\pi / 5$, $a_2 < \pi$, and $\pi \le 2a_1 + a_2 / 2$. -/
theorem uniqueness_delay_bounds_iff (a₁ a₂ : ℝ) :
    (Real.pi / 3 ≤ a₁ ∧ a₁ < 2 * Real.pi / 5 ∧ 2 * Real.pi / 5 < a₂ ∧
      a₂ < Real.pi ∧ Real.pi ≤ 2 * a₁ + a₂ / 2) ↔
      (Real.pi / 3 ≤ a₁ ∧ a₁ < 2 * Real.pi / 5 ∧ a₂ < Real.pi ∧
        Real.pi ≤ 2 * a₁ + a₂ / 2) :=
  ⟨fun ⟨h1, h2, _, h4, h5⟩ ↦ ⟨h1, h2, h4, h5⟩,
    fun ⟨h1, h2, h4, h5⟩ ↦ ⟨h1, h2, by linarith, h4, h5⟩⟩

/-- **Theorem 3.2 (general ordered-delay & closed-at-$\pi / 3$ formulation)**:
For $\pi / 3 \le a_1 \le a_2 < \pi$ with $\pi \le 2a_1 + a_2 / 2$ (including the full Theorem 3.2
boundary $a_1 = \pi / 3$, $2\pi / 3 \le a_2 < \pi$ as well as $2\pi / 5 \le a_1 \le a_2 < \pi$),
if two Dirac potential pairs $(P, Q)$ and $(P', Q')$ have identical four BVP spectral zero divisors
(`MeromorphicOn.divisor (charFun · · a₁ a₂ m j) Set.univ` for all $m, j \in \mathrm{Fin}\, 2$),
then $P = P'$ almost everywhere on $(a_1, \pi)$ and $Q = Q'$ almost everywhere on $(a_2, \pi)$
(and on $(0, \pi)$). -/
theorem inverse_problem_uniqueness_of_bounds
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hsum : Real.pi ≤ 2 * a₁ + a₂ / 2)
    (hspec : ∀ m j : Fin 2,
      MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ =
        MeromorphicOn.divisor (charFun P' Q' a₁ a₂ m j) Set.univ) :
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Q') ∧
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] Q') := by
  have hchar (m j : Fin 2) : charFun P Q a₁ a₂ m j = charFun P' Q' a₁ a₂ m j :=
    charFun_eq_of_divisor_eq ha₁ ha₁₂ ha₂pi hP hQ hP' hQ' m j (hspec m j)
  have hKG (m : Fin 2) := kernels_ae_eq_Ioo_zero_pi_of_le ha₁ ha₁₂ ha₂pi hP hQ hP' hQ' m
    (hchar m 0) (hchar m 1)
  exact potentials_ae_eq_of_kernels_ae_eq hP hQ hP' hQ'
    (by linarith [Real.pi_pos]) (by linarith) hsum (fun m ↦ (hKG m).1) (fun m ↦ (hKG m).2)

/-- **Theorem 3.2 (enumerated-spectra formulation over general closed-at-$\pi / 3$ bounds)**:
If $\pi / 3 \le a_1 \le a_2 < \pi$ with $\pi \le 2a_1 + a_2 / 2$ and for each
$m, j \in \mathrm{Fin}\, 2$ a sequence $(\lambda_{n, j}^m)_{n \in \mathbb{Z}}$ enumerates the BVP
eigenvalues of both $D_j(P, Q, m)$ and $D_j(P', Q', m)$ with identical multiplicities, then
$P =^{\mathrm{a.e.}} P'$ on $(a_1, \pi)$ and $Q =^{\mathrm{a.e.}} Q'$ on $(a_2, \pi)$. -/
theorem inverse_problem_uniqueness_of_spectral_enum_bounds
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hsum : Real.pi ≤ 2 * a₁ + a₂ / 2)
    (lamSeq : Fin 2 → Fin 2 → ℤ → ℂ)
    (hspec : ∀ (m j : Fin 2) (z : ℂ), ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∈ s ↔ lamSeq m j n = z) ∧
      MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ z = (s.card : ℤ))
    (hspec' : ∀ (m j : Fin 2) (z : ℂ), ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∈ s ↔ lamSeq m j n = z) ∧
      MeromorphicOn.divisor (charFun P' Q' a₁ a₂ m j) Set.univ z = (s.card : ℤ)) :
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Q') ∧
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] Q') := by
  refine inverse_problem_uniqueness_of_bounds hP hQ hP' hQ' ha₁ ha₁₂ ha₂pi hsum fun m j ↦ ?_
  ext z
  obtain ⟨s, hs, hdiv⟩ := hspec m j z
  obtain ⟨s', hs', hdiv'⟩ := hspec' m j z
  have hss' : s = s' := by ext n; rw [hs, hs']
  rw [hdiv, hdiv', hss']

/-- **Theorem 3.2 (`DiracTwoDelays.tex:413`, exact closed-at-$\pi / 3$ statement)**: For
$\pi / 3 \le a_1 < 2\pi / 5 < a_2 < \pi$ and $2a_1 + a_2 / 2 \ge \pi$, equality of the four BVP
spectral zero divisors uniquely determines $P$ almost everywhere on $(a_1, \pi)$ and $Q$ almost
everywhere on $(a_2, \pi)$ (and on $(0, \pi)$). -/
theorem inverse_problem_uniqueness_thm32
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (ha : Real.pi / 3 ≤ a₁ ∧ a₁ < 2 * Real.pi / 5 ∧ 2 * Real.pi / 5 < a₂ ∧
      a₂ < Real.pi ∧ Real.pi ≤ 2 * a₁ + a₂ / 2)
    (hspec : ∀ m j : Fin 2,
      MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ =
        MeromorphicOn.divisor (charFun P' Q' a₁ a₂ m j) Set.univ) :
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Q') ∧
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] Q') :=
  inverse_problem_uniqueness_of_bounds hP hQ hP' hQ' ha.1 (ha.2.1.trans ha.2.2.1).le
    ha.2.2.2.1 ha.2.2.2.2 hspec

/-- **Theorem 3.2 (`DiracTwoDelays.tex:413`, enumerated-spectra form with $a_1 \ge \pi / 3$)**:
For $\pi / 3 \le a_1 < 2\pi / 5 < a_2 < \pi$ and $2a_1 + a_2 / 2 \ge \pi$, if for each
$m, j \in \mathrm{Fin}\, 2$ a sequence $(\lambda_{n, j}^m)_{n \in \mathbb{Z}}$ enumerates the BVP
eigenvalues of both $D_j(P, Q, m)$ and $D_j(P', Q', m)$ with identical multiplicities, then
$P =^{\mathrm{a.e.}} P'$ on $(a_1, \pi)$ and $Q =^{\mathrm{a.e.}} Q'$ on $(a_2, \pi)$. -/
theorem inverse_problem_uniqueness_of_spectral_enum_thm32
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (ha : Real.pi / 3 ≤ a₁ ∧ a₁ < 2 * Real.pi / 5 ∧ 2 * Real.pi / 5 < a₂ ∧
      a₂ < Real.pi ∧ Real.pi ≤ 2 * a₁ + a₂ / 2)
    (lamSeq : Fin 2 → Fin 2 → ℤ → ℂ)
    (hspec : ∀ (m j : Fin 2) (z : ℂ), ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∈ s ↔ lamSeq m j n = z) ∧
      MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ z = (s.card : ℤ))
    (hspec' : ∀ (m j : Fin 2) (z : ℂ), ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∈ s ↔ lamSeq m j n = z) ∧
      MeromorphicOn.divisor (charFun P' Q' a₁ a₂ m j) Set.univ z = (s.card : ℤ)) :
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Q') ∧
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] Q') :=
  inverse_problem_uniqueness_of_spectral_enum_bounds hP hQ hP' hQ' ha.1
    (ha.2.1.trans ha.2.2.1).le ha.2.2.2.1 ha.2.2.2.2 lamSeq hspec hspec'

/-- **Theorem 3.2 (open `delayRegionR1` specialization)**: For $(a_1, a_2) \in R_1$
($\pi / 3 < a_1 < 2\pi / 5 < a_2 < \pi$ with $2a_1 + a_2 / 2 \ge \pi$), if two Dirac potential
pairs $(P, Q)$ and $(P', Q')$ have identical four BVP spectral zero divisors
(`MeromorphicOn.divisor (charFun · · a₁ a₂ m j) Set.univ` for all $m, j \in \mathrm{Fin}\, 2$),
then $P = P'$ almost everywhere on $(a_1, \pi)$ and $Q = Q'$ almost everywhere on $(a_2, \pi)$
(and on $(0, \pi)$). -/
theorem inverse_problem_uniqueness_of_mem_delayRegionR1
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (hR1 : (a₁, a₂) ∈ delayRegionR1)
    (hspec : ∀ m j : Fin 2,
      MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ =
        MeromorphicOn.divisor (charFun P' Q' a₁ a₂ m j) Set.univ) :
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Q') ∧
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] Q') := by
  rw [mem_delayRegionR1_iff, mem_delayRegionR_iff] at hR1
  exact inverse_problem_uniqueness_thm32 hP hQ hP' hQ'
    ⟨hR1.1.1.le, hR1.1.2.1, hR1.2.1, hR1.1.2.2.2.1, hR1.2.2⟩ hspec

/-- **Theorem 3.2 (enumerated-spectra specialization on `delayRegionR1`)**: If $(a_1, a_2) \in R_1$
and for each $m, j \in \mathrm{Fin}\, 2$ a sequence $(\lambda_{n, j}^m)_{n \in \mathbb{Z}}$
enumerates the BVP eigenvalues of both $D_j(P, Q, m)$ and $D_j(P', Q', m)$ with identical
multiplicities, then $P =^{\mathrm{a.e.}} P'$ on $(a_1, \pi)$ and $Q =^{\mathrm{a.e.}} Q'$ on
$(a_2, \pi)$. -/
theorem inverse_problem_uniqueness_of_spectral_enum_R1
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (hR1 : (a₁, a₂) ∈ delayRegionR1)
    (lamSeq : Fin 2 → Fin 2 → ℤ → ℂ)
    (hspec : ∀ (m j : Fin 2) (z : ℂ), ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∈ s ↔ lamSeq m j n = z) ∧
      MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ z = (s.card : ℤ))
    (hspec' : ∀ (m j : Fin 2) (z : ℂ), ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∈ s ↔ lamSeq m j n = z) ∧
      MeromorphicOn.divisor (charFun P' Q' a₁ a₂ m j) Set.univ z = (s.card : ℤ)) :
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Q') ∧
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] Q') := by
  rw [mem_delayRegionR1_iff, mem_delayRegionR_iff] at hR1
  exact inverse_problem_uniqueness_of_spectral_enum_thm32 hP hQ hP' hQ'
    ⟨hR1.1.1.le, hR1.1.2.1, hR1.2.1, hR1.1.2.2.2.1, hR1.2.2⟩ lamSeq hspec hspec'

/-! ### 3. Theorem 3.3 and Remark 3.1: General $(P_\beta, Q_\beta)$ Family, Non-Uniqueness Including
$a_1 = \pi / 3$, and Dichotomy on $S = S_1 \cup S_2$ -/

/-- Explicit $\beta$-independent formula for the first characteristic function
$\Delta_1^m(\lambda) = \mathrm{charFun}\, P_\beta\, Q_\beta\, a_1\, a_2\, m\, 0\, \lambda$ of the
general family `(familyPotP h e₁ a₁ a₂ β, familyPotQ e₁ a₁ a₂ β)` built from any $L^2$ pair
$(h, e_1)$ solving $M(e_1) = e_1$ (`\eqref{301}`) when $\pi / 3 \le a_1 < a_2$ and
$2a_1 + a_2 / 2 < \pi$. -/
theorem charFun_zero_familyPot_eq {h e₁ : ℝ → ℂ} {a₁ a₂ : ℝ} (β : ℂ) (m : Fin 2) (lam : ℂ)
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ < a₂) (hsum : 2 * a₁ + a₂ / 2 < Real.pi)
    (hh : MeasureTheory.MemLp h 2
      (MeasureTheory.volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi)))
    (he₁ : MeasureTheory.MemLp e₁ 2
      (MeasureTheory.volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))))
    (heig : ∀ x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁), hankelDelayOp h a₁ a₂ e₁ x = e₁ x) :
    charFun (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m 0 lam =
      Complex.sin (lam * Real.pi) - paritySign m *
        ∫ x in (2 * a₁ + a₂ / 2)..Real.pi, h x * Complex.sin (lam * (Real.pi - 2 * x + a₁)) := by
  have ha₂pi : a₂ < Real.pi := by linarith [Real.pi_pos]
  rw [charFun_zero_eq_charIntegral1 ha₁ ha₁₂.le ha₂pi
    (isDiracPotential_familyPotP_of_bounds β ha₁ ha₁₂ he₁ hh)
    (isDiracPotential_familyPotQ_of_bounds β ha₁ hsum he₁) m lam,
    charIntegral1_familyPot_eq β m lam ha₁ ha₁₂ hsum heig]

/-- Explicit $\beta$-independent formula for the second characteristic function
$\Delta_2^m(\lambda) = \mathrm{charFun}\, P_\beta\, Q_\beta\, a_1\, a_2\, m\, 1\, \lambda$ of the
general family `(familyPotP h e₁ a₁ a₂ β, familyPotQ e₁ a₁ a₂ β)` built from any $L^2$ pair
$(h, e_1)$ solving $M(e_1) = e_1$ (`\eqref{301}`) when $\pi / 3 \le a_1 < a_2$ and
$2a_1 + a_2 / 2 < \pi$. -/
theorem charFun_one_familyPot_eq {h e₁ : ℝ → ℂ} {a₁ a₂ : ℝ} (β : ℂ) (m : Fin 2) (lam : ℂ)
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ < a₂) (hsum : 2 * a₁ + a₂ / 2 < Real.pi)
    (hh : MeasureTheory.MemLp h 2
      (MeasureTheory.volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi)))
    (he₁ : MeasureTheory.MemLp e₁ 2
      (MeasureTheory.volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))))
    (heig : ∀ x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁), hankelDelayOp h a₁ a₂ e₁ x = e₁ x) :
    charFun (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m 1 lam =
      -Complex.cos (lam * Real.pi) + paritySign m *
        ∫ x in (2 * a₁ + a₂ / 2)..Real.pi, h x * Complex.cos (lam * (Real.pi - 2 * x + a₁)) := by
  have ha₂pi : a₂ < Real.pi := by linarith [Real.pi_pos]
  rw [charFun_one_eq_charIntegral2 ha₁ ha₁₂.le ha₂pi
    (isDiracPotential_familyPotP_of_bounds β ha₁ ha₁₂ he₁ hh)
    (isDiracPotential_familyPotQ_of_bounds β ha₁ hsum he₁) m lam,
    charIntegral2_familyPot_eq β m lam ha₁ ha₁₂ hsum heig]

/-- **Theorem 3.3 (general $(h, e_1)$ family formulation over $\pi / 3 \le a_1 < a_2$,
$2a_1 + a_2 / 2 < \pi$)**: For any
$h \in L^2(2a_1 + a_2 / 2, \pi)$ and $e_1 \in L^2(a_1 + a_2 / 2, \pi - a_1)$ satisfying the
Hankel eigenvalue equation $M(e_1) = e_1$ on $(a_1 + a_2 / 2, \pi - a_1)$, every pair
`(familyPotP h e₁ a₁ a₂ β, familyPotQ e₁ a₁ a₂ β)` ($\beta \in \mathbb{C}$) consists of admissible
Dirac potentials whose characteristic functions $\Delta_j^m(\lambda)$, whole-plane spectral zero
divisors, and BVP eigenvalues `IsDiracBVPEigenvalue` for $D_j(P_\beta, Q_\beta, m)$ are completely
independent of $\beta$. -/
theorem familyPot_spectra_independent_of_param {h e₁ : ℝ → ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ < a₂) (hsum : 2 * a₁ + a₂ / 2 < Real.pi)
    (hh : MeasureTheory.MemLp h 2
      (MeasureTheory.volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi)))
    (he₁ : MeasureTheory.MemLp e₁ 2
      (MeasureTheory.volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))))
    (heig : ∀ x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁), hankelDelayOp h a₁ a₂ e₁ x = e₁ x) :
    (∀ β, IsDiracPotential a₁ (familyPotP h e₁ a₁ a₂ β) ∧
      IsDiracPotential a₂ (familyPotQ e₁ a₁ a₂ β)) ∧
    (∀ β m j, charFun (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m j =
      charFun (familyPotP h e₁ a₁ a₂ 0) (familyPotQ e₁ a₁ a₂ 0) a₁ a₂ m j) ∧
    (∀ β m j, MeromorphicOn.divisor
        (charFun (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m j) Set.univ =
      MeromorphicOn.divisor
        (charFun (familyPotP h e₁ a₁ a₂ 0) (familyPotQ e₁ a₁ a₂ 0) a₁ a₂ m j) Set.univ) ∧
    (∀ β m j lam,
      IsDiracBVPEigenvalue (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m j lam ↔
        IsDiracBVPEigenvalue (familyPotP h e₁ a₁ a₂ 0) (familyPotQ e₁ a₁ a₂ 0) a₁ a₂ m j lam) := by
  have hpi := Real.pi_pos
  have ha₂ : Real.pi / 3 ≤ a₂ := by linarith
  have ha₂pi : a₂ < Real.pi := by linarith
  have ha₁pi : a₁ ≤ Real.pi := by linarith
  have hpot (β : ℂ) : IsDiracPotential a₁ (familyPotP h e₁ a₁ a₂ β) ∧
      IsDiracPotential a₂ (familyPotQ e₁ a₁ a₂ β) :=
    ⟨isDiracPotential_familyPotP_of_bounds β ha₁ ha₁₂ he₁ hh,
      isDiracPotential_familyPotQ_of_bounds β ha₁ hsum he₁⟩
  have hcf (β : ℂ) (m j : Fin 2) :
      charFun (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m j =
        charFun (familyPotP h e₁ a₁ a₂ 0) (familyPotQ e₁ a₁ a₂ 0) a₁ a₂ m j := by
    ext lam
    rw [charFun_eq_charIntegral ha₁ ha₁₂.le ha₂pi (hpot β).1 (hpot β).2 m j lam,
      charFun_eq_charIntegral ha₁ ha₁₂.le ha₂pi (hpot 0).1 (hpot 0).2 m j lam]
    exact congrFun (charIntegral_familyPot_eq_zero_param β m j ha₁ ha₁₂ hsum heig) lam
  refine ⟨hpot, hcf, fun β m j ↦ by rw [hcf β m j], fun β m j lam ↦ ?_⟩
  rw [isDiracBVPEigenvalue_iff_charFun_eq_zero ha₁ ha₁pi ha₂ ha₂pi.le (hpot β).1 (hpot β).2,
    isDiracBVPEigenvalue_iff_charFun_eq_zero ha₁ ha₁pi ha₂ ha₂pi.le (hpot 0).1 (hpot 0).2,
    hcf β m j]

/-- **Theorem 3.3 (`DiracTwoDelays.tex:730`, six-inequality form for general $(h, e_1)$)**:
Under $\pi / 3 \le a_1 < 2\pi / 5$, $\pi / 3 \le a_2 < 2\pi / 3$, $a_1 < a_2$, and
$2a_1 + a_2 / 2 < \pi$, for any $L^2$ pair $(h, e_1)$ solving $M(e_1) = e_1$ on
$(a_1 + a_2 / 2, \pi - a_1)$, the characteristic functions, whole-plane zero divisors, and BVP
eigenvalues of $D_j(P_\beta, Q_\beta, m)$ for `(familyPotP h e₁ a₁ a₂ β, familyPotQ e₁ a₁ a₂ β)`
are independent of $\beta \in \mathbb{C}$. -/
theorem familyPot_spectra_independent_thm33 {h e₁ : ℝ → ℂ} {a₁ a₂ : ℝ}
    (ha : Real.pi / 3 ≤ a₁ ∧ a₁ < 2 * Real.pi / 5 ∧ Real.pi / 3 ≤ a₂ ∧
      a₂ < 2 * Real.pi / 3 ∧ a₁ < a₂ ∧ 2 * a₁ + a₂ / 2 < Real.pi)
    (hh : MeasureTheory.MemLp h 2
      (MeasureTheory.volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi)))
    (he₁ : MeasureTheory.MemLp e₁ 2
      (MeasureTheory.volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))))
    (heig : ∀ x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁), hankelDelayOp h a₁ a₂ e₁ x = e₁ x) :
    (∀ β, IsDiracPotential a₁ (familyPotP h e₁ a₁ a₂ β) ∧
      IsDiracPotential a₂ (familyPotQ e₁ a₁ a₂ β)) ∧
    (∀ β m j, charFun (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m j =
      charFun (familyPotP h e₁ a₁ a₂ 0) (familyPotQ e₁ a₁ a₂ 0) a₁ a₂ m j) ∧
    (∀ β m j, MeromorphicOn.divisor
        (charFun (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m j) Set.univ =
      MeromorphicOn.divisor
        (charFun (familyPotP h e₁ a₁ a₂ 0) (familyPotQ e₁ a₁ a₂ 0) a₁ a₂ m j) Set.univ) ∧
    (∀ β m j lam,
      IsDiracBVPEigenvalue (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m j lam ↔
        IsDiracBVPEigenvalue (familyPotP h e₁ a₁ a₂ 0) (familyPotQ e₁ a₁ a₂ 0) a₁ a₂ m j lam) := by
  obtain ⟨ha₁, ha₁₂, hsum⟩ := (nonUniqueness_delay_bounds_iff a₁ a₂).mp ha
  exact familyPot_spectra_independent_of_param ha₁ ha₁₂ hsum hh he₁ heig

/-- **Theorem 3.3 (iso-quadrispectral distinctness for any non-trivial Hankel eigenpair
$(h, e_1)$)**: Whenever $\pi / 3 \le a_1 < a_2$, $2a_1 + a_2 / 2 < \pi$, and $(h, e_1)$ is an $L^2$
solution of $M(e_1) = e_1$ on $(a_1 + a_2 / 2, \pi - a_1)$ with $e_1$ not vanishing a.e. on
$(a_1 + a_2 / 2, \pi - a_1)$, the $\mathbb{C}$-indexed family
`(familyPotP h e₁ a₁ a₂ β, familyPotQ e₁ a₁ a₂ β)` consists of pairwise a.e.-distinct admissible
Dirac potentials on $(a_1, \pi)$ and $(a_2, \pi)$ sharing identical characteristic functions,
spectral zero divisors, and BVP eigenvalues for all $m, j \in \mathrm{Fin}\, 2$. -/
theorem familyPot_isoQuadrispectral_of_hankelDelayOp_eq {h e₁ : ℝ → ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ < a₂) (hsum : 2 * a₁ + a₂ / 2 < Real.pi)
    (hh : MeasureTheory.MemLp h 2
      (MeasureTheory.volume.restrict (Set.Ioo (2 * a₁ + a₂ / 2) Real.pi)))
    (he₁ : MeasureTheory.MemLp e₁ 2
      (MeasureTheory.volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))))
    (heig : ∀ x ∈ Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁), hankelDelayOp h a₁ a₂ e₁ x = e₁ x)
    (he₁_ne : ¬ (e₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (a₁ + a₂ / 2) (Real.pi - a₁))] 0)) :
    (∀ β, IsDiracPotential a₁ (familyPotP h e₁ a₁ a₂ β) ∧
      IsDiracPotential a₂ (familyPotQ e₁ a₁ a₂ β)) ∧
    (∀ β m j, charFun (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m j =
      charFun (familyPotP h e₁ a₁ a₂ 0) (familyPotQ e₁ a₁ a₂ 0) a₁ a₂ m j) ∧
    (∀ β m j, MeromorphicOn.divisor
        (charFun (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m j) Set.univ =
      MeromorphicOn.divisor
        (charFun (familyPotP h e₁ a₁ a₂ 0) (familyPotQ e₁ a₁ a₂ 0) a₁ a₂ m j) Set.univ) ∧
    (∀ β m j lam,
      IsDiracBVPEigenvalue (familyPotP h e₁ a₁ a₂ β) (familyPotQ e₁ a₁ a₂ β) a₁ a₂ m j lam ↔
        IsDiracBVPEigenvalue (familyPotP h e₁ a₁ a₂ 0) (familyPotQ e₁ a₁ a₂ 0) a₁ a₂ m j lam) ∧
    (∀ ⦃β₁ β₂ : ℂ⦄, β₁ ≠ β₂ →
      ¬ (familyPotP h e₁ a₁ a₂ β₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)]
        familyPotP h e₁ a₁ a₂ β₂) ∧
      ¬ (familyPotQ e₁ a₁ a₂ β₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)]
        familyPotQ e₁ a₁ a₂ β₂)) := by
  obtain ⟨hpot, hcf, hdiv, hbvp⟩ :=
    familyPot_spectra_independent_of_param ha₁ ha₁₂ hsum hh he₁ heig
  have h0₁ : 0 ≤ a₁ := by linarith [Real.pi_pos]
  exact ⟨hpot, hcf, hdiv, hbvp, fun _ _ hβ ↦
    ⟨not_ae_eq_familyPotP h0₁ (by linarith) he₁_ne hβ,
      not_ae_eq_familyPotQ h0₁ (by linarith) he₁_ne hβ⟩⟩

/-- **Theorem 3.3 (unconditional BVP non-uniqueness over $\pi / 3 \le a_1 < a_2$,
$2a_1 + a_2 / 2 < \pi$)**: Whenever $\pi / 3 \le a_1 < a_2$ and $2a_1 + a_2 / 2 < \pi$ (covering
the entire Theorem 3.3 region including the boundary segment $a_1 = \pi / 3$,
$\pi / 3 < a_2 < 2\pi / 3$), there exists a $\mathbb{C}$-indexed family $(P_\beta, Q_\beta)$ of
admissible Dirac potentials that are pairwise a.e.-distinct on $(a_1, \pi)$ and $(a_2, \pi)$ for
$\beta_1 \ne \beta_2$, yet share identical characteristic functions, spectral zero divisors, and BVP
spectra `IsDiracBVPEigenvalue` for all $m, j \in \mathrm{Fin}\, 2$. -/
theorem inverse_problem_nonuniqueness_of_bounds {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ < a₂) (hsum : 2 * a₁ + a₂ / 2 < Real.pi) :
    ∃ (Pfam Qfam : ℂ → ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ β, IsDiracPotential a₁ (Pfam β) ∧ IsDiracPotential a₂ (Qfam β)) ∧
      (∀ β m j, charFun (Pfam β) (Qfam β) a₁ a₂ m j = charFun (Pfam 0) (Qfam 0) a₁ a₂ m j) ∧
      (∀ β m j, MeromorphicOn.divisor (charFun (Pfam β) (Qfam β) a₁ a₂ m j) Set.univ =
        MeromorphicOn.divisor (charFun (Pfam 0) (Qfam 0) a₁ a₂ m j) Set.univ) ∧
      (∀ β m j lam, IsDiracBVPEigenvalue (Pfam β) (Qfam β) a₁ a₂ m j lam ↔
        IsDiracBVPEigenvalue (Pfam 0) (Qfam 0) a₁ a₂ m j lam) ∧
      (∀ ⦃β₁ β₂ : ℂ⦄, β₁ ≠ β₂ →
        ¬ (Pfam β₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] Pfam β₂) ∧
        ¬ (Qfam β₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Qfam β₂)) :=
  ⟨familyPotP (hankelWitnessH a₁ a₂) (hankelWitnessE1 a₁ a₂) a₁ a₂,
    familyPotQ (hankelWitnessE1 a₁ a₂) a₁ a₂,
    familyPot_isoQuadrispectral_of_hankelDelayOp_eq ha₁ ha₁₂ hsum
      (memLp_hankelWitnessH a₁ a₂) (memLp_hankelWitnessE1 a₁ a₂)
      (hankelDelayOp_hankelWitnessE1 hsum) (not_ae_eq_zero_hankelWitnessE1 hsum)⟩

/-- **Theorem 3.3 (`DiracTwoDelays.tex:730`, unconditional BVP non-uniqueness on the exact
six-inequality closed-at-$\pi / 3$ region)**: Under $\pi / 3 \le a_1 < 2\pi / 5$,
$\pi / 3 \le a_2 < 2\pi / 3$, $a_1 < a_2$, and $2a_1 + a_2 / 2 < \pi$, there exists a
$\mathbb{C}$-indexed family $(P_\beta, Q_\beta)$ of pairwise a.e.-distinct admissible Dirac
potentials on $(a_1, \pi)$ and $(a_2, \pi)$ sharing identical characteristic functions, spectral
zero divisors, and BVP eigenvalues for all $m, j \in \mathrm{Fin}\, 2$. -/
theorem inverse_problem_nonuniqueness_thm33 {a₁ a₂ : ℝ}
    (ha : Real.pi / 3 ≤ a₁ ∧ a₁ < 2 * Real.pi / 5 ∧ Real.pi / 3 ≤ a₂ ∧
      a₂ < 2 * Real.pi / 3 ∧ a₁ < a₂ ∧ 2 * a₁ + a₂ / 2 < Real.pi) :
    ∃ (Pfam Qfam : ℂ → ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ β, IsDiracPotential a₁ (Pfam β) ∧ IsDiracPotential a₂ (Qfam β)) ∧
      (∀ β m j, charFun (Pfam β) (Qfam β) a₁ a₂ m j = charFun (Pfam 0) (Qfam 0) a₁ a₂ m j) ∧
      (∀ β m j, MeromorphicOn.divisor (charFun (Pfam β) (Qfam β) a₁ a₂ m j) Set.univ =
        MeromorphicOn.divisor (charFun (Pfam 0) (Qfam 0) a₁ a₂ m j) Set.univ) ∧
      (∀ β m j lam, IsDiracBVPEigenvalue (Pfam β) (Qfam β) a₁ a₂ m j lam ↔
        IsDiracBVPEigenvalue (Pfam 0) (Qfam 0) a₁ a₂ m j lam) ∧
      (∀ ⦃β₁ β₂ : ℂ⦄, β₁ ≠ β₂ →
        ¬ (Pfam β₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] Pfam β₂) ∧
        ¬ (Qfam β₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Qfam β₂)) := by
  obtain ⟨ha₁, ha₁₂, hsum⟩ := (nonUniqueness_delay_bounds_iff a₁ a₂).mp ha
  exact inverse_problem_nonuniqueness_of_bounds ha₁ ha₁₂ hsum

/-- **Theorem 3.3 (open `delayRegionR2` specialization)**: For every delay pair $(a_1, a_2) \in R_2$
($\pi / 3 < a_1 < 2\pi / 5$, $\pi / 3 < a_2 < 2\pi / 3$, $a_1 < a_2$, $2a_1 + a_2 / 2 < \pi$),
there exists a $\mathbb{C}$-indexed family $(P_\beta, Q_\beta)_{\beta \in \mathbb{C}}$ of Dirac
potentials that are pairwise almost-everywhere distinct on $(a_1, \pi)$ and $(a_2, \pi)$ for
$\beta_1 \ne \beta_2$, yet induce identical characteristic functions $\Delta_j^m(\lambda)$ and
identical BVP spectra `IsDiracBVPEigenvalue` for all $m, j \in \mathrm{Fin}\, 2$. -/
theorem inverse_problem_nonuniqueness_of_mem_delayRegionR2 {a₁ a₂ : ℝ}
    (hR2 : (a₁, a₂) ∈ delayRegionR2) :
    ∃ (Pfam Qfam : ℂ → ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ β, IsDiracPotential a₁ (Pfam β) ∧ IsDiracPotential a₂ (Qfam β)) ∧
      (∀ β m j, charFun (Pfam β) (Qfam β) a₁ a₂ m j = charFun (Pfam 0) (Qfam 0) a₁ a₂ m j) ∧
      (∀ β m j lam, IsDiracBVPEigenvalue (Pfam β) (Qfam β) a₁ a₂ m j lam ↔
        IsDiracBVPEigenvalue (Pfam 0) (Qfam 0) a₁ a₂ m j lam) ∧
      (∀ ⦃β₁ β₂ : ℂ⦄, β₁ ≠ β₂ →
        ¬ (Pfam β₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] Pfam β₂) ∧
        ¬ (Qfam β₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Qfam β₂)) := by
  rw [mem_delayRegionR2_iff, mem_delayRegionR_iff] at hR2
  obtain ⟨Pfam, Qfam, hpot, hcf, _, hbvp, hdiff⟩ :=
    inverse_problem_nonuniqueness_of_bounds hR2.1.1.le hR2.1.2.2.2.2 hR2.2.2
  exact ⟨Pfam, Qfam, hpot, hcf, hbvp, hdiff⟩

/-- **Sharp Abstract & Section 1 Dichotomy (`DiracTwoDelays.tex:90, 123, 151`)**: Across the entire
ordered-delay triangle $\pi / 3 \le a_1 < a_2 < \pi$ (including the full standing-assumption region
$\pi / 3 \le a_1 < 2\pi / 5$, $\pi / 3 \le a_2 < \pi$, $a_1 < a_2$ at the boundary $a_1 = \pi / 3$),
the four BVP spectral zero divisors uniquely determine $(P, Q)$ almost everywhere on $(a_1, \pi)$
and $(a_2, \pi)$ if and only if $2a_1 + a_2 / 2 \ge \pi$. -/
theorem inverse_problem_uniqueness_iff_of_lt {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ < a₂) (ha₂pi : a₂ < Real.pi) :
    (∀ P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      IsDiracPotential a₁ P → IsDiracPotential a₂ Q →
      IsDiracPotential a₁ P' → IsDiracPotential a₂ Q' →
      (∀ m j : Fin 2,
        MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ =
          MeromorphicOn.divisor (charFun P' Q' a₁ a₂ m j) Set.univ) →
      P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] P' ∧
        Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Q') ↔
      Real.pi ≤ 2 * a₁ + a₂ / 2 := by
  refine ⟨fun huniq ↦ ?_, fun hsum P Q P' Q' hP hQ hP' hQ' hspec ↦
    (inverse_problem_uniqueness_of_bounds hP hQ hP' hQ' ha₁ ha₁₂.le ha₂pi hsum hspec).1⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨Pfam, Qfam, hpot, _, hdiv, _, hdiff⟩ :=
    inverse_problem_nonuniqueness_of_bounds ha₁ ha₁₂ hlt
  exact (hdiff one_ne_zero).1
    (huniq (Pfam 1) (Qfam 1) (Pfam 0) (Qfam 0) (hpot 1).1 (hpot 1).2 (hpot 0).1 (hpot 0).2
      (hdiv 1)).1

/-- **Remark 3.1 (Uniqueness on $S_1$)**: For $(a_1, a_2) \in S_1$
($2\pi / 5 \le a_2 < a_1 < \pi$), equality of the four BVP spectral zero divisors uniquely
determines $P$ a.e. on $(a_1, \pi)$ and $Q$ a.e. on $(a_2, \pi)$. -/
theorem inverse_problem_uniqueness_of_mem_delayRegionS1
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (hS1 : (a₁, a₂) ∈ delayRegionS1)
    (hspec : ∀ m j : Fin 2,
      MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ =
        MeromorphicOn.divisor (charFun P' Q' a₁ a₂ m j) Set.univ) :
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Q') ∧
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] Q') := by
  have hpi := Real.pi_pos
  have hS1' := hS1
  rw [mem_delayRegionS1_iff] at hS1'
  have ha₂ : Real.pi / 3 ≤ a₂ := by linarith [hS1'.1]
  have ha₂₁ : a₂ ≤ a₁ := hS1'.2.1.le
  have ha₁pi : a₁ < Real.pi := hS1'.2.2
  have hchar (m j : Fin 2) : charFun P Q a₁ a₂ m j = charFun P' Q' a₁ a₂ m j :=
    charFun_eq_of_divisor_eq_of_lt ha₂ ha₂₁ ha₁pi hP hQ hP' hQ' m j (hspec m j)
  have hKG (m : Fin 2) := kernels_ae_eq_Ioo_zero_pi_of_gt ha₂ ha₂₁ ha₁pi hP hQ hP' hQ' m
    (hchar m 0) (hchar m 1)
  exact potentials_ae_eq_of_mem_delayRegionS1 hP hQ hP' hQ' hS1
    (fun m ↦ (hKG m).1) (fun m ↦ (hKG m).2)

/-- **Remark 3.1 (Non-uniqueness on $S_2$ and the lower triangle via $P = 0$ one-delay
reduction)**: For every $(a_1, a_2) \in S_2$ ($\pi / 3 \le a_2 < 2\pi / 5$ and $a_2 < a_1 < \pi$,
including the lower triangle $\pi / 3 \le a_2 < a_1 < 2\pi / 5$), taking $P = 0$ yields a
$\mathbb{C}$-indexed family $Q_\beta$ of admissible Dirac potentials with pairwise a.e.-distinct
restrictions on $(a_2, \pi)$ for $\beta_1 \ne \beta_2$ that induce identical characteristic
functions and identical BVP spectra `IsDiracBVPEigenvalue` for all $m, j \in \mathrm{Fin}\, 2$. -/
theorem inverse_problem_nonuniqueness_of_mem_delayRegionS2 {a₁ a₂ : ℝ}
    (hS2 : (a₁, a₂) ∈ delayRegionS2) :
    ∃ Qfam : ℂ → ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      IsDiracPotential a₁ 0 ∧ (∀ β, IsDiracPotential a₂ (Qfam β)) ∧
      (∀ β m j, charFun 0 (Qfam β) a₁ a₂ m j = charFun 0 (Qfam 0) a₁ a₂ m j) ∧
      (∀ β m j lam, IsDiracBVPEigenvalue 0 (Qfam β) a₁ a₂ m j lam ↔
        IsDiracBVPEigenvalue 0 (Qfam 0) a₁ a₂ m j lam) ∧
      (∀ ⦃β₁ β₂ : ℂ⦄, β₁ ≠ β₂ →
        ¬ (Qfam β₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Qfam β₂)) := by
  have hpi := Real.pi_pos
  have hS2' := hS2
  rw [mem_delayRegionS2_iff] at hS2'
  rcases hS2' with ⟨ha₂_lo, _, ha₂₁, ha₁pi⟩
  have ha₁_lo : Real.pi / 3 ≤ a₁ := by linarith
  have ha₂pi : a₂ ≤ Real.pi := by linarith
  obtain ⟨Qfam, hP0, hQfam, _, hci, hdiff⟩ :=
    exists_isoQuadrispectral_oneDelay_of_mem_delayRegionS2 hS2
  have hcf (β : ℂ) (m j : Fin 2) :
      charFun 0 (Qfam β) a₁ a₂ m j = charFun 0 (Qfam 0) a₁ a₂ m j := by
    ext lam
    rw [charFun_swap_delays 0 (Qfam β) a₁ a₂ m j lam,
      charFun_swap_delays 0 (Qfam 0) a₁ a₂ m j lam,
      smul_zero,
      charFun_eq_charIntegral ha₂_lo ha₂₁.le ha₁pi (hQfam β) (IsDiracPotential.zero a₁) 0 j lam,
      charFun_eq_charIntegral ha₂_lo ha₂₁.le ha₁pi (hQfam 0) (IsDiracPotential.zero a₁) 0 j lam]
    have hKβ : ∀ x, kernelK (Qfam β) 0 a₂ a₁ 0 x = kernelK 0 (Qfam β) a₁ a₂ m x := fun x ↦ by
      have h := kernelK_swap_delays 0 (Qfam β) a₁ a₂ m x
      simpa only [smul_zero] using h.symm
    have hGβ : ∀ x, kernelG (Qfam β) 0 a₂ a₁ 0 x = kernelG 0 (Qfam β) a₁ a₂ m x := fun x ↦ by
      have h := kernelG_swap_delays 0 (Qfam β) a₁ a₂ m x
      simpa only [smul_zero] using h.symm
    have hK0 : ∀ x, kernelK (Qfam 0) 0 a₂ a₁ 0 x = kernelK 0 (Qfam 0) a₁ a₂ m x := fun x ↦ by
      have h := kernelK_swap_delays 0 (Qfam 0) a₁ a₂ m x
      simpa only [smul_zero] using h.symm
    have hG0 : ∀ x, kernelG (Qfam 0) 0 a₂ a₁ 0 x = kernelG 0 (Qfam 0) a₁ a₂ m x := fun x ↦ by
      have h := kernelG_swap_delays 0 (Qfam 0) a₁ a₂ m x
      simpa only [smul_zero] using h.symm
    have heqKβ : kernelK (Qfam β) 0 a₂ a₁ 0 = kernelK 0 (Qfam β) a₁ a₂ m := funext hKβ
    have heqGβ : kernelG (Qfam β) 0 a₂ a₁ 0 = kernelG 0 (Qfam β) a₁ a₂ m := funext hGβ
    have heqK0 : kernelK (Qfam 0) 0 a₂ a₁ 0 = kernelK 0 (Qfam 0) a₁ a₂ m := funext hK0
    have heqG0 : kernelG (Qfam 0) 0 a₂ a₁ 0 = kernelG 0 (Qfam 0) a₁ a₂ m := funext hG0
    rw [heqKβ, heqGβ, heqK0, heqG0]
    exact congrFun (hci (a₂ / 2) β m j) lam
  refine ⟨Qfam, hP0, hQfam, hcf, fun β m j lam ↦ ?_, hdiff⟩
  rw [isDiracBVPEigenvalue_iff_charFun_eq_zero ha₁_lo ha₁pi.le ha₂_lo ha₂pi hP0 (hQfam β),
    isDiracBVPEigenvalue_iff_charFun_eq_zero ha₁_lo ha₁pi.le ha₂_lo ha₂pi hP0 (hQfam 0),
    hcf β m j]

/-! ### 4. Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Non-degenerate intended-domain witness in `delayRegionR1`: at
$(a_1, a_2) = (3\pi / 8, \pi / 2) \in R_1$, the non-zero Dirac potentials
$P = \mathbf{1}_{(3\pi / 8, \pi)} \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ and $Q = 0$
satisfy all standing assumptions of Theorem 2.1, Lemma 3.1, and Theorem 3.2 and admit actual BVP
eigenvalues (`IsDiracBVPEigenvalue`). -/
theorem nonvacuity_delayRegionR1_bvp :
    let a₁ : ℝ := 3 * Real.pi / 8
    let a₂ : ℝ := Real.pi / 2
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      diracPotentialMatrix 0 ((Set.Ioo a₁ Real.pi).indicator 1)
    let Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ := 0
    (a₁, a₂) ∈ delayRegionR1 ∧ IsDiracPotential a₁ P ∧ IsDiracPotential a₂ Q ∧
      ¬ (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] 0) ∧
      ∃ lam : ℂ, IsDiracBVPEigenvalue P Q a₁ a₂ 0 0 lam := by
  dsimp only
  have hpi := Real.pi_pos
  have hR1 : (3 * Real.pi / 8, Real.pi / 2) ∈ delayRegionR1 := by
    rw [mem_delayRegionR1_iff, mem_delayRegionR_iff]
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      by linarith, by linarith⟩
  have hP : IsDiracPotential (3 * Real.pi / 8)
      (diracPotentialMatrix 0 ((Set.Ioo (3 * Real.pi / 8) Real.pi).indicator 1)) := by
    have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) :=
      ⟨isCompact_Icc.measure_lt_top⟩
    have hind : MeasureTheory.MemLp
        ((Set.Ioo (3 * Real.pi / 8) Real.pi).indicator (1 : ℝ → ℂ)) 2
        (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
      rw [MeasureTheory.memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
      exact MeasureTheory.memLp_const (1 : ℂ)
    refine isDiracPotential_diracPotentialMatrix MeasureTheory.MemLp.zero hind fun x hx ↦ ⟨rfl, ?_⟩
    exact Set.indicator_of_notMem (fun hm : x ∈ Set.Ioo (3 * Real.pi / 8) Real.pi ↦
      not_lt_of_gt hx.2 hm.1) 1
  refine ⟨hR1, hP, IsDiracPotential.zero _, fun hae ↦ ?_, ?_⟩
  · rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo] at hae
    have hpos : 0 < MeasureTheory.volume (Set.Ioo (3 * Real.pi / 8) Real.pi) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    have hsub : Set.Ioo (3 * Real.pi / 8) Real.pi ⊆
        {x | x ∈ Set.Ioo (3 * Real.pi / 8) Real.pi →
          diracPotentialMatrix 0 ((Set.Ioo (3 * Real.pi / 8) Real.pi).indicator 1) x = 0}ᶜ := by
      intro x hx hmem
      have h0 := congr_arg (fun M ↦ M 0 1) (hmem hx)
      simp [diracPotentialMatrix_zero_one, Set.indicator_of_mem hx] at h0
    exact hpos.ne' (MeasureTheory.measure_mono_null hsub hae)
  · obtain ⟨lamSeq, hzero, _⟩ := exists_eigenvalue_enumeration
      (by linarith : Real.pi / 3 ≤ 3 * Real.pi / 8)
      (by linarith : 3 * Real.pi / 8 ≤ Real.pi / 2)
      (by linarith : Real.pi / 2 < Real.pi) hP (IsDiracPotential.zero _) 0 0
    refine ⟨lamSeq 0, ?_⟩
    rw [isDiracBVPEigenvalue_iff_charFun_eq_zero
      (by linarith) (by linarith) (by linarith) (by linarith) hP (IsDiracPotential.zero _)]
    exact hzero 0

/-- Non-degenerate intended-domain witness in `delayRegionR2`: at
$(a_1, a_2) = (7\pi / 20, 2\pi / 5) \in R_2$, the iso-quadrispectral pair
$(P_0, Q_0)$ and $(P_1, Q_1)$ constructed in Theorem 3.3 are almost-everywhere distinct
admissible Dirac potentials sharing identical BVP eigenvalues. -/
theorem nonvacuity_delayRegionR2_bvp :
    ∃ (a₁ a₂ : ℝ) (P₀ Q₀ P₁ Q₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      (a₁, a₂) ∈ delayRegionR2 ∧
      IsDiracPotential a₁ P₀ ∧ IsDiracPotential a₂ Q₀ ∧
      IsDiracPotential a₁ P₁ ∧ IsDiracPotential a₂ Q₁ ∧
      ¬ (P₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] P₀) ∧
      ¬ (Q₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Q₀) ∧
      (∀ m j lam, IsDiracBVPEigenvalue P₁ Q₁ a₁ a₂ m j lam ↔
        IsDiracBVPEigenvalue P₀ Q₀ a₁ a₂ m j lam) ∧
      ∃ lam : ℂ, IsDiracBVPEigenvalue P₀ Q₀ a₁ a₂ 0 0 lam := by
  have hpi := Real.pi_pos
  have hR2 : (7 * Real.pi / 20, 2 * Real.pi / 5) ∈ delayRegionR2 := by
    rw [mem_delayRegionR2_iff, mem_delayRegionR_iff]
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      by linarith, by linarith⟩
  obtain ⟨Pfam, Qfam, hpot, _, hbvp, hdiff⟩ :=
    inverse_problem_nonuniqueness_of_mem_delayRegionR2 hR2
  obtain ⟨lamSeq, hzero, _⟩ := exists_eigenvalue_enumeration
    (by linarith : Real.pi / 3 ≤ 7 * Real.pi / 20)
    (by linarith : 7 * Real.pi / 20 ≤ 2 * Real.pi / 5)
    (by linarith : 2 * Real.pi / 5 < Real.pi) (hpot 0).1 (hpot 0).2 0 0
  refine ⟨7 * Real.pi / 20, 2 * Real.pi / 5, Pfam 0, Qfam 0, Pfam 1, Qfam 1,
    hR2, (hpot 0).1, (hpot 0).2, (hpot 1).1, (hpot 1).2,
    (hdiff one_ne_zero).1, (hdiff one_ne_zero).2, hbvp 1, lamSeq 0, ?_⟩
  rw [isDiracBVPEigenvalue_iff_charFun_eq_zero
    (by linarith) (by linarith) (by linarith) (by linarith) (hpot 0).1 (hpot 0).2]
  exact hzero 0

/-- Non-degenerate intended-domain witnesses in `delayRegionS1` ($(\pi / 2, 2\pi / 5)$) and
`delayRegionS2` ($(\pi / 2, \pi / 3)$) confirming Remark 3.1. -/
theorem nonvacuity_delayRegionS1_S2_bvp :
    (∃ (a₁ a₂ : ℝ) (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      (a₁, a₂) ∈ delayRegionS1 ∧ IsDiracPotential a₁ P ∧ IsDiracPotential a₂ Q ∧
      ∃ lam : ℂ, IsDiracBVPEigenvalue P Q a₁ a₂ 0 0 lam) ∧
    (∃ (a₁ a₂ : ℝ) (Q₀ Q₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      (a₁, a₂) ∈ delayRegionS2 ∧ IsDiracPotential a₁ 0 ∧
      IsDiracPotential a₂ Q₀ ∧ IsDiracPotential a₂ Q₁ ∧
      ¬ (Q₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Q₀) ∧
      (∀ m j lam, IsDiracBVPEigenvalue 0 Q₁ a₁ a₂ m j lam ↔
        IsDiracBVPEigenvalue 0 Q₀ a₁ a₂ m j lam)) := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_⟩
  · have hS1 : (Real.pi / 2, 2 * Real.pi / 5) ∈ delayRegionS1 := by
      rw [mem_delayRegionS1_iff]; exact ⟨le_rfl, by linarith, by linarith⟩
    refine ⟨Real.pi / 2, 2 * Real.pi / 5, 0, 0, hS1, IsDiracPotential.zero _,
      IsDiracPotential.zero _, 0, ?_⟩
    rw [isDiracBVPEigenvalue_iff_charFun_eq_zero
      (by linarith) (by linarith) (by linarith) (by linarith)
      (IsDiracPotential.zero _) (IsDiracPotential.zero _)]
    simp
  · have hS2 : (Real.pi / 2, Real.pi / 3) ∈ delayRegionS2 := by
      rw [mem_delayRegionS2_iff]; exact ⟨le_rfl, by linarith, by linarith, by linarith⟩
    obtain ⟨Qfam, hP0, hQfam, _, hbvp, hdiff⟩ :=
      inverse_problem_nonuniqueness_of_mem_delayRegionS2 hS2
    exact ⟨Real.pi / 2, Real.pi / 3, Qfam 0, Qfam 1, hS2, hP0, hQfam 0, hQfam 1,
      hdiff one_ne_zero, hbvp 1⟩

/-- Non-degenerate boundary witnesses at $a_1 = \pi / 3$ (outside open `delayRegionR1` and
`delayRegionR2`): (1) at the critical corner $(a_1, a_2) = (\pi / 3, 2\pi / 3)$ where
$2a_1 + a_2 / 2 = \pi$, Theorem 3.2 (`inverse_problem_uniqueness_thm32`) applies to a non-zero
Dirac potential admitting BVP eigenvalues; and (2) at $(a_1, a_2) = (\pi / 3, \pi / 2)$ where
$2a_1 + a_2 / 2 = 11\pi / 12 < \pi$, Theorem 3.3 (`inverse_problem_nonuniqueness_thm33`) produces
almost-everywhere distinct admissible Dirac potentials sharing identical BVP eigenvalues. -/
theorem nonvacuity_boundary_pi_div_three_bvp :
    (let a₁ : ℝ := Real.pi / 3
      let a₂ : ℝ := 2 * Real.pi / 3
      let P : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
        diracPotentialMatrix 0 ((Set.Ioo a₁ Real.pi).indicator 1)
      let Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ := 0
      (a₁, a₂) ∉ delayRegionR1 ∧
      (Real.pi / 3 ≤ a₁ ∧ a₁ < 2 * Real.pi / 5 ∧ 2 * Real.pi / 5 < a₂ ∧
        a₂ < Real.pi ∧ Real.pi ≤ 2 * a₁ + a₂ / 2) ∧
      IsDiracPotential a₁ P ∧ IsDiracPotential a₂ Q ∧
      ¬ (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] 0) ∧
      ∃ lam : ℂ, IsDiracBVPEigenvalue P Q a₁ a₂ 0 0 lam) ∧
    (let a₁ : ℝ := Real.pi / 3
      let a₂ : ℝ := Real.pi / 2
      (a₁, a₂) ∉ delayRegionR2 ∧
      (Real.pi / 3 ≤ a₁ ∧ a₁ < 2 * Real.pi / 5 ∧ Real.pi / 3 ≤ a₂ ∧
        a₂ < 2 * Real.pi / 3 ∧ a₁ < a₂ ∧ 2 * a₁ + a₂ / 2 < Real.pi) ∧
      ∃ P₀ Q₀ P₁ Q₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
        IsDiracPotential a₁ P₀ ∧ IsDiracPotential a₂ Q₀ ∧
        IsDiracPotential a₁ P₁ ∧ IsDiracPotential a₂ Q₁ ∧
        ¬ (P₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] P₀) ∧
        ¬ (Q₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Q₀) ∧
        (∀ m j lam, IsDiracBVPEigenvalue P₁ Q₁ a₁ a₂ m j lam ↔
          IsDiracBVPEigenvalue P₀ Q₀ a₁ a₂ m j lam) ∧
        ∃ lam : ℂ, IsDiracBVPEigenvalue P₀ Q₀ a₁ a₂ 0 0 lam) := by
  dsimp only
  have hpi := Real.pi_pos
  refine ⟨?_, ?_⟩
  · have hnotR1 : (Real.pi / 3, 2 * Real.pi / 3) ∉ delayRegionR1 := by
      rw [mem_delayRegionR1_iff, mem_delayRegionR_iff]
      intro h; exact lt_irrefl _ h.1.1
    have ha32 : Real.pi / 3 ≤ Real.pi / 3 ∧ Real.pi / 3 < 2 * Real.pi / 5 ∧
        2 * Real.pi / 5 < 2 * Real.pi / 3 ∧ 2 * Real.pi / 3 < Real.pi ∧
        Real.pi ≤ 2 * (Real.pi / 3) + (2 * Real.pi / 3) / 2 :=
      ⟨le_rfl, by linarith, by linarith, by linarith, by linarith⟩
    have hP : IsDiracPotential (Real.pi / 3)
        (diracPotentialMatrix 0 ((Set.Ioo (Real.pi / 3) Real.pi).indicator 1)) := by
      have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) :=
        ⟨isCompact_Icc.measure_lt_top⟩
      have hind : MeasureTheory.MemLp
          ((Set.Ioo (Real.pi / 3) Real.pi).indicator (1 : ℝ → ℂ)) 2
          (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
        rw [MeasureTheory.memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
        exact MeasureTheory.memLp_const (1 : ℂ)
      refine isDiracPotential_diracPotentialMatrix MeasureTheory.MemLp.zero hind
        fun x hx ↦ ⟨rfl, ?_⟩
      exact Set.indicator_of_notMem (fun hm : x ∈ Set.Ioo (Real.pi / 3) Real.pi ↦
        not_lt_of_gt hx.2 hm.1) 1
    refine ⟨hnotR1, ha32, hP, IsDiracPotential.zero _, fun hae ↦ ?_, ?_⟩
    · rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo] at hae
      have hpos : 0 < MeasureTheory.volume (Set.Ioo (Real.pi / 3) Real.pi) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
      have hsub : Set.Ioo (Real.pi / 3) Real.pi ⊆
          {x | x ∈ Set.Ioo (Real.pi / 3) Real.pi →
            diracPotentialMatrix 0 ((Set.Ioo (Real.pi / 3) Real.pi).indicator 1) x = 0}ᶜ := by
        intro x hx hmem
        have h0 := congr_arg (fun M ↦ M 0 1) (hmem hx)
        simp [diracPotentialMatrix_zero_one, Set.indicator_of_mem hx] at h0
      exact hpos.ne' (MeasureTheory.measure_mono_null hsub hae)
    · obtain ⟨lamSeq, hzero, _⟩ := exists_eigenvalue_enumeration
        (le_rfl : Real.pi / 3 ≤ Real.pi / 3)
        (by linarith : Real.pi / 3 ≤ 2 * Real.pi / 3)
        (by linarith : 2 * Real.pi / 3 < Real.pi) hP (IsDiracPotential.zero _) 0 0
      refine ⟨lamSeq 0, ?_⟩
      rw [isDiracBVPEigenvalue_iff_charFun_eq_zero
        le_rfl (by linarith) (by linarith) (by linarith) hP (IsDiracPotential.zero _)]
      exact hzero 0
  · have hnotR2 : (Real.pi / 3, Real.pi / 2) ∉ delayRegionR2 := by
      rw [mem_delayRegionR2_iff, mem_delayRegionR_iff]
      intro h; exact lt_irrefl _ h.1.1
    have ha33 : Real.pi / 3 ≤ Real.pi / 3 ∧ Real.pi / 3 < 2 * Real.pi / 5 ∧
        Real.pi / 3 ≤ Real.pi / 2 ∧ Real.pi / 2 < 2 * Real.pi / 3 ∧
        Real.pi / 3 < Real.pi / 2 ∧ 2 * (Real.pi / 3) + (Real.pi / 2) / 2 < Real.pi :=
      ⟨le_rfl, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    obtain ⟨Pfam, Qfam, hpot, _, _, hbvp, hdiff⟩ := inverse_problem_nonuniqueness_thm33 ha33
    obtain ⟨lamSeq, hzero, _⟩ := exists_eigenvalue_enumeration
      (le_rfl : Real.pi / 3 ≤ Real.pi / 3)
      (by linarith : Real.pi / 3 ≤ Real.pi / 2)
      (by linarith : Real.pi / 2 < Real.pi) (hpot 0).1 (hpot 0).2 0 0
    refine ⟨hnotR2, ha33, ⟨Pfam 0, Qfam 0, Pfam 1, Qfam 1,
      (hpot 0).1, (hpot 0).2, (hpot 1).1, (hpot 1).2,
      (hdiff one_ne_zero).1, (hdiff one_ne_zero).2, hbvp 1, lamSeq 0, ?_⟩⟩
    rw [isDiracBVPEigenvalue_iff_charFun_eq_zero
      le_rfl (by linarith) (by linarith) (by linarith) (hpot 0).1 (hpot 0).2]
    exact hzero 0

end Papers.arxiv_2308_08439
