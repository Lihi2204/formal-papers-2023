module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Albouy, Holger R. Dullin, "Bounded
   orbits for 3 bodies in $\mathbb{R}^4$", arXiv:2309.14579, https://arxiv.org/abs/2309.14579,
   DOI: https://doi.org/10.1142/S2972458924500035. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14579.Defs
public import Papers.arxiv_2309_14579.BivectorCone
public import Papers.arxiv_2309_14579.JacobiPhase

import Mathlib.Tactic

/-!
# Energy Infimum Boundedness, Sublevel Estimates, and Asymptotic Characterization

Formalization of `pro:bounded`, quantitative sublevel distance and kinetic-energy bounds, and
`pro:inf` from Alain Albouy and Holger R. Dullin, *Bounded orbits for 3 bodies in
$\mathbb{R}^4$* (`arXiv:2309.14579`), `CritPtsInfty4D_corrAA.tex`
(`CritPtsInfty4D_corrAA.tex:75-99`), using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_14579.stateEnergy_pair_lower_bound`: Jacobi pair angular-momentum lower
  bound, kinetic lower bound, and quadratic one-third-kinetic minus pair-potential estimate.
- `Papers.arxiv_2309_14579.proposition_bounded` (`pro:bounded`): lower boundedness of the
  mechanical energy on `AngularMomentumSubmanifold m L` for positive masses `m` and rank-4 `L`.
- `Papers.arxiv_2309_14579.energyInfimum_le`,
  `Papers.arxiv_2309_14579.energyInfimum_lt_zero`: `H_inf ≤ H(s)` and `H_inf < 0`.
- `Papers.arxiv_2309_14579.sublevel_dist_lower_bound`,
  `Papers.arxiv_2309_14579.sublevel_kinetic_bdd`: uniform lower bound on inter-body distances
  and uniform upper bound on kinetic energy on energy sublevels `{s | stateEnergy m s ≤ E}`.
- `Papers.arxiv_2309_14579.kineticEnergy_le_of_scaling`: kinetic energy bound via phase scaling.
- `Papers.arxiv_2309_14579.proposition_inf` (`pro:inf`): every unbounded energy-minimizing
  sequence on `AngularMomentumSubmanifold m L` forces `L = a ∧ b + A ∧ B` (`a ∧ b ≠ 0`) and
  `energyInfimum m L = -(m i * m j)^3 / (2 * ‖a ∧ b‖^2 * (m i + m j))` for some `i < j`.
-/

public section

namespace Papers.arxiv_2309_14579

open exteriorPower Dynamics Topology Filter Metric
open scoped RealInnerProductSpace

/-! ### 1. Algebraic Quadratic Bounds and `pro:bounded` -/

private lemma eq_of_isDistinctTriple {i j k : Fin 3} (ht : IsDistinctTriple i j k) (a : Fin 3) :
    a = i ∨ a = j ∨ a = k := by
  rw [isDistinctTriple_iff] at ht
  rcases ht with ⟨h1, h2, h3⟩; revert a i j k h1 h2 h3; decide

private lemma wedgeCLM_smul_left (c : ℝ) (u w : EuclideanSpace ℝ (Fin 4)) :
    wedgeCLM (c • u) w = c • wedgeCLM u w := by rw [map_smul, smul_apply]

private lemma wedgeCLM_smul_right (c : ℝ) (u w : EuclideanSpace ℝ (Fin 4)) :
    wedgeCLM u (c • w) = c • wedgeCLM u w := map_smul (wedgeCLM u) c w

private lemma wedgeCLM_sub_right (u w₁ w₂ : EuclideanSpace ℝ (Fin 4)) :
    wedgeCLM u (w₁ - w₂) = wedgeCLM u w₁ - wedgeCLM u w₂ := map_sub (wedgeCLM u) w₁ w₂

private lemma wedgeCLM_zero_left (w : EuclideanSpace ℝ (Fin 4)) : wedgeCLM 0 w = 0 := by
  rw [map_zero, zero_apply]

private lemma tendsto_const_div_atTop_nhds_zero {c : ℝ} {f : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) : Tendsto (fun n ↦ c / f n) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero.comp hf)

private lemma pair_one_third_quad_lower_bound {l₁ μ c d : ℝ} (hl₁ : 0 < l₁) (hμ : 0 < μ)
    (hd : 0 < d) : -(3 * μ * c ^ 2) / (2 * l₁ ^ 2) ≤ l₁ ^ 2 / (6 * μ * d ^ 2) - c / d := by
  rw [← sub_nonneg]
  have hid : l₁ ^ 2 / (6 * μ * d ^ 2) - c / d - -(3 * μ * c ^ 2) / (2 * l₁ ^ 2) =
      (l₁ ^ 2 - 3 * μ * c * d) ^ 2 / (6 * μ * d ^ 2 * l₁ ^ 2) := by
    field_simp [hl₁.ne', hμ.ne', hd.ne']; ring
  rw [hid]; positivity

private lemma pair_two_body_quad_lower_bound {lam m₁ m₂ d : ℝ} (hlam : 0 < lam) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hd : 0 < d) :
    -(m₁ * m₂) ^ 3 / (2 * lam ^ 2 * (m₁ + m₂)) ≤
      lam ^ 2 / (2 * (m₁ * m₂ / (m₁ + m₂)) * d ^ 2) - m₁ * m₂ / d := by
  rw [← sub_nonneg]
  have hid : lam ^ 2 / (2 * (m₁ * m₂ / (m₁ + m₂)) * d ^ 2) - m₁ * m₂ / d -
      -(m₁ * m₂) ^ 3 / (2 * lam ^ 2 * (m₁ + m₂)) =
      (lam ^ 2 * (m₁ + m₂) - (m₁ * m₂) ^ 2 * d) ^ 2 /
        (2 * m₁ * m₂ * (m₁ + m₂) * d ^ 2 * lam ^ 2) := by
    field_simp [hlam.ne', hm₁.ne', hm₂.ne', (add_pos hm₁ hm₂).ne', hd.ne']; ring
  rw [hid]; positivity

/-- For any positive masses, rank-4 bivector `L` with ordered skew eigenvalues `0 < l₁ ≤ l₂`,
distinct triple `(i, j, k)`, and state `s : AngularMomentumSubmanifold m L`, the `(i, j)` Jacobi
variables satisfy the lower bounds `l₁ ≤ ‖q_{ij}‖ * ‖p_{ij}‖`,
`l₁^2 / (2 μ_{ij} d_{ij}^2) ≤ T(s)`, and the quadratic one-third-kinetic pair bound. -/
theorem stateEnergy_pair_lower_bound {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L)
    {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hle : l₁ ≤ l₂) (heig : HasSkewEigenvalues L l₁ l₂)
    {i j k : Fin 3} (ht : IsDistinctTriple i j k) (s : AngularMomentumSubmanifold m L) :
    l₁ ≤ ‖jacobiRelPos s.1.1.1.1 i j‖ * ‖jacobiRelMom m s.1.1.1.2 i j‖ ∧
      l₁ ^ 2 / (2 * jacobiPairReducedMass m i j * ‖s.1.1.1.1 i - s.1.1.1.1 j‖ ^ 2) ≤
        (1 / 2 : ℝ) * massNormSq m s.1.1.1.2 ∧
      -(3 * jacobiPairReducedMass m i j * (m i * m j) ^ 2) / (2 * l₁ ^ 2) ≤
        l₁ ^ 2 / (6 * jacobiPairReducedMass m i j * ‖s.1.1.1.1 i - s.1.1.1.1 j‖ ^ 2) -
          m i * m j / ‖s.1.1.1.1 i - s.1.1.1.1 j‖ := by
  let q := s.1.1.1.1; let v := s.1.1.1.2
  have hcom := mem_centerOfMassSpace_iff.mp s.1.1.2
  have hd_pos : 0 < ‖q i - q j‖ :=
    (mem_phaseSpace_iff.mp s.1.2).norm_sub_pos (isDistinctTriple_iff.mp ht).1
  have hμ_pos := jacobiPairReducedMass_pos hm i j
  have hν_pos := jacobiThirdReducedMass_pos hm i j k
  have hLdecomp : L = wedgeCLM (jacobiRelPos q i j) (jacobiRelMom m v i j) +
      wedgeCLM (jacobiThirdPos m q i j k) (jacobiThirdMom m v i j k) :=
    s.2.symm.trans (threeBodyAngularMomentum_eq_jacobi hm ht hcom.1 hcom.2)
  have hprod : l₁ ≤ ‖jacobiRelPos q i j‖ * ‖jacobiRelMom m v i j‖ :=
    (lemma_below hL hLdecomp hl₁ hle heig).trans (norm_wedgeCLM_le _ _)
  have hsq : l₁ ^ 2 / ‖q i - q j‖ ^ 2 ≤ ‖jacobiRelMom m v i j‖ ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (div_nonneg hl₁.le hd_pos.le) ((div_le_iff₀' hd_pos).mpr
      (by simpa [jacobiRelPos_def, norm_sub_rev] using hprod)) 2
  have hT_jac := kineticEnergy_eq_jacobi hm ht hcom.2
  have hthird_nn : 0 ≤ ‖jacobiThirdMom m v i j k‖ ^ 2 / (2 * jacobiThirdReducedMass m i j k) := by
    positivity
  have hT_ge : l₁ ^ 2 / (2 * jacobiPairReducedMass m i j * ‖q i - q j‖ ^ 2) ≤
      (1 / 2 : ℝ) * massNormSq m v := by
    have hstep : l₁ ^ 2 / (2 * jacobiPairReducedMass m i j * ‖q i - q j‖ ^ 2) ≤
        ‖jacobiRelMom m v i j‖ ^ 2 / (2 * jacobiPairReducedMass m i j) := by
      rw [show l₁ ^ 2 / (2 * jacobiPairReducedMass m i j * ‖q i - q j‖ ^ 2) =
          (l₁ ^ 2 / ‖q i - q j‖ ^ 2) / (2 * jacobiPairReducedMass m i j) by ring]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    linarith [hT_jac]
  exact ⟨hprod, hT_ge, pair_one_third_quad_lower_bound hl₁ hμ_pos hd_pos⟩

private lemma pair_one_third_energy_ge {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L)
    {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hle : l₁ ≤ l₂) (heig : HasSkewEigenvalues L l₁ l₂)
    {i j k : Fin 3} (ht : IsDistinctTriple i j k) (s : AngularMomentumSubmanifold m L) :
    -(3 * jacobiPairReducedMass m i j * (m i * m j) ^ 2 / (2 * l₁ ^ 2)) ≤
      (1 / 3 : ℝ) * ((1 / 2 : ℝ) * massNormSq m s.1.1.1.2) -
        m i * m j / ‖s.1.1.1.1 i - s.1.1.1.1 j‖ := by
  obtain ⟨_, hT_ge, hquad⟩ := stateEnergy_pair_lower_bound hm hL hl₁ hle heig ht s
  have h13 : l₁ ^ 2 / (6 * jacobiPairReducedMass m i j * ‖s.1.1.1.1 i - s.1.1.1.1 j‖ ^ 2) ≤
      (1 / 3 : ℝ) * ((1 / 2 : ℝ) * massNormSq m s.1.1.1.2) := by
    rw [show l₁ ^ 2 / (6 * jacobiPairReducedMass m i j * ‖s.1.1.1.1 i - s.1.1.1.1 j‖ ^ 2) =
        (1 / 3 : ℝ) *
          (l₁ ^ 2 / (2 * jacobiPairReducedMass m i j * ‖s.1.1.1.1 i - s.1.1.1.1 j‖ ^ 2)) by ring]
    exact mul_le_mul_of_nonneg_left hT_ge (by positivity)
  rw [neg_div] at hquad; linarith

private lemma stateEnergy_eq_three_pairs {m : Fin 3 → ℝ} {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))}
    {i j k : Fin 3} (ht : IsDistinctTriple i j k) (s : AngularMomentumSubmanifold m L) :
    stateEnergy m s =
      ((1 / 3 : ℝ) * ((1 / 2 : ℝ) * massNormSq m s.1.1.1.2) -
          m i * m j / ‖s.1.1.1.1 i - s.1.1.1.1 j‖) +
        ((1 / 3 : ℝ) * ((1 / 2 : ℝ) * massNormSq m s.1.1.1.2) -
          m i * m k / ‖s.1.1.1.1 i - s.1.1.1.1 k‖) +
        ((1 / 3 : ℝ) * ((1 / 2 : ℝ) * massNormSq m s.1.1.1.2) -
          m j * m k / ‖s.1.1.1.1 j - s.1.1.1.1 k‖) := by
  rw [stateEnergy_def, newtonianEnergy_def, newtonianPotential_three_body m ht]; ring

private lemma triple_012 : IsDistinctTriple 0 1 2 := by rw [isDistinctTriple_iff]; decide

/-- **Proposition `pro:bounded`** (`CritPtsInfty4D_corrAA.tex:75-77`): for positive masses `m`
and any rank-4 angular-momentum bivector `L`, the mechanical energy `stateEnergy m` is bounded
below on `AngularMomentumSubmanifold m L`. -/
theorem proposition_bounded {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) :
    BddBelow (Set.range fun s : AngularMomentumSubmanifold m L ↦ stateEnergy m s) := by
  obtain ⟨_, l₁, l₂, hl₁, hle, _, heig⟩ := exists_orthonormalBasis_skewNormalForm hL
  let b (a b : Fin 3) : ℝ := -(3 * jacobiPairReducedMass m a b * (m a * m b) ^ 2 / (2 * l₁ ^ 2))
  refine ⟨b 0 1 + b 0 2 + b 1 2, ?_⟩
  rintro _ ⟨s, rfl⟩
  have h01 := pair_one_third_energy_ge hm hL hl₁ hle heig triple_012 s
  have h02 := pair_one_third_energy_ge hm hL hl₁ hle heig
    (by rw [isDistinctTriple_iff]; decide : IsDistinctTriple 0 2 1) s
  have h12 := pair_one_third_energy_ge hm hL hl₁ hle heig
    (by rw [isDistinctTriple_iff]; decide : IsDistinctTriple 1 2 0) s
  dsimp only; rw [stateEnergy_eq_three_pairs triple_012 s]
  exact add_le_add (add_le_add h01 h02) h12

/-- For every state `s : AngularMomentumSubmanifold m L`, `energyInfimum m L ≤ stateEnergy m s`.
-/
theorem energyInfimum_le {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L)
    (s : AngularMomentumSubmanifold m L) : energyInfimum m L ≤ stateEnergy m s := by
  rw [energyInfimum_def]; exact csInf_le (proposition_bounded hm hL) ⟨s, rfl⟩

/-- The energy infimum `energyInfimum m L` is strictly negative for positive masses `m` and rank-4
angular momentum `L`. -/
theorem energyInfimum_lt_zero {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) :
    energyInfimum m L < 0 := by
  obtain ⟨s, hs⟩ := exists_state_lt_zero hm hL; exact (energyInfimum_le hm hL s).trans_lt hs

/-! ### 2. Sublevel Distance and Kinetic-Energy Bounds -/

private lemma mass_le_totalMass {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a) (a : Fin 3) :
    m a ≤ totalMass m := by
  rw [totalMass_def]; exact Finset.single_le_sum (fun x _ ↦ (hm x).le) (Finset.mem_univ a)

private lemma jacobiPairReducedMass_le_totalMass {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    (i j : Fin 3) : jacobiPairReducedMass m i j ≤ totalMass m := by
  rw [jacobiPairReducedMass_def, mul_div_assoc]
  have hfrac : m j / (m i + m j) ≤ 1 :=
    (div_le_one (add_pos (hm i) (hm j))).mpr (by linarith [hm i])
  exact (mul_le_of_le_one_right (hm i).le hfrac).trans (mass_le_totalMass hm i)

/-- On every energy sublevel `{s | stateEnergy m s ≤ E}`, all pairwise inter-body distances
`‖q_i - q_j‖` (`i ≠ j`) are uniformly bounded away from zero. -/
theorem sublevel_dist_lower_bound {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) (E : ℝ) :
    ∃ δ > 0, ∀ s : AngularMomentumSubmanifold m L, stateEnergy m s ≤ E →
      ∀ i j : Fin 3, i ≠ j → δ ≤ ‖s.1.1.1.1 i - s.1.1.1.1 j‖ := by
  obtain ⟨_, l₁, l₂, hl₁, hle, _, heig⟩ := exists_orthonormalBasis_skewNormalForm hL
  have hM : 0 < totalMass m := totalMass_pos (by decide) hm
  let B (a b : Fin 3) : ℝ := 3 * jacobiPairReducedMass m a b * (m a * m b) ^ 2 / (2 * l₁ ^ 2)
  have hB_nn (a b : Fin 3) : 0 ≤ B a b := by
    have := jacobiPairReducedMass_pos hm a b; positivity
  let C_E : ℝ := max 1 (E + ∑ a : Fin 3, ∑ b : Fin 3, B a b)
  have hCE_pos : 0 < C_E := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := min 1 (l₁ ^ 2 / (6 * totalMass m * (C_E + totalMass m ^ 2)))
  refine ⟨δ, lt_min zero_lt_one (by positivity), fun s hsE i j hij ↦ ?_⟩
  obtain ⟨k, ht⟩ := exists_third_of_ne hij
  have hd_pos := (mem_phaseSpace_iff.mp s.1.2).norm_sub_pos hij
  have hμ_pos := jacobiPairReducedMass_pos hm i j
  have hμ_le := jacobiPairReducedMass_le_totalMass hm i j
  obtain ⟨_, hT_ge, _⟩ := stateEnergy_pair_lower_bound hm hL hl₁ hle heig ht s
  have hik_ge := pair_one_third_energy_ge hm hL hl₁ hle heig
    (by rw [isDistinctTriple_iff] at ht ⊢; exact ⟨ht.2.1, hij, ht.2.2.symm⟩) s
  have hjk_ge := pair_one_third_energy_ge hm hL hl₁ hle heig
    (by rw [isDistinctTriple_iff] at ht ⊢; exact ⟨ht.2.2, hij.symm, ht.2.1.symm⟩) s
  have hB_le : B i k + B j k ≤ ∑ a : Fin 3, ∑ b : Fin 3, B a b := by
    have h1 := Finset.single_le_sum (fun b _ ↦ hB_nn i b) (Finset.mem_univ k)
    have h2 := Finset.single_le_sum (fun b _ ↦ hB_nn j b) (Finset.mem_univ k)
    have h3 : (∑ b : Fin 3, B i b) + ∑ b : Fin 3, B j b ≤ ∑ a : Fin 3, ∑ b : Fin 3, B a b := by
      rw [← Finset.add_sum_erase Finset.univ (fun a ↦ ∑ b : Fin 3, B a b) (Finset.mem_univ i)]
      exact add_le_add le_rfl (Finset.single_le_sum (fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ hB_nn a b)
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩))
    linarith
  have hpair_le :
      l₁ ^ 2 / (6 * jacobiPairReducedMass m i j * ‖s.1.1.1.1 i - s.1.1.1.1 j‖ ^ 2) -
        m i * m j / ‖s.1.1.1.1 i - s.1.1.1.1 j‖ ≤ C_E := by
    have h13 : l₁ ^ 2 / (6 * jacobiPairReducedMass m i j * ‖s.1.1.1.1 i - s.1.1.1.1 j‖ ^ 2) ≤
        (1 / 3 : ℝ) * ((1 / 2 : ℝ) * massNormSq m s.1.1.1.2) := by
      rw [show l₁ ^ 2 / (6 * jacobiPairReducedMass m i j * ‖s.1.1.1.1 i - s.1.1.1.1 j‖ ^ 2) =
          (1 / 3 : ℝ) * (l₁ ^ 2 /
            (2 * jacobiPairReducedMass m i j * ‖s.1.1.1.1 i - s.1.1.1.1 j‖ ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_left hT_ge (by positivity)
    rw [stateEnergy_eq_three_pairs ht s] at hsE
    have hCE_ge : E + B i k + B j k ≤ C_E :=
      (by linarith : E + B i k + B j k ≤ E + ∑ a : Fin 3, ∑ b : Fin 3, B a b).trans
        (le_max_right _ _)
    dsimp only [B] at hik_ge hjk_ge hCE_ge; linarith
  by_contra hlt; push Not at hlt
  let d := ‖s.1.1.1.1 i - s.1.1.1.1 j‖
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hpair_le' : l₁ ^ 2 / (6 * jacobiPairReducedMass m i j * d ^ 2) - m i * m j / d ≤ C_E :=
    hpair_le
  have hmul : l₁ ^ 2 / (6 * jacobiPairReducedMass m i j) ≤ C_E * d ^ 2 + m i * m j * d := by
    have hmul' := mul_le_mul_of_nonneg_right hpair_le' (sq_nonneg d)
    have hlhs : (l₁ ^ 2 / (6 * jacobiPairReducedMass m i j * d ^ 2) - m i * m j / d) * d ^ 2 =
        l₁ ^ 2 / (6 * jacobiPairReducedMass m i j) - m i * m j * d := by
      field_simp [hμ_pos.ne', hd_ne]
    linarith
  have hd_sq_le : d ^ 2 ≤ d := by nlinarith [hd_pos, hlt.le.trans (min_le_left _ _)]
  have hm_ij_le : m i * m j ≤ totalMass m ^ 2 := by
    simpa [sq] using mul_le_mul (mass_le_totalMass hm i) (mass_le_totalMass hm j) (hm j).le hM.le
  have hbound : C_E * d ^ 2 + m i * m j * d < l₁ ^ 2 / (6 * totalMass m) :=
    calc C_E * d ^ 2 + m i * m j * d
        ≤ C_E * d + totalMass m ^ 2 * d := add_le_add
          (mul_le_mul_of_nonneg_left hd_sq_le hCE_pos.le)
          (mul_le_mul_of_nonneg_right hm_ij_le hd_pos.le)
      _ = (C_E + totalMass m ^ 2) * d := by ring
      _ < (C_E + totalMass m ^ 2) * δ := mul_lt_mul_of_pos_left hlt (by positivity)
      _ ≤ (C_E + totalMass m ^ 2) * (l₁ ^ 2 / (6 * totalMass m * (C_E + totalMass m ^ 2))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = l₁ ^ 2 / (6 * totalMass m) := by
          field_simp [hM.ne', (show C_E + totalMass m ^ 2 ≠ 0 by positivity)]
  have hdiv_le : l₁ ^ 2 / (6 * totalMass m) ≤ l₁ ^ 2 / (6 * jacobiPairReducedMass m i j) :=
    div_le_div_of_nonneg_left (sq_nonneg l₁) (by positivity) (by linarith)
  linarith

/-- On every energy sublevel `{s | stateEnergy m s ≤ E}`, the kinetic energy
`(1 / 2) * massNormSq m v` is uniformly bounded above. -/
theorem sublevel_kinetic_bdd {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) (E : ℝ) :
    ∃ C_T : ℝ, ∀ s : AngularMomentumSubmanifold m L, stateEnergy m s ≤ E →
      (1 / 2 : ℝ) * massNormSq m s.1.1.1.2 ≤ C_T := by
  obtain ⟨δ, hδ_pos, hδ⟩ := sublevel_dist_lower_bound hm hL E
  refine ⟨E + (m 0 * m 1 + m 0 * m 2 + m 1 * m 2) / δ, fun s hsE ↦ ?_⟩
  have h01 := div_le_div_of_nonneg_left (mul_pos (hm 0) (hm 1)).le hδ_pos
    (hδ s hsE 0 1 (by decide))
  have h02 := div_le_div_of_nonneg_left (mul_pos (hm 0) (hm 2)).le hδ_pos
    (hδ s hsE 0 2 (by decide))
  have h12 := div_le_div_of_nonneg_left (mul_pos (hm 1) (hm 2)).le hδ_pos
    (hδ s hsE 1 2 (by decide))
  have hV : newtonianPotential m s.1.1.1.1 ≤ (m 0 * m 1 + m 0 * m 2 + m 1 * m 2) / δ := by
    rw [newtonianPotential_three_body m triple_012]
    linarith [show (m 0 * m 1 + m 0 * m 2 + m 1 * m 2) / δ =
        m 0 * m 1 / δ + m 0 * m 2 / δ + m 1 * m 2 / δ by ring]
  rw [stateEnergy_def, newtonianEnergy_def] at hsE; linarith

/-! ### 3. Scaling Velocity Bound and Subsequence Extraction Helpers -/

/-- Scaling `(q, v) ↦ (2q, v/2)` preserves `AngularMomentumSubmanifold m L` and yields
`(1 / 2) * massNormSq m v ≤ 2 * stateEnergy m s - 4 * energyInfimum m L`. -/
theorem kineticEnergy_le_of_scaling {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L)
    (s : AngularMomentumSubmanifold m L) :
    (1 / 2 : ℝ) * massNormSq m s.1.1.1.2 ≤ 2 * stateEnergy m s - 4 * energyInfimum m L := by
  let q := s.1.1.1.1; let v := s.1.1.1.2
  have hcom := mem_centerOfMassSpace_iff.mp s.1.1.2
  have hcf := mem_phaseSpace_iff.mp s.1.2
  let s' : AngularMomentumSubmanifold m L :=
    ⟨⟨⟨((2 : ℝ) • q, (2 : ℝ)⁻¹ • v), mem_centerOfMassSpace_iff.mpr
      ⟨by simp [q, hcom.1], by simp [v, hcom.2]⟩⟩,
      mem_phaseSpace_iff.mpr (hcf.smul two_ne_zero)⟩,
      by rw [threeBodyAngularMomentum_smul_inv two_ne_zero, s.2]⟩
  have hinf := energyInfimum_le hm hL s'
  have hE' : stateEnergy m s' =
      (1 / 2 : ℝ) * stateEnergy m s - (1 / 4 : ℝ) * ((1 / 2 : ℝ) * massNormSq m v) := by
    rw [stateEnergy_def, newtonianEnergy_def, stateEnergy_def, newtonianEnergy_def]
    change (1 / 2 : ℝ) * massNormSq m ((2 : ℝ)⁻¹ • v) - newtonianPotential m ((2 : ℝ) • q) = _
    rw [massNormSq_smul, newtonianPotential_smul zero_lt_two]; ring
  linarith

private lemma exists_strictMono_norm_tendsto_atTop {E : Type*} [NormedAddCommGroup E]
    {q : ℕ → E} (hunbdd : ¬ Bornology.IsBounded (Set.range q)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ ‖q (φ n)‖) atTop atTop := by
  have hstep : ∀ (N : ℕ) (R : ℝ), ∃ n : ℕ, N ≤ n ∧ R < ‖q n‖ := by
    intro N R; by_contra hno; push Not at hno
    refine hunbdd (isBounded_iff_forall_norm_le.mpr
      ⟨max (∑ k ∈ Finset.range N, ‖q k‖) R, ?_⟩)
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < N
    · exact (Finset.single_le_sum (fun k _ ↦ norm_nonneg (q k))
        (Finset.mem_range.mpr hn)).trans (le_max_left _ _)
    · exact (hno n (not_lt.mp hn)).trans (le_max_right _ _)
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0)) fun n prev ↦
    Classical.choose (hstep (prev + 1) ((n : ℝ) + 1))
  have hφ_succ (n : ℕ) : φ n < φ (n + 1) := by
    have hge := (Classical.choose_spec (hstep (φ n + 1) ((n : ℝ) + 1))).1
    change φ n < Classical.choose (hstep (φ n + 1) ((n : ℝ) + 1)); omega
  have hφ_norm (n : ℕ) : (n : ℝ) ≤ ‖q (φ n)‖ := by
    cases n with
    | zero => simp
    | succ k =>
      push_cast
      exact (Classical.choose_spec (hstep (φ k + 1) ((k : ℝ) + 1))).2.le
  exact ⟨φ, strictMono_nat_of_lt_succ hφ_succ,
    tendsto_atTop_mono hφ_norm tendsto_natCast_atTop_atTop⟩

private lemma exists_subseq_of_eventually_exists_pair
    {P : ℕ → {p : Fin 3 × Fin 3 // p.1 < p.2} → Prop} {N₀ : ℕ} (hP : ∀ n ≥ N₀, ∃ p, P n p) :
    ∃ (p₀ : {p : Fin 3 × Fin 3 // p.1 < p.2}) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, P (φ n) p₀ := by
  classical
  let g (n : ℕ) : {p : Fin 3 × Fin 3 // p.1 < p.2} :=
    if h : ∃ p, P n p then Classical.choose h else ⟨(0, 1), by decide⟩
  obtain ⟨p₀, hp₀_inf⟩ := Finite.exists_infinite_fiber g
  have hp₀_set : (g ⁻¹' {p₀}).Infinite := Set.infinite_coe_iff.mp hp₀_inf
  have hstep (N : ℕ) : ∃ n : ℕ, max N N₀ ≤ n ∧ P n p₀ := by
    obtain ⟨n, hn_mem, hgt⟩ := hp₀_set.exists_gt (max N N₀)
    have hgn : g n = p₀ := hn_mem; dsimp only [g] at hgn; split_ifs at hgn with h'
    · exact ⟨n, hgt.le, hgn ▸ Classical.choose_spec h'⟩
    · exact absurd (hP n ((le_max_right N N₀).trans hgt.le)) h'
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0))
    fun _ prev ↦ Classical.choose (hstep (prev + 1))
  refine ⟨p₀, φ, strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ ?_⟩
  · change φ n < Classical.choose (hstep (φ n + 1))
    exact (le_max_left _ N₀).trans (Classical.choose_spec (hstep (φ n + 1))).1
  · cases n with
    | zero => exact (Classical.choose_spec (hstep 0)).2
    | succ k => exact (Classical.choose_spec (hstep (φ k + 1))).2

private lemma totalMass_eq_add_distinct (m : Fin 3 → ℝ) {i j k : Fin 3}
    (ht : IsDistinctTriple i j k) : totalMass m = m i + m j + m k := by
  rw [totalMass_def]; rcases isDistinctTriple_iff.mp ht with ⟨hij, hik, hjk⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> ring

private lemma sum_distinct_smul_eq_zero {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a) {i j k : Fin 3}
    (ht : IsDistinctTriple i j k) {q : Fin 3 → EuclideanSpace ℝ (Fin 4)}
    (hq : barycenter m q = 0) : m i • q i + m j • q j + m k • q k = 0 := by
  rw [← show ∑ a : Fin 3, m a • q a = m i • q i + m j • q j + m k • q k by
    rcases isDistinctTriple_iff.mp ht with ⟨hij, hik, hjk⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> abel]
  exact (barycenter_eq_zero_iff (totalMass_pos (by decide) hm).ne').mp hq

private lemma thirdPos_sub_pos_fst {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a) {i j k : Fin 3}
    (ht : IsDistinctTriple i j k) {q : Fin 3 → EuclideanSpace ℝ (Fin 4)}
    (hq : barycenter m q = 0) :
    q k - q i = jacobiThirdPos m q i j k + (m j / (m i + m j)) • jacobiRelPos q i j := by
  have hij_m : m i + m j ≠ 0 := (add_pos (hm i) (hm j)).ne'
  have hsum := sum_distinct_smul_eq_zero hm ht hq
  rw [jacobiThirdPos_def, jacobiRelPos_def]; ext c
  have hc : m i * q i c + m j * q j c + m k * q k c = 0 := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x c) hsum
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hij_m]; ring

private lemma thirdPos_sub_pos_snd {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a) (i j k : Fin 3)
    (q : Fin 3 → EuclideanSpace ℝ (Fin 4)) :
    q k - q j = jacobiThirdPos m q i j k - (m i / (m i + m j)) • jacobiRelPos q i j := by
  rw [jacobiThirdPos_def, jacobiRelPos_def]; ext c
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [(add_pos (hm i) (hm j)).ne']; ring

private lemma pos_bound_of_thirdPos_relPos {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a) {i j k : Fin 3}
    (ht : IsDistinctTriple i j k) {q : Fin 3 → EuclideanSpace ℝ (Fin 4)}
    (hq : barycenter m q = 0) :
    ‖q‖ ≤ ‖jacobiThirdPos m q i j k‖ + ‖jacobiRelPos q i j‖ := by
  have hM := totalMass_pos (by decide) hm; have hij_m := add_pos (hm i) (hm j)
  have hsum := sum_distinct_smul_eq_zero hm ht hq
  have hq_k : q k = ((m i + m j) / totalMass m) • jacobiThirdPos m q i j k := by
    rw [jacobiThirdPos_def, totalMass_eq_add_distinct m ht]; ext c
    have hc : m i * q i c + m j * q j c + m k * q k c = 0 := by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x c) hsum
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hij_m.ne', (add_pos hij_m (hm k)).ne']; linear_combination hc
  have hq_i : q i = -(m k / totalMass m) • jacobiThirdPos m q i j k -
      (m j / (m i + m j)) • jacobiRelPos q i j := by
    rw [show q i = q k - (q k - q i) by abel, thirdPos_sub_pos_fst hm ht hq, hq_k,
      totalMass_eq_add_distinct m ht]
    ext c; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hij_m.ne', (add_pos hij_m (hm k)).ne']; ring
  have hq_j : q j = -(m k / totalMass m) • jacobiThirdPos m q i j k +
      (m i / (m i + m j)) • jacobiRelPos q i j := by
    rw [show q j = q k - (q k - q j) by abel, thirdPos_sub_pos_snd hm i j k q, hq_k,
      totalMass_eq_add_distinct m ht]
    ext c; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hij_m.ne', (add_pos hij_m (hm k)).ne']; ring
  have hc_k : (m i + m j) / totalMass m ≤ 1 := by
    rw [totalMass_eq_add_distinct m ht, div_le_one (add_pos hij_m (hm k))]; linarith [hm k]
  have hc_mk : m k / totalMass m ≤ 1 := by
    rw [totalMass_eq_add_distinct m ht, div_le_one (add_pos hij_m (hm k))]; linarith [hij_m]
  have hc_mj : m j / (m i + m j) ≤ 1 := (div_le_one hij_m).mpr (by linarith [hm i])
  have hc_mi : m i / (m i + m j) ≤ 1 := (div_le_one hij_m).mpr (by linarith [hm j])
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a ↦ ?_
  rcases eq_of_isDistinctTriple ht a with rfl | rfl | rfl
  · rw [hq_i, sub_eq_add_neg]; refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (div_pos (hm k) hM).le,
      Real.norm_of_nonneg (div_pos (hm j) hij_m).le]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hc_mk)
      (mul_le_of_le_one_left (norm_nonneg _) hc_mj)
  · rw [hq_j]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (div_pos (hm k) hM).le,
      Real.norm_of_nonneg (div_pos (hm i) hij_m).le]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hc_mk)
      (mul_le_of_le_one_left (norm_nonneg _) hc_mi)
  · rw [hq_k, norm_smul, Real.norm_of_nonneg (div_pos hij_m hM).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc_k).trans
      (le_add_of_nonneg_right (norm_nonneg _))

/-! ### 4. Gram-Schmidt Circular Binary and `pro:inf` -/

private lemma gram_schmidt_wedge_aux {a b u₁ b' u₂ : EuclideanSpace ℝ (Fin 4)}
    (ha_pos : 0 < ‖a‖) (hu₁ : ‖u₁‖ = 1) (hu₁b' : ⟪u₁, b'⟫ = 0)
    (hwedge_b' : wedgeCLM u₁ b' = ‖a‖⁻¹ • wedgeCLM a b)
    (hb'_pos : 0 < ‖b'‖) (hu₂_eq : u₂ = ‖b'‖⁻¹ • b') (hu₂ : ‖u₂‖ = 1) :
    ⟪u₁, u₂⟫ = 0 ∧ ‖wedgeCLM a b‖ • wedgeCLM u₁ u₂ = wedgeCLM a b := by
  have hu₁₂ : ⟪u₁, u₂⟫ = 0 := by rw [hu₂_eq, real_inner_smul_right, hu₁b', mul_zero]
  have hwedge_u : wedgeCLM u₁ u₂ = (‖a‖⁻¹ * ‖b'‖⁻¹) • wedgeCLM a b := by
    rw [hu₂_eq, wedgeCLM_smul_right, hwedge_b', smul_smul, mul_comm]
  have hnorm_u : ‖wedgeCLM u₁ u₂‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [norm_wedgeCLM_sq, hu₁, hu₂, hu₁₂]; ring)
  have hc_pos : 0 < ‖a‖⁻¹ * ‖b'‖⁻¹ := mul_pos (inv_pos.mpr ha_pos) (inv_pos.mpr hb'_pos)
  have hnorm_eq : (‖a‖⁻¹ * ‖b'‖⁻¹) * ‖wedgeCLM a b‖ = 1 := by
    have hn := congrArg norm hwedge_u
    rw [hnorm_u, norm_smul, Real.norm_of_nonneg hc_pos.le] at hn; exact hn.symm
  refine ⟨hu₁₂, ?_⟩
  rw [hwedge_u, smul_smul, mul_comm ‖wedgeCLM a b‖ _, hnorm_eq, one_smul]

private lemma gram_schmidt_wedge {a b : EuclideanSpace ℝ (Fin 4)} (hab : wedgeCLM a b ≠ 0) :
    ∃ u₁ u₂ : EuclideanSpace ℝ (Fin 4),
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ⟪u₁, u₂⟫ = 0 ∧ ‖wedgeCLM a b‖ • wedgeCLM u₁ u₂ = wedgeCLM a b := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr fun ha0 ↦ hab (by rw [ha0, wedgeCLM_zero_left])
  let u₁ : EuclideanSpace ℝ (Fin 4) := ‖a‖⁻¹ • a
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp only [u₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
      inv_mul_cancel₀ ha_pos.ne']
  let b' : EuclideanSpace ℝ (Fin 4) := b - ⟪b, u₁⟫ • u₁
  have hu₁b' : ⟪u₁, b'⟫ = 0 := by
    dsimp only [b']; rw [real_inner_comm, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one, sub_self]
  have hwedge_b' : wedgeCLM u₁ b' = ‖a‖⁻¹ • wedgeCLM a b := by
    dsimp only [b']
    rw [wedgeCLM_sub_right, wedgeCLM_smul_right, wedgeCLM_self, smul_zero, sub_zero,
      show u₁ = ‖a‖⁻¹ • a from rfl, wedgeCLM_smul_left]
  have hb'_pos : 0 < ‖b'‖ := norm_pos_iff.mpr fun hb0 ↦
    (by rw [hwedge_b']; exact smul_ne_zero (inv_ne_zero ha_pos.ne') hab :
      wedgeCLM u₁ b' ≠ 0) (by rw [hb0, map_zero])
  let u₂ : EuclideanSpace ℝ (Fin 4) := ‖b'‖⁻¹ • b'
  have hu₂ : ‖u₂‖ = 1 := by
    dsimp only [u₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb'_pos.le),
      inv_mul_cancel₀ hb'_pos.ne']
  obtain ⟨hu₁₂, hw⟩ := gram_schmidt_wedge_aux ha_pos hu₁ hu₁b' hwedge_b' hb'_pos rfl hu₂
  exact ⟨u₁, u₂, hu₁, hu₂, hu₁₂, hw⟩

private lemma asymptotic_seq_from_pair_outer {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L)
    {i j k : Fin 3} (ht : IsDistinctTriple i j k)
    (q₀ p₀ Q₀ P₀ : EuclideanSpace ℝ (Fin 4))
    (hq₀_ne : q₀ ≠ 0) (hQ₀_ne : Q₀ ≠ 0) (hL_eq : wedgeCLM q₀ p₀ + wedgeCLM Q₀ P₀ = L) :
    energyInfimum m L ≤
      ‖p₀‖ ^ 2 / (2 * jacobiPairReducedMass m i j) - m i * m j / ‖q₀‖ := by
  have hμ := jacobiPairReducedMass_pos hm i j; have hν := jacobiThirdReducedMass_pos hm i j k
  have hij_m := add_pos (hm i) (hm j)
  have hr : 0 < ‖q₀‖ := norm_pos_iff.mpr hq₀_ne
  have hQ₀_pos : 0 < ‖Q₀‖ := norm_pos_iff.mpr hQ₀_ne
  let R₀ : ℝ := (‖q₀‖ + 1) / ‖Q₀‖ + 1
  have hR₀_pos : 0 < R₀ := by positivity
  let R : ℕ → ℝ := fun n ↦ R₀ + (n : ℝ)
  have hstate (n : ℕ) : ∃ s_n : AngularMomentumSubmanifold m L,
      R n * ‖Q₀‖ - ‖q₀‖ ≤ ‖s_n.1.1.1.1 i - s_n.1.1.1.1 k‖ ∧
      R n * ‖Q₀‖ - ‖q₀‖ ≤ ‖s_n.1.1.1.1 j - s_n.1.1.1.1 k‖ ∧
      stateEnergy m s_n =
        (‖p₀‖ ^ 2 / (2 * jacobiPairReducedMass m i j) - m i * m j / ‖q₀‖) +
          (R n)⁻¹ ^ 2 * ‖P₀‖ ^ 2 / (2 * jacobiThirdReducedMass m i j k) -
          m i * m k / ‖s_n.1.1.1.1 i - s_n.1.1.1.1 k‖ -
          m j * m k / ‖s_n.1.1.1.1 j - s_n.1.1.1.1 k‖ := by
    have hRn : 0 < R n := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
    let q := jacobiReconstructTriple m i j k q₀ (R n • Q₀)
    let v := jacobiReconstructTriple m i j k ((jacobiPairReducedMass m i j)⁻¹ • p₀)
      ((jacobiThirdReducedMass m i j k)⁻¹ • ((R n)⁻¹ • P₀))
    have hqb := barycenter_jacobiReconstructTriple hm ht q₀ (R n • Q₀)
    have hvb := barycenter_jacobiReconstructTriple hm ht ((jacobiPairReducedMass m i j)⁻¹ • p₀)
      ((jacobiThirdReducedMass m i j k)⁻¹ • ((R n)⁻¹ • P₀))
    have hqp := jacobiRelPos_jacobiReconstructTriple hm ht q₀ (R n • Q₀)
    have hQp := jacobiThirdPos_jacobiReconstructTriple hm ht q₀ (R n • Q₀)
    have hvp : jacobiRelMom m v i j = p₀ := by
      rw [jacobiRelMom_def, ← jacobiRelPos_def, jacobiRelPos_jacobiReconstructTriple hm ht,
        smul_inv_smul₀ hμ.ne']
    have hPp : jacobiThirdMom m v i j k = (R n)⁻¹ • P₀ := by
      rw [jacobiThirdMom_def, ← jacobiThirdPos_def, jacobiThirdPos_jacobiReconstructTriple hm ht,
        smul_inv_smul₀ hν.ne']
    have hJ : threeBodyAngularMomentum m q v = L := by
      rw [threeBodyAngularMomentum_eq_jacobi hm ht hqb hvb, hqp, hvp, hQp, hPp,
        wedgeCLM_smul_left, wedgeCLM_smul_right, smul_smul, mul_inv_cancel₀ hRn.ne', one_smul,
        hL_eq]
    have hd_ij : ‖q i - q j‖ = ‖q₀‖ := by rw [norm_sub_rev, ← jacobiRelPos_def, hqp]
    have hik : R n * ‖Q₀‖ - ‖q₀‖ ≤ ‖q i - q k‖ := by
      rw [norm_sub_rev, thirdPos_sub_pos_fst hm ht hqb, hQp, hqp]
      have h1 := norm_sub_norm_le (R n • Q₀) (-((m j / (m i + m j)) • q₀))
      rw [sub_neg_eq_add, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hRn.le,
        Real.norm_of_nonneg (div_pos (hm j) hij_m).le] at h1
      have h2 := mul_le_of_le_one_left hr.le ((div_le_one hij_m).mpr (by linarith [hm i] :
        m j ≤ m i + m j))
      linarith
    have hjk : R n * ‖Q₀‖ - ‖q₀‖ ≤ ‖q j - q k‖ := by
      rw [norm_sub_rev, thirdPos_sub_pos_snd hm i j k q, hQp, hqp]
      have h1 := norm_sub_norm_le (R n • Q₀) ((m i / (m i + m j)) • q₀)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hRn.le,
        Real.norm_of_nonneg (div_pos (hm i) hij_m).le] at h1
      have h2 := mul_le_of_le_one_left hr.le ((div_le_one hij_m).mpr (by linarith [hm j] :
        m i ≤ m i + m j))
      linarith
    have hR_big : 1 ≤ R n * ‖Q₀‖ - ‖q₀‖ := by
      have h1 : R₀ ≤ R n := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : (‖q₀‖ + 1) / ‖Q₀‖ < R₀ := by dsimp only [R₀]; linarith
      linarith [(div_lt_iff₀ hQ₀_pos).mp (h2.trans_le h1)]
    have hcf : IsCollisionFree q := isCollisionFree_iff.mpr fun x y hxy ↦ sub_ne_zero.mp <|
      norm_pos_iff.mp (by
        rcases eq_of_isDistinctTriple ht x with rfl | rfl | rfl <;>
          rcases eq_of_isDistinctTriple ht y with rfl | rfl | rfl <;>
          first | exact absurd rfl hxy | (rw [hd_ij]; exact hr) |
            (rw [norm_sub_rev, hd_ij]; exact hr) | linarith | (rw [norm_sub_rev]; linarith))
    let s_n : AngularMomentumSubmanifold m L :=
      ⟨⟨⟨(q, v), mem_centerOfMassSpace_iff.mpr ⟨hqb, hvb⟩⟩,
        mem_phaseSpace_iff.mpr hcf⟩, hJ⟩
    refine ⟨s_n, hik, hjk, ?_⟩
    rw [stateEnergy_def, newtonianEnergy_def]
    change (1 / 2 : ℝ) * massNormSq m v - newtonianPotential m q = _
    rw [kineticEnergy_eq_jacobi hm ht hvb, newtonianPotential_three_body m ht, hvp, hPp, hd_ij,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRn.le), mul_pow]; ring
  choose s_seq hik_ge hjk_ge hH_eq using hstate
  have hR_t : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_left hR₀_pos.le) tendsto_natCast_atTop_atTop
  have hRQ_t := (hR_t.atTop_mul_const hQ₀_pos).atTop_add (tendsto_const_nhds (x := -‖q₀‖))
  have hT_t : Tendsto (fun n ↦ (R n)⁻¹ ^ 2 * ‖P₀‖ ^ 2 / (2 * jacobiThirdReducedMass m i j k))
      atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero.comp hR_t).pow 2).mul_const (‖P₀‖ ^ 2)).div_const
      (2 * jacobiThirdReducedMass m i j k)
  have hH_t : Tendsto (fun n ↦ stateEnergy m (s_seq n)) atTop
      (𝓝 (‖p₀‖ ^ 2 / (2 * jacobiPairReducedMass m i j) - m i * m j / ‖q₀‖)) := by
    rw [show (fun n ↦ stateEnergy m (s_seq n)) = fun n ↦
        (‖p₀‖ ^ 2 / (2 * jacobiPairReducedMass m i j) - m i * m j / ‖q₀‖) +
          (R n)⁻¹ ^ 2 * ‖P₀‖ ^ 2 / (2 * jacobiThirdReducedMass m i j k) -
          m i * m k / ‖(s_seq n).1.1.1.1 i - (s_seq n).1.1.1.1 k‖ -
          m j * m k / ‖(s_seq n).1.1.1.1 j - (s_seq n).1.1.1.1 k‖ from funext hH_eq]
    simpa using (((tendsto_const_nhds.add hT_t).sub
      (tendsto_const_div_atTop_nhds_zero (tendsto_atTop_mono hik_ge hRQ_t))).sub
      (tendsto_const_div_atTop_nhds_zero (tendsto_atTop_mono hjk_ge hRQ_t)))
  exact ge_of_tendsto hH_t (Filter.Eventually.of_forall fun n ↦ energyInfimum_le hm hL (s_seq n))

private lemma upper_bound_from_decomp {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L)
    {i j k : Fin 3} (ht : IsDistinctTriple i j k)
    {a b A B : EuclideanSpace ℝ (Fin 4)} (hLab : L = wedgeCLM a b + wedgeCLM A B)
    (hab : wedgeCLM a b ≠ 0) :
    energyInfimum m L ≤ -(m i * m j) ^ 3 / (2 * ‖wedgeCLM a b‖ ^ 2 * (m i + m j)) := by
  obtain ⟨u₁, u₂, hu₁, hu₂, _, hwedge_ab⟩ := gram_schmidt_wedge hab
  have hℓ : 0 < ‖wedgeCLM a b‖ := norm_pos_iff.mpr hab
  have hμ := jacobiPairReducedMass_pos hm i j; have hij_m := add_pos (hm i) (hm j)
  let r : ℝ := ‖wedgeCLM a b‖ ^ 2 / (jacobiPairReducedMass m i j * m i * m j)
  have hr : 0 < r := div_pos (sq_pos_of_pos hℓ) (mul_pos (mul_pos hμ (hm i)) (hm j))
  have hq₀_ne : r • u₁ ≠ 0 := fun h0 ↦ hr.ne' (by
    have hn := congrArg norm h0
    rwa [norm_smul, Real.norm_of_nonneg hr.le, hu₁, mul_one, norm_zero] at hn)
  have hqp₀ : wedgeCLM (r • u₁) ((‖wedgeCLM a b‖ / r) • u₂) = wedgeCLM a b := by
    rw [wedgeCLM_smul_left, wedgeCLM_smul_right, smul_smul, mul_div_cancel₀ _ hr.ne']
    exact hwedge_ab
  have hE₀ : ‖(‖wedgeCLM a b‖ / r) • u₂‖ ^ 2 / (2 * jacobiPairReducedMass m i j) -
      m i * m j / ‖r • u₁‖ = -(m i * m j) ^ 3 / (2 * ‖wedgeCLM a b‖ ^ 2 * (m i + m j)) := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hℓ.le hr.le),
      Real.norm_of_nonneg hr.le, hu₁, hu₂, mul_one, mul_one]
    dsimp only [r]; rw [jacobiPairReducedMass_def]
    field_simp [hℓ.ne', (hm i).ne', (hm j).ne', hij_m.ne']; ring
  have hAB : ∃ Q₀ P₀ : EuclideanSpace ℝ (Fin 4), Q₀ ≠ 0 ∧ wedgeCLM Q₀ P₀ = wedgeCLM A B := by
    by_cases h0 : wedgeCLM A B = 0
    · refine ⟨EuclideanSpace.basisFun (Fin 4) ℝ 0, 0, norm_ne_zero_iff.mp
        (by rw [(EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.1 0]; norm_num),
        by rw [map_zero, h0]⟩
    · exact ⟨A, B, fun hA ↦ h0 (by rw [hA, wedgeCLM_zero_left]), rfl⟩
  obtain ⟨Q₀, P₀, hQ₀_ne, hQP₀⟩ := hAB
  exact (asymptotic_seq_from_pair_outer hm hL ht (r • u₁) ((‖wedgeCLM a b‖ / r) • u₂)
    Q₀ P₀ hq₀_ne hQ₀_ne ((congrArg₂ (· + ·) hqp₀ hQP₀).trans hLab.symm)).trans_eq hE₀

private lemma extract_pair_subseq {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L)
    {s : ℕ → AngularMomentumSubmanifold m L}
    (hunbdd : ¬ Bornology.IsBounded (Set.range (fun n ↦ (s n).1.1.1)))
    (htend : Tendsto (fun n ↦ stateEnergy m (s n)) atTop (𝓝 (energyInfimum m L))) :
    ∃ (i j k : Fin 3) (_ : i < j) (_ : IsDistinctTriple i j k)
      (φ : ℕ → ℕ) (_ : StrictMono φ) (C_d C_T : ℝ),
      0 < C_d ∧ 0 ≤ C_T ∧
      (∀ n, ‖(s (φ n)).1.1.1.1 i - (s (φ n)).1.1.1.1 j‖ ≤ C_d) ∧
      (∀ n, (1 / 2 : ℝ) * massNormSq m (s (φ n)).1.1.1.2 ≤ C_T) ∧
      Tendsto (fun n ↦ ‖jacobiThirdPos m (s (φ n)).1.1.1.1 i j k‖) atTop atTop := by
  have hH_bdd : ∃ E : ℝ, ∀ n, stateEnergy m (s n) ≤ E := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (((tendsto_order.mp htend).2 (energyInfimum m L + 1) (by linarith)).mono fun _ h ↦ h.le)
    refine ⟨max (energyInfimum m L + 1) (∑ k ∈ Finset.range N, |stateEnergy m (s k)|), fun n ↦ ?_⟩
    by_cases hn : n < N
    · exact (le_abs_self _).trans ((Finset.single_le_sum
        (fun k _ ↦ abs_nonneg (stateEnergy m (s k))) (Finset.mem_range.mpr hn)).trans
        (le_max_right _ _))
    · exact (hN n (not_lt.mp hn)).trans (le_max_left _ _)
  obtain ⟨E_max, hE_max⟩ := hH_bdd
  let C_T : ℝ := max 0 (2 * E_max - 4 * energyInfimum m L)
  have hT_bdd (n : ℕ) : (1 / 2 : ℝ) * massNormSq m (s n).1.1.1.2 ≤ C_T :=
    (kineticEnergy_le_of_scaling hm hL (s n)).trans
      ((by linarith [hE_max n] : 2 * stateEnergy m (s n) - 4 * energyInfimum m L ≤
        2 * E_max - 4 * energyInfimum m L).trans (le_max_right _ _))
  have hv_bdd : Bornology.IsBounded (Set.range (fun n ↦ (s n).1.1.1.2)) := by
    let m_min : ℝ := min (m 0) (min (m 1) (m 2))
    have hm_min : 0 < m_min := lt_min (hm 0) (lt_min (hm 1) (hm 2))
    have hm_le (a : Fin 3) : m_min ≤ m a := by
      fin_cases a <;> simp [m_min]
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (2 * C_T / m_min), ?_⟩
    rintro _ ⟨n, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a ↦ Real.le_sqrt_of_sq_le ?_
    have hsum : m a * ‖(s n).1.1.1.2 a‖ ^ 2 ≤ massNormSq m (s n).1.1.1.2 := by
      rw [massNormSq_eq_sum]; exact Finset.single_le_sum
        (fun x _ ↦ mul_nonneg (hm x).le (sq_nonneg ‖(s n).1.1.1.2 x‖)) (Finset.mem_univ a)
    have h1 := mul_le_mul_of_nonneg_right (hm_le a) (sq_nonneg ‖(s n).1.1.1.2 a‖)
    exact (le_div_iff₀' hm_min).mpr (h1.trans (hsum.trans (by linarith [hT_bdd n])))
  have hq_unbdd : ¬ Bornology.IsBounded (Set.range (fun n ↦ (s n).1.1.1.1)) := by
    intro hqb
    obtain ⟨B_q, hB_q⟩ := isBounded_iff_forall_norm_le.mp hqb
    obtain ⟨B_v, hB_v⟩ := isBounded_iff_forall_norm_le.mp hv_bdd
    refine hunbdd (isBounded_iff_forall_norm_le.mpr ⟨max B_q B_v, ?_⟩)
    rintro _ ⟨n, rfl⟩
    have hq1 : ‖(s n).1.1.1.1‖ ≤ B_q := hB_q _ ⟨n, rfl⟩
    have hv1 : ‖(s n).1.1.1.2‖ ≤ B_v := hB_v _ ⟨n, rfl⟩
    rw [Prod.norm_def]
    exact max_le (hq1.trans (le_max_left _ _)) (hv1.trans (le_max_right _ _))
  obtain ⟨φ₀, hφ₀_mono, hq_atTop⟩ := exists_strictMono_norm_tendsto_atTop hq_unbdd
  have hH_inf_neg := energyInfimum_lt_zero hm hL
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (((tendsto_order.mp
    (htend.comp hφ₀_mono.tendsto_atTop)).2 (energyInfimum m L / 2)
    (by linarith)).mono fun _ h ↦ h.le)
  let c₀ : ℝ := -energyInfimum m L / 2; have hc₀ : 0 < c₀ := by dsimp only [c₀]; linarith
  let C_d : ℝ := (3 * totalMass m ^ 2) / c₀
  have hM := totalMass_pos (by decide) hm; have hCd_pos : 0 < C_d := by positivity
  have hex_pair : ∀ n ≥ N₀, ∃ p : {p : Fin 3 × Fin 3 // p.1 < p.2},
      ‖(s (φ₀ n)).1.1.1.1 p.1.1 - (s (φ₀ n)).1.1.1.1 p.1.2‖ ≤ C_d := by
    intro n hn
    have hV : c₀ ≤ newtonianPotential m (s (φ₀ n)).1.1.1.1 := by
      have hTnn := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
        (massNormSq_nonneg (fun a ↦ (hm a).le) (s (φ₀ n)).1.1.1.2)
      have hE := hN₀ n hn
      dsimp only [Function.comp_def] at hE
      rw [stateEnergy_def, newtonianEnergy_def] at hE
      dsimp only [c₀]; linarith
    have hsum : newtonianPotential m (s (φ₀ n)).1.1.1.1 =
        ∑ p : {p : Fin 3 × Fin 3 // p.1 < p.2},
          m p.1.1 * m p.1.2 / ‖(s (φ₀ n)).1.1.1.1 p.1.1 - (s (φ₀ n)).1.1.1.1 p.1.2‖ := by
      rw [newtonianPotential_three_body m triple_012,
        show (Finset.univ : Finset {p : Fin 3 × Fin 3 // p.1 < p.2}) =
          {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} from by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
    by_contra hnone; push Not at hnone
    have hlt_each (p : {p : Fin 3 × Fin 3 // p.1 < p.2}) :
        m p.1.1 * m p.1.2 / ‖(s (φ₀ n)).1.1.1.1 p.1.1 - (s (φ₀ n)).1.1.1.1 p.1.2‖ < c₀ / 3 := by
      have hnum : m p.1.1 * m p.1.2 ≤ totalMass m ^ 2 := by
        simpa [sq] using mul_le_mul (mass_le_totalMass hm p.1.1) (mass_le_totalMass hm p.1.2)
          (hm p.1.2).le hM.le
      calc m p.1.1 * m p.1.2 / ‖(s (φ₀ n)).1.1.1.1 p.1.1 - (s (φ₀ n)).1.1.1.1 p.1.2‖
          < m p.1.1 * m p.1.2 / C_d :=
            div_lt_div_of_pos_left (mul_pos (hm p.1.1) (hm p.1.2)) hCd_pos (hnone p)
        _ ≤ totalMass m ^ 2 / C_d := div_le_div_of_nonneg_right hnum hCd_pos.le
        _ = c₀ / 3 := by dsimp only [C_d]; field_simp [hM.ne']
    have hsum_lt : newtonianPotential m (s (φ₀ n)).1.1.1.1 < c₀ := by
      rw [hsum]
      calc ∑ p : {p : Fin 3 × Fin 3 // p.1 < p.2},
            m p.1.1 * m p.1.2 / ‖(s (φ₀ n)).1.1.1.1 p.1.1 - (s (φ₀ n)).1.1.1.1 p.1.2‖
          < ∑ _p : {p : Fin 3 × Fin 3 // p.1 < p.2}, (c₀ / 3) := Finset.sum_lt_sum
            (fun p _ ↦ (hlt_each p).le) ⟨⟨(0, 1), by decide⟩, Finset.mem_univ _, hlt_each _⟩
        _ = c₀ := by
          rw [Finset.sum_const, Finset.card_univ,
            show Fintype.card {p : Fin 3 × Fin 3 // p.1 < p.2} = 3 by decide]; simp; ring
    linarith
  obtain ⟨⟨⟨i, j⟩, hij⟩, φ₁, hφ₁_mono, hd_bdd⟩ := exists_subseq_of_eventually_exists_pair hex_pair
  obtain ⟨k, ht⟩ := exists_third_of_ne hij.ne
  have hQ_t : Tendsto (fun n ↦ ‖jacobiThirdPos m (s (φ₀ (φ₁ n))).1.1.1.1 i j k‖) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by
      have hcom := mem_centerOfMassSpace_iff.mp (s (φ₀ (φ₁ n))).1.1.2
      have hb := pos_bound_of_thirdPos_relPos hm ht hcom.1
      have hrel : ‖jacobiRelPos (s (φ₀ (φ₁ n))).1.1.1.1 i j‖ ≤ C_d := by
        rw [jacobiRelPos_def, norm_sub_rev]; exact hd_bdd n
      dsimp only [Function.comp_def]; linarith)
      ((hq_atTop.comp hφ₁_mono.tendsto_atTop).atTop_add (tendsto_const_nhds (x := -C_d)))
  exact ⟨i, j, k, hij, ht, φ₀ ∘ φ₁, hφ₀_mono.comp hφ₁_mono, C_d, C_T, hCd_pos, le_max_left _ _,
    hd_bdd, fun n ↦ hT_bdd (φ₀ (φ₁ n)), hQ_t⟩

private lemma pair_stateEnergy_lower_bound {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L)
    {i j k : Fin 3} (ht : IsDistinctTriple i j k) (s : AngularMomentumSubmanifold m L) :
    -(m i * m j) ^ 3 / (2 * ‖wedgeCLM (jacobiRelPos s.1.1.1.1 i j)
        (jacobiRelMom m s.1.1.1.2 i j)‖ ^ 2 * (m i + m j)) -
      m i * m k / ‖s.1.1.1.1 i - s.1.1.1.1 k‖ -
      m j * m k / ‖s.1.1.1.1 j - s.1.1.1.1 k‖ ≤ stateEnergy m s := by
  have hij := (isDistinctTriple_iff.mp ht).1
  have hcom := mem_centerOfMassSpace_iff.mp s.1.1.2
  have hcf := mem_phaseSpace_iff.mp s.1.2
  have hν := jacobiThirdReducedMass_pos hm i j k
  have hd_pos : 0 < ‖jacobiRelPos s.1.1.1.1 i j‖ := by
    rw [jacobiRelPos_def, norm_sub_rev]; exact hcf.norm_sub_pos hij
  have hwn : wedgeCLM (jacobiRelPos s.1.1.1.1 i j) (jacobiRelMom m s.1.1.1.2 i j) ≠ 0 := by
    intro h0
    have hJ := s.2.symm.trans (threeBodyAngularMomentum_eq_jacobi hm ht hcom.1 hcom.2)
    rw [h0, zero_add, wedgeCLM_apply] at hJ; exact hL.not_exists_ιMulti ⟨_, _, hJ.symm⟩
  have hlam_pos := norm_pos_iff.mpr hwn
  have hquad := pair_two_body_quad_lower_bound hlam_pos (hm i) (hm j) hd_pos
  have hmul_le : ‖wedgeCLM (jacobiRelPos s.1.1.1.1 i j) (jacobiRelMom m s.1.1.1.2 i j)‖ ^ 2 /
      ‖jacobiRelPos s.1.1.1.1 i j‖ ^ 2 ≤ ‖jacobiRelMom m s.1.1.1.2 i j‖ ^ 2 := by
    rw [← div_pow]; exact pow_le_pow_left₀ (div_nonneg hlam_pos.le hd_pos.le)
      ((div_le_iff₀' hd_pos).mpr (norm_wedgeCLM_le _ _)) 2
  have hkin_pair : ‖wedgeCLM (jacobiRelPos s.1.1.1.1 i j) (jacobiRelMom m s.1.1.1.2 i j)‖ ^ 2 /
        (2 * (m i * m j / (m i + m j)) * ‖jacobiRelPos s.1.1.1.1 i j‖ ^ 2) ≤
      ‖jacobiRelMom m s.1.1.1.2 i j‖ ^ 2 / (2 * jacobiPairReducedMass m i j) := by
    rw [jacobiPairReducedMass_def,
      show ‖wedgeCLM (jacobiRelPos s.1.1.1.1 i j) (jacobiRelMom m s.1.1.1.2 i j)‖ ^ 2 /
          (2 * (m i * m j / (m i + m j)) * ‖jacobiRelPos s.1.1.1.1 i j‖ ^ 2) =
        (‖wedgeCLM (jacobiRelPos s.1.1.1.1 i j) (jacobiRelMom m s.1.1.1.2 i j)‖ ^ 2 /
          ‖jacobiRelPos s.1.1.1.1 i j‖ ^ 2) / (2 * (m i * m j / (m i + m j))) by ring]
    exact div_le_div_of_nonneg_right hmul_le
      (mul_nonneg zero_le_two (div_nonneg (mul_pos (hm i) (hm j)).le (add_pos (hm i) (hm j)).le))
  have hT_jac := kineticEnergy_eq_jacobi hm ht hcom.2
  have hthird_nn := div_nonneg (sq_nonneg ‖jacobiThirdMom m s.1.1.1.2 i j k‖)
    (mul_pos two_pos hν).le
  rw [stateEnergy_def, newtonianEnergy_def, newtonianPotential_three_body m ht,
    show ‖s.1.1.1.1 i - s.1.1.1.1 j‖ = ‖jacobiRelPos s.1.1.1.1 i j‖ by
      rw [jacobiRelPos_def, norm_sub_rev]]
  linarith [hT_jac]

/-- **Proposition `pro:inf`** (`CritPtsInfty4D_corrAA.tex:83-99`): along any unbounded sequence on
`AngularMomentumSubmanifold m L` whose energy converges to `energyInfimum m L`, there exist a
pair `i < j` and a decomposition `L = a ∧ b + A ∧ B` with `a ∧ b ≠ 0` such that
`energyInfimum m L = -(m i * m j) ^ 3 / (2 * ‖a ∧ b‖ ^ 2 * (m i + m j))`. -/
theorem proposition_inf {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L)
    {s : ℕ → AngularMomentumSubmanifold m L}
    (hunbdd : ¬ Bornology.IsBounded (Set.range (fun n ↦ (s n).1.1.1)))
    (htend : Tendsto (fun n ↦ stateEnergy m (s n)) atTop (𝓝 (energyInfimum m L))) :
    ∃ (i j : Fin 3) (_ : i < j) (a b A B : EuclideanSpace ℝ (Fin 4)),
      L = wedgeCLM a b + wedgeCLM A B ∧ wedgeCLM a b ≠ 0 ∧
        energyInfimum m L = -(m i * m j) ^ 3 / (2 * ‖wedgeCLM a b‖ ^ 2 * (m i + m j)) := by
  obtain ⟨i, j, k, hij, ht, φ, hφ_mono, C_d, C_T, _, _, hd_bdd, hT_bdd, hQ_t⟩ :=
    extract_pair_subseq hm hL hunbdd htend
  let q₁₂ (n : ℕ) := jacobiRelPos (s (φ n)).1.1.1.1 i j
  let p₁₂ (n : ℕ) := jacobiRelMom m (s (φ n)).1.1.1.2 i j
  have hμ := jacobiPairReducedMass_pos hm i j; have hν := jacobiThirdReducedMass_pos hm i j k
  have hqp_bdd : ∀ n, (q₁₂ n, p₁₂ n) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
        (max C_d (Real.sqrt (2 * jacobiPairReducedMass m i j * C_T))) := fun n ↦ by
    rw [mem_closedBall_zero_iff]
    have hq_le : ‖q₁₂ n‖ ≤ C_d := by
      dsimp only [q₁₂]; rw [jacobiRelPos_def, norm_sub_rev]; exact hd_bdd n
    have hp_le : ‖p₁₂ n‖ ≤ Real.sqrt (2 * jacobiPairReducedMass m i j * C_T) := by
      have hkin := kineticEnergy_eq_jacobi hm ht (mem_centerOfMassSpace_iff.mp (s (φ n)).1.1.2).2
      have h3 := div_nonneg (sq_nonneg ‖jacobiThirdMom m (s (φ n)).1.1.1.2 i j k‖)
        (mul_pos two_pos hν).le
      have hT_le := hT_bdd n
      have hp_div : ‖p₁₂ n‖ ^ 2 / (2 * jacobiPairReducedMass m i j) ≤ C_T := by
        dsimp only [p₁₂]; linarith
      exact Real.le_sqrt_of_sq_le (((div_le_iff₀ (by positivity)).mp hp_div).trans_eq (by ring))
    exact max_le (hq_le.trans (le_max_left _ _)) (hp_le.trans (le_max_right _ _))
  obtain ⟨⟨a, b⟩, _, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
      (max C_d (Real.sqrt (2 * jacobiPairReducedMass m i j * C_T)))).tendsto_subseq hqp_bdd
  let s₂ (n : ℕ) := s (φ (ψ n))
  have hwedge_tend : Tendsto (fun n ↦
      wedgeCLM (jacobiRelPos (s₂ n).1.1.1.1 i j) (jacobiRelMom m (s₂ n).1.1.1.2 i j))
      atTop (𝓝 (wedgeCLM a b)) :=
    wedgeCLM.isBoundedBilinearMap.continuous.continuousAt.tendsto.comp hψ_tend
  have hQP_tend : Tendsto (fun n ↦ wedgeCLM (jacobiThirdPos m (s₂ n).1.1.1.1 i j k)
      (jacobiThirdMom m (s₂ n).1.1.1.2 i j k)) atTop (𝓝 (L - wedgeCLM a b)) := by
    have heq (n : ℕ) : wedgeCLM (jacobiThirdPos m (s₂ n).1.1.1.1 i j k)
        (jacobiThirdMom m (s₂ n).1.1.1.2 i j k) = L -
        wedgeCLM (jacobiRelPos (s₂ n).1.1.1.1 i j) (jacobiRelMom m (s₂ n).1.1.1.2 i j) := by
      have hcom := mem_centerOfMassSpace_iff.mp (s₂ n).1.1.2
      exact eq_sub_of_add_eq' ((threeBodyAngularMomentum_eq_jacobi hm ht hcom.1 hcom.2).symm.trans
        (s₂ n).2)
    simp_rw [heq]; exact tendsto_const_nhds.sub hwedge_tend
  have hplucker_zero : pluckerForm (L - wedgeCLM a b) = 0 := tendsto_nhds_unique
    (continuous_pluckerForm.continuousAt.tendsto.comp hQP_tend)
    (by simpa only [Function.comp_def, wedgeCLM_apply, pluckerForm_ιMulti] using
      (tendsto_const_nhds (x := (0 : ℝ))))
  obtain ⟨A, B, hAB_eq⟩ :=
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.exists_ιMulti_eq_iff_pluckerQuadraticForm_eq_zero
      (L - wedgeCLM a b)).mpr (by rwa [← pluckerForm_def])
  have hLab : L = wedgeCLM a b + wedgeCLM A B := by
    rw [← wedgeCLM_apply] at hAB_eq; rw [hAB_eq, add_sub_cancel]
  have hab_ne : wedgeCLM a b ≠ 0 := fun h0 ↦
    hL.not_exists_ιMulti ⟨A, B, by rw [← wedgeCLM_apply, hLab, h0, zero_add]⟩
  have hij_m := add_pos (hm i) (hm j)
  have hQ₂_t := hQ_t.comp hψ_mono.tendsto_atTop
  have hrel_le (n : ℕ) : ‖jacobiRelPos (s₂ n).1.1.1.1 i j‖ ≤ C_d := by
    rw [jacobiRelPos_def, norm_sub_rev]; exact hd_bdd (ψ n)
  have hd_ik_t : Tendsto (fun n ↦ ‖(s₂ n).1.1.1.1 i - (s₂ n).1.1.1.1 k‖) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by
      have hcom := mem_centerOfMassSpace_iff.mp (s₂ n).1.1.2
      rw [norm_sub_rev, thirdPos_sub_pos_fst hm ht hcom.1]
      have h1 := norm_sub_norm_le (jacobiThirdPos m (s₂ n).1.1.1.1 i j k)
        (-((m j / (m i + m j)) • jacobiRelPos (s₂ n).1.1.1.1 i j))
      rw [sub_neg_eq_add, norm_neg, norm_smul,
        Real.norm_of_nonneg (div_pos (hm j) hij_m).le] at h1
      have hc : m j / (m i + m j) * ‖jacobiRelPos (s₂ n).1.1.1.1 i j‖ ≤ C_d :=
        (mul_le_of_le_one_left (norm_nonneg _)
          ((div_le_one hij_m).mpr (by linarith [hm i] : m j ≤ m i + m j))).trans (hrel_le n)
      change ((fun n ↦ ‖jacobiThirdPos m (s (φ n)).1.1.1.1 i j k‖) ∘ ψ) n + (-C_d) ≤ _
      dsimp only [Function.comp_def, s₂] at hc ⊢; linarith)
      (hQ₂_t.atTop_add (tendsto_const_nhds (x := -C_d)))
  have hd_jk_t : Tendsto (fun n ↦ ‖(s₂ n).1.1.1.1 j - (s₂ n).1.1.1.1 k‖) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by
      rw [norm_sub_rev, thirdPos_sub_pos_snd hm i j k _]
      have h1 := norm_sub_norm_le (jacobiThirdPos m (s₂ n).1.1.1.1 i j k)
        ((m i / (m i + m j)) • jacobiRelPos (s₂ n).1.1.1.1 i j)
      rw [norm_smul, Real.norm_of_nonneg (div_pos (hm i) hij_m).le] at h1
      have hc : m i / (m i + m j) * ‖jacobiRelPos (s₂ n).1.1.1.1 i j‖ ≤ C_d :=
        (mul_le_of_le_one_left (norm_nonneg _)
          ((div_le_one hij_m).mpr (by linarith [hm j] : m i ≤ m i + m j))).trans (hrel_le n)
      change ((fun n ↦ ‖jacobiThirdPos m (s (φ n)).1.1.1.1 i j k‖) ∘ ψ) n + (-C_d) ≤ _
      dsimp only [Function.comp_def, s₂] at hc ⊢; linarith)
      (hQ₂_t.atTop_add (tendsto_const_nhds (x := -C_d)))
  have hfirst_t : Tendsto (fun n ↦ -(m i * m j) ^ 3 / (2 * ‖wedgeCLM
      (jacobiRelPos (s₂ n).1.1.1.1 i j) (jacobiRelMom m (s₂ n).1.1.1.2 i j)‖ ^ 2 *
      (m i + m j))) atTop (𝓝 (-(m i * m j) ^ 3 / (2 * ‖wedgeCLM a b‖ ^ 2 * (m i + m j)))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.mul (hwedge_tend.norm.pow 2)).mul_const _)
      (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hab_ne)))
        hij_m.ne')
  have hlhs_t := (hfirst_t.sub (tendsto_const_div_atTop_nhds_zero (c := m i * m k) hd_ik_t)).sub
    (tendsto_const_div_atTop_nhds_zero (c := m j * m k) hd_jk_t)
  simp only [sub_zero] at hlhs_t
  have hrhs_t := (htend.comp hφ_mono.tendsto_atTop).comp hψ_mono.tendsto_atTop
  have hge := le_of_tendsto_of_tendsto hlhs_t hrhs_t
    (Filter.Eventually.of_forall fun n ↦ pair_stateEnergy_lower_bound hm hL ht (s₂ n))
  have hle := upper_bound_from_decomp hm hL ht hLab hab_ne
  exact ⟨i, j, hij, a, b, A, B, hLab, hab_ne, le_antisymm hle hge⟩

end Papers.arxiv_2309_14579

end
