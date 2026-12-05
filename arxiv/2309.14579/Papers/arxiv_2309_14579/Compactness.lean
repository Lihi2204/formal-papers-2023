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
public import Papers.arxiv_2309_14579.EnergyInfimum

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Realization of the Energy Infimum and Compactness of Low Energy Levels

Formalization of `pro:realized`, attainment of the energy infimum, and `th:final` from
Alain Albouy and Holger R. Dullin, *Bounded orbits for 3 bodies in $\mathbb{R}^4$*
(`arXiv:2309.14579`), `CritPtsInfty4D_corrAA.tex`
(`CritPtsInfty4D_corrAA.tex:144-160`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_14579.proposition_realized` (`pro:realized`): every sequence on
  `AngularMomentumSubmanifold m L` whose energy converges to `energyInfimum m L` is bounded.
- `Papers.arxiv_2309_14579.tendsto_sublevel_bounded`: boundedness in `CenterOfMassSpace m`
  of any energy-minimizing sequence.
- `Papers.arxiv_2309_14579.continuous_stateEnergy`: continuity of `stateEnergy m` on
  `AngularMomentumSubmanifold m L`.
- `Papers.arxiv_2309_14579.isClosed_ambient_sublevel`,
  `Papers.arxiv_2309_14579.isClosed_ambient_level`: closedness in `CenterOfMassSpace m` of
  images of sublevel and level sets of `stateEnergy m`.
- `Papers.arxiv_2309_14579.exists_minimizer_angularMomentumSubmanifold`: attainment of
  `energyInfimum m L` on `AngularMomentumSubmanifold m L`.
- `Papers.arxiv_2309_14579.level_set_nonempty_of_ge`: nonemptiness of every energy level set
  with `E ≥ energyInfimum m L`.
- `Papers.arxiv_2309_14579.theorem_final` (`th:final`): existence of `ε > 0` such that all
  energy levels `E ∈ [H_inf, H_inf + ε]` are nonempty and compact, and the sublevel
  `{s | stateEnergy m s ≤ H_inf + ε}` is compact.
- `Papers.arxiv_2309_14579.standing_hypotheses_nonvacuous`: non-vacuity witness for
  `theorem_final` with `m = ![1 / 2, 1 / 3, 1 / 6]`.
-/

public section

namespace Papers.arxiv_2309_14579

open exteriorPower Dynamics Topology Filter Metric
open scoped RealInnerProductSpace

/-! ### 1. Realization of the Energy Infimum (`pro:realized`) -/

/-- Every sequence on `AngularMomentumSubmanifold m L` whose energy converges to
`energyInfimum m L` is bounded in the ambient phase coordinates. -/
theorem proposition_realized {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L)
    {s : ℕ → AngularMomentumSubmanifold m L}
    (htend : Tendsto (fun n ↦ stateEnergy m (s n)) atTop (𝓝 (energyInfimum m L))) :
    Bornology.IsBounded (Set.range fun n ↦ (s n).1.1.1) := by
  by_contra hunbdd
  obtain ⟨i, j, hij, a, b, A, B, hLab, _, hinf_eq⟩ := proposition_inf hm hL hunbdd htend
  obtain ⟨e, l₁, l₂, hl₁, hle, hL_nf, heig⟩ := exists_orthonormalBasis_skewNormalForm hL
  have hl₁_le : l₁ ≤ ‖wedgeCLM a b‖ := lemma_below hL hLab hl₁ hle heig
  have hij_pos : 0 < m i + m j := add_pos (hm i) (hm j)
  have hden_le : 2 * l₁ ^ 2 * (m i + m j) ≤ 2 * ‖wedgeCLM a b‖ ^ 2 * (m i + m j) := by
    have hsq : l₁ ^ 2 ≤ ‖wedgeCLM a b‖ ^ 2 := pow_le_pow_left₀ hl₁.le hl₁_le 2
    nlinarith
  have hden_pos : 0 < 2 * l₁ ^ 2 * (m i + m j) :=
    mul_pos (mul_pos two_pos (sq_pos_of_pos hl₁)) hij_pos
  have hnum_nn : 0 ≤ (m i * m j) ^ 3 := pow_nonneg (mul_pos (hm i) (hm j)).le 3
  have hfrac_le :
      (m i * m j) ^ 3 / (2 * ‖wedgeCLM a b‖ ^ 2 * (m i + m j)) ≤
        (m i * m j) ^ 3 / (2 * l₁ ^ 2 * (m i + m j)) :=
    div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
  have hasym_le : asymptoticEnergy m i j l₁ ≤ energyInfimum m L := by
    rw [asymptoticEnergy_def, hinf_eq, neg_div, neg_div, neg_le_neg_iff]
    exact hfrac_le
  obtain ⟨s_seq, _, _, hlt, _⟩ := proposition_sixvalues_of_skewNormalForm hm e hl₁.ne'
    (hl₁.trans_le hle).ne' hL_nf hij.ne (Or.inl rfl)
  have hinf_le : energyInfimum m L ≤ stateEnergy m (s_seq 0) :=
    energyInfimum_le hm hL (s_seq 0)
  linarith [hlt 0]

/-- Every sequence on `AngularMomentumSubmanifold m L` whose energy converges to
`energyInfimum m L` is bounded in `CenterOfMassSpace m`. -/
theorem tendsto_sublevel_bounded {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L)
    {s : ℕ → AngularMomentumSubmanifold m L}
    (htend : Tendsto (fun n ↦ stateEnergy m (s n)) atTop (𝓝 (energyInfimum m L))) :
    Bornology.IsBounded (Set.range fun n ↦ (s n).1.1) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (proposition_realized hm hL htend)
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hC ((s n).1.1.1) ⟨n, rfl⟩

/-! ### 2. Continuity, Closedness of Ambient Sublevels, and Minimum Attainment -/

private lemma isInducing_ambient (m : Fin 3 → ℝ)
    (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    IsInducing (fun s : AngularMomentumSubmanifold m L ↦ s.1.1) :=
  IsEmbedding.subtypeVal.isInducing.comp IsEmbedding.subtypeVal.isInducing

private lemma tendsto_ambient_iff {m : Fin 3 → ℝ}
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))}
    {f : ℕ → AngularMomentumSubmanifold m L} {s₀ : AngularMomentumSubmanifold m L} :
    Tendsto f atTop (𝓝 s₀) ↔ Tendsto (fun n ↦ (f n).1.1) atTop (𝓝 s₀.1.1) :=
  (isInducing_ambient m L).tendsto_nhds_iff

private lemma continuous_ambient (m : Fin 3 → ℝ)
    (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    Continuous (fun s : AngularMomentumSubmanifold m L ↦ s.1.1) :=
  (isInducing_ambient m L).continuous

/-- Continuity of `stateEnergy m` on `AngularMomentumSubmanifold m L`. -/
theorem continuous_stateEnergy (m : Fin 3 → ℝ) {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} :
    Continuous (stateEnergy m (L := L)) := by
  have hq : Continuous (fun s : AngularMomentumSubmanifold m L ↦ s.1.1.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp (continuous_ambient m L))
  have hv : Continuous (fun s : AngularMomentumSubmanifold m L ↦ s.1.1.1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp (continuous_ambient m L))
  have hkin : Continuous (fun s : AngularMomentumSubmanifold m L ↦
      (1 / 2 : ℝ) * massNormSq m s.1.1.1.2) := by
    have heq : (fun s : AngularMomentumSubmanifold m L ↦
        (1 / 2 : ℝ) * massNormSq m s.1.1.1.2) =
        fun s ↦ (1 / 2 : ℝ) * ∑ a : Fin 3, m a * ‖s.1.1.1.2 a‖ ^ 2 := by
      ext s; rw [massNormSq_eq_sum]
    rw [heq]
    refine continuous_const.mul (continuous_finsetSum _ fun a _ ↦ ?_)
    exact continuous_const.mul (((continuous_apply a).comp hv).norm.pow 2)
  have hpot : Continuous (fun s : AngularMomentumSubmanifold m L ↦
      newtonianPotential m s.1.1.1.1) := by
    rw [continuous_iff_continuousAt]
    intro s
    have hfa := (hasFDerivAt_newtonianPotential m (mem_phaseSpace_iff.mp s.1.2)).continuousAt
    exact ContinuousAt.comp (f := fun t : AngularMomentumSubmanifold m L ↦ t.1.1.1.1)
      hfa hq.continuousAt
  have hstate : (stateEnergy m (L := L)) = fun s ↦
      (1 / 2 : ℝ) * massNormSq m s.1.1.1.2 - newtonianPotential m s.1.1.1.1 := by
    ext s; rw [stateEnergy_def, newtonianEnergy_def]
  rw [hstate]
  exact hkin.sub hpot

private lemma continuous_centerOfMass_angularMomentum (m : Fin 3 → ℝ) :
    Continuous (fun x : CenterOfMassSpace m ↦ threeBodyAngularMomentum m x.1.1 x.1.2) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (hasFDerivAt_threeBodyAngularMomentum m x).continuousAt

private lemma isClosed_ambient_of_isClosed_sublevel {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L)
    {K : Set (AngularMomentumSubmanifold m L)} (hK : IsClosed K)
    {E : ℝ} (hKE : ∀ s ∈ K, stateEnergy m s ≤ E) :
    IsClosed ((fun s : AngularMomentumSubmanifold m L ↦ s.1.1) '' K) := by
  refine IsSeqClosed.isClosed fun u x hu hux ↦ ?_
  choose s hsK hsu using hu
  obtain ⟨δ, hδ_pos, hδ⟩ := sublevel_dist_lower_bound hm hL E
  have hcf : IsCollisionFree x.1.1 := by
    rw [isCollisionFree_iff]
    intro i j hij hq
    have hdist_tend : Tendsto (fun n ↦ ‖(u n).1.1 i - (u n).1.1 j‖) atTop
        (𝓝 ‖x.1.1 i - x.1.1 j‖) := by
      have hc : Continuous (fun y : CenterOfMassSpace m ↦ y.1.1 i - y.1.1 j) :=
        ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)).sub
          ((continuous_apply j).comp (continuous_fst.comp continuous_subtype_val))
      exact (hc.continuousAt.tendsto.comp hux).norm
    have hge : ∀ n, δ ≤ ‖(u n).1.1 i - (u n).1.1 j‖ := fun n ↦ by
      rw [← hsu n]
      exact hδ (s n) (hKE (s n) (hsK n)) i j hij
    have hx_ge : δ ≤ ‖x.1.1 i - x.1.1 j‖ :=
      ge_of_tendsto hdist_tend (Filter.Eventually.of_forall hge)
    rw [hq, sub_self, norm_zero] at hx_ge
    linarith
  have hL_tend : Tendsto (fun n ↦ threeBodyAngularMomentum m (u n).1.1 (u n).1.2) atTop
      (𝓝 (threeBodyAngularMomentum m x.1.1 x.1.2)) :=
    (continuous_centerOfMass_angularMomentum m).continuousAt.tendsto.comp hux
  have hL_const : ∀ n, threeBodyAngularMomentum m (u n).1.1 (u n).1.2 = L := fun n ↦ by
    rw [← hsu n]
    exact (s n).2
  have hxL : threeBodyAngularMomentum m x.1.1 x.1.2 = L := by
    simp_rw [hL_const] at hL_tend
    exact tendsto_nhds_unique hL_tend tendsto_const_nhds
  let sx : AngularMomentumSubmanifold m L := ⟨⟨x, mem_phaseSpace_iff.mpr hcf⟩, hxL⟩
  have hs_tend : Tendsto s atTop (𝓝 sx) :=
    tendsto_ambient_iff.mpr (by simpa [hsu] using hux)
  have hsxK : sx ∈ K := hK.mem_of_tendsto hs_tend (Filter.Eventually.of_forall hsK)
  exact ⟨sx, hsxK, rfl⟩

/-- For any `E : ℝ`, the image of the energy sublevel `{s | stateEnergy m s ≤ E}` in
`CenterOfMassSpace m` is closed. -/
theorem isClosed_ambient_sublevel {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) (E : ℝ) :
    IsClosed ((fun s : AngularMomentumSubmanifold m L ↦ s.1.1) ''
      {s : AngularMomentumSubmanifold m L | stateEnergy m s ≤ E}) :=
  isClosed_ambient_of_isClosed_sublevel hm hL
    (isClosed_le (continuous_stateEnergy m) continuous_const) fun _ h ↦ h

/-- For any `E : ℝ`, the image of the energy level `{s | stateEnergy m s = E}` in
`CenterOfMassSpace m` is closed. -/
theorem isClosed_ambient_level {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) (E : ℝ) :
    IsClosed ((fun s : AngularMomentumSubmanifold m L ↦ s.1.1) ''
      {s : AngularMomentumSubmanifold m L | stateEnergy m s = E}) :=
  isClosed_ambient_of_isClosed_sublevel hm hL
    (isClosed_eq (continuous_stateEnergy m) continuous_const) fun _ h ↦ le_of_eq h

/-- There exists a global minimizer `s₀` on `AngularMomentumSubmanifold m L` attaining
`energyInfimum m L`. -/
theorem exists_minimizer_angularMomentumSubmanifold {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) :
    ∃ s₀ : AngularMomentumSubmanifold m L,
      stateEnergy m s₀ = energyInfimum m L ∧
        ∀ s : AngularMomentumSubmanifold m L, stateEnergy m s₀ ≤ stateEnergy m s := by
  obtain ⟨s_init⟩ := nonempty_angularMomentumSubmanifold hm hL
  have hne : (Set.range fun s : AngularMomentumSubmanifold m L ↦ stateEnergy m s).Nonempty :=
    ⟨stateEnergy m s_init, s_init, rfl⟩
  have hbdd : BddBelow (Set.range fun s : AngularMomentumSubmanifold m L ↦ stateEnergy m s) :=
    proposition_bounded hm hL
  obtain ⟨y, _, hy_tend, hy_mem⟩ := exists_seq_tendsto_sInf hne hbdd
  choose s hs_eq using hy_mem
  have htend : Tendsto (fun n ↦ stateEnergy m (s n)) atTop (𝓝 (energyInfimum m L)) := by
    rw [energyInfimum_def]
    simpa [hs_eq] using hy_tend
  have hbound : Bornology.IsBounded (Set.range fun n ↦ (s n).1.1) :=
    tendsto_sublevel_bounded hm hL htend
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbound
  have hball : ∀ n, (s n).1.1 ∈ closedBall (0 : CenterOfMassSpace m) C := fun n ↦
    mem_closedBall_zero_iff.mpr (hC ((s n).1.1) ⟨n, rfl⟩)
  obtain ⟨x, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : CenterOfMassSpace m) C).tendsto_subseq hball
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp htend).2 (energyInfimum m L + 1) (by linarith))
  have hx_mem : x ∈ (fun u : AngularMomentumSubmanifold m L ↦ u.1.1) ''
      {u : AngularMomentumSubmanifold m L | stateEnergy m u ≤ energyInfimum m L + 1} := by
    refine (isClosed_ambient_sublevel hm hL (energyInfimum m L + 1)).mem_of_tendsto
      (hφ_tend.comp (tendsto_add_atTop_nat N₀)) ?_
    refine Filter.Eventually.of_forall fun n ↦ ⟨s (φ (n + N₀)), ?_, rfl⟩
    have hge : N₀ ≤ φ (n + N₀) :=
      (Nat.le_add_left N₀ n).trans (hφ_mono.id_le (n + N₀))
    exact (hN₀ (φ (n + N₀)) hge).le
  obtain ⟨s₀, _, hs₀_eq⟩ := hx_mem
  have hs₀_eq' : s₀.1.1 = x := hs₀_eq
  have hs_tend : Tendsto (fun n ↦ s (φ n)) atTop (𝓝 s₀) :=
    tendsto_ambient_iff.mpr (by rw [hs₀_eq']; exact hφ_tend)
  have hE_tend : Tendsto (fun n ↦ stateEnergy m (s (φ n))) atTop (𝓝 (stateEnergy m s₀)) :=
    (continuous_stateEnergy m).continuousAt.tendsto.comp hs_tend
  have hmin_eq : stateEnergy m s₀ = energyInfimum m L :=
    tendsto_nhds_unique hE_tend (htend.comp hφ_mono.tendsto_atTop)
  exact ⟨s₀, hmin_eq, fun u ↦ hmin_eq.symm ▸ energyInfimum_le hm hL u⟩

/-! ### 3. Main Theorem (`th:final`) and Non-Vacuity -/

private noncomputable def scaledState {m : Fin 3 → ℝ}
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (s : AngularMomentumSubmanifold m L)
    (r : ℝ) (hr : r ≠ 0) : AngularMomentumSubmanifold m L :=
  let q := s.1.1.1.1
  let v := s.1.1.1.2
  have hcom := mem_centerOfMassSpace_iff.mp s.1.1.2
  have hcf := mem_phaseSpace_iff.mp s.1.2
  ⟨⟨⟨(r • q, r⁻¹ • v), mem_centerOfMassSpace_iff.mpr
    ⟨by simp [q, hcom.1], by simp [v, hcom.2]⟩⟩,
    mem_phaseSpace_iff.mpr (hcf.smul hr)⟩,
    by rw [threeBodyAngularMomentum_smul_inv hr, s.2]⟩

private lemma scaledState_one {m : Fin 3 → ℝ}
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (s : AngularMomentumSubmanifold m L) :
    scaledState s 1 one_ne_zero = s := by
  refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
  simp [scaledState]

private lemma stateEnergy_scaledState {m : Fin 3 → ℝ}
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (s : AngularMomentumSubmanifold m L)
    {r : ℝ} (hr : 0 < r) :
    stateEnergy m (scaledState s r hr.ne') =
      (1 / 2 : ℝ) * (r⁻¹ ^ 2 * massNormSq m s.1.1.1.2) -
        r⁻¹ * newtonianPotential m s.1.1.1.1 := by
  rw [stateEnergy_def, newtonianEnergy_def]
  change (1 / 2 : ℝ) * massNormSq m (r⁻¹ • s.1.1.1.2) -
      newtonianPotential m (r • s.1.1.1.1) = _
  rw [massNormSq_smul, newtonianPotential_smul hr]

/-- Every energy level `E ≥ energyInfimum m L` on `AngularMomentumSubmanifold m L` is
nonempty. -/
theorem level_set_nonempty_of_ge {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L)
    {E : ℝ} (hE : energyInfimum m L ≤ E) :
    {s : AngularMomentumSubmanifold m L | stateEnergy m s = E}.Nonempty := by
  obtain ⟨s₀, hs₀_eq, _⟩ := exists_minimizer_angularMomentumSubmanifold hm hL
  let q₀ := s₀.1.1.1.1
  let v₀ := s₀.1.1.1.2
  have hv₀_ne : v₀ ≠ 0 := by
    intro hv0
    have hL0 : L = 0 := by
      rw [← s₀.2, threeBodyAngularMomentum_apply]
      change ∑ k : Fin 3, m k • ιMulti ℝ 2 ![q₀ k, v₀ k] = 0
      simp only [hv0, Pi.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← wedgeCLM_apply, map_zero, smul_zero]
    exact hL.ne_zero hL0
  have hT₀ : 0 < (1 / 2 : ℝ) * massNormSq m v₀ :=
    mul_pos (by norm_num) ((massNormSq_pos_iff hm).mpr hv₀_ne)
  have hV₀ : 0 < newtonianPotential m q₀ :=
    newtonianPotential_pos hm (by decide) (mem_phaseSpace_iff.mp s₀.1.2)
  let A : ℝ := (1 / 2 : ℝ) * massNormSq m v₀
  let V : ℝ := newtonianPotential m q₀
  let f : ℝ → ℝ := fun r ↦ r⁻¹ ^ 2 * A - r⁻¹ * V
  have hf_eq {r : ℝ} (hr : 0 < r) : stateEnergy m (scaledState s₀ r hr.ne') = f r := by
    rw [stateEnergy_scaledState s₀ hr]
    dsimp only [f, A, V]
    ring
  have hf1 : f 1 ≤ E := by
    have h1 := hf_eq zero_lt_one
    rw [scaledState_one, hs₀_eq] at h1
    linarith
  let M : ℝ := V + max E 0 + 1
  have hM_pos : 0 < M := by positivity
  let r_lo : ℝ := min 1 (A / M)
  have hr_lo_pos : 0 < r_lo := lt_min zero_lt_one (div_pos hT₀ hM_pos)
  have hr_lo_le_one : r_lo ≤ 1 := min_le_left _ _
  have hr_lo_inv_ge_one : 1 ≤ r_lo⁻¹ := (one_le_inv₀ hr_lo_pos).mpr hr_lo_le_one
  have hr_lo_inv_ge_M : M / A ≤ r_lo⁻¹ := by
    rw [← one_div, div_le_div_iff₀ hT₀ hr_lo_pos, one_mul, mul_comm]
    exact (le_div_iff₀ hM_pos).mp (min_le_right _ _)
  have hf_lo : E ≤ f r_lo := by
    have hquad : max E 0 + 1 ≤ r_lo⁻¹ * A - V := by
      have h1 : M ≤ r_lo⁻¹ * A := (div_le_iff₀ hT₀).mp hr_lo_inv_ge_M
      dsimp only [M] at h1; linarith
    have hpos_factor : 0 ≤ max E 0 + 1 := by positivity
    have hmul : max E 0 + 1 ≤ r_lo⁻¹ * (r_lo⁻¹ * A - V) :=
      calc max E 0 + 1 = 1 * (max E 0 + 1) := (one_mul _).symm
        _ ≤ r_lo⁻¹ * (max E 0 + 1) :=
          mul_le_mul_of_nonneg_right hr_lo_inv_ge_one hpos_factor
        _ ≤ r_lo⁻¹ * (r_lo⁻¹ * A - V) :=
          mul_le_mul_of_nonneg_left hquad (inv_nonneg.mpr hr_lo_pos.le)
    have hfr : f r_lo = r_lo⁻¹ * (r_lo⁻¹ * A - V) := by dsimp only [f]; ring
    linarith [le_max_left E 0]
  have hf_cont : ContinuousOn f (Set.Icc r_lo 1) := by
    have hinv : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Set.Icc r_lo 1) :=
      continuousOn_inv₀.mono fun r hr ↦ (lt_of_lt_of_le hr_lo_pos hr.1).ne'
    exact ((hinv.pow 2).mul continuousOn_const).sub (hinv.mul continuousOn_const)
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc' hr_lo_le_one hf_cont ⟨hf1, hf_lo⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hr_lo_pos hr_mem.1
  exact ⟨scaledState s₀ r hr_pos.ne', by change stateEnergy m _ = E; rw [hf_eq hr_pos, hr_eq]⟩

/-- For positive masses and rank-4 angular momentum, there exists `ε > 0` such that the closed
sublevel `{s | stateEnergy m s ≤ energyInfimum m L + ε}` is compact. -/
theorem exists_sublevel_isCompact {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) :
    ∃ ε > 0, IsCompact
      {s : AngularMomentumSubmanifold m L | stateEnergy m s ≤ energyInfimum m L + ε} := by
  by_contra hno
  push Not at hno
  let S (n : ℕ) : Set (AngularMomentumSubmanifold m L) :=
    {s | stateEnergy m s ≤ energyInfimum m L + 1 / ((n : ℝ) + 1)}
  have hnot_compact (n : ℕ) : ¬ IsCompact (S n) :=
    hno (1 / ((n : ℝ) + 1)) (by positivity)
  have hnot_bdd (n : ℕ) :
      ¬ Bornology.IsBounded ((fun s : AngularMomentumSubmanifold m L ↦ s.1.1) '' S n) := by
    intro hbdd
    have hclosed : IsClosed ((fun s : AngularMomentumSubmanifold m L ↦ s.1.1) '' S n) :=
      isClosed_ambient_sublevel hm hL (energyInfimum m L + 1 / ((n : ℝ) + 1))
    have hcomp_amb : IsCompact ((fun s : AngularMomentumSubmanifold m L ↦ s.1.1) '' S n) :=
      isCompact_of_isClosed_isBounded hclosed hbdd
    have hcomp : IsCompact (S n) := (isInducing_ambient m L).isCompact_iff.mpr hcomp_amb
    exact hnot_compact n hcomp
  have hex (n : ℕ) : ∃ s : AngularMomentumSubmanifold m L,
      s ∈ S n ∧ (n : ℝ) < ‖s.1.1‖ := by
    by_contra hle
    push Not at hle
    refine hnot_bdd n (isBounded_iff_forall_norm_le.mpr ⟨n, ?_⟩)
    rintro _ ⟨s, hs, rfl⟩
    exact hle s hs
  choose s hs_mem hs_norm using hex
  have htend : Tendsto (fun n ↦ stateEnergy m (s n)) atTop (𝓝 (energyInfimum m L)) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hhi : Tendsto (fun n : ℕ ↦ energyInfimum m L + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (energyInfimum m L)) := by
      simpa using tendsto_const_nhds.add h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun n ↦ energyInfimum_le hm hL (s n)) hs_mem
  have hbdd : Bornology.IsBounded (Set.range fun n ↦ (s n).1.1) :=
    tendsto_sublevel_bounded hm hL htend
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbdd
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have h1 : ‖(s N).1.1‖ ≤ B := hB ((s N).1.1) ⟨N, rfl⟩
  linarith [hs_norm N]

/-- **Theorem `th:final`**: there exists `ε > 0` such that every energy level set
`E ∈ [H_inf, H_inf + ε]` on `AngularMomentumSubmanifold m L` is nonempty and compact, and the
sublevel `{s | stateEnergy m s ≤ H_inf + ε}` is compact. -/
theorem theorem_final {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) :
    ∃ ε > 0,
      (∀ E ∈ Set.Icc (energyInfimum m L) (energyInfimum m L + ε),
        {s : AngularMomentumSubmanifold m L | stateEnergy m s = E}.Nonempty ∧
          IsCompact {s : AngularMomentumSubmanifold m L | stateEnergy m s = E}) ∧
        IsCompact
          {s : AngularMomentumSubmanifold m L | stateEnergy m s ≤ energyInfimum m L + ε} := by
  obtain ⟨ε, hε_pos, hsub_comp⟩ := exists_sublevel_isCompact hm hL
  refine ⟨ε, hε_pos, fun E hE ↦ ⟨level_set_nonempty_of_ge hm hL hE.1, ?_⟩, hsub_comp⟩
  refine hsub_comp.of_isClosed_subset
    (isClosed_eq (continuous_stateEnergy m) continuous_const) ?_
  intro s hs
  exact hs.le.trans hE.2

/-! ### 4. Standing-Hypothesis Non-Vacuity Witness -/

/-- Non-vacuity witness for `theorem_final` using `m = ![1 / 2, 1 / 3, 1 / 6]` and
`L = e₀ ∧ e₁ + 2 • e₂ ∧ e₃`. -/
theorem standing_hypotheses_nonvacuous :
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    let m : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    let L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) :=
      wedgeCLM (e 0) (e 1) + (2 : ℝ) • wedgeCLM (e 2) (e 3)
    (∀ a, 0 < m a) ∧ IsRankFourBivector L ∧
      (∃ ε > 0,
        (∀ E ∈ Set.Icc (energyInfimum m L) (energyInfimum m L + ε),
          {s : AngularMomentumSubmanifold m L | stateEnergy m s = E}.Nonempty ∧
            IsCompact {s : AngularMomentumSubmanifold m L | stateEnergy m s = E}) ∧
          IsCompact
            {s : AngularMomentumSubmanifold m L | stateEnergy m s ≤ energyInfimum m L + ε}) := by
  intro e m L
  have hm : ∀ a, 0 < m a := fun a ↦ by fin_cases a <;> norm_num [m]
  have hL : IsRankFourBivector L := lemma_below_nonvacuous.1
  exact ⟨hm, hL, theorem_final hm hL⟩

end Papers.arxiv_2309_14579

end
