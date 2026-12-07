module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Dissipation and the
   information content of the deviation from hamiltonian dynamics", arXiv:2304.14158,
   https://arxiv.org/abs/2304.14158, DOI: https://doi.org/10.56082/annalsarscimath.2023.1-2.366.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14158.DissipativeDynamics

import Mathlib.Tactic.Linarith

/-!
# Pure Dissipative, Pure Hamiltonian, and Dominant Likelihood Dynamics

This module formalizes the first three applications in Section 4 of Marius Buliga,
*Dissipation and the information content of the deviation from hamiltonian dynamics*
(`arXiv:2304.14158v2`, Version: 27.04.2023):

* **Pure dissipative evolution**: maximal likelihood `π_max` yields the minimal symplectic
  bipotential `b_ω^{min}(z', z'') = max 0 (ω(z', z''))`, the gap set
  `Gap(z, t) = {z'' | 0 ≤ ω(XH(z, t), z'')}`, and equivalence with the dissipation inequality
  `d/dt H(c(t), t) - ∂H/∂t(c(t), t) ≤ 0`.
* **Pure Hamiltonian evolution**: Dirac likelihood `π(z, z', z'') = 1` iff `z'' = 0` (`I = χ_0`)
  forces `η(t) = 0` and recovers pure Hamiltonian dynamics `c'(t) = XH(c(t), t)`.
* **Dominance**: `π¹ ≤ π²` corresponds to `b_ω^{π²} ≤ b_ω^{π¹}` and implies inclusion of solution
  sets; in particular every solution for a tempered likelihood `π` solves the pure dissipative
  problem for `π_max` and dissipates.

## Main declarations

* `Papers.arxiv_2304_14158.pureDissipative_sympBipotential`,
  `Papers.arxiv_2304_14158.mem_gapSet_maxLikelihood_iff`,
  `Papers.arxiv_2304_14158.isDissipativeSolution_maxLikelihood_iff`,
  `Papers.arxiv_2304_14158.isDissipativeSolution_maxLikelihood_iff_energy_nonpos`,
  `Papers.arxiv_2304_14158.isDissipativeSolution_maxLikelihood_of_energy_nonpos`: pure
  dissipative evolution.
* `Papers.arxiv_2304_14158.pureHamiltonianLikelihood`,
  `Papers.arxiv_2304_14158.infoContent3_pureHamiltonianLikelihood`,
  `Papers.arxiv_2304_14158.isTemperedLikelihood_pureHamiltonianLikelihood`,
  `Papers.arxiv_2304_14158.gapSet_pureHamiltonianLikelihood`,
  `Papers.arxiv_2304_14158.isDissipativeSolution_pureHamiltonianLikelihood_iff`: pure Hamiltonian
  evolution.
* `Papers.arxiv_2304_14158.DominatesLikelihood`,
  `Papers.arxiv_2304_14158.dominatesLikelihood_iff_sympBipotential_le`,
  `Papers.arxiv_2304_14158.isDissipativeSolution_of_dominatesLikelihood`,
  `Papers.arxiv_2304_14158.isDissipativeSolution_maxLikelihood_of_tempered`,
  `Papers.arxiv_2304_14158.deriv_hamiltonian_sub_partialT_nonpos_of_tempered`: likelihood
  dominance.

## Source correspondence

Read against `main.tex` (`arXiv:2304.14158`, Version: 27.04.2023):

* Pure dissipative evolution (`main.tex:498-518`): `pureDissipative_sympBipotential`,
  `mem_gapSet_maxLikelihood_iff`, `isDissipativeSolution_maxLikelihood_iff`,
  `isDissipativeSolution_maxLikelihood_iff_energy_nonpos`,
  `isDissipativeSolution_maxLikelihood_of_energy_nonpos`.
* Pure Hamiltonian evolution (`main.tex:522-535`): `pureHamiltonianLikelihood`,
  `infoContent3_pureHamiltonianLikelihood`, `isTemperedLikelihood_pureHamiltonianLikelihood`,
  `gapSet_pureHamiltonianLikelihood`, `isDissipativeSolution_pureHamiltonianLikelihood_iff`.
* Dominance (`main.tex:537-544`): `DominatesLikelihood`,
  `dominatesLikelihood_iff_sympBipotential_le`, `isDissipativeSolution_of_dominatesLikelihood`,
  `isDissipativeSolution_maxLikelihood_of_tempered`,
  `deriv_hamiltonian_sub_partialT_nonpos_of_tempered`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_14158

open TauCeti

/-! ### Pure dissipative evolution -/

section PureDissipative

variable {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

/-- For the maximal likelihood `π_max`, the symplectic bipotential coincides with the minimal
symplectic bipotential `b_ω^{min}(z', z'') = max 0 (ω(z', z''))`. -/
theorem pureDissipative_sympBipotential {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (z z' z'' : Q × P) :
    sympBipotential hB (fun _ ↦ maxLikelihood hB) z z' z'' =
      (minSympBipotential hB z' z'' : EReal) := by
  rw [sympBipotential_def, infoContent3_def,
    infoContent_of_pos (maxLikelihood_mem_Ioc hB z' z'').1, maxLikelihood_def, Real.log_exp,
    minSympBipotential_def]
  rcases le_total 0 (dualitySymplecticForm hB z' z'') with hω | hω
  · rw [min_eq_left hω, max_eq_right hω]
    simp
  · rw [min_eq_right hω, max_eq_left hω, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero]

/-- For `π_max`, the gap set is `Gap(z, t) = {z'' | 0 ≤ ω(XH(z, t), z'')}`. -/
theorem mem_gapSet_maxLikelihood_iff [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B) (H : (Q × P) → ℝ → ℝ)
    (z z'' : Q × P) (t : ℝ) :
    z'' ∈ gapSet B H (dualitySymplecticForm hPair.nondegenerate).toBilinForm
        (fun _ ↦ maxLikelihood hPair.nondegenerate) z t ↔
      0 ≤ dualitySymplecticForm hPair.nondegenerate (symplecticGradient B H z t) z'' := by
  rw [mem_gapSet_iff_likelihood_eq_one (B := B) (H := H)
    (d := (dualitySymplecticForm hPair.nondegenerate).toBilinForm)
    (fun w ↦ dualitySymplecticForm_continuous_left hPair w)
    (fun w ↦ dualitySymplecticForm_continuous_right hPair w)
    (isTemperedLikelihood_maxLikelihood hPair).1, maxLikelihood_eq_one_iff]
  have hlin : dualitySymplecticForm hPair.nondegenerate (z'' + symplecticGradient B H z t) z'' =
      dualitySymplecticForm hPair.nondegenerate z'' z'' +
        dualitySymplecticForm hPair.nondegenerate (symplecticGradient B H z t) z'' :=
    map_add ((dualitySymplecticForm hPair.nondegenerate).toBilinForm.flip z'') z''
      (symplecticGradient B H z t)
  rw [hlin, (dualitySymplecticForm hPair.nondegenerate).self_eq_zero, zero_add]

end PureDissipative

section PureDissipativeTVS

/-- Characterization of solutions for `π_max`: `(c, η)` solves the pure dissipative evolution
problem if and only if `c(0) = z₀`, `η(t) = c'(t) - XH(c(t), t)`, and
`0 ≤ ω(c'(t), c'(t) - XH(c(t), t))`. -/
theorem isDissipativeSolution_maxLikelihood_iff
    {Q P : Type*}
    [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q] [T2Space Q]
    [AddCommGroup P] [Module ℝ P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [ContinuousSMul ℝ P] [T2Space P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    {H : (Q × P) → ℝ → ℝ} {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc t) t) :
    IsDissipativeSolution B H (fun _ ↦ maxLikelihood hB) z₀ T c η ↔
      c 0 = z₀ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, η t = dc t - symplecticGradient B H (c t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          0 ≤ dualitySymplecticForm hB (dc t) (dc t - symplecticGradient B H (c t) t)) := by
  rw [isDissipativeSolution_iff_velocity hdc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  exact maxLikelihood_eq_one_iff hB _ _

/-- For a Bastiani `C¹` Hamiltonian `H` on an open set `U` in locally convex spaces in
topological duality, `c` with `η(t) = dc(t) - XH(c(t), t)` is a solution for `π_max` if and only
if `c(0) = z₀` and `d/dt H(c(t), t) - ∂H/∂t(c(t), t) ≤ 0` for all `t ∈ [0, T]`. -/
theorem isDissipativeSolution_maxLikelihood_iff_energy_nonpos
    {Q P : Type*}
    [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q]
    [AddCommGroup P] [Module ℝ P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [ContinuousSMul ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {z₀ : Q × P} {T : ℝ} {c dc : ℝ → Q × P}
    (hdc : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc t) t)
    (hcU : ∀ t ∈ Set.Icc (0 : ℝ) T, (c t, t) ∈ U) :
    IsDissipativeSolution B H (fun _ ↦ maxLikelihood hPair.nondegenerate) z₀ T c
        (fun t ↦ dc t - symplecticGradient B H (c t) t) ↔
      c 0 = z₀ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          deriv (fun τ : ℝ ↦ H (c τ) τ) t - partialT H (c t).1 (c t).2 t ≤ 0 := by
  have : T2Space Q := hPair.t2Space_left
  have : T2Space P := hPair.t2Space_right
  rw [isDissipativeSolution_maxLikelihood_iff hPair.nondegenerate hdc]
  constructor
  · rintro ⟨hz₀, -, hω⟩
    refine ⟨hz₀, fun t ht ↦ ?_⟩
    have hneg := neg_dualitySymplecticForm_sub_symplecticGradient hPair.nondegenerate
      (hasHamiltonianChainRule_of_contDiffBastianiOn hPair hH hU (hdc t ht) (hcU t ht))
    linarith [hω t ht]
  · rintro ⟨hz₀, hdiss⟩
    refine ⟨hz₀, fun _ _ ↦ rfl, fun t ht ↦ ?_⟩
    have hneg := neg_dualitySymplecticForm_sub_symplecticGradient hPair.nondegenerate
      (hasHamiltonianChainRule_of_contDiffBastianiOn hPair hH hU (hdc t ht) (hcU t ht))
    linarith [hdiss t ht]

/-- Any curve `c` satisfying `c(0) = z₀` and `d/dt H(c(t), t) - ∂H/∂t(c(t), t) ≤ 0` for a
Bastiani `C¹` Hamiltonian `H` on locally convex spaces in topological duality is a solution for
`π_max` with `η(t) = dc(t) - XH(c(t), t)`. -/
theorem isDissipativeSolution_maxLikelihood_of_energy_nonpos
    {Q P : Type*}
    [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
    [ContinuousSMul ℝ Q]
    [AddCommGroup P] [Module ℝ P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [ContinuousSMul ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {z₀ : Q × P} {T : ℝ} {c dc : ℝ → Q × P}
    (hdc : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc t) t)
    (hcU : ∀ t ∈ Set.Icc (0 : ℝ) T, (c t, t) ∈ U)
    (hz₀ : c 0 = z₀)
    (hdiss : ∀ t ∈ Set.Icc (0 : ℝ) T,
      deriv (fun τ : ℝ ↦ H (c τ) τ) t - partialT H (c t).1 (c t).2 t ≤ 0) :
    IsDissipativeSolution B H (fun _ ↦ maxLikelihood hPair.nondegenerate) z₀ T c
      (fun t ↦ dc t - symplecticGradient B H (c t) t) :=
  (isDissipativeSolution_maxLikelihood_iff_energy_nonpos hPair hH hU hdc hcU).2 ⟨hz₀, hdiss⟩

end PureDissipativeTVS

/-! ### Pure Hamiltonian evolution -/

section PureHamiltonian

attribute [local instance] Classical.propDecidable

/-- The *pure Hamiltonian likelihood* `π(z, z', z'') = 1` if `z'' = 0` and `0` otherwise. -/
@[expose] def pureHamiltonianLikelihood
    {Q P : Type*} [AddCommGroup Q] [AddCommGroup P] (_ _ z'' : Q × P) : ℝ :=
  if z'' = 0 then 1 else 0

/-- The information content of `pureHamiltonianLikelihood` is the indicator `χ_0(z'')`. -/
theorem infoContent3_pureHamiltonianLikelihood
    {Q P : Type*} [AddCommGroup Q] [AddCommGroup P] (z z' z'' : Q × P) :
    infoContent3 pureHamiltonianLikelihood z z' z'' =
      if z'' = 0 then (0 : EReal) else ⊤ := by
  rw [infoContent3_def (pureHamiltonianLikelihood (Q := Q) (P := P)) z z' z'']
  by_cases hz : z'' = 0
  · rw [infoContent_of_pos (by change (if z'' = 0 then (1 : ℝ) else 0) > 0; simp [hz])]
    simp only [hz, ↓reduceIte]
    have h1 : pureHamiltonianLikelihood (Q := Q) (P := P) z z' 0 = 1 := by
      change (if (0 : Q × P) = 0 then (1 : ℝ) else 0) = 1
      simp
    rw [h1, Real.log_one, neg_zero, EReal.coe_zero]
  · rw [infoContent_of_nonpos (by change (if z'' = 0 then (1 : ℝ) else 0) ≤ 0; simp [hz])]
    simp only [hz, ↓reduceIte]

/-- `pureHamiltonianLikelihood` is a tempered likelihood for any topological dual pair
`(Q, P, B)`. -/
theorem isTemperedLikelihood_pureHamiltonianLikelihood
    {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q]
    [AddCommGroup P] [Module ℝ P] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B) :
    IsTemperedLikelihood hPair.nondegenerate (pureHamiltonianLikelihood (Q := Q) (P := P)) := by
  have : T2Space Q := hPair.t2Space_left
  have : T2Space P := hPair.t2Space_right
  have h0_mem : ∀ z z' z'',
      pureHamiltonianLikelihood (Q := Q) (P := P) z z' z'' ∈ Set.Icc (0 : ℝ) 1 := by
    intro z z' z''
    change (if z'' = 0 then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1
    split_ifs <;> simp
  have hb_eq : ∀ z z' z'',
      bipotentialOf (dualitySymplecticForm hPair.nondegenerate).toBilinForm
        (pureHamiltonianLikelihood (Q := Q) (P := P)) z z' z'' =
        (dualitySymplecticForm hPair.nondegenerate z' z'' : EReal) +
          if z'' = 0 then (0 : EReal) else ⊤ := by
    intro z z' z''
    rw [bipotentialOf_def, infoContent3_pureHamiltonianLikelihood, add_comm]
  have hlik : IsLikelihood (pureHamiltonianLikelihood (Q := Q) (P := P)) := by
    rw [isLikelihood_iff_isBipotential
      (dualitySymplecticForm_continuous_left hPair)
      (dualitySymplecticForm_continuous_right hPair) h0_mem]
    intro z
    rw [isBipotential_def, isWeakBipotential_def]
    refine ⟨fun z'' ↦ ?_, fun z'' ↦ ?_, fun z' ↦ ?_, fun z' ↦ ?_,
      ⟨fun z' z'' ↦ ?_, fun z' z'' ↦ ?_, fun z' z'' ↦ ?_⟩⟩
    · by_cases hz'' : z'' = 0
      · have heq : {p : (Q × P) × ℝ |
            bipotentialOf (dualitySymplecticForm hPair.nondegenerate).toBilinForm
              pureHamiltonianLikelihood z p.1 z'' ≤ (p.2 : EReal)} =
            {p : (Q × P) × ℝ |
              (((dualitySymplecticForm hPair.nondegenerate).toBilinForm.flip z'').comp
                (LinearMap.fst ℝ (Q × P) ℝ) p -
                (LinearMap.snd ℝ (Q × P) ℝ) p) ≤ (0 : ℝ)} := by
          ext p
          simp only [Set.mem_ofPred_eq]
          rw [hb_eq]
          simp only [hz'', ↓reduceIte, add_zero, EReal.coe_le_coe_iff,
            LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply,
            LinearMap.snd_apply, sub_nonpos]
          rfl
        rw [heq]
        exact convex_halfSpace_le
          (((dualitySymplecticForm hPair.nondegenerate).toBilinForm.flip z'').comp
            (LinearMap.fst ℝ (Q × P) ℝ) -
            (LinearMap.snd ℝ (Q × P) ℝ)).isLinear (0 : ℝ)
      · have hempty : {p : (Q × P) × ℝ |
            bipotentialOf (dualitySymplecticForm hPair.nondegenerate).toBilinForm
              pureHamiltonianLikelihood z p.1 z'' ≤ (p.2 : EReal)} = ∅ := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rw [hb_eq]
          simp only [hz'', ↓reduceIte, EReal.coe_add_top, top_le_iff, EReal.coe_ne_top,
            not_false_eq_true]
        rw [hempty]
        exact convex_empty
    · by_cases hz'' : z'' = 0
      · have heq : (fun x ↦
            bipotentialOf (dualitySymplecticForm hPair.nondegenerate).toBilinForm
              pureHamiltonianLikelihood z x z'') =
            fun x ↦ ((dualitySymplecticForm hPair.nondegenerate x z'' : ℝ) : EReal) := by
          funext x
          rw [hb_eq]
          simp only [hz'', ↓reduceIte, add_zero]
        rw [heq]
        exact (continuous_coe_real_ereal.comp
          (dualitySymplecticForm_continuous_left hPair z'')).lowerSemicontinuous
      · have heq : (fun x ↦
            bipotentialOf (dualitySymplecticForm hPair.nondegenerate).toBilinForm
              pureHamiltonianLikelihood z x z'') = fun _ ↦ (⊤ : EReal) := by
          funext x
          rw [hb_eq]
          simp only [hz'', ↓reduceIte, EReal.coe_add_top]
        rw [heq]
        exact lowerSemicontinuous_const
    · have heq : {p : (Q × P) × ℝ |
          bipotentialOf (dualitySymplecticForm hPair.nondegenerate).toBilinForm
            pureHamiltonianLikelihood z z' p.1 ≤ (p.2 : EReal)} =
          {p : (Q × P) × ℝ | p.1 = 0 ∧ 0 ≤ p.2} := by
        ext ⟨w, r⟩
        simp only [Set.mem_ofPred_eq]
        rw [hb_eq]
        by_cases hw : w = 0
        · subst hw
          simp only [↓reduceIte, map_zero, add_zero, EReal.coe_le_coe_iff, true_and]
        · simp only [hw, ↓reduceIte, EReal.coe_add_top, top_le_iff, EReal.coe_ne_top, false_and]
      rw [heq]
      intro ⟨w₁, r₁⟩ hw₁ ⟨w₂, r₂⟩ hw₂ a b ha hb _
      obtain ⟨rfl, hr₁⟩ := hw₁
      obtain ⟨rfl, hr₂⟩ := hw₂
      simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_eq_mul,
        true_and] at hr₁ hr₂ ⊢
      nlinarith
    · refine lowerSemicontinuous_iff_isOpen_preimage.2 fun r ↦ ?_
      by_cases hr : r = ⊤
      · subst hr
        simp
      · have hset : (fun w ↦
            bipotentialOf (dualitySymplecticForm hPair.nondegenerate).toBilinForm
              pureHamiltonianLikelihood z z' w) ⁻¹' Set.Ioi r =
            if r < 0 then Set.univ else ({0} : Set (Q × P))ᶜ := by
          ext w
          simp only [Set.mem_preimage, Set.mem_Ioi, hb_eq]
          by_cases hw : w = 0
          · subst hw
            simp only [↓reduceIte, map_zero, add_zero]
            split_ifs with hr0 <;> simp [hr0]
          · simp only [hw, ↓reduceIte, EReal.coe_add_top, Ne.lt_top hr, true_iff]
            split_ifs <;> simp [hw]
        rw [hset]
        split_ifs
        · exact isOpen_univ
        · exact isClosed_singleton.isOpen_compl
    · rw [hb_eq]
      by_cases hz'' : z'' = 0
      · subst hz''
        simp
      · simp only [hz'', ↓reduceIte, EReal.coe_add_top]
        exact le_top
    · constructor
      · intro heq
        rw [hb_eq] at heq
        by_cases hz'' : z'' = 0
        · subst hz''
          rw [mem_subdifferential_iff]
          refine ⟨by rw [hb_eq]; simp, by rw [hb_eq]; simp, fun w ↦ ?_⟩
          rw [hb_eq, hb_eq]
          simp only [↓reduceIte, add_zero, map_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
          simp
        · simp only [hz'', ↓reduceIte, EReal.coe_add_top] at heq
          exact absurd heq (EReal.coe_ne_top _).symm
      · intro hmem
        rw [mem_subdifferential_iff] at hmem
        by_cases hz'' : z'' = 0
        · rw [hb_eq]
          simp only [hz'', ↓reduceIte, add_zero]
        · exfalso
          rw [hb_eq] at hmem
          simp only [hz'', ↓reduceIte, EReal.coe_add_top] at hmem
          exact hmem.2.1 rfl
    · constructor
      · intro heq
        rw [hb_eq] at heq
        by_cases hz'' : z'' = 0
        · subst hz''
          rw [mem_subdifferential_iff]
          refine ⟨by rw [hb_eq]; simp, by rw [hb_eq]; simp, fun w ↦ ?_⟩
          rw [hb_eq, hb_eq]
          by_cases hw : w = 0
          · subst hw
            simp
          · simp only [hw, ↓reduceIte, EReal.coe_add_top]
            exact le_top
        · simp only [hz'', ↓reduceIte, EReal.coe_add_top] at heq
          exact absurd heq (EReal.coe_ne_top _).symm
      · intro hmem
        rw [mem_subdifferential_iff] at hmem
        by_cases hz'' : z'' = 0
        · rw [hb_eq]
          simp only [hz'', ↓reduceIte, add_zero]
        · exfalso
          rw [hb_eq] at hmem
          simp only [hz'', ↓reduceIte, EReal.coe_add_top] at hmem
          exact hmem.2.1 rfl
  refine ⟨hlik, fun z z' z'' ↦ ?_⟩
  change (if z'' = 0 then (1 : ℝ) else 0) ≤ maxLikelihood hPair.nondegenerate z' z''
  split_ifs with hz''
  · subst hz''
    simp [maxLikelihood_def]
  · exact (maxLikelihood_mem_Ioc hPair.nondegenerate z' z'').1.le

/-- For `pureHamiltonianLikelihood`, the gap set is the singleton `{0}`. -/
theorem gapSet_pureHamiltonianLikelihood
    {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q]
    [AddCommGroup P] [Module ℝ P] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B) (H : (Q × P) → ℝ → ℝ)
    (z : Q × P) (t : ℝ) :
    gapSet B H (dualitySymplecticForm hPair.nondegenerate).toBilinForm
      (pureHamiltonianLikelihood (Q := Q) (P := P)) z t = {0} := by
  ext z''
  rw [mem_gapSet_iff_likelihood_eq_one (B := B) (H := H)
    (d := (dualitySymplecticForm hPair.nondegenerate).toBilinForm)
    (fun w ↦ dualitySymplecticForm_continuous_left hPair w)
    (fun w ↦ dualitySymplecticForm_continuous_right hPair w)
    (isTemperedLikelihood_pureHamiltonianLikelihood hPair).1]
  simp only [pureHamiltonianLikelihood, Set.mem_singleton_iff]
  split_ifs with hz'' <;> simp [hz'']

/-- Solutions for `pureHamiltonianLikelihood` in real topological vector spaces are precisely
pure Hamiltonian curves (`η = 0`). -/
theorem isDissipativeSolution_pureHamiltonianLikelihood_iff
    {Q P : Type*}
    [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q] [ContinuousSMul ℝ Q]
    [AddCommGroup P] [Module ℝ P] [TopologicalSpace P] [ContinuousSMul ℝ P]
    (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (z₀ : Q × P) (T : ℝ) (c η : ℝ → Q × P) :
    IsDissipativeSolution B H pureHamiltonianLikelihood z₀ T c η ↔
      c 0 = z₀ ∧ IsHamiltonianCurve B H c (Set.Icc (0 : ℝ) T) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, η t = 0 := by
  rw [isHamiltonianCurve_iff_components, isDissipativeSolution_def]
  simp only [pureHamiltonianLikelihood]
  constructor
  · rintro ⟨hz₀, hderiv, hpi⟩
    have heta : ∀ t ∈ Set.Icc (0 : ℝ) T, η t = 0 := fun t ht ↦ by
      have ht' := hpi t ht
      split_ifs at ht' with h0
      · exact h0
      · norm_num at ht'
    refine ⟨hz₀, fun t ht ↦ ?_, heta⟩
    have hd := (hasDerivAt_prod_iff (f := c)
      (df := symplecticGradient B H (c t) t + η t) (t := t)).mp (hderiv t ht)
    simpa [symplecticGradient_apply, heta t ht] using hd
  · rintro ⟨hz₀, hcomp, heta⟩
    refine ⟨hz₀, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hprod := (hasDerivAt_prod_iff (f := c)
        (df := symplecticGradient B H (c t) t) (t := t)).mpr (by
          simpa [symplecticGradient_apply] using hcomp t ht)
      rwa [heta t ht, add_zero]
    · simp [heta t ht]

end PureHamiltonian

/-! ### Dominance of likelihoods -/

section Dominance

variable {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

/-- Likelihood `π₂` *dominates* `π₁` (`π₁ ≤ π₂` pointwise). -/
@[expose] def DominatesLikelihood (π₁ π₂ : (Q × P) → (Q × P) → (Q × P) → ℝ) : Prop :=
  ∀ z z' z'' : Q × P, π₁ z z' z'' ≤ π₂ z z' z''

/-- Dominance `π₁ ≤ π₂` is equivalent to the reversed inequality `b_ω^{π₂} ≤ b_ω^{π₁}` on
symplectic bipotentials. -/
theorem dominatesLikelihood_iff_sympBipotential_le
    [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    {π₁ π₂ : (Q × P) → (Q × P) → (Q × P) → ℝ} (hπ₂ : IsLikelihood π₂) :
    DominatesLikelihood π₁ π₂ ↔
      ∀ z z' z'' : Q × P,
        sympBipotential hB π₂ z z' z'' ≤ sympBipotential hB π₁ z z' z'' := by
  have hcancel : ∀ (a b : EReal) (r : ℝ), a + (r : EReal) ≤ b + (r : EReal) ↔ a ≤ b := by
    intro a b r
    refine ⟨fun h ↦ ?_, fun h ↦ add_le_add h le_rfl⟩
    induction a with
    | bot => exact bot_le
    | top =>
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot r)] at h
      cases b with
      | bot =>
        rw [EReal.bot_add] at h
        exact absurd h (not_le_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) le_top))
      | top => exact le_rfl
      | coe s =>
        rw [← EReal.coe_add] at h
        exact absurd h (not_le_of_gt (EReal.coe_lt_top _))
    | coe s =>
      cases b with
      | bot =>
        rw [EReal.bot_add, ← EReal.coe_add] at h
        exact absurd h (not_le_of_gt (EReal.bot_lt_coe _))
      | top => exact le_top
      | coe t =>
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
        exact EReal.coe_le_coe_iff.2 (by linarith)
  refine ⟨fun hdom z z' z'' ↦ ?_, fun hb z z' z'' ↦ ?_⟩
  · rw [sympBipotential_def, sympBipotential_def, infoContent3_def, infoContent3_def]
    refine add_le_add ?_ le_rfl
    by_cases h1 : π₁ z z' z'' ≤ 0
    · rw [infoContent_of_nonpos h1]
      exact le_top
    · have hp1 : 0 < π₁ z z' z'' := lt_of_not_ge h1
      have hp2 : 0 < π₂ z z' z'' := lt_of_lt_of_le hp1 (hdom z z' z'')
      rw [infoContent_of_pos hp1, infoContent_of_pos hp2, EReal.coe_le_coe_iff, neg_le_neg_iff]
      exact Real.log_le_log hp1 (hdom z z' z'')
  · have hbz := hb z z' z''
    rw [sympBipotential_def, sympBipotential_def, infoContent3_def, infoContent3_def,
      hcancel] at hbz
    by_cases h1 : π₁ z z' z'' ≤ 0
    · exact le_trans h1 (hπ₂.mem_Icc z z' z'').1
    · have hp1 : 0 < π₁ z z' z'' := lt_of_not_ge h1
      have h2_not : ¬ π₂ z z' z'' ≤ 0 := fun h2 ↦ by
        rw [infoContent_of_pos hp1, infoContent_of_nonpos h2] at hbz
        exact absurd hbz (not_le_of_gt (EReal.coe_lt_top _))
      have hp2 : 0 < π₂ z z' z'' := lt_of_not_ge h2_not
      rw [infoContent_of_pos hp1, infoContent_of_pos hp2, EReal.coe_le_coe_iff,
        neg_le_neg_iff] at hbz
      exact (Real.log_le_log_iff hp1 hp2).1 hbz

/-- Solution monotonicity under dominance: if `π₂` dominates `π₁`, every solution for `π₁` is also
a solution for `π₂`. -/
theorem isDissipativeSolution_of_dominatesLikelihood
    [TopologicalSpace Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [ContinuousSMul ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} {H : (Q × P) → ℝ → ℝ}
    {π₁ π₂ : (Q × P) → (Q × P) → (Q × P) → ℝ}
    (hπ₂ : IsLikelihood π₂) (hdom : DominatesLikelihood π₁ π₂)
    {z₀ : Q × P} {T : ℝ} {c η : ℝ → Q × P}
    (hsol : IsDissipativeSolution B H π₁ z₀ T c η) :
    IsDissipativeSolution B H π₂ z₀ T c η := by
  refine ⟨hsol.1, hsol.2.1, fun t ht ↦ le_antisymm ?_ ?_⟩
  · exact (hπ₂.mem_Icc _ _ _).2
  · rw [← hsol.2.2 t ht]
    exact hdom _ _ _

/-- Every solution for a tempered likelihood `π` is also a solution for `π_max`. -/
theorem isDissipativeSolution_maxLikelihood_of_tempered
    [TopologicalSpace Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [ContinuousSMul ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {π : (Q × P) → (Q × P) → (Q × P) → ℝ}
    (hπ : IsTemperedLikelihood hPair.nondegenerate π) {z₀ : Q × P} {T : ℝ} {c η : ℝ → Q × P}
    (hsol : IsDissipativeSolution B H π z₀ T c η) :
    IsDissipativeSolution B H (fun _ ↦ maxLikelihood hPair.nondegenerate) z₀ T c η :=
  isDissipativeSolution_of_dominatesLikelihood
    (isTemperedLikelihood_maxLikelihood hPair).1 hπ.2 hsol

/-- Every solution for a tempered likelihood `π` satisfies the dissipation inequality
`d/dt H(c(t), t) - ∂H/∂t(c(t), t) ≤ 0`. -/
theorem deriv_hamiltonian_sub_partialT_nonpos_of_tempered
    [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hPair : IsTopDualPair B)
    {H : (Q × P) → ℝ → ℝ} {U : Set ((Q × P) × ℝ)}
    (hH : LocallyConvex.ContDiffBastianiOn 1 (fun w : (Q × P) × ℝ ↦ H w.1 w.2) U)
    (hU : IsOpen U) {π : (Q × P) → (Q × P) → (Q × P) → ℝ}
    (hπ : IsTemperedLikelihood hPair.nondegenerate π) {z₀ : Q × P} {T : ℝ} {c dc η : ℝ → Q × P}
    (hdc : ∀ τ ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (dc τ) τ)
    (hsol : IsDissipativeSolution B H π z₀ T c η)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (htU : (c t, t) ∈ U) :
    deriv (fun τ : ℝ ↦ H (c τ) τ) t - partialT H (c t).1 (c t).2 t ≤ 0 :=
  deriv_hamiltonian_sub_partialT_nonpos_of_isDissipativeSolution hPair hH hU
    (isTemperedLikelihood_maxLikelihood hPair) hdc
    (isDissipativeSolution_maxLikelihood_of_tempered hPair hπ hsol) ht htU

end Dominance

end Papers.arxiv_2304_14158

end
