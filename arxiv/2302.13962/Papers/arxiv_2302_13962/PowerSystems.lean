module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kronqvist, Boda Li, Jan Rolfes, "A
   mixed-integer approximation of robust optimization problems with mixed-integer adjustments",
   arXiv:2302.13962, https://arxiv.org/abs/2302.13962v1, DOI:
   https://doi.org/10.1007/s11081-023-09843-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13962.PowerSystemsBridges
public import Papers.arxiv_2302_13962.PowerSystemsWitnesses

/-!
# Application to Smart Converters in Power Systems Networks

Umbrella module for Section 3 (`powersystems_theory.tex`) and Section 4.1
(`computational_results.tex`) of Jan Kronqvist, Boda Li, and Jan Rolfes, *"A mixed-integer
approximation of robust optimization problems with mixed-integer adjustments"*
(`arXiv:2302.13962v1`), re-exporting the power-system model, third-level LP duality, Lemma 1
(`lemma_betabounds_powerflow`), concrete matrix representations, Section 2 bridges, and
exactness/counterexample/5-bus witnesses, and establishing Corollary 1
(`Cor: linear_single_level_approximation`), Corollary 2 (`Cor: single_level_MIP`), and the joint
non-vacuity witness `nonvacuity_powerSystem`.

## Main results

- `Papers.arxiv_2302_13962.cor_linear_single_level_approximation`
- `Papers.arxiv_2302_13962.cor_linear_single_level_approximation_robustOpt`
- `Papers.arxiv_2302_13962.cor_single_level_MIP_worstCase`
- `Papers.arxiv_2302_13962.cor_single_level_MIP`
- `Papers.arxiv_2302_13962.nonvacuity_powerSystem`
-/

public section

namespace Papers.arxiv_2302_13962

open Matrix LinearProgramming Optimization

section Corollaries

variable {B L N_G N_DG N_S kΩ : Type*} {nT : ℕ}
variable [Fintype B] [Fintype L] [Fintype N_G] [Fintype N_DG] [Fintype N_S] [Fintype kΩ]
variable [DecidableEq B] [DecidableEq L] [DecidableEq N_G] [DecidableEq N_DG] [DecidableEq N_S]
variable [DecidableEq kΩ]
variable {rootBus : B} {genBus : N_G → B} {dgBus : N_DG → B} {storageBus : N_S → B}
variable {src dst : L → B} {reactance sMax : L → ℝ} {Pd : B → Fin nT → ℝ}
variable {PGmin PGmax PGplusMax PGminusMin : N_G → Fin nT → ℝ}
variable {Pforecast PdgMin Pplus : N_DG → Fin nT → ℝ} {R : ℝ}
variable {socMin socMax : N_S → Fin nT → ℝ} {socInit E : N_S → ℝ} {ΔT : ℝ}
variable {PchMin PchMax PdchMin PdchMax : N_S → Fin nT → ℝ}
variable {cG2 cG1 cG0 : N_G → Fin nT → ℝ} {pfl : Fin nT → ℝ}
variable {rPlus rMinus : N_G → Fin nT → ℝ} {psl : Fin nT → ℝ} {fPlus fMinus : N_DG → ℝ}
variable {AΩ : Matrix (N_DG × Fin nT) kΩ ℝ} {bΩ : kΩ → ℝ} {βMinus βPlus : N_DG × Fin nT → ℝ}
variable {PG : N_G → Fin nT → ℝ} {Pfl : Fin nT → ℝ} {y' : PowerY' N_G N_DG N_S L B nT → ℝ}
variable {Pdg : N_DG × Fin nT → ℝ} {uBetaPlus uBetaMinus : N_DG × Fin nT → ℝ} {uΩ : kΩ → ℝ}
variable {env1 env2 env3 env4 : N_DG × Fin nT → ℝ}

/-- **Corollary 1** (`Cor: linear_single_level_approximation`, `powersystems_theory.tex:191-212`):
any feasible solution of the single-level LP (21) bounds
`dayAheadObj + triLevelPowerLPWorstCaseValue` from above under Assumption 1, without extra
nonemptiness or boundedness assumptions. -/
theorem cor_linear_single_level_approximation
    (hReact : ∀ e : L, 0 < reactance e) (hE : ∀ s : N_S, 0 < E s)
    (hΩ_rep : ∀ PdgMax : N_DG → Fin nT → ℝ, PdgMax ∈ powerSystemAmbiguitySet Pplus Pforecast R ↔
      Function.uncurry PdgMax ∈ ambiguityPolytope AΩ (1 : Matrix kΩ kΩ ℝ) bΩ)
    (hAss : SatisfiesPowerLPAssumption1 rootBus genBus dgBus storageBus src dst reactance sMax Pd
      PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin Pplus R socMin socMax socInit E ΔT
      PchMin PchMax PdchMin PdchMax rPlus rMinus psl fPlus fMinus βMinus βPlus)
    (hLP : IsPowerSingleLevelLPFeasible Pd Pforecast PGmin PGmax
      (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
      (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus) (powerb rootBus Pd PGmin PGmax PGplusMax
      PGminusMin Pforecast PdgMin sMax socMin socMax socInit PG Pfl) AΩ (Function.uncurry PdgMin)
      (Function.uncurry Pplus) βMinus βPlus PG Pfl y' Pdg uBetaPlus uBetaMinus uΩ env1 env2 env3
      env4) :
    (dayAheadObj cG2 cG1 cG0 pfl PG Pfl : EReal) +
      triLevelPowerLPWorstCaseValue rootBus genBus dgBus storageBus src dst reactance sMax Pd PG
        PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin Pplus R socMin socMax socInit E ΔT
        PchMin PchMax PdchMin PdchMax rPlus rMinus psl fPlus fMinus ≤
      (powerSingleLevelObj cG2 cG1 cG0 pfl (powerc rPlus rMinus psl fPlus fMinus) bΩ
        (Function.uncurry PdgMin) (Function.uncurry Pplus) βMinus βPlus PG Pfl y' uBetaPlus
        uBetaMinus uΩ env1 env2 env3 env4 : EReal) := by
  have hDA := (isPowerSingleLevelLPFeasible_iff.mp hLP).2.2.2.2.2.2.2.2
  let G : ((N_G × Fin nT) ⊕ Fin nT → ℝ) → ℝ :=
    fun x ↦ dayAheadObj cG2 cG1 cG0 pfl (Function.curry (x ∘ Sum.inl)) (x ∘ Sum.inr)
  have hG : G (Sum.elim (Function.uncurry PG) Pfl) = dayAheadObj cG2 cG1 cG0 pfl PG Pfl := rfl
  let S : ℝ := powerSingleLevelObj cG2 cG1 cG0 pfl (powerc rPlus rMinus psl fPlus fMinus) bΩ
    (Function.uncurry PdgMin) (Function.uncurry Pplus) βMinus βPlus PG Pfl y' uBetaPlus uBetaMinus
    uΩ env1 env2 env3 env4
  refine le_trans (add_le_add le_rfl (iSup₂_le fun PdgMax hPdgMax ↦ ?_))
    (by rw [← EReal.coe_add, add_sub_cancel])
  let F : Set (IntraDaySchedule N_G N_DG N_S L B nT) :=
    {z | z.LPFeasible rootBus genBus dgBus storageBus src dst reactance sMax Pd PG PGmin PGmax
      PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax socMin socMax socInit E ΔT PchMin PchMax
      PdchMin PdchMax}
  by_cases hBdd : BddBelow ((fun z : IntraDaySchedule N_G N_DG N_S L B nT ↦
      z.obj rPlus rMinus psl Pfl fPlus fMinus) '' F)
  · by_cases hNe : F.Nonempty
    · have hThm := thm_linear_single_level_approximation_general (G := G)
        (satisfiesHAndBetaBounds_of_powerLPAssumption1 hReact hE hDA hΩ_rep hAss)
        (powerSystemAmbiguitySet_nonneg_of_rep hΩ_rep)
        (isSingleLevelMcCormickLPFeasible_of_powerSingleLevelLPFeasible hLP)
        ((hΩ_rep PdgMax).mp hPdgMax) (v := sInf ((fun z : IntraDaySchedule N_G N_DG N_S L B nT ↦
          z.obj rPlus rMinus psl Pfl fPlus fMinus) '' F)) fun yPrimal hyP ↦ by
          rw [← Sum.elim_comp_inl_inr yPrimal] at hyP ⊢
          have hyP' := (isPowerThirdLevelPrimalFeasible_iff_general _ _ _
            (Sum.elim (Function.uncurry PG) Pfl) (Function.uncurry PdgMax) (yPrimal ∘ Sum.inl)
            (yPrimal ∘ Sum.inr)).mpr hyP
          have hzF := (isPowerThirdLevelPrimalFeasible_power_iff_lpFeasible hReact hE _ _).mp hyP'
          rw [sum_elim_zero_dotProduct, ← intraDayOfPowerY'_obj_eq]
          exact csInf_le hBdd ⟨_, hzF, rfl⟩
      rw [hG, singleLevelMcCormickObj_eq_powerSingleLevelObj (hc := rfl)] at hThm
      exact iInf_coe_le_of_csInf_le F (fun z ↦ z.obj rPlus rMinus psl Pfl fPlus fMinus) hNe
        (by linarith)
    · exfalso
      have hThm := thm_linear_single_level_approximation_general (G := G)
        (satisfiesHAndBetaBounds_of_powerLPAssumption1 hReact hE hDA hΩ_rep hAss)
        (powerSystemAmbiguitySet_nonneg_of_rep hΩ_rep)
        (isSingleLevelMcCormickLPFeasible_of_powerSingleLevelLPFeasible hLP)
        ((hΩ_rep PdgMax).mp hPdgMax) (v := S - dayAheadObj cG2 cG1 cG0 pfl PG Pfl + 1)
        fun yPrimal hyP ↦ by
          rw [← Sum.elim_comp_inl_inr yPrimal] at hyP
          have hyP' := (isPowerThirdLevelPrimalFeasible_iff_general _ _ _
            (Sum.elim (Function.uncurry PG) Pfl) (Function.uncurry PdgMax) (yPrimal ∘ Sum.inl)
            (yPrimal ∘ Sum.inr)).mpr hyP
          have hzF := (isPowerThirdLevelPrimalFeasible_power_iff_lpFeasible hReact hE _ _).mp hyP'
          exact False.elim (hNe ⟨_, hzF⟩)
      rw [hG, singleLevelMcCormickObj_eq_powerSingleLevelObj (hc := rfl)] at hThm
      exact absurd hThm (by dsimp only [S]; linarith)
  · obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ :=
      not_bddBelow_iff.mp hBdd (S - dayAheadObj cG2 cG1 cG0 pfl PG Pfl)
    exact iInf₂_le_of_le z hz (EReal.coe_le_coe_iff.mpr hlt.le)

/-- **Corollary 1** (`Cor: linear_single_level_approximation`, full robust objective): every
feasible solution of the single-level LP (21) upper-bounds `triLevelPowerLPRobustOptValue` under
Assumption 1. -/
theorem cor_linear_single_level_approximation_robustOpt
    (hReact : ∀ e : L, 0 < reactance e) (hE : ∀ s : N_S, 0 < E s)
    (hΩ_rep : ∀ PdgMax : N_DG → Fin nT → ℝ, PdgMax ∈ powerSystemAmbiguitySet Pplus Pforecast R ↔
      Function.uncurry PdgMax ∈ ambiguityPolytope AΩ (1 : Matrix kΩ kΩ ℝ) bΩ)
    (hAss : SatisfiesPowerLPAssumption1 rootBus genBus dgBus storageBus src dst reactance sMax Pd
      PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin Pplus R socMin socMax socInit E ΔT
      PchMin PchMax PdchMin PdchMax rPlus rMinus psl fPlus fMinus βMinus βPlus)
    (hLP : IsPowerSingleLevelLPFeasible Pd Pforecast PGmin PGmax
      (powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax)
      (poweraDG (L := L) (N_G := N_G) (N_S := N_S) dgBus) (powerb rootBus Pd PGmin PGmax PGplusMax
      PGminusMin Pforecast PdgMin sMax socMin socMax socInit PG Pfl) AΩ (Function.uncurry PdgMin)
      (Function.uncurry Pplus) βMinus βPlus PG Pfl y' Pdg uBetaPlus uBetaMinus uΩ env1 env2 env3
      env4) :
    triLevelPowerLPRobustOptValue rootBus genBus dgBus storageBus src dst reactance sMax Pd PGmin
        PGmax PGplusMax PGminusMin Pforecast PdgMin Pplus R socMin socMax socInit E ΔT PchMin
        PchMax PdchMin PdchMax cG2 cG1 cG0 pfl rPlus rMinus psl fPlus fMinus ≤
      (powerSingleLevelObj cG2 cG1 cG0 pfl (powerc rPlus rMinus psl fPlus fMinus) bΩ
        (Function.uncurry PdgMin) (Function.uncurry Pplus) βMinus βPlus PG Pfl y' uBetaPlus
        uBetaMinus uΩ env1 env2 env3 env4 : EReal) := by
  have hDA : (PG, Pfl) ∈ dayAheadFeasibleSet Pd Pforecast PGmin PGmax :=
    (mem_dayAheadFeasibleSet_iff).mpr (isPowerSingleLevelLPFeasible_iff.mp hLP).2.2.2.2.2.2.2.2
  exact iInf₂_le_of_le (PG, Pfl) hDA
    (cor_linear_single_level_approximation hReact hE hΩ_rep hAss hLP)

/-- **Corollary 2** (fixed-$(P_G, P_{fl})$ worst-case upper bound,
`powersystems_theory.tex:251-275`): any feasible solution of the single-level MIP (24) whose binary
slice satisfies Assumption 1 bounds `dayAheadObj + triLevelPowerWorstCaseValue` from above,
without extra slice nonemptiness or boundedness assumptions. -/
theorem cor_single_level_MIP_worstCase
    (hReact : ∀ e : L, 0 < reactance e) (hE : ∀ s : N_S, 0 < E s)
    (hΩ_rep : ∀ PdgMax : N_DG → Fin nT → ℝ, PdgMax ∈ powerSystemAmbiguitySet Pplus Pforecast R ↔
      Function.uncurry PdgMax ∈ ambiguityPolytope AΩ (1 : Matrix kΩ kΩ ℝ) bΩ)
    (hMIP : IsPowerSingleLevelMIPFeasible Pd Pforecast PGmin PGmax (powerA' rootBus genBus
      storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax) (poweraDG (L := L)
      (N_G := N_G) (N_S := N_S) dgBus) (powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin
      Pforecast PdgMin sMax socMin socMax socInit PG Pfl) AΩ (Function.uncurry PdgMin)
      (Function.uncurry Pplus) βMinus βPlus powerProjμch powerProjμdch PG Pfl y' Pdg uBetaPlus
      uBetaMinus uΩ env1 env2 env3 env4)
    (hAss : SatisfiesPowerMIPAssumption1 rootBus genBus dgBus storageBus src dst reactance sMax Pd
      PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin Pplus R socMin socMax socInit E ΔT
      PchMin PchMax PdchMin PdchMax rPlus rMinus psl fPlus fMinus βMinus βPlus (y' ∘ Sum.inr)) :
    (dayAheadObj cG2 cG1 cG0 pfl PG Pfl : EReal) + triLevelPowerWorstCaseValue rootBus genBus dgBus
        storageBus src dst reactance sMax Pd PG PGmin PGmax PGplusMax PGminusMin Pfl Pforecast
        PdgMin Pplus R socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax rPlus rMinus psl
        fPlus fMinus ≤
      (powerSingleLevelObj cG2 cG1 cG0 pfl (powerc rPlus rMinus psl fPlus fMinus) bΩ
        (Function.uncurry PdgMin) (Function.uncurry Pplus) βMinus βPlus PG Pfl y' uBetaPlus
        uBetaMinus uΩ env1 env2 env3 env4 : EReal) := by
  have hDA := (isPowerSingleLevelLPFeasible_iff.mp
    (isPowerSingleLevelMIPFeasible_iff.mp hMIP).1).2.2.2.2.2.2.2.2
  have hBin : IsBinaryVec (y' ∘ Sum.inr) := by
    rw [isBinaryVec_iff]; rintro (st | st) <;>
      [exact ((isPowerSingleLevelMIPFeasible_iff.mp hMIP).2 st).1;
       exact ((isPowerSingleLevelMIPFeasible_iff.mp hMIP).2 st).2]
  let G : ((N_G × Fin nT) ⊕ Fin nT → ℝ) → ℝ :=
    fun x ↦ dayAheadObj cG2 cG1 cG0 pfl (Function.curry (x ∘ Sum.inl)) (x ∘ Sum.inr)
  have hG : G (Sum.elim (Function.uncurry PG) Pfl) = dayAheadObj cG2 cG1 cG0 pfl PG Pfl := rfl
  let S : ℝ := powerSingleLevelObj cG2 cG1 cG0 pfl (powerc rPlus rMinus psl fPlus fMinus) bΩ
    (Function.uncurry PdgMin) (Function.uncurry Pplus) βMinus βPlus PG Pfl y' uBetaPlus uBetaMinus
    uΩ env1 env2 env3 env4
  have hObjEq :
      singleLevelMcCormickObj G βMinus βPlus bΩ (powerSec2c rPlus rMinus psl fPlus fMinus)
          (Function.uncurry PdgMin) (Function.uncurry Pplus)
          (Sum.elim (Function.uncurry PG) Pfl) (powerSec2Y y' Pdg) uBetaPlus uBetaMinus uΩ
          (Matrix.diagonal env1) (Matrix.diagonal env2) (Matrix.diagonal env3)
          (Matrix.diagonal env4) = S := by
    have hBase := singleLevelMcCormickObj_eq_powerSingleLevelObj cG2 cG1 cG0 pfl rPlus rMinus psl
      fPlus fMinus bΩ (Function.uncurry PdgMin) (Function.uncurry Pplus) βMinus βPlus PG Pfl y'
      uBetaPlus uBetaMinus uΩ env1 env2 env3 env4 _ Pdg rfl
    rw [singleLevelMcCormickObj_apply, secondLevelMcCormickDualObj_apply] at hBase ⊢
    rw [powerSec2c_dotProduct_powerSec2Y]
    rw [sum_elim_zero_dotProduct] at hBase
    exact hBase
  refine le_trans (add_le_add le_rfl (iSup₂_le fun PdgMax hPdgMax ↦ ?_))
    (by rw [← EReal.coe_add, add_sub_cancel])
  let F_slice : Set (IntraDaySchedule N_G N_DG N_S L B nT) :=
    {z | z.Feasible rootBus genBus dgBus storageBus src dst reactance sMax Pd PG PGmin PGmax
        PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax socMin socMax socInit E ΔT PchMin PchMax
        PdchMin PdchMax ∧
      ∀ s t, z.μch s t = y' (powerProjμch (s, t)) ∧ z.μdch s t = y' (powerProjμdch (s, t))}
  have hAssSec2 := satisfiesHAndBetaBounds_of_powerMIPAssumption1 hReact hE hDA hBin hΩ_rep hAss
  have hMIPSec2 := isSingleLevelMIPFeasible_of_powerSingleLevelMIPFeasible hMIP
  by_cases hBdd : BddBelow ((fun z : IntraDaySchedule N_G N_DG N_S L B nT ↦
      z.obj rPlus rMinus psl Pfl fPlus fMinus) '' F_slice)
  · by_cases hNe : F_slice.Nonempty
    · let v : ℝ := sInf ((fun z : IntraDaySchedule N_G N_DG N_S L B nT ↦
        z.obj rPlus rMinus psl Pfl fPlus fMinus) '' F_slice)
      have hThm := (thm_single_level_MIP_general (G := G) (v := v) hMIPSec2 hAssSec2
        (powerSystemAmbiguitySet_nonneg_of_rep hΩ_rep)
        ((hΩ_rep PdgMax).mp hPdgMax)).1 fun yPrimal hyP ↦ by
          rw [mem_weaklyConnectedFixedSlice_powerSec2_iff hReact hE] at hyP
          rw [powerSec2Y_eq yPrimal, powerSec2c_dotProduct_powerSec2Y, ← intraDayOfPowerY'_obj_eq]
          refine csInf_le hBdd ⟨_, ⟨hyP.1, fun s t ↦ ?_⟩, rfl⟩
          exact ⟨congrFun hyP.2 (Sum.inl (s, t)), congrFun hyP.2 (Sum.inr (s, t))⟩
      rw [hObjEq, hG] at hThm
      exact le_trans (le_iInf₂ fun z hz ↦ iInf₂_le z hz.1)
        (iInf_coe_le_of_csInf_le F_slice (fun z ↦ z.obj rPlus rMinus psl Pfl fPlus fMinus) hNe
          (by linarith))
    · exfalso
      have hThm := (thm_single_level_MIP_general (G := G)
        (v := S - dayAheadObj cG2 cG1 cG0 pfl PG Pfl + 1) hMIPSec2 hAssSec2
        (powerSystemAmbiguitySet_nonneg_of_rep hΩ_rep)
        ((hΩ_rep PdgMax).mp hPdgMax)).1 fun yPrimal hyP ↦ by
          rw [mem_weaklyConnectedFixedSlice_powerSec2_iff hReact hE] at hyP
          exact False.elim (hNe ⟨_, ⟨hyP.1, fun s t ↦
            ⟨congrFun hyP.2 (Sum.inl (s, t)), congrFun hyP.2 (Sum.inr (s, t))⟩⟩⟩)
      rw [hObjEq, hG] at hThm
      exact absurd hThm (by dsimp only [S]; linarith)
  · obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ :=
      not_bddBelow_iff.mp hBdd (S - dayAheadObj cG2 cG1 cG0 pfl PG Pfl)
    exact iInf₂_le_of_le z hz.1 (EReal.coe_le_coe_iff.mpr hlt.le)

/-- **Corollary 2** (`Cor: single_level_MIP`, `powersystems_theory.tex:251-275`): every feasible
solution of the single-level MIP (24) whose binary slice satisfies Assumption 1 upper-bounds
`triLevelPowerRobustOptValue` without extra slice nonemptiness or boundedness assumptions. -/
theorem cor_single_level_MIP
    (hReact : ∀ e : L, 0 < reactance e) (hE : ∀ s : N_S, 0 < E s)
    (hΩ_rep : ∀ PdgMax : N_DG → Fin nT → ℝ, PdgMax ∈ powerSystemAmbiguitySet Pplus Pforecast R ↔
      Function.uncurry PdgMax ∈ ambiguityPolytope AΩ (1 : Matrix kΩ kΩ ℝ) bΩ)
    (hMIP : IsPowerSingleLevelMIPFeasible Pd Pforecast PGmin PGmax (powerA' rootBus genBus
      storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax) (poweraDG (L := L)
      (N_G := N_G) (N_S := N_S) dgBus) (powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin
      Pforecast PdgMin sMax socMin socMax socInit PG Pfl) AΩ (Function.uncurry PdgMin)
      (Function.uncurry Pplus) βMinus βPlus powerProjμch powerProjμdch PG Pfl y' Pdg uBetaPlus
      uBetaMinus uΩ env1 env2 env3 env4)
    (hAss : SatisfiesPowerMIPAssumption1 rootBus genBus dgBus storageBus src dst reactance sMax Pd
      PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin Pplus R socMin socMax socInit E ΔT
      PchMin PchMax PdchMin PdchMax rPlus rMinus psl fPlus fMinus βMinus βPlus (y' ∘ Sum.inr)) :
    triLevelPowerRobustOptValue rootBus genBus dgBus storageBus src dst reactance sMax Pd PGmin
        PGmax PGplusMax PGminusMin Pforecast PdgMin Pplus R socMin socMax socInit E ΔT PchMin
        PchMax PdchMin PdchMax cG2 cG1 cG0 pfl rPlus rMinus psl fPlus fMinus ≤
      (powerSingleLevelObj cG2 cG1 cG0 pfl (powerc rPlus rMinus psl fPlus fMinus) bΩ
        (Function.uncurry PdgMin) (Function.uncurry Pplus) βMinus βPlus PG Pfl y' uBetaPlus
        uBetaMinus uΩ env1 env2 env3 env4 : EReal) := by
  have hDA : (PG, Pfl) ∈ dayAheadFeasibleSet Pd Pforecast PGmin PGmax :=
    (mem_dayAheadFeasibleSet_iff).mpr (isPowerSingleLevelLPFeasible_iff.mp
      (isPowerSingleLevelMIPFeasible_iff.mp hMIP).1).2.2.2.2.2.2.2.2
  exact iInf₂_le_of_le (PG, Pfl) hDA
    (cor_single_level_MIP_worstCase hReact hE hΩ_rep hMIP hAss)

end Corollaries

section Nonvacuity

/-- Unconditional non-degenerate joint witness for Section 3: a 2-bus power network with
conventional generator and DG at root bus `0`, battery storage at bus `1`, positive line reactance,
non-degenerate ambiguity set $\Omega = [1/2, 2]$ ($R = 1/2$), and strictly distinct Lemma 1 dual
bounds $\beta^- = 2 < 3 = \beta^+$, simultaneously witnessing `IsDayAheadFeasible`,
`powerSystemAmbiguitySet`, `IntraDaySchedule.Feasible`, `IsPowerThirdLevelPrimalFeasible`,
`IsPowerThirdLevelDualOptimal`, `SatisfiesPowerLPAssumption1`, `SatisfiesPowerMIPAssumption1`,
`IsPowerSingleLevelLPFeasible`, `IsPowerSingleLevelMIPFeasible`, `lemma_betabounds_powerflow`,
`powerThirdLevelDual_rootBus_bounds_of_zeroGap`, `cor_linear_single_level_approximation`, and
`cor_single_level_MIP`. -/
theorem nonvacuity_powerSystem :
    let rootBus : Fin 2 := 0
    let genBus : Unit → Fin 2 := fun _ ↦ 0
    let dgBus : Unit → Fin 2 := fun _ ↦ 0
    let storageBus : Unit → Fin 2 := fun _ ↦ 1
    let src : Unit → Fin 2 := fun _ ↦ 0
    let dst : Unit → Fin 2 := fun _ ↦ 1
    let reactance : Unit → ℝ := fun _ ↦ 1
    let sMax : Unit → ℝ := fun _ ↦ 10
    let Pd : Fin 2 → Fin 1 → ℝ := fun b _ ↦ if b = 0 then 1 else 2
    let PGmin : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
    let PGmax : Unit → Fin 1 → ℝ := fun _ _ ↦ 5
    let PGplusMax : Unit → Fin 1 → ℝ := fun _ _ ↦ 4
    let PGminusMin : Unit → Fin 1 → ℝ := fun _ _ ↦ -1
    let Pforecast : Unit → Fin 1 → ℝ := fun _ _ ↦ 1
    let PdgMin : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
    let Pplus : Unit → Fin 1 → ℝ := fun _ _ ↦ 2
    let R : ℝ := 1 / 2
    let socMin : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
    let socMax : Unit → Fin 1 → ℝ := fun _ _ ↦ 10
    let socInit : Unit → ℝ := fun _ ↦ 5
    let E : Unit → ℝ := fun _ ↦ 1
    let ΔT : ℝ := 1
    let PchMin : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
    let PchMax : Unit → Fin 1 → ℝ := fun _ _ ↦ 5
    let PdchMin : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
    let PdchMax : Unit → Fin 1 → ℝ := fun _ _ ↦ 5
    let rPlus : Unit → Fin 1 → ℝ := fun _ _ ↦ 4
    let rMinus : Unit → Fin 1 → ℝ := fun _ _ ↦ 2
    let psl : Fin 1 → ℝ := fun _ ↦ 3
    let fPlus : Unit → ℝ := fun _ ↦ 1
    let fMinus : Unit → ℝ := fun _ ↦ 1
    let βMinus : Unit × Fin 1 → ℝ := fun it ↦ powerBetaLowerBound psl fPlus it.1 it.2
    let βPlus : Unit × Fin 1 → ℝ := fun it ↦ powerBetaUpperBound rPlus rMinus psl fPlus fMinus
      it.1 it.2
    let cG2 : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
    let cG1 : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
    let cG0 : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
    let pfl : Fin 1 → ℝ := fun _ ↦ 0
    let PG : Unit → Fin 1 → ℝ := fun _ _ ↦ 1
    let Pfl : Fin 1 → ℝ := fun _ ↦ 1
    let PdgMaxReal : Unit → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    let AΩ := powerAmbiguityAΩ (N_DG := Unit) (T := Fin 1)
    let bΩ := powerAmbiguitybΩ Pplus Pforecast R
    let zWit : IntraDaySchedule Unit Unit Unit Unit (Fin 2) 1 :=
      { PGreg := fun _ _ ↦ 1
        PGplus := fun _ _ ↦ 0
        PGminus := fun _ _ ↦ 0
        Pdg := fun _ _ ↦ 1 / 2
        PdgPlus := fun _ _ ↦ 0
        PdgMinus := fun _ _ ↦ -1 / 2
        Psl := fun _ ↦ -7 / 2
        Pch := fun _ _ ↦ 0
        Pdch := fun _ _ ↦ 5
        soc := fun _ _ ↦ 0
        μch := fun _ _ ↦ 0
        μdch := fun _ _ ↦ 1
        pBranch := fun _ _ ↦ -3
        θ := fun b _ ↦ if b = 0 then 0 else 3 }
    let A' := powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin
      PdchMax
    let aDG := poweraDG (L := Unit) (N_G := Unit) (N_S := Unit) dgBus
    let b := powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin
      socMax socInit PG Pfl
    let c := powerc rPlus rMinus psl fPlus fMinus
    let αStar : PowerRow (Fin 2) Unit Unit Unit Unit 1 → ℝ := fun r ↦ match r with
      | .eq11e true 0 => 3
      | .bnd12a false () 0 => 1
      | .bnd12b true () 0 => 1
      | .eq11c true () 0 => 2
      | .eq15b false () 0 => 3
      | .bnd15a false () 0 => 3
      | _ => 0
    let βDGStar : Unit × Fin 1 → ℝ := fun _ ↦ 2
    let y' := powerY'OfIntraDay zWit Pfl
    let Pdg : Unit × Fin 1 → ℝ := fun _ ↦ 1 / 2
    let uBetaPlus : Unit × Fin 1 → ℝ := fun _ ↦ 1 / 2
    let uBetaMinus : Unit × Fin 1 → ℝ := 0
    let uΩ : (Unit × Fin 1) ⊕ (Unit × Fin 1) ⊕ Fin 1 → ℝ := 0
    let env1 : Unit × Fin 1 → ℝ := 0
    let env2 : Unit × Fin 1 → ℝ := 0
    let env3 : Unit × Fin 1 → ℝ := 0
    let env4 : Unit × Fin 1 → ℝ := 0
    IsDayAheadFeasible Pd Pforecast PGmin PGmax PG Pfl ∧
      PdgMaxReal ∈ powerSystemAmbiguitySet Pplus Pforecast R ∧
      zWit.Feasible rootBus genBus dgBus storageBus src dst reactance sMax Pd PG PGmin PGmax
        PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMaxReal socMin socMax socInit E ΔT PchMin
        PchMax PdchMin PdchMax ∧
      IsPowerThirdLevelPrimalFeasible A' aDG b (Function.uncurry PdgMaxReal) y' Pdg ∧
      IsPowerThirdLevelDualOptimal A' aDG b c (Function.uncurry PdgMaxReal) αStar βDGStar ∧
      SatisfiesPowerLPAssumption1 rootBus genBus dgBus storageBus src dst reactance sMax Pd PGmin
        PGmax PGplusMax PGminusMin Pforecast PdgMin Pplus R socMin socMax socInit E ΔT PchMin
        PchMax PdchMin PdchMax rPlus rMinus psl fPlus fMinus βMinus βPlus ∧
      SatisfiesPowerMIPAssumption1 rootBus genBus dgBus storageBus src dst reactance sMax Pd PGmin
        PGmax PGplusMax PGminusMin Pforecast PdgMin Pplus R socMin socMax socInit E ΔT PchMin
        PchMax PdchMin PdchMax rPlus rMinus psl fPlus fMinus βMinus βPlus (y' ∘ Sum.inr) ∧
      IsPowerSingleLevelLPFeasible Pd Pforecast PGmin PGmax A' aDG b AΩ (Function.uncurry PdgMin)
        (Function.uncurry Pplus) βMinus βPlus PG Pfl y' Pdg uBetaPlus uBetaMinus uΩ env1 env2 env3
        env4 ∧
      IsPowerSingleLevelMIPFeasible Pd Pforecast PGmin PGmax A' aDG b AΩ (Function.uncurry PdgMin)
        (Function.uncurry Pplus) βMinus βPlus powerProjμch powerProjμdch PG Pfl y' Pdg uBetaPlus
        uBetaMinus uΩ env1 env2 env3 env4 ∧
      ((∀ (α : PowerRow (Fin 2) Unit Unit Unit Unit 1 → ℝ) (βDG : Unit × Fin 1 → ℝ),
          IsPowerThirdLevelDualFeasible A' aDG c α βDG →
          powerBetaLowerBound psl fPlus () 0 ≤ βDG ((), 0)) ∧
        ∀ (α : PowerRow (Fin 2) Unit Unit Unit Unit 1 → ℝ) (βDG γ : Unit × Fin 1 → ℝ),
          IsPenalizedPowerDualFeasible A' aDG c βPlus α βDG γ →
          powerBetaLowerBound psl fPlus () 0 ≤ βDG ((), 0) ∧
            βDG ((), 0) ≤ powerBetaUpperBound rPlus rMinus psl fPlus fMinus () 0) ∧
      (powerBetaLowerBound psl fPlus () 0 ≤ βDGStar ((), 0) ∧
        βDGStar ((), 0) ≤ powerBetaUpperBound rPlus rMinus psl fPlus fMinus () 0) ∧
      (dayAheadObj cG2 cG1 cG0 pfl PG Pfl : EReal) +
        triLevelPowerLPWorstCaseValue rootBus genBus dgBus storageBus src dst reactance sMax Pd PG
          PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin Pplus R socMin socMax socInit E ΔT
          PchMin PchMax PdchMin PdchMax rPlus rMinus psl fPlus fMinus ≤
        (powerSingleLevelObj cG2 cG1 cG0 pfl c bΩ (Function.uncurry PdgMin)
          (Function.uncurry Pplus) βMinus βPlus PG Pfl y' uBetaPlus uBetaMinus uΩ env1 env2 env3
          env4 : EReal) ∧
      triLevelPowerRobustOptValue rootBus genBus dgBus storageBus src dst reactance sMax Pd PGmin
          PGmax PGplusMax PGminusMin Pforecast PdgMin Pplus R socMin socMax socInit E ΔT PchMin
          PchMax PdchMin PdchMax cG2 cG1 cG0 pfl rPlus rMinus psl fPlus fMinus ≤
        (powerSingleLevelObj cG2 cG1 cG0 pfl c bΩ (Function.uncurry PdgMin)
          (Function.uncurry Pplus) βMinus βPlus PG Pfl y' uBetaPlus uBetaMinus uΩ env1 env2 env3
          env4 : EReal) := by
  intro rootBus genBus dgBus storageBus src dst reactance sMax Pd PGmin PGmax PGplusMax
    PGminusMin Pforecast PdgMin Pplus R socMin socMax socInit E ΔT PchMin PchMax PdchMin PdchMax
    rPlus rMinus psl fPlus fMinus βMinus βPlus cG2 cG1 cG0 pfl PG Pfl PdgMaxReal AΩ bΩ zWit A'
    aDG b c αStar βDGStar y' Pdg uBetaPlus uBetaMinus uΩ env1 env2 env3 env4
  have hFin1Def : (default : Fin 1) = 0 := rfl
  have hUnitDef : PUnit.unit = () := rfl
  have hReact : ∀ e : Unit, 0 < reactance e := fun _ ↦ zero_lt_one
  have hE : ∀ s : Unit, 0 < E s := fun _ ↦ zero_lt_one
  have hDA : IsDayAheadFeasible Pd Pforecast PGmin PGmax PG Pfl := by
    rw [isDayAheadFeasible_iff]
    refine ⟨fun t ↦ ?_, fun _ _ ↦ by norm_num [PGmin, PG, PGmax]⟩
    obtain rfl : t = 0 := Subsingleton.elim t 0
    simp [Pfl, Pd, PG, Pforecast]
    norm_num
  have hPdgMaxMem : PdgMaxReal ∈ powerSystemAmbiguitySet Pplus Pforecast R := by
    rw [mem_powerSystemAmbiguitySet_iff, isPowerSystemAmbiguityMember_iff]
    refine ⟨fun _ _ ↦ by norm_num [PdgMaxReal, Pplus], fun t ↦ ?_⟩
    obtain rfl : t = 0 := Subsingleton.elim t 0
    simp [R, Pforecast, PdgMaxReal]
  let zOpt : (Unit → Fin 1 → ℝ) → (Fin 1 → ℝ) → (Unit → Fin 1 → ℝ) →
      IntraDaySchedule Unit Unit Unit Unit (Fin 2) 1 := fun PG' Pfl' PdgMax' ↦
    { PGreg := PG'
      PGplus := fun _ _ ↦ 0
      PGminus := fun _ _ ↦ 0
      Pdg := PdgMax'
      PdgPlus := fun i t ↦ max (PdgMax' i t - 1) 0
      PdgMinus := fun i t ↦ min (PdgMax' i t - 1) 0
      Psl := fun t ↦ Pfl' t - (PdgMax' () t - 1) - 5
      Pch := fun _ _ ↦ 0
      Pdch := fun _ _ ↦ 5
      soc := fun _ _ ↦ 0
      μch := fun _ _ ↦ 0
      μdch := fun _ _ ↦ 1
      pBranch := fun _ _ ↦ -3
      θ := fun b _ ↦ if b = 0 then 0 else 3 }
  have hzOpt : ∀ (PG' : Unit → Fin 1 → ℝ) (Pfl' : Fin 1 → ℝ),
      (PG', Pfl') ∈ dayAheadFeasibleSet Pd Pforecast PGmin PGmax →
      ∀ PdgMax' ∈ powerSystemAmbiguitySet Pplus Pforecast R,
      (zOpt PG' Pfl' PdgMax').Feasible rootBus genBus dgBus storageBus src dst reactance sMax Pd
          PG' PGmin PGmax PGplusMax PGminusMin Pfl' Pforecast PdgMin PdgMax' socMin socMax socInit
          E ΔT PchMin PchMax PdchMin PdchMax ∧
        (zOpt PG' Pfl' PdgMax').obj rPlus rMinus psl Pfl' fPlus fMinus =
          -13 - 2 * PdgMax' () 0 := by
    intro PG' Pfl' hDA' PdgMax' hMem
    rw [mem_dayAheadFeasibleSet_iff, isDayAheadFeasible_iff] at hDA'
    rw [mem_powerSystemAmbiguitySet_iff, isPowerSystemAmbiguityMember_iff] at hMem
    have hPfl' : Pfl' 0 = 2 - PG' () 0 := by
      have h0 := hDA'.1 0
      simp only [Fin.sum_univ_two, Fin.isValue, Pd, ↓reduceIte, one_ne_zero, Fintype.sum_unique,
        PUnit.default_eq_unit, hUnitDef, Pforecast] at h0
      linarith
    have hMaxMin : ∀ a : ℝ, max a 0 + min a 0 = a := fun a ↦ by
      rcases le_total a 0 with ha | ha
      · rw [max_eq_right ha, min_eq_left ha, zero_add]
      · rw [max_eq_left ha, min_eq_right ha, add_zero]
    refine ⟨?_, ?_⟩
    · rw [IntraDaySchedule.feasible_iff, isIntraDayFeasible_iff,
        satisfiesGenAndDGOutputConstraints_iff, satisfiesOperationConstraints_iff,
        satisfiesDCPowerFlowConstraints_iff, satisfiesBranchThermalConstraints_iff,
        satisfiesStorageConstraints_iff]
      refine ⟨⟨fun _ _ ↦ by simp [zOpt], fun g t ↦ hDA'.2 g t,
        fun i t ↦ by dsimp only [zOpt, Pforecast]; linarith [hMaxMin (PdgMax' i t - 1)],
        fun i t ↦ ⟨(hMem.1 i t).1, le_rfl⟩, fun t ↦ ?_⟩,
        ⟨fun _ _ ↦ by norm_num [zOpt, PGplusMax], fun _ _ ↦ by norm_num [zOpt, PGminusMin],
          fun _ _ ↦ le_max_right _ _, fun _ _ ↦ min_le_right _ _⟩,
        ⟨fun k hk t ↦ ?_, fun t ↦ ?_, fun _ ↦ ⟨zero_lt_one, fun _ ↦ by norm_num [zOpt, reactance,
          src, dst]⟩⟩,
        fun _ _ ↦ by norm_num [zOpt, sMax],
        ⟨hE, fun _ _ ↦ by norm_num [zOpt, socMin, socMax], fun _ t ↦ ?_,
          fun _ _ ↦ by norm_num [zOpt], fun _ _ ↦ ⟨Or.inl rfl, Or.inr rfl⟩,
          fun _ _ ↦ by norm_num [zOpt, PchMin, PchMax],
          fun _ _ ↦ by norm_num [zOpt, PdchMin, PdchMax], fun _ _ ↦ by norm_num [zOpt]⟩⟩
      · obtain rfl : t = 0 := Subsingleton.elim t 0
        simp only [zOpt, Fintype.sum_unique, PUnit.default_eq_unit, hUnitDef, hMaxMin,
          add_zero, neg_zero, sub_zero]
        ring
      · fin_cases k
        · exact absurd rfl hk
        · obtain rfl : t = 0 := Subsingleton.elim t 0
          simp [zOpt, genBus, dgBus, storageBus, Pd, nodalNetOutflow_apply, src, dst]
          norm_num
      · obtain rfl : t = 0 := Subsingleton.elim t 0
        simp [zOpt, genBus, dgBus, storageBus, Pd, nodalNetOutflow_apply, src, dst, rootBus]
        linarith
      · obtain rfl : t = 0 := Subsingleton.elim t 0
        dsimp only [zOpt]
        rw [storagePrevSoc_def]
        simp [socInit, E, ΔT]
    · simp only [IntraDaySchedule.obj_apply, intraDayObj_apply, Fintype.sum_unique,
        PUnit.default_eq_unit, hFin1Def, hUnitDef, zOpt, mul_zero, add_zero, zero_add, psl, fPlus,
        fMinus, one_mul, hMaxMin]
      ring
  have hzWitEq : zWit = zOpt PG Pfl PdgMaxReal := by
    ext ⟨i, t⟩ <;> simp [zWit, zOpt, PG, Pfl, PdgMaxReal] <;> norm_num
  have hzWitFeas : zWit.Feasible rootBus genBus dgBus storageBus src dst reactance sMax Pd PG PGmin
      PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMaxReal socMin socMax socInit E ΔT PchMin
      PchMax PdchMin PdchMax := by
    rw [hzWitEq]
    exact (hzOpt PG Pfl (mem_dayAheadFeasibleSet_iff.mpr hDA) PdgMaxReal hPdgMaxMem).1
  have hzWitObj : zWit.obj rPlus rMinus psl Pfl fPlus fMinus = -14 := by
    rw [hzWitEq, (hzOpt PG Pfl (mem_dayAheadFeasibleSet_iff.mpr hDA) PdgMaxReal hPdgMaxMem).2]
    norm_num [PdgMaxReal]
  have hPrimalFeas : IsPowerThirdLevelPrimalFeasible A' aDG b (Function.uncurry PdgMaxReal)
      y' Pdg := by
    have hPdgEq : Pdg = Function.uncurry zWit.Pdg := rfl
    rw [hPdgEq]
    exact (isPowerThirdLevelPrimalFeasible_powerY'OfIntraDay_iff_lpFeasible hReact hE zWit).mpr
      (IntraDaySchedule.lpFeasible_iff.mpr
        (IntraDaySchedule.feasible_iff.mp hzWitFeas).to_isIntraDayLPFeasible)
  have hSumα : ∀ f : PowerRow (Fin 2) Unit Unit Unit Unit 1 → ℝ,
      (∑ r : PowerRow (Fin 2) Unit Unit Unit Unit 1, f r * αStar r) =
        3 * f (.eq11e true 0) + f (.bnd12a false () 0) + f (.bnd12b true () 0) +
          2 * f (.eq11c true () 0) + 3 * f (.eq15b false () 0) + 3 * f (.bnd15a false () 0) := by
    intro f
    rw [sum_powerRow]
    simp only [Fintype.sum_bool, Fintype.sum_unique, Fin.sum_univ_two, PUnit.default_eq_unit,
      hFin1Def, hUnitDef, Fin.isValue, αStar]
    norm_num
    ring
  have hDualFeas : IsPowerThirdLevelDualFeasible A' aDG c αStar βDGStar := by
    rw [isPowerThirdLevelDualFeasible_iff]
    refine ⟨?_, ?_, ?_, fun _ ↦ by norm_num [βDGStar]⟩
    · ext col
      rw [mulVec, dotProduct]
      have hT : (∑ r, (A')ᵀ col r * αStar r) = ∑ r, A' r col * αStar r := rfl
      rw [hT, hSumα]
      rcases col with v | (⟨s, t⟩ | ⟨s, t⟩)
      · cases v with
        | pgReg g t =>
          cases g; obtain rfl : t = 0 := Subsingleton.elim t 0
          change 3 * (0 : ℝ) + 0 + 0 + 2 * 0 + 3 * 0 + 3 * 0 = 0; norm_num
        | pgPlus g t =>
          cases g; obtain rfl : t = 0 := Subsingleton.elim t 0
          change 3 * (1 : ℝ) + 1 + 0 + 2 * 0 + 3 * 0 + 3 * 0 = 4; norm_num
        | pgMinus g t =>
          cases g; obtain rfl : t = 0 := Subsingleton.elim t 0
          change 3 * (1 : ℝ) + 0 + -1 + 2 * 0 + 3 * 0 + 3 * 0 = 2; norm_num
        | pdgPlus i t =>
          cases i; obtain rfl : t = 0 := Subsingleton.elim t 0
          change 3 * (1 : ℝ) + 0 + 0 + 2 * -1 + 3 * 0 + 3 * 0 = 1; norm_num
        | pdgMinus i t =>
          cases i; obtain rfl : t = 0 := Subsingleton.elim t 0
          change 3 * (1 : ℝ) + 0 + 0 + 2 * -1 + 3 * 0 + 3 * 0 = 1; norm_num
        | deltaPsl t =>
          obtain rfl : t = 0 := Subsingleton.elim t 0
          change 3 * (1 : ℝ) + 0 + 0 + 2 * 0 + 3 * 0 + 3 * 0 = 3; norm_num
        | pch s t =>
          cases s; obtain rfl : t = 0 := Subsingleton.elim t 0
          change 3 * (-1 : ℝ) + 0 + 0 + 2 * 0 + 3 * (-(if false then (1 : ℝ) else -1) * (1 / 1)) +
            3 * 0 = 0
          norm_num
        | pdch s t =>
          cases s; obtain rfl : t = 0 := Subsingleton.elim t 0
          change 3 * (1 : ℝ) + 0 + 0 + 2 * 0 + 3 * ((if false then (1 : ℝ) else -1) * (1 / 1)) +
            3 * 0 = 0
          norm_num
        | pBranch e t =>
          cases e; obtain rfl : t = 0 := Subsingleton.elim t 0
          change 3 * (0 : ℝ) + 0 + 0 + 2 * 0 + 3 * 0 + 3 * 0 = 0; norm_num
        | theta _ t =>
          obtain rfl : t = 0 := Subsingleton.elim t 0
          change 3 * (0 : ℝ) + 0 + 0 + 2 * 0 + 3 * 0 + 3 * 0 = 0; norm_num
        | soc s t =>
          cases s; obtain rfl : t = 0 := Subsingleton.elim t 0
          change 3 * (0 : ℝ) + 0 + 0 + 2 * 0 + 3 * (-1 * (1 - 0)) + 3 * 1 = 0; norm_num
      · cases s; obtain rfl : t = 0 := Subsingleton.elim t 0
        change 3 * (0 : ℝ) + 0 + 0 + 2 * 0 + 3 * 0 + 3 * 0 = 0; norm_num
      · cases s; obtain rfl : t = 0 := Subsingleton.elim t 0
        change 3 * (0 : ℝ) + 0 + 0 + 2 * 0 + 3 * 0 + 3 * 0 = 0; norm_num
    · rintro ⟨i, t⟩
      cases i; obtain rfl : t = 0 := Subsingleton.elim t 0
      rw [mulVec, dotProduct]
      have hT : (∑ r, aDGᵀ ((), 0) r * αStar r) = ∑ r, aDG r ((), 0) * αStar r := rfl
      rw [hT, hSumα]
      change 3 * (0 : ℝ) + 0 + 0 + 2 * 1 + 3 * 0 + 3 * 0 - 2 = 0; norm_num
    · intro r
      cases r with
      | eq11e p t =>
        cases p
        · simp [αStar]
        · obtain rfl : t = 0 := Subsingleton.elim t 0; norm_num [αStar]
      | bnd12a u g t =>
        cases u
        · cases g; obtain rfl : t = 0 := Subsingleton.elim t 0; norm_num [αStar]
        · simp [αStar]
      | bnd12b u g t =>
        cases u
        · simp [αStar]
        · cases g; obtain rfl : t = 0 := Subsingleton.elim t 0; norm_num [αStar]
      | eq11c p i t =>
        cases p
        · simp [αStar]
        · cases i; obtain rfl : t = 0 := Subsingleton.elim t 0; norm_num [αStar]
      | eq15b p s t =>
        cases p
        · cases s; obtain rfl : t = 0 := Subsingleton.elim t 0; norm_num [αStar]
        · simp [αStar]
      | bnd15a u s t =>
        cases u
        · cases s; obtain rfl : t = 0 := Subsingleton.elim t 0; norm_num [αStar]
        · simp [αStar]
      | _ => simp [αStar]
  have hDualObj : ∀ (PG' : Unit → Fin 1 → ℝ) (Pfl' : Fin 1 → ℝ) (PdgMax' : Unit → Fin 1 → ℝ),
      powerThirdLevelDualObj (powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin
        sMax socMin socMax socInit PG' Pfl') (Function.uncurry PdgMax') αStar βDGStar =
        -13 - 2 * PdgMax' () 0 := by
    intro PG' Pfl' PdgMax'
    rw [powerThirdLevelDualObj_apply, dotProduct, hSumα]
    have hb11e : powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin
        socMax socInit PG' Pfl' (.eq11e true 0) = 0 := rfl
    have hb12a : powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin
        socMax socInit PG' Pfl' (.bnd12a false () 0) = 0 := rfl
    have hb12b : powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin
        socMax socInit PG' Pfl' (.bnd12b true () 0) = 0 := rfl
    have hb11c : powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin
        socMax socInit PG' Pfl' (.eq11c true () 0) = 1 := one_mul _
    have hb15b : powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin
        socMax socInit PG' Pfl' (.eq15b false () 0) = -5 := by
      change (-1 : ℝ) * 5 = -5; norm_num
    have hb15a : powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin
        socMax socInit PG' Pfl' (.bnd15a false () 0) = 0 := rfl
    rw [hb11e, hb12a, hb12b, hb11c, hb15b, hb15a]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, PUnit.default_eq_unit, hFin1Def,
      hUnitDef, Function.uncurry_apply_pair, βDGStar]
    ring
  have hBetaUpperVal : powerBetaUpperBound rPlus rMinus psl fPlus fMinus () 0 = 3 := by
    have hLb := rPlus_sub_min_le_powerBetaUpperBound rPlus rMinus psl fPlus fMinus () () 0
    norm_num [rPlus, fPlus, fMinus] at hLb
    have hUb : powerBetaUpperBound rPlus rMinus psl fPlus fMinus () 0 ≤ 3 := by
      rw [powerBetaUpperBound_apply]
      have hf : min (fPlus ()) (fMinus ()) = 1 := by norm_num [fPlus, fMinus]
      rw [hf, sub_le_iff_le_add]
      refine le_trans ?_ (by norm_num : (4 : ℝ) ≤ 3 + 1)
      refine Finset.sup'_le _ _ fun o _ ↦ ?_
      cases o with
      | none => norm_num [psl]
      | some g => norm_num [rPlus, rMinus]
    exact le_antisymm hUb hLb
  have hObjWit : c ⬝ᵥ y' = -14 := by
    rw [show c = powerc rPlus rMinus psl fPlus fMinus from rfl,
      show y' = powerY'OfIntraDay zWit Pfl from rfl, powerc_dotProduct_powerY'OfIntraDay]
    exact hzWitObj
  have hObjStar : powerThirdLevelDualObj b (Function.uncurry PdgMaxReal) αStar βDGStar = -14 := by
    rw [show b = powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin
        socMax socInit PG Pfl from rfl, hDualObj]
    norm_num [PdgMaxReal]
  have hRootZeroGap := powerThirdLevelDual_rootBus_bounds_of_zeroGap
    (rootBus := rootBus) (genBus := genBus) (dgBus := dgBus) (storageBus := storageBus)
    (src := src) (dst := dst) (reactance := reactance) (sMax := sMax) (Pd := Pd)
    (PG := PG) (PGmin := PGmin) (PGmax := PGmax) (PGplusMax := PGplusMax)
    (PGminusMin := PGminusMin) (Pfl := Pfl) (Pforecast := Pforecast) (PdgMin := PdgMin)
    (PdgMax := PdgMaxReal) (socMin := socMin) (socMax := socMax) (socInit := socInit)
    (E := E) (ΔT := ΔT) (PchMin := PchMin) (PchMax := PchMax) (PdchMin := PdchMin)
    (PdchMax := PdchMax) (rPlus := rPlus) (rMinus := rMinus) (psl := psl) (fPlus := fPlus)
    (fMinus := fMinus) () 0 rfl (by norm_num [PdgMin, PdgMaxReal])
    (by rw [hBetaUpperVal]; norm_num) hPrimalFeas hDualFeas (by linarith [hObjWit, hObjStar])
  have hDualOpt : IsPowerThirdLevelDualOptimal A' aDG b c (Function.uncurry PdgMaxReal)
      αStar βDGStar := hRootZeroGap.1
  have hZeroGapBounds : powerBetaLowerBound psl fPlus () 0 ≤ βDGStar ((), 0) ∧
      βDGStar ((), 0) ≤ powerBetaUpperBound rPlus rMinus psl fPlus fMinus () 0 := hRootZeroGap.2
  have hLPAss : SatisfiesPowerLPAssumption1 rootBus genBus dgBus storageBus src dst reactance sMax
      Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin Pplus R socMin socMax socInit E ΔT
      PchMin PchMax PdchMin PdchMax rPlus rMinus psl fPlus fMinus βMinus βPlus := by
    refine ⟨fun PdgMax' hMem ↦ ?_, fun PG' Pfl' hDA' PdgMax' hMem v hv ↦ ?_⟩
    · rw [mem_powerSystemAmbiguitySet_iff, isPowerSystemAmbiguityMember_iff] at hMem
      refine ⟨isBoxBounded_iff.mpr fun ⟨i, t⟩ ↦ ?_, fun i t ↦ (hMem.1 i t).1⟩
      exact ⟨le_trans (by norm_num [PdgMin]) (hMem.1 i t).1, (hMem.1 i t).2⟩
    · obtain ⟨hzFeas', hzObj'⟩ := hzOpt PG' Pfl' hDA' PdgMax' hMem
      have hvLe := hv (zOpt PG' Pfl' PdgMax') (IntraDaySchedule.lpFeasible_iff.mpr
        (IntraDaySchedule.feasible_iff.mp hzFeas').to_isIntraDayLPFeasible)
      refine ⟨αStar, βDGStar, hDualFeas, isBoxBounded_iff.mpr fun ⟨i, t⟩ ↦ ?_, ?_⟩
      · cases i; obtain rfl : t = 0 := Subsingleton.elim t 0
        exact hZeroGapBounds
      · rw [hDualObj]
        linarith
  have hMIPAss : SatisfiesPowerMIPAssumption1 rootBus genBus dgBus storageBus src dst reactance
      sMax Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin Pplus R socMin socMax socInit E ΔT
      PchMin PchMax PdchMin PdchMax rPlus rMinus psl fPlus fMinus βMinus βPlus (y' ∘ Sum.inr) := by
    refine ⟨hLPAss.1, fun PG' Pfl' hDA' PdgMax' hMem v hv ↦ ?_⟩
    obtain ⟨hzFeas', hzObj'⟩ := hzOpt PG' Pfl' hDA' PdgMax' hMem
    have hvLe := hv (zOpt PG' Pfl' PdgMax') hzFeas' fun s t ↦ by
      cases s; obtain rfl : t = 0 := Subsingleton.elim t 0
      exact ⟨rfl, rfl⟩
    let αStarMIP : PowerRow (Fin 2) Unit Unit Unit Unit 1 ⊕
        (PowerBinVar Unit 1 ⊕ PowerBinVar Unit 1) → ℝ := Sum.elim αStar 0
    have hDualFeas' := isPowerThirdLevelDualFeasible_iff.mp hDualFeas
    refine ⟨αStarMIP, βDGStar, ?_, isBoxBounded_iff.mpr fun ⟨i, t⟩ ↦ ?_, ?_⟩
    · rw [isPowerThirdLevelDualFeasible_iff]
      refine ⟨?_, fun it ↦ ?_, ?_, fun _ ↦ by norm_num [βDGStar]⟩
      · ext col
        rw [mulVec, dotProduct, Fintype.sum_sum_type]
        simp only [Matrix.transpose_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
          αStarMIP, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
          add_zero]
        exact congrFun hDualFeas'.1 col
      · rw [mulVec, dotProduct, Fintype.sum_sum_type]
        simp only [Matrix.transpose_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
          Matrix.zero_apply, αStarMIP, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero]
        exact hDualFeas'.2.1 it
      · rintro (r | _)
        · exact hDualFeas'.2.2.1 r
        · exact le_rfl
    · cases i; obtain rfl : t = 0 := Subsingleton.elim t 0
      exact hZeroGapBounds
    · rw [powerThirdLevelDualObj_apply, dotProduct, Fintype.sum_sum_type]
      simp only [αStarMIP, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero]
      have hObj' := hDualObj PG' Pfl' PdgMax'
      rw [powerThirdLevelDualObj_apply, dotProduct] at hObj'
      linarith
  have hLPFeas : IsPowerSingleLevelLPFeasible Pd Pforecast PGmin PGmax A' aDG b AΩ
      (Function.uncurry PdgMin) (Function.uncurry Pplus) βMinus βPlus PG Pfl y' Pdg uBetaPlus
      uBetaMinus uΩ env1 env2 env3 env4 := by
    rw [isPowerSingleLevelLPFeasible_iff]
    refine ⟨fun r ↦ (isPowerThirdLevelPrimalFeasible_iff.mp hPrimalFeas).1 r,
      fun ⟨i, t⟩ ↦ ?_, fun ⟨i, t⟩ ↦ ?_, fun ⟨i, t⟩ ↦ ?_, fun _ ↦ le_rfl,
      fun ⟨i, t⟩ ↦ ?_, fun ⟨i, t⟩ ↦ ?_, fun ⟨i, t⟩ ↦ ?_, hDA⟩
    · norm_num [Pdg, uBetaPlus, uBetaMinus, PdgMin, Pplus, env1, env2, env3, env4]
    · norm_num [uBetaPlus, uBetaMinus]
    · simp only [uΩ, mulVec_zero, Pi.zero_apply, env1, env2, env3, env4, add_zero, mul_zero,
        sub_zero, le_refl]
    · norm_num [env1, env2, env3, env4]
    · norm_num [env1, env2]
    · norm_num [env3, env4]
  have hMIPFeas : IsPowerSingleLevelMIPFeasible Pd Pforecast PGmin PGmax A' aDG b AΩ
      (Function.uncurry PdgMin) (Function.uncurry Pplus) βMinus βPlus powerProjμch powerProjμdch
      PG Pfl y' Pdg uBetaPlus uBetaMinus uΩ env1 env2 env3 env4 := by
    rw [isPowerSingleLevelMIPFeasible_iff]
    refine ⟨hLPFeas, fun ⟨s, t⟩ ↦ ?_⟩
    cases s; obtain rfl : t = 0 := Subsingleton.elim t 0
    exact ⟨Or.inl rfl, Or.inr rfl⟩
  have hBetaBounds :=
    (lemma_betabounds_powerflow A' aDG c rPlus rMinus psl fPlus fMinus () 0).2
      (powerRootBusRecessionRay () 0)
      (powerRootBus_recessionRay rootBus genBus dgBus storageBus src dst reactance E ΔT
        PchMin PchMax PdchMin PdchMax () 0 rfl)
      (powerc_dotProduct_powerRootBusRecessionRay rPlus rMinus psl fPlus fMinus () 0)
  have hΩ_rep : ∀ PdgMax' : Unit → Fin 1 → ℝ,
      PdgMax' ∈ powerSystemAmbiguitySet Pplus Pforecast R ↔
        Function.uncurry PdgMax' ∈ ambiguityPolytope AΩ
          (1 : Matrix ((Unit × Fin 1) ⊕ (Unit × Fin 1) ⊕ Fin 1)
            ((Unit × Fin 1) ⊕ (Unit × Fin 1) ⊕ Fin 1) ℝ) bΩ :=
    mem_powerSystemAmbiguitySet_iff_ambiguityPolytope_one Pplus Pforecast R
  have hCor1 := cor_linear_single_level_approximation (cG2 := cG2) (cG1 := cG1) (cG0 := cG0)
    (pfl := pfl) hReact hE hΩ_rep hLPAss hLPFeas
  have hCor2 := cor_single_level_MIP (cG2 := cG2) (cG1 := cG1) (cG0 := cG0) (pfl := pfl)
    hReact hE hΩ_rep hMIPFeas hMIPAss
  exact ⟨hDA, hPdgMaxMem, hzWitFeas, hPrimalFeas, hDualOpt, hLPAss, hMIPAss, hLPFeas, hMIPFeas,
    hBetaBounds, hZeroGapBounds, hCor1, hCor2⟩

end Nonvacuity

end Papers.arxiv_2302_13962
