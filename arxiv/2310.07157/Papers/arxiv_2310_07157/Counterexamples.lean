module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Guido Cavraro, Andrey
   Bernstein, Lang Tong, "Operating-Envelopes-Aware Decentralized Welfare Maximization for
   Energy Communities", arXiv:2310.07157 (v1), https://arxiv.org/abs/2310.07157, DOI:
   https://doi.org/10.1109/Allerton58177.2023.10313459. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07157.Examples

/-!
# Source Discrepancy Counterexamples

This module formalizes concrete machine-checked counterexamples for the two repairable statement
discrepancies identified in `arXiv:2310.07157v1`, under standard Lean axioms:

1. **Zero-export strict Axiom 5 failure (`ECmodel.tex:65,123`, `EquityV2.tex:43`, `thm:equity`)**:
   when `τ.piMinus = 0` and `∑ b > σ₂(b)`, `dnemPrice τ m b = 0` so every member payment is `0`,
   refuting strict Axiom 5 of `GeneralizedCostCausation`
   (`counterexample_generalizedCostCausation_piMinus_zero`,
   `exists_counterexample_generalizedCostCausation_piMinus_zero`).
2. **Literal inside-sum objective in `eq:CentralWelfare` (`MktMech.tex:6`)**: placing
   `P^NEM_N(∑ z_i)` inside `∑_{i=1}^N (...)` scales the PCC bill by `|ι|`, strictly violating
   `thm:MktEff` (`counterexample_centralWelfare_inside_sum`).

## Source correspondence

- `ECmodel.tex:65,123` (`π⁻ ≥ 0`, `def:CostCausation`), `appendixAV2/EquityV2.tex:43`.
- `MktMech.tex:6` (`eq:CentralWelfare`).
- `theory.tex` (`thm:MktEff`, `thm:equity`).
-/

public section

namespace Papers.arxiv_2310_07157

open Set Finset

/-! ## Counterexample to Strict Axiom 5 when `τ.piMinus = 0` -/

/-- Zero-export NEM X tariff with `π⁺ = 1` and `π⁻ = 0`. -/
def ceTariff : NemTariff :=
  ⟨1, 0, le_rfl, zero_le_one⟩

lemma ceTariff_piPlus : ceTariff.piPlus = 1 := by rfl

lemma ceTariff_piMinus : ceTariff.piMinus = 0 := by rfl

/-- Single-device prosumer (`α = 2, β = 1, dMax = 2`, `zMin = -3, zMax = 3`) used in the
zero-export counterexample. -/
noncomputable def ceMember : Prosumer (Fin 1) where
  device := ![quadDeviceUtility 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  zMin := -3
  zMax := 3
  zMin_nonpos := by norm_num
  zMax_nonneg := by norm_num

private lemma ceMember_zMin : ceMember.zMin = -3 := by rfl
private lemma ceMember_zMax : ceMember.zMax = 3 := by rfl

private lemma ceMember_dev0 :
    ceMember.device 0 =
      quadDeviceUtility 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) := by
  rfl

/-- Homogeneous two-member community profile for the `π⁻ = 0` counterexample. -/
noncomputable def ceMembers : Fin 2 → Prosumer (Fin 1) :=
  fun _ ↦ ceMember

private lemma ceMembers_apply (i : Fin 2) : ceMembers i = ceMember := by rfl

/-- Renewable generation vector `![0, 5]` for the `π⁻ = 0` counterexample. -/
def ceGen : Fin 2 → ℝ :=
  ![0, 5]

private lemma ceGen_zero : ceGen 0 = 0 := by rfl
private lemma ceGen_one : ceGen 1 = 5 := by rfl

lemma ceGen_nonneg : ∀ i : Fin 2, 0 ≤ ceGen i := by
  rw [Fin.forall_fin_two, ceGen_zero, ceGen_one]
  norm_num

lemma ceGen_feasible : ∀ i : Fin 2, (ceMembers i).IsFeasibleGen (ceGen i) := by
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [ceMembers_apply, ceGen_zero, Prosumer.isFeasibleGen_iff,
      Prosumer.totalDMin_def, Prosumer.totalDMax_def, Fin.sum_univ_one, Fin.sum_univ_one,
      Prosumer.dMin_def, Prosumer.dMax_def, ceMember_dev0,
      quadDeviceUtility_dMin, quadDeviceUtility_dMax, ceMember_zMin, ceMember_zMax]
    norm_num
  · rw [ceMembers_apply, ceGen_one, Prosumer.isFeasibleGen_iff,
      Prosumer.totalDMin_def, Prosumer.totalDMax_def, Fin.sum_univ_one, Fin.sum_univ_one,
      Prosumer.dMin_def, Prosumer.dMax_def, ceMember_dev0,
      quadDeviceUtility_dMin, quadDeviceUtility_dMax, ceMember_zMin, ceMember_zMax]
    norm_num

private lemma ceMember_clampedResponse (p : ℝ) :
    ceMember.clampedResponse p = max 0 (min (2 - p) 2) := by
  rw [Prosumer.clampedResponse_def, aggClampedDemand_def, Fin.sum_univ_one,
    Prosumer.dMin_def, Prosumer.dMax_def, ceMember_dev0,
    quadDeviceUtility_dMin, quadDeviceUtility_dMax, quadDeviceUtility_invMarginal,
    quadDeviceUtility_clampedDemand, div_one]

/-- When `τ.piMinus = 0` and `∑ b > σ₂`, the D-NEM price vanishes: `Γ^DNEM(ceGen) = 0`. -/
theorem ce_dnemPrice_eq_zero : dnemPrice ceTariff ceMembers ceGen = 0 := by
  have hsigma2 : dnemSigma2 ceTariff ceMembers ceGen = 4 := by
    rw [dnemSigma2_def, dnemCommunityAgg_def, Fin.sum_univ_two, ceTariff_piMinus,
      ceMembers_apply, ceMembers_apply, ceGen_zero, ceGen_one,
      ceMember_zMin, ceMember_zMax, ceMember_clampedResponse]
    norm_num
  have hsum : ∑ i : Fin 2, ceGen i = 5 := by
    rw [Fin.sum_univ_two, ceGen_zero, ceGen_one]
    norm_num
  have hgt : dnemSigma2 ceTariff ceMembers ceGen < ∑ i : Fin 2, ceGen i := by
    rw [hsigma2, hsum]
    norm_num
  rw [dnemPrice_gt ceTariff ceMembers ceGen hgt, ceTariff_piMinus]

/-- Member 0 strictly imports (`z₀* = 2 > 0`) while member 1 strictly exports (`z₁* = -3 < 0`). -/
theorem ce_netCons_signs :
    0 < memberOptNetCons (ceMembers 0) (dnemPrice ceTariff ceMembers ceGen) (ceGen 0) ∧
      memberOptNetCons (ceMembers 1) (dnemPrice ceTariff ceMembers ceGen) (ceGen 1) < 0 := by
  rw [ce_dnemPrice_eq_zero,
    memberOptNetCons_eq_clamp _ _ _ (ceGen_feasible 0),
    memberOptNetCons_eq_clamp _ _ _ (ceGen_feasible 1),
    ceMembers_apply, ceMembers_apply, ceGen_zero, ceGen_one,
    ceMember_zMin, ceMember_zMax, ceMember_clampedResponse]
  norm_num

/-- Counterexample refuting the strict cost-causation sign condition of
`GeneralizedCostCausation` when `τ.piMinus = 0`: members have nonzero net consumption
`z₀* = 2 > 0` and `z₁* = -3 < 0`, yet all community payments vanish (`0 * z_i* = 0`). -/
theorem counterexample_generalizedCostCausation_piMinus_zero :
    ¬ GeneralizedCostCausation ceTariff (dnemMechanism ceTariff ceMembers) ceGen
      (fun i ↦ memberOptNetCons (ceMembers i) (dnemPrice ceTariff ceMembers ceGen) (ceGen i))
      (fun i ↦ memberOptSurplus ceTariff ceMembers i ceGen)
      (fun i ↦ benchOptSurplus ceTariff (ceMembers i) (ceGen i)) := by
  intro hgcc
  have h0_pos : 0 < memberOptNetCons (ceMembers 0)
      (dnemPrice ceTariff ceMembers ceGen) (ceGen 0) := ce_netCons_signs.1
  have hpay_pos : 0 < (dnemMechanism ceTariff ceMembers).payment 0 ceGen
      (memberOptNetCons (ceMembers 0) (dnemPrice ceTariff ceMembers ceGen) (ceGen 0)) :=
    (hgcc.cost_causation_sign 0).1 h0_pos
  rw [dnemMechanism_payment, ce_dnemPrice_eq_zero, zero_mul] at hpay_pos
  exact lt_irrefl 0 hpay_pos

/-- Existential counterexample witnessing that all standing model hypotheses
(`0 ≤ τ.piMinus ≤ τ.piPlus`, nonnegative renewable generation `0 ≤ b i`, and `IsFeasibleGen`)
are jointly consistent on a nonempty community yet fail the strict cost-causation sign condition of
`GeneralizedCostCausation` when `τ.piMinus = 0`. -/
theorem exists_counterexample_generalizedCostCausation_piMinus_zero :
    ∃ (τ : NemTariff) (m : Fin 2 → Prosumer (Fin 1)) (b : Fin 2 → ℝ),
      0 ≤ τ.piMinus ∧ τ.piMinus ≤ τ.piPlus ∧
      (∀ i : Fin 2, 0 ≤ b i) ∧
      (∀ i : Fin 2, (m i).IsFeasibleGen (b i)) ∧
      ¬ GeneralizedCostCausation τ (dnemMechanism τ m) b
        (fun i ↦ memberOptNetCons (m i) (dnemPrice τ m b) (b i))
        (fun i ↦ memberOptSurplus τ m i b)
        (fun i ↦ benchOptSurplus τ (m i) (b i)) :=
  ⟨ceTariff, ceMembers, ceGen, ceTariff.piMinus_nonneg, ceTariff.piMinus_le_piPlus,
    ceGen_nonneg, ceGen_feasible, counterexample_generalizedCostCausation_piMinus_zero⟩

/-! ## Counterexample to Literal Inside-Sum Objective in `MktMech.tex:6` -/

/-- Alternative community welfare expression placing `τ.payment (∑ j, z_j)` inside the outer sum
`∑ i, (...)`, multiplying the PCC payment by `|ι|`. -/
noncomputable def literalInsideSumWelfare {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : NemTariff) (m : ι → Prosumer κ) (b : ι → ℝ) (d : ι → κ → ℝ) : ℝ :=
  ∑ i : ι, ((m i).utility (d i) - τ.payment (∑ j : ι, (m j).netCons (d j) (b j)))

/-- Concrete `Fin 2` counterexample showing that placing `τ.payment (∑ j, z_j)` inside the outer
member sum fails decentralized welfare optimality: every individually feasible schedule achieves
literal inside-sum welfare `≤ 0`, whereas `∑ i, memberOptSurplus = 1`. -/
theorem counterexample_centralWelfare_inside_sum :
    let b0 : Fin 2 → ℝ := ![0, 0]
    (∀ i : Fin 2, (ceMembers i).IsFeasibleGen (b0 i)) ∧
    (∑ i : Fin 2, memberOptSurplus ceTariff ceMembers i b0 = 1) ∧
    (∀ d : Fin 2 → Fin 1 → ℝ,
      (∀ i : Fin 2, (ceMembers i).IsFeasibleSchedule (b0 i) (d i)) →
        literalInsideSumWelfare ceTariff ceMembers b0 d ≤ 0) ∧
    sSup {w : ℝ | ∃ d : Fin 2 → Fin 1 → ℝ,
      (∀ i : Fin 2, (ceMembers i).IsFeasibleSchedule (b0 i) (d i)) ∧
        w = literalInsideSumWelfare ceTariff ceMembers b0 d} ≠
      ∑ i : Fin 2, memberOptSurplus ceTariff ceMembers i b0 := by
  dsimp only
  let b0 : Fin 2 → ℝ := ![0, 0]
  have hb0_0 : b0 0 = 0 := rfl
  have hb0_1 : b0 1 = 0 := rfl
  have hfeas : ∀ i : Fin 2, (ceMembers i).IsFeasibleGen (b0 i) := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;>
    · rw [ceMembers_apply, Prosumer.isFeasibleGen_iff, Prosumer.totalDMin_def,
        Prosumer.totalDMax_def, Fin.sum_univ_one, Fin.sum_univ_one, Prosumer.dMin_def,
        Prosumer.dMax_def, ceMember_dev0, quadDeviceUtility_dMin, quadDeviceUtility_dMax,
        ceMember_zMin, ceMember_zMax]
      norm_num [hb0_0, hb0_1]
  have hsig1 : dnemSigma1 ceTariff ceMembers b0 = 2 := by
    rw [dnemSigma1_def, dnemCommunityAgg_def, Fin.sum_univ_two, ceTariff_piPlus,
      ceMembers_apply, ceMembers_apply, hb0_0, hb0_1, ceMember_zMin, ceMember_zMax,
      ceMember_clampedResponse]
    norm_num
  have hprice : dnemPrice ceTariff ceMembers b0 = 1 := by
    have hlt : ∑ i : Fin 2, b0 i < dnemSigma1 ceTariff ceMembers b0 := by
      rw [Fin.sum_univ_two, hb0_0, hb0_1, hsig1]
      norm_num
    rw [dnemPrice_lt ceTariff ceMembers b0 hlt, ceTariff_piPlus]
  have hsur : ∑ i : Fin 2, memberOptSurplus ceTariff ceMembers i b0 = 1 := by
    have hmem : ∀ i : Fin 2, b0 i ∈
        Icc (memberOptTheta1 (ceMembers i) (dnemPrice ceTariff ceMembers b0))
          (memberOptTheta2 (ceMembers i) (dnemPrice ceTariff ceMembers b0)) := by
      intro i
      rw [memberOptTheta1_eq, memberOptTheta2_eq, hprice, ceMembers_apply,
        ceMember_zMin, ceMember_zMax, ceMember_clampedResponse]
      fin_cases i <;> norm_num [hb0_0, hb0_1]
    have hterm : ∀ i : Fin 2, memberOptSurplus ceTariff ceMembers i b0 = 1 / 2 := by
      intro i
      have hpw := (memberOptSurplus_piecewise ceTariff ceMembers i b0 (hfeas i)).2.1 (hmem i)
      rw [hpw, hprice, ceMembers_apply, ceMember_clampedResponse]
      have hutil : ceMember.utility (fun k ↦ clampedDemand (ceMember.dMin k) (ceMember.dMax k)
          (ceMember.device k).invMarginal 1) = 3 / 2 := by
        rw [Prosumer.utility_def, Fin.sum_univ_one, Prosumer.dMin_def, Prosumer.dMax_def,
          ceMember_dev0, quadDeviceUtility_dMin, quadDeviceUtility_dMax,
          quadDeviceUtility_invMarginal, quadDeviceUtility_clampedDemand, quadDeviceUtility_util]
        norm_num
        rw [quadUtil_eq_of_le (α := 2) (β := 1) (d := 1) (by norm_num)]
        norm_num
      rw [hutil]
      fin_cases i <;> norm_num [hb0_0, hb0_1]
    rw [Fin.sum_univ_two, hterm 0, hterm 1]
    norm_num
  have hlit_le : ∀ d : Fin 2 → Fin 1 → ℝ,
      (∀ i : Fin 2, (ceMembers i).IsFeasibleSchedule (b0 i) (d i)) →
        literalInsideSumWelfare ceTariff ceMembers b0 d ≤ 0 := by
    intro d hd
    have hbox0 := ((ceMembers 0).isBoxFeasible_iff (d 0)).mp
      (((ceMembers 0).isFeasibleSchedule_iff (b0 0) (d 0)).mp (hd 0)).1 0
    have hbox1 := ((ceMembers 1).isBoxFeasible_iff (d 1)).mp
      (((ceMembers 1).isFeasibleSchedule_iff (b0 1) (d 1)).mp (hd 1)).1 0
    rw [ceMembers_apply, Prosumer.dMin_def, Prosumer.dMax_def, ceMember_dev0,
      quadDeviceUtility_dMin, quadDeviceUtility_dMax] at hbox0 hbox1
    have hsum_nonneg : 0 ≤ ∑ j : Fin 2, (ceMembers j).netCons (d j) (b0 j) := by
      rw [Fin.sum_univ_two, Prosumer.netCons_def, Prosumer.netCons_def,
        Fin.sum_univ_one, Fin.sum_univ_one, hb0_0, hb0_1]
      linarith [hbox0.1, hbox1.1]
    have hpay := ceTariff.payment_of_nonneg hsum_nonneg
    rw [ceTariff_piPlus] at hpay
    have hu0 : (ceMembers 0).utility (d 0) = 2 * d 0 0 - (1 / 2 : ℝ) * (d 0 0) ^ 2 := by
      rw [ceMembers_apply, Prosumer.utility_def, Fin.sum_univ_one, ceMember_dev0,
        quadDeviceUtility_util, quadUtil_eq_of_le (α := 2) (β := 1) (d := d 0 0)
          (by linarith [hbox0.2])]
      ring
    have hu1 : (ceMembers 1).utility (d 1) = 2 * d 1 0 - (1 / 2 : ℝ) * (d 1 0) ^ 2 := by
      rw [ceMembers_apply, Prosumer.utility_def, Fin.sum_univ_one, ceMember_dev0,
        quadDeviceUtility_util, quadUtil_eq_of_le (α := 2) (β := 1) (d := d 1 0)
          (by linarith [hbox1.2])]
      ring
    rw [literalInsideSumWelfare, Fin.sum_univ_two, hpay, hu0, hu1,
      Fin.sum_univ_two, Prosumer.netCons_def, Prosumer.netCons_def,
      Fin.sum_univ_one, Fin.sum_univ_one, hb0_0, hb0_1]
    nlinarith [sq_nonneg (d 0 0), sq_nonneg (d 1 0)]
  have hsSup_le : sSup {w : ℝ | ∃ d : Fin 2 → Fin 1 → ℝ,
      (∀ i : Fin 2, (ceMembers i).IsFeasibleSchedule (b0 i) (d i)) ∧
        w = literalInsideSumWelfare ceTariff ceMembers b0 d} ≤ 0 := by
    let dZero : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
    have hdZero_feas : ∀ i : Fin 2, (ceMembers i).IsFeasibleSchedule (b0 i) (dZero i) := by
      intro i
      rw [Prosumer.isFeasibleSchedule_iff, Prosumer.isBoxFeasible_iff, Prosumer.netCons_def,
        Fin.sum_univ_one]
      refine ⟨fun k ↦ ?_, ?_⟩
      · have hk : k = 0 := Subsingleton.elim k 0
        subst hk
        rw [ceMembers_apply, Prosumer.dMin_def, Prosumer.dMax_def, ceMember_dev0,
          quadDeviceUtility_dMin, quadDeviceUtility_dMax]
        norm_num [dZero]
      · rw [ceMembers_apply, ceMember_zMin, ceMember_zMax]
        fin_cases i <;> norm_num [dZero, hb0_0, hb0_1]
    refine csSup_le ⟨literalInsideSumWelfare ceTariff ceMembers b0 dZero,
      ⟨dZero, hdZero_feas, rfl⟩⟩ ?_
    rintro w ⟨d, hd, rfl⟩
    exact hlit_le d hd
  exact ⟨hfeas, hsur, hlit_le, by linarith⟩

end Papers.arxiv_2310_07157
