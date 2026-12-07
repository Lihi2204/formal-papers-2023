module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kronqvist, Boda Li, Jan Rolfes, "A
   mixed-integer approximation of robust optimization problems with mixed-integer adjustments",
   arXiv:2302.13962, https://arxiv.org/abs/2302.13962v2, DOI:
   https://doi.org/10.1007/s11081-023-09843-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13962.PowerSystemsEquiv

/-!
# Power Systems Exactness Witness, Lemma 1 Counterexamples, and 5-Bus Check

This module provides:
- `cor_powerSingleLevel_exact_of_remark`: exactness of the power-system McCormick relaxation under
  Remark 1 (`powersystems_theory.tex:185-190`, `computational_results.tex:46,93,150`),
- `lemma_betabounds_congested_branch_counterexample`: concrete 2-bus congested non-root branch
  counterexample on the Section 3 matrices `(powerA', poweraDG, powerb, powerc)` showing that the
  unattenuated lower bound $\beta_{DG_i, t}^* \geq p_{sl}^t - f_i^+$ in Lemma 1 requires the
  root-bus / uncapacitated recession-ray assumption,
- `lemma_betabounds_upper_neg_counterexample`: concrete 1-bus single-period counterexample showing
  that the literal Lemma 1 upper bound on (17) fails when `powerBetaUpperBound < 0`,
- `lemma_betabounds_upper_storage_counterexample`: concrete 2-bus two-period storage-coupled
  non-root counterexample with `0 ≤ powerBetaUpperBound` showing that intertemporal storage shifts
  can force $\beta_{DG_i, t}^* > \beta_{i, t}^+$ on (17), and
- `case5_network_power_balance_witness`: 5-bus benchmark network (`case5.m`) nodal power-balance
  check at 3am (`Fig: 5-bus_system`, `computational_results.tex:6-39`).

## Main declarations

- `Papers.arxiv_2302_13962.cor_powerSingleLevel_exact_of_remark`
- `Papers.arxiv_2302_13962.lemma_betabounds_congested_branch_counterexample`
- `Papers.arxiv_2302_13962.lemma_betabounds_upper_neg_counterexample`
- `Papers.arxiv_2302_13962.lemma_betabounds_upper_storage_counterexample`
- `Papers.arxiv_2302_13962.case5_network_power_balance_witness`
-/

public section

namespace Papers.arxiv_2302_13962

open Matrix LinearProgramming Optimization

section ExactnessAndWitnesses

variable {N_G N_DG T m Y' kΩ : Type*}

/-- Exactness of the power-system McCormick relaxation under the conditions of Remark 1
(`powersystems_theory.tex:185-190`, `computational_results.tex:46,93,150`):
when $r_g^{+, t} \leq p_{sl}^t$ and $r_g^{-, t} \leq p_{sl}^t$ for all
$(g, t) \in \mathcal{N}_G \times T$, and $f_i^+ \leq f_i^-$ for all $i \in \mathcal{N}_{DG}$,
the McCormick-relaxed second-level LP (23) with $\beta_{i, t}^- = p_{sl}^t - f_i^+$ and
$\beta_{i, t}^+ = \max(\{p_{sl}^t\} \cup \{r_g^{+, t}, r_g^{-, t} : g \in \mathcal{N}_G\}) -
\min\{f_i^+, f_i^-\}$ satisfies $\kappa_{i, t} = P_{DG_i, \max}^t \beta_{DG_i, t}$ identically
and its objective equals the exact bilinear third-level dual objective (17a). -/
theorem cor_powerSingleLevel_exact_of_remark
    [Fintype m] [Fintype N_G] [Fintype N_DG] [Fintype T]
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {b : m → ℝ} {c : Y' → ℝ}
    {AΩ : Matrix (N_DG × T) kΩ ℝ} {bΩ : kΩ → ℝ} {PdgMin Pplus : N_DG × T → ℝ}
    {rPlus rMinus : N_G → T → ℝ} {psl : T → ℝ} {fPlus fMinus : N_DG → ℝ}
    {α : m → ℝ} {βDG γ δ PdgMax : N_DG × T → ℝ} {η : kΩ → ℝ} {κ η1 η2 η3 η4 : N_DG × T → ℝ}
    (hrPlus : ∀ g t, rPlus g t ≤ psl t) (hrMinus : ∀ g t, rMinus g t ≤ psl t)
    (hf : ∀ i, fPlus i ≤ fMinus i)
    (hFeas : IsPowerSecondLevelMcCormickPrimalFeasible A' aDG c AΩ bΩ PdgMin Pplus
      (fun it ↦ powerBetaLowerBound psl fPlus it.1 it.2)
      (fun it ↦ powerBetaUpperBound rPlus rMinus psl fPlus fMinus it.1 it.2)
      α βDG γ δ PdgMax η κ η1 η2 η3 η4) :
    (∀ it : N_DG × T, κ it = PdgMax it * βDG it) ∧
      powerSecondLevelMcCormickPrimalObj b α κ = powerThirdLevelDualObj b PdgMax α βDG := by
  rcases isPowerSecondLevelMcCormickPrimalFeasible_iff.mp hFeas with
    ⟨_, _, hγeq, hδeq, _, hmc, _, _, hγ, hδ, _, _, _⟩
  have hκEq : ∀ it : N_DG × T, κ it = PdgMax it * βDG it := by
    intro it
    have hEqBounds :=
      (remark_powerBetaBounds_eq rPlus rMinus psl fPlus fMinus it.1 it.2
        (fun g ↦ hrPlus g it.2) (fun g ↦ hrMinus g it.2) (hf it.1)).1
    exact (hmc it).eq_mul_of_beta_eq
      (by linarith [hδeq it, hδ it]) (by linarith [hγeq it, hγ it]) hEqBounds.symm
  refine ⟨hκEq, ?_⟩
  simp only [powerSecondLevelMcCormickPrimalObj_apply, powerThirdLevelDualObj_apply, hκEq]

private lemma dualOptimal_of_weak_duality_gap
    [Fintype m] [Fintype Y'] [Fintype N_DG] [Fintype T]
    {A' : Matrix m Y' ℝ} {aDG : Matrix m (N_DG × T) ℝ} {b : m → ℝ} {c : Y' → ℝ}
    {PdgMax : N_DG × T → ℝ} {y' : Y' → ℝ} {Pdg : N_DG × T → ℝ}
    {α : m → ℝ} {βDG : N_DG × T → ℝ}
    (hy : IsPowerThirdLevelPrimalFeasible A' aDG b PdgMax y' Pdg)
    (hαβ : IsPowerThirdLevelDualFeasible A' aDG c α βDG)
    (hGap : c ⬝ᵥ y' ≤ powerThirdLevelDualObj b PdgMax α βDG) :
    IsPowerThirdLevelDualOptimal A' aDG b c PdgMax α βDG := by
  rw [isPowerThirdLevelDualOptimal_iff]
  refine ⟨hαβ, fun α' βDG' hFeas' ↦ ?_⟩
  exact le_trans (powerThirdLevel_weak_duality hy hFeas') hGap

/-- Counterexample showing that the unattenuated lower bound $\beta_{DG_i, t}^* \geq p_{sl}^t -
f_i^+$ in Lemma 1 (`Lemma: betabounds_powerflow`, `powersystems_theory.tex:135-182`) can fail when
a distributed generator is at a non-root bus separated from the root bus by a thermally congested
branch: on a concrete 2-bus network (`Fin 2`, `nT = 1`, `N_G = Empty`, `N_S = Empty`, `L = Unit`,
`N_DG = Unit`) instantiated with the Section 3 matrices `(powerA', poweraDG, powerb, powerc)` where
bus `0` is the root bus, the DG unit is at bus `1` with $P_{DG, \max} = 2$, branch $(1, 0)$ has
reactance $1$ and thermal limit $s_{\max} = 1 < 2$, $P^d = 0$, $P_{fl} = 0$,
$P_{DG, \mathrm{forecast}} = 0$, $P_{DG, \min} = 0$, $p_{sl} = 5$, and $f^+ = f^- = 1$ (so
$p_{sl} - f^+ = 4 > 0$),
1. `IsPowerThirdLevelPrimalFeasible` coincides with `IntraDaySchedule.Feasible`, and every primal
   feasible `(y', Pdg)` satisfies $P_{DG} \leq 1$ and $c^\top y' \geq -4$;
2. the explicit point `(yStar, PdgStar)` with $P_{DG}^* = P_{DG}^{+, *} = p_{10}^* = \theta_1^* = 1$
   and $\Delta P_{sl}^* = -1$ is primal feasible with $P_{DG}^* = 1 < 2 = P_{DG, \max}$ and
   $c^\top y^* = -4$;
3. the explicit dual point `(\alphaStar, \betaDGStar)` with $\beta_{DG}^* = 0$ is dual optimal for
   (17) with objective $-4$; and
4. every optimal dual solution `(\alpha', \betaDG')` of (17) satisfies
   $\beta_{DG}' = 0 < 4 = p_{sl} - f^+$. -/
theorem lemma_betabounds_congested_branch_counterexample :
    let rootBus : Fin 2 := 0
    let dgBus : Unit → Fin 2 := fun _ ↦ 1
    let src : Unit → Fin 2 := fun _ ↦ 1
    let dst : Unit → Fin 2 := fun _ ↦ 0
    let reactance : Unit → ℝ := fun _ ↦ 1
    let sMax : Unit → ℝ := fun _ ↦ 1
    let Pd : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
    let Pfl : Fin 1 → ℝ := fun _ ↦ 0
    let Pforecast : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
    let PdgMin : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
    let PdgMax : Unit → Fin 1 → ℝ := fun _ _ ↦ 2
    let psl : Fin 1 → ℝ := fun _ ↦ 5
    let fPlus : Unit → ℝ := fun _ ↦ 1
    let fMinus : Unit → ℝ := fun _ ↦ 1
    let A' : Matrix (PowerRow (Fin 2) Unit Empty Unit Empty 1)
        (PowerY' Empty Unit Empty Unit (Fin 2) 1) ℝ :=
      powerA' rootBus Empty.elim Empty.elim src dst reactance Empty.elim 1
        Empty.elim Empty.elim Empty.elim Empty.elim
    let aDG : Matrix (PowerRow (Fin 2) Unit Empty Unit Empty 1) (Unit × Fin 1) ℝ :=
      poweraDG dgBus
    let b : PowerRow (Fin 2) Unit Empty Unit Empty 1 → ℝ :=
      powerb rootBus Pd Empty.elim Empty.elim Empty.elim Empty.elim Pforecast PdgMin sMax
        Empty.elim Empty.elim Empty.elim Empty.elim Pfl
    let c : PowerY' Empty Unit Empty Unit (Fin 2) 1 → ℝ :=
      powerc Empty.elim Empty.elim psl fPlus fMinus
    let yStar : PowerY' Empty Unit Empty Unit (Fin 2) 1 → ℝ := fun col ↦ match col with
      | .inl (.pdgPlus _ _) => 1
      | .inl (.deltaPsl _) => -1
      | .inl (.pBranch _ _) => 1
      | .inl (.theta k _) => if k = 1 then 1 else 0
      | _ => 0
    let PdgStar : Unit × Fin 1 → ℝ := fun _ ↦ 1
    let αStar : PowerRow (Fin 2) Unit Empty Unit Empty 1 → ℝ := fun r ↦ match r with
      | .eq11e true _ => 5
      | .eq11c true _ _ => 4
      | .eq13ab false k _ => if k = 1 then 4 else 0
      | .bnd14a true _ _ => 4
      | _ => 0
    let βDGStar : Unit × Fin 1 → ℝ := fun _ ↦ 0
    powerBetaLowerBound psl fPlus () 0 = 4 ∧
      (∀ (y' : PowerY' Empty Unit Empty Unit (Fin 2) 1 → ℝ) (Pdg : Unit × Fin 1 → ℝ),
        (IsPowerThirdLevelPrimalFeasible A' aDG b (Function.uncurry PdgMax) y' Pdg ↔
          (intraDayOfPowerY' Pfl y' Pdg).Feasible rootBus Empty.elim dgBus Empty.elim src dst
            reactance sMax Pd Empty.elim Empty.elim Empty.elim Empty.elim Empty.elim Pfl
            Pforecast PdgMin PdgMax Empty.elim Empty.elim Empty.elim Empty.elim 1
            Empty.elim Empty.elim Empty.elim Empty.elim) ∧
        (IsPowerThirdLevelPrimalFeasible A' aDG b (Function.uncurry PdgMax) y' Pdg →
          Pdg ((), 0) ≤ 1 ∧ (-4 : ℝ) ≤ c ⬝ᵥ y')) ∧
      (IsPowerThirdLevelPrimalFeasible A' aDG b (Function.uncurry PdgMax) yStar PdgStar ∧
        PdgStar ((), 0) = 1 ∧ 1 < PdgMax () 0 ∧ c ⬝ᵥ yStar = -4) ∧
      (IsPowerThirdLevelDualOptimal A' aDG b c (Function.uncurry PdgMax) αStar βDGStar ∧
        powerThirdLevelDualObj b (Function.uncurry PdgMax) αStar βDGStar = -4) ∧
      ∀ (α' : PowerRow (Fin 2) Unit Empty Unit Empty 1 → ℝ) (βDG' : Unit × Fin 1 → ℝ),
        IsPowerThirdLevelDualOptimal A' aDG b c (Function.uncurry PdgMax) α' βDG' →
          βDG' ((), 0) = 0 ∧ βDG' ((), 0) < powerBetaLowerBound psl fPlus () 0 := by
  intro rootBus dgBus src dst reactance sMax Pd Pfl Pforecast PdgMin PdgMax psl fPlus fMinus
    A' aDG b c yStar PdgStar αStar βDGStar
  have hFin1Def : (default : Fin 1) = 0 := rfl
  have hUnitDef : PUnit.unit = () := rfl
  have hBetaLower : powerBetaLowerBound psl fPlus () 0 = 4 := by
    simp only [powerBetaLowerBound_apply, psl, fPlus]
    norm_num
  have hc_dot : ∀ y' : PowerY' Empty Unit Empty Unit (Fin 2) 1 → ℝ,
      c ⬝ᵥ y' = 5 * y' (.inl (.deltaPsl 0)) + y' (.inl (.pdgPlus () 0)) +
        y' (.inl (.pdgMinus () 0)) := by
    intro y'
    rw [show c = powerc Empty.elim Empty.elim psl fPlus fMinus from rfl, powerc_dotProduct_eq]
    simp only [Fintype.sum_empty, Fintype.sum_unique, PUnit.default_eq_unit,
      hFin1Def, hUnitDef, psl, fPlus, fMinus, zero_add, one_mul]
    ring
  have hb11c : ∀ p i t, b (.eq11c p i t) = 0 := fun _ _ _ ↦ mul_zero _
  have hb11d : ∀ i t, b (.lb11d i t) = 0 := fun _ _ ↦ rfl
  have hb11e : ∀ p t, b (.eq11e p t) = 0 := fun _ _ ↦ rfl
  have hb12c : ∀ i t, b (.lb12c i t) = 0 := fun _ _ ↦ rfl
  have hb12d : ∀ i t, b (.ub12d i t) = 0 := fun _ _ ↦ rfl
  have hb13ab : ∀ p k t, b (.eq13ab p k t) = 0 := by
    intro p k t
    change (if p then (1 : ℝ) else -1) * (0 - if k = (0 : Fin 2) then 0 else 0) = 0
    simp
  have hb13c : ∀ p e t, b (.eq13c p e t) = 0 := fun _ _ _ ↦ rfl
  have hb14a : ∀ u e t, b (.bnd14a u e t) = -1 := fun _ _ _ ↦ rfl
  have hPrimalStar : IsPowerThirdLevelPrimalFeasible A' aDG b (Function.uncurry PdgMax)
      yStar PdgStar := by
    rw [isPowerThirdLevelPrimalFeasible_iff]
    refine ⟨fun r ↦ ?_, fun ⟨i, t⟩ ↦ ?_⟩
    · rw [show A' = powerA' rootBus Empty.elim Empty.elim src dst reactance Empty.elim 1
          Empty.elim Empty.elim Empty.elim Empty.elim from rfl,
        show aDG = poweraDG dgBus from rfl, powerA'_mulVec_add_poweraDG_mulVec]
      cases r with
      | eq11a _ g _ | bnd11b _ g _ | bnd12a _ g _ | bnd12b _ g _ => exact g.elim
      | bnd15a _ s _ | eq15b _ s _ | nonneg15c _ s _ | unit15d _ _ s _
      | bnd15e _ s _ | bnd15f _ s _ | ub15g s _ => exact s.elim
      | eq11c p i t => cases p <;> simp [hb11c, yStar, PdgStar]
      | lb11d i t => simp [hb11d, PdgStar]
      | eq11e p t => cases p <;> simp [hb11e, yStar]
      | lb12c i t => simp [hb12c, yStar]
      | ub12d i t => simp [hb12d, yStar]
      | eq13ab p k t =>
        fin_cases k <;> cases p <;>
          simp [hb13ab, rootBus, dgBus, src, dst, yStar, PdgStar, nodalNetOutflow_apply]
      | eq13c p e t => cases p <;> simp [hb13c, reactance, src, dst, yStar]
      | bnd14a u e t => cases u <;> simp [hb14a, yStar]
    · simp only [Function.uncurry_apply_pair, PdgMax, PdgStar]
      norm_num
  have hcStar : c ⬝ᵥ yStar = -4 := by
    rw [hc_dot]
    simp [yStar]
    norm_num
  have hSumα : ∀ f : PowerRow (Fin 2) Unit Empty Unit Empty 1 → ℝ,
      (∑ r : PowerRow (Fin 2) Unit Empty Unit Empty 1, f r * αStar r) =
        4 * f (.eq11c true () 0) + 5 * f (.eq11e true 0) +
          4 * f (.eq13ab false 1 0) + 4 * f (.bnd14a true () 0) := by
    intro f
    rw [sum_powerRow]
    simp only [Fintype.sum_empty, Fintype.sum_bool, Fintype.sum_unique, Fin.sum_univ_two,
      PUnit.default_eq_unit, hFin1Def, hUnitDef, Fin.isValue, αStar, ↓reduceIte, zero_ne_one]
    ring
  have hDualFeasStar : IsPowerThirdLevelDualFeasible A' aDG c αStar βDGStar := by
    rw [isPowerThirdLevelDualFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext col
      rw [mulVec, dotProduct]
      have hT : (∑ r, (A')ᵀ col r * αStar r) = ∑ r, A' r col * αStar r := rfl
      rw [hT, hSumα]
      rcases col with v | (⟨s, _⟩ | ⟨s, _⟩)
      · cases v with
        | pgReg g _ | pgPlus g _ | pgMinus g _ => exact g.elim
        | pch s _ | pdch s _ | soc s _ => exact s.elim
        | pdgPlus i t =>
          cases i; obtain rfl : t = 0 := Subsingleton.elim t 0
          change 4 * (if () = () ∧ (0 : Fin 1) = 0 then -(if true then (1 : ℝ) else -1) else 0) +
              5 * (if (0 : Fin 1) = 0 then (if true then (1 : ℝ) else -1) else 0) +
              4 * (0 : ℝ) + 4 * (0 : ℝ) = 1
          norm_num
        | pdgMinus i t =>
          cases i; obtain rfl : t = 0 := Subsingleton.elim t 0
          change 4 * (if () = () ∧ (0 : Fin 1) = 0 then -(if true then (1 : ℝ) else -1) else 0) +
              5 * (if (0 : Fin 1) = 0 then (if true then (1 : ℝ) else -1) else 0) +
              4 * (0 : ℝ) + 4 * (0 : ℝ) = 1
          norm_num
        | deltaPsl t =>
          obtain rfl : t = 0 := Subsingleton.elim t 0
          change 4 * (0 : ℝ) +
              5 * (if (0 : Fin 1) = 0 then (if true then (1 : ℝ) else -1) else 0) +
              4 * (if (0 : Fin 1) = 0 then
                (if (1 : Fin 2) = 0 then (if false then (1 : ℝ) else -1) else 0) else 0) +
              4 * (0 : ℝ) = 5
          simp [one_ne_zero]
        | pBranch e t =>
          cases e; obtain rfl : t = 0 := Subsingleton.elim t 0
          change 4 * (0 : ℝ) + 5 * (0 : ℝ) +
              4 * (if (0 : Fin 1) = 0 then (if false then (1 : ℝ) else -1) *
                (-(if (1 : Fin 2) = 1 then 1 else 0) +
                  (if (0 : Fin 2) = 1 then 1 else 0)) else 0) +
              4 * (if () = () ∧ (0 : Fin 1) = 0 then (if true then (-1 : ℝ) else 1) else 0) = 0
          simp [zero_ne_one]
        | theta _ _ =>
          change 4 * (0 : ℝ) + 5 * (0 : ℝ) + 4 * (0 : ℝ) + 4 * (0 : ℝ) = 0
          norm_num
      · exact s.elim
      · exact s.elim
    · rintro ⟨i, t⟩
      cases i; obtain rfl : t = 0 := Subsingleton.elim t 0
      rw [mulVec, dotProduct]
      have hT : (∑ r, aDGᵀ ((), 0) r * αStar r) = ∑ r, aDG r ((), 0) * αStar r := rfl
      rw [hT, hSumα]
      change 4 * (if () = () ∧ (0 : Fin 1) = 0 then (if true then (1 : ℝ) else -1) else 0) +
          5 * (0 : ℝ) +
          4 * (if (0 : Fin 1) = 0 then
            (if (1 : Fin 2) = 1 then (if false then (1 : ℝ) else -1) else 0) else 0) +
          4 * (0 : ℝ) - 0 = 0
      norm_num
    · intro r
      cases r with
      | eq11e p _ => cases p <;> simp [αStar]
      | eq11c p _ _ => cases p <;> simp [αStar]
      | eq13ab p _ _ =>
        cases p
        · simp only [αStar]; split_ifs <;> norm_num
        · simp [αStar]
      | bnd14a u _ _ => cases u <;> simp [αStar]
      | _ => simp [αStar]
    · intro _; simp [βDGStar]
  have hDualObjStar :
      powerThirdLevelDualObj b (Function.uncurry PdgMax) αStar βDGStar = -4 := by
    rw [powerThirdLevelDualObj_apply, dotProduct, hSumα]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, βDGStar, mul_zero, sub_zero,
      hb11c, hb11e, hb13ab, hb14a]
    norm_num
  have hDualOptStar := dualOptimal_of_weak_duality_gap hPrimalStar hDualFeasStar
    (by linarith [hcStar, hDualObjStar])
  refine ⟨hBetaLower, fun y' Pdg ↦ ⟨?_, fun hFeas ↦ ?_⟩,
    ⟨hPrimalStar, rfl, by norm_num [PdgMax], hcStar⟩, ⟨hDualOptStar, hDualObjStar⟩, ?_⟩
  · rw [← isPowerThirdLevelPrimalFeasible_power_and_binary_iff
      (fun _ ↦ zero_lt_one) (fun s ↦ s.elim)]
    exact ⟨fun h ↦ ⟨h, fun ⟨s, _⟩ ↦ s.elim⟩, fun h ↦ h.1⟩
  · rw [isPowerThirdLevelPrimalFeasible_iff] at hFeas
    have hRow := hFeas.1
    have h11cT := hRow (.eq11c true () 0)
    have h11cF := hRow (.eq11c false () 0)
    have h11eT := hRow (.eq11e true 0)
    have h11eF := hRow (.eq11e false 0)
    have h13abF := hRow (.eq13ab false 1 0)
    have h14aT := hRow (.bnd14a true () 0)
    rw [show A' = powerA' rootBus Empty.elim Empty.elim src dst reactance Empty.elim 1
        Empty.elim Empty.elim Empty.elim Empty.elim from rfl,
      show aDG = poweraDG dgBus from rfl, powerA'_mulVec_add_poweraDG_mulVec]
      at h11cT h11cF h11eT h11eF h13abF h14aT
    simp only [hb11c, hb11e, hb13ab, hb14a, rootBus, dgBus, src, dst, Bool.false_eq_true,
      ↓reduceIte, one_mul, neg_one_mul, sub_zero, zero_add, add_zero, Fintype.sum_empty,
      Fintype.sum_unique, PUnit.default_eq_unit, hUnitDef, nodalNetOutflow_apply, Fin.isValue,
      one_ne_zero, zero_ne_one] at h11cT h11cF h11eT h11eF h13abF h14aT
    have hPdgLe1 : Pdg ((), 0) ≤ 1 := by linarith
    refine ⟨hPdgLe1, ?_⟩
    rw [hc_dot]
    linarith
  · intro α' βDG' hOpt'
    rw [isPowerThirdLevelDualOptimal_iff] at hOpt'
    have hGe : -4 ≤ powerThirdLevelDualObj b (Function.uncurry PdgMax) α' βDG' := by
      have h1 := hOpt'.2 αStar βDGStar hDualFeasStar
      linarith [h1, hDualObjStar]
    have hPrimalHalf : IsPowerThirdLevelPrimalFeasible A' aDG b PdgStar yStar PdgStar :=
      isPowerThirdLevelPrimalFeasible_iff.mpr
        ⟨(isPowerThirdLevelPrimalFeasible_iff.mp hPrimalStar).1, fun _ ↦ le_rfl⟩
    have hWeakHalf := powerThirdLevel_weak_duality hPrimalHalf hOpt'.1
    have hObjRel :
        powerThirdLevelDualObj b (Function.uncurry PdgMax) α' βDG' =
          powerThirdLevelDualObj b PdgStar α' βDG' - βDG' ((), 0) := by
      simp only [powerThirdLevelDualObj_apply, Fintype.sum_prod_type, Fintype.sum_unique,
        PUnit.default_eq_unit, hFin1Def, hUnitDef, Function.uncurry_apply_pair, PdgMax, PdgStar]
      ring
    have hBetaNonneg : 0 ≤ βDG' ((), 0) :=
      (isPowerThirdLevelDualFeasible_iff.mp hOpt'.1).2.2.2 ((), 0)
    have hBetaZero : βDG' ((), 0) = 0 := by
      linarith [hGe, hWeakHalf, hcStar, hObjRel, hBetaNonneg]
    refine ⟨hBetaZero, ?_⟩
    rw [hBetaZero, hBetaLower]
    norm_num

/-- Counterexample showing that the literal Lemma 1 upper bound
$\beta_{DG_i, t}^* \leq \beta_{i, t}^+$ on the third-level dual LP (17) fails when
$\beta_{i, t}^+ < 0$ (`powersystems_theory.tex:135-182`,
`PowerSystemsEquiv.powerThirdLevelDual_rootBus_bounds_of_zeroGap`):
on a 1-bus single-period network (`B = Unit`, `L = Empty`, `N_G = Unit`, `N_DG = Unit`,
`N_S = Empty`, `nT = 1`) with $P^d = 2$, $P_G = 1$, $P_{G,\min} = 0$, $P_{G,\max} = 5$,
$P_{G,\max}^+ = 1$, $P_{G,\min}^- = -1$, $P_{fl} = 0$, $P_{DG,\text{forecast}} = 1$,
$P_{DG,\min} = 0$, $P_{DG,\max} = 1/2$, $r^+ = 4$, $r^- = 2$, $p_{sl} = 1$, and $f^+ = f^- = 5$,
1. $\beta^+ = \max\{1, 4, 2\} - \min\{5, 5\} = -1 < 0$;
2. the primal point `(yStar, PdgStar)` with $P_{G,\text{reg}}^* = P_G^{+,*} = 0$, $P_G^{-,*} = -1$,
   $P_{DG}^* = P_{DG}^{+,*} = 0$, $P_{DG}^{-,*} = -1$, and $\Delta P_{sl}^* = 2$ is primal feasible
   in (16) with $P_{DG}^* = 0 < 1/2 = P_{DG,\max}$ and $c^\top y^* = -5$;
3. the dual point `(αStar, βDGStar)` with $\beta_{DG}^* = 0$ is dual optimal for (17) with
   objective $-5$; and
4. every optimal dual solution `(α', βDG')` of (17) satisfies
   $\beta_{DG}' = 0$ and $\beta^+ = -1 < 0 \leq \beta_{DG}'$. -/
theorem lemma_betabounds_upper_neg_counterexample :
    let rootBus : Unit := ()
    let genBus : Unit → Unit := fun _ ↦ ()
    let dgBus : Unit → Unit := fun _ ↦ ()
    let Pd : Unit → Fin 1 → ℝ := fun _ _ ↦ 2
    let PG : Unit → Fin 1 → ℝ := fun _ _ ↦ 1
    let PGmin : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
    let PGmax : Unit → Fin 1 → ℝ := fun _ _ ↦ 5
    let PGplusMax : Unit → Fin 1 → ℝ := fun _ _ ↦ 1
    let PGminusMin : Unit → Fin 1 → ℝ := fun _ _ ↦ -1
    let Pfl : Fin 1 → ℝ := fun _ ↦ 0
    let Pforecast : Unit → Fin 1 → ℝ := fun _ _ ↦ 1
    let PdgMin : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
    let PdgMax : Unit → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    let rPlus : Unit → Fin 1 → ℝ := fun _ _ ↦ 4
    let rMinus : Unit → Fin 1 → ℝ := fun _ _ ↦ 2
    let psl : Fin 1 → ℝ := fun _ ↦ 1
    let fPlus : Unit → ℝ := fun _ ↦ 5
    let fMinus : Unit → ℝ := fun _ ↦ 5
    let A' : Matrix (PowerRow Unit Empty Unit Unit Empty 1)
        (PowerY' Unit Unit Empty Empty Unit 1) ℝ :=
      powerA' rootBus genBus Empty.elim Empty.elim Empty.elim Empty.elim Empty.elim 1
        Empty.elim Empty.elim Empty.elim Empty.elim
    let aDG : Matrix (PowerRow Unit Empty Unit Unit Empty 1) (Unit × Fin 1) ℝ :=
      poweraDG dgBus
    let b : PowerRow Unit Empty Unit Unit Empty 1 → ℝ :=
      powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin Empty.elim
        Empty.elim Empty.elim Empty.elim PG Pfl
    let c : PowerY' Unit Unit Empty Empty Unit 1 → ℝ :=
      powerc rPlus rMinus psl fPlus fMinus
    let yStar : PowerY' Unit Unit Empty Empty Unit 1 → ℝ := fun col ↦ match col with
      | .inl (.pgMinus _ _) => -1
      | .inl (.pdgMinus _ _) => -1
      | .inl (.deltaPsl _) => 2
      | _ => 0
    let PdgStar : Unit × Fin 1 → ℝ := fun _ ↦ 0
    let αStar : PowerRow Unit Empty Unit Unit Empty 1 → ℝ := fun r ↦ match r with
      | .eq11e true 0 => 1
      | .bnd12a false () 0 => 3
      | .bnd12b false () 0 => 1
      | .eq11c false () 0 => 4
      | .lb11d () 0 => 4
      | _ => 0
    let βDGStar : Unit × Fin 1 → ℝ := fun _ ↦ 0
    powerBetaUpperBound rPlus rMinus psl fPlus fMinus () 0 = -1 ∧
      IsDayAheadFeasible Pd Pforecast PGmin PGmax PG Pfl ∧
      (IsPowerThirdLevelPrimalFeasible A' aDG b (Function.uncurry PdgMax) yStar PdgStar ∧
        PdgStar ((), 0) = 0 ∧ PdgStar ((), 0) < PdgMax () 0 ∧ c ⬝ᵥ yStar = -5) ∧
      (IsPowerThirdLevelDualOptimal A' aDG b c (Function.uncurry PdgMax) αStar βDGStar ∧
        powerThirdLevelDualObj b (Function.uncurry PdgMax) αStar βDGStar = -5) ∧
      ∀ (α' : PowerRow Unit Empty Unit Unit Empty 1 → ℝ) (βDG' : Unit × Fin 1 → ℝ),
        IsPowerThirdLevelDualOptimal A' aDG b c (Function.uncurry PdgMax) α' βDG' →
          βDG' ((), 0) = 0 ∧ 0 ≤ βDG' ((), 0) ∧
            powerBetaUpperBound rPlus rMinus psl fPlus fMinus () 0 < βDG' ((), 0) := by
  intro rootBus genBus dgBus Pd PG PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax
    rPlus rMinus psl fPlus fMinus A' aDG b c yStar PdgStar αStar βDGStar
  have hFin1Def : (default : Fin 1) = 0 := rfl
  have hUnitDef : PUnit.unit = () := rfl
  have hBetaUpper : powerBetaUpperBound rPlus rMinus psl fPlus fMinus () 0 = -1 := by
    have hLb := rPlus_sub_min_le_powerBetaUpperBound rPlus rMinus psl fPlus fMinus () () 0
    norm_num [rPlus, fPlus, fMinus] at hLb
    have hUb : powerBetaUpperBound rPlus rMinus psl fPlus fMinus () 0 ≤ -1 := by
      rw [powerBetaUpperBound_apply]
      have hf : min (fPlus ()) (fMinus ()) = 5 := by norm_num [fPlus, fMinus]
      rw [hf, sub_le_iff_le_add]
      refine le_trans ?_ (by norm_num : (4 : ℝ) ≤ -1 + 5)
      refine Finset.sup'_le _ _ fun o _ ↦ ?_
      cases o with
      | none => norm_num [psl]
      | some g => norm_num [rPlus, rMinus]
    exact le_antisymm hUb hLb
  have hDA : IsDayAheadFeasible Pd Pforecast PGmin PGmax PG Pfl := by
    rw [isDayAheadFeasible_iff]
    refine ⟨fun t ↦ ?_, fun _ _ ↦ by norm_num [PGmin, PG, PGmax]⟩
    obtain rfl : t = 0 := Subsingleton.elim t 0
    simp only [Fintype.sum_unique, Pfl, Pd, PG, Pforecast]
    norm_num
  have hPrimalStar :
      IsPowerThirdLevelPrimalFeasible A' aDG b (Function.uncurry PdgMax) yStar PdgStar := by
    have hb11b : ∀ u g t, b (.bnd11b u g t) = if u then -5 else 0 := fun u _ _ ↦ by
      cases u <;> rfl
    have hb11d : ∀ i t, b (.lb11d i t) = 0 := fun _ _ ↦ rfl
    have hb12a : ∀ u g t, b (.bnd12a u g t) = if u then -1 else 0 := fun u _ _ ↦ by
      cases u <;> rfl
    have hb12c : ∀ i t, b (.lb12c i t) = 0 := fun _ _ ↦ rfl
    rw [isPowerThirdLevelPrimalFeasible_iff]
    refine ⟨fun r ↦ ?_, fun ⟨i, t⟩ ↦ ?_⟩
    · rw [show A' = powerA' rootBus genBus Empty.elim Empty.elim Empty.elim Empty.elim Empty.elim 1
          Empty.elim Empty.elim Empty.elim Empty.elim from rfl,
        show aDG = poweraDG dgBus from rfl, powerA'_mulVec_add_poweraDG_mulVec]
      cases r with
      | eq13c _ e _ | bnd14a _ e _ => exact e.elim
      | bnd15a _ s _ | eq15b _ s _ | nonneg15c _ s _ | unit15d _ _ s _
      | bnd15e _ s _ | bnd15f _ s _ | ub15g s _ => exact s.elim
      | eq11a p g t =>
        cases g; obtain rfl : t = 0 := Subsingleton.elim t 0
        rw [show b = powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin
          Empty.elim Empty.elim Empty.elim Empty.elim PG Pfl from rfl, powerb_eq11a]
        cases p <;> simp only [PG, yStar] <;> norm_num
      | bnd11b u g t =>
        cases g; obtain rfl : t = 0 := Subsingleton.elim t 0
        cases u <;> simp only [hb11b, Bool.false_eq_true, ↓reduceIte, yStar] <;> norm_num
      | eq11c p i t =>
        cases i; obtain rfl : t = 0 := Subsingleton.elim t 0
        rw [show b = powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin
          Empty.elim Empty.elim Empty.elim Empty.elim PG Pfl from rfl, powerb_eq11c]
        cases p <;> simp only [Pforecast, yStar, PdgStar] <;> norm_num
      | lb11d i t =>
        cases i; obtain rfl : t = 0 := Subsingleton.elim t 0
        simp only [hb11d, PdgStar, le_refl]
      | eq11e p t =>
        obtain rfl : t = 0 := Subsingleton.elim t 0
        rw [show b = powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin
          Empty.elim Empty.elim Empty.elim Empty.elim PG Pfl from rfl, powerb_eq11e]
        cases p <;> simp only [Fintype.sum_empty, Fintype.sum_unique, yStar] <;> norm_num
      | bnd12a u g t =>
        cases g; obtain rfl : t = 0 := Subsingleton.elim t 0
        cases u <;> simp only [hb12a, Bool.false_eq_true, ↓reduceIte, yStar] <;> norm_num
      | bnd12b u g t =>
        cases g; obtain rfl : t = 0 := Subsingleton.elim t 0
        rw [show b = powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin
          Empty.elim Empty.elim Empty.elim Empty.elim PG Pfl from rfl, powerb_bnd12b]
        cases u <;> simp only [PGminusMin, yStar] <;> norm_num
      | lb12c i t =>
        cases i; obtain rfl : t = 0 := Subsingleton.elim t 0
        simp only [hb12c, yStar, le_refl]
      | ub12d i t =>
        cases i; obtain rfl : t = 0 := Subsingleton.elim t 0
        rw [show b = powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin
          Empty.elim Empty.elim Empty.elim Empty.elim PG Pfl from rfl, powerb_ub12d]
        simp only [yStar]; norm_num
      | eq13ab p k t =>
        cases k; obtain rfl : t = 0 := Subsingleton.elim t 0
        rw [show b = powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin
          Empty.elim Empty.elim Empty.elim Empty.elim PG Pfl from rfl, powerb_eq13ab]
        cases p <;> simp only [rootBus, genBus, dgBus, Pd, Pfl, nodalNetOutflow_apply,
          Fintype.sum_empty, Fintype.sum_unique, ↓reduceIte, Bool.false_eq_true, yStar,
          PdgStar] <;> norm_num
    · simp only [Function.uncurry_apply_pair, PdgMax, PdgStar]
      norm_num
  have hcStar : c ⬝ᵥ yStar = -5 := by
    rw [show c = powerc rPlus rMinus psl fPlus fMinus from rfl, powerc_dotProduct_eq]
    simp only [Fintype.sum_unique, rPlus, rMinus, psl, fPlus, fMinus, yStar]
    norm_num
  have hSumα : ∀ f : PowerRow Unit Empty Unit Unit Empty 1 → ℝ,
      (∑ r : PowerRow Unit Empty Unit Unit Empty 1, f r * αStar r) =
        f (.eq11e true 0) + 3 * f (.bnd12a false () 0) + f (.bnd12b false () 0) +
          4 * f (.eq11c false () 0) + 4 * f (.lb11d () 0) := by
    intro f
    rw [sum_powerRow]
    simp only [Fintype.sum_empty, Fintype.sum_bool, Fintype.sum_unique, PUnit.default_eq_unit,
      hFin1Def, hUnitDef, αStar]
    norm_num
    ring
  have hDualFeasStar : IsPowerThirdLevelDualFeasible A' aDG c αStar βDGStar := by
    rw [isPowerThirdLevelDualFeasible_iff]
    refine ⟨?_, ?_, ?_, fun _ ↦ by norm_num [βDGStar]⟩
    · ext col
      rw [mulVec, dotProduct]
      have hT : (∑ r, (A')ᵀ col r * αStar r) = ∑ r, A' r col * αStar r := rfl
      rw [hT, hSumα]
      rw [show A' = powerA' rootBus genBus Empty.elim Empty.elim Empty.elim Empty.elim Empty.elim 1
        Empty.elim Empty.elim Empty.elim Empty.elim from rfl]
      rcases col with v | (⟨s, _⟩ | ⟨s, _⟩)
      · cases v with
        | pch s _ | pdch s _ | soc s _ => exact s.elim
        | pBranch e _ => exact e.elim
        | pgReg g t =>
          cases g; obtain rfl : t = 0 := Subsingleton.elim t 0
          rw [show c (.inl (.pgReg () 0)) = 0 from rfl]
          simp only [powerA'_eq11e, powerA'_bnd12a, powerA'_bnd12b, powerA'_eq11c, powerA'_lb11d]
          norm_num
        | pgPlus g t =>
          cases g; obtain rfl : t = 0 := Subsingleton.elim t 0
          rw [show c (.inl (.pgPlus () 0)) = 4 from rfl]
          simp only [powerA'_eq11e, powerA'_bnd12a, powerA'_bnd12b, powerA'_eq11c, powerA'_lb11d,
            and_self, ↓reduceIte, Bool.false_eq_true]
          norm_num
        | pgMinus g t =>
          cases g; obtain rfl : t = 0 := Subsingleton.elim t 0
          rw [show c (.inl (.pgMinus () 0)) = 2 from rfl]
          simp only [powerA'_eq11e, powerA'_bnd12a, powerA'_bnd12b, powerA'_eq11c, powerA'_lb11d,
            and_self, ↓reduceIte, Bool.false_eq_true]
          norm_num
        | pdgPlus i t =>
          cases i; obtain rfl : t = 0 := Subsingleton.elim t 0
          rw [show c (.inl (.pdgPlus () 0)) = 5 from rfl]
          simp only [powerA'_eq11e, powerA'_bnd12a, powerA'_bnd12b, powerA'_eq11c, powerA'_lb11d,
            and_self, ↓reduceIte, Bool.false_eq_true]
          norm_num
        | pdgMinus i t =>
          cases i; obtain rfl : t = 0 := Subsingleton.elim t 0
          rw [show c (.inl (.pdgMinus () 0)) = 5 from rfl]
          simp only [powerA'_eq11e, powerA'_bnd12a, powerA'_bnd12b, powerA'_eq11c, powerA'_lb11d,
            and_self, ↓reduceIte, Bool.false_eq_true]
          norm_num
        | deltaPsl t =>
          obtain rfl : t = 0 := Subsingleton.elim t 0
          rw [show c (.inl (.deltaPsl 0)) = 1 from rfl]
          simp only [powerA'_eq11e, powerA'_bnd12a, powerA'_bnd12b, powerA'_eq11c, powerA'_lb11d,
            ↓reduceIte]
          norm_num
        | theta b t =>
          cases b; obtain rfl : t = 0 := Subsingleton.elim t 0
          rw [show c (.inl (.theta () 0)) = 0 from rfl]
          simp only [powerA'_eq11e, powerA'_bnd12a, powerA'_bnd12b, powerA'_eq11c, powerA'_lb11d]
          norm_num
      · exact s.elim
      · exact s.elim
    · rintro ⟨i, t⟩
      cases i; obtain rfl : t = 0 := Subsingleton.elim t 0
      rw [mulVec, dotProduct]
      have hT : (∑ r, aDGᵀ ((), 0) r * αStar r) = ∑ r, aDG r ((), 0) * αStar r := rfl
      have ha11e : aDG (.eq11e true 0) ((), 0) = 0 := rfl
      have ha12a : aDG (.bnd12a false () 0) ((), 0) = 0 := rfl
      have ha12b : aDG (.bnd12b false () 0) ((), 0) = 0 := rfl
      have ha11c : aDG (.eq11c false () 0) ((), 0) =
          if () = () ∧ (0 : Fin 1) = 0 then -1 else 0 := rfl
      have ha11d : aDG (.lb11d () 0) ((), 0) =
          if () = () ∧ (0 : Fin 1) = 0 then 1 else 0 := rfl
      rw [hT, hSumα, ha11e, ha12a, ha12b, ha11c, ha11d]
      simp only [and_self, ↓reduceIte, βDGStar]
      norm_num
    · intro r
      cases r with
      | eq11e p t =>
        obtain rfl : t = 0 := Subsingleton.elim t 0
        cases p <;> norm_num [αStar]
      | bnd12a u g t =>
        cases g; obtain rfl : t = 0 := Subsingleton.elim t 0
        cases u <;> norm_num [αStar]
      | bnd12b u g t =>
        cases g; obtain rfl : t = 0 := Subsingleton.elim t 0
        cases u <;> norm_num [αStar]
      | eq11c p i t =>
        cases i; obtain rfl : t = 0 := Subsingleton.elim t 0
        cases p <;> norm_num [αStar]
      | lb11d i t =>
        cases i; obtain rfl : t = 0 := Subsingleton.elim t 0
        norm_num [αStar]
      | _ => simp only [αStar, le_refl]
  have hDualObjStar :
      powerThirdLevelDualObj b (Function.uncurry PdgMax) αStar βDGStar = -5 := by
    have hb12a : b (.bnd12a false () 0) = 0 := rfl
    have hb11d : b (.lb11d () 0) = 0 := rfl
    rw [powerThirdLevelDualObj_apply, dotProduct, hSumα, hb12a, hb11d,
      show b = powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin
        Empty.elim Empty.elim Empty.elim Empty.elim PG Pfl from rfl,
      powerb_eq11e, powerb_bnd12b, powerb_eq11c]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, βDGStar, mul_zero, sub_zero,
      PGminusMin, Pforecast]
    norm_num
  have hDualOptStar := dualOptimal_of_weak_duality_gap hPrimalStar hDualFeasStar
    (by linarith [hcStar, hDualObjStar])
  refine ⟨hBetaUpper, hDA, ⟨hPrimalStar, rfl, by norm_num [PdgMax], hcStar⟩,
    ⟨hDualOptStar, hDualObjStar⟩, ?_⟩
  intro α' βDG' hOpt'
  rw [isPowerThirdLevelDualOptimal_iff] at hOpt'
  have hGe : -5 ≤ powerThirdLevelDualObj b (Function.uncurry PdgMax) α' βDG' := by
    linarith [hOpt'.2 αStar βDGStar hDualFeasStar, hDualObjStar]
  have hGap : c ⬝ᵥ yStar ≤ powerThirdLevelDualObj b (Function.uncurry PdgMax) α' βDG' := by
    linarith [hcStar, hGe]
  have hCS := (powerThirdLevel_complementary_slackness hPrimalStar hOpt'.1 hGap).2 ((), 0)
  simp only [Function.uncurry_apply_pair, PdgMax, PdgStar, sub_zero] at hCS
  have hBetaZero : βDG' ((), 0) = 0 := by
    rcases mul_eq_zero.mp hCS with h0 | h1
    · exact h0
    · norm_num at h1
  have hBetaNonneg : 0 ≤ βDG' ((), 0) :=
    (isPowerThirdLevelDualFeasible_iff.mp hOpt'.1).2.2.2 ((), 0)
  refine ⟨hBetaZero, hBetaNonneg, ?_⟩
  rw [hBetaZero, hBetaUpper]
  norm_num

private noncomputable def storA' :
    Matrix (PowerRow (Fin 2) Unit Unit Unit Unit 2) (PowerY' Unit Unit Unit Unit (Fin 2) 2) ℝ :=
  powerA' (0 : Fin 2) (fun _ : Unit ↦ (1 : Fin 2)) (fun _ : Unit ↦ (1 : Fin 2))
    (fun _ : Unit ↦ (0 : Fin 2)) (fun _ : Unit ↦ (1 : Fin 2)) (fun _ : Unit ↦ (1 : ℝ))
    (fun _ : Unit ↦ (1 : ℝ)) (1 : ℝ) (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (10 : ℝ))
    (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (10 : ℝ))

private def storaDG : Matrix (PowerRow (Fin 2) Unit Unit Unit Unit 2) (Unit × Fin 2) ℝ :=
  poweraDG (L := Unit) (N_G := Unit) (N_S := Unit) (fun _ : Unit ↦ (1 : Fin 2))

private def storc : PowerY' Unit Unit Unit Unit (Fin 2) 2 → ℝ :=
  powerc (fun _ t ↦ if t = (0 : Fin 2) then (1 : ℝ) else 10) (fun _ _ ↦ 0) (fun _ ↦ 1)
    (fun _ ↦ 0) (fun _ ↦ 0)

private def storαStar : PowerRow (Fin 2) Unit Unit Unit Unit 2 → ℝ
  | .eq11e true _ => 1
  | .eq11c true () _ => 1
  | .eq13ab true 1 _ => 9
  | .eq11a false () _ => 9
  | .bnd12a true () t => if t = 0 then 9 else 0
  | .bnd12b true () _ => 10
  | .bnd14a true () _ => 9
  | .eq15b false () _ => 10
  | .bnd15a false () t => if t = 1 then 10 else 0
  | _ => 0

private def storzParam (q : ℝ) : IntraDaySchedule Unit Unit Unit Unit (Fin 2) 2 where
  PGreg _ t := if t = 0 then 0 else 2 - q
  PGplus _ t := if t = 0 then 0 else 2 - q
  PGminus _ _ := 0
  Pdg _ t := if t = 0 then q else 0
  PdgPlus _ _ := 0
  PdgMinus _ t := if t = 0 then q - 1 else 0
  Psl _ := 0
  Pch _ t := if t = 0 then q else 0
  Pdch _ t := if t = 0 then 0 else q
  soc _ t := if t = 0 then q else 0
  μch _ t := if t = 0 then 1 else 0
  μdch _ t := if t = 0 then 0 else 1
  pBranch _ _ := 0
  θ _ _ := 0

private lemma storαStar_sum (f : PowerRow (Fin 2) Unit Unit Unit Unit 2 → ℝ) :
    (∑ r : PowerRow (Fin 2) Unit Unit Unit Unit 2, f r * storαStar r) =
      f (.eq11e true 0) + f (.eq11e true 1) +
        f (.eq11c true () 0) + f (.eq11c true () 1) +
        9 * f (.eq13ab true 1 0) + 9 * f (.eq13ab true 1 1) +
        9 * f (.eq11a false () 0) + 9 * f (.eq11a false () 1) +
        9 * f (.bnd12a true () 0) +
        10 * f (.bnd12b true () 0) + 10 * f (.bnd12b true () 1) +
        9 * f (.bnd14a true () 0) + 9 * f (.bnd14a true () 1) +
        10 * f (.eq15b false () 0) + 10 * f (.eq15b false () 1) +
        10 * f (.bnd15a false () 1) := by
  have hUnitDef : PUnit.unit = () := rfl
  rw [sum_powerRow]
  simp only [Fintype.sum_bool, Fintype.sum_unique, Fin.sum_univ_two, PUnit.default_eq_unit,
    hUnitDef, Fin.isValue, storαStar]
  norm_num
  ring

private lemma storαStar_dualFeasible :
    IsPowerThirdLevelDualFeasible storA' storaDG storc storαStar (fun _ ↦ 10) := by
  rw [isPowerThirdLevelDualFeasible_iff]
  refine ⟨?_, ?_, ?_, fun _ ↦ by norm_num⟩
  · ext col
    rw [mulVec, dotProduct]
    have hT : (∑ r, storA'ᵀ col r * storαStar r) = ∑ r, storA' r col * storαStar r := rfl
    rw [hT, storαStar_sum]
    rcases col with v | (⟨s, t⟩ | ⟨s, t⟩)
    · cases v with
      | pgReg g t =>
        cases g; fin_cases t <;>
          · rw [show storc (.inl (.pgReg () _)) = 0 from rfl]
            simp only [storA', powerA'_eq11e, powerA'_eq11c, powerA'_eq13ab, powerA'_eq11a,
              powerA'_bnd12a, powerA'_bnd12b, powerA'_bnd14a, powerA'_eq15b, powerA'_bnd15a,
              Fin.isValue, ↓reduceIte]
            norm_num
      | pgPlus g t =>
        cases g
        have hcPgPlus : ∀ t', storc (.inl (.pgPlus () t')) = if t' = 0 then 1 else 10 :=
          fun _ ↦ rfl
        fin_cases t <;>
          · rw [hcPgPlus]
            simp only [storA', powerA'_eq11e, powerA'_eq11c, powerA'_eq13ab, powerA'_eq11a,
              powerA'_bnd12a, powerA'_bnd12b, powerA'_bnd14a, powerA'_eq15b, powerA'_bnd15a,
              Fin.isValue, ↓reduceIte, Bool.false_eq_true]
            norm_num
      | pgMinus g t =>
        cases g; fin_cases t <;>
          · rw [show storc (.inl (.pgMinus () _)) = 0 from rfl]
            simp only [storA', powerA'_eq11e, powerA'_eq11c, powerA'_eq13ab, powerA'_eq11a,
              powerA'_bnd12a, powerA'_bnd12b, powerA'_bnd14a, powerA'_eq15b, powerA'_bnd15a,
              Fin.isValue, ↓reduceIte, Bool.false_eq_true]
            norm_num
      | pdgPlus i t =>
        cases i; fin_cases t <;>
          · rw [show storc (.inl (.pdgPlus () _)) = 0 from rfl]
            simp only [storA', powerA'_eq11e, powerA'_eq11c, powerA'_eq13ab, powerA'_eq11a,
              powerA'_bnd12a, powerA'_bnd12b, powerA'_bnd14a, powerA'_eq15b, powerA'_bnd15a,
              Fin.isValue, ↓reduceIte]
            norm_num
      | pdgMinus i t =>
        cases i; fin_cases t <;>
          · rw [show storc (.inl (.pdgMinus () _)) = 0 from rfl]
            simp only [storA', powerA'_eq11e, powerA'_eq11c, powerA'_eq13ab, powerA'_eq11a,
              powerA'_bnd12a, powerA'_bnd12b, powerA'_bnd14a, powerA'_eq15b, powerA'_bnd15a,
              Fin.isValue, ↓reduceIte]
            norm_num
      | deltaPsl t =>
        fin_cases t <;>
          · rw [show storc (.inl (.deltaPsl _)) = 1 from rfl]
            simp only [storA', powerA'_eq11e, powerA'_eq11c, powerA'_eq13ab, powerA'_eq11a,
              powerA'_bnd12a, powerA'_bnd12b, powerA'_bnd14a, powerA'_eq15b, powerA'_bnd15a,
              Fin.isValue, ↓reduceIte, one_ne_zero]
            norm_num
      | pch s t =>
        cases s; fin_cases t <;>
          · rw [show storc (.inl (.pch () _)) = 0 from rfl]
            simp only [storA', powerA'_eq11e, powerA'_eq11c, powerA'_eq13ab, powerA'_eq11a,
              powerA'_bnd12a, powerA'_bnd12b, powerA'_bnd14a, powerA'_eq15b, powerA'_bnd15a,
              Fin.isValue, ↓reduceIte, Bool.false_eq_true]
            norm_num
      | pdch s t =>
        cases s; fin_cases t <;>
          · rw [show storc (.inl (.pdch () _)) = 0 from rfl]
            simp only [storA', powerA'_eq11e, powerA'_eq11c, powerA'_eq13ab, powerA'_eq11a,
              powerA'_bnd12a, powerA'_bnd12b, powerA'_bnd14a, powerA'_eq15b, powerA'_bnd15a,
              Fin.isValue, ↓reduceIte, Bool.false_eq_true]
            norm_num
      | pBranch e t =>
        cases e; fin_cases t <;>
          · rw [show storc (.inl (.pBranch () _)) = 0 from rfl]
            simp only [storA', powerA'_eq11e, powerA'_eq11c, powerA'_eq13ab, powerA'_eq11a,
              powerA'_bnd12a, powerA'_bnd12b, powerA'_bnd14a, powerA'_eq15b, powerA'_bnd15a,
              Fin.isValue, ↓reduceIte, zero_ne_one]
            norm_num
      | theta b t =>
        fin_cases b <;> fin_cases t <;>
          · rw [show storc (.inl (.theta _ _)) = 0 from rfl]
            simp only [storA', powerA'_eq11e, powerA'_eq11c, powerA'_eq13ab, powerA'_eq11a,
              powerA'_bnd12a, powerA'_bnd12b, powerA'_bnd14a, powerA'_eq15b, powerA'_bnd15a]
            norm_num
      | soc s t =>
        cases s; fin_cases t <;>
          · rw [show storc (.inl (.soc () _)) = 0 from rfl]
            simp only [storA', powerA'_eq11e, powerA'_eq11c, powerA'_eq13ab, powerA'_eq11a,
              powerA'_bnd12a, powerA'_bnd12b, powerA'_bnd14a, powerA'_eq15b, powerA'_bnd15a,
              Fin.val_zero, Fin.val_one, Nat.lt_irrefl, Nat.one_pos, ↓reduceIte,
              Bool.false_eq_true]
            norm_num
    · cases s; fin_cases t <;>
        · rw [show storc (.inr (.inl ((), _))) = 0 from rfl]
          simp only [storA', powerA'_eq11e, powerA'_eq11c, powerA'_eq13ab, powerA'_eq11a,
            powerA'_bnd12a, powerA'_bnd12b, powerA'_bnd14a, powerA'_eq15b, powerA'_bnd15a]
          norm_num
    · cases s; fin_cases t <;>
        · rw [show storc (.inr (.inr ((), _))) = 0 from rfl]
          simp only [storA', powerA'_eq11e, powerA'_eq11c, powerA'_eq13ab, powerA'_eq11a,
            powerA'_bnd12a, powerA'_bnd12b, powerA'_bnd14a, powerA'_eq15b, powerA'_bnd15a]
          norm_num
  · rintro ⟨i, t⟩
    cases i
    have h11e : ∀ p s, storaDG (.eq11e p s) ((), t) = 0 := fun _ _ ↦ rfl
    have h11c : ∀ p s, storaDG (.eq11c p () s) ((), t) =
        if () = () ∧ t = s then (if p then 1 else -1) else 0 := fun _ _ ↦ rfl
    have h13ab : ∀ p k s, storaDG (.eq13ab p k s) ((), t) =
        if t = s then (if (1 : Fin 2) = k then (if p then 1 else -1) else 0) else 0 :=
      fun _ _ _ ↦ rfl
    have h11a : ∀ p g s, storaDG (.eq11a p g s) ((), t) = 0 := fun _ _ _ ↦ rfl
    have h12a : ∀ u g s, storaDG (.bnd12a u g s) ((), t) = 0 := fun _ _ _ ↦ rfl
    have h12b : ∀ u g s, storaDG (.bnd12b u g s) ((), t) = 0 := fun _ _ _ ↦ rfl
    have h14a : ∀ u e s, storaDG (.bnd14a u e s) ((), t) = 0 := fun _ _ _ ↦ rfl
    have h15b : ∀ p s' s, storaDG (.eq15b p s' s) ((), t) = 0 := fun _ _ _ ↦ rfl
    have h15a : ∀ u s' s, storaDG (.bnd15a u s' s) ((), t) = 0 := fun _ _ _ ↦ rfl
    rw [mulVec, dotProduct]
    simp_rw [Matrix.transpose_apply]
    rw [storαStar_sum, h11e, h11e, h11c, h11c, h13ab, h13ab, h11a, h11a, h12a, h12b, h12b, h14a,
      h14a, h15b, h15b, h15a]
    fin_cases t
    · simp only [Fin.zero_eta, Fin.isValue, and_self, and_false, ↓reduceIte, zero_ne_one]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, and_self, and_false, ↓reduceIte, one_ne_zero]
      norm_num
  · intro r
    cases r with
    | eq11e p t => fin_cases t <;> cases p <;> norm_num [storαStar]
    | eq11c p i t => cases i; fin_cases t <;> cases p <;> norm_num [storαStar]
    | eq13ab p k t => fin_cases k <;> fin_cases t <;> cases p <;> norm_num [storαStar]
    | eq11a p g t => cases g; fin_cases t <;> cases p <;> norm_num [storαStar]
    | bnd12a u g t => cases g; fin_cases t <;> cases u <;> norm_num [storαStar]
    | bnd12b u g t => cases g; fin_cases t <;> cases u <;> norm_num [storαStar]
    | bnd14a u e t => cases e; fin_cases t <;> cases u <;> norm_num [storαStar]
    | eq15b p s t => cases s; fin_cases t <;> cases p <;> norm_num [storαStar]
    | bnd15a u s t => cases s; fin_cases t <;> cases u <;> norm_num [storαStar]
    | _ => simp only [storαStar, le_refl]

private lemma storzParam_feasible (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (storzParam q).Feasible (0 : Fin 2) (fun _ : Unit ↦ (1 : Fin 2))
        (fun _ : Unit ↦ (1 : Fin 2)) (fun _ : Unit ↦ (1 : Fin 2))
        (fun _ : Unit ↦ (0 : Fin 2)) (fun _ : Unit ↦ (1 : Fin 2)) (fun _ ↦ 1) (fun _ ↦ 0)
        (fun b t ↦ if b = 1 ∧ t = 1 then 2 else 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun _ _ ↦ 10) (fun _ t ↦ if t = 0 then 0 else 10) (fun _ _ ↦ 0)
        (fun t ↦ if t = 0 then -1 else 2) (fun _ t ↦ if t = 0 then 1 else 0)
        (fun _ _ ↦ 0) (fun _ t ↦ if t = 0 then q else 0) (fun _ _ ↦ 0)
        (fun _ _ ↦ 10) (fun _ ↦ 0) (fun _ ↦ 1) 1 (fun _ _ ↦ 0) (fun _ _ ↦ 10)
        (fun _ _ ↦ 0) (fun _ _ ↦ 10) ∧
      (storzParam q).obj (fun _ t ↦ if t = 0 then 1 else 10) (fun _ _ ↦ 0) (fun _ ↦ 1)
          (fun t ↦ if t = 0 then -1 else 2) (fun _ ↦ 0) (fun _ ↦ 0) =
        19 - 10 * q := by
  refine ⟨?_, ?_⟩
  · rw [IntraDaySchedule.feasible_iff, isIntraDayFeasible_iff,
      satisfiesGenAndDGOutputConstraints_iff, satisfiesOperationConstraints_iff,
      satisfiesDCPowerFlowConstraints_iff, satisfiesBranchThermalConstraints_iff,
      satisfiesStorageConstraints_iff]
    refine ⟨⟨fun _ t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_, fun t ↦ ?_⟩,
      ⟨fun _ t ↦ ?_, fun _ t ↦ ?_, fun _ _ ↦ le_rfl, fun _ t ↦ ?_⟩,
      ⟨fun k hk t ↦ ?_, fun t ↦ ?_, fun _ ↦ ⟨zero_lt_one, fun _ ↦ by simp [storzParam]⟩⟩,
      fun _ _ ↦ by norm_num [storzParam],
      ⟨fun _ ↦ zero_lt_one, fun _ t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_,
        fun _ t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_⟩⟩
    · fin_cases t <;> simp [storzParam]
    · fin_cases t <;>
        simp only [storzParam, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero] <;>
        constructor <;> linarith
    · fin_cases t <;> simp [storzParam]
    · fin_cases t <;>
        simp only [storzParam, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero] <;>
        constructor <;> linarith
    · fin_cases t <;>
        simp only [storzParam, Fintype.sum_unique, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
          one_ne_zero] <;>
        ring
    · fin_cases t <;>
        simp only [storzParam, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero] <;>
        constructor <;> linarith
    · fin_cases t <;> simp [storzParam]
    · fin_cases t <;>
        simp only [storzParam, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero] <;>
        linarith
    · fin_cases k
      · exact absurd rfl hk
      · fin_cases t <;>
          simp only [storzParam, nodalNetOutflow_apply, Fintype.sum_unique, Fin.zero_eta,
            Fin.mk_one, ↓reduceIte, one_ne_zero, zero_ne_one, true_and, and_self, sub_zero,
            add_zero, zero_add] <;>
          ring
    · fin_cases t <;> simp [storzParam, nodalNetOutflow_apply]
    · fin_cases t <;>
        simp only [storzParam, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero] <;>
        constructor <;> linarith
    · fin_cases t
      · simp [storzParam, storagePrevSoc_def]
      · simp only [storzParam, storagePrevSoc_def, Fin.mk_one, Fin.val_one, Nat.lt_one_iff,
          pos_of_gt, ↓reduceIte, one_ne_zero, Nat.sub_self, Fin.zero_eta]
        ring
    · fin_cases t <;>
        simp only [storzParam, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero] <;>
        constructor <;> linarith
    · fin_cases t <;> simp [storzParam]
    · fin_cases t <;>
        simp only [storzParam, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero] <;>
        constructor <;> linarith
    · fin_cases t <;>
        simp only [storzParam, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero] <;>
        constructor <;> linarith
    · fin_cases t <;> simp [storzParam]
  · simp only [IntraDaySchedule.obj_apply, intraDayObj_apply, Fin.sum_univ_two,
      Fintype.sum_unique, Fin.isValue, storzParam, ↓reduceIte, one_ne_zero]
    ring

/-- Counterexample showing that even when $0 \leq \beta_{i, t}^+$ and
$P_{DG_i, \min}^t < P_{DG_i, \max}^t$, the literal Lemma 1 upper bound
$\beta_{DG_i, t}^* \leq \beta_{i, t}^+$ on the third-level dual LP (17) can fail at a non-root
bus (`dgBus () = 1 ≠ 0 = rootBus`) due to intertemporal battery storage arbitrage
(`powersystems_theory.tex:135-182`,
`PowerSystemsEquiv.powerThirdLevelDual_rootBus_bounds_of_zeroGap`):
on a 2-bus two-period network (`B = Fin 2`, `L = Unit` from `0` to `1` with `sMax = 0`,
`N_G = Unit` at `1`, `N_DG = Unit` at `1`, `N_S = Unit` at `1`, `nT = 2`) with $P^d_0 = 0$,
$P^d_{1,0} = 0$, $P^d_{1,1} = 2$, $P_G = 0$, $P_{G,\min} = 0$, $P_{G,\max} = 10$,
$P_{G,\max}^{+,0} = 0$, $P_{G,\max}^{+,1} = 10$, $P_{G,\min}^- = 0$,
$P_{DG,\text{forecast}} = (1, 0)$, $P_{DG,\min} = 0$, $P_{DG,\max} = (1/2, 0)$,
$P_{fl} = (-1, 2)$ (satisfying day-ahead balance (9a)), unit-efficiency storage
($\mathrm{soc}^{\mathrm{init}} = 0$, $\mathrm{soc} \in [0, 10]$, $E = \Delta T = 1$,
$P_{ch}, P_{dch} \in [0, 10]$), $r^{+,0} = 1$, $r^{+,1} = 10$, $r^- = 0$, $p_{sl} = 1$, and
$f^+ = f^- = 0$,
1. $\beta^+_{(), 0} = \max\{1, 1, 0\} - 0 = 1 \geq 0$ and $P_{DG,\min}^{(), 0} = 0 < 1/2 =
   P_{DG,\max}^{(), 0}$;
2. the binary-feasible schedule `zStar` with $P_{DG, 0}^* = P_{ch, 0}^* = \mathrm{soc}_0^* = 1/2$,
   $P_{DG, 0}^{-, *} = -1/2$, $P_{dch, 1}^* = 1/2$, $P_{G, \text{reg}, 1}^* = P_{G, 1}^{+, *} =
   3/2$, $P_{sl}^* = 0$ ($\Delta P_{sl}^* = (1, -2)$) is primal feasible in (16) with objective
   $14$;
3. the explicit dual point `(αStar, βDGStar)` with $\beta_{DG}^* = 10$ is dual optimal for (17)
   with objective $14$; and
4. every optimal dual solution `(α', βDG')` of (17) satisfies $\beta_{DG}'((), 0) = 10 > 1 =
   \beta^+_{(), 0}$. -/
theorem lemma_betabounds_upper_storage_counterexample :
    let rootBus : Fin 2 := 0
    let genBus : Unit → Fin 2 := fun _ ↦ 1
    let dgBus : Unit → Fin 2 := fun _ ↦ 1
    let storageBus : Unit → Fin 2 := fun _ ↦ 1
    let src : Unit → Fin 2 := fun _ ↦ 0
    let dst : Unit → Fin 2 := fun _ ↦ 1
    let reactance : Unit → ℝ := fun _ ↦ 1
    let sMax : Unit → ℝ := fun _ ↦ 0
    let Pd : Fin 2 → Fin 2 → ℝ := fun b t ↦ if b = 1 ∧ t = 1 then 2 else 0
    let PG : Unit → Fin 2 → ℝ := fun _ _ ↦ 0
    let PGmin : Unit → Fin 2 → ℝ := fun _ _ ↦ 0
    let PGmax : Unit → Fin 2 → ℝ := fun _ _ ↦ 10
    let PGplusMax : Unit → Fin 2 → ℝ := fun _ t ↦ if t = 0 then 0 else 10
    let PGminusMin : Unit → Fin 2 → ℝ := fun _ _ ↦ 0
    let Pfl : Fin 2 → ℝ := fun t ↦ if t = 0 then -1 else 2
    let Pforecast : Unit → Fin 2 → ℝ := fun _ t ↦ if t = 0 then 1 else 0
    let PdgMin : Unit → Fin 2 → ℝ := fun _ _ ↦ 0
    let PdgMax : Unit → Fin 2 → ℝ := fun _ t ↦ if t = 0 then 1 / 2 else 0
    let socMin : Unit → Fin 2 → ℝ := fun _ _ ↦ 0
    let socMax : Unit → Fin 2 → ℝ := fun _ _ ↦ 10
    let socInit : Unit → ℝ := fun _ ↦ 0
    let E : Unit → ℝ := fun _ ↦ 1
    let ΔT : ℝ := 1
    let PchMin : Unit → Fin 2 → ℝ := fun _ _ ↦ 0
    let PchMax : Unit → Fin 2 → ℝ := fun _ _ ↦ 10
    let PdchMin : Unit → Fin 2 → ℝ := fun _ _ ↦ 0
    let PdchMax : Unit → Fin 2 → ℝ := fun _ _ ↦ 10
    let rPlus : Unit → Fin 2 → ℝ := fun _ t ↦ if t = 0 then 1 else 10
    let rMinus : Unit → Fin 2 → ℝ := fun _ _ ↦ 0
    let psl : Fin 2 → ℝ := fun _ ↦ 1
    let fPlus : Unit → ℝ := fun _ ↦ 0
    let fMinus : Unit → ℝ := fun _ ↦ 0
    let A' : Matrix (PowerRow (Fin 2) Unit Unit Unit Unit 2)
        (PowerY' Unit Unit Unit Unit (Fin 2) 2) ℝ :=
      powerA' rootBus genBus storageBus src dst reactance E ΔT PchMin PchMax PdchMin PdchMax
    let aDG : Matrix (PowerRow (Fin 2) Unit Unit Unit Unit 2) (Unit × Fin 2) ℝ :=
      poweraDG dgBus
    let b : PowerRow (Fin 2) Unit Unit Unit Unit 2 → ℝ :=
      powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast PdgMin sMax socMin socMax
        socInit PG Pfl
    let c : PowerY' Unit Unit Unit Unit (Fin 2) 2 → ℝ :=
      powerc rPlus rMinus psl fPlus fMinus
    let zStar : IntraDaySchedule Unit Unit Unit Unit (Fin 2) 2 :=
      { PGreg := fun _ t ↦ if t = 0 then 0 else 3 / 2
        PGplus := fun _ t ↦ if t = 0 then 0 else 3 / 2
        PGminus := fun _ _ ↦ 0
        Pdg := fun _ t ↦ if t = 0 then 1 / 2 else 0
        PdgPlus := fun _ _ ↦ 0
        PdgMinus := fun _ t ↦ if t = 0 then -1 / 2 else 0
        Psl := fun _ ↦ 0
        Pch := fun _ t ↦ if t = 0 then 1 / 2 else 0
        Pdch := fun _ t ↦ if t = 0 then 0 else 1 / 2
        soc := fun _ t ↦ if t = 0 then 1 / 2 else 0
        μch := fun _ t ↦ if t = 0 then 1 else 0
        μdch := fun _ t ↦ if t = 0 then 0 else 1
        pBranch := fun _ _ ↦ 0
        θ := fun _ _ ↦ 0 }
    let yStar : PowerY' Unit Unit Unit Unit (Fin 2) 2 → ℝ := powerY'OfIntraDay zStar Pfl
    let PdgStar : Unit × Fin 2 → ℝ := Function.uncurry zStar.Pdg
    let αStar : PowerRow (Fin 2) Unit Unit Unit Unit 2 → ℝ := fun r ↦ match r with
      | .eq11e true _ => 1
      | .eq11c true () _ => 1
      | .eq13ab true 1 _ => 9
      | .eq11a false () _ => 9
      | .bnd12a true () t => if t = 0 then 9 else 0
      | .bnd12b true () _ => 10
      | .bnd14a true () _ => 9
      | .eq15b false () _ => 10
      | .bnd15a false () t => if t = 1 then 10 else 0
      | _ => 0
    let βDGStar : Unit × Fin 2 → ℝ := fun _ ↦ 10
    powerBetaUpperBound rPlus rMinus psl fPlus fMinus () 0 = 1 ∧
      0 ≤ powerBetaUpperBound rPlus rMinus psl fPlus fMinus () 0 ∧
      PdgMin () 0 < PdgMax () 0 ∧
      IsDayAheadFeasible Pd Pforecast PGmin PGmax PG Pfl ∧
      (zStar.Feasible rootBus genBus dgBus storageBus src dst reactance sMax Pd PG PGmin PGmax
          PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax socMin socMax socInit E ΔT PchMin
          PchMax PdchMin PdchMax ∧
        IsPowerThirdLevelPrimalFeasible A' aDG b (Function.uncurry PdgMax) yStar PdgStar ∧
        PdgStar ((), 0) = 1 / 2 ∧ c ⬝ᵥ yStar = 14) ∧
      (IsPowerThirdLevelDualOptimal A' aDG b c (Function.uncurry PdgMax) αStar βDGStar ∧
        powerThirdLevelDualObj b (Function.uncurry PdgMax) αStar βDGStar = 14 ∧
        powerBetaUpperBound rPlus rMinus psl fPlus fMinus () 0 < βDGStar ((), 0)) ∧
      ∀ (α' : PowerRow (Fin 2) Unit Unit Unit Unit 2 → ℝ) (βDG' : Unit × Fin 2 → ℝ),
        IsPowerThirdLevelDualOptimal A' aDG b c (Function.uncurry PdgMax) α' βDG' →
          βDG' ((), 0) = 10 ∧
            powerBetaUpperBound rPlus rMinus psl fPlus fMinus () 0 < βDG' ((), 0) := by
  intro rootBus genBus dgBus storageBus src dst reactance sMax Pd PG PGmin PGmax PGplusMax
    PGminusMin Pfl Pforecast PdgMin PdgMax socMin socMax socInit E ΔT PchMin PchMax PdchMin
    PdchMax rPlus rMinus psl fPlus fMinus A' aDG b c zStar yStar PdgStar αStar βDGStar
  have hReact : ∀ e : Unit, 0 < reactance e := fun _ ↦ zero_lt_one
  have hE : ∀ s : Unit, 0 < E s := fun _ ↦ zero_lt_one
  have hBetaUpper : powerBetaUpperBound rPlus rMinus psl fPlus fMinus () 0 = 1 := by
    have hLb := psl_sub_min_le_powerBetaUpperBound rPlus rMinus psl fPlus fMinus () 0
    norm_num [psl, fPlus, fMinus] at hLb
    have hUb : powerBetaUpperBound rPlus rMinus psl fPlus fMinus () 0 ≤ 1 := by
      rw [powerBetaUpperBound_apply]
      have hf : min (fPlus ()) (fMinus ()) = 0 := by norm_num [fPlus, fMinus]
      rw [hf, sub_zero]
      refine Finset.sup'_le _ _ fun o _ ↦ ?_
      cases o with
      | none => norm_num [psl]
      | some g => norm_num [rPlus, rMinus]
    exact le_antisymm hUb hLb
  have hDA : IsDayAheadFeasible Pd Pforecast PGmin PGmax PG Pfl := by
    rw [isDayAheadFeasible_iff]
    refine ⟨fun t ↦ ?_, fun _ _ ↦ by norm_num [PGmin, PG, PGmax]⟩
    fin_cases t <;>
      simp only [Fin.sum_univ_two, Fintype.sum_unique, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Pfl, Pd, PG, Pforecast] <;>
      norm_num
  have hzStarEq : zStar = storzParam (1 / 2) := by
    ext ⟨i, t⟩ <;> simp only [zStar, storzParam] <;> norm_num
  have hzStarFeas : zStar.Feasible rootBus genBus dgBus storageBus src dst reactance sMax Pd PG
      PGmin PGmax PGplusMax PGminusMin Pfl Pforecast PdgMin PdgMax socMin socMax socInit E ΔT
      PchMin PchMax PdchMin PdchMax := by
    rw [hzStarEq]
    exact (storzParam_feasible (1 / 2) (by norm_num) (by norm_num)).1
  have hPrimalStar :
      IsPowerThirdLevelPrimalFeasible A' aDG b (Function.uncurry PdgMax) yStar PdgStar := by
    exact (isPowerThirdLevelPrimalFeasible_powerY'OfIntraDay_iff_lpFeasible hReact hE zStar).mpr
      (IntraDaySchedule.lpFeasible_iff.mpr
        (IntraDaySchedule.feasible_iff.mp hzStarFeas).to_isIntraDayLPFeasible)
  have hcStar : c ⬝ᵥ yStar = 14 := by
    rw [show c = powerc rPlus rMinus psl fPlus fMinus from rfl,
      show yStar = powerY'OfIntraDay zStar Pfl from rfl, powerc_dotProduct_powerY'OfIntraDay,
      hzStarEq, (storzParam_feasible (1 / 2) (by norm_num) (by norm_num)).2]
    norm_num
  have hA'Eq : A' = storA' := rfl
  have haDGEq : aDG = storaDG := rfl
  have hcEq : c = storc := rfl
  have hαEq : αStar = storαStar := funext fun r ↦ by
    cases r with
    | eq11e p t => cases p <;> rfl
    | eq11c p i t => cases p <;> cases i <;> rfl
    | eq13ab p k t => cases p <;> fin_cases k <;> rfl
    | eq11a p g t => cases p <;> cases g <;> rfl
    | bnd12a u g t => cases u <;> cases g <;> rfl
    | bnd12b u g t => cases u <;> cases g <;> rfl
    | bnd14a u e t => cases u <;> cases e <;> rfl
    | eq15b p s t => cases p <;> cases s <;> rfl
    | bnd15a u s t => cases u <;> cases s <;> rfl
    | _ => rfl
  have hβEq : βDGStar = fun _ ↦ (10 : ℝ) := rfl
  have hDualFeasStar : IsPowerThirdLevelDualFeasible A' aDG c αStar βDGStar := by
    rw [hA'Eq, haDGEq, hcEq, hαEq, hβEq]
    exact storαStar_dualFeasible
  have hDualObjStar :
      powerThirdLevelDualObj b (Function.uncurry PdgMax) αStar βDGStar = 14 := by
    have hb12a : b (.bnd12a true () 0) = 0 := by
      change -(if (0 : Fin 2) = 0 then (0 : ℝ) else 10) = 0
      norm_num
    have hb15a : b (.bnd15a false () 1) = 0 := rfl
    rw [powerThirdLevelDualObj_apply, dotProduct, hαEq, storαStar_sum]
    rw [hb12a, hb15a, show b = powerb rootBus Pd PGmin PGmax PGplusMax PGminusMin Pforecast
      PdgMin sMax socMin socMax socInit PG Pfl from rfl,
      powerb_eq11e, powerb_eq11e, powerb_eq11c, powerb_eq11c, powerb_eq13ab, powerb_eq13ab,
      powerb_eq11a, powerb_eq11a, powerb_bnd12b, powerb_bnd12b, powerb_bnd14a, powerb_bnd14a,
      powerb_eq15b, powerb_eq15b]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fin.sum_univ_two, Fin.isValue,
      Function.uncurry_apply_pair, βDGStar, PdgMax, rootBus, Pd, PG, Pforecast, sMax, socInit]
    norm_num
  have hDualOptStar := dualOptimal_of_weak_duality_gap hPrimalStar hDualFeasStar
    (by linarith [hcStar, hDualObjStar])
  refine ⟨hBetaUpper, by linarith [hBetaUpper], by norm_num [PdgMin, PdgMax], hDA,
    ⟨hzStarFeas, hPrimalStar, by norm_num [PdgStar, zStar], hcStar⟩,
    ⟨hDualOptStar, hDualObjStar, by norm_num [hBetaUpper, βDGStar]⟩, ?_⟩
  intro α' βDG' hOpt'
  rw [isPowerThirdLevelDualOptimal_iff] at hOpt'
  have hGe : 14 ≤ powerThirdLevelDualObj b (Function.uncurry PdgMax) α' βDG' := by
    linarith [hOpt'.2 αStar βDGStar hDualFeasStar, hDualObjStar]
  have hObjHalf : powerThirdLevelDualObj b (Function.uncurry PdgMax) α' βDG' =
      b ⬝ᵥ α' - (1 / 2 : ℝ) * βDG' ((), 0) := by
    rw [powerThirdLevelDualObj_apply]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fin.sum_univ_two, Fin.isValue,
      Function.uncurry_apply_pair, PdgMax]
    norm_num
  have hFeas0 : IsPowerThirdLevelPrimalFeasible A' aDG b
      (Function.uncurry (fun (_ : Unit) (t : Fin 2) ↦ if t = 0 then (0 : ℝ) else 0))
      (powerY'OfIntraDay (storzParam 0) Pfl) (Function.uncurry (storzParam 0).Pdg) :=
    (isPowerThirdLevelPrimalFeasible_powerY'OfIntraDay_iff_lpFeasible hReact hE
      (storzParam 0)).mpr
      (IntraDaySchedule.lpFeasible_iff.mpr
        (IntraDaySchedule.feasible_iff.mp
          (storzParam_feasible 0 le_rfl zero_le_one).1).to_isIntraDayLPFeasible)
  have hWeak0 := powerThirdLevel_weak_duality hFeas0 hOpt'.1
  have hc0 : c ⬝ᵥ powerY'OfIntraDay (storzParam 0) Pfl = 19 := by
    rw [show c = powerc rPlus rMinus psl fPlus fMinus from rfl,
      powerc_dotProduct_powerY'OfIntraDay, (storzParam_feasible 0 le_rfl zero_le_one).2]
    norm_num
  have hObj0 : powerThirdLevelDualObj b
      (Function.uncurry (fun (_ : Unit) (t : Fin 2) ↦ if t = 0 then (0 : ℝ) else 0))
      α' βDG' = b ⬝ᵥ α' := by
    rw [powerThirdLevelDualObj_apply]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fin.sum_univ_two, Fin.isValue,
      Function.uncurry_apply_pair, ↓reduceIte, one_ne_zero, zero_mul, add_zero, sub_zero]
  have hFeas1 : IsPowerThirdLevelPrimalFeasible A' aDG b
      (Function.uncurry (fun (_ : Unit) (t : Fin 2) ↦ if t = 0 then (1 : ℝ) else 0))
      (powerY'OfIntraDay (storzParam 1) Pfl) (Function.uncurry (storzParam 1).Pdg) :=
    (isPowerThirdLevelPrimalFeasible_powerY'OfIntraDay_iff_lpFeasible hReact hE
      (storzParam 1)).mpr
      (IntraDaySchedule.lpFeasible_iff.mpr
        (IntraDaySchedule.feasible_iff.mp
          (storzParam_feasible 1 zero_le_one le_rfl).1).to_isIntraDayLPFeasible)
  have hWeak1 := powerThirdLevel_weak_duality hFeas1 hOpt'.1
  have hc1 : c ⬝ᵥ powerY'OfIntraDay (storzParam 1) Pfl = 9 := by
    rw [show c = powerc rPlus rMinus psl fPlus fMinus from rfl,
      powerc_dotProduct_powerY'OfIntraDay, (storzParam_feasible 1 zero_le_one le_rfl).2]
    norm_num
  have hObj1 : powerThirdLevelDualObj b
      (Function.uncurry (fun (_ : Unit) (t : Fin 2) ↦ if t = 0 then (1 : ℝ) else 0))
      α' βDG' = b ⬝ᵥ α' - βDG' ((), 0) := by
    rw [powerThirdLevelDualObj_apply]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fin.sum_univ_two, Fin.isValue,
      Function.uncurry_apply_pair, ↓reduceIte, one_ne_zero, one_mul, zero_mul, add_zero]
  have hBetaEq : βDG' ((), 0) = 10 := by linarith
  refine ⟨hBetaEq, ?_⟩
  rw [hBetaEq, hBetaUpper]
  norm_num

/-- Verification of the 5-bus benchmark network (`case5.m`) operating point at 3am from Figure 1
(`computational_results.tex:6-39`, `Fig: 5-bus_system`):
with buses $b_1, \dots, b_5$ (`Fin 5`), root node $b_1$ (`0`), conventional generators at
$\{b_1, b_4\}$ with $P_{G, \text{reg}} = (0.4, 2.0)$, distributed generators at $\{b_1, b_5\}$
with $P_{DG} = (0.01, 0)$, battery storage at $\{b_3\}$ with $P_{ch} = 0.06, P_{dch} = 0,
\mathrm{soc} = 0.25$, intra-day market purchase $P_{sl} = 5.55$, nodal demands
$P^d = (0, 2.37, 2.37, 3.16, 0)$, and reported 2-decimal branch flows
$(p_{12}, p_{14}, p_{15}, p_{23}, p_{34}, p_{45}) = (3.13, 1.53, 1.29, 0.76, -1.67, -1.29)$,
the system satisfies exact global active power conservation across the 5 buses, exact nodal flow
balance at buses $b_2, b_3, b_5$, a $0.01$ display-rounding residual on branch $(1, 4)$ at buses
$b_1, b_4$ (and exact nodal balance at all 5 buses for unrounded $p_{14} = 1.54$). -/
theorem case5_network_power_balance_witness :
    let inj1 : ℝ := 0.4 + 0.01 + 5.55 - 0
    let inj2 : ℝ := -2.37
    let inj3 : ℝ := (0 - 0.06) - 2.37
    let inj4 : ℝ := 2.0 - 3.16
    let inj5 : ℝ := 0 - 0
    let p12 : ℝ := 3.13
    let p14 : ℝ := 1.53
    let p15 : ℝ := 1.29
    let p23 : ℝ := 0.76
    let p34 : ℝ := -1.67
    let p45 : ℝ := -1.29
    inj1 + inj2 + inj3 + inj4 + inj5 = 0 ∧
      inj2 = p23 - p12 ∧ inj3 = p34 - p23 ∧ inj5 = 0 - (p15 + p45) ∧
      |(p12 + p14 + p15) - inj1| = 1 / 100 ∧
      |(p45 - (p14 + p34)) - inj4| = 1 / 100 ∧
      (p12 + 1.54 + p15 = inj1 ∧ p45 - (1.54 + p34) = inj4) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num⟩ <;> norm_num

end ExactnessAndWitnesses

end Papers.arxiv_2302_13962
