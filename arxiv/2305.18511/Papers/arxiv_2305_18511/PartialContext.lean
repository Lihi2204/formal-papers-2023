module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyra Gan, Esmaeil Keyvanshokooh, Xueqing
   Liu, Susan Murphy, "Contextual Bandits with Budgeted Information Reveal", arXiv:2305.18511
   (v1), https://arxiv.org/abs/2305.18511. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18511.PrimalDual
public import Papers.arxiv_2305_18511.KnownContextBandit
import Mathlib.Algebra.BigOperators.Fin

/-!
# Contextual Bandits with Budgeted Information Reveal: Partially Observed Contexts

This module formalizes the partially observed context extension, where each arrival splits into
an always-observed component `S_t^1 ∈ Fin Q` drawn from `pPrime` and a hidden component
`S_t^2 ∈ Fin M` drawn conditionally from `pCond (S_t^1)` and revealed only upon `O_t = 1`.
Integrating out `S_t^2` reduces the problem to a `Q`-context `LinearContextualBandit` whose
averaged feature map `barPhi`, context-unaware optimal value `vStar`, and learning-constraint
discrepancy `learnDiff` agree identically with the full `(Q * M)`-context model, under standard
Lean axioms.

## Main declarations
- `PartialContextBandit`: `Q × M`-context partially observed linear contextual bandit model.
- `PartialContextBandit.phiRed`, `PartialContextBandit.toFullBandit`,
  `PartialContextBandit.toReducedBandit`: conditional expectation reduction and full model.
- `PartialContextBandit.toReducedBandit_barPhi_eq_toFullBandit`,
  `PartialContextBandit.toReducedBandit_uStar_eq`,
  `PartialContextBandit.toReducedBandit_vStar_eq_toFullBandit`,
  `PartialContextBandit.toReducedBandit_learnDiff_eq_toFullBandit`,
  `PartialContextBandit.toReducedBandit_reward_mem_Icc`,
  `PartialContextBandit.toReducedBandit_norm_le`: exact equivalence and regularity identities.
- `partialContext_primalDualVanilla_competitive`,
  `partialContext_primalDualWithLearn_primal_feasible`,
  `partialContext_primalDualWithLearn_competitive_reward`,
  `partialContext_info_reveal_loss_le`,
  `partialContext_alg3_ridge_concentration`: competitive guarantees and concentration under
  partially observed contexts.
- `nondegeneratePartialContextBandit`, `nondegeneratePartialContextBandit_spec`: concrete
  `2 × 2 × 2 × 2` non-degenerate witness with non-product conditional context law.

## Source correspondence
- Compiled source `arXiv:2305.18511v1`:
- Section 2 (`sec:setup`) and Appendix A (`append:partial_context`).
- Appendix B (`append:subsec_without_learning`), Algorithm B.1 (`alg:primal-dual`) and
  Proposition B.1 (`prop:primal-dual`): `partialContext_primalDualVanilla_competitive`.
- Section 3 (`sec:auxiliary`), Algorithm 1 (`alg:primal-dual-step-constraint`), Proposition 1
  (`prop:primal-dual-learning-constraint`), and Corollary 1 (`cor:competitive_with_learning`):
  `partialContext_primalDualWithLearn_primal_feasible`,
  `partialContext_primalDualWithLearn_competitive_reward`, and
  `partialContext_info_reveal_loss_le`.
- Section 3–4 (`alg:learning-reward`, Algorithm 2) and Appendix D (`proofs.tex`),
  Proposition D.2 (`prop:concentration`): `partialContext_alg3_ridge_concentration`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2305_18511

open MeasureTheory
open scoped BigOperators ProbabilityTheory RealInnerProductSpace

/-- Partially observed `d`-dimensional linear contextual bandit with `Q` always-observed context
states, `M` conditionally revealed hidden states, `A` actions, marginal distribution `pPrime`, and
conditional distribution `pCond`. -/
@[ext]
structure PartialContextBandit (Q M A d : ℕ) where
  /-- Feature map `φ(q, m, a) ∈ ℝ^d` for observed state `q`, hidden state `m`, action `a`. -/
  phi : Fin Q → Fin M → Fin A → EuclideanSpace ℝ (Fin d)
  /-- True unknown reward parameter `θ_* ∈ ℝ^d`. -/
  thetaStar : EuclideanSpace ℝ (Fin d)
  /-- Marginal distribution `p'` of the always-observed context component. -/
  pPrime : Fin Q → ℝ
  /-- Nonnegativity of marginal context probabilities. -/
  pPrime_nonneg : ∀ q, 0 ≤ pPrime q
  /-- Normalization of marginal context probabilities. -/
  pPrime_sum_one : ∑ q, pPrime q = 1
  /-- Conditional distribution `p''(q)` of the hidden context given observed state `q`. -/
  pCond : Fin Q → Fin M → ℝ
  /-- Nonnegativity of conditional context probabilities. -/
  pCond_nonneg : ∀ q m, 0 ≤ pCond q m
  /-- Normalization of conditional context probabilities for each observed state `q`. -/
  pCond_sum_one : ∀ q, ∑ m, pCond q m = 1

namespace PartialContextBandit

variable {Q M A d : ℕ} (P : PartialContextBandit Q M A d)

/-- Conditionally averaged feature vector `∑ m, p''(q)_m • φ(q, m, a)` given observed state `q`.
-/
def phiRed (q : Fin Q) (a : Fin A) : EuclideanSpace ℝ (Fin d) :=
  ∑ m : Fin M, P.pCond q m • P.phi q m a

theorem phiRed_def (q : Fin Q) (a : Fin A) :
    P.phiRed q a = ∑ m : Fin M, P.pCond q m • P.phi q m a := by rfl

/-- Full `(Q * M)`-context linear bandit over pairs `(q, m)` indexed by `finProdFinEquiv`. -/
def toFullBandit : LinearContextualBandit (Q * M) A d where
  phi km a := P.phi (finProdFinEquiv.symm km).1 (finProdFinEquiv.symm km).2 a
  thetaStar := P.thetaStar
  pStar km := P.pPrime (finProdFinEquiv.symm km).1 *
    P.pCond (finProdFinEquiv.symm km).1 (finProdFinEquiv.symm km).2
  pStar_nonneg km := mul_nonneg (P.pPrime_nonneg _) (P.pCond_nonneg _ _)
  pStar_sum_one := by
    calc
      ∑ km : Fin (Q * M), P.pPrime (finProdFinEquiv.symm km).1 *
          P.pCond (finProdFinEquiv.symm km).1 (finProdFinEquiv.symm km).2
        = ∑ qm : Fin Q × Fin M, P.pPrime qm.1 * P.pCond qm.1 qm.2 :=
          Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
      _ = ∑ q : Fin Q, ∑ m : Fin M, P.pPrime q * P.pCond q m := Fintype.sum_prod_type _
      _ = ∑ q : Fin Q, P.pPrime q * ∑ m : Fin M, P.pCond q m := by
          refine Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ q : Fin Q, P.pPrime q := by simp [P.pCond_sum_one]
      _ = 1 := P.pPrime_sum_one

theorem toFullBandit_phi (km : Fin (Q * M)) (a : Fin A) :
    P.toFullBandit.phi km a = P.phi (finProdFinEquiv.symm km).1 (finProdFinEquiv.symm km).2 a :=
  by rfl

theorem toFullBandit_thetaStar : P.toFullBandit.thetaStar = P.thetaStar := by rfl

theorem toFullBandit_pStar (km : Fin (Q * M)) :
    P.toFullBandit.pStar km = P.pPrime (finProdFinEquiv.symm km).1 *
      P.pCond (finProdFinEquiv.symm km).1 (finProdFinEquiv.symm km).2 := by rfl

/-- Reduced `Q`-context linear bandit obtained by integrating out the hidden component `m`. -/
def toReducedBandit : LinearContextualBandit Q A d where
  phi := P.phiRed
  thetaStar := P.thetaStar
  pStar := P.pPrime
  pStar_nonneg := P.pPrime_nonneg
  pStar_sum_one := P.pPrime_sum_one

theorem toReducedBandit_phi (q : Fin Q) (a : Fin A) :
    P.toReducedBandit.phi q a = P.phiRed q a := by rfl

theorem toReducedBandit_thetaStar : P.toReducedBandit.thetaStar = P.thetaStar := by rfl

theorem toReducedBandit_pStar (q : Fin Q) : P.toReducedBandit.pStar q = P.pPrime q := by rfl

/-- Exact equality between the context-averaged feature maps `barPhi` of the reduced and full
bandit models. -/
theorem toReducedBandit_barPhi_eq_toFullBandit (a : Fin A) :
    P.toReducedBandit.barPhi a = P.toFullBandit.barPhi a := by
  rw [LinearContextualBandit.barPhi_def, LinearContextualBandit.barPhi_def]
  simp only [toReducedBandit_pStar, toReducedBandit_phi, phiRed_def, toFullBandit_pStar,
    toFullBandit_phi]
  calc
    ∑ q : Fin Q, P.pPrime q • ∑ m : Fin M, P.pCond q m • P.phi q m a
      = ∑ q : Fin Q, ∑ m : Fin M, (P.pPrime q * P.pCond q m) • P.phi q m a := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [smul_smul]
    _ = ∑ qm : Fin Q × Fin M, (P.pPrime qm.1 * P.pCond qm.1 qm.2) • P.phi qm.1 qm.2 a :=
        (Fintype.sum_prod_type
          (fun qm : Fin Q × Fin M ↦ (P.pPrime qm.1 * P.pCond qm.1 qm.2) • P.phi qm.1 qm.2 a)).symm
    _ = ∑ km : Fin (Q * M),
          (P.pPrime (finProdFinEquiv.symm km).1 *
            P.pCond (finProdFinEquiv.symm km).1 (finProdFinEquiv.symm km).2) •
            P.phi (finProdFinEquiv.symm km).1 (finProdFinEquiv.symm km).2 a :=
        (Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl).symm

/-- Exact formula for `u^*_q` in the reduced model as the maximum conditional expected reward
over hidden state `m`. -/
theorem toReducedBandit_uStar_eq (q : Fin Q) :
    P.toReducedBandit.uStar q =
      ⨆ a : Fin A, ∑ m : Fin M, P.pCond q m * inner ℝ P.thetaStar (P.phi q m a) := by
  rw [LinearContextualBandit.uStar_def]
  refine congrArg iSup (funext fun a ↦ ?_)
  rw [toReducedBandit_thetaStar, toReducedBandit_phi, phiRed_def, inner_sum]
  exact Finset.sum_congr rfl fun m _ ↦ inner_smul_right _ _ _

/-- Exact equality `P.toReducedBandit.vStar = P.toFullBandit.vStar`. -/
theorem toReducedBandit_vStar_eq_toFullBandit :
    P.toReducedBandit.vStar = P.toFullBandit.vStar := by
  rw [LinearContextualBandit.vStar_def, LinearContextualBandit.vStar_def,
    toReducedBandit_thetaStar, toFullBandit_thetaStar]
  refine congrArg iSup (funext fun a ↦ ?_)
  rw [P.toReducedBandit_barPhi_eq_toFullBandit a]

/-- Exact equality `P.toReducedBandit.learnDiff = P.toFullBandit.learnDiff`. -/
theorem toReducedBandit_learnDiff_eq_toFullBandit (tildeA hatA : Fin A) :
    P.toReducedBandit.learnDiff tildeA hatA = P.toFullBandit.learnDiff tildeA hatA := by
  rw [LinearContextualBandit.learnDiff_def, LinearContextualBandit.learnDiff_def,
    P.toReducedBandit_barPhi_eq_toFullBandit tildeA,
    P.toReducedBandit_barPhi_eq_toFullBandit hatA]

/-- Preservation of `[0, 1]` expected rewards under conditional averaging over `S_t^2`. -/
theorem toReducedBandit_reward_mem_Icc
    (hReward : ∀ q m a, inner ℝ P.thetaStar (P.phi q m a) ∈ Set.Icc (0 : ℝ) 1)
    (q : Fin Q) (a : Fin A) :
    inner ℝ P.toReducedBandit.thetaStar (P.toReducedBandit.phi q a) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [toReducedBandit_thetaStar, toReducedBandit_phi, phiRed_def, inner_sum]
  simp_rw [inner_smul_right]
  refine ⟨Finset.sum_nonneg fun m _ ↦ mul_nonneg (P.pCond_nonneg q m) (hReward q m a).1, ?_⟩
  calc
    ∑ m : Fin M, P.pCond q m * inner ℝ P.thetaStar (P.phi q m a)
      ≤ ∑ m : Fin M, P.pCond q m * 1 :=
        Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_left (hReward q m a).2 (P.pCond_nonneg q m)
    _ = 1 := by simp [P.pCond_sum_one q]

/-- Preservation of uniform feature norm bounds `‖φ‖ ≤ L` under conditional averaging. -/
theorem toReducedBandit_norm_le {L : ℝ} (hφ : ∀ q m a, ‖P.phi q m a‖ ≤ L)
    (q : Fin Q) (a : Fin A) : ‖P.toReducedBandit.phi q a‖ ≤ L := by
  rw [toReducedBandit_phi, phiRed_def]
  calc
    ‖∑ m : Fin M, P.pCond q m • P.phi q m a‖
      ≤ ∑ m : Fin M, ‖P.pCond q m • P.phi q m a‖ := norm_sum_le _ _
    _ = ∑ m : Fin M, P.pCond q m * ‖P.phi q m a‖ := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (P.pCond_nonneg q m)]
    _ ≤ ∑ m : Fin M, P.pCond q m * L :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hφ q m a) (P.pCond_nonneg q m)
    _ = L := by rw [← Finset.sum_mul, P.pCond_sum_one q, one_mul]

end PartialContextBandit

section PartialContextGuarantees

variable {Q M A d : ℕ} (P : PartialContextBandit Q M A d)

/-- Proposition B.1 (`prop:primal-dual`): competitive ratio of Algorithm B.1 (`alg:primal-dual`,
the vanilla online primal-dual algorithm) on the reduced bandit under partially observed
contexts. -/
theorem partialContext_primalDualVanilla_competitive [NeZero A] (T : ℕ) {B : ℝ} (hB : 0 < B)
    (s : Fin T → Fin Q)
    (hReward : ∀ q m a, inner ℝ P.thetaStar (P.phi q m a) ∈ Set.Icc (0 : ℝ) 1) :
    P.toReducedBandit.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) *
        clairvoyantRewardOptVal P.toReducedBandit T B s ≤
      clairvoyantRewardObj P.toReducedBandit T s
        (primalDualVanilla P.toReducedBandit T B s).o :=
  primalDualVanilla_competitive_reward_of_unit_rewards P.toReducedBandit T hB s
    (P.toReducedBandit_reward_mem_Icc hReward)

/-- Primal feasibility of Algorithm 1 (`alg:primal-dual-step-constraint`, the
learning-constrained online primal-dual algorithm) under partially observed contexts. -/
theorem partialContext_primalDualWithLearn_primal_feasible (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin Q) :
    let res := primalDualWithLearn P.toReducedBandit T B tildeA hatA beta0 s
    IsModifiedClairvoyantFeasible P.toReducedBandit T B tildeA hatA res.betaFinal res.o :=
  primalDualWithLearn_primal_feasible P.toReducedBandit T hB tildeA hatA beta0 hBeta s

/-- Proposition 1 (`prop:primal-dual-learning-constraint`): competitive ratio of Algorithm 1
(`alg:primal-dual-step-constraint`, the learning-constrained online primal-dual algorithm)
against the Modified Clairvoyant reward benchmark under partially observed contexts. -/
theorem partialContext_primalDualWithLearn_competitive_reward [NeZero A] (T : ℕ) {B : ℝ}
    (hB : 0 < B) (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin Q)
    (hReward : ∀ q m a, inner ℝ P.thetaStar (P.phi q m a) ∈ Set.Icc (0 : ℝ) 1) :
    let res := primalDualWithLearn P.toReducedBandit T B tildeA hatA beta0 s
    P.toReducedBandit.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) *
        modifiedClairvoyantRewardOptVal P.toReducedBandit T B tildeA hatA res.betaFinal s ≤
      clairvoyantRewardObj P.toReducedBandit T s res.o :=
  primalDualWithLearn_competitive_reward_of_unit_rewards P.toReducedBandit T hB tildeA hatA
    beta0 hBeta s (P.toReducedBandit_reward_mem_Icc hReward)

/-- Corollary 1 (`cor:competitive_with_learning`): information reveal loss upper bound against
the unrestricted Clairvoyant reward benchmark under partially observed contexts. -/
theorem partialContext_info_reveal_loss_le [NeZero A] (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin A) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin Q)
    (hReward : ∀ q m a, inner ℝ P.thetaStar (P.phi q m a) ∈ Set.Icc (0 : ℝ) 1) :
    let res := primalDualWithLearn P.toReducedBandit T B tildeA hatA beta0 s
    clairvoyantRewardOptVal P.toReducedBandit T B s -
        clairvoyantRewardObj P.toReducedBandit T s res.o ≤
      (1 - P.toReducedBandit.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B)) *
        clairvoyantRewardOptVal P.toReducedBandit T B s :=
  primalDualWithLearn_reward_info_reveal_loss_le_of_unit_rewards P.toReducedBandit T hB tildeA
    hatA beta0 hBeta s (P.toReducedBandit_reward_mem_Icc hReward)

/-- Proposition D.2 (`prop:concentration`): time-uniform ridge concentration bound for
Algorithm 2 (`alg:learning-reward`) applied to the reduced model of a partially observed
contextual bandit. -/
theorem partialContext_alg3_ridge_concentration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) [NeZero A] [NeZero d]
    (T : ℕ) (B W L δ : ℝ) (beta0 : ℕ → ℝ)
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {S : ℕ → Ω → Fin Q} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t))
    (hη : ProbabilityTheory.IsCondSubgaussian ℱ_act Prob η 1)
    (hW : 0 < W) (hδ : 0 < δ) (hθ : ‖P.thetaStar‖ ≤ W) (hφ : ∀ q m a, ‖P.phi q m a‖ ≤ L) :
    Prob.real {ω | ∃ n ≤ T, alg3Gamma d T W L δ <
      Matrix.quadNorm (alg3TildeV P.toReducedBandit B W δ beta0 S O η n ω)
        (P.toReducedBandit.thetaStar -
          alg3TildeThetaBar P.toReducedBandit B W δ beta0 S O η n ω)} ≤ δ :=
  alg3_ridge_concentration_bounded h_pre_ctx h_ctx_act h_act_pre P.toReducedBandit T B W L δ
    beta0 hS hO hη_meas hη hW hδ (by simpa [P.toReducedBandit_thetaStar] using hθ)
    (P.toReducedBandit_norm_le hφ)

end PartialContextGuarantees

section Witness

private noncomputable def pcWitnessPhiFn : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ
  | 0, 0, 0 => ![1, 0]
  | 0, 0, 1 => ![0, 1 / 2]
  | 0, 1, 0 => ![3 / 4, 0]
  | 0, 1, 1 => ![1 / 4, 1 / 2]
  | 1, 0, 0 => ![0, 0]
  | 1, 0, 1 => ![1, 1 / 2]
  | 1, 1, 0 => ![1 / 4, 0]
  | 1, 1, 1 => ![3 / 4, 1 / 2]

private noncomputable def pcWitnessPPrime : Fin 2 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 2

private noncomputable def pcWitnessPCond : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 3 / 4
  | 0, 1 => 1 / 4
  | 1, 0 => 1 / 4
  | 1, 1 => 3 / 4

/-- Concrete non-degenerate `2 × 2 × 2 × 2` partially observed contextual bandit witness with
non-independent conditional distribution `pCond`, distinct strict optimal actions across observed
contexts, and positive suboptimality gaps. -/
noncomputable def nondegeneratePartialContextBandit : PartialContextBandit 2 2 2 2 where
  phi q m a := WithLp.toLp 2 (pcWitnessPhiFn q m a)
  thetaStar := WithLp.toLp 2 ![1, 0]
  pPrime := pcWitnessPPrime
  pPrime_nonneg q := by fin_cases q <;> norm_num [pcWitnessPPrime]
  pPrime_sum_one := by simp [Fin.sum_univ_two, pcWitnessPPrime]; norm_num
  pCond := pcWitnessPCond
  pCond_nonneg q m := by fin_cases q <;> fin_cases m <;> norm_num [pcWitnessPCond]
  pCond_sum_one q := by
    fin_cases q <;> simp [Fin.sum_univ_two, pcWitnessPCond] <;> norm_num

private theorem inner_pcWitness_phi (q m a : Fin 2) :
    inner ℝ nondegeneratePartialContextBandit.thetaStar
      (nondegeneratePartialContextBandit.phi q m a) = pcWitnessPhiFn q m a 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [nondegeneratePartialContextBandit, RCLike.inner_apply]

private theorem inner_pcWitness_red (q a : Fin 2) :
    inner ℝ nondegeneratePartialContextBandit.toReducedBandit.thetaStar
      (nondegeneratePartialContextBandit.toReducedBandit.phi q a) =
      ∑ m : Fin 2, pcWitnessPCond q m * pcWitnessPhiFn q m a 0 := by
  rw [PartialContextBandit.toReducedBandit_thetaStar, PartialContextBandit.toReducedBandit_phi,
    PartialContextBandit.phiRed_def, inner_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_smul_right, inner_pcWitness_phi]
  rfl

private theorem uStar_pcWitness (q : Fin 2) :
    nondegeneratePartialContextBandit.toReducedBandit.uStar q =
      ∑ m : Fin 2, pcWitnessPCond q m * pcWitnessPhiFn q m q 0 := by
  rw [LinearContextualBandit.uStar_eq_sup']
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    rw [inner_pcWitness_red]
    fin_cases q <;> fin_cases a <;>
      norm_num [Fin.sum_univ_two, pcWitnessPCond, pcWitnessPhiFn]
  · rw [← inner_pcWitness_red q q]
    exact Finset.le_sup' (fun a : Fin 2 ↦
      inner ℝ nondegeneratePartialContextBandit.toReducedBandit.thetaStar
        (nondegeneratePartialContextBandit.toReducedBandit.phi q a)) (Finset.mem_univ q)

private theorem vStar_pcWitness :
    nondegeneratePartialContextBandit.toReducedBandit.vStar = 9 / 16 := by
  rw [LinearContextualBandit.vStar_eq_sup']
  have hbar : ∀ a : Fin 2,
      inner ℝ nondegeneratePartialContextBandit.toReducedBandit.thetaStar
        (nondegeneratePartialContextBandit.toReducedBandit.barPhi a) =
        ∑ q : Fin 2, pcWitnessPPrime q *
          ∑ m : Fin 2, pcWitnessPCond q m * pcWitnessPhiFn q m a 0 := fun a ↦ by
    rw [LinearContextualBandit.inner_thetaStar_barPhi]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [PartialContextBandit.toReducedBandit_pStar, inner_pcWitness_red]
    rfl
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    rw [hbar]
    fin_cases a <;> norm_num [Fin.sum_univ_two, pcWitnessPPrime, pcWitnessPCond, pcWitnessPhiFn]
  · have h0 := Finset.le_sup' (fun a : Fin 2 ↦
      inner ℝ nondegeneratePartialContextBandit.toReducedBandit.thetaStar
        (nondegeneratePartialContextBandit.toReducedBandit.barPhi a)) (Finset.mem_univ 0)
    rw [hbar] at h0
    norm_num [Fin.sum_univ_two, pcWitnessPPrime, pcWitnessPCond, pcWitnessPhiFn] at h0
    exact h0

/-- Specification of `nondegeneratePartialContextBandit`: unit-interval rewards, strictly positive
suboptimality gap `etaMinPos ∈ (0, 1]`, distinct strict optimal actions across observed contexts,
and positive action feature discrepancies. -/
theorem nondegeneratePartialContextBandit_spec :
    (∀ q m a, inner ℝ nondegeneratePartialContextBandit.thetaStar
        (nondegeneratePartialContextBandit.phi q m a) ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < nondegeneratePartialContextBandit.toReducedBandit.etaMinPos ∧
      nondegeneratePartialContextBandit.toReducedBandit.etaMinPos ≤ 1 ∧
      0 ≤ nondegeneratePartialContextBandit.toReducedBandit.vStar ∧
      (∀ q, 0 < nondegeneratePartialContextBandit.toReducedBandit.uStar q -
        nondegeneratePartialContextBandit.toReducedBandit.vStar) ∧
      (∀ q a, a ≠ q →
        inner ℝ nondegeneratePartialContextBandit.toReducedBandit.thetaStar
          (nondegeneratePartialContextBandit.toReducedBandit.phi q a) <
        inner ℝ nondegeneratePartialContextBandit.toReducedBandit.thetaStar
          (nondegeneratePartialContextBandit.toReducedBandit.phi q q)) ∧
      (∀ a₁ a₂, a₁ ≠ a₂ →
        0 < nondegeneratePartialContextBandit.toReducedBandit.learnDiff a₁ a₂) := by
  have hRew : ∀ q m a, inner ℝ nondegeneratePartialContextBandit.thetaStar
      (nondegeneratePartialContextBandit.phi q m a) ∈ Set.Icc (0 : ℝ) 1 := by
    intro q m a
    rw [inner_pcWitness_phi]
    fin_cases q <;> fin_cases m <;> fin_cases a <;> norm_num [pcWitnessPhiFn]
  refine ⟨hRew, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine nondegeneratePartialContextBandit.toReducedBandit.etaMinPos_pos ⟨0, ?_⟩
    rw [uStar_pcWitness, vStar_pcWitness]
    norm_num [Fin.sum_univ_two, pcWitnessPCond, pcWitnessPhiFn]
  · exact nondegeneratePartialContextBandit.toReducedBandit.etaMinPos_le_one_of_unit_rewards
      (nondegeneratePartialContextBandit.toReducedBandit_reward_mem_Icc hRew)
  · rw [vStar_pcWitness]; norm_num
  · intro q
    rw [uStar_pcWitness, vStar_pcWitness]
    fin_cases q <;> norm_num [Fin.sum_univ_two, pcWitnessPCond, pcWitnessPhiFn]
  · intro q a hne
    rw [inner_pcWitness_red, inner_pcWitness_red]
    fin_cases q <;> fin_cases a <;>
      simp_all [Fin.sum_univ_two, pcWitnessPCond, pcWitnessPhiFn] <;> norm_num
  · intro a₁ a₂ hne
    rw [nondegeneratePartialContextBandit.toReducedBandit.learnDiff_of_ne hne.symm, norm_pos_iff,
      sub_ne_zero]
    intro heq
    have hcoord : (nondegeneratePartialContextBandit.toReducedBandit.barPhi a₁) 1 =
        (nondegeneratePartialContextBandit.toReducedBandit.barPhi a₂) 1 := by rw [heq]
    simp only [LinearContextualBandit.barPhi_def, PartialContextBandit.toReducedBandit_pStar,
      PartialContextBandit.toReducedBandit_phi, PartialContextBandit.phiRed_def,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two] at hcoord
    fin_cases a₁ <;> fin_cases a₂ <;>
      simp_all [nondegeneratePartialContextBandit, pcWitnessPPrime, pcWitnessPCond,
        pcWitnessPhiFn] <;> norm_num at hcoord

/-- End-to-end instantiation of the partially observed primal-dual guarantees on
`nondegeneratePartialContextBandit`. -/
theorem partialContext_witness_instantiation (T : ℕ) {B : ℝ} (hB : 0 < B)
    (tildeA hatA : Fin T → Fin 2) (beta0 : Fin T → ℝ) (hBeta : ∀ t, 0 ≤ beta0 t)
    (s : Fin T → Fin 2) :
    let R := nondegeneratePartialContextBandit.toReducedBandit
    let res := primalDualWithLearn R T B tildeA hatA beta0 s
    IsModifiedClairvoyantFeasible R T B tildeA hatA res.betaFinal res.o ∧
      R.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) * clairvoyantRewardOptVal R T B s ≤
        clairvoyantRewardObj R T s (primalDualVanilla R T B s).o ∧
      R.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B) *
          modifiedClairvoyantRewardOptVal R T B tildeA hatA res.betaFinal s ≤
        clairvoyantRewardObj R T s res.o ∧
      clairvoyantRewardOptVal R T B s - clairvoyantRewardObj R T s res.o ≤
        (1 - R.etaMinPos * (1 - 1 / (1 + 1 / B) ^ B)) * clairvoyantRewardOptVal R T B s := by
  have hRew := nondegeneratePartialContextBandit_spec.1
  exact ⟨partialContext_primalDualWithLearn_primal_feasible nondegeneratePartialContextBandit
      T hB tildeA hatA beta0 hBeta s,
    partialContext_primalDualVanilla_competitive nondegeneratePartialContextBandit T hB s hRew,
    partialContext_primalDualWithLearn_competitive_reward nondegeneratePartialContextBandit
      T hB tildeA hatA beta0 hBeta s hRew,
    partialContext_info_reveal_loss_le nondegeneratePartialContextBandit
      T hB tildeA hatA beta0 hBeta s hRew⟩

end Witness

end Papers.arxiv_2305_18511

end
