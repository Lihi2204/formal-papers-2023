module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Casini, Rouven Frassek, Cristian
   Giardinà, "Duality for the multispecies stirring process with open boundaries",
   arXiv:2312.15532 (v1), https://arxiv.org/abs/2312.15532. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2312_15532.ReactionDiffusionEquilibrium
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Absorbing Duality for the Reaction-Diffusion Process

Formalizes Proposition 2 (`\label{propositin-duality-RD}`, `\eqref{DualGeneratorRD}`) of Francesco
Casini, Rouven Frassek, and Cristian Giardinà, *Duality for the multispecies stirring process with
open boundaries* (`arXiv:2312.15532v1`), under standard Lean axioms, together with finite-sector
expectation duality, a joint non-vacuity witness, and counterexamples for Errata #5.

## Main declarations

- `Papers.arxiv_2312_15532.chainDualStirringMutateSites`,
  `Papers.arxiv_2312_15532.chainDualPureMutateSite`,
  `Papers.arxiv_2312_15532.dualRdGeneratorLinear`,
  `Papers.arxiv_2312_15532.dualRdGeneratorLinear_eq_zero_of_isChainDualAbsorbed`: countable dual
  transitions and absorbing Markov generator $\widetilde{\mathcal{L}}^{rd}$ on
  `ChainDualConfig L N ν`.
- `Papers.arxiv_2312_15532.dualRdSectorMatrix`,
  `Papers.arxiv_2312_15532.isMarkovGenerator_dualRdSectorMatrix`,
  `Papers.arxiv_2312_15532.dualRdSectorMatrix_mulVec_apply`: finite-sector Markov generator
  matrix on `ChainDualTotalSector L N ν K`.
- `Papers.arxiv_2312_15532.prop_rd_duality_generator`,
  `Papers.arxiv_2312_15532.prop_rd_duality_generator_rdBoundaryRates`,
  `Papers.arxiv_2312_15532.isDualOperator_rdGeneratorMatrix_dualRdSectorMatrix`,
  `Papers.arxiv_2312_15532.isExpectationDual_exp_rdGeneratorMatrix_dualRdSector`: Proposition 2
  absorbing generator duality, `\eqref{boundaryParamRD}` specialization, finite-sector operator
  duality, and continuous-time Markov semigroup expectation duality.
- `Papers.arxiv_2312_15532.rd_joint_nonvacuity_witness`: concrete multi-species, multi-occupancy
  (`L = 2, N = 3, ν = 2`) witness jointly verifying `IsMarkovGenerator` and Proposition 2 duality.
- `Papers.arxiv_2312_15532.paperPureMutationHamiltonian`,
  `Papers.arxiv_2312_15532.paperRdHamiltonian`,
  `Papers.arxiv_2312_15532.not_prop_rd_duality_using_rhoLeft`,
  `Papers.arxiv_2312_15532.not_paperPureMutationHamiltonian_eq_transpose_or_comm`,
  `Papers.arxiv_2312_15532.not_paperRdHamiltonian_eq_transpose`,
  `Papers.arxiv_2312_15532.not_single_cDualityRelation`: counterexamples for Errata #5.

## Source correspondence

- Section 5.3.3 (`\label{propositin-duality-RD}`, `main.tex:2093–2139`): Proposition 2,
  `\eqref{DualGeneratorRD}`, duality function `main.tex:2104`, and Lie algebraic proof.

## Formalization Notes

- Disproves unnormalized `ρLeft` extra-site weights in Proposition 2 (`main.tex:2104`),
  the `Fin N` pure-mutation Hamiltonian (`main.tex:2120`), the un-adjusted `(Υ - 2 σ₁₂)` /
  missing site-$L$ Hamiltonian `H^{rd}` (`main.tex:2112`), and single-$c$ bulk intertwining
  (`\eqref{cDualityRelation}`).
-/

public section

namespace Papers.arxiv_2312_15532

open Finset BigOperators Matrix ProbabilityTheory

private lemma ite_true {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_of_eq_true _ _ (eq_true h)
private lemma ite_false {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := ite_eq_right_of_eq_false _ _ (eq_false h)

/-! ### 1. Dual reaction-diffusion process and Proposition 2 -/
section RdDualProcess

private noncomputable def rdDualJumpLinear {L N ν : ℕ}
    (step : ChainDualConfig L N ν → ChainDualConfig L N ν)
    (rate : ChainDualConfig L N ν → ℝ) : Module.End ℝ (ChainDualConfig L N ν → ℝ) where
  toFun f ξ := rate ξ * (f (step ξ) - f ξ)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply]; ring
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] private lemma rdDualJumpLinear_apply {L N ν : ℕ}
    (step : ChainDualConfig L N ν → ChainDualConfig L N ν)
    (rate : ChainDualConfig L N ν → ℝ) (f : ChainDualConfig L N ν → ℝ)
    (ξ : ChainDualConfig L N ν) :
    rdDualJumpLinear step rate f ξ = rate ξ * (f (step ξ) - f ξ) := by rfl

/-- Bulk stirring-mutation transition on `ChainDualConfig` leaving extra-sites unchanged. -/
def chainDualStirringMutateSites {L N ν : ℕ} [NeZero N] (ξ : ChainDualConfig L N ν)
    (x y : Fin L) (c : Fin (N - 2)) (A B : Fin N) : ChainDualConfig L N ν where
  left := ξ.left; bulk := stirringMutateSites ξ.bulk x y c A B; right := ξ.right

@[simp, grind =] theorem chainDualStirringMutateSites_left {L N ν : ℕ} [NeZero N]
    (ξ : ChainDualConfig L N ν) (x y : Fin L) (c : Fin (N - 2)) (A B : Fin N) :
    (chainDualStirringMutateSites ξ x y c A B).left = ξ.left := by rfl
@[simp, grind =] theorem chainDualStirringMutateSites_bulk {L N ν : ℕ} [NeZero N]
    (ξ : ChainDualConfig L N ν) (x y : Fin L) (c : Fin (N - 2)) (A B : Fin N) :
    (chainDualStirringMutateSites ξ x y c A B).bulk = stirringMutateSites ξ.bulk x y c A B := by rfl
@[simp, grind =] theorem chainDualStirringMutateSites_right {L N ν : ℕ} [NeZero N]
    (ξ : ChainDualConfig L N ν) (x y : Fin L) (c : Fin (N - 2)) (A B : Fin N) :
    (chainDualStirringMutateSites ξ x y c A B).right = ξ.right := by rfl

/-- Single-site pure-mutation transition on `ChainDualConfig` leaving extra-sites unchanged. -/
def chainDualPureMutateSite {L N ν : ℕ} (ξ : ChainDualConfig L N ν) (x : Fin L)
    (a b : Fin (N - 1)) : ChainDualConfig L N ν where
  left := ξ.left; bulk := replaceSite ξ.bulk x (speciesIdx b) (speciesIdx a); right := ξ.right

@[simp, grind =] theorem chainDualPureMutateSite_left {L N ν : ℕ} (ξ : ChainDualConfig L N ν)
    (x : Fin L) (a b : Fin (N - 1)) : (chainDualPureMutateSite ξ x a b).left = ξ.left := by rfl
@[simp, grind =] theorem chainDualPureMutateSite_bulk {L N ν : ℕ} (ξ : ChainDualConfig L N ν)
    (x : Fin L) (a b : Fin (N - 1)) :
    (chainDualPureMutateSite ξ x a b).bulk =
      replaceSite ξ.bulk x (speciesIdx b) (speciesIdx a) := by rfl
@[simp, grind =] theorem chainDualPureMutateSite_right {L N ν : ℕ} (ξ : ChainDualConfig L N ν)
    (x : Fin L) (a b : Fin (N - 1)) : (chainDualPureMutateSite ξ x a b).right = ξ.right := by rfl

/-- Dual bulk stirring edge generator on `ChainDualConfig`. -/
noncomputable def dualRdEdgeGeneratorLinear {L N ν : ℕ} (x y : Fin L) :
    Module.End ℝ (ChainDualConfig L N ν → ℝ) :=
  ∑ A : Fin N, ∑ B : Fin N, rdDualJumpLinear (fun ξ ↦ chainDualSwapSites ξ x y A B)
    (fun ξ ↦ (ξ.bulk x A : ℝ) * (ξ.bulk y B : ℝ))

@[simp, grind =] theorem dualRdEdgeGeneratorLinear_apply {L N ν : ℕ} (x y : Fin L)
    (f : ChainDualConfig L N ν → ℝ) (ξ : ChainDualConfig L N ν) :
    dualRdEdgeGeneratorLinear x y f ξ = ∑ A : Fin N, ∑ B : Fin N,
      (ξ.bulk x A : ℝ) * (ξ.bulk y B : ℝ) * (f (chainDualSwapSites ξ x y A B) - f ξ) := by
  simp [dualRdEdgeGeneratorLinear, LinearMap.sum_apply]

/-- Dual bulk stirring-mutation edge generator on `ChainDualConfig`. -/
noncomputable def dualRdStirringMutationEdgeGeneratorLinear {L N ν : ℕ} [NeZero N]
    (c : Fin (N - 2)) (x y : Fin L) : Module.End ℝ (ChainDualConfig L N ν → ℝ) :=
  ∑ A : Fin N, ∑ B : Fin N, rdDualJumpLinear (fun ξ ↦ chainDualStirringMutateSites ξ x y c A B)
    (fun ξ ↦ (ξ.bulk x A : ℝ) * (ξ.bulk y B : ℝ))

@[simp, grind =] theorem dualRdStirringMutationEdgeGeneratorLinear_apply {L N ν : ℕ} [NeZero N]
    (c : Fin (N - 2)) (x y : Fin L) (f : ChainDualConfig L N ν → ℝ) (ξ : ChainDualConfig L N ν) :
    dualRdStirringMutationEdgeGeneratorLinear c x y f ξ = ∑ A : Fin N, ∑ B : Fin N,
      (ξ.bulk x A : ℝ) * (ξ.bulk y B : ℝ) *
        (f (chainDualStirringMutateSites ξ x y c A B) - f ξ) := by
  simp [dualRdStirringMutationEdgeGeneratorLinear, LinearMap.sum_apply]

/-- Dual bulk pure-mutation generator at site `x` on `ChainDualConfig`. -/
noncomputable def dualRdPureMutationSiteGeneratorLinear {L N ν : ℕ} (x : Fin L) :
    Module.End ℝ (ChainDualConfig L N ν → ℝ) :=
  ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
    rdDualJumpLinear (fun ξ ↦ chainDualPureMutateSite ξ x a b)
      (fun ξ ↦ (ξ.bulk x (speciesIdx a) : ℝ))

@[simp, grind =] theorem dualRdPureMutationSiteGeneratorLinear_apply {L N ν : ℕ} (x : Fin L)
    (f : ChainDualConfig L N ν → ℝ) (ξ : ChainDualConfig L N ν) :
    dualRdPureMutationSiteGeneratorLinear x f ξ = ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
      (ξ.bulk x (speciesIdx a) : ℝ) * (f (chainDualPureMutateSite ξ x a b) - f ξ) := by
  simp [dualRdPureMutationSiteGeneratorLinear, LinearMap.sum_apply]

/-- Left absorbing dual boundary generator on `ChainDualConfig`. -/
noncomputable def dualRdLeftGeneratorLinear {L N ν : ℕ} [NeZero L] [NeZero N]
    (α : Fin N → ℝ) : Module.End ℝ (ChainDualConfig L N ν → ℝ) :=
  totalReservoirRate α • ∑ a : Fin (N - 1), rdDualJumpLinear (fun ξ ↦ chainDualAbsorbLeft ξ a)
    (fun ξ ↦ (ξ.bulk 0 (speciesIdx a) : ℝ))

@[simp, grind =] theorem dualRdLeftGeneratorLinear_apply {L N ν : ℕ} [NeZero L] [NeZero N]
    (α : Fin N → ℝ) (f : ChainDualConfig L N ν → ℝ) (ξ : ChainDualConfig L N ν) :
    dualRdLeftGeneratorLinear α f ξ = totalReservoirRate α * ∑ a : Fin (N - 1),
      (ξ.bulk 0 (speciesIdx a) : ℝ) * (f (chainDualAbsorbLeft ξ a) - f ξ) := by
  simp [dualRdLeftGeneratorLinear, LinearMap.sum_apply]

/-- Right absorbing dual boundary generator on `ChainDualConfig`. -/
noncomputable def dualRdRightGeneratorLinear {L N ν : ℕ} [NeZero L] [NeZero N]
    (β : Fin N → ℝ) : Module.End ℝ (ChainDualConfig L N ν → ℝ) :=
  totalReservoirRate β • ∑ a : Fin (N - 1), rdDualJumpLinear (fun ξ ↦ chainDualAbsorbRight ξ a)
    (fun ξ ↦ (ξ.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) : ℝ))

@[simp, grind =] theorem dualRdRightGeneratorLinear_apply {L N ν : ℕ} [NeZero L] [NeZero N]
    (β : Fin N → ℝ) (f : ChainDualConfig L N ν → ℝ) (ξ : ChainDualConfig L N ν) :
    dualRdRightGeneratorLinear β f ξ = totalReservoirRate β * ∑ a : Fin (N - 1),
      (ξ.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) : ℝ) *
        (f (chainDualAbsorbRight ξ a) - f ξ) := by
  simp [dualRdRightGeneratorLinear, LinearMap.sum_apply]

/-- Full countable absorbing dual RD generator $\widetilde{\mathcal{L}}^{rd}$
(`\eqref{DualGeneratorRD}`). -/
noncomputable def dualRdGeneratorLinear {L N ν : ℕ} [NeZero L] [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ)
    (α β : Fin N → ℝ) : Module.End ℝ (ChainDualConfig L N ν → ℝ) :=
  dualRdLeftGeneratorLinear α +
    (∑ i : Fin (L - 1), (σ₁₁ • dualRdEdgeGeneratorLinear ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
      σ₁₂ • ∑ c : Fin (N - 2),
        dualRdStirringMutationEdgeGeneratorLinear c ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)) +
    (Υ - 2 * (ν : ℝ) * σ₁₂) • ∑ x : Fin L, dualRdPureMutationSiteGeneratorLinear x +
    dualRdRightGeneratorLinear β

theorem dualRdGeneratorLinear_def {L N ν : ℕ} [NeZero L] [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ)
    (α β : Fin N → ℝ) :
    dualRdGeneratorLinear (L := L) (N := N) (ν := ν) σ₁₁ σ₁₂ Υ α β =
      dualRdLeftGeneratorLinear α +
        (∑ i : Fin (L - 1),
          (σ₁₁ • dualRdEdgeGeneratorLinear ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
          σ₁₂ • ∑ c : Fin (N - 2),
            dualRdStirringMutationEdgeGeneratorLinear c ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)) +
        (Υ - 2 * (ν : ℝ) * σ₁₂) • ∑ x : Fin L, dualRdPureMutationSiteGeneratorLinear x +
        dualRdRightGeneratorLinear β := by rfl

@[simp, grind =] theorem dualRdGeneratorLinear_apply {L N ν : ℕ} [NeZero L] [NeZero N]
    (σ₁₁ σ₁₂ Υ : ℝ) (α β : Fin N → ℝ) (f : ChainDualConfig L N ν → ℝ)
    (ξ : ChainDualConfig L N ν) :
    dualRdGeneratorLinear σ₁₁ σ₁₂ Υ α β f ξ = dualRdLeftGeneratorLinear α f ξ +
      (∑ i : Fin (L - 1), (σ₁₁ * dualRdEdgeGeneratorLinear ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
        f ξ + σ₁₂ * ∑ c : Fin (N - 2), dualRdStirringMutationEdgeGeneratorLinear c
        ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ f ξ)) +
      (Υ - 2 * (ν : ℝ) * σ₁₂) * ∑ x : Fin L, dualRdPureMutationSiteGeneratorLinear x f ξ +
      dualRdRightGeneratorLinear β f ξ := by
  simp [dualRdGeneratorLinear_def, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Bulk-voided configurations (`IsChainDualAbsorbed ξ`) are absorbing for
`dualRdGeneratorLinear`. -/
theorem dualRdGeneratorLinear_eq_zero_of_isChainDualAbsorbed {L N ν : ℕ} [NeZero L] [NeZero N]
    (σ₁₁ σ₁₂ Υ : ℝ) (α β : Fin N → ℝ) (f : ChainDualConfig L N ν → ℝ)
    {ξ : ChainDualConfig L N ν} (hAbs : IsChainDualAbsorbed ξ) :
    dualRdGeneratorLinear σ₁₁ σ₁₂ Υ α β f ξ = 0 := by
  have h0 := (isChainDualAbsorbed_iff ξ).mp hAbs
  have he1 : ∀ x y : Fin L, dualRdEdgeGeneratorLinear x y f ξ = 0 := fun x y ↦ by
    rw [dualRdEdgeGeneratorLinear_apply]
    refine sum_eq_zero fun A _ ↦ sum_eq_zero fun B _ ↦ ?_
    rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl; · simp [h0 x a]
    rcases eq_speciesIdx_or_eq_holeIdx B with ⟨b, rfl⟩ | rfl; · simp [h0 y b]
    rw [show chainDualSwapSites ξ x y (holeIdx N) (holeIdx N) = ξ by ext <;> simp, sub_self,
      mul_zero]
  have he2 : ∀ c x y, dualRdStirringMutationEdgeGeneratorLinear c x y f ξ = 0 := fun c x y ↦ by
    rw [dualRdStirringMutationEdgeGeneratorLinear_apply]
    refine sum_eq_zero fun A _ ↦ sum_eq_zero fun B _ ↦ ?_
    rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl; · simp [h0 x a]
    rcases eq_speciesIdx_or_eq_holeIdx B with ⟨b, rfl⟩ | rfl; · simp [h0 y b]
    rcases eq_zero_or_pos ν with rfl | hν
    · simp [Nat.eq_zero_of_le_zero (siteOccupation_le (ξ.bulk x) (holeIdx N))]
    · have hxN : 0 < ξ.bulk x (holeIdx N) := by rw [siteOccupation_hole_eq]; simp [h0 x, hν]
      have hyN : 0 < ξ.bulk y (holeIdx N) := by rw [siteOccupation_hole_eq]; simp [h0 y, hν]
      have hst : stirringMutateSites ξ.bulk x y c (holeIdx N) (holeIdx N) = ξ.bulk := by
        by_cases hxy : x = y; · subst hxy; simp
        ext z C; by_cases hzx : z = x
        · subst hzx; rw [stirringMutateSites_left _ hxy c hxN hyN, speciesShiftPerm_holeIdx,
            siteTransfer_self]
        · by_cases hzy : z = y
          · subst hzy; rw [stirringMutateSites_right _ hxy c hxN hyN, speciesShiftPerm_holeIdx,
              siteTransfer_self]
          · rw [stirringMutateSites_other _ hzx hzy]
      rw [show chainDualStirringMutateSites ξ x y c (holeIdx N) (holeIdx N) = ξ by
        ext <;> simp [hst], sub_self, mul_zero]
  simp [dualRdGeneratorLinear_apply, h0, he1, he2]

private lemma sum_species_eq_total_sub_hole {L N ν : ℕ} [NeZero N]
    (m : StirringConfig (Fin L) N ν) :
    (∑ a : Fin (N - 1), ∑ z : Fin L, m z (speciesIdx a)) + ∑ z : Fin L, m z (holeIdx N) =
      L * ν := by
  rw [sum_comm, ← sum_add_distrib]
  simp_rw [fun z ↦ (sum_fin_eq_sum_speciesIdx_add_holeIdx (m z ·)).symm.trans (m z).sum_count,
    sum_const, card_fin, smul_eq_mul]

/-- Total dual particle count across species is conserved under `chainDualStirringMutateSites`. -/
theorem sum_chainDualTotalSpeciesCount_chainDualStirringMutateSites {L N ν : ℕ} [NeZero N]
    {ξ : ChainDualConfig L N ν} {x y : Fin L} (c : Fin (N - 2)) {A B : Fin N}
    (hxA : 0 < ξ.bulk x A) (hyB : 0 < ξ.bulk y B) :
    ∑ a : Fin (N - 1), chainDualTotalSpeciesCount (chainDualStirringMutateSites ξ x y c A B) a =
      ∑ a : Fin (N - 1), chainDualTotalSpeciesCount ξ a := by
  simp only [chainDualTotalSpeciesCount_apply, chainDualStirringMutateSites_left,
    chainDualStirringMutateSites_bulk, chainDualStirringMutateSites_right, sum_add_distrib]
  congr 1; congr 1
  have h1 := sum_species_eq_total_sub_hole (stirringMutateSites ξ.bulk x y c A B)
  have h2 := sum_species_eq_total_sub_hole ξ.bulk
  suffices hhole : ∑ z : Fin L, stirringMutateSites ξ.bulk x y c A B z (holeIdx N) =
      ∑ z : Fin L, ξ.bulk z (holeIdx N) by omega
  by_cases hxy : x = y; · subst hxy; simp
  set rest : Finset (Fin L) := (univ.erase x).erase y
  have hsplit : ∀ m : StirringConfig (Fin L) N ν, (∑ z : Fin L, m z (holeIdx N)) =
      m x (holeIdx N) + m y (holeIdx N) + ∑ z ∈ rest, m z (holeIdx N) := fun m ↦ by
    rw [← add_sum_erase univ (fun z ↦ m z (holeIdx N)) (mem_univ x),
      ← add_sum_erase (univ.erase x) (fun z ↦ m z (holeIdx N))
        (mem_erase.mpr ⟨Ne.symm hxy, mem_univ y⟩), add_assoc]
  rw [hsplit _, hsplit _, stirringMutateSites_left ξ.bulk hxy c hxA hyB,
    stirringMutateSites_right ξ.bulk hxy c hxA hyB, sum_congr rfl fun z hz ↦ by
      rw [stirringMutateSites_other ξ.bulk
        (mem_erase.mp (mem_of_mem_erase hz)).1 (mem_erase.mp hz).1],
    siteTransfer_apply_of_pos hxA, siteTransfer_apply_of_pos hyB]
  by_cases hAN : A = holeIdx N <;> by_cases hBN : B = holeIdx N
  · subst hAN hBN; simp; omega
  · subst hAN; simp [Ne.symm hBN, Ne.symm (mt (speciesShiftPerm_eq_holeIdx_iff c B).mp hBN)]; omega
  · subst hBN; simp [Ne.symm hAN, Ne.symm (mt (speciesShiftPerm_eq_holeIdx_iff c A).mp hAN)]; omega
  · simp [Ne.symm hAN, Ne.symm hBN, Ne.symm (mt (speciesShiftPerm_eq_holeIdx_iff c A).mp hAN),
      Ne.symm (mt (speciesShiftPerm_eq_holeIdx_iff c B).mp hBN)]

/-- Total dual particle count across species is conserved under `chainDualPureMutateSite`. -/
theorem sum_chainDualTotalSpeciesCount_chainDualPureMutateSite {L N ν : ℕ} [NeZero N]
    (ξ : ChainDualConfig L N ν) (x : Fin L) (a b : Fin (N - 1)) :
    ∑ d : Fin (N - 1), chainDualTotalSpeciesCount (chainDualPureMutateSite ξ x a b) d =
      ∑ d : Fin (N - 1), chainDualTotalSpeciesCount ξ d := by
  simp only [chainDualTotalSpeciesCount_apply, chainDualPureMutateSite_left,
    chainDualPureMutateSite_bulk, chainDualPureMutateSite_right, sum_add_distrib]
  congr 1; congr 1
  have h1 := sum_species_eq_total_sub_hole (replaceSite ξ.bulk x (speciesIdx b) (speciesIdx a))
  have h2 := sum_species_eq_total_sub_hole ξ.bulk
  suffices hhole : ∑ z : Fin L, replaceSite ξ.bulk x (speciesIdx b) (speciesIdx a) z (holeIdx N) =
      ∑ z : Fin L, ξ.bulk z (holeIdx N) by omega
  refine sum_congr rfl fun z _ ↦ ?_
  by_cases hzx : z = x
  · subst hzx; rw [replaceSite_same]
    by_cases hpos : 0 < ξ.bulk z (speciesIdx a)
    · rw [siteTransfer_apply_of_pos hpos]; simp
    · rw [siteTransfer_of_eq_zero (Nat.eq_zero_of_not_pos hpos)]
  · rw [replaceSite_of_ne _ hzx]

private abbrev RdDualJumpIdx (L N : ℕ) : Type :=
  Fin (N - 1) ⊕ (Fin (L - 1) × Fin N × Fin N) ⊕ (Fin (L - 1) × Fin (N - 2) × Fin N × Fin N) ⊕
    (Fin L × Fin (N - 1) × Fin (N - 1)) ⊕ Fin (N - 1)

private noncomputable def rdDualJumpRate {L N ν : ℕ} [NeZero L] (σ₁₁ σ₁₂ Υ : ℝ)
    (α β : Fin N → ℝ) (ξ : ChainDualConfig L N ν) : RdDualJumpIdx L N → ℝ
  | Sum.inl a => totalReservoirRate α * (ξ.bulk 0 (speciesIdx a) : ℝ)
  | Sum.inr (Sum.inl (i, A, B)) => σ₁₁ * ((ξ.bulk ⟨i.1, by omega⟩ A : ℝ) *
      (ξ.bulk ⟨i.1 + 1, by omega⟩ B : ℝ))
  | Sum.inr (Sum.inr (Sum.inl (i, c, A, B))) => σ₁₂ * ((ξ.bulk ⟨i.1, by omega⟩ A : ℝ) *
      (ξ.bulk ⟨i.1 + 1, by omega⟩ B : ℝ))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (x, a, _)))) =>
      (Υ - 2 * (ν : ℝ) * σ₁₂) * (ξ.bulk x (speciesIdx a) : ℝ)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr a))) => totalReservoirRate β *
      (ξ.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) : ℝ)

private def rdDualJumpStep {L N ν : ℕ} [NeZero L] [NeZero N] (ξ : ChainDualConfig L N ν) :
    RdDualJumpIdx L N → ChainDualConfig L N ν
  | Sum.inl a => chainDualAbsorbLeft ξ a
  | Sum.inr (Sum.inl (i, A, B)) => chainDualSwapSites ξ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ A B
  | Sum.inr (Sum.inr (Sum.inl (i, c, A, B))) =>
      chainDualStirringMutateSites ξ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ c A B
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (x, a, b)))) => chainDualPureMutateSite ξ x a b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr a))) => chainDualAbsorbRight ξ a

/-- Countable dual jump rate kernel on `ChainDualConfig L N ν` for the dual RD process. -/
noncomputable def dualRdRateKernel {L N ν : ℕ} [NeZero L] [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ)
    (α β : Fin N → ℝ) (ξ η : ChainDualConfig L N ν) : ℝ :=
  ∑ idx : RdDualJumpIdx L N,
    if η = rdDualJumpStep ξ idx then rdDualJumpRate σ₁₁ σ₁₂ Υ α β ξ idx else 0

/-- Finite-sector Markov generator matrix for the dual RD process on
`ChainDualTotalSector L N ν K`. -/
noncomputable def dualRdSectorMatrix {L N ν : ℕ} [NeZero L] [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ)
    (α β : Fin N → ℝ) (K : ℕ) :
    Matrix (ChainDualTotalSector L N ν K) (ChainDualTotalSector L N ν K) ℝ :=
  sectorJumpGenerator (dualRdRateKernel σ₁₁ σ₁₂ Υ α β)

theorem dualRdSectorMatrix_def {L N ν : ℕ} [NeZero L] [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ)
    (α β : Fin N → ℝ) (K : ℕ) :
    dualRdSectorMatrix (L := L) (N := N) (ν := ν) σ₁₁ σ₁₂ Υ α β K =
      sectorJumpGenerator (dualRdRateKernel σ₁₁ σ₁₂ Υ α β) := by rfl

/-- `dualRdSectorMatrix` is a Markov generator under `0 ≤ σ₁₁`, `0 ≤ σ₁₂`, `2 ν σ₁₂ ≤ Υ`, and
`0 ≤ α, β`. -/
theorem isMarkovGenerator_dualRdSectorMatrix {L N ν : ℕ} [NeZero L] [NeZero N]
    {σ₁₁ σ₁₂ Υ : ℝ} {α β : Fin N → ℝ} (h11 : 0 ≤ σ₁₁) (h12 : 0 ≤ σ₁₂)
    (hUp : 2 * (ν : ℝ) * σ₁₂ ≤ Υ) (hα : ∀ A, 0 ≤ α A) (hβ : ∀ A, 0 ≤ β A) (K : ℕ) :
    (dualRdSectorMatrix (L := L) (N := N) (ν := ν) σ₁₁ σ₁₂ Υ α β K).IsMarkovGenerator := by
  refine isMarkovGenerator_sectorJumpGenerator fun u _ _ ↦ sum_nonneg fun idx _ ↦ ?_
  split_ifs
  · rcases idx with a | ⟨i, A, B⟩ | ⟨i, c, A, B⟩ | ⟨x, a, b⟩ | a
    · exact mul_nonneg (sum_nonneg fun C _ ↦ hα C) (Nat.cast_nonneg _)
    · exact mul_nonneg h11 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · exact mul_nonneg h12 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · exact mul_nonneg (sub_nonneg.mpr hUp) (Nat.cast_nonneg _)
    · exact mul_nonneg (sum_nonneg fun C _ ↦ hβ C) (Nat.cast_nonneg _)
  · exact le_rfl

@[simp, grind =] theorem dualRdSectorMatrix_mulVec_apply {L N ν : ℕ} [NeZero L] [NeZero N]
    (σ₁₁ σ₁₂ Υ : ℝ) (α β : Fin N → ℝ) (K : ℕ) (f : ChainDualConfig L N ν → ℝ)
    (u : ChainDualTotalSector L N ν K) :
    (dualRdSectorMatrix σ₁₁ σ₁₂ Υ α β K *ᵥ (f ∘ Subtype.val)) u =
      dualRdGeneratorLinear σ₁₁ σ₁₂ Υ α β f u.1 := by
  have hmul := sectorJumpGenerator_mulVec_apply
    (P := fun ξ : ChainDualConfig L N ν ↦ ∑ a : Fin (N - 1), chainDualTotalSpeciesCount ξ a = K)
    (rdDualJumpRate σ₁₁ σ₁₂ Υ α β) rdDualJumpStep (fun ξ idx hP hr _ ↦ by
      rcases idx with a | ⟨i, A, B⟩ | ⟨i, c, A, B⟩ | ⟨x, a, b⟩ | a
      · exact (sum_congr rfl fun b _ ↦
          chainDualTotalSpeciesCount_chainDualAbsorbLeft ξ a b).trans hP
      · dsimp only [rdDualJumpRate] at hr
        exact (sum_congr rfl fun b _ ↦ chainDualTotalSpeciesCount_chainDualSwapSites
          (Nat.pos_of_ne_zero fun h0 ↦ hr (by rw [h0]; simp))
          (Nat.pos_of_ne_zero fun h0 ↦ hr (by rw [h0]; simp)) b).trans hP
      · dsimp only [rdDualJumpRate] at hr
        exact (sum_chainDualTotalSpeciesCount_chainDualStirringMutateSites c
          (Nat.pos_of_ne_zero fun h0 ↦ hr (by rw [h0]; simp))
          (Nat.pos_of_ne_zero fun h0 ↦ hr (by rw [h0]; simp))).trans hP
      · exact (sum_chainDualTotalSpeciesCount_chainDualPureMutateSite ξ x a b).trans hP
      · exact (sum_congr rfl fun b _ ↦
          chainDualTotalSpeciesCount_chainDualAbsorbRight ξ a b).trans hP) f u
  rw [dualRdSectorMatrix_def,
    show dualRdRateKernel (L := L) (N := N) (ν := ν) σ₁₁ σ₁₂ Υ α β = fun ξ η ↦
      ∑ idx : RdDualJumpIdx L N,
        if η = rdDualJumpStep ξ idx then rdDualJumpRate σ₁₁ σ₁₂ Υ α β ξ idx else 0 from rfl,
    hmul, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    dualRdGeneratorLinear_apply, dualRdLeftGeneratorLinear_apply, dualRdRightGeneratorLinear_apply]
  simp_rw [Fintype.sum_prod_type, dualRdEdgeGeneratorLinear_apply,
    dualRdStirringMutationEdgeGeneratorLinear_apply, dualRdPureMutationSiteGeneratorLinear_apply,
    rdDualJumpRate, rdDualJumpStep, sum_add_distrib, mul_sum, mul_assoc]; abel

private lemma siteGeneratorLinear_graphBulkDuality {L N ν : ℕ} [NeZero N] {γ : Fin N → ℝ}
    (hγ : ∀ A : Fin N, 0 ≤ γ A) (x : Fin L) (n q : StirringConfig (Fin L) N ν) :
    siteGeneratorLinear (fun _ ↦ γ) x (fun m ↦ graphBulkDualityMatrix m q) n =
      totalReservoirRate γ * ∑ a : Fin (N - 1), (q x (speciesIdx a) : ℝ) *
        (reservoirDensity γ (speciesIdx a) *
            graphBulkDualityMatrix n (replaceSite q x (holeIdx N) (speciesIdx a)) -
          graphBulkDualityMatrix n q) := by
  let ρ : Fin L → Fin (N - 1) → ℝ := fun _ a ↦ reservoirDensity γ (speciesIdx a)
  let ξ : DualConfig (Fin L) N ν := ⟨q, fun _ _ ↦ 0⟩
  have hD : ∀ m : StirringConfig (Fin L) N ν, stirringDualityFunc ρ m ξ =
      graphBulkDualityMatrix m q := fun m ↦ by
    rw [stirringDualityFunc_apply, graphBulkDualityMatrix_def, Matrix.of_apply]
    exact prod_congr rfl fun z _ ↦ by simp [ξ, siteBulkDualityMatrix_apply]
  have hdual := siteGeneratorLinear_stirringDualityFunc (α := fun _ : Fin L ↦ γ) (x := x) hγ n ξ
  rw [show (fun m ↦ stirringDualityFunc ρ m ξ) = fun m ↦ graphBulkDualityMatrix m q from
      funext hD, dualSiteGeneratorLinear_apply] at hdual
  rw [hdual]; refine congrArg (totalReservoirRate γ * ·) (sum_congr rfl fun a _ ↦ ?_)
  by_cases hpos : 0 < q x (speciesIdx a)
  · have hstep : stirringDualityFunc ρ n (dualAbsorbSite ξ x a) =
        reservoirDensity γ (speciesIdx a) *
          graphBulkDualityMatrix n (replaceSite q x (holeIdx N) (speciesIdx a)) := by
      rw [stirringDualityFunc_apply, dualAbsorbSite_bulk_of_pos hpos,
        dualAbsorbSite_extra_of_pos hpos, graphBulkDualityMatrix_def, Matrix.of_apply,
        prod_mul_distrib, mul_comm]
      refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun z _ ↦ (siteBulkDualityMatrix_apply _ _).symm)
      rw [← mul_prod_erase univ _ (mem_univ x), Function.update_self,
        prod_eq_one (s := univ.erase x) fun z hz ↦ prod_eq_one fun b _ ↦ by
          simp [ξ, Function.update_of_ne (ne_of_mem_erase hz)], mul_one,
        ← mul_prod_erase univ _ (mem_univ a), Function.update_self,
        prod_eq_one (s := univ.erase a) fun b hb ↦ by
          simp [ξ, Function.update_of_ne (ne_of_mem_erase hb)], mul_one]
      simp [ξ, ρ]
    rw [hstep, hD]
  · simp [ξ, Nat.eq_zero_of_not_pos hpos]

private lemma chainDualityFunc_eq_w_mul_graphBulkDuality {L N ν : ℕ} [NeZero N]
    (ρLeft ρRight : Fin (N - 1) → ℝ) (m q : StirringConfig (Fin L) N ν)
    (l r : Fin (N - 1) → ℕ) :
    chainDualityFunc ρLeft ρRight m ⟨l, q, r⟩ =
      ((∏ a : Fin (N - 1), ρLeft a ^ l a) * (∏ a : Fin (N - 1), ρRight a ^ r a)) *
        graphBulkDualityMatrix m q := by
  rw [chainDualityFunc_apply, graphBulkDualityMatrix_def, Matrix.of_apply,
    show (∏ x : Fin L, singleSiteDualityFactor (m x) (q x)) =
      ∏ x : Fin L, siteBulkDualityMatrix (m x) (q x) from
      prod_congr rfl fun x _ ↦ (siteBulkDualityMatrix_apply _ _).symm]; ring

private lemma prod_pow_update_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (e : ι → ℕ) (a : ι) :
    (∏ b : ι, v b ^ Function.update e a (e a + 1) b) = v a * ∏ b : ι, v b ^ e b := by
  rw [← mul_prod_erase univ (fun b ↦ v b ^ Function.update e a (e a + 1) b) (mem_univ a),
    ← mul_prod_erase univ (fun b ↦ v b ^ e b) (mem_univ a), Function.update_self, pow_succ,
    prod_congr rfl fun b hb ↦ by rw [Function.update_of_ne (ne_of_mem_erase hb)]]; ring

private lemma bulk_intertwine_duality_aux {L N ν : ℕ} [NeZero N]
    (M : Matrix (StirringConfig (Fin L) N ν) (StirringConfig (Fin L) N ν) ℝ)
    (Lp : Module.End ℝ (StirringConfig (Fin L) N ν → ℝ))
    (Ld : Module.End ℝ (ChainDualConfig L N ν → ℝ))
    (hMp : ∀ f n, (M *ᵥ f) n = Lp f n)
    (hMd : ∀ (f : ChainDualConfig L N ν → ℝ) (ξ : ChainDualConfig L N ν),
      (M *ᵥ (fun q ↦ f ⟨ξ.left, q, ξ.right⟩)) ξ.bulk = Ld f ξ)
    (hInt : M * graphBulkDualityMatrix = graphBulkDualityMatrix * Mᵀ)
    (ρLeft ρRight : Fin (N - 1) → ℝ) (n : StirringConfig (Fin L) N ν)
    (ξ : ChainDualConfig L N ν) :
    Lp (fun m ↦ chainDualityFunc ρLeft ρRight m ξ) n =
      Ld (fun η ↦ chainDualityFunc ρLeft ρRight n η) ξ := by
  set D : Matrix (StirringConfig (Fin L) N ν) (StirringConfig (Fin L) N ν) ℝ :=
    graphBulkDualityMatrix
  set w : ℝ := (∏ a : Fin (N - 1), ρLeft a ^ ξ.left a) *
    (∏ a : Fin (N - 1), ρRight a ^ ξ.right a)
  have h1 : (fun m ↦ chainDualityFunc ρLeft ρRight m ξ) = w • fun m ↦ D m ξ.bulk :=
    funext fun m ↦ chainDualityFunc_eq_w_mul_graphBulkDuality ρLeft ρRight m ξ.bulk ξ.left ξ.right
  have h2 : (fun q ↦ chainDualityFunc ρLeft ρRight n ⟨ξ.left, q, ξ.right⟩) =
      w • fun q ↦ D n q :=
    funext fun q ↦ chainDualityFunc_eq_w_mul_graphBulkDuality ρLeft ρRight n q ξ.left ξ.right
  have hL : (M * D) n ξ.bulk = Lp (fun m ↦ D m ξ.bulk) n := by rw [← hMp]; rfl
  have hR : (D * Mᵀ) n ξ.bulk = (M *ᵥ (fun q ↦ D n q)) ξ.bulk := by
    simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  rw [h1, map_smul, Pi.smul_apply, smul_eq_mul, ← hL, show M * D = D * Mᵀ from hInt, hR,
    ← hMd, h2, mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- **Proposition 2**: generator duality between the open-chain
reaction-diffusion process `rdGeneratorLinear` and the absorbing dual process
`dualRdGeneratorLinear` with respect to `chainDualityFunc` using normalized reservoir densities
`reservoirDensity α`, `reservoirDensity β`. -/
theorem prop_rd_duality_generator {L N ν : ℕ} [NeZero L] [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ)
    {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (n : StirringConfig (Fin L) N ν) (ξ : ChainDualConfig L N ν) :
    let ρLeft : Fin (N - 1) → ℝ := fun a ↦ reservoirDensity α (speciesIdx a)
    let ρRight : Fin (N - 1) → ℝ := fun a ↦ reservoirDensity β (speciesIdx a)
    rdGeneratorLinear σ₁₁ σ₁₂ Υ α β (fun m ↦ chainDualityFunc ρLeft ρRight m ξ) n =
      dualRdGeneratorLinear σ₁₁ σ₁₂ Υ α β (fun η ↦ chainDualityFunc ρLeft ρRight n η) ξ := by
  intro ρLeft ρRight; rw [rdGeneratorLinear_apply, dualRdGeneratorLinear_apply]
  set w : ℝ := (∏ a : Fin (N - 1), ρLeft a ^ ξ.left a) *
    (∏ a : Fin (N - 1), ρRight a ^ ξ.right a)
  have hD : (fun m ↦ chainDualityFunc ρLeft ρRight m ξ) =
      w • fun m ↦ graphBulkDualityMatrix m ξ.bulk :=
    funext fun m ↦ chainDualityFunc_eq_w_mul_graphBulkDuality ρLeft ρRight m _ _ _
  have hleft : siteGeneratorLinear (fun _ ↦ α) ⟨0, NeZero.pos L⟩
        (fun m ↦ chainDualityFunc ρLeft ρRight m ξ) n =
      dualRdLeftGeneratorLinear α (fun η ↦ chainDualityFunc ρLeft ρRight n η) ξ := by
    rw [hD, map_smul, Pi.smul_apply, smul_eq_mul,
      siteGeneratorLinear_graphBulkDuality hα ⟨0, NeZero.pos L⟩ n ξ.bulk,
      dualRdLeftGeneratorLinear_apply, ← mul_assoc w, mul_comm w, mul_assoc]
    refine congrArg (totalReservoirRate α * ·) (by
      rw [mul_sum]; refine sum_congr rfl fun a _ ↦ ?_
      rw [show (⟨0, NeZero.pos L⟩ : Fin L) = 0 from rfl]
      by_cases hpos : 0 < ξ.bulk 0 (speciesIdx a)
      · rw [chainDualAbsorbLeft_of_pos hpos,
          chainDualityFunc_eq_w_mul_graphBulkDuality ρLeft ρRight n _ _ _,
          chainDualityFunc_eq_w_mul_graphBulkDuality ρLeft ρRight n ξ.bulk ξ.left ξ.right,
          prod_pow_update_succ, mul_assoc (ρLeft a), ← show w = _ from rfl]; ring
      · simp [Nat.eq_zero_of_not_pos hpos])
  have hright : siteGeneratorLinear (fun _ ↦ β) ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
        (fun m ↦ chainDualityFunc ρLeft ρRight m ξ) n =
      dualRdRightGeneratorLinear β (fun η ↦ chainDualityFunc ρLeft ρRight n η) ξ := by
    set xL : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
    rw [hD, map_smul, Pi.smul_apply, smul_eq_mul,
      siteGeneratorLinear_graphBulkDuality hβ xL n ξ.bulk,
      dualRdRightGeneratorLinear_apply, ← mul_assoc w, mul_comm w, mul_assoc]
    refine congrArg (totalReservoirRate β * ·) (by
      rw [mul_sum]; refine sum_congr rfl fun a _ ↦ ?_
      by_cases hpos : 0 < ξ.bulk xL (speciesIdx a)
      · rw [chainDualAbsorbRight_of_pos hpos,
          chainDualityFunc_eq_w_mul_graphBulkDuality ρLeft ρRight n _ _ _,
          chainDualityFunc_eq_w_mul_graphBulkDuality ρLeft ρRight n ξ.bulk ξ.left ξ.right,
          prod_pow_update_succ, mul_comm (∏ b, ρLeft b ^ ξ.left b), mul_assoc (ρRight a),
          mul_comm (∏ b, ρRight b ^ ξ.right b), ← show w = _ from rfl]; ring
      · simp [xL, Nat.eq_zero_of_not_pos hpos])
  have hedge : ∀ x y : Fin L,
      edgeGeneratorLinear x y (fun m ↦ chainDualityFunc ρLeft ρRight m ξ) n =
      dualRdEdgeGeneratorLinear x y (fun η ↦ chainDualityFunc ρLeft ρRight n η) ξ := fun x y ↦
    bulk_intertwine_duality_aux (edgeGeneratorMatrix x y) (edgeGeneratorLinear x y)
      (dualRdEdgeGeneratorLinear x y) (edgeGeneratorMatrix_mulVec_apply x y) (fun f η ↦ by
        simp only [edgeGeneratorMatrix_mulVec_apply, edgeGeneratorLinear_apply,
          dualRdEdgeGeneratorLinear_apply]
        exact sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ by
          rw [show chainDualSwapSites η x y A B = ⟨η.left, swapSites η.bulk x y A B, η.right⟩ by
            ext <;> simp])
      (by have h := edgeHamiltonian_transpose_mul_graphBulkDualityMatrix
            (V := Fin L) (N := N) (ν := ν) x y
          rwa [edgeHamiltonian_eq_transpose, transpose_transpose] at h) ρLeft ρRight n ξ
  have hsm : ∀ x y : Fin L,
      (∑ c : Fin (N - 2), stirringMutationEdgeGeneratorLinear c x y
          (fun m ↦ chainDualityFunc ρLeft ρRight m ξ) n) =
        ∑ c : Fin (N - 2), dualRdStirringMutationEdgeGeneratorLinear c x y
          (fun η ↦ chainDualityFunc ρLeft ρRight n η) ξ := fun x y ↦ by
    simpa [LinearMap.sum_apply] using bulk_intertwine_duality_aux
      (∑ c : Fin (N - 2), stirringMutationEdgeGeneratorMatrix c x y)
      (∑ c : Fin (N - 2), stirringMutationEdgeGeneratorLinear c x y)
      (∑ c : Fin (N - 2), dualRdStirringMutationEdgeGeneratorLinear c x y)
      (fun f m ↦ by simp [sum_mulVec, LinearMap.sum_apply]) (fun f η ↦ by
        simp only [sum_mulVec, Finset.sum_apply, LinearMap.sum_apply,
          stirringMutationEdgeGeneratorMatrix_mulVec_apply,
          stirringMutationEdgeGeneratorLinear_apply,
          dualRdStirringMutationEdgeGeneratorLinear_apply]
        exact sum_congr rfl fun c _ ↦ sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ by
          rw [show chainDualStirringMutateSites η x y c A B =
            ⟨η.left, stirringMutateSites η.bulk x y c A B, η.right⟩ by ext <;> simp])
      (by have h := sum_stirringMutationEdgeHamiltonian_transpose_mul_graphBulkDualityMatrix
            (V := Fin L) (N := N) (ν := ν) x y
          simp_rw [stirringMutationEdgeHamiltonian_eq_transpose, ← transpose_sum,
            transpose_transpose] at h; exact h) ρLeft ρRight n ξ
  have hpm : ∀ x : Fin L, pureMutationSiteGeneratorLinear x
        (fun m ↦ chainDualityFunc ρLeft ρRight m ξ) n =
      dualRdPureMutationSiteGeneratorLinear x (fun η ↦ chainDualityFunc ρLeft ρRight n η) ξ :=
    fun x ↦ bulk_intertwine_duality_aux (pureMutationSiteGeneratorMatrix x)
      (pureMutationSiteGeneratorLinear x) (dualRdPureMutationSiteGeneratorLinear x)
      (pureMutationSiteGeneratorMatrix_mulVec_apply x) (fun f η ↦ by
        simp only [pureMutationSiteGeneratorMatrix_mulVec_apply,
          pureMutationSiteGeneratorLinear_apply, dualRdPureMutationSiteGeneratorLinear_apply]
        exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by
          rw [show chainDualPureMutateSite η x a b =
            ⟨η.left, replaceSite η.bulk x (speciesIdx b) (speciesIdx a), η.right⟩ by ext <;> simp])
      (by have h := pureMutationSiteHamiltonian_transpose_mul_graphBulkDualityMatrix
            (V := Fin L) (N := N) (ν := ν) x
          rwa [pureMutationSiteHamiltonian_eq_transpose, transpose_transpose] at h) ρLeft ρRight n ξ
  rw [hleft, hright]; simp_rw [hedge, hsm, hpm]

/-- Specialized Proposition 2 corollary for boundary rates `rdBoundaryRates ν σ₁₁ σ₁₂ ρLeft/ρRight`,
explicitly expressing the normalized extra-site densities via `\eqref{boundaryParamRD}`. -/
theorem prop_rd_duality_generator_rdBoundaryRates {L N ν : ℕ} [NeZero L] [NeZero N]
    (hN : 2 ≤ N) (σ₁₁ σ₁₂ Υ : ℝ) {ρLeft ρRight : Fin N → ℝ}
    (hα : ∀ A : Fin N, 0 ≤ rdBoundaryRates ν σ₁₁ σ₁₂ ρLeft A)
    (hβ : ∀ A : Fin N, 0 ≤ rdBoundaryRates ν σ₁₁ σ₁₂ ρRight A)
    (n : StirringConfig (Fin L) N ν) (ξ : ChainDualConfig L N ν) :
    let α := rdBoundaryRates ν σ₁₁ σ₁₂ ρLeft
    let β := rdBoundaryRates ν σ₁₁ σ₁₂ ρRight
    let dLeft : Fin (N - 1) → ℝ := fun a ↦
      (σ₁₁ * ρLeft (speciesIdx a) + σ₁₂ * ∑ b ∈ univ.erase a, ρLeft (speciesIdx b)) /
        ((ν : ℝ) * (σ₁₁ + ((N : ℝ) - 2) * σ₁₂))
    let dRight : Fin (N - 1) → ℝ := fun a ↦
      (σ₁₁ * ρRight (speciesIdx a) + σ₁₂ * ∑ b ∈ univ.erase a, ρRight (speciesIdx b)) /
        ((ν : ℝ) * (σ₁₁ + ((N : ℝ) - 2) * σ₁₂))
    rdGeneratorLinear σ₁₁ σ₁₂ Υ α β (fun m ↦ chainDualityFunc dLeft dRight m ξ) n =
      dualRdGeneratorLinear σ₁₁ σ₁₂ Υ α β (fun η ↦ chainDualityFunc dLeft dRight n η) ξ := by
  intro α β dLeft dRight
  have hdL : dLeft = fun a ↦ reservoirDensity α (speciesIdx a) := funext fun a ↦ by
    dsimp only [dLeft, α]
    rw [reservoirDensity_apply, rdBoundaryRates_speciesIdx, totalReservoirRate_rdBoundaryRates hN]
  have hdR : dRight = fun a ↦ reservoirDensity β (speciesIdx a) := funext fun a ↦ by
    dsimp only [dRight, β]
    rw [reservoirDensity_apply, rdBoundaryRates_speciesIdx, totalReservoirRate_rdBoundaryRates hN]
  rw [hdL, hdR]; exact prop_rd_duality_generator σ₁₁ σ₁₂ Υ hα hβ n ξ

/-- Finite-sector duality matrix restricting `chainDualityFunc` to `ChainDualTotalSector L N ν K`.
-/
noncomputable def rdSectorDualityMatrix {L N ν : ℕ} (α β : Fin N → ℝ) (K : ℕ) :
    Matrix (StirringConfig (Fin L) N ν) (ChainDualTotalSector L N ν K) ℝ :=
  Matrix.of fun n u ↦ chainDualityFunc (fun a ↦ reservoirDensity α (speciesIdx a))
    (fun a ↦ reservoirDensity β (speciesIdx a)) n u.1

@[simp, grind =] theorem rdSectorDualityMatrix_apply {L N ν : ℕ} (α β : Fin N → ℝ) (K : ℕ)
    (n : StirringConfig (Fin L) N ν) (u : ChainDualTotalSector L N ν K) :
    rdSectorDualityMatrix α β K n u = chainDualityFunc (fun a ↦ reservoirDensity α (speciesIdx a))
      (fun a ↦ reservoirDensity β (speciesIdx a)) n u.1 := by rfl

/-- Finite-sector matrix operator duality `ProbabilityTheory.IsDualOperator` between
`rdGeneratorMatrix` and `dualRdSectorMatrix`. -/
theorem isDualOperator_rdGeneratorMatrix_dualRdSectorMatrix {L N ν : ℕ} [NeZero L] [NeZero N]
    (σ₁₁ σ₁₂ Υ : ℝ) {α β : Fin N → ℝ} (hα : ∀ A, 0 ≤ α A) (hβ : ∀ A, 0 ≤ β A) (K : ℕ) :
    IsDualOperator (rdGeneratorMatrix (L := L) (N := N) (ν := ν) σ₁₁ σ₁₂ Υ α β)
      (dualRdSectorMatrix σ₁₁ σ₁₂ Υ α β K) (rdSectorDualityMatrix α β K) := by
  rw [isDualOperator_iff_mulVec_eq]; intro n u
  change (rdGeneratorMatrix σ₁₁ σ₁₂ Υ α β *ᵥ fun m ↦ rdSectorDualityMatrix α β K m u) n =
    (dualRdSectorMatrix σ₁₁ σ₁₂ Υ α β K *ᵥ
      ((fun η ↦ chainDualityFunc (fun a ↦ reservoirDensity α (speciesIdx a))
        (fun a ↦ reservoirDensity β (speciesIdx a)) n η) ∘ Subtype.val)) u
  rw [rdGeneratorMatrix_mulVec_apply, dualRdSectorMatrix_mulVec_apply]
  exact prop_rd_duality_generator σ₁₁ σ₁₂ Υ hα hβ n u.1

/-- Continuous-time Markov semigroup expectation duality `ProbabilityTheory.IsExpectationDual`
between `rdGeneratorMatrix` and `dualRdSectorMatrix`. -/
theorem isExpectationDual_exp_rdGeneratorMatrix_dualRdSector {L N ν : ℕ} [NeZero L] [NeZero N]
    (σ₁₁ σ₁₂ Υ : ℝ) {α β : Fin N → ℝ} (hα : ∀ A, 0 ≤ α A) (hβ : ∀ A, 0 ≤ β A) (K : ℕ) :
    IsExpectationDual
      (fun t : ℝ ↦ NormedSpace.exp (t • rdGeneratorMatrix (L := L) (N := N) (ν := ν)
        σ₁₁ σ₁₂ Υ α β))
      (fun t : ℝ ↦ NormedSpace.exp (t • dualRdSectorMatrix σ₁₁ σ₁₂ Υ α β K))
      (rdSectorDualityMatrix α β K) :=
  isExpectationDual_exp_smul
    (isDualOperator_rdGeneratorMatrix_dualRdSectorMatrix σ₁₁ σ₁₂ Υ hα hβ K)

/-- Concrete joint non-vacuity witness (`L = 2, N = 3, ν = 2, σ₁₁ = 2, σ₁₂ = 1, Υ = 5`)
simultaneously satisfying strict positivity (`0 < α, β`), `0 < Υ - 2νσ₁₂`, `IsMarkovGenerator` for
both primal and dual RD matrices, and Proposition 2 generator and semigroup duality. -/
theorem rd_joint_nonvacuity_witness :
    let ρLeft : Fin 3 → ℝ := ![1, 1 / 2, 1 / 2]
    let ρRight : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1]
    let α := rdBoundaryRates 2 2 1 ρLeft
    let β := rdBoundaryRates 2 2 1 ρRight
    (∀ A, 0 < α A) ∧ (∀ A, 0 < β A) ∧ (0 : ℝ) < 5 - 2 * (2 : ℕ) * 1 ∧
      (rdGeneratorMatrix (L := 2) (N := 3) (ν := 2) 2 1 5 α β).IsMarkovGenerator ∧
      (∀ K : ℕ, (dualRdSectorMatrix (L := 2) (N := 3) (ν := 2) 2 1 5 α β K).IsMarkovGenerator) ∧
      (∀ (n : StirringConfig (Fin 2) 3 2) (ξ : ChainDualConfig 2 3 2),
        rdGeneratorLinear 2 1 5 α β
            (fun m ↦ chainDualityFunc
              (fun a ↦ (2 * ρLeft (speciesIdx a) + 1 * ∑ b ∈ univ.erase a,
                ρLeft (speciesIdx b)) / ((2 : ℝ) * (2 + ((3 : ℝ) - 2) * 1)))
              (fun a ↦ (2 * ρRight (speciesIdx a) + 1 * ∑ b ∈ univ.erase a,
                ρRight (speciesIdx b)) / ((2 : ℝ) * (2 + ((3 : ℝ) - 2) * 1))) m ξ) n =
          dualRdGeneratorLinear 2 1 5 α β
            (fun η ↦ chainDualityFunc
              (fun a ↦ (2 * ρLeft (speciesIdx a) + 1 * ∑ b ∈ univ.erase a,
                ρLeft (speciesIdx b)) / ((2 : ℝ) * (2 + ((3 : ℝ) - 2) * 1)))
              (fun a ↦ (2 * ρRight (speciesIdx a) + 1 * ∑ b ∈ univ.erase a,
                ρRight (speciesIdx b)) / ((2 : ℝ) * (2 + ((3 : ℝ) - 2) * 1))) n η) ξ) ∧
      (∀ K : ℕ, IsExpectationDual
        (fun t : ℝ ↦ NormedSpace.exp
          (t • rdGeneratorMatrix (L := 2) (N := 3) (ν := 2) 2 1 5 α β))
        (fun t : ℝ ↦ NormedSpace.exp (t • dualRdSectorMatrix 2 1 5 α β K))
        (rdSectorDualityMatrix α β K)) := by
  intro ρLeft ρRight α β
  have h11 : (0 : ℝ) ≤ 2 := by norm_num
  have h12 : (0 : ℝ) ≤ 1 := by norm_num
  have hUp : 2 * ((2 : ℕ) : ℝ) * 1 ≤ 5 := by norm_num
  have hLpos : ∀ A : Fin 3, 0 < ρLeft A := fun A ↦ by fin_cases A <;> norm_num [ρLeft]
  have hRpos : ∀ A : Fin 3, 0 < ρRight A := fun A ↦ by fin_cases A <;> norm_num [ρRight]
  have hLsum : ∑ A : Fin 3, ρLeft A = (2 : ℕ) := by norm_num [Fin.sum_univ_three, ρLeft]
  have hRsum : ∑ A : Fin 3, ρRight A = (2 : ℕ) := by norm_num [Fin.sum_univ_three, ρRight]
  have hαpos : ∀ A : Fin 3, 0 < α A :=
    rdBoundaryRates_pos (by omega) (by norm_num) zero_le_one hLpos hLsum
  have hβpos : ∀ A : Fin 3, 0 < β A :=
    rdBoundaryRates_pos (by omega) (by norm_num) zero_le_one hRpos hRsum
  have hα : ∀ A : Fin 3, 0 ≤ α A := fun A ↦ (hαpos A).le
  have hβ : ∀ A : Fin 3, 0 ≤ β A := fun A ↦ (hβpos A).le
  exact ⟨hαpos, hβpos, by norm_num, isMarkovGenerator_rdGeneratorMatrix h11 h12 hUp hα hβ,
    isMarkovGenerator_dualRdSectorMatrix h11 h12 hUp hα hβ,
    fun n ξ ↦ prop_rd_duality_generator_rdBoundaryRates (by omega) 2 1 5 hα hβ n ξ,
    isExpectationDual_exp_rdGeneratorMatrix_dualRdSector 2 1 5 hα hβ⟩

end RdDualProcess

/-! ### 2. Counterexamples for Errata #5 -/
section RdErrata5

/-- Unrepaired pure-mutation Hamiltonian summing over all `Fin N` (`main.tex:2120`). -/
noncomputable def paperPureMutationHamiltonian {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (x : V) : Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  ∑ A : Fin N, ∑ B : Fin N, (graphGlGen x B A - graphGlGen x A A)

/-- Unrepaired full reaction-diffusion Hamiltonian (`main.tex:2112`), using
$(\Upsilon - 2\sigma_{12})$ without the $\nu$ factor, summing `paperPureMutationHamiltonian` over
bonds only, and omitting site $L$. -/
noncomputable def paperRdHamiltonian {L N ν : ℕ} [NeZero L] [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ)
    (α β : Fin N → ℝ) : Matrix (StirringConfig (Fin L) N ν) (StirringConfig (Fin L) N ν) ℝ :=
  siteHamiltonian (fun _ ↦ α) ⟨0, NeZero.pos L⟩ +
    (∑ i : Fin (L - 1), (σ₁₁ • edgeHamiltonian ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
      σ₁₂ • ∑ c : Fin (N - 2),
        stirringMutationEdgeHamiltonian c ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
      (Υ - 2 * σ₁₂) • paperPureMutationHamiltonian ⟨i.1, by omega⟩)) +
    siteHamiltonian (fun _ ↦ β) ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩

private lemma speciesShiftPerm_fin4_0 : speciesShiftPerm 4 (0 : Fin 2) 0 = 1 := by
  have h := speciesShiftPerm_speciesIdx (N := 4) (0 : Fin 2) (0 : Fin 3)
  rwa [show speciesIdx (0 : Fin 3) = (0 : Fin 4) from Fin.ext (val_speciesIdx _),
    show speciesIdx (speciesShiftSpecies (0 : Fin 2) (0 : Fin 3)) = (1 : Fin 4) from
      Fin.ext (by rw [val_speciesIdx, speciesShiftSpecies_val]; decide)] at h

private lemma speciesShiftPerm_fin4_1_0 : speciesShiftPerm 4 (1 : Fin 2) 0 = 2 := by
  have h := speciesShiftPerm_speciesIdx (N := 4) (1 : Fin 2) (0 : Fin 3)
  rwa [show speciesIdx (0 : Fin 3) = (0 : Fin 4) from Fin.ext (val_speciesIdx _),
    show speciesIdx (speciesShiftSpecies (1 : Fin 2) (0 : Fin 3)) = (2 : Fin 4) from
      Fin.ext (by rw [val_speciesIdx, speciesShiftSpecies_val]; decide)] at h

private lemma chainDualityFunc_allHoles_eq_zero_of_bulk_ne {L N ν : ℕ} [NeZero N]
    (ρL ρR : Fin (N - 1) → ℝ) {ξ : ChainDualConfig L N ν}
    (h : ∃ z a, 0 < ξ.bulk z (speciesIdx a)) :
    chainDualityFunc ρL ρR (fun _ ↦ allHolesOccupation N ν) ξ = 0 := by
  rcases h with ⟨z, a, hpos⟩; rw [chainDualityFunc_apply]
  exact mul_eq_zero_of_left (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ z)
    (singleSiteDualityFactor_eq_zero_of_lt (by simpa using hpos)))) _

private lemma exists_bulk_species_of_total_pos {L N ν : ℕ} {ξ : ChainDualConfig L N ν}
    (hl : ξ.left = 0) (hr : ξ.right = 0)
    (htot : 0 < ∑ a : Fin (N - 1), chainDualTotalSpeciesCount ξ a) :
    ∃ z a, 0 < ξ.bulk z (speciesIdx a) := by
  by_contra hnot; push Not at hnot
  have hz : ∀ z a, ξ.bulk z (speciesIdx a) = 0 := fun z a ↦ Nat.eq_zero_of_le_zero (hnot z a)
  simp [chainDualTotalSpeciesCount_apply, hl, hr, hz] at htot

private lemma dualRdGeneratorLinear_single_zero {ν : ℕ} (σ₁₁ σ₁₂ Υ : ℝ)
    (α β : Fin 3 → ℝ) (ρL ρR : Fin 2 → ℝ) (s0 : SiteOccupation 3 ν)
    (hs0 : s0 (speciesIdx (0 : Fin 2)) = 1) (hs1 : s0 (speciesIdx (1 : Fin 2)) = 0) :
    let n : StirringConfig (Fin 2) 3 ν := fun _ ↦ allHolesOccupation 3 ν
    let ξ : ChainDualConfig 2 3 ν := ⟨0, fun x ↦ if x = 0 then s0 else allHolesOccupation 3 ν, 0⟩
    dualRdGeneratorLinear σ₁₁ σ₁₂ Υ α β (fun η ↦ chainDualityFunc ρL ρR n η) ξ =
      totalReservoirRate α * ρL 0 := by
  intro n ξ
  have hbulk0 : ξ.bulk 0 = s0 := by simp [ξ]
  have hbulk1 : ξ.bulk 1 = allHolesOccupation 3 ν := by simp [ξ]
  have htot1 : ∑ a : Fin 2, chainDualTotalSpeciesCount ξ a = 1 := by
    simp only [ξ, chainDualTotalSpeciesCount_apply, Fin.sum_univ_two, Pi.zero_apply, zero_add,
      add_zero, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, allHolesOccupation_apply, hs0, hs1,
      speciesIdx_ne_holeIdx]
  have hzero : ∀ η : ChainDualConfig 2 3 ν, η.left = 0 → η.right = 0 →
      (∑ a : Fin 2, chainDualTotalSpeciesCount η a = 1) → chainDualityFunc ρL ρR n η = 0 :=
    fun η hl hr ht ↦ chainDualityFunc_allHoles_eq_zero_of_bulk_ne ρL ρR
      (exists_bulk_species_of_total_pos hl hr (ht.symm ▸ Nat.one_pos))
  have hξ0 : chainDualityFunc ρL ρR n ξ = 0 := hzero ξ rfl rfl htot1
  have hEdge : dualRdEdgeGeneratorLinear (0 : Fin 2) 1
      (fun η ↦ chainDualityFunc ρL ρR n η) ξ = 0 := by
    rw [dualRdEdgeGeneratorLinear_apply]; refine sum_eq_zero fun A _ ↦ sum_eq_zero fun B _ ↦ ?_
    by_cases hr : (ξ.bulk 0 A : ℝ) * (ξ.bulk 1 B : ℝ) = 0; · rw [hr, zero_mul]
    · have hxA : 0 < ξ.bulk 0 A := Nat.pos_of_ne_zero fun h ↦ hr (by rw [h]; simp)
      have hyB : 0 < ξ.bulk 1 B := Nat.pos_of_ne_zero fun h ↦ hr (by rw [h]; simp)
      rw [hzero _ (by simp [ξ]) (by simp [ξ])
          (by simp_rw [chainDualTotalSpeciesCount_chainDualSwapSites hxA hyB]; exact htot1),
        hξ0, sub_self, mul_zero]
  have hSm : ∀ c : Fin 1, dualRdStirringMutationEdgeGeneratorLinear c (0 : Fin 2) 1
      (fun η ↦ chainDualityFunc ρL ρR n η) ξ = 0 := fun c ↦ by
    rw [dualRdStirringMutationEdgeGeneratorLinear_apply]
    refine sum_eq_zero fun A _ ↦ sum_eq_zero fun B _ ↦ ?_
    by_cases hr : (ξ.bulk 0 A : ℝ) * (ξ.bulk 1 B : ℝ) = 0; · rw [hr, zero_mul]
    · have hxA : 0 < ξ.bulk 0 A := Nat.pos_of_ne_zero fun h ↦ hr (by rw [h]; simp)
      have hyB : 0 < ξ.bulk 1 B := Nat.pos_of_ne_zero fun h ↦ hr (by rw [h]; simp)
      rw [hzero _ rfl rfl
          ((sum_chainDualTotalSpeciesCount_chainDualStirringMutateSites c hxA hyB).trans htot1),
        hξ0, sub_self, mul_zero]
  have hPm : ∀ x : Fin 2, dualRdPureMutationSiteGeneratorLinear x
      (fun η ↦ chainDualityFunc ρL ρR n η) ξ = 0 := fun x ↦ by
    rw [dualRdPureMutationSiteGeneratorLinear_apply]
    refine sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ ?_
    rw [hzero _ rfl rfl
      ((sum_chainDualTotalSpeciesCount_chainDualPureMutateSite ξ x a b).trans htot1),
      hξ0, sub_self, mul_zero]
  have hLeft : dualRdLeftGeneratorLinear α (fun η ↦ chainDualityFunc ρL ρR n η) ξ =
      totalReservoirRate α * ρL 0 := by
    rw [dualRdLeftGeneratorLinear_apply, Fin.sum_univ_two, hξ0]
    have ha0 : 0 < ξ.bulk 0 (speciesIdx (0 : Fin 2)) := by simp [hbulk0, hs0]
    have hD : chainDualityFunc ρL ρR n (chainDualAbsorbLeft ξ 0) = ρL 0 := by
      rw [chainDualAbsorbLeft_of_pos ha0, chainDualityFunc_apply,
        Fin.prod_univ_two, Fin.prod_univ_two]
      have hb0 : replaceSite ξ.bulk 0 (holeIdx 3) (speciesIdx 0) 0 = allHolesOccupation 3 ν := by
        rw [replaceSite_same, siteOccupation_eq_allHolesOccupation_iff]; intro b
        rw [siteTransfer_apply_of_pos ha0, hbulk0]; fin_cases b
        · simp [hs0]
        · simp [hs1, speciesIdx_injective.eq_iff, speciesIdx_ne_holeIdx]
      have hb1 : replaceSite ξ.bulk 0 (holeIdx 3) (speciesIdx 0) 1 = allHolesOccupation 3 ν := by
        rw [replaceSite_of_ne _ (by decide : (1 : Fin 2) ≠ 0), hbulk1]
      dsimp only; rw [hb0, hb1]; simp [ξ, singleSiteDualityFactor_allHolesOccupation]
    rw [show ξ.bulk 0 (speciesIdx (1 : Fin 2)) = 0 by simp [hbulk0, hs1],
      show (ξ.bulk 0 (speciesIdx (0 : Fin 2)) : ℝ) = 1 by simp [hbulk0, hs0], hD]; ring
  have hRight : dualRdRightGeneratorLinear β (fun η ↦ chainDualityFunc ρL ρR n η) ξ = 0 := by
    rw [dualRdRightGeneratorLinear_apply, Fin.sum_univ_two,
      show (⟨2 - 1, Nat.sub_lt (NeZero.pos 2) Nat.one_pos⟩ : Fin 2) = 1 from rfl, hbulk1]
    simp [allHolesOccupation_apply, speciesIdx_ne_holeIdx]
  rw [dualRdGeneratorLinear_apply, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_two]
  change _ + (σ₁₁ * dualRdEdgeGeneratorLinear (0 : Fin 2) 1 _ ξ +
    σ₁₂ * dualRdStirringMutationEdgeGeneratorLinear 0 (0 : Fin 2) 1 _ ξ) +
    (Υ - 2 * (ν : ℝ) * σ₁₂) * (dualRdPureMutationSiteGeneratorLinear 0 _ ξ +
      dualRdPureMutationSiteGeneratorLinear 1 _ ξ) + _ = _
  rw [hLeft, hEdge, hSm 0, hPm 0, hPm 1, hRight]; ring

/-- Errata #5a: Proposition 2 fails both at $\nu = 2$ and at $\nu = 1$ under strictly positive
Markovian parameters ($\sigma_{11}, \sigma_{12} > 0$, $2\nu\sigma_{12} < \Upsilon$,
$0 < \alpha, \beta$) if extra-site weights in `chainDualityFunc` use `ρLeft` directly instead of
`reservoirDensity (rdBoundaryRates ...)`. -/
theorem not_prop_rd_duality_using_rhoLeft :
    (∃ (ρLeft ρRight : Fin 3 → ℝ) (n : StirringConfig (Fin 2) 3 2)
        (ξ : ChainDualConfig 2 3 2),
      (∀ A, 0 < ρLeft A) ∧ (∀ A, 0 < ρRight A) ∧
        (∑ A : Fin 3, ρLeft A = 2) ∧ (∑ A : Fin 3, ρRight A = 2) ∧
        (∀ A, 0 < rdBoundaryRates 2 2 1 ρLeft A) ∧
        (∀ A, 0 < rdBoundaryRates 2 2 1 ρRight A) ∧
        rdGeneratorLinear 2 1 5 (rdBoundaryRates 2 2 1 ρLeft) (rdBoundaryRates 2 2 1 ρRight)
            (fun m ↦ chainDualityFunc (fun a ↦ ρLeft (speciesIdx a))
              (fun a ↦ ρRight (speciesIdx a)) m ξ) n ≠
          dualRdGeneratorLinear 2 1 5 (rdBoundaryRates 2 2 1 ρLeft) (rdBoundaryRates 2 2 1 ρRight)
            (fun η ↦ chainDualityFunc (fun a ↦ ρLeft (speciesIdx a))
              (fun a ↦ ρRight (speciesIdx a)) n η) ξ) ∧
    (∃ (ρLeft ρRight : Fin 3 → ℝ) (n : StirringConfig (Fin 2) 3 1)
        (ξ : ChainDualConfig 2 3 1),
      (∀ A, 0 < ρLeft A) ∧ (∀ A, 0 < ρRight A) ∧
        (∑ A : Fin 3, ρLeft A = 1) ∧ (∑ A : Fin 3, ρRight A = 1) ∧
        (∀ A, 0 < rdBoundaryRates 1 2 1 ρLeft A) ∧
        (∀ A, 0 < rdBoundaryRates 1 2 1 ρRight A) ∧
        rdGeneratorLinear 2 1 3 (rdBoundaryRates 1 2 1 ρLeft) (rdBoundaryRates 1 2 1 ρRight)
            (fun m ↦ chainDualityFunc (fun a ↦ ρLeft (speciesIdx a))
              (fun a ↦ ρRight (speciesIdx a)) m ξ) n ≠
          dualRdGeneratorLinear 2 1 3 (rdBoundaryRates 1 2 1 ρLeft) (rdBoundaryRates 1 2 1 ρRight)
            (fun η ↦ chainDualityFunc (fun a ↦ ρLeft (speciesIdx a))
              (fun a ↦ ρRight (speciesIdx a)) n η) ξ) := by
  have h0 : (speciesIdx (0 : Fin 2) : Fin 3) = 0 := Fin.ext (val_speciesIdx _)
  have h1 : (speciesIdx (1 : Fin 2) : Fin 3) = 1 := Fin.ext (val_speciesIdx _)
  have h2 : holeIdx 3 = (2 : Fin 3) := Fin.ext (val_holeIdx _)
  constructor
  · let ρL : Fin 3 → ℝ := ![1, 1 / 2, 1 / 2]
    let ρR : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1]
    let n : StirringConfig (Fin 2) 3 2 := fun _ ↦ allHolesOccupation 3 2
    let s0 : SiteOccupation 3 2 := ⟨![1, 0, 1], by decide⟩
    let ξ : ChainDualConfig 2 3 2 := ⟨0, fun x ↦ if x = 0 then s0 else allHolesOccupation 3 2, 0⟩
    have hL : ∀ A, 0 < ρL A := fun A ↦ by fin_cases A <;> norm_num [ρL]
    have hR : ∀ A, 0 < ρR A := fun A ↦ by fin_cases A <;> norm_num [ρR]
    have hsL : ∑ A : Fin 3, ρL A = (2 : ℕ) := by norm_num [Fin.sum_univ_three, ρL]
    have hsR : ∑ A : Fin 3, ρR A = (2 : ℕ) := by norm_num [Fin.sum_univ_three, ρR]
    refine ⟨ρL, ρR, n, ξ, hL, hR, by simpa using hsL, by simpa using hsR,
      rdBoundaryRates_pos (by omega) (by norm_num) zero_le_one hL hsL,
      rdBoundaryRates_pos (by omega) (by norm_num) zero_le_one hR hsR, ?_⟩
    have hf : (fun m ↦ chainDualityFunc (fun a ↦ ρL (speciesIdx a))
          (fun a ↦ ρR (speciesIdx a)) m ξ) =
        (1 / 2 : ℝ) • rdSiteOccupObs ⟨0, by decide⟩ (0 : Fin 2) := funext fun m ↦ by
      rw [chainDualityFunc_apply, Pi.smul_apply, smul_eq_mul, rdSiteOccupObs_apply]
      simp only [ξ, Pi.zero_apply, pow_zero, prod_const_one, one_mul, mul_one, Fin.prod_univ_two,
        ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, singleSiteDualityFactor_allHolesOccupation]
      rw [singleSiteDualityFactor_apply, Fin.sum_univ_two, Fin.prod_univ_two]; simp [s0, h0, h1]
    rw [hf, map_smul, Pi.smul_apply, smul_eq_mul, rdGeneratorLinear_rdSiteOccupObs_left
        (L := 2) (N := 3) (ν := 2) (by omega) (by omega) 2 1 5 ρL ρR 0 n,
      dualRdGeneratorLinear_single_zero 2 1 5 _ _ _ _ s0 (by decide) (by decide),
      totalReservoirRate_rdBoundaryRates (by omega)]
    simp_rw [show (univ.erase (0 : Fin 2)) = {1} by decide, sum_singleton]
    simp only [n, allHolesOccupation_apply, h0, h1, h2, ρL]; norm_num
  · let ρL : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let ρR : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
    let n : StirringConfig (Fin 2) 3 1 := fun _ ↦ allHolesOccupation 3 1
    let s0 : SiteOccupation 3 1 := ⟨![1, 0, 0], by decide⟩
    let ξ : ChainDualConfig 2 3 1 := ⟨0, fun x ↦ if x = 0 then s0 else allHolesOccupation 3 1, 0⟩
    have hL : ∀ A, 0 < ρL A := fun A ↦ by fin_cases A <;> norm_num [ρL]
    have hR : ∀ A, 0 < ρR A := fun A ↦ by fin_cases A <;> norm_num [ρR]
    have hsL : ∑ A : Fin 3, ρL A = (1 : ℕ) := by norm_num [Fin.sum_univ_three, ρL]
    have hsR : ∑ A : Fin 3, ρR A = (1 : ℕ) := by norm_num [Fin.sum_univ_three, ρR]
    refine ⟨ρL, ρR, n, ξ, hL, hR, by simpa using hsL, by simpa using hsR,
      rdBoundaryRates_pos (by omega) (by norm_num) zero_le_one hL hsL,
      rdBoundaryRates_pos (by omega) (by norm_num) zero_le_one hR hsR, ?_⟩
    have hf : (fun m ↦ chainDualityFunc (fun a ↦ ρL (speciesIdx a))
          (fun a ↦ ρR (speciesIdx a)) m ξ) = rdSiteOccupObs ⟨0, by decide⟩ (0 : Fin 2) :=
      funext fun m ↦ by
        rw [chainDualityFunc_apply, rdSiteOccupObs_apply]
        simp only [ξ, Pi.zero_apply, pow_zero, prod_const_one, one_mul, mul_one, Fin.prod_univ_two,
          ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, singleSiteDualityFactor_allHolesOccupation]
        rw [singleSiteDualityFactor_apply, Fin.sum_univ_two, Fin.prod_univ_two]; simp [s0, h0, h1]
    rw [hf, rdGeneratorLinear_rdSiteOccupObs_left (L := 2) (N := 3) (ν := 1)
        (by omega) (by omega) 2 1 3 ρL ρR 0 n,
      dualRdGeneratorLinear_single_zero 2 1 3 _ _ _ _ s0 (by decide) (by decide),
      totalReservoirRate_rdBoundaryRates (by omega)]
    simp_rw [show (univ.erase (0 : Fin 2)) = {1} by decide, sum_singleton]
    simp only [n, allHolesOccupation_apply, h0, h1, h2, ρL]; norm_num

/-- Errata #5b: summing pure mutation over all `Fin N` (`main.tex:2120`) in the $L = 2, N = 3,
\nu = 1$ regime fails both the transpose identity with `(pureMutationSiteGeneratorMatrix x)ᵀ` and
commutation with `exp(E^x)`. -/
theorem not_paperPureMutationHamiltonian_eq_transpose_or_comm :
    (paperPureMutationHamiltonian (V := Fin 2) (N := 3) (ν := 1) 0 ≠
        (pureMutationSiteGeneratorMatrix 0)ᵀ) ∧
      (paperPureMutationHamiltonian (V := Fin 2) (N := 3) (ν := 1) 0 *
          siteLiftMatrix 0 (NormedSpace.exp siteRaisingSum) ≠
        siteLiftMatrix 0 (NormedSpace.exp siteRaisingSum) *
          paperPureMutationHamiltonian 0) := by
  have h0 : (speciesIdx (0 : Fin 2) : Fin 3) = 0 := Fin.ext (val_speciesIdx _)
  have h1 : (speciesIdx (1 : Fin 2) : Fin 3) = 1 := Fin.ext (val_speciesIdx _)
  have h2 : holeIdx 3 = (2 : Fin 3) := Fin.ext (val_holeIdx _)
  let sH : SiteOccupation 3 1 := ⟨![0, 0, 1], by decide⟩
  let sP0 : SiteOccupation 3 1 := ⟨![1, 0, 0], by decide⟩
  let sP1 : SiteOccupation 3 1 := ⟨![0, 1, 0], by decide⟩
  let nH : StirringConfig (Fin 2) 3 1 := fun _ ↦ sH
  let nP0 : StirringConfig (Fin 2) 3 1 := fun x ↦ if x = 0 then sP0 else sH
  let nP1 : StirringConfig (Fin 2) 3 1 := fun x ↦ if x = 0 then sP1 else sH
  have hne0H : nP0 ≠ nH := fun h ↦ by
    have := congrArg (fun cfg : StirringConfig (Fin 2) 3 1 ↦ cfg 0 0) h
    dsimp [nP0, nH, sP0, sH] at this; omega
  have hne1H : nP1 ≠ nH := fun h ↦ by
    have := congrArg (fun cfg : StirringConfig (Fin 2) 3 1 ↦ cfg 0 1) h
    dsimp [nP1, nH, sP1, sH] at this; omega
  have hne01 : nP0 ≠ nP1 := fun h ↦ by
    have := congrArg (fun cfg : StirringConfig (Fin 2) 3 1 ↦ cfg 0 0) h
    dsimp [nP0, nP1, sP0, sP1] at this; omega
  have hrep0 : replaceSite nH 0 0 2 = nP0 := by
    ext z C; fin_cases z <;> fin_cases C <;>
      simp [nP0, nH, sP0, sH, replaceSite_same, replaceSite_of_ne,
        siteTransfer_apply_of_pos (by decide : 0 < nH 0 2)]
  have hrep1 : replaceSite nH 0 1 2 = nP1 := by
    ext z C; fin_cases z <;> fin_cases C <;>
      simp [nP1, nH, sP1, sH, replaceSite_same, replaceSite_of_ne,
        siteTransfer_apply_of_pos (by decide : 0 < nH 0 2)]
  have hglP : ∀ A B : Fin 3, graphGlGen (V := Fin 2) (N := 3) (ν := 1) 0 B A nP0 nH =
      if A = 2 ∧ B = 0 then 1 else 0 := fun A B ↦ by
    rw [graphGlGen_apply]
    by_cases hA : A = 2
    · subst hA; fin_cases B <;> dsimp
      · simp [hrep0, nH, sH]
      · simp [hrep1, hne01]
      · simp [replaceSite_self_label, hne0H]
    · have h0A : (nH 0 A : ℝ) = 0 := by fin_cases A <;> simp_all [nH, sH]
      simp [hA, h0A]
  constructor
  · intro heq
    have hval := congrArg (fun M : Matrix (StirringConfig (Fin 2) 3 1) _ ℝ ↦ M nP0 nH) heq
    have hpm : (pureMutationSiteGeneratorMatrix (V := Fin 2) (N := 3) (ν := 1) 0)ᵀ nP0 nH = 0 := by
      have hm := pureMutationSiteGeneratorMatrix_mulVec_apply (V := Fin 2) (N := 3) (ν := 1) 0
        (Pi.single nP0 (1 : ℝ)) nH
      have hlhs : (pureMutationSiteGeneratorMatrix (V := Fin 2) (N := 3) (ν := 1) 0 *ᵥ
          Pi.single nP0 (1 : ℝ)) nH =
          (pureMutationSiteGeneratorMatrix (V := Fin 2) (N := 3) (ν := 1) 0)ᵀ nP0 nH := by
        simp [mulVec, dotProduct, Pi.single_apply, transpose_apply]
      rw [← hlhs, hm, pureMutationSiteGeneratorLinear_apply]
      refine sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ ?_
      have h0a : nH 0 (speciesIdx a) = 0 := by
        fin_cases a <;> simp [nH, sH, h0, h1]
      simp [h0a]
    rw [hpm, paperPureMutationHamiltonian, Matrix.sum_apply] at hval
    simp only [Matrix.sum_apply, Matrix.sub_apply, hglP, Fin.sum_univ_three] at hval
    norm_num at hval
  · have hsq : (siteRaisingSum (N := 3) (ν := 1)) ^ 2 = 0 := by
      have hzero : ∀ i j : Fin 2, ∀ a c b : SiteOccupation 3 1,
          siteGlGen (speciesIdx i) (holeIdx 3) a c *
            siteGlGen (speciesIdx j) (holeIdx 3) c b = 0 := fun i j a c b ↦ by
        simp only [siteGlGen_apply]
        by_cases hb : 0 < b (holeIdx 3)
        · by_cases hcb : c = siteTransfer b (speciesIdx j) (holeIdx 3)
          · subst hcb
            have h2c : (siteTransfer b (speciesIdx j) (holeIdx 3)) (holeIdx 3) = 0 := by
              rw [siteTransfer_apply_of_pos hb]
              have hne' : holeIdx 3 ≠ speciesIdx j := holeIdx_ne_speciesIdx (N := 3) j
              have hle : b (holeIdx 3) ≤ 1 := siteOccupation_le b (holeIdx 3)
              simp only [hne', ↓reduceIte, add_zero]
              omega
            simp [h2c]
          · simp [hcb]
        · simp [Nat.eq_zero_of_not_pos hb]
      rw [sq, siteRaisingSum_def, Fin.sum_univ_two]
      ext a b; rw [Matrix.mul_apply]; refine sum_eq_zero fun c _ ↦ ?_
      simp only [Matrix.add_apply, add_mul, mul_add, hzero, add_zero]
    have hexp : siteLiftMatrix (V := Fin 2) 0
        (NormedSpace.exp (siteRaisingSum (N := 3) (ν := 1))) =
        1 + (graphGlGen 0 0 2 + graphGlGen 0 1 2) := by
      have hpow : ∀ k ∉ range 2, ((k.factorial : ℝ)⁻¹) •
          (siteRaisingSum (N := 3) (ν := 1)) ^ k = 0 := fun k hk ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp (mem_range.not.mp hk))
        rw [pow_add, hsq, mul_zero, smul_zero]
      have hE : NormedSpace.exp (siteRaisingSum (N := 3) (ν := 1)) = 1 + siteRaisingSum := by
        open scoped Matrix.Norms.Operator in
        rw [congrFun (NormedSpace.exp_eq_tsum ℝ) _, tsum_eq_sum hpow, Finset.sum_range_succ,
          Finset.sum_range_one]; simp
      rw [hE, map_add, map_one, siteRaisingSum_def, Fin.sum_univ_two, h0, h1, h2,
        map_add, siteLiftMatrix_siteGlGen, siteLiftMatrix_siteGlGen]
    rw [hexp]; intro hcomm
    have hval := congrArg (fun M : Matrix (StirringConfig (Fin 2) 3 1) _ ℝ ↦ M nH nH) hcomm
    simp only [mul_add, add_mul, mul_one, one_mul, Matrix.add_apply] at hval
    let R : Matrix (StirringConfig (Fin 2) 3 1) (StirringConfig (Fin 2) 3 1) ℝ :=
      graphGlGen 0 0 2 + graphGlGen 0 1 2
    have hPR : ∀ m : StirringConfig (Fin 2) 3 1, R m nH =
        if m = nP0 ∨ m = nP1 then 1 else 0 := fun m ↦ by
      dsimp only [R]; rw [Matrix.add_apply, graphGlGen_apply, graphGlGen_apply, hrep0, hrep1]
      have h2' : (nH 0 2 : ℝ) = 1 := by simp [nH, sH]
      rw [h2']; by_cases hm0 : m = nP0
      · subst hm0; simp [hne01]
      · by_cases hm1 : m = nP1
        · subst hm1; simp [Ne.symm hne01]
        · simp [hm0, hm1]
    have hRP : ∀ m : StirringConfig (Fin 2) 3 1, R nH m = 0 := fun m ↦ by
      dsimp only [R]; rw [Matrix.add_apply, graphGlGen_apply, graphGlGen_apply]
      have hne0 : nH ≠ replaceSite m 0 0 2 := fun h ↦ by
        by_cases hm2 : 0 < m 0 2
        · have hv := congrArg (fun cfg : StirringConfig (Fin 2) 3 1 ↦ cfg 0 0) h
          rw [replaceSite_same, siteTransfer_apply_of_pos hm2] at hv; simp [nH, sH] at hv
        · have hv := congrArg (fun cfg : StirringConfig (Fin 2) 3 1 ↦ cfg 0 2) h
          rw [replaceSite_same, siteTransfer_of_eq_zero (Nat.eq_zero_of_not_pos hm2)] at hv
          simp [nH, sH] at hv; omega
      have hne1 : nH ≠ replaceSite m 0 1 2 := fun h ↦ by
        by_cases hm2 : 0 < m 0 2
        · have hv := congrArg (fun cfg : StirringConfig (Fin 2) 3 1 ↦ cfg 0 1) h
          rw [replaceSite_same, siteTransfer_apply_of_pos hm2] at hv; simp [nH, sH] at hv
        · have hv := congrArg (fun cfg : StirringConfig (Fin 2) 3 1 ↦ cfg 0 2) h
          rw [replaceSite_same, siteTransfer_of_eq_zero (Nat.eq_zero_of_not_pos hm2)] at hv
          simp [nH, sH] at hv; omega
      simp [hne0, hne1]
    have hLHS : (paperPureMutationHamiltonian (V := Fin 2) (N := 3) (ν := 1) 0 * R) nH nH =
        paperPureMutationHamiltonian (V := Fin 2) (N := 3) (ν := 1) 0 nH nP0 +
          paperPureMutationHamiltonian (V := Fin 2) (N := 3) (ν := 1) 0 nH nP1 := by
      rw [Matrix.mul_apply]; simp_rw [hPR, mul_ite, mul_one, mul_zero]
      have hsplit : ∀ m : StirringConfig (Fin 2) 3 1,
          (if m = nP0 ∨ m = nP1 then paperPureMutationHamiltonian (V := Fin 2) (N := 3)
            (ν := 1) 0 nH m else 0) =
          (if m = nP0 then paperPureMutationHamiltonian (V := Fin 2) (N := 3) (ν := 1) 0 nH m
            else 0) +
          (if m = nP1 then paperPureMutationHamiltonian (V := Fin 2) (N := 3) (ν := 1) 0 nH m
            else 0) := fun m ↦ by
        by_cases hm0 : m = nP0 <;> by_cases hm1 : m = nP1 <;> simp [hm0, hm1, hne01, hne01.symm]
      simp_rw [hsplit, sum_add_distrib]; simp
    have hRHS : (R * paperPureMutationHamiltonian (V := Fin 2) (N := 3) (ν := 1) 0) nH nH = 0 := by
      rw [Matrix.mul_apply]; refine sum_eq_zero fun m _ ↦ ?_; rw [hRP m, zero_mul]
    have hH0 : paperPureMutationHamiltonian (V := Fin 2) (N := 3) (ν := 1) 0 nH nP0 = 1 := by
      have hre : replaceSite nP0 0 2 0 = nH := by
        ext z C; by_cases hz : z = 0
        · subst hz; rw [replaceSite_same, siteTransfer_apply_of_pos (by decide : 0 < nP0 0 0)]
          fin_cases C <;> simp [nP0, nH, sP0, sH]
        · rw [replaceSite_of_ne _ hz]; simp [nP0, nH, hz]
      rw [paperPureMutationHamiltonian, Matrix.sum_apply]
      simp only [Matrix.sum_apply, Matrix.sub_apply, Fin.sum_univ_three, graphGlGen_apply,
        replaceSite_self_label, hne0H.symm, ↓reduceIte, sub_zero]
      have h00 : (nP0 0 0 : ℝ) = 1 := by simp [nP0, sP0]
      have h01 : (nP0 0 1 : ℝ) = 0 := by simp [nP0, sP0]
      have h02 : (nP0 0 2 : ℝ) = 0 := by simp [nP0, sP0]
      have hn1 : nH ≠ replaceSite nP0 0 1 0 := fun h ↦ by
        have hv := congrArg (fun cfg : StirringConfig (Fin 2) 3 1 ↦ cfg 0 1) h
        rw [replaceSite_same, siteTransfer_apply_of_pos (by decide : 0 < nP0 0 0)] at hv
        simp [nH, sH] at hv
      simp [h00, h01, h02, hre, hn1]
    have hH1 : paperPureMutationHamiltonian (V := Fin 2) (N := 3) (ν := 1) 0 nH nP1 = 1 := by
      have hre : replaceSite nP1 0 2 1 = nH := by
        ext z C; by_cases hz : z = 0
        · subst hz; rw [replaceSite_same, siteTransfer_apply_of_pos (by decide : 0 < nP1 0 1)]
          fin_cases C <;> simp [nP1, nH, sP1, sH]
        · rw [replaceSite_of_ne _ hz]; simp [nP1, nH, hz]
      rw [paperPureMutationHamiltonian, Matrix.sum_apply]
      simp only [Matrix.sum_apply, Matrix.sub_apply, Fin.sum_univ_three, graphGlGen_apply,
        replaceSite_self_label, hne1H.symm, ↓reduceIte, sub_zero]
      have h10 : (nP1 0 0 : ℝ) = 0 := by simp [nP1, sP1]
      have h11 : (nP1 0 1 : ℝ) = 1 := by simp [nP1, sP1]
      have h12 : (nP1 0 2 : ℝ) = 0 := by simp [nP1, sP1]
      have hn0 : nH ≠ replaceSite nP1 0 0 1 := fun h ↦ by
        have hv := congrArg (fun cfg : StirringConfig (Fin 2) 3 1 ↦ cfg 0 0) h
        rw [replaceSite_same, siteTransfer_apply_of_pos (by decide : 0 < nP1 0 1)] at hv
        simp [nH, sH] at hv
      simp [h10, h11, h12, hre, hn0]
    dsimp only [R] at hLHS hRHS
    rw [Matrix.mul_add, Matrix.add_apply] at hLHS
    rw [Matrix.add_mul, Matrix.add_apply] at hRHS
    rw [hLHS, hRHS, hH0, hH1] at hval; linarith

/-- Errata #5b (full Hamiltonian, `main.tex:2112`): at strictly positive Markovian parameters
($L = 2, N = 3, \nu = 2, \sigma_{11} = 2, \sigma_{12} = 1, \Upsilon = 5$, $0 < \alpha, \beta$),
`paperRdHamiltonian` differs from `(rdGeneratorMatrix 2 1 5 α β)ᵀ`. -/
theorem not_paperRdHamiltonian_eq_transpose :
    let ρLeft : Fin 3 → ℝ := ![1, 1 / 2, 1 / 2]
    let ρRight : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1]
    let α := rdBoundaryRates 2 2 1 ρLeft
    let β := rdBoundaryRates 2 2 1 ρRight
    (∀ A, 0 < α A) ∧ (∀ A, 0 < β A) ∧ (0 : ℝ) < 5 - 2 * (2 : ℕ) * 1 ∧
      paperRdHamiltonian (L := 2) (N := 3) (ν := 2) 2 1 5 α β ≠
        (rdGeneratorMatrix (L := 2) (N := 3) (ν := 2) 2 1 5 α β)ᵀ := by
  intro ρLeft ρRight α β
  have h0 : (speciesIdx (0 : Fin 2) : Fin 3) = 0 := Fin.ext (val_speciesIdx _)
  have h1 : (speciesIdx (1 : Fin 2) : Fin 3) = 1 := Fin.ext (val_speciesIdx _)
  have hLpos : ∀ A : Fin 3, 0 < ρLeft A := fun A ↦ by fin_cases A <;> norm_num [ρLeft]
  have hRpos : ∀ A : Fin 3, 0 < ρRight A := fun A ↦ by fin_cases A <;> norm_num [ρRight]
  have hLsum : ∑ A : Fin 3, ρLeft A = (2 : ℕ) := by norm_num [Fin.sum_univ_three, ρLeft]
  have hRsum : ∑ A : Fin 3, ρRight A = (2 : ℕ) := by norm_num [Fin.sum_univ_three, ρRight]
  refine ⟨rdBoundaryRates_pos (by omega) (by norm_num) zero_le_one hLpos hLsum,
    rdBoundaryRates_pos (by omega) (by norm_num) zero_le_one hRpos hRsum, by norm_num, ?_⟩
  let sA : SiteOccupation 3 2 := ⟨![2, 0, 0], by decide⟩
  let sB : SiteOccupation 3 2 := ⟨![1, 1, 0], by decide⟩
  let n : StirringConfig (Fin 2) 3 2 := fun _ ↦ sA
  let m : StirringConfig (Fin 2) 3 2 := fun x ↦ if x = 0 then sA else sB
  have hne : n ≠ m := fun h ↦ by
    have h1' := congrArg (fun cfg : StirringConfig (Fin 2) 3 2 ↦ cfg 1 0) h
    dsimp [n, m, sA, sB] at h1'; omega
  have hsite1 : ∀ cfg : StirringConfig (Fin 2) 3 2, ∀ A B : Fin 3,
      replaceSite n 0 A B = cfg → cfg = m → False := fun cfg A B h1' h2' ↦ by
    have h10 := congrArg (fun c : StirringConfig (Fin 2) 3 2 ↦ c 1 0) (h1'.trans h2')
    rw [replaceSite_of_ne n (by decide : (1 : Fin 2) ≠ 0)] at h10
    dsimp [n, m, sA, sB] at h10; omega
  have hed : edgeGeneratorMatrix (V := Fin 2) (N := 3) (ν := 2) 0 1 n m = 0 := by
    have hm := edgeGeneratorMatrix_mulVec_apply (V := Fin 2) (N := 3) (ν := 2) 0 1
      (Pi.single m (1 : ℝ)) n
    have hlhs : (edgeGeneratorMatrix (V := Fin 2) (N := 3) (ν := 2) 0 1 *ᵥ
        Pi.single m (1 : ℝ)) n =
        edgeGeneratorMatrix (V := Fin 2) (N := 3) (ν := 2) 0 1 n m := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [hlhs, edgeGeneratorLinear_apply] at hm; rw [hm]
    refine sum_eq_zero fun A _ ↦ sum_eq_zero fun B _ ↦ ?_
    by_cases hAB : A = 0 ∧ B = 0
    · rcases hAB with ⟨rfl, rfl⟩
      have hne0 : swapSites n (0 : Fin 2) 1 0 0 = n := by
        ext z C; by_cases hz0 : z = 0
        · subst hz0; rw [swapSites_left n (by decide), siteTransfer_self]
        · by_cases hz1 : z = 1
          · subst hz1; rw [swapSites_right n (by decide), siteTransfer_self]
          · rw [swapSites_other n hz0 hz1]
      simp [hne]
    · have hz : (n 0 A : ℝ) * (n 1 B : ℝ) = 0 := by fin_cases A <;> fin_cases B <;> simp_all [n, sA]
      rw [hz, zero_mul]
  have hsm : stirringMutationEdgeGeneratorMatrix (V := Fin 2) (N := 3) (ν := 2) 0 0 1 n m = 0 := by
    have hm := stirringMutationEdgeGeneratorMatrix_mulVec_apply (V := Fin 2) (N := 3) (ν := 2)
      0 0 1 (Pi.single m (1 : ℝ)) n
    have hlhs : (stirringMutationEdgeGeneratorMatrix (V := Fin 2) (N := 3) (ν := 2) 0 0 1 *ᵥ
        Pi.single m (1 : ℝ)) n =
        stirringMutationEdgeGeneratorMatrix (V := Fin 2) (N := 3) (ν := 2) 0 0 1 n m := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [hlhs, stirringMutationEdgeGeneratorLinear_apply] at hm; rw [hm]
    refine sum_eq_zero fun A _ ↦ sum_eq_zero fun B _ ↦ ?_
    by_cases hAB : A = 0 ∧ B = 0
    · rcases hAB with ⟨rfl, rfl⟩
      have h0' : 0 < n 0 0 := by decide
      have h1' : 0 < n 1 0 := by decide
      have hne1 : stirringMutateSites n 0 1 0 0 0 ≠ m := fun h ↦ by
        have h00 := congrArg (fun cfg : StirringConfig (Fin 2) 3 2 ↦ cfg 0 0) h
        rw [stirringMutateSites_left n (by decide) 0 h0' h1', siteTransfer_apply_of_pos h0'] at h00
        dsimp [n, m, sA] at h00
        have hs : speciesShiftPerm 3 (0 : Fin 1) 0 = 1 := by
          have hs' := speciesShiftPerm_speciesIdx (N := 3) (0 : Fin 1) (0 : Fin 2)
          rw [show speciesIdx (0 : Fin 2) = (0 : Fin 3) from Fin.ext (val_speciesIdx _),
            show speciesIdx (speciesShiftSpecies (0 : Fin 1) (0 : Fin 2)) = (1 : Fin 3) from
              Fin.ext (by rw [val_speciesIdx, speciesShiftSpecies_val]; decide)] at hs'
          exact hs'
        rw [hs] at h00; simp at h00
      simp [hne, hne1]
    · have hz : (n 0 A : ℝ) * (n 1 B : ℝ) = 0 := by fin_cases A <;> fin_cases B <;> simp_all [n, sA]
      rw [hz, zero_mul]
  have hsite1' : ∀ A B : Fin 3, replaceSite n 0 A B ≠ m := fun A B h ↦ hsite1 m A B h rfl
  have hs0 : siteGeneratorLinear (V := Fin 2) (N := 3) (ν := 2) (fun _ ↦ α) 0
      (Pi.single m (1 : ℝ)) n = 0 := by
    rw [siteGeneratorLinear_apply]
    refine sum_eq_zero fun A _ ↦ sum_eq_zero fun B _ ↦ ?_
    simp [Ne.symm hne, hsite1' A B]
  have hs0M : siteGeneratorMatrix (V := Fin 2) (N := 3) (ν := 2) (fun _ ↦ α) 0 n m = 0 := by
    have hlhs : (siteGeneratorMatrix (V := Fin 2) (N := 3) (ν := 2) (fun _ ↦ α) 0 *ᵥ
        Pi.single m (1 : ℝ)) n =
        siteGeneratorMatrix (V := Fin 2) (N := 3) (ν := 2) (fun _ ↦ α) 0 n m := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [← hlhs, siteGeneratorMatrix_mulVec_apply, hs0]
  have hpm0P : paperPureMutationHamiltonian (V := Fin 2) (N := 3) (ν := 2) 0 m n = 0 := by
    rw [paperPureMutationHamiltonian]; simp only [Matrix.sum_apply]
    refine sum_eq_zero fun A _ ↦ sum_eq_zero fun B _ ↦ ?_
    simp [Matrix.sub_apply, graphGlGen_apply, hne.symm, (hsite1' B A).symm]
  have hpm0 : pureMutationSiteGeneratorLinear (V := Fin 2) (N := 3) (ν := 2) 0
      (Pi.single m (1 : ℝ)) n = 0 := by
    rw [pureMutationSiteGeneratorLinear_apply]
    refine sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ ?_
    simp [Ne.symm hne, hsite1' (speciesIdx b) (speciesIdx a)]
  have hpm1 : pureMutationSiteGeneratorLinear (V := Fin 2) (N := 3) (ν := 2) 1
      (Pi.single m (1 : ℝ)) n = 2 := by
    rw [pureMutationSiteGeneratorLinear_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have hrep01 : replaceSite n 1 (speciesIdx (1 : Fin 2)) (speciesIdx (0 : Fin 2)) = m := by
      ext z C; fin_cases z <;> dsimp
      · simp [n, m]
      · rw [replaceSite_same, h0, siteTransfer_apply_of_pos (by decide : 0 < n 1 0)]
        fin_cases C <;> simp [n, m, sA, sB, h1]
    have hrep00 : replaceSite n 1 (speciesIdx (0 : Fin 2)) (speciesIdx (0 : Fin 2)) = n := by
      ext z C; fin_cases z <;> dsimp
      · simp [n]
      · rw [replaceSite_same, siteTransfer_self]
    rw [hrep00, hrep01]; simp [h0, h1, n, sA, Pi.single_apply, hne]
  have hP : paperRdHamiltonian (L := 2) (N := 3) (ν := 2) 2 1 5 α β m n =
      siteGeneratorMatrix (V := Fin 2) (N := 3) (ν := 2) (fun _ ↦ β) 1 n m := by
    rw [paperRdHamiltonian, Fin.sum_univ_one, Fin.sum_univ_one,
      show (⟨0, NeZero.pos 2⟩ : Fin 2) = 0 from rfl,
      show (⟨2 - 1, Nat.sub_lt (NeZero.pos 2) Nat.one_pos⟩ : Fin 2) = 1 from rfl,
      show (⟨(0 : Fin 1).1, by omega⟩ : Fin 2) = 0 from rfl,
      show (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 from rfl]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hpm0P,
      edgeHamiltonian_eq_transpose, stirringMutationEdgeHamiltonian_eq_transpose,
      siteHamiltonian_eq_transpose, transpose_apply, hed, hsm, hs0M, mul_zero, add_zero, zero_add]
  have hR : (rdGeneratorMatrix (L := 2) (N := 3) (ν := 2) 2 1 5 α β)ᵀ m n =
      siteGeneratorMatrix (V := Fin 2) (N := 3) (ν := 2) (fun _ ↦ β) 1 n m + 2 := by
    have hm := rdGeneratorMatrix_mulVec_apply (L := 2) (N := 3) (ν := 2) 2 1 5 α β
      (Pi.single m (1 : ℝ)) n
    have hlhs : (rdGeneratorMatrix (L := 2) (N := 3) (ν := 2) 2 1 5 α β *ᵥ
        Pi.single m (1 : ℝ)) n =
        rdGeneratorMatrix (L := 2) (N := 3) (ν := 2) 2 1 5 α β n m := by
      simp [mulVec, dotProduct, Pi.single_apply]
    have hed0 : edgeGeneratorLinear (V := Fin 2) (N := 3) (ν := 2) 0 1
        (Pi.single m (1 : ℝ)) n = 0 := by
      rw [← edgeGeneratorMatrix_mulVec_apply]; simp [mulVec, dotProduct, Pi.single_apply, hed]
    have hsm0 : stirringMutationEdgeGeneratorLinear (V := Fin 2) (N := 3) (ν := 2) 0 0 1
        (Pi.single m (1 : ℝ)) n = 0 := by
      rw [← stirringMutationEdgeGeneratorMatrix_mulVec_apply]
      simp [mulVec, dotProduct, Pi.single_apply, hsm]
    have hs1 : siteGeneratorLinear (V := Fin 2) (N := 3) (ν := 2) (fun _ ↦ β) 1
        (Pi.single m (1 : ℝ)) n =
        siteGeneratorMatrix (V := Fin 2) (N := 3) (ν := 2) (fun _ ↦ β) 1 n m := by
      rw [← siteGeneratorMatrix_mulVec_apply]; simp [mulVec, dotProduct, Pi.single_apply]
    rw [transpose_apply, ← hlhs, hm, rdGeneratorLinear_apply, Fin.sum_univ_one, Fin.sum_univ_two,
      Fin.sum_univ_one, show (⟨0, NeZero.pos 2⟩ : Fin 2) = 0 from rfl,
      show (⟨2 - 1, Nat.sub_lt (NeZero.pos 2) Nat.one_pos⟩ : Fin 2) = 1 from rfl,
      show (⟨(0 : Fin 1).1, by omega⟩ : Fin 2) = 0 from rfl,
      show (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 from rfl, hs0, hs1]
    simp only [hed0, hsm0, hpm0, hpm1, mul_zero, zero_add, add_zero]; ring
  intro heq; have hval := congrArg (fun M : Matrix _ _ ℝ ↦ M m n) heq
  rw [hP, hR] at hval; linarith

/-- Errata #5c: at $N = 4, \nu = 1, L = 2, c = 0$, a single stirring-mutation summand fails to
intertwine `graphBulkDualityMatrix` without summing over $c$ (contrast `\eqref{cDualityRelation}`).
-/
theorem not_single_cDualityRelation :
    (stirringMutationEdgeHamiltonian (V := Fin 2) (N := 4) (ν := 1) 0 0 1)ᵀ *
        graphBulkDualityMatrix ≠
      graphBulkDualityMatrix * stirringMutationEdgeHamiltonian 0 0 1 := by
  let n : StirringConfig (Fin 2) 4 1 := fun _ ↦ ⟨![0, 1, 0, 0], by decide⟩
  let q : StirringConfig (Fin 2) 4 1 := fun _ ↦ ⟨![1, 0, 0, 0], by decide⟩
  set D : Matrix (StirringConfig (Fin 2) 4 1) (StirringConfig (Fin 2) 4 1) ℝ :=
    graphBulkDualityMatrix
  have hL_eq := stirringMutationEdgeHamiltonian_transpose_mul_graphBulkDualityMatrix
    (V := Fin 2) (N := 4) (ν := 1) 0 0 1
  rw [show (⟨4 - 3 - (0 : Fin 2).1, by decide⟩ : Fin 2) = 1 from rfl] at hL_eq
  intro heq; rw [heq] at hL_eq
  have hval := congrArg (fun M : Matrix (StirringConfig (Fin 2) 4 1) _ ℝ ↦ M n q) hL_eq.symm
  have heval : ∀ c : Fin 2, ((D * stirringMutationEdgeHamiltonian (V := Fin 2) (N := 4) (ν := 1)
      c 0 1 : Matrix (StirringConfig (Fin 2) 4 1) _ ℝ) n q) =
      stirringMutationEdgeGeneratorLinear c 0 1 (fun q' ↦ D n q') q := fun c ↦ by
    rw [stirringMutationEdgeHamiltonian_eq_transpose,
      ← stirringMutationEdgeGeneratorMatrix_mulVec_apply, Matrix.mul_apply]
    simp only [transpose_apply, mulVec, dotProduct]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  change ((D * stirringMutationEdgeHamiltonian (V := Fin 2) (N := 4) (ν := 1) 1 0 1 :
      Matrix (StirringConfig (Fin 2) 4 1) _ ℝ) n q) =
    ((D * stirringMutationEdgeHamiltonian (V := Fin 2) (N := 4) (ν := 1) 0 0 1 :
      Matrix (StirringConfig (Fin 2) 4 1) _ ℝ) n q) at hval
  rw [heval 0, heval 1] at hval
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hq0 : 0 < q 0 0 := by decide
  have hq1 : 0 < q 1 0 := by decide
  have s0 : speciesIdx (0 : Fin 3) = (0 : Fin 4) := Fin.ext (val_speciesIdx _)
  have s1 : speciesIdx (1 : Fin 3) = (1 : Fin 4) := Fin.ext (val_speciesIdx _)
  have s2 : speciesIdx (2 : Fin 3) = (2 : Fin 4) := Fin.ext (val_speciesIdx _)
  have hD0 : D n q = 0 := by
    rw [show D = graphBulkDualityMatrix from rfl, graphBulkDualityMatrix_def, Matrix.of_apply,
      Fin.prod_univ_two, siteBulkDualityMatrix_apply,
      singleSiteDualityFactor_eq_zero_of_lt (a := 0) (by simp [n, q, s0]), zero_mul]
  have hsum_single : ∀ c : Fin 2, stirringMutationEdgeGeneratorLinear c 0 1
      (fun q' ↦ D n q') q = D n (stirringMutateSites q 0 1 c 0 0) := fun c ↦ by
    rw [stirringMutationEdgeGeneratorLinear_apply,
      sum_eq_single (0 : Fin 4) (fun A _ hA ↦ sum_eq_zero fun B _ ↦ by
        fin_cases A <;> simp_all [q]) (fun h ↦ (h (mem_univ 0)).elim),
      sum_eq_single (0 : Fin 4) (fun B _ hB ↦ by
        fin_cases B <;> simp_all [q]) (fun h ↦ (h (mem_univ 0)).elim)]
    simp [q, hD0]
  have hst0 : stirringMutateSites q 0 1 (0 : Fin 2) 0 0 = n := by
    ext z C; fin_cases z
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, stirringMutateSites_left q h01 0 hq0 hq1,
        speciesShiftPerm_fin4_0, siteTransfer_apply_of_pos hq0]; fin_cases C <;> rfl
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, stirringMutateSites_right q h01 0 hq0 hq1,
        speciesShiftPerm_fin4_0, siteTransfer_apply_of_pos hq1]; fin_cases C <;> rfl
  have hDn : D n n = 1 := by
    rw [show D = graphBulkDualityMatrix from rfl, graphBulkDualityMatrix_def, Matrix.of_apply,
      Fin.prod_univ_two, siteBulkDualityMatrix_apply,
      singleSiteDualityFactor_apply, Fin.sum_univ_three, Fin.prod_univ_three]
    simp [n, s0, s1, s2]
  have hD1 : D n (stirringMutateSites q 0 1 (1 : Fin 2) 0 0) = 0 := by
    rw [show D = graphBulkDualityMatrix from rfl, graphBulkDualityMatrix_def, Matrix.of_apply,
      Fin.prod_univ_two, siteBulkDualityMatrix_apply,
      singleSiteDualityFactor_eq_zero_of_lt (a := 2) (by
        rw [s2, stirringMutateSites_left q h01 1 hq0 hq1, speciesShiftPerm_fin4_1_0,
          siteTransfer_apply_of_pos hq0]; simp [n, q]), zero_mul]
  rw [hsum_single 0, hsum_single 1, hst0, hDn, hD1] at hval; norm_num at hval

end RdErrata5

end Papers.arxiv_2312_15532
