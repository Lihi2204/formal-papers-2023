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
public import Papers.arxiv_2312_15532.AbsorbingDuality
public import Papers.arxiv_2312_15532.SteadyStateCorrelations

/-!
# Absorbing Duality and One-Point Correlations on the Multi-Occupancy Open Chain

Formalizes Section 5.1 and Appendix B of Francesco Casini, Rouven Frassek, and Cristian Giardinà,
*Duality for the multispecies stirring process with open boundaries* (`arXiv:2312.15532v1`), under
standard Lean axioms.

## Main declarations

- `multiChainStirringGenerator_eq`, `multiChainDualGeneratorLinear`,
  `multiChainDualGeneratorLinear_eq_dualStirringGeneratorLinear`,
  `multiChainDualGeneratorLinear_duality`: open chain primal and absorbing dual generators for
  $\nu \ge 1$ and pointwise duality on `chainDualityFunc`.
- `multiChainDualSectorMatrix`, `exists_reachablePosRate_multiChainDualSectorAbsorbingFinset`,
  `multiChainAbsorbProb`, `multiChainNESS_duality_eq_sum_multiChainAbsorbProb`,
  `multiPlantedChainDualConfig`, `chainDualityFunc_multiPlantedChainDualConfig`,
  `multiPlantedNESS_correlation_eq_sum_multiChainAbsorbProb`: finite-sector Markov generator,
  absorption reachability, planted scaling $C(\nu, m) = \nu^m$, and NESS correlation expansion.
- `singleParticleChainDualConfig`, `multiOnePointDensity_eq_absorbProb`, `gamblersRuinSystem`,
  `gamblersRuinSystem_multiOnePointAbsorbLeftProb`, `gamblersRuinSystem_unique`,
  `multiOnePointAbsorbLeftProb_eq`, `multiOnePointDensity_eq`, `remark_multiOnePoint_integrable_eq`.

## Source correspondence & errata

- Section 5.1 (`\label{Subsection-ss-nonI}`, `main.tex:1858–1915`): `\eqref{stateSpace-Chain}`,
  `\eqref{dualSpace-chain}`, `\eqref{ExptationSS}`, and `\eqref{Pass}`.
- Appendix B (`\label{appendix-1pts-general}`, `main.tex:2206–2236`): `\eqref{OnePtsCORR}`,
  `\eqref{gamblers-ruin}`, one-point density (`main.tex:2228`), integrable remark, and repaired
  bulk-rate boundary ratios with genuine-carrier counterexamples (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2312_15532

open Finset BigOperators Matrix ProbabilityTheory Filter Topology

private lemma ite_pos {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_iff.mpr fun hc ↦ (hc h).elim
private lemma ite_neg {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := ite_eq_right_iff.mpr fun hc ↦ (h hc).elim
private lemma dite_pos {α : Type*} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α} (h : c) :
    dite c t e = t h := dite_eq_left_of_eq_true (eq_true h)
private lemma dite_neg {α : Type*} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α} (h : ¬ c) :
    dite c t e = e h := dite_eq_right_of_eq_false (eq_false h)

private def jumpDiffLinear {Ω : Type*} (step : Ω → Ω) (rate : Ω → ℝ) : Module.End ℝ (Ω → ℝ) where
  toFun f ξ := rate ξ * (f (step ξ) - f ξ)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply]; ring
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] private lemma jumpDiffLinear_apply {Ω : Type*} (step : Ω → Ω) (rate : Ω → ℝ)
    (f : Ω → ℝ) (ξ : Ω) : jumpDiffLinear step rate f ξ = rate ξ * (f (step ξ) - f ξ) := rfl

/-! ### 1. Primal and dual chain generators for general $\nu \ge 1$ -/

private def chainBondEdge {L : ℕ} (i : Fin (L - 1)) : Sym2 (Fin L) :=
  s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)

private lemma chainBondEdge_injective {L : ℕ} : Function.Injective (chainBondEdge (L := L)) := by
  intro i j h; simp only [chainBondEdge, Sym2.eq, Sym2.rel_iff'] at h; rcases h with h | h
  · exact Fin.ext (congrArg (fun p ↦ p.1.1) h)
  · have h1 := congrArg (fun p ↦ p.1.1) h; have h2 := congrArg (fun p ↦ p.2.1) h
    dsimp at h1 h2; omega

private lemma chainGraph_edgeFinset_eq_image (L : ℕ) :
    (chainGraph L).edgeFinset = univ.image (chainBondEdge (L := L)) := by
  ext e; induction e using Sym2.ind with | _ x y =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, chainGraph_adj_iff,
      mem_image, mem_univ, true_and]
    refine ⟨?_, fun ⟨_, hi⟩ ↦ ?_⟩
    · rintro (hxy | hyx)
      · exact ⟨⟨x.1, by omega⟩, by simp only [chainBondEdge]; congr 1; ext; exact hxy⟩
      · refine ⟨⟨y.1, by omega⟩, ?_⟩
        rw [Sym2.eq_swap]; simp only [chainBondEdge]; congr 1; ext; omega
    · simp only [chainBondEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq] at hi
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma sum_chainBoundaryCoupling {L : ℕ} {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (hL : 2 ≤ L) (F : Fin L → M) :
    ∑ x : Fin L, chainBoundaryCoupling L x • F x = F ⟨0, by omega⟩ + F ⟨L - 1, by omega⟩ := by
  set x₀ : Fin L := ⟨0, by omega⟩; set xL : Fin L := ⟨L - 1, by omega⟩
  have hx0L : x₀ ≠ xL := fun h ↦ by have hv := congrArg Fin.val h; dsimp [x₀, xL] at hv; omega
  rw [← add_sum_erase univ _ (mem_univ x₀),
    ← add_sum_erase (univ.erase x₀) _ (mem_erase.mpr ⟨hx0L.symm, mem_univ xL⟩),
    show chainBoundaryCoupling L x₀ = 1 by simp [x₀],
    show chainBoundaryCoupling L xL = 1 by
      rw [chainBoundaryCoupling_apply]; exact ite_pos (Or.inr (by dsimp [xL]; omega)),
    sum_eq_zero fun x hx ↦ by
      have hv0 : x.1 ≠ 0 := fun hv ↦ (mem_erase.mp (mem_of_mem_erase hx)).1 (Fin.ext hv)
      have hvL : x.1 + 1 ≠ L := fun hv ↦ (mem_erase.mp hx).1 (Fin.ext (by dsimp [xL]; omega))
      simp [chainBoundaryCoupling_apply, hv0, hvL],
    one_smul, one_smul, add_zero]

private lemma chainReservoirRates_zero {L N : ℕ} (hL : 2 ≤ L) (α β : Fin N → ℝ) :
    chainReservoirRates (L := L) α β ⟨0, by omega⟩ = α := by ext A; simp

private lemma chainReservoirRates_last {L N : ℕ} (hL : 2 ≤ L) (α β : Fin N → ℝ) :
    chainReservoirRates (L := L) α β ⟨L - 1, by omega⟩ = β := by
  ext A; rw [chainReservoirRates_apply]; dsimp only; rw [ite_neg (by omega), ite_pos (by omega)]

/-- Decomposition of the open chain stirring generator into left, bulk, and right parts. -/
theorem multiChainStirringGenerator_eq {L N ν : ℕ} (hL : 2 ≤ L) (α β : Fin N → ℝ) :
    stirringGeneratorLinear (N := N) (ν := ν) (chainGraph L) (chainConductance L)
        (chainBoundaryCoupling L) (chainReservoirRates α β) =
      siteGeneratorLinear (fun _ ↦ α) ⟨0, by omega⟩ +
        (∑ i : Fin (L - 1), edgeGeneratorLinear ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) +
        siteGeneratorLinear (fun _ ↦ β) ⟨L - 1, by omega⟩ := by
  refine LinearMap.ext fun f ↦ funext fun n ↦ ?_
  rw [stirringGeneratorLinear_apply, chainGraph_edgeFinset_eq_image,
    sum_image (fun _ _ _ _ h ↦ chainBondEdge_injective h)]
  have hbdry := sum_chainBoundaryCoupling hL (fun x ↦
    siteGeneratorLinear (ν := ν) (chainReservoirRates α β) x f n)
  simp only [smul_eq_mul] at hbdry; rw [hbdry]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, Pi.add_apply, Finset.sum_apply,
    chainConductance_apply, one_mul, chainBondEdge, sym2EdgeGeneratorLinear_mk,
    siteGeneratorLinear_apply, chainReservoirRates_zero hL α β, chainReservoirRates_last hL α β]
  abel

/-- Matrix counterpart of `multiChainStirringGenerator_eq`. -/
theorem multiChainStirringGeneratorMatrix_eq {L N ν : ℕ} (hL : 2 ≤ L) (α β : Fin N → ℝ) :
    stirringGeneratorMatrix (N := N) (ν := ν) (chainGraph L) (chainConductance L)
        (chainBoundaryCoupling L) (chainReservoirRates α β) =
      siteGeneratorMatrix (fun _ ↦ α) ⟨0, by omega⟩ +
        (∑ i : Fin (L - 1), edgeGeneratorMatrix ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) +
        siteGeneratorMatrix (fun _ ↦ β) ⟨L - 1, by omega⟩ := by
  ext n m; have hval := congrFun (LinearMap.congr_fun
    (multiChainStirringGenerator_eq (ν := ν) hL α β) (Pi.single m 1)) n
  simp only [← stirringGeneratorMatrix_mulVec_apply, LinearMap.add_apply, LinearMap.sum_apply,
    Pi.add_apply, Finset.sum_apply, ← siteGeneratorMatrix_mulVec_apply,
    ← edgeGeneratorMatrix_mulVec_apply, mulVec, dotProduct, Pi.single_apply,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at hval
  simpa [Matrix.add_apply, Matrix.sum_apply] using hval

/-- Dual edge generator on `ChainDualConfig L N ν` swapping occupancies across bulk sites. -/
noncomputable def multiChainDualEdgeGeneratorLinear {L N ν : ℕ} (x y : Fin L) :
    Module.End ℝ (ChainDualConfig L N ν → ℝ) :=
  ∑ A : Fin N, ∑ B : Fin N, jumpDiffLinear (fun ξ ↦ chainDualSwapSites ξ x y A B)
    (fun ξ ↦ (ξ.bulk x A : ℝ) * (ξ.bulk y B : ℝ))

@[simp, grind =] theorem multiChainDualEdgeGeneratorLinear_apply {L N ν : ℕ} (x y : Fin L)
    (f : ChainDualConfig L N ν → ℝ) (ξ : ChainDualConfig L N ν) :
    multiChainDualEdgeGeneratorLinear x y f ξ = ∑ A : Fin N, ∑ B : Fin N,
      (ξ.bulk x A : ℝ) * (ξ.bulk y B : ℝ) * (f (chainDualSwapSites ξ x y A B) - f ξ) := by
  simp [multiChainDualEdgeGeneratorLinear, LinearMap.sum_apply]

theorem multiChainDualEdgeGeneratorLinear_symm {L N ν : ℕ} (x y : Fin L) :
    multiChainDualEdgeGeneratorLinear (N := N) (ν := ν) x y =
      multiChainDualEdgeGeneratorLinear y x :=
  LinearMap.ext fun f ↦ funext fun ξ ↦ by
    simp only [multiChainDualEdgeGeneratorLinear_apply]; rw [sum_comm]
    exact sum_congr rfl fun B _ ↦ sum_congr rfl fun A _ ↦ by
      rw [chainDualSwapSites_comm ξ x y A B]; ring

/-- Nearest-neighbor bulk dual generator $\sum_{x=1}^{L-1} \mathcal{L}_{x, x+1}$. -/
noncomputable def multiChainDualBulkGeneratorLinear (L N ν : ℕ) :
    Module.End ℝ (ChainDualConfig L N ν → ℝ) :=
  ∑ i : Fin (L - 1), multiChainDualEdgeGeneratorLinear ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩

@[simp, grind =] theorem multiChainDualBulkGeneratorLinear_apply {L N ν : ℕ}
    (f : ChainDualConfig L N ν → ℝ) (ξ : ChainDualConfig L N ν) :
    multiChainDualBulkGeneratorLinear L N ν f ξ = ∑ i : Fin (L - 1),
      multiChainDualEdgeGeneratorLinear ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ f ξ := by
  simp [multiChainDualBulkGeneratorLinear, LinearMap.sum_apply]

/-- Left absorbing boundary generator $\widetilde{\mathcal{L}}_{\mathrm{left}}$ at site `0`. -/
noncomputable def multiChainDualLeftGeneratorLinear {L N ν : ℕ} [NeZero L] [NeZero N]
    (α : Fin N → ℝ) : Module.End ℝ (ChainDualConfig L N ν → ℝ) :=
  totalReservoirRate α • ∑ a : Fin (N - 1), jumpDiffLinear (fun ξ ↦ chainDualAbsorbLeft ξ a)
    (fun ξ ↦ (ξ.bulk 0 (speciesIdx a) : ℝ))

@[simp, grind =] theorem multiChainDualLeftGeneratorLinear_apply {L N ν : ℕ} [NeZero L] [NeZero N]
    (α : Fin N → ℝ) (f : ChainDualConfig L N ν → ℝ) (ξ : ChainDualConfig L N ν) :
    multiChainDualLeftGeneratorLinear α f ξ = totalReservoirRate α *
      ∑ a : Fin (N - 1), (ξ.bulk 0 (speciesIdx a) : ℝ) * (f (chainDualAbsorbLeft ξ a) - f ξ) := by
  simp [multiChainDualLeftGeneratorLinear, LinearMap.sum_apply]

/-- Right absorbing boundary generator $\widetilde{\mathcal{L}}_{\mathrm{right}}$ at `L - 1`. -/
noncomputable def multiChainDualRightGeneratorLinear {L N ν : ℕ} [NeZero L] [NeZero N]
    (β : Fin N → ℝ) : Module.End ℝ (ChainDualConfig L N ν → ℝ) :=
  totalReservoirRate β • ∑ a : Fin (N - 1), jumpDiffLinear (fun ξ ↦ chainDualAbsorbRight ξ a)
    (fun ξ ↦ (ξ.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) : ℝ))

@[simp, grind =] theorem multiChainDualRightGeneratorLinear_apply {L N ν : ℕ} [NeZero L] [NeZero N]
    (β : Fin N → ℝ) (f : ChainDualConfig L N ν → ℝ) (ξ : ChainDualConfig L N ν) :
    multiChainDualRightGeneratorLinear β f ξ = totalReservoirRate β * ∑ a : Fin (N - 1),
      (ξ.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) : ℝ) *
        (f (chainDualAbsorbRight ξ a) - f ξ) := by
  simp [multiChainDualRightGeneratorLinear, LinearMap.sum_apply]

/-- Full countable absorbing dual generator $\widetilde{\mathcal{L}}$ on `ChainDualConfig L N ν`. -/
noncomputable def multiChainDualGeneratorLinear {L N ν : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) : Module.End ℝ (ChainDualConfig L N ν → ℝ) :=
  multiChainDualLeftGeneratorLinear α + multiChainDualBulkGeneratorLinear L N ν +
    multiChainDualRightGeneratorLinear β

@[simp, grind =] theorem multiChainDualGeneratorLinear_apply {L N ν : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) (f : ChainDualConfig L N ν → ℝ) (ξ : ChainDualConfig L N ν) :
    multiChainDualGeneratorLinear α β f ξ = multiChainDualLeftGeneratorLinear α f ξ +
      multiChainDualBulkGeneratorLinear L N ν f ξ + multiChainDualRightGeneratorLinear β f ξ := by
  simp [multiChainDualGeneratorLinear, LinearMap.add_apply]

private lemma toDualConfig_chainDualAbsorbLeft {L N ν : ℕ} [NeZero L] [NeZero N]
    (ξ : ChainDualConfig L N ν) (a : Fin (N - 1)) :
    (chainDualAbsorbLeft ξ a).toDualConfig = dualAbsorbSite ξ.toDualConfig 0 a := by
  by_cases hpos : 0 < ξ.bulk 0 (speciesIdx a)
  · have hpos' : 0 < ξ.toDualConfig.bulk 0 (speciesIdx a) := by simpa using hpos
    ext z b; · simp [chainDualAbsorbLeft_of_pos hpos, dualAbsorbSite_bulk_of_pos hpos']
    rw [chainDualAbsorbLeft_of_pos hpos, dualAbsorbSite_extra_of_pos hpos',
      ChainDualConfig.toDualConfig_extra]
    rcases eq_or_ne z 0 with rfl | hz
    · simp [show ξ.toDualConfig.extra 0 = ξ.left from funext fun _ ↦ by
        simp [ChainDualConfig.toDualConfig_extra]]
    · simp [hz, show z.1 ≠ 0 from fun h0 ↦ hz (Fin.ext h0), ChainDualConfig.toDualConfig_extra]
  · have h0 := Nat.eq_zero_of_not_pos hpos
    rw [chainDualAbsorbLeft_of_eq_zero h0, dualAbsorbSite_of_eq_zero (by simpa using h0)]

private lemma toDualConfig_chainDualAbsorbRight {L N ν : ℕ} [NeZero L] [NeZero N] (hL : 2 ≤ L)
    (ξ : ChainDualConfig L N ν) (a : Fin (N - 1)) :
    (chainDualAbsorbRight ξ a).toDualConfig =
      dualAbsorbSite ξ.toDualConfig ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ a := by
  set xL : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
  have hxL0 : xL.1 ≠ 0 := by dsimp [xL]; omega
  have hxLL : xL.1 + 1 = L := by dsimp [xL]; omega
  by_cases hpos : 0 < ξ.bulk xL (speciesIdx a)
  · have hpos' : 0 < ξ.toDualConfig.bulk xL (speciesIdx a) := by simpa using hpos
    ext z b; · simp [xL, chainDualAbsorbRight_of_pos hpos, dualAbsorbSite_bulk_of_pos hpos']
    rw [chainDualAbsorbRight_of_pos hpos, dualAbsorbSite_extra_of_pos hpos',
      ChainDualConfig.toDualConfig_extra]
    rcases eq_or_ne z xL with rfl | hz
    · simp [hxL0, hxLL, show ξ.toDualConfig.extra xL = ξ.right from funext fun _ ↦ by
        simp [ChainDualConfig.toDualConfig_extra, hxL0, hxLL]]
    · simp [hz, show z.1 + 1 ≠ L from fun h1 ↦ hz (Fin.ext (by dsimp [xL]; omega)),
        ChainDualConfig.toDualConfig_extra]
  · have h0 := Nat.eq_zero_of_not_pos hpos
    rw [chainDualAbsorbRight_of_eq_zero h0, dualAbsorbSite_of_eq_zero (by simpa using h0)]

/-- Compatibility of `multiChainDualGeneratorLinear` with `dualStirringGeneratorLinear` under
`ChainDualConfig.toDualConfig` for $L \ge 2$. -/
theorem multiChainDualGeneratorLinear_eq_dualStirringGeneratorLinear {L N ν : ℕ}
    [NeZero L] [NeZero N] (hL : 2 ≤ L) (α β : Fin N → ℝ)
    (f : DualConfig (Fin L) N ν → ℝ) (ξ : ChainDualConfig L N ν) :
    multiChainDualGeneratorLinear α β (fun η ↦ f η.toDualConfig) ξ =
      dualStirringGeneratorLinear (chainGraph L) (chainConductance L)
        (chainBoundaryCoupling L) (chainReservoirRates α β) f ξ.toDualConfig := by
  rw [dualStirringGeneratorLinear_apply, chainGraph_edgeFinset_eq_image,
    sum_image (fun _ _ _ _ h ↦ chainBondEdge_injective h)]
  have hbdry := sum_chainBoundaryCoupling hL (fun x ↦
    dualSiteGeneratorLinear (chainReservoirRates α β) x f ξ.toDualConfig)
  simp only [smul_eq_mul] at hbdry; rw [hbdry, multiChainDualGeneratorLinear_apply]
  have hswap : ∀ (x y : Fin L) (A B : Fin N),
      (chainDualSwapSites ξ x y A B).toDualConfig = dualSwapSites ξ.toDualConfig x y A B :=
    fun _ _ _ _ ↦ by ext <;> simp [ChainDualConfig.toDualConfig_extra]
  have hbulk : multiChainDualBulkGeneratorLinear L N ν (fun η ↦ f η.toDualConfig) ξ =
      ∑ i : Fin (L - 1), chainConductance L (chainBondEdge i) *
        dualSym2EdgeGeneratorLinear (chainBondEdge i) f ξ.toDualConfig := by
    rw [multiChainDualBulkGeneratorLinear_apply]; refine sum_congr rfl fun i _ ↦ ?_
    simp [chainBondEdge, dualEdgeGeneratorLinear_apply, hswap]
  have hleft : multiChainDualLeftGeneratorLinear α (fun η ↦ f η.toDualConfig) ξ =
      dualSiteGeneratorLinear (chainReservoirRates α β) ⟨0, by omega⟩ f ξ.toDualConfig := by
    change _ = dualSiteGeneratorLinear (chainReservoirRates α β) 0 f ξ.toDualConfig
    rw [multiChainDualLeftGeneratorLinear_apply, dualSiteGeneratorLinear_apply,
      show chainReservoirRates (L := L) α β 0 = α from chainReservoirRates_zero hL α β]
    simp_rw [toDualConfig_chainDualAbsorbLeft, ChainDualConfig.toDualConfig_bulk]
  have hright : multiChainDualRightGeneratorLinear β (fun η ↦ f η.toDualConfig) ξ =
      dualSiteGeneratorLinear (chainReservoirRates α β) ⟨L - 1, by omega⟩ f ξ.toDualConfig := by
    rw [multiChainDualRightGeneratorLinear_apply, dualSiteGeneratorLinear_apply,
      chainReservoirRates_last hL α β]
    simp_rw [toDualConfig_chainDualAbsorbRight hL, ChainDualConfig.toDualConfig_bulk]
  rw [hbulk, hleft, hright]; ring

/-- Bulk-voided configurations (`IsChainDualAbsorbed ξ`) are absorbing under the dual generator. -/
theorem multiChainDualGeneratorLinear_eq_zero_of_isChainDualAbsorbed {L N ν : ℕ}
    [NeZero L] [NeZero N] (α β : Fin N → ℝ) (f : ChainDualConfig L N ν → ℝ)
    {ξ : ChainDualConfig L N ν} (hAbs : IsChainDualAbsorbed ξ) :
    multiChainDualGeneratorLinear α β f ξ = 0 := by
  have h0 := (isChainDualAbsorbed_iff ξ).mp hAbs
  have hedge : ∀ x y : Fin L, multiChainDualEdgeGeneratorLinear x y f ξ = 0 := fun x y ↦ by
    rw [multiChainDualEdgeGeneratorLinear_apply]
    refine sum_eq_zero fun A _ ↦ sum_eq_zero fun B _ ↦ ?_
    rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl; · simp [h0 x a]
    rcases eq_speciesIdx_or_eq_holeIdx B with ⟨b, rfl⟩ | rfl; · simp [h0 y b]
    rw [show chainDualSwapSites ξ x y (holeIdx N) (holeIdx N) = ξ by ext <;> simp,
      sub_self, mul_zero]
  simp [multiChainDualLeftGeneratorLinear_apply, multiChainDualRightGeneratorLinear_apply, h0,
    hedge]

/-- Pointwise absorbing generator duality on the multi-occupancy chain (`L ≥ 2`). -/
theorem multiChainDualGeneratorLinear_duality {L N ν : ℕ} [NeZero L] [NeZero N] (hL : 2 ≤ L)
    {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (n : StirringConfig (Fin L) N ν) (ξ : ChainDualConfig L N ν) :
    let ρLeft : Fin (N - 1) → ℝ := fun a ↦ reservoirDensity α (speciesIdx a)
    let ρRight : Fin (N - 1) → ℝ := fun a ↦ reservoirDensity β (speciesIdx a)
    stirringGeneratorLinear (chainGraph L) (chainConductance L)
        (chainBoundaryCoupling L) (chainReservoirRates α β)
        (fun m ↦ chainDualityFunc ρLeft ρRight m ξ) n =
      multiChainDualGeneratorLinear α β (fun η ↦ chainDualityFunc ρLeft ρRight n η) ξ := by
  intro ρLeft ρRight
  let ρChain : Fin L → Fin (N - 1) → ℝ :=
    fun x a ↦ reservoirDensity (chainReservoirRates α β x) (speciesIdx a)
  have hρ0 : ρChain ⟨0, by omega⟩ = ρLeft := by ext a; simp [ρChain, ρLeft]
  have hρL : ρChain ⟨L - 1, by omega⟩ = ρRight := by
    ext a; dsimp [ρChain, ρRight]; rw [chainReservoirRates_last hL α β]
  have hα_chain : ∀ (x : Fin L) (A : Fin N), 0 ≤ chainReservoirRates α β x A := fun x A ↦ by
    rw [chainReservoirRates_apply]; split_ifs; exacts [hα A, hβ A, le_rfl]
  rw [show (fun m ↦ chainDualityFunc ρLeft ρRight m ξ) =
      fun m ↦ stirringDualityFunc ρChain m ξ.toDualConfig from
      funext fun m ↦ chainDualityFunc_eq_stirringDualityFunc_toDualConfig hL ρChain hρ0 hρL m ξ,
    show (fun η : ChainDualConfig L N ν ↦ chainDualityFunc ρLeft ρRight n η) =
      fun η ↦ stirringDualityFunc ρChain n η.toDualConfig from
      funext fun η ↦ chainDualityFunc_eq_stirringDualityFunc_toDualConfig hL ρChain hρ0 hρL n η,
    multiChainDualGeneratorLinear_eq_dualStirringGeneratorLinear hL]
  exact thm_absorbing_duality_generator (chainGraph L) (chainConductance L)
    (chainBoundaryCoupling L) hα_chain n ξ.toDualConfig

/-! ### 2. Finite-sector dual chain generator, ergodicity bridge, and multi-point correlations -/

private abbrev MultiChainJumpIdx (L N : ℕ) : Type :=
  Fin (N - 1) ⊕ (Fin (L - 1) × Fin N × Fin N) ⊕ Fin (N - 1)

private noncomputable def multiChainJumpRate {L N ν : ℕ} [NeZero L]
    (α β : Fin N → ℝ) (ξ : ChainDualConfig L N ν) : MultiChainJumpIdx L N → ℝ
  | Sum.inl a => totalReservoirRate α * (ξ.bulk 0 (speciesIdx a) : ℝ)
  | Sum.inr (Sum.inl (i, A, B)) =>
      (ξ.bulk ⟨i.1, by omega⟩ A : ℝ) * (ξ.bulk ⟨i.1 + 1, by omega⟩ B : ℝ)
  | Sum.inr (Sum.inr a) => totalReservoirRate β *
      (ξ.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) : ℝ)

private def multiChainJumpStep {L N ν : ℕ} [NeZero L] [NeZero N]
    (ξ : ChainDualConfig L N ν) : MultiChainJumpIdx L N → ChainDualConfig L N ν
  | Sum.inl a => chainDualAbsorbLeft ξ a
  | Sum.inr (Sum.inl (i, A, B)) => chainDualSwapSites ξ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ A B
  | Sum.inr (Sum.inr a) => chainDualAbsorbRight ξ a

private noncomputable def multiChainDualRateKernel {L N ν : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) (ξ η : ChainDualConfig L N ν) : ℝ :=
  ∑ idx : MultiChainJumpIdx L N,
    if η = multiChainJumpStep ξ idx then multiChainJumpRate α β ξ idx else 0

/-- Finite-sector Markov generator matrix on `ChainDualSector L N ν c`. -/
noncomputable def multiChainDualSectorMatrix {L N ν : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) (c : Fin (N - 1) → ℕ) :
    Matrix (ChainDualSector L N ν c) (ChainDualSector L N ν c) ℝ :=
  sectorJumpGenerator (multiChainDualRateKernel α β)

private lemma multiChainJumpRate_nonneg {L N ν : ℕ} [NeZero L] {α β : Fin N → ℝ}
    (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (ξ : ChainDualConfig L N ν) (idx : MultiChainJumpIdx L N) :
    0 ≤ multiChainJumpRate α β ξ idx := by
  rcases idx with a | ⟨i, A, B⟩ | a
  · exact mul_nonneg (sum_nonneg fun C _ ↦ hα C) (Nat.cast_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact mul_nonneg (sum_nonneg fun C _ ↦ hβ C) (Nat.cast_nonneg _)

/-- `multiChainDualSectorMatrix` is a Markov generator for nonnegative reservoir rates. -/
theorem isMarkovGenerator_multiChainDualSectorMatrix {L N ν : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (c : Fin (N - 1) → ℕ) :
    (multiChainDualSectorMatrix (L := L) (ν := ν) α β c).IsMarkovGenerator := by
  refine isMarkovGenerator_sectorJumpGenerator fun u _ _ ↦ sum_nonneg fun idx _ ↦ ?_
  split_ifs; exacts [multiChainJumpRate_nonneg hα hβ u.1 idx, le_rfl]

@[simp, grind =] theorem multiChainDualSectorMatrix_mulVec_apply {L N ν : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) (c : Fin (N - 1) → ℕ)
    (f : ChainDualConfig L N ν → ℝ) (u : ChainDualSector L N ν c) :
    (multiChainDualSectorMatrix α β c *ᵥ (f ∘ Subtype.val)) u =
      multiChainDualGeneratorLinear α β f u.1 := by
  have hmul := sectorJumpGenerator_mulVec_apply
    (P := fun ξ : ChainDualConfig L N ν ↦ ∀ a : Fin (N - 1), chainDualTotalSpeciesCount ξ a = c a)
    (multiChainJumpRate α β) multiChainJumpStep (fun ξ idx hP hr _ b ↦ by
      rcases idx with a | ⟨i, A, B⟩ | a
      · rw [multiChainJumpStep, chainDualTotalSpeciesCount_chainDualAbsorbLeft, hP b]
      · dsimp only [multiChainJumpRate] at hr
        exact (chainDualTotalSpeciesCount_chainDualSwapSites
          (Nat.pos_of_ne_zero fun h0 ↦ hr (by simp [h0]))
          (Nat.pos_of_ne_zero fun h0 ↦ hr (by simp [h0])) b).trans (hP b)
      · rw [multiChainJumpStep, chainDualTotalSpeciesCount_chainDualAbsorbRight, hP b]) f u
  change (sectorJumpGenerator (multiChainDualRateKernel α β) *ᵥ (f ∘ Subtype.val)) u = _
  rw [show multiChainDualRateKernel α β = fun ξ η : ChainDualConfig L N ν ↦
      ∑ idx : MultiChainJumpIdx L N,
        if η = multiChainJumpStep ξ idx then multiChainJumpRate α β ξ idx else 0 from rfl, hmul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, multiChainDualGeneratorLinear_apply,
    multiChainDualLeftGeneratorLinear_apply, multiChainDualBulkGeneratorLinear_apply,
    multiChainDualEdgeGeneratorLinear_apply, multiChainDualRightGeneratorLinear_apply,
    multiChainJumpRate, multiChainJumpStep, mul_sum, mul_assoc]
  abel

/-- Finite-sector duality matrix restricting `chainDualityFunc` to `ChainDualSector L N ν c`. -/
noncomputable def multiChainSectorDualityMatrix {L N ν : ℕ} (α β : Fin N → ℝ)
    (c : Fin (N - 1) → ℕ) : Matrix (StirringConfig (Fin L) N ν) (ChainDualSector L N ν c) ℝ :=
  Matrix.of fun n u ↦ chainDualityFunc (fun a ↦ reservoirDensity α (speciesIdx a))
    (fun a ↦ reservoirDensity β (speciesIdx a)) n u.1

@[simp, grind =] theorem multiChainSectorDualityMatrix_apply {L N ν : ℕ} (α β : Fin N → ℝ)
    (c : Fin (N - 1) → ℕ) (n : StirringConfig (Fin L) N ν) (u : ChainDualSector L N ν c) :
    multiChainSectorDualityMatrix α β c n u =
      chainDualityFunc (fun a ↦ reservoirDensity α (speciesIdx a))
        (fun a ↦ reservoirDensity β (speciesIdx a)) n u.1 := by rfl

/-- Finite-sector matrix operator duality on the multi-occupancy open chain (`L ≥ 2`). -/
theorem isDualOperator_multiChainDualSectorMatrix {L N ν : ℕ} [NeZero L] [NeZero N] (hL : 2 ≤ L)
    {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (c : Fin (N - 1) → ℕ) :
    IsDualOperator
      (stirringGeneratorMatrix (ν := ν) (chainGraph L) (chainConductance L)
        (chainBoundaryCoupling L) (chainReservoirRates α β))
      (multiChainDualSectorMatrix α β c) (multiChainSectorDualityMatrix α β c) := by
  rw [isDualOperator_iff_mulVec_eq]; intro n u
  change (stirringGeneratorMatrix _ _ _ _ *ᵥ fun m ↦ multiChainSectorDualityMatrix α β c m u) n =
    (multiChainDualSectorMatrix α β c *ᵥ
      ((fun η ↦ chainDualityFunc (fun a ↦ reservoirDensity α (speciesIdx a))
        (fun a ↦ reservoirDensity β (speciesIdx a)) n η) ∘ Subtype.val)) u
  rw [stirringGeneratorMatrix_mulVec_apply, multiChainDualSectorMatrix_mulVec_apply]
  exact multiChainDualGeneratorLinear_duality hL hα hβ n u.1

/-- Continuous-time Markov semigroup expectation duality on the multi-occupancy open chain. -/
theorem isExpectationDual_exp_multiChainDualSectorMatrix {L N ν : ℕ} [NeZero L] [NeZero N]
    (hL : 2 ≤ L) {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (c : Fin (N - 1) → ℕ) :
    IsExpectationDual
      (fun t : ℝ ↦ NormedSpace.exp (t • stirringGeneratorMatrix (ν := ν) (chainGraph L)
        (chainConductance L) (chainBoundaryCoupling L) (chainReservoirRates α β)))
      (fun t : ℝ ↦ NormedSpace.exp (t • multiChainDualSectorMatrix α β c))
      (multiChainSectorDualityMatrix α β c) :=
  isExpectationDual_exp_smul (isDualOperator_multiChainDualSectorMatrix hL hα hβ c)

/-- Finite set of bulk-voided (absorbing) configurations in `ChainDualSector L N ν c`. -/
noncomputable def multiChainDualSectorAbsorbingFinset (L N ν : ℕ) [NeZero N]
    (c : Fin (N - 1) → ℕ) : Finset (ChainDualSector L N ν c) :=
  univ.filter fun u ↦ IsChainDualAbsorbed u.1

@[simp, grind =] theorem mem_multiChainDualSectorAbsorbingFinset_iff {L N ν : ℕ} [NeZero N]
    {c : Fin (N - 1) → ℕ} (u : ChainDualSector L N ν c) :
    u ∈ multiChainDualSectorAbsorbingFinset L N ν c ↔ IsChainDualAbsorbed u.1 := by
  simp [multiChainDualSectorAbsorbingFinset]

theorem multiChainDualSectorMatrix_eq_zero_of_mem_absorbing {L N ν : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) {c : Fin (N - 1) → ℕ} {u : ChainDualSector L N ν c}
    (hu : u ∈ multiChainDualSectorAbsorbingFinset L N ν c) (v : ChainDualSector L N ν c) :
    multiChainDualSectorMatrix α β c u v = 0 := by
  let f : ChainDualConfig L N ν → ℝ := fun ξ ↦ if ξ = v.1 then 1 else 0
  have hmv := multiChainDualSectorMatrix_mulVec_apply α β c f u
  rw [show f ∘ Subtype.val = Pi.single v (1 : ℝ) by
        ext w; simp [f, Pi.single_apply, Subtype.ext_iff],
    multiChainDualGeneratorLinear_eq_zero_of_isChainDualAbsorbed α β f
      ((mem_multiChainDualSectorAbsorbingFinset_iff u).mp hu)] at hmv
  simpa [mulVec, dotProduct, Pi.single_apply] using hmv

private def remCount {L N ν : ℕ} {c : Fin (N - 1) → ℕ} (u : ChainDualSector L N ν c) : ℕ :=
  ∑ a : Fin (N - 1), ∑ x : Fin L, u.1.bulk x (speciesIdx a)

private lemma remCount_eq_sub {L N ν : ℕ} {c : Fin (N - 1) → ℕ} (u : ChainDualSector L N ν c) :
    remCount u = ∑ b : Fin (N - 1), (c b - (u.1.left b + u.1.right b)) :=
  sum_congr rfl fun b _ ↦ by
    have h := u.2 b; rw [chainDualTotalSpeciesCount_apply] at h; omega

private lemma remCount_swap {L N ν : ℕ} {c : Fin (N - 1) → ℕ}
    (u u₁ : ChainDualSector L N ν c) {x y : Fin L} {A B : Fin N}
    (h : u₁.1 = chainDualSwapSites u.1 x y A B) : remCount u₁ = remCount u := by
  simp [remCount_eq_sub, h]

private lemma pos_multiChainDualSectorMatrix_of_jump {L N ν : ℕ} [NeZero L] [NeZero N]
    {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    {c : Fin (N - 1) → ℕ} {u v : ChainDualSector L N ν c} (hne : u ≠ v)
    (idx : MultiChainJumpIdx L N) (hstep : v.1 = multiChainJumpStep u.1 idx)
    (hrate : 0 < multiChainJumpRate α β u.1 idx) :
    0 < multiChainDualSectorMatrix α β c u v := by
  rw [multiChainDualSectorMatrix, sectorJumpGenerator_def, jumpRateMatrix_of_ne _ hne]
  refine lt_of_lt_of_le hrate (le_trans (by simp [hstep])
    (single_le_sum (fun j _ ↦ ?_) (mem_univ idx)))
  split_ifs; exacts [multiChainJumpRate_nonneg hα hβ u.1 j, le_rfl]

private lemma exists_reachable_left_lt {L N ν : ℕ} [NeZero L] [NeZero N] {α β : Fin N → ℝ}
    (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A) (htot : 0 < totalReservoirRate α)
    {c : Fin (N - 1) → ℕ} (a : Fin (N - 1)) :
    ∀ (k : ℕ) (hk : k < L) (u : ChainDualSector L N ν c), 0 < u.1.bulk ⟨k, hk⟩ (speciesIdx a) →
      ∃ u' : ChainDualSector L N ν c, ReachablePosRate (multiChainDualSectorMatrix α β c) u u' ∧
        remCount u' < remCount u
  | 0, _, u, hpos => by
    change 0 < u.1.bulk 0 (speciesIdx a) at hpos
    let u' : ChainDualSector L N ν c := ⟨chainDualAbsorbLeft u.1 a,
      fun b ↦ (chainDualTotalSpeciesCount_chainDualAbsorbLeft u.1 a b).trans (u.2 b)⟩
    have hne : u ≠ u' := fun h ↦ by
      have hl := congrArg (fun w : ChainDualSector L N ν c ↦ w.1.left a) h
      simp [u', chainDualAbsorbLeft_of_pos hpos] at hl
    refine ⟨u', Relation.ReflTransGen.single ⟨hne, pos_multiChainDualSectorMatrix_of_jump hα hβ hne
      (Sum.inl a) rfl (mul_pos htot (Nat.cast_pos.mpr hpos))⟩, ?_⟩
    rw [remCount_eq_sub, remCount_eq_sub]
    refine sum_lt_sum (fun b _ ↦ ?_) ⟨a, mem_univ a, ?_⟩
    · by_cases hba : b = a <;> simp [u', chainDualAbsorbLeft_of_pos hpos, hba]; omega
    · have hc := u.2 a; rw [chainDualTotalSpeciesCount_apply] at hc
      have hle := single_le_sum (f := fun x : Fin L ↦ u.1.bulk x (speciesIdx a))
        (fun _ _ ↦ Nat.zero_le _) (mem_univ 0)
      simp only [u', chainDualAbsorbLeft_of_pos hpos, Function.update_self]; omega
  | k + 1, hk, u, hpos => by
    set x : Fin L := ⟨k, by omega⟩; set y : Fin L := ⟨k + 1, hk⟩
    by_cases hx : 0 < u.1.bulk x (speciesIdx a)
    · exact exists_reachable_left_lt hα hβ htot a k (by omega) u hx
    · obtain ⟨B, -, hxB⟩ := Finset.sum_pos_iff.mp (by
        rw [(u.1.bulk x).sum_count]
        exact lt_of_lt_of_le hpos (siteOccupation_le (u.1.bulk y) _) : 0 < ∑ B, u.1.bulk x B)
      let u₁ : ChainDualSector L N ν c := ⟨chainDualSwapSites u.1 x y B (speciesIdx a),
        fun b ↦ (chainDualTotalSpeciesCount_chainDualSwapSites hxB hpos b).trans (u.2 b)⟩
      have hxy : x ≠ y := fun h ↦ by have := congrArg Fin.val h; dsimp [x, y] at this; omega
      have hu₁_x : 0 < u₁.1.bulk x (speciesIdx a) := by
        rw [chainDualSwapSites_bulk, swapSites_left u.1.bulk hxy]; exact siteTransfer_pos hxB
      have hne : u ≠ u₁ := fun h ↦ by
        have hv := congrArg (fun w : ChainDualSector L N ν c ↦ w.1.bulk x (speciesIdx a)) h; omega
      obtain ⟨u', hr, hlt⟩ := exists_reachable_left_lt hα hβ htot a k (by omega) u₁ hu₁_x
      exact ⟨u', (Relation.ReflTransGen.single ⟨hne, pos_multiChainDualSectorMatrix_of_jump hα hβ
        hne (Sum.inr (Sum.inl (⟨k, by omega⟩, B, speciesIdx a))) rfl
        (mul_pos (Nat.cast_pos.mpr hxB) (Nat.cast_pos.mpr hpos))⟩).trans hr,
        hlt.trans_eq (remCount_swap u u₁ rfl)⟩

private lemma exists_reachable_right_lt {L N ν : ℕ} [NeZero L] [NeZero N] {α β : Fin N → ℝ}
    (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A) (htot : 0 < totalReservoirRate β)
    {c : Fin (N - 1) → ℕ} (a : Fin (N - 1)) :
    ∀ (d k : ℕ) (hk : k < L), L - 1 - k = d → ∀ (u : ChainDualSector L N ν c),
      0 < u.1.bulk ⟨k, hk⟩ (speciesIdx a) →
      ∃ u' : ChainDualSector L N ν c, ReachablePosRate (multiChainDualSectorMatrix α β c) u u' ∧
        remCount u' < remCount u
  | 0, k, hk, _, u, hpos => by
    obtain rfl : k = L - 1 := by omega
    let u' : ChainDualSector L N ν c := ⟨chainDualAbsorbRight u.1 a,
      fun b ↦ (chainDualTotalSpeciesCount_chainDualAbsorbRight u.1 a b).trans (u.2 b)⟩
    have hne : u ≠ u' := fun h ↦ by
      have hr := congrArg (fun w : ChainDualSector L N ν c ↦ w.1.right a) h
      simp [u', chainDualAbsorbRight_of_pos hpos] at hr
    refine ⟨u', Relation.ReflTransGen.single ⟨hne, pos_multiChainDualSectorMatrix_of_jump hα hβ hne
      (Sum.inr (Sum.inr a)) rfl (mul_pos htot (Nat.cast_pos.mpr hpos))⟩, ?_⟩
    rw [remCount_eq_sub, remCount_eq_sub]
    refine sum_lt_sum (fun b _ ↦ ?_) ⟨a, mem_univ a, ?_⟩
    · by_cases hba : b = a <;> simp [u', chainDualAbsorbRight_of_pos hpos, hba]; omega
    · have hc := u.2 a; rw [chainDualTotalSpeciesCount_apply] at hc
      have hle := single_le_sum (f := fun x : Fin L ↦ u.1.bulk x (speciesIdx a))
        (fun _ _ ↦ Nat.zero_le _) (mem_univ ⟨L - 1, hk⟩)
      simp only [u', chainDualAbsorbRight_of_pos hpos, Function.update_self]; omega
  | d + 1, k, hk, _, u, hpos => by
    have hk1 : k + 1 < L := by omega
    set x : Fin L := ⟨k, hk⟩; set y : Fin L := ⟨k + 1, hk1⟩
    by_cases hy : 0 < u.1.bulk y (speciesIdx a)
    · exact exists_reachable_right_lt hα hβ htot a d (k + 1) hk1 (by omega) u hy
    · obtain ⟨B, -, hyB⟩ := Finset.sum_pos_iff.mp (by
        rw [(u.1.bulk y).sum_count]
        exact lt_of_lt_of_le hpos (siteOccupation_le (u.1.bulk x) _) : 0 < ∑ B, u.1.bulk y B)
      let u₁ : ChainDualSector L N ν c := ⟨chainDualSwapSites u.1 x y (speciesIdx a) B,
        fun b ↦ (chainDualTotalSpeciesCount_chainDualSwapSites hpos hyB b).trans (u.2 b)⟩
      have hxy : x ≠ y := fun h ↦ by have := congrArg Fin.val h; dsimp [x, y] at this; omega
      have hu₁_y : 0 < u₁.1.bulk y (speciesIdx a) := by
        rw [chainDualSwapSites_bulk, swapSites_right u.1.bulk hxy]; exact siteTransfer_pos hyB
      have hne : u ≠ u₁ := fun h ↦ by
        have hv := congrArg (fun w : ChainDualSector L N ν c ↦ w.1.bulk y (speciesIdx a)) h; omega
      obtain ⟨u', hr, hlt⟩ :=
        exists_reachable_right_lt hα hβ htot a d (k + 1) hk1 (by omega) u₁ hu₁_y
      exact ⟨u', (Relation.ReflTransGen.single ⟨hne, pos_multiChainDualSectorMatrix_of_jump hα hβ
        hne (Sum.inr (Sum.inl (⟨k, by omega⟩, speciesIdx a, B))) rfl
        (mul_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr hyB))⟩).trans hr,
        hlt.trans_eq (remCount_swap u u₁ rfl)⟩

/-- Positive-rate reachability of `multiChainDualSectorAbsorbingFinset` from every initial state in
`ChainDualSector L N ν c` whenever at least one boundary reservoir is active. -/
theorem exists_reachablePosRate_multiChainDualSectorAbsorbingFinset {L N ν : ℕ}
    [NeZero L] [NeZero N] {α β : Fin N → ℝ}
    (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (hact : 0 < totalReservoirRate α ∨ 0 < totalReservoirRate β)
    {c : Fin (N - 1) → ℕ} (u : ChainDualSector L N ν c) :
    ∃ v ∈ multiChainDualSectorAbsorbingFinset L N ν c,
      ReachablePosRate (multiChainDualSectorMatrix α β c) u v := by
  suffices ∀ K : ℕ, ∀ u : ChainDualSector L N ν c, remCount u ≤ K →
      ∃ v ∈ multiChainDualSectorAbsorbingFinset L N ν c,
        ReachablePosRate (multiChainDualSectorMatrix α β c) u v from this (remCount u) u le_rfl
  intro K; induction K with
  | zero =>
    intro u hK; have h0 := Nat.eq_zero_of_le_zero hK
    refine ⟨u, (mem_multiChainDualSectorAbsorbingFinset_iff u).mpr
      ((isChainDualAbsorbed_iff u.1).mpr fun x a ↦ ?_), Relation.ReflTransGen.refl⟩
    have ha := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp h0 a (mem_univ a)
    exact (sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp ha x (mem_univ x)
  | succ K ih =>
    intro u hK; by_cases hpos : 0 < remCount u
    · obtain ⟨a, -, ha⟩ := Finset.sum_pos_iff.mp hpos
      obtain ⟨y, -, hya⟩ := Finset.sum_pos_iff.mp ha
      obtain ⟨u', hstep, hlt⟩ := hact.elim
        (fun hαp ↦ exists_reachable_left_lt hα hβ hαp a y.1 y.2 u hya)
        (fun hβp ↦ exists_reachable_right_lt hα hβ hβp a (L - 1 - y.1) y.1 y.2 rfl u hya)
      obtain ⟨v, hv, hv_reach⟩ := ih u' (Nat.le_of_lt_succ (hlt.trans_le hK))
      exact ⟨v, hv, hstep.trans hv_reach⟩
    · exact ih u ((Nat.eq_zero_of_not_pos hpos) ▸ Nat.zero_le K)

/-- Absorbed chain dual configuration in sector `c` with `t a` particles at extra-site `0` and
`c a - t a` at extra-site `L + 1`. -/
def multiChainAbsorbedSector (L N ν : ℕ) [NeZero N] {c t : Fin (N - 1) → ℕ}
    (ht : ∀ a : Fin (N - 1), t a ≤ c a) : ChainDualSector L N ν c :=
  ⟨⟨t, fun _ ↦ allHolesOccupation N ν, fun a ↦ c a - t a⟩, fun a ↦ by
    have := ht a; simp [chainDualTotalSpeciesCount_apply]; omega⟩

@[simp, grind =] theorem multiChainAbsorbedSector_val {L N ν : ℕ} [NeZero N]
    {c t : Fin (N - 1) → ℕ} (ht : ∀ a : Fin (N - 1), t a ≤ c a) :
    (multiChainAbsorbedSector L N ν ht).1 =
      ⟨t, fun _ ↦ allHolesOccupation N ν, fun a ↦ c a - t a⟩ := by rfl

theorem multiChainAbsorbedSector_isChainDualAbsorbed {L N ν : ℕ} [NeZero N]
    {c t : Fin (N - 1) → ℕ} (ht : ∀ a : Fin (N - 1), t a ≤ c a) :
    IsChainDualAbsorbed (multiChainAbsorbedSector L N ν ht).1 := by
  rw [isChainDualAbsorbed_iff]; intro _ _; simp [speciesIdx_ne_holeIdx]

theorem multiChainAbsorbedSector_mem_absorbing {L N ν : ℕ} [NeZero N] {c t : Fin (N - 1) → ℕ}
    (ht : ∀ a : Fin (N - 1), t a ≤ c a) :
    multiChainAbsorbedSector L N ν ht ∈ multiChainDualSectorAbsorbingFinset L N ν c :=
  (mem_multiChainDualSectorAbsorbingFinset_iff _).mpr
    (multiChainAbsorbedSector_isChainDualAbsorbed ht)

private lemma multiChainAbsorbedSector_congr {L N ν : ℕ} [NeZero N] {c t₁ t₂ : Fin (N - 1) → ℕ}
    (h : t₁ = t₂) (h₁ : ∀ a, t₁ a ≤ c a) (h₂ : ∀ a, t₂ a ≤ c a) :
    multiChainAbsorbedSector L N ν h₁ = multiChainAbsorbedSector L N ν h₂ := by subst h; rfl

private lemma eq_multiChainAbsorbedSector_of_mem {L N ν : ℕ} [NeZero N] {c : Fin (N - 1) → ℕ}
    {v : ChainDualSector L N ν c} (hv : v ∈ multiChainDualSectorAbsorbingFinset L N ν c) :
    ∃ hle : ∀ a : Fin (N - 1), v.1.left a ≤ c a, multiChainAbsorbedSector L N ν hle = v := by
  have hsp := (isChainDualAbsorbed_iff v.1).mp
    ((mem_multiChainDualSectorAbsorbingFinset_iff v).mp hv)
  have hc : ∀ a, v.1.left a + v.1.right a = c a := fun a ↦ by
    simpa [chainDualTotalSpeciesCount_apply, hsp] using v.2 a
  refine ⟨fun a ↦ by have := hc a; omega, Subtype.ext (ChainDualConfig.ext rfl
    (funext fun x ↦ ((siteOccupation_eq_allHolesOccupation_iff _).mpr (hsp x)).symm)
    (funext fun a ↦ by have := hc a; dsimp [multiChainAbsorbedSector]; omega))⟩

/-- Asymptotic absorption probability $\mathcal{P}(t_1, \dots, t_{N-1})$ of boundary split `t`. -/
noncomputable def multiChainAbsorbProb {L N ν : ℕ} [NeZero L] [NeZero N] (α β : Fin N → ℝ)
    {c : Fin (N - 1) → ℕ} (u₀ : ChainDualSector L N ν c) (t : Fin (N - 1) → ℕ) : ℝ :=
  if ht : ∀ a : Fin (N - 1), t a ≤ c a then
    absorbingLimitProb (multiChainDualSectorMatrix α β c) u₀ (multiChainAbsorbedSector L N ν ht)
  else 0

theorem multiChainAbsorbProb_def {L N ν : ℕ} [NeZero L] [NeZero N] (α β : Fin N → ℝ)
    {c : Fin (N - 1) → ℕ} (u₀ : ChainDualSector L N ν c) :
    multiChainAbsorbProb α β u₀ = fun t ↦ if ht : ∀ a : Fin (N - 1), t a ≤ c a then
      absorbingLimitProb (multiChainDualSectorMatrix α β c) u₀
        (multiChainAbsorbedSector L N ν ht) else 0 := by rfl

@[simp, grind =] theorem multiChainAbsorbProb_of_le {L N ν : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) {c : Fin (N - 1) → ℕ} (u₀ : ChainDualSector L N ν c)
    {t : Fin (N - 1) → ℕ} (ht : ∀ a : Fin (N - 1), t a ≤ c a) :
    multiChainAbsorbProb α β u₀ t =
      absorbingLimitProb (multiChainDualSectorMatrix α β c) u₀
        (multiChainAbsorbedSector L N ν ht) := by simp [multiChainAbsorbProb, ht]

private lemma chain_stirringNESS_duality_sum {L N ν : ℕ} [NeZero L] [NeZero N] (hL : 2 ≤ L)
    {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (hact : 0 < totalReservoirRate α ∨ 0 < totalReservoirRate β)
    (n₀ : StirringConfig (Fin L) N ν) {c : Fin (N - 1) → ℕ} (u₀ : ChainDualSector L N ν c) :
    ∑ n : StirringConfig (Fin L) N ν,
        stirringNESS (chainGraph L) (chainConductance L)
          (chainBoundaryCoupling L) (chainReservoirRates α β) n *
          chainDualityFunc (fun a ↦ reservoirDensity α (speciesIdx a))
            (fun a ↦ reservoirDensity β (speciesIdx a)) n u₀.1 =
      ∑ v ∈ multiChainDualSectorAbsorbingFinset L N ν c,
        absorbingLimitProb (multiChainDualSectorMatrix α β c) u₀ v *
          chainDualityFunc (fun a ↦ reservoirDensity α (speciesIdx a))
            (fun a ↦ reservoirDensity β (speciesIdx a)) n₀ v.1 := by
  have hα_chain : ∀ (x : Fin L) (A : Fin N), 0 ≤ chainReservoirRates α β x A := fun x A ↦ by
    rw [chainReservoirRates_apply]; split_ifs; exacts [hα A, hβ A, le_rfl]
  have hΓ : ∀ x : Fin L, 0 ≤ chainBoundaryCoupling L x := fun x ↦ by
    rw [chainBoundaryCoupling_apply]; split_ifs <;> norm_num
  have hex : ∃ x₀ : Fin L, 0 < chainBoundaryCoupling L x₀ ∧
      0 < totalReservoirRate (chainReservoirRates α β x₀) := by
    rcases hact with hαp | hβp
    · exact ⟨⟨0, by omega⟩, by simp, by rwa [chainReservoirRates_zero hL α β]⟩
    · refine ⟨⟨L - 1, by omega⟩, ?_, by rwa [chainReservoirRates_last hL α β]⟩
      rw [chainBoundaryCoupling_apply]; simp [show (L - 1) + 1 = L by omega]
  simpa only [multiChainSectorDualityMatrix_apply] using
    stirringNESS_duality_eq_sum_absorbingLimitProb connected_chainGraph
      (fun _ _ ↦ by simp : ∀ e ∈ (chainGraph L).edgeFinset, 0 < chainConductance L e) hΓ hα_chain
      hex (isDualOperator_multiChainDualSectorMatrix hL hα hβ c) n₀ u₀
      (isMarkovGenerator_multiChainDualSectorMatrix hα hβ c)
      (fun (v : ChainDualSector L N ν c) hv w ↦
        multiChainDualSectorMatrix_eq_zero_of_mem_absorbing α β hv w)
      (exists_reachablePosRate_multiChainDualSectorAbsorbingFinset hα hβ hact)

/-- Stationary NESS expectation of `chainDualityFunc` on the multi-occupancy open chain (`L ≥ 2`)
expanded over species-count splits `t : Fin (N - 1) → ℕ` with `∀ a, t a ≤ c a`. -/
theorem multiChainNESS_duality_eq_sum_multiChainAbsorbProb {L N ν : ℕ} [NeZero L] [NeZero N]
    (hL : 2 ≤ L) {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (hact : 0 < totalReservoirRate α ∨ 0 < totalReservoirRate β)
    {c : Fin (N - 1) → ℕ} (u₀ : ChainDualSector L N ν c) :
    ∑ n : StirringConfig (Fin L) N ν,
        stirringNESS (chainGraph L) (chainConductance L)
          (chainBoundaryCoupling L) (chainReservoirRates α β) n *
          chainDualityFunc (fun a ↦ reservoirDensity α (speciesIdx a))
            (fun a ↦ reservoirDensity β (speciesIdx a)) n u₀.1 =
      ∑ t ∈ Fintype.piFinset (fun a : Fin (N - 1) ↦ range (c a + 1)),
        multiChainAbsorbProb α β u₀ t * ∏ a : Fin (N - 1),
          reservoirDensity α (speciesIdx a) ^ t a *
            reservoirDensity β (speciesIdx a) ^ (c a - t a) := by
  let n₀ : StirringConfig (Fin L) N ν := fun _ ↦ allHolesOccupation N ν
  rw [chain_stirringNESS_duality_sum hL hα hβ hact n₀ u₀]
  refine Finset.sum_bij (fun (v : ChainDualSector L N ν c) _ ↦ v.1.left) ?_ ?_ ?_ ?_
  · intro v hv; obtain ⟨hle, _⟩ := eq_multiChainAbsorbedSector_of_mem hv
    exact Fintype.mem_piFinset.mpr fun a ↦ mem_range.mpr (Nat.lt_succ_of_le (hle a))
  · intro v₁ hv₁ v₂ hv₂ hleft
    obtain ⟨hle₁, heq₁⟩ := eq_multiChainAbsorbedSector_of_mem hv₁
    obtain ⟨hle₂, heq₂⟩ := eq_multiChainAbsorbedSector_of_mem hv₂
    exact heq₁.symm.trans ((multiChainAbsorbedSector_congr hleft hle₁ hle₂).trans heq₂)
  · intro t ht
    have hle : ∀ a : Fin (N - 1), t a ≤ c a := fun a ↦
      Nat.lt_succ_iff.mp (mem_range.mp (Fintype.mem_piFinset.mp ht a))
    exact ⟨multiChainAbsorbedSector L N ν hle, multiChainAbsorbedSector_mem_absorbing hle, rfl⟩
  · intro v hv; obtain ⟨hle, heq⟩ := eq_multiChainAbsorbedSector_of_mem hv
    rw [multiChainAbsorbProb_of_le _ _ _ hle, heq, ← heq,
      chainDualityFunc_of_isChainDualAbsorbed _ _ n₀
        (multiChainAbsorbedSector_isChainDualAbsorbed hle), ← prod_mul_distrib]; rfl

/-! ### 3. Planted multi-point dual configurations and $C(\nu, m) = \nu^m$ -/

/-- Single-site occupation vector with one particle of species `a` and `ν - 1` holes (`ν ≥ 1`). -/
def multiPlantedSingleOccupation {N ν : ℕ} [NeZero N] (hν : 1 ≤ ν) (a : Fin (N - 1)) :
    SiteOccupation N ν where
  count A := if A = speciesIdx a then 1 else if A = holeIdx N then ν - 1 else 0
  sum_count := by
    rw [sum_fin_eq_sum_speciesIdx_add_holeIdx]
    simp only [speciesIdx_injective.eq_iff, speciesIdx_ne_holeIdx, holeIdx_ne_speciesIdx,
      ↓reduceIte, sum_ite_eq', mem_univ]; omega

@[simp, grind =] theorem multiPlantedSingleOccupation_species {N ν : ℕ} [NeZero N] (hν : 1 ≤ ν)
    (a b : Fin (N - 1)) :
    multiPlantedSingleOccupation hν a (speciesIdx b) = if b = a then 1 else 0 := by
  simp [multiPlantedSingleOccupation, speciesIdx_injective.eq_iff, speciesIdx_ne_holeIdx]

@[simp, grind =] theorem multiPlantedSingleOccupation_hole {N ν : ℕ} [NeZero N] (hν : 1 ≤ ν)
    (a : Fin (N - 1)) : multiPlantedSingleOccupation hν a (holeIdx N) = ν - 1 := by
  simp [multiPlantedSingleOccupation, holeIdx_ne_speciesIdx]

theorem multiPlantedSingleOccupation_dualityFactor {N ν : ℕ} [NeZero N] (hν : 1 ≤ ν)
    (nx : SiteOccupation N ν) (a : Fin (N - 1)) :
    singleSiteDualityFactor nx (multiPlantedSingleOccupation hν a) =
      (nx (speciesIdx a) : ℝ) / (ν : ℝ) := by
  rw [singleSiteDualityFactor_apply]
  have hfac : (((ν - 1).factorial : ℝ) / (ν.factorial : ℝ)) = 1 / (ν : ℝ) := by
    rcases ν with _ | k; · omega
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    have : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [show (∑ b : Fin (N - 1), multiPlantedSingleOccupation hν a (speciesIdx b)) = 1 by simp, hfac,
    Fintype.prod_eq_single a (fun b hb ↦ by simp [hb]), multiPlantedSingleOccupation_species,
    ite_pos rfl, Nat.descFactorial_one]; ring

/-- Planted $m$-particle chain dual configuration $\boldsymbol{\xi} = \sum_{k=1}^m
\boldsymbol{\delta}_{a_k}^{x_k}$ with zero extra-site counts. -/
noncomputable def multiPlantedChainDualConfig {L N ν m : ℕ} [NeZero N] (hν : 1 ≤ ν)
    (x : Fin m → Fin L) (a : Fin m → Fin (N - 1)) : ChainDualConfig L N ν :=
  ⟨0, fun z ↦ if h : ∃ k : Fin m, x k = z then
    multiPlantedSingleOccupation hν (a (Classical.choose h)) else allHolesOccupation N ν, 0⟩

@[simp] theorem multiPlantedChainDualConfig_left {L N ν m : ℕ} [NeZero N] (hν : 1 ≤ ν)
    (x : Fin m → Fin L) (a : Fin m → Fin (N - 1)) :
    (multiPlantedChainDualConfig hν x a).left = 0 := by rfl

@[simp] theorem multiPlantedChainDualConfig_right {L N ν m : ℕ} [NeZero N] (hν : 1 ≤ ν)
    (x : Fin m → Fin L) (a : Fin m → Fin (N - 1)) :
    (multiPlantedChainDualConfig hν x a).right = 0 := by rfl

@[simp] theorem multiPlantedChainDualConfig_bulk_at {L N ν m : ℕ} [NeZero N] (hν : 1 ≤ ν)
    {x : Fin m → Fin L} (hx : Function.Injective x) (a : Fin m → Fin (N - 1)) (k : Fin m) :
    (multiPlantedChainDualConfig hν x a).bulk (x k) = multiPlantedSingleOccupation hν (a k) := by
  dsimp only [multiPlantedChainDualConfig]; split_ifs with h
  · exact congrArg (multiPlantedSingleOccupation hν ∘ a) (hx (Classical.choose_spec h))
  · exact (h ⟨k, rfl⟩).elim

@[simp] theorem multiPlantedChainDualConfig_bulk_of_forall_ne {L N ν m : ℕ} [NeZero N] (hν : 1 ≤ ν)
    (x : Fin m → Fin L) (a : Fin m → Fin (N - 1)) {z : Fin L} (hz : ∀ k : Fin m, x k ≠ z) :
    (multiPlantedChainDualConfig hν x a).bulk z = allHolesOccupation N ν := by
  dsimp only [multiPlantedChainDualConfig]; split_ifs with h
  · exact (hz _ (Classical.choose_spec h)).elim
  · rfl

/-- Evaluation of `chainDualityFunc` on `multiPlantedChainDualConfig` for pairwise distinct sites,
identifying $C(\nu, m) = \nu^m$. -/
theorem chainDualityFunc_multiPlantedChainDualConfig {L N ν m : ℕ} [NeZero N] (hν : 1 ≤ ν)
    (ρLeft ρRight : Fin (N - 1) → ℝ) {x : Fin m → Fin L} (hx : Function.Injective x)
    (a : Fin m → Fin (N - 1)) (n : StirringConfig (Fin L) N ν) :
    chainDualityFunc ρLeft ρRight n (multiPlantedChainDualConfig hν x a) =
      (∏ k : Fin m, (n (x k) (speciesIdx (a k)) : ℝ)) / (ν : ℝ) ^ m := by
  rw [chainDualityFunc_apply, multiPlantedChainDualConfig_left, multiPlantedChainDualConfig_right]
  simp only [Pi.zero_apply, pow_zero, prod_const_one, one_mul, mul_one]
  rw [← prod_subset (subset_univ (univ.image x)) (fun z _ hz ↦ by
      rw [multiPlantedChainDualConfig_bulk_of_forall_ne hν x a
        (fun k hk ↦ hz (mem_image.mpr ⟨k, mem_univ k, hk⟩)),
        singleSiteDualityFactor_allHolesOccupation]),
    prod_image hx.injOn, show (∏ k : Fin m, singleSiteDualityFactor (n (x k))
      ((multiPlantedChainDualConfig hν x a).bulk (x k))) =
      ∏ k : Fin m, ((n (x k) (speciesIdx (a k)) : ℝ) / (ν : ℝ)) from prod_congr rfl fun k _ ↦ by
        rw [multiPlantedChainDualConfig_bulk_at hν hx a k,
          multiPlantedSingleOccupation_dualityFactor],
    Finset.prod_div_distrib, prod_const, card_fin]

/-- Total count $|\xi_b| = \#\{k : a_k = b\}$ of species `b` in a planted $m$-point tuple `a`. -/
def multiPlantedSpeciesCount {N m : ℕ} (a : Fin m → Fin (N - 1)) (b : Fin (N - 1)) : ℕ :=
  (univ.filter fun k : Fin m ↦ a k = b).card

@[simp, grind =] theorem multiPlantedSpeciesCount_apply {N m : ℕ} (a : Fin m → Fin (N - 1))
    (b : Fin (N - 1)) : multiPlantedSpeciesCount a b = (univ.filter fun k ↦ a k = b).card := by
  rfl

/-- Sector element of `multiPlantedChainDualConfig` for pairwise distinct sites `x`. -/
noncomputable def multiPlantedChainDualSector {L N ν m : ℕ} [NeZero N] (hν : 1 ≤ ν)
    {x : Fin m → Fin L} (hx : Function.Injective x) (a : Fin m → Fin (N - 1)) :
    ChainDualSector L N ν (multiPlantedSpeciesCount a) :=
  ⟨multiPlantedChainDualConfig hν x a, fun b ↦ by
    rw [chainDualTotalSpeciesCount_apply, multiPlantedChainDualConfig_left,
      multiPlantedChainDualConfig_right]
    simp only [Pi.zero_apply, zero_add, add_zero]
    rw [← sum_subset (subset_univ (univ.image x)) (fun z _ hz ↦ by
        rw [multiPlantedChainDualConfig_bulk_of_forall_ne hν x a
          (fun k hk ↦ hz (mem_image.mpr ⟨k, mem_univ k, hk⟩)), allHolesOccupation_apply]
        simp [speciesIdx_ne_holeIdx]),
      sum_image hx.injOn]
    calc ∑ k : Fin m, (multiPlantedChainDualConfig hν x a).bulk (x k) (speciesIdx b)
        = ∑ k : Fin m, if a k = b then 1 else 0 := sum_congr rfl fun k _ ↦ by
          rw [multiPlantedChainDualConfig_bulk_at hν hx a k, multiPlantedSingleOccupation_species]
          simp [eq_comm]
      _ = multiPlantedSpeciesCount a b := by simp [multiPlantedSpeciesCount_apply]⟩

@[simp] theorem multiPlantedChainDualSector_val {L N ν m : ℕ} [NeZero N] (hν : 1 ≤ ν)
    {x : Fin m → Fin L} (hx : Function.Injective x) (a : Fin m → Fin (N - 1)) :
    (multiPlantedChainDualSector hν hx a).1 = multiPlantedChainDualConfig hν x a := by rfl

/-- Multi-point steady-state correlation identity on the $\nu \ge 1$ open chain. -/
theorem multiPlantedNESS_correlation_eq_sum_multiChainAbsorbProb {L N ν m : ℕ}
    [NeZero L] [NeZero N] (hL : 2 ≤ L) (hν : 1 ≤ ν)
    {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (hact : 0 < totalReservoirRate α ∨ 0 < totalReservoirRate β)
    {x : Fin m → Fin L} (hx : Function.Injective x) (a : Fin m → Fin (N - 1)) :
    (∑ n : StirringConfig (Fin L) N ν,
        stirringNESS (chainGraph L) (chainConductance L)
          (chainBoundaryCoupling L) (chainReservoirRates α β) n *
          ∏ k : Fin m, (n (x k) (speciesIdx (a k)) : ℝ)) / (ν : ℝ) ^ m =
      ∑ t ∈ Fintype.piFinset (fun b : Fin (N - 1) ↦ range (multiPlantedSpeciesCount a b + 1)),
        multiChainAbsorbProb α β (multiPlantedChainDualSector hν hx a) t *
          ∏ b : Fin (N - 1), reservoirDensity α (speciesIdx b) ^ t b *
            reservoirDensity β (speciesIdx b) ^ (multiPlantedSpeciesCount a b - t b) := by
  rw [← multiChainNESS_duality_eq_sum_multiChainAbsorbProb hL hα hβ hact
    (multiPlantedChainDualSector hν hx a), sum_div]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [multiPlantedChainDualSector_val, chainDualityFunc_multiPlantedChainDualConfig hν _ _ hx a n,
    mul_div_assoc]

/-! ### 4. Single-particle dual configuration and one-point NESS correlations -/

/-- Single-particle chain dual configuration $\boldsymbol{\delta}_a^x \in \widetilde{\Omega}_L$. -/
def singleParticleChainDualConfig {L N ν : ℕ} [NeZero N] (hν : 1 ≤ ν) (x : Fin L)
    (a : Fin (N - 1)) : ChainDualConfig L N ν :=
  ⟨0, Function.update (fun _ ↦ allHolesOccupation N ν) x (multiPlantedSingleOccupation hν a), 0⟩

@[simp, grind =] theorem singleParticleChainDualConfig_left {L N ν : ℕ} [NeZero N] (hν : 1 ≤ ν)
    (x : Fin L) (a : Fin (N - 1)) : (singleParticleChainDualConfig hν x a).left = 0 := by rfl

@[simp, grind =] theorem singleParticleChainDualConfig_bulk {L N ν : ℕ} [NeZero N] (hν : 1 ≤ ν)
    (x : Fin L) (a : Fin (N - 1)) : (singleParticleChainDualConfig hν x a).bulk =
      Function.update (fun _ ↦ allHolesOccupation N ν) x (multiPlantedSingleOccupation hν a) := by
  rfl

@[simp, grind =] theorem singleParticleChainDualConfig_right {L N ν : ℕ} [NeZero N] (hν : 1 ≤ ν)
    (x : Fin L) (a : Fin (N - 1)) : (singleParticleChainDualConfig hν x a).right = 0 := by rfl

/-- Single-particle duality identity $D(\mathbf{n}, \boldsymbol{\delta}_a^x) = n_a^x / \nu$. -/
theorem singleParticleChainDualConfig_duality_eq {L N ν : ℕ} [NeZero N] (hν : 1 ≤ ν)
    (ρLeft ρRight : Fin (N - 1) → ℝ) (x : Fin L) (a : Fin (N - 1))
    (n : StirringConfig (Fin L) N ν) :
    chainDualityFunc ρLeft ρRight n (singleParticleChainDualConfig hν x a) =
      (n x (speciesIdx a) : ℝ) / (ν : ℝ) := by
  rw [chainDualityFunc_apply]
  simp only [singleParticleChainDualConfig_left, singleParticleChainDualConfig_bulk,
    singleParticleChainDualConfig_right, Pi.zero_apply, pow_zero, prod_const_one, one_mul, mul_one]
  rw [Fintype.prod_eq_single x (fun z hz ↦ by simp [hz]), Function.update_self,
    multiPlantedSingleOccupation_dualityFactor]

/-- Rescaled single-particle duality $\nu D(\mathbf{n}, \boldsymbol{\delta}_a^x) = n_a^x$. -/
theorem singleParticleChainDualConfig_mul_duality_eq {L N ν : ℕ} [NeZero N] (hν : 1 ≤ ν)
    (ρLeft ρRight : Fin (N - 1) → ℝ) (x : Fin L) (a : Fin (N - 1))
    (n : StirringConfig (Fin L) N ν) :
    (ν : ℝ) * chainDualityFunc ρLeft ρRight n (singleParticleChainDualConfig hν x a) =
      (n x (speciesIdx a) : ℝ) := by
  rw [singleParticleChainDualConfig_duality_eq, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- Sector element of $\boldsymbol{\delta}_a^x$ in `ChainDualSector L N ν (Pi.single a 1)`. -/
def singleParticleChainDualSector {L N ν : ℕ} [NeZero N] (hν : 1 ≤ ν) (x : Fin L)
    (a : Fin (N - 1)) : ChainDualSector L N ν (Pi.single a 1) :=
  ⟨singleParticleChainDualConfig hν x a, fun b ↦ by
    rw [chainDualTotalSpeciesCount_apply]
    simp only [singleParticleChainDualConfig_left, singleParticleChainDualConfig_bulk,
      singleParticleChainDualConfig_right, Pi.zero_apply, zero_add, add_zero]
    rw [Fintype.sum_eq_single x (fun z hz ↦ by simp [hz, speciesIdx_ne_holeIdx]),
      Function.update_self, multiPlantedSingleOccupation_species, Pi.single_apply]⟩

@[simp] theorem singleParticleChainDualSector_val {L N ν : ℕ} [NeZero N] (hν : 1 ≤ ν) (x : Fin L)
    (a : Fin (N - 1)) :
    (singleParticleChainDualSector hν x a).1 = singleParticleChainDualConfig hν x a := by rfl

/-- Left-absorbed state $\boldsymbol{\delta}_a^0$ in `ChainDualSector L N ν (Pi.single a 1)`. -/
def singleParticleChainDualAbsorbedLeft (L N ν : ℕ) [NeZero N] (a : Fin (N - 1)) :
    ChainDualSector L N ν (Pi.single a 1) :=
  multiChainAbsorbedSector L N ν (c := Pi.single a 1) (t := Pi.single a 1) (fun _ ↦ le_rfl)

theorem singleParticleChainDualAbsorbedLeft_def (L N ν : ℕ) [NeZero N] (a : Fin (N - 1)) :
    singleParticleChainDualAbsorbedLeft L N ν a =
      multiChainAbsorbedSector L N ν (c := Pi.single a 1) (t := Pi.single a 1) (fun _ ↦ le_rfl) :=
  by rfl

/-- Right-absorbed state $\boldsymbol{\delta}_a^{L+1}$ in
`ChainDualSector L N ν (Pi.single a 1)`. -/
def singleParticleChainDualAbsorbedRight (L N ν : ℕ) [NeZero N] (a : Fin (N - 1)) :
    ChainDualSector L N ν (Pi.single a 1) :=
  multiChainAbsorbedSector L N ν (c := Pi.single a 1) (t := 0) (fun _ ↦ Nat.zero_le _)

theorem singleParticleChainDualAbsorbedRight_def (L N ν : ℕ) [NeZero N] (a : Fin (N - 1)) :
    singleParticleChainDualAbsorbedRight L N ν a =
      multiChainAbsorbedSector L N ν (c := Pi.single a 1) (t := 0) (fun _ ↦ Nat.zero_le _) := by
  rfl

private lemma singleParticleChainDualAbsorbedLeft_ne_right {L N ν : ℕ} [NeZero N]
    (a : Fin (N - 1)) : singleParticleChainDualAbsorbedLeft L N ν a ≠
      singleParticleChainDualAbsorbedRight L N ν a := fun h ↦ by
  have hl := congrArg (fun u : ChainDualSector L N ν (Pi.single a 1) ↦ u.1.left a) h
  simp [singleParticleChainDualAbsorbedLeft, singleParticleChainDualAbsorbedRight] at hl

private lemma multiChainDualSectorAbsorbingFinset_single_eq {L N ν : ℕ} [NeZero N]
    (a : Fin (N - 1)) : multiChainDualSectorAbsorbingFinset L N ν (Pi.single a 1) =
      {singleParticleChainDualAbsorbedLeft L N ν a,
        singleParticleChainDualAbsorbedRight L N ν a} := by
  ext v; simp only [mem_insert, mem_singleton]; refine ⟨fun hv ↦ ?_, ?_⟩
  · obtain ⟨hle, heq⟩ := eq_multiChainAbsorbedSector_of_mem hv
    have ha := hle a; rw [Pi.single_eq_same] at ha
    rcases (by omega : v.1.left a = 1 ∨ v.1.left a = 0) with h1 | h0
    · left; refine heq.symm.trans (multiChainAbsorbedSector_congr (funext fun b ↦ ?_) hle _)
      rcases eq_or_ne b a with rfl | hb; · simpa using h1
      rw [Pi.single_eq_of_ne hb]
      exact Nat.eq_zero_of_le_zero ((hle b).trans_eq (Pi.single_eq_of_ne hb 1))
    · right; refine heq.symm.trans (multiChainAbsorbedSector_congr (funext fun b ↦ ?_) hle _)
      rcases eq_or_ne b a with rfl | hb; · exact h0
      exact Nat.eq_zero_of_le_zero ((hle b).trans_eq (Pi.single_eq_of_ne hb 1))
  · rintro (rfl | rfl) <;> exact multiChainAbsorbedSector_mem_absorbing _

/-- Left absorption probability $\mathcal{P}(1, \boldsymbol{\delta}_a^x)$ for a single particle. -/
noncomputable def multiOnePointAbsorbLeftProb {L N ν : ℕ} [NeZero L] [NeZero N] (hν : 1 ≤ ν)
    (α β : Fin N → ℝ) (x : Fin L) (a : Fin (N - 1)) : ℝ :=
  absorbingLimitProb (multiChainDualSectorMatrix α β (Pi.single a 1))
    (singleParticleChainDualSector hν x a) (singleParticleChainDualAbsorbedLeft L N ν a)

theorem multiOnePointAbsorbLeftProb_def {L N ν : ℕ} [NeZero L] [NeZero N] (hν : 1 ≤ ν)
    (α β : Fin N → ℝ) (x : Fin L) (a : Fin (N - 1)) :
    multiOnePointAbsorbLeftProb hν α β x a =
      absorbingLimitProb (multiChainDualSectorMatrix α β (Pi.single a 1))
        (singleParticleChainDualSector hν x a) (singleParticleChainDualAbsorbedLeft L N ν a) := by
  rfl

/-- Right absorption probability $\mathcal{P}(0, \boldsymbol{\delta}_a^x)$ for a single particle. -/
noncomputable def multiOnePointAbsorbRightProb {L N ν : ℕ} [NeZero L] [NeZero N] (hν : 1 ≤ ν)
    (α β : Fin N → ℝ) (x : Fin L) (a : Fin (N - 1)) : ℝ :=
  absorbingLimitProb (multiChainDualSectorMatrix α β (Pi.single a 1))
    (singleParticleChainDualSector hν x a) (singleParticleChainDualAbsorbedRight L N ν a)

theorem multiOnePointAbsorbRightProb_def {L N ν : ℕ} [NeZero L] [NeZero N] (hν : 1 ≤ ν)
    (α β : Fin N → ℝ) (x : Fin L) (a : Fin (N - 1)) :
    multiOnePointAbsorbRightProb hν α β x a =
      absorbingLimitProb (multiChainDualSectorMatrix α β (Pi.single a 1))
        (singleParticleChainDualSector hν x a) (singleParticleChainDualAbsorbedRight L N ν a) := by
  rfl

/-- Absorption probability conservation $\mathcal{P}(1, \boldsymbol{\delta}_a^x) +
\mathcal{P}(0, \boldsymbol{\delta}_a^x) = 1$ when at least one reservoir is active. -/
theorem multiOnePointAbsorbLeftProb_add_rightProb {L N ν : ℕ} [NeZero L] [NeZero N] (hν : 1 ≤ ν)
    {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (hact : 0 < totalReservoirRate α ∨ 0 < totalReservoirRate β) (x : Fin L) (a : Fin (N - 1)) :
    multiOnePointAbsorbLeftProb hν α β x a + multiOnePointAbsorbRightProb hν α β x a = 1 := by
  have hQ := isMarkovGenerator_multiChainDualSectorMatrix (L := L) (ν := ν) hα hβ (Pi.single a 1)
  have hAbs : ∀ v ∈ multiChainDualSectorAbsorbingFinset L N ν (Pi.single a 1),
      ∀ w, multiChainDualSectorMatrix α β (Pi.single a 1) v w = 0 :=
    fun v hv w ↦ multiChainDualSectorMatrix_eq_zero_of_mem_absorbing α β hv w
  have hReach := exists_reachablePosRate_multiChainDualSectorAbsorbingFinset
    (L := L) (ν := ν) (c := Pi.single a 1) hα hβ hact
  have hsum := (isProbDist_absorbingLimitProb hQ hAbs hReach
    (singleParticleChainDualSector hν x a)).sum_eq_one
  rwa [← sum_subset (subset_univ (multiChainDualSectorAbsorbingFinset L N ν (Pi.single a 1)))
    (fun v _ hv ↦ absorbingLimitProb_eq_zero_of_notMem hQ hAbs hReach _ hv),
    multiChainDualSectorAbsorbingFinset_single_eq,
    sum_pair (singleParticleChainDualAbsorbedLeft_ne_right a)] at hsum

/-- One-point steady-state occupation expectation in terms of single-particle absorption
probabilities. -/
theorem multiOnePointDensity_eq_absorbProb {L N ν : ℕ} [NeZero L] [NeZero N] (hL : 2 ≤ L)
    (hν : 1 ≤ ν) {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (hact : 0 < totalReservoirRate α ∨ 0 < totalReservoirRate β) (x : Fin L) (a : Fin (N - 1)) :
    ∑ n : StirringConfig (Fin L) N ν,
        stirringNESS (chainGraph L) (chainConductance L)
          (chainBoundaryCoupling L) (chainReservoirRates α β) n * (n x (speciesIdx a) : ℝ) =
      (ν : ℝ) * (reservoirDensity α (speciesIdx a) * multiOnePointAbsorbLeftProb hν α β x a +
        reservoirDensity β (speciesIdx a) * multiOnePointAbsorbRightProb hν α β x a) := by
  let n₀ : StirringConfig (Fin L) N ν := fun _ ↦ allHolesOccupation N ν
  let ρL : Fin (N - 1) → ℝ := fun b ↦ reservoirDensity α (speciesIdx b)
  let ρR : Fin (N - 1) → ℝ := fun b ↦ reservoirDensity β (speciesIdx b)
  have hlhs : ∀ μ : StirringConfig (Fin L) N ν → ℝ,
      (∑ n, μ n * (n x (speciesIdx a) : ℝ)) =
        (ν : ℝ) * ∑ n, μ n * chainDualityFunc ρL ρR n (singleParticleChainDualSector hν x a).1 :=
    fun μ ↦ by
      rw [mul_sum]; refine sum_congr rfl fun n _ ↦ ?_
      change _ = (ν : ℝ) * (_ * chainDualityFunc ρL ρR n (singleParticleChainDualConfig hν x a))
      rw [← singleParticleChainDualConfig_mul_duality_eq hν ρL ρR x a n]; ring
  rw [hlhs, chain_stirringNESS_duality_sum hL hα hβ hact n₀ (singleParticleChainDualSector hν x a),
    multiChainDualSectorAbsorbingFinset_single_eq,
    sum_pair (singleParticleChainDualAbsorbedLeft_ne_right a)]
  have hAbsL : IsChainDualAbsorbed (singleParticleChainDualAbsorbedLeft L N ν a).1 :=
    multiChainAbsorbedSector_isChainDualAbsorbed _
  have hAbsR : IsChainDualAbsorbed (singleParticleChainDualAbsorbedRight L N ν a).1 :=
    multiChainAbsorbedSector_isChainDualAbsorbed _
  have hDL : chainDualityFunc ρL ρR n₀ (singleParticleChainDualAbsorbedLeft L N ν a).1 = ρL a := by
    rw [chainDualityFunc_of_isChainDualAbsorbed _ _ n₀ hAbsL]
    simp only [singleParticleChainDualAbsorbedLeft, multiChainAbsorbedSector_val, tsub_self,
      pow_zero, prod_const_one, mul_one]
    rw [Fintype.prod_eq_single a (fun b hb ↦ by simp [Pi.single_eq_of_ne hb]),
      Pi.single_eq_same, pow_one]
  have hDR : chainDualityFunc ρL ρR n₀ (singleParticleChainDualAbsorbedRight L N ν a).1 = ρR a := by
    rw [chainDualityFunc_of_isChainDualAbsorbed _ _ n₀ hAbsR]
    simp only [singleParticleChainDualAbsorbedRight, multiChainAbsorbedSector_val, Pi.zero_apply,
      pow_zero, prod_const_one, one_mul, tsub_zero]
    rw [Fintype.prod_eq_single a (fun b hb ↦ by simp [Pi.single_eq_of_ne hb]),
      Pi.single_eq_same, pow_one]
  rw [hDL, hDR, multiOnePointAbsorbLeftProb_def, multiOnePointAbsorbRightProb_def]; dsimp [ρL, ρR]
  ring

/-! ### 5. Repaired Gambler's ruin discrete Laplace system and closed-form solution -/

/-- Repaired Gambler's ruin discrete Laplace boundary-value system for a single dual particle on a
chain of length $L \ge 2$ with bulk hopping rate $\nu$ and boundary rates $|\alpha|, |\beta|$. -/
def gamblersRuinSystem {L : ℕ} (hL : 2 ≤ L) (ν : ℕ) (totα totβ : ℝ) (p : Fin L → ℝ) : Prop :=
  (∀ (x : Fin L) (_hx1 : 1 ≤ x.1) (hx2 : x.1 + 1 < L),
    p ⟨x.1 + 1, hx2⟩ + p ⟨x.1 - 1, by omega⟩ - 2 * p x = 0) ∧
  p ⟨0, by omega⟩ =
    totα / ((ν : ℝ) + totα) + p ⟨1, by omega⟩ * ((ν : ℝ) / ((ν : ℝ) + totα)) ∧
  p ⟨L - 1, by omega⟩ = p ⟨L - 2, by omega⟩ * ((ν : ℝ) / ((ν : ℝ) + totβ))

@[simp] theorem gamblersRuinSystem_iff {L : ℕ} (hL : 2 ≤ L) (ν : ℕ) (totα totβ : ℝ)
    (p : Fin L → ℝ) : gamblersRuinSystem hL ν totα totβ p ↔
      (∀ (x : Fin L) (_hx1 : 1 ≤ x.1) (hx2 : x.1 + 1 < L),
        p ⟨x.1 + 1, hx2⟩ + p ⟨x.1 - 1, by omega⟩ - 2 * p x = 0) ∧
      p ⟨0, by omega⟩ =
        totα / ((ν : ℝ) + totα) + p ⟨1, by omega⟩ * ((ν : ℝ) / ((ν : ℝ) + totα)) ∧
      p ⟨L - 1, by omega⟩ = p ⟨L - 2, by omega⟩ * ((ν : ℝ) / ((ν : ℝ) + totβ)) := by rfl

private lemma siteTransfer_single_to_allHoles {N ν : ℕ} [NeZero N] (hν : 1 ≤ ν)
    (a : Fin (N - 1)) :
    siteTransfer (multiPlantedSingleOccupation hν a) (holeIdx N) (speciesIdx a) =
      allHolesOccupation N ν := by
  ext C; rw [siteTransfer_apply_of_pos (by simp), allHolesOccupation_apply]
  rcases eq_speciesIdx_or_eq_holeIdx C with ⟨b, rfl⟩ | rfl
  · by_cases hba : b = a <;> simp [hba, speciesIdx_injective.eq_iff, speciesIdx_ne_holeIdx]
  · simp [holeIdx_ne_speciesIdx]; omega

private lemma chainDualSwapSites_singleParticle {L N ν : ℕ} [NeZero N] (hν : 1 ≤ ν)
    {y z : Fin L} (hyz : y ≠ z) (a : Fin (N - 1)) :
    chainDualSwapSites (singleParticleChainDualConfig hν y a) y z (speciesIdx a) (holeIdx N) =
      singleParticleChainDualConfig hν z a := by
  refine ChainDualConfig.ext (by simp) (funext fun w ↦ ?_) (by simp)
  rw [chainDualSwapSites_bulk, singleParticleChainDualConfig_bulk,
    singleParticleChainDualConfig_bulk]
  rcases eq_or_ne w y with rfl | hwy
  · rw [swapSites_left _ hyz, Function.update_self, siteTransfer_single_to_allHoles hν a,
      Function.update_of_ne hyz]
  · rcases eq_or_ne w z with rfl | hwz
    · rw [swapSites_right _ hyz, Function.update_of_ne hyz.symm, Function.update_self]
      ext C; rw [siteTransfer_apply_of_pos (by simp; omega)]
      rcases eq_speciesIdx_or_eq_holeIdx C with ⟨b, rfl⟩ | rfl
      · simp [speciesIdx_ne_holeIdx, speciesIdx_injective.eq_iff]
      · simp [holeIdx_ne_speciesIdx]
    · rw [swapSites_other _ hwy hwz, Function.update_of_ne hwy, Function.update_of_ne hwz]

private lemma multiChainDualEdgeGeneratorLinear_singleParticle {L N ν : ℕ} [NeZero N] (hν : 1 ≤ ν)
    {y z : Fin L} (hyz : y ≠ z) (f : ChainDualConfig L N ν → ℝ) (x : Fin L) (a : Fin (N - 1)) :
    multiChainDualEdgeGeneratorLinear y z f (singleParticleChainDualConfig hν x a) =
      if x = y then (ν : ℝ) * (f (singleParticleChainDualConfig hν z a) -
        f (singleParticleChainDualConfig hν y a))
      else if x = z then (ν : ℝ) * (f (singleParticleChainDualConfig hν y a) -
        f (singleParticleChainDualConfig hν z a))
      else 0 := by
  have hcase_eq : ∀ {u v : Fin L} (huv : u ≠ v),
      multiChainDualEdgeGeneratorLinear u v f (singleParticleChainDualConfig hν u a) =
        (ν : ℝ) * (f (singleParticleChainDualConfig hν v a) -
          f (singleParticleChainDualConfig hν u a)) := fun {u v} huv ↦ by
    rw [multiChainDualEdgeGeneratorLinear_apply]
    have hB : ∀ A : Fin N,
        (∑ B : Fin N, ((singleParticleChainDualConfig hν u a).bulk u A : ℝ) *
          ((singleParticleChainDualConfig hν u a).bulk v B : ℝ) *
          (f (chainDualSwapSites (singleParticleChainDualConfig hν u a) u v A B) -
            f (singleParticleChainDualConfig hν u a))) =
        ((singleParticleChainDualConfig hν u a).bulk u A : ℝ) * (ν : ℝ) *
          (f (chainDualSwapSites (singleParticleChainDualConfig hν u a) u v A (holeIdx N)) -
            f (singleParticleChainDualConfig hν u a)) := fun A ↦ by
      rw [Fintype.sum_eq_single (holeIdx N) fun B hB ↦ by simp [huv.symm, hB]]; simp [huv.symm]
    simp_rw [hB]; rw [Fintype.sum_eq_single (speciesIdx a)]
    · rw [chainDualSwapSites_singleParticle hν huv a]; simp
    · intro A hA; rcases eq_speciesIdx_or_eq_holeIdx A with ⟨b, rfl⟩ | rfl
      · simp [show b ≠ a from fun h ↦ hA (congrArg speciesIdx h)]
      · rw [show chainDualSwapSites (singleParticleChainDualConfig hν u a) u v
            (holeIdx N) (holeIdx N) = singleParticleChainDualConfig hν u a by ext <;> simp,
          sub_self, mul_zero]
  rcases eq_or_ne x y with rfl | hxy; · simp [hcase_eq hyz]
  rcases eq_or_ne x z with rfl | hxz
  · rw [ite_neg hyz.symm, ite_pos rfl, multiChainDualEdgeGeneratorLinear_symm y x,
      hcase_eq hyz.symm]
  · rw [ite_neg hxy, ite_neg hxz, multiChainDualEdgeGeneratorLinear_apply]
    refine sum_eq_zero fun A _ ↦ sum_eq_zero fun B _ ↦ ?_
    rw [show (singleParticleChainDualConfig hν x a).bulk y = allHolesOccupation N ν by
        simp [Ne.symm hxy],
      show (singleParticleChainDualConfig hν x a).bulk z = allHolesOccupation N ν by
        simp [Ne.symm hxz]]
    rcases eq_or_ne A (holeIdx N) with rfl | hAh
    · rcases eq_or_ne B (holeIdx N) with rfl | hBh
      · rw [show chainDualSwapSites (singleParticleChainDualConfig hν x a) y z
            (holeIdx N) (holeIdx N) = singleParticleChainDualConfig hν x a by ext <;> simp,
          sub_self, mul_zero]
      · simp [hBh]
    · simp [hAh]

/-- Harmonicity of `multiOnePointAbsorbLeftProb` yields the repaired Gambler's ruin discrete
Laplace system with bulk rate $\nu$ whenever at least one boundary reservoir is active. -/
theorem gamblersRuinSystem_multiOnePointAbsorbLeftProb {L N ν : ℕ} [NeZero L] [NeZero N]
    (hL : 2 ≤ L) (hν : 1 ≤ ν) {α β : Fin N → ℝ}
    (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (hact : 0 < totalReservoirRate α ∨ 0 < totalReservoirRate β) (a : Fin (N - 1)) :
    gamblersRuinSystem hL ν (totalReservoirRate α) (totalReservoirRate β)
      (fun x ↦ multiOnePointAbsorbLeftProb hν α β x a) := by
  set Q := multiChainDualSectorMatrix (L := L) (N := N) (ν := ν) α β (Pi.single a 1)
  set zL := singleParticleChainDualAbsorbedLeft L N ν a
  set zR := singleParticleChainDualAbsorbedRight L N ν a
  set p : Fin L → ℝ := fun y ↦ multiOnePointAbsorbLeftProb hν α β y a
  have hQ := isMarkovGenerator_multiChainDualSectorMatrix (L := L) (ν := ν) hα hβ (Pi.single a 1)
  have hAbs : ∀ v ∈ multiChainDualSectorAbsorbingFinset L N ν (Pi.single a 1), ∀ w, Q v w = 0 :=
    fun v hv w ↦ multiChainDualSectorMatrix_eq_zero_of_mem_absorbing α β hv w
  have hharm := mulVec_absorbingLimitProb_eq_zero hQ hAbs
    (exists_reachablePosRate_multiChainDualSectorAbsorbingFinset hα hβ hact) zL
  let H : ChainDualConfig L N ν → ℝ := fun ξ ↦
    if hsec : ∀ b : Fin (N - 1),
        chainDualTotalSpeciesCount ξ b = Pi.single (M := fun _ ↦ ℕ) a 1 b then
      absorbingLimitProb Q ⟨ξ, hsec⟩ zL else 0
  have hH : ∀ u : ChainDualSector L N ν (Pi.single a 1), H u.1 = absorbingLimitProb Q u zL :=
    fun u ↦ dite_pos u.2
  have hgen_zero : ∀ x : Fin L,
      multiChainDualGeneratorLinear α β H (singleParticleChainDualConfig hν x a) = 0 := fun x ↦ by
    have h1 := congrFun hharm (singleParticleChainDualSector hν x a)
    rwa [← (funext hH : H ∘ Subtype.val = _), multiChainDualSectorMatrix_mulVec_apply] at h1
  have hH_single : ∀ x : Fin L, H (singleParticleChainDualConfig hν x a) = p x :=
    fun x ↦ hH (singleParticleChainDualSector hν x a)
  have hH_zL : H zL.1 = 1 := by
    rw [hH zL, absorbingLimitProb_of_mem hAbs
      (show zL ∈ _ from multiChainAbsorbedSector_mem_absorbing _) zL, ite_pos rfl]
  have hH_zR : H zR.1 = 0 := by
    rw [hH zR, absorbingLimitProb_of_mem hAbs
      (show zR ∈ _ from multiChainAbsorbedSector_mem_absorbing _) zL,
      ite_neg (singleParticleChainDualAbsorbedLeft_ne_right a)]
  have hbond : ∀ (i : Fin (L - 1)) (x : Fin L),
      multiChainDualEdgeGeneratorLinear ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ H
        (singleParticleChainDualConfig hν x a) =
      (if i.1 = x.1 then (ν : ℝ) * (p ⟨i.1 + 1, by omega⟩ - p x) else 0) +
      (if i.1 + 1 = x.1 then (ν : ℝ) * (p ⟨i.1, by omega⟩ - p x) else 0) := fun i x ↦ by
    have hne : (⟨i.1, by omega⟩ : Fin L) ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [multiChainDualEdgeGeneratorLinear_singleParticle hν hne H x a, hH_single, hH_single]
    rcases eq_or_ne x ⟨i.1, by omega⟩ with rfl | h1
    · dsimp only; rw [ite_pos rfl, ite_pos rfl, ite_neg (by omega), add_zero]
    · rw [ite_neg h1, ite_neg (fun h : i.1 = x.1 ↦ h1 (Fin.ext h.symm)), zero_add]
      rcases eq_or_ne x ⟨i.1 + 1, by omega⟩ with rfl | h2
      · dsimp only; rw [ite_pos rfl, ite_pos rfl]
      · rw [ite_neg h2, ite_neg (fun h : i.1 + 1 = x.1 ↦ h2 (Fin.ext h.symm))]
  have hbulk_all : ∀ x : Fin L,
      multiChainDualBulkGeneratorLinear L N ν H (singleParticleChainDualConfig hν x a) =
      (if hx2 : x.1 + 1 < L then (ν : ℝ) * (p ⟨x.1 + 1, hx2⟩ - p x) else 0) +
      (if _hx1 : 1 ≤ x.1 then (ν : ℝ) * (p ⟨x.1 - 1, by omega⟩ - p x) else 0) := fun x ↦ by
    rw [multiChainDualBulkGeneratorLinear_apply]; simp_rw [hbond, sum_add_distrib]; congr 1
    · by_cases hx2 : x.1 + 1 < L
      · rw [dite_pos hx2, Fintype.sum_eq_single ⟨x.1, by omega⟩
          (fun i hi ↦ ite_neg fun h ↦ hi (Fin.ext h))]; dsimp only; rw [ite_pos rfl]
      · rw [dite_neg hx2]; exact sum_eq_zero fun i _ ↦ ite_neg (by omega)
    · by_cases hx1 : 1 ≤ x.1
      · rw [dite_pos hx1, Fintype.sum_eq_single ⟨x.1 - 1, by omega⟩
          (fun i hi ↦ ite_neg fun h ↦ hi (Fin.ext (by dsimp; omega)))]
        dsimp only; rw [ite_pos (by omega)]
      · rw [dite_neg hx1]; exact sum_eq_zero fun i _ ↦ ite_neg (by omega)
  have htotα_nn : 0 ≤ totalReservoirRate α := sum_nonneg fun A _ ↦ hα A
  have htotβ_nn : 0 ≤ totalReservoirRate β := sum_nonneg fun A _ ↦ hβ A
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx1 hx2
    have hg := hgen_zero x; rw [multiChainDualGeneratorLinear_apply, hbulk_all,
      dite_pos hx2, dite_pos hx1] at hg
    have hx0 : x ≠ 0 := fun h ↦ by subst h; simp at hx1
    have hxL : x ≠ ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [multiChainDualLeftGeneratorLinear_apply, multiChainDualRightGeneratorLinear_apply,
      singleParticleChainDualConfig_bulk, Function.update_of_ne hx0.symm,
      Function.update_of_ne hxL.symm, allHolesOccupation_apply, speciesIdx_ne_holeIdx, ↓reduceIte,
      CharP.cast_eq_zero, zero_mul, sum_const_zero, mul_zero, zero_add, add_zero] at hg
    exact (mul_eq_zero.mp (show (ν : ℝ) * (p ⟨x.1 + 1, hx2⟩ + p ⟨x.1 - 1, by omega⟩ -
      2 * p x) = 0 by linarith)).resolve_left hν_pos.ne'
  · have hg := hgen_zero 0
    have hx2 : (0 : Fin L).1 + 1 < L := by simp; omega
    have hx1 : ¬ (1 ≤ (0 : Fin L).1) := by simp
    rw [multiChainDualGeneratorLinear_apply, hbulk_all, dite_pos hx2, dite_neg hx1, add_zero] at hg
    have habsL : chainDualAbsorbLeft (singleParticleChainDualConfig hν (0 : Fin L) a) a = zL.1 := by
      rw [chainDualAbsorbLeft_of_pos (by simp)]
      refine ChainDualConfig.ext
        (funext fun b ↦ by by_cases hba : b = a <;> simp [zL, singleParticleChainDualAbsorbedLeft,
          hba])
        (funext fun w ↦ by
          rcases eq_or_ne w 0 with rfl | hw0
          · simp [siteTransfer_single_to_allHoles hν a, zL, singleParticleChainDualAbsorbedLeft]
          · simp [hw0, zL, singleParticleChainDualAbsorbedLeft])
        (funext fun _ ↦ by simp [zL, singleParticleChainDualAbsorbedLeft])
    have hL_val : multiChainDualLeftGeneratorLinear α H
        (singleParticleChainDualConfig hν (0 : Fin L) a) = totalReservoirRate α * (1 - p 0) := by
      rw [multiChainDualLeftGeneratorLinear_apply]; congr 1
      rw [Fintype.sum_eq_single a (fun b hb ↦ by simp [hb]), habsL, hH_zL, hH_single]; simp
    have hx0L : (0 : Fin L) ≠ ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    have hR0 : multiChainDualRightGeneratorLinear β H
        (singleParticleChainDualConfig hν (0 : Fin L) a) = 0 := by
      simp [multiChainDualRightGeneratorLinear_apply, hx0L.symm, speciesIdx_ne_holeIdx]
    rw [hL_val, hR0, add_zero, show (⟨(0 : Fin L).1 + 1, hx2⟩ : Fin L) = ⟨1, by omega⟩ from
      Fin.ext rfl, show p 0 = p ⟨0, by omega⟩ from congrArg p (Fin.ext (Fin.val_zero L))] at hg
    have hden : (ν : ℝ) + totalReservoirRate α ≠ 0 := by linarith
    field_simp [hden]; linarith
  · set xL : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
    have hg := hgen_zero xL
    have hx2 : ¬ (xL.1 + 1 < L) := by dsimp [xL]; omega
    have hx1 : 1 ≤ xL.1 := by dsimp [xL]; omega
    rw [multiChainDualGeneratorLinear_apply, hbulk_all, dite_neg hx2, dite_pos hx1, zero_add] at hg
    have hxL0 : xL ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [xL] at this; omega
    have hL0 : multiChainDualLeftGeneratorLinear α H
        (singleParticleChainDualConfig hν xL a) = 0 := by
      simp [multiChainDualLeftGeneratorLinear_apply, hxL0.symm, speciesIdx_ne_holeIdx]
    have habsR : chainDualAbsorbRight (singleParticleChainDualConfig hν xL a) a = zR.1 := by
      rw [chainDualAbsorbRight_of_pos (by simp [xL])]
      refine ChainDualConfig.ext rfl (funext fun w ↦ ?_)
        (funext fun b ↦ by by_cases hba : b = a <;>
          simp [zR, singleParticleChainDualAbsorbedRight, hba])
      dsimp only; rcases eq_or_ne w xL with rfl | hwL
      · simp [xL, siteTransfer_single_to_allHoles hν a, zR, singleParticleChainDualAbsorbedRight]
      · simp [xL, hwL, zR, singleParticleChainDualAbsorbedRight]
    have hR_val : multiChainDualRightGeneratorLinear β H
        (singleParticleChainDualConfig hν xL a) = -totalReservoirRate β * p xL := by
      rw [multiChainDualRightGeneratorLinear_apply]
      have hsum : (∑ b : Fin (N - 1),
          ((singleParticleChainDualConfig hν xL a).bulk xL (speciesIdx b) : ℝ) *
            (H (chainDualAbsorbRight (singleParticleChainDualConfig hν xL a) b) -
              H (singleParticleChainDualConfig hν xL a))) = -p xL := by
        rw [Fintype.sum_eq_single a (fun b hb ↦ by simp [hb]), habsR, hH_zR, hH_single]; simp
      change totalReservoirRate β * _ = _; rw [hsum]; ring
    rw [hL0, zero_add, hR_val, show (⟨xL.1 - 1, by omega⟩ : Fin L) = ⟨L - 2, by omega⟩ from
      Fin.ext (by dsimp [xL]; omega)] at hg
    have hden : (ν : ℝ) + totalReservoirRate β ≠ 0 := by linarith
    field_simp [hden]; linarith

/-- Closed-form formula for any solution of `gamblersRuinSystem` when $0 < \nu$ and
$0 < |\alpha| + |\beta|$. -/
theorem gamblersRuinSystem_eq_closedForm {L ν : ℕ} (hL : 2 ≤ L) (hν : 1 ≤ ν)
    {totα totβ : ℝ} (hα : 0 ≤ totα) (hβ : 0 ≤ totβ) (hsum : 0 < totα + totβ)
    {p : Fin L → ℝ} (hp : gamblersRuinSystem hL ν totα totβ p) (x : Fin L) :
    p x = (totα * (totβ * ((L : ℝ) - ((x.1 : ℝ) + 1)) + (ν : ℝ))) /
      (totα * totβ * ((L : ℝ) - 1) + (ν : ℝ) * (totα + totβ)) := by
  obtain ⟨hint, hleft, hright⟩ := hp
  set d : ℝ := p ⟨1, by omega⟩ - p ⟨0, by omega⟩
  have hdiff : ∀ (k : ℕ) (hk : k + 1 < L), p ⟨k + 1, hk⟩ - p ⟨k, by omega⟩ = d := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; have hi := hint ⟨k + 1, by omega⟩ (by simp) hk
      dsimp only at hi
      rw [show (⟨(k + 1) - 1, by omega⟩ : Fin L) = ⟨k, by omega⟩ from Fin.ext rfl] at hi
      have ihk := ih (by omega); linarith
  have hlin : ∀ (k : ℕ) (hk : k < L), p ⟨k, hk⟩ = p ⟨0, by omega⟩ + (k : ℝ) * d := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih => intro hk; have hd := hdiff k hk; have ihk := ih (by omega); push_cast; linarith
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdenα : (ν : ℝ) + totα ≠ 0 := by linarith
  have hdenβ : (ν : ℝ) + totβ ≠ 0 := by linarith
  have hp1 : p ⟨1, by omega⟩ = p ⟨0, by omega⟩ + d := by simpa using hlin 1 (by omega)
  have heqL : totα * p ⟨0, by omega⟩ - (ν : ℝ) * d = totα := by
    have h := hleft; rw [hp1] at h; field_simp [hdenα] at h; linarith
  have heqR : totβ * p ⟨0, by omega⟩ + (totβ * ((L : ℝ) - 1) + (ν : ℝ)) * d = 0 := by
    have h := hright
    rw [show p ⟨L - 1, by omega⟩ = p ⟨0, by omega⟩ + ((L : ℝ) - 1) * d by
        simpa [Nat.cast_sub (by omega : 1 ≤ L)] using hlin (L - 1) (by omega),
      show p ⟨L - 2, by omega⟩ = p ⟨0, by omega⟩ + ((L : ℝ) - 2) * d by
        simpa [Nat.cast_sub hL] using hlin (L - 2) (by omega)] at h
    field_simp [hdenβ] at h; linarith
  set D : ℝ := totα * totβ * ((L : ℝ) - 1) + (ν : ℝ) * (totα + totβ)
  have hL_ge : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hD_pos : 0 < D := add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg hα hβ) (by linarith)) (mul_pos hν_pos hsum)
  have hDp0 : D * p ⟨0, by omega⟩ = totα * (totβ * ((L : ℝ) - 1) + (ν : ℝ)) := by
    dsimp [D]; linear_combination (totβ * ((L : ℝ) - 1) + (ν : ℝ)) * heqL + (ν : ℝ) * heqR
  have hDd : D * d = -totα * totβ := by
    dsimp [D]; linear_combination -totβ * heqL + totα * heqR
  rw [eq_div_iff hD_pos.ne']
  calc p x * D = D * p ⟨0, by omega⟩ + (x.1 : ℝ) * (D * d) := by rw [hlin x.1 x.2]; ring
    _ = totα * (totβ * ((L : ℝ) - ((x.1 : ℝ) + 1)) + (ν : ℝ)) := by rw [hDp0, hDd]; ring

/-- Uniqueness of solutions to the repaired Gambler's ruin boundary-value system. -/
theorem gamblersRuinSystem_unique {L ν : ℕ} (hL : 2 ≤ L) (hν : 1 ≤ ν)
    {totα totβ : ℝ} (hα : 0 ≤ totα) (hβ : 0 ≤ totβ) (hsum : 0 < totα + totβ)
    {p₁ p₂ : Fin L → ℝ} (hp₁ : gamblersRuinSystem hL ν totα totβ p₁)
    (hp₂ : gamblersRuinSystem hL ν totα totβ p₂) : p₁ = p₂ :=
  funext fun x ↦ (gamblersRuinSystem_eq_closedForm hL hν hα hβ hsum hp₁ x).trans
    (gamblersRuinSystem_eq_closedForm hL hν hα hβ hsum hp₂ x).symm

/-- Exact closed-form left absorption probability $\mathcal{P}(1, \boldsymbol{\delta}_a^x)$. -/
theorem multiOnePointAbsorbLeftProb_eq {L N ν : ℕ} [NeZero L] [NeZero N] (hL : 2 ≤ L) (hν : 1 ≤ ν)
    {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (hsum : 0 < totalReservoirRate α + totalReservoirRate β) (x : Fin L) (a : Fin (N - 1)) :
    multiOnePointAbsorbLeftProb hν α β x a =
      (totalReservoirRate α * (totalReservoirRate β * ((L : ℝ) - ((x.1 : ℝ) + 1)) + (ν : ℝ))) /
        (totalReservoirRate α * totalReservoirRate β * ((L : ℝ) - 1) +
          (ν : ℝ) * (totalReservoirRate α + totalReservoirRate β)) := by
  have hact : 0 < totalReservoirRate α ∨ 0 < totalReservoirRate β := by by_contra! h; linarith
  exact gamblersRuinSystem_eq_closedForm hL hν (sum_nonneg fun A _ ↦ hα A)
    (sum_nonneg fun A _ ↦ hβ A) hsum
    (gamblersRuinSystem_multiOnePointAbsorbLeftProb hL hν hα hβ hact a) x

/-- Exact closed-form right absorption probability $\mathcal{P}(0, \boldsymbol{\delta}_a^x)$. -/
theorem multiOnePointAbsorbRightProb_eq {L N ν : ℕ} [NeZero L] [NeZero N] (hL : 2 ≤ L) (hν : 1 ≤ ν)
    {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (hsum : 0 < totalReservoirRate α + totalReservoirRate β) (x : Fin L) (a : Fin (N - 1)) :
    multiOnePointAbsorbRightProb hν α β x a =
      (totalReservoirRate β * (totalReservoirRate α * (x.1 : ℝ) + (ν : ℝ))) /
        (totalReservoirRate α * totalReservoirRate β * ((L : ℝ) - 1) +
          (ν : ℝ) * (totalReservoirRate α + totalReservoirRate β)) := by
  have hact : 0 < totalReservoirRate α ∨ 0 < totalReservoirRate β := by by_contra! h; linarith
  have hadd := multiOnePointAbsorbLeftProb_add_rightProb hν hα hβ hact x a
  have hL_ge : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hD_pos : 0 < totalReservoirRate α * totalReservoirRate β * ((L : ℝ) - 1) +
      (ν : ℝ) * (totalReservoirRate α + totalReservoirRate β) :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (sum_nonneg fun A _ ↦ hα A) (sum_nonneg fun A _ ↦ hβ A))
        (by linarith))
      (mul_pos (Nat.cast_pos.mpr (by omega)) hsum)
  rw [show multiOnePointAbsorbRightProb hν α β x a =
      1 - multiOnePointAbsorbLeftProb hν α β x a by linarith,
    multiOnePointAbsorbLeftProb_eq hL hν hα hβ hsum x a]
  field_simp [hD_pos.ne']; ring

private lemma reservoirDensity_mul_div {N : ℕ} {γ : Fin N → ℝ} (hγ : ∀ C : Fin N, 0 ≤ γ C)
    (C : Fin N) (X D : ℝ) :
    reservoirDensity γ C * ((totalReservoirRate γ * X) / D) = (γ C * X) / D := by
  have hmul : reservoirDensity γ C * totalReservoirRate γ = γ C := by
    by_cases h0 : totalReservoirRate γ = 0
    · simp [reservoirDensity_apply, le_antisymm
        ((single_le_sum (fun B _ ↦ hγ B) (mem_univ C)).trans_eq h0) (hγ C)]
    · exact div_mul_cancel₀ (γ C) h0
  rw [← mul_div_assoc, ← mul_assoc, hmul]

/-- Repaired closed-form one-point NESS density $\mathbb{E}_{\mu_{\mathrm{NESS}}}[n_a^x]$ on the
$\nu \ge 1$ open chain for any nonnegative reservoir rate vectors with $|\alpha| + |\beta| > 0$. -/
theorem multiOnePointDensity_eq {L N ν : ℕ} [NeZero L] [NeZero N] (hL : 2 ≤ L) (hν : 1 ≤ ν)
    {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (hsum : 0 < totalReservoirRate α + totalReservoirRate β) (x : Fin L) (a : Fin (N - 1)) :
    ∑ n : StirringConfig (Fin L) N ν,
        stirringNESS (chainGraph L) (chainConductance L)
          (chainBoundaryCoupling L) (chainReservoirRates α β) n * (n x (speciesIdx a) : ℝ) =
      (ν : ℝ) *
        (α (speciesIdx a) * (totalReservoirRate β * ((L : ℝ) - ((x.1 : ℝ) + 1)) + (ν : ℝ)) +
          β (speciesIdx a) * (totalReservoirRate α * (x.1 : ℝ) + (ν : ℝ))) /
        (totalReservoirRate α * totalReservoirRate β * ((L : ℝ) - 1) +
          (ν : ℝ) * (totalReservoirRate α + totalReservoirRate β)) := by
  have hact : 0 < totalReservoirRate α ∨ 0 < totalReservoirRate β := by by_contra! h; linarith
  rw [multiOnePointDensity_eq_absorbProb hL hν hα hβ hact x a,
    multiOnePointAbsorbLeftProb_eq hL hν hα hβ hsum x a,
    multiOnePointAbsorbRightProb_eq hL hν hα hβ hsum x a,
    reservoirDensity_mul_div hα, reservoirDensity_mul_div hβ]; ring

/-- Specialization of `multiOnePointDensity_eq` to the integrable regime $\nu = 1$,
$|\alpha| = |\beta| = 1$. -/
theorem remark_multiOnePoint_integrable_eq {L N : ℕ} [NeZero L] [NeZero N] (hL : 2 ≤ L)
    {α β : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A)
    (hα1 : totalReservoirRate α = 1) (hβ1 : totalReservoirRate β = 1)
    (x : Fin L) (a : Fin (N - 1)) :
    ∑ n : StirringConfig (Fin L) N 1,
        stirringNESS (ν := 1) (chainGraph L) (chainConductance L)
          (chainBoundaryCoupling L) (chainReservoirRates α β) n * (n x (speciesIdx a) : ℝ) =
      (α (speciesIdx a) * ((L : ℝ) - ((x.1 : ℝ) + 1) + 1) +
        β (speciesIdx a) * ((x.1 : ℝ) + 1)) / ((L : ℝ) + 1) := by
  have hsum : 0 < totalReservoirRate α + totalReservoirRate β := by linarith
  rw [multiOnePointDensity_eq hL le_rfl hα hβ hsum x a, hα1, hβ1]
  have hden : (1 : ℝ) * 1 * ((L : ℝ) - 1) + (1 : ℕ) * (1 + 1) = (L : ℝ) + 1 := by norm_num; ring
  rw [hden]; push_cast; congr 1; ring

/-! ### 6. Genuine-carrier counterexamples for the printed $\nu > 1$ formulas -/

private lemma fin2_rates_props :
    (∀ A : Fin 2, 0 < (![2 / 3, 1 / 3] : Fin 2 → ℝ) A) ∧
      (∀ A : Fin 2, 0 < (![1 / 3, 2 / 3] : Fin 2 → ℝ) A) ∧
      totalReservoirRate (![2 / 3, 1 / 3] : Fin 2 → ℝ) = 1 ∧
      totalReservoirRate (![1 / 3, 2 / 3] : Fin 2 → ℝ) = 1 :=
  ⟨fun A ↦ by fin_cases A <;> norm_num, fun A ↦ by fin_cases A <;> norm_num,
    by simp [totalReservoirRate_apply, Fin.sum_univ_two]; norm_num,
    by simp [totalReservoirRate_apply, Fin.sum_univ_two]; norm_num⟩

private lemma fin2_absorbLeft_vals :
    multiOnePointAbsorbLeftProb (L := 2) (N := 2) (ν := 2) (by decide)
        ![2 / 3, 1 / 3] ![1 / 3, 2 / 3] 0 0 = 3 / 5 ∧
      multiOnePointAbsorbLeftProb (L := 2) (N := 2) (ν := 2) (by decide)
        ![2 / 3, 1 / 3] ![1 / 3, 2 / 3] 1 0 = 2 / 5 := by
  obtain ⟨h1, h2, ht1, ht2⟩ := fin2_rates_props
  have hs : 0 < totalReservoirRate (![2 / 3, 1 / 3] : Fin 2 → ℝ) +
      totalReservoirRate (![1 / 3, 2 / 3] : Fin 2 → ℝ) := by linarith
  refine ⟨?_, ?_⟩ <;> (rw [multiOnePointAbsorbLeftProb_eq (by decide) (by decide)
    (fun A ↦ (h1 A).le) (fun A ↦ (h2 A).le) hs, ht1, ht2]; norm_num)

/-- At $L = 2, N = 2, \nu = 2, \alpha = (2/3, 1/3), \beta = (1/3, 2/3)$,
`multiOnePointAbsorbLeftProb` at site $0$ equals $3 / 5$ and refutes
$p_0 = \frac{|\alpha|}{1 + |\alpha|} + p_1 \frac{1}{1 + |\alpha|}$. -/
theorem not_gamblersRuin_left_boundary_paper :
    let α : Fin 2 → ℝ := ![2 / 3, 1 / 3]; let β : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let p : Fin 2 → ℝ := fun x ↦ multiOnePointAbsorbLeftProb (by decide : 1 ≤ 2) α β x 0
    (∀ A, 0 < α A) ∧ (∀ A, 0 < β A) ∧ p 0 = 3 / 5 ∧
      p 0 ≠ totalReservoirRate α / (1 + totalReservoirRate α) +
        p 1 * (1 / (1 + totalReservoirRate α)) := by
  intro α β p; refine ⟨fin2_rates_props.1, fin2_rates_props.2.1, fin2_absorbLeft_vals.1, ?_⟩
  change multiOnePointAbsorbLeftProb _ _ _ 0 0 ≠ _
  rw [fin2_absorbLeft_vals.1, show p 1 = 2 / 5 from fin2_absorbLeft_vals.2,
    fin2_rates_props.2.2.1]; norm_num

/-- At $L = 2, N = 2, \nu = 2, \alpha = (2/3, 1/3), \beta = (1/3, 2/3)$,
`multiOnePointAbsorbLeftProb` at site $1$ equals $2 / 5$ and refutes
$p_1 = p_0 \frac{1}{1 + |\beta|}$. -/
theorem not_gamblersRuin_right_boundary_paper :
    let α : Fin 2 → ℝ := ![2 / 3, 1 / 3]; let β : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let p : Fin 2 → ℝ := fun x ↦ multiOnePointAbsorbLeftProb (by decide : 1 ≤ 2) α β x 0
    (∀ A, 0 < α A) ∧ (∀ A, 0 < β A) ∧ p 1 = 2 / 5 ∧
      p 1 ≠ p 0 * (1 / (1 + totalReservoirRate β)) := by
  intro α β p; refine ⟨fin2_rates_props.1, fin2_rates_props.2.1, fin2_absorbLeft_vals.2, ?_⟩
  change multiOnePointAbsorbLeftProb _ _ _ 1 0 ≠ _
  rw [fin2_absorbLeft_vals.2, show p 0 = 3 / 5 from fin2_absorbLeft_vals.1,
    fin2_rates_props.2.2.2]; norm_num

/-- At $L = 2, N = 2, \nu = 2, \alpha = (2/3, 1/3), \beta = (1/3, 2/3)$, the genuine one-point
NESS occupation expectation at site $0$ (`1`-based coordinate $x = 1$) equals $16 / 15$, refuting
the printed unscaled formula (which evaluates to $10 / 9$). -/
theorem not_multiOnePointDensity_paper_formula :
    let α : Fin 2 → ℝ := ![2 / 3, 1 / 3]; let β : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let x : Fin 2 := 0; let a : Fin 1 := 0
    let empExp := ∑ n : StirringConfig (Fin 2) 2 2,
      stirringNESS (ν := 2) (chainGraph 2) (chainConductance 2)
        (chainBoundaryCoupling 2) (chainReservoirRates α β) n * (n x (speciesIdx a) : ℝ)
    (∀ A, 0 < α A) ∧ (∀ A, 0 < β A) ∧ empExp = 16 / 15 ∧ empExp ≠ (2 : ℝ) *
      (α (speciesIdx a) *
          ((2 : ℝ) * totalReservoirRate β - totalReservoirRate β * ((x.1 : ℝ) + 1) + 1) +
        β (speciesIdx a) *
          (totalReservoirRate α * ((x.1 : ℝ) + 1) + 1 - totalReservoirRate α)) /
      (totalReservoirRate α * totalReservoirRate β * (2 : ℝ) -
        totalReservoirRate α * totalReservoirRate β +
        totalReservoirRate α + totalReservoirRate β) := by
  intro α β x a empExp; obtain ⟨h1, h2, ht1, ht2⟩ := fin2_rates_props
  have hs0 : speciesIdx a = (0 : Fin 2) := Fin.ext (by simp [a])
  have hemp : empExp = 16 / 15 := by
    dsimp [empExp]
    rw [multiOnePointDensity_eq (by decide) (by decide)
      (fun A ↦ (h1 A).le) (fun A ↦ (h2 A).le) (by linarith) x a, ht1, ht2, hs0]
    dsimp [α, β, x]; norm_num
  refine ⟨h1, h2, hemp, ?_⟩; rw [hemp, ht1, ht2, hs0]; dsimp [α, β, x]; norm_num

end Papers.arxiv_2312_15532
