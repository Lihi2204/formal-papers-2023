module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Bialas, Zdzislaw Burda, Desmond A.
   Johnston, "R\'enyi Entropy of Zeta-Urns", arXiv:2307.14472 (v1),
   https://arxiv.org/abs/2307.14472, DOI: https://doi.org/10.1103/PhysRevE.108.064108. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Combinatorics.Enumerative.Composition
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Finite-Volume Zeta-Urn Model, Partition Function, and Gibbs Ensemble

Formalizes the finite-volume zeta-urn ensemble of *R\'enyi Entropy of Zeta-Urns*
(`arXiv:2307.14472v1`): micro-states (`Composition S` of length `N`), logarithmic energy `E_σ`,
power-law weights `w(s) = s^{-β}`, partition function `Z_{S,N}(β)` bridged to
`MeasureTheory.gibbsPartition`, convexity of `log Z_{S,N}(β)`, Gibbs probability distribution
`zetaUrnPMF` bridged to `MeasureTheory.gibbsMeasure`, and Helmholtz free energy `zetaUrnFreeEnergy`.

## Main declarations

* `ZetaUrnState`, `zetaUrnStateEquivVec`, `card_zetaUrnState`, `nonempty_zetaUrnState`:
  box-occupancy micro-states of cardinality `(S - 1).choose (N - 1)`.
* `zetaUrnEnergy`, `powerLawWeight`, `zetaUrnZ`, `zetaUrnZ_eq_gibbsPartition`,
  `zetaUrnZ_eq_sum_prod_weight`, `zetaUrnZ_eq_tsum_vec_weight`, `hasDerivAt_log_zetaUrnZ`,
  `hasDerivAt_deriv_log_zetaUrnZ`, `convexOn_log_zetaUrnZ`.
* `zetaUrnPMF`, `zetaUrnPMF_toMeasure_eq_gibbsMeasure`, `zetaUrnFreeEnergy`.

## Source correspondence

* `main.tex` (`arXiv:2307.14472v1`):
  - Eq. `(6)` (`L112-L116`), `F(β) = -(1/β) log Z(β)` (`L122`): `zetaUrnPMF`,
    `zetaUrnFreeEnergy`.
  - Eqs. `(\ref{Esig})`--`(\ref{ps})` (`L141-L197`): `ZetaUrnState`, `card_zetaUrnState`,
    `zetaUrnEnergy`, `powerLawWeight`, `zetaUrnZ`, `zetaUrnZ_eq_sum_prod_weight`,
    `zetaUrnZ_eq_tsum_vec_weight`, `zetaUrnPMF`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2307_14472

open scoped BigOperators ENNReal Finset Topology
open MeasureTheory

/-! ### Micro-states and Cardinality -/

/-- Micro-states `σ` of `S` particles distributed into `N` non-empty boxes (`s_i ≥ 1`). -/
abbrev ZetaUrnState (S N : ℕ) : Type :=
  {c : Composition S // c.length = N}

/-- Discrete measurable space on `ZetaUrnState S N`, scoped to `Papers.arxiv_2307_14472`. -/
scoped instance instMeasurableSpaceZetaUrnState (S N : ℕ) :
    MeasurableSpace (ZetaUrnState S N) := ⊤

/-- Singleton sets are measurable in `ZetaUrnState S N`. -/
scoped instance instMeasurableSingletonClassZetaUrnState (S N : ℕ) :
    MeasurableSingletonClass (ZetaUrnState S N) :=
  ⟨fun _ ↦ trivial⟩

/-- Bijection between `ZetaUrnState S N` and positive `N`-tuples summing to `S`. -/
noncomputable def zetaUrnStateEquivVec (S N : ℕ) :
    ZetaUrnState S N ≃ {s : Fin N → ℕ // (∀ i, 1 ≤ s i) ∧ ∑ i, s i = S} where
  toFun σ :=
    ⟨fun i ↦ σ.1.blocksFun (Fin.cast σ.2.symm i),
      fun i ↦ σ.1.one_le_blocksFun _,
      calc
        ∑ i : Fin N, σ.1.blocksFun (Fin.cast σ.2.symm i)
            = ∑ j : Fin σ.1.length, σ.1.blocksFun j :=
              Equiv.sum_comp (finCongr σ.2.symm) fun j ↦ σ.1.blocksFun j
        _ = S := σ.1.sum_blocksFun⟩
  invFun s :=
    ⟨{ blocks := List.ofFn s.1
       blocks_pos := by
         intro x hx
         rw [List.mem_ofFn] at hx
         rcases hx with ⟨i, rfl⟩
         exact s.2.1 i
       blocks_sum := by
         rw [List.sum_ofFn]
         exact s.2.2 },
      List.length_ofFn⟩
  left_inv σ := by
    apply Subtype.ext
    apply Composition.ext
    dsimp only
    refine List.ext_getElem (by simp [σ.2]) fun i hi₁ hi₂ ↦ ?_
    simp [Composition.blocksFun]
  right_inv s := by
    apply Subtype.ext
    ext i
    simp [Composition.blocksFun]

/-- Applying `zetaUrnStateEquivVec` reads off the `i`-th box occupancy. -/
@[simp, grind =]
theorem zetaUrnStateEquivVec_apply (S N : ℕ) (σ : ZetaUrnState S N) (i : Fin N) :
    (zetaUrnStateEquivVec S N σ).1 i = σ.1.blocksFun (Fin.cast σ.2.symm i) := by
  dsimp only [zetaUrnStateEquivVec]
  rfl

/-- Exact number of micro-states: `((S - 1).choose (N - 1))` for `1 ≤ S` and `1 ≤ N`. -/
theorem card_zetaUrnState {S N : ℕ} (hS : 1 ≤ S) (hN : 1 ≤ N) :
    Fintype.card (ZetaUrnState S N) = (S - 1).choose (N - 1) := by
  rw [Fintype.card_subtype, Composition.card_filter_length_eq_choose hS hN]

/-- For `1 ≤ N ≤ S`, the micro-state space `ZetaUrnState S N` is nonempty. -/
theorem nonempty_zetaUrnState {S N : ℕ} (hN : 1 ≤ N) (hNS : N ≤ S) :
    Nonempty (ZetaUrnState S N) := by
  have hcard : 0 < Fintype.card (ZetaUrnState S N) := by
    rw [card_zetaUrnState (hN.trans hNS) hN]
    exact Nat.choose_pos (by omega)
  exact Fintype.card_pos_iff.mp hcard

/-! ### Energy, Power-Law Weights, and Partition Function -/

/-- Logarithmic energy `E_σ = ∑_{i=1}^N log s_i` of a zeta-urn micro-state `σ`. -/
noncomputable def zetaUrnEnergy {S N : ℕ} (σ : ZetaUrnState S N) : ℝ :=
  ∑ i : Fin N, Real.log ((zetaUrnStateEquivVec S N σ).1 i : ℝ)

/-- Definitional formula for `zetaUrnEnergy`. -/
theorem zetaUrnEnergy_def {S N : ℕ} (σ : ZetaUrnState S N) :
    zetaUrnEnergy σ = ∑ i : Fin N, Real.log ((zetaUrnStateEquivVec S N σ).1 i : ℝ) := by
  dsimp only [zetaUrnEnergy]

/-- `zetaUrnEnergy` expressed directly as the sum over blocks of `σ.1`. -/
theorem zetaUrnEnergy_eq_sum_blocksFun {S N : ℕ} (σ : ZetaUrnState S N) :
    zetaUrnEnergy σ = ∑ i : Fin σ.1.length, Real.log (σ.1.blocksFun i : ℝ) := by
  rw [zetaUrnEnergy_def]
  exact Equiv.sum_comp (finCongr σ.2.symm) fun j ↦ Real.log (σ.1.blocksFun j : ℝ)

/-- Every micro-state has nonnegative logarithmic energy. -/
theorem zetaUrnEnergy_nonneg {S N : ℕ} (σ : ZetaUrnState S N) : 0 ≤ zetaUrnEnergy σ := by
  rw [zetaUrnEnergy_def]
  refine Finset.sum_nonneg fun i _ ↦ Real.log_nonneg ?_
  exact_mod_cast (zetaUrnStateEquivVec S N σ).2.1 i

/-- Upper bound `zetaUrnEnergy σ ≤ N * Real.log S` for `1 ≤ S`. -/
theorem zetaUrnEnergy_le {S N : ℕ} (σ : ZetaUrnState S N) :
    zetaUrnEnergy σ ≤ (N : ℝ) * Real.log (S : ℝ) := by
  rw [zetaUrnEnergy_def]
  have hle : ∀ i : Fin N, Real.log ((zetaUrnStateEquivVec S N σ).1 i : ℝ) ≤ Real.log (S : ℝ) := by
    intro i
    have hi1 : 1 ≤ (zetaUrnStateEquivVec S N σ).1 i := (zetaUrnStateEquivVec S N σ).2.1 i
    have hiS : (zetaUrnStateEquivVec S N σ).1 i ≤ S := by
      have := σ.1.blocksFun_le (Fin.cast σ.2.symm i)
      simp
    exact Real.log_le_log (by exact_mod_cast hi1) (by exact_mod_cast hiS)
  calc
    ∑ i : Fin N, Real.log ((zetaUrnStateEquivVec S N σ).1 i : ℝ)
        ≤ ∑ _ : Fin N, Real.log (S : ℝ) := Finset.sum_le_sum fun i _ ↦ hle i
    _ = (N : ℝ) * Real.log (S : ℝ) := by simp

/-- Power-law single-box weight `w(s) = s^{-β}` for `s : ℕ`. -/
noncomputable def powerLawWeight (β : ℝ) (s : ℕ) : ℝ :=
  (s : ℝ) ^ (-β)

/-- Unfolding formula for `powerLawWeight`. -/
theorem powerLawWeight_def (β : ℝ) (s : ℕ) :
    powerLawWeight β s = (s : ℝ) ^ (-β) := by
  dsimp only [powerLawWeight]

private lemma exp_neg_mul_log_nat {k : ℕ} (hk : 1 ≤ k) (β : ℝ) :
    Real.exp (-β * Real.log (k : ℝ)) = powerLawWeight β k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [powerLawWeight_def, Real.rpow_def_of_pos hk_pos, mul_comm]

/-- Canonical partition function `Z_{S,N}(β) = ∑_σ exp(-β E_σ)`. -/
noncomputable def zetaUrnZ (S N : ℕ) (β : ℝ) : ℝ :=
  ∑ σ : ZetaUrnState S N, Real.exp (-β * zetaUrnEnergy σ)

/-- Defining formula for `zetaUrnZ`. -/
theorem zetaUrnZ_def (S N : ℕ) (β : ℝ) :
    zetaUrnZ S N β = ∑ σ : ZetaUrnState S N, Real.exp (-β * zetaUrnEnergy σ) := by
  dsimp only [zetaUrnZ]

/-- `zetaUrnZ` coincides with `MeasureTheory.gibbsPartition Measure.count β zetaUrnEnergy`. -/
theorem zetaUrnZ_eq_gibbsPartition (S N : ℕ) (β : ℝ) :
    zetaUrnZ S N β =
      MeasureTheory.gibbsPartition (Measure.count : Measure (ZetaUrnState S N))
        β zetaUrnEnergy := by
  rw [MeasureTheory.gibbsPartition_def, integral_count, zetaUrnZ_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  ring_nf

/-- Product-of-weights representation of `Z_{S,N}(β)` (`Eq. (ZSN)`). -/
theorem zetaUrnZ_eq_sum_prod_weight (S N : ℕ) (β : ℝ) :
    zetaUrnZ S N β =
      ∑ σ : ZetaUrnState S N,
        ∏ i : Fin N, powerLawWeight β ((zetaUrnStateEquivVec S N σ).1 i) := by
  rw [zetaUrnZ_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [zetaUrnEnergy_def, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [neg_mul, ← neg_mul]
  exact exp_neg_mul_log_nat ((zetaUrnStateEquivVec S N σ).2.1 i) β

/-- Explicit constrained-tuple `tsum` representation of `Z_{S,N}(β)` (`Eq. (ZSN)`). -/
theorem zetaUrnZ_eq_tsum_vec_weight (S N : ℕ) (β : ℝ) :
    zetaUrnZ S N β =
      ∑' s : {s : Fin N → ℕ // (∀ i, 1 ≤ s i) ∧ ∑ i, s i = S},
        ∏ i : Fin N, powerLawWeight β (s.1 i) := by
  rw [zetaUrnZ_eq_sum_prod_weight, ← tsum_fintype (L := .unconditional _)]
  exact (Equiv.tsum_eq (zetaUrnStateEquivVec S N).symm
    (fun σ ↦ ∏ i : Fin N, powerLawWeight β ((zetaUrnStateEquivVec S N σ).1 i))).symm.trans (by
      congr 1; funext s; simp)

/-- At `β = 0`, `Z_{S,N}(0) = (S - 1).choose (N - 1)` for `1 ≤ S` and `1 ≤ N`. -/
@[simp, grind =]
theorem zetaUrnZ_zero {S N : ℕ} (hS : 1 ≤ S) (hN : 1 ≤ N) :
    zetaUrnZ S N 0 = ((S - 1).choose (N - 1) : ℝ) := by
  simp [zetaUrnZ_def, card_zetaUrnState hS hN]

/-- `zetaUrnZ S N β` is always nonnegative. -/
theorem zetaUrnZ_nonneg (S N : ℕ) (β : ℝ) : 0 ≤ zetaUrnZ S N β :=
  Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- For `1 ≤ N ≤ S`, `zetaUrnZ S N β` is strictly positive for all `β : ℝ`. -/
theorem zetaUrnZ_pos {S N : ℕ} (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ) :
    0 < zetaUrnZ S N β := by
  obtain ⟨σ₀⟩ := nonempty_zetaUrnState hN hNS
  exact Finset.sum_pos' (fun _ _ ↦ (Real.exp_pos _).le)
    ⟨σ₀, Finset.mem_univ _, Real.exp_pos _⟩

/-- `zetaUrnZ S N` is antitone in inverse temperature `β`. -/
theorem zetaUrnZ_antitone (S N : ℕ) : Antitone (zetaUrnZ S N) := by
  intro β₁ β₂ hβ
  rw [zetaUrnZ_def, zetaUrnZ_def]
  refine Finset.sum_le_sum fun σ _ ↦ Real.exp_le_exp.mpr ?_
  have hE := zetaUrnEnergy_nonneg σ
  nlinarith

/-- First derivative of `zetaUrnZ S N` with respect to `β`. -/
theorem hasDerivAt_zetaUrnZ (S N : ℕ) (β : ℝ) :
    HasDerivAt (zetaUrnZ S N)
      (-∑ σ : ZetaUrnState S N, zetaUrnEnergy σ * Real.exp (-β * zetaUrnEnergy σ)) β := by
  have hfun : zetaUrnZ S N = fun b ↦ ∑ σ : ZetaUrnState S N, Real.exp (-b * zetaUrnEnergy σ) :=
    funext (zetaUrnZ_def S N)
  rw [hfun]
  have hd : ∀ σ ∈ (Finset.univ : Finset (ZetaUrnState S N)),
      HasDerivAt (fun b : ℝ ↦ Real.exp (-b * zetaUrnEnergy σ))
        (-(zetaUrnEnergy σ * Real.exp (-β * zetaUrnEnergy σ))) β := by
    intro σ _
    have hlin : HasDerivAt (fun b : ℝ ↦ -b * zetaUrnEnergy σ) (-zetaUrnEnergy σ) β := by
      simpa using ((hasDerivAt_id β).neg.mul_const (zetaUrnEnergy σ))
    simpa [mul_comm, neg_mul] using hlin.exp
  simpa [Finset.sum_neg_distrib] using HasDerivAt.fun_sum hd

/-- Derivative of `Real.log (zetaUrnZ S N β)` equals `-⟨E⟩_β`. -/
theorem hasDerivAt_log_zetaUrnZ {S N : ℕ} (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ) :
    HasDerivAt (fun b ↦ Real.log (zetaUrnZ S N b))
      (-(∑ σ : ZetaUrnState S N, zetaUrnEnergy σ * Real.exp (-β * zetaUrnEnergy σ)) /
        zetaUrnZ S N β) β := by
  simpa [neg_div] using (hasDerivAt_zetaUrnZ S N β).log (zetaUrnZ_pos hN hNS β).ne'

private lemma hasDerivAt_neg_energy_sum_div {S N : ℕ} (hN : 1 ≤ N) (hNS : N ≤ S) (b : ℝ) :
    HasDerivAt
      (fun x ↦ -(∑ σ : ZetaUrnState S N, zetaUrnEnergy σ * Real.exp (-x * zetaUrnEnergy σ)) /
        zetaUrnZ S N x)
      ((∑ σ : ZetaUrnState S N,
          (zetaUrnEnergy σ) ^ 2 * Real.exp (-b * zetaUrnEnergy σ) * zetaUrnZ S N b -
        (∑ σ : ZetaUrnState S N, zetaUrnEnergy σ * Real.exp (-b * zetaUrnEnergy σ)) ^ 2) /
          (zetaUrnZ S N b) ^ 2) b := by
  have hnum : HasDerivAt
      (fun x ↦ -(∑ σ : ZetaUrnState S N, zetaUrnEnergy σ * Real.exp (-x * zetaUrnEnergy σ)))
      (∑ σ : ZetaUrnState S N, (zetaUrnEnergy σ) ^ 2 * Real.exp (-b * zetaUrnEnergy σ)) b := by
    have hsub : ∀ σ ∈ (Finset.univ : Finset (ZetaUrnState S N)),
        HasDerivAt (fun x : ℝ ↦ zetaUrnEnergy σ * Real.exp (-x * zetaUrnEnergy σ))
          (-(zetaUrnEnergy σ ^ 2 * Real.exp (-b * zetaUrnEnergy σ))) b := by
      intro σ _
      have hlin : HasDerivAt (fun x : ℝ ↦ -x * zetaUrnEnergy σ) (-zetaUrnEnergy σ) b := by
        simpa using ((hasDerivAt_id b).neg.mul_const (zetaUrnEnergy σ))
      exact ((hlin.exp).const_mul (zetaUrnEnergy σ)).congr_deriv (by rw [neg_mul]; ring)
    exact (HasDerivAt.fun_sum hsub).neg.congr_deriv (by simp [Finset.sum_neg_distrib])
  refine (hnum.div (hasDerivAt_zetaUrnZ S N b) (zetaUrnZ_pos hN hNS b).ne').congr_deriv ?_
  rw [Finset.sum_mul]
  ring

/-- Twice differentiability of `b ↦ Real.log (zetaUrnZ S N b)` and exact second derivative
formula `(log Z)''(β) = Var_β(E) ≥ 0`. -/
theorem hasDerivAt_deriv_log_zetaUrnZ {S N : ℕ} (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ) :
    HasDerivAt (fun b ↦ deriv (fun x ↦ Real.log (zetaUrnZ S N x)) b)
      ((∑ σ : ZetaUrnState S N,
          (zetaUrnEnergy σ) ^ 2 * Real.exp (-β * zetaUrnEnergy σ) * zetaUrnZ S N β -
        (∑ σ : ZetaUrnState S N, zetaUrnEnergy σ * Real.exp (-β * zetaUrnEnergy σ)) ^ 2) /
          (zetaUrnZ S N β) ^ 2) β := by
  have hderiv : (fun b ↦ deriv (fun x ↦ Real.log (zetaUrnZ S N x)) b) =
      fun b ↦ -(∑ σ : ZetaUrnState S N, zetaUrnEnergy σ * Real.exp (-b * zetaUrnEnergy σ)) /
        zetaUrnZ S N b :=
    funext fun b ↦ (hasDerivAt_log_zetaUrnZ hN hNS b).deriv
  rw [hderiv]
  exact hasDerivAt_neg_energy_sum_div hN hNS β

/-- Expectation `-deriv (fun b ↦ Real.log (zetaUrnZ S N b)) β` is antitone in `β`. -/
theorem energyExpectation_antitone {S N : ℕ} (hN : 1 ≤ N) (hNS : N ≤ S) :
    Monotone (fun b ↦ deriv (fun x ↦ Real.log (zetaUrnZ S N x)) b) := by
  have hderiv : (fun b ↦ deriv (fun x ↦ Real.log (zetaUrnZ S N x)) b) =
      fun b ↦ -(∑ σ : ZetaUrnState S N, zetaUrnEnergy σ * Real.exp (-b * zetaUrnEnergy σ)) /
        zetaUrnZ S N b :=
    funext fun b ↦ (hasDerivAt_log_zetaUrnZ hN hNS b).deriv
  rw [hderiv]
  refine monotone_of_deriv_nonneg
    (fun b ↦ (hasDerivAt_neg_energy_sum_div hN hNS b).differentiableAt) fun b ↦ ?_
  rw [(hasDerivAt_neg_energy_sum_div hN hNS b).deriv]
  refine div_nonneg ?_ (sq_nonneg _)
  let w : ZetaUrnState S N → ℝ := fun σ ↦ Real.exp (-b * zetaUrnEnergy σ)
  have hw : ∀ σ ∈ Finset.univ, 0 ≤ w σ := fun σ _ ↦ (Real.exp_pos _).le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZetaUrnState S N))
    (fun σ ↦ zetaUrnEnergy σ * Real.sqrt (w σ)) (fun σ ↦ Real.sqrt (w σ))
  have h1 : (∑ σ : ZetaUrnState S N, (zetaUrnEnergy σ * Real.sqrt (w σ)) * Real.sqrt (w σ)) ^ 2 =
      (∑ σ : ZetaUrnState S N, zetaUrnEnergy σ * w σ) ^ 2 := by
    congr 1
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [mul_assoc, Real.mul_self_sqrt (hw σ hσ)]
  have h2 : (∑ σ : ZetaUrnState S N, (zetaUrnEnergy σ * Real.sqrt (w σ)) ^ 2) =
      ∑ σ : ZetaUrnState S N, (zetaUrnEnergy σ) ^ 2 * w σ := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw σ hσ)]
  have h3 : (∑ σ : ZetaUrnState S N, (Real.sqrt (w σ)) ^ 2) = zetaUrnZ S N b := by
    rw [zetaUrnZ_def]
    refine Finset.sum_congr rfl fun σ hσ ↦ Real.sq_sqrt (hw σ hσ)
  rw [h1, h2, h3] at hcs
  rw [← Finset.sum_mul]
  dsimp only [w] at hcs
  linarith

/-- `β ↦ Real.log (zetaUrnZ S N β)` is convex on `ℝ` for `1 ≤ N ≤ S`. -/
theorem convexOn_log_zetaUrnZ {S N : ℕ} (hN : 1 ≤ N) (hNS : N ≤ S) :
    ConvexOn ℝ Set.univ (fun b ↦ Real.log (zetaUrnZ S N b)) := by
  have hdiff : ∀ b : ℝ, DifferentiableAt ℝ (fun x ↦ Real.log (zetaUrnZ S N x)) b :=
    fun b ↦ (hasDerivAt_log_zetaUrnZ hN hNS b).differentiableAt
  refine MonotoneOn.convexOn_of_deriv convex_univ
    (continuous_iff_continuousAt.mpr fun b ↦ (hdiff b).continuousAt).continuousOn
    (fun b _ ↦ (hdiff b).differentiableWithinAt) ?_
  intro b _ c _ hbc
  exact energyExpectation_antitone hN hNS hbc

/-! ### Gibbs Measure, PMF, and Helmholtz Free Energy -/

/-- Gibbs probability mass function `p_σ = exp(-β E_σ) / Z_{S,N}(β)` on `ZetaUrnState S N`. -/
noncomputable def zetaUrnPMF (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ) :
    PMF (ZetaUrnState S N) :=
  PMF.ofFintype (fun σ ↦ ENNReal.ofReal (Real.exp (-β * zetaUrnEnergy σ) / zetaUrnZ S N β))
    (by
      have hZ : 0 < zetaUrnZ S N β := zetaUrnZ_pos hN hNS β
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (Real.exp_pos _).le hZ.le)]
      rw [← Finset.sum_div, ← zetaUrnZ_def, div_self hZ.ne', ENNReal.ofReal_one])

/-- Evaluating `zetaUrnPMF` at micro-state `σ`. -/
@[simp, grind =]
theorem zetaUrnPMF_apply (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ)
    (σ : ZetaUrnState S N) :
    zetaUrnPMF S N hN hNS β σ =
      ENNReal.ofReal (Real.exp (-β * zetaUrnEnergy σ) / zetaUrnZ S N β) := by
  dsimp only [zetaUrnPMF]
  rw [PMF.ofFintype_apply]

/-- Real-valued probability `(zetaUrnPMF S N hN hNS β σ).toReal`. -/
theorem zetaUrnPMF_toReal (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ)
    (σ : ZetaUrnState S N) :
    (zetaUrnPMF S N hN hNS β σ).toReal = Real.exp (-β * zetaUrnEnergy σ) / zetaUrnZ S N β := by
  have hZ : 0 < zetaUrnZ S N β := zetaUrnZ_pos hN hNS β
  rw [zetaUrnPMF_apply, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le)]

/-- Every micro-state has strictly positive Gibbs probability. -/
theorem zetaUrnPMF_pos (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ)
    (σ : ZetaUrnState S N) : 0 < zetaUrnPMF S N hN hNS β σ := by
  rw [zetaUrnPMF_apply, ENNReal.ofReal_pos]
  exact div_pos (Real.exp_pos _) (zetaUrnZ_pos hN hNS β)

/-- The support of `zetaUrnPMF S N hN hNS β` is all of `ZetaUrnState S N`. -/
@[simp]
theorem support_zetaUrnPMF (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ) :
    (zetaUrnPMF S N hN hNS β).support = Set.univ := by
  ext σ
  simp only [Set.mem_univ, iff_true, PMF.mem_support_iff]
  exact (zetaUrnPMF_pos S N hN hNS β σ).ne'

/-- `zetaUrnPMF.toMeasure` agrees with `MeasureTheory.gibbsMeasure`. -/
theorem zetaUrnPMF_toMeasure_eq_gibbsMeasure (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ) :
    (zetaUrnPMF S N hN hNS β).toMeasure =
      MeasureTheory.gibbsMeasure (Measure.count : Measure (ZetaUrnState S N)) β zetaUrnEnergy := by
  refine Measure.ext fun s hs ↦ ?_
  rw [PMF.toMeasure_apply_fintype, MeasureTheory.gibbsMeasure_apply, ← lintegral_indicator hs,
    MeasureTheory.lintegral_count, tsum_fintype (L := .unconditional _),
    ← zetaUrnZ_eq_gibbsPartition]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : σ ∈ s
  · simp [hσ, ← neg_mul]
  · simp [hσ]

/-- Helmholtz free energy `F(β) = -(1 / β) log Z_{S,N}(β)`. -/
noncomputable def zetaUrnFreeEnergy (S N : ℕ) (β : ℝ) : ℝ :=
  MeasureTheory.helmholtzFreeEnergy (Measure.count : Measure (ZetaUrnState S N)) β zetaUrnEnergy

/-- Defining formula `zetaUrnFreeEnergy S N β = -Real.log (zetaUrnZ S N β) / β`. -/
theorem zetaUrnFreeEnergy_eq_neg_div_log_Z (S N : ℕ) (β : ℝ) :
    zetaUrnFreeEnergy S N β = -Real.log (zetaUrnZ S N β) / β := by
  rw [zetaUrnFreeEnergy, MeasureTheory.helmholtzFreeEnergy_def,
    MeasureTheory.logPartition_def, ← zetaUrnZ_eq_gibbsPartition]

end Papers.arxiv_2307_14472
