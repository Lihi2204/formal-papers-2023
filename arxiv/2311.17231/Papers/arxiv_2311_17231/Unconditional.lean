module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meher Elijah Lippmann, Kevin J. McGown,
   "The counting function for Elkies primes", arXiv:2311.17231,
   https://arxiv.org/abs/2311.17231, DOI: https://doi.org/10.1016/j.jnt.2024.12.009. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LFunctions.DirichletSmoothedExplicit
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2311_17231.Defs

import Papers.arxiv_2311_17231.CharSumBound
import Papers.arxiv_2311_17231.HadamardLaurent
import Papers.arxiv_2311_17231.TheoremOne
import Papers.arxiv_2311_17231.TheoremTwo

/-!
# Headline Forms (`arXiv:2311.17231`)

This dedicated leaf module provides headline aliases of the conditional results in Lippmann and
McGown (`arXiv:2311.17231`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), taking explicit `RiemannHypothesis`, `χ.RiemannHypothesis`, and
`GeneralizedRiemannHypothesis` hypotheses matching the source paper's `"Assume GRH"` statements.

## Main declarations (`namespace Papers.«arxiv-2311.17231».Headline`)

* Zero-sum bounds: `tsum_inv_norm_zetaNontrivialZero_le`,
  `tsum_inv_norm_nontrivialZero_le`.
* Proposition 1: `abs_weightedPsiZeta_sub_half_le`,
  `norm_weightedPsi_le_constC2Odd_self`, `norm_weightedPsi_le_of_odd`,
  `norm_weightedPsi_le_of_even`, `norm_weightedPsi_le`.
* Theorem 1: `exists_elkiesPrime`, `leastElkiesPrime`, `leastElkiesPrime_isElkiesPrime`,
  `leastElkiesPrime_le_of_isElkiesPrime`, `leastElkiesPrime_spec`, `exists_elkiesPrime_le`,
  `leastElkiesPrime_le`, `leastElkiesPrime_le_nine_mul_log_sq`,
  `exists_leastElkiesPrime_le_const_mul_log_sq`.
* Theorem 2: `exists_norm_thetaTwist_le`, `exists_norm_primeCharSum_le`,
  `elkiesCounting_sub_half_primeCounting_bound`, `elkiesCounting_isBigO`,
  `elkiesCountingLt_isBigO`, `elkiesCounting_isEquivalent_half_primeCounting`,
  `elkiesCountingLt_isEquivalent_half_primeCounting`.

## Source correspondence

* `arXiv:2311.17231`, `elkies_primes_paper_to_submit_AMS.tex`: Abstract (lines 41–51),
  Theorem 1 (`\label{T:1}`, lines 111–116), Theorem 2 (`\label{T:2}`, lines 125–136),
  and Proposition 1 (`\label{prop:charsum}`, lines 148–175).
-/

public section

open Asymptotics Filter

namespace Papers.arxiv_2311_17231.Headline

/-! ### 1. Zero-Sum Bounds (Section 2, Proof of Proposition 1) -/

/-- Headline form of `tsum_inv_norm_zetaNontrivialZero_le_of_rh`:
`∑' ρ, m_ρ / ‖ρ (ρ + 1)‖ ≤ γ + 2 - log (4 π)` under `RiemannHypothesis`. -/
theorem tsum_inv_norm_zetaNontrivialZero_le (hRH : RiemannHypothesis) :
    ∑' ρ : ℂ, (zetaNontrivialZeroOrder ρ : ℝ) / ‖ρ * (ρ + 1)‖ ≤
      Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi) :=
  Papers.arxiv_2311_17231.tsum_inv_norm_zetaNontrivialZero_le_of_rh hRH

/-- Headline form of `tsum_inv_norm_nontrivialZero_le_of_grh`:
for a nonprincipal primitive character `χ` modulo `m` satisfying `χ.RiemannHypothesis`,
`∑' ρ, m_ρ / ‖ρ (ρ + 1)‖ ≤ (2 / 3) (log m + 5 / 3)`. -/
theorem tsum_inv_norm_nontrivialZero_le {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (hGRH : χ.RiemannHypothesis) :
    ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖ ≤
      (2 / 3 : ℝ) * (Real.log (m : ℝ) + 5 / 3) :=
  Papers.arxiv_2311_17231.tsum_inv_norm_nontrivialZero_le_of_grh hχ hne hGRH

/-! ### 2. Proposition 1 (`\label{prop:charsum}`): Explicit Riesz-Weighted Sums -/

/-- Headline form of Proposition 1, Part (1) (`abs_weightedPsiZeta_sub_half_le_of_rh`):
for all real `2 ≤ X₀ ≤ X`, `|weightedPsiZeta X - X / 2| ≤ constC1 X₀ * √X`. -/
theorem abs_weightedPsiZeta_sub_half_le (hRH : RiemannHypothesis)
    {X₀ X : ℝ} (hX₀ : 2 ≤ X₀) (hX : X₀ ≤ X) :
    |weightedPsiZeta X - X / 2| ≤ constC1 X₀ * Real.sqrt X :=
  Papers.arxiv_2311_17231.abs_weightedPsiZeta_sub_half_le_of_rh hRH hX₀ hX

/-- Headline form of `norm_weightedPsi_le_constC2Odd_self_of_grh`: for an odd nonprincipal
primitive character `χ` modulo `m` and `X ≥ 10`,
`‖∑_{n ≤ X} Λ(n) χ(n) (1 - n / X)‖ ≤ constC2Odd m X * √X * log m`. -/
theorem norm_weightedPsi_le_constC2Odd_self {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) (hRH : χ.RiemannHypothesis)
    {X : ℝ} (hX : 10 ≤ X) :
    ‖DirichletCharacter.weightedPsi X χ‖ ≤
      constC2Odd (m : ℝ) X * Real.sqrt X * Real.log (m : ℝ) :=
  Papers.arxiv_2311_17231.norm_weightedPsi_le_constC2Odd_self_of_grh hχ hne ho hRH hX

/-- Headline form of Proposition 1, Part (2) for odd characters
(`norm_weightedPsi_le_of_odd_of_grh`). -/
theorem norm_weightedPsi_le_of_odd {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) (hRH : χ.RiemannHypothesis)
    {m₀ X₀ X : ℝ} (hm₀ : 3 ≤ m₀) (hm : m₀ ≤ (m : ℝ)) (hX₀ : 10 ≤ X₀) (hX : X₀ ≤ X) :
    ‖DirichletCharacter.weightedPsi X χ‖ ≤
      constC2Odd m₀ X₀ * Real.sqrt X * Real.log (m : ℝ) :=
  Papers.arxiv_2311_17231.norm_weightedPsi_le_of_odd_of_grh hχ hne ho hRH hm₀ hm hX₀ hX

/-- Headline form of Proposition 1, Part (2) for even characters
(`norm_weightedPsi_le_of_even_of_grh`). -/
theorem norm_weightedPsi_le_of_even {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) (hRH : χ.RiemannHypothesis)
    {m₀ X₀ X : ℝ} (hm₀ : 3 ≤ m₀) (hm : m₀ ≤ (m : ℝ)) (hX₀ : 10 ≤ X₀) (hX : X₀ ≤ X) :
    ‖DirichletCharacter.weightedPsi X χ‖ ≤
      constC2Even m₀ X₀ * Real.sqrt X * Real.log (m : ℝ) :=
  Papers.arxiv_2311_17231.norm_weightedPsi_le_of_even_of_grh hχ hne he hRH hm₀ hm hX₀ hX

/-- Headline form of Proposition 1, Part (2) (`norm_weightedPsi_le_of_grh`). -/
theorem norm_weightedPsi_le {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (hRH : χ.RiemannHypothesis)
    {m₀ X₀ X : ℝ} (hm₀ : 3 ≤ m₀) (hm : m₀ ≤ (m : ℝ)) (hX₀ : 10 ≤ X₀) (hX : X₀ ≤ X) :
    ‖DirichletCharacter.weightedPsi X χ‖ ≤
      (by classical exact if χ.Odd then constC2Odd m₀ X₀ else constC2Even m₀ X₀) *
        Real.sqrt X * Real.log (m : ℝ) :=
  Papers.arxiv_2311_17231.norm_weightedPsi_le_of_grh hχ hne hRH hm₀ hm hX₀ hX

/-! ### 3. Theorem 1 (`\label{T:1}`): Least Elkies Prime -/

/-- Headline form of `exists_elkiesPrime_of_grh`: under GRH, every Weierstrass curve `E` over a
finite field `F` with `elkiesDiscr E ≠ 0` admits an Elkies prime. -/
theorem exists_elkiesPrime {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    ∃ ℓ : ℕ, IsElkiesPrime E ℓ :=
  Papers.arxiv_2311_17231.exists_elkiesPrime_of_grh E hdisc hGRH

/-- Headline definition of the least Elkies prime of a Weierstrass curve `E` over a finite field
`F` with `elkiesDiscr E ≠ 0` under GRH. -/
noncomputable def leastElkiesPrime {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) : ℕ :=
  Papers.arxiv_2311_17231.leastElkiesPrime_of_grh E hdisc hGRH

/-- Headline form of `leastElkiesPrime_isElkiesPrime_of_grh`:
`leastElkiesPrime E hdisc hGRH` is an Elkies prime for `E`. -/
theorem leastElkiesPrime_isElkiesPrime {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    IsElkiesPrime E (leastElkiesPrime E hdisc hGRH) :=
  Papers.arxiv_2311_17231.leastElkiesPrime_isElkiesPrime_of_grh E hdisc hGRH

/-- Headline form of `leastElkiesPrime_le_of_isElkiesPrime_of_grh`:
`leastElkiesPrime E hdisc hGRH ≤ ℓ` for every Elkies prime `ℓ` of `E`. -/
theorem leastElkiesPrime_le_of_isElkiesPrime {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) {ℓ : ℕ} (hℓ : IsElkiesPrime E ℓ) :
    leastElkiesPrime E hdisc hGRH ≤ ℓ :=
  Papers.arxiv_2311_17231.leastElkiesPrime_le_of_isElkiesPrime_of_grh E hdisc hGRH hℓ

/-- Headline form of `leastElkiesPrime_spec_of_grh`: complete minimality specification of
`leastElkiesPrime`. -/
theorem leastElkiesPrime_spec {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    IsElkiesPrime E (leastElkiesPrime E hdisc hGRH) ∧
      ∀ ℓ : ℕ, IsElkiesPrime E ℓ → leastElkiesPrime E hdisc hGRH ≤ ℓ :=
  Papers.arxiv_2311_17231.leastElkiesPrime_spec_of_grh E hdisc hGRH

/-- Headline form of `exists_elkiesPrime_le_of_grh` (Theorem 1): under GRH, for `q ≥ 10^9` and
`elkiesDiscr E ≠ 0`, there exists an Elkies prime `ℓ ≤ (2 * log (4 q) + 4)^2`. -/
theorem exists_elkiesPrime_le {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) (hq : 10 ^ 9 ≤ Nat.card F)
    (hGRH : GeneralizedRiemannHypothesis) :
    ∃ ℓ : ℕ, IsElkiesPrime E ℓ ∧ (ℓ : ℝ) ≤ (2 * Real.log (4 * (Nat.card F : ℝ)) + 4) ^ 2 :=
  Papers.arxiv_2311_17231.exists_elkiesPrime_le_of_grh E hdisc hq hGRH

/-- Headline form of Theorem 1 (`leastElkiesPrime_le_of_grh`): under GRH, for `q ≥ 10^9` and
`elkiesDiscr E ≠ 0`, `leastElkiesPrime E hdisc hGRH ≤ (2 * log (4 q) + 4)^2`. -/
theorem leastElkiesPrime_le {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) (hq : 10 ^ 9 ≤ Nat.card F)
    (hGRH : GeneralizedRiemannHypothesis) :
    (leastElkiesPrime E hdisc hGRH : ℝ) ≤ (2 * Real.log (4 * (Nat.card F : ℝ)) + 4) ^ 2 :=
  Papers.arxiv_2311_17231.leastElkiesPrime_le_of_grh E hdisc hq hGRH

/-- Headline form of `leastElkiesPrime_le_nine_mul_log_sq_of_grh`: under GRH, for `q ≥ 10^9` and
`elkiesDiscr E ≠ 0`, `leastElkiesPrime E hdisc hGRH ≤ 9 * (log q)^2`. -/
theorem leastElkiesPrime_le_nine_mul_log_sq {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) (hq : 10 ^ 9 ≤ Nat.card F)
    (hGRH : GeneralizedRiemannHypothesis) :
    (leastElkiesPrime E hdisc hGRH : ℝ) ≤ 9 * (Real.log (Nat.card F : ℝ)) ^ 2 :=
  Papers.arxiv_2311_17231.leastElkiesPrime_le_nine_mul_log_sq_of_grh E hdisc hq hGRH

universe u in
/-- Headline form of Theorem 1's asymptotic corollary
(`exists_leastElkiesPrime_le_const_mul_log_sq_of_grh`): under GRH, there is an absolute constant
`C > 0` such that `leastElkiesPrime E hdisc hGRH ≤ C * (log q)^2` uniformly over all finite
fields `F`. -/
theorem exists_leastElkiesPrime_le_const_mul_log_sq (hGRH : GeneralizedRiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [Field F] [Finite F] (E : WeierstrassCurve F)
      (hdisc : elkiesDiscr E ≠ 0),
        (leastElkiesPrime E hdisc hGRH : ℝ) ≤ C * (Real.log (Nat.card F : ℝ)) ^ 2 :=
  Papers.arxiv_2311_17231.exists_leastElkiesPrime_le_const_mul_log_sq_of_grh hGRH

/-! ### 4. Theorem 2 (`\label{T:2}`): Elkies Prime Counting Function -/

/-- Headline form of `exists_norm_thetaTwist_le_of_grh`: there exists `C > 0` such that for
every primitive non-principal character `χ` modulo `m` satisfying `χ.RiemannHypothesis` and every
`X ≥ 2`, `‖∑_{p ≤ X} χ(p) log p‖ ≤ C √X (log (m X))^2`. -/
theorem exists_norm_thetaTwist_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      χ.IsPrimitive → χ ≠ 1 → χ.RiemannHypothesis → ∀ X : ℝ, 2 ≤ X →
        ‖∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, χ p * (Real.log p : ℂ)‖ ≤
          C * Real.sqrt X * (Real.log ((m : ℝ) * X)) ^ 2 :=
  Papers.arxiv_2311_17231.exists_norm_thetaTwist_le_of_grh

/-- Headline form of `exists_norm_primeCharSum_le_of_grh`: there exists `C > 0` such that for
every primitive non-principal character `χ` modulo `m` satisfying `χ.RiemannHypothesis` and every
`X ≥ 2`, `‖∑_{p ≤ X} χ(p)‖ ≤ C √X (log (m X))^2 / log X`. -/
theorem exists_norm_primeCharSum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      χ.IsPrimitive → χ ≠ 1 → χ.RiemannHypothesis → ∀ X : ℝ, 2 ≤ X →
        ‖∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, χ p‖ ≤
          C * Real.sqrt X * (Real.log ((m : ℝ) * X)) ^ 2 / Real.log X :=
  Papers.arxiv_2311_17231.exists_norm_primeCharSum_le_of_grh

universe u in
/-- Headline form of Theorem 2's uniform error bound
(`elkiesCounting_sub_half_primeCounting_bound_of_grh`). -/
theorem elkiesCounting_sub_half_primeCounting_bound (hGRH : GeneralizedRiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [Field F] [Finite F] (E : WeierstrassCurve F),
      elkiesDiscr E ≠ 0 → ∀ X : ℝ, 2 ≤ X →
        |(elkiesCounting E X : ℝ) - (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2| ≤
          C * (Real.sqrt X * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 / Real.log X) :=
  Papers.arxiv_2311_17231.elkiesCounting_sub_half_primeCounting_bound_of_grh hGRH

/-- Headline form of Theorem 2 (`elkiesCounting_isBigO_of_grh`):
`N_E(X) - π(⌊X⌋₊) / 2 = O(√X (log (q X))^2 / log X)` as `X → ∞`. -/
theorem elkiesCounting_isBigO {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    (fun X : ℝ ↦ (elkiesCounting E X : ℝ) - (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2) =O[atTop]
      (fun X : ℝ ↦ Real.sqrt X * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 / Real.log X) :=
  Papers.arxiv_2311_17231.elkiesCounting_isBigO_of_grh E hdisc hGRH

/-- Headline form of Theorem 2 for strict inequality `ℓ < X`
(`elkiesCountingLt_isBigO_of_grh`). -/
theorem elkiesCountingLt_isBigO {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    (fun X : ℝ ↦ (elkiesCountingLt E X : ℝ) - (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2) =O[atTop]
      (fun X : ℝ ↦ Real.sqrt X * (Real.log ((Nat.card F : ℝ) * X)) ^ 2 / Real.log X) :=
  Papers.arxiv_2311_17231.elkiesCountingLt_isBigO_of_grh E hdisc hGRH

/-- Headline form of the corollary to Theorem 2
(`elkiesCounting_isEquivalent_half_primeCounting_of_grh`): `N_E(X) ~ π(⌊X⌋₊) / 2` as `X → ∞`. -/
theorem elkiesCounting_isEquivalent_half_primeCounting {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    (fun X : ℝ ↦ (elkiesCounting E X : ℝ)) ~[atTop]
      (fun X : ℝ ↦ (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2) :=
  Papers.arxiv_2311_17231.elkiesCounting_isEquivalent_half_primeCounting_of_grh E hdisc hGRH

/-- Headline form of the corollary to Theorem 2 for strict inequality `ℓ < X`
(`elkiesCountingLt_isEquivalent_half_primeCounting_of_grh`). -/
theorem elkiesCountingLt_isEquivalent_half_primeCounting {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    (fun X : ℝ ↦ (elkiesCountingLt E X : ℝ)) ~[atTop]
      (fun X : ℝ ↦ (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2) :=
  Papers.arxiv_2311_17231.elkiesCountingLt_isEquivalent_half_primeCounting_of_grh E hdisc hGRH

end Papers.arxiv_2311_17231.Headline
