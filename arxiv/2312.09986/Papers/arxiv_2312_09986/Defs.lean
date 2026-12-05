module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly J. Harry, "Computing the
   $q$-Multiplicity of the Positive Roots of $\mathfrak{sl}_{r+1}(\mathbb{C})$ and Products of
   Fibonacci Numbers", arXiv:2312.09986 (v2), https://arxiv.org/abs/2312.09986v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.RootSystem.KostantQPartition

/-!
# Kostant's Partition Function, Its $q$-Analog, and Weyl Alternation Sets

This module provides paper-aligned notation aliases and recalls for Lusztig's $q$-analog
$\wp_q(\xi)$ of Kostant's partition function, the Weyl alternation set $\mathcal{A}(\lambda, \mu)$,
and the $q$-multiplicity $m_q(\lambda, \mu)$ from
`PaperLib.LinearAlgebra.RootSystem.KostantQPartition`, together with the nonnegative simple-root
cone height $h(\xi)$ on a root pairing with a chosen base.

## Main definitions

* `Papers.arxiv_2312_09986.qKostantPartition`: transparent alias for
  `RootPairing.kostantQPartition`, the $q$-analog $\wp_q(\xi) \in \mathbb{Z}[q]$.
* `Papers.arxiv_2312_09986.weylAlternationSet`: transparent alias for
  `RootPairing.weylAlternationSet`, the Weyl alternation set $\mathcal{A}(\lambda, \mu)$.
* `Papers.arxiv_2312_09986.qWeightMultiplicity`: transparent alias for
  `RootPairing.kostantQMultiplicity`, the $q$-multiplicity $m_q(\lambda, \mu)$.
* `Papers.arxiv_2312_09986.rootConeHeight`: height $h(\xi)$ of a weight in the positive root
  cone.

## Source correspondence

* `ArticleForTypeA_Edit_.tex` Definition 1.1 (`weylAlternationSet`), Definition 1.2
  (`qKostantPartition`), Equation (1) (`\label{KWMF}`, `RootPairing.kostantMultiplicity`),
  Definition 1.2 / Equation (4) (`\label{q-analog}`, `qWeightMultiplicity`), and Definition 3.3
  (`rootConeHeight`), `arXiv:2312.09986v2`.
-/

public section

namespace Papers.arxiv_2312_09986

open TauCeti RootPairing

/-- The $q$-analog `\wp_q(\xi) \in \mathbb{Z}[q]` of Kostant's partition function, where the
coefficient of `q ^ k` counts Kostant partitions of `ξ` into `k` positive roots. -/
noncomputable abbrev qKostantPartition := @RootPairing.kostantQPartition

/-- The Weyl alternation set `\mathcal{A}(\lambda, \mu)`, consisting of Weyl group elements
`w` such that `\wp(w \cdot \lambda - \mu) > 0`. -/
noncomputable abbrev weylAlternationSet := @RootPairing.weylAlternationSet

/-- The $q$-analog `m_q(\lambda, \mu)` of Kostant's weight multiplicity formula. -/
noncomputable abbrev qWeightMultiplicity := @RootPairing.kostantQMultiplicity

section BasePartitionDefs

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [CharZero R] (P : RootPairing ι R M N) [Finite ι] (b : P.Base)

/-- Definitional unfolding of `qKostantPartition`. -/
theorem qKostantPartition_def (ξ : M) :
    qKostantPartition P b ξ =
      ∑ᶠ c : {c : ι → ℕ // IsKostantPartition P b ξ c},
        Polynomial.X ^ kostantPartitionPartCount P b c.1 :=
  RootPairing.kostantQPartition_def P b ξ

/-- Evaluating `\wp_q(\xi)` at `q = 1` recovers `TauCeti.kostantPartition P b ξ`. -/
theorem eval_one_qKostantPartition (ξ : M) :
    (qKostantPartition P b ξ).eval 1 = (TauCeti.kostantPartition P b ξ : ℤ) :=
  RootPairing.eval_one_kostantQPartition P b ξ

/-- The `q^k`-coefficient of `\wp_q(\xi)` counts Kostant partitions of `ξ` into `k` positive
roots (counted with multiplicity). -/
theorem coeff_qKostantPartition (ξ : M) (k : ℕ) :
    (qKostantPartition P b ξ).coeff k =
      (Nat.card {c : ι → ℕ //
        IsKostantPartition P b ξ c ∧ kostantPartitionPartCount P b c = k} : ℤ) :=
  RootPairing.coeff_kostantQPartition P b ξ k

/-- The $q$-analog of Kostant's partition function at the zero weight equals `1`. -/
theorem qKostantPartition_zero : qKostantPartition P b 0 = 1 :=
  RootPairing.kostantQPartition_zero P b

section WeylMultiplicity

/-- Membership in the Weyl alternation set `\mathcal{A}(\lambda, \mu)`. -/
theorem mem_weylAlternationSet_iff [Invertible (2 : R)] [Fintype P.weylGroup]
    {lam mu : M} {w : P.weylGroup} :
    w ∈ weylAlternationSet P b lam mu ↔
      0 < TauCeti.kostantPartition P b (TauCeti.dotAction P b w lam - mu) :=
  RootPairing.mem_weylAlternationSet P b

/-- Characterization of membership in `\mathcal{A}(\lambda, \mu)` by existence of a Kostant
partition. -/
theorem mem_weylAlternationSet_iff_exists [Invertible (2 : R)] [Fintype P.weylGroup]
    {lam mu : M} {w : P.weylGroup} :
    w ∈ weylAlternationSet P b lam mu ↔
      ∃ c, IsKostantPartition P b (TauCeti.dotAction P b w lam - mu) c :=
  RootPairing.mem_weylAlternationSet_iff_exists P b

/-- Evaluating `m_q(\lambda, \mu)` at `q = 1` recovers `RootPairing.kostantMultiplicity`. -/
theorem eval_one_qWeightMultiplicity [IsDomain R] [Invertible (2 : R)]
    [P.IsCrystallographic] [P.IsReduced] [Fintype P.weylGroup] (lam mu : M) :
    (qWeightMultiplicity P b lam mu).eval 1 = P.kostantMultiplicity b lam mu :=
  RootPairing.eval_one_kostantQMultiplicity P b lam mu

/-- The $q$-multiplicity sum restricts to the Weyl alternation set `\mathcal{A}(\lambda, \mu)`. -/
theorem qWeightMultiplicity_eq_sum_weylAlternationSet [IsDomain R] [Invertible (2 : R)]
    [P.IsCrystallographic] [P.IsReduced] [Fintype P.weylGroup] (lam mu : M) :
    qWeightMultiplicity P b lam mu =
      ∑ w ∈ weylAlternationSet P b lam mu,
        (weylSign P b w : ℤ) • qKostantPartition P b (TauCeti.dotAction P b w lam - mu) :=
  RootPairing.kostantQMultiplicity_eq_sum_weylAlternationSet P b lam mu

end WeylMultiplicity

end BasePartitionDefs

section HeightDef

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base)

/-- The height `h(\xi)` of a weight `ξ` in the positive root cone, defined as the sum of its
nonnegative simple-root coefficients (and `0` outside the positive root cone). -/
noncomputable def rootConeHeight (ξ : M) : ℕ :=
  by
    classical
    exact if h : ∃ c : b.support → ℕ, ∑ i : b.support, (c i : R) • P.root i.1 = ξ then
      ∑ i : b.support, h.choose i
    else 0

/-- Definitional unfolding of `rootConeHeight` on the nonnegative simple-root cone. -/
theorem rootConeHeight_def (ξ : M)
    (h : ∃ c : b.support → ℕ, ∑ i : b.support, (c i : R) • P.root i.1 = ξ) :
    rootConeHeight P b ξ = ∑ i : b.support, h.choose i := by
  classical
  change (if h' : ∃ c : b.support → ℕ, ∑ i : b.support, (c i : R) • P.root i.1 = ξ then
    ∑ i : b.support, h'.choose i else 0) = _
  exact dite_eq_left h

/-- On any nonnegative simple-root combination `∑ i, (c i : R) • P.root i.1`, `rootConeHeight`
equals the coefficient sum `∑ i, c i`. -/
theorem rootConeHeight_eq_sum [CharZero R] (c : b.support → ℕ) :
    rootConeHeight P b (∑ i : b.support, (c i : R) • P.root i.1) = ∑ i : b.support, c i := by
  have hex : ∃ d : b.support → ℕ,
      ∑ i : b.support, (d i : R) • P.root i.1 = ∑ i : b.support, (c i : R) • P.root i.1 :=
    ⟨c, rfl⟩
  rw [rootConeHeight_def P b _ hex]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hzero : ∑ j : b.support, ((hex.choose j : R) - (c j : R)) • P.root j.1 = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact hex.choose_spec
  have hi := Fintype.linearIndependent_iff.mp b.linearIndepOn_root
    (fun j ↦ (hex.choose j : R) - (c j : R)) hzero i
  exact Nat.cast_injective (sub_eq_zero.mp hi)

/-- The height of the zero weight in the positive root cone is `0`. -/
@[simp]
theorem rootConeHeight_zero [CharZero R] : rootConeHeight P b (0 : M) = 0 := by
  simpa using rootConeHeight_eq_sum P b (0 : b.support → ℕ)

end HeightDef

end Papers.arxiv_2312_09986
