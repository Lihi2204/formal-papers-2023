module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean McGuinness, "Serial Exchanges in
   Random Bases", arXiv:2305.01085 (v1), https://arxiv.org/abs/2305.01085v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Representable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2305_01085.Concentration
public import Papers.arxiv_2305_01085.RandomBasesAlgebra

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Random Basis Probability Models and Asymptotic Serial Exchangeability

This module formalizes the uniform probability models for ordered and unordered random bases, the
exact symmetry reduction from unordered bases and random $k$-subsets to ordered bases, the
measure-theoretic probability bounds for the block-exchange indicators $X_r, Y_r, Z_r, Z'_r$, and
the asymptotic main theorem of Sean McGuinness, *Serial Exchanges in Random Bases*
(`arXiv:2305.01085v1`), under standard Lean axioms.

## Main declarations

- `OrderedBasisSample`, `orderedBasesMeasure`: discrete sample space of pairs `(U, V)` in
  `GL(n, 𝔽) × GL(n, 𝔽)` equipped with its uniform probability measure.
- `RandomBasisChoice`, `randomBasisMeasure`: discrete sample space of triples `(B₁, B₂, X)`
  consisting of two bases `B₁, B₂` of a matroid `M` and a $k$-element subset `X ⊆ B₁`, together
  with its uniform probability measure and constant $\binom{n}{k}$-fiber factorization.
- `toRandomBasisChoice`, `natCard_toRandomBasisChoice_fiber`,
  `measurePreserving_toRandomBasisChoice`, `randomBasisMeasure_seriallyExchangeable_eq`,
  `orderedBasesMeasure_sum_indZPrime_pos_le`: constant-fiber ($k! (n - k)! n!$) forgetful map from
  ordered bases to unordered bases with a chosen $k$-subset, exact equality of serial-exchange
  probabilities, and lower bound by $\mathbb{P}(\sum_r Z'_r > 0)$.
- `cond_orderedBasesMeasure_indX_ge`, `cond_orderedBasesMeasure_indY_ge`,
  `binomial_le_orderedBasesMeasure_sum_indX_ge`, `binomial_le_orderedBasesMeasure_sum_indY_ge`,
  `orderedBasesMeasure_sum_indX_ge_gt`, `orderedBasesMeasure_sum_indY_ge_gt`: conditional lower
  bounds $\ge \alpha_k$, binomial tail domination, and strict exponential concentration for
  $X = \sum_r X_r$ and $Y = \sum_r Y_r$.
- `orderedBasesMeasure_sum_indZ_ge_gt`, `exists_pos_tendsto_orderedBasesMeasure_sum_indZ_ge`,
  `cond_orderedBasesMeasure_indZPrime_eq_zero_on_finset_le`,
  `cond_orderedBasesMeasure_sum_indZPrime_eq_zero_le`: concentration and linear growth for
  $Z = \sum_r Z_r$ when $q > 2$, and conditional upper bounds $\le (1 - \beta_k)^s$ on $Z' = 0$.
- `orderedBasesMeasure_sum_indZPrime_eq_zero_le`, `tendsto_one_sub_seqFullRankProb_rpow_zero`,
  `tendsto_orderedBases_exists_seriallyExchangeable`,
  `tendsto_randomBases_seriallyExchangeable`, `tendsto_randomBases_seriallyExchangeable_const`,
  `tendsto_randomBases_vectorSpace_seriallyExchangeable`,
  `nonvacuous_tendsto_zmod3_floor_log`: law-of-total-probability decomposition, elementary analytic
  limit $\lim_{n \to \infty} (1 - \beta_{k(n)})^{c \ell(n)} = 0$, asymptotic serial
  exchangeability in $\mathbb{F}_q^n$ (and any $n$-dimensional $\mathbb{F}_q$-vector space) for
  $q > 2$ and $k(n) \le \ln n$, and concrete intended-domain instantiation over `ZMod 3` with
  $k(n) = \lfloor \ln n \rfloor$.

## Source correspondence

In `main.tex`:

- Abstract & Section 1,  (lines 272–275, 326–337):
  `RandomBasisChoice`, `randomBasisMeasure`, `tendsto_randomBases_seriallyExchangeable`,
  `tendsto_randomBases_seriallyExchangeable_const`,
  `tendsto_randomBases_vectorSpace_seriallyExchangeable`.
- Section 2 (lines 350–362): `OrderedBasisSample`, `orderedBasesMeasure`, `toRandomBasisChoice`,
  `natCard_toRandomBasisChoice_fiber`, `measurePreserving_toRandomBasisChoice`,
  `randomBasisMeasure_seriallyExchangeable_eq`, `orderedBasesMeasure_sum_indZPrime_pos_le`.
- Section 3,  (lines 405–416) &  (lines 418–481):
  `orderedBasesMeasure_indX_prefix_ge`, `cond_orderedBasesMeasure_indX_ge`,
  `orderedBasesMeasure_indY_prefix_ge`, `cond_orderedBasesMeasure_indY_ge`.
- Subsection 3.1,  (lines 498–505) &  (lines 534–553):
  `binomial_le_orderedBasesMeasure_sum_indX_ge`, `binomial_le_orderedBasesMeasure_sum_indY_ge`,
  `orderedBasesMeasure_sum_indX_ge_gt`, `orderedBasesMeasure_sum_indY_ge_gt`,
  `tendsto_orderedBasesMeasure_sum_indX_ge`, `tendsto_orderedBasesMeasure_sum_indY_ge`,
  `orderedBasesMeasure_sum_indZ_ge_gt`, `exists_pos_tendsto_orderedBasesMeasure_sum_indZ_ge`.
- Subsection 3.1,  (lines 568–589):
  `orderedBasesMeasure_indZPrime_eq_zero_on_finset_le`,
  `cond_orderedBasesMeasure_indZPrime_eq_zero_on_finset_le`,
  `orderedBasesMeasure_sum_indZPrime_eq_zero_and_sum_indZ_eq_le`,
  `cond_orderedBasesMeasure_sum_indZPrime_eq_zero_le`.
- Subsection 3.2, Proof of  (lines 609–633):
  `orderedBasesMeasure_sum_indZPrime_eq_zero_le`, `tendsto_one_sub_seqFullRankProb_rpow_zero`,
  `tendsto_orderedBasesMeasure_sum_indZPrime_pos`,
  `tendsto_orderedBases_exists_seriallyExchangeable`,
  `tendsto_randomBases_seriallyExchangeable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01085

open MeasureTheory ProbabilityTheory Set Function Matroid
open Matrix (GeneralLinearGroup)
open scoped ProbabilityTheory unitInterval ENNReal Matrix

/-! ### 1. Probability Models for Ordered and Unordered Random Bases -/

private lemma natCard_sigmaFiber {α β : Type*} [Finite α] [Fintype β] (f : α → β) :
    Nat.card α = ∑ b : β, Nat.card {a : α // f a = b} := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]

private lemma uniformOn_univ_real_eq_natCard_div {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (E : Set Ω) :
    (uniformOn (Set.univ : Set Ω)).real E =
      (Nat.card {ω : Ω // ω ∈ E} : ℝ) / (Nat.card Ω : ℝ) := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let s : Finset Ω := Finset.univ.filter (· ∈ E)
  have hs : E = (s : Set Ω) := by ext ω; simp [s]
  have hcard : s.card = Nat.card {ω : Ω // ω ∈ E} := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe s]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun ω ↦ by simp [s])
  conv_lhs => rw [hs]
  rw [Finset.uniformOn_univ_real_finset, hcard, ← Nat.card_eq_fintype_card (α := Ω)]

/-- Bases of `spaceMatroid 𝔽 n` are linearly independent spanning sets in `Fin n → 𝔽`. -/
@[simp, grind =]
theorem spaceMatroid_isBase_iff_span_eq_top {𝔽 : Type*} [Field 𝔽] {n : ℕ}
    {B : Set (Fin n → 𝔽)} :
    (spaceMatroid 𝔽 n).IsBase B ↔ LinearIndepOn 𝔽 id B ∧ Submodule.span 𝔽 B = ⊤ := by
  rw [spaceMatroid_isBase_iff]; refine and_congr_right fun hli ↦ ?_
  have hrng : Set.range (fun x : B ↦ (id x.1 : Fin n → 𝔽)) = B := Subtype.range_coe
  let b : Module.Basis B 𝔽 (Submodule.span 𝔽 B) :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ (by rw [hrng]))
  have _ : Finite B := Module.Finite.finite_basis b
  let _ : Fintype B := (Set.toFinite B).fintype
  have hcard : B.ncard = Module.finrank 𝔽 (Submodule.span 𝔽 B) := by
    rw [Module.finrank_eq_card_basis b, Set.ncard_eq_toFinset_card' B, Set.toFinset_card]
  have htop : Module.finrank 𝔽 (Fin n → 𝔽) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [hcard]
  exact ⟨fun hr ↦ Submodule.eq_top_of_finrank_eq (hr.trans htop.symm),
    fun hs ↦ by rw [hs, finrank_top, htop]⟩

/-- Sample space of pairs `(U, V)` in `GL(n, 𝔽) × GL(n, 𝔽)` representing two ordered bases. -/
@[ext]
structure OrderedBasisSample (𝔽 : Type*) [Field 𝔽] (n : ℕ) where
  /-- Invertible matrix whose columns form the first ordered basis $B_1$. -/
  U : GeneralLinearGroup (Fin n) 𝔽
  /-- Invertible matrix whose columns form the second ordered basis $B_2$. -/
  V : GeneralLinearGroup (Fin n) 𝔽

/-- Canonical equivalence between `OrderedBasisSample 𝔽 n` and `GL(Fin n, 𝔽) × GL(Fin n, 𝔽)`. -/
def OrderedBasisSample.equivProd (𝔽 : Type*) [Field 𝔽] (n : ℕ) :
    OrderedBasisSample 𝔽 n ≃ GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 :=
  ⟨fun ω ↦ (ω.U, ω.V), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem OrderedBasisSample.equivProd_apply {𝔽 : Type*} [Field 𝔽] {n : ℕ}
    (ω : OrderedBasisSample 𝔽 n) : OrderedBasisSample.equivProd 𝔽 n ω = (ω.U, ω.V) := by rfl

@[simp, grind =] theorem OrderedBasisSample.equivProd_symm_apply {𝔽 : Type*} [Field 𝔽] {n : ℕ}
    (p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽) :
    (OrderedBasisSample.equivProd 𝔽 n).symm p = ⟨p.1, p.2⟩ := by rfl

instance instNonemptyOrderedBasisSample (𝔽 : Type*) [Field 𝔽] (n : ℕ) :
    Nonempty (OrderedBasisSample 𝔽 n) := ⟨⟨1, 1⟩⟩

instance instFiniteOrderedBasisSample (𝔽 : Type*) [Field 𝔽] [Finite 𝔽] (n : ℕ) :
    Finite (OrderedBasisSample 𝔽 n) :=
  Finite.of_equiv _ (OrderedBasisSample.equivProd 𝔽 n).symm

instance instMeasurableSpaceOrderedBasisSample (𝔽 : Type*) [Field 𝔽] (n : ℕ) :
    MeasurableSpace (OrderedBasisSample 𝔽 n) := ⊤

instance instDiscreteMeasurableSpaceOrderedBasisSample (𝔽 : Type*) [Field 𝔽] (n : ℕ) :
    DiscreteMeasurableSpace (OrderedBasisSample 𝔽 n) := ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure on ordered-basis pairs `OrderedBasisSample 𝔽 n`. -/
noncomputable def orderedBasesMeasure (𝔽 : Type*) [Field 𝔽] (n : ℕ) :
    Measure (OrderedBasisSample 𝔽 n) := uniformOn Set.univ

/-- Unfolded definition of `orderedBasesMeasure`. -/
theorem orderedBasesMeasure_def (𝔽 : Type*) [Field 𝔽] (n : ℕ) :
    orderedBasesMeasure 𝔽 n = uniformOn Set.univ := by rfl

instance instIsProbabilityMeasureOrderedBasesMeasure (𝔽 : Type*) [Field 𝔽] [Finite 𝔽] (n : ℕ) :
    IsProbabilityMeasure (orderedBasesMeasure 𝔽 n) := by
  rw [orderedBasesMeasure_def]; infer_instance

/-- Real probability of an event under `orderedBasesMeasure 𝔽 n` as a normalized cardinality. -/
theorem orderedBasesMeasure_real_apply {𝔽 : Type*} [Field 𝔽] [Finite 𝔽] {n : ℕ}
    (E : Set (OrderedBasisSample 𝔽 n)) :
    (orderedBasesMeasure 𝔽 n).real E =
      (Nat.card {ω : OrderedBasisSample 𝔽 n // ω ∈ E} : ℝ) /
        (Nat.card (OrderedBasisSample 𝔽 n) : ℝ) := by
  rw [orderedBasesMeasure_def, uniformOn_univ_real_eq_natCard_div]

/-- A triple `(B₁, B₂, X)` consisting of two bases `B₁, B₂` of a matroid `M` together with a
finite $k$-element subset `X ⊆ B₁`. -/
@[ext]
structure RandomBasisChoice {α : Type*} (M : Matroid α) (k : ℕ) where
  /-- First chosen basis $B_1$ of $M$. -/
  B₁ : Set α
  /-- Second chosen basis $B_2$ of $M$. -/
  B₂ : Set α
  /-- Chosen $k$-element subset $X \subseteq B_1$. -/
  X : Set α
  isBase_B₁ : M.IsBase B₁ := by assumption
  isBase_B₂ : M.IsBase B₂ := by assumption
  X_subset : X ⊆ B₁ := by assumption
  X_finite : X.Finite := by assumption
  ncard_X : X.ncard = k := by assumption

instance instFiniteRandomBasisChoice {α : Type*} (M : Matroid α) [M.Finite] (k : ℕ) :
    Finite (RandomBasisChoice M k) := by
  have _ : Finite M.E := M.ground_finite
  let f : RandomBasisChoice M k → Set M.E × Set M.E × Set M.E :=
    fun t ↦ (Subtype.val ⁻¹' t.B₁, Subtype.val ⁻¹' t.B₂, Subtype.val ⁻¹' t.X)
  refine Finite.of_injective f fun t₁ t₂ h ↦ ?_
  have eq_of_pre {S₁ S₂ : Set α} (hS₁ : S₁ ⊆ M.E) (hS₂ : S₂ ⊆ M.E)
      (hp : (Subtype.val ⁻¹' S₁ : Set M.E) = Subtype.val ⁻¹' S₂) : S₁ = S₂ := by
    rw [← inter_eq_self_of_subset_left hS₁, ← inter_eq_self_of_subset_left hS₂,
      inter_comm S₁, inter_comm S₂, ← Subtype.image_preimage_coe, ← Subtype.image_preimage_coe, hp]
  exact RandomBasisChoice.ext
    (eq_of_pre t₁.isBase_B₁.subset_ground t₂.isBase_B₁.subset_ground (congr_arg Prod.fst h))
    (eq_of_pre t₁.isBase_B₂.subset_ground t₂.isBase_B₂.subset_ground
      (congr_arg (Prod.fst ∘ Prod.snd) h))
    (eq_of_pre (t₁.X_subset.trans t₁.isBase_B₁.subset_ground)
      (t₂.X_subset.trans t₂.isBase_B₁.subset_ground) (congr_arg (Prod.snd ∘ Prod.snd) h))

instance instFiniteSpaceMatroid (𝔽 : Type*) [Field 𝔽] [Finite 𝔽] (n : ℕ) :
    (spaceMatroid 𝔽 n).Finite := ⟨by rw [spaceMatroid_ground]; exact Set.finite_univ⟩

/-- Whenever `k ≤ M.rank` in a finite-rank matroid `M`, `RandomBasisChoice M k` is nonempty. -/
theorem nonempty_randomBasisChoice {α : Type*} (M : Matroid α) [M.RankFinite] {k : ℕ}
    (hk : k ≤ M.rank) : Nonempty (RandomBasisChoice M k) := by
  classical
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBfin : B.Finite := hB.finite
  have hcard : k ≤ hBfin.toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card B hBfin, hB.ncard_eq_rank]
  obtain ⟨s, hsB, hscard⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨⟨B, B, s, hB, hB, fun x hx ↦ hBfin.mem_toFinset.mp (hsB hx), s.finite_toSet,
    by rw [Set.ncard_coe_finset, hscard]⟩⟩

instance instMeasurableSpaceRandomBasisChoice {α : Type*} (M : Matroid α) (k : ℕ) :
    MeasurableSpace (RandomBasisChoice M k) := ⊤

instance instDiscreteMeasurableSpaceRandomBasisChoice {α : Type*} (M : Matroid α) (k : ℕ) :
    DiscreteMeasurableSpace (RandomBasisChoice M k) := ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure on `RandomBasisChoice M k`. Because every basis of a finite-rank
matroid `M` has `Nat.choose M.rank k` subsets of size `k`, this equals the law of choosing
`B₁, B₂` independently and uniformly among all bases of `M` and then choosing `X ⊆ B₁` uniformly
among all `k`-subsets of `B₁`. -/
noncomputable def randomBasisMeasure {α : Type*} (M : Matroid α) (k : ℕ) :
    Measure (RandomBasisChoice M k) := uniformOn Set.univ

/-- Unfolded definition of `randomBasisMeasure`. -/
theorem randomBasisMeasure_def {α : Type*} (M : Matroid α) (k : ℕ) :
    randomBasisMeasure M k = uniformOn Set.univ := by rfl

/-- When `M` is finite and `k ≤ M.rank`, `randomBasisMeasure M k` is a probability measure. -/
theorem isProbabilityMeasure_randomBasisMeasure {α : Type*} (M : Matroid α) [M.Finite] {k : ℕ}
    (hk : k ≤ M.rank) : IsProbabilityMeasure (randomBasisMeasure M k) := by
  have _ := nonempty_randomBasisChoice M hk; rw [randomBasisMeasure_def]; infer_instance

/-- Real probability of an event under `randomBasisMeasure M k` as a normalized cardinality. -/
theorem randomBasisMeasure_real_apply {α : Type*} (M : Matroid α) [M.Finite] {k : ℕ}
    (E : Set (RandomBasisChoice M k)) :
    (randomBasisMeasure M k).real E =
      (Nat.card {t : RandomBasisChoice M k // t ∈ E} : ℝ) /
        (Nat.card (RandomBasisChoice M k) : ℝ) := by
  rw [randomBasisMeasure_def, uniformOn_univ_real_eq_natCard_div]

/-- Every pair `(B₁, B₂)` of bases of a finite matroid `M` extends to `Nat.choose M.rank k`
triples `(B₁, B₂, X)` in `RandomBasisChoice M k`. -/
theorem natCard_randomBasisChoice_fiber {α : Type*} (M : Matroid α) [M.Finite] (k : ℕ)
    (p : {B : Set α // M.IsBase B} × {B : Set α // M.IsBase B}) :
    Nat.card {t : RandomBasisChoice M k // t.B₁ = p.1.1 ∧ t.B₂ = p.2.1} =
      Nat.choose M.rank k := by
  classical
  have hB₁fin : p.1.1.Finite := p.1.2.finite
  let pow : Finset (Finset α) := hB₁fin.toFinset.powersetCard k
  let f : pow → {t : RandomBasisChoice M k // t.B₁ = p.1.1 ∧ t.B₂ = p.2.1} := fun ⟨s, hs⟩ ↦
    have hm := Finset.mem_powersetCard.mp hs
    ⟨⟨p.1.1, p.2.1, s, p.1.2, p.2.2, fun x hx ↦ hB₁fin.mem_toFinset.mp (hm.1 hx), s.finite_toSet,
      by rw [Set.ncard_coe_finset, hm.2]⟩, rfl, rfl⟩
  have hf : Bijective f := ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext <| Finset.coe_inj.mp <|
      congr_arg RandomBasisChoice.X (congr_arg Subtype.val h),
    fun ⟨t, h1, h2⟩ ↦ ⟨⟨t.X_finite.toFinset, Finset.mem_powersetCard.mpr
      ⟨fun x hx ↦ hB₁fin.mem_toFinset.mpr (h1 ▸ t.X_subset (t.X_finite.mem_toFinset.mp hx)),
        by rw [← Set.ncard_eq_toFinset_card t.X t.X_finite, t.ncard_X]⟩⟩,
      Subtype.ext <| RandomBasisChoice.ext h1.symm h2.symm t.X_finite.coe_toFinset⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, ← Set.ncard_eq_toFinset_card p.1.1 hB₁fin, p.1.2.ncard_eq_rank]

/-! ### 2. Exact Symmetry Reduction from Unordered Bases to Ordered Bases -/

/-- Forgetful map sending `(U, V)` to `(orderedBasisSet U, orderedBasisSet V, firstBlockSet U)`. -/
def toRandomBasisChoice {𝔽 : Type*} [Field 𝔽] {n k : ℕ} (hk : k ≤ n)
    (ω : OrderedBasisSample 𝔽 n) : RandomBasisChoice (spaceMatroid 𝔽 n) k :=
  ⟨orderedBasisSet ω.U, orderedBasisSet ω.V, firstBlockSet k hk ω.U,
    orderedBasisSet_isBase ω.U, orderedBasisSet_isBase ω.V, firstBlockSet_subset k hk ω.U,
    (orderedBasisSet_isBase ω.U).finite.subset (firstBlockSet_subset k hk ω.U),
    firstBlockSet_ncard_eq k hk ω.U⟩

@[simp, grind =] theorem toRandomBasisChoice_B₁ {𝔽 : Type*} [Field 𝔽] {n k : ℕ} (hk : k ≤ n)
    (ω : OrderedBasisSample 𝔽 n) : (toRandomBasisChoice hk ω).B₁ = orderedBasisSet ω.U := by rfl

@[simp, grind =] theorem toRandomBasisChoice_B₂ {𝔽 : Type*} [Field 𝔽] {n k : ℕ} (hk : k ≤ n)
    (ω : OrderedBasisSample 𝔽 n) : (toRandomBasisChoice hk ω).B₂ = orderedBasisSet ω.V := by rfl

@[simp, grind =] theorem toRandomBasisChoice_X {𝔽 : Type*} [Field 𝔽] {n k : ℕ} (hk : k ≤ n)
    (ω : OrderedBasisSample 𝔽 n) : (toRandomBasisChoice hk ω).X = firstBlockSet k hk ω.U := by rfl

private lemma natCard_equiv_fin_of_ncard {α : Type*} {S : Set α} (hfin : S.Finite) {m : ℕ}
    (hm : S.ncard = m) : Nat.card (Fin m ≃ S) = m.factorial := by
  classical
  let _ : Fintype S := hfin.fintype
  have hcard : Fintype.card S = m := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hm]
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard
  rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) e), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

private lemma natCard_gl_orderedBasisSet_and_firstBlockSet_eq {𝔽 : Type*} [Field 𝔽]
    {n k : ℕ} (hk : k ≤ n) {B X : Set (Fin n → 𝔽)} (hB : (spaceMatroid 𝔽 n).IsBase B)
    (hX : X ⊆ B) (hXcard : X.ncard = k) :
    Nat.card {U : GeneralLinearGroup (Fin n) 𝔽 //
        orderedBasisSet U = B ∧ firstBlockSet k hk U = X} =
      k.factorial * (n - k).factorial := by
  obtain ⟨hli, hBcard⟩ := spaceMatroid_isBase_iff.mp hB
  have hBfin : B.Finite := hB.finite
  have hCcard : (B \ X).ncard = n - k := by
    have := Set.ncard_sdiff_add_ncard_of_subset hX hBfin; omega
  let ecast : Fin (k + (n - k)) ≃ Fin n := finCongr (Nat.add_sub_of_le hk)
  let toGL : (Fin k ≃ X) × (Fin (n - k) ≃ ↥(B \ X)) →
      {U : GeneralLinearGroup (Fin n) 𝔽 // orderedBasisSet U = B ∧ firstBlockSet k hk U = X} :=
    fun ⟨eX, eC⟩ ↦
      let f : Fin (k + (n - k)) → (Fin n → 𝔽) :=
        Fin.append (fun a ↦ (eX a).1) (fun b ↦ (eC b).1)
      have hf_inj : Injective f := by
        intro u₁ u₂
        refine Fin.addCases (fun a₁ ↦ ?_) (fun b₁ ↦ ?_) u₁ <;>
          refine Fin.addCases (fun a₂ ↦ ?_) (fun b₂ ↦ ?_) u₂ <;> intro hu <;> dsimp only [f] at hu
        · rw [Fin.append_left, Fin.append_left] at hu
          exact congr_arg (Fin.castAdd (n - k)) (eX.injective (Subtype.ext hu))
        · rw [Fin.append_left, Fin.append_right] at hu
          exact ((eC b₂).2.2 (hu ▸ (eX a₁).2)).elim
        · rw [Fin.append_right, Fin.append_left] at hu
          exact ((eC b₁).2.2 (hu.symm ▸ (eX a₂).2)).elim
        · rw [Fin.append_right, Fin.append_right] at hu
          exact congr_arg (Fin.natAdd k) (eC.injective (Subtype.ext hu))
      let cols : Fin n → (Fin n → 𝔽) := f ∘ ecast.symm
      have hrange : Set.range cols = B := by
        rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
        ext v; simp only [Set.mem_range]
        refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hvB ↦ ?_⟩
        · subst hu; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) u
          · dsimp only [f]; rw [Fin.append_left]; exact hX (eX a).2
          · dsimp only [f]; rw [Fin.append_right]; exact (eC b).2.1
        · by_cases hvX : v ∈ X
          · obtain ⟨a, ha⟩ := eX.surjective ⟨v, hvX⟩
            exact ⟨Fin.castAdd (n - k) a, (Fin.append_left _ _ a).trans (congr_arg Subtype.val ha)⟩
          · obtain ⟨b, hb⟩ := eC.surjective ⟨v, hvB, hvX⟩
            exact ⟨Fin.natAdd k b, (Fin.append_right _ _ b).trans (congr_arg Subtype.val hb)⟩
      have hcols_li : LinearIndependent 𝔽 cols :=
        (linearIndepOn_range_iff (hf_inj.comp ecast.symm.injective) id).mp (hrange.symm ▸ hli)
      ⟨Matrix.GeneralLinearGroup.mk'' (Matrix.of fun i j ↦ cols j i)
          (linearIndependent_col_iff_isUnit_det.mp hcols_li),
        (orderedBasisSet_def _).trans hrange, by
          rw [firstBlockSet_def]
          have hcomp : cols ∘ Fin.castLE hk = Subtype.val ∘ eX := funext fun a ↦ by
            have hec : ecast.symm (Fin.castLE hk a) = Fin.castAdd (n - k) a := by ext; simp [ecast]
            change f (ecast.symm (Fin.castLE hk a)) = (eX a).1
            rw [hec]; exact Fin.append_left _ _ a
          change Set.range (cols ∘ Fin.castLE hk) = X
          rw [hcomp, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe]⟩
  have hbij : Bijective toGL := ⟨fun ⟨eX₁, eC₁⟩ ⟨eX₂, eC₂⟩ h ↦ Prod.ext
      (Equiv.ext fun a ↦ Subtype.ext <| funext fun i ↦ by
        have hv := congr_fun (congr_fun (congr_arg (fun z ↦ z.1.1) h) i) (Fin.castLE hk a)
        have hec : ecast.symm (Fin.castLE hk a) = Fin.castAdd (n - k) a := by ext; simp [ecast]
        simpa [toGL, hec] using hv)
      (Equiv.ext fun b ↦ Subtype.ext <| funext fun i ↦ by
        have hv := congr_fun (congr_fun (congr_arg (fun z ↦ z.1.1) h) i) (ecast (Fin.natAdd k b))
        simpa [toGL] using hv),
    fun ⟨U, hUB, hUX⟩ ↦ by
      let gX : Fin k → X := fun a ↦ ⟨U.1.col (Fin.castLE hk a), by
        rw [← hUX, firstBlockSet_def]; exact ⟨a, rfl⟩⟩
      have hgX_inj : Injective gX := fun _ _ ha ↦
        Fin.castLE_injective hk (col_injective U (congr_arg Subtype.val ha))
      have hgX_surj : Surjective gX := fun ⟨v, hv⟩ ↦ by
        obtain ⟨a, rfl⟩ : v ∈ Set.range (U.1.col ∘ Fin.castLE hk) := by
          rwa [← firstBlockSet_def, hUX]
        exact ⟨a, rfl⟩
      let gC : Fin (n - k) → ↥(B \ X) := fun b ↦
        ⟨U.1.col (ecast (Fin.natAdd k b)), ⟨by rw [← hUB, orderedBasisSet_def]; exact ⟨_, rfl⟩,
          fun hvX ↦ by
            obtain ⟨a, ha⟩ : U.1.col (ecast (Fin.natAdd k b)) ∈
                Set.range (U.1.col ∘ Fin.castLE hk) := by rwa [← firstBlockSet_def, hUX]
            have heq := congr_arg Fin.val (col_injective U ha)
            have := a.isLt; simp [ecast] at heq; omega⟩⟩
      have hgC_inj : Injective gC := fun _ _ hb ↦ by
        have hv := congr_arg Fin.val (col_injective U (congr_arg Subtype.val hb))
        simp [ecast] at hv; ext; omega
      have hgC_surj : Surjective gC := fun ⟨v, hvB, hvX⟩ ↦ by
        obtain ⟨j, rfl⟩ : v ∈ Set.range U.1.col := by rwa [← orderedBasisSet_def, hUB]
        have hjk : ¬ j.val < k := fun hlt ↦ hvX <| by
          rw [← hUX, firstBlockSet_def]; exact ⟨⟨j.val, hlt⟩, rfl⟩
        refine ⟨⟨j.val - k, by omega⟩, Subtype.ext (congr_arg U.1.col ?_)⟩
        ext; simp [ecast]; omega
      refine ⟨(Equiv.ofBijective gX ⟨hgX_inj, hgX_surj⟩,
        Equiv.ofBijective gC ⟨hgC_inj, hgC_surj⟩), ?_⟩
      refine Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ ?_
      change Fin.append (fun a ↦ (gX a).1) (fun b ↦ (gC b).1) (ecast.symm j) i = U.1 i j
      by_cases hjk : j.val < k
      · have heq : ecast.symm j = Fin.castAdd (n - k) ⟨j.val, hjk⟩ := by ext; simp [ecast]
        rw [heq, Fin.append_left]; rfl
      · have heq : ecast.symm j = Fin.natAdd k ⟨j.val - k, by omega⟩ := by
          ext; simp [ecast]; omega
        rw [heq, Fin.append_right]
        exact congr_arg (U.1 i) (by ext; simp [ecast]; omega)⟩
  rw [← Nat.card_congr (Equiv.ofBijective toGL hbij), Nat.card_prod,
    natCard_equiv_fin_of_ncard (hBfin.subset hX) hXcard,
    natCard_equiv_fin_of_ncard hBfin.sdiff hCcard]

private lemma natCard_gl_orderedBasisSet_eq {𝔽 : Type*} [Field 𝔽] {n : ℕ}
    {B : Set (Fin n → 𝔽)} (hB : (spaceMatroid 𝔽 n).IsBase B) :
    Nat.card {V : GeneralLinearGroup (Fin n) 𝔽 // orderedBasisSet V = B} = n.factorial := by
  have hemp : ∀ V : GeneralLinearGroup (Fin n) 𝔽, firstBlockSet 0 (Nat.zero_le n) V = ∅ :=
    fun V ↦ by rw [firstBlockSet_eq_image]; ext; simp
  let e : {V : GeneralLinearGroup (Fin n) 𝔽 // orderedBasisSet V = B} ≃
      {V : GeneralLinearGroup (Fin n) 𝔽 //
        orderedBasisSet V = B ∧ firstBlockSet 0 (Nat.zero_le n) V = ∅} :=
    Equiv.subtypeEquivRight fun V ↦ ⟨fun h ↦ ⟨h, hemp V⟩, fun h ↦ h.1⟩
  simpa using (Nat.card_congr e).trans
    (natCard_gl_orderedBasisSet_and_firstBlockSet_eq (Nat.zero_le n) hB (Set.empty_subset B)
      (Set.ncard_empty _))

/-- Every triple `t : RandomBasisChoice (spaceMatroid 𝔽 n) k` (`k ≤ n`) has exactly
`k! * (n - k)! * n!` preimages under `toRandomBasisChoice hk`. -/
theorem natCard_toRandomBasisChoice_fiber {𝔽 : Type*} [Field 𝔽] {n k : ℕ}
    (hk : k ≤ n) (t : RandomBasisChoice (spaceMatroid 𝔽 n) k) :
    Nat.card {ω : OrderedBasisSample 𝔽 n // toRandomBasisChoice hk ω = t} =
      k.factorial * (n - k).factorial * n.factorial := by
  let e : {ω : OrderedBasisSample 𝔽 n // toRandomBasisChoice hk ω = t} ≃
      {U : GeneralLinearGroup (Fin n) 𝔽 //
        orderedBasisSet U = t.B₁ ∧ firstBlockSet k hk U = t.X} ×
      {V : GeneralLinearGroup (Fin n) 𝔽 // orderedBasisSet V = t.B₂} :=
    ⟨fun ⟨ω, hω⟩ ↦ (⟨ω.U, congr_arg RandomBasisChoice.B₁ hω, congr_arg RandomBasisChoice.X hω⟩,
        ⟨ω.V, congr_arg RandomBasisChoice.B₂ hω⟩),
      fun ⟨⟨U, hB₁, hX⟩, ⟨V, hB₂⟩⟩ ↦ ⟨⟨U, V⟩, RandomBasisChoice.ext hB₁ hB₂ hX⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_prod,
    natCard_gl_orderedBasisSet_and_firstBlockSet_eq hk t.isBase_B₁ t.X_subset t.ncard_X,
    natCard_gl_orderedBasisSet_eq t.isBase_B₂]

/-- `toRandomBasisChoice hk` pushes `orderedBasesMeasure 𝔽 n` to
`randomBasisMeasure (spaceMatroid 𝔽 n) k`. -/
theorem measurePreserving_toRandomBasisChoice {𝔽 : Type*} [Field 𝔽] [Finite 𝔽] {n k : ℕ}
    (hk : k ≤ n) :
    MeasurePreserving (toRandomBasisChoice hk) (orderedBasesMeasure 𝔽 n)
      (randomBasisMeasure (spaceMatroid 𝔽 n) k) := by
  classical
  have hk_rk : k ≤ (spaceMatroid 𝔽 n).rank := by rwa [spaceMatroid_rank_eq]
  have _ := isProbabilityMeasure_randomBasisMeasure (spaceMatroid 𝔽 n) hk_rk
  let _ : Fintype (RandomBasisChoice (spaceMatroid 𝔽 n) k) :=
    Fintype.ofFinite (RandomBasisChoice (spaceMatroid 𝔽 n) k)
  refine ⟨Measurable.of_discrete, Measure.ext_of_measureReal_singleton fun t₀ ↦ ?_⟩
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton t₀),
    ← Measure.real, orderedBasesMeasure_real_apply, randomBasisMeasure_real_apply]
  let F : ℕ := k.factorial * (n - k).factorial * n.factorial
  have hF_pos : (0 : ℝ) < (F : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos k.factorial_pos (n - k).factorial_pos) n.factorial_pos
  have htot : Nat.card (OrderedBasisSample 𝔽 n) =
      F * Nat.card (RandomBasisChoice (spaceMatroid 𝔽 n) k) := by
    rw [natCard_sigmaFiber (toRandomBasisChoice hk)]
    simp only [natCard_toRandomBasisChoice_fiber hk, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← Nat.card_eq_fintype_card]
    exact mul_comm _ F
  have hsing : Nat.card {t : RandomBasisChoice (spaceMatroid 𝔽 n) k // t ∈ ({t₀} : Set _)} = 1 := by
    have _ : Unique {t : RandomBasisChoice (spaceMatroid 𝔽 n) k // t ∈ ({t₀} : Set _)} :=
      ⟨⟨⟨t₀, rfl⟩⟩, fun ⟨t, ht⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp ht)⟩
    exact Nat.card_unique
  have hpre : (Nat.card {ω : OrderedBasisSample 𝔽 n //
      ω ∈ (toRandomBasisChoice hk) ⁻¹' ({t₀} : Set _)} : ℝ) = (F : ℝ) := by
    exact_mod_cast natCard_toRandomBasisChoice_fiber hk t₀
  have htot_r : (Nat.card (OrderedBasisSample 𝔽 n) : ℝ) =
      (F : ℝ) * (Nat.card (RandomBasisChoice (spaceMatroid 𝔽 n) k) : ℝ) := by exact_mod_cast htot
  rw [hpre, htot_r, hsing, Nat.cast_one]
  simpa using mul_div_mul_left (1 : ℝ) (Nat.card (RandomBasisChoice (spaceMatroid 𝔽 n) k) : ℝ)
    hF_pos.ne'

/-- Exact equality between the serial-exchange probability for unordered random bases `(B₁, B₂, X)`
and the corresponding probability for ordered random bases `(U, V)`. -/
theorem randomBasisMeasure_seriallyExchangeable_eq {𝔽 : Type*} [Field 𝔽] [Finite 𝔽] {n k : ℕ}
    (hk : k ≤ n) :
    (randomBasisMeasure (spaceMatroid 𝔽 n) k).real
        {t | ∃ Y ⊆ t.B₂, Y.ncard = k ∧
          IsSeriallyExchangeable (spaceMatroid 𝔽 n) t.B₁ t.X t.B₂ Y} =
      (orderedBasesMeasure 𝔽 n).real
        {ω | ∃ Y ⊆ orderedBasisSet ω.V,
          IsSeriallyExchangeable (spaceMatroid 𝔽 n) (orderedBasisSet ω.U)
            (firstBlockSet k hk ω.U) (orderedBasisSet ω.V) Y} := by
  rw [← (measurePreserving_toRandomBasisChoice (𝔽 := 𝔽) hk).map_eq, Measure.real,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, ← Measure.real]
  congr 1; ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, toRandomBasisChoice_B₁, toRandomBasisChoice_B₂,
    toRandomBasisChoice_X]
  exact ⟨fun ⟨Y, hY, _, hser⟩ ↦ ⟨Y, hY, hser⟩,
    fun ⟨Y, hY, hser⟩ ↦ ⟨Y, hY, hser.ncard_eq.symm.trans (firstBlockSet_ncard_eq k hk ω.U), hser⟩⟩

/-- Lower bound on the random-basis serial-exchange probability by the probability that at least
one disjoint $k$-block $\mathcal{V}_r$ satisfies $Z'_r = 1$. -/
theorem orderedBasesMeasure_sum_indZPrime_pos_le {𝔽 : Type*} [Field 𝔽] [Finite 𝔽] {n k : ℕ}
    (hk : k ≤ n) :
    (orderedBasesMeasure 𝔽 n).real {ω | 0 < ∑ r : Fin (n / k), indZPrime hk r (ω.U, ω.V)} ≤
      (randomBasisMeasure (spaceMatroid 𝔽 n) k).real
        {t | ∃ Y ⊆ t.B₂, Y.ncard = k ∧
          IsSeriallyExchangeable (spaceMatroid 𝔽 n) t.B₁ t.X t.B₂ Y} := by
  rw [randomBasisMeasure_seriallyExchangeable_eq hk]; refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  obtain ⟨r, _, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hω.ne'
  have hr1 : indZPrime hk r (ω.U, ω.V) = 1 := by
    have := indZPrime_le_one hk r (ω.U, ω.V); omega
  exact ⟨blockBasisSet ω.V r, blockBasisSet_subset ω.V r, indZPrime_eq_one_iff.mp hr1⟩

/-! ### 3. Measure-Theoretic Probability Bounds for Block Indicators -/

private noncomputable def nonsingularProbUnit (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] (k : ℕ) :
    unitInterval :=
  ⟨nonsingularProb (Fintype.card 𝔽) k, nonsingularProb_nonneg Fintype.card_pos k,
    nonsingularProb_le_one Fintype.card_pos k⟩

private noncomputable def eulerAlphaUnit (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] : unitInterval :=
  ⟨eulerAlpha (Fintype.card 𝔽), (eulerAlpha_pos Fintype.one_lt_card).le,
    eulerAlpha_le_one Fintype.one_lt_card⟩

private lemma orderedBasesMeasure_real_pred {𝔽 : Type*} [Field 𝔽] [Finite 𝔽] {n : ℕ}
    (A : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 → Prop) :
    (orderedBasesMeasure 𝔽 n).real {ω | A (ω.U, ω.V)} =
      (Nat.card {p // A p} : ℝ) / (Nat.card (OrderedBasisSample 𝔽 n) : ℝ) := by
  rw [orderedBasesMeasure_real_apply]
  have e : {ω : OrderedBasisSample 𝔽 n // ω ∈ {ω | A (ω.U, ω.V)}} ≃ {p // A p} :=
    (OrderedBasisSample.equivProd 𝔽 n).subtypeEquiv fun _ ↦ Iff.rfl
  rw [Nat.card_congr e]

private lemma orderedBasesMeasure_real_ge_of_natCard {𝔽 : Type*} [Field 𝔽] [Finite 𝔽] {n : ℕ}
    {A B : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 → Prop} {c : ℝ}
    (hcard : c * (Nat.card {p // A p} : ℝ) ≤ (Nat.card {p // A p ∧ B p} : ℝ)) :
    c * (orderedBasesMeasure 𝔽 n).real {ω | A (ω.U, ω.V)} ≤
      (orderedBasesMeasure 𝔽 n).real {ω | A (ω.U, ω.V) ∧ B (ω.U, ω.V)} := by
  rw [orderedBasesMeasure_real_pred A, orderedBasesMeasure_real_pred (fun p ↦ A p ∧ B p),
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)

private lemma orderedBasesMeasure_real_le_of_natCard {𝔽 : Type*} [Field 𝔽] [Finite 𝔽] {n : ℕ}
    {A B : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 → Prop} {c : ℝ}
    (hcard : (Nat.card {p // A p ∧ B p} : ℝ) ≤ c * (Nat.card {p // A p} : ℝ)) :
    (orderedBasesMeasure 𝔽 n).real {ω | A (ω.U, ω.V) ∧ B (ω.U, ω.V)} ≤
      c * (orderedBasesMeasure 𝔽 n).real {ω | A (ω.U, ω.V)} := by
  rw [orderedBasesMeasure_real_pred (fun p ↦ A p ∧ B p), orderedBasesMeasure_real_pred A,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)

private lemma cond_orderedBasesMeasure_ge_of_real_ge {𝔽 : Type*} [Field 𝔽] [Finite 𝔽] {n : ℕ}
    {EA EB : Set (OrderedBasisSample 𝔽 n)} {c : ℝ}
    (hle : c * (orderedBasesMeasure 𝔽 n).real EA ≤ (orderedBasesMeasure 𝔽 n).real (EA ∩ EB))
    (hpos : (orderedBasesMeasure 𝔽 n) EA ≠ 0) :
    c ≤ ((orderedBasesMeasure 𝔽 n)[|EA]).real EB := by
  let P : Measure (OrderedBasisSample 𝔽 n) := orderedBasesMeasure 𝔽 n
  have hPA_pos : 0 < P.real EA := ENNReal.toReal_pos hpos (measure_ne_top P EA)
  have hmul : (P[|EA]).real EB * P.real EA = P.real (EA ∩ EB) := by
    dsimp only [Measure.real]
    rw [← ENNReal.toReal_mul, cond_mul_eq_inter MeasurableSet.of_discrete EB P]
  exact le_of_mul_le_mul_right (hmul.symm ▸ hle) hPA_pos

private lemma cond_orderedBasesMeasure_le_of_real_le {𝔽 : Type*} [Field 𝔽] [Finite 𝔽] {n : ℕ}
    {EA EB : Set (OrderedBasisSample 𝔽 n)} {c : ℝ} (hc : 0 ≤ c)
    (hle : (orderedBasesMeasure 𝔽 n).real (EA ∩ EB) ≤ c * (orderedBasesMeasure 𝔽 n).real EA) :
    ((orderedBasesMeasure 𝔽 n)[|EA]).real EB ≤ c := by
  let P : Measure (OrderedBasisSample 𝔽 n) := orderedBasesMeasure 𝔽 n
  by_cases hPA : P EA = 0
  · have h0 : P (EA ∩ EB) = 0 := measure_mono_null Set.inter_subset_left hPA
    have hcond0 : (P[|EA]).real EB = 0 := by
      dsimp only [Measure.real]
      rw [cond_apply MeasurableSet.of_discrete, h0, mul_zero, ENNReal.toReal_zero]
    rwa [hcond0]
  · have hPA_pos : 0 < P.real EA := ENNReal.toReal_pos hPA (measure_ne_top P EA)
    have hmul : (P[|EA]).real EB * P.real EA = P.real (EA ∩ EB) := by
      dsimp only [Measure.real]
      rw [← ENNReal.toReal_mul, cond_mul_eq_inter MeasurableSet.of_discrete EB P]
    exact le_of_mul_le_mul_right (hmul ▸ hle) hPA_pos

/-- Prefix product lower bound for the forward block-exchange indicators `indX`. -/
theorem orderedBasesMeasure_indX_prefix_ge {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ}
    (hk : k ≤ n) (r : Fin (n / k)) (x : {s : Fin (n / k) // s < r} → ℕ) :
    nonsingularProb (Fintype.card 𝔽) k *
        (orderedBasesMeasure 𝔽 n).real
          {ω | ∀ s : {s : Fin (n / k) // s < r}, indX hk s.1 (ω.U, ω.V) = x s} ≤
      (orderedBasesMeasure 𝔽 n).real
        {ω | (∀ s : {s : Fin (n / k) // s < r}, indX hk s.1 (ω.U, ω.V) = x s) ∧
          indX hk r (ω.U, ω.V) = 1} :=
  orderedBasesMeasure_real_ge_of_natCard (natCard_indX_prefix_ge hk r x)

/-- Conditional lower bound for `indX`: whenever $\{X_s = x_s, \forall s < r\}$ has nonzero
probability, $\mathbb{P}(X_r = 1 \mid X_s = x_s, \forall s < r) \ge \alpha_k$. -/
theorem cond_orderedBasesMeasure_indX_ge {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ}
    (hk : k ≤ n) (r : Fin (n / k)) (x : {s : Fin (n / k) // s < r} → ℕ)
    (hpos : (orderedBasesMeasure 𝔽 n)
      {ω | ∀ s : {s : Fin (n / k) // s < r}, indX hk s.1 (ω.U, ω.V) = x s} ≠ 0) :
    nonsingularProb (Fintype.card 𝔽) k ≤
      ((orderedBasesMeasure 𝔽 n)[|{ω | ∀ s : {s : Fin (n / k) // s < r},
        indX hk s.1 (ω.U, ω.V) = x s}]).real {ω | indX hk r (ω.U, ω.V) = 1} :=
  cond_orderedBasesMeasure_ge_of_real_ge (orderedBasesMeasure_indX_prefix_ge hk r x) hpos

/-- Prefix product lower bound for the reverse block-exchange indicators `indY`. -/
theorem orderedBasesMeasure_indY_prefix_ge {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ}
    (hk : k ≤ n) (r : Fin (n / k)) (y : {s : Fin (n / k) // s < r} → ℕ) :
    nonsingularProb (Fintype.card 𝔽) k *
        (orderedBasesMeasure 𝔽 n).real
          {ω | ∀ s : {s : Fin (n / k) // s < r}, indY hk s.1 (ω.U, ω.V) = y s} ≤
      (orderedBasesMeasure 𝔽 n).real
        {ω | (∀ s : {s : Fin (n / k) // s < r}, indY hk s.1 (ω.U, ω.V) = y s) ∧
          indY hk r (ω.U, ω.V) = 1} :=
  orderedBasesMeasure_real_ge_of_natCard (natCard_indY_prefix_ge hk r y)

/-- Conditional lower bound for `indY`: whenever $\{Y_s = y_s, \forall s < r\}$ has nonzero
probability, $\mathbb{P}(Y_r = 1 \mid Y_s = y_s, \forall s < r) \ge \alpha_k$. -/
theorem cond_orderedBasesMeasure_indY_ge {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ}
    (hk : k ≤ n) (r : Fin (n / k)) (y : {s : Fin (n / k) // s < r} → ℕ)
    (hpos : (orderedBasesMeasure 𝔽 n)
      {ω | ∀ s : {s : Fin (n / k) // s < r}, indY hk s.1 (ω.U, ω.V) = y s} ≠ 0) :
    nonsingularProb (Fintype.card 𝔽) k ≤
      ((orderedBasesMeasure 𝔽 n)[|{ω | ∀ s : {s : Fin (n / k) // s < r},
        indY hk s.1 (ω.U, ω.V) = y s}]).real {ω | indY hk r (ω.U, ω.V) = 1} :=
  cond_orderedBasesMeasure_ge_of_real_ge (orderedBasesMeasure_indY_prefix_ge hk r y) hpos

private lemma indX_castLT_cond {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ} (hk : k ≤ n)
    (i : Fin (n / k)) (v : Fin i.val → ℕ) :
    (nonsingularProbUnit 𝔽 k : ℝ) * (orderedBasesMeasure 𝔽 n).real
        {ω | ∀ j : Fin i.val, indX hk (j.castLT (j.isLt.trans i.isLt)) (ω.U, ω.V) = v j} ≤
      (orderedBasesMeasure 𝔽 n).real
        {ω | (∀ j : Fin i.val, indX hk (j.castLT (j.isLt.trans i.isLt)) (ω.U, ω.V) = v j) ∧
          indX hk i (ω.U, ω.V) = 1} := by
  have heq : ∀ ω : OrderedBasisSample 𝔽 n,
      (∀ j : Fin i.val, indX hk (j.castLT (j.isLt.trans i.isLt)) (ω.U, ω.V) = v j) ↔
        ∀ s : {s : Fin (n / k) // s < i}, indX hk s.1 (ω.U, ω.V) = v ⟨s.1.val, s.2⟩ :=
    fun _ ↦ ⟨fun h ⟨s, hs⟩ ↦ h ⟨s.val, hs⟩, fun h j ↦ h ⟨j.castLT (j.isLt.trans i.isLt), j.isLt⟩⟩
  simpa only [nonsingularProbUnit, heq] using
    orderedBasesMeasure_indX_prefix_ge hk i (fun s ↦ v ⟨s.1.val, s.2⟩)

private lemma indY_castLT_cond {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ} (hk : k ≤ n)
    (i : Fin (n / k)) (v : Fin i.val → ℕ) :
    (nonsingularProbUnit 𝔽 k : ℝ) * (orderedBasesMeasure 𝔽 n).real
        {ω | ∀ j : Fin i.val, indY hk (j.castLT (j.isLt.trans i.isLt)) (ω.U, ω.V) = v j} ≤
      (orderedBasesMeasure 𝔽 n).real
        {ω | (∀ j : Fin i.val, indY hk (j.castLT (j.isLt.trans i.isLt)) (ω.U, ω.V) = v j) ∧
          indY hk i (ω.U, ω.V) = 1} := by
  have heq : ∀ ω : OrderedBasisSample 𝔽 n,
      (∀ j : Fin i.val, indY hk (j.castLT (j.isLt.trans i.isLt)) (ω.U, ω.V) = v j) ↔
        ∀ s : {s : Fin (n / k) // s < i}, indY hk s.1 (ω.U, ω.V) = v ⟨s.1.val, s.2⟩ :=
    fun _ ↦ ⟨fun h ⟨s, hs⟩ ↦ h ⟨s.val, hs⟩, fun h j ↦ h ⟨j.castLT (j.isLt.trans i.isLt), j.isLt⟩⟩
  simpa only [nonsingularProbUnit, heq] using
    orderedBasesMeasure_indY_prefix_ge hk i (fun s ↦ v ⟨s.1.val, s.2⟩)

private lemma indX_zero_or_one {𝔽 : Type*} [Field 𝔽] {n k : ℕ} (hk : k ≤ n) (r : Fin (n / k))
    (ω : OrderedBasisSample 𝔽 n) : indX hk r (ω.U, ω.V) = 0 ∨ indX hk r (ω.U, ω.V) = 1 := by
  have := indX_le_one hk r (ω.U, ω.V); omega

private lemma indY_zero_or_one {𝔽 : Type*} [Field 𝔽] {n k : ℕ} (hk : k ≤ n) (r : Fin (n / k))
    (ω : OrderedBasisSample 𝔽 n) : indY hk r (ω.U, ω.V) = 0 ∨ indY hk r (ω.U, ω.V) = 1 := by
  have := indY_le_one hk r (ω.U, ω.V); omega

/-- Upper-tail binomial stochastic domination for $X = \sum_r X_r$ over
$\mathrm{Bin}(\lfloor n / k \rfloor, \alpha_k)$. -/
theorem binomial_le_orderedBasesMeasure_sum_indX_ge {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ}
    (hk : k ≤ n) (a : ℝ) :
    Bin(n / k, ⟨nonsingularProb (Fintype.card 𝔽) k, nonsingularProb_nonneg Fintype.card_pos k,
        nonsingularProb_le_one Fintype.card_pos k⟩).real {m : ℕ | a ≤ (m : ℝ)} ≤
      (orderedBasesMeasure 𝔽 n).real {ω | a ≤ ∑ r : Fin (n / k), (indX hk r (ω.U, ω.V) : ℝ)} :=
  binomial_real_ge_le_measureReal_sum_ge (fun _ ↦ Measurable.of_discrete)
    (fun r ↦ ae_of_all _ (indX_zero_or_one hk r)) (indX_castLT_cond hk) a

/-- Upper-tail binomial stochastic domination for $Y = \sum_r Y_r$ over
$\mathrm{Bin}(\lfloor n / k \rfloor, \alpha_k)$. -/
theorem binomial_le_orderedBasesMeasure_sum_indY_ge {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ}
    (hk : k ≤ n) (a : ℝ) :
    Bin(n / k, ⟨nonsingularProb (Fintype.card 𝔽) k, nonsingularProb_nonneg Fintype.card_pos k,
        nonsingularProb_le_one Fintype.card_pos k⟩).real {m : ℕ | a ≤ (m : ℝ)} ≤
      (orderedBasesMeasure 𝔽 n).real {ω | a ≤ ∑ r : Fin (n / k), (indY hk r (ω.U, ω.V) : ℝ)} :=
  binomial_real_ge_le_measureReal_sum_ge (fun _ ↦ Measurable.of_discrete)
    (fun r ↦ ae_of_all _ (indY_zero_or_one hk r)) (indY_castLT_cond hk) a

/-- Strict exponential lower-tail concentration for $X = \sum_r X_r$. -/
theorem orderedBasesMeasure_sum_indX_ge_gt {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ}
    (hk : k ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    (orderedBasesMeasure 𝔽 n).real
        {ω | (1 - ε) * ((n / k : ℕ) : ℝ) * nonsingularProb (Fintype.card 𝔽) k ≤
          ∑ r : Fin (n / k), (indX hk r (ω.U, ω.V) : ℝ)} >
      1 - 2 * Real.exp (-ε ^ 2 * (((n / k : ℕ) : ℝ) * nonsingularProb (Fintype.card 𝔽) k) / 3) :=
  measureReal_sum_ge_one_sub_mul_gt_one_sub_two_mul_exp (q := nonsingularProbUnit 𝔽 k)
    (fun _ ↦ Measurable.of_discrete) (fun r ↦ ae_of_all _ (indX_zero_or_one hk r))
    (indX_castLT_cond hk) hε

/-- Strict exponential lower-tail concentration for $Y = \sum_r Y_r$. -/
theorem orderedBasesMeasure_sum_indY_ge_gt {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ}
    (hk : k ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    (orderedBasesMeasure 𝔽 n).real
        {ω | (1 - ε) * ((n / k : ℕ) : ℝ) * nonsingularProb (Fintype.card 𝔽) k ≤
          ∑ r : Fin (n / k), (indY hk r (ω.U, ω.V) : ℝ)} >
      1 - 2 * Real.exp (-ε ^ 2 * (((n / k : ℕ) : ℝ) * nonsingularProb (Fintype.card 𝔽) k) / 3) :=
  measureReal_sum_ge_one_sub_mul_gt_one_sub_two_mul_exp (q := nonsingularProbUnit 𝔽 k)
    (fun _ ↦ Measurable.of_discrete) (fun r ↦ ae_of_all _ (indY_zero_or_one hk r))
    (indY_castLT_cond hk) hε

private lemma le_self_of_le_log {n k : ℕ} (hk : (k : ℝ) ≤ Real.log (n : ℝ)) : k ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [CharP.cast_eq_zero, Real.log_zero] at hk
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast hk) ▸ le_rfl
  · have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hn_pos)).trans (by linarith)
    exact_mod_cast (hk.trans hlog_le : (k : ℝ) ≤ (n : ℝ))

private lemma hk_min_of_hk {k : ℕ → ℕ}
    (hk : ∀ᶠ n in Filter.atTop, 1 ≤ k n ∧ (k n : ℝ) ≤ Real.log (n : ℝ)) :
    ∀ᶠ n in Filter.atTop,
      1 ≤ min (k n) n ∧ ((min (k n) n : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
  filter_upwards [hk] with n ⟨hk1, hklog⟩
  rw [Nat.min_eq_left (le_self_of_le_log hklog)]; exact ⟨hk1, hklog⟩

/-- Asymptotic convergence $\mathbb{P}(X \ge (1 - \varepsilon) \ell \alpha_k) \to 1$ as
$n \to \infty$ whenever $1 \le k(n) \le \ln n$ eventually and $\varepsilon > 0$. -/
theorem tendsto_orderedBasesMeasure_sum_indX_ge {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {k : ℕ → ℕ} (hk : ∀ᶠ n in Filter.atTop, 1 ≤ k n ∧ (k n : ℝ) ≤ Real.log (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦ (orderedBasesMeasure 𝔽 n).real
        {ω | (1 - ε) * ((n / k n : ℕ) : ℝ) * nonsingularProb (Fintype.card 𝔽) (k n) ≤
          ∑ r : Fin (n / min (k n) n), (indX (Nat.min_le_right (k n) n) r (ω.U, ω.V) : ℝ)})
      Filter.atTop (nhds 1) := by
  refine (tendsto_measureReal_sum_ge_one_sub_mul_eq_one
    (P := fun n ↦ orderedBasesMeasure 𝔽 n) (ℓ := fun n ↦ n / min (k n) n)
    (q := fun n ↦ nonsingularProbUnit 𝔽 (min (k n) n)) (α₀ := eulerAlphaUnit 𝔽)
    (W := fun n r ω ↦ indX (Nat.min_le_right (k n) n) r (ω.U, ω.V))
    (tendsto_nat_div_atTop_of_le_log (hk_min_of_hk hk)) (eulerAlpha_pos Fintype.one_lt_card)
    (Filter.Eventually.of_forall fun n ↦
      (eulerAlpha_lt_nonsingularProb Fintype.one_lt_card (min (k n) n)).le) hε
    (Filter.Eventually.of_forall fun _ ↦ ⟨fun _ ↦ Measurable.of_discrete,
      fun r ↦ ae_of_all _ (indX_zero_or_one _ r), indX_castLT_cond _⟩)).congr' ?_
  filter_upwards [hk] with n ⟨_, hklog⟩
  dsimp only [nonsingularProbUnit]; simp only [Nat.min_eq_left (le_self_of_le_log hklog)]

/-- Asymptotic convergence $\mathbb{P}(Y \ge (1 - \varepsilon) \ell \alpha_k) \to 1$ as
$n \to \infty$ whenever $1 \le k(n) \le \ln n$ eventually and $\varepsilon > 0$. -/
theorem tendsto_orderedBasesMeasure_sum_indY_ge {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {k : ℕ → ℕ} (hk : ∀ᶠ n in Filter.atTop, 1 ≤ k n ∧ (k n : ℝ) ≤ Real.log (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦ (orderedBasesMeasure 𝔽 n).real
        {ω | (1 - ε) * ((n / k n : ℕ) : ℝ) * nonsingularProb (Fintype.card 𝔽) (k n) ≤
          ∑ r : Fin (n / min (k n) n), (indY (Nat.min_le_right (k n) n) r (ω.U, ω.V) : ℝ)})
      Filter.atTop (nhds 1) := by
  refine (tendsto_measureReal_sum_ge_one_sub_mul_eq_one
    (P := fun n ↦ orderedBasesMeasure 𝔽 n) (ℓ := fun n ↦ n / min (k n) n)
    (q := fun n ↦ nonsingularProbUnit 𝔽 (min (k n) n)) (α₀ := eulerAlphaUnit 𝔽)
    (W := fun n r ω ↦ indY (Nat.min_le_right (k n) n) r (ω.U, ω.V))
    (tendsto_nat_div_atTop_of_le_log (hk_min_of_hk hk)) (eulerAlpha_pos Fintype.one_lt_card)
    (Filter.Eventually.of_forall fun n ↦
      (eulerAlpha_lt_nonsingularProb Fintype.one_lt_card (min (k n) n)).le) hε
    (Filter.Eventually.of_forall fun _ ↦ ⟨fun _ ↦ Measurable.of_discrete,
      fun r ↦ ae_of_all _ (indY_zero_or_one _ r), indY_castLT_cond _⟩)).congr' ?_
  filter_upwards [hk] with n ⟨_, hklog⟩
  dsimp only [nonsingularProbUnit]; simp only [Nat.min_eq_left (le_self_of_le_log hklog)]

/-- Bilateral symmetric-exchange sum concentration: for every $0 \le \varepsilon$,
$\mathbb{P}(Z \ge (2(1 - \varepsilon)\alpha - 1)\ell) > 1 - 4 \exp(-\varepsilon^2 \ell \alpha / 3)$.
-/
theorem orderedBasesMeasure_sum_indZ_ge_gt {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ}
    (hk : k ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    (orderedBasesMeasure 𝔽 n).real
        {ω | (2 * (1 - ε) * eulerAlpha (Fintype.card 𝔽) - 1) * ((n / k : ℕ) : ℝ) ≤
          ∑ r : Fin (n / k), (indZ hk r (ω.U, ω.V) : ℝ)} >
      1 - 4 * Real.exp (-ε ^ 2 * (((n / k : ℕ) : ℝ) * eulerAlpha (Fintype.card 𝔽)) / 3) :=
  measureReal_sum_inter_ge_two_mul_one_sub_sub_one_gt
    (α := eulerAlphaUnit 𝔽) (α_X := nonsingularProbUnit 𝔽 k) (α_Y := nonsingularProbUnit 𝔽 k)
    (eulerAlpha_lt_nonsingularProb Fintype.one_lt_card k).le
    (eulerAlpha_lt_nonsingularProb Fintype.one_lt_card k).le
    (fun _ ↦ Measurable.of_discrete) (fun _ ↦ Measurable.of_discrete)
    (fun r ↦ ae_of_all _ (indX_zero_or_one hk r)) (fun r ↦ ae_of_all _ (indY_zero_or_one hk r))
    (fun _ ↦ ae_of_all _ fun _ hXY ↦ by rw [indZ_eq_one_iff.mpr hXY])
    (indX_castLT_cond hk) (indY_castLT_cond hk) hε

/-- Linear growth of $Z = \sum_r Z_r$ when $q = |\mathbb{F}| > 2$ and $1 \le k(n) \le \ln n$
eventually: there exists $c > 0$ such that $\mathbb{P}(Z \ge c \ell) \to 1$ as $n \to \infty$. -/
theorem exists_pos_tendsto_orderedBasesMeasure_sum_indZ_ge {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    (hcard : 2 < Fintype.card 𝔽) {k : ℕ → ℕ}
    (hk : ∀ᶠ n in Filter.atTop, 1 ≤ k n ∧ (k n : ℝ) ≤ Real.log (n : ℝ)) :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto
        (fun n ↦ (orderedBasesMeasure 𝔽 n).real
          {ω | c * ((n / k n : ℕ) : ℝ) ≤
            ∑ r : Fin (n / min (k n) n), (indZ (Nat.min_le_right (k n) n) r (ω.U, ω.V) : ℝ)})
        Filter.atTop (nhds 1) := by
  have hα_gt : (1 / 2 : ℝ) < (eulerAlphaUnit 𝔽 : ℝ) := by
    dsimp only [eulerAlphaUnit]; linarith [five_ninths_lt_eulerAlpha hcard]
  obtain ⟨c, hc, hlim⟩ := exists_pos_tendsto_measureReal_sum_inter_ge_mul_div_eq_one
    (P := fun n ↦ orderedBasesMeasure 𝔽 n) (hk_min_of_hk hk) hα_gt
    (α_X := fun n ↦ nonsingularProbUnit 𝔽 (min (k n) n))
    (α_Y := fun n ↦ nonsingularProbUnit 𝔽 (min (k n) n))
    (X_ind := fun n r ω ↦ indX (Nat.min_le_right (k n) n) r (ω.U, ω.V))
    (Y_ind := fun n r ω ↦ indY (Nat.min_le_right (k n) n) r (ω.U, ω.V))
    (Z_ind := fun n r ω ↦ indZ (Nat.min_le_right (k n) n) r (ω.U, ω.V))
    (Filter.Eventually.of_forall fun _ ↦
      ⟨(eulerAlpha_lt_nonsingularProb Fintype.one_lt_card _).le,
        (eulerAlpha_lt_nonsingularProb Fintype.one_lt_card _).le,
        fun _ ↦ Measurable.of_discrete, fun _ ↦ Measurable.of_discrete,
        fun r ↦ ae_of_all _ (indX_zero_or_one _ r), fun r ↦ ae_of_all _ (indY_zero_or_one _ r),
        fun _ ↦ ae_of_all _ fun _ hXY ↦ by rw [indZ_eq_one_iff.mpr hXY],
        indX_castLT_cond _, indY_castLT_cond _⟩)
  refine ⟨c, hc, hlim.congr' ?_⟩
  filter_upwards [hk] with n ⟨_, hklog⟩
  simp only [Nat.min_eq_left (le_self_of_le_log hklog)]

/-- Product form of the subset-conditioned serial-exchange failure bound. -/
theorem orderedBasesMeasure_indZPrime_eq_zero_on_finset_le {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin (n / k))) :
    (orderedBasesMeasure 𝔽 n).real
        {ω | (∀ r ∈ S, indZ hk r (ω.U, ω.V) = 1) ∧
          ∀ r ∈ S, indZPrime hk r (ω.U, ω.V) = 0} ≤
      (1 - seqFullRankProb (Fintype.card 𝔽) k) ^ S.card *
        (orderedBasesMeasure 𝔽 n).real {ω | ∀ r ∈ S, indZ hk r (ω.U, ω.V) = 1} :=
  orderedBasesMeasure_real_le_of_natCard (natCard_indZPrime_eq_zero_on_finset_le hk S)

/-- Conditional probability bound $\mathbb{P}(Z'_r = 0,\, \forall r \in S \mid Z_r = 1,\,
\forall r \in S) \le (1 - \beta_k)^{|S|}$. -/
theorem cond_orderedBasesMeasure_indZPrime_eq_zero_on_finset_le {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin (n / k))) :
    ((orderedBasesMeasure 𝔽 n)[|{ω | ∀ r ∈ S, indZ hk r (ω.U, ω.V) = 1}]).real
        {ω | ∀ r ∈ S, indZPrime hk r (ω.U, ω.V) = 0} ≤
      (1 - seqFullRankProb (Fintype.card 𝔽) k) ^ S.card :=
  cond_orderedBasesMeasure_le_of_real_le
    (pow_nonneg (sub_nonneg.mpr (seqFullRankProb_le_one Fintype.card_pos k)) S.card)
    (orderedBasesMeasure_indZPrime_eq_zero_on_finset_le hk S)

/-- Product form of the sum-conditioned serial-exchange failure bound. -/
theorem orderedBasesMeasure_sum_indZPrime_eq_zero_and_sum_indZ_eq_le {𝔽 : Type*} [Field 𝔽]
    [Fintype 𝔽] {n k : ℕ} (hk : k ≤ n) (s : ℕ) :
    (orderedBasesMeasure 𝔽 n).real
        {ω | (∑ r : Fin (n / k), indZ hk r (ω.U, ω.V) = s) ∧
          ∑ r : Fin (n / k), indZPrime hk r (ω.U, ω.V) = 0} ≤
      (1 - seqFullRankProb (Fintype.card 𝔽) k) ^ s *
        (orderedBasesMeasure 𝔽 n).real {ω | ∑ r : Fin (n / k), indZ hk r (ω.U, ω.V) = s} :=
  orderedBasesMeasure_real_le_of_natCard (natCard_sum_indZPrime_eq_zero_of_sum_indZ_eq_le hk s)

/-- Conditional probability bound $\mathbb{P}(Z' = 0 \mid Z = s) \le (1 - \beta_k)^s$. -/
theorem cond_orderedBasesMeasure_sum_indZPrime_eq_zero_le {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {n k : ℕ} (hk : k ≤ n) (s : ℕ) :
    ((orderedBasesMeasure 𝔽 n)[|{ω | ∑ r : Fin (n / k), indZ hk r (ω.U, ω.V) = s}]).real
        {ω | ∑ r : Fin (n / k), indZPrime hk r (ω.U, ω.V) = 0} ≤
      (1 - seqFullRankProb (Fintype.card 𝔽) k) ^ s :=
  cond_orderedBasesMeasure_le_of_real_le
    (pow_nonneg (sub_nonneg.mpr (seqFullRankProb_le_one Fintype.card_pos k)) s)
    (orderedBasesMeasure_sum_indZPrime_eq_zero_and_sum_indZ_eq_le hk s)

/-! ### 4. Proof of the Main Asymptotic Theorem -/

private lemma measureReal_sum_fiber {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ℕ) (F : Finset ℕ) :
    (∑ s ∈ F, P.real {ω | f ω = s}) = P.real {ω | f ω ∈ F} := by
  have heq : {ω | f ω ∈ F} = ⋃ s ∈ F, {ω | f ω = s} := by ext ω; simp
  have hdisj : (↑F : Set ℕ).PairwiseDisjoint (fun s : ℕ ↦ {ω | f ω = s}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [heq, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]

/-- Law-of-total-probability upper bound on $\mathbb{P}(Z' = 0)$: for $1 \le k \le n$ and any
threshold $c \in \mathbb{R}$,
$\mathbb{P}(Z' = 0) \le \mathbb{P}(Z < c\ell) + (1 - \beta_k)^{c\ell} \mathbb{P}(Z \ge c\ell)$. -/
theorem orderedBasesMeasure_sum_indZPrime_eq_zero_le {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ}
    (hk : k ≤ n) (hk_pos : 1 ≤ k) (c : ℝ) :
    (orderedBasesMeasure 𝔽 n).real {ω | ∑ r : Fin (n / k), indZPrime hk r (ω.U, ω.V) = 0} ≤
      (orderedBasesMeasure 𝔽 n).real
          {ω | (∑ r : Fin (n / k), (indZ hk r (ω.U, ω.V) : ℝ)) < c * ((n / k : ℕ) : ℝ)} +
        (1 - seqFullRankProb (Fintype.card 𝔽) k) ^ (c * ((n / k : ℕ) : ℝ)) *
          (orderedBasesMeasure 𝔽 n).real
            {ω | c * ((n / k : ℕ) : ℝ) ≤ ∑ r : Fin (n / k), (indZ hk r (ω.U, ω.V) : ℝ)} := by
  classical
  let P := orderedBasesMeasure 𝔽 n
  let ℓ : ℕ := n / k
  let Z : OrderedBasisSample 𝔽 n → ℕ := fun ω ↦ ∑ r : Fin ℓ, indZ hk r (ω.U, ω.V)
  let Z' : OrderedBasisSample 𝔽 n → ℕ := fun ω ↦ ∑ r : Fin ℓ, indZPrime hk r (ω.U, ω.V)
  let β : ℝ := seqFullRankProb (Fintype.card 𝔽) k
  have hZ_lt : ∀ ω, Z ω < ℓ + 1 := fun ω ↦ Nat.lt_succ_of_le <|
    (Finset.sum_le_sum fun r _ ↦ indZ_le_one hk r (ω.U, ω.V)).trans_eq (by simp [ℓ])
  have h1β_pos : 0 < 1 - β := sub_pos.mpr (seqFullRankProb_lt_one Fintype.one_lt_card hk_pos)
  have h1β_le : 1 - β ≤ 1 := sub_le_self 1 (seqFullRankProb_nonneg Fintype.card_pos k)
  let S_lt : Finset ℕ := (Finset.range (ℓ + 1)).filter fun s ↦ (s : ℝ) < c * (ℓ : ℝ)
  let S_ge : Finset ℕ := (Finset.range (ℓ + 1)).filter fun s ↦ ¬ ((s : ℝ) < c * (ℓ : ℝ))
  have hpart_Z' : {ω | Z' ω = 0} = ⋃ s ∈ Finset.range (ℓ + 1), {ω | Z ω = s ∧ Z' ω = 0} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    exact ⟨fun h0 ↦ ⟨Z ω, hZ_lt ω, rfl, h0⟩, fun ⟨_, _, _, h0⟩ ↦ h0⟩
  have hdisj_Z' : (↑(Finset.range (ℓ + 1)) : Set ℕ).PairwiseDisjoint
      (fun s : ℕ ↦ {ω | Z ω = s ∧ Z' ω = 0}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hlt_eq : {ω | (∑ r : Fin ℓ, (indZ hk r (ω.U, ω.V) : ℝ)) < c * (ℓ : ℝ)} =
      {ω | Z ω ∈ S_lt} := by
    ext ω
    simp only [S_lt, Z, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_range, Nat.cast_sum]
    exact ⟨fun hlt ↦ ⟨hZ_lt ω, hlt⟩, fun h ↦ h.2⟩
  have hge_eq : {ω | c * (ℓ : ℝ) ≤ ∑ r : Fin ℓ, (indZ hk r (ω.U, ω.V) : ℝ)} =
      {ω | Z ω ∈ S_ge} := by
    ext ω
    simp only [S_ge, Z, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_range, Nat.cast_sum,
      not_lt]
    exact ⟨fun hge ↦ ⟨hZ_lt ω, hge⟩, fun h ↦ h.2⟩
  change P.real {ω | Z' ω = 0} ≤
    P.real {ω | (∑ r : Fin ℓ, (indZ hk r (ω.U, ω.V) : ℝ)) < c * (ℓ : ℝ)} +
      (1 - β) ^ (c * (ℓ : ℝ)) * P.real {ω | c * (ℓ : ℝ) ≤ ∑ r : Fin ℓ, (indZ hk r (ω.U, ω.V) : ℝ)}
  rw [hpart_Z', measureReal_biUnion_finset hdisj_Z' (fun _ _ ↦ MeasurableSet.of_discrete),
    hlt_eq, ← measureReal_sum_fiber P Z S_lt, hge_eq, ← measureReal_sum_fiber P Z S_ge,
    Finset.mul_sum]
  calc ∑ s ∈ Finset.range (ℓ + 1), P.real {ω | Z ω = s ∧ Z' ω = 0}
      ≤ ∑ s ∈ Finset.range (ℓ + 1), (1 - β) ^ s * P.real {ω | Z ω = s} :=
        Finset.sum_le_sum fun s _ ↦
          orderedBasesMeasure_sum_indZPrime_eq_zero_and_sum_indZ_eq_le hk s
    _ = (∑ s ∈ S_lt, (1 - β) ^ s * P.real {ω | Z ω = s}) +
          ∑ s ∈ S_ge, (1 - β) ^ s * P.real {ω | Z ω = s} := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (ℓ + 1))
          (fun s ↦ (s : ℝ) < c * (ℓ : ℝ))]
    _ ≤ (∑ s ∈ S_lt, P.real {ω | Z ω = s}) +
          ∑ s ∈ S_ge, (1 - β) ^ (c * (ℓ : ℝ)) * P.real {ω | Z ω = s} := by
        refine add_le_add (Finset.sum_le_sum fun s _ ↦ ?_) (Finset.sum_le_sum fun s hs ↦ ?_)
        · exact mul_le_of_le_one_left measureReal_nonneg (pow_le_one₀ h1β_pos.le h1β_le)
        · have hs_ge : c * (ℓ : ℝ) ≤ (s : ℝ) := not_lt.mp (Finset.mem_filter.mp hs).2
          have hpow_le : (1 - β) ^ s ≤ (1 - β) ^ (c * (ℓ : ℝ)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1β_pos, Real.rpow_def_of_pos h1β_pos]
            exact Real.exp_le_exp.mpr
              (mul_le_mul_of_nonpos_left hs_ge (Real.log_nonpos h1β_pos.le h1β_le))
          exact mul_le_mul_of_nonneg_right hpow_le measureReal_nonneg

/-- Elementary analytic limit $\lim_{n \to \infty} (1 - (1 - q^{-1})^{k(n)})^{c \lfloor n / k(n)
\rfloor} = 0$ for every $q \ge 2$, $c > 0$, and $1 \le k(n) \le \ln n$ eventually. -/
theorem tendsto_one_sub_seqFullRankProb_rpow_zero {q : ℕ} (hq : 2 ≤ q) {c : ℝ} (hc : 0 < c)
    {k : ℕ → ℕ} (hk : ∀ᶠ n in Filter.atTop, 1 ≤ k n ∧ (k n : ℝ) ≤ Real.log (n : ℝ)) :
    Filter.Tendsto
      (fun n ↦ (1 - seqFullRankProb q (k n)) ^ (c * ((n / k n : ℕ) : ℝ)))
      Filter.atTop (nhds 0) := by
  let r : ℝ := 1 - 1 / (q : ℝ)
  have hinv_le : 1 / (q : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
  have hinv_pos : 0 < 1 / (q : ℝ) := by positivity
  have hr_ge : (1 / 2 : ℝ) ≤ r := by dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  let δ : ℝ := Real.log r
  have hδ_neg : δ < 0 := Real.log_neg hr_pos hr_lt
  have h1δ_pos : 0 < 1 + δ := by
    have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hexp1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
      calc (9 / 4 : ℝ) = (3 / 2) * (3 / 2) := by norm_num
        _ ≤ Real.exp (1 / 2) * Real.exp (1 / 2) := mul_self_le_mul_self (by norm_num) h32
        _ = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hexp_neg1 : Real.exp (-1) < r := by
      rw [Real.exp_neg]
      have hinv_exp : (Real.exp 1)⁻¹ ≤ 4 / 9 := by
        simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 9 / 4) hexp1
      linarith
    linarith [(Real.lt_log_iff_exp_lt hr_pos).mpr hexp_neg1]
  let η : ℝ := (1 + δ) / 2
  have hη_pos : 0 < η := by positivity
  have hdiv_top := tendsto_nat_div_atTop_of_le_log hk
  have hupper : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(c * η / 2) * (n : ℝ) ^ η))
      Filter.atTop (nhds 0) := by
    have hmul := Filter.Tendsto.const_mul_atTop (by positivity : 0 < c * η / 2)
      ((tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop)
    have hneg : Filter.Tendsto (fun n : ℕ ↦ -(c * η / 2) * (n : ℝ) ^ η)
        Filter.atTop Filter.atBot := by
      simpa only [Function.comp_def, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp hmul
    exact Real.tendsto_exp_atBot.comp hneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hk] with n ⟨hk1, _⟩
    exact (Real.rpow_pos_of_pos (sub_pos.mpr (seqFullRankProb_lt_one (by omega) hk1)) _).le
  · filter_upwards [hk, hdiv_top.eventually (Filter.eventually_ge_atTop 1)] with
      n ⟨hk1, hklog⟩ hℓ1
    let ℓ : ℕ := n / k n
    have hk_one : (1 : ℝ) ≤ (k n : ℝ) := Nat.one_le_cast.mpr hk1
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (hk_one.trans hklog)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp at hlog_pos
      · exact Nat.cast_pos.mpr hpos
    have hn_le_mul : n ≤ 2 * ℓ * k n := by
      have hdiv_mod := Nat.div_add_mod n (k n)
      have hmod := Nat.mod_lt n hk1
      have h2 : k n * (ℓ + 1) ≤ k n * (2 * ℓ) := Nat.mul_le_mul_left (k n) (by omega)
      have h1 : n < k n * (ℓ + 1) := by dsimp [ℓ]; linarith
      linarith
    have hℓ_ge : (n : ℝ) / (2 * Real.log (n : ℝ)) ≤ (ℓ : ℝ) := by
      have hn_real : (n : ℝ) ≤ 2 * (ℓ : ℝ) * (k n : ℝ) := by exact_mod_cast hn_le_mul
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have hβ_ge : (n : ℝ) ^ δ ≤ seqFullRankProb q (k n) := by
      rw [seqFullRankProb_def]; change (n : ℝ) ^ δ ≤ r ^ k n
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hr_pos]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hlog_upper : Real.log (n : ℝ) ≤ (n : ℝ) ^ η / η := by
      refine (le_div_iff₀' hη_pos).mpr ?_
      rw [← Real.log_rpow hn_pos η]
      exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos η)).trans (by linarith)
    have hprod_ge : η / 2 * (n : ℝ) ^ η ≤ (ℓ : ℝ) * seqFullRankProb q (k n) := by
      have hrpow_split : (n : ℝ) * (n : ℝ) ^ δ = (n : ℝ) ^ η * (n : ℝ) ^ η := by
        have h1 : (n : ℝ) * (n : ℝ) ^ δ = (n : ℝ) ^ ((1 : ℝ) + δ) := by
          rw [Real.rpow_add hn_pos, Real.rpow_one]
        have h2 : (1 : ℝ) + δ = η + η := by dsimp [η]; ring
        rw [h1, h2, Real.rpow_add hn_pos]
      have hdiv_ge : η / 2 * (n : ℝ) ^ η ≤ (n : ℝ) / (2 * Real.log (n : ℝ)) * (n : ℝ) ^ δ := by
        have hnη_pos : 0 < (n : ℝ) ^ η := Real.rpow_pos_of_pos hn_pos η
        have hrewrite : (n : ℝ) / (2 * Real.log (n : ℝ)) * (n : ℝ) ^ δ =
            ((n : ℝ) ^ η * (n : ℝ) ^ η) / (2 * Real.log (n : ℝ)) := by
          rw [← hrpow_split]; ring
        rw [hrewrite, le_div_iff₀ (by positivity)]
        have hmul_log := mul_le_mul_of_nonneg_left hlog_upper (by positivity : 0 ≤ η * (n : ℝ) ^ η)
        have hcancel : η * (n : ℝ) ^ η * ((n : ℝ) ^ η / η) = (n : ℝ) ^ η * (n : ℝ) ^ η := by
          field_simp [hη_pos.ne']
        rw [hcancel] at hmul_log; linarith
      exact hdiv_ge.trans (mul_le_mul hℓ_ge hβ_ge (Real.rpow_pos_of_pos hn_pos δ).le
        (Nat.cast_nonneg ℓ))
    have h1β_pos : 0 < 1 - seqFullRankProb q (k n) :=
      sub_pos.mpr (seqFullRankProb_lt_one (by omega) hk1)
    rw [Real.rpow_def_of_pos h1β_pos]; refine Real.exp_le_exp.mpr ?_
    have hlog_1β : Real.log (1 - seqFullRankProb q (k n)) ≤ -seqFullRankProb q (k n) := by
      linarith [Real.log_le_sub_one_of_pos h1β_pos]
    have hmul1 := mul_le_mul_of_nonneg_right hlog_1β (by positivity : 0 ≤ c * (ℓ : ℝ))
    have hmul2 := mul_le_mul_of_nonneg_left hprod_ge hc.le
    linarith

/-- For $q = |\mathbb{F}| > 2$ and $1 \le k(n) \le \ln n$ eventually, the probability that at least
one disjoint $k(n)$-block $\mathcal{V}_r$ satisfies $Z'_r = 1$ tends to $1$ as $n \to \infty$. -/
theorem tendsto_orderedBasesMeasure_sum_indZPrime_pos {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    (hcard : 2 < Fintype.card 𝔽) {k : ℕ → ℕ}
    (hk : ∀ᶠ n in Filter.atTop, 1 ≤ k n ∧ (k n : ℝ) ≤ Real.log (n : ℝ)) :
    Filter.Tendsto
      (fun n ↦ (orderedBasesMeasure 𝔽 n).real
        {ω | 0 < ∑ r : Fin (n / min (k n) n),
          indZPrime (Nat.min_le_right (k n) n) r (ω.U, ω.V)})
      Filter.atTop (nhds 1) := by
  obtain ⟨c, hc, hZ_lim⟩ := exists_pos_tendsto_orderedBasesMeasure_sum_indZ_ge (𝔽 := 𝔽) hcard hk
  have hβ_lim := tendsto_one_sub_seqFullRankProb_rpow_zero (q := Fintype.card 𝔽) (by omega) hc hk
  have hzero_lim : Filter.Tendsto
      (fun n ↦ (orderedBasesMeasure 𝔽 n).real
        {ω | ∑ r : Fin (n / min (k n) n),
          indZPrime (Nat.min_le_right (k n) n) r (ω.U, ω.V) = 0})
      Filter.atTop (nhds 0) := by
    have hup_lim : Filter.Tendsto
        (fun n ↦ ((1 : ℝ) - (orderedBasesMeasure 𝔽 n).real
            {ω | c * ((n / k n : ℕ) : ℝ) ≤
              ∑ r : Fin (n / min (k n) n),
                (indZ (Nat.min_le_right (k n) n) r (ω.U, ω.V) : ℝ)}) +
          (1 - seqFullRankProb (Fintype.card 𝔽) (k n)) ^ (c * ((n / k n : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hZ_lim).add hβ_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hk] with n ⟨hk1, hklog⟩
    have hmin : min (k n) n = k n := Nat.min_eq_left (le_self_of_le_log hklog)
    have hk_min_pos : 1 ≤ min (k n) n := by rw [hmin]; exact hk1
    have htot := orderedBasesMeasure_sum_indZPrime_eq_zero_le
      (𝔽 := 𝔽) (Nat.min_le_right (k n) n) hk_min_pos c
    let P := orderedBasesMeasure 𝔽 n
    let E_ge : Set (OrderedBasisSample 𝔽 n) :=
      {ω | c * ((n / min (k n) n : ℕ) : ℝ) ≤
        ∑ r : Fin (n / min (k n) n), (indZ (Nat.min_le_right (k n) n) r (ω.U, ω.V) : ℝ)}
    have hcompl :
        {ω : OrderedBasisSample 𝔽 n |
          (∑ r : Fin (n / min (k n) n),
            (indZ (Nat.min_le_right (k n) n) r (ω.U, ω.V) : ℝ)) <
            c * ((n / min (k n) n : ℕ) : ℝ)} = E_geᶜ := by ext ω; simp [E_ge]
    rw [hcompl, probReal_compl_eq_one_sub (μ := P) MeasurableSet.of_discrete] at htot
    have h1β_pos : 0 < 1 - seqFullRankProb (Fintype.card 𝔽) (min (k n) n) :=
      sub_pos.mpr (seqFullRankProb_lt_one Fintype.one_lt_card hk_min_pos)
    have hprod_le :
        (1 - seqFullRankProb (Fintype.card 𝔽) (min (k n) n)) ^
            (c * ((n / min (k n) n : ℕ) : ℝ)) * P.real E_ge ≤
          (1 - seqFullRankProb (Fintype.card 𝔽) (min (k n) n)) ^
            (c * ((n / min (k n) n : ℕ) : ℝ)) :=
      mul_le_of_le_one_right (Real.rpow_pos_of_pos h1β_pos _).le measureReal_le_one
    have hsum_le : P.real {ω | ∑ r : Fin (n / min (k n) n),
        indZPrime (Nat.min_le_right (k n) n) r (ω.U, ω.V) = 0} ≤
        (1 - P.real E_ge) +
          (1 - seqFullRankProb (Fintype.card 𝔽) (min (k n) n)) ^
            (c * ((n / min (k n) n : ℕ) : ℝ)) := by linarith
    simpa only [P, E_ge, hmin] using hsum_le
  have hpos_eq : ∀ n,
      (orderedBasesMeasure 𝔽 n).real
        {ω | 0 < ∑ r : Fin (n / min (k n) n),
          indZPrime (Nat.min_le_right (k n) n) r (ω.U, ω.V)} =
      1 - (orderedBasesMeasure 𝔽 n).real
        {ω | ∑ r : Fin (n / min (k n) n),
          indZPrime (Nat.min_le_right (k n) n) r (ω.U, ω.V) = 0} := fun n ↦ by
    have hc_set :
        {ω : OrderedBasisSample 𝔽 n | 0 < ∑ r : Fin (n / min (k n) n),
          indZPrime (Nat.min_le_right (k n) n) r (ω.U, ω.V)} =
        {ω : OrderedBasisSample 𝔽 n | ∑ r : Fin (n / min (k n) n),
          indZPrime (Nat.min_le_right (k n) n) r (ω.U, ω.V) = 0}ᶜ := by
      ext ω; simp [Nat.pos_iff_ne_zero]
    rw [hc_set, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  simp_rw [hpos_eq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero_lim

/-- **Main Theorem (Ordered-Basis Formulation)**: for any finite field `𝔽` with `2 < Fintype.card 𝔽`
and any sequence `k : ℕ → ℕ` satisfying `(k n : ℝ) ≤ Real.log n` eventually, the probability under
`orderedBasesMeasure 𝔽 n` that `firstBlockSet (min (k n) n) _ ω.U` is serially exchangeable with
some subset `Y ⊆ orderedBasisSet V` tends to `1` as `n → ∞`. -/
theorem tendsto_orderedBases_exists_seriallyExchangeable (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽]
    (hcard : 2 < Fintype.card 𝔽) {k : ℕ → ℕ}
    (hk : ∀ᶠ n in Filter.atTop, (k n : ℝ) ≤ Real.log (n : ℝ)) :
    Filter.Tendsto
      (fun n ↦ (orderedBasesMeasure 𝔽 n).real
        {ω | ∃ Y ⊆ orderedBasisSet ω.V,
          IsSeriallyExchangeable (spaceMatroid 𝔽 n) (orderedBasisSet ω.U)
            (firstBlockSet (min (k n) n) (Nat.min_le_right (k n) n) ω.U)
            (orderedBasisSet ω.V) Y})
      Filter.atTop (nhds 1) := by
  let kPos : ℕ → ℕ := fun n ↦ max (k n) 1
  have hlog_ge_one : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 1)
  have hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kPos n ∧ (kPos n : ℝ) ≤ Real.log (n : ℝ) := by
    filter_upwards [hk, hlog_ge_one] with n hkn h1
    exact ⟨Nat.le_max_right _ _, by rw [Nat.cast_max, Nat.cast_one]; exact max_le hkn h1⟩
  have hZ'_pos := tendsto_orderedBasesMeasure_sum_indZPrime_pos (𝔽 := 𝔽) hcard hkPos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hZ'_pos tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hk] with n _
  rcases Nat.eq_zero_or_pos (k n) with hk0 | hk_pos
  · have hmin0 : min (k n) n = 0 := by simp [hk0]
    have huniv : {ω : OrderedBasisSample 𝔽 n | ∃ Y ⊆ orderedBasisSet ω.V,
        IsSeriallyExchangeable (spaceMatroid 𝔽 n) (orderedBasisSet ω.U)
          (firstBlockSet (min (k n) n) (Nat.min_le_right (k n) n) ω.U)
          (orderedBasisSet ω.V) Y} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω ↦ ⟨∅, Set.empty_subset _, ?_⟩
      have hemp : firstBlockSet (min (k n) n) (Nat.min_le_right (k n) n) ω.U = ∅ := by
        rw [firstBlockSet_eq_image, hmin0]; ext v; simp
      rw [hemp]
      exact isSeriallyExchangeable_empty (orderedBasisSet_isBase ω.U) (orderedBasisSet_isBase ω.V)
    have hp1 : (orderedBasesMeasure 𝔽 n).real Set.univ = 1 := by simp [Measure.real]
    rw [huniv, hp1]; exact measureReal_le_one
  · have hkPos_eq : kPos n = k n := max_eq_left (Nat.succ_le_of_lt hk_pos)
    have hle_pos := (orderedBasesMeasure_sum_indZPrime_pos_le (𝔽 := 𝔽)
      (Nat.min_le_right (kPos n) n)).trans_eq
      (randomBasisMeasure_seriallyExchangeable_eq (Nat.min_le_right (kPos n) n))
    have heq_set :
        {ω : OrderedBasisSample 𝔽 n | ∃ Y ⊆ orderedBasisSet ω.V,
          IsSeriallyExchangeable (spaceMatroid 𝔽 n) (orderedBasisSet ω.U)
            (firstBlockSet (min (kPos n) n) (Nat.min_le_right (kPos n) n) ω.U)
            (orderedBasisSet ω.V) Y} =
        {ω : OrderedBasisSample 𝔽 n | ∃ Y ⊆ orderedBasisSet ω.V,
          IsSeriallyExchangeable (spaceMatroid 𝔽 n) (orderedBasisSet ω.U)
            (firstBlockSet (min (k n) n) (Nat.min_le_right (k n) n) ω.U)
            (orderedBasisSet ω.V) Y} := by
      congr 1; ext ω; simp [kPos, hkPos_eq]
    exact heq_set ▸ hle_pos

/-- **Main Theorem (Unordered Random Bases in $\mathbb{F}_q^n$)**: let `𝔽` be a finite field of
order $q = |\mathbb{F}| > 2$, and let `k : ℕ → ℕ` satisfy $k(n) \le \ln n$ eventually as
$n \to \infty$. Under the uniform distribution on triples `(B₁, B₂, X)` where `B₁` and `B₂` are
bases of `Fin n → 𝔽` and `X ⊆ B₁` is a `k n`-element subset, the probability that there exists a
`k n`-element subset `Y ⊆ B₂` serially exchangeable with `X` tends to `1` as $n \to \infty$. -/
theorem tendsto_randomBases_seriallyExchangeable (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽]
    (hcard : 2 < Fintype.card 𝔽) {k : ℕ → ℕ}
    (hk : ∀ᶠ n in Filter.atTop, (k n : ℝ) ≤ Real.log (n : ℝ)) :
    Filter.Tendsto
      (fun n ↦ (randomBasisMeasure (spaceMatroid 𝔽 n) (k n)).real
        {t | ∃ Y ⊆ t.B₂, Y.ncard = k n ∧
          IsSeriallyExchangeable (spaceMatroid 𝔽 n) t.B₁ t.X t.B₂ Y})
      Filter.atTop (nhds 1) := by
  refine (tendsto_orderedBases_exists_seriallyExchangeable 𝔽 hcard hk).congr' ?_
  filter_upwards [hk] with n hkn
  have hle : k n ≤ n := le_self_of_le_log hkn
  simpa only [Nat.min_eq_left hle] using (randomBasisMeasure_seriallyExchangeable_eq hle).symm

/-- Fixed-block-size specialization: for any finite field `𝔽` with `2 < Fintype.card 𝔽` and any
fixed `k : ℕ`, the random-basis serial-exchange probability in `Fin n → 𝔽` tends to `1` as
`n → ∞`. -/
theorem tendsto_randomBases_seriallyExchangeable_const (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽]
    (hcard : 2 < Fintype.card 𝔽) (k : ℕ) :
    Filter.Tendsto
      (fun n ↦ (randomBasisMeasure (spaceMatroid 𝔽 n) k).real
        {t | ∃ Y ⊆ t.B₂, Y.ncard = k ∧
          IsSeriallyExchangeable (spaceMatroid 𝔽 n) t.B₁ t.X t.B₂ Y})
      Filter.atTop (nhds 1) :=
  tendsto_randomBases_seriallyExchangeable 𝔽 hcard
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (k : ℝ)))

/-! ### 5. Matroid Isomorphism Invariance, General Vector Spaces, and Non-Vacuity -/

private lemma isSeriallyExchangeable_iso_image_imp {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {B₁ X₁ B₂ X₂ : Set α} (hB₁ : B₁ ⊆ M.E) (hX₁ : X₁ ⊆ M.E)
    (hB₂ : B₂ ⊆ M.E) (hX₂ : X₂ ⊆ M.E) (hser : IsSeriallyExchangeable M B₁ X₁ B₂ X₂) :
    IsSeriallyExchangeable N (e.image B₁) (e.image X₁) (e.image B₂) (e.image X₂) := by
  obtain ⟨m, x₁, x₂, rfl, rfl, hord⟩ := (isSeriallyExchangeable_def _ _ _ _ _).mp hser
  obtain ⟨hb₁, hb₂, hsub₁, hsub₂, hstep⟩ :=
    (isSeriallyExchangeableWithOrderings_def _ _ _ _ _ _).mp hord
  let y₁ : Fin m ↪ β := ⟨fun j ↦ (e.toEquiv ⟨x₁ j, hX₁ ⟨j, rfl⟩⟩).1,
    fun _ _ hj ↦ x₁.injective (congr_arg Subtype.val (e.toEquiv.injective (Subtype.ext hj)))⟩
  let y₂ : Fin m ↪ β := ⟨fun j ↦ (e.toEquiv ⟨x₂ j, hX₂ ⟨j, rfl⟩⟩).1,
    fun _ _ hj ↦ x₂.injective (congr_arg Subtype.val (e.toEquiv.injective (Subtype.ext hj)))⟩
  have himg_eq : ∀ (x : Fin m ↪ α) (hx : Set.range x ⊆ M.E) (S : Set (Fin m)),
      (fun j ↦ (e.toEquiv ⟨x j, hx ⟨j, rfl⟩⟩).1) '' S = e.image (x '' S) := by
    intro x hx S; ext d; simp only [Matroid.Iso.image_def, Set.mem_image, Set.mem_preimage]
    refine ⟨fun ⟨j, hjS, hd⟩ ↦ ⟨e.toEquiv ⟨x j, hx ⟨j, rfl⟩⟩,
        ⟨⟨x j, hx ⟨j, rfl⟩⟩, ⟨j, hjS, rfl⟩, rfl⟩, hd⟩,
      fun ⟨_, ⟨⟨_, _⟩, ⟨j, hjS, hxj⟩, rfl⟩, hd⟩ ↦ ⟨j, hjS, ?_⟩⟩
    subst hd; congr 2; exact Subtype.ext hxj
  have hy₁ : Set.range y₁ = e.image (Set.range x₁) := by
    rw [← Set.image_univ, ← Set.image_univ]; exact himg_eq x₁ hX₁ Set.univ
  have hy₂ : Set.range y₂ = e.image (Set.range x₂) := by
    rw [← Set.image_univ, ← Set.image_univ]; exact himg_eq x₂ hX₂ Set.univ
  refine (isSeriallyExchangeable_def _ _ _ _ _).mpr ⟨m, y₁, y₂, hy₁, hy₂,
    (isSeriallyExchangeableWithOrderings_def _ _ _ _ _ _).mpr
      ⟨(e.isBase_image_iff hB₁).mpr hb₁, (e.isBase_image_iff hB₂).mpr hb₂,
        hy₁ ▸ e.image_mono hsub₁, hy₂ ▸ e.image_mono hsub₂, fun i ↦ ?_⟩⟩
  have hs₁ : (B₁ \ (x₁ '' {j | j ≤ i})) ∪ (x₂ '' {j | j ≤ i}) ⊆ M.E :=
    union_subset (sdiff_subset.trans hB₁) ((image_subset_range _ _).trans hX₂)
  have hs₂ : (B₂ \ (x₂ '' {j | j ≤ i})) ∪ (x₁ '' {j | j ≤ i}) ⊆ M.E :=
    union_subset (sdiff_subset.trans hB₂) ((image_subset_range _ _).trans hX₁)
  rw [show y₁ '' {j | j ≤ i} = e.image (x₁ '' {j | j ≤ i}) from himg_eq x₁ hX₁ _,
    show y₂ '' {j | j ≤ i} = e.image (x₂ '' {j | j ≤ i}) from himg_eq x₂ hX₂ _,
    ← e.image_sdiff, ← e.image_union, ← e.image_sdiff, ← e.image_union,
    e.isBase_image_iff hs₁, e.isBase_image_iff hs₂]
  exact hstep i

/-- Matroid isomorphisms preserve `IsSeriallyExchangeable` on subsets of the ground set. -/
theorem isSeriallyExchangeable_iso_image_iff {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {B₁ X₁ B₂ X₂ : Set α} (hB₁ : B₁ ⊆ M.E) (hX₁ : X₁ ⊆ M.E)
    (hB₂ : B₂ ⊆ M.E) (hX₂ : X₂ ⊆ M.E) :
    IsSeriallyExchangeable N (e.image B₁) (e.image X₁) (e.image B₂) (e.image X₂) ↔
      IsSeriallyExchangeable M B₁ X₁ B₂ X₂ := by
  refine ⟨fun h ↦ ?_, isSeriallyExchangeable_iso_image_imp e hB₁ hX₁ hB₂ hX₂⟩
  have h' := isSeriallyExchangeable_iso_image_imp e.symm (e.image_subset_ground B₁)
    (e.image_subset_ground X₁) (e.image_subset_ground B₂) (e.image_subset_ground X₂) h
  rwa [e.symm_image_image hB₁, e.symm_image_image hX₁, e.symm_image_image hB₂,
    e.symm_image_image hX₂] at h'

private def RandomBasisChoice.mapIso {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {k : ℕ} (t : RandomBasisChoice M k) : RandomBasisChoice N k :=
  ⟨e.image t.B₁, e.image t.B₂, e.image t.X,
    (e.isBase_image_iff t.isBase_B₁.subset_ground).mpr t.isBase_B₁,
    (e.isBase_image_iff t.isBase_B₂.subset_ground).mpr t.isBase_B₂,
    e.image_mono t.X_subset, by
      rw [Matroid.Iso.image_def]
      exact ((t.X_finite.preimage Subtype.val_injective.injOn).image e.toEquiv).image Subtype.val,
    (e.ncard_image (t.X_subset.trans t.isBase_B₁.subset_ground)).trans t.ncard_X⟩

/-- Equivalence `RandomBasisChoice M k ≃ RandomBasisChoice N k` induced by `e : M.Iso N`. -/
def randomBasisChoiceIsoEquiv {α β : Type*} {M : Matroid α} {N : Matroid β} (e : M.Iso N)
    (k : ℕ) : RandomBasisChoice M k ≃ RandomBasisChoice N k :=
  ⟨RandomBasisChoice.mapIso e, RandomBasisChoice.mapIso e.symm,
    fun t ↦ RandomBasisChoice.ext (e.symm_image_image t.isBase_B₁.subset_ground)
      (e.symm_image_image t.isBase_B₂.subset_ground)
      (e.symm_image_image (t.X_subset.trans t.isBase_B₁.subset_ground)),
    fun t ↦ RandomBasisChoice.ext (e.image_symm_image t.isBase_B₁.subset_ground)
      (e.image_symm_image t.isBase_B₂.subset_ground)
      (e.image_symm_image (t.X_subset.trans t.isBase_B₁.subset_ground))⟩

/-- Isomorphic finite matroids have identical random-basis serial-exchange probabilities. -/
theorem randomBasisMeasure_seriallyExchangeable_eq_of_isIso {α β : Type*}
    {M : Matroid α} {N : Matroid β} [M.Finite] (h : M.IsIso N) (k : ℕ) :
    (randomBasisMeasure M k).real
        {t | ∃ Y ⊆ t.B₂, Y.ncard = k ∧ IsSeriallyExchangeable M t.B₁ t.X t.B₂ Y} =
      (randomBasisMeasure N k).real
        {t | ∃ Y ⊆ t.B₂, Y.ncard = k ∧ IsSeriallyExchangeable N t.B₁ t.X t.B₂ Y} := by
  obtain ⟨e⟩ := h
  conv_rhs =>
    rw [randomBasisMeasure_def, ← Equiv.map_uniformOn_univ (randomBasisChoiceIsoEquiv e k),
      Measure.real, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      ← Measure.real]
  rw [randomBasisMeasure_def]; congr 1; ext t
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, randomBasisChoiceIsoEquiv,
    RandomBasisChoice.mapIso, Equiv.coe_fn_mk]
  have hB₁E := t.isBase_B₁.subset_ground
  have hB₂E := t.isBase_B₂.subset_ground
  have hXE := t.X_subset.trans hB₁E
  refine ⟨fun ⟨Y, hY, hYcard, hser⟩ ↦ ⟨e.image Y, e.image_mono hY,
      (e.ncard_image (hY.trans hB₂E)).trans hYcard,
      (isSeriallyExchangeable_iso_image_iff e hB₁E hXE hB₂E (hY.trans hB₂E)).mpr hser⟩,
    fun ⟨Y', hY', hY'card, hser'⟩ ↦ ?_⟩
  have hY'E : Y' ⊆ N.E := hY'.trans (e.image_subset_ground t.B₂)
  refine ⟨e.symm.image Y', ?_, (e.symm.ncard_image hY'E).trans hY'card, ?_⟩
  · simpa only [e.symm_image_image hB₂E] using e.symm.image_mono hY'
  · refine (isSeriallyExchangeable_iso_image_iff e hB₁E hXE hB₂E
      (e.symm.image_subset_ground Y')).mp ?_
    rwa [e.image_symm_image hY'E]

/-- Coordinate-free generalization of the main theorem to any sequence of finite-dimensional
`𝔽`-vector spaces `V n` of dimension `Module.finrank 𝔽 (V n) = n` over a finite field `𝔽` of
order `q > 2`. -/
theorem tendsto_randomBases_vectorSpace_seriallyExchangeable (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽]
    (hcard : 2 < Fintype.card 𝔽) (V : ℕ → Type*) [∀ n, AddCommGroup (V n)]
    [∀ n, Module 𝔽 (V n)] [∀ n, Module.Finite 𝔽 (V n)] (hdim : ∀ n, Module.finrank 𝔽 (V n) = n)
    {k : ℕ → ℕ} (hk : ∀ᶠ n in Filter.atTop, (k n : ℝ) ≤ Real.log (n : ℝ)) :
    Filter.Tendsto
      (fun n ↦ (randomBasisMeasure (Matroid.vectorMatroid 𝔽 id (Set.univ : Set (V n))) (k n)).real
        {t | ∃ Y ⊆ t.B₂, Y.ncard = k n ∧
          IsSeriallyExchangeable (Matroid.vectorMatroid 𝔽 id (Set.univ : Set (V n)))
            t.B₁ t.X t.B₂ Y})
      Filter.atTop (nhds 1) := by
  refine (tendsto_randomBases_seriallyExchangeable 𝔽 hcard hk).congr fun n ↦ ?_
  let φ : V n ≃ₗ[𝔽] (Fin n → 𝔽) := LinearEquiv.ofFinrankEq (V n) (Fin n → 𝔽)
    (by rw [hdim n, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  have _ : Finite (V n) := Finite.of_equiv (Fin n → 𝔽) φ.toEquiv.symm
  have _ : (Matroid.vectorMatroid 𝔽 id (Set.univ : Set (V n))).Finite :=
    ⟨by rw [Matroid.vectorMatroid_ground]; exact Set.finite_univ⟩
  have hmap : (Matroid.vectorMatroid 𝔽 id (Set.univ : Set (V n))).mapEquiv φ.toEquiv =
      spaceMatroid 𝔽 n := by
    rw [spaceMatroid_def]
    refine Matroid.ext_indep (by simp) fun (S : Set (Fin n → 𝔽)) _ ↦ ?_
    rw [mapEquiv_indep_iff, Matroid.vectorMatroid_indep_iff, Matroid.vectorMatroid_indep_iff,
      and_iff_right (Set.subset_univ _), and_iff_right (Set.subset_univ _)]
    let g : S ≃ ↥(φ.toEquiv.symm '' S) := Equiv.Set.image φ.toEquiv.symm S φ.symm.injective
    rw [← linearIndependent_equiv g]
    exact LinearMap.linearIndependent_iff φ.symm.toLinearMap
      (LinearMap.ker_eq_bot.mpr φ.symm.injective)
  exact (randomBasisMeasure_seriallyExchangeable_eq_of_isIso
    ⟨Matroid.Iso.ofEquiv hmap⟩ (k n)).symm

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- **Concrete Intended-Domain Non-Vacuity Theorem**: over the prime field `𝔽 = ZMod 3`
(`Fintype.card (ZMod 3) = 3 > 2`) with growing logarithmic block sizes
`k n = ⌊Real.log (n : ℝ)⌋₊`, the block size `k n` diverges to `+∞`, satisfies
`(k n : ℝ) ≤ Real.log (n : ℝ)` eventually, and the random-basis serial-exchange probability in
`(ZMod 3)^n` converges to `1` as `n → ∞`. -/
theorem nonvacuous_tendsto_zmod3_floor_log :
    2 < Fintype.card (ZMod 3) ∧
    Filter.Tendsto (fun n : ℕ ↦ ⌊Real.log (n : ℝ)⌋₊) Filter.atTop Filter.atTop ∧
    (∀ᶠ n : ℕ in Filter.atTop, (⌊Real.log (n : ℝ)⌋₊ : ℝ) ≤ Real.log (n : ℝ)) ∧
    Filter.Tendsto
      (fun n ↦ (randomBasisMeasure (spaceMatroid (ZMod 3) n) ⌊Real.log (n : ℝ)⌋₊).real
        {t | ∃ Y ⊆ t.B₂, Y.ncard = ⌊Real.log (n : ℝ)⌋₊ ∧
          IsSeriallyExchangeable (spaceMatroid (ZMod 3) n) t.B₁ t.X t.B₂ Y})
      Filter.atTop (nhds 1) := by
  have hcard : 2 < Fintype.card (ZMod 3) := by rw [ZMod.card 3]; decide
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hfloor_top : Filter.Tendsto (fun n : ℕ ↦ ⌊Real.log (n : ℝ)⌋₊) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun m ↦ by
      filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (m : ℝ))] with n hn
      exact Nat.le_floor hn
  have hk_le : ∀ᶠ n : ℕ in Filter.atTop, (⌊Real.log (n : ℝ)⌋₊ : ℝ) ≤ Real.log (n : ℝ) := by
    filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop 0)] with n hn
    exact Nat.floor_le hn
  exact ⟨hcard, hfloor_top, hk_le, tendsto_randomBases_seriallyExchangeable (ZMod 3) hcard hk_le⟩

end Papers.arxiv_2305_01085
