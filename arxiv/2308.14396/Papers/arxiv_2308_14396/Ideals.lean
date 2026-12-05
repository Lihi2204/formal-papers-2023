module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafa{\l} Filip\'ow, Krzysztof Kowitz, Adam
   Kwela, Jacek Tryba, "New Hindman spaces", arXiv:2308.14396 (v1),
   https://arxiv.org/abs/2308.14396 (DOI: https://doi.org/10.1090/proc/15720). Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.Syndetic
public import Mathlib.Order.Ideal
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.PSeries

/-!
# Free Ideals, $F_\sigma$ Ideals, the Katětov Order, and $\mathcal{I}$-Spaces

This module formalizes the ideal-theoretic and convergence foundations for Hindman, van der Waerden,
and $\mathcal{I}$-spaces:

1. **Cantor-space encoding of subsets of $\mathbb{N}$**: the mutually inverse bijections
   `Set.ofBoolSeq` and `Set.toBoolSeq` identifying $\mathcal{P}(\mathbb{N})$ with the Cantor space
   $\mathbb{N} \to \mathrm{Bool}$.
2. **Free ideals, Katětov order, $P^+$-ideals, and $F_\sigma$ ideals**:
   `Order.Ideal.IsFreeIdeal`, `Order.Ideal.IsKatetovLE`, `Order.Ideal.IsPPlusIdeal`, and
   `Order.Ideal.IsFSigmaIdeal`, together with closed downward-closed covers of $F_\sigma$ ideals
   (`Order.Ideal.IsFSigmaIdeal.exists_closed_downward_cover`) and Mazur's theorem that every
   $F_\sigma$ ideal on $\mathbb{N}$ is a $P^+$-ideal (`Order.Ideal.IsFSigmaIdeal.isPPlusIdeal`).
3. **Concrete $F_\sigma$ free ideals on $\mathbb{N}$**: the summable ideal
   `Order.Ideal.summableIdeal` ($\mathcal{I}_{1/n} = \{A \subseteq \mathbb{N} \mid
   \sum_{n \in A} \frac{1}{n+1} < \infty\}$) and the van der Waerden ideal
   `Order.Ideal.vanDerWaerdenIdeal` ($\mathcal{W} = \{A \subseteq \mathbb{N} \mid A \text{ is not
   an AP-set}\}$), with proofs that both are free $F_\sigma$ ideals on $\mathbb{N}$.
4. **$\mathcal{I}$-spaces, van der Waerden spaces, and unique sequential limits**:
   `TopologicalSpace.IsIdealSpace`, `TopologicalSpace.IsVanDerWaerdenSpace`, and
   `TopologicalSpace.HasUniqueSeqLimits`, neighborhood and open-set characterizations of
   subsequence convergence along `Filter.atTop ⊓ Filter.principal A`, Katětov-order and
   homeomorphism invariance, equivalence of van der Waerden spaces with $\mathcal{W}$-spaces, and
   non-vacuity / separation witnesses on the Cantor space $\mathbb{N} \to \mathrm{Bool}$ and
   discrete $\mathbb{N}$.

## Main declarations

- **Cantor-space representation (`Set`)**:
  `Set.ofBoolSeq`, `Set.ofBoolSeq_def`, `Set.mem_ofBoolSeq_iff`, `Set.toBoolSeq`,
  `Set.toBoolSeq_def`, `Set.toBoolSeq_eq_true_iff`, `Set.toBoolSeq_eq_false_iff`,
  `Set.ofBoolSeq_toBoolSeq`, `Set.toBoolSeq_ofBoolSeq`.
- **Free ideals, Katětov order, $P^+$-ideals, and $F_\sigma$ ideals (`Order.Ideal`)**:
  `Order.Ideal.IsFreeIdeal`, `Order.Ideal.singleton_mem`, `Order.Ideal.finite_mem`,
  `Order.Ideal.infinite_of_notMem`, `Order.Ideal.univ_notMem`, `Order.Ideal.isFreeIdeal_iff`,
  `Order.Ideal.IsKatetovLE`, `Order.Ideal.isKatetovLE_def`, `Order.Ideal.isKatetovLE_iff`,
  `Order.Ideal.IsKatetovLE.refl`, `Order.Ideal.IsKatetovLE.trans`,
  `Order.Ideal.isKatetovLE_of_le`, `Order.Ideal.IsPPlusIdeal`, `Order.Ideal.isPPlusIdeal_def`,
  `Order.Ideal.isPPlusIdeal_iff`, `Order.Ideal.IsFSigmaIdeal`, `Order.Ideal.isFSigmaIdeal_def`,
  `Order.Ideal.isFSigmaIdeal_iff`, `Order.Ideal.IsFSigmaIdeal.exists_closed_downward_cover`,
  `Order.Ideal.IsFSigmaIdeal.isPPlusIdeal`.
- **Summable and van der Waerden ideals (`Order.Ideal`)**:
  `Order.Ideal.summableIdeal`, `Order.Ideal.summableIdeal_def`,
  `Order.Ideal.mem_summableIdeal_iff`, `Order.Ideal.mem_summableIdeal_iff_exists_bound`,
  `Order.Ideal.instIsFreeIdealSummableIdeal`, `Order.Ideal.isFSigmaIdeal_summableIdeal`,
  `Order.Ideal.vanDerWaerdenIdeal`, `Order.Ideal.vanDerWaerdenIdeal_def`,
  `Order.Ideal.mem_vanDerWaerdenIdeal_iff`, `Order.Ideal.instIsFreeIdealVanDerWaerdenIdeal`,
  `Order.Ideal.isFSigmaIdeal_vanDerWaerdenIdeal`.
- **$\mathcal{I}$-spaces, van der Waerden spaces, and unique sequential limits
  (`TopologicalSpace`)**:
  `TopologicalSpace.IsIdealSpace`, `TopologicalSpace.isIdealSpace_def`,
  `TopologicalSpace.isIdealSpace_iff`, `Homeomorph.isIdealSpace_iff`,
  `TopologicalSpace.tendsto_atTop_inf_principal_iff_finite`,
  `TopologicalSpace.tendsto_atTop_inf_principal_iff_isOpen_finite`,
  `TopologicalSpace.IsIdealSpace.of_isKatetovLE`, `TopologicalSpace.IsIdealSpace.anti_ideal`,
  `TopologicalSpace.IsVanDerWaerdenSpace`, `TopologicalSpace.isVanDerWaerdenSpace_def`,
  `TopologicalSpace.isVanDerWaerdenSpace_iff`, `Homeomorph.isVanDerWaerdenSpace_iff`,
  `TopologicalSpace.isVanDerWaerdenSpace_iff_isIdealSpace`,
  `TopologicalSpace.HasUniqueSeqLimits`, `TopologicalSpace.hasUniqueSeqLimits_def`,
  `TopologicalSpace.hasUniqueSeqLimits_iff`, `Homeomorph.hasUniqueSeqLimits_iff`,
  `TopologicalSpace.HasUniqueSeqLimits.of_t2Space`,
  `TopologicalSpace.isIdealSpace_cantor_of_isPPlusIdeal`,
  `TopologicalSpace.isIdealSpace_cantor_of_isFSigmaIdeal`,
  `TopologicalSpace.isVanDerWaerdenSpace_cantor`,
  `TopologicalSpace.not_isIdealSpace_nat_of_isFreeIdeal`.

## Source correspondence

Corresponds to `paper.tex`:
- Section 1 introductory definitions (lines 180–193): van der Waerden spaces
  (`IsVanDerWaerdenSpace`), free ideals on $\mathbb{N}$
  (`IsFreeIdeal`), the summable ideal $\mathcal{I}_{1/n}$
  (`summableIdeal`), the van der Waerden ideal $\mathcal{W}$
  (`vanDerWaerdenIdeal`), $F_\sigma$ ideals (`IsFSigmaIdeal`), proofs that
  $\mathcal{I}_{1/n}$ and $\mathcal{W}$ are free $F_\sigma$ ideals, $\mathcal{I}$-spaces
  (`IsIdealSpace`), and equivalence between van der Waerden spaces and
  $\mathcal{W}$-spaces (`isVanDerWaerdenSpace_iff_isIdealSpace`).
- Section 1 Katětov order definition (lines 208–212): `IsKatetovLE` and preorder /
  $\mathcal{I}$-space transfer properties (`IsIdealSpace.of_isKatetovLE`).
- Proposition 2.1 condition (1) (lines 324–332): uniqueness of
  limits of convergent sequences (`HasUniqueSeqLimits`).
- Proposition 2.6 prerequisites (lines 579–593): $P^+$-ideals (`IsPPlusIdeal`) and
  Mazur's theorem that every $F_\sigma$ ideal is a $P^+$-ideal
  (`IsFSigmaIdeal.isPPlusIdeal`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2308_14396

/-! ### 1. Cantor-space representation of subsets of `ℕ` -/

/-- Subset of `ℕ` encoded by a binary sequence `x : ℕ → Bool`, consisting of all indices `n` where
`x n = true`. -/
def ofBoolSeq (x : ℕ → Bool) : Set ℕ :=
  {n : ℕ | x n = true}

/-- Definitional formula for `Set.ofBoolSeq`. -/
theorem ofBoolSeq_def (x : ℕ → Bool) : ofBoolSeq x = {n : ℕ | x n = true} := by rfl

/-- A natural number `n` belongs to `Set.ofBoolSeq x` if and only if `x n = true`. -/
@[simp, grind =]
theorem mem_ofBoolSeq_iff {x : ℕ → Bool} {n : ℕ} : n ∈ ofBoolSeq x ↔ x n = true := by rfl

/-- Characteristic binary sequence `ℕ → Bool` of a subset `A : Set ℕ`. -/
noncomputable def toBoolSeq (A : Set ℕ) : ℕ → Bool := by
  classical exact fun n ↦ decide (n ∈ A)

/-- Definitional formula for `toBoolSeq`. -/
theorem toBoolSeq_def (A : Set ℕ) :
    toBoolSeq A = fun n ↦ @decide (n ∈ A) (Classical.propDecidable (n ∈ A)) := by rfl

/-- `toBoolSeq A n = true` holds if and only if `n ∈ A`. -/
@[simp, grind =]
theorem toBoolSeq_eq_true_iff {A : Set ℕ} {n : ℕ} : toBoolSeq A n = true ↔ n ∈ A := by
  rw [toBoolSeq_def]
  exact @decide_eq_true_iff (n ∈ A) (Classical.propDecidable (n ∈ A))

/-- `toBoolSeq A n = false` holds if and only if `n ∉ A`. -/
@[simp, grind =]
theorem toBoolSeq_eq_false_iff {A : Set ℕ} {n : ℕ} : toBoolSeq A n = false ↔ n ∉ A := by
  rw [toBoolSeq_def]
  exact @decide_eq_false_iff_not (n ∈ A) (Classical.propDecidable (n ∈ A))

/-- `ofBoolSeq` is a left inverse to `toBoolSeq`. -/
@[simp]
theorem ofBoolSeq_toBoolSeq (A : Set ℕ) : ofBoolSeq (toBoolSeq A) = A := by
  ext n
  simp

/-- `toBoolSeq` is a left inverse to `ofBoolSeq`. -/
@[simp]
theorem toBoolSeq_ofBoolSeq (x : ℕ → Bool) : toBoolSeq (ofBoolSeq x) = x := by
  ext n
  cases h : x n <;> simp [h]

/-! ### 2. Free ideals, Katětov order, $P^+$-ideals, and $F_\sigma$ ideals -/

section FreeIdeals

variable {α : Type*}

/-- An ideal `I : Order.Ideal (Set α)` on the power set of `α` is *free* (an admissible ideal on
`α`) if it is proper (`Set.univ ∉ I`) and contains every singleton subset `{x}`. -/
class IsFreeIdeal (I : Order.Ideal (Set α)) : Prop extends I.IsProper where
  /-- Every singleton subset belongs to the ideal. -/
  singleton_mem : ∀ x : α, {x} ∈ I

/-- Every singleton subset `{x}` belongs to a free ideal `I` on `α`. -/
@[simp]
theorem singleton_mem {I : Order.Ideal (Set α)} [IsFreeIdeal I] (x : α) :
    ({x} : Set α) ∈ I :=
  IsFreeIdeal.singleton_mem x

/-- Every finite subset of `α` belongs to a free ideal `I` on `α`. -/
theorem finite_mem {I : Order.Ideal (Set α)} [IsFreeIdeal I] {s : Set α} (hs : s.Finite) :
    s ∈ I := by
  refine Set.Finite.induction_on s hs I.bot_mem fun {a t} _ _ ht ↦ ?_
  rw [← Set.singleton_union]
  exact I.sup_mem (singleton_mem a) ht

/-- Every subset of `α` outside a free ideal `I` is infinite. -/
theorem infinite_of_notMem {I : Order.Ideal (Set α)} [IsFreeIdeal I] {s : Set α} (hs : s ∉ I) :
    s.Infinite :=
  fun hfin ↦ hs (finite_mem hfin)

/-- The full set `Set.univ` does not belong to any proper ideal on `Set α`. -/
@[simp]
theorem univ_notMem {I : Order.Ideal (Set α)} [I.IsProper] : (Set.univ : Set α) ∉ I :=
  Order.Ideal.IsProper.top_notMem ‹_›

/-- An ideal `I : Order.Ideal (Set α)` is free if and only if `Set.univ ∉ I` and `I` contains
every finite subset of `α`. -/
theorem isFreeIdeal_iff {I : Order.Ideal (Set α)} :
    IsFreeIdeal I ↔ (Set.univ : Set α) ∉ I ∧ ∀ s : Set α, s.Finite → s ∈ I := by
  constructor
  · intro h
    exact ⟨univ_notMem, fun _ hs ↦ finite_mem hs⟩
  · rintro ⟨huniv, hfin⟩
    exact { toIsProper := Order.Ideal.isProper_of_notMem huniv,
            singleton_mem := fun x ↦ hfin {x} (Set.finite_singleton x) }

end FreeIdeals

section KatetovAndPPlus

/-- The *Katětov preorder* on power-set ideals: `IsKatetovLE I J` ($\mathcal{I} \le_K \mathcal{J}$)
holds if there exists a map `f : β → α` such that `f ⁻¹' A ∈ J` for every `A ∈ I`. -/
def IsKatetovLE {α β : Type*} (I : Order.Ideal (Set α)) (J : Order.Ideal (Set β)) : Prop :=
  ∃ f : β → α, ∀ A ∈ I, f ⁻¹' A ∈ J

/-- Definitional formula for `IsKatetovLE`. -/
theorem isKatetovLE_def {α β : Type*} (I : Order.Ideal (Set α)) (J : Order.Ideal (Set β)) :
    IsKatetovLE I J = (∃ f : β → α, ∀ A ∈ I, f ⁻¹' A ∈ J) := by rfl

/-- Characterization of `IsKatetovLE`. -/
@[simp, grind =]
theorem isKatetovLE_iff {α β : Type*} {I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)} :
    IsKatetovLE I J ↔ ∃ f : β → α, ∀ A ∈ I, f ⁻¹' A ∈ J := by rfl

/-- Reflexivity of the Katětov preorder `IsKatetovLE`. -/
theorem IsKatetovLE.refl {α : Type*} (I : Order.Ideal (Set α)) : IsKatetovLE I I :=
  ⟨id, fun _ hA ↦ hA⟩

/-- Transitivity of the Katětov preorder `IsKatetovLE`. -/
theorem IsKatetovLE.trans {α β γ : Type*} {I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)}
    {K : Order.Ideal (Set γ)} (hIJ : IsKatetovLE I J) (hJK : IsKatetovLE J K) :
    IsKatetovLE I K := by
  rcases hIJ with ⟨f, hf⟩
  rcases hJK with ⟨g, hg⟩
  exact ⟨f ∘ g, fun A hA ↦ hg (f ⁻¹' A) (hf A hA)⟩

/-- Set-inclusion inequality `I ≤ J` between ideals on `Set α` implies `IsKatetovLE I J` via the
identity map. -/
theorem isKatetovLE_of_le {α : Type*} {I J : Order.Ideal (Set α)} (h : I ≤ J) :
    IsKatetovLE I J :=
  ⟨id, fun _ hA ↦ h hA⟩

/-- An ideal `I : Order.Ideal (Set α)` is a *$P^+$-ideal* if every decreasing (`Antitone`) sequence
`A : ℕ → Set α` of `I`-positive sets (`∀ n, A n ∉ I`) admits an `I`-positive pseudo-intersection
`B ∉ I` satisfying `(B \ A n).Finite` for every `n : ℕ`. -/
def IsPPlusIdeal {α : Type*} (I : Order.Ideal (Set α)) : Prop :=
  ∀ A : ℕ → Set α, Antitone A → (∀ n, A n ∉ I) → ∃ B ∉ I, ∀ n, (B \ A n).Finite

/-- Definitional formula for `IsPPlusIdeal`. -/
theorem isPPlusIdeal_def {α : Type*} (I : Order.Ideal (Set α)) :
    IsPPlusIdeal I =
      (∀ A : ℕ → Set α, Antitone A → (∀ n, A n ∉ I) → ∃ B ∉ I, ∀ n, (B \ A n).Finite) := by rfl

/-- Characterization of `IsPPlusIdeal`. -/
@[simp, grind =]
theorem isPPlusIdeal_iff {α : Type*} {I : Order.Ideal (Set α)} :
    IsPPlusIdeal I ↔
      ∀ A : ℕ → Set α, Antitone A → (∀ n, A n ∉ I) → ∃ B ∉ I, ∀ n, (B \ A n).Finite := by rfl

end KatetovAndPPlus

section FSigmaIdeals

/-- An ideal `I : Order.Ideal (Set ℕ)` is *$F_\sigma$* if its preimage under `ofBoolSeq` in the
Cantor space `ℕ → Bool` is a countable union of closed subsets. -/
def IsFSigmaIdeal (I : Order.Ideal (Set ℕ)) : Prop :=
  ∃ C : ℕ → Set (ℕ → Bool),
    (∀ k, IsClosed (C k)) ∧ {x : ℕ → Bool | ofBoolSeq x ∈ I} = ⋃ k, C k

/-- Definitional formula for `IsFSigmaIdeal`. -/
theorem isFSigmaIdeal_def (I : Order.Ideal (Set ℕ)) :
    IsFSigmaIdeal I =
      (∃ C : ℕ → Set (ℕ → Bool),
        (∀ k, IsClosed (C k)) ∧ {x : ℕ → Bool | ofBoolSeq x ∈ I} = ⋃ k, C k) := by rfl

/-- Characterization of `IsFSigmaIdeal`. -/
@[simp, grind =]
theorem isFSigmaIdeal_iff {I : Order.Ideal (Set ℕ)} :
    IsFSigmaIdeal I ↔
      ∃ C : ℕ → Set (ℕ → Bool),
        (∀ k, IsClosed (C k)) ∧ {x : ℕ → Bool | ofBoolSeq x ∈ I} = ⋃ k, C k := by rfl

private lemma isClosed_downwardClosure_cantor {C : Set (ℕ → Bool)} (hC : IsClosed C) :
    IsClosed {y : ℕ → Bool | ∃ x ∈ C, ofBoolSeq y ⊆ ofBoolSeq x} := by
  let S : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    (Prod.fst ⁻¹' C) ∩ ⋂ n : ℕ, {p | p.2 n = true → p.1 n = true}
  have hS_closed : IsClosed S := by
    refine (hC.preimage continuous_fst).inter (isClosed_iInter fun n ↦ ?_)
    have hcont : Continuous (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (p.2 n, p.1 n)) :=
      ((continuous_apply n).comp continuous_snd).prodMk ((continuous_apply n).comp continuous_fst)
    exact (isClosed_discrete {q : Bool × Bool | q.1 = true → q.2 = true}).preimage hcont
  have hEq : {y : ℕ → Bool | ∃ x ∈ C, ofBoolSeq y ⊆ ofBoolSeq x} = Prod.snd '' S := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, S, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_iInter, Set.subset_def, mem_ofBoolSeq_iff]
    constructor
    · rintro ⟨x, hx, hsub⟩
      exact ⟨x, y, ⟨hx, hsub⟩, rfl⟩
    · rintro ⟨x, y', ⟨hx, hsub⟩, rfl⟩
      exact ⟨x, hx, hsub⟩
  rw [hEq]
  exact (hS_closed.isCompact.image continuous_snd).isClosed

/-- Every $F_\sigma$ ideal `I` on `ℕ` admits an increasing sequence `D : ℕ → Set (ℕ → Bool)` of
closed, downward-closed subsets of the Cantor space whose union equals
`{x : ℕ → Bool | ofBoolSeq x ∈ I}`. -/
theorem IsFSigmaIdeal.exists_closed_downward_cover {I : Order.Ideal (Set ℕ)}
    (hI : IsFSigmaIdeal I) :
    ∃ D : ℕ → Set (ℕ → Bool),
      (∀ k, IsClosed (D k)) ∧ Monotone D ∧
        (∀ k x y, x ∈ D k → ofBoolSeq y ⊆ ofBoolSeq x → y ∈ D k) ∧
        {x : ℕ → Bool | ofBoolSeq x ∈ I} = ⋃ k, D k := by
  rcases hI with ⟨C, hC_closed, hC_union⟩
  let C' : ℕ → Set (ℕ → Bool) := fun j ↦
    {y : ℕ → Bool | ∃ x ∈ C j, ofBoolSeq y ⊆ ofBoolSeq x}
  let D : ℕ → Set (ℕ → Bool) := fun k ↦ ⋃ j ≤ k, C' j
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (Set.finite_le_nat k).isClosed_biUnion fun j _ ↦
      isClosed_downwardClosure_cantor (hC_closed j)
  · intro k₁ k₂ hk y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨j, hj, hyj⟩
    exact Set.mem_iUnion₂.mpr ⟨j, hj.trans hk, hyj⟩
  · intro k x y hx hyx
    rcases Set.mem_iUnion₂.mp hx with ⟨j, hj, z, hz, hxz⟩
    exact Set.mem_iUnion₂.mpr ⟨j, hj, z, hz, hyx.trans hxz⟩
  · ext y
    constructor
    · intro hy
      have hyU : y ∈ ⋃ k, C k := hC_union ▸ hy
      rcases Set.mem_iUnion.mp hyU with ⟨k, hyk⟩
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨k, le_rfl, y, hyk, Set.Subset.rfl⟩⟩
    · intro hy
      rcases Set.mem_iUnion.mp hy with ⟨k, hyk⟩
      rcases Set.mem_iUnion₂.mp hyk with ⟨j, _, x, hxj, hyx⟩
      have hxI : ofBoolSeq x ∈ I := by
        have hxU : x ∈ ⋃ m, C m := Set.mem_iUnion.mpr ⟨j, hxj⟩
        rwa [← hC_union] at hxU
      exact I.lower hyx hxI

private lemma tendsto_toBoolSeq_inter_Iio (S : Set ℕ) :
    Filter.Tendsto (fun m ↦ toBoolSeq (S ∩ Set.Iio m)) Filter.atTop (nhds (toBoolSeq S)) := by
  rw [tendsto_pi_nhds]
  intro i
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨i + 1, fun m hm ↦ ?_⟩
  have hi : i ∈ Set.Iio m := Nat.lt_of_succ_le hm
  by_cases hS : i ∈ S
  · rw [toBoolSeq_eq_true_iff.mpr hS,
      (toBoolSeq_eq_true_iff (A := S ∩ Set.Iio m)).mpr ⟨hS, hi⟩]
  · rw [toBoolSeq_eq_false_iff.mpr hS,
      (toBoolSeq_eq_false_iff (A := S ∩ Set.Iio m)).mpr (fun h ↦ hS h.1)]

/-- **Mazur's theorem**: every $F_\sigma$ ideal on `ℕ` is a $P^+$-ideal. -/
theorem IsFSigmaIdeal.isPPlusIdeal {I : Order.Ideal (Set ℕ)} (hI : IsFSigmaIdeal I) :
    IsPPlusIdeal I := by
  obtain ⟨D, hD_closed, -, hD_down, hD_union⟩ := hI.exists_closed_downward_cover
  intro A hA_anti hA_notMem
  have htrunc : ∀ n : ℕ, ∃ m : ℕ, toBoolSeq (A n ∩ Set.Iio m) ∉ D n := by
    intro n
    have hAn_not_D : toBoolSeq (A n) ∈ (D n)ᶜ := by
      intro hmem
      have hU : toBoolSeq (A n) ∈ ⋃ k, D k := Set.mem_iUnion.mpr ⟨n, hmem⟩
      rw [← hD_union, Set.mem_ofPred_eq, ofBoolSeq_toBoolSeq] at hU
      exact hA_notMem n hU
    have hopen : (D n)ᶜ ∈ nhds (toBoolSeq (A n)) :=
      (hD_closed n).isOpen_compl.mem_nhds hAn_not_D
    exact ((tendsto_toBoolSeq_inter_Iio (A n)).eventually hopen).exists
  choose m hm using htrunc
  let B : Set ℕ := ⋃ n, (A n ∩ Set.Iio (m n))
  refine ⟨B, ?_, ?_⟩
  · intro hBI
    have hBU : toBoolSeq B ∈ ⋃ k, D k := by
      rw [← hD_union, Set.mem_ofPred_eq, ofBoolSeq_toBoolSeq]
      exact hBI
    rcases Set.mem_iUnion.mp hBU with ⟨k, hBk⟩
    have hsub :
        ofBoolSeq (toBoolSeq (A k ∩ Set.Iio (m k))) ⊆ ofBoolSeq (toBoolSeq B) := by
      rw [ofBoolSeq_toBoolSeq, ofBoolSeq_toBoolSeq]
      exact Set.subset_iUnion (fun n ↦ A n ∩ Set.Iio (m n)) k
    exact hm k (hD_down k (toBoolSeq B) (toBoolSeq (A k ∩ Set.Iio (m k))) hBk hsub)
  · intro n
    have hfin : (⋃ i < n, Set.Iio (m i)).Finite :=
      (Set.finite_lt_nat n).biUnion fun i _ ↦ Set.finite_lt_nat (m i)
    refine hfin.subset fun x ⟨hxB, hxAn⟩ ↦ ?_
    rcases Set.mem_iUnion.mp hxB with ⟨j, hxjA, hxjM⟩
    have hjn : j < n := by
      by_contra hge
      exact hxAn (hA_anti (Nat.le_of_not_lt hge) hxjA)
    exact Set.mem_iUnion₂.mpr ⟨j, hjn, hxjM⟩

end FSigmaIdeals

/-! ### 3. Concrete $F_\sigma$ free ideals: `summableIdeal` and `vanDerWaerdenIdeal` -/

section ConcreteIdeals

private lemma summable_one_div_succ_iff_exists_bound (A : Set ℕ) :
    Summable (fun n : A ↦ (1 : ℝ) / ((n.1 : ℝ) + 1)) ↔
      ∃ M : ℕ, ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ A → ∑ n ∈ F, (1 : ℝ) / ((n : ℝ) + 1) ≤ M := by
  let g : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by positivity
  constructor
  · intro hA
    obtain ⟨M, hM⟩ := exists_nat_ge (∑' x : A, g x.1)
    refine ⟨M, fun F hFA ↦ ?_⟩
    classical
    let e : {x // x ∈ F} → A := fun x ↦ ⟨x.1, hFA x.2⟩
    have he_inj : Function.Injective e := fun x y hxy ↦
      Subtype.ext (congrArg (Subtype.val : A → ℕ) hxy)
    have hsum_eq : ∑ n ∈ F, g n = ∑ y ∈ F.attach.image e, g y.1 := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ he_inj h, ← Finset.sum_attach F]
    rw [hsum_eq]
    exact (hA.sum_le_tsum (F.attach.image e) fun x _ ↦ hg_nonneg x.1).trans hM
  · rintro ⟨M, hM⟩
    refine summable_of_sum_le (c := (M : ℝ)) (fun x : A ↦ hg_nonneg x.1) fun u ↦ ?_
    let F : Finset ℕ := u.image Subtype.val
    have hFA : (↑F : Set ℕ) ⊆ A := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨x, _, rfl⟩
      exact x.2
    have hsum_eq : ∑ x ∈ u, g x.1 = ∑ n ∈ F, g n :=
      (Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h).symm
    rw [hsum_eq]
    exact hM F hFA

/-- The *summable ideal* $\mathcal{I}_{1/n}$ on `ℕ`, consisting of all subsets `A : Set ℕ` for
which the series $\sum_{n \in A} \frac{1}{n + 1}$ is summable in `ℝ`. -/
noncomputable def summableIdeal : Order.Ideal (Set ℕ) where
  carrier := {A : Set ℕ | Summable (fun n : A ↦ (1 : ℝ) / ((n.1 : ℝ) + 1))}
  lower' := by
    intro A B hAB hB
    rw [Set.mem_ofPred_eq, summable_one_div_succ_iff_exists_bound] at hB ⊢
    rcases hB with ⟨M, hM⟩
    exact ⟨M, fun F hFA ↦ hM F (hFA.trans hAB)⟩
  nonempty' := by
    refine ⟨∅, ?_⟩
    rw [Set.mem_ofPred_eq, summable_one_div_succ_iff_exists_bound]
    refine ⟨0, fun F hF ↦ ?_⟩
    have hF_emp : F = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hF)
    simp [hF_emp]
  directed' := by
    intro A hA B hB
    refine ⟨A ∪ B, ?_, Set.subset_union_left, Set.subset_union_right⟩
    rw [Set.mem_ofPred_eq, summable_one_div_succ_iff_exists_bound] at hA hB ⊢
    rcases hA with ⟨M₁, hM₁⟩
    rcases hB with ⟨M₂, hM₂⟩
    refine ⟨M₁ + M₂, fun F hFAB ↦ ?_⟩
    classical
    let FA := F.filter (· ∈ A)
    let FB := F.filter (· ∈ B)
    have hcov : F = FA ∪ FB := by
      ext n
      simp only [Finset.mem_union, Finset.mem_filter, FA, FB]
      exact ⟨fun hn ↦ (hFAB hn).elim (fun h ↦ Or.inl ⟨hn, h⟩) (fun h ↦ Or.inr ⟨hn, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hFA_sub : (↑FA : Set ℕ) ⊆ A := fun _ hx ↦ (Finset.mem_filter.mp hx).2
    have hFB_sub : (↑FB : Set ℕ) ⊆ B := fun _ hx ↦ (Finset.mem_filter.mp hx).2
    have hunion :=
      Finset.sum_union_inter (s₁ := FA) (s₂ := FB) (f := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
    have hinter_nonneg : 0 ≤ ∑ n ∈ FA ∩ FB, (1 : ℝ) / ((n : ℝ) + 1) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hA_le := hM₁ FA hFA_sub
    have hB_le := hM₂ FB hFB_sub
    rw [hcov]
    push_cast
    linarith

/-- Definitional carrier formula for `Order.Ideal.summableIdeal`. -/
theorem summableIdeal_def :
    (summableIdeal : Set (Set ℕ)) =
      {A : Set ℕ | Summable (fun n : A ↦ (1 : ℝ) / ((n.1 : ℝ) + 1))} := by rfl

/-- Membership characterization for `Order.Ideal.summableIdeal`. -/
@[simp, grind =]
theorem mem_summableIdeal_iff {A : Set ℕ} :
    A ∈ summableIdeal ↔ Summable (fun n : A ↦ (1 : ℝ) / ((n.1 : ℝ) + 1)) := by rfl

/-- Finite-sum upper-bound characterization of membership in `Order.Ideal.summableIdeal`. -/
theorem mem_summableIdeal_iff_exists_bound {A : Set ℕ} :
    A ∈ summableIdeal ↔
      ∃ M : ℕ, ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ A → ∑ n ∈ F, (1 : ℝ) / ((n : ℝ) + 1) ≤ M :=
  summable_one_div_succ_iff_exists_bound A

/-- The summable ideal $\mathcal{I}_{1/n}$ is a free ideal on `ℕ`. -/
instance instIsFreeIdealSummableIdeal : IsFreeIdeal summableIdeal where
  toIsProper := by
    refine Order.Ideal.isProper_of_notMem (p := Set.univ) fun huniv ↦ ?_
    rcases mem_summableIdeal_iff_exists_bound.mp huniv with ⟨M, hM⟩
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop
      ((M : ℝ) + 1)).exists
    have hle : ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ M :=
      hM (Finset.range n) (Set.subset_univ _)
    linarith
  singleton_mem x := by
    rw [mem_summableIdeal_iff_exists_bound]
    refine ⟨1, fun F hF ↦ ?_⟩
    have hsub : F ⊆ {x} := fun y hy ↦
      Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp (hF hy))
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · simp
    · simp only [Finset.sum_singleton, Nat.cast_one]
      have hx_nonneg : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
      exact div_le_one_of_le₀ (by linarith) (by positivity)

/-- The summable ideal $\mathcal{I}_{1/n}$ is an $F_\sigma$ ideal on `ℕ`. -/
theorem isFSigmaIdeal_summableIdeal : IsFSigmaIdeal summableIdeal := by
  let C : ℕ → Set (ℕ → Bool) := fun M ↦
    ⋂ F : Finset ℕ,
      {x : ℕ → Bool | (↑F : Set ℕ) ⊆ ofBoolSeq x → ∑ n ∈ F, (1 : ℝ) / ((n : ℝ) + 1) ≤ M}
  refine ⟨C, ?_, ?_⟩
  · intro M
    refine isClosed_iInter fun F ↦ ?_
    by_cases hsum : ∑ n ∈ F, (1 : ℝ) / ((n : ℝ) + 1) ≤ M
    · have hEq :
          {x : ℕ → Bool |
              (↑F : Set ℕ) ⊆ ofBoolSeq x → ∑ n ∈ F, (1 : ℝ) / ((n : ℝ) + 1) ≤ M} =
            Set.univ :=
        Set.eq_univ_of_forall fun _ _ ↦ hsum
      rw [hEq]
      exact isClosed_univ
    · have hEq :
          {x : ℕ → Bool |
              (↑F : Set ℕ) ⊆ ofBoolSeq x → ∑ n ∈ F, (1 : ℝ) / ((n : ℝ) + 1) ≤ M} =
            ⋃ n ∈ F, {x : ℕ → Bool | x n = false} := by
        ext x
        simp only [Set.mem_ofPred_eq, hsum, imp_false, Set.subset_def, Finset.mem_coe,
          mem_ofBoolSeq_iff, not_forall, Bool.not_eq_true, Set.mem_iUnion, exists_prop]
      rw [hEq]
      exact F.finite_toSet.isClosed_biUnion fun n _ ↦
        isClosed_eq (continuous_apply n) continuous_const
  · ext x
    simp only [Set.mem_ofPred_eq, mem_summableIdeal_iff_exists_bound, C, Set.mem_iUnion,
      Set.mem_iInter]

/-- The *van der Waerden ideal* $\mathcal{W}$ on `ℕ`, consisting of all subsets `A : Set ℕ` that do
not contain arbitrarily long positive-step arithmetic progressions (`¬ A.IsAPSet`). -/
noncomputable def vanDerWaerdenIdeal : Order.Ideal (Set ℕ) where
  carrier := {A : Set ℕ | ¬ A.IsAPSet}
  lower' := fun _ _ hAB hB hA ↦ hB (hA.mono hAB)
  nonempty' := by
    refine ⟨∅, fun hemp ↦ ?_⟩
    rcases hemp 1 with ⟨a, _, _, hap⟩
    exact hap 0 Nat.zero_lt_one
  directed' := by
    intro A hA B hB
    refine ⟨A ∪ B, fun hAB ↦ ?_, Set.subset_union_left, Set.subset_union_right⟩
    classical
    let c : ℕ → Fin 2 := fun n ↦ if n ∈ A then 0 else 1
    obtain ⟨i, hi⟩ := isPartitionRegular_isAPSet (A ∪ B) hAB 2 c
    fin_cases i
    · refine hA (Set.IsAPSet.mono hi fun n ⟨_, hc⟩ ↦ ?_)
      by_contra hnA
      simp [c, hnA] at hc
    · refine hB (Set.IsAPSet.mono hi fun n ⟨hnAB, hc⟩ ↦ ?_)
      rcases hnAB with hnA | hnB
      · simp [c, hnA] at hc
      · exact hnB

/-- Definitional carrier formula for `Order.Ideal.vanDerWaerdenIdeal`. -/
theorem vanDerWaerdenIdeal_def :
    (vanDerWaerdenIdeal : Set (Set ℕ)) = {A : Set ℕ | ¬ A.IsAPSet} := by rfl

/-- Membership characterization for `Order.Ideal.vanDerWaerdenIdeal`. -/
@[simp, grind =]
theorem mem_vanDerWaerdenIdeal_iff {A : Set ℕ} :
    A ∈ vanDerWaerdenIdeal ↔ ¬ A.IsAPSet := by rfl

/-- The van der Waerden ideal $\mathcal{W}$ is a free ideal on `ℕ`. -/
instance instIsFreeIdealVanDerWaerdenIdeal : IsFreeIdeal vanDerWaerdenIdeal where
  toIsProper := by
    refine Order.Ideal.isProper_of_notMem (p := Set.univ) ?_
    rw [mem_vanDerWaerdenIdeal_iff, not_not]
    obtain ⟨i, hi⟩ := vanDerWaerden_infinitary (fun _ : ℕ ↦ (0 : Fin 1))
    exact hi.mono (Set.subset_univ _)
  singleton_mem x := by
    rw [mem_vanDerWaerdenIdeal_iff]
    intro hx
    rcases hx 2 with ⟨a, d, hd, hap⟩
    have h0 : a = x := by simpa using hap 0 (by omega)
    have h1 : a + d = x := by simpa using hap 1 (by omega)
    omega

/-- The van der Waerden ideal $\mathcal{W}$ is an $F_\sigma$ ideal on `ℕ`. -/
theorem isFSigmaIdeal_vanDerWaerdenIdeal : IsFSigmaIdeal vanDerWaerdenIdeal := by
  let C : ℕ → Set (ℕ → Bool) := fun l ↦
    {x : ℕ → Bool | ¬ (ofBoolSeq x).ContainsArithProgOfLength l}
  refine ⟨C, ?_, ?_⟩
  · intro l
    have hEq :
        C l = ⋂ (a : ℕ) (d : ℕ) (_ : 0 < d),
          ⋃ i ∈ Finset.range l, {x : ℕ → Bool | x (a + i * d) = false} := by
      ext x
      simp only [C, Set.mem_ofPred_eq, Set.containsArithProgOfLength_iff, not_exists, not_and,
        not_forall, mem_ofBoolSeq_iff, Bool.not_eq_true, Set.mem_iInter, Set.mem_iUnion,
        Finset.mem_range, exists_prop]
    rw [hEq]
    refine isClosed_iInter fun a ↦ isClosed_iInter fun d ↦ isClosed_iInter fun _ ↦ ?_
    exact (Finset.range l).finite_toSet.isClosed_biUnion fun i _ ↦
      isClosed_eq (continuous_apply (a + i * d)) continuous_const
  · ext x
    simp only [Set.mem_ofPred_eq, mem_vanDerWaerdenIdeal_iff, Set.isAPSet_iff, not_forall, C,
      Set.mem_iUnion]

end ConcreteIdeals

/-! ### 4. $\mathcal{I}$-spaces, van der Waerden spaces, and unique sequential limits -/

section IdealSpaces

/-- Neighborhood characterization of subsequence convergence along
`Filter.atTop ⊓ Filter.principal A`: `x` converges to `p` along `A` if and only if for every
neighborhood `U ∈ nhds p`, only finitely many indices `n ∈ A` satisfy `x n ∉ U`. -/
theorem tendsto_atTop_inf_principal_iff_finite {X : Type*} [TopologicalSpace X] {x : ℕ → X}
    {A : Set ℕ} {p : X} :
    Filter.Tendsto x (Filter.atTop ⊓ Filter.principal A) (nhds p) ↔
      ∀ U ∈ nhds p, {n ∈ A | x n ∉ U}.Finite := by
  rw [Filter.tendsto_def]
  constructor
  · intro h U hU
    have hmem := Filter.mem_inf_principal.mp (h U hU)
    rcases Filter.eventually_atTop.mp hmem with ⟨N, hN⟩
    refine (Set.finite_lt_nat N).subset fun n ⟨hnA, hxn⟩ ↦ ?_
    by_contra hge
    exact hxn (hN n (Nat.le_of_not_lt hge) hnA)
  · intro h U hU
    rw [Filter.mem_inf_principal]
    have hfin := h U hU
    refine Filter.eventually_atTop.mpr ⟨hfin.toFinset.sup id + 1, fun n hn hnA ↦ ?_⟩
    by_contra hxn
    have hn_mem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hnA, hxn⟩
    have hle : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hn_mem
    omega

/-- Open-neighborhood characterization of subsequence convergence along
`Filter.atTop ⊓ Filter.principal A`: `x` converges to `p` along `A` if and only if for every open
set `U` with `p ∈ U`, only finitely many indices `n ∈ A` satisfy `x n ∉ U`. -/
theorem tendsto_atTop_inf_principal_iff_isOpen_finite {X : Type*} [TopologicalSpace X] {x : ℕ → X}
    {A : Set ℕ} {p : X} :
    Filter.Tendsto x (Filter.atTop ⊓ Filter.principal A) (nhds p) ↔
      ∀ U : Set X, IsOpen U → p ∈ U → {n ∈ A | x n ∉ U}.Finite := by
  rw [tendsto_atTop_inf_principal_iff_finite]
  constructor
  · intro h U hU hpU
    exact h U (hU.mem_nhds hpU)
  · intro h V hV
    rcases mem_nhds_iff.mp hV with ⟨U, hUV, hU_open, hpU⟩
    exact (h U hU_open hpU).subset fun n ⟨hnA, hxnV⟩ ↦ ⟨hnA, fun hxnU ↦ hxnV (hUV hxnU)⟩

/-- A topological space `X` is an *$\mathcal{I}$-space* for an ideal `I : Order.Ideal (Set ℕ)` if
every sequence `x : ℕ → X` admits an `I`-positive index set `A ∉ I` and a limit `p : X` such that
`x` converges to `p` along `Filter.atTop ⊓ Filter.principal A`. -/
def IsIdealSpace (I : Order.Ideal (Set ℕ)) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : ℕ → X, ∃ A ∉ I, ∃ p : X, Filter.Tendsto x (Filter.atTop ⊓ Filter.principal A) (nhds p)

/-- Definitional formula for `TopologicalSpace.IsIdealSpace`. -/
theorem isIdealSpace_def (I : Order.Ideal (Set ℕ)) (X : Type*) [TopologicalSpace X] :
    IsIdealSpace I X =
      (∀ x : ℕ → X, ∃ A ∉ I, ∃ p : X,
        Filter.Tendsto x (Filter.atTop ⊓ Filter.principal A) (nhds p)) := by rfl

/-- Characterization of `TopologicalSpace.IsIdealSpace`. -/
@[simp, grind =]
theorem isIdealSpace_iff {I : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X] :
    IsIdealSpace I X ↔
      ∀ x : ℕ → X, ∃ A ∉ I, ∃ p : X,
        Filter.Tendsto x (Filter.atTop ⊓ Filter.principal A) (nhds p) := by rfl

private lemma isIdealSpace_of_homeomorph {I : Order.Ideal (Set ℕ)} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (hX : IsIdealSpace I X) :
    IsIdealSpace I Y := by
  intro y
  obtain ⟨A, hA, p, hp⟩ := hX (fun n ↦ e.symm (y n))
  refine ⟨A, hA, e p, ?_⟩
  have hcomp := (e.continuous.tendsto p).comp hp
  simpa [Function.comp_def] using hcomp

/-- Homeomorphic topological spaces satisfy `IsIdealSpace I` simultaneously. -/
theorem Homeomorph.isIdealSpace_iff {I : Order.Ideal (Set ℕ)} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsIdealSpace I X ↔ IsIdealSpace I Y :=
  ⟨isIdealSpace_of_homeomorph e, isIdealSpace_of_homeomorph e.symm⟩

/-- Katětov monotonicity of $\mathcal{I}$-spaces: if `IsKatetovLE I J`, then every `J`-space is an
`I`-space. -/
theorem IsIdealSpace.of_isKatetovLE {I J : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X]
    (hIJ : IsKatetovLE I J) (hX : IsIdealSpace J X) : IsIdealSpace I X := by
  rcases hIJ with ⟨f, hf⟩
  intro x
  obtain ⟨A, hAJ, p, hp⟩ := hX (x ∘ f)
  refine ⟨f '' A, fun hBI ↦ hAJ (J.lower (Set.subset_preimage_image f A) (hf _ hBI)), p, ?_⟩
  rw [tendsto_atTop_inf_principal_iff_finite] at hp ⊢
  intro U hU
  refine ((hp U hU).image f).subset ?_
  rintro _ ⟨⟨a, haA, rfl⟩, hfa⟩
  exact ⟨a, ⟨haA, hfa⟩, rfl⟩

/-- Antitonicity of `IsIdealSpace` in the ideal: if `I ≤ J`, then every `J`-space
is an `I`-space. -/
theorem IsIdealSpace.anti_ideal {I J : Order.Ideal (Set ℕ)} {X : Type*} [TopologicalSpace X]
    (hIJ : I ≤ J) (hX : IsIdealSpace J X) : IsIdealSpace I X :=
  hX.of_isKatetovLE (isKatetovLE_of_le hIJ)

/-- A topological space `X` is a *van der Waerden space* if every sequence `x : ℕ → X` converges
along some AP-set `A : Set ℕ` (`A.IsAPSet`). -/
def IsVanDerWaerdenSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : ℕ → X, ∃ A : Set ℕ, A.IsAPSet ∧
    ∃ p : X, Filter.Tendsto x (Filter.atTop ⊓ Filter.principal A) (nhds p)

/-- Definitional formula for `IsVanDerWaerdenSpace`. -/
theorem isVanDerWaerdenSpace_def (X : Type*) [TopologicalSpace X] :
    IsVanDerWaerdenSpace X =
      (∀ x : ℕ → X, ∃ A : Set ℕ, A.IsAPSet ∧
        ∃ p : X, Filter.Tendsto x (Filter.atTop ⊓ Filter.principal A) (nhds p)) := by rfl

/-- Characterization of `IsVanDerWaerdenSpace`. -/
@[simp, grind =]
theorem isVanDerWaerdenSpace_iff {X : Type*} [TopologicalSpace X] :
    IsVanDerWaerdenSpace X ↔
      ∀ x : ℕ → X, ∃ A : Set ℕ, A.IsAPSet ∧
        ∃ p : X, Filter.Tendsto x (Filter.atTop ⊓ Filter.principal A) (nhds p) := by rfl

/-- A topological space is a van der Waerden space if and only if it is a
`vanDerWaerdenIdeal`-space ($\mathcal{W}$-space). -/
theorem isVanDerWaerdenSpace_iff_isIdealSpace (X : Type*) [TopologicalSpace X] :
    IsVanDerWaerdenSpace X ↔ IsIdealSpace vanDerWaerdenIdeal X := by
  simp [IsVanDerWaerdenSpace, IsIdealSpace]

/-- Homeomorphic topological spaces satisfy `IsVanDerWaerdenSpace`
simultaneously. -/
theorem Homeomorph.isVanDerWaerdenSpace_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsVanDerWaerdenSpace X ↔ IsVanDerWaerdenSpace Y := by
  rw [isVanDerWaerdenSpace_iff_isIdealSpace, isVanDerWaerdenSpace_iff_isIdealSpace]
  exact Homeomorph.isIdealSpace_iff e

end IdealSpaces

section UniqueSeqLimits

/-- A topological space `X` has *unique sequential limits* (the $US$ separation property) if every
convergent sequence `x : ℕ → X` has at most one limit in `X`. -/
def HasUniqueSeqLimits (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : ℕ → X) (p q : X),
    Filter.Tendsto x Filter.atTop (nhds p) → Filter.Tendsto x Filter.atTop (nhds q) → p = q

/-- Definitional formula for `TopologicalSpace.HasUniqueSeqLimits`. -/
theorem hasUniqueSeqLimits_def (X : Type*) [TopologicalSpace X] :
    HasUniqueSeqLimits X =
      (∀ (x : ℕ → X) (p q : X),
        Filter.Tendsto x Filter.atTop (nhds p) →
          Filter.Tendsto x Filter.atTop (nhds q) → p = q) := by rfl

/-- Characterization of `TopologicalSpace.HasUniqueSeqLimits`. -/
@[simp, grind =]
theorem hasUniqueSeqLimits_iff {X : Type*} [TopologicalSpace X] :
    HasUniqueSeqLimits X ↔
      ∀ (x : ℕ → X) (p q : X),
        Filter.Tendsto x Filter.atTop (nhds p) →
          Filter.Tendsto x Filter.atTop (nhds q) → p = q := by rfl

private lemma hasUniqueSeqLimits_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (hX : HasUniqueSeqLimits X) :
    HasUniqueSeqLimits Y := by
  intro y p q hp hq
  apply e.symm.injective
  exact hX (fun n ↦ e.symm (y n)) (e.symm p) (e.symm q)
    ((e.symm.continuous.tendsto p).comp hp) ((e.symm.continuous.tendsto q).comp hq)

/-- Homeomorphic topological spaces satisfy `HasUniqueSeqLimits` simultaneously. -/
theorem Homeomorph.hasUniqueSeqLimits_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    HasUniqueSeqLimits X ↔ HasUniqueSeqLimits Y :=
  ⟨hasUniqueSeqLimits_of_homeomorph e, hasUniqueSeqLimits_of_homeomorph e.symm⟩

/-- Every Hausdorff (`T2Space`) topological space has unique sequential limits. -/
theorem HasUniqueSeqLimits.of_t2Space (X : Type*) [TopologicalSpace X] [T2Space X] :
    HasUniqueSeqLimits X :=
  fun _ _ _ hp hq ↦ tendsto_nhds_unique hp hq

end UniqueSeqLimits

section BenchmarkWitnesses

private lemma exists_coord_fiber_notMem {I : Order.Ideal (Set ℕ)} (S : Set ℕ) (hS : S ∉ I)
    (x : ℕ → (ℕ → Bool)) (k : ℕ) :
    ∃ b : Bool, (S ∩ {n : ℕ | x n k = b}) ∉ I := by
  by_contra hall
  push Not at hall
  have hcov : S = (S ∩ {n | x n k = true}) ∪ (S ∩ {n | x n k = false}) := by
    ext n
    cases h : x n k <;> simp [h]
  rw [hcov] at hS
  exact hS (I.sup_mem (hall true) (hall false))

/-- For every proper $P^+$-ideal `I` on `ℕ`, the Cantor space `ℕ → Bool` is an `I`-space. -/
theorem isIdealSpace_cantor_of_isPPlusIdeal {I : Order.Ideal (Set ℕ)} [I.IsProper]
    (hI : IsPPlusIdeal I) : IsIdealSpace I (ℕ → Bool) := by
  intro x
  let seq : ℕ → {S : Set ℕ // S ∉ I} := Nat.rec
    ⟨Set.univ, univ_notMem⟩
    fun k prev ↦
      let b := (exists_coord_fiber_notMem prev.1 prev.2 x k).choose
      ⟨prev.1 ∩ {n | x n k = b}, (exists_coord_fiber_notMem prev.1 prev.2 x k).choose_spec⟩
  let A : ℕ → Set ℕ := fun k ↦ (seq k).1
  let p : ℕ → Bool := fun k ↦ (exists_coord_fiber_notMem (seq k).1 (seq k).2 x k).choose
  have hA_anti : Antitone A := antitone_nat_of_succ_le fun _ ↦ Set.inter_subset_left
  obtain ⟨B, hBI, hB_fin⟩ := hI A hA_anti (fun k ↦ (seq k).2)
  refine ⟨B, hBI, p, ?_⟩
  rw [tendsto_pi_nhds]
  intro k
  rw [tendsto_atTop_inf_principal_iff_finite]
  intro U hU
  have hpk : p k ∈ U := mem_of_mem_nhds hU
  refine (hB_fin (k + 1)).subset fun n ⟨hnB, hxnU⟩ ↦ ⟨hnB, fun hnA ↦ ?_⟩
  have hxk : x n k = p k := hnA.2
  exact hxnU (hxk ▸ hpk)

/-- For every proper $F_\sigma$ ideal `I` on `ℕ`, the Cantor space `ℕ → Bool` is an `I`-space. -/
theorem isIdealSpace_cantor_of_isFSigmaIdeal {I : Order.Ideal (Set ℕ)} [I.IsProper]
    (hI : IsFSigmaIdeal I) : IsIdealSpace I (ℕ → Bool) :=
  isIdealSpace_cantor_of_isPPlusIdeal hI.isPPlusIdeal

/-- The Cantor space `ℕ → Bool` is a van der Waerden space. -/
theorem isVanDerWaerdenSpace_cantor : IsVanDerWaerdenSpace (ℕ → Bool) := by
  rw [isVanDerWaerdenSpace_iff_isIdealSpace]
  exact isIdealSpace_cantor_of_isFSigmaIdeal isFSigmaIdeal_vanDerWaerdenIdeal

/-- Discrete `ℕ` is never an `I`-space for any free ideal `I` on `ℕ`. -/
theorem not_isIdealSpace_nat_of_isFreeIdeal {I : Order.Ideal (Set ℕ)} [IsFreeIdeal I] :
    ¬ IsIdealSpace I ℕ := by
  intro h
  obtain ⟨A, hAI, p, hp⟩ := h id
  have hfin : {n ∈ A | n ∉ ({p} : Set ℕ)}.Finite :=
    (tendsto_atTop_inf_principal_iff_isOpen_finite.mp hp) {p} (isOpen_discrete {p}) rfl
  have hA_fin : A.Finite := by
    refine ((Set.finite_singleton p).union hfin).subset fun n hnA ↦ ?_
    by_cases hnp : n = p
    · exact Or.inl hnp
    · exact Or.inr ⟨hnA, hnp⟩
  exact infinite_of_notMem hAI hA_fin

end BenchmarkWitnesses

end Papers.arxiv_2308_14396
