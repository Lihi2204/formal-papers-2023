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

public import PaperLib.Topology.SelectionPrinciples.MrowkaIsbell
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2308_14396.Ideals
public import Papers.arxiv_2308_14396.SparseSums

import Mathlib.Data.Nat.Nth

/-!
# Hindman Ideal, IP-Convergence, Hindman Spaces, Mrówka Spaces, and Folkman Spaces

This module formalizes the topological and ideal-theoretic core of Hindman spaces from
`paper.tex`: the Hindman ideal $\mathcal{H}$ of non-IP subsets of
$\mathbb{N}$ and countable tail avoidance; IP-tail filters, IP-convergence, Hindman spaces, and
witnesses (under standard Lean axioms) on $\mathbb{N} \to \mathrm{Bool}$ and discrete $\mathbb{N}$;
the equivalence
between unique sequential limits and unique IP-limits; compactness and local compactness of
Mrówka–Isbell $\Psi$-spaces together with the theorem that no Mrówka space
$\Phi(\mathcal{A}) = \mathrm{OnePoint}(\Psi(\mathcal{A}))$ is Hindman; and Katětov $P^+$-ideal
transfer applied to the Folkman ideal $\mathcal{F}$.

## Main declarations

- **Hindman ideal**: `hindmanIdeal`,
  `instIsFreeIdealHindmanIdeal`,
  `Infinite.exists_infinite_finiteSums_disjoint_of_mem_hindmanIdeal`.
- **IP-convergence & Hindman spaces**: `ipFilter`,
  `ipFilter_neBot`, `TendstoIP`, `TendstoIPSeq`,
  `IsHindmanSpace`, `Homeomorph.isHindmanSpace_iff`,
  `isHindmanSpace_cantor`, `not_isHindmanSpace_nat`.
- **Unique IP-limits**: `HasUniqueIPLimits`,
  `Homeomorph.hasUniqueIPLimits_iff`, `hasUniqueSeqLimits_iff_hasUniqueIPLimits`.
- **Mrówka spaces**: `isCompact_psiBasicNbhd`,
  `locallyCompactSpace_psiSpace`, `t2Space_onePoint_psiSpace`,
  `IsMrowkaSpace`, `not_isHindmanSpace_onePoint_psiSpace`,
  `IsMrowkaSpace.not_isHindmanSpace`,
  `isMrowkaSpace_continuumMadFamily`,
  `not_isHindmanSpace_continuumMadFamily`.
- **Katětov transfer & Folkman ideal**:
  `IsHindmanSpace.isIdealSpace_of_isPPlusIdeal`,
  `IsHindmanSpace.isIdealSpace_of_isFSigmaIdeal`, `folkmanIdeal`,
  `instIsFreeIdealFolkmanIdeal`, `isFSigmaIdeal_folkmanIdeal`,
  `folkmanIdeal_le_hindmanIdeal`, `isKatetovLE_folkmanIdeal_hindmanIdeal`,
  `IsHindmanSpace.isIdealSpace_folkmanIdeal`.

## Source correspondence

Corresponds to `paper.tex`: lines 194–205 (`hindmanIdeal`,
`TendstoIP`, `IsHindmanSpace`), Section 1 & Proposition 1.1 (lines 237–310),
Proposition 2.1 (lines 324–348), Lemma 2.4 (lines 393–400),
and Proposition 2.6 plus the Folkman ideal Example 2.7 (lines 579–600).
-/

public section

open scoped Finset OnePoint

namespace Papers.arxiv_2308_14396

/-! ### 1. The Hindman ideal $\mathcal{H}$ -/

/-- The *Hindman ideal* $\mathcal{H}$ on `ℕ`, consisting of all subsets `A : Set ℕ` that are not
IP-sets (`¬ IsIPSet A`). -/
def hindmanIdeal : Order.Ideal (Set ℕ) where
  carrier := {A : Set ℕ | ¬ IsIPSet A}
  lower' _ _ hAB hB hA := hB (hA.mono hAB)
  nonempty' := ⟨∅, not_isIPSet_of_finite Set.finite_empty⟩
  directed' A hA B hB :=
    ⟨A ∪ B, fun hAB ↦ hAB.of_union.elim hA hB, Set.subset_union_left, Set.subset_union_right⟩

/-- Definitional carrier formula for `hindmanIdeal`. -/
theorem hindmanIdeal_def : (hindmanIdeal : Set (Set ℕ)) = {A : Set ℕ | ¬ IsIPSet A} := by rfl

/-- Membership characterization for `hindmanIdeal`. -/
@[simp, grind =]
theorem mem_hindmanIdeal_iff {A : Set ℕ} : A ∈ hindmanIdeal ↔ ¬ IsIPSet A := Iff.rfl

/-- The Hindman ideal $\mathcal{H}$ is a free ideal on `ℕ`. -/
instance instIsFreeIdealHindmanIdeal : IsFreeIdeal hindmanIdeal where
  toIsProper := Order.Ideal.isProper_of_notMem (p := Set.univ) fun huniv ↦
    (mem_hindmanIdeal_iff.mp huniv) isIPSet_univ
  singleton_mem x :=
    mem_hindmanIdeal_iff.mpr (not_isIPSet_of_finite (Set.finite_singleton x))

/-- Countable tail avoidance of Hindman-ideal sets: given an infinite set `D ⊆ ℕ` and a sequence
`A : ℕ → Set ℕ` in `hindmanIdeal`, there exists an infinite `D' ⊆ ℕ` with
`finiteSums D' ⊆ finiteSums D` such that each `A n` is disjoint from some IP-tail of `D'`. -/
theorem Infinite.exists_infinite_finiteSums_disjoint_of_mem_hindmanIdeal {D : Set ℕ}
    (hD : D.Infinite) {A : ℕ → Set ℕ} (hA : ∀ n, A n ∈ hindmanIdeal) :
    ∃ D' : Set ℕ, D'.Infinite ∧ finiteSums D' ⊆ finiteSums D ∧
      ∀ n : ℕ, ∃ k : ℕ, Disjoint (finiteSums (D' \ Set.Iio k)) (A n) :=
  Infinite.exists_infinite_finiteSums_disjoint hD fun n ↦ mem_hindmanIdeal_iff.mp (hA n)

/-! ### 2. IP-filters, IP-convergence, Hindman spaces, and Cantor/ℕ witnesses -/

/-- The *IP-tail filter* on `ℕ` generated by `D : Set ℕ`, defined as the infimum of
`Filter.principal (finiteSums (D \ Set.Iic m))` over all `m : ℕ`. -/
def ipFilter (D : Set ℕ) : Filter ℕ := ⨅ m : ℕ, Filter.principal (finiteSums (D \ Set.Iic m))

/-- Definitional formula for `ipFilter`. -/
theorem ipFilter_def (D : Set ℕ) :
    ipFilter D = ⨅ m : ℕ, Filter.principal (finiteSums (D \ Set.Iic m)) := by rfl

/-- Equivalent `Set.Iio`-indexed presentation of `ipFilter`. -/
theorem ipFilter_eq_iInf_Iio (D : Set ℕ) :
    ipFilter D = ⨅ k : ℕ, Filter.principal (finiteSums (D \ Set.Iio k)) := by
  rw [ipFilter_def]
  refine le_antisymm (le_iInf fun k ↦ ?_)
    (le_iInf fun m ↦ iInf_le_of_le (m + 1) (by rw [finiteSums_sdiff_Iic_eq_Iio]))
  rcases k with _ | m
  · exact iInf_le_of_le 0 (Filter.principal_mono.mpr
      (finiteSums_mono fun x hx ↦ ⟨hx.1, by simp⟩))
  · exact iInf_le_of_le m (by rw [finiteSums_sdiff_Iic_eq_Iio])

/-- A set `s : Set ℕ` belongs to `ipFilter D` iff `finiteSums (D \ Set.Iic m) ⊆ s` for some
threshold `m : ℕ`. -/
@[simp, grind =]
theorem mem_ipFilter_iff {D s : Set ℕ} :
    s ∈ ipFilter D ↔ ∃ m : ℕ, finiteSums (D \ Set.Iic m) ⊆ s := by
  rw [ipFilter_def, Filter.mem_iInf_of_directed]
  · simp only [Filter.mem_principal]
  · refine fun m₁ m₂ ↦ ⟨max m₁ m₂, ?_, ?_⟩
    · exact Filter.principal_mono.mpr (finiteSums_mono fun x hx ↦
        ⟨hx.1, fun hle ↦ hx.2 (Set.mem_Iic.mpr ((Set.mem_Iic.mp hle).trans (le_max_left _ _)))⟩)
    · exact Filter.principal_mono.mpr (finiteSums_mono fun x hx ↦
        ⟨hx.1, fun hle ↦ hx.2 (Set.mem_Iic.mpr ((Set.mem_Iic.mp hle).trans (le_max_right _ _)))⟩)

/-- Whenever `D : Set ℕ` is infinite, `ipFilter D` is a proper (`NeBot`) filter. -/
theorem ipFilter_neBot {D : Set ℕ} (hD : D.Infinite) : (ipFilter D).NeBot := by
  rw [Filter.neBot_iff]
  intro hemp
  have hmem : (∅ : Set ℕ) ∈ ipFilter D := by simp [hemp]
  rcases mem_ipFilter_iff.mp hmem with ⟨m, hm⟩
  obtain ⟨x, hx⟩ := (hD.sdiff (Set.finite_Iic m)).nonempty
  exact hm (mem_finiteSums_of_mem hx)

section IPConvergenceAndHindmanSpaces

/-- IP-convergence of `x : ℕ → X` along `D : Set ℕ` to `p : X`: every neighborhood `U ∈ nhds p`
contains `x n` for all `n ∈ finiteSums (D \ Set.Iic m)` beyond some threshold `m : ℕ`. -/
def TendstoIP {X : Type*} [TopologicalSpace X] (x : ℕ → X) (D : Set ℕ) (p : X) : Prop :=
  ∀ U ∈ nhds p, ∃ m : ℕ, ∀ n ∈ finiteSums (D \ Set.Iic m), x n ∈ U

/-- Definitional formula for `TendstoIP`. -/
theorem tendstoIP_def {X : Type*} [TopologicalSpace X] (x : ℕ → X) (D : Set ℕ) (p : X) :
    TendstoIP x D p = (∀ U ∈ nhds p, ∃ m : ℕ, ∀ n ∈ finiteSums (D \ Set.Iic m), x n ∈ U) := by rfl

/-- Neighborhood characterization of `TendstoIP`. -/
@[simp, grind =]
theorem tendstoIP_iff {X : Type*} [TopologicalSpace X] {x : ℕ → X} {D : Set ℕ} {p : X} :
    TendstoIP x D p ↔ ∀ U ∈ nhds p, ∃ m : ℕ, ∀ n ∈ finiteSums (D \ Set.Iic m), x n ∈ U := Iff.rfl

/-- Characterization of `TendstoIP` using strict initial segments `Set.Iio k`. -/
theorem tendstoIP_iff_Iio {X : Type*} [TopologicalSpace X] {x : ℕ → X} {D : Set ℕ} {p : X} :
    TendstoIP x D p ↔ ∀ U ∈ nhds p, ∃ k : ℕ, ∀ n ∈ finiteSums (D \ Set.Iio k), x n ∈ U := by
  rw [tendstoIP_iff]
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · rcases h U hU with ⟨m, hm⟩
    exact ⟨m + 1, fun n hn ↦ hm n (by rwa [finiteSums_sdiff_Iic_eq_Iio])⟩
  · rcases h U hU with ⟨k, hk⟩
    exact ⟨k, fun n hn ↦ hk n (finiteSums_mono (D₁ := D \ Set.Iic k) (D₂ := D \ Set.Iio k)
      (fun z hz ↦ ⟨hz.1, fun hlt ↦ hz.2 (Nat.le_of_lt hlt)⟩) hn)⟩

/-- Open-neighborhood characterization of `TendstoIP`. -/
theorem tendstoIP_iff_isOpen {X : Type*} [TopologicalSpace X] {x : ℕ → X} {D : Set ℕ} {p : X} :
    TendstoIP x D p ↔
      ∀ U : Set X, IsOpen U → p ∈ U → ∃ m : ℕ, ∀ n ∈ finiteSums (D \ Set.Iic m), x n ∈ U := by
  rw [tendstoIP_iff]
  refine ⟨fun h U hUo hpU ↦ h U (hUo.mem_nhds hpU), fun h V hV ↦ ?_⟩
  rcases mem_nhds_iff.mp hV with ⟨U, hUV, hUo, hpU⟩
  rcases h U hUo hpU with ⟨m, hm⟩
  exact ⟨m, fun n hn ↦ hUV (hm n hn)⟩

/-- Filter characterization of `TendstoIP` via `ipFilter`. -/
theorem tendstoIP_iff_tendsto_ipFilter {X : Type*} [TopologicalSpace X] {x : ℕ → X} {D : Set ℕ}
    {p : X} : TendstoIP x D p ↔ Filter.Tendsto x (ipFilter D) (nhds p) := by
  simp only [tendstoIP_iff, Filter.tendsto_def, mem_ipFilter_iff, Set.subset_def,
    Set.mem_preimage]

/-- IP-convergence of a subtype-indexed IP-sequence `y : finiteSums D → X` to `p : X`. -/
def TendstoIPSeq {X : Type*} [TopologicalSpace X] {D : Set ℕ} (y : finiteSums D → X) (p : X) :
    Prop :=
  ∀ U ∈ nhds p, ∃ m : ℕ, ∀ (n : ℕ) (hn : n ∈ finiteSums (D \ Set.Iic m)),
    y ⟨n, finiteSums_mono Set.sdiff_subset hn⟩ ∈ U

/-- Definitional formula for `TendstoIPSeq`. -/
theorem tendstoIPSeq_def {X : Type*} [TopologicalSpace X] {D : Set ℕ} (y : finiteSums D → X)
    (p : X) : TendstoIPSeq y p =
      (∀ U ∈ nhds p, ∃ m : ℕ, ∀ (n : ℕ) (hn : n ∈ finiteSums (D \ Set.Iic m)),
        y ⟨n, finiteSums_mono Set.sdiff_subset hn⟩ ∈ U) := by rfl

/-- Neighborhood characterization of `TendstoIPSeq`. -/
@[simp, grind =]
theorem tendstoIPSeq_iff {X : Type*} [TopologicalSpace X] {D : Set ℕ} {y : finiteSums D → X}
    {p : X} : TendstoIPSeq y p ↔
      ∀ U ∈ nhds p, ∃ m : ℕ, ∀ (n : ℕ) (hn : n ∈ finiteSums (D \ Set.Iic m)),
        y ⟨n, finiteSums_mono Set.sdiff_subset hn⟩ ∈ U := Iff.rfl

/-- Restricting `x : ℕ → X` to `finiteSums D` IP-converges to `p` iff `TendstoIP x D p`. -/
theorem tendstoIPSeq_restrict_iff {X : Type*} [TopologicalSpace X] {x : ℕ → X} {D : Set ℕ}
    {p : X} : TendstoIPSeq (fun n : finiteSums D ↦ x n.1) p ↔ TendstoIP x D p := Iff.rfl

/-- A topological space `X` is a *Hindman space* if every sequence `x : ℕ → X` admits an infinite
set `D : Set ℕ` and a point `p : X` such that `TendstoIP x D p`. -/
def IsHindmanSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : ℕ → X, ∃ D : Set ℕ, D.Infinite ∧ ∃ p : X, TendstoIP x D p

/-- Definitional formula for `IsHindmanSpace`. -/
theorem isHindmanSpace_def (X : Type*) [TopologicalSpace X] :
    IsHindmanSpace X = (∀ x : ℕ → X, ∃ D : Set ℕ, D.Infinite ∧ ∃ p : X, TendstoIP x D p) := by rfl

/-- Characterization of `IsHindmanSpace`. -/
@[simp, grind =]
theorem isHindmanSpace_iff {X : Type*} [TopologicalSpace X] :
    IsHindmanSpace X ↔ ∀ x : ℕ → X, ∃ D : Set ℕ, D.Infinite ∧ ∃ p : X, TendstoIP x D p := Iff.rfl

private lemma isHindmanSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : IsHindmanSpace X) : IsHindmanSpace Y := by
  intro y
  obtain ⟨D, hD, p, hp⟩ := hX (fun n ↦ e.symm (y n))
  refine ⟨D, hD, e p, ?_⟩
  rw [tendstoIP_iff_tendsto_ipFilter] at hp ⊢
  simpa [Function.comp_def] using (e.continuous.tendsto p).comp hp

/-- Homeomorphic topological spaces satisfy `IsHindmanSpace` simultaneously. -/
theorem Homeomorph.isHindmanSpace_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsHindmanSpace X ↔ IsHindmanSpace Y :=
  ⟨isHindmanSpace_of_homeomorph e, isHindmanSpace_of_homeomorph e.symm⟩

private lemma exists_infinite_finiteSums_coord_const {S : Set ℕ} (hS : S.Infinite)
    (x : ℕ → (ℕ → Bool)) (k : ℕ) :
    ∃ (b : Bool) (E : Set ℕ), E.Infinite ∧ finiteSums E ⊆ finiteSums S ∧
      ∀ n ∈ finiteSums E, x n k = b := by
  have hcov : finiteSums S ⊆ {n : ℕ | x n k = true} ∪ {n : ℕ | x n k = false} := fun n _ ↦ by
    cases hx : x n k <;> [exact Or.inr hx; exact Or.inl hx]
  rcases Infinite.exists_infinite_finiteSums_subset_or hS hcov with ⟨E, hE, hES, htrue | hfalse⟩
  · exact ⟨true, E, hE, hES, fun n hn ↦ htrue hn⟩
  · exact ⟨false, E, hE, hES, fun n hn ↦ hfalse hn⟩

/-- The Cantor space `ℕ → Bool` is a Hindman space. -/
theorem isHindmanSpace_cantor : IsHindmanSpace (ℕ → Bool) := by
  intro x
  obtain ⟨D₀, -, hVS⟩ := Infinite.exists_subset_isVerySparseFS Set.infinite_univ
  let step : ∀ (k : ℕ) (S : {S : Set ℕ // S.Infinite}), {T : Set ℕ // T.Infinite} := fun k S ↦
    let h := exists_infinite_finiteSums_coord_const S.2 x k
    ⟨h.choose_spec.choose, h.choose_spec.choose_spec.1⟩
  let seq : ℕ → {S : Set ℕ // S.Infinite} := Nat.rec ⟨D₀, hVS.infinite⟩ step
  let p : ℕ → Bool := fun k ↦ (exists_infinite_finiteSums_coord_const (seq k).2 x k).choose
  have hAnt : ∀ k, finiteSums (seq (k + 1)).1 ⊆ finiteSums (seq k).1 := fun k ↦
    (exists_infinite_finiteSums_coord_const (seq k).2 x k).choose_spec.choose_spec.2.1
  have hcoord : ∀ k, ∀ n ∈ finiteSums (seq (k + 1)).1, x n k = p k := fun k ↦
    (exists_infinite_finiteSums_coord_const (seq k).2 x k).choose_spec.choose_spec.2.2
  obtain ⟨E, hE, -, htail⟩ := hVS.exists_infinite_finiteSums_sdiff_subset (fun k ↦ (seq k).2) hAnt
  refine ⟨E, hE, p, ?_⟩
  rw [tendstoIP_iff_tendsto_ipFilter, tendsto_pi_nhds]
  intro k U hU
  obtain ⟨m, hm⟩ := htail (k + 1)
  refine mem_ipFilter_iff.mpr ⟨m, fun n hn ↦ ?_⟩
  have hn' : n ∈ finiteSums (E \ Set.Iio m) :=
    finiteSums_mono (D₁ := E \ Set.Iic m) (D₂ := E \ Set.Iio m)
      (fun z hz ↦ ⟨hz.1, fun hlt ↦ hz.2 (Nat.le_of_lt hlt)⟩) hn
  simpa [Set.mem_preimage, hcoord k n (hm hn')] using mem_of_mem_nhds hU

/-- Discrete `ℕ` is not a Hindman space. -/
theorem not_isHindmanSpace_nat : ¬ IsHindmanSpace ℕ := by
  intro h
  obtain ⟨D, hD, p, hp⟩ := h id
  obtain ⟨m, hm⟩ := hp {p} ((isOpen_discrete {p}).mem_nhds rfl)
  obtain ⟨n, hnD, hn_gt⟩ := (hD.sdiff (Set.finite_Iic (max m p))).nonempty
  simp only [Set.mem_Iic, not_le, max_lt_iff] at hn_gt
  exact hn_gt.2.ne' (hm n (mem_finiteSums_of_mem ⟨hnD, by simp [hn_gt.1]⟩))

end IPConvergenceAndHindmanSpaces

/-! ### 3. Dyadic partition of `ℕ \ {0}` and uniqueness of IP-limits -/

section UniqueIPLimits

private def dyadicCell (k : ℕ) : Set ℕ := {m : ℕ | ∃ n : ℕ, n * 2 ^ (k + 1) + 2 ^ k = m}

private lemma pos_of_mem_dyadicCell {k m : ℕ} (hm : m ∈ dyadicCell k) : 0 < m := by
  rcases hm with ⟨n, rfl⟩; have := Nat.two_pow_pos k; omega

private lemma disjoint_dyadicCell {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (dyadicCell k₁) (dyadicCell k₂) := by
  have hlt : ∀ {a b : ℕ}, a < b → Disjoint (dyadicCell a) (dyadicCell b) := by
    intro a b hab; rw [Set.disjoint_left]; rintro m ⟨n₁, rfl⟩ ⟨n₂, heq⟩
    obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
    have hmul : 2 ^ a * (2 * n₁ + 1) = 2 ^ a * (2 * (2 ^ d * (2 * n₂ + 1))) := by
      calc 2 ^ a * (2 * n₁ + 1)
        _ = n₁ * 2 ^ (a + 1) + 2 ^ a := by rw [pow_succ]; ring
        _ = n₂ * 2 ^ (a + (d + 1) + 1) + 2 ^ (a + (d + 1)) := heq.symm
        _ = 2 ^ a * (2 * (2 ^ d * (2 * n₂ + 1))) := by rw [pow_succ, pow_add, pow_succ]; ring
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) hmul; omega
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · exact hlt h
  · exact absurd rfl hne
  · exact (hlt h).symm

private lemma eq_of_mem_dyadicCell {k₁ k₂ m : ℕ} (h₁ : m ∈ dyadicCell k₁)
    (h₂ : m ∈ dyadicCell k₂) : k₁ = k₂ :=
  Classical.byContradiction fun hne ↦ Set.disjoint_left.mp (disjoint_dyadicCell hne) h₁ h₂

private lemma exists_mem_dyadicCell {m : ℕ} (hm : 0 < m) : ∃ k : ℕ, m ∈ dyadicCell k := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · exact ⟨0, m / 2, by simp only [pow_zero]; omega⟩
    · obtain ⟨k, n, hn⟩ := ih (m / 2) (Nat.div_lt_self hm (by decide)) (by omega)
      exact ⟨k + 1, n, by rw [show m = 2 * (m / 2) by omega, ← hn, pow_succ', pow_succ']; ring⟩

private lemma add_mem_dyadicCell_of_dvd {a b k : ℕ} (ha : a ∈ dyadicCell k)
    (hb : 2 ^ (k + 1) ∣ b) : a + b ∈ dyadicCell k := by
  rcases ha with ⟨n, rfl⟩; rcases hb with ⟨q, rfl⟩; exact ⟨n + q, by ring⟩

private lemma dvd_of_mem_dyadicCell_of_lt {b k l : ℕ} (hkl : k < l) (hb : b ∈ dyadicCell l) :
    2 ^ (k + 1) ∣ b := by
  rcases hb with ⟨n, rfl⟩
  exact dvd_add (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) n)
    (Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hkl))

private lemma add_notMem_dyadicCell_self {a b k : ℕ} (ha : a ∈ dyadicCell k)
    (hb : b ∈ dyadicCell k) : a + b ∉ dyadicCell k := by
  rcases ha with ⟨n₁, rfl⟩; rcases hb with ⟨n₂, rfl⟩; rintro ⟨n₃, heq⟩
  have hmul : 2 ^ k * (2 * (n₁ + n₂ + 1)) = 2 ^ k * (2 * n₃ + 1) := by
    calc 2 ^ k * (2 * (n₁ + n₂ + 1))
      _ = (n₁ * 2 ^ (k + 1) + 2 ^ k) + (n₂ * 2 ^ (k + 1) + 2 ^ k) := by rw [pow_succ]; ring
      _ = n₃ * 2 ^ (k + 1) + 2 ^ k := heq.symm
      _ = 2 ^ k * (2 * n₃ + 1) := by rw [pow_succ]; ring
  have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) hmul; omega

private noncomputable def dyadicIdx (m : ℕ) : ℕ :=
  if hm : 0 < m then (exists_mem_dyadicCell hm).choose else 0

private lemma dyadicIdx_eq_of_mem {k m : ℕ} (hm : m ∈ dyadicCell k) : dyadicIdx m = k := by
  have hpos : 0 < m := pos_of_mem_dyadicCell hm
  dsimp only [dyadicIdx]; rw [dite_eq_left hpos]
  exact eq_of_mem_dyadicCell (exists_mem_dyadicCell hpos).choose_spec hm

private lemma mem_dyadicCell_dyadicIdx {m : ℕ} (hm : 0 < m) : m ∈ dyadicCell (dyadicIdx m) := by
  dsimp only [dyadicIdx]; rw [dite_eq_left hm]; exact (exists_mem_dyadicCell hm).choose_spec

private lemma exists_gt_mem_dyadicCell_of_mem_pow_finiteSums {K m : ℕ}
    (hm : m ∈ finiteSums (Set.range (fun k : ℕ ↦ 2 ^ k) \ Set.Iic (2 ^ K))) :
    ∃ k₀ > K, m ∈ dyadicCell k₀ := by
  rcases mem_finiteSums_iff.mp hm with ⟨F, hFne, hFsub, rfl⟩
  have hpow_mono : StrictMono (fun k : ℕ ↦ 2 ^ k) :=
    fun _ _ h ↦ Nat.pow_lt_pow_right (by decide : 1 < 2) h
  let m₀ := F.min' hFne
  have hm₀ : m₀ ∈ F := Finset.min'_mem F hFne
  rcases (hFsub hm₀).1 with ⟨k₀, hk₀_eq⟩
  change 2 ^ k₀ = m₀ at hk₀_eq
  refine ⟨k₀, hpow_mono.lt_iff_lt.mp <|
    Nat.lt_of_not_le (hk₀_eq.symm ▸ Set.mem_Iic.not.mp (hFsub hm₀).2), ?_⟩
  rw [← Finset.add_sum_erase F (fun x ↦ x) hm₀, ← hk₀_eq]
  refine add_mem_dyadicCell_of_dvd ⟨0, by simp⟩ (Finset.dvd_sum fun z hz ↦ ?_)
  rcases (hFsub (Finset.mem_of_mem_erase hz)).1 with ⟨k, hzk⟩
  change 2 ^ k = z at hzk; subst hzk
  have hlt : 2 ^ k₀ < 2 ^ k := lt_of_le_of_ne
    (hk₀_eq.symm ▸ Finset.min'_le F _ (Finset.mem_of_mem_erase hz))
    (Finset.ne_of_mem_erase hz).symm
  exact Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt (hpow_mono.lt_iff_lt.mp hlt))

/-- A topological space `X` has *unique IP-limits* if every subtype-indexed IP-sequence
`y : finiteSums D → X` over an infinite set `D : Set ℕ` has at most one IP-limit in `X`. -/
def HasUniqueIPLimits (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃D : Set ℕ⦄, D.Infinite → ∀ (y : finiteSums D → X) ⦃p q : X⦄,
    TendstoIPSeq y p → TendstoIPSeq y q → p = q

/-- Definitional formula for `HasUniqueIPLimits`. -/
theorem hasUniqueIPLimits_def (X : Type*) [TopologicalSpace X] :
    HasUniqueIPLimits X = (∀ ⦃D : Set ℕ⦄, D.Infinite → ∀ (y : finiteSums D → X) ⦃p q : X⦄,
      TendstoIPSeq y p → TendstoIPSeq y q → p = q) := by rfl

/-- Characterization of `HasUniqueIPLimits`. -/
@[simp, grind =]
theorem hasUniqueIPLimits_iff {X : Type*} [TopologicalSpace X] :
    HasUniqueIPLimits X ↔ ∀ ⦃D : Set ℕ⦄, D.Infinite → ∀ (y : finiteSums D → X) ⦃p q : X⦄,
      TendstoIPSeq y p → TendstoIPSeq y q → p = q := Iff.rfl

/-- Equivalent full-sequence (`TendstoIP`) characterization of
`HasUniqueIPLimits`, valid without any `Nonempty X` assumption. -/
theorem hasUniqueIPLimits_iff_tendstoIP (X : Type*) [TopologicalSpace X] :
    HasUniqueIPLimits X ↔ ∀ ⦃D : Set ℕ⦄, D.Infinite → ∀ (x : ℕ → X) ⦃p q : X⦄,
      TendstoIP x D p → TendstoIP x D q → p = q := by
  rw [hasUniqueIPLimits_iff]
  refine ⟨fun h D hD x p q hp hq ↦ h hD (fun n : finiteSums D ↦ x n.1)
    (tendstoIPSeq_restrict_iff.mpr hp) (tendstoIPSeq_restrict_iff.mpr hq),
    fun h D hD y p q hp hq ↦ ?_⟩
  classical
  let x : ℕ → X := fun n ↦ if hn : n ∈ finiteSums D then y ⟨n, hn⟩ else p
  have hrestrict : (fun n : finiteSums D ↦ x n.1) = y := funext fun ⟨n, hn⟩ ↦ dite_eq_left hn
  exact h hD x
    (tendstoIPSeq_restrict_iff.mp (hrestrict.symm ▸ hp))
    (tendstoIPSeq_restrict_iff.mp (hrestrict.symm ▸ hq))

private lemma hasUniqueIPLimits_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (hX : HasUniqueIPLimits X) : HasUniqueIPLimits Y := by
  rw [hasUniqueIPLimits_iff_tendstoIP] at hX ⊢
  intro D hD y p q hp hq; apply e.symm.injective
  rw [tendstoIP_iff_tendsto_ipFilter] at hp hq
  exact hX hD (fun n ↦ e.symm (y n))
    (tendstoIP_iff_tendsto_ipFilter.mpr ((e.symm.continuous.tendsto p).comp hp))
    (tendstoIP_iff_tendsto_ipFilter.mpr ((e.symm.continuous.tendsto q).comp hq))

/-- Homeomorphic topological spaces satisfy `HasUniqueIPLimits`
simultaneously. -/
theorem Homeomorph.hasUniqueIPLimits_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : HasUniqueIPLimits X ↔ HasUniqueIPLimits Y :=
  ⟨hasUniqueIPLimits_of_homeomorph e, hasUniqueIPLimits_of_homeomorph e.symm⟩

private lemma tendsto_nth_of_tendstoIP {X : Type*} [TopologicalSpace X] {x : ℕ → X} {D : Set ℕ}
    (hD : D.Infinite) {p : X} (hp : TendstoIP x D p) :
    Filter.Tendsto (fun k ↦ x (Nat.nth (· ∈ D) k)) Filter.atTop (nhds p) := by
  intro U hU
  rcases hp U hU with ⟨m, hm⟩
  refine Filter.mem_atTop_sets.mpr ⟨m + 1, fun k hk ↦ hm _ (mem_finiteSums_of_mem ?_)⟩
  exact ⟨Nat.nth_mem_of_infinite hD k, Set.mem_Iic.not.mpr <| not_le.mpr <|
    lt_of_lt_of_le (Nat.lt_succ_self m) (hk.trans ((Nat.nth_strictMono hD).id_le k))⟩

private lemma tendstoIP_dyadicIdx_of_tendsto_atTop {X : Type*} [TopologicalSpace X] {x : ℕ → X}
    {p : X} (hp : Filter.Tendsto x Filter.atTop (nhds p)) :
    TendstoIP (fun m ↦ x (dyadicIdx m)) (Set.range (fun k : ℕ ↦ 2 ^ k)) p := by
  intro U hU
  rcases Filter.eventually_atTop.mp (hp.eventually hU) with ⟨K, hK⟩
  refine ⟨2 ^ K, fun m hm ↦ ?_⟩
  obtain ⟨k₀, hk₀_gt, hmk₀⟩ := exists_gt_mem_dyadicCell_of_mem_pow_finiteSums hm
  dsimp only; rw [dyadicIdx_eq_of_mem hmk₀]
  exact hK k₀ (Nat.le_of_lt hk₀_gt)

/-- Limits of convergent sequences in a topological space `X` are unique if and only if IP-limits
of IP-convergent IP-sequences in `X` are unique. -/
theorem hasUniqueSeqLimits_iff_hasUniqueIPLimits (X : Type*) [TopologicalSpace X] :
    HasUniqueSeqLimits X ↔ HasUniqueIPLimits X := by
  rw [hasUniqueSeqLimits_iff, hasUniqueIPLimits_iff_tendstoIP]
  refine ⟨fun hSeq D hD x p q hp hq ↦ hSeq (fun k ↦ x (Nat.nth (· ∈ D) k)) p q
    (tendsto_nth_of_tendstoIP hD hp) (tendsto_nth_of_tendstoIP hD hq), fun hIP x p q hp hq ↦ ?_⟩
  have hpow_inf : (Set.range (fun k : ℕ ↦ 2 ^ k)).Infinite :=
    Set.infinite_range_of_injective <| StrictMono.injective fun _ _ ↦
      Nat.pow_lt_pow_right (by decide : 1 < 2)
  exact hIP hpow_inf (fun m ↦ x (dyadicIdx m))
    (tendstoIP_dyadicIdx_of_tendsto_atTop hp) (tendstoIP_dyadicIdx_of_tendsto_atTop hq)

end UniqueIPLimits

/-! ### 4. Mrówka spaces are not Hindman -/

section MrowkaSpaces

/-- Every basic neighborhood `Topology.psiBasicNbhd A F` of a remainder point `A ∈ 𝒜` in the
Mrówka–Isbell space `Topology.PsiSpace 𝒜` is compact. -/
theorem isCompact_psiBasicNbhd {𝒜 : Set (Set ℕ)} (A : 𝒜) (F : Set ℕ) :
    IsCompact (Topology.psiBasicNbhd A F) := by
  rw [isCompact_iff_finite_subcover]
  intro ι U hUo hcov
  rcases Set.mem_iUnion.mp (hcov (Topology.rem_mem_psiBasicNbhd A F)) with ⟨i₀, hi₀⟩
  let S : Set ℕ := {n : ℕ | n ∈ (A : Set ℕ) ∧ Topology.PsiSpace.nat n ∉ U i₀} \ F
  have hS_fin : S.Finite := (Topology.isOpen_psiSpace_iff.mp (hUo i₀) A hi₀).sdiff
  choose idx hidx using fun n : S ↦
    Set.mem_iUnion.mp (hcov (Topology.mem_psiBasicNbhd_nat.mpr ⟨n.2.1.1, n.2.2⟩))
  classical
  refine ⟨insert i₀ (hS_fin.toFinset.attach.image fun x ↦ idx ⟨x.1, hS_fin.mem_toFinset.mp x.2⟩),
    fun z hz ↦ ?_⟩
  rcases Topology.PsiSpace.eq_nat_or_rem z with ⟨n, rfl⟩ | ⟨B, rfl⟩
  · rcases Topology.mem_psiBasicNbhd_nat.mp hz with ⟨hnA, hnF⟩
    by_cases hnU : Topology.PsiSpace.nat n ∈ U i₀
    · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hnU⟩
    · have hnS : n ∈ S := ⟨⟨hnA, hnU⟩, hnF⟩
      refine Set.mem_iUnion₂.mpr ⟨idx ⟨n, hnS⟩, Finset.mem_insert_of_mem ?_, hidx ⟨n, hnS⟩⟩
      exact Finset.mem_image.mpr ⟨⟨n, hS_fin.mem_toFinset.mpr hnS⟩, Finset.mem_attach _ _, rfl⟩
  · rw [Topology.mem_psiBasicNbhd_rem.mp hz]
    exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩

/-- For every family `𝒜 : Set (Set ℕ)`, `Topology.PsiSpace 𝒜` is locally compact. -/
theorem locallyCompactSpace_psiSpace (𝒜 : Set (Set ℕ)) :
    LocallyCompactSpace (Topology.PsiSpace 𝒜) := by
  refine ⟨fun x U hU ↦ ?_⟩
  obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp hU
  rcases Topology.PsiSpace.eq_nat_or_rem x with ⟨n, rfl⟩ | ⟨A, rfl⟩
  · exact ⟨{Topology.PsiSpace.nat n}, (Topology.isClopen_singleton_nat n).isOpen.mem_nhds rfl,
      Set.singleton_subset_iff.mpr (hWU hxW), isCompact_singleton⟩
  · let F : Set ℕ := {n : ℕ | n ∈ (A : Set ℕ) ∧ Topology.PsiSpace.nat n ∉ W}
    have hF : F.Finite := Topology.isOpen_psiSpace_iff.mp hWo A hxW
    refine ⟨Topology.psiBasicNbhd A F,
      (Topology.isOpen_psiBasicNbhd A hF).mem_nhds (Topology.rem_mem_psiBasicNbhd A F),
      fun z hz ↦ ?_, isCompact_psiBasicNbhd A F⟩
    rcases Topology.PsiSpace.eq_nat_or_rem z with ⟨n, rfl⟩ | ⟨B, rfl⟩
    · rcases Topology.mem_psiBasicNbhd_nat.mp hz with ⟨hnA, hnF⟩
      exact Classical.byContradiction fun hnotU ↦ hnF ⟨hnA, fun hnW ↦ hnotU (hWU hnW)⟩
    · rw [Topology.mem_psiBasicNbhd_rem.mp hz]; exact hWU hxW

/-- For every almost disjoint family `𝒜` on `ℕ`, the Alexandroff one-point compactification
`OnePoint (Topology.PsiSpace 𝒜)` is Hausdorff (`T2Space`). -/
theorem t2Space_onePoint_psiSpace {𝒜 : Set (Set ℕ)} (h𝒜 : Topology.IsAlmostDisjointFamily 𝒜) :
    T2Space (OnePoint (Topology.PsiSpace 𝒜)) := by
  let _ : T2Space (Topology.PsiSpace 𝒜) := Topology.t2Space_psiSpace h𝒜
  let _ : LocallyCompactSpace (Topology.PsiSpace 𝒜) := locallyCompactSpace_psiSpace 𝒜
  infer_instance

/-- A topological space `X` is a *Mrówka space* if it is homeomorphic to
`OnePoint (Topology.PsiSpace 𝒜)` ($\Phi(\mathcal{A})$) for some MAD family `𝒜` on `ℕ`. -/
def IsMrowkaSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ 𝒜 : Set (Set ℕ),
    Topology.IsMaximalAlmostDisjointFamily 𝒜 ∧ Nonempty (X ≃ₜ OnePoint (Topology.PsiSpace 𝒜))

/-- Definitional formula for `IsMrowkaSpace`. -/
theorem isMrowkaSpace_def (X : Type*) [TopologicalSpace X] :
    IsMrowkaSpace X = (∃ 𝒜 : Set (Set ℕ), Topology.IsMaximalAlmostDisjointFamily 𝒜 ∧
      Nonempty (X ≃ₜ OnePoint (Topology.PsiSpace 𝒜))) := by rfl

/-- Characterization of `IsMrowkaSpace`. -/
@[simp, grind =]
theorem isMrowkaSpace_iff {X : Type*} [TopologicalSpace X] :
    IsMrowkaSpace X ↔ ∃ 𝒜 : Set (Set ℕ), Topology.IsMaximalAlmostDisjointFamily 𝒜 ∧
      Nonempty (X ≃ₜ OnePoint (Topology.PsiSpace 𝒜)) := Iff.rfl

/-- Homeomorphic topological spaces satisfy `IsMrowkaSpace` simultaneously. -/
theorem Homeomorph.isMrowkaSpace_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsMrowkaSpace X ↔ IsMrowkaSpace Y :=
  ⟨fun ⟨𝒜, h𝒜, ⟨h⟩⟩ ↦ ⟨𝒜, h𝒜, ⟨e.symm.trans h⟩⟩, fun ⟨𝒜, h𝒜, ⟨h⟩⟩ ↦ ⟨𝒜, h𝒜, ⟨e.trans h⟩⟩⟩

/-- For every MAD family `𝒜` on `ℕ`, `OnePoint (Topology.PsiSpace 𝒜)` is a Mrówka space. -/
theorem isMrowkaSpace_onePoint_psiSpace {𝒜 : Set (Set ℕ)}
    (h𝒜 : Topology.IsMaximalAlmostDisjointFamily 𝒜) :
    IsMrowkaSpace (OnePoint (Topology.PsiSpace 𝒜)) :=
  ⟨𝒜, h𝒜, ⟨Homeomorph.refl _⟩⟩

private lemma zero_notMem_finiteSums_of_zero_notMem {D' : Set ℕ} (h0 : 0 ∉ D') :
    0 ∉ finiteSums D' := by
  intro h0_fs; rcases mem_finiteSums_iff.mp h0_fs with ⟨F, ⟨a, ha⟩, hFD', hsum⟩
  have : 0 < a := Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hFD' ha)
  have : a ≤ ∑ i ∈ F, i := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) ha
  omega

private lemma exists_infinite_finiteSums_inter_dyadicCell {D' : Set ℕ} (hD' : D'.Infinite)
    (h0 : 0 ∉ D') : ∃ k₀ : ℕ, (finiteSums D' ∩ dyadicCell k₀).Infinite := by
  by_cases hex : ∃ k : ℕ, (D' ∩ dyadicCell k).Infinite
  · rcases hex with ⟨k₀, hk₀⟩
    exact ⟨k₀, hk₀.mono (Set.inter_subset_inter_left _ subset_finiteSums)⟩
  · push Not at hex
    obtain ⟨a, haD'⟩ := hD'.nonempty
    obtain ⟨k₀, hak₀⟩ := exists_mem_dyadicCell (Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ haD'))
    let U_le : Set ℕ := ⋃ j ≤ k₀, (D' ∩ dyadicCell j)
    have hS_inf : (D' \ (U_le ∪ Set.Iic a)).Infinite :=
      hD'.sdiff (((Set.finite_le_nat k₀).biUnion fun j _ ↦ hex j).union (Set.finite_Iic a))
    refine ⟨k₀, (hS_inf.image (add_right_injective a).injOn).mono ?_⟩
    rintro _ ⟨b, ⟨hbD', hb_not⟩, rfl⟩
    obtain ⟨l, hbl⟩ := exists_mem_dyadicCell (Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hbD'))
    have hk₀l : k₀ < l := Nat.lt_of_not_le fun hle ↦
      hb_not (Or.inl (Set.mem_iUnion₂.mpr ⟨l, hle, hbD', hbl⟩))
    exact ⟨add_mem_finiteSums_of_gt haD'
        (mem_finiteSums_of_mem ⟨hbD', fun h ↦ hb_not (Or.inr h)⟩),
      add_mem_dyadicCell_of_dvd hak₀ (dvd_of_mem_dyadicCell_of_lt hk₀l hbl)⟩

private lemma infinite_finiteSums_sdiff_dyadicCell {D' : Set ℕ} (hD' : D'.Infinite) (k : ℕ) :
    (finiteSums D' \ dyadicCell k).Infinite := by
  by_cases hdiff : (D' \ dyadicCell k).Infinite
  · refine hdiff.mono (t := finiteSums D' \ dyadicCell k) ?_
    rintro x ⟨hx1, hx2⟩; exact ⟨mem_finiteSums_of_mem hx1, hx2⟩
  · have hinf_inter : (D' ∩ dyadicCell k).Infinite := fun hfin_inter ↦
      hD' (((hfin_inter.union (Set.not_infinite.mp hdiff))).subset fun x hx ↦ by
        by_cases hxk : x ∈ dyadicCell k <;> [exact Or.inl ⟨hx, hxk⟩; exact Or.inr ⟨hx, hxk⟩])
    obtain ⟨a, haD', hak⟩ := hinf_inter.nonempty
    refine (((hinf_inter.sdiff (Set.finite_Iic a)).image (add_right_injective a).injOn)).mono ?_
    rintro _ ⟨b, ⟨⟨hbD', hbk⟩, hb_gt⟩, rfl⟩
    exact ⟨add_mem_finiteSums_of_gt haD' (mem_finiteSums_of_mem ⟨hbD', hb_gt⟩),
      add_notMem_dyadicCell_self hak hbk⟩

private lemma exists_dyadicCell_injection {B : ℕ → Set ℕ} (hB_inf : ∀ k, (B k).Infinite)
    (hB_disj : ∀ {k₁ k₂}, k₁ ≠ k₂ → Disjoint (B k₁) (B k₂)) :
    ∃ g : ℕ → ℕ, Function.Injective g ∧ ∀ {m k : ℕ}, m ∈ dyadicCell k → g m ∈ B k := by
  let idxOf : ℕ → ℕ := fun m ↦
    if dyadicIdx m = 0 then m / 2 ^ (dyadicIdx m + 1) + 1 else m / 2 ^ (dyadicIdx m + 1)
  let g : ℕ → ℕ := fun m ↦
    if m = 0 then Nat.nth (· ∈ B 0) 0 else Nat.nth (· ∈ B (dyadicIdx m)) (idxOf m)
  have hg_cell : ∀ {m k : ℕ}, m ∈ dyadicCell k → g m ∈ B k := fun hm ↦ by
    simp only [g, (pos_of_mem_dyadicCell hm).ne', ↓reduceIte, dyadicIdx_eq_of_mem hm]
    exact Nat.nth_mem_of_infinite (hB_inf _) _
  have hdiv_recover : ∀ {m k : ℕ}, m ∈ dyadicCell k →
      (m / 2 ^ (k + 1)) * 2 ^ (k + 1) + 2 ^ k = m := by
    rintro m k ⟨n, rfl⟩
    have hlt : 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ]; have := Nat.two_pow_pos k; omega
    rw [add_comm (n * 2 ^ (k + 1)), Nat.add_mul_div_right _ _ (Nat.two_pow_pos (k + 1)),
      Nat.div_eq_of_lt hlt, zero_add, add_comm]
  have hg0_ne : ∀ {m : ℕ}, m ≠ 0 → g 0 ≠ g m := by
    intro m hm heq
    have hm_mem := mem_dyadicCell_dyadicIdx (Nat.pos_of_ne_zero hm)
    have hg0 : g 0 ∈ B 0 := Nat.nth_mem_of_infinite (hB_inf 0) 0
    have hk : dyadicIdx m = 0 := Classical.byContradiction fun hne ↦
      Set.disjoint_left.mp (hB_disj (Ne.symm hne)) hg0 (heq ▸ hg_cell hm_mem)
    have hnth : Nat.nth (· ∈ B 0) 0 = Nat.nth (· ∈ B 0) (m / 2 ^ (0 + 1) + 1) := by
      dsimp only [g, idxOf] at heq; simpa [hm, hk] using heq
    exact Nat.zero_ne_add_one _ (Nat.nth_injective (hB_inf 0) hnth)
  refine ⟨g, fun m₁ m₂ heq ↦ ?_, hg_cell⟩
  by_cases hm₁ : m₁ = 0 <;> by_cases hm₂ : m₂ = 0
  · rw [hm₁, hm₂]
  · exact absurd (hm₁ ▸ heq) (hg0_ne hm₂)
  · exact absurd (hm₂ ▸ heq.symm) (hg0_ne hm₁)
  · have hm₁_mem := mem_dyadicCell_dyadicIdx (Nat.pos_of_ne_zero hm₁)
    have hm₂_mem := mem_dyadicCell_dyadicIdx (Nat.pos_of_ne_zero hm₂)
    have hk_eq : dyadicIdx m₁ = dyadicIdx m₂ := Classical.byContradiction fun hne ↦
      Set.disjoint_left.mp (hB_disj hne) (hg_cell hm₁_mem) (heq ▸ hg_cell hm₂_mem)
    let k := dyadicIdx m₁
    have hnth : Nat.nth (· ∈ B k) (idxOf m₁) = Nat.nth (· ∈ B k) (idxOf m₂) := by
      dsimp only [g] at heq; simpa [hm₁, hm₂, k, ← hk_eq] using heq
    have hidx := Nat.nth_injective (hB_inf k) hnth
    have hdiv_eq : m₁ / 2 ^ (k + 1) = m₂ / 2 ^ (k + 1) := by
      dsimp only [idxOf] at hidx; rw [← hk_eq] at hidx
      change (if k = 0 then m₁ / 2 ^ (k + 1) + 1 else m₁ / 2 ^ (k + 1)) =
        (if k = 0 then m₂ / 2 ^ (k + 1) + 1 else m₂ / 2 ^ (k + 1)) at hidx
      split_ifs at hidx <;> omega
    have hm₂_mem' : m₂ ∈ dyadicCell k := by dsimp only [k]; rwa [hk_eq]
    rw [← hdiv_recover hm₁_mem, ← hdiv_recover hm₂_mem', hdiv_eq]

private lemma exists_ipTail_mem_of_tendstoIP_coe {𝒜 : Set (Set ℕ)} {g : ℕ → ℕ} {D : Set ℕ}
    {V : Set (Topology.PsiSpace 𝒜)} {y : Topology.PsiSpace 𝒜} (hVo : IsOpen V) (hyV : y ∈ V)
    (hx : TendstoIP
      (fun n ↦ ((Topology.PsiSpace.nat (g n) : Topology.PsiSpace 𝒜) :
        OnePoint (Topology.PsiSpace 𝒜)))
      D (y : OnePoint (Topology.PsiSpace 𝒜))) :
    ∃ M : ℕ, ∀ n ∈ finiteSums (D \ Set.Iic M), Topology.PsiSpace.nat (g n) ∈ V := by
  obtain ⟨M, hM⟩ := (tendstoIP_iff_isOpen.mp hx) _ (OnePoint.isOpen_image_coe.mpr hVo) ⟨y, hyV, rfl⟩
  refine ⟨M, fun n hn ↦ ?_⟩
  rcases hM n hn with ⟨z, hz, heq⟩
  rwa [OnePoint.coe_injective heq] at hz

/-- For every maximal almost disjoint family `𝒜` on `ℕ`, the Mrówka space
`OnePoint (Topology.PsiSpace 𝒜)` is not a Hindman space. -/
theorem not_isHindmanSpace_onePoint_psiSpace {𝒜 : Set (Set ℕ)}
    (h𝒜 : Topology.IsMaximalAlmostDisjointFamily 𝒜) :
    ¬ IsHindmanSpace (OnePoint (Topology.PsiSpace 𝒜)) := by
  intro hHind
  let _ : Infinite 𝒜 := h𝒜.infinite.to_subtype
  let A : ℕ ↪ 𝒜 := Infinite.natEmbedding 𝒜
  have hA_inter_fin : ∀ {i j : ℕ}, i ≠ j → ((A i : Set ℕ) ∩ (A j : Set ℕ)).Finite :=
    fun hij ↦ h𝒜.isAlmostDisjointFamily.finite_inter (A _).2 (A _).2 fun h ↦
      hij (A.injective (Subtype.ext h))
  let B : ℕ → Set ℕ := fun k ↦ (A k : Set ℕ) \ ⋃ i < k, (A i : Set ℕ)
  have hB_inf : ∀ k, (B k).Infinite := fun k ↦ by
    have hfin : (⋃ i < k, ((A k : Set ℕ) ∩ (A i : Set ℕ))).Finite :=
      (Set.finite_lt_nat k).biUnion fun i hi ↦ hA_inter_fin (Nat.ne_of_gt hi)
    refine ((h𝒜.isAlmostDisjointFamily.infinite_of_mem (A k).2).sdiff hfin).mono (t := B k) ?_
    rintro x ⟨hxk, hxnot⟩
    exact ⟨hxk, fun hU ↦ by
      rcases Set.mem_iUnion₂.mp hU with ⟨i, hi, hxi⟩
      exact hxnot (Set.mem_iUnion₂.mpr ⟨i, hi, hxk, hxi⟩)⟩
  have hB_disj : ∀ {k₁ k₂ : ℕ}, k₁ ≠ k₂ → Disjoint (B k₁) (B k₂) := by
    have hlt : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → Disjoint (B k₁) (B k₂) := by
      intro k₁ k₂ hk; rw [Set.disjoint_left]
      exact fun _ hx₁ hx₂ ↦ hx₂.2 (Set.mem_iUnion₂.mpr ⟨k₁, hk, hx₁.1⟩)
    intro k₁ k₂ hne
    rcases lt_trichotomy k₁ k₂ with h | rfl | h
    · exact hlt h
    · exact absurd rfl hne
    · exact (hlt h).symm
  obtain ⟨g, hg_inj, hg_cell⟩ := exists_dyadicCell_injection hB_inf hB_disj
  obtain ⟨D, hD, x, hx⟩ := hHind fun n ↦ (Topology.PsiSpace.nat (g n) : Topology.PsiSpace 𝒜)
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨C, hC𝒜, hC_inf⟩ := h𝒜.exists_infinite_inter (hD.image hg_inj.injOn)
    let K : Set (Topology.PsiSpace 𝒜) := Topology.psiBasicNbhd ⟨C, hC𝒜⟩ ∅
    have hUo : IsOpen (((↑) '' K : Set (OnePoint (Topology.PsiSpace 𝒜))))ᶜ :=
      OnePoint.isOpen_compl_image_coe.mpr
        ⟨Topology.isClosed_psiBasicNbhd h𝒜.isAlmostDisjointFamily ⟨C, hC𝒜⟩ ∅,
          isCompact_psiBasicNbhd ⟨C, hC𝒜⟩ ∅⟩
    obtain ⟨M, hM⟩ := (tendstoIP_iff_isOpen.mp hx) _ hUo
      (Set.mem_compl OnePoint.infty_notMem_image_coe)
    refine hC_inf ((((Set.finite_Iic M).inter_of_left D).image g).subset ?_)
    rintro _ ⟨⟨n, hnD, rfl⟩, hgnC⟩
    refine ⟨n, ⟨Classical.byContradiction fun hn_gt ↦ ?_, hnD⟩, rfl⟩
    exact hM n (mem_finiteSums_of_mem ⟨hnD, hn_gt⟩)
      ⟨Topology.PsiSpace.nat (g n),
        Topology.mem_psiBasicNbhd_nat.mpr ⟨hgnC, Set.notMem_empty _⟩, rfl⟩
  | coe y =>
    rcases Topology.PsiSpace.eq_nat_or_rem y with ⟨r, rfl⟩ | ⟨B_pt, rfl⟩
    · obtain ⟨M, hM⟩ := exists_ipTail_mem_of_tendstoIP_coe
        (Topology.isClopen_singleton_nat r).isOpen rfl hx
      have hDM_inf : (D \ Set.Iic M).Infinite := hD.sdiff (Set.finite_Iic M)
      obtain ⟨n₁, hn₁⟩ := hDM_inf.nonempty
      obtain ⟨n₂, hn₂, hne12⟩ := (hDM_inf.sdiff (Set.finite_singleton n₁)).nonempty
      have hr : ∀ {n}, n ∈ D \ Set.Iic M → g n = r := fun hn ↦ Topology.PsiSpace.nat_inj.mp
        (Set.mem_singleton_iff.mp (hM _ (mem_finiteSums_of_mem hn)))
      exact hne12 (hg_inj ((hr hn₂).trans (hr hn₁).symm))
    · by_cases hex_k : ∃ k : ℕ, B_pt = A k
      · rcases hex_k with ⟨k₀, rfl⟩
        let F : Set ℕ := ⋃ i < k₀, ((A i : Set ℕ) ∩ (A k₀ : Set ℕ))
        have hF_fin : F.Finite :=
          (Set.finite_lt_nat k₀).biUnion fun i hi ↦ hA_inter_fin (Nat.ne_of_lt hi)
        obtain ⟨M, hM⟩ := exists_ipTail_mem_of_tendstoIP_coe
          (Topology.isOpen_psiBasicNbhd (A k₀) hF_fin) (Topology.rem_mem_psiBasicNbhd (A k₀) F) hx
        have h0_D' : 0 ∉ D \ Set.Iic M := fun h ↦ h.2 (Set.mem_Iic.mpr (Nat.zero_le M))
        obtain ⟨m, hm_fs, hm_not⟩ :=
          (infinite_finiteSums_sdiff_dyadicCell (hD.sdiff (Set.finite_Iic M)) k₀).nonempty
        obtain ⟨k₁, hmk₁⟩ := exists_mem_dyadicCell
          (Nat.pos_of_ne_zero fun h ↦ zero_notMem_finiteSums_of_zero_notMem h0_D' (h ▸ hm_fs))
        rcases Topology.mem_psiBasicNbhd_nat.mp (hM m hm_fs) with ⟨hgm_Ak₀, hgm_notF⟩
        have hgm_B₀ : g m ∈ B k₀ := ⟨hgm_Ak₀, fun hU ↦ by
          rcases Set.mem_iUnion₂.mp hU with ⟨i, hi, hgi⟩
          exact hgm_notF (Set.mem_iUnion₂.mpr ⟨i, hi, hgi, hgm_Ak₀⟩)⟩
        exact Set.disjoint_left.mp (hB_disj fun (h : k₁ = k₀) ↦ hm_not (h ▸ hmk₁))
          (hg_cell hmk₁) hgm_B₀
      · push Not at hex_k
        obtain ⟨M, hM⟩ := exists_ipTail_mem_of_tendstoIP_coe
          (Topology.isOpen_psiBasicNbhd B_pt Set.finite_empty)
          (Topology.rem_mem_psiBasicNbhd B_pt ∅) hx
        obtain ⟨k₁, hk₁_inf⟩ := exists_infinite_finiteSums_inter_dyadicCell
          (hD.sdiff (Set.finite_Iic M)) (fun h ↦ h.2 (Set.mem_Iic.mpr (Nat.zero_le M)))
        have hfin_inter : ((B_pt : Set ℕ) ∩ (A k₁ : Set ℕ)).Finite :=
          h𝒜.isAlmostDisjointFamily.finite_inter B_pt.2 (A k₁).2 fun h ↦ hex_k k₁ (Subtype.ext h)
        refine (hk₁_inf.image hg_inj.injOn) (hfin_inter.subset ?_)
        rintro _ ⟨m, ⟨hm_fs, hmk₁⟩, rfl⟩
        exact ⟨(Topology.mem_psiBasicNbhd_nat.mp (hM m hm_fs)).1, (hg_cell hmk₁).1⟩

/-- No Mrówka space is a Hindman space. -/
theorem IsMrowkaSpace.not_isHindmanSpace {X : Type*} [TopologicalSpace X] (hX : IsMrowkaSpace X) :
    ¬ IsHindmanSpace X := by
  rcases hX with ⟨𝒜, h𝒜, ⟨e⟩⟩
  exact (Homeomorph.isHindmanSpace_iff e).not.mpr (not_isHindmanSpace_onePoint_psiSpace h𝒜)

/-- Concrete witness (under standard Lean axioms): `OnePoint (Topology.PsiSpace
  Topology.continuumMadFamily)` is a Mrówka
space. -/
theorem isMrowkaSpace_continuumMadFamily :
    IsMrowkaSpace (OnePoint (Topology.PsiSpace Topology.continuumMadFamily)) :=
  isMrowkaSpace_onePoint_psiSpace Topology.isMaximalAlmostDisjointFamily_continuumMadFamily

/-- Concrete witness (under standard Lean axioms): the compact Hausdorff Mrówka space associated to
`Topology.continuumMadFamily` is not a Hindman space. -/
theorem not_isHindmanSpace_continuumMadFamily :
    ¬ IsHindmanSpace (OnePoint (Topology.PsiSpace Topology.continuumMadFamily)) :=
  isMrowkaSpace_continuumMadFamily.not_isHindmanSpace

end MrowkaSpaces

/-! ### 5. Katětov transfer for $P^+$-ideals and the Folkman ideal $\mathcal{F}$ -/

section KatetovTransfer

/-- If `I ≤_K hindmanIdeal` in the Katětov preorder and `I` is a $P^+$-ideal on `ℕ`,
then every Hindman space `X` is an `I`-space. -/
theorem IsHindmanSpace.isIdealSpace_of_isPPlusIdeal {I : Order.Ideal (Set ℕ)}
    (hKat : IsKatetovLE I hindmanIdeal) (hP : IsPPlusIdeal I)
    {X : Type*} [TopologicalSpace X] (hX : IsHindmanSpace X) : IsIdealSpace I X := by
  rcases isKatetovLE_iff.mp hKat with ⟨f, hf⟩
  rw [isIdealSpace_iff]; intro x
  obtain ⟨D, hD, p, hp⟩ := hX (fun n ↦ x (f n))
  let A : ℕ → Set ℕ := fun i ↦ f '' finiteSums (D \ Set.Iio i)
  have hA_anti : Antitone A := fun i j hij ↦
    Set.image_mono (finiteSums_mono fun z hz ↦ ⟨hz.1, fun hlt ↦ hz.2 (lt_of_lt_of_le hlt hij)⟩)
  have hA_pos : ∀ i : ℕ, A i ∉ I := fun i hAi ↦
    (mem_hindmanIdeal_iff.mp (hf (A i) hAi))
      ((Infinite.isIPSet_finiteSums (hD.sdiff (Set.finite_lt_nat i))).mono
        (Set.subset_preimage_image f (finiteSums (D \ Set.Iio i))))
  obtain ⟨B, hBI, hB_fin⟩ := (isPPlusIdeal_iff.mp hP) A hA_anti hA_pos
  refine ⟨B, hBI, p, tendsto_atTop_inf_principal_iff_finite.mpr fun U hU ↦ ?_⟩
  obtain ⟨k, hk⟩ := (tendstoIP_iff_Iio.mp hp) U hU
  refine (hB_fin k).subset fun m ⟨hmB, hxmU⟩ ↦ ⟨hmB, ?_⟩
  rintro ⟨n, hn_fs, rfl⟩; exact hxmU (hk n hn_fs)

/-- If `I ≤_K hindmanIdeal` in the Katětov preorder and `I` is an $F_\sigma$ ideal on
`ℕ`, then every Hindman space `X` is an `I`-space. -/
theorem IsHindmanSpace.isIdealSpace_of_isFSigmaIdeal {I : Order.Ideal (Set ℕ)}
    (hKat : IsKatetovLE I hindmanIdeal) (hFS : IsFSigmaIdeal I)
    {X : Type*} [TopologicalSpace X] (hX : IsHindmanSpace X) : IsIdealSpace I X :=
  hX.isIdealSpace_of_isPPlusIdeal hKat hFS.isPPlusIdeal

end KatetovTransfer

section FolkmanIdeal

private lemma exists_folkman_union_bound {A B : Set ℕ} {k₁ k₂ : ℕ}
    (hA : ∀ D : Finset ℕ, D.card = k₁ → (finiteSums (↑D : Set ℕ) \ A).Nonempty)
    (hB : ∀ D : Finset ℕ, D.card = k₂ → (finiteSums (↑D : Set ℕ) \ B).Nonempty) :
    ∃ K : ℕ, ∀ E : Finset ℕ, E.card = K → (finiteSums (↑E : Set ℕ) \ (A ∪ B)).Nonempty := by
  classical
  let k := max k₁ k₂
  obtain ⟨R, hR⟩ := exists_fin_disjoint_finsets_mono k
  refine ⟨R + 1, fun E hE_card ↦ ?_⟩
  by_contra hnot
  have hsub_AB : finiteSums (↑E : Set ℕ) ⊆ A ∪ B := fun s hs ↦
    Classical.byContradiction fun hsAB ↦ hnot ⟨s, hs, hsAB⟩
  have hR_le : R ≤ (E.erase 0).card := by
    by_cases h0 : 0 ∈ E <;>
      [simp [Finset.card_erase_of_mem h0, hE_card]; simp [Finset.erase_eq_of_notMem h0, hE_card]]
  obtain ⟨E₀, hE₀_sub, hE₀_card⟩ := Finset.exists_subset_card_eq hR_le
  let e : Fin R ≃o E₀ := E₀.orderIsoOfFin hE₀_card
  let a : Fin R → ℕ := fun j ↦ (e j).1
  have ha_mono : StrictMono a := fun x y hxy ↦ e.strictMono hxy
  obtain ⟨F, hF_ne, hF_ord, b, hb⟩ := hR (fun U ↦ decide (∑ j ∈ U, a j ∈ A))
  let d : Fin k → ℕ := fun m ↦ ∑ j ∈ F m, a j
  have hd_mono : StrictMono d := by
    intro m₁ m₂ hm
    obtain ⟨hxy, hcard_lt⟩ := hF_ord m₁ m₂ hm
    let x_max := (F m₁).max' (hF_ne m₁)
    have hsum1 : ∑ x ∈ F m₁, a x ≤ ∑ _x ∈ F m₁, a x_max :=
      Finset.sum_le_sum fun x hx ↦ ha_mono.monotone (Finset.le_max' (F m₁) x hx)
    have hle1 : d m₁ ≤ (F m₁).card * a x_max := by simpa [d] using hsum1
    have hle2 : (F m₂).card * (a x_max + 1) ≤ d m₂ := by
      simpa [d] using Finset.sum_le_sum fun y hy ↦
        Nat.succ_le_of_lt (ha_mono (hxy x_max (Finset.max'_mem _ _) y hy))
    have hmul_lt : (F m₁).card * a x_max < (F m₂).card * (a x_max + 1) := by
      calc (F m₁).card * a x_max
        _ ≤ (F m₂).card * a x_max := Nat.mul_le_mul_right _ (Nat.le_of_lt hcard_lt)
        _ < (F m₂).card * a x_max + (F m₂).card :=
            Nat.lt_add_of_pos_right (Finset.card_pos.mpr (hF_ne m₂))
        _ = (F m₂).card * (a x_max + 1) := by ring
    exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hmul_lt hle2)
  have hF_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint F := fun m₁ _ m₂ _ hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases lt_trichotomy m₁ m₂ with h | rfl | h
      · exact lt_irrefl x ((hF_ord m₁ m₂ h).1 x hx₁ x hx₂)
      · exact hne rfl
      · exact lt_irrefl x ((hF_ord m₂ m₁ h).1 x hx₂ x hx₁)
  let D_full : Finset ℕ := Finset.univ.image d
  have hD_full_card : D_full.card = k := by
    rw [Finset.card_image_of_injective _ hd_mono.injective, Finset.card_fin]
  have hfs_color : ∀ {D' : Finset ℕ}, D' ⊆ D_full → ∀ s ∈ finiteSums (↑D' : Set ℕ),
      s ∈ finiteSums (↑E : Set ℕ) ∧ decide (s ∈ A) = b := by
    intro D' hD' s hs
    rcases mem_finiteSums_iff.mp hs with ⟨G, hGne, hGD', rfl⟩
    rcases Finset.subset_image_iff.mp (fun z hz ↦ hD' (hGD' hz)) with ⟨S, -, rfl⟩
    rcases Finset.image_nonempty.mp hGne with ⟨m₀, hm₀⟩
    have hsum_eq : ∑ z ∈ S.image d, z = ∑ j ∈ S.biUnion F, a j := by
      change ∑ z ∈ S.image d, id z = ∑ j ∈ S.biUnion F, a j
      rw [Finset.sum_image (f := id) (fun _ _ _ _ h ↦ hd_mono.injective h),
        Finset.sum_biUnion (hF_disj.subset (Set.subset_univ _))]; rfl
    have hU_ne : (S.biUnion F).Nonempty := Finset.biUnion_nonempty.mpr ⟨m₀, hm₀, hF_ne m₀⟩
    have hmem_E : ∑ j ∈ S.biUnion F, a j ∈ finiteSums (↑E : Set ℕ) := by
      refine mem_finiteSums_iff.mpr ⟨(S.biUnion F).image a, hU_ne.image a, ?_,
        Finset.sum_image (f := id) ha_mono.injective.injOn⟩
      intro y hy; rcases Finset.mem_image.mp hy with ⟨j, -, rfl⟩
      exact Finset.mem_of_mem_erase (hE₀_sub (e j).2)
    rw [hsum_eq]; exact ⟨hmem_E, hb S ⟨m₀, hm₀⟩⟩
  cases hb_val : b
  · obtain ⟨D₂, hD₂_sub, hD₂_card⟩ :=
      Finset.exists_subset_card_eq (show k₂ ≤ D_full.card from hD_full_card.symm ▸ le_max_right _ _)
    obtain ⟨s, hs_fs, hs_notB⟩ := hB D₂ hD₂_card
    obtain ⟨hsE, hs_col⟩ := hfs_color hD₂_sub s hs_fs
    rw [hb_val, decide_eq_false_iff_not] at hs_col
    exact (hsub_AB hsE).elim hs_col hs_notB
  · obtain ⟨D₁, hD₁_sub, hD₁_card⟩ :=
      Finset.exists_subset_card_eq (show k₁ ≤ D_full.card from hD_full_card.symm ▸ le_max_left _ _)
    obtain ⟨s, hs_fs, hs_notA⟩ := hA D₁ hD₁_card
    obtain ⟨-, hs_col⟩ := hfs_color hD₁_sub s hs_fs
    rw [hb_val, decide_eq_true_iff] at hs_col
    exact hs_notA hs_col

/-- The *Folkman ideal* $\mathcal{F}$ on `ℕ`, consisting of all subsets `A : Set ℕ` for which there
exists `k : ℕ` such that every `k`-element `D : Finset ℕ` has a nonempty finite sum outside `A`. -/
def folkmanIdeal : Order.Ideal (Set ℕ) where
  carrier :=
    {A : Set ℕ | ∃ k : ℕ, ∀ D : Finset ℕ, D.card = k → (finiteSums (↑D : Set ℕ) \ A).Nonempty}
  lower' A B hAB := by
    rintro ⟨k, hk⟩; refine ⟨k, fun D hD ↦ ?_⟩
    rcases hk D hD with ⟨x, hx1, hx2⟩; exact ⟨x, hx1, fun hxA ↦ hx2 (hAB hxA)⟩
  nonempty' := by
    refine ⟨∅, 1, fun D hD ↦ ?_⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hD ▸ Nat.zero_lt_one)
    exact ⟨x, mem_finiteSums_of_mem hx, Set.notMem_empty x⟩
  directed' A hA B hB := by
    rcases hA with ⟨k₁, hk₁⟩; rcases hB with ⟨k₂, hk₂⟩
    exact ⟨A ∪ B, exists_folkman_union_bound hk₁ hk₂,
      Set.subset_union_left, Set.subset_union_right⟩

/-- Definitional carrier formula for `folkmanIdeal`. -/
theorem folkmanIdeal_def : (folkmanIdeal : Set (Set ℕ)) =
    {A : Set ℕ | ∃ k : ℕ, ∀ D : Finset ℕ, D.card = k → (finiteSums (↑D : Set ℕ) \ A).Nonempty} := by
  rfl

/-- Membership characterization for `folkmanIdeal` using `Finset ℕ`. -/
@[simp, grind =]
theorem mem_folkmanIdeal_iff {A : Set ℕ} : A ∈ folkmanIdeal ↔
    ∃ k : ℕ, ∀ D : Finset ℕ, D.card = k → (finiteSums (↑D : Set ℕ) \ A).Nonempty := Iff.rfl

/-- Equivalent `Set ℕ`-phrased membership characterization for `folkmanIdeal` via
`Set.ncard`. -/
theorem mem_folkmanIdeal_iff_set {A : Set ℕ} : A ∈ folkmanIdeal ↔
    ∃ k : ℕ, ∀ D : Set ℕ, D.Finite → D.ncard = k → (finiteSums D \ A).Nonempty := by
  rw [mem_folkmanIdeal_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, fun D hD hcard ↦ ?_⟩, fun ⟨k, hk⟩ ↦
    ⟨k, fun F hcard ↦ hk (↑F : Set ℕ) F.finite_toSet (by rw [Set.ncard_coe_finset, hcard])⟩⟩
  have hcard' : hD.toFinset.card = k := by rwa [← Set.ncard_eq_toFinset_card D hD]
  simpa [Set.Finite.coe_toFinset] using hk hD.toFinset hcard'

/-- The Folkman ideal $\mathcal{F}$ is a free ideal on `ℕ`. -/
instance instIsFreeIdealFolkmanIdeal : IsFreeIdeal folkmanIdeal where
  toIsProper := Order.Ideal.isProper_of_notMem (p := Set.univ) fun huniv ↦ by
    rcases mem_folkmanIdeal_iff.mp huniv with ⟨k, hk⟩
    rcases hk (Finset.range k) (Finset.card_range k) with ⟨x, -, hx_not⟩
    exact hx_not (Set.mem_univ x)
  singleton_mem x := mem_folkmanIdeal_iff.mpr ⟨2, fun D hD ↦ by
    rcases Finset.card_eq_two.mp hD with ⟨a, b, hab, rfl⟩
    by_cases hax : a = x
    · subst hax
      exact ⟨b, mem_finiteSums_of_mem (by simp),
        fun hb ↦ hab (Set.mem_singleton_iff.mp hb).symm⟩
    · exact ⟨a, mem_finiteSums_of_mem (by simp), hax⟩⟩

/-- The Folkman ideal $\mathcal{F}$ is an $F_\sigma$ ideal on `ℕ`. -/
theorem isFSigmaIdeal_folkmanIdeal : IsFSigmaIdeal folkmanIdeal := by
  classical
  let finSums : Finset ℕ → Finset ℕ := fun D ↦
    (D.powerset.filter Finset.Nonempty).image fun F ↦ ∑ i ∈ F, i
  have hmem_finSums : ∀ (D : Finset ℕ) (n : ℕ), n ∈ finSums D ↔ n ∈ finiteSums (↑D : Set ℕ) := by
    intro D n
    simp only [finSums, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset,
      mem_finiteSums_iff, Finset.coe_subset]
    exact ⟨fun ⟨F, ⟨hFD, hne⟩, hsum⟩ ↦ ⟨F, hne, hFD, hsum⟩,
      fun ⟨F, hne, hFD, hsum⟩ ↦ ⟨F, ⟨hFD, hne⟩, hsum⟩⟩
  let C : ℕ → Set (ℕ → Bool) := fun k ↦
    ⋂ (D : Finset ℕ) (_ : D.card = k), ⋃ n ∈ finSums D, {x : ℕ → Bool | x n = false}
  rw [isFSigmaIdeal_iff]
  refine ⟨C, fun k ↦ isClosed_iInter fun D ↦ isClosed_iInter fun _ ↦
    (finSums D).finite_toSet.isClosed_biUnion fun n _ ↦
      isClosed_eq (continuous_apply n) continuous_const, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, mem_folkmanIdeal_iff, C, Set.mem_iUnion, Set.mem_iInter,
    exists_prop, hmem_finSums, Set.Nonempty, Set.mem_sdiff, mem_ofBoolSeq_iff,
    Bool.not_eq_true]

/-- The Folkman ideal $\mathcal{F}$ is contained in the Hindman ideal $\mathcal{H}$. -/
theorem folkmanIdeal_le_hindmanIdeal : folkmanIdeal ≤ hindmanIdeal := by
  intro A hA
  rw [mem_hindmanIdeal_iff]; intro hIP
  rcases isIPSet_iff.mp hIP with ⟨E, hE, hEA⟩
  rcases mem_folkmanIdeal_iff.mp hA with ⟨k, hk⟩
  obtain ⟨D, hDE, hD_card⟩ := hE.exists_subset_card_eq k
  rcases hk D hD_card with ⟨x, hx_fs, hx_notA⟩
  exact hx_notA (hEA (finiteSums_mono hDE hx_fs))

/-- The Folkman ideal $\mathcal{F}$ lies below the Hindman ideal $\mathcal{H}$ in the Katětov
preorder (`IsKatetovLE folkmanIdeal hindmanIdeal`). -/
theorem isKatetovLE_folkmanIdeal_hindmanIdeal : IsKatetovLE folkmanIdeal hindmanIdeal :=
  isKatetovLE_of_le folkmanIdeal_le_hindmanIdeal

end FolkmanIdeal

/-- Every Hindman space is a `folkmanIdeal`-space ($\mathcal{F}$-space). -/
theorem IsHindmanSpace.isIdealSpace_folkmanIdeal {X : Type*} [TopologicalSpace X]
    (hX : IsHindmanSpace X) : IsIdealSpace folkmanIdeal X :=
  hX.isIdealSpace_of_isFSigmaIdeal isKatetovLE_folkmanIdeal_hindmanIdeal
    isFSigmaIdeal_folkmanIdeal

end Papers.arxiv_2308_14396
