module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Weighted Domination
   and Colouring in Random Graphs", arXiv:2301.05385, https://arxiv.org/abs/2301.05385. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Weighted Domination Definitions, Nestedness, and Record Marginal Probabilities

This module defines the weighted domination events, cumulative domination degrees, nestedness
predicates, and single-vertex CDF power-integral identities for Section 2 ("Weighted Domination")
of Ghurumuruhan Ganesan, *Weighted Domination and Colouring in Random Graphs*
(`arXiv:2301.05385v1`), under standard Lean axioms:

1. **Weighted domination events, degrees, and nestedness conditions**:
   - `weightedDomVertexEvent` ($A_v = \{S_v > \max_{u \in \mathcal{D}(v)} S_u\}$) and
     `weightedDomSetEvent` ($E_{\mathrm{dom}} = \bigcap_{l=1}^k A_{v_l}$),
   - `weightedDomDegree` ($d(v) = 1 + \#\mathcal{D}(v)$) and `weightedDomIndepProb`
     ($p_{\mathrm{dom}} = \prod_{l=1}^k d(v_l)^{-1}$),
   - `cumulDomNeighborhood` ($\mathcal{C}(v_l) = \bigcup_{j=1}^l \mathcal{D}(v_j)$) and
     `cumulDomDegree` ($c(v_l) = 1 + \#\mathcal{C}(v_l)$),
   - `IsWeaklyNestedDom` (weakly nested domination neighborhoods, Eq. (2.1)),
     `IsStronglyNestedDom` (strictly nested domination neighborhoods), and
     `IsPairwiseWeaklyNestedDom` (pairwise weakly nested neighborhoods),
   - `weightedDomCount` ($R_{\mathrm{tot}} = \sum_{l=1}^k \mathbf{1}_{A_{v_l}}$).
2. **CDF power integrals and single-vertex record probabilities (Eq. (2.5))**:
   - `cdf_zero_of_measure_Iic_eq_zero` and `integral_Ioo_cdf_pow`: for an atomless probability
     law $\nu$ supported on $(0, \infty)$, $\int_{(0, x)} F(y)^{m-1}\,d\nu(y) = F(x)^m / m$,
   - `measureReal_forall_lt_and_lt`, `measureReal_forall_lt`, and
     `measureReal_weightedDomVertexEvent`: single-vertex record probabilities,
   - Independence disintegration helpers `measureReal_prod_mem_of_notMem`,
     `measureReal_prod_two_blocks_mem`, and `tendsto_measureReal_event_and_lt_nat`.

## Main declarations

- `weightedDomVertexEvent`, `weightedDomVertexEvent_def`, `mem_weightedDomVertexEvent_iff`
- `weightedDomSetEvent`, `weightedDomSetEvent_def`, `mem_weightedDomSetEvent_iff`
- `weightedDomDegree`, `weightedDomDegree_def`, `weightedDomIndepProb`, `weightedDomIndepProb_def`
- `cumulDomNeighborhood`, `cumulDomNeighborhood_def`, `mem_cumulDomNeighborhood_iff`,
  `cumulDomDegree`, `cumulDomDegree_def`
- `IsWeaklyNestedDom`, `isWeaklyNestedDom_def`, `IsStronglyNestedDom`,
  `isStronglyNestedDom_def`, `IsPairwiseWeaklyNestedDom`, `isPairwiseWeaklyNestedDom_def`
- `weightedDomCount`, `weightedDomCount_def`, `weightedDomCount_apply`
- `cdf_zero_of_measure_Iic_eq_zero`, `integral_Ioo_cdf_pow`, `measureReal_forall_lt_and_lt`,
  `measureReal_forall_lt`, `measureReal_weightedDomVertexEvent`

## Source correspondence

Corresponds to Section 2 (lines 224–295) of `main.tex`.
-/

namespace Papers.arxiv_2301_05385

open scoped ENNReal MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory Set Finset

public section

/-! ### 1. Definitions and Combinatorial Nestedness Properties -/

/-- Event `A_v` that vertex `v` is a weighted dominating vertex, i.e., its weight strictly exceeds
the weight of every vertex in its domination neighborhood `D v`. -/
@[expose, nolint defsWithUnderscore]
def weightedDomVertexEvent {V Ω : Type*} (S : V → Ω → ℝ) (D : V → Finset V) (v : V) :
    Set Ω :=
  {ω | ∀ u ∈ D v, S u ω < S v ω}

/-- Definitional expansion of `weightedDomVertexEvent`. -/
theorem weightedDomVertexEvent_def {V Ω : Type*} (S : V → Ω → ℝ) (D : V → Finset V) (v : V) :
    weightedDomVertexEvent S D v = {ω | ∀ u ∈ D v, S u ω < S v ω} :=
  rfl

@[simp, grind =]
theorem mem_weightedDomVertexEvent_iff {V Ω : Type*} (S : V → Ω → ℝ) (D : V → Finset V)
    (v : V) (ω : Ω) :
    ω ∈ weightedDomVertexEvent S D v ↔ ∀ u ∈ D v, S u ω < S v ω :=
  Iff.rfl

/-- Event `E_dom` that every vertex in the sequence `v : Fin k → V` is a weighted dominating
vertex. -/
@[expose, nolint defsWithUnderscore]
def weightedDomSetEvent {V Ω : Type*} {k : ℕ} (S : V → Ω → ℝ) (D : V → Finset V)
    (v : Fin k → V) : Set Ω :=
  ⋂ l : Fin k, weightedDomVertexEvent S D (v l)

/-- Definitional expansion of `weightedDomSetEvent`. -/
theorem weightedDomSetEvent_def {V Ω : Type*} {k : ℕ} (S : V → Ω → ℝ) (D : V → Finset V)
    (v : Fin k → V) :
    weightedDomSetEvent S D v = ⋂ l : Fin k, weightedDomVertexEvent S D (v l) :=
  rfl

@[simp, grind =]
theorem mem_weightedDomSetEvent_iff {V Ω : Type*} {k : ℕ} (S : V → Ω → ℝ) (D : V → Finset V)
    (v : Fin k → V) (ω : Ω) :
    ω ∈ weightedDomSetEvent S D v ↔ ∀ l : Fin k, ω ∈ weightedDomVertexEvent S D (v l) :=
  Set.mem_iInter

/-- Domination degree `d(v) = 1 + #D(v)` of vertex `v`. -/
@[expose, nolint defsWithUnderscore]
def weightedDomDegree {V : Type*} (D : V → Finset V) (v : V) : ℕ :=
  1 + (D v).card

/-- Definitional expansion of `weightedDomDegree`. -/
theorem weightedDomDegree_def {V : Type*} (D : V → Finset V) (v : V) :
    weightedDomDegree D v = 1 + (D v).card :=
  rfl

/-- Every vertex has domination degree at least `1`. -/
theorem one_le_weightedDomDegree {V : Type*} (D : V → Finset V) (v : V) :
    1 ≤ weightedDomDegree D v :=
  Nat.le_add_right 1 _

/-- Every vertex has strictly positive domination degree. -/
theorem weightedDomDegree_pos {V : Type*} (D : V → Finset V) (v : V) :
    0 < weightedDomDegree D v :=
  Nat.zero_lt_of_lt (one_le_weightedDomDegree D v)

/-- Benchmark independent domination probability `p_dom = ∏_{l=1}^k d(v_l)^{-1}`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedDomIndepProb {V : Type*} {k : ℕ} (D : V → Finset V)
    (v : Fin k → V) : ℝ :=
  ∏ l : Fin k, ((weightedDomDegree D (v l) : ℝ))⁻¹

/-- Definitional expansion of `weightedDomIndepProb`. -/
theorem weightedDomIndepProb_def {V : Type*} {k : ℕ} (D : V → Finset V) (v : Fin k → V) :
    weightedDomIndepProb D v = ∏ l : Fin k, ((weightedDomDegree D (v l) : ℝ))⁻¹ :=
  rfl

/-- Cumulative domination neighborhood `C(v_l) = ⋃_{j ≤ l} D(v_j)`. -/
@[expose, nolint defsWithUnderscore]
def cumulDomNeighborhood {V : Type*} [DecidableEq V] {k : ℕ} (D : V → Finset V)
    (v : Fin k → V) (l : Fin k) : Finset V :=
  (Finset.univ.filter (· ≤ l)).biUnion (fun j ↦ D (v j))

/-- Definitional expansion of `cumulDomNeighborhood`. -/
theorem cumulDomNeighborhood_def {V : Type*} [DecidableEq V] {k : ℕ} (D : V → Finset V)
    (v : Fin k → V) (l : Fin k) :
    cumulDomNeighborhood D v l = (Finset.univ.filter (· ≤ l)).biUnion (fun j ↦ D (v j)) :=
  rfl

@[simp, grind =]
theorem mem_cumulDomNeighborhood_iff {V : Type*} [DecidableEq V] {k : ℕ} (D : V → Finset V)
    (v : Fin k → V) (l : Fin k) (u : V) :
    u ∈ cumulDomNeighborhood D v l ↔ ∃ j ≤ l, u ∈ D (v j) := by
  simp [cumulDomNeighborhood]

/-- Each prefix neighborhood `D(v_j)` (`j ≤ l`) is contained in `C(v_l)`. -/
theorem subset_cumulDomNeighborhood {V : Type*} [DecidableEq V] {k : ℕ} (D : V → Finset V)
    (v : Fin k → V) {j l : Fin k} (hjl : j ≤ l) :
    D (v j) ⊆ cumulDomNeighborhood D v l :=
  fun _ hu ↦ (mem_cumulDomNeighborhood_iff D v l _).mpr ⟨j, hjl, hu⟩

/-- Monotonicity of cumulative domination neighborhoods in the index. -/
theorem cumulDomNeighborhood_mono {V : Type*} [DecidableEq V] {k : ℕ} (D : V → Finset V)
    (v : Fin k → V) {i j : Fin k} (hij : i ≤ j) :
    cumulDomNeighborhood D v i ⊆ cumulDomNeighborhood D v j := by
  intro u hu
  obtain ⟨r, hri, hur⟩ := (mem_cumulDomNeighborhood_iff D v i u).mp hu
  exact (mem_cumulDomNeighborhood_iff D v j u).mpr ⟨r, le_trans hri hij, hur⟩

/-- The initial cumulative neighborhood `C(v_0)` equals `D(v_0)`. -/
theorem cumulDomNeighborhood_zero {V : Type*} [DecidableEq V] {k : ℕ} (D : V → Finset V)
    (v : Fin k → V) (hk : 0 < k) :
    cumulDomNeighborhood D v ⟨0, hk⟩ = D (v ⟨0, hk⟩) := by
  ext u
  simp only [mem_cumulDomNeighborhood_iff, Fin.le_iff_val_le_val, nonpos_iff_eq_zero]
  constructor
  · rintro ⟨j, hj, hu⟩
    have hj0 : j = ⟨0, hk⟩ := Fin.ext hj
    simpa [hj0] using hu
  · intro hu
    exact ⟨⟨0, hk⟩, rfl, hu⟩

/-- Inductive step `C(v_{l+1}) = C(v_l) ∪ D(v_{l+1})` for cumulative domination neighborhoods. -/
theorem cumulDomNeighborhood_succ {V : Type*} [DecidableEq V] {k : ℕ} (D : V → Finset V)
    (v : Fin k → V) (l : ℕ) (hl : l + 1 < k) :
    cumulDomNeighborhood D v ⟨l + 1, hl⟩ =
      cumulDomNeighborhood D v ⟨l, Nat.lt_of_succ_lt hl⟩ ∪ D (v ⟨l + 1, hl⟩) := by
  ext u
  simp only [mem_cumulDomNeighborhood_iff, Finset.mem_union, Fin.le_iff_val_le_val]
  constructor
  · rintro ⟨j, hj, hu⟩
    rcases Nat.of_le_succ hj with hjl | hjeq
    · exact Or.inl ⟨j, hjl, hu⟩
    · have hj1 : j = ⟨l + 1, hl⟩ := Fin.ext hjeq
      exact Or.inr (hj1 ▸ hu)
  · rintro (⟨j, hjl, hu⟩ | hu)
    · exact ⟨j, Nat.le_succ_of_le hjl, hu⟩
    · exact ⟨⟨l + 1, hl⟩, le_rfl, hu⟩

/-- Cumulative domination degree `c(v_l) = 1 + #C(v_l)`. -/
@[expose, nolint defsWithUnderscore]
def cumulDomDegree {V : Type*} [DecidableEq V] {k : ℕ} (D : V → Finset V)
    (v : Fin k → V) (l : Fin k) : ℕ :=
  1 + (cumulDomNeighborhood D v l).card

/-- Definitional expansion of `cumulDomDegree`. -/
theorem cumulDomDegree_def {V : Type*} [DecidableEq V] {k : ℕ} (D : V → Finset V)
    (v : Fin k → V) (l : Fin k) :
    cumulDomDegree D v l = 1 + (cumulDomNeighborhood D v l).card :=
  rfl

/-- At index `0`, `cumulDomDegree` equals `weightedDomDegree`. -/
theorem cumulDomDegree_zero {V : Type*} [DecidableEq V] {k : ℕ} (D : V → Finset V)
    (v : Fin k → V) (hk : 0 < k) :
    cumulDomDegree D v ⟨0, hk⟩ = weightedDomDegree D (v ⟨0, hk⟩) := by
  simp [cumulDomDegree_def, weightedDomDegree_def, cumulDomNeighborhood_zero]

/-- `weightedDomDegree D (v l) ≤ cumulDomDegree D v l` at every index `l`. -/
theorem weightedDomDegree_le_cumulDomDegree {V : Type*} [DecidableEq V] {k : ℕ}
    (D : V → Finset V) (v : Fin k → V) (l : Fin k) :
    weightedDomDegree D (v l) ≤ cumulDomDegree D v l :=
  Nat.add_le_add_left (Finset.card_le_card (subset_cumulDomNeighborhood D v le_rfl)) 1

/-- Every cumulative domination degree is strictly positive. -/
theorem cumulDomDegree_pos {V : Type*} [DecidableEq V] {k : ℕ} (D : V → Finset V)
    (v : Fin k → V) (l : Fin k) :
    0 < cumulDomDegree D v l :=
  Nat.zero_lt_of_lt (le_trans (one_le_weightedDomDegree D (v l))
    (weightedDomDegree_le_cumulDomDegree D v l))

/-- Weakly nested domination condition (Eq. (2.1)): `v_k ∉ C(v_k)` and
`v_l ∈ D(v_{l+1}) \ C(v_l)` for all `1 ≤ l ≤ k - 1`. -/
@[expose, nolint defsWithUnderscore]
def IsWeaklyNestedDom {V : Type*} [DecidableEq V] {k : ℕ} (D : V → Finset V)
    (v : Fin k → V) : Prop :=
  (∀ hk : 0 < k,
    v ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ∉
      cumulDomNeighborhood D v ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) ∧
  ∀ (l : ℕ) (hl : l + 1 < k),
    v ⟨l, Nat.lt_of_succ_lt hl⟩ ∈
      D (v ⟨l + 1, hl⟩) \ cumulDomNeighborhood D v ⟨l, Nat.lt_of_succ_lt hl⟩

/-- Definitional characterization of `IsWeaklyNestedDom`. -/
theorem isWeaklyNestedDom_def {V : Type*} [DecidableEq V] {k : ℕ} (D : V → Finset V)
    (v : Fin k → V) :
    IsWeaklyNestedDom D v ↔
      (∀ hk : 0 < k,
        v ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ∉
          cumulDomNeighborhood D v ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) ∧
      ∀ (l : ℕ) (hl : l + 1 < k),
        v ⟨l, Nat.lt_of_succ_lt hl⟩ ∈
          D (v ⟨l + 1, hl⟩) \ cumulDomNeighborhood D v ⟨l, Nat.lt_of_succ_lt hl⟩ :=
  Iff.rfl

/-- Under weak nestedness, `v i ∉ C(v i)` for every `i : Fin k`. -/
theorem IsWeaklyNestedDom.notMem_cumulDomNeighborhood {V : Type*} [DecidableEq V] {k : ℕ}
    {D : V → Finset V} {v : Fin k → V} (hv : IsWeaklyNestedDom D v) (i : Fin k) :
    v i ∉ cumulDomNeighborhood D v i := by
  by_cases hi : i.val + 1 < k
  · exact (Finset.mem_sdiff.mp (hv.2 i.val hi)).2
  · have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
    have hieq : i = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    simpa [hieq] using hv.1 hk

/-- Under weak nestedness, `v i ∉ D(v i)` for every `i : Fin k`. -/
theorem IsWeaklyNestedDom.notMem_domNeighborhood {V : Type*} [DecidableEq V] {k : ℕ}
    {D : V → Finset V} {v : Fin k → V} (hv : IsWeaklyNestedDom D v) (i : Fin k) :
    v i ∉ D (v i) :=
  fun hmem ↦ hv.notMem_cumulDomNeighborhood i (subset_cumulDomNeighborhood D v le_rfl hmem)

/-- Under weak nestedness, every earlier vertex `v j` (`j ≤ r`) belongs to `{v r} ∪ C(v r)`. -/
theorem IsWeaklyNestedDom.mem_insert_cumulDomNeighborhood_of_le {V : Type*} [DecidableEq V]
    {k : ℕ} {D : V → Finset V} {v : Fin k → V} (hv : IsWeaklyNestedDom D v)
    {j r : Fin k} (hjr : j ≤ r) :
    v j ∈ insert (v r) (cumulDomNeighborhood D v r) := by
  rcases eq_or_lt_of_le hjr with rfl | hlt
  · exact Finset.mem_insert_self _ _
  · have hj_succ : j.val + 1 < k := lt_of_le_of_lt hlt r.isLt
    have hmem1 : v j ∈ D (v ⟨j.val + 1, hj_succ⟩) := (Finset.mem_sdiff.mp (hv.2 j.val hj_succ)).1
    have hle : (⟨j.val + 1, hj_succ⟩ : Fin k) ≤ r :=
      Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt)
    exact Finset.mem_insert_of_mem (subset_cumulDomNeighborhood D v hle hmem1)

/-- Under weak nestedness, the vertex sequence `v : Fin k → V` is injective. -/
theorem IsWeaklyNestedDom.injective {V : Type*} [DecidableEq V] {k : ℕ}
    {D : V → Finset V} {v : Fin k → V} (hv : IsWeaklyNestedDom D v) :
    Function.Injective v := by
  suffices hlt : ∀ i j : Fin k, i < j → v i ≠ v j by
    intro i j hij
    rcases lt_trichotomy i j with h1 | rfl | h2
    · exact absurd hij (hlt i j h1)
    · rfl
    · exact absurd hij.symm (hlt j i h2)
  intro i j hij heq
  have hi_succ : i.val + 1 < k := lt_of_le_of_lt hij j.isLt
  have hmem1 : v i ∈ D (v ⟨i.val + 1, hi_succ⟩) := (Finset.mem_sdiff.mp (hv.2 i.val hi_succ)).1
  have hle : (⟨i.val + 1, hi_succ⟩ : Fin k) ≤ j :=
    Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hij)
  exact hv.notMem_cumulDomNeighborhood j (heq ▸ subset_cumulDomNeighborhood D v hle hmem1)

/-- Strongly nested domination condition: `D(v_l) ⊂ D(v_{l+1})` strictly for all
`1 ≤ l ≤ k - 1`. -/
@[expose, nolint defsWithUnderscore]
def IsStronglyNestedDom {V : Type*} {k : ℕ} (D : V → Finset V) (v : Fin k → V) : Prop :=
  ∀ (l : ℕ) (hl : l + 1 < k),
    D (v ⟨l, Nat.lt_of_succ_lt hl⟩) ⊂ D (v ⟨l + 1, hl⟩)

/-- Definitional characterization of `IsStronglyNestedDom`. -/
theorem isStronglyNestedDom_def {V : Type*} {k : ℕ} (D : V → Finset V) (v : Fin k → V) :
    IsStronglyNestedDom D v ↔
      ∀ (l : ℕ) (hl : l + 1 < k),
        D (v ⟨l, Nat.lt_of_succ_lt hl⟩) ⊂ D (v ⟨l + 1, hl⟩) :=
  Iff.rfl

/-- Strong nestedness implies monotonicity `D(v i) ⊆ D(v j)` for `i ≤ j`. -/
theorem IsStronglyNestedDom.subset_of_le {V : Type*} {k : ℕ} {D : V → Finset V}
    {v : Fin k → V} (hv : IsStronglyNestedDom D v) {i j : Fin k} (hij : i ≤ j) :
    D (v i) ⊆ D (v j) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  have hij' : i ≤ j := hij
  induction j generalizing i with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij'
    subst hi0; exact Finset.Subset.rfl
  | succ m ih =>
    rcases Nat.of_le_succ hij' with him | rfl
    · exact Finset.Subset.trans (ih i hi (Nat.lt_of_succ_lt hj) him him) (hv m hj).1
    · exact Finset.Subset.rfl

/-- Under strong nestedness, cumulative neighborhoods collapse to `C(v l) = D(v l)`. -/
theorem IsStronglyNestedDom.cumulDomNeighborhood_eq {V : Type*} [DecidableEq V] {k : ℕ}
    {D : V → Finset V} {v : Fin k → V} (hv : IsStronglyNestedDom D v) (l : Fin k) :
    cumulDomNeighborhood D v l = D (v l) := by
  apply Finset.Subset.antisymm
  · intro u hu
    obtain ⟨j, hjl, huj⟩ := (mem_cumulDomNeighborhood_iff D v l u).mp hu
    exact hv.subset_of_le hjl huj
  · exact subset_cumulDomNeighborhood D v le_rfl

/-- Under strong nestedness, cumulative degrees coincide with `weightedDomDegree`. -/
theorem IsStronglyNestedDom.cumulDomDegree_eq {V : Type*} [DecidableEq V] {k : ℕ}
    {D : V → Finset V} {v : Fin k → V} (hv : IsStronglyNestedDom D v) (l : Fin k) :
    cumulDomDegree D v l = weightedDomDegree D (v l) := by
  simp [cumulDomDegree_def, weightedDomDegree_def, hv.cumulDomNeighborhood_eq]

/-- Pairwise weakly nested domination condition: `v_i ∈ D(v_j) \ D(v_i)` whenever `i < j`. -/
@[expose, nolint defsWithUnderscore]
def IsPairwiseWeaklyNestedDom {V : Type*} [DecidableEq V] {k : ℕ} (D : V → Finset V)
    (v : Fin k → V) : Prop :=
  ∀ i j : Fin k, i < j → v i ∈ D (v j) \ D (v i)

/-- Definitional characterization of `IsPairwiseWeaklyNestedDom`. -/
theorem isPairwiseWeaklyNestedDom_def {V : Type*} [DecidableEq V] {k : ℕ} (D : V → Finset V)
    (v : Fin k → V) :
    IsPairwiseWeaklyNestedDom D v ↔ ∀ i j : Fin k, i < j → v i ∈ D (v j) \ D (v i) :=
  Iff.rfl

/-- Weak nestedness combined with strong nestedness implies pairwise weak nestedness. -/
theorem IsStronglyNestedDom.isPairwiseWeaklyNestedDom {V : Type*} [DecidableEq V] {k : ℕ}
    {D : V → Finset V} {v : Fin k → V} (hw : IsWeaklyNestedDom D v)
    (hs : IsStronglyNestedDom D v) :
    IsPairwiseWeaklyNestedDom D v := by
  intro i j hij
  have hi_succ : i.val + 1 < k := lt_of_le_of_lt hij j.isLt
  have hmem_succ : v i ∈ D (v ⟨i.val + 1, hi_succ⟩) := (Finset.mem_sdiff.mp (hw.2 i.val hi_succ)).1
  have hle : (⟨i.val + 1, hi_succ⟩ : Fin k) ≤ j :=
    Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hij)
  refine Finset.mem_sdiff.mpr ⟨?_, hw.notMem_domNeighborhood i⟩
  exact hs.subset_of_le hle hmem_succ

/-- Total number `R_tot = ∑_{l=1}^k 1_{A_{v_l}}` of weighted dominating vertices in `v`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weightedDomCount {V Ω : Type*} {k : ℕ} (S : V → Ω → ℝ)
    (D : V → Finset V) (v : Fin k → V) (ω : Ω) : ℝ :=
  ∑ l : Fin k, (weightedDomVertexEvent S D (v l)).indicator (fun _ ↦ (1 : ℝ)) ω

/-- Definitional expansion of `weightedDomCount`. -/
theorem weightedDomCount_def {V Ω : Type*} {k : ℕ} (S : V → Ω → ℝ) (D : V → Finset V)
    (v : Fin k → V) :
    weightedDomCount S D v =
      fun ω ↦ ∑ l : Fin k,
        (weightedDomVertexEvent S D (v l)).indicator (fun _ ↦ (1 : ℝ)) ω :=
  rfl

@[simp, grind =]
theorem weightedDomCount_apply {V Ω : Type*} {k : ℕ} (S : V → Ω → ℝ) (D : V → Finset V)
    (v : Fin k → V) (ω : Ω) :
    weightedDomCount S D v ω =
      ∑ l : Fin k, (weightedDomVertexEvent S D (v l)).indicator (fun _ ↦ (1 : ℝ)) ω :=
  rfl

/-! ### 2. CDF Power Integral and Single-Vertex Record Probabilities -/

/-- If `ν` assigns zero mass to `(-∞, 0]`, then `cdf ν 0 = 0`. -/
theorem cdf_zero_of_measure_Iic_eq_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) :
    ProbabilityTheory.cdf ν 0 = 0 := by
  rw [ProbabilityTheory.cdf_eq_real, Measure.real, hν0, ENNReal.toReal_zero]

/-- For an atomless probability measure `ν` with `ν (-∞, 0] = 0`, `m ≥ 1`, and `x > 0`,
`∫ y in (0, x), (cdf ν y)^(m - 1) ∂ν = (cdf ν x)^m / m`. -/
theorem integral_Ioo_cdf_pow (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hν0 : ν (Set.Iic 0) = 0) {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    ∫ y in Set.Ioo 0 x, (ProbabilityTheory.cdf ν y) ^ (m - 1) ∂ν =
      (ProbabilityTheory.cdf ν x) ^ m / (m : ℝ) := by
  let F := ProbabilityTheory.cdf ν
  let B : Set ℝ := {y | F y ≤ F x}
  have hF_meas : Measurable F := (ProbabilityTheory.monotone_cdf ν).measurable
  have hB_meas : MeasurableSet B := hF_meas measurableSet_Iic
  have hIic_sub : Set.Iic x ⊆ B := fun _ hy ↦ ProbabilityTheory.monotone_cdf ν hy
  have hB_eq : ν B = ENNReal.ofReal (F x) := by
    rcases lt_or_eq_of_le (ProbabilityTheory.cdf_le_one ν x) with hlt | heq
    · exact MeasureTheory.Measure.cdf_sublevel_measure ν (F x) hlt
    · have hBuniv : B = Set.univ := Set.eq_univ_of_forall fun y ↦ by
        change F y ≤ F x; rw [heq]; exact ProbabilityTheory.cdf_le_one ν y
      rw [hBuniv, measure_univ, heq, ENNReal.ofReal_one]
  have hdiff1 : ν (B \ Set.Iic x) = 0 := by
    rw [measure_sdiff hIic_sub measurableSet_Iic.nullMeasurableSet (measure_ne_top ν _),
      hB_eq, ProbabilityTheory.ofReal_cdf, tsub_self]
  have hdiff2 : ν (B \ Set.Ioo 0 x) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_)
      (measure_union_null hdiff1 (measure_union_null hν0 (measure_singleton x)))
    rcases hy with ⟨hyB, hyIoo⟩
    by_cases hyx : y ≤ x
    · right
      by_cases hy0 : y ≤ 0
      · exact Or.inl hy0
      · push Not at hy0
        exact Or.inr (by by_contra hne; exact hyIoo ⟨hy0, lt_of_le_of_ne hyx hne⟩)
    · exact Or.inl ⟨hyB, hyx⟩
  have hae_set : (Set.Ioo 0 x : Set ℝ) =ᵐ[ν] B :=
    ae_eq_set.mpr ⟨measure_mono_null (fun _ hy ↦ absurd (hIic_sub (le_of_lt hy.1.2)) hy.2)
      measure_empty, hdiff2⟩
  have h_ind_meas : StronglyMeasurable
      ((Set.Iic (F x)).indicator (fun t : ℝ ↦ t ^ (m - 1))) :=
    (continuous_pow (m - 1)).stronglyMeasurable.indicator measurableSet_Iic
  have h0_le_Fx : 0 ≤ F x :=
    (cdf_zero_of_measure_Iic_eq_zero ν hν0).symm.trans_le (ProbabilityTheory.monotone_cdf ν hx.le)
  calc
    ∫ y in Set.Ioo 0 x, (F y) ^ (m - 1) ∂ν
      = ∫ y in B, (F y) ^ (m - 1) ∂ν := setIntegral_congr_set hae_set
    _ = ∫ y, (Set.Iic (F x)).indicator (fun t : ℝ ↦ t ^ (m - 1)) (F y) ∂ν :=
      (integral_indicator hB_meas).symm
    _ = ∫ t, (Set.Iic (F x)).indicator (fun t : ℝ ↦ t ^ (m - 1)) t ∂(Measure.map F ν) :=
      (integral_map hF_meas.aemeasurable h_ind_meas.aestronglyMeasurable).symm
    _ = ∫ t in Set.Icc (0 : ℝ) 1,
          (Set.Iic (F x)).indicator (fun t : ℝ ↦ t ^ (m - 1)) t ∂volume := by
      rw [MeasureTheory.Measure.cdf_map_eq_volume_restrict ν]
    _ = ∫ t in Set.Icc (0 : ℝ) 1 ∩ Set.Iic (F x), t ^ (m - 1) ∂volume :=
      setIntegral_indicator measurableSet_Iic
    _ = ∫ t in Set.Icc 0 (F x), t ^ (m - 1) ∂volume := by
      have h_inter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic (F x) = Set.Icc 0 (F x) := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
          fun h ↦ ⟨⟨h.1, le_trans h.2 (ProbabilityTheory.cdf_le_one ν x)⟩, h.2⟩⟩
      rw [h_inter]
    _ = ∫ t in (0 : ℝ)..(F x), t ^ (m - 1) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le h0_le_Fx]
    _ = ((F x) ^ ((m - 1) + 1) - 0 ^ ((m - 1) + 1)) / (((m - 1) + 1 : ℕ) : ℝ) := by
      simp [Nat.cast_add_one]
    _ = (F x) ^ m / (m : ℝ) := by
      rw [Nat.sub_add_cancel hm, zero_pow (Nat.ne_of_gt hm), sub_zero]

/-- Replacing `S` by `aemeasurable.mk` versions preserves `weightedDomVertexEvent` almost
everywhere. -/
theorem weightedDomVertexEvent_ae_eq_mk {V Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {S : V → Ω → ℝ} (hS_meas : ∀ u, AEMeasurable (S u) P) (D : V → Finset V) (v : V) :
    weightedDomVertexEvent S D v =ᵐ[P]
      weightedDomVertexEvent (fun u ↦ (hS_meas u).mk (S u)) D v := by
  classical
  let S' : V → Ω → ℝ := fun u ↦ (hS_meas u).mk (S u)
  have hall : ∀ᵐ ω ∂P, ∀ u ∈ insert v (D v), S u ω = S' u ω :=
    (Filter.eventually_all_finset (insert v (D v))).mpr fun u _ ↦ (hS_meas u).ae_eq_mk
  filter_upwards [hall] with ω hω
  have hvl : S v ω = S' v ω := hω v (Finset.mem_insert_self v (D v))
  simp only [mem_weightedDomVertexEvent_iff]
  exact ⟨fun h u hu ↦ by
      have hu' := hω u (Finset.mem_insert_of_mem hu)
      dsimp [S'] at hu' hvl
      rw [← hu', ← hvl]; exact h u hu,
    fun h u hu ↦ by
      have hu' := hω u (Finset.mem_insert_of_mem hu)
      dsimp [S'] at hu' hvl
      rw [hu', hvl]; exact h u hu⟩

/-- Measurability of `weightedDomVertexEvent` when each weight `S u` is measurable. -/
theorem measurableSet_weightedDomVertexEvent {V Ω : Type*} {mΩ : MeasurableSpace Ω}
    {S : V → Ω → ℝ} (hS_meas : ∀ u, Measurable (S u)) (D : V → Finset V) (v : V) :
    MeasurableSet (weightedDomVertexEvent S D v) := by
  have heq : weightedDomVertexEvent S D v = ⋂ u ∈ D v, {ω | S u ω < S v ω} := by ext ω; simp
  rw [heq]
  exact Finset.measurableSet_biInter _ fun u _ ↦ measurableSet_lt (hS_meas u) (hS_meas v)

private lemma measureReal_lt_const {V Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {S : V → Ω → ℝ} (hS_meas : ∀ u, Measurable (S u))
    (hS_dist : ∀ u, Measure.map (S u) P = ν) (u : V) (x : ℝ) :
    P.real {ω | S u ω < x} = ProbabilityTheory.cdf ν x := by
  have hpre : {ω | S u ω < x} = S u ⁻¹' Set.Iio x := rfl
  have hIio : ν (Set.Iio x) = ν (Set.Iic x) := by
    rw [← Set.Iic_sdiff_right, measure_sdiff_null (measure_singleton x)]
  rw [hpre, Measure.real, ← Measure.map_apply (hS_meas u) measurableSet_Iio, hS_dist u,
    hIio, ← measureReal_def, ProbabilityTheory.cdf_eq_real]

/-- Joint probability that `S u < y` for all `u ∈ U` under i.i.d. atomless weights with law `ν`. -/
theorem measureReal_forall_mem_lt {V Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {S : V → Ω → ℝ} (hS_indep : iIndepFun S P) (hS_meas : ∀ u, Measurable (S u))
    (hS_dist : ∀ u, Measure.map (S u) P = ν) (U : Finset V) (y : ℝ) :
    P.real {ω | ∀ u ∈ U, S u ω < y} = (ProbabilityTheory.cdf ν y) ^ U.card := by
  have hset : {ω | ∀ u ∈ U, S u ω < y} = ⋂ u ∈ U, {ω | S u ω < y} := by ext ω; simp
  rw [hset, measureReal_def, hS_indep.meas_biInter (S := U) (s := fun u ↦ {ω | S u ω < y})
    (fun u _ ↦ ⟨Set.Iio y, measurableSet_Iio, rfl⟩), ENNReal.toReal_prod]
  simp only [← measureReal_def, measureReal_lt_const hS_meas hS_dist, Finset.prod_const]

/-- Disintegration of a measurable event depending on `(S|_{I}, S w)` when `w ∉ I` under
independent identically distributed weights `S`. -/
theorem measureReal_prod_mem_of_notMem {V Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : V → Ω → ℝ} (hS_indep : iIndepFun S P) (hS_meas : ∀ u, Measurable (S u))
    (hS_dist : ∀ u, Measure.map (S u) P = ν)
    {I : Finset V} {w : V} (hwI : w ∉ I)
    {M : Set ((I → ℝ) × ℝ)} (hM : MeasurableSet M) :
    P.real {ω | ((fun u : I ↦ S u ω), S w ω) ∈ M} =
      ∫ y, P.real {ω | ((fun u : I ↦ S u ω), y) ∈ M} ∂ν := by
  classical
  have : IsProbabilityMeasure P := hS_indep.isProbabilityMeasure
  let πI : Ω → (I → ℝ) := fun ω u ↦ S u ω
  have hπI : Measurable πI := measurable_pi_iff.mpr fun u ↦ hS_meas u
  have hind_fin := hS_indep.indepFun_finset I {w} (Finset.disjoint_singleton_right.mpr hwI) hS_meas
  have hmap : Measure.map (fun ω ↦ (πI ω, S w ω)) P = (Measure.map πI P).prod ν := by
    have hind : IndepFun πI (S w) P := by
      have hw_mem : w ∈ ({w} : Finset V) := Finset.mem_singleton_self w
      exact hind_fin.comp measurable_id (measurable_pi_apply ⟨w, hw_mem⟩)
    rw [(indepFun_iff_map_prod_eq_prod_map_map hπI.aemeasurable (hS_meas w).aemeasurable).mp hind,
      hS_dist w]
  let μI := Measure.map πI P
  have : IsProbabilityMeasure μI :=
    ⟨by dsimp [μI]; rw [Measure.map_apply hπI MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let g : ℝ → ℝ := fun y ↦ μI.real ((fun ξ : I → ℝ ↦ (ξ, y)) ⁻¹' M)
  have hg_eq : ∀ y : ℝ, g y = P.real {ω | (πI ω, y) ∈ M} := by
    intro y
    have hsec : MeasurableSet ((fun ξ : I → ℝ ↦ (ξ, y)) ⁻¹' M) :=
      (measurable_id.prodMk measurable_const) hM
    simp only [g, μI, Measure.real, Measure.map_apply hπI hsec]
    rfl
  have hg_meas : Measurable g :=
    ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hM)
  have hg_nn : 0 ≤ᵐ[ν] g := Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hg_int : ∫ y, g y ∂ν = (∫⁻ y, ENNReal.ofReal (g y) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae hg_nn hg_meas.aestronglyMeasurable
  have hg_lint : ∫⁻ y, ENNReal.ofReal (g y) ∂ν = (μI.prod ν) M := by
    rw [MeasureTheory.Measure.prod_apply_symm hM]
    exact lintegral_congr fun y ↦ ENNReal.ofReal_toReal (measure_ne_top μI _)
  have hpre : {ω | (πI ω, S w ω) ∈ M} = (fun ω ↦ (πI ω, S w ω)) ⁻¹' M := rfl
  calc
    P.real {ω | (πI ω, S w ω) ∈ M}
      = ((Measure.map (fun ω ↦ (πI ω, S w ω)) P) M).toReal := by
        rw [hpre, Measure.real, Measure.map_apply (hπI.prodMk (hS_meas w)) hM]
    _ = ((μI.prod ν) M).toReal := by rw [hmap]
    _ = ∫ y, g y ∂ν := by rw [hg_int, hg_lint]
    _ = ∫ y, P.real {ω | (πI ω, y) ∈ M} ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall hg_eq)

/-- Two-block disintegration of a measurable event depending on `((S|_{I₀}, S|_{E₁}), S w)` when
`w ∉ I₀` and `w ∉ E₁`. -/
theorem measureReal_prod_two_blocks_mem {V Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S : V → Ω → ℝ} (hS_indep : iIndepFun S P) (hS_meas : ∀ u, Measurable (S u))
    (hS_dist : ∀ u, Measure.map (S u) P = ν)
    {I₀ E₁ : Finset V} {w : V} (hwI₀ : w ∉ I₀) (hwE₁ : w ∉ E₁)
    {M : Set (((I₀ → ℝ) × (E₁ → ℝ)) × ℝ)} (hM : MeasurableSet M) :
    P.real {ω | (((fun u : I₀ ↦ S u ω), (fun u : E₁ ↦ S u ω)), S w ω) ∈ M} =
      ∫ y, P.real {ω | (((fun u : I₀ ↦ S u ω), (fun u : E₁ ↦ S u ω)), y) ∈ M} ∂ν := by
  classical
  let I : Finset V := I₀ ∪ E₁
  have hwI : w ∉ I := by simp [I, hwI₀, hwE₁]
  let φ : (I → ℝ) → ((I₀ → ℝ) × (E₁ → ℝ)) := fun ξ ↦
    (fun u : I₀ ↦ ξ ⟨u.1, Finset.mem_union_left _ u.2⟩,
     fun u : E₁ ↦ ξ ⟨u.1, Finset.mem_union_right _ u.2⟩)
  have hφ : Measurable φ :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  let M' : Set ((I → ℝ) × ℝ) := {p | (φ p.1, p.2) ∈ M}
  have hM' : MeasurableSet M' := (hφ.comp measurable_fst).prodMk measurable_snd hM
  simpa [M', φ] using measureReal_prod_mem_of_notMem hS_indep hS_meas hS_dist hwI hM'

/-- Truncated event probabilities `P(E ∩ {f < n + 1})` converge to `P(E)` as `n → ∞`. -/
theorem tendsto_measureReal_event_and_lt_nat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (E : Set Ω) (f : Ω → ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ P.real (E ∩ {ω | f ω < (n : ℝ) + 1}))
      Filter.atTop (nhds (P.real E)) := by
  have hunion : (⋃ n : ℕ, E ∩ {ω | f ω < (n : ℝ) + 1}) = E := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hE, _⟩ ↦ hE, fun hE ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (f ω)
    exact ⟨n, hE, lt_trans hn (lt_add_one _)⟩
  have hmono : Monotone fun n : ℕ ↦ E ∩ {ω | f ω < (n : ℝ) + 1} := fun m n hmn ω ⟨hE, hlt⟩ ↦ by
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hlt ⊢
    exact ⟨hE, lt_of_lt_of_le hlt (add_le_add_left (Nat.cast_le.mpr hmn) 1)⟩
  have ht := MeasureTheory.tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hunion] at ht
  simpa [Function.comp_def, Measure.real] using
    (ENNReal.tendsto_toReal (measure_ne_top P E)).comp ht

/-- Measurable version of `measureReal_forall_lt_and_lt`. -/
theorem measureReal_forall_lt_and_lt_of_meas {V Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hν0 : ν (Set.Iic 0) = 0)
    {S : V → Ω → ℝ} (hS_indep : iIndepFun S P) (hS_meas : ∀ u, Measurable (S u))
    (hS_dist : ∀ u, Measure.map (S u) P = ν)
    {U : Finset V} {v : V} (hvU : v ∉ U) {x : ℝ} (hx : 0 < x) :
    P.real {ω | (∀ u ∈ U, S u ω < S v ω) ∧ S v ω < x} =
      (ProbabilityTheory.cdf ν x) ^ (U.card + 1) / ((U.card + 1 : ℕ) : ℝ) := by
  let M : Set ((U → ℝ) × ℝ) := {p | (∀ u : U, p.1 u < p.2) ∧ p.2 < x}
  have hM : MeasurableSet M := by
    have h1 : MeasurableSet {p : (U → ℝ) × ℝ | ∀ u : U, p.1 u < p.2} := by
      have heq : {p : (U → ℝ) × ℝ | ∀ u : U, p.1 u < p.2} =
          ⋂ u : U, {p : (U → ℝ) × ℝ | p.1 u < p.2} := by ext p; simp
      rw [heq]
      exact MeasurableSet.iInter fun u ↦
        measurableSet_lt ((measurable_pi_apply u).comp measurable_fst) measurable_snd
    exact h1.inter (measurableSet_lt measurable_snd measurable_const)
  have hdis : P.real {ω | (∀ u ∈ U, S u ω < S v ω) ∧ S v ω < x} =
      ∫ y, P.real {ω | ((fun u : U ↦ S u ω), y) ∈ M} ∂ν := by
    simpa [M] using measureReal_prod_mem_of_notMem hS_indep hS_meas hS_dist hvU hM
  have hy_eval : ∀ y : ℝ, P.real {ω | ((fun u : U ↦ S u ω), y) ∈ M} =
      (Set.Iio x).indicator (fun t ↦ (ProbabilityTheory.cdf ν t) ^ U.card) y := by
    intro y
    by_cases hyx : y < x
    · have hset : {ω | ((fun u : U ↦ S u ω), y) ∈ M} = {ω | ∀ u ∈ U, S u ω < y} := by
        ext ω; simp [M, hyx]
      rw [hset, Set.indicator_of_mem hyx, measureReal_forall_mem_lt hS_indep hS_meas hS_dist]
    · have hset : {ω | ((fun u : U ↦ S u ω), y) ∈ M} = ∅ := by ext ω; simp [M, hyx]
      rw [hset, Set.indicator_of_notMem hyx, measureReal_empty]
  have hae_Ioo : (Set.Iio x : Set ℝ) =ᵐ[ν] Set.Ioo 0 x :=
    ae_eq_set.mpr
      ⟨measure_mono_null (fun _ hy ↦ not_lt.mp fun hy0 ↦ hy.2 ⟨hy0, hy.1⟩) hν0,
       measure_mono_null (fun _ hy ↦ absurd hy.1.2 hy.2) measure_empty⟩
  calc
    P.real {ω | (∀ u ∈ U, S u ω < S v ω) ∧ S v ω < x}
      = ∫ y, (Set.Iio x).indicator (fun t ↦ (ProbabilityTheory.cdf ν t) ^ U.card) y ∂ν := by
        rw [hdis]; exact integral_congr_ae (Filter.Eventually.of_forall hy_eval)
    _ = ∫ y in Set.Iio x, (ProbabilityTheory.cdf ν y) ^ U.card ∂ν :=
        integral_indicator measurableSet_Iio
    _ = ∫ y in Set.Ioo 0 x, (ProbabilityTheory.cdf ν y) ^ U.card ∂ν :=
        setIntegral_congr_set hae_Ioo
    _ = (ProbabilityTheory.cdf ν x) ^ (U.card + 1) / ((U.card + 1 : ℕ) : ℝ) := by
        simpa using integral_Ioo_cdf_pow ν hν0 (m := U.card + 1) (Nat.le_add_left 1 _) hx

/-- Single-vertex record probability below threshold `x > 0`: for `v ∉ U`,
`P { (∀ u ∈ U, S_u < S_v) ∧ S_v < x } = F(x)^{#U + 1} / (#U + 1)`. -/
theorem measureReal_forall_lt_and_lt {V Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hν0 : ν (Set.Iic 0) = 0)
    {S : V → Ω → ℝ} (hS_indep : iIndepFun S P) (hS_meas : ∀ u, AEMeasurable (S u) P)
    (hS_dist : ∀ u, Measure.map (S u) P = ν)
    {U : Finset V} {v : V} (hvU : v ∉ U) {x : ℝ} (hx : 0 < x) :
    P.real {ω | (∀ u ∈ U, S u ω < S v ω) ∧ S v ω < x} =
      (ProbabilityTheory.cdf ν x) ^ (U.card + 1) / ((U.card + 1 : ℕ) : ℝ) := by
  classical
  let S' : V → Ω → ℝ := fun u ↦ (hS_meas u).mk (S u)
  have hS'_meas : ∀ u, Measurable (S' u) := fun u ↦ (hS_meas u).measurable_mk
  have hS'_ae : ∀ u, S u =ᵐ[P] S' u := fun u ↦ (hS_meas u).ae_eq_mk
  have hae : ({ω | (∀ u ∈ U, S u ω < S v ω) ∧ S v ω < x} : Set Ω) =ᵐ[P]
      {ω | (∀ u ∈ U, S' u ω < S' v ω) ∧ S' v ω < x} := by
    have hall : ∀ᵐ ω ∂P, ∀ u ∈ insert v U, S u ω = S' u ω :=
      (Filter.eventually_all_finset (insert v U)).mpr fun u _ ↦ hS'_ae u
    filter_upwards [hall] with ω hω
    have hv_eq : S v ω = S' v ω := hω v (Finset.mem_insert_self v U)
    exact ⟨fun ⟨h1, h2⟩ ↦
        ⟨fun u hu ↦ by rw [← hω u (Finset.mem_insert_of_mem hu), ← hv_eq]; exact h1 u hu,
          hv_eq ▸ h2⟩,
      fun ⟨h1, h2⟩ ↦
        ⟨fun u hu ↦ by rw [hω u (Finset.mem_insert_of_mem hu), hv_eq]; exact h1 u hu,
          hv_eq.symm ▸ h2⟩⟩
  rw [measureReal_congr hae]
  exact measureReal_forall_lt_and_lt_of_meas hν0 (hS_indep.congr hS'_ae) hS'_meas
    (fun u ↦ by rw [Measure.map_congr (hS'_ae u).symm, hS_dist u]) hvU hx

/-- Single-vertex record probability: for `v ∉ U`,
`P { ∀ u ∈ U, S_u < S_v } = (#U + 1)^{-1}`. -/
theorem measureReal_forall_lt {V Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hν0 : ν (Set.Iic 0) = 0)
    {S : V → Ω → ℝ} (hS_indep : iIndepFun S P) (hS_meas : ∀ u, AEMeasurable (S u) P)
    (hS_dist : ∀ u, Measure.map (S u) P = ν)
    {U : Finset V} {v : V} (hvU : v ∉ U) :
    P.real {ω | ∀ u ∈ U, S u ω < S v ω} = (((U.card + 1 : ℕ) : ℝ))⁻¹ := by
  have : IsProbabilityMeasure P := hS_indep.isProbabilityMeasure
  have ht1 := tendsto_measureReal_event_and_lt_nat
    (P := P) {ω | ∀ u ∈ U, S u ω < S v ω} (S v)
  have ht2 : Filter.Tendsto
      (fun n : ℕ ↦ (ProbabilityTheory.cdf ν ((n : ℝ) + 1)) ^ (U.card + 1) /
        ((U.card + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (((U.card + 1 : ℕ) : ℝ))⁻¹) := by
    have hnat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
    have hcdf := (ProbabilityTheory.tendsto_cdf_atTop ν).comp hnat
    simpa [Function.comp_def, one_div] using
      (hcdf.pow (U.card + 1)).div_const (((U.card + 1 : ℕ) : ℝ))
  have heq : (fun n : ℕ ↦ P.real ({ω | ∀ u ∈ U, S u ω < S v ω} ∩ {ω | S v ω < (n : ℝ) + 1})) =
      fun n : ℕ ↦ (ProbabilityTheory.cdf ν ((n : ℝ) + 1)) ^ (U.card + 1) /
        ((U.card + 1 : ℕ) : ℝ) := by
    ext n
    exact measureReal_forall_lt_and_lt hν0 hS_indep hS_meas hS_dist hvU (by positivity)
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Marginal record probability `P(A_v) = d(v)^{-1}` when `v ∉ D(v)`. -/
theorem measureReal_weightedDomVertexEvent {V Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hν0 : ν (Set.Iic 0) = 0)
    {S : V → Ω → ℝ} (hS_indep : iIndepFun S P) (hS_meas : ∀ u, AEMeasurable (S u) P)
    (hS_dist : ∀ u, Measure.map (S u) P = ν)
    {D : V → Finset V} {v : V} (hvD : v ∉ D v) :
    P.real (weightedDomVertexEvent S D v) = ((weightedDomDegree D v : ℝ))⁻¹ := by
  rw [weightedDomVertexEvent_def, weightedDomDegree_def, Nat.add_comm]
  exact measureReal_forall_lt hν0 hS_indep hS_meas hS_dist hvD

end

end Papers.arxiv_2301_05385
