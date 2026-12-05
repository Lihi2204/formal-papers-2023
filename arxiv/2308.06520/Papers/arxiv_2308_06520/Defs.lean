module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Sellier, "Parameterized
   Matroid-Constrained Maximum Coverage", arXiv:2308.06520, https://arxiv.org/abs/2308.06520.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Matroid.Union
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Minor.Restrict
public import Mathlib.Basic.ENNReal.Basic
public import PaperLib.Combinatorics.Matroid.Intersection
public import PaperLib.Combinatorics.Matroid.Rank

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Parameterized Matroid-Constrained Maximum Coverage

This module defines the fundamental mathematical objects of François Sellier's paper
*Parameterized Matroid-Constrained Maximum Coverage* (`arXiv:2308.06520`):

- matroid subset density (`density`, `def:density`, `main.tex:83-87`),
- `ρ`-Density-Balanced Subsets (`IsDBS`, `def:bounded-density`, `main.tex:91-94`),
- the `ρ`-fold matroid union `ρM` (`matroidUnionPow`, `def:matroid-union`, `main.tex:169-171`),
  reusing `Matroid.mulUnion` and bridging to `Cslib.Algorithms.Lean.Matroid.matroidUnion`,
- bounded-frequency coverage functions and weighted degrees (`HasBoundedFrequency`,
  `weightedDegree`, `IsApproxCoverageSol`, `IsMaxWeightIndep`), reusing
  `Cslib.Algorithms.Lean.Submodular.weightedCoverage` (`main.tex:148-150`, `main.tex:363-367`),
- Fixed-Parameter Tractable Approximation Schemes (`IsFPTAS`, `main.tex:162-164`),
- the contraction rank identity (`rk_contract_sdiff`, `prop:rank-contraction`, `main.tex:233-235`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Function
open scoped ENNReal Matroid

namespace Papers.arxiv_2308_06520

section Density

variable {α : Type*}

/-- The density `ρ_M(U) = |U| / rank_M(U)` of a subset `U` in a matroid `M` (`def:density`,
`main.tex:83-87`). In `ℝ≥0∞`, `0 / 0 = 0` assigns density `0` to the empty set, and `n / 0 = ⊤`
assigns density `+∞` to every finite nonempty set of rank `0`. -/
noncomputable def density (M : Matroid α) (U : Set α) : ℝ≥0∞ :=
  (U.ncard : ℝ≥0∞) / (M.rk U : ℝ≥0∞)

/-- The density of the empty set is `0`. -/
@[simp]
theorem density_empty (M : Matroid α) : density M ∅ = 0 := by
  simp [density]

/-- A finite nonempty subset of rank `0` has density `⊤` (`+∞`). -/
theorem density_eq_top_of_rk_eq_zero {M : Matroid α} {U : Set α}
    (hfin : U.Finite) (hne : U.Nonempty) (hrk : M.rk U = 0) :
    density M U = ⊤ := by
  have hncard : (U.ncard : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr ((Set.ncard_pos hfin).mpr hne).ne'
  rw [density, hrk, Nat.cast_zero, ENNReal.div_zero hncard]

/-- A finite subset has density `⊤` if and only if it is nonempty and has rank `0`. -/
theorem density_eq_top_iff {M : Matroid α} {U : Set α} (hfin : U.Finite) :
    density M U = ⊤ ↔ U.Nonempty ∧ M.rk U = 0 := by
  constructor
  · intro h
    by_cases hne : U.Nonempty
    · refine ⟨hne, ?_⟩
      by_contra hrk
      have hrk' : (M.rk U : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hrk
      have hlt : density M U < ⊤ :=
        ENNReal.div_lt_top (ENNReal.natCast_ne_top _) hrk'
      exact hlt.ne h
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, density_empty] at h
      exact absurd h ENNReal.zero_ne_top
  · rintro ⟨hne, hrk⟩
    exact density_eq_top_of_rk_eq_zero hfin hne hrk

/-- A finite subset has finite density if and only if it is empty or has positive rank. -/
theorem density_lt_top_iff {M : Matroid α} {U : Set α} (hfin : U.Finite) :
    density M U < ⊤ ↔ U = ∅ ∨ 0 < M.rk U := by
  rw [lt_top_iff_ne_top, ne_eq, density_eq_top_iff hfin]
  by_cases hU : U = ∅
  · subst hU; simp
  · have hne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hU
    simp [hne, hU, Nat.pos_iff_ne_zero]

/-- For a finite subset `U` and a finite bound `r : ℝ≥0∞` (`r ≠ ⊤`), `density M U ≤ r` holds iff
`|U| ≤ r * rank_M(U)` (assuming `U = ∅` or `0 < r`, or in particular for `r = (ρ : ℝ≥0∞)`). -/
theorem density_le_of_mul_le {M : Matroid α} {U : Set α} {r : ℝ≥0∞}
    (h : (U.ncard : ℝ≥0∞) ≤ r * (M.rk U : ℝ≥0∞)) :
    density M U ≤ r := by
  by_cases hU : U.ncard = 0
  · simp [density, hU]
  · have hrk : (M.rk U : ℝ≥0∞) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h
      exact hU (Nat.cast_eq_zero.mp (le_antisymm h bot_le))
    exact (ENNReal.div_le_iff hrk (ENNReal.natCast_ne_top _)).mpr h

/-- For a finite subset `U` and any `r : ℝ≥0∞`, `density M U ≤ r` implies
`|U| ≤ r * rank_M(U)`. -/
theorem mul_le_of_density_le {M : Matroid α} {U : Set α} (hfin : U.Finite) {r : ℝ≥0∞}
    (hr : r ≠ ⊤) (h : density M U ≤ r) :
    (U.ncard : ℝ≥0∞) ≤ r * (M.rk U : ℝ≥0∞) := by
  by_cases hU : U = ∅
  · simp [hU]
  · have hlt : density M U < ⊤ := lt_of_le_of_lt h (lt_top_iff_ne_top.mpr hr)
    have hrk : 0 < M.rk U := ((density_lt_top_iff hfin).mp hlt).resolve_left hU
    have hrk' : (M.rk U : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hrk.ne'
    exact (ENNReal.div_le_iff hrk' (ENNReal.natCast_ne_top _)).mp h

/-- For a finite subset `U` and any `ρ : ℕ`, `density M U ≤ ρ` if and only if
`|U| ≤ ρ * rank_M(U)`. -/
theorem density_le_natCast_iff {M : Matroid α} {U : Set α} (hfin : U.Finite) (ρ : ℕ) :
    density M U ≤ (ρ : ℝ≥0∞) ↔ U.ncard ≤ ρ * M.rk U := by
  constructor
  · intro h
    have hmul := mul_le_of_density_le hfin (ENNReal.natCast_ne_top ρ) h
    exact_mod_cast hmul
  · intro h
    refine density_le_of_mul_le ?_
    exact_mod_cast h

/-- For a finite subset `U` and positive `ρ : ℕ`, `density M U < ρ` holds iff `U = ∅` or
`0 < rank_M(U)` and `|U| < ρ * rank_M(U)`. -/
theorem density_lt_natCast_iff {M : Matroid α} {U : Set α} (hfin : U.Finite)
    {ρ : ℕ} (hρ : 0 < ρ) :
    density M U < (ρ : ℝ≥0∞) ↔ U = ∅ ∨ (0 < M.rk U ∧ U.ncard < ρ * M.rk U) := by
  constructor
  · intro h
    by_cases hU : U = ∅
    · exact Or.inl hU
    · have hlt : density M U < ⊤ := lt_trans h (ENNReal.natCast_lt_top ρ)
      have hrk : 0 < M.rk U := ((density_lt_top_iff hfin).mp hlt).resolve_left hU
      refine Or.inr ⟨hrk, ?_⟩
      have hrk' : (M.rk U : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hrk.ne'
      have hmul : (U.ncard : ℝ≥0∞) < (ρ : ℝ≥0∞) * (M.rk U : ℝ≥0∞) := by
        rwa [density, ENNReal.div_lt_iff (Or.inl hrk') (Or.inl (ENNReal.natCast_ne_top _))] at h
      exact_mod_cast hmul
  · rintro (rfl | ⟨hrk, hlt⟩)
    · simpa [density_empty] using (Nat.cast_pos (α := ℝ≥0∞)).mpr hρ
    · have hrk' : (M.rk U : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hrk.ne'
      rw [density, ENNReal.div_lt_iff (Or.inl hrk') (Or.inl (ENNReal.natCast_ne_top _))]
      exact_mod_cast hlt

/-- For a finite subset `U` and positive `ρ : ℕ`, `ρ ≤ density M U` holds iff `U` is nonempty and
`ρ * rank_M(U) ≤ |U|`. -/
theorem natCast_le_density_iff {M : Matroid α} {U : Set α} (hfin : U.Finite)
    {ρ : ℕ} (hρ : 0 < ρ) :
    (ρ : ℝ≥0∞) ≤ density M U ↔ U.Nonempty ∧ ρ * M.rk U ≤ U.ncard := by
  rw [← not_lt, density_lt_natCast_iff hfin hρ]
  push Not
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    by_cases hrk : M.rk U = 0
    · simp [hrk]
    · exact h (Nat.pos_of_ne_zero hrk)
  · rintro ⟨hne, h⟩
    exact ⟨hne, fun _ ↦ h⟩

/-- Every finite nonempty subset has density at least `1` (`main.tex:237`). -/
theorem one_le_density_of_nonempty {M : Matroid α} {U : Set α}
    (hfin : U.Finite) (hne : U.Nonempty) :
    1 ≤ density M U := by
  have h1 : ((1 : ℕ) : ℝ≥0∞) ≤ density M U :=
    (natCast_le_density_iff hfin Nat.one_pos).mpr ⟨hne, by simpa using M.rk_le_ncard hfin⟩
  simpa using h1

/-- For a finite subset `U` and `r : ℝ≥0∞` with `0 < r`, `r ≤ density M U` holds iff
`U` is nonempty and `r * rank_M(U) ≤ |U|`. -/
theorem le_density_iff {M : Matroid α} {U : Set α} (hfin : U.Finite) {r : ℝ≥0∞}
    (hr0 : 0 < r) :
    r ≤ density M U ↔ U.Nonempty ∧ r * (M.rk U : ℝ≥0∞) ≤ (U.ncard : ℝ≥0∞) := by
  constructor
  · intro h
    by_cases hU : U = ∅
    · subst hU
      rw [density_empty] at h
      exact absurd (lt_of_lt_of_le hr0 h) (lt_irrefl 0)
    · have hne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hU
      refine ⟨hne, ?_⟩
      by_cases hrk : M.rk U = 0
      · simp [hrk]
      · have hrk' : (M.rk U : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hrk
        exact (ENNReal.le_div_iff_mul_le (Or.inl hrk') (Or.inl (ENNReal.natCast_ne_top _))).mp h
  · rintro ⟨hne, hmul⟩
    by_cases hrk : M.rk U = 0
    · rw [density_eq_top_of_rk_eq_zero hfin hne hrk]
      exact le_top
    · have hrk' : (M.rk U : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hrk
      exact (ENNReal.le_div_iff_mul_le (Or.inl hrk') (Or.inl (ENNReal.natCast_ne_top _))).mpr hmul

/-- Density is antitone in the rank function: if `M₂.rk U ≤ M₁.rk U`, then
`density M₁ U ≤ density M₂ U`. -/
theorem density_le_of_rk_le {M₁ M₂ : Matroid α} {U : Set α} (h : M₂.rk U ≤ M₁.rk U) :
    density M₁ U ≤ density M₂ U :=
  ENNReal.div_le_div_left (Nat.cast_le.mpr h) _

/-- If `0 < M.rk U`, then `density M U * M.rk U = U.ncard` in `ℝ≥0∞`. -/
theorem density_mul_rk_eq_ncard {M : Matroid α} {U : Set α} (hrk : 0 < M.rk U) :
    density M U * (M.rk U : ℝ≥0∞) = (U.ncard : ℝ≥0∞) :=
  ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr hrk.ne') (ENNReal.natCast_ne_top _)

/-- Every nonloop singleton has density `1`. -/
theorem density_singleton_of_isNonloop {M : Matroid α} {v : α} (hv : M.IsNonloop v) :
    density M {v} = 1 := by
  have hrk : M.rk {v} = 1 := by
    rw [hv.indep.rk_eq_ncard, Set.ncard_singleton]
  simp [density, hrk]

/-- Density is preserved under restriction to a superset. -/
theorem density_restrict (M : Matroid α) {R U : Set α} (hUR : U ⊆ R) :
    density (M ↾ R) U = density M U := by
  simp [density, M.restrict_rk_eq hUR]

/-- Density of a finite nonempty subset of rank `r > 0` equals `r⁻¹ * |U|` in `ℝ≥0∞`. -/
theorem density_eq_natCast_iff {M : Matroid α} {U : Set α} (hfin : U.Finite)
    {ρ : ℕ} (hρ : 0 < ρ) :
    density M U = (ρ : ℝ≥0∞) ↔ U.Nonempty ∧ 0 < M.rk U ∧ U.ncard = ρ * M.rk U := by
  constructor
  · intro h
    have hle : U.ncard ≤ ρ * M.rk U := (density_le_natCast_iff hfin ρ).mp h.le
    have ⟨hne, hge⟩ := (natCast_le_density_iff hfin hρ).mp h.ge
    have hlt : density M U < ⊤ := h ▸ ENNReal.natCast_lt_top ρ
    have hrk : 0 < M.rk U := ((density_lt_top_iff hfin).mp hlt).resolve_left hne.ne_empty
    exact ⟨hne, hrk, le_antisymm hle hge⟩
  · rintro ⟨hne, _, hcard⟩
    exact le_antisymm
      ((density_le_natCast_iff hfin ρ).mpr hcard.le)
      ((natCast_le_density_iff hfin hρ).mpr ⟨hne, hcard.ge⟩)

/-- A subset `V' ⊆ M.E` is a `ρ`-Density-Balanced Subset (`ρ`-DBS) in `M` if `density M V' = ρ`
and `density M U ≤ ρ` for every `U ⊆ V'` (`def:bounded-density`, `main.tex:91-94`). -/
def IsDBS (M : Matroid α) (ρ : ℕ) (V' : Set α) : Prop :=
  V' ⊆ M.E ∧ density M V' = (ρ : ℝ≥0∞) ∧ ∀ U ⊆ V', density M U ≤ (ρ : ℝ≥0∞)

/-- Characterization of `IsDBS`. -/
theorem isDBS_iff {M : Matroid α} {ρ : ℕ} {V' : Set α} :
    IsDBS M ρ V' ↔
      V' ⊆ M.E ∧ density M V' = (ρ : ℝ≥0∞) ∧ ∀ U ⊆ V', density M U ≤ (ρ : ℝ≥0∞) :=
  Iff.rfl

theorem IsDBS.subset_ground {M : Matroid α} {ρ : ℕ} {V' : Set α} (h : IsDBS M ρ V') :
    V' ⊆ M.E := h.1

theorem IsDBS.density_eq {M : Matroid α} {ρ : ℕ} {V' : Set α} (h : IsDBS M ρ V') :
    density M V' = (ρ : ℝ≥0∞) := h.2.1

theorem IsDBS.density_le {M : Matroid α} {ρ : ℕ} {V' : Set α} (h : IsDBS M ρ V')
    {U : Set α} (hU : U ⊆ V') : density M U ≤ (ρ : ℝ≥0∞) := h.2.2 U hU

/-- Every `ρ`-DBS in a finite matroid is finite. -/
theorem IsDBS.finite {M : Matroid α} [M.Finite] {ρ : ℕ} {V' : Set α} (h : IsDBS M ρ V') :
    V'.Finite :=
  M.ground_finite.subset h.subset_ground

/-- For `ρ > 0`, every `ρ`-DBS in a finite matroid is nonempty. -/
theorem IsDBS.nonempty {M : Matroid α} [M.Finite] {ρ : ℕ} (hρ : 0 < ρ) {V' : Set α}
    (h : IsDBS M ρ V') : V'.Nonempty :=
  ((density_eq_natCast_iff h.finite hρ).mp h.density_eq).1

/-- For `ρ > 0`, every `ρ`-DBS in a finite matroid has positive rank. -/
theorem IsDBS.rk_pos {M : Matroid α} [M.Finite] {ρ : ℕ} (hρ : 0 < ρ) {V' : Set α}
    (h : IsDBS M ρ V') : 0 < M.rk V' :=
  ((density_eq_natCast_iff h.finite hρ).mp h.density_eq).2.1

/-- For `ρ > 0`, a `ρ`-DBS `V'` in a finite matroid has cardinality `ρ * rank_M(V')`. -/
theorem IsDBS.ncard_eq {M : Matroid α} [M.Finite] {ρ : ℕ} (hρ : 0 < ρ) {V' : Set α}
    (h : IsDBS M ρ V') : V'.ncard = ρ * M.rk V' :=
  ((density_eq_natCast_iff h.finite hρ).mp h.density_eq).2.2

/-- Every subset `U ⊆ V'` of a `ρ`-DBS satisfies `|U| ≤ ρ * rank_M(U)`. -/
theorem IsDBS.ncard_subset_le {M : Matroid α} [M.Finite] {ρ : ℕ} {V' : Set α}
    (h : IsDBS M ρ V') {U : Set α} (hU : U ⊆ V') : U.ncard ≤ ρ * M.rk U :=
  (density_le_natCast_iff (h.finite.subset hU) ρ).mp (h.density_le hU)

/-- Every element of a `ρ`-DBS in a finite matroid is a nonloop (`main.tex:592`). -/
theorem IsDBS.isNonloop {M : Matroid α} [M.Finite] {ρ : ℕ} {V' : Set α}
    (h : IsDBS M ρ V') {v : α} (hv : v ∈ V') : M.IsNonloop v := by
  have hsub : ({v} : Set α) ⊆ V' := Set.singleton_subset_iff.mpr hv
  have hcard : ({v} : Set α).ncard ≤ ρ * M.rk {v} := h.ncard_subset_le hsub
  rw [Set.ncard_singleton] at hcard
  have hrk : M.rk {v} ≠ 0 := by
    intro h0
    simp [h0] at hcard
  have hnotloop : ¬ M.IsLoop v := by
    intro hloop
    have h0 : M.eRk {v} = 0 := hloop.eRk_eq
    exact hrk (by simp [Matroid.rk_def, h0])
  exact (M.isLoop_or_isNonloop v (h.subset_ground hv)).resolve_left hnotloop

/-- Being a `ρ`-DBS is preserved under restriction to a superset inside `M.E`. -/
theorem isDBS_restrict_iff {M : Matroid α} {ρ : ℕ} {R V' : Set α}
    (hRE : R ⊆ M.E) (hV'R : V' ⊆ R) :
    IsDBS (M ↾ R) ρ V' ↔ IsDBS M ρ V' := by
  constructor
  · intro h
    refine ⟨hV'R.trans hRE, ?_, fun U hU ↦ ?_⟩
    · simpa [density_restrict M hV'R] using h.density_eq
    · simpa [density_restrict M (hU.trans hV'R)] using h.density_le hU
  · intro h
    refine ⟨by simpa using hV'R, ?_, fun U hU ↦ ?_⟩
    · rw [density_restrict M hV'R]
      exact h.density_eq
    · rw [density_restrict M (hU.trans hV'R)]
      exact h.density_le hU

end Density

section ContractionRank

variable {α : Type*}

/-- **Proposition (`prop:rank-contraction`, `main.tex:233-235`)**: for any finite matroid `M` and
subsets `A ⊆ B`, `rank_{M/A}(B \ A) = rank_M(B) - rank_M(A)`. -/
theorem rk_contract_sdiff (M : Matroid α) [M.Finite] {A B : Set α} (hAB : A ⊆ B) :
    (M ／ A).rk (B \ A) = M.rk B - M.rk A := by
  have hadd := M.contract_rk_add_rk_eq A (B \ A)
  rw [Set.sdiff_union_of_subset hAB] at hadd
  omega

/-- Auxiliary rank-additivity form of `prop:rank-contraction`: for `A ⊆ B`,
`rank_{M/A}(B \ A) + rank_M(A) = rank_M(B)`. -/
theorem rk_contract_sdiff_add_rk (M : Matroid α) [M.Finite] {A B : Set α} (hAB : A ⊆ B) :
    (M ／ A).rk (B \ A) + M.rk A = M.rk B := by
  have hadd := M.contract_rk_add_rk_eq A (B \ A)
  rwa [Set.sdiff_union_of_subset hAB] at hadd

end ContractionRank

section MatroidUnionPow

variable {α : Type*}

/-- The union `ρM` of `ρ` copies of a finite matroid `M` (`def:matroid-union`, `main.tex:169-171`),
defined via `Matroid.mulUnion`. -/
@[expose] noncomputable def matroidUnionPow (M : Matroid α) [M.Finite] (ρ : ℕ) : Matroid α :=
  M.mulUnion ρ

/-- The ground set of `ρM` is the ground set of `M`. -/
@[simp]
theorem matroidUnionPow_ground (M : Matroid α) [M.Finite] (ρ : ℕ) :
    (matroidUnionPow M ρ).E = M.E :=
  M.mulUnion_ground ρ

/-- `ρM` is a finite matroid whenever `M` is finite. -/
instance instFiniteMatroidUnionPow (M : Matroid α) [M.Finite] (ρ : ℕ) :
    (matroidUnionPow M ρ).Finite :=
  M.instFiniteMulUnion ρ

/-- A set is independent in `ρM` if and only if it can be partitioned into `ρ` pairwise disjoint
independent sets of `M` (`def:matroid-union`, `main.tex:170`). -/
theorem matroidUnionPow_indep_iff_pairwiseDisjoint (M : Matroid α) [M.Finite] {ρ : ℕ} {S : Set α} :
    (matroidUnionPow M ρ).Indep S ↔
      ∃ Is : Fin ρ → Set α, (∀ i, M.Indep (Is i)) ∧ Pairwise (Disjoint on Is) ∧ S = ⋃ i, Is i :=
  M.mulUnion_indep_iff_pairwiseDisjoint

/-- A set is independent in `ρM` if and only if it is a union of `ρ` independent sets of `M`. -/
theorem matroidUnionPow_indep_iff (M : Matroid α) [M.Finite] {ρ : ℕ} {S : Set α} :
    (matroidUnionPow M ρ).Indep S ↔
      ∃ Is : Fin ρ → Set α, (∀ i, M.Indep (Is i)) ∧ S = ⋃ i, Is i :=
  M.mulUnion_indep_iff

/-- Bridge to `Cslib.Algorithms.Lean.Matroid.matroidUnion`: for `0 < ρ`, `matroidUnionPow M ρ`
coincides with the `CslibFrontier` `ρ`-fold matroid union. -/
theorem matroidUnionPow_eq_cslib_matroidUnion (M : Matroid α) [M.Finite] {ρ : ℕ} (hρ : 0 < ρ) :
    matroidUnionPow M ρ = Cslib.Algorithms.Lean.Matroid.matroidUnion (fun _ : Fin ρ ↦ M) := by
  have : Nonempty (Fin ρ) := ⟨⟨0, hρ⟩⟩
  refine Matroid.ext_indep ?_ fun I _ ↦ ?_
  · rw [matroidUnionPow_ground, Cslib.Algorithms.Lean.Matroid.matroidUnion_ground, Set.iUnion_const]
  · rw [matroidUnionPow_indep_iff, Cslib.Algorithms.Lean.Matroid.matroidUnion_indep_iff]
    rfl

/-- The rank of `ρM` is at most `ρ` times the rank of `M` (`main.tex:173`). -/
theorem matroidUnionPow_rank_le (M : Matroid α) [M.Finite] (ρ : ℕ) :
    (matroidUnionPow M ρ).rank ≤ ρ * M.rank := by
  obtain ⟨B, hB⟩ := (matroidUnionPow M ρ).exists_isBase
  rw [← hB.ncard_eq_rank]
  obtain ⟨Is, hIs, hdisj, hEq⟩ := (matroidUnionPow_indep_iff_pairwiseDisjoint M).mp hB.indep
  rw [hEq, Set.ncard_iUnion_of_finite (fun i ↦ (hIs i).finite) hdisj, finsum_eq_sum_of_fintype]
  calc ∑ i : Fin ρ, (Is i).ncard
      ≤ ∑ _ : Fin ρ, M.rank := Finset.sum_le_sum fun i _ ↦ by
        rw [← (hIs i).rk_eq_ncard]; exact M.rk_le_rank (Is i)
    _ = ρ * M.rank := by simp

/-- Every independent set of `ρM` has cardinality at most `ρ * rank(M)`. -/
theorem matroidUnionPow_indep_ncard_le (M : Matroid α) [M.Finite] {ρ : ℕ} {S : Set α}
    (hS : (matroidUnionPow M ρ).Indep S) :
    S.ncard ≤ ρ * M.rank := by
  calc S.ncard = (matroidUnionPow M ρ).rk S := hS.rk_eq_ncard.symm
    _ ≤ (matroidUnionPow M ρ).rank := (matroidUnionPow M ρ).rk_le_rank S
    _ ≤ ρ * M.rank := matroidUnionPow_rank_le M ρ

end MatroidUnionPow

section Coverage

variable {α U : Type*}

/-- The weighted coverage function `f(S) = ∑ u ∈ ⋃_{v ∈ S} cover v, w u` (`main.tex:148`),
directly reusing `Cslib.Algorithms.Lean.Submodular.weightedCoverage`. -/
abbrev coverageVal [DecidableEq U] (cover : α → Finset U) (w : U → ℝ) (S : Finset α) : ℝ :=
  Cslib.Algorithms.Lean.Submodular.weightedCoverage cover w S

/-- Sum formula for `coverageVal`. -/
theorem coverageVal_eq_sum [DecidableEq U] (cover : α → Finset U) (w : U → ℝ) (S : Finset α) :
    coverageVal cover w S = ∑ u ∈ S.biUnion cover, w u := by
  rfl

/-- `coverageVal` of the empty set is zero. -/
theorem coverageVal_empty [DecidableEq U] (cover : α → Finset U) (w : U → ℝ) :
    coverageVal cover w ∅ = 0 := by
  simp [coverageVal, Cslib.Algorithms.Lean.Submodular.weightedCoverage]

/-- The weighted degree `deg_w(v) = f({v}) = ∑ u ∈ cover v, w u` of an element `v`
(`main.tex:178`, `main.tex:363`). -/
@[expose] def weightedDegree [DecidableEq U] (cover : α → Finset U) (w : U → ℝ) (v : α) : ℝ :=
  coverageVal cover w {v}

/-- `coverageVal` on a singleton `{v}` equals `weightedDegree`. -/
theorem coverageVal_singleton [DecidableEq U] (cover : α → Finset U) (w : U → ℝ) (v : α) :
    coverageVal cover w {v} = weightedDegree cover w v := by
  rfl

/-- `weightedDegree cover w v` equals `∑ u ∈ cover v, w u`. -/
theorem weightedDegree_eq_sum [DecidableEq U] (cover : α → Finset U) (w : U → ℝ) (v : α) :
    weightedDegree cover w v = ∑ u ∈ cover v, w u := by
  simp [weightedDegree, coverageVal, Cslib.Algorithms.Lean.Submodular.weightedCoverage]

/-- Nonnegative weights induce nonnegative weighted degrees. -/
theorem weightedDegree_nonneg [DecidableEq U] (cover : α → Finset U) {w : U → ℝ}
    (hw : ∀ u, 0 ≤ w u) (v : α) :
    0 ≤ weightedDegree cover w v := by
  rw [weightedDegree_eq_sum]
  exact Finset.sum_nonneg fun u _ ↦ hw u

/-- Nonnegative weights induce nonnegative coverage values. -/
theorem coverageVal_nonneg [DecidableEq U] (cover : α → Finset U) {w : U → ℝ}
    (hw : ∀ u, 0 ≤ w u) (S : Finset α) :
    0 ≤ coverageVal cover w S :=
  Finset.sum_nonneg fun u _ ↦ hw u

/-- Coverage value is bounded above by the sum of weighted degrees (`main.tex:515-516`). -/
theorem coverageVal_le_sum_weightedDegree [DecidableEq U] (cover : α → Finset U) {w : U → ℝ}
    (hw : ∀ u, 0 ≤ w u) (S : Finset α) :
    coverageVal cover w S ≤ ∑ v ∈ S, weightedDegree cover w v := by
  classical
  induction S using Finset.induction with
  | empty => simp [coverageVal, Cslib.Algorithms.Lean.Submodular.weightedCoverage]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsub := Cslib.Algorithms.Lean.Submodular.isSubmodular_weightedCoverage cover hw {a} s
    have h0 : 0 ≤ coverageVal cover w ({a} ∩ s) := coverageVal_nonneg cover hw _
    have hunion : ({a} ∪ s : Finset α) = insert a s := Finset.singleton_union a s
    rw [hunion] at hsub
    have hdeg : weightedDegree cover w a = coverageVal cover w {a} := rfl
    linarith

/-- Inclusion-exclusion for coverage of a union:
`f(A ∪ B) = f(A) + f(B) - w(E(A, B))` (`main.tex:480`). -/
theorem coverageVal_union_eq [DecidableEq α] [DecidableEq U]
    (cover : α → Finset U) (w : U → ℝ) (A B : Finset α) :
    coverageVal cover w (A ∪ B) =
      coverageVal cover w A + coverageVal cover w B -
        ∑ u ∈ A.biUnion cover ∩ B.biUnion cover, w u := by
  simp only [coverageVal, Cslib.Algorithms.Lean.Submodular.weightedCoverage, Finset.union_biUnion]
  have h := Finset.sum_union_inter (s₁ := A.biUnion cover) (s₂ := B.biUnion cover) (f := w)
  linarith

/-- A coverage family `cover : α → Finset U` has bounded frequency `μ` on a finite ground set `V`
if every element `u : U` belongs to `cover v` for at most `μ` elements `v ∈ V` (`main.tex:150`). -/
def HasBoundedFrequency [DecidableEq U] (V : Finset α) (cover : α → Finset U) (μ : ℕ) : Prop :=
  ∀ u : U, (V.filter fun v ↦ u ∈ cover v).card ≤ μ

/-- Characterization of `HasBoundedFrequency`. -/
theorem hasBoundedFrequency_iff [DecidableEq U] (V : Finset α) (cover : α → Finset U) (μ : ℕ) :
    HasBoundedFrequency V cover μ ↔ ∀ u : U, (V.filter fun v ↦ u ∈ cover v).card ≤ μ :=
  Iff.rfl

/-- Hypergraph equivalence (`main.tex:363-364`): given a finite hypergraph `E : Finset (Finset α)`
on vertices `V` with edge weights `w : Finset α → ℝ`, defining `cover v = E.filter (v ∈ ·)` makes
`coverageVal cover w S` equal the total weight of hyperedges meeting `S`. -/
theorem coverageVal_hypergraph_eq [DecidableEq α] (E : Finset (Finset α)) (w : Finset α → ℝ)
    (S : Finset α) :
    coverageVal (fun v ↦ E.filter (v ∈ ·)) w S =
      ∑ e ∈ E.filter (fun e ↦ (e ∩ S).Nonempty), w e := by
  simp only [coverageVal, Cslib.Algorithms.Lean.Submodular.weightedCoverage]
  congr 1
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.Nonempty, Finset.mem_inter]
  constructor
  · rintro ⟨v, hvS, heE, hve⟩
    exact ⟨heE, v, hve, hvS⟩
  · rintro ⟨heE, v, hve, hvS⟩
    exact ⟨v, hvS, heE, hve⟩

/-- Under the hypergraph correspondence, bounded frequency `μ` on `V` is equivalent to every
hyperedge `e ∈ E` having at most `μ` vertices in `V` (`main.tex:363`). -/
theorem hasBoundedFrequency_hypergraph_iff [DecidableEq α]
    (V : Finset α) (E : Finset (Finset α)) (μ : ℕ) :
    HasBoundedFrequency V (fun v ↦ E.filter (v ∈ ·)) μ ↔
      ∀ e ∈ E, (V ∩ e).card ≤ μ := by
  constructor
  · intro h e he
    have heq : V ∩ e = V.filter (fun v ↦ e ∈ E.filter (v ∈ ·)) := by
      ext v; simp [he]
    rw [heq]
    exact h e
  · intro h e
    by_cases he : e ∈ E
    · have heq : V.filter (fun v ↦ e ∈ E.filter (v ∈ ·)) = V ∩ e := by
        ext v; simp [he]
      rw [heq]
      exact h e he
    · have hemp : V.filter (fun v ↦ e ∈ E.filter (v ∈ ·)) = ∅ := by
        ext v; simp [he]
      rw [hemp]
      simp

/-- A finite subset `V'` is a maximum-weight independent set in `M` with respect to `w` if it is
independent in `M` and maximizes `∑ v ∈ I, w v` over all finite `M`-independent sets `I`
(`main.tex:178`, `main.tex:549`). -/
def IsMaxWeightIndep (M : Matroid α) (w : α → ℝ) (V' : Finset α) : Prop :=
  M.Indep (V' : Set α) ∧ ∀ I : Finset α, M.Indep (I : Set α) → ∑ v ∈ I, w v ≤ ∑ v ∈ V', w v

/-- Characterization of `IsMaxWeightIndep`. -/
theorem isMaxWeightIndep_iff {M : Matroid α} {w : α → ℝ} {V' : Finset α} :
    IsMaxWeightIndep M w V' ↔
      M.Indep (V' : Set α) ∧ ∀ I : Finset α, M.Indep (I : Set α) → ∑ v ∈ I, w v ≤ ∑ v ∈ V', w v :=
  Iff.rfl

/-- A finite subset `S` is a `c`-approximate solution of the matroid-constrained maximum coverage
problem if `S` is independent in `M` and `c * f(O) ≤ f(S)` for every finite `M`-independent set `O`
(`main.tex:178-179`). -/
def IsApproxCoverageSol [DecidableEq U] (M : Matroid α) (cover : α → Finset U) (w : U → ℝ)
    (c : ℝ) (S : Finset α) : Prop :=
  M.Indep (S : Set α) ∧
    ∀ O : Finset α, M.Indep (O : Set α) → c * coverageVal cover w O ≤ coverageVal cover w S

/-- Characterization of `IsApproxCoverageSol`. -/
theorem isApproxCoverageSol_iff [DecidableEq U] {M : Matroid α} {cover : α → Finset U}
    {w : U → ℝ} {c : ℝ} {S : Finset α} :
    IsApproxCoverageSol M cover w c S ↔
      M.Indep (S : Set α) ∧
        ∀ O : Finset α, M.Indep (O : Set α) → c * coverageVal cover w O ≤ coverageVal cover w S :=
  Iff.rfl

/-- Definition of a Fixed-Parameter Tractable Approximation Scheme (FPT-AS) (`main.tex:162-164`,
Marx 2008): given a parameterized maximization problem with instances `I`, instance size `size`,
parameter `κ : I → ℕ`, feasibility predicate `Feasible`, and objective `obj`, an algorithm
`alg : ℚ → I → S` with step/cost function `cost : ℚ → I → ℕ` is an FPT-AS if there exist a
polynomial exponent `d : ℕ` and a bound `g : ℚ → ℕ → ℕ` such that for every `ε : ℚ` with `0 < ε`
and every instance `x : I`, `alg ε x` is feasible, achieves a `(1 - ε)`-approximation, and runs in
cost at most `g ε (κ x) * (size x + 1) ^ d`. -/
structure IsFPTAS {I S : Type*} (size : I → ℕ) (κ : I → ℕ)
    (Feasible : I → S → Prop) (obj : I → S → ℝ)
    (alg : ℚ → I → S) (cost : ℚ → I → ℕ) : Prop where
  /-- Feasibility of the returned solution for every `ε > 0` and every instance `x`. -/
  feasible : ∀ {ε : ℚ}, 0 < ε → ∀ x : I, Feasible x (alg ε x)
  /-- `(1 - ε)`-approximation guarantee against every feasible solution. -/
  approx : ∀ {ε : ℚ}, 0 < ε → ∀ x : I, ∀ s : S,
    Feasible x s → (1 - (ε : ℝ)) * obj x s ≤ obj x (alg ε x)
  /-- FPT running-time bound `g(ε, κ(x)) * (|x| + 1)^d`. -/
  time_bound : ∃ (g : ℚ → ℕ → ℕ) (d : ℕ), ∀ {ε : ℚ}, 0 < ε → ∀ x : I,
    cost ε x ≤ g ε (κ x) * (size x + 1) ^ d

end Coverage

end Papers.arxiv_2308_06520
