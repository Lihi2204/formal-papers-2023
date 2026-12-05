module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andoni Zozaya, "A remark on Ado's Theorem
   for principal ideal domains", arXiv:2310.09867, https://arxiv.org/abs/2310.09867. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2310_09867.BurdeBound
public import Papers.arxiv_2310_09867.Preliminaries
public import TauCeti.Algebra.Lie.UniversalEnveloping.Derivation.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Weighted.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Weighted.Basis
public import TauCeti.RepresentationTheory.Lie.NilpotentFaithful

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Lie.Derivation.Quotient
import TauCeti.Algebra.Lie.LowerCentralSeries
import TauCeti.RingTheory.Flat.FractionRing

/-!
# Nilpotent Lie Lattices, Weighted PBW Truncations, and Derivation Stability

This module formalizes the representation theory and quantitative degree bound for nilpotent Lie
lattices over principal ideal domains, together with the stability of weighted enveloping ideals
under lifted Lie derivations, from Andoni Zozaya's *"A remark on Ado's Theorem for principal ideal
domains"* (`arXiv:2310.09867`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_09867.nilpotencyClass`,
  `Papers.arxiv_2310_09867.baseChange_lowerCentralSeries_fractionRing`, and
  `Papers.arxiv_2310_09867.nilpotencyClass_fractionRing`: nilpotency class of an `R`-Lie algebra,
  base-change compatibility of the lower central series, and preservation of nilpotency and
  nilpotency class under scalar extension to `FractionRing R`.
- `Papers.arxiv_2310_09867.saturatedLCS₀` and `Papers.arxiv_2310_09867.saturatedLCS`:
  the saturated lower central series ideals
  $\mathfrak{L}_i = [\mathfrak{L}_K, \dots, \mathfrak{L}_K] \cap \mathfrak{L}$, their isolatedness
  (`isIsolatedSubmodule_saturatedLCS`), antitonicity (`antitone_saturatedLCS`), bracket filtration
  law (`lie_saturatedLCS₀_le`), and radical-membership characterization
  (`mem_saturatedLCS₀_iff_exists_smul`).
- `Papers.arxiv_2310_09867.exists_basis_weight_of_antitone_isolated` and
  `Papers.arxiv_2310_09867.exists_adapted_basis_nilpotent`: ordered `R`-bases of finite free
  modules over a principal ideal domain adapted to descending isolated filtrations, and adapted
  bases with antitone lower-central weights on nilpotent `R`-Lie lattices satisfying prefix
  spanning, bracket superadditivity, surjectivity onto $\{1, \dots, c\}$, and at least two
  weight-`1` generators when $c \ge 2$.
- `Papers.arxiv_2310_09867.pbwWeight` and `Papers.arxiv_2310_09867.weightedEnvelopingIdeal`:
  the $\mathbb{N} \cup \{\infty\}$-valued Poincaré--Birkhoff--Witt weight function $\omega$ on
  $\mathcal{U}_R(\mathfrak{L})$, its multiplicative superadditivity (`pbwWeight_add_le_mul`), and
  the isolated cofinite ideals $\mathfrak{U}^m(\mathfrak{L}) = \{u \mid \omega(u) > m\}$
  (`mem_weightedEnvelopingIdeal_iff_lt_pbwWeight`, `isIsolatedSubmodule_weightedEnvelopingIdeal`).
- `Papers.arxiv_2310_09867.finrank_quotient_weightedPBWIdeal_le_burdeBound`,
  `Papers.arxiv_2310_09867.exists_faithful_nilpotent_rep_burdeBound`, and
  `Papers.arxiv_2310_09867.lieDegree_nilpotent_le_burdeBound`: Birkhoff's faithful nilpotent
  representation over a principal ideal domain and Burde's quantitative bound
  $\deg \mathfrak{L} \le \eta \cdot 2^r / \sqrt{r}$.
- `Papers.arxiv_2310_09867.lieDerivation_mapsTo_lowerCentralSeries`,
  `Papers.arxiv_2310_09867.lieDerivation_mapsTo_saturatedLCS`, and
  `Papers.arxiv_2310_09867.envelopingDerivation_mem_stableDerivations_weightedPBWIdeal`:
  invariance of the lower central series, saturated lower central series, and weighted enveloping
  ideals $\mathfrak{U}^m(\mathfrak{L})$ under Lie derivations and their enveloping lifts $D^*$.

## Source correspondence

- `main.tex`, Subsection 3.1 (lines 258--301): nilpotency class
  under fraction-field extension, saturated ideals $\mathfrak{L}_i$, adapted ordered basis,
  enveloping weight $\omega$, multiplicative weight inequality, ideals
  $\mathfrak{U}^m(\mathfrak{L})$, finite faithful representation $\mathcal{R}_c$, and Burde's
  rank bound.
- `main.tex`, Subsection 3.2 (lines 311--326): Lie derivations $\mathrm{Der}_R(\mathfrak{L})$,
  lifted derivations $D^*$ on $\mathcal{U}_R(\mathfrak{L})$, and ideal stability
  $D^*(\mathfrak{U}^m(\mathfrak{L})) \subseteq \mathfrak{U}^m(\mathfrak{L})$.

## Formalization Notes

None.
-/

public section

open scoped BigOperators TensorProduct nonZeroDivisors

namespace Papers.arxiv_2310_09867

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-! ### Nilpotency class and base change of the lower central series -/

section NilpotencyClassAndSaturatedLCS

/-- The nilpotency class of an `R`-Lie algebra `L`, defined as the smallest index `k` at which
`LieModule.lowerCentralSeries R L L k = ⊥` (`0` if `L` is not nilpotent). -/
noncomputable def nilpotencyClass (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] : ℕ :=
  sInf { k : ℕ | LieModule.lowerCentralSeries R L L k = ⊥ }

/-- Unfolding lemma for `nilpotencyClass`. -/
theorem nilpotencyClass_def (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] :
    nilpotencyClass R L = sInf { k : ℕ | LieModule.lowerCentralSeries R L L k = ⊥ } := by
  rfl

/-- `nilpotencyClass R L` agrees with the base-ring-independent `LieModule.nilpotencyLength L L`. -/
theorem nilpotencyClass_eq_nilpotencyLength (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] :
    nilpotencyClass R L = LieModule.nilpotencyLength L L := by
  rw [nilpotencyClass_def, LieModule.nilpotencyLength]
  congr 1
  ext k
  simp [SetLike.ext'_iff, LieModule.coe_lowerCentralSeries_eq_int R L L]

/-- For a nilpotent Lie algebra `L`, the lower central series vanishes at `nilpotencyClass R L`. -/
@[simp, grind =]
theorem lowerCentralSeries_nilpotencyClass_eq_bot (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] [LieRing.IsNilpotent L] :
    LieModule.lowerCentralSeries R L L (nilpotencyClass R L) = ⊥ :=
  Nat.sInf_mem (s := { k : ℕ | LieModule.lowerCentralSeries R L L k = ⊥ })
    (LieModule.IsNilpotent.nilpotent R L L)

/-- Every index `k` with `LieModule.lowerCentralSeries R L L k = ⊥` is at least
`nilpotencyClass R L`. -/
theorem nilpotencyClass_le_of_lowerCentralSeries_eq_bot {R : Type u} {L : Type v} [CommRing R]
    [LieRing L] [LieAlgebra R L] {k : ℕ} (hk : LieModule.lowerCentralSeries R L L k = ⊥) :
    nilpotencyClass R L ≤ k :=
  Nat.sInf_le hk

/-- For a nilpotent Lie algebra `L`, `nilpotencyClass R L = 0` if and only if `L` is subsingleton.
-/
@[simp, grind =]
theorem nilpotencyClass_eq_zero_iff (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] [LieRing.IsNilpotent L] :
    nilpotencyClass R L = 0 ↔ Subsingleton L := by
  rw [nilpotencyClass_eq_nilpotencyLength, LieModule.nilpotencyLength_eq_zero_iff]

/-- A nontrivial nilpotent Lie algebra has strictly positive nilpotency class. -/
theorem nilpotencyClass_pos (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing.IsNilpotent L] [Nontrivial L] :
    0 < nilpotencyClass R L :=
  Nat.pos_of_ne_zero fun h ↦ not_subsingleton L ((nilpotencyClass_eq_zero_iff R L).mp h)

/-- For a nontrivial nilpotent Lie algebra `L`, the `(c - 1)`-th term of the lower central series
is nonzero, where `c = nilpotencyClass R L`. -/
theorem lowerCentralSeries_pred_nilpotencyClass_ne_bot (R : Type u) (L : Type v) [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieRing.IsNilpotent L] [Nontrivial L] :
    LieModule.lowerCentralSeries R L L (nilpotencyClass R L - 1) ≠ ⊥ := by
  have hpos := nilpotencyClass_pos R L
  have hsucc : LieModule.nilpotencyLength L L = (nilpotencyClass R L - 1) + 1 := by
    rw [← nilpotencyClass_eq_nilpotencyLength R]; omega
  exact ((LieModule.nilpotencyLength_eq_succ_iff (R := R) L L
    (nilpotencyClass R L - 1)).mp hsucc).2

/-- Base change of the lower central series of a Lie algebra along any commutative `R`-algebra `A`.
-/
theorem baseChange_lowerCentralSeries (R : Type u) (L : Type v) (A : Type*) [CommRing R]
    [LieRing L] [LieAlgebra R L] [CommRing A] [Algebra R A] (k : ℕ) :
    (LieModule.lowerCentralSeries R L L k).baseChange A =
      LieModule.lowerCentralSeries A (A ⊗[R] L) (A ⊗[R] L) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_baseChange,
      LieSubmodule.baseChange_top, ih, LieModule.lowerCentralSeries_succ]

/-- Base change of the lower central series of `L` to `FractionRing R`. -/
theorem baseChange_lowerCentralSeries_fractionRing (R : Type u) (L : Type v) [CommRing R]
    [LieRing L] [LieAlgebra R L] (k : ℕ) :
    (LieModule.lowerCentralSeries R L L k).baseChange (FractionRing R) =
      LieModule.lowerCentralSeries (FractionRing R) (FractionRing R ⊗[R] L)
        (FractionRing R ⊗[R] L) k :=
  baseChange_lowerCentralSeries R L (FractionRing R) k

/-- Scalar extension of a nilpotent Lie algebra along any commutative `R`-algebra is nilpotent. -/
theorem isNilpotent_baseChange (R : Type u) (L : Type v) (A : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] [CommRing A] [Algebra R A] [LieRing.IsNilpotent L] :
    LieRing.IsNilpotent (A ⊗[R] L) := by
  refine (LieModule.isNilpotent_iff A (A ⊗[R] L) (A ⊗[R] L)).mpr ⟨nilpotencyClass R L, ?_⟩
  rw [← baseChange_lowerCentralSeries, lowerCentralSeries_nilpotencyClass_eq_bot,
    LieSubmodule.baseChange_bot]

/-- Over a commutative ring `R`, for a torsion-free `R`-Lie algebra `L`, the `k`-th lower central
series term of `FractionRing R ⊗[R] L` vanishes if and only if that of `L` vanishes. -/
theorem lowerCentralSeries_fractionRing_eq_bot_iff (R : Type u) (L : Type v) [CommRing R]
    [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] (k : ℕ) :
    LieModule.lowerCentralSeries (FractionRing R) (FractionRing R ⊗[R] L)
        (FractionRing R ⊗[R] L) k = ⊥ ↔
      LieModule.lowerCentralSeries R L L k = ⊥ := by
  rw [← baseChange_lowerCentralSeries_fractionRing]
  constructor
  · intro hbot
    rw [eq_bot_iff]
    intro x hx
    have hmem : (1 : FractionRing R) ⊗ₜ[R] x ∈
        (LieModule.lowerCentralSeries R L L k).baseChange (FractionRing R) :=
      LieSubmodule.tmul_mem_baseChange_of_mem 1 hx
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact scalarExtLieHom_injective R L (by simpa using hmem)
  · intro hbot
    rw [hbot, LieSubmodule.baseChange_bot]

/-- Over a commutative ring `R`, a torsion-free `R`-Lie algebra `L` is nilpotent if and only if
`FractionRing R ⊗[R] L` is nilpotent. -/
theorem isNilpotent_fractionRing_iff (R : Type u) (L : Type v) [CommRing R]
    [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] :
    LieRing.IsNilpotent (FractionRing R ⊗[R] L) ↔ LieRing.IsNilpotent L := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff (FractionRing R) (FractionRing R ⊗[R] L)
      (FractionRing R ⊗[R] L)).mp h
    exact (LieModule.isNilpotent_iff R L L).mpr
      ⟨k, (lowerCentralSeries_fractionRing_eq_bot_iff R L k).mp hk⟩
  · intro h
    obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff R L L).mp h
    exact (LieModule.isNilpotent_iff (FractionRing R) (FractionRing R ⊗[R] L)
      (FractionRing R ⊗[R] L)).mpr
      ⟨k, (lowerCentralSeries_fractionRing_eq_bot_iff R L k).mpr hk⟩

/-- Over a commutative ring `R`, scalar extension of a torsion-free `R`-Lie algebra `L` to
`FractionRing R` preserves the nilpotency class. -/
theorem nilpotencyClass_fractionRing (R : Type u) (L : Type v) [CommRing R]
    [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] :
    nilpotencyClass (FractionRing R) (FractionRing R ⊗[R] L) = nilpotencyClass R L := by
  simp only [nilpotencyClass_def, lowerCentralSeries_fractionRing_eq_bot_iff]

/-- Zero-indexed saturated lower central series ideal of `L`, defined as the preimage of
`LieModule.lowerCentralSeries (FractionRing R) (FractionRing R ⊗[R] L) (FractionRing R ⊗[R] L) k`
along `x ↦ 1 ⊗ₜ[R] x`. -/
def saturatedLCS₀ (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
    (k : ℕ) : LieIdeal R L where
  carrier := { x : L | (1 : FractionRing R) ⊗ₜ[R] x ∈
    LieModule.lowerCentralSeries (FractionRing R) (FractionRing R ⊗[R] L)
      (FractionRing R ⊗[R] L) k }
  add_mem' {x y} hx hy := by
    change (1 : FractionRing R) ⊗ₜ[R] (x + y) ∈
      LieModule.lowerCentralSeries (FractionRing R) (FractionRing R ⊗[R] L)
        (FractionRing R ⊗[R] L) k
    rw [TensorProduct.tmul_add]
    exact add_mem hx hy
  zero_mem' := by
    change (1 : FractionRing R) ⊗ₜ[R] (0 : L) ∈
      LieModule.lowerCentralSeries (FractionRing R) (FractionRing R ⊗[R] L)
        (FractionRing R ⊗[R] L) k
    rw [TensorProduct.tmul_zero]
    exact zero_mem _
  smul_mem' r {x} hx := by
    change (1 : FractionRing R) ⊗ₜ[R] (r • x) ∈
      LieModule.lowerCentralSeries (FractionRing R) (FractionRing R ⊗[R] L)
        (FractionRing R ⊗[R] L) k
    rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul (FractionRing R) r]
    exact Submodule.smul_mem _ (algebraMap R (FractionRing R) r) hx
  lie_mem {y x} hx := by
    change (1 : FractionRing R) ⊗ₜ[R] ⁅y, x⁆ ∈
      LieModule.lowerCentralSeries (FractionRing R) (FractionRing R ⊗[R] L)
        (FractionRing R ⊗[R] L) k
    rw [← one_mul (1 : FractionRing R), ← LieAlgebra.ExtendScalars.bracket_tmul]
    exact LieSubmodule.lie_mem _ hx

/-- Membership in `saturatedLCS₀ R L k` is equivalent to membership of `1 ⊗ₜ[R] x` in the `k`-th
lower central series term over `FractionRing R`. -/
@[simp, grind =]
theorem mem_saturatedLCS₀_iff (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
    (k : ℕ) (x : L) :
    x ∈ saturatedLCS₀ R L k ↔
      (1 : FractionRing R) ⊗ₜ[R] x ∈
        LieModule.lowerCentralSeries (FractionRing R) (FractionRing R ⊗[R] L)
          (FractionRing R ⊗[R] L) k :=
  Iff.rfl

/-- One-indexed saturated lower central series ideal
$\mathfrak{L}_i = [\mathfrak{L}_K, \dots, \mathfrak{L}_K] \cap \mathfrak{L}$ (`i ≥ 1`), defined as
`saturatedLCS₀ R L (i - 1)`. -/
def saturatedLCS (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
    (i : ℕ) : LieIdeal R L :=
  saturatedLCS₀ R L (i - 1)

/-- Unfolding lemma for `saturatedLCS`. -/
theorem saturatedLCS_def (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
    (i : ℕ) :
    saturatedLCS R L i = saturatedLCS₀ R L (i - 1) := by
  rfl

/-- Membership characterization for the one-indexed ideal `saturatedLCS R L i`. -/
@[simp, grind =]
theorem mem_saturatedLCS_iff (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
    (i : ℕ) (x : L) :
    x ∈ saturatedLCS R L i ↔ x ∈ saturatedLCS₀ R L (i - 1) := by
  rfl

/-- At index `0`, `saturatedLCS₀ R L 0` is the whole Lie algebra `⊤`. -/
@[simp, grind =]
theorem saturatedLCS₀_zero (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] :
    saturatedLCS₀ R L 0 = ⊤ := by
  ext x
  simp

/-- At index `1`, `saturatedLCS R L 1` is the whole Lie algebra `⊤`. -/
@[simp, grind =]
theorem saturatedLCS_one (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] :
    saturatedLCS R L 1 = ⊤ := by
  rw [saturatedLCS_def, Nat.sub_self, saturatedLCS₀_zero]

/-- Each lower central series term of `L` is contained in the corresponding saturated lower central
series ideal. -/
theorem lowerCentralSeries_le_saturatedLCS₀ (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] (k : ℕ) :
    LieModule.lowerCentralSeries R L L k ≤ saturatedLCS₀ R L k := by
  intro x hx
  rw [mem_saturatedLCS₀_iff, ← baseChange_lowerCentralSeries_fractionRing]
  exact LieSubmodule.tmul_mem_baseChange_of_mem 1 hx

/-- Base change of `saturatedLCS₀ R L k` to `FractionRing R` recovers the `k`-th lower central
series term of `FractionRing R ⊗[R] L`. -/
theorem baseChange_saturatedLCS₀_fractionRing (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] (k : ℕ) :
    (saturatedLCS₀ R L k).baseChange (FractionRing R) =
      LieModule.lowerCentralSeries (FractionRing R) (FractionRing R ⊗[R] L)
        (FractionRing R ⊗[R] L) k := by
  apply le_antisymm
  · rw [← LieSubmodule.toSubmodule_le_toSubmodule, LieSubmodule.coe_baseChange,
      Submodule.baseChange_le_iff_le_comap]
    exact fun _ hx ↦ hx
  · rw [← baseChange_lowerCentralSeries_fractionRing, ← LieSubmodule.toSubmodule_le_toSubmodule,
      LieSubmodule.coe_baseChange, LieSubmodule.coe_baseChange]
    exact Submodule.baseChange_mono (FractionRing R) (lowerCentralSeries_le_saturatedLCS₀ R L k)

/-- For a torsion-free nilpotent Lie algebra over a commutative ring, `saturatedLCS₀` vanishes at
`nilpotencyClass R L`. -/
@[simp, grind =]
theorem saturatedLCS₀_nilpotencyClass_eq_bot (R : Type u) (L : Type v) [CommRing R]
    [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] [LieRing.IsNilpotent L] :
    saturatedLCS₀ R L (nilpotencyClass R L) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_saturatedLCS₀_iff, ← nilpotencyClass_fractionRing R L,
    lowerCentralSeries_nilpotencyClass_eq_bot, LieSubmodule.mem_bot] at hx
  exact scalarExtLieHom_injective R L (by simpa using hx)

/-- For a torsion-free nilpotent Lie algebra over a commutative ring, `saturatedLCS` vanishes at
`nilpotencyClass R L + 1`. -/
@[simp, grind =]
theorem saturatedLCS_succ_nilpotencyClass_eq_bot (R : Type u) (L : Type v) [CommRing R]
    [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] [LieRing.IsNilpotent L] :
    saturatedLCS R L (nilpotencyClass R L + 1) = ⊥ := by
  rw [saturatedLCS_def, Nat.add_sub_cancel, saturatedLCS₀_nilpotencyClass_eq_bot]

/-- The zero-indexed saturated lower central series is antitone. -/
theorem antitone_saturatedLCS₀ (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] :
    Antitone (saturatedLCS₀ R L) := fun _ _ hab _ hx ↦
  LieModule.antitone_lowerCentralSeries (FractionRing R) (FractionRing R ⊗[R] L)
    (FractionRing R ⊗[R] L) hab hx

/-- The one-indexed saturated lower central series is antitone. -/
theorem antitone_saturatedLCS (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] :
    Antitone (saturatedLCS R L) := fun _ _ hab ↦
  antitone_saturatedLCS₀ R L (Nat.sub_le_sub_right hab 1)

/-- Brackets of saturated lower central series terms add indices (with the `+ 1` shift of the
zero-indexed convention). -/
theorem lie_saturatedLCS₀_le (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
    (m n : ℕ) :
    ⁅saturatedLCS₀ R L m, saturatedLCS₀ R L n⁆ ≤ saturatedLCS₀ R L (m + n + 1) := by
  rw [LieSubmodule.lie_le_iff]
  intro x hx y hy
  rw [mem_saturatedLCS₀_iff] at hx hy ⊢
  rw [← one_mul (1 : FractionRing R), ← LieAlgebra.ExtendScalars.bracket_tmul]
  exact TauCeti.lie_lowerCentralSeries_le (FractionRing R ⊗[R] L) m n
    (LieSubmodule.lie_mem_lie hx hy)

/-- Over an integral domain `R`, every `saturatedLCS₀ R L k` is an isolated `R`-submodule of `L`.
-/
theorem isIsolatedSubmodule_saturatedLCS₀ (R : Type u) (L : Type v) [CommRing R] [IsDomain R]
    [LieRing L] [LieAlgebra R L] (k : ℕ) :
    IsIsolatedSubmodule R (saturatedLCS₀ R L k).toSubmodule := by
  rw [isIsolatedSubmodule_def]
  intro r hr x hrx
  change x ∈ saturatedLCS₀ R L k
  change r • x ∈ saturatedLCS₀ R L k at hrx
  rw [mem_saturatedLCS₀_iff] at hrx ⊢
  rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul (FractionRing R) r] at hrx
  have hrK : algebraMap R (FractionRing R) r ≠ 0 :=
    (map_ne_zero_iff (algebraMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R))).mpr hr
  rw [show (1 : FractionRing R) ⊗ₜ[R] x =
      (algebraMap R (FractionRing R) r)⁻¹ •
        ((algebraMap R (FractionRing R) r) • ((1 : FractionRing R) ⊗ₜ[R] x)) from
    (inv_smul_smul₀ hrK _).symm]
  exact Submodule.smul_mem _ _ hrx

/-- Over an integral domain `R`, every `saturatedLCS R L i` is an isolated `R`-submodule of `L`. -/
theorem isIsolatedSubmodule_saturatedLCS (R : Type u) (L : Type v) [CommRing R] [IsDomain R]
    [LieRing L] [LieAlgebra R L] (i : ℕ) :
    IsIsolatedSubmodule R (saturatedLCS R L i).toSubmodule :=
  isIsolatedSubmodule_saturatedLCS₀ R L (i - 1)

private theorem exists_nonzero_smul_mem_of_mem_baseChange {R : Type u} {M : Type v} [CommRing R]
    [IsDomain R] [AddCommGroup M] [Module R M] (I : Submodule R M)
    {z : FractionRing R ⊗[R] M} (hz : z ∈ I.baseChange (FractionRing R)) :
    ∃ r : R, r ≠ 0 ∧ ∃ y ∈ I,
      (algebraMap R (FractionRing R) r) • z = (1 : FractionRing R) ⊗ₜ[R] y := by
  rw [Submodule.baseChange_eq_span] at hz
  refine Submodule.span_induction (p := fun z _ ↦ ∃ r : R, r ≠ 0 ∧ ∃ y ∈ I,
      (algebraMap R (FractionRing R) r) • z = (1 : FractionRing R) ⊗ₜ[R] y) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨1, one_ne_zero, y, hy, by simp⟩
  · exact ⟨1, one_ne_zero, 0, I.zero_mem, by simp⟩
  · rintro z₁ z₂ _ _ ⟨r₁, hr₁, y₁, hy₁, h₁⟩ ⟨r₂, hr₂, y₂, hy₂, h₂⟩
    refine ⟨r₁ * r₂, mul_ne_zero hr₁ hr₂, r₂ • y₁ + r₁ • y₂,
      I.add_mem (I.smul_mem r₂ hy₁) (I.smul_mem r₁ hy₂), ?_⟩
    rw [map_mul, smul_add, mul_comm (algebraMap R (FractionRing R) r₁), mul_smul, h₁,
      mul_comm (algebraMap R (FractionRing R) r₂), mul_smul, h₂, TensorProduct.tmul_add,
      IsScalarTower.algebraMap_smul (FractionRing R) r₂, ← TensorProduct.tmul_smul,
      IsScalarTower.algebraMap_smul (FractionRing R) r₁, ← TensorProduct.tmul_smul]
  · rintro k z _ ⟨r, hr, y, hy, h⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) k
    have hb0 : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hbK : algebraMap R (FractionRing R) b ≠ 0 :=
      (map_ne_zero_iff (algebraMap R (FractionRing R))
        (IsFractionRing.injective R (FractionRing R))).mpr hb0
    refine ⟨b * r, mul_ne_zero hb0 hr, a • y, I.smul_mem a hy, ?_⟩
    have hmul : algebraMap R (FractionRing R) ((b : R) * r) *
        (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b) =
        algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) r := by
      rw [map_mul]; field_simp [hbK]
    rw [← mul_smul, hmul, mul_smul, h, IsScalarTower.algebraMap_smul (FractionRing R) a,
      ← TensorProduct.tmul_smul]

/-- Radical-membership characterization of `saturatedLCS₀`: over an integral domain `R`, an element
`x` of a torsion-free `R`-Lie algebra `L` lies in `saturatedLCS₀ R L k` if and only if some nonzero
`R`-multiple `r • x` lies in `LieModule.lowerCentralSeries R L L k`. -/
theorem mem_saturatedLCS₀_iff_exists_smul (R : Type u) (L : Type v) [CommRing R] [IsDomain R]
    [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] (k : ℕ) (x : L) :
    x ∈ saturatedLCS₀ R L k ↔
      ∃ r : R, r ≠ 0 ∧ r • x ∈ LieModule.lowerCentralSeries R L L k := by
  constructor
  · intro hx
    rw [mem_saturatedLCS₀_iff, ← baseChange_lowerCentralSeries_fractionRing] at hx
    obtain ⟨r, hr, y, hy, heq⟩ := exists_nonzero_smul_mem_of_mem_baseChange
      (LieModule.lowerCentralSeries R L L k).toSubmodule hx
    rw [IsScalarTower.algebraMap_smul (FractionRing R) r, ← TensorProduct.tmul_smul] at heq
    have hrxy : r • x = y := scalarExtLieHom_injective R L (by simpa using heq)
    exact ⟨r, hr, hrxy.symm ▸ hy⟩
  · rintro ⟨r, hr, hrx⟩
    exact (isIsolatedSubmodule_def R _).mp (isIsolatedSubmodule_saturatedLCS₀ R L k) hr
      (lowerCentralSeries_le_saturatedLCS₀ R L k hrx)

end NilpotencyClassAndSaturatedLCS

/-! ### Adapted ordered bases for isolated filtrations and nilpotent Lie lattices -/

section AdaptedBasis

private theorem submodule_free_and_finite_of_pid {R : Type u} {M : Type v} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] (S : Submodule R M) :
    Module.Free R S ∧ Module.Finite R S := by
  obtain ⟨n, bS⟩ := Submodule.basisOfPid (Module.Free.chooseBasis R M) S
  exact ⟨Module.Free.of_basis bS, Module.Finite.of_basis bS⟩

/-- Over a principal ideal domain `R`, any finite descending filtration `F` of isolated submodules
of a finite free `R`-module `M` with `F 0 = ⊤` and `F N = ⊥` admits an ordered basis indexed by
`Fin (Module.finrank R M)` and an antitone weight function `w` bounded by `N` characterizing each
filtration step by coordinate vanishing. -/
theorem exists_basis_weight_of_antitone_isolated {R : Type u} {M : Type v} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] (F : ℕ → Submodule R M) (hF : Antitone F)
    (hiso : ∀ k, IsIsolatedSubmodule R (F k)) (hzero : F 0 = ⊤) (N : ℕ) (hN : F N = ⊥) :
    ∃ (b : Module.Basis (Fin (Module.finrank R M)) R M) (w : Fin (Module.finrank R M) → ℕ),
      Antitone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ N) ∧
        ∀ k x, x ∈ F k ↔ ∀ i, w i ≤ k → b.repr x i = 0 := by
  have : StrongRankCondition R := commRing_strongRankCondition R
  induction N generalizing M with
  | zero =>
    have hsub : Subsingleton M := (Submodule.subsingleton_iff R).mp
      (subsingleton_of_bot_eq_top (hN.symm.trans hzero))
    have hrank0 : Module.finrank R M = 0 := (Module.finrank_eq_zero_iff_of_free R M).mpr hsub
    let e0 : PEmpty.{1} ≃ Fin (Module.finrank R M) :=
      Equiv.equivOfIsEmpty PEmpty.{1} (Fin 0) |>.trans (finCongr hrank0.symm)
    refine ⟨(Module.Basis.empty M).reindex e0, fun i ↦ (e0.symm i).elim,
      fun i _ _ ↦ (e0.symm i).elim, fun i ↦ (e0.symm i).elim, fun k x ↦ ?_⟩
    simp [Subsingleton.elim x 0]
  | succ N ih =>
    let W : Submodule R M := F 1
    obtain ⟨hWfree, hWfin⟩ := submodule_free_and_finite_of_pid W
    obtain ⟨C, hC⟩ := exists_isCompl_of_isIsolatedSubmodule (hiso 1)
    obtain ⟨hCfree, hCfin⟩ := submodule_free_and_finite_of_pid C
    let G : ℕ → Submodule R W := fun k ↦ (F (k + 1)).comap W.subtype
    have hG : Antitone G := fun _ _ hab ↦ Submodule.comap_mono (hF (Nat.add_le_add_right hab 1))
    have hGiso : ∀ k, IsIsolatedSubmodule R (G k) := fun k ↦
      (isIsolatedSubmodule_def R (G k)).mpr fun r hr y hry ↦
        (isIsolatedSubmodule_def R (F (k + 1))).mp (hiso (k + 1)) hr (by simpa [G] using hry)
    have hGzero : G 0 = ⊤ := by ext y; simp [G, W]
    have hGN : G N = ⊥ := by simp [G, hN, Submodule.ker_subtype]
    obtain ⟨bW, wW, hwW_anti, hwW_bounds, hmemW⟩ := ih G hG hGiso hGzero hGN
    let bCraw := Module.Free.chooseBasis R C
    let eC : Module.Free.ChooseBasisIndex R C ≃ Fin (Module.finrank R C) :=
      Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex R C).symm
    let bC : Module.Basis (Fin (Module.finrank R C)) R C := bCraw.reindex eC
    let eProd : (W × C) ≃ₗ[R] M := W.prodEquivOfIsCompl C hC
    have hrank : Module.finrank R W + Module.finrank R C = Module.finrank R M := by
      rw [← Module.finrank_prod, eProd.finrank_eq]
    let eIdx : Fin (Module.finrank R W) ⊕ Fin (Module.finrank R C) ≃ Fin (Module.finrank R M) :=
      finSumFinEquiv.trans (finCongr hrank)
    let bSum : Module.Basis (Fin (Module.finrank R W) ⊕ Fin (Module.finrank R C)) R M :=
      (bW.prod bC).map eProd
    let wSum : Fin (Module.finrank R W) ⊕ Fin (Module.finrank R C) → ℕ :=
      Sum.elim (fun i ↦ wW i + 1) (fun _ ↦ 1)
    refine ⟨bSum.reindex eIdx, wSum ∘ eIdx.symm, ?_, ?_, ?_⟩
    · intro i j hij
      obtain ⟨si, rfl⟩ := eIdx.surjective i
      obtain ⟨sj, rfl⟩ := eIdx.surjective j
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      have hval : (finSumFinEquiv si : ℕ) ≤ (finSumFinEquiv sj : ℕ) := hij
      rcases si with iW | iC <;> rcases sj with jW | jC
      · simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hval
        exact Nat.add_le_add_right (hwW_anti hval) 1
      · simp only [wSum, Sum.elim_inl, Sum.elim_inr]; omega
      · simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.val_natAdd,
          Fin.val_castAdd] at hval
        have := jW.isLt
        omega
      · simp [wSum]
    · intro i
      rcases h : eIdx.symm i with iW | iC
      · have hb := hwW_bounds iW
        simp only [Function.comp_apply, h, wSum, Sum.elim_inl]
        omega
      · simp only [Function.comp_apply, h, wSum, Sum.elim_inr]
        omega
    · intro k x
      have hiff : x ∈ F k ↔ ∀ s, wSum s ≤ k → bSum.repr x s = 0 := by
        rcases k with _ | k
        · have hw0 : ∀ s, ¬ wSum s ≤ 0 := by rintro (_ | _) <;> simp [wSum]
          simp [hzero, hw0]
        · have hsymm (y : W) : eProd.symm y = (y, 0) :=
            W.prodEquivOfIsCompl_symm_apply_left C hC y
          constructor
          · intro hx
            have hxW : x ∈ W := hF (Nat.succ_pos k) hx
            rintro (iW | iC) hs
            · simpa [bSum, hsymm ⟨x, hxW⟩] using
                (hmemW k ⟨x, hxW⟩).mp hx iW (by simpa [wSum] using hs)
            · simp [bSum, hsymm ⟨x, hxW⟩]
          · intro hx
            have hxW : x ∈ W := (W.prodEquivOfIsCompl_symm_apply_snd_eq_zero C hC).mp <|
              bC.repr.injective <| Finsupp.ext fun jC ↦ by
                simpa [bSum, eProd] using hx (.inr jC) (by simp [wSum])
            refine (hmemW k ⟨x, hxW⟩).mpr fun iW hiW ↦ ?_
            simpa [bSum, hsymm ⟨x, hxW⟩] using hx (.inl iW) (by simpa [wSum] using hiW)
      rw [hiff]
      refine ⟨fun h i hi ↦ ?_, fun h s hs ↦ ?_⟩
      · simpa [Module.Basis.repr_reindex] using h (eIdx.symm i) (by simpa using hi)
      · simpa [Module.Basis.repr_reindex] using h (eIdx s) (by simpa using hs)

/-- For an antitone weight `w : Fin r → ℕ`, the indices of weight strictly above `k` form the
initial segment `{ i : Fin r | (i : ℕ) < r_k }`. -/
theorem antitone_weight_gt_iff_val_lt {r : ℕ} {w : Fin r → ℕ} (hw : Antitone w) (k : ℕ)
    (i : Fin r) :
    k < w i ↔ (i : ℕ) < (Finset.univ.filter fun j : Fin r ↦ k < w j).card := by
  let S := Finset.univ.filter fun j : Fin r ↦ k < w j
  change k < w i ↔ (i : ℕ) < S.card
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ S := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi.trans_le (hw (Finset.mem_Iic.mp hj))⟩
    have hcard := Finset.card_le_card hsub
    have hIic : (Finset.Iic i).card = (i : ℕ) + 1 := by simp
    omega
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.Iio i := by
      intro j hj
      rw [Finset.mem_Iio]
      by_contra hij
      exact hnot ((Finset.mem_filter.mp hj).2.trans_le (hw (not_lt.mp hij)))
    have hcard := Finset.card_le_card hsub
    have hIio : (Finset.Iio i).card = (i : ℕ) := by simp
    omega

private theorem lowerCentralSeries_eq_of_succ_eq {R : Type*} {L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {k : ℕ}
    (heq : LieModule.lowerCentralSeries R L L k = LieModule.lowerCentralSeries R L L (k + 1)) :
    ∀ d : ℕ, LieModule.lowerCentralSeries R L L k = LieModule.lowerCentralSeries R L L (k + d)
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, LieModule.lowerCentralSeries_succ,
      ← lowerCentralSeries_eq_of_succ_eq heq d, ← LieModule.lowerCentralSeries_succ, heq]

/-- Every nilpotent `R`-Lie lattice `L` over a principal ideal domain `R` admits an ordered basis
`b : Module.Basis (Fin (Module.finrank R L)) R L` and an antitone weight function
`w : Fin (Module.finrank R L) → ℕ` adapted to `saturatedLCS₀ R L` satisfying positive class bounds,
bracket superadditivity, surjectivity onto `{1, ..., nilpotencyClass R L}`, and at least two
weight-`1` generators whenever `2 ≤ nilpotencyClass R L`. -/
theorem exists_adapted_basis_nilpotent (R : Type u) (L : Type v) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [LieRing L] [LieAlgebra R L] [Module.Free R L] [Module.Finite R L]
    [LieRing.IsNilpotent L] :
    ∃ (b : Module.Basis (Fin (Module.finrank R L)) R L) (w : Fin (Module.finrank R L) → ℕ),
      Antitone w ∧
        (∀ i, 1 ≤ w i ∧ w i ≤ nilpotencyClass R L) ∧
        (∀ k x, x ∈ saturatedLCS₀ R L k ↔ ∀ i, w i ≤ k → b.repr x i = 0) ∧
        (∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0) ∧
        (∀ m, 1 ≤ m → m ≤ nilpotencyClass R L → ∃ i, w i = m) ∧
        (2 ≤ nilpotencyClass R L → 2 ≤ (Finset.univ.filter fun i ↦ w i = 1).card) := by
  let c := nilpotencyClass R L
  obtain ⟨b, w, hw_anti, hw_bounds, hmem⟩ := exists_basis_weight_of_antitone_isolated
    (fun k ↦ (saturatedLCS₀ R L k).toSubmodule)
    (fun _ _ hab ↦ antitone_saturatedLCS₀ R L hab)
    (fun k ↦ isIsolatedSubmodule_saturatedLCS₀ R L k)
    (by simp) c (by simp [c])
  have hmem' : ∀ k x, x ∈ saturatedLCS₀ R L k ↔ ∀ i, w i ≤ k → b.repr x i = 0 := hmem
  have hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0 := by
    intro i j k hk
    have hb_mem (a : Fin (Module.finrank R L)) : b a ∈ saturatedLCS₀ R L (w a - 1) := by
      rw [hmem']
      intro s hs
      have hsa : s ≠ a := by intro h; subst s; have := (hw_bounds a).1; omega
      simp [b.repr_self, hsa.symm]
    have hlie := lie_saturatedLCS₀_le R L (w i - 1) (w j - 1)
      (LieSubmodule.lie_mem_lie (hb_mem i) (hb_mem j))
    apply (hmem' _ _).mp hlie k
    have := (hw_bounds i).1
    have := (hw_bounds j).1
    omega
  have hw_surj : ∀ m, 1 ≤ m → m ≤ c → ∃ i, w i = m := by
    intro m hm1 hmc
    by_contra hno
    push Not at hno
    have hsat_eq : saturatedLCS₀ R L (m - 1) = saturatedLCS₀ R L m := by
      apply le_antisymm _ (antitone_saturatedLCS₀ R L (Nat.sub_le m 1))
      intro x hx
      rw [hmem'] at hx ⊢
      intro i hi
      exact hx i (by have := hno i; omega)
    have hlcsK_eq :
        LieModule.lowerCentralSeries (FractionRing R) (FractionRing R ⊗[R] L)
          (FractionRing R ⊗[R] L) (m - 1) =
        LieModule.lowerCentralSeries (FractionRing R) (FractionRing R ⊗[R] L)
          (FractionRing R ⊗[R] L) ((m - 1) + 1) := by
      rw [show (m - 1) + 1 = m by omega, ← baseChange_saturatedLCS₀_fractionRing R L (m - 1),
        ← baseChange_saturatedLCS₀_fractionRing R L m, hsat_eq]
    have hcoll := lowerCentralSeries_eq_of_succ_eq hlcsK_eq (c - m + 1)
    rw [show (m - 1) + (c - m + 1) = c by omega,
      show c = nilpotencyClass (FractionRing R) (FractionRing R ⊗[R] L) from
        (nilpotencyClass_fractionRing R L).symm,
      lowerCentralSeries_nilpotencyClass_eq_bot] at hcoll
    have hbot_pred :
        LieModule.lowerCentralSeries (FractionRing R) (FractionRing R ⊗[R] L)
          (FractionRing R ⊗[R] L) (c - 1) = ⊥ :=
      eq_bot_iff.mpr ((LieModule.antitone_lowerCentralSeries _ _ _ (by omega : m - 1 ≤ c - 1)).trans
        hcoll.le)
    have hbotR : LieModule.lowerCentralSeries R L L (c - 1) = ⊥ :=
      (lowerCentralSeries_fractionRing_eq_bot_iff R L (c - 1)).mp hbot_pred
    have hL : Nontrivial L := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hc0 : c = 0 := (nilpotencyClass_eq_zero_iff R L).mpr hsub
      omega
    exact lowerCentralSeries_pred_nilpotencyClass_ne_bot R L hbotR
  have hw_class : 2 ≤ c → 2 ≤ (Finset.univ.filter fun i ↦ w i = 1).card := by
    intro hc2
    by_contra hlt2
    obtain ⟨i₀, hi₀⟩ := hw_surj 1 le_rfl (by omega)
    let S₁ := Finset.univ.filter fun i : Fin (Module.finrank R L) ↦ w i = 1
    have hcard1 : S₁.card ≤ 1 := by change (Finset.univ.filter _).card ≤ 1; omega
    have hi₀S : i₀ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
    have hdecomp : ∀ x : L, ∃ (r : R) (y : L), y ∈ saturatedLCS₀ R L 1 ∧ x = r • b i₀ + y := by
      intro x
      refine ⟨b.repr x i₀, x - b.repr x i₀ • b i₀, ?_, (add_sub_cancel _ _).symm⟩
      rw [hmem']
      intro j hj
      have hj1 : w j = 1 := by have := (hw_bounds j).1; omega
      have hji₀ : j = i₀ :=
        Finset.card_le_one.mp hcard1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩) i₀ hi₀S
      subst j
      simp [b.repr_self]
    have hlcs1_le : LieModule.lowerCentralSeries R L L 1 ≤ saturatedLCS₀ R L 2 := by
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
        ← LieSubmodule.toSubmodule_le_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span',
        Submodule.span_le]
      rintro _ ⟨x₁, -, x₂, -, rfl⟩
      obtain ⟨r₁, y₁, hy₁, rfl⟩ := hdecomp x₁
      obtain ⟨r₂, y₂, hy₂, rfl⟩ := hdecomp x₂
      have hb0 : b i₀ ∈ saturatedLCS₀ R L 0 := by simp
      have h01 : ⁅b i₀, y₂⁆ ∈ saturatedLCS₀ R L 2 :=
        lie_saturatedLCS₀_le R L 0 1 (LieSubmodule.lie_mem_lie hb0 hy₂)
      have h10 : ⁅y₁, b i₀⁆ ∈ saturatedLCS₀ R L 2 := by
        rw [← lie_skew]
        exact (saturatedLCS₀ R L 2).neg_mem
          (lie_saturatedLCS₀_le R L 0 1 (LieSubmodule.lie_mem_lie hb0 hy₁))
      have h11 : ⁅y₁, y₂⁆ ∈ saturatedLCS₀ R L 2 :=
        antitone_saturatedLCS₀ R L (by omega : 2 ≤ 3)
          (lie_saturatedLCS₀_le R L 1 1 (LieSubmodule.lie_mem_lie hy₁ hy₂))
      rw [add_lie, lie_add, lie_add, smul_lie, lie_smul, lie_self, smul_zero, smul_zero, zero_add,
        smul_lie, lie_smul]
      exact (saturatedLCS₀ R L 2).add_mem ((saturatedLCS₀ R L 2).smul_mem r₁ h01)
        ((saturatedLCS₀ R L 2).add_mem ((saturatedLCS₀ R L 2).smul_mem r₂ h10) h11)
    have hlcsK_eq :
        LieModule.lowerCentralSeries (FractionRing R) (FractionRing R ⊗[R] L)
          (FractionRing R ⊗[R] L) 1 =
        LieModule.lowerCentralSeries (FractionRing R) (FractionRing R ⊗[R] L)
          (FractionRing R ⊗[R] L) 2 := by
      apply le_antisymm _ (LieModule.antitone_lowerCentralSeries _ _ _ (by omega : 1 ≤ 2))
      rw [← baseChange_lowerCentralSeries_fractionRing R L 1,
        ← baseChange_saturatedLCS₀_fractionRing R L 2, ← LieSubmodule.toSubmodule_le_toSubmodule,
        LieSubmodule.coe_baseChange, LieSubmodule.coe_baseChange]
      exact Submodule.baseChange_mono (FractionRing R) hlcs1_le
    have hcoll := lowerCentralSeries_eq_of_succ_eq hlcsK_eq (c - 1)
    rw [show 1 + (c - 1) = c by omega,
      show c = nilpotencyClass (FractionRing R) (FractionRing R ⊗[R] L) from
        (nilpotencyClass_fractionRing R L).symm,
      lowerCentralSeries_nilpotencyClass_eq_bot] at hcoll
    have hbot1 : LieModule.lowerCentralSeries R L L 1 = ⊥ :=
      (lowerCentralSeries_fractionRing_eq_bot_iff R L 1).mp hcoll
    have hc_le1 : c ≤ 1 := nilpotencyClass_le_of_lowerCentralSeries_eq_bot hbot1
    omega
  exact ⟨b, w, hw_anti, hw_bounds, hmem', hbracket, hw_surj, hw_class⟩

/-- In a basis `(b, w)` adapted to `saturatedLCS₀ R L` over a nontrivial ring, `b i` belongs to the
one-indexed saturated ideal `saturatedLCS R L m` (`m ≥ 1`) if and only if `m ≤ w i`. -/
theorem mem_saturatedLCS_basis_iff {R : Type u} {L : Type v} {ι : Type*} [CommRing R]
    [Nontrivial R] [LieRing L] [LieAlgebra R L] (b : Module.Basis ι R L) (w : ι → ℕ)
    (hmem : ∀ k x, x ∈ saturatedLCS₀ R L k ↔ ∀ i, w i ≤ k → b.repr x i = 0)
    (i : ι) {m : ℕ} (hm : 1 ≤ m) :
    b i ∈ saturatedLCS R L m ↔ m ≤ w i := by
  rw [mem_saturatedLCS_iff, hmem]
  constructor
  · intro h
    by_contra hlt
    have hzero := h i (by omega)
    simp at hzero
  · intro hle j hj
    have hji : j ≠ i := by intro h; subst j; omega
    simp [b.repr_self, hji.symm]

/-- For an adapted ordered basis `(b, w)` with antitone weights `w`, each saturated ideal
`saturatedLCS R L m` (`m ≥ 1`) is spanned by the initial basis prefix
`{ b i | (i : ℕ) < (Finset.univ.filter fun j ↦ m ≤ w j).card }`. -/
theorem span_prefix_eq_saturatedLCS {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] {r : ℕ} (b : Module.Basis (Fin r) R L) (w : Fin r → ℕ) (hw : Antitone w)
    (hmem : ∀ k x, x ∈ saturatedLCS₀ R L k ↔ ∀ i, w i ≤ k → b.repr x i = 0)
    {m : ℕ} (hm : 1 ≤ m) :
    Submodule.span R
        (b '' { i : Fin r | (i : ℕ) < (Finset.univ.filter fun j ↦ m ≤ w j).card }) =
      (saturatedLCS R L m).toSubmodule := by
  have hset : { i : Fin r | (i : ℕ) < (Finset.univ.filter fun j ↦ m ≤ w j).card } =
      { i : Fin r | m - 1 < w i } := by
    ext i
    have hfilt : (Finset.univ.filter fun j : Fin r ↦ m ≤ w j) =
        (Finset.univ.filter fun j : Fin r ↦ m - 1 < w j) :=
      Finset.filter_congr fun j _ ↦ by omega
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hfilt, ← antitone_weight_gt_iff_val_lt hw (m - 1) i]
  rw [hset]
  ext x
  rw [b.mem_span_image, LieSubmodule.mem_toSubmodule, mem_saturatedLCS_iff, hmem]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_ofPred_eq]
  exact ⟨fun h i hi ↦ by by_contra hne; have := h i hne; omega,
    fun h i hne ↦ by by_contra hle; exact hne (h i (not_lt.mp hle))⟩

end AdaptedBasis

/-! ### Enveloping weight function, weighted ideals, and Burde's nilpotent degree bound -/

section WeightedEnvelopingAndBurdeBound

/-- The Poincaré--Birkhoff--Witt weight function $\omega \colon \mathcal{U}_R(\mathfrak{L}) \to
\mathbb{N} \cup \{\infty\}$, assigning to `u` the minimum of `Finsupp.weight w α` over all
monomials `α` in the PBW support of `u` (and `⊤` to `0`). -/
noncomputable def pbwWeight {R : Type u} {L : Type v} {ι : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LinearOrder ι] (b : Module.Basis ι R L) (w : ι → ℕ)
    (u : UniversalEnvelopingAlgebra R L) : WithTop ℕ :=
  (b.pbwBasis.repr u).support.inf fun α ↦ (Finsupp.weight w α : WithTop ℕ)

/-- Unfolding lemma for `pbwWeight`. -/
theorem pbwWeight_def {R : Type u} {L : Type v} {ι : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LinearOrder ι] (b : Module.Basis ι R L) (w : ι → ℕ)
    (u : UniversalEnvelopingAlgebra R L) :
    pbwWeight b w u =
      (b.pbwBasis.repr u).support.inf fun α ↦ (Finsupp.weight w α : WithTop ℕ) := by
  rfl

/-- The PBW weight of `0` is `⊤` (`∞`). -/
@[simp, grind =]
theorem pbwWeight_zero {R : Type u} {L : Type v} {ι : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LinearOrder ι] (b : Module.Basis ι R L) (w : ι → ℕ) :
    pbwWeight b w 0 = ⊤ := by
  simp [pbwWeight]

/-- `pbwWeight b w u = ⊤` if and only if `u = 0`. -/
@[simp, grind =]
theorem pbwWeight_eq_top_iff {R : Type u} {L : Type v} {ι : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LinearOrder ι] (b : Module.Basis ι R L) (w : ι → ℕ)
    (u : UniversalEnvelopingAlgebra R L) :
    pbwWeight b w u = ⊤ ↔ u = 0 := by
  rw [pbwWeight_def, Finset.inf_eq_top_iff]
  constructor
  · intro h
    apply b.pbwBasis.repr.injective
    ext α
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_contra hne
    have htop := h α (Finsupp.mem_support_iff.mpr hne)
    simp at htop
  · intro h
    subst h
    simp

/-- Over a nontrivial commutative ring, the PBW weight of a PBW basis monomial `b.pbwBasis α` is
`Finsupp.weight w α`. -/
@[simp, grind =]
theorem pbwWeight_pbwBasis {R : Type u} {L : Type v} {ι : Type*} [CommRing R] [Nontrivial R]
    [LieRing L] [LieAlgebra R L] [LinearOrder ι] (b : Module.Basis ι R L) (w : ι → ℕ)
    (α : ι →₀ ℕ) :
    pbwWeight b w (b.pbwBasis α) = (Finsupp.weight w α : WithTop ℕ) := by
  classical
  rw [pbwWeight_def, b.pbwBasis.repr_self, Finsupp.support_single, Finset.inf_singleton]
  exact one_ne_zero

/-- Over a nontrivial commutative ring, the PBW weight of a canonical generator `ι R (b i)` is
`w i`. -/
theorem pbwWeight_ι_basis {R : Type u} {L : Type v} {ι : Type*} [CommRing R] [Nontrivial R]
    [LieRing L] [LieAlgebra R L] [LinearOrder ι] (b : Module.Basis ι R L) (w : ι → ℕ) (i : ι) :
    pbwWeight b w (UniversalEnvelopingAlgebra.ι R (b i)) = (w i : WithTop ℕ) := by
  rw [← pow_one (UniversalEnvelopingAlgebra.ι R (b i)), ← b.pbwBasis_single i 1,
    pbwWeight_pbwBasis, Finsupp.weight_single, one_smul]

/-- An enveloping algebra element `u` has `pbwWeight` at least `N` if and only if `u` belongs to
`b.weightedPBWFiltration w N`. -/
theorem coe_le_pbwWeight_iff {R : Type u} {L : Type v} {ι : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LinearOrder ι] (b : Module.Basis ι R L) (w : ι → ℕ) (N : ℕ)
    (u : UniversalEnvelopingAlgebra R L) :
    (N : WithTop ℕ) ≤ pbwWeight b w u ↔ u ∈ b.weightedPBWFiltration w N := by
  rw [pbwWeight_def, Finset.le_inf_iff, b.mem_weightedPBWFiltration_iff]
  simp only [Finsupp.mem_support_iff, Nat.cast_le]
  exact ⟨fun h α hlt ↦ by by_contra hne; exact Nat.not_le_of_lt hlt (h α hne),
    fun h α hne ↦ not_lt.mp fun hlt ↦ hne (h α hlt)⟩

/-- Multiplicative superadditivity of the PBW weight: when brackets of basis elements do not lower
the sum of weights, `pbwWeight b w u + pbwWeight b w v ≤ pbwWeight b w (u * v)`. -/
theorem pbwWeight_add_le_mul {R : Type u} {L : Type v} {ι : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LinearOrder ι] (b : Module.Basis ι R L) (w : ι → ℕ)
    (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0)
    (u v : UniversalEnvelopingAlgebra R L) :
    pbwWeight b w u + pbwWeight b w v ≤ pbwWeight b w (u * v) := by
  cases hm : pbwWeight b w u using WithTop.recTopCoe with
  | top =>
    have hu : u = 0 := (pbwWeight_eq_top_iff b w u).mp hm
    subst hu
    simp
  | coe m =>
    cases hn : pbwWeight b w v using WithTop.recTopCoe with
    | top =>
      have hv : v = 0 := (pbwWeight_eq_top_iff b w v).mp hn
      subst hv
      simp
    | coe n =>
      have hu : u ∈ b.weightedPBWFiltration w m :=
        (coe_le_pbwWeight_iff b w m u).mp (by rw [hm]; simp)
      have hv : v ∈ b.weightedPBWFiltration w n :=
        (coe_le_pbwWeight_iff b w n v).mp (by rw [hn]; simp)
      have hmul : ((m + n : ℕ) : WithTop ℕ) ≤ pbwWeight b w (u * v) :=
        (coe_le_pbwWeight_iff b w (m + n) (u * v)).mpr
          (b.mul_mem_weightedPBWFiltration w hbracket hu hv)
      have hcast : (WithTop.some m : WithTop ℕ) + WithTop.some n =
          ((m + n : ℕ) : WithTop ℕ) := by
        simp
      rw [hcast]
      exact hmul

/-- The weighted enveloping ideal $\mathfrak{U}^m(\mathfrak{L}) = \{u \mid \omega(u) > m\}$,
defined as `b.weightedPBWIdeal w hbracket (m + 1)`. -/
noncomputable def weightedEnvelopingIdeal {R : Type u} {L : Type v} {ι : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LinearOrder ι] (b : Module.Basis ι R L) (w : ι → ℕ)
    (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0) (m : ℕ) :
    Ideal (UniversalEnvelopingAlgebra R L) :=
  b.weightedPBWIdeal w hbracket (m + 1)

/-- Unfolding lemma for `weightedEnvelopingIdeal`. -/
theorem weightedEnvelopingIdeal_def {R : Type u} {L : Type v} {ι : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LinearOrder ι] (b : Module.Basis ι R L) (w : ι → ℕ)
    (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0) (m : ℕ) :
    weightedEnvelopingIdeal b w hbracket m = b.weightedPBWIdeal w hbracket (m + 1) := by
  rfl

/-- `weightedEnvelopingIdeal b w hbracket m` is a two-sided ideal of the enveloping algebra. -/
instance weightedEnvelopingIdeal_isTwoSided {R : Type u} {L : Type v} {ι : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LinearOrder ι] (b : Module.Basis ι R L) (w : ι → ℕ)
    (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0) (m : ℕ) :
    (weightedEnvelopingIdeal b w hbracket m).IsTwoSided := by
  rw [weightedEnvelopingIdeal_def]
  infer_instance

/-- Membership in `weightedEnvelopingIdeal b w hbracket m` is equivalent to strict lower bound
`(m : WithTop ℕ) < pbwWeight b w u`. -/
@[simp, grind =]
theorem mem_weightedEnvelopingIdeal_iff_lt_pbwWeight {R : Type u} {L : Type v} {ι : Type*}
    [CommRing R] [LieRing L] [LieAlgebra R L] [LinearOrder ι] (b : Module.Basis ι R L)
    (w : ι → ℕ) (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0) (m : ℕ)
    (u : UniversalEnvelopingAlgebra R L) :
    u ∈ weightedEnvelopingIdeal b w hbracket m ↔ (m : WithTop ℕ) < pbwWeight b w u := by
  rw [weightedEnvelopingIdeal_def, b.mem_weightedPBWIdeal_iff, ← coe_le_pbwWeight_iff]
  cases pbwWeight b w u using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    have hcoe : (WithTop.some k : WithTop ℕ) = (k : WithTop ℕ) := by simp
    have h1 : ((m + 1 : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ) ↔ m + 1 ≤ k := Nat.cast_le
    have h2 : (m : WithTop ℕ) < (k : WithTop ℕ) ↔ m < k := Nat.cast_lt
    rw [hcoe, h1, h2]
    omega

/-- Every weighted PBW quotient `UniversalEnvelopingAlgebra R L ⧸ b.weightedPBWIdeal w hbracket N`
is a free `R`-module via `b.weightedPBWQuotientBasis`. -/
theorem moduleFree_quotient_weightedPBWIdeal {R : Type u} {L : Type v} {ι : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LinearOrder ι] (b : Module.Basis ι R L) (w : ι → ℕ)
    (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0) (N : ℕ) :
    Module.Free R (UniversalEnvelopingAlgebra R L ⧸ b.weightedPBWIdeal w hbracket N) :=
  Module.Free.of_basis (b.weightedPBWQuotientBasis w hbracket N)

/-- Over an integral domain `R`, every weighted PBW ideal `b.weightedPBWIdeal w hbracket N` is an
isolated `R`-submodule of `UniversalEnvelopingAlgebra R L`. -/
theorem isIsolatedSubmodule_weightedPBWIdeal {R : Type u} {L : Type v} {ι : Type*} [CommRing R]
    [IsDomain R] [LieRing L] [LieAlgebra R L] [LinearOrder ι] (b : Module.Basis ι R L)
    (w : ι → ℕ) (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0) (N : ℕ) :
    IsIsolatedSubmodule R ((b.weightedPBWIdeal w hbracket N).restrictScalars R) := by
  rw [isIsolatedSubmodule_def]
  intro r hr u hru
  rw [Submodule.restrictScalars_mem, b.mem_weightedPBWIdeal_iff,
    b.mem_weightedPBWFiltration_iff] at hru ⊢
  intro α hα
  have hmul : r * b.pbwBasis.repr u α = 0 := by
    simpa [map_smul, smul_eq_mul] using hru α hα
  exact (mul_eq_zero.mp hmul).resolve_left hr

/-- Over an integral domain `R`, `weightedEnvelopingIdeal b w hbracket m` is an isolated
`R`-submodule of `UniversalEnvelopingAlgebra R L`. -/
theorem isIsolatedSubmodule_weightedEnvelopingIdeal {R : Type u} {L : Type v} {ι : Type*}
    [CommRing R] [IsDomain R] [LieRing L] [LieAlgebra R L] [LinearOrder ι]
    (b : Module.Basis ι R L) (w : ι → ℕ)
    (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0) (m : ℕ) :
    IsIsolatedSubmodule R ((weightedEnvelopingIdeal b w hbracket m).restrictScalars R) :=
  isIsolatedSubmodule_weightedPBWIdeal b w hbracket (m + 1)

/-- `b.weightedPBWRepresentation w hbracket N` coincides with `quotientRegularRep` modulo
`b.weightedPBWIdeal w hbracket N`. -/
theorem weightedPBWRepresentation_eq_quotientRegularRep {R : Type u} {L : Type v} {ι : Type*}
    [CommRing R] [LieRing L] [LieAlgebra R L] [LinearOrder ι] (b : Module.Basis ι R L)
    (w : ι → ℕ) (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0) (N : ℕ) :
    b.weightedPBWRepresentation w hbracket N =
      quotientRegularRep R L (b.weightedPBWIdeal w hbracket N) := by
  ext x q
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [b.weightedPBWRepresentation_apply_mk, quotientRegularRep_apply_mk]

/-- For a finite basis `b` with strictly positive weights `w` over a nontrivial commutative ring,
the `R`-rank of `UniversalEnvelopingAlgebra R L ⧸ b.weightedPBWIdeal w hbracket (m + 1)` equals
the number of exponent tuples `α` of weight at most `m`. -/
theorem finrank_quotient_weightedPBWIdeal_eq_card {R : Type u} {L : Type v} {ι : Type*}
    [CommRing R] [Nontrivial R] [LieRing L] [LieAlgebra R L] [LinearOrder ι] [Finite ι]
    (b : Module.Basis ι R L) (w : ι → ℕ) (hpos : ∀ i, 0 < w i)
    (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0) (m : ℕ) :
    Module.finrank R (UniversalEnvelopingAlgebra R L ⧸ b.weightedPBWIdeal w hbracket (m + 1)) =
      Nat.card { α : ι →₀ ℕ // Finsupp.weight w α ≤ m } := by
  classical
  have : StrongRankCondition R := commRing_strongRankCondition R
  have hfin : Finite { α : ι →₀ ℕ // Finsupp.weight w α < m + 1 } :=
    (Finsupp.finite_of_nat_weight_lt w (fun i ↦ (hpos i).ne') (m + 1)).to_subtype
  let _ : Fintype { α : ι →₀ ℕ // Finsupp.weight w α < m + 1 } := Fintype.ofFinite _
  rw [Module.finrank_eq_card_basis (b.weightedPBWQuotientBasis w hbracket (m + 1)),
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun α ↦ Nat.lt_succ_iff)

/-- For a nontrivial nilpotent `R`-Lie lattice `L` over an integral domain `R` and any adapted
basis `(b, w)` at `c = nilpotencyClass R L`, the quotient by
`b.weightedPBWIdeal w hbracket (c + 1)` is finite and free over `R` of rank at most
`burdeBound (Module.finrank R L)`. -/
theorem finrank_quotient_weightedPBWIdeal_le_burdeBound {R : Type u} {L : Type v} [CommRing R]
    [IsDomain R] [LieRing L] [LieAlgebra R L] [Module.Free R L] [Module.Finite R L]
    [LieRing.IsNilpotent L] [Nontrivial L]
    (b : Module.Basis (Fin (Module.finrank R L)) R L) (w : Fin (Module.finrank R L) → ℕ)
    (hw_bounds : ∀ i, 1 ≤ w i ∧ w i ≤ nilpotencyClass R L)
    (hw_surj : ∀ m, 1 ≤ m → m ≤ nilpotencyClass R L → ∃ i, w i = m)
    (hw_class : 2 ≤ nilpotencyClass R L → 2 ≤ (Finset.univ.filter fun i ↦ w i = 1).card)
    (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0) :
    (Module.finrank R
      (UniversalEnvelopingAlgebra R L ⧸
        b.weightedPBWIdeal w hbracket (nilpotencyClass R L + 1)) : ℝ) ≤
      burdeBound (Module.finrank R L) := by
  have hr : 1 ≤ Module.finrank R L := by
    have : StrongRankCondition R := commRing_strongRankCondition R
    by_contra h0
    have hsub : Subsingleton L :=
      (Module.finrank_eq_zero_iff_of_free R L).mp (Nat.eq_zero_of_not_pos h0)
    exact not_subsingleton L hsub
  have hc : 1 ≤ nilpotencyClass R L := nilpotencyClass_pos R L
  rw [finrank_quotient_weightedPBWIdeal_eq_card b w (fun i ↦ (hw_bounds i).1) hbracket
    (nilpotencyClass R L)]
  exact card_finsupp_weight_le_burdeBound hr hc w hw_bounds hw_surj hw_class

/-- Every nontrivial nilpotent `R`-Lie lattice `L` over a principal ideal domain `R` admits an
adapted basis `(b, w)` such that `b.weightedPBWRepresentation w hbracket (nilpotencyClass R L + 1)`
is an injective nilpotent representation on a finite free `R`-module of rank bounded by
`burdeBound (Module.finrank R L)`. -/
theorem exists_faithful_nilpotent_rep_burdeBound (R : Type u) (L : Type v) [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] [LieRing L] [LieAlgebra R L] [Module.Free R L]
    [Module.Finite R L] [LieRing.IsNilpotent L] [Nontrivial L] :
    ∃ (b : Module.Basis (Fin (Module.finrank R L)) R L) (w : Fin (Module.finrank R L) → ℕ)
      (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0),
      Module.Free R
        (UniversalEnvelopingAlgebra R L ⧸
          b.weightedPBWIdeal w hbracket (nilpotencyClass R L + 1)) ∧
      Module.Finite R
        (UniversalEnvelopingAlgebra R L ⧸
          b.weightedPBWIdeal w hbracket (nilpotencyClass R L + 1)) ∧
      Function.Injective
        (b.weightedPBWRepresentation w hbracket (nilpotencyClass R L + 1)) ∧
      (∀ x : L,
        b.weightedPBWRepresentation w hbracket (nilpotencyClass R L + 1) x ^
          (nilpotencyClass R L + 1) = 0) ∧
      HasFaithfulRepOfDegree R L
        (Module.finrank R
          (UniversalEnvelopingAlgebra R L ⧸
            b.weightedPBWIdeal w hbracket (nilpotencyClass R L + 1))) ∧
      (Module.finrank R
        (UniversalEnvelopingAlgebra R L ⧸
          b.weightedPBWIdeal w hbracket (nilpotencyClass R L + 1)) : ℝ) ≤
        burdeBound (Module.finrank R L) := by
  have : StrongRankCondition R := commRing_strongRankCondition R
  obtain ⟨b, w, _, hw_bounds, _, hbracket, hw_surj, hw_class⟩ := exists_adapted_basis_nilpotent R L
  have hfree : Module.Free R
      (UniversalEnvelopingAlgebra R L ⧸
        b.weightedPBWIdeal w hbracket (nilpotencyClass R L + 1)) :=
    moduleFree_quotient_weightedPBWIdeal b w hbracket (nilpotencyClass R L + 1)
  have hfin : Module.Finite R
      (UniversalEnvelopingAlgebra R L ⧸
        b.weightedPBWIdeal w hbracket (nilpotencyClass R L + 1)) :=
    b.moduleFinite_quotient_weightedPBWIdeal w hbracket (fun i ↦ (hw_bounds i).1)
      (nilpotencyClass R L + 1)
  have hinj : Function.Injective
      (b.weightedPBWRepresentation w hbracket (nilpotencyClass R L + 1)) :=
    b.weightedPBWRepresentation_injective w hbracket (nilpotencyClass R L + 1)
      fun i ↦ Nat.lt_succ_of_le (hw_bounds i).2
  exact ⟨b, w, hbracket, hfree, hfin, hinj,
    b.weightedPBWRepresentation_pow_eq_zero w hbracket (fun i ↦ (hw_bounds i).1)
      (nilpotencyClass R L + 1),
    hasFaithfulRepOfDegree_finrank_of_injective _ hinj,
    finrank_quotient_weightedPBWIdeal_le_burdeBound b w hw_bounds hw_surj hw_class hbracket⟩

/-- **Burde's Bound for Nilpotent Lie Lattices over Principal Ideal Domains**: for any nontrivial
nilpotent `R`-Lie lattice `L` over a principal ideal domain `R`,
`(lieDegree R L : ℝ) ≤ burdeBound (Module.finrank R L)`. -/
theorem lieDegree_nilpotent_le_burdeBound (R : Type u) (L : Type v) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [LieRing L] [LieAlgebra R L] [Module.Free R L] [Module.Finite R L]
    [LieRing.IsNilpotent L] [Nontrivial L] :
    (lieDegree R L : ℝ) ≤ burdeBound (Module.finrank R L) := by
  obtain ⟨_, _, _, _, _, _, _, hrep, hbound⟩ := exists_faithful_nilpotent_rep_burdeBound R L
  exact (Nat.cast_le.mpr (lieDegree_le_of_hasFaithfulRepOfDegree hrep)).trans hbound

end WeightedEnvelopingAndBurdeBound

/-! ### Stability of saturated lower central ideals and weighted PBW ideals under derivations -/

section DerivationStability

/-- Every Lie derivation `D : LieDerivation R L L` maps each term of the lower central series of
`L` into itself. -/
theorem lieDerivation_mapsTo_lowerCentralSeries {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (D : LieDerivation R L L) (k : ℕ) :
    ∀ x ∈ LieModule.lowerCentralSeries R L L k, D x ∈ LieModule.lowerCentralSeries R L L k := by
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro x hx
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    refine Submodule.span_induction
      (p := fun x _ ↦ D x ∈ LieModule.lowerCentralSeries R L L (k + 1)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨y, -, z, hz, rfl⟩
      rw [LieDerivation.apply_lie_eq_add, LieModule.lowerCentralSeries_succ]
      exact add_mem (LieSubmodule.lie_mem_lie trivial (ih z hz))
        (LieSubmodule.lie_mem_lie trivial hz)
    · simp
    · intro a b _ _ ha hb
      rw [map_add]
      exact add_mem ha hb
    · intro r a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ r ha

/-- Over an integral domain `R`, for a torsion-free `R`-Lie algebra `L`, every Lie derivation
`D : LieDerivation R L L` maps each `saturatedLCS₀ R L k` into itself. -/
theorem lieDerivation_mapsTo_saturatedLCS₀ {R : Type u} {L : Type v} [CommRing R] [IsDomain R]
    [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] (D : LieDerivation R L L) (k : ℕ) :
    ∀ x ∈ saturatedLCS₀ R L k, D x ∈ saturatedLCS₀ R L k := by
  intro x hx
  rw [mem_saturatedLCS₀_iff_exists_smul] at hx ⊢
  obtain ⟨r, hr, hrx⟩ := hx
  refine ⟨r, hr, ?_⟩
  rw [← map_smul D r x]
  exact lieDerivation_mapsTo_lowerCentralSeries D k (r • x) hrx

/-- Over an integral domain `R`, for a torsion-free `R`-Lie algebra `L`, every Lie derivation
`D : LieDerivation R L L` maps each one-indexed saturated ideal `saturatedLCS R L i` into itself.
-/
theorem lieDerivation_mapsTo_saturatedLCS {R : Type u} {L : Type v} [CommRing R] [IsDomain R]
    [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] (D : LieDerivation R L L) (i : ℕ) :
    ∀ x ∈ saturatedLCS R L i, D x ∈ saturatedLCS R L i :=
  lieDerivation_mapsTo_saturatedLCS₀ D (i - 1)

private theorem envelopingDerivation_pbwMonomial_mem_weightedPBWFiltration {R : Type u}
    {L : Type v} {ι : Type*} [CommRing R] [IsDomain R] [LieRing L] [LieAlgebra R L]
    [Module.IsTorsionFree R L] [LinearOrder ι] (b : Module.Basis ι R L) (w : ι → ℕ)
    (hmem : ∀ k x, x ∈ saturatedLCS₀ R L k ↔ ∀ i, w i ≤ k → b.repr x i = 0)
    (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0)
    (D : LieDerivation R L L) :
    ∀ l : List ι,
      (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R L D :
          Module.End R (UniversalEnvelopingAlgebra R L))
        (TauCeti.UniversalEnvelopingAlgebra.pbwMonomial R L b l) ∈
        b.weightedPBWFiltration w (l.map w).sum := by
  have hgen (i : ι) :
      UniversalEnvelopingAlgebra.ι R (D (b i)) ∈ b.weightedPBWFiltration w (w i) := by
    rcases Nat.eq_zero_or_pos (w i) with hw0 | hwpos
    · rw [hw0, b.weightedPBWFiltration_zero]; trivial
    · have hbi : b i ∈ saturatedLCS₀ R L (w i - 1) := by
        rw [hmem]
        intro j hj
        have hji : j ≠ i := by intro h; subst j; omega
        simp [b.repr_self, hji.symm]
      have hDbi : D (b i) ∈ saturatedLCS₀ R L (w i - 1) :=
        lieDerivation_mapsTo_saturatedLCS₀ D (w i - 1) (b i) hbi
      refine b.ι_mem_weightedPBWFiltration w (D (b i)) fun j hj ↦ ?_
      by_contra hlt
      exact Finsupp.mem_support_iff.mp hj ((hmem (w i - 1) (D (b i))).mp hDbi j (by omega))
  intro l
  induction l with
  | nil => simp
  | cons i tail ih =>
    rw [TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_cons, List.map_cons, List.sum_cons,
      TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_mul,
      TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_ι]
    have htail : TauCeti.UniversalEnvelopingAlgebra.pbwMonomial R L b tail ∈
        b.weightedPBWFiltration w (tail.map w).sum :=
      b.pbwMonomial_mem_weightedPBWFiltration w hbracket tail le_rfl
    have hbi_mem : UniversalEnvelopingAlgebra.ι R (b i) ∈ b.weightedPBWFiltration w (w i) := by
      rw [← pow_one (UniversalEnvelopingAlgebra.ι R (b i)), ← b.pbwBasis_single i 1]
      exact b.pbwBasis_mem_weightedPBWFiltration w (by simp [Finsupp.weight_single])
    exact add_mem (b.mul_mem_weightedPBWFiltration w hbracket (hgen i) htail)
      (b.mul_mem_weightedPBWFiltration w hbracket hbi_mem ih)

/-- For a torsion-free `R`-Lie algebra `L` over an integral domain `R` and a basis `(b, w)` adapted
to `saturatedLCS₀ R L`, the lifted enveloping derivation `envelopingDerivation R L D` preserves
every step `b.weightedPBWFiltration w N` of the weighted PBW filtration. -/
theorem envelopingDerivation_mapsTo_weightedPBWFiltration {R : Type u} {L : Type v} {ι : Type*}
    [CommRing R] [IsDomain R] [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L]
    [LinearOrder ι] (b : Module.Basis ι R L) (w : ι → ℕ)
    (hmem : ∀ k x, x ∈ saturatedLCS₀ R L k ↔ ∀ i, w i ≤ k → b.repr x i = 0)
    (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0)
    (D : LieDerivation R L L) (N : ℕ) :
    ∀ u ∈ b.weightedPBWFiltration w N,
      (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R L D :
          Module.End R (UniversalEnvelopingAlgebra R L)) u ∈
        b.weightedPBWFiltration w N := by
  classical
  intro u hu
  rw [b.weightedPBWFiltration_def] at hu
  refine Submodule.span_induction (p := fun u _ ↦
      (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R L D :
          Module.End R (UniversalEnvelopingAlgebra R L)) u ∈ b.weightedPBWFiltration w N)
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨α, hα, rfl⟩
    rw [b.pbwBasis_apply]
    have hsum : ((α.toMultiset.sort (· ≤ ·)).map w).sum = Finsupp.weight w α := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq,
        ← Finsupp.weight_toFinsupp, Finsupp.toMultiset_toFinsupp]
    exact b.weightedPBWFiltration_antitone w (hsum ▸ hα)
      (envelopingDerivation_pbwMonomial_mem_weightedPBWFiltration b w hmem hbracket D _)
  · simp
  · intro u₁ u₂ _ _ hu₁ hu₂
    rw [map_add]
    exact add_mem hu₁ hu₂
  · intro r u₁ _ hu₁
    rw [map_smul]
    exact Submodule.smul_mem _ r hu₁

/-- Every lifted Lie derivation `envelopingDerivation R L D` belongs to `TauCeti.stableDerivations`
of `b.weightedPBWIdeal w hbracket N`, so it descends to the quotient algebra along
`TauCeti.derivationQuotientHom`. -/
theorem envelopingDerivation_mem_stableDerivations_weightedPBWIdeal {R : Type u} {L : Type v}
    {ι : Type*} [CommRing R] [IsDomain R] [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L]
    [LinearOrder ι] (b : Module.Basis ι R L) (w : ι → ℕ)
    (hmem : ∀ k x, x ∈ saturatedLCS₀ R L k ↔ ∀ i, w i ≤ k → b.repr x i = 0)
    (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0)
    (D : LieDerivation R L L) (N : ℕ) :
    TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R L D ∈
      TauCeti.stableDerivations R ((b.weightedPBWIdeal w hbracket N).restrictScalars R) := by
  rw [TauCeti.mem_stableDerivations]
  intro u hu
  rw [Submodule.restrictScalars_mem, b.mem_weightedPBWIdeal_iff] at hu ⊢
  exact envelopingDerivation_mapsTo_weightedPBWFiltration b w hmem hbracket D N u hu

/-- Specialization of `envelopingDerivation_mem_stableDerivations_weightedPBWIdeal` to
`weightedEnvelopingIdeal b w hbracket m`. -/
theorem envelopingDerivation_mem_stableDerivations_weightedEnvelopingIdeal {R : Type u}
    {L : Type v} {ι : Type*} [CommRing R] [IsDomain R] [LieRing L] [LieAlgebra R L]
    [Module.IsTorsionFree R L] [LinearOrder ι] (b : Module.Basis ι R L) (w : ι → ℕ)
    (hmem : ∀ k x, x ∈ saturatedLCS₀ R L k ↔ ∀ i, w i ≤ k → b.repr x i = 0)
    (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0)
    (D : LieDerivation R L L) (m : ℕ) :
    TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R L D ∈
      TauCeti.stableDerivations R ((weightedEnvelopingIdeal b w hbracket m).restrictScalars R) :=
  envelopingDerivation_mem_stableDerivations_weightedPBWIdeal b w hmem hbracket D (m + 1)

/-- Lifted Lie derivations do not decrease `pbwWeight` with respect to a basis adapted to
`saturatedLCS₀ R L`. -/
theorem pbwWeight_le_envelopingDerivation {R : Type u} {L : Type v} {ι : Type*} [CommRing R]
    [IsDomain R] [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] [LinearOrder ι]
    (b : Module.Basis ι R L) (w : ι → ℕ)
    (hmem : ∀ k x, x ∈ saturatedLCS₀ R L k ↔ ∀ i, w i ≤ k → b.repr x i = 0)
    (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0)
    (D : LieDerivation R L L) (u : UniversalEnvelopingAlgebra R L) :
    pbwWeight b w u ≤
      pbwWeight b w
        ((TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R L D :
            Module.End R (UniversalEnvelopingAlgebra R L)) u) := by
  cases hm : pbwWeight b w u using WithTop.recTopCoe with
  | top =>
    have hu : u = 0 := (pbwWeight_eq_top_iff b w u).mp hm
    subst hu
    simp
  | coe N =>
    have hu : u ∈ b.weightedPBWFiltration w N :=
      (coe_le_pbwWeight_iff b w N u).mp (by rw [hm]; simp)
    have hcoe : (WithTop.some N : WithTop ℕ) = (N : WithTop ℕ) := by simp
    rw [hcoe, coe_le_pbwWeight_iff]
    exact envelopingDerivation_mapsTo_weightedPBWFiltration b w hmem hbracket D N u hu

/-- Strict PBW weight lower bounds `(m : WithTop ℕ) < pbwWeight b w u` are preserved under lifted
Lie derivations $D^*$, i.e., $D^*(\mathfrak{U}^m(\mathfrak{L})) \subseteq
\mathfrak{U}^m(\mathfrak{L})$. -/
theorem lt_pbwWeight_envelopingDerivation_of_lt {R : Type u} {L : Type v} {ι : Type*} [CommRing R]
    [IsDomain R] [LieRing L] [LieAlgebra R L] [Module.IsTorsionFree R L] [LinearOrder ι]
    (b : Module.Basis ι R L) (w : ι → ℕ)
    (hmem : ∀ k x, x ∈ saturatedLCS₀ R L k ↔ ∀ i, w i ≤ k → b.repr x i = 0)
    (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0)
    (D : LieDerivation R L L) {m : ℕ} {u : UniversalEnvelopingAlgebra R L}
    (hu : (m : WithTop ℕ) < pbwWeight b w u) :
    (m : WithTop ℕ) <
      pbwWeight b w
        ((TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R L D :
            Module.End R (UniversalEnvelopingAlgebra R L)) u) :=
  hu.trans_le (pbwWeight_le_envelopingDerivation b w hmem hbracket D u)

end DerivationStability

end Papers.arxiv_2310_09867
