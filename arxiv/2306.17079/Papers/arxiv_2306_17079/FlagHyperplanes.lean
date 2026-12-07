module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Embeddings and hyperplanes
   of the Lie incidence geometry $A_{n,\{1,n\}}(\mathbb{F})$", arXiv:2306.17079 (v2),
   https://arxiv.org/abs/2306.17079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17079.FlagGeometry
public import Mathlib.Algebra.Field.ZMod

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Maximality of Geometric Hyperplanes of $A_{n,\{1,n\}}(\mathbb{F})$ and Proposition 1.3

This file proves that every geometric hyperplane of $A_{n,\{1,n\}}(\mathbb{F})$ has connected
complement in the collinearity graph—and is therefore a maximal subspace—whenever $n \ge 3$ or
$|\mathbb{F}| \ge 3$ (in particular whenever $|\mathrm{Aut}(\mathbb{F})| > 1$), deduces
Proposition 1.3 characterizing hyperplanes arising from projective embeddings, and constructs the
explicit non-maximal geometric hyperplane over $(n, \mathbb{F}) = (2, \mathbb{F}_2)$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_17079.exists_ne_zero_ne_one_of_nontrivial_aut`: a field with nontrivial
  automorphism group has an element distinct from `0` and `1` (`|F| ≥ 3`).
* `Papers.arxiv_2306_17079.compl_connected_of_isGeometricHyperplane`,
  `Papers.arxiv_2306_17079.isMaximalSubspace_of_isGeometricHyperplane`,
  `Papers.arxiv_2306_17079.isMaximalSubspace_of_isGeometricHyperplane_of_nontrivial_aut`:
  connectedness of `Hᶜ` and maximality of every geometric hyperplane `H` of `lieFlagGeometry n hn F`
  under `3 ≤ n ∨ ∃ c : F, c ≠ 0 ∧ c ≠ 1` (or `[Nontrivial (F ≃+* F)]`).
* `Papers.arxiv_2306_17079.arisesFrom_iff_exists_isProjHyperplane_preimage`,
  `Papers.arxiv_2306_17079.arisesFrom_iff_exists_isProjHyperplane_preimage_of_nontrivial_aut`:
  for every projective embedding `ε` of `lieFlagGeometry n hn F`, a geometric hyperplane arises
  from `ε` iff it is the preimage of a projective hyperplane.
* `Papers.arxiv_2306_17079.fanoCounterexampleHyperplane`,
  `Papers.arxiv_2306_17079.isGeometricHyperplane_fanoCounterexampleHyperplane`,
  `Papers.arxiv_2306_17079.not_isMaximalSubspace_fanoCounterexampleHyperplane`:
  explicit 9-flag geometric hyperplane of `A_{2,{1,2}}(ZMod 2)` strictly contained in a 15-flag
  quasi-singular hyperplane, showing sharpness of the hypothesis `3 ≤ n ∨ ∃ c, c ≠ 0 ∧ c ≠ 1`.

## Source correspondence

* Section 1.3 (`\label{Main0}`, line 177): `compl_connected_of_isGeometricHyperplane`,
  `isMaximalSubspace_of_isGeometricHyperplane`, `arisesFrom_iff_exists_isProjHyperplane_preimage`,
  `arisesFrom_iff_exists_isProjHyperplane_preimage_of_nontrivial_aut`.

## Formalization Notes

* In Section 1.3 (line 175), citing `[Pas, Theorem 1.5]`, it is stated without restriction that
  all geometric hyperplanes of $A_{n,\{1,n\}}(\mathbb{F})$ are maximal subspaces. For
  $(n, \mathbb{F}) = (2, \mathbb{F}_2)$, `fanoCounterexampleHyperplane` is a geometric hyperplane
  strictly contained in a quasi-singular hyperplane
  (`not_isMaximalSubspace_fanoCounterexampleHyperplane`). Adding
  `3 ≤ n ∨ ∃ c : F, c ≠ 0 ∧ c ≠ 1` (or `[Nontrivial (F ≃+* F)]`, which is a standing assumption in
  the paper's main theorems) makes both maximality and Proposition 1.3 hold as stated.
-/

public section

namespace Papers.arxiv_2306_17079

open scoped LinearAlgebra.Projectivization Matrix

/-! ### Field automorphism cardinality lemma -/

/-- A field admitting a nontrivial ring automorphism has at least three elements. -/
theorem exists_ne_zero_ne_one_of_nontrivial_aut (F : Type*) [Field F] [Nontrivial (F ≃+* F)] :
    ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
  by_contra! hall
  obtain ⟨σ₁, σ₂, hne⟩ := exists_pair_ne (F ≃+* F)
  apply hne; ext x
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · rw [hall x hx0]; simp

/-! ### Projective geometry helpers for hyperplane sections -/

section ProjectiveHelpers

variable {F : Type*} [Field F]

private lemma projSubspace_not_subset_union {W : Type*} [AddCommGroup W] [Module F W]
    {S A B : Projectivization.Subspace F W} (hSA : ¬ S ≤ A) (hSB : ¬ S ≤ B) :
    ∃ p : ℙ F W, p ∈ S ∧ p ∉ A ∧ p ∉ B := by
  obtain ⟨p₁, hp₁S, hp₁A⟩ : ∃ p : ℙ F W, p ∈ S ∧ p ∉ A := by
    by_contra! h; exact hSA (fun x hx ↦ h x hx)
  obtain ⟨p₂, hp₂S, hp₂B⟩ : ∃ p : ℙ F W, p ∈ S ∧ p ∉ B := by
    by_contra! h; exact hSB (fun x hx ↦ h x hx)
  by_cases hp₁B : p₁ ∉ B
  · exact ⟨p₁, hp₁S, hp₁A, hp₁B⟩
  rw [not_not] at hp₁B
  by_cases hp₂A : p₂ ∉ A
  · exact ⟨p₂, hp₂S, hp₂A, hp₂B⟩
  rw [not_not] at hp₂A
  have hv₁S : p₁.rep ∈ S.submodule :=
    (Projectivization.Subspace.mem_submodule_iff S p₁.rep_ne_zero).mpr (p₁.mk_rep.symm ▸ hp₁S)
  have hv₂S : p₂.rep ∈ S.submodule :=
    (Projectivization.Subspace.mem_submodule_iff S p₂.rep_ne_zero).mpr (p₂.mk_rep.symm ▸ hp₂S)
  have hv₁A : p₁.rep ∉ A.submodule := fun hmem ↦ hp₁A <|
    p₁.mk_rep ▸ (Projectivization.Subspace.mem_submodule_iff A p₁.rep_ne_zero).mp hmem
  have hv₂B : p₂.rep ∉ B.submodule := fun hmem ↦ hp₂B <|
    p₂.mk_rep ▸ (Projectivization.Subspace.mem_submodule_iff B p₂.rep_ne_zero).mp hmem
  have hv₁B : p₁.rep ∈ B.submodule :=
    (Projectivization.Subspace.mem_submodule_iff B p₁.rep_ne_zero).mpr (p₁.mk_rep.symm ▸ hp₁B)
  have hv₂A : p₂.rep ∈ A.submodule :=
    (Projectivization.Subspace.mem_submodule_iff A p₂.rep_ne_zero).mpr (p₂.mk_rep.symm ▸ hp₂A)
  have huv0 : p₁.rep + p₂.rep ≠ 0 := fun h0 ↦
    hv₁A ((eq_neg_of_add_eq_zero_left h0) ▸ A.submodule.neg_mem hv₂A)
  refine ⟨Projectivization.mk F (p₁.rep + p₂.rep) huv0,
    (Projectivization.Subspace.mem_submodule_iff S huv0).mp (S.submodule.add_mem hv₁S hv₂S),
    fun hmem ↦ hv₁A (by
      simpa using A.submodule.sub_mem
        ((Projectivization.Subspace.mem_submodule_iff A huv0).mpr hmem) hv₂A),
    fun hmem ↦ hv₂B (by
      simpa using B.submodule.sub_mem
        ((Projectivization.Subspace.mem_submodule_iff B huv0).mpr hmem) hv₁B)⟩

private lemma exists_three_points_diff {W : Type*} [AddCommGroup W] [Module F W]
    {S H : Projectivization.Subspace F W} [Module.Finite F H.submodule]
    (hHS : H ≤ S) (hnot : ¬ S ≤ H) (hH : 2 ≤ Module.finrank F H.submodule) :
    ∃ p₁ p₂ p₃ : ℙ F W, p₁ ∈ S ∧ p₂ ∈ S ∧ p₃ ∈ S ∧ p₁ ∉ H ∧ p₂ ∉ H ∧ p₃ ∉ H ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  obtain ⟨p₀, hp₀S, hp₀H⟩ : ∃ p : ℙ F W, p ∈ S ∧ p ∉ H := by
    by_contra! h; exact hnot (fun x hx ↦ h x hx)
  let v := p₀.rep
  have hvS : v ∈ S.submodule :=
    (Projectivization.Subspace.mem_submodule_iff S p₀.rep_ne_zero).mpr (p₀.mk_rep.symm ▸ hp₀S)
  have hvH : v ∉ H.submodule := fun hmem ↦ hp₀H <|
    p₀.mk_rep ▸ (Projectivization.Subspace.mem_submodule_iff H p₀.rep_ne_zero).mp hmem
  let b := Module.finBasis F H.submodule
  let w₁ : W := (b ⟨0, by omega⟩ : W)
  let w₂ : W := (b ⟨1, by omega⟩ : W)
  have hw₁H : w₁ ∈ H.submodule := (b ⟨0, by omega⟩).2
  have hw₂H : w₂ ∈ H.submodule := (b ⟨1, by omega⟩).2
  have hw₁S : w₁ ∈ S.submodule := Projectivization.Subspace.submodule.monotone hHS hw₁H
  have hw₂S : w₂ ∈ S.submodule := Projectivization.Subspace.submodule.monotone hHS hw₂H
  have hw₁0 : w₁ ≠ 0 := Subtype.coe_injective.ne (b.ne_zero ⟨0, by omega⟩)
  have hw₂0 : w₂ ≠ 0 := Subtype.coe_injective.ne (b.ne_zero ⟨1, by omega⟩)
  obtain ⟨hv0, hvw₁0, h12, hv_notH, hvw₁_notH⟩ := add_mem_notMem_iff hvH hw₁H hw₁0
  obtain ⟨hv0', hvw₂0, h13, _, hvw₂_notH⟩ := add_mem_notMem_iff hvH hw₂H hw₂0
  simp only [Projectivization.Subspace.submodule.symm_apply_apply] at hv_notH hvw₁_notH
  simp only [Projectivization.Subspace.submodule.symm_apply_apply] at hvw₂_notH
  have hp0eq : Projectivization.mk F v hv0 = Projectivization.mk F v hv0' := rfl
  refine ⟨Projectivization.mk F v hv0, Projectivization.mk F (v + w₁) hvw₁0,
    Projectivization.mk F (v + w₂) hvw₂0,
    (Projectivization.Subspace.mem_submodule_iff S hv0).mp hvS,
    (Projectivization.Subspace.mem_submodule_iff S hvw₁0).mp (S.submodule.add_mem hvS hw₁S),
    (Projectivization.Subspace.mem_submodule_iff S hvw₂0).mp (S.submodule.add_mem hvS hw₂S),
    hv_notH, hvw₁_notH, hvw₂_notH, h12, hp0eq ▸ h13, fun hEq ↦ ?_⟩
  obtain ⟨d, hd⟩ := (Projectivization.mk_eq_mk_iff' F _ _ hvw₁0 hvw₂0).mp hEq
  by_cases hd1 : d = 1
  · subst hd1; rw [one_smul] at hd
    have hw_eq : w₂ = w₁ := add_left_cancel hd
    have hcoeff := congrArg (fun u : H.submodule ↦ b.repr u ⟨0, by omega⟩)
      (Subtype.ext hw_eq : b ⟨1, by omega⟩ = b ⟨0, by omega⟩)
    simp at hcoeff
  · rw [smul_add] at hd
    have hv_eq : (d - 1) • v = w₁ - d • w₂ := by
      calc (d - 1) • v = d • v - v := by rw [sub_smul, one_smul]
      _ = (v + w₁ - d • w₂) - v := by rw [eq_sub_of_add_eq hd]
      _ = w₁ - d • w₂ := by abel
    have hv_in := H.submodule.smul_mem (d - 1)⁻¹
      (H.submodule.sub_mem hw₁H (H.submodule.smul_mem d hw₂H))
    rw [← hv_eq, inv_smul_smul₀ (sub_ne_zero.mpr hd1)] at hv_in
    exact hvH hv_in

private lemma exists_three_points_diff_of_ne_zero_ne_one {W : Type*} [AddCommGroup W] [Module F W]
    {S H : Projectivization.Subspace F W}
    (hHS : H ≤ S) (hnot : ¬ S ≤ H) (hH : 1 ≤ Module.finrank F H.submodule)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    ∃ p₁ p₂ p₃ : ℙ F W, p₁ ∈ S ∧ p₂ ∈ S ∧ p₃ ∈ S ∧ p₁ ∉ H ∧ p₂ ∉ H ∧ p₃ ∉ H ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  obtain ⟨p₀, hp₀S, hp₀H⟩ : ∃ p : ℙ F W, p ∈ S ∧ p ∉ H := by
    by_contra! h; exact hnot (fun x hx ↦ h x hx)
  let v := p₀.rep
  have hvS : v ∈ S.submodule :=
    (Projectivization.Subspace.mem_submodule_iff S p₀.rep_ne_zero).mpr (p₀.mk_rep.symm ▸ hp₀S)
  have hvH : v ∉ H.submodule := fun hmem ↦ hp₀H <|
    p₀.mk_rep ▸ (Projectivization.Subspace.mem_submodule_iff H p₀.rep_ne_zero).mp hmem
  obtain ⟨w, hwH, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := H.submodule)
    (fun hb ↦ by rw [hb, finrank_bot] at hH; exact Nat.not_succ_le_zero 0 hH)
  have hcwH : c • w ∈ H.submodule := H.submodule.smul_mem c hwH
  have hcw0 : c • w ≠ 0 := smul_ne_zero hc0 hw0
  have hwS : w ∈ S.submodule := Projectivization.Subspace.submodule.monotone hHS hwH
  have hcwS : c • w ∈ S.submodule := Projectivization.Subspace.submodule.monotone hHS hcwH
  obtain ⟨hv0, hvw0, h12, hv_notH, hvw_notH⟩ := add_mem_notMem_iff hvH hwH hw0
  obtain ⟨hv0', hvcw0, h13, _, hvcw_notH⟩ := add_mem_notMem_iff hvH hcwH hcw0
  simp only [Projectivization.Subspace.submodule.symm_apply_apply] at hv_notH hvw_notH
  simp only [Projectivization.Subspace.submodule.symm_apply_apply] at hvcw_notH
  have hp0eq : Projectivization.mk F v hv0 = Projectivization.mk F v hv0' := rfl
  refine ⟨Projectivization.mk F v hv0, Projectivization.mk F (v + w) hvw0,
    Projectivization.mk F (v + c • w) hvcw0,
    (Projectivization.Subspace.mem_submodule_iff S hv0).mp hvS,
    (Projectivization.Subspace.mem_submodule_iff S hvw0).mp (S.submodule.add_mem hvS hwS),
    (Projectivization.Subspace.mem_submodule_iff S hvcw0).mp (S.submodule.add_mem hvS hcwS),
    hv_notH, hvw_notH, hvcw_notH, h12, hp0eq ▸ h13, fun hEq ↦ ?_⟩
  obtain ⟨d, hd⟩ := (Projectivization.mk_eq_mk_iff' F _ _ hvw0 hvcw0).mp hEq
  by_cases hd1 : d = 1
  · subst hd1; rw [one_smul] at hd
    have hw_eq : c • w = w := add_left_cancel hd
    have hsub : (c - 1) • w = 0 := by rw [sub_smul, one_smul, hw_eq, sub_self]
    exact hc1 (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw0))
  · rw [smul_add] at hd
    have hv_eq : (d - 1) • v = w - d • (c • w) := by
      calc (d - 1) • v = d • v - v := by rw [sub_smul, one_smul]
      _ = (v + w - d • (c • w)) - v := by rw [eq_sub_of_add_eq hd]
      _ = w - d • (c • w) := by abel
    have hv_in := H.submodule.smul_mem (d - 1)⁻¹
      (H.submodule.sub_mem hwH (H.submodule.smul_mem d hcwH))
    rw [← hv_eq, inv_smul_smul₀ (sub_ne_zero.mpr hd1)] at hv_in
    exact hvH hv_in

private lemma exists_two_of_three_notMem {W : Type*} [AddCommGroup W] [Module F W]
    {H' : Projectivization.Subspace F W} [Module.Finite F H'.submodule]
    (hH' : Module.finrank F H'.submodule ≤ 1)
    {p₁ p₂ p₃ : ℙ F W} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    ∃ q₁ q₂ : ℙ F W, (q₁ = p₁ ∨ q₁ = p₂ ∨ q₁ = p₃) ∧ (q₂ = p₁ ∨ q₂ = p₂ ∨ q₂ = p₃) ∧
      q₁ ∉ H' ∧ q₂ ∉ H' ∧ q₁ ≠ q₂ := by
  have no_two : ∀ {a b : ℙ F W}, a ≠ b → a ∈ H' → b ∈ H' → False := fun hab ha hb ↦ by
    have hle := Projectivization.Subspace.submodule.monotone
      (Projectivization.joinLine_le_iff.mpr ⟨ha, hb⟩)
    have hfin := Submodule.finrank_mono hle
    rw [Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hab] at hfin
    omega
  by_cases hp₁ : p₁ ∈ H'
  · exact ⟨p₂, p₃, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
      fun h ↦ no_two h12 hp₁ h, fun h ↦ no_two h13 hp₁ h, h23⟩
  · by_cases hp₂ : p₂ ∈ H'
    · exact ⟨p₁, p₃, Or.inl rfl, Or.inr (Or.inr rfl),
        hp₁, fun h ↦ no_two h23 hp₂ h, h13⟩
    · exact ⟨p₁, p₂, Or.inl rfl, Or.inr (Or.inl rfl), hp₁, hp₂, h12⟩

private lemma dual_meet_ne_of_notMem_joinLine {n : ℕ} {p q₁ q₂ : ℙ F (StdVec n F)}
    (hq12 : q₁ ≠ q₂) (hp1 : p ≠ q₁) (hp_not : p ∉ Projectivization.joinLine q₁ q₂) :
    (Projectivization.Subspace.span {p}).dualAnnihilator ⊓
        (Projectivization.Subspace.span {q₁}).dualAnnihilator ≠
      (Projectivization.Subspace.span {p}).dualAnnihilator ⊓
        (Projectivization.Subspace.span {q₂}).dualAnnihilator := by
  rw [← Projectivization.Subspace.dualAnnihilator_sup,
    ← Projectivization.Subspace.dualAnnihilator_sup,
    ← Projectivization.joinLine_eq_sup, ← Projectivization.joinLine_eq_sup,
    ne_eq, Projectivization.Subspace.dualAnnihilator_inj]
  intro hEq
  have hq₂ : q₂ ∈ Projectivization.joinLine p q₁ := hEq ▸ Projectivization.mem_joinLine_right p q₂
  have hle : Projectivization.joinLine q₁ q₂ ≤ Projectivization.joinLine p q₁ :=
    Projectivization.joinLine_le_iff.mpr ⟨Projectivization.mem_joinLine_right p q₁, hq₂⟩
  have hsubEq : (Projectivization.joinLine q₁ q₂).submodule =
      (Projectivization.joinLine p q₁).submodule :=
    Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle)
      ((Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hq12).trans
        (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hp1).symm)
  exact hp_not (Projectivization.Subspace.submodule.injective hsubEq ▸
    Projectivization.mem_joinLine_left p q₁)

private lemma finrank_dualMeet_eq {n : ℕ} (hn : 2 ≤ n) {p q : ℙ F (StdVec n F)} (hpq : p ≠ q) :
    Module.finrank F ((Projectivization.Subspace.span {p}).dualAnnihilator ⊓
      (Projectivization.Subspace.span {q}).dualAnnihilator).submodule = n - 1 := by
  rw [← Projectivization.Subspace.dualAnnihilator_sup, ← Projectivization.joinLine_eq_sup]
  have h := Projectivization.Subspace.finrank_submodule_add_finrank_dualAnnihilator
    (Projectivization.joinLine p q)
  rw [Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hpq] at h
  have hstd : Module.finrank F (StdVec n F) = n + 1 := finrank_stdVec n F
  omega

end ProjectiveHelpers

/-! ### Point and dual sections of a geometric hyperplane -/

section Sections

variable {n : ℕ} {F : Type*} [Field F]

private noncomputable def pointSection (hn : 2 ≤ n) {H : Set (PointHyperplaneFlag n F)}
    (hsub : (lieFlagGeometry n hn F).IsSubspace H)
    (K : Projectivization.Subspace F (StdVec n F)) (hK : IsProjHyperplane K) :
    Projectivization.Subspace F (StdVec n F) where
  carrier := {p : ℙ F (StdVec n F) |
    ∃ hpK : p ∈ K, (⟨p, K, hK, hpK⟩ : PointHyperplaneFlag n F) ∈ H}
  mem_add' := by
    rintro v w hv hw hvw ⟨hvK, hvH⟩ ⟨hwK, hwH⟩
    let pv := Projectivization.mk F v hv
    let pw := Projectivization.mk F w hw
    let pvw := Projectivization.mk F (v + w) hvw
    have hpvwK : pvw ∈ K :=
      (Projectivization.Subspace.mem_submodule_iff K hvw).mp
        (K.submodule.add_mem ((Projectivization.Subspace.mem_submodule_iff K hv).mpr hvK)
          ((Projectivization.Subspace.mem_submodule_iff K hw).mpr hwK))
    refine ⟨hpvwK, ?_⟩
    by_cases hEq : pv = pw
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F w v hw hv).mp hEq.symm
      have hsame : pvw = pv := ((Projectivization.mk_eq_mk_iff' F (v + w) v hvw hv).mpr
        ⟨1 + c, by rw [← hc, add_smul, one_smul]⟩)
      have hflag : (⟨pvw, K, hK, hpvwK⟩ : PointHyperplaneFlag n F) = ⟨pv, K, hK, hvK⟩ :=
        PointHyperplaneFlag.ext hsame rfl
      exact hflag ▸ hvH
    · let ℓ := Projectivization.joinLine pv pw
      have hℓ2 : Module.finrank F ℓ.submodule = 2 :=
        Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hEq
      have hℓK : ℓ ≤ K := Projectivization.joinLine_le_iff.mpr ⟨hvK, hwK⟩
      have hpvw_ℓ : pvw ∈ ℓ := by
        rw [← Projectivization.Subspace.mem_submodule_iff ℓ hvw,
          Projectivization.submodule_joinLine, Projectivization.submodule_mk,
          Projectivization.submodule_mk]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v))
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
      have hne_flag : (⟨pv, K, hK, hvK⟩ : PointHyperplaneFlag n F) ≠ ⟨pw, K, hK, hwK⟩ :=
        fun h ↦ hEq (congrArg PointHyperplaneFlag.point h)
      have hsub_line := hsub.line_subset (pointLine_mem_lines hn hℓ2 hK hℓK)
        ((mem_pointLine_iff).mpr ⟨Projectivization.mem_joinLine_left pv pw, rfl⟩) hvH
        ((mem_pointLine_iff).mpr ⟨Projectivization.mem_joinLine_right pv pw, rfl⟩) hwH hne_flag
      exact hsub_line ((mem_pointLine_iff).mpr ⟨hpvw_ℓ, rfl⟩)

private lemma pointSection_le (hn : 2 ≤ n) {H : Set (PointHyperplaneFlag n F)}
    (hsub : (lieFlagGeometry n hn F).IsSubspace H)
    (K : Projectivization.Subspace F (StdVec n F)) (hK : IsProjHyperplane K) :
    pointSection hn hsub K hK ≤ K := fun _ ⟨hpK, _⟩ ↦ hpK

private lemma finrank_pointSection_eq (hn : 2 ≤ n) {H : Set (PointHyperplaneFlag n F)}
    (hH : (lieFlagGeometry n hn F).IsGeometricHyperplane H)
    {K : Projectivization.Subspace F (StdVec n F)} (hK : IsProjHyperplane K)
    {p₀ : ℙ F (StdVec n F)} (hp₀K : p₀ ∈ K)
    (hp₀H : (⟨p₀, K, hK, hp₀K⟩ : PointHyperplaneFlag n F) ∉ H) :
    Module.finrank F (pointSection hn hH.1 K hK).submodule = n - 1 := by
  let S := pointSection hn hH.1 K hK
  have hSK : S ≤ K := pointSection_le hn hH.1 K hK
  have hp₀S : p₀ ∉ S := fun ⟨_, hmem⟩ ↦ hp₀H hmem
  have hlt : S.submodule < K.submodule := lt_of_le_of_ne
    (Projectivization.Subspace.submodule.monotone hSK) fun hEq ↦ hp₀S <| by
      have hsub : p₀.rep ∈ S.submodule := hEq ▸
        ((Projectivization.Subspace.mem_submodule_iff K p₀.rep_ne_zero).mpr
          (p₀.mk_rep.symm ▸ hp₀K))
      exact p₀.mk_rep ▸ (Projectivization.Subspace.mem_submodule_iff S p₀.rep_ne_zero).mp hsub
  have hKfin : Module.finrank F K.submodule = n := isProjHyperplane_iff_finrank_eq.mp hK
  have hfin_lt : Module.finrank F S.submodule < n := by
    have := Submodule.finrank_lt_finrank_of_lt hlt; omega
  let v := p₀.rep
  have hvS : v ∉ S.submodule := fun hmem ↦ hp₀S <|
    p₀.mk_rep ▸ (Projectivization.Subspace.mem_submodule_iff S p₀.rep_ne_zero).mp hmem
  have hsup : K.submodule ≤ S.submodule ⊔ (F ∙ v) := by
    intro w hwK
    by_cases hw0 : w = 0
    · subst hw0; exact zero_mem _
    let pw := Projectivization.mk F w hw0
    have hpwK : pw ∈ K := (Projectivization.Subspace.mem_submodule_iff K hw0).mp hwK
    by_cases hEq : p₀ = pw
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F w v hw0 p₀.rep_ne_zero).mp
        (by rw [p₀.mk_rep]; exact hEq.symm)
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
    · let ℓ := Projectivization.joinLine p₀ pw
      have hℓ2 : Module.finrank F ℓ.submodule = 2 :=
        Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hEq
      have hℓK : ℓ ≤ K := Projectivization.joinLine_le_iff.mpr ⟨hp₀K, hpwK⟩
      obtain ⟨R, hRℓ, hRH⟩ := hH.2.2 (pointLine ℓ K) (pointLine_mem_lines hn hℓ2 hK hℓK)
      rw [mem_pointLine_iff] at hRℓ
      have hR_mem_S : R.point.rep ∈ S.submodule :=
        (Projectivization.Subspace.mem_submodule_iff S R.point.rep_ne_zero).mpr
          (R.point.mk_rep.symm ▸ ⟨hℓK hRℓ.1, by
            have hflag : (⟨R.point, K, hK, hℓK hRℓ.1⟩ : PointHyperplaneFlag n F) = R :=
              PointHyperplaneFlag.ext rfl hRℓ.2.symm
            rw [hflag]; exact hRH⟩)
      have hR_ℓ : R.point.rep ∈ ℓ.submodule :=
        (Projectivization.Subspace.mem_submodule_iff ℓ R.point.rep_ne_zero).mpr
          (R.point.mk_rep.symm ▸ hRℓ.1)
      rw [Projectivization.submodule_joinLine, Projectivization.submodule_eq p₀,
        Projectivization.submodule_mk, Submodule.mem_sup] at hR_ℓ
      obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := hR_ℓ
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      have hb0 : b ≠ 0 := by
        intro hb; subst hb; rw [zero_smul, add_zero] at hu_eq
        have ha0 : a ≠ 0 := fun ha ↦
          R.point.rep_ne_zero (by rw [← hu_eq, ha, zero_smul])
        have hv_in : v ∈ S.submodule := by
          have := S.submodule.smul_mem a⁻¹ hR_mem_S
          rwa [← hu_eq, inv_smul_smul₀ ha0] at this
        exact hvS hv_in
      have hw_eq : w = b⁻¹ • (R.point.rep - a • v) := by
        rw [← hu_eq, add_sub_cancel_left, inv_smul_smul₀ hb0]
      rw [hw_eq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem (p := S.submodule ⊔ (F ∙ v))
        (Submodule.mem_sup_left hR_mem_S)
        (Submodule.mem_sup_right
          (Submodule.smul_mem (F ∙ v) a (Submodule.mem_span_singleton_self v))))
  have : Module.Finite F S.submodule :=
    Module.Finite.of_injective S.submodule.subtype Subtype.coe_injective
  have : Module.Finite F (F ∙ v) :=
    Module.Finite.of_injective (F ∙ v).subtype Subtype.coe_injective
  have hfin_sup := Submodule.finrank_sup_add_finrank_inf_eq S.submodule (F ∙ v)
  have hfin_K : n ≤ Module.finrank F ↥(S.submodule ⊔ (F ∙ v)) :=
    calc n = Module.finrank F K.submodule := hKfin.symm
      _ ≤ Module.finrank F ↥(S.submodule ⊔ (F ∙ v)) := Submodule.finrank_mono hsup
  have hfin_span : Module.finrank F (F ∙ v) = 1 := finrank_span_singleton p₀.rep_ne_zero
  change Module.finrank F S.submodule = n - 1
  omega

private noncomputable def dualSection (hn : 2 ≤ n) {H : Set (PointHyperplaneFlag n F)}
    (hsub : (lieFlagGeometry n hn F).IsSubspace H) (p : ℙ F (StdVec n F)) :
    Projectivization.Subspace F (Module.Dual F (StdVec n F)) where
  carrier := {ξ : ℙ F (Module.Dual F (StdVec n F)) |
    ∃ hp : p ∈ hyperplaneOfDualPoint ξ,
      (⟨p, hyperplaneOfDualPoint ξ, isProjHyperplane_hyperplaneOfDualPoint ξ, hp⟩ :
        PointHyperplaneFlag n F) ∈ H}
  mem_add' := by
    rintro φ ψ hφ hψ hφψ ⟨hφp, hφH⟩ ⟨hψp, hψH⟩
    let ξ₁ := Projectivization.mk F φ hφ
    let ξ₂ := Projectivization.mk F ψ hψ
    let ξ₃ := Projectivization.mk F (φ + ψ) hφψ
    have hξ₁_ann : ξ₁ ∈ (Projectivization.Subspace.span {p}).dualAnnihilator :=
      mem_hyperplaneOfDualPoint_iff.mp hφp
    have hξ₂_ann : ξ₂ ∈ (Projectivization.Subspace.span {p}).dualAnnihilator :=
      mem_hyperplaneOfDualPoint_iff.mp hψp
    have hξ₃_ann : ξ₃ ∈ (Projectivization.Subspace.span {p}).dualAnnihilator :=
      (Projectivization.Subspace.mem_submodule_iff _ hφψ).mp
        ((Projectivization.Subspace.span {p}).dualAnnihilator.submodule.add_mem
          ((Projectivization.Subspace.mem_submodule_iff _ hφ).mpr hξ₁_ann)
          ((Projectivization.Subspace.mem_submodule_iff _ hψ).mpr hξ₂_ann))
    have hξ₃p : p ∈ hyperplaneOfDualPoint ξ₃ := mem_hyperplaneOfDualPoint_iff.mpr hξ₃_ann
    refine ⟨hξ₃p, ?_⟩
    by_cases hEq : ξ₁ = ξ₂
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F ψ φ hψ hφ).mp hEq.symm
      have hsame : ξ₃ = ξ₁ := (Projectivization.mk_eq_mk_iff' F (φ + ψ) φ hφψ hφ).mpr
        ⟨1 + c, by rw [← hc, add_smul, one_smul]⟩
      have hflag : (⟨p, hyperplaneOfDualPoint ξ₃, isProjHyperplane_hyperplaneOfDualPoint ξ₃,
          hξ₃p⟩ : PointHyperplaneFlag n F) =
          ⟨p, hyperplaneOfDualPoint ξ₁, isProjHyperplane_hyperplaneOfDualPoint ξ₁, hφp⟩ :=
        PointHyperplaneFlag.ext rfl (congrArg hyperplaneOfDualPoint hsame)
      exact hflag ▸ hφH
    · let H₁ := hyperplaneOfDualPoint ξ₁
      let H₂ := hyperplaneOfDualPoint ξ₂
      let L := H₁ ⊓ H₂
      have hH₁₂ : H₁ ≠ H₂ := hyperplaneOfDualPoint_injective.ne hEq
      have hL : Module.finrank F L.submodule = n - 1 :=
        finrank_inf_of_isProjHyperplane_ne (isProjHyperplane_hyperplaneOfDualPoint ξ₁)
          (isProjHyperplane_hyperplaneOfDualPoint ξ₂) hH₁₂
      have hpL : p ∈ L := ⟨hφp, hψp⟩
      have hne_flag : (⟨p, H₁, isProjHyperplane_hyperplaneOfDualPoint ξ₁, hφp⟩ :
          PointHyperplaneFlag n F) ≠
          ⟨p, H₂, isProjHyperplane_hyperplaneOfDualPoint ξ₂, hψp⟩ :=
        fun h ↦ hH₁₂ (congrArg PointHyperplaneFlag.hyperplane h)
      have hsub_line := hsub.line_subset (hyperplaneLine_mem_lines hn hL hpL)
        ((mem_hyperplaneLine_iff).mpr ⟨rfl, fun _ h ↦ h.1⟩) hφH
        ((mem_hyperplaneLine_iff).mpr ⟨rfl, fun _ h ↦ h.2⟩) hψH hne_flag
      have hL_le : L ≤ hyperplaneOfDualPoint ξ₃ := by
        rw [← Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff,
          dualAnnihilator_hyperplaneOfDualPoint, Projectivization.Subspace.dualAnnihilator_inf,
          dualAnnihilator_hyperplaneOfDualPoint, dualAnnihilator_hyperplaneOfDualPoint,
          Projectivization.Subspace.span_le_subspace_iff, Set.singleton_subset_iff]
        dsimp only [ξ₁, ξ₂, ξ₃]
        rw [SetLike.mem_coe, ← Projectivization.joinLine_eq_sup,
          ← Projectivization.Subspace.mem_submodule_iff _ hφψ,
          Projectivization.submodule_joinLine, Projectivization.submodule_mk,
          Projectivization.submodule_mk]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self φ))
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self ψ))
      exact hsub_line ((mem_hyperplaneLine_iff).mpr ⟨rfl, hL_le⟩)

private lemma dualSection_le (hn : 2 ≤ n) {H : Set (PointHyperplaneFlag n F)}
    (hsub : (lieFlagGeometry n hn F).IsSubspace H) (p : ℙ F (StdVec n F)) :
    dualSection hn hsub p ≤ (Projectivization.Subspace.span {p}).dualAnnihilator :=
  fun _ ⟨hp, _⟩ ↦ mem_hyperplaneOfDualPoint_iff.mp hp

private lemma finrank_dualSection_eq (hn : 2 ≤ n) {H : Set (PointHyperplaneFlag n F)}
    (hH : (lieFlagGeometry n hn F).IsGeometricHyperplane H)
    {p : ℙ F (StdVec n F)} {K : Projectivization.Subspace F (StdVec n F)} (hK : IsProjHyperplane K)
    (hpK : p ∈ K) (hpH : (⟨p, K, hK, hpK⟩ : PointHyperplaneFlag n F) ∉ H) :
    Module.finrank F (dualSection hn hH.1 p).submodule = n - 1 := by
  let S := dualSection hn hH.1 p
  let A := (Projectivization.Subspace.span {p}).dualAnnihilator
  have hSA : S ≤ A := dualSection_le hn hH.1 p
  have hAfin : Module.finrank F A.submodule = n := by
    have h := Projectivization.Subspace.finrank_submodule_add_finrank_dualAnnihilator
      (Projectivization.Subspace.span {p})
    rw [Projectivization.Subspace.submodule_span_singleton, Projectivization.finrank_submodule,
      finrank_stdVec] at h
    have hn1 : 1 ≤ n := by omega
    change Module.finrank F (Projectivization.Subspace.span {p}).dualAnnihilator.submodule = n
    omega
  obtain ⟨ξ₀, rfl⟩ := exists_dualPoint_hyperplaneOfDualPoint hK
  have hξ₀A : ξ₀ ∈ A := mem_hyperplaneOfDualPoint_iff.mp hpK
  have hξ₀S : ξ₀ ∉ S := fun ⟨_, hmem⟩ ↦ hpH hmem
  have hlt : S.submodule < A.submodule := lt_of_le_of_ne
    (Projectivization.Subspace.submodule.monotone hSA) fun hEq ↦ hξ₀S <| by
      have hsub : ξ₀.rep ∈ S.submodule := hEq ▸
        ((Projectivization.Subspace.mem_submodule_iff A ξ₀.rep_ne_zero).mpr
          (ξ₀.mk_rep.symm ▸ hξ₀A))
      exact ξ₀.mk_rep ▸ (Projectivization.Subspace.mem_submodule_iff S ξ₀.rep_ne_zero).mp hsub
  have hfin_lt : Module.finrank F S.submodule < n := by
    have := Submodule.finrank_lt_finrank_of_lt hlt; omega
  let φ := ξ₀.rep
  have hφS : φ ∉ S.submodule := fun hmem ↦ hξ₀S <|
    ξ₀.mk_rep ▸ (Projectivization.Subspace.mem_submodule_iff S ξ₀.rep_ne_zero).mp hmem
  have hsup : A.submodule ≤ S.submodule ⊔ (F ∙ φ) := by
    intro ψ hψA
    by_cases hψ0 : ψ = 0
    · subst hψ0; exact zero_mem _
    let ξψ := Projectivization.mk F ψ hψ0
    have hξψA : ξψ ∈ A := (Projectivization.Subspace.mem_submodule_iff A hψ0).mp hψA
    by_cases hEq : ξ₀ = ξψ
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F ψ φ hψ0 ξ₀.rep_ne_zero).mp
        (by rw [ξ₀.mk_rep]; exact hEq.symm)
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
    · let H₁ := hyperplaneOfDualPoint ξ₀
      let H₂ := hyperplaneOfDualPoint ξψ
      let L := H₁ ⊓ H₂
      have hL : Module.finrank F L.submodule = n - 1 :=
        finrank_inf_of_isProjHyperplane_ne (isProjHyperplane_hyperplaneOfDualPoint ξ₀)
          (isProjHyperplane_hyperplaneOfDualPoint ξψ) (hyperplaneOfDualPoint_injective.ne hEq)
      have hpL : p ∈ L := ⟨hpK, mem_hyperplaneOfDualPoint_iff.mpr hξψA⟩
      obtain ⟨R, hRL, hRH⟩ := hH.2.2 (hyperplaneLine p L) (hyperplaneLine_mem_lines hn hL hpL)
      rw [mem_hyperplaneLine_iff] at hRL
      obtain ⟨ξR, hξR⟩ := exists_dualPoint_hyperplaneOfDualPoint R.isHyperplane
      have hξR_mem_S : ξR.rep ∈ S.submodule :=
        (Projectivization.Subspace.mem_submodule_iff S ξR.rep_ne_zero).mpr
          (ξR.mk_rep.symm ▸ ⟨by rw [← hξR, ← hRL.1]; exact R.incident, by
            have hflag : (⟨p, hyperplaneOfDualPoint ξR, isProjHyperplane_hyperplaneOfDualPoint ξR,
                by rw [← hξR, ← hRL.1]; exact R.incident⟩ : PointHyperplaneFlag n F) = R :=
              PointHyperplaneFlag.ext hRL.1.symm hξR.symm
            rw [hflag]; exact hRH⟩)
      have hξR_join : ξR ∈ Projectivization.joinLine ξ₀ ξψ := by
        have hL_le : L ≤ hyperplaneOfDualPoint ξR := hξR ▸ hRL.2
        have h2 := Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr hL_le
        rw [dualAnnihilator_hyperplaneOfDualPoint, Projectivization.Subspace.dualAnnihilator_inf,
          dualAnnihilator_hyperplaneOfDualPoint, dualAnnihilator_hyperplaneOfDualPoint,
          ← Projectivization.joinLine_eq_sup, Projectivization.Subspace.span_le_subspace_iff,
          Set.singleton_subset_iff] at h2
        exact h2
      have hξR_sup : ξR.rep ∈ (F ∙ φ) ⊔ (F ∙ ψ) := by
        rw [← Projectivization.submodule_eq ξ₀, ← Projectivization.submodule_mk ψ hψ0,
          ← Projectivization.submodule_joinLine]
        exact (Projectivization.Subspace.mem_submodule_iff _ ξR.rep_ne_zero).mpr
          (ξR.mk_rep.symm ▸ hξR_join)
      rw [Submodule.mem_sup] at hξR_sup
      obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := hξR_sup
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      have hb0 : b ≠ 0 := by
        intro hb; subst hb; rw [zero_smul, add_zero] at hu_eq
        have ha0 : a ≠ 0 := fun ha ↦
          ξR.rep_ne_zero (by rw [← hu_eq, ha, zero_smul])
        have hφ_in : φ ∈ S.submodule := by
          have := S.submodule.smul_mem a⁻¹ hξR_mem_S
          rwa [← hu_eq, inv_smul_smul₀ ha0] at this
        exact hφS hφ_in
      have hψ_eq : ψ = b⁻¹ • (ξR.rep - a • φ) := by
        rw [← hu_eq, add_sub_cancel_left, inv_smul_smul₀ hb0]
      rw [hψ_eq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem (p := S.submodule ⊔ (F ∙ φ))
        (Submodule.mem_sup_left hξR_mem_S)
        (Submodule.mem_sup_right
          (Submodule.smul_mem (F ∙ φ) a (Submodule.mem_span_singleton_self φ))))
  have : Module.Finite F S.submodule :=
    Module.Finite.of_injective S.submodule.subtype Subtype.coe_injective
  have : Module.Finite F (F ∙ φ) :=
    Module.Finite.of_injective (F ∙ φ).subtype Subtype.coe_injective
  have hfin_sup := Submodule.finrank_sup_add_finrank_inf_eq S.submodule (F ∙ φ)
  have hfin_A : n ≤ Module.finrank F ↥(S.submodule ⊔ (F ∙ φ)) :=
    calc n = Module.finrank F A.submodule := hAfin.symm
      _ ≤ Module.finrank F ↥(S.submodule ⊔ (F ∙ φ)) := Submodule.finrank_mono hsup
  have hfin_span : Module.finrank F (F ∙ φ) = 1 := finrank_span_singleton ξ₀.rep_ne_zero
  change Module.finrank F S.submodule = n - 1
  omega

end Sections

/-! ### Complement connectedness and maximality of geometric hyperplanes -/

section Maximality

variable {n : ℕ} {F : Type*} [Field F]

private lemma compl_step {hn : 2 ≤ n} {H : Set (PointHyperplaneFlag n F)}
    {X Y : PointHyperplaneFlag n F} (hXH : X ∈ Hᶜ) (hYH : Y ∈ Hᶜ)
    (hsh : X.point = Y.point ∨ X.hyperplane = Y.hyperplane) :
    Relation.ReflTransGen
      (fun a b : PointHyperplaneFlag n F ↦
        a ∈ Hᶜ ∧ b ∈ Hᶜ ∧ (lieFlagGeometry n hn F).collinearGraph.Adj a b) X Y := by
  by_cases hXY : X = Y
  · rw [hXY]
  · exact Relation.ReflTransGen.single
      ⟨hXH, hYH, (lieFlagGeometry_collinearGraph_adj hn).mpr ⟨hXY, hsh⟩⟩

private lemma compl_rel_symm {hn : 2 ≤ n} {H : Set (PointHyperplaneFlag n F)}
    {X Y : PointHyperplaneFlag n F}
    (h : Relation.ReflTransGen
      (fun a b : PointHyperplaneFlag n F ↦
        a ∈ Hᶜ ∧ b ∈ Hᶜ ∧ (lieFlagGeometry n hn F).collinearGraph.Adj a b) X Y) :
    Relation.ReflTransGen
      (fun a b : PointHyperplaneFlag n F ↦
        a ∈ Hᶜ ∧ b ∈ Hᶜ ∧ (lieFlagGeometry n hn F).collinearGraph.Adj a b) Y X := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ huv ih =>
    exact (Relation.ReflTransGen.single
      (r := fun a b ↦ a ∈ Hᶜ ∧ b ∈ Hᶜ ∧ (lieFlagGeometry n hn F).collinearGraph.Adj a b)
      ⟨huv.2.1, huv.1, huv.2.2.symm⟩).trans ih

private lemma compl_dual_bridge {hn : 2 ≤ n} {H : Set (PointHyperplaneFlag n F)}
    (hsub : (lieFlagGeometry n hn F).IsSubspace H)
    {p q : ℙ F (StdVec n F)}
    {K L : Projectivization.Subspace F (StdVec n F)}
    (hK : IsProjHyperplane K) (hL : IsProjHyperplane L)
    (hpK : p ∈ K) (hqL : q ∈ L)
    (hPK : (⟨p, K, hK, hpK⟩ : PointHyperplaneFlag n F) ∈ Hᶜ)
    (hQL : (⟨q, L, hL, hqL⟩ : PointHyperplaneFlag n F) ∈ Hᶜ)
    (hnot_p : ¬ ((Projectivization.Subspace.span {p}).dualAnnihilator ⊓
        (Projectivization.Subspace.span {q}).dualAnnihilator ≤ dualSection hn hsub p))
    (hnot_q : ¬ ((Projectivization.Subspace.span {p}).dualAnnihilator ⊓
        (Projectivization.Subspace.span {q}).dualAnnihilator ≤ dualSection hn hsub q)) :
    Relation.ReflTransGen
      (fun a b : PointHyperplaneFlag n F ↦
        a ∈ Hᶜ ∧ b ∈ Hᶜ ∧ (lieFlagGeometry n hn F).collinearGraph.Adj a b)
      ⟨p, K, hK, hpK⟩ ⟨q, L, hL, hqL⟩ := by
  obtain ⟨ξ, hξ_meet, hξ_p, hξ_q⟩ := projSubspace_not_subset_union hnot_p hnot_q
  let M := hyperplaneOfDualPoint ξ
  have hM : IsProjHyperplane M := isProjHyperplane_hyperplaneOfDualPoint ξ
  have hpM : p ∈ M := mem_hyperplaneOfDualPoint_iff.mpr hξ_meet.1
  have hqM : q ∈ M := mem_hyperplaneOfDualPoint_iff.mpr hξ_meet.2
  have hPM : (⟨p, M, hM, hpM⟩ : PointHyperplaneFlag n F) ∈ Hᶜ := fun hmem ↦ hξ_p ⟨hpM, hmem⟩
  have hQM : (⟨q, M, hM, hqM⟩ : PointHyperplaneFlag n F) ∈ Hᶜ := fun hmem ↦ hξ_q ⟨hqM, hmem⟩
  exact ((compl_step hPK hPM (Or.inl rfl)).trans (compl_step hPM hQM (Or.inr rfl))).trans
    (compl_step hQM hQL (Or.inl rfl))

private lemma compl_pigeonhole_3x2 {hn : 2 ≤ n} {H : Set (PointHyperplaneFlag n F)}
    (hH : (lieFlagGeometry n hn F).IsGeometricHyperplane H)
    {P Q : PointHyperplaneFlag n F} (hPH : P ∈ Hᶜ) (hQH : Q ∈ Hᶜ)
    {p₁ p₂ p₃ : ℙ F (StdVec n F)}
    (hp₁K : p₁ ∈ P.hyperplane) (hp₂K : p₂ ∈ P.hyperplane) (hp₃K : p₃ ∈ P.hyperplane)
    (hp₁L : p₁ ∉ Q.hyperplane) (hp₂L : p₂ ∉ Q.hyperplane) (hp₃L : p₃ ∉ Q.hyperplane)
    (hp₁S : p₁ ∉ pointSection hn hH.1 P.hyperplane P.isHyperplane)
    (hp₂S : p₂ ∉ pointSection hn hH.1 P.hyperplane P.isHyperplane)
    (hp₃S : p₃ ∉ pointSection hn hH.1 P.hyperplane P.isHyperplane)
    (hp12 : p₁ ≠ p₂) (hp13 : p₁ ≠ p₃) (hp23 : p₂ ≠ p₃)
    {q₁ q₂ : ℙ F (StdVec n F)}
    (hq₁L : q₁ ∈ Q.hyperplane) (hq₂L : q₂ ∈ Q.hyperplane)
    (hq₁K : q₁ ∉ P.hyperplane) (hq₂K : q₂ ∉ P.hyperplane)
    (hq₁S : q₁ ∉ pointSection hn hH.1 Q.hyperplane Q.isHyperplane)
    (hq₂S : q₂ ∉ pointSection hn hH.1 Q.hyperplane Q.isHyperplane)
    (hq12 : q₁ ≠ q₂) :
    Relation.ReflTransGen
      (fun a b : PointHyperplaneFlag n F ↦
        a ∈ Hᶜ ∧ b ∈ Hᶜ ∧ (lieFlagGeometry n hn F).collinearGraph.Adj a b) P Q := by
  let meet : ℙ F (StdVec n F) → ℙ F (StdVec n F) →
      Projectivization.Subspace F (Module.Dual F (StdVec n F)) :=
    fun x y ↦ (Projectivization.Subspace.span {x}).dualAnnihilator ⊓
      (Projectivization.Subspace.span {y}).dualAnnihilator
  have choose_q : ∀ {p : ℙ F (StdVec n F)}, p ∈ P.hyperplane → p ∉ Q.hyperplane →
      p ∉ pointSection hn hH.1 P.hyperplane P.isHyperplane →
      ¬ meet p q₁ ≤ dualSection hn hH.1 p ∨ ¬ meet p q₂ ≤ dualSection hn hH.1 p := by
    intro p hpK hpL hpS
    have hp_not_join : p ∉ Projectivization.joinLine q₁ q₂ := fun hmem ↦
      hpL (Projectivization.joinLine_le_iff.mpr ⟨hq₁L, hq₂L⟩ hmem)
    have hpq₁ : p ≠ q₁ := fun h ↦ hpL (h ▸ hq₁L)
    have hpq₂ : p ≠ q₂ := fun h ↦ hpL (h ▸ hq₂L)
    have hne_meet : meet p q₁ ≠ meet p q₂ :=
      dual_meet_ne_of_notMem_joinLine hq12 hpq₁ hp_not_join
    have hPK_not : (⟨p, P.hyperplane, P.isHyperplane, hpK⟩ : PointHyperplaneFlag n F) ∈ Hᶜ :=
      fun hmem ↦ hpS ⟨hpK, hmem⟩
    have hdp := finrank_dualSection_eq hn hH P.isHyperplane hpK hPK_not
    have hdm₁ := finrank_dualMeet_eq hn hpq₁
    have hdm₂ := finrank_dualMeet_eq hn hpq₂
    by_cases h1 : meet p q₁ ≤ dualSection hn hH.1 p
    · right; intro h2; apply hne_meet
      have he1 := Projectivization.Subspace.submodule.injective
        (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone h1)
          (hdm₁.trans hdp.symm))
      have he2 := Projectivization.Subspace.submodule.injective
        (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone h2)
          (hdm₂.trans hdp.symm))
      exact he1.trans he2.symm
    · exact Or.inl h1
  have choose_p : ∀ {pₐ p_b q : ℙ F (StdVec n F)}, pₐ ≠ p_b →
      pₐ ∈ P.hyperplane → p_b ∈ P.hyperplane →
      q ∈ Q.hyperplane → q ∉ P.hyperplane →
      q ∉ pointSection hn hH.1 Q.hyperplane Q.isHyperplane →
      ¬ meet pₐ q ≤ dualSection hn hH.1 q ∨ ¬ meet p_b q ≤ dualSection hn hH.1 q := by
    intro pₐ p_b q hpab hpₐK hp_bK hqL hqK hqS
    have hq_not_join : q ∉ Projectivization.joinLine pₐ p_b := fun hmem ↦
      hqK (Projectivization.joinLine_le_iff.mpr ⟨hpₐK, hp_bK⟩ hmem)
    have hqpa : q ≠ pₐ := fun h ↦ hqK (h ▸ hpₐK)
    have hqpb : q ≠ p_b := fun h ↦ hqK (h ▸ hp_bK)
    have hne_meet : meet pₐ q ≠ meet p_b q := by
      have hne := dual_meet_ne_of_notMem_joinLine hpab hqpa hq_not_join
      have h1 : (Projectivization.Subspace.span {q}).dualAnnihilator ⊓
          (Projectivization.Subspace.span {pₐ}).dualAnnihilator = meet pₐ q :=
        SetLike.ext fun _ ↦ and_comm
      have h2 : (Projectivization.Subspace.span {q}).dualAnnihilator ⊓
          (Projectivization.Subspace.span {p_b}).dualAnnihilator = meet p_b q :=
        SetLike.ext fun _ ↦ and_comm
      rwa [h1, h2] at hne
    have hQL_not : (⟨q, Q.hyperplane, Q.isHyperplane, hqL⟩ : PointHyperplaneFlag n F) ∈ Hᶜ :=
      fun hmem ↦ hqS ⟨hqL, hmem⟩
    have hdq := finrank_dualSection_eq hn hH Q.isHyperplane hqL hQL_not
    have hdmₐ := finrank_dualMeet_eq hn hqpa.symm
    have hdm_b := finrank_dualMeet_eq hn hqpb.symm
    by_cases h1 : meet pₐ q ≤ dualSection hn hH.1 q
    · right; intro h2; apply hne_meet
      have he1 := Projectivization.Subspace.submodule.injective
        (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone h1)
          (hdmₐ.trans hdq.symm))
      have he2 := Projectivization.Subspace.submodule.injective
        (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone h2)
          (hdm_b.trans hdq.symm))
      exact he1.trans he2.symm
    · exact Or.inl h1
  have finish : ∀ {p q : ℙ F (StdVec n F)} (hpK : p ∈ P.hyperplane) (hqL : q ∈ Q.hyperplane)
      (hpS : p ∉ pointSection hn hH.1 P.hyperplane P.isHyperplane)
      (hqS : q ∉ pointSection hn hH.1 Q.hyperplane Q.isHyperplane),
      ¬ meet p q ≤ dualSection hn hH.1 p → ¬ meet p q ≤ dualSection hn hH.1 q →
      Relation.ReflTransGen
        (fun a b : PointHyperplaneFlag n F ↦
          a ∈ Hᶜ ∧ b ∈ Hᶜ ∧ (lieFlagGeometry n hn F).collinearGraph.Adj a b) P Q := by
    intro p q hpK hqL hpS hqS hnp hnq
    have hPK : (⟨p, P.hyperplane, P.isHyperplane, hpK⟩ : PointHyperplaneFlag n F) ∈ Hᶜ :=
      fun hmem ↦ hpS ⟨hpK, hmem⟩
    have hQL : (⟨q, Q.hyperplane, Q.isHyperplane, hqL⟩ : PointHyperplaneFlag n F) ∈ Hᶜ :=
      fun hmem ↦ hqS ⟨hqL, hmem⟩
    exact ((compl_step hPH hPK (Or.inr rfl)).trans
      (compl_dual_bridge hH.1 P.isHyperplane Q.isHyperplane hpK hqL hPK hQL hnp hnq)).trans
      (compl_step hQL hQH (Or.inr rfl))
  rcases choose_q hp₁K hp₁L hp₁S with h11 | h12 <;>
    rcases choose_q hp₂K hp₂L hp₂S with h21 | h22 <;>
    rcases choose_q hp₃K hp₃L hp₃S with h31 | h32
  · rcases choose_p hp12 hp₁K hp₂K hq₁L hq₁K hq₁S with hq | hq
    · exact finish hp₁K hq₁L hp₁S hq₁S h11 hq
    · exact finish hp₂K hq₁L hp₂S hq₁S h21 hq
  · rcases choose_p hp12 hp₁K hp₂K hq₁L hq₁K hq₁S with hq | hq
    · exact finish hp₁K hq₁L hp₁S hq₁S h11 hq
    · exact finish hp₂K hq₁L hp₂S hq₁S h21 hq
  · rcases choose_p hp13 hp₁K hp₃K hq₁L hq₁K hq₁S with hq | hq
    · exact finish hp₁K hq₁L hp₁S hq₁S h11 hq
    · exact finish hp₃K hq₁L hp₃S hq₁S h31 hq
  · rcases choose_p hp23 hp₂K hp₃K hq₂L hq₂K hq₂S with hq | hq
    · exact finish hp₂K hq₂L hp₂S hq₂S h22 hq
    · exact finish hp₃K hq₂L hp₃S hq₂S h32 hq
  · rcases choose_p hp23 hp₂K hp₃K hq₁L hq₁K hq₁S with hq | hq
    · exact finish hp₂K hq₁L hp₂S hq₁S h21 hq
    · exact finish hp₃K hq₁L hp₃S hq₁S h31 hq
  · rcases choose_p hp13 hp₁K hp₃K hq₂L hq₂K hq₂S with hq | hq
    · exact finish hp₁K hq₂L hp₁S hq₂S h12 hq
    · exact finish hp₃K hq₂L hp₃S hq₂S h32 hq
  · rcases choose_p hp12 hp₁K hp₂K hq₂L hq₂K hq₂S with hq | hq
    · exact finish hp₁K hq₂L hp₁S hq₂S h12 hq
    · exact finish hp₂K hq₂L hp₂S hq₂S h22 hq
  · rcases choose_p hp12 hp₁K hp₂K hq₂L hq₂K hq₂S with hq | hq
    · exact finish hp₁K hq₂L hp₁S hq₂S h12 hq
    · exact finish hp₂K hq₂L hp₂S hq₂S h22 hq

private lemma compl_connected_of_ge_three (hn : 3 ≤ n) {H : Set (PointHyperplaneFlag n F)}
    (hH : (lieFlagGeometry n (by omega : 2 ≤ n) F).IsGeometricHyperplane H) :
    ∀ P ∈ Hᶜ, ∀ Q ∈ Hᶜ,
      Relation.ReflTransGen
        (fun a b ↦ a ∈ Hᶜ ∧ b ∈ Hᶜ ∧
          (lieFlagGeometry n (by omega : 2 ≤ n) F).collinearGraph.Adj a b) P Q := by
  have hn2 : 2 ≤ n := by omega
  let rel : PointHyperplaneFlag n F → PointHyperplaneFlag n F → Prop :=
    fun a b ↦ a ∈ Hᶜ ∧ b ∈ Hᶜ ∧ (lieFlagGeometry n hn2 F).collinearGraph.Adj a b
  have wlog_step : ∀ {P Q : PointHyperplaneFlag n F}, P ∈ Hᶜ → Q ∈ Hᶜ →
      P.hyperplane ≠ Q.hyperplane →
      P.hyperplane ⊓ Q.hyperplane ≤ pointSection hn2 hH.1 P.hyperplane P.isHyperplane →
      Relation.ReflTransGen rel P Q := by
    intro P Q hPH hQH hKL hle_K
    let K := P.hyperplane; let hK := P.isHyperplane
    let L := Q.hyperplane; let hL := Q.isHyperplane
    have hSK_fin : Module.finrank F (pointSection hn2 hH.1 K hK).submodule = n - 1 :=
      finrank_pointSection_eq hn2 hH hK P.incident hPH
    have hSL_fin : Module.finrank F (pointSection hn2 hH.1 L hL).submodule = n - 1 :=
      finrank_pointSection_eq hn2 hH hL Q.incident hQH
    have hKL_fin : Module.finrank F (K ⊓ L).submodule = n - 1 :=
      finrank_inf_of_isProjHyperplane_ne hK hL hKL
    have hKL_eq : K ⊓ L = pointSection hn2 hH.1 K hK :=
      Projectivization.Subspace.submodule.injective
        (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle_K)
          (hKL_fin.trans hSK_fin.symm))
    have hnot_K : ¬ K ≤ pointSection hn2 hH.1 K hK := fun hle ↦
      hPH (by
        obtain ⟨hp, hmem⟩ := hle P.incident
        exact (PointHyperplaneFlag.ext rfl rfl :
          (⟨P.point, K, hK, hp⟩ : PointHyperplaneFlag n F) = P) ▸ hmem)
    have hSK2 : 2 ≤ Module.finrank F (pointSection hn2 hH.1 K hK).submodule := by omega
    obtain ⟨p₁, p₂, p₃, hp₁K, hp₂K, hp₃K, hp₁S, hp₂S, hp₃S, hp12, hp13, hp23⟩ :=
      exists_three_points_diff (pointSection_le hn2 hH.1 K hK) hnot_K hSK2
    have hp₁L : p₁ ∉ L := fun hpL ↦ hp₁S (hKL_eq ▸ ⟨hp₁K, hpL⟩)
    have hp₂L : p₂ ∉ L := fun hpL ↦ hp₂S (hKL_eq ▸ ⟨hp₂K, hpL⟩)
    have hp₃L : p₃ ∉ L := fun hpL ↦ hp₃S (hKL_eq ▸ ⟨hp₃K, hpL⟩)
    have hnot_L : ¬ L ≤ pointSection hn2 hH.1 L hL := fun hle ↦
      hQH (by
        obtain ⟨hp, hmem⟩ := hle Q.incident
        exact (PointHyperplaneFlag.ext rfl rfl :
          (⟨Q.point, L, hL, hp⟩ : PointHyperplaneFlag n F) = Q) ▸ hmem)
    obtain ⟨q₁, q₂, hq₁L, hq₂L, hq₁K, hq₂K, hq₁S, hq₂S, hq12⟩ :
        ∃ q₁ q₂ : ℙ F (StdVec n F), q₁ ∈ L ∧ q₂ ∈ L ∧ q₁ ∉ K ∧ q₂ ∉ K ∧
          q₁ ∉ pointSection hn2 hH.1 L hL ∧ q₂ ∉ pointSection hn2 hH.1 L hL ∧ q₁ ≠ q₂ := by
      by_cases hle_L : K ⊓ L ≤ pointSection hn2 hH.1 L hL
      · have hKL_L : K ⊓ L = pointSection hn2 hH.1 L hL :=
          Projectivization.Subspace.submodule.injective
            (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle_L)
              (hKL_fin.trans hSL_fin.symm))
        have hSL2 : 2 ≤ Module.finrank F (pointSection hn2 hH.1 L hL).submodule := by omega
        obtain ⟨r₁, r₂, _, hr₁L, hr₂L, _, hr₁S, hr₂S, _, hr12, _, _⟩ :=
          exists_three_points_diff (pointSection_le hn2 hH.1 L hL) hnot_L hSL2
        exact ⟨r₁, r₂, hr₁L, hr₂L, fun h ↦ hr₁S (hKL_L ▸ ⟨h, hr₁L⟩),
          fun h ↦ hr₂S (hKL_L ▸ ⟨h, hr₂L⟩), hr₁S, hr₂S, hr12⟩
      · have hnot_KL : ¬ L ≤ K ⊓ L := fun hle ↦
          hKL_fin.not_gt (by
            have hLfin : Module.finrank F L.submodule = n := isProjHyperplane_iff_finrank_eq.mp hL
            have := Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hle)
            omega)
        obtain ⟨q₁, hq₁L, hq₁KL, hq₁S⟩ := projSubspace_not_subset_union hnot_KL hnot_L
        have hq₁K : q₁ ∉ K := fun h ↦ hq₁KL ⟨h, hq₁L⟩
        have hmeet_fin : 1 ≤ Module.finrank F ((K ⊓ L) ⊓ pointSection hn2 hH.1 L hL).submodule := by
          have hsup_le : (K ⊓ L).submodule ⊔ (pointSection hn2 hH.1 L hL).submodule ≤
              L.submodule :=
            sup_le (Projectivization.Subspace.submodule.monotone
                fun _ h ↦ (Projectivization.Subspace.mem_inf_iff.mp h).2)
              (Projectivization.Subspace.submodule.monotone (pointSection_le hn2 hH.1 L hL))
          have hfin_sup : Module.finrank F
              ↥((K ⊓ L).submodule ⊔ (pointSection hn2 hH.1 L hL).submodule) ≤ n :=
            calc Module.finrank F ↥((K ⊓ L).submodule ⊔ (pointSection hn2 hH.1 L hL).submodule) ≤
                Module.finrank F L.submodule := Submodule.finrank_mono hsup_le
              _ = n := isProjHyperplane_iff_finrank_eq.mp hL
          have : Module.Finite F (K ⊓ L).submodule :=
            Module.Finite.of_injective (K ⊓ L).submodule.subtype Subtype.coe_injective
          have : Module.Finite F (pointSection hn2 hH.1 L hL).submodule :=
            Module.Finite.of_injective (pointSection hn2 hH.1 L hL).submodule.subtype
              Subtype.coe_injective
          have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
            (K ⊓ L).submodule (pointSection hn2 hH.1 L hL).submodule
          rw [← Projectivization.Subspace.submodule_inf] at hgrass
          omega
        obtain ⟨w, hw_mem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (p := ((K ⊓ L) ⊓ pointSection hn2 hH.1 L hL).submodule)
          (fun hb ↦ by rw [hb, finrank_bot] at hmeet_fin; exact Nat.not_succ_le_zero 0 hmeet_fin)
        rw [Projectivization.Subspace.submodule_inf] at hw_mem
        have hvnotKL : q₁.rep ∉ (K ⊓ L).submodule := fun hmem ↦ hq₁KL <|
          q₁.mk_rep ▸ (Projectivization.Subspace.mem_submodule_iff _ q₁.rep_ne_zero).mp hmem
        have hvnotS : q₁.rep ∉ (pointSection hn2 hH.1 L hL).submodule := fun hmem ↦ hq₁S <|
          q₁.mk_rep ▸ (Projectivization.Subspace.mem_submodule_iff _ q₁.rep_ne_zero).mp hmem
        obtain ⟨hv0, hvw0, hq12, _, hq2_notKL⟩ :=
          add_mem_notMem_iff hvnotKL hw_mem.1 hw0
        obtain ⟨_, hvw0', _, _, hq2_notS⟩ :=
          add_mem_notMem_iff hvnotS hw_mem.2 hw0
        simp only [Projectivization.Subspace.submodule.symm_apply_apply] at hq2_notKL hq2_notS
        have hvq₁ : Projectivization.mk F q₁.rep hv0 = q₁ :=
          ((Projectivization.mk_eq_mk_iff' F _ _ hv0 q₁.rep_ne_zero).mpr
            ⟨1, one_smul _ _⟩).trans q₁.mk_rep
        let q₂ := Projectivization.mk F (q₁.rep + w) hvw0
        have hq₂L : q₂ ∈ L :=
          (Projectivization.Subspace.mem_submodule_iff L hvw0).mp
            (L.submodule.add_mem
              ((Projectivization.Subspace.mem_submodule_iff L q₁.rep_ne_zero).mpr
                (q₁.mk_rep.symm ▸ hq₁L))
              (Projectivization.Subspace.submodule.monotone
                (fun _ h ↦ (Projectivization.Subspace.mem_inf_iff.mp h).2) hw_mem.1))
        exact ⟨q₁, q₂, hq₁L, hq₂L, hq₁K, fun h ↦ hq2_notKL ⟨h, hq₂L⟩, hq₁S,
          (show Projectivization.mk F (q₁.rep + w) hvw0' = q₂ from rfl) ▸ hq2_notS,
          fun hEq ↦ hq12 (hvq₁.trans hEq)⟩
    exact compl_pigeonhole_3x2 hH hPH hQH
      hp₁K hp₂K hp₃K hp₁L hp₂L hp₃L hp₁S hp₂S hp₃S hp12 hp13 hp23
      hq₁L hq₂L hq₁K hq₂K hq₁S hq₂S hq12
  intro P hPH Q hQH
  by_cases hPQ : P = Q
  · rw [hPQ]
  by_cases hKL : P.hyperplane = Q.hyperplane
  · exact compl_step hPH hQH (Or.inr hKL)
  by_cases hle_K : P.hyperplane ⊓ Q.hyperplane ≤ pointSection hn2 hH.1 P.hyperplane P.isHyperplane
  · exact wlog_step hPH hQH hKL hle_K
  by_cases hle_L : P.hyperplane ⊓ Q.hyperplane ≤ pointSection hn2 hH.1 Q.hyperplane Q.isHyperplane
  · have hle_L' :
        Q.hyperplane ⊓ P.hyperplane ≤ pointSection hn2 hH.1 Q.hyperplane Q.isHyperplane := by
      have hcomm : Q.hyperplane ⊓ P.hyperplane = P.hyperplane ⊓ Q.hyperplane :=
        SetLike.ext fun _ ↦ and_comm
      rw [hcomm]; exact hle_L
    exact compl_rel_symm (wlog_step hQH hPH (Ne.symm hKL) hle_L')
  obtain ⟨r, ⟨hrK, hrL⟩, hrSK, hrSL⟩ := projSubspace_not_subset_union hle_K hle_L
  have hRK : (⟨r, P.hyperplane, P.isHyperplane, hrK⟩ : PointHyperplaneFlag n F) ∈ Hᶜ :=
    fun hmem ↦ hrSK ⟨hrK, hmem⟩
  have hRL : (⟨r, Q.hyperplane, Q.isHyperplane, hrL⟩ : PointHyperplaneFlag n F) ∈ Hᶜ :=
    fun hmem ↦ hrSL ⟨hrL, hmem⟩
  exact ((compl_step hPH hRK (Or.inr rfl)).trans (compl_step hRK hRL (Or.inl rfl))).trans
    (compl_step hRL hQH (Or.inr rfl))

private lemma compl_connected_of_dim_two (hn : n = 2) {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    {H : Set (PointHyperplaneFlag n F)}
    (hH : (lieFlagGeometry n (by omega : 2 ≤ n) F).IsGeometricHyperplane H) :
    ∀ P ∈ Hᶜ, ∀ Q ∈ Hᶜ,
      Relation.ReflTransGen
        (fun a b ↦ a ∈ Hᶜ ∧ b ∈ Hᶜ ∧
          (lieFlagGeometry n (by omega : 2 ≤ n) F).collinearGraph.Adj a b) P Q := by
  subst hn
  let rel : PointHyperplaneFlag 2 F → PointHyperplaneFlag 2 F → Prop :=
    fun a b ↦ a ∈ Hᶜ ∧ b ∈ Hᶜ ∧ (lieFlagGeometry 2 le_rfl F).collinearGraph.Adj a b
  have wlog_step : ∀ {P Q : PointHyperplaneFlag 2 F}, P ∈ Hᶜ → Q ∈ Hᶜ →
      P.hyperplane ≠ Q.hyperplane →
      P.hyperplane ⊓ Q.hyperplane ≤ pointSection le_rfl hH.1 P.hyperplane P.isHyperplane →
      Relation.ReflTransGen rel P Q := by
    intro P Q hPH hQH hKL hle_K
    let K := P.hyperplane; let hK := P.isHyperplane
    let L := Q.hyperplane; let hL := Q.isHyperplane
    have hSK_fin : Module.finrank F (pointSection le_rfl hH.1 K hK).submodule = 1 :=
      finrank_pointSection_eq le_rfl hH hK P.incident hPH
    have hSL_fin : Module.finrank F (pointSection le_rfl hH.1 L hL).submodule = 1 :=
      finrank_pointSection_eq le_rfl hH hL Q.incident hQH
    have hKL_fin : Module.finrank F (K ⊓ L).submodule = 1 :=
      finrank_inf_of_isProjHyperplane_ne hK hL hKL
    have hKL_eq : K ⊓ L = pointSection le_rfl hH.1 K hK :=
      Projectivization.Subspace.submodule.injective
        (Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle_K)
          (hKL_fin.trans hSK_fin.symm))
    have hnot_K : ¬ K ≤ pointSection le_rfl hH.1 K hK := fun hle ↦
      hPH (by
        obtain ⟨hp, hmem⟩ := hle P.incident
        exact (PointHyperplaneFlag.ext rfl rfl :
          (⟨P.point, K, hK, hp⟩ : PointHyperplaneFlag 2 F) = P) ▸ hmem)
    have hSK1 : 1 ≤ Module.finrank F (pointSection le_rfl hH.1 K hK).submodule := by omega
    obtain ⟨p₁, p₂, p₃, hp₁K, hp₂K, hp₃K, hp₁S, hp₂S, hp₃S, hp12, hp13, hp23⟩ :=
      exists_three_points_diff_of_ne_zero_ne_one (pointSection_le le_rfl hH.1 K hK) hnot_K
        hSK1 hc0 hc1
    have hp₁L : p₁ ∉ L := fun hpL ↦ hp₁S (hKL_eq ▸ ⟨hp₁K, hpL⟩)
    have hp₂L : p₂ ∉ L := fun hpL ↦ hp₂S (hKL_eq ▸ ⟨hp₂K, hpL⟩)
    have hp₃L : p₃ ∉ L := fun hpL ↦ hp₃S (hKL_eq ▸ ⟨hp₃K, hpL⟩)
    have hnot_KL_L : ¬ L ≤ K ⊓ L := fun hle ↦ by
      have hLfin : Module.finrank F L.submodule = 2 := isProjHyperplane_iff_finrank_eq.mp hL
      have := Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hle)
      omega
    have hKL1 : 1 ≤ Module.finrank F (K ⊓ L).submodule := by omega
    obtain ⟨r₁, r₂, r₃, hr₁L, hr₂L, hr₃L, hr₁KL, hr₂KL, hr₃KL, hr12, hr13, hr23⟩ :=
      exists_three_points_diff_of_ne_zero_ne_one
        (fun _ h ↦ (Projectivization.Subspace.mem_inf_iff.mp h).2) hnot_KL_L hKL1 hc0 hc1
    have hSL_le1 : Module.finrank F (pointSection le_rfl hH.1 L hL).submodule ≤ 1 := by omega
    obtain ⟨q₁, q₂, hq₁_mem, hq₂_mem, hq₁S, hq₂S, hq12⟩ :=
      exists_two_of_three_notMem (H' := pointSection le_rfl hH.1 L hL) hSL_le1 hr12 hr13 hr23
    have hq₁L : q₁ ∈ L := by
      rcases hq₁_mem with rfl | rfl | rfl <;> assumption
    have hq₂L : q₂ ∈ L := by
      rcases hq₂_mem with rfl | rfl | rfl <;> assumption
    have hq₁K : q₁ ∉ K := fun hqK ↦ by
      rcases hq₁_mem with rfl | rfl | rfl
      · exact hr₁KL (Projectivization.Subspace.mem_inf_iff.mpr ⟨hqK, hr₁L⟩)
      · exact hr₂KL (Projectivization.Subspace.mem_inf_iff.mpr ⟨hqK, hr₂L⟩)
      · exact hr₃KL (Projectivization.Subspace.mem_inf_iff.mpr ⟨hqK, hr₃L⟩)
    have hq₂K : q₂ ∉ K := fun hqK ↦ by
      rcases hq₂_mem with rfl | rfl | rfl
      · exact hr₁KL (Projectivization.Subspace.mem_inf_iff.mpr ⟨hqK, hr₁L⟩)
      · exact hr₂KL (Projectivization.Subspace.mem_inf_iff.mpr ⟨hqK, hr₂L⟩)
      · exact hr₃KL (Projectivization.Subspace.mem_inf_iff.mpr ⟨hqK, hr₃L⟩)
    exact compl_pigeonhole_3x2 hH hPH hQH
      hp₁K hp₂K hp₃K hp₁L hp₂L hp₃L hp₁S hp₂S hp₃S hp12 hp13 hp23
      hq₁L hq₂L hq₁K hq₂K hq₁S hq₂S hq12
  intro P hPH Q hQH
  by_cases hPQ : P = Q
  · rw [hPQ]
  by_cases hKL : P.hyperplane = Q.hyperplane
  · exact compl_step hPH hQH (Or.inr hKL)
  by_cases hle_K :
      P.hyperplane ⊓ Q.hyperplane ≤ pointSection le_rfl hH.1 P.hyperplane P.isHyperplane
  · exact wlog_step hPH hQH hKL hle_K
  by_cases hle_L :
      P.hyperplane ⊓ Q.hyperplane ≤ pointSection le_rfl hH.1 Q.hyperplane Q.isHyperplane
  · have hle_L' :
        Q.hyperplane ⊓ P.hyperplane ≤ pointSection le_rfl hH.1 Q.hyperplane Q.isHyperplane := by
      have hcomm : Q.hyperplane ⊓ P.hyperplane = P.hyperplane ⊓ Q.hyperplane :=
        SetLike.ext fun _ ↦ and_comm
      rw [hcomm]; exact hle_L
    exact compl_rel_symm (wlog_step hQH hPH (Ne.symm hKL) hle_L')
  obtain ⟨r, ⟨hrK, hrL⟩, hrSK, hrSL⟩ := projSubspace_not_subset_union hle_K hle_L
  have hRK : (⟨r, P.hyperplane, P.isHyperplane, hrK⟩ : PointHyperplaneFlag 2 F) ∈ Hᶜ :=
    fun hmem ↦ hrSK ⟨hrK, hmem⟩
  have hRL : (⟨r, Q.hyperplane, Q.isHyperplane, hrL⟩ : PointHyperplaneFlag 2 F) ∈ Hᶜ :=
    fun hmem ↦ hrSL ⟨hrL, hmem⟩
  exact ((compl_step hPH hRK (Or.inr rfl)).trans (compl_step hRK hRL (Or.inl rfl))).trans
    (compl_step hRL hQH (Or.inr rfl))

/-- For `3 ≤ n` or `|F| ≥ 3` (`∃ c : F, c ≠ 0 ∧ c ≠ 1`), the complement `Hᶜ` of every geometric
hyperplane `H` of `lieFlagGeometry n hn F` is connected in the collinearity graph. -/
theorem compl_connected_of_isGeometricHyperplane (hn : 2 ≤ n)
    (hndeg : 3 ≤ n ∨ ∃ c : F, c ≠ 0 ∧ c ≠ 1) {H : Set (PointHyperplaneFlag n F)}
    (hH : (lieFlagGeometry n hn F).IsGeometricHyperplane H) :
    ∀ P ∈ Hᶜ, ∀ Q ∈ Hᶜ,
      Relation.ReflTransGen
        (fun a b ↦ a ∈ Hᶜ ∧ b ∈ Hᶜ ∧ (lieFlagGeometry n hn F).collinearGraph.Adj a b) P Q := by
  rcases hndeg with hn3 | ⟨c, hc0, hc1⟩
  · exact compl_connected_of_ge_three hn3 hH
  · by_cases hn3 : 3 ≤ n
    · exact compl_connected_of_ge_three hn3 hH
    · have hn2 : n = 2 := by omega
      exact compl_connected_of_dim_two hn2 hc0 hc1 hH

/-- For `3 ≤ n` or `|F| ≥ 3` (`∃ c : F, c ≠ 0 ∧ c ≠ 1`), every geometric hyperplane of
`lieFlagGeometry n hn F` is a maximal subspace. -/
theorem isMaximalSubspace_of_isGeometricHyperplane (hn : 2 ≤ n)
    (hndeg : 3 ≤ n ∨ ∃ c : F, c ≠ 0 ∧ c ≠ 1) {H : Set (PointHyperplaneFlag n F)}
    (hH : (lieFlagGeometry n hn F).IsGeometricHyperplane H) :
    (lieFlagGeometry n hn F).IsMaximalSubspace H :=
  (lieFlagGeometry n hn F).isMaximalSubspace_of_isGeometricHyperplane_of_compl_connected hH
    (compl_connected_of_isGeometricHyperplane hn hndeg hH)

/-- If `F` has a nontrivial ring automorphism, every geometric hyperplane of
`lieFlagGeometry n hn F` is a maximal subspace. -/
theorem isMaximalSubspace_of_isGeometricHyperplane_of_nontrivial_aut (hn : 2 ≤ n)
    [Nontrivial (F ≃+* F)] {H : Set (PointHyperplaneFlag n F)}
    (hH : (lieFlagGeometry n hn F).IsGeometricHyperplane H) :
    (lieFlagGeometry n hn F).IsMaximalSubspace H :=
  isMaximalSubspace_of_isGeometricHyperplane hn
    (Or.inr (exists_ne_zero_ne_one_of_nontrivial_aut (F := F))) hH

end Maximality

/-! ### Proposition 1.3: arising hyperplanes -/

section Proposition13

/-- For `3 ≤ n` or `|F| ≥ 3`, the geometric hyperplanes of `lieFlagGeometry n hn F` arising from
any projective embedding `ε` are precisely the `ε`-preimages of projective hyperplanes. -/
theorem arisesFrom_iff_exists_isProjHyperplane_preimage {n : ℕ} (hn : 2 ≤ n)
    {F : Type*} [Field F] (hndeg : 3 ≤ n ∨ ∃ c : F, c ≠ 0 ∧ c ≠ 1)
    {D : Type*} [DivisionRing D] {W : Type*} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding (lieFlagGeometry n hn F) D W) {H : Set (PointHyperplaneFlag n F)} :
    ε.ArisesFrom H ↔
      ∃ H' : Projectivization.Subspace D W, IsProjHyperplane H' ∧ H = ε ⁻¹' (H' : Set (ℙ D W)) := by
  constructor
  · intro har
    rw [ProjEmbedding.arisesFrom_def] at har
    exact ⟨Projectivization.Subspace.span (ε '' H), har.2.1, har.2.2⟩
  · rintro ⟨H', hH', rfl⟩
    exact ε.arisesFrom_preimage_of_isMaximalSubspace hH'
      (isMaximalSubspace_of_isGeometricHyperplane hn hndeg (ε.isGeometricHyperplane_preimage hH'))

/-- Under `[Nontrivial (F ≃+* F)]`, the geometric hyperplanes of `lieFlagGeometry n hn F` arising
from any projective embedding `ε` are precisely the `ε`-preimages of projective hyperplanes. -/
theorem arisesFrom_iff_exists_isProjHyperplane_preimage_of_nontrivial_aut {n : ℕ} (hn : 2 ≤ n)
    {F : Type*} [Field F] [Nontrivial (F ≃+* F)]
    {D : Type*} [DivisionRing D] {W : Type*} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding (lieFlagGeometry n hn F) D W) {H : Set (PointHyperplaneFlag n F)} :
    ε.ArisesFrom H ↔
      ∃ H' : Projectivization.Subspace D W, IsProjHyperplane H' ∧ H = ε ⁻¹' (H' : Set (ℙ D W)) :=
  arisesFrom_iff_exists_isProjHyperplane_preimage hn
    (Or.inr (exists_ne_zero_ne_one_of_nontrivial_aut (F := F))) ε

end Proposition13

/-! ### Non-maximal geometric hyperplane for `(n, F) = (2, ZMod 2)` -/

section FanoCounterexample

/-- The bilinear form `α₁ x₂ + α₂ x₀` on `StdVec 2 (ZMod 2)`. -/
@[expose] def fanoForm (α x : StdVec 2 (ZMod 2)) : ZMod 2 := α 1 * x 2 + α 2 * x 0

/-- Definitional unfolding of `fanoForm`. -/
theorem fanoForm_def (α x : StdVec 2 (ZMod 2)) : fanoForm α x = α 1 * x 2 + α 2 * x 0 := rfl

private lemma nz_zmod2_eq_one {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact absurd rfl hc
  · rfl

private lemma units_zmod2_eq_one (u : (ZMod 2)ˣ) : (u : ZMod 2) = 1 :=
  nz_zmod2_eq_one (Units.ne_zero u)

private lemma mk_rep_eq_self_zmod2 {x : StdVec 2 (ZMod 2)} (hx : x ≠ 0) :
    (Projectivization.mk (ZMod 2) x hx).rep = x := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) x hx
  rw [Units.smul_def, units_zmod2_eq_one c, one_smul] at hc
  exact hc.symm

private lemma kerHyperplane_eq_iff_zmod2 {α β : StdVec 2 (ZMod 2)} (hα : α ≠ 0) (hβ : β ≠ 0) :
    kerHyperplane α hα = kerHyperplane β hβ ↔ α = β := by
  rw [kerHyperplane_eq_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨1, by rw [one_smul, h]⟩⟩
  rw [hc, Units.smul_def, units_zmod2_eq_one c, one_smul]

/-- A 9-flag geometric hyperplane of `lieFlagGeometry 2 le_rfl (ZMod 2)` cut out by
`α₁ x₂ + α₂ x₀ = 0`, strictly contained in a 15-flag quasi-singular hyperplane. -/
@[expose] def fanoCounterexampleHyperplane : Set (PointHyperplaneFlag 2 (ZMod 2)) :=
  {P | ∃ (α : StdVec 2 (ZMod 2)) (hα : α ≠ 0),
    P.hyperplane = kerHyperplane α hα ∧ fanoForm α P.point.rep = 0}

/-- Definitional unfolding of `fanoCounterexampleHyperplane`. -/
theorem fanoCounterexampleHyperplane_def :
    fanoCounterexampleHyperplane =
      {P : PointHyperplaneFlag 2 (ZMod 2) | ∃ (α : StdVec 2 (ZMod 2)) (hα : α ≠ 0),
        P.hyperplane = kerHyperplane α hα ∧ fanoForm α P.point.rep = 0} := rfl

private lemma mem_fanoCounterexampleHyperplane_iff {P : PointHyperplaneFlag 2 (ZMod 2)}
    {α : StdVec 2 (ZMod 2)} (hα : α ≠ 0) (hP : P.hyperplane = kerHyperplane α hα) :
    P ∈ fanoCounterexampleHyperplane ↔ fanoForm α P.point.rep = 0 := by
  refine ⟨fun ⟨β, hβ, hEq, hf⟩ ↦ ?_, fun hf ↦ ⟨α, hα, hP, hf⟩⟩
  have hαβ : α = β := (kerHyperplane_eq_iff_zmod2 hα hβ).mp (hP.symm.trans hEq)
  rwa [hαβ]

private lemma mem_fanoCounterexampleHyperplane_mkOfVec {x α : StdVec 2 (ZMod 2)}
    (hx : x ≠ 0) (hα : α ≠ 0) (hinc : α ⬝ᵥ x = 0) :
    PointHyperplaneFlag.mkOfVec hx hα hinc ∈ fanoCounterexampleHyperplane ↔ fanoForm α x = 0 := by
  rw [mem_fanoCounterexampleHyperplane_iff hα (PointHyperplaneFlag.mkOfVec_hyperplane hx hα hinc),
    PointHyperplaneFlag.mkOfVec_point, mk_rep_eq_self_zmod2 hx]

private lemma fanoForm_add_right (α x y : StdVec 2 (ZMod 2)) :
    fanoForm α (x + y) = fanoForm α x + fanoForm α y := by
  simp only [fanoForm_def, Pi.add_apply]; ring

private lemma fanoForm_smul_right (α : StdVec 2 (ZMod 2)) (c : ZMod 2) (x : StdVec 2 (ZMod 2)) :
    fanoForm α (c • x) = c * fanoForm α x := by
  simp only [fanoForm_def, Pi.smul_apply, smul_eq_mul]; ring

private lemma fanoForm_add_left (α β x : StdVec 2 (ZMod 2)) :
    fanoForm (α + β) x = fanoForm α x + fanoForm β x := by
  simp only [fanoForm_def, Pi.add_apply]; ring

private lemma fanoForm_smul_left (c : ZMod 2) (α x : StdVec 2 (ZMod 2)) :
    fanoForm (c • α) x = c * fanoForm α x := by
  simp only [fanoForm_def, Pi.smul_apply, smul_eq_mul]; ring

private lemma fanoWitness_notMem :
    let x : StdVec 2 (ZMod 2) := ![1, 0, 0]
    let α : StdVec 2 (ZMod 2) := ![0, 1, 1]
    have hx : x ≠ 0 := by intro h; have h0 := congr_fun h 0; simp [x] at h0
    have hα : α ≠ 0 := by intro h; have h1 := congr_fun h 1; simp [α] at h1
    PointHyperplaneFlag.mkOfVec hx hα (by decide) ∉ fanoCounterexampleHyperplane := by
  intro x α hx hα hmem
  rw [mem_fanoCounterexampleHyperplane_mkOfVec] at hmem
  revert hmem; decide

/-- `fanoCounterexampleHyperplane` is a geometric hyperplane of
`lieFlagGeometry 2 le_rfl (ZMod 2)`. -/
theorem isGeometricHyperplane_fanoCounterexampleHyperplane :
    (lieFlagGeometry 2 le_rfl (ZMod 2)).IsGeometricHyperplane fanoCounterexampleHyperplane := by
  rw [PointLineGeometry.isGeometricHyperplane_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [PointLineGeometry.isSubspace_def]
    rintro S hS ⟨P, ⟨hPS, hPH⟩, Q, ⟨hQS, hQH⟩, hPQ⟩ R hRS
    rcases (mem_lieFlagGeometry_lines_iff le_rfl).mp hS with
        ⟨ℓ, H, hℓ, hH, _, rfl⟩ | ⟨p, L, hL, hpL, rfl⟩
    · obtain ⟨α, hα, rfl⟩ := exists_vec_kerHyperplane hH
      have hpP : P.point ≠ Q.point := fun h ↦
        hPQ (PointHyperplaneFlag.ext h (hPS.2.trans hQS.2.symm))
      have hℓ_eq : ℓ = Projectivization.joinLine P.point Q.point :=
        joinLine_eq_of_finrank_eq_two hℓ hPS.1 hQS.1 hpP
      have hR_sup : R.point.rep ∈ (ZMod 2 ∙ P.point.rep) ⊔ (ZMod 2 ∙ Q.point.rep) := by
        rw [← Projectivization.submodule_eq P.point, ← Projectivization.submodule_eq Q.point,
          ← Projectivization.submodule_joinLine, ← hℓ_eq]
        exact (Projectivization.Subspace.mem_submodule_iff ℓ R.point.rep_ne_zero).mpr
          (R.point.mk_rep.symm ▸ hRS.1)
      rw [Submodule.mem_sup] at hR_sup
      obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := hR_sup
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      rw [mem_pointLine_iff] at hPS hQS hRS
      have hP0 := (mem_fanoCounterexampleHyperplane_iff hα hPS.2).mp hPH
      have hQ0 := (mem_fanoCounterexampleHyperplane_iff hα hQS.2).mp hQH
      refine (mem_fanoCounterexampleHyperplane_iff hα hRS.2).mpr ?_
      rw [← hu_eq, fanoForm_add_right, fanoForm_smul_right, fanoForm_smul_right, hP0, hQ0,
        mul_zero, mul_zero, add_zero]
    · rw [mem_hyperplaneLine_iff] at hPS hQS hRS
      obtain ⟨α, hα, hPα⟩ := exists_vec_kerHyperplane P.isHyperplane
      obtain ⟨β, hβ, hQβ⟩ := exists_vec_kerHyperplane Q.isHyperplane
      obtain ⟨γ, hγ, hRγ⟩ := exists_vec_kerHyperplane R.isHyperplane
      have hPQ_H : P.hyperplane ≠ Q.hyperplane := fun h ↦
        hPQ (PointHyperplaneFlag.ext (hPS.1.trans hQS.1.symm) h)
      have hαβ : α ≠ β := fun h ↦ hPQ_H (by subst h; exact hPα.trans hQβ.symm)
      let M := (kerHyperplane p.rep p.rep_ne_zero).submodule
      have hM_fin : Module.finrank (ZMod 2) M = 2 :=
        isProjHyperplane_iff_finrank_eq.mp (isProjHyperplane_kerHyperplane p.rep p.rep_ne_zero)
      have h_mem_M : ∀ {δ : StdVec 2 (ZMod 2)} (hδ : δ ≠ 0),
          p ∈ kerHyperplane δ hδ → δ ∈ M := fun hδ hpδ ↦ by
        have h1 := (mem_kerHyperplane_iff hδ).mp hpδ
        rw [dotProduct_comm] at h1
        dsimp only [M]
        rw [submodule_kerHyperplane]
        exact LinearMap.mem_ker.mpr h1
      have hαM : α ∈ M := h_mem_M hα (hPα ▸ hPS.1 ▸ P.incident)
      have hβM : β ∈ M := h_mem_M hβ (hQβ ▸ hQS.1 ▸ Q.incident)
      have hγM : γ ∈ M := h_mem_M hγ (hRγ ▸ hRS.1 ▸ R.incident)
      let U : Submodule (ZMod 2) (StdVec 2 (ZMod 2)) := Submodule.span (ZMod 2) {α, β}
      have hUM : U ≤ M := Submodule.span_le.mpr
        (Set.insert_subset_iff.mpr ⟨hαM, Set.singleton_subset_iff.mpr hβM⟩)
      have hβ_not : β ∉ (ZMod 2 ∙ α) := fun hmem ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
        have hc0 : c ≠ 0 := fun h0 ↦ hβ (by rw [← hc, h0, zero_smul])
        rw [nz_zmod2_eq_one hc0, one_smul] at hc
        exact hαβ hc
      have hltU : (ZMod 2 ∙ α) < U := lt_of_le_of_ne
        (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert α {β})))
        fun hEq ↦ hβ_not (hEq ▸ Submodule.subset_span (Set.mem_insert_of_mem α rfl))
      have h1lt : 1 ≤ Module.finrank (ZMod 2) (ZMod 2 ∙ α) := by
        rw [finrank_span_singleton hα]
      have hU2 : 2 ≤ Module.finrank (ZMod 2) U := by
        have := Submodule.finrank_lt_finrank_of_lt hltU; omega
      have hUM_fin : Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) M := by
        have := Submodule.finrank_mono hUM; omega
      have hUM_eq : U = M := Submodule.eq_of_le_of_finrank_eq hUM hUM_fin
      have hγU : γ ∈ Submodule.span (ZMod 2) {α, β} := by rw [← hUM_eq] at hγM; exact hγM
      obtain ⟨a, b, hγ_eq⟩ := Submodule.mem_span_pair.mp hγU
      have hP0 := (mem_fanoCounterexampleHyperplane_iff hα hPα).mp hPH
      have hQ0 := (mem_fanoCounterexampleHyperplane_iff hβ hQβ).mp hQH
      have hP0' : fanoForm α p.rep = 0 := hPS.1 ▸ hP0
      have hQ0' : fanoForm β p.rep = 0 := hQS.1 ▸ hQ0
      refine (mem_fanoCounterexampleHyperplane_iff hγ hRγ).mpr ?_
      rw [hRS.1, ← hγ_eq, fanoForm_add_left, fanoForm_smul_left, fanoForm_smul_left, hP0', hQ0',
        mul_zero, mul_zero, add_zero]
  · intro huniv
    exact fanoWitness_notMem (Set.eq_univ_iff_forall.mp huniv _)
  · intro S hS
    rcases (mem_lieFlagGeometry_lines_iff le_rfl).mp hS with
        ⟨ℓ, H, hℓ, hH, hℓH, rfl⟩ | ⟨p, L, hL, hpL, rfl⟩
    · obtain ⟨α, hα, rfl⟩ := exists_vec_kerHyperplane hH
      obtain ⟨p₁, p₂, hp₁, hp₂, h12⟩ := exists_two_points_of_finrank_ge_two (S := ℓ) (by omega)
      by_cases hf1 : fanoForm α p₁.rep = 0
      · exact ⟨⟨p₁, kerHyperplane α hα, hH, hℓH hp₁⟩, ⟨hp₁, rfl⟩,
          (mem_fanoCounterexampleHyperplane_iff hα rfl).mpr hf1⟩
      · by_cases hf2 : fanoForm α p₂.rep = 0
        · exact ⟨⟨p₂, kerHyperplane α hα, hH, hℓH hp₂⟩, ⟨hp₂, rfl⟩,
            (mem_fanoCounterexampleHyperplane_iff hα rfl).mpr hf2⟩
        · have hv0 : p₁.rep + p₂.rep ≠ 0 := fun h0 ↦ h12 <| by
            have hneg : -p₂.rep = p₂.rep := by ext i; exact CharTwo.neg_eq (p₂.rep i)
            rw [← p₁.mk_rep, ← p₂.mk_rep]
            exact (Projectivization.mk_eq_mk_iff' (ZMod 2) _ _ p₁.rep_ne_zero
              p₂.rep_ne_zero).mpr ⟨1, by
                rw [one_smul]
                exact hneg.symm.trans (eq_neg_of_add_eq_zero_left h0).symm⟩
          let p₃ := Projectivization.mk (ZMod 2) (p₁.rep + p₂.rep) hv0
          have hp₃ℓ : p₃ ∈ ℓ := by
            rw [← Projectivization.Subspace.mem_submodule_iff ℓ hv0]
            exact ℓ.submodule.add_mem
              ((Projectivization.Subspace.mem_submodule_iff ℓ p₁.rep_ne_zero).mpr
                (p₁.mk_rep.symm ▸ hp₁))
              ((Projectivization.Subspace.mem_submodule_iff ℓ p₂.rep_ne_zero).mpr
                (p₂.mk_rep.symm ▸ hp₂))
          have hf3 : fanoForm α p₃.rep = 0 := by
            rw [mk_rep_eq_self_zmod2 hv0, fanoForm_add_right, nz_zmod2_eq_one hf1,
              nz_zmod2_eq_one hf2]
            decide
          exact ⟨⟨p₃, kerHyperplane α hα, hH, hℓH hp₃ℓ⟩, ⟨hp₃ℓ, rfl⟩,
            (mem_fanoCounterexampleHyperplane_iff hα rfl).mpr hf3⟩
    · have hp_eq : Projectivization.Subspace.span {p} = L :=
        Projectivization.Subspace.submodule.injective
          (Submodule.eq_of_le_of_finrank_eq
            (Projectivization.Subspace.submodule.monotone
              (Projectivization.Subspace.span_le_subspace_iff.mpr
                (Set.singleton_subset_iff.mpr hpL)))
            (by rw [Projectivization.Subspace.submodule_span_singleton,
                Projectivization.finrank_submodule, hL]))
      have hdual := Projectivization.Subspace.finrank_submodule_add_finrank_dualAnnihilator L
      rw [finrank_stdVec, hL] at hdual
      obtain ⟨ξ₁, ξ₂, hξ₁, hξ₂, h12⟩ :=
        exists_two_points_of_finrank_ge_two (S := L.dualAnnihilator) (by omega)
      have hLle : ∀ ξ ∈ L.dualAnnihilator, L ≤ hyperplaneOfDualPoint ξ := fun ξ hξ ↦ by
        rw [← Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff,
          dualAnnihilator_hyperplaneOfDualPoint, Projectivization.Subspace.span_le_subspace_iff,
          Set.singleton_subset_iff]; exact hξ
      obtain ⟨α₁, hα₁, hH₁⟩ :=
        exists_vec_kerHyperplane (isProjHyperplane_hyperplaneOfDualPoint ξ₁)
      obtain ⟨α₂, hα₂, hH₂⟩ :=
        exists_vec_kerHyperplane (isProjHyperplane_hyperplaneOfDualPoint ξ₂)
      have hLle1 : L ≤ kerHyperplane α₁ hα₁ := by rw [← hH₁]; exact hLle ξ₁ hξ₁
      have hLle2 : L ≤ kerHyperplane α₂ hα₂ := by rw [← hH₂]; exact hLle ξ₂ hξ₂
      by_cases hf1 : fanoForm α₁ p.rep = 0
      · exact ⟨⟨p, kerHyperplane α₁ hα₁, isProjHyperplane_kerHyperplane α₁ hα₁, hLle1 hpL⟩,
          ⟨rfl, hLle1⟩, (mem_fanoCounterexampleHyperplane_iff hα₁ rfl).mpr hf1⟩
      · by_cases hf2 : fanoForm α₂ p.rep = 0
        · exact ⟨⟨p, kerHyperplane α₂ hα₂, isProjHyperplane_kerHyperplane α₂ hα₂, hLle2 hpL⟩,
            ⟨rfl, hLle2⟩, (mem_fanoCounterexampleHyperplane_iff hα₂ rfl).mpr hf2⟩
        · have hα12 : α₁ ≠ α₂ := fun h ↦ h12 <| hyperplaneOfDualPoint_injective
            (by subst h; exact hH₁.trans hH₂.symm)
          have hα0 : α₁ + α₂ ≠ 0 := fun h0 ↦ hα12 <| by
            have := eq_neg_of_add_eq_zero_left h0
            rw [this]; ext i; simp [CharTwo.neg_eq]
          have hinc₁ : α₁ ⬝ᵥ p.rep = 0 := (mem_kerHyperplane_iff hα₁).mp (hLle1 hpL)
          have hinc₂ : α₂ ⬝ᵥ p.rep = 0 := (mem_kerHyperplane_iff hα₂).mp (hLle2 hpL)
          have hinc₃ : (α₁ + α₂) ⬝ᵥ p.rep = 0 := by
            rw [add_dotProduct, hinc₁, hinc₂, add_zero]
          have hpK₃ : p ∈ kerHyperplane (α₁ + α₂) hα0 :=
            (mem_kerHyperplane_iff hα0).mpr hinc₃
          have hL_le : L ≤ kerHyperplane (α₁ + α₂) hα0 := by
            rw [← hp_eq, Projectivization.Subspace.span_le_subspace_iff, Set.singleton_subset_iff]
            exact hpK₃
          have hf3 : fanoForm (α₁ + α₂) p.rep = 0 := by
            rw [fanoForm_add_left, nz_zmod2_eq_one hf1, nz_zmod2_eq_one hf2]; decide
          exact ⟨⟨p, kerHyperplane (α₁ + α₂) hα0, isProjHyperplane_kerHyperplane _ hα0, hpK₃⟩,
            ⟨rfl, hL_le⟩, (mem_fanoCounterexampleHyperplane_iff hα0 rfl).mpr hf3⟩

/-- `fanoCounterexampleHyperplane` is NOT a maximal subspace of `lieFlagGeometry 2 le_rfl (ZMod 2)`:
it is strictly contained in the quasi-singular hyperplane `H_{a₀, A₀}` with `a₀ = [![0, 1, 1]]`
and `A₀ = kerHyperplane ![0, 0, 1]`. -/
theorem not_isMaximalSubspace_fanoCounterexampleHyperplane :
    ¬ (lieFlagGeometry 2 le_rfl (ZMod 2)).IsMaximalSubspace fanoCounterexampleHyperplane := by
  let aVec : StdVec 2 (ZMod 2) := ![0, 1, 1]
  let AVec : StdVec 2 (ZMod 2) := ![0, 0, 1]
  have ha0 : aVec ≠ 0 := by intro h; have h1 := congr_fun h 1; simp [aVec] at h1
  have hA0 : AVec ≠ 0 := by intro h; have h2 := congr_fun h 2; simp [AVec] at h2
  let a₀ : ℙ (ZMod 2) (StdVec 2 (ZMod 2)) := Projectivization.mk (ZMod 2) aVec ha0
  let A₀ : Projectivization.Subspace (ZMod 2) (StdVec 2 (ZMod 2)) := kerHyperplane AVec hA0
  have hA₀ : IsProjHyperplane A₀ := isProjHyperplane_kerHyperplane AVec hA0
  let Q := quasiSingularHyperplane a₀ A₀
  have hQ_geom := isGeometricHyperplane_quasiSingularHyperplane le_rfl a₀ hA₀
  have hsub_Q : fanoCounterexampleHyperplane ⊆ Q := by
    rintro P ⟨α, hα, hPα, hf⟩
    have hinc : α ⬝ᵥ P.point.rep = 0 := (mem_kerHyperplane_iff hα).mp (hPα ▸ P.incident)
    rw [mem_quasiSingularHyperplane_iff, mem_kerHyperplane_iff hA0, hPα, mem_kerHyperplane_iff hα,
      mk_rep_eq_self_zmod2 ha0]
    have h2 : AVec ⬝ᵥ P.point.rep = P.point.rep 2 := by
      simp [AVec, dotProduct, Fin.sum_univ_three]
    have ha : α ⬝ᵥ aVec = α 1 + α 2 := by
      simp [aVec, dotProduct, Fin.sum_univ_three]
    rw [h2, ha]
    have hdot : α 0 * P.point.rep 0 + α 1 * P.point.rep 1 + α 2 * P.point.rep 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using hinc
    have hff : α 1 * P.point.rep 2 + α 2 * P.point.rep 0 = 0 := hf
    by_cases hx2 : P.point.rep 2 = 0
    · exact Or.inl hx2
    · right
      have hx2_1 := nz_zmod2_eq_one hx2
      rw [hx2_1, mul_one] at hff hdot
      by_cases hα2 : α 2 = 0
      · have hα1 : α 1 = 0 := by simpa [hα2] using hff
        simp [hα1, hα2]
      · have hα2_1 := nz_zmod2_eq_one hα2
        rw [hα2_1, one_mul] at hff
        have hx0 : P.point.rep 0 = α 1 := by
          have : α 1 + P.point.rep 0 = 0 := hff
          have hsub : P.point.rep 0 = -α 1 := eq_neg_of_add_eq_zero_right this
          rwa [CharTwo.neg_eq] at hsub
        by_cases hα1 : α 1 = 0
        · rw [hα1] at hff; rw [hα1, hα2_1] at hdot
          simp [hα1] at hx0; simp [hx0] at hdot
        · rw [nz_zmod2_eq_one hα1, hα2_1]; decide
  have hssub : fanoCounterexampleHyperplane ⊂ Q := by
    refine ⟨hsub_Q, fun hQsub ↦ fanoWitness_notMem (hQsub ?_)⟩
    rw [mem_quasiSingularHyperplane_iff]
    left
    rw [PointHyperplaneFlag.mkOfVec_point, mk_mem_kerHyperplane_iff]
    decide
  intro hmax
  exact hQ_geom.2.1 (((lieFlagGeometry 2 le_rfl (ZMod 2)).isMaximalSubspace_def _).mp hmax |>.2.2
    Q hQ_geom.1 hssub)

/-- Explicit witness that unrestricted hyperplane maximality fails when `(n, F) = (2, ZMod 2)`:
there exists a geometric hyperplane of `lieFlagGeometry 2 le_rfl (ZMod 2)` that is not maximal. -/
theorem exists_isGeometricHyperplane_not_isMaximalSubspace_fano :
    ∃ H : Set (PointHyperplaneFlag 2 (ZMod 2)),
      (lieFlagGeometry 2 le_rfl (ZMod 2)).IsGeometricHyperplane H ∧
      ¬ (lieFlagGeometry 2 le_rfl (ZMod 2)).IsMaximalSubspace H :=
  ⟨fanoCounterexampleHyperplane, isGeometricHyperplane_fanoCounterexampleHyperplane,
    not_isMaximalSubspace_fanoCounterexampleHyperplane⟩

end FanoCounterexample

end Papers.arxiv_2306_17079
