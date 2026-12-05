/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Futorny, Samuel A. Lopes,
   Eduardo M. Mendonça, "Representations of Smith algebras which are free over the Cartan
   subalgebra", arXiv:2308.07881, https://arxiv.org/abs/2308.07881, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.11.030. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07881.RankOneModules

import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The Submodule Lattice $\mathcal{L}_C(X)$ of $A_C(X)$

Formalization of the first part of Section 3.3 of Futorny--Lopes--Mendon\c{c}a (`arXiv:2308.07881`):
the complementary root multiset, the divisibility poset $\mathcal{L}_C(X)$, the order-reversing
bijection between $\mathcal{L}_C(X)$ and the submodule lattice of $A_C(X)$, and the isomorphism
$t k[h] \simeq A_C(\mathrm{Roots}_{\overline{q}})$ for nonzero $t \in \mathcal{L}_C(X)$.

## Main declarations

* `rootsComplement`, `rootsComplement_def`, `rootsComplement_add_eq`,
  `roots_acxP_comp_add_one_eq`, `roots_acxP_eq`, `mem_rootsComplement_iff_eval_acxP`,
  `sub_one_mem_rootsComplement_iff_eval_acxP`.
* `IsLCXPoly`, `isLCXPoly_def`, `isLCXPoly_iff`, `LCX`, `lcx_def`, `mem_lcx_iff`,
  `LCX.one`, `LCX.zero`, `LCX.instPartialOrder`, `LCX.instBoundedOrder`.
* `acxSubmodule`, `mem_acxSubmodule_iff`, `acxSubmodule_surjective`, `lcxSubmoduleOrderIso`,
  `lcxQuotQ`, `lcxQuotP`, `roots_lcxQuotQ_le`, `acxSubmoduleEquiv`.

## Source correspondence

In `main.tex` (`arXiv:2308.07881`):
* Lines 479--482: `rootsComplement`, `IsLCXPoly`, `LCX`, `LCX.instPartialOrder`,
  `LCX.instBoundedOrder`.
* `\label{lem:L_C(X)-lattice-submod-A_C(X)}`: `acxSubmodule`, `acxSubmodule_surjective`,
  `lcxSubmoduleOrderIso`, `lcxQuotQ`, `lcxQuotP`, `roots_lcxQuotQ_le`, `acxSubmoduleEquiv`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_07881

open Polynomial Algebra PaperLib.Algebra PaperLib.Algebra.SmithAlgebra

/-! ### 1. Complementary root multiset and the divisibility poset $\mathcal{L}_C(X)$ -/

section Helpers

private lemma comp_X_add_one_comp_X_sub_one {R : Type*} [CommRing R] (f : R[X]) :
    (f.comp (Polynomial.X + 1)).comp (Polynomial.X - 1) = f := by
  rw [Polynomial.comp_assoc]; simp [Polynomial.add_comp]

private lemma comp_X_sub_one_comp_X_add_one {R : Type*} [CommRing R] (f : R[X]) :
    (f.comp (Polynomial.X - 1)).comp (Polynomial.X + 1) = f := by
  rw [Polynomial.comp_assoc]; simp [Polynomial.sub_comp]

private lemma monic_comp_X_add_one {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic) :
    (f.comp (Polynomial.X + 1)).Monic := by
  have hX : (Polynomial.X + (1 : R[X])).Monic := by
    simpa only [map_one] using Polynomial.monic_X_add_C (1 : R)
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · exact hf.comp hX (by
      rw [← map_one Polynomial.C, Polynomial.natDegree_X_add_C]; exact one_ne_zero)

private lemma monic_comp_X_sub_one {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic) :
    (f.comp (Polynomial.X - 1)).Monic := by
  have hX : (Polynomial.X - (1 : R[X])).Monic := by
    simpa only [map_one] using Polynomial.monic_X_sub_C (1 : R)
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · exact hf.comp hX (by
      rw [← map_one Polynomial.C, Polynomial.natDegree_X_sub_C]; exact one_ne_zero)

private lemma cast_sub_one_add_one {R : Type*} [Ring R] {n : ℕ} (hn : 1 ≤ n) :
    ((n - 1 : ℕ) : R) + 1 = (n : R) := by
  rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]

private lemma one_le_natDegree_of_delta_ne_zero {k : Type*} [Field k] [CharZero k] {g u : k[X]}
    (hu : delta k u = g) (hg : g ≠ 0) : 1 ≤ u.natDegree :=
  (delta_ne_zero_iff_one_le_natDegree k u).mp (hu.symm ▸ hg)

private lemma add_C_ne_zero_of_delta_ne_zero {k : Type*} [Field k] [CharZero k] {g u : k[X]}
    (hu : delta k u = g) (hg : g ≠ 0) (C : k) : u + Polynomial.C C ≠ 0 := by
  have h1 := one_le_natDegree_of_delta_ne_zero hu hg
  have hdeg : (u + Polynomial.C C).natDegree = u.natDegree :=
    Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; omega)
  intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega

private lemma mul_divByMonic_eq_of_dvd {R : Type*} [CommRing R] {p q : R[X]} (hq : q.Monic)
    (hdvd : q ∣ p) : q * (p /ₘ q) = p := by
  have hmod : p %ₘ q = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hq).mpr hdvd
  have hdiv := Polynomial.modByMonic_add_div p q
  rwa [hmod, zero_add] at hdiv

end Helpers

section LCXPoset

variable {k : Type*} [Field k]

/-- The complementary multiset of roots `Y = (u + C).roots - X` in `k`, defined without exposing
a `DecidableEq k` binder. -/
@[expose] def rootsComplement (u : k[X]) (C : k) (X : Multiset k) : Multiset k :=
  @HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ (Classical.decEq k)))
    (u + Polynomial.C C).roots X

/-- Definitional characterization of `rootsComplement`. -/
theorem rootsComplement_def (u : k[X]) (C : k) (X : Multiset k) :
    rootsComplement u C X =
      @HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ (Classical.decEq k)))
        (u + Polynomial.C C).roots X := rfl

/-- Adding `X` to `rootsComplement u C X` recovers `(u + C).roots` when `X ≤ (u + C).roots`. -/
theorem rootsComplement_add_eq (u : k[X]) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) :
    rootsComplement u C X + X = (u + Polynomial.C C).roots := by
  classical rw [rootsComplement_def, tsub_add_cancel_of_le hX]

/-- The roots of `(acxP u C X)(X + 1)` form `rootsComplement u C X`. -/
theorem roots_acxP_comp_add_one_eq [CharZero k] {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0)
    (C : k) (X : Multiset k) :
    ((acxP u C X).comp (Polynomial.X + 1)).roots = rootsComplement u C X := by
  classical rw [rootsComplement_def, roots_acxP_comp_add_one hu hg C X]

/-- The roots of `acxP u C X` are the `+1`-translates of `rootsComplement u C X`. -/
theorem roots_acxP_eq [CharZero k] {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0)
    (C : k) (X : Multiset k) :
    (acxP u C X).roots = (rootsComplement u C X).map (· + 1) := by
  classical
  have h1 := one_le_natDegree_of_delta_ne_zero hu hg
  have hlc : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at h1)
  have heq : acxP u C X =
      Polynomial.C u.leadingCoeff * acxQ ((rootsComplement u C X).map (· + 1)) := by
    rw [acxP_def, rootsComplement_def, acxQ_def, Multiset.map_map]; rfl
  rw [heq, Polynomial.roots_C_mul _ hlc, roots_acxQ]

/-- `a ∈ rootsComplement u C X` iff `a + 1` is a root of `acxP u C X`. -/
theorem mem_rootsComplement_iff_eval_acxP [CharZero k] {g u : k[X]} (hu : delta k u = g)
    (hg : g ≠ 0) (C : k) (X : Multiset k) (a : k) :
    a ∈ rootsComplement u C X ↔ (acxP u C X).eval (a + 1) = 0 := by
  classical
  have h1 := one_le_natDegree_of_delta_ne_zero hu hg
  have hlc : u.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at h1)
  have hcomp : (acxP u C X).comp (Polynomial.X + 1) =
      Polynomial.C u.leadingCoeff * acxQ (rootsComplement u C X) := by
    rw [acxP_def, rootsComplement_def, acxQ_def, Polynomial.mul_comp, Polynomial.C_comp]
    congr 1; rw [Polynomial.comp_eq_aeval, map_multiset_prod, Multiset.map_map]; congr 1
    refine Multiset.map_congr rfl fun c _ ↦ ?_
    simp only [Function.comp_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.algebraMap_eq, map_add, map_one]; ring
  have hne : (acxP u C X).comp (Polynomial.X + 1) ≠ 0 := by
    rw [hcomp]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr hlc) (acxQ_ne_zero _)
  rw [← roots_acxP_comp_add_one_eq hu hg C X, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

/-- `a - 1 ∈ rootsComplement u C X` iff `a` is a root of `acxP u C X`. -/
theorem sub_one_mem_rootsComplement_iff_eval_acxP [CharZero k] {g u : k[X]} (hu : delta k u = g)
    (hg : g ≠ 0) (C : k) (X : Multiset k) (a : k) :
    a - 1 ∈ rootsComplement u C X ↔ (acxP u C X).eval a = 0 := by
  simpa only [sub_add_cancel] using mem_rootsComplement_iff_eval_acxP hu hg C X (a - 1)

/-- If `a - 1 ∈ rootsComplement u C X`, then `X - C a` divides `acxP u C X`. -/
theorem X_sub_C_dvd_acxP_of_mem_rootsComplement (u : k[X]) (C : k) (X : Multiset k) {a : k}
    (ha : a - 1 ∈ rootsComplement u C X) : Polynomial.X - Polynomial.C a ∣ acxP u C X := by
  classical
  rw [rootsComplement_def] at ha; rw [acxP_def]
  exact dvd_mul_of_dvd_right (Multiset.dvd_prod (Multiset.mem_map.mpr ⟨a - 1, ha, by simp⟩)) _

/-- If `b ∈ X`, then `X - C b` divides `acxQ X`. -/
theorem X_sub_C_dvd_acxQ_of_mem {X : Multiset k} {b : k} (hb : b ∈ X) :
    Polynomial.X - Polynomial.C b ∣ acxQ X := by
  rw [acxQ_def]; exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hb)

/-- Predicate characterizing polynomials belonging to $\mathcal{L}_C(X)$: `t` is either `0` or
monic, and satisfies `t ∣ t(X - 1) * acxP u C X` and `t ∣ t(X + 1) * acxQ X`. -/
@[expose] def IsLCXPoly (u : k[X]) (C : k) (X : Multiset k) (t : k[X]) : Prop :=
  (t = 0 ∨ t.Monic) ∧
    t ∣ t.comp (Polynomial.X - 1) * acxP u C X ∧
    t ∣ t.comp (Polynomial.X + 1) * acxQ X

/-- Definitional characterization of `IsLCXPoly`. -/
theorem isLCXPoly_def (u : k[X]) (C : k) (X : Multiset k) (t : k[X]) :
    IsLCXPoly u C X t = ((t = 0 ∨ t.Monic) ∧ t ∣ t.comp (Polynomial.X - 1) * acxP u C X ∧
      t ∣ t.comp (Polynomial.X + 1) * acxQ X) := rfl
@[simp, grind =] theorem isLCXPoly_iff (u : k[X]) (C : k) (X : Multiset k) (t : k[X]) :
    IsLCXPoly u C X t ↔ (t = 0 ∨ t.Monic) ∧ t ∣ t.comp (Polynomial.X - 1) * acxP u C X ∧
      t ∣ t.comp (Polynomial.X + 1) * acxQ X := Iff.rfl
/-- The zero polynomial belongs to `IsLCXPoly u C X`. -/
theorem isLCXPoly_zero (u : k[X]) (C : k) (X : Multiset k) : IsLCXPoly u C X 0 :=
  ⟨Or.inl rfl, by simp, by simp⟩
/-- The constant polynomial `1` belongs to `IsLCXPoly u C X`. -/
theorem isLCXPoly_one (u : k[X]) (C : k) (X : Multiset k) : IsLCXPoly u C X 1 :=
  ⟨Or.inr Polynomial.monic_one, one_dvd _, one_dvd _⟩
/-- Every nonzero polynomial satisfying `IsLCXPoly u C X` is monic. -/
theorem IsLCXPoly.monic_of_ne_zero {u : k[X]} {C : k} {X : Multiset k} {t : k[X]}
    (ht : IsLCXPoly u C X t) (hne : t ≠ 0) : t.Monic := ht.1.resolve_left hne

/-- The set $\mathcal{L}_C(X) \subseteq k[X]$ of polynomials indexing submodules of $A_C(X)$. -/
@[expose] def LCX (u : k[X]) (C : k) (X : Multiset k) : Set k[X] := { t : k[X] | IsLCXPoly u C X t }
/-- Definitional characterization of `LCX`. -/
theorem lcx_def (u : k[X]) (C : k) (X : Multiset k) :
    LCX u C X = { t : k[X] | IsLCXPoly u C X t } := rfl
@[simp, grind =] theorem mem_lcx_iff (u : k[X]) (C : k) (X : Multiset k) (t : k[X]) :
    t ∈ LCX u C X ↔ IsLCXPoly u C X t := Iff.rfl

namespace LCX

variable {u : k[X]} {C : k} {X : Multiset k}

/-- The element `1 ∈ LCX u C X` (least element in divisibility order). -/
@[expose] def one (u : k[X]) (C : k) (X : Multiset k) : LCX u C X := ⟨1, isLCXPoly_one u C X⟩
/-- The element `0 ∈ LCX u C X` (greatest element in divisibility order). -/
@[expose] def zero (u : k[X]) (C : k) (X : Multiset k) : LCX u C X := ⟨0, isLCXPoly_zero u C X⟩
@[simp, grind =] theorem coe_one (u : k[X]) (C : k) (X : Multiset k) :
    ((one u C X : LCX u C X) : k[X]) = 1 := rfl
@[simp, grind =] theorem coe_zero (u : k[X]) (C : k) (X : Multiset k) :
    ((zero u C X : LCX u C X) : k[X]) = 0 := rfl
/-- Every nonzero element of `LCX u C X` is monic. -/
theorem monic_of_ne_zero {t : LCX u C X} (ht : (t : k[X]) ≠ 0) : (t : k[X]).Monic :=
  t.2.monic_of_ne_zero ht

/-- The polynomial divisibility partial order on `LCX u C X`. -/
instance instPartialOrder (u : k[X]) (C : k) (X : Multiset k) : PartialOrder (LCX u C X) where
  le t₁ t₂ := (t₁ : k[X]) ∣ (t₂ : k[X])
  le_refl t := dvd_refl (t : k[X])
  le_trans _ _ _ := dvd_trans
  le_antisymm t₁ t₂ h₁₂ h₂₁ := Subtype.ext <| by
    by_cases h1 : (t₁ : k[X]) = 0
    · rw [h1] at h₁₂ ⊢; exact (zero_dvd_iff.mp h₁₂).symm
    · by_cases h2 : (t₂ : k[X]) = 0
      · rw [h2] at h₂₁; exact absurd (zero_dvd_iff.mp h₂₁) h1
      · exact Polynomial.eq_of_monic_of_associated (t₁.2.monic_of_ne_zero h1)
          (t₂.2.monic_of_ne_zero h2) (associated_of_dvd_dvd h₁₂ h₂₁)

@[simp, grind =] theorem le_iff_dvd (t₁ t₂ : LCX u C X) :
    t₁ ≤ t₂ ↔ (t₁ : k[X]) ∣ (t₂ : k[X]) := Iff.rfl
/-- Strict inequality in `LCX u C X` is proper divisibility. -/
theorem lt_iff_dvd_and_ne (t₁ t₂ : LCX u C X) :
    t₁ < t₂ ↔ (t₁ : k[X]) ∣ (t₂ : k[X]) ∧ (t₁ : k[X]) ≠ (t₂ : k[X]) := by
  rw [lt_iff_le_and_ne, le_iff_dvd, ne_eq, Subtype.ext_iff]

/-- `LCX u C X` is a bounded poset with `⊥ = 1` and `⊤ = 0`. -/
instance instBoundedOrder (u : k[X]) (C : k) (X : Multiset k) : BoundedOrder (LCX u C X) where
  bot := one u C X
  top := zero u C X
  bot_le t := one_dvd (t : k[X])
  le_top t := dvd_zero (t : k[X])

@[simp] theorem coe_bot (u : k[X]) (C : k) (X : Multiset k) : ((⊥ : LCX u C X) : k[X]) = 1 := rfl
@[simp] theorem coe_top (u : k[X]) (C : k) (X : Multiset k) : ((⊤ : LCX u C X) : k[X]) = 0 := rfl
/-- The bottom element of `LCX u C X` is `LCX.one`. -/
theorem bot_eq_one (u : k[X]) (C : k) (X : Multiset k) : (⊥ : LCX u C X) = one u C X := rfl
/-- The top element of `LCX u C X` is `LCX.zero`. -/
theorem top_eq_zero (u : k[X]) (C : k) (X : Multiset k) : (⊤ : LCX u C X) = zero u C X := rfl
/-- `t ≠ ⊥` in `LCX u C X` iff `(t : k[X]) ≠ 1`. -/
theorem ne_bot_iff_coe_ne_one (t : LCX u C X) : t ≠ ⊥ ↔ (t : k[X]) ≠ 1 := by
  rw [ne_eq, Subtype.ext_iff, coe_bot]
/-- `t ≠ ⊤` in `LCX u C X` iff `(t : k[X]) ≠ 0`. -/
theorem ne_top_iff_coe_ne_zero (t : LCX u C X) : t ≠ ⊤ ↔ (t : k[X]) ≠ 0 := by
  rw [ne_eq, Subtype.ext_iff, coe_top]

end LCX

end LCXPoset

/-! ### 2. Bijection with submodules of $A_C(X)$ and submodule isomorphisms -/

section QuotPolys

variable {k : Type*} [Field k]

/-- The shifted quotient polynomial $\overline{q}(X) = (t(X + 1) q(X)) / t(X)$. -/
@[expose] def lcxQuotQ (X : Multiset k) (t : k[X]) : k[X] :=
  (t.comp (Polynomial.X + 1) * acxQ X) /ₘ t
/-- Definitional characterization of `lcxQuotQ`. -/
theorem lcxQuotQ_def (X : Multiset k) (t : k[X]) :
    lcxQuotQ X t = (t.comp (Polynomial.X + 1) * acxQ X) /ₘ t := rfl

/-- The shifted quotient polynomial $\overline{p}(X) = (t(X - 1) p(X)) / t(X)$. -/
@[expose] def lcxQuotP (u : k[X]) (C : k) (X : Multiset k) (t : k[X]) : k[X] :=
  (t.comp (Polynomial.X - 1) * acxP u C X) /ₘ t
/-- Definitional characterization of `lcxQuotP`. -/
theorem lcxQuotP_def (u : k[X]) (C : k) (X : Multiset k) (t : k[X]) :
    lcxQuotP u C X t = (t.comp (Polynomial.X - 1) * acxP u C X) /ₘ t := rfl

/-- Exact division identity `t * lcxQuotQ X t = t(X + 1) * acxQ X` for nonzero `t ∈ LCX u C X`. -/
theorem mul_lcxQuotQ {u : k[X]} {C : k} {X : Multiset k} (t : LCX u C X) (ht : (t : k[X]) ≠ 0) :
    (t : k[X]) * lcxQuotQ X t = (t : k[X]).comp (Polynomial.X + 1) * acxQ X :=
  mul_divByMonic_eq_of_dvd (t.2.monic_of_ne_zero ht) t.2.2.2

/-- Exact division identity `t * lcxQuotP u C X t = t(X - 1) * acxP u C X` for nonzero
`t ∈ LCX u C X`. -/
theorem mul_lcxQuotP {u : k[X]} {C : k} {X : Multiset k} (t : LCX u C X) (ht : (t : k[X]) ≠ 0) :
    (t : k[X]) * lcxQuotP u C X t = (t : k[X]).comp (Polynomial.X - 1) * acxP u C X :=
  mul_divByMonic_eq_of_dvd (t.2.monic_of_ne_zero ht) t.2.2.1

/-- `lcxQuotQ X t` is monic for every nonzero `t ∈ LCX u C X`. -/
theorem lcxQuotQ_monic {u : k[X]} {C : k} {X : Multiset k} (t : LCX u C X) (ht : (t : k[X]) ≠ 0) :
    (lcxQuotQ X t).Monic := by
  have hm := t.2.monic_of_ne_zero ht
  have hprod : ((t : k[X]) * lcxQuotQ X t).Monic := by
    rw [mul_lcxQuotQ t ht]; exact (monic_comp_X_add_one hm).mul (acxQ_monic X)
  have h1 := hprod.leadingCoeff
  rwa [Polynomial.leadingCoeff_mul, hm.leadingCoeff, one_mul] at h1

/-- `lcxQuotQ X t` is nonzero for every nonzero `t ∈ LCX u C X`. -/
theorem lcxQuotQ_ne_zero {u : k[X]} {C : k} {X : Multiset k} (t : LCX u C X)
    (ht : (t : k[X]) ≠ 0) : lcxQuotQ X t ≠ 0 := (lcxQuotQ_monic t ht).ne_zero

/-- `acxQ (lcxQuotQ X t).roots = lcxQuotQ X t` over an algebraically closed field. -/
theorem acxQ_roots_lcxQuotQ [IsAlgClosed k] {u : k[X]} {C : k} {X : Multiset k} (t : LCX u C X)
    (ht : (t : k[X]) ≠ 0) : acxQ (lcxQuotQ X t).roots = lcxQuotQ X t := by
  have hsp := (IsAlgClosed.splits (lcxQuotQ X t)).eq_prod_roots
  rw [(lcxQuotQ_monic t ht).leadingCoeff, map_one, one_mul, ← acxQ_def] at hsp
  exact hsp.symm

end QuotPolys

section SubmoduleCorrespondence

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
  (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
  (hX : X ≤ (u + Polynomial.C C).roots)

/-- The `SmithAlgebra k g`-submodule `t k[h] ⊆ A_C(X)` attached to `t ∈ LCX u C X`. -/
@[expose] def acxSubmodule (t : LCX u C X) :
    Submodule (SmithAlgebra k g) (ACX hu hg C X hX) where
  carrier := { v | (t : k[X]) ∣ ACX.toPoly hu hg C X hX v }
  zero_mem' := by simp
  add_mem' := fun ha hb ↦ by
    change (t : k[X]) ∣ ACX.toPoly hu hg C X hX (_ + _); rw [map_add]; exact dvd_add ha hb
  smul_mem' := fun a v hv ↦ by
    change (t : k[X]) ∣ ACX.toPoly hu hg C X hX (a • v)
    induction a using induction_generators k g generalizing v with
    | hx =>
      rcases hv with ⟨f, hf⟩; rcases t.2.2.2 with ⟨q', hq'⟩
      rw [ACX.toPoly_x_smul, hf, Polynomial.mul_comp]
      refine ⟨f.comp (Polynomial.X + 1) * q', ?_⟩
      calc (t : k[X]).comp (Polynomial.X + 1) * f.comp (Polynomial.X + 1) * acxQ X
          = f.comp (Polynomial.X + 1) * ((t : k[X]).comp (Polynomial.X + 1) * acxQ X) := by ring
        _ = (t : k[X]) * (f.comp (Polynomial.X + 1) * q') := by rw [hq']; ring
    | hy =>
      rcases hv with ⟨f, hf⟩; rcases t.2.2.1 with ⟨p', hp'⟩
      rw [ACX.toPoly_y_smul, hf, Polynomial.mul_comp]
      refine ⟨f.comp (Polynomial.X - 1) * p', ?_⟩
      calc (t : k[X]).comp (Polynomial.X - 1) * f.comp (Polynomial.X - 1) * acxP u C X
          = f.comp (Polynomial.X - 1) * ((t : k[X]).comp (Polynomial.X - 1) * acxP u C X) := by
              ring
        _ = (t : k[X]) * (f.comp (Polynomial.X - 1) * p') := by rw [hp']; ring
    | hh =>
      rw [← cartanHom_X (R := k) (g := g), ACX.toPoly_cartanHom_smul]
      exact dvd_mul_of_dvd_right hv _
    | halg _ =>
      rw [← cartanHom_C (R := k) (g := g), ACX.toPoly_cartanHom_smul]
      exact dvd_mul_of_dvd_right hv _
    | hadd _ _ ih₁ ih₂ => rw [add_smul, map_add]; exact dvd_add (ih₁ v hv) (ih₂ v hv)
    | hmul _ _ ih₁ ih₂ => rw [mul_smul]; exact ih₁ _ (ih₂ v hv)

@[simp, grind =] theorem mem_acxSubmodule_iff {hu : delta k u = g} {hg : g ≠ 0} {C : k}
    {X : Multiset k} {hX : X ≤ (u + Polynomial.C C).roots} (t : LCX u C X)
    (v : ACX hu hg C X hX) :
    v ∈ acxSubmodule hu hg C X hX t ↔ (t : k[X]) ∣ ACX.toPoly hu hg C X hX v := Iff.rfl

@[grind =] theorem ofPoly_mem_acxSubmodule_iff {hu : delta k u = g} {hg : g ≠ 0} {C : k}
    {X : Multiset k} {hX : X ≤ (u + Polynomial.C C).roots} (t : LCX u C X) (r : k[X]) :
    ACX.ofPoly hu hg C X hX r ∈ acxSubmodule hu hg C X hX t ↔ (t : k[X]) ∣ r := by
  simp [mem_acxSubmodule_iff]

@[simp, grind =] theorem acxSubmodule_bot : acxSubmodule hu hg C X hX ⊥ = ⊤ := by ext v; simp

@[simp, grind =] theorem acxSubmodule_top : acxSubmodule hu hg C X hX ⊤ = ⊥ := by
  ext v
  simp only [mem_acxSubmodule_iff, LCX.coe_top, zero_dvd_iff, Submodule.mem_bot]
  exact (ACX.toPoly hu hg C X hX).map_eq_zero_iff

/-- `acxSubmodule` is order-reversing: `t₁ k[h] ≤ t₂ k[h] ↔ t₂ ∣ t₁`. -/
theorem acxSubmodule_le_iff (t₁ t₂ : LCX u C X) :
    acxSubmodule hu hg C X hX t₁ ≤ acxSubmodule hu hg C X hX t₂ ↔ t₂ ≤ t₁ :=
  ⟨fun hle ↦ (ofPoly_mem_acxSubmodule_iff t₂ _).mp
      (hle ((ofPoly_mem_acxSubmodule_iff t₁ _).mpr dvd_rfl)),
    fun hle _ hv ↦ dvd_trans hle hv⟩

/-- `acxSubmodule` is injective on `LCX u C X`. -/
theorem acxSubmodule_injective : Function.Injective (acxSubmodule hu hg C X hX) :=
  fun t₁ t₂ h ↦ le_antisymm ((acxSubmodule_le_iff hu hg C X hX t₂ t₁).mp h.ge)
    ((acxSubmodule_le_iff hu hg C X hX t₁ t₂).mp h.le)

private def idealOfAcxSubmodule {hu : delta k u = g} {hg : g ≠ 0} {C : k} {X : Multiset k}
    {hX : X ≤ (u + Polynomial.C C).roots}
    (M : Submodule (SmithAlgebra k g) (ACX hu hg C X hX)) : Ideal k[X] where
  carrier := { r : k[X] | ACX.ofPoly hu hg C X hX r ∈ M }
  zero_mem' := by simp
  add_mem' := fun ha hb ↦ by
    change ACX.ofPoly hu hg C X hX (_ + _) ∈ M; rw [map_add]; exact M.add_mem ha hb
  smul_mem' := fun f r hr ↦ by
    change ACX.ofPoly hu hg C X hX (f * r) ∈ M; rw [← ACX.cartanHom_smul_ofPoly]
    exact M.smul_mem (cartanHom k g f) hr

/-- Every `SmithAlgebra k g`-submodule of `ACX hu hg C X hX` is of the form `acxSubmodule ... t`
for some `t ∈ LCX u C X`. -/
theorem acxSubmodule_surjective : Function.Surjective (acxSubmodule hu hg C X hX) := by
  classical
  intro M
  let I : Ideal k[X] := idealOfAcxSubmodule M
  let s : k[X] := Submodule.IsPrincipal.generator I
  have hI : ∀ r : k[X], r ∈ I ↔ s ∣ r := fun r ↦ by
    rw [← Ideal.mem_span_singleton, Ideal.span_singleton_generator]
  let t : k[X] := if s = 0 then 0 else Polynomial.C s.leadingCoeff⁻¹ * s
  have ht_monic : t = 0 ∨ t.Monic := by
    by_cases hs : s = 0
    · exact Or.inl (by simp [t, hs])
    · right
      simp only [t, hs, ↓reduceIte, Polynomial.Monic.def, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_C, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hs)]
  have ht_dvd_iff : ∀ r : k[X], t ∣ r ↔ s ∣ r := fun r ↦ by
    by_cases hs : s = 0
    · simp [t, hs]
    · have hc : IsUnit (Polynomial.C s.leadingCoeff⁻¹) := Polynomial.isUnit_C.mpr
        (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hs)))
      simp only [t, hs, ↓reduceIte, hc.mul_left_dvd]
  have ht_mem_M : ACX.ofPoly hu hg C X hX t ∈ M := (hI t).mpr ((ht_dvd_iff t).mp (dvd_refl t))
  have ht_p : t ∣ t.comp (Polynomial.X - 1) * acxP u C X := by
    rw [ht_dvd_iff, ← hI]
    change ACX.ofPoly hu hg C X hX (t.comp (Polynomial.X - 1) * acxP u C X) ∈ M
    rw [← ACX.y_smul_ofPoly]; exact M.smul_mem (y k g) ht_mem_M
  have ht_q : t ∣ t.comp (Polynomial.X + 1) * acxQ X := by
    rw [ht_dvd_iff, ← hI]
    change ACX.ofPoly hu hg C X hX (t.comp (Polynomial.X + 1) * acxQ X) ∈ M
    rw [← ACX.x_smul_ofPoly]; exact M.smul_mem (x k g) ht_mem_M
  refine ⟨⟨t, ht_monic, ht_p, ht_q⟩, ?_⟩
  ext v; rw [mem_acxSubmodule_iff, ht_dvd_iff, ← hI]
  change ACX.ofPoly hu hg C X hX (ACX.toPoly hu hg C X hX v) ∈ M ↔ v ∈ M
  rw [ACX.ofPoly_toPoly]

/-- The order-reversing bijection between $\mathcal{L}_C(X)$ and the lattice of
`SmithAlgebra k g`-submodules of $A_C(X)$, bundled as an order isomorphism
`(LCX u C X)ᵒᵈ ≃o Submodule (SmithAlgebra k g) (ACX hu hg C X hX)`. -/
@[expose] def lcxSubmoduleOrderIso :
    (LCX u C X)ᵒᵈ ≃o Submodule (SmithAlgebra k g) (ACX hu hg C X hX) where
  toEquiv := Equiv.ofBijective
    (fun t : (LCX u C X)ᵒᵈ ↦ acxSubmodule hu hg C X hX (OrderDual.ofDual t))
    ⟨fun _ _ h ↦ OrderDual.ofDual.injective (acxSubmodule_injective hu hg C X hX h),
      fun M ↦ let ⟨t, ht⟩ := acxSubmodule_surjective hu hg C X hX M; ⟨OrderDual.toDual t, ht⟩⟩
  map_rel_iff' := acxSubmodule_le_iff hu hg C X hX _ _

@[simp, grind =] theorem lcxSubmoduleOrderIso_apply (t : (LCX u C X)ᵒᵈ) :
    lcxSubmoduleOrderIso hu hg C X hX t = acxSubmodule hu hg C X hX (OrderDual.ofDual t) := rfl

@[simp, grind =] theorem lcxSubmoduleOrderIso_symm_acxSubmodule (t : LCX u C X) :
    (lcxSubmoduleOrderIso hu hg C X hX).symm (acxSubmodule hu hg C X hX t) =
      OrderDual.toDual t :=
  (lcxSubmoduleOrderIso hu hg C X hX).symm_apply_apply (OrderDual.toDual t)

@[simp, grind =] theorem acxSubmodule_lcxSubmoduleOrderIso_symm
    (M : Submodule (SmithAlgebra k g) (ACX hu hg C X hX)) :
    acxSubmodule hu hg C X hX (OrderDual.ofDual ((lcxSubmoduleOrderIso hu hg C X hX).symm M)) =
      M :=
  (lcxSubmoduleOrderIso hu hg C X hX).apply_symm_apply M

/-- Membership in any submodule `M` of `ACX` is divisibility by its corresponding polynomial in
`LCX u C X`. -/
theorem mem_iff_dvd_lcxSubmoduleOrderIso_symm
    (M : Submodule (SmithAlgebra k g) (ACX hu hg C X hX)) (v : ACX hu hg C X hX) :
    v ∈ M ↔ ((OrderDual.ofDual ((lcxSubmoduleOrderIso hu hg C X hX).symm M) : LCX u C X) : k[X]) ∣
      ACX.toPoly hu hg C X hX v := by
  rw [← mem_acxSubmodule_iff, acxSubmodule_lcxSubmoduleOrderIso_symm]

/-- The shifted quotients satisfy `p̄(X + 1) * q̄(X) = u + C`. -/
theorem lcxQuotP_comp_mul_lcxQuotQ (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) (t : LCX u C X) (ht : (t : k[X]) ≠ 0) :
    (lcxQuotP u C X t).comp (Polynomial.X + 1) * lcxQuotQ X t = u + Polynomial.C C := by
  have htc : (t : k[X]).comp (Polynomial.X + 1) ≠ 0 :=
    (monic_comp_X_add_one (t.2.monic_of_ne_zero ht)).ne_zero
  have hp_shift : (t : k[X]).comp (Polynomial.X + 1) * (lcxQuotP u C X t).comp (Polynomial.X + 1) =
      (t : k[X]) * (acxP u C X).comp (Polynomial.X + 1) := by
    have h := congrArg (fun f : k[X] ↦ f.comp (Polynomial.X + 1)) (mul_lcxQuotP t ht)
    simpa only [Polynomial.mul_comp, comp_X_sub_one_comp_X_add_one] using h
  refine mul_left_cancel₀ (mul_ne_zero ht htc) ?_
  calc ((t : k[X]) * (t : k[X]).comp (Polynomial.X + 1)) *
        ((lcxQuotP u C X t).comp (Polynomial.X + 1) * lcxQuotQ X t)
      = ((t : k[X]).comp (Polynomial.X + 1) * (lcxQuotP u C X t).comp (Polynomial.X + 1)) *
          ((t : k[X]) * lcxQuotQ X t) := by ring
    _ = ((t : k[X]) * (acxP u C X).comp (Polynomial.X + 1)) *
          ((t : k[X]).comp (Polynomial.X + 1) * acxQ X) := by rw [hp_shift, mul_lcxQuotQ t ht]
    _ = ((t : k[X]) * (t : k[X]).comp (Polynomial.X + 1)) *
          ((acxP u C X).comp (Polynomial.X + 1) * acxQ X) := by ring
    _ = ((t : k[X]) * (t : k[X]).comp (Polynomial.X + 1)) * (u + Polynomial.C C) := by
          rw [acxP_comp_mul_acxQ hu hg C X hX]

/-- The roots of `lcxQuotQ X t` form a submultiset of `(u + C).roots`. -/
theorem roots_lcxQuotQ_le (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) (t : LCX u C X) (ht : (t : k[X]) ≠ 0) :
    (lcxQuotQ X t).roots ≤ (u + Polynomial.C C).roots := by
  have hprod := lcxQuotP_comp_mul_lcxQuotQ hu hg C X hX t ht
  have hne : (lcxQuotP u C X t).comp (Polynomial.X + 1) * lcxQuotQ X t ≠ 0 :=
    hprod.symm ▸ add_C_ne_zero_of_delta_ne_zero hu hg C
  rw [← hprod, Polynomial.roots_mul hne]; exact Multiset.le_add_left _ _

/-- `acxP u C (lcxQuotQ X t).roots = lcxQuotP u C X t`. -/
theorem acxP_roots_lcxQuotQ (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) (t : LCX u C X) (ht : (t : k[X]) ≠ 0) :
    acxP u C (lcxQuotQ X t).roots = lcxQuotP u C X t := by
  have h1 : (acxP u C (lcxQuotQ X t).roots).comp (Polynomial.X + 1) * lcxQuotQ X t =
      (lcxQuotP u C X t).comp (Polynomial.X + 1) * lcxQuotQ X t := by
    rw [lcxQuotP_comp_mul_lcxQuotQ hu hg C X hX t ht,
      ← acxP_comp_mul_acxQ hu hg C _ (roots_lcxQuotQ_le hu hg C X hX t ht),
      acxQ_roots_lcxQuotQ t ht]
  have h2 := congrArg (fun f : k[X] ↦ f.comp (Polynomial.X - 1))
    (mul_right_cancel₀ (lcxQuotQ_ne_zero t ht) h1)
  simpa only [comp_X_add_one_comp_X_sub_one] using h2

/-- For nonzero `t ∈ LCX u C X`, the submodule `t k[h] ⊆ A_C(X)` is isomorphic as a
`SmithAlgebra k g`-module to `A_C((lcxQuotQ X t).roots)` via `t * f ↦ f`. -/
@[expose] def acxSubmoduleEquiv (t : LCX u C X) (ht : (t : k[X]) ≠ 0) :
    acxSubmodule hu hg C X hX t ≃ₗ[SmithAlgebra k g]
      ACX hu hg C (lcxQuotQ X t).roots (roots_lcxQuotQ_le hu hg C X hX t ht) :=
  let hX' := roots_lcxQuotQ_le hu hg C X hX t ht
  let hm := t.2.monic_of_ne_zero ht
  LinearEquiv.symm
    { toFun := fun w ↦
        ⟨ACX.ofPoly hu hg C X hX ((t : k[X]) * ACX.toPoly hu hg C _ hX' w),
          (ofPoly_mem_acxSubmodule_iff t _).mpr ⟨_, rfl⟩⟩
      invFun := fun v ↦ ACX.ofPoly hu hg C _ hX' (ACX.toPoly hu hg C X hX v.1 /ₘ (t : k[X]))
      left_inv := fun w ↦ (ACX.toPoly hu hg C _ hX').injective <| by
        rw [ACX.toPoly_ofPoly, ACX.toPoly_ofPoly]; exact Polynomial.mul_divByMonic_cancel_left _ hm
      right_inv := fun v ↦ Subtype.ext <| (ACX.toPoly hu hg C X hX).injective <| by
        rw [ACX.toPoly_ofPoly]
        have hmod := (Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr v.2
        have hdiv := Polynomial.modByMonic_add_div (ACX.toPoly hu hg C X hX v.1) (t : k[X])
        rwa [hmod, zero_add] at hdiv
      map_add' := fun w₁ w₂ ↦ Subtype.ext <| (ACX.toPoly hu hg C X hX).injective <| by
        simp only [Submodule.coe_add, map_add, ACX.toPoly_ofPoly, mul_add]
      map_smul' := fun a w ↦ Subtype.ext <| (ACX.toPoly hu hg C X hX).injective <| by
        change ACX.toPoly hu hg C X hX (ACX.ofPoly hu hg C X hX
          ((t : k[X]) * ACX.toPoly hu hg C _ hX' (a • w))) =
          ACX.toPoly hu hg C X hX (a • ACX.ofPoly hu hg C X hX
            ((t : k[X]) * ACX.toPoly hu hg C _ hX' w))
        induction a using induction_generators k g generalizing w with
        | hx =>
          rw [ACX.toPoly_ofPoly, ACX.toPoly_x_smul, ACX.x_smul_ofPoly, ACX.toPoly_ofPoly,
            Polynomial.mul_comp, acxQ_roots_lcxQuotQ t ht]
          calc (t : k[X]) * ((ACX.toPoly hu hg C _ hX' w).comp (Polynomial.X + 1) * lcxQuotQ X t)
              = (ACX.toPoly hu hg C _ hX' w).comp (Polynomial.X + 1) *
                  ((t : k[X]) * lcxQuotQ X t) := by ring
            _ = (t : k[X]).comp (Polynomial.X + 1) *
                  (ACX.toPoly hu hg C _ hX' w).comp (Polynomial.X + 1) * acxQ X := by
                  rw [mul_lcxQuotQ t ht]; ring
        | hy =>
          rw [ACX.toPoly_ofPoly, ACX.toPoly_y_smul, ACX.y_smul_ofPoly, ACX.toPoly_ofPoly,
            Polynomial.mul_comp, acxP_roots_lcxQuotQ hu hg C X hX t ht]
          calc (t : k[X]) *
                ((ACX.toPoly hu hg C _ hX' w).comp (Polynomial.X - 1) * lcxQuotP u C X t)
              = (ACX.toPoly hu hg C _ hX' w).comp (Polynomial.X - 1) *
                  ((t : k[X]) * lcxQuotP u C X t) := by ring
            _ = (t : k[X]).comp (Polynomial.X - 1) *
                  (ACX.toPoly hu hg C _ hX' w).comp (Polynomial.X - 1) * acxP u C X := by
                  rw [mul_lcxQuotP t ht]; ring
        | hh =>
          rw [← cartanHom_X (R := k) (g := g), ACX.toPoly_ofPoly, ACX.toPoly_cartanHom_smul,
            ACX.cartanHom_smul_ofPoly, ACX.toPoly_ofPoly]; ring
        | halg _ =>
          rw [← cartanHom_C (R := k) (g := g), ACX.toPoly_ofPoly, ACX.toPoly_cartanHom_smul,
            ACX.cartanHom_smul_ofPoly, ACX.toPoly_ofPoly]; ring
        | hadd _ _ ih₁ ih₂ =>
          simp only [ACX.toPoly_ofPoly, add_smul, map_add, mul_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
        | hmul a₁ a₂ ih₁ ih₂ =>
          rw [mul_smul, mul_smul, ih₁ (a₂ • w)]; congr 2
          exact (ACX.toPoly hu hg C X hX).injective (ih₂ w) }

@[simp, grind =] theorem acxSubmoduleEquiv_apply (t : LCX u C X) (ht : (t : k[X]) ≠ 0)
    (v : acxSubmodule hu hg C X hX t) :
    acxSubmoduleEquiv hu hg C X hX t ht v =
      ACX.ofPoly hu hg C _ (roots_lcxQuotQ_le hu hg C X hX t ht)
        (ACX.toPoly hu hg C X hX v.1 /ₘ (t : k[X])) := rfl

@[simp, grind =] theorem acxSubmoduleEquiv_symm_apply (t : LCX u C X) (ht : (t : k[X]) ≠ 0)
    (w : ACX hu hg C (lcxQuotQ X t).roots (roots_lcxQuotQ_le hu hg C X hX t ht)) :
    (acxSubmoduleEquiv hu hg C X hX t ht).symm w =
      ⟨ACX.ofPoly hu hg C X hX ((t : k[X]) * ACX.toPoly hu hg C _ _ w),
        (ofPoly_mem_acxSubmodule_iff t _).mpr ⟨_, rfl⟩⟩ := rfl

/-- On an explicit multiple `t * f`, `acxSubmoduleEquiv` sends `ofPoly (t * f)` to `ofPoly f`. -/
theorem acxSubmoduleEquiv_ofPoly_mul (t : LCX u C X) (ht : (t : k[X]) ≠ 0) (f : k[X]) :
    acxSubmoduleEquiv hu hg C X hX t ht
        ⟨ACX.ofPoly hu hg C X hX ((t : k[X]) * f),
          (ofPoly_mem_acxSubmodule_iff t _).mpr ⟨f, rfl⟩⟩ =
      ACX.ofPoly hu hg C _ (roots_lcxQuotQ_le hu hg C X hX t ht) f := by
  rw [acxSubmoduleEquiv_apply, ACX.toPoly_ofPoly,
    Polynomial.mul_divByMonic_cancel_left _ (t.2.monic_of_ne_zero ht)]

end SubmoduleCorrespondence

end Papers.arxiv_2308_07881
