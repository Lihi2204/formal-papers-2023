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

public import Mathlib.Order.Minimal
public import Mathlib.RingTheory.SimpleModule.Basic
public import Papers.arxiv_2308_07881.SubmoduleLattice

import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Chains, Simplicity, and Minimal Elements in $\mathcal{L}_C(X)$

Formalization of the second part of Section 3.3 of Futorny--Lopes--Mendon\c{c}a
(`arXiv:2308.07881`): the integral shift partial order $\preccurlyeq$ and strict relation
$\undernegpreccurlyeq$ on $k$, coprime shift splitting and $(p, q)$-chains, the simplicity
criterion for $A_C(X)$, the classification of minimal elements of
$\mathcal{L}_C(X) \setminus \{1\}$, and the simple-quotient and root-update step for decreasing
submodule chains.

## Main declarations

* `intShiftLE`, `intShiftLT`, `intShiftLE_refl`, `intShiftLE_trans`, `intShiftLE_antisymm`,
  `intShiftLT_iff_le_and_ne`, `intShiftLT_iff_le_add_one`.
* `isLCXPoly_mul_iff_of_root_sep`, `acxSubmodule_mul_eq_inf_of_root_sep`,
  `isLCXPoly_mul_iff_of_not_intShiftLE`, `isLCXPoly_mul_iff_of_gap_ge_two`.
* `gaplessChainPoly`, `IsPQChain`, `IsGaplessChain`, `gaplessChainPoly_mem_lcx`,
  `gaplessChainPoly_mem_lcx_of_ge_one`, `gaplessChainPoly_mem_lcx_of_isPQChain`.
* `exists_gaplessChainPoly_dvd_of_mem_lcx`, `isSimpleModule_acx_iff_lcx_trivial`,
  `isSimpleModule_acx_iff`.
* `minimal_lcx_iff_isAtom`, `minimal_lcx_iff_isCoatom_acxSubmodule`,
  `isSimpleModule_quotient_acxSubmodule_iff`, `minimal_lcx_iff`, `minimal_lcx_iff_roots_chain`,
  `isSimpleModule_quotient_of_minimal_lcx`, `roots_lcxQuotQ_gaplessChainPoly_add`,
  `roots_lcxQuotQ_gaplessChainPoly`, `minimal_lcx_gaplessChainPoly_step`.

## Source correspondence

In `main.tex` (`arXiv:2308.07881`):
* Lines 505, 563: `intShiftLE`, `intShiftLT`.
* `\label{E:sub:structure:relp}` (lines 508--531): `isLCXPoly_mul_iff_of_root_sep`,
  `acxSubmodule_mul_eq_inf_of_root_sep`, `isLCXPoly_mul_iff_of_not_intShiftLE`,
  `isLCXPoly_mul_iff_of_gap_ge_two`, `gaplessChainPoly`, `IsPQChain`, `IsGaplessChain`.
* `\label{L:sub:structure:pq}`: `gaplessChainPoly_mem_lcx`, `gaplessChainPoly_mem_lcx_of_ge_one`,
  `gaplessChainPoly_mem_lcx_of_isPQChain`.
* `\label{cor:simplicity-A_C(X)}`: `isSimpleModule_acx_iff`.
* `\label{P:sub:structure:min}`: `minimal_lcx_iff_isAtom`, `minimal_lcx_iff_isCoatom_acxSubmodule`,
  `minimal_lcx_iff`, `minimal_lcx_iff_roots_chain`.
* `\label{eq:decreasing-chain}` (lines 581--586): `isSimpleModule_quotient_acxSubmodule_iff`,
  `isSimpleModule_quotient_of_minimal_lcx`, `roots_lcxQuotQ_gaplessChainPoly_add`,
  `roots_lcxQuotQ_gaplessChainPoly`, `minimal_lcx_gaplessChainPoly_step`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_07881

open Polynomial Algebra PaperLib.Algebra PaperLib.Algebra.SmithAlgebra

section Helpers

private lemma cast_sub_one_add_one {R : Type*} [Ring R] {n : ℕ} (hn : 1 ≤ n) :
    ((n - 1 : ℕ) : R) + 1 = (n : R) := by
  rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]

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

end Helpers

/-! ### 3. Integral shift partial order $\preccurlyeq$ and strict relation $\undernegpreccurlyeq$ -/

section IntegralShiftOrder

variable {k : Type*} [Ring k]

/-- The non-strict integral shift relation $\alpha \preccurlyeq \beta$: `∃ n : ℕ, b - a = n`. -/
@[expose] def intShiftLE (a b : k) : Prop := ∃ n : ℕ, b - a = (n : k)
/-- Definitional characterization of `intShiftLE`. -/
theorem intShiftLE_def (a b : k) : intShiftLE a b = (∃ n : ℕ, b - a = (n : k)) := rfl
@[simp, grind =] theorem intShiftLE_iff (a b : k) :
    intShiftLE a b ↔ ∃ n : ℕ, b - a = (n : k) := Iff.rfl

/-- The strict integral shift relation $\alpha \undernegpreccurlyeq \beta$:
`∃ n : ℕ, 1 ≤ n ∧ b - a = n`. -/
@[expose] def intShiftLT (a b : k) : Prop := ∃ n : ℕ, 1 ≤ n ∧ b - a = (n : k)
/-- Definitional characterization of `intShiftLT`. -/
theorem intShiftLT_def (a b : k) : intShiftLT a b = (∃ n : ℕ, 1 ≤ n ∧ b - a = (n : k)) := rfl
@[simp, grind =] theorem intShiftLT_iff (a b : k) :
    intShiftLT a b ↔ ∃ n : ℕ, 1 ≤ n ∧ b - a = (n : k) := Iff.rfl

/-- Reflexivity of `intShiftLE`. -/
theorem intShiftLE_refl (a : k) : intShiftLE a a := ⟨0, by simp⟩
/-- Transitivity of `intShiftLE`. -/
theorem intShiftLE_trans {a b c : k} (hab : intShiftLE a b) (hbc : intShiftLE b c) :
    intShiftLE a c := by
  rcases hab with ⟨m, hm⟩; rcases hbc with ⟨n, hn⟩
  exact ⟨m + n, by push_cast; rw [← hm, ← hn]; abel⟩
/-- Antisymmetry of `intShiftLE` in characteristic zero. -/
theorem intShiftLE_antisymm [CharZero k] {a b : k} (hab : intShiftLE a b) (hba : intShiftLE b a) :
    a = b := by
  rcases hab with ⟨m, hm⟩; rcases hba with ⟨n, hn⟩
  have hmn : m + n = 0 := Nat.cast_eq_zero.mp (by push_cast; rw [← hm, ← hn]; abel :
    ((m + n : ℕ) : k) = 0)
  have hm0 : m = 0 := by omega
  rw [hm0, Nat.cast_zero] at hm; exact (sub_eq_zero.mp hm).symm
/-- In characteristic zero, `intShiftLT a b` holds iff `intShiftLE a b ∧ a ≠ b`. -/
theorem intShiftLT_iff_le_and_ne [CharZero k] (a b : k) :
    intShiftLT a b ↔ intShiftLE a b ∧ a ≠ b := by
  refine ⟨fun ⟨n, hn, h⟩ ↦ ⟨⟨n, h⟩, fun hab ↦ ?_⟩, fun ⟨⟨n, h⟩, hne⟩ ↦ ?_⟩
  · rw [hab, sub_self] at h; have := Nat.cast_eq_zero.mp h.symm; omega
  · refine ⟨n, ?_, h⟩; by_contra hn0
    have hn' : n = 0 := by omega
    rw [hn', Nat.cast_zero] at h; exact hne (sub_eq_zero.mp h).symm
/-- Irreflexivity of `intShiftLT` in characteristic zero. -/
theorem intShiftLT_irrefl [CharZero k] (a : k) : ¬ intShiftLT a a :=
  fun h ↦ ((intShiftLT_iff_le_and_ne a a).mp h).2 rfl
/-- `intShiftLT` implies `intShiftLE`. -/
theorem intShiftLE_of_lt {a b : k} (h : intShiftLT a b) : intShiftLE a b :=
  let ⟨n, _, hn⟩ := h; ⟨n, hn⟩
/-- Transitivity of `intShiftLT`. -/
theorem intShiftLT_trans {a b c : k} (hab : intShiftLT a b) (hbc : intShiftLT b c) :
    intShiftLT a c := by
  rcases hab with ⟨m, hm1, hm⟩; rcases hbc with ⟨n, hn1, hn⟩
  exact ⟨m + n, by omega, by push_cast; rw [← hm, ← hn]; abel⟩
/-- Mixed transitivity `a ≼ b ≺ c → a ≺ c`. -/
theorem intShiftLT_of_le_of_lt {a b c : k} (hab : intShiftLE a b) (hbc : intShiftLT b c) :
    intShiftLT a c := by
  rcases hab with ⟨m, hm⟩; rcases hbc with ⟨n, hn1, hn⟩
  exact ⟨m + n, by omega, by push_cast; rw [← hm, ← hn]; abel⟩
/-- Mixed transitivity `a ≺ b ≼ c → a ≺ c`. -/
theorem intShiftLT_of_lt_of_le {a b c : k} (hab : intShiftLT a b) (hbc : intShiftLE b c) :
    intShiftLT a c := by
  rcases hab with ⟨m, hm1, hm⟩; rcases hbc with ⟨n, hn⟩
  exact ⟨m + n, by omega, by push_cast; rw [← hm, ← hn]; abel⟩
/-- Adding any natural number preserves `intShiftLE`. -/
theorem intShiftLE_add_nat (a : k) (n : ℕ) : intShiftLE a (a + (n : k)) := ⟨n, by abel⟩
/-- `a ≼ a + 1`. -/
theorem intShiftLE_add_one (a : k) : intShiftLE a (a + 1) := ⟨1, by simp⟩
/-- `a ≺ a + 1`. -/
theorem intShiftLT_add_one (a : k) : intShiftLT a (a + 1) := ⟨1, le_rfl, by simp⟩
/-- `intShiftLT a b` is equivalent to `intShiftLE (a + 1) b`. -/
theorem intShiftLT_iff_le_add_one (a b : k) : intShiftLT a b ↔ intShiftLE (a + 1) b := by
  refine ⟨fun ⟨n, hn1, hn⟩ ↦ ⟨n - 1, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, Nat.succ_pos m, ?_⟩⟩
  · calc b - (a + 1) = (b - a) - 1 := by abel
      _ = (n : k) - 1 := by rw [hn]
      _ = ((n - 1 : ℕ) : k) := by rw [← cast_sub_one_add_one (R := k) hn1]; abel
  · push_cast; rw [← hm]; abel
/-- `intShiftLT (a - 1) b` is equivalent to `intShiftLE a b`. -/
theorem intShiftLT_sub_one_iff (a b : k) : intShiftLT (a - 1) b ↔ intShiftLE a b := by
  simpa only [sub_add_cancel] using intShiftLT_iff_le_add_one (a - 1) b

end IntegralShiftOrder

/-! ### 4. Coprime shift splitting, gapless chain polynomials, and $(p, q)$-chains -/

section SplittingAndChains

private lemma isCoprime_of_disjoint_roots {k : Type*} [Field k] [IsAlgClosed k] {f₁ f₂ : k[X]}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hdisj : ∀ r : k, ¬ (r ∈ f₁.roots ∧ r ∈ f₂.roots)) :
    IsCoprime f₁ f₂ := by
  classical
  let d : k[X] := EuclideanDomain.gcd f₁ f₂
  have hd_unit : IsUnit d := by
    by_contra hnu
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root d
      (fun hd0 ↦ hnu (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0))
    have hmem : ∀ {f : k[X]}, f ≠ 0 → d ∣ f → r ∈ f.roots := fun hf ⟨q, hq⟩ ↦
      (Polynomial.mem_roots hf).mpr (by rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, hr,
        zero_mul])
    exact hdisj r ⟨hmem hf₁ (EuclideanDomain.gcd_dvd_left f₁ f₂),
      hmem hf₂ (EuclideanDomain.gcd_dvd_right f₁ f₂)⟩
  rcases hd_unit.exists_left_inv with ⟨u, hu⟩
  refine ⟨u * EuclideanDomain.gcdA f₁ f₂, u * EuclideanDomain.gcdB f₁ f₂, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab f₁ f₂
  calc u * EuclideanDomain.gcdA f₁ f₂ * f₁ + u * EuclideanDomain.gcdB f₁ f₂ * f₂
      = u * (f₁ * EuclideanDomain.gcdA f₁ f₂ + f₂ * EuclideanDomain.gcdB f₁ f₂) := by ring
    _ = 1 := by rw [← hbez, hu]

private lemma mem_roots_comp_sub_one_iff {k : Type*} [Field k] {f : k[X]} (hf : f.Monic) (r : k) :
    r ∈ (f.comp (Polynomial.X - 1)).roots ↔ r - 1 ∈ f.roots := by
  rw [Polynomial.mem_roots (monic_comp_X_sub_one hf).ne_zero, Polynomial.mem_roots hf.ne_zero,
    Polynomial.IsRoot.def, Polynomial.IsRoot.def, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one]

private lemma mem_roots_comp_add_one_iff {k : Type*} [Field k] {f : k[X]} (hf : f.Monic) (r : k) :
    r ∈ (f.comp (Polynomial.X + 1)).roots ↔ r + 1 ∈ f.roots := by
  rw [Polynomial.mem_roots (monic_comp_X_add_one hf).ne_zero, Polynomial.mem_roots hf.ne_zero,
    Polynomial.IsRoot.def, Polynomial.IsRoot.def, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]

private lemma coprime_shift_dvd_iff {R : Type*} [CommRing R] {t₁ t₂ s f : R[X]}
    (hcop : IsCoprime t₁ t₂) (h12 : IsCoprime t₁ (t₂.comp s)) (h21 : IsCoprime t₂ (t₁.comp s)) :
    t₁ * t₂ ∣ (t₁ * t₂).comp s * f ↔ t₁ ∣ t₁.comp s * f ∧ t₂ ∣ t₂.comp s * f := by
  rw [Polynomial.mul_comp]
  have hmul : ∀ c : R[X], t₁ * t₂ ∣ c ↔ t₁ ∣ c ∧ t₂ ∣ c := fun c ↦
    ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩, fun ⟨h1, h2⟩ ↦ hcop.mul_dvd h1 h2⟩
  rw [hmul]
  refine and_congr ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩ ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · exact h12.dvd_of_dvd_mul_left (by simpa only [mul_left_comm, mul_assoc] using hd)
  · simpa only [mul_left_comm, mul_assoc] using dvd_mul_of_dvd_right hd (t₂.comp s)
  · exact h21.dvd_of_dvd_mul_left (by simpa only [mul_assoc] using hd)
  · simpa only [mul_assoc] using dvd_mul_of_dvd_right hd (t₁.comp s)

/-- Coprime shift splitting in $\mathcal{L}_C(X)$: if `t₁` and `t₂` are monic polynomials whose
roots never differ by `0`, `1`, or `-1`, then `t₁ * t₂ ∈ LCX u C X` iff both `t₁` and `t₂` belong
to `LCX u C X`. -/
theorem isLCXPoly_mul_iff_of_root_sep {k : Type*} [Field k] [IsAlgClosed k]
    (u : k[X]) (C : k) (X : Multiset k) {t₁ t₂ : k[X]} (hm₁ : t₁.Monic) (hm₂ : t₂.Monic)
    (hsep : ∀ a ∈ t₁.roots, ∀ b ∈ t₂.roots, b ≠ a ∧ b ≠ a + 1 ∧ b ≠ a - 1) :
    IsLCXPoly u C X (t₁ * t₂) ↔ IsLCXPoly u C X t₁ ∧ IsLCXPoly u C X t₂ := by
  have hcop : IsCoprime t₁ t₂ :=
    isCoprime_of_disjoint_roots hm₁.ne_zero hm₂.ne_zero fun r ⟨h1, h2⟩ ↦ (hsep r h1 r h2).1 rfl
  have h12s : IsCoprime t₁ (t₂.comp (Polynomial.X - 1)) :=
    isCoprime_of_disjoint_roots hm₁.ne_zero (monic_comp_X_sub_one hm₂).ne_zero fun r ⟨h1, h2⟩ ↦
      (hsep r h1 (r - 1) ((mem_roots_comp_sub_one_iff hm₂ r).mp h2)).2.2 rfl
  have h21s : IsCoprime t₂ (t₁.comp (Polynomial.X - 1)) :=
    isCoprime_of_disjoint_roots hm₂.ne_zero (monic_comp_X_sub_one hm₁).ne_zero fun r ⟨h2, h1⟩ ↦
      (hsep (r - 1) ((mem_roots_comp_sub_one_iff hm₁ r).mp h1) r h2).2.1 (by abel)
  have h12a : IsCoprime t₁ (t₂.comp (Polynomial.X + 1)) :=
    isCoprime_of_disjoint_roots hm₁.ne_zero (monic_comp_X_add_one hm₂).ne_zero fun r ⟨h1, h2⟩ ↦
      (hsep r h1 (r + 1) ((mem_roots_comp_add_one_iff hm₂ r).mp h2)).2.1 rfl
  have h21a : IsCoprime t₂ (t₁.comp (Polynomial.X + 1)) :=
    isCoprime_of_disjoint_roots hm₂.ne_zero (monic_comp_X_add_one hm₁).ne_zero fun r ⟨h2, h1⟩ ↦
      (hsep (r + 1) ((mem_roots_comp_add_one_iff hm₁ r).mp h1) r h2).2.2 (by abel)
  simp only [isLCXPoly_iff, hm₁, hm₂, hm₁.mul hm₂, or_true, true_and,
    coprime_shift_dvd_iff hcop h12s h21s, coprime_shift_dvd_iff hcop h12a h21a]
  tauto

/-- Under coprime root separation, the submodule attached to `t₁ * t₂` is the intersection of the
submodules attached to `t₁` and `t₂`. -/
theorem acxSubmodule_mul_eq_inf_of_root_sep {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) {t₁ t₂ t₁₂ : LCX u C X}
    (ht₁ : (t₁ : k[X]) ≠ 0) (ht₂ : (t₂ : k[X]) ≠ 0) (hmul : (t₁₂ : k[X]) = (t₁ : k[X]) * t₂)
    (hsep : ∀ a ∈ (t₁ : k[X]).roots, ∀ b ∈ (t₂ : k[X]).roots, b ≠ a ∧ b ≠ a + 1 ∧ b ≠ a - 1) :
    acxSubmodule hu hg C X hX t₁₂ =
      acxSubmodule hu hg C X hX t₁ ⊓ acxSubmodule hu hg C X hX t₂ := by
  have hcop : IsCoprime (t₁ : k[X]) (t₂ : k[X]) :=
    isCoprime_of_disjoint_roots ht₁ ht₂ fun r ⟨h1, h2⟩ ↦ (hsep r h1 r h2).1 rfl
  ext v; simp only [Submodule.mem_inf, mem_acxSubmodule_iff, hmul]
  exact ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
    fun ⟨h1, h2⟩ ↦ hcop.mul_dvd h1 h2⟩

/-- Coprime shift splitting across distinct `ℤ`-cosets (incomparable under `intShiftLE`). -/
theorem isLCXPoly_mul_iff_of_not_intShiftLE {k : Type*} [Field k] [IsAlgClosed k]
    (u : k[X]) (C : k) (X : Multiset k) {t₁ t₂ : k[X]} (hm₁ : t₁.Monic) (hm₂ : t₂.Monic)
    (hinc : ∀ a ∈ t₁.roots, ∀ b ∈ t₂.roots, ¬ intShiftLE a b ∧ ¬ intShiftLE b a) :
    IsLCXPoly u C X (t₁ * t₂) ↔ IsLCXPoly u C X t₁ ∧ IsLCXPoly u C X t₂ := by
  refine isLCXPoly_mul_iff_of_root_sep u C X hm₁ hm₂ fun a ha b hb ↦ ?_
  rcases hinc a ha b hb with ⟨hab, hba⟩
  exact ⟨fun heq ↦ hab (heq ▸ intShiftLE_refl a), fun heq ↦ hab (heq ▸ intShiftLE_add_one a),
    fun heq ↦ hba ⟨1, by rw [heq, Nat.cast_one]; abel⟩⟩

/-- Coprime shift splitting across an integer gap of size at least `2`. -/
theorem isLCXPoly_mul_iff_of_gap_ge_two {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (u : k[X]) (C : k) (X : Multiset k) {t₁ t₂ : k[X]} (hm₁ : t₁.Monic) (hm₂ : t₂.Monic)
    (hgap : ∀ a ∈ t₁.roots, ∀ b ∈ t₂.roots, ∃ n : ℕ, 2 ≤ n ∧ b - a = (n : k)) :
    IsLCXPoly u C X (t₁ * t₂) ↔ IsLCXPoly u C X t₁ ∧ IsLCXPoly u C X t₂ := by
  refine isLCXPoly_mul_iff_of_root_sep u C X hm₁ hm₂ fun a ha b hb ↦ ?_
  rcases hgap a ha b hb with ⟨n, hn2, hn⟩
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [heq, sub_self] at hn; have := Nat.cast_eq_zero.mp hn.symm; omega
  · rw [heq, add_sub_cancel_left] at hn; have := Nat.cast_eq_one.mp hn.symm; omega
  · have : n + 1 = 0 := Nat.cast_eq_zero.mp (by push_cast; rw [← hn, heq]; abel :
      ((n + 1 : ℕ) : k) = 0)
    omega

section GaplessChain

variable {k : Type*} [CommRing k]

/-- The monic gapless chain polynomial `∏_{j=0}^{m-1} (X - (a + j))` starting at `a` of length
`m`. -/
@[expose] def gaplessChainPoly (a : k) (m : ℕ) : k[X] :=
  ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (a + (j : k)))
/-- Definitional characterization of `gaplessChainPoly`. -/
theorem gaplessChainPoly_def (a : k) (m : ℕ) :
    gaplessChainPoly a m = ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (a + (j : k))) := rfl
@[simp, grind =] theorem gaplessChainPoly_zero (a : k) : gaplessChainPoly a 0 = 1 := by
  simp [gaplessChainPoly_def]

/-- Right-extension formula for `gaplessChainPoly`. -/
theorem gaplessChainPoly_succ (a : k) (m : ℕ) :
    gaplessChainPoly a (m + 1) =
      gaplessChainPoly a m * (Polynomial.X - Polynomial.C (a + (m : k))) := by
  rw [gaplessChainPoly_def, Finset.prod_range_succ, ← gaplessChainPoly_def]

/-- Left-extension formula for `gaplessChainPoly`. -/
theorem gaplessChainPoly_succ' (a : k) (m : ℕ) :
    gaplessChainPoly a (m + 1) = (Polynomial.X - Polynomial.C a) * gaplessChainPoly (a + 1) m := by
  rw [gaplessChainPoly_def, Finset.prod_range_succ', gaplessChainPoly_def, mul_comm]
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  exact congrArg _ (Finset.prod_congr rfl fun _ _ ↦ by congr 2; abel)

/-- Concatenation formula for `gaplessChainPoly`. -/
theorem gaplessChainPoly_add (a : k) (m₁ m₂ : ℕ) :
    gaplessChainPoly a (m₁ + m₂) = gaplessChainPoly a m₁ * gaplessChainPoly (a + (m₁ : k)) m₂ := by
  rw [gaplessChainPoly_def, Finset.prod_range_add, ← gaplessChainPoly_def, gaplessChainPoly_def]
  exact congrArg _ (Finset.prod_congr rfl fun _ _ ↦ by push_cast; rw [add_assoc])

/-- Every `gaplessChainPoly a m` is monic. -/
theorem gaplessChainPoly_monic (a : k) (m : ℕ) : (gaplessChainPoly a m).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
/-- Every `gaplessChainPoly a m` is nonzero over a nontrivial commutative ring. -/
theorem gaplessChainPoly_ne_zero [Nontrivial k] (a : k) (m : ℕ) : gaplessChainPoly a m ≠ 0 :=
  (gaplessChainPoly_monic a m).ne_zero

@[simp, grind =] theorem natDegree_gaplessChainPoly [Nontrivial k] (a : k) (m : ℕ) :
    (gaplessChainPoly a m).natDegree = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [gaplessChainPoly_succ, (gaplessChainPoly_monic a m).natDegree_mul
      (Polynomial.monic_X_sub_C _), ih, Polynomial.natDegree_X_sub_C]

/-- A nonempty `gaplessChainPoly` (`1 ≤ m`) is never equal to `1`. -/
theorem gaplessChainPoly_ne_one [Nontrivial k] (a : k) {m : ℕ} (hm : 1 ≤ m) :
    gaplessChainPoly a m ≠ 1 := fun h1 ↦ by
  have hdeg := congrArg Polynomial.natDegree h1
  rw [natDegree_gaplessChainPoly, Polynomial.natDegree_one] at hdeg; omega

/-- Backward shift of `gaplessChainPoly`. -/
theorem gaplessChainPoly_comp_sub_one (a : k) (m : ℕ) :
    (gaplessChainPoly a m).comp (Polynomial.X - 1) = gaplessChainPoly (a + 1) m := by
  rw [gaplessChainPoly_def, gaplessChainPoly_def, Polynomial.comp_eq_aeval, map_prod]
  refine Finset.prod_congr rfl fun _ _ ↦ ?_
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.algebraMap_eq, map_add,
    map_one]; ring

/-- Forward shift of `gaplessChainPoly`. -/
theorem gaplessChainPoly_comp_add_one (a : k) (m : ℕ) :
    (gaplessChainPoly a m).comp (Polynomial.X + 1) = gaplessChainPoly (a - 1) m := by
  rw [gaplessChainPoly_def, gaplessChainPoly_def, Polynomial.comp_eq_aeval, map_prod]
  refine Finset.prod_congr rfl fun _ _ ↦ ?_
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.algebraMap_eq, map_add,
    map_one]; ring

/-- Key backward shift identity `(X - a) * s(X - 1) = s(X) * (X - (a + m))`. -/
theorem X_sub_C_mul_gaplessChainPoly_comp_sub_one (a : k) (m : ℕ) :
    (Polynomial.X - Polynomial.C a) * (gaplessChainPoly a m).comp (Polynomial.X - 1) =
      gaplessChainPoly a m * (Polynomial.X - Polynomial.C (a + (m : k))) := by
  rw [gaplessChainPoly_comp_sub_one, ← gaplessChainPoly_succ', gaplessChainPoly_succ]

/-- Key forward shift identity `(X - (a + m - 1)) * s(X + 1) = s(X) * (X - (a - 1))` for `1 ≤ m`. -/
theorem X_sub_C_mul_gaplessChainPoly_comp_add_one (a : k) {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.X - Polynomial.C (a + ((m - 1 : ℕ) : k))) *
        (gaplessChainPoly a m).comp (Polynomial.X + 1) =
      gaplessChainPoly a m * (Polynomial.X - Polynomial.C (a - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  rw [gaplessChainPoly_comp_add_one, mul_comm (Polynomial.X - _)]
  have h1 : gaplessChainPoly (a - 1) (n + 2) =
      gaplessChainPoly (a - 1) (n + 1) * (Polynomial.X - Polynomial.C (a + (n : k))) := by
    have hcoeff : a - 1 + ((n + 1 : ℕ) : k) = a + (n : k) := by push_cast; ring
    rw [gaplessChainPoly_succ, hcoeff]
  have h2 : gaplessChainPoly (a - 1) (n + 2) =
      (Polynomial.X - Polynomial.C (a - 1)) * gaplessChainPoly a (n + 1) := by
    simpa only [sub_add_cancel] using gaplessChainPoly_succ' (a - 1) (n + 1)
  rw [← h1, h2, mul_comm]

/-- Sub-interval divisibility between gapless chain polynomials. -/
theorem gaplessChainPoly_dvd_gaplessChainPoly (a : k) {j n m : ℕ} (h : j + n ≤ m) :
    gaplessChainPoly (a + (j : k)) n ∣ gaplessChainPoly a m := by
  have hm : m = j + n + (m - (j + n)) := (Nat.add_sub_cancel' h).symm
  rw [hm, gaplessChainPoly_add, gaplessChainPoly_add]
  exact ⟨gaplessChainPoly a j * gaplessChainPoly (a + ((j + n : ℕ) : k)) (m - (j + n)), by ring⟩

end GaplessChain

/-- Expressing `gaplessChainPoly a m` as `acxQ` of its multiset of roots. -/
theorem gaplessChainPoly_eq_acxQ {k : Type*} [Field k] (a : k) (m : ℕ) :
    gaplessChainPoly a m = acxQ ((Multiset.range m).map fun j : ℕ ↦ a + (j : k)) := by
  rw [gaplessChainPoly_def, acxQ_def, Multiset.map_map]; rfl
@[simp, grind =] theorem roots_gaplessChainPoly {k : Type*} [Field k] (a : k) (m : ℕ) :
    (gaplessChainPoly a m).roots = (Multiset.range m).map fun j : ℕ ↦ a + (j : k) := by
  rw [gaplessChainPoly_eq_acxQ, roots_acxQ]
/-- Membership in the roots of `gaplessChainPoly a m`. -/
theorem mem_roots_gaplessChainPoly_iff {k : Type*} [Field k] (a : k) (m : ℕ) (r : k) :
    r ∈ (gaplessChainPoly a m).roots ↔ ∃ j < m, r = a + (j : k) := by
  rw [roots_gaplessChainPoly, Multiset.mem_map]
  exact ⟨fun ⟨j, hj, hr⟩ ↦ ⟨j, Multiset.mem_range.mp hj, hr.symm⟩,
    fun ⟨j, hj, hr⟩ ↦ ⟨j, Multiset.mem_range.mpr hj, hr.symm⟩⟩
/-- In characteristic zero, `gaplessChainPoly a m` has no repeated roots. -/
theorem nodup_roots_gaplessChainPoly {k : Type*} [Field k] [CharZero k] (a : k) (m : ℕ) :
    (gaplessChainPoly a m).roots.Nodup := by
  rw [roots_gaplessChainPoly]
  exact (Multiset.nodup_range m).map fun _ _ h ↦ Nat.cast_injective (add_left_cancel h)

/-- A nonempty finite tuple `α : Fin n → k` (`1 ≤ n`) is a `(p, q)`-chain if it is monotone for
`intShiftLE`, `α 0 - 1 ∈ rootsComplement u C X`, and `α (n - 1) ∈ X`. -/
@[expose] def IsPQChain {k : Type*} [Field k] (u : k[X]) (C : k) (X : Multiset k) {n : ℕ}
    (hn : 1 ≤ n) (α : Fin n → k) : Prop :=
  (∀ i j : Fin n, i ≤ j → intShiftLE (α i) (α j)) ∧
    α ⟨0, hn⟩ - 1 ∈ rootsComplement u C X ∧ α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∈ X
/-- Definitional characterization of `IsPQChain`. -/
theorem isPQChain_def {k : Type*} [Field k] (u : k[X]) (C : k) (X : Multiset k) {n : ℕ}
    (hn : 1 ≤ n) (α : Fin n → k) :
    IsPQChain u C X hn α = ((∀ i j : Fin n, i ≤ j → intShiftLE (α i) (α j)) ∧
      α ⟨0, hn⟩ - 1 ∈ rootsComplement u C X ∧ α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∈ X) := rfl
@[simp, grind =] theorem isPQChain_iff {k : Type*} [Field k] (u : k[X]) (C : k) (X : Multiset k)
    {n : ℕ} (hn : 1 ≤ n) (α : Fin n → k) :
    IsPQChain u C X hn α ↔ (∀ i j : Fin n, i ≤ j → intShiftLE (α i) (α j)) ∧
      α ⟨0, hn⟩ - 1 ∈ rootsComplement u C X ∧ α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∈ X := Iff.rfl

/-- A finite tuple `α : Fin n → k` is gapless if consecutive differences lie in `{0, 1}`. -/
@[expose] def IsGaplessChain {k : Type*} [Ring k] {n : ℕ} (α : Fin n → k) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < n),
    α ⟨i + 1, hi⟩ - α ⟨i, Nat.lt_of_succ_lt hi⟩ = 0 ∨
      α ⟨i + 1, hi⟩ - α ⟨i, Nat.lt_of_succ_lt hi⟩ = 1
/-- Definitional characterization of `IsGaplessChain`. -/
theorem isGaplessChain_def {k : Type*} [Ring k] {n : ℕ} (α : Fin n → k) :
    IsGaplessChain α = (∀ (i : ℕ) (hi : i + 1 < n),
      α ⟨i + 1, hi⟩ - α ⟨i, Nat.lt_of_succ_lt hi⟩ = 0 ∨
        α ⟨i + 1, hi⟩ - α ⟨i, Nat.lt_of_succ_lt hi⟩ = 1) := rfl
@[simp, grind =] theorem isGaplessChain_iff {k : Type*} [Ring k] {n : ℕ} (α : Fin n → k) :
    IsGaplessChain α ↔ ∀ (i : ℕ) (hi : i + 1 < n),
      α ⟨i + 1, hi⟩ - α ⟨i, Nat.lt_of_succ_lt hi⟩ = 0 ∨
        α ⟨i + 1, hi⟩ - α ⟨i, Nat.lt_of_succ_lt hi⟩ = 1 := Iff.rfl

/-- If `a - 1 ∈ rootsComplement u C X` and `b ∈ X` with `b - a = m`, then the filled gapless
chain polynomial `gaplessChainPoly a (m + 1)` belongs to `LCX u C X`. -/
theorem gaplessChainPoly_mem_lcx {k : Type*} [Field k] (u : k[X]) (C : k) (X : Multiset k)
    {a b : k} {m : ℕ} (ha : a - 1 ∈ rootsComplement u C X) (hb : b ∈ X) (hba : b - a = (m : k)) :
    gaplessChainPoly a (m + 1) ∈ LCX u C X := by
  have hbeq : b = a + (m : k) := eq_add_of_sub_eq' hba
  refine ⟨Or.inr (gaplessChainPoly_monic a (m + 1)), ?_, ?_⟩
  · rcases X_sub_C_dvd_acxP_of_mem_rootsComplement u C X ha with ⟨r, hr⟩
    refine ⟨(Polynomial.X - Polynomial.C (a + ((m + 1 : ℕ) : k))) * r, ?_⟩
    calc (gaplessChainPoly a (m + 1)).comp (Polynomial.X - 1) * acxP u C X
        = ((Polynomial.X - Polynomial.C a) *
            (gaplessChainPoly a (m + 1)).comp (Polynomial.X - 1)) * r := by rw [hr]; ring
      _ = gaplessChainPoly a (m + 1) *
            ((Polynomial.X - Polynomial.C (a + ((m + 1 : ℕ) : k))) * r) := by
            rw [X_sub_C_mul_gaplessChainPoly_comp_sub_one]; ring
  · rcases X_sub_C_dvd_acxQ_of_mem hb with ⟨r, hr⟩
    refine ⟨(Polynomial.X - Polynomial.C (a - 1)) * r, ?_⟩
    calc (gaplessChainPoly a (m + 1)).comp (Polynomial.X + 1) * acxQ X
        = ((Polynomial.X - Polynomial.C (a + ((m + 1 - 1 : ℕ) : k))) *
            (gaplessChainPoly a (m + 1)).comp (Polynomial.X + 1)) * r := by
            rw [hr, hbeq, Nat.add_sub_cancel]; ring
      _ = gaplessChainPoly a (m + 1) * ((Polynomial.X - Polynomial.C (a - 1)) * r) := by
            rw [X_sub_C_mul_gaplessChainPoly_comp_add_one a (Nat.succ_pos m)]; ring

/-- Variant of `gaplessChainPoly_mem_lcx` parameterized by length `m ≥ 1`. -/
theorem gaplessChainPoly_mem_lcx_of_ge_one {k : Type*} [Field k] (u : k[X]) (C : k)
    (X : Multiset k) {a : k} {m : ℕ} (hm : 1 ≤ m)
    (ha : a - 1 ∈ rootsComplement u C X) (hb : a + ((m - 1 : ℕ) : k) ∈ X) :
    gaplessChainPoly a m ∈ LCX u C X := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel] at hb
  exact gaplessChainPoly_mem_lcx u C X ha hb (by abel)

/-- For any `(p, q)`-chain `α : Fin n → k` with span `α (n - 1) - α 0 = m`, the filled gapless
chain polynomial `gaplessChainPoly (α 0) (m + 1)` belongs to `LCX u C X`. -/
theorem gaplessChainPoly_mem_lcx_of_isPQChain {k : Type*} [Field k] (u : k[X]) (C : k)
    (X : Multiset k) {n : ℕ} (hn : 1 ≤ n) {α : Fin n → k} (hα : IsPQChain u C X hn α)
    {m : ℕ} (hm : α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - α ⟨0, hn⟩ = (m : k)) :
    gaplessChainPoly (α ⟨0, hn⟩) (m + 1) ∈ LCX u C X :=
  gaplessChainPoly_mem_lcx u C X hα.2.1 hα.2.2 hm

end SplittingAndChains

/-! ### 5. Gapless block extraction and simplicity criterion for $A_C(X)$ -/

section Simplicity

private lemma exists_not_mem_of_injective {α : Type*} (S : Multiset α) (f : ℕ → α)
    (hf : Function.Injective f) : ∃ n : ℕ, f n ∉ S := by
  classical
  by_contra hall; push Not at hall
  have hsub : Finset.univ.image (fun i : Fin (S.card + 1) ↦ f i.1) ⊆ S.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact Multiset.mem_toFinset.mpr (hall i.1)
  have hcard1 : (Finset.univ.image (fun i : Fin (S.card + 1) ↦ f i.1)).card = S.card + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (hf h)), Finset.card_fin]
  have hcard2 := le_trans (Finset.card_le_card hsub) (Multiset.toFinset_card_le S)
  omega

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
  (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)

/-- Every polynomial `t ∈ LCX u C X` with `t ≠ 0` and `t ≠ 1` is divisible by a nonempty gapless
chain polynomial `gaplessChainPoly a m ∈ LCX u C X` (`1 ≤ m`) with
`a - 1 ∈ rootsComplement u C X` and `a + (m - 1) ∈ X`. -/
theorem exists_gaplessChainPoly_dvd_of_mem_lcx (hu : delta k u = g) (hg : g ≠ 0) (C : k)
    (X : Multiset k) {t : k[X]} (ht : t ∈ LCX u C X) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    ∃ (a : k) (m : ℕ), 1 ≤ m ∧ gaplessChainPoly a m ∈ LCX u C X ∧ gaplessChainPoly a m ∣ t ∧
      a - 1 ∈ rootsComplement u C X ∧ a + ((m - 1 : ℕ) : k) ∈ X := by
  classical
  have htm : t.Monic := ht.monic_of_ne_zero ht0
  have hdeg0 : t.degree ≠ 0 := fun hd0 ↦ ht1 <| by
    have hnat : t.natDegree = 0 := by
      rw [Polynomial.degree_eq_natDegree ht0] at hd0; exact Nat.cast_eq_zero.mp hd0
    have hlc : t.coeff 0 = 1 := by
      simpa only [Polynomial.leadingCoeff, hnat] using htm.leadingCoeff
    rw [Polynomial.eq_C_of_natDegree_eq_zero hnat, hlc, map_one]
  obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_root t hdeg0
  have hr₀_mem : r₀ ∈ t.roots := (Polynomial.mem_roots ht0).mpr hr₀
  have hex_down : ∃ n : ℕ, r₀ - (n : k) ∉ t.roots := exists_not_mem_of_injective t.roots
    (fun n : ℕ ↦ r₀ - (n : k)) fun _ _ h ↦ Nat.cast_injective (sub_right_inj.mp h)
  let d : ℕ := Nat.find hex_down
  have hd_not : r₀ - (d : k) ∉ t.roots := Nat.find_spec hex_down
  have hd_pos : 1 ≤ d := by
    by_contra h0; have hd0 : d = 0 := by omega
    rw [hd0, Nat.cast_zero, sub_zero] at hd_not; exact hd_not hr₀_mem
  let a : k := r₀ - ((d - 1 : ℕ) : k)
  have ha_mem : a ∈ t.roots := not_not.mp (Nat.find_min hex_down (m := d - 1) (by omega))
  have ha_sub_not : a - 1 ∉ t.roots := by
    have hcast : a - 1 = r₀ - (d : k) := by
      dsimp only [a]; rw [← cast_sub_one_add_one (R := k) hd_pos]; abel
    rwa [hcast]
  have hex_up : ∃ n : ℕ, a + (n : k) ∉ t.roots := exists_not_mem_of_injective t.roots
    (fun n : ℕ ↦ a + (n : k)) fun _ _ h ↦ Nat.cast_injective (add_left_cancel h)
  let m : ℕ := Nat.find hex_up
  have hm_not : a + (m : k) ∉ t.roots := Nat.find_spec hex_up
  have hm_pos : 1 ≤ m := by
    by_contra h0; have hm0 : m = 0 := by omega
    rw [hm0, Nat.cast_zero, add_zero] at hm_not; exact hm_not ha_mem
  have hmem_range : ∀ j < m, a + (j : k) ∈ t.roots :=
    fun j hj ↦ not_not.mp (Nat.find_min hex_up hj)
  let I : Finset k := (Finset.range m).image (fun j : ℕ ↦ a + (j : k))
  let S₁ : Multiset k := t.roots.filter (· ∈ I)
  let S₂ : Multiset k := t.roots.filter (· ∉ I)
  let t₁ : k[X] := acxQ S₁
  have ht_acxQ : t = acxQ t.roots := by
    have hsp := (IsAlgClosed.splits t).eq_prod_roots
    rwa [htm.leadingCoeff, map_one, one_mul, ← acxQ_def] at hsp
  have ht_eq : t = t₁ * acxQ S₂ := by
    rw [ht_acxQ, ← Multiset.filter_add_not (· ∈ I) t.roots, acxQ_add]
  have hsep : ∀ x ∈ t₁.roots, ∀ y ∈ (acxQ S₂).roots, y ≠ x ∧ y ≠ x + 1 ∧ y ≠ x - 1 := by
    intro x hx y hy; rw [roots_acxQ] at hx hy
    rcases Finset.mem_image.mp (Multiset.mem_filter.mp hx).2 with ⟨j, hj, rfl⟩
    have hjm := Finset.mem_range.mp hj
    have hyT := (Multiset.mem_filter.mp hy).1; have hyNI := (Multiset.mem_filter.mp hy).2
    refine ⟨fun heq ↦ hyNI (heq ▸ (Multiset.mem_filter.mp hx).2), fun heq ↦ ?_, fun heq ↦ ?_⟩
    · by_cases hj1 : j + 1 < m
      · exact hyNI (heq ▸ Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr hj1,
          by push_cast; abel⟩)
      · exact hm_not ((by rw [← (by omega : j + 1 = m), heq]; push_cast; abel : a + (m : k) = y)
          ▸ hyT)
    · by_cases hj0 : j = 0
      · exact ha_sub_not ((by rw [heq, hj0, Nat.cast_zero, add_zero] : a - 1 = y) ▸ hyT)
      · exact hyNI (heq ▸ Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega),
          by rw [← cast_sub_one_add_one (R := k) (by omega : 1 ≤ j)]; abel⟩)
  have ht₁_lcx : IsLCXPoly u C X t₁ :=
    ((isLCXPoly_mul_iff_of_root_sep u C X (acxQ_monic S₁) (acxQ_monic S₂) hsep).mp
      (ht_eq ▸ ht)).1
  have ha_S₁ : a ∈ t₁.roots := by
    rw [roots_acxQ, Multiset.mem_filter]
    exact ⟨ha_mem, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm_pos, by simp⟩⟩
  have ha_rc : a - 1 ∈ rootsComplement u C X := by
    rw [sub_one_mem_rootsComplement_iff_eval_acxP hu hg C X a]
    rcases ht₁_lcx.2.1 with ⟨r, hr⟩
    have ha_root : t₁.eval a = 0 := Polynomial.IsRoot.def.mp
      ((Polynomial.mem_roots (acxQ_ne_zero S₁)).mp ha_S₁)
    have h1 := congrArg (Polynomial.eval a) hr
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, ha_root, zero_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left fun h0 ↦
      ha_sub_not (Multiset.mem_filter.mp (roots_acxQ S₁ ▸
        (Polynomial.mem_roots (acxQ_ne_zero S₁)).mpr h0)).1
  let b : k := a + ((m - 1 : ℕ) : k)
  have hb_S₁ : b ∈ t₁.roots := by
    rw [roots_acxQ, Multiset.mem_filter]
    exact ⟨hmem_range (m - 1) (Nat.sub_lt hm_pos Nat.one_pos),
      Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (Nat.sub_lt hm_pos Nat.one_pos), rfl⟩⟩
  have hb_X : b ∈ X := by
    rcases ht₁_lcx.2.2 with ⟨r, hr⟩
    have hb_root : t₁.eval b = 0 := Polynomial.IsRoot.def.mp
      ((Polynomial.mem_roots (acxQ_ne_zero S₁)).mp hb_S₁)
    have h1 := congrArg (Polynomial.eval b) hr
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, hb_root, zero_mul] at h1
    have hcast : b + 1 = a + (m : k) := by
      dsimp only [b]; rw [← cast_sub_one_add_one (R := k) hm_pos]; abel
    rw [← roots_acxQ X]
    exact (Polynomial.mem_roots (acxQ_ne_zero X)).mpr ((mul_eq_zero.mp h1).resolve_left fun h0 ↦
      hm_not (hcast ▸ (Multiset.mem_filter.mp (roots_acxQ S₁ ▸
        (Polynomial.mem_roots (acxQ_ne_zero S₁)).mpr h0)).1))
  have hchain_dvd : gaplessChainPoly a m ∣ t := by
    have hsub : (gaplessChainPoly a m).roots ≤ t.roots := by
      rw [Multiset.le_iff_count]; intro x
      by_cases hx : x ∈ (gaplessChainPoly a m).roots
      · rw [Multiset.count_eq_one_of_mem (nodup_roots_gaplessChainPoly a m) hx]
        rcases (mem_roots_gaplessChainPoly_iff a m x).mp hx with ⟨j, hj, rfl⟩
        exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr (hmem_range j hj))
      · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
    rw [gaplessChainPoly_eq_acxQ, ← roots_gaplessChainPoly, ht_acxQ,
      ← tsub_add_cancel_of_le hsub, acxQ_add]
    exact dvd_mul_left _ _
  exact ⟨a, m, hm_pos, gaplessChainPoly_mem_lcx_of_ge_one u C X hm_pos ha_rc hb_X,
    hchain_dvd, ha_rc, hb_X⟩

variable (hX : X ≤ (u + Polynomial.C C).roots)

/-- `ACX hu hg C X hX` is simple iff `LCX u C X` contains only `0` and `1`. -/
theorem isSimpleModule_acx_iff_lcx_trivial :
    IsSimpleModule (SmithAlgebra k g) (ACX hu hg C X hX) ↔
      ∀ t : LCX u C X, (t : k[X]) = 0 ∨ (t : k[X]) = 1 := by
  constructor
  · intro hsimp t
    rcases hsimp.eq_bot_or_eq_top (acxSubmodule hu hg C X hX t) with hbot | htop
    · left; rw [← acxSubmodule_top hu hg C X hX] at hbot
      simpa only [LCX.coe_top] using congrArg Subtype.val (acxSubmodule_injective hu hg C X hX hbot)
    · right; rw [← acxSubmodule_bot hu hg C X hX] at htop
      simpa only [LCX.coe_bot] using congrArg Subtype.val (acxSubmodule_injective hu hg C X hX htop)
  · intro htriv
    have hnt : Nontrivial (Submodule (SmithAlgebra k g) (ACX hu hg C X hX)) :=
      ⟨⟨⊥, ⊤, fun h ↦ by
        have hmem : ACX.ofPoly hu hg C X hX 1 ∈ (⊥ : Submodule (SmithAlgebra k g)
            (ACX hu hg C X hX)) := h.symm ▸ Submodule.mem_top
        rw [Submodule.mem_bot] at hmem
        exact one_ne_zero (congrArg (ACX.toPoly hu hg C X hX) hmem)⟩⟩
    exact
      { exists_pair_ne := hnt.exists_pair_ne
        eq_bot_or_eq_top := fun M ↦ by
          set t : LCX u C X := OrderDual.ofDual ((lcxSubmoduleOrderIso hu hg C X hX).symm M)
          have hM : acxSubmodule hu hg C X hX t = M :=
            acxSubmodule_lcxSubmoduleOrderIso_symm hu hg C X hX M
          rcases htriv t with h0 | h1
          · left; have ht : t = ⊤ := Subtype.ext h0; rw [← hM, ht, acxSubmodule_top]
          · right; have ht : t = ⊥ := Subtype.ext h1; rw [← hM, ht, acxSubmodule_bot] }

/-- Simplicity criterion for `A_C(X)`: `ACX hu hg C X hX` is simple iff there are no
`α ∈ rootsComplement u C X` and `β ∈ X` with `intShiftLT α β` (i.e. `β - α ∈ ℤ_{≥ 1}`). -/
theorem isSimpleModule_acx_iff :
    IsSimpleModule (SmithAlgebra k g) (ACX hu hg C X hX) ↔
      ∀ α ∈ rootsComplement u C X, ∀ β ∈ X, ¬ intShiftLT α β := by
  rw [isSimpleModule_acx_iff_lcx_trivial hu hg C X hX]
  constructor
  · intro htriv α hα β hβ ⟨n, hn1, hn⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    let a : k := α + 1
    have ha : a - 1 ∈ rootsComplement u C X := by simpa only [a, add_sub_cancel_right] using hα
    have hba : β - a = (m : k) := by
      calc β - (α + 1) = (β - α) - 1 := by abel
        _ = (m : k) := by rw [hn]; push_cast; abel
    let s : LCX u C X := ⟨gaplessChainPoly a (m + 1), gaplessChainPoly_mem_lcx u C X ha hβ hba⟩
    rcases htriv s with h0 | h1
    · exact gaplessChainPoly_ne_zero a (m + 1) h0
    · exact gaplessChainPoly_ne_one a (Nat.succ_pos m) h1
  · intro hno t; by_contra hne; push Not at hne
    obtain ⟨a, m, hm, _, _, ha, hb⟩ :=
      exists_gaplessChainPoly_dvd_of_mem_lcx hu hg C X t.2 hne.1 hne.2
    exact hno (a - 1) ha (a + ((m - 1 : ℕ) : k)) hb
      ⟨m, hm, by rw [← cast_sub_one_add_one (R := k) hm]; abel⟩

end Simplicity

/-! ### 6. Minimal elements of $\mathcal{L}_C(X) \setminus \{1\}$ and decreasing-chain steps -/

section MinimalElements

private lemma finUniv_map_val (m : ℕ) :
    (Finset.univ : Finset (Fin m)).val.map (fun i : Fin m ↦ i.1) = Multiset.range m := by
  change Multiset.ofList (List.map Fin.val (List.finRange m)) = Multiset.ofList (List.range m)
  exact congrArg Multiset.ofList (List.ext_getElem (by simp) fun _ _ _ ↦ by simp)

/-- Minimal elements of `LCX u C X \ {1}` are precisely the atoms of `LCX u C X`. -/
theorem minimal_lcx_iff_isAtom {k : Type*} [Field k] (u : k[X]) (C : k) (X : Multiset k)
    (t : LCX u C X) :
    Minimal (fun s : LCX u C X ↦ (s : k[X]) ≠ 1) t ↔ IsAtom t := by
  rw [minimal_iff, isAtom_iff_le_of_ge, LCX.ne_bot_iff_coe_ne_one]
  refine and_congr_right fun _ ↦ ⟨fun h s hs hst ↦ ?_, fun h s hs hst ↦ ?_⟩
  · exact (h ((LCX.ne_bot_iff_coe_ne_one s).mp hs) hst).le
  · exact le_antisymm (h s ((LCX.ne_bot_iff_coe_ne_one s).mpr hs) hst) hst

/-- Multiset root-update equation for `lcxQuotQ X (gaplessChainPoly a m)` without requiring
`DecidableEq k`: `(lcxQuotQ X t).roots + {a + (m - 1)} = X + {a - 1}`. -/
theorem roots_lcxQuotQ_gaplessChainPoly_add {k : Type*} [Field k] (X : Multiset k) {a : k} {m : ℕ}
    (hm : 1 ≤ m) (hb : a + ((m - 1 : ℕ) : k) ∈ X) :
    (lcxQuotQ X (gaplessChainPoly a m)).roots + {a + ((m - 1 : ℕ) : k)} = X + {a - 1} := by
  classical
  let b : k := a + ((m - 1 : ℕ) : k)
  let X' : Multiset k := X.erase b
  have hXeq : X = {b} + X' := by
    simpa only [Multiset.singleton_add] using (Multiset.cons_erase hb).symm
  have hacxQ : acxQ X = (Polynomial.X - Polynomial.C b) * acxQ X' := by
    rw [hXeq, acxQ_add, acxQ_def]; simp
  have hquot : lcxQuotQ X (gaplessChainPoly a m) =
      (Polynomial.X - Polynomial.C (a - 1)) * acxQ X' := by
    rw [lcxQuotQ_def, hacxQ]
    have heq : (gaplessChainPoly a m).comp (Polynomial.X + 1) *
        ((Polynomial.X - Polynomial.C b) * acxQ X') =
        gaplessChainPoly a m * ((Polynomial.X - Polynomial.C (a - 1)) * acxQ X') := by
      calc (gaplessChainPoly a m).comp (Polynomial.X + 1) *
            ((Polynomial.X - Polynomial.C b) * acxQ X')
          = ((Polynomial.X - Polynomial.C b) *
              (gaplessChainPoly a m).comp (Polynomial.X + 1)) * acxQ X' := by ring
        _ = gaplessChainPoly a m * ((Polynomial.X - Polynomial.C (a - 1)) * acxQ X') := by
              rw [X_sub_C_mul_gaplessChainPoly_comp_add_one a hm]; ring
    rw [heq]; exact Polynomial.mul_divByMonic_cancel_left _ (gaplessChainPoly_monic a m)
  have hne : (Polynomial.X - Polynomial.C (a - 1)) * acxQ X' ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (acxQ_ne_zero X')
  rw [hquot, Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, roots_acxQ, hXeq]; abel

/-- Explicit `Multiset.erase` root-update formula for `lcxQuotQ X (gaplessChainPoly a m)`:
`(lcxQuotQ X t).roots = X.erase (a + (m - 1)) + {a - 1}`. -/
theorem roots_lcxQuotQ_gaplessChainPoly {k : Type*} [Field k] (X : Multiset k)
    {a : k} {m : ℕ} (hm : 1 ≤ m) (hb : a + ((m - 1 : ℕ) : k) ∈ X) :
    (lcxQuotQ X (gaplessChainPoly a m)).roots =
      @Multiset.erase _ (Classical.decEq k) X (a + ((m - 1 : ℕ) : k)) + {a - 1} := by
  classical
  have hX : X.erase (a + ((m - 1 : ℕ) : k)) + {a + ((m - 1 : ℕ) : k)} = X := by
    rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hb]
  refine add_right_cancel (b := {a + ((m - 1 : ℕ) : k)}) ?_
  calc (lcxQuotQ X (gaplessChainPoly a m)).roots + {a + ((m - 1 : ℕ) : k)}
      = X + {a - 1} := roots_lcxQuotQ_gaplessChainPoly_add X hm hb
    _ = X.erase (a + ((m - 1 : ℕ) : k)) + {a - 1} + {a + ((m - 1 : ℕ) : k)} := by
          conv_lhs => rw [← hX]
          abel

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
  (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
  (hX : X ≤ (u + Polynomial.C C).roots)

/-- Minimal elements of `LCX u C X \ {1}` correspond to maximal proper submodules (`IsCoatom`)
of `ACX hu hg C X hX`. -/
theorem minimal_lcx_iff_isCoatom_acxSubmodule (t : LCX u C X) :
    Minimal (fun s : LCX u C X ↦ (s : k[X]) ≠ 1) t ↔
      IsCoatom (acxSubmodule hu hg C X hX t) := by
  rw [minimal_lcx_iff_isAtom, ← isCoatom_dual_iff_isAtom,
    ← OrderIso.isCoatom_iff (lcxSubmoduleOrderIso hu hg C X hX)]
  rfl

/-- The quotient `A_C(X) / t k[h]` is simple iff `t` is minimal in `LCX u C X \ {1}`. -/
theorem isSimpleModule_quotient_acxSubmodule_iff (t : LCX u C X) :
    IsSimpleModule (SmithAlgebra k g) (ACX hu hg C X hX ⧸ acxSubmodule hu hg C X hX t) ↔
      Minimal (fun s : LCX u C X ↦ (s : k[X]) ≠ 1) t := by
  rw [isSimpleModule_iff_isCoatom, minimal_lcx_iff_isCoatom_acxSubmodule]

/-- Classification of minimal elements of $\mathcal{L}_C(X) \setminus \{1\}$ in terms of
`gaplessChainPoly`: either `t = 0` with `A_C(X)` simple, or `t = gaplessChainPoly a m` (`1 ≤ m`)
is a minimal gapless `(p, q)`-chain polynomial. -/
theorem minimal_lcx_iff (t : LCX u C X) :
    Minimal (fun s : LCX u C X ↦ (s : k[X]) ≠ 1) t ↔
      ((t : k[X]) = 0 ∧ IsSimpleModule (SmithAlgebra k g) (ACX hu hg C X hX)) ∨
        (∃ (a : k) (m : ℕ), 1 ≤ m ∧ (t : k[X]) = gaplessChainPoly a m ∧
          a - 1 ∈ rootsComplement u C X ∧
          a + ((m - 1 : ℕ) : k) ∈ X ∧
          (∀ i : ℕ, i < m - 1 → a + (i : k) ∉ X) ∧
          (∀ i : ℕ, 1 ≤ i → i < m → a + (i : k) - 1 ∉ rootsComplement u C X)) := by
  constructor
  · intro hmin
    by_cases ht0 : (t : k[X]) = 0
    · left
      refine ⟨ht0, (isSimpleModule_acx_iff_lcx_trivial hu hg C X hX).mpr fun s ↦ ?_⟩
      by_cases hs1 : (s : k[X]) = 1
      · exact Or.inr hs1
      · left; have hts : t ≤ s := hmin.2 hs1 (by rw [LCX.le_iff_dvd, ht0]; exact dvd_zero _)
        rw [LCX.le_iff_dvd, ht0, zero_dvd_iff] at hts; exact hts
    · right
      obtain ⟨a, m, hm, hmem, hdvd, ha, hb⟩ :=
        exists_gaplessChainPoly_dvd_of_mem_lcx hu hg C X t.2 ht0 hmin.1
      let s : LCX u C X := ⟨gaplessChainPoly a m, hmem⟩
      have hts : t ≤ s := hmin.2 (gaplessChainPoly_ne_one a hm) hdvd
      have ht_eq : (t : k[X]) = gaplessChainPoly a m := congrArg Subtype.val (le_antisymm hts hdvd)
      refine ⟨a, m, hm, ht_eq, ha, hb, fun i hi hiX ↦ ?_, fun i hi1 him hiY ↦ ?_⟩
      · let s' : LCX u C X :=
          ⟨gaplessChainPoly a (i + 1), gaplessChainPoly_mem_lcx u C X ha hiX (by abel)⟩
        have hs'dvd : s' ≤ t := by
          rw [LCX.le_iff_dvd, ht_eq]
          simpa only [Nat.cast_zero, add_zero] using
            gaplessChainPoly_dvd_gaplessChainPoly a (j := 0) (n := i + 1) (m := m) (by omega)
        have hdeg := Polynomial.natDegree_le_of_dvd
          (hmin.2 (gaplessChainPoly_ne_one a (Nat.succ_pos i)) hs'dvd)
          (gaplessChainPoly_ne_zero a (i + 1))
        simp only [ht_eq, s', natDegree_gaplessChainPoly] at hdeg; omega
      · let s'' : LCX u C X :=
          ⟨gaplessChainPoly (a + (i : k)) (m - i),
            gaplessChainPoly_mem_lcx_of_ge_one u C X (by omega) hiY <| by
              have hcast : ((i : k) + ((m - i - 1 : ℕ) : k)) = ((m - 1 : ℕ) : k) := by
                have : i + (m - i - 1) = m - 1 := by omega
                exact_mod_cast this
              rwa [add_assoc, hcast]⟩
        have hs''dvd : s'' ≤ t := by
          rw [LCX.le_iff_dvd, ht_eq]
          exact gaplessChainPoly_dvd_gaplessChainPoly a (j := i) (n := m - i) (m := m) (by omega)
        have hdeg := Polynomial.natDegree_le_of_dvd
          (hmin.2 (gaplessChainPoly_ne_one _ (by omega)) hs''dvd) (gaplessChainPoly_ne_zero _ _)
        simp only [ht_eq, s'', natDegree_gaplessChainPoly] at hdeg; omega
  · rintro (⟨ht0, hsimp⟩ | ⟨a, m, hm, ht_eq, _, _, hnoX, hnoY⟩)
    · refine ⟨by change (t : k[X]) ≠ 1; rw [ht0]; exact zero_ne_one, fun s hs1 _ ↦ ?_⟩
      rcases (isSimpleModule_acx_iff_lcx_trivial hu hg C X hX).mp hsimp s with h0 | h1
      · rw [LCX.le_iff_dvd, ht0, h0]
      · exact absurd h1 hs1
    · refine ⟨by change (t : k[X]) ≠ 1; rw [ht_eq]; exact gaplessChainPoly_ne_one a hm,
        fun s hs1 hst ↦ ?_⟩
      have hs0 : (s : k[X]) ≠ 0 := fun h0 ↦ by
        rw [LCX.le_iff_dvd, h0, zero_dvd_iff, ht_eq] at hst; exact gaplessChainPoly_ne_zero a m hst
      obtain ⟨a', m', hm', _, hdvd', ha', hb'⟩ :=
        exists_gaplessChainPoly_dvd_of_mem_lcx hu hg C X s.2 hs0 hs1
      have hroots_sub : (gaplessChainPoly a' m').roots ≤ (gaplessChainPoly a m).roots :=
        Polynomial.roots.le_of_dvd (gaplessChainPoly_ne_zero a m) (ht_eq ▸ dvd_trans hdvd' hst)
      rcases (mem_roots_gaplessChainPoly_iff a m a').mp (Multiset.mem_of_le hroots_sub
        ((mem_roots_gaplessChainPoly_iff a' m' a').mpr ⟨0, hm', by simp⟩)) with ⟨i, him, ha'_eq⟩
      have hi0 : i = 0 := by by_contra hi; exact hnoY i (by omega) him (ha'_eq ▸ ha')
      have ha'_eq_a : a' = a := by simp [ha'_eq, hi0]
      rcases (mem_roots_gaplessChainPoly_iff a m _).mp (Multiset.mem_of_le hroots_sub
        ((mem_roots_gaplessChainPoly_iff a' m' _).mpr ⟨m' - 1, by omega, rfl⟩)) with
        ⟨j, hjm, hb'_eq⟩
      have hj_eq : j = m - 1 := by by_contra hj; exact hnoX j (by omega) (hb'_eq ▸ hb')
      have hm'_eq : m' = m := by
        rw [ha'_eq_a, hj_eq] at hb'_eq
        have : m' - 1 = m - 1 := Nat.cast_injective (add_left_cancel hb'_eq); omega
      rw [LCX.le_iff_dvd, ht_eq, ← ha'_eq_a, ← hm'_eq]; exact hdvd'

/-- Root-chain characterization of minimal elements of $\mathcal{L}_C(X) \setminus \{1\}$:
condition (b) states that `t.roots` is a separable finite gapless `(p, q)`-chain satisfying the
no-interior-endpoint conditions `(i)` and `(ii)`. -/
theorem minimal_lcx_iff_roots_chain (t : LCX u C X) :
    Minimal (fun s : LCX u C X ↦ (s : k[X]) ≠ 1) t ↔
      ((t : k[X]) = 0 ∧ IsSimpleModule (SmithAlgebra k g) (ACX hu hg C X hX)) ∨
        ((t : k[X]) ≠ 0 ∧ (t : k[X]).roots.Nodup ∧
          ∃ (m : ℕ) (hm : 1 ≤ m) (α : Fin m → k),
            IsPQChain u C X hm α ∧ IsGaplessChain α ∧
            (∀ i j : Fin m, i < j → intShiftLT (α i) (α j)) ∧
            (t : k[X]).roots = Finset.univ.val.map α ∧
            (t : k[X]).natDegree = m ∧
            (∀ i : Fin m, i.1 < m - 1 → α i ∉ X) ∧
            (∀ i : Fin m, 1 ≤ i.1 → α i - 1 ∉ rootsComplement u C X)) := by
  rw [minimal_lcx_iff hu hg C X hX t]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨a, m, hm, ht_eq, ha, hb, hnoX, hnoY⟩
    have hdiff : ∀ {i j : Fin m}, i ≤ j → (a + (j.1 : k)) - (a + (i.1 : k)) = ((j.1 - i.1 : ℕ) : k)
        := fun {i j} hij ↦ by
      have hcast : ((j.1 - i.1 : ℕ) : k) + (i.1 : k) = (j.1 : k) := by
        have : j.1 - i.1 + i.1 = j.1 := Nat.sub_add_cancel hij; exact_mod_cast this
      rw [← hcast]; abel
    refine ⟨ht_eq ▸ gaplessChainPoly_ne_zero a m, ht_eq ▸ nodup_roots_gaplessChainPoly a m, m, hm,
      fun i ↦ a + (i.1 : k), ⟨fun _ _ hij ↦ ⟨_, hdiff hij⟩, by simpa using ha, hb⟩,
      fun _ _ ↦ Or.inr (by push_cast; abel),
      fun _ _ hij ↦ ⟨_, Nat.sub_pos_of_lt hij, hdiff (le_of_lt hij)⟩,
      by rw [ht_eq, roots_gaplessChainPoly, ← finUniv_map_val m, Multiset.map_map]; rfl,
      by rw [ht_eq, natDegree_gaplessChainPoly], fun i hi ↦ hnoX i.1 hi,
      fun i hi ↦ hnoY i.1 hi i.2⟩
  · rintro ⟨ht0, _, m, hm, α, hPQ, hgap, hlt, hroots, _, hnoX, hnoY⟩
    let a : k := α ⟨0, hm⟩
    have hα_eq : ∀ (i : ℕ) (hi : i < m), α ⟨i, hi⟩ = a + (i : k) := by
      intro i; induction i with
      | zero => intro hi; simp [a]
      | succ i ih =>
        intro hi
        have hne : α ⟨i + 1, hi⟩ - α ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ 0 := fun h0 ↦
          ((intShiftLT_iff_le_and_ne _ _).mp
            (hlt ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ (Nat.lt_succ_self i))).2
            (sub_eq_zero.mp h0).symm
        rw [eq_add_of_sub_eq' ((hgap i hi).resolve_left hne), ih (Nat.lt_of_succ_lt hi)]
        push_cast; abel
    have hroots_eq : (t : k[X]).roots = (gaplessChainPoly a m).roots := by
      rw [hroots, roots_gaplessChainPoly, ← finUniv_map_val m, Multiset.map_map]
      exact Multiset.map_congr rfl fun i _ ↦ hα_eq i.1 i.2
    have ht_eq : (t : k[X]) = gaplessChainPoly a m := by
      have hsp := (IsAlgClosed.splits (t : k[X])).eq_prod_roots
      rwa [(t.2.monic_of_ne_zero ht0).leadingCoeff, map_one, one_mul, ← acxQ_def, hroots_eq,
        roots_gaplessChainPoly, ← gaplessChainPoly_eq_acxQ] at hsp
    refine ⟨a, m, hm, ht_eq, hPQ.2.1, ?_, fun i hi ↦ ?_, fun i hi1 him ↦ ?_⟩
    · simpa only [hα_eq (m - 1) (Nat.sub_lt hm Nat.one_pos)] using hPQ.2.2
    · simpa only [hα_eq i (by omega)] using hnoX ⟨i, by omega⟩ hi
    · simpa only [hα_eq i him] using hnoY ⟨i, him⟩ hi1

/-- If `t` is minimal in `LCX u C X \ {1}`, then the quotient module
`ACX hu hg C X hX ⧸ acxSubmodule hu hg C X hX t` is simple. -/
theorem isSimpleModule_quotient_of_minimal_lcx {t : LCX u C X}
    (ht : Minimal (fun s : LCX u C X ↦ (s : k[X]) ≠ 1) t) :
    IsSimpleModule (SmithAlgebra k g) (ACX hu hg C X hX ⧸ acxSubmodule hu hg C X hX t) :=
  (isSimpleModule_quotient_acxSubmodule_iff hu hg C X hX t).mpr ht

/-- Decreasing-chain step for a nonzero minimal element `t ∈ LCX u C X \ {1}`:
`t = gaplessChainPoly a m` (`1 ≤ m`) with `a - 1 ∈ rootsComplement u C X`,
`b = a + (m - 1) ∈ X`, `a - 1` maximal (minimum distance `m`) among all elements of
`rootsComplement u C X` strictly below `b`, simple quotient `A_C(X) / t k[h]`, and root update
`(lcxQuotQ X t).roots + {b} = X + {a - 1}`. -/
theorem minimal_lcx_gaplessChainPoly_step {t : LCX u C X}
    (hmin : Minimal (fun s : LCX u C X ↦ (s : k[X]) ≠ 1) t) (ht0 : (t : k[X]) ≠ 0) :
    ∃ (a : k) (m : ℕ), 1 ≤ m ∧
      (t : k[X]) = gaplessChainPoly a m ∧
      a - 1 ∈ rootsComplement u C X ∧
      a + ((m - 1 : ℕ) : k) ∈ X ∧
      intShiftLT (a - 1) (a + ((m - 1 : ℕ) : k)) ∧
      (∀ α ∈ rootsComplement u C X,
        intShiftLT α (a + ((m - 1 : ℕ) : k)) → intShiftLE α (a - 1)) ∧
      IsSimpleModule (SmithAlgebra k g)
        (ACX hu hg C X hX ⧸ acxSubmodule hu hg C X hX t) ∧
      (lcxQuotQ X t).roots + {a + ((m - 1 : ℕ) : k)} = X + {a - 1} := by
  rcases (minimal_lcx_iff hu hg C X hX t).mp hmin with ⟨h0, _⟩ |
      ⟨a, m, hm, ht_eq, ha, hb, _, hnoY⟩
  · exact absurd h0 ht0
  · refine ⟨a, m, hm, ht_eq, ha, hb,
      ⟨m, hm, by rw [← cast_sub_one_add_one (R := k) hm]; abel⟩, ?_,
      isSimpleModule_quotient_of_minimal_lcx hu hg C X hX hmin,
      ht_eq ▸ roots_lcxQuotQ_gaplessChainPoly_add X hm hb⟩
    intro α hα ⟨d, hd1, hd⟩
    have hm_cast := cast_sub_one_add_one (R := k) hm
    by_cases hdm : d < m
    · exfalso
      have h1 : ((m - d : ℕ) : k) + (d : k) = (m : k) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hdm)]
      have hcast : a + ((m - d : ℕ) : k) - 1 = α := by
        rw [← hd] at h1
        exact eq_of_sub_eq_zero (by rw [← hm_cast] at h1; linear_combination h1)
      exact hnoY (m - d) (by omega) (by omega) (hcast.symm ▸ hα)
    · refine ⟨d - m, ?_⟩
      have h1 : ((d - m : ℕ) : k) + (m : k) = (d : k) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
      rw [← hd] at h1
      exact eq_of_sub_eq_zero (by rw [← hm_cast] at h1; linear_combination -h1)

end MinimalElements


end Papers.arxiv_2308_07881
