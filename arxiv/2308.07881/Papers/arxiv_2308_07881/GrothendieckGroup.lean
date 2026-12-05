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

public import PaperLib.Algebra.Algebra.SmithAlgebra.SimpleModules
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Papers.arxiv_2308_07881.CompositionSeries
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Verma Quotients, Grothendieck Group Formula, and Exact Length of $A_C(X)$

Formalization of the second half of Section 3.4 of Futorny--Lopes--Mendon\c{c}a
(`arXiv:2308.07881`): Smith's classification of finite-dimensional simple $\mathcal{S}_u$-modules
$L(\lambda)$, the minimal-chain quotient isomorphism $A_C(X) / t k[h] \simeq L(\beta)$ and its
converse realization of every finite-dimensional $L(\lambda)$, the multiplicity function
$\varphi_X(\beta)$, the Grothendieck group decomposition
$[A_C(X)] = [A_C(X^\star)] + \sum_{\beta \in \underline{\mathrm{Roots}_{u+C}}} \varphi_X(\beta)
[L(\beta)]$ in $K_0(\mathcal{S}_u)$, the exact length formula
$1 + \sum_{\beta} \varphi_X(\beta)$, and a joint complex $\mathfrak{sl}_2$ intended-domain witness.

## Main declarations

* `smith_simpleQuotient_classification`: Theorem `\label{T:Smith:class}` summarizing the unique
  simple Verma quotient $L(\lambda)$ and classification of finite-dimensional simple
  $\mathcal{S}_u$-modules.
* `quotient_acxSubmodule_highestWeight`, `quotientAcxSubmoduleEquivSimpleQuotient`,
  `quotient_acxSubmodule_actions`, `finrank_quotient_acxSubmodule`,
  `exists_quotient_acxSubmodule_equiv_simpleQuotient`: Lemma `\label{lem:quotient-comp-chain}`
  identifying $A_C(X)/t k[h] \simeq L(\beta)$ and computing its dimension and weight action.
* `simpleQuotient_as_acx_quotient`: converse Remark realizing every finite-dimensional simple
  module $L(\lambda)$ as $A_{-u(\lambda)}(\{\lambda\}) / t_\lambda k[h]$ with maximal submodule
  $t_\lambda k[h] \simeq A_{-u(\lambda)}(\{\lambda - j\})$.
* `phiCount`, `phiCount_def`, `phiCount_eq_zero_of_ell_eq_zero`, `phiCount_starStep_self`,
  `phiCount_starStep_of_ne`: multiplicity function $\varphi_Z$ and equation
  `\label{eq:phi_x-phi_xstarbeta}`.
* `ACX.instModuleFiniteSmithAlgebra`, `abelianK0_of_submodule_quotient`, `rootSupport`,
  `rootSupport_def`, `mem_rootSupport_iff`, `acx_abelianK0_eq`, `acx_abelianK0_eq_socle`:
  Grothendieck group theorem in `TauCeti.AbelianK0 (FGModuleCat (SmithAlgebra k g))`.
* `length_acx_eq`, `length_torusTwistMod_acx_eq`: exact length corollary for $A_C(X)$ and
  $\mathsf{F}_\mu A_C(X)$.
* `sl2_compositionSeries_witness`: concrete complex $\mathfrak{sl}_2$ intended-domain witness
  ($u(h) = -\frac{1}{2} h(h+1)$, $C = 1$, $X = \{1\}$, length $2$, socle $A_1(\{-2\})$,
  3-dimensional quotient $L(1)$).

## Source correspondence

In `main.tex` (`arXiv:2308.07881`):
* `\label{T:Smith:class}` (lines 647--653): `smith_simpleQuotient_classification`.
* `\label{lem:quotient-comp-chain}` (lines 658--674): `quotient_acxSubmodule_highestWeight`,
  `quotientAcxSubmoduleEquivSimpleQuotient`, `quotient_acxSubmodule_actions`,
  `finrank_quotient_acxSubmodule`, `exists_quotient_acxSubmodule_equiv_simpleQuotient`.
* Converse Remark (lines 677--679): `simpleQuotient_as_acx_quotient`.
* Lines 682--686, `\label{eq:phi_x-phi_xstarbeta}`: `phiCount`, `phiCount_eq_zero_of_ell_eq_zero`,
  `phiCount_starStep_self`, `phiCount_starStep_of_ne`.
* Grothendieck group Theorem (lines 690--729): `acx_abelianK0_eq`, `acx_abelianK0_eq_socle`.
* Exact length Corollary (lines 732--734): `length_acx_eq`, `length_torusTwistMod_acx_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_07881

open Polynomial CategoryTheory CategoryTheory.Limits Algebra
open PaperLib.Algebra PaperLib.Algebra.SmithAlgebra

universe u

/-! ### 1. Smith's classification of finite-dimensional simple modules -/

section SmithClassification

/-- Smith's classification theorem: over an algebraically closed field of
characteristic zero, every Verma module `VermaModule k g lam` has a unique maximal proper submodule
(giving the unique simple quotient `SimpleQuotient k g lam`), and every finite-dimensional simple
`SmithAlgebra k g`-module `M` is isomorphic to `V(λ) / x^j V(λ) = L(λ)` for a unique `λ : k`, where
`j = Module.finrank k M ≥ 1` is the minimal positive integer with `u(λ) - u(λ - j) = 0`. -/
theorem smith_simpleQuotient_classification {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {g u : k[X]} (hu : delta k u = g) :
    (∀ lam : k, (∃! N : Submodule (SmithAlgebra k g) (VermaModule k g lam), IsCoatom N) ∧
      IsSimpleModule (SmithAlgebra k g) (SimpleQuotient k g lam)) ∧
    ∀ {M : Type u} [AddCommGroup M] [Module k M] [Module (SmithAlgebra k g) M]
      [IsScalarTower k (SmithAlgebra k g) M] [IsSimpleModule (SmithAlgebra k g) M]
      [Module.Finite k M],
      ∃! lam : k,
        Nonempty (M ≃ₗ[SmithAlgebra k g] SimpleQuotient k g lam) ∧
          VermaModule.maxSubmodule k g lam = xShiftSubmodule k g lam (Module.finrank k M) ∧
          Nonempty (M ≃ₗ[SmithAlgebra k g]
            (VermaModule k g lam ⧸ xShiftSubmodule k g lam (Module.finrank k M))) ∧
          Module.finrank k M ∈ vermaRootSet u lam ∧
          (∀ n ∈ vermaRootSet u lam, Module.finrank k M ≤ n) ∧
          1 ≤ Module.finrank k M :=
  ⟨fun lam ↦ ⟨VermaModule.existsUnique_isCoatom_vermaModule (k := k) (g := g) (lam := lam),
      isSimpleModule_simpleQuotient⟩,
    fun {_ _ _ _ _ _ _} ↦ existsUnique_simpleQuotient_iso_xShift_of_finite hu⟩

end SmithClassification

/-! ### 2. Minimal-chain quotients $A_C(X) / t k[h] \simeq L(\beta)$ and converse remark -/

section MinimalChainQuotients

private lemma gaplessChainPoly_comp_X_sub_one_mul {R : Type*} [CommRing R] (a : R) {m : ℕ}
    (hm : 1 ≤ m) :
    (Polynomial.X - Polynomial.C a) * (gaplessChainPoly a (m - 1)).comp (Polynomial.X - 1) =
      gaplessChainPoly a m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  rw [Nat.succ_sub_one, gaplessChainPoly_def, gaplessChainPoly_def, Polynomial.comp_eq_aeval,
    map_prod, Finset.prod_range_succ', mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [map_sub, map_add, map_natCast, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.algebraMap_eq]
    push_cast; ring
  · simp

private lemma cast_sub_one_add_one' {R : Type*} [Ring R] {n : ℕ} (hn : 1 ≤ n) :
    ((n - 1 : ℕ) : R) + 1 = (n : R) := by
  rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]

private lemma smul_base_quot {k : Type*} [Field k] {g : k[X]} {M : Type*} [AddCommGroup M]
    [Module k M] [Module (SmithAlgebra k g) M] [IsScalarTower k (SmithAlgebra k g) M]
    (S : Submodule (SmithAlgebra k g) M) (c : k) (v : M) :
    algebraMap k (SmithAlgebra k g) c • Submodule.Quotient.mk (p := S) v =
      Submodule.Quotient.mk (p := S) (c • v) := by
  rw [← Submodule.Quotient.mk_smul, algebraMap_smul]

section QuotientVerma

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
  (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
  (hX : X ≤ (u + Polynomial.C C).roots)

/-- For a minimal nonzero `t ∈ LCX u C X \ {1}` with `t = gaplessChainPoly a m` (`1 ≤ m`) and
maximal chain element `β = a + (m - 1)`, the class `w` of `gaplessChainPoly a (m - 1)` in
`ACX / acxSubmodule t` is a nonzero highest-weight vector of weight `β` annihilated by `y`. -/
theorem quotient_acxSubmodule_highestWeight {t : LCX u C X}
    (hmin : Minimal (fun s : LCX u C X ↦ (s : k[X]) ≠ 1) t) {a : k} {m : ℕ} (hm : 1 ≤ m)
    (ht : (t : k[X]) = gaplessChainPoly a m) :
    let S := acxSubmodule hu hg C X hX t
    let β : k := a + ((m - 1 : ℕ) : k)
    let w : ACX hu hg C X hX ⧸ S :=
      Submodule.Quotient.mk (ACX.ofPoly hu hg C X hX (gaplessChainPoly a (m - 1)))
    w ≠ 0 ∧ h k g • w = algebraMap k (SmithAlgebra k g) β • w ∧ y k g • w = 0 := by
  have ht0 : (t : k[X]) ≠ 0 := ht ▸ gaplessChainPoly_ne_zero a m
  obtain ⟨a', m', hm', ht', ha', _⟩ :=
    minimal_lcx_gaplessChainPoly_step hu hg C X hX hmin ht0
  obtain ⟨rfl, rfl⟩ := (gaplessChainPoly_eq_iff hm' hm).mp (ht'.symm.trans ht)
  dsimp only
  set S := acxSubmodule hu hg C X hX t
  set β : k := a' + ((m' - 1 : ℕ) : k)
  set wPoly : k[X] := gaplessChainPoly a' (m' - 1)
  have ht_fac : (t : k[X]) = wPoly * (Polynomial.X - Polynomial.C β) := by
    rw [ht']; conv_lhs => rw [← Nat.sub_add_cancel hm']
    exact gaplessChainPoly_succ a' (m' - 1)
  refine ⟨?_, ?_, ?_⟩
  · intro hw0
    rw [Submodule.Quotient.mk_eq_zero, ofPoly_mem_acxSubmodule_iff, ht'] at hw0
    have hdeg := Polynomial.natDegree_le_of_dvd hw0 (gaplessChainPoly_ne_zero a' (m' - 1))
    rw [natDegree_gaplessChainPoly, natDegree_gaplessChainPoly] at hdeg
    omega
  · rw [← sub_eq_zero, smul_base_quot, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero]
    have hsub : h k g • ACX.ofPoly hu hg C X hX wPoly - β • ACX.ofPoly hu hg C X hX wPoly =
        ACX.ofPoly hu hg C X hX (t : k[X]) := by
      rw [← cartanHom_X (R := k) (g := g), ACX.cartanHom_smul_ofPoly,
        ← map_smul (ACX.ofPoly hu hg C X hX), ← map_sub (ACX.ofPoly hu hg C X hX),
        Polynomial.smul_eq_C_mul]
      congr 1; rw [ht_fac]; ring
    rw [hsub, ofPoly_mem_acxSubmodule_iff]
  · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ACX.y_smul_ofPoly,
      ofPoly_mem_acxSubmodule_iff, ht']
    have hdvdP : Polynomial.X - Polynomial.C a' ∣ acxP u C X :=
      X_sub_C_dvd_acxP_of_mem_rootsComplement u C X ha'
    rw [← gaplessChainPoly_comp_X_sub_one_mul a' hm']
    rw [mul_comm (wPoly.comp (Polynomial.X - 1))]
    exact mul_dvd_mul hdvdP dvd_rfl

/-- Explicit `SmithAlgebra k g`-linear equivalence
`ACX hu hg C X hX ⧸ acxSubmodule hu hg C X hX t ≃ₗ[SmithAlgebra k g] SimpleQuotient k g β`
for a minimal nonzero `t = gaplessChainPoly a m ∈ LCX u C X \ {1}` with `β = a + (m - 1)`. -/
def quotientAcxSubmoduleEquivSimpleQuotient {t : LCX u C X}
    (hmin : Minimal (fun s : LCX u C X ↦ (s : k[X]) ≠ 1) t) {a : k} {m : ℕ} (hm : 1 ≤ m)
    (ht : (t : k[X]) = gaplessChainPoly a m) :
    (ACX hu hg C X hX ⧸ acxSubmodule hu hg C X hX t) ≃ₗ[SmithAlgebra k g]
      SimpleQuotient k g (a + ((m - 1 : ℕ) : k)) := by
  let S := acxSubmodule hu hg C X hX t
  let β : k := a + ((m - 1 : ℕ) : k)
  let w : ACX hu hg C X hX ⧸ S :=
    Submodule.Quotient.mk (ACX.ofPoly hu hg C X hX (gaplessChainPoly a (m - 1)))
  have hw := quotient_acxSubmodule_highestWeight hu hg C X hX hmin hm ht
  have hsimp : IsSimpleModule (SmithAlgebra k g) (ACX hu hg C X hX ⧸ S) :=
    isSimpleModule_quotient_of_minimal_lcx hu hg C X hX hmin
  let ψ : VermaModule k g β →ₗ[SmithAlgebra k g] (ACX hu hg C X hX ⧸ S) :=
    VermaModule.lift β w hw.2.1 hw.2.2
  have hsurj : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top]
    rcases ((isSimpleModule_iff (SmithAlgebra k g) (ACX hu hg C X hX ⧸ S)).mp hsimp).2
      (LinearMap.range ψ) with hbot | htop
    · exfalso
      have hmem : w ∈ LinearMap.range ψ :=
        ⟨VermaModule.highestWeightVector k g β,
          VermaModule.lift_highestWeightVector β w hw.2.1 hw.2.2⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hw.1 hmem
    · exact htop
  let isoKer : (VermaModule k g β ⧸ LinearMap.ker ψ) ≃ₗ[SmithAlgebra k g]
      (ACX hu hg C X hX ⧸ S) := ψ.quotKerEquivOfSurjective hsurj
  have hsimpKer : IsSimpleModule (SmithAlgebra k g) (VermaModule k g β ⧸ LinearMap.ker ψ) :=
    isoKer.isSimpleModule_iff.mpr hsimp
  have hker : LinearMap.ker ψ = VermaModule.maxSubmodule k g β :=
    (isSimpleModule_quotient_iff_eq_maxSubmodule (LinearMap.ker ψ)).mp hsimpKer
  exact isoKer.symm.trans (Submodule.quotEquivOfEq (LinearMap.ker ψ)
    (VermaModule.maxSubmodule k g β) hker)

/-- Weight-vector action identities (`main.tex` line 666) on the cyclic highest-weight vector
`w = [gaplessChainPoly a (m - 1)] ∈ ACX / acxSubmodule t`. -/
theorem quotient_acxSubmodule_actions {t : LCX u C X}
    (hmin : Minimal (fun s : LCX u C X ↦ (s : k[X]) ≠ 1) t) {a : k} {m : ℕ} (hm : 1 ≤ m)
    (ht : (t : k[X]) = gaplessChainPoly a m) :
    let S := acxSubmodule hu hg C X hX t
    let β : k := a + ((m - 1 : ℕ) : k)
    let w : ACX hu hg C X hX ⧸ S :=
      Submodule.Quotient.mk (ACX.ofPoly hu hg C X hX (gaplessChainPoly a (m - 1)))
    w ≠ 0 ∧ y k g • w = 0 ∧
      (∀ r : ℕ, h k g • (x k g ^ r • w) = (β - (r : k)) • (x k g ^ r • w)) ∧
      (∀ r : ℕ, y k g • (x k g ^ (r + 1) • w) =
        (u.eval (β - ((r + 1 : ℕ) : k)) - u.eval β) • (x k g ^ r • w)) := by
  have hw := quotient_acxSubmodule_highestWeight hu hg C X hX hmin hm ht
  dsimp only
  set S := acxSubmodule hu hg C X hX t
  set β : k := a + ((m - 1 : ℕ) : k)
  set w : ACX hu hg C X hX ⧸ S :=
    Submodule.Quotient.mk (ACX.ofPoly hu hg C X hX (gaplessChainPoly a (m - 1)))
  let ψ : VermaModule k g β →ₗ[SmithAlgebra k g] (ACX hu hg C X hX ⧸ S) :=
    VermaModule.lift β w hw.2.1 hw.2.2
  have hψv : ψ (VermaModule.highestWeightVector k g β) = w :=
    VermaModule.lift_highestWeightVector β w hw.2.1 hw.2.2
  have hψ_base : ∀ (c : k) (v : VermaModule k g β), ψ (c • v) = c • ψ v := fun c v ↦ by
    rw [← algebraMap_smul (SmithAlgebra k g), map_smul, algebraMap_smul]
  refine ⟨hw.1, hw.2.2, fun r ↦ ?_, fun r ↦ ?_⟩
  · have := congrArg ψ (VermaModule.h_smul_x_pow_highestWeightVector (R := k) (g := g) β r)
    simpa only [map_smul, hψ_base, hψv] using this
  · have := congrArg ψ (VermaModule.y_smul_x_pow_succ_highestWeightVector_potential β hu r)
    simpa only [map_smul, hψ_base, hψv] using this

/-- The quotient `ACX hu hg C X hX ⧸ acxSubmodule hu hg C X hX t` for any nonzero `t ∈ LCX u C X`
is finite-dimensional over `k` of dimension `(t : k[X]).natDegree`. -/
theorem finrank_quotient_acxSubmodule {t : LCX u C X} (ht0 : (t : k[X]) ≠ 0) :
    Module.Finite k (ACX hu hg C X hX ⧸ acxSubmodule hu hg C X hX t) ∧
      Module.finrank k (ACX hu hg C X hX ⧸ acxSubmodule hu hg C X hX t) =
        (t : k[X]).natDegree := by
  let S := acxSubmodule hu hg C X hX t
  let d := (t : k[X]).natDegree
  have hmon : (t : k[X]).Monic := t.2.monic_of_ne_zero ht0
  have hC_mod : ∀ (c : k) (p : k[X]), (Polynomial.C c * p) %ₘ (t : k[X]) =
      Polynomial.C c * (p %ₘ (t : k[X])) := fun c p ↦ by
    have hdiv := Polynomial.modByMonic_add_div p (t : k[X])
    have hmul : Polynomial.C c * p =
        Polynomial.C c * (p %ₘ (t : k[X])) + (t : k[X]) * (Polynomial.C c * (p /ₘ (t : k[X]))) := by
      linear_combination congrArg (Polynomial.C c * ·) hdiv.symm
    have hzero : ((t : k[X]) * (Polynomial.C c * (p /ₘ (t : k[X])))) %ₘ (t : k[X]) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr (dvd_mul_right _ _)
    have hdegC : (Polynomial.C c * (p %ₘ (t : k[X]))).degree < (t : k[X]).degree := by
      by_cases hc : c = 0
      · rw [hc, map_zero, zero_mul, Polynomial.degree_zero, Polynomial.degree_eq_natDegree ht0]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_C_mul hc]; exact Polynomial.degree_modByMonic_lt p hmon
    rw [hmul, Polynomial.add_modByMonic, hzero, add_zero,
      (Polynomial.modByMonic_eq_self_iff hmon).mpr hdegC]
  let proj : ACX hu hg C X hX →ₗ[k] (Fin d → k) :=
    { toFun := fun v i ↦ (ACX.toPoly hu hg C X hX v %ₘ (t : k[X])).coeff i.1
      map_add' := fun v₁ v₂ ↦ funext fun i ↦ by
        simp only [map_add, Polynomial.add_modByMonic, Polynomial.coeff_add, Pi.add_apply]
      map_smul' := fun c v ↦ funext fun i ↦ by
        simp only [map_smul, Polynomial.smul_eq_C_mul, hC_mod, Polynomial.coeff_C_mul,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hker : ∀ v ∈ S.restrictScalars k, proj v = 0 := by
    intro v hv
    have hdvd : (t : k[X]) ∣ ACX.toPoly hu hg C X hX v := (mem_acxSubmodule_iff t v).mp hv
    have hmod : ACX.toPoly hu hg C X hX v %ₘ (t : k[X]) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr hdvd
    ext i; simp [proj, hmod]
  let fwd : (ACX hu hg C X hX ⧸ S) →ₗ[k] (Fin d → k) := (S.restrictScalars k).liftQ proj hker
  let bwd : (Fin d → k) →ₗ[k] (ACX hu hg C X hX ⧸ S) :=
    { toFun := fun c ↦ Submodule.Quotient.mk (ACX.ofPoly hu hg C X hX
        (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)))
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib,
          Submodule.Quotient.mk_add]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : (∑ i : Fin d, Polynomial.C (r * c i) * Polynomial.X ^ (i : ℕ)) =
            r • ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, mul_assoc, Polynomial.smul_eq_C_mul]
        rw [hsum, map_smul, ← smul_base_quot, algebraMap_smul] }
  have hdeg_sum : ∀ c : Fin d → k,
      (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree < (t : k[X]).degree := by
    intro c
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Polynomial.degree_eq_natDegree ht0, Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i.1 (c i))
      (WithBot.coe_lt_coe.mpr i.2)
  have hcoeff_sum_gen : ∀ (c : Fin d → k) (n : ℕ),
      (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff n =
        ∑ i : Fin d, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff n := fun c n ↦
    map_sum (Polynomial.lcoeff k n) _ Finset.univ
  have hcoeff_sum : ∀ (c : Fin d → k) (j : Fin d),
      (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j.1 = c j := by
    intro c j
    rw [hcoeff_sum_gen, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Polynomial.coeff_C_mul_X_pow]
      simp only [show ¬ j.1 = i.1 from fun h ↦ hij (Fin.ext h.symm), ↓reduceIte]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  let e : (ACX hu hg C X hX ⧸ S) ≃ₗ[k] (Fin d → k) :=
    LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun c ↦ funext fun j ↦ by
        change ((∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) %ₘ (t : k[X])).coeff j.1
          = c j
        rw [(Polynomial.modByMonic_eq_self_iff hmon).mpr (hdeg_sum c), hcoeff_sum])
      (LinearMap.ext fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective S q
        change Submodule.Quotient.mk (ACX.ofPoly hu hg C X hX
          (∑ i : Fin d, Polynomial.C ((ACX.toPoly hu hg C X hX v %ₘ (t : k[X])).coeff i.1) *
            Polynomial.X ^ (i : ℕ))) = Submodule.Quotient.mk v
        set r := ACX.toPoly hu hg C X hX v %ₘ (t : k[X])
        have hr_eq : (∑ i : Fin d, Polynomial.C (r.coeff i.1) * Polynomial.X ^ (i : ℕ)) = r := by
          ext n
          by_cases hn : n < d
          · exact hcoeff_sum (fun i : Fin d ↦ r.coeff i.1) ⟨n, hn⟩
          · rw [hcoeff_sum_gen, Finset.sum_eq_zero]
            · by_cases hr0 : r = 0
              · rw [hr0, Polynomial.coeff_zero]
              · symm; apply Polynomial.coeff_eq_zero_of_natDegree_lt
                have hdeg := Polynomial.degree_modByMonic_lt (ACX.toPoly hu hg C X hX v) hmon
                rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree ht0] at hdeg
                have hlt : r.natDegree < d := WithBot.coe_lt_coe.mp hdeg
                omega
            · intro i _
              rw [Polynomial.coeff_C_mul_X_pow]
              have hi : i.1 < d := i.2
              simp only [show ¬ n = i.1 by omega, ↓reduceIte]
        rw [hr_eq, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
          mem_acxSubmodule_iff, map_sub, ACX.toPoly_ofPoly]
        have hdiv := Polynomial.modByMonic_add_div (ACX.toPoly hu hg C X hX v) (t : k[X])
        refine ⟨-(ACX.toPoly hu hg C X hX v /ₘ (t : k[X])), ?_⟩
        linear_combination hdiv)
  exact ⟨e.symm.finiteDimensional, by rw [e.finrank_eq, Module.finrank_fin_fun]⟩

/-- Full Lemma `\label{lem:quotient-comp-chain}`: for a minimal nonzero `t = gaplessChainPoly a m`
in `LCX u C X \ {1}` (`1 ≤ m`) with maximal chain element `β = a + (m - 1)`, the simple quotient
`ACX / acxSubmodule t` is isomorphic to `SimpleQuotient k g β` of dimension `m`, and
`u(β - m) = u(β)`. -/
theorem exists_quotient_acxSubmodule_equiv_simpleQuotient {t : LCX u C X}
    (hmin : Minimal (fun s : LCX u C X ↦ (s : k[X]) ≠ 1) t) {a : k} {m : ℕ} (hm : 1 ≤ m)
    (ht : (t : k[X]) = gaplessChainPoly a m) :
    let β : k := a + ((m - 1 : ℕ) : k)
    Nonempty ((ACX hu hg C X hX ⧸ acxSubmodule hu hg C X hX t) ≃ₗ[SmithAlgebra k g]
      SimpleQuotient k g β) ∧
    Module.Finite k (ACX hu hg C X hX ⧸ acxSubmodule hu hg C X hX t) ∧
    Module.finrank k (ACX hu hg C X hX ⧸ acxSubmodule hu hg C X hX t) = m ∧
    Module.finrank k (SimpleQuotient k g β) = m ∧
    u.eval (β - (m : k)) = u.eval β := by
  have ht0 : (t : k[X]) ≠ 0 := ht ▸ gaplessChainPoly_ne_zero a m
  let e := quotientAcxSubmoduleEquivSimpleQuotient hu hg C X hX hmin hm ht
  obtain ⟨hfin, hdim⟩ := finrank_quotient_acxSubmodule hu hg C X hX ht0
  rw [ht, natDegree_gaplessChainPoly] at hdim
  have hdimL : Module.finrank k (SimpleQuotient k g (a + ((m - 1 : ℕ) : k))) = m := by
    rw [← (e.restrictScalars k).finrank_eq, hdim]
  have hfinL : Module.Finite k (SimpleQuotient k g (a + ((m - 1 : ℕ) : k))) :=
    (e.restrictScalars k).finiteDimensional
  have hu_eq : u.eval (a + ((m - 1 : ℕ) : k) - (m : k)) = u.eval (a + ((m - 1 : ℕ) : k)) := by
    obtain ⟨lam, ⟨⟨eL⟩, _, _, hmem, _, _⟩, _⟩ :=
      existsUnique_simpleQuotient_iso_xShift_of_finite hu
        (M := SimpleQuotient k g (a + ((m - 1 : ℕ) : k)))
    have hlam : a + ((m - 1 : ℕ) : k) = lam :=
      (simpleQuotient_nonempty_linearEquiv_iff (a + ((m - 1 : ℕ) : k)) lam).mp ⟨eL⟩
    subst hlam
    rw [hdimL, mem_vermaRootSet_iff] at hmem
    exact (sub_eq_zero.mp hmem.2).symm
  exact ⟨⟨e⟩, hfin, hdim, hdimL, hu_eq⟩

/-- Converse Remark (`main.tex` lines 677--679): every finite-dimensional simple
`SmithAlgebra k g`-module `L(λ)` (with `j = Module.finrank k (SimpleQuotient k g λ)`) arises as
the quotient `A_{-u(λ)}({λ}) / t_λ k[h]`, where `t_λ = gaplessChainPoly (λ - (j - 1)) j` is
minimal in `LCX u (-u(λ)) {λ} \ {1}` and `t_λ k[h] ≃ A_{-u(λ)}({λ - j})`. -/
theorem simpleQuotient_as_acx_quotient (hu : delta k u = g) (hg : g ≠ 0) (lam : k)
    [Module.Finite k (SimpleQuotient k g lam)] :
    let C : k := -u.eval lam
    let j : ℕ := Module.finrank k (SimpleQuotient k g lam)
    ∃ (hX : ({lam} : Multiset k) ≤ (u + Polynomial.C C).roots)
      (hX' : ({lam - (j : k)} : Multiset k) ≤ (u + Polynomial.C C).roots)
      (t : LCX u C {lam}),
      1 ≤ j ∧
      (t : k[X]) = gaplessChainPoly (lam - ((j - 1 : ℕ) : k)) j ∧
      Minimal (fun s : LCX u C {lam} ↦ (s : k[X]) ≠ 1) t ∧
      Nonempty (acxSubmodule hu hg C {lam} hX t ≃ₗ[SmithAlgebra k g]
        ACX hu hg C {lam - (j : k)} hX') ∧
      Nonempty ((ACX hu hg C {lam} hX ⧸ acxSubmodule hu hg C {lam} hX t) ≃ₗ[SmithAlgebra k g]
        SimpleQuotient k g lam) := by
  classical
  dsimp only
  set C : k := -u.eval lam
  set j : ℕ := Module.finrank k (SimpleQuotient k g lam)
  obtain ⟨lam', ⟨⟨eL⟩, _, _, hj_mem, hj_min, hj1⟩, _⟩ :=
    existsUnique_simpleQuotient_iso_xShift_of_finite hu (M := SimpleQuotient k g lam)
  have hlam : lam = lam' := (simpleQuotient_nonempty_linearEquiv_iff lam lam').mp ⟨eL⟩
  subst hlam
  have hdeg : 1 ≤ u.natDegree := (delta_ne_zero_iff_one_le_natDegree k u).mp (hu.symm ▸ hg)
  have huC_ne : u + Polynomial.C C ≠ 0 := by
    have hnd : (u + Polynomial.C C).natDegree = u.natDegree :=
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; omega)
    intro h0; rw [h0, Polynomial.natDegree_zero] at hnd; omega
  have hlam_rt : lam ∈ (u + Polynomial.C C).roots := by
    rw [Polynomial.mem_roots huC_ne, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_C]
    simp [C]
  have hlamj_rt : lam - (j : k) ∈ (u + Polynomial.C C).roots := by
    rw [Polynomial.mem_roots huC_ne, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_C]
    have h0 := hj_mem.2
    dsimp only [C]; linear_combination -h0
  have hX : ({lam} : Multiset k) ≤ (u + Polynomial.C C).roots :=
    Multiset.singleton_le.mpr hlam_rt
  have hX' : ({lam - (j : k)} : Multiset k) ≤ (u + Polynomial.C C).roots :=
    Multiset.singleton_le.mpr hlamj_rt
  set a : k := lam - ((j - 1 : ℕ) : k)
  have ha_top : a + ((j - 1 : ℕ) : k) = lam := sub_add_cancel _ _
  have ha_sub : a - 1 = lam - (j : k) := by
    have hj_cast := cast_sub_one_add_one' (R := k) hj1
    dsimp only [a]; linear_combination -hj_cast
  have ha_rc : a - 1 ∈ rootsComplement u C {lam} := by
    rw [rootsComplement_def, Multiset.mem_sub, ha_sub]
    have hne : lam - (j : k) ≠ lam := by
      intro heq
      have hj0 : (j : k) = 0 := by linear_combination -heq
      have := Nat.cast_eq_zero.mp hj0; omega
    have hcnt : ({lam} : Multiset k).count (lam - (j : k)) = 0 :=
      Multiset.count_eq_zero.mpr (by simpa using hne)
    rw [hcnt]; exact Multiset.count_pos.mpr hlamj_rt
  have ha_mem : a + ((j - 1 : ℕ) : k) ∈ ({lam} : Multiset k) := by
    rw [ha_top]; exact Multiset.mem_singleton_self lam
  have hmem_t : gaplessChainPoly a j ∈ LCX u C {lam} :=
    gaplessChainPoly_mem_lcx_of_ge_one u C {lam} hj1 ha_rc ha_mem
  let t : LCX u C {lam} := ⟨gaplessChainPoly a j, hmem_t⟩
  have hmin : Minimal (fun s : LCX u C {lam} ↦ (s : k[X]) ≠ 1) t := by
    rw [minimal_lcx_iff hu hg C {lam} hX t]
    refine Or.inr ⟨a, j, hj1, rfl, ha_rc, ha_mem,
      fun i hi hiX ↦ ?_, fun i hi1 hij hiY ↦ ?_⟩
    · rw [Multiset.mem_singleton] at hiX
      have hcast : ((j - 1 : ℕ) : k) = (i : k) := by dsimp only [a] at hiX; linear_combination -hiX
      have := Nat.cast_injective hcast; omega
    · have hrt : a + (i : k) - 1 ∈ (u + Polynomial.C C).roots :=
        Multiset.mem_of_le (by rw [rootsComplement_def]; exact Multiset.sub_le_self _ _) hiY
      rw [Polynomial.mem_roots huC_ne, Polynomial.IsRoot.def, Polynomial.eval_add,
        Polynomial.eval_C] at hrt
      have hsub_eq : a + (i : k) - 1 = lam - ((j - i : ℕ) : k) := by
        have hji : ((j - i : ℕ) : k) + (i : k) = (j : k) := by
          exact_mod_cast Nat.sub_add_cancel (le_of_lt hij)
        have hj_cast := cast_sub_one_add_one' (R := k) hj1
        dsimp only [a]; linear_combination hji - hj_cast
      rw [hsub_eq] at hrt
      have hmem_v : j - i ∈ vermaRootSet u lam :=
        ⟨by omega, by dsimp only [C] at hrt; linear_combination -hrt⟩
      have hle := hj_min (j - i) hmem_v
      omega
  have ht0 : (t : k[X]) ≠ 0 := gaplessChainPoly_ne_zero a j
  have hq_roots : (lcxQuotQ {lam} t).roots = {lam - (j : k)} := by
    have ha_mem : a + ((j - 1 : ℕ) : k) ∈ ({lam} : Multiset k) := by
      rw [ha_top]; exact Multiset.mem_singleton_self lam
    have hstep := roots_lcxQuotQ_gaplessChainPoly_add {lam} hj1 ha_mem
    change (lcxQuotQ {lam} (t : k[X])).roots + {a + ((j - 1 : ℕ) : k)} = {lam} + {a - 1} at hstep
    rw [ha_top, ha_sub] at hstep
    exact add_right_cancel (b := {lam}) (by simpa [add_comm] using hstep)
  have eSub : acxSubmodule hu hg C {lam} hX t ≃ₗ[SmithAlgebra k g]
      ACX hu hg C {lam - (j : k)} hX' :=
    (acxSubmoduleEquiv hu hg C {lam} hX t ht0).trans
      (acxEquivOfEq hu hg C (roots_lcxQuotQ_le hu hg C {lam} hX t ht0) hX' hq_roots)
  have eQuot : (ACX hu hg C {lam} hX ⧸ acxSubmodule hu hg C {lam} hX t) ≃ₗ[SmithAlgebra k g]
      SimpleQuotient k g lam := by
    have e0 := quotientAcxSubmoduleEquivSimpleQuotient hu hg C {lam} hX hmin hj1 rfl
    rwa [ha_top] at e0
  exact ⟨hX, hX', t, hj1, rfl, hmin, ⟨eSub⟩, ⟨eQuot⟩⟩

end QuotientVerma

end MinimalChainQuotients

/-! ### 3. Multiplicity $\varphi_X$, Grothendieck group formula, and exact length -/

section GrothendieckAndLength

section PhiCount

variable {k : Type*} [Field k] [CharZero k]

/-- Multiplicity function
$\varphi_Z(\beta) = \min(|(\mathrm{Roots}_{u+C} \setminus Z)_{\prec \beta}|,
|Z_{\succcurlyeq \beta}|)$ (`main.tex`, lines 682--686). -/
@[expose] def phiCount (u : k[X]) (C : k) (Z : Multiset k) (β : k) : ℕ :=
  min (multisetFilterLT (rootsComplement u C Z) β).card (multisetFilterGE Z β).card

omit [CharZero k] in
/-- Definitional characterization of `phiCount`. -/
theorem phiCount_def (u : k[X]) (C : k) (Z : Multiset k) (β : k) :
    phiCount u C Z β =
      min (multisetFilterLT (rootsComplement u C Z) β).card (multisetFilterGE Z β).card := rfl

omit [CharZero k] in
/-- When `ell u C Z = 0`, `phiCount u C Z β = 0` for every `β : k`. -/
theorem phiCount_eq_zero_of_ell_eq_zero (u : k[X]) (C : k) {Z : Multiset k} (h0 : ell u C Z = 0)
    (β : k) : phiCount u C Z β = 0 := by
  rw [phiCount_def, Nat.min_eq_zero_iff]
  by_contra hne; push Not at hne
  obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hne.1)
  obtain ⟨γ, hγ⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hne.2)
  rw [mem_multisetFilterLT_iff] at hα
  rw [mem_multisetFilterGE_iff] at hγ
  have hlt : intShiftLT α γ := by
    rcases hα.2 with ⟨m, hm1, hm⟩
    rcases hγ.2 with ⟨n, hn⟩
    exact ⟨m + n, by omega, by push_cast; linear_combination hm + hn⟩
  exact (ell_eq_zero_iff u C Z).mp h0 α hα.1 γ hγ.1 hlt

private lemma card_filter_add_singleton' {α : Type*} (p : α → Prop) [DecidablePred p]
    {Z₁ Z₂ : Multiset α} {a b : α} (h : Z₁ + {b} = Z₂ + {a}) :
    (Z₁.filter p).card + (if p b then 1 else 0) = (Z₂.filter p).card + (if p a then 1 else 0) := by
  have h1 := congrArg (fun M : Multiset α ↦ (M.filter p).card) h
  simpa only [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton,
    Multiset.card_singleton, apply_ite Multiset.card, Multiset.empty_eq_zero,
    Multiset.card_zero] using h1

/-- Equation `\label{eq:phi_x-phi_xstarbeta}` (both cases) for a minimal nonzero
`t = gaplessChainPoly a m ∈ LCX u C X \ {1}` with `β = a + (m - 1)`:
`phiCount u C X β = phiCount u C (starStep u C X β) β + 1`, and for all
`α ∈ (u + C).roots` with `α ≠ β`, `phiCount u C X α = phiCount u C (starStep u C X β) α`. -/
theorem phiCount_starStep_of_minimal [IsAlgClosed k] {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0)
    (C : k) (X : Multiset k) (hX : X ≤ (u + Polynomial.C C).roots) {t : LCX u C X}
    (hmin : Minimal (fun s : LCX u C X ↦ (s : k[X]) ≠ 1) t) {a : k} {m : ℕ} (hm : 1 ≤ m)
    (ht : (t : k[X]) = gaplessChainPoly a m) :
    let β : k := a + ((m - 1 : ℕ) : k)
    phiCount u C X β = phiCount u C (starStep u C X β) β + 1 ∧
      ∀ α ∈ (u + Polynomial.C C).roots, α ≠ β →
        phiCount u C X α = phiCount u C (starStep u C X β) α := by
  classical
  have ht0 : (t : k[X]) ≠ 0 := ht ▸ gaplessChainPoly_ne_zero a m
  rcases (minimal_lcx_iff hu hg C X hX t).mp hmin with ⟨h0, _⟩ |
      ⟨a', m', hm', ht', ha', hb', hnoX, hnoY⟩
  · exact absurd h0 ht0
  obtain ⟨rfl, rfl⟩ := (gaplessChainPoly_eq_iff hm' hm).mp (ht'.symm.trans ht)
  dsimp only
  set β : k := a' + ((m' - 1 : ℕ) : k)
  set βhat : k := starPred u C X β
  have hstep := roots_lcxQuotQ_eq_starStep hu hg C X hX hmin hm' ht'
  have hpred : βhat = a' - 1 := hstep.1
  have hlt_β : intShiftLT βhat β := by
    rw [hpred]
    exact ⟨m', hm', by dsimp only [β]; rw [← cast_sub_one_add_one' (R := k) hm']; abel⟩
  have hnon : multisetFilterLT (rootsComplement u C X) β ≠ 0 :=
    (multisetFilterLT_ne_zero_iff (rootsComplement u C X) β).mpr ⟨βhat, hpred ▸ ha', hlt_β⟩
  have hY : rootsComplement u C (starStep u C X β) + {βhat} = rootsComplement u C X + {β} :=
    rootsComplement_starStep_add u C hX hb' hnon
  have hZ : starStep u C X β + {β} = X + {βhat} := starStep_add_singleton u C hb'
  have hno_between : ∀ α ∈ (u + Polynomial.C C).roots, ¬ (intShiftLT βhat α ∧ intShiftLT α β) := by
    intro α hα ⟨⟨d₁, hd₁_pos, hd₁⟩, ⟨d₂, hd₂_pos, hd₂⟩⟩
    have hsum : ((d₁ + d₂ : ℕ) : k) = (m' : k) := by
      have hm_cast := cast_sub_one_add_one' (R := k) hm'
      rw [hpred] at hd₁
      push_cast; dsimp only [β] at hd₂; linear_combination hd₁.symm + hd₂.symm + hm_cast
    have hd_sum : d₁ + d₂ = m' := Nat.cast_injective hsum
    have hα_eq : α = a' + ((d₁ - 1 : ℕ) : k) := by
      have hd₁_cast := cast_sub_one_add_one' (R := k) hd₁_pos
      rw [hpred] at hd₁; linear_combination hd₁ - hd₁_cast
    have hα_eq' : α = a' + (d₁ : k) - 1 := by
      rw [hpred] at hd₁; linear_combination hd₁
    rw [← rootsComplement_add_eq u C X hX, Multiset.mem_add] at hα
    rcases hα with hαY | hαX
    · exact hnoY d₁ hd₁_pos (by omega) (hα_eq' ▸ hαY)
    · exact hnoX (d₁ - 1) (by omega) (hα_eq ▸ hαX)
  refine ⟨?_, fun α hα hne ↦ ?_⟩
  · have hcY := card_filter_add_singleton' (fun γ ↦ intShiftLT γ β) hY
    simp only [hlt_β, intShiftLT_irrefl, ↓reduceIte, add_zero] at hcY
    have hcX := card_filter_add_singleton' (fun γ ↦ intShiftLE β γ) hZ
    have hnot : ¬ intShiftLE β βhat := fun hle ↦
      intShiftLT_irrefl β (by
        rcases hlt_β with ⟨d₁, hd₁, h1⟩; rcases hle with ⟨d₂, h2⟩
        exact ⟨d₁ + d₂, by omega, by push_cast; linear_combination h1 + h2⟩)
    simp only [intShiftLE_refl, hnot, ↓reduceIte, add_zero] at hcX
    rw [phiCount_def, phiCount_def, multisetFilterLT_def, multisetFilterLT_def,
      multisetFilterGE_def, multisetFilterGE_def]
    omega
  · have hcY := card_filter_add_singleton' (fun γ ↦ intShiftLT γ α) hY
    have hcX := card_filter_add_singleton' (fun γ ↦ intShiftLE α γ) hZ
    have hY_iff : intShiftLT βhat α ↔ intShiftLT β α := by
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ intShiftLT_trans hlt_β h2⟩
      by_contra h2
      rcases h1 with ⟨d₁, hd₁_pos, hd₁⟩
      have hm_cast := cast_sub_one_add_one' (R := k) hm'
      by_cases hd : d₁ < m'
      · refine hno_between α hα ⟨⟨d₁, hd₁_pos, hd₁⟩, ⟨m' - d₁, by omega, ?_⟩⟩
        have hsub : ((m' - d₁ : ℕ) : k) + (d₁ : k) = (m' : k) := by
          exact_mod_cast Nat.sub_add_cancel (le_of_lt hd)
        rw [hpred] at hd₁
        dsimp only [β]; linear_combination -hd₁ - hsub + hm_cast
      · by_cases heq : d₁ = m'
        · apply hne
          rw [heq, hpred] at hd₁
          dsimp only [β]; linear_combination hd₁ - hm_cast
        · refine h2 ⟨d₁ - m', by omega, ?_⟩
          have hsub : ((d₁ - m' : ℕ) : k) + (m' : k) = (d₁ : k) := by
            exact_mod_cast Nat.sub_add_cancel (by omega)
          rw [hpred] at hd₁
          dsimp only [β]; linear_combination hd₁ - hsub - hm_cast
    have hX_iff : intShiftLE α β ↔ intShiftLE α βhat := by
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · rcases h1 with ⟨d, hd⟩
        have hd_pos : 1 ≤ d := by
          by_contra hd0; have h0 : d = 0 := by omega
          rw [h0, Nat.cast_zero] at hd
          exact hne (sub_eq_zero.mp hd).symm
        have hm_cast := cast_sub_one_add_one' (R := k) hm'
        by_cases hdm : d < m'
        · exfalso
          refine hno_between α hα ⟨⟨m' - d, by omega, ?_⟩, ⟨d, hd_pos, hd⟩⟩
          have hsub : ((m' - d : ℕ) : k) + (d : k) = (m' : k) := by
            exact_mod_cast Nat.sub_add_cancel (le_of_lt hdm)
          rw [hpred]; dsimp only [β] at hd; linear_combination -hd - hsub + hm_cast
        · refine ⟨d - m', ?_⟩
          have hsub : ((d - m' : ℕ) : k) + (m' : k) = (d : k) := by
            exact_mod_cast Nat.sub_add_cancel (by omega)
          rw [hpred]; dsimp only [β] at hd; linear_combination hd - hsub - hm_cast
      · rcases h2 with ⟨d, hd⟩
        rcases hlt_β with ⟨r, _, hr⟩
        exact ⟨d + r, by push_cast; linear_combination hd + hr⟩
    have heqY : (multisetFilterLT (rootsComplement u C (starStep u C X β)) α).card =
        (multisetFilterLT (rootsComplement u C X) α).card := by
      rw [multisetFilterLT_def, multisetFilterLT_def]
      by_cases hrel : intShiftLT β α
      · simp only [hrel, hY_iff.mpr hrel, ↓reduceIte] at hcY; omega
      · simp only [hrel, mt hY_iff.mp hrel, ↓reduceIte] at hcY; omega
    have heqX : (multisetFilterGE (starStep u C X β) α).card = (multisetFilterGE X α).card := by
      rw [multisetFilterGE_def, multisetFilterGE_def]
      by_cases hrel : intShiftLE α βhat
      · simp only [hrel, hX_iff.mpr hrel, ↓reduceIte] at hcX; omega
      · simp only [hrel, mt hX_iff.mp hrel, ↓reduceIte] at hcX; omega
    rw [phiCount_def, phiCount_def, heqY, heqX]

end PhiCount

section AbelianK0Formula

/-- Every `ACX` module is finitely generated (in fact cyclic, generated by `ofPoly 1`) over
`SmithAlgebra k g`. -/
instance ACX.instModuleFiniteSmithAlgebra {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {g u : k[X]} {hu : delta k u = g} {hg : g ≠ 0} {C : k} {X : Multiset k}
    {hX : X ≤ (u + Polynomial.C C).roots} :
    Module.Finite (SmithAlgebra k g) (ACX hu hg C X hX) := by
  refine ⟨⟨{ACX.ofPoly hu hg C X hX 1}, Submodule.eq_top_iff'.mpr fun v ↦ ?_⟩⟩
  have hv : v = cartanHom k g (ACX.toPoly hu hg C X hX v) • ACX.ofPoly hu hg C X hX 1 := by
    rw [ACX.cartanHom_smul_ofPoly, mul_one, ACX.ofPoly_toPoly]
  rw [hv]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- Short-exact additivity in `TauCeti.AbelianK0 (FGModuleCat (SmithAlgebra k g))` for any
submodule `S` of a finitely generated `SmithAlgebra k g`-module `M`. -/
theorem abelianK0_of_submodule_quotient {k : Type u} [Field k] {g : k[X]}
    {M : Type u} [AddCommGroup M] [Module (SmithAlgebra k g) M]
    [Module.Finite (SmithAlgebra k g) M] (S : Submodule (SmithAlgebra k g) M) :
    let _ : Module.Finite (SmithAlgebra k g) S :=
      Module.Finite.iff_fg.mpr ((inferInstance : IsNoetherian (SmithAlgebra k g) M).noetherian S)
    let _ : Module.Finite (SmithAlgebra k g) (M ⧸ S) :=
      Module.Finite.of_surjective S.mkQ (Submodule.mkQ_surjective S)
    TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra k g) M) =
      TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra k g) S) +
        TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra k g) (M ⧸ S)) := by
  have : Module.Finite (SmithAlgebra k g) S :=
    Module.Finite.iff_fg.mpr ((inferInstance : IsNoetherian (SmithAlgebra k g) M).noetherian S)
  have : Module.Finite (SmithAlgebra k g) (M ⧸ S) :=
    Module.Finite.of_surjective S.mkQ (Submodule.mkQ_surjective S)
  let R := SmithAlgebra k g
  let F := forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)
  let i : FGModuleCat.of R S ⟶ FGModuleCat.of R M := FGModuleCat.ofHom S.subtype
  have hmono_map : Mono (F.map i) :=
    (ModuleCat.mono_iff_injective (F.map i)).mpr (Submodule.subtype_injective S)
  have : Mono i := Functor.mono_of_mono_map F hmono_map
  have h1 := TauCeti.AbelianK0.of_eq_add_of_cokernel (C := FGModuleCat.{u} R) i
  have isoMod : F.obj (cokernel i) ≅ ModuleCat.of R (M ⧸ S) :=
    (PreservesCokernel.iso F i) ≪≫
      (ModuleCat.cokernelIsoRangeQuotient (F.map i)) ≪≫
      (Submodule.quotEquivOfEq (LinearMap.range (F.map i).hom) S
        (Submodule.range_subtype S)).toModuleIso
  have isoFG : cokernel i ≅ FGModuleCat.of R (M ⧸ S) :=
    (ModuleCat.isFG R).fullyFaithfulι.preimageIso isoMod
  rw [h1, TauCeti.AbelianK0.of_congr isoFG]

/-- Underlying finite set $\underline{\mathrm{Roots}_{u+C}}$ of distinct roots of $u(h) + C$,
defined without exposing a `DecidableEq k` binder. -/
@[expose] def rootSupport {k : Type*} [Field k] (u : k[X]) (C : k) : Finset k :=
  @Multiset.toFinset _ (Classical.decEq k) (u + Polynomial.C C).roots

/-- Definitional characterization of `rootSupport`. -/
theorem rootSupport_def {k : Type*} [Field k] (u : k[X]) (C : k) :
    rootSupport u C = @Multiset.toFinset _ (Classical.decEq k) (u + Polynomial.C C).roots := rfl

@[simp, grind =] theorem mem_rootSupport_iff {k : Type*} [Field k] (u : k[X]) (C β : k) :
    β ∈ rootSupport u C ↔ β ∈ (u + Polynomial.C C).roots := by
  classical rw [rootSupport_def, Multiset.mem_toFinset]

/-- Grothendieck group Theorem (`main.tex` lines 690--729): in
`TauCeti.AbelianK0 (FGModuleCat.{u} (SmithAlgebra k g))`,
`[A_C(X)] = [A_C(X^\star)] + ∑_{β ∈ rootSupport u C} φ_X(β) • [L(β)]`. -/
theorem acx_abelianK0_eq {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) :
    TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra k g) (ACX hu hg C X hX)) =
      TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra k g)
        (ACX hu hg C (acxSocleRoots u C X) (acxSocleRoots_le u C hX))) +
      ∑ β ∈ rootSupport u C,
        (phiCount u C X β) •
          TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra k g) (SimpleQuotient k g β)) := by
  classical
  suffices h : ∀ n : ℕ, ∀ Z : Multiset k, ∀ hZ : Z ≤ (u + Polynomial.C C).roots, ell u C Z ≤ n →
      TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra k g) (ACX hu hg C Z hZ)) =
        TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra k g)
          (ACX hu hg C (acxSocleRoots u C Z) (acxSocleRoots_le u C hZ))) +
        ∑ β ∈ rootSupport u C,
          (phiCount u C Z β) •
            TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra k g) (SimpleQuotient k g β)) from
    h (ell u C X) X hX le_rfl
  intro n; induction n with
  | zero =>
    intro Z hZ hle
    have h0 : ell u C Z = 0 := Nat.eq_zero_of_le_zero hle
    have hstar : acxSocleRoots u C Z = Z := acxSocleRoots_of_ell_eq_zero u C hZ h0
    have hsum0 : (∑ β ∈ rootSupport u C, (phiCount u C Z β) •
        TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra k g) (SimpleQuotient k g β))) = 0 :=
      Finset.sum_eq_zero fun β _ ↦ by rw [phiCount_eq_zero_of_ell_eq_zero u C h0 β, zero_smul]
    rw [hsum0, add_zero]
    exact TauCeti.AbelianK0.of_congr
      (acxEquivOfEq hu hg C hZ (acxSocleRoots_le u C hZ) hstar.symm).toFGModuleCatIso
  | succ n ih =>
    intro Z hZ hle
    rcases Nat.eq_zero_or_pos (ell u C Z) with h0 | hpos
    · have hstar : acxSocleRoots u C Z = Z := acxSocleRoots_of_ell_eq_zero u C hZ h0
      have hsum0 : (∑ β ∈ rootSupport u C, (phiCount u C Z β) •
          TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra k g) (SimpleQuotient k g β))) = 0 :=
        Finset.sum_eq_zero fun β _ ↦ by rw [phiCount_eq_zero_of_ell_eq_zero u C h0 β, zero_smul]
      rw [hsum0, add_zero]
      exact TauCeti.AbelianK0.of_congr
        (acxEquivOfEq hu hg C hZ (acxSocleRoots_le u C hZ) hstar.symm).toFGModuleCatIso
    · obtain ⟨t, a, m, hm, ht, hmin⟩ := exists_minimal_lcx_of_zero_lt_ell hu hg C Z hZ hpos
      have ht0 : (t : k[X]) ≠ 0 := ht ▸ gaplessChainPoly_ne_zero a m
      obtain ⟨a', m', hm', ht', ha', hb', hlt', _⟩ :=
        minimal_lcx_gaplessChainPoly_step hu hg C Z hZ hmin ht0
      obtain ⟨rfl, rfl⟩ := (gaplessChainPoly_eq_iff hm' hm).mp (ht'.symm.trans ht)
      let S := acxSubmodule hu hg C Z hZ t
      set β : k := a' + ((m' - 1 : ℕ) : k)
      have hnon : multisetFilterLT (rootsComplement u C Z) β ≠ 0 :=
        (multisetFilterLT_ne_zero_iff (rootsComplement u C Z) β).mpr ⟨a' - 1, ha', hlt'⟩
      have hstep := roots_lcxQuotQ_eq_starStep hu hg C Z hZ hmin hm' ht'
      have hZ' := starStep_le_roots u C hZ hb' hnon
      have hell_lt : ell u C (starStep u C Z β) + 1 ≤ ell u C Z :=
        ell_starStep_add_one_le u C hZ hb' hnon
      have : Module.Finite (SmithAlgebra k g) S :=
        Module.Finite.iff_fg.mpr
          ((inferInstance : IsNoetherian (SmithAlgebra k g) (ACX hu hg C Z hZ)).noetherian S)
      have : Module.Finite (SmithAlgebra k g) (ACX hu hg C Z hZ ⧸ S) :=
        Module.Finite.of_surjective S.mkQ (Submodule.mkQ_surjective S)
      have hses := abelianK0_of_submodule_quotient S
      let eSub : S ≃ₗ[SmithAlgebra k g] ACX hu hg C (starStep u C Z β) hZ' :=
        (acxSubmoduleEquiv hu hg C Z hZ t ht0).trans
          (acxEquivOfEq hu hg C (roots_lcxQuotQ_le hu hg C Z hZ t ht0) hZ' hstep.2)
      let eQuot : (ACX hu hg C Z hZ ⧸ S) ≃ₗ[SmithAlgebra k g] SimpleQuotient k g β :=
        quotientAcxSubmoduleEquivSimpleQuotient hu hg C Z hZ hmin hm' ht'
      have hih := ih (starStep u C Z β) hZ' (by omega)
      have hstar_eq : acxSocleRoots u C (starStep u C Z β) = acxSocleRoots u C Z :=
        acxSocleRoots_starStep u C hZ hb' hnon
      have hsoc_iso := (acxEquivOfEq hu hg C (acxSocleRoots_le u C hZ')
        (acxSocleRoots_le u C hZ) hstar_eq).toFGModuleCatIso
      have hphi := phiCount_starStep_of_minimal hu hg C Z hZ hmin hm' ht'
      have hβ_mem : β ∈ rootSupport u C :=
        (mem_rootSupport_iff u C β).mpr (Multiset.mem_of_le hZ hb')
      let term : k → TauCeti.AbelianK0 (FGModuleCat.{u} (SmithAlgebra k g)) :=
        fun α ↦ TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra k g) (SimpleQuotient k g α))
      have hsum_step :
          (∑ α ∈ rootSupport u C, (phiCount u C (starStep u C Z β) α) • term α) + term β =
          ∑ α ∈ rootSupport u C, (phiCount u C Z α) • term α := by
        rw [← Finset.add_sum_erase _ _ hβ_mem, ← Finset.add_sum_erase _ _ hβ_mem]
        have hrest :
            ∑ α ∈ (rootSupport u C).erase β,
              (phiCount u C (starStep u C Z β) α) • term α =
            ∑ α ∈ (rootSupport u C).erase β, (phiCount u C Z α) • term α := by
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          rw [Finset.mem_erase, mem_rootSupport_iff] at hα
          rw [hphi.2 α hα.2 hα.1]
        rw [hrest, hphi.1, add_nsmul, one_nsmul]
        abel
      rw [hses, TauCeti.AbelianK0.of_congr eSub.toFGModuleCatIso,
        TauCeti.AbelianK0.of_congr eQuot.toFGModuleCatIso, hih,
        TauCeti.AbelianK0.of_congr hsoc_iso, add_assoc]
      congr 1

/-- Grothendieck group Theorem with the socle submodule written directly:
`[A_C(X)] = [soc(A_C(X))] + ∑_{β ∈ rootSupport u C} φ_X(β) • [L(β)]`. -/
theorem acx_abelianK0_eq_socle {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) :
    let _ : Module.Finite (SmithAlgebra k g)
        (TauCeti.socle (SmithAlgebra k g) (ACX hu hg C X hX)) :=
      Module.Finite.iff_fg.mpr
        ((inferInstance : IsNoetherian (SmithAlgebra k g) (ACX hu hg C X hX)).noetherian _)
    TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra k g) (ACX hu hg C X hX)) =
      TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra k g)
        (TauCeti.socle (SmithAlgebra k g) (ACX hu hg C X hX))) +
      ∑ β ∈ rootSupport u C,
        (phiCount u C X β) •
          TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra k g) (SimpleQuotient k g β)) := by
  have : Module.Finite (SmithAlgebra k g)
      (TauCeti.socle (SmithAlgebra k g) (ACX hu hg C X hX)) :=
    Module.Finite.iff_fg.mpr
      ((inferInstance : IsNoetherian (SmithAlgebra k g) (ACX hu hg C X hX)).noetherian _)
  rw [acx_abelianK0_eq hu hg C X hX,
    TauCeti.AbelianK0.of_congr (socle_acx_equiv hu hg C X hX).symm.toFGModuleCatIso]

end AbelianK0Formula

section ExactLength

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/-- Exact length Corollary (`main.tex` lines 732--734):
`Module.length (SmithAlgebra k g) (ACX hu hg C X hX) = 1 + ∑_{β ∈ rootSupport u C} φ_X(β)`.
-/
theorem length_acx_eq {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0) (C : k) (X : Multiset k)
    (hX : X ≤ (u + Polynomial.C C).roots) :
    Module.length (SmithAlgebra k g) (ACX hu hg C X hX) =
      ((1 + ∑ β ∈ rootSupport u C, phiCount u C X β : ℕ) : ℕ∞) := by
  classical
  suffices h : ∀ n : ℕ, ∀ Z : Multiset k, ∀ hZ : Z ≤ (u + Polynomial.C C).roots, ell u C Z ≤ n →
      Module.length (SmithAlgebra k g) (ACX hu hg C Z hZ) =
        ((1 + ∑ β ∈ rootSupport u C, phiCount u C Z β : ℕ) : ℕ∞) from
    h (ell u C X) X hX le_rfl
  intro n; induction n with
  | zero =>
    intro Z hZ hle
    have h0 : ell u C Z = 0 := Nat.eq_zero_of_le_zero hle
    have _ : IsSimpleModule (SmithAlgebra k g) (ACX hu hg C Z hZ) :=
      (ell_eq_zero_iff_isSimpleModule hu hg C Z hZ).mp h0
    have hsum0 : ∑ β ∈ rootSupport u C, phiCount u C Z β = 0 :=
      Finset.sum_eq_zero fun β _ ↦ phiCount_eq_zero_of_ell_eq_zero u C h0 β
    rw [Module.length_eq_one, hsum0]; simp
  | succ n ih =>
    intro Z hZ hle
    rcases Nat.eq_zero_or_pos (ell u C Z) with h0 | hpos
    · have _ : IsSimpleModule (SmithAlgebra k g) (ACX hu hg C Z hZ) :=
        (ell_eq_zero_iff_isSimpleModule hu hg C Z hZ).mp h0
      have hsum0 : ∑ β ∈ rootSupport u C, phiCount u C Z β = 0 :=
        Finset.sum_eq_zero fun β _ ↦ phiCount_eq_zero_of_ell_eq_zero u C h0 β
      rw [Module.length_eq_one, hsum0]; simp
    · obtain ⟨t, a, m, hm, ht, hmin⟩ := exists_minimal_lcx_of_zero_lt_ell hu hg C Z hZ hpos
      have ht0 : (t : k[X]) ≠ 0 := ht ▸ gaplessChainPoly_ne_zero a m
      obtain ⟨a', m', hm', ht', ha', hb', hlt', _⟩ :=
        minimal_lcx_gaplessChainPoly_step hu hg C Z hZ hmin ht0
      obtain ⟨rfl, rfl⟩ := (gaplessChainPoly_eq_iff hm' hm).mp (ht'.symm.trans ht)
      let S := acxSubmodule hu hg C Z hZ t
      set β : k := a' + ((m' - 1 : ℕ) : k)
      have hnon : multisetFilterLT (rootsComplement u C Z) β ≠ 0 :=
        (multisetFilterLT_ne_zero_iff (rootsComplement u C Z) β).mpr ⟨a' - 1, ha', hlt'⟩
      have hstep := roots_lcxQuotQ_eq_starStep hu hg C Z hZ hmin hm' ht'
      have hZ' := starStep_le_roots u C hZ hb' hnon
      have hell_lt : ell u C (starStep u C Z β) + 1 ≤ ell u C Z :=
        ell_starStep_add_one_le u C hZ hb' hnon
      have _ : IsSimpleModule (SmithAlgebra k g) (ACX hu hg C Z hZ ⧸ S) :=
        isSimpleModule_quotient_of_minimal_lcx hu hg C Z hZ hmin
      let eSub : S ≃ₗ[SmithAlgebra k g] ACX hu hg C (starStep u C Z β) hZ' :=
        (acxSubmoduleEquiv hu hg C Z hZ t ht0).trans
          (acxEquivOfEq hu hg C (roots_lcxQuotQ_le hu hg C Z hZ t ht0) hZ' hstep.2)
      have hex : Module.length (SmithAlgebra k g) (ACX hu hg C Z hZ) =
          Module.length (SmithAlgebra k g) (ACX hu hg C (starStep u C Z β) hZ') + 1 := by
        rw [Module.length_eq_add_of_exact S.subtype S.mkQ (Submodule.subtype_injective S)
          (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S),
          eSub.length_eq, Module.length_eq_one (R := SmithAlgebra k g) (M := ACX hu hg C Z hZ ⧸ S)]
      have hih := ih (starStep u C Z β) hZ' (by omega)
      have hphi := phiCount_starStep_of_minimal hu hg C Z hZ hmin hm' ht'
      have hβ_mem : β ∈ rootSupport u C :=
        (mem_rootSupport_iff u C β).mpr (Multiset.mem_of_le hZ hb')
      have hsum_step :
          (∑ α ∈ rootSupport u C, phiCount u C (starStep u C Z β) α) + 1 =
          ∑ α ∈ rootSupport u C, phiCount u C Z α := by
        rw [← Finset.add_sum_erase _ _ hβ_mem, ← Finset.add_sum_erase _ _ hβ_mem]
        have hrest :
            ∑ α ∈ (rootSupport u C).erase β, phiCount u C (starStep u C Z β) α =
            ∑ α ∈ (rootSupport u C).erase β, phiCount u C Z α := by
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          rw [Finset.mem_erase, mem_rootSupport_iff] at hα
          exact (hphi.2 α hα.2 hα.1).symm
        have hphi1 : phiCount u C Z β = phiCount u C (starStep u C Z β) β + 1 := hphi.1
        rw [hrest, hphi1]; omega
      rw [hex, hih]
      exact_mod_cast show (1 + ∑ α ∈ rootSupport u C,
          phiCount u C (starStep u C Z β) α) + 1 =
        1 + ∑ α ∈ rootSupport u C, phiCount u C Z α by omega

/-- Exact length formula for torus-twisted rank-one modules `TorusTwistMod μ (ACX hu hg C X hX)`.
-/
theorem length_torusTwistMod_acx_eq {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0)
    (μ : kˣ) (C : k) (X : Multiset k) (hX : X ≤ (u + Polynomial.C C).roots) :
    Module.length (SmithAlgebra k g) (TorusTwistMod μ (ACX hu hg C X hX)) =
      ((1 + ∑ β ∈ rootSupport u C, phiCount u C X β : ℕ) : ℕ∞) := by
  rw [length_torusTwistMod_eq, length_acx_eq hu hg C X hX]

end ExactLength

end GrothendieckAndLength

/-! ### 4. Joint complex $\mathfrak{sl}_2$ intended-domain witness -/

section Sl2Witness

/-- Concrete intended-domain witness for complex $\mathfrak{sl}_2$ (`g = X`, `u = sl2Potential`,
`C = 1`, `X = {1}`): `(sl2Potential + 1).roots = {1, -2}`, `A_1({1})` has exact length `2`, simple
socle `A_1({-2})`, 3-dimensional simple quotient `L(1)`, and satisfies
`[A_1({1})] = [A_1({-2})] + [L(1)]` in `TauCeti.AbelianK0 (FGModuleCat (SmithAlgebra ℂ X))`. -/
theorem sl2_compositionSeries_witness :
    ∃ (hX : ({(1 : ℂ)} : Multiset ℂ) ≤ (sl2Potential + Polynomial.C (1 : ℂ)).roots)
      (hXstar : ({(-2 : ℂ)} : Multiset ℂ) ≤ (sl2Potential + Polynomial.C (1 : ℂ)).roots),
      (sl2Potential + Polynomial.C (1 : ℂ)).roots = {(1 : ℂ), (-2 : ℂ)} ∧
      ell sl2Potential 1 {(1 : ℂ)} = 1 ∧
      acxSocleRoots sl2Potential 1 {(1 : ℂ)} = {(-2 : ℂ)} ∧
      phiCount sl2Potential 1 {(1 : ℂ)} (1 : ℂ) = 1 ∧
      phiCount sl2Potential 1 {(1 : ℂ)} (-2 : ℂ) = 0 ∧
      Module.length (SmithAlgebra ℂ Polynomial.X)
        (ACX delta_sl2Potential Polynomial.X_ne_zero 1 {(1 : ℂ)} hX) = 2 ∧
      Nonempty (TauCeti.socle (SmithAlgebra ℂ Polynomial.X)
          (ACX delta_sl2Potential Polynomial.X_ne_zero 1 {(1 : ℂ)} hX) ≃ₗ[SmithAlgebra ℂ
            Polynomial.X]
        ACX delta_sl2Potential Polynomial.X_ne_zero 1 {(-2 : ℂ)} hXstar) ∧
      Module.finrank ℂ (SimpleQuotient ℂ Polynomial.X (1 : ℂ)) = 3 ∧
      TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra ℂ Polynomial.X)
          (ACX delta_sl2Potential Polynomial.X_ne_zero 1 {(1 : ℂ)} hX)) =
        TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra ℂ Polynomial.X)
          (ACX delta_sl2Potential Polynomial.X_ne_zero 1 {(-2 : ℂ)} hXstar)) +
        TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra ℂ Polynomial.X)
          (SimpleQuotient ℂ Polynomial.X (1 : ℂ))) := by
  classical
  have hsl2_eq : sl2Potential =
      Polynomial.C (-(1 / 2 : ℂ)) * (Polynomial.X * (Polynomial.X + 1)) := by
    rw [sl2Potential_eq_potential]
    symm
    refine eq_potential ℂ ?_ (by simp)
    rw [delta_apply, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.mul_comp,
      Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
    have h2 : Polynomial.C (-(1 / 2 : ℂ)) * (-2) = 1 := by
      rw [← map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 2, ← map_neg, ← map_mul]; norm_num
    linear_combination Polynomial.X * h2
  have hfac : sl2Potential + Polynomial.C (1 : ℂ) =
      Polynomial.C (-(1 / 2 : ℂ)) *
        ((Polynomial.X - Polynomial.C (1 : ℂ)) * (Polynomial.X - Polynomial.C (-2 : ℂ))) := by
    rw [hsl2_eq]
    have h2 : Polynomial.C (-(1 / 2 : ℂ)) * (-2) = 1 := by
      rw [← map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 2, ← map_neg, ← map_mul]; norm_num
    simp only [map_one, map_neg, map_ofNat] at h2 ⊢
    linear_combination -h2
  have hroots : (sl2Potential + Polynomial.C (1 : ℂ)).roots = {(1 : ℂ), (-2 : ℂ)} := by
    rw [hfac, Polynomial.roots_C_mul _ (by norm_num),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hX : ({(1 : ℂ)} : Multiset ℂ) ≤ (sl2Potential + Polynomial.C (1 : ℂ)).roots := by
    rw [hroots]; exact Multiset.singleton_le.mpr (by simp)
  have hXstar : ({(-2 : ℂ)} : Multiset ℂ) ≤ (sl2Potential + Polynomial.C (1 : ℂ)).roots := by
    rw [hroots]; exact Multiset.singleton_le.mpr (by simp)
  have hrc : rootsComplement sl2Potential 1 {(1 : ℂ)} = {(-2 : ℂ)} := by
    rw [rootsComplement_def, hroots]
    change (1 : ℂ) ::ₘ {(-2 : ℂ)} - {(1 : ℂ)} = {(-2 : ℂ)}
    rw [← Multiset.singleton_add, add_tsub_cancel_left]
  have hlt_neg2_1 : intShiftLT (-2 : ℂ) (1 : ℂ) := ⟨3, by omega, by norm_num⟩
  have hnot_1_neg2 : ¬ intShiftLT (1 : ℂ) (-2 : ℂ) := by
    rintro ⟨n, hn1, hn⟩
    have hcast : ((n + 3 : ℕ) : ℂ) = 0 := by push_cast; linear_combination -hn
    have := Nat.cast_eq_zero.mp hcast; omega
  have hnot_le_1_neg2 : ¬ intShiftLE (1 : ℂ) (-2 : ℂ) := by
    rintro ⟨n, hn⟩
    have hcast : ((n + 3 : ℕ) : ℂ) = 0 := by push_cast; linear_combination -hn
    have := Nat.cast_eq_zero.mp hcast; omega
  have hell : ell sl2Potential 1 {(1 : ℂ)} = 1 := by
    rw [ell_def, hrc, Multiset.map_singleton, Multiset.sum_singleton, multisetFilterLT_def,
      Multiset.filter_singleton]; simp only [hlt_neg2_1, ↓reduceIte, Multiset.card_singleton]
  have hrc_star : rootsComplement sl2Potential 1 {(-2 : ℂ)} = {(1 : ℂ)} := by
    rw [rootsComplement_def, hroots]
    change (1 : ℂ) ::ₘ {(-2 : ℂ)} - {(-2 : ℂ)} = {(1 : ℂ)}
    rw [← Multiset.singleton_add, add_comm, add_tsub_cancel_left]
  have hell_star : ell sl2Potential 1 {(-2 : ℂ)} = 0 := by
    rw [ell_eq_zero_iff, hrc_star]
    intro α hα β hβ
    rw [Multiset.mem_singleton] at hα hβ; subst hα hβ
    exact hnot_1_neg2
  have hstar_eq : acxSocleRoots sl2Potential 1 {(1 : ℂ)} = {(-2 : ℂ)} := by
    symm
    refine eq_acxSocleRoots_of_ell_eq_zero sl2Potential 1 hX hXstar hell_star fun a ↦ ?_
    rw [multisetCosetFilter_def, multisetCosetFilter_def, Multiset.filter_singleton,
      Multiset.filter_singleton]
    have hsame : sameIntShiftCoset (-2 : ℂ) (1 : ℂ) := ⟨3, by norm_num⟩
    have hiff : sameIntShiftCoset a (-2 : ℂ) ↔ sameIntShiftCoset a (1 : ℂ) :=
      ⟨fun h ↦ equivalence_sameIntShiftCoset.trans h hsame,
        fun h ↦ equivalence_sameIntShiftCoset.trans h (equivalence_sameIntShiftCoset.symm hsame)⟩
    by_cases ha : sameIntShiftCoset a (-2 : ℂ)
    · simp only [ha, hiff.mp ha, ↓reduceIte, Multiset.card_singleton]
    · simp only [ha, mt hiff.mpr ha, ↓reduceIte, Multiset.empty_eq_zero, Multiset.card_zero]
  have hphi1 : phiCount sl2Potential 1 {(1 : ℂ)} (1 : ℂ) = 1 := by
    rw [phiCount_def, hrc, multisetFilterLT_def, multisetFilterGE_def,
      Multiset.filter_singleton, Multiset.filter_singleton]
    simp only [hlt_neg2_1, intShiftLE_refl, ↓reduceIte, Multiset.card_singleton, min_self]
  have hphi_neg2 : phiCount sl2Potential 1 {(1 : ℂ)} (-2 : ℂ) = 0 := by
    rw [phiCount_def, hrc, multisetFilterLT_def, Multiset.filter_singleton]
    simp only [intShiftLT_irrefl, ↓reduceIte, Multiset.empty_eq_zero, Multiset.card_zero,
      Nat.zero_min]
  have hfinset : rootSupport sl2Potential (1 : ℂ) = {(1 : ℂ), (-2 : ℂ)} := by
    rw [rootSupport_def, hroots]; ext x; simp
  have hne12 : (1 : ℂ) ≠ (-2 : ℂ) := by norm_num
  have hlen : Module.length (SmithAlgebra ℂ Polynomial.X)
      (ACX delta_sl2Potential Polynomial.X_ne_zero 1 {(1 : ℂ)} hX) = 2 := by
    rw [length_acx_eq delta_sl2Potential Polynomial.X_ne_zero 1 {(1 : ℂ)} hX, hfinset,
      Finset.sum_pair hne12, hphi1, hphi_neg2]
    norm_num
  have hsoc : Nonempty (TauCeti.socle (SmithAlgebra ℂ Polynomial.X)
      (ACX delta_sl2Potential Polynomial.X_ne_zero 1 {(1 : ℂ)} hX) ≃ₗ[SmithAlgebra ℂ Polynomial.X]
      ACX delta_sl2Potential Polynomial.X_ne_zero 1 {(-2 : ℂ)} hXstar) :=
    ⟨(socle_acx_equiv delta_sl2Potential Polynomial.X_ne_zero 1 {(1 : ℂ)} hX).trans
      (acxEquivOfEq delta_sl2Potential Polynomial.X_ne_zero 1
        (acxSocleRoots_le sl2Potential 1 hX) hXstar hstar_eq)⟩
  have hk0 : TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra ℂ Polynomial.X)
        (ACX delta_sl2Potential Polynomial.X_ne_zero 1 {(1 : ℂ)} hX)) =
      TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra ℂ Polynomial.X)
        (ACX delta_sl2Potential Polynomial.X_ne_zero 1 {(-2 : ℂ)} hXstar)) +
      TauCeti.AbelianK0.of (FGModuleCat.of (SmithAlgebra ℂ Polynomial.X)
        (SimpleQuotient ℂ Polynomial.X (1 : ℂ))) := by
    rw [acx_abelianK0_eq delta_sl2Potential Polynomial.X_ne_zero 1 {(1 : ℂ)} hX, hfinset,
      Finset.sum_pair hne12, hphi1, hphi_neg2, one_nsmul, zero_nsmul, add_zero,
      TauCeti.AbelianK0.of_congr (acxEquivOfEq delta_sl2Potential Polynomial.X_ne_zero 1
        (acxSocleRoots_le sl2Potential 1 hX) hXstar hstar_eq).toFGModuleCatIso]
  exact ⟨hX, hXstar, hroots, hell, hstar_eq, hphi1, hphi_neg2, hlen, hsoc,
    finrank_simpleQuotient_sl2_one, hk0⟩

end Sl2Witness

end Papers.arxiv_2308_07881
