module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gangyong Lee, "The rational hull of
   modules", arXiv:2309.12621, https://arxiv.org/abs/2309.12621v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Localization.MaximalQuotient.RationalHull
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.Tactic.TFAE

/-!
# Rational Hull of Modules: Preliminaries, Dense Extensions, and Endomorphisms

This module formalizes Section 1 (`lines 73–146`) and Section 2 part 1 (`lines 158–367`) of
Gangyong Lee, *The rational hull of modules* (`arXiv:2309.12621`), covering residual right ideals,
annihilators, dense and relatively dense submodules, maximal dense extensions, characterizations of
$\widetilde{E}(M)$ and $Q(R) = \widetilde{E}(R_R)$, rationally complete modules, unique
extensions from relatively dense submodules, and the endomorphism-ring embedding
$\mathrm{End}_R(M) \hookrightarrow \mathrm{End}_R(\widetilde{E}(M))$.

## Main declarations

- **Preliminaries**: `colonIdeal`, `leftAnnihilatorSubmodule`, `rightAnnihilatorIdeal`,
  `leftAnnihilatorHom`, `rationalHullSubmodule_eq_leftAnnihilatorSubmodule`, `dense_tfae`,
  `dense_inf`, `dense_inf_iff`, `dense_iff_of_le`, `dense_comap_iff_le_rationalHullSubmodule`,
  `mem_rationalHullSubmodule_iff_forall_eq_on_range`,
  `mem_rationalHullSubmodule_iff_forall_ne_zero_mul`,
  `mem_rationalHullSubmodule_iff_forall_colonIdeal`.
- **Maximal dense extensions & relative density**: `IsMaximalDenseExtension`,
  `IsMinimalRationallyCompleteEssential`, `racom_tfae`, `IsRelDenseRight`, `relDense_tfae`,
  `mem_rationalHullSubmodule_iff_isRelDense_colonIdeal`, `isRelDense_iff_colonIdeal`,
  `isRelDense_self_iff_isDenseSubmodule`, `isRelDense_iff_forall_ker_hom_eq_zero`,
  `isRelDense_iff_leftAnnihilatorHom_eq_bot`, `isRelDense_rightIdeal_iff_forall_ann_eq_zero`,
  `isRelDense_rightIdeal_iff_leftAnnihilator_eq_bot`,
  `forall_ann_twoSidedIdeal_eq_zero_iff_injectiveHull`,
  `leftAnnihilator_twoSidedIdeal_eq_bot_iff_injectiveHull`, `isDenseSubmodule_twoSidedIdeal_iff`,
  and the `mem_rationalHullSubmodule_iff_*` / `mem_rationalHullSubmodule_self_iff_*` families.
- **Rationally complete modules & endomorphism embedding**: `rationallyComplete_tfae`,
  `isRationallyComplete_iff_forall_existsUnique_extension_right`,
  `existsUnique_extension_rationalHull_and_dense`, `existsUnique_extension_of_isRationallyComplete`,
  `endToRationalHull_injective`, `endToRationalHullRangeEquiv`.

## Source correspondence

- `main.tex`, Section 1 (lines 73–146) & Section 2 (158–367):
  - Preliminaries (81–116): `colonIdeal`, `leftAnnihilatorSubmodule`, `rightAnnihilatorIdeal`,
    `leftAnnihilatorHom`, `rationalHullSubmodule_eq_leftAnnihilatorSubmodule`.
  - Prop 1.1 (`\label{pro138}`, 122–128): `dense_tfae`.
  - Prop 1.2 (`\label{pro87}`, 130–135): `dense_inf`, `dense_inf_iff`, `dense_iff_of_le`.
  - Prop 1.3 (`\label{pro137}`, 136–138): `dense_comap_iff_le_rationalHullSubmodule`.
  - Prop 1.4 (`\label{rationalhull}`, 141–146):
    `mem_rationalHullSubmodule_iff_forall_eq_on_range`,
    `mem_rationalHullSubmodule_iff_forall_ne_zero_mul`,
    `mem_rationalHullSubmodule_iff_forall_colonIdeal`.
  - Thm 2.1 (`\label{racom}`, 161–180): `IsMaximalDenseExtension`,
    `IsMinimalRationallyCompleteEssential`, `racom_tfae`.
  - Thm 2.3 (`\label{char}`, 195–205): `mem_rationalHullSubmodule_iff_isRelDense_colonIdeal`.
  - Def 2.4 (`\label{redense}`, 212–213): `IsRelDenseRight`, `isRelDense_iff_colonIdeal`,
    `isRelDense_self_iff_isDenseSubmodule`.
  - Prop 2.5 (`\label{ndense}`, 218–238): `relDense_tfae`.
  - Prop 2.6 (`\label{rmdr2}`, 241–254): `isRelDense_iff_forall_ker_hom_eq_zero`,
    `isRelDense_iff_leftAnnihilatorHom_eq_bot`.
  - Cor 2.7 (`\label{rmdr}`, 258–259): `isRelDense_rightIdeal_iff_forall_ann_eq_zero`,
    `isRelDense_rightIdeal_iff_leftAnnihilator_eq_bot`.
  - Prop 2.8 (`\label{rmdr3}`, 261–266): `forall_ann_twoSidedIdeal_eq_zero_iff_injectiveHull`,
    `leftAnnihilator_twoSidedIdeal_eq_bot_iff_injectiveHull`.
  - Cor 2.9 (`\label{rmdr4}`, 269–272): `isDenseSubmodule_twoSidedIdeal_iff`.
  - Cor 2.10 (`\label{char2}`, 277–285):
    `mem_rationalHullSubmodule_iff_leftAnnihilator_colonIdeal_eq_bot`,
    `mem_rationalHullSubmodule_iff_forall_ann_colonIdeal_eq_bot`,
    `mem_rationalHullSubmodule_iff_subsingleton_quotient_colonIdeal`.
  - Thm 2.11 (289–296): `isDenseSubmodule_rightIdeal_iff_leftAnnihilator_eq_bot`,
    `mem_rationalHullSubmodule_self_iff_isDenseSubmodule_colonIdeal`,
    `mem_rationalHullSubmodule_self_iff_leftAnnihilator_colonIdeal_eq_bot`,
    `mem_rationalHullSubmodule_self_iff_subsingleton_quotient_colonIdeal`.
  - Thm 2.12 (`\label{rationally complete}`, 301–312): `rationallyComplete_tfae`,
    `isRationallyComplete_iff_forall_existsUnique_extension_right`.
  - Prop 2.13 (`\label{relationship3}`, 320–341): `existsUnique_extension_rationalHull_and_dense`.
  - Cor 2.14 (344): `existsUnique_extension_of_isRationallyComplete`.
  - Thm 2.15 (`\label{relationship}`, 353–366): `endToRationalHull_injective`,
    `endToRationalHullRangeEquiv`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_12621

open PaperLib

universe u v w

/-! ### 1. Residual Ideals, Annihilators, and Dense Submodules -/

section Preliminaries

/-- The residual right ideal $m^{-1} N = \{r \in R \mid m r \in N\}$ of $m \in M$ into
$N \le M$, realized as a submodule of $R^{\mathrm{op}}$. -/
def colonIdeal {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M]
    (N : Submodule Rᵐᵒᵖ M) (m : M) : Submodule Rᵐᵒᵖ Rᵐᵒᵖ :=
  N.comap (LinearMap.toSpanSingleton Rᵐᵒᵖ M m)

/-- Definitional unfolding of `colonIdeal`. -/
theorem colonIdeal_def {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M]
    (N : Submodule Rᵐᵒᵖ M) (m : M) :
    colonIdeal N m = N.comap (LinearMap.toSpanSingleton Rᵐᵒᵖ M m) := rfl

/-- Membership characterization for `colonIdeal`. -/
@[simp, grind =]
theorem mem_colonIdeal_iff {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M]
    [Module Rᵐᵒᵖ M] {N : Submodule Rᵐᵒᵖ M} {m : M} {r : Rᵐᵒᵖ} :
    r ∈ colonIdeal N m ↔ r • m ∈ N := Iff.rfl

/-- The left annihilator $\{m \in M \mid \forall s \in I, s \bullet m = 0\}$ of a subset
$I \subseteq S$ inside an $(A, S)$-bimodule $M$, bundled as an $A$-submodule of $M$. -/
def leftAnnihilatorSubmodule (A : Type*) {S M : Type*} [Semiring A] [Semiring S]
    [AddCommMonoid M] [Module A M] [Module S M] [SMulCommClass A S M] (I : Set S) :
    Submodule A M where
  carrier := {m : M | ∀ s ∈ I, s • m = 0}
  zero_mem' _ _ := smul_zero _
  add_mem' hx hy s hs := by rw [smul_add, hx s hs, hy s hs, add_zero]
  smul_mem' a _ hx s hs := by rw [← smul_comm a s, hx s hs, smul_zero]

/-- Definitional unfolding of `leftAnnihilatorSubmodule`. -/
theorem leftAnnihilatorSubmodule_def (A : Type*) {S M : Type*} [Semiring A] [Semiring S]
    [AddCommMonoid M] [Module A M] [Module S M] [SMulCommClass A S M] (I : Set S) :
    ((leftAnnihilatorSubmodule A I : Submodule A M) : Set M) = {m : M | ∀ s ∈ I, s • m = 0} := rfl

/-- Membership characterization for `leftAnnihilatorSubmodule`. -/
@[simp, grind =]
theorem mem_leftAnnihilatorSubmodule_iff (A : Type*) {S M : Type*} [Semiring A] [Semiring S]
    [AddCommMonoid M] [Module A M] [Module S M] [SMulCommClass A S M] {I : Set S} {m : M} :
    m ∈ leftAnnihilatorSubmodule A I ↔ ∀ s ∈ I, s • m = 0 := Iff.rfl

/-- Vanishing characterization of `leftAnnihilatorSubmodule`. -/
theorem leftAnnihilatorSubmodule_eq_bot_iff (A : Type*) {S M : Type*} [Semiring A] [Semiring S]
    [AddCommMonoid M] [Module A M] [Module S M] [SMulCommClass A S M] {I : Set S} :
    (leftAnnihilatorSubmodule A I : Submodule A M) = ⊥ ↔
      ∀ m : M, (∀ s ∈ I, s • m = 0) → m = 0 := by rw [Submodule.eq_bot_iff]; rfl

/-- The left annihilator of `Set.univ` is `⊥`. -/
@[simp]
theorem leftAnnihilatorSubmodule_univ (A : Type*) {S M : Type*} [Semiring A] [Semiring S]
    [AddCommMonoid M] [Module A M] [Module S M] [SMulCommClass A S M] :
    (leftAnnihilatorSubmodule A (Set.univ : Set S) : Submodule A M) = ⊥ :=
  (leftAnnihilatorSubmodule_eq_bot_iff A).mpr fun m hm ↦ by
    simpa using hm (1 : S) (Set.mem_univ (1 : S))

/-- The right annihilator $\{r \in R^{\mathrm{op}} \mid \forall n \in N, r \bullet n = 0\}$ of a
subset $N \subseteq M$, bundled as a right ideal of $R$ (`Submodule Rᵐᵒᵖ Rᵐᵒᵖ`). -/
def rightAnnihilatorIdeal (R : Type u) {M : Type v} [Semiring R] [AddCommMonoid M]
    [Module Rᵐᵒᵖ M] (N : Set M) : Submodule Rᵐᵒᵖ Rᵐᵒᵖ where
  carrier := {r : Rᵐᵒᵖ | ∀ n ∈ N, r • n = 0}
  zero_mem' _ _ := zero_smul Rᵐᵒᵖ _
  add_mem' hx hy n hn := by rw [add_smul, hx n hn, hy n hn, add_zero]
  smul_mem' a _ hx n hn := by rw [smul_eq_mul, mul_smul, hx n hn, smul_zero]

/-- Definitional unfolding of `rightAnnihilatorIdeal`. -/
theorem rightAnnihilatorIdeal_def (R : Type u) {M : Type v} [Semiring R] [AddCommMonoid M]
    [Module Rᵐᵒᵖ M] (N : Set M) :
    ((rightAnnihilatorIdeal R N : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) : Set Rᵐᵒᵖ) =
      {r : Rᵐᵒᵖ | ∀ n ∈ N, r • n = 0} := rfl

/-- Membership characterization for `rightAnnihilatorIdeal`. -/
@[simp, grind =]
theorem mem_rightAnnihilatorIdeal_iff (R : Type u) {M : Type v} [Semiring R] [AddCommMonoid M]
    [Module Rᵐᵒᵖ M] {N : Set M} {r : Rᵐᵒᵖ} :
    r ∈ rightAnnihilatorIdeal R N ↔ ∀ n ∈ N, r • n = 0 := Iff.rfl

/-- For $\overline{x} \in M / N$, the right annihilator of $\{\overline{x}\}$ equals $x^{-1} N$. -/
theorem rightAnnihilatorIdeal_singleton_mkQ {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (N : Submodule Rᵐᵒᵖ M) (x : M) :
    rightAnnihilatorIdeal R ({N.mkQ x} : Set (M ⧸ N)) = colonIdeal N x := by
  ext r
  simp only [mem_rightAnnihilatorIdeal_iff, Set.mem_singleton_iff, forall_eq, mem_colonIdeal_iff]
  change r • N.mkQ x = 0 ↔ r • x ∈ N
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- The left annihilator $\mathbf{l}_H(N) = \{\varphi \in \mathrm{Hom}_R(M, E) \mid
N \subseteq \ker\varphi\}$ of a submodule $N \le M$ in $H = \mathrm{Hom}_R(M, E)$. -/
def leftAnnihilatorHom {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M]
    [Module Rᵐᵒᵖ M] (N : Submodule Rᵐᵒᵖ M) (E : Type w) [AddCommGroup E] [Module Rᵐᵒᵖ E] :
    Submodule ℤ (M →ₗ[Rᵐᵒᵖ] E) where
  carrier := {φ : M →ₗ[Rᵐᵒᵖ] E | N ≤ LinearMap.ker φ}
  zero_mem' _ _ := rfl
  add_mem' hφ hψ n hn := by simp [LinearMap.mem_ker.mp (hφ hn), LinearMap.mem_ker.mp (hψ hn)]
  smul_mem' k _ hφ n hn := by simp [LinearMap.mem_ker.mp (hφ hn)]

/-- Definitional unfolding of `leftAnnihilatorHom`. -/
theorem leftAnnihilatorHom_def {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M]
    [Module Rᵐᵒᵖ M] (N : Submodule Rᵐᵒᵖ M) (E : Type w) [AddCommGroup E] [Module Rᵐᵒᵖ E] :
    ((leftAnnihilatorHom N E : Submodule ℤ (M →ₗ[Rᵐᵒᵖ] E)) : Set (M →ₗ[Rᵐᵒᵖ] E)) =
      {φ : M →ₗ[Rᵐᵒᵖ] E | N ≤ LinearMap.ker φ} := rfl

/-- Membership characterization for `leftAnnihilatorHom`. -/
@[simp, grind =]
theorem mem_leftAnnihilatorHom_iff {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M]
    [Module Rᵐᵒᵖ M] {N : Submodule Rᵐᵒᵖ M} {E : Type w} [AddCommGroup E] [Module Rᵐᵒᵖ E]
    {φ : M →ₗ[Rᵐᵒᵖ] E} : φ ∈ leftAnnihilatorHom N E ↔ N ≤ LinearMap.ker φ := Iff.rfl

/-- Vanishing characterization of `leftAnnihilatorHom`. -/
theorem leftAnnihilatorHom_eq_bot_iff {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M]
    [Module Rᵐᵒᵖ M] {N : Submodule Rᵐᵒᵖ M} {E : Type w} [AddCommGroup E] [Module Rᵐᵒᵖ E] :
    leftAnnihilatorHom N E = ⊥ ↔ ∀ φ : M →ₗ[Rᵐᵒᵖ] E, N ≤ LinearMap.ker φ → φ = 0 := by
  rw [Submodule.eq_bot_iff]; rfl

/-- Realization of the rational hull $\widetilde{E}(M)$ as the double annihilator
$\mathbf{r}_{E(M)}(\mathbf{l}_T(M))$ for $T = \mathrm{End}_R(E(M))$. -/
theorem rationalHullSubmodule_eq_leftAnnihilatorSubmodule {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] :
    Module.rationalHullSubmodule Rᵐᵒᵖ M = leftAnnihilatorSubmodule Rᵐᵒᵖ (leftAnnihilatorHom
      (LinearMap.range (Module.injectiveHullEmbed Rᵐᵒᵖ M)) (Module.InjectiveHull Rᵐᵒᵖ M) :
        Set (Module.End Rᵐᵒᵖ (Module.InjectiveHull Rᵐᵒᵖ M))) := by
  ext x; rw [Module.mem_rationalHullSubmodule_iff, mem_leftAnnihilatorSubmodule_iff]
  exact ⟨fun h ϑ hϑ ↦ h ϑ (mem_leftAnnihilatorHom_iff.mp hϑ),
    fun h ϑ hϑ ↦ h ϑ (mem_leftAnnihilatorHom_iff.mpr hϑ)⟩

end Preliminaries

section SectionOneProps

/-- Homological and subquotient characterizations of dense submodules of a right $R$-module. -/
theorem dense_tfae {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [Small.{v} Rᵐᵒᵖ] (N : Submodule Rᵐᵒᵖ M) :
    [ N.IsDenseSubmodule,
      Subsingleton ((M ⧸ N) →ₗ[Rᵐᵒᵖ] Module.InjectiveHull Rᵐᵒᵖ M),
      ∀ P : Submodule Rᵐᵒᵖ M, N ≤ P →
        Subsingleton ((P ⧸ N.comap P.subtype) →ₗ[Rᵐᵒᵖ] M) ].TFAE := by
  tfae_have 1 ↔ 2 := Submodule.isDenseSubmodule_iff_subsingleton_quotient_hom
  tfae_have 1 ↔ 3 := Submodule.isDenseSubmodule_iff_forall_subsingleton_quotient_hom
  tfae_finish

/-- The intersection of two dense submodules is dense. -/
theorem dense_inf {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M]
    {L N : Submodule Rᵐᵒᵖ M} (hL : L.IsDenseSubmodule) (hN : N.IsDenseSubmodule) :
    (L ⊓ N).IsDenseSubmodule := hL.inf hN

/-- A binary intersection of submodules is dense if and only if both factors are dense. -/
theorem dense_inf_iff {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M]
    {L N : Submodule Rᵐᵒᵖ M} :
    (L ⊓ N).IsDenseSubmodule ↔ L.IsDenseSubmodule ∧ N.IsDenseSubmodule :=
  Submodule.isDenseSubmodule_inf_iff

/-- Transitivity of dense submodules: for $L \le V \le M$, $L$ is dense in $M$ if and only if
$L$ is dense in $V$ and $V$ is dense in $M$. -/
theorem dense_iff_of_le {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M]
    {L V : Submodule Rᵐᵒᵖ M} (hLV : L ≤ V) :
    L.IsDenseSubmodule ↔ (L.comap V.subtype).IsDenseSubmodule ∧ V.IsDenseSubmodule :=
  Submodule.isDenseSubmodule_iff_of_le hLV

/-- Maximal dense extension characterization of $\widetilde{E}(M)$ inside $E(M)$. -/
theorem dense_comap_iff_le_rationalHullSubmodule {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ]
    {V : Submodule Rᵐᵒᵖ (Module.InjectiveHull Rᵐᵒᵖ M)}
    (hV : LinearMap.range (Module.injectiveHullEmbed Rᵐᵒᵖ M) ≤ V) :
    ((LinearMap.range (Module.injectiveHullEmbed Rᵐᵒᵖ M)).comap V.subtype).IsDenseSubmodule ↔
      V ≤ Module.rationalHullSubmodule Rᵐᵒᵖ M :=
  Module.isDenseSubmodule_comap_iff_le_rationalHullSubmodule hV

/-- Fixed-point characterization of $\widetilde{E}(M)$ via endomorphisms of $E(M)$ fixing $M$. -/
theorem mem_rationalHullSubmodule_iff_forall_eq_on_range {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] {x : Module.InjectiveHull Rᵐᵒᵖ M} :
    x ∈ Module.rationalHullSubmodule Rᵐᵒᵖ M ↔
      ∀ ϑ : Module.End Rᵐᵒᵖ (Module.InjectiveHull Rᵐᵒᵖ M),
        (∀ m : M, ϑ (Module.injectiveHullEmbed Rᵐᵒᵖ M m) = Module.injectiveHullEmbed Rᵐᵒᵖ M m) →
          ϑ x = x := by
  rw [Module.mem_rationalHullSubmodule_iff_forall_comp_eq]
  simp only [LinearMap.ext_iff, LinearMap.comp_apply]

/-- Residual elementwise characterization of $\widetilde{E}(M)$ over $R$. -/
theorem mem_rationalHullSubmodule_iff_forall_ne_zero_mul {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] {x : Module.InjectiveHull Rᵐᵒᵖ M} :
    x ∈ Module.rationalHullSubmodule Rᵐᵒᵖ M ↔
      ∀ y : Module.InjectiveHull Rᵐᵒᵖ M, y ≠ 0 →
        ∃ r : R, MulOpposite.op r • x ∈ LinearMap.range (Module.injectiveHullEmbed Rᵐᵒᵖ M) ∧
          MulOpposite.op r • y ≠ 0 := by
  rw [Module.mem_rationalHullSubmodule_iff_forall_exists_smul]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨a, hax, hay⟩ := h y hy; exact ⟨a.unop, by simpa using hax, by simpa using hay⟩
  · obtain ⟨r, hrx, hry⟩ := h y hy; exact ⟨MulOpposite.op r, hrx, hry⟩

/-- Residual-ideal characterization of $\widetilde{E}(M)$ using $x^{-1} M$. -/
theorem mem_rationalHullSubmodule_iff_forall_colonIdeal {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] {x : Module.InjectiveHull Rᵐᵒᵖ M} :
    x ∈ Module.rationalHullSubmodule Rᵐᵒᵖ M ↔ ∀ y : Module.InjectiveHull Rᵐᵒᵖ M, y ≠ 0 →
      ∃ r ∈ colonIdeal (LinearMap.range (Module.injectiveHullEmbed Rᵐᵒᵖ M)) x, r • y ≠ 0 := by
  rw [Module.mem_rationalHullSubmodule_iff_forall_exists_smul]; simp only [mem_colonIdeal_iff]

end SectionOneProps

/-! ### 2. Maximal Dense Extensions and Rationally Complete Modules -/

section SectionTwoRacom

/-- A linear map $f : M \to F$ is a **maximal dense extension** if $\mathrm{im}(f)$ is dense in
$F$ and every injective $R$-linear map $g : F \to G$ (in the universe of $F$) such that
$\mathrm{im}(g \circ f)$ is dense in $G$ is surjective. -/
def IsMaximalDenseExtension {R : Type v} {M : Type w} {F : Type u} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup F] [Module Rᵐᵒᵖ F] (f : M →ₗ[Rᵐᵒᵖ] F) : Prop :=
  (LinearMap.range f).IsDenseSubmodule ∧ ∀ (G : Type u) [AddCommGroup G] [Module Rᵐᵒᵖ G]
    (g : F →ₗ[Rᵐᵒᵖ] G), Function.Injective g → (LinearMap.range (g ∘ₗ f)).IsDenseSubmodule →
      Function.Surjective g

/-- Definitional unfolding of `IsMaximalDenseExtension`. -/
theorem isMaximalDenseExtension_def {R : Type v} {M : Type w} {F : Type u} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup F] [Module Rᵐᵒᵖ F] (f : M →ₗ[Rᵐᵒᵖ] F) :
    IsMaximalDenseExtension f = ((LinearMap.range f).IsDenseSubmodule ∧ ∀ (G : Type u)
      [AddCommGroup G] [Module Rᵐᵒᵖ G] (g : F →ₗ[Rᵐᵒᵖ] G), Function.Injective g →
        (LinearMap.range (g ∘ₗ f)).IsDenseSubmodule → Function.Surjective g) := rfl

/-- Characterization of `IsMaximalDenseExtension`. -/
@[simp, grind =]
theorem isMaximalDenseExtension_iff {R : Type v} {M : Type w} {F : Type u} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup F] [Module Rᵐᵒᵖ F] {f : M →ₗ[Rᵐᵒᵖ] F} :
    IsMaximalDenseExtension f ↔ (LinearMap.range f).IsDenseSubmodule ∧ ∀ (G : Type u)
      [AddCommGroup G] [Module Rᵐᵒᵖ G] (g : F →ₗ[Rᵐᵒᵖ] G), Function.Injective g →
        (LinearMap.range (g ∘ₗ f)).IsDenseSubmodule → Function.Surjective g := Iff.rfl

/-- A linear map $f : M \to F$ is a **minimal rationally complete essential extension** if $F$ is
rationally complete, $\mathrm{im}(f)$ is essential in $F$, and every rationally complete
submodule $F' \le F$ containing $\mathrm{im}(f)$ equals $\top$. -/
def IsMinimalRationallyCompleteEssential {R : Type v} {M : Type w} {F : Type u} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup F] [Module Rᵐᵒᵖ F] (f : M →ₗ[Rᵐᵒᵖ] F) : Prop :=
  Module.IsRationallyComplete Rᵐᵒᵖ F ∧ TauCeti.IsEssential (LinearMap.range f) ∧
    ∀ F' : Submodule Rᵐᵒᵖ F, LinearMap.range f ≤ F' → Module.IsRationallyComplete Rᵐᵒᵖ F' → F' = ⊤

/-- Definitional unfolding of `IsMinimalRationallyCompleteEssential`. -/
theorem isMinimalRationallyCompleteEssential_def {R : Type v} {M : Type w} {F : Type u} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup F] [Module Rᵐᵒᵖ F] (f : M →ₗ[Rᵐᵒᵖ] F) :
    IsMinimalRationallyCompleteEssential f = (Module.IsRationallyComplete Rᵐᵒᵖ F ∧
      TauCeti.IsEssential (LinearMap.range f) ∧ ∀ F' : Submodule Rᵐᵒᵖ F,
        LinearMap.range f ≤ F' → Module.IsRationallyComplete Rᵐᵒᵖ F' → F' = ⊤) := rfl

/-- Characterization of `IsMinimalRationallyCompleteEssential`. -/
@[simp, grind =]
theorem isMinimalRationallyCompleteEssential_iff {R : Type v} {M : Type w} {F : Type u} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup F] [Module Rᵐᵒᵖ F] {f : M →ₗ[Rᵐᵒᵖ] F} :
    IsMinimalRationallyCompleteEssential f ↔ Module.IsRationallyComplete Rᵐᵒᵖ F ∧
      TauCeti.IsEssential (LinearMap.range f) ∧ ∀ F' : Submodule Rᵐᵒᵖ F,
        LinearMap.range f ≤ F' → Module.IsRationallyComplete Rᵐᵒᵖ F' → F' = ⊤ := Iff.rfl

private lemma isRelDense_of_isEssential_range {R : Type*} [Semiring R]
    {P M F : Type*} [AddCommMonoid P] [Module Rᵐᵒᵖ P] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [AddCommGroup F] [Module Rᵐᵒᵖ F] {N : Submodule Rᵐᵒᵖ P} (hN : N.IsRelDense M)
    {g : M →ₗ[Rᵐᵒᵖ] F} (hg : Function.Injective g)
    (hess : TauCeti.IsEssential (LinearMap.range g)) : N.IsRelDense F := by
  rw [Submodule.isRelDense_iff] at hN ⊢
  intro p y hy
  obtain ⟨b, ⟨m, hm⟩, hby0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hess y hy
  obtain ⟨a, habp, ham0⟩ := hN (b • p) m fun h0 ↦ hby0 (by rw [← hm, h0, map_zero])
  refine ⟨a * b, by rwa [mul_smul], fun h0 ↦ ham0 (hg ?_)⟩
  rw [mul_smul, ← hm, ← map_smul] at h0
  exact h0.trans (map_zero g).symm

/-- Equivalences characterizing the rational hull of a right $R$-module $M$ among injective
extensions $f : M \to F$: maximal dense extension, rationally complete dense extension, minimal
rationally complete essential extension, and $R$-linear equivalence with `Module.RationalHull`
under $M$. -/
theorem racom_tfae {R : Type v} [Ring R] {M F : Type u} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [AddCommGroup F] [Module Rᵐᵒᵖ F] [Small.{u} Rᵐᵒᵖ] {f : M →ₗ[Rᵐᵒᵖ] F}
    (hf : Function.Injective f) :
    [ IsMaximalDenseExtension f,
      Module.IsRationallyComplete Rᵐᵒᵖ F ∧ (LinearMap.range f).IsDenseSubmodule,
      IsMinimalRationallyCompleteEssential f,
      ∃ e : F ≃ₗ[Rᵐᵒᵖ] Module.RationalHull Rᵐᵒᵖ M,
        (e : F →ₗ[Rᵐᵒᵖ] Module.RationalHull Rᵐᵒᵖ M) ∘ₗ f =
          Module.rationalHullEmbed Rᵐᵒᵖ M ].TFAE := by
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨hden, hmax⟩ := isMaximalDenseExtension_iff.mp h
    refine ⟨(Module.isRationallyComplete_iff Rᵐᵒᵖ F).mpr fun {G} _ _ g hg hGden ↦ ?_, hden⟩
    have hle : LinearMap.range (g ∘ₗ f) ≤ LinearMap.range g := by
      rw [LinearMap.range_comp]; exact LinearMap.map_le_range
    refine hmax G g hg ((Submodule.isDenseSubmodule_iff_of_le hle).mpr ⟨?_, hGden⟩)
    let V := LinearMap.range g
    let e : F ≃ₗ[Rᵐᵒᵖ] V := LinearEquiv.ofInjective g hg
    have hmap : (LinearMap.range f).map (e : F →ₗ[Rᵐᵒᵖ] V) =
        (LinearMap.range (g ∘ₗ f)).comap V.subtype := by
      ext v
      obtain ⟨y, rfl⟩ := e.surjective v
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, EmbeddingLike.apply_eq_iff_eq,
        exists_eq_right, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range,
        LinearMap.comp_apply]
      exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by rw [hm]; rfl⟩, fun ⟨m, hm⟩ ↦ ⟨m, hg hm⟩⟩
    rw [← hmap, Submodule.isDenseSubmodule_map_equiv_iff e]
    exact hden
  tfae_have 2 → 3 := fun ⟨hrc, hden⟩ ↦ by
    refine isMinimalRationallyCompleteEssential_iff.mpr ⟨hrc, hden.isEssential, fun F' hle hF' ↦ ?_⟩
    have hF'den : F'.IsDenseSubmodule := ((Submodule.isDenseSubmodule_iff_of_le hle).mp hden).2
    have htop := LinearMap.range_eq_top.mpr
      (hF'.surjective_of_isDenseSubmodule_range F'.subtype F'.injective_subtype
        (by rwa [Submodule.range_subtype]))
    rwa [Submodule.range_subtype] at htop
  tfae_have 3 → 4 := fun h ↦ by
    obtain ⟨hFrc, hfess, hmin⟩ := isMinimalRationallyCompleteEssential_iff.mp h
    let j := Module.rationalHullEmbed Rᵐᵒᵖ M
    have hj_inj := Module.rationalHullEmbed_injective Rᵐᵒᵖ M
    have hj_relM : (LinearMap.range j).IsRelDense M :=
      (Submodule.isDenseSubmodule_iff_isRelDense_self.mp
        (Module.isDenseSubmodule_range_rationalHullEmbed Rᵐᵒᵖ M)).of_injective_right hj_inj
    have hj_relF : (LinearMap.range j).IsRelDense F :=
      isRelDense_of_isEssential_range hj_relM hf hfess
    let e₀ : M ≃ₗ[Rᵐᵒᵖ] LinearMap.range j := LinearEquiv.ofInjective j hj_inj
    let ρ := hj_relF.extensionOfIsRationallyComplete
      (f ∘ₗ (e₀.symm : LinearMap.range j →ₗ[Rᵐᵒᵖ] M))
    have hρj : ρ ∘ₗ j = f := by
      ext m
      have heval := hj_relF.extensionOfIsRationallyComplete_apply_coe
        (f ∘ₗ (e₀.symm : LinearMap.range j →ₗ[Rᵐᵒᵖ] M)) (e₀ m)
      change ρ (j m) = f m
      rw [show j m = (e₀ m).1 from rfl, heval, LinearMap.comp_apply, LinearEquiv.coe_coe,
        e₀.symm_apply_apply]
    have hρ_inj : Function.Injective ρ :=
      (Module.isEssential_range_rationalHullEmbed Rᵐᵒᵖ M).injective_of_injective_comp
        (hρj.symm ▸ hf)
    let F' := LinearMap.range ρ
    have hle : LinearMap.range f ≤ F' := fun _ ⟨m, hm⟩ ↦ ⟨j m, hm ▸ LinearMap.congr_fun hρj m⟩
    have hF'rc : Module.IsRationallyComplete Rᵐᵒᵖ F' :=
      (LinearEquiv.isRationallyComplete_iff (LinearEquiv.ofInjective ρ hρ_inj)).mp inferInstance
    let e_symm : Module.RationalHull Rᵐᵒᵖ M ≃ₗ[Rᵐᵒᵖ] F :=
      LinearEquiv.ofBijective ρ ⟨hρ_inj, LinearMap.range_eq_top.mp (hmin F' hle hF'rc)⟩
    refine ⟨e_symm.symm, LinearMap.ext fun m ↦ ?_⟩
    exact (e_symm.symm_apply_eq).mpr (LinearMap.congr_fun hρj m).symm
  tfae_have 4 → 1 := fun ⟨e, he⟩ ↦ by
    have hden : (LinearMap.range f).IsDenseSubmodule := by
      rw [← Submodule.isDenseSubmodule_map_equiv_iff e, ← LinearMap.range_comp, he]
      exact Module.isDenseSubmodule_range_rationalHullEmbed Rᵐᵒᵖ M
    have hFrc : Module.IsRationallyComplete Rᵐᵒᵖ F :=
      (LinearEquiv.isRationallyComplete_iff e).mpr inferInstance
    exact isMaximalDenseExtension_iff.mpr ⟨hden, fun G _ _ g hg hgf ↦
      hFrc.surjective_of_isDenseSubmodule_range g hg
        (hgf.mono fun _ ⟨m, hm⟩ ↦ ⟨f m, hm⟩)⟩
  tfae_finish

end SectionTwoRacom

/-! ### 3. Relative Density and Characterizations of `Ẽ(M)` and `Q(R)` -/

section SectionTwoRelDense

/-- Relative density of a submodule $N \le M$ to a right $R$-module $K$. -/
def IsRelDenseRight (K : Type*) {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module Rᵐᵒᵖ M] [AddCommMonoid K] [Module Rᵐᵒᵖ K] (N : Submodule Rᵐᵒᵖ M) : Prop :=
  N.IsRelDense K

/-- Definitional unfolding of `IsRelDenseRight`. -/
theorem isRelDenseRight_def (K : Type*) {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module Rᵐᵒᵖ M] [AddCommMonoid K] [Module Rᵐᵒᵖ K] (N : Submodule Rᵐᵒᵖ M) :
    IsRelDenseRight K N = N.IsRelDense K := rfl

/-- Characterization of `IsRelDenseRight`. -/
@[simp, grind =]
theorem isRelDenseRight_iff (K : Type*) {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module Rᵐᵒᵖ M] [AddCommMonoid K] [Module Rᵐᵒᵖ K] {N : Submodule Rᵐᵒᵖ M} :
    IsRelDenseRight K N ↔ N.IsRelDense K := Iff.rfl

/-- Characterization of relative density via residual right ideals: $N \le^{\mathrm{den}}_K M$ if
and only if for every $m \in M$ and $0 \ne x \in K$, $x \cdot m^{-1} N \ne 0$. -/
theorem isRelDense_iff_colonIdeal {R : Type u} {M : Type v} {K : Type w} [Semiring R]
    [AddCommMonoid M] [Module Rᵐᵒᵖ M] [AddCommMonoid K] [Module Rᵐᵒᵖ K] {N : Submodule Rᵐᵒᵖ M} :
    N.IsRelDense K ↔ ∀ m : M, ∀ x : K, x ≠ 0 → ∃ r ∈ colonIdeal N m, r • x ≠ 0 := by
  rw [Submodule.isRelDense_iff]; simp only [mem_colonIdeal_iff]

/-- A submodule $N \le M$ is $M$-dense in $M$ if and only if $N$ is dense in $M$. -/
theorem isRelDense_self_iff_isDenseSubmodule {R : Type u} {M : Type v} [Semiring R]
    [AddCommMonoid M] [Module Rᵐᵒᵖ M] {N : Submodule Rᵐᵒᵖ M} :
    N.IsRelDense M ↔ N.IsDenseSubmodule := Submodule.isDenseSubmodule_iff_isRelDense_self.symm

/-- Relative-density characterization of $\widetilde{E}(M)$: $x \in \widetilde{E}(M)$ if and
only if $x^{-1} M \le^{\mathrm{den}}_M R$. -/
theorem mem_rationalHullSubmodule_iff_isRelDense_colonIdeal {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] {x : Module.InjectiveHull Rᵐᵒᵖ M} :
    x ∈ Module.rationalHullSubmodule Rᵐᵒᵖ M ↔
      (colonIdeal (LinearMap.range (Module.injectiveHullEmbed Rᵐᵒᵖ M)) x).IsRelDense M := by
  rw [colonIdeal_def]; exact Module.mem_rationalHullSubmodule_iff_isRelDense_comap

/-- Homological and subquotient characterizations of relative density $N \le^{\mathrm{den}}_K M$. -/
theorem relDense_tfae {R : Type u} {M : Type v} {K : Type w} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup K] [Module Rᵐᵒᵖ K] [Small.{w} Rᵐᵒᵖ]
    (N : Submodule Rᵐᵒᵖ M) :
    [ N.IsRelDense K,
      Subsingleton ((M ⧸ N) →ₗ[Rᵐᵒᵖ] Module.InjectiveHull Rᵐᵒᵖ K),
      ∀ P : Submodule Rᵐᵒᵖ M, N ≤ P →
        Subsingleton ((P ⧸ N.comap P.subtype) →ₗ[Rᵐᵒᵖ] K) ].TFAE := by
  tfae_have 1 ↔ 2 := Submodule.isRelDense_iff_subsingleton_quotient_hom
  tfae_have 1 ↔ 3 := Submodule.isRelDense_iff_forall_subsingleton_quotient_hom
  tfae_finish

/-- Homological kernel characterization of relative density $N \le^{\mathrm{den}}_K M$. -/
theorem isRelDense_iff_forall_ker_hom_eq_zero {R : Type u} {M : Type v} {K : Type w} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup K] [Module Rᵐᵒᵖ K] [Small.{w} Rᵐᵒᵖ]
    {N : Submodule Rᵐᵒᵖ M} :
    N.IsRelDense K ↔ ∀ φ : M →ₗ[Rᵐᵒᵖ] Module.InjectiveHull Rᵐᵒᵖ K, N ≤ LinearMap.ker φ → φ = 0 :=
  Submodule.isRelDense_iff_forall_ker_hom_eq_zero

/-- Left-annihilator characterization of relative density in $H = \mathrm{Hom}_R(M, E(K))$. -/
theorem isRelDense_iff_leftAnnihilatorHom_eq_bot {R : Type u} {M : Type v} {K : Type w} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup K] [Module Rᵐᵒᵖ K] [Small.{w} Rᵐᵒᵖ]
    {N : Submodule Rᵐᵒᵖ M} :
    N.IsRelDense K ↔ leftAnnihilatorHom N (Module.InjectiveHull Rᵐᵒᵖ K) = ⊥ :=
  isRelDense_iff_forall_ker_hom_eq_zero.trans leftAnnihilatorHom_eq_bot_iff.symm

/-- A right ideal $I$ of $R$ is $K$-dense in $R$ if and only if $\mathbf{l}_{E(K)}(I) = 0$. -/
theorem isRelDense_rightIdeal_iff_forall_ann_eq_zero {R : Type u} {K : Type w} [Ring R]
    [AddCommGroup K] [Module Rᵐᵒᵖ K] [Small.{w} Rᵐᵒᵖ] {I : Submodule Rᵐᵒᵖ Rᵐᵒᵖ} :
    I.IsRelDense K ↔ ∀ x : Module.InjectiveHull Rᵐᵒᵖ K, (∀ r ∈ I, r • x = 0) → x = 0 := by
  rw [Submodule.isRelDense_iff_forall_ker_hom_eq_zero]
  refine ⟨fun h x hx ↦ ?_, fun h φ hφ ↦ ?_⟩
  · have hφ : LinearMap.toSpanSingleton Rᵐᵒᵖ (Module.InjectiveHull Rᵐᵒᵖ K) x = 0 :=
      h _ fun r hr ↦ LinearMap.mem_ker.mpr (hx r hr)
    simpa using LinearMap.congr_fun hφ 1
  · ext; simp only [LinearMap.zero_apply]
    exact h (φ 1) fun s hs ↦ by
      rw [← map_smul, smul_eq_mul, mul_one]; exact LinearMap.mem_ker.mp (hφ hs)

/-- Bundled left-annihilator form of relative density for a right ideal $I$. -/
theorem isRelDense_rightIdeal_iff_leftAnnihilator_eq_bot {R : Type u} {K : Type w} [Ring R]
    [AddCommGroup K] [Module Rᵐᵒᵖ K] [Small.{w} Rᵐᵒᵖ] {I : Submodule Rᵐᵒᵖ Rᵐᵒᵖ} :
    I.IsRelDense K ↔
      (leftAnnihilatorSubmodule ℤ (I : Set Rᵐᵒᵖ) :
        Submodule ℤ (Module.InjectiveHull Rᵐᵒᵖ K)) = ⊥ :=
  isRelDense_rightIdeal_iff_forall_ann_eq_zero.trans (leftAnnihilatorSubmodule_eq_bot_iff ℤ).symm

/-- For a two-sided ideal $I$ of $R$ and a right $R$-module $K$, $\mathbf{l}_K(I) = 0$ if and
only if $\mathbf{l}_{E(K)}(I) = 0$. -/
theorem forall_ann_twoSidedIdeal_eq_zero_iff_injectiveHull {R : Type u} {K : Type w} [Ring R]
    [AddCommGroup K] [Module Rᵐᵒᵖ K] [Small.{w} Rᵐᵒᵖ] (I : TwoSidedIdeal R) :
    (∀ x : K, (∀ r ∈ I, MulOpposite.op r • x = 0) → x = 0) ↔
      (∀ x : Module.InjectiveHull Rᵐᵒᵖ K, (∀ r ∈ I, MulOpposite.op r • x = 0) → x = 0) := by
  let j := Module.injectiveHullEmbed Rᵐᵒᵖ K
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · by_contra hx0
    obtain ⟨a, ⟨k, hk⟩, hax0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp
      (Module.isEssential_range_injectiveHullEmbed Rᵐᵒᵖ K) x hx0
    have hk0 : k = 0 := h k fun r hr ↦ Module.injectiveHullEmbed_injective Rᵐᵒᵖ K <| by
      have hop : MulOpposite.op r * a = MulOpposite.op (a.unop * r) := by
        rw [MulOpposite.op_mul, MulOpposite.op_unop]
      calc j (MulOpposite.op r • k) = (MulOpposite.op r * a) • x := by rw [map_smul, hk, mul_smul]
        _ = j 0 := by rw [hop, hx (a.unop * r) (I.mul_mem_left a.unop r hr), map_zero]
    exact hax0 (by rw [← hk, hk0, map_zero])
  · exact Module.injectiveHullEmbed_injective Rᵐᵒᵖ K <|
      (h (j x) fun r hr ↦ by rw [← map_smul, hx r hr, map_zero]).trans (map_zero j).symm

private lemma forall_ann_asIdealOpposite_iff {R : Type u} {M : Type w} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (I : TwoSidedIdeal R) :
    (∀ x : M, (∀ r ∈ (I.asIdealOpposite : Set Rᵐᵒᵖ), r • x = 0) → x = 0) ↔
      (∀ x : M, (∀ r ∈ I, MulOpposite.op r • x = 0) → x = 0) := by
  refine forall_congr' fun x ↦ imp_congr_left ⟨fun h r hr ↦
    h (MulOpposite.op r) (TwoSidedIdeal.mem_asIdealOpposite.mpr hr), fun h s hs ↦ ?_⟩
  simpa using h s.unop (TwoSidedIdeal.mem_asIdealOpposite.mp hs)

/-- Bundled left-annihilator comparison between $K$ and $E(K)$ for a two-sided ideal $I$. -/
theorem leftAnnihilator_twoSidedIdeal_eq_bot_iff_injectiveHull {R : Type u} {K : Type w} [Ring R]
    [AddCommGroup K] [Module Rᵐᵒᵖ K] [Small.{w} Rᵐᵒᵖ] (I : TwoSidedIdeal R) :
    (leftAnnihilatorSubmodule ℤ (I.asIdealOpposite : Set Rᵐᵒᵖ) : Submodule ℤ K) = ⊥ ↔
      (leftAnnihilatorSubmodule ℤ (I.asIdealOpposite : Set Rᵐᵒᵖ) :
        Submodule ℤ (Module.InjectiveHull Rᵐᵒᵖ K)) = ⊥ := by
  rw [leftAnnihilatorSubmodule_eq_bot_iff, leftAnnihilatorSubmodule_eq_bot_iff,
    forall_ann_asIdealOpposite_iff, forall_ann_asIdealOpposite_iff]
  exact forall_ann_twoSidedIdeal_eq_zero_iff_injectiveHull I

/-- A two-sided ideal $I$ of $R$ (viewed as the right ideal `I.asIdealOpposite`) is dense in
$R_R$ if and only if $\mathbf{l}_R(I) = 0$. -/
theorem isDenseSubmodule_twoSidedIdeal_iff {R : Type u} [Ring R] (I : TwoSidedIdeal R) :
    (I.asIdealOpposite : Submodule Rᵐᵒᵖ Rᵐᵒᵖ).IsDenseSubmodule ↔
      ∀ r : R, (∀ a ∈ I, r * a = 0) → r = 0 := by
  rw [Submodule.isDenseSubmodule_def, (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm.isRelDense_right_iff,
    isRelDense_rightIdeal_iff_leftAnnihilator_eq_bot (R := R) (K := R),
    ← leftAnnihilator_twoSidedIdeal_eq_bot_iff_injectiveHull I, leftAnnihilatorSubmodule_eq_bot_iff,
    forall_ann_asIdealOpposite_iff]
  simp only [op_smul_eq_mul]

/-- Left-annihilator characterization of $\widetilde{E}(M)$:
$x \in \widetilde{E}(M)$ iff $\mathbf{l}_{E(M)}(x^{-1} M) = 0$. -/
theorem mem_rationalHullSubmodule_iff_leftAnnihilator_colonIdeal_eq_bot {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] {x : Module.InjectiveHull Rᵐᵒᵖ M} :
    x ∈ Module.rationalHullSubmodule Rᵐᵒᵖ M ↔ (leftAnnihilatorSubmodule ℤ (colonIdeal
      (LinearMap.range (Module.injectiveHullEmbed Rᵐᵒᵖ M)) x : Set Rᵐᵒᵖ) :
        Submodule ℤ (Module.InjectiveHull Rᵐᵒᵖ M)) = ⊥ :=
  mem_rationalHullSubmodule_iff_isRelDense_colonIdeal.trans
    isRelDense_rightIdeal_iff_leftAnnihilator_eq_bot

/-- Expanded elementwise annihilator form of $\mathbf{l}_{E(M)}(x^{-1} M) = 0$ for
$x \in \widetilde{E}(M)$. -/
theorem mem_rationalHullSubmodule_iff_forall_ann_colonIdeal_eq_bot {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] {x : Module.InjectiveHull Rᵐᵒᵖ M} :
    x ∈ Module.rationalHullSubmodule Rᵐᵒᵖ M ↔ ∀ y : Module.InjectiveHull Rᵐᵒᵖ M,
      (∀ r ∈ colonIdeal (LinearMap.range (Module.injectiveHullEmbed Rᵐᵒᵖ M)) x, r • y = 0) →
        y = 0 :=
  mem_rationalHullSubmodule_iff_isRelDense_colonIdeal.trans
    isRelDense_rightIdeal_iff_forall_ann_eq_zero

/-- Homological characterization of $\widetilde{E}(M)$:
$x \in \widetilde{E}(M)$ iff $\mathrm{Hom}_R(R / x^{-1} M, E(M)) = 0$. -/
theorem mem_rationalHullSubmodule_iff_subsingleton_quotient_colonIdeal {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] {x : Module.InjectiveHull Rᵐᵒᵖ M} :
    x ∈ Module.rationalHullSubmodule Rᵐᵒᵖ M ↔
      Subsingleton ((Rᵐᵒᵖ ⧸ colonIdeal (LinearMap.range (Module.injectiveHullEmbed Rᵐᵒᵖ M)) x) →ₗ[
        Rᵐᵒᵖ] Module.InjectiveHull Rᵐᵒᵖ M) :=
  mem_rationalHullSubmodule_iff_isRelDense_colonIdeal.trans
    Submodule.isRelDense_iff_subsingleton_quotient_hom

/-- A right ideal $I$ of $R$ is dense in $R$ if and only if $\mathbf{l}_{E(R)}(I) = 0$. -/
theorem isDenseSubmodule_rightIdeal_iff_leftAnnihilator_eq_bot {R : Type u} [Ring R]
    {I : Submodule Rᵐᵒᵖ Rᵐᵒᵖ} :
    I.IsDenseSubmodule ↔
      (leftAnnihilatorSubmodule ℤ (I : Set Rᵐᵒᵖ) :
        Submodule ℤ (Module.InjectiveHull Rᵐᵒᵖ R)) = ⊥ := by
  rw [Submodule.isDenseSubmodule_def, (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm.isRelDense_right_iff,
    isRelDense_rightIdeal_iff_leftAnnihilator_eq_bot (R := R) (K := R)]

/-- Characterization of $Q(R) = \widetilde{E}(R_R)$ via density of the residual right ideal
$x^{-1} R$. -/
theorem mem_rationalHullSubmodule_self_iff_isDenseSubmodule_colonIdeal {R : Type u} [Ring R]
    {x : Module.InjectiveHull Rᵐᵒᵖ R} :
    x ∈ Module.rationalHullSubmodule Rᵐᵒᵖ R ↔
      (colonIdeal (LinearMap.range (Module.injectiveHullEmbed Rᵐᵒᵖ R)) x).IsDenseSubmodule := by
  rw [mem_rationalHullSubmodule_iff_isRelDense_colonIdeal (R := R) (M := R),
    Submodule.isDenseSubmodule_def, (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm.isRelDense_right_iff]

/-- Characterization of $Q(R) = \widetilde{E}(R_R)$ via $\mathbf{l}_{E(R)}(x^{-1} R) = 0$. -/
theorem mem_rationalHullSubmodule_self_iff_leftAnnihilator_colonIdeal_eq_bot {R : Type u} [Ring R]
    {x : Module.InjectiveHull Rᵐᵒᵖ R} :
    x ∈ Module.rationalHullSubmodule Rᵐᵒᵖ R ↔ (leftAnnihilatorSubmodule ℤ (colonIdeal
      (LinearMap.range (Module.injectiveHullEmbed Rᵐᵒᵖ R)) x : Set Rᵐᵒᵖ) :
        Submodule ℤ (Module.InjectiveHull Rᵐᵒᵖ R)) = ⊥ :=
  mem_rationalHullSubmodule_iff_leftAnnihilator_colonIdeal_eq_bot (R := R) (M := R)

/-- Characterization of $Q(R) = \widetilde{E}(R_R)$ via
$\mathrm{Hom}_R(R / x^{-1} R, E(R)) = 0$. -/
theorem mem_rationalHullSubmodule_self_iff_subsingleton_quotient_colonIdeal {R : Type u} [Ring R]
    {x : Module.InjectiveHull Rᵐᵒᵖ R} :
    x ∈ Module.rationalHullSubmodule Rᵐᵒᵖ R ↔
      Subsingleton ((Rᵐᵒᵖ ⧸ colonIdeal (LinearMap.range (Module.injectiveHullEmbed Rᵐᵒᵖ R)) x) →ₗ[
        Rᵐᵒᵖ] Module.InjectiveHull Rᵐᵒᵖ R) :=
  mem_rationalHullSubmodule_iff_subsingleton_quotient_colonIdeal (R := R) (M := R)

end SectionTwoRelDense

/-! ### 4. Rationally Complete Modules, Dense Extensions, and Endomorphism Embedding -/

section SectionTwoCompleteAndEnd

/-- Characterizations of rationally complete right $R$-modules via annihilators in $E(M) / M$
and unique extension from $M$-dense right ideals. -/
theorem rationallyComplete_tfae {R : Type u} {M : Type v} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] :
    [ Module.IsRationallyComplete Rᵐᵒᵖ M,
      {q : Module.InjectiveHull Rᵐᵒᵖ M ⧸
          LinearMap.range (Module.injectiveHullEmbed Rᵐᵒᵖ M) |
        (leftAnnihilatorSubmodule ℤ
          (rightAnnihilatorIdeal R ({q} : Set _) : Set Rᵐᵒᵖ) :
            Submodule ℤ (Module.InjectiveHull Rᵐᵒᵖ M)) = ⊥} = {0},
      ∀ I : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, I.IsRelDense M →
        ∀ φ : I →ₗ[Rᵐᵒᵖ] M, ∃! ψ : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] M, ψ ∘ₗ I.subtype = φ ].TFAE := by
  let j := Module.injectiveHullEmbed Rᵐᵒᵖ M
  let N := LinearMap.range j
  tfae_have 1 → 2 := fun hM ↦ by
    have hEq := Module.isRationallyComplete_iff_rationalHullSubmodule_eq_range.mp hM
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := N.mkQ_surjective q
      rw [rightAnnihilatorIdeal_singleton_mkQ] at hq
      have hx := mem_rationalHullSubmodule_iff_leftAnnihilator_colonIdeal_eq_bot.mpr hq
      rw [hEq] at hx
      exact (Submodule.Quotient.mk_eq_zero N).mpr hx
    · subst hq
      have htop : rightAnnihilatorIdeal R ({(0 : Module.InjectiveHull Rᵐᵒᵖ M ⧸ N)} :
          Set (Module.InjectiveHull Rᵐᵒᵖ M ⧸ N)) = ⊤ := eq_top_iff.mpr fun r _ ↦ by simp
      rw [htop, Submodule.top_coe, leftAnnihilatorSubmodule_univ]
  tfae_have 2 → 3 := fun hzero I hI φ ↦ by
    obtain ⟨ψ₁, hψ₁⟩ :=
      Module.Injective.extension_property Rᵐᵒᵖ (Module.InjectiveHull Rᵐᵒᵖ M) I Rᵐᵒᵖ
        I.subtype I.injective_subtype (j ∘ₗ φ)
    let q : Module.InjectiveHull Rᵐᵒᵖ M ⧸ N := N.mkQ (ψ₁ 1)
    have hIle : I ≤ rightAnnihilatorIdeal R ({q} : Set _) := by
      rw [rightAnnihilatorIdeal_singleton_mkQ]
      intro r hr
      refine ⟨φ ⟨r, hr⟩, ?_⟩
      have heq : r • ψ₁ 1 = j (φ ⟨r, hr⟩) := by
        rw [← map_smul, smul_eq_mul, mul_one]; exact LinearMap.congr_fun hψ₁ ⟨r, hr⟩
      exact heq.symm
    have hq0 : q = 0 := by
      have hmem : q ∈ {q' : Module.InjectiveHull Rᵐᵒᵖ M ⧸ N |
          (leftAnnihilatorSubmodule ℤ (rightAnnihilatorIdeal R ({q'} : Set _) : Set Rᵐᵒᵖ) :
            Submodule ℤ (Module.InjectiveHull Rᵐᵒᵖ M)) = ⊥} :=
        isRelDense_rightIdeal_iff_leftAnnihilator_eq_bot.mp (hI.mono hIle)
      rwa [hzero] at hmem
    obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero N).mp hq0
    let ψ : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] M := LinearMap.toSpanSingleton Rᵐᵒᵖ M m
    have hψ_agree : ∀ (r : Rᵐᵒᵖ) (hr : r ∈ I), j (ψ r) = j (φ ⟨r, hr⟩) := fun r hr ↦ by
      change j (r • m) = j (φ ⟨r, hr⟩)
      rw [map_smul, hm, ← map_smul, smul_eq_mul, mul_one]
      exact LinearMap.congr_fun hψ₁ ⟨r, hr⟩
    refine ⟨ψ, ?_, fun ψ' hψ' ↦ ?_⟩
    · ext ⟨r, hr⟩; exact Module.injectiveHullEmbed_injective Rᵐᵒᵖ M (hψ_agree r hr)
    · have hker : I ≤ LinearMap.ker (j ∘ₗ (ψ' - ψ)) := fun r hr ↦ by
        have h1 : ψ' r = φ ⟨r, hr⟩ := LinearMap.congr_fun hψ' ⟨r, hr⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply, map_sub, sub_eq_zero,
          h1, hψ_agree r hr]
      have hzero_map := (Submodule.isRelDense_iff_forall_ker_hom_eq_zero.mp hI)
        (j ∘ₗ (ψ' - ψ)) hker
      ext
      exact Module.injectiveHullEmbed_injective Rᵐᵒᵖ M <|
        sub_eq_zero.mp (by simpa [map_sub] using LinearMap.congr_fun hzero_map 1)
  tfae_have 3 → 1 := fun H ↦ by
    rw [Module.isRationallyComplete_iff_rationalHullSubmodule_eq_range]
    refine le_antisymm (fun x hx ↦ ?_) j.range_le_rationalHullSubmodule
    let I := colonIdeal N x
    have hI : I.IsRelDense M := mem_rationalHullSubmodule_iff_isRelDense_colonIdeal.mp hx
    let e : M ≃ₗ[Rᵐᵒᵖ] N := LinearEquiv.ofInjective j (Module.injectiveHullEmbed_injective Rᵐᵒᵖ M)
    let g : I →ₗ[Rᵐᵒᵖ] N :=
      ((LinearMap.toSpanSingleton Rᵐᵒᵖ (Module.InjectiveHull Rᵐᵒᵖ M) x) ∘ₗ
        I.subtype).codRestrict N fun r ↦ r.2
    obtain ⟨ψ, hψ, -⟩ := H I hI ((e.symm : N →ₗ[Rᵐᵒᵖ] M) ∘ₗ g)
    have hker : I ≤ LinearMap.ker
        (j ∘ₗ ψ - LinearMap.toSpanSingleton Rᵐᵒᵖ (Module.InjectiveHull Rᵐᵒᵖ M) x) :=
      fun r hr ↦ by
        have hψr : ψ r = e.symm (g ⟨r, hr⟩) := LinearMap.congr_fun hψ ⟨r, hr⟩
        have hje : j (e.symm (g ⟨r, hr⟩)) = (g ⟨r, hr⟩).1 :=
          congrArg Subtype.val (e.apply_symm_apply (g ⟨r, hr⟩))
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.toSpanSingleton_apply, sub_eq_zero, hψr, hje]
        rfl
    have hzero_map := (Submodule.isRelDense_iff_forall_ker_hom_eq_zero.mp hI) _ hker
    exact ⟨ψ 1, sub_eq_zero.mp (by simpa using LinearMap.congr_fun hzero_map 1)⟩
  tfae_finish

private lemma forall_existsUnique_extension_of_equiv {R : Type u} {M : Type v}
    {A B : Type u} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup A] [Module Rᵐᵒᵖ A]
    [AddCommGroup B] [Module Rᵐᵒᵖ B] (e : A ≃ₗ[Rᵐᵒᵖ] B)
    (h : ∀ J : Submodule Rᵐᵒᵖ B, J.IsRelDense M →
      ∀ φ : J →ₗ[Rᵐᵒᵖ] M, ∃! ψ : B →ₗ[Rᵐᵒᵖ] M, ψ ∘ₗ J.subtype = φ) :
    ∀ I : Submodule Rᵐᵒᵖ A, I.IsRelDense M →
      ∀ φ : I →ₗ[Rᵐᵒᵖ] M, ∃! ψ : A →ₗ[Rᵐᵒᵖ] M, ψ ∘ₗ I.subtype = φ := by
  intro I hI φ
  let J := I.map (e : A →ₗ[Rᵐᵒᵖ] B)
  let eI : I ≃ₗ[Rᵐᵒᵖ] J :=
    { toFun := fun x ↦ ⟨e x.1, Submodule.mem_map_of_mem x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by obtain ⟨x, hx, hxy⟩ := y.2; simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (e.map_smul c x.1) }
  obtain ⟨ψ, hψ, huniq⟩ :=
    h J ((Submodule.isRelDense_map_equiv_iff e).mpr hI) (φ ∘ₗ (eI.symm : J →ₗ[Rᵐᵒᵖ] I))
  refine ⟨ψ ∘ₗ (e : A →ₗ[Rᵐᵒᵖ] B), LinearMap.ext fun x ↦ ?_, fun ψ' hψ' ↦ ?_⟩
  · exact (LinearMap.congr_fun hψ (eI x)).trans (congrArg φ (eI.symm_apply_apply x))
  · have heq := huniq (ψ' ∘ₗ (e.symm : B →ₗ[Rᵐᵒᵖ] A))
      (LinearMap.ext fun y ↦ LinearMap.congr_fun hψ' (eI.symm y))
    exact LinearMap.ext fun a ↦
      (congrArg ψ' (e.symm_apply_apply a)).symm.trans (LinearMap.congr_fun heq (e a))

/-- Right-ideal submodule form of the unique extension criterion for rational completeness. -/
theorem isRationallyComplete_iff_forall_existsUnique_extension_right {R : Type u}
    {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] :
    Module.IsRationallyComplete Rᵐᵒᵖ M ↔
      ∀ I : Submodule Rᵐᵒᵖ R, I.IsRelDense M →
        ∀ φ : I →ₗ[Rᵐᵒᵖ] M, ∃! ψ : R →ₗ[Rᵐᵒᵖ] M, ψ ∘ₗ I.subtype = φ := by
  let e : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := MulOpposite.opLinearEquiv Rᵐᵒᵖ
  have h13 := (rationallyComplete_tfae (R := R) (M := M)).out 1 3
  rw [h13]
  exact ⟨forall_existsUnique_extension_of_equiv e, forall_existsUnique_extension_of_equiv e.symm⟩

/-- Unique extension of an $R$-linear map $\varphi : N \to K$ from a $K$-dense submodule
$N \le^{\mathrm{den}}_K M$ to $\widetilde{\varphi} : M \to \widetilde{E}(K)$, together with
density of $\varphi(N)$ inside $\widetilde{\varphi}(M)$. -/
theorem existsUnique_extension_rationalHull_and_dense {R : Type u} {M : Type w} {K : Type v}
    [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup K] [Module Rᵐᵒᵖ K] [Small.{v} Rᵐᵒᵖ]
    {N : Submodule Rᵐᵒᵖ M} (hN : N.IsRelDense K) (φ : N →ₗ[Rᵐᵒᵖ] K) :
    (∃! ψ : M →ₗ[Rᵐᵒᵖ] Module.RationalHull Rᵐᵒᵖ K,
      ψ ∘ₗ N.subtype = Module.rationalHullEmbed Rᵐᵒᵖ K ∘ₗ φ) ∧
      ∀ ψ : M →ₗ[Rᵐᵒᵖ] Module.RationalHull Rᵐᵒᵖ K,
        ψ ∘ₗ N.subtype = Module.rationalHullEmbed Rᵐᵒᵖ K ∘ₗ φ →
          ((LinearMap.range (Module.rationalHullEmbed Rᵐᵒᵖ K ∘ₗ φ)).comap
            (LinearMap.range ψ).subtype).IsDenseSubmodule := by
  refine ⟨hN.existsUnique_extension_rationalHull φ, fun ψ hψ ↦ ?_⟩
  rw [hN.extensionRationalHull_unique hψ, LinearMap.range_comp]
  exact hN.isDenseSubmodule_comap_range_extensionRationalHull φ

/-- When $K$ is rationally complete, any $R$-linear map $\varphi : N \to K$ from a $K$-dense
submodule $N \le^{\mathrm{den}}_K M$ extends uniquely to $M \to K$. -/
theorem existsUnique_extension_of_isRationallyComplete {R : Type u} {M : Type w} {K : Type v}
    [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup K] [Module Rᵐᵒᵖ K] [Small.{v} Rᵐᵒᵖ]
    [Module.IsRationallyComplete Rᵐᵒᵖ K] {N : Submodule Rᵐᵒᵖ M} (hN : N.IsRelDense K)
    (φ : N →ₗ[Rᵐᵒᵖ] K) :
    ∃! ψ : M →ₗ[Rᵐᵒᵖ] K, ψ ∘ₗ N.subtype = φ :=
  hN.existsUnique_extension_of_isRationallyComplete φ

/-- The canonical endomorphism-ring homomorphism
$\mathrm{End}_R(M) \to \mathrm{End}_R(\widetilde{E}(M))$ is injective. -/
theorem endToRationalHull_injective (R : Type u) (M : Type v) [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] : Function.Injective (Module.endToRationalHull Rᵐᵒᵖ M) :=
  Module.endToRationalHull_injective Rᵐᵒᵖ M

/-- Ring isomorphism identifying $\mathrm{End}_R(M)$ with a subring of
$\mathrm{End}_R(\widetilde{E}(M))$. -/
noncomputable def endToRationalHullRangeEquiv (R : Type u) (M : Type v) [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] :
    Module.End Rᵐᵒᵖ M ≃+* (Module.endToRationalHull Rᵐᵒᵖ M).range :=
  RingEquiv.ofBijective (Module.endToRationalHull Rᵐᵒᵖ M).rangeRestrict
    ⟨fun _ _ h ↦ Module.endToRationalHull_injective Rᵐᵒᵖ M (congrArg Subtype.val h),
      fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩

/-- Definitional unfolding of `endToRationalHullRangeEquiv`. -/
theorem endToRationalHullRangeEquiv_def (R : Type u) (M : Type v) [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] :
    (endToRationalHullRangeEquiv R M :
        Module.End Rᵐᵒᵖ M →+* (Module.endToRationalHull Rᵐᵒᵖ M).range) =
      (Module.endToRationalHull Rᵐᵒᵖ M).rangeRestrict := rfl

/-- Evaluation of `endToRationalHullRangeEquiv`. -/
@[simp, grind =]
theorem coe_endToRationalHullRangeEquiv_apply {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] (φ : Module.End Rᵐᵒᵖ M) :
    ((endToRationalHullRangeEquiv R M φ : (Module.endToRationalHull Rᵐᵒᵖ M).range) :
      Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ M)) = Module.endToRationalHull Rᵐᵒᵖ M φ := rfl

/-- Inverse evaluation of `endToRationalHullRangeEquiv` on the range of
`Module.endToRationalHull`. -/
@[simp, grind =]
theorem endToRationalHullRangeEquiv_symm_apply_rangeRestrict {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Small.{v} Rᵐᵒᵖ] (φ : Module.End Rᵐᵒᵖ M) :
    (endToRationalHullRangeEquiv R M).symm ((Module.endToRationalHull Rᵐᵒᵖ M).rangeRestrict φ) =
      φ := (endToRationalHullRangeEquiv R M).symm_apply_apply φ

end SectionTwoCompleteAndEnd

end Papers.arxiv_2309_12621
