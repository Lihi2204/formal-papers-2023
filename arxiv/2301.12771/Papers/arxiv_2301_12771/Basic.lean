module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Camerlo and Carla Massaza, "Reducibility by polynomial functions", arXiv:2301.12771 (v1),
https://arxiv.org/abs/2301.12771 (published in Journal of Pure and Applied Algebra, 2025,
https://doi.org/10.1016/j.jpaa.2025.107907). Original paper copyright (c) 2023-2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.SetTheory.Descriptive.Pi03Completeness
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Order.Antichain
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Constructions

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Reducibility by Polynomial Functions: Foundations and Finite Sets

This module formalizes Section 1 and the introductory part of Section 2 of Riccardo Camerlo and
Carla Massaza, *Reducibility by polynomial functions* (`arXiv:2301.12771v1`,
`main.tex`).

## Main declarations

- **General & polynomial reducibility**: `FunctionReducible`, `functionReduciblePreorder`,
  `PolyFun`, `PolyReducible`, `PolyBireducible`, `PolyStrictReducible`, `polySetoid`, `PolyClass`.
- **Zariski topology & ordered fields**: `wadgeReducible_iff_functionReducible`,
  `continuous_cofinite_eval`, `continuous_cofiniteTopology_eval`,
  `PolyReducible.wadgeReducible_cofinite`, `polyReducible_singleton_zero_of_finite`,
  `singleton_zero_polyReducible_of_finite_nonempty`, `polyBireducible_of_finite_nonempty`.
- **Algebraically closed fields & strata**: `surjective_eval_of_natDegree_ne_zero`,
  `finite_preimage_singleton_eval`, `ncard_preimage_singleton_eval_le`,
  `polyReducible_cardinality`, `PolyBireducible.cardinal_mk_eq`, `FinSubsetSet`, `CardSubsetSet`,
  `CoCardSubsetSet`, `SigmaFin`, `SigmaCard`, `CoSigmaCard`, `complOrderIsoSigmaCard`.
- **Linear polynomials & finite-set reducibility**: `LinearPoly`, `LinearPoly.eval_pow`,
  `LinearPoly.eval_pow_of_ne_one`, `eq_univ_or_finite_of_polyReducible_of_finite`,
  `not_polyReducible_of_finSubsetSet_lt`, `polyReducible_finSubsetSet_one`,
  `polyBireducible_of_finSubsetSet_two`, `natDegree_eq_one_of_finSubsetSet_preimage`,
  `polyBireducible_of_polyReducible_finSubsetSet`, `sigmaFin_isAntichain`,
  `polyBireducible_finSubsetSet_iff_exists_linearPoly`, `finite_and_ncard_reductions_two`,
  `finite_and_ncard_reductions_le_factorial`, `finite_and_ncard_stabilizer_le_factorial`.

## Source correspondence

- `\label{25102022}`: `FunctionReducible`, `FunctionReducible.refl`, `FunctionReducible.trans`,
  `functionReduciblePreorder`.
- `\label{eqndfnt}`, `\label{firstremarks}`: `PolyFun`, `PolyReducible`, `PolyBireducible`,
  `PolyStrictReducible`, `polySetoid`, `PolyClass`, `PolyClass.empty_le`, `PolyClass.univ_le`,
  `PolyClass.empty_not_le_univ`, `PolyClass.univ_not_le_empty`, `PolyClass.class_empty`,
  `PolyClass.class_univ`.
- `\label{wadgevspol}`: `wadgeReducible_iff_functionReducible`, `continuous_cofinite_eval`,
  `continuous_cofiniteTopology_eval`, `PolyReducible.exists_continuous_cofinite`,
  `PolyReducible.wadgeReducible_cofinite`.
- `\label{orderedfields}`: `polyReducible_singleton_zero_of_finite`,
  `singleton_zero_polyReducible_of_finite_nonempty`, `polyBireducible_of_finite_nonempty`.
- `\label{04042022732}`: `eval_injective_of_infinite`, `surjective_eval_of_natDegree_ne_zero`,
  `image_eval_eq_of_preimage_eq`, `finite_preimage_singleton_eval`,
  `ncard_preimage_singleton_eval_le`.
- `\label{cardinality}`: `polyReducible_cardinality`, `PolyBireducible.cardinal_mk_eq`,
  `PolyBireducible.finite_iff`, `PolyBireducible.ncard_eq`, `FinSubsetSet`, `CardSubsetSet`,
  `CoCardSubsetSet`, `SigmaFin`, `SigmaCard`, `CoSigmaCard`, `complOrderIsoSigmaCard`.
- `\label{2012202218}`, `\label{201220221809}`: `LinearPoly`, `LinearPoly.eval_pow`,
  `LinearPoly.toPoly_pow`, `LinearPoly.eval_pow_of_ne_one`, `LinearPoly.toPoly_pow_of_ne_one`.
- `\label{incrcard}`: `not_polyReducible_of_finSubsetSet_lt`, `polyReducible_finSubsetSet_one`,
  `exists_linearPoly_of_finSubsetSet_two`, `polyBireducible_of_finSubsetSet_two`,
  `sigmaFin_one_nonempty`, `sigmaFin_one_subsingleton`, `sigmaFin_two_nonempty`,
  `sigmaFin_two_subsingleton`.
- `\label{linearreduction}`: `natDegree_eq_one_of_finSubsetSet_preimage`,
  `exists_linearPoly_of_finSubsetSet_preimage`.
- `\label{reductioniffequivalence}`: `polyBireducible_of_polyReducible_finSubsetSet`,
  `SigmaFin.eq_of_le`, `sigmaFin_isAntichain`.
- `\label{20112022}`, `\label{coractionalpha}`:
  `polyBireducible_finSubsetSet_iff_exists_linearPoly`, `polyBireducible_finSubsetSet_iff_orbitRel`.
- `\label{fewpols}`: `finite_and_ncard_reductions_two`,
  `finite_and_ncard_reductions_le_factorial`, `finite_and_ncard_stabilizer_le_factorial`.

## Formalization Notes

- `main.tex` line 207 (`\label{2012202218}`, `arXiv:2301.12771v1`):
  the constant term of the $j$-th iterate of $P(X) = c X + c'$ is written $(c^j + \dots + c + 1)c'$
  instead of $(c^{j-1} + \dots + c + 1)c'$ ($\sum_{i < j} c^i \cdot c'$). The literal expression
  differs already at $j = 1$ (see `erratum_2012202218_literal_ne`), whereas the sum over $i < j$
  agrees with `\label{201220221809}` on line 211 for all $j \in \mathbb{N}$.
-/

@[expose] public section

namespace Papers.arxiv_2301_12771

open Polynomial Set
open scoped Topology

universe u

/-! ### General $\mathcal{F}$-reducibility -/

section FunctionReducible

variable {X : Type*} {F : Set (X → X)} {A B C : Set X}

/-- A subset `A` of `X` is `F`-reducible to `B` if `A = f ⁻¹' B` for some `f ∈ F`. -/
def FunctionReducible (F : Set (X → X)) (A B : Set X) : Prop :=
  ∃ f ∈ F, A = f ⁻¹' B

lemma functionReducible_def (F : Set (X → X)) (A B : Set X) :
    FunctionReducible F A B = (∃ f ∈ F, A = f ⁻¹' B) := rfl

@[simp, grind =]
lemma functionReducible_iff : FunctionReducible F A B ↔ ∃ f ∈ F, A = f ⁻¹' B := Iff.rfl

/-- Reflexivity of `F`-reducibility when `id ∈ F`. -/
lemma FunctionReducible.refl (hid : id ∈ F) (A : Set X) : FunctionReducible F A A :=
  ⟨id, hid, rfl⟩

/-- Transitivity of `F`-reducibility when `F` is closed under composition. -/
lemma FunctionReducible.trans (hcomp : ∀ f ∈ F, ∀ g ∈ F, g ∘ f ∈ F)
    (hAB : FunctionReducible F A B) (hBC : FunctionReducible F B C) :
    FunctionReducible F A C := by
  obtain ⟨f, hf, rfl⟩ := hAB; obtain ⟨g, hg, rfl⟩ := hBC; exact ⟨g ∘ f, hcomp f hf g hg, rfl⟩

/-- `F`-reducibility is preserved under complements. -/
lemma FunctionReducible.compl (hAB : FunctionReducible F A B) : FunctionReducible F Aᶜ Bᶜ := by
  obtain ⟨f, hf, rfl⟩ := hAB; exact ⟨f, hf, rfl⟩

lemma functionReducible_compl_iff : FunctionReducible F Aᶜ Bᶜ ↔ FunctionReducible F A B :=
  ⟨fun h ↦ by simpa only [compl_compl] using h.compl, FunctionReducible.compl⟩

/-- Preorder on `Set X` induced by `F`-reducibility when `id ∈ F` and `F` is closed under
composition. -/
@[instance_reducible]
def functionReduciblePreorder (F : Set (X → X)) (hid : id ∈ F)
    (hcomp : ∀ f ∈ F, ∀ g ∈ F, g ∘ f ∈ F) : Preorder (Set X) where
  le := FunctionReducible F
  lt A B := FunctionReducible F A B ∧ ¬ FunctionReducible F B A
  le_refl := FunctionReducible.refl hid
  le_trans _ _ _ := FunctionReducible.trans hcomp
  lt_iff_le_not_ge _ _ := Iff.rfl

lemma functionReduciblePreorder_le_iff (F : Set (X → X)) (hid : id ∈ F)
    (hcomp : ∀ f ∈ F, ∀ g ∈ F, g ∘ f ∈ F) (A B : Set X) :
    (functionReduciblePreorder F hid hcomp).le A B ↔ FunctionReducible F A B := Iff.rfl

end FunctionReducible

/-! ### Polynomial reducibility, polynomial functions, and polynomial classes -/

/-- The composition monoid of polynomial functions $k \to k$. -/
@[ext]
structure PolyFun (k : Type*) [CommSemiring k] where
  /-- The underlying polynomial function $k \to k$. -/
  toFun : k → k
  /-- Witnessing polynomial whose evaluation equals `toFun`. -/
  exists_poly : ∃ P : Polynomial k, (fun x ↦ P.eval x) = toFun

section PolyReducible

variable {k : Type*} [CommSemiring k]

/-- Embed a polynomial into the composition monoid `PolyFun k`. -/
noncomputable def PolyFun.ofPoly (P : Polynomial k) : PolyFun k where
  toFun := fun x ↦ P.eval x
  exists_poly := ⟨P, rfl⟩

lemma PolyFun.ofPoly_def (P : Polynomial k) :
    (PolyFun.ofPoly P).toFun = fun x ↦ P.eval x := rfl
@[simp, grind =] lemma PolyFun.ofPoly_apply (P : Polynomial k) (x : k) :
    (PolyFun.ofPoly P).toFun x = P.eval x := rfl

noncomputable instance : Monoid (PolyFun k) where
  one := ⟨id, Polynomial.X, funext fun _ ↦ Polynomial.eval_X⟩
  mul f g := ⟨f.toFun ∘ g.toFun, by
    obtain ⟨P, hP⟩ := f.exists_poly; obtain ⟨Q, hQ⟩ := g.exists_poly
    exact ⟨P.comp Q, funext fun x ↦ by simp [← hP, ← hQ, Polynomial.eval_comp]⟩⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp, grind =] lemma PolyFun.toFun_one : (1 : PolyFun k).toFun = id := rfl
@[simp, grind =] lemma PolyFun.toFun_mul (f g : PolyFun k) :
    (f * g).toFun = f.toFun ∘ g.toFun := rfl
@[simp, grind =] lemma PolyFun.ofPoly_X : PolyFun.ofPoly (Polynomial.X : Polynomial k) = 1 := by
  ext x; simp
@[simp, grind =] lemma PolyFun.ofPoly_comp (P Q : Polynomial k) :
    PolyFun.ofPoly (P.comp Q) = PolyFun.ofPoly P * PolyFun.ofPoly Q := by
  ext x; simp [Polynomial.eval_comp]

/-- Right action of `PolyFun k` on `Set k` via preimage `(A, f) ↦ f ⁻¹' A`. -/
noncomputable instance : MulAction (PolyFun k)ᵐᵒᵖ (Set k) where
  smul f A := (MulOpposite.unop f).toFun ⁻¹' A
  one_smul _ := rfl
  mul_smul f g A := by
    change (MulOpposite.unop (f * g)).toFun ⁻¹' A =
      (MulOpposite.unop f).toFun ⁻¹' ((MulOpposite.unop g).toFun ⁻¹' A)
    rw [MulOpposite.unop_mul, PolyFun.toFun_mul, Set.preimage_comp]

@[simp, grind =] lemma PolyFun.op_smul_set (f : PolyFun k) (A : Set k) :
    MulOpposite.op f • A = f.toFun ⁻¹' A := rfl

/-- `A` polynomially reduces to `B` if `A = P.eval ⁻¹' B` for some `P : Polynomial k`. -/
def PolyReducible (A B : Set k) : Prop := ∃ P : Polynomial k, A = P.eval ⁻¹' B

lemma polyReducible_def (A B : Set k) :
    PolyReducible A B = (∃ P : Polynomial k, A = P.eval ⁻¹' B) := rfl

@[simp, grind =] lemma polyReducible_iff {A B : Set k} :
    PolyReducible A B ↔ ∃ P : Polynomial k, A = P.eval ⁻¹' B := Iff.rfl

/-- Bridge between `PolyReducible` and `FunctionReducible` for polynomial evaluation maps. -/
lemma polyReducible_iff_functionReducible (A B : Set k) :
    PolyReducible A B ↔
      FunctionReducible (Set.range fun P : Polynomial k ↦ fun x ↦ P.eval x) A B := by
  simp only [PolyReducible, FunctionReducible, Set.mem_range]
  exact ⟨fun ⟨P, h⟩ ↦ ⟨_, ⟨P, rfl⟩, h⟩, fun ⟨_, ⟨P, rfl⟩, h⟩ ↦ ⟨P, h⟩⟩

/-- Characterization of polynomial reducibility via the right preimage action of `PolyFun k`. -/
lemma polyReducible_iff_rightAction (A B : Set k) :
    PolyReducible A B ↔ ∃ f : PolyFun k, A = MulOpposite.op f • B := by
  refine ⟨fun ⟨P, h⟩ ↦ ⟨PolyFun.ofPoly P, h⟩, fun ⟨f, h⟩ ↦ ?_⟩
  obtain ⟨P, hP⟩ := f.exists_poly; exact ⟨P, by simpa [hP] using h⟩

/-- Reflexivity of polynomial reducibility. -/
lemma PolyReducible.refl (A : Set k) : PolyReducible A A := ⟨Polynomial.X, by ext x; simp⟩

/-- Transitivity of polynomial reducibility. -/
lemma PolyReducible.trans {A B C : Set k} (hAB : PolyReducible A B) (hBC : PolyReducible B C) :
    PolyReducible A C := by
  obtain ⟨P, rfl⟩ := hAB; obtain ⟨Q, rfl⟩ := hBC
  exact ⟨Q.comp P, by ext x; simp [Polynomial.eval_comp]⟩

/-- Polynomial reducibility is preserved under complements. -/
lemma PolyReducible.compl {A B : Set k} (hAB : PolyReducible A B) : PolyReducible Aᶜ Bᶜ := by
  obtain ⟨P, rfl⟩ := hAB; exact ⟨P, rfl⟩

lemma polyReducible_compl_iff (A B : Set k) : PolyReducible Aᶜ Bᶜ ↔ PolyReducible A B :=
  ⟨fun h ↦ by simpa only [compl_compl] using h.compl, PolyReducible.compl⟩

/-- `∅` polynomially reduces to any proper subset of `k`. -/
lemma polyReducible_empty_left {B : Set k} (hB : B ≠ Set.univ) : PolyReducible ∅ B := by
  have hne : ∃ c : k, c ∉ B := by
    by_contra h; push Not at h; exact hB (Set.eq_univ_iff_forall.mpr h)
  obtain ⟨c, hc⟩ := hne; exact ⟨Polynomial.C c, by ext x; simp [hc]⟩

/-- `Set.univ` polynomially reduces to any nonempty subset of `k`. -/
lemma polyReducible_univ_left {B : Set k} (hB : B.Nonempty) : PolyReducible Set.univ B := by
  obtain ⟨b, hb⟩ := hB; exact ⟨Polynomial.C b, by ext x; simp [hb]⟩

/-- `∅` never polynomially reduces to `Set.univ`. -/
lemma not_polyReducible_empty_univ : ¬ PolyReducible (∅ : Set k) Set.univ := by
  rintro ⟨P, hP⟩; exact (hP ▸ trivial : (0 : k) ∈ (∅ : Set k))

/-- `Set.univ` never polynomially reduces to `∅`. -/
lemma not_polyReducible_univ_empty : ¬ PolyReducible (Set.univ : Set k) ∅ := by
  rintro ⟨P, hP⟩; exact (hP ▸ trivial : (0 : k) ∈ P.eval ⁻¹' (∅ : Set k))

/-- Only `∅` polynomially reduces to `∅`. -/
lemma eq_empty_of_polyReducible_empty {A : Set k} (h : PolyReducible A ∅) : A = ∅ := by
  obtain ⟨P, rfl⟩ := h; simp

/-- Only `Set.univ` polynomially reduces to `Set.univ`. -/
lemma eq_univ_of_polyReducible_univ {A : Set k} (h : PolyReducible A Set.univ) : A = Set.univ := by
  obtain ⟨P, rfl⟩ := h; simp

/-- `A` and `B` are polynomially bireducible if `PolyReducible A B ∧ PolyReducible B A`. -/
def PolyBireducible (A B : Set k) : Prop :=
  PolyReducible A B ∧ PolyReducible B A

lemma polyBireducible_def (A B : Set k) :
    PolyBireducible A B = (PolyReducible A B ∧ PolyReducible B A) := rfl

@[simp, grind =]
lemma polyBireducible_iff {A B : Set k} :
    PolyBireducible A B ↔ PolyReducible A B ∧ PolyReducible B A := Iff.rfl

/-- Reflexivity of `PolyBireducible`. -/
lemma PolyBireducible.refl (A : Set k) : PolyBireducible A A :=
  ⟨PolyReducible.refl A, PolyReducible.refl A⟩

/-- Symmetry of `PolyBireducible`. -/
lemma PolyBireducible.symm {A B : Set k} (h : PolyBireducible A B) : PolyBireducible B A :=
  ⟨h.2, h.1⟩

/-- Transitivity of `PolyBireducible`. -/
lemma PolyBireducible.trans {A B C : Set k} (hAB : PolyBireducible A B)
    (hBC : PolyBireducible B C) : PolyBireducible A C :=
  ⟨hAB.1.trans hBC.1, hBC.2.trans hAB.2⟩

lemma polyBireducible_compl_iff (A B : Set k) : PolyBireducible Aᶜ Bᶜ ↔ PolyBireducible A B := by
  simp only [polyBireducible_iff, polyReducible_compl_iff]

/-- Strict polynomial reducibility: `PolyReducible A B ∧ ¬ PolyBireducible A B`. -/
def PolyStrictReducible (A B : Set k) : Prop :=
  PolyReducible A B ∧ ¬ PolyBireducible A B

lemma polyStrictReducible_def (A B : Set k) :
    PolyStrictReducible A B = (PolyReducible A B ∧ ¬ PolyBireducible A B) := rfl

@[simp, grind =]
lemma polyStrictReducible_iff {A B : Set k} :
    PolyStrictReducible A B ↔ PolyReducible A B ∧ ¬ PolyBireducible A B := Iff.rfl

end PolyReducible

/-- Polynomial bireducibility is an equivalence relation on `Set k`. -/
lemma polyBireducible_equivalence (k : Type*) [CommSemiring k] :
    Equivalence (PolyBireducible (k := k)) where
  refl := PolyBireducible.refl
  symm := PolyBireducible.symm
  trans := PolyBireducible.trans

/-- The `Setoid (Set k)` given by polynomial bireducibility. -/
def polySetoid (k : Type*) [CommSemiring k] : Setoid (Set k) where
  r := PolyBireducible
  iseqv := polyBireducible_equivalence k

/-- The quotient of `Set k` by polynomial bireducibility (polynomial classes). -/
def PolyClass (k : Type*) [CommSemiring k] : Type _ :=
  Quotient (polySetoid k)

namespace PolyClass

variable {k : Type*} [CommSemiring k]

/-- The polynomial class `[A]` of `A : Set k`. -/
def mk (A : Set k) : PolyClass k := Quotient.mk (polySetoid k) A

lemma mk_def (A : Set k) : mk A = Quotient.mk (polySetoid k) A := rfl

/-- Induction principle for `PolyClass k`. -/
lemma induction {motive : PolyClass k → Prop} (h : ∀ A : Set k, motive (mk A))
    (Θ : PolyClass k) : motive Θ := Quotient.inductionOn Θ h

/-- Partial order on `PolyClass k` induced by polynomial reducibility. -/
instance : PartialOrder (PolyClass k) where
  le := Quotient.lift₂ PolyReducible (fun _ _ _ _ hA hB ↦
    propext ⟨fun h ↦ hA.2.trans (h.trans hB.1), fun h ↦ hA.1.trans (h.trans hB.2)⟩)
  le_refl Θ := Quotient.inductionOn Θ PolyReducible.refl
  le_trans Θ Ξ Ω := Quotient.inductionOn₃ Θ Ξ Ω fun _ _ _ ↦ PolyReducible.trans
  le_antisymm Θ Ξ := Quotient.inductionOn₂ Θ Ξ fun _ _ h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩

@[simp, grind =] lemma le_iff {A B : Set k} : mk A ≤ mk B ↔ PolyReducible A B := Iff.rfl
@[simp, grind =] lemma eq_iff {A B : Set k} : mk A = mk B ↔ PolyBireducible A B :=
  Quotient.eq (r := polySetoid k)
@[simp, grind =] lemma lt_iff {A B : Set k} : mk A < mk B ↔ PolyStrictReducible A B := by
  rw [lt_iff_le_not_ge, le_iff, le_iff, polyStrictReducible_iff, polyBireducible_iff]; tauto

/-- `[∅]` precedes every polynomial class except `[Set.univ]`. -/
lemma empty_le {Θ : PolyClass k} (hΘ : Θ ≠ mk Set.univ) : mk ∅ ≤ Θ := by
  induction Θ using PolyClass.induction with | h B =>
  exact polyReducible_empty_left (fun hB ↦ hΘ (by rw [hB]))

/-- `[Set.univ]` precedes every polynomial class except `[∅]`. -/
lemma univ_le {Θ : PolyClass k} (hΘ : Θ ≠ mk ∅) : mk Set.univ ≤ Θ := by
  induction Θ using PolyClass.induction with | h B =>
  exact polyReducible_univ_left (Set.nonempty_iff_ne_empty.mpr (fun hB ↦ hΘ (by rw [hB])))

/-- `¬ [∅] ≤ [Set.univ]`. -/
lemma empty_not_le_univ : ¬ mk (∅ : Set k) ≤ mk Set.univ := not_polyReducible_empty_univ

/-- `¬ [Set.univ] ≤ [∅]`. -/
lemma univ_not_le_empty : ¬ mk (Set.univ : Set k) ≤ mk ∅ := not_polyReducible_univ_empty

/-- The polynomial class of `∅` is `{∅}`. -/
lemma class_empty : {A : Set k | mk A = mk ∅} = {∅} := by
  ext A
  simp only [Set.mem_ofPred_eq, eq_iff, polyBireducible_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ eq_empty_of_polyReducible_empty h.1, fun h ↦ h ▸ PolyBireducible.refl ∅⟩

/-- The polynomial class of `Set.univ` is `{Set.univ}`. -/
lemma class_univ : {A : Set k | mk A = mk Set.univ} = {Set.univ} := by
  ext A
  simp only [Set.mem_ofPred_eq, eq_iff, polyBireducible_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ eq_univ_of_polyReducible_univ h.1, fun h ↦ h ▸ PolyBireducible.refl Set.univ⟩

/-- Complement map on polynomial classes (`[A] ↦ [Aᶜ]`). -/
def compl (Θ : PolyClass k) : PolyClass k :=
  Quotient.liftOn Θ (fun A ↦ mk Aᶜ)
    (fun _ _ h ↦ Quotient.sound ((polyBireducible_compl_iff _ _).mpr h))

@[simp, grind =] lemma compl_mk (A : Set k) : (mk A).compl = mk Aᶜ := rfl

@[simp, grind =] lemma compl_compl (Θ : PolyClass k) : Θ.compl.compl = Θ := by
  induction Θ using PolyClass.induction with | h A => simp [_root_.compl_compl]

@[simp, grind =] lemma compl_le_compl {Θ Ξ : PolyClass k} : Θ.compl ≤ Ξ.compl ↔ Θ ≤ Ξ := by
  induction Θ using PolyClass.induction with | h A =>
  induction Ξ using PolyClass.induction with | h B =>
  exact polyReducible_compl_iff A B

end PolyClass

/-! ### Zariski (cofinite) topology and Wadge reducibility -/

section ZariskiWadge

open PaperLib

/-- Self-map characterization of canonical `TopologicalSpace.WadgeReducible` in terms of
`FunctionReducible {f : X → X | Continuous f}` (`\eqref{25102022}`). -/
lemma wadgeReducible_iff_functionReducible {X : Type*} [TopologicalSpace X] (A B : Set X) :
    TopologicalSpace.WadgeReducible A B ↔ FunctionReducible {f : X → X | Continuous f} A B := by
  simp only [TopologicalSpace.wadgeReducible_iff, functionReducible_iff, Set.mem_ofPred_eq,
    eq_comm (a := A)]

private lemma isClosed_cofinite_iff {X : Type*} {s : Set X} :
    @IsClosed X TopologicalSpace.cofinite s ↔ s = Set.univ ∨ s.Finite := by
  rw [← @isOpen_compl_iff X s TopologicalSpace.cofinite]
  change (sᶜ.Nonempty → (sᶜ)ᶜ.Finite) ↔ _
  rw [compl_compl, Set.nonempty_compl, or_iff_not_imp_left]

/-- Every polynomial function on a field `k` is continuous for the cofinite (Zariski) topology. -/
lemma continuous_cofinite_eval {k : Type*} [Field k] (P : Polynomial k) :
    Continuous[TopologicalSpace.cofinite, TopologicalSpace.cofinite] P.eval := by
  rw [@continuous_iff_isClosed k k TopologicalSpace.cofinite TopologicalSpace.cofinite]
  intro s hs
  rw [isClosed_cofinite_iff] at hs ⊢
  rcases hs with rfl | hsfin
  · left; simp
  · by_cases hdeg : P.natDegree = 0
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg
      by_cases hc : c ∈ s
      · left; ext x; simp [hc]
      · right; simp [hc]
    · right
      refine hsfin.preimage' fun b _ ↦ ?_
      have hne : P - Polynomial.C b ≠ 0 := fun h0 ↦
        hdeg (by simpa [Polynomial.natDegree_sub_C] using congrArg Polynomial.natDegree h0)
      have hroot : P.eval ⁻¹' {b} = {x | (P - Polynomial.C b).IsRoot x} := by
        ext x; simp [Polynomial.IsRoot.def, sub_eq_zero]
      rw [hroot]; exact Polynomial.finite_setOfPred_isRoot hne

/-- Every polynomial function induces a continuous self-map of `CofiniteTopology k`. -/
lemma continuous_cofiniteTopology_eval {k : Type*} [Field k] (P : Polynomial k) :
    Continuous (fun x : CofiniteTopology k ↦
      CofiniteTopology.of (P.eval (CofiniteTopology.of.symm x))) := by
  rw [continuous_iff_isClosed]
  intro s hs
  rw [CofiniteTopology.isClosed_iff] at hs
  have hs' : @IsClosed k TopologicalSpace.cofinite (CofiniteTopology.of ⁻¹' s) := by
    rw [isClosed_cofinite_iff]
    exact hs.imp (fun h ↦ by simp [h]) (fun h ↦ h.preimage CofiniteTopology.of.injective.injOn)
  have hcl := (@continuous_iff_isClosed k k TopologicalSpace.cofinite
    TopologicalSpace.cofinite).mp (continuous_cofinite_eval P) (CofiniteTopology.of ⁻¹' s) hs'
  rw [isClosed_cofinite_iff] at hcl
  change IsClosed (CofiniteTopology.of.symm ⁻¹' (P.eval ⁻¹' (CofiniteTopology.of ⁻¹' s)))
  rw [CofiniteTopology.isClosed_iff]
  exact hcl.imp (fun h ↦ by simp [h]) (fun h ↦ h.preimage CofiniteTopology.of.symm.injective.injOn)

/-- Polynomial reducibility implies continuous reducibility in the cofinite topology on `k`. -/
lemma PolyReducible.exists_continuous_cofinite {k : Type*} [Field k] {A B : Set k}
    (h : PolyReducible A B) :
    ∃ f : k → k, Continuous[TopologicalSpace.cofinite, TopologicalSpace.cofinite] f ∧
      A = f ⁻¹' B := by
  obtain ⟨P, rfl⟩ := h; exact ⟨P.eval, continuous_cofinite_eval P, rfl⟩

/-- Polynomial reducibility implies Wadge reducibility in `CofiniteTopology k`
(`\eqref{wadgevspol}`). -/
lemma PolyReducible.wadgeReducible_cofinite {k : Type*} [Field k] {A B : Set k}
    (h : PolyReducible A B) :
    TopologicalSpace.WadgeReducible
      (CofiniteTopology.of.symm ⁻¹' A) (CofiniteTopology.of.symm ⁻¹' B) := by
  obtain ⟨P, rfl⟩ := h
  exact ⟨fun x ↦ CofiniteTopology.of (P.eval (CofiniteTopology.of.symm x)),
    continuous_cofiniteTopology_eval P, by ext x; simp⟩

end ZariskiWadge

/-! ### Finite sets over fields and ordered fields -/

section OrderedFields

/-- Over any field `k`, every finite subset (in particular every finite nonempty subset)
polynomially reduces to `{0}`. -/
theorem polyReducible_singleton_zero_of_finite {k : Type*} [Field k] {A : Set k}
    (hA : A.Finite) : PolyReducible A {0} := by
  classical
  refine ⟨∏ a ∈ hA.toFinset, (Polynomial.X - Polynomial.C a), ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
    Set.Finite.mem_toFinset, sub_eq_zero]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨a, ha, hax⟩ ↦ hax ▸ ha⟩

/-- Over an ordered field `k`, `{0}` polynomially reduces to every finite nonempty subset. -/
theorem singleton_zero_polyReducible_of_finite_nonempty {k : Type*} [Field k] [LinearOrder k]
    [IsStrictOrderedRing k] {A : Set k} (hA : A.Finite) (hAne : A.Nonempty) :
    PolyReducible {0} A := by
  classical
  have hne : hA.toFinset.Nonempty := by obtain ⟨a, ha⟩ := hAne; exact ⟨a, hA.mem_toFinset.mpr ha⟩
  let a : k := hA.toFinset.max' hne
  have ha_mem : a ∈ A := hA.mem_toFinset.mp (hA.toFinset.max'_mem hne)
  refine ⟨Polynomial.X ^ 2 + Polynomial.C a, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  refine ⟨fun hx ↦ by subst hx; simpa using ha_mem, fun hx ↦ ?_⟩
  have hle : x ^ 2 + a ≤ a := hA.toFinset.le_max' (x ^ 2 + a) (hA.mem_toFinset.mpr hx)
  exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg x))

/-- Over an ordered field `k`, any two finite nonempty subsets are polynomially bireducible. -/
theorem polyBireducible_of_finite_nonempty {k : Type*} [Field k] [LinearOrder k]
    [IsStrictOrderedRing k] {A B : Set k} (hA : A.Finite) (hAne : A.Nonempty)
    (hB : B.Finite) (hBne : B.Nonempty) : PolyBireducible A B :=
  ⟨(polyReducible_singleton_zero_of_finite hA).trans
      (singleton_zero_polyReducible_of_finite_nonempty hB hBne),
    (polyReducible_singleton_zero_of_finite hB).trans
      (singleton_zero_polyReducible_of_finite_nonempty hA hAne)⟩

end OrderedFields

/-! ### Algebraically closed fields and cardinality invariants -/

section AlgClosedCardinality

/-- Over an infinite field, polynomial evaluation is injective on `Polynomial k`. -/
lemma eval_injective_of_infinite {k : Type*} [Field k] [Infinite k] :
    Function.Injective (fun P : Polynomial k ↦ fun x ↦ P.eval x) := fun P Q hPQ ↦
  Polynomial.eq_of_infinite_eval_eq P Q
    (by have h : {x : k | P.eval x = Q.eval x} = Set.univ := by ext x; simp [congrFun hPQ x]
        rw [h]; exact Set.infinite_univ)

/-- Every fiber of a non-constant polynomial over a field is finite. -/
lemma finite_preimage_singleton_eval {k : Type*} [Field k] {P : Polynomial k}
    (hP : P.natDegree ≠ 0) (b : k) : (P.eval ⁻¹' {b}).Finite := by
  have hne : P - Polynomial.C b ≠ 0 := fun h0 ↦
    hP (by simpa [Polynomial.natDegree_sub_C] using congrArg Polynomial.natDegree h0)
  have hroot : P.eval ⁻¹' {b} = {x | (P - Polynomial.C b).IsRoot x} := by
    ext x; simp [Polynomial.IsRoot.def, sub_eq_zero]
  rw [hroot]; exact Polynomial.finite_setOfPred_isRoot hne

/-- Every fiber of a non-constant polynomial over a field has `ncard ≤ P.natDegree`. -/
lemma ncard_preimage_singleton_eval_le {k : Type*} [Field k] {P : Polynomial k}
    (hP : P.natDegree ≠ 0) (b : k) : (P.eval ⁻¹' {b}).ncard ≤ P.natDegree := by
  classical
  have hne : P - Polynomial.C b ≠ 0 := fun h0 ↦
    hP (by simpa [Polynomial.natDegree_sub_C] using congrArg Polynomial.natDegree h0)
  have hsub : P.eval ⁻¹' {b} ⊆ ((P - Polynomial.C b).roots.toFinset : Set k) := fun x hx ↦ by
    simpa [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
      Polynomial.IsRoot.def, sub_eq_zero] using hx
  have hle : (P.eval ⁻¹' {b}).ncard ≤ ((P - Polynomial.C b).roots.toFinset : Set k).ncard :=
    Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at hle
  calc
    (P.eval ⁻¹' {b}).ncard ≤ (P - Polynomial.C b).roots.toFinset.card := hle
    _ ≤ (P - Polynomial.C b).roots.card := Multiset.toFinset_card_le _
    _ ≤ (P - Polynomial.C b).natDegree := Polynomial.card_roots' _
    _ = P.natDegree := Polynomial.natDegree_sub_C

/-- Over an algebraically closed field, every non-constant polynomial is surjective. -/
lemma surjective_eval_of_natDegree_ne_zero {k : Type*} [Field k] [IsAlgClosed k]
    {P : Polynomial k} (hP : P.natDegree ≠ 0) : Function.Surjective P.eval := by
  intro b
  have hnd : (P - Polynomial.C b).natDegree ≠ 0 := by rwa [Polynomial.natDegree_sub_C]
  have hne : P - Polynomial.C b ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hnd)
  have hdeg : (P - Polynomial.C b).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hne]; exact_mod_cast hnd
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (P - Polynomial.C b) hdeg
  exact ⟨x, sub_eq_zero.mp (by simpa [Polynomial.IsRoot.def] using hx)⟩

/-- If `P` is non-constant over an algebraically closed field and `A = P.eval ⁻¹' B`, then
`P.eval '' A = B`. -/
lemma image_eval_eq_of_preimage_eq {k : Type*} [Field k] [IsAlgClosed k] {P : Polynomial k}
    (hP : P.natDegree ≠ 0) {A B : Set k} (h : A = P.eval ⁻¹' B) : P.eval '' A = B := by
  rw [h, Set.image_preimage_eq B (surjective_eval_of_natDegree_ne_zero hP)]

private lemma natDegree_ne_zero_of_preimage_ne {k : Type*} [Field k]
    {A B : Set k} (hAne : A ≠ ∅) (hAuniv : A ≠ Set.univ) {P : Polynomial k}
    (hP : A = P.eval ⁻¹' B) : P.natDegree ≠ 0 := by
  intro hdeg
  obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg
  by_cases hc : c ∈ B
  · exact hAuniv (by rw [hP]; ext x; simp [hc])
  · exact hAne (by rw [hP]; ext x; simp [hc])

/-- Cardinality dichotomy for polynomial reductions between proper nonempty subsets of an
algebraically closed field. -/
theorem polyReducible_cardinality {k : Type*} [Field k] [IsAlgClosed k] {A B : Set k}
    (hAne : A ≠ ∅) (hAuniv : A ≠ Set.univ) (hAB : PolyReducible A B) :
    (A.Finite ∧ B.Finite ∧ B.ncard ≤ A.ncard) ∨
      (A.Infinite ∧ B.Infinite ∧ Cardinal.mk A = Cardinal.mk B) := by
  obtain ⟨P, hP⟩ := hAB
  have hdeg : P.natDegree ≠ 0 := natDegree_ne_zero_of_preimage_ne hAne hAuniv hP
  have himg : P.eval '' A = B := image_eval_eq_of_preimage_eq hdeg hP
  by_cases hAfin : A.Finite
  · exact Or.inl ⟨hAfin, himg ▸ hAfin.image P.eval, by rw [← himg]; exact Set.ncard_image_le hAfin⟩
  · right
    have hBinf : B.Infinite := fun hBfin ↦ hAfin (by
      rw [hP]; exact hBfin.preimage' fun b _ ↦ finite_preimage_singleton_eval hdeg b)
    refine ⟨hAfin, hBinf, le_antisymm ?_ (himg ▸ Cardinal.mk_image_le)⟩
    have hA_eq : A = ⋃ b : B, (P.eval ⁻¹' {(b : k)}) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Subtype.exists]
      exact ⟨fun hx ↦ ⟨P.eval x, himg ▸ ⟨x, hx, rfl⟩, rfl⟩,
        fun ⟨b, hb, hxb⟩ ↦ by rw [hP]; simpa [hxb] using hb⟩
    have hcard_fiber : ∀ b : B, Cardinal.mk (P.eval ⁻¹' {(b : k)}) ≤ Cardinal.aleph0 := fun b ↦ by
      rw [← Set.cast_ncard (finite_preimage_singleton_eval hdeg (b : k))]
      exact Cardinal.natCast_le_aleph0
    have hneB : Nonempty B := hBinf.nonempty.to_subtype
    have hiun : Cardinal.mk A ≤ Cardinal.mk B * Cardinal.aleph0 := by
      conv_lhs => rw [hA_eq]
      exact (Cardinal.mk_iUnion_le _).trans (mul_le_mul_right (ciSup_le hcard_fiber) _)
    have hinfB : Infinite B := hBinf.to_subtype
    have hmul : Cardinal.mk B * Cardinal.aleph0 = Cardinal.mk B := by
      calc
        Cardinal.mk B * Cardinal.aleph0 = Cardinal.mk B * Cardinal.mk (ULift ℕ) := by simp
        _ = max (Cardinal.mk B) (Cardinal.mk (ULift ℕ)) := Cardinal.mul_mk_eq_max
        _ = max (Cardinal.mk B) Cardinal.aleph0 := by simp
        _ = Cardinal.mk B := max_eq_left (Cardinal.aleph0_le_mk B)
    exact hiun.trans_eq hmul

/-- Polynomial bireducible subsets of an algebraically closed field have equal cardinality. -/
theorem PolyBireducible.cardinal_mk_eq {k : Type*} [Field k] [IsAlgClosed k] {A B : Set k}
    (hAB : PolyBireducible A B) : Cardinal.mk A = Cardinal.mk B := by
  by_cases hAe : A = ∅
  · subst hAe; rw [eq_empty_of_polyReducible_empty hAB.2]
  by_cases hAu : A = Set.univ
  · subst hAu; rw [eq_univ_of_polyReducible_univ hAB.2]
  have hBe : B ≠ ∅ := fun h ↦ hAe (eq_empty_of_polyReducible_empty (h ▸ hAB.1))
  have hBu : B ≠ Set.univ := fun h ↦ hAu (eq_univ_of_polyReducible_univ (h ▸ hAB.1))
  rcases polyReducible_cardinality hAe hAu hAB.1 with ⟨hAf, hBf, hBA⟩ | ⟨_, _, heq⟩
  · rcases polyReducible_cardinality hBe hBu hAB.2 with ⟨_, _, hAB'⟩ | ⟨hBi, _, _⟩
    · rw [← Set.cast_ncard hAf, ← Set.cast_ncard hBf, le_antisymm hAB' hBA]
    · exact (hBi hBf).elim
  · exact heq

/-- Polynomial bireducible subsets of an algebraically closed field are simultaneously finite. -/
theorem PolyBireducible.finite_iff {k : Type*} [Field k] [IsAlgClosed k] {A B : Set k}
    (hAB : PolyBireducible A B) : A.Finite ↔ B.Finite := by
  have hmk := hAB.cardinal_mk_eq
  constructor <;> intro h <;> rw [← Set.finite_coe_iff, ← Cardinal.lt_aleph0_iff_finite] at h ⊢
  · rwa [← hmk]
  · rwa [hmk]

/-- Polynomial bireducible subsets of an algebraically closed field have equal `Set.ncard`. -/
theorem PolyBireducible.ncard_eq {k : Type*} [Field k] [IsAlgClosed k] {A B : Set k}
    (hAB : PolyBireducible A B) : A.ncard = B.ncard := by
  by_cases hAf : A.Finite
  · have hBf := hAB.finite_iff.mp hAf
    have hmk : (A.ncard : Cardinal) = (B.ncard : Cardinal) := by
      rw [Set.cast_ncard hAf, Set.cast_ncard hBf]; exact hAB.cardinal_mk_eq
    exact_mod_cast hmk
  · rw [Set.Infinite.ncard hAf, Set.Infinite.ncard (fun h ↦ hAf (hAB.finite_iff.mpr h))]

/-! ### Strata $\mathcal{P}_n$, $\mathcal{P}_\mu$, $\check{\mathcal{P}}_\mu$ and quotients
$\Sigma_n$, $\Sigma_\mu$, $\check{\Sigma}_\mu$ -/

/-- The family $\mathcal{P}_n$ of finite subsets of `k` of cardinality `n`. -/
def FinSubsetSet (k : Type*) (n : ℕ) : Set (Set k) := {A | A.Finite ∧ A.ncard = n}

lemma finSubsetSet_def (k : Type*) (n : ℕ) :
    FinSubsetSet k n = {A | A.Finite ∧ A.ncard = n} := rfl

@[simp, grind =] lemma mem_finSubsetSet_iff {k : Type*} {n : ℕ} {A : Set k} :
    A ∈ FinSubsetSet k n ↔ A.Finite ∧ A.ncard = n := Iff.rfl

/-- `FinSubsetSet k n` is invariant under polynomial bireducibility. -/
lemma mem_finSubsetSet_of_polyBireducible {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}
    {A B : Set k} (hA : A ∈ FinSubsetSet k n) (hAB : PolyBireducible A B) :
    B ∈ FinSubsetSet k n :=
  ⟨hAB.finite_iff.mp hA.1, hAB.ncard_eq.symm.trans hA.2⟩

/-- The family $\mathcal{P}_\mu$ of subsets of `k` of cardinality `μ`. -/
def CardSubsetSet (k : Type u) (μ : Cardinal.{u}) : Set (Set k) :=
  {A : Set k | Cardinal.mk A = μ}

lemma cardSubsetSet_def (k : Type u) (μ : Cardinal.{u}) :
    CardSubsetSet k μ = {A : Set k | Cardinal.mk A = μ} := rfl

@[simp, grind =] lemma mem_cardSubsetSet_iff {k : Type u} {μ : Cardinal.{u}} {A : Set k} :
    A ∈ CardSubsetSet k μ ↔ Cardinal.mk A = μ := Iff.rfl

/-- `CardSubsetSet k μ` is invariant under polynomial bireducibility. -/
lemma mem_cardSubsetSet_of_polyBireducible {k : Type u} [Field k] [IsAlgClosed k]
    {μ : Cardinal.{u}} {A B : Set k} (hA : A ∈ CardSubsetSet k μ) (hAB : PolyBireducible A B) :
    B ∈ CardSubsetSet k μ := hAB.cardinal_mk_eq.symm.trans hA

/-- The family $\check{\mathcal{P}}_\mu$ of subsets of `k` whose complement has cardinality `μ`. -/
def CoCardSubsetSet (k : Type u) (μ : Cardinal.{u}) : Set (Set k) :=
  {A : Set k | Cardinal.mk (Aᶜ : Set k) = μ}

lemma coCardSubsetSet_def (k : Type u) (μ : Cardinal.{u}) :
    CoCardSubsetSet k μ = {A : Set k | Cardinal.mk (Aᶜ : Set k) = μ} := rfl

@[simp, grind =] lemma mem_coCardSubsetSet_iff {k : Type u} {μ : Cardinal.{u}} {A : Set k} :
    A ∈ CoCardSubsetSet k μ ↔ Cardinal.mk (Aᶜ : Set k) = μ := Iff.rfl

lemma mem_coCardSubsetSet_iff_compl_mem {k : Type u} {μ : Cardinal.{u}} {A : Set k} :
    A ∈ CoCardSubsetSet k μ ↔ Aᶜ ∈ CardSubsetSet k μ := Iff.rfl

/-- `CoCardSubsetSet k μ` is invariant under polynomial bireducibility. -/
lemma mem_coCardSubsetSet_of_polyBireducible {k : Type u} [Field k] [IsAlgClosed k]
    {μ : Cardinal.{u}} {A B : Set k} (hA : A ∈ CoCardSubsetSet k μ) (hAB : PolyBireducible A B) :
    B ∈ CoCardSubsetSet k μ :=
  ((polyBireducible_compl_iff A B).mpr hAB).cardinal_mk_eq.symm.trans hA

/-- The poset $\Sigma_n$ of polynomial classes of `n`-element subsets of `k`. -/
def SigmaFin (k : Type*) [CommSemiring k] (n : ℕ) : Type _ :=
  {Θ : PolyClass k // ∃ A ∈ FinSubsetSet k n, PolyClass.mk A = Θ}

lemma sigmaFin_def (k : Type*) [CommSemiring k] (n : ℕ) :
    SigmaFin k n = {Θ : PolyClass k // ∃ A ∈ FinSubsetSet k n, PolyClass.mk A = Θ} := rfl

instance {k : Type*} [CommSemiring k] {n : ℕ} : PartialOrder (SigmaFin k n) :=
  Subtype.partialOrder _

namespace SigmaFin

variable {k : Type*} [CommSemiring k] {n : ℕ}

/-- Construct an element of `SigmaFin k n` from `A ∈ FinSubsetSet k n`. -/
def mk (A : Set k) (hA : A ∈ FinSubsetSet k n) : SigmaFin k n := ⟨PolyClass.mk A, A, hA, rfl⟩

@[ext] lemma ext {Θ Ξ : SigmaFin k n} (h : Θ.1 = Ξ.1) : Θ = Ξ := Subtype.ext h
@[simp, grind =] lemma val_mk (A : Set k) (hA : A ∈ FinSubsetSet k n) :
    (mk A hA).1 = PolyClass.mk A := rfl
@[simp, grind =] lemma val_le_iff (Θ Ξ : SigmaFin k n) : Θ ≤ Ξ ↔ Θ.1 ≤ Ξ.1 := Iff.rfl
@[grind =] lemma mk_le_mk {A B : Set k} (hA : A ∈ FinSubsetSet k n)
    (hB : B ∈ FinSubsetSet k n) : mk A hA ≤ mk B hB ↔ PolyReducible A B := Iff.rfl
@[simp, grind =] lemma mk_eq_mk {A B : Set k} (hA : A ∈ FinSubsetSet k n)
    (hB : B ∈ FinSubsetSet k n) : mk A hA = mk B hB ↔ PolyBireducible A B :=
  ⟨fun h ↦ PolyClass.eq_iff.mp (congrArg Subtype.val h), fun h ↦ ext (PolyClass.eq_iff.mpr h)⟩

/-- Every element of `SigmaFin k n` has a representative in `FinSubsetSet k n`. -/
lemma exists_rep (Θ : SigmaFin k n) :
    ∃ (A : Set k) (hA : A ∈ FinSubsetSet k n), mk A hA = Θ := by
  obtain ⟨A, hA, hΘ⟩ := Θ.2; exact ⟨A, hA, ext hΘ⟩

/-- Any representative of an element of `SigmaFin k n` belongs to `FinSubsetSet k n`. -/
lemma mem_finSubsetSet_of_eq {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}
    (Θ : SigmaFin k n) {B : Set k} (hB : PolyClass.mk B = Θ.1) : B ∈ FinSubsetSet k n := by
  obtain ⟨A, hA, hAΘ⟩ := Θ.2
  exact mem_finSubsetSet_of_polyBireducible hA (PolyClass.eq_iff.mp (hAΘ.trans hB.symm))

end SigmaFin

/-- The poset $\Sigma_\mu$ of polynomial classes of subsets of `k` of cardinality `μ`. -/
def SigmaCard (k : Type u) [CommSemiring k] (μ : Cardinal.{u}) : Type u :=
  {Θ : PolyClass k // ∃ A ∈ CardSubsetSet k μ, PolyClass.mk A = Θ}

instance {k : Type u} [CommSemiring k] {μ : Cardinal.{u}} : PartialOrder (SigmaCard k μ) :=
  Subtype.partialOrder _

namespace SigmaCard

variable {k : Type u} [CommSemiring k] {μ : Cardinal.{u}}

/-- Construct an element of `SigmaCard k μ` from `A ∈ CardSubsetSet k μ`. -/
def mk (A : Set k) (hA : A ∈ CardSubsetSet k μ) : SigmaCard k μ := ⟨PolyClass.mk A, A, hA, rfl⟩

@[ext] lemma ext {Θ Ξ : SigmaCard k μ} (h : Θ.1 = Ξ.1) : Θ = Ξ := Subtype.ext h
@[simp, grind =] lemma val_mk (A : Set k) (hA : A ∈ CardSubsetSet k μ) :
    (mk A hA).1 = PolyClass.mk A := rfl
@[simp, grind =] lemma val_le_iff (Θ Ξ : SigmaCard k μ) : Θ ≤ Ξ ↔ Θ.1 ≤ Ξ.1 := Iff.rfl

/-- Any representative of an element of `SigmaCard k μ` belongs to `CardSubsetSet k μ`. -/
lemma mem_cardSubsetSet_of_eq {k : Type u} [Field k] [IsAlgClosed k] {μ : Cardinal.{u}}
    (Θ : SigmaCard k μ) {B : Set k} (hB : PolyClass.mk B = Θ.1) : B ∈ CardSubsetSet k μ := by
  obtain ⟨A, hA, hAΘ⟩ := Θ.2
  exact mem_cardSubsetSet_of_polyBireducible hA (PolyClass.eq_iff.mp (hAΘ.trans hB.symm))

end SigmaCard

/-- The poset $\check{\Sigma}_\mu$ of polynomial classes with complement cardinality `μ`. -/
def CoSigmaCard (k : Type u) [CommSemiring k] (μ : Cardinal.{u}) : Type u :=
  {Θ : PolyClass k // ∃ A ∈ CoCardSubsetSet k μ, PolyClass.mk A = Θ}

instance {k : Type u} [CommSemiring k] {μ : Cardinal.{u}} : PartialOrder (CoSigmaCard k μ) :=
  Subtype.partialOrder _

namespace CoSigmaCard

variable {k : Type u} [CommSemiring k] {μ : Cardinal.{u}}

/-- Construct an element of `CoSigmaCard k μ` from `A ∈ CoCardSubsetSet k μ`. -/
def mk (A : Set k) (hA : A ∈ CoCardSubsetSet k μ) : CoSigmaCard k μ := ⟨PolyClass.mk A, A, hA, rfl⟩

@[ext] lemma ext {Θ Ξ : CoSigmaCard k μ} (h : Θ.1 = Ξ.1) : Θ = Ξ := Subtype.ext h
@[simp, grind =] lemma val_mk (A : Set k) (hA : A ∈ CoCardSubsetSet k μ) :
    (mk A hA).1 = PolyClass.mk A := rfl
@[simp, grind =] lemma val_le_iff (Θ Ξ : CoSigmaCard k μ) : Θ ≤ Ξ ↔ Θ.1 ≤ Ξ.1 := Iff.rfl

/-- Any representative of an element of `CoSigmaCard k μ` belongs to `CoCardSubsetSet k μ`. -/
lemma mem_coCardSubsetSet_of_eq {k : Type u} [Field k] [IsAlgClosed k] {μ : Cardinal.{u}}
    (Θ : CoSigmaCard k μ) {B : Set k} (hB : PolyClass.mk B = Θ.1) :
    B ∈ CoCardSubsetSet k μ := by
  obtain ⟨A, hA, hAΘ⟩ := Θ.2
  exact mem_coCardSubsetSet_of_polyBireducible hA (PolyClass.eq_iff.mp (hAΘ.trans hB.symm))

end CoSigmaCard

/-- Order isomorphism `SigmaCard k μ ≃o CoSigmaCard k μ` induced by complementation. -/
def complOrderIsoSigmaCard (k : Type u) [CommSemiring k] (μ : Cardinal.{u}) :
    SigmaCard k μ ≃o CoSigmaCard k μ where
  toFun Θ := ⟨Θ.1.compl, by
    obtain ⟨A, hA, hΘ⟩ := Θ.2
    exact ⟨Aᶜ, by simpa [mem_coCardSubsetSet_iff_compl_mem] using hA, by rw [← hΘ]; rfl⟩⟩
  invFun Θ := ⟨Θ.1.compl, by
    obtain ⟨A, hA, hΘ⟩ := Θ.2
    exact ⟨Aᶜ, hA, by rw [← hΘ]; rfl⟩⟩
  left_inv Θ := SigmaCard.ext (PolyClass.compl_compl Θ.1)
  right_inv Θ := CoSigmaCard.ext (PolyClass.compl_compl Θ.1)
  map_rel_iff' := PolyClass.compl_le_compl

@[simp, grind =]
lemma complOrderIsoSigmaCard_apply {k : Type u} [CommSemiring k] {μ : Cardinal.{u}}
    (A : Set k) (hA : A ∈ CardSubsetSet k μ) :
    complOrderIsoSigmaCard k μ (SigmaCard.mk A hA) =
      CoSigmaCard.mk Aᶜ (by simpa [mem_coCardSubsetSet_iff_compl_mem] using hA) := rfl

@[simp, grind =]
lemma complOrderIsoSigmaCard_symm_apply {k : Type u} [CommSemiring k] {μ : Cardinal.{u}}
    (A : Set k) (hA : A ∈ CoCardSubsetSet k μ) :
    (complOrderIsoSigmaCard k μ).symm (CoSigmaCard.mk A hA) = SigmaCard.mk Aᶜ hA := rfl

end AlgClosedCardinality

/-! ### The group $\mathcal{L}$ of linear polynomials and its action $\alpha$ -/

section LinearPoly

/-- The group $\mathcal{L}$ of linear polynomials $c X + c'$ ($c \neq 0$) under composition. -/
@[ext]
structure LinearPoly (k : Type*) [Field k] where
  /-- Linear coefficient $c$. -/
  coeff : k
  /-- Constant coefficient $c'$. -/
  const : k
  /-- Non-vanishing condition $c \neq 0$. -/
  coeff_ne_zero : coeff ≠ 0

namespace LinearPoly

variable {k : Type*} [Field k]

instance : Group (LinearPoly k) where
  one := ⟨1, 0, one_ne_zero⟩
  mul L₁ L₂ := ⟨L₁.coeff * L₂.coeff, L₁.coeff * L₂.const + L₁.const,
    mul_ne_zero L₁.coeff_ne_zero L₂.coeff_ne_zero⟩
  inv L := ⟨L.coeff⁻¹, -(L.coeff⁻¹ * L.const), inv_ne_zero L.coeff_ne_zero⟩
  mul_assoc L₁ L₂ L₃ := by
    ext
    · change (L₁.coeff * L₂.coeff) * L₃.coeff = L₁.coeff * (L₂.coeff * L₃.coeff); ring
    · change (L₁.coeff * L₂.coeff) * L₃.const + (L₁.coeff * L₂.const + L₁.const) =
        L₁.coeff * (L₂.coeff * L₃.const + L₂.const) + L₁.const; ring
  one_mul L := by
    ext <;> [change 1 * L.coeff = L.coeff; change 1 * L.const + 0 = L.const] <;> ring
  mul_one L := by
    ext <;> [change L.coeff * 1 = L.coeff; change L.coeff * 0 + L.const = L.const] <;> ring
  inv_mul_cancel L := by
    ext
    · change L.coeff⁻¹ * L.coeff = 1; exact inv_mul_cancel₀ L.coeff_ne_zero
    · change L.coeff⁻¹ * L.const + -(L.coeff⁻¹ * L.const) = 0; ring

@[simp, grind =] lemma coeff_one : (1 : LinearPoly k).coeff = 1 := rfl
@[simp, grind =] lemma const_one : (1 : LinearPoly k).const = 0 := rfl
@[simp, grind =] lemma coeff_mul (L₁ L₂ : LinearPoly k) :
    (L₁ * L₂).coeff = L₁.coeff * L₂.coeff := rfl
@[simp, grind =] lemma const_mul (L₁ L₂ : LinearPoly k) :
    (L₁ * L₂).const = L₁.coeff * L₂.const + L₁.const := rfl
@[simp, grind =] lemma coeff_inv (L : LinearPoly k) : L⁻¹.coeff = L.coeff⁻¹ := rfl
@[simp, grind =] lemma const_inv (L : LinearPoly k) : L⁻¹.const = -(L.coeff⁻¹ * L.const) := rfl

/-- Embed a linear polynomial into `Polynomial k`. -/
noncomputable def toPoly (L : LinearPoly k) : Polynomial k :=
  Polynomial.C L.coeff * Polynomial.X + Polynomial.C L.const

lemma toPoly_def (L : LinearPoly k) :
    L.toPoly = Polynomial.C L.coeff * Polynomial.X + Polynomial.C L.const := rfl

/-- Evaluate a linear polynomial at `x : k`. -/
def eval (L : LinearPoly k) (x : k) : k := L.coeff * x + L.const

lemma eval_def (L : LinearPoly k) (x : k) : L.eval x = L.coeff * x + L.const := rfl

@[simp, grind =] lemma eval_toPoly (L : LinearPoly k) (x : k) :
    L.toPoly.eval x = L.eval x := by simp [toPoly_def, eval_def]
@[simp, grind =] lemma toPoly_one : (1 : LinearPoly k).toPoly = Polynomial.X := by simp [toPoly_def]

@[simp, grind =]
lemma toPoly_mul (L₁ L₂ : LinearPoly k) : (L₁ * L₂).toPoly = L₁.toPoly.comp L₂.toPoly := by
  simp only [toPoly_def, coeff_mul, const_mul, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp, map_mul, map_add]
  ring

@[simp, grind =] lemma eval_one (x : k) : (1 : LinearPoly k).eval x = x := by simp [eval_def]
@[simp, grind =] lemma eval_mul (L₁ L₂ : LinearPoly k) (x : k) :
    (L₁ * L₂).eval x = L₁.eval (L₂.eval x) := by simp [eval_def]; ring

/-- Evaluation formula for the inverse linear polynomial. -/
lemma eval_inv (L : LinearPoly k) (x : k) : L⁻¹.eval x = L.coeff⁻¹ * (x - L.const) := by
  simp [eval_def]; ring

@[simp, grind =] lemma inv_eval_eval (L : LinearPoly k) (x : k) :
    L⁻¹.eval (L.eval x) = x := by rw [← eval_mul, inv_mul_cancel, eval_one]
@[simp, grind =] lemma eval_inv_eval (L : LinearPoly k) (x : k) :
    L.eval (L⁻¹.eval x) = x := by rw [← eval_mul, mul_inv_cancel, eval_one]
@[simp, grind =] lemma natDegree_toPoly (L : LinearPoly k) : L.toPoly.natDegree = 1 := by
  rw [toPoly_def, Polynomial.natDegree_eq_one]; exact ⟨L.coeff, L.coeff_ne_zero, L.const, rfl⟩

/-- `LinearPoly.toPoly` is injective. -/
lemma toPoly_injective : Function.Injective (toPoly (k := k)) := by
  intro L₁ L₂ h
  have h1 := congrArg (fun p : Polynomial k ↦ p.coeff 1) h
  have h0 := congrArg (fun p : Polynomial k ↦ p.coeff 0) h
  simp only [toPoly_def, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_zero, Polynomial.coeff_C_succ, add_zero] at h1 h0
  simp only [ite_true] at h1
  simp only [zero_ne_one, ite_false, zero_add] at h0
  exact LinearPoly.ext h1 h0

/-- Evaluation of a linear polynomial is injective. -/
lemma eval_injective (L : LinearPoly k) : Function.Injective L.eval := fun _ _ h ↦ by
  simpa using congrArg L⁻¹.eval h

/-- Evaluation of a linear polynomial is surjective. -/
lemma eval_surjective (L : LinearPoly k) : Function.Surjective L.eval :=
  fun y ↦ ⟨L⁻¹.eval y, L.eval_inv_eval y⟩

/-- Evaluation of a linear polynomial is bijective. -/
lemma eval_bijective (L : LinearPoly k) : Function.Bijective L.eval :=
  ⟨L.eval_injective, L.eval_surjective⟩

/-- Equivalence `k ≃ k` induced by evaluation of a linear polynomial. -/
def toEquiv (L : LinearPoly k) : k ≃ k where
  toFun := L.eval; invFun := L⁻¹.eval; left_inv := L.inv_eval_eval; right_inv := L.eval_inv_eval

@[simp, grind =] lemma toEquiv_apply (L : LinearPoly k) (x : k) : L.toEquiv x = L.eval x := rfl
@[simp, grind =] lemma toEquiv_symm_apply (L : LinearPoly k) (x : k) :
    L.toEquiv.symm x = L⁻¹.eval x := rfl

/-- Every polynomial of degree `1` comes from a `LinearPoly k`. -/
lemma exists_linearPoly_of_natDegree_eq_one {P : Polynomial k} (hP : P.natDegree = 1) :
    ∃ L : LinearPoly k, L.toPoly = P := by
  obtain ⟨c, hc, c', rfl⟩ := Polynomial.natDegree_eq_one.mp hP; exact ⟨⟨c, c', hc⟩, rfl⟩

/-- Two linear polynomials agreeing at two distinct points are equal. -/
lemma ext_of_eval_eq {L₁ L₂ : LinearPoly k} {a₁ a₂ : k} (hne : a₁ ≠ a₂)
    (h₁ : L₁.eval a₁ = L₂.eval a₁) (h₂ : L₁.eval a₂ = L₂.eval a₂) : L₁ = L₂ := by
  simp only [eval_def] at h₁ h₂
  have hsub : (L₁.coeff - L₂.coeff) * (a₁ - a₂) = 0 := by linear_combination h₁ - h₂
  have hcoeff : L₁.coeff = L₂.coeff :=
    sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hne))
  exact LinearPoly.ext hcoeff (by linear_combination h₁ - hcoeff * a₁)

@[simp, grind =]
lemma coeff_pow (L : LinearPoly k) : ∀ j : ℕ, (L ^ j).coeff = L.coeff ^ j
  | 0 => by simp
  | j + 1 => by rw [pow_succ', coeff_mul, coeff_pow L j, pow_succ']

/-- Constant coefficient of `L ^ j` for `j : ℕ`. -/
lemma const_pow (L : LinearPoly k) :
    ∀ j : ℕ, (L ^ j).const = (∑ i ∈ Finset.range j, L.coeff ^ i) * L.const
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ', const_mul, const_pow L j, Finset.sum_range_succ', pow_zero, add_mul, one_mul]
    have hmul : L.coeff * ((∑ i ∈ Finset.range j, L.coeff ^ i) * L.const) =
        (∑ i ∈ Finset.range j, L.coeff ^ (i + 1)) * L.const := by
      rw [← mul_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ (pow_succ' L.coeff i).symm
    rw [hmul, add_comm]

/-- Evaluation formula for `L ^ j` (`j : ℕ`). -/
lemma eval_pow (L : LinearPoly k) (j : ℕ) (x : k) :
    (L ^ j).eval x = L.coeff ^ j * x + (∑ i ∈ Finset.range j, L.coeff ^ i) * L.const := by
  rw [eval_def, coeff_pow, const_pow]

/-- Polynomial formula for `L ^ j` (`j : ℕ`). -/
lemma toPoly_pow (L : LinearPoly k) (j : ℕ) :
    (L ^ j).toPoly = Polynomial.C (L.coeff ^ j) * Polynomial.X +
      Polynomial.C ((∑ i ∈ Finset.range j, L.coeff ^ i) * L.const) := by
  rw [toPoly_def, coeff_pow, const_pow]

/-- Constant coefficient of `L ^ j` when `L.coeff ≠ 1`. -/
lemma const_pow_of_ne_one (L : LinearPoly k) (hc : L.coeff ≠ 1) (j : ℕ) :
    (L ^ j).const = (L.coeff ^ j - 1) / (L.coeff - 1) * L.const := by
  rw [const_pow, eq_div_of_mul_eq (sub_ne_zero.mpr hc) (geom_sum_mul L.coeff j)]

/-- Evaluation formula for `L ^ j` when `L.coeff ≠ 1`. -/
lemma eval_pow_of_ne_one (L : LinearPoly k) (hc : L.coeff ≠ 1) (j : ℕ) (x : k) :
    (L ^ j).eval x = L.coeff ^ j * x + (L.coeff ^ j - 1) / (L.coeff - 1) * L.const := by
  rw [eval_def, coeff_pow, const_pow_of_ne_one L hc]

/-- Polynomial formula for `L ^ j` when `L.coeff ≠ 1`. -/
lemma toPoly_pow_of_ne_one (L : LinearPoly k) (hc : L.coeff ≠ 1) (j : ℕ) :
    (L ^ j).toPoly = Polynomial.C (L.coeff ^ j) * Polynomial.X +
      Polynomial.C ((L.coeff ^ j - 1) / (L.coeff - 1) * L.const) := by
  rw [toPoly_def, coeff_pow, const_pow_of_ne_one L hc]

/-- Point action of `LinearPoly k` on `k` via evaluation. -/
instance : MulAction (LinearPoly k) k where
  smul L x := L.eval x
  one_smul x := eval_one x
  mul_smul L₁ L₂ x := eval_mul L₁ L₂ x

@[simp, grind =] lemma smul_point_def (L : LinearPoly k) (x : k) : L • x = L.eval x := rfl

/-- Action $\alpha$ of `LinearPoly k` on `Set k` via direct image $L \cdot A = L(A)$. -/
instance : MulAction (LinearPoly k) (Set k) where
  smul L A := L.eval '' A
  one_smul A := by change (1 : LinearPoly k).eval '' A = A; simp [eval_one]
  mul_smul L₁ L₂ A := by
    change (L₁ * L₂).eval '' A = L₁.eval '' (L₂.eval '' A)
    ext y; simp only [Set.mem_image, eval_mul]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨L₂.eval x, ⟨x, hx, rfl⟩, h⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩

@[simp, grind =] lemma smul_set_def (L : LinearPoly k) (A : Set k) : L • A = L.eval '' A := rfl

/-- Action $\alpha$ preserves `FinSubsetSet k n`. -/
lemma smul_mem_finSubsetSet {n : ℕ} (L : LinearPoly k) {A : Set k}
    (hA : A ∈ FinSubsetSet k n) : L • A ∈ FinSubsetSet k n := by
  refine ⟨hA.1.image L.eval, ?_⟩
  change (L.eval '' A).ncard = n
  rw [Set.ncard_image_of_injective A L.eval_injective, hA.2]

/-- Restricted action $\alpha$ of `LinearPoly k` on `FinSubsetSet k n`. -/
instance {n : ℕ} : MulAction (LinearPoly k) (FinSubsetSet k n) where
  smul L A := ⟨L • A.1, smul_mem_finSubsetSet L A.2⟩
  one_smul A := Subtype.ext (one_smul (LinearPoly k) A.1)
  mul_smul L₁ L₂ A := Subtype.ext (mul_smul L₁ L₂ A.1)

@[simp, grind =]
lemma coe_smul_finSubsetSet {n : ℕ} (L : LinearPoly k) (A : FinSubsetSet k n) :
    ((L • A : FinSubsetSet k n) : Set k) = L • (A : Set k) := rfl

/-- Preimage and image equivalence for linear polynomials: `A = L.eval ⁻¹' B ↔ L • A = B`. -/
lemma preimage_eq_iff_image_eq (L : LinearPoly k) (A B : Set k) :
    A = L.eval ⁻¹' B ↔ L • A = B := by
  rw [smul_set_def]
  exact ⟨fun h ↦ h ▸ Set.image_preimage_eq B L.eval_surjective,
    fun h ↦ h ▸ (Set.preimage_image_eq A L.eval_injective).symm⟩

/-- If `L • A = B`, then `A` polynomially reduces to `B`. -/
lemma polyReducible_of_smul (L : LinearPoly k) {A B : Set k} (h : L • A = B) :
    PolyReducible A B :=
  ⟨L.toPoly, by simpa only [eval_toPoly] using (preimage_eq_iff_image_eq L A B).mpr h⟩

/-- If `L • A = B`, then `A` and `B` are polynomially bireducible. -/
lemma polyBireducible_of_smul (L : LinearPoly k) {A B : Set k} (h : L • A = B) :
    PolyBireducible A B :=
  ⟨polyReducible_of_smul L h, polyReducible_of_smul L⁻¹ (by rw [← h, inv_smul_smul])⟩

end LinearPoly

/-- Counterexample showing that the literal sum $\sum_{i \le j} c^i$ in `\label{2012202218}`
disagrees with the constant term of `L ^ 1` over any characteristic-zero field. -/
theorem erratum_2012202218_literal_ne (k : Type*) [Field k] [CharZero k] :
    let L : LinearPoly k := ⟨2, 1, two_ne_zero⟩
    (L ^ 1).eval 0 ≠ L.coeff ^ 1 * 0 + (∑ i ∈ Finset.range (1 + 1), L.coeff ^ i) * L.const := by
  intro L
  simp only [pow_one, mul_zero, zero_add, LinearPoly.eval_def, Finset.sum_range_succ,
    Finset.sum_range_zero, pow_zero, mul_one, L]
  norm_num

end LinearPoly

/-! ### Reducibility on finite sets -/

section FiniteSets

private noncomputable def linearPolyOfPair {k : Type*} [Field k]
    {a₁ a₂ b₁ b₂ : k} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) : LinearPoly k :=
  ⟨(b₁ - b₂) / (a₁ - a₂), b₁ - ((b₁ - b₂) / (a₁ - a₂)) * a₁,
    div_ne_zero (sub_ne_zero.mpr hb) (sub_ne_zero.mpr ha)⟩

private lemma linearPolyOfPair_eval_left {k : Type*} [Field k]
    {a₁ a₂ b₁ b₂ : k} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    (linearPolyOfPair ha hb).eval a₁ = b₁ := by
  simp only [LinearPoly.eval_def, linearPolyOfPair]; ring

private lemma linearPolyOfPair_eval_right {k : Type*} [Field k]
    {a₁ a₂ b₁ b₂ : k} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    (linearPolyOfPair ha hb).eval a₂ = b₂ := by
  simp only [LinearPoly.eval_def, linearPolyOfPair]
  have ha' : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr ha
  field_simp [ha']; ring

private lemma preimage_linearPolyOfPair {k : Type*} [Field k]
    {a₁ a₂ b₁ b₂ : k} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ({a₁, a₂} : Set k) = (linearPolyOfPair ha hb).eval ⁻¹' {b₁, b₂} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl) <;> [left; right] <;>
      [exact linearPolyOfPair_eval_left ha hb; exact linearPolyOfPair_eval_right ha hb]
  · rintro (hx | hx) <;> [left; right] <;> exact (linearPolyOfPair ha hb).eval_injective
      (hx.trans (by first | exact (linearPolyOfPair_eval_left ha hb).symm |
        exact (linearPolyOfPair_eval_right ha hb).symm))

/-- Initial segment property: if `B` is finite and `A` polynomially reduces to `B`, then `A = univ`
or `A` is finite. -/
theorem eq_univ_or_finite_of_polyReducible_of_finite {k : Type*} [Field k] {A B : Set k}
    (hB : B.Finite) (hAB : PolyReducible A B) : A = Set.univ ∨ A.Finite := by
  obtain ⟨f, hfcont, rfl⟩ := hAB.exists_continuous_cofinite
  have hBclosed : @IsClosed k TopologicalSpace.cofinite B := isClosed_cofinite_iff.mpr (Or.inr hB)
  exact isClosed_cofinite_iff.mp
    (@IsClosed.preimage k k TopologicalSpace.cofinite TopologicalSpace.cofinite
      f hfcont B hBclosed)

/-- No `n`-element set (`n ≥ 1`) polynomially reduces to an `m`-element set (`n < m`) over an
algebraically closed field. -/
theorem not_polyReducible_of_finSubsetSet_lt {k : Type*} [Field k] [IsAlgClosed k]
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) {A B : Set k}
    (hA : A ∈ FinSubsetSet k n) (hB : B ∈ FinSubsetSet k m) : ¬ PolyReducible A B := by
  intro hAB
  have hAne : A ≠ ∅ := fun hAe ↦ by
    have h0 : n = 0 := hA.2.symm.trans (hAe ▸ Set.ncard_empty k); omega
  have hAuniv : A ≠ Set.univ := fun hAu ↦ (hAu ▸ Set.infinite_univ : A.Infinite) hA.1
  rcases polyReducible_cardinality hAne hAuniv hAB with ⟨_, _, hBA⟩ | ⟨hAinf, _, _⟩
  · rw [hA.2, hB.2] at hBA; omega
  · exact hAinf hA.1

/-- Every finite set in `FinSubsetSet k n` (in particular for `n ≥ 1`) polynomially reduces to any
singleton set. -/
theorem polyReducible_finSubsetSet_one {k : Type*} [Field k] {n : ℕ}
    {A B : Set k} (hA : A ∈ FinSubsetSet k n) (hB : B ∈ FinSubsetSet k 1) :
    PolyReducible A B := by
  classical
  have hBe : B.encard = 1 := by rw [← hB.1.cast_ncard_eq, hB.2, Nat.cast_one]
  obtain ⟨b, rfl⟩ := Set.encard_eq_one.mp hBe
  refine ⟨(∏ a ∈ hA.1.toFinset, (Polynomial.X - Polynomial.C a)) + Polynomial.C b, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Polynomial.eval_add, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, add_eq_right,
    Finset.prod_eq_zero_iff, Set.Finite.mem_toFinset, sub_eq_zero]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨a, ha, hax⟩ ↦ hax ▸ ha⟩

/-- Explicit linear polynomial witnessing reduction between two `2`-element subsets of a field. -/
theorem exists_linearPoly_of_finSubsetSet_two {k : Type*} [Field k] {A B : Set k}
    (hA : A ∈ FinSubsetSet k 2) (hB : B ∈ FinSubsetSet k 2) :
    ∃ L : LinearPoly k, A = L.eval ⁻¹' B ∧ B = L⁻¹.eval ⁻¹' A := by
  have hAe : A.encard = 2 := by rw [← hA.1.cast_ncard_eq, hA.2]; rfl
  have hBe : B.encard = 2 := by rw [← hB.1.cast_ncard_eq, hB.2]; rfl
  obtain ⟨a₁, a₂, ha, rfl⟩ := Set.encard_eq_two.mp hAe
  obtain ⟨b₁, b₂, hb, rfl⟩ := Set.encard_eq_two.mp hBe
  let L := linearPolyOfPair ha hb
  have hpre : ({a₁, a₂} : Set k) = L.eval ⁻¹' {b₁, b₂} := preimage_linearPolyOfPair ha hb
  have hsmul : L • ({a₁, a₂} : Set k) = {b₁, b₂} :=
    (L.preimage_eq_iff_image_eq {a₁, a₂} {b₁, b₂}).mp hpre
  exact ⟨L, hpre, (L⁻¹.preimage_eq_iff_image_eq {b₁, b₂} {a₁, a₂}).mpr
    (by rw [← hsmul, inv_smul_smul])⟩

/-- Any two `2`-element subsets of a field `k` are polynomially bireducible. -/
theorem polyBireducible_of_finSubsetSet_two {k : Type*} [Field k] {A B : Set k}
    (hA : A ∈ FinSubsetSet k 2) (hB : B ∈ FinSubsetSet k 2) : PolyBireducible A B := by
  obtain ⟨L, hAB, hBA⟩ := exists_linearPoly_of_finSubsetSet_two hA hB
  exact ⟨⟨L.toPoly, by simpa only [LinearPoly.eval_toPoly] using hAB⟩,
    ⟨L⁻¹.toPoly, by simpa only [LinearPoly.eval_toPoly] using hBA⟩⟩

/-- `SigmaFin k 1` is nonempty over any field `k`. -/
theorem sigmaFin_one_nonempty (k : Type*) [Field k] : Nonempty (SigmaFin k 1) :=
  ⟨SigmaFin.mk {0} ⟨Set.finite_singleton 0, Set.ncard_singleton 0⟩⟩

/-- `SigmaFin k 1` is a subsingleton over any field `k`. -/
theorem sigmaFin_one_subsingleton (k : Type*) [Field k] : Subsingleton (SigmaFin k 1) where
  allEq Θ Ξ := by
    obtain ⟨A, hA, rfl⟩ := Θ.exists_rep; obtain ⟨B, hB, rfl⟩ := Ξ.exists_rep
    rw [SigmaFin.mk_eq_mk]
    exact ⟨polyReducible_finSubsetSet_one hA hB, polyReducible_finSubsetSet_one hB hA⟩

/-- `SigmaFin k 2` is nonempty over any field `k`. -/
theorem sigmaFin_two_nonempty (k : Type*) [Field k] : Nonempty (SigmaFin k 2) :=
  ⟨SigmaFin.mk {0, 1} ⟨(Set.finite_singleton 1).insert 0, Set.ncard_pair zero_ne_one⟩⟩

/-- `SigmaFin k 2` is a subsingleton over any field `k`. -/
theorem sigmaFin_two_subsingleton (k : Type*) [Field k] : Subsingleton (SigmaFin k 2) where
  allEq Θ Ξ := by
    obtain ⟨A, hA, rfl⟩ := Θ.exists_rep; obtain ⟨B, hB, rfl⟩ := Ξ.exists_rep
    rw [SigmaFin.mk_eq_mk]; exact polyBireducible_of_finSubsetSet_two hA hB

instance (k : Type*) [Field k] : Unique (SigmaFin k 1) where
  default := SigmaFin.mk {0} ⟨Set.finite_singleton 0, Set.ncard_singleton 0⟩
  uniq Θ := (sigmaFin_one_subsingleton k).allEq Θ _

instance (k : Type*) [Field k] : Unique (SigmaFin k 2) where
  default := SigmaFin.mk {0, 1} ⟨(Set.finite_singleton 1).insert 0, Set.ncard_pair zero_ne_one⟩
  uniq Θ := (sigmaFin_two_subsingleton k).allEq Θ _

/-- Equivalence `SigmaFin k 1 ≃ Unit`. -/
def sigmaFinOneEquivUnit (k : Type*) [Field k] : SigmaFin k 1 ≃ Unit where
  toFun _ := (); invFun _ := default
  left_inv Θ := (sigmaFin_one_subsingleton k).allEq _ Θ; right_inv _ := rfl

/-- Equivalence `SigmaFin k 2 ≃ Unit`. -/
def sigmaFinTwoEquivUnit (k : Type*) [Field k] : SigmaFin k 2 ≃ Unit where
  toFun _ := (); invFun _ := default
  left_inv Θ := (sigmaFin_two_subsingleton k).allEq _ Θ; right_inv _ := rfl

/-- Over an algebraically closed field of characteristic `0`, any polynomial reducing one
`n`-element set (`n ≥ 2`) to another has degree `1`. -/
theorem natDegree_eq_one_of_finSubsetSet_preimage {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 2 ≤ n) {A B : Set k}
    (hA : A ∈ FinSubsetSet k n) (hB : B ∈ FinSubsetSet k n) {P : Polynomial k}
    (hP : A = P.eval ⁻¹' B) : P.natDegree = 1 := by
  have hAne : A ≠ ∅ := fun hAe ↦ by
    have h0 : n = 0 := hA.2.symm.trans (hAe ▸ Set.ncard_empty k); omega
  have hAuniv : A ≠ Set.univ := fun hAu ↦ (hAu ▸ Set.infinite_univ : A.Infinite) hA.1
  have hdeg_ne : P.natDegree ≠ 0 := natDegree_ne_zero_of_preimage_ne hAne hAuniv hP
  have himg : P.eval '' A = B := image_eval_eq_of_preimage_eq hdeg_ne hP
  have hinj : Set.InjOn P.eval A :=
    Set.injOn_of_ncard_image_eq (by rw [himg, hA.2, hB.2]) hA.1
  have h1_lt : 1 < A.encard := by
    rw [← hA.1.cast_ncard_eq, hA.2]; exact_mod_cast (by omega : 1 < n)
  obtain ⟨a₁, a₂, ha₁, ha₂, hne⟩ := Set.one_lt_encard_iff.mp h1_lt
  by_contra hdeg_ne_one
  have hgt : 1 < P.natDegree := by omega
  set γ : ℕ := P.natDegree
  have hsplit : ∀ a ∈ A, P - Polynomial.C (P.eval a) =
      Polynomial.C P.leadingCoeff * (Polynomial.X - Polynomial.C a) ^ γ := by
    intro a ha
    have hroots_eq : (P - Polynomial.C (P.eval a)).roots = Multiset.replicate γ a := by
      rw [Multiset.eq_replicate]
      refine ⟨by rw [IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_sub_C], ?_⟩
      intro x hx
      have hx_eval : P.eval x = P.eval a := by
        simpa [Polynomial.IsRoot.def, sub_eq_zero] using Polynomial.isRoot_of_mem_roots hx
      have hxA : x ∈ A := by
        rw [hP]; simpa [hx_eval] using (himg ▸ ⟨a, ha, rfl⟩ : P.eval a ∈ B)
      exact hinj hxA ha hx_eval
    have hlead : (P - Polynomial.C (P.eval a)).leadingCoeff = P.leadingCoeff := by
      apply Polynomial.leadingCoeff_sub_of_degree_lt
      calc
        (Polynomial.C (P.eval a)).degree ≤ 0 := Polynomial.degree_C_le
        _ < 1 := by simp
        _ < P.degree := by
          rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt (by omega))]
          exact_mod_cast hgt
    calc
      P - Polynomial.C (P.eval a)
          = Polynomial.C (P - Polynomial.C (P.eval a)).leadingCoeff *
              ((P - Polynomial.C (P.eval a)).roots.map (Polynomial.X - Polynomial.C ·)).prod :=
            (IsAlgClosed.splits _).eq_prod_roots
      _ = Polynomial.C P.leadingCoeff * (Polynomial.X - Polynomial.C a) ^ γ := by
          rw [hlead, hroots_eq, Multiset.map_replicate, Multiset.prod_replicate]
  have hdiff : Polynomial.C (P.eval a₂ - P.eval a₁) =
      Polynomial.C P.leadingCoeff *
        ((Polynomial.X - Polynomial.C a₁) ^ γ - (Polynomial.X - Polynomial.C a₂) ^ γ) := by
    rw [map_sub]
    have h1 := hsplit a₁ ha₁
    have h2 := hsplit a₂ ha₂
    linear_combination h1 - h2
  have hcoeff := congrArg (fun p : Polynomial k ↦ p.coeff (γ - 1)) hdiff
  have hlhs : (Polynomial.C (P.eval a₂ - P.eval a₁)).coeff (γ - 1) = 0 :=
    Polynomial.coeff_C_of_ne_zero (by omega)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : γ ≠ 0)
  have hm1 : γ = m + 1 := hm
  have hpow_coeff : ∀ a : k, ((Polynomial.X - Polynomial.C a) ^ γ).coeff (γ - 1) = -a * γ := by
    intro a
    rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.coeff_X_add_C_pow, hm1,
      Nat.add_sub_cancel, Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]
  rw [hlhs, Polynomial.coeff_C_mul, Polynomial.coeff_sub, hpow_coeff a₁, hpow_coeff a₂] at hcoeff
  have hfac : P.leadingCoeff * (γ : k) * (a₂ - a₁) = 0 := by linear_combination -hcoeff
  have hlead_ne : P.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt (by omega))
  exact mul_ne_zero (mul_ne_zero hlead_ne (Nat.cast_ne_zero.mpr (by omega)))
    (sub_ne_zero.mpr hne.symm) hfac

/-- Over an algebraically closed field of characteristic `0`, any polynomial reducing one
`n`-element set (`n ≥ 2`) to another comes from a `LinearPoly k`. -/
theorem exists_linearPoly_of_finSubsetSet_preimage {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 2 ≤ n) {A B : Set k}
    (hA : A ∈ FinSubsetSet k n) (hB : B ∈ FinSubsetSet k n) {P : Polynomial k}
    (hP : A = P.eval ⁻¹' B) : ∃ L : LinearPoly k, L.toPoly = P :=
  LinearPoly.exists_linearPoly_of_natDegree_eq_one
    (natDegree_eq_one_of_finSubsetSet_preimage hn hA hB hP)

/-- Over an algebraically closed field of characteristic `0`, polynomial reducibility on
`FinSubsetSet k n` collapses to polynomial bireducibility. -/
theorem polyBireducible_of_polyReducible_finSubsetSet {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} {A B : Set k} (hA : A ∈ FinSubsetSet k n)
    (hB : B ∈ FinSubsetSet k n) (hAB : PolyReducible A B) : PolyBireducible A B := by
  rcases le_or_gt 2 n with hn2 | hnlt
  · obtain ⟨P, hP⟩ := hAB
    obtain ⟨L, rfl⟩ := exists_linearPoly_of_finSubsetSet_preimage hn2 hA hB hP
    exact LinearPoly.polyBireducible_of_smul L
      ((L.preimage_eq_iff_image_eq A B).mp (by simpa only [LinearPoly.eval_toPoly] using hP))
  · interval_cases n
    · rw [(Set.ncard_eq_zero hA.1).mp hA.2, (Set.ncard_eq_zero hB.1).mp hB.2]
      exact PolyBireducible.refl ∅
    · exact ⟨hAB, polyReducible_finSubsetSet_one hB hA⟩

/-- The elements of `SigmaFin k n` are pairwise incomparable under `≤`. -/
theorem SigmaFin.eq_of_le {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    {Θ Ξ : SigmaFin k n} (h : Θ ≤ Ξ) : Θ = Ξ := by
  obtain ⟨A, hA, rfl⟩ := Θ.exists_rep; obtain ⟨B, hB, rfl⟩ := Ξ.exists_rep
  rw [SigmaFin.mk_eq_mk]; exact polyBireducible_of_polyReducible_finSubsetSet hA hB h

/-- `SigmaFin k n` is an antichain under polynomial reducibility. -/
theorem sigmaFin_isAntichain {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ) :
    IsAntichain (· ≤ ·) (Set.univ : Set (SigmaFin k n)) :=
  fun _ _ _ _ hne hle ↦ hne (SigmaFin.eq_of_le hle)

/-- Over an algebraically closed field of characteristic `0`, polynomial bireducibility on
`FinSubsetSet k n` coincides with the orbit relation of the linear-polynomial action $\alpha$. -/
theorem polyBireducible_finSubsetSet_iff_exists_linearPoly {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] {n : ℕ} {A B : Set k}
    (hA : A ∈ FinSubsetSet k n) (hB : B ∈ FinSubsetSet k n) :
    PolyBireducible A B ↔ ∃ L : LinearPoly k, L • A = B := by
  refine ⟨fun hAB ↦ ?_, fun ⟨L, hL⟩ ↦ LinearPoly.polyBireducible_of_smul L hL⟩
  rcases le_or_gt 2 n with hn2 | hnlt
  · obtain ⟨P, hP⟩ := hAB.1
    obtain ⟨L, rfl⟩ := exists_linearPoly_of_finSubsetSet_preimage hn2 hA hB hP
    exact ⟨L, (L.preimage_eq_iff_image_eq A B).mp (by simpa only [LinearPoly.eval_toPoly] using hP)⟩
  · interval_cases n
    · rw [(Set.ncard_eq_zero hA.1).mp hA.2, (Set.ncard_eq_zero hB.1).mp hB.2]
      exact ⟨1, one_smul _ _⟩
    · have hAe : A.encard = 1 := by rw [← hA.1.cast_ncard_eq, hA.2, Nat.cast_one]
      have hBe : B.encard = 1 := by rw [← hB.1.cast_ncard_eq, hB.2, Nat.cast_one]
      obtain ⟨a, rfl⟩ := Set.encard_eq_one.mp hAe
      obtain ⟨b, rfl⟩ := Set.encard_eq_one.mp hBe
      refine ⟨⟨1, b - a, one_ne_zero⟩, ?_⟩
      rw [LinearPoly.smul_set_def]; ext x; simp [LinearPoly.eval_def]

/-- Orbit relation form of `polyBireducible_finSubsetSet_iff_exists_linearPoly`. -/
theorem polyBireducible_finSubsetSet_iff_orbitRel {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (A B : FinSubsetSet k n) :
    PolyBireducible A.1 B.1 ↔ MulAction.orbitRel (LinearPoly k) (FinSubsetSet k n) A B := by
  rw [polyBireducible_finSubsetSet_iff_exists_linearPoly A.2 B.2]
  exact ⟨fun ⟨L, hL⟩ ↦ ⟨L⁻¹, Subtype.ext (by
      rw [LinearPoly.coe_smul_finSubsetSet, ← hL, inv_smul_smul])⟩,
    fun ⟨L, hL⟩ ↦ ⟨L⁻¹, by
      rw [← congrArg Subtype.val hL, LinearPoly.coe_smul_finSubsetSet, inv_smul_smul]⟩⟩

/-- For any two `2`-element subsets `A, B` of an algebraically closed field of characteristic `0`,
there are exactly `2` polynomials reducing `A` to `B`. -/
theorem finite_and_ncard_reductions_two {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {A B : Set k} (hA : A ∈ FinSubsetSet k 2) (hB : B ∈ FinSubsetSet k 2) :
    {P : Polynomial k | A = P.eval ⁻¹' B}.Finite ∧
      {P : Polynomial k | A = P.eval ⁻¹' B}.ncard = 2 := by
  have hAe : A.encard = 2 := by rw [← hA.1.cast_ncard_eq, hA.2]; rfl
  have hBe : B.encard = 2 := by rw [← hB.1.cast_ncard_eq, hB.2]; rfl
  obtain ⟨a₁, a₂, ha, rfl⟩ := Set.encard_eq_two.mp hAe
  obtain ⟨b₁, b₂, hb, rfl⟩ := Set.encard_eq_two.mp hBe
  let L₁ := linearPolyOfPair ha hb
  let L₂ := linearPolyOfPair ha hb.symm
  have hL_ne : L₁.toPoly ≠ L₂.toPoly := fun h ↦ by
    have he := congrArg (fun p : Polynomial k ↦ p.eval a₁) h
    simp only [LinearPoly.eval_toPoly] at he
    exact hb ((linearPolyOfPair_eval_left ha hb).symm.trans
      (he.trans (linearPolyOfPair_eval_left ha hb.symm)))
  have hset : {P : Polynomial k | ({a₁, a₂} : Set k) = P.eval ⁻¹' {b₁, b₂}} =
      {L₁.toPoly, L₂.toPoly} := by
    ext P; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hP
      obtain ⟨L, rfl⟩ := exists_linearPoly_of_finSubsetSet_preimage le_rfl hA hB hP
      have ha₁B : L.eval a₁ ∈ ({b₁, b₂} : Set k) := by
        have hmem : a₁ ∈ L.toPoly.eval ⁻¹' ({b₁, b₂} : Set k) := hP ▸ Set.mem_insert a₁ {a₂}
        simpa only [Set.mem_preimage, LinearPoly.eval_toPoly] using hmem
      have ha₂B : L.eval a₂ ∈ ({b₁, b₂} : Set k) := by
        have hmem : a₂ ∈ L.toPoly.eval ⁻¹' ({b₁, b₂} : Set k) :=
          hP ▸ Set.mem_insert_of_mem a₁ (Set.mem_singleton a₂)
        simpa only [Set.mem_preimage, LinearPoly.eval_toPoly] using hmem
      have hne_eval : L.eval a₁ ≠ L.eval a₂ := fun h ↦ ha (L.eval_injective h)
      rcases ha₁B with h1b | h1b <;> rcases ha₂B with h2b | h2b
      · exact (hne_eval (h1b.trans h2b.symm)).elim
      · left; exact congrArg LinearPoly.toPoly (LinearPoly.ext_of_eval_eq ha
          (h1b.trans (linearPolyOfPair_eval_left ha hb).symm)
          (h2b.trans (linearPolyOfPair_eval_right ha hb).symm))
      · right; exact congrArg LinearPoly.toPoly (LinearPoly.ext_of_eval_eq ha
          (h1b.trans (linearPolyOfPair_eval_left ha hb.symm).symm)
          (h2b.trans (linearPolyOfPair_eval_right ha hb.symm).symm))
      · exact (hne_eval (h1b.trans h2b.symm)).elim
    · rintro (rfl | rfl)
      · simpa only [LinearPoly.eval_toPoly] using preimage_linearPolyOfPair ha hb
      · have hB_eq : ({b₂, b₁} : Set k) = {b₁, b₂} := Set.pair_comm b₂ b₁
        simpa only [LinearPoly.eval_toPoly, hB_eq] using preimage_linearPolyOfPair ha hb.symm
  rw [hset]
  exact ⟨(Set.finite_singleton L₂.toPoly).insert L₁.toPoly, Set.ncard_pair hL_ne⟩

private lemma finite_and_ncard_le_factorial_of_inj_equiv {α β : Type*} {n : ℕ}
    {A B : Set α} (hA : A ∈ FinSubsetSet α n) (hB : B ∈ FinSubsetSet α n)
    {S : Set β} (φ : S → (A ≃ B)) (hφ : Function.Injective φ) :
    S.Finite ∧ S.ncard ≤ n.factorial := by
  have hfinA : Finite A := hA.1.to_subtype
  have hfinB : Finite B := hB.1.to_subtype
  have hfinS : Finite S := Finite.of_injective φ hφ
  have hcardA : Nat.card A = n := by rw [Nat.card_coe_set_eq, hA.2]
  have hcardB : Nat.card B = n := by rw [Nat.card_coe_set_eq, hB.2]
  obtain ⟨eAB⟩ := Finite.card_eq.mp (hcardA.trans hcardB.symm)
  have hcard_eqv : Nat.card (A ≃ B) = n.factorial := by
    have heq : (A ≃ B) ≃ Equiv.Perm A := Equiv.equivCongr (Equiv.refl A) eAB.symm
    rw [Nat.card_congr heq, Nat.card_perm, hcardA]
  have hle : Nat.card S ≤ Nat.card (A ≃ B) := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_coe_set_eq, hcard_eqv] at hle
  exact ⟨Set.toFinite S, hle⟩

/-- For any two `n`-element subsets `A, B` (`n ≥ 2`) of an algebraically closed field of
characteristic `0`, there are at most `n!` polynomials reducing `A` to `B`. -/
theorem finite_and_ncard_reductions_le_factorial {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 2 ≤ n) {A B : Set k}
    (hA : A ∈ FinSubsetSet k n) (hB : B ∈ FinSubsetSet k n) :
    {P : Polynomial k | A = P.eval ⁻¹' B}.Finite ∧
      {P : Polynomial k | A = P.eval ⁻¹' B}.ncard ≤ n.factorial := by
  let S : Set (Polynomial k) := {P : Polynomial k | A = P.eval ⁻¹' B}
  have h1_lt : 1 < A.encard := by
    rw [← hA.1.cast_ncard_eq, hA.2]; exact_mod_cast (by omega : 1 < n)
  obtain ⟨a₁, a₂, ha₁, ha₂, hane⟩ := Set.one_lt_encard_iff.mp h1_lt
  have hmaps : ∀ P ∈ S, ∀ a ∈ A, P.eval a ∈ B := fun P hP a ha ↦ by
    change A = P.eval ⁻¹' B at hP; rw [hP] at ha; exact ha
  have hinj_on : ∀ P ∈ S, Set.InjOn P.eval A := fun P hP x _ y _ hxy ↦ by
    obtain ⟨L, rfl⟩ := exists_linearPoly_of_finSubsetSet_preimage hn hA hB hP
    exact L.eval_injective (by simpa only [LinearPoly.eval_toPoly] using hxy)
  have hsurj_on : ∀ P ∈ S, ∀ b ∈ B, ∃ a ∈ A, P.eval a = b := fun P hP b hb ↦ by
    obtain ⟨L, rfl⟩ := exists_linearPoly_of_finSubsetSet_preimage hn hA hB hP
    obtain ⟨a, ha⟩ := L.eval_surjective b
    change A = L.toPoly.eval ⁻¹' B at hP
    exact ⟨a, by rw [hP]; simpa only [Set.mem_preimage, LinearPoly.eval_toPoly, ha] using hb,
      by simpa only [LinearPoly.eval_toPoly] using ha⟩
  let φ : S → (A ≃ B) := fun P ↦
    Equiv.ofBijective (fun a ↦ ⟨P.1.eval a.1, hmaps P.1 P.2 a.1 a.2⟩)
      ⟨fun x y hxy ↦ Subtype.ext (hinj_on P.1 P.2 x.2 y.2 (congrArg Subtype.val hxy)),
       fun b ↦ let ⟨a, ha, hab⟩ := hsurj_on P.1 P.2 b.1 b.2; ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩
  refine finite_and_ncard_le_factorial_of_inj_equiv hA hB φ fun P Q hPQ ↦ ?_
  obtain ⟨L₁, hL₁⟩ := exists_linearPoly_of_finSubsetSet_preimage hn hA hB P.2
  obtain ⟨L₂, hL₂⟩ := exists_linearPoly_of_finSubsetSet_preimage hn hA hB Q.2
  have hev : ∀ {a : k} (ha : a ∈ A), L₁.eval a = L₂.eval a := fun {a} ha ↦ by
    have h : (φ P ⟨a, ha⟩).1 = (φ Q ⟨a, ha⟩).1 := congrArg (fun e : A ≃ B ↦ (e ⟨a, ha⟩).1) hPQ
    change P.1.eval a = Q.1.eval a at h
    simpa only [← hL₁, ← hL₂, LinearPoly.eval_toPoly] using h
  exact Subtype.ext (hL₁.symm.trans ((congrArg LinearPoly.toPoly
    (LinearPoly.ext_of_eval_eq hane (hev ha₁) (hev ha₂))).trans hL₂))

/-- For every `n`-element subset `A` (`n ≥ 2`) of a field `k`, the stabilizer of `A` under the
linear-polynomial action $\alpha$ has at most `n!` elements. -/
theorem finite_and_ncard_stabilizer_le_factorial {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {A : Set k} (hA : A ∈ FinSubsetSet k n) :
    (MulAction.stabilizer (LinearPoly k) A : Set (LinearPoly k)).Finite ∧
      (MulAction.stabilizer (LinearPoly k) A : Set (LinearPoly k)).ncard ≤ n.factorial := by
  let S : Set (LinearPoly k) := (MulAction.stabilizer (LinearPoly k) A : Set (LinearPoly k))
  have h1_lt : 1 < A.encard := by
    rw [← hA.1.cast_ncard_eq, hA.2]; exact_mod_cast (by omega : 1 < n)
  obtain ⟨a₁, a₂, ha₁, ha₂, hane⟩ := Set.one_lt_encard_iff.mp h1_lt
  have hmaps : ∀ L ∈ S, ∀ a ∈ A, L.eval a ∈ A := fun L hL a ha ↦ by
    have hsm : L • A = A := hL; rw [← hsm, LinearPoly.smul_set_def]; exact ⟨a, ha, rfl⟩
  have hsurj_on : ∀ L ∈ S, ∀ b ∈ A, ∃ a ∈ A, L.eval a = b := fun L hL b hb ↦ by
    have hsm : L • A = A := hL; rwa [← hsm, LinearPoly.smul_set_def] at hb
  let φ : S → (A ≃ A) := fun L ↦
    Equiv.ofBijective (fun a ↦ ⟨L.1.eval a.1, hmaps L.1 L.2 a.1 a.2⟩)
      ⟨fun x y hxy ↦ Subtype.ext (L.1.eval_injective (congrArg Subtype.val hxy)),
       fun b ↦ let ⟨a, ha, hab⟩ := hsurj_on L.1 L.2 b.1 b.2; ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩
  refine finite_and_ncard_le_factorial_of_inj_equiv hA hA φ fun L₁ L₂ hL ↦ ?_
  have hev : ∀ {a : k} (ha : a ∈ A), L₁.1.eval a = L₂.1.eval a := fun {a} ha ↦ by
    have h : (φ L₁ ⟨a, ha⟩).1 = (φ L₂ ⟨a, ha⟩).1 := congrArg (fun e : A ≃ A ↦ (e ⟨a, ha⟩).1) hL
    change L₁.1.eval a = L₂.1.eval a at h
    exact h
  exact Subtype.ext (LinearPoly.ext_of_eval_eq hane (hev ha₁) (hev ha₂))

end FiniteSets

end Papers.arxiv_2301_12771
