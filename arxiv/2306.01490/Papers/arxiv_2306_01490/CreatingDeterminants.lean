module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Dydak, "Unifying Linear Algebra",
   arXiv:2306.01490, https://arxiv.org/abs/2306.01490. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2306_01490.MainEquation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Creating Determinants on Subspaces and Finite-Dimensional Vector Spaces

This module formalizes the existence and construction of $n$-determinants from Jerzy Dydak,
*"Unifying Linear Algebra"* (`arXiv:2306.01490v1`), proved under standard Lean axioms.

Starting from linear-equivalence transport of $n$-determinants, we formalize Dydak's two primary
constructions: restricting an $n$-determinant on $V$ to a $k$-determinant on any subspace
$W \le V$ via basis extension, and extending an $n$-determinant on $V$ to an $(n + 1)$-determinant
on $F \times V$ via signed first-column cofactor expansion. Iterating the product extension yields
the existence of $n$-determinants on every $n$-dimensional vector space over a field $F$, as well
as the explicit $2$-determinant $a_{11} a_{22} - a_{21} a_{12}$ on $F \times F$ uniquely
normalized by $\det((1, 0), (0, 1)) = 1$. Finally, we formalize the closing observation of the
section showing that dropping the dimension hypothesis $\dim_F V = n$ destroys scalar uniqueness
of nonzero solutions to the main equation.

## Main declarations

* `Papers.«arxiv-2306.01490».compLinearEquivDet` and `IsNDeterminant.compLinearEquiv`: transport
  of $n$-determinants along linear equivalences $W \simeq_F V$.
* `Papers.«arxiv-2306.01490».subspaceDet`, `IsNDeterminant.subspaceDet`,
  `IsNDeterminant.exists_subspace_determinant_finrank`, and
  `IsNDeterminant.exists_subspace_determinant`: subspace determinant construction by basis
  extension and existence of subspace determinants.
* `Papers.«arxiv-2306.01490».extendDet`, `extendAlternatingMap`, `IsNDeterminant.extendDet`, and
  `exists_isNDeterminant_of_finrank_eq`: cofactor-style extension of an $n$-determinant on $V$ to
  an $(n + 1)$-determinant on $F \times V$, and existence of $n$-determinants on any vector space
  of dimension $n$.
* `Papers.«arxiv-2306.01490».idDetOne`, `detTwoProd`, `extendDet_idDetOne`,
  `isNDeterminant_detTwoProd`, `eq_detTwoProd_of_isNDeterminant`, and
  `existsUnique_isNDeterminant_two_prod`: unique normalized $2$-determinant on $F \times F$.
* `Papers.«arxiv-2306.01490».cubicMainEqWitness`,
  `not_exists_smul_cubicMainEqWitness_example1Det`, and
  `exists_nonproportional_satisfiesMainEquation_real_two`: non-proportional nonzero solutions to
  the $2$-variable main equation on $\mathbb{R}$ when $\dim_{\mathbb{R}} V < n$.

## Source correspondence

* Section 3 opening (`\label{CreatingDeterminants}`, line 292):
  `compLinearEquivDet`, `IsNDeterminant.compLinearEquiv`, `exists_isNDeterminant_of_finrank_eq`,
  `exists_isNDeterminant_finrank`.
* Proposition 3.1 (unlabelled, lines 294–302): `subspaceDet`, `IsNDeterminant.subspaceDet`,
  `IsNDeterminant.exists_subspace_determinant_finrank`,
  `IsNDeterminant.exists_subspace_determinant`.
* Proposition 3.2 (`\label{ExtendingDeterminants}`, lines 304–318): `extendDet`,
  `extendDet_cons_one_zero`, `extendAlternatingMap`, `IsNDeterminant.extendDet`.
* Example 3.3 (unlabelled, lines 320–325): `idDetOne`, `detTwoProd`, `extendDet_idDetOne`,
  `isNDeterminant_detTwoProd`, `eq_detTwoProd_of_isNDeterminant`,
  `existsUnique_isNDeterminant_two_prod`.
* Closing remark on non-uniqueness when $\dim V < n$ (line 327): `cubicMainEqWitness`,
  `satisfiesMainEquation_cubicMainEqWitness`, `not_exists_smul_cubicMainEqWitness_example1Det`,
  `exists_nonproportional_satisfiesMainEquation_real_two`.
-/

public section

namespace Papers.arxiv_2306_01490

/-! ### Transport of determinants along linear equivalences -/

section LinearEquivTransport

/-- Pulls back an `n`-ary scalar function `D : (Fin n → V) → F` along a linear equivalence
`e : W ≃ₗ[F] V` by applying `e` entrywise. -/
def compLinearEquivDet {F V W : Type*} [Semiring F] [AddCommMonoid V] [AddCommMonoid W]
    [Module F V] [Module F W] {n : ℕ} (D : (Fin n → V) → F) (e : W ≃ₗ[F] V)
    (w : Fin n → W) : F :=
  D (fun i ↦ e (w i))

theorem compLinearEquivDet_def {F V W : Type*} [Semiring F] [AddCommMonoid V] [AddCommMonoid W]
    [Module F V] [Module F W] {n : ℕ} (D : (Fin n → V) → F) (e : W ≃ₗ[F] V) :
    compLinearEquivDet D e = fun w ↦ D (fun i ↦ e (w i)) := by
  rfl

@[simp, grind =]
theorem compLinearEquivDet_apply {F V W : Type*} [Semiring F] [AddCommMonoid V] [AddCommMonoid W]
    [Module F V] [Module F W] {n : ℕ} (D : (Fin n → V) → F) (e : W ≃ₗ[F] V) (w : Fin n → W) :
    compLinearEquivDet D e w = D (fun i ↦ e (w i)) := by
  rfl

@[simp]
theorem compLinearEquivDet_refl {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V] {n : ℕ}
    (D : (Fin n → V) → F) : compLinearEquivDet D (LinearEquiv.refl F V) = D := by
  rfl

/-- Transport along a composite linear equivalence agrees with iterated transport. -/
theorem compLinearEquivDet_trans {F U V W : Type*} [Semiring F] [AddCommMonoid U]
    [AddCommMonoid V] [AddCommMonoid W] [Module F U] [Module F V] [Module F W] {n : ℕ}
    (D : (Fin n → V) → F) (e₁ : U ≃ₗ[F] W) (e₂ : W ≃ₗ[F] V) :
    compLinearEquivDet (compLinearEquivDet D e₂) e₁ = compLinearEquivDet D (e₁.trans e₂) := by
  rfl

@[simp]
theorem compLinearEquivDet_symm {F V W : Type*} [Semiring F] [AddCommMonoid V] [AddCommMonoid W]
    [Module F V] [Module F W] {n : ℕ} (D : (Fin n → V) → F) (e : W ≃ₗ[F] V) :
    compLinearEquivDet (compLinearEquivDet D e) e.symm = D := by
  ext v
  simp

@[simp]
theorem compLinearEquivDet_ne_zero_iff {F V W : Type*} [Semiring F] [AddCommMonoid V]
    [AddCommMonoid W] [Module F V] [Module F W] {n : ℕ} {D : (Fin n → V) → F}
    (e : W ≃ₗ[F] V) : compLinearEquivDet D e ≠ 0 ↔ D ≠ 0 := by
  constructor
  · intro h hD0
    exact h (by ext w; simp [hD0])
  · intro hD h0
    apply hD
    ext v
    have hv := congr_fun h0 (fun i ↦ e.symm (v i))
    simpa using hv

/-- Pulling back a solution to the main equation along a linear equivalence preserves the main
equation. -/
theorem SatisfiesMainEquation.compLinearEquiv {F V W : Type*} [Semiring F] [AddCommMonoid V]
    [AddCommMonoid W] [Module F V] [Module F W] {n : ℕ} {D : (Fin n → V) → F}
    (hD : SatisfiesMainEquation D) (e : W ≃ₗ[F] V) :
    SatisfiesMainEquation (compLinearEquivDet D e) := by
  rw [satisfiesMainEquation_def] at hD ⊢
  intro w b
  apply e.injective
  rw [map_smul, map_sum, compLinearEquivDet_apply, hD (fun i ↦ e (w i)) (e b)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, compLinearEquivDet_apply]
  congr 2
  ext i
  rcases eq_or_ne i k with rfl | hik
  · simp
  · simp [hik]

/-- Pulling back an `n`-determinant on `V` along a linear equivalence `e : W ≃ₗ[F] V` yields an
`n`-determinant on `W`. -/
theorem IsNDeterminant.compLinearEquiv {F V W : Type*} [Field F] [AddCommGroup V] [AddCommGroup W]
    [Module F V] [Module F W] {n : ℕ} {D : (Fin n → V) → F} (hD : IsNDeterminant D)
    (e : W ≃ₗ[F] V) : IsNDeterminant (compLinearEquivDet D e) := by
  have hfinV : Module.Finite F V := hD.finite
  rw [isNDeterminant_iff_finrank]
  exact ⟨(compLinearEquivDet_ne_zero_iff e).mpr hD.ne_zero,
    hD.satisfiesMainEquation.compLinearEquiv e,
    Module.Finite.equiv e.symm, e.finrank_eq.trans hD.finrank_eq⟩

/-- Pullback along a linear equivalence preserves and reflects the `n`-determinant property. -/
@[simp]
theorem isNDeterminant_compLinearEquiv_iff {F V W : Type*} [Field F] [AddCommGroup V]
    [AddCommGroup W] [Module F V] [Module F W] {n : ℕ} {D : (Fin n → V) → F}
    (e : W ≃ₗ[F] V) : IsNDeterminant (compLinearEquivDet D e) ↔ IsNDeterminant D :=
  ⟨fun h ↦ compLinearEquivDet_symm D e ▸ h.compLinearEquiv e.symm, fun h ↦ h.compLinearEquiv e⟩

end LinearEquivTransport

/-! ### Subspace determinants via basis extension -/

section SubspaceDeterminants

/-- Restricts an `n`-ary function `D : (Fin n → V) → F` to a `k`-ary function on a submodule
`W : Submodule F V` by appending a fixed `m`-tuple `u : Fin m → V` of complementary vectors
along `hkm : k + m = n`. -/
def subspaceDet {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V] {k m n : ℕ}
    (D : (Fin n → V) → F) (hkm : k + m = n) (W : Submodule F V) (u : Fin m → V)
    (w : Fin k → W) : F :=
  D (Fin.append (fun i ↦ (w i : V)) u ∘ finCongr hkm.symm)

theorem subspaceDet_def {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V] {k m n : ℕ}
    (D : (Fin n → V) → F) (hkm : k + m = n) (W : Submodule F V) (u : Fin m → V) :
    subspaceDet D hkm W u =
      fun w ↦ D (Fin.append (fun i ↦ (w i : V)) u ∘ finCongr hkm.symm) := by
  rfl

@[simp, grind =]
theorem subspaceDet_apply {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V] {k m n : ℕ}
    (D : (Fin n → V) → F) (hkm : k + m = n) (W : Submodule F V) (u : Fin m → V)
    (w : Fin k → W) :
    subspaceDet D hkm W u w =
      D (Fin.append (fun i ↦ (w i : V)) u ∘ finCongr hkm.symm) := by
  rfl

private lemma append_subspace_update {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    {k m n : ℕ} (hkm : k + m = n) (W : Submodule F V) (u : Fin m → V) (w : Fin k → W)
    (j : Fin k) (x : W) :
    (Fin.append (fun i ↦ ((Function.update w j x i : W) : V)) u ∘ finCongr hkm.symm) =
      Function.update (Fin.append (fun i ↦ (w i : V)) u ∘ finCongr hkm.symm)
        (finCongr hkm (Fin.castAdd m j)) (x : V) := by
  ext r
  by_cases hr : r = finCongr hkm (Fin.castAdd m j)
  · subst hr
    simp
  · rw [Function.update_of_ne hr]
    simp only [Function.comp_apply]
    have hs : finCongr hkm.symm r ≠ Fin.castAdd m j := fun h ↦ hr (by
      have := congr_arg (finCongr hkm) h
      simpa using this)
    generalize finCongr hkm.symm r = s at hs ⊢
    refine Fin.addCases (motive := fun s ↦ s ≠ Fin.castAdd m j →
        Fin.append (fun i ↦ ((Function.update w j x i : W) : V)) u s =
          Fin.append (fun i ↦ (w i : V)) u s) (fun i hi ↦ ?_) (fun t _ ↦ ?_) s hs
    · have hij : i ≠ j := fun hij ↦ hi (hij ▸ rfl)
      simp [Fin.append_left, hij]
    · simp [Fin.append_right]

/-- Appending fixed vectors preserves `F`-multilinearity when restricting to a submodule `W`. -/
theorem IsMultilinear.subspaceDet {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    {k m n : ℕ} {D : (Fin n → V) → F} (hmul : IsMultilinear F D) (hkm : k + m = n)
    (W : Submodule F V) (u : Fin m → V) :
    IsMultilinear F (Papers.arxiv_2306_01490.subspaceDet D hkm W u) := by
  rw [isMultilinear_def] at hmul ⊢
  refine ⟨fun w j x y ↦ ?_, fun w j c x ↦ ?_⟩
  · rw [subspaceDet_apply, subspaceDet_apply, subspaceDet_apply,
      append_subspace_update hkm, append_subspace_update hkm, append_subspace_update hkm,
      Submodule.coe_add]
    exact hmul.1 _ _ (x : V) (y : V)
  · rw [subspaceDet_apply, subspaceDet_apply,
      append_subspace_update hkm, append_subspace_update hkm, Submodule.coe_smul_of_tower]
    exact hmul.2 _ _ c (x : V)

/-- Appending fixed vectors preserves the alternating property when restricting to a submodule
`W`. -/
theorem IsAlternating.subspaceDet {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    {k m n : ℕ} {D : (Fin n → V) → F} (halt : IsAlternating D) (hkm : k + m = n)
    (W : Submodule F V) (u : Fin m → V) :
    IsAlternating (Papers.arxiv_2306_01490.subspaceDet D hkm W u) := by
  rw [isAlternating_def] at halt ⊢
  intro w i j hij hwij
  simp only [subspaceDet_apply]
  let i' : Fin n := finCongr hkm (Fin.castAdd m i)
  let j' : Fin n := finCongr hkm (Fin.castAdd m j)
  have hij' : i' ≠ j' := fun h ↦
    hij (Fin.castAdd_injective k m ((finCongr hkm).injective h))
  refine halt _ hij' ?_
  simp [i', j', hwij]

/-- If `D` is an `n`-determinant on `V`, `bW` is a `k`-element basis of `W ≤ V`, and `u` extends
`bW` to a linearly independent `n`-tuple in `V`, then `subspaceDet D hkm W u` is a `k`-determinant
on `W`. -/
theorem IsNDeterminant.subspaceDet {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {k m n : ℕ} {D : (Fin n → V) → F} (hD : IsNDeterminant D) (hkm : k + m = n)
    {W : Submodule F V} (bW : Module.Basis (Fin k) F W) {u : Fin m → V}
    (hli : LinearIndependent F (Fin.append (fun i ↦ (bW i : V)) u ∘ finCongr hkm.symm)) :
    IsNDeterminant (Papers.arxiv_2306_01490.subspaceDet D hkm W u) := by
  rw [isNDeterminant_iff_alternating]
  refine ⟨?_, hD.isMultilinear.subspaceDet hkm W u, hD.isAlternating.subspaceDet hkm W u,
    Module.Finite.of_basis bW, by rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]⟩
  intro h0
  have hbW : Papers.arxiv_2306_01490.subspaceDet D hkm W u bW = 0 := congr_fun h0 bW
  rw [subspaceDet_apply] at hbW
  exact hD.apply_ne_zero_of_linearIndependent hli hbW

private lemma linearIndependent_append_of_isCompl {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {k m : ℕ} {W W' : Submodule F V} (hcompl : IsCompl W W')
    (bW : Module.Basis (Fin k) F W) (bW' : Module.Basis (Fin m) F W') :
    LinearIndependent F (Fin.append (fun i ↦ (bW i : V)) (fun j ↦ (bW' j : V))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_add] at hc
  simp only [Fin.append_left, Fin.append_right] at hc
  let xW : W := ∑ i : Fin k, c (Fin.castAdd m i) • bW i
  let xW' : W' := ∑ j : Fin m, c (Fin.natAdd k j) • bW' j
  have hxW_coe : (xW : V) = ∑ i : Fin k, c (Fin.castAdd m i) • (bW i : V) := by
    simp [xW]
  have hxW'_coe : (xW' : V) = ∑ j : Fin m, c (Fin.natAdd k j) • (bW' j : V) := by
    simp [xW']
  rw [← hxW_coe, ← hxW'_coe] at hc
  have hmem_inf : (xW : V) ∈ W ⊓ W' := by
    refine ⟨xW.2, ?_⟩
    have hneg : (xW : V) = -(xW' : V) := eq_neg_of_add_eq_zero_left hc
    rw [hneg]
    exact neg_mem xW'.2
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem_inf
  have hxW_zero : xW = 0 := Subtype.ext hmem_inf
  have hxW'_zero : xW' = 0 := by
    apply Subtype.ext
    have h0 : (xW' : V) = 0 := by simpa [hmem_inf] using hc
    exact h0
  intro r
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
  · exact Fintype.linearIndependent_iff.mp bW.linearIndependent
      (fun i ↦ c (Fin.castAdd m i)) hxW_zero i
  · exact Fintype.linearIndependent_iff.mp bW'.linearIndependent
      (fun j ↦ c (Fin.natAdd k j)) hxW'_zero j

/-- Every subspace `W` of a vector space `V` admitting an `n`-determinant admits a
`(Module.finrank F W)`-determinant. -/
theorem IsNDeterminant.exists_subspace_determinant_finrank {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {n : ℕ} {D : (Fin n → V) → F} (hD : IsNDeterminant D)
    (W : Submodule F V) :
    ∃ D' : (Fin (Module.finrank F W) → W) → F, IsNDeterminant D' := by
  have hfinV : Module.Finite F V := hD.finite
  have hdimV : Module.finrank F V = n := hD.finrank_eq
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let k := Module.finrank F W
  let m := Module.finrank F W'
  have hkm : k + m = n := by
    have hprod := (Submodule.prodEquivOfIsCompl W W' hcompl).finrank_eq
    rw [Module.finrank_prod, hdimV] at hprod
    exact hprod
  let bW : Module.Basis (Fin k) F W := Module.finBasis F W
  let bW' : Module.Basis (Fin m) F W' := Module.finBasis F W'
  have hli₀ := linearIndependent_append_of_isCompl hcompl bW bW'
  have hli : LinearIndependent F
      (Fin.append (fun i ↦ (bW i : V)) (fun j ↦ (bW' j : V)) ∘ finCongr hkm.symm) :=
    hli₀.comp _ (finCongr hkm.symm).injective
  exact ⟨Papers.arxiv_2306_01490.subspaceDet D hkm W (fun j ↦ (bW' j : V)),
    hD.subspaceDet hkm bW hli⟩

/-- Every subspace `W` of a vector space `V` admitting an `n`-determinant admits a `k`-determinant
for some `k : ℕ`. -/
theorem IsNDeterminant.exists_subspace_determinant {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} {D : (Fin n → V) → F} (hD : IsNDeterminant D) (W : Submodule F V) :
    ∃ (k : ℕ) (D' : (Fin k → W) → F), IsNDeterminant D' :=
  ⟨Module.finrank F W, hD.exists_subspace_determinant_finrank W⟩

end SubspaceDeterminants

/-! ### Extending determinants to $F \times V$ -/

section ExtendingDeterminants

/-- Extends an `n`-ary function `D : (Fin n → V) → F` to an `(n + 1)`-ary function on `F × V` by
signed cofactor expansion along the first coordinate:
`∑ i : Fin (n + 1), (-1)^i * (w i).1 * D (fun j ↦ (w (i.succAbove j)).2)`. -/
def extendDet {F V : Type*} [Ring F] {n : ℕ} (D : (Fin n → V) → F)
    (w : Fin (n + 1) → F × V) : F :=
  ∑ i : Fin (n + 1), (-1 : F) ^ (i : ℕ) * (w i).1 * D (fun j : Fin n ↦ (w (i.succAbove j)).2)

theorem extendDet_def {F V : Type*} [Ring F] {n : ℕ} (D : (Fin n → V) → F)
    (w : Fin (n + 1) → F × V) :
    extendDet D w =
      ∑ i : Fin (n + 1),
        (-1 : F) ^ (i : ℕ) * (w i).1 * D (fun j : Fin n ↦ (w (i.succAbove j)).2) := by
  rfl

/-- Evaluating `extendDet D` on `((1, 0), (0, v₀), ..., (0, v_{n-1}))` recovers `D v`. -/
@[simp]
theorem extendDet_cons_one_zero {F V : Type*} [Ring F] [Zero V] {n : ℕ}
    (D : (Fin n → V) → F) (v : Fin n → V) :
    extendDet D (Fin.cons (1, 0) (fun j ↦ (0, v j))) = D v := by
  rw [extendDet_def, Fin.sum_univ_succ]
  simp

/-- Evaluating `extendDet D` on `((a, 0), (0, v₀), ..., (0, v_{n-1}))` yields `a * D v`. -/
theorem extendDet_cons_zero {F V : Type*} [Ring F] [Zero V] {n : ℕ}
    (D : (Fin n → V) → F) (a : F) (v : Fin n → V) :
    extendDet D (Fin.cons (a, 0) (fun j ↦ (0, v j))) = a * D v := by
  rw [extendDet_def, Fin.sum_univ_succ]
  simp

private lemma exists_succAbove_eq_of_ne {n : ℕ} {i p : Fin (n + 1)} (hp : p ≠ i) :
    ∃ q : Fin n, i.succAbove q = p := by
  by_cases hlt : (p : ℕ) < (i : ℕ)
  · refine ⟨⟨p, by omega⟩, ?_⟩
    have hcast : (⟨p, by omega⟩ : Fin n).castSucc < i := hlt
    rw [Fin.succAbove_of_castSucc_lt i _ hcast]
    rfl
  · have hgt : (i : ℕ) < (p : ℕ) := by
      have hne : (p : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hp
      omega
    refine ⟨⟨(p : ℕ) - 1, by omega⟩, ?_⟩
    have hle : i ≤ (⟨(p : ℕ) - 1, by omega⟩ : Fin n).castSucc := by
      change (i : ℕ) ≤ (p : ℕ) - 1
      omega
    rw [Fin.succAbove_of_le_castSucc i _ hle]
    ext
    change ((p : ℕ) - 1) + 1 = (p : ℕ)
    omega

private lemma dropped_snd_update {F V : Type*} {n : ℕ} (w : Fin (n + 1) → F × V)
    (i : Fin (n + 1)) (q : Fin n) (z : F × V) :
    (fun j : Fin n ↦ (Function.update w (i.succAbove q) z (i.succAbove j)).2) =
      Function.update (fun j : Fin n ↦ (w (i.succAbove j)).2) q z.2 := by
  ext j
  rcases eq_or_ne j q with rfl | hjq
  · simp
  · have hne : i.succAbove j ≠ i.succAbove q := fun h ↦
      hjq (Fin.succAbove_right_injective h)
    simp [hjq, hne]

private def extendMultilinearMap {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V] {n : ℕ}
    (D : V [⋀^Fin n]→ₗ[F] F) : MultilinearMap (RingHom.id F) (fun _ : Fin (n + 1) ↦ F × V) F where
  toFun := extendDet D
  map_update_add' := fun {inst} w p x y ↦ by
    rcases Subsingleton.elim inst (instDecidableEqFin (n + 1)) with rfl
    simp only [extendDet_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne p i with rfl | hpi
    · have hdrop : ∀ z : F × V,
          (fun j : Fin n ↦ (Function.update w p z (p.succAbove j)).2) =
            fun j : Fin n ↦ (w (p.succAbove j)).2 := fun z ↦ by
        ext j
        rw [Function.update_of_ne (Fin.succAbove_ne p j)]
      simp only [Function.update_self, Prod.fst_add, hdrop]
      ring
    · obtain ⟨q, rfl⟩ := exists_succAbove_eq_of_ne hpi
      have hfst : ∀ z : F × V, (Function.update w (i.succAbove q) z i).1 = (w i).1 := fun z ↦ by
        rw [Function.update_of_ne (Fin.succAbove_ne i q).symm]
      simp only [hfst, dropped_snd_update, Prod.snd_add, D.map_update_add]
      ring
  map_update_smul' := fun {inst} w p c x ↦ by
    rcases Subsingleton.elim inst (instDecidableEqFin (n + 1)) with rfl
    simp only [extendDet_def, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne p i with rfl | hpi
    · have hdrop : ∀ z : F × V,
          (fun j : Fin n ↦ (Function.update w p z (p.succAbove j)).2) =
            fun j : Fin n ↦ (w (p.succAbove j)).2 := fun z ↦ by
        ext j
        rw [Function.update_of_ne (Fin.succAbove_ne p j)]
      simp only [Function.update_self, Prod.smul_fst, smul_eq_mul, hdrop]
      ring
    · obtain ⟨q, rfl⟩ := exists_succAbove_eq_of_ne hpi
      have hfst : ∀ z : F × V, (Function.update w (i.succAbove q) z i).1 = (w i).1 := fun z ↦ by
        rw [Function.update_of_ne (Fin.succAbove_ne i q).symm]
      simp only [hfst, dropped_snd_update, Prod.smul_snd, D.map_update_smul, smul_eq_mul]
      ring

private lemma extendDet_eq_zero_of_adj_eq {F V : Type*} [CommRing F] [AddCommGroup V]
    [Module F V] {n : ℕ} (D : V [⋀^Fin n]→ₗ[F] F) (w : Fin (n + 1) → F × V) (k : Fin n)
    (hk : w k.castSucc = w k.succ) : extendDet D w = 0 := by
  rw [extendDet_def]
  have hne : k.castSucc ≠ k.succ := by
    intro h
    have hv := congr_arg Fin.val h
    simp [Fin.val_castSucc] at hv
  have hmem : k.succ ∈ Finset.univ.erase k.castSucc :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k.succ⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k.castSucc),
    ← Finset.sum_erase_add _ _ hmem]
  have hrest : ∑ i ∈ (Finset.univ.erase k.castSucc).erase k.succ,
      (-1 : F) ^ (i : ℕ) * (w i).1 * D (fun j : Fin n ↦ (w (i.succAbove j)).2) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : k.castSucc ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1.symm
    have hi2 : k.succ ≠ i := (Finset.mem_erase.mp hi).1.symm
    obtain ⟨q₁, hq₁⟩ := exists_succAbove_eq_of_ne hi1
    obtain ⟨q₂, hq₂⟩ := exists_succAbove_eq_of_ne hi2
    have hq_ne : q₁ ≠ q₂ := fun hq ↦ hne (hq₁.symm.trans (hq ▸ hq₂))
    have hval_eq : (w (i.succAbove q₁)).2 = (w (i.succAbove q₂)).2 := by
      rw [hq₁, hq₂, hk]
    rw [D.map_eq_zero_of_eq (fun j ↦ (w (i.succAbove j)).2) hval_eq hq_ne, mul_zero]
  have hdrop_eq :
      (fun j : Fin n ↦ (w (k.castSucc.succAbove j)).2) =
        fun j : Fin n ↦ (w (k.succ.succAbove j)).2 := by
    ext j
    rcases lt_trichotomy (j : ℕ) (k : ℕ) with hlt | heq | hgt
    · have h1 : j.castSucc < k.castSucc := hlt
      have h2 : j.castSucc < k.succ := Nat.lt_succ_of_lt hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
    · rw [Fin.ext heq]
      have h1 : k.castSucc ≤ k.castSucc := le_rfl
      have h2 : k.castSucc < k.succ := Nat.lt_succ_self (k : ℕ)
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2, hk]
    · have h1 : k.castSucc ≤ j.castSucc := Nat.le_of_lt hgt
      have h2 : k.succ ≤ j.castSucc := hgt
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
  rw [hrest, zero_add, hdrop_eq, hk, Fin.val_castSucc, Fin.val_succ, pow_succ]
  ring

private lemma extendDet_swap_adj {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V] {n : ℕ}
    (D : V [⋀^Fin n]→ₗ[F] F) (w : Fin (n + 1) → F × V) (k : Fin n) :
    extendDet D (w ∘ Equiv.swap k.castSucc k.succ) = -extendDet D w := by
  let M := extendMultilinearMap D
  have hne : k.castSucc ≠ k.succ := by
    intro h
    have hv := congr_arg Fin.val h
    simp [Fin.val_castSucc] at hv
  let s := w k.castSucc + w k.succ
  let u := Function.update (Function.update w k.castSucc s) k.succ s
  have hu0 : M u = 0 :=
    extendDet_eq_zero_of_adj_eq D u k (by simp [u, hne])
  have hexp : M u = M w + M (w ∘ Equiv.swap k.castSucc k.succ) := by
    dsimp [u, s]
    rw [M.map_update_add _ k.succ (w k.castSucc) (w k.succ),
      Function.update_comm hne _ (w k.castSucc) w,
      Function.update_comm hne _ (w k.succ) w,
      Function.update_eq_self,
      M.map_update_add _ k.castSucc (w k.castSucc) (w k.succ),
      M.map_update_add _ k.castSucc (w k.castSucc) (w k.succ)]
    have h1 : M (Function.update (Function.update w k.succ (w k.castSucc)) k.castSucc
        (w k.castSucc)) = 0 :=
      extendDet_eq_zero_of_adj_eq D _ k (by simp [hne.symm])
    have h3 : Function.update (Function.update w k.succ (w k.castSucc)) k.castSucc (w k.succ) =
        w ∘ Equiv.swap k.castSucc k.succ := by
      rw [Equiv.comp_swap_eq_update]
    have h4 : M (Function.update w k.castSucc (w k.succ)) = 0 :=
      extendDet_eq_zero_of_adj_eq D _ k (by simp [hne.symm])
    rw [h1, zero_add, h3, Function.update_eq_self, h4, add_zero, add_comm]
  exact eq_neg_of_add_eq_zero_right (hexp.symm.trans hu0)

private lemma extendDet_eq_zero_of_lt_aux {F V : Type*} [CommRing F] [AddCommGroup V]
    [Module F V] {n : ℕ} (D : V [⋀^Fin n]→ₗ[F] F) :
    ∀ (d : ℕ) (w : Fin (n + 1) → F × V) (r s : Fin (n + 1)),
      r < s → (s : ℕ) - (r : ℕ) = d → w r = w s → extendDet D w = 0
  | 0, _, r, s, hrs, hd, _ => by
    have hlt : (r : ℕ) < (s : ℕ) := hrs
    omega
  | d + 1, w, r, s, hrs, hd, hwrs => by
    have hlt : (r : ℕ) < (s : ℕ) := hrs
    rcases eq_or_ne d 0 with rfl | hd0
    · let k : Fin n := ⟨r, by omega⟩
      have hk_cast : k.castSucc = r := rfl
      have hk_succ : k.succ = s := by
        ext
        change (r : ℕ) + 1 = (s : ℕ)
        omega
      exact extendDet_eq_zero_of_adj_eq D w k (by rw [hk_cast, hk_succ, hwrs])
    · let k : Fin n := ⟨(s : ℕ) - 1, by omega⟩
      have hk_succ : k.succ = s := by
        ext
        change ((s : ℕ) - 1) + 1 = (s : ℕ)
        omega
      have hr_lt_k : r < k.castSucc := by
        change (r : ℕ) < (s : ℕ) - 1
        omega
      have hr_ne_cast : r ≠ k.castSucc := ne_of_lt hr_lt_k
      have hr_ne_succ : r ≠ k.succ := hk_succ ▸ ne_of_lt hrs
      let w' := w ∘ Equiv.swap k.castSucc k.succ
      have hw'_eq : w' r = w' k.castSucc := by
        dsimp only [w', Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hr_ne_cast hr_ne_succ, Equiv.swap_apply_left, hk_succ,
          hwrs]
      have hd' : (k.castSucc : ℕ) - (r : ℕ) = d := by
        change ((s : ℕ) - 1) - (r : ℕ) = d
        omega
      have hw'0 : extendDet D w' = 0 :=
        extendDet_eq_zero_of_lt_aux D d w' r k.castSucc hr_lt_k hd' hw'_eq
      rw [extendDet_swap_adj D w k] at hw'0
      exact neg_eq_zero.mp hw'0

/-- Bundles `extendDet D` for an alternating map `D : V [⋀^Fin n]→ₗ[F] F` as an alternating map
`(F × V) [⋀^Fin (n + 1)]→ₗ[F] F` over any commutative ring `F`. -/
def extendAlternatingMap {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V] {n : ℕ}
    (D : V [⋀^Fin n]→ₗ[F] F) : (F × V) [⋀^Fin (n + 1)]→ₗ[F] F where
  toMultilinearMap := extendMultilinearMap D
  map_eq_zero_of_eq' := fun w r s hwrs hrs ↦ by
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · exact extendDet_eq_zero_of_lt_aux D ((s : ℕ) - (r : ℕ)) w r s hlt rfl hwrs
    · exact extendDet_eq_zero_of_lt_aux D ((r : ℕ) - (s : ℕ)) w s r hgt rfl hwrs.symm

@[simp]
theorem coe_extendAlternatingMap {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V] {n : ℕ}
    (D : V [⋀^Fin n]→ₗ[F] F) :
    (extendAlternatingMap D : (Fin (n + 1) → F × V) → F) = extendDet D := by
  rfl

theorem extendAlternatingMap_apply {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {n : ℕ} (D : V [⋀^Fin n]→ₗ[F] F) (w : Fin (n + 1) → F × V) :
    extendAlternatingMap D w = extendDet D w := by
  rfl

/-- Extending an `n`-determinant `D` on `V` via `extendDet` produces an `(n + 1)`-determinant on
`F × V`. -/
theorem IsNDeterminant.extendDet {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}
    {D : (Fin n → V) → F} (hD : IsNDeterminant D) :
    IsNDeterminant (Papers.arxiv_2306_01490.extendDet D) := by
  have hfinV : Module.Finite F V := hD.finite
  let A := extendAlternatingMap hD.toAlternatingMap
  have hA : (A : (Fin (n + 1) → F × V) → F) = Papers.arxiv_2306_01490.extendDet D := by
    simp [A]
  rw [isNDeterminant_iff_alternating]
  refine ⟨?_, ?_, ?_, inferInstance, ?_⟩
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hD.ne_zero
    intro h0
    have hval := congr_fun h0 (Fin.cons (1, 0) (fun j ↦ (0, v j)))
    exact hv (by simpa using hval)
  · rw [← hA]
    exact isMultilinear_coe_multilinearMap A.toMultilinearMap
  · rw [← hA]
    exact isAlternating_coe_alternatingMap A
  · rw [Module.finrank_prod, Module.finrank_self, hD.finrank_eq, add_comm]

private def finSuccPiEquivProd (F : Type*) [Semiring F] (n : ℕ) :
    (Fin (n + 1) → F) ≃ₗ[F] F × (Fin n → F) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := by ext <;> simp [Fin.tail]
  map_add' x y := by ext <;> simp [Fin.tail]
  map_smul' c x := by ext <;> simp [Fin.tail]

private lemma exists_isNDeterminant_fin_pi (F : Type*) [Field F] :
    ∀ n : ℕ, ∃ D : (Fin n → (Fin n → F)) → F, IsNDeterminant D
  | 0 => ⟨fun _ ↦ 1, isNDeterminant_zero_iff.mpr ⟨inferInstance, one_ne_zero⟩⟩
  | n + 1 => by
    obtain ⟨D, hD⟩ := exists_isNDeterminant_fin_pi F n
    exact ⟨compLinearEquivDet (extendDet D) (finSuccPiEquivProd F n),
      hD.extendDet.compLinearEquiv (finSuccPiEquivProd F n)⟩

/-- Every finite-dimensional vector space `V` over a field `F` with `Module.finrank F V = n`
admits an `n`-determinant. -/
theorem exists_isNDeterminant_of_finrank_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] {n : ℕ} (hdim : Module.finrank F V = n) :
    ∃ D : (Fin n → V) → F, IsNDeterminant D := by
  obtain ⟨D₀, hD₀⟩ := exists_isNDeterminant_fin_pi F n
  let b : Module.Basis (Fin n) F V := Module.finBasisOfFinrankEq F V hdim
  exact ⟨compLinearEquivDet D₀ b.equivFun, hD₀.compLinearEquiv b.equivFun⟩

/-- Every finite-dimensional vector space `V` over a field `F` admits a
`(Module.finrank F V)`-determinant. -/
theorem exists_isNDeterminant_finrank (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] : ∃ D : (Fin (Module.finrank F V) → V) → F, IsNDeterminant D :=
  exists_isNDeterminant_of_finrank_eq rfl

end ExtendingDeterminants

/-! ### Normalized $2$-determinant on $F \times F$ and non-uniqueness when $\dim V < n$ -/

section TwoDimensionalExampleAndNonUniqueness

/-- The identity `1`-determinant on a scalar type `F`, sending `x : Fin 1 → F` to `x 0`. -/
def idDetOne (F : Type*) (x : Fin 1 → F) : F := x 0

theorem idDetOne_def (F : Type*) : idDetOne F = fun x : Fin 1 → F ↦ x 0 := by rfl

@[simp, grind =]
theorem idDetOne_apply {F : Type*} (x : Fin 1 → F) : idDetOne F x = x 0 := by rfl

/-- Over any field `F`, `idDetOne F` is a `1`-determinant on `F`. -/
theorem isNDeterminant_idDetOne {F : Type*} [Field F] : IsNDeterminant (idDetOne F) :=
  isNDeterminant_one_iff.mpr ⟨1, one_ne_zero, fun x ↦ (one_mul (x 0)).symm⟩

/-- Standard `2`-determinant on `F × F`, sending `((a₁₁, a₁₂), (a₂₁, a₂₂))` to
`a₁₁ * a₂₂ - a₂₁ * a₁₂`. -/
def detTwoProd (F : Type*) [Ring F] (w : Fin 2 → F × F) : F :=
  (w 0).1 * (w 1).2 - (w 1).1 * (w 0).2

theorem detTwoProd_def (F : Type*) [Ring F] :
    detTwoProd F = fun w : Fin 2 → F × F ↦ (w 0).1 * (w 1).2 - (w 1).1 * (w 0).2 := by
  rfl

@[simp, grind =]
theorem detTwoProd_apply {F : Type*} [Ring F] (w : Fin 2 → F × F) :
    detTwoProd F w = (w 0).1 * (w 1).2 - (w 1).1 * (w 0).2 := by
  rfl

/-- On the standard ordered basis `((1, 0), (0, 1))` of `F × F`, `detTwoProd F` evaluates to
`1`. -/
theorem detTwoProd_stdBasis {F : Type*} [Ring F] :
    detTwoProd F ![(1, 0), (0, 1)] = 1 := by
  simp

/-- Extending `idDetOne F` via `extendDet` yields `detTwoProd F`. -/
theorem extendDet_idDetOne {F : Type*} [Ring F] :
    extendDet (idDetOne F) = detTwoProd F := by
  ext w
  rw [extendDet_def, detTwoProd_apply, Fin.sum_univ_two]
  have h0 : ((0 : Fin 2).succAbove 0 : Fin 2) = 1 := rfl
  have h1 : ((1 : Fin 2).succAbove 0 : Fin 2) = 0 := rfl
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, idDetOne_apply, h0, Fin.val_one,
    pow_one, h1, neg_mul, ← sub_eq_add_neg]

/-- Over any field `F`, `detTwoProd F` is a `2`-determinant on `F × F`. -/
theorem isNDeterminant_detTwoProd {F : Type*} [Field F] : IsNDeterminant (detTwoProd F) := by
  rw [← extendDet_idDetOne]
  exact isNDeterminant_idDetOne.extendDet

/-- Every `2`-determinant `D` on `F × F` normalized by `D ![(1, 0), (0, 1)] = 1` equals
`detTwoProd F`. -/
theorem eq_detTwoProd_of_isNDeterminant {F : Type*} [Field F] {D : (Fin 2 → F × F) → F}
    (hD : IsNDeterminant D) (hstd : D ![(1, 0), (0, 1)] = 1) :
    D = detTwoProd F := by
  obtain ⟨c, _, hc⟩ := exists_ne_zero_smul_of_isNDeterminant isNDeterminant_detTwoProd hD
  have hc1 : c = 1 := by
    have hval := hc ![(1, 0), (0, 1)]
    rw [hstd, detTwoProd_stdBasis, mul_one] at hval
    exact hval.symm
  ext w
  rw [hc w, hc1, one_mul]

/-- Over any field `F`, `detTwoProd F` is the unique `2`-determinant `D` on `F × F` satisfying
`D ![(1, 0), (0, 1)] = 1`. -/
theorem existsUnique_isNDeterminant_two_prod {F : Type*} [Field F] :
    ∃! D : (Fin 2 → F × F) → F, IsNDeterminant D ∧ D ![(1, 0), (0, 1)] = 1 :=
  ⟨detTwoProd F, ⟨isNDeterminant_detTwoProd, detTwoProd_stdBasis⟩,
    fun _ ⟨hD, hstd⟩ ↦ eq_detTwoProd_of_isNDeterminant hD hstd⟩

/-- Homogeneous cubic polynomial `v 0 * v 1 * (v 0 - v 1)` on `ℝ²`, witnessing a smooth nonzero
solution to the `2`-variable main equation on `ℝ` when `dim_ℝ ℝ = 1 < 2`. -/
def cubicMainEqWitness (v : Fin 2 → ℝ) : ℝ :=
  v 0 * v 1 * (v 0 - v 1)

theorem cubicMainEqWitness_def :
    cubicMainEqWitness = fun v : Fin 2 → ℝ ↦ v 0 * v 1 * (v 0 - v 1) := by
  rfl

@[simp, grind =]
theorem cubicMainEqWitness_apply (v : Fin 2 → ℝ) :
    cubicMainEqWitness v = v 0 * v 1 * (v 0 - v 1) := by
  rfl

/-- The cubic witness `cubicMainEqWitness` is nonzero on `Fin 2 → ℝ`. -/
theorem cubicMainEqWitness_ne_zero : cubicMainEqWitness ≠ 0 := fun h ↦ by
  have hval : cubicMainEqWitness ![2, 1] = 0 := congr_fun h ![2, 1]
  norm_num at hval

/-- On the `1`-dimensional real vector space `ℝ`, `cubicMainEqWitness` satisfies the `2`-variable
main equation. -/
theorem satisfiesMainEquation_cubicMainEqWitness :
    SatisfiesMainEquation cubicMainEqWitness := by
  rw [satisfiesMainEquation_def]
  intro v b
  rw [Fin.sum_univ_two]
  simp only [cubicMainEqWitness_apply, smul_eq_mul, Fin.isValue, Function.update_self, ne_eq,
    one_ne_zero, not_false_eq_true, Function.update_of_ne, zero_ne_one]
  ring

/-- The cubic function `cubicMainEqWitness` is not `ℝ`-multilinear. -/
theorem not_isMultilinear_cubicMainEqWitness : ¬ IsMultilinear ℝ cubicMainEqWitness := by
  rw [isMultilinear_def]
  rintro ⟨_, hhom⟩
  have h := hhom ![2, 1] 0 2 2
  have hupd1 : Function.update (![2, 1] : Fin 2 → ℝ) 0 (2 : ℝ) = ![2, 1] := by
    ext i; fin_cases i <;> rfl
  have hupd2 : Function.update (![2, 1] : Fin 2 → ℝ) 0 ((2 : ℝ) • (2 : ℝ)) = ![4, 1] := by
    ext i; fin_cases i <;> norm_num
  rw [hupd1, hupd2] at h
  norm_num [cubicMainEqWitness_apply] at h

/-- On `ℝ`, `cubicMainEqWitness` is not a scalar multiple of the piecewise main-equation solution
`example1Det`. -/
theorem not_exists_smul_cubicMainEqWitness_example1Det :
    ¬ ∃ c : ℝ, ∀ v : Fin 2 → ℝ, cubicMainEqWitness v = c * example1Det v := by
  rintro ⟨c, hc⟩
  have h21 := hc ![2, 1]
  have h31 := hc ![3, 1]
  rw [cubicMainEqWitness_apply, example1Det_of_ne_zero ![2, 1] (by norm_num) (by norm_num)] at h21
  rw [cubicMainEqWitness_apply, example1Det_of_ne_zero ![3, 1] (by norm_num) (by norm_num)] at h31
  norm_num at h21 h31
  linarith

/-- On `ℝ`, `example1Det` is not a scalar multiple of `cubicMainEqWitness`. -/
theorem not_exists_smul_example1Det_cubicMainEqWitness :
    ¬ ∃ c : ℝ, ∀ v : Fin 2 → ℝ, example1Det v = c * cubicMainEqWitness v := by
  rintro ⟨c, hc⟩
  have h21 := hc ![2, 1]
  have h31 := hc ![3, 1]
  rw [cubicMainEqWitness_apply, example1Det_of_ne_zero ![2, 1] (by norm_num) (by norm_num)] at h21
  rw [cubicMainEqWitness_apply, example1Det_of_ne_zero ![3, 1] (by norm_num) (by norm_num)] at h31
  norm_num at h21 h31
  linarith

/-- Dropping the dimension condition `dim_F V = n` destroys uniqueness up to scalar multiples for
nonzero solutions to the main equation: on `ℝ` with `n = 2`, `cubicMainEqWitness` and
`example1Det` are nonzero solutions to `SatisfiesMainEquation` with neither proportional to the
other. -/
theorem exists_nonproportional_satisfiesMainEquation_real_two :
    ∃ D₁ D₂ : (Fin 2 → ℝ) → ℝ,
      D₁ ≠ 0 ∧ D₂ ≠ 0 ∧ SatisfiesMainEquation D₁ ∧ SatisfiesMainEquation D₂ ∧
        (¬ ∃ c : ℝ, ∀ v, D₁ v = c * D₂ v) ∧ (¬ ∃ c : ℝ, ∀ v, D₂ v = c * D₁ v) :=
  ⟨cubicMainEqWitness, example1Det, cubicMainEqWitness_ne_zero, example1Det_ne_zero,
    satisfiesMainEquation_cubicMainEqWitness, satisfiesMainEquation_example1Det,
    not_exists_smul_cubicMainEqWitness_example1Det,
    not_exists_smul_example1Det_cubicMainEqWitness⟩

end TwoDimensionalExampleAndNonUniqueness

end Papers.arxiv_2306_01490
