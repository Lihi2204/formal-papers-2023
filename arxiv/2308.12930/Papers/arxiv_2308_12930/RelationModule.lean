module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wajid Mannan, "Explicit generators for the relation module in the example of Gruenberg-Linnell",
arXiv:2308.12930 (v1), https://arxiv.org/abs/2308.12930. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Quotient.BlanchfieldLyndon
public import Papers.arxiv_2308_12930.Group

import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Explicit Generators for the Gruenberg--Linnell Relation Module

This module formalizes Section 2 of W. H. Mannan, *Explicit generators for the relation module in
the example of Gruenberg--Linnell* (`arXiv:2308.12930v1`), including the right
$\mathbb{Z}[G]$-module structure on the relation module $M = N^{\mathrm{ab}}$ (via right
conjugation $m \cdot g = g^{-1} m g$), the free-group and relation-module identities, Lemma 2.1,
and Theorem 2.2 showing that the
$n + 1$ elements
$$X_i = E_i + D_i (1 - a_i) \quad (i = 1, \dots, n), \qquad X_{n+1} = \sum_{i=1}^n D_i$$
generate the entire relation module $M$ whenever $r_1, \dots, r_n$ are pairwise coprime.

## Main declarations

* `Papers.arxiv_2308_12930.RelMod`, `Papers.arxiv_2308_12930.groupRingInvolution`,
  `Papers.arxiv_2308_12930.instModuleOppositeRelMod`,
  `Papers.arxiv_2308_12930.op_smul_eq_involution_smul`:
  the relation module $M = \mathrm{Abelianization}(\ker(F \to G))$, the canonical group-ring
  involution $g \mapsto g^{-1}$, and the right $\mathbb{Z}[G]$-module structure
  `Module (ZG r)ᵐᵒᵖ (RelMod r)` compatible with the left module structure.
* `Papers.arxiv_2308_12930.genD`, `Papers.arxiv_2308_12930.genE`,
  `Papers.arxiv_2308_12930.genE_ne_zero`, `Papers.arxiv_2308_12930.nontrivial_relMod`,
  `Papers.arxiv_2308_12930.span_genD_genE_eq_top`:
  the canonical images $D_i, E_i \in M$ of $R_i, S_i$ generating $M$, nonvanishing of $E_i$ for
  $r_i \ge 1$, and nontriviality of $M$.
* `Papers.arxiv_2308_12930.prod_conj_relR_eq`,
  `Papers.arxiv_2308_12930.conj_relS_inv_mul_relS`,
  `Papers.arxiv_2308_12930.genD_rsmul_sigma`,
  `Papers.arxiv_2308_12930.genE_rsmul_one_sub_algA`:
  the free-group commutator/power identities and the relation-module identities
  $D_i \Sigma_i = E_i (1 - b_i^{-1})$ and $E_i (1 - a_i) = 0$.
* `Papers.arxiv_2308_12930.lemma_calc`: Lemma 2.1,
  $(E_i + D_i(1 - a_i))((1 - b_i^{-1})\Sigma_i + (\Sigma_i - r_i)\Gamma_i) = D_i r_i^2$.
* `Papers.arxiv_2308_12930.genX`, `Papers.arxiv_2308_12930.coeffD`,
  `Papers.arxiv_2308_12930.genD_eq_sum_coeffD_rsmul_genX`,
  `Papers.arxiv_2308_12930.span_genX_eq_top`,
  `Papers.arxiv_2308_12930.span_genX_left_eq_top`:
  the $n + 1$ explicit generators $X_1, \dots, X_{n+1}$, explicit coefficients expressing each
  $D_i$ as a right (and left) $\mathbb{Z}[G]$-linear combination of the $X_k$, and Theorem 2.2
  proving that $X_1, \dots, X_{n+1}$ generate $M$ as both a right and left $\mathbb{Z}[G]$-module.
* `Papers.arxiv_2308_12930.rTwoThree`,
  `Papers.arxiv_2308_12930.nontrivial_glGroup_two_three`,
  `Papers.arxiv_2308_12930.nontrivial_relMod_two_three`,
  `Papers.arxiv_2308_12930.span_genX_two_three_eq_top`:
  concrete intended-domain witness at $n = 2$, $(r_1, r_2) = (2, 3)$.

## Source correspondence

Corresponds to `relmodule.tex` (`arXiv:2308.12930v1`):
* Lines 67–80: `RelMod`, `instModuleOppositeRelMod`, `genD`, `genE`,
  `genE_ne_zero`, `nontrivial_relMod`, `span_genD_genE_eq_top`, `prod_conj_relR_eq`,
  `conj_relS_inv_mul_relS`, `genD_rsmul_sigma`, `genE_rsmul_one_sub_algA`.
* Lemma 2.1 (`\label{calc}`, lines 83–98): `lemma_calc`.
* Theorem 2.2 (`\label{main}`, lines 102–108): `genX`, `coeffD`,
  `genD_eq_sum_coeffD_rsmul_genX`, `span_genX_eq_top`, `span_genX_left_eq_top`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators commutatorElement

namespace Papers.arxiv_2308_12930

/-! ### 1. The Relation Module $M$ and Right $\mathbb{Z}[G]$-Module Structure -/

section RightModule

/-- The relation module $M$ of $\langle a_i, b_i \mid R_i, S_i \rangle$: the additive
abelianization of the normal closure of $\{R_i, S_i\}$ in $F$. -/
abbrev RelMod {n : ℕ} (r : Fin n → ℕ) : Type :=
  PresentedGroup.RelationAbelianization (relSet r)

/-- The canonical ring anti-homomorphism $\mathbb{Z}[G] \to \mathbb{Z}[G]^{\mathrm{op}}$ sending
$g \mapsto \mathrm{op}(g^{-1})$. -/
private noncomputable def groupRingToOp {n : ℕ} (r : Fin n → ℕ) : ZG r →+* (ZG r)ᵐᵒᵖ :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom (ZG r)ᵐᵒᵖ)
    { toFun := fun g : GLGroup r ↦ MulOpposite.op (MonoidAlgebra.single g⁻¹ (1 : ℤ))
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' := fun g h ↦ by
        rw [mul_inv_rev, ← MulOpposite.op_mul, MonoidAlgebra.single_mul_single, one_mul] }
    (fun c g ↦ by
      change (c : (ZG r)ᵐᵒᵖ) * MulOpposite.op (MonoidAlgebra.single g⁻¹ (1 : ℤ)) =
        MulOpposite.op (MonoidAlgebra.single g⁻¹ (1 : ℤ)) * (c : (ZG r)ᵐᵒᵖ)
      exact (Int.commute_cast _ c).symm.eq)

/-- The canonical ring involution $\mathbb{Z}[G]^{\mathrm{op}} \to \mathbb{Z}[G]$ sending
$\mathrm{op}(g) \mapsto g^{-1}$. -/
noncomputable def groupRingInvolution {n : ℕ} (r : Fin n → ℕ) : (ZG r)ᵐᵒᵖ →+* ZG r where
  toFun x := (groupRingToOp r x.unop).unop
  map_one' := by
    change (groupRingToOp r 1).unop = 1
    rw [map_one]
    rfl
  map_zero' := by
    change (groupRingToOp r 0).unop = 0
    rw [map_zero]
    rfl
  map_add' x y := by
    change (groupRingToOp r (x.unop + y.unop)).unop = _
    rw [map_add]
    rfl
  map_mul' x y := by
    change (groupRingToOp r (y.unop * x.unop)).unop = _
    rw [map_mul]
    rfl

@[simp]
theorem groupRingInvolution_op_single {n : ℕ} (r : Fin n → ℕ) (g : GLGroup r) (c : ℤ) :
    groupRingInvolution r (MulOpposite.op (MonoidAlgebra.single g c)) =
      MonoidAlgebra.single g⁻¹ c := by
  change (groupRingToOp r (MonoidAlgebra.single g c)).unop = MonoidAlgebra.single g⁻¹ c
  have h : groupRingToOp r (MonoidAlgebra.single g c) =
      MulOpposite.op (MonoidAlgebra.single g⁻¹ c) := by
    dsimp only [groupRingToOp]
    rw [MonoidAlgebra.liftNCRingHom_single]
    change (c : (ZG r)ᵐᵒᵖ) * MulOpposite.op (MonoidAlgebra.single g⁻¹ (1 : ℤ)) = _
    rw [← zsmul_one, smul_mul_assoc, one_mul, ← MulOpposite.op_smul,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h, MulOpposite.unop_op]

/-- `groupRingInvolution r` fixes natural-number scalars. -/
theorem groupRingInvolution_op_natCast {n : ℕ} (r : Fin n → ℕ) (k : ℕ) :
    groupRingInvolution r (MulOpposite.op (k : ZG r)) = (k : ZG r) := by
  change (groupRingToOp r (k : ZG r)).unop = (k : ZG r)
  rw [map_natCast]
  rfl

/-- `groupRingInvolution r` fixes integer scalars. -/
theorem groupRingInvolution_op_intCast {n : ℕ} (r : Fin n → ℕ) (k : ℤ) :
    groupRingInvolution r (MulOpposite.op (k : ZG r)) = (k : ZG r) := by
  change (groupRingToOp r (k : ZG r)).unop = (k : ZG r)
  rw [map_intCast]
  rfl

/-- `groupRingInvolution r` is surjective onto `ZG r`. -/
theorem groupRingInvolution_surjective {n : ℕ} (r : Fin n → ℕ) :
    Function.Surjective (groupRingInvolution r) := by
  intro u
  refine ⟨MulOpposite.op (groupRingInvolution r (MulOpposite.op u)), ?_⟩
  induction u using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, groupRingInvolution_op_single, groupRingInvolution_op_single,
      inv_inv]
  | add u₁ u₂ h₁ h₂ =>
    rw [MulOpposite.op_add, map_add, MulOpposite.op_add, map_add, h₁, h₂]
  | smul c u hu =>
    have hsmul : ∀ v : ZG r, c • v = (c : ZG r) * v := fun v ↦ by
      rw [← zsmul_one, smul_mul_assoc, one_mul]
    rw [hsmul, MulOpposite.op_mul, map_mul, groupRingInvolution_op_intCast, MulOpposite.op_mul,
      map_mul, groupRingInvolution_op_intCast, hu]

/-- Right $\mathbb{Z}[G]$-module structure on `RelMod r`, where $m \cdot g = [g^{-1} x g]$
corresponds to left scalar multiplication by `groupRingInvolution r (MulOpposite.op u)`. -/
noncomputable instance instModuleOppositeRelMod {n : ℕ} (r : Fin n → ℕ) :
    Module (ZG r)ᵐᵒᵖ (RelMod r) :=
  Module.compHom (RelMod r) (groupRingInvolution r)

/-- Right scalar multiplication by `MulOpposite.op u` on `RelMod r` equals left scalar
multiplication by `groupRingInvolution r (MulOpposite.op u)`. -/
theorem op_smul_eq_involution_smul {n : ℕ} (r : Fin n → ℕ) (u : ZG r) (m : RelMod r) :
    MulOpposite.op u • m = (groupRingInvolution r (MulOpposite.op u)) • m := (rfl)

/-- Right action of a single group element $g \in G$ on `RelMod r`:
$m \cdot g = g^{-1} \cdot_{\mathrm{left}} m$. -/
theorem op_single_smul {n : ℕ} (r : Fin n → ℕ) (g : GLGroup r) (c : ℤ) (m : RelMod r) :
    MulOpposite.op (MonoidAlgebra.single g c) • m =
      (MonoidAlgebra.single g⁻¹ c) • m := by
  rw [op_smul_eq_involution_smul, groupRingInvolution_op_single]

/-- Right action of a free-group lift $w \in F$ on an element `[x] ∈ RelMod r` is right
conjugation $[w^{-1} x w]$. -/
theorem op_single_mk_smul_of {n : ℕ} (r : Fin n → ℕ) (w : FreeGen n)
    (x : (PresentedGroup.mk (relSet r)).ker) :
    MulOpposite.op (MonoidAlgebra.single (PresentedGroup.mk (relSet r) w) (1 : ℤ)) •
        MonoidHom.RelationAbelianization.of (PresentedGroup.mk (relSet r)) x =
      MonoidHom.RelationAbelianization.of (PresentedGroup.mk (relSet r))
        (MulAut.conjNormal w⁻¹ x) := by
  rw [op_single_smul, ← map_inv, MonoidHom.RelationAbelianization.single_smul, one_smul,
    MonoidHom.RelationAbelianization.smul_of]

/-- Right action of an integer scalar `(k : ZG r)` on `RelMod r` agrees with `k • m`. -/
theorem op_intCast_smul {n : ℕ} (r : Fin n → ℕ) (k : ℤ) (m : RelMod r) :
    MulOpposite.op (k : ZG r) • m = k • m := by
  rw [op_smul_eq_involution_smul, groupRingInvolution_op_intCast, ← zsmul_one, smul_assoc, one_smul]

/-- Right action of a natural scalar `(k : ZG r)` on `RelMod r` agrees with `k • m`. -/
theorem op_natCast_smul {n : ℕ} (r : Fin n → ℕ) (k : ℕ) (m : RelMod r) :
    MulOpposite.op (k : ZG r) • m = k • m := by
  rw [op_smul_eq_involution_smul, groupRingInvolution_op_natCast, ← nsmul_one, smul_assoc, one_smul]

end RightModule

/-! ### 2. Canonical Generators $D_i, E_i$ and Relation-Module Identities -/

section RelatorIdentities

/-- The image $D_i \in M$ of the commutator relator $R_i = [a_i, b_i]$. -/
def genD {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : RelMod r :=
  PresentedGroup.RelationAbelianization.ofRelator (relR_mem_relSet r i)

/-- The image $E_i \in M$ of the power relator $S_i = a_i^{r_i}$. -/
def genE {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : RelMod r :=
  PresentedGroup.RelationAbelianization.ofRelator (relS_mem_relSet r i)

/-- Definitional unfolding of `genD`. -/
theorem genD_def {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    genD r i = PresentedGroup.RelationAbelianization.ofRelator (relR_mem_relSet r i) := (rfl)

/-- Definitional unfolding of `genE`. -/
theorem genE_def {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    genE r i = PresentedGroup.RelationAbelianization.ofRelator (relS_mem_relSet r i) := (rfl)

/-- When $1 \le r_i$, the image $E_i \in M$ of $S_i = a_i^{r_i}$ is nonzero. -/
theorem genE_ne_zero {n : ℕ} {r : Fin n → ℕ} {i : Fin n} (hri : 1 ≤ r i) :
    genE r i ≠ 0 := by
  intro h0
  let φ := PresentedGroup.mk (relSet r)
  let expA : FreeGen n →* Multiplicative ℤ :=
    FreeGroup.lift fun g ↦ match g with
      | .a j => if j = i then Multiplicative.ofAdd (1 : ℤ) else 1
      | .b _ => 1
  let f : φ.ker → ℤ := fun x ↦ Multiplicative.toAdd (expA x.1)
  have hmul : ∀ x y : φ.ker, f (x * y) = f x + f y := fun x y ↦ by
    dsimp only [f]
    rw [Subgroup.coe_mul, map_mul, toAdd_mul]
  let liftExp : RelMod r →+ ℤ := MonoidHom.RelationAbelianization.liftAdd f hmul
  have heval := congrArg liftExp h0
  rw [map_zero, genE_def, PresentedGroup.RelationAbelianization.ofRelator_def,
    MonoidHom.RelationAbelianization.liftAdd_of] at heval
  dsimp only [f, expA] at heval
  rw [relS_def, wordA_def, map_pow, FreeGroup.lift_apply_of] at heval
  dsimp only at heval
  rw [ite_eq_left rfl, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, toAdd_ofAdd] at heval
  omega

/-- Whenever $n \ge 1$ and $r_0 \ge 1$ (in particular when $r_i \ge 1$ for all $i$), the relation
module `RelMod r` is nontrivial. -/
theorem nontrivial_relMod {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i, 1 ≤ r i) :
    Nontrivial (RelMod r) :=
  ⟨⟨genE r ⟨0, hn⟩, 0, genE_ne_zero (hr ⟨0, hn⟩)⟩⟩

/-- The elements $D_i, E_i$ ($i \in \mathrm{Fin}\,n$) generate $M$ as a left
$\mathbb{Z}[G]$-module. -/
theorem span_genD_genE_left_eq_top {n : ℕ} (r : Fin n → ℕ) :
    Submodule.span (ZG r) (Set.range (genD r) ∪ Set.range (genE r)) = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.RelationAbelianization.span_relators_eq_top (relSet r)]
  refine Submodule.span_le.2 ?_
  rintro m ⟨w, hw, rfl⟩
  have hw' : w ∈ Set.range (relWord r) := by rwa [← relSet_def]
  rcases hw' with ⟨idx, rfl⟩
  cases idx with
  | R i =>
    refine Submodule.subset_span (Or.inl ⟨i, ?_⟩)
    rw [genD_def]
    simp only [relWord_R]
  | S i =>
    refine Submodule.subset_span (Or.inr ⟨i, ?_⟩)
    rw [genE_def]
    simp only [relWord_S]

/-- A subset of `RelMod r` spans `⊤` as a right $\mathbb{Z}[G]$-module if and only if it spans
`⊤` as a left $\mathbb{Z}[G]$-module. -/
theorem span_opposite_eq_top_iff {n : ℕ} (r : Fin n → ℕ) (s : Set (RelMod r)) :
    Submodule.span (ZG r)ᵐᵒᵖ s = ⊤ ↔ Submodule.span (ZG r) s = ⊤ := by
  have hmem : ∀ m : RelMod r, m ∈ Submodule.span (ZG r)ᵐᵒᵖ s ↔ m ∈ Submodule.span (ZG r) s := by
    intro m
    constructor
    · intro hm
      refine Submodule.span_induction (fun x hx ↦ Submodule.subset_span hx) (Submodule.zero_mem _)
        (fun x y _ _ hx hy ↦ Submodule.add_mem _ hx hy)
        (fun a x _ hx ↦ ?_) hm
      rw [← MulOpposite.op_unop a, op_smul_eq_involution_smul]
      exact Submodule.smul_mem _ _ hx
    · intro hm
      refine Submodule.span_induction (fun x hx ↦ Submodule.subset_span hx) (Submodule.zero_mem _)
        (fun x y _ _ hx hy ↦ Submodule.add_mem _ hx hy)
        (fun u x _ hx ↦ ?_) hm
      obtain ⟨a, rfl⟩ := groupRingInvolution_surjective r u
      rw [← MulOpposite.op_unop a, ← op_smul_eq_involution_smul]
      exact Submodule.smul_mem _ _ hx
  simp only [Submodule.eq_top_iff', hmem]

/-- The elements $D_i, E_i$ ($i \in \mathrm{Fin}\,n$) generate $M$ as a right
$\mathbb{Z}[G]$-module. -/
theorem span_genD_genE_eq_top {n : ℕ} (r : Fin n → ℕ) :
    Submodule.span (ZG r)ᵐᵒᵖ (Set.range (genD r) ∪ Set.range (genE r)) = ⊤ :=
  (span_opposite_eq_top_iff r _).2 (span_genD_genE_left_eq_top r)

/-- Free-group identity $\prod_{j=1}^k a_i^{-j} R_i a_i^j = b_i a_i^{-k} b_i^{-1} a_i^k$ for any
exponent $k \in \mathbb{N}$. -/
private theorem prod_conj_relR_nat {n : ℕ} (i : Fin n) (k : ℕ) :
    (List.ofFn fun j : Fin k ↦
        (wordA i ^ (j.1 + 1))⁻¹ * relR i * wordA i ^ (j.1 + 1)).prod =
      wordB i * (wordA i ^ k)⁻¹ * (wordB i)⁻¹ * wordA i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    simp only [relR_def, commutatorElement_def, pow_succ]
    group

/-- Free-group commutator-product identity
$(a_i^{-1} R_i a_i)(a_i^{-2} R_i a_i^2) \cdots (a_i^{-r_i} R_i a_i^{r_i}) =
b_i S_i^{-1} b_i^{-1} S_i$. -/
theorem prod_conj_relR_eq {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    (List.ofFn fun j : Fin (r i) ↦
        (wordA i ^ (j.1 + 1))⁻¹ * relR i * wordA i ^ (j.1 + 1)).prod =
      wordB i * (relS r i)⁻¹ * (wordB i)⁻¹ * relS r i := by
  rw [relS_def]
  exact prod_conj_relR_nat i (r i)

/-- Free-group conjugation identity $a_i^{-1} S_i^{-1} a_i S_i = 1$. -/
theorem conj_relS_inv_mul_relS {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    (wordA i)⁻¹ * (relS r i)⁻¹ * wordA i * relS r i = 1 := by
  rw [relS_def]
  have hcomm : Commute (wordA i) (wordA i ^ r i) := Commute.pow_right (Commute.refl _) (r i)
  calc
    (wordA i)⁻¹ * (wordA i ^ r i)⁻¹ * wordA i * wordA i ^ r i
      = (wordA i)⁻¹ * ((wordA i ^ r i)⁻¹ * wordA i) * wordA i ^ r i := by group
    _ = (wordA i)⁻¹ * (wordA i * (wordA i ^ r i)⁻¹) * wordA i ^ r i := by
        rw [hcomm.inv_right.symm.eq]
    _ = 1 := by group

/-- Helper converting a list product in `ker (PresentedGroup.mk (relSet r))` to a sum in
`RelMod r`. -/
private lemma of_list_prod {n : ℕ} (r : Fin n → ℕ)
    (L : List (PresentedGroup.mk (relSet r)).ker) :
    MonoidHom.RelationAbelianization.of (PresentedGroup.mk (relSet r)) L.prod =
      (L.map (MonoidHom.RelationAbelianization.of (PresentedGroup.mk (relSet r)))).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma coe_list_prod_subgroup {G : Type*} [Group G] (H : Subgroup G) (L : List H) :
    (L.prod : G) = (L.map (fun x : H ↦ (x : G))).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, Subgroup.coe_mul, ih]

private lemma op_finset_sum {R : Type*} [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → R) :
    MulOpposite.op (∑ i ∈ s, f i) = ∑ i ∈ s, MulOpposite.op (f i) :=
  map_sum MulOpposite.opAddEquiv f s

/-- Relation-module identity $D_i \Sigma_i = E_i (1 - b_i^{-1})$ in $M$. -/
theorem genD_rsmul_sigma {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    MulOpposite.op (sigma r i) • genD r i =
      MulOpposite.op (1 - algBInv r i) • genE r i := by
  let φ := PresentedGroup.mk (relSet r)
  let rSub : φ.ker := ⟨relR i, PresentedGroup.one_of_mem (relR_mem_relSet r i)⟩
  let sSub : φ.ker := ⟨relS r i, PresentedGroup.one_of_mem (relS_mem_relSet r i)⟩
  have hrSub : MonoidHom.RelationAbelianization.of φ rSub = genD r i := by
    rw [genD_def, PresentedGroup.RelationAbelianization.ofRelator_def]
  have hsSub : MonoidHom.RelationAbelianization.of φ sSub = genE r i := by
    rw [genE_def, PresentedGroup.RelationAbelianization.ofRelator_def]
  let L : List φ.ker := List.ofFn fun j : Fin (r i) ↦ MulAut.conjNormal (wordA i ^ (j.1 + 1))⁻¹ rSub
  let rhsKer : φ.ker := MulAut.conjNormal (wordB i) sSub⁻¹ * sSub
  have hprod : L.prod = rhsKer := by
    apply Subtype.ext
    rw [coe_list_prod_subgroup, List.map_ofFn]
    have hfun : ((fun x : φ.ker ↦ (x : FreeGen n)) ∘
        fun j : Fin (r i) ↦ MulAut.conjNormal (wordA i ^ (j.1 + 1))⁻¹ rSub) =
        fun j : Fin (r i) ↦ (wordA i ^ (j.1 + 1))⁻¹ * relR i * wordA i ^ (j.1 + 1) := by
      funext j
      rw [Function.comp_apply, MulAut.conjNormal_apply, inv_inv]
    rw [hfun]
    exact prod_conj_relR_eq r i
  have hab := congrArg (MonoidHom.RelationAbelianization.of φ) hprod
  rw [of_list_prod, List.map_ofFn, List.sum_ofFn] at hab
  have hrhs : MonoidHom.RelationAbelianization.of φ rhsKer =
      MulOpposite.op (1 - algBInv r i) • genE r i := by
    dsimp only [rhsKer]
    rw [MonoidHom.RelationAbelianization.of_mul, map_inv, MonoidHom.RelationAbelianization.of_inv]
    have hconj : MonoidHom.RelationAbelianization.of φ (MulAut.conjNormal (wordB i) sSub) =
        MulOpposite.op (algBInv r i) • genE r i := by
      have h := op_single_mk_smul_of r (wordB i)⁻¹ sSub
      rw [inv_inv, map_inv] at h
      have hmk : PresentedGroup.mk (relSet r) (wordB i) = elemB r i := by
        rw [wordB_def, elemB_def]; rfl
      rw [hmk, ← algBInv_def, hsSub] at h
      exact h.symm
    rw [hconj, hsSub, MulOpposite.op_sub, sub_smul, MulOpposite.op_one, one_smul]
    abel
  have hlhs :
      (∑ j : Fin (r i),
          MonoidHom.RelationAbelianization.of φ
            (MulAut.conjNormal (wordA i ^ (j.1 + 1))⁻¹ rSub)) =
        MulOpposite.op (sigma r i) • genD r i := by
    have hterm : ∀ j : Fin (r i),
        MonoidHom.RelationAbelianization.of φ
            (MulAut.conjNormal (wordA i ^ (j.1 + 1))⁻¹ rSub) =
          MulOpposite.op (algA r i ^ (j.1 + 1)) • genD r i := fun j ↦ by
      have h := op_single_mk_smul_of r (wordA i ^ (j.1 + 1)) rSub
      have hmk : PresentedGroup.mk (relSet r) (wordA i) = elemA r i := by
        rw [wordA_def, elemA_def]; rfl
      rw [map_pow, hmk, ← algA_pow, hrSub] at h
      exact h.symm
    simp_rw [hterm, ← Finset.sum_smul, ← op_finset_sum]
    congr 2
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ algA r i ^ (k + 1)) (r i), sigma_def]
    rcases Nat.eq_zero_or_pos (r i) with hr0 | hrpos
    · simp [hr0]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
      have hm' : r i = m + 1 := hm
      rw [hm', Finset.sum_range_succ, Finset.sum_range_succ', pow_zero, ← hm', algA_pow_r, add_comm]
  have hab' :
      (∑ j : Fin (r i),
          MonoidHom.RelationAbelianization.of φ
            (MulAut.conjNormal (wordA i ^ (j.1 + 1))⁻¹ rSub)) =
        MonoidHom.RelationAbelianization.of φ rhsKer := hab
  rw [hlhs, hrhs] at hab'
  exact hab'

/-- Relation-module identity $E_i (1 - a_i) = 0$ in $M$. -/
theorem genE_rsmul_one_sub_algA {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    MulOpposite.op (1 - algA r i) • genE r i = 0 := by
  let φ := PresentedGroup.mk (relSet r)
  let sSub : φ.ker := ⟨relS r i, PresentedGroup.one_of_mem (relS_mem_relSet r i)⟩
  have hsSub : MonoidHom.RelationAbelianization.of φ sSub = genE r i := by
    rw [genE_def, PresentedGroup.RelationAbelianization.ofRelator_def]
  have hid : MulAut.conjNormal (wordA i)⁻¹ sSub⁻¹ * sSub = 1 := by
    apply Subtype.ext
    simpa [sSub, MulAut.conjNormal_apply, mul_assoc] using conj_relS_inv_mul_relS r i
  have hab := congrArg (MonoidHom.RelationAbelianization.of φ) hid
  rw [MonoidHom.RelationAbelianization.of_mul, map_inv, MonoidHom.RelationAbelianization.of_inv,
    MonoidHom.RelationAbelianization.of_one] at hab
  have hconj : MonoidHom.RelationAbelianization.of φ (MulAut.conjNormal (wordA i)⁻¹ sSub) =
      MulOpposite.op (algA r i) • genE r i := by
    have h := op_single_mk_smul_of r (wordA i) sSub
    have hmk : PresentedGroup.mk (relSet r) (wordA i) = elemA r i := by
      rw [wordA_def, elemA_def]; rfl
    rw [hmk, ← algA_def, hsSub] at h
    exact h.symm
  rw [hconj, hsSub] at hab
  rw [MulOpposite.op_sub, sub_smul, MulOpposite.op_one, one_smul, sub_eq_zero]
  exact (neg_add_eq_zero.mp hab).symm

end RelatorIdentities

/-! ### 3. Multiplier Identity and Explicit Generators -/

section MainTheorem

/-- For each $i \in \mathrm{Fin}\,n$,
$$(E_i + D_i(1 - a_i))\bigl((1 - b_i^{-1})\Sigma_i + (\Sigma_i - r_i)\Gamma_i\bigr) =
  D_i r_i^2.$$ -/
theorem lemma_calc {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    MulOpposite.op ((1 - algBInv r i) * sigma r i + (sigma r i - (r i : ZG r)) * gamma r i) •
        (genE r i + MulOpposite.op (1 - algA r i) • genD r i) =
      MulOpposite.op ((r i : ZG r) ^ 2) • genD r i := by
  have h1 : MulOpposite.op ((1 - algBInv r i) * sigma r i) • genE r i =
      MulOpposite.op (sigma r i * (r i : ZG r)) • genD r i := by
    rw [MulOpposite.op_mul, mul_smul, ← genD_rsmul_sigma, ← mul_smul, ← MulOpposite.op_mul,
      sigma_sq]
  have h2 : MulOpposite.op ((sigma r i - (r i : ZG r)) * gamma r i) • genE r i = 0 := by
    rw [← one_sub_algA_mul_gamma r i, mul_assoc, MulOpposite.op_mul, mul_smul,
      genE_rsmul_one_sub_algA, smul_zero]
  have h3 : MulOpposite.op ((1 - algBInv r i) * sigma r i) •
      (MulOpposite.op (1 - algA r i) • genD r i) = 0 := by
    rw [← mul_smul, ← MulOpposite.op_mul, ← mul_assoc,
      (commute_one_sub_algA_one_sub_algBInv r i).eq, mul_assoc, one_sub_algA_mul_sigma, mul_zero,
      MulOpposite.op_zero, zero_smul]
  have h4 : MulOpposite.op ((sigma r i - (r i : ZG r)) * gamma r i) •
      (MulOpposite.op (1 - algA r i) • genD r i) =
      MulOpposite.op ((r i : ZG r) ^ 2 - sigma r i * (r i : ZG r)) • genD r i := by
    rw [← mul_smul, ← MulOpposite.op_mul, ← mul_assoc,
      (commute_one_sub_algA_sigma_sub_r r i).eq, mul_assoc, one_sub_algA_mul_gamma]
    have hsq : (sigma r i - (r i : ZG r)) * (sigma r i - (r i : ZG r)) =
        (r i : ZG r) ^ 2 - sigma r i * (r i : ZG r) := by
      have hcomm : (r i : ZG r) * sigma r i = sigma r i * (r i : ZG r) :=
        (Nat.commute_cast (sigma r i) (r i)).symm.eq
      calc
        (sigma r i - (r i : ZG r)) * (sigma r i - (r i : ZG r))
          = sigma r i * sigma r i - sigma r i * (r i : ZG r) -
              (r i : ZG r) * sigma r i + (r i : ZG r) * (r i : ZG r) := by
                rw [sub_mul, mul_sub, mul_sub]; abel
        _ = sigma r i * (r i : ZG r) - sigma r i * (r i : ZG r) -
              sigma r i * (r i : ZG r) + (r i : ZG r) ^ 2 := by
                rw [sigma_sq, hcomm, sq]
        _ = (r i : ZG r) ^ 2 - sigma r i * (r i : ZG r) := by abel
    rw [hsq]
  rw [smul_add, MulOpposite.op_add, add_smul, add_smul, h1, h2, h3, h4, add_zero, zero_add,
    ← add_smul, ← MulOpposite.op_add, add_sub_cancel]

/-- The group-ring multiplier
$m_i = (1 - b_i^{-1})\Sigma_i + (\Sigma_i - r_i)\Gamma_i \in \mathbb{Z}[G]$ sending
$E_i + D_i (1 - a_i)$ to $D_i r_i^2$. -/
noncomputable def calcMultiplier {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : ZG r :=
  (1 - algBInv r i) * sigma r i + (sigma r i - (r i : ZG r)) * gamma r i

/-- The $n + 1$ explicit generators $X_1, \dots, X_{n+1} \in M$:
$X_i = E_i + D_i (1 - a_i)$ for $i \in \mathrm{Fin}\,n$, and $X_{n+1} = \sum_{i=1}^n D_i$. -/
noncomputable def genX {n : ℕ} (r : Fin n → ℕ) : Fin (n + 1) → RelMod r :=
  Fin.snoc (fun i : Fin n ↦ genE r i + MulOpposite.op (1 - algA r i) • genD r i)
    (∑ i : Fin n, genD r i)

@[simp]
theorem genX_castSucc {n : ℕ} (r : Fin n → ℕ) (i : Fin n) :
    genX r i.castSucc = genE r i + MulOpposite.op (1 - algA r i) • genD r i :=
  Fin.snoc_castSucc _ _ i

@[simp]
theorem genX_last {n : ℕ} (r : Fin n → ℕ) :
    genX r (Fin.last n) = ∑ i : Fin n, genD r i :=
  Fin.snoc_last _ _

/-- Product $M_i = \prod_{j \ne i} r_j^2$ used for Bézout recovery of $D_i$. -/
private def otherSqProd {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∏ j ∈ Finset.univ.erase i, r j ^ 2

private lemma coprime_sq_otherSqProd {n : ℕ} {r : Fin n → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (r i) (r j)) (i : Fin n) :
    Nat.Coprime (r i ^ 2) (otherSqProd r i) := by
  rw [otherSqProd]
  refine Nat.Coprime.prod_right fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  exact (hcop hji.symm).pow 2 2

/-- Explicit group-ring coefficients expressing $D_i$ as a right $\mathbb{Z}[G]$-linear combination
of $X_1, \dots, X_{n+1}$ when $r_1, \dots, r_n$ are pairwise coprime. -/
noncomputable def coeffD {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : Fin (n + 1) → ZG r :=
  let a := Nat.gcdA (r i ^ 2) (otherSqProd r i)
  let b := Nat.gcdB (r i ^ 2) (otherSqProd r i)
  Fin.snoc
    (fun j : Fin n ↦
      if j = i then
        calcMultiplier r i * (a : ZG r)
      else
        -(calcMultiplier r j *
          ((b * (∏ k ∈ (Finset.univ.erase i).erase j, r k ^ 2 : ℕ) : ℤ) : ZG r)))
    ((b * (otherSqProd r i : ℤ) : ℤ) : ZG r)

/-- Explicit representation of each $D_i$ as a right $\mathbb{Z}[G]$-linear combination of
$X_1, \dots, X_{n+1}$ using `coeffD`. -/
theorem genD_eq_sum_coeffD_rsmul_genX {n : ℕ} {r : Fin n → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (r i) (r j)) (i : Fin n) :
    genD r i = ∑ k : Fin (n + 1), MulOpposite.op (coeffD r i k) • genX r k := by
  let a := Nat.gcdA (r i ^ 2) (otherSqProd r i)
  let b := Nat.gcdB (r i ^ 2) (otherSqProd r i)
  have hbez : (r i ^ 2 : ℤ) * a + (otherSqProd r i : ℤ) * b = 1 := by
    have hgcd := Nat.gcd_eq_gcd_ab (r i ^ 2) (otherSqProd r i)
    rw [(coprime_sq_otherSqProd hcop i).gcd_eq_one] at hgcd
    simpa [a, b] using hgcd.symm
  have hcalc : ∀ j : Fin n,
      MulOpposite.op (calcMultiplier r j) • genX r j.castSucc = ((r j : ℤ) ^ 2) • genD r j :=
    fun j ↦ by
      rw [genX_castSucc, calcMultiplier, lemma_calc]
      have hcast : ((r j : ZG r) ^ 2) = (((r j : ℤ) ^ 2 : ℤ) : ZG r) := by push_cast; rfl
      rw [hcast, op_intCast_smul]
  rw [Fin.sum_univ_castSucc]
  simp only [coeffD, Fin.snoc_castSucc, Fin.snoc_last]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hterm_i :
      MulOpposite.op (if i = i then calcMultiplier r i * (a : ZG r)
          else -(calcMultiplier r i *
            ((b * (∏ k ∈ (Finset.univ.erase i).erase i, r k ^ 2 : ℕ) : ℤ) : ZG r))) •
        genX r i.castSucc =
      (a * (r i : ℤ) ^ 2) • genD r i := by
    rw [ite_eq_left rfl, MulOpposite.op_mul, mul_smul, hcalc i, op_intCast_smul, smul_smul]
  have hterm_rest :
      ∑ j ∈ Finset.univ.erase i,
          MulOpposite.op (if j = i then calcMultiplier r i * (a : ZG r)
            else -(calcMultiplier r j *
              ((b * (∏ k ∈ (Finset.univ.erase i).erase j, r k ^ 2 : ℕ) : ℤ) : ZG r))) •
          genX r j.castSucc =
        - ∑ j ∈ Finset.univ.erase i, (b * (otherSqProd r i : ℤ)) • genD r j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [ite_eq_right hji, MulOpposite.op_neg, neg_smul, MulOpposite.op_mul, mul_smul, hcalc j,
      op_intCast_smul, smul_smul]
    congr 2
    have hprod_eq : (∏ k ∈ (Finset.univ.erase i).erase j, r k ^ 2) * r j ^ 2 =
        otherSqProd r i := by
      rw [otherSqProd, mul_comm]
      exact Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ r k ^ 2) hj
    have hprod_int :
        ((∏ k ∈ (Finset.univ.erase i).erase j, r k ^ 2 : ℕ) : ℤ) * ((r j : ℤ) ^ 2) =
          (otherSqProd r i : ℤ) := by
      exact_mod_cast hprod_eq
    rw [mul_assoc, hprod_int]
  have hlast :
      MulOpposite.op ((b * (otherSqProd r i : ℤ) : ℤ) : ZG r) • genX r (Fin.last n) =
        (b * (otherSqProd r i : ℤ)) • genD r i +
          ∑ j ∈ Finset.univ.erase i, (b * (otherSqProd r i : ℤ)) • genD r j := by
    rw [op_intCast_smul, genX_last, Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [hterm_i, hterm_rest, hlast]
  calc
    genD r i
      = (1 : ℤ) • genD r i := (one_zsmul _).symm
    _ = ((r i : ℤ) ^ 2 * a + (otherSqProd r i : ℤ) * b) • genD r i := by
          have hbez' : (r i : ℤ) ^ 2 * a + (otherSqProd r i : ℤ) * b = 1 := by
            simpa using hbez
          rw [hbez']
    _ = (a * (r i : ℤ) ^ 2) • genD r i + (b * (otherSqProd r i : ℤ)) • genD r i := by
          rw [add_smul, mul_comm ((r i : ℤ) ^ 2) a, mul_comm (otherSqProd r i : ℤ) b]
    _ = (a * (r i : ℤ) ^ 2) • genD r i +
          -(∑ j ∈ Finset.univ.erase i, (b * (otherSqProd r i : ℤ)) • genD r j) +
          ((b * (otherSqProd r i : ℤ)) • genD r i +
            ∑ j ∈ Finset.univ.erase i, (b * (otherSqProd r i : ℤ)) • genD r j) := by
          abel

/-- If $r_1, \dots, r_n$ are pairwise coprime, then $X_1, \dots, X_{n+1}$ generate the entire
relation module $M$ as a right $\mathbb{Z}[G]$-module. -/
theorem span_genX_eq_top {n : ℕ} {r : Fin n → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (r i) (r j)) :
    Submodule.span (ZG r)ᵐᵒᵖ (Set.range (genX r)) = ⊤ := by
  rw [eq_top_iff, ← span_genD_genE_eq_top r]
  refine Submodule.span_le.2 ?_
  have hD : ∀ i : Fin n, genD r i ∈ Submodule.span (ZG r)ᵐᵒᵖ (Set.range (genX r)) := fun i ↦ by
    rw [genD_eq_sum_coeffD_rsmul_genX hcop i]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rintro m (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact hD i
  · have hE : genE r i = genX r i.castSucc - MulOpposite.op (1 - algA r i) • genD r i := by
      rw [genX_castSucc, add_sub_cancel_right]
    rw [hE]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.castSucc, rfl⟩)
      (Submodule.smul_mem _ _ (hD i))

/-- If $r_1, \dots, r_n$ are pairwise coprime, then $X_1, \dots, X_{n+1}$ generate $M$ as a left
$\mathbb{Z}[G]$-module. -/
theorem span_genX_left_eq_top {n : ℕ} {r : Fin n → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (r i) (r j)) :
    Submodule.span (ZG r) (Set.range (genX r)) = ⊤ :=
  (span_opposite_eq_top_iff r _).1 (span_genX_eq_top hcop)

end MainTheorem

/-! ### 4. Concrete Intended-Domain Witness ($n = 2$, $r = (2, 3)$) -/

section Witness

/-- The standard pairwise-coprime parameter tuple $(2, 3)$ for $n = 2$. -/
def rTwoThree : Fin 2 → ℕ := ![2, 3]

/-- Definitional unfolding of `rTwoThree`. -/
theorem rTwoThree_def : rTwoThree = ![2, 3] := (rfl)

private theorem pairwise_coprime_rTwoThree :
    Pairwise fun i j : Fin 2 ↦ Nat.Coprime (rTwoThree i) (rTwoThree j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · decide
  · decide
  · exact (hij rfl).elim

/-- The Gruenberg--Linnell group $(C_2 \times \mathbb{Z}) * (C_3 \times \mathbb{Z})$ is
nontrivial. -/
theorem nontrivial_glGroup_two_three : Nontrivial (GLGroup rTwoThree) := by
  refine ⟨⟨elemB rTwoThree 0, 1, fun h ↦ ?_⟩⟩
  let proj : FreeProdCyclicInt rTwoThree →* Multiplicative ℤ :=
    Monoid.CoprodI.lift fun i ↦ if i = 0 then MonoidHom.snd _ _ else 1
  have hp : proj (glGroupEquivFreeProd rTwoThree (elemB rTwoThree 0)) =
      proj (glGroupEquivFreeProd rTwoThree 1) :=
    congrArg (fun x ↦ proj (glGroupEquivFreeProd rTwoThree x)) h
  rw [glGroupEquivFreeProd_elemB, _root_.map_one (glGroupEquivFreeProd rTwoThree),
    _root_.map_one proj] at hp
  have hval : proj (Monoid.CoprodI.of (M := fun j ↦
        Multiplicative (ZMod (rTwoThree j)) × Multiplicative ℤ)
      ((1 : Multiplicative (ZMod (rTwoThree 0))), Multiplicative.ofAdd (1 : ℤ))) =
      Multiplicative.ofAdd (1 : ℤ) := by
    simp [proj]
  rw [hval] at hp
  have h10 : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective hp
  exact one_ne_zero h10

/-- The relation module of $(C_2 \times \mathbb{Z}) * (C_3 \times \mathbb{Z})$ is nontrivial. -/
theorem nontrivial_relMod_two_three : Nontrivial (RelMod rTwoThree) :=
  nontrivial_relMod (by decide : 1 ≤ 2) (fun i ↦ by rw [rTwoThree_def]; fin_cases i <;> decide)

/-- At $n = 2$, $(r_1, r_2) = (2, 3)$, the $3$ explicit generators $X_1, X_2, X_3$ generate the
relation module of $(C_2 \times \mathbb{Z}) * (C_3 \times \mathbb{Z})$. -/
theorem span_genX_two_three_eq_top :
    Submodule.span (ZG rTwoThree)ᵐᵒᵖ (Set.range (genX rTwoThree)) = ⊤ :=
  span_genX_eq_top pairwise_coprime_rTwoThree

end Witness

end Papers.arxiv_2308_12930

end
