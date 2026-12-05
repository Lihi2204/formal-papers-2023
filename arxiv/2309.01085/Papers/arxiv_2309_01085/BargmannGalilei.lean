/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The quantum vortices
   dynamics: spatio-temporal scale hierarchy and origin of turbulence", arXiv:2309.01085,
   https://arxiv.org/abs/2309.01085, DOI: https://doi.org/10.1088/1402-4896/ad8d90. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-!
# The 11-Dimensional Bargmann--Galilei Lie Algebra and Its Universal Enveloping Algebra

This module constructs the eleven-dimensional centrally extended Galilei (Bargmann) Lie algebra
$\widetilde{\mathfrak{g}}_3$ and its universal enveloping algebra $U(\widetilde{\mathfrak{g}}_3)$
underlying the group-theoretic vortex energy formulation in Section 1 of S. V. Talalov,
*The quantum vortices dynamics: spatio-temporal scale hierarchy and origin of turbulence*
(`arXiv:2309.01085`).

To resolve the logarithmic core-radius divergence of thin vortex filaments without ad-hoc cutoffs,
the spacetime symmetry group is extended to the centrally extended Galilei group
$\widetilde{\mathcal{G}}_3$ with central charge $\mu_0$ (inverse mass parameter
$\mathrm{invMu} = 1 / \mu_0$). Its eleven generators comprise spatial rotations $\hat{M}_i$,
Galilean velocity boosts $\hat{B}_i$, spatial translations $\hat{P}_i$ ($i \in \{0, 1, 2\}$), time
translation $\hat{H}$, and the central generator $\hat{I}$.

## Main declarations

* **Three-dimensional Levi-Civita symbol**:
  * `leviCivita3`, `leviCivita3_def`: polymorphic permutation symbol
    $\varepsilon_{ijk} \in \{-1, 0, 1\}$ over any `Ring R`.
  * `leviCivita3_self_left`, `leviCivita3_self_right`, `leviCivita3_self_outer`: vanishing on
    repeated indices.
  * `leviCivita3_swap_left`, `leviCivita3_swap_right`, `leviCivita3_swap_outer`,
    `leviCivita3_cyclic`, `leviCivita3_cyclic_right`: full skew-symmetry and cyclic invariance.
  * `sum_leviCivita3_smul_symm`, `sum_leviCivita3_mul_symm`: vanishing of contractions against
    symmetric two-index families in any `R`-module.
  * `sum_leviCivita3_mul_leviCivita3`, `sum_leviCivita3_mul_leviCivita3_right`,
    `sum_sum_leviCivita3_mul_leviCivita3`: one- and two-index $\varepsilon$--$\delta$ contraction
    identities.
* **11D Bargmann--Galilei carrier and linear structure**:
  * `BargmannGalilei`: `@[ext]` structure with coordinates `rot`, `boost`, `trans`, `time`, and
    `central`, equipped with `Zero`, `Add`, `Neg`, `Sub`, `SMul`, `AddCommGroup`, `Module R`,
    `Module.Free R`, and `Module.Finite R` instances over `[CommRing R]`.
  * `bargmannEquivFin11`, `bargmannBasis`, `finrank_bargmannGalilei`: canonical `R`-linear
    equivalence with `Fin 11 → R`, `11`-element module basis, and rank identity
    `Module.finrank R (BargmannGalilei R invMu) = 11`.
  * `genM`, `genB`, `genP`, `genH`, `genI`, `eq_sum_gens`: canonical basis generators and
    coordinate decomposition of arbitrary elements.
* **Bargmann--Galilei Lie algebra structure**:
  * `BargmannGalilei.instLieRing`, `BargmannGalilei.instLieAlgebra`: verified `LieRing` (including
    the Jacobi identity) and `LieAlgebra R` instances on `BargmannGalilei R invMu`.
  * `lie_genM_genM`, `lie_genM_genB`, `lie_genB_genM`, `lie_genM_genP`, `lie_genP_genM`,
    `lie_genB_genH`, `lie_genH_genB`, `lie_genB_genP`, `lie_genP_genB`, `lie_genM_genH`,
    `lie_genH_genM`, `lie_genP_genH`, `lie_genH_genP`, `lie_genP_genP`, `lie_genB_genB`,
    `genI_lie`, `lie_genI`: complete generator bracket table.
  * `mem_center_genI`, `lie_genB_genP_self_ne_zero`: centrality of `genI` and non-abelian witness
    over `[Nontrivial R]`.
* **Universal enveloping algebra**:
  * `BargmannEnveloping`: the pure universal enveloping algebra
    `UniversalEnvelopingAlgebra ℝ (BargmannGalilei ℝ (1 / μ₀))`.
  * `opM`, `opB`, `opP`, `opH`, `opI`, `map_ι_eq_sum_ops`: canonical enveloping-algebra generators
    and `ι`-expansion.
  * `opM_mul_opM_sub`, `opM_mul_opB_sub`, `opM_mul_opP_sub`, `opP_mul_opM_sub`, `opB_mul_opM_sub`,
    `opB_mul_opH_sub`, `opH_mul_opB_sub`, `opB_mul_opP_sub`, `opP_mul_opB_sub`, `opP_mul_opP`,
    `opB_mul_opB`, `opP_mul_opH`, `opM_mul_opH`: associative commutation relations in
    `BargmannEnveloping μ₀`.
  * `mem_center_opI`, `opI_mul_comm`, `mem_center_bargmannEnveloping_iff`: centrality of `opI μ₀`
    and generator criterion for membership in `Subalgebra.center ℝ (BargmannEnveloping μ₀)`.

## Source correspondence

* `Talalov_oct24.tex`, Section 1, lines 80--91:
  centrally extended Galilei group $\widetilde{\mathcal{G}}_3$, Lie algebra generators
  $\hat{M}_i, \hat{H}, \hat{P}_i, \hat{B}_i$ ($i = x, y, z$), unit/central generator $\hat{I}$,
  and central charge $\mu_0$ (providing the algebraic carrier and enveloping-algebra calculus for
  the Casimir invariants $\hat{C}_1, \hat{C}_2, \hat{C}_3$ and `\label{E_general}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_01085

open LieAlgebra

/-! ### Three-dimensional Levi-Civita symbol and contraction identities -/

section LeviCivita

variable {R : Type*} [Ring R]

/-- Three-dimensional Levi-Civita permutation symbol $\varepsilon_{ijk} \in \{-1, 0, 1\}$ valued in
a ring `R`. -/
def leviCivita3 (i j k : Fin 3) : R :=
  match i.val, j.val, k.val with
  | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
  | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
  | _, _, _ => 0

/-- Pattern-matching definition of `leviCivita3`. -/
lemma leviCivita3_def (i j k : Fin 3) :
    leviCivita3 (R := R) i j k =
      match i.val, j.val, k.val with
      | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
      | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
      | _, _, _ => 0 :=
  rfl

@[simp, grind =] lemma leviCivita3_012 : leviCivita3 (R := R) 0 1 2 = 1 := rfl
@[simp, grind =] lemma leviCivita3_120 : leviCivita3 (R := R) 1 2 0 = 1 := rfl
@[simp, grind =] lemma leviCivita3_201 : leviCivita3 (R := R) 2 0 1 = 1 := rfl
@[simp, grind =] lemma leviCivita3_021 : leviCivita3 (R := R) 0 2 1 = -1 := rfl
@[simp, grind =] lemma leviCivita3_210 : leviCivita3 (R := R) 2 1 0 = -1 := rfl
@[simp, grind =] lemma leviCivita3_102 : leviCivita3 (R := R) 1 0 2 = -1 := rfl

@[simp, grind =]
lemma leviCivita3_self_left (i k : Fin 3) : leviCivita3 (R := R) i i k = 0 := by
  fin_cases i <;> fin_cases k <;> rfl

@[simp, grind =]
lemma leviCivita3_self_right (i j : Fin 3) : leviCivita3 (R := R) i j j = 0 := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =]
lemma leviCivita3_self_outer (i j : Fin 3) : leviCivita3 (R := R) i j i = 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Skew-symmetry of `leviCivita3` under swapping the first two indices. -/
theorem leviCivita3_swap_left (i j k : Fin 3) :
    leviCivita3 (R := R) j i k = -leviCivita3 (R := R) i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita3]

/-- Skew-symmetry of `leviCivita3` under swapping the last two indices. -/
theorem leviCivita3_swap_right (i j k : Fin 3) :
    leviCivita3 (R := R) i k j = -leviCivita3 (R := R) i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita3]

/-- Skew-symmetry of `leviCivita3` under swapping the first and third indices. -/
theorem leviCivita3_swap_outer (i j k : Fin 3) :
    leviCivita3 (R := R) k j i = -leviCivita3 (R := R) i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita3]

/-- Invariance of `leviCivita3` under left cyclic shift of its three indices. -/
theorem leviCivita3_cyclic (i j k : Fin 3) :
    leviCivita3 (R := R) j k i = leviCivita3 (R := R) i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- Invariance of `leviCivita3` under right cyclic shift of its three indices. -/
theorem leviCivita3_cyclic_right (i j k : Fin 3) :
    leviCivita3 (R := R) k i j = leviCivita3 (R := R) i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- Unital ring homomorphisms preserve `leviCivita3`. -/
theorem map_leviCivita3 {S F : Type*} [Ring S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (i j k : Fin 3) :
    φ (leviCivita3 i j k) = leviCivita3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita3]

/-- Contracting the last two indices of `leviCivita3` via scalar multiplication against a symmetric
two-index family in an `R`-module vanishes identically. -/
theorem sum_leviCivita3_smul_symm {M : Type*} [AddCommGroup M] [Module R M] (i : Fin 3)
    {f : Fin 3 → Fin 3 → M} (hf : ∀ j k, f j k = f k j) :
    ∑ j : Fin 3, ∑ k : Fin 3, (leviCivita3 i j k : R) • f j k = 0 := by
  fin_cases i <;> simp [Fin.sum_univ_three, hf 1 0, hf 2 0, hf 2 1]

/-- Contracting the last two indices of `leviCivita3` via multiplication against a symmetric
two-index family in `R` vanishes identically. -/
theorem sum_leviCivita3_mul_symm (i : Fin 3) {f : Fin 3 → Fin 3 → R}
    (hf : ∀ j k, f j k = f k j) :
    ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 (R := R) i j k * f j k = 0 :=
  sum_leviCivita3_smul_symm (R := R) (M := R) i hf

/-- Single-index $\varepsilon$--$\delta$ contraction identity on the first index of `leviCivita3`.
-/
theorem sum_leviCivita3_mul_leviCivita3 (j k l m : Fin 3) :
    ∑ i : Fin 3, leviCivita3 (R := R) i j k * leviCivita3 (R := R) i l m =
      (if j = l then (1 : R) else 0) * (if k = m then 1 else 0) -
        (if j = m then 1 else 0) * (if k = l then 1 else 0) := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;>
    simp [Fin.sum_univ_three, leviCivita3]

/-- Single-index $\varepsilon$--$\delta$ contraction identity on the third index of `leviCivita3`.
-/
theorem sum_leviCivita3_mul_leviCivita3_right (i j l m : Fin 3) :
    ∑ k : Fin 3, leviCivita3 (R := R) i j k * leviCivita3 (R := R) l m k =
      (if i = l then (1 : R) else 0) * (if j = m then 1 else 0) -
        (if i = m then 1 else 0) * (if j = l then 1 else 0) := by
  simp_rw [← leviCivita3_cyclic_right (R := R) i j, ← leviCivita3_cyclic_right (R := R) l m]
  exact sum_leviCivita3_mul_leviCivita3 i j l m

/-- Two-index contraction identity $\sum_{j, k} \varepsilon_{ijk} \varepsilon_{ljk} = 2 \delta_{il}$
over `R`. -/
theorem sum_sum_leviCivita3_mul_leviCivita3 (i l : Fin 3) :
    ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 (R := R) i j k * leviCivita3 (R := R) l j k =
      if i = l then (2 : R) else 0 := by
  fin_cases i <;> fin_cases l <;> simp [Fin.sum_univ_three, leviCivita3, one_add_one_eq_two]

end LeviCivita

/-! ### 11-dimensional Bargmann--Galilei carrier, module structure, and canonical basis -/

/-- Eleven-dimensional centrally extended Galilei (Bargmann) Lie algebra carrier over `R` with
inverse central-charge parameter `invMu : R` ($1 / \mu_0$ in physical units). -/
@[ext]
structure BargmannGalilei (R : Type*) (invMu : R) where
  /-- Spatial rotation coordinates along the three axes (`M₀, M₁, M₂`). -/
  rot : Fin 3 → R
  /-- Galilean velocity-boost coordinates along the three axes (`B₀, B₁, B₂`). -/
  boost : Fin 3 → R
  /-- Spatial momentum / translation coordinates along the three axes (`P₀, P₁, P₂`). -/
  trans : Fin 3 → R
  /-- Time-translation (Hamiltonian) coordinate (`H`). -/
  time : R
  /-- Central-charge coordinate (`I`). -/
  central : R

namespace BargmannGalilei

section ModuleStructure

variable {R : Type*} [CommRing R] {invMu : R}

/-- Zero element of `BargmannGalilei R invMu`. -/
instance instZero : Zero (BargmannGalilei R invMu) where
  zero := ⟨0, 0, 0, 0, 0⟩

/-- Default element (`0`) of `BargmannGalilei R invMu`. -/
instance instInhabited : Inhabited (BargmannGalilei R invMu) where
  default := 0

/-- Componentwise addition on `BargmannGalilei R invMu`. -/
instance instAdd : Add (BargmannGalilei R invMu) where
  add x y := ⟨x.rot + y.rot, x.boost + y.boost, x.trans + y.trans,
    x.time + y.time, x.central + y.central⟩

/-- Componentwise negation on `BargmannGalilei R invMu`. -/
instance instNeg : Neg (BargmannGalilei R invMu) where
  neg x := ⟨-x.rot, -x.boost, -x.trans, -x.time, -x.central⟩

/-- Componentwise subtraction on `BargmannGalilei R invMu`. -/
instance instSub : Sub (BargmannGalilei R invMu) where
  sub x y := ⟨x.rot - y.rot, x.boost - y.boost, x.trans - y.trans,
    x.time - y.time, x.central - y.central⟩

/-- Componentwise scalar multiplication by `R` on `BargmannGalilei R invMu`. -/
instance instSMul : SMul R (BargmannGalilei R invMu) where
  smul c x := ⟨c • x.rot, c • x.boost, c • x.trans, c • x.time, c • x.central⟩

@[simp, grind =] lemma zero_rot : (0 : BargmannGalilei R invMu).rot = 0 := rfl
@[simp, grind =] lemma zero_boost : (0 : BargmannGalilei R invMu).boost = 0 := rfl
@[simp, grind =] lemma zero_trans : (0 : BargmannGalilei R invMu).trans = 0 := rfl
@[simp, grind =] lemma zero_time : (0 : BargmannGalilei R invMu).time = 0 := rfl
@[simp, grind =] lemma zero_central : (0 : BargmannGalilei R invMu).central = 0 := rfl

@[simp, grind =]
lemma add_rot (x y : BargmannGalilei R invMu) : (x + y).rot = x.rot + y.rot := rfl
@[simp, grind =]
lemma add_boost (x y : BargmannGalilei R invMu) : (x + y).boost = x.boost + y.boost := rfl
@[simp, grind =]
lemma add_trans (x y : BargmannGalilei R invMu) : (x + y).trans = x.trans + y.trans := rfl
@[simp, grind =]
lemma add_time (x y : BargmannGalilei R invMu) : (x + y).time = x.time + y.time := rfl
@[simp, grind =]
lemma add_central (x y : BargmannGalilei R invMu) : (x + y).central = x.central + y.central := rfl

@[simp, grind =] lemma neg_rot (x : BargmannGalilei R invMu) : (-x).rot = -x.rot := rfl
@[simp, grind =] lemma neg_boost (x : BargmannGalilei R invMu) : (-x).boost = -x.boost := rfl
@[simp, grind =] lemma neg_trans (x : BargmannGalilei R invMu) : (-x).trans = -x.trans := rfl
@[simp, grind =] lemma neg_time (x : BargmannGalilei R invMu) : (-x).time = -x.time := rfl
@[simp, grind =] lemma neg_central (x : BargmannGalilei R invMu) : (-x).central = -x.central := rfl

@[simp, grind =]
lemma sub_rot (x y : BargmannGalilei R invMu) : (x - y).rot = x.rot - y.rot := rfl
@[simp, grind =]
lemma sub_boost (x y : BargmannGalilei R invMu) : (x - y).boost = x.boost - y.boost := rfl
@[simp, grind =]
lemma sub_trans (x y : BargmannGalilei R invMu) : (x - y).trans = x.trans - y.trans := rfl
@[simp, grind =]
lemma sub_time (x y : BargmannGalilei R invMu) : (x - y).time = x.time - y.time := rfl
@[simp, grind =]
lemma sub_central (x y : BargmannGalilei R invMu) : (x - y).central = x.central - y.central := rfl

@[simp, grind =] lemma smul_rot (c : R) (x : BargmannGalilei R invMu) : (c • x).rot = c • x.rot :=
  rfl
@[simp, grind =]
lemma smul_boost (c : R) (x : BargmannGalilei R invMu) : (c • x).boost = c • x.boost := rfl
@[simp, grind =]
lemma smul_trans (c : R) (x : BargmannGalilei R invMu) : (c • x).trans = c • x.trans := rfl
@[simp, grind =]
lemma smul_time (c : R) (x : BargmannGalilei R invMu) : (c • x).time = c • x.time := rfl
@[simp, grind =]
lemma smul_central (c : R) (x : BargmannGalilei R invMu) : (c • x).central = c • x.central := rfl

/-- Additive commutative group structure on `BargmannGalilei R invMu`. -/
instance instAddCommGroup : AddCommGroup (BargmannGalilei R invMu) where
  add_assoc x y z := by ext <;> apply add_assoc
  zero_add x := by ext <;> apply zero_add
  add_zero x := by ext <;> apply add_zero
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> apply neg_add_cancel
  add_comm x y := by ext <;> apply add_comm
  sub_eq_add_neg x y := by ext <;> apply sub_eq_add_neg

/-- `R`-module structure on `BargmannGalilei R invMu`. -/
instance instModule : Module R (BargmannGalilei R invMu) where
  one_smul x := by ext <;> simp
  mul_smul c d x := by ext <;> simp <;> ring
  smul_zero c := by ext <;> simp
  smul_add c x y := by ext <;> simp <;> ring
  add_smul c d x := by ext <;> simp <;> ring
  zero_smul x := by ext <;> simp

@[simp, grind =]
lemma sum_rot {ι : Type*} (s : Finset ι) (f : ι → BargmannGalilei R invMu) :
    (∑ a ∈ s, f a).rot = ∑ a ∈ s, (f a).rot :=
  map_sum (AddMonoidHom.mk' rot add_rot) f s

@[simp, grind =]
lemma sum_boost {ι : Type*} (s : Finset ι) (f : ι → BargmannGalilei R invMu) :
    (∑ a ∈ s, f a).boost = ∑ a ∈ s, (f a).boost :=
  map_sum (AddMonoidHom.mk' boost add_boost) f s

@[simp, grind =]
lemma sum_trans {ι : Type*} (s : Finset ι) (f : ι → BargmannGalilei R invMu) :
    (∑ a ∈ s, f a).trans = ∑ a ∈ s, (f a).trans :=
  map_sum (AddMonoidHom.mk' trans add_trans) f s

@[simp, grind =]
lemma sum_time {ι : Type*} (s : Finset ι) (f : ι → BargmannGalilei R invMu) :
    (∑ a ∈ s, f a).time = ∑ a ∈ s, (f a).time :=
  map_sum (AddMonoidHom.mk' time add_time) f s

@[simp, grind =]
lemma sum_central {ι : Type*} (s : Finset ι) (f : ι → BargmannGalilei R invMu) :
    (∑ a ∈ s, f a).central = ∑ a ∈ s, (f a).central :=
  map_sum (AddMonoidHom.mk' central add_central) f s

end ModuleStructure

end BargmannGalilei

section BasisAndGenerators

variable {R : Type*} [CommRing R]

/-- Explicit `R`-linear coordinate isomorphism between `BargmannGalilei R invMu` and `Fin 11 → R`,
mapping indices `0..2` to `rot`, `3..5` to `boost`, `6..8` to `trans`, `9` to `time`, and `10` to
`central`. -/
def bargmannEquivFin11 (invMu : R) : BargmannGalilei R invMu ≃ₗ[R] (Fin 11 → R) where
  toFun x i :=
    match i.val with
    | 0 => x.rot 0
    | 1 => x.rot 1
    | 2 => x.rot 2
    | 3 => x.boost 0
    | 4 => x.boost 1
    | 5 => x.boost 2
    | 6 => x.trans 0
    | 7 => x.trans 1
    | 8 => x.trans 2
    | 9 => x.time
    | _ => x.central
  invFun v :=
    { rot := fun i ↦ match i.val with | 0 => v 0 | 1 => v 1 | _ => v 2
      boost := fun i ↦ match i.val with | 0 => v 3 | 1 => v 4 | _ => v 5
      trans := fun i ↦ match i.val with | 0 => v 6 | 1 => v 7 | _ => v 8
      time := v 9
      central := v 10 }
  left_inv x := by
    ext i <;> try (fin_cases i <;> rfl)
    all_goals rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

@[simp, grind =]
lemma bargmannEquivFin11_apply (invMu : R) (x : BargmannGalilei R invMu) (i : Fin 11) :
    bargmannEquivFin11 invMu x i =
      match i.val with
      | 0 => x.rot 0 | 1 => x.rot 1 | 2 => x.rot 2
      | 3 => x.boost 0 | 4 => x.boost 1 | 5 => x.boost 2
      | 6 => x.trans 0 | 7 => x.trans 1 | 8 => x.trans 2
      | 9 => x.time | _ => x.central := rfl

@[simp, grind =]
lemma bargmannEquivFin11_symm_rot (invMu : R) (v : Fin 11 → R) (i : Fin 3) :
    ((bargmannEquivFin11 invMu).symm v).rot i =
      match i.val with | 0 => v 0 | 1 => v 1 | _ => v 2 := rfl

@[simp, grind =]
lemma bargmannEquivFin11_symm_boost (invMu : R) (v : Fin 11 → R) (i : Fin 3) :
    ((bargmannEquivFin11 invMu).symm v).boost i =
      match i.val with | 0 => v 3 | 1 => v 4 | _ => v 5 := rfl

@[simp, grind =]
lemma bargmannEquivFin11_symm_trans (invMu : R) (v : Fin 11 → R) (i : Fin 3) :
    ((bargmannEquivFin11 invMu).symm v).trans i =
      match i.val with | 0 => v 6 | 1 => v 7 | _ => v 8 := rfl

@[simp, grind =]
lemma bargmannEquivFin11_symm_time (invMu : R) (v : Fin 11 → R) :
    ((bargmannEquivFin11 invMu).symm v).time = v 9 := rfl

@[simp, grind =]
lemma bargmannEquivFin11_symm_central (invMu : R) (v : Fin 11 → R) :
    ((bargmannEquivFin11 invMu).symm v).central = v 10 := rfl

/-- Canonical `11`-element `R`-module basis of `BargmannGalilei R invMu` induced by
`bargmannEquivFin11`. -/
noncomputable def bargmannBasis (invMu : R) :
    Module.Basis (Fin 11) R (BargmannGalilei R invMu) :=
  Module.Basis.ofEquivFun (bargmannEquivFin11 invMu)

@[simp]
lemma bargmannBasis_equivFun (invMu : R) :
    (bargmannBasis invMu).equivFun = bargmannEquivFin11 invMu :=
  Module.Basis.equivFun_ofEquivFun _

/-- `BargmannGalilei R invMu` is a free `R`-module via `bargmannBasis`. -/
instance BargmannGalilei.instModuleFree {invMu : R} :
    Module.Free R (BargmannGalilei R invMu) :=
  Module.Free.of_basis (bargmannBasis invMu)

/-- `BargmannGalilei R invMu` is a finite `R`-module via `bargmannBasis`. -/
instance BargmannGalilei.instModuleFinite {invMu : R} :
    Module.Finite R (BargmannGalilei R invMu) :=
  Module.Finite.of_basis (bargmannBasis invMu)

/-- Over any commutative ring satisfying the strong rank condition, the Bargmann--Galilei carrier
has rank `11`. -/
@[simp, grind =]
theorem finrank_bargmannGalilei [StrongRankCondition R] {invMu : R} :
    Module.finrank R (BargmannGalilei R invMu) = 11 := by
  rw [Module.finrank_eq_card_basis (bargmannBasis invMu), Fintype.card_fin]

/-- Canonical spatial rotation generator $M_i$ (`i : Fin 3`) in `BargmannGalilei R invMu`. -/
def genM (invMu : R) (i : Fin 3) : BargmannGalilei R invMu :=
  ⟨fun j ↦ if j = i then 1 else 0, 0, 0, 0, 0⟩

/-- Canonical Galilean boost generator $B_i$ (`i : Fin 3`) in `BargmannGalilei R invMu`. -/
def genB (invMu : R) (i : Fin 3) : BargmannGalilei R invMu :=
  ⟨0, fun j ↦ if j = i then 1 else 0, 0, 0, 0⟩

/-- Canonical spatial translation generator $P_i$ (`i : Fin 3`) in `BargmannGalilei R invMu`. -/
def genP (invMu : R) (i : Fin 3) : BargmannGalilei R invMu :=
  ⟨0, 0, fun j ↦ if j = i then 1 else 0, 0, 0⟩

/-- Canonical time-translation generator $H$ in `BargmannGalilei R invMu`. -/
def genH (invMu : R) : BargmannGalilei R invMu :=
  ⟨0, 0, 0, 1, 0⟩

/-- Canonical central generator $I$ in `BargmannGalilei R invMu`. -/
def genI (invMu : R) : BargmannGalilei R invMu :=
  ⟨0, 0, 0, 0, 1⟩

lemma genM_def (invMu : R) (i : Fin 3) :
    genM invMu i = ⟨fun j ↦ if j = i then 1 else 0, 0, 0, 0, 0⟩ := rfl

lemma genB_def (invMu : R) (i : Fin 3) :
    genB invMu i = ⟨0, fun j ↦ if j = i then 1 else 0, 0, 0, 0⟩ := rfl

lemma genP_def (invMu : R) (i : Fin 3) :
    genP invMu i = ⟨0, 0, fun j ↦ if j = i then 1 else 0, 0, 0⟩ := rfl

lemma genH_def (invMu : R) : genH invMu = ⟨0, 0, 0, 1, 0⟩ := rfl

lemma genI_def (invMu : R) : genI invMu = ⟨0, 0, 0, 0, 1⟩ := rfl

@[simp, grind =]
lemma genM_rot_apply (invMu : R) (i j : Fin 3) :
    (genM invMu i).rot j = if j = i then 1 else 0 := rfl
@[simp, grind =] lemma genM_boost (invMu : R) (i : Fin 3) : (genM invMu i).boost = 0 := rfl
@[simp, grind =] lemma genM_trans (invMu : R) (i : Fin 3) : (genM invMu i).trans = 0 := rfl
@[simp, grind =] lemma genM_time (invMu : R) (i : Fin 3) : (genM invMu i).time = 0 := rfl
@[simp, grind =] lemma genM_central (invMu : R) (i : Fin 3) : (genM invMu i).central = 0 := rfl

@[simp, grind =] lemma genB_rot (invMu : R) (i : Fin 3) : (genB invMu i).rot = 0 := rfl
@[simp, grind =]
lemma genB_boost_apply (invMu : R) (i j : Fin 3) :
    (genB invMu i).boost j = if j = i then 1 else 0 := rfl
@[simp, grind =] lemma genB_trans (invMu : R) (i : Fin 3) : (genB invMu i).trans = 0 := rfl
@[simp, grind =] lemma genB_time (invMu : R) (i : Fin 3) : (genB invMu i).time = 0 := rfl
@[simp, grind =] lemma genB_central (invMu : R) (i : Fin 3) : (genB invMu i).central = 0 := rfl

@[simp, grind =] lemma genP_rot (invMu : R) (i : Fin 3) : (genP invMu i).rot = 0 := rfl
@[simp, grind =] lemma genP_boost (invMu : R) (i : Fin 3) : (genP invMu i).boost = 0 := rfl
@[simp, grind =]
lemma genP_trans_apply (invMu : R) (i j : Fin 3) :
    (genP invMu i).trans j = if j = i then 1 else 0 := rfl
@[simp, grind =] lemma genP_time (invMu : R) (i : Fin 3) : (genP invMu i).time = 0 := rfl
@[simp, grind =] lemma genP_central (invMu : R) (i : Fin 3) : (genP invMu i).central = 0 := rfl

@[simp, grind =] lemma genH_rot (invMu : R) : (genH invMu).rot = 0 := rfl
@[simp, grind =] lemma genH_boost (invMu : R) : (genH invMu).boost = 0 := rfl
@[simp, grind =] lemma genH_trans (invMu : R) : (genH invMu).trans = 0 := rfl
@[simp, grind =] lemma genH_time (invMu : R) : (genH invMu).time = 1 := rfl
@[simp, grind =] lemma genH_central (invMu : R) : (genH invMu).central = 0 := rfl

@[simp, grind =] lemma genI_rot (invMu : R) : (genI invMu).rot = 0 := rfl
@[simp, grind =] lemma genI_boost (invMu : R) : (genI invMu).boost = 0 := rfl
@[simp, grind =] lemma genI_trans (invMu : R) : (genI invMu).trans = 0 := rfl
@[simp, grind =] lemma genI_time (invMu : R) : (genI invMu).time = 0 := rfl
@[simp, grind =] lemma genI_central (invMu : R) : (genI invMu).central = 1 := rfl

/-- Coordinate expansion of any element of `BargmannGalilei R invMu` in the `11` canonical
generators `genM`, `genB`, `genP`, `genH`, and `genI`. -/
theorem eq_sum_gens {invMu : R} (x : BargmannGalilei R invMu) :
    x =
      ∑ i : Fin 3, x.rot i • genM invMu i +
        ∑ i : Fin 3, x.boost i • genB invMu i +
        ∑ i : Fin 3, x.trans i • genP invMu i +
        x.time • genH invMu +
        x.central • genI invMu := by
  ext i <;> simp

@[simp]
lemma smul_genI_eq_zero_iff {invMu c : R} : c • genI invMu = 0 ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_smul]⟩
  simpa using congrArg BargmannGalilei.central h

/-- The central generator `genI invMu` is nonzero over any nontrivial commutative ring. -/
theorem genI_ne_zero [Nontrivial R] (invMu : R) : genI invMu ≠ 0 := by
  intro h
  exact one_ne_zero (α := R) (by simpa using congrArg BargmannGalilei.central h)

end BasisAndGenerators

/-! ### Bargmann--Galilei Lie ring and Lie algebra instances -/

section LieStructure

variable {R : Type*} [CommRing R]

/-- Explicit Bargmann--Galilei Lie bracket on `BargmannGalilei R invMu` in standard velocity-boost
conventions (`⁅B_j, H⁆ = -invMu • P_j`, `⁅B_j, P_k⁆ = -δ_{jk} I`). -/
instance BargmannGalilei.instBracket {invMu : R} : Bracket (BargmannGalilei R invMu)
    (BargmannGalilei R invMu) where
  bracket x y :=
    { rot := fun i ↦
        match i.val with
        | 0 => x.rot 1 * y.rot 2 - x.rot 2 * y.rot 1
        | 1 => x.rot 2 * y.rot 0 - x.rot 0 * y.rot 2
        | _ => x.rot 0 * y.rot 1 - x.rot 1 * y.rot 0
      boost := fun i ↦
        match i.val with
        | 0 => (x.rot 1 * y.boost 2 - x.rot 2 * y.boost 1) +
            (x.boost 1 * y.rot 2 - x.boost 2 * y.rot 1)
        | 1 => (x.rot 2 * y.boost 0 - x.rot 0 * y.boost 2) +
            (x.boost 2 * y.rot 0 - x.boost 0 * y.rot 2)
        | _ => (x.rot 0 * y.boost 1 - x.rot 1 * y.boost 0) +
            (x.boost 0 * y.rot 1 - x.boost 1 * y.rot 0)
      trans := fun i ↦
        match i.val with
        | 0 => (x.rot 1 * y.trans 2 - x.rot 2 * y.trans 1) +
            (x.trans 1 * y.rot 2 - x.trans 2 * y.rot 1) +
            invMu * (x.time * y.boost 0 - x.boost 0 * y.time)
        | 1 => (x.rot 2 * y.trans 0 - x.rot 0 * y.trans 2) +
            (x.trans 2 * y.rot 0 - x.trans 0 * y.rot 2) +
            invMu * (x.time * y.boost 1 - x.boost 1 * y.time)
        | _ => (x.rot 0 * y.trans 1 - x.rot 1 * y.trans 0) +
            (x.trans 0 * y.rot 1 - x.trans 1 * y.rot 0) +
            invMu * (x.time * y.boost 2 - x.boost 2 * y.time)
      time := 0
      central :=
        (x.trans 0 * y.boost 0 - x.boost 0 * y.trans 0) +
          (x.trans 1 * y.boost 1 - x.boost 1 * y.trans 1) +
          (x.trans 2 * y.boost 2 - x.boost 2 * y.trans 2) }

/-- Verified `LieRing` structure on `BargmannGalilei R invMu`, including the `11`-dimensional
Jacobi identity (`leibniz_lie`). -/
instance BargmannGalilei.instLieRing {invMu : R} : LieRing (BargmannGalilei R invMu) where
  add_lie x y z := by
    ext i <;> try fin_cases i
    all_goals
      simp only [Bracket.bracket, BargmannGalilei.add_rot, BargmannGalilei.add_boost,
        BargmannGalilei.add_trans, BargmannGalilei.add_time, BargmannGalilei.add_central,
        Pi.add_apply, Fin.isValue]; ring
  lie_add x y z := by
    ext i <;> try fin_cases i
    all_goals
      simp only [Bracket.bracket, BargmannGalilei.add_rot, BargmannGalilei.add_boost,
        BargmannGalilei.add_trans, BargmannGalilei.add_time, BargmannGalilei.add_central,
        Pi.add_apply, Fin.isValue]; ring
  lie_self x := by
    ext i <;> (try rfl) <;> try fin_cases i
    all_goals
      simp only [Bracket.bracket, BargmannGalilei.zero_rot, BargmannGalilei.zero_boost,
        BargmannGalilei.zero_trans, BargmannGalilei.zero_central, Pi.zero_apply, Fin.isValue]
      ring
  leibniz_lie x y z := by
    ext i <;> try fin_cases i
    all_goals
      simp only [Bracket.bracket, BargmannGalilei.add_rot, BargmannGalilei.add_boost,
        BargmannGalilei.add_trans, BargmannGalilei.add_time, BargmannGalilei.add_central,
        Pi.add_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]; ring

/-- Verified `R`-`LieAlgebra` structure on `BargmannGalilei R invMu`. -/
instance BargmannGalilei.instLieAlgebra {invMu : R} :
    LieAlgebra R (BargmannGalilei R invMu) where
  lie_smul c x y := by
    ext i <;> try fin_cases i
    all_goals
      simp only [Bracket.bracket, BargmannGalilei.smul_rot, BargmannGalilei.smul_boost,
        BargmannGalilei.smul_trans, BargmannGalilei.smul_time, BargmannGalilei.smul_central,
        Pi.smul_apply, smul_eq_mul, Fin.isValue]; ring

@[simp, grind =]
lemma BargmannGalilei.lie_rot_apply {invMu : R} (x y : BargmannGalilei R invMu) (i : Fin 3) :
    ⁅x, y⁆.rot i = ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * x.rot j * y.rot k := by
  fin_cases i <;> simp [Bracket.bracket, Fin.sum_univ_three, leviCivita3] <;> ring

@[simp, grind =]
lemma BargmannGalilei.lie_boost_apply {invMu : R} (x y : BargmannGalilei R invMu) (i : Fin 3) :
    ⁅x, y⁆.boost i =
      ∑ j : Fin 3, ∑ k : Fin 3,
        leviCivita3 i j k * (x.rot j * y.boost k + x.boost j * y.rot k) := by
  fin_cases i <;> simp [Bracket.bracket, Fin.sum_univ_three, leviCivita3] <;> ring

@[simp, grind =]
lemma BargmannGalilei.lie_trans_apply {invMu : R} (x y : BargmannGalilei R invMu) (i : Fin 3) :
    ⁅x, y⁆.trans i =
      ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita3 i j k * (x.rot j * y.trans k + x.trans j * y.rot k) +
        invMu * (x.time * y.boost i - x.boost i * y.time) := by
  fin_cases i <;> simp [Bracket.bracket, Fin.sum_univ_three, leviCivita3] <;> ring

@[simp, grind =]
lemma BargmannGalilei.lie_time {invMu : R} (x y : BargmannGalilei R invMu) :
    ⁅x, y⁆.time = 0 :=
  rfl

@[simp, grind =]
lemma BargmannGalilei.lie_central {invMu : R} (x y : BargmannGalilei R invMu) :
    ⁅x, y⁆.central = ∑ j : Fin 3, (x.trans j * y.boost j - x.boost j * y.trans j) := by
  simp [Bracket.bracket, Fin.sum_univ_three]
  ring

/-- Rotation--rotation bracket $\mathfrak{so}(3)$ relation:
`⁅genM invMu j, genM invMu k⁆ = ∑ i, (leviCivita3 i j k : R) • genM invMu i`. -/
@[simp, grind =]
theorem lie_genM_genM (invMu : R) (j k : Fin 3) :
    ⁅genM invMu j, genM invMu k⁆ = ∑ i : Fin 3, (leviCivita3 i j k : R) • genM invMu i := by
  ext i <;> simp

/-- Rotation--boost vector transformation bracket:
`⁅genM invMu j, genB invMu k⁆ = ∑ i, (leviCivita3 i j k : R) • genB invMu i`. -/
@[simp, grind =]
theorem lie_genM_genB (invMu : R) (j k : Fin 3) :
    ⁅genM invMu j, genB invMu k⁆ = ∑ i : Fin 3, (leviCivita3 i j k : R) • genB invMu i := by
  ext i <;> simp

/-- Boost--rotation bracket:
`⁅genB invMu j, genM invMu k⁆ = ∑ i, (leviCivita3 i j k : R) • genB invMu i`. -/
@[simp, grind =]
theorem lie_genB_genM (invMu : R) (j k : Fin 3) :
    ⁅genB invMu j, genM invMu k⁆ = ∑ i : Fin 3, (leviCivita3 i j k : R) • genB invMu i := by
  ext i <;> simp

/-- Rotation--momentum vector transformation bracket:
`⁅genM invMu j, genP invMu k⁆ = ∑ i, (leviCivita3 i j k : R) • genP invMu i`. -/
@[simp, grind =]
theorem lie_genM_genP (invMu : R) (j k : Fin 3) :
    ⁅genM invMu j, genP invMu k⁆ = ∑ i : Fin 3, (leviCivita3 i j k : R) • genP invMu i := by
  ext i <;> simp

/-- Momentum--rotation bracket:
`⁅genP invMu j, genM invMu k⁆ = ∑ i, (leviCivita3 i j k : R) • genP invMu i`. -/
@[simp, grind =]
theorem lie_genP_genM (invMu : R) (j k : Fin 3) :
    ⁅genP invMu j, genM invMu k⁆ = ∑ i : Fin 3, (leviCivita3 i j k : R) • genP invMu i := by
  ext i <;> simp

/-- Boost--Hamiltonian bracket `⁅genB invMu j, genH invMu⁆ = -invMu • genP invMu j`. -/
@[simp, grind =]
theorem lie_genB_genH (invMu : R) (j : Fin 3) :
    ⁅genB invMu j, genH invMu⁆ = -invMu • genP invMu j := by
  ext i <;> simp [eq_comm]

/-- Hamiltonian--boost bracket `⁅genH invMu, genB invMu j⁆ = invMu • genP invMu j`. -/
@[simp, grind =]
theorem lie_genH_genB (invMu : R) (j : Fin 3) :
    ⁅genH invMu, genB invMu j⁆ = invMu • genP invMu j := by
  ext i <;> simp [eq_comm]

/-- Boost--momentum central-extension bracket
`⁅genB invMu j, genP invMu k⁆ = if j = k then -genI invMu else 0`. -/
@[simp, grind =]
theorem lie_genB_genP (invMu : R) (j k : Fin 3) :
    ⁅genB invMu j, genP invMu k⁆ = if j = k then -genI invMu else 0 := by
  rcases eq_or_ne j k with rfl | hjk
  · ext i <;> simp
  · ext i <;> simp [hjk, Ne.symm hjk]

/-- Momentum--boost central-extension bracket
`⁅genP invMu k, genB invMu j⁆ = if k = j then genI invMu else 0`. -/
@[simp, grind =]
theorem lie_genP_genB (invMu : R) (k j : Fin 3) :
    ⁅genP invMu k, genB invMu j⁆ = if k = j then genI invMu else 0 := by
  rcases eq_or_ne k j with rfl | hkj
  · ext i <;> simp
  · ext i <;> simp [hkj, Ne.symm hkj]

/-- Rotations commute with the Hamiltonian: `⁅genM invMu j, genH invMu⁆ = 0`. -/
@[simp, grind =]
theorem lie_genM_genH (invMu : R) (j : Fin 3) : ⁅genM invMu j, genH invMu⁆ = 0 := by
  ext i <;> simp

/-- The Hamiltonian commutes with rotations: `⁅genH invMu, genM invMu j⁆ = 0`. -/
@[simp, grind =]
theorem lie_genH_genM (invMu : R) (j : Fin 3) : ⁅genH invMu, genM invMu j⁆ = 0 := by
  ext i <;> simp

/-- Spatial momenta commute with the Hamiltonian: `⁅genP invMu j, genH invMu⁆ = 0`. -/
@[simp, grind =]
theorem lie_genP_genH (invMu : R) (j : Fin 3) : ⁅genP invMu j, genH invMu⁆ = 0 := by
  ext i <;> simp

/-- The Hamiltonian commutes with spatial momenta: `⁅genH invMu, genP invMu j⁆ = 0`. -/
@[simp, grind =]
theorem lie_genH_genP (invMu : R) (j : Fin 3) : ⁅genH invMu, genP invMu j⁆ = 0 := by
  ext i <;> simp

/-- Spatial momenta mutually commute: `⁅genP invMu j, genP invMu k⁆ = 0`. -/
@[simp, grind =]
theorem lie_genP_genP (invMu : R) (j k : Fin 3) : ⁅genP invMu j, genP invMu k⁆ = 0 := by
  ext i <;> simp

/-- Galilean boosts mutually commute: `⁅genB invMu j, genB invMu k⁆ = 0`. -/
@[simp, grind =]
theorem lie_genB_genB (invMu : R) (j k : Fin 3) : ⁅genB invMu j, genB invMu k⁆ = 0 := by
  ext i <;> simp

/-- Left centrality of `genI`: `⁅genI invMu, x⁆ = 0` for all `x`. -/
@[simp, grind =]
theorem genI_lie (invMu : R) (x : BargmannGalilei R invMu) : ⁅genI invMu, x⁆ = 0 := by
  ext i <;> simp

/-- Right centrality of `genI`: `⁅x, genI invMu⁆ = 0` for all `x`. -/
@[simp, grind =]
theorem lie_genI (invMu : R) (x : BargmannGalilei R invMu) : ⁅x, genI invMu⁆ = 0 := by
  ext i <;> simp

/-- The central generator `genI invMu` lies in `LieAlgebra.center R (BargmannGalilei R invMu)`. -/
theorem mem_center_genI (invMu : R) :
    genI invMu ∈ LieAlgebra.center R (BargmannGalilei R invMu) := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro x
  exact lie_genI invMu x

/-- Non-abelian witness for the Bargmann--Galilei Lie algebra over any nontrivial commutative ring:
every diagonal boost--momentum bracket `⁅genB invMu j, genP invMu j⁆ = -genI invMu` is nonzero. -/
theorem lie_genB_genP_self_ne_zero [Nontrivial R] (invMu : R) (j : Fin 3) :
    ⁅genB invMu j, genP invMu j⁆ ≠ 0 := by
  simp [genI_ne_zero invMu]

end LieStructure

/-! ### Universal enveloping algebra of the real Bargmann--Galilei Lie algebra -/

section EnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Universal enveloping algebra $U(\widetilde{\mathfrak{g}}_3)$ of the real Bargmann--Galilei Lie
algebra with central-charge parameter `μ₀ : ℝ` (`invMu = 1 / μ₀`). -/
abbrev BargmannEnveloping (μ₀ : ℝ) : Type :=
  UniversalEnvelopingAlgebra ℝ (BargmannGalilei ℝ (1 / μ₀))

/-- Canonical rotation operator $\hat{M}_i$ in `BargmannEnveloping μ₀`. -/
noncomputable def opM (μ₀ : ℝ) (i : Fin 3) : BargmannEnveloping μ₀ :=
  UniversalEnvelopingAlgebra.ι ℝ (genM (1 / μ₀) i)

/-- Canonical Galilean boost operator $\hat{B}_i$ in `BargmannEnveloping μ₀`. -/
noncomputable def opB (μ₀ : ℝ) (i : Fin 3) : BargmannEnveloping μ₀ :=
  UniversalEnvelopingAlgebra.ι ℝ (genB (1 / μ₀) i)

/-- Canonical spatial momentum operator $\hat{P}_i$ in `BargmannEnveloping μ₀`. -/
noncomputable def opP (μ₀ : ℝ) (i : Fin 3) : BargmannEnveloping μ₀ :=
  UniversalEnvelopingAlgebra.ι ℝ (genP (1 / μ₀) i)

/-- Canonical Hamiltonian (time-translation) operator $\hat{H}$ in `BargmannEnveloping μ₀`. -/
noncomputable def opH (μ₀ : ℝ) : BargmannEnveloping μ₀ :=
  UniversalEnvelopingAlgebra.ι ℝ (genH (1 / μ₀))

/-- Canonical central-extension operator $\hat{I}$ in `BargmannEnveloping μ₀`. -/
noncomputable def opI (μ₀ : ℝ) : BargmannEnveloping μ₀ :=
  UniversalEnvelopingAlgebra.ι ℝ (genI (1 / μ₀))

lemma opM_def (μ₀ : ℝ) (i : Fin 3) :
    opM μ₀ i = UniversalEnvelopingAlgebra.ι ℝ (genM (1 / μ₀) i) := rfl
lemma opB_def (μ₀ : ℝ) (i : Fin 3) :
    opB μ₀ i = UniversalEnvelopingAlgebra.ι ℝ (genB (1 / μ₀) i) := rfl
lemma opP_def (μ₀ : ℝ) (i : Fin 3) :
    opP μ₀ i = UniversalEnvelopingAlgebra.ι ℝ (genP (1 / μ₀) i) := rfl
lemma opH_def (μ₀ : ℝ) : opH μ₀ = UniversalEnvelopingAlgebra.ι ℝ (genH (1 / μ₀)) := rfl
lemma opI_def (μ₀ : ℝ) : opI μ₀ = UniversalEnvelopingAlgebra.ι ℝ (genI (1 / μ₀)) := rfl

/-- Expansion of `UniversalEnvelopingAlgebra.ι ℝ x` in terms of `opM`, `opB`, `opP`, `opH`, and
`opI`. -/
theorem map_ι_eq_sum_ops (μ₀ : ℝ) (x : BargmannGalilei ℝ (1 / μ₀)) :
    UniversalEnvelopingAlgebra.ι ℝ x =
      ∑ i : Fin 3, x.rot i • opM μ₀ i +
        ∑ i : Fin 3, x.boost i • opB μ₀ i +
        ∑ i : Fin 3, x.trans i • opP μ₀ i +
        x.time • opH μ₀ +
        x.central • opI μ₀ := by
  nth_rw 1 [eq_sum_gens x]
  simp only [map_add, map_sum, map_smul, ← opM_def, ← opB_def, ← opP_def, ← opH_def, ← opI_def]

@[simp] lemma lift_opM {μ₀ : ℝ} {A : Type*} [Ring A] [Algebra ℝ A]
    (f : BargmannGalilei ℝ (1 / μ₀) →ₗ⁅ℝ⁆ A) (i : Fin 3) :
    UniversalEnvelopingAlgebra.lift ℝ f (opM μ₀ i) = f (genM (1 / μ₀) i) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℝ f _

@[simp] lemma lift_opB {μ₀ : ℝ} {A : Type*} [Ring A] [Algebra ℝ A]
    (f : BargmannGalilei ℝ (1 / μ₀) →ₗ⁅ℝ⁆ A) (i : Fin 3) :
    UniversalEnvelopingAlgebra.lift ℝ f (opB μ₀ i) = f (genB (1 / μ₀) i) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℝ f _

@[simp] lemma lift_opP {μ₀ : ℝ} {A : Type*} [Ring A] [Algebra ℝ A]
    (f : BargmannGalilei ℝ (1 / μ₀) →ₗ⁅ℝ⁆ A) (i : Fin 3) :
    UniversalEnvelopingAlgebra.lift ℝ f (opP μ₀ i) = f (genP (1 / μ₀) i) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℝ f _

@[simp] lemma lift_opH {μ₀ : ℝ} {A : Type*} [Ring A] [Algebra ℝ A]
    (f : BargmannGalilei ℝ (1 / μ₀) →ₗ⁅ℝ⁆ A) :
    UniversalEnvelopingAlgebra.lift ℝ f (opH μ₀) = f (genH (1 / μ₀)) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℝ f _

@[simp] lemma lift_opI {μ₀ : ℝ} {A : Type*} [Ring A] [Algebra ℝ A]
    (f : BargmannGalilei ℝ (1 / μ₀) →ₗ⁅ℝ⁆ A) :
    UniversalEnvelopingAlgebra.lift ℝ f (opI μ₀) = f (genI (1 / μ₀)) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℝ f _

private lemma ι_mul_sub_mul (μ₀ : ℝ) (x y : BargmannGalilei ℝ (1 / μ₀)) :
    UniversalEnvelopingAlgebra.ι ℝ x * UniversalEnvelopingAlgebra.ι ℝ y -
        UniversalEnvelopingAlgebra.ι ℝ y * UniversalEnvelopingAlgebra.ι ℝ x =
      UniversalEnvelopingAlgebra.ι ℝ ⁅x, y⁆ := by
  rw [← LieRing.of_associative_ring_bracket, LieHom.map_lie]

private lemma ι_mul_comm_of_lie_eq_zero {μ₀ : ℝ} {x y : BargmannGalilei ℝ (1 / μ₀)}
    (h : ⁅x, y⁆ = 0) :
    UniversalEnvelopingAlgebra.ι ℝ x * UniversalEnvelopingAlgebra.ι ℝ y =
      UniversalEnvelopingAlgebra.ι ℝ y * UniversalEnvelopingAlgebra.ι ℝ x :=
  sub_eq_zero.mp <| by rw [ι_mul_sub_mul, h, map_zero]

/-- Associative rotation--rotation commutator $[\hat{M}_j, \hat{M}_k] = \sum_i \varepsilon_{ijk}
\hat{M}_i$ in `BargmannEnveloping μ₀`. -/
theorem opM_mul_opM_sub (μ₀ : ℝ) (j k : Fin 3) :
    opM μ₀ j * opM μ₀ k - opM μ₀ k * opM μ₀ j =
      ∑ i : Fin 3, (leviCivita3 i j k : ℝ) • opM μ₀ i := by
  rw [opM_def, opM_def, ι_mul_sub_mul, lie_genM_genM, map_sum]
  simp only [map_smul, opM_def]

/-- Associative rotation--boost commutator $[\hat{M}_j, \hat{B}_k] = \sum_i \varepsilon_{ijk}
\hat{B}_i$ in `BargmannEnveloping μ₀`. -/
theorem opM_mul_opB_sub (μ₀ : ℝ) (j k : Fin 3) :
    opM μ₀ j * opB μ₀ k - opB μ₀ k * opM μ₀ j =
      ∑ i : Fin 3, (leviCivita3 i j k : ℝ) • opB μ₀ i := by
  rw [opM_def, opB_def, ι_mul_sub_mul, lie_genM_genB, map_sum]
  simp only [map_smul, opB_def]

/-- Associative rotation--momentum commutator $[\hat{M}_j, \hat{P}_k] = \sum_i \varepsilon_{ijk}
\hat{P}_i$ in `BargmannEnveloping μ₀`. -/
theorem opM_mul_opP_sub (μ₀ : ℝ) (j k : Fin 3) :
    opM μ₀ j * opP μ₀ k - opP μ₀ k * opM μ₀ j =
      ∑ i : Fin 3, (leviCivita3 i j k : ℝ) • opP μ₀ i := by
  rw [opM_def, opP_def, ι_mul_sub_mul, lie_genM_genP, map_sum]
  simp only [map_smul, opP_def]

/-- Associative momentum--rotation commutator $[\hat{P}_j, \hat{M}_k] = \sum_i \varepsilon_{ijk}
\hat{P}_i$ in `BargmannEnveloping μ₀`. -/
theorem opP_mul_opM_sub (μ₀ : ℝ) (j k : Fin 3) :
    opP μ₀ j * opM μ₀ k - opM μ₀ k * opP μ₀ j =
      ∑ i : Fin 3, (leviCivita3 i j k : ℝ) • opP μ₀ i := by
  rw [opP_def, opM_def, ι_mul_sub_mul, lie_genP_genM, map_sum]
  simp only [map_smul, opP_def]

/-- Associative boost--rotation commutator $[\hat{B}_j, \hat{M}_k] = \sum_i \varepsilon_{ijk}
\hat{B}_i$ in `BargmannEnveloping μ₀`. -/
theorem opB_mul_opM_sub (μ₀ : ℝ) (j k : Fin 3) :
    opB μ₀ j * opM μ₀ k - opM μ₀ k * opB μ₀ j =
      ∑ i : Fin 3, (leviCivita3 i j k : ℝ) • opB μ₀ i := by
  rw [opB_def, opM_def, ι_mul_sub_mul, lie_genB_genM, map_sum]
  simp only [map_smul, opB_def]

/-- Associative boost--Hamiltonian commutator $[\hat{B}_j, \hat{H}] = -(1 / \mu_0) \hat{P}_j$ in
`BargmannEnveloping μ₀`. -/
theorem opB_mul_opH_sub (μ₀ : ℝ) (j : Fin 3) :
    opB μ₀ j * opH μ₀ - opH μ₀ * opB μ₀ j = -(1 / μ₀) • opP μ₀ j := by
  rw [opB_def, opH_def, ι_mul_sub_mul, lie_genB_genH, neg_smul, map_neg, map_smul, ← opP_def,
    neg_smul]

/-- Associative Hamiltonian--boost commutator $[\hat{H}, \hat{B}_j] = (1 / \mu_0) \hat{P}_j$ in
`BargmannEnveloping μ₀`. -/
theorem opH_mul_opB_sub (μ₀ : ℝ) (j : Fin 3) :
    opH μ₀ * opB μ₀ j - opB μ₀ j * opH μ₀ = (1 / μ₀) • opP μ₀ j := by
  rw [opH_def, opB_def, ι_mul_sub_mul, lie_genH_genB, map_smul, ← opP_def]

/-- Associative boost--momentum commutator $[\hat{B}_j, \hat{P}_k] = -\delta_{jk} \hat{I}$ in
`BargmannEnveloping μ₀`. -/
theorem opB_mul_opP_sub (μ₀ : ℝ) (j k : Fin 3) :
    opB μ₀ j * opP μ₀ k - opP μ₀ k * opB μ₀ j = if j = k then -opI μ₀ else 0 := by
  rw [opB_def, opP_def, ι_mul_sub_mul, lie_genB_genP]
  split_ifs <;> simp [opI_def]

/-- Associative momentum--boost commutator $[\hat{P}_k, \hat{B}_j] = \delta_{kj} \hat{I}$ in
`BargmannEnveloping μ₀`. -/
theorem opP_mul_opB_sub (μ₀ : ℝ) (k j : Fin 3) :
    opP μ₀ k * opB μ₀ j - opB μ₀ j * opP μ₀ k = if k = j then opI μ₀ else 0 := by
  rw [opP_def, opB_def, ι_mul_sub_mul, lie_genP_genB]
  split_ifs <;> simp [opI_def]

/-- Spatial momentum operators commute: $\hat{P}_j \hat{P}_k = \hat{P}_k \hat{P}_j$. -/
theorem opP_mul_opP (μ₀ : ℝ) (j k : Fin 3) :
    opP μ₀ j * opP μ₀ k = opP μ₀ k * opP μ₀ j :=
  ι_mul_comm_of_lie_eq_zero (lie_genP_genP _ j k)

/-- Galilean boost operators commute: $\hat{B}_j \hat{B}_k = \hat{B}_k \hat{B}_j$. -/
theorem opB_mul_opB (μ₀ : ℝ) (j k : Fin 3) :
    opB μ₀ j * opB μ₀ k = opB μ₀ k * opB μ₀ j :=
  ι_mul_comm_of_lie_eq_zero (lie_genB_genB _ j k)

/-- Spatial momentum operators commute with the Hamiltonian: $\hat{P}_j \hat{H} = \hat{H}
\hat{P}_j$. -/
theorem opP_mul_opH (μ₀ : ℝ) (j : Fin 3) :
    opP μ₀ j * opH μ₀ = opH μ₀ * opP μ₀ j :=
  ι_mul_comm_of_lie_eq_zero (lie_genP_genH _ j)

/-- The Hamiltonian commutes with spatial momentum operators: $\hat{H} \hat{P}_j = \hat{P}_j
\hat{H}$. -/
theorem opH_mul_opP (μ₀ : ℝ) (j : Fin 3) :
    opH μ₀ * opP μ₀ j = opP μ₀ j * opH μ₀ :=
  (opP_mul_opH μ₀ j).symm

/-- Rotation operators commute with the Hamiltonian: $\hat{M}_j \hat{H} = \hat{H} \hat{M}_j$. -/
theorem opM_mul_opH (μ₀ : ℝ) (j : Fin 3) :
    opM μ₀ j * opH μ₀ = opH μ₀ * opM μ₀ j :=
  ι_mul_comm_of_lie_eq_zero (lie_genM_genH _ j)

/-- The Hamiltonian commutes with rotation operators: $\hat{H} \hat{M}_j = \hat{M}_j \hat{H}$. -/
theorem opH_mul_opM (μ₀ : ℝ) (j : Fin 3) :
    opH μ₀ * opM μ₀ j = opM μ₀ j * opH μ₀ :=
  (opM_mul_opH μ₀ j).symm

/-- The central generator `opI μ₀` belongs to `Subalgebra.center ℝ (BargmannEnveloping μ₀)`. -/
@[simp]
theorem mem_center_opI (μ₀ : ℝ) :
    opI μ₀ ∈ Subalgebra.center ℝ (BargmannEnveloping μ₀) := by
  rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]
  intro x
  rw [opI_def, ← LieHom.map_lie (UniversalEnvelopingAlgebra.ι ℝ), genI_lie, map_zero]

/-- The central generator `opI μ₀` commutes with every element of `BargmannEnveloping μ₀`. -/
theorem opI_mul_comm {μ₀ : ℝ} (u : BargmannEnveloping μ₀) :
    opI μ₀ * u = u * opI μ₀ :=
  (Subalgebra.mem_center_iff.mp (mem_center_opI μ₀) u).symm

/-- An element `u : BargmannEnveloping μ₀` belongs to the center
`Subalgebra.center ℝ (BargmannEnveloping μ₀)` if and only if `u` commutes with `opM μ₀ i`,
`opB μ₀ i`, `opP μ₀ i`, and `opH μ₀` for every `i : Fin 3`. -/
theorem mem_center_bargmannEnveloping_iff {μ₀ : ℝ} {u : BargmannEnveloping μ₀} :
    u ∈ Subalgebra.center ℝ (BargmannEnveloping μ₀) ↔
      (∀ i : Fin 3, u * opM μ₀ i = opM μ₀ i * u) ∧
        (∀ i : Fin 3, u * opB μ₀ i = opB μ₀ i * u) ∧
        (∀ i : Fin 3, u * opP μ₀ i = opP μ₀ i * u) ∧
        u * opH μ₀ = opH μ₀ * u := by
  refine ⟨fun hu ↦ ?_, fun ⟨hM, hB, hP, hH⟩ ↦ ?_⟩
  · have hc := Subalgebra.mem_center_iff.mp hu
    exact ⟨fun i ↦ (hc _).symm, fun i ↦ (hc _).symm, fun i ↦ (hc _).symm, (hc _).symm⟩
  · rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]
    intro x
    rw [LieRing.of_associative_ring_bracket, sub_eq_zero, map_ι_eq_sum_ops]
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, hM, hB, hP, hH, (opI_mul_comm u).symm]

end EnvelopingAlgebra

end Papers.arxiv_2309_01085
