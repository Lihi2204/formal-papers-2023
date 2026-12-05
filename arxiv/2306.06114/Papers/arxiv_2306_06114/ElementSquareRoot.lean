module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatolij Dvurečenskij, Omid Zahiri,
   "Representation and Embedding of Pseudo MV-algebras with Square Roots II. Closures",
   arXiv:2306.06114, https://arxiv.org/abs/2306.06114. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.RepresentableLatticeGroup
public import PaperLib.Algebra.PseudoMVAlgebra.Basic
public import PaperLib.Algebra.PseudoMVAlgebra.Divisibility
public import PaperLib.Algebra.PseudoMVAlgebra.Hom
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Defs

import PaperLib.Algebra.MVAlgebra.Completeness
import PaperLib.Algebra.PseudoMVAlgebra.Interval
import PaperLib.Algebra.PseudoMVAlgebra.Representation.Equivalence
import PaperLib.Algebra.PseudoMVAlgebra.Representation.Reflection
import PaperLib.Algebra.PseudoMVAlgebra.Representation.UniversalGroup
import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Basic
import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Decomposition
import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.UnitInterval

/-!
# Individual Element Square Roots on Pseudo MV-Algebras

This module formalizes individual element square roots on Georgescu–Iorgulescu pseudo MV-algebras
(`IsElementSquareRoot`, `HasElementSquareRoot`, `elementSquareRoot`), characterizations of the
square root of `0` and its interaction with the Boolean skeleton, preservation under surjective
homomorphisms onto linearly ordered pseudo MV-algebras, and halving and algebraic closure
properties in symmetric representable unit-interval algebras $\Gamma(G, u)$ containing $u/2$.
The weak square root property and greatest subalgebra theorem live in
`Papers.arxiv_2306_06114.GreatestWeakSquareRoot`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.06114`), Section 7
(`main.tex:1079-1238` and `1286-1305`):
- Definition `\label{9.1}` & `\eqref{eq9.1}` (`main.tex:1083-1094`): `IsElementSquareRoot`,
  `HasElementSquareRoot`, `elementSquareRoot`, `IsElementSquareRoot.unique`,
  `isElementSquareRoot_one`, `IsElementSquareRoot.mono`,
  `isWeakSquareRoot_iff_forall_isElementSquareRoot`,
  `hasWeakSquareRoot_iff_forall_hasElementSquareRoot`.
- Proposition `\label{9.2.0}` (`main.tex:1118-1143`):
  `IsElementSquareRoot.zero_le_pNegL_inf_pNegR`,
  `IsElementSquareRoot.isGreatest_inf_pNegL_of_zero`,
  `isElementSquareRoot_zero_iff_isGreatest_two_nsmul_le`,
  `hasElementSquareRoot_zero_iff_exists_isGreatest_two_nsmul_le`, `halfUnit`,
  `isElementSquareRoot_zero_of_two_nsmul_eq_unit`, `IsElementSquareRoot.le_add_zero_inf`.
- Lemma `\label{9.3}` (`main.tex:1145-1164`):
  `isElementSquareRoot_map_and_two_nsmul_of_surjective_unitInterval`,
  `isElementSquareRoot_map_of_surjective_of_total`,
  `isElementSquareRoot_map_of_surjective_of_isPseudoMVChain`.
- Proposition `\label{9.2.1}` (`main.tex:1166-1238`):
  `isElementSquareRoot_zero_and_mem_center`, `isElementSquareRoot_iff_two_nsmul_eq_add_unit`,
  `hasElementSquareRoot_iff_exists_half_add_unit`, `exists_half_of_isElementSquareRoot`,
  `isElementSquareRoot_coord_of_subdirect`, `isElementSquareRoot_iff_coord_of_subdirect`,
  `hasElementSquareRoot_iff_coord_mem_range_of_subdirect`, `isElementSquareRoot_pi_iff`,
  `hasElementSquareRoot_pi_iff`, `isElementSquareRoot_pNegL`, `isElementSquareRoot_pNegR`,
  `isElementSquareRoot_sup`, `isElementSquareRoot_inf`, `isElementSquareRoot_add_of_comm`,
  `isElementSquareRoot_pMul_of_val_comm`, `isElementSquareRoot_pMul_self`,
  `hasElementSquareRoot_add_self`.
- Proposition `\label{9.5}` (`main.tex:1286-1305`): `IsElementSquareRoot.le_add_zero_inf`,
  `isElementSquareRoot_of_isBooleanElement`,
  `hasElementSquareRoot_zero_iff_forall_isBooleanElement`,
  `isElementSquareRoot_self_of_isBooleanElement_of_zero`,
  `isBooleanElement_of_hasElementSquareRoot_of_zero`.

## Formalization Notes

Proposition `\label{9.2.1}`(ii) is sharpened here: for a subdirect embedding
$\varphi : M \to \prod_i \Gamma(G_i, u_i)$, coordinatewise existence of $\sqrt{x_i}$ is necessary
for $\sqrt{x}$ to exist in $M$ and sufficient iff the coordinatewise square-root tuple lies in the
image of $\varphi$ (`hasElementSquareRoot_iff_coord_mem_range_of_subdirect`); full direct products
satisfy the unconditional equivalence (`hasElementSquareRoot_pi_iff`). See
`README.md#formalization-notes`.
-/

@[expose] public section

open PseudoMVAlgebra UnitIntervalPseudoMV

namespace Papers.arxiv_2306_06114

section ElementSquareRootDefs

variable {M : Type*} [PseudoMVAlgebra M]

/-- An element `a : M` is a *square root* of `x : M` if `pMul a a = x` and every `y : M`
satisfying `pMul y y ≤ x` satisfies `y ≤ a`. -/
def IsElementSquareRoot (x a : M) : Prop :=
  pMul a a = x ∧ ∀ y : M, pMul y y ≤ x → y ≤ a

/-- Definitional `@[simp, grind =]` characterization of `IsElementSquareRoot`. -/
@[simp, grind =]
theorem isElementSquareRoot_iff (x a : M) :
    IsElementSquareRoot x a ↔ pMul a a = x ∧ ∀ y : M, pMul y y ≤ x → y ≤ a :=
  Iff.rfl

/-- Multiplicative square law for an element square root: `pMul a a = x`. -/
lemma IsElementSquareRoot.pMul_self {x a : M} (h : IsElementSquareRoot x a) : pMul a a = x := h.1

/-- Universal upper-bound property for an element square root: `pMul y y ≤ x → y ≤ a`. -/
lemma IsElementSquareRoot.le_of_pMul_self_le {x a y : M} (h : IsElementSquareRoot x a)
    (hy : pMul y y ≤ x) : y ≤ a := h.2 y hy

/-- Order characterization of an element square root: `y ≤ a ↔ pMul y y ≤ x`. -/
theorem IsElementSquareRoot.le_iff {x a : M} (h : IsElementSquareRoot x a) (y : M) :
    y ≤ a ↔ pMul y y ≤ x :=
  ⟨fun hy ↦ (pMul_mono hy hy).trans_eq h.1, h.2 y⟩

/-- Every element is bounded above by its square root: `x ≤ a`. -/
theorem IsElementSquareRoot.self_le {x a : M} (h : IsElementSquareRoot x a) : x ≤ a :=
  h.2 x (pMul_le_left x x)

/-- Uniqueness of an element square root: if `a` and `b` are square roots of `x`, then `a = b`. -/
theorem IsElementSquareRoot.unique {x a b : M} (ha : IsElementSquareRoot x a)
    (hb : IsElementSquareRoot x b) : a = b :=
  le_antisymm (hb.2 a ha.1.le) (ha.2 b hb.1.le)

/-- An element `x : M` *has a square root* if there exists `a : M` with
`IsElementSquareRoot x a`. -/
def HasElementSquareRoot (x : M) : Prop :=
  ∃ a : M, IsElementSquareRoot x a

/-- Definitional `@[simp, grind =]` characterization of `HasElementSquareRoot`. -/
@[simp, grind =]
theorem hasElementSquareRoot_iff (x : M) :
    HasElementSquareRoot x ↔ ∃ a : M, IsElementSquareRoot x a :=
  Iff.rfl

/-- The unique square root of `x : M` extracted from `hx : HasElementSquareRoot x`. -/
noncomputable def elementSquareRoot {x : M} (hx : HasElementSquareRoot x) : M :=
  hx.choose

/-- Definitional unfolding of `elementSquareRoot`. -/
lemma elementSquareRoot_def {x : M} (hx : HasElementSquareRoot x) :
    elementSquareRoot hx = hx.choose := rfl

/-- Specification of `elementSquareRoot hx`: it is an element square root of `x`. -/
theorem elementSquareRoot_spec {x : M} (hx : HasElementSquareRoot x) :
    IsElementSquareRoot x (elementSquareRoot hx) := hx.choose_spec

/-- Any element square root `a` of `x` coincides with `elementSquareRoot hx`. -/
theorem eq_of_isElementSquareRoot {x a : M} (hx : HasElementSquareRoot x)
    (ha : IsElementSquareRoot x a) : elementSquareRoot hx = a :=
  (elementSquareRoot_spec hx).unique ha

/-- The top element `1 : M` is its own square root in every pseudo MV-algebra. -/
theorem isElementSquareRoot_one : IsElementSquareRoot (1 : M) 1 :=
  ⟨pMul_one 1, fun y _ ↦ le_one y⟩

/-- The top element `1 : M` always has a square root. -/
theorem hasElementSquareRoot_one : HasElementSquareRoot (1 : M) :=
  ⟨1, isElementSquareRoot_one⟩

/-- Monotonicity of element square roots: if `x ≤ y`, then their square roots satisfy `a ≤ b`. -/
theorem IsElementSquareRoot.mono {x y a b : M} (hx : IsElementSquareRoot x a)
    (hy : IsElementSquareRoot y b) (hxy : x ≤ y) : a ≤ b :=
  hy.2 a (hx.1.le.trans hxy)

/-- A map `r : M → M` is a weak square root iff `r x` is an element square root of `x` for all
`x : M`. -/
theorem isWeakSquareRoot_iff_forall_isElementSquareRoot (r : M → M) :
    IsWeakSquareRoot r ↔ ∀ x : M, IsElementSquareRoot x (r x) := by
  rw [isWeakSquareRoot_iff]
  exact ⟨fun ⟨h1, h2⟩ x ↦ ⟨h1 x, fun y hy ↦ h2 hy⟩,
    fun h ↦ ⟨fun x ↦ (h x).1, fun {_ y} hy ↦ (h _).2 y hy⟩⟩

/-- A pseudo MV-algebra admits a weak square root iff every element has an element square root. -/
theorem hasWeakSquareRoot_iff_forall_hasElementSquareRoot :
    HasWeakSquareRoot M ↔ ∀ x : M, HasElementSquareRoot x := by
  rw [hasWeakSquareRoot_iff]
  refine ⟨fun ⟨r, hr⟩ x ↦ ⟨r x, (isWeakSquareRoot_iff_forall_isElementSquareRoot r).mp hr x⟩,
    fun h ↦ ⟨fun x ↦ elementSquareRoot (h x), ?_⟩⟩
  exact (isWeakSquareRoot_iff_forall_isElementSquareRoot _).mpr fun x ↦ elementSquareRoot_spec (h x)

end ElementSquareRootDefs

section ZeroRootAndBounds

section GeneralZeroRoot

variable {M : Type*} [PseudoMVAlgebra M]

/-- If `z` is a square root of `0`, then `z ≤ pNegL z ⊓ pNegR z`. -/
theorem IsElementSquareRoot.zero_le_pNegL_inf_pNegR {z : M} (hz : IsElementSquareRoot 0 z) :
    z ≤ pNegL z ⊓ pNegR z :=
  le_inf ((pMul_eq_zero_iff_le_pNegL z z).mp hz.1) ((pMul_eq_zero_iff_le_pNegR z z).mp hz.1)

/-- If `z` is a square root of `0`, then `z` is the greatest element of
`{y : M | ∃ x : M, y = x ⊓ pNegL x}`. -/
theorem IsElementSquareRoot.isGreatest_inf_pNegL_of_zero {z : M} (hz : IsElementSquareRoot 0 z) :
    IsGreatest {y : M | ∃ x : M, y = x ⊓ pNegL x} z := by
  refine ⟨⟨z, (inf_eq_left.mpr ((pMul_eq_zero_iff_le_pNegL z z).mp hz.1)).symm⟩, ?_⟩
  rintro y ⟨x, rfl⟩
  exact hz.2 (x ⊓ pNegL x) ((pMul_mono inf_le_left inf_le_right).trans_eq (pMul_pNegL_self x))

/-- In any pseudo MV-algebra, if `a` is a square root of `x` and `z` is a square root of `0`, then
`a ≤ (x + z) ⊓ (z + x)`. -/
theorem IsElementSquareRoot.le_add_zero_inf {x a z : M}
    (hx : IsElementSquareRoot x a) (hz : IsElementSquareRoot 0 z) :
    a ≤ (x + z) ⊓ (z + x) := by
  have h1 : pMul (pNegR x) a ≤ z := hz.2 _ <| by
    calc
      pMul (pMul (pNegR x) a) (pMul (pNegR x) a)
        = pMul (pNegR x) (pMul a (pMul (pNegR x) a)) := pMul_assoc _ _ _
      _ ≤ pMul (pNegR x) (pMul a a) := pMul_mono le_rfl (pMul_mono le_rfl (pMul_le_right _ _))
      _ = 0 := by rw [hx.1, pNegR_pMul_self]
  have h2 : pMul a (pNegL x) ≤ z := hz.2 _ <| by
    calc
      pMul (pMul a (pNegL x)) (pMul a (pNegL x))
        = pMul (pMul (pMul a (pNegL x)) a) (pNegL x) := (pMul_assoc _ _ _).symm
      _ ≤ pMul (pMul a a) (pNegL x) := pMul_mono (pMul_mono (pMul_le_left _ _) le_rfl) le_rfl
      _ = 0 := by rw [hx.1, pMul_pNegL_self]
  exact le_inf
    (le_sup_right.trans ((sup_eq_add_pMul_pNegR x a).trans_le (add_mono le_rfl h1)))
    (le_sup_left.trans ((sup_eq_pMul_pNegL_add a x).trans_le (add_mono h2 le_rfl)))

/-- If `z` is a square root of `0` in `M`, then every Boolean element `b` of `M` has square root
`b ⊔ z`. -/
theorem isElementSquareRoot_of_isBooleanElement {z b : M} (hz : IsElementSquareRoot 0 z)
    (hb : IsBooleanElement b) : IsElementSquareRoot b (b ⊔ z) := by
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [sup_pMul, pMul_sup, pMul_sup, (isBooleanElement_iff_pMul_self b).mp hb, hz.1]
    exact le_antisymm
      (sup_le (sup_le le_rfl (pMul_le_left b z))
        (sup_le (pMul_le_right z b) (PseudoMVAlgebra.zero_le b)))
      (le_sup_of_le_left le_sup_left)
  · have hsub : pMul (pNegR b) y ≤ z := hz.2 _ <| by
      calc
        pMul (pMul (pNegR b) y) (pMul (pNegR b) y)
          = pMul (pNegR b) (pMul y (pMul (pNegR b) y)) := pMul_assoc _ _ _
        _ ≤ pMul (pNegR b) (pMul y y) := pMul_mono le_rfl (pMul_mono le_rfl (pMul_le_right _ _))
        _ ≤ pMul (pNegR b) b := pMul_mono le_rfl hy
        _ = 0 := pNegR_pMul_self b
    exact le_sup_right.trans <|
      (sup_eq_add_pMul_pNegR b y).trans_le ((add_mono le_rfl hsub).trans_eq (hb.add_eq_sup_left z))

/-- In any pseudo MV-algebra, `0` has a square root iff every Boolean element has a square root. -/
theorem hasElementSquareRoot_zero_iff_forall_isBooleanElement :
    HasElementSquareRoot (0 : M) ↔ ∀ b : M, IsBooleanElement b → HasElementSquareRoot b :=
  ⟨fun ⟨z, hz⟩ b hb ↦ ⟨b ⊔ z, isElementSquareRoot_of_isBooleanElement hz hb⟩,
    fun h ↦ h 0 isBooleanElement_zero⟩

/-- If `0` is its own square root (`IsElementSquareRoot 0 0`), then every Boolean element is its
own square root. -/
theorem isElementSquareRoot_self_of_isBooleanElement_of_zero (hz : IsElementSquareRoot (0 : M) 0)
    {b : M} (hb : IsBooleanElement b) : IsElementSquareRoot b b := by
  have h := isElementSquareRoot_of_isBooleanElement hz hb
  rwa [← PseudoMVAlgebra.bot_eq_zero, sup_bot_eq] at h

/-- If `0` is its own square root (`IsElementSquareRoot 0 0`), then every element admitting a
square root is Boolean. -/
theorem isBooleanElement_of_hasElementSquareRoot_of_zero (hz : IsElementSquareRoot (0 : M) 0)
    {x : M} (hx : HasElementSquareRoot x) : IsBooleanElement x := by
  obtain ⟨a, ha⟩ := hx
  have hax : a ≤ x := by simpa only [add_zero, zero_add, inf_idem] using ha.le_add_zero_inf hz
  exact (isBooleanElement_iff_pMul_self x).mpr (le_antisymm hax ha.self_le ▸ ha.1)

end GeneralZeroRoot

section UnitIntervalZeroRoot

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G] {u : G}
  [Fact (0 ≤ u)]

private lemma pMul_self_eq_zero_iff_two_nsmul_le (y : UnitIntervalPseudoMV G u) :
    pMul y y = 0 ↔ 2 • y.val ≤ u := by
  rw [UnitIntervalPseudoMV.ext_iff, val_pMul, val_zero, sup_eq_right, two_nsmul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : y.val - u ≤ -y.val := by
      simpa [add_assoc] using add_le_add h (le_rfl : -y.val ≤ -y.val)
    have h2 : y.val ≤ -y.val + u := by
      simpa [sub_eq_add_neg, add_assoc] using add_le_add h1 (le_rfl : u ≤ u)
    simpa [add_assoc] using add_le_add (le_rfl : y.val ≤ y.val) h2
  · have h1 : y.val ≤ -y.val + u := by
      simpa [add_assoc] using add_le_add (le_rfl : -y.val ≤ -y.val) h
    have h2 : y.val - u ≤ -y.val := by
      simpa [sub_eq_add_neg, add_assoc] using add_le_add h1 (le_rfl : -u ≤ -u)
    simpa [add_assoc] using add_le_add h2 (le_rfl : y.val ≤ y.val)

/-- In `UnitIntervalPseudoMV G u`, `z` is a square root of `0` iff `z` is the greatest element of
`{y | 2 • y.val ≤ u}`. -/
theorem isElementSquareRoot_zero_iff_isGreatest_two_nsmul_le (z : UnitIntervalPseudoMV G u) :
    IsElementSquareRoot (0 : UnitIntervalPseudoMV G u) z ↔
      IsGreatest {y : UnitIntervalPseudoMV G u | 2 • y.val ≤ u} z := by
  rw [isElementSquareRoot_iff, IsGreatest, Set.mem_ofPred_eq, pMul_self_eq_zero_iff_two_nsmul_le]
  exact and_congr_right fun _ ↦
    ⟨fun h y hy ↦ h y ((pMul_self_eq_zero_iff_two_nsmul_le y).mpr hy).le,
     fun h y hy ↦ h ((pMul_self_eq_zero_iff_two_nsmul_le y).mp ((le_zero_iff _).mp hy))⟩

/-- In `UnitIntervalPseudoMV G u`, `0` has a square root iff `{y | 2 • y.val ≤ u}` has a greatest
element. -/
theorem hasElementSquareRoot_zero_iff_exists_isGreatest_two_nsmul_le :
    HasElementSquareRoot (0 : UnitIntervalPseudoMV G u) ↔
      ∃ z : UnitIntervalPseudoMV G u,
        IsGreatest {y : UnitIntervalPseudoMV G u | 2 • y.val ≤ u} z := by
  simp only [hasElementSquareRoot_iff, isElementSquareRoot_zero_iff_isGreatest_two_nsmul_le]

variable [IsRepresentableLatticeGroup G]

/-- If `G` is a representable $\ell$-group, `0 ≤ u`, and `2 • c = u`, then `0 ≤ c`. -/
lemma zero_le_of_two_nsmul_eq_unit {c : G} (hc : 2 • c = u) : 0 ≤ c :=
  (IsRepresentableLatticeGroup.nsmul_le_nsmul_iff (by decide : 0 < 2)).mp <| by
    rw [nsmul_zero, hc]; exact Fact.out

/-- If `G` is a representable $\ell$-group, `0 ≤ u`, and `2 • c = u`, then `c ≤ u`. -/
lemma le_unit_of_two_nsmul_eq_unit {c : G} (hc : 2 • c = u) : c ≤ u := by
  have hc0 : 0 ≤ c := zero_le_of_two_nsmul_eq_unit hc
  rw [← hc, two_nsmul]
  exact le_add_of_nonneg_right hc0

/-- The half-unit element `u / 2` in `UnitIntervalPseudoMV G u` witnessed by `hc : 2 • c = u`. -/
def halfUnit {c : G} (hc : 2 • c = u) : UnitIntervalPseudoMV G u :=
  ⟨c, zero_le_of_two_nsmul_eq_unit hc, le_unit_of_two_nsmul_eq_unit hc⟩

/-- Underlying group value of `halfUnit hc` is `c`. -/
@[simp, grind =]
lemma val_halfUnit {c : G} (hc : 2 • c = u) : (halfUnit hc).val = c := rfl

/-- Definitional unfolding of `halfUnit hc`. -/
lemma halfUnit_def {c : G} (hc : 2 • c = u) :
    halfUnit hc = ⟨c, zero_le_of_two_nsmul_eq_unit hc, le_unit_of_two_nsmul_eq_unit hc⟩ := rfl

/-- In `UnitIntervalPseudoMV G u` over a representable $\ell$-group `G`, if `2 • c = u`, then
`halfUnit hc` is the square root of `0`. -/
theorem isElementSquareRoot_zero_of_two_nsmul_eq_unit {c : G} (hc : 2 • c = u) :
    IsElementSquareRoot (0 : UnitIntervalPseudoMV G u) (halfUnit hc) := by
  rw [isElementSquareRoot_zero_iff_isGreatest_two_nsmul_le]
  refine ⟨hc.le, fun y hy ↦ ?_⟩
  rw [UnitIntervalPseudoMV.le_def, val_halfUnit]
  exact (IsRepresentableLatticeGroup.nsmul_le_nsmul_iff (by decide : 0 < 2)).mp
    (hy.trans_eq hc.symm)

end UnitIntervalZeroRoot

end ZeroRootAndBounds

section SurjectiveChainPreservation

private lemma isSymmetricPseudoMV_of_surjective {M N : Type*} [PseudoMVAlgebra M]
    [PseudoMVAlgebra N] (hsym : IsSymmetricPseudoMV M) {f : PseudoMVHom M N}
    (hf : Function.Surjective f) : IsSymmetricPseudoMV N := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  rw [← map_pNegL f, ← map_pNegR f, PseudoMVAlgebra.isSymmetricPseudoMV_iff.mp hsym x]

private lemma isElementSquareRoot_of_equiv {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    (e : PseudoMVEquiv M N) {x a : M} :
    IsElementSquareRoot (e x) (e a) ↔ IsElementSquareRoot x a := by
  refine ⟨fun h ↦ ⟨e.injective ?_, fun y hy ↦ ?_⟩,
    fun h ↦ ⟨by rw [← map_pMul e, h.1], fun y hy ↦ ?_⟩⟩
  · change e (pMul a a) = e x; rw [map_pMul e, h.1]
  · have hle : e y ≤ e a := h.2 (e y) (by rw [← map_pMul e]; exact OrderHomClass.mono e hy)
    simpa only [PseudoMVEquiv.symm_apply_apply] using OrderHomClass.mono e.symm hle
  · have hle : e.symm y ≤ a := h.2 (e.symm y) <| by
      rw [← map_pMul e.symm]
      simpa only [PseudoMVEquiv.symm_apply_apply] using OrderHomClass.mono e.symm hy
    simpa only [PseudoMVEquiv.apply_symm_apply] using OrderHomClass.mono e hle

section SurjectiveUnitInterval

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
  [IsRepresentableLatticeGroup G] {u : G} [Fact (0 ≤ u)]

private lemma isElementSquareRoot_map_and_two_nsmul_of_surjective_total {H : Type*}
    [AddGroup H] [Lattice H] [AddLeftMono H] [AddRightMono H] [htot : Std.Total (α := H) (· ≤ ·)]
    {v : H} [Fact (0 ≤ v)]
    (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u)) (h2u : ∃ c : G, 2 • c = u)
    {f : PseudoMVHom (UnitIntervalPseudoMV G u) (UnitIntervalPseudoMV H v)}
    (hf : Function.Surjective f) {x a : UnitIntervalPseudoMV G u}
    (hx : IsElementSquareRoot x a) :
    IsElementSquareRoot (f x) (f a) ∧ 2 • (f a).val = (f x).val + v := by
  have _ : IsRepresentableLatticeGroup H := IsRepresentableLatticeGroup.of_isTotal
  have hv_comm : ∀ y : UnitIntervalPseudoMV H v, y.val + v = v + y.val := fun y ↦
    isSymmetricPseudoMV_iff_comm_unit.mp (isSymmetricPseudoMV_of_surjective hsym hf)
      y.val y.val_nonneg y.val_le_unit
  obtain ⟨c, hc⟩ := h2u
  let z : UnitIntervalPseudoMV G u := halfUnit hc
  have hz_root : IsElementSquareRoot (0 : UnitIntervalPseudoMV G u) z :=
    isElementSquareRoot_zero_of_two_nsmul_eq_unit hc
  have hz_add : z + z = 1 := UnitIntervalPseudoMV.ext <| by
    rw [val_add, val_halfUnit, val_one, ← two_nsmul, hc, inf_idem]
  have hfz_two : 2 • (f z).val = v := by
    have hle : 2 • (f z).val ≤ v :=
      (pMul_self_eq_zero_iff_two_nsmul_le (f z)).mp (by rw [← map_pMul f, hz_root.1, map_zero])
    have h1 : (f z + f z).val = v := by rw [← map_add, hz_add, map_one f, val_one]
    rwa [val_add, ← two_nsmul, inf_eq_left.mpr hle] at h1
  have hfz_root : IsElementSquareRoot (0 : UnitIntervalPseudoMV H v) (f z) := by
    have h := isElementSquareRoot_zero_of_two_nsmul_eq_unit (G := H) (u := v) hfz_two
    have heq : halfUnit (G := H) (u := v) hfz_two = f z := UnitIntervalPseudoMV.ext rfl
    rwa [heq] at h
  by_cases hfx : f x = 0
  · have hza : f z ≤ f a := OrderHomClass.mono f (hz_root.mono hx (PseudoMVAlgebra.zero_le x))
    have haz : f a ≤ f z := hfz_root.2 (f a) (by rw [← map_pMul f, hx.1, hfx])
    have hfa_eq : f a = f z := le_antisymm haz hza
    exact ⟨by rw [hfx, hfa_eq]; exact hfz_root, by rw [hfa_eq, hfx, val_zero, zero_add, hfz_two]⟩
  · have hsq : pMul (f a) (f a) = f x := by rw [← map_pMul f, hx.1]
    have hpos : (f a).val - v + (f a).val = (f x).val := by
      have hval : ((f a).val - v + (f a).val) ⊔ 0 = (f x).val := by
        simpa only [val_pMul] using congr_arg UnitIntervalPseudoMV.val hsq
      rcases htot.total ((f a).val - v + (f a).val) 0 with hle | hge
      · rw [sup_eq_right.mpr hle] at hval
        exact absurd (UnitIntervalPseudoMV.ext hval.symm) hfx
      · rwa [sup_eq_left.mpr hge] at hval
    have h2fa : 2 • (f a).val = (f x).val + v := by
      rw [← hpos, two_nsmul, add_assoc, hv_comm (f a), ← add_assoc, sub_add_cancel]
    refine ⟨⟨hsq, fun y hy ↦ ?_⟩, h2fa⟩
    rw [UnitIntervalPseudoMV.le_def]
    refine (IsRepresentableLatticeGroup.nsmul_le_nsmul_iff (by decide : 0 < 2)).mp ?_
    rw [h2fa, two_nsmul]
    have hy' : y.val - v + y.val ≤ (f x).val :=
      le_sup_left.trans (by simpa only [UnitIntervalPseudoMV.le_def, val_pMul] using hy)
    calc
      y.val + y.val = y.val - v + (v + y.val) := by rw [← add_assoc, sub_add_cancel]
      _ = y.val - v + (y.val + v) := by rw [hv_comm y]
      _ = (y.val - v + y.val) + v := (add_assoc _ _ _).symm
      _ ≤ (f x).val + v := add_le_add hy' le_rfl

/-- Surjective homomorphisms from a symmetric representable `UnitIntervalPseudoMV G u` containing
`u / 2` onto a linearly ordered `UnitIntervalPseudoMV H v` preserve element square roots and
satisfy `2 • (f a).val = (f x).val + v`. -/
theorem isElementSquareRoot_map_and_two_nsmul_of_surjective_unitInterval {H : Type*}
    [AddGroup H] [LinearOrder H] [AddLeftMono H] [AddRightMono H] {v : H} [Fact (0 ≤ v)]
    (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u)) (h2u : ∃ c : G, 2 • c = u)
    {f : PseudoMVHom (UnitIntervalPseudoMV G u) (UnitIntervalPseudoMV H v)}
    (hf : Function.Surjective f) {x a : UnitIntervalPseudoMV G u}
    (hx : IsElementSquareRoot x a) :
    IsElementSquareRoot (f x) (f a) ∧ 2 • (f a).val = (f x).val + v :=
  isElementSquareRoot_map_and_two_nsmul_of_surjective_total hsym h2u hf hx

/-- Surjective homomorphisms from a symmetric representable `UnitIntervalPseudoMV G u` containing
`u / 2` onto any totally ordered pseudo MV-algebra `N` preserve element square roots. -/
theorem isElementSquareRoot_map_of_surjective_of_total {N : Type*} [PseudoMVAlgebra N]
    (htot : ∀ y₁ y₂ : N, y₁ ≤ y₂ ∨ y₂ ≤ y₁)
    (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u)) (h2u : ∃ c : G, 2 • c = u)
    {f : PseudoMVHom (UnitIntervalPseudoMV G u) N} (hf : Function.Surjective f)
    {x a : UnitIntervalPseudoMV G u} (hx : IsElementSquareRoot x a) :
    IsElementSquareRoot (f x) (f a) := by
  by_cases h10 : (1 : N) = 0
  · have _ : Subsingleton N := (subsingleton_iff_one_eq_zero (M := N)).mpr h10
    exact ⟨Subsingleton.elim _ _, fun _ _ ↦ le_of_eq (Subsingleton.elim _ _)⟩
  · have hchain : IsPseudoMVChain N := ⟨h10, htot⟩
    have _ : Std.Total (α := UniversalGroup N) (· ≤ ·) :=
      (UniversalGroup.nontrivial_and_total_of_isPseudoMVChain hchain).2
    let e := universalUnitIntervalEquiv N
    exact (isElementSquareRoot_of_equiv e).mp
      (isElementSquareRoot_map_and_two_nsmul_of_surjective_total hsym h2u
        (f := e.toPseudoMVHom.comp f) (e.surjective.comp hf) hx).1

/-- Surjective homomorphisms from a symmetric representable `UnitIntervalPseudoMV G u` containing
`u / 2` onto any pseudo MV-chain `N` preserve element square roots. -/
theorem isElementSquareRoot_map_of_surjective_of_isPseudoMVChain {N : Type*} [PseudoMVAlgebra N]
    (hchain : IsPseudoMVChain N) (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u))
    (h2u : ∃ c : G, 2 • c = u) {f : PseudoMVHom (UnitIntervalPseudoMV G u) N}
    (hf : Function.Surjective f) {x a : UnitIntervalPseudoMV G u} (hx : IsElementSquareRoot x a) :
    IsElementSquareRoot (f x) (f a) :=
  isElementSquareRoot_map_of_surjective_of_total hchain.le_total hsym h2u hf hx

end SurjectiveUnitInterval

end SurjectiveChainPreservation

section RepresentableUnitIntervalCriteria

section TwoDivisibleHelper

private lemma two_nsmul_sub_self {G : Type*} [AddGroup G] (c : G) : 2 • c - c = c := by
  rw [two_nsmul, add_sub_cancel_right]

private lemma sub_two_nsmul_add {G : Type*} [AddGroup G] (a c : G) : a - 2 • c + c = a - c := by
  rw [two_nsmul, sub_eq_add_neg, neg_add_rev, add_assoc, add_assoc, neg_add_cancel, add_zero,
    ← sub_eq_add_neg]

private lemma add_sub_two_nsmul_eq {G : Type*} [AddGroup G] (a c : G) : a - c - c = a - 2 • c := by
  rw [two_nsmul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, add_assoc]

private lemma sub_eq_neg_add_of_comm {A : Type*} [AddGroup A] {a b : A} (h : b + a = a + b) :
    b - a = -a + b := by
  rw [sub_eq_add_neg]
  exact add_right_cancel (b := a) (by
    rw [add_assoc, neg_add_cancel, add_zero, add_assoc, h, ← add_assoc, neg_add_cancel, zero_add])

private lemma mk_nonneg_of_nonneg {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] (I : AddSubgroup G) [I.Normal] [AddSubgroup.IsConvexLatticeSubgroup G I]
    {g : G} (hg : 0 ≤ g) : (0 : G ⧸ I) ≤ (g : G ⧸ I) := by
  rw [← sup_eq_right, ← QuotientAddGroup.mk_zero I, ← QuotientAddGroup.mk_sup I,
    sup_eq_right.mpr hg]

private lemma comm_of_two_nsmul_comm {L : Type*} [AddGroup L] [Lattice L] [AddLeftMono L]
    [AddRightMono L] [htot : Std.Total (α := L) (· ≤ ·)] {a b : L}
    (h : (a + a) + b = b + (a + a)) : a + b = b + a := by
  rcases htot.total (a + b) (b + a) with hab | hba
  · refine le_antisymm hab (le_of_add_le_add_left (a := a) ?_)
    calc a + (b + a) = (a + b) + a := (add_assoc _ _ _).symm
      _ ≤ (b + a) + a := add_le_add_left hab a
      _ = (a + a) + b := by rw [add_assoc, ← h, add_assoc]
      _ = a + (a + b) := add_assoc _ _ _
  · refine le_antisymm (le_of_add_le_add_left (a := a) ?_) hba
    calc a + (a + b) = (a + a) + b := (add_assoc _ _ _).symm
      _ = (b + a) + a := by rw [h, add_assoc]
      _ ≤ (a + b) + a := add_le_add_left hba a
      _ = a + (b + a) := add_assoc _ _ _

private lemma comm_of_two_nsmul_comm_rep {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] [IsRepresentableLatticeGroup G] {a b : G}
    (h : (2 • a) + b = b + (2 • a)) : a + b = b + a := by
  apply IsRepresentableLatticeGroup.primeSubdirectPi_injective
  ext P
  simp only [LatticeAddMonoidHom.primeSubdirectPi_apply]
  have _ : Std.Total (α := G ⧸ P.1) (· ≤ ·) :=
    (QuotientAddGroup.isTotal_iff P.1).mpr fun _ _ hab ↦ P.2.mem_or_mem_of_inf_eq_zero hab
  have hm : LatticeAddMonoidHom.mkQ P.1 ((2 • a) + b) =
      LatticeAddMonoidHom.mkQ P.1 (b + (2 • a)) := congr_arg _ h
  simp only [map_add, two_nsmul] at hm
  exact comm_of_two_nsmul_comm hm

private lemma two_nsmul_sup_of_rep {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] [IsRepresentableLatticeGroup G] (a b : G) :
    2 • (a ⊔ b) = (2 • a) ⊔ (2 • b) := by
  apply IsRepresentableLatticeGroup.primeSubdirectPi_injective; ext P
  simp only [LatticeAddMonoidHom.primeSubdirectPi_apply]
  have htot : Std.Total (α := G ⧸ P.1) (· ≤ ·) :=
    (QuotientAddGroup.isTotal_iff P.1).mpr fun _ _ hab ↦ P.2.mem_or_mem_of_inf_eq_zero hab
  change (2 : ℕ) • ((a : G ⧸ P.1) ⊔ (b : G ⧸ P.1)) =
    ((2 : ℕ) • (a : G ⧸ P.1)) ⊔ ((2 : ℕ) • (b : G ⧸ P.1))
  rcases htot.total (a : G ⧸ P.1) (b : G ⧸ P.1) with h | h
  · rw [sup_eq_right.mpr h,
      sup_eq_right.mpr ((nsmul_le_nsmul_iff_of_isTotal (by decide : 0 < 2)).mpr h)]
  · rw [sup_eq_left.mpr h,
      sup_eq_left.mpr ((nsmul_le_nsmul_iff_of_isTotal (by decide : 0 < 2)).mpr h)]

private lemma two_nsmul_inf_of_rep {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] [IsRepresentableLatticeGroup G] (a b : G) :
    2 • (a ⊓ b) = (2 • a) ⊓ (2 • b) := by
  apply IsRepresentableLatticeGroup.primeSubdirectPi_injective; ext P
  simp only [LatticeAddMonoidHom.primeSubdirectPi_apply]
  have htot : Std.Total (α := G ⧸ P.1) (· ≤ ·) :=
    (QuotientAddGroup.isTotal_iff P.1).mpr fun _ _ hab ↦ P.2.mem_or_mem_of_inf_eq_zero hab
  change (2 : ℕ) • ((a : G ⧸ P.1) ⊓ (b : G ⧸ P.1)) =
    ((2 : ℕ) • (a : G ⧸ P.1)) ⊓ ((2 : ℕ) • (b : G ⧸ P.1))
  rcases htot.total (a : G ⧸ P.1) (b : G ⧸ P.1) with h | h
  · rw [inf_eq_left.mpr h,
      inf_eq_left.mpr ((nsmul_le_nsmul_iff_of_isTotal (by decide : 0 < 2)).mpr h)]
  · rw [inf_eq_right.mpr h,
      inf_eq_right.mpr ((nsmul_le_nsmul_iff_of_isTotal (by decide : 0 < 2)).mpr h)]

end TwoDivisibleHelper

section RepresentableUnitIntervalBody

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
  [IsRepresentableLatticeGroup G] {u : G} [Fact (0 ≤ u)]

private lemma halfUnit_comm_val (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u))
    {c : G} (hc : 2 • c = u) (x : UnitIntervalPseudoMV G u) : x.val + c = c + x.val :=
  (comm_of_two_nsmul_comm_rep
    (hc.symm ▸
      (isSymmetricPseudoMV_iff_comm_unit.mp hsym x.val x.val_nonneg x.val_le_unit).symm)).symm

/-- In a symmetric representable unital $\ell$-group `(G, u)` with `2 • c = u`, `halfUnit hc` is
the square root of `0` in `UnitIntervalPseudoMV G u` and `c` lies in `AddSubgroup.center G`. -/
theorem isElementSquareRoot_zero_and_mem_center (hu : Order.IsStrongOrderUnit u)
    (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u)) {c : G} (hc : 2 • c = u) :
    IsElementSquareRoot (0 : UnitIntervalPseudoMV G u) (halfUnit hc) ∧
      c ∈ AddSubgroup.center G :=
  ⟨isElementSquareRoot_zero_of_two_nsmul_eq_unit hc,
    AddSubgroup.mem_center_of_nsmul_mem_center (by decide : 0 < 2)
      (hc.symm ▸ (unit_mem_center_iff_isSymmetricPseudoMV hu).mpr hsym)⟩

/-- In a symmetric representable `UnitIntervalPseudoMV G u` containing `u / 2`, `a` is an element
square root of `x` iff `2 • a.val = x.val + u` in `G`. -/
theorem isElementSquareRoot_iff_two_nsmul_eq_add_unit
    (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u)) (h2u : ∃ c : G, 2 • c = u)
    (x a : UnitIntervalPseudoMV G u) :
    IsElementSquareRoot x a ↔ 2 • a.val = x.val + u := by
  have hu_comm : ∀ y : UnitIntervalPseudoMV G u, y.val + u = u + y.val := fun y ↦
    isSymmetricPseudoMV_iff_comm_unit.mp hsym y.val y.val_nonneg y.val_le_unit
  refine ⟨fun ha ↦ ?_, fun h2a ↦ ⟨UnitIntervalPseudoMV.ext ?_, fun y hy ↦ ?_⟩⟩
  · apply IsRepresentableLatticeGroup.primeSubdirectPi_injective; ext P
    have htot : Std.Total (α := G ⧸ P.1) (· ≤ ·) :=
      (QuotientAddGroup.isTotal_iff P.1).mpr fun _ _ hab ↦ P.2.mem_or_mem_of_inf_eq_zero hab
    let _ : Fact ((0 : G ⧸ P.1) ≤ (u : G ⧸ P.1)) := ⟨mk_nonneg_of_nonneg P.1 Fact.out⟩
    have hq := (isElementSquareRoot_map_and_two_nsmul_of_surjective_total hsym h2u
      (UnitIntervalPseudoMV.quotientMkHom_surjective (G := G) (u := u) P.1) ha).2
    simpa only [map_nsmul, map_add, LatticeAddMonoidHom.primeSubdirectPi_apply,
      UnitIntervalPseudoMV.val_quotientMkHom_apply, QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.mk_add] using hq
  · rw [val_pMul, sub_eq_neg_add_of_comm (hu_comm a), add_assoc, ← two_nsmul, h2a, hu_comm x,
      neg_add_cancel_left, sup_eq_left.mpr x.val_nonneg]
  · rw [UnitIntervalPseudoMV.le_def]
    refine (IsRepresentableLatticeGroup.nsmul_le_nsmul_iff (by decide : 0 < 2)).mp ?_
    have hy' : y.val - u + y.val ≤ x.val :=
      le_sup_left.trans (by simpa only [UnitIntervalPseudoMV.le_def, val_pMul] using hy)
    rw [h2a, two_nsmul]
    calc y.val + y.val = y.val - u + (u + y.val) := by rw [← add_assoc, sub_add_cancel]
      _ = y.val - u + (y.val + u) := by rw [hu_comm y]
      _ = (y.val - u + y.val) + u := (add_assoc _ _ _).symm
      _ ≤ x.val + u := add_le_add hy' le_rfl

/-- In a symmetric representable `UnitIntervalPseudoMV G u` containing `u / 2`, `x` has an element
square root iff `x.val + u` is divisible by `2` in `G` (the witness automatically lies in
`[0, u]`). -/
theorem hasElementSquareRoot_iff_exists_half_add_unit
    (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u)) (h2u : ∃ c : G, 2 • c = u)
    (x : UnitIntervalPseudoMV G u) :
    HasElementSquareRoot x ↔ ∃ a : G, 2 • a = x.val + u := by
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a.val, (isElementSquareRoot_iff_two_nsmul_eq_add_unit hsym h2u x a).mp ha⟩,
    fun ⟨a, ha⟩ ↦ ?_⟩
  have ha0 : 0 ≤ a := (IsRepresentableLatticeGroup.nsmul_le_nsmul_iff (by decide : 0 < 2)).mp <| by
    rw [nsmul_zero, ha]; exact add_nonneg x.val_nonneg (Fact.out : 0 ≤ u)
  have hau : a ≤ u := (IsRepresentableLatticeGroup.nsmul_le_nsmul_iff (by decide : 0 < 2)).mp <| by
    rw [ha, two_nsmul]; exact add_le_add x.val_le_unit le_rfl
  exact ⟨⟨a, ha0, hau⟩, (isElementSquareRoot_iff_two_nsmul_eq_add_unit hsym h2u x _).mpr ha⟩

/-- If `x` has element square root `a` in a symmetric representable `UnitIntervalPseudoMV G u`
with `2 • c = u`, then `x` is divisible by `2` via `h.val = a.val - c`. -/
theorem exists_half_of_isElementSquareRoot
    (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u)) {c : G} (hc : 2 • c = u)
    {x a : UnitIntervalPseudoMV G u} (hx : IsElementSquareRoot x a) :
    ∃ h : UnitIntervalPseudoMV G u, 2 • h.val = x.val := by
  have hca : c ≤ a.val :=
    (isElementSquareRoot_zero_of_two_nsmul_eq_unit hc).mono hx (PseudoMVAlgebra.zero_le x)
  refine ⟨⟨a.val - c, sub_nonneg.mpr hca,
    (sub_le_self a.val (zero_le_of_two_nsmul_eq_unit hc)).trans a.val_le_unit⟩, ?_⟩
  have h2a := (isElementSquareRoot_iff_two_nsmul_eq_add_unit hsym ⟨c, hc⟩ x a).mp hx
  have hneg : a.val + -c = -c + a.val := by
    rw [← sub_eq_add_neg]; exact sub_eq_neg_add_of_comm (halfUnit_comm_val hsym hc a)
  calc 2 • (a.val - c) = (a.val + -c) + (a.val + -c) := by rw [two_nsmul, sub_eq_add_neg]
    _ = a.val + (-c + a.val) + -c := by simp only [add_assoc]
    _ = a.val + (a.val + -c) + -c := by rw [hneg]
    _ = 2 • a.val - 2 • c := by
      simp only [sub_eq_add_neg, add_assoc, two_nsmul, neg_add_rev]
    _ = x.val := by rw [h2a, hc, add_sub_cancel_right]

/-- Coordinatewise preservation of element square roots under a subdirect homomorphism into a
product of linearly ordered unit-interval pseudo MV-algebras. -/
theorem isElementSquareRoot_coord_of_subdirect {ι : Type*} {H : ι → Type*}
    [∀ i, AddGroup (H i)] [∀ i, LinearOrder (H i)] [∀ i, AddLeftMono (H i)]
    [∀ i, AddRightMono (H i)] {v : ∀ i, H i} [∀ i, Fact (0 ≤ v i)]
    (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u)) (h2u : ∃ c : G, 2 • c = u)
    {φ : PseudoMVHom (UnitIntervalPseudoMV G u) (∀ i, UnitIntervalPseudoMV (H i) (v i))}
    (hsurj : ∀ i, Function.Surjective ((PseudoMVHom.proj _ i).comp φ))
    {x a : UnitIntervalPseudoMV G u} (hx : IsElementSquareRoot x a) (i : ι) :
    IsElementSquareRoot (φ x i) (φ a i) :=
  (isElementSquareRoot_map_and_two_nsmul_of_surjective_unitInterval hsym h2u (hsurj i) hx).1

/-- For an injective homomorphism `φ` into a product of linearly ordered unit-interval pseudo
MV-algebras that is surjective on each coordinate, `x` has a square root in `M` iff there exists
`a : M` whose coordinates are the square roots of `φ x i` for all `i`. -/
theorem hasElementSquareRoot_iff_coord_mem_range_of_subdirect {ι : Type*} {H : ι → Type*}
    [∀ i, AddGroup (H i)] [∀ i, LinearOrder (H i)] [∀ i, AddLeftMono (H i)]
    [∀ i, AddRightMono (H i)] {v : ∀ i, H i} [∀ i, Fact (0 ≤ v i)]
    (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u)) (h2u : ∃ c : G, 2 • c = u)
    {φ : PseudoMVHom (UnitIntervalPseudoMV G u) (∀ i, UnitIntervalPseudoMV (H i) (v i))}
    (hinj : Function.Injective φ)
    (hsurj : ∀ i, Function.Surjective ((PseudoMVHom.proj _ i).comp φ))
    (x : UnitIntervalPseudoMV G u) :
    HasElementSquareRoot x ↔
      ∃ a : UnitIntervalPseudoMV G u, ∀ i, IsElementSquareRoot (φ x i) (φ a i) := by
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, fun i ↦ isElementSquareRoot_coord_of_subdirect hsym h2u hsurj ha i⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, hinj (funext fun i ↦ (by rw [map_pMul φ]; exact (ha i).1)), fun y hy ↦ ?_⟩⟩
  have hle : φ y ≤ φ a := fun i ↦ (ha i).2 (φ y i) <| by
    have hmi := OrderHomClass.mono φ hy i
    rwa [map_pMul φ] at hmi
  exact le_sup_left.trans_eq (hinj (by rw [map_sup φ, sup_eq_right.mpr hle]))

/-- Element square roots in a direct product `∀ i, X i` hold iff they hold coordinatewise. -/
theorem isElementSquareRoot_pi_iff {ι : Type*} {X : ι → Type*} [∀ i, PseudoMVAlgebra (X i)]
    (x a : ∀ i, X i) : IsElementSquareRoot x a ↔ ∀ i, IsElementSquareRoot (x i) (a i) := by
  refine ⟨fun ⟨h1, h2⟩ i ↦ ⟨congrFun h1 i, fun y hy ↦ ?_⟩,
    fun h ↦ ⟨funext fun i ↦ (h i).1, fun y hy i ↦ (h i).2 (y i) (hy i)⟩⟩
  classical
  let z : ∀ j, X j := fun j ↦ if hj : j = i then hj ▸ y else a j
  have hz : pMul z z ≤ x := fun j ↦ by
    dsimp only [z]; rw [Pi.pMul_apply]; split_ifs with hj
    · subst hj; exact hy
    · exact (congrFun h1 j).le
  simpa only [z, dite_true] using h2 z hz i

/-- Existence of an element square root in a direct product `∀ i, X i` holds iff it holds
coordinatewise. -/
theorem hasElementSquareRoot_pi_iff {ι : Type*} {X : ι → Type*} [∀ i, PseudoMVAlgebra (X i)]
    (x : ∀ i, X i) : HasElementSquareRoot x ↔ ∀ i, HasElementSquareRoot (x i) :=
  ⟨fun ⟨a, ha⟩ i ↦ ⟨a i, (isElementSquareRoot_pi_iff x a).mp ha i⟩,
    fun h ↦ ⟨fun i ↦ elementSquareRoot (h i),
      (isElementSquareRoot_pi_iff x _).mpr fun i ↦ elementSquareRoot_spec (h i)⟩⟩

/-- Left negation preserves element square roots via `pImpL a (halfUnit hc)`. -/
theorem isElementSquareRoot_pNegL (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u))
    {c : G} (hc : 2 • c = u) {x a : UnitIntervalPseudoMV G u} (hx : IsElementSquareRoot x a) :
    IsElementSquareRoot (pNegL x) (pImpL a (halfUnit hc)) := by
  rw [isElementSquareRoot_iff_two_nsmul_eq_add_unit hsym ⟨c, hc⟩]
  have hu_comm : ∀ y : UnitIntervalPseudoMV G u, y.val + u = u + y.val := fun y ↦
    isSymmetricPseudoMV_iff_comm_unit.mp hsym y.val y.val_nonneg y.val_le_unit
  have h2a := (isElementSquareRoot_iff_two_nsmul_eq_add_unit hsym ⟨c, hc⟩ x a).mp hx
  have hca : c ≤ a.val :=
    (isElementSquareRoot_zero_of_two_nsmul_eq_unit hc).mono hx (PseudoMVAlgebra.zero_le x)
  have hle : u - a.val + c ≤ u :=
    (add_le_add (sub_le_sub_left hca u) le_rfl).trans_eq (sub_add_cancel u c)
  have hval : (pImpL a (halfUnit hc)).val = (pNegL a).val + c := by
    rw [val_pImpL, val_halfUnit, val_pNegL, inf_eq_left.mpr hle]
  have hbb : (pNegL a).val + (pNegL a).val = u - x.val := add_right_cancel (b := x.val + u) <| by
    have h1 : (pNegL a).val + a.val = u := by rw [val_pNegL, sub_add_cancel]
    calc ((pNegL a).val + (pNegL a).val) + (x.val + u)
        = ((pNegL a).val + (pNegL a).val) + (a.val + a.val) := by rw [← h2a, two_nsmul]
      _ = (pNegL a).val + ((pNegL a).val + a.val) + a.val := by simp only [add_assoc]
      _ = u + u := by rw [h1, hu_comm (pNegL a), add_assoc, h1]
      _ = (u - x.val) + (x.val + u) := by
        conv_lhs => lhs; rw [← sub_add_cancel u x.val]
        rw [add_assoc]
  rw [hval, two_nsmul, val_pNegL]
  calc ((pNegL a).val + c) + ((pNegL a).val + c)
      = (pNegL a).val + (c + (pNegL a).val) + c := by simp only [add_assoc]
    _ = ((pNegL a).val + (pNegL a).val) + (c + c) := by
        rw [← halfUnit_comm_val hsym hc (pNegL a)]; simp only [add_assoc]
    _ = (u - x.val) + u := by rw [hbb, ← two_nsmul, hc]

/-- Right negation preserves element square roots via `pImpL a (halfUnit hc)`. -/
theorem isElementSquareRoot_pNegR (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u))
    {c : G} (hc : 2 • c = u) {x a : UnitIntervalPseudoMV G u} (hx : IsElementSquareRoot x a) :
    IsElementSquareRoot (pNegR x) (pImpL a (halfUnit hc)) := by
  rw [← PseudoMVAlgebra.isSymmetricPseudoMV_iff.mp hsym x]
  exact isElementSquareRoot_pNegL hsym hc hx

/-- Supremum preserves element square roots: `IsElementSquareRoot (x ⊔ y) (a ⊔ b)`. -/
theorem isElementSquareRoot_sup (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u))
    (h2u : ∃ c : G, 2 • c = u) {x a y b : UnitIntervalPseudoMV G u}
    (hx : IsElementSquareRoot x a) (hy : IsElementSquareRoot y b) :
    IsElementSquareRoot (x ⊔ y) (a ⊔ b) := by
  rw [isElementSquareRoot_iff_two_nsmul_eq_add_unit hsym h2u] at hx hy ⊢
  rw [val_sup, val_sup, two_nsmul_sup_of_rep, hx, hy, sup_add]

/-- Infimum preserves element square roots: `IsElementSquareRoot (x ⊓ y) (a ⊓ b)`. -/
theorem isElementSquareRoot_inf (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u))
    (h2u : ∃ c : G, 2 • c = u) {x a y b : UnitIntervalPseudoMV G u}
    (hx : IsElementSquareRoot x a) (hy : IsElementSquareRoot y b) :
    IsElementSquareRoot (x ⊓ y) (a ⊓ b) := by
  rw [isElementSquareRoot_iff_two_nsmul_eq_add_unit hsym h2u] at hx hy ⊢
  rw [val_inf, val_inf, two_nsmul_inf_of_rep, hx, hy, inf_add]

private lemma val_add_halfUnit_of_half (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u))
    {c : G} (hc : 2 • c = u) {x a h : UnitIntervalPseudoMV G u}
    (hx : IsElementSquareRoot x a) (hh : 2 • h.val = x.val) : a.val = h.val + c := by
  apply (IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff (by decide : 0 < 2)).mp
  have h2a := (isElementSquareRoot_iff_two_nsmul_eq_add_unit hsym ⟨c, hc⟩ x a).mp hx
  rw [h2a, two_nsmul, add_assoc h.val c (h.val + c), ← add_assoc c h.val c,
    ← halfUnit_comm_val hsym hc h, ← add_assoc, ← add_assoc, ← two_nsmul, hh, add_assoc,
    ← two_nsmul, hc]

/-- Truncated addition of commuting elements preserves element square roots via
`pMul a (pNegL (halfUnit hc)) + b`. -/
theorem isElementSquareRoot_add_of_comm (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u))
    {c : G} (hc : 2 • c = u) {x a y b : UnitIntervalPseudoMV G u}
    (hx : IsElementSquareRoot x a) (hy : IsElementSquareRoot y b) (hcomm : x + y = y + x) :
    IsElementSquareRoot (x + y) (pMul a (pNegL (halfUnit hc)) + b) := by
  rw [isElementSquareRoot_iff_two_nsmul_eq_add_unit hsym ⟨c, hc⟩]
  let h1 := pMul a (pNegL (halfUnit hc))
  have hh1_val : h1.val = a.val - c := by
    have hpz : (pNegL (halfUnit hc)).val = c := by
      rw [val_pNegL, val_halfUnit, ← hc, two_nsmul_sub_self]
    have hca : c ≤ a.val :=
      (isElementSquareRoot_zero_of_two_nsmul_eq_unit hc).mono hx (PseudoMVAlgebra.zero_le x)
    have hsub : a.val - u + c = a.val - c := by simpa only [← hc] using sub_two_nsmul_add a.val c
    change (pMul a (pNegL (halfUnit hc))).val = a.val - c
    rw [val_pMul, hpz, hsub, sup_eq_left.mpr (sub_nonneg.mpr hca)]
  have h2h1 : 2 • h1.val = x.val := by
    have ha' := (isElementSquareRoot_iff_two_nsmul_eq_add_unit hsym ⟨c, hc⟩ x a).mp hx
    have hneg : a.val + -c = -c + a.val := by
      rw [← sub_eq_add_neg]; exact sub_eq_neg_add_of_comm (halfUnit_comm_val hsym hc a)
    calc 2 • h1.val = (a.val + -c) + (a.val + -c) := by rw [hh1_val, two_nsmul, sub_eq_add_neg]
      _ = a.val + (-c + a.val) + -c := by simp only [add_assoc]
      _ = a.val + (a.val + -c) + -c := by rw [hneg]
      _ = 2 • a.val - 2 • c := by
        simp only [sub_eq_add_neg, add_assoc, two_nsmul, neg_add_rev]
      _ = x.val := by rw [ha', hc, add_sub_cancel_right]
  obtain ⟨h2, hh2⟩ := exists_half_of_isElementSquareRoot hsym hc hy
  have hb_eq : b.val = h2.val + c := val_add_halfUnit_of_half hsym hc hy hh2
  apply IsRepresentableLatticeGroup.primeSubdirectPi_injective; ext P
  have htot : Std.Total (α := G ⧸ P.1) (· ≤ ·) :=
    (QuotientAddGroup.isTotal_iff P.1).mpr fun _ _ hab ↦ P.2.mem_or_mem_of_inf_eq_zero hab
  let mk : LatticeAddMonoidHom G (G ⧸ P.1) := LatticeAddMonoidHom.mkQ P.1
  have hw_c : ∀ w : UnitIntervalPseudoMV G u, mk w.val + mk c = mk c + mk w.val := fun w ↦ by
    simpa only [← map_add] using congr_arg mk (halfUnit_comm_val hsym hc w)
  have hc2 : mk c + mk c = mk u := by simpa only [two_nsmul, ← map_add] using congr_arg mk hc
  have hh1_q : mk h1.val + mk h1.val = mk x.val := by
    simpa only [two_nsmul, ← map_add] using congr_arg mk h2h1
  have hh2_q : mk h2.val + mk h2.val = mk y.val := by
    simpa only [two_nsmul, ← map_add] using congr_arg mk hh2
  have hb_q : mk b.val = mk h2.val + mk c := by simpa only [← map_add] using congr_arg mk hb_eq
  have hcomm_inf_q : (mk x.val + mk y.val) ⊓ mk u = (mk y.val + mk x.val) ⊓ mk u := by
    have h := congr_arg mk (by simpa only [val_add] using congr_arg UnitIntervalPseudoMV.val hcomm)
    simpa only [map_inf, map_add] using h
  have hle_or_comm : mk u ≤ mk x.val + mk y.val ∨ mk x.val + mk y.val = mk y.val + mk x.val := by
    rcases htot.total (mk u) (mk x.val + mk y.val) with hu_le | hxy_le
    · exact Or.inl hu_le
    · rcases htot.total (mk y.val + mk x.val) (mk u) with hyx_le | hu_le2
      · rw [inf_eq_left.mpr hxy_le, inf_eq_left.mpr hyx_le] at hcomm_inf_q
        exact Or.inr hcomm_inf_q
      · rw [inf_eq_left.mpr hxy_le, inf_eq_right.mpr hu_le2] at hcomm_inf_q
        exact Or.inl hcomm_inf_q.ge
  simp only [val_add, LatticeAddMonoidHom.primeSubdirectPi_apply]
  change (2 : ℕ) • ((mk h1.val + mk b.val) ⊓ mk u) = ((mk x.val + mk y.val) ⊓ mk u) + mk u
  rcases hle_or_comm with hu_le | hxy_q
  · have h_half_le : mk u ≤ mk h1.val + mk b.val := by
      have h2_le : 2 • (mk c - mk h2.val) ≤ 2 • mk h1.val := by
        rw [two_nsmul, two_nsmul, hh1_q]
        have hch2 : mk c + -mk h2.val = -mk h2.val + mk c := by
          rw [← sub_eq_add_neg]; exact sub_eq_neg_add_of_comm (hw_c h2).symm
        have hcy : mk c + -mk y.val = -mk y.val + mk c := by
          rw [← sub_eq_add_neg]; exact sub_eq_neg_add_of_comm (hw_c y).symm
        calc (mk c - mk h2.val) + (mk c - mk h2.val)
            = mk c + (-mk h2.val + mk c) + -mk h2.val := by
              simp only [sub_eq_add_neg, add_assoc]
          _ = mk c + (mk c + -mk h2.val) + -mk h2.val := by rw [hch2]
          _ = mk c + ((mk c + -mk h2.val) + -mk h2.val) := by rw [add_assoc]
          _ = mk c + ((-mk h2.val + mk c) + -mk h2.val) := by rw [hch2]
          _ = mk c + (-mk h2.val + (mk c + -mk h2.val)) := by rw [add_assoc]
          _ = mk c + (-mk h2.val + (-mk h2.val + mk c)) := by rw [hch2]
          _ = mk c + (-mk h2.val + -mk h2.val) + mk c := by simp only [add_assoc]
          _ = mk c + (-mk y.val + mk c) := by rw [← neg_add_rev, hh2_q, add_assoc]
          _ = mk u - mk y.val := by
              rw [← add_assoc, hcy, add_assoc, hc2, sub_eq_add_neg]
              exact (sub_eq_neg_add_of_comm (by
                rw [← hc2, add_assoc, ← hw_c y, ← add_assoc, ← hw_c y, add_assoc])).symm.trans
                (sub_eq_add_neg _ _)
          _ ≤ mk x.val := sub_le_iff_le_add.mpr hu_le
      have hcmp := (nsmul_le_nsmul_iff_of_isTotal (by decide : 0 < 2)).mp h2_le
      have hle1 : mk c ≤ mk h1.val + mk h2.val := sub_le_iff_le_add.mp hcmp
      have hle2 : mk c + mk c ≤ (mk h1.val + mk h2.val) + mk c :=
        add_le_add_left hle1 (mk c)
      calc mk u = mk c + mk c := hc2.symm
        _ ≤ (mk h1.val + mk h2.val) + mk c := hle2
        _ = mk h1.val + mk b.val := by rw [add_assoc, ← hb_q]
    rw [inf_eq_right.mpr h_half_le, inf_eq_right.mpr hu_le, two_nsmul]
  · have hx_h2 : mk x.val + mk h2.val = mk h2.val + mk x.val :=
      (comm_of_two_nsmul_comm (by rw [hh2_q, hxy_q])).symm
    have hh1_h2 : mk h1.val + mk h2.val = mk h2.val + mk h1.val :=
      comm_of_two_nsmul_comm (by rw [hh1_q, hx_h2])
    have hsum_2 : (mk h1.val + mk b.val) + (mk h1.val + mk b.val) = (mk x.val + mk y.val) + mk u :=
      calc (mk h1.val + mk b.val) + (mk h1.val + mk b.val)
          = (mk h1.val + mk h2.val) + ((mk c + mk h1.val) + mk h2.val) + mk c := by
              rw [hb_q]; simp only [add_assoc]
        _ = (mk h1.val + mk h2.val) + ((mk h1.val + mk c) + mk h2.val) + mk c := by
              rw [hw_c h1]
        _ = mk h1.val + ((mk h2.val + mk h1.val) + (mk c + mk h2.val)) + mk c := by
              simp only [add_assoc]
        _ = mk h1.val + ((mk h1.val + mk h2.val) + (mk h2.val + mk c)) + mk c := by
              rw [hh1_h2, hw_c h2]
        _ = ((mk h1.val + mk h1.val) + (mk h2.val + mk h2.val)) + (mk c + mk c) := by
              simp only [add_assoc]
        _ = (mk x.val + mk y.val) + mk u := by rw [hh1_q, hh2_q, hc2]
    rcases htot.total (mk u) (mk x.val + mk y.val) with hu_le | hxy_le
    · have hsum_ge_u : mk u ≤ mk h1.val + mk b.val :=
        (nsmul_le_nsmul_iff_of_isTotal (by decide : 0 < 2)).mp <| by
          rw [two_nsmul, two_nsmul, hsum_2]; exact add_le_add hu_le le_rfl
      rw [inf_eq_right.mpr hsum_ge_u, inf_eq_right.mpr hu_le, two_nsmul]
    · have hsum_le_u : mk h1.val + mk b.val ≤ mk u :=
        (nsmul_le_nsmul_iff_of_isTotal (by decide : 0 < 2)).mp <| by
          rw [two_nsmul, two_nsmul, hsum_2]; exact add_le_add hxy_le le_rfl
      rw [inf_eq_left.mpr hsum_le_u, inf_eq_left.mpr hxy_le, two_nsmul, hsum_2]

/-- Pseudo-multiplication of elements whose underlying group values commute preserves element
square roots via `pMul a b ⊔ halfUnit hc`. -/
theorem isElementSquareRoot_pMul_of_val_comm
    (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u)) {c : G} (hc : 2 • c = u)
    {x a y b : UnitIntervalPseudoMV G u} (hx : IsElementSquareRoot x a)
    (hy : IsElementSquareRoot y b) (hcomm : x.val + y.val = y.val + x.val) :
    IsElementSquareRoot (pMul x y) (pMul a b ⊔ halfUnit hc) := by
  rw [isElementSquareRoot_iff_two_nsmul_eq_add_unit hsym ⟨c, hc⟩]
  have hu_comm : ∀ w : UnitIntervalPseudoMV G u, w.val + u = u + w.val := fun w ↦
    isSymmetricPseudoMV_iff_comm_unit.mp hsym w.val w.val_nonneg w.val_le_unit
  obtain ⟨h1, hh1⟩ := exists_half_of_isElementSquareRoot hsym hc hx
  obtain ⟨h2, hh2⟩ := exists_half_of_isElementSquareRoot hsym hc hy
  have ha_eq : a.val = h1.val + c := val_add_halfUnit_of_half hsym hc hx hh1
  have hb_eq : b.val = h2.val + c := val_add_halfUnit_of_half hsym hc hy hh2
  have hx_h2 : x.val + h2.val = h2.val + x.val :=
    (comm_of_two_nsmul_comm_rep (by rw [hh2, hcomm])).symm
  have hh1_h2 : h1.val + h2.val = h2.val + h1.val :=
    comm_of_two_nsmul_comm_rep (by rw [hh1, hx_h2])
  apply IsRepresentableLatticeGroup.primeSubdirectPi_injective; ext P
  have htot : Std.Total (α := G ⧸ P.1) (· ≤ ·) :=
    (QuotientAddGroup.isTotal_iff P.1).mpr fun _ _ hab ↦ P.2.mem_or_mem_of_inf_eq_zero hab
  let mk : LatticeAddMonoidHom G (G ⧸ P.1) := LatticeAddMonoidHom.mkQ P.1
  have hw_u : ∀ w : UnitIntervalPseudoMV G u, mk w.val + mk u = mk u + mk w.val := fun w ↦ by
    simpa only [← map_add] using congr_arg mk (hu_comm w)
  have hw_c : ∀ w : UnitIntervalPseudoMV G u, mk w.val + mk c = mk c + mk w.val := fun w ↦ by
    simpa only [← map_add] using congr_arg mk (halfUnit_comm_val hsym hc w)
  have hc2 : mk c + mk c = mk u := by simpa only [two_nsmul, ← map_add] using congr_arg mk hc
  have hh1_q : mk h1.val + mk h1.val = mk x.val := by
    simpa only [two_nsmul, ← map_add] using congr_arg mk hh1
  have hh2_q : mk h2.val + mk h2.val = mk y.val := by
    simpa only [two_nsmul, ← map_add] using congr_arg mk hh2
  have hh1_h2_q : mk h1.val + mk h2.val = mk h2.val + mk h1.val := by
    simpa only [← map_add] using congr_arg mk hh1_h2
  have hab_val : mk a.val - mk u + mk b.val = mk h1.val + mk h2.val := by
    have ha_q : mk a.val = mk h1.val + mk c := by simpa only [← map_add] using congr_arg mk ha_eq
    have hb_q : mk b.val = mk h2.val + mk c := by simpa only [← map_add] using congr_arg mk hb_eq
    have hcu : mk c - mk u = -mk c := by
      rw [← hc2, sub_eq_add_neg, neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]
    calc mk a.val - mk u + mk b.val
        = (mk h1.val - mk c) + (mk c + mk h2.val) := by
            rw [ha_q, hb_q, add_sub_assoc, hcu, ← sub_eq_add_neg, hw_c h2]
      _ = mk h1.val + (-mk c + mk c) + mk h2.val := by simp only [sub_eq_add_neg, add_assoc]
      _ = mk h1.val + mk h2.val := by rw [neg_add_cancel, add_zero]
  have h2ab : (mk h1.val + mk h2.val) + (mk h1.val + mk h2.val) = mk x.val + mk y.val :=
    calc (mk h1.val + mk h2.val) + (mk h1.val + mk h2.val)
        = mk h1.val + (mk h2.val + mk h1.val) + mk h2.val := by simp only [add_assoc]
      _ = (mk h1.val + mk h1.val) + (mk h2.val + mk h2.val) := by
            rw [← hh1_h2_q]; simp only [add_assoc]
      _ = mk x.val + mk y.val := by rw [hh1_q, hh2_q]
  simp only [val_sup, val_pMul, val_halfUnit, LatticeAddMonoidHom.primeSubdirectPi_apply]
  change (2 : ℕ) • (((mk a.val - mk u + mk b.val) ⊔ 0) ⊔ mk c) =
    ((mk x.val - mk u + mk y.val) ⊔ 0) + mk u
  have hc0 : (0 : G ⧸ P.1) ≤ mk c := mk_nonneg_of_nonneg P.1 (zero_le_of_two_nsmul_eq_unit hc)
  rw [hab_val, sup_assoc, sup_eq_right.mpr hc0]
  have hneg_u : mk x.val - mk u = -mk u + mk x.val := sub_eq_neg_add_of_comm (hw_u x)
  rcases htot.total (mk c) (mk h1.val + mk h2.val) with hc_le | h_le_c
  · have hu_le : mk u ≤ mk x.val + mk y.val := by
      rw [← h2ab, ← hc2, ← two_nsmul, ← two_nsmul]
      exact (nsmul_le_nsmul_iff_of_isTotal (by decide : 0 < 2)).mpr hc_le
    have hpos : 0 ≤ mk x.val - mk u + mk y.val := by
      rw [hneg_u, add_assoc]; exact le_neg_add_iff_add_le.mpr (by simpa only [add_zero] using hu_le)
    rw [sup_eq_left.mpr hc_le, sup_eq_left.mpr hpos, two_nsmul, h2ab]
    have hadd_u : mk x.val + mk y.val + mk u = mk u + (mk x.val + mk y.val) := by
      rw [add_assoc, hw_u y, ← add_assoc, hw_u x, add_assoc]
    calc mk x.val + mk y.val
        = -mk u + (mk u + (mk x.val + mk y.val)) := (neg_add_cancel_left _ _).symm
      _ = -mk u + (mk x.val + mk y.val + mk u) := by rw [hadd_u]
      _ = mk x.val - mk u + mk y.val + mk u := by rw [hneg_u]; simp only [add_assoc]
  · have hxy_le : mk x.val + mk y.val ≤ mk u := by
      rw [← h2ab, ← hc2, ← two_nsmul, ← two_nsmul]
      exact (nsmul_le_nsmul_iff_of_isTotal (by decide : 0 < 2)).mpr h_le_c
    have hnonpos : mk x.val - mk u + mk y.val ≤ 0 := by
      rw [hneg_u, add_assoc]
      exact neg_add_le_iff_le_add.mpr (by simpa only [add_zero] using hxy_le)
    rw [sup_eq_right.mpr h_le_c, sup_eq_right.mpr hnonpos, zero_add, two_nsmul, hc2]

/-- For every element `w` in a symmetric representable `UnitIntervalPseudoMV G u` containing
`u / 2`, `w ⊔ halfUnit hc` is an element square root of `pMul w w`. -/
theorem isElementSquareRoot_pMul_self (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u))
    {c : G} (hc : 2 • c = u) (w : UnitIntervalPseudoMV G u) :
    IsElementSquareRoot (pMul w w) (w ⊔ halfUnit hc) := by
  rw [isElementSquareRoot_iff_two_nsmul_eq_add_unit hsym ⟨c, hc⟩]
  have hu_comm : ∀ y : UnitIntervalPseudoMV G u, y.val + u = u + y.val := fun y ↦
    isSymmetricPseudoMV_iff_comm_unit.mp hsym y.val y.val_nonneg y.val_le_unit
  rw [val_sup, val_halfUnit, val_pMul, two_nsmul_sup_of_rep, hc]
  apply IsRepresentableLatticeGroup.primeSubdirectPi_injective; ext P
  have htot : Std.Total (α := G ⧸ P.1) (· ≤ ·) :=
    (QuotientAddGroup.isTotal_iff P.1).mpr fun _ _ hab ↦ P.2.mem_or_mem_of_inf_eq_zero hab
  let mk : LatticeAddMonoidHom G (G ⧸ P.1) := LatticeAddMonoidHom.mkQ P.1
  have hw_u : mk w.val + mk u = mk u + mk w.val := by
    simpa only [← map_add] using congr_arg mk (hu_comm w)
  have hneg_u : mk w.val - mk u = -mk u + mk w.val := sub_eq_neg_add_of_comm hw_u
  simp only [LatticeAddMonoidHom.primeSubdirectPi_apply]
  change ((2 : ℕ) • mk w.val) ⊔ mk u = ((mk w.val - mk u + mk w.val) ⊔ 0) + mk u
  rcases htot.total ((2 : ℕ) • mk w.val) (mk u) with hle | hge
  · have hnonpos : mk w.val - mk u + mk w.val ≤ 0 := by
      rw [hneg_u, add_assoc, ← two_nsmul]
      exact neg_add_le_iff_le_add.mpr (by simpa only [add_zero] using hle)
    rw [sup_eq_right.mpr hle, sup_eq_right.mpr hnonpos, zero_add]
  · have hnonneg : 0 ≤ mk w.val - mk u + mk w.val := by
      rw [hneg_u, add_assoc, ← two_nsmul]
      exact le_neg_add_iff_add_le.mpr (by simpa only [add_zero] using hge)
    have h2w_u : 2 • mk w.val + mk u = mk u + 2 • mk w.val := by
      rw [two_nsmul, add_assoc, hw_u, ← add_assoc, hw_u, add_assoc]
    rw [sup_eq_left.mpr hge, sup_eq_left.mpr hnonneg]
    calc 2 • mk w.val = -mk u + (mk u + 2 • mk w.val) := (neg_add_cancel_left _ _).symm
      _ = -mk u + (2 • mk w.val + mk u) := by rw [h2w_u]
      _ = mk w.val - mk u + mk w.val + mk u := by rw [hneg_u, two_nsmul]; simp only [add_assoc]

/-- Every element of the form `pMul w w` in a symmetric representable `UnitIntervalPseudoMV G u`
with `u / 2 ∈ G` admits a square root. -/
theorem hasElementSquareRoot_pMul_self (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u))
    (h2u : ∃ c : G, 2 • c = u) (w : UnitIntervalPseudoMV G u) :
    HasElementSquareRoot (pMul w w) := by
  obtain ⟨c, hc⟩ := h2u
  exact ⟨w ⊔ halfUnit hc, isElementSquareRoot_pMul_self hsym hc w⟩

/-- Every element of the form `w + w` in a symmetric representable `UnitIntervalPseudoMV G u` with
`u / 2 ∈ G` admits a square root. -/
theorem hasElementSquareRoot_add_self (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u))
    (h2u : ∃ c : G, 2 • c = u) (w : UnitIntervalPseudoMV G u) :
    HasElementSquareRoot (w + w) := by
  obtain ⟨c, hc⟩ := h2u
  have h2 := isElementSquareRoot_pNegR hsym hc (isElementSquareRoot_pMul_self hsym hc (pNegL w))
  rw [pNegR_pMul, pNegR_pNegL_eq] at h2
  exact ⟨_, h2⟩

end RepresentableUnitIntervalBody

end RepresentableUnitIntervalCriteria

end Papers.arxiv_2306_06114
