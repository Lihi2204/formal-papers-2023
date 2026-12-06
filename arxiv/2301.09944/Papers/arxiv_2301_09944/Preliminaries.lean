module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marzia Mazzotta, Vicent Pérez-Calabuig,
   Paola Stefanelli, "Set-theoretical solutions of the pentagon equation on Clifford
   semigroups", arXiv:2301.09944v1, https://arxiv.org/abs/2301.09944v1, DOI:
   https://doi.org/10.1007/s00233-024-10421-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import PaperLib.Algebra.HopfAlgebra.PentagonEquation.Basic
public import PaperLib.Algebra.HopfAlgebra.PentagonEquation.Group
public import PaperLib.GroupTheory.Semigroup.InverseStructure
public import PaperLib.GroupTheory.Semigroup.Stability

/-!
# Preliminaries on Clifford Semigroups and Solutions of the Pentagon Equation

This module sets up the foundational infrastructure for `arXiv:2301.09944v1` (Mazzotta,
Pérez-Calabuig, and Stefanelli, *Set-theoretical solutions of the pentagon equation on Clifford
semigroups*, Introduction and Section 1), building directly on
`PaperLib.Algebra.HopfAlgebra.PentagonEquation.Basic` and
`PaperLib.Algebra.HopfAlgebra.PentagonEquation.Group` (together with
`PaperLib.Algebra.YangBaxter.Pentagon` and `PaperLib.Algebra.YangBaxter.SetTheoretic`):

1. **Set-theoretic and linear pentagon equations**: the linear pentagon equation
   (`YangBaxter.IsLinearPentagon`), the set-theoretic pentagon equation
   (`YangBaxter.IsPentagonSolution`), Kashaev–Sergeev finite-set function-space dual linearization
   (`YangBaxter.kashaevSergeevOp`, `PaperLib.PentagonEquation.funTensorThreeEquiv`,
   `YangBaxter.IsPentagonSolution.isLinearPentagon_kashaevSergeevOp`), semigroup decomposition
   `(P1)`–`(P2)` (`YangBaxter.pentagonMap`, `PaperLib.PentagonEquation.ofMulTheta`,
   `YangBaxter.IsPentagonTheta`, `YangBaxter.isPentagonSolution_pentagonMap_iff`), solution
   isomorphisms (`YangBaxter.SolEquiv`, `PaperLib.PentagonEquation.ArePentagonIsomorphic`,
   `YangBaxter.IsPentagonThetaIso`, `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic`),
   Militaru's commuting-idempotents (`PaperLib.PentagonEquation.commutingIdempotents`,
   `PaperLib.PentagonEquation.isPentagonSolution_commutingIdempotents`) and idempotent-endomorphism
   (`PaperLib.PentagonEquation.ofIdempotentEnd`,
   `PaperLib.PentagonEquation.isPentagonTheta_ofIdempotentEnd`) families, Catino–Mazzotta–Miccoli
   group solutions (`YangBaxter.groupTheta`, `YangBaxter.thetaOneKer`,
   `PaperLib.PentagonEquation.groupPentagonEquivNormalTransversal`), and commutative/cocommutative
   solutions (`YangBaxter.IsCommutative`, `YangBaxter.IsCocommutative`,
   `YangBaxter.IsPentagonSolution.isCommutative_of_involutive`,
   `YangBaxter.IsPentagonSolution.isCocommutative_of_involutive`).
2. **Clifford natural preorder and equivalence**: on any inverse semigroup `S`, the preorder
   `cliffordLE a b` ($a a^* \le b b^*$ in `Semigroup.IdempotentPoset S`), its antisymmetric
   equivalence `Semigroup.GreenR`, the product characterization `cliffordLE_iff_exists_mul`, and
   idempotent absorption `mul_idempotent_of_cliffordLE`.
3. **Maximal subgroups and Clifford's structure theorem**:
   identification of $H_e$ on a Clifford semigroup with $\{x \in S \mid x x^* = e\}$, canonical
   fiber projection `toMaximalSubgroup`, disjoint-union decomposition, connecting homomorphisms
   `connectingHom` and functoriality, the product formula `mul_eq_connectingHom_mul`, and the
   strong semilattice converse `Semigroup.StrongSemilattice.isCliffordSemigroup_of_group`.
4. **Canonical solutions on Clifford semigroups**: the idempotent-part
   solution $\mathcal{F}(a, b) = (a b, b b^*)$ (`cliffordIdemTheta`) and constant idempotent
   solution $\mathcal{E}(a, b) = (a b, e)$ (`cliffordConstTheta`), alongside the identity solution
   $\mathcal{I}(a, b) = (a b, b)$ (`PaperLib.PentagonEquation.idTheta`).
5. **Canonical 3-element commutative Clifford monoid**: `ThreeElemClifford` ($\{1, a, b\}$
   with $a^2 = b^2 = a$ and $a b = b$), constructed via `Semigroup.StrongSemilattice` over `Bool`.

## Main declarations

- `cliffordLE`, `cliffordLE_iff`, `cliffordLE_refl`, `cliffordLE_trans`,
  `cliffordLE_of_idempotents_iff`, `cliffordLE_and_cliffordLE_iff_greenR`: Clifford preorder and
  $\mathcal{R}$-relation.
- `cliffordLE_star_left`, `cliffordLE_star_right`, `cliffordLE_iff_exists_mul`,
  `cliffordLE_mul_iff`, `mul_idempotent_of_cliffordLE`: Clifford order calculus.
- `greenH_idempotent_iff`, `toMaximalSubgroup`, `iUnion_greenH_eq_univ`, `disjoint_greenH_of_ne`,
  `existsUnique_idempotent_greenH`, `connectingHom`, `connectingHom_refl`, `connectingHom_comp`,
  `mul_eq_connectingHom_mul`: Clifford's structure theorem.
- `areSemigroupPentagonIsomorphic_iff_exists_mulEquiv_prod_map`,
  `isSemigroupPentagonIso_iff_prod_map`, `IsSemigroupPentagonIso.isSemigroupPentagon_iff`,
  `isSemigroupPentagon_idTheta`, `isSemigroupPentagon_ofIdempotentEnd`,
  `isCommutative_ofSemigroup_iff`, `isCocommutative_ofSemigroup_iff`,
  `isCocommutative_ofSemigroup_idTheta`, `IsSemigroupPentagon.theta_star_self`,
  `IsSemigroupPentagon.theta_star_mul_self_eq`,
  `IsSemigroupPentagon.theta_star_mul_self_mem_idempotents`,
  `IsSemigroupPentagon.theta_mul_star_self_eq_comp`, `IsSemigroupPentagon.theta_one`,
  `IsSemigroupPentagon.theta_mul_mem_groupKernel`, `isSemigroupPentagon_ofGroupTransversal`,
  `isSemigroupPentagon_zmod4`, `groupKernel_zmod4`: preserved `PaperLib` pentagon bridges.
- `cliffordIdemEnd`, `cliffordIdemEnd_idem`, `cliffordIdemTheta`,
  `isSemigroupPentagon_cliffordIdemTheta`, `cliffordConstEnd`, `cliffordConstTheta`,
  `isSemigroupPentagon_cliffordConstTheta`: canonical Clifford solutions.
- `threeElemFiber`, `threeElemBundle`, `ThreeElemClifford`, `instCommMonoidThreeElemClifford`,
  `isCliffordSemigroup_threeElemClifford`, `threeOne`, `threeA`, `threeB`,
  `threeElemClifford_cases`, `idempotents_threeElemClifford`: canonical 3-element commutative
  Clifford monoid $\{1, a, b\}$.

## Source correspondence

References labels in `main.tex` (`arXiv:2301.09944v1`):
- Introduction, Eq. (`vec_equa`): `YangBaxter.IsLinearPentagon`.
- Introduction, Eq. (`set_equa`): `YangBaxter.IsPentagonSolution`.
- Introduction, finite-set function-space dual linearization:
  `YangBaxter.pullbackMap`, `YangBaxter.funTensorEquiv`, `YangBaxter.kashaevSergeevOp`,
  `PaperLib.PentagonEquation.funTensorThreeEquiv`,
  `YangBaxter.IsPentagonSolution.isLinearPentagon_kashaevSergeevOp`,
  `YangBaxter.isLinearPentagon_kashaevSergeevOp_iff`.
- Section 1.1, Eq. (`leq-prod`): `cliffordLE`, `cliffordLE_and_cliffordLE_iff_greenR`,
  `cliffordLE_iff_exists_mul`, `cliffordLE_of_greenH`.
- Section 1.1, Theorem 1 and converse remark:
  `iUnion_greenH_eq_univ`, `disjoint_greenH_of_ne`, `existsUnique_idempotent_greenH`,
  `connectingHom`, `connectingHom_refl`, `connectingHom_comp`, `mul_eq_connectingHom_mul`,
  `mul_idempotent_of_cliffordLE`, `Semigroup.StrongSemilattice.isCliffordSemigroup_of_group`.
- Section 1.2, Eqs. (`P1`)–(`P2`): `YangBaxter.pentagonMap`, `PaperLib.PentagonEquation.ofMulTheta`,
  `YangBaxter.IsPentagonTheta`, `YangBaxter.isPentagonSolution_pentagonMap_iff`,
  `YangBaxter.isPentagonSolution_iff_assoc_and_theta`,
  `PaperLib.PentagonEquation.isPentagonSolution_ofMulTheta_iff`.
- Section 1.2, Definition 2: `YangBaxter.SolEquiv`,
  `PaperLib.PentagonEquation.ArePentagonIsomorphic`, `YangBaxter.IsPentagonThetaIso`,
  `PaperLib.PentagonEquation.AreSemigroupPentagonIsomorphic`,
  `areSemigroupPentagonIsomorphic_iff_exists_mulEquiv_prod_map`.
- Section 1.2, Examples 1:
  `PaperLib.PentagonEquation.commutingIdempotents`,
  `PaperLib.PentagonEquation.isPentagonSolution_commutingIdempotents`,
  `PaperLib.PentagonEquation.isCommutative_commutingIdempotents`,
  `PaperLib.PentagonEquation.isCocommutative_commutingIdempotents`,
  `PaperLib.PentagonEquation.ofIdempotentEnd`,
  `PaperLib.PentagonEquation.isPentagonTheta_ofIdempotentEnd`.
- Section 1.2, Eq. (`solu_Clifford`): `PaperLib.PentagonEquation.idTheta`,
  `PaperLib.PentagonEquation.isPentagonTheta_idTheta`, `cliffordIdemEnd`, `cliffordIdemTheta`,
  `isSemigroupPentagon_cliffordIdemTheta`, `cliffordConstEnd`, `cliffordConstTheta`,
  `isSemigroupPentagon_cliffordConstTheta`.
- Section 1.2, Definition 3 and involutive remark: `YangBaxter.IsCommutative`,
  `YangBaxter.IsCocommutative`, `YangBaxter.isCommutative_pentagonMap_iff`,
  `YangBaxter.isCocommutative_pentagonMap_iff`,
  `YangBaxter.IsPentagonSolution.isCommutative_of_involutive`,
  `YangBaxter.IsPentagonSolution.isCocommutative_of_involutive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_09944

open Semigroup YangBaxter PaperLib.PentagonEquation

/-! ### 1. Clifford Natural Preorder and Equivalence -/

section CliffordPreorder

variable {S : Type*} [InverseSemigroup S]

/-- Clifford natural preorder $a \le b \iff a a^* \le b b^*$ on an inverse semigroup `S`, extending
the Rees partial order on `IdempotentPoset S`. -/
@[nolint defsWithUnderscore]
def cliffordLE (a b : S) : Prop :=
  (⟨a * star a, InverseSemigroup.mul_star_self_mem_idempotents a⟩ : IdempotentPoset S) ≤
    ⟨b * star b, InverseSemigroup.mul_star_self_mem_idempotents b⟩

/-- Definitional unfolding of `Semigroup.cliffordLE`. -/
lemma cliffordLE_def (a b : S) :
    cliffordLE a b =
      ((⟨a * star a, InverseSemigroup.mul_star_self_mem_idempotents a⟩ : IdempotentPoset S) ≤
        ⟨b * star b, InverseSemigroup.mul_star_self_mem_idempotents b⟩) := by rfl

/-- Equational characterization of `Semigroup.cliffordLE`. -/
@[simp, grind =]
theorem cliffordLE_iff {a b : S} :
    cliffordLE a b ↔ (a * star a) * (b * star b) = a * star a :=
  IdempotentPoset.le_iff_mul_eq_left

/-- Reflexivity of `Semigroup.cliffordLE`. -/
@[refl]
theorem cliffordLE_refl (a : S) : cliffordLE a a :=
  le_rfl

/-- Transitivity of `Semigroup.cliffordLE`. -/
theorem cliffordLE_trans {a b c : S} (hab : cliffordLE a b) (hbc : cliffordLE b c) :
    cliffordLE a c :=
  le_trans hab hbc

/-- On idempotents of `S`, `cliffordLE` agrees with the Rees order on `IdempotentPoset S`. -/
theorem cliffordLE_of_idempotents_iff {e f : S}
    (he : e ∈ InverseSemigroup.idempotents S) (hf : f ∈ InverseSemigroup.idempotents S) :
    cliffordLE e f ↔ (⟨e, he⟩ : IdempotentPoset S) ≤ ⟨f, hf⟩ := by
  have he_eq : e * star e = e := by
    rw [InverseSemigroup.star_eq_self_of_mem_idempotents he,
      InverseSemigroup.mem_idempotents_iff.mp he]
  have hf_eq : f * star f = f := by
    rw [InverseSemigroup.star_eq_self_of_mem_idempotents hf,
      InverseSemigroup.mem_idempotents_iff.mp hf]
  rw [cliffordLE_iff, IdempotentPoset.le_iff_mul_eq_left, he_eq, hf_eq]

/-- Antisymmetric equivalence associated to `cliffordLE` coincides with Green's
$\mathcal{R}$-relation on `S`. -/
theorem cliffordLE_and_cliffordLE_iff_greenR {a b : S} :
    (cliffordLE a b ∧ cliffordLE b a) ↔ GreenR a b := by
  rw [cliffordLE_def, cliffordLE_def, ← le_antisymm_iff, IdempotentPoset.ext_iff,
    InverseSemigroup.greenR_iff_mul_star_eq]

/-- Characterization of `cliffordLE e a` when `e` is an idempotent of `S`. -/
theorem cliffordLE_idempotent_left_iff {e : S} (he : e ∈ InverseSemigroup.idempotents S)
    {a : S} : cliffordLE e a ↔ e * (a * star a) = e := by
  have he_eq : e * star e = e := by
    rw [InverseSemigroup.star_eq_self_of_mem_idempotents he,
      InverseSemigroup.mem_idempotents_iff.mp he]
  rw [cliffordLE_iff, he_eq]

/-- In any inverse semigroup, `cliffordLE a (b * star b)` is equivalent to `cliffordLE a b`. -/
theorem cliffordLE_mul_star_self_right (a b : S) :
    cliffordLE a (b * star b) ↔ cliffordLE a b := by
  have hb := InverseSemigroup.mul_star_self_mem_idempotents b
  have hbb : (b * star b) * star (b * star b) = b * star b := by
    rw [InverseSemigroup.star_eq_self_of_mem_idempotents hb,
      InverseSemigroup.mem_idempotents_iff.mp hb]
  rw [cliffordLE_iff, cliffordLE_iff, hbb]

/-- In any inverse semigroup, `cliffordLE (a * star a) b` is equivalent to `cliffordLE a b`. -/
theorem cliffordLE_mul_star_self_left (a b : S) :
    cliffordLE (a * star a) b ↔ cliffordLE a b := by
  have ha := InverseSemigroup.mul_star_self_mem_idempotents a
  have haa : (a * star a) * star (a * star a) = a * star a := by
    rw [InverseSemigroup.star_eq_self_of_mem_idempotents ha,
      InverseSemigroup.mem_idempotents_iff.mp ha]
  rw [cliffordLE_iff, cliffordLE_iff, haa]

end CliffordPreorder

section CliffordOrderCalculus

variable {S : Type*} [InverseSemigroup S]

/-- In a Clifford semigroup, `cliffordLE (star a) b` is equivalent to `cliffordLE a b`. -/
theorem cliffordLE_star_left (hC : IsCliffordSemigroup S) (a b : S) :
    cliffordLE (star a) b ↔ cliffordLE a b := by
  rw [cliffordLE_iff, cliffordLE_iff, star_star, ← hC.mul_star_eq_star_mul a]

/-- In a Clifford semigroup, `cliffordLE a (star b)` is equivalent to `cliffordLE a b`. -/
theorem cliffordLE_star_right (hC : IsCliffordSemigroup S) (a b : S) :
    cliffordLE a (star b) ↔ cliffordLE a b := by
  rw [cliffordLE_iff, cliffordLE_iff, star_star, ← hC.mul_star_eq_star_mul b]

/-- Product characterization of `cliffordLE` on a Clifford semigroup:
$a \le b$ if and only if $a = u b$ or $a = b u$ for some $u \in S$. -/
theorem cliffordLE_iff_exists_mul (hC : IsCliffordSemigroup S) {a b : S} :
    cliffordLE a b ↔ ∃ u : S, a = u * b ∨ a = b * u := by
  rw [cliffordLE_iff]
  constructor
  · intro h
    refine ⟨a * star b, Or.inl ?_⟩
    calc
      a = (a * star a) * a := (InverseSemigroup.mul_star_mul_self a).symm
      _ = ((a * star a) * (b * star b)) * a := by rw [h]
      _ = (a * star a) * ((b * star b) * a) := mul_assoc _ _ _
      _ = (a * star a) * (a * (b * star b)) := by
            rw [hC (b * star b) (InverseSemigroup.mul_star_self_mem_idempotents b) a]
      _ = ((a * star a) * a) * (b * star b) := (mul_assoc _ _ _).symm
      _ = a * (b * star b) := by rw [InverseSemigroup.mul_star_mul_self a]
      _ = a * (star b * b) := by rw [hC.mul_star_eq_star_mul b]
      _ = (a * star b) * b := (mul_assoc _ _ _).symm
  · rintro ⟨u, rfl | rfl⟩
    · rw [hC.mul_star_mul u b, mul_assoc,
        InverseSemigroup.mem_idempotents_iff.mp (InverseSemigroup.mul_star_self_mem_idempotents b)]
    · rw [hC.mul_star_mul b u, mul_assoc,
        InverseSemigroup.comm_of_idempotent (InverseSemigroup.mul_star_self_mem_idempotents u)
          (InverseSemigroup.mul_star_self_mem_idempotents b),
        ← mul_assoc,
        InverseSemigroup.mem_idempotents_iff.mp (InverseSemigroup.mul_star_self_mem_idempotents b)]

/-- In a Clifford semigroup, `cliffordLE a (b * c)` holds iff `cliffordLE a b` and
`cliffordLE a c`. -/
theorem cliffordLE_mul_iff (hC : IsCliffordSemigroup S) {a b c : S} :
    cliffordLE a (b * c) ↔ cliffordLE a b ∧ cliffordLE a c := by
  have hbc :
      (⟨(b * c) * star (b * c),
          InverseSemigroup.mul_star_self_mem_idempotents (b * c)⟩ : IdempotentPoset S) =
        ⟨b * star b, InverseSemigroup.mul_star_self_mem_idempotents b⟩ ⊓
          ⟨c * star c, InverseSemigroup.mul_star_self_mem_idempotents c⟩ :=
    IdempotentPoset.ext (hC.mul_star_mul b c)
  rw [cliffordLE_def, hbc, le_inf_iff]
  rfl

/-- Idempotent absorption in a Clifford semigroup: if $e \in E(S)$ and $a \le e$, then
$a e = a$ and $e a = a$. -/
theorem mul_idempotent_of_cliffordLE (hC : IsCliffordSemigroup S)
    {a e : S} (he : e ∈ InverseSemigroup.idempotents S) (hle : cliffordLE a e) :
    a * e = a ∧ e * a = a := by
  have hle' : (a * star a) * e = a * star a := by
    rwa [cliffordLE_iff, InverseSemigroup.star_eq_self_of_mem_idempotents he,
      InverseSemigroup.mem_idempotents_iff.mp he] at hle
  have hae : a * e = a := by
    calc
      a * e = (a * star a * a) * e := by rw [InverseSemigroup.mul_star_mul_self a]
      _ = (a * star a) * (a * e) := mul_assoc _ _ _
      _ = (a * star a) * (e * a) := by rw [hC e he a]
      _ = ((a * star a) * e) * a := (mul_assoc _ _ _).symm
      _ = (a * star a) * a := by rw [hle']
      _ = a := InverseSemigroup.mul_star_mul_self a
  exact ⟨hae, (hC e he a).trans hae⟩

end CliffordOrderCalculus

/-! ### 2. Maximal Subgroups and Clifford's Structure Theorem -/

section CliffordStructureTheorem

variable {S : Type*} [InverseSemigroup S]

/-- In a Clifford semigroup, Green's $\mathcal{H}$-relation to an idempotent $e \in E(S)$ is
equivalent to $x x^* = e$. -/
theorem greenH_idempotent_iff (hC : IsCliffordSemigroup S)
    (e : IdempotentPoset S) {x : S} :
    GreenH x e.val ↔ x * star x = e.val := by
  rw [InverseSemigroup.mem_maximalSubgroup_iff e.isIdempotent, ← hC.mul_star_eq_star_mul x,
    and_self]

/-- On a Clifford semigroup, the Rees order on maximal subgroups $G_e \le G_f$ agrees with
$e \le f$. -/
theorem cliffordLE_of_greenH (hC : IsCliffordSemigroup S)
    {e f : IdempotentPoset S} {a b : S} (ha : GreenH a e.val) (hb : GreenH b f.val) :
    cliffordLE a b ↔ e ≤ f := by
  have hae : a * star a = e.val := (greenH_idempotent_iff hC e).mp ha
  have hbf : b * star b = f.val := (greenH_idempotent_iff hC f).mp hb
  rw [cliffordLE_iff, hae, hbf, IdempotentPoset.le_iff_mul_eq_left]

/-- Canonical element of `InverseSemigroup.MaximalSubgroup` over $a a^*$ for any element $a$ of a
Clifford semigroup. -/
@[nolint defsWithUnderscore]
def toMaximalSubgroup (hC : IsCliffordSemigroup S) (a : S) :
    InverseSemigroup.MaximalSubgroup
      ⟨a * star a, InverseSemigroup.mul_star_self_mem_idempotents a⟩ :=
  ⟨a, (greenH_idempotent_iff hC
    ⟨a * star a, InverseSemigroup.mul_star_self_mem_idempotents a⟩).mpr rfl⟩

/-- Definitional unfolding of `toMaximalSubgroup`. -/
lemma toMaximalSubgroup_def (hC : IsCliffordSemigroup S) (a : S) :
    toMaximalSubgroup hC a =
      ⟨a, (greenH_idempotent_iff hC
        ⟨a * star a, InverseSemigroup.mul_star_self_mem_idempotents a⟩).mpr rfl⟩ := by rfl

/-- Underlying element of `toMaximalSubgroup` in `S`. -/
@[simp, grind =]
lemma coe_toMaximalSubgroup (hC : IsCliffordSemigroup S) (a : S) :
    ((toMaximalSubgroup hC a : InverseSemigroup.MaximalSubgroup
      ⟨a * star a, InverseSemigroup.mul_star_self_mem_idempotents a⟩) : S) = a := by rfl

/-- In a Clifford semigroup, the $\mathcal{H}$-classes $\{G_e\}_{e \in E(S)}$ cover `S`. -/
theorem iUnion_greenH_eq_univ (hC : IsCliffordSemigroup S) :
    (⋃ e : IdempotentPoset S, {x : S | GreenH x e.val}) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
  exact ⟨⟨x * star x, InverseSemigroup.mul_star_self_mem_idempotents x⟩,
    (greenH_idempotent_iff hC _).mpr rfl⟩

/-- Distinct idempotents of a Clifford semigroup have disjoint maximal subgroups $G_e$ and $G_f$. -/
theorem disjoint_greenH_of_ne (hC : IsCliffordSemigroup S)
    {e f : IdempotentPoset S} (hef : e ≠ f) :
    Disjoint {x : S | GreenH x e.val} {x : S | GreenH x f.val} :=
  Set.disjoint_left.mpr fun _ hxe hxf ↦ hef <| IdempotentPoset.ext <|
    ((greenH_idempotent_iff hC e).mp hxe).symm.trans ((greenH_idempotent_iff hC f).mp hxf)

/-- Every element of a Clifford semigroup belongs to $G_e$ for a unique idempotent
`e : IdempotentPoset S`. -/
theorem existsUnique_idempotent_greenH (hC : IsCliffordSemigroup S) (x : S) :
    ∃! e : IdempotentPoset S, GreenH x e.val :=
  ⟨⟨x * star x, InverseSemigroup.mul_star_self_mem_idempotents x⟩,
    (greenH_idempotent_iff hC _).mpr rfl,
    fun e he ↦ IdempotentPoset.ext ((greenH_idempotent_iff hC e).mp he).symm⟩

/-- Connecting group homomorphism $\varphi_{f, e} : G_f \to^* G_e$ ($e \le f$) given by
$\varphi_{f, e}(b) = e b$ for a Clifford semigroup `S`. -/
@[nolint defsWithUnderscore]
def connectingHom (hC : IsCliffordSemigroup S)
    {e f : IdempotentPoset S} (hef : e ≤ f) :
    InverseSemigroup.MaximalSubgroup f →* InverseSemigroup.MaximalSubgroup e where
  toFun b := ⟨e.val * (b : S), (greenH_idempotent_iff hC e).mpr (by
    rw [hC.mul_star_mul, InverseSemigroup.star_eq_self_of_mem_idempotents e.isIdempotent,
      InverseSemigroup.mem_idempotents_iff.mp e.isIdempotent, b.mul_star_coe,
      IdempotentPoset.le_iff_mul_eq_left.mp hef])⟩
  map_one' := InverseSemigroup.MaximalSubgroup.ext (by
    change e.val * ((1 : InverseSemigroup.MaximalSubgroup f) : S) =
      ((1 : InverseSemigroup.MaximalSubgroup e) : S)
    rw [InverseSemigroup.MaximalSubgroup.coe_one, InverseSemigroup.MaximalSubgroup.coe_one,
      IdempotentPoset.le_iff_mul_eq_left.mp hef])
  map_mul' a b := InverseSemigroup.MaximalSubgroup.ext (by
    change e.val * ((a * b : InverseSemigroup.MaximalSubgroup f) : S) =
      (e.val * (a : S)) * (e.val * (b : S))
    rw [InverseSemigroup.MaximalSubgroup.coe_mul]
    calc
      e.val * ((a : S) * (b : S))
          = (e.val * e.val) * ((a : S) * (b : S)) := by
              rw [InverseSemigroup.mem_idempotents_iff.mp e.isIdempotent]
      _ = e.val * (e.val * (a : S)) * (b : S) := by simp only [mul_assoc]
      _ = e.val * ((a : S) * e.val) * (b : S) := by rw [hC e.val e.isIdempotent (a : S)]
      _ = (e.val * (a : S)) * (e.val * (b : S)) := by simp only [mul_assoc])

/-- Definitional unfolding of `connectingHom`. -/
lemma connectingHom_def (hC : IsCliffordSemigroup S)
    {e f : IdempotentPoset S} (hef : e ≤ f) (b : InverseSemigroup.MaximalSubgroup f) :
    ((connectingHom hC hef b : InverseSemigroup.MaximalSubgroup e) : S) = e.val * (b : S) := by
  rfl

/-- Underlying value of `connectingHom` in `S`. -/
@[simp, grind =]
lemma coe_connectingHom (hC : IsCliffordSemigroup S)
    {e f : IdempotentPoset S} (hef : e ≤ f) (b : InverseSemigroup.MaximalSubgroup f) :
    ((connectingHom hC hef b : InverseSemigroup.MaximalSubgroup e) : S) = e.val * (b : S) := by
  rfl

/-- The connecting homomorphism at `le_refl e` is the identity on $G_e$. -/
@[simp]
theorem connectingHom_refl (hC : IsCliffordSemigroup S)
    (e : IdempotentPoset S) :
    connectingHom hC (le_refl e) = MonoidHom.id (InverseSemigroup.MaximalSubgroup e) := by
  ext b
  simp only [coe_connectingHom, MonoidHom.id_apply]
  exact b.idempotent_mul_coe

/-- Functorial composition of connecting homomorphisms along $e \le f \le g$. -/
theorem connectingHom_comp (hC : IsCliffordSemigroup S)
    {e f g : IdempotentPoset S} (hef : e ≤ f) (hfg : f ≤ g) :
    (connectingHom hC hef).comp (connectingHom hC hfg) =
      connectingHom hC (hef.trans hfg) := by
  ext b
  simp only [MonoidHom.comp_apply, coe_connectingHom, ← mul_assoc,
    IdempotentPoset.le_iff_mul_eq_left.mp hef]

/-- Product formula in a Clifford semigroup via connecting homomorphisms into $G_{e \sqcap f}$. -/
theorem mul_eq_connectingHom_mul (hC : IsCliffordSemigroup S)
    {e f : IdempotentPoset S} (a : InverseSemigroup.MaximalSubgroup e)
    (b : InverseSemigroup.MaximalSubgroup f) :
    (a : S) * (b : S) =
      ((connectingHom hC inf_le_left a * connectingHom hC inf_le_right b :
        InverseSemigroup.MaximalSubgroup (e ⊓ f)) : S) := by
  rw [InverseSemigroup.MaximalSubgroup.coe_mul, coe_connectingHom, coe_connectingHom,
    IdempotentPoset.val_inf]
  calc
    (a : S) * (b : S) = ((a : S) * e.val) * (f.val * (b : S)) := by
          rw [a.coe_mul_idempotent, b.idempotent_mul_coe]
    _ = (a : S) * (e.val * f.val) * (b : S) := by simp only [mul_assoc]
    _ = (a : S) * ((e.val * f.val) * (e.val * f.val)) * (b : S) := by
          rw [InverseSemigroup.mem_idempotents_iff.mp
            (InverseSemigroup.mul_mem_idempotents e.isIdempotent f.isIdempotent)]
    _ = ((a : S) * (e.val * f.val)) * ((e.val * f.val) * (b : S)) := by simp only [mul_assoc]
    _ = ((e.val * f.val) * (a : S)) * ((e.val * f.val) * (b : S)) := by
          rw [hC (e.val * f.val)
            (InverseSemigroup.mul_mem_idempotents e.isIdempotent f.isIdempotent) (a : S)]

end CliffordStructureTheorem

/-! ### 3. Canonical Solutions on Clifford Semigroups -/

/-- Characterization of `AreSemigroupPentagonIsomorphic` via $(\psi \times \psi) \circ s_\theta =
s_\eta \circ (\psi \times \psi)$ for a semigroup isomorphism $\psi : S \simeq_* T$. -/
theorem areSemigroupPentagonIsomorphic_iff_exists_mulEquiv_prod_map
    {S T : Type*} [Semigroup S] [Semigroup T] (θ : S → S → S) (η : T → T → T) :
    AreSemigroupPentagonIsomorphic θ η ↔
      ∃ ψ : S ≃* T,
        Prod.map ψ ψ ∘ YangBaxter.pentagonMap θ = YangBaxter.pentagonMap η ∘ Prod.map ψ ψ :=
  (areSemigroupPentagonIsomorphic_iff θ η).trans
    (exists_congr fun ψ ↦ YangBaxter.isPentagonThetaIso_iff_map_comp θ η ψ)

section PentagonEquationPreserved

/-- Recalled intertwining characterization of `YangBaxter.IsPentagonThetaIso`. -/
theorem isSemigroupPentagonIso_iff_prod_map {S T : Type*} [Semigroup S] [Semigroup T]
    (ψ : S ≃* T) (θ : S → S → S) (η : T → T → T) :
    YangBaxter.IsPentagonThetaIso θ η ψ ↔
      Prod.map ψ ψ ∘ YangBaxter.pentagonMap θ = YangBaxter.pentagonMap η ∘ Prod.map ψ ψ :=
  YangBaxter.isPentagonThetaIso_iff_map_comp θ η ψ

/-- Recalled transport of `YangBaxter.IsPentagonTheta` along `YangBaxter.IsPentagonThetaIso`. -/
theorem IsSemigroupPentagonIso.isSemigroupPentagon_iff {S T : Type*} [Semigroup S] [Semigroup T]
    {ψ : S ≃* T} {θ : S → S → S} {η : T → T → T}
    (hψ : YangBaxter.IsPentagonThetaIso θ η ψ) :
    YangBaxter.IsPentagonTheta θ ↔ YangBaxter.IsPentagonTheta η :=
  hψ.isPentagonTheta_iff

/-- Recalled pentagon property of `PaperLib.PentagonEquation.idTheta`. -/
theorem isSemigroupPentagon_idTheta {S : Type*} [Semigroup S] :
    YangBaxter.IsPentagonTheta (PaperLib.PentagonEquation.idTheta S) :=
  PaperLib.PentagonEquation.isPentagonTheta_idTheta

/-- Recalled pentagon property of `PaperLib.PentagonEquation.ofIdempotentEnd`. -/
theorem isSemigroupPentagon_ofIdempotentEnd {S : Type*} [Semigroup S]
    {γ : S →ₙ* S} (hγ : ∀ x : S, γ (γ x) = γ x) :
    YangBaxter.IsPentagonTheta (PaperLib.PentagonEquation.ofIdempotentEnd γ) :=
  PaperLib.PentagonEquation.isPentagonTheta_ofIdempotentEnd hγ

/-- Recalled characterization of commutativity on `YangBaxter.pentagonMap θ`. -/
theorem isCommutative_ofSemigroup_iff {S : Type*} [Semigroup S] (θ : S → S → S) :
    YangBaxter.IsCommutative (YangBaxter.pentagonMap θ) ↔
      (∀ a b c : S, a * c * b = a * b * c) ∧ (∀ a b : S, θ a = θ (a * b)) :=
  YangBaxter.isCommutative_pentagonMap_iff θ

/-- Recalled characterization of cocommutativity on `YangBaxter.pentagonMap θ`. -/
theorem isCocommutative_ofSemigroup_iff {S : Type*} [Semigroup S] (θ : S → S → S) :
    YangBaxter.IsCocommutative (YangBaxter.pentagonMap θ) ↔
      (∀ a b c : S, a * θ b c = a * c) ∧ (∀ a b c : S, θ a (θ b c) = θ b (θ a c)) := by
  rw [YangBaxter.isCocommutative_pentagonMap_iff]
  simp only [funext_iff, Function.comp_apply]

/-- Recalled cocommutativity of `YangBaxter.pentagonMap (PaperLib.PentagonEquation.idTheta S)`.
-/
theorem isCocommutative_ofSemigroup_idTheta {S : Type*} [Semigroup S] :
    YangBaxter.IsCocommutative (YangBaxter.pentagonMap (PaperLib.PentagonEquation.idTheta S)) :=
  PaperLib.PentagonEquation.isCocommutative_pentagonMap_idTheta

/-- Recalled inverse-semigroup pentagon identity $\theta_a(a^*) = (\theta_{a a^*}(a))^*$. -/
theorem IsSemigroupPentagon.theta_star_self {S : Type*} [InverseSemigroup S] {θ : S → S → S}
    (hθ : YangBaxter.IsPentagonTheta θ) (a : S) :
    θ a (star a) = star (θ (a * star a) a) :=
  PaperLib.PentagonEquation.theta_star_self hθ a

/-- Recalled inverse-semigroup identity
$\theta_a(a^* a) = \theta_a(a^*) (\theta_a(a^*))^*$. -/
theorem IsSemigroupPentagon.theta_star_mul_self_eq {S : Type*} [InverseSemigroup S]
    {θ : S → S → S} (hθ : YangBaxter.IsPentagonTheta θ) (a : S) :
    θ a (star a * a) = θ a (star a) * star (θ a (star a)) :=
  PaperLib.PentagonEquation.theta_star_mul_self_eq hθ a

/-- Recalled idempotence $\theta_a(a^* a) \in E(S)$ on an inverse semigroup. -/
theorem IsSemigroupPentagon.theta_star_mul_self_mem_idempotents
    {S : Type*} [InverseSemigroup S] {θ : S → S → S}
    (hθ : YangBaxter.IsPentagonTheta θ) (a : S) :
    θ a (star a * a) ∈ InverseSemigroup.idempotents S :=
  PaperLib.PentagonEquation.theta_star_mul_self_mem_idempotents hθ a

/-- Recalled composition identity $\theta_{a a^*} = \theta_{\theta_{a^*}(a a^*)} \circ \theta_{a^*}$
on an inverse semigroup. -/
theorem IsSemigroupPentagon.theta_mul_star_self_eq_comp {S : Type*} [InverseSemigroup S]
    {θ : S → S → S} (hθ : YangBaxter.IsPentagonTheta θ) (a : S) :
    θ (a * star a) = θ (θ (star a) (a * star a)) ∘ θ (star a) :=
  PaperLib.PentagonEquation.theta_mul_star_self_eq_comp hθ a

/-- Recalled group pentagon identity $\theta_a(1) = 1$. -/
theorem IsSemigroupPentagon.theta_one {G : Type*} [Group G] {θ : G → G → G}
    (hθ : YangBaxter.IsPentagonTheta θ) (a : G) : θ a 1 = 1 :=
  hθ.apply_one a

/-- Recalled right kernel invariance $\theta_{a k} = \theta_a$ on a group. -/
theorem IsSemigroupPentagon.theta_mul_mem_groupKernel {G : Type*} [Group G] {θ : G → G → G}
    (hθ : YangBaxter.IsPentagonTheta θ) (a : G) {k : G}
    (hk : k ∈ YangBaxter.thetaOneKer hθ) : θ (a * k) = θ a :=
  PaperLib.PentagonEquation.theta_mul_mem_thetaOneKer hθ a hk

/-- Recalled Catino–Mazzotta–Miccoli left-coset transversal solution on a group. -/
theorem isSemigroupPentagon_ofGroupTransversal {G : Type*} [Group G]
    {K : Subgroup G} [K.Normal] {μ : G → G}
    (hμ : PaperLib.PentagonEquation.IsGroupTransversal K μ) :
    YangBaxter.IsPentagonTheta (YangBaxter.groupTheta μ) :=
  PaperLib.PentagonEquation.isPentagonTheta_groupTheta_of_isGroupTransversal hμ

/-- Recalled $\mathbb{Z}/4\mathbb{Z}$ transversal pentagon solution. -/
theorem isSemigroupPentagon_zmod4 :
    YangBaxter.IsPentagonTheta
      (YangBaxter.groupTheta PaperLib.PentagonEquation.zmod4Transversal) :=
  PaperLib.PentagonEquation.isPentagonTheta_zmod4

/-- Recalled kernel identification for the $\mathbb{Z}/4\mathbb{Z}$ transversal pentagon
solution. -/
theorem groupKernel_zmod4 :
    YangBaxter.thetaOneKer PaperLib.PentagonEquation.isPentagonTheta_zmod4 =
      PaperLib.PentagonEquation.zmod4EvenSubgroup :=
  PaperLib.PentagonEquation.thetaOneKer_zmod4

end PentagonEquationPreserved

section CliffordCanonicalSolutions

/-- Semigroup endomorphism $b \mapsto b b^*$ on a Clifford semigroup `S`. -/
@[nolint defsWithUnderscore]
def cliffordIdemEnd {S : Type*} [InverseSemigroup S] (hC : Semigroup.IsCliffordSemigroup S) :
    S →ₙ* S where
  toFun b := b * star b
  map_mul' a b := hC.mul_star_mul a b

/-- Definitional unfolding of `cliffordIdemEnd`. -/
lemma cliffordIdemEnd_def {S : Type*} [InverseSemigroup S]
    (hC : Semigroup.IsCliffordSemigroup S) (b : S) :
    cliffordIdemEnd hC b = b * star b := by rfl

/-- Evaluation of `cliffordIdemEnd`. -/
@[simp, grind =]
lemma cliffordIdemEnd_apply {S : Type*} [InverseSemigroup S]
    (hC : Semigroup.IsCliffordSemigroup S) (b : S) :
    cliffordIdemEnd hC b = b * star b := by rfl

/-- The endomorphism `cliffordIdemEnd hC` is idempotent. -/
theorem cliffordIdemEnd_idem {S : Type*} [InverseSemigroup S]
    (hC : Semigroup.IsCliffordSemigroup S) (b : S) :
    cliffordIdemEnd hC (cliffordIdemEnd hC b) = cliffordIdemEnd hC b := by
  have hb := InverseSemigroup.mul_star_self_mem_idempotents b
  simp only [cliffordIdemEnd_apply,
    InverseSemigroup.star_eq_self_of_mem_idempotents hb,
    InverseSemigroup.mem_idempotents_iff.mp hb]

/-- The family $\theta_a(b) = b b^*$ corresponding to $\mathcal{F}(a, b) = (a b, b b^{-1})$
(`solu_Clifford`). -/
@[nolint defsWithUnderscore]
def cliffordIdemTheta (S : Type*) [InverseSemigroup S] : S → S → S := fun _ b ↦ b * star b

/-- Definitional unfolding of `cliffordIdemTheta`. -/
lemma cliffordIdemTheta_def (S : Type*) [InverseSemigroup S] :
    cliffordIdemTheta S = fun _ b ↦ b * star b := by rfl

/-- Evaluation of `cliffordIdemTheta`. -/
@[simp, grind =]
lemma cliffordIdemTheta_apply {S : Type*} [InverseSemigroup S] (a b : S) :
    cliffordIdemTheta S a b = b * star b := by rfl

/-- On any Clifford semigroup, `cliffordIdemTheta S` satisfies `YangBaxter.IsPentagonTheta`. -/
theorem isSemigroupPentagon_cliffordIdemTheta {S : Type*} [InverseSemigroup S]
    (hC : Semigroup.IsCliffordSemigroup S) :
    YangBaxter.IsPentagonTheta (cliffordIdemTheta S) := by
  rw [show cliffordIdemTheta S = ofIdempotentEnd (cliffordIdemEnd hC) from
    funext fun _ ↦ funext fun _ ↦ (ofIdempotentEnd_apply (cliffordIdemEnd hC) _ _).symm]
  exact isPentagonTheta_ofIdempotentEnd (cliffordIdemEnd_idem hC)

/-- Constant semigroup endomorphism $b \mapsto e$ induced by an idempotent $e \in E(S)$. -/
@[nolint defsWithUnderscore]
def cliffordConstEnd {S : Type*} [Semigroup S] {e : S} (he : IsIdempotentElem e) :
    S →ₙ* S where
  toFun _ := e
  map_mul' _ _ := he.eq.symm

/-- Definitional unfolding of `cliffordConstEnd`. -/
lemma cliffordConstEnd_def {S : Type*} [Semigroup S] {e : S} (he : IsIdempotentElem e)
    (b : S) : cliffordConstEnd he b = e := by rfl

/-- Evaluation of `cliffordConstEnd`. -/
@[simp, grind =]
lemma cliffordConstEnd_apply {S : Type*} [Semigroup S] {e : S} (he : IsIdempotentElem e)
    (b : S) : cliffordConstEnd he b = e := by rfl

/-- The constant family $\theta_a(b) = e$ corresponding to $\mathcal{E}(a, b) = (a b, e)$
(`solu_Clifford`). -/
@[nolint defsWithUnderscore]
def cliffordConstTheta {S : Type*} (e : S) : S → S → S := fun _ _ ↦ e

/-- Definitional unfolding of `cliffordConstTheta`. -/
lemma cliffordConstTheta_def {S : Type*} (e : S) : cliffordConstTheta e = fun _ _ ↦ e := by rfl

/-- Evaluation of `cliffordConstTheta`. -/
@[simp, grind =]
lemma cliffordConstTheta_apply {S : Type*} (e a b : S) :
    cliffordConstTheta e a b = e := by rfl

/-- For any idempotent $e \in E(S)$, `cliffordConstTheta e` satisfies `YangBaxter.IsPentagonTheta`.
-/
theorem isSemigroupPentagon_cliffordConstTheta {S : Type*} [Semigroup S] {e : S}
    (he : e ∈ InverseSemigroup.idempotents S) :
    YangBaxter.IsPentagonTheta (cliffordConstTheta e) := by
  rw [show cliffordConstTheta e = ofIdempotentEnd (cliffordConstEnd he) from
    funext fun _ ↦ funext fun _ ↦ (ofIdempotentEnd_apply (cliffordConstEnd he) _ _).symm]
  exact isPentagonTheta_ofIdempotentEnd (γ := cliffordConstEnd he) fun _ ↦ rfl

end CliffordCanonicalSolutions

/-! ### 4. Canonical 3-Element Commutative Clifford Monoid $\{1, a, b\}$ -/

/-- Fiber type family over `Bool`: `Multiplicative (ZMod 2)` at `false` and `Unit` at `true`. -/
@[nolint defsWithUnderscore]
abbrev threeElemFiber : Bool → Type
  | false => Multiplicative (ZMod 2)
  | true => Unit

/-- Canonical commutative group structure on each fiber `threeElemFiber b`. -/
@[nolint defsWithUnderscore]
instance instCommGroupThreeElemFiber (b : Bool) : CommGroup (threeElemFiber b) :=
  match b with
  | false => inferInstanceAs (CommGroup (Multiplicative (ZMod 2)))
  | true =>
    { mul := fun _ _ ↦ ()
      mul_assoc := fun _ _ _ ↦ rfl
      one := ()
      one_mul := fun _ ↦ rfl
      mul_one := fun _ ↦ rfl
      inv := fun _ ↦ ()
      inv_mul_cancel := fun _ ↦ rfl
      mul_comm := fun _ _ ↦ rfl }

/-- Strong semilattice bundle over `Bool` with connecting map sending `()` to `1` along
`false ≤ true`. -/
@[expose, nolint defsWithUnderscore]
def threeElemBundle : StrongSemilatticeBundle Bool threeElemFiber where
  map
    | false, false, _ => MulHom.id (threeElemFiber false)
    | true, true, _ => MulHom.id (threeElemFiber true)
    | true, false, _ =>
        { toFun := fun _ ↦ (1 : threeElemFiber false)
          map_mul' := fun _ _ ↦ (mul_one (1 : threeElemFiber false)).symm }
    | false, true, h => False.elim (Bool.false_ne_true (le_antisymm (Bool.false_le true) h))
  map_refl b _ := by cases b <;> rfl
  map_comp a b c h₁ _ _ := by
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact False.elim (absurd h₁ (by decide))

/-- Canonical 3-element commutative Clifford monoid $\{1, a, b\}$ with $a^2 = b^2 = a$ and
$a b = b$, constructed via `Semigroup.StrongSemilattice`. -/
@[nolint defsWithUnderscore]
abbrev ThreeElemClifford : Type := StrongSemilattice threeElemBundle.toGroupInverse

/-- Identity element `1` of `ThreeElemClifford` (lying in the `true` fiber). -/
@[expose, nolint defsWithUnderscore]
def threeOne : ThreeElemClifford := ⟨true, ⟨()⟩⟩

/-- Idempotent element `a` of `ThreeElemClifford` (identity of the `false` fiber). -/
@[expose, nolint defsWithUnderscore]
def threeA : ThreeElemClifford := ⟨false, ⟨Multiplicative.ofAdd (0 : ZMod 2)⟩⟩

/-- Order-2 element `b` of `ThreeElemClifford` (generator of the `false` fiber). -/
@[expose, nolint defsWithUnderscore]
def threeB : ThreeElemClifford := ⟨false, ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩⟩

/-- Exhaustive case split on `ThreeElemClifford`: every element is `threeOne`, `threeA`, or
`threeB`. -/
theorem threeElemClifford_cases (x : ThreeElemClifford) :
    x = threeOne ∨ x = threeA ∨ x = threeB := by
  rcases x with ⟨b, ⟨v⟩⟩
  cases b with
  | true =>
    rcases v with ⟨⟩
    exact Or.inl rfl
  | false =>
    have hv : Multiplicative.toAdd v = (0 : ZMod 2) ∨ Multiplicative.toAdd v = (1 : ZMod 2) := by
      have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      exact h (Multiplicative.toAdd v)
    rcases hv with h0 | h1
    · exact Or.inr (Or.inl (StrongSemilattice.mk_inj_iff.mpr
        (GroupAsInverseSemigroup.ext (Multiplicative.toAdd.injective h0))))
    · exact Or.inr (Or.inr (StrongSemilattice.mk_inj_iff.mpr
        (GroupAsInverseSemigroup.ext (Multiplicative.toAdd.injective h1))))

/-- `threeOne` is distinct from `threeA`. -/
theorem threeOne_ne_threeA : threeOne ≠ threeA :=
  fun h ↦ Bool.false_ne_true (congrArg StrongSemilattice.idx h).symm

/-- `threeOne` is distinct from `threeB`. -/
theorem threeOne_ne_threeB : threeOne ≠ threeB :=
  fun h ↦ Bool.false_ne_true (congrArg StrongSemilattice.idx h).symm

/-- `threeA` is distinct from `threeB`. -/
theorem threeA_ne_threeB : threeA ≠ threeB := fun h ↦ by
  have hval := congrArg (fun x : GroupAsInverseSemigroup (threeElemFiber false) ↦
    Multiplicative.toAdd x.val) (StrongSemilattice.mk_inj_iff (B := threeElemBundle.toGroupInverse)
      |>.mp h)
  exact absurd hval (by decide)

/-- `threeOne` is a left identity in `ThreeElemClifford`. -/
@[simp]
theorem threeOne_mul (x : ThreeElemClifford) : threeOne * x = x := by
  rcases threeElemClifford_cases x with rfl | rfl | rfl
  · rfl
  · exact StrongSemilattice.mul_of_le (B := threeElemBundle.toGroupInverse)
      (show (false : Bool) ≤ true by decide) ⟨()⟩ ⟨Multiplicative.ofAdd (0 : ZMod 2)⟩
  · exact StrongSemilattice.mul_of_le (B := threeElemBundle.toGroupInverse)
      (show (false : Bool) ≤ true by decide) ⟨()⟩ ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩

/-- `threeOne` is a right identity in `ThreeElemClifford`. -/
@[simp]
theorem mul_threeOne (x : ThreeElemClifford) : x * threeOne = x := by
  rcases threeElemClifford_cases x with rfl | rfl | rfl
  · rfl
  · exact StrongSemilattice.mul_of_ge (B := threeElemBundle.toGroupInverse)
      (show (false : Bool) ≤ true by decide) ⟨Multiplicative.ofAdd (0 : ZMod 2)⟩ ⟨()⟩
  · exact StrongSemilattice.mul_of_ge (B := threeElemBundle.toGroupInverse)
      (show (false : Bool) ≤ true by decide) ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩ ⟨()⟩

/-- Multiplication relation $a^2 = a$ in `ThreeElemClifford`. -/
@[simp]
theorem threeA_mul_threeA : threeA * threeA = threeA := by
  refine (StrongSemilattice.mk_mul_mk (B := threeElemBundle.toGroupInverse) (α := false)
    ⟨Multiplicative.ofAdd (0 : ZMod 2)⟩ ⟨Multiplicative.ofAdd (0 : ZMod 2)⟩).trans ?_
  exact StrongSemilattice.mk_inj_iff.mpr (GroupAsInverseSemigroup.ext
    (Multiplicative.toAdd.injective (by decide)))

/-- Multiplication relation $b^2 = a$ in `ThreeElemClifford`. -/
@[simp]
theorem threeB_mul_threeB : threeB * threeB = threeA := by
  refine (StrongSemilattice.mk_mul_mk (B := threeElemBundle.toGroupInverse) (α := false)
    ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩ ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩).trans ?_
  exact StrongSemilattice.mk_inj_iff.mpr (GroupAsInverseSemigroup.ext
    (Multiplicative.toAdd.injective (by decide)))

/-- Multiplication relation $a b = b$ in `ThreeElemClifford`. -/
@[simp]
theorem threeA_mul_threeB : threeA * threeB = threeB := by
  refine (StrongSemilattice.mk_mul_mk (B := threeElemBundle.toGroupInverse) (α := false)
    ⟨Multiplicative.ofAdd (0 : ZMod 2)⟩ ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩).trans ?_
  exact StrongSemilattice.mk_inj_iff.mpr (GroupAsInverseSemigroup.ext
    (Multiplicative.toAdd.injective (by decide)))

/-- Multiplication relation $b a = b$ in `ThreeElemClifford`. -/
@[simp]
theorem threeB_mul_threeA : threeB * threeA = threeB := by
  refine (StrongSemilattice.mk_mul_mk (B := threeElemBundle.toGroupInverse) (α := false)
    ⟨Multiplicative.ofAdd (1 : ZMod 2)⟩ ⟨Multiplicative.ofAdd (0 : ZMod 2)⟩).trans ?_
  exact StrongSemilattice.mk_inj_iff.mpr (GroupAsInverseSemigroup.ext
    (Multiplicative.toAdd.injective (by decide)))

/-- Involution on `threeOne` fixes `threeOne`. -/
@[simp]
theorem star_threeOne : star threeOne = threeOne := by rfl

/-- Involution on `threeA` fixes `threeA`. -/
@[simp]
theorem star_threeA : star threeA = threeA := by rfl

/-- Involution on `threeB` fixes `threeB`. -/
@[simp]
theorem star_threeB : star threeB = threeB := by
  change (⟨false, star (⟨Multiplicative.ofAdd (1 : ZMod 2)⟩ :
    GroupAsInverseSemigroup (threeElemFiber false))⟩ : ThreeElemClifford) = threeB
  exact StrongSemilattice.mk_inj_iff.mpr (GroupAsInverseSemigroup.ext
    (Multiplicative.toAdd.injective (by decide)))

/-- Commutative monoid instance on `ThreeElemClifford` with identity `threeOne`. -/
@[nolint defsWithUnderscore]
instance instCommMonoidThreeElemClifford : CommMonoid ThreeElemClifford where
  mul := (· * ·)
  mul_assoc := mul_assoc
  one := threeOne
  one_mul := threeOne_mul
  mul_one := mul_threeOne
  mul_comm x y := by
    rcases threeElemClifford_cases x with rfl | rfl | rfl <;>
      rcases threeElemClifford_cases y with rfl | rfl | rfl <;>
      simp only [threeOne_mul, mul_threeOne, threeA_mul_threeB, threeB_mul_threeA]

/-- `ThreeElemClifford` is a Clifford semigroup. -/
theorem isCliffordSemigroup_threeElemClifford : IsCliffordSemigroup ThreeElemClifford :=
  StrongSemilattice.isCliffordSemigroup_of_group threeElemBundle

/-- The idempotents of `ThreeElemClifford` are precisely `{threeOne, threeA}`. -/
theorem idempotents_threeElemClifford :
    InverseSemigroup.idempotents ThreeElemClifford = {threeOne, threeA} := by
  ext x
  rcases threeElemClifford_cases x with rfl | rfl | rfl
  · simp only [InverseSemigroup.mem_idempotents_iff, threeOne_mul, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_or]
  · simp only [InverseSemigroup.mem_idempotents_iff, threeA_mul_threeA, Set.mem_insert_iff,
      Set.mem_singleton_iff, or_true]
  · simp only [InverseSemigroup.mem_idempotents_iff, threeB_mul_threeB,
      Set.mem_insert_iff, Set.mem_singleton_iff, threeOne_ne_threeB.symm, threeA_ne_threeB.symm,
      or_self, iff_false]
    exact threeA_ne_threeB

end Papers.arxiv_2301_09944
