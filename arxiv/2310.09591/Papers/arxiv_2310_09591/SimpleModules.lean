module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Dimitrov, Charles Paquette, David
   Wehlau, Tianyuan Xu, "Idempotents in the group algebra of the infinite dihedral group",
   arXiv:2310.09591, https://arxiv.org/abs/2310.09591. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2310_09591.MatrixEmbedding
public import TauCeti.RingTheory.Idempotents.Projective

import PaperLib.RingTheory.Idempotents.Equivalence
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Principal Right Ideals and One-Dimensional Simple Modules of the Infinite Dihedral Group Algebra

This module develops idempotent-generated principal right ideals $x R$ and the four one-dimensional
simple right modules $S_{\mu, \nu}$ of $R = K[D_\infty]$ (`MonoidAlgebra K (DihedralGroup 0)`):

1. **Principal right ideals (`dihedRightIdeal`)**: `K[DihedralGroup 0]ᵐᵒᵖ`-span of `{x}`, linear
   equivalence with `Ideal.span {MulOpposite.op x}` (`dihedRightIdealEquivOpSpan`), finite
   generation (`instModuleFiniteDihedRightIdeal`), projectivity (`projective_dihedRightIdeal`),
   indecomposability (`isIndecomposableModule_dihedRightIdeal_iff`), conjugacy isomorphism
   (`nonempty_dihedRightIdeal_linearEquiv_of_isConj`), and infinite $K$-dimensionality of
   $e R, (1 - e) R, e' R, (1 - e') R$.
2. **Hom evaluation and simple modules (`DihedSimpleMod`)**: $\mathrm{Hom}_R(x R, M) \simeq_K
   \{m \in M \mid m \cdot x = m\}$ (`dihedFixedSubmodule`, `dihedRightIdealHomEquiv`), sign
   characters $\chi_{\mu, \nu}$ (`dihedSignChar`), and one-dimensional simple right modules
   $S_{\mu, \nu}$ (`DihedSimpleMod`, `finrank_dihedSimpleMod`, `instIsSimpleModuleDihedSimpleMod`).
3. **Pairwise non-isomorphism and non-conjugacy**: vanishing (`Subsingleton`) and nontriviality
   (`≃ₗ[K] K`, `Nontrivial`) of $\mathrm{Hom}_R(x R, S_{\mu, \nu})$ for
   $x \in \{e, 1 - e, e', 1 - e'\}$, yielding all six pairwise non-isomorphisms among
   $e R, (1 - e) R, e' R, (1 - e') R$ and all six pairwise non-conjugacies among
   $e, 1 - e, e', 1 - e'$.
4. **Complementary decompositions**: $x R \oplus (1 - x) R = R$
   (`isCompl_dihedRightIdeal_one_sub`, `dihedRightIdealProdEquivSelf`) and the isomorphism
   $(e R \times (1 - e) R) \simeq (e' R \times (1 - e') R)$ (`dihedRightIdealDecompositionEquiv`).

## Main declarations

* `MonoidAlgebra.dihedRightIdeal`, `MonoidAlgebra.dihedRightIdealEquivOpSpan`,
  `MonoidAlgebra.instModuleFiniteDihedRightIdeal`, `MonoidAlgebra.projective_dihedRightIdeal`,
  `MonoidAlgebra.isIndecomposableModule_dihedRightIdeal_iff`,
  `MonoidAlgebra.nonempty_dihedRightIdeal_linearEquiv_of_isConj`.
* `MonoidAlgebra.not_moduleFinite_dihedRightIdeal_dihedIdemE`,
  `MonoidAlgebra.not_moduleFinite_dihedRightIdeal_one_sub_dihedIdemE`,
  `MonoidAlgebra.not_moduleFinite_dihedRightIdeal_dihedIdemE'`,
  `MonoidAlgebra.not_moduleFinite_dihedRightIdeal_one_sub_dihedIdemE'`.
* `MonoidAlgebra.dihedFixedSubmodule`, `MonoidAlgebra.dihedRightIdealHomEquiv`,
  `MonoidAlgebra.dihedSignChar`, `MonoidAlgebra.DihedSimpleMod`,
  `MonoidAlgebra.DihedSimpleMod.equivBase`, `MonoidAlgebra.finrank_dihedSimpleMod`,
  `MonoidAlgebra.instIsSimpleModuleDihedSimpleMod`.
* `MonoidAlgebra.subsingleton_hom_dihedIdemE`, `MonoidAlgebra.nontrivial_hom_dihedIdemE`,
  `MonoidAlgebra.subsingleton_hom_one_sub_dihedIdemE`,
  `MonoidAlgebra.nontrivial_hom_one_sub_dihedIdemE`,
  `MonoidAlgebra.subsingleton_hom_dihedIdemE'`, `MonoidAlgebra.nontrivial_hom_dihedIdemE'`,
  `MonoidAlgebra.subsingleton_hom_one_sub_dihedIdemE'`,
  `MonoidAlgebra.nontrivial_hom_one_sub_dihedIdemE'`.
* `MonoidAlgebra.isEmpty_dihedRightIdeal_equiv_dihedIdemE_one_sub`,
  `MonoidAlgebra.isEmpty_dihedRightIdeal_equiv_dihedIdemE_dihedIdemE'`,
  `MonoidAlgebra.isEmpty_dihedRightIdeal_equiv_dihedIdemE_one_sub_dihedIdemE'`,
  `MonoidAlgebra.isEmpty_dihedRightIdeal_equiv_one_sub_dihedIdemE_dihedIdemE'`,
  `MonoidAlgebra.isEmpty_dihedRightIdeal_equiv_one_sub_dihedIdemE_one_sub_dihedIdemE'`,
  `MonoidAlgebra.isEmpty_dihedRightIdeal_equiv_dihedIdemE'_one_sub`.
* `MonoidAlgebra.not_isConj_dihedIdemE_one_sub`, `MonoidAlgebra.not_isConj_dihedIdemE_dihedIdemE'`,
  `MonoidAlgebra.not_isConj_dihedIdemE_one_sub_dihedIdemE'`,
  `MonoidAlgebra.not_isConj_one_sub_dihedIdemE_dihedIdemE'`,
  `MonoidAlgebra.not_isConj_one_sub_dihedIdemE_one_sub_dihedIdemE'`,
  `MonoidAlgebra.not_isConj_dihedIdemE'_one_sub`.
* `MonoidAlgebra.isCompl_dihedRightIdeal_one_sub`, `MonoidAlgebra.dihedRightIdealProdEquivSelf`,
  `MonoidAlgebra.sup_dihedRightIdeal_dihedIdemE_eq_dihedIdemE'`,
  `MonoidAlgebra.dihedRightIdealDecompositionEquiv`.

## Source correspondence

Corresponds to `inv.tex`:
* Section 1 (lines 178-184): `MonoidAlgebra.dihedRightIdeal`,
  `MonoidAlgebra.projective_dihedRightIdeal`,
  `MonoidAlgebra.nonempty_dihedRightIdeal_linearEquiv_of_isConj`,
  `MonoidAlgebra.not_moduleFinite_dihedRightIdeal_dihedIdemE`.
* Section 2 (`\label{noniso}`, lines 251-266): `MonoidAlgebra.DihedSimpleMod`,
  `MonoidAlgebra.instIsSimpleModuleDihedSimpleMod`, `MonoidAlgebra.dihedRightIdealHomEquiv`,
  `MonoidAlgebra.subsingleton_hom_dihedIdemE`,
  `MonoidAlgebra.subsingleton_hom_one_sub_dihedIdemE`,
  `MonoidAlgebra.subsingleton_hom_dihedIdemE'`,
  `MonoidAlgebra.subsingleton_hom_one_sub_dihedIdemE'`,
  `MonoidAlgebra.isEmpty_dihedRightIdeal_equiv_dihedIdemE_one_sub`,
  `MonoidAlgebra.isEmpty_dihedRightIdeal_equiv_dihedIdemE_dihedIdemE'`,
  `MonoidAlgebra.isEmpty_dihedRightIdeal_equiv_dihedIdemE_one_sub_dihedIdemE'`,
  `MonoidAlgebra.isEmpty_dihedRightIdeal_equiv_one_sub_dihedIdemE_dihedIdemE'`,
  `MonoidAlgebra.isEmpty_dihedRightIdeal_equiv_one_sub_dihedIdemE_one_sub_dihedIdemE'`,
  `MonoidAlgebra.isEmpty_dihedRightIdeal_equiv_dihedIdemE'_one_sub`.
* Section 2 (`\label{noKrullSchmidt}`, lines 268-272):
  `MonoidAlgebra.isCompl_dihedRightIdeal_one_sub`, `MonoidAlgebra.dihedRightIdealProdEquivSelf`,
  `MonoidAlgebra.sup_dihedRightIdeal_dihedIdemE_eq_dihedIdemE'`,
  `MonoidAlgebra.dihedRightIdealDecompositionEquiv`.
* Section 3 (lines 472-474): `MonoidAlgebra.not_isConj_dihedIdemE_one_sub`,
  `MonoidAlgebra.not_isConj_dihedIdemE_dihedIdemE'`,
  `MonoidAlgebra.not_isConj_dihedIdemE_one_sub_dihedIdemE'`,
  `MonoidAlgebra.not_isConj_one_sub_dihedIdemE_dihedIdemE'`,
  `MonoidAlgebra.not_isConj_one_sub_dihedIdemE_one_sub_dihedIdemE'`,
  `MonoidAlgebra.not_isConj_dihedIdemE'_one_sub`.
-/

public section

open scoped MonoidAlgebra

namespace Papers.arxiv_2310_09591

namespace MonoidAlgebra

open _root_.MonoidAlgebra

/-! ### Principal right ideals $x R$ -/

section RightIdealsSemiring

variable {K : Type*} [Semiring K]

/-- Principal right ideal $x R$ generated by $x \in K[D_\infty]$ over `K[DihedralGroup 0]ᵐᵒᵖ`. -/
noncomputable def dihedRightIdeal (x : K[DihedralGroup 0]) :
    Submodule K[DihedralGroup 0]ᵐᵒᵖ K[DihedralGroup 0] :=
  Submodule.span K[DihedralGroup 0]ᵐᵒᵖ ({x} : Set K[DihedralGroup 0])

/-- Unfolding of `dihedRightIdeal x` as the `K[DihedralGroup 0]ᵐᵒᵖ`-span of `{x}`. -/
theorem dihedRightIdeal_def (x : K[DihedralGroup 0]) :
    dihedRightIdeal x = Submodule.span K[DihedralGroup 0]ᵐᵒᵖ ({x} : Set K[DihedralGroup 0]) :=
  (rfl)

@[simp, grind =]
theorem mem_dihedRightIdeal_iff {x y : K[DihedralGroup 0]} :
    y ∈ dihedRightIdeal x ↔ ∃ r : K[DihedralGroup 0], x * r = y := by
  rw [dihedRightIdeal_def, Submodule.mem_span_singleton]
  exact MulOpposite.opEquiv.symm.exists_congr_left

/-- Every element `x` of $K[D_\infty]$ belongs to `dihedRightIdeal x`. -/
theorem self_mem_dihedRightIdeal (x : K[DihedralGroup 0]) : x ∈ dihedRightIdeal x :=
  mem_dihedRightIdeal_iff.mpr ⟨1, mul_one x⟩

/-- For an idempotent `x` in $K[D_\infty]$, `y ∈ dihedRightIdeal x` iff `x * y = y`. -/
theorem mem_dihedRightIdeal_iff_mul_eq_self {x y : K[DihedralGroup 0]}
    (hx : IsIdempotentElem x) : y ∈ dihedRightIdeal x ↔ x * y = y := by
  rw [mem_dihedRightIdeal_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ by rw [← hr, ← mul_assoc, hx.eq], fun hy ↦ ⟨y, hy⟩⟩

/-- Canonical right $K[D_\infty]$-linear equivalence between `dihedRightIdeal x` and
`Ideal.span {MulOpposite.op x}` in $K[D_\infty]^{\mathrm{op}}$, given by `MulOpposite.op`. -/
noncomputable def dihedRightIdealEquivOpSpan (x : K[DihedralGroup 0]) :
    ↥(dihedRightIdeal x) ≃ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      (Ideal.span {MulOpposite.op x} : Ideal K[DihedralGroup 0]ᵐᵒᵖ) where
  toFun y := ⟨MulOpposite.op (y : K[DihedralGroup 0]), by
    obtain ⟨r, hr⟩ := mem_dihedRightIdeal_iff.mp y.2
    exact Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op r, by rw [← MulOpposite.op_mul, hr]⟩⟩
  invFun z := ⟨MulOpposite.unop (z : K[DihedralGroup 0]ᵐᵒᵖ), by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp z.2
    exact mem_dihedRightIdeal_iff.mpr ⟨a.unop, by simpa using congrArg MulOpposite.unop ha⟩⟩
  left_inv _ := Subtype.ext (MulOpposite.unop_op _)
  right_inv _ := Subtype.ext (MulOpposite.op_unop _)
  map_add' _ _ := Subtype.ext (MulOpposite.op_add _ _)
  map_smul' a y := Subtype.ext <| by
    change MulOpposite.op ((y : K[DihedralGroup 0]) * a.unop) =
      a * MulOpposite.op (y : K[DihedralGroup 0])
    rw [MulOpposite.op_mul, MulOpposite.op_unop]

@[simp, grind =]
theorem coe_dihedRightIdealEquivOpSpan_apply (x : K[DihedralGroup 0]) (y : dihedRightIdeal x) :
    (dihedRightIdealEquivOpSpan x y : K[DihedralGroup 0]ᵐᵒᵖ) =
      MulOpposite.op (y : K[DihedralGroup 0]) := (rfl)

@[simp, grind =]
theorem coe_dihedRightIdealEquivOpSpan_symm_apply (x : K[DihedralGroup 0])
    (z : (Ideal.span {MulOpposite.op x} : Ideal K[DihedralGroup 0]ᵐᵒᵖ)) :
    ((dihedRightIdealEquivOpSpan x).symm z : K[DihedralGroup 0]) =
      MulOpposite.unop (z : K[DihedralGroup 0]ᵐᵒᵖ) := (rfl)

/-- Every principal right ideal `dihedRightIdeal x` is finitely generated over $K[D_\infty]$. -/
instance instModuleFiniteDihedRightIdeal (x : K[DihedralGroup 0]) :
    Module.Finite K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal x) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton x)

/-- For an idempotent `x`, `dihedRightIdeal x` is projective as a right $K[D_\infty]$-module. -/
theorem projective_dihedRightIdeal {x : K[DihedralGroup 0]} (hx : IsIdempotentElem x) :
    Module.Projective K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal x) := by
  have hop : IsIdempotentElem (MulOpposite.op x) := by
    simpa [IsIdempotentElem, ← MulOpposite.op_mul] using congrArg MulOpposite.op hx.eq
  have := hop.projective_span_singleton
  exact Module.Projective.of_equiv (dihedRightIdealEquivOpSpan x).symm

end RightIdealsSemiring

section RightIdealsRing

variable {K : Type*} [Ring K]

private lemma isPrimitiveIdempotent_op {R : Type*} [Semiring R] {e : R}
    (h : TauCeti.IsPrimitiveIdempotent e) :
    TauCeti.IsPrimitiveIdempotent (MulOpposite.op e) where
  isIdempotentElem := by
    simpa [IsIdempotentElem, ← MulOpposite.op_mul] using congrArg MulOpposite.op h.isIdempotentElem
  ne_zero he := h.ne_zero (by simpa using congrArg MulOpposite.unop he)
  eq_zero_or_eq_zero_of_add {e₁ e₂} h₁ h₂ h₁₂ h₂₁ hsum := by
    have hun₁ : IsIdempotentElem e₁.unop := by
      simpa [IsIdempotentElem] using congrArg MulOpposite.unop h₁.eq
    have hun₂ : IsIdempotentElem e₂.unop := by
      simpa [IsIdempotentElem] using congrArg MulOpposite.unop h₂.eq
    rcases h.eq_zero_or_eq_zero_of_add hun₁ hun₂
      (by simpa using congrArg MulOpposite.unop h₂₁)
      (by simpa using congrArg MulOpposite.unop h₁₂)
      (by simpa using congrArg MulOpposite.unop hsum) with hz | hz
    · exact Or.inl (by simpa using congrArg MulOpposite.op hz)
    · exact Or.inr (by simpa using congrArg MulOpposite.op hz)

private lemma isPrimitiveIdempotent_op_iff {R : Type*} [Semiring R] {e : R} :
    TauCeti.IsPrimitiveIdempotent (MulOpposite.op e) ↔ TauCeti.IsPrimitiveIdempotent e :=
  ⟨fun h ↦ (isPrimitiveIdempotent_op h).map (RingEquiv.opOp R).symm, isPrimitiveIdempotent_op⟩

/-- Over a ring `K`, `dihedRightIdeal x` for an idempotent `x` is indecomposable as a right
$K[D_\infty]$-module if and only if `x` is a primitive idempotent. -/
theorem isIndecomposableModule_dihedRightIdeal_iff {x : K[DihedralGroup 0]}
    (hx : IsIdempotentElem x) :
    TauCeti.IsIndecomposableModule K[DihedralGroup 0]ᵐᵒᵖ ↥(dihedRightIdeal x) ↔
      TauCeti.IsPrimitiveIdempotent x := by
  have hop : IsIdempotentElem (MulOpposite.op x) := by
    simpa [IsIdempotentElem, ← MulOpposite.op_mul] using congrArg MulOpposite.op hx.eq
  rw [← isPrimitiveIdempotent_op_iff, TauCeti.isPrimitiveIdempotent_iff_isIndecomposableModule hop]
  exact ⟨fun h ↦ h.of_linearEquiv (dihedRightIdealEquivOpSpan x),
    fun h ↦ h.of_linearEquiv (dihedRightIdealEquivOpSpan x).symm⟩

/-- Over a ring `K`, conjugate idempotents `x` and `y` in $K[D_\infty]$ generate isomorphic
principal right ideals `dihedRightIdeal x` and `dihedRightIdeal y`. -/
theorem nonempty_dihedRightIdeal_linearEquiv_of_isConj {x y : K[DihedralGroup 0]}
    (hx : IsIdempotentElem x) (hy : IsIdempotentElem y) (hconj : IsConj x y) :
    Nonempty (↥(dihedRightIdeal x) ≃ₗ[K[DihedralGroup 0]ᵐᵒᵖ] ↥(dihedRightIdeal y)) := by
  have hunit : Ring.AreUnitConjugate x y := by
    rcases hconj with ⟨u, hu⟩
    rw [Ring.areUnitConjugate_iff]
    exact ⟨u, by rw [hu.eq, mul_assoc, Units.mul_inv, mul_one]⟩
  obtain ⟨φ⟩ := (hx.isKaplanskyEquiv_iff_nonempty_op_linearEquiv hy).mp
    (hx.isKaplanskyEquiv_of_areUnitConjugate hy hunit)
  exact ⟨((dihedRightIdealEquivOpSpan x).trans φ).trans (dihedRightIdealEquivOpSpan y).symm⟩

end RightIdealsRing

section InfiniteDimensional

private noncomputable def dihedRightIdealMapAlgEquiv {K : Type*} [CommSemiring K]
    (σ : K[DihedralGroup 0] ≃ₐ[K] K[DihedralGroup 0]) (x : K[DihedralGroup 0]) :
    ↥(dihedRightIdeal x) ≃ₗ[K] ↥(dihedRightIdeal (σ x)) where
  toFun y := ⟨σ y.1, by
    obtain ⟨r, hr⟩ := mem_dihedRightIdeal_iff.mp y.2
    exact mem_dihedRightIdeal_iff.mpr ⟨σ r, by rw [← map_mul, hr]⟩⟩
  invFun z := ⟨σ.symm z.1, by
    obtain ⟨r, hr⟩ := mem_dihedRightIdeal_iff.mp z.2
    exact mem_dihedRightIdeal_iff.mpr ⟨σ.symm r, by simpa using congrArg σ.symm hr⟩⟩
  left_inv y := Subtype.ext (σ.symm_apply_apply y.1)
  right_inv z := Subtype.ext (σ.apply_symm_apply z.1)
  map_add' y₁ y₂ := Subtype.ext (map_add σ y₁.1 y₂.1)
  map_smul' c y := Subtype.ext (map_smul σ c y.1)

private noncomputable def dihedIdemEBasisSeq {K : Type*} [Field K] (n : ℕ) :
    ↥(dihedRightIdeal (dihedIdemE K)) :=
  ⟨dihedIdemE K * of K (DihedralGroup 0) (.r n),
    mem_dihedRightIdeal_iff.mpr ⟨of K (DihedralGroup 0) (.r n), rfl⟩⟩

private lemma coeff_r_dihedIdemEBasisSeq {K : Type*} [Field K] (n m : ℕ) :
    (dihedIdemEBasisSeq (K := K) n : K[DihedralGroup 0]).coeff (.r m) =
      if n = m then (2 : K)⁻¹ else 0 := by
  classical
  have hmul : dihedIdemE K * of K (DihedralGroup 0) (.r n) =
      (2 : K)⁻¹ • (single (.r n) 1 - single (.sr n) 1) := by
    rw [dihedIdemE_def, dihedA_def, smul_mul_assoc, sub_mul, one_mul, ← map_mul,
      _root_.DihedralGroup.sr_mul_r, zero_add, of_apply, of_apply]
  have hnat : ((n : ZMod 0) = (m : ZMod 0)) ↔ n = m :=
    ⟨fun h ↦ by simpa using congrArg (ZMod.cast : ZMod 0 → ℤ) h, fun h ↦ h ▸ rfl⟩
  change (dihedIdemE K * of K (DihedralGroup 0) (.r n)).coeff (.r m) = _
  rw [hmul]
  simp [Finsupp.single_apply, hnat]

variable {K : Type*} [Field K] [NeZero (2 : K)]

private lemma linearIndependent_dihedIdemEBasisSeq :
    LinearIndependent K (dihedIdemEBasisSeq (K := K)) := by
  rw [linearIndependent_iff']
  intro s c hsum i hi
  let evalR : K[DihedralGroup 0] →ₗ[K] K :=
    Finsupp.lapply (.r i) ∘ₗ (coeffLinearEquiv K).toLinearMap
  have hcoeff :
      evalR (∑ n ∈ s, c n • (dihedIdemEBasisSeq (K := K) n : K[DihedralGroup 0])) = 0 := by
    have hval : ∑ n ∈ s, c n • (dihedIdemEBasisSeq (K := K) n : K[DihedralGroup 0]) = 0 := by
      simpa using congrArg Subtype.val hsum
    rw [hval, map_zero]
  rw [map_sum] at hcoeff
  have hterm : ∀ n ∈ s, evalR (c n • (dihedIdemEBasisSeq (K := K) n : K[DihedralGroup 0])) =
      if n = i then c n * (2 : K)⁻¹ else 0 := fun n _ ↦ by
    rw [map_smul, smul_eq_mul]
    change c n * (dihedIdemEBasisSeq (K := K) n : K[DihedralGroup 0]).coeff (.r i) = _
    rw [coeff_r_dihedIdemEBasisSeq]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i] at hcoeff
  simp only [hi, ↓reduceIte, mul_eq_zero] at hcoeff
  exact hcoeff.resolve_right (inv_ne_zero (NeZero.ne (2 : K)))

/-- Over a field `K` of characteristic different from `2`, `dihedRightIdeal (dihedIdemE K)` is
infinite-dimensional over `K`. -/
theorem not_moduleFinite_dihedRightIdeal_dihedIdemE :
    ¬ Module.Finite K ↥(dihedRightIdeal (dihedIdemE K)) := by
  intro _
  have _ : Finite ℕ := (linearIndependent_dihedIdemEBasisSeq (K := K)).finite
  exact not_finite ℕ

/-- Over a field `K` of characteristic different from `2`, `dihedRightIdeal (1 - dihedIdemE K)` is
infinite-dimensional over `K`. -/
theorem not_moduleFinite_dihedRightIdeal_one_sub_dihedIdemE :
    ¬ Module.Finite K ↥(dihedRightIdeal (1 - dihedIdemE K)) := by
  rw [← dihedSignAlgEquiv_dihedIdemE]
  exact fun _ ↦ not_moduleFinite_dihedRightIdeal_dihedIdemE
    (Module.Finite.equiv (dihedRightIdealMapAlgEquiv (dihedSignAlgEquiv K) (dihedIdemE K)).symm)

/-- Over a field `K` of characteristic different from `2`, `dihedRightIdeal (dihedIdemE' K)` is
infinite-dimensional over `K`. -/
theorem not_moduleFinite_dihedRightIdeal_dihedIdemE' :
    ¬ Module.Finite K ↥(dihedRightIdeal (dihedIdemE' K)) := by
  rw [← dihedSwapAlgEquiv_dihedIdemE]
  exact fun _ ↦ not_moduleFinite_dihedRightIdeal_dihedIdemE
    (Module.Finite.equiv (dihedRightIdealMapAlgEquiv (dihedSwapAlgEquiv K) (dihedIdemE K)).symm)

/-- Over a field `K` of characteristic different from `2`, `dihedRightIdeal (1 - dihedIdemE' K)` is
infinite-dimensional over `K`. -/
theorem not_moduleFinite_dihedRightIdeal_one_sub_dihedIdemE' :
    ¬ Module.Finite K ↥(dihedRightIdeal (1 - dihedIdemE' K)) := by
  rw [← dihedSignAlgEquiv_dihedIdemE']
  exact fun _ ↦ not_moduleFinite_dihedRightIdeal_dihedIdemE'
    (Module.Finite.equiv (dihedRightIdealMapAlgEquiv (dihedSignAlgEquiv K) (dihedIdemE' K)).symm)

end InfiniteDimensional

/-! ### Hom-evaluation equivalence and one-dimensional simple modules $S_{\mu, \nu}$ -/

section HomEvaluation

variable {K : Type*} [CommSemiring K]

/-- For `x : K[DihedralGroup 0]` and a right $K[D_\infty]$-module `M` over `K`, the `K`-submodule
`{m : M | MulOpposite.op x • m = m}` of vectors fixed under the right action of `x`. -/
def dihedFixedSubmodule (x : K[DihedralGroup 0]) (M : Type*)
    [AddCommMonoid M] [Module K M] [Module K[DihedralGroup 0]ᵐᵒᵖ M]
    [IsScalarTower K K[DihedralGroup 0]ᵐᵒᵖ M] : Submodule K M where
  carrier := {m : M | MulOpposite.op x • m = m}
  add_mem' {a b} ha hb := by
    change MulOpposite.op x • (a + b) = a + b
    rw [smul_add, ha, hb]
  zero_mem' := smul_zero (MulOpposite.op x)
  smul_mem' c m hm := by
    change MulOpposite.op x • (c • m) = c • m
    have hcomm : MulOpposite.op x * (c • (1 : K[DihedralGroup 0]ᵐᵒᵖ)) = c • MulOpposite.op x := by
      change MulOpposite.op ((c • (1 : K[DihedralGroup 0])) * x) = MulOpposite.op (c • x)
      rw [smul_mul_assoc, one_mul]
    calc
      MulOpposite.op x • (c • m)
        = MulOpposite.op x • ((c • (1 : K[DihedralGroup 0]ᵐᵒᵖ)) • m) := by rw [smul_assoc, one_smul]
      _ = (MulOpposite.op x * (c • (1 : K[DihedralGroup 0]ᵐᵒᵖ))) • m := (mul_smul _ _ _).symm
      _ = (c • MulOpposite.op x) • m := by rw [hcomm]
      _ = c • m := by rw [smul_assoc, hm]

@[simp, grind =]
theorem mem_dihedFixedSubmodule_iff {x : K[DihedralGroup 0]} {M : Type*}
    [AddCommMonoid M] [Module K M] [Module K[DihedralGroup 0]ᵐᵒᵖ M]
    [IsScalarTower K K[DihedralGroup 0]ᵐᵒᵖ M] {m : M} :
    m ∈ dihedFixedSubmodule x M ↔ MulOpposite.op x • m = m := Iff.rfl

/-- Evaluation at the idempotent generator `x` gives a `K`-linear equivalence between right
$K[D_\infty]$-module homomorphisms `dihedRightIdeal x → M` and `dihedFixedSubmodule x M`. -/
noncomputable def dihedRightIdealHomEquiv {x : K[DihedralGroup 0]} (hx : IsIdempotentElem x)
    (M : Type*) [AddCommMonoid M] [Module K M] [Module K[DihedralGroup 0]ᵐᵒᵖ M]
    [IsScalarTower K K[DihedralGroup 0]ᵐᵒᵖ M] :
    (↥(dihedRightIdeal x) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ] M) ≃ₗ[K] ↥(dihedFixedSubmodule x M) where
  toFun φ := ⟨φ ⟨x, self_mem_dihedRightIdeal x⟩, by
    rw [mem_dihedFixedSubmodule_iff, ← map_smul]
    exact congrArg φ (Subtype.ext hx.eq)⟩
  invFun m :=
    { toFun y := MulOpposite.op (y : K[DihedralGroup 0]) • (m : M)
      map_add' y₁ y₂ := by
        change MulOpposite.op ((y₁ : K[DihedralGroup 0]) + y₂) • (m : M) = _
        rw [MulOpposite.op_add, add_smul]
      map_smul' a y := by
        change MulOpposite.op ((y : K[DihedralGroup 0]) * a.unop) • (m : M) =
          a • (MulOpposite.op (y : K[DihedralGroup 0]) • (m : M))
        rw [MulOpposite.op_mul, MulOpposite.op_unop, mul_smul] }
  left_inv φ := by
    ext y
    have hy : MulOpposite.op (y : K[DihedralGroup 0]) •
        (⟨x, self_mem_dihedRightIdeal x⟩ : dihedRightIdeal x) = y :=
      Subtype.ext ((mem_dihedRightIdeal_iff_mul_eq_self hx).mp y.2)
    change MulOpposite.op (y : K[DihedralGroup 0]) • φ ⟨x, self_mem_dihedRightIdeal x⟩ = φ y
    rw [← map_smul, hy]
  right_inv m := Subtype.ext m.2
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

@[simp, grind =]
theorem coe_dihedRightIdealHomEquiv_apply {x : K[DihedralGroup 0]} (hx : IsIdempotentElem x)
    (M : Type*) [AddCommMonoid M] [Module K M] [Module K[DihedralGroup 0]ᵐᵒᵖ M]
    [IsScalarTower K K[DihedralGroup 0]ᵐᵒᵖ M]
    (φ : ↥(dihedRightIdeal x) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ] M) :
    (dihedRightIdealHomEquiv hx M φ : M) = φ ⟨x, self_mem_dihedRightIdeal x⟩ := (rfl)

@[simp, grind =]
theorem dihedRightIdealHomEquiv_symm_apply {x : K[DihedralGroup 0]} (hx : IsIdempotentElem x)
    (M : Type*) [AddCommMonoid M] [Module K M] [Module K[DihedralGroup 0]ᵐᵒᵖ M]
    [IsScalarTower K K[DihedralGroup 0]ᵐᵒᵖ M]
    (m : dihedFixedSubmodule x M) (y : dihedRightIdeal x) :
    (dihedRightIdealHomEquiv hx M).symm m y = MulOpposite.op (y : K[DihedralGroup 0]) • (m : M) :=
  (rfl)

end HomEvaluation

section SignCharAndSimpleMod

/-- Involutive pair `((μ : K), (ν : K))` attached to two integer units `μ, ν : ℤˣ`. -/
def dihedSignInvolutionPair (K : Type*) [CommRing K] (μ ν : ℤˣ) :
    {p : K × K // p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1} :=
  ⟨(((μ : ℤ) : K), ((ν : ℤ) : K)),
    by rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one],
    by rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]⟩

@[simp, grind =]
theorem coe_dihedSignInvolutionPair (K : Type*) [CommRing K] (μ ν : ℤˣ) :
    (dihedSignInvolutionPair K μ ν : K × K) = (((μ : ℤ) : K), ((ν : ℤ) : K)) := (rfl)

/-- One-dimensional $K$-algebra sign character $\chi_{\mu, \nu} : K[D_\infty] \to K$ sending
`dihedA K ↦ μ` and `dihedB K ↦ ν` for units `μ, ν : ℤˣ`. -/
noncomputable def dihedSignChar (K : Type*) [CommRing K] (μ ν : ℤˣ) : K[DihedralGroup 0] →ₐ[K] K :=
  (dihedAlgHomEquivInvolutionPair K K).symm (dihedSignInvolutionPair K μ ν)

/-- Unfolding of `dihedSignChar K μ ν` via `dihedAlgHomEquivInvolutionPair`. -/
theorem dihedSignChar_def (K : Type*) [CommRing K] (μ ν : ℤˣ) :
    dihedSignChar K μ ν =
      (dihedAlgHomEquivInvolutionPair K K).symm (dihedSignInvolutionPair K μ ν) := (rfl)

@[simp, grind =]
theorem dihedSignChar_dihedA {K : Type*} [CommRing K] (μ ν : ℤˣ) :
    dihedSignChar K μ ν (dihedA K) = ((μ : ℤ) : K) := by simp [dihedSignChar_def]

@[simp, grind =]
theorem dihedSignChar_dihedB {K : Type*} [CommRing K] (μ ν : ℤˣ) :
    dihedSignChar K μ ν (dihedB K) = ((ν : ℤ) : K) := by simp [dihedSignChar_def]

@[simp, grind =]
theorem dihedSignChar_dihedT {K : Type*} [CommRing K] (μ ν : ℤˣ) :
    dihedSignChar K μ ν (dihedT K) = ((μ : ℤ) : K) * ((ν : ℤ) : K) := by simp [dihedSignChar_def]

/-- One-dimensional right $K[D_\infty]$-module $S_{\mu, \nu}$ associated to signs `μ, ν : ℤˣ`,
where `dihedA K` acts by `μ` and `dihedB K` acts by `ν`. -/
@[ext]
structure DihedSimpleMod (K : Type*) (μ ν : ℤˣ) where
  /-- Underlying scalar coordinate in `K`. -/
  val : K

namespace DihedSimpleMod

section CommRing

variable {K : Type*} [CommRing K] {μ ν : ℤˣ}

/-- Zero element of `DihedSimpleMod K μ ν`. -/
instance instZero : Zero (DihedSimpleMod K μ ν) := ⟨⟨0⟩⟩
/-- Addition on `DihedSimpleMod K μ ν`. -/
instance instAdd : Add (DihedSimpleMod K μ ν) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `DihedSimpleMod K μ ν`. -/
instance instNeg : Neg (DihedSimpleMod K μ ν) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `DihedSimpleMod K μ ν`. -/
instance instSub : Sub (DihedSimpleMod K μ ν) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Scalar action of `ℕ` on `DihedSimpleMod K μ ν`. -/
instance instSMulNat : SMul ℕ (DihedSimpleMod K μ ν) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
/-- Scalar action of `ℤ` on `DihedSimpleMod K μ ν`. -/
instance instSMulInt : SMul ℤ (DihedSimpleMod K μ ν) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
/-- Scalar multiplication by `K` on `DihedSimpleMod K μ ν`. -/
instance instSMulBase : SMul K (DihedSimpleMod K μ ν) := ⟨fun c x ↦ ⟨c * x.val⟩⟩

@[simp, grind =] theorem val_zero : (0 : DihedSimpleMod K μ ν).val = 0 := (rfl)
@[simp, grind =] theorem val_add (x y : DihedSimpleMod K μ ν) : (x + y).val = x.val + y.val := (rfl)
@[simp, grind =] theorem val_neg (x : DihedSimpleMod K μ ν) : (-x).val = -x.val := (rfl)
@[simp, grind =] theorem val_sub (x y : DihedSimpleMod K μ ν) : (x - y).val = x.val - y.val := (rfl)
@[simp, grind =] theorem val_smul (c : K) (x : DihedSimpleMod K μ ν) : (c • x).val = c * x.val :=
  (rfl)

/-- Additive commutative group structure on `DihedSimpleMod K μ ν`. -/
instance instAddCommGroup : AddCommGroup (DihedSimpleMod K μ ν) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ DihedSimpleMod.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `K`-module structure on `DihedSimpleMod K μ ν`. -/
instance instModuleBase : Module K (DihedSimpleMod K μ ν) :=
  Function.Injective.module K ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ DihedSimpleMod.ext)
    (fun _ _ ↦ rfl)

variable (K μ ν) in
/-- Canonical `K`-linear equivalence identifying `DihedSimpleMod K μ ν` with `K` via `val`. -/
def equivBase : DihedSimpleMod K μ ν ≃ₗ[K] K :=
  { toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =]
theorem equivBase_apply (m : DihedSimpleMod K μ ν) : equivBase K μ ν m = m.val := (rfl)

@[simp, grind =]
theorem equivBase_symm_apply (c : K) : (equivBase K μ ν).symm c = ⟨c⟩ := (rfl)

variable (K μ ν) in
/-- `DihedSimpleMod K μ ν` is free of rank one over `K`. -/
instance instModuleFree : Module.Free K (DihedSimpleMod K μ ν) :=
  Module.Free.of_equiv (equivBase K μ ν).symm

variable (K μ ν) in
/-- `DihedSimpleMod K μ ν` is finitely generated over `K`. -/
instance instModuleFinite : Module.Finite K (DihedSimpleMod K μ ν) :=
  Module.Finite.equiv (equivBase K μ ν).symm

/-- Right scalar action of $K[D_\infty]$ on `DihedSimpleMod K μ ν` through `dihedSignChar K μ ν`. -/
noncomputable instance instSMulOp : SMul K[DihedralGroup 0]ᵐᵒᵖ (DihedSimpleMod K μ ν) :=
  ⟨fun a m ↦ ⟨dihedSignChar K μ ν a.unop * m.val⟩⟩

@[simp, grind =]
theorem val_op_smul (a : K[DihedralGroup 0]ᵐᵒᵖ) (m : DihedSimpleMod K μ ν) :
    (a • m).val = dihedSignChar K μ ν a.unop * m.val := (rfl)

/-- Right $K[D_\infty]$-module structure on `DihedSimpleMod K μ ν` via `dihedSignChar K μ ν`. -/
noncomputable instance instModuleOp : Module K[DihedralGroup 0]ᵐᵒᵖ (DihedSimpleMod K μ ν) where
  one_smul _ := DihedSimpleMod.ext (by simp)
  mul_smul _ _ _ := DihedSimpleMod.ext <| by
    simp only [val_op_smul, MulOpposite.unop_mul, map_mul]
    ring
  smul_zero _ := DihedSimpleMod.ext (by simp)
  smul_add _ _ _ := DihedSimpleMod.ext (by simp [mul_add])
  add_smul _ _ _ := DihedSimpleMod.ext (by simp [add_mul])
  zero_smul _ := DihedSimpleMod.ext (by simp)

/-- Compatibility of the `K`-action and right $K[D_\infty]$-action on `DihedSimpleMod K μ ν`. -/
instance instIsScalarTower : IsScalarTower K K[DihedralGroup 0]ᵐᵒᵖ (DihedSimpleMod K μ ν) where
  smul_assoc _ _ _ := DihedSimpleMod.ext (by simp [MulOpposite.unop_smul, mul_assoc])

/-- Commutativity of the `K`-action and right $K[D_\infty]$-action on `DihedSimpleMod K μ ν`. -/
instance instSMulCommClass : SMulCommClass K K[DihedralGroup 0]ᵐᵒᵖ (DihedSimpleMod K μ ν) where
  smul_comm _ _ _ := DihedSimpleMod.ext (by simp [mul_left_comm])

end CommRing

end DihedSimpleMod

/-- Over a commutative ring `K`, `r : K[DihedralGroup 0]` acts on `DihedSimpleMod K μ ν` by
scalar multiplication with `dihedSignChar K μ ν r`. -/
theorem op_smul_dihedSimpleMod_eq_smul {K : Type*} [CommRing K] {μ ν : ℤˣ}
    (r : K[DihedralGroup 0]) (m : DihedSimpleMod K μ ν) :
    MulOpposite.op r • m = dihedSignChar K μ ν r • m :=
  DihedSimpleMod.ext rfl

@[simp, grind =]
theorem op_dihedA_smul_dihedSimpleMod {K : Type*} [CommRing K] (μ ν : ℤˣ)
    (m : DihedSimpleMod K μ ν) : MulOpposite.op (dihedA K) • m = ((μ : ℤ) : K) • m := by
  rw [op_smul_dihedSimpleMod_eq_smul, dihedSignChar_dihedA]

@[simp, grind =]
theorem op_dihedB_smul_dihedSimpleMod {K : Type*} [CommRing K] (μ ν : ℤˣ)
    (m : DihedSimpleMod K μ ν) : MulOpposite.op (dihedB K) • m = ((ν : ℤ) : K) • m := by
  rw [op_smul_dihedSimpleMod_eq_smul, dihedSignChar_dihedB]

/-- Over a field `K`, `DihedSimpleMod K μ ν` has `K`-dimension `1`. -/
@[simp, grind =]
theorem finrank_dihedSimpleMod (K : Type*) [Field K] (μ ν : ℤˣ) :
    Module.finrank K (DihedSimpleMod K μ ν) = 1 := by
  rw [LinearEquiv.finrank_eq (DihedSimpleMod.equivBase K μ ν), Module.finrank_self]

/-- Over a field `K`, `DihedSimpleMod K μ ν` is a simple right $K[D_\infty]$-module. -/
instance instIsSimpleModuleDihedSimpleMod (K : Type*) [Field K] (μ ν : ℤˣ) :
    IsSimpleModule K[DihedralGroup 0]ᵐᵒᵖ (DihedSimpleMod K μ ν) := by
  have : Nontrivial (DihedSimpleMod K μ ν) :=
    ⟨⟨1⟩, ⟨0⟩, fun h ↦ one_ne_zero (congrArg DihedSimpleMod.val h)⟩
  refine (isSimpleModule_iff _ _).mpr ⟨fun N ↦ or_iff_not_imp_left.mpr fun hN ↦ ?_⟩
  obtain ⟨m, hmN, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  have hmval : m.val ≠ 0 := fun hv ↦ hm0 (DihedSimpleMod.ext hv)
  rw [eq_top_iff]
  intro z _
  have hz : ((z.val * m.val⁻¹) • (1 : K[DihedralGroup 0]ᵐᵒᵖ)) • m = z := by
    rw [smul_assoc, one_smul]
    exact DihedSimpleMod.ext (by simp [mul_assoc, inv_mul_cancel₀ hmval])
  exact hz ▸ N.smul_mem _ hmN

end SignCharAndSimpleMod

/-! ### Hom calculations, pairwise non-isomorphism, and pairwise non-conjugacy -/

section HomCalculationsAndPairwiseNonIso

section MasterHomHelpers

variable {K : Type*} [CommRing K] {x : K[DihedralGroup 0]}

private lemma subsingleton_hom_dihedSimpleMod_of_signChar_eq_zero
    (hx : IsIdempotentElem x) {μ ν : ℤˣ} (h0 : dihedSignChar K μ ν x = 0) :
    Subsingleton (↥(dihedRightIdeal x) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ] DihedSimpleMod K μ ν) := by
  have : Subsingleton ↥(dihedFixedSubmodule x (DihedSimpleMod K μ ν)) :=
    ⟨fun a b ↦ Subtype.ext <| DihedSimpleMod.ext <| by
      have ha : dihedSignChar K μ ν x * a.1.val = a.1.val := congrArg DihedSimpleMod.val a.2
      have hb : dihedSignChar K μ ν x * b.1.val = b.1.val := congrArg DihedSimpleMod.val b.2
      rw [h0, zero_mul] at ha hb
      exact ha.symm.trans hb⟩
  exact (dihedRightIdealHomEquiv hx (DihedSimpleMod K μ ν)).toEquiv.subsingleton

private noncomputable def homDihedSimpleModEquivOfSignCharEqOne
    (hx : IsIdempotentElem x) {μ ν : ℤˣ} (h1 : dihedSignChar K μ ν x = 1) :
    (↥(dihedRightIdeal x) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ] DihedSimpleMod K μ ν) ≃ₗ[K] K :=
  (dihedRightIdealHomEquiv hx (DihedSimpleMod K μ ν)).trans
    { toFun := fun m ↦ m.1.val, invFun := fun c ↦ ⟨⟨c⟩, DihedSimpleMod.ext (by simp [h1])⟩,
      left_inv := fun _ ↦ Subtype.ext (DihedSimpleMod.ext rfl), right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

end MasterHomHelpers

section SignCharEvalField

variable {K : Type*} [Field K]

private lemma dihedSignChar_one_dihedIdemE (ν : ℤˣ) :
    dihedSignChar K 1 ν (dihedIdemE K) = 0 := by
  rw [dihedIdemE_def, map_smul, map_sub, map_one, dihedSignChar_dihedA]; simp

private lemma dihedSignChar_one_one_sub_dihedIdemE (ν : ℤˣ) :
    dihedSignChar K 1 ν (1 - dihedIdemE K) = 1 := by
  rw [map_sub, map_one, dihedSignChar_one_dihedIdemE, sub_zero]

private lemma dihedSignChar_one_dihedIdemE' (μ : ℤˣ) :
    dihedSignChar K μ 1 (dihedIdemE' K) = 0 := by
  rw [dihedIdemE'_def, map_smul, map_sub, map_one, dihedSignChar_dihedB]; simp

private lemma dihedSignChar_one_one_sub_dihedIdemE' (μ : ℤˣ) :
    dihedSignChar K μ 1 (1 - dihedIdemE' K) = 1 := by
  rw [map_sub, map_one, dihedSignChar_one_dihedIdemE', sub_zero]

end SignCharEvalField

variable {K : Type*} [Field K] [NeZero (2 : K)]

private lemma dihedSignChar_neg_one_dihedIdemE (ν : ℤˣ) :
    dihedSignChar K (-1) ν (dihedIdemE K) = 1 := by
  rw [dihedIdemE_def, map_smul, map_sub, map_one, dihedSignChar_dihedA, Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one, sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul,
    inv_mul_cancel₀ (NeZero.ne (2 : K))]

private lemma dihedSignChar_neg_one_one_sub_dihedIdemE (ν : ℤˣ) :
    dihedSignChar K (-1) ν (1 - dihedIdemE K) = 0 := by
  rw [map_sub, map_one, dihedSignChar_neg_one_dihedIdemE, sub_self]

private lemma dihedSignChar_neg_one_dihedIdemE' (μ : ℤˣ) :
    dihedSignChar K μ (-1) (dihedIdemE' K) = 1 := by
  rw [dihedIdemE'_def, map_smul, map_sub, map_one, dihedSignChar_dihedB, Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one, sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul,
    inv_mul_cancel₀ (NeZero.ne (2 : K))]

private lemma dihedSignChar_neg_one_one_sub_dihedIdemE' (μ : ℤˣ) :
    dihedSignChar K μ (-1) (1 - dihedIdemE' K) = 0 := by
  rw [map_sub, map_one, dihedSignChar_neg_one_dihedIdemE', sub_self]

/-- Over a field `K` of characteristic different from `2`, $\mathrm{Hom}_R(e R, S_{1, \nu})$ is a
subsingleton. -/
theorem subsingleton_hom_dihedIdemE (ν : ℤˣ) :
    Subsingleton (↥(dihedRightIdeal (dihedIdemE K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      DihedSimpleMod K 1 ν) :=
  subsingleton_hom_dihedSimpleMod_of_signChar_eq_zero isIdempotentElem_dihedIdemE
    (dihedSignChar_one_dihedIdemE ν)

/-- Every right $K[D_\infty]$-linear map from $e R$ into $S_{1, \nu}$ is zero. -/
theorem hom_dihedIdemE_eq_zero (ν : ℤˣ)
    (f : ↥(dihedRightIdeal (dihedIdemE K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ] DihedSimpleMod K 1 ν) :
    f = 0 := (subsingleton_hom_dihedIdemE ν).elim f 0

/-- `K`-linear equivalence identifying $\mathrm{Hom}_R(e R, S_{-1, \nu})$ with `K`. -/
noncomputable def homDihedIdemEEquiv (ν : ℤˣ) :
    (↥(dihedRightIdeal (dihedIdemE K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ] DihedSimpleMod K (-1) ν) ≃ₗ[K] K :=
  homDihedSimpleModEquivOfSignCharEqOne isIdempotentElem_dihedIdemE
    (dihedSignChar_neg_one_dihedIdemE ν)

@[simp, grind =]
theorem homDihedIdemEEquiv_apply (ν : ℤˣ)
    (φ : ↥(dihedRightIdeal (dihedIdemE K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ] DihedSimpleMod K (-1) ν) :
    homDihedIdemEEquiv ν φ = (φ ⟨dihedIdemE K, self_mem_dihedRightIdeal _⟩).val := (rfl)

/-- Over a field `K` of characteristic different from `2`, $\mathrm{Hom}_R(e R, S_{-1, \nu})$ is
nontrivial. -/
theorem nontrivial_hom_dihedIdemE (ν : ℤˣ) :
    Nontrivial (↥(dihedRightIdeal (dihedIdemE K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      DihedSimpleMod K (-1) ν) := (homDihedIdemEEquiv (K := K) ν).toEquiv.nontrivial

/-- Over a field `K` of characteristic different from `2`, $\mathrm{Hom}_R((1 - e) R, S_{-1, \nu})$
is a subsingleton. -/
theorem subsingleton_hom_one_sub_dihedIdemE (ν : ℤˣ) :
    Subsingleton (↥(dihedRightIdeal (1 - dihedIdemE K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      DihedSimpleMod K (-1) ν) :=
  subsingleton_hom_dihedSimpleMod_of_signChar_eq_zero isIdempotentElem_one_sub_dihedIdemE
    (dihedSignChar_neg_one_one_sub_dihedIdemE ν)

/-- Every right $K[D_\infty]$-linear map from $(1 - e) R$ into $S_{-1, \nu}$ is zero. -/
theorem hom_one_sub_dihedIdemE_eq_zero (ν : ℤˣ)
    (f : ↥(dihedRightIdeal (1 - dihedIdemE K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ] DihedSimpleMod K (-1) ν) :
    f = 0 := (subsingleton_hom_one_sub_dihedIdemE ν).elim f 0

/-- `K`-linear equivalence identifying $\mathrm{Hom}_R((1 - e) R, S_{1, \nu})$ with `K`. -/
noncomputable def homOneSubDihedIdemEEquiv (ν : ℤˣ) :
    (↥(dihedRightIdeal (1 - dihedIdemE K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      DihedSimpleMod K 1 ν) ≃ₗ[K] K :=
  homDihedSimpleModEquivOfSignCharEqOne isIdempotentElem_one_sub_dihedIdemE
    (dihedSignChar_one_one_sub_dihedIdemE ν)

@[simp, grind =]
theorem homOneSubDihedIdemEEquiv_apply (ν : ℤˣ)
    (φ : ↥(dihedRightIdeal (1 - dihedIdemE K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ] DihedSimpleMod K 1 ν) :
    homOneSubDihedIdemEEquiv ν φ = (φ ⟨1 - dihedIdemE K, self_mem_dihedRightIdeal _⟩).val := (rfl)

/-- Over a field `K` of characteristic different from `2`, $\mathrm{Hom}_R((1 - e) R, S_{1, \nu})$
is nontrivial. -/
theorem nontrivial_hom_one_sub_dihedIdemE (ν : ℤˣ) :
    Nontrivial (↥(dihedRightIdeal (1 - dihedIdemE K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      DihedSimpleMod K 1 ν) := (homOneSubDihedIdemEEquiv (K := K) ν).toEquiv.nontrivial

/-- Over a field `K` of characteristic different from `2`, $\mathrm{Hom}_R(e' R, S_{\mu, 1})$ is a
subsingleton. -/
theorem subsingleton_hom_dihedIdemE' (μ : ℤˣ) :
    Subsingleton (↥(dihedRightIdeal (dihedIdemE' K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      DihedSimpleMod K μ 1) :=
  subsingleton_hom_dihedSimpleMod_of_signChar_eq_zero isIdempotentElem_dihedIdemE'
    (dihedSignChar_one_dihedIdemE' μ)

/-- Every right $K[D_\infty]$-linear map from $e' R$ into $S_{\mu, 1}$ is zero. -/
theorem hom_dihedIdemE'_eq_zero (μ : ℤˣ)
    (f : ↥(dihedRightIdeal (dihedIdemE' K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ] DihedSimpleMod K μ 1) :
    f = 0 := (subsingleton_hom_dihedIdemE' μ).elim f 0

/-- `K`-linear equivalence identifying $\mathrm{Hom}_R(e' R, S_{\mu, -1})$ with `K`. -/
noncomputable def homDihedIdemE'Equiv (μ : ℤˣ) :
    (↥(dihedRightIdeal (dihedIdemE' K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      DihedSimpleMod K μ (-1)) ≃ₗ[K] K :=
  homDihedSimpleModEquivOfSignCharEqOne isIdempotentElem_dihedIdemE'
    (dihedSignChar_neg_one_dihedIdemE' μ)

@[simp, grind =]
theorem homDihedIdemE'Equiv_apply (μ : ℤˣ)
    (φ : ↥(dihedRightIdeal (dihedIdemE' K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ] DihedSimpleMod K μ (-1)) :
    homDihedIdemE'Equiv μ φ = (φ ⟨dihedIdemE' K, self_mem_dihedRightIdeal _⟩).val := (rfl)

/-- Over a field `K` of characteristic different from `2`, $\mathrm{Hom}_R(e' R, S_{\mu, -1})$ is
nontrivial. -/
theorem nontrivial_hom_dihedIdemE' (μ : ℤˣ) :
    Nontrivial (↥(dihedRightIdeal (dihedIdemE' K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      DihedSimpleMod K μ (-1)) := (homDihedIdemE'Equiv (K := K) μ).toEquiv.nontrivial

/-- Over a field `K` of characteristic different from `2`, $\mathrm{Hom}_R((1 - e') R, S_{\mu, -1})$
is a subsingleton. -/
theorem subsingleton_hom_one_sub_dihedIdemE' (μ : ℤˣ) :
    Subsingleton (↥(dihedRightIdeal (1 - dihedIdemE' K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      DihedSimpleMod K μ (-1)) :=
  subsingleton_hom_dihedSimpleMod_of_signChar_eq_zero isIdempotentElem_one_sub_dihedIdemE'
    (dihedSignChar_neg_one_one_sub_dihedIdemE' μ)

/-- Every right $K[D_\infty]$-linear map from $(1 - e') R$ into $S_{\mu, -1}$ is zero. -/
theorem hom_one_sub_dihedIdemE'_eq_zero (μ : ℤˣ)
    (f : ↥(dihedRightIdeal (1 - dihedIdemE' K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ] DihedSimpleMod K μ (-1)) :
    f = 0 := (subsingleton_hom_one_sub_dihedIdemE' μ).elim f 0

/-- `K`-linear equivalence identifying $\mathrm{Hom}_R((1 - e') R, S_{\mu, 1})$ with `K`. -/
noncomputable def homOneSubDihedIdemE'Equiv (μ : ℤˣ) :
    (↥(dihedRightIdeal (1 - dihedIdemE' K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      DihedSimpleMod K μ 1) ≃ₗ[K] K :=
  homDihedSimpleModEquivOfSignCharEqOne isIdempotentElem_one_sub_dihedIdemE'
    (dihedSignChar_one_one_sub_dihedIdemE' μ)

@[simp, grind =]
theorem homOneSubDihedIdemE'Equiv_apply (μ : ℤˣ)
    (φ : ↥(dihedRightIdeal (1 - dihedIdemE' K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ] DihedSimpleMod K μ 1) :
    homOneSubDihedIdemE'Equiv μ φ = (φ ⟨1 - dihedIdemE' K, self_mem_dihedRightIdeal _⟩).val := (rfl)

/-- Over a field `K` of characteristic different from `2`, $\mathrm{Hom}_R((1 - e') R, S_{\mu, 1})$
is nontrivial. -/
theorem nontrivial_hom_one_sub_dihedIdemE' (μ : ℤˣ) :
    Nontrivial (↥(dihedRightIdeal (1 - dihedIdemE' K)) →ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      DihedSimpleMod K μ 1) := (homOneSubDihedIdemE'Equiv (K := K) μ).toEquiv.nontrivial

private lemma isEmpty_linearEquiv_of_subsingleton_nontrivial
    {R M₁ M₂ S : Type*} [Semiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid S] [Module R S]
    (h₁ : Subsingleton (M₁ →ₗ[R] S)) (h₂ : Nontrivial (M₂ →ₗ[R] S)) : IsEmpty (M₁ ≃ₗ[R] M₂) :=
  ⟨fun e ↦ by
    obtain ⟨f, g, hfg⟩ := h₂
    have hcomp : f.comp e.toLinearMap = g.comp e.toLinearMap := h₁.elim _ _
    exact hfg (LinearMap.ext fun y ↦ by simpa using DFunLike.congr_fun hcomp (e.symm y))⟩

/-- In characteristic $\ne 2$, $e R$ and $(1 - e) R$ are non-isomorphic (on $S_{1, 1}$). -/
theorem isEmpty_dihedRightIdeal_equiv_dihedIdemE_one_sub :
    IsEmpty (↥(dihedRightIdeal (dihedIdemE K)) ≃ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      ↥(dihedRightIdeal (1 - dihedIdemE K))) :=
  isEmpty_linearEquiv_of_subsingleton_nontrivial (subsingleton_hom_dihedIdemE (K := K) 1)
    (nontrivial_hom_one_sub_dihedIdemE (K := K) 1)

/-- In characteristic $\ne 2$, $e R$ and $e' R$ are non-isomorphic (witnessed on $S_{1, -1}$). -/
theorem isEmpty_dihedRightIdeal_equiv_dihedIdemE_dihedIdemE' :
    IsEmpty (↥(dihedRightIdeal (dihedIdemE K)) ≃ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      ↥(dihedRightIdeal (dihedIdemE' K))) :=
  isEmpty_linearEquiv_of_subsingleton_nontrivial (subsingleton_hom_dihedIdemE (K := K) (-1))
    (nontrivial_hom_dihedIdemE' (K := K) 1)

/-- In characteristic $\ne 2$, $e R$ and $(1 - e') R$ are non-isomorphic (on $S_{1, 1}$). -/
theorem isEmpty_dihedRightIdeal_equiv_dihedIdemE_one_sub_dihedIdemE' :
    IsEmpty (↥(dihedRightIdeal (dihedIdemE K)) ≃ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      ↥(dihedRightIdeal (1 - dihedIdemE' K))) :=
  isEmpty_linearEquiv_of_subsingleton_nontrivial (subsingleton_hom_dihedIdemE (K := K) 1)
    (nontrivial_hom_one_sub_dihedIdemE' (K := K) 1)

/-- In characteristic $\ne 2$, $(1 - e) R$ and $e' R$ are non-isomorphic (on $S_{-1, -1}$). -/
theorem isEmpty_dihedRightIdeal_equiv_one_sub_dihedIdemE_dihedIdemE' :
    IsEmpty (↥(dihedRightIdeal (1 - dihedIdemE K)) ≃ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      ↥(dihedRightIdeal (dihedIdemE' K))) :=
  isEmpty_linearEquiv_of_subsingleton_nontrivial (subsingleton_hom_one_sub_dihedIdemE (K := K) (-1))
    (nontrivial_hom_dihedIdemE' (K := K) (-1))

/-- In characteristic $\ne 2$, $(1 - e) R$ and $(1 - e') R$ are non-isomorphic (on $S_{-1, 1}$). -/
theorem isEmpty_dihedRightIdeal_equiv_one_sub_dihedIdemE_one_sub_dihedIdemE' :
    IsEmpty (↥(dihedRightIdeal (1 - dihedIdemE K)) ≃ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      ↥(dihedRightIdeal (1 - dihedIdemE' K))) :=
  isEmpty_linearEquiv_of_subsingleton_nontrivial (subsingleton_hom_one_sub_dihedIdemE (K := K) 1)
    (nontrivial_hom_one_sub_dihedIdemE' (K := K) (-1))

/-- In characteristic $\ne 2$, $e' R$ and $(1 - e') R$ are non-isomorphic (on $S_{1, 1}$). -/
theorem isEmpty_dihedRightIdeal_equiv_dihedIdemE'_one_sub :
    IsEmpty (↥(dihedRightIdeal (dihedIdemE' K)) ≃ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      ↥(dihedRightIdeal (1 - dihedIdemE' K))) :=
  isEmpty_linearEquiv_of_subsingleton_nontrivial (subsingleton_hom_dihedIdemE' (K := K) 1)
    (nontrivial_hom_one_sub_dihedIdemE' (K := K) 1)

/-- In characteristic different from `2`, $e$ and $1 - e$ are not conjugate in $K[D_\infty]$. -/
theorem not_isConj_dihedIdemE_one_sub : ¬ IsConj (dihedIdemE K) (1 - dihedIdemE K) :=
  fun h ↦ not_nonempty_iff.mpr isEmpty_dihedRightIdeal_equiv_dihedIdemE_one_sub
    (nonempty_dihedRightIdeal_linearEquiv_of_isConj
      isIdempotentElem_dihedIdemE isIdempotentElem_one_sub_dihedIdemE h)

/-- In characteristic different from `2`, $e$ and $e'$ are not conjugate in $K[D_\infty]$. -/
theorem not_isConj_dihedIdemE_dihedIdemE' : ¬ IsConj (dihedIdemE K) (dihedIdemE' K) :=
  fun h ↦ not_nonempty_iff.mpr isEmpty_dihedRightIdeal_equiv_dihedIdemE_dihedIdemE'
    (nonempty_dihedRightIdeal_linearEquiv_of_isConj
      isIdempotentElem_dihedIdemE isIdempotentElem_dihedIdemE' h)

/-- In characteristic different from `2`, $e$ and $1 - e'$ are not conjugate in $K[D_\infty]$. -/
theorem not_isConj_dihedIdemE_one_sub_dihedIdemE' : ¬ IsConj (dihedIdemE K) (1 - dihedIdemE' K) :=
  fun h ↦ not_nonempty_iff.mpr isEmpty_dihedRightIdeal_equiv_dihedIdemE_one_sub_dihedIdemE'
    (nonempty_dihedRightIdeal_linearEquiv_of_isConj
      isIdempotentElem_dihedIdemE isIdempotentElem_one_sub_dihedIdemE' h)

/-- In characteristic different from `2`, $1 - e$ and $e'$ are not conjugate in $K[D_\infty]$. -/
theorem not_isConj_one_sub_dihedIdemE_dihedIdemE' : ¬ IsConj (1 - dihedIdemE K) (dihedIdemE' K) :=
  fun h ↦ not_nonempty_iff.mpr isEmpty_dihedRightIdeal_equiv_one_sub_dihedIdemE_dihedIdemE'
    (nonempty_dihedRightIdeal_linearEquiv_of_isConj
      isIdempotentElem_one_sub_dihedIdemE isIdempotentElem_dihedIdemE' h)

/-- In characteristic different from `2`, $1 - e$ and $1 - e'$ are not conjugate in
$K[D_\infty]$. -/
theorem not_isConj_one_sub_dihedIdemE_one_sub_dihedIdemE' :
    ¬ IsConj (1 - dihedIdemE K) (1 - dihedIdemE' K) :=
  fun h ↦ not_nonempty_iff.mpr isEmpty_dihedRightIdeal_equiv_one_sub_dihedIdemE_one_sub_dihedIdemE'
    (nonempty_dihedRightIdeal_linearEquiv_of_isConj
      isIdempotentElem_one_sub_dihedIdemE isIdempotentElem_one_sub_dihedIdemE' h)

/-- In characteristic different from `2`, $e'$ and $1 - e'$ are not conjugate in $K[D_\infty]$. -/
theorem not_isConj_dihedIdemE'_one_sub : ¬ IsConj (dihedIdemE' K) (1 - dihedIdemE' K) :=
  fun h ↦ not_nonempty_iff.mpr isEmpty_dihedRightIdeal_equiv_dihedIdemE'_one_sub
    (nonempty_dihedRightIdeal_linearEquiv_of_isConj
      isIdempotentElem_dihedIdemE' isIdempotentElem_one_sub_dihedIdemE' h)

end HomCalculationsAndPairwiseNonIso

/-! ### Complementary right ideals and failure of Krull--Schmidt -/

section ComplementaryDecompositions

section Ring

variable {K : Type*} [Ring K]

/-- Over a ring `K`, for any idempotent `x` in $K[D_\infty]$, `dihedRightIdeal x` and
`dihedRightIdeal (1 - x)` are complementary right submodules of $K[D_\infty]$. -/
theorem isCompl_dihedRightIdeal_one_sub {x : K[DihedralGroup 0]} (hx : IsIdempotentElem x) :
    IsCompl (dihedRightIdeal x) (dihedRightIdeal (1 - x)) := by
  refine ⟨Submodule.disjoint_def.mpr fun z hz hz' ↦ ?_, codisjoint_iff.mpr ?_⟩
  · have hxz : x * z = z := (mem_dihedRightIdeal_iff_mul_eq_self hx).mp hz
    have h1xz : (1 - x) * z = z := (mem_dihedRightIdeal_iff_mul_eq_self hx.one_sub).mp hz'
    calc
      z = x * z := hxz.symm
      _ = x * ((1 - x) * z) := by rw [h1xz]
      _ = (x * (1 - x)) * z := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hx.mul_one_sub_self, zero_mul]
  · rw [eq_top_iff]
    intro r _
    have hr : x * r + (1 - x) * r = r := by rw [sub_mul, one_mul, add_sub_cancel]
    exact hr ▸ Submodule.add_mem_sup
      (mem_dihedRightIdeal_iff.mpr ⟨r, rfl⟩) (mem_dihedRightIdeal_iff.mpr ⟨r, rfl⟩)

/-- Canonical right $K[D_\infty]$-linear direct-sum decomposition
`dihedRightIdeal x × dihedRightIdeal (1 - x) ≃ K[D_\infty]` for an idempotent `x`, sending
`(a, b) ↦ a + b` with inverse `r ↦ (x * r, (1 - x) * r)`. -/
noncomputable def dihedRightIdealProdEquivSelf {x : K[DihedralGroup 0]} (hx : IsIdempotentElem x) :
    (↥(dihedRightIdeal x) × ↥(dihedRightIdeal (1 - x))) ≃ₗ[K[DihedralGroup 0]ᵐᵒᵖ]
      K[DihedralGroup 0] where
  toFun p := (p.1 : K[DihedralGroup 0]) + (p.2 : K[DihedralGroup 0])
  invFun r := (⟨x * r, mem_dihedRightIdeal_iff.mpr ⟨r, rfl⟩⟩,
    ⟨(1 - x) * r, mem_dihedRightIdeal_iff.mpr ⟨r, rfl⟩⟩)
  left_inv p := by
    rcases p with ⟨a, b⟩
    have ha : x * (a : K[DihedralGroup 0]) = a := (mem_dihedRightIdeal_iff_mul_eq_self hx).mp a.2
    have hb : (1 - x) * (b : K[DihedralGroup 0]) = b :=
      (mem_dihedRightIdeal_iff_mul_eq_self hx.one_sub).mp b.2
    ext1 <;> refine Subtype.ext ?_
    · change x * ((a : K[DihedralGroup 0]) + b) = a
      rw [mul_add, ha, ← hb, ← mul_assoc, hx.mul_one_sub_self, zero_mul, add_zero]
    · change (1 - x) * ((a : K[DihedralGroup 0]) + b) = b
      rw [mul_add, ← ha, ← mul_assoc, hx.one_sub_mul_self, zero_mul, zero_add, hb]
  right_inv r := by change x * r + (1 - x) * r = r; rw [sub_mul, one_mul, add_sub_cancel]
  map_add' p q := by
    change ((p.1 : K[DihedralGroup 0]) + q.1) + ((p.2 : K[DihedralGroup 0]) + q.2) =
      ((p.1 : K[DihedralGroup 0]) + p.2) + ((q.1 : K[DihedralGroup 0]) + q.2)
    abel
  map_smul' a p := by
    change ((p.1 : K[DihedralGroup 0]) * a.unop) + ((p.2 : K[DihedralGroup 0]) * a.unop) =
      ((p.1 : K[DihedralGroup 0]) + p.2) * a.unop
    rw [add_mul]

@[simp, grind =]
theorem dihedRightIdealProdEquivSelf_apply {x : K[DihedralGroup 0]} (hx : IsIdempotentElem x)
    (p : ↥(dihedRightIdeal x) × ↥(dihedRightIdeal (1 - x))) :
    dihedRightIdealProdEquivSelf hx p = (p.1 : K[DihedralGroup 0]) + (p.2 : K[DihedralGroup 0]) :=
  (rfl)

@[simp, grind =]
theorem dihedRightIdealProdEquivSelf_symm_apply {x : K[DihedralGroup 0]} (hx : IsIdempotentElem x)
    (r : K[DihedralGroup 0]) :
    (dihedRightIdealProdEquivSelf hx).symm r =
      (⟨x * r, mem_dihedRightIdeal_iff.mpr ⟨r, rfl⟩⟩,
        ⟨(1 - x) * r, mem_dihedRightIdeal_iff.mpr ⟨r, rfl⟩⟩) := (rfl)

end Ring

section Field

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- Over a field `K` of characteristic different from `2`, $e R$ and $(1 - e) R$ are complementary
right submodules of $K[D_\infty]$. -/
theorem isCompl_dihedRightIdeal_dihedIdemE :
    IsCompl (dihedRightIdeal (dihedIdemE K)) (dihedRightIdeal (1 - dihedIdemE K)) :=
  isCompl_dihedRightIdeal_one_sub isIdempotentElem_dihedIdemE

/-- Over a field `K` of characteristic different from `2`, $e' R$ and $(1 - e') R$ are complementary
right submodules of $K[D_\infty]$. -/
theorem isCompl_dihedRightIdeal_dihedIdemE' :
    IsCompl (dihedRightIdeal (dihedIdemE' K)) (dihedRightIdeal (1 - dihedIdemE' K)) :=
  isCompl_dihedRightIdeal_one_sub isIdempotentElem_dihedIdemE'

/-- Direct-sum equality $e R \oplus (1 - e) R = e' R \oplus (1 - e') R$ in $K[D_\infty]$. -/
theorem sup_dihedRightIdeal_dihedIdemE_eq_dihedIdemE' :
    dihedRightIdeal (dihedIdemE K) ⊔ dihedRightIdeal (1 - dihedIdemE K) =
      dihedRightIdeal (dihedIdemE' K) ⊔ dihedRightIdeal (1 - dihedIdemE' K) := by
  rw [isCompl_dihedRightIdeal_dihedIdemE.sup_eq_top,
    isCompl_dihedRightIdeal_dihedIdemE'.sup_eq_top]

/-- Canonical right $K[D_\infty]$-linear equivalence between the two decompositions
$e R \times (1 - e) R$ and $e' R \times (1 - e') R$ of $K[D_\infty]$. -/
noncomputable def dihedRightIdealDecompositionEquiv :
    (↥(dihedRightIdeal (dihedIdemE K)) × ↥(dihedRightIdeal (1 - dihedIdemE K))) ≃ₗ[
        K[DihedralGroup 0]ᵐᵒᵖ]
      (↥(dihedRightIdeal (dihedIdemE' K)) × ↥(dihedRightIdeal (1 - dihedIdemE' K))) :=
  (dihedRightIdealProdEquivSelf isIdempotentElem_dihedIdemE).trans
    (dihedRightIdealProdEquivSelf isIdempotentElem_dihedIdemE').symm

@[simp, grind =]
theorem dihedRightIdealDecompositionEquiv_apply
    (p : ↥(dihedRightIdeal (dihedIdemE K)) × ↥(dihedRightIdeal (1 - dihedIdemE K))) :
    dihedRightIdealDecompositionEquiv p =
      (⟨dihedIdemE' K * ((p.1 : K[DihedralGroup 0]) + (p.2 : K[DihedralGroup 0])),
          mem_dihedRightIdeal_iff.mpr ⟨_, rfl⟩⟩,
        ⟨(1 - dihedIdemE' K) * ((p.1 : K[DihedralGroup 0]) + (p.2 : K[DihedralGroup 0])),
          mem_dihedRightIdeal_iff.mpr ⟨_, rfl⟩⟩) := (rfl)

@[simp, grind =]
theorem dihedRightIdealDecompositionEquiv_symm_apply
    (q : ↥(dihedRightIdeal (dihedIdemE' K)) × ↥(dihedRightIdeal (1 - dihedIdemE' K))) :
    dihedRightIdealDecompositionEquiv.symm q =
      (⟨dihedIdemE K * ((q.1 : K[DihedralGroup 0]) + (q.2 : K[DihedralGroup 0])),
          mem_dihedRightIdeal_iff.mpr ⟨_, rfl⟩⟩,
        ⟨(1 - dihedIdemE K) * ((q.1 : K[DihedralGroup 0]) + (q.2 : K[DihedralGroup 0])),
          mem_dihedRightIdeal_iff.mpr ⟨_, rfl⟩⟩) := (rfl)

end Field
end ComplementaryDecompositions
end MonoidAlgebra
end Papers.arxiv_2310_09591
end
