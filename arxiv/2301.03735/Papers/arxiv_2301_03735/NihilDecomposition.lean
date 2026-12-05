module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Yuji
Kobayashi and Sin-Ei Takahasi, "Multipliers and weak multipliers of algebras", arXiv:2301.03735
(v1), https://arxiv.org/abs/2301.03735v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2301_03735/README.md. -/

public import Papers.arxiv_2301_03735.Annihilators
public import Mathlib.Algebra.Module.Submodule.Pointwise

import Mathlib.Tactic.Abel

/-!
# Nihil Decomposition of Multipliers and Weak Multipliers

This module formalizes Section 3 of Yuji Kobayashi and Sin-Ei Takahasi,
*Multipliers and weak multipliers of algebras* (`arXiv:2301.03735v1`):

- For any complement $A = A_1 \oplus A_0$ (`IsCompl A₁ (biAnnihilator K A)`), every mapping
  $T : A \to A$ decomposes uniquely as $T = T_1 + T_0$ (`nihilFst`, `nihilSnd`) with
  $T_1(A) \subseteq A_1$ and $T_0(A) \subseteq A_0$.
- **Theorem 3.1**:
  - (i) $T \in M'(A) \iff T_1 \in M'(A)$, and if $T \in M'(A)$ then $T_1$ is linear with
    $T_1(A_0) = \{0\}$ (`nihil_isWeakMultiplier_iff`, `nihil_fst_isLinearMap`,
    `nihil_fst_eq_zero_of_mem_biAnnihilator`).
  - (ii) If $T_1 \in M(A)$ and $T_0(A^2) = \{0\}$ then $T \in M(A)$, and the converse holds when
    $A_1$ is a subalgebra (`nihil_isMultiplier_of_parts`, `nihil_isMultiplier_iff_of_subalgebra`).
  - (iii) When $A_1$ is a subalgebra, $\Phi(R) = \mu \circ R \circ \pi$ yields an algebra
    isomorphism $M(A_1) = LM(A_1) \simeq_{na} M_1(A)$ and a Jordan isomorphism
    $M'(A_1) = LM'(A_1) \simeq_{na} M'_1(A)$ (`nihilLiftMultiplierEquiv`,
    `nihilLiftWeakMultiplierEquiv`, `nihilLiftFun`), as well as the direct-sum decompositions
    (9) and (10) (`nihilWeakMultiplierEquiv`, `nihilWeakMultiplierSubalgEquiv`,
    `nihilMultiplierSubalgEquiv`).
- **Corollary 3.2**: $T = T_1 + R$ ($T_1 \in LM'_1(A)$, $R \in A_0^A$) is a multiplier iff
  $R(x_1 y_1) = x_1 T_1(y_1) - T_1(x_1 y_1)$ for all $x_1, y_1 \in A_1$
  (`nihil_isMultiplier_iff_eq`).

## Main declarations

- `Papers.arxiv_2301_03735.nihilProj`, `Papers.arxiv_2301_03735.nihilIdem`,
  `Papers.arxiv_2301_03735.nihilFst`, `Papers.arxiv_2301_03735.nihilSnd`,
  `Papers.arxiv_2301_03735.nihil_decomp_unique`
- `Papers.arxiv_2301_03735.nihil_isWeakMultiplier_iff`,
  `Papers.arxiv_2301_03735.nihil_fst_isLinearMap`,
  `Papers.arxiv_2301_03735.nihil_fst_eq_zero_of_mem_biAnnihilator`
- `Papers.arxiv_2301_03735.nihil_isMultiplier_of_parts`,
  `Papers.arxiv_2301_03735.nihil_isMultiplier_iff_of_subalgebra`
- `Papers.arxiv_2301_03735.rangeMultiplierSubalgebra`,
  `Papers.arxiv_2301_03735.rangeWeakMultiplierJordanSubalgebra`,
  `Papers.arxiv_2301_03735.rangeWeakMultiplierSubmodule`,
  `Papers.arxiv_2301_03735.zeroOnMulSquareSubmodule`
- `Papers.arxiv_2301_03735.nihilLiftMultiplierEquiv`,
  `Papers.arxiv_2301_03735.nihilLiftWeakMultiplierEquiv`,
  `Papers.arxiv_2301_03735.nihilLiftFun`
- `Papers.arxiv_2301_03735.nihilWeakMultiplierEquiv`,
  `Papers.arxiv_2301_03735.nihilWeakMultiplierSubalgEquiv`,
  `Papers.arxiv_2301_03735.nihilMultiplierSubalgEquiv`
- `Papers.arxiv_2301_03735.nihil_isMultiplier_iff_eq`

## Source correspondence

- `main.tex` (`arXiv:2301.03735v1`):
  - Section 3, Equations (6)–(8): `nihilProj`, `nihilIdem`, `nihilFst`, `nihilSnd`,
    `nihil_decomp_unique`, `zeroOnMulSquareSubmodule`
  - Section 3, Theorem 3.1: `nihil_isWeakMultiplier_iff`, `nihil_fst_isLinearMap`,
    `nihil_fst_eq_zero_of_mem_biAnnihilator`, `nihil_isMultiplier_of_parts`,
    `nihil_isMultiplier_iff_of_subalgebra`, `nihilLiftMultiplierEquiv`,
    `nihilLiftWeakMultiplierEquiv`, `nihilLiftFun`
  - Section 3, Equations (9)–(10): `nihilWeakMultiplierEquiv`, `nihilWeakMultiplierSubalgEquiv`,
    `nihilMultiplierSubalgEquiv`
  - Section 3, Corollary 3.2: `nihil_isMultiplier_iff_eq`

## Formalization Notes

None for Section 3.
-/

@[expose] public section

open PaperLib
open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2301_03735

section NihilDecomposition

variable {K A : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The linear projection $\pi : A \to A_1$ along $A_0$ for a nihil decomposition
$A = A_1 \oplus A_0$. -/
noncomputable def nihilProj {A₁ : Submodule K A} (hcompl : IsCompl A₁ (biAnnihilator K A)) :
    A →ₗ[K] A₁ :=
  Submodule.projectionOnto A₁ (biAnnihilator K A) hcompl

/-- The $A_1$-valued linear projection $\mu \circ \pi : A \to A$ onto $A_1$ along $A_0$. -/
noncomputable def nihilIdem {A₁ : Submodule K A} (hcompl : IsCompl A₁ (biAnnihilator K A)) :
    Module.End K A :=
  A₁.subtype.comp (nihilProj hcompl)

/-- The $A_1$-component $T_1 = (\mu \circ \pi) \circ T$ of a map $T : A \to A$ in a nihil
decomposition. -/
noncomputable def nihilFst {A₁ : Submodule K A} (hcompl : IsCompl A₁ (biAnnihilator K A))
    (T : A → A) : A → A :=
  fun x ↦ nihilIdem hcompl (T x)

/-- The $A_0$-component $T_0 = T - T_1$ of a map $T : A \to A$ in a nihil decomposition. -/
noncomputable def nihilSnd {A₁ : Submodule K A} (hcompl : IsCompl A₁ (biAnnihilator K A))
    (T : A → A) : A → A :=
  fun x ↦ T x - nihilFst hcompl T x

theorem nihilProj_def {A₁ : Submodule K A} (hcompl : IsCompl A₁ (biAnnihilator K A)) :
    nihilProj hcompl = Submodule.projectionOnto A₁ (biAnnihilator K A) hcompl := rfl

theorem nihilIdem_def {A₁ : Submodule K A} (hcompl : IsCompl A₁ (biAnnihilator K A)) :
    nihilIdem hcompl = A₁.subtype.comp (nihilProj hcompl) := rfl

theorem nihilFst_def {A₁ : Submodule K A} (hcompl : IsCompl A₁ (biAnnihilator K A))
    (T : A → A) (x : A) : nihilFst hcompl T x = nihilIdem hcompl (T x) := rfl

theorem nihilSnd_def {A₁ : Submodule K A} (hcompl : IsCompl A₁ (biAnnihilator K A))
    (T : A → A) (x : A) : nihilSnd hcompl T x = T x - nihilFst hcompl T x := rfl

@[simp, grind =]
theorem nihilProj_of_mem {A₁ : Submodule K A} (hcompl : IsCompl A₁ (biAnnihilator K A))
    {x : A} (hx : x ∈ A₁) : nihilProj hcompl x = ⟨x, hx⟩ :=
  Submodule.projectionOnto_apply_left hcompl ⟨x, hx⟩

@[simp, grind =]
theorem nihilProj_of_mem_biAnnihilator {A₁ : Submodule K A}
    (hcompl : IsCompl A₁ (biAnnihilator K A)) {x : A} (hx : x ∈ biAnnihilator K A) :
    nihilProj hcompl x = 0 :=
  Submodule.projectionOnto_apply_right hcompl ⟨x, hx⟩

@[simp, grind =]
theorem nihilIdem_of_mem {A₁ : Submodule K A} (hcompl : IsCompl A₁ (biAnnihilator K A))
    {x : A} (hx : x ∈ A₁) : nihilIdem hcompl x = x := by
  simp [nihilIdem_def, nihilProj_of_mem hcompl hx]

@[simp, grind =]
theorem nihilIdem_of_mem_biAnnihilator {A₁ : Submodule K A}
    (hcompl : IsCompl A₁ (biAnnihilator K A)) {x : A} (hx : x ∈ biAnnihilator K A) :
    nihilIdem hcompl x = 0 := by
  simp [nihilIdem_def, nihilProj_of_mem_biAnnihilator hcompl hx]

/-- `nihilIdem hcompl x` always lies in `A₁`. -/
theorem nihilIdem_mem {A₁ : Submodule K A} (hcompl : IsCompl A₁ (biAnnihilator K A)) (x : A) :
    nihilIdem hcompl x ∈ A₁ :=
  (nihilProj hcompl x).2

/-- `x - nihilIdem hcompl x` always lies in `biAnnihilator K A`. -/
theorem sub_nihilIdem_mem_biAnnihilator {A₁ : Submodule K A}
    (hcompl : IsCompl A₁ (biAnnihilator K A)) (x : A) :
    x - nihilIdem hcompl x ∈ biAnnihilator K A := by
  have hx : x ∈ A₁ ⊔ biAnnihilator K A := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hx with ⟨a₁, ha₁, a₀, ha₀, rfl⟩
  rw [map_add, nihilIdem_of_mem hcompl ha₁, nihilIdem_of_mem_biAnnihilator hcompl ha₀, add_zero,
    add_sub_cancel_left]
  exact ha₀

/-- `nihilFst hcompl T x` always lies in `A₁`. -/
theorem nihilFst_mem {A₁ : Submodule K A} (hcompl : IsCompl A₁ (biAnnihilator K A))
    (T : A → A) (x : A) : nihilFst hcompl T x ∈ A₁ :=
  nihilIdem_mem hcompl (T x)

/-- `nihilSnd hcompl T x` always lies in `biAnnihilator K A`. -/
theorem nihilSnd_mem_biAnnihilator {A₁ : Submodule K A}
    (hcompl : IsCompl A₁ (biAnnihilator K A)) (T : A → A) (x : A) :
    nihilSnd hcompl T x ∈ biAnnihilator K A :=
  sub_nihilIdem_mem_biAnnihilator hcompl (T x)

@[simp]
theorem nihilFst_add_nihilSnd {A₁ : Submodule K A} (hcompl : IsCompl A₁ (biAnnihilator K A))
    (T : A → A) (x : A) : nihilFst hcompl T x + nihilSnd hcompl T x = T x :=
  add_sub_cancel _ _

/-- Uniqueness of the nihil decomposition $T = T_1 + T_0$ with $T_1(A) \subseteq A_1$ and
$T_0(A) \subseteq A_0$. -/
theorem nihil_decomp_unique {A₁ : Submodule K A} (hcompl : IsCompl A₁ (biAnnihilator K A))
    {T T₁ T₀ : A → A} (hsum : ∀ x, T x = T₁ x + T₀ x)
    (h₁ : ∀ x, T₁ x ∈ A₁) (h₀ : ∀ x, T₀ x ∈ biAnnihilator K A) :
    T₁ = nihilFst hcompl T ∧ T₀ = nihilSnd hcompl T := by
  have hfst : ∀ x, nihilFst hcompl T x = T₁ x := fun x ↦ by
    rw [nihilFst_def, hsum x, map_add, nihilIdem_of_mem hcompl (h₁ x),
      nihilIdem_of_mem_biAnnihilator hcompl (h₀ x), add_zero]
  refine ⟨funext fun x ↦ (hfst x).symm, funext fun x ↦ ?_⟩
  rw [nihilSnd_def, hfst x, hsum x, add_sub_cancel_left]

/-- Right factor in a product depends only on its $A_1$-component. -/
theorem mul_nihilIdem_eq {A₁ : Submodule K A} (hcompl : IsCompl A₁ (biAnnihilator K A))
    (x y : A) : x * nihilIdem hcompl y = x * y := by
  have h := (sub_nihilIdem_mem_biAnnihilator hcompl y).2 x
  rw [mul_sub, sub_eq_zero] at h
  exact h.symm

/-- Left factor in a product depends only on its $A_1$-component. -/
theorem nihilIdem_mul_eq {A₁ : Submodule K A} (hcompl : IsCompl A₁ (biAnnihilator K A))
    (x y : A) : nihilIdem hcompl x * y = x * y := by
  have h := (sub_nihilIdem_mem_biAnnihilator hcompl x).1 y
  rw [sub_mul, sub_eq_zero] at h
  exact h.symm

/-- Theorem 3.1(i), first part: $T$ is a weak multiplier iff its $A_1$-component $T_1$ is a weak
multiplier. -/
theorem nihil_isWeakMultiplier_iff {A₁ : Submodule K A}
    (hcompl : IsCompl A₁ (biAnnihilator K A)) (T : A → A) :
    IsWeakMultiplier T ↔ IsWeakMultiplier (nihilFst hcompl T) := by
  constructor
  · intro hT x y
    rw [nihilFst_def, nihilFst_def, mul_nihilIdem_eq hcompl, nihilIdem_mul_eq hcompl]
    exact hT x y
  · intro hT₁ x y
    have h := hT₁ x y
    rw [nihilFst_def, nihilFst_def, mul_nihilIdem_eq hcompl, nihilIdem_mul_eq hcompl] at h
    exact h

/-- Theorem 3.1(i), second part: If $T$ is a weak multiplier, then $T_1$ is $K$-linear. -/
theorem nihil_fst_isLinearMap {A₁ : Submodule K A} (hcompl : IsCompl A₁ (biAnnihilator K A))
    {T : A → A} (hT : IsWeakMultiplier T) : IsLinearMap K (nihilFst hcompl T) := by
  apply isLinearMap_of_disjoint_biAnnihilator ((nihil_isWeakMultiplier_iff hcompl T).mp hT)
  have hle : Submodule.span K (Set.range (nihilFst hcompl T)) ≤ A₁ := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact nihilFst_mem hcompl T x
  exact le_bot_iff.mp ((inf_le_inf_right _ hle).trans hcompl.inf_eq_bot.le)

/-- Theorem 3.1(i), third part: If $T$ is a weak multiplier, then $T_1(A_0) = \{0\}$. -/
theorem nihil_fst_eq_zero_of_mem_biAnnihilator {A₁ : Submodule K A}
    (hcompl : IsCompl A₁ (biAnnihilator K A)) {T : A → A} (hT : IsWeakMultiplier T)
    {x : A} (hx : x ∈ biAnnihilator K A) : nihilFst hcompl T x = 0 := by
  have h1 : nihilFst hcompl T x ∈ A₁ := nihilFst_mem hcompl T x
  have h2 : nihilFst hcompl T x ∈ biAnnihilator K A :=
    mapsTo_biAnnihilator_of_isWeakMultiplier ((nihil_isWeakMultiplier_iff hcompl T).mp hT) hx
  have hbot : nihilFst hcompl T x ∈ (⊥ : Submodule K A) := hcompl.inf_eq_bot ▸ ⟨h1, h2⟩
  simpa using hbot

/-- Theorem 3.1(ii), sufficiency: If $T_1$ is a multiplier and $T_0(A^2) = \{0\}$, then $T$ is a
multiplier. -/
theorem nihil_isMultiplier_of_parts {A₁ : Submodule K A}
    (hcompl : IsCompl A₁ (biAnnihilator K A)) {T : A → A}
    (h₁ : IsMultiplier (nihilFst hcompl T))
    (h₀ : ∀ z ∈ mulSquareSet A, nihilSnd hcompl T z = 0) :
    IsMultiplier T := by
  have h0M : IsMultiplier (nihilSnd hcompl T) :=
    (isMultiplier_iff_of_range_le_biAnnihilator (nihilSnd_mem_biAnnihilator hcompl T)).mpr h₀
  have hsum : T = fun x ↦ nihilFst hcompl T x + nihilSnd hcompl T x :=
    funext fun x ↦ (nihilFst_add_nihilSnd hcompl T x).symm
  rw [hsum]
  exact h₁.add h0M

/-- Theorem 3.1(ii), full equivalence when $A_1$ is a non-unital subalgebra of $A$. -/
theorem nihil_isMultiplier_iff_of_subalgebra {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A)) (T : A → A) :
    IsMultiplier T ↔
      IsMultiplier (nihilFst hcompl T) ∧ ∀ z ∈ mulSquareSet A, nihilSnd hcompl T z = 0 := by
  constructor
  · intro hT
    have h0 : ∀ x y : A, nihilSnd hcompl T (x * y) = 0 := by
      intro x y
      have hmul_mem : nihilIdem hcompl x * nihilFst hcompl T y ∈ A₁.toSubmodule :=
        A₁.mul_mem (nihilIdem_mem hcompl x) (nihilFst_mem hcompl T y)
      have heq : nihilSnd hcompl T (x * y) =
          nihilIdem hcompl x * nihilFst hcompl T y - nihilFst hcompl T (x * y) := by
        rw [nihilIdem_mul_eq hcompl, nihilFst_def, mul_nihilIdem_eq hcompl, (hT x y).1,
          nihilSnd_def]
      have hmem1 : nihilSnd hcompl T (x * y) ∈ A₁.toSubmodule := by
        rw [heq]; exact A₁.toSubmodule.sub_mem hmul_mem (nihilFst_mem hcompl T (x * y))
      have hbot : nihilSnd hcompl T (x * y) ∈ (⊥ : Submodule K A) :=
        hcompl.inf_eq_bot ▸ ⟨hmem1, nihilSnd_mem_biAnnihilator hcompl T (x * y)⟩
      simpa using hbot
    refine ⟨?_, fun _ ⟨x, y, hxy⟩ ↦ hxy ▸ h0 x y⟩
    intro x y
    have hxy : nihilFst hcompl T (x * y) = T (x * y) := by
      have := nihilFst_add_nihilSnd hcompl T (x * y)
      rw [h0 x y, add_zero] at this; exact this
    rw [hxy, nihilFst_def, nihilFst_def, mul_nihilIdem_eq hcompl, nihilIdem_mul_eq hcompl]
    exact hT x y
  · rintro ⟨h₁, h₀⟩
    exact nihil_isMultiplier_of_parts hcompl h₁ h₀

/-- The subspace $M_1(A) = \{T \in M(A) \mid T(A) \subseteq A_1\}$ of multipliers taking values in
$A_1$, bundled as a non-unital subalgebra of `Module.End K A`. -/
def rangeMultiplierSubalgebra (A₁ : NonUnitalSubalgebra K A) :
    NonUnitalSubalgebra K (Module.End K A) where
  carrier := {T | IsMultiplier T ∧ ∀ x, T x ∈ A₁}
  add_mem' hT hU := ⟨hT.1.add hU.1, fun x ↦ A₁.add_mem (hT.2 x) (hU.2 x)⟩
  zero_mem' := ⟨isMultiplier_zero, fun _ ↦ A₁.zero_mem⟩
  smul_mem' c _ hT := ⟨hT.1.smul c, fun x ↦ A₁.smul_mem c (hT.2 x)⟩
  mul_mem' hT hU := ⟨hT.1.comp hU.1, fun _ ↦ hT.2 _⟩

@[simp, grind =]
theorem mem_rangeMultiplierSubalgebra {A₁ : NonUnitalSubalgebra K A} {T : Module.End K A} :
    T ∈ rangeMultiplierSubalgebra A₁ ↔ IsMultiplier T ∧ ∀ x, T x ∈ A₁ := Iff.rfl

/-- The Jordan subalgebra $M'_1(A) = \{T \in M'(A) \mid T(A) \subseteq A_1\}$ inside
`AntiCommutator (Module.End K A)`. -/
def rangeWeakMultiplierJordanSubalgebra (A₁ : NonUnitalSubalgebra K A) :
    NonUnitalSubalgebra K (AntiCommutator (Module.End K A)) where
  carrier := {T | IsWeakMultiplier (⇑(AntiCommutator.ofAntiComm T)) ∧
    ∀ x, AntiCommutator.ofAntiComm T x ∈ A₁}
  add_mem' hT hU := ⟨hT.1.add hU.1, fun x ↦ A₁.add_mem (hT.2 x) (hU.2 x)⟩
  zero_mem' := ⟨isWeakMultiplier_zero, fun _ ↦ A₁.zero_mem⟩
  smul_mem' c _ hT := ⟨hT.1.smul c, fun x ↦ A₁.smul_mem c (hT.2 x)⟩
  mul_mem' hT hU := ⟨hT.1.jordanMul hU.1, fun _ ↦ A₁.add_mem (hT.2 _) (hU.2 _)⟩

@[simp, grind =]
theorem mem_rangeWeakMultiplierJordanSubalgebra {A₁ : NonUnitalSubalgebra K A}
    {T : AntiCommutator (Module.End K A)} :
    T ∈ rangeWeakMultiplierJordanSubalgebra A₁ ↔
      IsWeakMultiplier (⇑(AntiCommutator.ofAntiComm T)) ∧
        ∀ x, AntiCommutator.ofAntiComm T x ∈ A₁ := Iff.rfl

/-- The projection $\pi : A \to A_1$ typed with codomain `↥A₁` when $A_1$ is a non-unital
subalgebra. -/
noncomputable def nihilProjSubalg {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A)) : A →ₗ[K] A₁ where
  toFun x := ⟨(nihilProj hcompl x : A), (nihilProj hcompl x).2⟩
  map_add' x y := Subtype.ext (by change nihilIdem hcompl (x + y) = _; exact map_add _ x y)
  map_smul' c x := Subtype.ext (by change nihilIdem hcompl (c • x) = _; exact map_smul _ c x)

@[simp, grind =]
theorem coe_nihilProjSubalg {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A)) (x : A) :
    (nihilProjSubalg hcompl x : A) = nihilIdem hcompl x := rfl

@[simp, grind =]
theorem nihilProjSubalg_coe {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A)) (x : A₁) :
    nihilProjSubalg hcompl (x : A) = x :=
  Subtype.ext (nihilIdem_of_mem hcompl x.2)

/-- When $A_1$ is a non-unital subalgebra with $A = A_1 \oplus A_0$, $\pi : A \to A_1$ is a
multiplicative homomorphism (used in Theorem 3.1(iii)). -/
theorem nihilProjSubalg_mul {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A)) (x y : A) :
    nihilProjSubalg hcompl (x * y) = nihilProjSubalg hcompl x * nihilProjSubalg hcompl y := by
  apply Subtype.ext
  have h1 : x * y = (nihilIdem hcompl x) * (nihilIdem hcompl y) := by
    rw [nihilIdem_mul_eq hcompl, mul_nihilIdem_eq hcompl]
  have hmem : nihilIdem hcompl x * nihilIdem hcompl y ∈ A₁.toSubmodule :=
    A₁.mul_mem (nihilIdem_mem hcompl x) (nihilIdem_mem hcompl y)
  calc
    (nihilProjSubalg hcompl (x * y) : A) = nihilIdem hcompl (x * y) := rfl
    _ = nihilIdem hcompl (nihilIdem hcompl x * nihilIdem hcompl y) := by rw [h1]
    _ = nihilIdem hcompl x * nihilIdem hcompl y := nihilIdem_of_mem hcompl hmem
    _ = ((nihilProjSubalg hcompl x * nihilProjSubalg hcompl y : A₁) : A) := rfl

/-- The raw lifting map $\Phi(R) = \mu \circ R \circ \pi$ on $A_1^{A_1}$. -/
noncomputable def nihilLiftFun {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A)) (R : A₁ → A₁) : A → A :=
  fun x ↦ (R (nihilProjSubalg hcompl x) : A)

@[simp, grind =]
theorem nihilLiftFun_apply {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A)) (R : A₁ → A₁) (x : A) :
    nihilLiftFun hcompl R x = (R (nihilProjSubalg hcompl x) : A) := rfl

/-- The lifting map $\Phi(S) = \mu \circ S \circ \pi$ on linear endomorphisms of a subalgebra
$A_1$. -/
noncomputable def nihilLiftEnd {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A)) (S : Module.End K A₁) :
    Module.End K A where
  toFun x := (S (nihilProjSubalg hcompl x) : A)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp, grind =]
theorem nihilLiftEnd_apply {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A))
    (S : Module.End K A₁) (x : A) :
    nihilLiftEnd hcompl S x = (S (nihilProjSubalg hcompl x) : A) := rfl

/-- For a subalgebra $A_1$ with $A = A_1 \oplus A_0$, $(A_1)_0 = \{0\}$. -/
theorem biAnnihilator_eq_bot_of_isCompl {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A)) :
    biAnnihilator K A₁ = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_bot]
  have ha0 : (a : A) ∈ biAnnihilator K A := by
    rw [mem_biAnnihilator]
    constructor
    · intro x
      rw [← mul_nihilIdem_eq hcompl (a : A) x]
      exact congrArg Subtype.val (ha.1 (nihilProjSubalg hcompl x))
    · intro x
      rw [← nihilIdem_mul_eq hcompl x (a : A)]
      exact congrArg Subtype.val (ha.2 (nihilProjSubalg hcompl x))
  have hbot : (a : A) ∈ (⊥ : Submodule K A) := hcompl.inf_eq_bot ▸ ⟨a.2, ha0⟩
  exact Subtype.ext (by simpa using hbot)

/-- Every weak multiplier of $A_1$ is linear when $A_1$ is a subalgebra complement of $A_0$. -/
theorem isLinearMap_of_isWeakMultiplier_compl {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A)) {S : A₁ → A₁}
    (hS : IsWeakMultiplier S) : IsLinearMap K S :=
  isLinearMap_of_biAnnihilator_eq_bot hS (biAnnihilator_eq_bot_of_isCompl hcompl)

/-- `nihilLiftFun hcompl R` is a weak multiplier iff `R` is a weak multiplier on `A₁`. -/
theorem isWeakMultiplier_nihilLiftFun_iff {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A)) (R : A₁ → A₁) :
    IsWeakMultiplier (nihilLiftFun hcompl R) ↔ IsWeakMultiplier R := by
  constructor
  · intro h a b
    apply Subtype.ext
    simpa [nihilLiftFun_apply, nihilProjSubalg_coe] using h (a : A) (b : A)
  · intro h x y
    have h1 : x * nihilLiftFun hcompl R y =
        ((nihilProjSubalg hcompl x * R (nihilProjSubalg hcompl y) : A₁) : A) := by
      rw [← nihilIdem_mul_eq hcompl x]; rfl
    have h2 : nihilLiftFun hcompl R x * y =
        ((R (nihilProjSubalg hcompl x) * nihilProjSubalg hcompl y : A₁) : A) := by
      rw [← mul_nihilIdem_eq hcompl _ y]; rfl
    rw [h1, h2]
    exact congrArg Subtype.val (h (nihilProjSubalg hcompl x) (nihilProjSubalg hcompl y))

/-- `nihilLiftFun hcompl R` is a multiplier iff `R` is a multiplier on `A₁`. -/
theorem isMultiplier_nihilLiftFun_iff {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A)) (R : A₁ → A₁) :
    IsMultiplier (nihilLiftFun hcompl R) ↔ IsMultiplier R := by
  constructor
  · intro h a b
    have h' := h (a : A) (b : A)
    simp only [nihilLiftFun_apply, nihilProjSubalg_coe] at h'
    have hmul : (nihilProjSubalg hcompl ((a : A) * (b : A))) = a * b := by
      rw [nihilProjSubalg_mul hcompl, nihilProjSubalg_coe, nihilProjSubalg_coe]
    rw [hmul] at h'
    exact ⟨Subtype.ext h'.1, Subtype.ext h'.2⟩
  · intro h x y
    have h1 : x * nihilLiftFun hcompl R y =
        ((nihilProjSubalg hcompl x * R (nihilProjSubalg hcompl y) : A₁) : A) := by
      rw [← nihilIdem_mul_eq hcompl x]; rfl
    have h2 : nihilLiftFun hcompl R (x * y) =
        ((R (nihilProjSubalg hcompl x * nihilProjSubalg hcompl y) : A₁) : A) := by
      rw [nihilLiftFun_apply, nihilProjSubalg_mul hcompl]
    have h3 : nihilLiftFun hcompl R x * y =
        ((R (nihilProjSubalg hcompl x) * nihilProjSubalg hcompl y : A₁) : A) := by
      rw [← mul_nihilIdem_eq hcompl _ y]; rfl
    rw [h1, h2, h3]
    exact ⟨congrArg Subtype.val (h (nihilProjSubalg hcompl x) (nihilProjSubalg hcompl y)).1,
      congrArg Subtype.val (h (nihilProjSubalg hcompl x) (nihilProjSubalg hcompl y)).2⟩

/-- Theorem 3.1(iii), multipliers: When $A_1$ is a non-unital subalgebra with $A = A_1 \oplus A_0$,
$\Phi(S) = \mu \circ S \circ \pi$ gives a non-unital algebra isomorphism
$LM(A_1) \simeq_{na} M_1(A)$. -/
noncomputable def nihilLiftMultiplierEquiv {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A)) :
    (linearMultiplierSubalgebra K A₁) ≃ₙₐ[K] rangeMultiplierSubalgebra A₁ where
  toFun S :=
    ⟨nihilLiftEnd hcompl S.1,
      ⟨(isMultiplier_nihilLiftFun_iff hcompl S.1).mpr S.2,
        fun x ↦ (S.1 (nihilProjSubalg hcompl x)).2⟩⟩
  invFun T :=
    ⟨(nihilProjSubalg hcompl).comp
        (T.1.comp (A₁.toSubmodule.subtype.comp A₁.toSubmoduleEquiv.symm.toLinearMap)),
      fun x y ↦ by
      have h1 : ((x * nihilProjSubalg hcompl (T.1 y) : A₁) : A) = (x : A) * T.1 y := by
        change (x : A) * nihilIdem hcompl (T.1 y) = (x : A) * T.1 y
        rw [nihilIdem_of_mem hcompl (T.2.2 y)]
      have h2 : ((nihilProjSubalg hcompl (T.1 (x * y)) : A₁) : A) = T.1 ((x : A) * y) := by
        change nihilIdem hcompl (T.1 ((x : A) * y)) = T.1 ((x : A) * y)
        rw [nihilIdem_of_mem hcompl (T.2.2 _)]
      have h3 : ((nihilProjSubalg hcompl (T.1 x) * y : A₁) : A) = T.1 x * (y : A) := by
        change nihilIdem hcompl (T.1 x) * (y : A) = T.1 x * (y : A)
        rw [nihilIdem_of_mem hcompl (T.2.2 x)]
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · change ((x * nihilProjSubalg hcompl (T.1 y) : A₁) : A) =
          ((nihilProjSubalg hcompl (T.1 (x * y)) : A₁) : A)
        rw [h1, h2]; exact (T.2.1 x y).1
      · change ((nihilProjSubalg hcompl (T.1 (x * y)) : A₁) : A) =
          ((nihilProjSubalg hcompl (T.1 x) * y : A₁) : A)
        rw [h2, h3]; exact (T.2.1 x y).2⟩
  left_inv S := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    change nihilProjSubalg hcompl (S.1 (nihilProjSubalg hcompl (x : A)) : A) = S.1 x
    rw [nihilProjSubalg_coe, nihilProjSubalg_coe]
  right_inv T := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    have hT0 : T.1 (x - nihilIdem hcompl x) = 0 := by
      have hbot : T.1 (x - nihilIdem hcompl x) ∈ (⊥ : Submodule K A) :=
        hcompl.inf_eq_bot ▸ ⟨T.2.2 _, mapsTo_biAnnihilator_of_isWeakMultiplier
          T.2.1.isWeakMultiplier (sub_nihilIdem_mem_biAnnihilator hcompl x)⟩
      simpa using hbot
    have hTeq : T.1 (nihilIdem hcompl x) = T.1 x := by
      rw [map_sub, sub_eq_zero] at hT0; exact hT0.symm
    change nihilIdem hcompl (T.1 (nihilIdem hcompl x)) = T.1 x
    rw [hTeq, nihilIdem_of_mem hcompl (T.2.2 x)]
  map_mul' S U := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    change (S.1 (U.1 (nihilProjSubalg hcompl x)) : A) =
      (S.1 (nihilProjSubalg hcompl (U.1 (nihilProjSubalg hcompl x) : A)) : A)
    rw [nihilProjSubalg_coe]
  map_add' _ _ := by apply Subtype.ext; apply LinearMap.ext; intro _; rfl
  map_smul' _ _ := by apply Subtype.ext; apply LinearMap.ext; intro _; rfl

@[simp, grind =]
theorem nihilLiftMultiplierEquiv_apply {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A))
    (S : linearMultiplierSubalgebra K A₁) (x : A) :
    (nihilLiftMultiplierEquiv hcompl S : Module.End K A) x =
      (S.1 (nihilProjSubalg hcompl x) : A) := rfl

/-- Theorem 3.1(iii), weak multipliers: When $A_1$ is a non-unital subalgebra with
$A = A_1 \oplus A_0$, $\Phi(S) = \mu \circ S \circ \pi$ gives a Jordan algebra isomorphism
$LM'(A_1) \simeq_{na} M'_1(A)$. -/
noncomputable def nihilLiftWeakMultiplierEquiv {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A)) :
    (linearWeakMultiplierJordanSubalgebra K A₁) ≃ₙₐ[K]
      rangeWeakMultiplierJordanSubalgebra A₁ where
  toFun S :=
    ⟨AntiCommutator.toAntiComm (nihilLiftEnd hcompl (AntiCommutator.ofAntiComm S.1)),
      ⟨(isWeakMultiplier_nihilLiftFun_iff hcompl (⇑(AntiCommutator.ofAntiComm S.1))).mpr S.2,
        fun x ↦ (AntiCommutator.ofAntiComm S.1 (nihilProjSubalg hcompl x)).2⟩⟩
  invFun T :=
    ⟨AntiCommutator.toAntiComm
        ((nihilProjSubalg hcompl).comp
          ((AntiCommutator.ofAntiComm T.1).comp
            (A₁.toSubmodule.subtype.comp A₁.toSubmoduleEquiv.symm.toLinearMap))),
      fun x y ↦ by
        have h1 : ((x * nihilProjSubalg hcompl (AntiCommutator.ofAntiComm T.1 y) : A₁) : A) =
            (x : A) * AntiCommutator.ofAntiComm T.1 y := by
          change (x : A) * nihilIdem hcompl (AntiCommutator.ofAntiComm T.1 y) = _
          rw [nihilIdem_of_mem hcompl (T.2.2 y)]
        have h2 : ((nihilProjSubalg hcompl (AntiCommutator.ofAntiComm T.1 x) * y : A₁) : A) =
            AntiCommutator.ofAntiComm T.1 x * (y : A) := by
          change nihilIdem hcompl (AntiCommutator.ofAntiComm T.1 x) * (y : A) = _
          rw [nihilIdem_of_mem hcompl (T.2.2 x)]
        apply Subtype.ext
        change ((x * nihilProjSubalg hcompl (AntiCommutator.ofAntiComm T.1 y) : A₁) : A) =
          ((nihilProjSubalg hcompl (AntiCommutator.ofAntiComm T.1 x) * y : A₁) : A)
        rw [h1, h2]; exact T.2.1 x y⟩
  left_inv S := by
    apply Subtype.ext; apply AntiCommutator.ext; apply LinearMap.ext; intro x
    change nihilProjSubalg hcompl
      (AntiCommutator.ofAntiComm S.1 (nihilProjSubalg hcompl (x : A)) : A) =
      AntiCommutator.ofAntiComm S.1 x
    rw [nihilProjSubalg_coe, nihilProjSubalg_coe]
  right_inv T := by
    apply Subtype.ext; apply AntiCommutator.ext; apply LinearMap.ext; intro x
    have hT0 : AntiCommutator.ofAntiComm T.1 (x - nihilIdem hcompl x) = 0 := by
      have hbot : AntiCommutator.ofAntiComm T.1 (x - nihilIdem hcompl x) ∈ (⊥ : Submodule K A) :=
        hcompl.inf_eq_bot ▸ ⟨T.2.2 _, mapsTo_biAnnihilator_of_isWeakMultiplier
          T.2.1 (sub_nihilIdem_mem_biAnnihilator hcompl x)⟩
      simpa using hbot
    have hTeq : AntiCommutator.ofAntiComm T.1 (nihilIdem hcompl x) =
        AntiCommutator.ofAntiComm T.1 x := by
      rw [map_sub, sub_eq_zero] at hT0; exact hT0.symm
    change nihilIdem hcompl (AntiCommutator.ofAntiComm T.1 (nihilIdem hcompl x)) =
      AntiCommutator.ofAntiComm T.1 x
    rw [hTeq, nihilIdem_of_mem hcompl (T.2.2 x)]
  map_mul' S U := by
    apply Subtype.ext; apply AntiCommutator.ext; apply LinearMap.ext; intro x
    change (AntiCommutator.ofAntiComm S.1
        (AntiCommutator.ofAntiComm U.1 (nihilProjSubalg hcompl x)) : A) +
      (AntiCommutator.ofAntiComm U.1
        (AntiCommutator.ofAntiComm S.1 (nihilProjSubalg hcompl x)) : A) =
      (AntiCommutator.ofAntiComm S.1
        (nihilProjSubalg hcompl
          (AntiCommutator.ofAntiComm U.1 (nihilProjSubalg hcompl x) : A)) : A) +
      (AntiCommutator.ofAntiComm U.1
        (nihilProjSubalg hcompl
          (AntiCommutator.ofAntiComm S.1 (nihilProjSubalg hcompl x) : A)) : A)
    rw [nihilProjSubalg_coe, nihilProjSubalg_coe]
  map_add' _ _ := by apply Subtype.ext; apply AntiCommutator.ext; apply LinearMap.ext; intro _; rfl
  map_smul' c S := by
    apply Subtype.ext; apply AntiCommutator.ext; apply LinearMap.ext; intro x
    change (c • (AntiCommutator.ofAntiComm S.1 (nihilProjSubalg hcompl x)) : A₁).1 =
      c • ((AntiCommutator.ofAntiComm S.1 (nihilProjSubalg hcompl x)) : A)
    rfl

@[simp, grind =]
theorem nihilLiftWeakMultiplierEquiv_apply {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A))
    (S : linearWeakMultiplierJordanSubalgebra K A₁) (x : A) :
    AntiCommutator.ofAntiComm (nihilLiftWeakMultiplierEquiv hcompl S :
      AntiCommutator (Module.End K A)) x =
      (AntiCommutator.ofAntiComm S.1 (nihilProjSubalg hcompl x) : A) := rfl

/-- Corollary 3.2: Let $T = T_1 + R$ with $T_1 \in LM'_1(A)$ and $R(A) \subseteq A_0$. Then $T$
is a weak multiplier, and $T$ is a multiplier iff $R(x_1 y_1) = x_1 T_1(y_1) - T_1(x_1 y_1)$ for
all $x_1, y_1 \in A_1$. -/
theorem nihil_isMultiplier_iff_eq {A₁ : Submodule K A}
    (hcompl : IsCompl A₁ (biAnnihilator K A))
    {T₁ : Module.End K A} (hT₁w : IsWeakMultiplier T₁) (hT₁r : ∀ x, T₁ x ∈ A₁)
    {R : A → A} (hRr : ∀ x, R x ∈ biAnnihilator K A) :
    IsMultiplier (fun x ↦ T₁ x + R x) ↔
      ∀ x₁ ∈ A₁, ∀ y₁ ∈ A₁, R (x₁ * y₁) = x₁ * T₁ y₁ - T₁ (x₁ * y₁) := by
  have hT₁0 : ∀ a ∈ biAnnihilator K A, T₁ a = 0 := fun a ha ↦ by
    have hbot : T₁ a ∈ (⊥ : Submodule K A) :=
      hcompl.inf_eq_bot ▸ ⟨hT₁r a, mapsTo_biAnnihilator_of_isWeakMultiplier hT₁w ha⟩
    simpa using hbot
  have hT₁idem : ∀ x : A, T₁ (nihilIdem hcompl x) = T₁ x := fun x ↦ by
    have h := hT₁0 (x - nihilIdem hcompl x) (sub_nihilIdem_mem_biAnnihilator hcompl x)
    rw [map_sub, sub_eq_zero] at h; exact h.symm
  have hTw : IsWeakMultiplier (fun x ↦ T₁ x + R x) :=
    hT₁w.add (isWeakMultiplier_of_range_le_biAnnihilator hRr)
  rw [isMultiplier_iff_isWeakMultiplier_and_map_mul]
  constructor
  · rintro ⟨_, hmul⟩ x₁ hx₁ y₁ hy₁
    have h := hmul x₁ y₁
    rw [mul_add, (hRr y₁).2 x₁, add_zero] at h
    exact eq_sub_of_add_eq' h
  · intro hR
    refine ⟨hTw, fun x y ↦ ?_⟩
    have hxy : x * y = nihilIdem hcompl x * nihilIdem hcompl y := by
      rw [nihilIdem_mul_eq hcompl, mul_nihilIdem_eq hcompl]
    have hRHS : x * (T₁ y + R y) = nihilIdem hcompl x * T₁ (nihilIdem hcompl y) := by
      rw [mul_add, (hRr y).2 x, add_zero, hT₁idem y, nihilIdem_mul_eq hcompl]
    rw [hxy, hRHS, hR (nihilIdem hcompl x) (nihilIdem_mem hcompl x)
      (nihilIdem hcompl y) (nihilIdem_mem hcompl y), add_sub_cancel]

/-- The $K$-submodule $LM'_1(A) = \{T \in LM'(A) \mid T(A) \subseteq A_1\}$. -/
def rangeWeakMultiplierSubmodule (A₁ : Submodule K A) : Submodule K (Module.End K A) where
  carrier := {T | IsWeakMultiplier T ∧ ∀ x, T x ∈ A₁}
  add_mem' hT hU := ⟨hT.1.add hU.1, fun x ↦ A₁.add_mem (hT.2 x) (hU.2 x)⟩
  zero_mem' := ⟨isWeakMultiplier_zero, fun _ ↦ A₁.zero_mem⟩
  smul_mem' c _ hT := ⟨hT.1.smul c, fun x ↦ A₁.smul_mem c (hT.2 x)⟩

@[simp, grind =]
theorem mem_rangeWeakMultiplierSubmodule {A₁ : Submodule K A} {T : Module.End K A} :
    T ∈ rangeWeakMultiplierSubmodule A₁ ↔ IsWeakMultiplier T ∧ ∀ x, T x ∈ A₁ := Iff.rfl

/-- Equation (9): For any nihil decomposition $A = A_1 \oplus A_0$, $M'(A) \simeq_K LM'_1(A) \times
(A \to A_0)$ via $T \mapsto (T_1, T_0)$. -/
noncomputable def nihilWeakMultiplierEquiv {A₁ : Submodule K A}
    (hcompl : IsCompl A₁ (biAnnihilator K A)) :
    weakMultiplierSubmodule K A ≃ₗ[K]
      rangeWeakMultiplierSubmodule A₁ × (A → biAnnihilator K A) where
  toFun T :=
    (⟨(nihil_fst_isLinearMap hcompl T.2).mk' (nihilFst hcompl T.1),
        (nihil_isWeakMultiplier_iff hcompl T.1).mp T.2, nihilFst_mem hcompl T.1⟩,
      fun x ↦ ⟨nihilSnd hcompl T.1 x, nihilSnd_mem_biAnnihilator hcompl T.1 x⟩)
  invFun p :=
    ⟨⟨fun x ↦ p.1.1 x + (p.2 x : A)⟩,
      p.1.2.1.add (isWeakMultiplier_of_range_le_biAnnihilator fun x ↦ (p.2 x).2)⟩
  left_inv T := by
    apply Subtype.ext; apply FunMap.ext; intro x
    exact nihilFst_add_nihilSnd hcompl T.1 x
  right_inv p := by
    ext x
    · have huniq := nihil_decomp_unique hcompl (T := fun y ↦ p.1.1 y + (p.2 y : A))
        (fun _ ↦ rfl) p.1.2.2 fun y ↦ (p.2 y).2
      exact congrFun huniq.1.symm x
    · have huniq := nihil_decomp_unique hcompl (T := fun y ↦ p.1.1 y + (p.2 y : A))
        (fun _ ↦ rfl) p.1.2.2 fun y ↦ (p.2 y).2
      exact congrFun huniq.2.symm x
  map_add' T U := by
    ext x
    · change nihilIdem hcompl (T.1 x + U.1 x) = nihilIdem hcompl (T.1 x) + nihilIdem hcompl (U.1 x)
      exact map_add (nihilIdem hcompl) _ _
    · change (T.1 x + U.1 x) - nihilIdem hcompl (T.1 x + U.1 x) =
        (T.1 x - nihilIdem hcompl (T.1 x)) + (U.1 x - nihilIdem hcompl (U.1 x))
      rw [map_add]; abel
  map_smul' c T := by
    ext x
    · change nihilIdem hcompl (c • T.1 x) = c • nihilIdem hcompl (T.1 x)
      exact map_smul (nihilIdem hcompl) _ _
    · change c • T.1 x - nihilIdem hcompl (c • T.1 x) = c • (T.1 x - nihilIdem hcompl (T.1 x))
      rw [map_smul, smul_sub]

@[simp, grind =]
theorem nihilWeakMultiplierEquiv_apply_fst {A₁ : Submodule K A}
    (hcompl : IsCompl A₁ (biAnnihilator K A)) (T : weakMultiplierSubmodule K A) (x : A) :
    ((nihilWeakMultiplierEquiv hcompl T).1 : Module.End K A) x = nihilFst hcompl T.1 x := rfl

@[simp, grind =]
theorem nihilWeakMultiplierEquiv_apply_snd {A₁ : Submodule K A}
    (hcompl : IsCompl A₁ (biAnnihilator K A)) (T : weakMultiplierSubmodule K A) (x : A) :
    ((nihilWeakMultiplierEquiv hcompl T).2 x : A) = nihilSnd hcompl T.1 x := rfl

@[simp, grind =]
theorem nihilWeakMultiplierEquiv_symm_apply {A₁ : Submodule K A}
    (hcompl : IsCompl A₁ (biAnnihilator K A))
    (p : rangeWeakMultiplierSubmodule A₁ × (A → biAnnihilator K A)) (x : A) :
    ((nihilWeakMultiplierEquiv hcompl).symm p : FunMap A) x = p.1.1 x + (p.2 x : A) := rfl

variable (K A) in
/-- The $K$-submodule $\{T \in A_0^A \mid T(A^2) = \{0\}\}$ from equations (8) and (10). -/
def zeroOnMulSquareSubmodule : Submodule K (A → biAnnihilator K A) where
  carrier := {R | ∀ z ∈ mulSquareSet A, (R z : A) = 0}
  add_mem' hR hS z hz := by simp [hR z hz, hS z hz]
  zero_mem' _ _ := rfl
  smul_mem' c R hR z hz := by simp [hR z hz]

@[simp, grind =]
theorem mem_zeroOnMulSquareSubmodule {R : A → biAnnihilator K A} :
    R ∈ zeroOnMulSquareSubmodule K A ↔ ∀ z ∈ mulSquareSet A, (R z : A) = 0 := Iff.rfl

/-- Equation (10), weak multipliers: When $A_1$ is a subalgebra with $A = A_1 \oplus A_0$,
$M'(A) \simeq_K LM'(A_1) \times (A \to A_0)$. -/
noncomputable def nihilWeakMultiplierSubalgEquiv {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A)) :
    weakMultiplierSubmodule K A ≃ₗ[K]
      linearWeakMultiplierSubmodule K A₁ × (A → biAnnihilator K A) where
  toFun T :=
    (⟨{ toFun := fun x ↦ nihilProjSubalg hcompl (T.1 (x : A))
        map_add' := fun x y ↦ Subtype.ext <|
          (nihil_fst_isLinearMap hcompl T.2).map_add _ _
        map_smul' := fun c x ↦ Subtype.ext <|
          (nihil_fst_isLinearMap hcompl T.2).map_smul _ _ },
      fun x y ↦ Subtype.ext <| by
        change (x : A) * nihilIdem hcompl (T.1 y) = nihilIdem hcompl (T.1 x) * (y : A)
        rw [mul_nihilIdem_eq hcompl, nihilIdem_mul_eq hcompl]
        exact T.2 x y⟩,
      fun x ↦ ⟨nihilSnd hcompl T.1 x, nihilSnd_mem_biAnnihilator hcompl T.1 x⟩)
  invFun p :=
    ⟨⟨fun x ↦ (p.1.1 (nihilProjSubalg hcompl x) : A) + (p.2 x : A)⟩,
      ((isWeakMultiplier_nihilLiftFun_iff hcompl p.1.1).mpr p.1.2).add
        (isWeakMultiplier_of_range_le_biAnnihilator fun x ↦ (p.2 x).2)⟩
  left_inv T := by
    apply Subtype.ext; apply FunMap.ext; intro x
    have hL := nihil_fst_isLinearMap hcompl T.2
    have h0 := nihil_fst_eq_zero_of_mem_biAnnihilator hcompl T.2
      (sub_nihilIdem_mem_biAnnihilator hcompl x)
    have hTeq : nihilFst hcompl T.1 (nihilIdem hcompl x) = nihilFst hcompl T.1 x := by
      have hsub := hL.map_sub x (nihilIdem hcompl x)
      rw [h0] at hsub; exact (sub_eq_zero.mp hsub.symm).symm
    change nihilFst hcompl T.1 (nihilIdem hcompl x) + nihilSnd hcompl T.1 x = T.1 x
    rw [hTeq, nihilFst_add_nihilSnd]
  right_inv p := by
    ext x
    · change (nihilIdem hcompl ((p.1.1 (nihilProjSubalg hcompl (x : A)) : A) +
          (p.2 (x : A) : A))) = (p.1.1 x : A)
      rw [map_add, nihilIdem_of_mem hcompl (p.1.1 _).2,
        nihilIdem_of_mem_biAnnihilator hcompl (p.2 _).2, add_zero, nihilProjSubalg_coe]
    · change ((p.1.1 (nihilProjSubalg hcompl x) : A) + (p.2 x : A)) -
          nihilIdem hcompl ((p.1.1 (nihilProjSubalg hcompl x) : A) + (p.2 x : A)) = (p.2 x : A)
      rw [map_add, nihilIdem_of_mem hcompl (p.1.1 _).2,
        nihilIdem_of_mem_biAnnihilator hcompl (p.2 _).2, add_zero, add_sub_cancel_left]
  map_add' T U := by
    ext x
    · change nihilIdem hcompl (T.1 (x : A) + U.1 (x : A)) =
        nihilIdem hcompl (T.1 (x : A)) + nihilIdem hcompl (U.1 (x : A))
      exact map_add (nihilIdem hcompl) _ _
    · change (T.1 x + U.1 x) - nihilIdem hcompl (T.1 x + U.1 x) =
        (T.1 x - nihilIdem hcompl (T.1 x)) + (U.1 x - nihilIdem hcompl (U.1 x))
      rw [map_add]; abel
  map_smul' c T := by
    ext x
    · change nihilIdem hcompl (c • T.1 (x : A)) = c • nihilIdem hcompl (T.1 (x : A))
      exact map_smul (nihilIdem hcompl) _ _
    · change c • T.1 x - nihilIdem hcompl (c • T.1 x) = c • (T.1 x - nihilIdem hcompl (T.1 x))
      rw [map_smul, smul_sub]

@[simp, grind =]
theorem nihilWeakMultiplierSubalgEquiv_apply_fst {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A))
    (T : weakMultiplierSubmodule K A) (x : A₁) :
    ((nihilWeakMultiplierSubalgEquiv hcompl T).1 : Module.End K A₁) x =
      nihilProjSubalg hcompl (T.1 (x : A)) := rfl

@[simp, grind =]
theorem nihilWeakMultiplierSubalgEquiv_apply_snd {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A))
    (T : weakMultiplierSubmodule K A) (x : A) :
    ((nihilWeakMultiplierSubalgEquiv hcompl T).2 x : A) = nihilSnd hcompl T.1 x := rfl

@[simp, grind =]
theorem nihilWeakMultiplierSubalgEquiv_symm_apply {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A))
    (p : linearWeakMultiplierSubmodule K A₁ × (A → biAnnihilator K A)) (x : A) :
    ((nihilWeakMultiplierSubalgEquiv hcompl).symm p : FunMap A) x =
      (p.1.1 (nihilProjSubalg hcompl x) : A) + (p.2 x : A) := rfl

/-- Equation (10), multipliers: When $A_1$ is a subalgebra with $A = A_1 \oplus A_0$,
$M(A) \simeq_K LM(A_1) \times \{T \in (A_0)^A \mid T(A^2) = \{0\}\}$. -/
noncomputable def nihilMultiplierSubalgEquiv {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A)) :
    multiplierSubmodule K A ≃ₗ[K]
      linearMultiplierSubalgebra K A₁ × zeroOnMulSquareSubmodule K A where
  toFun T :=
    let w := nihilWeakMultiplierSubalgEquiv hcompl ⟨T.1, T.2.isWeakMultiplier⟩
    (⟨w.1.1, fun x y ↦ by
        have hM := (nihil_isMultiplier_iff_of_subalgebra hcompl T.1).mp T.2
        have h1 : ((x * w.1.1 y : A₁) : A) = (x : A) * nihilFst hcompl T.1 y := rfl
        have h2 : ((w.1.1 (x * y) : A₁) : A) = nihilFst hcompl T.1 ((x : A) * y) := rfl
        have h3 : ((w.1.1 x * y : A₁) : A) = nihilFst hcompl T.1 x * (y : A) := rfl
        exact ⟨Subtype.ext (by rw [h1, h2]; exact (hM.1 x y).1),
          Subtype.ext (by rw [h2, h3]; exact (hM.1 x y).2)⟩⟩,
      ⟨w.2, fun z hz ↦ ((nihil_isMultiplier_iff_of_subalgebra hcompl T.1).mp T.2).2 z hz⟩)
  invFun p :=
    ⟨(nihilWeakMultiplierSubalgEquiv hcompl).symm
        (⟨p.1.1, fun x y ↦ (p.1.2 x y).1.trans (p.1.2 x y).2⟩, p.2.1),
      ((isMultiplier_nihilLiftFun_iff hcompl p.1.1).mpr p.1.2).add
        ((isMultiplier_iff_of_range_le_biAnnihilator fun x ↦ (p.2.1 x).2).mpr p.2.2)⟩
  left_inv T := by
    apply Subtype.ext; apply FunMap.ext; intro x
    have hL := (nihilWeakMultiplierSubalgEquiv hcompl).left_inv ⟨T.1, T.2.isWeakMultiplier⟩
    exact congrArg (fun q : weakMultiplierSubmodule K A ↦ q.1 x) hL
  right_inv p := by
    have hR := (nihilWeakMultiplierSubalgEquiv hcompl).right_inv
      (⟨p.1.1, fun x y ↦ (p.1.2 x y).1.trans (p.1.2 x y).2⟩, p.2.1)
    ext x
    · exact congrArg (fun q ↦ (q.1.1 x : A)) hR
    · exact congrArg (fun q ↦ (q.2 x : A)) hR
  map_add' T U := by
    ext x
    · change nihilIdem hcompl (T.1 (x : A) + U.1 (x : A)) =
        nihilIdem hcompl (T.1 (x : A)) + nihilIdem hcompl (U.1 (x : A))
      exact map_add (nihilIdem hcompl) _ _
    · change (T.1 x + U.1 x) - nihilIdem hcompl (T.1 x + U.1 x) =
        (T.1 x - nihilIdem hcompl (T.1 x)) + (U.1 x - nihilIdem hcompl (U.1 x))
      rw [map_add]; abel
  map_smul' c T := by
    ext x
    · change nihilIdem hcompl (c • T.1 (x : A)) = c • nihilIdem hcompl (T.1 (x : A))
      exact map_smul (nihilIdem hcompl) _ _
    · change c • T.1 x - nihilIdem hcompl (c • T.1 x) = c • (T.1 x - nihilIdem hcompl (T.1 x))
      rw [map_smul, smul_sub]

@[simp, grind =]
theorem nihilMultiplierSubalgEquiv_apply_fst {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A))
    (T : multiplierSubmodule K A) (x : A₁) :
    ((nihilMultiplierSubalgEquiv hcompl T).1 : Module.End K A₁) x =
      nihilProjSubalg hcompl (T.1 (x : A)) := rfl

@[simp, grind =]
theorem nihilMultiplierSubalgEquiv_apply_snd {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A))
    (T : multiplierSubmodule K A) (x : A) :
    ((nihilMultiplierSubalgEquiv hcompl T).2.1 x : A) = nihilSnd hcompl T.1 x := rfl

@[simp, grind =]
theorem nihilMultiplierSubalgEquiv_symm_apply {A₁ : NonUnitalSubalgebra K A}
    (hcompl : IsCompl A₁.toSubmodule (biAnnihilator K A))
    (p : linearMultiplierSubalgebra K A₁ × zeroOnMulSquareSubmodule K A) (x : A) :
    ((nihilMultiplierSubalgEquiv hcompl).symm p : FunMap A) x =
      (p.1.1 (nihilProjSubalg hcompl x) : A) + (p.2.1 x : A) := rfl

end NihilDecomposition

end Papers.arxiv_2301_03735
