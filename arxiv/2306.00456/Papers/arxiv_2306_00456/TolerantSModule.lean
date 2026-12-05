module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Caterina Consani,
   "Riemann-Roch for the ring $\mathbb Z$", arXiv:2306.00456, https://arxiv.org/abs/2306.00456,
   DOI: https://doi.org/10.5802/crmath.543. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SegalGammaSet.ToleranceModule
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card

/-!
# Subset-Sum $\mathbb{S}$-Modules, $\|H\mathbb{R}\|_1$-Action, and $\mathbb{S}$-Dimension

Formalizes Section 2 of Connes and Consani, *Riemann--Roch for the ring
$\mathbb{Z}$* (`arXiv:2306.00456`, lines 184--251) by instantiating the general constructions in
`PaperLib.AlgebraicTopology.SegalGammaSet.ToleranceModule`:

- **Lemma 2.1 (`\label{xlem}`, `\eqref{xdefn}`)**: for any additive commutative monoid $A$ and any
  subset $X \subseteq A$ with $0 \in X$, the subset-sum condition
  $(HA)_X(k_+) = \{ a \in A^k \mid \forall Z \subseteq k_+,\ \sum_{j \in Z} a_j \in X \}$ defines a
  sub-$\mathbb{S}$-module $(HA)_X \subseteq HA$.
- **Proposition 2.2 (`\label{higherspm}`, `\eqref{xdefnr}`)**: for $r \ge 0$ and
  $X = [-r, r] \subseteq \mathbb{R}$,
  $(H\mathbb{R})_{[-r, r]}(k_+) = \{ a \in \mathbb{R}^k \mid \sum_{a_j > 0} a_j \le r,\
  \sum_{a_j < 0} (-a_j) \le r \}$, and multiplication in $H\mathbb{R}$ restricts to a left
  action of the $\mathbb{S}$-algebra $\|H\mathbb{R}\|_1$ on $(H\mathbb{R})_{[-r, r]}$.
- **Definition 2.3 (`\label{generator}`, `\eqref{defnsum}`)**: tolerance spaces $\mathcal{T}$,
  pointed tolerance spaces $\mathcal{T}_*$, tolerant $\mathbb{S}$-modules $\Gamma\mathcal{T}_*$,
  $\mathbb{S}$-generating sets, and $\mathbb{S}$-dimension $\dim_{\mathbb{S}}(E, \mathcal{R})$,
  together with isomorphism invariance and pullback invariance along level-$1$ surjections.

## Source correspondence
From `RRZ.tex` Section 2 (`\label{sect1}`, lines 184--251):
- Lemma 2.1 (`\label{xlem}`, `\eqref{xdefn}`, lines 192--206).
- Proposition 2.2 (`\label{higherspm}`, `\eqref{xdefnr}`, lines 208--230).
- Partial sums `\eqref{defnsum}` and Definition 2.3 (`\label{generator}`, lines 232--251).
-/

@[expose] public section

namespace Papers.arxiv_2306_00456

open CategoryTheory SegalGammaSet

universe u

/-! ### Section 1: Subset-Sum Sub-$\mathbb{S}$-Modules $(HA)_X$ (Lemma 2.1) -/

section SubsetSum

/-- Predicate asserting that every subset sum $\sum_{j \in Z} a_j$ of $a : \mathrm{Fin}\,k \to A$
belongs to $X \subseteq A$. -/
abbrev IsSubsetSumIn {A : Type u} [AddCommMonoid A] (X : Set A) {k : ℕ} (a : Fin k → A) : Prop :=
  SegalGammaSet.IsSubsetSumIn X a

lemma isSubsetSumIn_def {A : Type u} [AddCommMonoid A] (X : Set A) {k : ℕ} (a : Fin k → A) :
    IsSubsetSumIn X a ↔ ∀ Z : Finset (Fin k), ∑ j ∈ Z, a j ∈ X :=
  SegalGammaSet.isSubsetSumIn_def X a

lemma isSubsetSumIn_iff {A : Type u} [AddCommMonoid A] (X : Set A) {k : ℕ} (a : Fin k → A) :
    IsSubsetSumIn X a ↔ ∀ Z : Finset (Fin k), ∑ j ∈ Z, a j ∈ X :=
  SegalGammaSet.isSubsetSumIn_iff X a

/-- Every coordinate of a tuple satisfying `IsSubsetSumIn X` lies in $X$ (`\eqref{xdefn}`). -/
lemma forall_mem_of_isSubsetSumIn {A : Type u} [AddCommMonoid A] {X : Set A} {k : ℕ}
    {a : Fin k → A} (ha : IsSubsetSumIn X a) (i : Fin k) : a i ∈ X :=
  SegalGammaSet.forall_mem_of_isSubsetSumIn ha i

/-- The zero tuple satisfies `IsSubsetSumIn X` whenever $0 \in X$. -/
lemma isSubsetSumIn_zero {A : Type u} [AddCommMonoid A] {X : Set A} (hX : (0 : A) ∈ X) (k : ℕ) :
    IsSubsetSumIn X (0 : Fin k → A) :=
  SegalGammaSet.isSubsetSumIn_zero hX k

/-- Monotonicity of `IsSubsetSumIn` with respect to subset inclusion $X \subseteq Y$. -/
lemma isSubsetSumIn_mono {A : Type u} [AddCommMonoid A] {X Y : Set A} (hXY : X ⊆ Y) {k : ℕ}
    {a : Fin k → A} (ha : IsSubsetSumIn X a) : IsSubsetSumIn Y a :=
  SegalGammaSet.isSubsetSumIn_mono hXY ha

/-- Fiber-sum pushforward along any morphism $f : k_+ \to \ell_+$ in $\Gamma^{\mathrm{op}}$
preserves `IsSubsetSumIn X`. -/
theorem isSubsetSumIn_emMapFun {A : Type u} [AddCommMonoid A] {X : Set A} {k ℓ : ℕ}
    (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) {a : Fin k → A} (ha : IsSubsetSumIn X a) :
    IsSubsetSumIn X (emMapFun f a) :=
  SegalGammaSet.isSubsetSumIn_emMapFun f ha

/-- **Lemma 2.1 (`\label{xlem}`, `\eqref{xdefn}`)**: subset-sum sub-$\mathbb{S}$-module
$(HA)_X \subseteq HA$. -/
abbrev subsetSumSubSModule (A : Type u) [AddCommMonoid A] (X : Set A) (hX : (0 : A) ∈ X) :
    SubSModule (emSModule A) :=
  SegalGammaSet.subsetSumSubSModule A X hX

lemma subsetSumSubSModule_def (A : Type u) [AddCommMonoid A] (X : Set A) (hX : (0 : A) ∈ X)
    (k : ℕ) :
    (subsetSumSubSModule A X hX).carrier k = {a : Fin k → A | IsSubsetSumIn X a} :=
  SegalGammaSet.subsetSumSubSModule_def A X hX k

lemma mem_subsetSumSubSModule_iff {A : Type u} [AddCommMonoid A] {X : Set A}
    (hX : (0 : A) ∈ X) {k : ℕ} {a : Fin k → A} :
    a ∈ (subsetSumSubSModule A X hX).carrier k ↔ IsSubsetSumIn X a :=
  SegalGammaSet.mem_subsetSumSubSModule_iff hX

/-- Inclusion monotonicity $X \subseteq Y \implies (HA)_X \le (HA)_Y$. -/
lemma subsetSumSubSModule_mono {A : Type u} [AddCommMonoid A] {X Y : Set A}
    (hX : (0 : A) ∈ X) (hY : (0 : A) ∈ Y) (hXY : X ⊆ Y) :
    subsetSumSubSModule A X hX ≤ subsetSumSubSModule A Y hY :=
  SegalGammaSet.subsetSumSubSModule_mono hX hY hXY

/-- Inclusion $(HA)_X(k_+) \subseteq X^k$ (`\eqref{xdefn}`). -/
lemma subsetSumSubSModule_subset_pi {A : Type u} [AddCommMonoid A] (X : Set A)
    (hX : (0 : A) ∈ X) (k : ℕ) :
    (subsetSumSubSModule A X hX).carrier k ⊆ Set.pi Set.univ (fun _ ↦ X) :=
  fun _ ha i _ ↦ forall_mem_of_isSubsetSumIn ((mem_subsetSumSubSModule_iff hX).mp ha) i

/-- The underlying $\mathbb{S}$-module $(HA)_X$ of `subsetSumSubSModule A X hX`. -/
abbrev subsetSumSModule (A : Type u) [AddCommMonoid A] (X : Set A) (hX : (0 : A) ∈ X) :
    SModule.{u} :=
  SegalGammaSet.subsetSumSModule A X hX

lemma subsetSumSModule_def (A : Type u) [AddCommMonoid A] (X : Set A) (hX : (0 : A) ∈ X) :
    subsetSumSModule A X hX = (subsetSumSubSModule A X hX).toSModule :=
  SegalGammaSet.subsetSumSModule_def A X hX

lemma subsetSumSModule_obj (A : Type u) [AddCommMonoid A] (X : Set A)
    (hX : (0 : A) ∈ X) (k : ℕ) :
    (subsetSumSModule A X hX).obj k = (subsetSumSubSModule A X hX).carrier k :=
  SegalGammaSet.subsetSumSModule_obj A X hX k

lemma subsetSumSModule_zero_val (A : Type u) [AddCommMonoid A] (X : Set A)
    (hX : (0 : A) ∈ X) (k : ℕ) :
    ((subsetSumSModule A X hX).zero k).1 = (0 : Fin k → A) :=
  SegalGammaSet.subsetSumSModule_zero_val A X hX k

lemma subsetSumSModule_map_val (A : Type u) [AddCommMonoid A] (X : Set A)
    (hX : (0 : A) ∈ X) {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ)
    (a : (subsetSumSModule A X hX).obj k) :
    ((subsetSumSModule A X hX).map f a).1 = emMapFun f a.1 :=
  SegalGammaSet.subsetSumSModule_map_val A X hX f a

/-- Canonical level-$1$ identification $(HA)_X(1_+) \simeq X$. -/
abbrev subsetSumObjOneEquiv {A : Type u} [AddCommMonoid A] {X : Set A} (hX : (0 : A) ∈ X) :
    (subsetSumSModule A X hX).obj 1 ≃ X :=
  SegalGammaSet.subsetSumObjOneEquiv hX

lemma subsetSumObjOneEquiv_apply {A : Type u} [AddCommMonoid A] {X : Set A}
    (hX : (0 : A) ∈ X) (a : (subsetSumSModule A X hX).obj 1) :
    ((subsetSumObjOneEquiv hX a : X) : A) = a.1 0 :=
  SegalGammaSet.subsetSumObjOneEquiv_apply hX a

lemma subsetSumObjOneEquiv_symm_apply {A : Type u} [AddCommMonoid A] {X : Set A}
    (hX : (0 : A) ∈ X) (x : X) (i : Fin 1) :
    (((subsetSumObjOneEquiv hX).symm x).1 : Fin 1 → A) i = x.1 :=
  SegalGammaSet.subsetSumObjOneEquiv_symm_apply hX x i

/-- Symmetric subset-sum sub-$\mathbb{S}[\pm 1]$-module $(HA)_X \subseteq HA$. -/
abbrev subsetSumSubSpmModule (A : Type u) [AddCommGroup A] (X : Set A) (hX0 : (0 : A) ∈ X)
    (hXneg : ∀ x ∈ X, -x ∈ X) : SubSpmModule (emSpmModule A) :=
  SegalGammaSet.subsetSumSubSpmModule A X hX0 hXneg

/-- Characterization of partial sums (`\eqref{defnsum}`, `SModule.IsPartialSum`) in $(HA)_X$. -/
theorem subsetSumSModule_isPartialSum_iff {A : Type u} [AddCommMonoid A] {X : Set A}
    (hX : (0 : A) ∈ X) {k : ℕ} (xs : Fin k → (subsetSumSModule A X hX).obj 1)
    (y : (subsetSumSModule A X hX).obj 1) :
    (subsetSumSModule A X hX).IsPartialSum xs y ↔
      y.1 0 = ∑ i : Fin k, (xs i).1 0 ∧ IsSubsetSumIn X (fun i : Fin k ↦ (xs i).1 0) :=
  SegalGammaSet.subsetSumSModule_isPartialSum_iff hX xs y

end SubsetSum

/-! ### Section 2: Symmetric Real Intervals and $\|H\mathbb{R}\|_1$-Action (Proposition 2.2) -/

section RealSymmetricInterval

/-- **Equation `\eqref{normdefn}`**: the $\ell^1$-norm sub-$\mathbb{S}[\pm 1]$-module
$\|HA\|_\lambda \subseteq HA$ for a seminormed abelian group $A$ and $\lambda \ge 0$. -/
abbrev normSubSpmModule (A : Type u) [SeminormedAddCommGroup A] (r : ℝ) (hr : 0 ≤ r) :
    SubSpmModule (emSpmModule A) :=
  _root_.normSubSpmModule A r hr

lemma normSubSpmModule_def (A : Type u) [SeminormedAddCommGroup A] (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    (normSubSpmModule A r hr).carrier k = {a : Fin k → A | ∑ j : Fin k, ‖a j‖ ≤ r} :=
  rfl

/-- **Proposition 2.2(i) (`\label{higherspm}`, `\eqref{xdefnr}`)**: characterization of
$(H\mathbb{R})_{[-r, r]}(k_+)$ via positive- and negative-part sums. -/
theorem mem_subsetSumSubSModule_real_Icc_iff {r : ℝ} (hr : 0 ≤ r) {k : ℕ} (a : Fin k → ℝ) :
    a ∈ (subsetSumSubSModule ℝ (Set.Icc (-r) r)
      (Set.mem_Icc.mpr ⟨neg_nonpos.mpr hr, hr⟩)).carrier k ↔
      (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ 0 < a j), a j) ≤ r ∧
        (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ a j < 0), (-a j)) ≤ r :=
  SegalGammaSet.mem_subsetSumSubSModule_real_Icc_iff hr a

/-- The unit-ball $\mathbb{S}$-algebra $\|HR\|_1 \subseteq HR$. -/
abbrev normOneSAlgebra (R : Type u) [SeminormedRing R] [NormOneClass R] : SAlgebra.{u} :=
  SegalGammaSet.normOneSAlgebra R

lemma normOneSAlgebra_def (R : Type u) [SeminormedRing R] [NormOneClass R] (k : ℕ) :
    (normOneSAlgebra R).obj k = (normSubSpmModule R 1 zero_le_one).carrier k :=
  SegalGammaSet.normOneSAlgebra_def R k

lemma normOneSAlgebra_mul_val (R : Type u) [SeminormedRing R] [NormOneClass R]
    {k ℓ : ℕ} (x : (normOneSAlgebra R).obj k) (y : (normOneSAlgebra R).obj ℓ) :
    (((normOneSAlgebra R).mul x y : (normSubSpmModule R 1 zero_le_one).carrier (k * ℓ)).1) =
      (emSAlgebra R).mul (x : (normSubSpmModule R 1 zero_le_one).carrier k).1
        (y : (normSubSpmModule R 1 zero_le_one).carrier ℓ).1 :=
  SegalGammaSet.normOneSAlgebra_mul_val R x y

/-- The normed $\mathbb{S}$-algebra $\|H\mathbb{R}\|_1$. -/
noncomputable abbrev normRealOneSAlgebra : SAlgebra.{0} := SegalGammaSet.normRealOneSAlgebra

lemma normRealOneSAlgebra_def : normRealOneSAlgebra = normOneSAlgebra ℝ :=
  SegalGammaSet.normRealOneSAlgebra_def

/-- Left module structure over an $\mathbb{S}$-algebra $A$ on an $\mathbb{S}$-module $M$. -/
abbrev SAlgebraModule (A : SAlgebra.{u}) (M : SModule.{u}) : Type (u + 1) :=
  SegalGammaSet.SAlgebraModule A M

theorem mul_real_Icc_mem {r : ℝ} (hr : 0 ≤ r) {k ℓ : ℕ}
    {α : Fin k → ℝ} (hα : ∑ i : Fin k, ‖α i‖ ≤ 1)
    {a : Fin ℓ → ℝ}
    (ha : a ∈ (subsetSumSubSModule ℝ (Set.Icc (-r) r)
      (Set.mem_Icc.mpr ⟨neg_nonpos.mpr hr, hr⟩)).carrier ℓ) :
    (fun p : Fin (k * ℓ) ↦ (emSAlgebra ℝ).mul α a p) ∈
      (subsetSumSubSModule ℝ (Set.Icc (-r) r)
        (Set.mem_Icc.mpr ⟨neg_nonpos.mpr hr, hr⟩)).carrier (k * ℓ) :=
  SegalGammaSet.mul_real_Icc_mem hr hα ha

/-- **Proposition 2.2(ii)**: left action of $\|H\mathbb{R}\|_1$ on
$(H\mathbb{R})_{[-r, r]}$ for $r \ge 0$. -/
noncomputable abbrev normRealOneActRealIcc (r : ℝ) (hr : 0 ≤ r) :
    SAlgebraModule normRealOneSAlgebra
      (subsetSumSModule ℝ (Set.Icc (-r) r) (Set.mem_Icc.mpr ⟨neg_nonpos.mpr hr, hr⟩)) :=
  SegalGammaSet.normRealOneActRealIcc r hr

lemma normRealOneActRealIcc_act_val (r : ℝ) (hr : 0 ≤ r) {k ℓ : ℕ}
    (α : normRealOneSAlgebra.obj k)
    (a : (subsetSumSModule ℝ (Set.Icc (-r) r)
      (Set.mem_Icc.mpr ⟨neg_nonpos.mpr hr, hr⟩)).obj ℓ) :
    ((normRealOneActRealIcc r hr).act α a).1 =
      (emSAlgebra ℝ).mul (α : (normSubSpmModule ℝ 1 zero_le_one).carrier k).1 a.1 :=
  SegalGammaSet.normRealOneActRealIcc_act_val r hr α a

end RealSymmetricInterval

/-! ### Section 3: Tolerance Spaces, Tolerant $\mathbb{S}$-Modules, and $\dim_{\mathbb{S}}$
(Definition 2.3) -/

section TolerantSModules

/-- A tolerance space $(X, \mathcal{R})$ in $\mathcal{T}$ (`RRZ.tex` line 239). -/
abbrev ToleranceSpace : Type (u + 1) := SegalGammaSet.ToleranceSpace.{u}

/-- A pointed tolerance space $(X, x_0, \mathcal{R})$ in $\mathcal{T}_*$ (`RRZ.tex` line 242). -/
abbrev PointedToleranceSpace : Type (u + 1) := SegalGammaSet.PointedToleranceSpace.{u}

/-- A tolerant $\mathbb{S}$-module in $\Gamma\mathcal{T}_*$ (`RRZ.tex` line 242). -/
abbrev GammaTolerance : Type (u + 1) := SegalGammaSet.GammaTolerance.{u}

/-- Diagonal tolerance functor $\Delta : \mathbb{S}\text{-Mod} \⥤ \Gamma\mathcal{T}_*$. -/
abbrev diagGammaTolerance : SModule.{u} ⥤ GammaTolerance.{u} :=
  SegalGammaSet.diagGammaTolerance.{u}

lemma diagGammaTolerance_obj_toSModule (M : SModule.{u}) :
    (diagGammaTolerance.obj M).toSModule = M :=
  SegalGammaSet.diagGammaTolerance_obj_toSModule M

lemma diagGammaTolerance_rel_iff (M : SModule.{u}) (k : ℕ) (x y : M.obj k) :
    (diagGammaTolerance.obj M).Rel k x y ↔ x = y :=
  SegalGammaSet.diagGammaTolerance_rel_iff M k x y

/-- Metric tolerant $\mathbb{S}$-module $(HA, d)_r \in \Gamma\mathcal{T}_*$ associated to a
seminormed abelian group $A$ and threshold $r \ge 0$. -/
abbrev metricTolerantModule {A : Type u} [SeminormedAddCommGroup A]
    (r : ℝ) (hr : 0 ≤ r) : GammaTolerance.{u} :=
  SegalGammaSet.metricTolerantModule (A := A) r hr

lemma metricTolerantModule_toSModule (A : Type u)
    [SeminormedAddCommGroup A] (r : ℝ) (hr : 0 ≤ r) :
    (metricTolerantModule (A := A) r hr).toSModule = emSModule A :=
  SegalGammaSet.metricTolerantModule_toSModule A r hr

lemma metricTolerantModule_rel_one_iff (A : Type u)
    [SeminormedAddCommGroup A] (r : ℝ) (hr : 0 ≤ r)
    (x y : (metricTolerantModule (A := A) r hr).obj 1) :
    (metricTolerantModule (A := A) r hr).Rel 1 x y ↔ dist (x 0) (y 0) ≤ r :=
  SegalGammaSet.metricTolerantModule_rel_one_iff A r hr x y

/-- **Definition 2.3 (`\label{generator}`, family form)**: indexed $\mathbb{S}$-generating
family $v : \mathrm{Fin}\,k \to E(1_+)$. -/
abbrev IsSGeneratingFamily (E : GammaTolerance.{u}) {k : ℕ} (v : Fin k → E.obj 1) : Prop :=
  SegalGammaSet.IsSGeneratingFamily E v

lemma isSGeneratingFamily_def (E : GammaTolerance.{u}) {k : ℕ} (v : Fin k → E.obj 1) :
    IsSGeneratingFamily E v ↔
      (∀ i j : Fin k, i ≠ j → ¬ E.Rel 1 (v i) (v j)) ∧
        ∀ x : E.obj 1, ∃ (α : Fin k → Bool) (y : E.obj 1),
          E.toSModule.IsPartialSum (fun i ↦ if α i then v i else E.zero 1) y ∧ E.Rel 1 x y :=
  SegalGammaSet.isSGeneratingFamily_def E v

/-- **Definition 2.3 (`\label{generator}`, finite subset form)**: finite $\mathbb{S}$-generating
subset $F \subseteq E(1_+)$. -/
abbrev IsSGeneratingSet (E : GammaTolerance.{u}) (F : Finset (E.obj 1)) : Prop :=
  SegalGammaSet.IsSGeneratingSet E F

lemma isSGeneratingSet_def (E : GammaTolerance.{u}) (F : Finset (E.obj 1)) :
    IsSGeneratingSet E F ↔
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ E.Rel 1 x y) ∧
        ∀ x : E.obj 1, ∃ (e : Fin F.card ≃ F) (α : F → Bool) (y : E.obj 1),
          E.toSModule.IsPartialSum (fun i ↦ if α (e i) then (e i).1 else E.zero 1) y ∧
            E.Rel 1 x y :=
  SegalGammaSet.isSGeneratingSet_def E F

/-- **Definition 2.3 (`\label{generator}`, general subset form)**: arbitrary
$\mathbb{S}$-generating subset $F \subseteq E(1_+)$. -/
abbrev IsSGeneratingSubset (E : GammaTolerance.{u}) (F : Set (E.obj 1)) : Prop :=
  SegalGammaSet.IsSGeneratingSubset E F

lemma isSGeneratingSubset_def (E : GammaTolerance.{u}) (F : Set (E.obj 1)) :
    IsSGeneratingSubset E F ↔
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ E.Rel 1 x y) ∧
        ∀ x : E.obj 1, ∃ (S : Finset (E.obj 1)) (_ : (S : Set (E.obj 1)) ⊆ F)
          (e : Fin S.card ≃ S) (α : S → Bool) (y : E.obj 1),
          E.toSModule.IsPartialSum (fun i ↦ if α (e i) then (e i).1 else E.zero 1) y ∧
            E.Rel 1 x y :=
  SegalGammaSet.isSGeneratingSubset_def E F

theorem isSGeneratingSubset_finite_iff (E : GammaTolerance.{u}) {F : Set (E.obj 1)}
    (hF : F.Finite) : IsSGeneratingSubset E F ↔ IsSGeneratingSet E hF.toFinset :=
  SegalGammaSet.isSGeneratingSubset_finite_iff E hF

/-- Generating finite subsets of size $k$ correspond to generating families of length $k$. -/
theorem exists_isSGeneratingSet_iff (E : GammaTolerance.{u}) (k : ℕ) :
    (∃ F : Finset (E.obj 1), F.card = k ∧ IsSGeneratingSet E F) ↔
      ∃ v : Fin k → E.obj 1, IsSGeneratingFamily E v :=
  SegalGammaSet.exists_isSGeneratingSet_iff E k

/-- Predicate asserting that $E$ admits an $\mathbb{S}$-generating family of cardinality $k$. -/
abbrev HasSGeneratingDim (E : GammaTolerance.{u}) (k : ℕ) : Prop :=
  SegalGammaSet.HasSGeneratingDim E k

lemma hasSGeneratingDim_def (E : GammaTolerance.{u}) (k : ℕ) :
    HasSGeneratingDim E k ↔ ∃ v : Fin k → E.obj 1, IsSGeneratingFamily E v :=
  SegalGammaSet.hasSGeneratingDim_def E k

lemma hasSGeneratingDim_iff_finset (E : GammaTolerance.{u}) (k : ℕ) :
    HasSGeneratingDim E k ↔ ∃ F : Finset (E.obj 1), F.card = k ∧ IsSGeneratingSet E F :=
  SegalGammaSet.hasSGeneratingDim_iff_finset E k

/-- **Definition 2.3**: the $\mathbb{S}$-dimension
$\dim_{\mathbb{S}}(E, \mathcal{R}) \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable abbrev sDim (E : GammaTolerance.{u}) : ENat := SegalGammaSet.sDim E

lemma sDim_def (E : GammaTolerance.{u}) :
    sDim E = sInf {n : ENat | ∃ k : ℕ, n = k ∧ HasSGeneratingDim E k} :=
  SegalGammaSet.sDim_def E

theorem le_sDim_iff (E : GammaTolerance.{u}) (m : ENat) :
    m ≤ sDim E ↔ ∀ k : ℕ, HasSGeneratingDim E k → m ≤ k :=
  SegalGammaSet.le_sDim_iff E m

theorem sDim_le_coe_iff (E : GammaTolerance.{u}) (m : ℕ) :
    sDim E ≤ m ↔ ∃ k ≤ m, HasSGeneratingDim E k :=
  SegalGammaSet.sDim_le_coe_iff E m

theorem sDim_eq_coe_iff (E : GammaTolerance.{u}) (m : ℕ) :
    sDim E = m ↔ HasSGeneratingDim E m ∧ ∀ k < m, ¬ HasSGeneratingDim E k :=
  SegalGammaSet.sDim_eq_coe_iff E m

lemma sDim_le_of_isSGeneratingFamily {E : GammaTolerance.{u}} {k : ℕ}
    {v : Fin k → E.obj 1} (hv : IsSGeneratingFamily E v) : sDim E ≤ k :=
  SegalGammaSet.sDim_le_of_isSGeneratingFamily hv

theorem sDim_zero_iff (E : GammaTolerance.{u}) :
    sDim E = 0 ↔ ∀ x : E.obj 1, E.Rel 1 x (E.zero 1) :=
  SegalGammaSet.sDim_zero_iff E

lemma diag_isSGeneratingFamily_iff (M : SModule.{u}) {k : ℕ} (v : Fin k → M.obj 1) :
    IsSGeneratingFamily (diagGammaTolerance.obj M) v ↔
      Function.Injective v ∧
        ∀ x : M.obj 1, ∃ α : Fin k → Bool,
          M.IsPartialSum (fun i ↦ if α i then v i else M.zero 1) x :=
  SegalGammaSet.diag_isSGeneratingFamily_iff M v

theorem sDim_diag_zero_iff (M : SModule.{u}) :
    sDim (diagGammaTolerance.obj M) = 0 ↔ Subsingleton (M.obj 1) :=
  SegalGammaSet.sDim_diag_zero_iff M

/-- $\dim_{\mathbb{S}}(E)$ equals the infimum of `Set.encard` over all $\mathbb{S}$-generating
subsets $F \subseteq E(1_+)$. -/
theorem sDim_eq_sInf_set_encard (E : GammaTolerance.{u}) :
    sDim E = sInf {n : ENat | ∃ F : Set (E.obj 1), n = F.encard ∧ IsSGeneratingSubset E F} :=
  SegalGammaSet.sDim_eq_sInf_set_encard E

/-- Invariance of $\dim_{\mathbb{S}}(E)$ under isomorphisms in `GammaTolerance`. -/
theorem sDim_eq_of_iso {E₁ E₂ : GammaTolerance.{u}} (e : E₁ ≅ E₂) : sDim E₁ = sDim E₂ :=
  SegalGammaSet.sDim_eq_of_iso e

/-- Pullback $\varphi^* E$ of a tolerant $\mathbb{S}$-module $E$ along $\varphi : M \to E$. -/
abbrev pullbackGammaTolerance {M : SModule.{u}} (E : GammaTolerance.{u})
    (φ : M ⟶ E.toSModule) : GammaTolerance.{u} :=
  SegalGammaSet.pullbackGammaTolerance E φ

lemma pullbackGammaTolerance_def {M : SModule.{u}} (E : GammaTolerance.{u})
    (φ : M ⟶ E.toSModule) :
    (pullbackGammaTolerance E φ).toSModule = M ∧
      ∀ k : ℕ, (pullbackGammaTolerance E φ).rel k =
        {p : M.obj k × M.obj k | (φ.app k p.1, φ.app k p.2) ∈ E.rel k} :=
  SegalGammaSet.pullbackGammaTolerance_def E φ

lemma pullbackGammaTolerance_toSModule {M : SModule.{u}}
    (E : GammaTolerance.{u}) (φ : M ⟶ E.toSModule) :
    (pullbackGammaTolerance E φ).toSModule = M :=
  SegalGammaSet.pullbackGammaTolerance_toSModule E φ

lemma pullbackGammaTolerance_rel_iff {M : SModule.{u}}
    (E : GammaTolerance.{u}) (φ : M ⟶ E.toSModule) (k : ℕ) (x y : M.obj k) :
    (pullbackGammaTolerance E φ).Rel k x y ↔ E.Rel k (φ.app k x) (φ.app k y) :=
  SegalGammaSet.pullbackGammaTolerance_rel_iff E φ k x y

theorem hasSGeneratingDim_of_pullback {M : SModule.{u}} {E : GammaTolerance.{u}}
    (φ : M ⟶ E.toSModule) (hsurj : Function.Surjective (φ.app 1)) {k : ℕ}
    (hgen : HasSGeneratingDim (pullbackGammaTolerance E φ) k) : HasSGeneratingDim E k :=
  SegalGammaSet.hasSGeneratingDim_of_pullback φ hsurj hgen

theorem hasSGeneratingDim_pullback_iff {M : SModule.{u}} {E : GammaTolerance.{u}}
    (φ : M ⟶ E.toSModule) (hsurj : Function.Surjective (φ.app 1))
    (hex : ∀ {k : ℕ} (xs : Fin k → M.obj 1), ∃ y : M.obj 1, M.IsPartialSum xs y)
    (huniq : ∀ {k : ℕ} (xs : Fin k → E.obj 1) (y₁ y₂ : E.obj 1),
      E.toSModule.IsPartialSum xs y₁ → E.toSModule.IsPartialSum xs y₂ → y₁ = y₂)
    (k : ℕ) :
    HasSGeneratingDim (pullbackGammaTolerance E φ) k ↔ HasSGeneratingDim E k :=
  SegalGammaSet.hasSGeneratingDim_pullback_iff φ hsurj hex huniq k

/-- Invariance of $\dim_{\mathbb{S}}$ under pullback along a level-$1$ surjective morphism. -/
theorem sDim_pullback_of_surjective {M : SModule.{u}} {E : GammaTolerance.{u}}
    (φ : M ⟶ E.toSModule) (hsurj : Function.Surjective (φ.app 1))
    (hex : ∀ {k : ℕ} (xs : Fin k → M.obj 1), ∃ y : M.obj 1, M.IsPartialSum xs y)
    (huniq : ∀ {k : ℕ} (xs : Fin k → E.obj 1) (y₁ y₂ : E.obj 1),
      E.toSModule.IsPartialSum xs y₁ → E.toSModule.IsPartialSum xs y₂ → y₁ = y₂) :
    sDim (pullbackGammaTolerance E φ) = sDim E :=
  SegalGammaSet.sDim_pullback_of_surjective φ hsurj hex huniq

/-- Invariance of $\dim_{\mathbb{S}}$ for pullback along a level-$1$ surjection
$\varphi : HA \longrightarrow E$ with $E \cong HB$. -/
theorem sDim_pullback_em {A B : Type u} [AddCommMonoid A] [AddCommMonoid B]
    (E : GammaTolerance.{u}) (e : E.toSModule ≅ emSModule B)
    (φ : emSModule A ⟶ E.toSModule) (hsurj : Function.Surjective (φ.app 1)) :
    sDim (pullbackGammaTolerance E φ) = sDim E :=
  SegalGammaSet.sDim_pullback_em E e φ hsurj

end TolerantSModules

/-! ### Section 4: Non-Vacuity and Negative Witnesses -/

section Witnesses

/-- Negative witness: $(1, 1) \in [-1, 1]^2 \setminus (H\mathbb{Z})_{[-1, 1]}(2_+)$
(`\eqref{xdefn}`). -/
theorem exists_not_mem_subsetSumSubSModule :
    ∃ a : Fin 2 → ℤ, (∀ i : Fin 2, a i ∈ Set.Icc (-1 : ℤ) 1) ∧
      a ∉ (subsetSumSubSModule ℤ (Set.Icc (-1 : ℤ) 1) (by norm_num)).carrier 2 :=
  SegalGammaSet.exists_not_mem_subsetSumSubSModule

/-- Non-vacuity computation: $\dim_{\mathbb{S}}(\mathbb{S}) = 1$. -/
theorem sDim_diag_sphereSModule : sDim (diagGammaTolerance.obj sphereSModule) = 1 :=
  SegalGammaSet.sDim_diag_sphereSModule

end Witnesses

end Papers.arxiv_2306_00456
