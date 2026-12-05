module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eero Hyry, Markus Klemetti, "Finite
   presentation of finitely determined modules", arXiv:2301.08538 (v1),
   https://arxiv.org/abs/2301.08538v1, DOI: https://doi.org/10.1080/00927872.2023.2234034.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2301_08538.InfinitaryExtension
public import Papers.arxiv_2301_08538.OrderBounds
public import Papers.arxiv_2301_08538.Preliminaries
public import Papers.arxiv_2301_08538.StronglyBounded

/-!
# Finitely Determined $R\mathbb{Z}^n$-Modules and Finite Presentation of Coinduced Modules

This module formalizes Section 4 ("Finitely determined modules", up to the main equivalence and its
sharpened encoding corollary) of Hyry and Klemetti, *Finite presentation of finitely determined
modules* (`arXiv:2301.08538`), proved under standard Lean axioms.

Over any commutative ring $R$ and integer grid $\mathbb{Z}^n$, we define the convex projection
$\pi \colon \mathbb{Z}^n \to [a, b]$ onto a closed interval $[a, b] \subseteq \mathbb{Z}^n$
($a \le b$) by $\pi_i(c_i) = \max(a_i, \min(c_i, b_i))$, introduce finitely determined
$R\mathbb{Z}^n$-modules (`IsFinitelyDetermined`), and establish both the retraction characterization
$M \cong \mathrm{res}_{\pi}\mathrm{res}_{[a, b]} M$ and the coordinate step-isomorphism criterion
that $M(c \le c + e_i)$ is an isomorphism whenever $c_i \notin [a_i, b_i]$.

We relate convex-projection encodings on $\mathbb{Z}^n$ to $[a + u, b]$-determinacy on
$\mathbb{Z}^n$ (with converse under $\mathrm{Supp}(M) \subseteq {\uparrow}a$), prove that
$\beta_{[a, b]} \circ \alpha_{\overline{[a, b]}}$ extends $\pi$ from $\mathbb{Z}^n$ to
$\overline{\mathbb{Z}}^n$, construct the order isomorphism
$\overline{\beta} \colon \overline{[a + u, b]} \xrightarrow{\sim} [a, b]$ for arbitrary $a \le b$,
establish the evaluation isomorphisms $\overline{M}(c) \cong M(\beta(c))$ for
$c \in \overline{[a, b]}$, and prove the main theorem that for a pointwise finitely presented
$R\mathbb{Z}^n$-module $M$, the following are equivalent:
1. $M$ is finitely determined;
2. $\overline{M}$ is $S$-determined for some finite $S \subseteq \overline{\mathbb{Z}}^n$;
3. $\overline{M}$ is finitely presented as an $R\overline{\mathbb{Z}}^n$-module.

## Main declarations

* `Papers.arxiv_2301_08538.unitVec`, `Papers.arxiv_2301_08538.stdBasisVec`: The all-ones vector
  $u = (1, \ldots, 1) \in \mathbb{Z}^n$ and standard basis vectors $e_i \in \mathbb{Z}^n$.
* `Papers.arxiv_2301_08538.convexProjVal`, `Papers.arxiv_2301_08538.convexProjHom`,
  `Papers.arxiv_2301_08538.convexProjFunctor`: The convex projection
  $\pi \colon \mathbb{Z}^n \to [a, b]$ as a grid map, bundled order morphism, and poset functor.
* `Papers.arxiv_2301_08538.IsFinitelyDetermined`,
  `Papers.arxiv_2301_08538.isEncodedBy_convexProjFunctor_iff`,
  `Papers.arxiv_2301_08538.exists_isEncodedBy_convexProj_iff_step_isIso`,
  `Papers.arxiv_2301_08538.isFinitelyDetermined_iff_step_isIso`: Finitely determined
  $R\mathbb{Z}^n$-modules, retraction characterization, and step-isomorphism criterion.
* `Papers.arxiv_2301_08538.isEncodedBy_convexProj_of_isSDetermined_Icc`,
  `Papers.arxiv_2301_08538.isSDetermined_Icc_of_isEncodedBy_convexProj`: Forward and
  support-conditional converse comparison between $[a + u, b]$-determinacy and convex-projection
  encoding by $[a, b]$.
* `Papers.arxiv_2301_08538.boxFactors`, `Papers.arxiv_2301_08538.cartSetBoxOrderIso`,
  `Papers.arxiv_2301_08538.betaCart_alphaCart_intToExtGrid_eq_convexProj`: Interval cartesian
  factors, canonical order isomorphism $S \simeq [a, b]$, and the identity
  $(\beta \circ \alpha)(c) = \pi(c)$ for $c \in \mathbb{Z}^n$.
* `Papers.arxiv_2301_08538.extBoxShiftedOrderIso`: Poset isomorphism
  $\overline{\beta} \colon \overline{[a + u, b]} \xrightarrow{\sim} [a, b]$ and compatibility with
  $\alpha_{\overline{[a + u, b]}}$ and $\pi$.
* `Papers.arxiv_2301_08538.isEncodedBy_convexProj_iff_isSDetermined_extBox`: Equivalence between
  convex-projection encoding of $M$ by $[a, b]$ and $\overline{[a + u, b]}$-determinacy of
  $\overline{M}$.
* `Papers.arxiv_2301_08538.coinduceExtObjIsoBeta_of_isEncodedBy_convexProj`,
  `Papers.arxiv_2301_08538.coinduceExtObjIsoBetaOfIsSDeterminedExtBox`,
  `Papers.arxiv_2301_08538.isPointwiseFP_coinduceExt_of_isFinitelyDetermined`: Fiber isomorphisms
  $\overline{M}(c) \cong M(\beta(c))$ for $c \in \overline{[a, b]}$ and pointwise finite
  presentation of $\overline{M}$.
* `Papers.arxiv_2301_08538.isFinitelyDetermined_iff_exists_isSDetermined_coinduceExt`,
  `Papers.arxiv_2301_08538.exists_isSDetermined_coinduceExt_iff_isFinitelyPresentedMod`,
  `Papers.arxiv_2301_08538.isFinitelyDetermined_iff_isFinitelyPresentedMod_coinduceExt` (and
  `isFinitelyDetermined_iff_isFinitelyPresentedMod_coinduceExt_unconditional`,
  `finitelyDetermined_tfae`): Main equivalence between finite determinacy of $M$, finite
  $S$-determinacy of $\overline{M}$, and finite presentation of $\overline{M}$.

## Source correspondence

* Section 4, lines 531–540: `unitVec`, `stdBasisVec`, `convexProjVal`, `convexProjHom`,
  `convexProjFunctor`, `IsFinitelyDetermined`, `exists_isEncodedBy_convexProj_iff_step_isIso`,
  `isFinitelyDetermined_iff_step_isIso`.
* Section 4, Remark 4.1 (`\label{aar_maar_kuvailu}`, lines 541–547):
  `isEncodedBy_convexProjFunctor_iff`, `isEncodedBy_convexProjFunctor_iff_symm`,
  `nonempty_obj_iso_convexProjVal_of_isEncodedBy`.
* Section 4, Proposition 4.2 (`\label{aar_maar}`, lines 551–561):
  `isEncodedBy_convexProj_of_isSDetermined_Icc`, `isSDetermined_Icc_of_isEncodedBy_convexProj`,
  `isSDetermined_Icc_of_modSupp_subset_upset_singleton`.
* Section 4, lines 563–580 and Proposition 4.3 (`\label{alfabeta}`, lines 583–613):
  `boxFactors`, `alphaCart_boxFactors_apply`, `betaCart_boxFactors_apply`, `cartSetBoxOrderIso`,
  `betaCart_alphaCart_intToExtGrid_val_eq`, `betaCart_alphaCart_intToExtGrid_eq_convexProj`.
* Section 4, Proposition 4.5 (`\label{apuraja}`, lines 626–653):
  `coinduceExtObjIsoBetaOfConvexProjIso`, `coinduceExtObjIsoBeta_of_isEncodedBy_convexProj`,
  `coinduceExtObjIsoBetaOfIsSDeterminedExtBox`.
* Section 4, Remark 4.6 (`\label{aarellisyydet}`, lines 655–657):
  `coinduceIsoOfConvexProjIso`, `isPointwiseFP_coinduceExt_of_isFinitelyDetermined`.
* Section 4, Theorem 4.7 (`\label{aar_maar2}`, lines 661–703):
  `extBoxShiftedOrderIso`, `extBoxShiftedOrderIso_alphaCart_intToExtGrid_eq`,
  `isFinitelyDetermined_iff_exists_isSDetermined_coinduceExt`,
  `exists_isSDetermined_coinduceExt_iff_isFinitelyPresentedMod`,
  `isFinitelyDetermined_iff_isFinitelyPresentedMod_coinduceExt`,
  `isFinitelyDetermined_iff_isFinitelyPresentedMod_coinduceExt_unconditional`,
  `finitelyDetermined_tfae`.
* Section 4, Corollary 4.8 (`\label{aar_maar2_huom}`, lines 707–720):
  `isEncodedBy_convexProj_iff_isSDetermined_extBox`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_08538

open CategoryTheory CategoryTheory.Limits

universe u

/-! ### Grid vectors, convex projection $\pi \colon \mathbb{Z}^n \to [a, b]$, and encodings -/

section ConvexProjection

/-- The all-ones vector $u := (1, \ldots, 1) \in \mathbb{Z}^n$. -/
def unitVec (n : ℕ) : IntGrid n := fun _ ↦ 1

theorem unitVec_def (n : ℕ) : unitVec n = fun _ ↦ (1 : ℤ) := rfl

@[simp, grind =]
theorem unitVec_apply (n : ℕ) (i : Fin n) : unitVec n i = 1 := rfl

/-- Every integer grid point lies below its shift by `unitVec n`. -/
theorem le_add_unitVec {n : ℕ} (a : IntGrid n) : a ≤ a + unitVec n :=
  fun i ↦ by
    change a i ≤ a i + 1
    omega

/-- Shifting `a` by `unitVec n` lies below `c` if and only if $a_i < c_i$ in every coordinate. -/
theorem add_unitVec_le_iff {n : ℕ} {a c : IntGrid n} :
    a + unitVec n ≤ c ↔ ∀ i : Fin n, a i < c i := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi : a i + 1 ≤ c i := h i
    omega
  · have hi : a i < c i := h i
    change a i + 1 ≤ c i
    omega

/-- The $i$-th standard basis vector $e_i \in \mathbb{Z}^n$. -/
def stdBasisVec {n : ℕ} (i : Fin n) : IntGrid n := Pi.single i 1

theorem stdBasisVec_def {n : ℕ} (i : Fin n) : stdBasisVec i = Pi.single i (1 : ℤ) := rfl

@[simp, grind =]
theorem stdBasisVec_apply_self {n : ℕ} (i : Fin n) : stdBasisVec i i = 1 :=
  Pi.single_eq_same i 1

theorem stdBasisVec_apply_of_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) : stdBasisVec i j = 0 :=
  Pi.single_eq_of_ne h 1

theorem stdBasisVec_apply {n : ℕ} (i j : Fin n) :
    stdBasisVec i j = if j = i then 1 else 0 :=
  Pi.single_apply i (1 : ℤ) j

/-- Adding a standard basis vector $e_i$ increases a grid point in the product order on
$\mathbb{Z}^n$. -/
theorem le_add_stdBasisVec {n : ℕ} (c : IntGrid n) (i : Fin n) :
    c ≤ c + stdBasisVec i := fun j ↦ by
  change c j ≤ c j + stdBasisVec i j
  rw [stdBasisVec_apply]
  split_ifs <;> omega

/-- Coordinatewise convex projection $\pi(c)_i := \max(a_i, \min(c_i, b_i))$ on $\mathbb{Z}^n$. -/
def convexProjVal {n : ℕ} (a b c : IntGrid n) : IntGrid n :=
  fun i ↦ max (a i) (min (c i) (b i))

theorem convexProjVal_def {n : ℕ} (a b c : IntGrid n) :
    convexProjVal a b c = fun i ↦ max (a i) (min (c i) (b i)) := rfl

@[simp, grind =]
theorem convexProjVal_apply {n : ℕ} (a b c : IntGrid n) (i : Fin n) :
    convexProjVal a b c i = max (a i) (min (c i) (b i)) := rfl

/-- When $a \le b$, `convexProjVal a b c` belongs to the closed interval $[a, b] \subseteq
\mathbb{Z}^n$. -/
theorem convexProjVal_mem_Icc {n : ℕ} {a b : IntGrid n} (hab : a ≤ b) (c : IntGrid n) :
    convexProjVal a b c ∈ Set.Icc a b :=
  ⟨fun i ↦ le_max_left (a i) (min (c i) (b i)),
    fun i ↦ max_le (hab i) (min_le_right (c i) (b i))⟩

/-- `convexProjVal a b` fixes every grid point already in $[a, b]$. -/
theorem convexProjVal_eq_self_of_mem {n : ℕ} {a b c : IntGrid n} (hc : c ∈ Set.Icc a b) :
    convexProjVal a b c = c :=
  funext fun i ↦ by
    rw [convexProjVal_apply, min_eq_left (hc.2 i), max_eq_right (hc.1 i)]

/-- When $a \le b$, `convexProjVal a b` is idempotent. -/
@[simp]
theorem convexProjVal_idem {n : ℕ} {a b : IntGrid n} (hab : a ≤ b) (c : IntGrid n) :
    convexProjVal a b (convexProjVal a b c) = convexProjVal a b c :=
  convexProjVal_eq_self_of_mem (convexProjVal_mem_Icc hab c)

/-- `convexProjVal a b` is monotone in $c \in \mathbb{Z}^n$. -/
theorem monotone_convexProjVal {n : ℕ} (a b : IntGrid n) : Monotone (convexProjVal a b) :=
  fun _ _ hcd i ↦ max_le_max_left (a i) (min_le_min_right (b i) (hcd i))

/-- Monotonicity of `convexProjVal a b` stated directly as an inequality. -/
theorem convexProjVal_le_of_le_right {n : ℕ} {a b c d : IntGrid n} (hcd : c ≤ d) :
    convexProjVal a b c ≤ convexProjVal a b d :=
  monotone_convexProjVal a b hcd

/-- Whenever $a \le c$, the convex projection $\pi(c)$ lies below $c$. -/
theorem convexProjVal_le_of_le {n : ℕ} {a c : IntGrid n} (b : IntGrid n) (hac : a ≤ c) :
    convexProjVal a b c ≤ c :=
  fun i ↦ max_le (hac i) (min_le_left (c i) (b i))

/-- Bundled order morphism $\pi \colon \mathbb{Z}^n \to [a, b]$ for $a \le b$ in $\mathbb{Z}^n$. -/
def convexProjHom {n : ℕ} (a b : IntGrid n) (hab : a ≤ b) :
    IntGrid n →o ↥(Set.Icc a b) where
  toFun c := ⟨convexProjVal a b c, by exact convexProjVal_mem_Icc hab c⟩
  monotone' := by exact monotone_convexProjVal a b

theorem convexProjHom_def {n : ℕ} (a b : IntGrid n) (hab : a ≤ b) :
    (convexProjHom a b hab : IntGrid n → ↥(Set.Icc a b)) =
      fun c ↦ ⟨convexProjVal a b c, convexProjVal_mem_Icc hab c⟩ := rfl

@[simp, grind =]
theorem coe_convexProjHom_apply {n : ℕ} (a b : IntGrid n) (hab : a ≤ b) (c : IntGrid n) :
    ((convexProjHom a b hab c : ↥(Set.Icc a b)) : IntGrid n) = convexProjVal a b c := rfl

/-- Poset functor $\pi \colon \mathbb{Z}^n \to [a, b]$ associated to the convex projection for
$a \le b$. -/
@[implicit_reducible]
def convexProjFunctor {n : ℕ} (a b : IntGrid n) (hab : a ≤ b) :
    IntGrid n ⥤ ↥(Set.Icc a b) :=
  (convexProjHom a b hab).monotone.functor

theorem convexProjFunctor_def {n : ℕ} (a b : IntGrid n) (hab : a ≤ b) :
    convexProjFunctor a b hab = (convexProjHom a b hab).monotone.functor := rfl

@[simp, grind =]
theorem convexProjFunctor_obj {n : ℕ} (a b : IntGrid n) (hab : a ≤ b) (c : IntGrid n) :
    (convexProjFunctor a b hab).obj c = convexProjHom a b hab c := rfl

/-- `convexProjFunctor a b hab` restricts to the identity on the closed interval $[a, b]$. -/
theorem convexProjFunctor_obj_eq_self {n : ℕ} {a b : IntGrid n} (hab : a ≤ b)
    (t : ↥(Set.Icc a b)) : (convexProjFunctor a b hab).obj t.1 = t :=
  Subtype.ext (convexProjVal_eq_self_of_mem t.2)

/-- An $R\mathbb{Z}^n$-module $M$ is encoded by the convex projection
$\pi \colon \mathbb{Z}^n \to [a, b]$ if and only if
$\mathrm{res}_{\pi}\mathrm{res}_{[a, b]} M \cong M$. -/
theorem isEncodedBy_convexProjFunctor_iff {R : Type u} [CommRing R] {n : ℕ}
    {a b : IntGrid n} (hab : a ≤ b) (M : IntGrid n ⥤ ModuleCat.{u} R) :
    IsEncodedBy (convexProjFunctor a b hab) M ↔
      Nonempty ((resMod R (convexProjFunctor a b hab)).obj
        ((resSubposet R (Set.Icc a b)).obj M) ≅ M) :=
  isEncodedBy_retraction_iff (convexProjFunctor a b hab) (convexProjFunctor_obj_eq_self hab) M

/-- Symmetric formulation of `isEncodedBy_convexProjFunctor_iff`: $M$ is encoded by $\pi$ if and
only if $M \cong \mathrm{res}_{\pi}\mathrm{res}_{[a, b]} M$. -/
theorem isEncodedBy_convexProjFunctor_iff_symm {R : Type u} [CommRing R] {n : ℕ}
    {a b : IntGrid n} (hab : a ≤ b) (M : IntGrid n ⥤ ModuleCat.{u} R) :
    IsEncodedBy (convexProjFunctor a b hab) M ↔
      Nonempty (M ≅ (resMod R (convexProjFunctor a b hab)).obj
        ((resSubposet R (Set.Icc a b)).obj M)) :=
  (isEncodedBy_convexProjFunctor_iff hab M).trans ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩

/-- If $M$ is encoded by the convex projection $\pi \colon \mathbb{Z}^n \to [a, b]$, then
$M(c) \cong M(\pi(c))$ for every $c \in \mathbb{Z}^n$. -/
theorem nonempty_obj_iso_convexProjVal_of_isEncodedBy {R : Type u} [CommRing R] {n : ℕ}
    {a b : IntGrid n} {hab : a ≤ b} {M : IntGrid n ⥤ ModuleCat.{u} R}
    (hEnc : IsEncodedBy (convexProjFunctor a b hab) M) (c : IntGrid n) :
    Nonempty (M.obj c ≅ M.obj (convexProjVal a b c)) := by
  rcases (isEncodedBy_convexProjFunctor_iff hab M).mp hEnc with ⟨e⟩
  exact ⟨(e.app c).symm⟩

/-! ### Finitely determined modules and the coordinate step-isomorphism criterion -/

/-- An $R\mathbb{Z}^n$-module $M$ is finitely determined if $M$ is pointwise finitely presented and
encoded by the convex projection $\pi \colon \mathbb{Z}^n \to [a, b]$ for some closed interval
$[a, b] \subseteq \mathbb{Z}^n$ ($a \le b$). -/
def IsFinitelyDetermined {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) : Prop :=
  IsPointwiseFinitelyPresented M ∧
    ∃ (a b : IntGrid n) (hab : a ≤ b), IsEncodedBy (convexProjFunctor a b hab) M

theorem isFinitelyDetermined_def {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) :
    IsFinitelyDetermined M ↔
      IsPointwiseFinitelyPresented M ∧
        ∃ (a b : IntGrid n) (hab : a ≤ b), IsEncodedBy (convexProjFunctor a b hab) M := Iff.rfl

@[simp, grind =]
theorem isFinitelyDetermined_iff {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) :
    IsFinitelyDetermined M ↔
      IsPointwiseFinitelyPresented M ∧
        ∃ (a b : IntGrid n) (hab : a ≤ b), IsEncodedBy (convexProjFunctor a b hab) M := Iff.rfl

/-- Every finitely determined $R\mathbb{Z}^n$-module is pointwise finitely presented. -/
theorem IsFinitelyDetermined.isPointwiseFinitelyPresented {R : Type u} [CommRing R] {n : ℕ}
    {M : IntGrid n ⥤ ModuleCat.{u} R} (h : IsFinitelyDetermined M) :
    IsPointwiseFinitelyPresented M :=
  h.1

/-- Natural isomorphism invariance of `IsFinitelyDetermined`. -/
theorem IsFinitelyDetermined.of_iso {R : Type u} [CommRing R] {n : ℕ}
    {M₁ M₂ : IntGrid n ⥤ ModuleCat.{u} R} (e : M₁ ≅ M₂) (h : IsFinitelyDetermined M₁) :
    IsFinitelyDetermined M₂ := by
  rcases h with ⟨hFP, a, b, hab, hEnc⟩
  exact ⟨hFP.of_iso e, a, b, hab, hEnc.of_iso e⟩

theorem isFinitelyDetermined_iff_of_iso {R : Type u} [CommRing R] {n : ℕ}
    {M₁ M₂ : IntGrid n ⥤ ModuleCat.{u} R} (e : M₁ ≅ M₂) :
    IsFinitelyDetermined M₁ ↔ IsFinitelyDetermined M₂ :=
  ⟨IsFinitelyDetermined.of_iso e, IsFinitelyDetermined.of_iso e.symm⟩

/-- Stepping by $e_i$ from $c$ leaves $\pi(c)$ unchanged whenever $c_i \notin [a_i, b_i]$. -/
private theorem convexProjVal_add_stdBasisVec_eq_of_notMem {n : ℕ} {a b c : IntGrid n}
    (hab : a ≤ b) {i : Fin n} (hc : c i ∉ Set.Icc (a i) (b i)) :
    convexProjVal a b (c + stdBasisVec i) = convexProjVal a b c := by
  ext j
  by_cases hji : j = i
  · subst hji
    have hab_i : a j ≤ b j := hab j
    change max (a j) (min (c j + stdBasisVec j j) (b j)) = max (a j) (min (c j) (b j))
    rw [stdBasisVec_apply_self]
    by_cases hlt : c j < a j
    · have hc1 : c j + 1 ≤ b j := by omega
      have hc0 : c j ≤ b j := by omega
      rw [min_eq_left hc1, min_eq_left hc0, max_eq_left (by omega), max_eq_left (by omega)]
    · have hgt : b j < c j := by
        by_contra hle
        exact hc ⟨by omega, by omega⟩
      rw [min_eq_right (by omega), min_eq_right (by omega)]
  · change max (a j) (min (c j + stdBasisVec i j) (b j)) = max (a j) (min (c j) (b j))
    rw [stdBasisVec_apply_of_ne hji, add_zero]

/-- Single-coordinate induction for step-isomorphisms outside $[a_i, b_i]$. -/
private theorem isIso_map_of_single_coord_outside {R : Type u} [CommRing R] {n : ℕ}
    {M : IntGrid n ⥤ ModuleCat.{u} R} {a b : IntGrid n}
    (hStep : ∀ (c : IntGrid n) (i : Fin n),
      c i ∉ Set.Icc (a i) (b i) → IsIso (M.map (homOfLE (le_add_stdBasisVec c i))))
    (i : Fin n) :
    ∀ (k : ℕ) {c d : IntGrid n} (hcd : c ≤ d),
      (∀ j : Fin n, j ≠ i → c j = d j) →
      d i - c i = k →
      (d i ≤ a i ∨ b i + 1 ≤ c i) →
      IsIso (M.map (homOfLE hcd))
  | 0, c, d, hcd, hOther, hk, _ => by
      have hEq : c = d := funext fun j ↦ by
        by_cases hji : j = i
        · subst hji; omega
        · exact hOther j hji
      subst hEq
      rw [Subsingleton.elim (homOfLE hcd) (𝟙 c), CategoryTheory.Functor.map_id]
      infer_instance
  | k + 1, c, d, hcd, hOther, hk, hOut => by
      let c' : IntGrid n := c + stdBasisVec i
      have hcc' : c ≤ c' := le_add_stdBasisVec c i
      have hc'i : c' i = c i + 1 := by
        change c i + stdBasisVec i i = c i + 1
        rw [stdBasisVec_apply_self]
      have hc'Other : ∀ j : Fin n, j ≠ i → c' j = d j := fun j hj ↦ by
        change c j + stdBasisVec i j = d j
        rw [stdBasisVec_apply_of_ne hj, add_zero]
        exact hOther j hj
      have hci_le : c i + 1 ≤ d i := by omega
      have hc'd : c' ≤ d := fun j ↦ by
        by_cases hji : j = i
        · subst hji; rw [hc'i]; exact hci_le
        · exact (hc'Other j hji).le
      have hcNotMem : c i ∉ Set.Icc (a i) (b i) := by
        rintro ⟨hac, hcb⟩
        rcases hOut with hda | hbc <;> omega
      have hOut' : d i ≤ a i ∨ b i + 1 ≤ c' i :=
        hOut.elim Or.inl fun hbc ↦ Or.inr (by rw [hc'i]; omega)
      have hk' : d i - c' i = k := by rw [hc'i]; omega
      have hIso₁ : IsIso (M.map (homOfLE hcc')) := hStep c i hcNotMem
      have hIso₂ : IsIso (M.map (homOfLE hc'd)) :=
        isIso_map_of_single_coord_outside hStep i k hc'd hc'Other hk' hOut'
      have hcomp : M.map (homOfLE hcd) = M.map (homOfLE hcc') ≫ M.map (homOfLE hc'd) := by
        rw [← M.map_comp]
        exact congrArg M.map (Subsingleton.elim _ _)
      rw [hcomp]
      infer_instance

/-- Multi-coordinate induction for step-isomorphisms outside $[a_i, b_i]$. -/
private theorem isIso_map_of_forall_coord_outside {R : Type u} [CommRing R] {n : ℕ}
    {M : IntGrid n ⥤ ModuleCat.{u} R} {a b : IntGrid n}
    (hStep : ∀ (c : IntGrid n) (i : Fin n),
      c i ∉ Set.Icc (a i) (b i) → IsIso (M.map (homOfLE (le_add_stdBasisVec c i))))
    {c d : IntGrid n} (hcd : c ≤ d)
    (hOut : ∀ i : Fin n, c i = d i ∨ d i ≤ a i ∨ b i + 1 ≤ c i) :
    IsIso (M.map (homOfLE hcd)) := by
  classical
  suffices ∀ (s : Finset (Fin n)) (c : IntGrid n) (hcd : c ≤ d),
      (∀ i : Fin n, c i ≠ d i → i ∈ s) →
      (∀ i : Fin n, c i = d i ∨ d i ≤ a i ∨ b i + 1 ≤ c i) →
      IsIso (M.map (homOfLE hcd)) from
    this Finset.univ c hcd (fun i _ ↦ Finset.mem_univ i) hOut
  intro s
  induction s using Finset.induction with
  | empty =>
      intro c hcd hSupp _
      have hEq : c = d := funext fun i ↦ by
        by_contra hne
        exact Finset.notMem_empty i (hSupp i hne)
      subst hEq
      rw [Subsingleton.elim (homOfLE hcd) (𝟙 c), CategoryTheory.Functor.map_id]
      infer_instance
  | insert i₀ s' hi₀ ih =>
      intro c hcd hSupp hOut'
      let c₁ : IntGrid n := Function.update c i₀ (d i₀)
      have hcc₁ : c ≤ c₁ := fun j ↦ by
        by_cases hj : j = i₀
        · subst hj; simpa [c₁] using hcd j
        · simp [c₁, hj]
      have hc₁d : c₁ ≤ d := fun j ↦ by
        by_cases hj : j = i₀
        · subst hj; simp [c₁]
        · simpa [c₁, hj] using hcd j
      have hIso₁ : IsIso (M.map (homOfLE hcc₁)) := by
        rcases hOut' i₀ with heq | hda | hbc
        · have hEq : c = c₁ := funext fun j ↦ by
            by_cases hj : j = i₀
            · subst hj; simpa [c₁] using heq
            · simp [c₁, hj]
          have hMapEq : homOfLE hcc₁ = eqToHom hEq := Subsingleton.elim _ _
          rw [hMapEq, eqToHom_map]
          infer_instance
        · have hk : (c₁ i₀ - c i₀).toNat = c₁ i₀ - c i₀ :=
            Int.toNat_of_nonneg (sub_nonneg.mpr (hcc₁ i₀))
          exact isIso_map_of_single_coord_outside hStep i₀ (c₁ i₀ - c i₀).toNat hcc₁
            (fun j hj ↦ by simp [c₁, hj]) hk.symm
            (Or.inl (by simpa [c₁] using hda))
        · have hk : (c₁ i₀ - c i₀).toNat = c₁ i₀ - c i₀ :=
            Int.toNat_of_nonneg (sub_nonneg.mpr (hcc₁ i₀))
          exact isIso_map_of_single_coord_outside hStep i₀ (c₁ i₀ - c i₀).toNat hcc₁
            (fun j hj ↦ by simp [c₁, hj]) hk.symm (Or.inr hbc)
      have hSupp₁ : ∀ i : Fin n, c₁ i ≠ d i → i ∈ s' := fun i hne ↦ by
        have hi_ne : i ≠ i₀ := fun h ↦ hne (by subst h; simp [c₁])
        have hmem : i ∈ insert i₀ s' := hSupp i (by simpa [c₁, hi_ne] using hne)
        exact (Finset.mem_insert.mp hmem).resolve_left hi_ne
      have hOut₁ : ∀ i : Fin n, c₁ i = d i ∨ d i ≤ a i ∨ b i + 1 ≤ c₁ i := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; exact Or.inl (by simp [c₁])
        · simpa [c₁, hi] using hOut' i
      have hIso₂ : IsIso (M.map (homOfLE hc₁d)) := ih c₁ hc₁d hSupp₁ hOut₁
      have hcomp : M.map (homOfLE hcd) = M.map (homOfLE hcc₁) ≫ M.map (homOfLE hc₁d) := by
        rw [← M.map_comp]
        exact congrArg M.map (Subsingleton.elim _ _)
      rw [hcomp]
      infer_instance

/-- An $R\mathbb{Z}^n$-module $M$ admits a convex-projection encoding onto some closed interval
$[a, b] \subseteq \mathbb{Z}^n$ if and only if there exists a closed interval $[a, b] \subseteq
\mathbb{Z}^n$ such that every step morphism $M(c \le c + e_i)$ is an isomorphism whenever
$c_i \notin [a_i, b_i]$. -/
theorem exists_isEncodedBy_convexProj_iff_step_isIso {R : Type u} [CommRing R] {n : ℕ}
    (M : IntGrid n ⥤ ModuleCat.{u} R) :
    (∃ (a b : IntGrid n) (hab : a ≤ b), IsEncodedBy (convexProjFunctor a b hab) M) ↔
      ∃ a b : IntGrid n, a ≤ b ∧
        ∀ (c : IntGrid n) (i : Fin n),
          c i ∉ Set.Icc (a i) (b i) → IsIso (M.map (homOfLE (le_add_stdBasisVec c i))) := by
  constructor
  · rintro ⟨a, b, hab, hEnc⟩
    rcases (isEncodedBy_iff (convexProjFunctor a b hab) M).mp hEnc with ⟨N, ⟨e⟩⟩
    refine ⟨a, b, hab, fun c i hc ↦ ?_⟩
    have hπEq : (convexProjFunctor a b hab).obj c =
        (convexProjFunctor a b hab).obj (c + stdBasisVec i) :=
      Subtype.ext (convexProjVal_add_stdBasisVec_eq_of_notMem hab hc).symm
    have hMapEq :
        (convexProjFunctor a b hab).map (homOfLE (le_add_stdBasisVec c i)) = eqToHom hπEq :=
      Subsingleton.elim _ _
    have : IsIso (((resMod R (convexProjFunctor a b hab)).obj N).map
        (homOfLE (le_add_stdBasisVec c i))) := by
      rw [resMod_obj_map, hMapEq]
      infer_instance
    have hcomm : M.map (homOfLE (le_add_stdBasisVec c i)) =
        e.inv.app c ≫
          ((resMod R (convexProjFunctor a b hab)).obj N).map (homOfLE (le_add_stdBasisVec c i)) ≫
          e.hom.app (c + stdBasisVec i) := by
      rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
    rw [hcomm]
    infer_instance
  · rintro ⟨a, b, hab, hStep⟩
    let b' : IntGrid n := b + unitVec n
    have hab' : a ≤ b' := hab.trans (le_add_unitVec b)
    let posPart : IntGrid n → IntGrid n := fun c i ↦ max (a i) (c i)
    have hle_pos : ∀ c : IntGrid n, c ≤ posPart c := fun c i ↦ le_max_right (a i) (c i)
    have hπ_pos : ∀ c : IntGrid n, convexProjVal a b' c ≤ posPart c := fun c i ↦
      max_le_max_left (a i) (min_le_left (c i) (b' i))
    have hIso_pos : ∀ c : IntGrid n, IsIso (M.map (homOfLE (hle_pos c))) := fun c ↦
      isIso_map_of_forall_coord_outside hStep (hle_pos c) fun i ↦ by
        by_cases hac : a i ≤ c i
        · exact Or.inl (max_eq_right hac).symm
        · exact Or.inr (Or.inl (max_eq_left (le_of_not_ge hac)).le)
    have hIso_π : ∀ c : IntGrid n, IsIso (M.map (homOfLE (hπ_pos c))) := fun c ↦
      isIso_map_of_forall_coord_outside hStep (hπ_pos c) fun i ↦ by
        by_cases hcb' : c i ≤ b' i
        · exact Or.inl (by simp [posPart, convexProjVal_apply, min_eq_left hcb'])
        · right; right
          have hb'i : b' i = b i + 1 := rfl
          have hab_i : a i ≤ b i := hab i
          rw [convexProjVal_apply, min_eq_right (by omega), max_eq_right (by omega)]
          omega
    let φ : (resMod R (convexProjFunctor a b' hab')).obj
        ((resSubposet R (Set.Icc a b')).obj M) ⟶ M :=
      { app := fun c ↦
          have := hIso_pos c
          M.map (homOfLE (hπ_pos c)) ≫ inv (M.map (homOfLE (hle_pos c)))
        naturality := fun {c d} f ↦ by
          have := hIso_pos c
          have := hIso_pos d
          have hpos_cd : posPart c ≤ posPart d :=
            fun i ↦ max_le_max_left (a i) (f.le i)
          apply (cancel_mono (M.map (homOfLE (hle_pos d)))).mp
          change (M.map (homOfLE (monotone_convexProjVal a b' f.le)) ≫
              (M.map (homOfLE (hπ_pos d)) ≫ inv (M.map (homOfLE (hle_pos d))))) ≫
              M.map (homOfLE (hle_pos d)) =
            ((M.map (homOfLE (hπ_pos c)) ≫ inv (M.map (homOfLE (hle_pos c)))) ≫ M.map f) ≫
              M.map (homOfLE (hle_pos d))
          have hcomm_cd : M.map f ≫ M.map (homOfLE (hle_pos d)) =
              M.map (homOfLE (hle_pos c)) ≫ M.map (homOfLE hpos_cd) := by
            rw [← M.map_comp, ← M.map_comp]
            exact congrArg M.map (Subsingleton.elim _ _)
          rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
            Category.assoc, Category.assoc, hcomm_cd, IsIso.inv_hom_id_assoc,
            ← M.map_comp, ← M.map_comp]
          exact congrArg M.map (Subsingleton.elim _ _) }
    have : ∀ c : IntGrid n, IsIso (φ.app c) := fun c ↦ by
      have := hIso_pos c
      have := hIso_π c
      change IsIso (M.map (homOfLE (hπ_pos c)) ≫ inv (M.map (homOfLE (hle_pos c))))
      infer_instance
    have : IsIso φ := NatIso.isIso_of_isIso_app φ
    exact ⟨a, b', hab', (isEncodedBy_convexProjFunctor_iff hab' M).mpr ⟨asIso φ⟩⟩

/-- A pointwise finitely presented $R\mathbb{Z}^n$-module $M$ is finitely determined if and only if
there exists a closed interval $[a, b] \subseteq \mathbb{Z}^n$ ($a \le b$) such that every step
morphism $M(c \le c + e_i)$ is an isomorphism whenever $c_i \notin [a_i, b_i]$. -/
theorem isFinitelyDetermined_iff_step_isIso {R : Type u} [CommRing R] {n : ℕ}
    {M : IntGrid n ⥤ ModuleCat.{u} R} (hFP : IsPointwiseFinitelyPresented M) :
    IsFinitelyDetermined M ↔
      ∃ a b : IntGrid n, a ≤ b ∧
        ∀ (c : IntGrid n) (i : Fin n),
          c i ∉ Set.Icc (a i) (b i) → IsIso (M.map (homOfLE (le_add_stdBasisVec c i))) := by
  rw [isFinitelyDetermined_iff, ← exists_isEncodedBy_convexProj_iff_step_isIso]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hFP, h⟩⟩

end ConvexProjection

/-! ### Comparison between $[a + u, b]$-determinacy on $\mathbb{Z}^n$ and $\pi$-encodings -/

section GridSDeterminacy

/-- If an $R\mathbb{Z}^n$-module $M$ is $[a + u, b]$-determined for $a \le b$ in $\mathbb{Z}^n$,
then $M$ is encoded by the convex projection $\pi \colon \mathbb{Z}^n \to [a, b]$. -/
theorem isEncodedBy_convexProj_of_isSDetermined_Icc {R : Type u} [CommRing R] {n : ℕ}
    {a b : IntGrid n} (hab : a ≤ b) {M : IntGrid n ⥤ ModuleCat.{u} R}
    (hM : IsSDetermined (Set.Icc (a + unitVec n) b) M) :
    IsEncodedBy (convexProjFunctor a b hab) M := by
  classical
  let S : Set (IntGrid n) := Set.Icc (a + unitVec n) b
  have hZeroOfNotLE : ∀ x : IntGrid n, ¬ a + unitVec n ≤ x → Limits.IsZero (M.obj x) := by
    intro x hx
    apply notMem_modSupp_iff.mp
    intro hxSupp
    rcases mem_upset_iff.mp (((isSDetermined_iff S M).mp hM).1 hxSupp) with ⟨s, hs, hsx⟩
    exact hx (hs.1.trans hsx)
  have hNotLE_π : ∀ c : IntGrid n, ¬ a + unitVec n ≤ c →
      ¬ a + unitVec n ≤ convexProjVal a b c := by
    intro c hc hπ
    rw [add_unitVec_le_iff] at hc hπ
    push Not at hc
    rcases hc with ⟨i, hi⟩
    have hab_i : a i ≤ b i := hab i
    have hπi : a i < convexProjVal a b c i := hπ i
    rw [convexProjVal_apply, min_eq_left (by omega), max_eq_left hi] at hπi
    exact lt_irrefl (a i) hπi
  let φ : (resMod R (convexProjFunctor a b hab)).obj
      ((resSubposet R (Set.Icc a b)).obj M) ⟶ M :=
    { app := fun c ↦
        if h : a + unitVec n ≤ c then
          M.map (homOfLE (convexProjVal_le_of_le b ((le_add_unitVec a).trans h)))
        else 0
      naturality := fun {c d} f ↦ by
        change M.map (homOfLE (convexProjVal_le_of_le_right f.le)) ≫ _ = _ ≫ M.map f
        split_ifs with hd hc hc
        · exact (M.map_comp _ _).symm.trans
            ((congrArg M.map (Subsingleton.elim _ _)).trans (M.map_comp _ _))
        · exact (hZeroOfNotLE _ (hNotLE_π c hc)).eq_of_src _ _
        · exact False.elim (hd (hc.trans f.le))
        · exact (hZeroOfNotLE _ (hNotLE_π c hc)).eq_of_src _ _ }
  have : ∀ c : IntGrid n, IsIso (φ.app c) := fun c ↦ by
    change IsIso (if h : a + unitVec n ≤ c then
      M.map (homOfLE (convexProjVal_le_of_le b ((le_add_unitVec a).trans h))) else 0)
    split_ifs with hc
    · have hle : convexProjVal a b c ≤ c :=
        convexProjVal_le_of_le b ((le_add_unitVec a).trans hc)
      refine ((isSDetermined_iff S M).mp hM).2 hle ?_
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Iic]
      refine ⟨fun ⟨hs, hsc⟩ ↦ ⟨hs, hsc.trans hle⟩, fun ⟨hs, hsc⟩ ↦ ⟨hs, fun i ↦ ?_⟩⟩
      rw [convexProjVal_apply]
      exact le_trans (le_min (hsc i) (hs.2 i)) (le_max_right (a i) _)
    · exact ⟨0, (hZeroOfNotLE _ (hNotLE_π c hc)).eq_of_src _ _,
        (hZeroOfNotLE c hc).eq_of_src _ _⟩
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  exact (isEncodedBy_convexProjFunctor_iff hab M).mpr ⟨asIso φ⟩

/-- Converse to `isEncodedBy_convexProj_of_isSDetermined_Icc`: if $\mathrm{Supp}(M) \subseteq
{\uparrow}a$ (`Set.Ici a`) and $M$ is encoded by the convex projection
$\pi \colon \mathbb{Z}^n \to [a, b]$ ($a \le b$), then $M$ is $[a + u, b]$-determined. -/
theorem isSDetermined_Icc_of_isEncodedBy_convexProj {R : Type u} [CommRing R] {n : ℕ}
    {a b : IntGrid n} (hab : a ≤ b) {M : IntGrid n ⥤ ModuleCat.{u} R}
    (hSupp : modSupp M ⊆ Set.Ici a)
    (hEnc : IsEncodedBy (convexProjFunctor a b hab) M) :
    IsSDetermined (Set.Icc (a + unitVec n) b) M := by
  rcases (isEncodedBy_convexProjFunctor_iff hab M).mp hEnc with ⟨e⟩
  let S : Set (IntGrid n) := Set.Icc (a + unitVec n) b
  have hZeroOfNotAddLE : ∀ x : IntGrid n, ¬ a + unitVec n ≤ x → Limits.IsZero (M.obj x) := by
    intro x hx
    rw [add_unitVec_le_iff] at hx
    push Not at hx
    rcases hx with ⟨i, hxi⟩
    let x' : IntGrid n := Function.update x i (a i - 1)
    have hx'NotMem : x' ∉ Set.Ici a := by
      intro ha
      have h1 : a i ≤ x' i := ha i
      simp only [x', Function.update_self] at h1
      omega
    have hZeroX' : Limits.IsZero (M.obj x') :=
      notMem_modSupp_iff.mp fun hm ↦ hx'NotMem (hSupp hm)
    have hπEq : convexProjVal a b x' = convexProjVal a b x := by
      ext j
      by_cases hji : j = i
      · subst hji
        have hab_j : a j ≤ b j := hab j
        simp only [x', Function.update_self, convexProjVal_apply]
        rw [min_eq_left (by omega), max_eq_left (by omega),
          min_eq_left (by omega), max_eq_left hxi]
      · simp [x', hji]
    have hZeroπ : Limits.IsZero (M.obj (convexProjVal a b x)) := by
      rw [← hπEq]
      exact hZeroX'.of_iso (e.app x')
    exact hZeroπ.of_iso (e.app x).symm
  have hSuppS : modSupp M ⊆ upset S := by
    intro c hc
    have hNotZeroC : ¬ Limits.IsZero (M.obj c) := mem_modSupp_iff.mp hc
    have hac : a + unitVec n ≤ c := by
      by_contra hnc
      exact hNotZeroC (hZeroOfNotAddLE c hnc)
    have hNotZeroπ : ¬ Limits.IsZero (M.obj (convexProjVal a b c)) :=
      fun hz ↦ hNotZeroC (hz.of_iso (e.app c).symm)
    have haπ : a + unitVec n ≤ convexProjVal a b c := by
      by_contra hnπ
      exact hNotZeroπ (hZeroOfNotAddLE (convexProjVal a b c) hnπ)
    exact mem_upset_iff.mpr ⟨convexProjVal a b c,
      ⟨haπ, (convexProjVal_mem_Icc hab c).2⟩,
      convexProjVal_le_of_le b ((le_add_unitVec a).trans hac)⟩
  refine (isSDetermined_iff S M).mpr ⟨hSuppS, fun c d hcd hEq ↦ ?_⟩
  by_cases hBox : a + unitVec n ≤ c ∧ a + unitVec n ≤ b
  · rcases hBox with ⟨hac, hab_u⟩
    have had : a + unitVec n ≤ d := hac.trans hcd
    have hπEq : (convexProjFunctor a b hab).obj c = (convexProjFunctor a b hab).obj d := by
      ext i
      rw [convexProjFunctor_obj, convexProjFunctor_obj, coe_convexProjHom_apply,
        coe_convexProjHom_apply, convexProjVal_apply, convexProjVal_apply]
      have hac_i : a i + 1 ≤ c i := hac i
      have had_i : a i + 1 ≤ d i := had i
      have hab_i : a i + 1 ≤ b i := hab_u i
      rw [max_eq_right (by omega), max_eq_right (by omega)]
      apply le_antisymm (min_le_min_right (b i) (hcd i))
      let s : IntGrid n := Function.update (a + unitVec n) i (min (d i) (b i))
      have hs_mem_d : s ∈ S ∩ Set.Iic d := by
        refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, Set.mem_Iic.mpr fun j ↦ ?_⟩
        · by_cases hji : j = i
          · subst hji; simp only [s, Function.update_self, Pi.add_apply, unitVec_apply]; omega
          · simp [s, hji]
        · by_cases hji : j = i
          · subst hji; simp [s]
          · simpa [s, hji] using hab_u j
        · by_cases hji : j = i
          · subst hji; simp [s]
          · simpa [s, hji] using had j
      rw [← hEq] at hs_mem_d
      have hsc_i : min (d i) (b i) ≤ c i := by
        simpa [s] using Set.mem_Iic.mp hs_mem_d.2 i
      exact le_min hsc_i (min_le_right (d i) (b i))
    have hMapEq : (convexProjFunctor a b hab).map (homOfLE hcd) = eqToHom hπEq :=
      Subsingleton.elim _ _
    have : IsIso (((resMod R (convexProjFunctor a b hab)).obj
        ((resSubposet R (Set.Icc a b)).obj M)).map (homOfLE hcd)) := by
      rw [resMod_obj_map, hMapEq]
      infer_instance
    have hcomm : M.map (homOfLE hcd) =
        e.inv.app c ≫
          ((resMod R (convexProjFunctor a b hab)).obj
            ((resSubposet R (Set.Icc a b)).obj M)).map (homOfLE hcd) ≫
          e.hom.app d := by
      rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
    rw [hcomm]
    infer_instance
  · by_cases hab_u : a + unitVec n ≤ b
    · have hnc : ¬ a + unitVec n ≤ c := fun hac ↦ hBox ⟨hac, hab_u⟩
      have hZeroC : Limits.IsZero (M.obj c) := hZeroOfNotAddLE c hnc
      have hZeroD : Limits.IsZero (M.obj d) := by
        by_contra hNotZeroD
        have hdSupp : d ∈ modSupp M := mem_modSupp_iff.mpr hNotZeroD
        rcases mem_upset_iff.mp (hSuppS hdSupp) with ⟨s, hs, hsd⟩
        have hs_mem : s ∈ S ∩ Set.Iic d := ⟨hs, Set.mem_Iic.mpr hsd⟩
        rw [← hEq] at hs_mem
        exact hnc (hs.1.trans (Set.mem_Iic.mp hs_mem.2))
      exact ⟨0, hZeroC.eq_of_src _ _, hZeroD.eq_of_src _ _⟩
    · have hAllZero : ∀ x : IntGrid n, Limits.IsZero (M.obj x) := fun x ↦ by
        rw [add_unitVec_le_iff] at hab_u
        push Not at hab_u
        rcases hab_u with ⟨i, hbi⟩
        have hEq_ab : a i = b i := le_antisymm (hab i) hbi
        have hnπ : ¬ a + unitVec n ≤ convexProjVal a b x := by
          rw [add_unitVec_le_iff]
          push Not
          refine ⟨i, ?_⟩
          rw [convexProjVal_apply, ← hEq_ab]
          exact max_le le_rfl (min_le_right (x i) (a i))
        exact (hZeroOfNotAddLE (convexProjVal a b x) hnπ).of_iso (e.app x).symm
      exact ⟨0, (hAllZero c).eq_of_src _ _, (hAllZero d).eq_of_src _ _⟩

/-- Variant of `isSDetermined_Icc_of_isEncodedBy_convexProj` phrased with `upset {a}`. -/
theorem isSDetermined_Icc_of_modSupp_subset_upset_singleton {R : Type u} [CommRing R] {n : ℕ}
    {a b : IntGrid n} (hab : a ≤ b) {M : IntGrid n ⥤ ModuleCat.{u} R}
    (hSupp : modSupp M ⊆ upset ({a} : Set (IntGrid n)))
    (hEnc : IsEncodedBy (convexProjFunctor a b hab) M) :
    IsSDetermined (Set.Icc (a + unitVec n) b) M :=
  isSDetermined_Icc_of_isEncodedBy_convexProj hab (upset_singleton a ▸ hSupp) hEnc

end GridSDeterminacy

/-! ### Interval cartesian factors, explicit $\alpha$/$\beta$ formulas, and $\beta \circ \alpha$ -/

section BoxAlphaBeta

/-- Coordinatewise interval factors $S_i := [a_i, b_i] \subseteq \overline{\mathbb{Z}}$ associated
to $a, b \in \mathbb{Z}^n$. -/
def boxFactors {n : ℕ} (a b : IntGrid n) : Fin n → Set (WithBot ℤ) :=
  fun i ↦ ((↑) : ℤ → WithBot ℤ) '' Set.Icc (a i) (b i)

theorem boxFactors_def {n : ℕ} (a b : IntGrid n) :
    boxFactors a b = fun i ↦ ((↑) : ℤ → WithBot ℤ) '' Set.Icc (a i) (b i) := rfl

@[simp, grind =]
theorem boxFactors_apply {n : ℕ} (a b : IntGrid n) (i : Fin n) :
    boxFactors a b i = ((↑) : ℤ → WithBot ℤ) '' Set.Icc (a i) (b i) := rfl

/-- The extended cartesian subset generated by `boxFactors a b` is `extBox a b`. -/
theorem extCartSet_boxFactors {n : ℕ} (a b : IntGrid n) :
    extCartSet (boxFactors a b) = extBox a b := by
  ext c
  rw [mem_extCartSet_iff, mem_extBox_iff]
  refine forall_congr' fun i ↦ ?_
  cases c i <;> simp [boxFactors_apply, Set.mem_Icc]

/-- Each coordinate factor `boxFactors a b i` is finite. -/
theorem boxFactors_finite {n : ℕ} (a b : IntGrid n) (i : Fin n) :
    (boxFactors a b i).Finite :=
  (Set.finite_Icc (a i) (b i)).image _

/-- When $a \le b$, each coordinate factor `boxFactors a b i` is nonempty. -/
theorem boxFactors_nonempty {n : ℕ} {a b : IntGrid n} (hab : a ≤ b) (i : Fin n) :
    (boxFactors a b i).Nonempty :=
  ⟨(a i : WithBot ℤ), a i, ⟨le_rfl, hab i⟩, rfl⟩

/-- Explicit coordinatewise formula for $\alpha_{\overline{[a, b]}}(c)$ when $a \le b$. -/
theorem alphaCart_boxFactors_apply {n : ℕ} {a b : IntGrid n} (hab : a ≤ b)
    (c : ExtIntGrid n) (i : Fin n) :
    (alphaCart (boxFactors a b) (boxFactors_finite a b) c).1 i =
      if c i < (a i : WithBot ℤ) then ⊥ else min (c i) (b i : WithBot ℤ) := by
  rw [alphaCart_apply]
  exact alphaCoord_Icc_eq (hab i) (boxFactors_finite a b i) (c i)

/-- Explicit coordinatewise formula for $\beta_{[a, b]}(d)$ on `extCartSet (boxFactors a b)`. -/
theorem betaCart_boxFactors_apply_extCartSet {n : ℕ} {a b : IntGrid n} (hab : a ≤ b)
    (d : ↥(extCartSet (boxFactors a b))) (i : Fin n) :
    (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab) d).1 i =
      match d.1 i with | ⊥ => (a i : WithBot ℤ) | (z : ℤ) => (z : WithBot ℤ) := by
  rw [betaCart_apply]
  exact betaCoord_Icc_eq (hab i) (boxFactors_finite a b i) (boxFactors_nonempty hab i)
    ⟨d.1 i, d.2 i trivial⟩

/-- Explicit coordinatewise formula for $\beta_{[a, b]}(d)$ when $a \le b$ and
$d \in \overline{[a, b]}$. -/
theorem betaCart_boxFactors_apply {n : ℕ} {a b : IntGrid n} (hab : a ≤ b)
    (d : ↥(extBox a b)) (i : Fin n) :
    (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab) d).1 i =
      match d.1 i with | ⊥ => (a i : WithBot ℤ) | (z : ℤ) => (z : WithBot ℤ) :=
  betaCart_boxFactors_apply_extCartSet hab d i

private theorem unbotD_mem_Icc_of_mem_cartSet {n : ℕ} {a b : IntGrid n} {x : ExtIntGrid n}
    (hx : x ∈ cartSet (boxFactors a b)) :
    (fun i ↦ (x i).unbotD (a i)) ∈ Set.Icc a b := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases mem_cartSet_iff.mp hx i with ⟨z, hz, hxz⟩
    change a i ≤ (x i).unbotD (a i)
    rw [← hxz, WithBot.unbotD_coe]
    exact hz.1
  · rcases mem_cartSet_iff.mp hx i with ⟨z, hz, hxz⟩
    change (x i).unbotD (a i) ≤ b i
    rw [← hxz, WithBot.unbotD_coe]
    exact hz.2

private theorem intToExtGrid_unbotD_of_mem_cartSet {n : ℕ} {a b : IntGrid n} {x : ExtIntGrid n}
    (hx : x ∈ cartSet (boxFactors a b)) :
    intToExtGrid n (fun i ↦ (x i).unbotD (a i)) = x :=
  funext fun i ↦ by
    rcases mem_cartSet_iff.mp hx i with ⟨z, _, hxz⟩
    rw [intToExtGrid_apply, ← hxz, WithBot.unbotD_coe]

/-- Canonical order isomorphism identifying `cartSet (boxFactors a b)` in $\overline{\mathbb{Z}}^n$
with the closed interval $[a, b] \subseteq \mathbb{Z}^n$. -/
def cartSetBoxOrderIso {n : ℕ} (a b : IntGrid n) :
    ↥(cartSet (boxFactors a b)) ≃o ↥(Set.Icc a b) where
  toEquiv :=
    { toFun := fun x ↦ ⟨fun i ↦ (x.1 i).unbotD (a i), by exact unbotD_mem_Icc_of_mem_cartSet x.2⟩
      invFun := fun y ↦
        ⟨intToExtGrid n y.1,
          by exact mem_cartSet_iff.mpr fun i ↦ ⟨y.1 i, ⟨y.2.1 i, y.2.2 i⟩, rfl⟩⟩
      left_inv := fun x ↦ by exact Subtype.ext (intToExtGrid_unbotD_of_mem_cartSet x.2)
      right_inv := fun _ ↦ by exact Subtype.ext <| funext fun _ ↦ rfl }
  map_rel_iff' {x₁ x₂} := by
    change (fun i ↦ (x₁.1 i).unbotD (a i)) ≤ (fun i ↦ (x₂.1 i).unbotD (a i)) ↔ x₁ ≤ x₂
    rw [← intToExtGrid_le_iff (n := n),
      intToExtGrid_unbotD_of_mem_cartSet x₁.2,
      intToExtGrid_unbotD_of_mem_cartSet x₂.2, Subtype.mk_le_mk]

@[simp, grind =]
theorem coe_cartSetBoxOrderIso_symm_apply {n : ℕ} (a b : IntGrid n) (y : ↥(Set.Icc a b)) :
    ((cartSetBoxOrderIso a b).symm y).1 = intToExtGrid n y.1 := rfl

@[simp]
theorem intToExtGrid_cartSetBoxOrderIso_apply {n : ℕ} (a b : IntGrid n)
    (x : ↥(cartSet (boxFactors a b))) :
    intToExtGrid n (cartSetBoxOrderIso a b x).1 = x.1 :=
  intToExtGrid_unbotD_of_mem_cartSet x.2

/-- For $a \le b$ and $c \in \mathbb{Z}^n$, $(\beta_{[a, b]} \circ \alpha_{\overline{[a, b]}})(c)$
in $\overline{\mathbb{Z}}^n$ equals the embedded convex projection $\pi(c)$. -/
theorem betaCart_alphaCart_intToExtGrid_val_eq {n : ℕ} {a b : IntGrid n} (hab : a ≤ b)
    (c : IntGrid n) :
    (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab)
      (alphaCart (boxFactors a b) (boxFactors_finite a b) (intToExtGrid n c))).1 =
      intToExtGrid n (convexProjVal a b c) := by
  ext i
  rw [betaCart_boxFactors_apply_extCartSet hab, alphaCart_boxFactors_apply hab,
    intToExtGrid_apply, intToExtGrid_apply, convexProjVal_apply]
  have hab_i : a i ≤ b i := hab i
  split_ifs with hlt
  · have hlt' : c i < a i := WithBot.coe_lt_coe.mp hlt
    rw [min_eq_left (by omega), max_eq_left (by omega)]
  · have hge : a i ≤ c i := WithBot.coe_le_coe.mp (le_of_not_gt hlt)
    have hmin : min (c i : WithBot ℤ) (b i : WithBot ℤ) = ((min (c i) (b i) : ℤ) : WithBot ℤ) := rfl
    rw [hmin, max_eq_right (by omega)]

/-- On $\mathbb{Z}^n$, the composition $\beta_{[a, b]} \circ \alpha_{\overline{[a, b]}}$ agrees with
the convex projection $\pi \colon \mathbb{Z}^n \to [a, b]$ as a grid point in $\mathbb{Z}^n$. -/
theorem betaCart_alphaCart_intToExtGrid_eq_convexProj {n : ℕ} {a b : IntGrid n} (hab : a ≤ b)
    (c : IntGrid n) :
    (cartSetBoxOrderIso a b
      (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab)
        (alphaCart (boxFactors a b) (boxFactors_finite a b) (intToExtGrid n c)))).1 =
      convexProjVal a b c :=
  intToExtGrid_injective n <| by
    rw [intToExtGrid_cartSetBoxOrderIso_apply, betaCart_alphaCart_intToExtGrid_val_eq hab]

/-- Bundled version of `betaCart_alphaCart_intToExtGrid_eq_convexProj` in `↥(Set.Icc a b)`. -/
theorem betaCart_alphaCart_intToExtGrid_eq_convexProjHom {n : ℕ} {a b : IntGrid n} (hab : a ≤ b)
    (c : IntGrid n) :
    cartSetBoxOrderIso a b
      (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab)
        (alphaCart (boxFactors a b) (boxFactors_finite a b) (intToExtGrid n c))) =
      convexProjHom a b hab c :=
  Subtype.ext (betaCart_alphaCart_intToExtGrid_eq_convexProj hab c)

end BoxAlphaBeta

/-! ### Shifted extended box isomorphism $\overline{\beta} \colon \overline{[a+u, b]} \to [a, b]$ -/

section ShiftedExtBox

/-- Membership monotonicity of `extBox` under shrinking the lower bound and expanding the upper
bound. -/
theorem mem_extBox_of_le {n : ℕ} {a₁ a₂ b₁ b₂ : IntGrid n} {d : ExtIntGrid n}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (hd : d ∈ extBox a₁ b₁) : d ∈ extBox a₂ b₂ := by
  rw [mem_extBox_iff] at hd ⊢
  intro i
  rcases hd i with ⟨hlo, hhi⟩ | hbot
  · exact Or.inl ⟨(WithBot.coe_le_coe.mpr (ha i)).trans hlo,
      hhi.trans (WithBot.coe_le_coe.mpr (hb i))⟩
  · exact Or.inr hbot

/-- Monotonicity of `extBox` under shrinking the lower bound and expanding the upper bound. -/
theorem extBox_subset_of_le {n : ℕ} {a₁ a₂ b₁ b₂ : IntGrid n}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) : extBox a₁ b₁ ⊆ extBox a₂ b₂ :=
  fun _ hd ↦ mem_extBox_of_le ha hb hd

private theorem unbotD_mem_Icc_of_mem_extBox_shifted {n : ℕ} {a b : IntGrid n} (hab : a ≤ b)
    {d : ExtIntGrid n} (hd : d ∈ extBox (a + unitVec n) b) :
    (fun i ↦ (d i).unbotD (a i)) ∈ Set.Icc a b := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hdi := mem_extBox_iff.mp hd i
    change a i ≤ (d i).unbotD (a i)
    cases hx : d i with
    | bot => rw [WithBot.unbotD_bot]
    | coe k =>
      rw [hx] at hdi
      rw [WithBot.unbotD_coe]
      rcases hdi with ⟨hlo, _⟩ | hbot
      · have hk : a i + 1 ≤ k := WithBot.coe_le_coe.mp hlo
        omega
      · cases hbot
  · have hdi := mem_extBox_iff.mp hd i
    change (d i).unbotD (a i) ≤ b i
    cases hx : d i with
    | bot => rw [WithBot.unbotD_bot]; exact hab i
    | coe k =>
      rw [hx] at hdi
      rw [WithBot.unbotD_coe]
      rcases hdi with ⟨_, hhi⟩ | hbot
      · exact WithBot.coe_le_coe.mp hhi
      · cases hbot

private theorem shiftedBoxInv_mem_extBox {n : ℕ} {a b p : IntGrid n} (hp : p ∈ Set.Icc a b) :
    (fun i ↦ if p i = a i then ⊥ else (p i : WithBot ℤ)) ∈ extBox (a + unitVec n) b := by
  rw [mem_extBox_iff]
  intro i
  change ((a i + 1 : ℤ) : WithBot ℤ) ≤ (if p i = a i then ⊥ else (p i : WithBot ℤ)) ∧
      (if p i = a i then ⊥ else (p i : WithBot ℤ)) ≤ (b i : WithBot ℤ) ∨
    (if p i = a i then ⊥ else (p i : WithBot ℤ)) = ⊥
  split_ifs with hpa
  · exact Or.inr rfl
  · have hp₁ : a i ≤ p i := hp.1 i
    have hp₂ : p i ≤ b i := hp.2 i
    exact Or.inl ⟨WithBot.coe_le_coe.mpr (by omega), WithBot.coe_le_coe.mpr hp₂⟩

/-- Order isomorphism $\overline{\beta} \colon \overline{[a + u, b]} \xrightarrow{\sim} [a, b]$
for any $a \le b$ in $\mathbb{Z}^n$, sending $-\infty$ in coordinate $i$ to $a_i$ and each integer
coordinate $k \in [a_i + 1, b_i]$ to $k$. -/
def extBoxShiftedOrderIso {n : ℕ} {a b : IntGrid n} (hab : a ≤ b) :
    ↥(extBox (a + unitVec n) b) ≃o ↥(Set.Icc a b) where
  toEquiv :=
    { toFun := fun d ↦
        ⟨fun i ↦ (d.1 i).unbotD (a i), by exact unbotD_mem_Icc_of_mem_extBox_shifted hab d.2⟩
      invFun := fun p ↦
        ⟨fun i ↦ if p.1 i = a i then ⊥ else (p.1 i : WithBot ℤ),
          by exact shiftedBoxInv_mem_extBox p.2⟩
      left_inv := fun d ↦ Subtype.ext <| funext fun i ↦ by
        have hdi := mem_extBox_iff.mp d.2 i
        change (if (d.1 i).unbotD (a i) = a i then ⊥
          else (((d.1 i).unbotD (a i) : ℤ) : WithBot ℤ)) = d.1 i
        cases hx : d.1 i with
        | bot => simp
        | coe k =>
          rw [hx] at hdi
          rw [WithBot.unbotD_coe]
          rcases hdi with ⟨hlo, _⟩ | hbot
          · have hk : a i + 1 ≤ k := WithBot.coe_le_coe.mp hlo
            split_ifs with hka
            · omega
            · rfl
          · cases hbot
      right_inv := fun p ↦ Subtype.ext <| funext fun i ↦ by
        change (if p.1 i = a i then (⊥ : WithBot ℤ) else (p.1 i : WithBot ℤ)).unbotD (a i) =
          p.1 i
        split_ifs with hpa
        · rw [WithBot.unbotD_bot, hpa]
        · rw [WithBot.unbotD_coe] }
  map_rel_iff' {d₁ d₂} := by
    change (fun i ↦ (d₁.1 i).unbotD (a i)) ≤ (fun i ↦ (d₂.1 i).unbotD (a i)) ↔ d₁ ≤ d₂
    rw [Subtype.mk_le_mk]
    refine forall_congr' fun i ↦ ?_
    have hd₁ := mem_extBox_iff.mp d₁.2 i
    have hd₂ := mem_extBox_iff.mp d₂.2 i
    change (d₁.1 i).unbotD (a i) ≤ (d₂.1 i).unbotD (a i) ↔ d₁.1 i ≤ d₂.1 i
    cases h₁ : d₁.1 i with
    | bot =>
      cases h₂ : d₂.1 i with
      | bot => simp
      | coe k₂ =>
        rw [h₂] at hd₂
        rw [WithBot.unbotD_bot, WithBot.unbotD_coe]
        rcases hd₂ with ⟨hlo, _⟩ | hbot
        · have hk₂ : a i + 1 ≤ k₂ := WithBot.coe_le_coe.mp hlo
          exact ⟨fun _ ↦ bot_le, fun _ ↦ by omega⟩
        · cases hbot
    | coe k₁ =>
      cases h₂ : d₂.1 i with
      | bot =>
        rw [h₁] at hd₁
        rw [WithBot.unbotD_coe, WithBot.unbotD_bot]
        rcases hd₁ with ⟨hlo, _⟩ | hbot
        · have hk₁ : a i + 1 ≤ k₁ := WithBot.coe_le_coe.mp hlo
          exact ⟨fun hle ↦ by omega, fun hle ↦ by cases hle⟩
        · cases hbot
      | coe k₂ =>
        rw [WithBot.unbotD_coe, WithBot.unbotD_coe]
        exact WithBot.coe_le_coe.symm

@[simp, grind =]
theorem extBoxShiftedOrderIso_apply_coord {n : ℕ} {a b : IntGrid n} (hab : a ≤ b)
    (d : ↥(extBox (a + unitVec n) b)) (i : Fin n) :
    (extBoxShiftedOrderIso hab d).1 i = (d.1 i).unbotD (a i) := rfl

theorem extBoxShiftedOrderIso_apply_match {n : ℕ} {a b : IntGrid n} (hab : a ≤ b)
    (d : ↥(extBox (a + unitVec n) b)) (i : Fin n) :
    (extBoxShiftedOrderIso hab d).1 i = match d.1 i with | ⊥ => a i | (k : ℤ) => k := by
  rw [extBoxShiftedOrderIso_apply_coord]
  cases d.1 i <;> rfl

@[simp, grind =]
theorem extBoxShiftedOrderIso_symm_apply_coord {n : ℕ} {a b : IntGrid n} (hab : a ≤ b)
    (p : ↥(Set.Icc a b)) (i : Fin n) :
    ((extBoxShiftedOrderIso hab).symm p).1 i =
      if p.1 i = a i then ⊥ else (p.1 i : WithBot ℤ) := rfl

/-- `extBoxShiftedOrderIso hab` is the restriction of $\beta_{[a, b]}$ to
$\overline{[a + u, b]} \subseteq \overline{[a, b]}$. -/
theorem extBoxShiftedOrderIso_eq_betaCart {n : ℕ} {a b : IntGrid n} (hab : a ≤ b)
    (d : ↥(extBox (a + unitVec n) b)) :
    extBoxShiftedOrderIso hab d =
      cartSetBoxOrderIso a b
        (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab)
          ⟨d.1, mem_extBox_of_le (le_add_unitVec a) le_rfl d.2⟩) := by
  apply Subtype.ext
  apply intToExtGrid_injective n
  rw [intToExtGrid_cartSetBoxOrderIso_apply]
  ext i
  rw [intToExtGrid_apply, extBoxShiftedOrderIso_apply_match,
    betaCart_boxFactors_apply_extCartSet hab]
  cases d.1 i <;> rfl

/-- For every $c \in \overline{\mathbb{Z}}^n$ and $a \le b$ in $\mathbb{Z}^n$,
$\overline{\beta}(\alpha_{\overline{[a + u, b]}}(c)) =
(\beta_{[a, b]} \circ \alpha_{\overline{[a, b]}})(c)$. -/
theorem extBoxShiftedOrderIso_alphaCart_eq {n : ℕ} {a b : IntGrid n} (hab : a ≤ b)
    (c : ExtIntGrid n) :
    extBoxShiftedOrderIso hab
      (alphaCart (boxFactors (a + unitVec n) b) (boxFactors_finite (a + unitVec n) b) c) =
      cartSetBoxOrderIso a b
        (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab)
          (alphaCart (boxFactors a b) (boxFactors_finite a b) c)) := by
  let lhs := extBoxShiftedOrderIso hab
    (alphaCart (boxFactors (a + unitVec n) b) (boxFactors_finite (a + unitVec n) b) c)
  let rhs := cartSetBoxOrderIso a b
    (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab)
      (alphaCart (boxFactors a b) (boxFactors_finite a b) c))
  change lhs = rhs
  ext i
  by_cases hEq_ab : a i = b i
  · have hl₁ : a i ≤ lhs.1 i := lhs.2.1 i
    have hl₂ : lhs.1 i ≤ b i := lhs.2.2 i
    have hr₁ : a i ≤ rhs.1 i := rhs.2.1 i
    have hr₂ : rhs.1 i ≤ b i := rhs.2.2 i
    omega
  · have hab_i : a i ≤ b i := hab i
    have hau_b : (a + unitVec n) i ≤ b i := by
      change a i + 1 ≤ b i
      omega
    have hlhs : lhs.1 i =
        match (alphaCart (boxFactors (a + unitVec n) b)
          (boxFactors_finite (a + unitVec n) b) c).1 i with
        | ⊥ => a i | (k : ℤ) => k :=
      extBoxShiftedOrderIso_apply_match hab _ i
    have hα_shift :
        (alphaCart (boxFactors (a + unitVec n) b) (boxFactors_finite (a + unitVec n) b) c).1 i =
          if c i < ((a i + 1 : ℤ) : WithBot ℤ) then ⊥ else min (c i) (b i : WithBot ℤ) := by
      rw [alphaCart_apply]
      exact alphaCoord_Icc_eq hau_b (boxFactors_finite (a + unitVec n) b i) (c i)
    have hrhs_ext : (rhs.1 i : WithBot ℤ) =
        (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab)
          (alphaCart (boxFactors a b) (boxFactors_finite a b) c)).1 i :=
      congr_fun (intToExtGrid_cartSetBoxOrderIso_apply a b
        (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab)
          (alphaCart (boxFactors a b) (boxFactors_finite a b) c))) i
    apply WithBot.coe_injective
    rw [hrhs_ext, betaCart_boxFactors_apply_extCartSet hab, alphaCart_boxFactors_apply hab,
      hlhs, hα_shift]
    cases hci : c i with
    | bot => simp
    | coe z =>
      split_ifs with h₁ h₂ h₂
      · rfl
      · have hz₁ : z < a i + 1 := WithBot.coe_lt_coe.mp h₁
        have hz₂ : a i ≤ z := WithBot.coe_le_coe.mp (le_of_not_gt h₂)
        have hz_eq : z = a i := by omega
        rw [hz_eq, min_eq_left (WithBot.coe_le_coe.mpr hab_i)]
      · have hz₁ : a i + 1 ≤ z := WithBot.coe_le_coe.mp (le_of_not_gt h₁)
        have hz₂ : z < a i := WithBot.coe_lt_coe.mp h₂
        omega
      · rfl

/-- For every $c \in \mathbb{Z}^n$ and $a \le b$,
$\overline{\beta}(\alpha_{\overline{[a + u, b]}}(c)) = \pi(c)$. -/
theorem extBoxShiftedOrderIso_alphaCart_intToExtGrid_eq {n : ℕ} {a b : IntGrid n} (hab : a ≤ b)
    (c : IntGrid n) :
    extBoxShiftedOrderIso hab
      (alphaCart (boxFactors (a + unitVec n) b) (boxFactors_finite (a + unitVec n) b)
        (intToExtGrid n c)) =
      convexProjHom a b hab c := by
  rw [extBoxShiftedOrderIso_alphaCart_eq hab (intToExtGrid n c),
    betaCart_alphaCart_intToExtGrid_eq_convexProjHom hab c]

end ShiftedExtBox

/-! ### Sharpened $\overline{[a+u, b]}$-determinacy, fiber isomorphisms, and main theorem -/

section MainTheorem

/-- For any $R\mathbb{Z}^n$-module $M$ and $a \le b$ in $\mathbb{Z}^n$, $M$ is encoded by the
convex projection $\pi \colon \mathbb{Z}^n \to [a, b]$ if and only if the coinduced module
$\overline{M}$ is $\overline{[a + u, b]}$-determined. -/
theorem isEncodedBy_convexProj_iff_isSDetermined_extBox {R : Type u} [CommRing R] {n : ℕ}
    {a b : IntGrid n} (hab : a ≤ b) (M : IntGrid n ⥤ ModuleCat.{u} R) :
    IsEncodedBy (convexProjFunctor a b hab) M ↔
      IsSDetermined (extBox (a + unitVec n) b) ((coinduceExt R n).obj M) := by
  let S' := boxFactors (a + unitVec n) b
  have hS' : ∀ i : Fin n, (S' i).Finite := boxFactors_finite (a + unitVec n) b
  have hDet : IsSDetermined (extBox (a + unitVec n) b) ((coinduceExt R n).obj M) ↔
      IsEncodedBy (alphaCartFunctor S' hS') ((coinduceExt R n).obj M) :=
    isSDetermined_iff_isEncodedBy_of_tildeSet_eq_self (extCartSet_finite hS')
      (tildeSet_extCartSet (S := S')) (alphaCartFunctor S' hS') (fun _ ↦ rfl)
      ((coinduceExt R n).obj M)
  rw [hDet, isEncodedBy_alphaCartFunctor_coinduceExt_iff hS' M,
    ← isEncodedBy_comp_orderIso_iff (intGridIncl n ⋙ alphaCartFunctor S' hS')
      (extBoxShiftedOrderIso hab) M]
  refine isEncodedBy_iff_of_natIso
    (NatIso.ofComponents (fun c ↦ eqToIso ?_) (fun _ ↦ Subsingleton.elim _ _)) M
  exact (extBoxShiftedOrderIso_alphaCart_intToExtGrid_eq hab c).symm

/-- Natural isomorphism identifying $\overline{M}$ with the pullback of $\mathrm{res}_{[a, b]} M$
along $\beta_{[a, b]} \circ \alpha_{\overline{[a, b]}}$ whenever
$\mathrm{res}_{\pi}\mathrm{res}_{[a, b]} M \cong M$. -/
noncomputable def coinduceIsoOfConvexProjIso {R : Type u} [CommRing R] {n : ℕ}
    {a b : IntGrid n} (hab : a ≤ b) {M : IntGrid n ⥤ ModuleCat.{u} R}
    (e : (resMod R (convexProjFunctor a b hab)).obj ((resSubposet R (Set.Icc a b)).obj M) ≅ M) :
    (coinduceExt R n).obj M ≅
      (resMod R
        (alphaCartFunctor (boxFactors a b) (boxFactors_finite a b) ⋙
          betaCartFunctor (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab) ⋙
          (cartSetBoxOrderIso a b).toOrderEmbedding.monotone.functor)).obj
        ((resSubposet R (Set.Icc a b)).obj M) := by
  let S := boxFactors a b
  let hS := boxFactors_finite a b
  let hne := boxFactors_nonempty hab
  let F_iso : ↥(cartSet S) ⥤ ↥(Set.Icc a b) :=
    (cartSetBoxOrderIso a b).toOrderEmbedding.monotone.functor
  let Q : ↥(cartSet S) ⥤ ModuleCat.{u} R :=
    (resMod R F_iso).obj ((resSubposet R (Set.Icc a b)).obj M)
  have eFunctor : convexProjFunctor a b hab ≅
      intGridIncl n ⋙ (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne) ⋙ F_iso :=
    NatIso.ofComponents
      (fun d ↦ eqToIso (betaCart_alphaCart_intToExtGrid_eq_convexProjHom hab d).symm)
      (fun _ ↦ Subsingleton.elim _ _)
  have eM : M ≅ (resMod R (intGridIncl n)).obj
      ((resMod R (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne)).obj Q) :=
    e.symm ≪≫
      Functor.isoWhiskerRight eFunctor ((resSubposet R (Set.Icc a b)).obj M) ≪≫
      Functor.associator (intGridIncl n) _ ((resSubposet R (Set.Icc a b)).obj M) ≪≫
      Functor.isoWhiskerLeft (intGridIncl n)
        (Functor.associator (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne) F_iso
          ((resSubposet R (Set.Icc a b)).obj M))
  exact coinduceIsoOfIsoResBetaAlphaCart hS hne eM ≪≫
    (Functor.associator (alphaCartFunctor S hS ⋙ betaCartFunctor S hS hne) F_iso
      ((resSubposet R (Set.Icc a b)).obj M)).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.associator (alphaCartFunctor S hS) (betaCartFunctor S hS hne) F_iso)
      ((resSubposet R (Set.Icc a b)).obj M)

/-- Pointwise evaluation isomorphism $\overline{M}(c) \cong M((\beta \circ \alpha)(c))$ at any
$c \in \overline{\mathbb{Z}}^n$ induced by a convex-projection encoding isomorphism of $M$. -/
noncomputable def coinduceExtObjIsoBetaAlphaOfConvexProjIso {R : Type u} [CommRing R] {n : ℕ}
    {a b : IntGrid n} (hab : a ≤ b) {M : IntGrid n ⥤ ModuleCat.{u} R}
    (e : (resMod R (convexProjFunctor a b hab)).obj ((resSubposet R (Set.Icc a b)).obj M) ≅ M)
    (c : ExtIntGrid n) :
    ((coinduceExt R n).obj M).obj c ≅
      M.obj (cartSetBoxOrderIso a b
        (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab)
          (alphaCart (boxFactors a b) (boxFactors_finite a b) c))).1 :=
  (coinduceIsoOfConvexProjIso hab e).app c

/-- If $M$ is encoded by the convex projection $\pi \colon \mathbb{Z}^n \to [a, b]$, then
$\overline{M}(c) \cong M((\beta \circ \alpha)(c))$ for every $c \in \overline{\mathbb{Z}}^n$. -/
theorem nonempty_coinduceExt_obj_iso_beta_alpha_of_isEncodedBy_convexProj
    {R : Type u} [CommRing R] {n : ℕ} {a b : IntGrid n} (hab : a ≤ b)
    {M : IntGrid n ⥤ ModuleCat.{u} R} (hEnc : IsEncodedBy (convexProjFunctor a b hab) M)
    (c : ExtIntGrid n) :
    Nonempty (((coinduceExt R n).obj M).obj c ≅
      M.obj (cartSetBoxOrderIso a b
        (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab)
          (alphaCart (boxFactors a b) (boxFactors_finite a b) c))).1) := by
  rcases (isEncodedBy_convexProjFunctor_iff hab M).mp hEnc with ⟨e⟩
  exact ⟨coinduceExtObjIsoBetaAlphaOfConvexProjIso hab e c⟩

/-- Pointwise evaluation isomorphism $\overline{M}(c) \cong M(\beta(c))$ for
$c \in \overline{[a, b]}$ induced by an explicit encoding isomorphism $\mathrm{res}_{\pi} N \cong
M$. -/
noncomputable def coinduceExtObjIsoBetaOfConvexProjIso {R : Type u} [CommRing R] {n : ℕ}
    {a b : IntGrid n} (hab : a ≤ b) {M : IntGrid n ⥤ ModuleCat.{u} R}
    {N : ↥(Set.Icc a b) ⥤ ModuleCat.{u} R}
    (e : (resMod R (convexProjFunctor a b hab)).obj N ≅ M) (c : ↥(extBox a b)) :
    ((coinduceExt R n).obj M).obj c.1 ≅
      M.obj (cartSetBoxOrderIso a b
        (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab) c)).1 :=
  let e' : (resMod R (convexProjFunctor a b hab)).obj ((resSubposet R (Set.Icc a b)).obj M) ≅ M :=
    (resMod R (convexProjFunctor a b hab)).mapIso
      (isoResSubposetOfRetraction (convexProjFunctor a b hab)
        (convexProjFunctor_obj_eq_self hab) e).symm ≪≫ e
  coinduceExtObjIsoBetaAlphaOfConvexProjIso hab e' c.1 ≪≫
    eqToIso (congrArg
      (fun x ↦ M.obj (cartSetBoxOrderIso a b
        (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab) x)).1)
      (alphaCart_eq_self_of_mem (boxFactors_finite a b) c))

/-- If $M$ has an encoding by $[a, b]$ with the convex projection $\pi \colon \mathbb{Z}^n \to
[a, b]$, then $\overline{M}(c) \cong M(\beta(c))$ for every $c \in \overline{[a, b]}$. -/
theorem coinduceExtObjIsoBeta_of_isEncodedBy_convexProj {R : Type u} [CommRing R] {n : ℕ}
    {a b : IntGrid n} (hab : a ≤ b) {M : IntGrid n ⥤ ModuleCat.{u} R}
    (hEnc : IsEncodedBy (convexProjFunctor a b hab) M) (c : ↥(extBox a b)) :
    Nonempty (((coinduceExt R n).obj M).obj c.1 ≅
      M.obj (cartSetBoxOrderIso a b
        (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab) c)).1) := by
  rcases (isEncodedBy_iff (convexProjFunctor a b hab) M).mp hEnc with ⟨N, ⟨e⟩⟩
  exact ⟨coinduceExtObjIsoBetaOfConvexProjIso hab e c⟩

/-- For every $c \in \overline{[a, b]}$ ($a \le b$), $c$ and $\beta_{[a, b]}(c)$ have the same
downset intersection with $\overline{[a + u, b]}$. -/
theorem extBox_shifted_inter_Iic_betaCart {n : ℕ} {a b : IntGrid n} (hab : a ≤ b)
    (c : ↥(extBox a b)) :
    extBox (a + unitVec n) b ∩ Set.Iic c.1 =
      extBox (a + unitVec n) b ∩
        Set.Iic (betaCart (boxFactors a b) (boxFactors_finite a b)
          (boxFactors_nonempty hab) c).1 := by
  have hle : c.1 ≤
      (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab) c).1 :=
    le_betaCart (boxFactors_finite a b) (boxFactors_nonempty hab) c
  ext d
  simp only [Set.mem_inter_iff, Set.mem_Iic]
  refine ⟨fun ⟨hd, hdc⟩ ↦ ⟨hd, hdc.trans hle⟩, fun ⟨hd, hdβ⟩ ↦ ⟨hd, fun i ↦ ?_⟩⟩
  have hd_i := mem_extBox_iff.mp hd i
  have hdβ_i : d i ≤
      (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab) c).1 i :=
    hdβ i
  rw [betaCart_boxFactors_apply_extCartSet hab c i] at hdβ_i
  cases hci : c.1 i with
  | coe z =>
    rw [hci] at hdβ_i
    exact hdβ_i
  | bot =>
    rw [hci] at hdβ_i
    rcases hd_i with ⟨hlo, _⟩ | hbot
    · have hk : ((a i + 1 : ℤ) : WithBot ℤ) ≤ (a i : WithBot ℤ) := hlo.trans hdβ_i
      have hk' : a i + 1 ≤ a i := WithBot.coe_le_coe.mp hk
      omega
    · rw [hbot]

/-- Canonical fiber isomorphism $\overline{M}(c) \cong M(\beta(c))$ for $c \in \overline{[a, b]}$
when $\overline{M}$ is $\overline{[a + u, b]}$-determined, induced by the transition map
$\overline{M}(c \le \beta(c))$ and integer-grid evaluation `coinduceExtObjIntIso`. -/
noncomputable def coinduceExtObjIsoBetaOfIsSDeterminedExtBox {R : Type u} [CommRing R] {n : ℕ}
    {a b : IntGrid n} (hab : a ≤ b) {M : IntGrid n ⥤ ModuleCat.{u} R}
    (hDet : IsSDetermined (extBox (a + unitVec n) b) ((coinduceExt R n).obj M))
    (c : ↥(extBox a b)) :
    ((coinduceExt R n).obj M).obj c.1 ≅
      M.obj (cartSetBoxOrderIso a b
        (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab) c)).1 := by
  let p := cartSetBoxOrderIso a b
    (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab) c)
  have hp_eq : intToExtGrid n p.1 =
      (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab) c).1 :=
    intToExtGrid_cartSetBoxOrderIso_apply a b _
  have hcp : c.1 ≤ intToExtGrid n p.1 :=
    hp_eq ▸ le_betaCart (boxFactors_finite a b) (boxFactors_nonempty hab) c
  have hInter : extBox (a + unitVec n) b ∩ Set.Iic c.1 =
      extBox (a + unitVec n) b ∩ Set.Iic (intToExtGrid n p.1) := by
    rw [hp_eq]
    exact extBox_shifted_inter_Iic_betaCart hab c
  have : IsIso (((coinduceExt R n).obj M).map (homOfLE hcp)) :=
    ((isSDetermined_iff (extBox (a + unitVec n) b) ((coinduceExt R n).obj M)).mp hDet).2 hcp hInter
  exact asIso (((coinduceExt R n).obj M).map (homOfLE hcp)) ≪≫ coinduceExtObjIntIso M p.1

/-- If an $R\mathbb{Z}^n$-module $M$ is finitely determined, then its coinduced extension
$\overline{M}$ on $\overline{\mathbb{Z}}^n$ is pointwise finitely presented. -/
theorem isPointwiseFP_coinduceExt_of_isFinitelyDetermined {R : Type u} [CommRing R] {n : ℕ}
    {M : IntGrid n ⥤ ModuleCat.{u} R} (hFD : IsFinitelyDetermined M) :
    IsPointwiseFinitelyPresented ((coinduceExt R n).obj M) := by
  rcases hFD with ⟨hFP, a, b, hab, hEnc⟩
  rw [isPointwiseFinitelyPresented_iff]
  intro c
  rcases nonempty_coinduceExt_obj_iso_beta_alpha_of_isEncodedBy_convexProj hab hEnc c with ⟨e⟩
  have := (isPointwiseFinitelyPresented_iff M).mp hFP
    (cartSetBoxOrderIso a b
      (betaCart (boxFactors a b) (boxFactors_finite a b) (boxFactors_nonempty hab)
        (alphaCart (boxFactors a b) (boxFactors_finite a b) c))).1
  exact Module.FinitePresentation.of_equiv e.symm.toLinearEquiv

/-- Pointwise finite presentation of $\overline{M}$ restricts along $\mathbb{Z}^n \hookrightarrow
\overline{\mathbb{Z}}^n$ to pointwise finite presentation of $M$. -/
theorem isPointwiseFP_of_coinduceExt {R : Type u} [CommRing R] {n : ℕ}
    {M : IntGrid n ⥤ ModuleCat.{u} R}
    (hFP : IsPointwiseFinitelyPresented ((coinduceExt R n).obj M)) :
    IsPointwiseFinitelyPresented M := by
  rw [isPointwiseFinitelyPresented_iff] at hFP ⊢
  intro d
  have := hFP (intToExtGrid n d)
  exact Module.FinitePresentation.of_equiv (coinduceExtObjIntIso M d).toLinearEquiv

/-- Unconditional encoding equivalence: $M$ has a convex-projection encoding onto some closed
interval $[a, b] \subseteq \mathbb{Z}^n$ if and only if $\overline{M}$ is $S$-determined for some
finite subset $S \subseteq \overline{\mathbb{Z}}^n$. -/
theorem exists_isEncodedBy_convexProj_iff_exists_isSDetermined_coinduceExt
    {R : Type u} [CommRing R] {n : ℕ} (M : IntGrid n ⥤ ModuleCat.{u} R) :
    (∃ (a b : IntGrid n) (hab : a ≤ b), IsEncodedBy (convexProjFunctor a b hab) M) ↔
      ∃ S : Set (ExtIntGrid n), S.Finite ∧ IsSDetermined S ((coinduceExt R n).obj M) := by
  constructor
  · rintro ⟨a, b, hab, hEnc⟩
    exact ⟨extBox (a + unitVec n) b, extBox_finite (a + unitVec n) b,
      (isEncodedBy_convexProj_iff_isSDetermined_extBox hab M).mp hEnc⟩
  · rintro ⟨S, hS, hDet⟩
    rcases exists_extBox_superset_of_finite hS with ⟨a₀, b, ha₀b, hSub⟩
    let a : IntGrid n := a₀ - unitVec n
    have ha_add : a + unitVec n = a₀ := sub_add_cancel a₀ (unitVec n)
    have hab : a ≤ b := fun i ↦ by
      have hi : a₀ i ≤ b i := ha₀b i
      change a₀ i - 1 ≤ b i
      omega
    have hDetBox : IsSDetermined (extBox (a + unitVec n) b) ((coinduceExt R n).obj M) :=
      hDet.mono (ha_add ▸ hSub)
    exact ⟨a, b, hab, (isEncodedBy_convexProj_iff_isSDetermined_extBox hab M).mpr hDetBox⟩

/-- For a pointwise finitely presented $R\mathbb{Z}^n$-module $M$, $M$ is finitely determined if and
only if $\overline{M}$ is $S$-determined for some finite subset $S \subseteq
\overline{\mathbb{Z}}^n$. -/
theorem isFinitelyDetermined_iff_exists_isSDetermined_coinduceExt
    {R : Type u} [CommRing R] {n : ℕ} {M : IntGrid n ⥤ ModuleCat.{u} R}
    (hFP : IsPointwiseFinitelyPresented M) :
    IsFinitelyDetermined M ↔
      ∃ S : Set (ExtIntGrid n), S.Finite ∧ IsSDetermined S ((coinduceExt R n).obj M) := by
  rw [isFinitelyDetermined_iff,
    ← exists_isEncodedBy_convexProj_iff_exists_isSDetermined_coinduceExt]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hFP, h⟩⟩

/-- For a pointwise finitely presented $R\mathbb{Z}^n$-module $M$, $\overline{M}$ is $S$-determined
for some finite subset $S \subseteq \overline{\mathbb{Z}}^n$ if and only if $\overline{M}$ is a
finitely presented $R\overline{\mathbb{Z}}^n$-module. -/
theorem exists_isSDetermined_coinduceExt_iff_isFinitelyPresentedMod
    {R : Type u} [CommRing R] {n : ℕ} {M : IntGrid n ⥤ ModuleCat.{u} R}
    (hFP : IsPointwiseFinitelyPresented M) :
    (∃ S : Set (ExtIntGrid n), S.Finite ∧ IsSDetermined S ((coinduceExt R n).obj M)) ↔
      IsFinitelyPresentedMod ((coinduceExt R n).obj M) := by
  refine ⟨fun h ↦ ?_, fun hFPExt ↦ hFPExt.exists_finite_isSDetermined⟩
  have hFD : IsFinitelyDetermined M :=
    (isFinitelyDetermined_iff_exists_isSDetermined_coinduceExt hFP).mpr h
  have hFPExt : IsPointwiseFinitelyPresented ((coinduceExt R n).obj M) :=
    isPointwiseFP_coinduceExt_of_isFinitelyDetermined hFD
  rcases h with ⟨S, hS, hDet⟩
  exact isFinitelyPresentedMod_of_isPointwiseFP_of_isSDetermined hFPExt hS hDet

/-- For a pointwise finitely presented $R\mathbb{Z}^n$-module $M$, $M$ is finitely determined if and
only if its coinduced extension $\overline{M}$ is finitely presented. -/
theorem isFinitelyDetermined_iff_isFinitelyPresentedMod_coinduceExt
    {R : Type u} [CommRing R] {n : ℕ} {M : IntGrid n ⥤ ModuleCat.{u} R}
    (hFP : IsPointwiseFinitelyPresented M) :
    IsFinitelyDetermined M ↔ IsFinitelyPresentedMod ((coinduceExt R n).obj M) :=
  (isFinitelyDetermined_iff_exists_isSDetermined_coinduceExt hFP).trans
    (exists_isSDetermined_coinduceExt_iff_isFinitelyPresentedMod hFP)

/-- Unconditional equivalence between finite determinacy of any $R\mathbb{Z}^n$-module $M$ and
finite presentation of its coinduced extension $\overline{M}$ (with pointwise finite presentation of
$M$ deduced automatically in the reverse direction from finite presentation of $\overline{M}$). -/
theorem isFinitelyDetermined_iff_isFinitelyPresentedMod_coinduceExt_unconditional
    {R : Type u} [CommRing R] {n : ℕ} (M : IntGrid n ⥤ ModuleCat.{u} R) :
    IsFinitelyDetermined M ↔ IsFinitelyPresentedMod ((coinduceExt R n).obj M) :=
  ⟨fun hFD ↦ (isFinitelyDetermined_iff_isFinitelyPresentedMod_coinduceExt hFD.1).mp hFD,
    fun hFPExt ↦
      (isFinitelyDetermined_iff_isFinitelyPresentedMod_coinduceExt
        (isPointwiseFP_of_coinduceExt hFPExt.isPointwiseFinitelyPresented)).mpr hFPExt⟩

/-- Three-way equivalence for a pointwise finitely presented $R\mathbb{Z}^n$-module $M$:
1. $M$ is finitely determined;
2. $\overline{M}$ is $S$-determined for some finite subset $S \subseteq \overline{\mathbb{Z}}^n$;
3. $\overline{M}$ is finitely presented. -/
theorem finitelyDetermined_tfae {R : Type u} [CommRing R] {n : ℕ}
    {M : IntGrid n ⥤ ModuleCat.{u} R} (hFP : IsPointwiseFinitelyPresented M) :
    [IsFinitelyDetermined M,
     ∃ S : Set (ExtIntGrid n), S.Finite ∧ IsSDetermined S ((coinduceExt R n).obj M),
     IsFinitelyPresentedMod ((coinduceExt R n).obj M)].TFAE := by
  refine List.tfae_of_forall
    (b := ∃ S : Set (ExtIntGrid n), S.Finite ∧ IsSDetermined S ((coinduceExt R n).obj M))
    fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact isFinitelyDetermined_iff_exists_isSDetermined_coinduceExt hFP
  · exact Iff.rfl
  · exact (exists_isSDetermined_coinduceExt_iff_isFinitelyPresentedMod hFP).symm

/-! ### Canonical benchmark instances: free representable and constant $R\mathbb{Z}^n$-modules -/

/-- Every free representable $R\mathbb{Z}^n$-module $R[\mathrm{Mor}_{\mathbb{Z}^n}(s, -)]$ is
finitely determined, hence its coinduced extension on $\overline{\mathbb{Z}}^n$ is finitely
presented. -/
theorem isFinitelyDetermined_freeMorMod (R : Type u) [CommRing R] {n : ℕ} (s : IntGrid n) :
    IsFinitelyDetermined (freeMorMod R s) := by
  have hFP : IsPointwiseFinitelyPresented (freeMorMod R s) :=
    (isPointwiseFinitelyPresented_iff _).mpr fun c ↦ instFinitePresentationFreeMorModObj R s c
  rw [isFinitelyDetermined_iff_step_isIso hFP]
  refine ⟨s - unitVec n, s, fun i ↦ by change s i - 1 ≤ s i; omega, fun c i hc ↦ ?_⟩
  refine isIso_freeMorMod_map_of_le_iff R (le_add_stdBasisVec c i)
    ⟨fun hsc ↦ hsc.trans (le_add_stdBasisVec c i), fun hsc' ↦ ?_⟩
  have hsi_le : s i ≤ c i + 1 := by
    have h := hsc' i
    change s i ≤ c i + stdBasisVec i i at h
    rwa [stdBasisVec_apply_self] at h
  have hsi_c : s i ≤ c i := by
    by_contra hlt
    apply hc
    exact ⟨by change s i - 1 ≤ c i; omega, by omega⟩
  intro j
  by_cases hji : j = i
  · subst hji; exact hsi_c
  · have h := hsc' j
    change s j ≤ c j + stdBasisVec i j at h
    rwa [stdBasisVec_apply_of_ne hji, add_zero] at h

/-- Every constant $R\mathbb{Z}^n$-module with finitely presented fiber $V$ is finitely
determined. -/
theorem isFinitelyDetermined_const {R : Type u} [CommRing R] (n : ℕ)
    (V : ModuleCat.{u} R) [Module.FinitePresentation R V] :
    IsFinitelyDetermined ((Functor.const (IntGrid n)).obj V) := by
  refine ⟨(isPointwiseFinitelyPresented_iff _).mpr fun _ ↦ by
      change Module.FinitePresentation R V; infer_instance,
    0, 0, le_rfl, ?_⟩
  exact (isEncodedBy_convexProjFunctor_iff (le_rfl : (0 : IntGrid n) ≤ 0) _).mpr ⟨Iso.refl _⟩

end MainTheorem

end Papers.arxiv_2301_08538
