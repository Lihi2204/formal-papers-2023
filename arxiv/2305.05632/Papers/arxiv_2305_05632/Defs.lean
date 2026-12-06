module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács, Zoltán Lóránt Nagy,
   "Avoiding intersections of given size in finite affine spaces AG(n,2)", arXiv:2305.05632v3,
   https://arxiv.org/abs/2305.05632, DOI: https://doi.org/10.1016/j.jcta.2024.105959. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Field.GeomSum
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Core Definitions and Preliminary Lemmas for Avoiding Intersections in $\mathrm{AG}(n, 2)$

This module develops the core affine-geometric definitions and preliminary results on $k$-flats,
forcing spectra, subspace-evasive point sets, flat profiles, parallel flat counts, least absolute
residues, Gaussian binomial bounds, and balanced hyperplanes for avoiding intersections of given
size in finite affine spaces.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_05632

/-! ### $k$-Flats, Coset Flats, and Point-Set Intersections -/

/-- A $k$-flat in $\mathrm{AG}(n, F)$ is a nonempty affine subspace of $F^n$ whose direction has
dimension $k$. -/
def IsKFlat (F : Type*) [Field F] {n : ℕ} (k : ℕ)
    (H : AffineSubspace F (Fin n → F)) : Prop :=
  H ≠ ⊥ ∧ Module.finrank F H.direction = k

/-- Definitional unfolding of `IsKFlat`. -/
theorem isKFlat_def (F : Type*) [Field F] {n : ℕ} (k : ℕ)
    (H : AffineSubspace F (Fin n → F)) :
    IsKFlat F k H = (H ≠ ⊥ ∧ Module.finrank F H.direction = k) := by rfl

/-- Characterization of a $k$-flat by nonemptiness and direction dimension. -/
@[simp]
theorem isKFlat_iff {F : Type*} [Field F] {n k : ℕ} {H : AffineSubspace F (Fin n → F)} :
    IsKFlat F k H ↔ H ≠ ⊥ ∧ Module.finrank F H.direction = k := by rfl

/-- A $k$-flat is not the empty affine subspace $\bot$. -/
theorem IsKFlat.ne_bot {F : Type*} [Field F] {n k : ℕ}
    {H : AffineSubspace F (Fin n → F)} (hH : IsKFlat F k H) : H ≠ ⊥ := hH.1

/-- Underlying point set of a $k$-flat is nonempty. -/
theorem IsKFlat.nonempty {F : Type*} [Field F] {n k : ℕ}
    {H : AffineSubspace F (Fin n → F)} (hH : IsKFlat F k H) :
    (H : Set (Fin n → F)).Nonempty :=
  (AffineSubspace.nonempty_iff_ne_bot H).mpr hH.1

/-- Direction of a $k$-flat has dimension $k$. -/
theorem IsKFlat.finrank_direction {F : Type*} [Field F] {n k : ℕ}
    {H : AffineSubspace F (Fin n → F)} (hH : IsKFlat F k H) :
    Module.finrank F H.direction = k := hH.2

/-- Dimension of any $k$-flat in $F^n$ is at most $n$. -/
theorem IsKFlat.finrank_le {F : Type*} [Field F] {n k : ℕ}
    {H : AffineSubspace F (Fin n → F)} (hH : IsKFlat F k H) : k ≤ n :=
  calc k = Module.finrank F H.direction := hH.2.symm
    _ ≤ Module.finrank F (Fin n → F) := Submodule.finrank_le H.direction
    _ = n := Module.finrank_fin_fun F

/-- The coset affine subspace $x + W$ with basepoint $x$ and direction $W \le F^n$. -/
def cosetFlat {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) (x : Fin n → F) : AffineSubspace F (Fin n → F) :=
  AffineSubspace.mk' x W

/-- Definitional unfolding of `cosetFlat`. -/
theorem cosetFlat_def {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) (x : Fin n → F) :
    cosetFlat W x = AffineSubspace.mk' x W := by rfl

/-- Membership in `cosetFlat W x` holds if and only if the difference from $x$ lies in $W$. -/
@[simp]
theorem mem_cosetFlat_iff {F : Type*} [Field F] {n : ℕ}
    {W : Submodule F (Fin n → F)} {x y : Fin n → F} :
    y ∈ cosetFlat W x ↔ y - x ∈ W := by
  rw [cosetFlat_def]; exact AffineSubspace.mem_mk'

/-- The basepoint $x$ belongs to `cosetFlat W x`. -/
theorem self_mem_cosetFlat {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) (x : Fin n → F) : x ∈ cosetFlat W x := by simp

/-- A coset flat is never empty. -/
@[simp]
theorem cosetFlat_ne_bot {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) (x : Fin n → F) : cosetFlat W x ≠ ⊥ :=
  (AffineSubspace.nonempty_iff_ne_bot _).mp ⟨x, self_mem_cosetFlat W x⟩

/-- Direction of `cosetFlat W x` is $W$. -/
@[simp]
theorem cosetFlat_direction {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) (x : Fin n → F) : (cosetFlat W x).direction = W := by
  rw [cosetFlat_def]; exact AffineSubspace.direction_mk' x W

/-- A coset flat `cosetFlat W x` is a $k$-flat if and only if $\dim_F W = k$. -/
theorem isKFlat_cosetFlat_iff {F : Type*} [Field F] {n k : ℕ}
    {W : Submodule F (Fin n → F)} {x : Fin n → F} :
    IsKFlat F k (cosetFlat W x) ↔ Module.finrank F W = k := by
  rw [isKFlat_iff, cosetFlat_direction]; simp

/-- Two coset flats with direction $W$ are equal if and only if their basepoint difference lies in
$W$. -/
theorem cosetFlat_eq_iff {F : Type*} [Field F] {n : ℕ}
    {W : Submodule F (Fin n → F)} {x y : Fin n → F} :
    cosetFlat W x = cosetFlat W y ↔ x - y ∈ W := by
  rw [cosetFlat_def, cosetFlat_def]; exact AffineSubspace.mk'_eq_mk'_iff

/-- Any nonempty affine subspace equals the coset flat of its direction through any of its
points. -/
theorem cosetFlat_direction_eq {F : Type*} [Field F] {n : ℕ}
    {H : AffineSubspace F (Fin n → F)} {x : Fin n → F} (hx : x ∈ H) :
    cosetFlat H.direction x = H := by
  rw [cosetFlat_def]; exact AffineSubspace.mk'_eq hx

/-- Every $k$-flat can be written as `cosetFlat W x` for a $k$-dimensional subspace $W$. -/
theorem IsKFlat.exists_eq_cosetFlat {F : Type*} [Field F] {n k : ℕ}
    {H : AffineSubspace F (Fin n → F)} (hH : IsKFlat F k H) :
    ∃ (W : Submodule F (Fin n → F)) (x : Fin n → F),
      Module.finrank F W = k ∧ H = cosetFlat W x := by
  obtain ⟨x, hx⟩ := hH.nonempty
  exact ⟨H.direction, x, hH.2, (cosetFlat_direction_eq hx).symm⟩

/-- Finite intersection of a finite point set $S \subseteq F^n$ with an affine subspace $H$. -/
noncomputable def flatInter {F : Type*} [Field F] {n : ℕ}
    (S : Finset (Fin n → F)) (H : AffineSubspace F (Fin n → F)) : Finset (Fin n → F) := by
  classical exact S.filter (· ∈ H)

/-- Explicit filter characterization of `flatInter`. -/
theorem flatInter_def {F : Type*} [Field F] {n : ℕ}
    (S : Finset (Fin n → F)) (H : AffineSubspace F (Fin n → F)) [DecidablePred (· ∈ H)] :
    flatInter S H = S.filter (· ∈ H) := by
  unfold flatInter; ext x; simp

/-- Membership in `flatInter S H` is conjunction of membership in $S$ and in $H$. -/
@[simp]
theorem mem_flatInter {F : Type*} [Field F] {n : ℕ}
    {S : Finset (Fin n → F)} {H : AffineSubspace F (Fin n → F)} {x : Fin n → F} :
    x ∈ flatInter S H ↔ x ∈ S ∧ x ∈ H := by
  classical rw [flatInter_def, Finset.mem_filter]

/-- `flatInter S H` is a subset of $S$. -/
theorem flatInter_subset {F : Type*} [Field F] {n : ℕ}
    (S : Finset (Fin n → F)) (H : AffineSubspace F (Fin n → F)) :
    flatInter S H ⊆ S := fun _ hx ↦ (mem_flatInter.mp hx).1

/-- Monotonicity of `flatInter` in the point set argument. -/
theorem flatInter_mono {F : Type*} [Field F] {n : ℕ}
    {S₁ S₂ : Finset (Fin n → F)} (h : S₁ ⊆ S₂) (H : AffineSubspace F (Fin n → F)) :
    flatInter S₁ H ⊆ flatInter S₂ H := by
  intro x hx; rw [mem_flatInter] at hx ⊢; exact ⟨h hx.1, hx.2⟩

/-- Intersection of the empty point set with any affine subspace is empty. -/
@[simp]
theorem flatInter_empty {F : Type*} [Field F] {n : ℕ}
    (H : AffineSubspace F (Fin n → F)) : flatInter (∅ : Finset (Fin n → F)) H = ∅ := by
  ext x; simp

/-- Cardinality of `flatInter` on a linear subspace seen as an affine subspace. -/
theorem card_flatInter_toAffineSubspace {F : Type*} [Field F] {n : ℕ}
    (S : Finset (Fin n → F)) (W : Submodule F (Fin n → F)) [DecidablePred (· ∈ W)] :
    (flatInter S W.toAffineSubspace).card = (S.filter (· ∈ W)).card := by
  congr 1; ext x; simp

/-- A $k$-flat in $\mathrm{AG}(n, F)$ over a finite field $F$ contains exactly $|F|^k$ points. -/
theorem card_flatInter_univ_of_isKFlat {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    {H : AffineSubspace F (Fin n → F)} (hH : IsKFlat F k H) :
    (flatInter Finset.univ H).card = Fintype.card F ^ k := by
  classical
  obtain ⟨W, x, hdim, rfl⟩ := hH.exists_eq_cosetFlat
  have hbij : (flatInter Finset.univ (cosetFlat W x)).card =
      (Finset.univ : Finset W).card := by
    refine Finset.card_bij (fun y hy ↦ ⟨y - x, ?_⟩) (fun y _ ↦ Finset.mem_univ _)
        (fun y₁ _ y₂ _ h ↦ sub_left_inj.mp (Subtype.ext_iff.mp h))
        (fun v _ ↦ ⟨(v : Fin n → F) + x, ?_, by ext; simp⟩)
    · exact mem_cosetFlat_iff.mp (mem_flatInter.mp hy).2
    · exact mem_flatInter.mpr ⟨Finset.mem_univ _, mem_cosetFlat_iff.mpr (by simp)⟩
  rw [hbij, Finset.card_univ, Module.card_eq_pow_finrank (K := F), hdim]

/-- Any finite point set intersects a $k$-flat in at most $|F|^k$ points. -/
theorem card_flatInter_le_pow {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (S : Finset (Fin n → F)) {H : AffineSubspace F (Fin n → F)} (hH : IsKFlat F k H) :
    (flatInter S H).card ≤ Fintype.card F ^ k :=
  (Finset.card_le_card (flatInter_mono (Finset.subset_univ S) H)).trans_eq
    (card_flatInter_univ_of_isKFlat hH)

/-- Intersection sizes of $S$ and its complement $S^c$ with a $k$-flat sum to $|F|^k$. -/
theorem card_flatInter_add_compl {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}
    (S : Finset (Fin n → F)) {H : AffineSubspace F (Fin n → F)} (hH : IsKFlat F k H) :
    (flatInter S H).card + (flatInter Sᶜ H).card = Fintype.card F ^ k := by
  have hdisj : Disjoint (flatInter S H) (flatInter Sᶜ H) := Finset.disjoint_left.mpr
    fun _ hx₁ hx₂ ↦ (Finset.mem_compl.mp (mem_flatInter.mp hx₂).1) (mem_flatInter.mp hx₁).1
  have hunion : flatInter S H ∪ flatInter Sᶜ H = flatInter Finset.univ H := by
    ext x; simp only [Finset.mem_union, mem_flatInter, Finset.mem_compl, Finset.mem_univ, true_and]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_flatInter_univ_of_isKFlat hH]

/-- Intersection size is additive over disjoint unions of point sets. -/
theorem card_flatInter_union_of_disjoint {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {S₁ S₂ : Finset (Fin n → F)} (h : Disjoint S₁ S₂) (H : AffineSubspace F (Fin n → F)) :
    (flatInter (S₁ ∪ S₂) H).card = (flatInter S₁ H).card + (flatInter S₂ H).card := by
  have hdisj := h.mono (flatInter_subset S₁ H) (flatInter_subset S₂ H)
  have hunion : flatInter (S₁ ∪ S₂) H = flatInter S₁ H ∪ flatInter S₂ H := by
    ext x; simp only [Finset.mem_union, mem_flatInter]; tauto
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Intersection size with a set difference $S_2 \setminus S_1$ for $S_1 \subseteq S_2$. -/
theorem card_flatInter_sdiff_of_subset {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {S₁ S₂ : Finset (Fin n → F)} (h : S₁ ⊆ S₂) (H : AffineSubspace F (Fin n → F)) :
    (flatInter (S₂ \ S₁) H).card = (flatInter S₂ H).card - (flatInter S₁ H).card := by
  have hdisj : Disjoint S₁ (S₂ \ S₁) := disjoint_sdiff_self_right
  have hcard := card_flatInter_union_of_disjoint hdisj H
  rw [Finset.union_sdiff_of_subset h] at hcard; omega

/-! ### Affine Equivariance and Existence of $k$-Flats -/

/-- Affine equivalences preserve $k$-flats. -/
theorem isKFlat_map_affineEquiv {F : Type*} [Field F] {n k : ℕ}
    (e : (Fin n → F) ≃ᵃ[F] (Fin n → F)) (H : AffineSubspace F (Fin n → F)) :
    IsKFlat F k (H.map e.toAffineMap) ↔ IsKFlat F k H := by
  have hrank : Module.finrank F (H.map e.toAffineMap).direction = Module.finrank F H.direction := by
    rw [AffineSubspace.map_direction]
    exact e.linear.finrank_map_eq H.direction
  simp only [isKFlat_iff, ne_eq, AffineSubspace.map_eq_bot_iff, hrank]

/-- Translation by a vector $v \in F^n$ preserves $k$-flats. -/
theorem isKFlat_translate {F : Type*} [Field F] {n k : ℕ}
    (v : Fin n → F) (H : AffineSubspace F (Fin n → F)) :
    IsKFlat F k (H.map (AffineEquiv.constVAdd F (Fin n → F) v).toAffineMap) ↔
      IsKFlat F k H :=
  isKFlat_map_affineEquiv (AffineEquiv.constVAdd F (Fin n → F) v) H

/-- Mapping an affine subspace by `e.symm` and then `e` recovers the original subspace. -/
private theorem map_symm_map_affineEquiv {F : Type*} [Field F] {n : ℕ}
    (e : (Fin n → F) ≃ᵃ[F] (Fin n → F)) (H : AffineSubspace F (Fin n → F)) :
    (H.map e.symm.toAffineMap).map e.toAffineMap = H := by
  ext x
  simp only [AffineSubspace.mem_map, AffineEquiv.coe_toAffineMap]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  · intro hx
    exact ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩

/-- Simultaneous application of an affine equivalence preserves intersection cardinality. -/
theorem card_flatInter_map_affineEquiv {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (e : (Fin n → F) ≃ᵃ[F] (Fin n → F)) (S : Finset (Fin n → F))
    (H : AffineSubspace F (Fin n → F)) :
    (flatInter (S.image e) (H.map e.toAffineMap)).card = (flatInter S H).card := by
  have heq : flatInter (S.image e) (H.map e.toAffineMap) = (flatInter S H).image e := by
    ext y
    simp only [mem_flatInter, Finset.mem_image, AffineSubspace.mem_map, AffineEquiv.coe_toAffineMap]
    constructor
    · rintro ⟨⟨x, hxS, rfl⟩, ⟨x', hx'H, hx'eq⟩⟩
      have hxx' : x' = x := e.injective hx'eq
      subst x'
      exact ⟨x, ⟨hxS, hx'H⟩, rfl⟩
    · rintro ⟨x, ⟨hxS, hxH⟩, rfl⟩
      exact ⟨⟨x, hxS, rfl⟩, ⟨x, hxH, rfl⟩⟩
  rw [heq, Finset.card_image_of_injective _ e.injective]

/-- Simultaneous translation by $v \in F^n$ preserves intersection cardinality. -/
theorem card_flatInter_translate {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (v : Fin n → F) (S : Finset (Fin n → F)) (H : AffineSubspace F (Fin n → F)) :
    (flatInter (S.image (v + ·))
        (H.map (AffineEquiv.constVAdd F (Fin n → F) v).toAffineMap)).card =
      (flatInter S H).card :=
  card_flatInter_map_affineEquiv (AffineEquiv.constVAdd F (Fin n → F) v) S H

/-- Any nonempty affine subspace of dimension at most $k \le n$ extends to a $k$-flat. -/
theorem exists_isKFlat_superset {F : Type*} [Field F] {n k : ℕ}
    {A : AffineSubspace F (Fin n → F)} (hA : A ≠ ⊥)
    (hdim : Module.finrank F A.direction ≤ k) (hk : k ≤ n) :
    ∃ H : AffineSubspace F (Fin n → F), IsKFlat F k H ∧ A ≤ H := by
  obtain ⟨x, hx⟩ := (AffineSubspace.nonempty_iff_ne_bot A).mpr hA
  have hd : k - Module.finrank F A.direction ≤
      Module.finrank F (Fin n → F) - Module.finrank F A.direction := by
    rw [Module.finrank_fin_fun F]
    omega
  obtain ⟨B, hBdim, hBinf⟩ :=
    Submodule.exists_finrank_eq_add_and_inf_eq A.direction ⊥ bot_le hd
  simp only [finrank_bot, zero_add] at hBdim
  have hWdim : Module.finrank F ↥(B ⊔ A.direction) = k := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq B A.direction
    rw [hBinf, finrank_bot, add_zero, hBdim] at hsup
    omega
  refine ⟨cosetFlat (B ⊔ A.direction) x, isKFlat_cosetFlat_iff.mpr hWdim, ?_⟩
  conv_lhs => rw [← cosetFlat_direction_eq hx]
  rw [cosetFlat_def, cosetFlat_def, AffineSubspace.mk'_le_mk'_iff]
  exact le_sup_right

/-- For every $k \le n$ and point $x \in F^n$, there exists a $k$-flat containing $x$. -/
theorem exists_isKFlat_mem {F : Type*} [Field F] {n k : ℕ} (hk : k ≤ n)
    (x : Fin n → F) :
    ∃ H : AffineSubspace F (Fin n → F), IsKFlat F k H ∧ x ∈ H := by
  have hdim : Module.finrank F (cosetFlat (⊥ : Submodule F (Fin n → F)) x).direction ≤ k := by
    rw [cosetFlat_direction, finrank_bot]
    exact Nat.zero_le k
  obtain ⟨H, hH, hle⟩ :=
    exists_isKFlat_superset (cosetFlat_ne_bot (⊥ : Submodule F _) x) hdim hk
  exact ⟨H, hH, hle (self_mem_cosetFlat ⊥ x)⟩

/-- For every $k \le n$, there exists at least one $k$-flat in $\mathrm{AG}(n, F)$. -/
theorem exists_isKFlat_of_le {F : Type*} [Field F] {n k : ℕ} (hk : k ≤ n) :
    ∃ H : AffineSubspace F (Fin n → F), IsKFlat F k H :=
  let ⟨H, hH, _⟩ := exists_isKFlat_mem (F := F) hk 0
  ⟨H, hH⟩

/-! ### Forcing Relation, Spectrum, Density, Conjecture, and Subspace-Evasive Sets -/

/-- The forcing relation $[n, m]_q \to [k, t]$: every $m$-element subset $S \subseteq F^n$
intersects at least one $k$-flat in exactly $t$ points. -/
def IsForcing (F : Type*) [Field F] (n m k t : ℕ) : Prop :=
  ∀ S : Finset (Fin n → F), S.card = m →
    ∃ H : AffineSubspace F (Fin n → F), IsKFlat F k H ∧ (flatInter S H).card = t

/-- Definitional unfolding of `IsForcing`. -/
theorem isForcing_def (F : Type*) [Field F] (n m k t : ℕ) :
    IsForcing F n m k t =
      (∀ S : Finset (Fin n → F), S.card = m →
        ∃ H : AffineSubspace F (Fin n → F), IsKFlat F k H ∧ (flatInter S H).card = t) := by rfl

/-- Logical characterization of `IsForcing`. -/
theorem isForcing_iff {F : Type*} [Field F] {n m k t : ℕ} :
    IsForcing F n m k t ↔
      ∀ S : Finset (Fin n → F), S.card = m →
        ∃ H : AffineSubspace F (Fin n → F), IsKFlat F k H ∧ (flatInter S H).card = t := by rfl

/-- Negation of `IsForcing`: there exists an $m$-element subset avoiding $t$-point intersections
with all $k$-flats. -/
theorem not_isForcing_iff {F : Type*} [Field F] {n m k t : ℕ} :
    ¬ IsForcing F n m k t ↔
      ∃ S : Finset (Fin n → F), S.card = m ∧
        ∀ H : AffineSubspace F (Fin n → F), IsKFlat F k H → (flatInter S H).card ≠ t := by
  rw [isForcing_iff]; push Not; rfl

/-- The $(n; k, t)$-spectrum $\mathrm{Sp}(n; k, t)$ of forcing sizes $0 \le m \le |F|^n$. -/
noncomputable def forcingSpectrum (F : Type*) [Field F] [Fintype F] (n k t : ℕ) : Finset ℕ := by
  classical exact (Finset.Icc 0 (Fintype.card F ^ n)).filter (fun m ↦ IsForcing F n m k t)

/-- Explicit filter characterization of `forcingSpectrum`. -/
theorem forcingSpectrum_def (F : Type*) [Field F] [Fintype F] (n k t : ℕ)
    [DecidablePred fun m ↦ IsForcing F n m k t] :
    forcingSpectrum F n k t =
      (Finset.Icc 0 (Fintype.card F ^ n)).filter (fun m ↦ IsForcing F n m k t) := by
  unfold forcingSpectrum; ext m; simp

/-- Membership in `forcingSpectrum F n k t` holds iff $m \le |F|^n$ and $[n, m]_q \to [k, t]$. -/
@[simp]
theorem mem_forcingSpectrum_iff {F : Type*} [Field F] [Fintype F] {n k t m : ℕ} :
    m ∈ forcingSpectrum F n k t ↔ m ≤ Fintype.card F ^ n ∧ IsForcing F n m k t := by
  classical rw [forcingSpectrum_def, Finset.mem_filter, Finset.mem_Icc]; simp

/-- Density $\rho(n; k, t) = |\mathrm{Sp}(n; k, t)| / |F|^n$ of the forcing spectrum. -/
noncomputable def spectrumDensity (F : Type*) [Field F] [Fintype F] (n k t : ℕ) : ℝ :=
  ((forcingSpectrum F n k t).card : ℝ) / ((Fintype.card F : ℝ) ^ n)

/-- Definitional unfolding of `spectrumDensity`. -/
theorem spectrumDensity_def (F : Type*) [Field F] [Fintype F] (n k t : ℕ) :
    spectrumDensity F n k t =
      ((forcingSpectrum F n k t).card : ℝ) / ((Fintype.card F : ℝ) ^ n) := by rfl

/-- The spectrum density is nonnegative. -/
theorem spectrumDensity_nonneg (F : Type*) [Field F] [Fintype F] (n k t : ℕ) :
    0 ≤ spectrumDensity F n k t := by
  rw [spectrumDensity_def]; positivity

/-- Conjecture that the forcing spectrum density in $\mathrm{AG}(n, 2)$ tends to $1$ as
$n \to \infty$. -/
def forcingSpectrumDensityConjecture (k t : ℕ) : Prop :=
  Filter.Tendsto (fun n ↦ spectrumDensity (ZMod 2) n k t) Filter.atTop (nhds 1)

/-- Definitional unfolding of `forcingSpectrumDensityConjecture`. -/
theorem forcingSpectrumDensityConjecture_def (k t : ℕ) :
    forcingSpectrumDensityConjecture k t =
      Filter.Tendsto (fun n ↦ spectrumDensity (ZMod 2) n k t) Filter.atTop (nhds 1) := by rfl

/-- Logical characterization of `forcingSpectrumDensityConjecture`. -/
theorem forcingSpectrumDensityConjecture_iff {k t : ℕ} :
    forcingSpectrumDensityConjecture k t ↔
      Filter.Tendsto (fun n ↦ spectrumDensity (ZMod 2) n k t) Filter.atTop (nhds 1) := by rfl

/-- A subset $S \subseteq F^n$ is $(k, c)$-subspace evasive if every $k$-flat contains at most $c$
points of $S$. -/
def IsSubspaceEvasive (F : Type*) [Field F] {n : ℕ} (k : ℕ) (c : ℝ)
    (S : Finset (Fin n → F)) : Prop :=
  ∀ H : AffineSubspace F (Fin n → F), IsKFlat F k H → ((flatInter S H).card : ℝ) ≤ c

/-- Definitional unfolding of `IsSubspaceEvasive`. -/
theorem isSubspaceEvasive_def (F : Type*) [Field F] {n : ℕ} (k : ℕ) (c : ℝ)
    (S : Finset (Fin n → F)) :
    IsSubspaceEvasive F k c S =
      (∀ H : AffineSubspace F (Fin n → F), IsKFlat F k H → ((flatInter S H).card : ℝ) ≤ c) := by
  rfl

/-- Logical characterization of `IsSubspaceEvasive`. -/
theorem isSubspaceEvasive_iff {F : Type*} [Field F] {n k : ℕ} {c : ℝ}
    {S : Finset (Fin n → F)} :
    IsSubspaceEvasive F k c S ↔
      ∀ H : AffineSubspace F (Fin n → F), IsKFlat F k H → ((flatInter S H).card : ℝ) ≤ c := by
  rfl

/-- Subsets of a $(k, c)$-subspace evasive set remain $(k, c)$-subspace evasive. -/
theorem IsSubspaceEvasive.mono {F : Type*} [Field F] {n k : ℕ} {c : ℝ}
    {S₁ S₂ : Finset (Fin n → F)} (hsub : S₁ ⊆ S₂) (hS : IsSubspaceEvasive F k c S₂) :
    IsSubspaceEvasive F k c S₁ := fun H hH ↦
  (Nat.cast_le.mpr (Finset.card_le_card (flatInter_mono hsub H))).trans (hS H hH)

/-- Monotonicity of $(k, c)$-subspace evasiveness in the intersection threshold $c$. -/
theorem IsSubspaceEvasive.le_of_le {F : Type*} [Field F] {n k : ℕ} {c₁ c₂ : ℝ}
    {S : Finset (Fin n → F)} (hc : c₁ ≤ c₂) (hS : IsSubspaceEvasive F k c₁ S) :
    IsSubspaceEvasive F k c₂ S := fun H hH ↦ (hS H hH).trans hc

/-- Translation preserves $(k, c)$-subspace evasiveness. -/
theorem IsSubspaceEvasive.translate {F : Type*} [Field F] [DecidableEq F] {n k : ℕ} {c : ℝ}
    {S : Finset (Fin n → F)} (hS : IsSubspaceEvasive F k c S) (v : Fin n → F) :
    IsSubspaceEvasive F k c (S.image (v + ·)) := by
  intro H hH
  let e := AffineEquiv.constVAdd F (Fin n → F) v
  let H' := H.map e.symm.toAffineMap
  have hH' : IsKFlat F k H' := (isKFlat_map_affineEquiv e.symm H).mpr hH
  have hcard : (flatInter (S.image (v + ·)) H).card = (flatInter S H').card := by
    rw [← map_symm_map_affineEquiv e H]; exact card_flatInter_translate v S H'
  rw [hcard]; exact hS H' hH'

/-- Any $(k, c)$-subspace evasive set with $c < t$ witnesses $[n, |S|]_q \not\to [k, t]$. -/
theorem not_isForcing_of_isSubspaceEvasive {F : Type*} [Field F] {n k t : ℕ}
    {c : ℝ} {S : Finset (Fin n → F)} (hc : c < (t : ℝ)) (hS : IsSubspaceEvasive F k c S) :
    ¬ IsForcing F n S.card k t := by
  rw [not_isForcing_iff]
  refine ⟨S, rfl, fun H hH hcard ↦ ?_⟩
  have hle := hS H hH; rw [hcard] at hle; linarith

/-! ### $k$-Dimensional Flat Profile and Sum/Difference Containment -/

/-- The $k$-dimensional profile $\mathrm{pf}_k(S)$ of $S \subseteq \mathbb{F}_2^n$: the finite set
of all intersection sizes $|S \cap H|$ as $H$ ranges over all $k$-flats in $\mathrm{AG}(n, 2)$. -/
noncomputable def flatProfile (k : ℕ) {n : ℕ} (S : Finset (Fin n → ZMod 2)) : Finset ℕ := by
  classical
  exact (Finset.univ.filter (fun H : AffineSubspace (ZMod 2) (Fin n → ZMod 2) ↦
    IsKFlat (ZMod 2) k H)).image (fun H ↦ (flatInter S H).card)

/-- Explicit filter-image characterization of `flatProfile`. -/
theorem flatProfile_def (k : ℕ) {n : ℕ} (S : Finset (Fin n → ZMod 2))
    [DecidablePred fun H : AffineSubspace (ZMod 2) (Fin n → ZMod 2) ↦ IsKFlat (ZMod 2) k H] :
    flatProfile k S =
      (Finset.univ.filter (fun H : AffineSubspace (ZMod 2) (Fin n → ZMod 2) ↦
        IsKFlat (ZMod 2) k H)).image (fun H ↦ (flatInter S H).card) := by
  unfold flatProfile
  congr 1
  ext H
  simp

/-- Membership in `flatProfile k S` holds iff some $k$-flat meets $S$ in $t$ points. -/
@[simp]
theorem mem_flatProfile_iff {k n : ℕ} {S : Finset (Fin n → ZMod 2)} {t : ℕ} :
    t ∈ flatProfile k S ↔
      ∃ H : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
        IsKFlat (ZMod 2) k H ∧ (flatInter S H).card = t := by
  classical
  rw [flatProfile_def, Finset.mem_image]
  simp

/-- If $t \notin \mathrm{pf}_k(S)$, then $|S|$ does not force $[k, t]$ in $\mathrm{AG}(n, 2)$. -/
theorem not_isForcing_of_notMem_flatProfile {k n t : ℕ} {S : Finset (Fin n → ZMod 2)}
    (ht : t ∉ flatProfile k S) :
    ¬ IsForcing (ZMod 2) n S.card k t := by
  rw [not_isForcing_iff]
  refine ⟨S, rfl, fun H hH hcard ↦ ht ?_⟩
  exact mem_flatProfile_iff.mpr ⟨H, hH, hcard⟩

/-- Translation invariance of the $k$-dimensional profile. -/
theorem flatProfile_translate {k n : ℕ} (S : Finset (Fin n → ZMod 2))
    (v : Fin n → ZMod 2) :
    flatProfile k (S.image (v + ·)) = flatProfile k S := by
  ext t
  simp only [mem_flatProfile_iff]
  let e := AffineEquiv.constVAdd (ZMod 2) (Fin n → ZMod 2) v
  constructor
  · rintro ⟨H, hH, rfl⟩
    let H' := H.map e.symm.toAffineMap
    refine ⟨H', (isKFlat_map_affineEquiv e.symm H).mpr hH, ?_⟩
    rw [← card_flatInter_translate v S H', map_symm_map_affineEquiv e H]
  · rintro ⟨H, hH, rfl⟩
    exact ⟨H.map e.toAffineMap, (isKFlat_translate v H).mpr hH, card_flatInter_translate v S H⟩

/-- Every element of $\mathrm{pf}_k(S)$ is at most $2^k$. -/
theorem flatProfile_le_pow {k n z : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hz : z ∈ flatProfile k S) : z ≤ 2 ^ k := by
  obtain ⟨H, hH, rfl⟩ := mem_flatProfile_iff.mp hz
  simpa [ZMod.card] using card_flatInter_le_pow S hH

/-- Profile of a disjoint union is contained in the sumset of the profiles:
$\mathrm{pf}_k(L_1 \cup L_2) \subseteq \mathrm{pf}_k(L_1) + \mathrm{pf}_k(L_2)$. -/
theorem flatProfile_union_subset_add {k n : ℕ} {L₁ L₂ : Finset (Fin n → ZMod 2)}
    (hdisj : Disjoint L₁ L₂) {t : ℕ} (ht : t ∈ flatProfile k (L₁ ∪ L₂)) :
    ∃ a ∈ flatProfile k L₁, ∃ b ∈ flatProfile k L₂, t = a + b := by
  obtain ⟨H, hH, rfl⟩ := mem_flatProfile_iff.mp ht
  exact ⟨(flatInter L₁ H).card, mem_flatProfile_iff.mpr ⟨H, hH, rfl⟩,
    (flatInter L₂ H).card, mem_flatProfile_iff.mpr ⟨H, hH, rfl⟩,
    card_flatInter_union_of_disjoint hdisj H⟩

/-- Profile of a set difference $L_2 \setminus L_1$ ($L_1 \subseteq L_2$) is contained in the
difference of profiles $\mathrm{pf}_k(L_2) - \mathrm{pf}_k(L_1)$. -/
theorem flatProfile_sdiff_subset_sub {k n : ℕ} {L₁ L₂ : Finset (Fin n → ZMod 2)}
    (hsub : L₁ ⊆ L₂) {t : ℕ} (ht : t ∈ flatProfile k (L₂ \ L₁)) :
    ∃ a ∈ flatProfile k L₂, ∃ b ∈ flatProfile k L₁, b ≤ a ∧ t = a - b := by
  obtain ⟨H, hH, rfl⟩ := mem_flatProfile_iff.mp ht
  refine ⟨(flatInter L₂ H).card, mem_flatProfile_iff.mpr ⟨H, hH, rfl⟩,
    (flatInter L₁ H).card, mem_flatProfile_iff.mpr ⟨H, hH, rfl⟩,
    Finset.card_le_card (flatInter_mono hsub H),
    card_flatInter_sdiff_of_subset hsub H⟩

/-! ### Flat Counts, Parallel Flat Counts, Difference Pairs, and Least Absolute Residues -/

/-- Bijection from the quotient $F^n / W$ onto the nonempty affine subspaces with direction $W$. -/
private def quotToCoset {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) (q : (Fin n → F) ⧸ W) : AffineSubspace F (Fin n → F) :=
  Quotient.liftOn' q (cosetFlat W) fun _ _ hxy ↦
    cosetFlat_eq_iff.mpr ((Submodule.quotientRel_def W).mp hxy)

private theorem quotToCoset_mk {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) (x : Fin n → F) :
    quotToCoset W (Submodule.Quotient.mk x) = cosetFlat W x :=
  rfl

private theorem card_cosets_with_direction {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (W : Submodule F (Fin n → F))
    [DecidablePred fun H : AffineSubspace F (Fin n → F) ↦ H ≠ ⊥ ∧ H.direction = W] :
    (Finset.univ.filter (fun H : AffineSubspace F (Fin n → F) ↦
        H ≠ ⊥ ∧ H.direction = W)).card =
      Fintype.card F ^ (n - Module.finrank F W) := by
  have hbij : (Finset.univ : Finset ((Fin n → F) ⧸ W)).card =
      (Finset.univ.filter (fun H : AffineSubspace F (Fin n → F) ↦
        H ≠ ⊥ ∧ H.direction = W)).card := by
    refine Finset.card_bij (fun q _ ↦ quotToCoset W q) (fun q _ ↦ ?_) (fun q₁ _ q₂ _ h ↦ ?_)
        (fun H hH ↦ ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Quotient.inductionOn' q fun x ↦ ?_⟩
      exact ⟨cosetFlat_ne_bot W x, cosetFlat_direction W x⟩
    · refine Quotient.inductionOn₂' q₁ q₂ (fun x y hxy ↦ ?_) h
      change Submodule.Quotient.mk x = Submodule.Quotient.mk y
      exact (Submodule.Quotient.eq W).mpr (cosetFlat_eq_iff.mp hxy)
    · rw [Finset.mem_filter] at hH
      obtain ⟨x, hx⟩ := (AffineSubspace.nonempty_iff_ne_bot H).mpr hH.2.1
      refine ⟨Submodule.Quotient.mk x, Finset.mem_univ _, ?_⟩
      rw [quotToCoset_mk, ← hH.2.2, cosetFlat_direction_eq hx]
  have hdim : Module.finrank F ((Fin n → F) ⧸ W) = n - Module.finrank F W := by
    have hq := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun F] at hq
    omega
  rw [← hbij, Finset.card_univ, Module.card_eq_pow_finrank (K := F), hdim]

/-- Number $F_{d, t}(S)$ of $[d, t]$-flats induced by $S \subseteq \mathbb{F}_2^n$. -/
noncomputable def flatCount (d t : ℕ) {n : ℕ} (S : Finset (Fin n → ZMod 2)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun H : AffineSubspace (ZMod 2) (Fin n → ZMod 2) ↦
    IsKFlat (ZMod 2) d H ∧ (flatInter S H).card = t)).card

/-- Explicit filter-cardinality characterization of `flatCount`. -/
theorem flatCount_def (d t : ℕ) {n : ℕ} (S : Finset (Fin n → ZMod 2))
    [DecidablePred fun H : AffineSubspace (ZMod 2) (Fin n → ZMod 2) ↦
      IsKFlat (ZMod 2) d H ∧ (flatInter S H).card = t] :
    flatCount d t S =
      (Finset.univ.filter (fun H : AffineSubspace (ZMod 2) (Fin n → ZMod 2) ↦
        IsKFlat (ZMod 2) d H ∧ (flatInter S H).card = t)).card := by
  unfold flatCount
  congr 1
  ext H
  simp

/-- Number $F_{d, t}(S; W)$ of cosets of $W \le \mathbb{F}_2^n$ intersecting $S$ in $t$ points. -/
noncomputable def parallelFlatCount {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (t : ℕ) (S : Finset (Fin n → ZMod 2)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun H : AffineSubspace (ZMod 2) (Fin n → ZMod 2) ↦
    H ≠ ⊥ ∧ H.direction = W ∧ (flatInter S H).card = t)).card

/-- Explicit filter-cardinality characterization of `parallelFlatCount`. -/
theorem parallelFlatCount_def {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (t : ℕ) (S : Finset (Fin n → ZMod 2))
    [DecidablePred fun H : AffineSubspace (ZMod 2) (Fin n → ZMod 2) ↦
      H ≠ ⊥ ∧ H.direction = W ∧ (flatInter S H).card = t] :
    parallelFlatCount W t S =
      (Finset.univ.filter (fun H : AffineSubspace (ZMod 2) (Fin n → ZMod 2) ↦
        H ≠ ⊥ ∧ H.direction = W ∧ (flatInter S H).card = t)).card := by
  unfold parallelFlatCount
  congr 1
  ext H
  simp

/-- Summing `parallelFlatCount W t S` over all $d$-dimensional subspaces $W$ yields
`flatCount d t S`. -/
theorem sum_parallelFlatCount_eq_flatCount (d t : ℕ) {n : ℕ} (S : Finset (Fin n → ZMod 2))
    [DecidablePred fun W : Submodule (ZMod 2) (Fin n → ZMod 2) ↦
      Module.finrank (ZMod 2) W = d] :
    ∑ W ∈ Finset.univ.filter (fun W : Submodule (ZMod 2) (Fin n → ZMod 2) ↦
        Module.finrank (ZMod 2) W = d),
      parallelFlatCount W t S = flatCount d t S := by
  let S0 := Finset.univ.filter (fun W : Submodule (ZMod 2) (Fin n → ZMod 2) ↦
    Module.finrank (ZMod 2) W = d)
  change ∑ W ∈ S0, parallelFlatCount W t S = flatCount d t S
  classical
  have hS0 : S0 = Finset.univ.filter (fun W : Submodule (ZMod 2) (Fin n → ZMod 2) ↦
      Module.finrank (ZMod 2) W = d) := by
    ext W
    simp [S0]
  rw [hS0, flatCount_def]
  simp_rw [parallelFlatCount_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext H
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, isKFlat_iff]
    exact ⟨fun ⟨W, hW, hne, hdir, ht⟩ ↦ ⟨⟨hne, hdir.symm ▸ hW⟩, ht⟩,
      fun ⟨⟨hne, hdim⟩, ht⟩ ↦ ⟨H.direction, hdim, hne, rfl, ht⟩⟩
  · intro W₁ _ W₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro H h₁ h₂
    rw [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.2.1.symm.trans h₂.2.2.1)

/-- Summing `parallelFlatCount W t S` over all $0 \le t \le 2^{\dim W}$ gives the total number
$2^{n - \dim W}$ of cosets of $W$. -/
theorem sum_parallelFlatCount_total {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (S : Finset (Fin n → ZMod 2)) :
    ∑ t ∈ Finset.range (2 ^ Module.finrank (ZMod 2) W + 1), parallelFlatCount W t S =
      2 ^ (n - Module.finrank (ZMod 2) W) := by
  classical
  simp_rw [parallelFlatCount_def]
  rw [← Finset.card_biUnion]
  · have heq : (Finset.range (2 ^ Module.finrank (ZMod 2) W + 1)).biUnion
        (fun t ↦ Finset.univ.filter (fun H : AffineSubspace (ZMod 2) (Fin n → ZMod 2) ↦
          H ≠ ⊥ ∧ H.direction = W ∧ (flatInter S H).card = t)) =
        Finset.univ.filter (fun H : AffineSubspace (ZMod 2) (Fin n → ZMod 2) ↦
          H ≠ ⊥ ∧ H.direction = W) := by
      ext H
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun ⟨_, _, hne, hdir, _⟩ ↦ ⟨hne, hdir⟩, fun ⟨hne, hdir⟩ ↦ ?_⟩
      have hH : IsKFlat (ZMod 2) (Module.finrank (ZMod 2) W) H := ⟨hne, by rw [hdir]⟩
      have hle : (flatInter S H).card ≤ 2 ^ Module.finrank (ZMod 2) W := by
        simpa [ZMod.card] using card_flatInter_le_pow S hH
      exact ⟨(flatInter S H).card, Nat.lt_succ_of_le hle, hne, hdir, rfl⟩
    rw [heq, card_cosets_with_direction W, ZMod.card]
  · intro t₁ _ t₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro H h₁ h₂
    rw [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.2.2.symm.trans h₂.2.2.2)

/-- Weighted sum $\sum_t t \cdot F_{d, t}(S; W) = |S|$ partitioning $S$ across cosets of $W$. -/
theorem sum_mul_parallelFlatCount_eq_card {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (S : Finset (Fin n → ZMod 2)) :
    ∑ t ∈ Finset.range (2 ^ Module.finrank (ZMod 2) W + 1), t * parallelFlatCount W t S =
      S.card := by
  classical
  let C := Finset.univ.filter (fun H : AffineSubspace (ZMod 2) (Fin n → ZMod 2) ↦
    H ≠ ⊥ ∧ H.direction = W)
  have hpart : S = C.biUnion (fun H ↦ flatInter S H) := by
    ext x
    simp only [C, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_flatInter]
    exact ⟨fun hx ↦ ⟨cosetFlat W x, ⟨cosetFlat_ne_bot W x, cosetFlat_direction W x⟩,
        hx, self_mem_cosetFlat W x⟩,
      fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hdisj : (C : Set (AffineSubspace (ZMod 2) (Fin n → ZMod 2))).PairwiseDisjoint
      (fun H ↦ flatInter S H) := by
    intro H₁ h₁ H₂ h₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have heq1 := cosetFlat_direction_eq (mem_flatInter.mp hx₁).2
    have heq2 := cosetFlat_direction_eq (mem_flatInter.mp hx₂).2
    rw [h₁.2.2] at heq1
    rw [h₂.2.2] at heq2
    exact hne (heq1.symm.trans heq2)
  have hsumC : S.card = ∑ H ∈ C, (flatInter S H).card := by
    conv_lhs => rw [hpart]
    exact Finset.card_biUnion hdisj
  have hmaps : ∀ H ∈ C,
      (flatInter S H).card ∈ Finset.range (2 ^ Module.finrank (ZMod 2) W + 1) := by
    intro H hH
    rw [Finset.mem_filter] at hH
    rw [Finset.mem_range]
    have hK : IsKFlat (ZMod 2) (Module.finrank (ZMod 2) W) H := ⟨hH.2.1, by rw [hH.2.2]⟩
    have hle : (flatInter S H).card ≤ 2 ^ Module.finrank (ZMod 2) W := by
      simpa [ZMod.card] using card_flatInter_le_pow S hK
    omega
  rw [hsumC, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hconst : ∑ H ∈ C.filter (fun H ↦ (flatInter S H).card = t), (flatInter S H).card =
      ∑ _H ∈ C.filter (fun H ↦ (flatInter S H).card = t), t :=
    Finset.sum_congr rfl fun H hH ↦ (Finset.mem_filter.mp hH).2
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, parallelFlatCount_def]
  congr 2
  ext H
  simp [C, and_assoc]

/-- At least $2^{n - \dim W} - |S|$ cosets of $W$ are disjoint from $S$. -/
theorem parallelFlatCount_zero_ge {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (S : Finset (Fin n → ZMod 2)) :
    2 ^ (n - Module.finrank (ZMod 2) W) - S.card ≤ parallelFlatCount W 0 S := by
  have htot := sum_parallelFlatCount_total W S
  have hw := sum_mul_parallelFlatCount_eq_card W S
  rw [Finset.sum_range_succ'] at htot hw
  simp only [zero_mul, add_zero] at hw
  have hle : ∑ x ∈ Finset.range (2 ^ Module.finrank (ZMod 2) W),
      parallelFlatCount W (x + 1) S ≤
    ∑ x ∈ Finset.range (2 ^ Module.finrank (ZMod 2) W),
      (x + 1) * parallelFlatCount W (x + 1) S :=
    Finset.sum_le_sum fun x _ ↦ Nat.le_mul_of_pos_left _ (Nat.succ_pos x)
  omega

private theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 :=
  match c with
  | 0 => .inl rfl
  | 1 => .inr rfl

private theorem add_self_zmod2 {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  funext i
  change x i + x i = 0
  rcases zmod2_cases (x i) with h | h <;> rw [h] <;> decide

private theorem sub_eq_add_zmod2 {n : ℕ} (x y : Fin n → ZMod 2) : x - y = x + y := by
  calc x - y = x - y + (y + y) := by rw [add_self_zmod2, add_zero]
    _ = x + y := by abel

private theorem mem_span_singleton_zmod2 {n : ℕ} {v y : Fin n → ZMod 2} :
    y ∈ Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2)) ↔ y = 0 ∨ y = v := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rcases zmod2_cases c with rfl | rfl
    · exact .inl (zero_smul _ _)
    · exact .inr (one_smul _ _)
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

/-- Number $p_v$ of unordered pairs in $S \subseteq \mathbb{F}_2^n$ with difference $v$. -/
noncomputable def diffPairCount {n : ℕ} (S : Finset (Fin n → ZMod 2))
    (v : Fin n → ZMod 2) : ℕ := by
  classical exact (S.filter (fun x ↦ x + v ∈ S)).card / 2

/-- Explicit formula for `diffPairCount`. -/
theorem diffPairCount_def {n : ℕ} (S : Finset (Fin n → ZMod 2)) (v : Fin n → ZMod 2) :
    diffPairCount S v = (S.filter (fun x ↦ x + v ∈ S)).card / 2 := by
  unfold diffPairCount
  rfl

private theorem card_filter_add_mem_eq_two_mul_parallelFlatCount {n : ℕ}
    (S : Finset (Fin n → ZMod 2)) {v : Fin n → ZMod 2} (hv : v ≠ 0) :
    (S.filter (fun x ↦ x + v ∈ S)).card =
      2 * parallelFlatCount (Submodule.span (ZMod 2) {v}) 2 S := by
  classical
  let W := Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2))
  let F₂ := Finset.univ.filter (fun H : AffineSubspace (ZMod 2) (Fin n → ZMod 2) ↦
    H ≠ ⊥ ∧ H.direction = W ∧ (flatInter S H).card = 2)
  have hcoset : ∀ x y : Fin n → ZMod 2, y ∈ cosetFlat W x ↔ y = x ∨ y = x + v := by
    intro x y
    rw [mem_cosetFlat_iff, mem_span_singleton_zmod2, sub_eq_add_zmod2]
    constructor
    · rintro (h | h)
      · left; calc y = y + (x + x) := by rw [add_self_zmod2, add_zero]
          _ = (y + x) + x := by abel
          _ = x := by rw [h, zero_add]
      · right; calc y = y + (x + x) := by rw [add_self_zmod2, add_zero]
          _ = (y + x) + x := by abel
          _ = x + v := by rw [h, add_comm]
    · rintro (rfl | rfl)
      · left; exact add_self_zmod2 y
      · right; calc (x + v) + x = (x + x) + v := by abel
          _ = v := by rw [add_self_zmod2, zero_add]
  have hpart : S.filter (fun x ↦ x + v ∈ S) = F₂.biUnion (fun H ↦ flatInter S H) := by
    ext z
    simp only [F₂, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_flatInter]
    constructor
    · rintro ⟨hzS, hzvS⟩
      have hne : z ≠ z + v := fun h ↦ hv (by simpa using congrArg (· - z) h.symm)
      have hinter : flatInter S (cosetFlat W z) = {z, z + v} := by
        ext y
        simp only [mem_flatInter, hcoset, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨by rcases hy with rfl | rfl <;> assumption, hy⟩⟩
      refine ⟨cosetFlat W z, ⟨cosetFlat_ne_bot W z, cosetFlat_direction W z, ?_⟩,
        hzS, self_mem_cosetFlat W z⟩
      rw [hinter, Finset.card_pair hne]
    · rintro ⟨H, ⟨_, hdir, hcard⟩, hzS, hzH⟩
      have hHz : H = cosetFlat W z := by
        rw [← hdir, cosetFlat_direction_eq hzH]
      subst H
      refine ⟨hzS, ?_⟩
      by_contra hnot
      have hsub : flatInter S (cosetFlat W z) ⊆ {z} := by
        intro y hy
        rw [mem_flatInter, hcoset] at hy
        rw [Finset.mem_singleton]
        rcases hy.2 with rfl | rfl
        · rfl
        · exact absurd hy.1 hnot
      have hle := Finset.card_le_card hsub
      rw [hcard, Finset.card_singleton] at hle
      omega
  have hdisj : (F₂ : Set (AffineSubspace (ZMod 2) (Fin n → ZMod 2))).PairwiseDisjoint
      (fun H ↦ flatInter S H) := by
    intro H₁ h₁ H₂ h₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have e₁ := cosetFlat_direction_eq (mem_flatInter.mp hx₁).2
    have e₂ := cosetFlat_direction_eq (mem_flatInter.mp hx₂).2
    rw [h₁.2.2.1] at e₁
    rw [h₂.2.2.1] at e₂
    exact hne (e₁.symm.trans e₂)
  rw [hpart, Finset.card_biUnion hdisj]
  have hsum : ∑ H ∈ F₂, (flatInter S H).card = ∑ _H ∈ F₂, 2 :=
    Finset.sum_congr rfl fun H hH ↦ (Finset.mem_filter.mp hH).2.2.2
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm, parallelFlatCount_def]

/-- For $v \ne 0$, the number of $1$-flats in direction $v$ full in $S$ equals $p_v$. -/
theorem parallelFlatCount_span_two_eq {n : ℕ} (S : Finset (Fin n → ZMod 2))
    {v : Fin n → ZMod 2} (hv : v ≠ 0) :
    parallelFlatCount (Submodule.span (ZMod 2) {v}) 2 S = diffPairCount S v := by
  rw [diffPairCount_def, card_filter_add_mem_eq_two_mul_parallelFlatCount S hv]
  omega

/-- For $v \ne 0$, twice `diffPairCount S v` counts ordered $x \in S$ with $x + v \in S$. -/
theorem two_mul_diffPairCount_eq {n : ℕ} (S : Finset (Fin n → ZMod 2))
    {v : Fin n → ZMod 2} (hv : v ≠ 0) :
    2 * diffPairCount S v = (S.filter (fun x ↦ x + v ∈ S)).card := by
  rw [← parallelFlatCount_span_two_eq S hv,
    card_filter_add_mem_eq_two_mul_parallelFlatCount S hv]

/-- Twice `diffPairCount S v` never exceeds $|S|$. -/
theorem two_mul_diffPairCount_le_card {n : ℕ} (S : Finset (Fin n → ZMod 2))
    (v : Fin n → ZMod 2) :
    2 * diffPairCount S v ≤ S.card := by
  rw [diffPairCount_def]
  have hle : (S.filter (fun x ↦ x + v ∈ S)).card ≤ S.card := Finset.card_filter_le S _
  omega

/-- For $v \ne 0$, the number of $1$-flats in direction $v$ containing $1$ point of $S$ is
$|S| - 2 p_v$. -/
theorem parallelFlatCount_span_one_eq {n : ℕ} (S : Finset (Fin n → ZMod 2))
    {v : Fin n → ZMod 2} (hv : v ≠ 0) :
    parallelFlatCount (Submodule.span (ZMod 2) {v}) 1 S =
      S.card - 2 * diffPairCount S v := by
  have hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2))) = 1 :=
    finrank_span_singleton hv
  have hw := sum_mul_parallelFlatCount_eq_card (Submodule.span (ZMod 2) {v}) S
  rw [hdim] at hw
  simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_mul,
    one_mul, zero_add] at hw
  rw [parallelFlatCount_span_two_eq S hv] at hw
  omega

/-- Summing $p_v$ over all nonzero $v \in \mathbb{F}_2^n \setminus \{0\}$ gives $\binom{|S|}{2}$. -/
theorem sum_diffPairCount_eq_choose {n : ℕ} (S : Finset (Fin n → ZMod 2)) :
    ∑ v ∈ Finset.univ.erase 0, diffPairCount S v = S.card.choose 2 := by
  suffices h2 : 2 * ∑ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2), diffPairCount S v =
      2 * S.card.choose 2 by omega
  rw [Finset.mul_sum]
  have hcongr : ∑ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2), 2 * diffPairCount S v =
      ∑ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2), (S.filter (fun x ↦ x + v ∈ S)).card :=
    Finset.sum_congr rfl fun v hv ↦ two_mul_diffPairCount_eq S (Finset.ne_of_mem_erase hv)
  rw [hcongr]
  have hlhs : ∑ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2), (S.filter (fun x ↦ x + v ∈ S)).card =
      ∑ x ∈ S, ((Finset.univ.erase (0 : Fin n → ZMod 2)).filter (fun v ↦ x + v ∈ S)).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hlhs]
  have hinner : ∀ x ∈ S,
      ((Finset.univ.erase (0 : Fin n → ZMod 2)).filter (fun v ↦ x + v ∈ S)).card =
        S.card - 1 := by
    intro x hx
    have hbij : ((Finset.univ.erase (0 : Fin n → ZMod 2)).filter (fun v ↦ x + v ∈ S)).card =
        (S.erase x).card := by
      refine Finset.card_bij (fun v _ ↦ x + v) (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ ?_)
          (fun y hy ↦ ?_)
      · rw [Finset.mem_filter, Finset.mem_erase] at hv
        refine Finset.mem_erase.mpr ⟨fun heq ↦ hv.1.1 ?_, hv.2⟩
        have h0 : x + (x + v) = x + x := congrArg (x + ·) heq
        rw [← add_assoc, add_self_zmod2, zero_add] at h0
        exact h0
      · exact add_left_cancel h
      · rw [Finset.mem_erase] at hy
        refine ⟨x + y, ?_, by rw [← add_assoc, add_self_zmod2, zero_add]⟩
        rw [Finset.mem_filter, Finset.mem_erase]
        refine ⟨⟨fun h0 ↦ hy.1 ?_, Finset.mem_univ _⟩, ?_⟩
        · calc y = (x + x) + y := by rw [add_self_zmod2, zero_add]
            _ = x + (x + y) := by abel
            _ = x := by rw [h0, add_zero]
        · rw [← add_assoc, add_self_zmod2, zero_add]
          exact hy.2
    rw [hbij, Finset.card_erase_of_mem hx]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Nat.choose_two_right]
  rcases Nat.even_or_odd' S.card with ⟨m, hm | hm⟩ <;> rw [hm]
  · have : 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) := by ring
    omega
  · have : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by simp; ring
    omega

/-- Least absolute residue $r_d(a) = \min_{k \in \mathbb{Z}} |a - k d|$ of $a$ modulo $d$. -/
def leastAbsResidue (d : ℕ) (a : ℤ) : ℕ :=
  if d = 0 then a.natAbs else min (a.emod d).toNat (d - (a.emod d).toNat)

/-- Definitional unfolding of `leastAbsResidue`. -/
theorem leastAbsResidue_def (d : ℕ) (a : ℤ) :
    leastAbsResidue d a =
      if d = 0 then a.natAbs else min (a.emod d).toNat (d - (a.emod d).toNat) := by
  rfl

/-- `leastAbsResidue d a` is attained by $|a - k d|$ for some $k \in \mathbb{Z}$. -/
theorem exists_eq_natAbs_sub_mul (d : ℕ) (a : ℤ) :
    ∃ k : ℤ, leastAbsResidue d a = (a - k * (d : ℤ)).natAbs := by
  rw [leastAbsResidue_def]
  split_ifs with hd
  · subst d
    exact ⟨0, by simp⟩
  · have hdpos : (0 : ℤ) < d := by positivity
    have hdiv := Int.mul_ediv_add_emod a d
    have hmod_nonneg : 0 ≤ a % (d : ℤ) := Int.emod_nonneg a (by positivity)
    have hmod_lt : a % (d : ℤ) < d := Int.emod_lt_of_pos a hdpos
    change ∃ k : ℤ, min (a % (d : ℤ)).toNat (d - (a % (d : ℤ)).toNat) = (a - k * d).natAbs
    by_cases hle : (a % (d : ℤ)).toNat ≤ d - (a % (d : ℤ)).toNat
    · refine ⟨a / d, ?_⟩
      have hexp : a - (a / d) * (d : ℤ) = a % d := by linarith
      rw [min_eq_left hle, hexp]
      omega
    · refine ⟨a / d + 1, ?_⟩
      have hexp : a - (a / d + 1) * (d : ℤ) = a % d - d := by linarith
      rw [min_eq_right (le_of_not_ge hle), hexp]
      omega

/-- `leastAbsResidue d a` is a lower bound on $|a - k d|$ for every $k \in \mathbb{Z}$. -/
theorem leastAbsResidue_le_natAbs_sub_mul (d : ℕ) (a k : ℤ) :
    leastAbsResidue d a ≤ (a - k * (d : ℤ)).natAbs := by
  rw [leastAbsResidue_def]
  split_ifs with hd
  · subst d
    simp
  · have hdpos : (0 : ℤ) < d := by positivity
    let m : ℤ := a - k * d
    have hm_mod : m % (d : ℤ) = a % (d : ℤ) := by
      dsimp [m]
      rw [mul_comm k (d : ℤ), Int.sub_mul_emod_self_left]
    have hdiv := Int.mul_ediv_add_emod m d
    have hmod_nonneg : 0 ≤ a % (d : ℤ) := Int.emod_nonneg a (by positivity)
    have hmod_lt : a % (d : ℤ) < d := Int.emod_lt_of_pos a hdpos
    change min (a % (d : ℤ)).toNat (d - (a % (d : ℤ)).toNat) ≤ m.natAbs
    rw [hm_mod] at hdiv
    by_cases hq : 0 ≤ m / (d : ℤ)
    · have hge : a % (d : ℤ) ≤ m := by nlinarith
      omega
    · have hqle : m / (d : ℤ) ≤ -1 := by omega
      have hle : m ≤ -(d : ℤ) + a % (d : ℤ) := by nlinarith
      omega

/-- Divisibility monotonicity: if $d_1 \mid d_2$, then $r_{d_1}(a) \le r_{d_2}(a)$. -/
theorem leastAbsResidue_le_of_dvd {d₁ d₂ : ℕ} (hdvd : d₁ ∣ d₂) (a : ℤ) :
    leastAbsResidue d₁ a ≤ leastAbsResidue d₂ a := by
  obtain ⟨c, rfl⟩ := hdvd
  obtain ⟨k, hk⟩ := exists_eq_natAbs_sub_mul (d₁ * c) a
  have hmul : a - k * ((d₁ * c : ℕ) : ℤ) = a - (k * c) * (d₁ : ℤ) := by push_cast; ring
  rw [hk, hmul]
  exact leastAbsResidue_le_natAbs_sub_mul d₁ a (k * c)

/-- Monotonicity of `leastAbsResidue` along powers of $2$. -/
theorem leastAbsResidue_two_pow_mono {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (a : ℤ) :
    leastAbsResidue (2 ^ b₁) a ≤ leastAbsResidue (2 ^ b₂) a :=
  leastAbsResidue_le_of_dvd (Nat.pow_dvd_pow 2 hb) a

/-- For $d > 0$, the least absolute residue modulo $d$ is at most $d / 2$. -/
theorem leastAbsResidue_le_half {d : ℕ} (hd : 0 < d) (a : ℤ) :
    2 * leastAbsResidue d a ≤ d := by
  rw [leastAbsResidue_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hd.ne')]
  omega

/-! ### Preliminary Lemmas: Complementation, $k$-Flat Count, $q$-Binomial Bounds, Walsh-Parseval -/

/-- Complementation symmetry of the forcing relation in $\mathrm{AG}(n, 2)$. -/
theorem isForcing_compl_iff {n m k t : ℕ} (hm : m ≤ 2 ^ n) (ht : t ≤ 2 ^ k) :
    IsForcing (ZMod 2) n m k t ↔ IsForcing (ZMod 2) n (2 ^ n - m) k (2 ^ k - t) := by
  have haux : ∀ {m' t' : ℕ}, m' ≤ 2 ^ n → t' ≤ 2 ^ k →
      IsForcing (ZMod 2) n m' k t' → IsForcing (ZMod 2) n (2 ^ n - m') k (2 ^ k - t') := by
    intro m' t' hm' _ hF T hTcard
    have huniv : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp
    have hTc : Tᶜ.card = m' := by
      rw [Finset.card_compl, huniv, hTcard]
      omega
    obtain ⟨H, hH, hHcard⟩ := hF Tᶜ hTc
    refine ⟨H, hH, ?_⟩
    have hsum := card_flatInter_add_compl T hH
    rw [ZMod.card, hHcard] at hsum
    omega
  constructor
  · exact haux hm ht
  · intro h
    have h2 := haux (Nat.sub_le (2 ^ n) m) (Nat.sub_le (2 ^ k) t) h
    rwa [Nat.sub_sub_self hm, Nat.sub_sub_self ht] at h2

/-- Complementation symmetry for membership in `forcingSpectrum (ZMod 2) n k t`. -/
theorem mem_forcingSpectrum_compl_iff {n m k t : ℕ} (hm : m ≤ 2 ^ n) (ht : t ≤ 2 ^ k) :
    m ∈ forcingSpectrum (ZMod 2) n k t ↔
      2 ^ n - m ∈ forcingSpectrum (ZMod 2) n k (2 ^ k - t) := by
  simp only [mem_forcingSpectrum_iff, ZMod.card]
  exact ⟨fun ⟨_, hF⟩ ↦ ⟨Nat.sub_le _ _, (isForcing_compl_iff hm ht).mp hF⟩,
    fun ⟨_, hF⟩ ↦ ⟨hm, (isForcing_compl_iff hm ht).mpr hF⟩⟩

/-- Complementation identity $\mathrm{Sp}(n; k, t) = 2^n - \mathrm{Sp}(n; k, 2^k - t)$. -/
theorem forcingSpectrum_compl_eq {n k t : ℕ} (ht : t ≤ 2 ^ k) :
    forcingSpectrum (ZMod 2) n k t =
      (forcingSpectrum (ZMod 2) n k (2 ^ k - t)).image (2 ^ n - ·) := by
  ext m
  simp only [Finset.mem_image]
  constructor
  · intro hm
    have hm_le : m ≤ 2 ^ n := by
      simpa [ZMod.card] using (mem_forcingSpectrum_iff.mp hm).1
    exact ⟨2 ^ n - m, (mem_forcingSpectrum_compl_iff hm_le ht).mp hm, Nat.sub_sub_self hm_le⟩
  · rintro ⟨m', hm', rfl⟩
    have hm'_le : m' ≤ 2 ^ n := by
      simpa [ZMod.card] using (mem_forcingSpectrum_iff.mp hm').1
    rw [mem_forcingSpectrum_compl_iff (Nat.sub_le _ _) ht, Nat.sub_sub_self hm'_le]
    exact hm'

/-- The total number of $k$-flats in $\mathrm{AG}(n, F)$ is $|F|^{n - k} \binom{n}{k}_{|F|}$. -/
theorem card_kFlats_eq (F : Type*) [Field F] [Fintype F] (n k : ℕ)
    [DecidablePred fun H : AffineSubspace F (Fin n → F) ↦ IsKFlat F k H] :
    (Finset.univ.filter (fun H : AffineSubspace F (Fin n → F) ↦ IsKFlat F k H)).card =
      Fintype.card F ^ (n - k) * qBinom (Fintype.card F) n k := by
  let S0 := Finset.univ.filter (fun H : AffineSubspace F (Fin n → F) ↦ IsKFlat F k H)
  change S0.card = Fintype.card F ^ (n - k) * qBinom (Fintype.card F) n k
  classical
  have hS0 : S0 = Finset.univ.filter (fun H : AffineSubspace F (Fin n → F) ↦ IsKFlat F k H) := by
    ext H
    simp [S0]
  rw [hS0]
  let dirs := Finset.univ.filter (fun W : Submodule F (Fin n → F) ↦ Module.finrank F W = k)
  have hpart : Finset.univ.filter (fun H : AffineSubspace F (Fin n → F) ↦ IsKFlat F k H) =
      dirs.biUnion (fun W ↦ Finset.univ.filter
        (fun H : AffineSubspace F (Fin n → F) ↦ H ≠ ⊥ ∧ H.direction = W)) := by
    ext H
    simp only [dirs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      isKFlat_iff]
    exact ⟨fun ⟨hne, hdim⟩ ↦ ⟨H.direction, hdim, hne, rfl⟩,
      fun ⟨_, hW, hne, hdir⟩ ↦ ⟨hne, hdir.symm ▸ hW⟩⟩
  have hdisj : (dirs : Set (Submodule F (Fin n → F))).PairwiseDisjoint
      (fun W ↦ Finset.univ.filter
        (fun H : AffineSubspace F (Fin n → F) ↦ H ≠ ⊥ ∧ H.direction = W)) := by
    intro W₁ _ W₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro H h₁ h₂
    rw [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.2.symm.trans h₂.2.2)
  rw [hpart, Finset.card_biUnion hdisj]
  have hconst : ∑ W ∈ dirs,
      (Finset.univ.filter (fun H : AffineSubspace F (Fin n → F) ↦
        H ≠ ⊥ ∧ H.direction = W)).card =
      ∑ _W ∈ dirs, Fintype.card F ^ (n - k) := by
    refine Finset.sum_congr rfl fun W hW ↦ ?_
    rw [card_cosets_with_direction W, (Finset.mem_filter.mp hW).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdirs : dirs.card = qBinom (Fintype.card F) n k := by
    simpa [dirs, Module.finrank_fin_fun] using
      (Submodule.card_finrank_eq (F := F) (V := Fin n → F) k)
  rw [hdirs]

private theorem prod_one_sub_inv_pow_lt_one {q : ℝ} (hq : 1 < q) {n k : ℕ}
    (hkn : k ≤ n) (hk : 0 < k) :
    ∏ j ∈ Finset.range k, (1 - q⁻¹ ^ (n - j)) < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hinv_pos : 0 < q⁻¹ := inv_pos.mpr (zero_lt_one.trans hq)
  have hinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  rw [Finset.prod_range_succ]
  have hle1 : ∏ j ∈ Finset.range m, (1 - q⁻¹ ^ (n - j)) ≤ 1 :=
    Finset.prod_le_one₀ (fun j hj ↦ by
      have hlt : q⁻¹ ^ (n - j) < 1 :=
        pow_lt_one₀ hinv_pos.le hinv_lt (by have := Finset.mem_range.mp hj; omega)
      linarith) (fun j _ ↦ by
      have hpos : 0 < q⁻¹ ^ (n - j) := pow_pos hinv_pos _
      linarith)
  have hlast_nonneg : 0 ≤ 1 - q⁻¹ ^ (n - m) := by
    have hlt : q⁻¹ ^ (n - m) < 1 := pow_lt_one₀ hinv_pos.le hinv_lt (by omega)
    linarith
  have hlast_lt : 1 - q⁻¹ ^ (n - m) < 1 := by
    have hpos : 0 < q⁻¹ ^ (n - m) := pow_pos hinv_pos _
    linarith
  calc (∏ j ∈ Finset.range m, (1 - q⁻¹ ^ (n - j))) * (1 - q⁻¹ ^ (n - m))
      ≤ 1 * (1 - q⁻¹ ^ (n - m)) := mul_le_mul_of_nonneg_right hle1 hlast_nonneg
    _ < 1 := by linarith

/-- Upper bound on binary Gaussian binomial coefficients:
$\binom{n}{k}_2 < 2^{(n - k) k + 1} e^{2/3}$. -/
theorem qBinom_two_lt (n k : ℕ) :
    ((qBinom (2 : ℕ) n k : ℕ) : ℝ) < (2 : ℝ) ^ ((n - k) * k + 1) * Real.exp (2 / 3) := by
  rw [qBinom_natCast, Nat.cast_ofNat]
  by_cases hkn : k ≤ n
  · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · rw [qBinom_zero_right]
      have h1 : (1 : ℝ) < Real.exp (2 / 3) := Real.one_lt_exp_iff.mpr (by positivity)
      simp only [mul_zero, zero_add, pow_one]; linarith
    · have hnum_lt := prod_one_sub_inv_pow_lt_one (by norm_num : (1 : ℝ) < 2) hkn hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [qBinom_eq_pow_mul_prod_div_prod (by norm_num : (1 : ℝ) < 2) hkn]
      have hinv_pos : 0 < ∏ j ∈ Finset.range (m + 1), (1 - (2 : ℝ)⁻¹ ^ (j + 1))⁻¹ := by
        refine Finset.prod_pos fun j _ ↦ inv_pos.mpr ?_
        have hlt : (2 : ℝ)⁻¹ ^ (j + 1) < 1 :=
          pow_lt_one₀ (by positivity) (by norm_num) (Nat.succ_ne_zero j)
        linarith
      have hstep1 : (2 : ℝ) ^ ((m + 1) * (n - (m + 1))) *
          (∏ j ∈ Finset.range (m + 1), (1 - (2 : ℝ)⁻¹ ^ (n - j))) /
          (∏ j ∈ Finset.range (m + 1), (1 - (2 : ℝ)⁻¹ ^ (j + 1))) <
          (2 : ℝ) ^ ((n - (m + 1)) * (m + 1)) *
            ∏ j ∈ Finset.range (m + 1), (1 - (2 : ℝ)⁻¹ ^ (j + 1))⁻¹ := by
        rw [div_eq_mul_inv, ← Finset.prod_inv_distrib, mul_comm (m + 1) (n - (m + 1)), mul_assoc]
        exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left hinv_pos hnum_lt) (by positivity)
      refine hstep1.trans_le ?_
      rw [Finset.prod_range_succ']
      have hj0 : (1 - (2 : ℝ)⁻¹ ^ (0 + 1))⁻¹ = 2 := by norm_num
      rw [hj0, mul_comm _ (2 : ℝ), ← mul_assoc, ← pow_succ]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hfac_pos : ∀ i : ℕ, 0 < (1 - (2 : ℝ)⁻¹ ^ (i + 1 + 1))⁻¹ := fun i ↦ by
        have hlt : (2 : ℝ)⁻¹ ^ (i + 2) < 1 :=
          pow_lt_one₀ (by positivity) (by norm_num) (by omega)
        exact inv_pos.mpr (by linarith)
      have hexp_eq : ∏ i ∈ Finset.range m, (1 - (2 : ℝ)⁻¹ ^ (i + 1 + 1))⁻¹ =
          Real.exp (∑ i ∈ Finset.range m, Real.log ((1 - (2 : ℝ)⁻¹ ^ (i + 1 + 1))⁻¹)) := by
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl fun i _ ↦ (Real.exp_log (hfac_pos i)).symm
      rw [hexp_eq, Real.exp_le_exp]
      have hterm : ∀ i ∈ Finset.range m,
          Real.log ((1 - (2 : ℝ)⁻¹ ^ (i + 1 + 1))⁻¹) ≤ (1 / 3 : ℝ) * (2⁻¹ : ℝ) ^ i := by
        intro i _
        let x : ℝ := (2 : ℝ)⁻¹ ^ (i + 2)
        have hx_eq : x = (1 / 4 : ℝ) * (2⁻¹ : ℝ) ^ i := by dsimp [x]; ring
        have hx_le : x ≤ 1 / 4 := by
          rw [hx_eq]
          have hpow : (2⁻¹ : ℝ) ^ i ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          linarith
        have hinv_le : (1 - x)⁻¹ ≤ 4 / 3 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        calc Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (hfac_pos i)
          _ = (1 - x)⁻¹ * x := by field_simp [show 1 - x ≠ 0 by linarith]; ring
          _ ≤ (4 / 3) * x := mul_le_mul_of_nonneg_right hinv_le (by positivity)
          _ = (1 / 3 : ℝ) * (2⁻¹ : ℝ) ^ i := by rw [hx_eq]; ring
      calc ∑ i ∈ Finset.range m, Real.log ((1 - (2 : ℝ)⁻¹ ^ (i + 1 + 1))⁻¹)
          ≤ ∑ i ∈ Finset.range m, (1 / 3 : ℝ) * (2⁻¹ : ℝ) ^ i := Finset.sum_le_sum hterm
        _ = (1 / 3 : ℝ) * ∑ i ∈ Finset.range m, (2⁻¹ : ℝ) ^ i := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 / 3 := by
            rw [geom_sum_eq (by norm_num : (2⁻¹ : ℝ) ≠ 1)]
            have hpow_nonneg : 0 ≤ (2⁻¹ : ℝ) ^ m := by positivity
            have hring : (1 / 3 : ℝ) * (((2⁻¹ : ℝ) ^ m - 1) / ((2⁻¹ : ℝ) - 1)) =
                2 / 3 - (2 / 3 : ℝ) * (2⁻¹ : ℝ) ^ m := by ring
            linarith
  · rw [qBinom_eq_zero_of_lt _ (Nat.lt_of_not_ge hkn)]
    positivity

/-- Upper bound on $q$-ary Gaussian binomial coefficients for $q > 2$ and $k > 0$:
$\binom{n}{k}_q < q^{(n - k) k} e^{1 / (q - 2)}$. -/
theorem qBinom_lt_of_two_lt {q : ℕ} (hq : 2 < q) (n : ℕ) {k : ℕ} (hk : 0 < k) :
    ((qBinom q n k : ℕ) : ℝ) < (q : ℝ) ^ ((n - k) * k) * Real.exp (1 / ((q : ℝ) - 2)) := by
  rw [qBinom_natCast]
  have hq2 : (2 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith
  by_cases hkn : k ≤ n
  · have hnum_lt := prod_one_sub_inv_pow_lt_one hq1 hkn hk
    rw [qBinom_eq_pow_mul_prod_div_prod hq1 hkn]
    have hinv_pos : 0 < (q : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    have hinv_lt : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
    have hinv_p : 0 < ∏ j ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (j + 1))⁻¹ := by
      refine Finset.prod_pos fun j _ ↦ inv_pos.mpr ?_
      have hlt : (q : ℝ)⁻¹ ^ (j + 1) < 1 := pow_lt_one₀ hinv_pos.le hinv_lt (Nat.succ_ne_zero j)
      linarith
    have hprod_le : ∏ j ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (j + 1))⁻¹ ≤ qBinomConst (q : ℝ) :=
      prod_range_le_qBinomConst hq1 k
    have hexp_le : qBinomConst (q : ℝ) ≤ Real.exp ((q : ℝ) / ((q : ℝ) - 1) ^ 2) :=
      qBinomConst_le_exp hq1
    have hexp_lt : Real.exp ((q : ℝ) / ((q : ℝ) - 1) ^ 2) < Real.exp (1 / ((q : ℝ) - 2)) := by
      rw [Real.exp_lt_exp, div_lt_div_iff₀ (by positivity) (by linarith)]; nlinarith
    calc (q : ℝ) ^ (k * (n - k)) * (∏ j ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (n - j))) /
          (∏ j ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (j + 1)))
        = (q : ℝ) ^ ((n - k) * k) * (∏ j ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (n - j))) *
            (∏ j ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (j + 1))⁻¹) := by
          rw [div_eq_mul_inv, Finset.prod_inv_distrib, mul_comm k (n - k)]
      _ < (q : ℝ) ^ ((n - k) * k) * 1 * (∏ j ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (j + 1))⁻¹) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hnum_lt (by positivity)) hinv_p
      _ ≤ (q : ℝ) ^ ((n - k) * k) * qBinomConst (q : ℝ) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ ≤ (q : ℝ) ^ ((n - k) * k) * Real.exp ((q : ℝ) / ((q : ℝ) - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ < (q : ℝ) ^ ((n - k) * k) * Real.exp (1 / ((q : ℝ) - 2)) :=
          mul_lt_mul_of_pos_left hexp_lt (by positivity)
  · rw [qBinom_eq_zero_of_lt _ (Nat.lt_of_not_ge hkn)]
    positivity

private def walshChar {n : ℕ} (a x : Fin n → ZMod 2) : ℤ :=
  if dotProduct a x = 0 then 1 else -1

private theorem walshChar_mul {n : ℕ} (a x y : Fin n → ZMod 2) :
    walshChar a x * walshChar a y = walshChar a (x + y) := by
  dsimp [walshChar]
  rw [dotProduct_add]
  rcases zmod2_cases (dotProduct a x) with hx | hx <;>
    rcases zmod2_cases (dotProduct a y) with hy | hy <;>
    rw [hx, hy] <;> decide

private theorem sum_walshChar_univ {n : ℕ} (z : Fin n → ZMod 2) :
    ∑ a : Fin n → ZMod 2, walshChar a z = if z = 0 then (2 ^ n : ℤ) else 0 := by
  split_ifs with hz
  · subst z
    have h1 : ∀ a : Fin n → ZMod 2, walshChar a 0 = 1 := fun a ↦ by simp [walshChar]
    simp [h1]
  · have hex : ∃ i : Fin n, z i ≠ 0 := by
      by_contra hall; push Not at hall; exact hz (funext hall)
    obtain ⟨i, hi⟩ := hex
    let flip : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun a ↦ Function.update a i (a i + 1)
    have hflip_invol : ∀ a, flip (flip a) = a := by
      intro a; ext j
      by_cases hj : j = i
      · subst j; simp only [flip, Function.update_self, add_assoc]
        rw [show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
      · simp [flip, hj]
    let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
      { toFun := flip, invFun := flip, left_inv := hflip_invol, right_inv := hflip_invol }
    have hsum_eq : ∑ a : Fin n → ZMod 2, walshChar (flip a) z =
        ∑ a : Fin n → ZMod 2, walshChar a z :=
      Fintype.sum_equiv e (fun a ↦ walshChar (flip a) z) (fun a ↦ walshChar a z) (fun _ ↦ rfl)
    have hneg : ∀ a : Fin n → ZMod 2, walshChar (flip a) z = -walshChar a z := by
      intro a
      have hdot : dotProduct (flip a) z = dotProduct a z + z i := by
        simp only [dotProduct, flip]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have herase : ∑ x ∈ Finset.univ.erase i, Function.update a i (a i + 1) x * z x =
            ∑ x ∈ Finset.univ.erase i, a x * z x :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [herase, Function.update_self]; ring
      dsimp [walshChar]; rw [hdot]
      rcases zmod2_cases (z i) with hzi | hzi
      · exact absurd hzi hi
      · rw [hzi]
        rcases zmod2_cases (dotProduct a z) with hdz | hdz <;> rw [hdz] <;> decide
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
    omega

/-- Walsh-Parseval identity for subsets $S \subseteq \mathbb{F}_2^n$:
$\sum_{a \ne 0} (2 |\{x \in S : a \cdot x = 0\}| - |S|)^2 = |S| (2^n - |S|)$. -/
theorem sum_walsh_sq_eq {n : ℕ} (S : Finset (Fin n → ZMod 2)) :
    ∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
        (2 * ((S.filter (fun x ↦ dotProduct a x = 0)).card : ℤ) - (S.card : ℤ)) ^ 2 =
      (S.card : ℤ) * ((2 ^ n : ℤ) - (S.card : ℤ)) := by
  have hterm : ∀ a : Fin n → ZMod 2,
      (2 * ((S.filter (fun x ↦ dotProduct a x = 0)).card : ℤ) - (S.card : ℤ)) =
        ∑ x ∈ S, walshChar a x := by
    intro a; dsimp [walshChar]
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x ↦ dotProduct a x = 0)]
    have h1 : ∑ x ∈ S.filter (fun x ↦ dotProduct a x = 0),
        (if dotProduct a x = 0 then (1 : ℤ) else -1) =
        ((S.filter (fun x ↦ dotProduct a x = 0)).card : ℤ) := by
      rw [Finset.sum_congr rfl fun x hx ↦
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_filter.mp hx).2 h)]; simp
    have h2 : ∑ x ∈ S.filter (fun x ↦ ¬dotProduct a x = 0),
        (if dotProduct a x = 0 then (1 : ℤ) else -1) =
        -((S.filter (fun x ↦ ¬dotProduct a x = 0)).card : ℤ) := by
      rw [Finset.sum_congr rfl fun x hx ↦
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_filter.mp hx).2)]; simp
    have hcard := Finset.card_filter_add_card_filter_not (s := S)
      (p := fun x ↦ dotProduct a x = 0)
    rw [h1, h2]; omega
  have hfull : ∑ a : Fin n → ZMod 2, (∑ x ∈ S, walshChar a x) ^ 2 =
      (S.card : ℤ) * (2 ^ n : ℤ) := by
    calc ∑ a : Fin n → ZMod 2, (∑ x ∈ S, walshChar a x) ^ 2
        = ∑ a : Fin n → ZMod 2, ∑ x ∈ S, ∑ y ∈ S, walshChar a (x + y) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ walshChar_mul a x y
      _ = ∑ x ∈ S, ∑ y ∈ S, ∑ a : Fin n → ZMod 2, walshChar a (x + y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ x ∈ S, ∑ y ∈ S, (if x + y = 0 then (2 ^ n : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          exact sum_walshChar_univ (x + y)
      _ = (S.card : ℤ) * (2 ^ n : ℤ) := by
          have hinner : ∀ w ∈ S,
              (∑ y ∈ S, if w + y = 0 then (2 ^ n : ℤ) else 0) = (2 ^ n : ℤ) := by
            intro w hw
            have heq : ∀ y : Fin n → ZMod 2, (w + y = 0) ↔ y = w := fun y ↦ by
              constructor
              · intro h
                calc y = (w + w) + y := by rw [add_self_zmod2, zero_add]
                  _ = w + (w + y) := by abel
                  _ = w := by rw [h, add_zero]
              · rintro rfl
                exact add_self_zmod2 y
            simp_rw [heq]; simp [hw]
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have h0 : (∑ x ∈ S, walshChar 0 x) ^ 2 = (S.card : ℤ) ^ 2 := by
    have h0x : ∀ x : Fin n → ZMod 2, walshChar 0 x = 1 := fun x ↦ by simp [walshChar]
    simp [h0x]
  have herase := Finset.add_sum_erase Finset.univ
    (fun a : Fin n → ZMod 2 ↦ (∑ x ∈ S, walshChar a x) ^ 2) (Finset.mem_univ 0)
  rw [hfull, h0] at herase
  simp_rw [hterm]; linarith

private def dotProductLinear {n : ℕ} (a : Fin n → ZMod 2) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := dotProduct a x
  map_add' x y := dotProduct_add a x y
  map_smul' c x := by simp [dotProduct_smul]

private theorem finrank_ker_dotProductLinear {n : ℕ} {a : Fin n → ZMod 2} (ha : a ≠ 0) :
    Module.finrank (ZMod 2) (LinearMap.ker (dotProductLinear a)) = n - 1 := by
  have hex : ∃ i : Fin n, a i ≠ 0 := by
    by_contra hall; push Not at hall; exact ha (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hrange : LinearMap.range (dotProductLinear a) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    let v : Fin n → ZMod 2 := Pi.single i (c * (a i)⁻¹)
    refine ⟨v, ?_⟩
    change ∑ j : Fin n, a j * v j = c
    rw [Fintype.sum_eq_single i fun j hj ↦ by simp [v, hj]]
    simp only [v, Pi.single_eq_same]
    calc a i * (c * (a i)⁻¹) = c * (a i * (a i)⁻¹) := by ring
      _ = c := by rw [mul_inv_cancel₀ hi, mul_one]
  have hnull := LinearMap.finrank_range_add_finrank_ker (dotProductLinear a)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hnull
  omega

/-- Every subset $S \subseteq \mathbb{F}_2^n$ ($n \ge 1$) admits a hyperplane $H \le \mathbb{F}_2^n$
of dimension $n - 1$ intersecting $S$ in between $\frac{1}{2}|S| - \frac{1}{2}\sqrt{|S|}$ and
$\frac{1}{2}|S| + \frac{1}{2}\sqrt{|S|}$ points. -/
theorem exists_hyperplane_balanced {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n → ZMod 2)) :
    ∃ H : Submodule (ZMod 2) (Fin n → ZMod 2),
      Module.finrank (ZMod 2) H = n - 1 ∧
      ((S.card : ℝ) / 2 - Real.sqrt S.card / 2 ≤
          ((flatInter S H.toAffineSubspace).card : ℝ) ∧
        ((flatInter S H.toAffineSubspace).card : ℝ) ≤
          (S.card : ℝ) / 2 + Real.sqrt S.card / 2) := by
  rcases Finset.eq_empty_or_nonempty S with rfl | hS
  · let a : Fin n → ZMod 2 := Pi.single ⟨0, hn⟩ 1
    have ha : a ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, hn⟩
      simp [a] at this
    refine ⟨LinearMap.ker (dotProductLinear a), finrank_ker_dotProductLinear ha, ?_⟩
    simp
  · have hm_pos : 1 ≤ S.card := Finset.Nonempty.card_pos hS
    have hm_le : S.card ≤ 2 ^ n := by simpa [ZMod.card] using S.card_le_univ
    have h2pow : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    let U : Finset (Fin n → ZMod 2) := Finset.univ.erase 0
    have hUcard : U.card = 2 ^ n - 1 := by simp [U]
    have hUpos : 1 ≤ U.card := by omega
    have hsum := sum_walsh_sq_eq S
    have hbound : ∑ a ∈ U,
        (2 * ((S.filter (fun x ↦ dotProduct a x = 0)).card : ℤ) - (S.card : ℤ)) ^ 2 ≤
        (U.card : ℤ) * (S.card : ℤ) := by
      rw [hsum, hUcard]
      have hsub : (2 ^ n : ℤ) - (S.card : ℤ) ≤ ((2 ^ n - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        omega
      nlinarith
    have hex : ∃ a ∈ U,
        (2 * ((S.filter (fun x ↦ dotProduct a x = 0)).card : ℤ) - (S.card : ℤ)) ^ 2 ≤
          (S.card : ℤ) := by
      by_contra hall
      push Not at hall
      have hge : ∑ _a ∈ U, ((S.card : ℤ) + 1) ≤
          ∑ a ∈ U, (2 * ((S.filter (fun x ↦ dotProduct a x = 0)).card : ℤ) - (S.card : ℤ)) ^ 2 :=
        Finset.sum_le_sum fun a ha ↦ hall a ha
      rw [Finset.sum_const, nsmul_eq_mul] at hge
      nlinarith
    obtain ⟨a, haU, hsq⟩ := hex
    have ha : a ≠ 0 := Finset.ne_of_mem_erase haU
    let H := LinearMap.ker (dotProductLinear a)
    have hHcard : (flatInter S H.toAffineSubspace).card =
        (S.filter (fun x ↦ dotProduct a x = 0)).card := by
      congr 1
      ext x
      simp [H, dotProductLinear]
    refine ⟨H, finrank_ker_dotProductLinear ha, ?_⟩
    rw [hHcard]
    have hsqR : (2 * ((S.filter (fun x ↦ dotProduct a x = 0)).card : ℝ) - (S.card : ℝ)) ^ 2 ≤
        (Real.sqrt S.card) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg S.card)]
      exact_mod_cast hsq
    have habs := abs_le_of_sq_le_sq' hsqR (Real.sqrt_nonneg S.card)
    constructor <;> linarith

end Papers.arxiv_2305_05632
