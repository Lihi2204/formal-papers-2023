module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Yuri Nikolayevsky, Joseph A.
   Wolf, Shaoxiang Zhang, "Pseudo-Riemannian geodesic orbit nilmanifolds of signature
   $\boldsymbol{(n-2,2)}$", arXiv:2307.07937, https://arxiv.org/abs/2307.07937. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2307_07937.Defs

import Mathlib.Algebra.Lie.Engel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous Triangularization in Lorentz Signature and Abelian Skew Decomposition

This module establishes the linear-algebraic and Lie-theoretic normal forms used in Sections 3
and 4 of Chen–Nikolayevsky–Wolf–Zhang (`arXiv:2307.07937`) under standard Lean axioms:

* Nilpotent skew-adjoint endomorphisms on a definite real space vanish identically.
* Engel's common-kernel theorem for Lie subalgebras of nilpotent endomorphisms.
* Hyperbolic complements and (signed) orthonormal bases for real symmetric bilinear forms.
* Simultaneous triangularization of nilpotent subalgebras of $\mathfrak{so}(m - 1, 1)$
  (`eq:ip'ug`, `eq:advg`).
* Simultaneous orthogonal decomposition into $1$- and $2$-dimensional invariant subspaces for
  abelian subalgebras of $\mathfrak{so}(W, B)$ on a definite real space.

## Main declarations

* `Papers.arxiv_2307_07937.end_eq_zero_of_isNilpotent_of_skew_definite`
* `Papers.arxiv_2307_07937.exists_ne_zero_common_ker_of_lieSubalgebra_isNilpotent`
* `Papers.arxiv_2307_07937.exists_hyperbolic_complement`
* `Papers.arxiv_2307_07937.exists_orthonormal_basis_of_isRiemannianMetric`
* `Papers.arxiv_2307_07937.exists_signed_orthonormal_basis_of_isDefinite`
* `Papers.arxiv_2307_07937.eq_bot_of_lorentz_finrank_le_one`
* `Papers.arxiv_2307_07937.exists_lorentz_triangular_basis`
* `Papers.arxiv_2307_07937.exists_orthogonal_decomp_dim_le_two_of_abelian_skew`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_07937

open LinearMap (BilinForm)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 1: Nilpotent skew-adjoint endomorphisms on definite spaces -/

section DefiniteNilpotent

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A nilpotent endomorphism that is skew-symmetric with respect to a definite real bilinear form
vanishes identically. -/
theorem end_eq_zero_of_isNilpotent_of_skew_definite [FiniteDimensional ℝ V]
    {B : BilinForm ℝ V} (hB : IsDefinite B) {f : Module.End ℝ V}
    (hnilp : IsNilpotent f) (hskew : ∀ x y : V, B (f x) y + B x (f y) = 0) :
    f = 0 := by
  obtain ⟨k, hk⟩ := hnilp
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · rw [pow_zero] at hk
      ext a
      have ha : a = 0 := by simpa using LinearMap.congr_fun hk a
      simp [ha]
    · by_cases hk0 : k = 0
      · subst hk0; simpa using hk
      · have hstep : f ^ k = 0 := by
          ext a
          by_contra hfa
          have h0 : B ((f ^ k) a) ((f ^ k) a) = 0 := by
            obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            have h1 := hskew ((f ^ k') a) ((f ^ (k' + 1)) a)
            have hleft : f ((f ^ k') a) = (f ^ (k' + 1)) a :=
              (by rw [pow_succ', mul_apply_eq_comp] :
                (f ^ (k' + 1)) a = f ((f ^ k') a)).symm
            have hright : f ((f ^ (k' + 1)) a) = 0 := by
              have h2 : f ((f ^ (k' + 1)) a) = (f ^ (k' + 1 + 1)) a :=
                (by rw [pow_succ', mul_apply_eq_comp] :
                  (f ^ (k' + 1 + 1)) a = f ((f ^ (k' + 1)) a)).symm
              rw [h2, hk, LinearMap.zero_apply]
            rw [hleft, hright, map_zero, add_zero] at h1
            exact h1
          exact hB.apply_self_ne_zero hfa h0
        exact ih k (Nat.lt_succ_self k) hstep

end DefiniteNilpotent

/-! ### Section 2: Engel common-kernel theorem -/

section EngelCommonKer

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Engel's common-kernel theorem**: any Lie subalgebra of nilpotent endomorphisms of a
nontrivial finite-dimensional real vector space admits a nonzero common kernel vector. -/
theorem exists_ne_zero_common_ker_of_lieSubalgebra_isNilpotent [FiniteDimensional ℝ V]
    [Nontrivial V] (K : LieSubalgebra ℝ (Module.End ℝ V))
    (hnilp : ∀ f ∈ K, IsNilpotent (f : Module.End ℝ V)) :
    ∃ v : V, v ≠ 0 ∧ ∀ f ∈ K, f v = 0 := by
  have hK : LieModule.IsNilpotent K V :=
    (LieModule.isNilpotent_iff_forall' (R := ℝ) (L := K) (M := V)).mpr fun x ↦ by
      have heq : LieModule.toEnd ℝ K V x = (x : Module.End ℝ V) := by
        ext v; rfl
      rw [heq]
      exact hnilp x.1 x.2
  have hex : ∃ k : ℕ, LieModule.lowerCentralSeries ℝ K V k = ⊥ :=
    (LieModule.isNilpotent_iff ℝ K V).mp hK
  classical
  let k := Nat.find hex
  have hk : LieModule.lowerCentralSeries ℝ K V k = ⊥ := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    have htop : (⊤ : LieSubmodule ℝ K V) = ⊥ := by
      rwa [h0, LieModule.lowerCentralSeries_zero] at hk
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    have hmem : w ∈ (⊥ : LieSubmodule ℝ K V) := by rw [← htop]; trivial
    exact hw ((LieSubmodule.mem_bot w).mp hmem)
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hne : LieModule.lowerCentralSeries ℝ K V k' ≠ ⊥ :=
    Nat.find_min hex (by omega : k' < k)
  obtain ⟨v, hv_mem, hv0⟩ : ∃ v ∈ LieModule.lowerCentralSeries ℝ K V k', v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_bot]
    exact hall x hx
  refine ⟨v, hv0, fun f hf ↦ ?_⟩
  have hmem : ⁅(⟨f, hf⟩ : K), v⁆ ∈ LieModule.lowerCentralSeries ℝ K V k := by
    rw [hk', LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie trivial hv_mem
  rw [hk] at hmem
  exact (LieSubmodule.mem_bot _).mp hmem

end EngelCommonKer

/-! ### Section 3: Hyperbolic complements and orthonormal bases -/

section BasisHelpers

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- In a symmetric nondegenerate real bilinear space, any nonzero null vector admits a null
hyperbolic complement with pairing $1$. -/
theorem exists_hyperbolic_complement {B : BilinForm ℝ V} (hSymm : B.IsSymm)
    (hnd : B.Nondegenerate) {e : V} (he0 : e ≠ 0) (hee : B e e = 0) :
    ∃ f : V, B f f = 0 ∧ B e f = 1 := by
  have hne : ∃ w : V, B e w ≠ 0 := by
    by_contra hall
    push Not at hall
    exact he0 (hnd.1 e hall)
  obtain ⟨w, hw⟩ := hne
  let w' : V := (B e w)⁻¹ • w
  have hew' : B e w' = 1 := by
    simp [w', map_smul, inv_mul_cancel₀ hw]
  let f : V := w' - (B w' w' / 2) • e
  refine ⟨f, ?_, ?_⟩
  · have hw'e : B w' e = 1 := by rw [hSymm.eq]; exact hew'
    simp only [f, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hew', hw'e, hee]
    ring
  · simp [f, map_sub, map_smul, hew', hee]

/-- Every finite-dimensional Riemannian (positive-definite) real space admits an orthonormal
basis. -/
theorem exists_orthonormal_basis_of_isRiemannianMetric [FiniteDimensional ℝ V]
    {B : BilinForm ℝ V} (hB : IsRiemannianMetric B) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨hSymm, _, _⟩ := isRiemannianMetric_iff.mp hB
  obtain ⟨b₀, hb₀⟩ := B.exists_orthogonal_basis ⟨hSymm.eq⟩
  have hpd : B.toQuadraticMap.PosDef := (isRiemannianMetric_iff_posDef hSymm).mp hB
  have hpos : ∀ i, 0 < B (b₀ i) (b₀ i) := fun i ↦ hpd (b₀ i) (b₀.ne_zero i)
  let u : Fin (Module.finrank ℝ V) → ℝˣ := fun i ↦
    Units.mk0 (Real.sqrt (B (b₀ i) (b₀ i)))⁻¹
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (hpos i)))
  refine ⟨b₀.unitsSMul u, fun i j ↦ ?_⟩
  rw [Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply]
  change B ((u i : ℝ) • b₀ i) ((u j : ℝ) • b₀ j) = _
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    have hsq : Real.sqrt (B (b₀ i) (b₀ i)) * Real.sqrt (B (b₀ i) (b₀ i)) = B (b₀ i) (b₀ i) :=
      Real.mul_self_sqrt (hpos i).le
    change (Real.sqrt (B (b₀ i) (b₀ i)))⁻¹ *
      ((Real.sqrt (B (b₀ i) (b₀ i)))⁻¹ * B (b₀ i) (b₀ i)) = 1
    rw [← mul_assoc, ← mul_inv, hsq, inv_mul_cancel₀ (hpos i).ne']
  · rw [hb₀ hij, mul_zero, mul_zero]

/-- Every finite-dimensional definite real space admits an orthogonal basis with common diagonal
sign $\varepsilon \in \{1, -1\}$. -/
theorem exists_signed_orthonormal_basis_of_isDefinite [FiniteDimensional ℝ V]
    {B : BilinForm ℝ V} (hB : IsDefinite B) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
        ∀ i j, B (b i) (b j) = if i = j then ε else 0 := by
  obtain ⟨hSymm, _, _⟩ := isDefinite_iff.mp hB
  rcases hB.posDef_or_negPosDef with hpd | hnd
  · obtain ⟨b, hb⟩ := exists_orthonormal_basis_of_isRiemannianMetric
      ((isRiemannianMetric_iff_posDef hSymm).mpr hpd)
    exact ⟨1, Or.inl rfl, b, hb⟩
  · obtain ⟨b, hb⟩ := exists_orthonormal_basis_of_isRiemannianMetric
      ((isRiemannianMetric_iff_posDef hSymm.neg).mpr hnd)
    refine ⟨-1, Or.inr rfl, b, fun i j ↦ ?_⟩
    have h := hb i j
    change -(B (b i) (b j)) = if i = j then 1 else 0 at h
    split_ifs at h ⊢ <;> linarith

end BasisHelpers

/-! ### Shared helpers for invariant restrictions, signatures, and hyperbolic planes -/

section SharedHelpers

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Negating a nondegenerate real bilinear form preserves nondegeneracy. -/
theorem nondegenerate_neg {B : BilinForm ℝ V} (hnd : B.Nondegenerate) :
    (-B).Nondegenerate :=
  ⟨fun x hx ↦ hnd.1 x fun y ↦ by simpa using hx y,
   fun y hy ↦ hnd.2 y fun x ↦ by simpa using hy x⟩

/-- For a symmetric nondegenerate real bilinear form on a finite-dimensional space, the positive
and negative indices of inertia sum to the dimension. -/
theorem sigPos_add_sigNeg_eq {B : BilinForm ℝ V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    sigPos B.toQuadraticMap + sigNeg B.toQuadraticMap = Module.finrank ℝ V := by
  apply QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
  refine QuadraticMap.nondegenerate_polar_iff.mp ⟨fun x hx ↦ hnd.1 x fun y ↦ ?_,
    fun y hy ↦ hnd.2 y fun x ↦ ?_⟩
  · have h0 := hx y
    rw [QuadraticMap.polarBilin_apply_apply, LinearMap.BilinMap.polar_toQuadraticMap,
      hSymm.eq y x] at h0
    linarith
  · have h0 := hy x
    rw [QuadraticMap.polarBilin_apply_apply, LinearMap.BilinMap.polar_toQuadraticMap,
      hSymm.eq y x] at h0
    linarith

/-- A skew-adjoint endomorphism of a symmetric real bilinear form satisfies $B(fx, x) = 0$. -/
theorem isSymm_skew_self {B : BilinForm ℝ V} (hSymm : B.IsSymm) {f : Module.End ℝ V}
    (hskew : ∀ x y : V, B (f x) y + B x (f y) = 0) (x : V) : B (f x) x = 0 := by
  have h := hskew x x
  rw [hSymm.eq x (f x)] at h
  linarith

/-- Any vector in the span of an orthonormal family expands via its inner products with the
family. -/
theorem eq_sum_of_mem_span_orthonormal {B : BilinForm ℝ V} {d : ℕ} {e : Fin d → V}
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) {x : V}
    (hx : x ∈ Submodule.span ℝ (Set.range e)) :
    x = ∑ i : Fin d, B x (e i) • e i := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, rfl⟩ := hx
  congr 1; ext i
  have hB : B (∑ j : Fin d, c j • e j) (e i) = c i := by
    simp [map_sum, map_smul, he]
  rw [hB]

/-- Restriction of a Lie subalgebra of endomorphisms to a common invariant subspace. -/
def restrictLieHom {W : Submodule ℝ V} (K : LieSubalgebra ℝ (Module.End ℝ V))
    (hinv : ∀ f ∈ K, ∀ w ∈ W, f w ∈ W) : K →ₗ⁅ℝ⁆ Module.End ℝ W where
  toFun f := f.1.restrict (hinv f.1 f.2)
  map_add' f g := by ext w; rfl
  map_smul' r f := by ext w; rfl
  map_lie' {f g} := by ext w; rfl

/-- Evaluation of `restrictLieHom` on a subtype element of the invariant subspace. -/
@[simp]
theorem restrictLieHom_apply_val {W : Submodule ℝ V} {K : LieSubalgebra ℝ (Module.End ℝ V)}
    (hinv : ∀ f ∈ K, ∀ w ∈ W, f w ∈ W) (f : K) (w : W) :
    (restrictLieHom K hinv f w).1 = f.1 w.1 := by rfl

/-- Restricting a nilpotent endomorphism to an invariant subspace preserves nilpotency. -/
theorem restrictLieHom_isNilpotent {W : Submodule ℝ V}
    {K : LieSubalgebra ℝ (Module.End ℝ V)} (hinv : ∀ f ∈ K, ∀ w ∈ W, f w ∈ W)
    {f : K} (hnilp : IsNilpotent (f : Module.End ℝ V)) :
    IsNilpotent (restrictLieHom K hinv f) := by
  obtain ⟨k, hk⟩ := hnilp
  refine ⟨k, ?_⟩
  ext ⟨w, hw⟩
  have hpow : ∀ m : ℕ, (((restrictLieHom K hinv f) ^ m) ⟨w, hw⟩).1 = ((f.1 ^ m) w) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      change f.1 (((restrictLieHom K hinv f) ^ m) ⟨w, hw⟩).1 = f.1 ((f.1 ^ m) w)
      rw [ih]
  change (((restrictLieHom K hinv f) ^ k) ⟨w, hw⟩).1 = 0
  rw [hpow k, hk, LinearMap.zero_apply]

/-- Restricting a skew-adjoint endomorphism to an invariant subspace preserves skew-adjointness. -/
theorem restrictLieHom_skew {B : BilinForm ℝ V} {W : Submodule ℝ V}
    {K : LieSubalgebra ℝ (Module.End ℝ V)} (hinv : ∀ f ∈ K, ∀ w ∈ W, f w ∈ W)
    (hskew : ∀ f ∈ K, ∀ x y : V, B (f x) y + B x (f y) = 0)
    (f : K) (x y : W) :
    B.restrict W (restrictLieHom K hinv f x) y + B.restrict W x (restrictLieHom K hinv f y) = 0 :=
  hskew f.1 f.2 x.1 y.1

/-- Orthogonal complement properties of a non-null vector: complementarity, nondegeneracy,
codimension $1$, and inertia signature shifts. -/
theorem orth_span_nonnull_props [FiniteDimensional ℝ V] {B : BilinForm ℝ V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) {v : V} (hv : B v v ≠ 0) :
    IsCompl (ℝ ∙ v) (B.orthogonal (ℝ ∙ v)) ∧
    (B.restrict (B.orthogonal (ℝ ∙ v))).Nondegenerate ∧
    Module.finrank ℝ (B.orthogonal (ℝ ∙ v)) + 1 = Module.finrank ℝ V ∧
    ((0 < B v v →
        sigNeg (B.restrict (B.orthogonal (ℝ ∙ v))).toQuadraticMap = sigNeg B.toQuadraticMap ∧
        sigPos (B.restrict (B.orthogonal (ℝ ∙ v))).toQuadraticMap + 1 = sigPos B.toQuadraticMap) ∧
     (B v v < 0 →
        sigNeg (B.restrict (B.orthogonal (ℝ ∙ v))).toQuadraticMap + 1 = sigNeg B.toQuadraticMap ∧
        sigPos (B.restrict (B.orthogonal (ℝ ∙ v))).toQuadraticMap = sigPos B.toQuadraticMap)) := by
  have hcompl : IsCompl (ℝ ∙ v) (B.orthogonal (ℝ ∙ v)) :=
    B.isCompl_span_singleton_orthogonal_of_isUnit v (isUnit_iff_ne_zero.mpr hv)
  have hndW : (B.restrict (B.orthogonal (ℝ ∙ v))).Nondegenerate :=
    B.nondegenerate_restrict_orthogonal_of_isCompl hSymm.isRefl hnd hcompl
  have hdimW : Module.finrank ℝ (B.orthogonal (ℝ ∙ v)) + 1 = Module.finrank ℝ V :=
    B.finrank_orthogonal_span_singleton_add_one hv
  have hndL : (B.restrict (ℝ ∙ v)).Nondegenerate :=
    (B.restrict_nondegenerate_iff_disjoint_orthogonal hSymm.isRefl).mpr hcompl.disjoint
  have hneg_add := sigNeg_add_sigNeg_orthogonal hSymm hndL
  have hpos_add := sigPos_add_sigPos_orthogonal hSymm hndL
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hdimL : Module.finrank ℝ (ℝ ∙ v) = 1 := finrank_span_singleton hv0
  have htotL : sigPos (B.restrict (ℝ ∙ v)).toQuadraticMap +
      sigNeg (B.restrict (ℝ ∙ v)).toQuadraticMap = 1 := by
    rw [sigPos_add_sigNeg_eq (hSymm.restrict _) hndL, hdimL]
  refine ⟨hcompl, hndW, hdimW, ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩⟩
  · have hge : 1 ≤ sigPos (B.restrict (ℝ ∙ v)).toQuadraticMap := by
      let u : Fin 1 → (ℝ ∙ v) := fun _ ↦ ⟨v, Submodule.mem_span_singleton_self v⟩
      have hcard := (B.restrict (ℝ ∙ v)).card_le_sigPos_toQuadraticMap_of_iIsOrtho
        (v := u) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (fun _ ↦ hpos)
      simpa using hcard
    omega
  · have hge : 1 ≤ sigNeg (B.restrict (ℝ ∙ v)).toQuadraticMap := by
      let u : Fin 1 → (ℝ ∙ v) := fun _ ↦ ⟨v, Submodule.mem_span_singleton_self v⟩
      have hcard := (B.restrict (ℝ ∙ v)).card_le_sigNeg_toQuadraticMap_of_iIsOrtho
        (v := u) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (fun _ ↦ hneg)
      simpa using hcard
    omega

/-- Orthogonal complement properties of a hyperbolic plane $\mathrm{span}\{e_1, e_m\}$:
complementarity, nondegeneracy, codimension $2$, and drop of negative inertia index by $1$. -/
theorem hyperbolic_plane_props [FiniteDimensional ℝ V] {B : BilinForm ℝ V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) {e₁ em : V}
    (h11 : B e₁ e₁ = 0) (hmm : B em em = 0) (h1m : B e₁ em = 1) :
    let H : Submodule ℝ V := Submodule.span ℝ ({e₁, em} : Set V)
    IsCompl H (B.orthogonal H) ∧
    (B.restrict (B.orthogonal H)).Nondegenerate ∧
    Module.finrank ℝ (B.orthogonal H) + 2 = Module.finrank ℝ V ∧
    sigNeg (B.restrict (B.orthogonal H)).toQuadraticMap + 1 = sigNeg B.toQuadraticMap := by
  intro H
  have hm1 : B em e₁ = 1 := by rw [hSymm.eq]; exact h1m
  have hmem_H : ∀ x ∈ H, ∃ a b : ℝ, x = a • e₁ + b • em := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    exact ⟨a, b, rfl⟩
  have hdisj : Disjoint H (B.orthogonal H) := by
    rw [Submodule.disjoint_def]
    intro x hxH hxO
    obtain ⟨a, b, rfl⟩ := hmem_H x hxH
    have he₁ : e₁ ∈ H := Submodule.subset_span (by simp)
    have hem : em ∈ H := Submodule.subset_span (by simp)
    have h0m : B (a • e₁ + b • em) em = 0 := by
      rw [hSymm.eq]; exact (B.mem_orthogonal_iff.mp hxO) em hem
    have h01 : B (a • e₁ + b • em) e₁ = 0 := by
      rw [hSymm.eq]; exact (B.mem_orthogonal_iff.mp hxO) e₁ he₁
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h11, hmm, h1m, hm1, mul_one, mul_zero, add_zero, zero_add] at h0m h01
    simp [h0m, h01]
  have hndH : (B.restrict H).Nondegenerate :=
    (B.restrict_nondegenerate_iff_disjoint_orthogonal hSymm.isRefl).mpr hdisj
  have hcompl : IsCompl H (B.orthogonal H) :=
    B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hndH
  have hndW : (B.restrict (B.orthogonal H)).Nondegenerate :=
    B.nondegenerate_restrict_orthogonal_of_isCompl hSymm.isRefl hnd hcompl
  have hli : LinearIndependent ℝ (![e₁, em] : Fin 2 → V) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : c 0 • e₁ + c 1 • em = 0 := by simpa [Fin.sum_univ_two] using hc
    have h0 : B (c 0 • e₁ + c 1 • em) em = 0 := by rw [hsum, map_zero, LinearMap.zero_apply]
    have h1 : B (c 0 • e₁ + c 1 • em) e₁ = 0 := by rw [hsum, map_zero, LinearMap.zero_apply]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h11, hmm, h1m, hm1, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    fin_cases i <;> assumption
  have hspanH : Submodule.span ℝ (Set.range (![e₁, em] : Fin 2 → V)) = H := by
    congr 1; ext x; simp [or_comm]
  have hdimH : Module.finrank ℝ H = 2 := by
    rw [← hspanH, finrank_span_eq_card hli, Fintype.card_fin]
  have hdimW : Module.finrank ℝ (B.orthogonal H) + 2 = Module.finrank ℝ V := by
    have := Submodule.finrank_sup_add_finrank_inf_eq H (B.orthogonal H)
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdimH] at this
    omega
  have htotH : sigPos (B.restrict H).toQuadraticMap +
      sigNeg (B.restrict H).toQuadraticMap = 2 := by
    rw [sigPos_add_sigNeg_eq (hSymm.restrict _) hndH, hdimH]
  have hposH : 1 ≤ sigPos (B.restrict H).toQuadraticMap := by
    have hmem : e₁ + em ∈ H := Submodule.add_mem _ (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp))
    have hval : 0 < B (e₁ + em) (e₁ + em) := by
      simp [map_add, h11, hmm, h1m, hm1]
    have hcard := (B.restrict H).card_le_sigPos_toQuadraticMap_of_iIsOrtho
      (v := fun _ : Fin 1 ↦ (⟨e₁ + em, hmem⟩ : H))
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (fun _ ↦ hval)
    simpa using hcard
  have hnegH : 1 ≤ sigNeg (B.restrict H).toQuadraticMap := by
    have hmem : e₁ - em ∈ H := Submodule.sub_mem _ (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp))
    have hval : B (e₁ - em) (e₁ - em) < 0 := by
      simp [map_sub, h11, hmm, h1m, hm1]
    have hcard := (B.restrict H).card_le_sigNeg_toQuadraticMap_of_iIsOrtho
      (v := fun _ : Fin 1 ↦ (⟨e₁ - em, hmem⟩ : H))
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (fun _ ↦ hval)
    simpa using hcard
  have hneg_add := sigNeg_add_sigNeg_orthogonal hSymm hndH
  exact ⟨hcompl, hndW, hdimW, by omega⟩

/-- Induced skew-adjoint endomorphism on $\{e_1, v\}^\perp$ obtained by projecting $f$ along the
common null kernel vector $v$. -/
def projNullEnd {B : BilinForm ℝ V} (hSymm : B.IsSymm) {e₁ v : V}
    (hvv : B v v = 0) (h1v : B e₁ v = 1)
    {f : Module.End ℝ V} (hfv : f v = 0)
    (hskew : ∀ x y : V, B (f x) y + B x (f y) = 0) :
    Module.End ℝ (B.orthogonal (Submodule.span ℝ ({e₁, v} : Set V))) where
  toFun w := ⟨f w.1 - B (f w.1) e₁ • v, by
    rw [B.mem_orthogonal_iff]
    intro z hz
    rw [Submodule.mem_span_pair] at hz
    obtain ⟨a, b, rfl⟩ := hz
    have hv1 : B v e₁ = 1 := by rw [hSymm.eq]; exact h1v
    have hfwv : B (f w.1) v = 0 := by
      have h := hskew w.1 v; rw [hfv, map_zero, add_zero] at h; exact h
    have hwf1 : B e₁ (f w.1) = B (f w.1) e₁ := hSymm.eq _ _
    have hwfv : B v (f w.1) = 0 := by rw [hSymm.eq]; exact hfwv
    simp only [map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hwf1, hwfv, h1v, hvv]
    ring⟩
  map_add' x y := by ext; simp [map_add, sub_add_sub_comm, add_smul]
  map_smul' r x := by ext; simp [map_smul, smul_sub, smul_smul]

/-- Underlying vector formula for `projNullEnd`. -/
@[simp]
theorem projNullEnd_val {B : BilinForm ℝ V} (hSymm : B.IsSymm) {e₁ v : V}
    (hvv : B v v = 0) (h1v : B e₁ v = 1)
    {f : Module.End ℝ V} (hfv : f v = 0)
    (hskew : ∀ x y : V, B (f x) y + B x (f y) = 0)
    (w : B.orthogonal (Submodule.span ℝ ({e₁, v} : Set V))) :
    (projNullEnd hSymm hvv h1v hfv hskew w).1 = f w.1 - B (f w.1) e₁ • v := by rfl

/-- The projected endomorphism `projNullEnd` is skew-adjoint on $\{e_1, v\}^\perp$. -/
theorem projNullEnd_skew {B : BilinForm ℝ V} (hSymm : B.IsSymm) {e₁ v : V}
    (hvv : B v v = 0) (h1v : B e₁ v = 1)
    {f : Module.End ℝ V} (hfv : f v = 0)
    (hskew : ∀ x y : V, B (f x) y + B x (f y) = 0)
    (x y : B.orthogonal (Submodule.span ℝ ({e₁, v} : Set V))) :
    B (projNullEnd hSymm hvv h1v hfv hskew x).1 y.1 +
      B x.1 (projNullEnd hSymm hvv h1v hfv hskew y).1 = 0 := by
  have hvy : B v y.1 = 0 := (B.mem_orthogonal_iff.mp y.2) v (Submodule.subset_span (by simp))
  have hxv : B x.1 v = 0 := by
    rw [hSymm.eq]; exact (B.mem_orthogonal_iff.mp x.2) v (Submodule.subset_span (by simp))
  simp only [projNullEnd_val, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hvy, hxv, mul_zero, sub_zero]
  exact hskew x.1 y.1

/-- The projected endomorphism `projNullEnd` inherits nilpotency from $f$. -/
theorem projNullEnd_isNilpotent {B : BilinForm ℝ V} (hSymm : B.IsSymm) {e₁ v : V}
    (hvv : B v v = 0) (h1v : B e₁ v = 1)
    {f : Module.End ℝ V} (hfv : f v = 0)
    (hskew : ∀ x y : V, B (f x) y + B x (f y) = 0)
    (hnilp : IsNilpotent f) :
    IsNilpotent (projNullEnd hSymm hvv h1v hfv hskew) := by
  obtain ⟨k, hk⟩ := hnilp
  let φ := projNullEnd hSymm hvv h1v hfv hskew
  have hpow : ∀ m : ℕ, 1 ≤ m → ∀ w, ((φ ^ m) w).1 = (f ^ m) w.1 - B ((f ^ m) w.1) e₁ • v := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · intro w; simp [φ, projNullEnd_val]
      · intro w
        rw [pow_succ', mul_apply_eq_comp, projNullEnd_val, ih (by omega) w]
        have hfstep : f ((f ^ (m + 1)) w.1 - B ((f ^ (m + 1)) w.1) e₁ • v) =
            (f ^ (m + 2)) w.1 := by
          rw [map_sub, map_smul, hfv, smul_zero, sub_zero]
          exact (by rw [pow_succ', mul_apply_eq_comp] :
            (f ^ (m + 2)) w.1 = f ((f ^ (m + 1)) w.1)).symm
        rw [hfstep]
  rcases k with _ | k
  · refine ⟨1, ?_⟩
    ext w
    have h0 : w.1 = 0 := by
      have := LinearMap.congr_fun hk w.1
      simpa using this
    simp [projNullEnd_val, h0]
  · refine ⟨k + 1, ?_⟩
    ext w
    change ((φ ^ (k + 1)) w).1 = 0
    rw [hpow (k + 1) (by omega) w, hk, LinearMap.zero_apply, map_zero, LinearMap.zero_apply,
      zero_smul, sub_zero]

/-- Lie algebra homomorphism projecting a subalgebra annihilating a null vector $v$ onto
$\{e_1, v\}^\perp$. -/
def projNullLieHom {B : BilinForm ℝ V} (hSymm : B.IsSymm) {e₁ v : V}
    (hvv : B v v = 0) (h1v : B e₁ v = 1)
    (K : LieSubalgebra ℝ (Module.End ℝ V))
    (hKv : ∀ f ∈ K, f v = 0)
    (hskew : ∀ f ∈ K, ∀ x y : V, B (f x) y + B x (f y) = 0) :
    K →ₗ⁅ℝ⁆ Module.End ℝ (B.orthogonal (Submodule.span ℝ ({e₁, v} : Set V))) where
  toFun f := projNullEnd hSymm hvv h1v (hKv f.1 f.2) (hskew f.1 f.2)
  map_add' f g := by
    ext w
    simp [projNullEnd_val, sub_add_sub_comm, add_smul]
  map_smul' r f := by
    ext w
    simp [projNullEnd_val, smul_sub, smul_smul]
  map_lie' {f g} := by
    ext w
    change (f.1 (g.1 w.1) - g.1 (f.1 w.1)) - B (f.1 (g.1 w.1) - g.1 (f.1 w.1)) e₁ • v =
      (f.1 (g.1 w.1 - B (g.1 w.1) e₁ • v) - B (f.1 (g.1 w.1 - B (g.1 w.1) e₁ • v)) e₁ • v) -
      (g.1 (f.1 w.1 - B (f.1 w.1) e₁ • v) - B (g.1 (f.1 w.1 - B (f.1 w.1) e₁ • v)) e₁ • v)
    simp only [map_sub, map_smul, hKv f.1 f.2, hKv g.1 g.2, smul_zero, sub_zero,
      LinearMap.sub_apply]
    module

/-- Applying `projNullLieHom` yields `projNullEnd`. -/
@[simp]
theorem projNullLieHom_apply {B : BilinForm ℝ V} (hSymm : B.IsSymm) {e₁ v : V}
    (hvv : B v v = 0) (h1v : B e₁ v = 1)
    {K : LieSubalgebra ℝ (Module.End ℝ V)}
    (hKv : ∀ f ∈ K, f v = 0)
    (hskew : ∀ f ∈ K, ∀ x y : V, B (f x) y + B x (f y) = 0)
    (f : K) :
    projNullLieHom hSymm hvv h1v K hKv hskew f =
      projNullEnd hSymm hvv h1v (hKv f.1 f.2) (hskew f.1 f.2) := by rfl

/-- Underlying vector formula for `projNullLieHom`. -/
theorem projNullLieHom_apply_val {B : BilinForm ℝ V} (hSymm : B.IsSymm) {e₁ v : V}
    (hvv : B v v = 0) (h1v : B e₁ v = 1)
    {K : LieSubalgebra ℝ (Module.End ℝ V)}
    (hKv : ∀ f ∈ K, f v = 0)
    (hskew : ∀ f ∈ K, ∀ x y : V, B (f x) y + B x (f y) = 0)
    (f : K) (w : B.orthogonal (Submodule.span ℝ ({e₁, v} : Set V))) :
    (projNullLieHom hSymm hvv h1v K hKv hskew f w).1 = f.1 w.1 - B (f.1 w.1) e₁ • v := by rfl

end SharedHelpers

/-! ### Section 4: Simultaneous triangularization in Lorentz signature (`eq:ip'ug`, `eq:advg`) -/

section LorentzTriangular

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- On a $1$-dimensional Lorentz space (which is negative definite), every Lie subalgebra of
nilpotent skew-adjoint endomorphisms is trivial. -/
theorem eq_bot_of_lorentz_finrank_le_one [FiniteDimensional ℝ V]
    {B : BilinForm ℝ V} (hB : IsLorentzMetric B) (hdim : Module.finrank ℝ V ≤ 1)
    (K : LieSubalgebra ℝ (Module.End ℝ V))
    (hnilp : ∀ f ∈ K, IsNilpotent (f : Module.End ℝ V))
    (hskew : ∀ f ∈ K, ∀ x y : V, B (f x) y + B x (f y) = 0) :
    K = ⊥ := by
  obtain ⟨hSymm, hnd, hsig⟩ := isLorentzMetric_iff.mp hB
  have htot := sigPos_add_sigNeg_eq hSymm hnd
  have hpos0 : sigPos B.toQuadraticMap = 0 := by omega
  have hdef : IsDefinite B := isDefinite_iff.mpr ⟨hSymm, hnd, Or.inr hpos0⟩
  rw [eq_bot_iff]
  intro f hf
  rw [LieSubalgebra.mem_bot]
  exact end_eq_zero_of_isNilpotent_of_skew_definite hdef (hnilp f hf) (hskew f hf)

/-- Simultaneous triangularization in Lorentz signature (`eq:ip'ug`, `eq:advg`): any Lie
subalgebra of nilpotent skew-adjoint endomorphisms of a Lorentz space of dimension $m \ge 2$
admits a Witt basis $(e_1, e_2, \dots, e_{m-1}, e_m)$ with Gram matrix `eq:ip'ug` on which
every $f \in K$ satisfies `eq:advg`. -/
theorem exists_lorentz_triangular_basis [FiniteDimensional ℝ V]
    {B : BilinForm ℝ V} (hB : IsLorentzMetric B)
    (hdim : 2 ≤ Module.finrank ℝ V)
    (K : LieSubalgebra ℝ (Module.End ℝ V))
    (hnilp : ∀ f ∈ K, IsNilpotent (f : Module.End ℝ V))
    (hskew : ∀ f ∈ K, ∀ x y : V, B (f x) y + B x (f y) = 0) :
    ∃ (e₁ em : V) (eMid : Fin (Module.finrank ℝ V - 2) → V),
      B e₁ e₁ = 0 ∧ B em em = 0 ∧ B e₁ em = 1 ∧
      (∀ i, B e₁ (eMid i) = 0 ∧ B em (eMid i) = 0) ∧
      (∀ i j, B (eMid i) (eMid j) = if i = j then 1 else 0) ∧
      Submodule.span ℝ ({e₁, em} ∪ Set.range eMid) = ⊤ ∧
      ∀ f ∈ K, f em = 0 ∧
        f e₁ ∈ Submodule.span ℝ (Set.range eMid) ∧
        ∀ i, f (eMid i) = (-B (f e₁) (eMid i)) • em := by
  suffices h : ∀ (n : ℕ), 2 ≤ n →
      ∀ (W : Type _) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
        (BW : BilinForm ℝ W), IsLorentzMetric BW → Module.finrank ℝ W = n →
        ∀ (KW : LieSubalgebra ℝ (Module.End ℝ W)),
          (∀ f ∈ KW, IsNilpotent (f : Module.End ℝ W)) →
          (∀ f ∈ KW, ∀ x y : W, BW (f x) y + BW x (f y) = 0) →
          ∃ (e₁ em : W) (eMid : Fin (n - 2) → W),
            BW e₁ e₁ = 0 ∧ BW em em = 0 ∧ BW e₁ em = 1 ∧
            (∀ i, BW e₁ (eMid i) = 0 ∧ BW em (eMid i) = 0) ∧
            (∀ i j, BW (eMid i) (eMid j) = if i = j then 1 else 0) ∧
            Submodule.span ℝ ({e₁, em} ∪ Set.range eMid) = ⊤ ∧
            ∀ f ∈ KW, f em = 0 ∧
              f e₁ ∈ Submodule.span ℝ (Set.range eMid) ∧
              ∀ i, f (eMid i) = (-BW (f e₁) (eMid i)) • em by
    exact h (Module.finrank ℝ V) hdim V B hB rfl K hnilp hskew
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn2 W _ _ _ BW hBW hdimW KW hnilpW hskewW
    obtain ⟨hSymm, hnd, hsig⟩ := isLorentzMetric_iff.mp hBW
    have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨v, hv0, hKv⟩ := exists_ne_zero_common_ker_of_lieSubalgebra_isNilpotent KW hnilpW
    rcases lt_trichotomy (BW v v) 0 with hneg | hzero | hpos
    · -- Case 1: BW v v < 0; then v^⊥ is positive definite, so KW = ⊥
      let U := BW.orthogonal (ℝ ∙ v)
      have ⟨hcompl, hndU, hdimU, _, hsigU⟩ :=
        orth_span_nonnull_props hSymm hnd hneg.ne
      have hdimU' : Module.finrank ℝ U + 1 = n := by simpa [U, hdimW] using hdimU
      have hU_sig' : sigNeg (BW.restrict U).toQuadraticMap + 1 = 1 := by
        simpa [U, hsig] using (hsigU hneg).1
      have hU_riem : IsRiemannianMetric (BW.restrict U) :=
        isRiemannianMetric_iff.mpr ⟨hSymm.restrict U, hndU, by omega⟩
      have hU_inv : ∀ f ∈ KW, ∀ u ∈ U, f u ∈ U := by
        intro f hf u hu
        rw [BW.mem_orthogonal_iff]
        intro z hz
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
        have h := hskewW f hf u v
        rw [hKv f hf, map_zero, add_zero, hSymm.eq] at h
        simp [map_smul, h]
      have hKW_zero : ∀ f ∈ KW, f = 0 := by
        intro f hf
        let fU := restrictLieHom KW hU_inv ⟨f, hf⟩
        have hfU0 : fU = 0 := end_eq_zero_of_isNilpotent_of_skew_definite hU_riem.isDefinite
          (restrictLieHom_isNilpotent hU_inv (hnilpW f hf))
          (restrictLieHom_skew hU_inv hskewW ⟨f, hf⟩)
        ext x
        have hx : x ∈ (ℝ ∙ v) ⊔ U := by rw [hcompl.sup_eq_top]; trivial
        obtain ⟨a, ha, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
        have hfu : f u = 0 := congrArg Subtype.val (LinearMap.congr_fun hfU0 ⟨u, hu⟩)
        simp [map_add, map_smul, hKv f hf, hfu]
      obtain ⟨b, hb⟩ := exists_orthonormal_basis_of_isRiemannianMetric hU_riem
      have hU_pos : 0 < Module.finrank ℝ U := by omega
      let i0 : Fin (Module.finrank ℝ U) := ⟨0, hU_pos⟩
      let v' : W := (Real.sqrt (-BW v v))⁻¹ • v
      have hv'v' : BW v' v' = -1 := by
        have hp : 0 < -BW v v := by linarith
        have hsq : Real.sqrt (-BW v v) * Real.sqrt (-BW v v) = -BW v v := Real.mul_self_sqrt hp.le
        simp only [v', map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← mul_inv, hsq]
        calc (-BW v v)⁻¹ * BW v v = -((-BW v v)⁻¹ * (-BW v v)) := by ring
          _ = -1 := by rw [inv_mul_cancel₀ hp.ne']
      have hv'U : ∀ u : U, BW v' u.1 = 0 := fun u ↦ by
        simp only [v', map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [(BW.mem_orthogonal_iff.mp u.2) v (Submodule.mem_span_singleton_self v), mul_zero]
      have hUv' : ∀ u : U, BW u.1 v' = 0 := fun u ↦ by rw [hSymm.eq]; exact hv'U u
      let s2 : ℝ := (Real.sqrt 2)⁻¹
      have hs2_sq : s2 * s2 = 1 / 2 := by
        simp only [s2]
        have hne : Real.sqrt 2 ≠ 0 := by positivity
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [hne]; linarith
      let e₁ : W := s2 • ((b i0).1 + v')
      let em : W := s2 • ((b i0).1 - v')
      let eMid : Fin (n - 2) → W := fun i ↦ (b ⟨i.1 + 1, by omega⟩).1
      refine ⟨e₁, em, eMid, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h00 : BW (b i0).1 (b i0).1 = 1 := by simpa using hb i0 i0
        simp only [e₁, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
          h00, hv'v', hv'U, hUv']
        ring
      · have h00 : BW (b i0).1 (b i0).1 = 1 := by simpa using hb i0 i0
        simp only [em, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
          h00, hv'v', hv'U, hUv']
        ring
      · have h00 : BW (b i0).1 (b i0).1 = 1 := by simpa using hb i0 i0
        simp only [e₁, em, map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
          smul_eq_mul, h00, hv'v', hv'U, hUv']
        linear_combination 2 * hs2_sq
      · intro i
        have hne : i0 ≠ ⟨i.1 + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [i0] at this
        have h0i : BW (b i0).1 (eMid i) = 0 := by
          simpa [eMid, hne] using hb i0 ⟨i.1 + 1, by omega⟩
        exact ⟨by simp [e₁, h0i, eMid, hv'U], by simp [em, h0i, eMid, hv'U]⟩
      · intro i j
        have h := hb ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
        have hiff : (⟨i.1 + 1, by omega⟩ : Fin (Module.finrank ℝ U)) =
            ⟨j.1 + 1, by omega⟩ ↔ i = j := by
          constructor
          · intro h'; exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
          · rintro rfl; rfl
        simpa [eMid, hiff] using h
      · rw [eq_top_iff, ← hcompl.sup_eq_top]
        refine sup_le ?_ ?_
        · rw [Submodule.span_singleton_le_iff_mem]
          have hne_sq : Real.sqrt (-BW v v) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
          have hne2 : Real.sqrt 2 ≠ 0 := by positivity
          have hv'_eq : v' = (Real.sqrt 2 / 2) • (e₁ - em) := by
            have hdiff : e₁ - em = (2 * s2) • v' := by simp only [e₁, em]; module
            rw [hdiff, smul_smul]
            have h1 : Real.sqrt 2 / 2 * (2 * s2) = 1 := by simp only [s2]; field_simp [hne2]
            rw [h1, one_smul]
          have hv_eq : v = Real.sqrt (-BW v v) • v' := by
            simp only [v', smul_smul, mul_inv_cancel₀ hne_sq, one_smul]
          rw [hv_eq, hv'_eq]
          exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sub_mem _
            (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))))
        · intro u hu
          have hbu : (⟨u, hu⟩ : U) ∈ Submodule.span ℝ (Set.range b) := by
            rw [b.span_eq]; trivial
          have hu_mem : u ∈ (Submodule.span ℝ (Set.range b)).map U.subtype := ⟨⟨u, hu⟩, hbu, rfl⟩
          rw [Submodule.map_span] at hu_mem
          refine (Submodule.span_le.mpr ?_) hu_mem
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          rcases i with ⟨_ | k, hk⟩
          · have hb0 : (b i0).1 = (Real.sqrt 2 / 2) • (e₁ + em) := by
              have hne2 : Real.sqrt 2 ≠ 0 := by positivity
              have hsum : e₁ + em = (2 * s2) • (b i0).1 := by simp only [e₁, em]; module
              rw [hsum, smul_smul]
              have h1 : Real.sqrt 2 / 2 * (2 * s2) = 1 := by simp only [s2]; field_simp [hne2]
              rw [h1, one_smul]
            change (b i0).1 ∈ _
            rw [hb0]
            exact Submodule.smul_mem _ _ (Submodule.add_mem _
              (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
          · exact Submodule.subset_span (Or.inr ⟨⟨k, by omega⟩, rfl⟩)
      · intro f hf
        rw [hKW_zero f hf]
        simp
    · -- Case 2: BW v v = 0; hyperbolic complement e₁ and W = {e₁, v}^⊥ positive definite
      obtain ⟨e₁, h11, hv1⟩ := exists_hyperbolic_complement hSymm hnd hv0 hzero
      have h1v : BW e₁ v = 1 := by rw [hSymm.eq]; exact hv1
      let H := Submodule.span ℝ ({e₁, v} : Set W)
      let U := BW.orthogonal H
      have ⟨hcompl, hndU, hdimU, hsigU⟩ := hyperbolic_plane_props hSymm hnd h11 hzero h1v
      have hdimU' : Module.finrank ℝ U + 2 = n := by simpa [U, H, hdimW] using hdimU
      have hsigU' : sigNeg (BW.restrict U).toQuadraticMap + 1 = 1 := by
        simpa [U, H, hsig] using hsigU
      have hU_riem : IsRiemannianMetric (BW.restrict U) :=
        isRiemannianMetric_iff.mpr ⟨hSymm.restrict U, hndU, by omega⟩
      obtain ⟨b, hb⟩ := exists_orthonormal_basis_of_isRiemannianMetric hU_riem
      let eMid : Fin (n - 2) → W := fun i ↦ (b ⟨i.1, by omega⟩).1
      refine ⟨e₁, v, eMid, h11, hzero, h1v, ?_, ?_, ?_, ?_⟩
      · intro i
        have hmem := (b ⟨i.1, by omega⟩).2
        exact ⟨(BW.mem_orthogonal_iff.mp hmem) e₁ (Submodule.subset_span (by simp)),
               (BW.mem_orthogonal_iff.mp hmem) v (Submodule.subset_span (by simp))⟩
      · intro i j
        have h := hb ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
        have hiff : (⟨i.1, by omega⟩ : Fin (Module.finrank ℝ U)) = ⟨j.1, by omega⟩ ↔ i = j := by
          constructor
          · intro h'; exact Fin.ext (by simpa using congrArg Fin.val h')
          · rintro rfl; rfl
        simpa [eMid, hiff] using h
      · rw [eq_top_iff, ← hcompl.sup_eq_top]
        refine sup_le (Submodule.span_mono Set.subset_union_left) ?_
        intro u hu
        have hbu : (⟨u, hu⟩ : U) ∈ Submodule.span ℝ (Set.range b) := by
          rw [b.span_eq]; trivial
        have hu_mem : u ∈ (Submodule.span ℝ (Set.range b)).map U.subtype := ⟨⟨u, hu⟩, hbu, rfl⟩
        rw [Submodule.map_span] at hu_mem
        refine Submodule.span_mono ?_ hu_mem
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact Or.inr ⟨⟨i.1, by omega⟩, rfl⟩
      · intro f hf
        have hfv : f v = 0 := hKv f hf
        have hfe1_U : f e₁ ∈ U := by
          rw [BW.mem_orthogonal_iff]
          intro z hz
          rw [Submodule.mem_span_pair] at hz
          obtain ⟨a, c, rfl⟩ := hz
          have h1 : BW e₁ (f e₁) = 0 := by
            rw [hSymm.eq]; exact isSymm_skew_self hSymm (hskewW f hf) e₁
          have h2 : BW v (f e₁) = 0 := by
            have h := hskewW f hf v e₁; rw [hfv, map_zero, LinearMap.zero_apply, zero_add] at h
            exact h
          simp [map_add, map_smul, h1, h2]
        have hfe1_span : f e₁ ∈ Submodule.span ℝ (Set.range eMid) := by
          have hbu : (⟨f e₁, hfe1_U⟩ : U) ∈ Submodule.span ℝ (Set.range b) := by
            rw [b.span_eq]; trivial
          have hu_mem : f e₁ ∈ (Submodule.span ℝ (Set.range b)).map U.subtype :=
            ⟨⟨f e₁, hfe1_U⟩, hbu, rfl⟩
          rw [Submodule.map_span] at hu_mem
          refine Submodule.span_mono ?_ hu_mem
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          exact ⟨⟨i.1, by omega⟩, rfl⟩
        refine ⟨hfv, hfe1_span, fun i ↦ ?_⟩
        let φ := projNullEnd hSymm hzero h1v hfv (hskewW f hf)
        have hφ0 : φ = 0 := end_eq_zero_of_isNilpotent_of_skew_definite hU_riem.isDefinite
          (projNullEnd_isNilpotent hSymm hzero h1v hfv (hskewW f hf) (hnilpW f hf))
          (projNullEnd_skew hSymm hzero h1v hfv (hskewW f hf))
        have hval : f (eMid i) - BW (f (eMid i)) e₁ • v = 0 :=
          congrArg Subtype.val (LinearMap.congr_fun hφ0 (b ⟨i.1, by omega⟩))
        have hskew_i : BW (f (eMid i)) e₁ = -BW (f e₁) (eMid i) := by
          have h := hskewW f hf (eMid i) e₁
          rw [hSymm.eq (eMid i) (f e₁)] at h
          linarith
        rw [sub_eq_zero.mp hval, hskew_i]
    · -- Case 3: BW v v > 0; U = v^⊥ is Lorentz of dim n - 1
      let U := BW.orthogonal (ℝ ∙ v)
      have ⟨hcompl, hndU, hdimU, hsigU, _⟩ :=
        orth_span_nonnull_props hSymm hnd hpos.ne'
      have hdimU' : Module.finrank ℝ U + 1 = n := by simpa [U, hdimW] using hdimU
      have hU_sig' : sigNeg (BW.restrict U).toQuadraticMap = 1 := by
        simpa [U, hsig] using (hsigU hpos).1
      have hU_lor : IsLorentzMetric (BW.restrict U) :=
        isLorentzMetric_iff.mpr ⟨hSymm.restrict U, hndU, hU_sig'⟩
      have hU_inv : ∀ f ∈ KW, ∀ u ∈ U, f u ∈ U := by
        intro f hf u hu
        rw [BW.mem_orthogonal_iff]
        intro z hz
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
        have h := hskewW f hf u v
        rw [hKv f hf, map_zero, add_zero, hSymm.eq] at h
        simp [map_smul, h]
      let KU : LieSubalgebra ℝ (Module.End ℝ U) := (restrictLieHom KW hU_inv).range
      have hnilpU : ∀ g ∈ KU, IsNilpotent (g : Module.End ℝ U) := by
        rintro _ ⟨f, rfl⟩; exact restrictLieHom_isNilpotent hU_inv (hnilpW f.1 f.2)
      have hskewU : ∀ g ∈ KU, ∀ x y : U,
          BW.restrict U (g x) y + BW.restrict U x (g y) = 0 := by
        rintro _ ⟨f, rfl⟩ x y; exact restrictLieHom_skew hU_inv hskewW f x y
      let v' : W := (Real.sqrt (BW v v))⁻¹ • v
      have hv'v' : BW v' v' = 1 := by
        have hsq : Real.sqrt (BW v v) * Real.sqrt (BW v v) = BW v v := Real.mul_self_sqrt hpos.le
        simp only [v', map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← mul_inv, hsq, inv_mul_cancel₀ hpos.ne']
      have hv'U : ∀ u : U, BW v' u.1 = 0 := fun u ↦ by
        simp only [v', map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [(BW.mem_orthogonal_iff.mp u.2) v (Submodule.mem_span_singleton_self v), mul_zero]
      have hUv' : ∀ u : U, BW u.1 v' = 0 := fun u ↦ by rw [hSymm.eq]; exact hv'U u
      by_cases hn2eq : n = 2
      · -- Subcase n = 2: dim U = 1 (neg def), so KW = ⊥
        subst hn2eq
        have hKU_bot : KU = ⊥ :=
          eq_bot_of_lorentz_finrank_le_one hU_lor (by omega) KU hnilpU hskewU
        have hKW_zero : ∀ f ∈ KW, f = 0 := by
          intro f hf
          have hmem : restrictLieHom KW hU_inv ⟨f, hf⟩ ∈ KU := ⟨⟨f, hf⟩, rfl⟩
          rw [hKU_bot, LieSubalgebra.mem_bot] at hmem
          ext x
          have hx : x ∈ (ℝ ∙ v) ⊔ U := by rw [hcompl.sup_eq_top]; trivial
          obtain ⟨a, ha, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
          have hfu : f u = 0 := congrArg Subtype.val (LinearMap.congr_fun hmem ⟨u, hu⟩)
          simp [map_add, map_smul, hKv f hf, hfu]
        have htotU := sigPos_add_sigNeg_eq (hSymm.restrict U) hndU
        have hU_negdef : (-(BW.restrict U)).toQuadraticMap.PosDef := by
          have hdef : IsDefinite (BW.restrict U) :=
            isDefinite_iff.mpr ⟨hSymm.restrict U, hndU, Or.inr (by omega)⟩
          rcases hdef.posDef_or_negPosDef with hpd | hnd'
          · exfalso
            have hsig0 := (isRiemannianMetric_iff.mp
              ((isRiemannianMetric_iff_posDef (hSymm.restrict U)).mpr hpd)).2.2
            omega
          · exact hnd'
        obtain ⟨bU, hbU⟩ := exists_orthonormal_basis_of_isRiemannianMetric
          ((isRiemannianMetric_iff_posDef (hSymm.restrict U).neg).mpr hU_negdef)
        let u0 : U := bU ⟨0, by omega⟩
        have hu0u0 : BW u0.1 u0.1 = -1 := by
          have := hbU ⟨0, by omega⟩ ⟨0, by omega⟩
          change -(BW u0.1 u0.1) = 1 at this
          linarith
        let s2 : ℝ := (Real.sqrt 2)⁻¹
        have hs2_sq : s2 * s2 = 1 / 2 := by
          simp only [s2]
          have hne : Real.sqrt 2 ≠ 0 := by positivity
          have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          field_simp [hne]; linarith
        let e₁ : W := s2 • (v' + u0.1)
        let em : W := s2 • (v' - u0.1)
        refine ⟨e₁, em, Fin.elim0, ?_, ?_, ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_, ?_⟩
        · simp only [e₁, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
            hv'v', hu0u0, hv'U, hUv']
          ring
        · simp only [em, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
            hv'v', hu0u0, hv'U, hUv']
          ring
        · simp only [e₁, em, map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
            smul_eq_mul, hv'v', hu0u0, hv'U, hUv']
          linear_combination 2 * hs2_sq
        · rw [eq_top_iff, ← hcompl.sup_eq_top]
          refine sup_le ?_ ?_
          · rw [Submodule.span_singleton_le_iff_mem]
            have hne_sq : Real.sqrt (BW v v) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
            have hne2 : Real.sqrt 2 ≠ 0 := by positivity
            have hv'_eq : v' = (Real.sqrt 2 / 2) • (e₁ + em) := by
              have hsum : e₁ + em = (2 * s2) • v' := by simp only [e₁, em]; module
              rw [hsum, smul_smul]
              have h1 : Real.sqrt 2 / 2 * (2 * s2) = 1 := by simp only [s2]; field_simp [hne2]
              rw [h1, one_smul]
            have hv_eq : v = Real.sqrt (BW v v) • v' := by
              simp only [v', smul_smul, mul_inv_cancel₀ hne_sq, one_smul]
            rw [hv_eq, hv'_eq]
            exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.add_mem _
              (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))))
          · intro u hu
            have hbu : (⟨u, hu⟩ : U) ∈ Submodule.span ℝ (Set.range bU) := by
              rw [bU.span_eq]; trivial
            have hrange : Set.range bU = {u0} := by
              ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
              constructor
              · rintro ⟨i, rfl⟩
                have : i = ⟨0, by omega⟩ := Fin.ext (by omega)
                rw [this]
              · rintro rfl; exact ⟨⟨0, by omega⟩, rfl⟩
            rw [hrange, Submodule.mem_span_singleton] at hbu
            obtain ⟨r, hr⟩ := hbu
            have hu_eq : u = r • u0.1 := (congrArg Subtype.val hr).symm
            have hu0_eq : u0.1 = (Real.sqrt 2 / 2) • (e₁ - em) := by
              have hne2 : Real.sqrt 2 ≠ 0 := by positivity
              have hdiff : e₁ - em = (2 * s2) • u0.1 := by simp only [e₁, em]; module
              rw [hdiff, smul_smul]
              have h1 : Real.sqrt 2 / 2 * (2 * s2) = 1 := by simp only [s2]; field_simp [hne2]
              rw [h1, one_smul]
            rw [hu_eq, hu0_eq]
            exact Submodule.smul_mem _ r (Submodule.smul_mem _ _ (Submodule.sub_mem _
              (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))))
        · intro f hf; rw [hKW_zero f hf]; simp
      · -- Subcase n ≥ 3: apply IH to U and prepend v' to eMid
        obtain ⟨e₁U, emU, eMidU, h11U, hmmU, h1mU, horthU, honU, hspanU, hactU⟩ :=
          ih (n - 1) (by omega) (by omega) U (BW.restrict U) hU_lor (by omega) KU hnilpU hskewU
        let eMid : Fin (n - 2) → W := fun i ↦
          if h0 : i.1 = 0 then v' else (eMidU ⟨i.1 - 1, by omega⟩).1
        refine ⟨e₁U.1, emU.1, eMid, h11U, hmmU, h1mU, ?_, ?_, ?_, ?_⟩
        · intro i
          by_cases h0 : i.1 = 0
          · simp [eMid, h0, hUv']
          · simpa [eMid, h0] using horthU ⟨i.1 - 1, by omega⟩
        · intro i j
          by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
          · have hij : i = j := Fin.ext (by omega)
            subst hij
            simp [eMid, hi, hv'v']
          · have hij : i ≠ j := fun h ↦ hj (by rw [← h]; exact hi)
            simp [eMid, hi, hj, hij, hv'U]
          · have hij : i ≠ j := fun h ↦ hi (by rw [h]; exact hj)
            simp [eMid, hi, hj, hij, hUv']
          · have hiff : (⟨i.1 - 1, by omega⟩ : Fin (n - 1 - 2)) =
                ⟨j.1 - 1, by omega⟩ ↔ i = j := by
              constructor
              · intro h'; exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
              · rintro rfl; rfl
            simpa [eMid, hi, hj, hiff] using honU ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
        · rw [eq_top_iff, ← hcompl.sup_eq_top]
          refine sup_le ?_ ?_
          · rw [Submodule.span_singleton_le_iff_mem]
            have hne_sq : Real.sqrt (BW v v) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
            have hv_eq : v = Real.sqrt (BW v v) • eMid ⟨0, by omega⟩ := by
              simp [eMid, v', smul_smul, mul_inv_cancel₀ hne_sq]
            rw [hv_eq]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨⟨0, by omega⟩, rfl⟩))
          · intro u hu
            have hmem : (⟨u, hu⟩ : U) ∈ Submodule.span ℝ ({e₁U, emU} ∪ Set.range eMidU) := by
              rw [hspanU]; trivial
            have hu_mem : u ∈ (Submodule.span ℝ ({e₁U, emU} ∪ Set.range eMidU)).map U.subtype :=
              ⟨⟨u, hu⟩, hmem, rfl⟩
            rw [Submodule.map_span] at hu_mem
            refine Submodule.span_mono ?_ hu_mem
            rintro _ ⟨x, hx, rfl⟩
            rcases hx with (rfl | rfl) | ⟨j, rfl⟩
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr rfl)
            · refine Or.inr ⟨⟨j.1 + 1, by omega⟩, ?_⟩
              simp [eMid]
        · intro f hf
          obtain ⟨hfem, hfe1, hfmid⟩ := hactU _ ⟨⟨f, hf⟩, rfl⟩
          refine ⟨congrArg Subtype.val hfem, ?_, fun i ↦ ?_⟩
          · have hfe1_mem : f e₁U.1 ∈ (Submodule.span ℝ (Set.range eMidU)).map U.subtype :=
              ⟨restrictLieHom KW hU_inv ⟨f, hf⟩ e₁U, hfe1, rfl⟩
            rw [Submodule.map_span] at hfe1_mem
            refine Submodule.span_mono ?_ hfe1_mem
            rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
            exact ⟨⟨j.1 + 1, by omega⟩, by simp [eMid]⟩
          · by_cases h0 : i.1 = 0
            · have hfv' : f v' = 0 := by simp [v', map_smul, hKv f hf]
              have hB0 : BW (f e₁U.1) v' = 0 :=
                hUv' ⟨f e₁U.1, hU_inv f hf e₁U.1 e₁U.2⟩
              simp [eMid, h0, hfv', hB0]
            · simpa [eMid, h0] using congrArg Subtype.val (hfmid ⟨i.1 - 1, by omega⟩)

end LorentzTriangular

/-! ### Section 5: Abelian skew-adjoint orthogonal decomposition into dim $\le 2$ subspaces -/

section AbelianSkewDecomp

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

private theorem exists_eigenvalue_of_isSymm_isRiemannian [FiniteDimensional ℝ W] [Nontrivial W]
    {B : BilinForm ℝ W} (hB : IsRiemannianMetric B) {T : Module.End ℝ W}
    (hT : ∀ x y : W, B (T x) y = B x (T y)) :
    ∃ (μ : ℝ) (v : W), v ≠ 0 ∧ T v = μ • v := by
  let n := Module.finrank ℝ W
  have hn : 0 < n := Module.finrank_pos
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_of_isRiemannianMetric hB
  let e : W ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    b.equivFun.trans (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv
  have he_inner : ∀ x y : W, @inner ℝ _ _ (e x) (e y) = B x y := by
    intro x y
    rw [PiLp.inner_apply]
    have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
    have hy : y = ∑ j, b.repr y j • b j := (b.sum_repr y).symm
    conv_rhs => rw [hx, hy]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hb,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    change b.repr y i * b.repr x i = b.repr y i * b.repr x i
    rfl
  let T' : Module.End ℝ (EuclideanSpace ℝ (Fin n)) := e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap
  have hT'_symm : T'.IsSymmetric := by
    intro x y
    calc @inner ℝ _ _ (T' x) y
        = @inner ℝ _ _ (e (T (e.symm x))) (e (e.symm y)) := by simp [T']
      _ = B (T (e.symm x)) (e.symm y) := he_inner _ _
      _ = B (e.symm x) (T (e.symm y)) := hT _ _
      _ = @inner ℝ _ _ (e (e.symm x)) (e (T (e.symm y))) := (he_inner _ _).symm
      _ = @inner ℝ _ _ x (T' y) := by simp [T']
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let i0 : Fin n := ⟨0, hn⟩
  let u := hT'_symm.eigenvectorBasis hfin i0
  have hu0 : (u : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    (hT'_symm.eigenvectorBasis hfin).toBasis.ne_zero i0
  have heig : T' u = hT'_symm.eigenvalues hfin i0 • (u : EuclideanSpace ℝ (Fin n)) :=
    hT'_symm.apply_eigenvectorBasis hfin i0
  refine ⟨hT'_symm.eigenvalues hfin i0, e.symm u, fun h ↦ hu0 (by simpa using congrArg e h), ?_⟩
  have h1 := congrArg e.symm heig
  simpa [T'] using h1

/-- Simultaneous orthogonal decomposition of an abelian subalgebra of skew-adjoint endomorphisms on
a finite-dimensional definite real space into $1$- and $2$-dimensional invariant subspaces. -/
theorem exists_orthogonal_decomp_dim_le_two_of_abelian_skew [FiniteDimensional ℝ W]
    {B : BilinForm ℝ W} (hB : IsDefinite B)
    (S : LieSubalgebra ℝ (Module.End ℝ W))
    (hAb : ∀ f ∈ S, ∀ g ∈ S, ⁅f, g⁆ = 0)
    (hskew : ∀ f ∈ S, ∀ x y : W, B (f x) y + B x (f y) = 0) :
    ∃ (k : ℕ) (Ls : Fin k → Submodule ℝ W),
      (∀ i, ∀ f ∈ S, ∀ x ∈ Ls i, f x ∈ Ls i) ∧
      (∀ i, 1 ≤ Module.finrank ℝ (Ls i) ∧ Module.finrank ℝ (Ls i) ≤ 2) ∧
      (∀ i j, i ≠ j → ∀ x ∈ Ls i, ∀ y ∈ Ls j, B x y = 0) ∧
      ⨆ i, Ls i = ⊤ := by
  suffices hRiem : ∀ (n : ℕ) (U : Type _) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
      (BU : BilinForm ℝ U), IsRiemannianMetric BU → Module.finrank ℝ U = n →
      ∀ (SU : LieSubalgebra ℝ (Module.End ℝ U)),
        (∀ f ∈ SU, ∀ g ∈ SU, ⁅f, g⁆ = 0) →
        (∀ f ∈ SU, ∀ x y : U, BU (f x) y + BU x (f y) = 0) →
        ∃ (k : ℕ) (Ls : Fin k → Submodule ℝ U),
          (∀ i, ∀ f ∈ SU, ∀ x ∈ Ls i, f x ∈ Ls i) ∧
          (∀ i, 1 ≤ Module.finrank ℝ (Ls i) ∧ Module.finrank ℝ (Ls i) ≤ 2) ∧
          (∀ i j, i ≠ j → ∀ x ∈ Ls i, ∀ y ∈ Ls j, BU x y = 0) ∧
          ⨆ i, Ls i = ⊤ by
    obtain ⟨hSymm, _, _⟩ := isDefinite_iff.mp hB
    rcases hB.posDef_or_negPosDef with hpd | hnd
    · exact hRiem (Module.finrank ℝ W) W B ((isRiemannianMetric_iff_posDef hSymm).mpr hpd) rfl S
        hAb hskew
    · obtain ⟨k, Ls, hinv, hdim, horth, hsup⟩ := hRiem (Module.finrank ℝ W) W (-B)
        ((isRiemannianMetric_iff_posDef hSymm.neg).mpr hnd) rfl S hAb (fun f hf x y ↦ by
          have := hskew f hf x y; change -(B (f x) y) + -(B x (f y)) = 0; linarith)
      exact ⟨k, Ls, hinv, hdim, fun i j hij x hx y hy ↦ by
        have := horth i j hij x hx y hy; change -(B x y) = 0 at this; linarith, hsup⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ _ _ BU hBU hdimU SU hAbU hskewU
    obtain ⟨hSymmU, _, _⟩ := isRiemannianMetric_iff.mp hBU
    by_cases hn0 : n = 0
    · refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      have : Subsingleton U := (Module.finrank_zero_iff (R := ℝ)).mp (by omega)
      exact Subsingleton.elim _ _
    · by_cases hn2 : n ≤ 2
      · refine ⟨1, fun _ ↦ ⊤, fun _ _ _ _ _ ↦ trivial, fun _ ↦ ?_,
          fun i j hij ↦ absurd (Subsingleton.elim i j) hij, by simp⟩
        rw [finrank_top, hdimU]; omega
      · -- n ≥ 3: split along a proper nonzero SU-invariant subspace M
        have hsplit : ∀ M : Submodule ℝ U, M ≠ ⊥ → M ≠ ⊤ →
            (∀ f ∈ SU, ∀ x ∈ M, f x ∈ M) →
            ∃ (k : ℕ) (Ls : Fin k → Submodule ℝ U),
              (∀ i, ∀ f ∈ SU, ∀ x ∈ Ls i, f x ∈ Ls i) ∧
              (∀ i, 1 ≤ Module.finrank ℝ (Ls i) ∧ Module.finrank ℝ (Ls i) ≤ 2) ∧
              (∀ i j, i ≠ j → ∀ x ∈ Ls i, ∀ y ∈ Ls j, BU x y = 0) ∧
              ⨆ i, Ls i = ⊤ := by
          intro M hMbot hMtop hMinv
          let M' := BU.orthogonal M
          have hpd : BU.toQuadraticMap.PosDef := (isRiemannianMetric_iff_posDef hSymmU).mp hBU
          have hM_riem : IsRiemannianMetric (BU.restrict M) :=
            (isRiemannianMetric_iff_posDef (hSymmU.restrict M)).mpr
              fun x hx ↦ hpd x.1 (by simpa using hx)
          have hM'_riem : IsRiemannianMetric (BU.restrict M') :=
            (isRiemannianMetric_iff_posDef (hSymmU.restrict M')).mpr
              fun x hx ↦ hpd x.1 (by simpa using hx)
          have hndM : (BU.restrict M).Nondegenerate := (isRiemannianMetric_iff.mp hM_riem).2.1
          have hcompl : IsCompl M M' :=
            BU.isCompl_orthogonal_of_restrict_nondegenerate hSymmU.isRefl hndM
          have hM'inv : ∀ f ∈ SU, ∀ x ∈ M', f x ∈ M' := by
            intro f hf x hx
            rw [BU.mem_orthogonal_iff]
            intro y hy
            have h := hskewU f hf y x
            have h1 : BU (f y) x = 0 := (BU.mem_orthogonal_iff.mp hx) (f y) (hMinv f hf y hy)
            linarith
          have hdim_sum : Module.finrank ℝ M + Module.finrank ℝ M' = n := by
            have := Submodule.finrank_sup_add_finrank_inf_eq M M'
            rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
              hdimU] at this
            exact this.symm
          have hMpos : 0 < Module.finrank ℝ M := by
            by_contra h0; exact hMbot (Submodule.finrank_eq_zero.mp (by omega))
          have hM'pos : 0 < Module.finrank ℝ M' := by
            by_contra h0
            have hM'bot : M' = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
            apply hMtop
            have := hcompl.sup_eq_top
            rwa [hM'bot, sup_bot_eq] at this
          let SM := (restrictLieHom SU hMinv).range
          let SM' := (restrictLieHom SU hM'inv).range
          have hAbM : ∀ f ∈ SM, ∀ g ∈ SM, ⁅f, g⁆ = 0 := by
            rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
            exact ((restrictLieHom SU hMinv).map_lie f g).symm.trans
              (by rw [show ⁅f, g⁆ = 0 from Subtype.ext (hAbU f.1 f.2 g.1 g.2), map_zero])
          have hAbM' : ∀ f ∈ SM', ∀ g ∈ SM', ⁅f, g⁆ = 0 := by
            rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
            exact ((restrictLieHom SU hM'inv).map_lie f g).symm.trans
              (by rw [show ⁅f, g⁆ = 0 from Subtype.ext (hAbU f.1 f.2 g.1 g.2), map_zero])
          obtain ⟨k1, L1, hinv1, hdim1, horth1, hsup1⟩ :=
            ih (Module.finrank ℝ M) (by omega) M (BU.restrict M) hM_riem rfl SM hAbM
              (by rintro _ ⟨f, rfl⟩ x y; exact restrictLieHom_skew hMinv hskewU f x y)
          obtain ⟨k2, L2, hinv2, hdim2, horth2, hsup2⟩ :=
            ih (Module.finrank ℝ M') (by omega) M' (BU.restrict M') hM'_riem rfl SM' hAbM'
              (by rintro _ ⟨f, rfl⟩ x y; exact restrictLieHom_skew hM'inv hskewU f x y)
          let Ls : Fin (k1 + k2) → Submodule ℝ U :=
            Fin.addCases (fun i ↦ (L1 i).map M.subtype) (fun j ↦ (L2 j).map M'.subtype)
          refine ⟨k1 + k2, Ls, ?_, ?_, ?_, ?_⟩
          · intro idx f hf x hx
            refine Fin.addCases (motive := fun idx ↦ ∀ x ∈ Ls idx, f x ∈ Ls idx) ?_ ?_ idx x hx
            · intro i x hx
              simp only [Ls, Fin.addCases_left, Submodule.mem_map] at hx ⊢
              obtain ⟨y, hy, rfl⟩ := hx
              exact ⟨restrictLieHom SU hMinv ⟨f, hf⟩ y, hinv1 i _ ⟨⟨f, hf⟩, rfl⟩ y hy, rfl⟩
            · intro j x hx
              simp only [Ls, Fin.addCases_right, Submodule.mem_map] at hx ⊢
              obtain ⟨y, hy, rfl⟩ := hx
              exact ⟨restrictLieHom SU hM'inv ⟨f, hf⟩ y, hinv2 j _ ⟨⟨f, hf⟩, rfl⟩ y hy, rfl⟩
          · intro idx
            refine Fin.addCases
              (motive := fun idx ↦ 1 ≤ Module.finrank ℝ (Ls idx) ∧ Module.finrank ℝ (Ls idx) ≤ 2)
              ?_ ?_ idx
            · intro i
              have heq : Ls (Fin.castAdd k2 i) = (L1 i).map M.subtype := by
                simp only [Ls, Fin.addCases_left]
              rw [heq, Submodule.finrank_map_subtype_eq]
              exact hdim1 i
            · intro j
              have heq : Ls (Fin.natAdd k1 j) = (L2 j).map M'.subtype := by
                simp only [Ls, Fin.addCases_right]
              rw [heq, Submodule.finrank_map_subtype_eq]
              exact hdim2 j
          · intro idx1 idx2 hne x hx y hy
            refine Fin.addCases (motive := fun idx1 ↦ idx1 ≠ idx2 → ∀ x ∈ Ls idx1, ∀ y ∈ Ls idx2,
              BU x y = 0) ?_ ?_ idx1 hne x hx y hy
            · intro i1 hne x hx y hy
              refine Fin.addCases (motive := fun idx2 ↦ Fin.castAdd k2 i1 ≠ idx2 →
                ∀ y ∈ Ls idx2, BU x y = 0) ?_ ?_ idx2 hne y hy
              · intro i2 hne' y hy
                simp only [Ls, Fin.addCases_left, Submodule.mem_map] at hx hy
                obtain ⟨x', hx', rfl⟩ := hx
                obtain ⟨y', hy', rfl⟩ := hy
                exact horth1 i1 i2 (fun h ↦ hne' (by rw [h])) x' hx' y' hy'
              · intro j2 _ y hy
                simp only [Ls, Fin.addCases_left, Fin.addCases_right, Submodule.mem_map] at hx hy
                obtain ⟨x', _, rfl⟩ := hx
                obtain ⟨y', _, rfl⟩ := hy
                exact (BU.mem_orthogonal_iff.mp y'.2) x'.1 x'.2
            · intro j1 hne x hx y hy
              refine Fin.addCases (motive := fun idx2 ↦ Fin.natAdd k1 j1 ≠ idx2 →
                ∀ y ∈ Ls idx2, BU x y = 0) ?_ ?_ idx2 hne y hy
              · intro i2 _ y hy
                simp only [Ls, Fin.addCases_left, Fin.addCases_right, Submodule.mem_map] at hx hy
                obtain ⟨x', _, rfl⟩ := hx
                obtain ⟨y', _, rfl⟩ := hy
                rw [hSymmU.eq]
                exact (BU.mem_orthogonal_iff.mp x'.2) y'.1 y'.2
              · intro j2 hne' y hy
                simp only [Ls, Fin.addCases_right, Submodule.mem_map] at hx hy
                obtain ⟨x', hx', rfl⟩ := hx
                obtain ⟨y', hy', rfl⟩ := hy
                exact horth2 j1 j2 (fun h ↦ hne' (by rw [h])) x' hx' y' hy'
          · rw [eq_top_iff, ← hcompl.sup_eq_top]
            refine sup_le ?_ ?_
            · intro x hx
              have hmem : (⟨x, hx⟩ : M) ∈ ⨆ i, L1 i := by rw [hsup1]; trivial
              have hmap : x ∈ (⨆ i, L1 i).map M.subtype := ⟨⟨x, hx⟩, hmem, rfl⟩
              rw [Submodule.map_iSup] at hmap
              have hle : (⨆ i, (L1 i).map M.subtype) ≤ ⨆ idx, Ls idx :=
                iSup_le fun i ↦ le_iSup_of_le (Fin.castAdd k2 i) (by simp [Ls])
              exact hle hmap
            · intro x hx
              have hmem : (⟨x, hx⟩ : M') ∈ ⨆ j, L2 j := by rw [hsup2]; trivial
              have hmap : x ∈ (⨆ j, L2 j).map M'.subtype := ⟨⟨x, hx⟩, hmem, rfl⟩
              rw [Submodule.map_iSup] at hmap
              have hle : (⨆ j, (L2 j).map M'.subtype) ≤ ⨆ idx, Ls idx :=
                iSup_le fun j ↦ le_iSup_of_le (Fin.natAdd k1 j) (by simp [Ls])
              exact hle hmap
        have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
        have hcomm : ∀ f ∈ SU, ∀ g ∈ SU, f * g = g * f := fun f hf g hg ↦
          sub_eq_zero.mp (hAbU f hf g hg)
        by_cases htriv : ∀ f ∈ SU, f = 0
        · obtain ⟨v, hv⟩ := exists_ne (0 : U)
          apply hsplit (ℝ ∙ v)
          · intro h; exact hv ((Submodule.mem_bot ℝ).mp (h ▸ Submodule.mem_span_singleton_self v))
          · intro h
            have h1 := finrank_span_singleton (K := ℝ) hv
            rw [h, finrank_top, hdimU] at h1; omega
          · intro f hf x _; rw [htriv f hf]; simp
        · push Not at htriv
          obtain ⟨f, hf, hf0⟩ := htriv
          have hff_symm : ∀ x y : U, BU ((f * f) x) y = BU x ((f * f) y) := fun x y ↦ by
            have h1 := hskewU f hf (f x) y
            have h2 := hskewU f hf x (f y)
            change BU (f (f x)) y = BU x (f (f y))
            linarith
          obtain ⟨μ, v, hv0, hfv⟩ := exists_eigenvalue_of_isSymm_isRiemannian hBU hff_symm
          let Eμ := LinearMap.ker (f * f - μ • 1)
          have hEμ_bot : Eμ ≠ ⊥ := by
            intro h
            have hv_mem : v ∈ Eμ := by simp [Eμ, hfv]
            rw [h] at hv_mem
            exact hv0 ((Submodule.mem_bot ℝ).mp hv_mem)
          have hEμ_inv : ∀ g ∈ SU, ∀ x ∈ Eμ, g x ∈ Eμ := by
            intro g hg x hx
            simp only [Eμ, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
              one_apply_eq_self, sub_eq_zero] at hx ⊢
            have hc : (f * f) * g = g * (f * f) := by
              rw [mul_assoc, hcomm f hf g hg, ← mul_assoc, hcomm f hf g hg, mul_assoc]
            change ((f * f) * g) x = μ • g x
            rw [hc, mul_apply_eq_comp, hx, map_smul]
          by_cases hEμ_top : Eμ = ⊤
          · -- f * f = μ • 1 on all of U, with μ < 0
            have hff_eq : f * f = μ • 1 := by
              ext x
              have hx : x ∈ Eμ := by rw [hEμ_top]; trivial
              simpa [Eμ, sub_eq_zero] using hx
            have hμ_neg : μ < 0 := by
              have hne : ∃ x : U, f x ≠ 0 := by
                by_contra hall; push Not at hall; exact hf0 (LinearMap.ext hall)
              obtain ⟨x, hfx⟩ := hne
              have hx0 : x ≠ 0 := fun h ↦ hfx (by simp [h])
              have hpd : BU.toQuadraticMap.PosDef := (isRiemannianMetric_iff_posDef hSymmU).mp hBU
              have h1 : 0 < BU (f x) (f x) := hpd (f x) hfx
              have h2 : 0 < BU x x := hpd x hx0
              have h3 := hskewU f hf x (f x)
              have h4 : f (f x) = μ • x := by
                simpa using LinearMap.congr_fun hff_eq x
              rw [h4, map_smul, smul_eq_mul] at h3
              nlinarith
            let c : ℝ := (Real.sqrt (-μ))⁻¹
            let J : Module.End ℝ U := c • f
            have hJJ : J * J = -1 := by
              have hsq : Real.sqrt (-μ) * Real.sqrt (-μ) = -μ := Real.mul_self_sqrt (by linarith)
              ext x
              simp only [J, smul_mul_assoc, mul_smul_comm, smul_smul, hff_eq, LinearMap.smul_apply,
                LinearMap.neg_apply, one_apply_eq_self]
              have hc2 : c * (c * μ) = -1 := by
                have hne : -μ ≠ 0 := by linarith
                simp only [c]
                rw [← mul_assoc, ← mul_inv, hsq]
                calc (-μ)⁻¹ * μ = -((-μ)⁻¹ * (-μ)) := by ring
                  _ = -1 := by rw [inv_mul_cancel₀ hne]
              rw [hc2, neg_one_smul]
            have hJ_skew : ∀ x y : U, BU (J x) y + BU x (J y) = 0 := fun x y ↦ by
              simp only [J, LinearMap.smul_apply, map_smul, smul_eq_mul]
              have := hskewU f hf x y; linear_combination c * this
            have hJ_comm : ∀ g ∈ SU, J * g = g * J := fun g hg ↦ by
              simp [J, hcomm f hf g hg]
            by_cases hprop : ∀ g ∈ SU, ∃ r : ℝ, J * g = r • 1
            · -- Every g ∈ SU is a scalar multiple of J; span {v, J v} is SU-invariant of dim ≤ 2
              let L := Submodule.span ℝ ({v, J v} : Set U)
              apply hsplit L
              · intro h
                exact hv0 ((Submodule.mem_bot ℝ).mp (h ▸ Submodule.subset_span (by simp)))
              · intro h
                have hle : Module.finrank ℝ L ≤ 2 := by
                  classical
                  have h1 : Module.finrank ℝ L ≤ ({v, J v} : Set U).toFinset.card :=
                    finrank_span_le_card ({v, J v} : Set U)
                  have h2 : ({v, J v} : Set U).toFinset.card ≤ 2 := by
                    simp only [Set.toFinset_insert, Set.toFinset_singleton]
                    exact (Finset.card_insert_le _ _).trans (by simp)
                  exact h1.trans h2
                rw [h, finrank_top, hdimU] at hle; omega
              · intro g hg x hx
                obtain ⟨r, hr⟩ := hprop g hg
                have hg_eq : g = (-r) • J := by
                  have h1 : (-J) * (J * g) = (-J) * (r • 1) := congrArg ((-J) * ·) hr
                  rw [← mul_assoc, neg_mul, hJJ, neg_neg, one_mul, mul_smul_comm, mul_one,
                    smul_neg, ← neg_smul] at h1
                  exact h1
                rw [hg_eq]
                refine Submodule.smul_mem _ (-r) ?_
                refine Submodule.span_induction ?_ (by simp)
                  (fun a b _ _ ha hb ↦ by rw [map_add]; exact L.add_mem ha hb)
                  (fun s a _ ha ↦ by rw [map_smul]; exact L.smul_mem s ha) hx
                rintro _ (rfl | rfl)
                · exact Submodule.subset_span (by simp)
                · have hJv : J (J v) = -v := by simpa using LinearMap.congr_fun hJJ v
                  rw [hJv]
                  exact L.neg_mem (Submodule.subset_span (by simp))
            · -- Some g ∈ SU has non-scalar symmetric operator J * g
              push Not at hprop
              obtain ⟨g, hg, hgn⟩ := hprop
              have hJg_symm : ∀ x y : U, BU ((J * g) x) y = BU x ((J * g) y) := fun x y ↦ by
                have h1 := hJ_skew (g x) y
                have h2 := hskewU g hg x (J y)
                have h3 : g (J y) = J (g y) := by
                  simpa using (LinearMap.congr_fun (hJ_comm g hg) y).symm
                change BU (J (g x)) y = BU x (J (g y))
                rw [h3] at h2; linarith
              obtain ⟨r, w, hw0, hgw⟩ := exists_eigenvalue_of_isSymm_isRiemannian hBU hJg_symm
              let Er := LinearMap.ker (J * g - r • 1)
              apply hsplit Er
              · intro h
                have hw_mem : w ∈ Er := by simp [Er, hgw]
                rw [h] at hw_mem
                exact hw0 ((Submodule.mem_bot ℝ).mp hw_mem)
              · intro h
                apply hgn r
                ext x
                have hx : x ∈ Er := by rw [h]; trivial
                simpa [Er, sub_eq_zero] using hx
              · intro hS hhS x hx
                simp only [Er, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
                  one_apply_eq_self, sub_eq_zero] at hx ⊢
                have hc : (J * g) * hS = hS * (J * g) := by
                  rw [mul_assoc, hcomm g hg hS hhS, ← mul_assoc, hJ_comm hS hhS, mul_assoc]
                change ((J * g) * hS) x = r • hS x
                rw [hc, mul_apply_eq_comp, hx, map_smul]
          · exact hsplit Eμ hEμ_bot hEμ_top hEμ_inv

end AbelianSkewDecomp

end Papers.arxiv_2307_07937
