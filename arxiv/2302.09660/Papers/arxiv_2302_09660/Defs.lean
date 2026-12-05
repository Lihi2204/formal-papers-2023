module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilham Ait Brik, Mohamed Boucetta, "On the
   Existence and Properties of Left Invariant $k$-Symplectic Structures on Lie Groups with
   Bi-Invariant Pseudo-Riemannian Metric", arXiv:2302.09660 (v1),
   https://arxiv.org/abs/2302.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Cochain
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.Algebra.Lie.Cochain
public import TauCeti.Algebra.Lie.InvariantForm.Basic
public import TauCeti.Algebra.Lie.Whitehead

/-!
# Algebraic Foundations of $k$-Symplectic and Quadratic Lie Algebras

This module formalizes the core algebraic definitions, scalar second Lie algebra cohomology,
quotient-dual isomorphism, characteristic subalgebra decomposition, and skew-symmetric derivation
correspondence from Section 2 of Ait Brik and Boucetta (`arXiv:2302.09660v1`).

## Main declarations

* `Papers.arxiv_2302_09660.IsLieTwoCocycle`: alternating bilinear forms satisfying the scalar
  Chevalley--Eilenberg 2-cocycle identity.
* `Papers.arxiv_2302_09660.SecondCohomology`: scalar second Lie algebra cohomology $H^2(L)$
  constructed from `LieModule.Cohomology.twoCocycle` modulo `LieModule.Cohomology.d₁₂` coboundaries.
* `Papers.arxiv_2302_09660.SymplecticStructure`,
  `Papers.arxiv_2302_09660.KSymplecticStructure`: symplectic and $k$-symplectic structures on a
  real Lie algebra, together with the quotient-dual isomorphism $\Theta$ (`thetaEquiv`) and
  characteristic subalgebra direct-sum splitting
  $\mathfrak{h} = \bigoplus_{\alpha} \mathfrak{h}^\alpha$ (`charSubspace`,
  `iSupIndep_charSubspace`).
* `Papers.arxiv_2302_09660.IsQuadraticLieForm`,
  `Papers.arxiv_2302_09660.skewDerivations`,
  `Papers.arxiv_2302_09660.secondCohomologyEquivSkewDerivationsQuot`: quadratic (ad-invariant
  symmetric nondegenerate) metrics on Lie algebras, skew-symmetric derivations, and the isomorphism
  $H^2(\mathfrak{g}) \simeq (\mathrm{Der}(\mathfrak{g}) \cap \mathfrak{so}(\mathfrak{g})) /
  \mathrm{ad}(\mathfrak{g})$.

## Source correspondence

* Section 2 definitions of $k$-symplectic and symplectic Lie algebras (`main.tex:276-285`).
* Quadratic Lie algebras and class $(a)$ Killing form (`\eqref{quadratic}`, `main.tex:308-320`).
* Quotient-dual isomorphism $\Theta$, direct sum $\bigoplus_\alpha \mathfrak{h}^\alpha$,
  skew-symmetric derivation correspondence, and cohomology isomorphism `\eqref{ad}`
  (`main.tex:363-381`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09660

open LieAlgebra Module

/-! ### Scalar 2-cocycles and second Lie algebra cohomology -/

section Cohomology

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- A bilinear form `θ` on a Lie algebra `L` is a scalar Lie 2-cocycle when it is alternating and
satisfies the cyclic cocycle identity `θ ⁅u, v⁆ w + θ ⁅v, w⁆ u + θ ⁅w, u⁆ v = 0`. -/
structure IsLieTwoCocycle (θ : LinearMap.BilinForm K L) : Prop where
  /-- Alternation `θ u u = 0` for all `u`. -/
  isAlt : θ.IsAlt
  /-- Cyclic Chevalley--Eilenberg 2-cocycle identity. -/
  cocycle_cyclic : ∀ u v w : L, θ ⁅u, v⁆ w + θ ⁅v, w⁆ u + θ ⁅w, u⁆ v = 0

lemma IsLieTwoCocycle.apply_self {θ : LinearMap.BilinForm K L} (hθ : IsLieTwoCocycle θ) (u : L) :
    θ u u = 0 :=
  hθ.isAlt u

lemma IsLieTwoCocycle.skew {θ : LinearMap.BilinForm K L} (hθ : IsLieTwoCocycle θ) (u v : L) :
    θ u v = -θ v u := by
  have h := hθ.isAlt (u + v)
  simp only [map_add, LinearMap.add_apply, hθ.isAlt u, hθ.isAlt v, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Exact scalar 2-cocycle `-dξ` associated to a linear functional `ξ : Dual K L`, defined by
`(u, v) ↦ -ξ ⁅u, v⁆`. -/
def exactBilinForm (ξ : Module.Dual K L) : LinearMap.BilinForm K L where
  toFun u :=
    { toFun v := -ξ ⁅u, v⁆
      map_add' v₁ v₂ := by simp [lie_add]; abel
      map_smul' c v := by simp [lie_smul] }
  map_add' u₁ u₂ := by ext v; simp [add_lie]; abel
  map_smul' c u := by ext v; simp [smul_lie]

@[simp]
lemma exactBilinForm_apply (ξ : Module.Dual K L) (u v : L) :
    exactBilinForm ξ u v = -ξ ⁅u, v⁆ := (rfl)

/-- Every exact bilinear form `(u, v) ↦ -ξ ⁅u, v⁆` is a scalar Lie 2-cocycle. -/
theorem isLieTwoCocycle_exactBilinForm (ξ : Module.Dual K L) :
    IsLieTwoCocycle (exactBilinForm ξ) where
  isAlt u := by simp
  cocycle_cyclic u v w := by
    simp only [exactBilinForm_apply]
    have hjac : ⁅⁅u, v⁆, w⁆ + ⁅⁅v, w⁆, u⁆ + ⁅⁅w, u⁆, v⁆ = 0 := by
      have h1 := leibniz_lie u v w
      have h2 : ⁅u, ⁅v, w⁆⁆ = -⁅⁅v, w⁆, u⁆ := (lie_skew _ _).symm
      have h3 : ⁅v, ⁅u, w⁆⁆ = ⁅⁅w, u⁆, v⁆ := by
        rw [← lie_skew u w, lie_neg, ← lie_skew ⁅w, u⁆ v]
      rw [h2, h3] at h1
      symm at h1
      rw [← add_eq_zero_iff_eq_neg] at h1
      abel_nf at h1 ⊢
      exact h1
    have hξ := congrArg (fun z ↦ -ξ z) hjac
    simp only [map_add, map_zero, neg_zero] at hξ
    abel_nf at hξ ⊢
    exact hξ

/-- Wedge product `α ∧ β` of two linear functionals on `L`, evaluated as
`α u * β v - α v * β u`. -/
def wedgeDual (α β : Module.Dual K L) : LinearMap.BilinForm K L where
  toFun u :=
    { toFun v := α u * β v - α v * β u
      map_add' v₁ v₂ := by simp [mul_add, add_mul]; ring
      map_smul' c v := by simp [smul_eq_mul]; ring }
  map_add' u₁ u₂ := by ext v; simp [add_mul, mul_add]; ring
  map_smul' c u := by ext v; simp [smul_eq_mul]; ring

@[simp]
lemma wedgeDual_apply (α β : Module.Dual K L) (u v : L) :
    wedgeDual α β u v = α u * β v - α v * β u := (rfl)

lemma isAlt_wedgeDual (α β : Module.Dual K L) : (wedgeDual α β).IsAlt :=
  fun u ↦ sub_self (α u * β u)

variable (K L) in
/-- Scalar 1-cochains on `L` with values in the trivial `L`-module `K`. -/
abbrev ScalarOneCochain := LieModule.Cohomology.oneCochain K L (TrivialLieModule K L K)

variable (K L) in
/-- Scalar 2-cochains on `L` with values in the trivial `L`-module `K`. -/
abbrev ScalarTwoCochain := LieModule.Cohomology.twoCochain K L (TrivialLieModule K L K)

variable (K L) in
/-- Scalar 2-cocycles on `L` with values in the trivial `L`-module `K`. -/
abbrev ScalarTwoCocycle := LieModule.Cohomology.twoCocycle K L (TrivialLieModule K L K)

variable (K L) in
/-- The degree-1 coboundary operator restricted to scalar 2-cocycles. -/
def scalarD₁₂Cocycle : ScalarOneCochain K L →ₗ[K] ScalarTwoCocycle K L :=
  (LieModule.Cohomology.d₁₂ K L (TrivialLieModule K L K)).codRestrict (ScalarTwoCocycle K L)
    fun f ↦ LieModule.Cohomology.range_d₁₂_le_twoCocycle ⟨f, rfl⟩

@[simp]
lemma coe_scalarD₁₂Cocycle (f : ScalarOneCochain K L) :
    (scalarD₁₂Cocycle K L f : ScalarTwoCochain K L) =
      LieModule.Cohomology.d₁₂ K L (TrivialLieModule K L K) f := (rfl)

variable (K L) in
/-- Submodule of scalar 2-coboundaries inside scalar 2-cocycles. -/
def scalarTwoCoboundary : Submodule K (ScalarTwoCocycle K L) :=
  LinearMap.range (scalarD₁₂Cocycle K L)

@[simp]
lemma mem_scalarTwoCoboundary_iff {c : ScalarTwoCocycle K L} :
    c ∈ scalarTwoCoboundary K L ↔ ∃ f : ScalarOneCochain K L, scalarD₁₂Cocycle K L f = c :=
  Iff.rfl

variable (K L) in
/-- Second scalar Lie algebra cohomology $H^2(L) = Z^2(L, K) / B^2(L, K)$. -/
abbrev SecondCohomology := ScalarTwoCocycle K L ⧸ scalarTwoCoboundary K L

variable (K L) in
/-- Canonical quotient projection from scalar 2-cocycles to `SecondCohomology K L`. -/
def secondCohomologyMk : ScalarTwoCocycle K L →ₗ[K] SecondCohomology K L :=
  (scalarTwoCoboundary K L).mkQ

@[simp]
lemma secondCohomologyMk_apply (c : ScalarTwoCocycle K L) :
    secondCohomologyMk K L c = Submodule.Quotient.mk c := (rfl)

/-- Convert an alternating bilinear form on `L` into a `ScalarTwoCochain K L`. -/
def toScalarTwoCochain (θ : LinearMap.BilinForm K L) (hAlt : θ.IsAlt) : ScalarTwoCochain K L :=
  ⟨{ toFun u := (TrivialLieModule.equiv K L K).symm.toLinearMap.comp (θ u)
     map_add' u₁ u₂ := by ext v; simp
     map_smul' c u := by
       ext v
       change (TrivialLieModule.equiv K L K).symm (θ (c • u) v) =
         c • (TrivialLieModule.equiv K L K).symm (θ u v)
       rw [map_smul, LinearMap.smul_apply, map_smul] },
    fun x ↦ by
      change (TrivialLieModule.equiv K L K).symm (θ x x) = 0
      rw [hAlt x, map_zero]⟩

@[simp]
lemma toScalarTwoCochain_apply (θ : LinearMap.BilinForm K L) (hAlt : θ.IsAlt) (u v : L) :
    TrivialLieModule.equiv K L K (toScalarTwoCochain θ hAlt u v) = θ u v := by
  change TrivialLieModule.equiv K L K ((TrivialLieModule.equiv K L K).symm (θ u v)) = θ u v
  exact LinearEquiv.apply_symm_apply _ _

/-- Bundle a bilinear form satisfying `IsLieTwoCocycle` into `ScalarTwoCocycle K L`. -/
def IsLieTwoCocycle.toScalarTwoCocycle {θ : LinearMap.BilinForm K L} (hθ : IsLieTwoCocycle θ) :
    ScalarTwoCocycle K L :=
  ⟨toScalarTwoCochain θ hθ.isAlt, by
    rw [LieModule.Cohomology.mem_twoCocycle_iff_of_trivial]
    intro x y z
    apply (TrivialLieModule.equiv K L K).injective
    simp only [map_add, toScalarTwoCochain_apply]
    have hcyc := hθ.cocycle_cyclic x y z
    have h1 : θ x ⁅y, z⁆ = -θ ⁅y, z⁆ x := hθ.skew x ⁅y, z⁆
    have h2 : θ y ⁅x, z⁆ = θ ⁅z, x⁆ y := by
      rw [hθ.skew y ⁅x, z⁆, ← lie_skew z x, map_neg, LinearMap.neg_apply]
    rw [h1, h2]
    linear_combination -hcyc⟩

@[simp]
lemma toScalarTwoCocycle_apply {θ : LinearMap.BilinForm K L} (hθ : IsLieTwoCocycle θ) (u v : L) :
    TrivialLieModule.equiv K L K (hθ.toScalarTwoCocycle.1 u v) = θ u v :=
  toScalarTwoCochain_apply θ hθ.isAlt u v

/-- Extract a bilinear form satisfying `IsLieTwoCocycle` from a `ScalarTwoCocycle K L`. -/
def bilinearOfScalarTwoCocycle (c : ScalarTwoCocycle K L) : LinearMap.BilinForm K L where
  toFun u := (TrivialLieModule.equiv K L K).toLinearMap.comp (c.1 u)
  map_add' u₁ u₂ := by ext v; simp
  map_smul' r u := by ext v; simp

@[simp]
lemma bilinearOfScalarTwoCocycle_apply (c : ScalarTwoCocycle K L) (u v : L) :
    bilinearOfScalarTwoCocycle c u v = TrivialLieModule.equiv K L K (c.1 u v) := (rfl)

/-- Every `ScalarTwoCocycle K L` yields a bilinear form satisfying `IsLieTwoCocycle`. -/
theorem isLieTwoCocycle_bilinearOfScalarTwoCocycle (c : ScalarTwoCocycle K L) :
    IsLieTwoCocycle (bilinearOfScalarTwoCocycle c) where
  isAlt u := by simp
  cocycle_cyclic u v w := by
    have hc := (LieModule.Cohomology.mem_twoCocycle_iff_of_trivial K L
      (TrivialLieModule K L K) c.1).mp c.2 u v w
    have hc' := congrArg (TrivialLieModule.equiv K L K) hc
    simp only [map_add] at hc'
    have h1 : TrivialLieModule.equiv K L K (c.1 u ⁅v, w⁆) =
        -bilinearOfScalarTwoCocycle c ⁅v, w⁆ u := by
      rw [← LieModule.Cohomology.twoCochain_skew c.1 ⁅v, w⁆ u, map_neg]
      rfl
    have h2 : TrivialLieModule.equiv K L K (c.1 v ⁅u, w⁆) =
        bilinearOfScalarTwoCocycle c ⁅w, u⁆ v := by
      rw [← lie_skew u w, LinearMap.map_neg, map_neg,
        ← LieModule.Cohomology.twoCochain_skew c.1 ⁅w, u⁆ v, map_neg, neg_neg]
      rfl
    simp only [bilinearOfScalarTwoCocycle_apply] at h1 h2 ⊢
    linear_combination -hc' + h1 - h2

/-- Cohomology class `[θ] ∈ H²(L)` of a bilinear form satisfying `IsLieTwoCocycle`. -/
def IsLieTwoCocycle.cohomologyClass {θ : LinearMap.BilinForm K L} (hθ : IsLieTwoCocycle θ) :
    SecondCohomology K L :=
  secondCohomologyMk K L hθ.toScalarTwoCocycle

@[simp]
lemma IsLieTwoCocycle.cohomologyClass_eq_mk {θ : LinearMap.BilinForm K L}
    (hθ : IsLieTwoCocycle θ) :
    hθ.cohomologyClass = Submodule.Quotient.mk hθ.toScalarTwoCocycle := (rfl)

/-- A scalar 2-cocycle represents zero in `SecondCohomology K L` if and only if it equals
`(u, v) ↦ -ξ ⁅u, v⁆` for some linear functional `ξ : Dual K L`. -/
theorem IsLieTwoCocycle.cohomologyClass_eq_zero_iff {θ : LinearMap.BilinForm K L}
    (hθ : IsLieTwoCocycle θ) :
    hθ.cohomologyClass = 0 ↔ ∃ ξ : Module.Dual K L, θ = exactBilinForm ξ := by
  rw [IsLieTwoCocycle.cohomologyClass, secondCohomologyMk, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, scalarTwoCoboundary, LinearMap.mem_range]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨(TrivialLieModule.equiv K L K).toLinearMap.comp f, ?_⟩
    ext u v
    have hfv : (scalarD₁₂Cocycle K L f : ScalarTwoCochain K L) u v =
        hθ.toScalarTwoCocycle.1 u v := by
      rw [hf]
    have hfv' := congrArg (TrivialLieModule.equiv K L K) hfv
    rw [coe_scalarD₁₂Cocycle, LieModule.Cohomology.d₁₂_apply_apply_ofTrivial, map_neg,
      toScalarTwoCocycle_apply] at hfv'
    exact hfv'.symm
  · rintro ⟨ξ, rfl⟩
    let f : ScalarOneCochain K L := (TrivialLieModule.equiv K L K).symm.toLinearMap.comp ξ
    refine ⟨f, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    apply (TrivialLieModule.equiv K L K).injective
    change TrivialLieModule.equiv K L K
        (LieModule.Cohomology.d₁₂ K L (TrivialLieModule K L K) f u v) =
      TrivialLieModule.equiv K L K (hθ.toScalarTwoCocycle.1 u v)
    rw [LieModule.Cohomology.d₁₂_apply_apply_ofTrivial, map_neg, toScalarTwoCocycle_apply]
    simp [f]

end Cohomology

/-- By Whitehead's second lemma, any Lie algebra over a field of characteristic zero with
nondegenerate Killing form has trivial second scalar cohomology $H^2(L) = 0$. -/
instance subsingleton_secondCohomology_of_isKilling {F L : Type*} [Field F] [CharZero F]
    [LieRing L] [LieAlgebra F L] [IsKilling F L] :
    Subsingleton (SecondCohomology F L) := by
  have _ : FiniteDimensional F (TrivialLieModule F L F) :=
    Module.Finite.equiv (TrivialLieModule.equiv F L F).symm
  rw [Submodule.Quotient.subsingleton_iff]
  ext c
  simp only [scalarTwoCoboundary, LinearMap.mem_range, Submodule.mem_top, iff_true]
  obtain ⟨f, hf⟩ := LieModule.Cohomology.exists_d₁₂_eq c
  exact ⟨f, Subtype.ext hf⟩

/-! ### Symplectic and $k$-symplectic Lie algebras -/

/-- A symplectic structure on a real Lie algebra `L` is a nondegenerate scalar 2-cocycle `θ`. -/
structure SymplecticStructure (L : Type*) [LieRing L] [LieAlgebra ℝ L] where
  /-- The underlying bilinear 2-form `θ`. -/
  form : LinearMap.BilinForm ℝ L
  /-- Alternation and 2-cocycle condition `dθ = 0`. -/
  isCocycle : IsLieTwoCocycle form
  /-- Nondegeneracy `ker θ = {0}`. -/
  ker_eq_bot : LinearMap.ker form = ⊥

/-- A $k$-symplectic structure on a real Lie algebra `L` of positive dimension `n * (k + 1)`
consists of a Lie subalgebra `subalg` of dimension `n * k` and a family of `k` scalar 2-cocycles
whose joint kernel vanishes and on which `subalg` is totally isotropic. -/
@[ext]
structure KSymplecticStructure (k : ℕ) (L : Type*) [LieRing L] [LieAlgebra ℝ L] where
  /-- The positive integer multiplicity `n` such that `dim L = n * (k + 1)` and
  `dim subalg = n * k`. -/
  rankFactor : ℕ
  /-- Positivity of `k`. -/
  hk : 0 < k
  /-- Positivity of the multiplicity `n`. -/
  hrankFactor : 0 < rankFactor
  /-- Finite-dimensionality of `L`. -/
  finiteDimensional : FiniteDimensional ℝ L := by infer_instance
  /-- Dimension formula `dim L = n * (k + 1)`. -/
  finrank_eq : Module.finrank ℝ L = rankFactor * (k + 1)
  /-- The isotropic Lie subalgebra `𝔥` of dimension `n * k`. -/
  subalg : LieSubalgebra ℝ L
  /-- Dimension formula `dim 𝔥 = n * k`. -/
  finrank_subalg : Module.finrank ℝ subalg = rankFactor * k
  /-- The family `(θ₁, …, θₖ)` of scalar 2-forms on `L`. -/
  forms : Fin k → LinearMap.BilinForm ℝ L
  /-- Each `θᵢ` is a scalar 2-cocycle of `L`. -/
  isCocycle : ∀ i, IsLieTwoCocycle (forms i)
  /-- Joint nondegeneracy `⋂ᵢ ker θᵢ = {0}`. -/
  iInf_ker_eq_bot : (⨅ i, LinearMap.ker (forms i)) = ⊥
  /-- Total isotropy `θᵢ(𝔥, 𝔥) = 0` for every `i`. -/
  isotropic : ∀ (i : Fin k) {u v : L}, u ∈ subalg → v ∈ subalg → forms i u v = 0

/-- Every 1-symplectic Lie algebra carries an underlying symplectic structure. -/
def KSymplecticStructure.toSymplecticStructure {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (S : KSymplecticStructure 1 L) : SymplecticStructure L where
  form := S.forms 0
  isCocycle := S.isCocycle 0
  ker_eq_bot := by
    have h := S.iInf_ker_eq_bot
    rwa [ciInf_unique] at h

/-- Conversely, a symplectic Lie algebra of positive finite dimension equipped with a Lagrangian
Lie subalgebra (`2 * dim 𝔥 = dim L`) defines a 1-symplectic structure. -/
def SymplecticStructure.toOneSymplectic {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (S : SymplecticStructure L) (h : LieSubalgebra ℝ L)
    (hpos : 0 < Module.finrank ℝ h)
    (hlag : Module.finrank ℝ L = Module.finrank ℝ h * 2)
    (hiso : ∀ {u v : L}, u ∈ h → v ∈ h → S.form u v = 0) :
    KSymplecticStructure 1 L where
  rankFactor := Module.finrank ℝ h
  hk := Nat.zero_lt_one
  hrankFactor := hpos
  finrank_eq := hlag
  subalg := h
  finrank_subalg := (Nat.mul_one _).symm
  forms := fun _ ↦ S.form
  isCocycle := fun _ ↦ S.isCocycle
  iInf_ker_eq_bot := by simp [S.ker_eq_bot]
  isotropic := fun _ _ _ hu hv ↦ hiso hu hv

/-- Transport a $k$-symplectic structure along a Lie algebra isomorphism `e : L ≃ₗ⁅ℝ⁆ L'`. -/
def KSymplecticStructure.map {k : ℕ} {L L' : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing L'] [LieAlgebra ℝ L'] (S : KSymplecticStructure k L) (e : L ≃ₗ⁅ℝ⁆ L') :
    KSymplecticStructure k L' where
  rankFactor := S.rankFactor
  hk := S.hk
  hrankFactor := S.hrankFactor
  finiteDimensional :=
    let _ := S.finiteDimensional
    Module.Finite.equiv e.toLinearEquiv
  finrank_eq := by
    let _ := S.finiteDimensional
    rw [← e.toLinearEquiv.finrank_eq, S.finrank_eq]
  subalg := S.subalg.map e.toLieHom
  finrank_subalg := by
    let _ := S.finiteDimensional
    have heq : (S.subalg.map e.toLieHom).toSubmodule =
        S.subalg.toSubmodule.map e.toLinearEquiv.toLinearMap := by
      ext x
      exact Iff.rfl
    change Module.finrank ℝ (S.subalg.map e.toLieHom).toSubmodule = S.rankFactor * k
    rw [heq, LinearEquiv.finrank_map_eq, ← S.finrank_subalg]
    rfl
  forms i := (S.forms i).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
  isCocycle i :=
    { isAlt u := by simp [(S.isCocycle i).apply_self]
      cocycle_cyclic u v w := by
        change S.forms i (e.symm ⁅u, v⁆) (e.symm w) + S.forms i (e.symm ⁅v, w⁆) (e.symm u) +
          S.forms i (e.symm ⁅w, u⁆) (e.symm v) = 0
        rw [e.symm.map_lie, e.symm.map_lie, e.symm.map_lie]
        exact (S.isCocycle i).cocycle_cyclic (e.symm u) (e.symm v) (e.symm w) }
  iInf_ker_eq_bot := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_iInf] at hx
    have hx' : e.symm x ∈ ⨅ i, LinearMap.ker (S.forms i) := by
      rw [Submodule.mem_iInf]
      intro i
      rw [LinearMap.mem_ker]
      ext y
      have hxi := LinearMap.mem_ker.mp (hx i)
      have hxy := LinearMap.congr_fun hxi (e y)
      simpa using hxy
    rw [S.iInf_ker_eq_bot, Submodule.mem_bot] at hx'
    exact e.symm.injective (hx'.trans (map_zero e.symm).symm)
  isotropic i {u v} hu hv := by
    rcases hu with ⟨u₀, hu₀, rfl⟩
    rcases hv with ⟨v₀, hv₀, rfl⟩
    simp only [LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
      LieEquiv.symm_apply_apply]
    exact S.isotropic i hu₀ hv₀

@[simp]
lemma KSymplecticStructure.map_rankFactor {k : ℕ} {L L' : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing L'] [LieAlgebra ℝ L'] (S : KSymplecticStructure k L) (e : L ≃ₗ⁅ℝ⁆ L') :
    (S.map e).rankFactor = S.rankFactor := (rfl)

@[simp]
lemma KSymplecticStructure.map_subalg {k : ℕ} {L L' : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing L'] [LieAlgebra ℝ L'] (S : KSymplecticStructure k L) (e : L ≃ₗ⁅ℝ⁆ L') :
    (S.map e).subalg = S.subalg.map e.toLieHom := (rfl)

@[simp]
lemma KSymplecticStructure.map_forms_apply {k : ℕ} {L L' : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing L'] [LieAlgebra ℝ L'] (S : KSymplecticStructure k L) (e : L ≃ₗ⁅ℝ⁆ L')
    (i : Fin k) (u v : L') :
    (S.map e).forms i u v = S.forms i (e.symm u) (e.symm v) := (rfl)

/-! ### The quotient-dual isomorphism and characteristic splitting -/

section QuotientDualMap

variable {k : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The component linear map `Θ_α : 𝔥 → (L / 𝔥)*` sending `h ∈ 𝔥` to `[p] ↦ θ_α(h, p)`. -/
def KSymplecticStructure.thetaComp (S : KSymplecticStructure k L) (α : Fin k) :
    S.subalg →ₗ[ℝ] Module.Dual ℝ (L ⧸ S.subalg.toSubmodule) where
  toFun h :=
    S.subalg.toSubmodule.liftQ (S.forms α h.1) fun p hp ↦ by
      rw [LinearMap.mem_ker]
      exact S.isotropic α h.2 hp
  map_add' _ _ := by ext p; simp
  map_smul' _ _ := by ext p; simp

@[simp]
lemma KSymplecticStructure.thetaComp_apply_mk (S : KSymplecticStructure k L) (α : Fin k)
    (h : S.subalg) (p : L) :
    S.thetaComp α h (Submodule.Quotient.mk p) = S.forms α h.1 p := (rfl)

/-- The bundled map `Θ : 𝔥 →ₗ[ℝ] ((L / 𝔥)*)^k` of a $k$-symplectic Lie algebra. -/
def KSymplecticStructure.thetaMap (S : KSymplecticStructure k L) :
    S.subalg →ₗ[ℝ] Fin k → Module.Dual ℝ (L ⧸ S.subalg.toSubmodule) :=
  LinearMap.pi S.thetaComp

@[simp]
lemma KSymplecticStructure.thetaMap_apply (S : KSymplecticStructure k L) (h : S.subalg)
    (α : Fin k) (p : L) :
    S.thetaMap h α (Submodule.Quotient.mk p) = S.forms α h.1 p := (rfl)

/-- For any $k$-symplectic structure `S`, the map `Θ : 𝔥 → ((L / 𝔥)*)^k` is injective. -/
theorem KSymplecticStructure.thetaMap_injective (S : KSymplecticStructure k L) :
    Function.Injective S.thetaMap := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro h hh
  rw [LinearMap.mem_ker] at hh
  have hmem : (h : L) ∈ ⨅ α, LinearMap.ker (S.forms α) := by
    rw [Submodule.mem_iInf]
    intro α
    rw [LinearMap.mem_ker]
    ext p
    have hα := congrFun hh α
    have hp := LinearMap.congr_fun hα (Submodule.Quotient.mk p)
    simpa using hp
  rw [S.iInf_ker_eq_bot, Submodule.mem_bot] at hmem
  exact Subtype.ext hmem

/-- The quotient `L / 𝔥` of a $k$-symplectic Lie algebra has dimension `rankFactor`. -/
theorem KSymplecticStructure.finrank_quotient (S : KSymplecticStructure k L) :
    Module.finrank ℝ (L ⧸ S.subalg.toSubmodule) = S.rankFactor := by
  let _ := S.finiteDimensional
  have hadd := Submodule.finrank_quotient_add_finrank S.subalg.toSubmodule
  have hsub : Module.finrank ℝ S.subalg.toSubmodule = S.rankFactor * k := S.finrank_subalg
  have hL := S.finrank_eq
  rw [hsub, hL, Nat.mul_add, Nat.mul_one] at hadd
  omega

/-- For any $k$-symplectic structure `S`, `Θ` is a linear isomorphism
`𝔥 ≃ₗ[ℝ] (Fin k → Dual ℝ (L ⧸ 𝔥))`. -/
def KSymplecticStructure.thetaEquiv (S : KSymplecticStructure k L) :
    S.subalg ≃ₗ[ℝ] (Fin k → Module.Dual ℝ (L ⧸ S.subalg.toSubmodule)) := by
  let _ := S.finiteDimensional
  refine LinearEquiv.ofBijective S.thetaMap ⟨S.thetaMap_injective, ?_⟩
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  · exact S.thetaMap_injective
  · rw [S.finrank_subalg, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Subspace.dual_finrank_eq, S.finrank_quotient, mul_comm]

@[simp]
lemma KSymplecticStructure.thetaEquiv_apply (S : KSymplecticStructure k L) (h : S.subalg) :
    S.thetaEquiv h = S.thetaMap h := (rfl)

/-- The `α`-th characteristic subspace `𝔥^α = {h ∈ 𝔥 | ∀ β ≠ α, Θ_β(h) = 0}` inside `𝔥`. -/
def KSymplecticStructure.charSubspace (S : KSymplecticStructure k L) (α : Fin k) :
    Submodule ℝ S.subalg :=
  ⨅ (β : Fin k) (_ : β ≠ α), LinearMap.ker (S.thetaComp β)

lemma KSymplecticStructure.mem_charSubspace_iff (S : KSymplecticStructure k L) (α : Fin k)
    (h : S.subalg) :
    h ∈ S.charSubspace α ↔ ∀ β : Fin k, β ≠ α → S.thetaComp β h = 0 := by
  simp [KSymplecticStructure.charSubspace]

/-- Each characteristic subspace `𝔥^α` has dimension `rankFactor` (`n`). -/
theorem KSymplecticStructure.finrank_charSubspace (S : KSymplecticStructure k L) (α : Fin k) :
    Module.finrank ℝ (S.charSubspace α) = S.rankFactor := by
  let _ := S.finiteDimensional
  classical
  let emb : Module.Dual ℝ (L ⧸ S.subalg.toSubmodule) ≃ₗ[ℝ] S.charSubspace α :=
    { toFun φ := ⟨S.thetaEquiv.symm (Pi.single α φ), by
        rw [S.mem_charSubspace_iff]
        intro β hβ
        have h1 : S.thetaMap (S.thetaEquiv.symm (Pi.single α φ)) = Pi.single α φ :=
          S.thetaEquiv.apply_symm_apply _
        simpa [KSymplecticStructure.thetaMap, Pi.single_eq_of_ne hβ] using congrFun h1 β⟩
      map_add' φ₁ φ₂ := by apply Subtype.ext; simp [Pi.single_add]
      map_smul' c φ := by apply Subtype.ext; simp [Pi.single_smul]
      invFun h := S.thetaComp α h.1
      left_inv φ := by
        have h1 : S.thetaMap (S.thetaEquiv.symm (Pi.single α φ)) = Pi.single α φ :=
          S.thetaEquiv.apply_symm_apply _
        simpa [KSymplecticStructure.thetaMap] using congrFun h1 α
      right_inv h := by
        apply Subtype.ext
        apply S.thetaEquiv.injective
        rw [S.thetaEquiv.apply_symm_apply]
        ext β q
        by_cases hβα : β = α
        · subst hβα; simp [KSymplecticStructure.thetaMap]
        · have hmem := (S.mem_charSubspace_iff α h.1).mp h.2 β hβα
          simp [KSymplecticStructure.thetaMap, hmem, Pi.single_eq_of_ne hβα] }
  rw [← emb.finrank_eq, Subspace.dual_finrank_eq, S.finrank_quotient]

/-- The characteristic subspaces `𝔥^α` span `𝔥` as an internal direct sum `𝔥 = ⨁ α, 𝔥^α`. -/
theorem KSymplecticStructure.iSupIndep_charSubspace (S : KSymplecticStructure k L) :
    iSupIndep S.charSubspace ∧ (⨆ α, S.charSubspace α) = ⊤ := by
  classical
  refine ⟨iSupIndep_def.mpr fun α ↦ disjoint_iff_inf_le.mpr fun h hh ↦ ?_,
    eq_top_iff.mpr fun h _ ↦ ?_⟩
  · rw [Submodule.mem_bot]
    apply S.thetaMap_injective
    rw [map_zero]
    ext β q
    by_cases hβα : β = α
    · subst hβα
      have hle : (⨆ γ ≠ β, S.charSubspace γ) ≤ LinearMap.ker (S.thetaComp β) := by
        refine iSup₂_le fun γ hγ ↦ ?_
        simp only [KSymplecticStructure.charSubspace]
        exact iInf₂_le β hγ.symm
      have h0 := LinearMap.mem_ker.mp (hle hh.2)
      simp [KSymplecticStructure.thetaMap, h0]
    · have hmem := (S.mem_charSubspace_iff α h).mp hh.1 β hβα
      simp [KSymplecticStructure.thetaMap, hmem]
  · have hsum : h = ∑ α : Fin k, S.thetaEquiv.symm (Pi.single α (S.thetaComp α h)) := by
      apply S.thetaEquiv.injective
      rw [map_sum]
      ext β q
      simp [S.thetaEquiv.apply_symm_apply, Finset.sum_apply, Pi.single_apply,
        KSymplecticStructure.thetaMap]
    rw [hsum]
    refine Submodule.sum_mem _ fun α _ ↦ Submodule.mem_iSup_of_mem α ?_
    rw [S.mem_charSubspace_iff]
    intro β hβ
    have h1 : S.thetaMap (S.thetaEquiv.symm (Pi.single α (S.thetaComp α h))) =
        Pi.single α (S.thetaComp α h) := S.thetaEquiv.apply_symm_apply _
    simpa [KSymplecticStructure.thetaMap, Pi.single_eq_of_ne hβ] using congrFun h1 β

end QuotientDualMap

/-! ### Quadratic Lie algebras, skew-symmetric derivations, and $H^2(\mathfrak{g})$ -/

section Quadratic

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Typeclass mixin asserting that a bilinear form `B` on a Lie algebra `L` is a quadratic
(ad-invariant pseudo-Riemannian) metric: symmetric, nondegenerate, and `ad`-invariant. -/
class IsQuadraticLieForm (B : LinearMap.BilinForm K L) : Prop where
  /-- Symmetry `B u v = B v u`. -/
  isSymm : B.IsSymm
  /-- Nondegeneracy `ker B = ⊥`. -/
  nondegenerate : B.Nondegenerate
  /-- Adjoint invariance `B ⁅u, v⁆ w = -B v ⁅u, w⁆`. -/
  lieInvariant : B.lieInvariant L

lemma IsQuadraticLieForm.separatingLeft {B : LinearMap.BilinForm K L} [hB : IsQuadraticLieForm B] :
    B.SeparatingLeft :=
  hB.nondegenerate.1

lemma IsQuadraticLieForm.separatingRight {B : LinearMap.BilinForm K L} [hB : IsQuadraticLieForm B] :
    B.SeparatingRight :=
  hB.nondegenerate.2

lemma IsQuadraticLieForm.isRefl {B : LinearMap.BilinForm K L} [hB : IsQuadraticLieForm B] :
    B.IsRefl :=
  hB.isSymm.isRefl

lemma IsQuadraticLieForm.ker_eq_bot (B : LinearMap.BilinForm K L) [hB : IsQuadraticLieForm B] :
    LinearMap.ker B = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  exact hB.separatingLeft x fun y ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y

/-- Equivalent formulation (`B ⁅u, v⁆ w + B ⁅u, w⁆ v = 0`) of adjoint invariance for a symmetric
bilinear form. -/
lemma IsQuadraticLieForm.apply_lie_add (B : LinearMap.BilinForm K L) [hB : IsQuadraticLieForm B]
    (u v w : L) :
    B ⁅u, v⁆ w + B ⁅u, w⁆ v = 0 := by
  rw [hB.lieInvariant u v w, hB.isSymm.eq v ⁅u, w⁆, neg_add_cancel]

/-- Every Lie algebra with nondegenerate Killing form (in particular every finite-dimensional
semisimple Lie algebra in characteristic zero) is quadratic under `killingForm`. -/
instance instIsQuadraticLieFormKillingForm [IsKilling K L] :
    IsQuadraticLieForm (killingForm K L) where
  isSymm := LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K L L)
  nondegenerate := IsKilling.killingForm_nondegenerate K L
  lieInvariant := LieModule.traceForm_lieInvariant K L L

/-- Submodule of `B`-skew-symmetric Lie derivations `Der(L) ∩ 𝔰𝔬(L, B)`. -/
def skewDerivations (B : LinearMap.BilinForm K L) : Submodule K (LieDerivation K L L) where
  carrier := {D | ∀ u v : L, B (D u) v + B u (D v) = 0}
  zero_mem' u v := by simp
  add_mem' {D₁ D₂} h₁ h₂ u v := by
    simp only [Set.mem_ofPred_eq, LieDerivation.add_apply, map_add, LinearMap.add_apply] at h₁ h₂ ⊢
    linear_combination h₁ u v + h₂ u v
  smul_mem' c {D} hD u v := by
    simp only [Set.mem_ofPred_eq, LieDerivation.smul_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul] at hD ⊢
    linear_combination c * hD u v

@[simp]
lemma mem_skewDerivations_iff {B : LinearMap.BilinForm K L} {D : LieDerivation K L L} :
    D ∈ skewDerivations B ↔ ∀ u v : L, B (D u) v + B u (D v) = 0 := Iff.rfl

/-- The adjoint derivation `ad_x(u) = ⁅x, u⁆` as a `LieDerivation K L L`. -/
def adLieDerivation (x : L) : LieDerivation K L L :=
  -LieDerivation.inner K L L x

@[simp]
lemma adLieDerivation_apply (x u : L) :
    adLieDerivation (K := K) x u = ⁅x, u⁆ := by
  change -(LieDerivation.inner K L L x u) = ⁅x, u⁆
  rw [LieDerivation.inner_apply_apply]
  exact lie_skew x u

/-- Every inner derivation `ad x` is skew-symmetric with respect to any quadratic metric `B`. -/
theorem ad_mem_skewDerivations (B : LinearMap.BilinForm K L) [hB : IsQuadraticLieForm B] (x : L) :
    adLieDerivation (K := K) x ∈ skewDerivations B := by
  intro u v
  rw [adLieDerivation_apply, adLieDerivation_apply, hB.isSymm.eq u ⁅x, v⁆]
  exact IsQuadraticLieForm.apply_lie_add B x u v

/-- Linear map sending `x : L` to the inner skew-symmetric derivation `ad_x(u) = ⁅x, u⁆`. -/
def adSkewDerivationMap (B : LinearMap.BilinForm K L) [IsQuadraticLieForm B] :
    L →ₗ[K] skewDerivations B where
  toFun x := ⟨adLieDerivation x, ad_mem_skewDerivations B x⟩
  map_add' x y := by apply Subtype.ext; ext u; simp [add_lie]
  map_smul' c x := by apply Subtype.ext; ext u; simp [smul_lie]

@[simp]
lemma coe_adSkewDerivationMap_apply (B : LinearMap.BilinForm K L) [IsQuadraticLieForm B]
    (x u : L) :
    ((adSkewDerivationMap B x : skewDerivations B) : LieDerivation K L L) u = ⁅x, u⁆ :=
  adLieDerivation_apply x u

/-- Submodule `{ad_u | u ∈ L}` of inner derivations inside `Der(L) ∩ 𝔰𝔬(L, B)`. -/
def innerSkewDerivations (B : LinearMap.BilinForm K L) [IsQuadraticLieForm B] :
    Submodule K (skewDerivations B) :=
  LinearMap.range (adSkewDerivationMap B)

@[simp]
lemma mem_innerSkewDerivations_iff (B : LinearMap.BilinForm K L) [IsQuadraticLieForm B]
    {D : skewDerivations B} :
    D ∈ innerSkewDerivations B ↔ ∃ x : L, adSkewDerivationMap B x = D := Iff.rfl

/-- Every `B`-skew-symmetric derivation `D` defines a bilinear form `(u, v) ↦ B (D u) v`. -/
def bilinFormOfSkewDerivation {B : LinearMap.BilinForm K L} (D : skewDerivations B) :
    LinearMap.BilinForm K L :=
  B.compl₁₂ D.1.toLinearMap LinearMap.id

@[simp]
lemma bilinFormOfSkewDerivation_apply {B : LinearMap.BilinForm K L} (D : skewDerivations B)
    (u v : L) :
    bilinFormOfSkewDerivation D u v = B (D.1 u) v := (rfl)

/-- For a quadratic form `B` in characteristic ≠ 2, `bilinFormOfSkewDerivation D` is a scalar
2-cocycle for every `D ∈ Der(L) ∩ 𝔰𝔬(L, B)`. -/
theorem isLieTwoCocycle_bilinFormOfSkewDerivation [NeZero (2 : K)]
    (B : LinearMap.BilinForm K L) [hB : IsQuadraticLieForm B] (D : skewDerivations B) :
    IsLieTwoCocycle (bilinFormOfSkewDerivation D) where
  isAlt u := by
    change B (D.1 u) u = 0
    have h := D.2 u u
    rw [hB.isSymm.eq u (D.1 u)] at h
    have h2 : (2 : K) * B (D.1 u) u = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : K))
  cocycle_cyclic u v w := by
    simp only [bilinFormOfSkewDerivation_apply]
    have hleib : D.1 ⁅u, v⁆ = ⁅D.1 u, v⁆ + ⁅u, D.1 v⁆ := by
      have hl := D.1.leibniz' u v
      change D.1 ⁅u, v⁆ = ⁅u, D.1 v⁆ - ⁅v, D.1 u⁆ at hl
      rw [hl, ← lie_skew (D.1 u) v]
      abel
    have hvw : B (D.1 ⁅v, w⁆) u = -B ⁅D.1 u, v⁆ w := by
      have h1 := D.2 ⁅v, w⁆ u
      have h4 := hB.lieInvariant.apply_lie_cyclic hB.isSymm (D.1 u) v w
      linear_combination h1 - h4
    have hwu : B (D.1 ⁅w, u⁆) v = -B ⁅u, D.1 v⁆ w := by
      have h1 := D.2 ⁅w, u⁆ v
      have h2 := hB.lieInvariant.apply_lie_cyclic hB.isSymm w u (D.1 v)
      linear_combination h1 + h2
    rw [hleib, map_add, LinearMap.add_apply, hvw, hwu]
    ring

/-- Nondegeneracy isomorphism `L ≃ₗ[K] Dual K L` induced by a finite-dimensional quadratic
metric. -/
def quadraticDualEquiv [FiniteDimensional K L]
    (B : LinearMap.BilinForm K L) [IsQuadraticLieForm B] :
    L ≃ₗ[K] Module.Dual K L :=
  LinearEquiv.ofBijective B
    ⟨LinearMap.ker_eq_bot.mp (IsQuadraticLieForm.ker_eq_bot B),
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
        (LinearMap.ker_eq_bot.mp (IsQuadraticLieForm.ker_eq_bot B))⟩

@[simp]
lemma quadraticDualEquiv_apply [FiniteDimensional K L] (B : LinearMap.BilinForm K L)
    [IsQuadraticLieForm B] (u v : L) :
    quadraticDualEquiv B u v = B u v := (rfl)

@[simp]
lemma apply_quadraticDualEquiv_symm [FiniteDimensional K L] (B : LinearMap.BilinForm K L)
    [IsQuadraticLieForm B] (α : Module.Dual K L) (v : L) :
    B ((quadraticDualEquiv B).symm α) v = α v := by
  change quadraticDualEquiv B ((quadraticDualEquiv B).symm α) v = α v
  rw [LinearEquiv.apply_symm_apply]

/-- Conversely, on a finite-dimensional quadratic Lie algebra `(L, B)`, every scalar 2-cocycle `θ`
is uniquely represented as `θ u v = B (D u) v` for a `B`-skew-symmetric derivation `D`. -/
def skewDerivationOfCocycle [FiniteDimensional K L]
    (B : LinearMap.BilinForm K L) [hB : IsQuadraticLieForm B]
    (θ : LinearMap.BilinForm K L) (hθ : IsLieTwoCocycle θ) :
    skewDerivations B := by
  let Dlin : L →ₗ[K] L := (quadraticDualEquiv B).symm.toLinearMap.comp θ
  have hBD : ∀ u v : L, B (Dlin u) v = θ u v := fun u v ↦
    apply_quadraticDualEquiv_symm B (θ u) v
  have hskew : ∀ u v : L, B (Dlin u) v + B u (Dlin v) = 0 := fun u v ↦ by
    rw [hB.isSymm.eq u (Dlin v), hBD, hBD, hθ.skew u v, neg_add_cancel]
  refine ⟨⟨Dlin, fun u v ↦ ?_⟩, hskew⟩
  refine sub_eq_zero.mp (hB.separatingLeft _ fun w ↦ ?_)
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, hBD]
  have h1 : B ⁅u, Dlin v⁆ w = -θ ⁅w, u⁆ v := by
    rw [hB.lieInvariant.apply_lie_cyclic hB.isSymm w u (Dlin v), hB.isSymm.eq ⁅w, u⁆ (Dlin v),
      hBD, hθ.skew v ⁅w, u⁆]
  have h2 : B ⁅v, Dlin u⁆ w = θ ⁅v, w⁆ u := by
    rw [← lie_skew v (Dlin u), map_neg, LinearMap.neg_apply,
      ← hB.lieInvariant.apply_lie_cyclic hB.isSymm (Dlin u) v w, hB.isSymm.eq ⁅v, w⁆ (Dlin u),
      hBD, hθ.skew u ⁅v, w⁆, neg_neg]
  rw [h1, h2]
  linear_combination hθ.cocycle_cyclic u v w

@[simp]
lemma bilinForm_skewDerivationOfCocycle_apply [FiniteDimensional K L]
    (B : LinearMap.BilinForm K L) [IsQuadraticLieForm B]
    (θ : LinearMap.BilinForm K L) (hθ : IsLieTwoCocycle θ) (u v : L) :
    B ((skewDerivationOfCocycle B θ hθ).1 u) v = θ u v :=
  apply_quadraticDualEquiv_symm B (θ u) v

/-- Uniqueness of the `B`-skew-symmetric derivation representing a 2-cocycle `θ`. -/
lemma eq_skewDerivationOfCocycle [FiniteDimensional K L]
    (B : LinearMap.BilinForm K L) [hB : IsQuadraticLieForm B]
    (θ : LinearMap.BilinForm K L) (hθ : IsLieTwoCocycle θ) (D : skewDerivations B)
    (hD : ∀ u v, B (D.1 u) v = θ u v) :
    D = skewDerivationOfCocycle B θ hθ := by
  apply Subtype.ext
  ext u
  refine sub_eq_zero.mp (hB.separatingLeft _ fun v ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, hD, bilinForm_skewDerivationOfCocycle_apply, sub_self]

/-- Equivalence between `ScalarTwoCocycle K L` and `skewDerivations B` on a finite-dimensional
quadratic Lie algebra `(L, B)` in characteristic ≠ 2. -/
def scalarTwoCocycleEquivSkewDerivations [NeZero (2 : K)] [FiniteDimensional K L]
    (B : LinearMap.BilinForm K L) [IsQuadraticLieForm B] :
    ScalarTwoCocycle K L ≃ₗ[K] skewDerivations B where
  toFun c := skewDerivationOfCocycle B (bilinearOfScalarTwoCocycle c)
    (isLieTwoCocycle_bilinearOfScalarTwoCocycle c)
  map_add' c₁ c₂ := by
    symm
    apply eq_skewDerivationOfCocycle
    intro u v
    simp [map_add, LinearMap.add_apply]
  map_smul' r c := by
    symm
    apply eq_skewDerivationOfCocycle
    intro u v
    simp [map_smul, LinearMap.smul_apply]
  invFun D := (isLieTwoCocycle_bilinFormOfSkewDerivation B D).toScalarTwoCocycle
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    apply (TrivialLieModule.equiv K L K).injective
    change TrivialLieModule.equiv K L K
        (((isLieTwoCocycle_bilinFormOfSkewDerivation B
          (skewDerivationOfCocycle B (bilinearOfScalarTwoCocycle c)
            (isLieTwoCocycle_bilinearOfScalarTwoCocycle c))).toScalarTwoCocycle).1 u v) =
      TrivialLieModule.equiv K L K (c.1 u v)
    rw [toScalarTwoCocycle_apply]
    simp
  right_inv D := by
    symm
    apply eq_skewDerivationOfCocycle
    intro u v
    simp

/-- On a finite-dimensional quadratic Lie algebra `(L, B)` in characteristic ≠ 2, scalar second
cohomology is linearly isomorphic to skew-symmetric derivations modulo inner derivations:
$H^2(L) \simeq (\mathrm{Der}(L) \cap \mathfrak{so}(L, B)) / \mathrm{ad}(L)$. -/
def secondCohomologyEquivSkewDerivationsQuot [NeZero (2 : K)] [FiniteDimensional K L]
    (B : LinearMap.BilinForm K L) [hB : IsQuadraticLieForm B] :
    SecondCohomology K L ≃ₗ[K] skewDerivations B ⧸ innerSkewDerivations B := by
  refine Submodule.Quotient.equiv (scalarTwoCoboundary K L) (innerSkewDerivations B)
    (scalarTwoCocycleEquivSkewDerivations B) ?_
  ext D
  simp only [Submodule.mem_map, scalarTwoCoboundary, LinearMap.mem_range, innerSkewDerivations]
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    let x := -(quadraticDualEquiv B).symm ((TrivialLieModule.equiv K L K).toLinearMap.comp f)
    refine ⟨x, eq_skewDerivationOfCocycle B (bilinearOfScalarTwoCocycle (scalarD₁₂Cocycle K L f))
      (isLieTwoCocycle_bilinearOfScalarTwoCocycle (scalarD₁₂Cocycle K L f))
      (adSkewDerivationMap B x) fun u v ↦ ?_⟩
    simp only [coe_adSkewDerivationMap_apply, bilinearOfScalarTwoCocycle_apply,
      coe_scalarD₁₂Cocycle, LieModule.Cohomology.d₁₂_apply_apply_ofTrivial, map_neg]
    have hx : B x ⁅u, v⁆ = -TrivialLieModule.equiv K L K (f ⁅u, v⁆) := by
      simp only [x, map_neg, LinearMap.neg_apply]
      exact congrArg Neg.neg
        (apply_quadraticDualEquiv_symm B ((TrivialLieModule.equiv K L K).toLinearMap.comp f) ⁅u, v⁆)
    rw [← hx, ← lie_skew x u, map_neg, LinearMap.neg_apply, hB.lieInvariant u x v, neg_neg]
  · rintro ⟨x, rfl⟩
    let f : ScalarOneCochain K L :=
      -((TrivialLieModule.equiv K L K).symm.toLinearMap.comp (B x))
    refine ⟨scalarD₁₂Cocycle K L f, ⟨f, rfl⟩, ?_⟩
    symm
    apply eq_skewDerivationOfCocycle B (bilinearOfScalarTwoCocycle (scalarD₁₂Cocycle K L f))
      (isLieTwoCocycle_bilinearOfScalarTwoCocycle (scalarD₁₂Cocycle K L f))
    intro u v
    simp only [coe_adSkewDerivationMap_apply, bilinearOfScalarTwoCocycle_apply,
      coe_scalarD₁₂Cocycle, LieModule.Cohomology.d₁₂_apply_apply_ofTrivial, f,
      LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, neg_neg,
      LinearEquiv.apply_symm_apply]
    rw [← lie_skew x u, map_neg, LinearMap.neg_apply, hB.lieInvariant u x v, neg_neg]

end Quadratic

/-! ### Skew-symmetric derivation characterization of $k$-symplectic quadratic Lie algebras -/

section QuadraticKSymplectic

variable {k : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The `B`-skew-symmetric derivation `D_α` associated to the `α`-th 2-cocycle `θ_α` of a
$k$-symplectic structure on a quadratic Lie algebra `(L, B)`. -/
def KSymplecticStructure.skewDerivation (S : KSymplecticStructure k L)
    (B : LinearMap.BilinForm ℝ L) [IsQuadraticLieForm B] (α : Fin k) :
    skewDerivations B := by
  let _ := S.finiteDimensional
  exact skewDerivationOfCocycle B (S.forms α) (S.isCocycle α)

@[simp]
lemma KSymplecticStructure.bilinForm_skewDerivation_apply (S : KSymplecticStructure k L)
    (B : LinearMap.BilinForm ℝ L) [IsQuadraticLieForm B] (α : Fin k) (u v : L) :
    B ((S.skewDerivation B α).1 u) v = S.forms α u v := by
  let _ := S.finiteDimensional
  exact bilinForm_skewDerivationOfCocycle_apply B (S.forms α) (S.isCocycle α) u v

/-- The kernel of `D_α` coincides with the kernel of `θ_α`. -/
lemma KSymplecticStructure.ker_skewDerivation (S : KSymplecticStructure k L)
    (B : LinearMap.BilinForm ℝ L) [hB : IsQuadraticLieForm B] (α : Fin k) :
    LinearMap.ker (S.skewDerivation B α).1.toLinearMap = LinearMap.ker (S.forms α) := by
  ext u
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
  constructor
  · intro hu v
    rw [← S.bilinForm_skewDerivation_apply B α u v]
    change B ((S.skewDerivation B α).1.toLinearMap u) v = 0
    rw [hu, map_zero, LinearMap.zero_apply]
  · intro hu
    exact hB.separatingLeft _ fun v ↦ (S.bilinForm_skewDerivation_apply B α u v).trans (hu v)

/-- Joint kernel vanishing `⋂_α ker D_α = ⊥` for the derivations of a $k$-symplectic structure. -/
theorem KSymplecticStructure.iInf_ker_skewDerivation_eq_bot (S : KSymplecticStructure k L)
    (B : LinearMap.BilinForm ℝ L) [IsQuadraticLieForm B] :
    (⨅ α, LinearMap.ker (S.skewDerivation B α).1.toLinearMap) = ⊥ := by
  simp_rw [S.ker_skewDerivation B]
  exact S.iInf_ker_eq_bot

/-- Isotropy condition `D_α(𝔥) ⊆ 𝔥^⊥` for the derivations of a $k$-symplectic structure. -/
theorem KSymplecticStructure.skewDerivation_mem_orthogonal (S : KSymplecticStructure k L)
    (B : LinearMap.BilinForm ℝ L) [hB : IsQuadraticLieForm B] (α : Fin k) {u : L}
    (hu : u ∈ S.subalg) :
    (S.skewDerivation B α).1 u ∈ B.orthogonal S.subalg.toSubmodule := by
  rw [B.mem_orthogonal_iff]
  intro v hv
  change B v ((S.skewDerivation B α).1 u) = 0
  rw [hB.isSymm.eq, S.bilinForm_skewDerivation_apply B α u v]
  exact S.isotropic α hu hv

/-- Construct a $k$-symplectic structure on a quadratic Lie algebra `(L, B)` from a subalgebra `𝔥`
and a family of `B`-skew-symmetric derivations `(D₁, …, Dₖ)` satisfying `⋂_α ker D_α = ⊥` and
`D_α(𝔥) ⊆ 𝔥^⊥`. -/
def kSymplecticOfSkewDerivations [FiniteDimensional ℝ L] (B : LinearMap.BilinForm ℝ L)
    [hB : IsQuadraticLieForm B] {n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hdimL : Module.finrank ℝ L = n * (k + 1)) (h : LieSubalgebra ℝ L)
    (hdimh : Module.finrank ℝ h = n * k) (D : Fin k → skewDerivations B)
    (hker : (⨅ α, LinearMap.ker (D α).1.toLinearMap) = ⊥)
    (horth : ∀ α, ∀ u ∈ h, (D α).1 u ∈ B.orthogonal h.toSubmodule) :
    KSymplecticStructure k L where
  rankFactor := n
  hk := hk
  hrankFactor := hn
  finrank_eq := hdimL
  subalg := h
  finrank_subalg := hdimh
  forms α := bilinFormOfSkewDerivation (D α)
  isCocycle α := isLieTwoCocycle_bilinFormOfSkewDerivation B (D α)
  iInf_ker_eq_bot := by
    rw [eq_bot_iff]
    intro u hu
    rw [Submodule.mem_iInf] at hu
    have hu' : u ∈ ⨅ α, LinearMap.ker (D α).1.toLinearMap := by
      rw [Submodule.mem_iInf]
      intro α
      rw [LinearMap.mem_ker]
      exact hB.separatingLeft _ fun v ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp (hu α)) v
    rwa [hker] at hu'
  isotropic α {u v} hu hv := by
    have hmem : B v ((D α).1 u) = 0 := (B.mem_orthogonal_iff).mp (horth α u hu) v hv
    rw [bilinFormOfSkewDerivation_apply, hB.isSymm.eq]
    exact hmem

end QuadraticKSymplectic

end Papers.arxiv_2302_09660

end
