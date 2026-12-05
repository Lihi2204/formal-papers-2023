module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gallup, "The Grothendieck Ring of
   Certain Non-Noetherian Group-Graded Algebras via $K$-Series", arXiv:2304.06932 (v1),
   https://arxiv.org/abs/2304.06932. Original paper copyright (c) 2023 Nathaniel Gallup, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2304_06932.ConeSeries
public import Papers.arxiv_2304_06932.GradedModules
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.FinCases

/-!
# PDCF Group-Graded Algebras, Cox Multigradings, and the Graded Maximal Ideal

This file formalizes Section 3 and the graded local structure of Section 6 (Lemma 7 and the graded
residue field) of Nathaniel Gallup, *The Grothendieck Ring of Certain Non-Noetherian Group-Graded
Algebras via $K$-Series* (`arXiv:2304.06932v1`), proved under standard Lean axioms:

* `IsFiniteDimGraded`, `gradedSupport`, and `imageMonoid`: finite-dimensionally graded modules,
  homogeneous support `{g | ℳ g ≠ ⊥}`, closure under shifts, graded submodules, and quotients,
  and the image monoid `Q = AddSubmonoid.closure (gradedSupport 𝒜)`.
* `coarseZ2Quotient` and `coarseZ2QuotientGrading`: the `ℤ × ℤ`-graded non-domain `k[x, y] / (xy)`
  whose graded support is not closed under addition, contrasted with
  `coe_imageMonoid_eq_gradedSupport` showing `imageMonoid 𝒜 = gradedSupport 𝒜` for domains.
* `IsConnectedGradedAlgebra`, `isFiniteDimGraded_of_homogeneous_adjoin_eq_top`, `IsPDCFAlgebra`,
  and `fieldTrivialGrading`: connected and PDCF `Γ`-graded `k`-algebras, the homogeneous
  algebra-generation criterion for finite-dimensional grading, and the trivial `Γ`-grading on `k`.
* `instIsPDCFAlgebraCoxColGrading` and `coxRowGrading`: proof that the column multigrading
  `deg(x_{i, j}) = e_j` on `CoxPolyRing k n` is PDCF for every bound sequence `n`, together with
  the counterexample showing the literal row multigrading `deg(x_{i, j}) = e_i` has an
  infinite-dimensional `e_1` piece whenever `{j | 1 ≤ n j}` is infinite.
* `degreeZeroAlgHom`, `maximalGradedIdeal`, `quotientMaximalGradedIdealAlgEquiv`, `ResidueField`,
  and `residuePieces`: the unique maximal homogeneous ideal `R_+ = ⨁_{q >_Q 0} R_q`, the graded
  `k`-algebra isomorphism `R ⧸ R_+ ≃ₐ[k] k`, and the diamond-free graded `R`-module `ResidueField`.
-/

public section

namespace Papers.arxiv_2304_06932

open scoped DirectSum Pointwise

/-! ### Finite-Dimensionally Graded Modules, Support, and Image Monoid -/

/-- A `Γ`-graded `k`-module `M = ⨁_{g ∈ Γ} ℳ g` is finite-dimensionally graded (or modest) if
every homogeneous piece `ℳ g` is a finite `k`-module. -/
def IsFiniteDimGraded {k : Type*} [CommRing k] {Γ : Type*} {M : Type*} [AddCommGroup M]
    [Module k M] (ℳ : Γ → Submodule k M) : Prop :=
  ∀ g : Γ, Module.Finite k (ℳ g)
theorem isFiniteDimGraded_def {k : Type*} [CommRing k] {Γ : Type*} {M : Type*} [AddCommGroup M]
    [Module k M] (ℳ : Γ → Submodule k M) :
    IsFiniteDimGraded ℳ = ∀ g : Γ, Module.Finite k (ℳ g) := by rfl
@[simp] theorem isFiniteDimGraded_iff {k : Type*} [CommRing k] {Γ : Type*} {M : Type*}
    [AddCommGroup M] [Module k M] {ℳ : Γ → Submodule k M} :
    IsFiniteDimGraded ℳ ↔ ∀ g : Γ, Module.Finite k (ℳ g) := Iff.rfl

/-- Shifting a finite-dimensionally graded module preserves finite-dimensionality of pieces. -/
theorem IsFiniteDimGraded.shiftPieces {k Γ M : Type*} [CommRing k] [AddCommGroup Γ]
    [AddCommGroup M] [Module k M] {ℳ : Γ → Submodule k M} (hℳ : IsFiniteDimGraded ℳ) (g : Γ) :
    IsFiniteDimGraded (Papers.arxiv_2304_06932.shiftPieces ℳ g) := fun h ↦ by
  have : Module.Finite k (ℳ (g + h)) := hℳ (g + h)
  exact Module.Finite.equiv
    { toFun := fun x : ℳ (g + h) ↦ ⟨GradedShift.of x.1, (mem_shiftPieces_iff ℳ g h).mpr x.2⟩
      invFun := fun y ↦ ⟨y.1.val, (mem_shiftPieces_iff ℳ g h).mp y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Every graded submodule of a finite-dimensionally graded module over a field is
finite-dimensionally graded. -/
theorem IsFiniteDimGraded.submodulePieces {k Γ R M : Type*} [Field k] [DecidableEq Γ]
    [CommRing R] [Algebra k R] [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    {ℳ : Γ → Submodule k M} [DirectSum.Decomposition ℳ] (hℳ : IsFiniteDimGraded ℳ)
    (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) :
    IsFiniteDimGraded (Papers.arxiv_2304_06932.submodulePieces ℳ N hN) := fun g ↦ by
  have : FiniteDimensional k (ℳ g) := hℳ g
  exact Module.Finite.equiv (submodulePiecesEquivComap ℳ N hN g).symm

/-- Every graded quotient of a finite-dimensionally graded module is finite-dimensionally
graded. -/
theorem IsFiniteDimGraded.quotientPieces {k Γ R M : Type*} [CommRing k] [DecidableEq Γ]
    [CommRing R] [Algebra k R] [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    {ℳ : Γ → Submodule k M} [DirectSum.Decomposition ℳ] (hℳ : IsFiniteDimGraded ℳ)
    (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) :
    IsFiniteDimGraded (Papers.arxiv_2304_06932.quotientPieces ℳ N hN) := fun g ↦ by
  have : Module.Finite k (ℳ g) := hℳ g
  have : Module.Finite k ((ℳ g) ⧸ ((N.restrictScalars k).comap (ℳ g).subtype)) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.Quotient.mk_surjective _)
  exact Module.Finite.equiv (quotientPiecesEquiv ℳ N hN g).symm

/-- The `Γ`-support `{g ∈ Γ | ℳ g ≠ ⊥}` of an indexed family of homogeneous submodules. -/
def gradedSupport {k : Type*} [CommRing k] {Γ : Type*} {M : Type*} [AddCommGroup M] [Module k M]
    (ℳ : Γ → Submodule k M) : Set Γ := {g : Γ | ℳ g ≠ ⊥}
theorem gradedSupport_def {k : Type*} [CommRing k] {Γ : Type*} {M : Type*} [AddCommGroup M]
    [Module k M] (ℳ : Γ → Submodule k M) : gradedSupport ℳ = {g : Γ | ℳ g ≠ ⊥} := by rfl
@[simp] theorem mem_gradedSupport_iff {k : Type*} [CommRing k] {Γ : Type*} {M : Type*}
    [AddCommGroup M] [Module k M] {ℳ : Γ → Submodule k M} {g : Γ} :
    g ∈ gradedSupport ℳ ↔ ℳ g ≠ ⊥ := Iff.rfl

/-- Any nonzero homogeneous element of degree `g` witnesses `g ∈ gradedSupport ℳ`. -/
theorem mem_gradedSupport_of_mem_ne_zero {k Γ M : Type*} [CommRing k] [AddCommGroup M]
    [Module k M] {ℳ : Γ → Submodule k M} {g : Γ} {m : M} (hm : m ∈ ℳ g) (hm0 : m ≠ 0) :
    g ∈ gradedSupport ℳ :=
  mem_gradedSupport_iff.mpr ((Submodule.ne_bot_iff (ℳ g)).mpr ⟨m, hm, hm0⟩)

/-- For a nontrivial `Γ`-graded `k`-algebra `R`, `0` belongs to `gradedSupport 𝒜`. -/
theorem zero_mem_gradedSupport {k Γ R : Type*} [CommRing k] [DecidableEq Γ] [AddCommGroup Γ]
    [CommRing R] [Nontrivial R] [Algebra k R] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :
    (0 : Γ) ∈ gradedSupport 𝒜 :=
  mem_gradedSupport_of_mem_ne_zero (one_mem_degreeZero 𝒜) one_ne_zero

/-- The graded support of a decomposed module is empty if and only if the module is trivial. -/
theorem gradedSupport_eq_empty_iff {k Γ M : Type*} [CommRing k] [DecidableEq Γ] [AddCommGroup M]
    [Module k M] (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] :
    gradedSupport ℳ = ∅ ↔ Subsingleton M := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [mem_gradedSupport_iff, not_not]
  refine ⟨fun hbot ↦ ⟨fun x y ↦ ?_⟩, fun hsub g ↦
    (Submodule.eq_bot_iff (ℳ g)).mpr fun x _ ↦ Subsingleton.elim x 0⟩
  have htop : (⊤ : Submodule k M) = ⊥ := by
    rw [← (DirectSum.Decomposition.isInternal ℳ).submodule_iSup_eq_top]; simp [hbot]
  have hx0 : x ∈ (⊥ : Submodule k M) := htop ▸ Submodule.mem_top
  have hy0 : y ∈ (⊥ : Submodule k M) := htop ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at hx0 hy0; rw [hx0, hy0]

/-- Support under degree shift: `Supp_Γ(M(g)) = Supp_Γ(M) - g`. -/
theorem gradedSupport_shiftPieces {k Γ M : Type*} [CommRing k] [AddCommGroup Γ] [AddCommGroup M]
    [Module k M] (ℳ : Γ → Submodule k M) (g : Γ) :
    gradedSupport (shiftPieces ℳ g) = (· - g) '' gradedSupport ℳ := by
  ext h; simp only [mem_gradedSupport_iff, Submodule.ne_bot_iff, Set.mem_image]
  exact ⟨fun ⟨x, hx, hx0⟩ ↦ ⟨g + h, ⟨x.val, (mem_shiftPieces_iff ℳ g h).mp hx,
      fun hv ↦ hx0 (GradedShift.ext hv)⟩, add_sub_cancel_left g h⟩,
    fun ⟨u, ⟨m, hm, hm0⟩, hsub⟩ ↦ hsub ▸ ⟨GradedShift.of m,
      (mem_shiftPieces_iff ℳ g (u - g)).mpr (by simpa using hm),
      fun hv ↦ hm0 (congrArg GradedShift.val hv)⟩⟩

/-- Support under negative degree shift: `Supp_Γ(M(-g)) = Supp_Γ(M) + g`. -/
theorem gradedSupport_shiftPieces_neg {k Γ M : Type*} [CommRing k] [AddCommGroup Γ]
    [AddCommGroup M] [Module k M] (ℳ : Γ → Submodule k M) (g : Γ) :
    gradedSupport (shiftPieces ℳ (-g)) = (· + g) '' gradedSupport ℳ := by
  rw [gradedSupport_shiftPieces]; ext h; simp [sub_neg_eq_add]

/-- The support of a graded submodule is contained in the support of the ambient module. -/
theorem gradedSupport_submodulePieces_subset {k Γ R M : Type*} [CommRing k] [DecidableEq Γ]
    [CommRing R] [Algebra k R] [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] (N : Submodule R M)
    (hN : IsGradedSubmodule ℳ N) :
    gradedSupport (submodulePieces ℳ N hN) ⊆ gradedSupport ℳ := fun _ hg ↦ by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (mem_gradedSupport_iff.mp hg)
  exact mem_gradedSupport_of_mem_ne_zero ((mem_submodulePieces_iff ℳ N hN).mp hx)
    fun hv ↦ hx0 (Subtype.ext hv)

/-- The support of a graded quotient is contained in the support of the ambient module. -/
theorem gradedSupport_quotientPieces_subset {k Γ R M : Type*} [CommRing k] [DecidableEq Γ]
    [CommRing R] [Algebra k R] [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] (N : Submodule R M)
    (hN : IsGradedSubmodule ℳ N) :
    gradedSupport (quotientPieces ℳ N hN) ⊆ gradedSupport ℳ := fun _ hg hbot ↦ by
  rw [mem_gradedSupport_iff, quotientPieces_def] at hg
  exact hg (by dsimp only; rw [hbot, Submodule.map_bot])

/-- The image monoid `Q ≤ Γ` of a `Γ`-graded `k`-algebra `R`, defined as the additive submonoid
generated by `gradedSupport 𝒜`. -/
def imageMonoid {k : Type*} [CommRing k] {Γ : Type*} [AddCommGroup Γ] {R : Type*} [CommRing R]
    [Algebra k R] (𝒜 : Γ → Submodule k R) : AddSubmonoid Γ :=
  AddSubmonoid.closure (gradedSupport 𝒜)
theorem imageMonoid_def {k : Type*} [CommRing k] {Γ : Type*} [AddCommGroup Γ] {R : Type*}
    [CommRing R] [Algebra k R] (𝒜 : Γ → Submodule k R) :
    imageMonoid 𝒜 = AddSubmonoid.closure (gradedSupport 𝒜) := by rfl

theorem gradedSupport_subset_imageMonoid {k : Type*} [CommRing k] {Γ : Type*} [AddCommGroup Γ]
    {R : Type*} [CommRing R] [Algebra k R] (𝒜 : Γ → Submodule k R) :
    gradedSupport 𝒜 ⊆ (imageMonoid 𝒜 : Set Γ) := by
  rw [imageMonoid_def]; exact AddSubmonoid.subset_closure

theorem mem_imageMonoid_of_mem_piece_ne_zero {k Γ R : Type*} [CommRing k] [AddCommGroup Γ]
    [CommRing R] [Algebra k R] (𝒜 : Γ → Submodule k R) {g : Γ} {r : R} (hr : r ∈ 𝒜 g)
    (hr0 : r ≠ 0) : g ∈ imageMonoid 𝒜 :=
  gradedSupport_subset_imageMonoid 𝒜 (mem_gradedSupport_of_mem_ne_zero hr hr0)

/-! ### Graded Quotient Algebras, Non-Domain Support Counterexample, and Integral Domains -/

/-- Multiplicative compatibility of `quotientPieces` for a homogeneous ideal `I` of `R`. -/
instance instGradedMulQuotientPiecesIdeal {k Γ R : Type*} [CommRing k] [DecidableEq Γ]
    [AddCommGroup Γ] [CommRing R] [Algebra k R] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    (I : Ideal R) (hI : IsGradedSubmodule 𝒜 I) : SetLike.GradedMul (quotientPieces 𝒜 I hI) where
  mul_mem g h x y hx hy := by
    obtain ⟨r, hr, rfl⟩ := (mem_quotientPieces_iff 𝒜 I hI).mp hx
    obtain ⟨s, hs, rfl⟩ := (mem_quotientPieces_iff 𝒜 I hI).mp hy
    change Ideal.Quotient.mk I r * Ideal.Quotient.mk I s ∈ quotientPieces 𝒜 I hI (g + h)
    rw [← map_mul]; exact mk_mem_quotientPieces 𝒜 I hI (SetLike.GradedMul.mul_mem hr hs)

/-- Induced `GradedAlgebra` structure on `R ⧸ I` via `quotientPieces 𝒜 I hI`. -/
noncomputable instance instGradedAlgebraQuotientPiecesIdeal {k Γ R : Type*} [CommRing k]
    [DecidableEq Γ] [AddCommGroup Γ] [CommRing R] [Algebra k R] (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] (I : Ideal R) (hI : IsGradedSubmodule 𝒜 I) :
    GradedAlgebra (quotientPieces 𝒜 I hI) :=
  gradedAlgebraOfDecompositionOfGradedMul (quotientPieces 𝒜 I hI)

/-- Variable weights `deg(X 0) = (1, 0)` and `deg(X 1) = (0, 1)` on `k[x, y]`. -/
def coarseZ2Weight : Fin 2 → ℤ × ℤ := fun i ↦ if i = 0 then (1, 0) else (0, 1)
theorem coarseZ2Weight_def :
    coarseZ2Weight = fun i : Fin 2 ↦ if i = 0 then ((1 : ℤ), (0 : ℤ)) else (0, 1) := by rfl
@[simp] theorem coarseZ2Weight_zero : coarseZ2Weight 0 = (1, 0) := by rfl
@[simp] theorem coarseZ2Weight_one : coarseZ2Weight 1 = (0, 1) := by rfl

/-- The coarse `ℤ × ℤ`-grading on `MvPolynomial (Fin 2) k`. -/
noncomputable def coarseZ2PolyGrading (k : Type*) [CommRing k] :
    (ℤ × ℤ) → Submodule k (MvPolynomial (Fin 2) k) :=
  MvPolynomial.weightedHomogeneousSubmodule k coarseZ2Weight
theorem coarseZ2PolyGrading_def (k : Type*) [CommRing k] :
    coarseZ2PolyGrading k = MvPolynomial.weightedHomogeneousSubmodule k coarseZ2Weight := by rfl
@[simp] theorem mem_coarseZ2PolyGrading_iff {k : Type*} [CommRing k] {d : ℤ × ℤ}
    {f : MvPolynomial (Fin 2) k} :
    f ∈ coarseZ2PolyGrading k d ↔ f.IsWeightedHomogeneous coarseZ2Weight d := by
  rw [coarseZ2PolyGrading_def]
  exact MvPolynomial.mem_weightedHomogeneousSubmodule k coarseZ2Weight d f

noncomputable instance instGradedAlgebraCoarseZ2PolyGrading (k : Type*) [CommRing k] :
    GradedAlgebra (coarseZ2PolyGrading k) := by
  rw [coarseZ2PolyGrading_def]; exact MvPolynomial.weightedGradedAlgebra k coarseZ2Weight

/-- The principal monomial ideal `(x y)` inside `k[x, y]`. -/
noncomputable def coarseZ2Ideal (k : Type*) [CommRing k] : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1}
theorem coarseZ2Ideal_def (k : Type*) [CommRing k] :
    coarseZ2Ideal k = Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1} := by rfl

theorem isHomogeneous_coarseZ2Ideal (k : Type*) [CommRing k] :
    (coarseZ2Ideal k).IsHomogeneous (coarseZ2PolyGrading k) := by
  rw [coarseZ2Ideal_def]
  refine Ideal.homogeneous_span (coarseZ2PolyGrading k) _ fun f hf ↦ ?_
  rw [Set.mem_singleton_iff] at hf; subst hf
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∈ coarseZ2PolyGrading k (1, 0) := by
    rw [mem_coarseZ2PolyGrading_iff]
    simpa using MvPolynomial.isWeightedHomogeneous_X k coarseZ2Weight (0 : Fin 2)
  have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∈ coarseZ2PolyGrading k (0, 1) := by
    rw [mem_coarseZ2PolyGrading_iff]
    simpa using MvPolynomial.isWeightedHomogeneous_X k coarseZ2Weight (1 : Fin 2)
  exact ⟨(1, 1), by simpa using SetLike.GradedMul.mul_mem h0 h1⟩

/-- The quotient `k`-algebra `k[x, y] / (x y)` whose `ℤ × ℤ`-support is not additively closed. -/
abbrev coarseZ2Quotient (k : Type*) [Field k] : Type _ :=
  MvPolynomial (Fin 2) k ⧸ coarseZ2Ideal k

/-- Induced `ℤ × ℤ`-grading on `coarseZ2Quotient k = k[x, y] / (x y)`. -/
noncomputable def coarseZ2QuotientGrading (k : Type*) [Field k] :
    (ℤ × ℤ) → Submodule k (coarseZ2Quotient k) :=
  quotientPieces (coarseZ2PolyGrading k) (coarseZ2Ideal k)
    ((isGradedSubmodule_ideal_iff (coarseZ2PolyGrading k) (coarseZ2Ideal k)).mpr
      (isHomogeneous_coarseZ2Ideal k))
theorem coarseZ2QuotientGrading_def (k : Type*) [Field k] :
    coarseZ2QuotientGrading k =
      quotientPieces (coarseZ2PolyGrading k) (coarseZ2Ideal k)
        ((isGradedSubmodule_ideal_iff (coarseZ2PolyGrading k) (coarseZ2Ideal k)).mpr
          (isHomogeneous_coarseZ2Ideal k)) := by rfl

noncomputable instance instGradedAlgebraCoarseZ2QuotientGrading (k : Type*) [Field k] :
    GradedAlgebra (coarseZ2QuotientGrading k) := by
  rw [coarseZ2QuotientGrading_def]; infer_instance

private theorem weight_coarseZ2Weight (d : Fin 2 →₀ ℕ) :
    Finsupp.weight coarseZ2Weight d = ((d 0 : ℤ), (d 1 : ℤ)) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype d (fun i c ↦ c • coarseZ2Weight i)
    (fun i ↦ zero_smul ℕ (coarseZ2Weight i)), Fin.sum_univ_two]; simp

theorem one_zero_mem_gradedSupport_coarseZ2QuotientGrading (k : Type*) [Field k] :
    ((1 : ℤ), (0 : ℤ)) ∈ gradedSupport (coarseZ2QuotientGrading k) := by
  refine mem_gradedSupport_of_mem_ne_zero
    (m := Ideal.Quotient.mk (coarseZ2Ideal k) (MvPolynomial.X 0)) ?_ ?_
  · rw [coarseZ2QuotientGrading_def]
    refine mk_mem_quotientPieces (coarseZ2PolyGrading k) (coarseZ2Ideal k) _ ?_
    rw [mem_coarseZ2PolyGrading_iff]
    simpa using MvPolynomial.isWeightedHomogeneous_X k coarseZ2Weight (0 : Fin 2)
  · intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, coarseZ2Ideal_def, Ideal.mem_span_singleton] at h0
    obtain ⟨g, hg⟩ := h0
    have hev := congrArg (MvPolynomial.aeval ![(1 : k), 0]) hg; simp at hev

theorem zero_one_mem_gradedSupport_coarseZ2QuotientGrading (k : Type*) [Field k] :
    ((0 : ℤ), (1 : ℤ)) ∈ gradedSupport (coarseZ2QuotientGrading k) := by
  refine mem_gradedSupport_of_mem_ne_zero
    (m := Ideal.Quotient.mk (coarseZ2Ideal k) (MvPolynomial.X 1)) ?_ ?_
  · rw [coarseZ2QuotientGrading_def]
    refine mk_mem_quotientPieces (coarseZ2PolyGrading k) (coarseZ2Ideal k) _ ?_
    rw [mem_coarseZ2PolyGrading_iff]
    simpa using MvPolynomial.isWeightedHomogeneous_X k coarseZ2Weight (1 : Fin 2)
  · intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, coarseZ2Ideal_def, Ideal.mem_span_singleton] at h0
    obtain ⟨g, hg⟩ := h0
    have hev := congrArg (MvPolynomial.aeval ![(0 : k), 1]) hg; simp at hev

theorem one_one_notMem_gradedSupport_coarseZ2QuotientGrading (k : Type*) [Field k] :
    ((1 : ℤ), (1 : ℤ)) ∉ gradedSupport (coarseZ2QuotientGrading k) := by
  rw [mem_gradedSupport_iff, not_not, Submodule.eq_bot_iff]; intro y hy
  rw [coarseZ2QuotientGrading_def, mem_quotientPieces_iff] at hy
  obtain ⟨f, hf, rfl⟩ := hy
  rw [mem_coarseZ2PolyGrading_iff] at hf
  change Ideal.Quotient.mk (coarseZ2Ideal k) f = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, f.as_sum]
  refine Ideal.sum_mem _ fun d hd ↦ ?_
  have hwt : Finsupp.weight coarseZ2Weight d = (1, 1) := hf (MvPolynomial.mem_support_iff.mp hd)
  rw [weight_coarseZ2Weight, Prod.mk.injEq] at hwt
  have hdeq : d = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp [Int.ofNat.inj hwt.1, Int.ofNat.inj hwt.2]
  rw [hdeq, coarseZ2Ideal_def, Ideal.mem_span_singleton]
  refine ⟨MvPolynomial.C (f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)), ?_⟩
  rw [mul_comm _ (MvPolynomial.C _), MvPolynomial.C_mul', MvPolynomial.X, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

theorem one_one_mem_imageMonoid_diff_gradedSupport_coarseZ2QuotientGrading (k : Type*) [Field k] :
    ((1 : ℤ), (1 : ℤ)) ∈
      (imageMonoid (coarseZ2QuotientGrading k) : Set (ℤ × ℤ)) \
        gradedSupport (coarseZ2QuotientGrading k) := by
  refine ⟨?_, one_one_notMem_gradedSupport_coarseZ2QuotientGrading k⟩
  have h10 := gradedSupport_subset_imageMonoid _
    (one_zero_mem_gradedSupport_coarseZ2QuotientGrading k)
  have h01 := gradedSupport_subset_imageMonoid _
    (zero_one_mem_gradedSupport_coarseZ2QuotientGrading k)
  simpa using (imageMonoid (coarseZ2QuotientGrading k)).add_mem h10 h01

/-- When `R` is an integral domain, `imageMonoid 𝒜` coincides as a set with `gradedSupport 𝒜`. -/
theorem coe_imageMonoid_eq_gradedSupport {k Γ R : Type*} [CommRing k] [DecidableEq Γ]
    [AddCommGroup Γ] [CommRing R] [IsDomain R] [Algebra k R] (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] : (imageMonoid 𝒜 : Set Γ) = gradedSupport 𝒜 := by
  apply Set.Subset.antisymm _ (gradedSupport_subset_imageMonoid 𝒜)
  let S : AddSubmonoid Γ :=
    { carrier := gradedSupport 𝒜, zero_mem' := zero_mem_gradedSupport 𝒜
      add_mem' := fun {g h} hg hh ↦ by
        obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff _).mp (mem_gradedSupport_iff.mp hg)
        obtain ⟨s, hs, hs0⟩ := (Submodule.ne_bot_iff _).mp (mem_gradedSupport_iff.mp hh)
        exact mem_gradedSupport_of_mem_ne_zero (SetLike.GradedMul.mul_mem hr hs)
          (mul_ne_zero hr0 hs0) }
  change (imageMonoid 𝒜 : Set Γ) ⊆ (S : Set Γ)
  rw [imageMonoid_def]; exact AddSubmonoid.closure_le.mpr Set.Subset.rfl

/-- In an integral domain `R`, `g ∈ imageMonoid 𝒜` if and only if `𝒜 g ≠ ⊥`. -/
theorem mem_imageMonoid_iff_mem_gradedSupport {k Γ R : Type*} [CommRing k] [DecidableEq Γ]
    [AddCommGroup Γ] [CommRing R] [IsDomain R] [Algebra k R] (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] {g : Γ} : g ∈ imageMonoid 𝒜 ↔ 𝒜 g ≠ ⊥ := by
  rw [← SetLike.mem_coe, coe_imageMonoid_eq_gradedSupport, mem_gradedSupport_iff]

/-! ### Connected and PDCF `Γ`-Graded `k`-Algebras -/

/-- A `Γ`-graded `k`-algebra `R` is connected if `R` is nontrivial and its degree-zero subalgebra
`degreeZeroSubalgebra 𝒜` equals `⊥` (`𝒜 0 = k`). -/
def IsConnectedGradedAlgebra {k : Type*} [Field k] {Γ : Type*} [DecidableEq Γ] [AddCommGroup Γ]
    {R : Type*} [CommRing R] [Algebra k R] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] : Prop :=
  Nontrivial R ∧ degreeZeroSubalgebra 𝒜 = ⊥
theorem isConnectedGradedAlgebra_def {k : Type*} [Field k] {Γ : Type*} [DecidableEq Γ]
    [AddCommGroup Γ] {R : Type*} [CommRing R] [Algebra k R] (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] :
    IsConnectedGradedAlgebra 𝒜 = (Nontrivial R ∧ degreeZeroSubalgebra 𝒜 = ⊥) := by rfl

@[simp] theorem isConnectedGradedAlgebra_iff {k : Type*} [Field k] {Γ : Type*} [DecidableEq Γ]
    [AddCommGroup Γ] {R : Type*} [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R}
    [GradedAlgebra 𝒜] :
    IsConnectedGradedAlgebra 𝒜 ↔ Nontrivial R ∧ ∀ r ∈ 𝒜 0, r ∈ Set.range (algebraMap k R) := by
  rw [isConnectedGradedAlgebra_def]
  refine and_congr_right fun _ ↦ ⟨fun hbot r hr ↦ ?_, fun hsurj ↦ ?_⟩
  · have hm : r ∈ (⊥ : Subalgebra k R) := hbot ▸ (mem_degreeZeroSubalgebra_iff 𝒜).mpr hr
    exact Algebra.mem_bot.mp hm
  · ext r; rw [mem_degreeZeroSubalgebra_iff, Algebra.mem_bot]
    exact ⟨fun hr ↦ hsurj r hr, fun ⟨c, hc⟩ ↦ hc ▸ algebraMap_mem_degreeZero 𝒜 c⟩

theorem IsConnectedGradedAlgebra.nontrivial {k Γ R : Type*} [Field k] [DecidableEq Γ]
    [AddCommGroup Γ] [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
    (h : IsConnectedGradedAlgebra 𝒜) : Nontrivial R := h.1

theorem IsConnectedGradedAlgebra.degreeZeroSubalgebra_eq_bot {k Γ R : Type*} [Field k]
    [DecidableEq Γ] [AddCommGroup Γ] [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R}
    [GradedAlgebra 𝒜] (h : IsConnectedGradedAlgebra 𝒜) : degreeZeroSubalgebra 𝒜 = ⊥ := h.2

theorem IsConnectedGradedAlgebra.mem_range_algebraMap {k Γ R : Type*} [Field k] [DecidableEq Γ]
    [AddCommGroup Γ] [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
    (h : IsConnectedGradedAlgebra 𝒜) {r : R} (hr : r ∈ 𝒜 0) :
    r ∈ Set.range (algebraMap k R) :=
  (isConnectedGradedAlgebra_iff.mp h).2 r hr

/-- Canonical `k`-linear equivalence `k ≃ₗ[k] 𝒜 0` for a connected `Γ`-graded `k`-algebra. -/
noncomputable def degreeZeroLinearEquiv {k Γ R : Type*} [Field k] [DecidableEq Γ]
    [AddCommGroup Γ] [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
    (h : IsConnectedGradedAlgebra 𝒜) : k ≃ₗ[k] 𝒜 0 := by
  have : Nontrivial R := h.nontrivial
  refine LinearEquiv.ofBijective
    { toFun := fun c ↦ ⟨algebraMap k R c, algebraMap_mem_degreeZero 𝒜 c⟩
      map_add' := fun a b ↦ Subtype.ext (map_add (algebraMap k R) a b)
      map_smul' := fun a b ↦ Subtype.ext <| by simp [Algebra.smul_def] }
    ⟨fun a b hab ↦ (algebraMap k R).injective (congrArg Subtype.val hab),
      fun x ↦ let ⟨c, hc⟩ := h.mem_range_algebraMap x.2; ⟨c, Subtype.ext hc⟩⟩

@[simp] theorem coe_degreeZeroLinearEquiv_apply {k Γ R : Type*} [Field k] [DecidableEq Γ]
    [AddCommGroup Γ] [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
    (h : IsConnectedGradedAlgebra 𝒜) (c : k) :
    (degreeZeroLinearEquiv h c : R) = algebraMap k R c := by rfl

@[simp] theorem algebraMap_degreeZeroLinearEquiv_symm {k Γ R : Type*} [Field k] [DecidableEq Γ]
    [AddCommGroup Γ] [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
    (h : IsConnectedGradedAlgebra 𝒜) (x : 𝒜 0) :
    algebraMap k R ((degreeZeroLinearEquiv h).symm x) = (x : R) := by
  have hx := congrArg Subtype.val ((degreeZeroLinearEquiv h).apply_symm_apply x)
  rwa [coe_degreeZeroLinearEquiv_apply] at hx

theorem IsConnectedGradedAlgebra.finrank_zero {k Γ R : Type*} [Field k] [DecidableEq Γ]
    [AddCommGroup Γ] [CommRing R] [Algebra k R] {𝒜 : Γ → Submodule k R} [GradedAlgebra 𝒜]
    (h : IsConnectedGradedAlgebra 𝒜) : Module.finrank k (𝒜 0) = 1 := by
  rw [← (degreeZeroLinearEquiv h).finrank_eq, CommSemiring.finrank_self]

private theorem pow_mem_graded {k Γ R : Type*} [CommRing k] [DecidableEq Γ] [AddCommGroup Γ]
    [CommRing R] [Algebra k R] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] {g : Γ} {r : R}
    (hr : r ∈ 𝒜 g) : ∀ n : ℕ, r ^ n ∈ 𝒜 (n • g)
  | 0 => by simpa using one_mem_degreeZero 𝒜
  | n + 1 => by
    rw [pow_succ, add_nsmul, one_nsmul]
    exact SetLike.GradedMul.mul_mem (pow_mem_graded 𝒜 hr n) hr

private theorem nsmul_injective_of_isPointed {Γ : Type*} [AddCommGroup Γ] {Q : AddSubmonoid Γ}
    (hpt : IsPointedSubmonoid Q) {q : Γ} (hqQ : q ∈ Q) (hq0 : q ≠ 0) :
    Function.Injective (fun m : ℕ ↦ m • q) := by
  have hstep : ∀ a b : ℕ, a < b → a • q = b • q → False := fun a b hab heq ↦ by
    have hd_pos : 1 ≤ b - a := Nat.le_sub_of_add_le' (Nat.succ_le_of_lt hab)
    have hsub0 : (b - a) • q = 0 := add_left_cancel
      (by rw [← add_nsmul, Nat.add_sub_of_le hab.le, ← heq, add_zero])
    have hd_split : q + (b - a - 1) • q = 0 := by
      have h2 : (1 + (b - a - 1)) • q = (b - a) • q := by rw [Nat.add_sub_cancel' hd_pos]
      rwa [add_nsmul, one_nsmul, hsub0] at h2
    exact hq0 ((isPointedSubmonoid_iff.mp hpt hqQ (Q.nsmul_mem hqQ _) hd_split).1)
  intro a b heq
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact False.elim (hstep a b hab heq)
  · rfl
  · exact False.elim (hstep b a hba heq.symm)

/-- Let `R` be a connected `Γ`-graded `k`-algebra whose image monoid `Q` is pointed and
downward finite. If `S ⊆ R` is a set of homogeneous elements generating `R` as a `k`-algebra such
that `R_g ∩ S` is finite for every `g ∈ Γ`, then `R` is finite-dimensionally graded. -/
theorem isFiniteDimGraded_of_homogeneous_adjoin_eq_top {k : Type*} [Field k] {Γ : Type*}
    [DecidableEq Γ] [AddCommGroup Γ] {R : Type*} [CommRing R] [Algebra k R]
    (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] (hconn : IsConnectedGradedAlgebra 𝒜)
    (hpt : IsPointedSubmonoid (imageMonoid 𝒜))
    (hdf : IsConeDownwardFinite (imageMonoid 𝒜) (imageMonoid 𝒜 : Set Γ)) {S : Set R}
    (hS_hom : ∀ s ∈ S, ∃ g : Γ, s ∈ 𝒜 g) (hS_gen : Algebra.adjoin k S = ⊤)
    (hS_fin : ∀ g : Γ, ((𝒜 g : Set R) ∩ S).Finite) : IsFiniteDimGraded 𝒜 := by
  classical
  let Q : AddSubmonoid Γ := imageMonoid 𝒜
  let Spos : Set R := {s ∈ S | s ≠ 0 ∧ s ∉ 𝒜 0}
  have hadj_pos : Algebra.adjoin k Spos = ⊤ := by
    rw [eq_top_iff, ← hS_gen, Algebra.adjoin_le_iff]; intro s hs
    by_cases hs0 : s = 0
    · rw [hs0]; exact Subalgebra.zero_mem _
    · by_cases hdeg0 : s ∈ 𝒜 0
      · obtain ⟨c, rfl⟩ := hconn.mem_range_algebraMap hdeg0; exact Subalgebra.algebraMap_mem _ c
      · exact Algebra.subset_adjoin ⟨hs, hs0, hdeg0⟩
  let deg : Spos → Γ := fun s ↦ (hS_hom s.1 s.2.1).choose
  have hdeg_mem : ∀ s : Spos, (s : R) ∈ 𝒜 (deg s) := fun s ↦ (hS_hom s.1 s.2.1).choose_spec
  have hdeg_Q : ∀ s : Spos, deg s ∈ Q :=
    fun s ↦ mem_imageMonoid_of_mem_piece_ne_zero 𝒜 (hdeg_mem s) s.2.2.1
  have hdeg_ne : ∀ s : Spos, deg s ≠ 0 := fun s h0 ↦ s.2.2.2 (h0 ▸ hdeg_mem s)
  let monom : (Spos →₀ ℕ) → R := fun e ↦ e.prod fun s l ↦ (s : R) ^ l
  let wt : (Spos →₀ ℕ) → Γ := fun e ↦ e.sum fun s l ↦ l • deg s
  have hmonom_add : ∀ e₁ e₂ : Spos →₀ ℕ, monom (e₁ + e₂) = monom e₁ * monom e₂ :=
    fun e₁ e₂ ↦ Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
  have hmonom_deg : ∀ e : Spos →₀ ℕ, monom e ∈ 𝒜 (wt e) := fun e ↦ by
    induction e using Finsupp.induction with
    | zero => change (1 : R) ∈ 𝒜 0; exact one_mem_degreeZero 𝒜
    | single_add s l e' _ _ ih =>
      have hwt : wt (Finsupp.single s l + e') = l • deg s + wt e' := by
        dsimp only [wt]
        rw [Finsupp.sum_add_index' (fun t ↦ zero_smul ℕ (deg t))
          (fun t b₁ b₂ ↦ add_nsmul (deg t) b₁ b₂), Finsupp.sum_single_index (zero_nsmul (deg s))]
      have hms : monom (Finsupp.single s l) = (s : R) ^ l :=
        Finsupp.prod_single_index (pow_zero (s : R))
      rw [hmonom_add, hwt, hms]
      exact SetLike.GradedMul.mul_mem (pow_mem_graded 𝒜 (hdeg_mem s) l) ih
  have hspan_all : ∀ r : R, r ∈ Submodule.span k (Set.range monom) := by
    let M : Submonoid R :=
      { carrier := Set.range monom, one_mem' := ⟨0, Finsupp.prod_zero_index⟩
        mul_mem' := by rintro _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩; exact ⟨e₁ + e₂, hmonom_add e₁ e₂⟩ }
    have hclos : (Submonoid.closure Spos : Set R) ⊆ Set.range monom := by
      change (Submonoid.closure Spos : Set R) ⊆ (M : Set R)
      exact Submonoid.closure_le.mpr fun s hs ↦ ⟨Finsupp.single ⟨s, hs⟩ 1, by simp [monom]⟩
    intro r
    have hr : r ∈ Algebra.adjoin k Spos := hadj_pos.symm ▸ trivial
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hr
    exact Submodule.span_mono hclos hr
  rw [isFiniteDimGraded_iff]; intro q
  let E : Set (Spos →₀ ℕ) := {e : Spos →₀ ℕ | wt e = q}
  have hE_fin : E.Finite := by
    let Dq : Set Γ := {p ∈ (Q : Set Γ) | coneLE Q p q}
    have hDq_fin : Dq.Finite := isConeDownwardFinite_iff.mp hdf q
    let N : ℕ := hDq_fin.toFinset.card
    let Tq : Set Spos := {s : Spos | deg s ∈ Dq}
    have hTq_fin : Tq.Finite :=
      ((hDq_fin.biUnion fun p _ ↦ hS_fin p).preimage Subtype.val_injective.injOn).subset
        fun s hs ↦ Set.mem_biUnion hs ⟨hdeg_mem s, s.2.1⟩
    have he_supp_mem : ∀ e ∈ E, ∀ s ∈ e.support, ∀ m ≤ e s, m • deg s ∈ Dq := by
      intro e he s hs m hm
      refine ⟨Q.nsmul_mem (hdeg_Q s) m, coneLE_iff_sub_mem.mpr ?_⟩
      have hsum_split : q = (e s) • deg s + ∑ t ∈ e.support.erase s, (e t) • deg t := by
        rw [← he]; exact (Finset.add_sum_erase e.support (fun t ↦ (e t) • deg t) hs).symm
      have hsub_eq : q - m • deg s =
          (e s - m) • deg s + ∑ t ∈ e.support.erase s, (e t) • deg t := by
        conv_lhs => rw [hsum_split, (Nat.add_sub_of_le hm).symm, add_nsmul]
        abel
      rw [hsub_eq]
      exact Q.add_mem (Q.nsmul_mem (hdeg_Q s) _)
        (Q.sum_mem fun t _ ↦ Q.nsmul_mem (hdeg_Q t) _)
    have he_supp : ∀ e ∈ E, ∀ s ∈ e.support, s ∈ Tq := fun e he s hs ↦ by
      have hpos : 1 ≤ e s := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)
      change deg s ∈ Dq; simpa using he_supp_mem e he s hs 1 hpos
    have he_bound : ∀ e ∈ E, ∀ s : Spos, e s < N + 1 := fun e he s ↦ by
      by_cases hs : s ∈ e.support
      · have hinj := nsmul_injective_of_isPointed hpt (hdeg_Q s) (hdeg_ne s)
        have himg : (Finset.range (e s + 1)).image (fun m ↦ m • deg s) ⊆ hDq_fin.toFinset := by
          intro p hp; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
          exact hDq_fin.mem_toFinset.mpr
            (he_supp_mem e he s hs m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))
        have hc := Finset.card_le_card himg
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hc; omega
      · rw [Finsupp.notMem_support_iff.mp hs]; omega
    let _ : Fintype Tq := hTq_fin.fintype
    let res : E → (Tq → Fin (N + 1)) := fun e s ↦ ⟨e.1 s.1, he_bound e.1 e.2 s.1⟩
    have hres_inj : Function.Injective res := fun e₁ e₂ hres ↦ by
      ext s
      by_cases hs : s ∈ Tq
      · exact congrArg Fin.val (congrFun hres ⟨s, hs⟩)
      · rw [Finsupp.notMem_support_iff.mp fun h ↦ hs (he_supp e₁.1 e₁.2 s h),
          Finsupp.notMem_support_iff.mp fun h ↦ hs (he_supp e₂.1 e₂.2 s h)]
    have : Finite E := Finite.of_injective res hres_inj
    exact Set.toFinite E
  let gen : E → 𝒜 q := fun e ↦ ⟨monom e.1, e.2 ▸ hmonom_deg e.1⟩
  let proj : R →ₗ[k] 𝒜 q :=
    (DirectSum.component k Γ (fun g ↦ 𝒜 g) q).comp (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
  have hproj_mem : ∀ r ∈ Submodule.span k (Set.range monom),
      proj r ∈ Submodule.span k (Set.range gen) := fun r hr ↦ by
    induction hr using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨e, rfl⟩ := hy
      by_cases he : wt e = q
      · rw [show proj (monom e) = gen ⟨e, he⟩ from
          Subtype.ext (DirectSum.decompose_of_mem_same 𝒜 (he ▸ hmonom_deg e))]
        exact Submodule.subset_span ⟨⟨e, he⟩, rfl⟩
      · rw [show proj (monom e) = 0 from
          Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 (hmonom_deg e) he)]
        exact Submodule.zero_mem _
    | zero => simp
    | add _ _ _ _ ihu ihv => rw [map_add]; exact Submodule.add_mem _ ihu ihv
    | smul c _ _ ihu => rw [map_smul]; exact Submodule.smul_mem _ c ihu
  have hspan_piece : Submodule.span k (Set.range gen) = ⊤ := eq_top_iff.mpr fun x _ ↦
    (Subtype.ext (DirectSum.decompose_of_mem_same 𝒜 x.2) : proj (x : R) = x) ▸
      hproj_mem (x : R) (hspan_all (x : R))
  have : Finite E := hE_fin.to_subtype
  have : FiniteDimensional k (Submodule.span k (Set.range gen)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range gen)
  exact Module.Finite.equiv (LinearEquiv.ofTop _ hspan_piece)

/-- A `Γ`-graded `k`-algebra `R` is PDCF if it is connected, finite-dimensionally graded, and its
image monoid is pointed and downward finite. -/
class IsPDCFAlgebra {k : Type*} [Field k] {Γ : Type*} [DecidableEq Γ] [AddCommGroup Γ]
    {R : Type*} [CommRing R] [Algebra k R] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] : Prop where
  /-- `R` is connected (`Nontrivial R` and `degreeZeroSubalgebra 𝒜 = ⊥`). -/
  connected : IsConnectedGradedAlgebra 𝒜
  /-- Every homogeneous piece `𝒜 g` is finite-dimensional over `k`. -/
  finiteDimGraded : IsFiniteDimGraded 𝒜
  /-- The image monoid `Q` of `𝒜` is pointed. -/
  pointed_imageMonoid : IsPointedSubmonoid (imageMonoid 𝒜)
  /-- The image monoid `Q` of `𝒜` is downward finite under `≤_Q`. -/
  downwardFinite_imageMonoid : IsConeDownwardFinite (imageMonoid 𝒜) (imageMonoid 𝒜 : Set Γ)

theorem IsPDCFAlgebra.nontrivial {k Γ R : Type*} [Field k] [DecidableEq Γ] [AddCommGroup Γ]
    [CommRing R] [Algebra k R] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] :
    Nontrivial R := (IsPDCFAlgebra.connected (𝒜 := 𝒜)).nontrivial

theorem IsPDCFAlgebra.finrank_zero {k Γ R : Type*} [Field k] [DecidableEq Γ] [AddCommGroup Γ]
    [CommRing R] [Algebra k R] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] :
    Module.finrank k (𝒜 0) = 1 := (IsPDCFAlgebra.connected (𝒜 := 𝒜)).finrank_zero

theorem isInternal_ite_zero_top_bot {k Γ M : Type*} [CommRing k] [DecidableEq Γ]
    [AddCommGroup Γ] [AddCommGroup M] [Module k M] :
    DirectSum.IsInternal (fun g : Γ ↦ if g = 0 then (⊤ : Submodule k M) else ⊥) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_
    (eq_top_iff.mpr (le_iSup_of_le (0 : Γ) (by simp)))
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s v hv hv0 i hi
  by_cases hi0 : i = 0
  · subst hi0
    refine (Finset.sum_eq_single 0 (fun j hj hj0 ↦ ?_) (fun hnot ↦ absurd hi hnot)).symm.trans hv0
    have h := hv j hj
    rwa [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hj0, Submodule.mem_bot] at h
  · have h := hv i hi
    rwa [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hi0, Submodule.mem_bot] at h

/-- The trivial `Γ`-grading on `k` concentrated in degree `0` (`k_0 = k` and `k_g = 0` for
`g ≠ 0`). -/
def fieldTrivialGrading (k : Type*) [CommRing k] (Γ : Type*) [DecidableEq Γ] [AddCommGroup Γ] :
    Γ → Submodule k k := fun g ↦ if g = 0 then ⊤ else ⊥
theorem fieldTrivialGrading_def (k : Type*) [CommRing k] (Γ : Type*) [DecidableEq Γ]
    [AddCommGroup Γ] : fieldTrivialGrading k Γ = fun g ↦ if g = 0 then ⊤ else ⊥ := by rfl
@[simp] theorem fieldTrivialGrading_zero (k : Type*) [CommRing k] (Γ : Type*) [DecidableEq Γ]
    [AddCommGroup Γ] : fieldTrivialGrading k Γ 0 = ⊤ := by simp [fieldTrivialGrading_def]
theorem fieldTrivialGrading_of_ne (k : Type*) [CommRing k] (Γ : Type*) [DecidableEq Γ]
    [AddCommGroup Γ] {g : Γ} (hg : g ≠ 0) : fieldTrivialGrading k Γ g = ⊥ := by
  simp [fieldTrivialGrading_def, hg]
@[simp] theorem mem_fieldTrivialGrading_iff {k Γ : Type*} [CommRing k] [DecidableEq Γ]
    [AddCommGroup Γ] {g : Γ} {c : k} : c ∈ fieldTrivialGrading k Γ g ↔ g = 0 ∨ c = 0 := by
  by_cases hg : g = 0 <;> simp [fieldTrivialGrading_def, hg]

theorem isInternal_fieldTrivialGrading (k : Type*) [CommRing k] (Γ : Type*) [DecidableEq Γ]
    [AddCommGroup Γ] : DirectSum.IsInternal (fieldTrivialGrading k Γ) := by
  rw [fieldTrivialGrading_def]; exact isInternal_ite_zero_top_bot

noncomputable instance instDecompositionFieldTrivialGrading (k : Type*) [CommRing k] (Γ : Type*)
    [DecidableEq Γ] [AddCommGroup Γ] : DirectSum.Decomposition (fieldTrivialGrading k Γ) :=
  (isInternal_fieldTrivialGrading k Γ).chooseDecomposition

instance instGradedMulFieldTrivialGrading (k : Type*) [CommRing k] (Γ : Type*) [DecidableEq Γ]
    [AddCommGroup Γ] : SetLike.GradedMul (fieldTrivialGrading k Γ) where
  mul_mem i j x y hx hy := by
    rcases mem_fieldTrivialGrading_iff.mp hx with rfl | rfl
    · rcases mem_fieldTrivialGrading_iff.mp hy with rfl | rfl
      · simp
      · simp
    · simp

noncomputable instance instGradedAlgebraFieldTrivialGrading (k : Type*) [CommRing k] (Γ : Type*)
    [DecidableEq Γ] [AddCommGroup Γ] : GradedAlgebra (fieldTrivialGrading k Γ) :=
  gradedAlgebraOfDecompositionOfGradedMul (fieldTrivialGrading k Γ)

@[simp] theorem gradedSupport_fieldTrivialGrading (k : Type*) [Field k] (Γ : Type*)
    [DecidableEq Γ] [AddCommGroup Γ] : gradedSupport (fieldTrivialGrading k Γ) = {0} := by
  ext g
  by_cases hg : g = 0
  · subst hg; exact iff_of_true (zero_mem_gradedSupport (fieldTrivialGrading k Γ)) rfl
  · simp [fieldTrivialGrading_of_ne k Γ hg, hg]

@[simp] theorem imageMonoid_fieldTrivialGrading (k : Type*) [Field k] (Γ : Type*)
    [DecidableEq Γ] [AddCommGroup Γ] : imageMonoid (fieldTrivialGrading k Γ) = ⊥ := by
  rw [imageMonoid_def, gradedSupport_fieldTrivialGrading]
  exact le_antisymm (AddSubmonoid.closure_le.mpr (Set.singleton_subset_iff.mpr rfl)) bot_le

instance instIsPDCFAlgebraFieldTrivialGrading (k : Type*) [Field k] (Γ : Type*) [DecidableEq Γ]
    [AddCommGroup Γ] : IsPDCFAlgebra (fieldTrivialGrading k Γ) where
  connected := isConnectedGradedAlgebra_iff.mpr ⟨inferInstance, fun r _ ↦ ⟨r, rfl⟩⟩
  finiteDimGraded _ := inferInstance
  pointed_imageMonoid := by
    rw [imageMonoid_fieldTrivialGrading, isPointedSubmonoid_iff]
    exact fun _ _ hp hq _ ↦ ⟨hp, hq⟩
  downwardFinite_imageMonoid := by
    rw [imageMonoid_fieldTrivialGrading]
    exact (IsConeDownwardFinite.singleton ⊥ (0 : Γ)).mono fun _ hx ↦ hx

/-! ### Column vs. Row Multigradings on the Infinite-Column Cox Polynomial Ring -/

private theorem weight_coxColWeight_mem_nonneg {n : ℕ → ℕ} (α : CoxVar n →₀ ℕ) :
    Finsupp.weight (coxColWeight n) α ∈ nonnegFinsuppSubmonoid := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine nonnegFinsuppSubmonoid.sum_mem fun v _ ↦ ?_
  rw [coxColWeight_apply]
  exact nonnegFinsuppSubmonoid.nsmul_mem
    (mem_nonnegFinsuppSubmonoid_iff.mpr fun j ↦ by simp [Finsupp.single_apply]; split_ifs <;> omega)
    (α v)

theorem imageMonoid_coxColGrading_le (k : Type*) [CommRing k] (n : ℕ → ℕ) :
    imageMonoid (coxColGrading k n) ≤ nonnegFinsuppSubmonoid := by
  rw [imageMonoid_def, AddSubmonoid.closure_le]; intro d hd
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).mp (mem_gradedSupport_iff.mp hd)
  obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hf0
  have hwt : Finsupp.weight (coxColWeight n) α = d :=
    (mem_coxColGrading_iff.mp hf) (MvPolynomial.mem_support_iff.mp hα)
  exact hwt ▸ weight_coxColWeight_mem_nonneg α

/-- When every column has positive bound `1 ≤ n j`, the image monoid of `coxColGrading k n` is
`nonnegFinsuppSubmonoid` (`ℤ_{≥ 0}^{(ℕ)}`). -/
theorem imageMonoid_coxColGrading {k : Type*} [Field k] {n : ℕ → ℕ} (hn : ∀ j : ℕ, 1 ≤ n j) :
    imageMonoid (coxColGrading k n) = nonnegFinsuppSubmonoid := by
  refine le_antisymm (imageMonoid_coxColGrading_le k n) fun d hd ↦ ?_
  induction d using Finsupp.induction with
  | zero => exact (imageMonoid (coxColGrading k n)).zero_mem
  | single_add j c d' hj _ ih =>
    have hc_nn : 0 ≤ c := by
      simpa [Finsupp.notMem_support_iff.mp hj] using mem_nonnegFinsuppSubmonoid_iff.mp hd j
    have hd'_nn : d' ∈ nonnegFinsuppSubmonoid := mem_nonnegFinsuppSubmonoid_iff.mpr fun i ↦ by
      have h := mem_nonnegFinsuppSubmonoid_iff.mp hd i
      by_cases hij : i = j
      · subst hij; rw [Finsupp.notMem_support_iff.mp hj]
      · simpa [Finsupp.single_apply, hij] using h
    lift c to ℕ using hc_nn
    let v : CoxVar n := ⟨(1, j), ⟨le_rfl, hn j⟩⟩
    have hX_mem : Finsupp.single j (1 : ℤ) ∈ imageMonoid (coxColGrading k n) :=
      mem_imageMonoid_of_mem_piece_ne_zero (coxColGrading k n) (X_mem_coxColGrading k n v)
        (MvPolynomial.X_ne_zero v)
    have hsingle : Finsupp.single j (c : ℤ) = c • Finsupp.single j (1 : ℤ) := by
      ext i; simp [Finsupp.single_apply]
    rw [hsingle]
    exact (imageMonoid (coxColGrading k n)).add_mem
      ((imageMonoid (coxColGrading k n)).nsmul_mem hX_mem c) (ih hd'_nn)

theorem isConnectedGradedAlgebra_coxColGrading {k : Type*} [Field k] (n : ℕ → ℕ) :
    IsConnectedGradedAlgebra (coxColGrading k n) := by
  rw [isConnectedGradedAlgebra_iff]; refine ⟨inferInstance, fun f hf ↦ ⟨f.coeff 0, ?_⟩⟩
  rw [mem_coxColGrading_iff] at hf
  rw [MvPolynomial.algebraMap_eq]; conv_rhs => rw [f.as_sum]
  have hsupp : ∀ α ∈ f.support, α = 0 := by
    intro α hα; by_contra hne
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hwt0 : Finsupp.weight (coxColWeight n) α = 0 := hf (MvPolynomial.mem_support_iff.mp hα)
    have heval : (Finsupp.weight (coxColWeight n) α) v.val.2 = 0 := by rw [hwt0]; rfl
    rw [Finsupp.weight_apply, Finsupp.sum,
      ← Finset.add_sum_erase α.support (fun w ↦ (α w) • coxColWeight n w) hv,
      Finsupp.coe_add, Pi.add_apply] at heval
    have h1 : ((α v) • coxColWeight n v) v.val.2 = (α v : ℤ) := by simp
    have h2 : 0 ≤ (∑ w ∈ α.support.erase v, (α w) • coxColWeight n w) v.val.2 := by
      have hmem : (∑ w ∈ α.support.erase v, (α w) • coxColWeight n w) ∈ nonnegFinsuppSubmonoid :=
        nonnegFinsuppSubmonoid.sum_mem fun w _ ↦
          nonnegFinsuppSubmonoid.nsmul_mem
            (mem_nonnegFinsuppSubmonoid_iff.mpr fun j ↦ by
              simp [Finsupp.single_apply]; split_ifs <;> omega) _
      exact mem_nonnegFinsuppSubmonoid_iff.mp hmem v.val.2
    have hv_pos : 1 ≤ α v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    omega
  by_cases h0 : (0 : CoxVar n →₀ ℕ) ∈ f.support
  · rw [Finset.sum_eq_single 0 (fun α hα hne ↦ absurd (hsupp α hα) hne)
      (fun hn0 ↦ absurd h0 hn0), MvPolynomial.monomial_zero']
  · rw [Finset.sum_eq_zero fun α hα ↦ absurd (hsupp α hα ▸ hα) h0,
      MvPolynomial.notMem_support_iff.mp h0, map_zero]

/-- The infinite-column Cox polynomial ring `CoxPolyRing k n` equipped with the column multigrading
`coxColGrading k n` (`deg(x_{i, j}) = e_j`) is a PDCF `(ℕ →₀ ℤ)`-graded `k`-algebra. -/
instance instIsPDCFAlgebraCoxColGrading {k : Type*} [Field k] (n : ℕ → ℕ) :
    IsPDCFAlgebra (coxColGrading k n) := by
  have hQ_le := imageMonoid_coxColGrading_le k n
  have hpt : IsPointedSubmonoid (imageMonoid (coxColGrading k n)) :=
    isPointedSubmonoid_iff.mpr fun _ _ hp hq hpq ↦
      isPointedSubmonoid_iff.mp isPointedSubmonoid_nonnegFinsuppSubmonoid (hQ_le hp) (hQ_le hq) hpq
  have hdf : IsConeDownwardFinite (imageMonoid (coxColGrading k n))
      (imageMonoid (coxColGrading k n) : Set (ℕ →₀ ℤ)) :=
    isConeDownwardFinite_iff.mpr fun p ↦
      (isConeDownwardFinite_iff.mp isConeDownwardFinite_nonnegFinsuppSubmonoid p).subset
        fun _ ⟨hqQ, hle⟩ ↦ ⟨hQ_le hqQ, coneLE_iff_sub_mem.mpr (hQ_le (coneLE_iff_sub_mem.mp hle))⟩
  have hconn := isConnectedGradedAlgebra_coxColGrading (k := k) n
  refine
    { connected := hconn
      finiteDimGraded := isFiniteDimGraded_of_homogeneous_adjoin_eq_top (coxColGrading k n)
        hconn hpt hdf (S := Set.range (MvPolynomial.X : CoxVar n → CoxPolyRing k n))
        (by rintro _ ⟨v, rfl⟩; exact ⟨Finsupp.single v.val.2 1, X_mem_coxColGrading k n v⟩)
        MvPolynomial.adjoin_range_X (fun g ↦ ?_)
      pointed_imageMonoid := hpt
      downwardFinite_imageMonoid := hdf }
  let box : Finset (ℕ × ℕ) := g.support ×ˢ Finset.Icc 1 (g.support.sup n)
  let coord : CoxVar n → ℕ × ℕ := fun v ↦ (v.val.2, v.val.1)
  have hcoord_inj : Function.Injective coord :=
    fun _ _ hab ↦ Subtype.ext (Prod.ext (Prod.mk.inj hab).2 (Prod.mk.inj hab).1)
  have hv_fin : {v : CoxVar n | (MvPolynomial.X v : CoxPolyRing k n) ∈
      coxColGrading k n g}.Finite := by
    refine (box.finite_toSet.preimage hcoord_inj.injOn).subset fun v hv ↦ ?_
    have hwt : Finsupp.single v.val.2 (1 : ℤ) = g := by
      by_contra hne
      exact MvPolynomial.X_ne_zero v
        ((DirectSum.decompose_of_mem_same (coxColGrading k n) hv).symm.trans
          (DirectSum.decompose_of_mem_ne (coxColGrading k n) (X_mem_coxColGrading k n v) hne))
    have hj : v.val.2 ∈ g.support := by
      rw [← hwt, Finsupp.mem_support_iff, Finsupp.single_eq_same]; exact one_ne_zero
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨hj, Finset.mem_Icc.mpr ⟨v.2.1, v.2.2.trans (Finset.le_sup hj)⟩⟩)
  refine (hv_fin.image (MvPolynomial.X : CoxVar n → CoxPolyRing k n)).subset ?_
  rintro _ ⟨hg, v, rfl⟩; exact ⟨v, hg, rfl⟩

/-- Row multidegree weight `deg(x_{i, j}) = e_i` (`Finsupp.single v.val.1 1`). -/
noncomputable def coxRowWeight (n : ℕ → ℕ) : CoxVar n → (ℕ →₀ ℤ) :=
  fun v ↦ Finsupp.single v.val.1 1
theorem coxRowWeight_def (n : ℕ → ℕ) : coxRowWeight n = fun v ↦ Finsupp.single v.val.1 1 := by rfl
@[simp] theorem coxRowWeight_apply (n : ℕ → ℕ) (v : CoxVar n) :
    coxRowWeight n v = Finsupp.single v.val.1 1 := by rfl

/-- The literal row multigrading on `CoxPolyRing k n` induced by `coxRowWeight n`. -/
noncomputable def coxRowGrading (k : Type*) [CommRing k] (n : ℕ → ℕ) :
    (ℕ →₀ ℤ) → Submodule k (CoxPolyRing k n) :=
  MvPolynomial.weightedHomogeneousSubmodule k (coxRowWeight n)
theorem coxRowGrading_def (k : Type*) [CommRing k] (n : ℕ → ℕ) :
    coxRowGrading k n = MvPolynomial.weightedHomogeneousSubmodule k (coxRowWeight n) := by rfl
@[simp] theorem mem_coxRowGrading_iff {k : Type*} [CommRing k] {n : ℕ → ℕ} {d : ℕ →₀ ℤ}
    {f : CoxPolyRing k n} :
    f ∈ coxRowGrading k n d ↔ f.IsWeightedHomogeneous (coxRowWeight n) d := by
  rw [coxRowGrading_def]; exact MvPolynomial.mem_weightedHomogeneousSubmodule k (coxRowWeight n) d f

noncomputable instance instGradedAlgebraCoxRowGrading (k : Type*) [CommRing k] (n : ℕ → ℕ) :
    GradedAlgebra (coxRowGrading k n) := by
  rw [coxRowGrading_def]; exact MvPolynomial.weightedGradedAlgebra k (coxRowWeight n)

theorem X_mem_coxRowGrading (k : Type*) [CommRing k] (n : ℕ → ℕ) (v : CoxVar n) :
    MvPolynomial.X v ∈ coxRowGrading k n (Finsupp.single v.val.1 1) := by
  rw [mem_coxRowGrading_iff]; simpa using MvPolynomial.isWeightedHomogeneous_X k (coxRowWeight n) v

/-- Whenever infinitely many columns satisfy `1 ≤ n j`, the `e_1`-homogeneous piece of
`coxRowGrading k n` contains infinitely many independent row-`1` variables `x_{1, j}` and is not
finite over `k`. -/
theorem not_finite_coxRowGrading_single_one {k : Type*} [Field k] {n : ℕ → ℕ}
    (hinf : {j : ℕ | 1 ≤ n j}.Infinite) :
    ¬ Module.Finite k (coxRowGrading k n (Finsupp.single 1 1)) := by
  classical
  intro hfin
  obtain ⟨F, hF⟩ := Module.Finite.fg_top (R := k) (M := coxRowGrading k n (Finsupp.single 1 1))
  let U : Finset ℕ := F.biUnion fun f ↦
    (f : CoxPolyRing k n).support.biUnion fun α ↦ α.support.image fun v ↦ v.val.2
  obtain ⟨j₀, hj₀, hj₀U⟩ := (hinf.sdiff U.finite_toSet).nonempty
  let v₀ : CoxVar n := ⟨(1, j₀), ⟨le_rfl, hj₀⟩⟩
  let L : coxRowGrading k n (Finsupp.single 1 1) →ₗ[k] k :=
    (MvPolynomial.lcoeff k (Finsupp.single v₀ 1)).comp (coxRowGrading k n _).subtype
  have hF_ker : (F : Set (coxRowGrading k n (Finsupp.single 1 1))) ⊆ LinearMap.ker L := by
    intro f hfF; refine SetLike.mem_coe.mpr (LinearMap.mem_ker.mpr ?_)
    change (f : CoxPolyRing k n).coeff (Finsupp.single v₀ 1) = 0
    by_contra hne
    have hv : v₀ ∈ (Finsupp.single v₀ (1 : ℕ)).support := by simp
    exact hj₀U (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨f, hfF, Finset.mem_biUnion.mpr
      ⟨_, MvPolynomial.mem_support_iff.mpr hne, Finset.mem_image_of_mem _ hv⟩⟩))
  have htop_ker : (⊤ : Submodule k (coxRowGrading k n (Finsupp.single 1 1))) ≤ LinearMap.ker L :=
    hF ▸ Submodule.span_le.mpr hF_ker
  have hx₀_mem : (MvPolynomial.X v₀ : CoxPolyRing k n) ∈
      coxRowGrading k n (Finsupp.single 1 1) := X_mem_coxRowGrading k n v₀
  have hzero : L ⟨MvPolynomial.X v₀, hx₀_mem⟩ = 0 := htop_ker trivial
  have hone : L ⟨MvPolynomial.X v₀, hx₀_mem⟩ = 1 := by simp [L, MvPolynomial.coeff_X]
  exact one_ne_zero (hone.symm.trans hzero)

theorem not_isFiniteDimGraded_coxRowGrading {k : Type*} [Field k] {n : ℕ → ℕ}
    (hinf : {j : ℕ | 1 ≤ n j}.Infinite) : ¬ IsFiniteDimGraded (coxRowGrading k n) :=
  fun h ↦ not_finite_coxRowGrading_single_one (k := k) hinf (h (Finsupp.single 1 1))

theorem not_isPDCFAlgebra_coxRowGrading {k : Type*} [Field k] {n : ℕ → ℕ}
    (hinf : {j : ℕ | 1 ≤ n j}.Infinite) : ¬ IsPDCFAlgebra (coxRowGrading k n) :=
  fun h ↦ not_isFiniteDimGraded_coxRowGrading (k := k) hinf h.finiteDimGraded

theorem infinite_coxColBound_succ : {j : ℕ | 1 ≤ j + 1}.Infinite := by
  have heq : {j : ℕ | 1 ≤ j + 1} = Set.univ := by ext j; simp
  exact heq ▸ Set.infinite_univ

theorem not_finite_coxRowGrading_succ (k : Type*) [Field k] :
    ¬ Module.Finite k (coxRowGrading k (fun j ↦ j + 1) (Finsupp.single 1 1)) :=
  not_finite_coxRowGrading_single_one infinite_coxColBound_succ

theorem not_isFiniteDimGraded_coxRowGrading_succ (k : Type*) [Field k] :
    ¬ IsFiniteDimGraded (coxRowGrading k (fun j ↦ j + 1)) :=
  not_isFiniteDimGraded_coxRowGrading infinite_coxColBound_succ

theorem not_isPDCFAlgebra_coxRowGrading_succ (k : Type*) [Field k] :
    ¬ IsPDCFAlgebra (coxRowGrading k (fun j ↦ j + 1)) :=
  not_isPDCFAlgebra_coxRowGrading infinite_coxColBound_succ

/-! ### Unique Graded Maximal Ideal `R_+` and Graded Residue Field `k` -/

section MaximalGradedIdeal

variable {k Γ R : Type*} [Field k] [DecidableEq Γ] [AddCommGroup Γ] [CommRing R] [Algebra k R]

private noncomputable def degreeZeroLinearMap (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] : R →ₗ[k] k :=
  (degreeZeroLinearEquiv (IsPDCFAlgebra.connected (𝒜 := 𝒜))).symm.toLinearMap.comp
    ((DirectSum.component k Γ (fun g ↦ 𝒜 g) 0).comp (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap)

private theorem algebraMap_degreeZeroLinearMap (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] (r : R) :
    algebraMap k R (degreeZeroLinearMap 𝒜 r) = (DirectSum.decompose 𝒜 r 0 : R) :=
  algebraMap_degreeZeroLinearEquiv_symm (IsPDCFAlgebra.connected (𝒜 := 𝒜))
    (DirectSum.decompose 𝒜 r 0)

private theorem decompose_zero_mul_of_pointed (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] (r s : R) :
    (DirectSum.decompose 𝒜 (r * s) 0 : R) =
      (DirectSum.decompose 𝒜 r 0 : R) * (DirectSum.decompose 𝒜 s 0 : R) := by
  classical
  let Sr := (DirectSum.decompose 𝒜 r).support
  let Ss := (DirectSum.decompose 𝒜 s).support
  have hprod : r * s = ∑ p ∈ Sr, ∑ q ∈ Ss,
      (DirectSum.decompose 𝒜 r p : R) * (DirectSum.decompose 𝒜 s q : R) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 r, ← DirectSum.sum_support_decompose 𝒜 s]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hproj_sum : ∀ (t : Finset Γ) (f : Γ → R),
      (DirectSum.decompose 𝒜 (∑ i ∈ t, f i) 0 : R) =
        ∑ i ∈ t, (DirectSum.decompose 𝒜 (f i) 0 : R) := fun t f ↦ by
    rw [DirectSum.decompose_sum, DirectSum.sum_apply]
    exact map_sum (AddSubmonoidClass.subtype (𝒜 0)) _ _
  rw [hprod, hproj_sum]
  have hterm : ∀ p ∈ Sr,
      (DirectSum.decompose 𝒜 (∑ q ∈ Ss,
        (DirectSum.decompose 𝒜 r p : R) * (DirectSum.decompose 𝒜 s q : R)) 0 : R) =
      if p = 0 then (DirectSum.decompose 𝒜 r 0 : R) * (DirectSum.decompose 𝒜 s 0 : R) else 0 := by
    intro p hp; rw [hproj_sum]
    have hinner : ∀ q ∈ Ss,
        (DirectSum.decompose 𝒜
          ((DirectSum.decompose 𝒜 r p : R) * (DirectSum.decompose 𝒜 s q : R)) 0 : R) =
        if p = 0 ∧ q = 0 then
          (DirectSum.decompose 𝒜 r 0 : R) * (DirectSum.decompose 𝒜 s 0 : R)
        else 0 := fun q hq ↦ by
      have hmul_mem :
          (DirectSum.decompose 𝒜 r p : R) * (DirectSum.decompose 𝒜 s q : R) ∈ 𝒜 (p + q) :=
        SetLike.GradedMul.mul_mem (DirectSum.decompose 𝒜 r p).2 (DirectSum.decompose 𝒜 s q).2
      by_cases hpq : p + q = 0
      · have hrp0 : (DirectSum.decompose 𝒜 r p : R) ≠ 0 :=
          fun h0 ↦ (DFinsupp.mem_support_iff.mp hp) (Subtype.ext h0)
        have hsq0 : (DirectSum.decompose 𝒜 s q : R) ≠ 0 :=
          fun h0 ↦ (DFinsupp.mem_support_iff.mp hq) (Subtype.ext h0)
        obtain ⟨rfl, rfl⟩ := isPointedSubmonoid_iff.mp
          (IsPDCFAlgebra.pointed_imageMonoid (𝒜 := 𝒜))
          (mem_imageMonoid_of_mem_piece_ne_zero 𝒜 (DirectSum.decompose 𝒜 r p).2 hrp0)
          (mem_imageMonoid_of_mem_piece_ne_zero 𝒜 (DirectSum.decompose 𝒜 s q).2 hsq0) hpq
        rw [add_zero] at hmul_mem
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨rfl, rfl⟩ hnot]
        exact DirectSum.decompose_of_mem_same 𝒜 hmul_mem
      · have hnot : ¬ (p = 0 ∧ q = 0) := fun ⟨hp0, hq0⟩ ↦ hpq (by simp [hp0, hq0])
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        exact DirectSum.decompose_of_mem_ne 𝒜 hmul_mem hpq
    rw [Finset.sum_congr rfl hinner]
    by_cases hp0 : p = 0
    · subst hp0; simp only [true_and, Finset.sum_ite_eq' Ss 0]
      split_ifs with h0Ss
      · rfl
      · simp [DFinsupp.notMem_support_iff.mp h0Ss]
    · simp [hp0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Sr 0]
  split_ifs with h0Sr
  · rfl
  · simp [DFinsupp.notMem_support_iff.mp h0Sr]

/-- The degree-zero `k`-algebra projection `(-)_0 : R →ₐ[k] k` of a PDCF `Γ`-graded `k`-algebra. -/
noncomputable def degreeZeroAlgHom (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] :
    R →ₐ[k] k := by
  have : Nontrivial R := IsPDCFAlgebra.nontrivial 𝒜
  refine AlgHom.ofLinearMap (degreeZeroLinearMap 𝒜) ?_ ?_
  · apply (algebraMap k R).injective
    rw [algebraMap_degreeZeroLinearMap, (algebraMap k R).map_one]
    exact DirectSum.decompose_of_mem_same 𝒜 (one_mem_degreeZero 𝒜)
  · intro r s; apply (algebraMap k R).injective
    rw [algebraMap_degreeZeroLinearMap, (algebraMap k R).map_mul, algebraMap_degreeZeroLinearMap,
      algebraMap_degreeZeroLinearMap]
    exact decompose_zero_mul_of_pointed 𝒜 r s

@[simp] theorem algebraMap_degreeZeroAlgHom (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] (r : R) :
    algebraMap k R (degreeZeroAlgHom 𝒜 r) = (DirectSum.decompose 𝒜 r 0 : R) :=
  algebraMap_degreeZeroLinearMap 𝒜 r

theorem degreeZeroAlgHom_algebraMap (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] (c : k) : degreeZeroAlgHom 𝒜 (algebraMap k R c) = c :=
  (degreeZeroAlgHom 𝒜).commutes c

theorem degreeZeroAlgHom_surjective (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] :
    Function.Surjective (degreeZeroAlgHom 𝒜) :=
  fun c ↦ ⟨algebraMap k R c, degreeZeroAlgHom_algebraMap 𝒜 c⟩

theorem degreeZeroAlgHom_of_mem_zero (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]
    {r : R} (hr : r ∈ 𝒜 0) : algebraMap k R (degreeZeroAlgHom 𝒜 r) = r := by
  rw [algebraMap_degreeZeroAlgHom]; exact DirectSum.decompose_of_mem_same 𝒜 hr

theorem degreeZeroAlgHom_of_mem_ne_zero (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] {g : Γ} (hg : g ≠ 0) {r : R} (hr : r ∈ 𝒜 g) :
    degreeZeroAlgHom 𝒜 r = 0 := by
  have : Nontrivial R := IsPDCFAlgebra.nontrivial 𝒜
  apply (algebraMap k R).injective
  rw [algebraMap_degreeZeroAlgHom, map_zero]; exact DirectSum.decompose_of_mem_ne 𝒜 hr hg

/-- `degreeZeroAlgHom 𝒜` is a degree-`0` homogeneous `k`-linear map into `fieldTrivialGrading`. -/
theorem isHomogeneous_degreeZeroAlgHom (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] :
    TauCeti.LinearMap.IsHomogeneous (degreeZeroAlgHom 𝒜).toLinearMap 𝒜
      (fieldTrivialGrading k Γ) 0 := by
  rw [isHomogeneous_zero_iff]; intro g r hr
  by_cases hg : g = 0
  · subst hg; simp
  · simp [degreeZeroAlgHom_of_mem_ne_zero 𝒜 hg hr]

/-- The graded maximal ideal `R_+ := ker((-)_0)` of a PDCF `Γ`-graded `k`-algebra `R`. -/
noncomputable def maximalGradedIdeal (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] : Ideal R := RingHom.ker (degreeZeroAlgHom 𝒜).toRingHom
theorem maximalGradedIdeal_def (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] :
    maximalGradedIdeal 𝒜 = RingHom.ker (degreeZeroAlgHom 𝒜).toRingHom := by rfl

theorem mem_maximalGradedIdeal_iff_degreeZeroAlgHom (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] {r : R} : r ∈ maximalGradedIdeal 𝒜 ↔ degreeZeroAlgHom 𝒜 r = 0 := by
  rw [maximalGradedIdeal_def, RingHom.mem_ker]; rfl

@[simp] theorem mem_maximalGradedIdeal_iff (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] {r : R} :
    r ∈ maximalGradedIdeal 𝒜 ↔ (DirectSum.decompose 𝒜 r 0 : R) = 0 := by
  have : Nontrivial R := IsPDCFAlgebra.nontrivial 𝒜
  rw [mem_maximalGradedIdeal_iff_degreeZeroAlgHom, ← (algebraMap k R).injective.eq_iff,
    algebraMap_degreeZeroAlgHom, map_zero]

theorem mem_maximalGradedIdeal_of_mem_ne_zero (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] {g : Γ} (hg : g ≠ 0) {r : R} (hr : r ∈ 𝒜 g) :
    r ∈ maximalGradedIdeal 𝒜 :=
  (mem_maximalGradedIdeal_iff_degreeZeroAlgHom 𝒜).mpr (degreeZeroAlgHom_of_mem_ne_zero 𝒜 hg hr)

/-- Positive-degree decomposition `R_+ = ⨆_{q >_Q 0} Ideal.span (𝒜 q)`. -/
theorem maximalGradedIdeal_eq_iSup_pos (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] :
    maximalGradedIdeal 𝒜 =
      ⨆ (q : Γ) (_ : coneLT (imageMonoid 𝒜) 0 q), Ideal.span (𝒜 q : Set R) := by
  classical
  refine le_antisymm (fun r hr ↦ ?_)
    (iSup₂_le fun q hlt ↦ Ideal.span_le.mpr fun _ hr ↦
      mem_maximalGradedIdeal_of_mem_ne_zero 𝒜 (coneLT_iff_coneLE_and_ne.mp hlt).2.symm hr)
  rw [mem_maximalGradedIdeal_iff] at hr
  rw [← DirectSum.sum_support_decompose 𝒜 r]
  refine Submodule.sum_mem _ fun q hq ↦ ?_
  have hrq_ne : (DirectSum.decompose 𝒜 r q : R) ≠ 0 :=
    fun h0 ↦ (DFinsupp.mem_support_iff.mp hq) (Subtype.ext h0)
  have hq_ne : q ≠ 0 := fun hq0 ↦ hrq_ne (hq0 ▸ hr)
  have hlt : coneLT (imageMonoid 𝒜) 0 q := coneLT_iff_coneLE_and_ne.mpr
    ⟨zero_coneLE_iff.mpr
      (mem_imageMonoid_of_mem_piece_ne_zero 𝒜 (DirectSum.decompose 𝒜 r q).2 hrq_ne), hq_ne.symm⟩
  exact Submodule.mem_iSup_of_mem q
    (Submodule.mem_iSup_of_mem hlt (Ideal.subset_span (DirectSum.decompose 𝒜 r q).2))

theorem isHomogeneous_maximalGradedIdeal (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] : (maximalGradedIdeal 𝒜).IsHomogeneous 𝒜 := fun g r hr ↦ by
  by_cases hg : g = 0
  · subst hg; rw [mem_maximalGradedIdeal_iff] at hr ⊢
    rw [hr, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
  · exact mem_maximalGradedIdeal_of_mem_ne_zero 𝒜 hg (DirectSum.decompose 𝒜 r g).2

theorem isGradedSubmodule_maximalGradedIdeal (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] : IsGradedSubmodule 𝒜 (maximalGradedIdeal 𝒜) :=
  (isGradedSubmodule_ideal_iff 𝒜 (maximalGradedIdeal 𝒜)).mpr (isHomogeneous_maximalGradedIdeal 𝒜)

instance instIsMaximalMaximalGradedIdeal (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] : (maximalGradedIdeal 𝒜).IsMaximal := by
  rw [maximalGradedIdeal_def]
  exact RingHom.ker_isMaximal_of_surjective (degreeZeroAlgHom 𝒜).toRingHom
    (degreeZeroAlgHom_surjective 𝒜)

theorem isMaximal_maximalGradedIdeal (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] : (maximalGradedIdeal 𝒜).IsMaximal := inferInstance

/-- A homogeneous ideal `I` of a PDCF `Γ`-graded `k`-algebra `R` is proper if and only if
`I ≤ maximalGradedIdeal 𝒜`. -/
theorem ne_top_iff_le_maximalGradedIdeal (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] {I : Ideal R} (hI : I.IsHomogeneous 𝒜) :
    I ≠ ⊤ ↔ I ≤ maximalGradedIdeal 𝒜 := by
  refine ⟨fun hne r hr ↦ ?_,
    fun hle htop ↦ (isMaximal_maximalGradedIdeal 𝒜).ne_top (top_unique (htop ▸ hle))⟩
  rw [mem_maximalGradedIdeal_iff]
  have hr0I : (DirectSum.decompose 𝒜 r 0 : R) ∈ I := hI 0 hr
  obtain ⟨c, hc⟩ := (IsPDCFAlgebra.connected (𝒜 := 𝒜)).mem_range_algebraMap
    (DirectSum.decompose 𝒜 r 0).2
  rw [← hc] at hr0I ⊢
  by_cases hc0 : c = 0
  · rw [hc0, map_zero]
  · exact False.elim (hne (Ideal.eq_top_of_isUnit_mem I hr0I ((IsUnit.mk0 c hc0).map _)))

/-- Any maximal element among proper homogeneous ideals of `R` coincides with
`maximalGradedIdeal 𝒜`. -/
theorem eq_maximalGradedIdeal_of_isMaximal_homogeneous (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] {I : Ideal R} (hI : I.IsHomogeneous 𝒜) (hne : I ≠ ⊤)
    (hmax : ∀ J : Ideal R, J.IsHomogeneous 𝒜 → J ≠ ⊤ → I ≤ J → J = I) :
    I = maximalGradedIdeal 𝒜 :=
  (hmax (maximalGradedIdeal 𝒜) (isHomogeneous_maximalGradedIdeal 𝒜)
    (isMaximal_maximalGradedIdeal 𝒜).ne_top ((ne_top_iff_le_maximalGradedIdeal 𝒜 hI).mp hne)).symm

/-- Canonical `k`-algebra equivalence `(R ⧸ maximalGradedIdeal 𝒜) ≃ₐ[k] k`. -/
noncomputable def quotientMaximalGradedIdealAlgEquiv (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] : (R ⧸ maximalGradedIdeal 𝒜) ≃ₐ[k] k :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (maximalGradedIdeal 𝒜) (degreeZeroAlgHom 𝒜)
      fun _ hr ↦ (mem_maximalGradedIdeal_iff_degreeZeroAlgHom 𝒜).mp hr)
    (Algebra.ofId k (R ⧸ maximalGradedIdeal 𝒜))
    (AlgHom.ext fun c ↦ degreeZeroAlgHom_algebraMap 𝒜 c)
    (AlgHom.ext fun y ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk (maximalGradedIdeal 𝒜)
          (algebraMap k R (degreeZeroAlgHom 𝒜 r)) =
        Ideal.Quotient.mk (maximalGradedIdeal 𝒜) r
      rw [algebraMap_degreeZeroAlgHom, Ideal.Quotient.eq, mem_maximalGradedIdeal_iff,
        DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
        DirectSum.decompose_of_mem_same 𝒜 (DirectSum.decompose 𝒜 r 0).2, sub_self])

@[simp] theorem quotientMaximalGradedIdealAlgEquiv_mk (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] (r : R) :
    quotientMaximalGradedIdealAlgEquiv 𝒜 (Ideal.Quotient.mk (maximalGradedIdeal 𝒜) r) =
      degreeZeroAlgHom 𝒜 r := by rfl

@[simp] theorem quotientMaximalGradedIdealAlgEquiv_symm_apply (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] (c : k) :
    (quotientMaximalGradedIdealAlgEquiv 𝒜).symm c =
      Ideal.Quotient.mk (maximalGradedIdeal 𝒜) (algebraMap k R c) := by rfl

/-- The `k`-algebra isomorphism `quotientMaximalGradedIdealAlgEquiv 𝒜` identifies the quotient
grading on `R ⧸ R_+` piece-by-piece with `fieldTrivialGrading k Γ`. -/
theorem map_quotientPieces_maximalGradedIdeal (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] (g : Γ) :
    (quotientPieces 𝒜 (maximalGradedIdeal 𝒜) (isGradedSubmodule_maximalGradedIdeal 𝒜) g).map
        (quotientMaximalGradedIdealAlgEquiv 𝒜).toLinearMap =
      fieldTrivialGrading k Γ g := by
  ext c; simp only [Submodule.mem_map, mem_quotientPieces_iff, AlgEquiv.toLinearMap_apply]
  by_cases hg : g = 0
  · subst hg; rw [fieldTrivialGrading_zero]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨Ideal.Quotient.mk _ (algebraMap k R c),
      ⟨algebraMap k R c, algebraMap_mem_degreeZero 𝒜 c, rfl⟩, degreeZeroAlgHom_algebraMap 𝒜 c⟩⟩
  · rw [fieldTrivialGrading_of_ne k Γ hg, Submodule.mem_bot]
    exact ⟨fun ⟨_, ⟨r, hr, rfl⟩, hmap⟩ ↦ hmap.symm.trans (degreeZeroAlgHom_of_mem_ne_zero 𝒜 hg hr),
      fun hc0 ↦ hc0 ▸ ⟨0, ⟨0, Submodule.zero_mem _, Submodule.Quotient.mk_zero _⟩, map_zero _⟩⟩

theorem isHomogeneous_quotientMaximalGradedIdealAlgEquiv (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] :
    TauCeti.LinearMap.IsHomogeneous (quotientMaximalGradedIdealAlgEquiv 𝒜).toLinearMap
      (quotientPieces 𝒜 (maximalGradedIdeal 𝒜) (isGradedSubmodule_maximalGradedIdeal 𝒜))
      (fieldTrivialGrading k Γ) 0 :=
  isHomogeneous_zero_iff.mpr fun g _ hy ↦
    map_quotientPieces_maximalGradedIdeal 𝒜 g ▸ Submodule.mem_map_of_mem hy

theorem isHomogeneous_quotientMaximalGradedIdealAlgEquiv_symm (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] :
    TauCeti.LinearMap.IsHomogeneous (quotientMaximalGradedIdealAlgEquiv 𝒜).symm.toLinearMap
      (fieldTrivialGrading k Γ)
      (quotientPieces 𝒜 (maximalGradedIdeal 𝒜) (isGradedSubmodule_maximalGradedIdeal 𝒜)) 0 := by
  rw [isHomogeneous_zero_iff]; intro g c hc
  rw [← map_quotientPieces_maximalGradedIdeal 𝒜 g] at hc
  obtain ⟨y, hy, rfl⟩ := hc; simpa using hy

/-- The quotient `R ⧸ R_+` is itself a PDCF `Γ`-graded `k`-algebra. -/
instance instIsPDCFAlgebraQuotientMaximalGradedIdeal (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] :
    IsPDCFAlgebra
      (quotientPieces 𝒜 (maximalGradedIdeal 𝒜) (isGradedSubmodule_maximalGradedIdeal 𝒜)) := by
  let 𝒬 := quotientPieces 𝒜 (maximalGradedIdeal 𝒜) (isGradedSubmodule_maximalGradedIdeal 𝒜)
  have : Nontrivial (R ⧸ maximalGradedIdeal 𝒜) :=
    (quotientMaximalGradedIdealAlgEquiv 𝒜).toEquiv.nontrivial
  have hsupp : gradedSupport 𝒬 = {0} := by
    ext g
    by_cases hg : g = 0
    · subst hg; exact iff_of_true (zero_mem_gradedSupport 𝒬) rfl
    · simp only [mem_gradedSupport_iff, Set.mem_singleton_iff, hg, iff_false, not_not,
        Submodule.eq_bot_iff]
      intro y hy
      have hm : quotientMaximalGradedIdealAlgEquiv 𝒜 y ∈ fieldTrivialGrading k Γ g :=
        map_quotientPieces_maximalGradedIdeal 𝒜 g ▸ Submodule.mem_map_of_mem hy
      rw [fieldTrivialGrading_of_ne k Γ hg, Submodule.mem_bot] at hm
      exact (quotientMaximalGradedIdealAlgEquiv 𝒜).injective (hm.trans (map_zero _).symm)
  have himg : imageMonoid 𝒬 = ⊥ := by
    rw [imageMonoid_def, hsupp]
    exact le_antisymm (AddSubmonoid.closure_le.mpr (Set.singleton_subset_iff.mpr rfl)) bot_le
  refine
    { connected := isConnectedGradedAlgebra_iff.mpr
        ⟨(quotientMaximalGradedIdealAlgEquiv 𝒜).toEquiv.nontrivial, fun y _ ↦
          ⟨quotientMaximalGradedIdealAlgEquiv 𝒜 y,
            (quotientMaximalGradedIdealAlgEquiv 𝒜).symm_apply_apply y⟩⟩
      finiteDimGraded := (IsPDCFAlgebra.finiteDimGraded (𝒜 := 𝒜)).quotientPieces _ _
      pointed_imageMonoid := by
        rw [himg, isPointedSubmonoid_iff]; exact fun _ _ hp hq _ ↦ ⟨hp, hq⟩
      downwardFinite_imageMonoid := by
        rw [himg]; exact (IsConeDownwardFinite.singleton ⊥ (0 : Γ)).mono fun _ hx ↦ hx }

end MaximalGradedIdeal

/-! ### Graded Residue Field as an `R`-Module -/

section ResidueField

/-- Type wrapper around the base field `k` carrying the `R`-module structure induced by
`degreeZeroAlgHom 𝒜` (`r • x = r_0 * x`), avoiding any `Module R k` diamond on `k`. -/
@[ext]
structure ResidueField {k Γ R : Type*} [CommRing k] [AddCommGroup Γ] [CommRing R] [Algebra k R]
    (𝒜 : Γ → Submodule k R) where
  /-- Wrap a scalar `val : k` into `ResidueField 𝒜`. -/
  of ::
  /-- Underlying scalar in `k`. -/
  val : k

@[simp] theorem ResidueField.of_val {k Γ R : Type*} [CommRing k] [AddCommGroup Γ] [CommRing R]
    [Algebra k R] {𝒜 : Γ → Submodule k R} (x : ResidueField 𝒜) :
    ResidueField.of (𝒜 := 𝒜) x.val = x := rfl

theorem ResidueField.val_injective {k Γ R : Type*} [CommRing k] [AddCommGroup Γ] [CommRing R]
    [Algebra k R] (𝒜 : Γ → Submodule k R) :
    Function.Injective (ResidueField.val (𝒜 := 𝒜)) := fun _ _ ↦ ResidueField.ext

section ResidueRing

variable {k Γ R : Type*} [CommRing k] [AddCommGroup Γ] [CommRing R] [Algebra k R]
  (𝒜 : Γ → Submodule k R)

instance instZeroResidueField : Zero (ResidueField 𝒜) := ⟨⟨0⟩⟩
instance instOneResidueField : One (ResidueField 𝒜) := ⟨⟨1⟩⟩
instance instAddResidueField : Add (ResidueField 𝒜) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNegResidueField : Neg (ResidueField 𝒜) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSubResidueField : Sub (ResidueField 𝒜) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instMulResidueField : Mul (ResidueField 𝒜) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩
instance instNatSMulResidueField : SMul ℕ (ResidueField 𝒜) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instIntSMulResidueField : SMul ℤ (ResidueField 𝒜) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
instance instNatPowResidueField : Pow (ResidueField 𝒜) ℕ := ⟨fun x n ↦ ⟨x.val ^ n⟩⟩
instance instNatCastResidueField : NatCast (ResidueField 𝒜) := ⟨fun n ↦ ⟨n⟩⟩
instance instIntCastResidueField : IntCast (ResidueField 𝒜) := ⟨fun z ↦ ⟨z⟩⟩

instance instCommRingResidueField : CommRing (ResidueField 𝒜) :=
  (ResidueField.val_injective 𝒜).commRing _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp] theorem ResidueField.val_zero : (0 : ResidueField 𝒜).val = 0 := rfl
@[simp] theorem ResidueField.val_one : (1 : ResidueField 𝒜).val = 1 := rfl
@[simp] theorem ResidueField.val_add (x y : ResidueField 𝒜) : (x + y).val = x.val + y.val := rfl
@[simp] theorem ResidueField.val_neg (x : ResidueField 𝒜) : (-x).val = -x.val := rfl
@[simp] theorem ResidueField.val_sub (x y : ResidueField 𝒜) : (x - y).val = x.val - y.val := rfl
@[simp] theorem ResidueField.val_mul (x y : ResidueField 𝒜) : (x * y).val = x.val * y.val := rfl
@[simp] theorem ResidueField.of_zero : ResidueField.of (𝒜 := 𝒜) 0 = 0 := rfl
@[simp] theorem ResidueField.of_one : ResidueField.of (𝒜 := 𝒜) 1 = 1 := rfl

instance instAlgebraResidueField : Algebra k (ResidueField 𝒜) where
  smul c x := ⟨c * x.val⟩
  algebraMap :=
    { toFun := ResidueField.of, map_one' := rfl, map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  commutes' c x := ResidueField.ext (mul_comm c x.val)
  smul_def' _ _ := rfl

@[simp] theorem ResidueField.val_smul_base (c : k) (x : ResidueField 𝒜) :
    (c • x).val = c * x.val := rfl
@[simp] theorem ResidueField.algebraMap_apply (c : k) :
    algebraMap k (ResidueField 𝒜) c = ResidueField.of c := rfl

end ResidueRing

section ResidueFieldPDCF

variable {k Γ R : Type*} [Field k] [DecidableEq Γ] [AddCommGroup Γ] [CommRing R] [Algebra k R]

noncomputable instance instFieldResidueField (𝒜 : Γ → Submodule k R) :
    Field (ResidueField 𝒜) where
  __ := instCommRingResidueField 𝒜
  inv x := ⟨x.val⁻¹⟩
  div x y := ⟨x.val / y.val⟩
  zpow z x := ⟨x.val ^ z⟩
  nnratCast q := ⟨q⟩
  ratCast q := ⟨q⟩
  nnqsmul q x := ⟨q • x.val⟩
  qsmul q x := ⟨q • x.val⟩
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg ResidueField.val h)⟩
  mul_inv_cancel _ hx := ResidueField.ext (mul_inv_cancel₀ fun h0 ↦ hx (ResidueField.ext h0))
  inv_zero := ResidueField.ext inv_zero
  div_eq_mul_inv x y := ResidueField.ext (div_eq_mul_inv x.val y.val)
  zpow_zero' x := ResidueField.ext (zpow_zero x.val)
  zpow_succ' n x := ResidueField.ext (DivInvMonoid.zpow_succ' n x.val)
  zpow_neg' n x := ResidueField.ext (DivInvMonoid.zpow_neg' n x.val)
  nnratCast_def q := ResidueField.ext (NNRat.cast_def q)
  ratCast_def q := ResidueField.ext (Rat.cast_def q)
  nnqsmul_def q x := ResidueField.ext (NNRat.smul_def q x.val)
  qsmul_def q x := ResidueField.ext (Rat.smul_def q x.val)

noncomputable instance instModuleResidueField (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] : Module R (ResidueField 𝒜) :=
  Module.compHom (ResidueField 𝒜) (degreeZeroAlgHom 𝒜).toRingHom

@[simp] theorem ResidueField.val_smul (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]
    (r : R) (x : ResidueField 𝒜) : (r • x).val = degreeZeroAlgHom 𝒜 r * x.val := rfl
@[simp] theorem ResidueField.of_smul (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜]
    (r : R) (c : k) :
    r • ResidueField.of (𝒜 := 𝒜) c = ResidueField.of (degreeZeroAlgHom 𝒜 r * c) := rfl

instance instIsScalarTowerResidueField (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] : IsScalarTower k R (ResidueField 𝒜) where
  smul_assoc _ _ _ := ResidueField.ext <| by simp [Algebra.smul_def, mul_assoc]

instance instSMulCommClassLeftResidueField (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] : SMulCommClass k R (ResidueField 𝒜) where
  smul_comm _ _ _ := ResidueField.ext <| by simp [mul_left_comm]

instance instSMulCommClassRightResidueField (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] : SMulCommClass R k (ResidueField 𝒜) where
  smul_comm _ _ _ := ResidueField.ext <| by simp [mul_left_comm]

instance instSMulCommClassSelfResidueField (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    [IsPDCFAlgebra 𝒜] : SMulCommClass R R (ResidueField 𝒜) where
  smul_comm _ _ _ := ResidueField.ext <| by simp [mul_left_comm]

/-- Homogeneous `k`-submodules of `ResidueField 𝒜`, concentrated in degree `0`. -/
noncomputable def residuePieces (𝒜 : Γ → Submodule k R) : Γ → Submodule k (ResidueField 𝒜) :=
  fun g ↦ if g = 0 then ⊤ else ⊥
theorem residuePieces_def (𝒜 : Γ → Submodule k R) :
    residuePieces 𝒜 = fun g ↦ if g = 0 then ⊤ else ⊥ := by rfl
@[simp] theorem residuePieces_zero (𝒜 : Γ → Submodule k R) : residuePieces 𝒜 0 = ⊤ := by
  simp [residuePieces_def]
theorem residuePieces_of_ne (𝒜 : Γ → Submodule k R) {g : Γ} (hg : g ≠ 0) :
    residuePieces 𝒜 g = ⊥ := by simp [residuePieces_def, hg]
@[simp] theorem mem_residuePieces_iff (𝒜 : Γ → Submodule k R) {g : Γ} {x : ResidueField 𝒜} :
    x ∈ residuePieces 𝒜 g ↔ g = 0 ∨ x = 0 := by
  by_cases hg : g = 0 <;> simp [residuePieces_def, hg]

theorem isInternal_residuePieces (𝒜 : Γ → Submodule k R) :
    DirectSum.IsInternal (residuePieces 𝒜) := by
  rw [residuePieces_def]; exact isInternal_ite_zero_top_bot

noncomputable instance instDecompositionResiduePieces (𝒜 : Γ → Submodule k R) :
    DirectSum.Decomposition (residuePieces 𝒜) :=
  (isInternal_residuePieces 𝒜).chooseDecomposition

@[simp] theorem coe_decompose_residuePieces_zero (𝒜 : Γ → Submodule k R) (x : ResidueField 𝒜) :
    (DirectSum.decompose (residuePieces 𝒜) x 0 : ResidueField 𝒜) = x :=
  DirectSum.decompose_of_mem_same (residuePieces 𝒜) (by rw [residuePieces_zero]; trivial)

theorem coe_decompose_residuePieces_of_ne (𝒜 : Γ → Submodule k R) (x : ResidueField 𝒜) {g : Γ}
    (hg : g ≠ 0) : (DirectSum.decompose (residuePieces 𝒜) x g : ResidueField 𝒜) = 0 :=
  DirectSum.decompose_of_mem_ne (residuePieces 𝒜) (by rw [residuePieces_zero]; trivial) hg.symm

instance instGradedSMulResiduePieces (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] :
    SetLike.GradedSMul 𝒜 (residuePieces 𝒜) where
  smul_mem p q r x hr hx := by
    change r • x ∈ residuePieces 𝒜 (p + q)
    by_cases hp : p = 0
    · rcases (mem_residuePieces_iff 𝒜).mp hx with rfl | rfl <;> simp [hp]
    · have hr0 : degreeZeroAlgHom 𝒜 r = 0 := degreeZeroAlgHom_of_mem_ne_zero 𝒜 hp hr
      rw [show r • x = 0 from ResidueField.ext (by simp [hr0])]; exact Submodule.zero_mem _

@[simp] theorem gradedSupport_residuePieces (𝒜 : Γ → Submodule k R) :
    gradedSupport (residuePieces 𝒜) = {0} := by
  ext g
  by_cases hg : g = 0
  · subst hg
    exact iff_of_true (mem_gradedSupport_of_mem_ne_zero (m := (1 : ResidueField 𝒜))
      (by rw [residuePieces_zero]; trivial) one_ne_zero) rfl
  · simp [residuePieces_of_ne 𝒜 hg, hg]

theorem isFiniteDimGraded_residuePieces (𝒜 : Γ → Submodule k R) :
    IsFiniteDimGraded (residuePieces 𝒜) := by
  rw [isFiniteDimGraded_iff]; intro g
  have : FiniteDimensional k (ResidueField 𝒜) :=
    Module.Finite.equiv
      { toFun := ResidueField.of (𝒜 := 𝒜), invFun := ResidueField.val
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  infer_instance

/-- Canonical degree-`0` graded `R`-linear equivalence `(R ⧸ maximalGradedIdeal 𝒜) ≃ₗ[R]
ResidueField 𝒜`. -/
noncomputable def quotientMaximalGradedIdealLinearEquiv (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] :
    (R ⧸ maximalGradedIdeal 𝒜) ≃ₗ[R] ResidueField 𝒜 where
  toFun y := ResidueField.of (quotientMaximalGradedIdealAlgEquiv 𝒜 y)
  invFun x := (quotientMaximalGradedIdealAlgEquiv 𝒜).symm x.val
  left_inv y := (quotientMaximalGradedIdealAlgEquiv 𝒜).symm_apply_apply y
  right_inv x := ResidueField.ext ((quotientMaximalGradedIdealAlgEquiv 𝒜).apply_symm_apply x.val)
  map_add' x y := ResidueField.ext (map_add (quotientMaximalGradedIdealAlgEquiv 𝒜) x y)
  map_smul' r y := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ResidueField.ext ?_
    change quotientMaximalGradedIdealAlgEquiv 𝒜
        (Ideal.Quotient.mk (maximalGradedIdeal 𝒜) (r * s)) =
      degreeZeroAlgHom 𝒜 r *
        quotientMaximalGradedIdealAlgEquiv 𝒜 (Ideal.Quotient.mk (maximalGradedIdeal 𝒜) s)
    simp [map_mul]

@[simp] theorem quotientMaximalGradedIdealLinearEquiv_mk (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] (r : R) :
    quotientMaximalGradedIdealLinearEquiv 𝒜 (Ideal.Quotient.mk (maximalGradedIdeal 𝒜) r) =
      ResidueField.of (degreeZeroAlgHom 𝒜 r) := by rfl

@[simp] theorem quotientMaximalGradedIdealLinearEquiv_symm_apply (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] (x : ResidueField 𝒜) :
    (quotientMaximalGradedIdealLinearEquiv 𝒜).symm x =
      Ideal.Quotient.mk (maximalGradedIdeal 𝒜) (algebraMap k R x.val) := by rfl

theorem isHomogeneous_quotientMaximalGradedIdealLinearEquiv (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] :
    TauCeti.LinearMap.IsHomogeneous (quotientMaximalGradedIdealLinearEquiv 𝒜).toLinearMap
      (quotientPieces 𝒜 (maximalGradedIdeal 𝒜) (isGradedSubmodule_maximalGradedIdeal 𝒜))
      (residuePieces 𝒜) 0 := by
  rw [isHomogeneous_zero_iff]; intro g y hy
  by_cases hg : g = 0
  · subst hg; simp
  · obtain ⟨r, hr, rfl⟩ := (mem_quotientPieces_iff _ _ _).mp hy
    rw [mem_residuePieces_iff]; right
    exact ResidueField.ext (degreeZeroAlgHom_of_mem_ne_zero 𝒜 hg hr)

theorem isHomogeneous_quotientMaximalGradedIdealLinearEquiv_symm (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] [IsPDCFAlgebra 𝒜] :
    TauCeti.LinearMap.IsHomogeneous (quotientMaximalGradedIdealLinearEquiv 𝒜).symm.toLinearMap
      (residuePieces 𝒜)
      (quotientPieces 𝒜 (maximalGradedIdeal 𝒜) (isGradedSubmodule_maximalGradedIdeal 𝒜)) 0 := by
  rw [isHomogeneous_zero_iff]; intro g x hx
  rcases (mem_residuePieces_iff 𝒜).mp hx with rfl | rfl
  · exact mk_mem_quotientPieces _ _ _ (algebraMap_mem_degreeZero 𝒜 x.val)
  · rw [map_zero]; exact Submodule.zero_mem _

end ResidueFieldPDCF

end ResidueField

end Papers.arxiv_2304_06932
