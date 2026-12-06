module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitry Leites, Irina Shchepochkina,
   "Supertraces on queerified algebras", arXiv:2302.11857, https://arxiv.org/abs/2302.11857v1,
   DOI: https://doi.org/10.1007/s40598-023-00232-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11857.Queerification

/-!
# Supertraces on Queerified Algebras: Generalities (Cases 1 and 2)

Formalization of Section 2, Theorem 2.1, Case 1 and Case 2 of
Dimitry Leites and Irina Shchepochkina, *"Supertraces on queerified algebras"*
(`arXiv:2302.11857v1`), proved for general (possibly non-unital) associative algebras over a
commutative ring together with unital and matrix specializations, under standard Lean axioms.

## Main declarations

- **Case 1**:
  - `Papers.arxiv_2302_11857.queer_derivedSubmodule_inf_one`,
    `Papers.arxiv_2302_11857.oddSupertraceQueerEquivLieTrace`,
    `Papers.arxiv_2302_11857.oddSupertraceSubmoduleQueerEquiv`,
    `Papers.arxiv_2302_11857.finrank_oddSupertraceSubmodule_queer_eq`:
    identification `(q(A))' ⊓ q(A)₁ = Π([A^L, A^L])`, canonical `R`-linear isomorphism between
    odd supertraces on `q(A)` and Lie traces on `A^L`, and equality of their dimensions over a
    field `K`.
  - `Papers.arxiv_2302_11857.anticommutatorIdeal`,
    `Papers.arxiv_2302_11857.queer_derivedSubmodule_inf_zero`,
    `Papers.arxiv_2302_11857.evenSupertraceQueerToLieTrace`,
    `Papers.arxiv_2302_11857.evenSupertraceQueerToLieTrace_injective`,
    `Papers.arxiv_2302_11857.finrank_evenSupertraceSubmodule_queer_le`:
    decomposition `(q(A))' ⊓ q(A)₀ = [A^L, A^L] + Span(xy + yx)` as a sum of two Lie ideals of
    `A^L`, injective restriction of even supertraces on `q(A)` into Lie traces on `A^L`, and the
    dimension bound `finrank K (evenSupertraceSubmodule ...) ≤ finrank K (lieTraceSubmodule ...)`.
  - `Papers.arxiv_2302_11857.queer_derivedSubmodule_inf_zero_eq_of_invertible_two`,
    `Papers.arxiv_2302_11857.evenSupertrace_queer_eq_zero_of_invertible_two`,
    `Papers.arxiv_2302_11857.finrank_evenSupertraceSubmodule_queer_self_lt`:
    unital vanishing of even supertraces on `q(A)` when `2` is invertible in `R` and strict
    dimension inequality witness (`0 < 1` on `A = K`).
  - `Papers.arxiv_2302_11857.queerTrace`,
    `Papers.arxiv_2302_11857.isOddSupertrace_queerTrace`,
    `Papers.arxiv_2302_11857.queerTrace_ne_zero`,
    `Papers.arxiv_2302_11857.supertrace_queer_matrix_eq_smul_queerTrace`,
    `Papers.arxiv_2302_11857.finrank_supertraceSubmodule_queer_matrix`:
    the queertrace `qtr(X, Y) = tr(Y)` on `q(n)`, proved to be a nonzero odd supertrace and
    unique up to scalar among all supertraces on `q(n)` for `1 ≤ n` when `2` is invertible.
- **Case 2**:
  - `Papers.arxiv_2302_11857.case2EvenSubalgebraLieEquiv`,
    `Papers.arxiv_2302_11857.case2OddAdjointLinearEquiv`:
    isomorphisms `s₀ ≃ₗ⁅R⁆ g₀` of Lie algebras and `s₁ ≃ₗ⁅R, g₀⁆ g₁` of `g₀`-modules comparing
    `g = A^L` and `s = A^S` for any (possibly non-unital) `ZMod 2`-graded associative algebra.
  - `Papers.arxiv_2302_11857.case2_lieDerived_inf_zero`,
    `Papers.arxiv_2302_11857.case2_lieDerived_inf_one`,
    `Papers.arxiv_2302_11857.case2_superDerived_inf_zero`,
    `Papers.arxiv_2302_11857.case2_superDerived_inf_one`,
    `Papers.arxiv_2302_11857.case2_odd_derived_eq`,
    `Papers.arxiv_2302_11857.case2OddTraceEquivOddSupertrace`,
    `Papers.arxiv_2302_11857.case2_evenDerived_le_inf`:
    homogeneous components of `g'` and `s'`, equality `(s')₁ = (g')₁`, equivalence between odd
    graded Lie traces on `A^L` and odd supertraces on `A^S`, and `(g₀)' ≤ (g')₀ ⊓ (s')₀`.

## Source correspondence

- `main.tex` (`arXiv:2302.11857v1`):
  Section 2, Theorem 2.1, Case 1 (`\label{2.1}`, lines 173–196) and Case 2 (`\label{2.3}`,
  lines 197–216).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_11857

@[expose] public section

open Superalgebra

/-! ### Module structures on even and odd supertrace subtypes -/

section SupertraceParitySubmodules

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Additive commutative group structure on the subtype of even supertraces on `(L, ℒ)`. -/
instance instAddCommGroupEvenSupertraceSubtype :
    AddCommGroup {T : L →ₗ[R] R // IsEvenSupertrace ℒ T} :=
  (evenSupertraceSubmodule ℒ).addCommGroup

/-- `R`-module structure on the subtype of even supertraces on `(L, ℒ)`. -/
instance instModuleEvenSupertraceSubtype :
    Module R {T : L →ₗ[R] R // IsEvenSupertrace ℒ T} :=
  (evenSupertraceSubmodule ℒ).module

/-- Additive commutative group structure on the subtype of odd supertraces on `(L, ℒ)`. -/
instance instAddCommGroupOddSupertraceSubtype :
    AddCommGroup {T : L →ₗ[R] R // IsOddSupertrace ℒ T} :=
  (oddSupertraceSubmodule ℒ).addCommGroup

/-- `R`-module structure on the subtype of odd supertraces on `(L, ℒ)`. -/
instance instModuleOddSupertraceSubtype :
    Module R {T : L →ₗ[R] R // IsOddSupertrace ℒ T} :=
  (oddSupertraceSubmodule ℒ).module

end SupertraceParitySubmodules

private lemma lie_mem_derivedSeries_one {R G : Type*} [CommRing R] [LieRing G] [LieAlgebra R G]
    (x y : G) : ⁅x, y⁆ ∈ LieAlgebra.derivedSeries R G 1 := by
  change ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries R G 1 : Submodule R G)
  rw [LieAlgebra.coe_derivedSeries_one_eq]
  exact Submodule.subset_span ⟨x, y, rfl⟩

/-! ### Case 1: Supercommutant and supertraces on `q(A)` -/

section Case1NonUnital

attribute [local instance] assocLieRing assocLieAlgebra queerLieSuperalgebra

variable (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- In Case 1, for any (possibly non-unital) associative `R`-algebra `A`, the odd part
`(q(A))' ⊓ q(A)₁` of the derived submodule of `q(A)` equals `Π([A^L, A^L])`, the
`queerPiLinearMap R A` image of `LieAlgebra.derivedSeries R A 1`. -/
theorem queer_derivedSubmodule_inf_one :
    LieSuperalgebra.derivedSubmodule (queerGrading R A) ⊓ queerGrading R A 1 =
      (LieAlgebra.derivedSeries R A 1 : Submodule R A).map (queerPiLinearMap R A) := by
  apply le_antisymm
  · have hle : LieSuperalgebra.derivedSubmodule (queerGrading R A) ≤
        (LieAlgebra.derivedSeries R A 1 : Submodule R A).comap (queerSndLinearMap R A) := by
      rw [LieSuperalgebra.derivedSubmodule_le_iff]
      intro z₁ z₂
      change ((queerLieSuperalgebra R A).bracket z₁ z₂).snd ∈ LieAlgebra.derivedSeries R A 1
      rw [bracket_queerAssoc]
      exact add_mem (lie_mem_derivedSeries_one z₁.fst z₂.snd)
        (lie_mem_derivedSeries_one z₁.snd z₂.fst)
    intro z ⟨hzu, hz1⟩
    exact ⟨z.snd, hle hzu, QueerAssoc.ext (mem_queerGrading_one_iff.mp hz1).symm rfl⟩
  · rw [Submodule.map_le_iff_le_comap, LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    change queerPi ⁅x, y⁆ ∈
      LieSuperalgebra.derivedSubmodule (queerGrading R A) ⊓ queerGrading R A 1
    rw [Ring.lie_def, ← bracket_queerInl_queerPi R A x y]
    exact ⟨LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _,
      by rw [bracket_queerInl_queerPi]; exact mem_queerGrading_one_iff.mpr rfl⟩

/-- Canonical `R`-linear equivalence between odd supertraces on `q(A)` and Lie traces on `A^L`,
sending `T` to `x ↦ T(Π(x))` with inverse `τ ↦ (⟨x, y⟩ ↦ τ(y))`. -/
def oddSupertraceQueerEquivLieTrace :
    {T : QueerAssoc A →ₗ[R] R // IsOddSupertrace (queerGrading R A) T} ≃ₗ[R]
      {τ : A →ₗ[R] R // IsLieTrace R A τ} where
  toFun T :=
    ⟨T.1.comp (queerPiLinearMap R A), (isLieTrace_iff R A).mpr fun x y ↦ by
      rw [LinearMap.comp_apply, queerPiLinearMap_apply, Ring.lie_def,
        ← bracket_queerInl_queerPi R A x y]
      exact T.2.1 _ _⟩
  invFun τ :=
    ⟨τ.1.comp (queerSndLinearMap R A), (isOddSupertrace_iff (queerGrading R A)).mpr
      ⟨(isSupertrace_iff (queerGrading R A)).mpr fun z₁ z₂ ↦ by
        rw [LinearMap.comp_apply, queerSndLinearMap_apply, bracket_queerAssoc]
        change τ.1 (⁅z₁.fst, z₂.snd⁆ + ⁅z₁.snd, z₂.fst⁆) = 0
        rw [map_add, τ.2 z₁.fst z₂.snd, τ.2 z₁.snd z₂.fst, add_zero],
      fun z hz ↦ by
        rw [LinearMap.comp_apply, queerSndLinearMap_apply, mem_queerGrading_zero_iff.mp hz,
          map_zero]⟩⟩
  left_inv T := Subtype.ext <| LinearMap.ext fun z ↦ by
    conv_rhs => rw [eq_queerInl_add_queerPi z]
    rw [map_add, LinearMap.comp_apply, queerSndLinearMap_apply,
      LinearMap.comp_apply, queerPiLinearMap_apply,
      T.2.2 (queerInl z.fst) (mem_queerGrading_zero_iff.mpr rfl), zero_add]
  right_inv _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl

/-- Canonical `R`-linear equivalence between `oddSupertraceSubmodule (queerGrading R A)` and
`lieTraceSubmodule R A`. -/
def oddSupertraceSubmoduleQueerEquiv :
    oddSupertraceSubmodule (queerGrading R A) ≃ₗ[R] lieTraceSubmodule R A :=
  oddSupertraceQueerEquivLieTrace R A

private lemma lie_anticommutator_eq (z x y : A) :
    z * (x * y + y * x) - (x * y + y * x) * z =
      ((z * x - x * z) * y + y * (z * x - x * z)) +
        (x * (z * y - y * z) + (z * y - y * z) * x) := by
  simp only [mul_add, add_mul, sub_mul, mul_sub, mul_assoc]; abel

/-- The `R`-span of anticommutators `{x * y + y * x | x y : A}` forms a Lie ideal of `g = A^L`. -/
def anticommutatorIdeal : LieIdeal R A where
  toSubmodule := Submodule.span R {z : A | ∃ x y : A, x * y + y * x = z}
  lie_mem {z w} hw := by
    have hle : Submodule.span R {u : A | ∃ x y : A, x * y + y * x = u} ≤
        (Submodule.span R {u : A | ∃ x y : A, x * y + y * x = u}).comap
          (LinearMap.mk₂ R (fun a b : A ↦ ⁅a, b⁆) add_lie smul_lie lie_add lie_smul z) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      change ⁅z, x * y + y * x⁆ ∈ Submodule.span R {u : A | ∃ a b : A, a * b + b * a = u}
      rw [Ring.lie_def, lie_anticommutator_eq A]
      exact add_mem (Submodule.subset_span ⟨z * x - x * z, y, rfl⟩)
        (Submodule.subset_span ⟨x, z * y - y * z, rfl⟩)
    exact hle hw

/-- In Case 1, the even part `(q(A))' ⊓ q(A)₀` of the derived submodule of `q(A)` equals the
`queerInlLinearMap R A` image of the sum of the two Lie ideals `[g, g]` and `Span(xy + yx)`. -/
theorem queer_derivedSubmodule_inf_zero :
    LieSuperalgebra.derivedSubmodule (queerGrading R A) ⊓ queerGrading R A 0 =
      ((LieAlgebra.derivedSeries R A 1 : Submodule R A) ⊔
        (anticommutatorIdeal R A : Submodule R A)).map (queerInlLinearMap R A) := by
  apply le_antisymm
  · have hle : LieSuperalgebra.derivedSubmodule (queerGrading R A) ≤
        ((LieAlgebra.derivedSeries R A 1 : Submodule R A) ⊔
          (anticommutatorIdeal R A : Submodule R A)).comap (queerFstLinearMap R A) := by
      rw [LieSuperalgebra.derivedSubmodule_le_iff]
      intro z₁ z₂
      change ((queerLieSuperalgebra R A).bracket z₁ z₂).fst ∈
        (LieAlgebra.derivedSeries R A 1 : Submodule R A) ⊔ (anticommutatorIdeal R A : Submodule R A)
      rw [bracket_queerAssoc]
      exact Submodule.add_mem_sup (lie_mem_derivedSeries_one z₁.fst z₂.fst)
        (Submodule.subset_span ⟨z₁.snd, z₂.snd, rfl⟩)
    intro z ⟨hzu, hz0⟩
    exact ⟨z.fst, hle hzu, QueerAssoc.ext rfl (mem_queerGrading_zero_iff.mp hz0).symm⟩
  · rw [Submodule.map_le_iff_le_comap, sup_le_iff]
    refine ⟨?_, ?_⟩
    · rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      change queerInl ⁅x, y⁆ ∈
        LieSuperalgebra.derivedSubmodule (queerGrading R A) ⊓ queerGrading R A 0
      rw [Ring.lie_def, ← bracket_queerInl_queerInl R A x y]
      exact ⟨LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _,
        by rw [bracket_queerInl_queerInl]; exact mem_queerGrading_zero_iff.mpr rfl⟩
    · change Submodule.span R {z : A | ∃ x y : A, x * y + y * x = z} ≤ _
      rw [Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      change queerInl (x * y + y * x) ∈
        LieSuperalgebra.derivedSubmodule (queerGrading R A) ⊓ queerGrading R A 0
      rw [← bracket_queerPi_queerPi R A x y]
      exact ⟨LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _,
        by rw [bracket_queerPi_queerPi]; exact mem_queerGrading_zero_iff.mpr rfl⟩

/-- The even part `(q(A))' ⊓ q(A)₀` contains the `queerInlLinearMap R A` image of `[g, g]`. -/
theorem queer_derivedSeries_map_le_derivedSubmodule_inf_zero :
    (LieAlgebra.derivedSeries R A 1 : Submodule R A).map (queerInlLinearMap R A) ≤
      LieSuperalgebra.derivedSubmodule (queerGrading R A) ⊓ queerGrading R A 0 := by
  rw [queer_derivedSubmodule_inf_zero]
  exact Submodule.map_mono le_sup_left

/-- The even part `(q(A))' ⊓ q(A)₀` contains `{queerInl (x * y + y * x) | x y : A}`. -/
theorem queer_anticommutator_map_le_derivedSubmodule_inf_zero :
    (anticommutatorIdeal R A : Submodule R A).map (queerInlLinearMap R A) ≤
      LieSuperalgebra.derivedSubmodule (queerGrading R A) ⊓ queerGrading R A 0 := by
  rw [queer_derivedSubmodule_inf_zero]
  exact Submodule.map_mono le_sup_right

/-- Restricting an even supertrace `T` on `q(A)` along `queerInlLinearMap R A` yields a Lie trace
on `g = A^L`. -/
def evenSupertraceQueerToLieTrace :
    {T : QueerAssoc A →ₗ[R] R // IsEvenSupertrace (queerGrading R A) T} →ₗ[R]
      {τ : A →ₗ[R] R // IsLieTrace R A τ} where
  toFun T :=
    ⟨T.1.comp (queerInlLinearMap R A), (isLieTrace_iff R A).mpr fun x y ↦ by
      rw [LinearMap.comp_apply, queerInlLinearMap_apply, Ring.lie_def,
        ← bracket_queerInl_queerInl R A x y]
      exact T.2.1 _ _⟩
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl

/-- Restriction of even supertraces on `q(A)` to Lie traces on `A^L` is injective. -/
theorem evenSupertraceQueerToLieTrace_injective :
    Function.Injective (evenSupertraceQueerToLieTrace R A) := by
  intro T₁ T₂ h
  have hfst : T₁.1.comp (queerInlLinearMap R A) = T₂.1.comp (queerInlLinearMap R A) :=
    congrArg Subtype.val h
  refine Subtype.ext <| LinearMap.ext fun z ↦ ?_
  rw [eq_queerInl_add_queerPi z, map_add, map_add,
    T₁.2.2 (queerPi z.snd) (mem_queerGrading_one_iff.mpr rfl),
    T₂.2.2 (queerPi z.snd) (mem_queerGrading_one_iff.mpr rfl), add_zero, add_zero]
  exact LinearMap.congr_fun hfst z.fst

/-- Submodule form of the injective restriction of even supertraces on `q(A)` into Lie traces
on `A^L`. -/
def evenSupertraceSubmoduleQueerToLieTraceSubmodule :
    evenSupertraceSubmodule (queerGrading R A) →ₗ[R] lieTraceSubmodule R A :=
  evenSupertraceQueerToLieTrace R A

/-- `evenSupertraceSubmoduleQueerToLieTraceSubmodule R A` is injective. -/
theorem evenSupertraceSubmoduleQueerToLieTraceSubmodule_injective :
    Function.Injective (evenSupertraceSubmoduleQueerToLieTraceSubmodule R A) :=
  evenSupertraceQueerToLieTrace_injective R A

end Case1NonUnital

section Case1Field

attribute [local instance] assocLieRing assocLieAlgebra queerLieSuperalgebra

variable (K A : Type*) [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Over a field `K`, the space of odd supertraces on `q(A)` has the same `finrank` as the space
of Lie traces on `A^L` ("there are as many odd supertraces on `qg` as there are traces on `g`"). -/
theorem finrank_oddSupertraceSubmodule_queer_eq :
    Module.finrank K (oddSupertraceSubmodule (queerGrading K A)) =
      Module.finrank K (lieTraceSubmodule K A) :=
  LinearEquiv.finrank_eq (oddSupertraceSubmoduleQueerEquiv K A)

/-- Over a field `K`, when `lieTraceSubmodule K A` is finite-dimensional, the dimension of even
supertraces on `q(A)` does not exceed the dimension of Lie traces on `A^L`. -/
theorem finrank_evenSupertraceSubmodule_queer_le [Module.Finite K (lieTraceSubmodule K A)] :
    Module.finrank K (evenSupertraceSubmodule (queerGrading K A)) ≤
      Module.finrank K (lieTraceSubmodule K A) :=
  LinearMap.finrank_le_finrank_of_injective
    (evenSupertraceSubmoduleQueerToLieTraceSubmodule_injective K A)

end Case1Field

section Case1UnitalAndMatrix

attribute [local instance] assocLieRing assocLieAlgebra queerLieSuperalgebra

/-- In unital `q(A)`, `[Π(1), Π(x)] = 2 • x`. -/
theorem bracket_queerPi_one_queerPi (R A : Type*) [CommRing R] [Ring A] [Algebra R A] (x : A) :
    (queerLieSuperalgebra R A).bracket (queerPi (1 : A)) (queerPi x) = (2 : R) • queerInl x := by
  rw [bracket_queerPi_queerPi, one_mul, mul_one, ← two_smul R x]
  ext <;> simp

/-- When `A` is unital and `2` is invertible in `R`, `(q(A))' ⊓ q(A)₀ = q(A)₀`. -/
theorem queer_derivedSubmodule_inf_zero_eq_of_invertible_two
    (R A : Type*) [CommRing R] [Ring A] [Algebra R A] [Invertible (2 : R)] :
    LieSuperalgebra.derivedSubmodule (queerGrading R A) ⊓ queerGrading R A 0 =
      queerGrading R A 0 := by
  refine le_antisymm inf_le_right fun z hz ↦ ⟨?_, hz⟩
  have hz' : z = queerInl z.fst := QueerAssoc.ext rfl (mem_queerGrading_zero_iff.mp hz)
  rw [hz', ← one_smul R (queerInl z.fst), ← invOf_mul_self (2 : R), mul_smul,
    ← bracket_queerPi_one_queerPi R A z.fst]
  exact Submodule.smul_mem _ _ (LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _)

/-- Unital vanishing in Case 1: when `2` is invertible in `R`, every even supertrace on `q(A)` is
identically zero. -/
theorem evenSupertrace_queer_eq_zero_of_invertible_two
    (R A : Type*) [CommRing R] [Ring A] [Algebra R A] [Invertible (2 : R)]
    {T : QueerAssoc A →ₗ[R] R} (hT : IsEvenSupertrace (queerGrading R A) T) :
    T = 0 := by
  refine LinearMap.ext fun z ↦ ?_
  rw [eq_queerInl_add_queerPi z, map_add,
    hT.2 (queerPi z.snd) (mem_queerGrading_one_iff.mpr rfl), add_zero, LinearMap.zero_apply]
  have h0 : queerInl z.fst ∈
      LieSuperalgebra.derivedSubmodule (queerGrading R A) ⊓ queerGrading R A 0 := by
    rw [queer_derivedSubmodule_inf_zero_eq_of_invertible_two]
    exact mem_queerGrading_zero_iff.mpr rfl
  exact (isSupertrace_iff_derivedSubmodule_le (queerGrading R A) T).mp hT.1 h0.1

/-- When `A` is unital and `2` is invertible in `R`, `evenSupertraceSubmodule (queerGrading R A)`
is trivial (`⊥`). -/
theorem evenSupertraceSubmodule_queer_eq_bot_of_invertible_two
    (R A : Type*) [CommRing R] [Ring A] [Algebra R A] [Invertible (2 : R)] :
    evenSupertraceSubmodule (queerGrading R A) = ⊥ :=
  eq_bot_iff.mpr fun _ hT ↦
    (Submodule.mem_bot R).mpr (evenSupertrace_queer_eq_zero_of_invertible_two R A hT)

/-- Concrete strict-inequality witness in Case 1: on `A = K` over a field `K` with `(2 : K) ≠ 0`,
`[A^L, A^L] = 0` while `anticommutatorIdeal K K = ⊤`, so
`finrank K (evenSupertraceSubmodule (queerGrading K K)) = 0 < 1 =
  finrank K (lieTraceSubmodule K K)`. -/
theorem finrank_evenSupertraceSubmodule_queer_self_lt
    (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    Module.finrank K (evenSupertraceSubmodule (queerGrading K K)) <
      Module.finrank K (lieTraceSubmodule K K) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  rw [evenSupertraceSubmodule_queer_eq_bot_of_invertible_two K K, finrank_bot]
  have htop : lieTraceSubmodule K K = ⊤ := by
    ext τ
    simp only [Submodule.mem_top, iff_true]
    exact (isLieTrace_iff K K).mpr fun x y ↦ by
      rw [Ring.lie_def, mul_comm x y, sub_self, map_zero]
  rw [htop, finrank_top, (Subspace.dual_finrank_eq (K := K) (V := K)), Module.finrank_self]
  exact Nat.zero_lt_one

/-- The queertrace `qtr : ⟨X, Y⟩ ↦ tr(Y)` on `q(n) = q(Mat(n))`. -/
def queerTrace (R : Type*) [CommRing R] (n : ℕ) :
    QueerAssoc (Matrix (Fin n) (Fin n) R) →ₗ[R] R :=
  (Matrix.traceLinearMap (Fin n) R R).comp (queerSndLinearMap R (Matrix (Fin n) (Fin n) R))

/-- Pointwise formula `queerTrace R n z = Matrix.trace z.snd`. -/
@[simp, grind =]
theorem queerTrace_apply (R : Type*) [CommRing R] (n : ℕ)
    (z : QueerAssoc (Matrix (Fin n) (Fin n) R)) :
    queerTrace R n z = Matrix.trace z.snd := rfl

/-- The queertrace `queerTrace R n` is an odd supertrace on `q(Mat(n))`. -/
theorem isOddSupertrace_queerTrace (R : Type*) [CommRing R] (n : ℕ) :
    IsOddSupertrace (queerGrading R (Matrix (Fin n) (Fin n) R)) (queerTrace R n) := by
  refine ⟨fun z₁ z₂ ↦ ?_, fun z hz ↦ ?_⟩
  · rw [queerTrace_apply, bracket_queerAssoc]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_mul_comm z₁.fst z₂.snd,
      Matrix.trace_mul_comm z₁.snd z₂.fst, sub_self, add_zero]
  · rw [queerTrace_apply, mem_queerGrading_zero_iff.mp hz, Matrix.trace_zero]

/-- For `[Nontrivial R]` and `[NeZero n]`, `queerTrace R n` is nonzero (witnessed on `Π(E₀₀)`). -/
theorem queerTrace_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) [NeZero n] :
    queerTrace R n ≠ 0 := by
  intro h
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let e00 : Matrix (Fin n) (Fin n) R := Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1
  have heval := LinearMap.congr_fun h (queerPi e00)
  simp only [queerTrace_apply, queerPi_snd, LinearMap.zero_apply, e00,
    Matrix.trace_single_eq_same] at heval
  exact one_ne_zero heval

/-- For `[Nontrivial R]` and `1 ≤ n`, `queerTrace R n` is nonzero. -/
theorem queerTrace_ne_zero_of_one_le (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    queerTrace R n ≠ 0 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact queerTrace_ne_zero R n

private lemma matrix_eq_sum_single_fin {R : Type*} [CommRing R] {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) R) :
    Y = ∑ i : Fin n, ∑ j : Fin n, Y i j • Matrix.single i j (1 : R) := by
  ext a b
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

/-- Every Lie trace `τ` on `Mat_n(R)` (`1 ≤ n`) is a scalar multiple of `Matrix.traceLinearMap`:
`τ = τ (E₀₀) • Matrix.traceLinearMap (Fin n) R R`. -/
theorem lieTrace_matrix_eq_smul_trace (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    {τ : Matrix (Fin n) (Fin n) R →ₗ[R] R}
    (hτ : IsLieTrace R (Matrix (Fin n) (Fin n) R) τ) :
    τ = τ (Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1) • Matrix.traceLinearMap (Fin n) R R := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hoff : ∀ i j : Fin n, i ≠ j → τ (Matrix.single i j 1) = 0 := by
    intro i j hij
    have hcomm : ⁅Matrix.single i i (1 : R), Matrix.single i j (1 : R)⁆ = Matrix.single i j 1 := by
      rw [Ring.lie_def, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne (1 : R) i j i hij.symm (1 : R), one_mul, sub_zero]
    rw [← hcomm]
    exact hτ _ _
  have hdiag : ∀ i : Fin n, τ (Matrix.single i i 1) = τ (Matrix.single i₀ i₀ 1) := by
    intro i
    by_cases hi : i = i₀
    · rw [hi]
    · have hcomm : ⁅Matrix.single i i₀ (1 : R), Matrix.single i₀ i (1 : R)⁆ =
          Matrix.single i i 1 - Matrix.single i₀ i₀ 1 := by
        rw [Ring.lie_def, Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul]
      have hz := hτ (Matrix.single i i₀ 1) (Matrix.single i₀ i 1)
      rw [hcomm, map_sub] at hz
      exact sub_eq_zero.mp hz
  ext Y
  conv_lhs => rw [matrix_eq_sum_single_fin Y]
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.smul_apply, Matrix.traceLinearMap_apply]
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, Y i j * τ (Matrix.single i j 1)) = Y i i * τ (Matrix.single i₀ i₀ 1) := by
    intro i
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [hoff i j hji.symm, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), hdiag i]
  simp_rw [hrow, ← Finset.sum_mul, mul_comm _ (τ (Matrix.single i₀ i₀ 1))]
  rfl

/-- Uniqueness of supertrace on `q(n)` up to scalar: when `2` is invertible in `R` and `1 ≤ n`,
every supertrace `T` on `q(Mat_n(R))` satisfies `T = T(Π(E₀₀)) • queerTrace R n`. -/
theorem supertrace_queer_matrix_eq_smul_queerTrace
    (R : Type*) [CommRing R] [Invertible (2 : R)] {n : ℕ} (hn : 1 ≤ n)
    {T : QueerAssoc (Matrix (Fin n) (Fin n) R) →ₗ[R] R}
    (hT : IsSupertrace (queerGrading R (Matrix (Fin n) (Fin n) R)) T) :
    T = T (queerPi (Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1)) • queerTrace R n := by
  rcases (supertrace_eq_even_add_odd (queerGrading R (Matrix (Fin n) (Fin n) R)) hT).exists with
    ⟨⟨T₀, T₁⟩, hT₀, hT₁, rfl⟩
  have hT₀_zero : T₀ = 0 := evenSupertrace_queer_eq_zero_of_invertible_two R _ hT₀
  rw [hT₀_zero, zero_add]
  let τ := oddSupertraceQueerEquivLieTrace R (Matrix (Fin n) (Fin n) R) ⟨T₁, hT₁⟩
  have hτ := lieTrace_matrix_eq_smul_trace R hn τ.2
  have hval : τ.1 (Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1) =
      T₁ (queerPi (Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1)) := rfl
  ext z
  conv_lhs => rw [eq_queerInl_add_queerPi z]
  rw [map_add, hT₁.2 (queerInl z.fst) (mem_queerGrading_zero_iff.mpr rfl), zero_add]
  change τ.1 z.snd = _
  rw [hτ, hval]
  rfl

/-- For `1 ≤ n` and `[Invertible (2 : R)]`, `supertraceSubmodule (queerGrading R (Mat_n(R)))` is
spanned over `R` by `queerTrace R n`. -/
theorem supertraceSubmodule_queer_matrix_eq_span
    (R : Type*) [CommRing R] [Invertible (2 : R)] {n : ℕ} (hn : 1 ≤ n) :
    supertraceSubmodule (queerGrading R (Matrix (Fin n) (Fin n) R)) = R ∙ queerTrace R n := by
  apply le_antisymm
  · intro T hT
    rw [Submodule.mem_span_singleton]
    exact ⟨T (queerPi (Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1)),
      (supertrace_queer_matrix_eq_smul_queerTrace R hn hT).symm⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact (isOddSupertrace_queerTrace R n).1

/-- Over a field `K` of characteristic `≠ 2`, for `1 ≤ n`, the space of supertraces on `q(n)` is
`1`-dimensional, spanned by `queerTrace K n`. -/
theorem finrank_supertraceSubmodule_queer_matrix
    (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank K
        (supertraceSubmodule (queerGrading K (Matrix (Fin n) (Fin n) K))) = 1 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  rw [supertraceSubmodule_queer_matrix_eq_span K hn,
    finrank_span_singleton (queerTrace_ne_zero_of_one_le K hn)]

end Case1UnitalAndMatrix

/-! ### Case 2: Graded Lie algebra `A^L` versus Lie superalgebra `A^S` -/

section Case2

attribute [local instance] assocLieRing case2LieAlgebra case2LieSuperalgebra

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The even part `𝒜 0` as a Lie subalgebra `g₀` of `g = A^L` for any (possibly non-unital)
`ZMod 2`-graded associative `R`-algebra `(A, 𝒜)`. -/
def case2EvenLieSubalgebra (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMul 𝒜] :
    LieSubalgebra R A where
  carrier := 𝒜 0
  zero_mem' := (𝒜 0).zero_mem
  add_mem' hx hy := (𝒜 0).add_mem hx hy
  smul_mem' r _ hx := (𝒜 0).smul_mem r hx
  lie_mem' {x y} hx hy := by
    change ⁅x, y⁆ ∈ 𝒜 0
    have h := case2LieAlgebra_bracket_mem 𝒜 hx hy
    rwa [zero_add] at h

/-- The `LieRing` structure on `s₀ = 𝒜 0` induced by the superbracket of `s = A^S`. -/
@[instance_reducible]
def case2SuperEvenLieRing (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] : LieRing ↥(𝒜 0) where
  bracket x y :=
    ⟨(case2LieSuperalgebra 𝒜).bracket x.1 y.1, by
      have h := LieSuperalgebra.bracket_mem_grading (ℒ := 𝒜) x.2 y.2
      rwa [zero_add] at h⟩
  add_lie _ _ _ := Subtype.ext (by simp)
  lie_add _ _ _ := Subtype.ext (by simp)
  lie_self x := Subtype.ext <| by
    change (case2LieSuperalgebra 𝒜).bracket x.1 x.1 = 0
    rw [case2LieSuperalgebra_bracket_even_even 𝒜 x.2 x.2, sub_self]
  leibniz_lie x y z := Subtype.ext <| by
    change (case2LieSuperalgebra 𝒜).bracket x.1 ((case2LieSuperalgebra 𝒜).bracket y.1 z.1) =
      (case2LieSuperalgebra 𝒜).bracket ((case2LieSuperalgebra 𝒜).bracket x.1 y.1) z.1 +
        (case2LieSuperalgebra 𝒜).bracket y.1 ((case2LieSuperalgebra 𝒜).bracket x.1 z.1)
    rw [LieSuperalgebra.bracket_jacobi z.1 x.2 y.2, koszulSign_zero_left, one_smul]

/-- The `LieAlgebra R` structure on `s₀ = 𝒜 0` induced by `case2SuperEvenLieRing 𝒜`. -/
@[instance_reducible]
def case2SuperEvenLieAlgebra (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    let _ := case2SuperEvenLieRing 𝒜
    LieAlgebra R ↥(𝒜 0) :=
  let _ := case2SuperEvenLieRing 𝒜
  { lie_smul := fun r x y ↦ Subtype.ext <| by
      change (case2LieSuperalgebra 𝒜).bracket x.1 (r • y.1) =
        r • (case2LieSuperalgebra 𝒜).bracket x.1 y.1
      simp }

/-- Canonical Lie algebra isomorphism `s₀ ≃ₗ⁅R⁆ g₀` identifying the even Lie subalgebra of
`s = A^S` with the even Lie subalgebra of `g = A^L`. -/
def case2EvenSubalgebraLieEquiv (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    let _ := case2SuperEvenLieRing 𝒜
    let _ := case2SuperEvenLieAlgebra 𝒜
    ↥(𝒜 0) ≃ₗ⁅R⁆ ↥(case2EvenLieSubalgebra 𝒜) :=
  let _ := case2SuperEvenLieRing 𝒜
  let _ := case2SuperEvenLieAlgebra 𝒜
  { toFun := fun x ↦ ⟨x.1, x.2⟩
    invFun := fun x ↦ ⟨x.1, x.2⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext rfl
    map_add' := fun _ _ ↦ Subtype.ext rfl
    map_smul' := fun _ _ ↦ Subtype.ext rfl
    map_lie' := fun {x y} ↦ Subtype.ext <| by
      change (case2LieSuperalgebra 𝒜).bracket x.1 y.1 = x.1 * y.1 - y.1 * x.1
      exact case2LieSuperalgebra_bracket_even_even 𝒜 x.2 y.2 }

/-- Odd component `s₁ = Π(g₁)` of `s = A^S` as a dedicated carrier for its `g₀`-module action. -/
def Case2SuperOdd {R₀ A₀ : Type*} [Semiring R₀] [AddCommMonoid A₀] [Module R₀ A₀]
    (𝒜 : ZMod 2 → Submodule R₀ A₀) : Type _ := ↥(𝒜 1)

instance instAddCommGroupCase2SuperOdd {R₀ A₀ : Type*} [Ring R₀] [AddCommGroup A₀] [Module R₀ A₀]
    (𝒜 : ZMod 2 → Submodule R₀ A₀) : AddCommGroup (Case2SuperOdd 𝒜) := (𝒜 1).addCommGroup

instance instModuleCase2SuperOdd {R₀ A₀ : Type*} [Ring R₀] [AddCommGroup A₀] [Module R₀ A₀]
    (𝒜 : ZMod 2 → Submodule R₀ A₀) : Module R₀ (Case2SuperOdd 𝒜) := (𝒜 1).module

/-- Adjoint `g₀`-module structure on `g₁ = 𝒜 1` via the commutator in `g = A^L`. -/
@[instance_reducible]
def case2OddLieRingModule (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMul 𝒜] :
    LieRingModule ↥(case2EvenLieSubalgebra 𝒜) ↥(𝒜 1) where
  bracket x a :=
    ⟨⁅(x : A), (a : A)⁆, by
      have h := case2LieAlgebra_bracket_mem 𝒜 x.2 a.2
      rwa [zero_add] at h⟩
  add_lie _ _ _ := Subtype.ext (add_lie _ _ _)
  lie_add _ _ _ := Subtype.ext (lie_add _ _ _)
  leibniz_lie _ _ _ := Subtype.ext (leibniz_lie _ _ _)

/-- Adjoint `LieModule R` structure on `g₁ = 𝒜 1` over `g₀`. -/
theorem case2OddLieModule (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMul 𝒜] :
    let _ := case2OddLieRingModule 𝒜
    LieModule R ↥(case2EvenLieSubalgebra 𝒜) ↥(𝒜 1) :=
  let _ := case2OddLieRingModule 𝒜
  { smul_lie := fun _ _ _ ↦ Subtype.ext (smul_lie _ _ _)
    lie_smul := fun _ _ _ ↦ Subtype.ext (lie_smul _ _ _) }

/-- Superadjoint `g₀`-module structure on `s₁ = Case2SuperOdd 𝒜` via the superbracket in `A^S`. -/
@[instance_reducible]
def case2SuperOddLieRingModule (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    LieRingModule ↥(case2EvenLieSubalgebra 𝒜) (Case2SuperOdd 𝒜) where
  bracket x a :=
    ⟨(case2LieSuperalgebra 𝒜).bracket (x : A) a.1, by
      have h := LieSuperalgebra.bracket_mem_grading (ℒ := 𝒜) x.2 a.2
      rwa [zero_add] at h⟩
  add_lie x y a := Subtype.ext <| by
    change (case2LieSuperalgebra 𝒜).bracket ((x : A) + (y : A)) a.1 =
      (case2LieSuperalgebra 𝒜).bracket (x : A) a.1 + (case2LieSuperalgebra 𝒜).bracket (y : A) a.1
    simp
  lie_add x a b := Subtype.ext <| by
    change (case2LieSuperalgebra 𝒜).bracket (x : A) (a.1 + b.1) =
      (case2LieSuperalgebra 𝒜).bracket (x : A) a.1 + (case2LieSuperalgebra 𝒜).bracket (x : A) b.1
    simp
  leibniz_lie x y a := Subtype.ext <| by
    change (case2LieSuperalgebra 𝒜).bracket (x : A)
        ((case2LieSuperalgebra 𝒜).bracket (y : A) a.1) =
      (case2LieSuperalgebra 𝒜).bracket ⁅(x : A), (y : A)⁆ a.1 +
        (case2LieSuperalgebra 𝒜).bracket (y : A) ((case2LieSuperalgebra 𝒜).bracket (x : A) a.1)
    have hxy : ⁅(x : A), (y : A)⁆ = (case2LieSuperalgebra 𝒜).bracket (x : A) (y : A) := by
      rw [case2LieSuperalgebra_bracket_even_even 𝒜 x.2 y.2, Ring.lie_def]
    rw [hxy, LieSuperalgebra.bracket_jacobi a.1 x.2 y.2, koszulSign_zero_left, one_smul]

/-- Superadjoint `LieModule R` structure on `s₁ = Case2SuperOdd 𝒜` over `g₀`. -/
theorem case2SuperOddLieModule (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    let _ := case2SuperOddLieRingModule 𝒜
    LieModule R ↥(case2EvenLieSubalgebra 𝒜) (Case2SuperOdd 𝒜) :=
  let _ := case2SuperOddLieRingModule 𝒜
  { smul_lie := fun r x a ↦ Subtype.ext <| by
      change (case2LieSuperalgebra 𝒜).bracket (r • (x : A)) a.1 =
        r • (case2LieSuperalgebra 𝒜).bracket (x : A) a.1
      simp
    lie_smul := fun r x a ↦ Subtype.ext <| by
      change (case2LieSuperalgebra 𝒜).bracket (x : A) (r • a.1) =
        r • (case2LieSuperalgebra 𝒜).bracket (x : A) a.1
      simp }

/-- Canonical `g₀`-module isomorphism `s₁ ≃ₗ⁅R, g₀⁆ g₁` identifying the odd component of `A^S` with
the odd component of `A^L`. -/
def case2OddAdjointLinearEquiv (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    let _ := case2SuperOddLieRingModule 𝒜
    let _ := case2OddLieRingModule 𝒜
    Case2SuperOdd 𝒜 ≃ₗ⁅R, ↥(case2EvenLieSubalgebra 𝒜)⁆ ↥(𝒜 1) :=
  let _ := case2SuperOddLieRingModule 𝒜
  let _ := case2OddLieRingModule 𝒜
  { toFun := fun a ↦ ⟨a.1, a.2⟩
    invFun := fun a ↦ ⟨a.1, a.2⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext rfl
    map_add' := fun _ _ ↦ Subtype.ext rfl
    map_smul' := fun _ _ ↦ Subtype.ext rfl
    map_lie' := fun {x a} ↦ Subtype.ext <| by
      change (case2LieSuperalgebra 𝒜).bracket (x : A) a.1 = ⁅(x : A), a.1⁆
      rw [case2LieSuperalgebra_bracket_even_odd 𝒜 x.2 a.2, Ring.lie_def] }

private lemma inf_eq_of_sup_le_and_le_inf {R₀ M : Type*} [CommRing R₀] [AddCommGroup M]
    [Module R₀ M] (𝒜 : ZMod 2 → Submodule R₀ M) [DirectSum.Decomposition 𝒜]
    {i : ZMod 2} {U B : Submodule R₀ M}
    (hU_le : U ≤ B ⊔ 𝒜 (i + 1)) (hB_le_U : B ≤ U) (hB_le_i : B ≤ 𝒜 i) :
    U ⊓ 𝒜 i = B := by
  refine le_antisymm (fun u ⟨huU, hui⟩ ↦ ?_) (le_inf hB_le_U hB_le_i)
  rcases Submodule.mem_sup.mp (hU_le huU) with ⟨b, hbB, c, hc1, rfl⟩
  have hc0 : c ∈ 𝒜 i := by
    have hsub : (b + c) - b ∈ 𝒜 i := sub_mem hui (hB_le_i hbB)
    simpa only [add_sub_cancel_left] using hsub
  have hc_zero : c = 0 := eq_zero_of_mem_of_mem_add_one 𝒜 hc0 hc1
  simpa only [hc_zero, add_zero] using hbB

private lemma proj_mem_of_le_sup_graded {R₀ M : Type*} [CommRing R₀] [AddCommGroup M]
    [Module R₀ M] (𝒜 : ZMod 2 → Submodule R₀ M) [DirectSum.Decomposition 𝒜]
    {i : ZMod 2} {U B : Submodule R₀ M}
    (hU_le : U ≤ B ⊔ 𝒜 (i + 1)) (hB_le_i : B ≤ 𝒜 i) {z : M} (hz : z ∈ U) :
    proj 𝒜 i z ∈ B := by
  rcases Submodule.mem_sup.mp (hU_le hz) with ⟨b, hbB, c, hc1, rfl⟩
  rw [map_add, proj_of_mem_same 𝒜 (hB_le_i hbB), proj_of_mem_ne 𝒜 hc1 (by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> decide), add_zero]
  exact hbB

/-- Even part `(g')₀` of the derived ideal of `g = A^L` for any (possibly non-unital)
`ZMod 2`-graded associative `R`-algebra `(A, 𝒜)`. -/
theorem case2_lieDerived_inf_zero (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    (LieAlgebra.derivedSeries R A 1 : Submodule R A) ⊓ 𝒜 0 =
      Submodule.span R
        ({z | ∃ x ∈ 𝒜 0, ∃ y ∈ 𝒜 0, x * y - y * x = z} ∪
          {z | ∃ a ∈ 𝒜 1, ∃ b ∈ 𝒜 1, a * b - b * a = z}) := by
  refine inf_eq_of_sup_le_and_le_inf 𝒜 ?_ ?_ ?_
  · rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩
    have hu0 := proj_mem 𝒜 0 u; have hu1 := proj_mem 𝒜 1 u
    have hv0 := proj_mem 𝒜 0 v; have hv1 := proj_mem 𝒜 1 v
    have heq : ⁅u, v⁆ =
        (⁅proj 𝒜 0 u, proj 𝒜 0 v⁆ + ⁅proj 𝒜 1 u, proj 𝒜 1 v⁆) +
          (⁅proj 𝒜 0 u, proj 𝒜 1 v⁆ + ⁅proj 𝒜 1 u, proj 𝒜 0 v⁆) := by
      conv_lhs => rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v]
      rw [add_lie, lie_add, lie_add]; abel
    rw [zero_add, heq]
    refine Submodule.add_mem_sup (add_mem ?_ ?_) (add_mem ?_ ?_)
    · exact Submodule.subset_span (Or.inl ⟨_, hu0, _, hv0, rfl⟩)
    · exact Submodule.subset_span (Or.inr ⟨_, hu1, _, hv1, rfl⟩)
    · have h := case2LieAlgebra_bracket_mem 𝒜 hu0 hv1; rwa [zero_add] at h
    · have h := case2LieAlgebra_bracket_mem 𝒜 hu1 hv0; rwa [add_zero] at h
  · rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ (⟨x, _, y, _, rfl⟩ | ⟨a, _, b, _, rfl⟩)
    · exact Submodule.subset_span ⟨x, y, rfl⟩
    · exact Submodule.subset_span ⟨a, b, rfl⟩
  · rw [Submodule.span_le]
    rintro _ (⟨x, hx, y, hy, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    · have h := case2LieAlgebra_bracket_mem 𝒜 hx hy; rwa [zero_add] at h
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h := case2LieAlgebra_bracket_mem 𝒜 ha hb; rwa [h11] at h

/-- Odd part `(g')₁` of the derived ideal of `g = A^L` for any (possibly non-unital)
`ZMod 2`-graded associative `R`-algebra `(A, 𝒜)`. -/
theorem case2_lieDerived_inf_one (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    (LieAlgebra.derivedSeries R A 1 : Submodule R A) ⊓ 𝒜 1 =
      Submodule.span R {z | ∃ x ∈ 𝒜 0, ∃ a ∈ 𝒜 1, x * a - a * x = z} := by
  refine inf_eq_of_sup_le_and_le_inf 𝒜 ?_ ?_ ?_
  · rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩
    have hu0 := proj_mem 𝒜 0 u; have hu1 := proj_mem 𝒜 1 u
    have hv0 := proj_mem 𝒜 0 v; have hv1 := proj_mem 𝒜 1 v
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have heq : ⁅u, v⁆ =
        (⁅proj 𝒜 0 u, proj 𝒜 1 v⁆ - ⁅proj 𝒜 0 v, proj 𝒜 1 u⁆) +
          (⁅proj 𝒜 0 u, proj 𝒜 0 v⁆ + ⁅proj 𝒜 1 u, proj 𝒜 1 v⁆) := by
      conv_lhs => rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v]
      rw [add_lie, lie_add, lie_add, ← lie_skew (proj 𝒜 1 u) (proj 𝒜 0 v), sub_eq_add_neg]; abel
    rw [h11, heq]
    refine Submodule.add_mem_sup (sub_mem ?_ ?_) (add_mem ?_ ?_)
    · exact Submodule.subset_span ⟨_, hu0, _, hv1, rfl⟩
    · exact Submodule.subset_span ⟨_, hv0, _, hu1, rfl⟩
    · have h := case2LieAlgebra_bracket_mem 𝒜 hu0 hv0; rwa [zero_add] at h
    · have h := case2LieAlgebra_bracket_mem 𝒜 hu1 hv1; rwa [h11] at h
  · rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨x, _, a, _, rfl⟩
    exact Submodule.subset_span ⟨x, a, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, a, ha, rfl⟩
    have h := case2LieAlgebra_bracket_mem 𝒜 hx ha; rwa [zero_add] at h

/-- Even part `(s')₀` of the derived submodule of `s = A^S` for any (possibly non-unital)
`ZMod 2`-graded associative `R`-algebra `(A, 𝒜)`. -/
theorem case2_superDerived_inf_zero (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    LieSuperalgebra.derivedSubmodule 𝒜 ⊓ 𝒜 0 =
      Submodule.span R
        ({z | ∃ x ∈ 𝒜 0, ∃ y ∈ 𝒜 0, x * y - y * x = z} ∪
          {z | ∃ a ∈ 𝒜 1, ∃ b ∈ 𝒜 1, a * b + b * a = z}) := by
  refine inf_eq_of_sup_le_and_le_inf 𝒜 ?_ ?_ ?_
  · rw [LieSuperalgebra.derivedSubmodule_le_iff]
    intro u v
    have hu0 := proj_mem 𝒜 0 u; have hu1 := proj_mem 𝒜 1 u
    have hv0 := proj_mem 𝒜 0 v; have hv1 := proj_mem 𝒜 1 v
    have heq : (case2LieSuperalgebra 𝒜).bracket u v =
        ((case2LieSuperalgebra 𝒜).bracket (proj 𝒜 0 u) (proj 𝒜 0 v) +
          (case2LieSuperalgebra 𝒜).bracket (proj 𝒜 1 u) (proj 𝒜 1 v)) +
        ((case2LieSuperalgebra 𝒜).bracket (proj 𝒜 0 u) (proj 𝒜 1 v) +
          (case2LieSuperalgebra 𝒜).bracket (proj 𝒜 1 u) (proj 𝒜 0 v)) := by
      conv_lhs => rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v]
      simp only [map_add, LinearMap.add_apply]; abel
    rw [zero_add, heq]
    refine Submodule.add_mem_sup (add_mem ?_ ?_) (add_mem ?_ ?_)
    · rw [case2LieSuperalgebra_bracket_even_even 𝒜 hu0 hv0]
      exact Submodule.subset_span (Or.inl ⟨_, hu0, _, hv0, rfl⟩)
    · rw [case2LieSuperalgebra_bracket_odd_odd 𝒜 hu1 hv1]
      exact Submodule.subset_span (Or.inr ⟨_, hu1, _, hv1, rfl⟩)
    · have h := LieSuperalgebra.bracket_mem_grading (ℒ := 𝒜) hu0 hv1; rwa [zero_add] at h
    · have h := LieSuperalgebra.bracket_mem_grading (ℒ := 𝒜) hu1 hv0; rwa [add_zero] at h
  · rw [Submodule.span_le]
    rintro _ (⟨x, hx, y, hy, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    · rw [← case2LieSuperalgebra_bracket_even_even 𝒜 hx hy]
      exact LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _
    · rw [← case2LieSuperalgebra_bracket_odd_odd 𝒜 ha hb]
      exact LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _
  · rw [Submodule.span_le]
    rintro _ (⟨x, hx, y, hy, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    · rw [← case2LieSuperalgebra_bracket_even_even 𝒜 hx hy]
      have h := LieSuperalgebra.bracket_mem_grading (ℒ := 𝒜) hx hy; rwa [zero_add] at h
    · rw [← case2LieSuperalgebra_bracket_odd_odd 𝒜 ha hb]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h := LieSuperalgebra.bracket_mem_grading (ℒ := 𝒜) ha hb; rwa [h11] at h

/-- Odd part `(s')₁` of the derived submodule of `s = A^S` for any (possibly non-unital)
`ZMod 2`-graded associative `R`-algebra `(A, 𝒜)`. -/
theorem case2_superDerived_inf_one (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    LieSuperalgebra.derivedSubmodule 𝒜 ⊓ 𝒜 1 =
      Submodule.span R {z | ∃ x ∈ 𝒜 0, ∃ a ∈ 𝒜 1, x * a - a * x = z} := by
  refine inf_eq_of_sup_le_and_le_inf 𝒜 ?_ ?_ ?_
  · rw [LieSuperalgebra.derivedSubmodule_le_iff]
    intro u v
    have hu0 := proj_mem 𝒜 0 u; have hu1 := proj_mem 𝒜 1 u
    have hv0 := proj_mem 𝒜 0 v; have hv1 := proj_mem 𝒜 1 v
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have heq : (case2LieSuperalgebra 𝒜).bracket u v =
        ((case2LieSuperalgebra 𝒜).bracket (proj 𝒜 0 u) (proj 𝒜 1 v) +
          (case2LieSuperalgebra 𝒜).bracket (proj 𝒜 1 u) (proj 𝒜 0 v)) +
        ((case2LieSuperalgebra 𝒜).bracket (proj 𝒜 0 u) (proj 𝒜 0 v) +
          (case2LieSuperalgebra 𝒜).bracket (proj 𝒜 1 u) (proj 𝒜 1 v)) := by
      conv_lhs => rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v]
      simp only [map_add, LinearMap.add_apply]; abel
    rw [h11, heq]
    refine Submodule.add_mem_sup (add_mem ?_ ?_) (add_mem ?_ ?_)
    · rw [case2LieSuperalgebra_bracket_even_odd 𝒜 hu0 hv1]
      exact Submodule.subset_span ⟨_, hu0, _, hv1, rfl⟩
    · rw [case2LieSuperalgebra_bracket_odd_even 𝒜 hu1 hv0,
        show proj 𝒜 1 u * proj 𝒜 0 v - proj 𝒜 0 v * proj 𝒜 1 u =
          -(proj 𝒜 0 v * proj 𝒜 1 u - proj 𝒜 1 u * proj 𝒜 0 v) by abel]
      exact neg_mem (Submodule.subset_span ⟨_, hv0, _, hu1, rfl⟩)
    · have h := LieSuperalgebra.bracket_mem_grading (ℒ := 𝒜) hu0 hv0; rwa [zero_add] at h
    · have h := LieSuperalgebra.bracket_mem_grading (ℒ := 𝒜) hu1 hv1; rwa [h11] at h
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, a, ha, rfl⟩
    rw [← case2LieSuperalgebra_bracket_even_odd 𝒜 hx ha]
    exact LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, a, ha, rfl⟩
    rw [← case2LieSuperalgebra_bracket_even_odd 𝒜 hx ha]
    have h := LieSuperalgebra.bracket_mem_grading (ℒ := 𝒜) hx ha; rwa [zero_add] at h

/-- In Case 2, the odd commutants of `s = A^S` and `g = A^L` coincide: `(s')₁ = (g')₁`. -/
theorem case2_odd_derived_eq (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    LieSuperalgebra.derivedSubmodule 𝒜 ⊓ 𝒜 1 =
      (LieAlgebra.derivedSeries R A 1 : Submodule R A) ⊓ 𝒜 1 := by
  rw [case2_superDerived_inf_one, case2_lieDerived_inf_one]

/-- An `R`-linear functional `T : A →ₗ[R] R` is an odd graded Lie trace on `(A^L, 𝒜)` if it is a
Lie trace on `A^L` vanishing on `𝒜 0`. -/
def IsOddGradedLieTrace (𝒜 : ZMod 2 → Submodule R A) (T : A →ₗ[R] R) : Prop :=
  IsLieTrace R A T ∧ ∀ x ∈ 𝒜 0, T x = 0

/-- Definitional unfolding of `IsOddGradedLieTrace 𝒜 T`. -/
theorem isOddGradedLieTrace_def (𝒜 : ZMod 2 → Submodule R A) (T : A →ₗ[R] R) :
    IsOddGradedLieTrace 𝒜 T = (IsLieTrace R A T ∧ ∀ x ∈ 𝒜 0, T x = 0) := rfl

/-- Characterization of `IsOddGradedLieTrace 𝒜 T`. -/
@[simp]
theorem isOddGradedLieTrace_iff (𝒜 : ZMod 2 → Submodule R A) {T : A →ₗ[R] R} :
    IsOddGradedLieTrace 𝒜 T ↔ IsLieTrace R A T ∧ ∀ x ∈ 𝒜 0, T x = 0 := Iff.rfl

/-- The `R`-submodule of odd graded Lie traces on `(A^L, 𝒜)`. -/
def oddGradedLieTraceSubmodule (𝒜 : ZMod 2 → Submodule R A) : Submodule R (A →ₗ[R] R) where
  carrier := {T | IsOddGradedLieTrace 𝒜 T}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  add_mem' h₁ h₂ :=
    ⟨fun x y ↦ by simp [h₁.1 x y, h₂.1 x y], fun x hx ↦ by simp [h₁.2 x hx, h₂.2 x hx]⟩
  smul_mem' r _ h := ⟨fun x y ↦ by simp [h.1 x y], fun x hx ↦ by simp [h.2 x hx]⟩

/-- Additive commutative group structure on the subtype of odd graded Lie traces on `(A^L, 𝒜)`. -/
instance instAddCommGroupOddGradedLieTraceSubtype (𝒜 : ZMod 2 → Submodule R A) :
    AddCommGroup {T : A →ₗ[R] R // IsOddGradedLieTrace 𝒜 T} :=
  (oddGradedLieTraceSubmodule 𝒜).addCommGroup

/-- `R`-module structure on the subtype of odd graded Lie traces on `(A^L, 𝒜)`. -/
instance instModuleOddGradedLieTraceSubtype (𝒜 : ZMod 2 → Submodule R A) :
    Module R {T : A →ₗ[R] R // IsOddGradedLieTrace 𝒜 T} :=
  (oddGradedLieTraceSubmodule 𝒜).module

/-- Because `(s')₁ = (g')₁`, an `R`-linear functional on `A` is an odd graded Lie trace on `A^L`
if and only if it is an odd supertrace on `A^S`. -/
theorem isOddGradedLieTrace_iff_isOddSupertrace (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] {T : A →ₗ[R] R} :
    IsOddGradedLieTrace 𝒜 T ↔ IsOddSupertrace 𝒜 T := by
  refine ⟨fun ⟨hL, h0⟩ ↦ ⟨?_, h0⟩, fun ⟨hS, h0⟩ ↦ ⟨?_, h0⟩⟩
  · rw [isSupertrace_iff_derivedSubmodule_le]
    intro z hz
    rw [LinearMap.mem_ker, ← proj_zero_add_proj_one 𝒜 z, map_add, h0 _ (proj_mem 𝒜 0 z), zero_add]
    have hz1 : proj 𝒜 1 z ∈ LieSuperalgebra.derivedSubmodule 𝒜 ⊓ 𝒜 1 :=
      ⟨LieSuperalgebra.isGradedSubmodule_derivedSubmodule _ 1 z hz, proj_mem 𝒜 1 z⟩
    rw [case2_odd_derived_eq] at hz1
    exact (isLieTrace_iff_derivedSeries_le R A T).mp hL hz1.1
  · rw [isLieTrace_iff_derivedSeries_le]
    intro z hz
    rw [LinearMap.mem_ker, ← proj_zero_add_proj_one 𝒜 z, map_add, h0 _ (proj_mem 𝒜 0 z), zero_add]
    have hL_le : (LieAlgebra.derivedSeries R A 1 : Submodule R A) ≤
        ((LieAlgebra.derivedSeries R A 1 : Submodule R A) ⊓ 𝒜 1) ⊔ 𝒜 0 := by
      conv_lhs => rw [LieAlgebra.coe_derivedSeries_one_eq]
      rw [Submodule.span_le]
      rintro _ ⟨u, v, rfl⟩
      have hu0 := proj_mem 𝒜 0 u; have hu1 := proj_mem 𝒜 1 u
      have hv0 := proj_mem 𝒜 0 v; have hv1 := proj_mem 𝒜 1 v
      have heq : ⁅u, v⁆ =
          (⁅proj 𝒜 0 u, proj 𝒜 1 v⁆ + ⁅proj 𝒜 1 u, proj 𝒜 0 v⁆) +
            (⁅proj 𝒜 0 u, proj 𝒜 0 v⁆ + ⁅proj 𝒜 1 u, proj 𝒜 1 v⁆) := by
        conv_lhs => rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v]
        rw [add_lie, lie_add, lie_add]; abel
      rw [heq]
      refine Submodule.add_mem_sup ⟨?_, ?_⟩ (add_mem ?_ ?_)
      · exact add_mem (lie_mem_derivedSeries_one _ _) (lie_mem_derivedSeries_one _ _)
      · exact add_mem (by have h := case2LieAlgebra_bracket_mem 𝒜 hu0 hv1; rwa [zero_add] at h)
          (by have h := case2LieAlgebra_bracket_mem 𝒜 hu1 hv0; rwa [add_zero] at h)
      · have h := case2LieAlgebra_bracket_mem 𝒜 hu0 hv0; rwa [zero_add] at h
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h := case2LieAlgebra_bracket_mem 𝒜 hu1 hv1; rwa [h11] at h
    have hz1 : proj 𝒜 1 z ∈ (LieAlgebra.derivedSeries R A 1 : Submodule R A) ⊓ 𝒜 1 :=
      proj_mem_of_le_sup_graded 𝒜
        (by rwa [show (1 : ZMod 2) + 1 = 0 by decide]) inf_le_right hz
    rw [← case2_odd_derived_eq] at hz1
    exact (isSupertrace_iff_derivedSubmodule_le 𝒜 T).mp hS hz1.1

/-- Canonical `R`-linear equivalence between odd graded Lie traces on `A^L` and odd supertraces
on `A^S`. -/
def case2OddTraceEquivOddSupertrace (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    {T : A →ₗ[R] R // IsOddGradedLieTrace 𝒜 T} ≃ₗ[R]
      {T : A →ₗ[R] R // IsOddSupertrace 𝒜 T} where
  toFun T := ⟨T.1, (isOddGradedLieTrace_iff_isOddSupertrace 𝒜).mp T.2⟩
  invFun T := ⟨T.1, (isOddGradedLieTrace_iff_isOddSupertrace 𝒜).mpr T.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- In Case 2, `(g₀)'` is contained in `(g')₀`. -/
theorem case2_evenDerived_le_lieDerived_inf_zero (𝒜 : ZMod 2 → Submodule R A)
    [SetLike.GradedMul 𝒜] :
    (LieAlgebra.derivedSeries R ↥(case2EvenLieSubalgebra 𝒜) 1 :
        Submodule R ↥(case2EvenLieSubalgebra 𝒜)).map
          (case2EvenLieSubalgebra 𝒜 : Submodule R A).subtype ≤
      (LieAlgebra.derivedSeries R A 1 : Submodule R A) ⊓ 𝒜 0 := by
  rw [Submodule.map_le_iff_le_comap, LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩
  change ⁅(x : A), (y : A)⁆ ∈ (LieAlgebra.derivedSeries R A 1 : Submodule R A) ⊓ 𝒜 0
  exact ⟨lie_mem_derivedSeries_one (x : A) (y : A),
    by have h := case2LieAlgebra_bracket_mem 𝒜 x.2 y.2; rwa [zero_add] at h⟩

/-- In Case 2, `(g₀)'` is contained in `(s')₀`. -/
theorem case2_evenDerived_le_superDerived_inf_zero (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    (LieAlgebra.derivedSeries R ↥(case2EvenLieSubalgebra 𝒜) 1 :
        Submodule R ↥(case2EvenLieSubalgebra 𝒜)).map
          (case2EvenLieSubalgebra 𝒜 : Submodule R A).subtype ≤
      LieSuperalgebra.derivedSubmodule 𝒜 ⊓ 𝒜 0 := by
  rw [Submodule.map_le_iff_le_comap, LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩
  change ⁅(x : A), (y : A)⁆ ∈ LieSuperalgebra.derivedSubmodule 𝒜 ⊓ 𝒜 0
  rw [Ring.lie_def, ← case2LieSuperalgebra_bracket_even_even 𝒜 x.2 y.2]
  exact ⟨LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _,
    by have h := LieSuperalgebra.bracket_mem_grading (ℒ := 𝒜) x.2 y.2; rwa [zero_add] at h⟩

/-- Combined Case 2 inclusion `(g₀)' ≤ (g')₀ ⊓ (s')₀`. -/
theorem case2_evenDerived_le_inf (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    (LieAlgebra.derivedSeries R ↥(case2EvenLieSubalgebra 𝒜) 1 :
        Submodule R ↥(case2EvenLieSubalgebra 𝒜)).map
          (case2EvenLieSubalgebra 𝒜 : Submodule R A).subtype ≤
      ((LieAlgebra.derivedSeries R A 1 : Submodule R A) ⊓ 𝒜 0) ⊓
        (LieSuperalgebra.derivedSubmodule 𝒜 ⊓ 𝒜 0) :=
  le_inf (case2_evenDerived_le_lieDerived_inf_zero 𝒜)
    (case2_evenDerived_le_superDerived_inf_zero 𝒜)

end Case2

end

end Papers.arxiv_2302_11857
