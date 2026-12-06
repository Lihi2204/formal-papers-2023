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

public import Papers.arxiv_2302_11857.QueerSuperBigrading
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Applications: Graded Transport and Matrix Superalgebras `Mat(p | q)`

Formalization of general queerified superalgebra parity lemmas, graded transport for
`QueerAssoc`, Section 1.2 (`\label{.1}` block embedding `q(n) ↪ gl(n | n)`), and Section 3.1
(`Mat(p | q)` and `q(Mat(p | q))`) of Dimitry Leites and Irina Shchepochkina,
*"Supertraces on queerified algebras"* (`arXiv:2302.11857v1`), under standard Lean axioms.

## Main declarations

- **General queerified superalgebra parity lemmas**:
  `Papers.arxiv_2302_11857.no_evenSupertrace_queerSuper_of_invertible_two`,
  `Papers.arxiv_2302_11857.isOddSupertrace_queerSnd_of_trace`.
- **Graded transport API (`QueerAssoc` and supertraces)**:
  `Papers.arxiv_2302_11857.queerCongrAlgEquiv`,
  `Papers.arxiv_2302_11857.queerCongrAlgEquiv_mem_grading_iff`,
  `Papers.arxiv_2302_11857.supertracePullbackEquiv`,
  `Papers.arxiv_2302_11857.evenSupertracePullbackEquiv`,
  `Papers.arxiv_2302_11857.oddSupertracePullbackEquiv`,
  `Papers.arxiv_2302_11857.queerSupertracePullbackEquiv`,
  `Papers.arxiv_2302_11857.queerOddSupertracePullbackEquiv`.
- **Matrix superalgebra `Mat(p | q)`, block embedding `\label{.1}`, and `q(Mat(p | q))`**:
  `Papers.arxiv_2302_11857.matrixSuperGrading`,
  `Papers.arxiv_2302_11857.blockSupertrace`,
  `Papers.arxiv_2302_11857.isEvenSupertrace_blockSupertrace`,
  `Papers.arxiv_2302_11857.eq_smul_blockSupertrace_of_isSupertrace`,
  `Papers.arxiv_2302_11857.finrank_supertraceSubmodule_matrixSuper`,
  `Papers.arxiv_2302_11857.queerToBlockMatrix_mem_grading_iff`,
  `Papers.arxiv_2302_11857.queerToBlockMatrix_bracket`,
  `Papers.arxiv_2302_11857.queerBlockSupertrace`,
  `Papers.arxiv_2302_11857.queerMatrixSuper_no_evenSupertrace`,
  `Papers.arxiv_2302_11857.isOddSupertrace_queerBlockSupertrace`,
  `Papers.arxiv_2302_11857.queerBlockSupertrace_ne_zero`,
  `Papers.arxiv_2302_11857.eq_smul_queerBlockSupertrace_of_isSupertrace`,
  `Papers.arxiv_2302_11857.supertraceSubmodule_queerMatrixSuper_eq_span`,
  `Papers.arxiv_2302_11857.finrank_oddSupertraceSubmodule_queerMatrixSuper`,
  `Papers.arxiv_2302_11857.finrank_supertraceSubmodule_queerMatrixSuper`.

## Source correspondence

- `main.tex` (`arXiv:2302.11857v1`):
  Section 1.2 (`\label{.1}`, lines 153–158) and Section 3.1 (`\label{3.1}`, lines 271–273).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_11857

public section

open Superalgebra LieSuperalgebra

/-! ### General parity-vanishing lemmas for queerified superalgebras -/

section QueerGeneral

/-- Over any commutative ring `R` with `2` invertible, every even supertrace on the Case 3 Lie
queerification `q(A) = (Q(A))^S` of a unital associative `R`-superalgebra `(A, 𝒜)` vanishes. -/
theorem no_evenSupertrace_queerSuper_of_invertible_two {R A : Type*} [CommRing R]
    [Invertible (2 : R)] [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    {T : QueerAssoc A →ₗ[R] R}
    (hT : let _ := queerSuperLieSuperalgebra 𝒜; IsEvenSupertrace (queerSuperGrading 𝒜) T) :
    T = 0 := by
  let _ := queerSuperLieSuperalgebra 𝒜
  rcases hT with ⟨hstr, hodd⟩
  have h1 : (1 : A) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
  have h0_fst : ∀ x ∈ 𝒜 0, T (queerInl x) = 0 := fun x hx ↦ by
    have hbr := case3_bracket_piEven_piEven 𝒜 hx h1
    rw [mul_one, one_mul, ← two_smul R x] at hbr
    have heq : queerInl x = (⅟(2 : R)) • (queerSuperLieSuperalgebra 𝒜).bracket (queerPi x)
        (queerPi 1) := by rw [hbr]; ext <;> simp [smul_smul]
    rw [heq, map_smul, hstr _ _, smul_zero]
  have h1_fst : ∀ a ∈ 𝒜 1, T (queerInl a) = 0 := fun a ha ↦
    hodd (queerInl a) ((mem_queerSuperGrading_one_iff 𝒜).mpr ⟨ha, Submodule.zero_mem _⟩)
  have h0_snd : ∀ x ∈ 𝒜 0, T (queerPi x) = 0 := fun x hx ↦
    hodd (queerPi x) ((mem_queerSuperGrading_one_iff 𝒜).mpr ⟨Submodule.zero_mem _, hx⟩)
  have h1_snd : ∀ a ∈ 𝒜 1, T (queerPi a) = 0 := fun a ha ↦ by
    have hbr := case3_bracket_odd_piEven 𝒜 ha h1
    rw [mul_one, one_mul, ← two_smul R a] at hbr
    have heq : queerPi a = (⅟(2 : R)) • (queerSuperLieSuperalgebra 𝒜).bracket (queerInl a)
        (queerPi 1) := by rw [hbr]; ext <;> simp [smul_smul]
    rw [heq, map_smul, hstr _ _, smul_zero]
  ext z
  rw [LinearMap.zero_apply, eq_queerInl_add_queerPi z, map_add,
    ← proj_zero_add_proj_one 𝒜 z.fst, ← proj_zero_add_proj_one 𝒜 z.snd]
  have hp1 : queerInl (proj 𝒜 0 z.fst + proj 𝒜 1 z.fst) =
      queerInl (proj 𝒜 0 z.fst) + queerInl (proj 𝒜 1 z.fst) := by ext <;> simp
  have hp2 : queerPi (proj 𝒜 0 z.snd + proj 𝒜 1 z.snd) =
      queerPi (proj 𝒜 0 z.snd) + queerPi (proj 𝒜 1 z.snd) := by ext <;> simp
  rw [hp1, hp2, map_add, map_add, h0_fst _ (proj_mem 𝒜 0 z.fst),
    h1_fst _ (proj_mem 𝒜 1 z.fst), h0_snd _ (proj_mem 𝒜 0 z.snd),
    h1_snd _ (proj_mem 𝒜 1 z.snd)]
  simp

/-- If `τ : A →ₗ[R] R` is an ordinary trace (`τ(xy) = τ(yx)`) vanishing on `𝒜 1`, then
`⟨X, Y⟩ ↦ τ Y` is an odd supertrace on the Case 3 Lie queerification `q(A)`. -/
theorem isOddSupertrace_queerSnd_of_trace {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] (τ : A →ₗ[R] R)
    (htr : ∀ x y : A, τ (x * y) = τ (y * x)) (hodd : ∀ a ∈ 𝒜 1, τ a = 0) :
    let _ := queerSuperLieSuperalgebra 𝒜
    IsOddSupertrace (queerSuperGrading 𝒜) (τ.comp (queerSndLinearMap R A)) := by
  let _ := queerSuperLieSuperalgebra 𝒜
  refine (oddSupertraceQueerSuper_iff 𝒜 _).mpr ⟨fun _ _ ↦ by simp, fun a ha ↦ by simp [hodd a ha],
    fun _ _ _ _ ↦ by simp, fun x _ y _ ↦ by simp [htr x y], fun a _ b _ ↦ by simp [htr a b]⟩

end QueerGeneral

/-! ### Graded transport for associative superalgebras and queerifications -/

section GradedTransport

attribute [local instance] LieSuperalgebra.ofGradedAlgebra queerSuperLieSuperalgebra

/-- An `R`-algebra equivalence `e : A ≃ₐ[R] B` induces an `R`-algebra equivalence
`QueerAssoc A ≃ₐ[R] QueerAssoc B` acting componentwise by `⟨x, y⟩ ↦ ⟨e x, e y⟩`. -/
@[expose] def queerCongrAlgEquiv {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (e : A ≃ₐ[R] B) : QueerAssoc A ≃ₐ[R] QueerAssoc B where
  toFun z := ⟨e z.fst, e z.snd⟩
  invFun w := ⟨e.symm w.fst, e.symm w.snd⟩
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  commutes' _ := by ext <;> simp [Algebra.algebraMap_eq_smul_one]

@[simp, grind =]
theorem queerCongrAlgEquiv_fst {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (e : A ≃ₐ[R] B) (z : QueerAssoc A) :
    (queerCongrAlgEquiv e z).fst = e z.fst := rfl

@[simp, grind =]
theorem queerCongrAlgEquiv_snd {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (e : A ≃ₐ[R] B) (z : QueerAssoc A) :
    (queerCongrAlgEquiv e z).snd = e z.snd := rfl

@[simp, grind =]
theorem queerCongrAlgEquiv_symm {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (e : A ≃ₐ[R] B) :
    (queerCongrAlgEquiv e).symm = queerCongrAlgEquiv e.symm := rfl

/-- If `e : A ≃ₐ[R] B` preserves `ZMod 2`-gradings `𝒜 ↔ ℬ`, then `queerCongrAlgEquiv e`
preserves `queerSuperGrading 𝒜 ↔ queerSuperGrading ℬ`. -/
theorem queerCongrAlgEquiv_mem_grading_iff {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B)
    (e : A ≃ₐ[R] B) (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d) (d : ZMod 2) (z : QueerAssoc A) :
    queerCongrAlgEquiv e z ∈ queerSuperGrading ℬ d ↔ z ∈ queerSuperGrading 𝒜 d := by
  rcases eq_zero_or_eq_one d with rfl | rfl
  · rw [mem_queerSuperGrading_zero_iff, mem_queerSuperGrading_zero_iff,
      queerCongrAlgEquiv_fst, queerCongrAlgEquiv_snd, he 0, he 1]
  · rw [mem_queerSuperGrading_one_iff, mem_queerSuperGrading_one_iff,
      queerCongrAlgEquiv_fst, queerCongrAlgEquiv_snd, he 1, he 0]

private lemma koszulSign_smul_algEquiv {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (e : A ≃ₐ[R] B) (i j : ZMod 2) (x : A) :
    e (koszulSign i j • x) = koszulSign i j • e x := by
  rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h]

private lemma graded_algEquiv_bracket {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d) (x y : A) :
    e ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket x y) =
      (LieSuperalgebra.ofGradedAlgebra ℬ).bracket (e x) (e y) := by
  have hhom : ∀ {i j : ZMod 2} {a b : A}, a ∈ 𝒜 i → b ∈ 𝒜 j →
      e ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket a b) =
        (LieSuperalgebra.ofGradedAlgebra ℬ).bracket (e a) (e b) := fun {i j a b} ha hb ↦ by
    rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 ha hb,
      LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem ℬ ((he i a).mpr ha) ((he j b).mpr hb),
      supercommutator_def, supercommutator_def, map_sub, map_mul, koszulSign_smul_algEquiv, map_mul]
  rw [← proj_zero_add_proj_one 𝒜 x, ← proj_zero_add_proj_one 𝒜 y]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem 𝒜 0 x) (proj_mem 𝒜 0 y), hhom (proj_mem 𝒜 0 x) (proj_mem 𝒜 1 y),
    hhom (proj_mem 𝒜 1 x) (proj_mem 𝒜 0 y), hhom (proj_mem 𝒜 1 x) (proj_mem 𝒜 1 y)]

private lemma grading_symm_iff {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B)
    (e : A ≃ₐ[R] B) (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d) (d : ZMod 2) (y : B) :
    e.symm y ∈ 𝒜 d ↔ y ∈ ℬ d := by
  simpa only [AlgEquiv.apply_symm_apply] using (he d (e.symm y)).symm

private lemma graded_algEquiv_supertrace_pullback {R A B : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d) {T : B →ₗ[R] R}
    (hT : let _ := LieSuperalgebra.ofGradedAlgebra ℬ; IsSupertrace ℬ T) :
    let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
    IsSupertrace 𝒜 (T.comp e.toLinearMap) := fun x y ↦ by
  rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, graded_algEquiv_bracket 𝒜 ℬ e he x y]
  exact hT (e x) (e y)

@[simp]
private lemma queerCongrAlgEquiv_symm_apply {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (e : A ≃ₐ[R] B) (z : QueerAssoc A) :
    queerCongrAlgEquiv e.symm (queerCongrAlgEquiv e z) = z := by ext <;> simp

@[simp]
private lemma queerCongrAlgEquiv_apply_symm {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (e : A ≃ₐ[R] B) (w : QueerAssoc B) :
    queerCongrAlgEquiv e (queerCongrAlgEquiv e.symm w) = w := by ext <;> simp

/-- Pulling back supertraces along a parity-preserving `R`-algebra equivalence `e : A ≃ₐ[R] B`
gives an `R`-linear equivalence `supertraceSubmodule ℬ ≃ₗ[R] supertraceSubmodule 𝒜`. -/
def supertracePullbackEquiv {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d) :
    let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; let _ := LieSuperalgebra.ofGradedAlgebra ℬ
    supertraceSubmodule ℬ ≃ₗ[R] supertraceSubmodule 𝒜 :=
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; let _ := LieSuperalgebra.ofGradedAlgebra ℬ
  { toFun := fun T ↦ ⟨T.1.comp e.toLinearMap, graded_algEquiv_supertrace_pullback 𝒜 ℬ e he T.2⟩
    invFun := fun S ↦ ⟨S.1.comp e.symm.toLinearMap,
      graded_algEquiv_supertrace_pullback ℬ 𝒜 e.symm (grading_symm_iff 𝒜 ℬ e he) S.2⟩
    left_inv := fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
    right_inv := fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
    map_add' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl
    map_smul' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl }

@[simp]
theorem supertracePullbackEquiv_apply {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d)
    (T : let _ := LieSuperalgebra.ofGradedAlgebra ℬ; supertraceSubmodule ℬ) :
    ((supertracePullbackEquiv 𝒜 ℬ e he T : A →ₗ[R] R)) =
      (T : B →ₗ[R] R).comp e.toLinearMap := by
  dsimp only [supertracePullbackEquiv]; rfl

@[simp]
theorem supertracePullbackEquiv_symm_apply {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d)
    (S : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; supertraceSubmodule 𝒜) :
    (((supertracePullbackEquiv 𝒜 ℬ e he).symm S : B →ₗ[R] R)) =
      (S : A →ₗ[R] R).comp e.symm.toLinearMap := by
  dsimp only [supertracePullbackEquiv]; rfl

/-- Pulling back even supertraces along a parity-preserving `R`-algebra equivalence
`e : A ≃ₐ[R] B`. -/
def evenSupertracePullbackEquiv {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d) :
    let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; let _ := LieSuperalgebra.ofGradedAlgebra ℬ
    evenSupertraceSubmodule ℬ ≃ₗ[R] evenSupertraceSubmodule 𝒜 :=
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; let _ := LieSuperalgebra.ofGradedAlgebra ℬ
  { toFun := fun T ↦ ⟨T.1.comp e.toLinearMap, graded_algEquiv_supertrace_pullback 𝒜 ℬ e he T.2.1,
      fun x hx ↦ T.2.2 (e x) ((he 1 x).mpr hx)⟩
    invFun := fun S ↦ ⟨S.1.comp e.symm.toLinearMap,
      graded_algEquiv_supertrace_pullback ℬ 𝒜 e.symm (grading_symm_iff 𝒜 ℬ e he) S.2.1,
      fun y hy ↦ S.2.2 (e.symm y) ((grading_symm_iff 𝒜 ℬ e he 1 y).mpr hy)⟩
    left_inv := fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
    right_inv := fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
    map_add' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl
    map_smul' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl }

@[simp]
theorem evenSupertracePullbackEquiv_apply {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d)
    (T : let _ := LieSuperalgebra.ofGradedAlgebra ℬ; evenSupertraceSubmodule ℬ) :
    ((evenSupertracePullbackEquiv 𝒜 ℬ e he T : A →ₗ[R] R)) =
      (T : B →ₗ[R] R).comp e.toLinearMap := by
  dsimp only [evenSupertracePullbackEquiv]; rfl

@[simp]
theorem evenSupertracePullbackEquiv_symm_apply {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d)
    (S : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; evenSupertraceSubmodule 𝒜) :
    (((evenSupertracePullbackEquiv 𝒜 ℬ e he).symm S : B →ₗ[R] R)) =
      (S : A →ₗ[R] R).comp e.symm.toLinearMap := by
  dsimp only [evenSupertracePullbackEquiv]; rfl

/-- Pulling back odd supertraces along a parity-preserving `R`-algebra equivalence
`e : A ≃ₐ[R] B`. -/
def oddSupertracePullbackEquiv {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d) :
    let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; let _ := LieSuperalgebra.ofGradedAlgebra ℬ
    oddSupertraceSubmodule ℬ ≃ₗ[R] oddSupertraceSubmodule 𝒜 :=
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; let _ := LieSuperalgebra.ofGradedAlgebra ℬ
  { toFun := fun T ↦ ⟨T.1.comp e.toLinearMap, graded_algEquiv_supertrace_pullback 𝒜 ℬ e he T.2.1,
      fun x hx ↦ T.2.2 (e x) ((he 0 x).mpr hx)⟩
    invFun := fun S ↦ ⟨S.1.comp e.symm.toLinearMap,
      graded_algEquiv_supertrace_pullback ℬ 𝒜 e.symm (grading_symm_iff 𝒜 ℬ e he) S.2.1,
      fun y hy ↦ S.2.2 (e.symm y) ((grading_symm_iff 𝒜 ℬ e he 0 y).mpr hy)⟩
    left_inv := fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
    right_inv := fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
    map_add' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl
    map_smul' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl }

@[simp]
theorem oddSupertracePullbackEquiv_apply {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d)
    (T : let _ := LieSuperalgebra.ofGradedAlgebra ℬ; oddSupertraceSubmodule ℬ) :
    ((oddSupertracePullbackEquiv 𝒜 ℬ e he T : A →ₗ[R] R)) =
      (T : B →ₗ[R] R).comp e.toLinearMap := by
  dsimp only [oddSupertracePullbackEquiv]; rfl

@[simp]
theorem oddSupertracePullbackEquiv_symm_apply {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d)
    (S : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; oddSupertraceSubmodule 𝒜) :
    (((oddSupertracePullbackEquiv 𝒜 ℬ e he).symm S : B →ₗ[R] R)) =
      (S : A →ₗ[R] R).comp e.symm.toLinearMap := by
  dsimp only [oddSupertracePullbackEquiv]; rfl

private lemma queerCongrAlgEquiv_bracket {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d) (z₁ z₂ : QueerAssoc A) :
    queerCongrAlgEquiv e ((queerSuperLieSuperalgebra 𝒜).bracket z₁ z₂) =
      (queerSuperLieSuperalgebra ℬ).bracket
        (queerCongrAlgEquiv e z₁) (queerCongrAlgEquiv e z₂) := by
  have hhom : ∀ {i j : ZMod 2} {u v : QueerAssoc A},
      u ∈ queerSuperGrading 𝒜 i → v ∈ queerSuperGrading 𝒜 j →
      queerCongrAlgEquiv e ((queerSuperLieSuperalgebra 𝒜).bracket u v) =
        (queerSuperLieSuperalgebra ℬ).bracket
          (queerCongrAlgEquiv e u) (queerCongrAlgEquiv e v) := fun {i j u v} hu hv ↦ by
    have hL : (queerSuperLieSuperalgebra 𝒜).bracket u v = nuSupercomm i j u v :=
      ofGradedNonUnitalAlgebra_bracket_apply_of_mem _ hu hv
    have hR : (queerSuperLieSuperalgebra ℬ).bracket
          (queerCongrAlgEquiv e u) (queerCongrAlgEquiv e v) =
        nuSupercomm i j (queerCongrAlgEquiv e u) (queerCongrAlgEquiv e v) :=
      ofGradedNonUnitalAlgebra_bracket_apply_of_mem _
        ((queerCongrAlgEquiv_mem_grading_iff 𝒜 ℬ e he i u).mpr hu)
        ((queerCongrAlgEquiv_mem_grading_iff 𝒜 ℬ e he j v).mpr hv)
    rw [hL, hR, nuSupercomm_def, nuSupercomm_def, map_sub, map_mul, koszulSign_smul_algEquiv,
      map_mul]
  rw [← proj_zero_add_proj_one (queerSuperGrading 𝒜) z₁,
    ← proj_zero_add_proj_one (queerSuperGrading 𝒜) z₂]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem _ 0 z₁) (proj_mem _ 0 z₂), hhom (proj_mem _ 0 z₁) (proj_mem _ 1 z₂),
    hhom (proj_mem _ 1 z₁) (proj_mem _ 0 z₂), hhom (proj_mem _ 1 z₁) (proj_mem _ 1 z₂)]

/-- Pullback of supertraces between `q(B)` and `q(A)` induced by a parity-preserving equivalence
`e : A ≃ₐ[R] B` for `queerSuperLieSuperalgebra`. -/
def queerSupertracePullbackEquiv {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d) :
    let _ := queerSuperLieSuperalgebra 𝒜; let _ := queerSuperLieSuperalgebra ℬ
    supertraceSubmodule (queerSuperGrading ℬ) ≃ₗ[R]
      supertraceSubmodule (queerSuperGrading 𝒜) :=
  let _ := queerSuperLieSuperalgebra 𝒜; let _ := queerSuperLieSuperalgebra ℬ
  { toFun := fun T ↦ ⟨T.1.comp (queerCongrAlgEquiv e).toLinearMap, fun z₁ z₂ ↦ by
      rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, queerCongrAlgEquiv_bracket 𝒜 ℬ e he]
      exact T.2 _ _⟩
    invFun := fun S ↦ ⟨S.1.comp (queerCongrAlgEquiv e.symm).toLinearMap, fun w₁ w₂ ↦ by
      rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        queerCongrAlgEquiv_bracket ℬ 𝒜 e.symm (grading_symm_iff 𝒜 ℬ e he)]
      exact S.2 _ _⟩
    left_inv := fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
    right_inv := fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
    map_add' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl
    map_smul' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl }

@[simp]
theorem queerSupertracePullbackEquiv_apply {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d)
    (T : let _ := queerSuperLieSuperalgebra ℬ; supertraceSubmodule (queerSuperGrading ℬ)) :
    ((queerSupertracePullbackEquiv 𝒜 ℬ e he T : QueerAssoc A →ₗ[R] R)) =
      (T : QueerAssoc B →ₗ[R] R).comp (queerCongrAlgEquiv e).toLinearMap := by
  dsimp only [queerSupertracePullbackEquiv]; rfl

@[simp]
theorem queerSupertracePullbackEquiv_symm_apply {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d)
    (S : let _ := queerSuperLieSuperalgebra 𝒜; supertraceSubmodule (queerSuperGrading 𝒜)) :
    (((queerSupertracePullbackEquiv 𝒜 ℬ e he).symm S : QueerAssoc B →ₗ[R] R)) =
      (S : QueerAssoc A →ₗ[R] R).comp (queerCongrAlgEquiv e.symm).toLinearMap := by
  dsimp only [queerSupertracePullbackEquiv]; rfl

/-- Pullback of odd supertraces between `q(B)` and `q(A)` induced by a parity-preserving
equivalence `e : A ≃ₐ[R] B` for `queerSuperLieSuperalgebra`. -/
def queerOddSupertracePullbackEquiv {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d) :
    let _ := queerSuperLieSuperalgebra 𝒜; let _ := queerSuperLieSuperalgebra ℬ
    oddSupertraceSubmodule (queerSuperGrading ℬ) ≃ₗ[R]
      oddSupertraceSubmodule (queerSuperGrading 𝒜) :=
  let _ := queerSuperLieSuperalgebra 𝒜; let _ := queerSuperLieSuperalgebra ℬ
  { toFun := fun T ↦
      ⟨(queerSupertracePullbackEquiv 𝒜 ℬ e he ⟨T.1, T.2.1⟩).1,
       (queerSupertracePullbackEquiv 𝒜 ℬ e he ⟨T.1, T.2.1⟩).2,
       fun z hz ↦ T.2.2 (queerCongrAlgEquiv e z)
         ((queerCongrAlgEquiv_mem_grading_iff 𝒜 ℬ e he 0 z).mpr hz)⟩
    invFun := fun S ↦
      ⟨((queerSupertracePullbackEquiv 𝒜 ℬ e he).symm ⟨S.1, S.2.1⟩).1,
       ((queerSupertracePullbackEquiv 𝒜 ℬ e he).symm ⟨S.1, S.2.1⟩).2,
       fun w hw ↦ S.2.2 (queerCongrAlgEquiv e.symm w)
         ((queerCongrAlgEquiv_mem_grading_iff ℬ 𝒜 e.symm
           (grading_symm_iff 𝒜 ℬ e he) 0 w).mpr hw)⟩
    left_inv := fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
    right_inv := fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
    map_add' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl
    map_smul' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl }

@[simp]
theorem queerOddSupertracePullbackEquiv_apply {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d)
    (T : let _ := queerSuperLieSuperalgebra ℬ; oddSupertraceSubmodule (queerSuperGrading ℬ)) :
    ((queerOddSupertracePullbackEquiv 𝒜 ℬ e he T : QueerAssoc A →ₗ[R] R)) =
      (T : QueerAssoc B →ₗ[R] R).comp (queerCongrAlgEquiv e).toLinearMap := by
  dsimp only [queerOddSupertracePullbackEquiv, queerSupertracePullbackEquiv]; rfl

@[simp]
theorem queerOddSupertracePullbackEquiv_symm_apply {R A B : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Ring B] [Algebra R B] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] (e : A ≃ₐ[R] B)
    (he : ∀ d x, e x ∈ ℬ d ↔ x ∈ 𝒜 d)
    (S : let _ := queerSuperLieSuperalgebra 𝒜; oddSupertraceSubmodule (queerSuperGrading 𝒜)) :
    (((queerOddSupertracePullbackEquiv 𝒜 ℬ e he).symm S : QueerAssoc B →ₗ[R] R)) =
      (S : QueerAssoc A →ₗ[R] R).comp (queerCongrAlgEquiv e.symm).toLinearMap := by
  dsimp only [queerOddSupertracePullbackEquiv, queerSupertracePullbackEquiv]; rfl

end GradedTransport

/-! ### Section 3.1: Matrix superalgebra `Mat(p | q)` and `\label{.1}` block embedding -/

section MatrixSuperalgebra

/-- Block parity in `Mat(p | q)`: `0` on diagonal blocks `(inl, inl)` and `(inr, inr)`, and `1`
on off-diagonal blocks `(inl, inr)` and `(inr, inl)`. -/
@[expose] def matrixBlockParity {p q : ℕ} : Fin p ⊕ Fin q → Fin p ⊕ Fin q → ZMod 2
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inr _, Sum.inr _ => 0
  | Sum.inl _, Sum.inr _ => 1
  | Sum.inr _, Sum.inl _ => 1

@[simp, grind =]
theorem matrixBlockParity_inl_inl {p q : ℕ} (i j : Fin p) :
    matrixBlockParity (p := p) (q := q) (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem matrixBlockParity_inr_inr {p q : ℕ} (i j : Fin q) :
    matrixBlockParity (p := p) (q := q) (Sum.inr i) (Sum.inr j) = 0 := rfl

@[simp, grind =]
theorem matrixBlockParity_inl_inr {p q : ℕ} (i : Fin p) (j : Fin q) :
    matrixBlockParity (p := p) (q := q) (Sum.inl i) (Sum.inr j) = 1 := rfl

@[simp, grind =]
theorem matrixBlockParity_inr_inl {p q : ℕ} (i : Fin q) (j : Fin p) :
    matrixBlockParity (p := p) (q := q) (Sum.inr i) (Sum.inl j) = 1 := rfl

@[simp, grind =]
theorem matrixBlockParity_self {p q : ℕ} (i : Fin p ⊕ Fin q) : matrixBlockParity i i = 0 := by
  cases i <;> rfl

theorem matrixBlockParity_add {p q : ℕ} (i k j : Fin p ⊕ Fin q) :
    matrixBlockParity i k + matrixBlockParity k j = matrixBlockParity i j := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  cases i <;> cases k <;> cases j <;> simp [h11]

/-- Canonical `ZMod 2`-grading on `Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R` defining the matrix
superalgebra `Mat(p | q)`. -/
@[expose] def matrixSuperGrading (R : Type*) [CommRing R] (p q : ℕ) (d : ZMod 2) :
    Submodule R (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R) where
  carrier := {M | ∀ i j, matrixBlockParity i j ≠ d → M i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' h₁ h₂ i j hij := by simp [h₁ i j hij, h₂ i j hij]
  smul_mem' r _ h i j hij := by simp [h i j hij]

@[simp, grind =]
theorem mem_matrixSuperGrading_iff {R : Type*} [CommRing R] {p q : ℕ} {d : ZMod 2}
    {M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R} :
    M ∈ matrixSuperGrading R p q d ↔ ∀ i j, matrixBlockParity i j ≠ d → M i j = 0 := Iff.rfl

/-- Homogeneous block projection onto the parity-`d` component of `Mat(p | q)`. -/
@[expose] def matrixBlockProj (R : Type*) [CommRing R] (p q : ℕ) (d : ZMod 2) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R →ₗ[R]
      Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R where
  toFun M := Matrix.of fun i j ↦ if matrixBlockParity i j = d then M i j else 0
  map_add' _ _ := by ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]; split_ifs <;> simp

@[simp, grind =]
theorem matrixBlockProj_apply (R : Type*) [CommRing R] (p q : ℕ) (d : ZMod 2)
    (M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R) (i j : Fin p ⊕ Fin q) :
    matrixBlockProj R p q d M i j = if matrixBlockParity i j = d then M i j else 0 := rfl

theorem matrixBlockProj_mem (R : Type*) [CommRing R] (p q : ℕ) (d : ZMod 2)
    (M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R) :
    matrixBlockProj R p q d M ∈ matrixSuperGrading R p q d := fun i j hij ↦ by simp [hij]

/-- Computable internal `ZMod 2`-direct-sum decomposition of `Mat(p | q)`. -/
instance instDecompositionMatrixSuperGrading (R : Type*) [CommRing R] (p q : ℕ) :
    DirectSum.Decomposition (matrixSuperGrading R p q) :=
  let p0 := (matrixBlockProj R p q 0).codRestrict (matrixSuperGrading R p q 0)
    (matrixBlockProj_mem R p q 0)
  let p1 := (matrixBlockProj R p q 1).codRestrict (matrixSuperGrading R p q 1)
    (matrixBlockProj_mem R p q 1)
  DirectSum.Decomposition.ofLinearMap (matrixSuperGrading R p q)
    ((DirectSum.lof R (ZMod 2) (fun d ↦ ↥(matrixSuperGrading R p q d)) 0).comp p0 +
      (DirectSum.lof R (ZMod 2) (fun d ↦ ↥(matrixSuperGrading R p q d)) 1).comp p1)
    (LinearMap.ext fun M ↦ by
      ext i j
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, Matrix.add_apply, p0, p1, LinearMap.codRestrict_apply,
        matrixBlockProj_apply]
      rcases eq_zero_or_eq_one (matrixBlockParity i j) with h | h <;> simp [h])
    (DirectSum.linearMap_ext R fun d ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      have hsame : ∀ {d' : ZMod 2} (z : ↥(matrixSuperGrading R p q d')),
          ((matrixBlockProj R p q d').codRestrict (matrixSuperGrading R p q d')
            (matrixBlockProj_mem R p q d') z) = z := fun z ↦ Subtype.ext <| by
        ext i j; simp only [LinearMap.codRestrict_apply, matrixBlockProj_apply]
        split_ifs with h
        · rfl
        · exact (z.2 i j h).symm
      have hzero : ∀ {d' d'' : ZMod 2} (hne : d'' ≠ d') (z : ↥(matrixSuperGrading R p q d')),
          ((matrixBlockProj R p q d'').codRestrict (matrixSuperGrading R p q d'')
            (matrixBlockProj_mem R p q d'') z) = 0 := fun hne z ↦ Subtype.ext <| by
        ext i j; simp only [LinearMap.codRestrict_apply, matrixBlockProj_apply,
          ZeroMemClass.coe_zero, Matrix.zero_apply]
        split_ifs with h
        · exact z.2 i j (h.symm ▸ hne)
        · rfl
      rcases eq_zero_or_eq_one d with rfl | rfl
      · rw [show p0 (y : Matrix _ _ R) = y from hsame y,
          show p1 (y : Matrix _ _ R) = 0 from hzero (by decide : (1 : ZMod 2) ≠ 0) y,
          map_zero, add_zero]
      · rw [show p0 (y : Matrix _ _ R) = 0 from hzero (by decide : (0 : ZMod 2) ≠ 1) y,
          show p1 (y : Matrix _ _ R) = y from hsame y, map_zero, zero_add])

/-- Associative `R`-superalgebra structure on `Mat(p | q)`. -/
instance instGradedAlgebraMatrixSuperGrading (R : Type*) [CommRing R] (p q : ℕ) :
    GradedAlgebra (matrixSuperGrading R p q) where
  one_mem i j hij := by
    by_cases heq : i = j
    · subst heq; simp at hij
    · simp [heq]
  mul_mem {d₁ d₂ M N} hM hN i j hij := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk1 : matrixBlockParity i k = d₁
    · have hk2 : matrixBlockParity k j ≠ d₂ := fun hk2 ↦ hij <| by
        rw [← matrixBlockParity_add i k j, hk1, hk2]
      simp [hN k j hk2]
    · simp [hM i k hk1]

/-- Standard even supertrace `str(M) = ∑ i, M_{inl i, inl i} - ∑ j, M_{inr j, inr j}` on
`Mat(p | q)`. -/
@[expose] def blockSupertrace (R : Type*) [CommRing R] (p q : ℕ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R →ₗ[R] R where
  toFun M := ∑ i : Fin p, M (Sum.inl i) (Sum.inl i) - ∑ j : Fin q, M (Sum.inr j) (Sum.inr j)
  map_add' _ _ := by simp only [Matrix.add_apply, Finset.sum_add_distrib]; abel
  map_smul' _ _ := by
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_sub, RingHom.id_apply]

@[simp, grind =]
theorem blockSupertrace_apply (R : Type*) [CommRing R] (p q : ℕ)
    (M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R) :
    blockSupertrace R p q M =
      ∑ i : Fin p, M (Sum.inl i) (Sum.inl i) - ∑ j : Fin q, M (Sum.inr j) (Sum.inr j) := rfl

private lemma sum_mul_diag_eq {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    (f : ι → κ → R) (g : κ → ι → R) :
    (∑ i : ι, ∑ k : κ, f i k * g k i) = ∑ k : κ, ∑ i : ι, g k i * f i k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma matrix_mul_diag_even {R p q : Type*} [CommRing R] [Fintype p] [Fintype q]
    (X Y : Matrix (p ⊕ q) (p ⊕ q) R) (hX01 : ∀ i j, X (Sum.inl i) (Sum.inr j) = 0)
    (hY10 : ∀ j i, Y (Sum.inr j) (Sum.inl i) = 0) (hX10 : ∀ j i, X (Sum.inr j) (Sum.inl i) = 0)
    (hY01 : ∀ i j, Y (Sum.inl i) (Sum.inr j) = 0) :
    (∑ i : p, (X * Y) (Sum.inl i) (Sum.inl i) = ∑ i : p, (Y * X) (Sum.inl i) (Sum.inl i)) ∧
    (∑ j : q, (X * Y) (Sum.inr j) (Sum.inr j) = ∑ j : q, (Y * X) (Sum.inr j) (Sum.inr j)) := by
  refine ⟨?_, ?_⟩ <;>
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, hX01, hY10, hX10, hY01, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
      exact sum_mul_diag_eq _ _

private lemma matrix_mul_diag_odd {R p q : Type*} [CommRing R] [Fintype p] [Fintype q]
    (X Y : Matrix (p ⊕ q) (p ⊕ q) R) (hX00 : ∀ i j, X (Sum.inl i) (Sum.inl j) = 0)
    (hY00 : ∀ i j, Y (Sum.inl i) (Sum.inl j) = 0) (hX11 : ∀ i j, X (Sum.inr i) (Sum.inr j) = 0)
    (hY11 : ∀ i j, Y (Sum.inr i) (Sum.inr j) = 0) :
    (∑ i : p, (X * Y) (Sum.inl i) (Sum.inl i) = ∑ j : q, (Y * X) (Sum.inr j) (Sum.inr j)) ∧
    (∑ i : p, (Y * X) (Sum.inl i) (Sum.inl i) = ∑ j : q, (X * Y) (Sum.inr j) (Sum.inr j)) := by
  refine ⟨?_, ?_⟩ <;>
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, hX00, hY00, hX11, hY11, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero]
      exact sum_mul_diag_eq _ _

/-- `blockSupertrace R p q` is an even supertrace on `Mat(p | q)`. -/
theorem isEvenSupertrace_blockSupertrace (R : Type*) [CommRing R] (p q : ℕ) :
    let _ := LieSuperalgebra.ofGradedAlgebra (matrixSuperGrading R p q)
    IsEvenSupertrace (matrixSuperGrading R p q) (blockSupertrace R p q) := by
  let 𝒜 := matrixSuperGrading R p q
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  have hodd : ∀ M ∈ 𝒜 1, blockSupertrace R p q M = 0 := fun M hM ↦ by
    rw [blockSupertrace_apply]
    simp [(fun i ↦ hM _ _ (by simp) : ∀ i : Fin p, M (Sum.inl i) (Sum.inl i) = 0),
      (fun j ↦ hM _ _ (by simp) : ∀ j : Fin q, M (Sum.inr j) (Sum.inr j) = 0)]
  refine ⟨fun M N ↦ ?_, hodd⟩
  have hhom : ∀ {d₁ d₂ : ZMod 2} {X Y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R},
      X ∈ 𝒜 d₁ → Y ∈ 𝒜 d₂ →
        blockSupertrace R p q ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket X Y) = 0 := by
    intro d₁ d₂ X Y hX hY
    rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hX hY, supercommutator_def]
    rcases eq_zero_or_eq_one d₁ with rfl | rfl <;> rcases eq_zero_or_eq_one d₂ with rfl | rfl
    · rw [koszulSign_zero_left, one_smul, map_sub, blockSupertrace_apply, blockSupertrace_apply]
      obtain ⟨hinl, hinr⟩ := matrix_mul_diag_even X Y (fun _ _ ↦ hX _ _ (by simp))
        (fun _ _ ↦ hY _ _ (by simp)) (fun _ _ ↦ hX _ _ (by simp)) (fun _ _ ↦ hY _ _ (by simp))
      rw [hinl, hinr, sub_self]
    · exact hodd _ (by simpa using supercommutator_mem hX hY)
    · exact hodd _ (by simpa using supercommutator_mem hX hY)
    · rw [koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add, map_add,
        blockSupertrace_apply, blockSupertrace_apply]
      obtain ⟨h1, h2⟩ := matrix_mul_diag_odd X Y (fun _ _ ↦ hX _ _ (by simp))
        (fun _ _ ↦ hY _ _ (by simp)) (fun _ _ ↦ hX _ _ (by simp)) (fun _ _ ↦ hY _ _ (by simp))
      rw [h1, h2]; abel
  rw [← proj_zero_add_proj_one 𝒜 M, ← proj_zero_add_proj_one 𝒜 N]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem 𝒜 0 M) (proj_mem 𝒜 0 N), hhom (proj_mem 𝒜 0 M) (proj_mem 𝒜 1 N),
    hhom (proj_mem 𝒜 1 M) (proj_mem 𝒜 0 N), hhom (proj_mem 𝒜 1 M) (proj_mem 𝒜 1 N)]
  simp

private lemma matrix_sum_eq_sum_single {R α : Type*} [CommRing R] [Fintype α] [DecidableEq α]
    (M : Matrix α α R) : M = ∑ u : α, ∑ v : α, M u v • Matrix.single u v (1 : R) := by
  simpa [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single M

private lemma single_mem_matrixSuperGrading {R : Type*} [CommRing R] {p q : ℕ}
    (u v : Fin p ⊕ Fin q) :
    Matrix.single u v (1 : R) ∈ matrixSuperGrading R p q (matrixBlockParity u v) := fun i j hij ↦ by
  by_cases h : u = i ∧ v = j
  · rcases h with ⟨rfl, rfl⟩; exact absurd rfl hij
  · simp [h]

private lemma fromBlocks_one_mem_matrixSuper {R : Type*} [CommRing R] {p q : ℕ} :
    (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) R) 0 0 0) ∈ matrixSuperGrading R p q 0 := by
  rintro (a | a) (b | b) hab <;> simp at hab ⊢

private lemma fromBlocks_one_comm_inl_inr {R : Type*} [CommRing R] {p q : ℕ} (i : Fin p)
    (j : Fin q) :
    (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) R) 0 0 0) *
        (Matrix.single (Sum.inl i) (Sum.inr j) 1 :
          Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R) -
      (Matrix.single (Sum.inl i) (Sum.inr j) 1 :
          Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R) *
        (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) R) 0 0 0) =
      Matrix.single (Sum.inl i) (Sum.inr j) 1 := by
  ext (a | a) (b | b) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, eq_comm]

private lemma fromBlocks_one_comm_inr_inl {R : Type*} [CommRing R] {p q : ℕ} (i : Fin q)
    (j : Fin p) :
    (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) R) 0 0 0) *
        (Matrix.single (Sum.inr i) (Sum.inl j) 1 :
          Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R) -
      (Matrix.single (Sum.inr i) (Sum.inl j) 1 :
          Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R) *
        (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) R) 0 0 0) =
      -Matrix.single (Sum.inr i) (Sum.inl j) 1 := by
  ext (a | a) (b | b) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, eq_comm]

private lemma single_diag_comm_single {R α : Type*} [CommRing R] [Fintype α] [DecidableEq α]
    {u v : α} (hne : u ≠ v) :
    Matrix.single u u (1 : R) * Matrix.single u v (1 : R) -
      Matrix.single u v (1 : R) * Matrix.single u u (1 : R) = Matrix.single u v (1 : R) := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply]
  have h1 : (∑ x : α, (if u = a ∧ u = x then (1 : R) else 0) *
      if u = x ∧ v = b then (1 : R) else 0) = if u = a ∧ v = b then 1 else 0 := by
    rw [Finset.sum_eq_single u (fun x _ hxu ↦ by simp [hxu.symm])
      (fun hu ↦ absurd (Finset.mem_univ u) hu)]
    by_cases ha : u = a <;> by_cases hb : v = b <;> simp [ha, hb]
  have h2 : (∑ x : α, (if u = a ∧ v = x then (1 : R) else 0) *
      if u = x ∧ u = b then (1 : R) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      by_cases hvx : v = x <;> by_cases hux : u = x
      · exact False.elim (hne (hux.trans hvx.symm))
      · simp [hux]
      · simp [hvx]
      · simp [hux]
  rw [h1, h2, sub_zero]

private lemma single_comm_swap {R α : Type*} [CommRing R] [Fintype α] [DecidableEq α] (u v : α) :
    Matrix.single u v (1 : R) * Matrix.single v u (1 : R) -
      Matrix.single v u (1 : R) * Matrix.single u v (1 : R) =
    Matrix.single u u (1 : R) - Matrix.single v v (1 : R) := by
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul]

private lemma matrix_parity_one_sum {R : Type*} [CommRing R] {p q : ℕ}
    (f : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R →ₗ[R] R)
    (hf : ∀ (u v : Fin p ⊕ Fin q), matrixBlockParity u v = 1 → f (Matrix.single u v 1) = 0)
    {M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R} (hM : M ∈ matrixSuperGrading R p q 1) :
    f M = 0 := by
  conv_lhs => rw [matrix_sum_eq_sum_single M]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
    by_cases huv : matrixBlockParity u v = 1
    · rw [hf u v huv, mul_zero]
    · rw [hM u v huv, zero_mul]

private lemma nonempty_sum_fin_of_le {p q : ℕ} (hpq : 1 ≤ p + q) : Nonempty (Fin p ⊕ Fin q) := by
  rw [← Fintype.card_pos_iff, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega

private lemma finrank_eq_one_of_span_singleton {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] (x : M) (hx : x ≠ 0) (htop : Submodule.span K ({x} : Set M) = ⊤) :
    Module.finrank K M = 1 := by
  rw [← finrank_top K, ← htop, finrank_span_singleton hx]

private lemma finrank_supertrace_eq_odd_of_even_bot {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    (hev : evenSupertraceSubmodule ℒ = ⊥) :
    Module.finrank K (supertraceSubmodule ℒ) = Module.finrank K (oddSupertraceSubmodule ℒ) := by
  let e : supertraceSubmodule ℒ ≃ₗ[K] oddSupertraceSubmodule ℒ :=
    { toFun := fun T ↦ (supertraceParityEquiv ℒ T).2
      invFun := fun T₁ ↦ (supertraceParityEquiv ℒ).symm (0, T₁)
      left_inv := fun T ↦ by
        have h0 : (supertraceParityEquiv ℒ T).1 = 0 :=
          Subtype.ext ((Submodule.mem_bot K).mp (hev ▸ (supertraceParityEquiv ℒ T).1.2))
        have hp : (0, (supertraceParityEquiv ℒ T).2) = supertraceParityEquiv ℒ T :=
          Prod.ext h0.symm rfl
        exact (congrArg (supertraceParityEquiv ℒ).symm hp).trans
          ((supertraceParityEquiv ℒ).left_inv T)
      right_inv := fun T₁ ↦ congrArg Prod.snd ((supertraceParityEquiv ℒ).right_inv (0, T₁))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  exact LinearEquiv.finrank_eq e

/-- Uniqueness of supertrace on `Mat(p | q)` up to scalar: for `1 ≤ p + q`, every supertrace
`T` on `(Mat(p | q), matrixSuperGrading R p q)` is a scalar multiple of `blockSupertrace R p q`,
with scalar `T (E_{i₀, i₀})` for `i₀ : Fin p ⊕ Fin q` (negated if `i₀` is `Sum.inr _`). -/
theorem eq_smul_blockSupertrace_of_isSupertrace (R : Type*) [CommRing R] {p q : ℕ}
    (i₀ : Fin p ⊕ Fin q)
    {T : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R →ₗ[R] R}
    (hT :
      let _ := LieSuperalgebra.ofGradedAlgebra (matrixSuperGrading R p q)
      IsSupertrace (matrixSuperGrading R p q) T) :
    let c : R := Sum.elim (fun _ ↦ T (Matrix.single i₀ i₀ 1))
      (fun _ ↦ -T (Matrix.single i₀ i₀ 1)) i₀
    T = c • blockSupertrace R p q := by
  let 𝒜 := matrixSuperGrading R p q
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  have hE10 := fromBlocks_one_mem_matrixSuper (R := R) (p := p) (q := q)
  have hkill1 : ∀ (u v : Fin p ⊕ Fin q), matrixBlockParity u v = 1 →
      T (Matrix.single u v 1) = 0 := fun u v huv ↦ by
    have hm : Matrix.single u v (1 : R) ∈ 𝒜 1 := huv ▸ single_mem_matrixSuperGrading u v
    have hsc := LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hE10 hm
    rw [supercommutator_def, koszulSign_zero_left, one_smul] at hsc
    rcases u with i | i <;> rcases v with j | j
    · simp at huv
    · rw [← fromBlocks_one_comm_inl_inr i j, ← hsc]; exact hT _ _
    · rw [← neg_neg (Matrix.single (Sum.inr i) (Sum.inl j) (1 : R)),
        ← fromBlocks_one_comm_inr_inl i j, ← hsc, map_neg, hT _ _, neg_zero]
    · simp at huv
  have hoff0 : ∀ (u v : Fin p ⊕ Fin q), matrixBlockParity u v = 0 → u ≠ v →
      T (Matrix.single u v 1) = 0 := fun u v huv hne ↦ by
    have hsc := LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜
      (matrixBlockParity_self u ▸ single_mem_matrixSuperGrading u u)
      (huv ▸ single_mem_matrixSuperGrading u v)
    rw [supercommutator_def, koszulSign_zero_left, one_smul] at hsc
    rw [← single_diag_comm_single (R := R) hne, ← hsc]
    exact hT _ _
  have hdiag_same : ∀ (u v : Fin p ⊕ Fin q), matrixBlockParity u v = 0 →
      T (Matrix.single u u 1) = T (Matrix.single v v 1) := fun u v huv ↦ by
    have hmvu : Matrix.single v u (1 : R) ∈ 𝒜 0 :=
      (by cases u <;> cases v <;> simp_all : matrixBlockParity v u = 0) ▸
        single_mem_matrixSuperGrading v u
    have hz := hT (Matrix.single u v 1) (Matrix.single v u 1)
    rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜
      (huv ▸ single_mem_matrixSuperGrading u v) hmvu, supercommutator_def,
      koszulSign_zero_left, one_smul, single_comm_swap, map_sub] at hz
    exact sub_eq_zero.mp hz
  have hdiag_opp : ∀ (i : Fin p) (j : Fin q),
      T (Matrix.single (Sum.inl i) (Sum.inl i) 1) =
        -T (Matrix.single (Sum.inr j) (Sum.inr j) 1) := fun i j ↦ by
    have hz := hT (Matrix.single (Sum.inl i) (Sum.inr j) 1)
      (Matrix.single (Sum.inr j) (Sum.inl i) 1)
    rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜
      (single_mem_matrixSuperGrading (R := R) (Sum.inl i) (Sum.inr j))
      (single_mem_matrixSuperGrading (R := R) (Sum.inr j) (Sum.inl i)),
      supercommutator_def, matrixBlockParity_inl_inr, matrixBlockParity_inr_inl,
      koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add,
      Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul, map_add] at hz
    exact eq_neg_of_add_eq_zero_left hz
  let c : R := Sum.elim (fun _ ↦ T (Matrix.single i₀ i₀ 1))
    (fun _ ↦ -T (Matrix.single i₀ i₀ 1)) i₀
  have hdiag_inl : ∀ i : Fin p, T (Matrix.single (Sum.inl i) (Sum.inl i) 1) = c := fun i ↦ by
    rcases i₀ with i₀ | j₀
    · exact hdiag_same (Sum.inl i) (Sum.inl i₀) rfl
    · exact hdiag_opp i j₀
  have hdiag_inr : ∀ j : Fin q, T (Matrix.single (Sum.inr j) (Sum.inr j) 1) = -c := fun j ↦ by
    rcases i₀ with i₀ | j₀
    · exact neg_eq_iff_eq_neg.mp (hdiag_opp i₀ j).symm
    · simp only [c, Sum.elim_inr, neg_neg]; exact hdiag_same (Sum.inr j) (Sum.inr j₀) rfl
  ext M
  conv_lhs => rw [matrix_sum_eq_sum_single M]
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.smul_apply, blockSupertrace_apply]
  have hrow : ∀ u : Fin p ⊕ Fin q,
      (∑ v : Fin p ⊕ Fin q, M u v * T (Matrix.single u v 1)) =
        M u u * T (Matrix.single u u 1) := fun u ↦
    Finset.sum_eq_single u (fun v _ hvu ↦ by
      rcases eq_zero_or_eq_one (matrixBlockParity u v) with h0 | h1
      · rw [hoff0 u v h0 hvu.symm, mul_zero]
      · rw [hkill1 u v h1, mul_zero]) (fun hu ↦ absurd (Finset.mem_univ u) hu)
  simp_rw [hrow, Fintype.sum_sum_type, hdiag_inl, hdiag_inr, mul_neg, Finset.sum_neg_distrib,
    ← Finset.sum_mul]
  change (∑ i : Fin p, M (Sum.inl i) (Sum.inl i)) * c +
      -((∑ j : Fin q, M (Sum.inr j) (Sum.inr j)) * c) =
    c * (∑ i : Fin p, M (Sum.inl i) (Sum.inl i) - ∑ j : Fin q, M (Sum.inr j) (Sum.inr j))
  ring

/-- Over a field `K`, for `1 ≤ p + q`, the space of supertraces on `Mat(p | q)` is `1`-dimensional
and spanned by `blockSupertrace K p q`. -/
theorem finrank_supertraceSubmodule_matrixSuper (K : Type*) [Field K] {p q : ℕ}
    (hpq : 1 ≤ p + q) :
    let _ := LieSuperalgebra.ofGradedAlgebra (matrixSuperGrading K p q)
    Module.finrank K (supertraceSubmodule (matrixSuperGrading K p q)) = 1 := by
  let _ := LieSuperalgebra.ofGradedAlgebra (matrixSuperGrading K p q)
  obtain ⟨i₀⟩ := nonempty_sum_fin_of_le hpq
  let B : supertraceSubmodule (matrixSuperGrading K p q) :=
    ⟨blockSupertrace K p q, (isEvenSupertrace_blockSupertrace K p q).1⟩
  have hBne : B ≠ 0 := fun h ↦ by
    have hval := LinearMap.congr_fun (congrArg Subtype.val h) (Matrix.single i₀ i₀ (1 : K))
    rcases i₀ with i₀ | j₀ <;> simp [B, Matrix.single_apply] at hval
  exact finrank_eq_one_of_span_singleton B hBne (eq_top_iff.mpr fun ⟨T, hT⟩ _ ↦
    Submodule.mem_span_singleton.mpr
      ⟨Sum.elim (fun _ ↦ T (Matrix.single i₀ i₀ 1)) (fun _ ↦ -T (Matrix.single i₀ i₀ 1)) i₀,
        Subtype.ext (eq_smul_blockSupertrace_of_isSupertrace K i₀ hT).symm⟩)

/-- Section 1.2: `queerToBlockMatrix R n : QueerAssoc (Mat_n(R)) →ₐ[R] Mat(n | n)`
preserves the `ZMod 2`-grading `queerGrading ↔ matrixSuperGrading`. -/
theorem queerToBlockMatrix_mem_grading_iff (R : Type*) [CommRing R] (n : ℕ) (d : ZMod 2)
    (z : QueerAssoc (Matrix (Fin n) (Fin n) R)) :
    queerToBlockMatrix R n z ∈ matrixSuperGrading R n n d ↔
      z ∈ queerGrading R (Matrix (Fin n) (Fin n) R) d := by
  have h11 : ∀ i j, queerToBlockMatrix R n z (Sum.inl i) (Sum.inl j) = z.fst i j := fun _ _ ↦ rfl
  have h12 : ∀ i j, queerToBlockMatrix R n z (Sum.inl i) (Sum.inr j) = z.snd i j := fun _ _ ↦ rfl
  have h21 : ∀ i j, queerToBlockMatrix R n z (Sum.inr i) (Sum.inl j) = z.snd i j := fun _ _ ↦ rfl
  have h22 : ∀ i j, queerToBlockMatrix R n z (Sum.inr i) (Sum.inr j) = z.fst i j := fun _ _ ↦ rfl
  rcases eq_zero_or_eq_one d with rfl | rfl
  · rw [mem_matrixSuperGrading_iff, mem_queerGrading_zero_iff]
    refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun hz i j hij ↦ ?_⟩
    · have h' := h (Sum.inl i) (Sum.inr j) (by simp)
      rwa [h12] at h'
    · rcases i with i | i <;> rcases j with j | j
      · exact absurd rfl hij
      · simp [h12, hz]
      · simp [h21, hz]
      · exact absurd rfl hij
  · rw [mem_matrixSuperGrading_iff, mem_queerGrading_one_iff]
    refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun hz i j hij ↦ ?_⟩
    · have h' := h (Sum.inl i) (Sum.inl j) (by simp)
      rwa [h11] at h'
    · rcases i with i | i <;> rcases j with j | j
      · simp [h11, hz]
      · exact absurd rfl hij
      · exact absurd rfl hij
      · simp [h22, hz]

/-- Section 1.2: `queerToBlockMatrix R n` is a graded Lie superalgebra embedding
`q(n) ↪ gl(n | n)`, intertwining the Lie superbracket on `q(Mat_n(R))` with the supercommutator
bracket on `Mat(n | n)`. -/
theorem queerToBlockMatrix_bracket (R : Type*) [CommRing R] (n : ℕ)
    (z₁ z₂ : QueerAssoc (Matrix (Fin n) (Fin n) R)) :
    queerToBlockMatrix R n ((queerLieSuperalgebra R (Matrix (Fin n) (Fin n) R)).bracket z₁ z₂) =
      (LieSuperalgebra.ofGradedAlgebra (matrixSuperGrading R n n)).bracket
        (queerToBlockMatrix R n z₁) (queerToBlockMatrix R n z₂) := by
  let _ := queerLieSuperalgebra R (Matrix (Fin n) (Fin n) R)
  let _ := LieSuperalgebra.ofGradedAlgebra (matrixSuperGrading R n n)
  have hhom : ∀ {i j : ZMod 2} {u v : QueerAssoc (Matrix (Fin n) (Fin n) R)},
      u ∈ queerGrading R (Matrix (Fin n) (Fin n) R) i →
      v ∈ queerGrading R (Matrix (Fin n) (Fin n) R) j →
      queerToBlockMatrix R n ((queerLieSuperalgebra R (Matrix (Fin n) (Fin n) R)).bracket u v) =
        (LieSuperalgebra.ofGradedAlgebra (matrixSuperGrading R n n)).bracket
          (queerToBlockMatrix R n u) (queerToBlockMatrix R n v) := fun {i j u v} hu hv ↦ by
    rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem (matrixSuperGrading R n n)
      ((queerToBlockMatrix_mem_grading_iff R n i u).mpr hu)
      ((queerToBlockMatrix_mem_grading_iff R n j v).mpr hv), supercommutator_def]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hu₀ : queerInl u.fst = u := QueerAssoc.ext rfl (mem_queerGrading_zero_iff.mp hu).symm
      have hv₀ : queerInl v.fst = v := QueerAssoc.ext rfl (mem_queerGrading_zero_iff.mp hv).symm
      rw [← hu₀, ← hv₀, bracket_queerInl_queerInl, show queerInl (u.fst * v.fst - v.fst * u.fst) =
        queerInl u.fst * queerInl v.fst - queerInl v.fst * queerInl u.fst by ext <;> simp,
        map_sub, map_mul, map_mul, koszulSign_zero_left, one_smul]
    · have hu₀ : queerInl u.fst = u := QueerAssoc.ext rfl (mem_queerGrading_zero_iff.mp hu).symm
      have hv₁ : queerPi v.snd = v := QueerAssoc.ext (mem_queerGrading_one_iff.mp hv).symm rfl
      rw [← hu₀, ← hv₁, bracket_queerInl_queerPi, show queerPi (u.fst * v.snd - v.snd * u.fst) =
        queerInl u.fst * queerPi v.snd - queerPi v.snd * queerInl u.fst by ext <;> simp,
        map_sub, map_mul, map_mul, koszulSign_zero_left, one_smul]
    · have hu₁ : queerPi u.snd = u := QueerAssoc.ext (mem_queerGrading_one_iff.mp hu).symm rfl
      have hv₀ : queerInl v.fst = v := QueerAssoc.ext rfl (mem_queerGrading_zero_iff.mp hv).symm
      rw [← hu₁, ← hv₀, bracket_queerPi_queerInl, show queerPi (u.snd * v.fst - v.fst * u.snd) =
        queerPi u.snd * queerInl v.fst - queerInl v.fst * queerPi u.snd by ext <;> simp,
        map_sub, map_mul, map_mul, koszulSign_zero_right, one_smul]
    · have hu₁ : queerPi u.snd = u := QueerAssoc.ext (mem_queerGrading_one_iff.mp hu).symm rfl
      have hv₁ : queerPi v.snd = v := QueerAssoc.ext (mem_queerGrading_one_iff.mp hv).symm rfl
      rw [← hu₁, ← hv₁, bracket_queerPi_queerPi, show queerInl (u.snd * v.snd + v.snd * u.snd) =
        queerPi u.snd * queerPi v.snd + queerPi v.snd * queerPi u.snd by ext <;> simp,
        map_add, map_mul, map_mul, koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add]
  rw [← proj_zero_add_proj_one (queerGrading R (Matrix (Fin n) (Fin n) R)) z₁,
    ← proj_zero_add_proj_one (queerGrading R (Matrix (Fin n) (Fin n) R)) z₂]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem _ 0 z₁) (proj_mem _ 0 z₂), hhom (proj_mem _ 0 z₁) (proj_mem _ 1 z₂),
    hhom (proj_mem _ 1 z₁) (proj_mem _ 0 z₂), hhom (proj_mem _ 1 z₁) (proj_mem _ 1 z₂)]

/-- Queertrace `qtr(X, Y) = tr(Y)` on `q(Mat(p | q))`. -/
@[expose] def queerBlockSupertrace (R : Type*) [CommRing R] (p q : ℕ) :
    QueerAssoc (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R) →ₗ[R] R :=
  (Matrix.traceLinearMap (Fin p ⊕ Fin q) R R).comp (queerSndLinearMap R _)

@[simp, grind =]
theorem queerBlockSupertrace_apply (R : Type*) [CommRing R] (p q : ℕ)
    (z : QueerAssoc (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R)) :
    queerBlockSupertrace R p q z = Matrix.trace z.snd := rfl

/-- On `q(Mat(p | q))` with `2` invertible in `R`, every even supertrace vanishes. -/
theorem queerMatrixSuper_no_evenSupertrace (R : Type*) [CommRing R] [Invertible (2 : R)]
    (p q : ℕ) {T : QueerAssoc (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R) →ₗ[R] R}
    (hT : let _ := queerSuperLieSuperalgebra (matrixSuperGrading R p q)
      IsEvenSupertrace (queerSuperGrading (matrixSuperGrading R p q)) T) : T = 0 :=
  no_evenSupertrace_queerSuper_of_invertible_two (matrixSuperGrading R p q) hT

/-- `queerBlockSupertrace R p q` is an odd supertrace on `q(Mat(p | q))`. -/
theorem isOddSupertrace_queerBlockSupertrace (R : Type*) [CommRing R] (p q : ℕ) :
    let _ := queerSuperLieSuperalgebra (matrixSuperGrading R p q)
    IsOddSupertrace (queerSuperGrading (matrixSuperGrading R p q)) (queerBlockSupertrace R p q) :=
  isOddSupertrace_queerSnd_of_trace (matrixSuperGrading R p q)
    (Matrix.traceLinearMap (Fin p ⊕ Fin q) R R) (fun X Y ↦ Matrix.trace_mul_comm X Y)
    (fun M hM ↦ by
      rw [Matrix.traceLinearMap_apply, Matrix.trace]
      exact Finset.sum_eq_zero fun i _ ↦ hM i i (by simp))

/-- When `1 ≤ p + q` and `R` is nontrivial, `queerBlockSupertrace R p q` is nonzero. -/
theorem queerBlockSupertrace_ne_zero (R : Type*) [CommRing R] [Nontrivial R] {p q : ℕ}
    (hpq : 1 ≤ p + q) : queerBlockSupertrace R p q ≠ 0 := by
  intro h
  obtain ⟨i₀⟩ := nonempty_sum_fin_of_le hpq
  have hval := LinearMap.congr_fun h (queerPi (Matrix.single i₀ i₀ (1 : R)))
  rw [queerBlockSupertrace_apply, queerPi_snd, LinearMap.zero_apply, Matrix.trace_single_eq_same]
    at hval
  exact one_ne_zero hval

/-- Uniqueness of supertrace on `q(Mat(p | q))` up to scalar (`main.tex` §3.1, line 272):
when `2` is invertible in `R`, for any `i₀ : Fin p ⊕ Fin q` (existing whenever `1 ≤ p + q`), every
supertrace `T` on `q(Mat(p | q))` equals `T (Π(E_{i₀, i₀})) • queerBlockSupertrace R p q`. -/
theorem eq_smul_queerBlockSupertrace_of_isSupertrace (R : Type*) [CommRing R] [Invertible (2 : R)]
    {p q : ℕ} (i₀ : Fin p ⊕ Fin q)
    {T : QueerAssoc (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R) →ₗ[R] R}
    (hT :
      let _ := queerSuperLieSuperalgebra (matrixSuperGrading R p q)
      IsSupertrace (queerSuperGrading (matrixSuperGrading R p q)) T) :
    T = T (queerPi (Matrix.single i₀ i₀ 1)) • queerBlockSupertrace R p q := by
  let 𝒜 := matrixSuperGrading R p q
  let _ := queerSuperLieSuperalgebra 𝒜
  rcases (supertrace_eq_even_add_odd (queerSuperGrading 𝒜) hT).exists with
    ⟨⟨T₀, T₁⟩, hT₀, hT₁, hsum⟩
  dsimp only at hT₀ hT₁ hsum
  subst hsum
  have hT₀_zero : T₀ = 0 := no_evenSupertrace_queerSuper_of_invertible_two 𝒜 hT₀
  rw [hT₀_zero, zero_add]
  have hT₁_iff := (oddSupertraceQueerSuper_iff 𝒜 T₁).mp hT₁
  have hE10 := fromBlocks_one_mem_matrixSuper (R := R) (p := p) (q := q)
  have hkill_inl1 : ∀ (u v : Fin p ⊕ Fin q), matrixBlockParity u v = 1 →
      T₁ (queerInl (Matrix.single u v 1)) = 0 := fun u v huv ↦ by
    have hm : Matrix.single u v (1 : R) ∈ 𝒜 1 := huv ▸ single_mem_matrixSuperGrading u v
    rcases u with i | i <;> rcases v with j | j
    · simp at huv
    · rw [← fromBlocks_one_comm_inl_inr i j]; exact hT₁_iff.2.2.1 _ hE10 _ hm
    · rw [← neg_neg (Matrix.single (Sum.inr i) (Sum.inl j) (1 : R)),
        ← fromBlocks_one_comm_inr_inl i j, ← queerInlLinearMap_apply R, map_neg, map_neg,
        queerInlLinearMap_apply, hT₁_iff.2.2.1 _ hE10 _ hm, neg_zero]
    · simp at huv
  have hkill_inl : ∀ M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R,
      T₁ (queerInl M) = 0 := fun M ↦ by
    rw [← proj_zero_add_proj_one 𝒜 M, ← queerInlLinearMap_apply R, map_add, map_add,
      queerInlLinearMap_apply, queerInlLinearMap_apply, hT₁_iff.1 _ (proj_mem 𝒜 0 M), zero_add]
    exact matrix_parity_one_sum (T₁.comp (queerInlLinearMap R _)) hkill_inl1 (proj_mem 𝒜 1 M)
  have hpi_off0 : ∀ (u v : Fin p ⊕ Fin q), matrixBlockParity u v = 0 → u ≠ v →
      T₁ (queerPi (Matrix.single u v 1)) = 0 := fun u v huv hne ↦ by
    rw [← single_diag_comm_single (R := R) hne]
    exact hT₁_iff.2.2.2.1 _ (matrixBlockParity_self u ▸ single_mem_matrixSuperGrading u u) _
      (huv ▸ single_mem_matrixSuperGrading u v)
  have hpi_diag_same : ∀ (u v : Fin p ⊕ Fin q), matrixBlockParity u v = 0 →
      T₁ (queerPi (Matrix.single u u 1)) = T₁ (queerPi (Matrix.single v v 1)) := fun u v huv ↦ by
    have hmvu : Matrix.single v u (1 : R) ∈ 𝒜 0 :=
      (by cases u <;> cases v <;> simp_all : matrixBlockParity v u = 0) ▸
        single_mem_matrixSuperGrading v u
    have hz := hT₁_iff.2.2.2.1 _ (huv ▸ single_mem_matrixSuperGrading u v) _ hmvu
    rw [single_comm_swap, ← queerPiLinearMap_apply R, map_sub, queerPiLinearMap_apply,
      queerPiLinearMap_apply, map_sub] at hz
    exact sub_eq_zero.mp hz
  have hpi_diag_cross : ∀ (i : Fin p) (j : Fin q),
      T₁ (queerPi (Matrix.single (Sum.inl i) (Sum.inl i) 1)) =
        T₁ (queerPi (Matrix.single (Sum.inr j) (Sum.inr j) 1)) := fun i j ↦ by
    have hz := hT₁_iff.2.2.2.2 _
      (single_mem_matrixSuperGrading (R := R) (Sum.inl i) (Sum.inr j)) _
      (single_mem_matrixSuperGrading (R := R) (Sum.inr j) (Sum.inl i))
    rw [single_comm_swap, ← queerPiLinearMap_apply R, map_sub, queerPiLinearMap_apply,
      queerPiLinearMap_apply, map_sub] at hz
    exact sub_eq_zero.mp hz
  have hpi_diag : ∀ u : Fin p ⊕ Fin q,
      T₁ (queerPi (Matrix.single u u 1)) = T₁ (queerPi (Matrix.single i₀ i₀ 1)) := fun u ↦ by
    rcases u with i | j <;> rcases i₀ with i₀ | j₀
    · exact hpi_diag_same (Sum.inl i) (Sum.inl i₀) rfl
    · exact hpi_diag_cross i j₀
    · exact (hpi_diag_cross i₀ j).symm
    · exact hpi_diag_same (Sum.inr j) (Sum.inr j₀) rfl
  ext z
  rw [eq_queerInl_add_queerPi z, map_add, hkill_inl z.fst, zero_add]
  have hzsnd : queerPi z.snd =
      ∑ u : Fin p ⊕ Fin q, ∑ v : Fin p ⊕ Fin q, z.snd u v • queerPi (Matrix.single u v 1) := by
    change queerPiLinearMap R _ z.snd = _
    conv_lhs => rw [matrix_sum_eq_sum_single z.snd]
    simp only [map_sum, map_smul, queerPiLinearMap_apply]
  have hrow : ∀ u : Fin p ⊕ Fin q,
      (∑ v : Fin p ⊕ Fin q, T₁ (z.snd u v • queerPi (Matrix.single u v 1))) =
        z.snd u u * T₁ (queerPi (Matrix.single i₀ i₀ 1)) := fun u ↦ by
    simp only [map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single u (fun v _ hvu ↦ by
      rcases eq_zero_or_eq_one (matrixBlockParity u v) with h0 | h1
      · rw [hpi_off0 u v h0 hvu.symm, mul_zero]
      · rw [hT₁_iff.2.1 _ (h1 ▸ single_mem_matrixSuperGrading u v), mul_zero])
      (fun hu ↦ absurd (Finset.mem_univ u) hu), hpi_diag u]
  have hsum_eq : (∑ u : Fin p ⊕ Fin q,
      ∑ v : Fin p ⊕ Fin q, T₁ (z.snd u v • queerPi (Matrix.single u v 1))) =
      Matrix.trace z.snd * T₁ (queerPi (Matrix.single i₀ i₀ 1)) := by
    simp_rw [hrow, ← Finset.sum_mul]; rfl
  have hlhs : T₁ (queerPi z.snd) =
      Matrix.trace z.snd * T₁ (queerPi (Matrix.single i₀ i₀ 1)) := by
    rw [hzsnd, map_sum]
    simp_rw [map_sum]
    exact hsum_eq
  rw [hlhs, LinearMap.smul_apply, smul_eq_mul, ← eq_queerInl_add_queerPi z,
    queerBlockSupertrace_apply, mul_comm]

/-- For `1 ≤ p + q` and `[Invertible (2 : R)]`, `supertraceSubmodule (queerSuperGrading ...)` is
spanned over `R` by `queerBlockSupertrace R p q`. -/
theorem supertraceSubmodule_queerMatrixSuper_eq_span (R : Type*) [CommRing R] [Invertible (2 : R)]
    {p q : ℕ} (hpq : 1 ≤ p + q) :
    let _ := queerSuperLieSuperalgebra (matrixSuperGrading R p q)
    supertraceSubmodule (queerSuperGrading (matrixSuperGrading R p q)) =
      R ∙ queerBlockSupertrace R p q := by
  let _ := queerSuperLieSuperalgebra (matrixSuperGrading R p q)
  obtain ⟨i₀⟩ := nonempty_sum_fin_of_le hpq
  refine le_antisymm (fun T hT ↦ Submodule.mem_span_singleton.mpr
      ⟨T (queerPi (Matrix.single i₀ i₀ 1)),
        (eq_smul_queerBlockSupertrace_of_isSupertrace R i₀ hT).symm⟩)
    (by rw [Submodule.span_singleton_le_iff_mem]
        exact (isOddSupertrace_queerBlockSupertrace R p q).1)

/-- Over a field `K` of characteristic `≠ 2` with `1 ≤ p + q`, `oddSupertraceSubmodule` of
`q(Mat(p | q))` has `finrank` `1`. -/
theorem finrank_oddSupertraceSubmodule_queerMatrixSuper (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    {p q : ℕ} (hpq : 1 ≤ p + q) :
    let _ := queerSuperLieSuperalgebra (matrixSuperGrading K p q)
    Module.finrank K
      (oddSupertraceSubmodule (queerSuperGrading (matrixSuperGrading K p q))) = 1 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ := queerSuperLieSuperalgebra (matrixSuperGrading K p q)
  obtain ⟨i₀⟩ := nonempty_sum_fin_of_le hpq
  let Q₀ : oddSupertraceSubmodule (queerSuperGrading (matrixSuperGrading K p q)) :=
    ⟨queerBlockSupertrace K p q, isOddSupertrace_queerBlockSupertrace K p q⟩
  have hQ₀ : Q₀ ≠ 0 := fun h ↦ queerBlockSupertrace_ne_zero K hpq (congrArg Subtype.val h)
  exact finrank_eq_one_of_span_singleton Q₀ hQ₀ (eq_top_iff.mpr fun ⟨T, hT⟩ _ ↦
    Submodule.mem_span_singleton.mpr
      ⟨T (queerPi (Matrix.single i₀ i₀ 1)),
        Subtype.ext (eq_smul_queerBlockSupertrace_of_isSupertrace K i₀ hT.1).symm⟩)

/-- Over a field `K` of characteristic `≠ 2` with `1 ≤ p + q`, `supertraceSubmodule` of
`q(Mat(p | q))` has `finrank` `1` (spanned by `queerBlockSupertrace K p q`). -/
theorem finrank_supertraceSubmodule_queerMatrixSuper (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    {p q : ℕ} (hpq : 1 ≤ p + q) :
    let _ := queerSuperLieSuperalgebra (matrixSuperGrading K p q)
    Module.finrank K (supertraceSubmodule (queerSuperGrading (matrixSuperGrading K p q))) = 1 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ := queerSuperLieSuperalgebra (matrixSuperGrading K p q)
  have hev : evenSupertraceSubmodule (queerSuperGrading (matrixSuperGrading K p q)) = ⊥ :=
    evenSupertraceSubmodule_queerSuper_eq_bot_of_invertible_two (matrixSuperGrading K p q)
  have hodd : Module.finrank K
      (oddSupertraceSubmodule (queerSuperGrading (matrixSuperGrading K p q))) = 1 :=
    finrank_oddSupertraceSubmodule_queerMatrixSuper K h2 hpq
  exact (finrank_supertrace_eq_odd_of_even_bot (queerSuperGrading (matrixSuperGrading K p q))
    hev).trans hodd

end MatrixSuperalgebra

end

end Papers.arxiv_2302_11857
