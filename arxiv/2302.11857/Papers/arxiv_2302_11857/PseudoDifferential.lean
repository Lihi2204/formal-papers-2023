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

public import PaperLib.Algebra.OreExtension.SuperPseudoDifferential
public import Papers.arxiv_2302_11857.IntegrableSystems
public import Papers.arxiv_2302_11857.Applications
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Supertraces on Queerified Pseudo-Differential and Super-Pseudo-Differential Operators

Formalization of Section 3.4 and the infinite-dimensional
KdV / super-KdV integrable-system applications in Section 4 of Dimitry Leites and Irina
Shchepochkina, *"Supertraces on
queerified algebras"* (`arXiv:2302.11857v1`), under standard Lean axioms.

## Main declarations

- **$N = 0$ pseudo-differential operators `Ψ = F((D⁻¹))` and `q(Ψ)`**:
  - `Papers.arxiv_2302_11857.queerAdlerQuotientTrace`,
    `Papers.arxiv_2302_11857.queerAdlerQuotientTrace_bracket_eq_zero`,
    `Papers.arxiv_2302_11857.queerAdlerQuotientTrace_surjective`.
  - `Papers.arxiv_2302_11857.isLieTrace_adlerIntegralTrace`,
    `Papers.arxiv_2302_11857.queerPseudoDiff_no_evenSupertrace`,
    `Papers.arxiv_2302_11857.queerPseudoDiff_oddSupertraceEquiv`,
    `Papers.arxiv_2302_11857.queerAdlerIntegralSupertrace`,
    `Papers.arxiv_2302_11857.isOddSupertrace_queerAdlerIntegralSupertrace`,
    `Papers.arxiv_2302_11857.queerAdlerIntegralSupertrace_ne_zero`,
    `Papers.arxiv_2302_11857.eq_smul_queerAdlerIntegralSupertrace_of_field`,
    `Papers.arxiv_2302_11857.finrank_supertraceSubmodule_queerPseudoDiff`.
  - Concrete Laurent-polynomial differential algebra witness `F = K[T;T⁻¹]` with
    `δ = LaurentPolynomial.derivative' K`: `Papers.arxiv_2302_11857.laurentNegOneCoeff`,
    `Papers.arxiv_2302_11857.ker_laurentNegOneCoeff_le_range_derivative`, and `1`-dimensionality
    plus noncommutativity instantiations.
- **$N = 1$ super-pseudo-differential operators `Ψ₁ = F₀[ξ]((D⁻¹))` and `q(Ψ₁)`**:
  - `Papers.arxiv_2302_11857.isEvenSupertrace_maninRadulIntegralSupertrace`,
    `Papers.arxiv_2302_11857.maninRadulIntegralSupertrace_ne_zero`,
    `Papers.arxiv_2302_11857.no_oddSupertrace_superPseudoDiff`,
    `Papers.arxiv_2302_11857.isEvenGradedLieTrace_ordIntegralTrace`.
  - `Papers.arxiv_2302_11857.queerSuperPseudoDiff_no_evenSupertrace`,
    `Papers.arxiv_2302_11857.queerSuperPseudoDiff_oddSupertraceEquiv`,
    `Papers.arxiv_2302_11857.queerOrdIntegralSupertrace`,
    `Papers.arxiv_2302_11857.isOddSupertrace_queerOrdIntegralSupertrace`,
    `Papers.arxiv_2302_11857.queerOrdIntegralSupertrace_ne_zero`,
    `Papers.arxiv_2302_11857.queerOrdQuotientTrace`,
    `Papers.arxiv_2302_11857.eq_smul_queerOrdIntegralSupertrace_of_field`,
    `Papers.arxiv_2302_11857.finrank_supertraceSubmodule_queerSuperPseudoDiff`,
    and Laurent-polynomial instantiations.
- **Infinite-dimensional KdV / super-KdV integrals in involution (§4)**:
  - `Papers.arxiv_2302_11857.lax_adlerTrace_pow_eq_zero`,
    `Papers.arxiv_2302_11857.kksPoissonBracket_adlerTracePow_eq_zero`,
    `Papers.arxiv_2302_11857.kdvApproxSqrt`,
    `Papers.arxiv_2302_11857.kdvApproxSqrt_sq_coeff_eq_schrodingerOp`,
    `Papers.arxiv_2302_11857.schrodingerOp_pow_one_ne_pow_three`.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `main.tex` (`arXiv:2302.11857v1`):
  Section 3.4 (`\label{SSpseu}`, lines 280–290; `\label{ss3.4.2}`, line 292) and Section 4
  (`\label{intinv}`, lines 294–318).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_11857

public section

noncomputable section

open Superalgebra LieSuperalgebra

/-! ### Private algebraic and dimension helpers -/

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

private lemma finrank_supertrace_eq_even_of_odd_bot {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    (hodd : oddSupertraceSubmodule ℒ = ⊥) :
    Module.finrank K (supertraceSubmodule ℒ) = Module.finrank K (evenSupertraceSubmodule ℒ) := by
  let e : supertraceSubmodule ℒ ≃ₗ[K] evenSupertraceSubmodule ℒ :=
    { toFun := fun T ↦ (supertraceParityEquiv ℒ T).1
      invFun := fun T₀ ↦ (supertraceParityEquiv ℒ).symm (T₀, 0)
      left_inv := fun T ↦ by
        have h1 : (supertraceParityEquiv ℒ T).2 = 0 :=
          Subtype.ext ((Submodule.mem_bot K).mp (hodd ▸ (supertraceParityEquiv ℒ T).2.2))
        have hp : ((supertraceParityEquiv ℒ T).1, 0) = supertraceParityEquiv ℒ T :=
          Prod.ext rfl h1.symm
        exact (congrArg (supertraceParityEquiv ℒ).symm hp).trans
          ((supertraceParityEquiv ℒ).left_inv T)
      right_inv := fun T₀ ↦ congrArg Prod.fst ((supertraceParityEquiv ℒ).right_inv (T₀, 0))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  exact LinearEquiv.finrank_eq e

/-! ### 1. `N = 0` pseudo-differential operators `Ψ = F((D⁻¹))` and `q(Ψ)` -/

section PseudoDiffZero

variable {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]

/-- Quotient-valued Adler odd supertrace `⟨X, Y⟩ ↦ adlerQuotientTrace δ Y` on `q(Ψ)`, taking
values in `F ⧸ LinearMap.range δ.toLinearMap`. -/
@[expose] def queerAdlerQuotientTrace (δ : Derivation R F F) :
    QueerAssoc (PseudoDiffOp δ) →ₗ[R] (F ⧸ LinearMap.range δ.toLinearMap) :=
  (PseudoDiffOp.adlerQuotientTrace δ).comp (queerSndLinearMap R (PseudoDiffOp δ))

/-- Definitional unfolding of `queerAdlerQuotientTrace δ`. -/
theorem queerAdlerQuotientTrace_def (δ : Derivation R F F) :
    queerAdlerQuotientTrace δ =
      (PseudoDiffOp.adlerQuotientTrace δ).comp (queerSndLinearMap R (PseudoDiffOp δ)) := rfl

/-- Evaluation formula `queerAdlerQuotientTrace δ z = adlerQuotientTrace δ z.snd`. -/
@[simp, grind =]
theorem queerAdlerQuotientTrace_apply (δ : Derivation R F F) (z : QueerAssoc (PseudoDiffOp δ)) :
    queerAdlerQuotientTrace δ z = PseudoDiffOp.adlerQuotientTrace δ z.snd := rfl

/-- `queerAdlerQuotientTrace δ` vanishes on the even subspace `q(Ψ)₀`. -/
theorem queerAdlerQuotientTrace_of_mem_zero (δ : Derivation R F F)
    {z : QueerAssoc (PseudoDiffOp δ)} (hz : z ∈ queerGrading R (PseudoDiffOp δ) 0) :
    queerAdlerQuotientTrace δ z = 0 := by
  rw [queerAdlerQuotientTrace_apply, mem_queerGrading_zero_iff.mp hz, map_zero]

/-- `queerAdlerQuotientTrace δ` vanishes on all superbrackets of `q(Ψ)`. -/
theorem queerAdlerQuotientTrace_bracket_eq_zero (δ : Derivation R F F)
    (z₁ z₂ : QueerAssoc (PseudoDiffOp δ)) :
    queerAdlerQuotientTrace δ ((queerLieSuperalgebra R (PseudoDiffOp δ)).bracket z₁ z₂) = 0 := by
  rw [queerAdlerQuotientTrace_apply, bracket_queerAssoc]
  dsimp only
  rw [map_add, map_sub, map_sub, PseudoDiffOp.adlerQuotientTrace_mul_comm z₁.fst z₂.snd,
    PseudoDiffOp.adlerQuotientTrace_mul_comm z₁.snd z₂.fst, sub_self, sub_self, add_zero]

/-- `queerAdlerQuotientTrace δ` is surjective onto `F ⧸ LinearMap.range δ.toLinearMap`. -/
theorem queerAdlerQuotientTrace_surjective (δ : Derivation R F F) :
    Function.Surjective (queerAdlerQuotientTrace δ) := fun q ↦ by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ q
  refine ⟨queerPi (PseudoDiffOp.monomial δ (-1) f), ?_⟩
  simp [queerAdlerQuotientTrace_apply]

/-- `PseudoDiffOp.adlerIntegralTrace δ int` is a Lie trace on `(PseudoDiffOp δ)^L` whenever `int`
annihilates `LinearMap.range δ`. -/
theorem isLieTrace_adlerIntegralTrace (δ : Derivation R F F) (int : F →ₗ[R] R)
    (hint : ∀ f : F, int (δ f) = 0) :
    let _ := assocLieRing (PseudoDiffOp δ)
    let _ := assocLieAlgebra R (PseudoDiffOp δ)
    IsLieTrace R (PseudoDiffOp δ) (PseudoDiffOp.adlerIntegralTrace δ int) := by
  let _ := assocLieRing (PseudoDiffOp δ)
  let _ := assocLieAlgebra R (PseudoDiffOp δ)
  refine (isLieTrace_iff R (PseudoDiffOp δ)).mpr fun P Q ↦ ?_
  rw [Ring.lie_def, map_sub, PseudoDiffOp.adlerIntegralTrace_mul_comm int hint P Q, sub_self]

/-- When `2` is invertible in `R`, every even supertrace on `q(Ψ)` vanishes identically. -/
theorem queerPseudoDiff_no_evenSupertrace (δ : Derivation R F F) [Invertible (2 : R)]
    {T : QueerAssoc (PseudoDiffOp δ) →ₗ[R] R}
    (hT : let _ := queerLieSuperalgebra R (PseudoDiffOp δ)
      IsEvenSupertrace (queerGrading R (PseudoDiffOp δ)) T) :
    T = 0 :=
  evenSupertrace_queer_eq_zero_of_invertible_two R (PseudoDiffOp δ) hT

/-- When `2` is invertible in `R`, `evenSupertraceSubmodule (queerGrading R (PseudoDiffOp δ))` is
trivial (`⊥`). -/
theorem evenSupertraceSubmodule_queerPseudoDiff_eq_bot (δ : Derivation R F F) [Invertible (2 : R)] :
    let _ := queerLieSuperalgebra R (PseudoDiffOp δ)
    evenSupertraceSubmodule (queerGrading R (PseudoDiffOp δ)) = ⊥ :=
  evenSupertraceSubmodule_queer_eq_bot_of_invertible_two R (PseudoDiffOp δ)

/-- Canonical `R`-linear equivalence between odd supertraces on `q(Ψ)` and Lie traces on `Ψ^L`. -/
@[expose] def queerPseudoDiff_oddSupertraceEquiv (δ : Derivation R F F) :
    let _ := queerLieSuperalgebra R (PseudoDiffOp δ)
    let _ := assocLieRing (PseudoDiffOp δ)
    let _ := assocLieAlgebra R (PseudoDiffOp δ)
    {T : QueerAssoc (PseudoDiffOp δ) →ₗ[R] R //
        IsOddSupertrace (queerGrading R (PseudoDiffOp δ)) T} ≃ₗ[R]
      {τ : PseudoDiffOp δ →ₗ[R] R // IsLieTrace R (PseudoDiffOp δ) τ} :=
  oddSupertraceQueerEquivLieTrace R (PseudoDiffOp δ)

@[simp]
theorem queerPseudoDiff_oddSupertraceEquiv_apply (δ : Derivation R F F)
    (T : let _ := queerLieSuperalgebra R (PseudoDiffOp δ)
      {T : QueerAssoc (PseudoDiffOp δ) →ₗ[R] R //
        IsOddSupertrace (queerGrading R (PseudoDiffOp δ)) T}) :
    (queerPseudoDiff_oddSupertraceEquiv δ T : PseudoDiffOp δ →ₗ[R] R) =
      (T : QueerAssoc (PseudoDiffOp δ) →ₗ[R] R).comp (queerPiLinearMap R (PseudoDiffOp δ)) := rfl

theorem queerPseudoDiff_oddSupertraceEquiv_symm_apply (δ : Derivation R F F)
    (τ : let _ := assocLieRing (PseudoDiffOp δ); let _ := assocLieAlgebra R (PseudoDiffOp δ)
      {τ : PseudoDiffOp δ →ₗ[R] R // IsLieTrace R (PseudoDiffOp δ) τ}) :
    let _ := assocLieRing (PseudoDiffOp δ); let _ := assocLieAlgebra R (PseudoDiffOp δ)
    ((queerPseudoDiff_oddSupertraceEquiv δ).symm τ : QueerAssoc (PseudoDiffOp δ) →ₗ[R] R) =
      (τ : PseudoDiffOp δ →ₗ[R] R).comp (queerSndLinearMap R (PseudoDiffOp δ)) := rfl

/-- The Adler odd supertrace `⟨X, Y⟩ ↦ adlerIntegralTrace δ int Y` on `q(Ψ)`. -/
@[expose] def queerAdlerIntegralSupertrace (δ : Derivation R F F) (int : F →ₗ[R] R) :
    QueerAssoc (PseudoDiffOp δ) →ₗ[R] R :=
  (PseudoDiffOp.adlerIntegralTrace δ int).comp (queerSndLinearMap R (PseudoDiffOp δ))

/-- Definitional unfolding of `queerAdlerIntegralSupertrace δ int`. -/
theorem queerAdlerIntegralSupertrace_def (δ : Derivation R F F) (int : F →ₗ[R] R) :
    queerAdlerIntegralSupertrace δ int =
      (PseudoDiffOp.adlerIntegralTrace δ int).comp (queerSndLinearMap R (PseudoDiffOp δ)) := rfl

/-- Evaluation formula `queerAdlerIntegralSupertrace δ int z = adlerIntegralTrace δ int z.snd`. -/
@[simp, grind =]
theorem queerAdlerIntegralSupertrace_apply (δ : Derivation R F F) (int : F →ₗ[R] R)
    (z : QueerAssoc (PseudoDiffOp δ)) :
    queerAdlerIntegralSupertrace δ int z = PseudoDiffOp.adlerIntegralTrace δ int z.snd := rfl

/-- `queerAdlerIntegralSupertrace δ int` is an odd supertrace on `q(Ψ)` whenever `int` vanishes on
`LinearMap.range δ`. -/
theorem isOddSupertrace_queerAdlerIntegralSupertrace (δ : Derivation R F F) (int : F →ₗ[R] R)
    (hint : ∀ f : F, int (δ f) = 0) :
    let _ := queerLieSuperalgebra R (PseudoDiffOp δ)
    IsOddSupertrace (queerGrading R (PseudoDiffOp δ)) (queerAdlerIntegralSupertrace δ int) := by
  let _ := assocLieRing (PseudoDiffOp δ)
  let _ := assocLieAlgebra R (PseudoDiffOp δ)
  exact ((queerPseudoDiff_oddSupertraceEquiv δ).symm
    ⟨PseudoDiffOp.adlerIntegralTrace δ int, isLieTrace_adlerIntegralTrace δ int hint⟩).2

/-- Whenever `int ≠ 0`, `queerAdlerIntegralSupertrace δ int` is nonzero (witnessed on
`queerPi (monomial δ (-1) f₀)` with `int f₀ ≠ 0`). -/
theorem queerAdlerIntegralSupertrace_ne_zero (δ : Derivation R F F) (int : F →ₗ[R] R)
    (hint : int ≠ 0) :
    queerAdlerIntegralSupertrace δ int ≠ 0 := by
  intro h
  have hex : ∃ f₀ : F, int f₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hint (LinearMap.ext h0)
  obtain ⟨f₀, hf₀⟩ := hex
  have hev := LinearMap.congr_fun h (queerPi (PseudoDiffOp.monomial δ (-1) f₀))
  simp only [queerAdlerIntegralSupertrace_apply, queerPi_snd, PseudoDiffOp.adlerIntegralTrace_apply,
    PseudoDiffOp.adlerResidue_apply, PseudoDiffOp.monomial_coeff, ↓reduceIte,
    LinearMap.zero_apply] at hev
  exact hf₀ hev

end PseudoDiffZero

section PseudoDiffZeroField

/-- Over a characteristic-`0` field `K`, if `δ x = 1`, `int ≠ 0`, and `ker int ≤ range δ`, then
every supertrace on `q(Ψ)` is a `K`-scalar multiple of `queerAdlerIntegralSupertrace δ int`. -/
theorem eq_smul_queerAdlerIntegralSupertrace_of_field {K F : Type*} [Field K] [CharZero K]
    [CommRing F] [Algebra K F] {δ : Derivation K F F} {x : F} (hx : δ x = 1)
    (int : F →ₗ[K] K) (hint : int ≠ 0)
    (hker : LinearMap.ker int ≤ LinearMap.range δ.toLinearMap)
    {T : QueerAssoc (PseudoDiffOp δ) →ₗ[K] K}
    (hT : let _ := queerLieSuperalgebra K (PseudoDiffOp δ)
      IsSupertrace (queerGrading K (PseudoDiffOp δ)) T) :
    ∃ c : K, T = c • queerAdlerIntegralSupertrace δ int := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
  let _ := queerLieSuperalgebra K (PseudoDiffOp δ)
  let _ := assocLieRing (PseudoDiffOp δ)
  let _ := assocLieAlgebra K (PseudoDiffOp δ)
  rcases (supertrace_eq_even_add_odd (queerGrading K (PseudoDiffOp δ)) hT).exists with
    ⟨⟨T₀, T₁⟩, hT₀, hT₁, hsum⟩
  dsimp only at hT₀ hT₁ hsum
  have hT₀_zero : T₀ = 0 := queerPseudoDiff_no_evenSupertrace δ hT₀
  rw [hT₀_zero, zero_add] at hsum
  rcases hsum with rfl
  let τ := queerPseudoDiff_oddSupertraceEquiv δ ⟨T, hT₁⟩
  have hτ_lie : ∀ P Q : PseudoDiffOp δ, τ.1 (P * Q) = τ.1 (Q * P) := fun P Q ↦ by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact τ.2 P Q
  obtain ⟨c, hc⟩ := PseudoDiffOp.eq_smul_adlerIntegralTrace_of_field hx int hint hker hτ_lie
  refine ⟨c, ?_⟩
  have hback : (⟨T, hT₁⟩ :
      {S : QueerAssoc (PseudoDiffOp δ) →ₗ[K] K //
        IsOddSupertrace (queerGrading K (PseudoDiffOp δ)) S}) =
      (queerPseudoDiff_oddSupertraceEquiv δ).symm τ :=
    ((queerPseudoDiff_oddSupertraceEquiv δ).left_inv ⟨T, hT₁⟩).symm
  have hval := congrArg Subtype.val hback
  rw [queerPseudoDiff_oddSupertraceEquiv_symm_apply, hc] at hval
  exact hval.trans rfl

/-- Over a characteristic-`0` field `K`, if `δ x = 1`, `int ≠ 0`, `ker int ≤ range δ`, and
`∀ f, int (δ f) = 0`, then `supertraceSubmodule (queerGrading K (PseudoDiffOp δ))` is spanned by
`queerAdlerIntegralSupertrace δ int`. -/
theorem supertraceSubmodule_queerPseudoDiff_eq_span {K F : Type*} [Field K] [CharZero K]
    [CommRing F] [Algebra K F] {δ : Derivation K F F} {x : F} (hx : δ x = 1)
    (int : F →ₗ[K] K) (hint : int ≠ 0) (hderiv : ∀ f : F, int (δ f) = 0)
    (hker : LinearMap.ker int ≤ LinearMap.range δ.toLinearMap) :
    let _ := queerLieSuperalgebra K (PseudoDiffOp δ)
    supertraceSubmodule (queerGrading K (PseudoDiffOp δ)) =
      K ∙ queerAdlerIntegralSupertrace δ int := by
  let _ := queerLieSuperalgebra K (PseudoDiffOp δ)
  refine le_antisymm (fun T hT ↦ Submodule.mem_span_singleton.mpr ?_) ?_
  · obtain ⟨c, hc⟩ := eq_smul_queerAdlerIntegralSupertrace_of_field hx int hint hker hT
    exact ⟨c, hc.symm⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact (isOddSupertrace_queerAdlerIntegralSupertrace δ int hderiv).1

/-- Under the uniqueness hypotheses over a characteristic-`0` field `K`, the space of odd
supertraces on `q(Ψ)` has dimension `1`. -/
theorem finrank_oddSupertraceSubmodule_queerPseudoDiff {K F : Type*} [Field K] [CharZero K]
    [CommRing F] [Algebra K F] {δ : Derivation K F F} {x : F} (hx : δ x = 1)
    (int : F →ₗ[K] K) (hint : int ≠ 0) (hderiv : ∀ f : F, int (δ f) = 0)
    (hker : LinearMap.ker int ≤ LinearMap.range δ.toLinearMap) :
    let _ := queerLieSuperalgebra K (PseudoDiffOp δ)
    Module.finrank K (oddSupertraceSubmodule (queerGrading K (PseudoDiffOp δ))) = 1 := by
  let _ := queerLieSuperalgebra K (PseudoDiffOp δ)
  let Q₀ : oddSupertraceSubmodule (queerGrading K (PseudoDiffOp δ)) :=
    ⟨queerAdlerIntegralSupertrace δ int,
      isOddSupertrace_queerAdlerIntegralSupertrace δ int hderiv⟩
  have hQ₀ : Q₀ ≠ 0 := fun h ↦
    queerAdlerIntegralSupertrace_ne_zero δ int hint (congrArg Subtype.val h)
  refine finrank_eq_one_of_span_singleton Q₀ hQ₀ (eq_top_iff.mpr fun ⟨T, hT⟩ _ ↦ ?_)
  obtain ⟨c, hc⟩ := eq_smul_queerAdlerIntegralSupertrace_of_field hx int hint hker hT.1
  exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hc.symm⟩

/-- Under the uniqueness hypotheses over a characteristic-`0` field `K`, the full space of
supertraces on `q(Ψ)` has dimension `1` (spanned by the odd supertrace
`queerAdlerIntegralSupertrace δ int`). -/
theorem finrank_supertraceSubmodule_queerPseudoDiff {K F : Type*} [Field K] [CharZero K]
    [CommRing F] [Algebra K F] {δ : Derivation K F F} {x : F} (hx : δ x = 1)
    (int : F →ₗ[K] K) (hint : int ≠ 0) (hderiv : ∀ f : F, int (δ f) = 0)
    (hker : LinearMap.ker int ≤ LinearMap.range δ.toLinearMap) :
    let _ := queerLieSuperalgebra K (PseudoDiffOp δ)
    Module.finrank K (supertraceSubmodule (queerGrading K (PseudoDiffOp δ))) = 1 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
  let _ := queerLieSuperalgebra K (PseudoDiffOp δ)
  have hev : evenSupertraceSubmodule (queerGrading K (PseudoDiffOp δ)) = ⊥ :=
    evenSupertraceSubmodule_queerPseudoDiff_eq_bot δ
  exact (finrank_supertrace_eq_odd_of_even_bot (queerGrading K (PseudoDiffOp δ)) hev).trans
    (finrank_oddSupertraceSubmodule_queerPseudoDiff hx int hint hderiv hker)

/-- Under the uniqueness hypotheses over a characteristic-`0` field `K`, the space of Lie traces
`PseudoDiffOp.lieTraceSubmodule δ` on `Ψ` has dimension `1`. -/
theorem finrank_lieTraceSubmodule_pseudoDiff {K F : Type*} [Field K] [CharZero K]
    [CommRing F] [Algebra K F] {δ : Derivation K F F} {x : F} (hx : δ x = 1)
    (int : F →ₗ[K] K) (hint : int ≠ 0) (hderiv : ∀ f : F, int (δ f) = 0)
    (hker : LinearMap.ker int ≤ LinearMap.range δ.toLinearMap) :
    Module.finrank K (PseudoDiffOp.lieTraceSubmodule δ) = 1 := by
  let B : PseudoDiffOp.lieTraceSubmodule δ :=
    ⟨PseudoDiffOp.adlerIntegralTrace δ int,
      fun P Q ↦ PseudoDiffOp.adlerIntegralTrace_mul_comm int hderiv P Q⟩
  have hB : B ≠ 0 := fun h ↦ by
    have hex : ∃ f₀ : F, int f₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hint (LinearMap.ext h0)
    obtain ⟨f₀, hf₀⟩ := hex
    have hev := LinearMap.congr_fun (congrArg Subtype.val h) (PseudoDiffOp.monomial δ (-1) f₀)
    simp only [B, PseudoDiffOp.adlerIntegralTrace_apply, PseudoDiffOp.adlerResidue_apply,
      PseudoDiffOp.monomial_coeff, ↓reduceIte] at hev
    exact hf₀ hev
  refine finrank_eq_one_of_span_singleton B hB (eq_top_iff.mpr fun ⟨τ, hτ⟩ _ ↦ ?_)
  obtain ⟨c, hc⟩ := PseudoDiffOp.eq_smul_adlerIntegralTrace_of_field hx int hint hker hτ
  exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hc.symm⟩

end PseudoDiffZeroField

/-! ### 1b. Concrete Laurent-polynomial differential algebra witness `F = K[T;T⁻¹]` -/

section LaurentWitness

open LaurentPolynomial

/-- Residue linear functional `f ↦ f.coeff (-1)` on Laurent polynomials `K[T;T⁻¹]`. -/
@[expose] def laurentNegOneCoeff (K : Type*) [CommRing K] : K[T;T⁻¹] →ₗ[K] K where
  toFun f := f.coeff (-1)
  map_add' f g := by simp
  map_smul' c f := by simp

/-- Definitional unfolding of `laurentNegOneCoeff K`. -/
theorem laurentNegOneCoeff_def (K : Type*) [CommRing K] :
    laurentNegOneCoeff K =
      { toFun := fun f : K[T;T⁻¹] ↦ f.coeff (-1)
        map_add' := fun f g ↦ by simp
        map_smul' := fun c f ↦ by simp } := rfl

/-- Evaluation formula `laurentNegOneCoeff K f = f.coeff (-1)`. -/
@[simp, grind =]
theorem laurentNegOneCoeff_apply (K : Type*) [CommRing K] (f : K[T;T⁻¹]) :
    laurentNegOneCoeff K f = f.coeff (-1) := rfl

/-- `laurentNegOneCoeff K` annihilates every derivative `LaurentPolynomial.derivative' K f`. -/
theorem laurentNegOneCoeff_deriv (K : Type*) [CommRing K] (f : K[T;T⁻¹]) :
    laurentNegOneCoeff K (LaurentPolynomial.derivative' K f) = 0 := by
  rw [laurentNegOneCoeff_apply, LaurentPolynomial.derivative'_apply]
  exact LaurentPolynomial.coeff_neg_one_derivative f

/-- Over any nontrivial commutative ring `K`, `laurentNegOneCoeff K ≠ 0`. -/
theorem laurentNegOneCoeff_ne_zero (K : Type*) [CommRing K] [Nontrivial K] :
    laurentNegOneCoeff K ≠ 0 := by
  intro h
  have hev := LinearMap.congr_fun h (LaurentPolynomial.T (-1))
  simp [laurentNegOneCoeff_apply, LaurentPolynomial.T_apply] at hev

/-- `LaurentPolynomial.derivative' K (LaurentPolynomial.T 1) = 1`. -/
theorem laurentDerivative_T_one (K : Type*) [CommRing K] :
    LaurentPolynomial.derivative' K (LaurentPolynomial.T 1) = 1 := by
  rw [LaurentPolynomial.derivative'_apply, LaurentPolynomial.derivative_T]
  simp [LaurentPolynomial.T_zero]

private lemma laurent_sub_res_mem_range_derivative {K : Type*} [Field K] [CharZero K]
    (f : K[T;T⁻¹]) :
    f - LaurentPolynomial.C (f.coeff (-1)) * LaurentPolynomial.T (-1) ∈
      LinearMap.range (LaurentPolynomial.derivative' K).toLinearMap := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    have hcoeff : (p + q).coeff (-1) = p.coeff (-1) + q.coeff (-1) := by
      simp [AddMonoidAlgebra.coeff_add]
    have hsub : p + q - LaurentPolynomial.C ((p + q).coeff (-1)) * LaurentPolynomial.T (-1) =
        (p - LaurentPolynomial.C (p.coeff (-1)) * LaurentPolynomial.T (-1)) +
        (q - LaurentPolynomial.C (q.coeff (-1)) * LaurentPolynomial.T (-1)) := by
      rw [hcoeff, map_add, add_mul]
      ring
    rw [hsub]
    exact Submodule.add_mem _ hp hq
  | C_mul_T n a =>
    by_cases hn1 : n = -1
    · subst hn1
      have hc : (LaurentPolynomial.C a * LaurentPolynomial.T (-1)).coeff (-1) = a := by
        simp [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
      rw [hc, sub_self]
      exact Submodule.zero_mem _
    · have hc : (LaurentPolynomial.C a * LaurentPolynomial.T n).coeff (-1) = 0 := by
        rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hn1
      have hn0 : ((n + 1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      refine ⟨LaurentPolynomial.C (a * ((n + 1 : ℤ) : K)⁻¹) * LaurentPolynomial.T (n + 1), ?_⟩
      change LaurentPolynomial.derivative' K _ = _
      rw [LaurentPolynomial.derivative'_apply, LaurentPolynomial.derivative_C_mul_T,
        add_sub_cancel_right, hc, map_zero, zero_mul, sub_zero, mul_assoc,
        inv_mul_cancel₀ hn0, mul_one]

/-- Over a characteristic-`0` field `K`, every Laurent polynomial with residue `0` is an exact
derivative: `LinearMap.ker (laurentNegOneCoeff K) ≤ LinearMap.range (derivative' K).toLinearMap`. -/
theorem ker_laurentNegOneCoeff_le_range_derivative (K : Type*) [Field K] [CharZero K] :
    LinearMap.ker (laurentNegOneCoeff K) ≤
      LinearMap.range (LaurentPolynomial.derivative' K).toLinearMap := by
  intro f hf
  rw [LinearMap.mem_ker, laurentNegOneCoeff_apply] at hf
  have hmem := laurent_sub_res_mem_range_derivative f
  rwa [hf, map_zero, zero_mul, sub_zero] at hmem

/-- Noncommutativity of `PseudoDiffOp (LaurentPolynomial.derivative' K)` over any nontrivial
commutative ring `K`. -/
theorem pseudoDiff_laurent_noncommutative (K : Type*) [CommRing K] [Nontrivial K] :
    PseudoDiffOp.D (LaurentPolynomial.derivative' K) *
        PseudoDiffOp.C (LaurentPolynomial.derivative' K) (LaurentPolynomial.T 1) ≠
      PseudoDiffOp.C (LaurentPolynomial.derivative' K) (LaurentPolynomial.T 1) *
        PseudoDiffOp.D (LaurentPolynomial.derivative' K) :=
  PseudoDiffOp.D_mul_C_ne_C_mul_D (by rw [laurentDerivative_T_one]; exact one_ne_zero)

/-- Over a characteristic-`0` field `K`, the Lie trace space of
`PseudoDiffOp (LaurentPolynomial.derivative' K)` is `1`-dimensional (spanned by
`adlerIntegralTrace _ (laurentNegOneCoeff K)`). -/
theorem finrank_lieTraceSubmodule_pseudoDiff_laurent (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (PseudoDiffOp.lieTraceSubmodule (LaurentPolynomial.derivative' K)) = 1 :=
  finrank_lieTraceSubmodule_pseudoDiff (laurentDerivative_T_one K) (laurentNegOneCoeff K)
    (laurentNegOneCoeff_ne_zero K) (laurentNegOneCoeff_deriv K)
    (ker_laurentNegOneCoeff_le_range_derivative K)

/-- Over a field `K` with `(2 : K) ≠ 0`, every even supertrace on
`q(K[T;T⁻¹]((D⁻¹)))` vanishes. -/
theorem queerPseudoDiff_laurent_no_evenSupertrace (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    {T : QueerAssoc (PseudoDiffOp (LaurentPolynomial.derivative' K)) →ₗ[K] K}
    (hT : let _ := queerLieSuperalgebra K (PseudoDiffOp (LaurentPolynomial.derivative' K))
      IsEvenSupertrace (queerGrading K (PseudoDiffOp (LaurentPolynomial.derivative' K))) T) :
    T = 0 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  exact queerPseudoDiff_no_evenSupertrace (LaurentPolynomial.derivative' K) hT

/-- Over any nontrivial commutative ring `K`,
`queerAdlerIntegralSupertrace _ (laurentNegOneCoeff K)` is a nonzero odd supertrace on
`q(K[T;T⁻¹]((D⁻¹)))`. -/
theorem queerAdlerIntegralSupertrace_laurent_isOdd_ne_zero (K : Type*) [CommRing K] [Nontrivial K] :
    let δ := LaurentPolynomial.derivative' K
    let _ := queerLieSuperalgebra K (PseudoDiffOp δ)
    IsOddSupertrace (queerGrading K (PseudoDiffOp δ))
      (queerAdlerIntegralSupertrace δ (laurentNegOneCoeff K)) ∧
      queerAdlerIntegralSupertrace δ (laurentNegOneCoeff K) ≠ 0 :=
  ⟨isOddSupertrace_queerAdlerIntegralSupertrace _ (laurentNegOneCoeff K)
      (laurentNegOneCoeff_deriv K),
    queerAdlerIntegralSupertrace_ne_zero _ (laurentNegOneCoeff K) (laurentNegOneCoeff_ne_zero K)⟩

/-- Over a characteristic-`0` field `K`, the space of supertraces on `q(K[T;T⁻¹]((D⁻¹)))` is
`1`-dimensional, spanned by `queerAdlerIntegralSupertrace _ (laurentNegOneCoeff K)`. -/
theorem finrank_supertraceSubmodule_queerPseudoDiff_laurent (K : Type*) [Field K] [CharZero K] :
    let δ := LaurentPolynomial.derivative' K
    let _ := queerLieSuperalgebra K (PseudoDiffOp δ)
    Module.finrank K (supertraceSubmodule (queerGrading K (PseudoDiffOp δ))) = 1 :=
  finrank_supertraceSubmodule_queerPseudoDiff (laurentDerivative_T_one K) (laurentNegOneCoeff K)
    (laurentNegOneCoeff_ne_zero K) (laurentNegOneCoeff_deriv K)
    (ker_laurentNegOneCoeff_le_range_derivative K)

end LaurentWitness

/-!
### 2. `N = 1` super-pseudo-differential operators `Ψ₁` and `q(Ψ₁)`
-/

section SuperPseudoDiff

variable {R F₀ : Type*} [CommRing R] [CommRing F₀] [Algebra R F₀]

private lemma ordResidue_C_odd_mul_DInv (δ₀ : Derivation R F₀ F₀) (f₀ : F₀) :
    SuperPseudoDiffOp.ordResidue δ₀
      (SuperPseudoDiffOp.C δ₀ ⟨0, f₀⟩ * SuperPseudoDiffOp.DInv δ₀) = f₀ := by
  have hres := SuperPseudoDiffOp.maninRadulSuperResidue_C_mul_DInv (δ₀ := δ₀)
    (⟨0, f₀⟩ : SuperDiffCoeff F₀)
  rw [SuperPseudoDiffOp.maninRadulSuperResidue_eq_adlerResidue, map_sub] at hres
  have h00_C : (SuperPseudoDiffOp.C δ₀ (⟨0, f₀⟩ : SuperDiffCoeff F₀)).toMatrix
      SuperPseudoDiffOp.idx0 SuperPseudoDiffOp.idx0 = 0 := by
    change PseudoDiffOp.C δ₀ (0 : F₀) = 0
    exact map_zero _
  have h01_C : (SuperPseudoDiffOp.C δ₀ (⟨0, f₀⟩ : SuperDiffCoeff F₀)).toMatrix
      SuperPseudoDiffOp.idx0 SuperPseudoDiffOp.idx1 = 0 := rfl
  have h00_mul : (SuperPseudoDiffOp.C δ₀ (⟨0, f₀⟩ : SuperDiffCoeff F₀) *
      SuperPseudoDiffOp.DInv δ₀).toMatrix SuperPseudoDiffOp.idx0 SuperPseudoDiffOp.idx0 = 0 := by
    rw [SuperPseudoDiffOp.toMatrix_mul, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_one, Fin.sum_univ_one]
    change (SuperPseudoDiffOp.C δ₀ (⟨0, f₀⟩ : SuperDiffCoeff F₀)).toMatrix
          SuperPseudoDiffOp.idx0 SuperPseudoDiffOp.idx0 *
        (SuperPseudoDiffOp.DInv δ₀).toMatrix SuperPseudoDiffOp.idx0 SuperPseudoDiffOp.idx0 +
      (SuperPseudoDiffOp.C δ₀ (⟨0, f₀⟩ : SuperDiffCoeff F₀)).toMatrix
          SuperPseudoDiffOp.idx0 SuperPseudoDiffOp.idx1 *
        (SuperPseudoDiffOp.DInv δ₀).toMatrix SuperPseudoDiffOp.idx1 SuperPseudoDiffOp.idx0 = 0
    rw [h00_C, h01_C, zero_mul, zero_mul, add_zero]
  have htr : (SuperPseudoDiffOp.C δ₀ (⟨0, f₀⟩ : SuperDiffCoeff F₀) *
      SuperPseudoDiffOp.DInv δ₀).toMatrix.trace =
      (SuperPseudoDiffOp.C δ₀ (⟨0, f₀⟩ : SuperDiffCoeff F₀) *
        SuperPseudoDiffOp.DInv δ₀).toMatrix SuperPseudoDiffOp.idx1 SuperPseudoDiffOp.idx1 := by
    rw [Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    change (SuperPseudoDiffOp.C δ₀ (⟨0, f₀⟩ : SuperDiffCoeff F₀) *
          SuperPseudoDiffOp.DInv δ₀).toMatrix SuperPseudoDiffOp.idx0 SuperPseudoDiffOp.idx0 +
        (SuperPseudoDiffOp.C δ₀ (⟨0, f₀⟩ : SuperDiffCoeff F₀) *
          SuperPseudoDiffOp.DInv δ₀).toMatrix SuperPseudoDiffOp.idx1 SuperPseudoDiffOp.idx1 = _
    rw [h00_mul, zero_add]
  rw [h00_mul, map_zero, sub_zero] at hres
  rw [SuperPseudoDiffOp.ordResidue_eq_adlerResidue_trace, htr]
  exact hres

/-- `SuperPseudoDiffOp.maninRadulIntegralSupertrace δ₀ int` is an even supertrace on `Ψ₁`
whenever `int` annihilates `LinearMap.range δ₀`. -/
theorem isEvenSupertrace_maninRadulIntegralSupertrace (δ₀ : Derivation R F₀ F₀)
    (int : F₀ →ₗ[R] R) (hint : ∀ f : F₀, int (δ₀ f) = 0) :
    let _ := LieSuperalgebra.ofGradedAlgebra (SuperPseudoDiffOp.grading R F₀ δ₀)
    IsEvenSupertrace (SuperPseudoDiffOp.grading R F₀ δ₀)
      (SuperPseudoDiffOp.maninRadulIntegralSupertrace δ₀ int) := by
  let 𝒜 := SuperPseudoDiffOp.grading R F₀ δ₀
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  refine ⟨fun P Q ↦ ?_, fun P hP ↦ ?_⟩
  · have hhom : ∀ {i j : ZMod 2} {X Y : SuperPseudoDiffOp δ₀},
        X ∈ 𝒜 i → Y ∈ 𝒜 j →
        SuperPseudoDiffOp.maninRadulIntegralSupertrace δ₀ int
          ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket X Y) = 0 := fun {i j X Y} hX hY ↦ by
      rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hX hY]
      exact SuperPseudoDiffOp.maninRadulIntegralSupertrace_supercomm_eq_zero int hint hX hY
    rw [← proj_zero_add_proj_one 𝒜 P, ← proj_zero_add_proj_one 𝒜 Q]
    simp only [map_add, LinearMap.add_apply]
    rw [hhom (proj_mem 𝒜 0 P) (proj_mem 𝒜 0 Q), hhom (proj_mem 𝒜 0 P) (proj_mem 𝒜 1 Q),
      hhom (proj_mem 𝒜 1 P) (proj_mem 𝒜 0 Q), hhom (proj_mem 𝒜 1 P) (proj_mem 𝒜 1 Q)]
    simp
  · rw [SuperPseudoDiffOp.maninRadulIntegralSupertrace_apply,
      SuperPseudoDiffOp.maninRadulSuperResidue_of_mem_one hP, map_zero]

/-- Whenever `int ≠ 0`, `SuperPseudoDiffOp.maninRadulIntegralSupertrace δ₀ int` is nonzero
(witnessed on `C δ₀ ⟨0, f₀⟩ * DInv δ₀` with `int f₀ ≠ 0`). -/
theorem maninRadulIntegralSupertrace_ne_zero (δ₀ : Derivation R F₀ F₀) (int : F₀ →ₗ[R] R)
    (hint : int ≠ 0) :
    SuperPseudoDiffOp.maninRadulIntegralSupertrace δ₀ int ≠ 0 := by
  intro h
  have hex : ∃ f₀ : F₀, int f₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hint (LinearMap.ext h0)
  obtain ⟨f₀, hf₀⟩ := hex
  have hev := LinearMap.congr_fun h (SuperPseudoDiffOp.C δ₀ ⟨0, f₀⟩ * SuperPseudoDiffOp.DInv δ₀)
  rw [SuperPseudoDiffOp.maninRadulIntegralSupertrace_apply,
    SuperPseudoDiffOp.maninRadulSuperResidue_C_mul_DInv, LinearMap.zero_apply] at hev
  exact hf₀ hev

/-- Every odd supertrace on `Ψ₁ = SuperPseudoDiffOp δ₀` vanishes identically. -/
theorem no_oddSupertrace_superPseudoDiff (δ₀ : Derivation R F₀ F₀)
    {T : SuperPseudoDiffOp δ₀ →ₗ[R] R}
    (hT : let _ := LieSuperalgebra.ofGradedAlgebra (SuperPseudoDiffOp.grading R F₀ δ₀)
      IsOddSupertrace (SuperPseudoDiffOp.grading R F₀ δ₀) T) :
    T = 0 := by
  let 𝒜 := SuperPseudoDiffOp.grading R F₀ δ₀
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  refine SuperPseudoDiffOp.oddSupertrace_eq_zero (fun i j P Q hP hQ ↦ ?_) hT.2
  rw [← LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hP hQ]
  exact hT.1 P Q

/-- `oddSupertraceSubmodule (SuperPseudoDiffOp.grading R F₀ δ₀)` is trivial (`⊥`). -/
theorem oddSupertraceSubmodule_superPseudoDiff_eq_bot (δ₀ : Derivation R F₀ F₀) :
    let _ := LieSuperalgebra.ofGradedAlgebra (SuperPseudoDiffOp.grading R F₀ δ₀)
    oddSupertraceSubmodule (SuperPseudoDiffOp.grading R F₀ δ₀) = ⊥ :=
  eq_bot_iff.mpr fun _ hT ↦
    (Submodule.mem_bot R).mpr (no_oddSupertrace_superPseudoDiff δ₀ hT)

private lemma no_oddSupertrace_superPseudoDiff_case2 (δ₀ : Derivation R F₀ F₀)
    {T : SuperPseudoDiffOp δ₀ →ₗ[R] R}
    (hT : let _ := case2LieSuperalgebra (SuperPseudoDiffOp.grading R F₀ δ₀)
      IsOddSupertrace (SuperPseudoDiffOp.grading R F₀ δ₀) T) :
    T = 0 := by
  let 𝒜 := SuperPseudoDiffOp.grading R F₀ δ₀
  let _ := case2LieSuperalgebra 𝒜
  refine SuperPseudoDiffOp.oddSupertrace_eq_zero (fun i j P Q hP hQ ↦ ?_) hT.2
  have hbr : Superalgebra.supercommutator i j P Q = (case2LieSuperalgebra 𝒜).bracket P Q := by
    rw [case2LieSuperalgebra_bracket_apply_of_mem 𝒜 hP hQ, nuSupercomm_def, supercommutator_def]
  rw [hbr]
  exact hT.1 P Q

/-- `SuperPseudoDiffOp.ordIntegralTrace δ₀ int` is an even graded Lie trace on `Ψ₁^L` whenever
`int` annihilates `LinearMap.range δ₀`. -/
theorem isEvenGradedLieTrace_ordIntegralTrace (δ₀ : Derivation R F₀ F₀) (int : F₀ →ₗ[R] R)
    (hint : ∀ f : F₀, int (δ₀ f) = 0) :
    let _ := assocLieRing (SuperPseudoDiffOp δ₀)
    let _ := assocLieAlgebra R (SuperPseudoDiffOp δ₀)
    IsEvenGradedLieTrace (SuperPseudoDiffOp.grading R F₀ δ₀)
      (SuperPseudoDiffOp.ordIntegralTrace δ₀ int) := by
  let _ := assocLieRing (SuperPseudoDiffOp δ₀)
  let _ := assocLieAlgebra R (SuperPseudoDiffOp δ₀)
  refine (isEvenGradedLieTrace_iff (SuperPseudoDiffOp.grading R F₀ δ₀)).mpr
    ⟨(isLieTrace_iff R (SuperPseudoDiffOp δ₀)).mpr fun P Q ↦ ?_,
      fun P hP ↦ SuperPseudoDiffOp.ordIntegralTrace_of_mem_one int hP⟩
  rw [Ring.lie_def, map_sub, SuperPseudoDiffOp.ordIntegralTrace_mul_comm int hint P Q, sub_self]

/-- When `2` is invertible in `R`, every even supertrace on `q(Ψ₁)` vanishes identically. -/
theorem queerSuperPseudoDiff_no_evenSupertrace (δ₀ : Derivation R F₀ F₀) [Invertible (2 : R)]
    {T : QueerAssoc (SuperPseudoDiffOp δ₀) →ₗ[R] R}
    (hT : let _ := queerSuperLieSuperalgebra (SuperPseudoDiffOp.grading R F₀ δ₀)
      IsEvenSupertrace (queerSuperGrading (SuperPseudoDiffOp.grading R F₀ δ₀)) T) :
    T = 0 :=
  no_evenSupertrace_queerSuper_of_invertible_two (SuperPseudoDiffOp.grading R F₀ δ₀) hT

/-- When `2` is invertible in `R`,
`evenSupertraceSubmodule (queerSuperGrading (SuperPseudoDiffOp.grading R F₀ δ₀)) = ⊥`. -/
theorem evenSupertraceSubmodule_queerSuperPseudoDiff_eq_bot (δ₀ : Derivation R F₀ F₀)
    [Invertible (2 : R)] :
    let _ := queerSuperLieSuperalgebra (SuperPseudoDiffOp.grading R F₀ δ₀)
    evenSupertraceSubmodule (queerSuperGrading (SuperPseudoDiffOp.grading R F₀ δ₀)) = ⊥ :=
  evenSupertraceSubmodule_queerSuper_eq_bot_of_invertible_two (SuperPseudoDiffOp.grading R F₀ δ₀)

/-- By Case 3 (`oddSupertraceQueerSuperEquiv`) together with `no_oddSupertrace_superPseudoDiff`,
odd supertraces on `q(Ψ₁)` are canonically `R`-linearly equivalent to even graded Lie traces on
`Ψ₁^L`. -/
@[expose] def queerSuperPseudoDiff_oddSupertraceEquiv (δ₀ : Derivation R F₀ F₀) :
    let _ := queerSuperLieSuperalgebra (SuperPseudoDiffOp.grading R F₀ δ₀)
    let _ := assocLieRing (SuperPseudoDiffOp δ₀)
    let _ := assocLieAlgebra R (SuperPseudoDiffOp δ₀)
    {T : QueerAssoc (SuperPseudoDiffOp δ₀) →ₗ[R] R //
        IsOddSupertrace (queerSuperGrading (SuperPseudoDiffOp.grading R F₀ δ₀)) T} ≃ₗ[R]
      {τ₁ : SuperPseudoDiffOp δ₀ →ₗ[R] R //
        IsEvenGradedLieTrace (SuperPseudoDiffOp.grading R F₀ δ₀) τ₁} :=
  let 𝒜 := SuperPseudoDiffOp.grading R F₀ δ₀
  let _ := queerSuperLieSuperalgebra 𝒜
  let _ := case2LieSuperalgebra 𝒜
  let _ := assocLieRing (SuperPseudoDiffOp δ₀)
  let _ := assocLieAlgebra R (SuperPseudoDiffOp δ₀)
  { toFun := fun T ↦ (oddSupertraceQueerSuperEquiv 𝒜 T).2
    invFun := fun τ₁ ↦ (oddSupertraceQueerSuperEquiv 𝒜).symm (0, τ₁)
    left_inv := fun T ↦ by
      have h0 : (oddSupertraceQueerSuperEquiv 𝒜 T).1 = 0 :=
        Subtype.ext (no_oddSupertrace_superPseudoDiff_case2 δ₀
          (oddSupertraceQueerSuperEquiv 𝒜 T).1.2)
      have hp : (0, (oddSupertraceQueerSuperEquiv 𝒜 T).2) = oddSupertraceQueerSuperEquiv 𝒜 T :=
        Prod.ext h0.symm rfl
      exact (congrArg (oddSupertraceQueerSuperEquiv 𝒜).symm hp).trans
        ((oddSupertraceQueerSuperEquiv 𝒜).left_inv T)
    right_inv := fun τ₁ ↦ congrArg Prod.snd ((oddSupertraceQueerSuperEquiv 𝒜).right_inv (0, τ₁))
    map_add' := fun _ _ ↦ by simp
    map_smul' := fun _ _ ↦ by simp }

@[simp]
theorem queerSuperPseudoDiff_oddSupertraceEquiv_apply (δ₀ : Derivation R F₀ F₀)
    (T : let _ := queerSuperLieSuperalgebra (SuperPseudoDiffOp.grading R F₀ δ₀)
      {T : QueerAssoc (SuperPseudoDiffOp δ₀) →ₗ[R] R //
        IsOddSupertrace (queerSuperGrading (SuperPseudoDiffOp.grading R F₀ δ₀)) T}) :
    (queerSuperPseudoDiff_oddSupertraceEquiv δ₀ T : SuperPseudoDiffOp δ₀ →ₗ[R] R) =
      (T : QueerAssoc (SuperPseudoDiffOp δ₀) →ₗ[R] R).comp
        (queerPiLinearMap R (SuperPseudoDiffOp δ₀)) := rfl

@[simp]
theorem queerSuperPseudoDiff_oddSupertraceEquiv_symm_apply (δ₀ : Derivation R F₀ F₀)
    (τ₁ : let _ := assocLieRing (SuperPseudoDiffOp δ₀)
      let _ := assocLieAlgebra R (SuperPseudoDiffOp δ₀)
      {τ₁ : SuperPseudoDiffOp δ₀ →ₗ[R] R //
        IsEvenGradedLieTrace (SuperPseudoDiffOp.grading R F₀ δ₀) τ₁}) :
    let _ := assocLieRing (SuperPseudoDiffOp δ₀)
    let _ := assocLieAlgebra R (SuperPseudoDiffOp δ₀)
    ((queerSuperPseudoDiff_oddSupertraceEquiv δ₀).symm τ₁ :
        QueerAssoc (SuperPseudoDiffOp δ₀) →ₗ[R] R) =
      (τ₁ : SuperPseudoDiffOp δ₀ →ₗ[R] R).comp
        (queerSndLinearMap R (SuperPseudoDiffOp δ₀)) := by
  let _ := assocLieRing (SuperPseudoDiffOp δ₀)
  let _ := assocLieAlgebra R (SuperPseudoDiffOp δ₀)
  let _ := case2LieSuperalgebra (SuperPseudoDiffOp.grading R F₀ δ₀)
  change ((oddSupertraceQueerSuperEquiv (SuperPseudoDiffOp.grading R F₀ δ₀)).symm (0, τ₁) :
      QueerAssoc (SuperPseudoDiffOp δ₀) →ₗ[R] R) =
    (τ₁ : SuperPseudoDiffOp δ₀ →ₗ[R] R).comp (queerSndLinearMap R (SuperPseudoDiffOp δ₀))
  rw [oddSupertraceQueerSuperEquiv_symm_apply]
  ext z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, queerFstLinearMap_apply]
  change ((0 : SuperPseudoDiffOp δ₀ →ₗ[R] R) z.fst) +
    (τ₁ : SuperPseudoDiffOp δ₀ →ₗ[R] R) (queerSndLinearMap R _ z) = _
  rw [LinearMap.zero_apply, zero_add]

/-- The odd supertrace `⟨X, Y⟩ ↦ ordIntegralTrace δ₀ int Y` on `q(Ψ₁)`. -/
@[expose] def queerOrdIntegralSupertrace (δ₀ : Derivation R F₀ F₀) (int : F₀ →ₗ[R] R) :
    QueerAssoc (SuperPseudoDiffOp δ₀) →ₗ[R] R :=
  (SuperPseudoDiffOp.ordIntegralTrace δ₀ int).comp
    (queerSndLinearMap R (SuperPseudoDiffOp δ₀))

/-- Definitional unfolding of `queerOrdIntegralSupertrace δ₀ int`. -/
theorem queerOrdIntegralSupertrace_def (δ₀ : Derivation R F₀ F₀) (int : F₀ →ₗ[R] R) :
    queerOrdIntegralSupertrace δ₀ int =
      (SuperPseudoDiffOp.ordIntegralTrace δ₀ int).comp
        (queerSndLinearMap R (SuperPseudoDiffOp δ₀)) := rfl

/-- Evaluation formula `queerOrdIntegralSupertrace δ₀ int z = ordIntegralTrace δ₀ int z.snd`. -/
@[simp, grind =]
theorem queerOrdIntegralSupertrace_apply (δ₀ : Derivation R F₀ F₀) (int : F₀ →ₗ[R] R)
    (z : QueerAssoc (SuperPseudoDiffOp δ₀)) :
    queerOrdIntegralSupertrace δ₀ int z = SuperPseudoDiffOp.ordIntegralTrace δ₀ int z.snd := rfl

/-- `queerOrdIntegralSupertrace δ₀ int` is an odd supertrace on `q(Ψ₁)` whenever `int` vanishes on
`LinearMap.range δ₀`. -/
theorem isOddSupertrace_queerOrdIntegralSupertrace (δ₀ : Derivation R F₀ F₀) (int : F₀ →ₗ[R] R)
    (hint : ∀ f : F₀, int (δ₀ f) = 0) :
    let _ := queerSuperLieSuperalgebra (SuperPseudoDiffOp.grading R F₀ δ₀)
    IsOddSupertrace (queerSuperGrading (SuperPseudoDiffOp.grading R F₀ δ₀))
      (queerOrdIntegralSupertrace δ₀ int) :=
  isOddSupertrace_queerSnd_of_trace (SuperPseudoDiffOp.grading R F₀ δ₀)
    (SuperPseudoDiffOp.ordIntegralTrace δ₀ int)
    (SuperPseudoDiffOp.ordIntegralTrace_mul_comm int hint)
    (fun _ hP ↦ SuperPseudoDiffOp.ordIntegralTrace_of_mem_one int hP)

/-- Whenever `int ≠ 0`, `queerOrdIntegralSupertrace δ₀ int` is nonzero (witnessed on
`queerPi (C δ₀ ⟨0, f₀⟩ * DInv δ₀)` with `int f₀ ≠ 0`). -/
theorem queerOrdIntegralSupertrace_ne_zero (δ₀ : Derivation R F₀ F₀) (int : F₀ →ₗ[R] R)
    (hint : int ≠ 0) :
    queerOrdIntegralSupertrace δ₀ int ≠ 0 := by
  intro h
  have hex : ∃ f₀ : F₀, int f₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hint (LinearMap.ext h0)
  obtain ⟨f₀, hf₀⟩ := hex
  have hev := LinearMap.congr_fun h
    (queerPi (SuperPseudoDiffOp.C δ₀ ⟨0, f₀⟩ * SuperPseudoDiffOp.DInv δ₀))
  rw [queerOrdIntegralSupertrace_apply, queerPi_snd, SuperPseudoDiffOp.ordIntegralTrace_apply,
    ordResidue_C_odd_mul_DInv, LinearMap.zero_apply] at hev
  exact hf₀ hev

/-- Quotient-valued odd supertrace `⟨X, Y⟩ ↦ ordQuotientTrace δ₀ Y` on `q(Ψ₁)`, taking values in
`F₀ ⧸ LinearMap.range δ₀.toLinearMap`. -/
@[expose] def queerOrdQuotientTrace (δ₀ : Derivation R F₀ F₀) :
    QueerAssoc (SuperPseudoDiffOp δ₀) →ₗ[R] (F₀ ⧸ LinearMap.range δ₀.toLinearMap) :=
  (SuperPseudoDiffOp.ordQuotientTrace δ₀).comp (queerSndLinearMap R (SuperPseudoDiffOp δ₀))

/-- Definitional unfolding of `queerOrdQuotientTrace δ₀`. -/
theorem queerOrdQuotientTrace_def (δ₀ : Derivation R F₀ F₀) :
    queerOrdQuotientTrace δ₀ =
      (SuperPseudoDiffOp.ordQuotientTrace δ₀).comp
        (queerSndLinearMap R (SuperPseudoDiffOp δ₀)) := rfl

/-- Evaluation formula `queerOrdQuotientTrace δ₀ z = ordQuotientTrace δ₀ z.snd`. -/
@[simp, grind =]
theorem queerOrdQuotientTrace_apply (δ₀ : Derivation R F₀ F₀)
    (z : QueerAssoc (SuperPseudoDiffOp δ₀)) :
    queerOrdQuotientTrace δ₀ z = SuperPseudoDiffOp.ordQuotientTrace δ₀ z.snd := rfl

/-- `queerOrdQuotientTrace δ₀` vanishes on the even subspace `q(Ψ₁)₀`. -/
theorem queerOrdQuotientTrace_of_mem_zero (δ₀ : Derivation R F₀ F₀)
    {z : QueerAssoc (SuperPseudoDiffOp δ₀)}
    (hz : z ∈ queerSuperGrading (SuperPseudoDiffOp.grading R F₀ δ₀) 0) :
    queerOrdQuotientTrace δ₀ z = 0 := by
  rw [queerOrdQuotientTrace_apply,
    SuperPseudoDiffOp.ordQuotientTrace_of_mem_one
      ((mem_queerSuperGrading_zero_iff (SuperPseudoDiffOp.grading R F₀ δ₀)).mp hz).2]

/-- `queerOrdQuotientTrace δ₀` vanishes on all superbrackets of `q(Ψ₁)`. -/
theorem queerOrdQuotientTrace_bracket_eq_zero (δ₀ : Derivation R F₀ F₀)
    (z₁ z₂ : QueerAssoc (SuperPseudoDiffOp δ₀)) :
    queerOrdQuotientTrace δ₀
      ((queerSuperLieSuperalgebra (SuperPseudoDiffOp.grading R F₀ δ₀)).bracket z₁ z₂) = 0 := by
  let 𝒜 := SuperPseudoDiffOp.grading R F₀ δ₀
  let L := queerSuperLieSuperalgebra 𝒜
  have h1 : ∀ P Q : SuperPseudoDiffOp δ₀,
      SuperPseudoDiffOp.ordQuotientTrace δ₀ (P * Q - Q * P) = 0 := fun P Q ↦ by
    rw [map_sub, SuperPseudoDiffOp.ordQuotientTrace_mul_comm P Q, sub_self]
  have h01 : ∀ x a : SuperPseudoDiffOp δ₀, x ∈ 𝒜 0 → a ∈ 𝒜 1 →
      SuperPseudoDiffOp.ordQuotientTrace δ₀ (x * a - a * x) = 0 := fun x a hx ha ↦ by
    have hxa : x * a ∈ 𝒜 1 := by
      have h := SetLike.mul_mem_graded hx ha
      rwa [zero_add] at h
    have hax : a * x ∈ 𝒜 1 := by
      have h := SetLike.mul_mem_graded ha hx
      rwa [add_zero] at h
    exact SuperPseudoDiffOp.ordQuotientTrace_of_mem_one (sub_mem hxa hax)
  have h00_snd : ∀ x : SuperPseudoDiffOp δ₀, x ∈ 𝒜 0 → ∀ y : SuperPseudoDiffOp δ₀, y ∈ 𝒜 0 →
      queerOrdQuotientTrace δ₀ (L.bracket (queerPi x) (queerPi y)) = 0 := fun x hx y hy ↦ by
    rw [case3_bracket_piEven_piEven 𝒜 hx hy]; simp
  have h00_inlsnd : ∀ x : SuperPseudoDiffOp δ₀, x ∈ 𝒜 0 → ∀ y : SuperPseudoDiffOp δ₀, y ∈ 𝒜 0 →
      queerOrdQuotientTrace δ₀ (L.bracket (queerInl x) (queerPi y)) = 0 := fun x hx y hy ↦ by
    rw [case3_bracket_even_piEven 𝒜 hx hy, queerOrdQuotientTrace_apply, queerPi_snd]; exact h1 x y
  have h00_sndinl : ∀ x : SuperPseudoDiffOp δ₀, x ∈ 𝒜 0 → ∀ y : SuperPseudoDiffOp δ₀, y ∈ 𝒜 0 →
      queerOrdQuotientTrace δ₀ (L.bracket (queerPi x) (queerInl y)) = 0 := fun x hx y hy ↦ by
    rw [L.bracket_skew ((mem_queerSuperGrading_one_iff 𝒜).mpr ⟨(𝒜 1).zero_mem, hx⟩)
          ((mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨hy, (𝒜 1).zero_mem⟩),
        koszulSign_zero_right, one_smul, map_neg, h00_inlsnd y hy x hx, neg_zero]
  have h01_inlsnd : ∀ x : SuperPseudoDiffOp δ₀, x ∈ 𝒜 0 → ∀ a : SuperPseudoDiffOp δ₀, a ∈ 𝒜 1 →
      queerOrdQuotientTrace δ₀ (L.bracket (queerInl x) (queerPi a)) = 0 := fun x hx a ha ↦ by
    rw [case3_bracket_even_piOdd 𝒜 hx ha, queerOrdQuotientTrace_apply, queerPi_snd]
    exact h01 x a hx ha
  have h10_sndinl : ∀ a : SuperPseudoDiffOp δ₀, a ∈ 𝒜 1 → ∀ x : SuperPseudoDiffOp δ₀, x ∈ 𝒜 0 →
      queerOrdQuotientTrace δ₀ (L.bracket (queerPi a) (queerInl x)) = 0 := fun a ha x hx ↦ by
    rw [L.bracket_skew ((mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨(𝒜 0).zero_mem, ha⟩)
          ((mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨hx, (𝒜 1).zero_mem⟩),
        koszulSign_zero_left, one_smul, map_neg, h01_inlsnd x hx a ha, neg_zero]
  have h10_inlsnd : ∀ a : SuperPseudoDiffOp δ₀, a ∈ 𝒜 1 → ∀ x : SuperPseudoDiffOp δ₀, x ∈ 𝒜 0 →
      queerOrdQuotientTrace δ₀ (L.bracket (queerInl a) (queerPi x)) = 0 := fun a ha x hx ↦ by
    rw [case3_bracket_odd_piEven 𝒜 ha hx, queerOrdQuotientTrace_apply, queerPi_snd]
    exact SuperPseudoDiffOp.ordQuotientTrace_of_mem_one (by
      have hax := SetLike.mul_mem_graded ha hx
      have hxa := SetLike.mul_mem_graded hx ha
      rw [add_zero] at hax; rw [zero_add] at hxa
      exact add_mem hax hxa)
  have h01_sndinl : ∀ x : SuperPseudoDiffOp δ₀, x ∈ 𝒜 0 → ∀ a : SuperPseudoDiffOp δ₀, a ∈ 𝒜 1 →
      queerOrdQuotientTrace δ₀ (L.bracket (queerPi x) (queerInl a)) = 0 := fun x hx a ha ↦ by
    rw [L.bracket_skew ((mem_queerSuperGrading_one_iff 𝒜).mpr ⟨(𝒜 1).zero_mem, hx⟩)
          ((mem_queerSuperGrading_one_iff 𝒜).mpr ⟨ha, (𝒜 0).zero_mem⟩),
        koszulSign_one_one, Units.neg_smul, one_smul, neg_neg, h10_inlsnd a ha x hx]
  have h11_inlsnd : ∀ a : SuperPseudoDiffOp δ₀, a ∈ 𝒜 1 → ∀ b : SuperPseudoDiffOp δ₀, b ∈ 𝒜 1 →
      queerOrdQuotientTrace δ₀ (L.bracket (queerInl a) (queerPi b)) = 0 := fun a ha b hb ↦ by
    rw [case3_bracket_odd_piOdd 𝒜 ha hb, queerOrdQuotientTrace_apply, queerPi_snd]; exact h1 a b
  have h11_sndinl : ∀ a : SuperPseudoDiffOp δ₀, a ∈ 𝒜 1 → ∀ b : SuperPseudoDiffOp δ₀, b ∈ 𝒜 1 →
      queerOrdQuotientTrace δ₀ (L.bracket (queerPi a) (queerInl b)) = 0 := fun a ha b hb ↦ by
    rw [L.bracket_skew ((mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨(𝒜 0).zero_mem, ha⟩)
          ((mem_queerSuperGrading_one_iff 𝒜).mpr ⟨hb, (𝒜 0).zero_mem⟩),
        koszulSign_zero_left, one_smul, map_neg, h11_inlsnd b hb a ha, neg_zero]
  have hdecom : ∀ z : QueerAssoc (SuperPseudoDiffOp δ₀),
      z = queerInl (proj 𝒜 0 z.fst) + queerInl (proj 𝒜 1 z.fst) +
          (queerPi (proj 𝒜 0 z.snd) + queerPi (proj 𝒜 1 z.snd)) := fun z ↦ by
    ext <;> simp
  have hleft_inl0 : ∀ x : SuperPseudoDiffOp δ₀, x ∈ 𝒜 0 →
      queerOrdQuotientTrace δ₀ (L.bracket (queerInl x) z₂) = 0 := fun x hx ↦ by
    conv_lhs => rw [hdecom z₂]
    simp only [map_add]
    rw [case3_bracket_even_even 𝒜 hx (proj_mem 𝒜 0 _),
      case3_bracket_even_odd 𝒜 hx (proj_mem 𝒜 1 _)]
    simp [h00_inlsnd x hx _ (proj_mem 𝒜 0 _), h01_inlsnd x hx _ (proj_mem 𝒜 1 _)]
  have hleft_inl1 : ∀ a : SuperPseudoDiffOp δ₀, a ∈ 𝒜 1 →
      queerOrdQuotientTrace δ₀ (L.bracket (queerInl a) z₂) = 0 := fun a ha ↦ by
    conv_lhs => rw [hdecom z₂]
    simp only [map_add]
    have h0 : L.bracket (queerInl a) (queerInl (proj 𝒜 0 z₂.fst)) =
        -L.bracket (queerInl (proj 𝒜 0 z₂.fst)) (queerInl a) := by
      rw [L.bracket_skew ((mem_queerSuperGrading_one_iff 𝒜).mpr ⟨ha, (𝒜 0).zero_mem⟩)
          ((mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨proj_mem 𝒜 0 _, (𝒜 1).zero_mem⟩),
        koszulSign_zero_right, one_smul]
    have h1' : L.bracket (queerInl a) (queerInl (proj 𝒜 1 z₂.fst)) =
        L.bracket (queerInl (proj 𝒜 1 z₂.fst)) (queerInl a) := by
      rw [L.bracket_skew ((mem_queerSuperGrading_one_iff 𝒜).mpr ⟨ha, (𝒜 0).zero_mem⟩)
          ((mem_queerSuperGrading_one_iff 𝒜).mpr ⟨proj_mem 𝒜 1 _, (𝒜 0).zero_mem⟩),
        koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
    rw [h0, h1', case3_bracket_even_odd 𝒜 (proj_mem 𝒜 0 _) ha,
      case3_bracket_odd_odd 𝒜 (proj_mem 𝒜 1 _) ha]
    simp [h10_inlsnd a ha _ (proj_mem 𝒜 0 _), h11_inlsnd a ha _ (proj_mem 𝒜 1 _)]
  have hleft_pi0 : ∀ x : SuperPseudoDiffOp δ₀, x ∈ 𝒜 0 →
      queerOrdQuotientTrace δ₀ (L.bracket (queerPi x) z₂) = 0 := fun x hx ↦ by
    conv_lhs => rw [hdecom z₂]
    simp only [map_add]
    have h1' : L.bracket (queerPi x) (queerPi (proj 𝒜 1 z₂.snd)) =
        -L.bracket (queerPi (proj 𝒜 1 z₂.snd)) (queerPi x) := by
      rw [L.bracket_skew ((mem_queerSuperGrading_one_iff 𝒜).mpr ⟨(𝒜 1).zero_mem, hx⟩)
          ((mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨(𝒜 0).zero_mem, proj_mem 𝒜 1 _⟩),
        koszulSign_zero_right, one_smul]
    rw [h1', case3_bracket_piOdd_piEven 𝒜 (proj_mem 𝒜 1 _) hx]
    simp [h00_sndinl x hx _ (proj_mem 𝒜 0 _), h01_sndinl x hx _ (proj_mem 𝒜 1 _),
      h00_snd x hx _ (proj_mem 𝒜 0 _)]
  have hleft_pi1 : ∀ a : SuperPseudoDiffOp δ₀, a ∈ 𝒜 1 →
      queerOrdQuotientTrace δ₀ (L.bracket (queerPi a) z₂) = 0 := fun a ha ↦ by
    conv_lhs => rw [hdecom z₂]
    simp only [map_add]
    rw [case3_bracket_piOdd_piEven 𝒜 ha (proj_mem 𝒜 0 _),
      case3_bracket_piOdd_piOdd 𝒜 ha (proj_mem 𝒜 1 _)]
    simp [h10_sndinl a ha _ (proj_mem 𝒜 0 _), h11_sndinl a ha _ (proj_mem 𝒜 1 _)]
  conv_lhs => rw [hdecom z₁]
  simp only [map_add, LinearMap.add_apply]
  rw [hleft_inl0 _ (proj_mem 𝒜 0 _), hleft_inl1 _ (proj_mem 𝒜 1 _),
    hleft_pi0 _ (proj_mem 𝒜 0 _), hleft_pi1 _ (proj_mem 𝒜 1 _)]
  simp

/-- `queerOrdQuotientTrace δ₀` is surjective onto `F₀ ⧸ LinearMap.range δ₀.toLinearMap`. -/
theorem queerOrdQuotientTrace_surjective (δ₀ : Derivation R F₀ F₀) :
    Function.Surjective (queerOrdQuotientTrace δ₀) := fun q ↦ by
  obtain ⟨P, hP⟩ := SuperPseudoDiffOp.ordQuotientTrace_surjective q
  exact ⟨queerPi P, by simp [queerOrdQuotientTrace_apply, hP]⟩

end SuperPseudoDiff

section SuperPseudoDiffField

/-- Over a characteristic-`0` field `K`, if `δ₀ x = 1`, `int ≠ 0`, and `ker int ≤ range δ₀`, then
every supertrace on `Ψ₁` is a `K`-scalar multiple of `maninRadulIntegralSupertrace δ₀ int`. -/
theorem eq_smul_maninRadulIntegralSupertrace_of_field {K F₀ : Type*} [Field K] [CharZero K]
    [CommRing F₀] [Algebra K F₀] {δ₀ : Derivation K F₀ F₀} {x : F₀} (hx : δ₀ x = 1)
    (int : F₀ →ₗ[K] K) (hint : int ≠ 0)
    (hker : LinearMap.ker int ≤ LinearMap.range δ₀.toLinearMap)
    {T : SuperPseudoDiffOp δ₀ →ₗ[K] K}
    (hT : let _ := LieSuperalgebra.ofGradedAlgebra (SuperPseudoDiffOp.grading K F₀ δ₀)
      IsSupertrace (SuperPseudoDiffOp.grading K F₀ δ₀) T) :
    ∃ c : K, T = c • SuperPseudoDiffOp.maninRadulIntegralSupertrace δ₀ int := by
  let 𝒜 := SuperPseudoDiffOp.grading K F₀ δ₀
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  exact SuperPseudoDiffOp.eq_smul_maninRadulIntegralSupertrace_of_field hx int hint hker
    fun i j P Q hP hQ ↦ by
      rw [← LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hP hQ]
      exact hT P Q

/-- Under the uniqueness hypotheses over a characteristic-`0` field `K`, the space of even
supertraces on `Ψ₁` has dimension `1` (spanned by `maninRadulIntegralSupertrace δ₀ int`). -/
theorem finrank_evenSupertraceSubmodule_superPseudoDiff {K F₀ : Type*} [Field K] [CharZero K]
    [CommRing F₀] [Algebra K F₀] {δ₀ : Derivation K F₀ F₀} {x : F₀} (hx : δ₀ x = 1)
    (int : F₀ →ₗ[K] K) (hint : int ≠ 0) (hderiv : ∀ f : F₀, int (δ₀ f) = 0)
    (hker : LinearMap.ker int ≤ LinearMap.range δ₀.toLinearMap) :
    let _ := LieSuperalgebra.ofGradedAlgebra (SuperPseudoDiffOp.grading K F₀ δ₀)
    Module.finrank K (evenSupertraceSubmodule (SuperPseudoDiffOp.grading K F₀ δ₀)) = 1 := by
  let 𝒜 := SuperPseudoDiffOp.grading K F₀ δ₀
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  let M₀ : evenSupertraceSubmodule 𝒜 :=
    ⟨SuperPseudoDiffOp.maninRadulIntegralSupertrace δ₀ int,
      isEvenSupertrace_maninRadulIntegralSupertrace δ₀ int hderiv⟩
  have hM₀ : M₀ ≠ 0 := fun h ↦
    maninRadulIntegralSupertrace_ne_zero δ₀ int hint (congrArg Subtype.val h)
  refine finrank_eq_one_of_span_singleton M₀ hM₀ (eq_top_iff.mpr fun ⟨T, hT⟩ _ ↦ ?_)
  obtain ⟨c, hc⟩ := eq_smul_maninRadulIntegralSupertrace_of_field hx int hint hker hT.1
  exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hc.symm⟩

/-- Under the uniqueness hypotheses over a characteristic-`0` field `K`, the full space of
supertraces on `Ψ₁` has dimension `1`. -/
theorem finrank_supertraceSubmodule_superPseudoDiff {K F₀ : Type*} [Field K] [CharZero K]
    [CommRing F₀] [Algebra K F₀] {δ₀ : Derivation K F₀ F₀} {x : F₀} (hx : δ₀ x = 1)
    (int : F₀ →ₗ[K] K) (hint : int ≠ 0) (hderiv : ∀ f : F₀, int (δ₀ f) = 0)
    (hker : LinearMap.ker int ≤ LinearMap.range δ₀.toLinearMap) :
    let _ := LieSuperalgebra.ofGradedAlgebra (SuperPseudoDiffOp.grading K F₀ δ₀)
    Module.finrank K (supertraceSubmodule (SuperPseudoDiffOp.grading K F₀ δ₀)) = 1 := by
  let 𝒜 := SuperPseudoDiffOp.grading K F₀ δ₀
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  exact (finrank_supertrace_eq_even_of_odd_bot 𝒜
    (oddSupertraceSubmodule_superPseudoDiff_eq_bot δ₀)).trans
    (finrank_evenSupertraceSubmodule_superPseudoDiff hx int hint hderiv hker)

/-- Over a characteristic-`0` field `K`, if `δ₀ x = 1`, `int ≠ 0`, and `ker int ≤ range δ₀`, then
every supertrace on `q(Ψ₁)` is a `K`-scalar multiple of `queerOrdIntegralSupertrace δ₀ int`. -/
theorem eq_smul_queerOrdIntegralSupertrace_of_field {K F₀ : Type*} [Field K] [CharZero K]
    [CommRing F₀] [Algebra K F₀] {δ₀ : Derivation K F₀ F₀} {x : F₀} (hx : δ₀ x = 1)
    (int : F₀ →ₗ[K] K) (hint : int ≠ 0)
    (hker : LinearMap.ker int ≤ LinearMap.range δ₀.toLinearMap)
    {T : QueerAssoc (SuperPseudoDiffOp δ₀) →ₗ[K] K}
    (hT : let _ := queerSuperLieSuperalgebra (SuperPseudoDiffOp.grading K F₀ δ₀)
      IsSupertrace (queerSuperGrading (SuperPseudoDiffOp.grading K F₀ δ₀)) T) :
    ∃ c : K, T = c • queerOrdIntegralSupertrace δ₀ int := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
  let 𝒜 := SuperPseudoDiffOp.grading K F₀ δ₀
  let _ := queerSuperLieSuperalgebra 𝒜
  let _ := assocLieRing (SuperPseudoDiffOp δ₀)
  let _ := assocLieAlgebra K (SuperPseudoDiffOp δ₀)
  rcases (supertrace_eq_even_add_odd (queerSuperGrading 𝒜) hT).exists with
    ⟨⟨T₀, T₁⟩, hT₀, hT₁, hsum⟩
  dsimp only at hT₀ hT₁ hsum
  have hT₀_zero : T₀ = 0 := queerSuperPseudoDiff_no_evenSupertrace δ₀ hT₀
  rw [hT₀_zero, zero_add] at hsum
  rcases hsum with rfl
  let τ₁ := queerSuperPseudoDiff_oddSupertraceEquiv δ₀ ⟨T, hT₁⟩
  have hτ₁_lie : ∀ P Q : SuperPseudoDiffOp δ₀, τ₁.1 (P * Q) = τ₁.1 (Q * P) := fun P Q ↦ by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact τ₁.2.1 P Q
  obtain ⟨c, hc⟩ := SuperPseudoDiffOp.eq_smul_ordIntegralTrace_of_field hx int hint hker hτ₁_lie
  refine ⟨c, ?_⟩
  have hback : (⟨T, hT₁⟩ :
      {S : QueerAssoc (SuperPseudoDiffOp δ₀) →ₗ[K] K //
        IsOddSupertrace (queerSuperGrading 𝒜) S}) =
      (queerSuperPseudoDiff_oddSupertraceEquiv δ₀).symm τ₁ :=
    ((queerSuperPseudoDiff_oddSupertraceEquiv δ₀).left_inv ⟨T, hT₁⟩).symm
  have hval := congrArg Subtype.val hback
  rw [queerSuperPseudoDiff_oddSupertraceEquiv_symm_apply, hc] at hval
  exact hval.trans rfl

/-- Over a characteristic-`0` field `K`, if `δ₀ x = 1`, `int ≠ 0`, `ker int ≤ range δ₀`, and
`∀ f, int (δ₀ f) = 0`, then `supertraceSubmodule (queerSuperGrading (grading K F₀ δ₀))` is
spanned by `queerOrdIntegralSupertrace δ₀ int`. -/
theorem supertraceSubmodule_queerSuperPseudoDiff_eq_span {K F₀ : Type*} [Field K] [CharZero K]
    [CommRing F₀] [Algebra K F₀] {δ₀ : Derivation K F₀ F₀} {x : F₀} (hx : δ₀ x = 1)
    (int : F₀ →ₗ[K] K) (hint : int ≠ 0) (hderiv : ∀ f : F₀, int (δ₀ f) = 0)
    (hker : LinearMap.ker int ≤ LinearMap.range δ₀.toLinearMap) :
    let _ := queerSuperLieSuperalgebra (SuperPseudoDiffOp.grading K F₀ δ₀)
    supertraceSubmodule (queerSuperGrading (SuperPseudoDiffOp.grading K F₀ δ₀)) =
      K ∙ queerOrdIntegralSupertrace δ₀ int := by
  let _ := queerSuperLieSuperalgebra (SuperPseudoDiffOp.grading K F₀ δ₀)
  refine le_antisymm (fun T hT ↦ Submodule.mem_span_singleton.mpr ?_) ?_
  · obtain ⟨c, hc⟩ := eq_smul_queerOrdIntegralSupertrace_of_field hx int hint hker hT
    exact ⟨c, hc.symm⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact (isOddSupertrace_queerOrdIntegralSupertrace δ₀ int hderiv).1

/-- Under the uniqueness hypotheses over a characteristic-`0` field `K`, the space of odd
supertraces on `q(Ψ₁)` has dimension `1`. -/
theorem finrank_oddSupertraceSubmodule_queerSuperPseudoDiff {K F₀ : Type*} [Field K] [CharZero K]
    [CommRing F₀] [Algebra K F₀] {δ₀ : Derivation K F₀ F₀} {x : F₀} (hx : δ₀ x = 1)
    (int : F₀ →ₗ[K] K) (hint : int ≠ 0) (hderiv : ∀ f : F₀, int (δ₀ f) = 0)
    (hker : LinearMap.ker int ≤ LinearMap.range δ₀.toLinearMap) :
    let _ := queerSuperLieSuperalgebra (SuperPseudoDiffOp.grading K F₀ δ₀)
    Module.finrank K
      (oddSupertraceSubmodule (queerSuperGrading (SuperPseudoDiffOp.grading K F₀ δ₀))) = 1 := by
  let 𝒜 := SuperPseudoDiffOp.grading K F₀ δ₀
  let _ := queerSuperLieSuperalgebra 𝒜
  let Q₀ : oddSupertraceSubmodule (queerSuperGrading 𝒜) :=
    ⟨queerOrdIntegralSupertrace δ₀ int,
      isOddSupertrace_queerOrdIntegralSupertrace δ₀ int hderiv⟩
  have hQ₀ : Q₀ ≠ 0 := fun h ↦
    queerOrdIntegralSupertrace_ne_zero δ₀ int hint (congrArg Subtype.val h)
  refine finrank_eq_one_of_span_singleton Q₀ hQ₀ (eq_top_iff.mpr fun ⟨T, hT⟩ _ ↦ ?_)
  obtain ⟨c, hc⟩ := eq_smul_queerOrdIntegralSupertrace_of_field hx int hint hker hT.1
  exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hc.symm⟩

/-- Under the uniqueness hypotheses over a characteristic-`0` field `K`, the full space of
supertraces on `q(Ψ₁)` has dimension `1` (spanned by `queerOrdIntegralSupertrace δ₀ int`). -/
theorem finrank_supertraceSubmodule_queerSuperPseudoDiff {K F₀ : Type*} [Field K] [CharZero K]
    [CommRing F₀] [Algebra K F₀] {δ₀ : Derivation K F₀ F₀} {x : F₀} (hx : δ₀ x = 1)
    (int : F₀ →ₗ[K] K) (hint : int ≠ 0) (hderiv : ∀ f : F₀, int (δ₀ f) = 0)
    (hker : LinearMap.ker int ≤ LinearMap.range δ₀.toLinearMap) :
    let _ := queerSuperLieSuperalgebra (SuperPseudoDiffOp.grading K F₀ δ₀)
    Module.finrank K
      (supertraceSubmodule (queerSuperGrading (SuperPseudoDiffOp.grading K F₀ δ₀))) = 1 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
  let 𝒜 := SuperPseudoDiffOp.grading K F₀ δ₀
  let _ := queerSuperLieSuperalgebra 𝒜
  have hev : evenSupertraceSubmodule (queerSuperGrading 𝒜) = ⊥ :=
    evenSupertraceSubmodule_queerSuperPseudoDiff_eq_bot δ₀
  exact (finrank_supertrace_eq_odd_of_even_bot (queerSuperGrading 𝒜) hev).trans
    (finrank_oddSupertraceSubmodule_queerSuperPseudoDiff hx int hint hderiv hker)

end SuperPseudoDiffField

section SuperPseudoDiffLaurent

open LaurentPolynomial

/-- Over a characteristic-`0` field `K`, the space of even supertraces on
`Ψ₁ = K[T;T⁻¹][ξ]((D⁻¹))` has dimension `1`, spanned by the Manin--Radul supertrace. -/
theorem finrank_evenSupertraceSubmodule_superPseudoDiff_laurent (K : Type*) [Field K]
    [CharZero K] :
    let δ₀ := LaurentPolynomial.derivative' K
    let _ := LieSuperalgebra.ofGradedAlgebra (SuperPseudoDiffOp.grading K K[T;T⁻¹] δ₀)
    Module.finrank K
      (evenSupertraceSubmodule (SuperPseudoDiffOp.grading K K[T;T⁻¹] δ₀)) = 1 :=
  finrank_evenSupertraceSubmodule_superPseudoDiff (laurentDerivative_T_one K)
    (laurentNegOneCoeff K) (laurentNegOneCoeff_ne_zero K) (laurentNegOneCoeff_deriv K)
    (ker_laurentNegOneCoeff_le_range_derivative K)

/-- Over a characteristic-`0` field `K`, the full space of supertraces on
`Ψ₁ = K[T;T⁻¹][ξ]((D⁻¹))` has dimension `1`. -/
theorem finrank_supertraceSubmodule_superPseudoDiff_laurent (K : Type*) [Field K] [CharZero K] :
    let δ₀ := LaurentPolynomial.derivative' K
    let _ := LieSuperalgebra.ofGradedAlgebra (SuperPseudoDiffOp.grading K K[T;T⁻¹] δ₀)
    Module.finrank K (supertraceSubmodule (SuperPseudoDiffOp.grading K K[T;T⁻¹] δ₀)) = 1 :=
  finrank_supertraceSubmodule_superPseudoDiff (laurentDerivative_T_one K)
    (laurentNegOneCoeff K) (laurentNegOneCoeff_ne_zero K) (laurentNegOneCoeff_deriv K)
    (ker_laurentNegOneCoeff_le_range_derivative K)

/-- Over a field `K` with `(2 : K) ≠ 0`, every even supertrace on `q(Ψ₁)` over `K[T;T⁻¹]`
vanishes. -/
theorem queerSuperPseudoDiff_laurent_no_evenSupertrace (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    {T : QueerAssoc (SuperPseudoDiffOp (LaurentPolynomial.derivative' K)) →ₗ[K] K}
    (hT : let δ₀ := LaurentPolynomial.derivative' K
      let _ := queerSuperLieSuperalgebra (SuperPseudoDiffOp.grading K K[T;T⁻¹] δ₀)
      IsEvenSupertrace (queerSuperGrading (SuperPseudoDiffOp.grading K K[T;T⁻¹] δ₀)) T) :
    T = 0 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  exact queerSuperPseudoDiff_no_evenSupertrace (LaurentPolynomial.derivative' K) hT

/-- Over any nontrivial commutative ring `K`,
`queerOrdIntegralSupertrace _ (laurentNegOneCoeff K)` is a nonzero odd supertrace on `q(Ψ₁)` over
`K[T;T⁻¹]`. -/
theorem queerOrdIntegralSupertrace_laurent_isOdd_ne_zero (K : Type*) [CommRing K] [Nontrivial K] :
    let δ₀ := LaurentPolynomial.derivative' K
    let _ := queerSuperLieSuperalgebra (SuperPseudoDiffOp.grading K K[T;T⁻¹] δ₀)
    IsOddSupertrace (queerSuperGrading (SuperPseudoDiffOp.grading K K[T;T⁻¹] δ₀))
      (queerOrdIntegralSupertrace δ₀ (laurentNegOneCoeff K)) ∧
      queerOrdIntegralSupertrace δ₀ (laurentNegOneCoeff K) ≠ 0 :=
  ⟨isOddSupertrace_queerOrdIntegralSupertrace _ (laurentNegOneCoeff K)
      (laurentNegOneCoeff_deriv K),
    queerOrdIntegralSupertrace_ne_zero _ (laurentNegOneCoeff K) (laurentNegOneCoeff_ne_zero K)⟩

/-- Over a characteristic-`0` field `K`, the space of supertraces on `q(Ψ₁)` over `K[T;T⁻¹]` is
`1`-dimensional, spanned by the odd supertrace `queerOrdIntegralSupertrace`. -/
theorem finrank_supertraceSubmodule_queerSuperPseudoDiff_laurent (K : Type*) [Field K]
    [CharZero K] :
    let δ₀ := LaurentPolynomial.derivative' K
    let _ := queerSuperLieSuperalgebra (SuperPseudoDiffOp.grading K K[T;T⁻¹] δ₀)
    Module.finrank K
      (supertraceSubmodule (queerSuperGrading (SuperPseudoDiffOp.grading K K[T;T⁻¹] δ₀))) = 1 :=
  finrank_supertraceSubmodule_queerSuperPseudoDiff (laurentDerivative_T_one K)
    (laurentNegOneCoeff K) (laurentNegOneCoeff_ne_zero K) (laurentNegOneCoeff_deriv K)
    (ker_laurentNegOneCoeff_le_range_derivative K)

end SuperPseudoDiffLaurent

/-! ### 3. Section 4: Infinite-dimensional KdV / super-KdV integrals in involution -/

section InfiniteDimIntegrableSystems

section KdVLaxAndPoisson

variable {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]

/-- Conservation of all Adler integral traces `adlerIntegralTrace δ int (L ^ k)` along any Lax
flow `δ_t L = L * P - P * L` on `PseudoDiffOp δ`. -/
theorem lax_adlerTrace_pow_eq_zero (δ : Derivation R F F) (int : F →ₗ[R] R)
    (hint : ∀ f : F, int (δ f) = 0)
    (δ_t : TauCeti.derivationLieAlgebra R (PseudoDiffOp δ))
    {L P : PseudoDiffOp δ}
    (hlax : (δ_t : Module.End R (PseudoDiffOp δ)) L = L * P - P * L) (k : ℕ) :
    PseudoDiffOp.adlerIntegralTrace δ int
      ((δ_t : Module.End R (PseudoDiffOp δ)) (L ^ k)) = 0 := by
  let _ := LieRing.ofAssociativeRing (A := PseudoDiffOp δ)
  have hlax' : (δ_t : Module.End R (PseudoDiffOp δ)) L = ⁅L, P⁆ := by
    rw [Ring.lie_def]; exact hlax
  rw [derivation_pow_eq_lie_of_lax δ_t L P hlax' k, Ring.lie_def, map_sub,
    PseudoDiffOp.adlerIntegralTrace_mul_comm int hint (L ^ k) P, sub_self]

/-- Pairwise involution of all Adler trace Casimir functionals
`L ↦ adlerIntegralTrace δ int (L ^ k)` under the KKS Poisson bracket on `Ψ^*`. -/
theorem kksPoissonBracket_adlerTracePow_eq_zero (δ : Derivation R F F) (int : F →ₗ[R] R)
    (j k : ℕ) (L : PseudoDiffOp δ) :
    kksPoissonBracket (fun _ : PseudoDiffOp δ →ₗ[R] R ↦ j • L ^ (j - 1))
      (fun _ : PseudoDiffOp δ →ₗ[R] R ↦ k • L ^ (k - 1))
      (traceBilinearForm (PseudoDiffOp.adlerIntegralTrace δ int) L) = 0 :=
  kksPoissonBracket_tracePow_eq_zero (PseudoDiffOp.adlerIntegralTrace δ int) j k L

end KdVLaxAndPoisson

section KdVSchrodingerWitness

/-- The Schrödinger differential operator `L = D^2 + C δ u` in `PseudoDiffOp δ`. -/
@[expose] def schrodingerOp {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]
    (δ : Derivation R F F) (u : F) : PseudoDiffOp δ :=
  PseudoDiffOp.D δ ^ 2 + PseudoDiffOp.C δ u

/-- Definitional unfolding of `schrodingerOp δ u`. -/
theorem schrodingerOp_def {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]
    (δ : Derivation R F F) (u : F) :
    schrodingerOp δ u = PseudoDiffOp.D δ ^ 2 + PseudoDiffOp.C δ u := rfl

/-- Over any nontrivial algebra `F`, `schrodingerOp δ u ^ 1 ≠ schrodingerOp δ u ^ 3`. -/
theorem schrodingerOp_pow_one_ne_pow_three {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]
    [Nontrivial F] (δ : Derivation R F F) (u : F) :
    schrodingerOp δ u ^ 1 ≠ schrodingerOp δ u ^ 3 := by
  intro h
  have h1 : (schrodingerOp δ u ^ 1).coeff 6 = 0 := by
    rw [pow_one, schrodingerOp_def, PseudoDiffOp.add_coeff, pow_two,
      PseudoDiffOp.coeff_D_mul, PseudoDiffOp.D_coeff, PseudoDiffOp.C_coeff]
    simp
  have h3 : (schrodingerOp δ u ^ 3).coeff 6 = 1 := by
    have hL_le : ∀ p, (2 : ℤ) < p → (schrodingerOp δ u).coeff p = 0 := fun p hp ↦ by
      rw [schrodingerOp_def, PseudoDiffOp.add_coeff, pow_two, PseudoDiffOp.coeff_D_mul,
        PseudoDiffOp.D_coeff, PseudoDiffOp.D_coeff, PseudoDiffOp.C_coeff]
      simp [show p - 1 ≠ 1 by omega, show p ≠ 1 by omega, show p ≠ 0 by omega]
    have hL2_val : (schrodingerOp δ u).coeff 2 = 1 := by
      rw [schrodingerOp_def, PseudoDiffOp.add_coeff, pow_two, PseudoDiffOp.coeff_D_mul,
        PseudoDiffOp.D_coeff, PseudoDiffOp.D_coeff, PseudoDiffOp.C_coeff]
      simp
    have hLsq_le : ∀ t, (4 : ℤ) < t → (schrodingerOp δ u * schrodingerOp δ u).coeff t = 0 :=
      fun t ht ↦ by
        rw [PseudoDiffOp.coeff_mul_eq_sum _ _ hL_le hL_le t,
          Finset.Icc_eq_empty_of_lt (by omega : 2 < t - 2), Finset.sum_empty]
    have hLsq_val : (schrodingerOp δ u * schrodingerOp δ u).coeff 4 = 1 := by
      rw [PseudoDiffOp.coeff_mul_eq_sum _ _ hL_le hL_le 4]
      simp [hL2_val]
    rw [pow_succ, pow_two, PseudoDiffOp.coeff_mul_eq_sum _ _ hLsq_le hL_le 6]
    simp [hLsq_val, hL2_val]
  have heq := congrArg (fun P : PseudoDiffOp δ ↦ P.coeff 6) h
  rw [h1, h3] at heq
  exact zero_ne_one heq

/-- Order-`(-2)` pseudo-differential KdV square root
`S = D + (1/2) u D⁻¹ - (1/4) (δ u) D⁻²` of the Schrödinger operator `L = D^2 + C δ u`. -/
@[expose] def kdvApproxSqrt {K F : Type*} [Field K] [CommRing F] [Algebra K F]
    (δ : Derivation K F F) (u : F) : PseudoDiffOp δ :=
  PseudoDiffOp.D δ + PseudoDiffOp.C δ ((2 : K)⁻¹ • u) * PseudoDiffOp.DInv δ -
    PseudoDiffOp.C δ ((4 : K)⁻¹ • δ u) * PseudoDiffOp.dPow δ (-2)

/-- Definitional unfolding of `kdvApproxSqrt δ u`. -/
theorem kdvApproxSqrt_def {K F : Type*} [Field K] [CommRing F] [Algebra K F]
    (δ : Derivation K F F) (u : F) :
    kdvApproxSqrt δ u =
      PseudoDiffOp.D δ + PseudoDiffOp.C δ ((2 : K)⁻¹ • u) * PseudoDiffOp.DInv δ -
        PseudoDiffOp.C δ ((4 : K)⁻¹ • δ u) * PseudoDiffOp.dPow δ (-2) := rfl

private lemma kdvApproxSqrt_coeff {K F : Type*} [Field K] [CommRing F] [Algebra K F]
    (δ : Derivation K F F) (u : F) (p : ℤ) :
    (kdvApproxSqrt δ u).coeff p =
      if p = 1 then 1 else if p = -1 then (2 : K)⁻¹ • u
      else if p = -2 then -((4 : K)⁻¹ • δ u) else 0 := by
  rw [kdvApproxSqrt_def, PseudoDiffOp.sub_coeff, PseudoDiffOp.add_coeff,
    PseudoDiffOp.D_coeff, PseudoDiffOp.coeff_C_mul, PseudoDiffOp.DInv_coeff,
    PseudoDiffOp.coeff_C_mul, PseudoDiffOp.dPow_coeff]
  rcases eq_or_ne p 1 with rfl | h1
  · simp
  · rcases eq_or_ne p (-1) with rfl | hm1
    · simp
    · rcases eq_or_ne p (-2) with rfl | hm2
      · simp
      · simp [h1, hm1, hm2]

private lemma kdvApproxSqrt_coeff_of_one_lt {K F : Type*} [Field K] [CommRing F] [Algebra K F]
    (δ : Derivation K F F) (u : F) {p : ℤ} (hp : 1 < p) :
    (kdvApproxSqrt δ u).coeff p = 0 := by
  rw [kdvApproxSqrt_coeff]
  simp [show p ≠ 1 by omega, show p ≠ -1 by omega, show p ≠ -2 by omega]

/-- For every `m ≥ -1`, `(kdvApproxSqrt δ u ^ 2).coeff m = (schrodingerOp δ u).coeff m`: the
pseudo-differential operator `kdvApproxSqrt δ u` squares to `D^2 + C δ u` modulo `O(D⁻²)`. -/
theorem kdvApproxSqrt_sq_coeff_eq_schrodingerOp {K F : Type*} [Field K] [CharZero K]
    [CommRing F] [Algebra K F] (δ : Derivation K F F) (u : F) {m : ℤ} (hm : -1 ≤ m) :
    (kdvApproxSqrt δ u ^ 2).coeff m = (schrodingerOp δ u).coeff m := by
  let S := kdvApproxSqrt δ u
  have hS_le : ∀ p, (1 : ℤ) < p → S.coeff p = 0 := fun p hp ↦ kdvApproxSqrt_coeff_of_one_lt δ u hp
  have hS_sq_le : ∀ t, (2 : ℤ) < t → (S ^ 2).coeff t = 0 := fun t ht ↦ by
    rw [pow_two, PseudoDiffOp.coeff_mul_eq_sum S S hS_le hS_le t,
      Finset.Icc_eq_empty_of_lt (by omega : 1 < t - 1), Finset.sum_empty]
  have hL_coeff : (schrodingerOp δ u).coeff m =
      if m = 2 then 1 else if m = 0 then u else 0 := by
    rw [schrodingerOp_def, PseudoDiffOp.add_coeff, pow_two, PseudoDiffOp.coeff_D_mul,
      PseudoDiffOp.D_coeff, PseudoDiffOp.D_coeff, PseudoDiffOp.C_coeff]
    rcases eq_or_ne m 2 with rfl | h2
    · simp
    · rcases eq_or_ne m 0 with rfl | h0
      · simp
      · have hm1 : m - 1 ≠ 1 := by omega
        by_cases hm1eq : m = 1
        · subst hm1eq
          simp [δ.map_one_eq_zero]
        · simp [h2, h0, hm1, hm1eq]
  rw [hL_coeff]
  rcases lt_trichotomy m 2 with hm2 | rfl | hm2
  · have hsum_coeff : ∀ q : ℤ, q ∉ ({-2, -1, 1} : Finset ℤ) → S.coeff q = 0 := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      rw [kdvApproxSqrt_coeff]
      simp [hq.2.2, hq.2.1, hq.1]
    have hm1_or : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rw [pow_two, PseudoDiffOp.coeff_mul_eq_sum S S hS_le hS_le m]
    have hsub : Finset.Icc (m - 1) 1 ⊆ ({-2, -1, 0, 1} : Finset ℤ) := by
      intro q hq; simp only [Finset.mem_Icc] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hIcc_eq : ∀ f : ℤ → F, (∀ q, q ∉ ({-2, -1, 1} : Finset ℤ) → f q = 0) →
        (∀ q, q < m - 1 → f q = 0) →
        ∑ q ∈ Finset.Icc (m - 1) 1, f q = ∑ q ∈ ({-2, -1, 1} : Finset ℤ), f q := by
      intro f hf0 hf_lt
      have h1 : ∑ q ∈ Finset.Icc (m - 1) 1, f q = ∑ q ∈ ({-2, -1, 0, 1} : Finset ℤ), f q := by
        refine Finset.sum_subset hsub fun q hqmem hqI ↦ ?_
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hqI
        rcases hqI with hlt | hgt
        · exact hf_lt q hlt
        · apply hf0
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem ⊢
          omega
      rw [h1]
      have h0not : (0 : ℤ) ∉ ({-2, -1, 1} : Finset ℤ) := by decide
      have hfzero : f 0 = 0 := hf0 0 h0not
      rw [Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1} : Finset ℤ)),
        Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
        Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),
        Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 1} : Finset ℤ)),
        Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({1} : Finset ℤ)),
        hfzero, zero_add]
    have hout : (∑ p ∈ Finset.Icc (m - 1) 1, ∑ q ∈ Finset.Icc (m - 1) 1,
          if m ≤ p + q then PseudoDiffOp.intBinom p (p + q - m).toNat •
            (S.coeff p * (δ : F → F)^[(p + q - m).toNat] (S.coeff q)) else 0) =
        ∑ p ∈ ({-2, -1, 1} : Finset ℤ), ∑ q ∈ ({-2, -1, 1} : Finset ℤ),
          if m ≤ p + q then PseudoDiffOp.intBinom p (p + q - m).toNat •
            (S.coeff p * (δ : F → F)^[(p + q - m).toNat] (S.coeff q)) else 0 := by
      calc _ = ∑ p ∈ Finset.Icc (m - 1) 1, ∑ q ∈ ({-2, -1, 1} : Finset ℤ),
            if m ≤ p + q then PseudoDiffOp.intBinom p (p + q - m).toNat •
              (S.coeff p * (δ : F → F)^[(p + q - m).toNat] (S.coeff q)) else 0 := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hp_le : p ≤ 1 := (Finset.mem_Icc.mp hp).2
            refine hIcc_eq _ (fun q hq ↦ ?_) (fun q hq ↦ ?_)
            · split_ifs <;> simp [hsum_coeff q hq]
            · simp [show ¬(m ≤ p + q) by omega]
        _ = _ := by
            refine hIcc_eq _ (fun p hp ↦ Finset.sum_eq_zero fun q _ ↦ ?_)
              (fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ ?_)
            · split_ifs <;> simp [hsum_coeff p hp]
            · have hq1 : q ≤ 1 := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                omega
              simp [show ¬(m ≤ p + q) by omega]
    rw [hout]
    have hS1 : S.coeff 1 = 1 := by rw [kdvApproxSqrt_coeff]; simp
    have hSm1 : S.coeff (-1) = (2 : K)⁻¹ • u := by rw [kdvApproxSqrt_coeff]; simp
    have hSm2 : S.coeff (-2) = -((4 : K)⁻¹ • δ u) := by rw [kdvApproxSqrt_coeff]; simp
    have hbin12 : PseudoDiffOp.intBinom 1 2 = 0 := by
      have hf := PseudoDiffOp.factorial_mul_intBinom 1 2
      simp only [Nat.factorial, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
        Nat.cast_zero, sub_zero, Nat.cast_one, sub_self, mul_zero] at hf
      omega
    have hbin13 : PseudoDiffOp.intBinom 1 3 = 0 := by
      have hf := PseudoDiffOp.factorial_mul_intBinom 1 3
      simp only [Nat.factorial, Nat.cast_ofNat, Finset.prod_range_succ,
        Finset.prod_range_zero, one_mul, Nat.cast_zero, sub_zero, Nat.cast_one, sub_self,
        mul_zero, zero_mul] at hf
      omega
    have h2sm : (2 : K)⁻¹ • u + (2 : K)⁻¹ • u = u := by
      rw [← add_smul]
      norm_num
    have h4sm : -((4 : K)⁻¹ • δ u) + (-((4 : K)⁻¹ • δ u) + (2 : K)⁻¹ • δ u) = 0 := by
      rw [← neg_smul, ← add_smul, ← add_smul]
      norm_num
    rw [Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 1} : Finset ℤ)),
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
    simp only [Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 1} : Finset ℤ)),
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
    rcases hm1_or with rfl | rfl | rfl
    · have hbin10 : PseudoDiffOp.intBinom 1 0 = 1 := PseudoDiffOp.intBinom_zero_right 1
      have hbin11 : PseudoDiffOp.intBinom 1 1 = 1 := PseudoDiffOp.intBinom_one_right 1
      have hbinm20 : PseudoDiffOp.intBinom (-2) 0 = 1 := PseudoDiffOp.intBinom_zero_right (-2)
      simp only [hS1, hSm1, hSm2, show ¬((-1 : ℤ) ≤ -2 + -2) by omega,
        show ¬((-1 : ℤ) ≤ -2 + -1) by omega, show ((-1 : ℤ) ≤ -2 + 1) by omega,
        show ¬((-1 : ℤ) ≤ -1 + -2) by omega, show ¬((-1 : ℤ) ≤ -1 + -1) by omega,
        show ((-1 : ℤ) ≤ -1 + 1) by omega, show ((-1 : ℤ) ≤ 1 + -2) by omega,
        show ((-1 : ℤ) ≤ 1 + -1) by omega, show ((-1 : ℤ) ≤ 1 + 1) by omega,
        ↓reduceIte, show ((-2 + 1 - -1 : ℤ).toNat = 0) by decide,
        show ((-1 + 1 - -1 : ℤ).toNat = 1) by decide,
        show ((1 + -2 - -1 : ℤ).toNat = 0) by decide,
        show ((1 + -1 - -1 : ℤ).toNat = 1) by decide,
        show ((1 + 1 - -1 : ℤ).toNat = 3) by decide,
        hbinm20, hbin10, hbin11, hbin13, one_zsmul, zero_zsmul,
        Function.iterate_zero_apply, Function.iterate_one, mul_one, one_mul,
        δ.map_one_eq_zero, mul_zero, zero_add]
      rw [smul_zero, zero_add, δ.map_smul, add_zero, h4sm]
      simp
    · have hbin10 : PseudoDiffOp.intBinom 1 0 = 1 := PseudoDiffOp.intBinom_zero_right 1
      have hbinm10 : PseudoDiffOp.intBinom (-1) 0 = 1 := PseudoDiffOp.intBinom_zero_right (-1)
      simp only [hS1, hSm1, show ¬((0 : ℤ) ≤ -2 + -2) by omega,
        show ¬((0 : ℤ) ≤ -2 + -1) by omega, show ¬((0 : ℤ) ≤ -2 + 1) by omega,
        show ¬((0 : ℤ) ≤ -1 + -2) by omega, show ¬((0 : ℤ) ≤ -1 + -1) by omega,
        show ((0 : ℤ) ≤ -1 + 1) by omega, show ¬((0 : ℤ) ≤ 1 + -2) by omega,
        show ((0 : ℤ) ≤ 1 + -1) by omega, show ((0 : ℤ) ≤ 1 + 1) by omega,
        ↓reduceIte, show ((-1 + 1 - 0 : ℤ).toNat = 0) by decide,
        show ((1 + -1 - 0 : ℤ).toNat = 0) by decide,
        show ((1 + 1 - 0 : ℤ).toNat = 2) by decide,
        hbinm10, hbin10, hbin12, one_zsmul, zero_zsmul,
        Function.iterate_zero_apply, mul_one, one_mul, zero_add, add_zero]
      exact h2sm
    · have hbin11 : PseudoDiffOp.intBinom 1 1 = 1 := PseudoDiffOp.intBinom_one_right 1
      simp only [hS1, show ¬((1 : ℤ) ≤ -2 + -2) by omega,
        show ¬((1 : ℤ) ≤ -2 + -1) by omega, show ¬((1 : ℤ) ≤ -2 + 1) by omega,
        show ¬((1 : ℤ) ≤ -1 + -2) by omega, show ¬((1 : ℤ) ≤ -1 + -1) by omega,
        show ¬((1 : ℤ) ≤ -1 + 1) by omega, show ¬((1 : ℤ) ≤ 1 + -2) by omega,
        show ¬((1 : ℤ) ≤ 1 + -1) by omega, show ((1 : ℤ) ≤ 1 + 1) by omega,
        ↓reduceIte, show ((1 + 1 - 1 : ℤ).toNat = 1) by decide, hbin11, one_zsmul,
        Function.iterate_one, δ.map_one_eq_zero, add_zero]
      simp
  · rw [pow_two, PseudoDiffOp.coeff_mul_eq_sum S S hS_le hS_le 2]
    have hS1 : S.coeff 1 = 1 := by rw [kdvApproxSqrt_coeff]; simp
    simp [hS1]
  · have hne2 : m ≠ 2 := ne_of_gt hm2
    have hne0 : m ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne0)]
    exact hS_sq_le m hm2

end KdVSchrodingerWitness

end InfiniteDimIntegrableSystems

end

end

end Papers.arxiv_2302_11857
