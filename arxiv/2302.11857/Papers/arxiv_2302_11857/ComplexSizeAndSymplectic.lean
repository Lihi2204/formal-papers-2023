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

public import Papers.arxiv_2302_11857.Applications

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Complex-Size Matrices, Bernstein Traces, and Symplectic Reflection Algebras

Formalization of Section 3.2 (`\label{3.2}`, algebras and superalgebras of "matrices of complex
size" and Bernstein traces) and Section 3.3 (`\label{3.3}`, exact supertrace-dimension transfer
for symplectic reflection algebras and superalgebras) of Dimitry Leites and Irina Shchepochkina,
*"Supertraces on queerified algebras"* (`arXiv:2302.11857v1`), under standard Lean axioms.

## Main declarations

- **Section 3.2: complex-size algebras and superalgebras**:
  `Papers.arxiv_2302_11857.bernsteinTrace`,
  `Papers.arxiv_2302_11857.bernsteinTrace_one`,
  `Papers.arxiv_2302_11857.bernsteinTrace_eq_zero_of_mem_derived`,
  `Papers.arxiv_2302_11857.isLieTrace_bernsteinTrace`,
  `Papers.arxiv_2302_11857.eq_bernsteinTrace_of_isLieTrace`,
  `Papers.arxiv_2302_11857.existsUnique_lieTrace_apply_one`,
  `Papers.arxiv_2302_11857.bernsteinTrace_matrix_eq_trace`,
  `Papers.arxiv_2302_11857.finrank_supertraceSubmodule_queer_of_split_derived`,
  `Papers.arxiv_2302_11857.finrank_supertraceSubmodule_queer_matrix_via_split`,
  `Papers.arxiv_2302_11857.finrank_supertraceSubmodule_queerSuper_of_split_derived`,
  `Papers.arxiv_2302_11857.finrank_supertraceSubmodule_queer_matrixSuper_of_split_derived`.
- **Section 3.3: exact supertrace dimension formulas**:
  `Papers.arxiv_2302_11857.finrank_supertraceSubmodule_queer_eq_lieTrace`,
  `Papers.arxiv_2302_11857.oddSupertraceQueerSuperQuotEquiv`,
  `Papers.arxiv_2302_11857.finrank_supertraceSubmodule_queerSuper_eq_quot_add`.

## Source correspondence

- `main.tex` (`arXiv:2302.11857v1`):
  Section 3.2 (`\label{3.2}`, lines 274–275) and Section 3.3 (`\label{3.3}`, lines 276–278).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_11857

public section

open Superalgebra LieSuperalgebra

/-! ### Matrix and finrank helpers -/

section Helpers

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

end Helpers

/-! ### Section 3.2: (Super)algebras of "matrices of complex size" and Bernstein traces -/

section ComplexSizeMatrices

attribute [local instance] assocLieRing assocLieAlgebra queerLieSuperalgebra

private lemma isCompl_span_one {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {D : Submodule K A} (h1 : (1 : A) ∉ D) (hspan : (⊤ : Submodule K A) ≤ (K ∙ (1 : A)) ⊔ D) :
    IsCompl (K ∙ (1 : A)) D :=
  ⟨(Submodule.disjoint_span_singleton.mpr fun hc ↦ absurd hc h1).symm,
    codisjoint_iff.mpr (top_le_iff.mp hspan)⟩

private lemma traceLinearMap_isLieTrace (K α : Type*) [Field K] [Fintype α] :
    IsLieTrace K (Matrix α α K) (Matrix.traceLinearMap α K K) :=
  (isLieTrace_iff K _).mpr fun X Y ↦ by
    rw [Matrix.traceLinearMap_apply, Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm,
      sub_self]

private lemma lieDerived_proj_zero_le_lieDerived {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (𝒜 : ZMod 2 → Submodule K A) [GradedAlgebra 𝒜] :
    (LieAlgebra.derivedSeries K A 1 : Submodule K A).map (proj 𝒜 0) ≤
      (LieAlgebra.derivedSeries K A 1 : Submodule K A) := by
  rw [Submodule.map_le_iff_le_comap]
  intro z hz
  change proj 𝒜 0 z ∈ (LieAlgebra.derivedSeries K A 1 : Submodule K A)
  have hmem : ∀ a b : A,
      ⁅a, b⁆ ∈ Submodule.span K {x : A | ∃ u v : A, ⁅u, v⁆ = x} := fun a b ↦
    Submodule.subset_span ⟨a, b, rfl⟩
  have hL : (LieAlgebra.derivedSeries K A 1 : Submodule K A) ≤
      ((LieAlgebra.derivedSeries K A 1 : Submodule K A) ⊓ 𝒜 0) ⊔ 𝒜 1 := by
    conv_lhs => rw [LieAlgebra.coe_derivedSeries_one_eq]
    rw [Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩
    have hu0 := proj_mem 𝒜 0 u; have hu1 := proj_mem 𝒜 1 u
    have hv0 := proj_mem 𝒜 0 v; have hv1 := proj_mem 𝒜 1 v
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have heq : ⁅u, v⁆ =
        (⁅proj 𝒜 0 u, proj 𝒜 0 v⁆ + ⁅proj 𝒜 1 u, proj 𝒜 1 v⁆) +
        (⁅proj 𝒜 0 u, proj 𝒜 1 v⁆ + ⁅proj 𝒜 1 u, proj 𝒜 0 v⁆) := by
      conv_lhs => rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v]
      rw [add_lie, lie_add, lie_add]; abel
    have heven : ⁅proj 𝒜 0 u, proj 𝒜 0 v⁆ + ⁅proj 𝒜 1 u, proj 𝒜 1 v⁆ ∈ 𝒜 0 :=
      add_mem (by have h := case2LieAlgebra_bracket_mem 𝒜 hu0 hv0; rwa [zero_add] at h)
        (by have h := case2LieAlgebra_bracket_mem 𝒜 hu1 hv1; rwa [h11] at h)
    have hodd : ⁅proj 𝒜 0 u, proj 𝒜 1 v⁆ + ⁅proj 𝒜 1 u, proj 𝒜 0 v⁆ ∈ 𝒜 1 :=
      add_mem (by have h := case2LieAlgebra_bracket_mem 𝒜 hu0 hv1; rwa [zero_add] at h)
        (by have h := case2LieAlgebra_bracket_mem 𝒜 hu1 hv0; rwa [add_zero] at h)
    rw [heq]
    have hmem0 : ⁅proj 𝒜 0 u, proj 𝒜 0 v⁆ + ⁅proj 𝒜 1 u, proj 𝒜 1 v⁆ ∈
        (LieAlgebra.derivedSeries K A 1 : Submodule K A) := by
      rw [LieAlgebra.coe_derivedSeries_one_eq]; exact add_mem (hmem _ _) (hmem _ _)
    exact Submodule.add_mem_sup ⟨hmem0, heven⟩ hodd
  rcases Submodule.mem_sup.mp (hL hz) with ⟨b, ⟨hbL, hb0⟩, c, hc1, hbc⟩
  rw [← hbc, map_add, proj_of_mem_same 𝒜 hb0, proj_of_mem_ne 𝒜 hc1 (by decide), add_zero]
  exact hbL

/-- Given a decomposition `A = K · 1 ⊕ [A^L, A^L]` (`1 ∉ [A^L, A^L]`, `⊤ ≤ K ∙ 1 ⊔ [A^L, A^L]`),
the unique Lie trace `bernsteinTrace` on `A^L` taking the prescribed value `λ : K` on `1`,
constructed via the complement projection `K ∙ 1 ⊕ [A^L, A^L] →ₗ[K] K`. -/
noncomputable def bernsteinTrace (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (h1 : (1 : A) ∉ LieAlgebra.derivedSeries K A 1)
    (hspan : (⊤ : Submodule K A) ≤
      (K ∙ (1 : A)) ⊔ (LieAlgebra.derivedSeries K A 1 : Submodule K A))
    (lam : K) : A →ₗ[K] K :=
  have h1_ne : (1 : A) ≠ 0 := fun h ↦ h1 (by rw [h]; exact Submodule.zero_mem _)
  let φ1 : ↥(K ∙ (1 : A)) →ₗ[K] K :=
    (LinearEquiv.toSpanNonzeroSingleton K A (1 : A) h1_ne).symm.toLinearMap
  lam • (φ1.comp (Submodule.projectionOnto _ _ (isCompl_span_one h1 hspan)))

private lemma span_one_proj_one_eq_one {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {D : Submodule K A} (h1 : (1 : A) ∉ D) (hspan : (⊤ : Submodule K A) ≤ (K ∙ (1 : A)) ⊔ D) :
    let h1_ne : (1 : A) ≠ 0 := fun h ↦ h1 (by rw [h]; exact Submodule.zero_mem _)
    ((LinearEquiv.toSpanNonzeroSingleton K A (1 : A) h1_ne).symm.toLinearMap.comp
      (Submodule.projectionOnto _ _ (isCompl_span_one h1 hspan))) 1 = 1 := by
  intro h1_ne
  have hmem : (1 : A) ∈ K ∙ (1 : A) := Submodule.subset_span rfl
  simp only [LinearMap.comp_apply,
    Submodule.projectionOnto_apply_left (isCompl_span_one h1 hspan) ⟨1, hmem⟩]
  exact (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext (one_smul K (1 : A)).symm)

@[simp]
theorem bernsteinTrace_one (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (h1 : (1 : A) ∉ LieAlgebra.derivedSeries K A 1)
    (hspan : (⊤ : Submodule K A) ≤
      (K ∙ (1 : A)) ⊔ (LieAlgebra.derivedSeries K A 1 : Submodule K A))
    (lam : K) :
    bernsteinTrace K A h1 hspan lam 1 = lam := by
  dsimp only [bernsteinTrace]
  rw [LinearMap.smul_apply, smul_eq_mul, span_one_proj_one_eq_one h1 hspan, mul_one]

/-- `bernsteinTrace` vanishes on the first derived Lie subalgebra `[A^L, A^L]`. -/
theorem bernsteinTrace_eq_zero_of_mem_derived (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (h1 : (1 : A) ∉ LieAlgebra.derivedSeries K A 1)
    (hspan : (⊤ : Submodule K A) ≤
      (K ∙ (1 : A)) ⊔ (LieAlgebra.derivedSeries K A 1 : Submodule K A))
    (lam : K) {x : A} (hx : x ∈ LieAlgebra.derivedSeries K A 1) :
    bernsteinTrace K A h1 hspan lam x = 0 := by
  dsimp only [bernsteinTrace]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul,
    Submodule.projectionOnto_apply_right (isCompl_span_one h1 hspan) ⟨x, hx⟩, map_zero, mul_zero]

/-- `bernsteinTrace K A h1 hspan lam` is a Lie trace on `A^L`. -/
theorem isLieTrace_bernsteinTrace (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (h1 : (1 : A) ∉ LieAlgebra.derivedSeries K A 1)
    (hspan : (⊤ : Submodule K A) ≤
      (K ∙ (1 : A)) ⊔ (LieAlgebra.derivedSeries K A 1 : Submodule K A))
    (lam : K) :
    IsLieTrace K A (bernsteinTrace K A h1 hspan lam) :=
  (isLieTrace_iff_derivedSeries_le K A _).mpr fun _ hx ↦
    bernsteinTrace_eq_zero_of_mem_derived K A h1 hspan lam hx

/-- Any Lie trace `τ` on `A^L` (`A = K · 1 ⊕ [A^L, A^L]`) equals `bernsteinTrace ... (τ 1)`. -/
theorem eq_bernsteinTrace_of_isLieTrace {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (h1 : (1 : A) ∉ LieAlgebra.derivedSeries K A 1)
    (hspan : (⊤ : Submodule K A) ≤
      (K ∙ (1 : A)) ⊔ (LieAlgebra.derivedSeries K A 1 : Submodule K A))
    {τ : A →ₗ[K] K} (hτ : IsLieTrace K A τ) :
    τ = bernsteinTrace K A h1 hspan (τ 1) := by
  ext x
  rcases Submodule.mem_sup.mp (hspan (Submodule.mem_top : x ∈ ⊤)) with ⟨u, hu, v, hv, huv⟩
  rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
  have hτv : τ v = 0 := LinearMap.mem_ker.mp ((isLieTrace_iff_derivedSeries_le K A τ).mp hτ hv)
  rw [← huv]
  simp only [map_add, map_smul, smul_eq_mul, hτv,
    bernsteinTrace_eq_zero_of_mem_derived K A h1 hspan (τ 1) hv, bernsteinTrace_one, add_zero]

/-- Section 3.2: whenever `A = K · 1 ⊕ [A^L, A^L]`, for every `λ : K` there is
a unique Lie trace `τ` on `A^L` with `τ 1 = λ` (`bernsteinTrace K A h1 hspan λ`). -/
theorem existsUnique_lieTrace_apply_one (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (h1 : (1 : A) ∉ LieAlgebra.derivedSeries K A 1)
    (hspan : (⊤ : Submodule K A) ≤
      (K ∙ (1 : A)) ⊔ (LieAlgebra.derivedSeries K A 1 : Submodule K A))
    (lam : K) :
    ∃! τ : A →ₗ[K] K, IsLieTrace K A τ ∧ τ 1 = lam :=
  ⟨bernsteinTrace K A h1 hspan lam,
    ⟨isLieTrace_bernsteinTrace K A h1 hspan lam, bernsteinTrace_one K A h1 hspan lam⟩,
    fun _ ⟨hτ, hτ1⟩ ↦ (eq_bernsteinTrace_of_isLieTrace h1 hspan hτ).trans (hτ1 ▸ rfl)⟩

private lemma matrix_trace_zero_mem_derived {K α : Type*} [Field K] [Fintype α]
    (i₀ : α) {D : Matrix α α K} (hD : Matrix.trace D = 0) :
    D ∈ (LieAlgebra.derivedSeries K (Matrix α α K) 1 : Submodule K _) := by
  classical
  have hcomm : ∀ {i j : α}, i ≠ j →
      Matrix.single i j (1 : K) ∈ (LieAlgebra.derivedSeries K (Matrix α α K) 1 : Submodule K _) :=
    fun {i j} hij ↦ by
      rw [← single_diag_comm_single (R := K) hij, ← Ring.lie_def,
        LieAlgebra.coe_derivedSeries_one_eq]
      exact Submodule.subset_span ⟨_, _, rfl⟩
  have hdiag : ∀ i : α, Matrix.single i i (1 : K) - Matrix.single i₀ i₀ (1 : K) ∈
      (LieAlgebra.derivedSeries K (Matrix α α K) 1 : Submodule K _) := fun i ↦ by
    rw [← single_comm_swap (R := K) i i₀, ← Ring.lie_def, LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨_, _, rfl⟩
  have hD_eq : D = ∑ i : α, ∑ j : α, (if i = j then (0 : K) else D i j) • Matrix.single i j 1 +
      ∑ i : α, D i i • (Matrix.single i i 1 - Matrix.single i₀ i₀ 1) := by
    have htr : ∑ i : α, D i i = 0 := hD
    have h1 : ∑ i : α, ∑ j : α, (if i = j then (0 : K) else D i j) • Matrix.single i j (1 : K) =
        D - ∑ i : α, D i i • Matrix.single i i (1 : K) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul]
      have hterm : ∀ i j : α,
          (if i = j then (0 : K) else D i j) * (if i = a ∧ j = b then (1 : K) else 0) =
            if i = a ∧ j = b then (if i = j then 0 else D i j) else 0 := by
        intro i j; by_cases hij : i = j <;> by_cases hab : i = a ∧ j = b <;> simp [hij, hab]
      simp_rw [hterm]
      rw [Finset.sum_eq_single a (fun i _ hia ↦ Finset.sum_eq_zero fun j _ ↦ by
            simp [hia]) (fun ha ↦ absurd (Finset.mem_univ a) ha),
        Finset.sum_eq_single b (fun j _ hjb ↦ by simp [hjb])
          (fun hb ↦ absurd (Finset.mem_univ b) hb),
        Finset.sum_eq_single a (fun i _ hia ↦ by simp [hia])
          (fun ha ↦ absurd (Finset.mem_univ a) ha)]
      by_cases hab : a = b <;> simp [hab]
    have h2 : ∑ i : α, D i i • (Matrix.single i i (1 : K) - Matrix.single i₀ i₀ 1) =
        ∑ i : α, D i i • Matrix.single i i 1 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, htr, zero_smul, sub_zero]
    rw [h1, h2, sub_add_cancel]
  rw [hD_eq]
  refine add_mem (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_)
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hdiag i))
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]; exact Submodule.smul_mem _ _ (hcomm hij)

private lemma matrix_sub_trace_smul_mem_derived {K α : Type*} [Field K] [Fintype α]
    [DecidableEq α] [Nonempty α] (hcard0 : (Fintype.card α : K) ≠ 0) (M : Matrix α α K) :
    M - ((Fintype.card α : K)⁻¹ * Matrix.trace M) • (1 : Matrix α α K) ∈
      (LieAlgebra.derivedSeries K (Matrix α α K) 1 : Submodule K _) := by
  obtain ⟨i₀⟩ := ‹Nonempty α›
  have htr : Matrix.trace (M - ((Fintype.card α : K)⁻¹ * Matrix.trace M) •
      (1 : Matrix α α K)) = 0 := by
    simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one]
    rw [mul_comm _ M.trace, mul_assoc, inv_mul_cancel₀ hcard0, mul_one, sub_self]
  exact matrix_trace_zero_mem_derived i₀ htr

/-- On `Mat(|n|, K)` (`[CharZero K]`, `n : ℤ`, `n ≠ 0`), `Matrix.trace 1 = (|n| : K)`, and
`Matrix.traceLinearMap` equals `bernsteinTrace` evaluated at `λ = (n.natAbs : K)`. -/
theorem bernsteinTrace_matrix_eq_trace (K : Type*) [Field K] [CharZero K] (n : ℤ) (hn : n ≠ 0) :
    let m := n.natAbs
    ∃ (h1 : (1 : Matrix (Fin m) (Fin m) K) ∉ LieAlgebra.derivedSeries K _ 1),
      ∃ (hspan : (⊤ : Submodule K (Matrix (Fin m) (Fin m) K)) ≤
          (K ∙ (1 : Matrix (Fin m) (Fin m) K)) ⊔
            (LieAlgebra.derivedSeries K (Matrix (Fin m) (Fin m) K) 1 : Submodule K _)),
        Matrix.trace (1 : Matrix (Fin m) (Fin m) K) = (m : K) ∧
        Matrix.traceLinearMap (Fin m) K K =
          bernsteinTrace K (Matrix (Fin m) (Fin m) K) h1 hspan (m : K) := by
  intro m
  have hm : 1 ≤ m := Int.natAbs_pos.mpr hn
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h1 : (1 : Matrix (Fin m) (Fin m) K) ∉
      LieAlgebra.derivedSeries K (Matrix (Fin m) (Fin m) K) 1 := by
    intro hmem
    have htr : Matrix.traceLinearMap (Fin m) K K (1 : Matrix (Fin m) (Fin m) K) = 0 :=
      (isLieTrace_iff_derivedSeries_le K _ _).mp (traceLinearMap_isLieTrace K (Fin m)) hmem
    simp only [Matrix.traceLinearMap_apply, Matrix.trace_one, Fintype.card_fin] at htr
    exact absurd (Nat.cast_eq_zero.mp htr) (Nat.ne_of_gt hm)
  have hspan : (⊤ : Submodule K (Matrix (Fin m) (Fin m) K)) ≤
      (K ∙ (1 : Matrix (Fin m) (Fin m) K)) ⊔
        (LieAlgebra.derivedSeries K (Matrix (Fin m) (Fin m) K) 1 : Submodule K _) := by
    intro X _
    have hD := matrix_sub_trace_smul_mem_derived (by simpa using hm0) X
    rw [Fintype.card_fin] at hD
    rw [← show ((m : K)⁻¹ * X.trace) • (1 : Matrix (Fin m) (Fin m) K) +
        (X - ((m : K)⁻¹ * X.trace) • 1) = X by abel]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) hD
  refine ⟨h1, hspan, by simp [Matrix.trace_one, m],
    (eq_bernsteinTrace_of_isLieTrace h1 hspan (traceLinearMap_isLieTrace K (Fin m))).trans ?_⟩
  simp [Matrix.traceLinearMap_apply, Matrix.trace_one, m]

/-- Section 3.2, Case 1 queerification: for any unital `K`-algebra `A` with
`(2 : K) ≠ 0` and `A = K · 1 ⊕ [A^L, A^L]`, there are `0` nonzero even supertraces on `q(A)` and
a `1`-dimensional space of odd supertraces (spanned by `⟨X, Y⟩ ↦ bernsteinTrace ... 1 Y`),
so `finrank K (supertraceSubmodule (queerGrading K A)) = 1`. -/
theorem finrank_supertraceSubmodule_queer_of_split_derived (K A : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) [Ring A] [Algebra K A]
    (h1 : (1 : A) ∉ LieAlgebra.derivedSeries K A 1)
    (hspan : (⊤ : Submodule K A) ≤
      (K ∙ (1 : A)) ⊔ (LieAlgebra.derivedSeries K A 1 : Submodule K A)) :
    evenSupertraceSubmodule (queerGrading K A) = ⊥ ∧
    Module.finrank K (oddSupertraceSubmodule (queerGrading K A)) = 1 ∧
    Module.finrank K (supertraceSubmodule (queerGrading K A)) = 1 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  have hev : evenSupertraceSubmodule (queerGrading K A) = ⊥ :=
    evenSupertraceSubmodule_queer_eq_bot_of_invertible_two K A
  let b := bernsteinTrace K A h1 hspan 1
  have hb_ne : b ≠ 0 := fun h ↦ by
    have hv := LinearMap.congr_fun h 1
    rw [LinearMap.zero_apply] at hv
    exact one_ne_zero ((bernsteinTrace_one K A h1 hspan 1).symm.trans hv)
  have hspan_lie : lieTraceSubmodule K A = K ∙ b := by
    refine le_antisymm (fun τ hτ ↦ Submodule.mem_span_singleton.mpr ⟨τ 1, ?_⟩)
        (by rw [Submodule.span_singleton_le_iff_mem]
            exact isLieTrace_bernsteinTrace K A h1 hspan 1)
    symm; refine (eq_bernsteinTrace_of_isLieTrace h1 hspan hτ).trans (LinearMap.ext fun x ↦ ?_)
    rcases Submodule.mem_sup.mp (hspan (Submodule.mem_top : x ∈ ⊤)) with ⟨u, hu, v, hv, huv⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rw [← huv]
    simp only [map_add, map_smul, smul_eq_mul, LinearMap.smul_apply,
      bernsteinTrace_eq_zero_of_mem_derived K A h1 hspan _ hv, bernsteinTrace_one, add_zero, b]
    ring
  have hodd : Module.finrank K (oddSupertraceSubmodule (queerGrading K A)) = 1 := by
    rw [finrank_oddSupertraceSubmodule_queer_eq K A, hspan_lie, finrank_span_singleton hb_ne]
  exact ⟨hev, hodd, (finrank_supertrace_eq_odd_of_even_bot (queerGrading K A) hev).trans hodd⟩

/-- Non-vacuous Case 1 complex-size instantiation on `Mat_n(K)` (`[Field K]`, `[CharZero K]`,
`1 ≤ n`). -/
theorem finrank_supertraceSubmodule_queer_matrix_via_split (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    evenSupertraceSubmodule (queerGrading K (Matrix (Fin n) (Fin n) K)) = ⊥ ∧
    Module.finrank K (oddSupertraceSubmodule (queerGrading K (Matrix (Fin n) (Fin n) K))) = 1 ∧
    Module.finrank K (supertraceSubmodule (queerGrading K (Matrix (Fin n) (Fin n) K))) = 1 := by
  obtain ⟨h1, hspan, _, _⟩ := bernsteinTrace_matrix_eq_trace K (n : ℤ)
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn))
  simpa using finrank_supertraceSubmodule_queer_of_split_derived K (Matrix (Fin n) (Fin n) K)
    two_ne_zero h1 hspan

/-- Section 3.2, Case 3 superalgebra analog: if a unital associative
`K`-superalgebra `(A, 𝒜)` (`(2 : K) ≠ 0`) satisfies `𝒜 1 ≤ [A^S, A^S]` (no nonzero odd
supertrace on `A^S`) and `𝒜 0 = K · 1 ⊕ proj 𝒜 0 [A^L, A^L]`, then `q(A)` has `0` nonzero even
supertraces and a `1`-dimensional space of odd supertraces. -/
theorem finrank_supertraceSubmodule_queerSuper_of_split_derived (K A : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) [Ring A] [Algebra K A] (𝒜 : ZMod 2 → Submodule K A) [GradedAlgebra 𝒜]
    (h1_odd : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; 𝒜 1 ≤ LieSuperalgebra.derivedSubmodule 𝒜)
    (h1_not : (1 : A) ∉ (LieAlgebra.derivedSeries K A 1 : Submodule K A).map (proj 𝒜 0))
    (h0_span : 𝒜 0 ≤
      (K ∙ (1 : A)) ⊔ (LieAlgebra.derivedSeries K A 1 : Submodule K A).map (proj 𝒜 0)) :
    let _ := queerSuperLieSuperalgebra 𝒜
    evenSupertraceSubmodule (queerSuperGrading 𝒜) = ⊥ ∧
    Module.finrank K (oddSupertraceSubmodule (queerSuperGrading 𝒜)) = 1 ∧
    Module.finrank K (supertraceSubmodule (queerSuperGrading 𝒜)) = 1 := by
  classical
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  let _ := queerSuperLieSuperalgebra 𝒜
  have hev : evenSupertraceSubmodule (queerSuperGrading 𝒜) = ⊥ :=
    evenSupertraceSubmodule_queerSuper_eq_bot_of_invertible_two 𝒜
  let D₀ : Submodule K A := (LieAlgebra.derivedSeries K A 1 : Submodule K A).map (proj 𝒜 0)
  have hD₀_sub_lie : D₀ ≤ (LieAlgebra.derivedSeries K A 1 : Submodule K A) :=
    lieDerived_proj_zero_le_lieDerived 𝒜
  have hspan_all : (⊤ : Submodule K A) ≤ (K ∙ (1 : A)) ⊔ (D₀ ⊔ 𝒜 1) := fun z _ ↦ by
    rw [← proj_zero_add_proj_one 𝒜 z]
    rcases Submodule.mem_sup.mp (h0_span (proj_mem 𝒜 0 z)) with ⟨u, hu, v, hv, huv⟩
    rw [← huv, add_assoc]
    exact Submodule.add_mem_sup hu (Submodule.add_mem_sup hv (proj_mem 𝒜 1 z))
  have h1_not_D1 : (1 : A) ∉ D₀ ⊔ 𝒜 1 := fun hm ↦ by
    rcases Submodule.mem_sup.mp hm with ⟨d, hd, a, ha, hda⟩
    have hd0 : d ∈ 𝒜 0 := by rcases Submodule.mem_map.mp hd with ⟨_, _, rfl⟩; exact proj_mem 𝒜 0 _
    have hsub : (1 : A) - d ∈ 𝒜 0 ⊓ 𝒜 1 :=
      ⟨sub_mem SetLike.GradedOne.one_mem hd0, (sub_eq_iff_eq_add'.mpr hda.symm) ▸ ha⟩
    have h1d : (1 : A) - d = 0 := (Submodule.mem_bot K).mp (Superalgebra.inf_eq_bot 𝒜 ▸ hsub)
    exact h1_not (sub_eq_zero.mp h1d ▸ hd)
  have h1_ne : (1 : A) ≠ 0 := fun h ↦ h1_not (by rw [h]; exact Submodule.zero_mem _)
  have hcompl := isCompl_span_one h1_not_D1 hspan_all
  let τ : A →ₗ[K] K :=
    (LinearEquiv.toSpanNonzeroSingleton K A (1 : A) h1_ne).symm.toLinearMap.comp
      (Submodule.projectionOnto _ _ hcompl)
  have hτ_one : τ 1 = 1 := span_one_proj_one_eq_one h1_not_D1 hspan_all
  have hτ_ker : D₀ ⊔ 𝒜 1 ≤ LinearMap.ker τ := fun z hz ↦ by
    simp only [LinearMap.mem_ker, τ, LinearMap.comp_apply,
      Submodule.projectionOnto_apply_right hcompl ⟨z, hz⟩, map_zero]
  have hτ_even : IsEvenGradedLieTrace 𝒜 τ := by
    refine ⟨(isLieTrace_iff_derivedSeries_le K A τ).mpr fun z hz ↦ ?_,
      fun a ha ↦ hτ_ker (Submodule.mem_sup_right ha)⟩
    rw [LinearMap.mem_ker, ← proj_zero_add_proj_one 𝒜 z, map_add,
      hτ_ker (Submodule.mem_sup_left ⟨z, hz, rfl⟩),
      hτ_ker (Submodule.mem_sup_right (proj_mem 𝒜 1 z)), add_zero]
  let Q₀ : oddSupertraceSubmodule (queerSuperGrading 𝒜) :=
    ⟨τ.comp (queerSndLinearMap K A), isOddSupertrace_queerSnd_of_trace 𝒜 τ (fun x y ↦ by
      have htr := (isLieTrace_iff K A).mp hτ_even.1 x y
      rw [Ring.lie_def, map_sub] at htr; exact sub_eq_zero.mp htr) hτ_even.2⟩
  have hQ₀_ne : Q₀ ≠ 0 := fun h ↦ by
    have hv : (Q₀ : QueerAssoc A →ₗ[K] K) (queerPi (1 : A)) = 0 := by rw [h]; rfl
    simp [Q₀, hτ_one] at hv
  have hodd_span :
      Submodule.span K ({Q₀} : Set (oddSupertraceSubmodule (queerSuperGrading 𝒜))) = ⊤ := by
    refine eq_top_iff.mpr fun ⟨T, hT⟩ _ ↦ Submodule.mem_span_singleton.mpr ?_
    let pair := oddSupertraceQueerSuperEquiv 𝒜 ⟨T, hT⟩
    have hp1_zero : pair.1.1 = 0 := by
      ext x
      rw [← proj_zero_add_proj_one 𝒜 x, map_add, LinearMap.zero_apply,
        pair.1.2.2 _ (proj_mem 𝒜 0 x),
        (isSupertrace_iff_derivedSubmodule_le 𝒜 pair.1.1).mp pair.1.2.1 (h1_odd (proj_mem 𝒜 1 x)),
        add_zero]
    have hp2_eq : pair.2.1 = (pair.2.1 1) • τ := by
      ext x
      rw [← proj_zero_add_proj_one 𝒜 x, map_add, LinearMap.smul_apply, map_add,
        pair.2.2.2 _ (proj_mem 𝒜 1 x), hτ_ker (Submodule.mem_sup_right (proj_mem 𝒜 1 x)),
        add_zero, add_zero]
      rcases Submodule.mem_sup.mp (h0_span (proj_mem 𝒜 0 x)) with ⟨u, hu, v, hv, huv⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      rw [← huv, map_add, map_add, map_smul, map_smul,
        hτ_ker (Submodule.mem_sup_left hv), hτ_one,
        (isLieTrace_iff_derivedSeries_le K A pair.2.1).mp pair.2.2.1 (hD₀_sub_lie hv),
        add_zero, add_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    refine ⟨pair.2.1 1, Subtype.ext <| LinearMap.ext fun z ↦ ?_⟩
    have hz := LinearMap.congr_fun
      (congrArg Subtype.val ((oddSupertraceQueerSuperEquiv 𝒜).left_inv ⟨T, hT⟩)) z
    change (pair.1.1.comp (queerFstLinearMap K A) + pair.2.1.comp (queerSndLinearMap K A)) z =
      T z at hz
    have hTval : T z = pair.1.1 z.fst + pair.2.1 z.snd := by simpa using hz.symm
    conv_rhs => rw [hTval, hp1_zero, LinearMap.zero_apply, zero_add, hp2_eq]
    rfl
  have hodd : Module.finrank K (oddSupertraceSubmodule (queerSuperGrading 𝒜)) = 1 :=
    finrank_eq_one_of_span_singleton Q₀ hQ₀_ne hodd_span
  exact ⟨hev, hodd, (finrank_supertrace_eq_odd_of_even_bot (queerSuperGrading 𝒜) hev).trans hodd⟩

/-- Non-vacuous Case 3 instantiation of `finrank_supertraceSubmodule_queerSuper_of_split_derived`
on `Mat(p | q)` (`1 ≤ p + q`, `[CharZero K]`). -/
theorem finrank_supertraceSubmodule_queer_matrixSuper_of_split_derived (K : Type*) [Field K]
    [CharZero K] {p q : ℕ} (hpq : 1 ≤ p + q) :
    let _ := queerSuperLieSuperalgebra (matrixSuperGrading K p q)
    evenSupertraceSubmodule (queerSuperGrading (matrixSuperGrading K p q)) = ⊥ ∧
    Module.finrank K (oddSupertraceSubmodule (queerSuperGrading (matrixSuperGrading K p q))) = 1 ∧
    Module.finrank K (supertraceSubmodule (queerSuperGrading (matrixSuperGrading K p q))) = 1 := by
  let 𝒜 := matrixSuperGrading K p q
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  have h1_odd : 𝒜 1 ≤ LieSuperalgebra.derivedSubmodule 𝒜 := fun M hM ↦ by
    have hE10 := fromBlocks_one_mem_matrixSuper (R := K) (p := p) (q := q)
    have hkill : ∀ (u v : Fin p ⊕ Fin q), matrixBlockParity u v = 1 →
        Matrix.single u v (1 : K) ∈ LieSuperalgebra.derivedSubmodule 𝒜 := fun u v huv ↦ by
      have hm : Matrix.single u v (1 : K) ∈ 𝒜 1 := huv ▸ single_mem_matrixSuperGrading u v
      have hsc := LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hE10 hm
      rw [supercommutator_def, koszulSign_zero_left, one_smul] at hsc
      rcases u with i | i <;> rcases v with j | j
      · simp at huv
      · rw [← fromBlocks_one_comm_inl_inr i j, ← hsc]
        exact LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 _ _
      · rw [← neg_neg (Matrix.single (Sum.inr i) (Sum.inl j) (1 : K)),
          ← fromBlocks_one_comm_inr_inl i j, ← hsc]
        exact neg_mem (LieSuperalgebra.bracket_mem_derivedSubmodule 𝒜 _ _)
      · simp at huv
    rw [matrix_sum_eq_sum_single M]
    refine Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun v _ ↦ ?_
    by_cases huv : matrixBlockParity u v = 1
    · exact Submodule.smul_mem _ _ (hkill u v huv)
    · simp [hM u v huv]
  have h1_not : (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) K) ∉
      (LieAlgebra.derivedSeries K (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) K) 1 :
        Submodule K _).map (proj 𝒜 0) := by
    rintro ⟨w, hwL, hpw⟩
    have htr0 : Matrix.trace w = 0 :=
      (isLieTrace_iff_derivedSeries_le K _ (Matrix.traceLinearMap (Fin p ⊕ Fin q) K K)).mp
        (traceLinearMap_isLieTrace K (Fin p ⊕ Fin q)) hwL
    have htr1 : Matrix.trace (proj 𝒜 1 w) = 0 := by
      rw [Matrix.trace]; exact Finset.sum_eq_zero fun i _ ↦ (proj_mem 𝒜 1 w) i i (by simp)
    have hdecomp := proj_zero_add_proj_one 𝒜 w
    rw [hpw] at hdecomp
    rw [← hdecomp, Matrix.trace_add, htr1, add_zero, Matrix.trace_one, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin] at htr0
    have hcard : p + q = 0 := Nat.cast_eq_zero.mp htr0
    omega
  have h0_span : 𝒜 0 ≤ (K ∙ (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) K)) ⊔
      (LieAlgebra.derivedSeries K (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) K) 1 :
        Submodule K _).map (proj 𝒜 0) := fun M hM ↦ by
    have _ : Nonempty (Fin p ⊕ Fin q) := nonempty_sum_fin_of_le hpq
    have hcard0 : (Fintype.card (Fin p ⊕ Fin q) : K) ≠ 0 := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr (by omega)
    let c : K := (Fintype.card (Fin p ⊕ Fin q) : K)⁻¹ * Matrix.trace M
    let D := M - c • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) K)
    have hD0 : D ∈ 𝒜 0 := sub_mem hM (Submodule.smul_mem _ c SetLike.GradedOne.one_mem)
    have hDL : D ∈ (LieAlgebra.derivedSeries K (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) K) 1 :
        Submodule K _) := matrix_sub_trace_smul_mem_derived hcard0 M
    rw [← show c • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) K) + D = M by simp [D]]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ c (Submodule.subset_span rfl))
      ⟨D, hDL, proj_of_mem_same 𝒜 hD0⟩
  exact finrank_supertraceSubmodule_queerSuper_of_split_derived K _ two_ne_zero 𝒜
    h1_odd h1_not h0_span

end ComplexSizeMatrices

/-! ### Section 3.3: Supertrace dimension transfer for queerifications -/

section Section33

attribute [local instance] assocLieRing assocLieAlgebra LieSuperalgebra.ofGradedAlgebra
  queerLieSuperalgebra queerSuperLieSuperalgebra

/-- Section 3.3, Case 1: for any unital associative `K`-algebra `A`
(`(2 : K) ≠ 0`), there are no even supertraces on `q(A)` (`evenSupertraceSubmodule = ⊥`), and the
total supertrace dimension equals the odd supertrace dimension and the Lie trace dimension on
`A^L`. -/
theorem finrank_supertraceSubmodule_queer_eq_lieTrace (K A : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    [Ring A] [Algebra K A] :
    evenSupertraceSubmodule (queerGrading K A) = ⊥ ∧
    Module.finrank K (supertraceSubmodule (queerGrading K A)) =
      Module.finrank K (oddSupertraceSubmodule (queerGrading K A)) ∧
    Module.finrank K (oddSupertraceSubmodule (queerGrading K A)) =
      Module.finrank K (lieTraceSubmodule K A) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  have hev : evenSupertraceSubmodule (queerGrading K A) = ⊥ :=
    evenSupertraceSubmodule_queer_eq_bot_of_invertible_two K A
  exact ⟨hev, finrank_supertrace_eq_odd_of_even_bot (queerGrading K A) hev,
    finrank_oddSupertraceSubmodule_queer_eq K A⟩

/-- Canonical `K`-linear equivalence identifying odd supertraces on the Case 3 queerification
`q(A)` of a unital associative `K`-superalgebra `(A, 𝒜)` with pairs of linear functionals on
`𝒜 1 ⧸ (derivedSubmodule 𝒜).comap (𝒜 1).subtype` and `𝒜 0 ⧸ proj_0([A^L, A^L])`. -/
def oddSupertraceQueerSuperQuotEquiv {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (𝒜 : ZMod 2 → Submodule K A) [GradedAlgebra 𝒜] :
    oddSupertraceSubmodule (queerSuperGrading 𝒜) ≃ₗ[K]
      ((↥(𝒜 1) ⧸ (LieSuperalgebra.derivedSubmodule 𝒜).comap (𝒜 1).subtype) →ₗ[K] K) ×
      ((↥(𝒜 0) ⧸
        ((LieAlgebra.derivedSeries K A 1 : Submodule K A).map (proj 𝒜 0)).comap
          (𝒜 0).subtype) →ₗ[K] K) :=
  let D1 : Submodule K ↥(𝒜 1) := (LieSuperalgebra.derivedSubmodule 𝒜).comap (𝒜 1).subtype
  let D0 : Submodule K ↥(𝒜 0) :=
    ((LieAlgebra.derivedSeries K A 1 : Submodule K A).map (proj 𝒜 0)).comap (𝒜 0).subtype
  have hpart1 : {τ₀ : A →ₗ[K] K // IsOddSupertrace 𝒜 τ₀} ≃ₗ[K] ((↥(𝒜 1) ⧸ D1) →ₗ[K] K) :=
    { toFun := fun τ₀ ↦ D1.liftQ (τ₀.1.comp (𝒜 1).subtype) fun _ hda ↦
        (isSupertrace_iff_derivedSubmodule_le 𝒜 τ₀.1).mp τ₀.2.1 hda
      invFun := fun φ ↦
        ⟨(φ.comp D1.mkQ).comp ((proj 𝒜 1).codRestrict (𝒜 1) (proj_mem 𝒜 1)),
          (isOddSupertrace_iff 𝒜).mpr
            ⟨(isSupertrace_iff_derivedSubmodule_le 𝒜 _).mpr fun z hz ↦ by
              have hz1 : (⟨proj 𝒜 1 z, proj_mem 𝒜 1 z⟩ : ↥(𝒜 1)) ∈ D1 :=
                LieSuperalgebra.isGradedSubmodule_derivedSubmodule 𝒜 1 z hz
              change φ (D1.mkQ ⟨proj 𝒜 1 z, proj_mem 𝒜 1 z⟩) = 0
              rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero D1).mpr hz1, map_zero],
            fun x hx ↦ by
              have hz0 : (⟨proj 𝒜 1 x, proj_mem 𝒜 1 x⟩ : ↥(𝒜 1)) = 0 :=
                Subtype.ext (proj_of_mem_ne 𝒜 hx (by decide))
              change φ (D1.mkQ ⟨proj 𝒜 1 x, proj_mem 𝒜 1 x⟩) = 0
              simp [hz0]⟩⟩
      left_inv := fun τ₀ ↦ Subtype.ext <| LinearMap.ext fun z ↦ by
        change τ₀.1 (proj 𝒜 1 z) = τ₀.1 z
        conv_rhs => rw [← proj_zero_add_proj_one 𝒜 z, map_add,
          τ₀.2.2 _ (proj_mem 𝒜 0 z), zero_add]
      right_inv := fun φ ↦ LinearMap.ext fun q ↦ Submodule.Quotient.induction_on D1 q fun ⟨a, ha⟩ ↦
        congrArg (fun x ↦ φ (D1.mkQ x)) (Subtype.ext (proj_of_mem_same 𝒜 ha))
      map_add' := fun _ _ ↦ LinearMap.ext fun q ↦ Submodule.Quotient.induction_on D1 q fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun q ↦
        Submodule.Quotient.induction_on D1 q fun _ ↦ rfl }
  have hpart2 : {τ₁ : A →ₗ[K] K // IsEvenGradedLieTrace 𝒜 τ₁} ≃ₗ[K] ((↥(𝒜 0) ⧸ D0) →ₗ[K] K) :=
    { toFun := fun τ₁ ↦ D0.liftQ (τ₁.1.comp (𝒜 0).subtype) fun ⟨x, _⟩ hdx ↦ by
        rcases Submodule.mem_map.mp hdx with ⟨w, hwL, hpw⟩
        have hτw : τ₁.1 w = 0 := (isLieTrace_iff_derivedSeries_le K A τ₁.1).mp τ₁.2.1 hwL
        rw [← proj_zero_add_proj_one 𝒜 w, map_add, τ₁.2.2 _ (proj_mem 𝒜 1 w), add_zero] at hτw
        dsimp only [Submodule.coe_subtype] at hpw
        change τ₁.1 x = 0; rw [← hpw]; exact hτw
      invFun := fun ψ ↦
        ⟨(ψ.comp D0.mkQ).comp ((proj 𝒜 0).codRestrict (𝒜 0) (proj_mem 𝒜 0)),
          (isEvenGradedLieTrace_iff 𝒜).mpr
            ⟨(isLieTrace_iff_derivedSeries_le K A _).mpr fun z hz ↦ by
              have hz0 : (⟨proj 𝒜 0 z, proj_mem 𝒜 0 z⟩ : ↥(𝒜 0)) ∈ D0 := ⟨z, hz, rfl⟩
              change ψ (D0.mkQ ⟨proj 𝒜 0 z, proj_mem 𝒜 0 z⟩) = 0
              rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero D0).mpr hz0, map_zero],
            fun a ha ↦ by
              have hz0 : (⟨proj 𝒜 0 a, proj_mem 𝒜 0 a⟩ : ↥(𝒜 0)) = 0 :=
                Subtype.ext (proj_of_mem_ne 𝒜 ha (by decide))
              change ψ (D0.mkQ ⟨proj 𝒜 0 a, proj_mem 𝒜 0 a⟩) = 0
              simp [hz0]⟩⟩
      left_inv := fun τ₁ ↦ Subtype.ext <| LinearMap.ext fun z ↦ by
        change τ₁.1 (proj 𝒜 0 z) = τ₁.1 z
        conv_rhs => rw [← proj_zero_add_proj_one 𝒜 z, map_add,
          τ₁.2.2 _ (proj_mem 𝒜 1 z), add_zero]
      right_inv := fun ψ ↦ LinearMap.ext fun q ↦ Submodule.Quotient.induction_on D0 q fun ⟨x, hx⟩ ↦
        congrArg (fun y ↦ ψ (D0.mkQ y)) (Subtype.ext (proj_of_mem_same 𝒜 hx))
      map_add' := fun _ _ ↦ LinearMap.ext fun q ↦ Submodule.Quotient.induction_on D0 q fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun q ↦
        Submodule.Quotient.induction_on D0 q fun _ ↦ rfl }
  (oddSupertraceQueerSuperEquiv 𝒜).trans (LinearEquiv.prodCongr hpart1 hpart2)

/-- Section 3.3, Case 3: for any unital associative `K`-superalgebra `(A, 𝒜)` with
`(2 : K) ≠ 0`, `evenSupertraceSubmodule (queerSuperGrading 𝒜) = ⊥`; when the quotients
`𝒜 1 ⧸ (derivedSubmodule 𝒜).comap (𝒜 1).subtype` and `𝒜 0 ⧸ (proj_0 [A^L, A^L])` are
finite-dimensional, the supertrace dimension equals the sum of their dimensions. -/
theorem finrank_supertraceSubmodule_queerSuper_eq_quot_add (K A : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) [Ring A] [Algebra K A] (𝒜 : ZMod 2 → Submodule K A) [GradedAlgebra 𝒜]
    [FiniteDimensional K (↥(𝒜 1) ⧸ (LieSuperalgebra.derivedSubmodule 𝒜).comap (𝒜 1).subtype)]
    [FiniteDimensional K
      (↥(𝒜 0) ⧸ ((LieAlgebra.derivedSeries K A 1 : Submodule K A).map (proj 𝒜 0)).comap
        (𝒜 0).subtype)] :
    let _ := queerSuperLieSuperalgebra 𝒜
    evenSupertraceSubmodule (queerSuperGrading 𝒜) = ⊥ ∧
    Module.finrank K (supertraceSubmodule (queerSuperGrading 𝒜)) =
      Module.finrank K
        (↥(𝒜 1) ⧸ (LieSuperalgebra.derivedSubmodule 𝒜).comap (𝒜 1).subtype) +
      Module.finrank K
        (↥(𝒜 0) ⧸ ((LieAlgebra.derivedSeries K A 1 : Submodule K A).map (proj 𝒜 0)).comap
          (𝒜 0).subtype) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ := queerSuperLieSuperalgebra 𝒜
  have hev : evenSupertraceSubmodule (queerSuperGrading 𝒜) = ⊥ :=
    evenSupertraceSubmodule_queerSuper_eq_bot_of_invertible_two 𝒜
  have _ : Module.Finite K
      (↥(𝒜 1) ⧸ (LieSuperalgebra.derivedSubmodule 𝒜).comap (𝒜 1).subtype →ₗ[K] K) :=
    Subspace.instModuleDualFiniteDimensional
  have _ : Module.Finite K
      (↥(𝒜 0) ⧸ ((LieAlgebra.derivedSeries K A 1 : Submodule K A).map (proj 𝒜 0)).comap
        (𝒜 0).subtype →ₗ[K] K) :=
    Subspace.instModuleDualFiniteDimensional
  have hodd : Module.finrank K (oddSupertraceSubmodule (queerSuperGrading 𝒜)) =
      Module.finrank K (↥(𝒜 1) ⧸ (LieSuperalgebra.derivedSubmodule 𝒜).comap (𝒜 1).subtype) +
      Module.finrank K (↥(𝒜 0) ⧸
        ((LieAlgebra.derivedSeries K A 1 : Submodule K A).map (proj 𝒜 0)).comap
          (𝒜 0).subtype) := by
    have hprod := LinearEquiv.finrank_eq (oddSupertraceQueerSuperQuotEquiv 𝒜)
    rw [Module.finrank_prod, Subspace.dual_finrank_eq, Subspace.dual_finrank_eq] at hprod
    exact hprod
  exact ⟨hev, (finrank_supertrace_eq_odd_of_even_bot (queerSuperGrading 𝒜) hev).trans hodd⟩

end Section33

end

end Papers.arxiv_2302_11857
