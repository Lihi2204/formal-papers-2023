module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Embeddings and hyperplanes
   of the Lie incidence geometry $A_{n,\{1,n\}}(\mathbb{F})$", arXiv:2306.17079 (v2),
   https://arxiv.org/abs/2306.17079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17079.TwistedEmbeddings

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Matrix Hyperplanes, Saturation-Form Duality, and Quasi-Singular Characterizations

This file characterizes all geometric hyperplanes of $A_{n,\{1,n\}}(\mathbb{F})$ arising from
the unified family $\{\varepsilon_\sigma\}_{\sigma \in \mathrm{Aut}(\mathbb{F})}$ via the
saturation form and matrix hyperplanes $\mathcal{H}_{M,\sigma}$, proves that every quasi-singular
hyperplane arises from $\varepsilon_\sigma$ for every $\sigma \in \mathrm{Aut}(\mathbb{F})$ while
non-quasi-singular arising hyperplanes exist, and gives genuine $(2, \mathbb{F}_2)$ counterexamples
on $\varepsilon_{\mathrm{nat}}$ for the unrestricted statements of Propositions 1.3 and 2.3 under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_17079.matrixHyperplane`,
  `Papers.arxiv_2306_17079.arisesFrom_unifiedEmbedding_matrixHyperplane`,
  `Papers.arxiv_2306_17079.arisesFrom_unifiedEmbedding_iff`: matrix hyperplanes
  $\mathcal{H}_{M,\sigma}$ and complete characterization of geometric hyperplanes arising from
  $\varepsilon_\sigma$.
* `Papers.arxiv_2306_17079.exists_smul_rankOneMatrix_of_mem_span_one`,
  `Papers.arxiv_2306_17079.matrixHyperplane_rankOneMatrix_refl`,
  `Papers.arxiv_2306_17079.matrixHyperplane_rankOneMatrix`: rank-one uniqueness modulo scalar
  matrices and identification $\mathcal{H}_{\mathbf{a}\otimes\alpha, \sigma} = \mathcal{H}_{a,A}$
  with $a = [\mathbf{a}]$ and $A = [\alpha^{\sigma^{-1}}]$.
* `Papers.arxiv_2306_17079.arisesFrom_unifiedEmbedding_of_isQuasiSingularHyperplane`,
  `Papers.arxiv_2306_17079.arisesFrom_naturalEmbedding_of_isQuasiSingularHyperplane`,
  `Papers.arxiv_2306_17079.arisesFrom_twistedEmbedding_of_isQuasiSingularHyperplane`,
  `Papers.arxiv_2306_17079.isQuasiSingularHyperplane_matrixHyperplane_iff_of_ne_refl`,
  `Papers.arxiv_2306_17079.isQuasiSingularHyperplane_matrixHyperplane_refl_iff`,
  `Papers.arxiv_2306_17079.exists_arisesFrom_not_isQuasiSingularHyperplane`: arising property of
  all quasi-singular hyperplanes, rank-one characterization of quasi-singularity, and existence of
  non-quasi-singular arising hyperplanes.
* `Papers.arxiv_2306_17079.not_arisesFrom_naturalEmbedding_fanoCounterexampleHyperplane`,
  `Papers.arxiv_2306_17079.exists_projHyperplane_preimage_not_arisesFrom_naturalEmbedding`,
  `Papers.arxiv_2306_17079.exists_quotient_arisesFrom_not_arisesFrom_naturalEmbedding`,
  `Papers.arxiv_2306_17079.exists_quotient_matrixHyperplane_saturationForm_zero_not_arisesFrom`,
  `Papers.arxiv_2306_17079.exists_natural_quotient_saturationForm_zero_not_arisesFrom`:
  counterexamples over $(n, \mathbb{F}) = (2, \mathbb{F}_2)$ showing that a projective-hyperplane
  preimage need not arise from $\varepsilon_{\mathrm{nat}}$, a hyperplane arising from
  $\varepsilon_{\mathrm{nat}}/K$ need not arise from $\varepsilon_{\mathrm{nat}}$ when maximality
  is omitted, and an $f$-orthogonal matrix hyperplane $\mathcal{H}_{N,\mathrm{id}}$ need not arise
  from $\varepsilon_{\mathrm{id}}/[M]$ or $\varepsilon_{\mathrm{nat}}/[M]$.

## Source correspondence

* Theorem 1.4(1) (`\label{Main1}`, lines 188, 378) and Section 1.4 (line 195):
  `arisesFrom_unifiedEmbedding_of_isQuasiSingularHyperplane`,
  `exists_arisesFrom_not_isQuasiSingularHyperplane`.
* Section 3.1 (`\label{pure tensor}`, eqs. (5)–(6), lines 340–355): `matrixHyperplane`,
  `exists_smul_rankOneMatrix_of_mem_span_one`, `matrixHyperplane_rankOneMatrix_refl`.
* Section 3.2 (`\label{pure tensor bis}`, eq. (7), Proposition 3.3 `\label{prop2}`, lines 357–376)
  and Section 4 opening (lines 392–393): `matrixHyperplane_rankOneMatrix`,
  `isQuasiSingularHyperplane_matrixHyperplane_iff_of_ne_refl`,
  `isQuasiSingularHyperplane_matrixHyperplane_refl_iff`.

## Formalization Notes

* For $(n, \mathbb{F}) = (2, \mathbb{F}_2)$, the projective hyperplane $\mathcal{H}_{\mathrm{Fano}}$
  of $\mathrm{PG}(M_3^0(\mathbb{F}_2))$ orthogonal to $E_{1,2} + E_{2,0}$ cuts out
  `fanoCounterexampleHyperplane` under `naturalEmbedding 2 le_rfl (ZMod 2)` yet does not arise from
  `naturalEmbedding 2 le_rfl (ZMod 2)`
  (`exists_projHyperplane_preimage_not_arisesFrom_naturalEmbedding`), confirming that
  Proposition 1.3 requires $n \ge 3$ or $|\mathbb{F}| \ge 3$. Moreover, the
  projective point $K$ spanned by the rank-$3$ traceless matrix $E_{0,0} + E_{0,1} + E_{1,0} +
  E_{2,2}$ defines a quotient of `naturalEmbedding 2 le_rfl (ZMod 2)` from which
  `fanoCounterexampleHyperplane` arises even though `fanoCounterexampleHyperplane` does not arise
  from `naturalEmbedding 2 le_rfl (ZMod 2)` and $K$ is not contained in its span
  (`exists_quotient_arisesFrom_not_arisesFrom_naturalEmbedding`), showing that the `"only if"`
  direction of Proposition 2.3 requires maximality of the geometric hyperplane.
  Finally, taking $M = E_{0,0} + E_{0,1} + E_{1,1} + E_{1,2} + E_{2,0}$ (`fanoRemark4Matrix`)
  and $N = E_{1,2} + E_{2,0}$ (`fanoMatrix`) gives `saturationForm 2 (ZMod 2) N M = 0` while
  `matrixHyperplane N refl` fails to arise from either
  `(unifiedEmbedding 2 le_rfl (ZMod 2) refl).quotient [M]`
  (`exists_quotient_matrixHyperplane_saturationForm_zero_not_arisesFrom`) or
  `(naturalEmbedding 2 le_rfl (ZMod 2)).quotient [M]`
  (`exists_natural_quotient_saturationForm_zero_not_arisesFrom`), refuting the
  unrestricted general matrix statement of Remark 4 (`main.tex:655-657`).
-/

public section

namespace Papers.arxiv_2306_17079

open scoped LinearAlgebra.Projectivization Matrix

universe u

/-! ### Matrix hyperplanes $\mathcal{H}_{M,\sigma}$, saturation-form duality, and quasi-singular
characterizations -/

section MatrixHyperplanes

/-- The matrix hyperplane $\mathcal{H}_{M,\sigma} = \{([\mathbf{x}], [\alpha]) \mid
\alpha M \mathbf{x}^\sigma = 0\}$ in `PointHyperplaneFlag n F`. -/
def matrixHyperplane {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (σ : F ≃+* F) :
    Set (PointHyperplaneFlag n F) :=
  {P | ∃ (x α : StdVec n F) (hx : x ≠ 0) (hα : α ≠ 0) (hinc : α ⬝ᵥ x = 0),
    P = PointHyperplaneFlag.mkOfVec hx hα hinc ∧
      dotProduct α (M.mulVec (vecMap σ.toRingHom x)) = 0}

theorem matrixHyperplane_def {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (σ : F ≃+* F) :
    matrixHyperplane M σ =
      {P | ∃ (x α : StdVec n F) (hx : x ≠ 0) (hα : α ≠ 0) (hinc : α ⬝ᵥ x = 0),
        P = PointHyperplaneFlag.mkOfVec hx hα hinc ∧
          dotProduct α (M.mulVec (vecMap σ.toRingHom x)) = 0} := by
  unfold matrixHyperplane; rfl

@[simp, grind =]
theorem mem_matrixHyperplane_mkOfVec_iff {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F} {σ : F ≃+* F}
    {x α : StdVec n F} (hx : x ≠ 0) (hα : α ≠ 0) (hinc : α ⬝ᵥ x = 0) :
    PointHyperplaneFlag.mkOfVec hx hα hinc ∈ matrixHyperplane M σ ↔
      dotProduct α (M.mulVec (vecMap σ.toRingHom x)) = 0 := by
  rw [matrixHyperplane_def]
  refine ⟨fun ⟨x', α', hx', hα', hinc', hEq, hdot⟩ ↦ ?_,
    fun hdot ↦ ⟨x, α, hx, hα, hinc, rfl, hdot⟩⟩
  obtain ⟨c, d, rfl, rfl⟩ :=
    (PointHyperplaneFlag.mkOfVec_eq_iff hx hx' hα hα' hinc hinc').mp hEq
  rw [Units.smul_def, Units.smul_def, vecMap_smul, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
  exact ((mul_eq_zero.mp hdot).resolve_left d.ne_zero |> mul_eq_zero.mp).resolve_left
    ((map_ne_zero_iff σ σ.injective).mpr c.ne_zero)

@[simp]
theorem matrixHyperplane_smul {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F} {σ : F ≃+* F} {c : F} (hc : c ≠ 0) :
    matrixHyperplane (c • M) σ = matrixHyperplane M σ := by
  ext P; obtain ⟨x, α, hx, hα, hinc, rfl⟩ := P.exists_vec_rep
  simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hc]

@[simp]
theorem matrixHyperplane_add_smul_one {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (c : F) :
    matrixHyperplane (M + c • 1) (RingEquiv.refl F) = matrixHyperplane M (RingEquiv.refl F) := by
  ext P; obtain ⟨x, α, hx, hα, hinc, rfl⟩ := P.exists_vec_rep
  simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, hinc]

/-- For a nonzero matrix `M` that is non-scalar when `σ = id`, `matrixPerp M` cuts out a
projective hyperplane of `ℙ F (unifiedSubmodule n F σ)`. -/
theorem isProjHyperplane_comap_matrixPerp {n : ℕ} {F : Type u} [Field F]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F} {σ : F ≃+* F} (hM0 : M ≠ 0)
    (hM1 : σ = RingEquiv.refl F → M ∉ F ∙ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) :
    IsProjHyperplane
      (((matrixPerp M).comap (unifiedSubmodule n F σ).subtype).projectivization) := by
  rw [isProjHyperplane_iff_isCoatom_submodule, Projectivization.Subspace.submodule.apply_symm_apply]
  let U := unifiedSubmodule n F σ
  let φ : U →ₗ[F] F := (saturationForm n F M).comp U.subtype
  have hex : ∃ u : U, φ u ≠ 0 := by
    by_contra! hall
    have hle : U ≤ matrixPerp M := fun Y hY ↦ hall ⟨Y, hY⟩
    have hperp_ne_top : matrixPerp M ≠ ⊤ := fun htop ↦
      hM0 (saturationForm_nondegenerate.1 M fun Y ↦ mem_matrixPerp_iff.mp (htop.symm ▸ trivial))
    by_cases hσ : σ = RingEquiv.refl F
    · subst hσ
      have hEq : matrixPerp M = tracelessSubmodule n F :=
        isCoatom_tracelessSubmodule.le_iff.mp (by simpa [U] using hle) |>.resolve_left hperp_ne_top
      obtain ⟨c, rfl⟩ := (matrixPerp_eq_tracelessSubmodule_iff hM0).mp hEq
      exact hM1 rfl (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
    · exact hperp_ne_top (top_unique ((unifiedSubmodule_of_ne_refl n F hσ) ▸ hle))
  obtain ⟨u, hu⟩ := hex
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨(c * (φ u)⁻¹) • u, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hu, mul_one]⟩
  change IsCoatom (LinearMap.ker φ)
  rw [isCoatom_submodule_iff_finrank_quotient_eq_one,
    LinearEquiv.finrank_eq φ.quotKerEquivRange, LinearMap.range_eq_top.mpr hsurj,
    finrank_top, Module.finrank_self]

theorem preimage_unifiedEmbedding_matrixPerp {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (σ : F ≃+* F) :
    unifiedEmbedding n hn F σ ⁻¹'
      (((matrixPerp M).comap (unifiedSubmodule n F σ).subtype).projectivization : Set _) =
      matrixHyperplane M σ := by
  ext P; obtain ⟨x, α, hx, hα, hinc, rfl⟩ := P.exists_vec_rep
  rw [Set.mem_preimage, SetLike.mem_coe, unifiedEmbedding_mkOfVec,
    Submodule.mk_mem_projectivization_iff, Submodule.mem_comap, Submodule.coe_subtype,
    rankOneMatrix_mem_matrixPerp_iff, mem_matrixHyperplane_mkOfVec_iff]

theorem preimage_naturalEmbedding_matrixPerp {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    naturalEmbedding n hn F ⁻¹'
      (((matrixPerp M).comap (tracelessSubmodule n F).subtype).projectivization : Set _) =
      matrixHyperplane M (RingEquiv.refl F) := by
  ext P; obtain ⟨x, α, hx, hα, hinc, rfl⟩ := P.exists_vec_rep
  rw [Set.mem_preimage, SetLike.mem_coe, naturalEmbedding_mkOfVec,
    Submodule.mk_mem_projectivization_iff, Submodule.mem_comap, Submodule.coe_subtype,
    rankOneMatrix_mem_matrixPerp_iff, mem_matrixHyperplane_mkOfVec_iff]; rfl

theorem preimage_twistedEmbedding_matrixPerp {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (σ : F ≃+* F) (hσ : σ ≠ RingEquiv.refl F) :
    twistedEmbedding n hn F σ hσ ⁻¹' ((matrixPerp M).projectivization : Set _) =
      matrixHyperplane M σ := by
  ext P; obtain ⟨x, α, hx, hα, hinc, rfl⟩ := P.exists_vec_rep
  rw [Set.mem_preimage, SetLike.mem_coe, twistedEmbedding_mkOfVec,
    Submodule.mk_mem_projectivization_iff, rankOneMatrix_mem_matrixPerp_iff,
    mem_matrixHyperplane_mkOfVec_iff]

/-- Every matrix `M` satisfying `M ≠ 0` and `σ = id → M ∉ F ∙ 1` cuts out a geometric hyperplane
`matrixHyperplane M σ` of `lieFlagGeometry n hn F`. -/
theorem isGeometricHyperplane_matrixHyperplane {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F} {σ : F ≃+* F} (hM0 : M ≠ 0)
    (hM1 : σ = RingEquiv.refl F → M ∉ F ∙ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) :
    (lieFlagGeometry n hn F).IsGeometricHyperplane (matrixHyperplane M σ) := by
  rw [← preimage_unifiedEmbedding_matrixPerp hn M σ]
  exact (unifiedEmbedding n hn F σ).isGeometricHyperplane_preimage
    (isProjHyperplane_comap_matrixPerp hM0 hM1)

private lemma arisesFrom_and_span_of_isMaximalSubspace {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F} {σ : F ≃+* F} (hM0 : M ≠ 0)
    (hM1 : σ = RingEquiv.refl F → M ∉ F ∙ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F))
    (hmax : (lieFlagGeometry n hn F).IsMaximalSubspace (matrixHyperplane M σ)) :
    (unifiedEmbedding n hn F σ).ArisesFrom (matrixHyperplane M σ) ∧
      (Projectivization.Subspace.span
        ((unifiedEmbedding n hn F σ) '' matrixHyperplane M σ)).submodule =
        (matrixPerp M).comap (unifiedSubmodule n F σ).subtype := by
  let ℋ := ((matrixPerp M).comap (unifiedSubmodule n F σ).subtype).projectivization
  have hℋ := isProjHyperplane_comap_matrixPerp hM0 hM1
  have hpre := preimage_unifiedEmbedding_matrixPerp hn M σ
  have har : (unifiedEmbedding n hn F σ).ArisesFrom (matrixHyperplane M σ) := by
    rw [← hpre]
    exact (unifiedEmbedding n hn F σ).arisesFrom_preimage_of_isMaximalSubspace hℋ (hpre ▸ hmax)
  have hspan : Projectivization.Subspace.span
      ((unifiedEmbedding n hn F σ) '' matrixHyperplane M σ) = ℋ := by
    rw [← hpre, Set.image_preimage_eq_inter_range]
    exact ((unifiedEmbedding n hn F σ).arisesFrom_preimage_iff hℋ).mp (hpre ▸ har)
  exact ⟨har, by rw [hspan, Projectivization.Subspace.submodule.apply_symm_apply]⟩

/-- When `3 ≤ n` or `|F| ≥ 3`, `matrixHyperplane M σ` arises from `unifiedEmbedding n hn F σ` and
its image spans `(matrixPerp M).comap (unifiedSubmodule n F σ).subtype`. -/
theorem arisesFrom_unifiedEmbedding_matrixHyperplane {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (hndeg : 3 ≤ n ∨ ∃ c : F, c ≠ 0 ∧ c ≠ 1)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F} {σ : F ≃+* F} (hM0 : M ≠ 0)
    (hM1 : σ = RingEquiv.refl F → M ∉ F ∙ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) :
    (unifiedEmbedding n hn F σ).ArisesFrom (matrixHyperplane M σ) ∧
      (Projectivization.Subspace.span
        ((unifiedEmbedding n hn F σ) '' matrixHyperplane M σ)).submodule =
        (matrixPerp M).comap (unifiedSubmodule n F σ).subtype :=
  arisesFrom_and_span_of_isMaximalSubspace hn hM0 hM1
    (isMaximalSubspace_of_isGeometricHyperplane hn hndeg
      (isGeometricHyperplane_matrixHyperplane hn hM0 hM1))

/-- Every geometric hyperplane `H` arising from `unifiedEmbedding n hn F σ` is of the form
`matrixHyperplane M σ` for a matrix `M ≠ 0` (`M ∉ F ∙ 1` when `σ = id`) whose orthogonal complement
is the span of `ε_σ '' H`. -/
theorem exists_matrix_of_arisesFrom_unifiedEmbedding {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {σ : F ≃+* F} {H : Set (PointHyperplaneFlag n F)}
    (har : (unifiedEmbedding n hn F σ).ArisesFrom H) :
    ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) F,
      M ≠ 0 ∧ (σ = RingEquiv.refl F → M ∉ F ∙ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) ∧
        H = matrixHyperplane M σ ∧
        (Projectivization.Subspace.span ((unifiedEmbedding n hn F σ) '' H)).submodule =
          (matrixPerp M).comap (unifiedSubmodule n F σ).subtype := by
  let U := unifiedSubmodule n F σ
  let ℋ := Projectivization.Subspace.span ((unifiedEmbedding n hn F σ) '' H)
  have hco : IsCoatom ℋ.submodule := isProjHyperplane_iff_isCoatom_submodule.mp har.2.1
  let U₀ := ℋ.submodule.map U.subtype
  have hU₀_lt : U₀ < U := by
    refine lt_of_le_of_ne (U.map_subtype_le _) fun hEq ↦ hco.1 ?_
    rw [eq_top_iff]; rintro ⟨w, hwU⟩ _
    obtain ⟨u, hu, huw⟩ := Submodule.mem_map.mp (hEq.symm ▸ hwU : w ∈ U₀)
    exact (Subtype.ext huw : u = ⟨w, hwU⟩) ▸ hu
  obtain ⟨M, hM0, hM1, hM_orth⟩ : ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) F,
      M ≠ 0 ∧ (σ = RingEquiv.refl F → M ∉ F ∙ 1) ∧ M ∈ (saturationForm n F).orthogonal U₀ := by
    by_cases hσ : σ = RingEquiv.refl F
    · subst hσ
      have hU_eq : U = tracelessSubmodule n F := unifiedSubmodule_refl n F
      have hlt_orth : (F ∙ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) <
          (saturationForm n F).orthogonal U₀ := by
        refine lt_of_le_of_ne ?_ fun hEq ↦ hU₀_lt.ne ?_
        · have hle : U₀ ≤ (saturationForm n F).orthogonal (F ∙ 1) := by
            rw [← matrixPerp_eq_orthogonal, matrixPerp_one, ← hU_eq]; exact hU₀_lt.le
          intro Z hZ Y hY; rw [saturationForm_isSymm.eq]; exact hle hY Z hZ
        · have h1 := congrArg (saturationForm n F).orthogonal hEq
          rw [LinearMap.BilinForm.orthogonal_orthogonal saturationForm_nondegenerate
            saturationForm_isSymm.isRefl, ← matrixPerp_eq_orthogonal, matrixPerp_one,
            ← hU_eq] at h1
          exact h1.symm
      obtain ⟨M, hMo, hMn⟩ := IsConcreteLE.exists_of_lt hlt_orth
      exact ⟨M, fun h0 ↦ hMn (h0 ▸ Submodule.zero_mem _), fun _ ↦ hMn, hMo⟩
    · have hne_bot : (saturationForm n F).orthogonal U₀ ≠ ⊥ := fun hbot ↦ by
        have h1 := congrArg (saturationForm n F).orthogonal hbot
        rw [LinearMap.BilinForm.orthogonal_orthogonal saturationForm_nondegenerate
          saturationForm_isSymm.isRefl] at h1
        have htop : (saturationForm n F).orthogonal ⊥ = ⊤ := by ext Y; simp
        exact hU₀_lt.ne (h1.trans (htop.trans (unifiedSubmodule_of_ne_refl n F hσ).symm))
      obtain ⟨M, hMo, hM0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      exact ⟨M, hM0, fun h ↦ (hσ h).elim, hMo⟩
  have hcomap_le : ℋ.submodule ≤ (matrixPerp M).comap U.subtype := fun u hu ↦ by
    change saturationForm n F M u.1 = 0
    rw [saturationForm_isSymm.eq]
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hM_orth) u.1 ⟨u, hu, rfl⟩
  have hcomap_co : IsCoatom ((matrixPerp M).comap U.subtype) := by
    simpa [U] using isProjHyperplane_iff_isCoatom_submodule.mp
      (isProjHyperplane_comap_matrixPerp hM0 hM1)
  have hcomap_eq : ℋ.submodule = (matrixPerp M).comap U.subtype :=
    (hco.le_iff.mp hcomap_le |>.resolve_left hcomap_co.1).symm
  have hℋ_eq : ℋ = ((matrixPerp M).comap U.subtype).projectivization :=
    Projectivization.Subspace.submodule.injective
      (hcomap_eq.trans (Projectivization.Subspace.submodule.apply_symm_apply _).symm)
  have hH_eq : H = matrixHyperplane M σ := by
    dsimp only [ℋ, U] at hℋ_eq
    rw [har.2.2, hℋ_eq]; exact preimage_unifiedEmbedding_matrixPerp hn M σ
  exact ⟨M, hM0, hM1, hH_eq, hcomap_eq⟩

/-- Complete characterization of geometric hyperplanes arising from `unifiedEmbedding n hn F σ`
when `3 ≤ n` or `|F| ≥ 3`. -/
theorem arisesFrom_unifiedEmbedding_iff {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (hndeg : 3 ≤ n ∨ ∃ c : F, c ≠ 0 ∧ c ≠ 1) {σ : F ≃+* F}
    {H : Set (PointHyperplaneFlag n F)} :
    (unifiedEmbedding n hn F σ).ArisesFrom H ↔
      ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) F,
        M ≠ 0 ∧ (σ = RingEquiv.refl F → M ∉ F ∙ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) ∧
          H = matrixHyperplane M σ :=
  ⟨fun har ↦ let ⟨M, hM0, hM1, hH, _⟩ := exists_matrix_of_arisesFrom_unifiedEmbedding hn har
    ⟨M, hM0, hM1, hH⟩,
    fun ⟨_, hM0, hM1, hH⟩ ↦ hH ▸ (arisesFrom_unifiedEmbedding_matrixHyperplane hn hndeg hM0 hM1).1⟩

/-- Complete characterization of geometric hyperplanes arising from `unifiedEmbedding n hn F σ`
whenever `[Nontrivial (F ≃+* F)]`. -/
theorem arisesFrom_unifiedEmbedding_iff_of_nontrivial_aut {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] [Nontrivial (F ≃+* F)] {σ : F ≃+* F}
    {H : Set (PointHyperplaneFlag n F)} :
    (unifiedEmbedding n hn F σ).ArisesFrom H ↔
      ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) F,
        M ≠ 0 ∧ (σ = RingEquiv.refl F → M ∉ F ∙ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) ∧
          H = matrixHyperplane M σ :=
  arisesFrom_unifiedEmbedding_iff hn (Or.inr (exists_ne_zero_ne_one_of_nontrivial_aut (F := F)))

/-- Every rank-one matrix in $\langle \mathbf{a} \otimes \alpha, I \rangle$ (`2 ≤ n`) is a nonzero
scalar multiple of $\mathbf{a} \otimes \alpha$. -/
theorem exists_smul_rankOneMatrix_of_mem_span_one {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    {a α : StdVec n F} (_ha : a ≠ 0) (hα : α ≠ 0) {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hmem : M ∈ Submodule.span F {rankOneMatrix a α, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)})
    (hrk : M.rank = 1) :
    ∃ c : Fˣ, M = c • rankOneMatrix a α := by
  obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp hmem
  have hd0 : d = 0 := by
    by_contra hd
    have hKfin : Module.finrank F (kerHyperplane α hα).submodule = n :=
      isProjHyperplane_iff_finrank_eq.mp (isProjHyperplane_kerHyperplane α hα)
    have hKle : (kerHyperplane α hα).submodule ≤ LinearMap.range M.mulVecLin := fun u hu ↦ by
      rw [submodule_kerHyperplane, LinearMap.mem_ker, dotProductEquiv_apply_apply] at hu
      refine ⟨d⁻¹ • u, ?_⟩
      change M.mulVec (d⁻¹ • u) = u
      rw [← hcd, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        rankOneMatrix_mulVec, hu, zero_smul, smul_zero, zero_add, Matrix.one_mulVec,
        inv_smul_smul₀ hd]
    have hle := Submodule.finrank_mono hKle
    have hrk' : Module.finrank F (LinearMap.range M.mulVecLin) = 1 := hrk
    rw [hKfin, hrk'] at hle; omega
  rw [hd0, zero_smul, add_zero] at hcd
  have hc0 : c ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hcd; rw [← hcd, Matrix.rank_zero] at hrk; exact zero_ne_one hrk
  exact ⟨Units.mk0 c hc0, hcd.symm⟩

theorem rankOneMatrix_notMem_span_one {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    {a α : StdVec n F} (ha : a ≠ 0) (hα : α ≠ 0) :
    rankOneMatrix a α ∉ F ∙ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) := by
  intro hmem
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hmem
  have hd0 : d ≠ 0 := fun h0 ↦
    rankOneMatrix_eq_zero_iff.not.mpr (not_or.mpr ⟨ha, hα⟩) (by rw [← hd, h0, zero_smul])
  have h1rk : (d • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)).rank = 1 :=
    hd.symm ▸ isPureMatrix_iff_rank_eq_one.mp (rankOneMatrix_isPureMatrix ha hα)
  obtain ⟨c, hc⟩ := exists_smul_rankOneMatrix_of_mem_span_one hn ha hα
    (Submodule.smul_mem _ d (Submodule.subset_span (by simp))) h1rk
  have hker := isProjHyperplane_iff_finrank_eq.mp (isProjHyperplane_kerHyperplane α hα)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := (kerHyperplane α hα).submodule) (fun hb ↦ by rw [hb, finrank_bot] at hker; omega)
  rw [submodule_kerHyperplane, LinearMap.mem_ker, dotProductEquiv_apply_apply] at hu
  have hmul := congrArg (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) F ↦ X.mulVec u) hc
  simp [Matrix.smul_mulVec, rankOneMatrix_mulVec, hu, hd0, hu0] at hmul

theorem eq_of_rank_add_smul_one_eq_one {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F} {c₁ c₂ : F}
    (h₁ : (M + c₁ • 1).rank = 1) (h₂ : (M + c₂ • 1).rank = 1) :
    c₁ = c₂ := by
  obtain ⟨a, α, ha, hα, hmat⟩ := isPureMatrix_iff_rank_eq_one.mpr h₁
  have hmem : M + c₂ • 1 ∈ Submodule.span F {rankOneMatrix a α, 1} :=
    Submodule.mem_span_pair.mpr ⟨1, c₂ - c₁, by rw [one_smul, ← hmat, sub_smul]; abel⟩
  obtain ⟨u, hu⟩ := exists_smul_rankOneMatrix_of_mem_span_one hn ha hα hmem h₂
  have hdiff : (c₂ - c₁) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
      ((u : F) - 1) • rankOneMatrix a α := by
    calc (c₂ - c₁) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
        = (M + c₂ • 1) - (M + c₁ • 1) := by rw [sub_smul]; abel
      _ = ((u : F) - 1) • rankOneMatrix a α := by rw [hu, hmat, Units.smul_def, sub_smul, one_smul]
  by_contra hne
  have hu1 : (u : F) - 1 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hdiff
    exact hne (sub_eq_zero.mp (by simpa using congr_fun (congr_fun hdiff 0) 0)).symm
  exact rankOneMatrix_notMem_span_one hn ha hα
    (Submodule.mem_span_singleton.mpr ⟨((u : F) - 1)⁻¹ * (c₂ - c₁), by
      rw [mul_smul, hdiff, inv_smul_smul₀ hu1]⟩)

/-- Identification $\mathcal{H}_{\mathbf{a}\otimes\alpha, \mathrm{id}_{\mathbb{F}}} =
\mathcal{H}_{[\mathbf{a}], [\alpha]}$ of a pure-tensor matrix hyperplane at the identity
automorphism with a quasi-singular hyperplane. -/
theorem matrixHyperplane_rankOneMatrix_refl {n : ℕ} {F : Type*} [Field F]
    {a α : StdVec n F} (ha : a ≠ 0) (hα : α ≠ 0) :
    matrixHyperplane (rankOneMatrix a α) (RingEquiv.refl F) =
      quasiSingularHyperplane (Projectivization.mk F a ha) (kerHyperplane α hα) := by
  ext P; obtain ⟨x, ξ, hx, hξ, hinc, rfl⟩ := P.exists_vec_rep
  rw [mem_matrixHyperplane_mkOfVec_iff, show (RingEquiv.refl F).toRingHom = RingHom.id F from rfl,
    vecMap_id, rankOneMatrix_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero,
    mem_quasiSingularHyperplane_iff, PointHyperplaneFlag.mkOfVec_point,
    PointHyperplaneFlag.mkOfVec_hyperplane, mk_mem_kerHyperplane_iff hα hx,
    mk_mem_kerHyperplane_iff hξ ha]

/-- For every pure tensor $\mathbf{a} \otimes \alpha$ and field automorphism $\sigma$,
$\mathcal{H}_{\mathbf{a}\otimes\alpha, \sigma} =
\mathcal{H}_{[\mathbf{a}], [\alpha^{\sigma^{-1}}]}$. -/
theorem matrixHyperplane_rankOneMatrix {n : ℕ} {F : Type*} [Field F]
    {a α : StdVec n F} (ha : a ≠ 0) (hα : α ≠ 0) (σ : F ≃+* F) :
    matrixHyperplane (rankOneMatrix a α) σ =
      quasiSingularHyperplane (Projectivization.mk F a ha)
        (kerHyperplane (vecMap σ.symm.toRingHom α)
          ((vecMap_eq_zero_iff σ.symm.toRingHom).not.mpr hα)) := by
  have hEq : matrixHyperplane (rankOneMatrix a α) σ =
      matrixHyperplane (rankOneMatrix a (vecMap σ.symm.toRingHom α)) (RingEquiv.refl F) := by
    ext P; obtain ⟨x, ξ, hx, hξ, hinc, rfl⟩ := P.exists_vec_rep
    rw [mem_matrixHyperplane_mkOfVec_iff, mem_matrixHyperplane_mkOfVec_iff,
      show (RingEquiv.refl F).toRingHom = RingHom.id F from rfl, vecMap_id,
      rankOneMatrix_mulVec, rankOneMatrix_mulVec, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, mul_eq_zero, mul_eq_zero]
    have hdot : dotProduct α (vecMap σ.toRingHom x) =
        σ (dotProduct (vecMap σ.symm.toRingHom α) x) := by simp [dotProduct, map_sum, map_mul]
    rw [hdot, map_eq_zero_iff σ σ.injective]
  rw [hEq, matrixHyperplane_rankOneMatrix_refl ha ((vecMap_eq_zero_iff _).not.mpr hα)]

theorem quasiSingularHyperplane_eq_matrixHyperplane {n : ℕ} {F : Type*} [Field F]
    {a α : StdVec n F} (ha : a ≠ 0) (hα : α ≠ 0) (σ : F ≃+* F) :
    quasiSingularHyperplane (Projectivization.mk F a ha) (kerHyperplane α hα) =
      matrixHyperplane (rankOneMatrix a (vecMap σ.toRingHom α)) σ := by
  rw [matrixHyperplane_rankOneMatrix ha ((vecMap_eq_zero_iff _).not.mpr hα) σ]
  have hsymm : vecMap σ.symm.toRingHom (vecMap σ.toRingHom α) = α := by ext i; simp
  exact congrArg (quasiSingularHyperplane _)
    ((kerHyperplane_eq_iff _ hα).mpr ⟨1, by rw [one_smul, hsymm]⟩).symm

/-- Every quasi-singular hyperplane $\mathcal{H}_{[\mathbf{a}], [\alpha]}$ arises from
`unifiedEmbedding n hn F σ` for all `2 ≤ n`, all fields `F`, and all `σ : F ≃+* F`, with image
spanning `(matrixPerp (rankOneMatrix a (vecMap σ.toRingHom α))).comap
(unifiedSubmodule n F σ).subtype`. -/
theorem arisesFrom_unifiedEmbedding_quasiSingularHyperplane {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] {a α : StdVec n F} (ha : a ≠ 0) (hα : α ≠ 0) (σ : F ≃+* F) :
    (unifiedEmbedding n hn F σ).ArisesFrom
        (quasiSingularHyperplane (Projectivization.mk F a ha) (kerHyperplane α hα)) ∧
      (Projectivization.Subspace.span
        ((unifiedEmbedding n hn F σ) ''
          quasiSingularHyperplane (Projectivization.mk F a ha) (kerHyperplane α hα))).submodule =
        (matrixPerp (rankOneMatrix a (vecMap σ.toRingHom α))).comap
          (unifiedSubmodule n F σ).subtype := by
  have hα' : vecMap σ.toRingHom α ≠ 0 := (vecMap_eq_zero_iff σ.toRingHom).not.mpr hα
  have hEq := quasiSingularHyperplane_eq_matrixHyperplane ha hα σ
  rw [hEq]
  exact arisesFrom_and_span_of_isMaximalSubspace hn
    (rankOneMatrix_eq_zero_iff.not.mpr (not_or.mpr ⟨ha, hα'⟩))
    (fun _ ↦ rankOneMatrix_notMem_span_one hn ha hα')
    (hEq ▸ isMaximalSubspace_quasiSingularHyperplane hn _ (isProjHyperplane_kerHyperplane α hα))

/-- Every quasi-singular hyperplane of `lieFlagGeometry n hn F` arises from
`unifiedEmbedding n hn F σ` for every automorphism `σ : F ≃+* F`. -/
theorem arisesFrom_unifiedEmbedding_of_isQuasiSingularHyperplane {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] (σ : F ≃+* F) {H : Set (PointHyperplaneFlag n F)}
    (hH : IsQuasiSingularHyperplane n F H) :
    (unifiedEmbedding n hn F σ).ArisesFrom H := by
  obtain ⟨a_pt, A_hyp, hA, rfl⟩ := hH
  obtain ⟨α, hα, rfl⟩ := exists_vec_kerHyperplane hA
  rw [← a_pt.mk_rep]
  exact (arisesFrom_unifiedEmbedding_quasiSingularHyperplane hn a_pt.rep_ne_zero hα σ).1

/-- Every quasi-singular hyperplane of `lieFlagGeometry n hn F` arises from
`naturalEmbedding n hn F`. -/
theorem arisesFrom_naturalEmbedding_of_isQuasiSingularHyperplane {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] {H : Set (PointHyperplaneFlag n F)}
    (hH : IsQuasiSingularHyperplane n F H) :
    (naturalEmbedding n hn F).ArisesFrom H :=
  (embeddingIso_unifiedEmbedding_refl n hn F).arisesFrom_iff.mp
    (arisesFrom_unifiedEmbedding_of_isQuasiSingularHyperplane hn (RingEquiv.refl F) hH)

/-- Every quasi-singular hyperplane of `lieFlagGeometry n hn F` arises from
`twistedEmbedding n hn F σ hσ`. -/
theorem arisesFrom_twistedEmbedding_of_isQuasiSingularHyperplane {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] (σ : F ≃+* F) (hσ : σ ≠ RingEquiv.refl F)
    {H : Set (PointHyperplaneFlag n F)} (hH : IsQuasiSingularHyperplane n F H) :
    (twistedEmbedding n hn F σ hσ).ArisesFrom H :=
  (embeddingIso_unifiedEmbedding_of_ne_refl n hn F hσ).arisesFrom_iff.mp
    (arisesFrom_unifiedEmbedding_of_isQuasiSingularHyperplane hn σ hH)

/-- For $\sigma \neq \mathrm{id}_{\mathbb{F}}$ and any nonzero matrix $N$, the hyperplane
$\mathcal{H}_{N,\sigma}$ is quasi-singular if and only if $\mathrm{rank}(N) = 1$. -/
theorem isQuasiSingularHyperplane_matrixHyperplane_iff_of_ne_refl {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] {σ : F ≃+* F} (hσ : σ ≠ RingEquiv.refl F)
    {N : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (hN : N ≠ 0) :
    IsQuasiSingularHyperplane n F (matrixHyperplane N σ) ↔ N.rank = 1 := by
  constructor
  · rintro ⟨a_pt, A_hyp, hA, hEq⟩
    obtain ⟨α, hα, rfl⟩ := exists_vec_kerHyperplane hA
    rw [← a_pt.mk_rep] at hEq
    have hspan_N := (arisesFrom_and_span_of_isMaximalSubspace hn hN (fun h ↦ (hσ h).elim)
      (hEq ▸ isMaximalSubspace_quasiSingularHyperplane hn _
        (isProjHyperplane_kerHyperplane α hα))).2
    have hspan_Q := (arisesFrom_unifiedEmbedding_quasiSingularHyperplane hn
      a_pt.rep_ne_zero hα σ).2
    rw [← hEq] at hspan_Q
    have hcomap_eq := hspan_N.symm.trans hspan_Q
    have hperp_eq : matrixPerp N =
        matrixPerp (rankOneMatrix a_pt.rep (vecMap σ.toRingHom α)) := by
      ext Y
      exact Submodule.ext_iff.mp hcomap_eq ⟨Y, by rw [unifiedSubmodule_of_ne_refl n F hσ]; trivial⟩
    obtain ⟨c, rfl⟩ := (matrixPerp_eq_iff hN).mp hperp_eq
    rw [Units.smul_def, ← rankOneMatrix_smul_left, ← isPureMatrix_iff_rank_eq_one]
    exact rankOneMatrix_isPureMatrix (smul_ne_zero c.ne_zero a_pt.rep_ne_zero)
      ((vecMap_eq_zero_iff σ.toRingHom).not.mpr hα)
  · intro hrk
    obtain ⟨a, α, ha, hα, rfl⟩ := isPureMatrix_iff_rank_eq_one.mpr hrk
    exact ⟨Projectivization.mk F a ha, kerHyperplane (vecMap σ.symm.toRingHom α)
      ((vecMap_eq_zero_iff _).not.mpr hα), isProjHyperplane_kerHyperplane _ _,
      matrixHyperplane_rankOneMatrix ha hα σ⟩

/-- For any non-scalar matrix $M \notin \mathbb{F} \cdot I$,
$\mathcal{H}_{M, \mathrm{id}_{\mathbb{F}}}$ is quasi-singular if and only if
$\mathrm{rank}(M + cI) = 1$ for some scalar $c \in \mathbb{F}$. -/
theorem isQuasiSingularHyperplane_matrixHyperplane_refl_iff {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hM : M ∉ F ∙ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) :
    IsQuasiSingularHyperplane n F (matrixHyperplane M (RingEquiv.refl F)) ↔
      ∃ c : F, (M + c • 1).rank = 1 := by
  have hM0 : M ≠ 0 := fun h0 ↦ hM (h0 ▸ Submodule.zero_mem _)
  constructor
  · rintro ⟨a_pt, A_hyp, hA, hEq⟩
    obtain ⟨α, hα, rfl⟩ := exists_vec_kerHyperplane hA
    rw [← a_pt.mk_rep] at hEq
    have hspan_M := (arisesFrom_and_span_of_isMaximalSubspace hn hM0 (fun _ ↦ hM)
      (hEq ▸ isMaximalSubspace_quasiSingularHyperplane hn _
        (isProjHyperplane_kerHyperplane α hα))).2
    have hspan_Q := (arisesFrom_unifiedEmbedding_quasiSingularHyperplane hn
      a_pt.rep_ne_zero hα (RingEquiv.refl F)).2
    rw [← hEq] at hspan_Q
    have hcomap_eq := hspan_M.symm.trans hspan_Q
    have hinf_eq : matrixPerp M ⊓ tracelessSubmodule n F =
        matrixPerp (rankOneMatrix a_pt.rep α) ⊓ tracelessSubmodule n F := by
      ext Y; simp only [Submodule.mem_inf]
      by_cases hY : Y ∈ tracelessSubmodule n F
      · have hiff := Submodule.ext_iff.mp hcomap_eq ⟨Y, by rwa [unifiedSubmodule_refl]⟩
        simpa [vecMap_id, hY] using hiff
      · simp [hY]
    have hM_in : M ∈ Submodule.span F {rankOneMatrix a_pt.rep α, 1} :=
      ((matrixPerp_inf_tracelessSubmodule_eq_iff M _).mp hinf_eq) ▸ Submodule.subset_span (by simp)
    obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp hM_in
    have hu0 : u ≠ 0 := fun h0 ↦ hM <| by
      rw [h0, zero_smul, zero_add] at huv; exact Submodule.mem_span_singleton.mpr ⟨v, huv⟩
    refine ⟨-v, ?_⟩
    rw [show M + (-v) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
        rankOneMatrix (u • a_pt.rep) α by
      rw [← huv, neg_smul, add_neg_cancel_right, rankOneMatrix_smul_left],
      ← isPureMatrix_iff_rank_eq_one]
    exact rankOneMatrix_isPureMatrix (smul_ne_zero hu0 a_pt.rep_ne_zero) hα
  · rintro ⟨c, hrk⟩
    obtain ⟨a, α, ha, hα, hmat⟩ := isPureMatrix_iff_rank_eq_one.mpr hrk
    refine ⟨Projectivization.mk F a ha, kerHyperplane α hα, isProjHyperplane_kerHyperplane α hα, ?_⟩
    rw [← matrixHyperplane_add_smul_one M c, hmat, matrixHyperplane_rankOneMatrix_refl ha hα]

/-- Uniqueness form of the quasi-singular criterion at the identity automorphism: for
$M \notin \mathbb{F} \cdot I$, $\mathcal{H}_{M, \mathrm{id}_{\mathbb{F}}}$ is quasi-singular if and
only if there is a unique scalar $c \in \mathbb{F}$ with $\mathrm{rank}(M + cI) = 1$. -/
theorem isQuasiSingularHyperplane_matrixHyperplane_refl_iff_existsUnique {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hM : M ∉ F ∙ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) :
    IsQuasiSingularHyperplane n F (matrixHyperplane M (RingEquiv.refl F)) ↔
      ∃! c : F, (M + c • 1).rank = 1 := by
  rw [isQuasiSingularHyperplane_matrixHyperplane_refl_iff hn hM]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc, fun d hd ↦ eq_of_rank_add_smul_one_eq_one hn hd hc⟩,
    fun ⟨c, hc, _⟩ ↦ ⟨c, hc⟩⟩

private lemma two_le_rank_shift_nilpotent {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F] (c : F) :
    let i₀ : Fin (n + 1) := ⟨0, by omega⟩
    let i₁ : Fin (n + 1) := ⟨1, by omega⟩
    let i₂ : Fin (n + 1) := ⟨2, by omega⟩
    2 ≤ (Matrix.single i₀ i₁ (1 : F) + Matrix.single i₁ i₂ 1 + c • 1).rank := by
  intro i₀ i₁ i₂
  let M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
    Matrix.single i₀ i₁ 1 + Matrix.single i₁ i₂ 1 + c • 1
  let v₁ := M₀.mulVec (Pi.single i₁ 1); let v₂ := M₀.mulVec (Pi.single i₂ 1)
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have hv₁0 : v₁ i₀ = 1 := by
    rw [show v₁ = fun r ↦ M₀ r i₁ from Matrix.mulVec_single_one M₀ i₁]
    simp [M₀, h01, h01.symm, h12.symm]
  have hv₂0 : v₂ i₀ = 0 := by
    rw [show v₂ = fun r ↦ M₀ r i₂ from Matrix.mulVec_single_one M₀ i₂]
    simp [M₀, h01.symm, h12, h02]
  have hv₂1 : v₂ i₁ = 1 := by
    rw [show v₂ = fun r ↦ M₀ r i₂ from Matrix.mulVec_single_one M₀ i₂]
    simp [M₀, h12]
  let w : Fin 2 → LinearMap.range M₀.mulVecLin :=
    ![⟨v₁, ⟨Pi.single i₁ 1, rfl⟩⟩, ⟨v₂, ⟨Pi.single i₂ 1, rfl⟩⟩]
  have hli : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • v₁ + g 1 • v₂ = 0 := by
      simpa [Fin.sum_univ_two, w] using congrArg Subtype.val hg
    have hg0 : g 0 = 0 := by simpa [hv₁0, hv₂0] using congr_fun hg' i₀
    have hg1 : g 1 = 0 := by simpa [hg0, hv₂1] using congr_fun hg' i₁
    intro k; fin_cases k <;> assumption
  have hcard := LinearIndependent.fintype_card_le_finrank hli
  rw [Fintype.card_fin] at hcard; exact hcard

/-- When `3 ≤ n` or `|F| ≥ 3`, for every automorphism `σ : F ≃+* F` there exists a geometric
hyperplane of `lieFlagGeometry n hn F` arising from `unifiedEmbedding n hn F σ` that is not
quasi-singular. -/
theorem exists_arisesFrom_not_isQuasiSingularHyperplane {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] (hndeg : 3 ≤ n ∨ ∃ c : F, c ≠ 0 ∧ c ≠ 1) (σ : F ≃+* F) :
    ∃ H : Set (PointHyperplaneFlag n F),
      (unifiedEmbedding n hn F σ).ArisesFrom H ∧ ¬ IsQuasiSingularHyperplane n F H := by
  let i₀ : Fin (n + 1) := ⟨0, by omega⟩
  let i₁ : Fin (n + 1) := ⟨1, by omega⟩
  let i₂ : Fin (n + 1) := ⟨2, by omega⟩
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) F := Matrix.single i₀ i₁ 1 + Matrix.single i₁ i₂ 1
  have hrk2 : ∀ c : F, 2 ≤ (M + c • 1).rank := two_le_rank_shift_nilpotent hn
  have hM1 : M ∉ F ∙ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) := fun hmem ↦ by
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hmem
    have h2 := hrk2 (-d)
    rw [show M + (-d) • 1 = 0 by rw [← hd, neg_smul, add_neg_cancel], Matrix.rank_zero] at h2
    omega
  have hM0 : M ≠ 0 := fun h0 ↦ hM1 (h0 ▸ Submodule.zero_mem _)
  refine ⟨matrixHyperplane M σ,
    (arisesFrom_unifiedEmbedding_matrixHyperplane hn hndeg hM0 fun _ ↦ hM1).1, ?_⟩
  by_cases hσ : σ = RingEquiv.refl F
  · subst hσ; rw [isQuasiSingularHyperplane_matrixHyperplane_refl_iff hn hM1]
    rintro ⟨c, hc⟩; have := hrk2 c; omega
  · rw [isQuasiSingularHyperplane_matrixHyperplane_iff_of_ne_refl hn hσ hM0]
    have h2 := hrk2 0; rw [zero_smul, add_zero] at h2; omega

/-- Under `[Nontrivial (F ≃+* F)]`, for every `σ : F ≃+* F` there exists a geometric hyperplane of
`lieFlagGeometry n hn F` arising from `unifiedEmbedding n hn F σ` that is not quasi-singular. -/
theorem exists_arisesFrom_not_isQuasiSingularHyperplane_of_nontrivial_aut {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] [Nontrivial (F ≃+* F)] (σ : F ≃+* F) :
    ∃ H : Set (PointHyperplaneFlag n F),
      (unifiedEmbedding n hn F σ).ArisesFrom H ∧ ¬ IsQuasiSingularHyperplane n F H :=
  exists_arisesFrom_not_isQuasiSingularHyperplane hn
    (Or.inr (exists_ne_zero_ne_one_of_nontrivial_aut (F := F))) σ

end MatrixHyperplanes

/-! ### Counterexamples over $(n, \mathbb{F}) = (2, \mathbb{F}_2)$ on `naturalEmbedding` -/

section FanoEmbeddingCounterexamples

/-- The matrix $E_{1,2} + E_{2,0} \in M_3(\mathbb{F}_2)$ whose null-traced orthogonal hyperplane
cuts out `fanoCounterexampleHyperplane`. -/
def fanoMatrix : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![![0, 0, 0], ![0, 0, 1], ![1, 0, 0]]

theorem fanoMatrix_def : fanoMatrix = Matrix.of ![![0, 0, 0], ![0, 0, 1], ![1, 0, 0]] := by
  unfold fanoMatrix; rfl

private lemma nz_zmod2_one {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c <;> [exact absurd rfl hc; rfl]

private lemma mk_rep_zmod2 {x : StdVec 2 (ZMod 2)} (hx : x ≠ 0) :
    (Projectivization.mk (ZMod 2) x hx).rep = x := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) x hx
  rw [Units.smul_def, nz_zmod2_one c.ne_zero, one_smul] at hc; exact hc.symm

private lemma matrixHyperplane_fanoMatrix_eq :
    matrixHyperplane fanoMatrix (RingEquiv.refl (ZMod 2)) = fanoCounterexampleHyperplane := by
  ext P; obtain ⟨x, α, hx, hα, hinc, rfl⟩ := P.exists_vec_rep
  rw [mem_matrixHyperplane_mkOfVec_iff, fanoCounterexampleHyperplane_def, Set.mem_ofPred_eq]
  have hmul : dotProduct α (fanoMatrix.mulVec
      (vecMap (RingEquiv.refl (ZMod 2)).toRingHom x)) = fanoForm α x := by
    simp [fanoMatrix_def, fanoForm_def, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  rw [hmul]
  refine ⟨fun hf ↦ ⟨α, hα, rfl, by rwa [PointHyperplaneFlag.mkOfVec_point, mk_rep_zmod2 hx]⟩, ?_⟩
  rintro ⟨β, hβ, hker, hf⟩
  obtain ⟨c, hc⟩ := (kerHyperplane_eq_iff hα hβ).mp hker
  rw [Units.smul_def, nz_zmod2_one c.ne_zero, one_smul] at hc; subst hc
  rwa [PointHyperplaneFlag.mkOfVec_point, mk_rep_zmod2 hx] at hf

private lemma fanoMatrix_notMem_span_one :
    fanoMatrix ∉ (ZMod 2) ∙ (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
  intro hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  rw [fanoMatrix_def] at hc
  have h12 := congr_fun (congr_fun hc 1) 2
  revert c h12; decide

private lemma fanoCounterexample_subset_quasiSingular :
    let aVec : StdVec 2 (ZMod 2) := ![0, 1, 1]
    let AVec : StdVec 2 (ZMod 2) := ![0, 0, 1]
    have ha0 : aVec ≠ 0 := by decide
    have hA0 : AVec ≠ 0 := by decide
    fanoCounterexampleHyperplane ⊂
      quasiSingularHyperplane (Projectivization.mk (ZMod 2) aVec ha0) (kerHyperplane AVec hA0) := by
  intro aVec AVec ha0 hA0
  refine ⟨fun P hP ↦ ?_, fun hQsub ↦ ?_⟩
  · obtain ⟨x, α, hx, hα, hinc, rfl⟩ := P.exists_vec_rep
    rw [← matrixHyperplane_fanoMatrix_eq, mem_matrixHyperplane_mkOfVec_iff, fanoMatrix_def] at hP
    rw [mem_quasiSingularHyperplane_iff, PointHyperplaneFlag.mkOfVec_point,
      PointHyperplaneFlag.mkOfVec_hyperplane, mk_mem_kerHyperplane_iff hA0 hx,
      mk_mem_kerHyperplane_iff hα ha0]
    dsimp only [aVec, AVec]; revert x α hx hα hinc hP; decide
  · let x₀ : StdVec 2 (ZMod 2) := ![1, 0, 0]; let α₀ : StdVec 2 (ZMod 2) := ![0, 1, 1]
    have hx₀ : x₀ ≠ 0 := by decide
    have hα₀ : α₀ ≠ 0 := by decide
    have hinc₀ : α₀ ⬝ᵥ x₀ = 0 := by decide
    have hP₀Q : PointHyperplaneFlag.mkOfVec hx₀ hα₀ hinc₀ ∈
        quasiSingularHyperplane (Projectivization.mk (ZMod 2) aVec ha0) (kerHyperplane AVec hA0) :=
      Or.inl ((mk_mem_kerHyperplane_iff hA0 hx₀).mpr (by decide))
    have hP₀F : PointHyperplaneFlag.mkOfVec hx₀ hα₀ hinc₀ ∈
        matrixHyperplane fanoMatrix (RingEquiv.refl (ZMod 2)) :=
      matrixHyperplane_fanoMatrix_eq.symm ▸ hQsub hP₀Q
    rw [mem_matrixHyperplane_mkOfVec_iff, fanoMatrix_def] at hP₀F
    dsimp only [x₀, α₀] at hP₀F; revert hP₀F; decide

/-- On `(n, F) = (2, ZMod 2)`, `fanoCounterexampleHyperplane` does not arise from
`naturalEmbedding 2 le_rfl (ZMod 2)` even though it is the preimage of a projective hyperplane. -/
theorem not_arisesFrom_naturalEmbedding_fanoCounterexampleHyperplane :
    ¬ (naturalEmbedding 2 le_rfl (ZMod 2)).ArisesFrom fanoCounterexampleHyperplane := by
  intro harNat
  have har := (embeddingIso_unifiedEmbedding_refl 2 le_rfl (ZMod 2)).arisesFrom_iff.mpr harNat
  let ε := unifiedEmbedding 2 le_rfl (ZMod 2) (RingEquiv.refl (ZMod 2))
  let ℋ_F := ((matrixPerp fanoMatrix).comap
    (unifiedSubmodule 2 (ZMod 2) (RingEquiv.refl (ZMod 2))).subtype).projectivization
  have hℋ_F : IsProjHyperplane ℋ_F := isProjHyperplane_comap_matrixPerp
    (by rw [fanoMatrix_def]; decide) fun _ ↦ fanoMatrix_notMem_span_one
  have hpre_F : ε ⁻¹' (ℋ_F : Set _) = fanoCounterexampleHyperplane :=
    (preimage_unifiedEmbedding_matrixPerp le_rfl fanoMatrix _).trans matrixHyperplane_fanoMatrix_eq
  have hspan_F : Projectivization.Subspace.span (ε '' fanoCounterexampleHyperplane) = ℋ_F := by
    rw [← hpre_F, Set.image_preimage_eq_inter_range]
    exact (ε.arisesFrom_preimage_iff hℋ_F).mp (hpre_F ▸ har)
  let aVec : StdVec 2 (ZMod 2) := ![0, 1, 1]; let AVec : StdVec 2 (ZMod 2) := ![0, 0, 1]
  have ha0 : aVec ≠ 0 := by decide
  have hA0 : AVec ≠ 0 := by decide
  let Q := quasiSingularHyperplane (Projectivization.mk (ZMod 2) aVec ha0) (kerHyperplane AVec hA0)
  have hssub : fanoCounterexampleHyperplane ⊂ Q := fanoCounterexample_subset_quasiSingular
  have harQ := (arisesFrom_unifiedEmbedding_quasiSingularHyperplane le_rfl ha0 hA0
    (RingEquiv.refl (ZMod 2))).1
  have hle : ℋ_F ≤ Projectivization.Subspace.span (ε '' Q) := hspan_F ▸
    Projectivization.Subspace.span_le_subspace_iff.mpr
      ((Set.image_mono hssub.1).trans (Projectivization.Subspace.subset_span _))
  have hℋ_eq : ℋ_F = Projectivization.Subspace.span (ε '' Q) := by
    by_contra hne; exact harQ.2.1.ne_top (hℋ_F.eq_top_of_lt (lt_of_le_of_ne hle hne))
  have hset_eq : fanoCounterexampleHyperplane = Q := by rw [← hpre_F, hℋ_eq, ← harQ.2.2]
  exact hssub.2 hset_eq.symm.subset

/-- Counterexample on `(n, F) = (2, ZMod 2)` showing that a projective-hyperplane preimage under
`naturalEmbedding 2 le_rfl (ZMod 2)` need not arise from `naturalEmbedding 2 le_rfl (ZMod 2)`. -/
theorem exists_projHyperplane_preimage_not_arisesFrom_naturalEmbedding :
    ∃ ℋ : Projectivization.Subspace (ZMod 2) (tracelessSubmodule 2 (ZMod 2)),
      IsProjHyperplane ℋ ∧
        naturalEmbedding 2 le_rfl (ZMod 2) ⁻¹' (ℋ : Set _) = fanoCounterexampleHyperplane ∧
        ¬ (naturalEmbedding 2 le_rfl (ZMod 2)).ArisesFrom
          (naturalEmbedding 2 le_rfl (ZMod 2) ⁻¹' (ℋ : Set _)) := by
  let ℋ := ((matrixPerp fanoMatrix).comap (tracelessSubmodule 2 (ZMod 2)).subtype).projectivization
  have hℋ : IsProjHyperplane ℋ := by
    have h := isProjHyperplane_comap_matrixPerp (σ := RingEquiv.refl (ZMod 2))
      (M := fanoMatrix) (by rw [fanoMatrix_def]; decide) fun _ ↦ fanoMatrix_notMem_span_one
    rwa [unifiedSubmodule_refl] at h
  have hpre : naturalEmbedding 2 le_rfl (ZMod 2) ⁻¹' (ℋ : Set _) = fanoCounterexampleHyperplane :=
    (preimage_naturalEmbedding_matrixPerp le_rfl fanoMatrix).trans matrixHyperplane_fanoMatrix_eq
  exact ⟨ℋ, hℋ, hpre, hpre ▸ not_arisesFrom_naturalEmbedding_fanoCounterexampleHyperplane⟩

/-- The rank-3 traceless matrix $E_{0,0} + E_{0,1} + E_{1,0} + E_{2,2} \in M_3^0(\mathbb{F}_2)$
spanning the quotient kernel in the $(2, \mathbb{F}_2)$ quotient counterexample. -/
def fanoQuotientMatrix : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1]]

theorem fanoQuotientMatrix_def :
    fanoQuotientMatrix = Matrix.of ![![1, 1, 0], ![1, 0, 0], ![0, 0, 1]] := by
  unfold fanoQuotientMatrix; rfl

private lemma zmod2_rank_eq_three_of_rightInv
    {M M_inv : Matrix (Fin 3) (Fin 3) (ZMod 2)} (hmul : M * M_inv = 1) :
    M.rank = 3 := by
  have hsurj : LinearMap.range M.mulVecLin = ⊤ := eq_top_iff.mpr fun v _ ↦
    ⟨M_inv.mulVec v, by
      change M.mulVec (M_inv.mulVec v) = v
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]⟩
  change Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) = 3
  rw [hsurj, finrank_top, Module.finrank_fin_fun]

private lemma zmod2_definesQuotient_of_rightInv
    {W : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2))}
    (ε : ProjEmbedding (lieFlagGeometry 2 le_rfl (ZMod 2)) (ZMod 2) W)
    (hrk1 : ∀ P : PointHyperplaneFlag 2 (ZMod 2),
      (((ε P).rep : W) : Matrix (Fin 3) (Fin 3) (ZMod 2)).rank = 1)
    {M M_inv : Matrix (Fin 3) (Fin 3) (ZMod 2)} (hM : M ∈ W) (hmul : M * M_inv = 1) :
    ε.DefinesQuotient (((ZMod 2) ∙ (⟨M, hM⟩ : W)).projectivization) := by
  have hM_rk : M.rank = 3 := zmod2_rank_eq_three_of_rightInv hmul
  rw [ε.definesQuotient_iff_disjoint_submodule]
  intro P Q
  rw [Projectivization.Subspace.submodule.apply_symm_apply, disjoint_iff, Submodule.eq_bot_iff]
  intro u ⟨huK, huPQ⟩; by_contra hu0
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp huK
  have hc1 : c = 1 := nz_zmod2_one (fun h0 ↦ hu0 (by rw [h0, zero_smul]))
  rw [hc1, one_smul,
    Projectivization.submodule_eq (ε P), Projectivization.submodule_eq (ε Q)] at huPQ
  obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp huPQ
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  obtain ⟨x₁, α₁, hx₁, _, hX₁⟩ := isPureMatrix_iff_rank_eq_one.mpr (hrk1 P)
  obtain ⟨x₂, α₂, hx₂, _, hX₂⟩ := isPureMatrix_iff_rank_eq_one.mpr (hrk1 Q)
  have hval : a • rankOneMatrix x₁ α₁ + b • rankOneMatrix x₂ α₂ = M := by
    rw [← hX₁, ← hX₂]; exact congrArg Subtype.val hsum
  have hrange : LinearMap.range M.mulVecLin ≤ ((ZMod 2) ∙ x₁) ⊔ ((ZMod 2) ∙ x₂) := by
    rintro _ ⟨v, rfl⟩
    change M.mulVec v ∈ _
    rw [← hval, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      rankOneMatrix_mulVec, rankOneMatrix_mulVec, smul_smul, smul_smul]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have hle1 : M.rank ≤
      Module.finrank (ZMod 2) (((ZMod 2) ∙ x₁) ⊔ ((ZMod 2) ∙ x₂) : Submodule _ _) :=
    Submodule.finrank_mono hrange
  have hle2 := Submodule.finrank_sup_add_finrank_inf_eq ((ZMod 2) ∙ x₁) ((ZMod 2) ∙ x₂)
  rw [hM_rk] at hle1
  rw [finrank_span_singleton hx₁, finrank_span_singleton hx₂] at hle2; omega

/-- Counterexample on `(n, F) = (2, ZMod 2)` showing that a geometric hyperplane can arise from a
quotient `(naturalEmbedding 2 le_rfl (ZMod 2)).quotient K hK` without arising from
`naturalEmbedding 2 le_rfl (ZMod 2)` and without `K` lying in the span of its image. -/
theorem exists_quotient_arisesFrom_not_arisesFrom_naturalEmbedding :
    let ε₀ := naturalEmbedding 2 le_rfl (ZMod 2)
    ∃ (K : Projectivization.Subspace (ZMod 2) (tracelessSubmodule 2 (ZMod 2)))
      (hK : ε₀.DefinesQuotient K),
      (ε₀.quotient K hK).ArisesFrom fanoCounterexampleHyperplane ∧
        ¬ ε₀.ArisesFrom fanoCounterexampleHyperplane ∧
        ¬ (K ≤ Projectivization.Subspace.span (ε₀ '' fanoCounterexampleHyperplane)) := by
  intro ε₀
  have hK_tr : fanoQuotientMatrix ∈ tracelessSubmodule 2 (ZMod 2) := by
    rw [mem_tracelessSubmodule_iff, fanoQuotientMatrix_def]; decide
  let k₀ : tracelessSubmodule 2 (ZMod 2) := ⟨fanoQuotientMatrix, hK_tr⟩
  let K : Projectivization.Subspace (ZMod 2) (tracelessSubmodule 2 (ZMod 2)) :=
    ((ZMod 2) ∙ k₀).projectivization
  have hK_rk : fanoQuotientMatrix.rank = 3 := by
    let K_inv : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![![0, 1, 0], ![1, 1, 0], ![0, 0, 1]]
    exact zmod2_rank_eq_three_of_rightInv (M_inv := K_inv) (by rw [fanoQuotientMatrix_def]; decide)
  have hK : ε₀.DefinesQuotient K := by
    let K_inv : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![![0, 1, 0], ![1, 1, 0], ![0, 0, 1]]
    exact zmod2_definesQuotient_of_rightInv ε₀ (rank_coe_rep_naturalEmbedding le_rfl) hK_tr
      (M_inv := K_inv) (by rw [fanoQuotientMatrix_def]; decide)
  let ℋ_F :=
    ((matrixPerp fanoMatrix).comap (tracelessSubmodule 2 (ZMod 2)).subtype).projectivization
  have hℋ_F : IsProjHyperplane ℋ_F := by
    have h := isProjHyperplane_comap_matrixPerp (σ := RingEquiv.refl (ZMod 2))
      (M := fanoMatrix) (by rw [fanoMatrix_def]; decide) fun _ ↦ fanoMatrix_notMem_span_one
    rwa [unifiedSubmodule_refl] at h
  have hpre_F : ε₀ ⁻¹' (ℋ_F : Set _) = fanoCounterexampleHyperplane :=
    (preimage_naturalEmbedding_matrixPerp le_rfl fanoMatrix).trans matrixHyperplane_fanoMatrix_eq
  let S_F := Projectivization.Subspace.span (ε₀ '' fanoCounterexampleHyperplane)
  have hSF_le_HF : S_F ≤ ℋ_F := Projectivization.Subspace.span_le_subspace_iff.mpr <| by
    rintro _ ⟨P, hPF, rfl⟩; exact show P ∈ ε₀ ⁻¹' (ℋ_F : Set _) from hpre_F.symm ▸ hPF
  have hk₀_in_HF : k₀ ∈ ℋ_F.submodule := by
    rw [Projectivization.Subspace.submodule.apply_symm_apply, Submodule.mem_comap,
      Submodule.coe_subtype, mem_matrixPerp_iff, saturationForm_apply,
      show (k₀ : Matrix (Fin 3) (Fin 3) (ZMod 2)) = fanoQuotientMatrix from rfl,
      fanoMatrix_def, fanoQuotientMatrix_def]; decide
  have hK_le_HF : K ≤ ℋ_F := by
    rw [← Projectivization.Subspace.submodule.le_iff_le,
      Projectivization.Subspace.submodule.apply_symm_apply]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr hk₀_in_HF
  have hk₀_not_SF : k₀ ∉ S_F.submodule := by
    let aVec : StdVec 2 (ZMod 2) := ![0, 1, 1]; let AVec : StdVec 2 (ZMod 2) := ![0, 0, 1]
    have ha0 : aVec ≠ 0 := by decide
    have hA0 : AVec ≠ 0 := by decide
    let ℋ_Q := ((matrixPerp (rankOneMatrix aVec AVec)).comap
      (tracelessSubmodule 2 (ZMod 2)).subtype).projectivization
    have hpre_Q := (preimage_naturalEmbedding_matrixPerp le_rfl _).trans
      (matrixHyperplane_rankOneMatrix_refl ha0 hA0)
    have hSF_le_HQ : S_F ≤ ℋ_Q := Projectivization.Subspace.span_le_subspace_iff.mpr <| by
      rintro _ ⟨P, hPF, rfl⟩
      exact show P ∈ ε₀ ⁻¹' (ℋ_Q : Set _) from
        hpre_Q.symm ▸ (fanoCounterexample_subset_quasiSingular.1 hPF)
    intro hkSF
    have hkHQ := Projectivization.Subspace.submodule.monotone hSF_le_HQ hkSF
    rw [Projectivization.Subspace.submodule.apply_symm_apply, Submodule.mem_comap,
      Submodule.coe_subtype, mem_matrixPerp_iff, saturationForm_apply,
      show (k₀ : Matrix (Fin 3) (Fin 3) (ZMod 2)) = fanoQuotientMatrix from rfl,
      fanoQuotientMatrix_def] at hkHQ
    dsimp only [aVec, AVec] at hkHQ; revert hkHQ; decide
  have hnot_K_le : ¬ (K ≤ S_F) := fun hle ↦ hk₀_not_SF <|
    Projectivization.Subspace.submodule.monotone hle <| by
      rw [Projectivization.Subspace.submodule.apply_symm_apply]
      exact Submodule.mem_span_singleton_self k₀
  have hSF_fin6 : 6 ≤ Module.finrank (ZMod 2) S_F.submodule := by
    let xs : Fin 6 → StdVec 2 (ZMod 2) :=
      ![![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1]]
    let αs : Fin 6 → StdVec 2 (ZMod 2) :=
      ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1]]
    have hxs : ∀ i, xs i ≠ 0 := by decide
    have hαs : ∀ i, αs i ≠ 0 := by decide
    have hincs : ∀ i, αs i ⬝ᵥ xs i = 0 := by decide
    have hmemF : ∀ i, PointHyperplaneFlag.mkOfVec (hxs i) (hαs i) (hincs i) ∈
        fanoCounterexampleHyperplane := fun i ↦ by
      rw [← matrixHyperplane_fanoMatrix_eq, mem_matrixHyperplane_mkOfVec_iff, fanoMatrix_def]
      dsimp only [xs, αs]; revert i; decide
    let vs : Fin 6 → S_F.submodule := fun i ↦
      ⟨⟨rankOneMatrix (xs i) (αs i), rankOneMatrix_mem_tracelessSubmodule (hincs i)⟩, by
        have hp : ε₀ (PointHyperplaneFlag.mkOfVec (hxs i) (hαs i) (hincs i)) ∈ S_F :=
          Projectivization.Subspace.subset_span _ ⟨_, hmemF i, rfl⟩
        rw [naturalEmbedding_mkOfVec] at hp
        exact (Projectivization.Subspace.mem_submodule_iff _ _).mpr hp⟩
    let L_inc : S_F.submodule →ₗ[ZMod 2] Matrix (Fin 3) (Fin 3) (ZMod 2) :=
      (tracelessSubmodule 2 (ZMod 2)).subtype.comp S_F.submodule.subtype
    have hli : LinearIndependent (ZMod 2) vs := by
      apply LinearIndependent.of_comp L_inc; rw [Fintype.linearIndependent_iff]; intro g hg
      have hmat : ∑ i : Fin 6, g i • rankOneMatrix (xs i) (αs i) = 0 := hg
      have hg5 : g 5 = 0 := by
        simpa [Fin.sum_univ_six, xs, αs] using congr_fun (congr_fun hmat 0) 2
      have hg4 : g 4 = 0 := by
        simpa [Fin.sum_univ_six, xs, αs, hg5] using congr_fun (congr_fun hmat 0) 0
      have hg0 : g 0 = 0 := by
        simpa [Fin.sum_univ_six, xs, αs, hg4, hg5] using congr_fun (congr_fun hmat 0) 1
      have hg1 : g 1 = 0 := by
        simpa [Fin.sum_univ_six, xs, αs, hg4] using congr_fun (congr_fun hmat 1) 0
      have hg2 : g 2 = 0 := by
        simpa [Fin.sum_univ_six, xs, αs] using congr_fun (congr_fun hmat 1) 2
      have hg3 : g 3 = 0 := by
        simpa [Fin.sum_univ_six, xs, αs, hg5] using congr_fun (congr_fun hmat 2) 0
      intro i; fin_cases i <;> assumption
    simpa [Fintype.card_fin] using LinearIndependent.fintype_card_le_finrank hli
  have hHF_fin7 : Module.finrank (ZMod 2) ℋ_F.submodule = 7 := by
    have hsum := Submodule.finrank_quotient_add_finrank ℋ_F.submodule
    rw [isProjHyperplane_iff_finrank_quotient_eq_one.mp hℋ_F, finrank_tracelessSubmodule] at hsum
    omega
  have hlt_sup : S_F.submodule < (S_F ⊔ K).submodule := by
    rw [map_sup Projectivization.Subspace.submodule]
    refine lt_of_le_of_ne le_sup_left fun hEq ↦ hk₀_not_SF ?_
    have hk_in : k₀ ∈ S_F.submodule ⊔ K.submodule := Submodule.mem_sup_right <| by
      rw [Projectivization.Subspace.submodule.apply_symm_apply]
      exact Submodule.mem_span_singleton_self k₀
    rwa [← hEq] at hk_in
  have hsup_eq : S_F ⊔ K = ℋ_F := by
    apply Projectivization.Subspace.submodule.injective
    have hle_sup := Projectivization.Subspace.submodule.monotone (sup_le hSF_le_HF hK_le_HF)
    have hlt_fin := Submodule.finrank_lt_finrank_of_lt hlt_sup
    have hle_fin := Submodule.finrank_mono hle_sup
    exact Submodule.eq_of_le_of_finrank_eq hle_sup (by omega)
  refine ⟨K, hK, ?_, not_arisesFrom_naturalEmbedding_fanoCounterexampleHyperplane, hnot_K_le⟩
  rw [ε₀.arisesFrom_quotient_iff hK, hsup_eq]
  exact ⟨isGeometricHyperplane_fanoCounterexampleHyperplane, hℋ_F, hpre_F.symm⟩

/-- The rank-3 traceless invertible matrix
$E_{0,0} + E_{0,1} + E_{1,1} + E_{1,2} + E_{2,0} \in M_3^0(\mathbb{F}_2)$
used in the $(2, \mathbb{F}_2)$ counterexample to Remark 4 (`main.tex:655-657`). -/
def fanoRemark4Matrix : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 0, 0]]

theorem fanoRemark4Matrix_def :
    fanoRemark4Matrix = Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 0, 0]] := by
  unfold fanoRemark4Matrix; rfl

private lemma zmod2_not_arisesFrom_quotient_fano
    {W : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2))}
    (ε : ProjEmbedding (lieFlagGeometry 2 le_rfl (ZMod 2)) (ZMod 2) W)
    (aVec AVec : StdVec 2 (ZMod 2)) (ha0 : aVec ≠ 0) (hA0 : AVec ≠ 0)
    (hℋ_Q : IsProjHyperplane
      (((matrixPerp (rankOneMatrix aVec AVec)).comap W.subtype).projectivization))
    (hpre_Q : ε ⁻¹'
      (((matrixPerp (rankOneMatrix aVec AVec)).comap W.subtype).projectivization : Set _) =
      quasiSingularHyperplane (Projectivization.mk (ZMod 2) aVec ha0) (kerHyperplane AVec hA0))
    (hQ : fanoCounterexampleHyperplane ⊂
      quasiSingularHyperplane (Projectivization.mk (ZMod 2) aVec ha0) (kerHyperplane AVec hA0))
    {M : Matrix (Fin 3) (Fin 3) (ZMod 2)} (hM : M ∈ W)
    (hKM : ε.DefinesQuotient (((ZMod 2) ∙ (⟨M, hM⟩ : W)).projectivization))
    (hperp : M ∈ matrixPerp (rankOneMatrix aVec AVec)) :
    ¬ (ε.quotient (((ZMod 2) ∙ (⟨M, hM⟩ : W)).projectivization) hKM).ArisesFrom
      fanoCounterexampleHyperplane := by
  let K := ((ZMod 2) ∙ (⟨M, hM⟩ : W)).projectivization
  let ℋ_Q := ((matrixPerp (rankOneMatrix aVec AVec)).comap W.subtype).projectivization
  let S_F := Projectivization.Subspace.span (ε '' fanoCounterexampleHyperplane)
  have hSF_le_HQ : S_F ≤ ℋ_Q := Projectivization.Subspace.span_le_subspace_iff.mpr <| by
    rintro _ ⟨P, hPF, rfl⟩
    exact show P ∈ ε ⁻¹' (ℋ_Q : Set _) from hpre_Q.symm ▸ hQ.1 hPF
  have hK_le_HQ : K ≤ ℋ_Q := by
    rw [← Projectivization.Subspace.submodule.le_iff_le]
    dsimp only [K, ℋ_Q]
    rw [Projectivization.Subspace.submodule.apply_symm_apply,
      Projectivization.Subspace.submodule.apply_symm_apply, Submodule.span_singleton_le_iff_mem,
      Submodule.mem_comap, Submodule.coe_subtype]
    exact hperp
  intro har
  obtain ⟨_, hProjSup, hPreSup⟩ := (ε.arisesFrom_quotient_iff hKM).mp har
  have hsup_eq : S_F ⊔ K = ℋ_Q := by
    by_contra hne
    exact hℋ_Q.ne_top (hProjSup.2 ℋ_Q (lt_of_le_of_ne (sup_le hSF_le_HQ hK_le_HQ) hne))
  have hset : fanoCounterexampleHyperplane =
      quasiSingularHyperplane (Projectivization.mk (ZMod 2) aVec ha0) (kerHyperplane AVec hA0) := by
    rw [hPreSup, hsup_eq, hpre_Q]
  exact hQ.2 hset.symm.subset

/-- Counterexample on `(n, F) = (2, ZMod 2)` refuting the unrestricted general matrix statement
of **Remark 4** (`main.tex:655-657`): `fanoRemark4Matrix` (`M ≠ 0`, `M.rank = 3`, defining a
quotient `[M]` of `unifiedEmbedding 2 le_rfl (ZMod 2) refl`) and `fanoMatrix` (`N ≠ 0`,
`N ∉ F ∙ 1`) satisfy `saturationForm 2 (ZMod 2) N M = 0`, yet `matrixHyperplane N refl` does not
arise from `(unifiedEmbedding 2 le_rfl (ZMod 2) refl).quotient [M]`. -/
theorem exists_quotient_matrixHyperplane_saturationForm_zero_not_arisesFrom :
    let ε := unifiedEmbedding 2 le_rfl (ZMod 2) (RingEquiv.refl (ZMod 2))
    ∃ (M N : Matrix (Fin 3) (Fin 3) (ZMod 2))
      (hM_mem : M ∈ unifiedSubmodule 2 (ZMod 2) (RingEquiv.refl (ZMod 2)))
      (hKM : ε.DefinesQuotient
        (((ZMod 2) ∙ (⟨M, hM_mem⟩ :
          unifiedSubmodule 2 (ZMod 2) (RingEquiv.refl (ZMod 2)))).projectivization)),
      M ≠ 0 ∧ N ≠ 0 ∧ N ∉ (ZMod 2) ∙ (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) ∧
        saturationForm 2 (ZMod 2) N M = 0 ∧
        ¬ (ε.quotient
            (((ZMod 2) ∙ (⟨M, hM_mem⟩ :
              unifiedSubmodule 2 (ZMod 2) (RingEquiv.refl (ZMod 2)))).projectivization)
            hKM).ArisesFrom (matrixHyperplane N (RingEquiv.refl (ZMod 2))) := by
  intro ε
  have hM_mem : fanoRemark4Matrix ∈ unifiedSubmodule 2 (ZMod 2) (RingEquiv.refl (ZMod 2)) := by
    rw [mem_unifiedSubmodule_iff]; intro _; rw [fanoRemark4Matrix_def]; decide
  let M_inv : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![![0, 0, 1], ![1, 0, 1], ![1, 1, 1]]
  have hKM : ε.DefinesQuotient
      (((ZMod 2) ∙ (⟨fanoRemark4Matrix, hM_mem⟩ :
        unifiedSubmodule 2 (ZMod 2) (RingEquiv.refl (ZMod 2)))).projectivization) :=
    zmod2_definesQuotient_of_rightInv ε (rank_coe_rep_unifiedEmbedding le_rfl _) hM_mem
      (M_inv := M_inv) (by rw [fanoRemark4Matrix_def]; decide)
  have hM0 : fanoRemark4Matrix ≠ 0 := by rw [fanoRemark4Matrix_def]; decide
  have hN0 : fanoMatrix ≠ 0 := by rw [fanoMatrix_def]; decide
  have hsat : saturationForm 2 (ZMod 2) fanoMatrix fanoRemark4Matrix = 0 := by
    rw [saturationForm_apply, fanoMatrix_def, fanoRemark4Matrix_def]; decide
  let aVec : StdVec 2 (ZMod 2) := ![0, 1, 1]; let AVec : StdVec 2 (ZMod 2) := ![0, 0, 1]
  have ha0 : aVec ≠ 0 := by decide
  have hA0 : AVec ≠ 0 := by decide
  have hℋ_Q : IsProjHyperplane
      (((matrixPerp (rankOneMatrix aVec AVec)).comap
        (unifiedSubmodule 2 (ZMod 2) (RingEquiv.refl (ZMod 2))).subtype).projectivization) :=
    isProjHyperplane_comap_matrixPerp (rankOneMatrix_eq_zero_iff.not.mpr (not_or.mpr ⟨ha0, hA0⟩))
      fun _ ↦ rankOneMatrix_notMem_span_one le_rfl ha0 hA0
  have hpre_Q := (preimage_unifiedEmbedding_matrixPerp le_rfl (rankOneMatrix aVec AVec)
    (RingEquiv.refl (ZMod 2))).trans (matrixHyperplane_rankOneMatrix_refl ha0 hA0)
  have hperp : fanoRemark4Matrix ∈ matrixPerp (rankOneMatrix aVec AVec) := by
    rw [mem_matrixPerp_iff, saturationForm_apply, fanoRemark4Matrix_def]
    dsimp only [aVec, AVec]; decide
  refine ⟨fanoRemark4Matrix, fanoMatrix, hM_mem, hKM, hM0, hN0, fanoMatrix_notMem_span_one,
    hsat, ?_⟩
  rw [matrixHyperplane_fanoMatrix_eq]
  exact zmod2_not_arisesFrom_quotient_fano ε aVec AVec ha0 hA0 hℋ_Q hpre_Q
    fanoCounterexample_subset_quasiSingular hM_mem hKM hperp

/-- Natural-embedding counterpart of
`exists_quotient_matrixHyperplane_saturationForm_zero_not_arisesFrom` on `(n, F) = (2, ZMod 2)`. -/
theorem exists_natural_quotient_saturationForm_zero_not_arisesFrom :
    let ε₀ := naturalEmbedding 2 le_rfl (ZMod 2)
    ∃ (M N : Matrix (Fin 3) (Fin 3) (ZMod 2))
      (hM_mem : M ∈ tracelessSubmodule 2 (ZMod 2))
      (hKM : ε₀.DefinesQuotient
        (((ZMod 2) ∙ (⟨M, hM_mem⟩ : tracelessSubmodule 2 (ZMod 2))).projectivization)),
      M ≠ 0 ∧ N ≠ 0 ∧ N ∉ (ZMod 2) ∙ (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) ∧
        saturationForm 2 (ZMod 2) N M = 0 ∧
        ¬ (ε₀.quotient
            (((ZMod 2) ∙ (⟨M, hM_mem⟩ : tracelessSubmodule 2 (ZMod 2))).projectivization)
            hKM).ArisesFrom (matrixHyperplane N (RingEquiv.refl (ZMod 2))) := by
  intro ε₀
  have hM_mem : fanoRemark4Matrix ∈ tracelessSubmodule 2 (ZMod 2) := by
    rw [mem_tracelessSubmodule_iff, fanoRemark4Matrix_def]; decide
  let M_inv : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![![0, 0, 1], ![1, 0, 1], ![1, 1, 1]]
  have hKM : ε₀.DefinesQuotient
      (((ZMod 2) ∙ (⟨fanoRemark4Matrix, hM_mem⟩ :
        tracelessSubmodule 2 (ZMod 2))).projectivization) :=
    zmod2_definesQuotient_of_rightInv ε₀ (rank_coe_rep_naturalEmbedding le_rfl) hM_mem
      (M_inv := M_inv) (by rw [fanoRemark4Matrix_def]; decide)
  have hM0 : fanoRemark4Matrix ≠ 0 := by rw [fanoRemark4Matrix_def]; decide
  have hN0 : fanoMatrix ≠ 0 := by rw [fanoMatrix_def]; decide
  have hsat : saturationForm 2 (ZMod 2) fanoMatrix fanoRemark4Matrix = 0 := by
    rw [saturationForm_apply, fanoMatrix_def, fanoRemark4Matrix_def]; decide
  let aVec : StdVec 2 (ZMod 2) := ![0, 1, 1]; let AVec : StdVec 2 (ZMod 2) := ![0, 0, 1]
  have ha0 : aVec ≠ 0 := by decide
  have hA0 : AVec ≠ 0 := by decide
  have hℋ_Q : IsProjHyperplane
      (((matrixPerp (rankOneMatrix aVec AVec)).comap
        (tracelessSubmodule 2 (ZMod 2)).subtype).projectivization) := by
    have h := isProjHyperplane_comap_matrixPerp (σ := RingEquiv.refl (ZMod 2))
      (rankOneMatrix_eq_zero_iff.not.mpr (not_or.mpr ⟨ha0, hA0⟩))
      fun _ ↦ rankOneMatrix_notMem_span_one le_rfl ha0 hA0
    rwa [unifiedSubmodule_refl] at h
  have hpre_Q := (preimage_naturalEmbedding_matrixPerp le_rfl (rankOneMatrix aVec AVec)).trans
    (matrixHyperplane_rankOneMatrix_refl ha0 hA0)
  have hperp : fanoRemark4Matrix ∈ matrixPerp (rankOneMatrix aVec AVec) := by
    rw [mem_matrixPerp_iff, saturationForm_apply, fanoRemark4Matrix_def]
    dsimp only [aVec, AVec]; decide
  refine ⟨fanoRemark4Matrix, fanoMatrix, hM_mem, hKM, hM0, hN0, fanoMatrix_notMem_span_one,
    hsat, ?_⟩
  rw [matrixHyperplane_fanoMatrix_eq]
  exact zmod2_not_arisesFrom_quotient_fano ε₀ aVec AVec ha0 hA0 hℋ_Q hpre_Q
    fanoCounterexample_subset_quasiSingular hM_mem hKM hperp

end FanoEmbeddingCounterexamples

end Papers.arxiv_2306_17079
