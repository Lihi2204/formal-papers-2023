/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherwin Kouchekian, Boris Shektman, "On
   simultaneous similarity of families of commuting operators", arXiv:2305.01196 (v1),
   https://arxiv.org/abs/2305.01196v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2305_01196.Defs

import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Finite-Dimensional Syzygy Equivalence, Euclidean Matrix Bridge, and Counterexample

This module formalizes Sections 3 and 4 of Kouchekian and Shekhtman, *On simultaneous similarity of
families of commuting operators* (`arXiv:2305.01196v1`):

1. **Spanning sets and basis cyclicity**
   (`Papers.arxiv_2305_01196.polyTupleSubmodule_eq_top_of_span_eq_top`,
   `Papers.arxiv_2305_01196.isCyclicTuple_of_span_eq_top`,
   `Papers.arxiv_2305_01196.isCyclicTuple_of_basis`,
   `Papers.arxiv_2305_01196.isCyclicTuple_iff_polyTupleSubmodule_eq_top`,
   `Papers.arxiv_2305_01196.MatrixTuple.isCyclicTuple_of_basis`,
   `Papers.arxiv_2305_01196.MatrixTuple.isCyclicTuple_standardBasis`): every spanning $k$-tuple
   and every basis (including the standard basis of $\mathbb{C}^N$) is cyclic for every commuting
   operator or matrix $m$-tuple.
2. **Norm equivalence versus polynomial vanishing syzygy equality**
   (`Papers.arxiv_2305_01196.polyVanishingSet_eq_of_norm_polyTupleCombination_le`,
   `Papers.arxiv_2305_01196.exists_norm_polyTupleCombination_iff_polyVanishingSet_eq`,
   `Papers.arxiv_2305_01196.MatrixTuple.exists_norm_polyTupleCombination_iff_polyVanishingSet_eq`
   ): two-sided norm bounds on polynomial-tuple combinations force equality of polynomial
   vanishing sets on arbitrary normed spaces, and are equivalent to it in finite dimensions.
3. **Cayley–Hamilton infinitude of vanishing polynomials**
   (`Papers.arxiv_2305_01196.infinite_polyVanishingSet_of_finiteDimensional`,
   `Papers.arxiv_2305_01196.polyVanishingSet_ne_singleton_zero_of_finiteDimensional`,
   `Papers.arxiv_2305_01196.MatrixTuple.infinite_aeval_eq_zero`,
   `Papers.arxiv_2305_01196.MatrixTuple.infinite_polyVanishingSet`): Cayley–Hamilton produces
   infinitely many annihilating polynomials and syzygies when $m > 0$ and $k > 0$ in finite
   dimensions.
4. **Euclidean $\mathbb{C}^N$ and $N \times N$ matrix operator bridge**
   (`Papers.arxiv_2305_01196.MatrixTuple.areSimultaneouslySimilar_toEuclideanCLM_iff`,
   `Papers.arxiv_2305_01196.MatrixTuple.isCommutingTuple_toEuclideanCLM_iff`,
   `Papers.arxiv_2305_01196.MatrixTuple.polyTupleCombination`,
   `Papers.arxiv_2305_01196.MatrixTuple.polyTupleSubmodule`,
   `Papers.arxiv_2305_01196.MatrixTuple.IsCyclicTuple`,
   `Papers.arxiv_2305_01196.MatrixTuple.IsKCyclic`,
   `Papers.arxiv_2305_01196.MatrixTuple.polyVanishingSet`): transport between
   `Matrix (Fin N) (Fin N) ℂ` and `EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)` via
   `Matrix.toEuclideanCLM`.
5. **Simultaneously similar matrices failing norm equivalence at a shared cyclic basis**
   (`Papers.arxiv_2305_01196.MatrixTuple.example34MatrixA`,
   `Papers.arxiv_2305_01196.MatrixTuple.example34MatrixB`,
   `Papers.arxiv_2305_01196.MatrixTuple.example34MatrixS`,
   `Papers.arxiv_2305_01196.MatrixTuple.exists_units_conj_example34`,
   `Papers.arxiv_2305_01196.MatrixTuple.areSimultaneouslySimilar_example34`,
   `Papers.arxiv_2305_01196.MatrixTuple.example34_shared_cyclic_not_norm_equiv`): explicit
   $2 \times 2$ complex matrices $B = S A S^{-1}$ sharing the standard basis $(e_1, e_2)$ as a
   cyclic $2$-tuple whose polynomial vanishing sets differ at $(1, -z_1)$.

## Source correspondence

* `main.tex` (`arXiv:2305.01196v1`):
  - Section 3, lines 231–233: `MatrixTuple` bridge definitions and equivalences.
  - Section 3,  (lines 234–264):
    `exists_norm_polyTupleCombination_iff_polyVanishingSet_eq` and
    `MatrixTuple.exists_norm_polyTupleCombination_iff_polyVanishingSet_eq`.
  - Section 3, lines 310–312: `MatrixTuple.infinite_aeval_eq_zero`,
    `infinite_polyVanishingSet_of_finiteDimensional`, `MatrixTuple.infinite_polyVanishingSet`.
  - Section 3,  (lines 315–324):
    `MatrixTuple.example34_shared_cyclic_not_norm_equiv`.
  - Section 3, lines 318–319 and Section 4, lines 353–360:
    `isCyclicTuple_of_basis`, `MatrixTuple.isCyclicTuple_of_basis`,
    `MatrixTuple.isCyclicTuple_standardBasis`.

## Formalization notes

None in Section 3 or the finite-dimensional standard-basis cyclicity of Section 4 (see
`Papers/arxiv_2305_01196/README.md`, `## Formalization Notes`, for Section 4).
-/

public section

namespace Papers.arxiv_2305_01196

/-! ### 1. Spanning sets, bases, and finite-dimensional cyclicity on normed spaces -/

section NormedSpace

variable {m k : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Evaluating constant polynomials `j ↦ MvPolynomial.C (c j)` produces the linear combination
`∑ j, c j • u j`. -/
theorem polyTupleCombination_C {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (u : Fin k → X) (c : Fin k → ℂ) :
    polyTupleCombination hA u (fun j ↦ MvPolynomial.C (c j)) = ∑ j : Fin k, c j • u j := by
  rw [polyTupleCombination_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.aevalOfCommute_C, Algebra.algebraMap_eq_smul_one, smul_apply]
  rfl

/-- If the vectors `u : Fin k → X` span `X` over $\mathbb{C}$, then the polynomial-tuple subspace
`polyTupleSubmodule hA u` equals `⊤`. -/
theorem polyTupleSubmodule_eq_top_of_span_eq_top {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) {u : Fin k → X}
    (hu : Submodule.span ℂ (Set.range u) = ⊤) :
    polyTupleSubmodule hA u = ⊤ := by
  rw [eq_top_iff, ← hu, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact generator_mem_polyTupleSubmodule hA u i

/-- If `u : Fin k → X` spans `X` over $\mathbb{C}$, then `u` is a cyclic $k$-tuple for every
commuting $m$-tuple `A` on `X`. -/
theorem isCyclicTuple_of_span_eq_top {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) {u : Fin k → X}
    (hu : Submodule.span ℂ (Set.range u) = ⊤) :
    IsCyclicTuple hA u := by
  rw [isCyclicTuple_iff, polyTupleSubmodule_eq_top_of_span_eq_top hA hu]
  exact dense_univ

/-- Every $\mathbb{C}$-basis `b : Module.Basis (Fin k) ℂ X` is a cyclic $k$-tuple for every
commuting $m$-tuple `A` on `X`. -/
theorem isCyclicTuple_of_basis {A : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (b : Module.Basis (Fin k) ℂ X) :
    IsCyclicTuple hA b :=
  isCyclicTuple_of_span_eq_top hA b.span_eq

/-- On a finite-dimensional complex normed space `X`, `IsCyclicTuple hA u` is equivalent to
algebraic equality `polyTupleSubmodule hA u = ⊤`. -/
theorem isCyclicTuple_iff_polyTupleSubmodule_eq_top [FiniteDimensional ℂ X]
    {A : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A) (u : Fin k → X) :
    IsCyclicTuple hA u ↔ polyTupleSubmodule hA u = ⊤ := by
  rw [isCyclicTuple_iff, dense_iff_closure_eq,
    (polyTupleSubmodule hA u).isClosed_of_finiteDimensional.closure_eq, Submodule.coe_eq_univ]

/-! ### 2. Norm equivalence and polynomial vanishing syzygy sets -/

/-- On any complex normed space `X`, two-sided norm bounds between `polyTupleCombination hA u` and
`polyTupleCombination hB v` with positive constant `c > 0` imply equality of their polynomial
vanishing sets. -/
theorem polyVanishingSet_eq_of_norm_polyTupleCombination_le
    {A B : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (hB : IsCommutingTuple B)
    {u v : Fin k → X} {c : ℝ} (hc : 0 < c)
    (hnorm : ∀ p : Fin k → MvPolynomial (Fin m) ℂ,
      c⁻¹ * ‖polyTupleCombination hB v p‖ ≤ ‖polyTupleCombination hA u p‖ ∧
        ‖polyTupleCombination hA u p‖ ≤ c * ‖polyTupleCombination hB v p‖) :
    polyVanishingSet hA u = polyVanishingSet hB v := by
  ext p
  rw [mem_polyVanishingSet_iff, mem_polyVanishingSet_iff, ← polyTupleCombination_apply,
    ← polyTupleCombination_apply]
  refine ⟨fun hpA ↦ ?_, fun hpB ↦ ?_⟩
  · have hle := (hnorm p).1
    rw [hpA, norm_zero] at hle
    have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
    have hnormB : ‖polyTupleCombination hB v p‖ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact not_lt_of_ge hle (mul_pos hcinv hpos)
    exact norm_le_zero_iff.mp hnormB
  · have hle := (hnorm p).2
    rw [hpB, norm_zero, mul_zero] at hle
    exact norm_le_zero_iff.mp hle

/-- On a finite-dimensional complex normed space `X`, two-sided norm equivalence of
`polyTupleCombination hA u` and `polyTupleCombination hB v` is equivalent to equality of the
polynomial vanishing sets `polyVanishingSet hA u` and `polyVanishingSet hB v`. -/
theorem exists_norm_polyTupleCombination_iff_polyVanishingSet_eq [FiniteDimensional ℂ X]
    {A B : Fin m → (X →L[ℂ] X)}
    (hA : IsCommutingTuple A) (hB : IsCommutingTuple B)
    (u v : Fin k → X) :
    (∃ c : ℝ, 0 < c ∧ ∀ p : Fin k → MvPolynomial (Fin m) ℂ,
      c⁻¹ * ‖polyTupleCombination hB v p‖ ≤ ‖polyTupleCombination hA u p‖ ∧
        ‖polyTupleCombination hA u p‖ ≤ c * ‖polyTupleCombination hB v p‖) ↔
      polyVanishingSet hA u = polyVanishingSet hB v := by
  refine ⟨fun ⟨c, hc, hnorm⟩ ↦ polyVanishingSet_eq_of_norm_polyTupleCombination_le hA hB hc hnorm,
    fun hvan ↦ ?_⟩
  let fA := polyTupleCombination hA u
  let fB := polyTupleCombination hB v
  have hker : LinearMap.ker fA = LinearMap.ker fB := by
    ext p
    simpa only [fA, fB, LinearMap.mem_ker, polyTupleCombination_apply,
      ← mem_polyVanishingSet_iff] using Set.ext_iff.mp hvan p
  let e : LinearMap.range fA ≃ₗ[ℂ] LinearMap.range fB :=
    fA.quotKerEquivRange.symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans fB.quotKerEquivRange)
  have he_apply : ∀ p : Fin k → MvPolynomial (Fin m) ℂ,
      e ⟨fA p, LinearMap.mem_range_self fA p⟩ = ⟨fB p, LinearMap.mem_range_self fB p⟩ := by
    intro p
    apply Subtype.ext
    change (fB.quotKerEquivRange
      (Submodule.quotEquivOfEq _ _ hker
        (fA.quotKerEquivRange.symm ⟨fA p, LinearMap.mem_range_self fA p⟩)) : X) = fB p
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivRange_apply_mk]
  let eL : LinearMap.range fA ≃L[ℂ] LinearMap.range fB := e.toContinuousLinearEquiv
  let T : LinearMap.range fA →L[ℂ] LinearMap.range fB := eL.toContinuousLinearMap
  let Tinv : LinearMap.range fB →L[ℂ] LinearMap.range fA := eL.symm.toContinuousLinearMap
  let c : ℝ := max 1 (max ‖T‖ ‖Tinv‖)
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hT_le : ‖T‖ ≤ c := le_trans (le_max_left ‖T‖ ‖Tinv‖) (le_max_right 1 _)
  have hTinv_le : ‖Tinv‖ ≤ c := le_trans (le_max_right ‖T‖ ‖Tinv‖) (le_max_right 1 _)
  refine ⟨c, hc, fun p ↦ ?_⟩
  let xA : LinearMap.range fA := ⟨fA p, LinearMap.mem_range_self fA p⟩
  let xB : LinearMap.range fB := ⟨fB p, LinearMap.mem_range_self fB p⟩
  have hxB : T xA = xB := he_apply p
  have hxA : Tinv xB = xA := by
    change eL.symm xB = xA
    rw [← hxB]
    exact eL.symm_apply_apply xA
  have hB_le_A : ‖fB p‖ ≤ c * ‖fA p‖ := by
    calc
      ‖fB p‖ = ‖xB‖ := rfl
      _ = ‖T xA‖ := by rw [hxB]
      _ ≤ ‖T‖ * ‖xA‖ := T.le_opNorm xA
      _ ≤ c * ‖xA‖ := mul_le_mul_of_nonneg_right hT_le (norm_nonneg xA)
      _ = c * ‖fA p‖ := rfl
  have hA_le_B : ‖fA p‖ ≤ c * ‖fB p‖ := by
    calc
      ‖fA p‖ = ‖xA‖ := rfl
      _ = ‖Tinv xB‖ := by rw [hxA]
      _ ≤ ‖Tinv‖ * ‖xB‖ := Tinv.le_opNorm xB
      _ ≤ c * ‖xB‖ := mul_le_mul_of_nonneg_right hTinv_le (norm_nonneg xB)
      _ = c * ‖fB p‖ := rfl
  refine ⟨?_, hA_le_B⟩
  calc
    c⁻¹ * ‖fB p‖ ≤ c⁻¹ * (c * ‖fA p‖) :=
      mul_le_mul_of_nonneg_left hB_le_A (inv_nonneg.mpr hc.le)
    _ = ‖fA p‖ := inv_mul_cancel_left₀ hc.ne' ‖fA p‖

/-! ### 3. Cayley–Hamilton infinitude of vanishing syzygies on normed spaces -/

/-- On any finite-dimensional complex normed space `X`, whenever `0 < m` and `0 < k`, the
polynomial vanishing set `polyVanishingSet hA u` is infinite. -/
theorem infinite_polyVanishingSet_of_finiteDimensional [FiniteDimensional ℂ X]
    (hm : 0 < m) (hk : 0 < k)
    {A : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A) (u : Fin k → X) :
    (polyVanishingSet hA u).Infinite := by
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin k := ⟨0, hk⟩
  let T : X →ₗ[ℂ] X := (A i₀).toLinearMap
  have hq_ne : T.charpoly ≠ 0 := T.charpoly_monic.ne_zero
  have hq_eval : Polynomial.aeval (A i₀) T.charpoly = 0 := by
    let ψ : (X →ₗ[ℂ] X) →ₐ[ℂ] (X →L[ℂ] X) := (Module.End.toContinuousLinearMap X).toAlgHom
    have hcomp : Polynomial.aeval (A i₀) = ψ.comp (Polynomial.aeval T) := by
      apply Polynomial.algHom_ext
      rw [Polynomial.aeval_X, AlgHom.comp_apply, Polynomial.aeval_X]
      rfl
    rw [DFunLike.congr_fun hcomp T.charpoly, AlgHom.comp_apply,
      LinearMap.aeval_self_charpoly, map_zero]
  let emb : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    Polynomial.aeval (MvPolynomial.X i₀)
  have hemb_inj : Function.Injective emb := by
    refine Function.LeftInverse.injective
      (g := MvPolynomial.aeval (fun _ : Fin m ↦ (Polynomial.X : Polynomial ℂ))) ?_
    intro r
    have hcomp :
        (MvPolynomial.aeval (fun _ : Fin m ↦ (Polynomial.X : Polynomial ℂ))).comp emb =
          AlgHom.id ℂ (Polynomial ℂ) := by
      ext
      simp [emb]
    exact DFunLike.congr_fun hcomp r
  have heval_emb : ∀ r : Polynomial ℂ,
      MvPolynomial.aevalOfCommute (R := ℂ) hA (emb r) = Polynomial.aeval (A i₀) r := by
    intro r
    have hcomp :
        (MvPolynomial.aevalOfCommute (R := ℂ) hA).comp emb = Polynomial.aeval (A i₀) := by
      ext
      simp [emb]
    exact DFunLike.congr_fun hcomp r
  classical
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ fun j : Fin k ↦
      if j = j₀ then emb ((Polynomial.X : Polynomial ℂ) ^ n * T.charpoly) else 0) ?_ ?_
  · intro n₁ n₂ hn
    have hj₀ := congrFun hn j₀
    simp only [↓reduceIte] at hj₀
    have hpow : (Polynomial.X : Polynomial ℂ) ^ n₁ = Polynomial.X ^ n₂ :=
      mul_right_cancel₀ hq_ne (hemb_inj hj₀)
    simpa only [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree hpow
  · intro n
    rw [mem_polyVanishingSet_iff, Finset.sum_eq_single j₀]
    · simp only [↓reduceIte, heval_emb, map_mul, hq_eval, mul_zero, zero_apply]
    · intro j _ hjj₀
      simp [hjj₀]
    · intro hj₀_mem
      exact absurd (Finset.mem_univ j₀) hj₀_mem

/-- On any finite-dimensional complex normed space `X` with `0 < m` and `0 < k`, the polynomial
vanishing set `polyVanishingSet hA u` is never the trivial singleton `{0}`. -/
theorem polyVanishingSet_ne_singleton_zero_of_finiteDimensional [FiniteDimensional ℂ X]
    (hm : 0 < m) (hk : 0 < k)
    {A : Fin m → (X →L[ℂ] X)} (hA : IsCommutingTuple A) (u : Fin k → X) :
    polyVanishingSet hA u ≠ {0} := by
  intro h0
  exact infinite_polyVanishingSet_of_finiteDimensional hm hk hA u
    (h0 ▸ Set.finite_singleton 0)

end NormedSpace

/-! ### 4. Canonical $\mathbb{C}^N$ and $N \times N$ matrix bridge and counterexample -/

namespace MatrixTuple

/-- Simultaneous similarity of $N \times N$ complex matrix families is preserved and reflected
under Mathlib's `Matrix.toEuclideanCLM`. -/
theorem areSimultaneouslySimilar_toEuclideanCLM_iff {ι : Type*} {N : ℕ}
    {A B : ι → Matrix (Fin N) (Fin N) ℂ} :
    AreSimultaneouslySimilar
        ((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)) ∘ A)
        ((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)) ∘ B) ↔
      AreSimultaneouslySimilar A B :=
  areSimultaneouslySimilar_comp_iff
    (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).toMulEquiv

/-- Pairwise commutativity of $N \times N$ complex matrix families is preserved and reflected
under Mathlib's `Matrix.toEuclideanCLM`. -/
theorem isCommutingTuple_toEuclideanCLM_iff {ι : Type*} {N : ℕ}
    {A : ι → Matrix (Fin N) (Fin N) ℂ} :
    IsCommutingTuple ((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)) ∘ A) ↔
      IsCommutingTuple A := by
  refine ⟨fun h i j ↦ (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).injective ?_,
    fun h i j ↦ (h i j).map (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ))⟩
  have hij : Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (A i) *
      Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (A j) =
      Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (A j) *
      Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (A i) := h i j
  rw [← map_mul, ← map_mul] at hij
  exact hij

/-- Multivariate polynomial evaluation at `Matrix.toEuclideanCLM ∘ A` agrees with applying
`Matrix.toEuclideanCLM` to multivariate polynomial evaluation at `A`. -/
theorem aevalOfCommute_toEuclideanCLM {σ : Type*} {N : ℕ}
    {A : σ → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple ((Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)) ∘ A))
    (p : MvPolynomial σ ℂ) :
    MvPolynomial.aevalOfCommute (R := ℂ) hA p =
      Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
        (MvPolynomial.aevalOfCommute (R := ℂ)
          (isCommutingTuple_toEuclideanCLM_iff.mp hA) p) := by
  symm
  exact MvPolynomial.algHom_comp_aevalOfCommute_apply
    (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).toAlgEquiv.toAlgHom
    (isCommutingTuple_toEuclideanCLM_iff.mp hA) p

/-- Applying `Matrix.toEuclideanCLM` commutes with `MvPolynomial.aevalOfCommute`. -/
theorem toEuclideanCLM_aevalOfCommute {σ : Type*} {N : ℕ}
    {A : σ → Matrix (Fin N) (Fin N) ℂ} (hA : IsCommutingTuple A)
    (p : MvPolynomial σ ℂ) :
    Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
        (MvPolynomial.aevalOfCommute (R := ℂ) hA p) =
      MvPolynomial.aevalOfCommute (R := ℂ)
        (isCommutingTuple_toEuclideanCLM_iff.mpr hA) p :=
  (aevalOfCommute_toEuclideanCLM (isCommutingTuple_toEuclideanCLM_iff.mpr hA) p).symm

section Tuples

variable {m k N : ℕ}

/-- The $\mathbb{C}$-linear polynomial-tuple evaluation map
`(p₁, ..., pₖ) ↦ ∑ j, pⱼ(A) uⱼ` on `EuclideanSpace ℂ (Fin N)` associated to a commuting $m$-tuple
`A : Fin m → Matrix (Fin N) (Fin N) ℂ` and `u : Fin k → EuclideanSpace ℂ (Fin N)`. -/
noncomputable def polyTupleCombination {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) (u : Fin k → EuclideanSpace ℂ (Fin N)) :
    (Fin k → MvPolynomial (Fin m) ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) :=
  Papers.arxiv_2305_01196.polyTupleCombination
    (isCommutingTuple_toEuclideanCLM_iff.mpr hA) u

theorem polyTupleCombination_def {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) (u : Fin k → EuclideanSpace ℂ (Fin N)) :
    polyTupleCombination hA u =
      Papers.arxiv_2305_01196.polyTupleCombination
        (isCommutingTuple_toEuclideanCLM_iff.mpr hA) u := by
  rw [polyTupleCombination]

@[simp, grind =]
theorem polyTupleCombination_apply {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) (u : Fin k → EuclideanSpace ℂ (Fin N))
    (p : Fin k → MvPolynomial (Fin m) ℂ) :
    polyTupleCombination hA u p =
      ∑ j : Fin k,
        Matrix.toEuclideanLin (MvPolynomial.aevalOfCommute (R := ℂ) hA (p j)) (u j) := by
  simp only [polyTupleCombination_def, Papers.arxiv_2305_01196.polyTupleCombination_apply,
    aevalOfCommute_toEuclideanCLM]
  rfl

/-- The linear subspace $\mathcal{L}_{\mathbf{A}}(\mathbf{u}) = \{\sum_{j=1}^k p_j(\mathbf{A}) u_j :
p_j \in \mathbb{C}[z_1, \dots, z_m]\}$ of `EuclideanSpace ℂ (Fin N)` generated by a commuting
$m$-tuple `A` of $N \times N$ complex matrices acting on `u : Fin k → EuclideanSpace ℂ (Fin N)`. -/
noncomputable def polyTupleSubmodule {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) (u : Fin k → EuclideanSpace ℂ (Fin N)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
  Papers.arxiv_2305_01196.polyTupleSubmodule
    (isCommutingTuple_toEuclideanCLM_iff.mpr hA) u

theorem polyTupleSubmodule_def {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) (u : Fin k → EuclideanSpace ℂ (Fin N)) :
    polyTupleSubmodule hA u =
      Papers.arxiv_2305_01196.polyTupleSubmodule
        (isCommutingTuple_toEuclideanCLM_iff.mpr hA) u := by
  rw [polyTupleSubmodule]

/-- `MatrixTuple.polyTupleSubmodule hA u` is the range of `MatrixTuple.polyTupleCombination hA u`.
-/
theorem polyTupleSubmodule_eq_range {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) (u : Fin k → EuclideanSpace ℂ (Fin N)) :
    polyTupleSubmodule hA u = LinearMap.range (polyTupleCombination hA u) := by
  rw [polyTupleSubmodule_def, Papers.arxiv_2305_01196.polyTupleSubmodule_def,
    polyTupleCombination_def]

@[simp, grind =]
theorem mem_polyTupleSubmodule_iff {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    {hA : IsCommutingTuple A} {u : Fin k → EuclideanSpace ℂ (Fin N)}
    {x : EuclideanSpace ℂ (Fin N)} :
    x ∈ polyTupleSubmodule hA u ↔
      ∃ p : Fin k → MvPolynomial (Fin m) ℂ,
        (∑ j : Fin k,
          Matrix.toEuclideanLin (MvPolynomial.aevalOfCommute (R := ℂ) hA (p j)) (u j)) = x := by
  simp only [polyTupleSubmodule_def, Papers.arxiv_2305_01196.mem_polyTupleSubmodule_iff,
    aevalOfCommute_toEuclideanCLM]
  rfl

/-- A $k$-tuple `u : Fin k → EuclideanSpace ℂ (Fin N)` is a *cyclic $k$-tuple* for a commuting
$m$-tuple `A` of $N \times N$ complex matrices if $\mathcal{L}_{\mathbf{A}}(\mathbf{u})$ is dense
in `EuclideanSpace ℂ (Fin N)`. -/
def IsCyclicTuple {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) (u : Fin k → EuclideanSpace ℂ (Fin N)) : Prop :=
  Papers.arxiv_2305_01196.IsCyclicTuple (isCommutingTuple_toEuclideanCLM_iff.mpr hA) u

theorem isCyclicTuple_def {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) (u : Fin k → EuclideanSpace ℂ (Fin N)) :
    IsCyclicTuple hA u =
      Papers.arxiv_2305_01196.IsCyclicTuple
        (isCommutingTuple_toEuclideanCLM_iff.mpr hA) u := by
  rw [IsCyclicTuple]

@[simp, grind =]
theorem isCyclicTuple_iff {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    {hA : IsCommutingTuple A} {u : Fin k → EuclideanSpace ℂ (Fin N)} :
    IsCyclicTuple hA u ↔ Dense (polyTupleSubmodule hA u : Set (EuclideanSpace ℂ (Fin N))) := by
  rw [isCyclicTuple_def, Papers.arxiv_2305_01196.isCyclicTuple_iff, polyTupleSubmodule_def]

/-- A commuting $m$-tuple `A` of $N \times N$ complex matrices is *$k$-cyclic* if there exists a
cyclic $k$-tuple `u : Fin k → EuclideanSpace ℂ (Fin N)` for `A`. -/
def IsKCyclic (k : ℕ) {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) : Prop :=
  Papers.arxiv_2305_01196.IsKCyclic k (isCommutingTuple_toEuclideanCLM_iff.mpr hA)

theorem isKCyclic_def (k : ℕ) {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) :
    IsKCyclic k hA =
      Papers.arxiv_2305_01196.IsKCyclic k (isCommutingTuple_toEuclideanCLM_iff.mpr hA) := by
  rw [IsKCyclic]

@[simp, grind =]
theorem isKCyclic_iff {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    {hA : IsCommutingTuple A} :
    IsKCyclic k hA ↔ ∃ u : Fin k → EuclideanSpace ℂ (Fin N), IsCyclicTuple hA u := by
  rw [isKCyclic_def, Papers.arxiv_2305_01196.isKCyclic_iff]
  rfl

/-- Any cyclic $k$-tuple `u` for a commuting matrix tuple `A` witnesses
`MatrixTuple.IsKCyclic k hA`. -/
theorem IsCyclicTuple.isKCyclic {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    {hA : IsCommutingTuple A} {u : Fin k → EuclideanSpace ℂ (Fin N)}
    (hu : IsCyclicTuple hA u) : IsKCyclic k hA :=
  isKCyclic_iff.mpr ⟨u, hu⟩

/-- The polynomial vanishing (syzygy) set
`{p ∈ (ℂ[z₁, ..., zₘ])ᵏ : ∑ j, pⱼ(A) uⱼ = 0}` of a commuting $m$-tuple `A` of $N \times N$ complex
matrices at `u : Fin k → EuclideanSpace ℂ (Fin N)`. -/
noncomputable def polyVanishingSet {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) (u : Fin k → EuclideanSpace ℂ (Fin N)) :
    Set (Fin k → MvPolynomial (Fin m) ℂ) :=
  Papers.arxiv_2305_01196.polyVanishingSet (isCommutingTuple_toEuclideanCLM_iff.mpr hA) u

theorem polyVanishingSet_def {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) (u : Fin k → EuclideanSpace ℂ (Fin N)) :
    polyVanishingSet hA u =
      Papers.arxiv_2305_01196.polyVanishingSet
        (isCommutingTuple_toEuclideanCLM_iff.mpr hA) u := by
  rw [polyVanishingSet]

/-- Direct set description of `MatrixTuple.polyVanishingSet` in terms of `Matrix.toEuclideanLin`.
-/
theorem polyVanishingSet_eq_setOf {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) (u : Fin k → EuclideanSpace ℂ (Fin N)) :
    polyVanishingSet hA u =
      {p | ∑ j : Fin k,
        Matrix.toEuclideanLin (MvPolynomial.aevalOfCommute (R := ℂ) hA (p j)) (u j) = 0} := by
  ext p
  simp only [polyVanishingSet_def, Papers.arxiv_2305_01196.mem_polyVanishingSet_iff,
    aevalOfCommute_toEuclideanCLM, Set.mem_ofPred_eq]
  rfl

@[simp, grind =]
theorem mem_polyVanishingSet_iff {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    {hA : IsCommutingTuple A} {u : Fin k → EuclideanSpace ℂ (Fin N)}
    {p : Fin k → MvPolynomial (Fin m) ℂ} :
    p ∈ polyVanishingSet hA u ↔
      ∑ j : Fin k,
        Matrix.toEuclideanLin (MvPolynomial.aevalOfCommute (R := ℂ) hA (p j)) (u j) = 0 := by
  simp only [polyVanishingSet_def, Papers.arxiv_2305_01196.mem_polyVanishingSet_iff,
    aevalOfCommute_toEuclideanCLM]
  rfl

/-- `MatrixTuple.polyVanishingSet hA u` coincides with the kernel of
`MatrixTuple.polyTupleCombination hA u`. -/
theorem polyVanishingSet_eq_ker {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) (u : Fin k → EuclideanSpace ℂ (Fin N)) :
    polyVanishingSet hA u = (LinearMap.ker (polyTupleCombination hA u) : Set _) := by
  rw [polyVanishingSet_def, Papers.arxiv_2305_01196.polyVanishingSet_eq_ker,
    polyTupleCombination_def]

/-- On `EuclideanSpace ℂ (Fin N)`, `MatrixTuple.IsCyclicTuple hA u` holds if and only if
`MatrixTuple.polyTupleSubmodule hA u = ⊤`. -/
theorem isCyclicTuple_iff_polyTupleSubmodule_eq_top {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) (u : Fin k → EuclideanSpace ℂ (Fin N)) :
    IsCyclicTuple hA u ↔ polyTupleSubmodule hA u = ⊤ :=
  Papers.arxiv_2305_01196.isCyclicTuple_iff_polyTupleSubmodule_eq_top
    (isCommutingTuple_toEuclideanCLM_iff.mpr hA) u

/-- If `u : Fin k → EuclideanSpace ℂ (Fin N)` spans `EuclideanSpace ℂ (Fin N)` over $\mathbb{C}$,
then `MatrixTuple.polyTupleSubmodule hA u = ⊤`. -/
theorem polyTupleSubmodule_eq_top_of_span_eq_top {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) {u : Fin k → EuclideanSpace ℂ (Fin N)}
    (hu : Submodule.span ℂ (Set.range u) = ⊤) :
    polyTupleSubmodule hA u = ⊤ :=
  Papers.arxiv_2305_01196.polyTupleSubmodule_eq_top_of_span_eq_top
    (isCommutingTuple_toEuclideanCLM_iff.mpr hA) hu

/-- Every $\mathbb{C}$-basis `b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))` is a cyclic
$N$-tuple for every commuting $m$-tuple `A` of $N \times N$ complex matrices. -/
theorem isCyclicTuple_of_basis {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A)
    (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    IsCyclicTuple hA b :=
  Papers.arxiv_2305_01196.isCyclicTuple_of_basis
    (isCommutingTuple_toEuclideanCLM_iff.mpr hA) b

/-- The standard basis `fun j : Fin N ↦ EuclideanSpace.single j (1 : ℂ)` of
`EuclideanSpace ℂ (Fin N)` is a cyclic $N$-tuple for every commuting $m$-tuple `A` of $N \times N$
complex matrices. -/
theorem isCyclicTuple_standardBasis {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) :
    IsCyclicTuple hA (fun j : Fin N ↦ EuclideanSpace.single j (1 : ℂ)) := by
  have hstd : (fun j : Fin N ↦ EuclideanSpace.single j (1 : ℂ)) =
      ⇑(EuclideanSpace.basisFun (Fin N) ℂ).toBasis := by
    ext j i
    simp
  rw [hstd]
  exact isCyclicTuple_of_basis hA (EuclideanSpace.basisFun (Fin N) ℂ).toBasis

/-- Every commuting $m$-tuple of $N \times N$ complex matrices is $N$-cyclic. -/
theorem isKCyclic_self {A : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) :
    IsKCyclic N hA :=
  (isCyclicTuple_standardBasis hA).isKCyclic

/-- For any commuting $m$-tuples `A, B : Fin m → Matrix (Fin N) (Fin N) ℂ` of $N \times N$ complex
matrices and any $k$-tuples `u, v : Fin k → EuclideanSpace ℂ (Fin N)`, two-sided norm equivalence
of `MatrixTuple.polyTupleCombination hA u` and `MatrixTuple.polyTupleCombination hB v` holds if
and only if their polynomial vanishing sets `MatrixTuple.polyVanishingSet hA u` and
`MatrixTuple.polyVanishingSet hB v` are equal. -/
theorem exists_norm_polyTupleCombination_iff_polyVanishingSet_eq
    {A B : Fin m → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsCommutingTuple A) (hB : IsCommutingTuple B)
    (u v : Fin k → EuclideanSpace ℂ (Fin N)) :
    (∃ c : ℝ, 0 < c ∧ ∀ p : Fin k → MvPolynomial (Fin m) ℂ,
      c⁻¹ * ‖polyTupleCombination hB v p‖ ≤ ‖polyTupleCombination hA u p‖ ∧
        ‖polyTupleCombination hA u p‖ ≤ c * ‖polyTupleCombination hB v p‖) ↔
      polyVanishingSet hA u = polyVanishingSet hB v :=
  Papers.arxiv_2305_01196.exists_norm_polyTupleCombination_iff_polyVanishingSet_eq
    (isCommutingTuple_toEuclideanCLM_iff.mpr hA)
    (isCommutingTuple_toEuclideanCLM_iff.mpr hB) u v

/-- For every commuting $m$-tuple `A` of $N \times N$ complex matrices and every $k$-tuple `u` in
`EuclideanSpace ℂ (Fin N)` with `0 < m` and `0 < k`, `MatrixTuple.polyVanishingSet hA u` is
infinite. -/
theorem infinite_polyVanishingSet (hm : 0 < m) (hk : 0 < k)
    {A : Fin m → Matrix (Fin N) (Fin N) ℂ} (hA : IsCommutingTuple A)
    (u : Fin k → EuclideanSpace ℂ (Fin N)) :
    (polyVanishingSet hA u).Infinite :=
  Papers.arxiv_2305_01196.infinite_polyVanishingSet_of_finiteDimensional hm hk
    (isCommutingTuple_toEuclideanCLM_iff.mpr hA) u

/-- For `0 < m` and `0 < k`, `MatrixTuple.polyVanishingSet hA u` is never equal to `{0}`. -/
theorem polyVanishingSet_ne_singleton_zero (hm : 0 < m) (hk : 0 < k)
    {A : Fin m → Matrix (Fin N) (Fin N) ℂ} (hA : IsCommutingTuple A)
    (u : Fin k → EuclideanSpace ℂ (Fin N)) :
    polyVanishingSet hA u ≠ {0} :=
  Papers.arxiv_2305_01196.polyVanishingSet_ne_singleton_zero_of_finiteDimensional hm hk
    (isCommutingTuple_toEuclideanCLM_iff.mpr hA) u

end Tuples

/-- By the Cayley–Hamilton theorem, every $N \times N$ complex matrix `A` has a nonzero
characteristic polynomial annihilating `A`, and therefore infinitely many univariate complex
polynomials `p` satisfy `p(A) = 0`. -/
theorem infinite_aeval_eq_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    A.charpoly ≠ 0 ∧ Polynomial.aeval A A.charpoly = 0 ∧
      Set.Infinite {p : Polynomial ℂ | Polynomial.aeval A p = 0} := by
  have hchar_ne : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  have hchar_eval : Polynomial.aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A
  refine ⟨hchar_ne, hchar_eval, ?_⟩
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ n * A.charpoly) ?_ ?_
  · intro m n hmn
    have hpow : (Polynomial.X : Polynomial ℂ) ^ m = Polynomial.X ^ n :=
      mul_right_cancel₀ hchar_ne hmn
    simpa only [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree hpow
  · intro n
    change Polynomial.aeval A (Polynomial.X ^ n * A.charpoly) = 0
    rw [map_mul, hchar_eval, mul_zero]

/-- The nilpotent $2 \times 2$ complex matrix $A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$. -/
def example34MatrixA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

theorem example34MatrixA_def :
    example34MatrixA = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 := by
  rw [example34MatrixA]

@[simp, grind =]
theorem example34MatrixA_apply (i j : Fin 2) :
    example34MatrixA i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  rw [example34MatrixA_def]
  rfl

/-- The nilpotent $2 \times 2$ complex matrix
$B = \begin{pmatrix} -1 & 1 \\ -1 & 1 \end{pmatrix}$. -/
def example34MatrixB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun _ j ↦ if j = 0 then -1 else 1

theorem example34MatrixB_def :
    example34MatrixB = Matrix.of fun _ j ↦ if j = 0 then -1 else 1 := by
  rw [example34MatrixB]

@[simp, grind =]
theorem example34MatrixB_apply (i j : Fin 2) :
    example34MatrixB i j = if j = 0 then -1 else 1 := by
  rw [example34MatrixB_def]
  rfl

/-- The invertible $2 \times 2$ complex change-of-basis matrix
$S = \begin{pmatrix} -1 & 2 \\ -1 & 1 \end{pmatrix}$ conjugating `example34MatrixA` to
`example34MatrixB`. -/
def example34MatrixS : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if j = 0 then -1 else if i = 0 then 2 else 1

theorem example34MatrixS_def :
    example34MatrixS = Matrix.of fun i j ↦ if j = 0 then -1 else if i = 0 then 2 else 1 := by
  rw [example34MatrixS]

@[simp, grind =]
theorem example34MatrixS_apply (i j : Fin 2) :
    example34MatrixS i j = if j = 0 then -1 else if i = 0 then 2 else 1 := by
  rw [example34MatrixS_def]
  rfl

/-- `example34MatrixS` is invertible in `Matrix (Fin 2) (Fin 2) ℂ` and conjugates
`example34MatrixA` to `example34MatrixB` via `B = S * A * S⁻¹`. -/
theorem exists_units_conj_example34 :
    ∃ uS : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      (uS : Matrix (Fin 2) (Fin 2) ℂ) = example34MatrixS ∧
        example34MatrixB =
          (uS : Matrix (Fin 2) (Fin 2) ℂ) * example34MatrixA *
            (↑uS⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by
  let Sinv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if j = 0 then 1 else if i = 0 then -2 else -1
  let uS : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    { val := example34MatrixS
      inv := Sinv
      val_inv := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [Sinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      inv_val := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [Sinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] }
  refine ⟨uS, rfl, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [uS, Sinv, Matrix.mul_apply, Fin.sum_univ_two]

/-- The singleton tuples `(example34MatrixA)` and `(example34MatrixB)` are simultaneously
similar in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem areSimultaneouslySimilar_example34 :
    AreSimultaneouslySimilar
      (fun _ : Fin 1 ↦ example34MatrixA)
      (fun _ : Fin 1 ↦ example34MatrixB) := by
  obtain ⟨uS, _, hconj⟩ := exists_units_conj_example34
  exact areSimultaneouslySimilar_iff.mpr ⟨uS, fun _ ↦ hconj⟩

/-- Complete formalization of the $2 \times 2$ shared-cyclic-basis counterexample:
`example34MatrixA` and `example34MatrixB` are simultaneously similar via `example34MatrixS`, the
standard basis `e = (e₁, e₂)` of `EuclideanSpace ℂ (Fin 2)` is a cyclic $2$-tuple for both `A`
and `B`, the polynomial pair `p = (1, -X 0)` belongs to `MatrixTuple.polyVanishingSet hA e` but not
to `MatrixTuple.polyVanishingSet hB e`, hence
`MatrixTuple.polyVanishingSet hA e ≠ MatrixTuple.polyVanishingSet hB e` and no constant `c > 0`
gives two-sided norm equivalence at `e`. -/
theorem example34_shared_cyclic_not_norm_equiv :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ example34MatrixA
    let B : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ example34MatrixB
    let hA : IsCommutingTuple A := isCommutingTuple_of_subsingleton A
    let hB : IsCommutingTuple B := isCommutingTuple_of_subsingleton B
    let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun j ↦ EuclideanSpace.single j (1 : ℂ)
    let p : Fin 2 → MvPolynomial (Fin 1) ℂ := fun j ↦ if j = 0 then 1 else -MvPolynomial.X 0
    (∃ uS : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      (uS : Matrix (Fin 2) (Fin 2) ℂ) = example34MatrixS ∧
        example34MatrixB =
          (uS : Matrix (Fin 2) (Fin 2) ℂ) * example34MatrixA *
            (↑uS⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      AreSimultaneouslySimilar A B ∧
      IsCyclicTuple hA e ∧
      IsCyclicTuple hB e ∧
      p ∈ polyVanishingSet hA e ∧
      p ∉ polyVanishingSet hB e ∧
      polyVanishingSet hA e ≠ polyVanishingSet hB e ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ q : Fin 2 → MvPolynomial (Fin 1) ℂ,
        c⁻¹ * ‖polyTupleCombination hB e q‖ ≤ ‖polyTupleCombination hA e q‖ ∧
          ‖polyTupleCombination hA e q‖ ≤ c * ‖polyTupleCombination hB e q‖ := by
  intro A B hA hB e p
  have hpA : p ∈ polyVanishingSet hA e := by
    rw [mem_polyVanishingSet_iff, Fin.sum_univ_two]
    simp only [p, ↓reduceIte, Fin.one_eq_zero_iff, map_one, A]
    ext i
    fin_cases i <;>
      norm_num [e, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        PiLp.ofLp_single]
  have hpB : p ∉ polyVanishingSet hB e := by
    rw [mem_polyVanishingSet_iff, Fin.sum_univ_two]
    simp only [p, ↓reduceIte, Fin.one_eq_zero_iff, map_one, B]
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0
    norm_num [e, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      PiLp.ofLp_single] at h1
  have hne : polyVanishingSet hA e ≠ polyVanishingSet hB e := fun heq ↦ hpB (heq ▸ hpA)
  refine ⟨exists_units_conj_example34, areSimultaneouslySimilar_example34,
    isCyclicTuple_standardBasis hA, isCyclicTuple_standardBasis hB, hpA, hpB, hne, ?_⟩
  rwa [exists_norm_polyTupleCombination_iff_polyVanishingSet_eq hA hB e e]

end MatrixTuple

end Papers.arxiv_2305_01196
