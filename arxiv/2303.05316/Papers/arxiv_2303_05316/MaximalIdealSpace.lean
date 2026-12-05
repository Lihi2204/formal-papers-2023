/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amol Sasane, "On a Banach algebra of entire
   functions with a weighted Hadamard multiplication", arXiv:2303.05316,
   https://arxiv.org/abs/2303.05316, DOI: https://doi.org/10.1016/j.jmaa.2023.128000. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.CoronaOperator
public import PaperLib.Topology.Sheaves.SoftSheaf.Acyclicity
public import Mathlib.Topology.Homotopy.Contractible
public import Papers.arxiv_2303_05316.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Cech

import Mathlib.Topology.Separation.DisjointCover

/-!
# Maximal Ideal Space, Idempotents, and First Cohomology of $\mathcal{A}(\mathbf{p})$

This module formalizes Section 5 (together with Remark 4.3 on line 550 and the first cohomology
claim on line 736) of Amol Sasane, *On a Banach algebra of entire functions with a weighted
Hadamard multiplication* (`arXiv:2303.05316`, `6Entire_BA.tex`),
including formal disproofs and repairs for two errata in the source text.

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_05316`.

* `EntireHadamardAlgebra.isIdempotentElem_iff_coeff`,
  `EntireHadamardAlgebra.indicatorIdempotent`,
  `EntireHadamardAlgebra.coeff_indicatorIdempotent`,
  `EntireHadamardAlgebra.isIdempotentElem_indicatorIdempotent`: characterization of
  idempotents in $\mathcal{A}(\mathbf{p})$ as indicator series
  $\sum_{n \in S} \mathbf{p}(n)^{-1} z^n$.
* `EntireHadamardAlgebra.corona_bezout_iff`,
  `EntireHadamardAlgebra.corona_isUnimodularTuple_iff`: the corona Bézout theorem
  in $\mathcal{A}(\mathbf{p})$.
* `sourcePhi`, `sourcePhi_one_ne_one_of_weight_ne_one`,
  `sourcePhi_not_mul_of_weight_ne_one`,
  `sourcePhi_shiftedFactorial_ne_one`,
  `sourcePhi_shiftedFactorial_ne_mul`: Erratum 1 disproofs showing that the raw
  Taylor functional $f \mapsto \widehat{f}(k)$ fails unitality and multiplicativity whenever
  $\mathbf{p}(k) \neq 1$.
* `charAt`, `ker_charAt_eq_fixedIdeal`, `hasCoronaProperty_charAt`: the corrected weighted
  coordinate characters $\psi_k(f) = \mathbf{p}(k)\widehat{f}(k)$ in
  `WeakDual.characterSpace ℂ (𝒜 p)` and their weak-$*$ density (`BanachAlgebra.HasCoronaProperty`).
* `tendsto_charAt_iff`, `isEmbedding_charAt`, `rangeCharAtHomeomorphNat`,
  `exists_character_notMem_range_charAt`: filter/net convergence on
  $\{\psi_k : k \in \mathbb{N}\}$, its discrete topological embedding into
  $M(\mathcal{A}(\mathbf{p}))$, and existence of non-fixed characters.
* `EntireHadamardAlgebra.subseqIdeal`,
  `EntireHadamardAlgebra.one_notMem_subseqIdeal`,
  `EntireHadamardAlgebra.exists_maximal_ge_subseqIdeal_ne_ker_charAt`: explicit
  non-fixed maximal ideals extending subsequence vanishing ideals $I_{\mathbf{k}}$.
* `not_connectedSpace_characterSpace`,
  `not_connectedSpace_characterSpace_shiftedFactorial`,
  `totallySeparatedSpace_characterSpace`,
  `totallyDisconnectedSpace_characterSpace`,
  `not_contractibleSpace_characterSpace`: Erratum 2 refutation of connectedness of
  $M(\mathcal{A}(\mathbf{p}))$ even when $\mathbf{p}(n) \neq 1$ everywhere, total
  disconnectedness via norm approximation by finite linear combinations of idempotents, and
  non-contractibility.
* `isSoft_locallyConstantAbSheaf_of_totallyDisconnected`,
  `isZero_cechCohomology_one_of_totallyDisconnected`,
  `isZero_cechCohomology_one_addCommGrp_of_totallyDisconnected`,
  `isSoft_locallyConstantAbSheaf_characterSpace`,
  `subsingleton_sheafCohomology_one_characterSpace`,
  `isZero_cechCohomology_one_characterSpace`,
  `isZero_cechCohomology_one_constantSheaf_characterSpace`,
  `isZero_cechCohomology_one_locallyConstantAbSheaf_characterSpace`: proofs under standard Lean
  axioms that `TopCat.locallyConstantAbSheaf Y ℤ` is soft and has vanishing first sheaf and Čech
  cohomology $H^1(M(\mathcal{A}(\mathbf{p})), \mathbb{Z}) = 0$.

## Source correspondence

* `6Entire_BA.tex`:
  - Line 550: `not_contractibleSpace_characterSpace`.
  - Theorem 5.1 (`\label{11_3_2023_1416}`, lines 559–571):
    `EntireHadamardAlgebra.isIdempotentElem_iff_coeff`,
    `EntireHadamardAlgebra.indicatorIdempotent`,
    `EntireHadamardAlgebra.coeff_indicatorIdempotent`,
    `EntireHadamardAlgebra.isIdempotentElem_indicatorIdempotent`.
  - Proposition 5.2 (lines 578–586):
    `EntireHadamardAlgebra.corona_bezout_iff`,
    `EntireHadamardAlgebra.corona_isUnimodularTuple_iff`.
  - Lines 588–597 (Erratum 1 & corona density):
    `sourcePhi`, `charAt`, `ker_charAt_eq_fixedIdeal`, `hasCoronaProperty_charAt`.
  - Proposition 5.3 (lines 598–609):
    `tendsto_charAt_iff`, `isEmbedding_charAt`, `rangeCharAtHomeomorphNat`,
    `exists_character_notMem_range_charAt`.
  - Example 5.4 (lines 611–644):
    `EntireHadamardAlgebra.subseqIdeal`, `EntireHadamardAlgebra.one_notMem_subseqIdeal`,
    `EntireHadamardAlgebra.exists_maximal_ge_subseqIdeal_ne_ker_charAt`.
  - Corollary (lines 650–655, Erratum 2):
    `not_connectedSpace_characterSpace`,
    `not_connectedSpace_characterSpace_shiftedFactorial`,
    `totallyDisconnectedSpace_characterSpace`.
  - Line 736 ($H^1(M(\mathcal{A}(\mathbf{p})), \mathbb{Z}) = 0$):
    `isSoft_locallyConstantAbSheaf_characterSpace`,
    `subsingleton_sheafCohomology_one_characterSpace`,
    `isZero_cechCohomology_one_characterSpace`,
    `isZero_cechCohomology_one_constantSheaf_characterSpace`,
    `isZero_cechCohomology_one_locallyConstantAbSheaf_characterSpace`.

## Formalization Notes

* **Erratum 1 (lines 588–597)**: The source defines $\varphi_k(f) = \widehat{f}(k)$ and claims
  $\varphi_k \in M(\mathcal{A}(\mathbf{p}))$. Under the weighted Hadamard product and unit
  $\widehat{\varepsilon}(k) = \mathbf{p}(k)^{-1}$, this map fails $\varphi_k(\varepsilon) = 1$
  and multiplicativity whenever $\mathbf{p}(k) \neq 1$ (refuted on `shiftedFactorialWeight`).
  The true Gelfand character with kernel $I_k$ is $\psi_k(f) = \mathbf{p}(k)\widehat{f}(k)$
  (`charAt`).
* **Erratum 2 (lines 650–655)**: The source Corollary claims $M(\mathcal{A}(\mathbf{p}))$ is
  connected whenever $\mathbf{p}(n) \neq 1$ for all $n$, relying on the erroneous $\varphi_n$ of
  Erratum 1. In reality $\psi_n(e_S) \in \{0, 1\}$ for every idempotent $e_S$ regardless of
  $\mathbf{p}(n)$, so $M(\mathcal{A}(\mathbf{p}))$ is always disconnected (refuted on
  `shiftedFactorialWeight`) and in fact totally disconnected.
-/

@[expose] public section

open BanachAlgebra CategoryTheory CategoryTheory.Limits Filter Opposite TopologicalSpace Topology

universe u

namespace Papers.arxiv_2303_05316

namespace EntireHadamardAlgebra

/-! ### Characterization of idempotents in $\mathcal{A}(\mathbf{p})$ -/

section Idempotents

variable {p : EntireWeight}

/-- An element `f : 𝒜 p` is idempotent if and only if each Taylor coefficient `f.coeff n`
equals `0` or `(p.weight n : ℂ)⁻¹`. -/
theorem isIdempotentElem_iff_coeff (f : 𝒜 p) :
    IsIdempotentElem f ↔ ∀ n : ℕ, f.coeff n = 0 ∨ f.coeff n = (p.weight n : ℂ)⁻¹ := by
  calc
    IsIdempotentElem f ↔ f * f = f := Iff.rfl
    _ ↔ ∀ n : ℕ, (f * f).coeff n = f.coeff n :=
      ⟨fun h n ↦ congrArg (fun g : 𝒜 p ↦ g.coeff n) h, ext_coeff⟩
    _ ↔ ∀ n : ℕ, f.coeff n = 0 ∨ f.coeff n = (p.weight n : ℂ)⁻¹ := by
      refine forall_congr' fun n ↦ ?_
      have hp : (p.weight n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero n)
      rw [coeff_mul]
      constructor
      · intro h
        have hfac : f.coeff n * ((p.weight n : ℂ) * f.coeff n - 1) = 0 := by
          linear_combination h
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h1))
      · rintro (h0 | h1)
        · simp [h0]
        · rw [h1]; field_simp [hp]

/-- Boundedness of the weighted Taylor coefficients of `indicatorIdempotent p S`. -/
theorem bddAbove_indicatorIdempotent (p : EntireWeight) (S : Set ℕ) :
    BddAbove (Set.range fun n : ℕ ↦
      p.weight n * ‖S.indicator (fun k ↦ (p.weight k : ℂ)⁻¹) n‖) := by
  classical
  refine ⟨1, fun _ ⟨n, hn⟩ ↦ ?_⟩
  rw [← hn]
  dsimp only
  rw [Set.indicator_apply]
  split_ifs with h
  · have hpos : 0 < p.weight n := p.pos n
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv_cancel₀ hpos.ne']
  · simp

/-- The indicator idempotent `∑_{n ∈ S} (p.weight n)⁻¹ z ^ n` in `𝒜 p` associated to a subset
`S : Set ℕ`. -/
noncomputable def indicatorIdempotent (p : EntireWeight) (S : Set ℕ) : 𝒜 p :=
  ofSeq (S.indicator fun n ↦ (p.weight n : ℂ)⁻¹) (bddAbove_indicatorIdempotent p S)

/-- Definitional expansion of `EntireHadamardAlgebra.indicatorIdempotent`. -/
theorem indicatorIdempotent_def (p : EntireWeight) (S : Set ℕ) :
    indicatorIdempotent p S =
      ofSeq (S.indicator fun n ↦ (p.weight n : ℂ)⁻¹) (bddAbove_indicatorIdempotent p S) := rfl

/-- The `n`-th Taylor coefficient of `indicatorIdempotent p S` is `(p.weight n : ℂ)⁻¹` when
`n ∈ S` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_indicatorIdempotent (p : EntireWeight) (S : Set ℕ) (n : ℕ) [Decidable (n ∈ S)] :
    (indicatorIdempotent p S).coeff n = if n ∈ S then (p.weight n : ℂ)⁻¹ else 0 := by
  rw [indicatorIdempotent_def, coeff_ofSeq, Set.indicator_apply]

/-- Value of `(indicatorIdempotent p S).coeff n` when `n ∈ S`. -/
theorem coeff_indicatorIdempotent_of_mem {p : EntireWeight} {S : Set ℕ} {n : ℕ} (hn : n ∈ S) :
    (indicatorIdempotent p S).coeff n = (p.weight n : ℂ)⁻¹ := by
  classical simp [hn]

/-- Value of `(indicatorIdempotent p S).coeff n` when `n ∉ S`. -/
theorem coeff_indicatorIdempotent_of_notMem {p : EntireWeight} {S : Set ℕ} {n : ℕ} (hn : n ∉ S) :
    (indicatorIdempotent p S).coeff n = 0 := by
  classical simp [hn]

/-- Every `indicatorIdempotent p S` is an idempotent element of `𝒜 p`. -/
theorem isIdempotentElem_indicatorIdempotent (p : EntireWeight) (S : Set ℕ) :
    IsIdempotentElem (indicatorIdempotent p S) :=
  (isIdempotentElem_iff_coeff _).mpr fun n ↦ by
    classical
    simp only [coeff_indicatorIdempotent]
    split_ifs <;> simp

/-- `indicatorIdempotent p ∅` equals `0 : 𝒜 p`. -/
@[simp]
theorem indicatorIdempotent_empty (p : EntireWeight) : indicatorIdempotent p ∅ = 0 :=
  ext_coeff fun n ↦ by classical simp

/-- `indicatorIdempotent p Set.univ` equals `1 : 𝒜 p`. -/
@[simp]
theorem indicatorIdempotent_univ (p : EntireWeight) : indicatorIdempotent p Set.univ = 1 :=
  ext_coeff fun n ↦ by classical simp

/-- Complement identity `indicatorIdempotent p Sᶜ = 1 - indicatorIdempotent p S`. -/
theorem indicatorIdempotent_compl (p : EntireWeight) (S : Set ℕ) :
    indicatorIdempotent p Sᶜ = 1 - indicatorIdempotent p S := by
  classical
  refine ext_coeff fun n ↦ ?_
  by_cases hn : n ∈ S <;> simp [hn]

end Idempotents

/-! ### Corona theorem in $\mathcal{A}(\mathbf{p})$ -/

section CoronaTheorem

variable {p : EntireWeight}

/-- The corona Bézout theorem in `𝒜 p`: a nonempty finite tuple `f : Fin n → 𝒜 p` admits a
Bézout solution `∑ i, g i * f i = 1` if and only if `∑ i, ‖(f i).coeff k‖ ≥ δ / p.weight k`
uniformly for some `δ > 0`. -/
theorem corona_bezout_iff {n : ℕ} (hn : 0 < n) (f : Fin n → 𝒜 p) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, δ / p.weight k ≤ ∑ i : Fin n, ‖(f i).coeff k‖) ↔
      ∃ g : Fin n → 𝒜 p, ∑ i : Fin n, g i * f i = 1 := by
  constructor
  · rw [← Ring.isUnimodularTuple_iff, Ring.isUnimodularTuple_iff_ideal_span_eq_top,
      Ideal.eq_top_iff_one, mem_ideal_span_fin_iff]
    rintro ⟨δ, hδ, hlow⟩
    refine ⟨δ⁻¹, inv_pos.mpr hδ, fun k ↦ ?_⟩
    have hpos : 0 < p.weight k := p.pos k
    rw [coeff_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    calc
      (p.weight k)⁻¹ = δ⁻¹ * (δ / p.weight k) := by field_simp [hδ.ne', hpos.ne']
      _ ≤ δ⁻¹ * ∑ i : Fin n, ‖(f i).coeff k‖ :=
        mul_le_mul_of_nonneg_left (hlow k) (inv_nonneg.mpr hδ.le)
  · rintro ⟨g, hg⟩
    let M : ℝ := 1 + Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ ‖g i‖
    have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hn⟩) (norm_nonneg _))
    refine ⟨M⁻¹, inv_pos.mpr hM, fun k ↦ ?_⟩
    have hpos : 0 < p.weight k := p.pos k
    have hcoeff : (p.weight k : ℂ)⁻¹ = ∑ i : Fin n, (p.weight k : ℂ) * (g i).coeff k *
        (f i).coeff k := by
      have h1 := congrArg (fun h : 𝒜 p ↦ h.coeff k) hg
      simpa only [coeff_one, map_sum, Finset.sum_apply, coeff_mul] using h1.symm
    have hnorm1 : (p.weight k)⁻¹ ≤ ∑ i : Fin n, M * ‖(f i).coeff k‖ := by
      calc
        (p.weight k)⁻¹ = ‖(p.weight k : ℂ)⁻¹‖ := by
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        _ = ‖∑ i : Fin n, (p.weight k : ℂ) * (g i).coeff k * (f i).coeff k‖ := by rw [hcoeff]
        _ ≤ ∑ i : Fin n, ‖(p.weight k : ℂ) * (g i).coeff k * (f i).coeff k‖ := norm_sum_le _ _
        _ = ∑ i : Fin n, (p.weight k * ‖(g i).coeff k‖) * ‖(f i).coeff k‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        _ ≤ ∑ i : Fin n, M * ‖(f i).coeff k‖ := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hgi : ‖g i‖ ≤ M := (Finset.le_sup' (fun j : Fin n ↦ ‖g j‖)
            (Finset.mem_univ i)).trans (by dsimp only [M]; linarith)
          exact (weight_mul_norm_coeff_le_norm (g i) k).trans hgi
    rw [← Finset.mul_sum] at hnorm1
    rw [div_eq_mul_inv, mul_comm]
    calc
      (p.weight k)⁻¹ * M⁻¹ ≤ (M * ∑ i : Fin n, ‖(f i).coeff k‖) * M⁻¹ :=
        mul_le_mul_of_nonneg_right hnorm1 (inv_nonneg.mpr hM.le)
      _ = ∑ i : Fin n, ‖(f i).coeff k‖ := by field_simp [hM.ne']

/-- Unimodularity characterization in `𝒜 p`: `Ring.IsUnimodularTuple f` holds iff the coefficient
norms satisfy the uniform corona lower bound. -/
theorem corona_isUnimodularTuple_iff {n : ℕ} (hn : 0 < n) (f : Fin n → 𝒜 p) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, δ / p.weight k ≤ ∑ i : Fin n, ‖(f i).coeff k‖) ↔
      Ring.IsUnimodularTuple f :=
  (corona_bezout_iff hn f).trans Ring.isUnimodularTuple_iff.symm

end CoronaTheorem

end EntireHadamardAlgebra

/-! ### Erratum 1: Raw Taylor functional vs weighted coordinate character -/

section CharactersAndErratum1

/-- The raw `k`-th Taylor coefficient functional `f ↦ f.coeff k` on `𝒜 p`. Unlike `charAt p k`,
this functional fails to preserve `1` and multiplication whenever `p.weight k ≠ 1`. -/
noncomputable def sourcePhi (p : EntireWeight) (k : ℕ) : 𝒜 p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    (LinearMap.proj k ∘ₗ EntireHadamardAlgebra.coeff)
    (p.weight k)⁻¹
    fun f ↦ by
      have hle := EntireHadamardAlgebra.weight_mul_norm_coeff_le_norm f k
      have hp : 0 < p.weight k := p.pos k
      have hdiv : ‖f.coeff k‖ ≤ ‖f‖ / p.weight k := (le_div_iff₀' hp).mpr hle
      simpa [div_eq_inv_mul] using hdiv

/-- Definitional expansion of `sourcePhi`. -/
theorem sourcePhi_def (p : EntireWeight) (k : ℕ) :
    (sourcePhi p k : 𝒜 p → ℂ) = fun f ↦ f.coeff k := rfl

/-- Evaluating `sourcePhi p k` at `f : 𝒜 p` yields `f.coeff k`. -/
@[simp, grind =]
theorem sourcePhi_apply (p : EntireWeight) (k : ℕ) (f : 𝒜 p) :
    sourcePhi p k f = f.coeff k := rfl

/-- Whenever `p.weight k ≠ 1`, the raw Taylor functional `sourcePhi p k` fails to map `1` to `1`. -/
theorem sourcePhi_one_ne_one_of_weight_ne_one {p : EntireWeight} {k : ℕ} (hk : p.weight k ≠ 1) :
    sourcePhi p k 1 ≠ 1 := by
  rw [sourcePhi_apply, EntireHadamardAlgebra.coeff_one]
  intro h
  have h1 : (p.weight k : ℂ) = 1 := inv_eq_one.mp h
  exact hk (Complex.ofReal_inj.mp h1)

/-- Whenever `p.weight k ≠ 1`, the raw Taylor functional `sourcePhi p k` fails multiplicativity at
`monomial k 1`. -/
theorem sourcePhi_not_mul_of_weight_ne_one {p : EntireWeight} {k : ℕ} (hk : p.weight k ≠ 1) :
    sourcePhi p k (EntireHadamardAlgebra.monomial k 1 * EntireHadamardAlgebra.monomial k 1) ≠
      sourcePhi p k (EntireHadamardAlgebra.monomial k 1) *
        sourcePhi p k (EntireHadamardAlgebra.monomial k 1) := by
  simp only [sourcePhi_apply, EntireHadamardAlgebra.coeff_mul,
    EntireHadamardAlgebra.coeff_monomial, ↓reduceIte, mul_one]
  intro h
  exact hk (Complex.ofReal_inj.mp h)

/-- Counterexample on `shiftedFactorialWeight`: `sourcePhi` fails unitality for every `k : ℕ`. -/
theorem sourcePhi_shiftedFactorial_ne_one (k : ℕ) :
    sourcePhi shiftedFactorialWeight k 1 ≠ 1 :=
  sourcePhi_one_ne_one_of_weight_ne_one (shiftedFactorialWeight_weight_ne_one k)

/-- Counterexample on `shiftedFactorialWeight`: `sourcePhi` fails multiplicativity for every
`k : ℕ`. -/
theorem sourcePhi_shiftedFactorial_ne_mul (k : ℕ) :
    sourcePhi shiftedFactorialWeight k
        (EntireHadamardAlgebra.monomial k 1 * EntireHadamardAlgebra.monomial k 1) ≠
      sourcePhi shiftedFactorialWeight k (EntireHadamardAlgebra.monomial k 1) *
        sourcePhi shiftedFactorialWeight k (EntireHadamardAlgebra.monomial k 1) :=
  sourcePhi_not_mul_of_weight_ne_one (shiftedFactorialWeight_weight_ne_one k)

/-- The corrected weighted coordinate Gelfand character `f ↦ (p.weight k : ℂ) * f.coeff k` in
`WeakDual.characterSpace ℂ (𝒜 p)`. -/
noncomputable def charAt (p : EntireWeight) (k : ℕ) : WeakDual.characterSpace ℂ (𝒜 p) where
  val := LinearMap.mkContinuous
    (EntireHadamardAlgebra.charAlgHom p k).toLinearMap 1 fun f ↦ by
      simpa only [AlgHom.toLinearMap_apply, one_mul] using
        EntireHadamardAlgebra.norm_charAlgHom_apply_le p k f
  property := by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
    exact ⟨map_one (EntireHadamardAlgebra.charAlgHom p k),
      map_mul (EntireHadamardAlgebra.charAlgHom p k)⟩

/-- Definitional expansion of `charAt`. -/
theorem charAt_def (p : EntireWeight) (k : ℕ) :
    (charAt p k : 𝒜 p → ℂ) = fun f ↦ (p.weight k : ℂ) * f.coeff k := rfl

/-- Evaluating `charAt p k` at `f : 𝒜 p` returns `(p.weight k : ℂ) * f.coeff k`. -/
@[simp, grind =]
theorem charAt_apply (p : EntireWeight) (k : ℕ) (f : 𝒜 p) :
    charAt p k f = (p.weight k : ℂ) * f.coeff k := rfl

/-- The kernel of `charAt p k` equals the fixed maximal ideal `fixedIdeal p k`. -/
theorem ker_charAt_eq_fixedIdeal (p : EntireWeight) (k : ℕ) :
    RingHom.ker (charAt p k) = EntireHadamardAlgebra.fixedIdeal p k := by
  ext f
  rw [RingHom.mem_ker, charAt_apply, EntireHadamardAlgebra.mem_fixedIdeal_iff, mul_eq_zero,
    or_iff_right (Complex.ofReal_ne_zero.mpr (p.ne_zero k))]

/-- The weighted coordinate characters `{charAt p k : k ∈ ℕ}` are weak-$*$ dense in
`WeakDual.characterSpace ℂ (𝒜 p)` (i.e., `charAt p` satisfies `HasCoronaProperty`). -/
theorem hasCoronaProperty_charAt (p : EntireWeight) : HasCoronaProperty (charAt p) := by
  rw [hasCoronaProperty_iff_forall_isUnimodularTuple]
  intro n hn f ⟨ε, hε, hlow⟩
  refine (EntireHadamardAlgebra.corona_isUnimodularTuple_iff hn f).mp ⟨ε, hε, fun k ↦ ?_⟩
  have hpos : 0 < p.weight k := p.pos k
  have hk := (hlow k).le
  have hnorm : ∀ i : Fin n, ‖charAt p k (f i)‖ = p.weight k * ‖(f i).coeff k‖ := fun i ↦ by
    rw [charAt_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  simp_rw [hnorm, ← Finset.mul_sum] at hk
  exact (div_le_iff₀' hpos).mpr hk

end CharactersAndErratum1

/-! ### Net convergence, discrete embedding, and non-fixed characters -/

section NetConvergenceAndEmbedding

/-- A filter/net `(charAt p (k i))` converges to `charAt p k₀` in the Gelfand topology if and
only if `k i = k₀` eventually. -/
theorem tendsto_charAt_iff {ι : Type*} {l : Filter ι} (p : EntireWeight)
    (k : ι → ℕ) (k₀ : ℕ) :
    Filter.Tendsto (fun i ↦ charAt p (k i)) l (𝓝 (charAt p k₀)) ↔ ∀ᶠ i in l, k i = k₀ := by
  refine ⟨fun h ↦ ?_, fun hk ↦ tendsto_const_nhds.congr' (hk.mono fun i hi ↦ by
    dsimp only; rw [hi])⟩
  let f : 𝒜 p := EntireHadamardAlgebra.monomial k₀ 1
  have hev : Continuous (fun φ : WeakDual.characterSpace ℂ (𝒜 p) ↦ φ f) :=
    (WeakDual.eval_continuous f).comp continuous_subtype_val
  have hlim : Filter.Tendsto (fun i ↦ charAt p (k i) f) l (𝓝 (charAt p k₀ f)) :=
    (hev.tendsto (charAt p k₀)).comp h
  have hball : Metric.ball (charAt p k₀ f) (p.weight k₀) ∈ 𝓝 (charAt p k₀ f) :=
    Metric.ball_mem_nhds _ (p.pos k₀)
  filter_upwards [hlim hball] with i hi
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hi
  by_contra hne
  have h0 : charAt p (k i) f = 0 := by
    simp [f, charAt_apply, EntireHadamardAlgebra.coeff_monomial, hne]
  have h1 : charAt p k₀ f = (p.weight k₀ : ℂ) := by
    simp [f, charAt_apply, EntireHadamardAlgebra.coeff_monomial]
  rw [h0, h1, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (p.nonneg k₀)] at hi
  exact hi.false

/-- The map `charAt p : ℕ → WeakDual.characterSpace ℂ (𝒜 p)` is injective. -/
theorem charAt_injective (p : EntireWeight) : Function.Injective (charAt p) := by
  intro m n hmn
  have hm := congrArg (fun φ : WeakDual.characterSpace ℂ (𝒜 p) ↦
    φ (EntireHadamardAlgebra.monomial n 1)) hmn
  simp only [charAt_apply, EntireHadamardAlgebra.coeff_monomial] at hm
  by_contra hne
  simp only [hne, ↓reduceIte, mul_zero, mul_one] at hm
  exact Complex.ofReal_ne_zero.mpr (p.ne_zero n) hm.symm

/-- `charAt p` is a topological embedding of discrete `ℕ` into `WeakDual.characterSpace ℂ (𝒜 p)`. -/
theorem isEmbedding_charAt (p : EntireWeight) : Topology.IsEmbedding (charAt p) := by
  have hcont : Continuous (charAt p) := continuous_of_discreteTopology
  refine ⟨Topology.isInducing_iff_nhds.mpr fun k₀ ↦
    le_antisymm (hcont.tendsto k₀).le_comap ?_, charAt_injective p⟩
  rw [nhds_discrete (α := ℕ)]
  exact Filter.le_pure_iff.mpr ((tendsto_charAt_iff p id k₀).mp Filter.tendsto_comap)

/-- Homeomorphism between `ℕ` and the image `Set.range (charAt p)` in the Gelfand topology. -/
noncomputable def rangeCharAtHomeomorphNat (p : EntireWeight) : ℕ ≃ₜ Set.range (charAt p) :=
  (isEmbedding_charAt p).toHomeomorph

/-- Applying `rangeCharAtHomeomorphNat p` returns `charAt p k` in `Set.range (charAt p)`. -/
@[simp]
theorem rangeCharAtHomeomorphNat_apply (p : EntireWeight) (k : ℕ) :
    ((rangeCharAtHomeomorphNat p k : Set.range (charAt p)) : WeakDual.characterSpace ℂ (𝒜 p)) =
      charAt p k := rfl

/-- Not every Gelfand character on `𝒜 p` is of the form `charAt p k` for some `k : ℕ`. -/
theorem exists_character_notMem_range_charAt (p : EntireWeight) :
    ∃ φ : WeakDual.characterSpace ℂ (𝒜 p), φ ∉ Set.range (charAt p) := by
  by_contra hall
  push Not at hall
  have hsurj : Function.Surjective (charAt p) := fun φ ↦ hall φ
  have hhomeo : ℕ ≃ₜ WeakDual.characterSpace ℂ (𝒜 p) :=
    (isEmbedding_charAt p).toHomeomorphOfSurjective hsurj
  exact @not_finite ℕ inferInstance
    (@finite_of_compact_of_discrete ℕ _ hhomeo.symm.compactSpace inferInstance)

end NetConvergenceAndEmbedding

/-! ### Example 5.4: Explicit non-fixed maximal ideals -/

namespace EntireHadamardAlgebra

section SubseqIdeal

/-- The ideal `I_k = {f : 𝒜 p | Tendsto (fun n ↦ (p.weight (k n) : ℂ) * f.coeff (k n)) atTop (𝓝 0)}`
associated to an index sequence `k : ℕ → ℕ`. -/
def subseqIdeal (p : EntireWeight) (k : ℕ → ℕ) : Ideal (𝒜 p) where
  carrier := {f : 𝒜 p |
    Filter.Tendsto (fun n ↦ (p.weight (k n) : ℂ) * f.coeff (k n)) Filter.atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    dsimp only [Set.mem_ofPred_eq] at hf hg ⊢
    have hsum : (fun n ↦ (p.weight (k n) : ℂ) * (f + g).coeff (k n)) =
        (fun n ↦ (p.weight (k n) : ℂ) * f.coeff (k n) +
          (p.weight (k n) : ℂ) * g.coeff (k n)) := by
      ext n; rw [coeff_add]; ring
    rw [hsum]
    simpa only [add_zero] using hf.add hg
  smul_mem' g f hf := by
    dsimp only [Set.mem_ofPred_eq, smul_eq_mul] at hf ⊢
    rw [tendsto_zero_iff_norm_tendsto_zero] at hf ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hf.const_mul ‖g‖)
    have hpos : 0 < p.weight (k n) := p.pos (k n)
    have hg_le : p.weight (k n) * ‖g.coeff (k n)‖ ≤ ‖g‖ :=
      weight_mul_norm_coeff_le_norm g (k n)
    rw [coeff_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
    calc
      p.weight (k n) * (p.weight (k n) * ‖g.coeff (k n)‖ * ‖f.coeff (k n)‖)
          = (p.weight (k n) * ‖g.coeff (k n)‖) * (p.weight (k n) * ‖f.coeff (k n)‖) := by ring
      _ ≤ ‖g‖ * ‖(p.weight (k n) : ℂ) * f.coeff (k n)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        exact mul_le_mul_of_nonneg_right hg_le (mul_nonneg hpos.le (norm_nonneg _))

/-- Definitional characterization of the carrier of `subseqIdeal p k`. -/
theorem subseqIdeal_def (p : EntireWeight) (k : ℕ → ℕ) :
    (subseqIdeal p k : Set (𝒜 p)) = {f : 𝒜 p |
      Filter.Tendsto (fun n ↦ (p.weight (k n) : ℂ) * f.coeff (k n)) Filter.atTop (𝓝 0)} := rfl

/-- Membership characterization for `subseqIdeal p k`. -/
@[simp, grind =]
theorem mem_subseqIdeal_iff {p : EntireWeight} {k : ℕ → ℕ} {f : 𝒜 p} :
    f ∈ subseqIdeal p k ↔
      Filter.Tendsto (fun n ↦ (p.weight (k n) : ℂ) * f.coeff (k n)) Filter.atTop (𝓝 0) :=
  Iff.rfl

/-- The identity element `1 : 𝒜 p` does not belong to `subseqIdeal p k`. -/
theorem one_notMem_subseqIdeal (p : EntireWeight) (k : ℕ → ℕ) :
    (1 : 𝒜 p) ∉ subseqIdeal p k := by
  rw [mem_subseqIdeal_iff]
  have h1 : (fun n ↦ (p.weight (k n) : ℂ) * (1 : 𝒜 p).coeff (k n)) = fun _ ↦ 1 := by
    ext n
    rw [coeff_one, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (p.ne_zero (k n)))]
  rw [h1]
  intro h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- Every `subseqIdeal p k` is a proper ideal of `𝒜 p`. -/
theorem subseqIdeal_ne_top (p : EntireWeight) (k : ℕ → ℕ) : subseqIdeal p k ≠ ⊤ :=
  fun h ↦ one_notMem_subseqIdeal p k (h ▸ Submodule.mem_top)

/-- If `k n → ∞`, every monomial `monomial m 1` belongs to `subseqIdeal p k`. -/
theorem monomial_mem_subseqIdeal (p : EntireWeight) {k : ℕ → ℕ}
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop) (m : ℕ) :
    monomial (p := p) m 1 ∈ subseqIdeal p k := by
  rw [mem_subseqIdeal_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hk.eventually_gt_atTop m] with n hn
  simp [coeff_monomial, hn.ne']

/-- If `k n → ∞`, there exists a maximal ideal `M ≥ subseqIdeal p k` distinct from every fixed
maximal ideal `RingHom.ker (charAt p m)`. -/
theorem exists_maximal_ge_subseqIdeal_ne_ker_charAt (p : EntireWeight) {k : ℕ → ℕ}
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop) :
    ∃ M : Ideal (𝒜 p), M.IsMaximal ∧ subseqIdeal p k ≤ M ∧
      ∀ m : ℕ, M ≠ RingHom.ker (charAt p m) := by
  obtain ⟨M, hM, hle⟩ := (subseqIdeal p k).exists_le_maximal (subseqIdeal_ne_top p k)
  refine ⟨M, hM, hle, fun m hEq ↦ ?_⟩
  have hmem : monomial (p := p) m 1 ∈ RingHom.ker (charAt p m) :=
    hEq ▸ hle (monomial_mem_subseqIdeal p hk m)
  simp only [RingHom.mem_ker, charAt_apply, coeff_monomial, ↓reduceIte, mul_one] at hmem
  exact Complex.ofReal_ne_zero.mpr (p.ne_zero m) hmem

/-- Specialization of `exists_maximal_ge_subseqIdeal_ne_ker_charAt` to strictly increasing
subsequences `k : ℕ → ℕ`. -/
theorem exists_maximal_ge_subseqIdeal_ne_ker_charAt_of_strictMono (p : EntireWeight) {k : ℕ → ℕ}
    (hk : StrictMono k) :
    ∃ M : Ideal (𝒜 p), M.IsMaximal ∧ subseqIdeal p k ≤ M ∧
      ∀ m : ℕ, M ≠ RingHom.ker (charAt p m) :=
  exists_maximal_ge_subseqIdeal_ne_ker_charAt p hk.tendsto_atTop

end SubseqIdeal

end EntireHadamardAlgebra

/-! ### Erratum 2, total disconnectedness, and non-contractibility -/

section ConnectednessAndTotalDisconnectedness

/-- For any `S : Set ℕ`, the locus `{φ : WeakDual.characterSpace ℂ (𝒜 p) |
φ (indicatorIdempotent p S) = 1}` is clopen in the Gelfand topology. -/
theorem isClopen_characterSpace_eval_eq_one (p : EntireWeight) (S : Set ℕ) :
    IsClopen {φ : WeakDual.characterSpace ℂ (𝒜 p) |
      φ (EntireHadamardAlgebra.indicatorIdempotent p S) = 1} := by
  let e := EntireHadamardAlgebra.indicatorIdempotent p S
  have he : IsIdempotentElem e := EntireHadamardAlgebra.isIdempotentElem_indicatorIdempotent p S
  have heval : Continuous (fun φ : WeakDual.characterSpace ℂ (𝒜 p) ↦ φ e) :=
    (WeakDual.eval_continuous e).comp continuous_subtype_val
  refine ⟨isClosed_singleton.preimage heval, ?_⟩
  have hopen_eq : {φ : WeakDual.characterSpace ℂ (𝒜 p) | φ e = 1} =
      (fun φ : WeakDual.characterSpace ℂ (𝒜 p) ↦ φ e) ⁻¹' ({0}ᶜ) := by
    ext φ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    have hmul : φ e * (φ e - 1) = 0 := by
      rw [mul_sub, mul_one, ← map_mul, he.eq, sub_self]
    constructor
    · intro h1; rw [h1]; exact one_ne_zero
    · intro h0; exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h0)
  rw [hopen_eq]
  exact isClosed_singleton.isOpen_compl.preimage heval

/-- For every weight `p : EntireWeight`, the Gelfand character space
`WeakDual.characterSpace ℂ (𝒜 p)` is disconnected. -/
theorem not_connectedSpace_characterSpace (p : EntireWeight) :
    ¬ ConnectedSpace (WeakDual.characterSpace ℂ (𝒜 p)) := by
  intro hconn
  let E : Set (WeakDual.characterSpace ℂ (𝒜 p)) :=
    {φ | φ (EntireHadamardAlgebra.indicatorIdempotent p {n : ℕ | Even n}) = 1}
  have hclopen : IsClopen E := isClopen_characterSpace_eval_eq_one p {n : ℕ | Even n}
  have h0 : charAt p 0 ∈ E := by
    simp [E, charAt_apply, EntireHadamardAlgebra.coeff_indicatorIdempotent,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (p.ne_zero 0))]
  have h1 : charAt p 1 ∉ E := by
    simp [E, charAt_apply, EntireHadamardAlgebra.coeff_indicatorIdempotent]
  have huniv : E = Set.univ := hclopen.eq_univ ⟨charAt p 0, h0⟩
  exact h1 (huniv.symm ▸ Set.mem_univ _)

/-- Counterexample on `shiftedFactorialWeight`: `shiftedFactorialWeight` satisfies
`∀ n, weight n ≠ 1`, yet its character space is disconnected. -/
theorem not_connectedSpace_characterSpace_shiftedFactorial :
    ¬ ConnectedSpace (WeakDual.characterSpace ℂ (𝒜 shiftedFactorialWeight)) :=
  not_connectedSpace_characterSpace shiftedFactorialWeight

/-- Existence witness of a weight `p : EntireWeight` satisfying `∀ n, p.weight n ≠ 1` whose
character space `WeakDual.characterSpace ℂ (𝒜 p)` is disconnected. -/
theorem exists_weight_ne_one_not_connectedSpace_characterSpace :
    ∃ p : EntireWeight, (∀ n : ℕ, p.weight n ≠ 1) ∧
      ¬ ConnectedSpace (WeakDual.characterSpace ℂ (𝒜 p)) :=
  ⟨shiftedFactorialWeight, shiftedFactorialWeight_weight_ne_one,
    not_connectedSpace_characterSpace_shiftedFactorial⟩

private theorem exists_fin_indicatorIdempotent_norm_sub_lt (p : EntireWeight) (f : 𝒜 p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (S : Fin m → Set ℕ),
      ‖f - ∑ j : Fin m, c j • EntireHadamardAlgebra.indicatorIdempotent p (S j)‖ ≤ ε := by
  classical
  let K : Set ℂ := Metric.closedBall (0 : ℂ) ‖f‖
  have hK : IsCompact K := isCompact_closedBall 0 ‖f‖
  have hcov : K ⊆ ⋃ w ∈ K, Metric.ball w ε := fun w hw ↦
    Set.mem_biUnion hw (Metric.mem_ball_self hε)
  obtain ⟨t, -, htfin, htcov⟩ := hK.elim_finite_subcover_image
    (fun (w : ℂ) (_ : w ∈ K) ↦ Metric.isOpen_ball) hcov
  let tf : Finset ℂ := htfin.toFinset
  let m : ℕ := tf.card
  let e : Fin m ≃ tf := (Finset.equivFin tf).symm
  let c : Fin m → ℂ := fun j ↦ (e j).1
  have hmem : ∀ n : ℕ, (p.weight n : ℂ) * f.coeff n ∈ K := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (p.nonneg n)]
    exact EntireHadamardAlgebra.weight_mul_norm_coeff_le_norm f n
  have hex : ∀ n : ℕ, ∃ j : Fin m, ‖(p.weight n : ℂ) * f.coeff n - c j‖ < ε := fun n ↦ by
    obtain ⟨w, hwt, hwball⟩ := Set.mem_iUnion₂.mp (htcov (hmem n))
    refine ⟨e.symm ⟨w, htfin.mem_toFinset.mpr hwt⟩, ?_⟩
    have hc : c (e.symm ⟨w, htfin.mem_toFinset.mpr hwt⟩) = w := by simp [c]
    simpa [hc, Metric.mem_ball, dist_eq_norm] using hwball
  choose τ hτ using hex
  let S : Fin m → Set ℕ := fun j ↦ {n : ℕ | τ n = j}
  refine ⟨m, c, S, (EntireHadamardAlgebra.norm_le_iff hε.le).mpr fun n ↦ ?_⟩
  have hsum_coeff : (∑ j : Fin m, c j • EntireHadamardAlgebra.indicatorIdempotent p (S j)).coeff n =
      c (τ n) * (p.weight n : ℂ)⁻¹ := by
    rw [map_sum]
    simp only [Finset.sum_apply, EntireHadamardAlgebra.coeff_smul,
      EntireHadamardAlgebra.coeff_indicatorIdempotent]
    rw [Finset.sum_eq_single (τ n)]
    · simp [S]
    · intro j _ hj
      simp [S, hj.symm]
    · intro hnot
      exact absurd (Finset.mem_univ (τ n)) hnot
  rw [EntireHadamardAlgebra.coeff_sub, hsum_coeff]
  have hp : (p.weight n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero n)
  have heq : (p.weight n : ℂ) * (f.coeff n - c (τ n) * (p.weight n : ℂ)⁻¹) =
      (p.weight n : ℂ) * f.coeff n - c (τ n) := by
    rw [mul_sub, mul_left_comm, mul_inv_cancel₀ hp, mul_one]
  have hmul : p.weight n * ‖f.coeff n - c (τ n) * (p.weight n : ℂ)⁻¹‖ =
      ‖(p.weight n : ℂ) * f.coeff n - c (τ n)‖ := by
    rw [← heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg n)]
  rw [hmul]
  exact (hτ n).le

/-- The Gelfand character space `WeakDual.characterSpace ℂ (𝒜 p)` is totally separated. -/
theorem totallySeparatedSpace_characterSpace (p : EntireWeight) :
    TotallySeparatedSpace (WeakDual.characterSpace ℂ (𝒜 p)) := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro φ ψ hne
  have hex : ∃ f : 𝒜 p, φ f ≠ ψ f := by
    by_contra hall
    push Not at hall
    exact hne (WeakDual.CharacterSpace.ext hall)
  obtain ⟨f, hf⟩ := hex
  let ε : ℝ := ‖φ f - ψ f‖ / 3
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hf)) (by norm_num)
  obtain ⟨m, c, S, hg⟩ := exists_fin_indicatorIdempotent_norm_sub_lt p f hε
  let g : 𝒜 p := ∑ j : Fin m, c j • EntireHadamardAlgebra.indicatorIdempotent p (S j)
  have hφg : ‖φ f - φ g‖ ≤ ε := by
    simpa only [← map_sub] using (AlgHom.norm_apply_le_self φ (f - g)).trans hg
  have hψg : ‖ψ f - ψ g‖ ≤ ε := by
    simpa only [← map_sub] using (AlgHom.norm_apply_le_self ψ (f - g)).trans hg
  have hdiff : φ g ≠ ψ g := by
    intro heq
    have htri : ‖φ f - ψ f‖ ≤ ‖φ f - φ g‖ + ‖ψ g - ψ f‖ := by
      simpa only [heq] using norm_sub_le_norm_sub_add_norm_sub (φ f) (φ g) (ψ f)
    have hle : ‖φ f - ψ f‖ ≤ 2 * ε := by
      have hsym : ‖ψ g - ψ f‖ = ‖ψ f - ψ g‖ := norm_sub_rev _ _
      linarith
    have h3 : ‖φ f - ψ f‖ = 3 * ε := by dsimp only [ε]; ring
    linarith
  have hj : ∃ j : Fin m,
      φ (EntireHadamardAlgebra.indicatorIdempotent p (S j)) ≠
        ψ (EntireHadamardAlgebra.indicatorIdempotent p (S j)) := by
    by_contra hall
    push Not at hall
    apply hdiff
    simp only [g, map_sum, map_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hall j]
  obtain ⟨j, hjne⟩ := hj
  let e := EntireHadamardAlgebra.indicatorIdempotent p (S j)
  have he : IsIdempotentElem e :=
    EntireHadamardAlgebra.isIdempotentElem_indicatorIdempotent p (S j)
  have he_val : ∀ χ : WeakDual.characterSpace ℂ (𝒜 p), χ e = 0 ∨ χ e = 1 := fun χ ↦ by
    have hmul : χ e * (χ e - 1) = 0 := by rw [mul_sub, mul_one, ← map_mul, he.eq, sub_self]
    exact (mul_eq_zero.mp hmul).imp_right sub_eq_zero.mp
  let U : Set (WeakDual.characterSpace ℂ (𝒜 p)) := {χ | χ e = 1}
  have hU : IsClopen U := isClopen_characterSpace_eval_eq_one p (S j)
  rcases he_val φ with hφ0 | hφ1
  · have hψ1 : ψ e = 1 := (he_val ψ).resolve_left fun hψ0 ↦ hjne (hφ0.trans hψ0.symm)
    exact ⟨Uᶜ, hU.compl, fun h ↦ one_ne_zero (h.symm.trans hφ0), fun h ↦ h (by simpa [U] using hψ1)⟩
  · have hψ0 : ψ e = 0 := (he_val ψ).resolve_right fun hψ1 ↦ hjne (hφ1.trans hψ1.symm)
    exact ⟨U, hU, hφ1, fun h ↦ one_ne_zero (h.symm.trans hψ0)⟩

/-- The Gelfand character space `WeakDual.characterSpace ℂ (𝒜 p)` is totally disconnected. -/
instance totallyDisconnectedSpace_characterSpace (p : EntireWeight) :
    TotallyDisconnectedSpace (WeakDual.characterSpace ℂ (𝒜 p)) :=
  (totallySeparatedSpace_characterSpace p).totallyDisconnectedSpace

/-- The Gelfand character space `WeakDual.characterSpace ℂ (𝒜 p)` is not contractible. -/
theorem not_contractibleSpace_characterSpace (p : EntireWeight) :
    ¬ ContractibleSpace (WeakDual.characterSpace ℂ (𝒜 p)) := by
  intro _
  exact not_connectedSpace_characterSpace p PathConnectedSpace.connectedSpace

end ConnectednessAndTotalDisconnectedness

/-! ### Softness and vanishing of first sheaf and Čech cohomology -/

section ProfiniteCohomology

open TopCat

/-- On a compact Hausdorff totally disconnected space `X`, the locally constant abelian sheaf
`locallyConstantAbSheaf X R` is soft for any ring `R`. -/
theorem isSoft_locallyConstantAbSheaf_of_totallyDisconnected
    {X : TopCat.{u}} [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    (R : Type u) [Ring R] :
    (locallyConstantAbSheaf X R).IsSoft := by
  refine TopCat.Sheaf.IsNhdsSoft.isSoft _ (hF_nhds := ⟨fun S U hSU s ↦ ?_⟩)
  obtain ⟨C, hC_clopen, hSC, hCU⟩ :=
    exists_clopen_of_closed_subset_open S.isClosed U.isOpen hSU
  let V : Opens X := ⟨C, hC_clopen.isOpen⟩
  have hVU : V ≤ U := hCU
  classical
  let s_lc : LocallyConstant U R := s
  let tFun : ↥(⊤ : Opens X) → R := fun y ↦ if hy : y.1 ∈ C then s_lc ⟨y.1, hCU hy⟩ else 0
  have htFun_pos : ∀ (w : ↥(⊤ : Opens X)) (hw : w.1 ∈ C),
      tFun w = s_lc ⟨w.1, hCU hw⟩ := fun w hw ↦ by
    dsimp only [tFun]
    split_ifs
    rfl
  have htFun_neg : ∀ (w : ↥(⊤ : Opens X)) (hw : w.1 ∉ C), tFun w = 0 := fun w hw ↦ by
    dsimp only [tFun]
    split_ifs
    rfl
  have ht_lc : IsLocallyConstant tFun := by
    refine (IsLocallyConstant.iff_eventually_eq tFun).mpr fun y ↦ ?_
    by_cases hy : y.1 ∈ C
    · have hs_ev : ∀ᶠ z in 𝓝 ⟨y.1, hCU hy⟩, s_lc z = s_lc ⟨y.1, hCU hy⟩ :=
        (IsLocallyConstant.iff_eventually_eq s_lc).mp s_lc.isLocallyConstant ⟨y.1, hCU hy⟩
      have hmap_ev : ∀ᶠ z : ↥(⊤ : Opens X) in 𝓝 y,
          ∃ hz : z.1 ∈ C, s_lc ⟨z.1, hCU hz⟩ = s_lc ⟨y.1, hCU hy⟩ := by
        obtain ⟨W, hW_sub, hW_open, hyW⟩ := mem_nhds_iff.mp hs_ev
        let W' : Set ↥(⊤ : Opens X) := {z | z.1 ∈ C ∧ ∃ hz : z.1 ∈ U, (⟨z.1, hz⟩ : U) ∈ W}
        have hW'_open : IsOpen W' := by
          let f : ↥(⊤ : Opens X) → X := Subtype.val
          have heq : W' = (f ⁻¹' C) ∩ (f ⁻¹' (Subtype.val '' W)) := by
            ext z
            simp only [W', Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image,
              Subtype.exists]
            refine and_congr_right fun _ ↦ ⟨fun ⟨hzU, hzW⟩ ↦ ⟨z.1, hzU, hzW, rfl⟩, ?_⟩
            rintro ⟨w, hwU, hwW, hwz⟩
            have hzeq : z.1 = w := hwz.symm
            subst hzeq
            exact ⟨hwU, hwW⟩
          rw [heq]
          exact (hC_clopen.isOpen.preimage continuous_subtype_val).inter
            ((U.isOpen.isOpenMap_subtype_val W hW_open).preimage continuous_subtype_val)
        have hyW' : y ∈ W' := ⟨hy, hCU hy, hyW⟩
        filter_upwards [hW'_open.mem_nhds hyW'] with z ⟨hzC, hzU, hzW⟩
        exact ⟨hzC, hW_sub hzW⟩
      filter_upwards [hmap_ev] with z ⟨hzC, hzeq⟩
      exact (htFun_pos z hzC).trans (hzeq.trans (htFun_pos y hy).symm)
    · have hCc_open : IsOpen Cᶜ := hC_clopen.isClosed.isOpen_compl
      have htop_ev : ∀ᶠ z : ↥(⊤ : Opens X) in 𝓝 y, z.1 ∈ Cᶜ :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (hCc_open.mem_nhds hy)
      filter_upwards [htop_ev] with z hz
      exact (htFun_neg z hz).trans (htFun_neg y hy).symm
  let t : (locallyConstantAbSheaf X R).presheaf.obj (op ⊤) := (⟨tFun, ht_lc⟩ : LocallyConstant _ R)
  refine ⟨V, hSC, hVU, t, LocallyConstant.ext fun y ↦ ?_⟩
  exact htFun_pos ⟨y.1, True.intro⟩ y.2

private lemma isZero_cechCohomology_one_of_profinite_aux
    {X : TopCat.{u}} [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    {D : Type*} [Category.{u} D] [Preadditive D] [HasProducts.{u} D]
    [CategoryWithHomology D] [HasColimitsOfShape (TauCeti.Topology.PointOpenCover X) D]
    (G : D ⥤ AddCommGrpCat.{u}) [G.Faithful] [G.PreservesZeroMorphisms]
    (P : X.Sheaf D) :
    IsZero ((TauCeti.Topology.cechCohomology X D 1).obj P.obj) := by
  refine TauCeti.CategoryTheory.isZero_cechCohomology_obj_of_forall_exists_homologyMap_eq_zero
    _ _ 1 G P.obj fun U z ↦ ?_
  obtain ⟨m, W, hW_prop, hW_cov, hW_disj⟩ :=
    U.isOpenCover.exists_finite_nonempty_disjoint_clopen_cover
  choose hW_ne hW_sub using hW_prop
  choose r hr using hW_sub
  have hmem_W : ∀ x : X, ∃ i : Fin m, x ∈ W i := fun x ↦ Set.mem_iUnion.mp (hW_cov (Set.mem_univ x))
  choose idx hidx using hmem_W
  let V : TauCeti.Topology.PointOpenCover X := ⟨fun x ↦ (W (idx x)).toOpens, hidx⟩
  let W_opens : ULift.{u} (Fin m) → Opens X := fun i ↦ (W i.down).toOpens
  let φ₁ : V.toFormalCoproduct ⟶ FormalCoproduct.mk (ULift.{u} (Fin m)) W_opens :=
    ⟨fun x ↦ ULift.up (idx x), fun _ ↦ 𝟙 _⟩
  let φ₂ : FormalCoproduct.mk (ULift.{u} (Fin m)) W_opens ⟶ U.toFormalCoproduct :=
    ⟨fun i ↦ r i.down, fun i ↦ homOfLE (hr i.down)⟩
  let φ : V.toFormalCoproduct ⟶ U.toFormalCoproduct := φ₁ ≫ φ₂
  refine ⟨V, ⟨φ⟩, φ, ?_⟩
  let K := (cechComplexFunctor W_opens).obj P.obj
  have hK1 : IsZero (K.homology 1) := by
    have hi_zero : K.iCycles 1 = 0 := by
      refine Pi.hom_ext _ _ fun a ↦ ?_
      by_cases ha : a 0 = a 1
      · let i : ULift.{u} (Fin m) := a 0
        let a₀ : Fin 2 → ULift.{u} (Fin m) := fun _ ↦ i
        have ha_eq : a = a₀ := funext fun j ↦ by
          fin_cases j <;> simp [a₀, i, ha]
        let k : Fin 3 → ULift.{u} (Fin m) := fun _ ↦ i
        have hd_lhs : K.iCycles 1 ≫ (K.d 1 2 ≫ Pi.π _ k) = 0 :=
          (Category.assoc _ _ _).symm.trans
            ((K.iCycles_d 1 2 =≫ Pi.π _ k).trans zero_comp)
        have hd_eq := congrArg (K.iCycles 1 ≫ ·)
          (TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_π W_opens P.obj 1 k)
        have hd0 := hd_eq.symm.trans hd_lhs
        have hd0_sum := (Preadditive.comp_sum Finset.univ (K.iCycles 1) _).symm.trans hd0
        let f₀ : (∏ᶜ fun j : Fin 3 ↦ W_opens (k j) : Opens X) ⟶
            (∏ᶜ fun j : Fin 2 ↦ W_opens (a₀ j) : Opens X) :=
          Pi.lift fun x ↦ Pi.π (fun j : Fin 3 ↦ W_opens (k j)) ((0 : Fin 3).succAbove x)
        let g₀ : (∏ᶜ fun j : Fin 2 ↦ W_opens (a₀ j) : Opens X) ⟶
            (∏ᶜ fun j : Fin 3 ↦ W_opens (k j) : Opens X) :=
          Pi.lift fun _ ↦ Pi.π (fun j : Fin 2 ↦ W_opens (a₀ j)) 0
        have hf_eq : ∀ m_1 : Fin 3,
            (Pi.lift fun x ↦ Pi.π (fun j ↦ W_opens (k j)) (m_1.succAbove x)) = f₀ :=
          fun _ ↦ Subsingleton.elim _ _
        have hgf : g₀ ≫ f₀ = 𝟙 _ := Subsingleton.elim _ _
        let q := K.iCycles 1 ≫ Pi.π (fun b ↦ P.obj.obj (op ((unop ((Functor.rightOp
          (FormalCoproduct.mk (ULift.{u} (Fin m)) W_opens).cech).obj { len := 1 })).obj b))) a₀ ≫
          P.obj.map f₀.op
        have hterm : ∀ m_1 : Fin 3,
            K.iCycles 1 ≫ ((-1 : ℤ) ^ (m_1 : ℕ) •
              (Pi.π (fun b ↦ P.obj.obj (op ((unop ((Functor.rightOp
                (FormalCoproduct.mk (ULift.{u} (Fin m)) W_opens).cech).obj { len := 1 })).obj
                b))) (k ∘ m_1.succAbove) ≫
                P.obj.map (Pi.lift fun x ↦ Pi.π (fun j ↦ W_opens (k j))
                  (m_1.succAbove x)).op)) =
            (-1 : ℤ) ^ (m_1 : ℕ) • q := fun m_1 ↦ by
          refine (Preadditive.comp_zsmul _ _ _).trans ?_
          rw [hf_eq m_1]
          rfl
        have hsum_q : (∑ m_1 : Fin 3, (-1 : ℤ) ^ (m_1 : ℕ) • q) = q := by
          rw [Fin.sum_univ_three]
          simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_zsmul,
            Fin.val_two, even_two, Even.neg_pow, one_pow, add_neg_cancel, zero_add]
        have hq0 : q = 0 :=
          hsum_q.symm.trans ((Finset.sum_congr rfl fun m_1 _ ↦ (hterm m_1).symm).trans hd0_sum)
        have hid_comp : K.iCycles 1 ≫ Pi.π (fun b ↦ P.obj.obj (op ((unop ((Functor.rightOp
            (FormalCoproduct.mk (ULift.{u} (Fin m)) W_opens).cech).obj { len := 1 })).obj b)))
            a₀ = 0 := by
          have h := (congrArg (· ≫ P.obj.map g₀.op) hq0).trans zero_comp
          have hfg_map : P.obj.map f₀.op ≫ P.obj.map g₀.op = 𝟙 _ := by
            rw [← P.obj.map_comp, ← op_comp, hgf, op_id, P.obj.map_id]
          have hstep : Pi.π (fun b ↦ P.obj.obj (op ((unop ((Functor.rightOp
              (FormalCoproduct.mk (ULift.{u} (Fin m)) W_opens).cech).obj { len := 1 })).obj b)))
              a₀ =
              (Pi.π (fun b ↦ P.obj.obj (op ((unop ((Functor.rightOp
                (FormalCoproduct.mk (ULift.{u} (Fin m)) W_opens).cech).obj { len := 1 })).obj
                b))) a₀ ≫ P.obj.map f₀.op) ≫ P.obj.map g₀.op :=
            (Category.comp_id _).symm.trans
              ((congrArg (_ ≫ ·) hfg_map.symm).trans (Category.assoc _ _ _).symm)
          exact (congrArg (K.iCycles 1 ≫ ·) hstep).trans ((Category.assoc _ _ _).symm.trans h)
        exact ha_eq ▸ hid_comp.trans zero_comp.symm
      · have hbot : (∏ᶜ fun j : Fin 2 ↦ W_opens (a j) : Opens X) = ⊥ := by
          refine eq_bot_iff.2 fun x hx ↦ ?_
          have hx0 : x ∈ W (a 0).down := leOfHom (Pi.π (fun j : Fin 2 ↦ W_opens (a j)) 0) hx
          have hx1 : x ∈ W (a 1).down := leOfHom (Pi.π (fun j : Fin 2 ↦ W_opens (a j)) 1) hx
          have hne : (a 0).down ≠ (a 1).down := fun h ↦ ha (ULift.down_injective h)
          exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hW_disj hne)) hx0 hx1
        exact ((TopCat.Sheaf.isTerminalOfEqEmpty P hbot).isZero).eq_of_tgt _ _
    have hpi0 : K.homologyπ 1 = 0 := by
      have hid0 : 𝟙 (K.cycles 1) = 0 := (cancel_mono (K.iCycles 1)).1 (by simp [hi_zero])
      rw [← Category.id_comp (K.homologyπ 1), hid0, zero_comp]
    exact (IsZero.iff_id_eq_zero _).2 <| (cancel_epi (K.homologyπ 1)).1 (by simp [hpi0])
  have hmap0 : HomologicalComplex.homologyMap
      (TauCeti.CategoryTheory.cechComplexMap P.obj φ) 1 = 0 := by
    change HomologicalComplex.homologyMap
        (TauCeti.CategoryTheory.cechComplexMap P.obj (φ₁ ≫ φ₂)) 1 = 0
    rw [TauCeti.CategoryTheory.cechComplexMap_comp, HomologicalComplex.homologyMap_comp]
    have h2 : HomologicalComplex.homologyMap
        (TauCeti.CategoryTheory.cechComplexMap P.obj φ₂) 1 = 0 := hK1.eq_of_tgt _ _
    rw [h2, zero_comp]
  rw [hmap0, G.map_zero]
  simp

/-- On a compact Hausdorff totally disconnected space `X`, degree-one Čech cohomology of any sheaf
of `R`-modules vanishes. -/
theorem isZero_cechCohomology_one_of_totallyDisconnected
    {X : TopCat.{u}} [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    {R : Type u} [Ring R] (P : X.Sheaf (ModuleCat.{u} R)) :
    IsZero ((TauCeti.Topology.cechCohomology X (ModuleCat.{u} R) 1).obj P.obj) :=
  isZero_cechCohomology_one_of_profinite_aux (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) P

/-- On a compact Hausdorff totally disconnected space `X`, degree-one Čech cohomology of any sheaf
of abelian groups vanishes. -/
theorem isZero_cechCohomology_one_addCommGrp_of_totallyDisconnected
    {X : TopCat.{u}} [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    (F : X.Sheaf AddCommGrpCat.{u}) :
    IsZero ((TauCeti.Topology.cechCohomology X AddCommGrpCat.{u} 1).obj F.obj) :=
  isZero_cechCohomology_one_of_profinite_aux (𝟭 AddCommGrpCat.{u}) F

end ProfiniteCohomology

section CohomologyOfCharacterSpace

/-- The locally constant abelian sheaf `ℤ` on `M(𝒜 p)` is soft. -/
theorem isSoft_locallyConstantAbSheaf_characterSpace (p : EntireWeight) :
    (TopCat.locallyConstantAbSheaf (TopCat.of (WeakDual.characterSpace ℂ (𝒜 p))) ℤ).IsSoft :=
  isSoft_locallyConstantAbSheaf_of_totallyDisconnected ℤ

/-- The first sheaf cohomology `H¹(M(𝒜 p), ℤ)` of the locally constant sheaf `ℤ` vanishes. -/
theorem subsingleton_sheafCohomology_one_characterSpace (p : EntireWeight) :
    Subsingleton (CategoryTheory.Sheaf.H
      (TopCat.locallyConstantAbSheaf (TopCat.of (WeakDual.characterSpace ℂ (𝒜 p))) ℤ) 1) :=
  @TauCeti.Topology.subsingleton_H_succ_of_isSoft _ _ _
    (TopCat.locallyConstantAbSheaf (TopCat.of (WeakDual.characterSpace ℂ (𝒜 p))) ℤ)
    (isSoft_locallyConstantAbSheaf_characterSpace p) 0

/-- For any sheaf `P` of `ℤ`-modules on `M(𝒜 p)`, the first Čech cohomology vanishes. -/
theorem isZero_cechCohomology_one_characterSpace (p : EntireWeight)
    (P : (TopCat.of (WeakDual.characterSpace ℂ (𝒜 p))).Sheaf (ModuleCat.{0} ℤ)) :
    IsZero ((TauCeti.Topology.cechCohomology
      (TopCat.of (WeakDual.characterSpace ℂ (𝒜 p))) (ModuleCat.{0} ℤ) 1).obj P.obj) :=
  isZero_cechCohomology_one_of_totallyDisconnected P

/-- The first Čech cohomology of the constant `ℤ`-module sheaf on `M(𝒜 p)` vanishes. -/
theorem isZero_cechCohomology_one_constantSheaf_characterSpace (p : EntireWeight) :
    IsZero ((TauCeti.Topology.cechCohomology
      (TopCat.of (WeakDual.characterSpace ℂ (𝒜 p))) (ModuleCat.{0} ℤ) 1).obj
        ((CategoryTheory.constantSheaf
          (Opens.grothendieckTopology (TopCat.of (WeakDual.characterSpace ℂ (𝒜 p))))
          (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj) :=
  isZero_cechCohomology_one_characterSpace p _

/-- The first Čech cohomology of `TopCat.locallyConstantAbSheaf` on `M(𝒜 p)` with coefficients in
`ℤ` vanishes. -/
theorem isZero_cechCohomology_one_locallyConstantAbSheaf_characterSpace (p : EntireWeight) :
    IsZero ((TauCeti.Topology.cechCohomology
      (TopCat.of (WeakDual.characterSpace ℂ (𝒜 p))) AddCommGrpCat.{0} 1).obj
        (TopCat.locallyConstantAbSheaf
          (TopCat.of (WeakDual.characterSpace ℂ (𝒜 p))) ℤ).obj) :=
  isZero_cechCohomology_one_addCommGrp_of_totallyDisconnected
    (TopCat.locallyConstantAbSheaf (TopCat.of (WeakDual.characterSpace ℂ (𝒜 p))) ℤ)

end CohomologyOfCharacterSpace

end Papers.arxiv_2303_05316
