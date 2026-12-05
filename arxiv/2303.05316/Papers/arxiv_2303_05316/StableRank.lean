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

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import PaperLib.Analysis.BanachAlgebra.StableRank
public import PaperLib.RingTheory.UnimodularRow.RowCompletion
public import Papers.arxiv_2303_05316.Basic

import PaperLib.LinearAlgebra.Projective.DualBasis

/-!
# Stable Ranks, Hermite Property, and Failure of Projective-Freeness for $\mathcal{A}(\mathbf{p})$

This module formalizes Sections 2–4 of Amol Sasane,
*On a Banach algebra of entire functions with a weighted Hadamard multiplication*
(`arXiv:2303.05316`, `6Entire_BA.tex`), establishing that the
topological stable rank and Bass stable rank of $\mathcal{A}(\mathbf{p})$ both equal $1$, that
$\mathcal{A}(\mathbf{p})$ is an Hermite ring, and that $\mathcal{A}(\mathbf{p})$ fails to be
projective-free.

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_05316`.

* `dense_piLp_isUnimodularTuple_iff`,
  `topologicalStableRank_piLp_eq_topologicalStableRank`: equivalence between density of
  unimodular tuples in the Euclidean `PiLp 2` norm and in the product topology, identifying the
  `PiLp 2` topological stable rank with `Ring.topologicalStableRank`.
* `EntireHadamardAlgebra.hasTopStableRankOne`,
  `EntireHadamardAlgebra.topologicalStableRank_eq_one`,
  `EntireHadamardAlgebra.dense_piLp_isUnimodularTuple_one`: proof that the
  topological stable rank of $\mathcal{A}(\mathbf{p})$ equals $1$.
* `IsReducibleTuple`, `isReducibleTuple_two_iff_isReduciblePair`,
  `isReducibleTuple_three_iff_isReducibleTriple`,
  `hasStableRange_iff_forall_isReducibleTuple`,
  `hasStableRange_iff_forall_isUnimodularTuple`, `bassStableRank_eq_sInf_pos`:
  $(n+1)$-tuple reducibility characterization of `Ring.HasStableRange` and `Ring.bassStableRank`.
* `EntireHadamardAlgebra.hasBassStableRankOne`,
  `EntireHadamardAlgebra.hasBassStableRankOne_direct`,
  `EntireHadamardAlgebra.bassStableRank_eq_one`: proof that the Bass stable rank of
  $\mathcal{A}(\mathbf{p})$ equals $1$, both via `HasTopStableRankOne.hasBassStableRankOne` and via
  the direct constructive factorization of $f_1 + h f_2$.
* `isHermiteRing_iff_forall_matrix_completion`: tall left-invertible matrix completion
  characterization of commutative Hermite rings.
* `IsProjectiveFreeRing`, `isProjectiveFreeRing_iff`,
  `IsProjectiveFreeRing.free_of_projective`, `IsProjectiveFreeRing.isHermiteRing`,
  `isProjectiveFreeRing_iff_forall_idempotent_matrix_conj`: projective-free rings, the
  implication to Hermite rings, and Cohn's idempotent-matrix diagonalization characterization.
* `EntireHadamardAlgebra.instIsHermiteRing`: Hermite ring instance for
  $\mathcal{A}(\mathbf{p})$.
* `EntireHadamardAlgebra.evenIdempotent`,
  `EntireHadamardAlgebra.isIdempotentElem_evenIdempotent`,
  `EntireHadamardAlgebra.evenIdempotent_ne_zero`,
  `EntireHadamardAlgebra.evenIdempotent_ne_one`,
  `EntireHadamardAlgebra.not_isProjectiveFreeRing`: explicit even-Taylor idempotent
  in $\mathcal{A}(\mathbf{p})$ and disproof of `IsProjectiveFreeRing (𝒜 p)`.

## Source correspondence

* `6Entire_BA.tex`:
  - Section 2 (`\section{Topological stable rank of $\calA(\bbp)$ is $1$}`, lines 302–356):
    - Euclidean `PiLp 2` norm: `PiLp.norm_sq_eq_of_L2`,
      `dense_piLp_isUnimodularTuple_iff`,
      `topologicalStableRank_piLp_eq_topologicalStableRank`.
    - Theorem 2.2: `EntireHadamardAlgebra.hasTopStableRankOne`,
      `EntireHadamardAlgebra.topologicalStableRank_eq_one`,
      `EntireHadamardAlgebra.dense_piLp_isUnimodularTuple_one`.
  - Section 3 (`\section{Bass stable rank of $\calA(\bbp)$ is $1$}`, lines 358–450):
    - Definition of reducible $(n+1)$-tuples and Bass stable rank (lines 363–368):
      `IsReducibleTuple`, `hasStableRange_iff_forall_isReducibleTuple`,
      `hasStableRange_iff_forall_isUnimodularTuple`, `bassStableRank_eq_sInf_pos`.
    - Theorem 3.2: `EntireHadamardAlgebra.hasBassStableRankOne`,
      `EntireHadamardAlgebra.hasBassStableRankOne_direct`,
      `EntireHadamardAlgebra.bassStableRank_eq_one`.
  - Section 4 (`\section{$\calA(\bbp)$ is a Hermite ring, but not a projective free ring}`,
    lines 455–550):
    - Hermite vs. projective-free rings and tall-matrix completion (lines 459–488):
      `Ring.IsHermiteRing`, `IsProjectiveFreeRing`,
      `IsProjectiveFreeRing.isHermiteRing`,
      `isHermiteRing_iff_forall_matrix_completion`.
    - Cohn's idempotent-matrix characterization (lines 490–502):
      `isProjectiveFreeRing_iff_forall_idempotent_matrix_conj`.
    - Corollary 4.1 (line 512): `EntireHadamardAlgebra.instIsHermiteRing`.
    - Theorem 4.2 (line 521): `EntireHadamardAlgebra.evenIdempotent`,
      `EntireHadamardAlgebra.isIdempotentElem_evenIdempotent`,
      `EntireHadamardAlgebra.evenIdempotent_ne_zero`,
      `EntireHadamardAlgebra.evenIdempotent_ne_one`,
      `EntireHadamardAlgebra.not_isProjectiveFreeRing`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
universe u v

namespace Papers.arxiv_2303_05316

section RingStableRankAndProjectiveFree

open Ring

/-! ### Euclidean `PiLp 2` topological stable rank -/

section PiLpStableRank

private lemma dense_preimage_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {s : Set Y} : Dense (e ⁻¹' s) ↔ Dense s :=
  ⟨fun hd ↦ by
    have hs : e.symm ⁻¹' (e ⁻¹' s) = s := by ext y; simp
    rw [← hs]; exact hd.preimage e.symm.isOpenMap,
   fun hd ↦ hd.preimage e.isOpenMap⟩

/-- Density of unimodular $n$-tuples in the Euclidean `PiLp 2` norm on $A^n$ is equivalent to
density in the product topology on `Fin n → A`. -/
theorem dense_piLp_isUnimodularTuple_iff {A : Type*} [NormedCommRing A] (n : ℕ) :
    Dense {v : PiLp 2 (fun _ : Fin n ↦ A) | IsUnimodularTuple v.ofLp} ↔
      Dense (unimodularTupleSet A n) := by
  let e : PiLp 2 (fun _ : Fin n ↦ A) ≃ₜ (Fin n → A) :=
    PiLp.homeomorph 2 (fun _ : Fin n ↦ A)
  have hpre :
      {v : PiLp 2 (fun _ : Fin n ↦ A) | IsUnimodularTuple v.ofLp} =
        e ⁻¹' unimodularTupleSet A n := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_unimodularTupleSet_iff]
    rfl
  rw [hpre]
  exact dense_preimage_homeomorph e

/-- For any nontrivial normed commutative ring $A$, the topological stable rank defined using the
Euclidean `PiLp 2` norm and positive indices $n > 0$ equals `Ring.topologicalStableRank A`. -/
theorem topologicalStableRank_piLp_eq_topologicalStableRank {A : Type*} [NormedCommRing A]
    [Nontrivial A] :
    sInf {d : ℕ∞ | ∃ n : ℕ, 0 < n ∧ d = n ∧
      Dense {v : PiLp 2 (fun _ : Fin n ↦ A) | IsUnimodularTuple v.ofLp}} =
      topologicalStableRank A := by
  rw [topologicalStableRank_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, dense_piLp_isUnimodularTuple_iff]
  refine ⟨fun ⟨n, _, hd_eq, hd⟩ ↦ ⟨n, hd_eq, hd⟩, fun ⟨n, hd_eq, hd⟩ ↦ ?_⟩
  refine ⟨n, Nat.pos_of_ne_zero fun hn ↦ ?_, hd_eq, hd⟩
  subst hn
  obtain ⟨f, g, hg⟩ := hd.nonempty
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hg
  exact zero_ne_one hg

end PiLpStableRank

/-! ### Reducible $(n+1)$-tuples and Bass stable range characterization -/

section ReducibleTuple

variable {A : Type*} [CommRing A]

/-- An $(n+1)$-tuple $v : \mathrm{Fin}\,(n + 1) \to A$ is *reducible* if there exists an
$n$-tuple $h : \mathrm{Fin}\,n \to A$ such that the shifted $n$-tuple
$i \mapsto v_i + h_i v_n$ is unimodular. -/
def IsReducibleTuple {n : ℕ} (v : Fin (n + 1) → A) : Prop :=
  ∃ h : Fin n → A, IsUnimodularTuple (fun i : Fin n ↦ v i.castSucc + h i * v (Fin.last n))

/-- Definitional unfolding of `IsReducibleTuple`. -/
theorem isReducibleTuple_def {n : ℕ} (v : Fin (n + 1) → A) :
    IsReducibleTuple v =
      (∃ h : Fin n → A,
        IsUnimodularTuple (fun i : Fin n ↦ v i.castSucc + h i * v (Fin.last n))) := rfl

/-- Characterization of `IsReducibleTuple`. -/
@[simp, grind =]
theorem isReducibleTuple_iff {n : ℕ} {v : Fin (n + 1) → A} :
    IsReducibleTuple v ↔
      ∃ h : Fin n → A,
        IsUnimodularTuple (fun i : Fin n ↦ v i.castSucc + h i * v (Fin.last n)) := Iff.rfl

/-- Every reducible $(n+1)$-tuple in a commutative ring $A$ is unimodular. -/
theorem IsReducibleTuple.isUnimodularTuple {n : ℕ} {v : Fin (n + 1) → A}
    (hred : IsReducibleTuple v) : IsUnimodularTuple v := by
  obtain ⟨h, u, hu⟩ := hred
  refine ⟨Fin.snoc u (∑ i : Fin n, u i * h i), ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  calc
    (∑ i : Fin n, u i * v i.castSucc) + (∑ i : Fin n, u i * h i) * v (Fin.last n)
        = ∑ i : Fin n, u i * (v i.castSucc + h i * v (Fin.last n)) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 1 := hu

/-- A $2$-tuple $![f_1, f_2]$ is reducible iff `(f₁, f₂)` is a reducible pair. -/
theorem isReducibleTuple_two_iff_isReduciblePair {f₁ f₂ : A} :
    IsReducibleTuple ![f₁, f₂] ↔ IsReduciblePair f₁ f₂ := by
  rw [isReducibleTuple_iff, isReduciblePair_iff]
  refine ⟨fun ⟨h, u, hu⟩ ↦ ⟨h 0, isUnit_iff_exists_inv'.mpr ⟨u 0, ?_⟩⟩,
    fun ⟨h, u, hu⟩ ↦ ⟨fun _ ↦ h, fun _ ↦ ↑u⁻¹, ?_⟩⟩
  · simpa [Fin.sum_univ_one] using hu
  · simp [← hu]

/-- A $3$-tuple $![f_1, f_2, f_3]$ is reducible iff `(f₁, f₂, f₃)` is a reducible triple. -/
theorem isReducibleTuple_three_iff_isReducibleTriple {f₁ f₂ f₃ : A} :
    IsReducibleTuple ![f₁, f₂, f₃] ↔ IsReducibleTriple f₁ f₂ f₃ := by
  simp only [isReducibleTuple_iff, isReducibleTriple_iff, isInvertiblePair_iff]
  refine ⟨fun ⟨h, u, hu⟩ ↦ ⟨h 0, h 1, u 0, u 1, ?_⟩,
    fun ⟨h₁, h₂, g₁, g₂, hg⟩ ↦ ⟨![h₁, h₂], ![g₁, g₂], ?_⟩⟩
  · rw [Fin.sum_univ_two] at hu
    simpa [mul_comm] using hu
  · rw [Fin.sum_univ_two]
    simpa [mul_comm] using hg

/-- Over a commutative ring $A$, `Ring.HasStableRange n A` holds if and only if every unimodular
$(n+1)$-tuple is reducible. -/
theorem hasStableRange_iff_forall_isReducibleTuple {n : ℕ} :
    HasStableRange n A ↔ ∀ v : Fin (n + 1) → A, IsUnimodularTuple v → IsReducibleTuple v := by
  rw [hasStableRange_iff]
  constructor
  · intro h v hv
    obtain ⟨g, hg⟩ := isUnimodularTuple_iff.mp hv
    rw [Fin.sum_univ_castSucc] at hg
    obtain ⟨y, u, hu⟩ := h (fun i ↦ v i.castSucc) (fun i ↦ g i.castSucc) (v (Fin.last n))
      (g (Fin.last n)) (by simpa [dotProduct] using hg)
    exact ⟨y, u, by simpa [dotProduct] using hu⟩
  · intro h a x b z hab
    let v : Fin (n + 1) → A := Fin.snoc a b
    have hv : IsUnimodularTuple v := by
      refine ⟨Fin.snoc x z, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simpa [v, dotProduct] using hab
    obtain ⟨y, u, hu⟩ := h v hv
    exact ⟨y, u, by simpa [v, dotProduct] using hu⟩

/-- Expanded $(n+1)$-tuple characterization of `Ring.HasStableRange n A` without auxiliary
predicates. -/
theorem hasStableRange_iff_forall_isUnimodularTuple {n : ℕ} :
    HasStableRange n A ↔
      ∀ v : Fin (n + 1) → A, IsUnimodularTuple v →
        ∃ h : Fin n → A, IsUnimodularTuple (fun i : Fin n ↦ v i.castSucc + h i * v (Fin.last n)) :=
  hasStableRange_iff_forall_isReducibleTuple

/-- Over a nontrivial commutative ring $A$, `Ring.bassStableRank A` equals the infimum of all
positive $n$ for which every unimodular $(n+1)$-tuple is reducible. -/
theorem bassStableRank_eq_sInf_pos [Nontrivial A] :
    bassStableRank A =
      sInf {d : ℕ∞ | ∃ n : ℕ, 0 < n ∧ d = n ∧
        ∀ v : Fin (n + 1) → A, IsUnimodularTuple v → IsReducibleTuple v} := by
  rw [bassStableRank_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, hasStableRange_iff_forall_isReducibleTuple]
  refine ⟨fun ⟨n, hd_eq, hn⟩ ↦ ?_, fun ⟨n, _, hd_eq, hn⟩ ↦ ⟨n, hd_eq, hn⟩⟩
  refine ⟨n, Nat.pos_of_ne_zero fun h0 ↦ ?_, hd_eq, hn⟩
  subst h0
  have hsr0 : HasStableRange 0 A := hasStableRange_iff_forall_isReducibleTuple.mpr hn
  exact not_subsingleton A (hasStableRange_zero_iff.mp hsr0)

end ReducibleTuple

/-! ### Tall-matrix completion characterization of Hermite rings -/

section MatrixCompletion

private def splitLeftInverseEquiv {R : Type*} [CommRing R] {k K : ℕ}
    (f : Matrix (Fin K) (Fin k) R) (g : Matrix (Fin k) (Fin K) R) (hgf : g * f = 1) :
    (LinearMap.ker (Matrix.mulVecLin g) × (Fin k → R)) ≃ₗ[R] (Fin K → R) :=
  let φ : (Fin K → R) →ₗ[R] (Fin k → R) := Matrix.mulVecLin g
  let ψ : (Fin k → R) →ₗ[R] (Fin K → R) := Matrix.mulVecLin f
  have hφψ : ∀ u : Fin k → R, φ (ψ u) = u := fun u ↦ by
    change g *ᵥ (f *ᵥ u) = u
    rw [Matrix.mulVec_mulVec, hgf, Matrix.one_mulVec]
  { toFun := fun p ↦ p.1.1 + ψ p.2
    map_add' := fun p q ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
    map_smul' := fun r p ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul,
        RingHom.id_apply, smul_add]
    invFun := fun v ↦
      (⟨v - ψ (φ v), by rw [LinearMap.mem_ker, map_sub, hφψ (φ v), sub_self]⟩, φ v)
    left_inv := fun ⟨⟨x, hx⟩, u⟩ ↦ by
      have hxu : φ (x + ψ u) = u := by
        rw [map_add, LinearMap.mem_ker.mp hx, zero_add, hφψ u]
      ext i <;> simp [hxu]
    right_inv := fun v ↦ sub_add_cancel v (ψ (φ v)) }

private theorem mulVec_eq_linearMap {R : Type*} [CommRing R] {m : ℕ}
    (Φ : (Fin m → R) →ₗ[R] (Fin m → R)) (x : Fin m → R) :
    (Matrix.of fun i j ↦ Φ (Pi.single j 1) i) *ᵥ x = Φ x := by
  have hx : x = ∑ j : Fin m, x j • Pi.single j (1 : R) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, Matrix.mulVec_sum]
  conv_rhs => rw [hx, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_smul, map_smul]
  congr 1; ext i; rw [Matrix.mulVec_single_one, Matrix.col_apply]; rfl

private theorem matrixCompletion_of_isHermiteRing {R : Type u} [CommRing R] [IsHermiteRing R]
    {k K : ℕ} (hkK : k < K) (f : Matrix (Fin K) (Fin k) R) (g : Matrix (Fin k) (Fin K) R)
    (hgf : g * f = 1) :
    ∃ (fc : Matrix (Fin K) (Fin (K - k)) R) (G : Matrix (Fin K) (Fin K) R),
      G * (Matrix.fromCols f fc).submatrix id
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkK.le))).symm = 1 := by
  rcases subsingleton_or_nontrivial R with hsub | hnon
  · exact ⟨0, 1, Subsingleton.elim _ _⟩
  · let φ : (Fin K → R) →ₗ[R] (Fin k → R) := Matrix.mulVecLin g
    let ψ : (Fin k → R) →ₗ[R] (Fin K → R) := Matrix.mulVecLin f
    let eSplit := splitLeftInverseEquiv f g hgf
    have hfinProd : Module.Finite R (LinearMap.ker φ × (Fin k → R)) :=
      Module.Finite.equiv eSplit.symm
    have hfinKer : Module.Finite R (LinearMap.ker φ) :=
      Module.Finite.of_surjective (LinearMap.fst R (LinearMap.ker φ) (Fin k → R))
        LinearMap.fst_surjective
    have hfreeProd : Module.Free R (LinearMap.ker φ × (Fin k → R)) :=
      Module.Free.of_equiv eSplit.symm
    have hsfKer : Module.IsStablyFree R (LinearMap.ker φ) :=
      Module.IsStablyFree.of_free_prod R (LinearMap.ker φ) (Fin k → R)
    have hfreeKer : Module.Free R (LinearMap.ker φ) :=
      IsHermiteRing.free_of_isStablyFree (LinearMap.ker φ)
    let b := Module.Free.chooseBasis R (LinearMap.ker φ)
    let _ : Fintype (Module.Free.ChooseBasisIndex R (LinearMap.ker φ)) := Fintype.ofFinite _
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex R (LinearMap.ker φ)) + k = K := by
      have hfr := eSplit.finrank_eq
      rwa [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
        Module.finrank_eq_card_chooseBasisIndex (R := R)] at hfr
    let σKer : Module.Free.ChooseBasisIndex R (LinearMap.ker φ) ≃ Fin (K - k) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
    let eKer : (Fin (K - k) → R) ≃ₗ[R] LinearMap.ker φ :=
      (LinearEquiv.funCongrLeft R R σKer).trans b.equivFun.symm
    let σK : Fin k ⊕ Fin (K - k) ≃ Fin K :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkK.le))
    let Esum : (Fin k ⊕ Fin (K - k) → R) ≃ₗ[R] (LinearMap.ker φ × (Fin k → R)) :=
      { toFun := fun v ↦ (eKer (fun l ↦ v (Sum.inr l)), fun j ↦ v (Sum.inl j))
        map_add' := fun _ _ ↦ Prod.ext (map_add eKer _ _) rfl
        map_smul' := fun r _ ↦ Prod.ext (map_smul eKer r _) rfl
        invFun := fun p a ↦ Sum.elim p.2 (eKer.symm p.1) a
        left_inv := fun v ↦ by
          ext a; cases a with
          | inl j => rfl
          | inr l => exact congrFun (eKer.symm_apply_apply (fun t ↦ v (Sum.inr t))) l
        right_inv := fun ⟨x, u⟩ ↦ Prod.ext (eKer.apply_symm_apply x) rfl }
    let E : (Fin k ⊕ Fin (K - k) → R) ≃ₗ[R] (Fin K → R) := Esum.trans eSplit
    let fc : Matrix (Fin K) (Fin (K - k)) R :=
      Matrix.of fun i l ↦ E (Pi.single (Sum.inr l) 1) i
    let E' : (Fin K → R) ≃ₗ[R] (Fin K → R) := (LinearEquiv.funCongrLeft R R σK).trans E
    let M : Matrix (Fin K) (Fin K) R := (Matrix.fromCols f fc).submatrix id σK.symm
    have hMeq : M = Matrix.of fun i j ↦ E' (Pi.single j 1) i := by
      ext i j
      have hsing : LinearEquiv.funCongrLeft R R σK (Pi.single j (1 : R)) =
          Pi.single (σK.symm j) (1 : R) := by
        ext a
        simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
          Pi.single_apply, ← Equiv.eq_symm_apply σK]
      change (Matrix.fromCols f fc) i (σK.symm j) =
        E (LinearEquiv.funCongrLeft R R σK (Pi.single j 1)) i
      rw [hsing]
      cases ha : σK.symm j with
      | inl j₀ =>
        simp only [Matrix.fromCols_apply_inl]
        have hE : E (Pi.single (Sum.inl j₀) (1 : R)) = ψ (Pi.single j₀ 1) := by
          have hz : (fun l : Fin (K - k) ↦
              (Pi.single (Sum.inl j₀) (1 : R) : Fin k ⊕ Fin (K - k) → R) (Sum.inr l)) = 0 := by
            ext l; simp
          have hj : (fun a : Fin k ↦
              (Pi.single (Sum.inl j₀) (1 : R) : Fin k ⊕ Fin (K - k) → R) (Sum.inl a)) =
              Pi.single j₀ 1 := by ext a; simp [Pi.single_apply]
          have hEsum : Esum (Pi.single (Sum.inl j₀) (1 : R)) = (0, Pi.single j₀ 1) := by
            refine Prod.ext (Subtype.ext ?_) hj
            change (eKer _).1 = ((0 : LinearMap.ker φ) : Fin K → R)
            rw [hz, map_zero]
          dsimp only [E]
          rw [LinearEquiv.trans_apply, hEsum]
          change (0 : LinearMap.ker φ).1 + ψ (Pi.single j₀ 1) = ψ (Pi.single j₀ 1)
          rw [ZeroMemClass.coe_zero, zero_add]
        rw [hE]
        change f i j₀ = (f *ᵥ Pi.single j₀ 1) i
        rw [Matrix.mulVec_single_one, Matrix.col_apply]
      | inr l₀ => simp [fc]
    have hMmul : ∀ x : Fin K → R, M *ᵥ x = E' x := by
      rw [hMeq]; exact mulVec_eq_linearMap E'.toLinearMap
    let G : Matrix (Fin K) (Fin K) R := Matrix.of fun i j ↦ E'.symm (Pi.single j (1 : R)) i
    have hGmul : ∀ y : Fin K → R, G *ᵥ y = E'.symm y := mulVec_eq_linearMap E'.symm.toLinearMap
    refine ⟨fc, G, ?_⟩
    ext i j
    have hvec : (G * M) *ᵥ Pi.single j (1 : R) = Pi.single j (1 : R) := by
      rw [← Matrix.mulVec_mulVec, hMmul, hGmul, E'.symm_apply_apply]
    have hrow := congrFun hvec i
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hrow
    change (G * M) i j = (1 : Matrix (Fin K) (Fin K) R) i j
    rw [hrow, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- **Matrix completion characterization of commutative Hermite rings**: a commutative ring $R$
is an Hermite ring if and only if for all $0 < k < K$, every left-invertible matrix
$f \in R^{K \times k}$ ($g f = I_k$) extends to a left-invertible square matrix
$[f \;\; f_c] \in R^{K \times K}$. -/
theorem isHermiteRing_iff_forall_matrix_completion {R : Type u} [CommRing R] :
    IsHermiteRing R ↔
      ∀ (k K : ℕ), 0 < k → ∀ (hkK : k < K)
        (f : Matrix (Fin K) (Fin k) R) (g : Matrix (Fin k) (Fin K) R),
        g * f = 1 →
        ∃ (fc : Matrix (Fin K) (Fin (K - k)) R) (G : Matrix (Fin K) (Fin K) R),
          G * (Matrix.fromCols f fc).submatrix id
            (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkK.le))).symm = 1 := by
  refine ⟨fun _ k K _ hkK f g hgf ↦ matrixCompletion_of_isHermiteRing hkK f g hgf, fun hcomp ↦ ?_⟩
  rw [isHermiteRing_iff_forall_isCompletableRow]
  intro n hn v hv
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rcases Nat.eq_or_lt_of_le hnpos with rfl | hn1
  · exact Matrix.isCompletableRow_fin_one_of_isUnimodular hv
  · obtain ⟨w, hw⟩ := Matrix.isUnimodular_iff_exists_dotProduct_eq_one.mp hv
    let f : Matrix (Fin n) (Fin 1) R := Matrix.of fun i _ ↦ v i
    let g : Matrix (Fin 1) (Fin n) R := Matrix.of fun _ j ↦ w j
    have hgf : g * f = 1 := by
      ext i j
      fin_cases i; fin_cases j
      change ∑ t : Fin n, w t * v t = 1
      simpa [dotProduct, mul_comm] using hw
    obtain ⟨fc, G, hGM⟩ := hcomp 1 n zero_lt_one hn1 f g hgf
    let σK : Fin 1 ⊕ Fin (n - 1) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn1.le))
    let M : Matrix (Fin n) (Fin n) R := (Matrix.fromCols f fc).submatrix id σK.symm
    have hMG : M * G = 1 := mul_eq_one_comm.mp hGM
    have hMtGt : Mᵀ * Gᵀ = 1 := by rw [← Matrix.transpose_mul, hGM, Matrix.transpose_one]
    have hGtMt : Gᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hMG, Matrix.transpose_one]
    refine Matrix.isCompletableRow_iff.mpr ⟨⟨Mᵀ, Gᵀ, hMtGt, hGtMt⟩, ?_⟩
    ext j
    change M j 0 = v j
    have hσ0 : σK (Sum.inl 0) = 0 := by ext; simp [σK]
    have hsymm0 : σK.symm 0 = Sum.inl 0 := σK.symm_apply_eq.mpr hσ0.symm
    simp [M, Matrix.submatrix_apply, hsymm0, f]

end MatrixCompletion

/-! ### Projective-free rings and Cohn's idempotent-matrix criterion -/

section ProjectiveFreeRing

/-- A ring $R$ is **projective-free** if every finitely generated projective left $R$-module is
free. -/
def IsProjectiveFreeRing (R : Type u) [Ring R] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M],
    Module.Free R M

/-- Definitional unfolding of `IsProjectiveFreeRing`. -/
theorem isProjectiveFreeRing_def (R : Type u) [Ring R] :
    IsProjectiveFreeRing R =
      (∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M],
        Module.Free R M) := rfl

/-- Characterization of `IsProjectiveFreeRing`. -/
@[simp, grind =]
theorem isProjectiveFreeRing_iff {R : Type u} [Ring R] :
    IsProjectiveFreeRing R ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M],
        Module.Free R M := Iff.rfl

/-- Universe-polymorphic elimination principle for `IsProjectiveFreeRing`: over a
projective-free ring $R$, every finitely generated projective left $R$-module in any universe is
free. -/
theorem IsProjectiveFreeRing.free_of_projective {R : Type u} [Ring R]
    (h : IsProjectiveFreeRing R) (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] : Module.Free R M := by
  have : Small.{u} M := Module.Finite.small.{u} R M
  let e : Shrink.{u} M ≃ₗ[R] M := Shrink.linearEquiv R M
  have : Module.Finite R (Shrink.{u} M) := Module.Finite.equiv e.symm
  have : Module.Projective R (Shrink.{u} M) := Module.Projective.of_equiv e.symm
  have : Module.Free R (Shrink.{u} M) := h (Shrink.{u} M)
  exact Module.Free.of_equiv e

/-- Every projective-free ring is an Hermite ring. -/
theorem IsProjectiveFreeRing.isHermiteRing {R : Type u} [Ring R] (h : IsProjectiveFreeRing R) :
    IsHermiteRing R :=
  ⟨fun M _ _ _ _ ↦ h M⟩

private theorem vecMul_eq_linearMap {R : Type*} [CommRing R] {m : ℕ}
    (Φ : (Fin m → R) →ₗ[R] (Fin m → R)) (x : Fin m → R) :
    x ᵥ* (Matrix.of fun i j ↦ Φ (Pi.single i 1) j) = Φ x := by
  have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : R) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, Matrix.sum_vecMul]
  conv_rhs => rw [hx, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_vecMul, map_smul]
  congr 1
  ext j
  simp [Matrix.single_vecMul, Matrix.row_def]

private def idempotentRangeProdEquiv {R : Type*} [CommRing R] {m : ℕ}
    (P : Matrix (Fin m) (Fin m) R) (hP : IsIdempotentElem P) :
    (LinearMap.range P.vecMulLinear × LinearMap.range (1 - P).vecMulLinear) ≃ₗ[R]
      (Fin m → R) :=
  let hQ : IsIdempotentElem (1 - P) := hP.one_sub
  { toFun := fun p ↦ p.1.1 + p.2.1
    map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
    map_smul' := fun c p ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add]
    invFun := fun v ↦ (⟨v ᵥ* P, v, rfl⟩, ⟨v ᵥ* (1 - P), v, rfl⟩)
    left_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ by
      have hxP : x ᵥ* P = x := hP.mem_range_vecMulLinear_iff.mp hx
      have hyQ : y ᵥ* (1 - P) = y := hQ.mem_range_vecMulLinear_iff.mp hy
      have hxQ : x ᵥ* (1 - P) = 0 := by
        rw [← hxP, Matrix.vecMul_vecMul, mul_sub, mul_one, hP.eq, sub_self, Matrix.vecMul_zero]
      have hyP : y ᵥ* P = 0 := by
        rw [← hyQ, Matrix.vecMul_vecMul, sub_mul, one_mul, hP.eq, sub_self, Matrix.vecMul_zero]
      ext i
      · simp [Matrix.add_vecMul, hxP, hyP]
      · simp [Matrix.add_vecMul, hxQ, hyQ]
    right_inv := fun v ↦ by
      dsimp only
      rw [← Matrix.vecMul_add, add_sub_cancel, Matrix.vecMul_one] }

private def diagIdempotentRangeEquiv {R : Type*} [CommRing R] {m r : ℕ} (hr : r ≤ m) :
    LinearMap.range
      (Matrix.diagonal (fun i : Fin m ↦ if (i : ℕ) < r then (1 : R) else 0)).vecMulLinear ≃ₗ[R]
        (Fin r → R) :=
  let D : Matrix (Fin m) (Fin m) R :=
    Matrix.diagonal (fun i : Fin m ↦ if (i : ℕ) < r then (1 : R) else 0)
  have hD : IsIdempotentElem D := by
    rw [IsIdempotentElem]; dsimp only [D]; rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; split_ifs <;> simp
  { toFun := fun w i ↦ w.1 (Fin.castLE hr i)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun u ↦ ⟨fun j ↦ if hj : (j : ℕ) < r then u ⟨j, hj⟩ else 0, by
      rw [hD.mem_range_vecMulLinear_iff]
      ext j
      simp only [D, Matrix.vecMul_diagonal]
      split_ifs with hj <;> simp⟩
    left_inv := fun w ↦ by
      have hw : w.1 ᵥ* D = w.1 := hD.mem_range_vecMulLinear_iff.mp w.2
      ext j
      have hwj := congrFun hw j
      simp only [D, Matrix.vecMul_diagonal] at hwj
      dsimp only
      split_ifs with hj
      · rfl
      · simpa [hj] using hwj
    right_inv := fun u ↦ by ext i; simp [Fin.is_lt] }

private theorem exists_diag_conj_of_idempotent {R : Type u} [CommRing R]
    (hpf : IsProjectiveFreeRing R) (m : ℕ) (P : Matrix (Fin m) (Fin m) R) (hPP : P * P = P) :
    ∃ (S : Matrix.GeneralLinearGroup (Fin m) R) (r : ℕ), r ≤ m ∧
      (↑S⁻¹ : Matrix (Fin m) (Fin m) R) * P * (S : Matrix (Fin m) (Fin m) R) =
        Matrix.diagonal (fun i : Fin m ↦ if (i : ℕ) < r then (1 : R) else 0) := by
  rcases subsingleton_or_nontrivial R with hsub | hnon
  · exact ⟨1, 0, Nat.zero_le m, Subsingleton.elim _ _⟩
  · have hP : IsIdempotentElem P := hPP
    have hQ : IsIdempotentElem (1 - P) := hP.one_sub
    let M₁ := LinearMap.range P.vecMulLinear
    let M₂ := LinearMap.range (1 - P).vecMulLinear
    have hfin₁ : Module.Finite R M₁ := hP.finite_range_vecMulLinear
    have hproj₁ : Module.Projective R M₁ := hP.projective_range_vecMulLinear
    have hfree₁ : Module.Free R M₁ := hpf M₁
    have hfin₂ : Module.Finite R M₂ := hQ.finite_range_vecMulLinear
    have hproj₂ : Module.Projective R M₂ := hQ.projective_range_vecMulLinear
    have hfree₂ : Module.Free R M₂ := hpf M₂
    let b₁ := Module.Free.chooseBasis R M₁
    let b₂ := Module.Free.chooseBasis R M₂
    let _ : Fintype (Module.Free.ChooseBasisIndex R M₁) := Fintype.ofFinite _
    let _ : Fintype (Module.Free.ChooseBasisIndex R M₂) := Fintype.ofFinite _
    let r : ℕ := Fintype.card (Module.Free.ChooseBasisIndex R M₁)
    let E₁₂ := idempotentRangeProdEquiv P hP
    have hcard : r + Fintype.card (Module.Free.ChooseBasisIndex R M₂) = m := by
      have hfr := E₁₂.finrank_eq
      rwa [Module.finrank_prod, Module.finrank_fin_fun,
        Module.finrank_eq_card_chooseBasisIndex (R := R),
        Module.finrank_eq_card_chooseBasisIndex (R := R)] at hfr
    have hr : r ≤ m := by omega
    let σ₁ : Module.Free.ChooseBasisIndex R M₁ ≃ Fin r := Fintype.equivFin _
    let σ₂ : Module.Free.ChooseBasisIndex R M₂ ≃ Fin (m - r) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
    let e₁ : (Fin r → R) ≃ₗ[R] M₁ := (LinearEquiv.funCongrLeft R R σ₁).trans b₁.equivFun.symm
    let e₂ : (Fin (m - r) → R) ≃ₗ[R] M₂ :=
      (LinearEquiv.funCongrLeft R R σ₂).trans b₂.equivFun.symm
    let σ : Fin r ⊕ Fin (m - r) ≃ Fin m :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hr))
    let Φ : (Fin m → R) ≃ₗ[R] (Fin m → R) :=
      { toFun := fun x ↦
          (e₁ (fun i ↦ x (σ (Sum.inl i)))).1 + (e₂ (fun j ↦ x (σ (Sum.inr j)))).1
        map_add' := fun x y ↦ by
          change (e₁ ((fun i ↦ x (σ (Sum.inl i))) + (fun i ↦ y (σ (Sum.inl i))))).1 +
              (e₂ ((fun j ↦ x (σ (Sum.inr j))) + (fun j ↦ y (σ (Sum.inr j))))).1 = _
          rw [map_add, map_add, Submodule.coe_add, Submodule.coe_add]; abel
        map_smul' := fun c x ↦ by
          change (e₁ (c • fun i ↦ x (σ (Sum.inl i)))).1 +
              (e₂ (c • fun j ↦ x (σ (Sum.inr j)))).1 = _
          rw [map_smul, map_smul, SetLike.val_smul, SetLike.val_smul, RingHom.id_apply, smul_add]
        invFun := fun v t ↦
          Sum.elim (e₁.symm (E₁₂.symm v).1) (e₂.symm (E₁₂.symm v).2) (σ.symm t)
        left_inv := fun x ↦ by
          have hE : E₁₂.symm
              ((e₁ (fun i ↦ x (σ (Sum.inl i)))).1 + (e₂ (fun j ↦ x (σ (Sum.inr j)))).1) =
              (e₁ (fun i ↦ x (σ (Sum.inl i))), e₂ (fun j ↦ x (σ (Sum.inr j)))) :=
            E₁₂.injective (E₁₂.apply_symm_apply _)
          ext t; simp only [hE, e₁.symm_apply_apply, e₂.symm_apply_apply]
          cases ht : σ.symm t with
          | inl i => simp [σ.symm_apply_eq.mp ht]
          | inr j => simp [σ.symm_apply_eq.mp ht]
        right_inv := fun v ↦ by
          dsimp only
          have hσl : (fun i ↦ Sum.elim (e₁.symm (E₁₂.symm v).1) (e₂.symm (E₁₂.symm v).2)
              (σ.symm (σ (Sum.inl i)))) = e₁.symm (E₁₂.symm v).1 := by ext i; simp
          have hσr : (fun j ↦ Sum.elim (e₁.symm (E₁₂.symm v).1) (e₂.symm (E₁₂.symm v).2)
              (σ.symm (σ (Sum.inr j)))) = e₂.symm (E₁₂.symm v).2 := by ext j; simp
          rw [hσl, hσr, e₁.apply_symm_apply, e₂.apply_symm_apply]
          exact E₁₂.apply_symm_apply v }
    let D : Matrix (Fin m) (Fin m) R :=
      Matrix.diagonal (fun i : Fin m ↦ if (i : ℕ) < r then (1 : R) else 0)
    have hcomm : ∀ x : Fin m → R, (Φ x) ᵥ* P = Φ (x ᵥ* D) := by
      intro x
      have h1 : (e₁ (fun i ↦ x (σ (Sum.inl i)))).1 ᵥ* P =
          (e₁ (fun i ↦ x (σ (Sum.inl i)))).1 :=
        hP.mem_range_vecMulLinear_iff.mp (e₁ (fun i ↦ x (σ (Sum.inl i)))).2
      have h2Q : (e₂ (fun j ↦ x (σ (Sum.inr j)))).1 ᵥ* (1 - P) =
          (e₂ (fun j ↦ x (σ (Sum.inr j)))).1 :=
        hQ.mem_range_vecMulLinear_iff.mp (e₂ (fun j ↦ x (σ (Sum.inr j)))).2
      have h2 : (e₂ (fun j ↦ x (σ (Sum.inr j)))).1 ᵥ* P = 0 := by
        rw [← h2Q, Matrix.vecMul_vecMul, sub_mul, one_mul, hP.eq, sub_self, Matrix.vecMul_zero]
      have hDl : (fun i : Fin r ↦ (x ᵥ* D) (σ (Sum.inl i))) =
          fun i : Fin r ↦ x (σ (Sum.inl i)) := by
        ext i; have hilt : ((σ (Sum.inl i) : Fin m) : ℕ) < r := by simp [σ]
        simp [D, Matrix.vecMul_diagonal, hilt]
      have hDr : (fun j : Fin (m - r) ↦ (x ᵥ* D) (σ (Sum.inr j))) = 0 := by
        ext j; have hjge : ¬ ((σ (Sum.inr j) : Fin m) : ℕ) < r := by simp [σ]
        simp [D, Matrix.vecMul_diagonal, hjge]
      calc
        (Φ x) ᵥ* P
            = (e₁ (fun i ↦ x (σ (Sum.inl i)))).1 ᵥ* P +
                (e₂ (fun j ↦ x (σ (Sum.inr j)))).1 ᵥ* P := Matrix.add_vecMul _ _ _
        _ = (e₁ (fun i ↦ x (σ (Sum.inl i)))).1 := by rw [h1, h2, add_zero]
        _ = Φ (x ᵥ* D) := by
            change _ = (e₁ (fun i ↦ (x ᵥ* D) (σ (Sum.inl i)))).1 +
              (e₂ (fun j ↦ (x ᵥ* D) (σ (Sum.inr j)))).1
            rw [hDl, hDr, map_zero, ZeroMemClass.coe_zero, add_zero]
    let SinvMat : Matrix (Fin m) (Fin m) R := Matrix.of fun i j ↦ Φ (Pi.single i 1) j
    let Smat : Matrix (Fin m) (Fin m) R := Matrix.of fun i j ↦ Φ.symm (Pi.single i 1) j
    have hSinv_vec : ∀ x : Fin m → R, x ᵥ* SinvMat = Φ x := vecMul_eq_linearMap Φ.toLinearMap
    have hS_vec : ∀ x : Fin m → R, x ᵥ* Smat = Φ.symm x := vecMul_eq_linearMap Φ.symm.toLinearMap
    have hSSinv : Smat * SinvMat = 1 := by
      ext i j
      have hvec := congrArg (fun v ↦ v ᵥ* SinvMat) (hS_vec (Pi.single i (1 : R)))
      rw [Matrix.vecMul_vecMul, hSinv_vec, Φ.apply_symm_apply] at hvec
      simpa [Matrix.single_vecMul, Matrix.row_def, Matrix.one_apply, Pi.single_apply,
        eq_comm] using congrFun hvec j
    have hSinvS : SinvMat * Smat = 1 := by
      ext i j
      have hvec := congrArg (fun v ↦ v ᵥ* Smat) (hSinv_vec (Pi.single i (1 : R)))
      rw [Matrix.vecMul_vecMul, hS_vec, Φ.symm_apply_apply] at hvec
      simpa [Matrix.single_vecMul, Matrix.row_def, Matrix.one_apply, Pi.single_apply,
        eq_comm] using congrFun hvec j
    let S : Matrix.GeneralLinearGroup (Fin m) R := ⟨Smat, SinvMat, hSSinv, hSinvS⟩
    refine ⟨S, r, hr, ?_⟩
    ext i j
    have hrow : (Pi.single i (1 : R)) ᵥ* ((↑S⁻¹ : Matrix (Fin m) (Fin m) R) * P *
        (S : Matrix (Fin m) (Fin m) R)) = (Pi.single i (1 : R)) ᵥ* D := by
      rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
      change ((Pi.single i (1 : R) ᵥ* SinvMat) ᵥ* P) ᵥ* Smat = (Pi.single i (1 : R)) ᵥ* D
      rw [hSinv_vec, hcomm, hS_vec, Φ.symm_apply_apply]
    simpa [Matrix.single_vecMul, Matrix.row_def] using congrFun hrow j

/-- **Cohn's idempotent-matrix characterization of projective-free rings**: a commutative ring $R$
is projective-free if and only if every idempotent square matrix $P \in R^{m \times m}$ ($P^2 = P$)
is conjugate in $\mathrm{GL}_m(R)$ to a diagonal matrix $\mathrm{diag}(1, \dots, 1, 0, \dots, 0)$
with $r \le m$ ones. -/
theorem isProjectiveFreeRing_iff_forall_idempotent_matrix_conj {R : Type u} [CommRing R] :
    IsProjectiveFreeRing R ↔
      ∀ (m : ℕ) (P : Matrix (Fin m) (Fin m) R), P * P = P →
        ∃ (S : Matrix.GeneralLinearGroup (Fin m) R) (r : ℕ), r ≤ m ∧
          (↑S⁻¹ : Matrix (Fin m) (Fin m) R) * P * (S : Matrix (Fin m) (Fin m) R) =
            Matrix.diagonal (fun i : Fin m ↦ if (i : ℕ) < r then (1 : R) else 0) := by
  refine ⟨fun hpf m P hPP ↦ exists_diag_conj_of_idempotent hpf m P hPP, fun hconj M _ _ _ _ ↦ ?_⟩
  obtain ⟨m, P, hP, ⟨eM⟩⟩ := Module.Finite.exists_linearEquiv_range_vecMulLinear R M
  obtain ⟨S, r, hr, hdiag⟩ := hconj m P hP.eq
  let D : Matrix (Fin m) (Fin m) R :=
    Matrix.diagonal (fun i : Fin m ↦ if (i : ℕ) < r then (1 : R) else 0)
  have hD : IsIdempotentElem D := by
    rw [IsIdempotentElem]; dsimp only [D]; rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; split_ifs <;> simp
  have hPS : P * (S : Matrix (Fin m) (Fin m) R) = (S : Matrix (Fin m) (Fin m) R) * D := by
    dsimp only [D]
    rw [← hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, S.mul_inv, Matrix.one_mul]
  have hSinvP : (↑S⁻¹ : Matrix (Fin m) (Fin m) R) * P =
      D * (↑S⁻¹ : Matrix (Fin m) (Fin m) R) := by
    dsimp only [D]
    rw [← hdiag, Matrix.mul_assoc, S.mul_inv, Matrix.mul_one]
  let ePD : LinearMap.range P.vecMulLinear ≃ₗ[R] LinearMap.range D.vecMulLinear :=
    { toFun := fun v ↦ ⟨v.1 ᵥ* (S : Matrix (Fin m) (Fin m) R), by
        rw [hD.mem_range_vecMulLinear_iff, Matrix.vecMul_vecMul, ← hPS, ← Matrix.vecMul_vecMul,
          hP.mem_range_vecMulLinear_iff.mp v.2]⟩
      map_add' := fun v w ↦ Subtype.ext (Matrix.add_vecMul _ v.1 w.1)
      map_smul' := fun c v ↦ Subtype.ext (Matrix.smul_vecMul c v.1 _)
      invFun := fun w ↦ ⟨w.1 ᵥ* (↑S⁻¹ : Matrix (Fin m) (Fin m) R), by
        rw [hP.mem_range_vecMulLinear_iff, Matrix.vecMul_vecMul, hSinvP,
          ← Matrix.vecMul_vecMul, hD.mem_range_vecMulLinear_iff.mp w.2]⟩
      left_inv := fun v ↦ Subtype.ext (by
        dsimp only; rw [Matrix.vecMul_vecMul, S.mul_inv, Matrix.vecMul_one])
      right_inv := fun w ↦ Subtype.ext (by
        dsimp only; rw [Matrix.vecMul_vecMul, S.inv_mul, Matrix.vecMul_one]) }
  exact Module.Free.of_equiv ((eM.trans ePD).trans (diagIdempotentRangeEquiv hr)).symm

end ProjectiveFreeRing

end RingStableRankAndProjectiveFree

namespace EntireHadamardAlgebra

/-! ### Section 2: Topological stable rank of $\mathcal{A}(\mathbf{p})$ is $1$ -/

section TopologicalStableRank

/-- The group of units of $\mathcal{A}(\mathbf{p})$ is norm-dense in $\mathcal{A}(\mathbf{p})$. -/
theorem hasTopStableRankOne (p : EntireWeight) : Ring.HasTopStableRankOne (𝒜 p) := by
  rw [Ring.hasTopStableRankOne_iff, Metric.dense_iff]
  intro f ε hε
  set δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  let a : ℕ → ℂ := fun n ↦
    if δ < p.weight n * ‖f.coeff n‖ then f.coeff n else ((δ / p.weight n : ℝ) : ℂ)
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ p.weight n * ‖a n‖) := by
    refine ⟨max ‖f‖ δ, fun _ ⟨n, hn⟩ ↦ ?_⟩
    rw [← hn]
    dsimp only [a]
    split_ifs with hgt
    · exact (weight_mul_norm_coeff_le_norm f n).trans (le_max_left _ _)
    · have hpos : 0 < p.weight n := p.pos n
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hδ.le hpos.le),
        mul_div_cancel₀ _ hpos.ne']
      exact le_max_right _ _
  let g : 𝒜 p := ofSeq a hbdd
  refine ⟨g, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hnorm_le : ‖g - f‖ ≤ 2 * δ := by
      refine (norm_le_iff (by positivity)).mpr fun n ↦ ?_
      rw [coeff_sub]
      dsimp only [g]
      rw [coeff_ofSeq]
      dsimp only [a]
      split_ifs with hgt
      · simp only [sub_self, norm_zero, mul_zero]; positivity
      · have hle : p.weight n * ‖f.coeff n‖ ≤ δ := le_of_not_gt hgt
        have hpos : 0 < p.weight n := p.pos n
        calc
          p.weight n * ‖((δ / p.weight n : ℝ) : ℂ) - f.coeff n‖
              ≤ p.weight n * (‖((δ / p.weight n : ℝ) : ℂ)‖ + ‖f.coeff n‖) :=
                mul_le_mul_of_nonneg_left (norm_sub_le _ _) hpos.le
          _ = δ + p.weight n * ‖f.coeff n‖ := by
                rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hδ.le hpos.le), mul_add,
                  mul_div_cancel₀ _ hpos.ne']
          _ ≤ δ + δ := by gcongr
          _ = 2 * δ := by ring
    exact hnorm_le.trans_lt (by dsimp only [δ]; linarith)
  · refine isUnit_iff_exists_pos_lower_bound.mpr ⟨δ, hδ, fun n ↦ ?_⟩
    dsimp only [g]
    rw [coeff_ofSeq]
    dsimp only [a]
    have hpos : 0 < p.weight n := p.pos n
    split_ifs with hgt
    · exact ((div_lt_iff₀ hpos).mpr (by simpa [mul_comm] using hgt)).le
    · rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hδ.le hpos.le)]

/-- The topological stable rank of $\mathcal{A}(\mathbf{p})$ equals $1$. -/
theorem topologicalStableRank_eq_one (p : EntireWeight) :
    Ring.topologicalStableRank (𝒜 p) = 1 :=
  Ring.topologicalStableRank_eq_one_iff_hasTopStableRankOne.mpr (hasTopStableRankOne p)

/-- The set of unimodular $1$-tuples is dense in `PiLp 2 (fun _ : Fin 1 ↦ 𝒜 p)`. -/
theorem dense_piLp_isUnimodularTuple_one (p : EntireWeight) :
    Dense {v : PiLp 2 (fun _ : Fin 1 ↦ 𝒜 p) | Ring.IsUnimodularTuple v.ofLp} :=
  (dense_piLp_isUnimodularTuple_iff 1).mpr
    (Ring.topologicalStableRank_le_iff.mp (topologicalStableRank_eq_one p).le)

end TopologicalStableRank

/-! ### Section 3: Bass stable rank of $\mathcal{A}(\mathbf{p})$ is $1$ -/

section BassStableRank

/-- The algebra $\mathcal{A}(\mathbf{p})$ has Bass stable rank $1$, deduced from its topological
stable rank being $1$. -/
theorem hasBassStableRankOne (p : EntireWeight) : Ring.HasBassStableRankOne (𝒜 p) :=
  (hasTopStableRankOne p).hasBassStableRankOne

/-- Direct constructive proof that $\mathcal{A}(\mathbf{p})$ has Bass stable rank $1$. -/
theorem hasBassStableRankOne_direct (p : EntireWeight) : Ring.HasBassStableRankOne (𝒜 p) := by
  intro f₁ f₂ ⟨g₁, g₂, hbez⟩
  let uCoeff : ℕ → ℂ := fun n ↦ (((p.weight n)⁻¹ + ‖f₁.coeff n‖ : ℝ) : ℂ)
  have hu_bdd : BddAbove (Set.range fun n : ℕ ↦ p.weight n * ‖uCoeff n‖) := by
    refine ⟨1 + ‖f₁‖, fun _ ⟨n, hn⟩ ↦ ?_⟩
    rw [← hn]
    have hpos : 0 < p.weight n := p.pos n
    have hu_nn : 0 ≤ (p.weight n)⁻¹ + ‖f₁.coeff n‖ := by positivity
    dsimp only [uCoeff]
    rw [Complex.norm_real, Real.norm_of_nonneg hu_nn, mul_add, mul_inv_cancel₀ hpos.ne']
    exact add_le_add_right (weight_mul_norm_coeff_le_norm f₁ n) 1
  let u : 𝒜 p := ofSeq uCoeff hu_bdd
  have hu_unit : IsUnit u := by
    refine isUnit_iff_exists_pos_lower_bound.mpr ⟨1, zero_lt_one, fun n ↦ ?_⟩
    have hu_nn : 0 ≤ (p.weight n)⁻¹ + ‖f₁.coeff n‖ := by have := p.pos n; positivity
    dsimp only [u]; rw [coeff_ofSeq]; dsimp only [uCoeff]
    rw [Complex.norm_real, Real.norm_of_nonneg hu_nn, one_div]
    exact le_add_of_nonneg_right (norm_nonneg _)
  obtain ⟨uUnit, huEq⟩ := hu_unit
  let uInv : 𝒜 p := ↑uUnit⁻¹
  have hu_inv : u * uInv = 1 := by rw [← huEq]; exact Units.mul_inv uUnit
  let F₁ : 𝒜 p := f₁ * uInv
  have huF₁ : u * F₁ = f₁ := by rw [show u * F₁ = f₁ * (u * uInv) by ring, hu_inv, mul_one]
  have hF₁_norm : ‖F₁‖ ≤ 1 := by
    refine (norm_le_iff zero_le_one).mpr fun n ↦ ?_
    have hpos : 0 < p.weight n := p.pos n
    have hu_nn : 0 ≤ (p.weight n)⁻¹ + ‖f₁.coeff n‖ := by positivity
    have hcoeff : p.weight n * ‖u.coeff n‖ * ‖F₁.coeff n‖ = ‖f₁.coeff n‖ := by
      have hcf := congrArg (fun x : 𝒜 p ↦ ‖x.coeff n‖) huF₁
      simpa [coeff_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_assoc] using hcf
    have hunorm : p.weight n * ‖u.coeff n‖ = 1 + p.weight n * ‖f₁.coeff n‖ := by
      dsimp only [u]; rw [coeff_ofSeq]; dsimp only [uCoeff]
      rw [Complex.norm_real, Real.norm_of_nonneg hu_nn, mul_add, mul_inv_cancel₀ hpos.ne']
    have hden_pos : 0 < 1 + p.weight n * ‖f₁.coeff n‖ := by positivity
    have hmul_eq : (p.weight n * ‖F₁.coeff n‖) * (1 + p.weight n * ‖f₁.coeff n‖) =
        p.weight n * ‖f₁.coeff n‖ := by
      rw [← hunorm]
      calc
        p.weight n * ‖F₁.coeff n‖ * (p.weight n * ‖u.coeff n‖)
            = p.weight n * (p.weight n * ‖u.coeff n‖ * ‖F₁.coeff n‖) := by ring
        _ = p.weight n * ‖f₁.coeff n‖ := by rw [hcoeff]
    calc
      p.weight n * ‖F₁.coeff n‖
          = (p.weight n * ‖f₁.coeff n‖) / (1 + p.weight n * ‖f₁.coeff n‖) := by
            rw [eq_div_iff hden_pos.ne', hmul_eq]
      _ ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  let G₁ : 𝒜 p := g₁ * u
  have hGF : G₁ * F₁ + g₂ * f₂ = 1 := by
    rw [show G₁ * F₁ + g₂ * f₂ = f₁ * g₁ * (u * uInv) + f₂ * g₂ by ring, hu_inv, mul_one, hbez]
  let ε : ℝ := 1 / 4
  have hε : 0 < ε := by positivity
  let H₁Coeff : ℕ → ℂ := fun n ↦
    if ‖G₁.coeff n‖ ≤ ε / p.weight n then ((ε / p.weight n : ℝ) : ℂ) else G₁.coeff n
  have hH₁_bdd : BddAbove (Set.range fun n : ℕ ↦ p.weight n * ‖H₁Coeff n‖) := by
    refine ⟨‖G₁‖ + ε, fun _ ⟨n, hn⟩ ↦ ?_⟩
    rw [← hn]; have hpos : 0 < p.weight n := p.pos n; dsimp only [H₁Coeff]
    split_ifs with hle
    · rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hε.le hpos.le),
        mul_div_cancel₀ _ hpos.ne']
      linarith [norm_nonneg G₁]
    · linarith [weight_mul_norm_coeff_le_norm G₁ n]
  let H₁ : 𝒜 p := ofSeq H₁Coeff hH₁_bdd
  have hHG_norm : ‖H₁ - G₁‖ ≤ 1 / 2 := by
    refine (norm_le_iff (by positivity)).mpr fun n ↦ ?_
    have hpos : 0 < p.weight n := p.pos n
    rw [coeff_sub]; dsimp only [H₁]; rw [coeff_ofSeq]; dsimp only [H₁Coeff]
    split_ifs with hle
    · calc
        p.weight n * ‖((ε / p.weight n : ℝ) : ℂ) - G₁.coeff n‖
            ≤ p.weight n * (‖((ε / p.weight n : ℝ) : ℂ)‖ + ‖G₁.coeff n‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) hpos.le
        _ = ε + p.weight n * ‖G₁.coeff n‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hε.le hpos.le), mul_add,
                mul_div_cancel₀ _ hpos.ne']
        _ ≤ ε + p.weight n * (ε / p.weight n) := by gcongr
        _ = 1 / 2 := by rw [mul_div_cancel₀ _ hpos.ne']; norm_num [ε]
    · simp
  have hH₁_unit : IsUnit H₁ := by
    refine isUnit_iff_exists_pos_lower_bound.mpr ⟨ε, hε, fun n ↦ ?_⟩
    have hpos : 0 < p.weight n := p.pos n
    dsimp only [H₁]; rw [coeff_ofSeq]; dsimp only [H₁Coeff]
    split_ifs with hle
    · rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hε.le hpos.le)]
    · exact (not_le.mp hle).le
  have hsum_unit : IsUnit (H₁ * F₁ + g₂ * f₂) := by
    rw [show H₁ * F₁ + g₂ * f₂ = 1 - -((H₁ - G₁) * F₁) by rw [eq_sub_of_add_eq' hGF]; ring]
    refine isUnit_one_sub_of_norm_lt_one ?_
    rw [norm_neg]
    calc
      ‖(H₁ - G₁) * F₁‖ ≤ ‖H₁ - G₁‖ * ‖F₁‖ := norm_mul_le _ _
      _ ≤ (1 / 2) * 1 := mul_le_mul hHG_norm hF₁_norm (norm_nonneg _) (by positivity)
      _ < 1 := by norm_num
  obtain ⟨H₁Unit, hH₁Eq⟩ := hH₁_unit
  let H₁Inv : 𝒜 p := ↑H₁Unit⁻¹
  have hH₁_inv : H₁Inv * H₁ = 1 := by rw [← hH₁Eq]; exact Units.inv_mul H₁Unit
  refine ⟨H₁Inv * u * g₂, ?_⟩
  rw [show f₁ + H₁Inv * u * g₂ * f₂ = H₁Inv * u * (H₁ * F₁ + g₂ * f₂) by
    rw [mul_add, ← mul_assoc (H₁Inv * u), mul_right_comm H₁Inv u H₁, hH₁_inv, one_mul, huF₁]
    ring]
  exact (H₁Unit⁻¹.isUnit.mul ⟨uUnit, huEq⟩).mul hsum_unit

/-- The Bass stable rank of $\mathcal{A}(\mathbf{p})$ equals $1$. -/
theorem bassStableRank_eq_one (p : EntireWeight) : Ring.bassStableRank (𝒜 p) = 1 := by
  refine le_antisymm
    (Ring.bassStableRank_le_topologicalStableRank.trans_eq (topologicalStableRank_eq_one p)) ?_
  refine Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr fun h0 ↦ ?_)
  have hsr0 : Ring.HasStableRange 0 (𝒜 p) := Ring.bassStableRank_le_iff.mp h0.le
  exact not_subsingleton (𝒜 p) (Ring.hasStableRange_zero_iff.mp hsr0)

end BassStableRank

/-! ### Section 4: $\mathcal{A}(\mathbf{p})$ is an Hermite ring, not projective-free -/

section HermiteAndProjectiveFree

/-- The algebra $\mathcal{A}(\mathbf{p})$ is an Hermite ring. -/
instance instIsHermiteRing (p : EntireWeight) : Ring.IsHermiteRing (𝒜 p) := by
  have hsr1 : Ring.HasStableRange 1 (𝒜 p) :=
    Ring.hasStableRange_one_iff_hasBassStableRankOne.mpr (hasBassStableRankOne p)
  have hsr2 : Ring.HasStableRange 2 (𝒜 p) :=
    @Ring.HasStableRange.mono (𝒜 p) _ 1 2 (by decide) hsr1
  exact @Ring.IsHermiteRing.of_hasStableRange_two (𝒜 p) _ hsr2

/-- Boundedness of the weighted Taylor coefficients of the even-Taylor idempotent. -/
theorem bddAbove_evenIdempotent (p : EntireWeight) :
    BddAbove (Set.range fun n : ℕ ↦
      p.weight n * ‖if Even n then ((p.weight n : ℂ)⁻¹) else 0‖) := by
  refine ⟨1, fun _ ⟨n, hn⟩ ↦ ?_⟩
  rw [← hn]
  have hpos : 0 < p.weight n := p.pos n
  dsimp only
  split_ifs
  · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv_cancel₀ hpos.ne']
  · simp

/-- The even-Taylor idempotent $P(z) = \sum_{m=0}^\infty \mathbf{p}(2m)^{-1} z^{2m}$ in
$\mathcal{A}(\mathbf{p})$. -/
noncomputable def evenIdempotent (p : EntireWeight) : 𝒜 p :=
  ofSeq (fun n : ℕ ↦ if Even n then (p.weight n : ℂ)⁻¹ else 0) (bddAbove_evenIdempotent p)

/-- Definitional unfolding of `evenIdempotent p`. -/
theorem evenIdempotent_def (p : EntireWeight) :
    evenIdempotent p =
      ofSeq (fun n : ℕ ↦ if Even n then (p.weight n : ℂ)⁻¹ else 0)
        (bddAbove_evenIdempotent p) := rfl

/-- Series evaluation formula for `evenIdempotent p z`. -/
theorem evenIdempotent_apply (p : EntireWeight) (z : ℂ) :
    evenIdempotent p z =
      ∑' n : ℕ, (if Even n then (p.weight n : ℂ)⁻¹ else 0) * z ^ n := rfl

/-- The $n$-th Taylor coefficient of `evenIdempotent p` is `(p.weight n : ℂ)⁻¹` when `Even n` and
`0` otherwise. -/
@[simp]
theorem coeff_evenIdempotent (p : EntireWeight) (n : ℕ) :
    (evenIdempotent p).coeff n = if Even n then (p.weight n : ℂ)⁻¹ else 0 :=
  coeff_ofSeq _ (bddAbove_evenIdempotent p) n

/-- The element `evenIdempotent p` is idempotent in $\mathcal{A}(\mathbf{p})$. -/
theorem isIdempotentElem_evenIdempotent (p : EntireWeight) :
    IsIdempotentElem (evenIdempotent p) := by
  refine ext_coeff fun n ↦ ?_
  rw [coeff_mul, coeff_evenIdempotent]
  by_cases hn : Even n
  · have hp : (p.weight n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero n)
    simp only [hn, ↓reduceIte]
    field_simp [hp]
  · simp [hn]

/-- The element `evenIdempotent p` is nonzero. -/
theorem evenIdempotent_ne_zero (p : EntireWeight) : evenIdempotent p ≠ 0 := by
  intro h0
  have hc := congrArg (fun f : 𝒜 p ↦ f.coeff 0) h0
  simp only [coeff_evenIdempotent, Even.zero, ↓reduceIte, coeff_zero, inv_eq_zero] at hc
  exact (Complex.ofReal_ne_zero.mpr (p.ne_zero 0)) hc

/-- The element `evenIdempotent p` is distinct from `1`. -/
theorem evenIdempotent_ne_one (p : EntireWeight) : evenIdempotent p ≠ 1 := by
  intro h1
  have hc := congrArg (fun f : 𝒜 p ↦ f.coeff 1) h1
  simp only [coeff_evenIdempotent, Nat.not_even_one, ↓reduceIte, coeff_one] at hc
  exact (Complex.ofReal_ne_zero.mpr (p.ne_zero 1)) (inv_eq_zero.mp hc.symm)

/-- The algebra $\mathcal{A}(\mathbf{p})$ is not a projective-free ring, because the $1 \times 1$
idempotent matrix `[evenIdempotent p]` is not conjugate to `[0]` or `[1]`. -/
theorem not_isProjectiveFreeRing (p : EntireWeight) : ¬ IsProjectiveFreeRing (𝒜 p) := by
  intro hpf
  rw [isProjectiveFreeRing_iff_forall_idempotent_matrix_conj] at hpf
  let P : Matrix (Fin 1) (Fin 1) (𝒜 p) := Matrix.of fun _ _ ↦ evenIdempotent p
  have hPP : P * P = P := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    simp only [P, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
    exact (isIdempotentElem_evenIdempotent p).eq
  obtain ⟨S, r, hr, hconj⟩ := hpf 1 P hPP
  have h00 := congrFun (congrFun hconj 0) 0
  have hinv : (↑S⁻¹ : Matrix (Fin 1) (Fin 1) (𝒜 p)) 0 0 * (S : Matrix (Fin 1) (Fin 1) (𝒜 p)) 0 0 =
      1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_one] using congrFun (congrFun S.inv_mul 0) 0
  have hlhs : ((↑S⁻¹ : Matrix (Fin 1) (Fin 1) (𝒜 p)) * P *
      (S : Matrix (Fin 1) (Fin 1) (𝒜 p))) 0 0 = evenIdempotent p := by
    simp only [Matrix.mul_apply, Fin.sum_univ_one, P, Matrix.of_apply]
    calc
      (↑S⁻¹ : Matrix (Fin 1) (Fin 1) (𝒜 p)) 0 0 * evenIdempotent p *
          (S : Matrix (Fin 1) (Fin 1) (𝒜 p)) 0 0
          = ((↑S⁻¹ : Matrix (Fin 1) (Fin 1) (𝒜 p)) 0 0 *
              (S : Matrix (Fin 1) (Fin 1) (𝒜 p)) 0 0) * evenIdempotent p := by ring
      _ = evenIdempotent p := by rw [hinv, one_mul]
  rw [hlhs, Matrix.diagonal_apply_eq] at h00
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
  · simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte] at h00
    exact evenIdempotent_ne_zero p h00
  · simp only [Fin.val_zero, zero_lt_one, ↓reduceIte] at h00
    exact evenIdempotent_ne_one p h00

end HermiteAndProjectiveFree

end EntireHadamardAlgebra

end Papers.arxiv_2303_05316
