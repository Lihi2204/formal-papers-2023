module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, "On the distance from a
   matrix to nilpotents", arXiv:2307.04463, https://arxiv.org/abs/2307.04463, DOI:
   https://doi.org/10.1016/j.laa.2023.09.011. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04463.Basic

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Positive Subchain Formula and MacDonald's Rank-One Projection Distance

This module proves Mori's positive-subchain reduction lemmas for the distance to nilpotents on
$M_n(\mathbb{C})$ and computes MacDonald's 1995 exact distance formula for rank-one orthogonal
projections inside `namespace Papers.arxiv_2307_04463`.

## Main declarations

* `cfcSqrt_conj_unitary`: unitary conjugation commutes with `CFC.sqrt` on positive semidefinite
  matrices.
* `IsPosSubChain.nonempty`: every positive semidefinite matrix admits a positive subchain (via
  `CFC.sqrt` conjugation of a projection chain).
* `nilpotentDist_sqrt_mul_mul_sqrt`: positive-subchain formula for
  `nilpotentDist (CFC.sqrt A * X * CFC.sqrt A)`.
* `nilpotentDist_eq_sInf_isPosSubChain`: positive-subchain formula for `nilpotentDist A` when
  `0 ≤ A`.
* `exists_unitary_conj_single_of_mem_rankProjSet_one`: every rank-`1` orthogonal projection is
  unitarily conjugate to `Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1`.
* `isPosSubChain_of_mem_rankProjSet_one_iff`: characterization of `IsPosSubChain Q C` for
  `Q ∈ rankProjSet n 1` as scalar chains `(c k : ℂ) • Q` with `0 = c 0 ≤ ... ≤ c n = 1`.
* `nilpotentDist_of_mem_rankProjSet_one_eq_sInf`: scalar minimax expression for `nilpotentDist Q`
  when `Q ∈ rankProjSet n 1`.
* `sInf_sqrt_mul_one_sub_eq_inv_two_mul_cos`: evaluation of the scalar minimax problem as
  `(2 * Real.cos (Real.pi / (n + 2)))⁻¹`.
* `nilpotentDist_of_mem_rankProjSet_one`: MacDonald's theorem
  `nilpotentDist Q = (2 * Real.cos (Real.pi / (n + 2)))⁻¹` for every `Q ∈ rankProjSet n 1`.

## Source correspondence

Corresponds to `main.tex`:
* Lines 103--133: `nilpotentDist_eq_sInf_isPosSubChain`.
* Lines 136--142: `nilpotentDist_sqrt_mul_mul_sqrt`.
* Lines 70, 144, 150--157: `isPosSubChain_of_mem_rankProjSet_one_iff`,
  `nilpotentDist_of_mem_rankProjSet_one_eq_sInf`, `sInf_sqrt_mul_one_sub_eq_inv_two_mul_cos`,
  `nilpotentDist_of_mem_rankProjSet_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04463

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

section Matrices

open Matrix

/-! ### 1. Square-Root Conjugation and Positive Subchain Constructions -/

section SubchainLemmas

/-- Unitary conjugation commutes with `CFC.sqrt` on positive semidefinite matrices:
`CFC.sqrt (U * A * Uᴴ) = U * CFC.sqrt A * Uᴴ`. -/
theorem cfcSqrt_conj_unitary {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ unitaryGroup m ℂ) {A : Matrix m m ℂ} (hA : 0 ≤ A) :
    CFC.sqrt (U * A * Uᴴ) = U * CFC.sqrt A * Uᴴ := by
  have hU_left : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  refine CFC.sqrt_unique ?_ ?_
  · calc (U * CFC.sqrt A * Uᴴ) * (U * CFC.sqrt A * Uᴴ)
        = U * (CFC.sqrt A * (Uᴴ * U) * CFC.sqrt A) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (CFC.sqrt A * CFC.sqrt A) * Uᴴ := by rw [hU_left, Matrix.mul_one]
      _ = U * A * Uᴴ := by rw [CFC.sqrt_mul_sqrt_self A hA]
  · exact nonneg_iff_posSemidef.mpr
      ((nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).mul_mul_conjTranspose_same U)

private lemma isPosSubChain_cfcSqrt_mul_projChain {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : 0 ≤ A) {P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ} (hP : IsProjChain P) :
    IsPosSubChain A (fun k ↦ CFC.sqrt A * P k * CFC.sqrt A) := by
  have hS_herm : (CFC.sqrt A).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  refine isPosSubChain_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hP.apply_zero, Matrix.mul_zero, Matrix.zero_mul]
  · intro a b hab
    rw [Matrix.le_iff]
    have hdiff : CFC.sqrt A * P b * CFC.sqrt A - CFC.sqrt A * P a * CFC.sqrt A =
        CFC.sqrt A * (P b - P a) * (CFC.sqrt A)ᴴ := by
      rw [hS_herm.eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [hdiff]
    exact (Matrix.le_iff.mp (hP.monotone hab)).mul_mul_conjTranspose_same (CFC.sqrt A)
  · rw [hP.apply_last, Matrix.mul_one, CFC.sqrt_mul_sqrt_self A hA]
  · intro k
    have hdiff : CFC.sqrt A * P k.succ * CFC.sqrt A - CFC.sqrt A * P k.castSucc * CFC.sqrt A =
        CFC.sqrt A * (P k.succ - P k.castSucc) * CFC.sqrt A := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [hdiff]
    have hrk : (P k.succ - P k.castSucc).rank = 1 :=
      (mem_rankProjSet_iff.mp (hP.sub_mem_rankProjSet_one k)).2
    have h1 := rank_mul_le_left (CFC.sqrt A * (P k.succ - P k.castSucc)) (CFC.sqrt A)
    have h2 := rank_mul_le_right (CFC.sqrt A) (P k.succ - P k.castSucc)
    exact h1.trans (h2.trans hrk.le)

/-- Every positive semidefinite matrix `A` admits at least one positive subchain
`C ∈ IsPosSubChain A`. -/
theorem IsPosSubChain.nonempty {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : 0 ≤ A) :
    {C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ | IsPosSubChain A C}.Nonempty := by
  obtain ⟨P, hP⟩ := exists_isProjChain n
  exact ⟨fun k ↦ CFC.sqrt A * P k * CFC.sqrt A, isPosSubChain_cfcSqrt_mul_projChain hA hP⟩

end SubchainLemmas

/-! ### 2. Positive-Subchain Nilpotent Distance Formula -/

section PosSubChainDistance

private lemma isProjChain_prefixDiag (n : ℕ) :
    IsProjChain (fun k : Fin (n + 1) ↦
      diagonal (fun i : Fin n ↦ if i.val < k.val then (1 : ℂ) else 0)) := by
  let D : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦
    diagonal (fun i : Fin n ↦ if i.val < k.val then (1 : ℂ) else 0)
  refine isProjChain_iff.mpr ⟨fun a b hab ↦ ?_, fun k ↦ mem_rankProjSet_iff.mpr ⟨?_, ?_⟩⟩
  · rw [Matrix.le_iff]
    have hdiff : D b - D a =
        diagonal (fun i : Fin n ↦ if a.val ≤ i.val ∧ i.val < b.val then (1 : ℂ) else 0) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hab' : a.val ≤ b.val := hab
        simp only [D, Matrix.sub_apply, diagonal_apply_eq]
        by_cases h1 : i.val < a.val <;> by_cases h2 : i.val < b.val <;> simp_all ; omega
      · simp [D, hij]
    rw [hdiff]
    exact PosSemidef.diagonal fun i ↦ by split_ifs <;> simp
  · refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
    · change D k * D k = D k
      rw [diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun i ↦ ?_)
      by_cases h : i.val < k.val <;> simp [h]
    · change star (D k) = D k
      rw [star_eq_conjTranspose, diagonal_conjTranspose]
      refine congrArg diagonal (funext fun i ↦ ?_)
      by_cases h : i.val < k.val <;> simp [h]
  · change (D k).rank = k.val
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    have hfilt : Finset.univ.filter
        (fun i : Fin n ↦ (if i.val < k.val then (1 : ℂ) else 0) ≠ 0) =
        Finset.univ.filter (fun i : Fin n ↦ i.val < k.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not]
    rw [hfilt]
    exact Finset.card_eq_of_bijective (fun r hr ↦ ⟨r, hr.trans_le (Nat.lt_succ_iff.mp k.isLt)⟩)
      (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2, rfl⟩)
      (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)

private lemma isProjChain_conj_unitary {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ) {D : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ}
    (hD : IsProjChain D) : IsProjChain (fun k ↦ U * D k * Uᴴ) := by
  refine isProjChain_iff.mpr ⟨fun a b hab ↦ ?_, fun k ↦ ?_⟩
  · rw [Matrix.le_iff]
    have hdiff : U * D b * Uᴴ - U * D a * Uᴴ = U * (D b - D a) * Uᴴ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [hdiff]
    exact (Matrix.le_iff.mp (hD.monotone hab)).mul_mul_conjTranspose_same U
  · exact (mem_rankProjSet_conj_unitary hU (D k)).mpr (hD.mem_rankProjSet k)

private lemma norm_sqrt_sub_mul_sqrt_conj_eq_corner {n : ℕ}
    {S X : Matrix (Fin n) (Fin n) ℂ} (hS : 0 ≤ S)
    {P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ} (hP : IsProjChain P) (k : Fin n) :
    ‖CFC.sqrt (S * S - S * P k.castSucc * S) *
        CFC.sqrt (X * (S * P k.succ * S) * Xᴴ)‖ =
      ‖(1 - P k.castSucc) * (S * X * S) * P k.succ‖ := by
  have hS_herm : S.IsHermitian := (nonneg_iff_posSemidef.mp hS).isHermitian
  have h1 : IsStarProjection (1 : Matrix (Fin n) (Fin n) ℂ) :=
    toEuclideanCLM_isStarProjection_iff.mp
      (by rw [map_one]; exact IsStarProjection.one (R := EuclideanSpace ℂ (Fin n) →L[ℂ] _))
  have hPk1 : P k.castSucc ≤ 1 := by
    rw [← toEuclideanCLM_le_iff (𝕜 := ℂ), map_one]
    exact StarProjection.loewner_le_one
      (toEuclideanCLM_isStarProjection_iff.mpr (hP.isStarProjection k.castSucc))
  have hcomp : IsStarProjection (1 - P k.castSucc) :=
    isStarProjection_sub_of_le (hP.isStarProjection k.castSucc) h1 hPk1
  have hPsucc := hP.isStarProjection k.succ
  let X₀ : Matrix (Fin n) (Fin n) ℂ := (1 - P k.castSucc) * S
  let Y₀ : Matrix (Fin n) (Fin n) ℂ := X * S * P k.succ
  have hX₀ : X₀ᴴ * X₀ = S * S - S * P k.castSucc * S := by
    dsimp only [X₀]
    calc ((1 - P k.castSucc) * S)ᴴ * ((1 - P k.castSucc) * S)
        = Sᴴ * ((1 - P k.castSucc)ᴴ * (1 - P k.castSucc)) * S := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = S * ((1 - P k.castSucc) * (1 - P k.castSucc)) * S := by
            rw [hS_herm.eq, hcomp.isHermitian.eq]
      _ = S * (1 - P k.castSucc) * S := by rw [hcomp.isIdempotentElem.eq]
      _ = S * S - S * P k.castSucc * S := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  have hY₀ : Y₀ * Y₀ᴴ = X * (S * P k.succ * S) * Xᴴ := by
    dsimp only [Y₀]
    calc (X * S * P k.succ) * (X * S * P k.succ)ᴴ
        = X * S * (P k.succ * (P k.succ)ᴴ) * Sᴴ * Xᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = X * S * (P k.succ * P k.succ) * S * Xᴴ := by
            rw [hPsucc.isHermitian.eq, hS_herm.eq]
      _ = X * (S * P k.succ * S) * Xᴴ := by
            rw [hPsucc.isIdempotentElem.eq]; simp only [Matrix.mul_assoc]
  have hXY : X₀ * Y₀ = (1 - P k.castSucc) * (S * X * S) * P k.succ := by
    dsimp only [X₀, Y₀]; simp only [Matrix.mul_assoc]
  rw [← hX₀, ← hY₀, l2_opNorm_cfcSqrt_conjTranspose_mul_self_mul_cfcSqrt, hXY]

private lemma exists_pos_det_add_smul_one_ne_zero {n : ℕ}
    (V : Matrix (Fin n) (Fin n) ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δ, (V + (t : ℂ) • 1).det ≠ 0 := by
  classical
  let p : Polynomial ℂ := (-V).charpoly
  have hp_ne : p ≠ 0 := (Matrix.charpoly_monic (-V)).ne_zero
  let R : Finset ℝ := insert 1 ((p.roots.toFinset.image Complex.re).filter (0 < ·))
  have hR_ne : R.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ : ℝ := R.min' hR_ne
  have hδ_pos : 0 < δ := by
    have hmem : δ ∈ R := Finset.min'_mem R hR_ne
    rcases Finset.mem_insert.mp hmem with h1 | hflt
    · linarith
    · exact (Finset.mem_filter.mp hflt).2
  refine ⟨δ, hδ_pos, fun t ht hdet ↦ ?_⟩
  have heval : p.eval (t : ℂ) = 0 := by
    have hsc : Matrix.scalar (Fin n) (t : ℂ) - (-V) = V + (t : ℂ) • 1 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij, add_comm]
    rw [show p = (-V).charpoly from rfl, Matrix.eval_charpoly, hsc, hdet]
  have hroot : (t : ℂ) ∈ p.roots := (Polynomial.mem_roots hp_ne).mpr heval
  have ht_mem : t ∈ R := by
    refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, ht.1⟩)
    exact Finset.mem_image.mpr ⟨(t : ℂ), Multiset.mem_toFinset.mpr hroot, Complex.ofReal_re t⟩
  exact not_lt_of_ge (Finset.min'_le R t ht_mem) ht.2

/-- Generalized positive-subchain reduction for the distance to nilpotents: for `0 < n`, `0 ≤ A`,
and any `X : Matrix (Fin n) (Fin n) ℂ`, `nilpotentDist (CFC.sqrt A * X * CFC.sqrt A)` equals the
infimum of `max_{k < n} ‖CFC.sqrt (A - C k.castSucc) * CFC.sqrt (X * C k.succ * Xᴴ)‖` over all
positive subchains `C ∈ IsPosSubChain A`. -/
theorem nilpotentDist_sqrt_mul_mul_sqrt {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : 0 ≤ A) (X : Matrix (Fin n) (Fin n) ℂ) :
    nilpotentDist (CFC.sqrt A * X * CFC.sqrt A) =
      sInf ((fun C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun k : Fin n ↦
          ‖CFC.sqrt (A - C k.castSucc) * CFC.sqrt (X * C k.succ * Xᴴ)‖) ''
        {C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ | IsPosSubChain A C}) := by
  let hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  let g : (Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ) → ℝ := fun C ↦
    Finset.univ.sup' hne_fin fun k : Fin n ↦
      ‖CFC.sqrt (A - C k.castSucc) * CFC.sqrt (X * C k.succ * Xᴴ)‖
  have hg_bdd : BddBelow (g '' {C | IsPosSubChain A C}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨C, _, rfl⟩
    exact le_trans (norm_nonneg _)
      (Finset.le_sup' (fun k : Fin n ↦
        ‖CFC.sqrt (A - C k.castSucc) * CFC.sqrt (X * C k.succ * Xᴴ)‖) (Finset.mem_univ ⟨0, hn⟩))
  have hg_ne : (g '' {C | IsPosSubChain A C}).Nonempty := by
    obtain ⟨C₀, hC₀⟩ := IsPosSubChain.nonempty hA
    exact ⟨g C₀, C₀, hC₀, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hg_ne ?_
    rintro _ ⟨C, hC, rfl⟩
    have hdiff_psd : ∀ k : Fin n, ∃ v : EuclideanSpace ℂ (Fin n),
        C k.succ - C k.castSucc = vecMulVec v.ofLp (star v.ofLp) := fun k ↦
      posSemidef_exists_vecMulVec_of_rank_le_one (hC.sub_posSemidef k.castSucc_le_succ)
        (hC.rank_sub_le k)
    choose v hv using hdiff_psd
    let V : Matrix (Fin n) (Fin n) ℂ := of fun i k ↦ (v k).ofLp i
    have hV : ∀ a j : Fin n, V a j = (v j).ofLp a := fun _ _ ↦ rfl
    let D : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦
      diagonal fun i : Fin n ↦ if i.val < k.val then (1 : ℂ) else 0
    have hD : IsProjChain D := isProjChain_prefixDiag n
    have hD_step : ∀ k : Fin n,
        V * (D k.succ - D k.castSucc) * Vᴴ = vecMulVec (v k).ofLp (star (v k).ofLp) := by
      intro k
      have hdiag : D k.succ - D k.castSucc =
          diagonal fun i : Fin n ↦ if i = k then (1 : ℂ) else 0 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [D, Matrix.sub_apply, diagonal_apply_eq, Fin.val_succ, Fin.val_castSucc]
          by_cases hik : i = k
          · subst hik; simp
          · have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
            by_cases hlt : i.val < k.val
            · have hlt' : i.val < k.val + 1 := Nat.lt_succ_of_lt hlt
              simp [hlt, hlt', hik]
            · have hlt' : ¬ i.val < k.val + 1 := by omega
              simp [hlt, hlt', hik]
        · simp [D, hij]
      rw [hdiag]
      ext a b
      rw [Matrix.mul_apply]
      simp only [mul_diagonal, conjTranspose_apply, hV, vecMulVec_apply, Pi.star_apply]
      have hsum : ∑ r : Fin n,
          (v r).ofLp a * (if r = k then (1 : ℂ) else 0) * star ((v r).ofLp b) =
          (v k).ofLp a * (if k = k then (1 : ℂ) else 0) * star ((v k).ofLp b) :=
        Finset.sum_eq_single k (fun r _ hrk ↦ by simp [hrk])
          (fun h ↦ absurd (Finset.mem_univ k) h)
      rw [hsum]
      simp
    have hVDV : ∀ k : Fin (n + 1), V * D k * Vᴴ = C k := by
      intro k
      induction k using Fin.induction with
      | zero =>
        have hD0 : D 0 = 0 := hD.apply_zero
        rw [hD0, Matrix.mul_zero, Matrix.zero_mul, hC.apply_zero]
      | succ k ih =>
        have hadd : V * D k.succ * Vᴴ =
            V * D k.castSucc * Vᴴ + V * (D k.succ - D k.castSucc) * Vᴴ := by
          rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel]
        rw [hadd, ih, hD_step k, ← hv k, add_sub_cancel]
    have hVV : V * Vᴴ = A := by
      have hlast := hVDV (Fin.last n)
      rw [hD.apply_last, Matrix.mul_one, hC.apply_last] at hlast
      exact hlast
    obtain ⟨δ, hδ_pos, hδ_det⟩ := exists_pos_det_add_smul_one_ne_zero V
    let W : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ V + (t : ℂ) • 1
    let B : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ W t * (W t)ᴴ
    let S : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ CFC.sqrt (B t)
    let B_sub : ℝ → Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ := fun t k ↦ W t * D k * (W t)ᴴ
    have hW0 : W 0 = V := by simp [W]
    have hB0 : B 0 = A := by simp [B, hW0, hVV]
    have hB_sub0 : ∀ k : Fin (n + 1), B_sub 0 k = C k := fun k ↦ by
      simp [B_sub, hW0, hVDV k]
    have hB_nonneg : ∀ t : ℝ, 0 ≤ B t := fun t ↦
      (posSemidef_self_mul_conjTranspose (W t)).nonneg
    have hB_diff_nonneg : ∀ (t : ℝ) (k : Fin n), 0 ≤ B t - B_sub t k.castSucc := by
      intro t k
      have hDk1 : D k.castSucc ≤ 1 := by
        rw [← toEuclideanCLM_le_iff (𝕜 := ℂ), map_one]
        exact StarProjection.loewner_le_one
          (toEuclideanCLM_isStarProjection_iff.mpr (hD.isStarProjection k.castSucc))
      have hsub_psd : (1 - D k.castSucc).PosSemidef := Matrix.le_iff.mp hDk1
      have heq : B t - B_sub t k.castSucc = W t * (1 - D k.castSucc) * (W t)ᴴ := by
        dsimp only [B, B_sub]
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      rw [heq]
      exact nonneg_iff_posSemidef.mpr (hsub_psd.mul_mul_conjTranspose_same (W t))
    have hX_nonneg : ∀ (t : ℝ) (k : Fin n), 0 ≤ X * B_sub t k.succ * Xᴴ := by
      intro t k
      have hDk_psd : (D k.succ).PosSemidef :=
        nonneg_iff_posSemidef.mp <| (toEuclideanCLM_nonneg_iff (D k.succ)).mp
          (StarProjection.nonneg_of_isStarProjection
            (toEuclideanCLM_isStarProjection_iff.mpr (hD.isStarProjection k.succ)))
      have heq : X * B_sub t k.succ * Xᴴ =
          (X * W t) * D k.succ * (X * W t)ᴴ := by
        dsimp only [B_sub]; simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [heq]
      exact nonneg_iff_posSemidef.mpr (hDk_psd.mul_mul_conjTranspose_same (X * W t))
    have hineq : ∀ t ∈ Set.Ioo (0 : ℝ) δ,
        nilpotentDist (S t * X * S t) ≤
          Finset.univ.sup' hne_fin fun k : Fin n ↦
            ‖CFC.sqrt (B t - B_sub t k.castSucc) * CFC.sqrt (X * B_sub t k.succ * Xᴴ)‖ := by
      intro t ht
      have hW_det : (W t).det ≠ 0 := hδ_det t ht
      have hW_injs : Function.Injective (W t).vecMul := by
        intro u v huv
        dsimp only at huv
        have hunit : IsUnit (W t).det := isUnit_iff_ne_zero.mpr hW_det
        have hinv : W t * (W t)⁻¹ = 1 := Matrix.mul_nonsing_inv (W t) hunit
        calc u = u ᵥ* 1 := (Matrix.vecMul_one u).symm
          _ = u ᵥ* (W t * (W t)⁻¹) := by rw [hinv]
          _ = (u ᵥ* W t) ᵥ* (W t)⁻¹ := (Matrix.vecMul_vecMul u (W t) (W t)⁻¹).symm
          _ = (v ᵥ* W t) ᵥ* (W t)⁻¹ := by rw [huv]
          _ = v ᵥ* (W t * (W t)⁻¹) := Matrix.vecMul_vecMul v (W t) (W t)⁻¹
          _ = v ᵥ* 1 := by rw [hinv]
          _ = v := Matrix.vecMul_one v
      have hB_pd : (B t).PosDef := PosDef.mul_conjTranspose_self (W t) hW_injs
      have hS_unit : IsUnit (S t) := hB_pd.isStrictlyPositive.isUnit_cfcSqrt (B t)
      have hS_det : IsUnit (S t).det := (Matrix.isUnit_iff_isUnit_det (S t)).mp hS_unit
      have hS_herm : (S t).IsHermitian :=
        (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (B t))).isHermitian
      have hS_inv_mul : (S t)⁻¹ * S t = 1 := Matrix.nonsing_inv_mul (S t) hS_det
      have hS_mul_inv : S t * (S t)⁻¹ = 1 := Matrix.mul_nonsing_inv (S t) hS_det
      have hS_inv_herm : ((S t)⁻¹)ᴴ = (S t)⁻¹ := by
        rw [Matrix.conjTranspose_nonsing_inv, hS_herm.eq]
      let U : Matrix (Fin n) (Fin n) ℂ := (S t)⁻¹ * W t
      have hU_mul : U * Uᴴ = 1 := by
        dsimp only [U]
        calc ((S t)⁻¹ * W t) * ((S t)⁻¹ * W t)ᴴ
            = (S t)⁻¹ * (W t * (W t)ᴴ) * ((S t)⁻¹)ᴴ := by
                rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = (S t)⁻¹ * B t * (S t)⁻¹ := by rw [hS_inv_herm]
          _ = (S t)⁻¹ * (S t * S t) * (S t)⁻¹ := by
                rw [CFC.sqrt_mul_sqrt_self (B t) (hB_nonneg t)]
          _ = ((S t)⁻¹ * S t) * (S t * (S t)⁻¹) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hS_inv_mul, hS_mul_inv, Matrix.mul_one]
      have hU : U ∈ unitaryGroup (Fin n) ℂ := by
        simpa only [mem_unitaryGroup_iff, star_eq_conjTranspose] using hU_mul
      let P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦ U * D k * Uᴴ
      have hP : IsProjChain P := isProjChain_conj_unitary hU hD
      have hSU : S t * U = W t := by
        dsimp only [U]; rw [← Matrix.mul_assoc, hS_mul_inv, Matrix.one_mul]
      have hUhS : Uᴴ * S t = (W t)ᴴ := by
        calc Uᴴ * S t = Uᴴ * (S t)ᴴ := by rw [hS_herm.eq]
          _ = (S t * U)ᴴ := (conjTranspose_mul (S t) U).symm
          _ = (W t)ᴴ := by rw [hSU]
      have hSPS : ∀ k : Fin (n + 1), S t * P k * S t = B_sub t k := fun k ↦ by
        dsimp only [P, B_sub]
        calc S t * (U * D k * Uᴴ) * S t
            = (S t * U) * D k * (Uᴴ * S t) := by simp only [Matrix.mul_assoc]
          _ = W t * D k * (W t)ᴴ := by rw [hSU, hUhS]
      have hSS : S t * S t = B t := CFC.sqrt_mul_sqrt_self (B t) (hB_nonneg t)
      rw [nilpotentDist_eq_sInf_isProjChain hn (S t * X * S t)]
      have hbdd_P : BddBelow ((fun Q : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ ↦
          Finset.univ.sup' hne_fin fun k : Fin n ↦
            ‖(1 - Q k.castSucc) * (S t * X * S t) * Q k.succ‖) '' {Q | IsProjChain Q}) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨Q, _, rfl⟩
        exact le_trans (norm_nonneg _) (Finset.le_sup'
          (fun k : Fin n ↦ ‖(1 - Q k.castSucc) * (S t * X * S t) * Q k.succ‖)
          (Finset.mem_univ ⟨0, hn⟩))
      refine (csInf_le hbdd_P ⟨P, hP, rfl⟩).trans_eq ?_
      refine congrArg (Finset.univ.sup' hne_fin) (funext fun k ↦ ?_)
      have hnorm := norm_sqrt_sub_mul_sqrt_conj_eq_corner (S := S t) (X := X)
        (CFC.sqrt_nonneg (B t)) hP k
      rw [hSS, hSPS k.castSucc, hSPS k.succ] at hnorm
      exact hnorm.symm
    let := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℂ)
    have hsqrt_cont : ContinuousOn (CFC.sqrt : Matrix (Fin n) (Fin n) ℂ →
        Matrix (Fin n) (Fin n) ℂ) {M | 0 ≤ M} := CFC.continuousOn_sqrt
    have hW_cont : Continuous W :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    have hWh_cont : Continuous (fun t ↦ (W t)ᴴ) := hW_cont.matrix_conjTranspose
    have hB_cont : Continuous B := hW_cont.mul hWh_cont
    have hS_cont : Continuous S := hsqrt_cont.comp_continuous hB_cont hB_nonneg
    have hB_sub_cont : ∀ k : Fin (n + 1), Continuous (fun t ↦ B_sub t k) := fun k ↦
      (hW_cont.mul continuous_const).mul hWh_cont
    have h_lhs_tendsto : Filter.Tendsto (fun t ↦ nilpotentDist (S t * X * S t))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (nilpotentDist (CFC.sqrt A * X * CFC.sqrt A))) := by
      have hSX_cont : Continuous (fun t ↦ S t * X * S t) :=
        (hS_cont.mul continuous_const).mul hS_cont
      have hdist_cont : Continuous (fun t ↦ nilpotentDist (S t * X * S t)) := by
        rw [Metric.continuous_iff]
        intro t₀ ε hε
        have htend : Filter.Tendsto (fun t ↦ S t * X * S t) (nhds t₀)
            (nhds (S t₀ * X * S t₀)) := hSX_cont.continuousAt
        obtain ⟨δ₀, hδ₀, hball⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
        refine ⟨δ₀, hδ₀, fun {t} ht ↦ ?_⟩
        rw [Real.dist_eq]
        exact (abs_nilpotentDist_sub_le _ _).trans_lt (by
          simpa only [dist_eq_norm] using hball ht)
      have h0 : S 0 * X * S 0 = CFC.sqrt A * X * CFC.sqrt A := by
        simp only [S, hB0]
      rw [← h0]
      exact (hdist_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    have h_rhs_cont : Continuous (fun t : ℝ ↦ Finset.univ.sup' hne_fin fun k : Fin n ↦
        ‖CFC.sqrt (B t - B_sub t k.castSucc) * CFC.sqrt (X * B_sub t k.succ * Xᴴ)‖) := by
      refine Continuous.finset_sup'_apply hne_fin fun k _ ↦ ?_
      have h1 : Continuous (fun t ↦ CFC.sqrt (B t - B_sub t k.castSucc)) :=
        hsqrt_cont.comp_continuous (hB_cont.sub (hB_sub_cont k.castSucc))
          (fun t ↦ hB_diff_nonneg t k)
      have h2 : Continuous (fun t ↦ CFC.sqrt (X * B_sub t k.succ * Xᴴ)) :=
        hsqrt_cont.comp_continuous
          ((continuous_const.mul (hB_sub_cont k.succ)).mul continuous_const)
          (fun t ↦ hX_nonneg t k)
      exact (h1.mul h2).norm
    have h_rhs_tendsto : Filter.Tendsto (fun t : ℝ ↦ Finset.univ.sup' hne_fin fun k : Fin n ↦
          ‖CFC.sqrt (B t - B_sub t k.castSucc) * CFC.sqrt (X * B_sub t k.succ * Xᴴ)‖)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (g C)) := by
      have h0 : (Finset.univ.sup' hne_fin fun k : Fin n ↦
            ‖CFC.sqrt (B 0 - B_sub 0 k.castSucc) * CFC.sqrt (X * B_sub 0 k.succ * Xᴴ)‖) = g C := by
        refine congrArg (Finset.univ.sup' hne_fin) (funext fun k ↦ ?_)
        rw [hB0, hB_sub0 k.castSucc, hB_sub0 k.succ]
      rw [← h0]
      exact (h_rhs_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    have h_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        nilpotentDist (S t * X * S t) ≤ Finset.univ.sup' hne_fin fun k : Fin n ↦
          ‖CFC.sqrt (B t - B_sub t k.castSucc) * CFC.sqrt (X * B_sub t k.succ * Xᴴ)‖ :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ_pos) hineq
    exact le_of_tendsto_of_tendsto h_lhs_tendsto h_rhs_tendsto h_ev
  · rw [nilpotentDist_eq_sInf_isProjChain hn (CFC.sqrt A * X * CFC.sqrt A)]
    have hP_ne : ((fun P : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ ↦
        Finset.univ.sup' hne_fin fun k : Fin n ↦
          ‖(1 - P k.castSucc) * (CFC.sqrt A * X * CFC.sqrt A) * P k.succ‖) ''
        {P | IsProjChain P}).Nonempty := by
      obtain ⟨P₀, hP₀⟩ := exists_isProjChain n
      exact ⟨_, P₀, hP₀, rfl⟩
    refine le_csInf hP_ne ?_
    rintro _ ⟨P, hP, rfl⟩
    let C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦ CFC.sqrt A * P k * CFC.sqrt A
    have hC : IsPosSubChain A C := isPosSubChain_cfcSqrt_mul_projChain hA hP
    refine (csInf_le hg_bdd ⟨C, hC, rfl⟩).trans_eq ?_
    refine congrArg (Finset.univ.sup' hne_fin) (funext fun k ↦ ?_)
    have hnorm := norm_sqrt_sub_mul_sqrt_conj_eq_corner (S := CFC.sqrt A) (X := X)
      (CFC.sqrt_nonneg A) hP k
    rw [CFC.sqrt_mul_sqrt_self A hA] at hnorm
    exact hnorm

/-- Positive-subchain reduction for the distance to nilpotents: for `0 < n` and `0 ≤ A`,
`nilpotentDist A` equals the infimum of
`max_{k < n} ‖CFC.sqrt (A - C k.castSucc) * CFC.sqrt (C k.succ)‖` over all positive subchains
`C ∈ IsPosSubChain A`. -/
theorem nilpotentDist_eq_sInf_isPosSubChain {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : 0 ≤ A) :
    nilpotentDist A =
      sInf ((fun C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun k : Fin n ↦
          ‖CFC.sqrt (A - C k.castSucc) * CFC.sqrt (C k.succ)‖) ''
        {C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ | IsPosSubChain A C}) := by
  have h := nilpotentDist_sqrt_mul_mul_sqrt hn hA 1
  rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self A hA] at h
  simpa only [Matrix.one_mul, conjTranspose_one, Matrix.mul_one] using h

end PosSubChainDistance

/-! ### 3. Rank-One Orthogonal Projections and Scalar Minimax Reduction -/

section RankOneProjection

/-- Every rank-one orthogonal projection `Q ∈ rankProjSet n 1` (`0 < n`) is unitarily conjugate
to the rank-one coordinate projection `Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1`. -/
theorem exists_unitary_conj_single_of_mem_rankProjSet_one {n : ℕ} (hn : 0 < n)
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q ∈ rankProjSet n 1) :
    ∃ U ∈ unitaryGroup (Fin n) ℂ, U * single ⟨0, hn⟩ ⟨0, hn⟩ (1 : ℂ) * Uᴴ = Q := by
  classical
  obtain ⟨hQs, hQrk⟩ := mem_rankProjSet_iff.mp hQ
  have hQ_psd : Q.PosSemidef := by
    have hQQ : Q * Qᴴ = Q := by rw [hQs.isHermitian.eq, hQs.isIdempotentElem.eq]
    exact hQQ ▸ posSemidef_self_mul_conjTranspose Q
  obtain ⟨v, hv⟩ := posSemidef_exists_vecMulVec_of_rank_le_one hQ_psd hQrk.le
  have hnorm_sq : ‖v‖ ^ 2 = 1 := by
    have htr : RCLike.re Q.trace = 1 := by
      rw [isStarProjection_re_trace_eq_rank hQs, hQrk, Nat.cast_one]
    have htr_v : RCLike.re (vecMulVec v.ofLp (star v.ofLp)).trace = ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [trace, diag_apply, vecMulVec_apply, Pi.star_apply, map_sum,
        RCLike.re_to_complex, Complex.star_def, Complex.mul_conj']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← hv, htr] at htr_v
    exact htr_v.symm
  have hv_norm : ‖v‖ = 1 := by
    nlinarith [norm_nonneg v]
  let i₀ : Fin n := ⟨0, hn⟩
  let s : Set (Fin n) := {i₀}
  let f : Fin n → EuclideanSpace ℂ (Fin n) := fun _ ↦ v
  have horth : Orthonormal ℂ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.1 = i₀ := Set.mem_singleton_iff.mp a.2
    have hb : b.1 = i₀ := Set.mem_singleton_iff.mp b.2
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab
    simp [Set.domRestrict_apply, f, inner_self_eq_norm_sq_to_K, hv_norm]
  obtain ⟨B, hB⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Matrix (Fin n) (Fin n) ℂ := of fun i j ↦ (B j).ofLp i
  have hUtU : Uᴴ * U = 1 := by
    ext j k
    have hjk := orthonormal_iff_ite.mp B.orthonormal j k
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hjk
    simp only [U, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    rw [← hjk]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hUUh : U * Uᴴ = 1 := _root_.mul_eq_one_comm.mpr hUtU
  have hU : U ∈ unitaryGroup (Fin n) ℂ := by
    simpa only [mem_unitaryGroup_iff, star_eq_conjTranspose] using hUUh
  refine ⟨U, hU, ?_⟩
  rw [hv]
  ext a b
  rw [Matrix.mul_apply]
  have hsum : ∑ k : Fin n, (U * single i₀ i₀ (1 : ℂ)) a k * Uᴴ k b =
      (U * single i₀ i₀ (1 : ℂ)) a i₀ * Uᴴ i₀ b := by
    refine Finset.sum_eq_single i₀ (fun k _ hki ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
    have h0 : (U * single i₀ i₀ (1 : ℂ)) a k = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp [hki.symm]
    rw [h0, zero_mul]
  rw [hsum]
  have hleft : (U * single i₀ i₀ (1 : ℂ)) a i₀ = U a i₀ := by
    rw [Matrix.mul_apply]
    have hsum' : ∑ r : Fin n, U a r * single i₀ i₀ (1 : ℂ) r i₀ =
        U a i₀ * single i₀ i₀ (1 : ℂ) i₀ i₀ :=
      Finset.sum_eq_single i₀ (fun r _ hri ↦ by simp [hri.symm])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)
    rw [hsum', single_apply_same, mul_one]
  have hBi₀ : B i₀ = v := hB i₀ (Set.mem_singleton i₀)
  have hUa : U a i₀ = v.ofLp a := by
    change (B i₀).ofLp a = v.ofLp a
    rw [hBi₀]
  have hUb : Uᴴ i₀ b = star (v.ofLp b) := by
    change star ((B i₀).ofLp b) = star (v.ofLp b)
    rw [hBi₀]
  rw [hleft, hUa, hUb, vecMulVec_apply, Pi.star_apply]

/-- Characterization of positive subchains below a rank-one orthogonal projection `Q`:
`C ∈ IsPosSubChain Q` iff `C k = (c k : ℂ) • Q` for some monotone scalar sequence
`0 = c 0 ≤ ... ≤ c n = 1`. -/
theorem isPosSubChain_of_mem_rankProjSet_one_iff {n : ℕ} (hn : 0 < n)
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q ∈ rankProjSet n 1)
    {C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ} :
    IsPosSubChain Q C ↔
      ∃ c : Fin (n + 1) → ℝ, c 0 = 0 ∧ Monotone c ∧ c (Fin.last n) = 1 ∧
        ∀ k : Fin (n + 1), C k = (c k : ℂ) • Q := by
  classical
  obtain ⟨hQs, hQrk⟩ := mem_rankProjSet_iff.mp hQ
  have hQ_psd : Q.PosSemidef := by
    have hQQ : Q * Qᴴ = Q := by rw [hQs.isHermitian.eq, hQs.isIdempotentElem.eq]
    exact hQQ ▸ posSemidef_self_mul_conjTranspose Q
  constructor
  · intro hC
    obtain ⟨U, hU, hUQ⟩ := exists_unitary_conj_single_of_mem_rankProjSet_one hn hQ
    let i₀ : Fin n := ⟨0, hn⟩
    let E₀ : Matrix (Fin n) (Fin n) ℂ := single i₀ i₀ 1
    have hU_left : Uᴴ * U = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    have hU_right : U * Uᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
    have hUhQU : Uᴴ * Q * U = E₀ := by
      rw [← hUQ]
      calc Uᴴ * (U * E₀ * Uᴴ) * U
          = (Uᴴ * U) * E₀ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = E₀ := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
    let c : Fin (n + 1) → ℝ := fun k ↦ ((C k).trace).re
    refine ⟨c, ?_, ?_, ?_, fun k ↦ ?_⟩
    · simp [c, hC.apply_zero]
    · intro a b hab
      have hdiff_psd : (C b - C a).PosSemidef := hC.sub_posSemidef hab
      have htr_nonneg : 0 ≤ ((C b - C a).trace).re := by
        rw [trace, Complex.re_sum]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        have hdiag := hdiff_psd.dotProduct_mulVec_nonneg (Pi.single i (1 : ℂ))
        have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ (C b - C a) *ᵥ Pi.single i (1 : ℂ) =
            (C b - C a) i i := by
          simp [dotProduct, Matrix.mulVec_single, Pi.single_apply]
        rw [hval] at hdiag
        exact (Complex.nonneg_iff.mp hdiag).1
      have hsub : ((C b - C a).trace).re = c b - c a := by
        simp [c, trace_sub, Complex.sub_re]
      linarith
    · simp only [c, hC.apply_last]
      simpa only [RCLike.re_to_complex, hQrk, Nat.cast_one] using
        isStarProjection_re_trace_eq_rank hQs
    · let M : Matrix (Fin n) (Fin n) ℂ := Uᴴ * C k * U
      have hM_psd : M.PosSemidef :=
        (hC.posSemidef k).conjTranspose_mul_mul_same U
      have hME₀_psd : (E₀ - M).PosSemidef := by
        have hsub : E₀ - M = Uᴴ * (Q - C k) * U := by
          dsimp only [M]
          rw [← hUhQU, ← Matrix.sub_mul, ← Matrix.mul_sub]
        rw [hsub]
        exact (hC.last_sub_posSemidef k).conjTranspose_mul_mul_same U
      have hM_col_zero : ∀ j : Fin n, j ≠ i₀ → ∀ i : Fin n, M i j = 0 := by
        intro j hj i
        let e : Fin n → ℂ := Pi.single j 1
        have heM : star e ⬝ᵥ M *ᵥ e = M j j := by
          simp [e, dotProduct, Matrix.mulVec_single, Pi.single_apply]
        have heSub : star e ⬝ᵥ (E₀ - M) *ᵥ e = -M j j := by
          simp [e, E₀, dotProduct, Matrix.mulVec_single, Pi.single_apply, hj.symm]
        have h0_le : 0 ≤ M j j := heM ▸ hM_psd.dotProduct_mulVec_nonneg e
        have h_le_0 : 0 ≤ -M j j := heSub ▸ hME₀_psd.dotProduct_mulVec_nonneg e
        have hjj : M j j = 0 := le_antisymm (neg_nonneg.mp h_le_0) h0_le
        have hzero : M *ᵥ e = 0 := hM_psd.dotProduct_mulVec_zero_iff.mp (heM.trans hjj)
        have hi := congrFun hzero i
        simpa [e, Matrix.mulVec_single] using hi
      have hM_row_zero : ∀ i : Fin n, i ≠ i₀ → ∀ j : Fin n, M i j = 0 := by
        intro i hi j
        have hji : M j i = 0 := hM_col_zero i hi j
        have hsym := congrFun (congrFun hM_psd.isHermitian.eq i) j
        rw [conjTranspose_apply, hji, star_zero] at hsym
        exact hsym.symm
      have hM_eq : M = M i₀ i₀ • E₀ := by
        ext i j
        by_cases hi : i = i₀ <;> by_cases hj : j = i₀
        · subst hi hj; simp [E₀, single_apply_same]
        · simp [E₀, hM_col_zero j hj i, Ne.symm hj]
        · simp [E₀, hM_row_zero i hi j, Ne.symm hi]
        · simp [E₀, hM_col_zero j hj i, Ne.symm hj]
      have hM_im : (M i₀ i₀).im = 0 := by
        have hsym := congrFun (congrFun hM_psd.isHermitian.eq i₀) i₀
        rw [conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] at hsym
        exact hsym
      have hM_real : ((M i₀ i₀).re : ℂ) = M i₀ i₀ := Complex.ext rfl hM_im.symm
      have hCk_eq : C k = ((M i₀ i₀).re : ℂ) • Q := by
        calc C k = (U * Uᴴ) * C k * (U * Uᴴ) := by rw [hU_right, Matrix.one_mul, Matrix.mul_one]
          _ = U * M * Uᴴ := by dsimp only [M]; simp only [Matrix.mul_assoc]
          _ = U * (M i₀ i₀ • E₀) * Uᴴ := by nth_rw 1 [hM_eq]
          _ = M i₀ i₀ • (U * E₀ * Uᴴ) := by rw [Matrix.mul_smul, Matrix.smul_mul]
          _ = ((M i₀ i₀).re : ℂ) • Q := by rw [hM_real, hUQ]
      have htr_c : c k = (M i₀ i₀).re := by
        dsimp only [c]
        rw [hCk_eq, trace_smul, smul_eq_mul, Complex.mul_re]
        have hQtr : Q.trace = 1 := by
          simpa only [hQrk, Nat.cast_one] using isStarProjection_trace_eq_rank hQs
        simp [hQtr]
      rw [hCk_eq, htr_c]
  · rintro ⟨c, hc0, hc_mono, hcn, hC⟩
    refine isPosSubChain_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hC 0, hc0, Complex.ofReal_zero, zero_smul]
    · intro a b hab
      rw [Matrix.le_iff, hC a, hC b, ← sub_smul, ← Complex.ofReal_sub,
        ← Complex.coe_algebraMap, ← RCLike.real_smul_eq_coe_smul]
      exact hQ_psd.smul (sub_nonneg.mpr (hc_mono hab))
    · rw [hC (Fin.last n), hcn, Complex.ofReal_one, one_smul]
    · intro k
      rw [hC k.succ, hC k.castSucc, ← sub_smul]
      by_cases h0 : (c k.succ : ℂ) - (c k.castSucc : ℂ) = 0
      · rw [h0, zero_smul, rank_zero]; exact zero_le_one
      · rw [rank_smul_of_mem_nonZeroDivisors Q (mem_nonZeroDivisors_iff_ne_zero.mpr h0), hQrk]

private lemma cfcSqrt_ofReal_smul_isStarProjection {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : IsStarProjection Q) {r : ℝ} (hr : 0 ≤ r) :
    CFC.sqrt ((r : ℂ) • Q) = (Real.sqrt r : ℂ) • Q := by
  have hQ_psd : Q.PosSemidef := by
    have hQQ : Q * Qᴴ = Q := by rw [hQ.isHermitian.eq, hQ.isIdempotentElem.eq]
    exact hQQ ▸ posSemidef_self_mul_conjTranspose Q
  refine CFC.sqrt_unique ?_ ?_
  · calc ((Real.sqrt r : ℂ) • Q) * ((Real.sqrt r : ℂ) • Q)
        = ((Real.sqrt r * Real.sqrt r : ℝ) : ℂ) • (Q * Q) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
      _ = (r : ℂ) • Q := by rw [Real.mul_self_sqrt hr, hQ.isIdempotentElem.eq]
  · rw [← Complex.coe_algebraMap, ← RCLike.real_smul_eq_coe_smul]
    exact nonneg_iff_posSemidef.mpr (hQ_psd.smul (Real.sqrt_nonneg r))

/-- Reduction of `nilpotentDist Q` for a rank-one orthogonal projection `Q ∈ rankProjSet n 1`
to a scalar minimax infimum over monotone chains `0 = c 0 ≤ c 1 ≤ ... ≤ c n = 1`. -/
theorem nilpotentDist_of_mem_rankProjSet_one_eq_sInf {n : ℕ} (hn : 0 < n)
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q ∈ rankProjSet n 1) :
    nilpotentDist Q =
      sInf ((fun c : Fin (n + 1) → ℝ ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun k : Fin n ↦
          Real.sqrt (c k.succ * (1 - c k.castSucc))) ''
        {c : Fin (n + 1) → ℝ | c 0 = 0 ∧ Monotone c ∧ c (Fin.last n) = 1}) := by
  obtain ⟨hQs, hQrk⟩ := mem_rankProjSet_iff.mp hQ
  have hQ_ne0 : Q ≠ 0 := fun h0 ↦ by rw [h0, rank_zero] at hQrk; omega
  have hQ_norm : ‖Q‖ = 1 := isStarProjection_norm_eq_one_of_ne_zero hQs hQ_ne0
  have hQ_nonneg : 0 ≤ Q := by
    have hQQ : Q * Qᴴ = Q := by rw [hQs.isHermitian.eq, hQs.isIdempotentElem.eq]
    exact nonneg_iff_posSemidef.mpr (hQQ ▸ posSemidef_self_mul_conjTranspose Q)
  rw [nilpotentDist_eq_sInf_isPosSubChain hn hQ_nonneg]
  congr 1
  ext x
  have hterm : ∀ (c : Fin (n + 1) → ℝ),
      c 0 = 0 → Monotone c → c (Fin.last n) = 1 → ∀ k : Fin n,
        ‖CFC.sqrt (Q - (c k.castSucc : ℂ) • Q) * CFC.sqrt ((c k.succ : ℂ) • Q)‖ =
          Real.sqrt (c k.succ * (1 - c k.castSucc)) := by
    intro c hc0 hc_mono hcn k
    have hc_nonneg : 0 ≤ c k.succ := by
      rw [← hc0]; exact hc_mono (Fin.zero_le _)
    have h1c_nonneg : 0 ≤ 1 - c k.castSucc := by
      rw [sub_nonneg, ← hcn]; exact hc_mono (Fin.le_last _)
    have hsub : Q - (c k.castSucc : ℂ) • Q = ((1 - c k.castSucc : ℝ) : ℂ) • Q := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [hsub, cfcSqrt_ofReal_smul_isStarProjection hQs h1c_nonneg,
      cfcSqrt_ofReal_smul_isStarProjection hQs hc_nonneg, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hQs.isIdempotentElem.eq, ← Complex.ofReal_mul, mul_comm (Real.sqrt _),
      ← Real.sqrt_mul hc_nonneg, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), hQ_norm, mul_one]
  refine ⟨?_, ?_⟩
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨c, hc0, hc_mono, hcn, hCeq⟩ :=
      (isPosSubChain_of_mem_rankProjSet_one_iff hn hQ).mp hC
    refine ⟨c, ⟨hc0, hc_mono, hcn⟩, ?_⟩
    refine congrArg (Finset.univ.sup' _) (funext fun k ↦ ?_)
    rw [hCeq k.castSucc, hCeq k.succ, hterm c hc0 hc_mono hcn k]
  · rintro ⟨c, ⟨hc0, hc_mono, hcn⟩, rfl⟩
    let C : Fin (n + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦ (c k : ℂ) • Q
    have hC : IsPosSubChain Q C :=
      (isPosSubChain_of_mem_rankProjSet_one_iff hn hQ).mpr ⟨c, hc0, hc_mono, hcn, fun _ ↦ rfl⟩
    refine ⟨C, hC, ?_⟩
    refine congrArg (Finset.univ.sup' _) (funext fun k ↦ ?_)
    exact hterm c hc0 hc_mono hcn k

end RankOneProjection

end Matrices

/-! ### 4. Scalar Trigonometric Minimax Evaluation (MacDonald 1995) -/

section ScalarMinimax

open Real

private lemma sin_add_sin_sub_step (m : ℕ) (θ : ℝ) :
    sin (((m + 2 : ℕ) : ℝ) * θ) + sin ((m : ℝ) * θ) =
      2 * cos θ * sin (((m + 1 : ℕ) : ℝ) * θ) := by
  have h1 : (((m + 2 : ℕ) : ℝ) * θ) = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  have h2 : ((m : ℝ) * θ) = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  rw [h1, h2, sin_add, sin_sub]
  ring

private lemma sin_sq_sub_sin_mul_sin_step (m : ℕ) (θ : ℝ) :
    sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 - sin ((m : ℝ) * θ) * sin (((m + 2 : ℕ) : ℝ) * θ) =
      sin θ ^ 2 := by
  have h1 : ((m : ℝ) * θ) = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  have h2 : (((m + 2 : ℕ) : ℝ) * θ) = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  rw [h1, h2, sin_sub, sin_add]
  have hsq1 : cos (((m + 1 : ℕ) : ℝ) * θ) ^ 2 = 1 - sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 := by
    linarith [sin_sq_add_cos_sq (((m + 1 : ℕ) : ℝ) * θ)]
  have hsq2 : cos θ ^ 2 = 1 - sin θ ^ 2 := by
    linarith [sin_sq_add_cos_sq θ]
  calc sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 -
        (sin (((m + 1 : ℕ) : ℝ) * θ) * cos θ - cos (((m + 1 : ℕ) : ℝ) * θ) * sin θ) *
          (sin (((m + 1 : ℕ) : ℝ) * θ) * cos θ + cos (((m + 1 : ℕ) : ℝ) * θ) * sin θ)
      = sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 -
          (sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 * cos θ ^ 2 -
            cos (((m + 1 : ℕ) : ℝ) * θ) ^ 2 * sin θ ^ 2) := by ring
    _ = sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 -
          (sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 * (1 - sin θ ^ 2) -
            (1 - sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2) * sin θ ^ 2) := by rw [hsq1, hsq2]
    _ = sin θ ^ 2 := by ring

/-- **MacDonald's scalar minimax theorem**: for every `0 < n`, the infimum over monotone chains
`0 = c 0 ≤ c 1 ≤ ... ≤ c n = 1` of `max_{k < n} √(c (k + 1) * (1 - c k))` equals
`(2 * Real.cos (Real.pi / (n + 2)))⁻¹`. -/
theorem sInf_sqrt_mul_one_sub_eq_inv_two_mul_cos {n : ℕ} (hn : 0 < n) :
    sInf ((fun c : Fin (n + 1) → ℝ ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun k : Fin n ↦
        Real.sqrt (c k.succ * (1 - c k.castSucc))) ''
      {c : Fin (n + 1) → ℝ | c 0 = 0 ∧ Monotone c ∧ c (Fin.last n) = 1}) =
    (2 * Real.cos (Real.pi / (n + 2)))⁻¹ := by
  let hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  let θ : ℝ := π / ((n : ℝ) + 2)
  have hθ_pos : 0 < θ := div_pos pi_pos (by positivity)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ_lt_half : θ < π / 2 := by
    dsimp only [θ]
    exact div_lt_div_of_pos_left pi_pos (by positivity) (by linarith)
  have hcos_pos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt_half⟩
  have hsin_pos : ∀ m : ℕ, 1 ≤ m → m ≤ n + 1 → 0 < sin ((m : ℝ) * θ) := by
    intro m hm1 hmn
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hmn' : (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hmn
    have hpos : 0 < (m : ℝ) * θ := mul_pos (by linarith) hθ_pos
    have hlt : (m : ℝ) * θ < π := by
      have hmul : (m : ℝ) * θ ≤ ((n : ℝ) + 1) * θ := mul_le_mul_of_nonneg_right hmn' hθ_pos.le
      have hlast : ((n : ℝ) + 1) * θ = π - θ := by
        dsimp only [θ]
        field_simp
        ring
      linarith
    exact sin_pos_of_pos_of_lt_pi hpos hlt
  let x : Fin (n + 1) → ℝ := fun k ↦
    sin ((k.val : ℝ) * θ) / (2 * cos θ * sin (((k.val + 1 : ℕ) : ℝ) * θ))
  have hx0 : x 0 = 0 := by simp [x]
  have hxlast : x (Fin.last n) = 1 := by
    dsimp only [x]
    rw [Fin.val_last]
    have h1 : (((n + 1 : ℕ) : ℝ) * θ) = π - θ := by
      dsimp only [θ]; push_cast; field_simp; ring
    have h2 : ((n : ℝ) * θ) = π - 2 * θ := by
      dsimp only [θ]; field_simp; ring
    rw [h1, h2, sin_pi_sub, sin_pi_sub, sin_two_mul]
    have hs : sin θ ≠ 0 := by
      simpa using (hsin_pos 1 le_rfl (by omega)).ne'
    have hc : cos θ ≠ 0 := hcos_pos.ne'
    field_simp
  have hx_one_sub : ∀ k : Fin n,
      1 - x k.castSucc =
        sin (((k.val + 2 : ℕ) : ℝ) * θ) / (2 * cos θ * sin (((k.val + 1 : ℕ) : ℝ) * θ)) := by
    intro k
    dsimp only [x]
    rw [Fin.val_castSucc]
    have hs1 : sin (((k.val + 1 : ℕ) : ℝ) * θ) ≠ 0 :=
      (hsin_pos (k.val + 1) (by omega) (by omega)).ne'
    have hc : cos θ ≠ 0 := hcos_pos.ne'
    have hden : 2 * cos θ * sin (((k.val + 1 : ℕ) : ℝ) * θ) ≠ 0 := by positivity
    rw [one_sub_div hden]
    congr 1
    linarith [sin_add_sin_sub_step k.val θ]
  have hx_one_sub_pos : ∀ k : Fin n, 0 < 1 - x k.castSucc := fun k ↦ by
    rw [hx_one_sub k]
    have hs1 := hsin_pos (k.val + 1) (by omega) (by omega)
    have hs2 := hsin_pos (k.val + 2) (by omega) (by omega)
    positivity
  have hx_prod : ∀ k : Fin n,
      x k.succ * (1 - x k.castSucc) = (2 * cos θ)⁻¹ ^ 2 := by
    intro k
    rw [hx_one_sub k]
    dsimp only [x]
    rw [Fin.val_succ, show (k.val + 1 + 1 : ℕ) = k.val + 2 from rfl]
    have hs1 : sin (((k.val + 1 : ℕ) : ℝ) * θ) ≠ 0 :=
      (hsin_pos (k.val + 1) (by omega) (by omega)).ne'
    have hs2 : sin (((k.val + 2 : ℕ) : ℝ) * θ) ≠ 0 :=
      (hsin_pos (k.val + 2) (by omega) (by omega)).ne'
    have hc : cos θ ≠ 0 := hcos_pos.ne'
    field_simp
    rw [div_self (by rwa [mul_comm])]
  have hx_mono : Monotone x := by
    have hstep : ∀ k : Fin n, x k.castSucc ≤ x k.succ := fun k ↦ by
      dsimp only [x]
      rw [Fin.val_castSucc, Fin.val_succ, show (k.val + 1 + 1 : ℕ) = k.val + 2 from rfl]
      have hs1 := hsin_pos (k.val + 1) (by omega) (by omega)
      have hs2 := hsin_pos (k.val + 2) (by omega) (by omega)
      have hden1 : 0 < 2 * cos θ * sin (((k.val + 1 : ℕ) : ℝ) * θ) := by positivity
      have hden2 : 0 < 2 * cos θ * sin (((k.val + 2 : ℕ) : ℝ) * θ) := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      have hdiff := sin_sq_sub_sin_mul_sin_step k.val θ
      have hle : sin ((k.val : ℝ) * θ) * sin (((k.val + 2 : ℕ) : ℝ) * θ) ≤
          sin (((k.val + 1 : ℕ) : ℝ) * θ) ^ 2 := by
        linarith [sq_nonneg (sin θ)]
      have hle' := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * cos θ by positivity)
      linarith
    intro a b hab
    induction b using Fin.induction with
    | zero =>
      have ha : a = 0 := le_antisymm hab (Fin.zero_le a)
      subst ha; exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hk : a ≤ k.castSucc := Fin.le_castSucc_iff.mpr hlt
        exact (ih hk).trans (hstep k)
  have hx_val : (Finset.univ.sup' hne_fin fun k : Fin n ↦
      Real.sqrt (x k.succ * (1 - x k.castSucc))) = (2 * cos θ)⁻¹ := by
    have hconst : ∀ k : Fin n,
        Real.sqrt (x k.succ * (1 - x k.castSucc)) = (2 * cos θ)⁻¹ := fun k ↦ by
      rw [hx_prod k, sqrt_sq (by positivity)]
    simp_rw [hconst]
    exact Finset.sup'_const hne_fin _
  have hmem : (2 * cos θ)⁻¹ ∈
      (fun c : Fin (n + 1) → ℝ ↦
        Finset.univ.sup' hne_fin fun k : Fin n ↦
          Real.sqrt (c k.succ * (1 - c k.castSucc))) ''
      {c : Fin (n + 1) → ℝ | c 0 = 0 ∧ Monotone c ∧ c (Fin.last n) = 1} :=
    ⟨x, ⟨hx0, hx_mono, hxlast⟩, hx_val⟩
  have hbdd : BddBelow ((fun c : Fin (n + 1) → ℝ ↦
      Finset.univ.sup' hne_fin fun k : Fin n ↦
        Real.sqrt (c k.succ * (1 - c k.castSucc))) ''
      {c : Fin (n + 1) → ℝ | c 0 = 0 ∧ Monotone c ∧ c (Fin.last n) = 1}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨c, _, rfl⟩
    exact le_trans (sqrt_nonneg _)
      (Finset.le_sup' (fun k : Fin n ↦ Real.sqrt (c k.succ * (1 - c k.castSucc)))
        (Finset.mem_univ ⟨0, hn⟩))
  refine le_antisymm (csInf_le hbdd hmem) ?_
  refine le_csInf ⟨(2 * cos θ)⁻¹, hmem⟩ ?_
  rintro _ ⟨c, ⟨hc0, hc_mono, hcn⟩, rfl⟩
  by_contra hlt
  push Not at hlt
  have hlt_sq : ∀ k : Fin n, c k.succ * (1 - c k.castSucc) < x k.succ * (1 - x k.castSucc) := by
    intro k
    have hc_nonneg : 0 ≤ c k.succ := by rw [← hc0]; exact hc_mono (Fin.zero_le _)
    have h1c_nonneg : 0 ≤ 1 - c k.castSucc := by
      rw [sub_nonneg, ← hcn]; exact hc_mono (Fin.le_last _)
    have hk_le : Real.sqrt (c k.succ * (1 - c k.castSucc)) ≤
        Finset.univ.sup' hne_fin fun j : Fin n ↦ Real.sqrt (c j.succ * (1 - c j.castSucc)) :=
      Finset.le_sup' (fun j : Fin n ↦ Real.sqrt (c j.succ * (1 - c j.castSucc)))
        (Finset.mem_univ k)
    have hsqrt_lt : Real.sqrt (c k.succ * (1 - c k.castSucc)) < (2 * cos θ)⁻¹ :=
      lt_of_le_of_lt hk_le hlt
    have hsq : Real.sqrt (c k.succ * (1 - c k.castSucc)) ^ 2 < ((2 * cos θ)⁻¹) ^ 2 :=
      sq_lt_sq' (by linarith [sqrt_nonneg (c k.succ * (1 - c k.castSucc))]) hsqrt_lt
    rw [sq_sqrt (mul_nonneg hc_nonneg h1c_nonneg), ← hx_prod k] at hsq
    exact hsq
  have hcle : ∀ k : Fin (n + 1), c k ≤ x k := by
    intro k
    induction k using Fin.induction with
    | zero => rw [hc0, hx0]
    | succ k ih =>
      have h1x_le : 1 - x k.castSucc ≤ 1 - c k.castSucc := sub_le_sub_left ih 1
      have hc_nonneg : 0 ≤ c k.succ := by rw [← hc0]; exact hc_mono (Fin.zero_le _)
      have hprod_lt : c k.succ * (1 - x k.castSucc) < x k.succ * (1 - x k.castSucc) :=
        (mul_le_mul_of_nonneg_left h1x_le hc_nonneg).trans_lt (hlt_sq k)
      exact (lt_of_mul_lt_mul_right hprod_lt (hx_one_sub_pos k).le).le
  let k_last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hk_last_succ : k_last.succ = Fin.last n := by
    ext; simp [k_last]; omega
  have h1x_le : 1 - x k_last.castSucc ≤ 1 - c k_last.castSucc :=
    sub_le_sub_left (hcle k_last.castSucc) 1
  have hc_nonneg : 0 ≤ c k_last.succ := by rw [← hc0]; exact hc_mono (Fin.zero_le _)
  have hprod_lt : c k_last.succ * (1 - x k_last.castSucc) <
      x k_last.succ * (1 - x k_last.castSucc) :=
    (mul_le_mul_of_nonneg_left h1x_le hc_nonneg).trans_lt (hlt_sq k_last)
  have hstrict : c (Fin.last n) < x (Fin.last n) := by
    rw [← hk_last_succ]
    exact lt_of_mul_lt_mul_right hprod_lt (hx_one_sub_pos k_last).le
  rw [hcn, hxlast] at hstrict
  exact lt_irrefl 1 hstrict

end ScalarMinimax

/-! ### 5. MacDonald's 1995 Rank-One Projection Distance Formula -/

section MacDonaldFormula

open Matrix

/-- **MacDonald's theorem** (1995): for every `0 < n` and every rank-one orthogonal projection
`Q ∈ rankProjSet n 1`, the Euclidean operator-norm distance from `Q` to nilpotent matrices equals
`(2 * Real.cos (Real.pi / (n + 2)))⁻¹`. -/
theorem nilpotentDist_of_mem_rankProjSet_one {n : ℕ} (hn : 0 < n)
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q ∈ rankProjSet n 1) :
    nilpotentDist Q = (2 * Real.cos (Real.pi / (n + 2)))⁻¹ := by
  rw [nilpotentDist_of_mem_rankProjSet_one_eq_sInf hn hQ,
    sInf_sqrt_mul_one_sub_eq_inv_two_mul_cos hn]

end MacDonaldFormula

end Papers.arxiv_2307_04463
