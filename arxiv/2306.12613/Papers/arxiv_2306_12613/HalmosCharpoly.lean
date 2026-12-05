module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kate Howell, Rongwei Yang, "The
   characteristic polynomial of projections", arXiv:2306.12613,
   https://arxiv.org/abs/2306.12613, DOI: https://doi.org/10.1016/j.laa.2023.10.003. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12613.HalmosBlock

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Characteristic Polynomial Factorization of Two Projections via Halmos's Normal Form

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of the characteristic
polynomial factorization (`Equations (3.2)–(3.3)`, `Theorem 3.8`), quadratic irreducibility, and
the referee's unique-factorization proof of `Theorem 3.4` in Section 3.2 of Kate Howell and
Rongwei Yang, *The Characteristic Polynomial of Projections*
(`main.tex`, lines 278–328).

## Main declarations

* `halmosQuadratic`, `jointCharpoly_halmosCommutingBlock`, `jointCharpoly_halmosGenericBlock`,
  `jointCharpoly_halmosBlock`, `jointCharpoly_two_projections_eq_of_halmos`,
  `exists_halmos_decomposition_and_jointCharpoly_eq`, `jointCharpoly_two_projections_eq`,
  `areUnitarilySimilarFamily_pair_of_jointCharpoly_eq_via_halmos`,
  `irreducible_halmosQuadratic`

## Source correspondence

Coverage of `main.tex` Section 3.2 (`lines 278–328`):
* Equations (3.2)–(3.3) (`\label{P1Q1}`, `\label{generic}`, `lines 278–316`) & Theorem 3.8
  (`\label{CPP}`, `lines 317–324`): `jointCharpoly_halmosCommutingBlock`,
  `jointCharpoly_halmosGenericBlock`, `jointCharpoly_halmosBlock`,
  `jointCharpoly_two_projections_eq_of_halmos`,
  `exists_halmos_decomposition_and_jointCharpoly_eq`, `jointCharpoly_two_projections_eq`.
* Referee's alternative proof of Theorem 3.4 (`lines 325–326`):
  `areUnitarilySimilarFamily_pair_of_jointCharpoly_eq_via_halmos`.
* Quadratic irreducibility (`line 327`): `irreducible_halmosQuadratic`.

## Formalization notes

* **Equation (3.2)** (`line 303`) & **Theorem 3.8** (`line 321`): The third linear factor is
  printed as $(z + z_2)^{k_3}$, a minor typographic slip for $(z_0 + z_2)^{k_3}$.
-/

@[expose] public section

namespace Papers.arxiv_2306_12613

open Matrix
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate InnerProductSpace

/-! ### 3. Characteristic polynomial factorization (Equations (3.2)–(3.3), Theorem 3.8) -/

section CharacteristicPolynomialFormula

/-- The quadratic factor $z_0^2 + z_0(z_1 + z_2) + x z_1 z_2$ in
`MvPolynomial (Option (Fin 2)) R`. -/
noncomputable def halmosQuadratic {R : Type*} [CommRing R] (x : R) :
    MvPolynomial (Option (Fin 2)) R :=
  MvPolynomial.X none ^ 2 +
    MvPolynomial.X none * (MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) +
    MvPolynomial.X (some 0) * MvPolynomial.X (some 1) * MvPolynomial.C x

theorem halmosQuadratic_def {R : Type*} [CommRing R] (x : R) :
    halmosQuadratic x =
      MvPolynomial.X none ^ 2 +
        MvPolynomial.X none * (MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) +
        MvPolynomial.X (some 0) * MvPolynomial.X (some 1) * MvPolynomial.C x := rfl

private lemma jointCharpoly_pair_diagonal {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (a b : R) :
    jointCharpoly ![(diagonal fun _ : n ↦ a), (diagonal fun _ : n ↦ b)] =
      (MvPolynomial.X none + MvPolynomial.C a * MvPolynomial.X (some 0) +
        MvPolynomial.C b * MvPolynomial.X (some 1)) ^ Fintype.card n := by
  have hp : linearPencil ![(diagonal fun _ : n ↦ a), (diagonal fun _ : n ↦ b)] =
      diagonal fun _ : n ↦
        MvPolynomial.X none + MvPolynomial.C a * MvPolynomial.X (some 0) +
          MvPolynomial.C b * MvPolynomial.X (some 1) := by
    ext i j : 1; by_cases hij : i = j
    · subst hij
      simp only [linearPencil_apply, reduceIte, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, diagonal_apply_eq]; ring
    · simp [linearPencil_apply, hij, Fin.sum_univ_two]
  rw [jointCharpoly_def, hp, det_diagonal, Finset.prod_const, Finset.card_univ]

/-- **Equation (3.2)**: multivariable characteristic polynomial of the commuting four-block part. -/
theorem jointCharpoly_halmosCommutingBlock (k₁ k₂ k₃ k₄ : ℕ) :
    jointCharpoly ![halmosCommutingBlockP k₁ k₂ k₃ k₄, halmosCommutingBlockQ k₁ k₂ k₃ k₄] =
      (MvPolynomial.X none) ^ k₁ *
        (MvPolynomial.X none + MvPolynomial.X (some 0)) ^ k₂ *
        (MvPolynomial.X none + MvPolynomial.X (some 1)) ^ k₃ *
        (MvPolynomial.X none + MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) ^ k₄ := by
  have hsplit : ![halmosCommutingBlockP k₁ k₂ k₃ k₄, halmosCommutingBlockQ k₁ k₂ k₃ k₄] =
      fun i ↦ fromBlocks (![(0 : Matrix (Fin k₁) (Fin k₁) ℂ), 0] i) 0 0
        (fromBlocks (![(1 : Matrix (Fin k₂) (Fin k₂) ℂ), 0] i) 0 0
          (fromBlocks (![(0 : Matrix (Fin k₃) (Fin k₃) ℂ), 1] i) 0 0
            (![(1 : Matrix (Fin k₄) (Fin k₄) ℂ), 1] i))) := by
    funext i; fin_cases i <;> rfl
  rw [hsplit, jointCharpoly_fromBlocks_zero, jointCharpoly_fromBlocks_zero,
    jointCharpoly_fromBlocks_zero]
  have hd00 : ![(0 : Matrix (Fin k₁) (Fin k₁) ℂ), 0] =
      ![(diagonal fun _ : Fin k₁ ↦ (0 : ℂ)), (diagonal fun _ : Fin k₁ ↦ (0 : ℂ))] := by
    funext i; fin_cases i <;> simp
  have hd10 : ![(1 : Matrix (Fin k₂) (Fin k₂) ℂ), 0] =
      ![(diagonal fun _ : Fin k₂ ↦ (1 : ℂ)), (diagonal fun _ : Fin k₂ ↦ (0 : ℂ))] := by
    funext i; fin_cases i <;> simp [diagonal_one]
  have hd01 : ![(0 : Matrix (Fin k₃) (Fin k₃) ℂ), 1] =
      ![(diagonal fun _ : Fin k₃ ↦ (0 : ℂ)), (diagonal fun _ : Fin k₃ ↦ (1 : ℂ))] := by
    funext i; fin_cases i <;> simp [diagonal_one]
  have hd11 : ![(1 : Matrix (Fin k₄) (Fin k₄) ℂ), 1] =
      ![(diagonal fun _ : Fin k₄ ↦ (1 : ℂ)), (diagonal fun _ : Fin k₄ ↦ (1 : ℂ))] := by
    funext i; fin_cases i <;> simp [diagonal_one]
  rw [hd00, hd10, hd01, hd11,
    jointCharpoly_pair_diagonal, jointCharpoly_pair_diagonal,
    jointCharpoly_pair_diagonal, jointCharpoly_pair_diagonal]
  simp only [Fintype.card_fin, map_zero, map_one, zero_mul, one_mul, add_zero]; ring

private lemma det_fromBlocks_diagonal {R : Type*} [CommRing R] :
    ∀ {r : ℕ} (a b d : Fin r → R),
      (fromBlocks (diagonal a) (diagonal b) (diagonal b) (diagonal d)).det =
        ∏ i : Fin r, (a i * d i - b i * b i)
  | 0, a, b, d => by simp
  | r + 1, a, b, d => by
    let e : (Fin 1 ⊕ Fin 1) ⊕ (Fin r ⊕ Fin r) ≃ Fin (r + 1) ⊕ Fin (r + 1) :=
      { toFun
          | Sum.inl (Sum.inl _) => Sum.inl 0
          | Sum.inl (Sum.inr _) => Sum.inr 0
          | Sum.inr (Sum.inl i) => Sum.inl i.succ
          | Sum.inr (Sum.inr i) => Sum.inr i.succ
        invFun
          | Sum.inl i => Fin.cases (Sum.inl (Sum.inl 0)) (fun j ↦ Sum.inr (Sum.inl j)) i
          | Sum.inr i => Fin.cases (Sum.inl (Sum.inr 0)) (fun j ↦ Sum.inr (Sum.inr j)) i
        left_inv := fun x ↦ by
          rcases x with (i | i) | (i | i) <;> [fin_cases i; fin_cases i; skip; skip] <;> rfl
        right_inv := fun x ↦ by
          rcases x with i | i
          · refine Fin.cases rfl (fun _ ↦ rfl) i
          · refine Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← Matrix.det_reindex_self e.symm
      (fromBlocks (diagonal a) (diagonal b) (diagonal b) (diagonal d))]
    have hmat :
        (fromBlocks (diagonal a) (diagonal b) (diagonal b) (diagonal d)).reindex e.symm e.symm =
        fromBlocks ((Matrix.of ![![a 0, b 0], ![b 0, d 0]]).reindex
          finSumFinEquiv.symm finSumFinEquiv.symm) 0 0
          (fromBlocks (diagonal fun i : Fin r ↦ a i.succ) (diagonal fun i : Fin r ↦ b i.succ)
            (diagonal fun i : Fin r ↦ b i.succ) (diagonal fun i : Fin r ↦ d i.succ)) := by
      ext ((i | i) | (i | i)) ((j | j) | (j | j)) : 1 <;>
        (try fin_cases i) <;> (try fin_cases j) <;>
        simp [e, diagonal_apply, Fin.succ_ne_zero, Fin.succ_inj,
          Ne.symm (Fin.succ_ne_zero _), finSumFinEquiv]
    rw [hmat, det_fromBlocks_zero₂₁, Matrix.det_reindex_self, det_fin_two,
      det_fromBlocks_diagonal (fun i ↦ a i.succ) (fun i ↦ b i.succ) (fun i ↦ d i.succ),
      Fin.prod_univ_succ]
    simp

private lemma jointCharpoly_halmosGenericBlock_diagonal {r : ℕ} {lam : Fin r → ℝ}
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∀ i, lam i ≤ 1) :
    jointCharpoly ![halmosGenericBlockP r,
      halmosGenericBlockQ (diagonal fun i : Fin r ↦ (lam i : ℂ))] =
      ∏ i : Fin r, halmosQuadratic ((1 - lam i : ℝ) : ℂ) := by
  let H : Matrix (Fin r) (Fin r) ℂ := diagonal fun i : Fin r ↦ (lam i : ℂ)
  have h1H : 1 - H = diagonal fun i : Fin r ↦ ((1 - lam i : ℝ) : ℂ) := by
    ext i j : 1; by_cases hij : i = j <;> simp [H, hij]
  have hsqrt : CFC.sqrt (H * (1 - H)) =
      diagonal fun i : Fin r ↦ (Real.sqrt (lam i * (1 - lam i)) : ℂ) := by
    have hprod : H * (1 - H) = diagonal fun i : Fin r ↦ ((lam i * (1 - lam i) : ℝ) : ℂ) := by
      rw [h1H]; ext i j : 1; by_cases hij : i = j <;> simp [H, hij]
    let S : Matrix (Fin r) (Fin r) ℂ :=
      diagonal fun i : Fin r ↦ (Real.sqrt (lam i * (1 - lam i)) : ℂ)
    have hprod_psd : (H * (1 - H)).PosSemidef := by
      rw [hprod, posSemidef_diagonal_iff]; intro i
      exact RCLike.ofReal_nonneg.mpr (mul_nonneg (hlam0 i) (sub_nonneg.mpr (hlam1 i)))
    have hS_psd : S.PosSemidef := by
      rw [posSemidef_diagonal_iff]; intro i
      exact RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg _)
    have hSS : S * S = H * (1 - H) := by
      rw [hprod]; ext i j : 1; by_cases hij : i = j
      · subst hij
        simp only [S, Matrix.mul_apply]
        rw [Finset.sum_eq_single i]
        · simp only [diagonal_apply_eq]
          norm_cast
          exact Real.mul_self_sqrt (mul_nonneg (hlam0 i) (sub_nonneg.mpr (hlam1 i)))
        · intro k _ hk; simp [Ne.symm hk]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp [S, hij]
    have hS_eq : CFC.sqrt (H * (1 - H)) = S :=
      (CFC.sqrt_eq_iff (H * (1 - H)) S hprod_psd.nonneg hS_psd.nonneg).mpr hSS
    exact hS_eq
  let R := MvPolynomial (Option (Fin 2)) ℂ
  let a : Fin r → R := fun i ↦
    MvPolynomial.X none + MvPolynomial.X (some 0) +
      MvPolynomial.X (some 1) * MvPolynomial.C (lam i : ℂ)
  let b : Fin r → R := fun i ↦
    MvPolynomial.X (some 1) * MvPolynomial.C (Real.sqrt (lam i * (1 - lam i)) : ℂ)
  let d : Fin r → R := fun i ↦
    MvPolynomial.X none + MvPolynomial.X (some 1) * MvPolynomial.C ((1 - lam i : ℝ) : ℂ)
  have hp : linearPencil ![halmosGenericBlockP r, halmosGenericBlockQ H] =
      fromBlocks (diagonal a) (diagonal b) (diagonal b) (diagonal d) := by
    ext (i | i) (j | j) : 1
    · by_cases hij : i = j
      · subst hij
        simp only [linearPencil_apply, reduceIte, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, halmosGenericBlockP_def, halmosGenericBlockQ_def,
          fromBlocks_apply₁₁, Matrix.one_apply_eq, map_one, mul_one, H, diagonal_apply_eq, a]; ring
      · simp [linearPencil_apply, hij, Fin.sum_univ_two, halmosGenericBlockP_def,
          halmosGenericBlockQ_def, H, a]
    · by_cases hij : i = j
      · subst hij; simp [linearPencil_apply, Fin.sum_univ_two, halmosGenericBlockP_def,
          halmosGenericBlockQ_def, hsqrt, b]
      · simp [linearPencil_apply, hij, Fin.sum_univ_two, halmosGenericBlockP_def,
          halmosGenericBlockQ_def, hsqrt, b]
    · by_cases hij : i = j
      · subst hij; simp [linearPencil_apply, Fin.sum_univ_two, halmosGenericBlockP_def,
          halmosGenericBlockQ_def, hsqrt, b]
      · simp [linearPencil_apply, hij, Fin.sum_univ_two, halmosGenericBlockP_def,
          halmosGenericBlockQ_def, hsqrt, b]
    · by_cases hij : i = j
      · subst hij
        simp only [linearPencil_apply, reduceIte, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, halmosGenericBlockP_def, halmosGenericBlockQ_def,
          fromBlocks_apply₂₂, Matrix.zero_apply, map_zero, mul_zero,
          h1H, diagonal_apply_eq, d]; ring
      · simp [linearPencil_apply, hij, Fin.sum_univ_two, halmosGenericBlockP_def,
          halmosGenericBlockQ_def, h1H, d]
  rw [jointCharpoly_def, hp, det_fromBlocks_diagonal]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsq : (MvPolynomial.C (Real.sqrt (lam i * (1 - lam i)) : ℂ) : R) *
      (MvPolynomial.C (Real.sqrt (lam i * (1 - lam i)) : ℂ) : R) =
      (MvPolynomial.C ((lam i * (1 - lam i) : ℝ) : ℂ) : R) := by
    rw [← map_mul]; congr 1; norm_cast
    exact Real.mul_self_sqrt (mul_nonneg (hlam0 i) (sub_nonneg.mpr (hlam1 i)))
  have hsubC : (MvPolynomial.C ((1 - lam i : ℝ) : ℂ) : R) =
      1 - (MvPolynomial.C (lam i : ℂ) : R) := by
    push_cast; rw [map_sub, map_one]
  have hmulC : (MvPolynomial.C ((lam i * (1 - lam i) : ℝ) : ℂ) : R) =
      (MvPolynomial.C (lam i : ℂ) : R) * (MvPolynomial.C ((1 - lam i : ℝ) : ℂ) : R) := by
    push_cast; rw [map_mul, map_sub, map_one]
  dsimp only [a, b, d]
  calc
    (MvPolynomial.X none + MvPolynomial.X (some 0) +
        MvPolynomial.X (some 1) * MvPolynomial.C (lam i : ℂ)) *
        (MvPolynomial.X none + MvPolynomial.X (some 1) * MvPolynomial.C ((1 - lam i : ℝ) : ℂ)) -
        MvPolynomial.X (some 1) * MvPolynomial.C (Real.sqrt (lam i * (1 - lam i)) : ℂ) *
          (MvPolynomial.X (some 1) * MvPolynomial.C (Real.sqrt (lam i * (1 - lam i)) : ℂ))
      = (MvPolynomial.X none + MvPolynomial.X (some 0) +
          MvPolynomial.X (some 1) * MvPolynomial.C (lam i : ℂ)) *
          (MvPolynomial.X none + MvPolynomial.X (some 1) * (1 - MvPolynomial.C (lam i : ℂ))) -
          MvPolynomial.X (some 1) * MvPolynomial.X (some 1) *
            (MvPolynomial.C (lam i : ℂ) * (1 - MvPolynomial.C (lam i : ℂ))) := by
        rw [mul_mul_mul_comm, hsq, hmulC, hsubC]
    _ = halmosQuadratic ((1 - lam i : ℝ) : ℂ) := by rw [halmosQuadratic_def, hsubC]; ring

/-- **Equation (3.3)**: For any positive-definite contraction `H : Matrix (Fin r) (Fin r) ℂ`,
`jointCharpoly ![halmosGenericBlockP r, halmosGenericBlockQ H]` equals
$\prod_{i : \mathrm{Fin}\,r} (z_0^2 + z_0(z_1 + z_2) + z_1 z_2 \mu_i)$, where
$\mu_i = \mathrm{eigenvalues}(I - H)_i \in (0, 1)$. -/
theorem jointCharpoly_halmosGenericBlock {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.PosDef) (h1H : (1 - H).PosDef) :
    (∀ i : Fin r, h1H.isHermitian.eigenvalues i ∈ Set.Ioo (0 : ℝ) 1) ∧
    jointCharpoly ![halmosGenericBlockP r, halmosGenericBlockQ H] =
      ∏ i : Fin r, halmosQuadratic (h1H.isHermitian.eigenvalues i : ℂ) := by
  let mu := h1H.isHermitian.eigenvalues
  let V : Matrix (Fin r) (Fin r) ℂ :=
    (h1H.isHermitian.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
  have hV_mem : V ∈ unitaryGroup (Fin r) ℂ := h1H.isHermitian.eigenvectorUnitary.2
  have hVV : V * Vᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hV_mem
  have hV_conj_1H : V * diagonal (fun i : Fin r ↦ (mu i : ℂ)) * Vᴴ = 1 - H := by
    simpa [V, mu, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using h1H.isHermitian.spectral_theorem.symm
  have hV_conj_H : V * diagonal (fun i : Fin r ↦ ((1 - mu i : ℝ) : ℂ)) * Vᴴ = H := by
    have h1 : V * (1 : Matrix (Fin r) (Fin r) ℂ) * Vᴴ = 1 := by rw [Matrix.mul_one]; exact hVV
    have hdiag : diagonal (fun i : Fin r ↦ ((1 - mu i : ℝ) : ℂ)) =
        1 - diagonal (fun i : Fin r ↦ (mu i : ℂ)) := by
      ext i j : 1; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, h1, hV_conj_1H, sub_sub_cancel]
  have hmu_ioo : ∀ i, mu i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i; refine ⟨h1H.eigenvalues_pos i, ?_⟩
    have h1mu : (diagonal (fun j : Fin r ↦ ((1 - mu j : ℝ) : ℂ))).PosDef := by
      have hV_unit : IsUnit V := isUnit_iff_exists_inv.mpr ⟨Vᴴ, hVV⟩
      rw [← IsUnit.posDef_star_right_conjugate_iff hV_unit]
      have hconj : V * diagonal (fun j : Fin r ↦ ((1 - mu j : ℝ) : ℂ)) * star V = H := by
        simpa [Matrix.star_eq_conjTranspose] using hV_conj_H
      rwa [hconj]
    have hpos := (posDef_diagonal_iff.mp h1mu) i
    have hpos' : (0 : ℝ) < 1 - mu i := by exact_mod_cast hpos
    exact sub_pos.mp hpos'
  let Dlam : Matrix (Fin r) (Fin r) ℂ := diagonal (fun i : Fin r ↦ ((1 - mu i : ℝ) : ℂ))
  have h1D : 1 - Dlam = diagonal (fun i : Fin r ↦ (mu i : ℂ)) := by
    ext i j : 1; by_cases hij : i = j <;> simp [Dlam, hij]
  have hsqrt_conj : V * CFC.sqrt (Dlam * (1 - Dlam)) * Vᴴ = CFC.sqrt (H * (1 - H)) := by
    have hprodD : Dlam * (1 - Dlam) =
        diagonal (fun i : Fin r ↦ (((1 - mu i) * mu i : ℝ) : ℂ)) := by
      rw [h1D]; ext i j : 1; by_cases hij : i = j <;> simp [Dlam, hij]
    have hprodD_psd : (Dlam * (1 - Dlam)).PosSemidef := by
      rw [hprodD, posSemidef_diagonal_iff]; intro i
      exact RCLike.ofReal_nonneg.mpr (mul_nonneg (sub_nonneg.mpr (hmu_ioo i).2.le) (hmu_ioo i).1.le)
    let S : Matrix (Fin r) (Fin r) ℂ := V * CFC.sqrt (Dlam * (1 - Dlam)) * Vᴴ
    have hS_psd : S.PosSemidef := by
      simpa [S, Matrix.star_eq_conjTranspose] using
        (CFC.sqrt_nonneg (Dlam * (1 - Dlam))).posSemidef.mul_mul_conjTranspose_same V
    have hVstar : Vᴴ * V = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hV_mem
    have hH1_psd : (H * (1 - H)).PosSemidef := by
      have hprod_conj : H * (1 - H) = V * (Dlam * (1 - Dlam)) * Vᴴ := by
        calc H * (1 - H) = (V * Dlam * Vᴴ) * (V * (1 - Dlam) * Vᴴ) := by
              rw [hV_conj_H, h1D, hV_conj_1H]
          _ = V * (Dlam * (Vᴴ * V) * (1 - Dlam)) * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = V * (Dlam * (1 - Dlam)) * Vᴴ := by rw [hVstar, Matrix.mul_one]
      rw [hprod_conj]
      simpa [Matrix.star_eq_conjTranspose] using hprodD_psd.mul_mul_conjTranspose_same V
    have hS2 : S * S = H * (1 - H) := by
      calc S * S = V * (CFC.sqrt (Dlam * (1 - Dlam)) * (Vᴴ * V) *
            CFC.sqrt (Dlam * (1 - Dlam))) * Vᴴ := by simp only [S, Matrix.mul_assoc]
        _ = V * (Dlam * (1 - Dlam)) * Vᴴ := by
            rw [hVstar, Matrix.mul_one, CFC.sqrt_mul_sqrt_self _ hprodD_psd.nonneg]
        _ = (V * Dlam * Vᴴ) * (V * (1 - Dlam) * Vᴴ) := by
            simp only [Matrix.mul_assoc]; congr 2; rw [← Matrix.mul_assoc, hVstar, Matrix.one_mul]
        _ = H * (1 - H) := by rw [hV_conj_H, h1D, hV_conj_1H]
    exact ((CFC.sqrt_eq_iff (H * (1 - H)) S hH1_psd.nonneg hS_psd.nonneg).mpr hS2).symm
  let W : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ := fromBlocks V 0 0 V
  have hW_mem : W ∈ unitaryGroup (Fin r ⊕ Fin r) ℂ := by
    rw [mem_unitaryGroup_iff]
    have hVV' : V * star V = 1 := Unitary.mul_star_self_of_mem hV_mem
    have hWstar' : star W = fromBlocks (star V) 0 0 (star V) := by
      simp [W, star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose]
    rw [hWstar', Matrix.fromBlocks_multiply]
    simp [hVV', fromBlocks_one]
  have hsim : AreUnitarilySimilarFamily ![halmosGenericBlockP r, halmosGenericBlockQ Dlam]
      ![halmosGenericBlockP r, halmosGenericBlockQ H] := by
    rw [areUnitarilySimilarFamily_def]
    refine ⟨W, hW_mem, fun i ↦ ?_⟩
    have hWstar : Wᴴ = fromBlocks Vᴴ 0 0 Vᴴ := by simp [W, Matrix.fromBlocks_conjTranspose]
    refine Fin.cases ?_ ?_ i
    · simp [W, hWstar, halmosGenericBlockP_def, Matrix.fromBlocks_multiply, hVV]
    · intro j; obtain rfl := Subsingleton.elim j 0
      simp only [Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        halmosGenericBlockQ_def]
      simp only [W, hWstar, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add]
      rw [hsqrt_conj, h1D, hV_conj_1H]
      dsimp only [Dlam]
      rw [hV_conj_H]
  have hQ_eq := jointCharpoly_eq_of_areUnitarilySimilarFamily hsim
  have hdiag_eq := jointCharpoly_halmosGenericBlock_diagonal
    (fun i ↦ sub_nonneg.mpr (hmu_ioo i).2.le) (fun i ↦ sub_le_self 1 (hmu_ioo i).1.le)
  simp only [sub_sub_cancel] at hdiag_eq
  exact ⟨hmu_ioo, hQ_eq.symm.trans hdiag_eq⟩

/-- Multivariable characteristic polynomial of the full Halmos block normal form
`(halmosBlockP k₁ k₂ k₃ k₄ r, halmosBlockQ k₁ k₂ k₃ k₄ H)` for `0 < H < I`. -/
theorem jointCharpoly_halmosBlock {k₁ k₂ k₃ k₄ r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.PosDef) (h1H : (1 - H).PosDef) :
    jointCharpoly ![halmosBlockP k₁ k₂ k₃ k₄ r, halmosBlockQ k₁ k₂ k₃ k₄ H] =
      (MvPolynomial.X none) ^ k₁ *
        (MvPolynomial.X none + MvPolynomial.X (some 0)) ^ k₂ *
        (MvPolynomial.X none + MvPolynomial.X (some 1)) ^ k₃ *
        (MvPolynomial.X none + MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) ^ k₄ *
        ∏ i : Fin r, halmosQuadratic (h1H.isHermitian.eigenvalues i : ℂ) := by
  have hsplit : ![halmosBlockP k₁ k₂ k₃ k₄ r, halmosBlockQ k₁ k₂ k₃ k₄ H] =
      fun i ↦ fromBlocks (![(0 : Matrix (Fin k₁) (Fin k₁) ℂ), 0] i) 0 0
        (fromBlocks (![(1 : Matrix (Fin k₂) (Fin k₂) ℂ), 0] i) 0 0
          (fromBlocks (![(0 : Matrix (Fin k₃) (Fin k₃) ℂ), 1] i) 0 0
            (fromBlocks (![(1 : Matrix (Fin k₄) (Fin k₄) ℂ), 1] i) 0 0
              (![halmosGenericBlockP r, halmosGenericBlockQ H] i)))) := by
    funext i; fin_cases i <;> rfl
  rw [hsplit, jointCharpoly_fromBlocks_zero, jointCharpoly_fromBlocks_zero,
    jointCharpoly_fromBlocks_zero, jointCharpoly_fromBlocks_zero]
  have hd00 : ![(0 : Matrix (Fin k₁) (Fin k₁) ℂ), 0] =
      ![(diagonal fun _ : Fin k₁ ↦ (0 : ℂ)), (diagonal fun _ : Fin k₁ ↦ (0 : ℂ))] := by
    funext i; fin_cases i <;> simp
  have hd10 : ![(1 : Matrix (Fin k₂) (Fin k₂) ℂ), 0] =
      ![(diagonal fun _ : Fin k₂ ↦ (1 : ℂ)), (diagonal fun _ : Fin k₂ ↦ (0 : ℂ))] := by
    funext i; fin_cases i <;> simp [diagonal_one]
  have hd01 : ![(0 : Matrix (Fin k₃) (Fin k₃) ℂ), 1] =
      ![(diagonal fun _ : Fin k₃ ↦ (0 : ℂ)), (diagonal fun _ : Fin k₃ ↦ (1 : ℂ))] := by
    funext i; fin_cases i <;> simp [diagonal_one]
  have hd11 : ![(1 : Matrix (Fin k₄) (Fin k₄) ℂ), 1] =
      ![(diagonal fun _ : Fin k₄ ↦ (1 : ℂ)), (diagonal fun _ : Fin k₄ ↦ (1 : ℂ))] := by
    funext i; fin_cases i <;> simp [diagonal_one]
  rw [hd00, hd10, hd01, hd11,
    jointCharpoly_pair_diagonal, jointCharpoly_pair_diagonal,
    jointCharpoly_pair_diagonal, jointCharpoly_pair_diagonal,
    (jointCharpoly_halmosGenericBlock hH h1H).2]
  simp only [Fintype.card_fin, map_zero, map_one, zero_mul, one_mul, add_zero]; ring

/-- **Theorem 3.8 (`\label{CPP}`, explicit Halmos-block form)**: Given any simultaneous unitary
conjugation of `(P, Q)` to `(halmosBlockP ..., halmosBlockQ ... H)` with `0 < H < I`,
`jointCharpoly ![P, Q]` factors with quadratic parameters given directly by the eigenvalues of
`I - H`. -/
theorem jointCharpoly_two_projections_eq_of_halmos {m : Type*} [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℂ}
    {H : Matrix (Fin (halmosDimGeneric P Q)) (Fin (halmosDimGeneric P Q)) ℂ}
    {e : (Fin (halmosDim00 P Q) ⊕ Fin (halmosDim10 P Q) ⊕ Fin (halmosDim01 P Q) ⊕
      Fin (halmosDim11 P Q) ⊕ (Fin (halmosDimGeneric P Q) ⊕ Fin (halmosDimGeneric P Q))) ≃ m}
    {U : Matrix m m ℂ}
    (hH : H.PosDef) (h1H : (1 - H).PosDef) (hU : U ∈ unitaryGroup m ℂ)
    (hP_conj : U * P * Uᴴ = (halmosBlockP (halmosDim00 P Q) (halmosDim10 P Q) (halmosDim01 P Q)
      (halmosDim11 P Q) (halmosDimGeneric P Q)).reindex e e)
    (hQ_conj : U * Q * Uᴴ = (halmosBlockQ (halmosDim00 P Q) (halmosDim10 P Q) (halmosDim01 P Q)
      (halmosDim11 P Q) H).reindex e e) :
    (∀ i, h1H.isHermitian.eigenvalues i ∈ Set.Ioo (0 : ℝ) 1) ∧
      jointCharpoly ![P, Q] =
        (MvPolynomial.X none) ^ halmosDim00 P Q *
          (MvPolynomial.X none + MvPolynomial.X (some 0)) ^ halmosDim10 P Q *
          (MvPolynomial.X none + MvPolynomial.X (some 1)) ^ halmosDim01 P Q *
          (MvPolynomial.X none + MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) ^
            halmosDim11 P Q *
          ∏ i : Fin (halmosDimGeneric P Q),
            halmosQuadratic (h1H.isHermitian.eigenvalues i : ℂ) := by
  obtain ⟨hmu_ioo, _⟩ := jointCharpoly_halmosGenericBlock hH h1H
  refine ⟨hmu_ioo, ?_⟩
  have hsim : AreUnitarilySimilarFamily ![P, Q]
      ![(halmosBlockP (halmosDim00 P Q) (halmosDim10 P Q) (halmosDim01 P Q)
          (halmosDim11 P Q) (halmosDimGeneric P Q)).reindex e e,
        (halmosBlockQ (halmosDim00 P Q) (halmosDim10 P Q) (halmosDim01 P Q)
          (halmosDim11 P Q) H).reindex e e] := by
    rw [areUnitarilySimilarFamily_def]
    exact ⟨U, hU, fun i ↦ by fin_cases i <;> assumption⟩
  rw [jointCharpoly_eq_of_areUnitarilySimilarFamily hsim]
  have hre : ![(halmosBlockP (halmosDim00 P Q) (halmosDim10 P Q) (halmosDim01 P Q)
        (halmosDim11 P Q) (halmosDimGeneric P Q)).reindex e e,
      (halmosBlockQ (halmosDim00 P Q) (halmosDim10 P Q) (halmosDim01 P Q)
        (halmosDim11 P Q) H).reindex e e] =
      fun i ↦ (![halmosBlockP (halmosDim00 P Q) (halmosDim10 P Q) (halmosDim01 P Q)
        (halmosDim11 P Q) (halmosDimGeneric P Q),
        halmosBlockQ (halmosDim00 P Q) (halmosDim10 P Q) (halmosDim01 P Q)
          (halmosDim11 P Q) H] i).reindex e e := by
    funext i; fin_cases i <;> rfl
  rw [hre, jointCharpoly_reindex, jointCharpoly_halmosBlock hH h1H]

/-- **Theorem 3.7 + Theorem 3.8 (`\label{CPP}`)**: Simultaneous existence of the Halmos unitary
block decomposition `(H, e, U)` with `0 < H < I` and the characteristic polynomial factorization
of `![P, Q]` whose quadratic parameters are the eigenvalues of `I - H`. -/
theorem exists_halmos_decomposition_and_jointCharpoly_eq {m : Type*} [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ∃ (H : Matrix (Fin (halmosDimGeneric P Q)) (Fin (halmosDimGeneric P Q)) ℂ)
      (e : (Fin (halmosDim00 P Q) ⊕ Fin (halmosDim10 P Q) ⊕ Fin (halmosDim01 P Q) ⊕
        Fin (halmosDim11 P Q) ⊕ (Fin (halmosDimGeneric P Q) ⊕ Fin (halmosDimGeneric P Q))) ≃ m)
      (U : Matrix m m ℂ)
      (h1H : (1 - H).PosDef),
      H.PosDef ∧
      U ∈ unitaryGroup m ℂ ∧
      U * P * Uᴴ = (halmosBlockP (halmosDim00 P Q) (halmosDim10 P Q) (halmosDim01 P Q)
        (halmosDim11 P Q) (halmosDimGeneric P Q)).reindex e e ∧
      U * Q * Uᴴ = (halmosBlockQ (halmosDim00 P Q) (halmosDim10 P Q) (halmosDim01 P Q)
        (halmosDim11 P Q) H).reindex e e ∧
      (∀ i, h1H.isHermitian.eigenvalues i ∈ Set.Ioo (0 : ℝ) 1) ∧
      jointCharpoly ![P, Q] =
        (MvPolynomial.X none) ^ halmosDim00 P Q *
          (MvPolynomial.X none + MvPolynomial.X (some 0)) ^ halmosDim10 P Q *
          (MvPolynomial.X none + MvPolynomial.X (some 1)) ^ halmosDim01 P Q *
          (MvPolynomial.X none + MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) ^
            halmosDim11 P Q *
          ∏ i : Fin (halmosDimGeneric P Q),
            halmosQuadratic (h1H.isHermitian.eigenvalues i : ℂ) := by
  obtain ⟨H, e, U, hH, h1H, hU, hP_conj, hQ_conj⟩ :=
    halmos_two_projections_decomposition hP hQ
  obtain ⟨hmu_ioo, hcp⟩ :=
    jointCharpoly_two_projections_eq_of_halmos hH h1H hU hP_conj hQ_conj
  exact ⟨H, e, U, h1H, hH, hU, hP_conj, hQ_conj, hmu_ioo, hcp⟩

/-- **Theorem 3.8 (`\label{CPP}`)**: Multivariable characteristic polynomial factorization for
any two orthogonal projection matrices `P, Q : Matrix m m ℂ`. -/
theorem jointCharpoly_two_projections_eq {m : Type*} [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ∃ mu : Fin (halmosDimGeneric P Q) → ℝ,
      (∀ i, mu i ∈ Set.Ioo (0 : ℝ) 1) ∧
      jointCharpoly ![P, Q] =
        (MvPolynomial.X none) ^ halmosDim00 P Q *
          (MvPolynomial.X none + MvPolynomial.X (some 0)) ^ halmosDim10 P Q *
          (MvPolynomial.X none + MvPolynomial.X (some 1)) ^ halmosDim01 P Q *
          (MvPolynomial.X none + MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) ^
            halmosDim11 P Q *
          ∏ i : Fin (halmosDimGeneric P Q), halmosQuadratic (mu i : ℂ) := by
  obtain ⟨_, _, _, h1H, _, _, _, _, hmu_ioo, hcp⟩ :=
    exists_halmos_decomposition_and_jointCharpoly_eq hP hQ
  exact ⟨h1H.isHermitian.eigenvalues, hmu_ioo, hcp⟩

end CharacteristicPolynomialFormula

/-! ### 4. Generic position, quadratic irreducibility, Corollary 3.9, Corollary 3.10,
and referee's completeness proof -/

section GenericPositionAndIrreducibility

/-- A pair of orthogonal projections `P, Q : Matrix m m ℂ` is in **generic position** (`line 327`)
if all four commuting subspaces $V_{11}, V_{10}, V_{01}, V_{00}$ are trivial. -/
def InGenericPosition {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) : Prop :=
  subspaceV11 P Q = ⊥ ∧ subspaceV10 P Q = ⊥ ∧ subspaceV01 P Q = ⊥ ∧ subspaceV00 P Q = ⊥

theorem inGenericPosition_def {m : Type*} [Fintype m] [DecidableEq m] (P Q : Matrix m m ℂ) :
    InGenericPosition P Q ↔
      subspaceV11 P Q = ⊥ ∧ subspaceV10 P Q = ⊥ ∧
        subspaceV01 P Q = ⊥ ∧ subspaceV00 P Q = ⊥ := Iff.rfl

theorem inGenericPosition_iff_finrank_eq_zero {m : Type*} [Fintype m] [DecidableEq m]
    (P Q : Matrix m m ℂ) :
    InGenericPosition P Q ↔
      Module.finrank ℂ (subspaceV11 P Q) = 0 ∧
        Module.finrank ℂ (subspaceV10 P Q) = 0 ∧
        Module.finrank ℂ (subspaceV01 P Q) = 0 ∧
        Module.finrank ℂ (subspaceV00 P Q) = 0 := by
  simp only [inGenericPosition_def, Submodule.finrank_eq_zero]

theorem card_eq_two_mul_finrank_subspaceM0_of_inGenericPosition {m : Type*} [Fintype m]
    [DecidableEq m] {P Q : Matrix m m ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hgen : InGenericPosition P Q) :
    Fintype.card m = 2 * Module.finrank ℂ (subspaceM0 P Q) := by
  obtain ⟨hk4, hk2, hk3, hk1⟩ := (inGenericPosition_iff_finrank_eq_zero P Q).mp hgen
  have hsum := halmos_finrank_sum_eq_card P Q
  have hr := finrank_subspaceM0_eq_finrank_subspaceM1 hP hQ; omega

private lemma totalDegree_eq_zero_of_isUnit {σ K : Type*} [Field K]
    {p : MvPolynomial σ K} (hu : IsUnit p) : p.totalDegree = 0 :=
  Nat.eq_zero_of_le_zero (by
    simpa using MvPolynomial.totalDegree_le_of_dvd_of_isDomain hu.dvd (one_ne_zero))

private lemma prime_dvd_finset_prod {R α : Type*} [CommRing R] {p : R} (hp : Prime p)
    (s : Finset α) (f : α → R) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd; exact absurd (isUnit_of_dvd_one hdvd) hp.not_isUnit
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, his, hpi⟩ := ih hps; exact ⟨i, Finset.mem_insert_of_mem his, hpi⟩

private lemma irreducible_of_totalDegree_eq_one {σ K : Type*} [Field K]
    {p : MvPolynomial σ K} (hp : p.totalDegree = 1) : Irreducible p := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  refine ⟨fun hu ↦ by have := totalDegree_eq_zero_of_isUnit hu; omega, fun {a b} hab ↦ ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp [hp0] at hab
  have hb0 : b ≠ 0 := by rintro rfl; simp [hp0] at hab
  have hdeg : a.totalDegree + b.totalDegree = 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0, ← hab, hp]
  have hunit_of_deg0 {q : MvPolynomial σ K} (hq0 : q ≠ 0)
      (hqdeg : q.totalDegree = 0) : IsUnit q := by
    have hc : q = MvPolynomial.C (q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hqdeg
    rw [hc]; exact IsUnit.map MvPolynomial.C (Ne.isUnit fun h0 ↦ hq0 (by rw [hc, h0, map_zero]))
  rcases eq_or_ne a.totalDegree 0 with ha | ha
  · exact Or.inl (hunit_of_deg0 ha0 ha)
  · exact Or.inr (hunit_of_deg0 hb0 (by omega))

private lemma totalDegree_linear_none_add {K : Type*} [Field K] (a₁ a₂ : K) :
    (MvPolynomial.X none + MvPolynomial.C a₁ * MvPolynomial.X (some 0) +
      MvPolynomial.C a₂ * MvPolynomial.X (some 1) : MvPolynomial (Option (Fin 2)) K).totalDegree =
      1 := by
  refine le_antisymm ?_ ?_
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_X none).le
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  · refine le_trans (by simp) (MvPolynomial.le_totalDegree (s := Finsupp.single none 1) ?_)
    rw [MvPolynomial.mem_support_iff]
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, Finsupp.single_eq_single_iff]

private lemma halmosQuadratic_totalDegree {K : Type*} [Field K] (x : K) :
    (halmosQuadratic x).totalDegree = 2 := by
  have h0 : (MvPolynomial.X none : MvPolynomial (Option (Fin 2)) K).totalDegree ≤ 1 := by simp
  have h1 : (MvPolynomial.X (some 0) : MvPolynomial (Option (Fin 2)) K).totalDegree ≤ 1 := by simp
  have h2 : (MvPolynomial.X (some 1) : MvPolynomial (Option (Fin 2)) K).totalDegree ≤ 1 := by simp
  refine le_antisymm ?_ ?_
  · rw [halmosQuadratic_def]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          (add_le_add h0 ((MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)))
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (add_le_add ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add h1 h2))
          (MvPolynomial.totalDegree_C x).le)
  · refine le_trans (by simp) (MvPolynomial.le_totalDegree (s := Finsupp.single none 2) ?_)
    rw [MvPolynomial.mem_support_iff, halmosQuadratic_def]
    have h2_eq : Finsupp.single (none : Option (Fin 2)) 2 =
        Finsupp.single none 1 + Finsupp.single none 1 := by
      ext y; simp [Finsupp.single_apply]; split_ifs <;> rfl
    have h1 : ((MvPolynomial.X none : MvPolynomial (Option (Fin 2)) K) ^ 2).coeff
        (Finsupp.single none 2) = 1 := by
      rw [sq, h2_eq, MvPolynomial.coeff_X_mul]; simp [MvPolynomial.coeff_X]
    have h2 : (MvPolynomial.X none *
        (MvPolynomial.X (some 0) + MvPolynomial.X (some 1) : MvPolynomial (Option (Fin 2)) K)).coeff
          (Finsupp.single none 2) = 0 := by
      rw [h2_eq, MvPolynomial.coeff_X_mul]
      have h01 : (Finsupp.single (none : Option (Fin 2)) 1) ≠ Finsupp.single (some 0) 1 :=
        fun h ↦ by have := DFunLike.congr_fun h none; simp at this
      have h02 : (Finsupp.single (none : Option (Fin 2)) 1) ≠ Finsupp.single (some 1) 1 :=
        fun h ↦ by have := DFunLike.congr_fun h none; simp at this
      simp [MvPolynomial.coeff_X, h01.symm, h02.symm]
    have h3 : (MvPolynomial.X (some 0) * MvPolynomial.X (some 1) * MvPolynomial.C x :
        MvPolynomial (Option (Fin 2)) K).coeff (Finsupp.single none 2) = 0 := by
      rw [mul_comm _ (MvPolynomial.C x), MvPolynomial.coeff_C_mul, MvPolynomial.coeff_mul,
        Finset.sum_eq_zero, mul_zero]
      intro y hy
      rw [Finset.mem_antidiagonal] at hy
      by_cases hy1 : y.1 = Finsupp.single (some 0) 1
      · exfalso
        have hsum0 := DFunLike.congr_fun hy (some 0)
        simp [hy1] at hsum0
      · simp [MvPolynomial.coeff_X, Ne.symm hy1]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [h1, h2, h3]; norm_num

private lemma totalDegree_eq_of_irreducible_dvd {σ K : Type*} [Field K]
    {p q : MvPolynomial σ K} (hp : Irreducible p) (hq : Irreducible q) (hdvd : p ∣ q) :
    p.totalDegree = q.totalDegree := by
  obtain ⟨u, rfl⟩ := hdvd
  rcases hq.isUnit_or_isUnit rfl with hpu | huu
  · exact absurd hpu hp.not_isUnit
  · rw [MvPolynomial.totalDegree_mul_of_isDomain hp.ne_zero huu.ne_zero,
      totalDegree_eq_zero_of_isUnit huu, add_zero]

private lemma eq_of_irreducible_dvd_monic_none {K : Type*} [Field K]
    {p q : MvPolynomial (Option (Fin 2)) K} (hp : Irreducible p) (hq : Irreducible q)
    (hp_eval : MvPolynomial.eval (Option.elim' (1 : K) ![0, 0]) p = 1)
    (hq_eval : MvPolynomial.eval (Option.elim' (1 : K) ![0, 0]) q = 1)
    (hdvd : p ∣ q) : p = q := by
  obtain ⟨u, rfl⟩ := hdvd
  rcases hq.isUnit_or_isUnit rfl with hpu | huu
  · exact absurd hpu hp.not_isUnit
  · have hc : u = MvPolynomial.C (u.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (totalDegree_eq_zero_of_isUnit huu)
    have hev_hq : MvPolynomial.eval (Option.elim' (1 : K) ![0, 0]) (p * u) = 1 := hq_eval
    rw [map_mul, hp_eval, one_mul, hc, MvPolynomial.eval_C] at hev_hq
    rw [hc, hev_hq, map_one, mul_one]

/-- **Irreducibility of the generic quadratic factor (`line 327`)**: over any field `K`, for any
scalar `x : K` with `x ≠ 0` and `x ≠ 1`, the polynomial
$z_0^2 + z_0(z_1 + z_2) + x z_1 z_2 \in K[z_0, z_1, z_2]$ is irreducible. -/
theorem irreducible_halmosQuadratic {K : Type*} [Field K] {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    Irreducible (halmosQuadratic x) := by
  let z₀ : MvPolynomial (Option (Fin 2)) K := MvPolynomial.X none
  let z₁ : MvPolynomial (Option (Fin 2)) K := MvPolynomial.X (some 0)
  let z₂ : MvPolynomial (Option (Fin 2)) K := MvPolynomial.X (some 1)
  have hQ_ne : halmosQuadratic x ≠ 0 := fun h ↦ by
    have hd := halmosQuadratic_totalDegree x; rw [h, MvPolynomial.totalDegree_zero] at hd; omega
  refine ⟨fun hu ↦ by
      have := totalDegree_eq_zero_of_isUnit hu; have := halmosQuadratic_totalDegree x; omega,
    fun {f g} hfg ↦ ?_⟩
  have hf0 : f ≠ 0 := by rintro rfl; simp [hQ_ne] at hfg
  have hg0 : g ≠ 0 := by rintro rfl; simp [hQ_ne] at hfg
  have hdeg_fg : f.totalDegree + g.totalDegree = 2 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hf0 hg0, ← hfg, halmosQuadratic_totalDegree]
  have hunit_of_deg0 {p : MvPolynomial (Option (Fin 2)) K} (hp0 : p ≠ 0)
      (hpdeg : p.totalDegree = 0) : IsUnit p := by
    have hc : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hpdeg
    rw [hc]; exact IsUnit.map MvPolynomial.C (Ne.isUnit fun h0 ↦ hp0 (by rw [hc, h0, map_zero]))
  rcases eq_or_ne f.totalDegree 0 with hfdeg | hfdeg
  · exact Or.inl (hunit_of_deg0 hf0 hfdeg)
  rcases eq_or_ne g.totalDegree 0 with hgdeg | hgdeg
  · exact Or.inr (hunit_of_deg0 hg0 hgdeg)
  exfalso
  have hf1 : f.totalDegree = 1 := by omega
  have hg1 : g.totalDegree = 1 := by omega
  have hne01 : (Finsupp.single none 1 : Option (Fin 2) →₀ ℕ) ≠ Finsupp.single (some 0) 1 := by
    intro h; have := DFunLike.congr_fun h none; simp at this
  have hne02 : (Finsupp.single none 1 : Option (Fin 2) →₀ ℕ) ≠ Finsupp.single (some 1) 1 := by
    intro h; have := DFunLike.congr_fun h none; simp at this
  have hne12 : (Finsupp.single (some 0) 1 : Option (Fin 2) →₀ ℕ) ≠ Finsupp.single (some 1) 1 := by
    intro h; have := DFunLike.congr_fun h (some 0); simp at this
  have hdeg_le_one {p : MvPolynomial (Option (Fin 2)) K} (hp1 : p.totalDegree = 1)
      {s : Option (Fin 2) →₀ ℕ} (hs : p.coeff s ≠ 0) :
      s = 0 ∨ s = Finsupp.single none 1 ∨
        s = Finsupp.single (some 0) 1 ∨ s = Finsupp.single (some 1) 1 := by
    have hsum_le : s.sum (fun _ e ↦ e) ≤ 1 := by
      rw [← hp1]; exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hs)
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_option, Fin.sum_univ_two] at hsum_le
    have hcases : (s none = 0 ∧ s (some 0) = 0 ∧ s (some 1) = 0) ∨
        (s none = 1 ∧ s (some 0) = 0 ∧ s (some 1) = 0) ∨
        (s none = 0 ∧ s (some 0) = 1 ∧ s (some 1) = 0) ∨
        (s none = 0 ∧ s (some 0) = 0 ∧ s (some 1) = 1) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · left; ext (_ | i)
      · exact h0
      · fin_cases i <;> assumption
    · right; left; ext (_ | i)
      · simp [h0]
      · fin_cases i <;> simp [h1, h2]
    · right; right; left; ext (_ | i)
      · simp [h0]
      · fin_cases i <;> simp [h1, h2]
    · right; right; right; ext (_ | i)
      · simp [h0]
      · fin_cases i <;> simp [h1, h2]
  have hlin_form {p : MvPolynomial (Option (Fin 2)) K} (hp1 : p.totalDegree = 1) :
      p = MvPolynomial.C (p.coeff 0) +
        MvPolynomial.C (p.coeff (Finsupp.single none 1)) * z₀ +
        MvPolynomial.C (p.coeff (Finsupp.single (some 0) 1)) * z₁ +
        MvPolynomial.C (p.coeff (Finsupp.single (some 1) 1)) * z₂ := by
    ext m : 1
    have hcoeff_sum :
        (MvPolynomial.C (p.coeff 0) +
          MvPolynomial.C (p.coeff (Finsupp.single none 1)) * z₀ +
          MvPolynomial.C (p.coeff (Finsupp.single (some 0) 1)) * z₁ +
          MvPolynomial.C (p.coeff (Finsupp.single (some 1) 1)) * z₂).coeff m =
        (if m = 0 then p.coeff 0 else 0) +
        (if m = Finsupp.single none 1 then p.coeff (Finsupp.single none 1) else 0) +
        (if m = Finsupp.single (some 0) 1 then p.coeff (Finsupp.single (some 0) 1) else 0) +
        (if m = Finsupp.single (some 1) 1 then p.coeff (Finsupp.single (some 1) 1) else 0) := by
      simp [z₀, z₁, z₂, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        eq_comm]
    rw [hcoeff_sum]
    by_cases hpm : p.coeff m = 0
    · rw [hpm]; split_ifs with h0 h1 h2 h3 <;> simp_all
    · rcases hdeg_le_one hp1 hpm with rfl | rfl | rfl | rfl <;>
        simp [hne01, hne02, hne12, hne01.symm, hne02.symm, hne12.symm,
          Finsupp.single_ne_zero.mpr one_ne_zero,
          Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)]
  set c00 := f.coeff 0; set c0 := f.coeff (Finsupp.single none 1)
  set c1 := f.coeff (Finsupp.single (some 0) 1); set c2 := f.coeff (Finsupp.single (some 1) 1)
  set d00 := g.coeff 0; set d0 := g.coeff (Finsupp.single none 1)
  set d1 := g.coeff (Finsupp.single (some 0) 1); set d2 := g.coeff (Finsupp.single (some 1) 1)
  have h_eval (a₀ a₁ a₂ : K) :
      (c00 + c0 * a₀ + c1 * a₁ + c2 * a₂) * (d00 + d0 * a₀ + d1 * a₁ + d2 * a₂) =
        a₀ ^ 2 + a₀ * (a₁ + a₂) + a₁ * a₂ * x := by
    have hev := congrArg (MvPolynomial.eval (Option.elim' a₀ ![a₁, a₂])) hfg
    rw [map_mul, hlin_form hf1, hlin_form hg1, halmosQuadratic_def] at hev
    simpa [z₀, z₁, z₂] using hev.symm
  have he000 := h_eval 0 0 0; simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul] at he000
  have he100 := h_eval 1 0 0; simp only [mul_one, mul_zero, add_zero, one_pow, zero_mul] at he100
  have hX0 : ∀ p : MvPolynomial (Option (Fin 2)) K,
      (MvPolynomial.X none * p).coeff (Finsupp.single none 1) = p.coeff 0 := fun p ↦ by
    rw [← add_zero (Finsupp.single none 1), MvPolynomial.coeff_X_mul]
  have hX_ne : ∀ {s : Option (Fin 2)} (_ : s ≠ none) (p : MvPolynomial (Option (Fin 2)) K),
      (MvPolynomial.X s * p).coeff (Finsupp.single none 1) = 0 := by
    intro s hs p
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_zero]
    intro y hy
    rw [Finset.mem_antidiagonal] at hy
    by_cases hy1 : y.1 = Finsupp.single s 1
    · exfalso
      have hsums := DFunLike.congr_fun hy s
      simp [hy1, hs] at hsums
    · simp [MvPolynomial.coeff_X, Ne.symm hy1]
  have hX1 : ∀ p : MvPolynomial (Option (Fin 2)) K,
      (MvPolynomial.X (some 0) * p).coeff (Finsupp.single none 1) = 0 :=
    fun p ↦ hX_ne (by simp) p
  have hX2 : ∀ p : MvPolynomial (Option (Fin 2)) K,
      (MvPolynomial.X (some 1) * p).coeff (Finsupp.single none 1) = 0 :=
    fun p ↦ hX_ne (by simp) p
  have h0_ne : ∀ s : Option (Fin 2), (0 : Option (Fin 2) →₀ ℕ) ≠ Finsupp.single s 1 :=
    fun s h ↦ by have := DFunLike.congr_fun h s; simp at this
  have h0_ne_symm : ∀ s : Option (Fin 2), Finsupp.single s 1 ≠ (0 : Option (Fin 2) →₀ ℕ) :=
    fun s ↦ (h0_ne s).symm
  have hcoeff_z0 : (f * g).coeff (Finsupp.single none 1) = c00 * d0 + c0 * d00 := by
    rw [hlin_form hf1, hlin_form hg1]
    dsimp only [z₀, z₁, z₂]
    simp only [add_mul, mul_add, mul_assoc, mul_left_comm (MvPolynomial.X _) (MvPolynomial.C _),
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
      hX0, hX1, hX2, MvPolynomial.coeff_C, MvPolynomial.coeff_X]
    simp only [c00, c0, d00, d0, hne01.symm, hne02.symm, h0_ne, h0_ne_symm,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    ring
  have hQ_z0 : (halmosQuadratic x).coeff (Finsupp.single none 1) = 0 := by
    rw [halmosQuadratic_def, sq, mul_comm _ (MvPolynomial.C x)]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
      hX0, hX1, MvPolynomial.coeff_X]
    simp
  have hlin_z0 : c00 * d0 + c0 * d00 = 0 := by
    rw [← hcoeff_z0, ← hfg, hQ_z0]
  have hc00_d00 : c00 = 0 ∧ d00 = 0 := by
    rcases mul_eq_zero.mp he000 with hc | hd
    · rw [hc, zero_mul, zero_add] at hlin_z0
      rw [hc, zero_add] at he100
      rcases mul_eq_zero.mp hlin_z0 with hc0 | hd00
      · exfalso; rw [hc0, zero_mul] at he100; exact zero_ne_one he100
      · exact ⟨hc, hd00⟩
    · rw [hd, mul_zero, add_zero] at hlin_z0
      rw [hd, zero_add] at he100
      rcases mul_eq_zero.mp hlin_z0 with hc00 | hd0
      · exact ⟨hc00, hd⟩
      · exfalso; rw [hd0, mul_zero] at he100; exact zero_ne_one he100
  obtain ⟨hc00, hd00⟩ := hc00_d00
  rw [hc00, hd00, zero_add, zero_add] at he100
  have hc0_ne : c0 ≠ 0 := left_ne_zero_of_mul_eq_one he100
  have hd0_ne : d0 ≠ 0 := right_ne_zero_of_mul_eq_one he100
  have h_eval' (a₀ a₁ a₂ : K) :
      (c0 * a₀ + c1 * a₁ + c2 * a₂) * (d0 * a₀ + d1 * a₁ + d2 * a₂) =
        a₀ ^ 2 + a₀ * (a₁ + a₂) + a₁ * a₂ * x := by
    have h := h_eval a₀ a₁ a₂; rwa [hc00, hd00, zero_add, zero_add] at h
  have h_branch {u v : K} (hprod0 : u * v = 0)
      (hsum1 : (c0 + u) * (d0 + v) = 2) : (u = 0 ∧ v = d0) ∨ (v = 0 ∧ u = c0) := by
    rcases mul_eq_zero.mp hprod0 with hu | hv
    · left; refine ⟨hu, ?_⟩; rw [hu, add_zero] at hsum1
      have hmul : c0 * (d0 + v) = c0 * (d0 + d0) := by
        calc c0 * (d0 + v) = 2 := hsum1
          _ = 2 * (c0 * d0) := by rw [he100]; ring
          _ = c0 * (d0 + d0) := by ring
      exact add_left_cancel (mul_left_cancel₀ hc0_ne hmul)
    · right; refine ⟨hv, ?_⟩; rw [hv, add_zero] at hsum1
      have hmul : (u + c0) * d0 = (c0 + c0) * d0 := by
        calc (u + c0) * d0 = (c0 + u) * d0 := by ring
          _ = 2 := hsum1
          _ = 2 * (c0 * d0) := by rw [he100]; ring
          _ = (c0 + c0) * d0 := by ring
      exact add_right_cancel (mul_right_cancel₀ hd0_ne hmul)
  have he010 := h_eval' 0 1 0
  simp only [mul_zero, zero_add, mul_one, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul] at he010
  have he110 := h_eval' 1 1 0
  simp only [mul_one, mul_zero, add_zero, one_pow, zero_mul] at he110; norm_num at he110
  have he001 := h_eval' 0 0 1
  simp only [mul_zero, zero_add, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul] at he001
  have he101 := h_eval' 1 0 1
  simp only [mul_one, mul_zero, add_zero, one_pow, zero_mul] at he101; norm_num at he101
  have he011 := h_eval' 0 1 1
  simp only [mul_zero, zero_add, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_mul] at he011
  rcases h_branch he010 he110 with ⟨hc1, hd1⟩ | ⟨hd1, hc1⟩ <;>
    rcases h_branch he001 he101 with ⟨hc2, hd2⟩ | ⟨hd2, hc2⟩
  · rw [hc1, hc2, zero_add, zero_mul] at he011
    simp only [zero_mul, zero_add] at he011; exact hx0 he011.symm
  · rw [hc1, hd1, hd2, hc2, zero_add, add_zero, he100] at he011
    simp only [zero_mul, zero_add] at he011; exact hx1 he011.symm
  · rw [hd1, hc1, hc2, hd2, add_zero, zero_add, he100] at he011
    simp only [zero_mul, zero_add] at he011; exact hx1 he011.symm
  · rw [hd1, hd2, add_zero, mul_zero] at he011
    simp only [zero_mul, zero_add] at he011; exact hx0 he011.symm

private lemma areUnitarilySimilarFamily_reindex {α β : Type*}
    [Fintype β] [DecidableEq β] (e₁ e₂ : α ≃ β) (A : Fin 2 → Matrix α α ℂ) :
    AreUnitarilySimilarFamily (fun i ↦ (A i).reindex e₁ e₁) (fun i ↦ (A i).reindex e₂ e₂) := by
  let P_re : β ≃ β := e₁.symm.trans e₂
  let M : Matrix β β ℂ := Matrix.of fun i j ↦ if P_re.symm i = j then (1 : ℂ) else 0
  have hM_mem : M ∈ unitaryGroup β ℂ := by
    rw [mem_unitaryGroup_iff]; ext i j : 1
    simp only [M, Matrix.mul_apply, Matrix.star_apply, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (P_re.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : P_re.symm j ≠ P_re.symm i := fun h ↦ hij (P_re.symm.injective h).symm
        simp [hij, hne]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [areUnitarilySimilarFamily_def]
  refine ⟨M, hM_mem, fun i ↦ ?_⟩
  ext a b : 1
  simp only [M, Matrix.mul_apply, of_apply, reindex_apply]
  rw [Finset.sum_eq_single (P_re.symm b)]
  · rw [Finset.sum_eq_single (P_re.symm a)]
    · simp [P_re]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro k _ hk; simp [Ne.symm hk]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Referee's alternative proof of Theorem 3.4 (`lines 325–326`)**: Deducing simultaneous
unitary similarity of two pairs of orthogonal projections `(P, Q)` and `(P', Q')` from
`jointCharpoly ![P, Q] = jointCharpoly ![P', Q']` via unique factorization of the Halmos
characteristic polynomial formula (`Theorem 3.8`) in `MvPolynomial (Option (Fin 2)) ℂ` and
Halmos's block normal form (`Theorem 3.7`). -/
theorem areUnitarilySimilarFamily_pair_of_jointCharpoly_eq_via_halmos {m : Type*} [Fintype m]
    [DecidableEq m] {P Q P' Q' : Matrix m m ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hP' : IsStarProjection P') (hQ' : IsStarProjection Q')
    (hcp : jointCharpoly ![P, Q] = jointCharpoly ![P', Q']) :
    AreUnitarilySimilarFamily ![P, Q] ![P', Q'] := by
  obtain ⟨lam, e, U, hlam_ioo, hU_mem, hP_conj, hQ_conj⟩ :=
    exists_halmos_diagonal_decomposition hP hQ
  obtain ⟨lam', e', U', hlam'_ioo, hU'_mem, hP'_conj, hQ'_conj⟩ :=
    exists_halmos_diagonal_decomposition hP' hQ'
  let k₁ := halmosDim00 P Q
  let k₂ := halmosDim10 P Q
  let k₃ := halmosDim01 P Q
  let k₄ := halmosDim11 P Q
  let r := halmosDimGeneric P Q
  let k₁' := halmosDim00 P' Q'
  let k₂' := halmosDim10 P' Q'
  let k₃' := halmosDim01 P' Q'
  let k₄' := halmosDim11 P' Q'
  let r' := halmosDimGeneric P' Q'
  have hlam_ioo_r : ∀ i : Fin r, lam i ∈ Set.Ioo (0 : ℝ) 1 := hlam_ioo
  have hlam'_ioo_r' : ∀ j : Fin r', lam' j ∈ Set.Ioo (0 : ℝ) 1 := hlam'_ioo
  let mu : Fin r → ℝ := fun i ↦ 1 - lam i
  let mu' : Fin r' → ℝ := fun j ↦ 1 - lam' j
  have hmu_ioo : ∀ i, mu i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦
    ⟨sub_pos.mpr (hlam_ioo_r i).2, sub_lt_self 1 (hlam_ioo_r i).1⟩
  have hmu'_ioo : ∀ j, mu' j ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦
    ⟨sub_pos.mpr (hlam'_ioo_r' j).2, sub_lt_self 1 (hlam'_ioo_r' j).1⟩
  let R := MvPolynomial (Option (Fin 2)) ℂ
  let L₁ : R := MvPolynomial.X none
  let L₂ : R := MvPolynomial.X none + MvPolynomial.X (some 0)
  let L₃ : R := MvPolynomial.X none + MvPolynomial.X (some 1)
  let L₄ : R := MvPolynomial.X none + MvPolynomial.X (some 0) + MvPolynomial.X (some 1)
  have hL₁_irr : Irreducible L₁ := irreducible_of_totalDegree_eq_one (by simp [L₁])
  have hL₂_irr : Irreducible L₂ := irreducible_of_totalDegree_eq_one (by
    simpa [L₂] using totalDegree_linear_none_add (1 : ℂ) 0)
  have hL₃_irr : Irreducible L₃ := irreducible_of_totalDegree_eq_one (by
    simpa [L₃] using totalDegree_linear_none_add (0 : ℂ) 1)
  have hL₄_irr : Irreducible L₄ := irreducible_of_totalDegree_eq_one (by
    simpa [L₄] using totalDegree_linear_none_add (1 : ℂ) 1)
  have hL₁_ev : MvPolynomial.eval (Option.elim' (1 : ℂ) ![0, 0]) L₁ = 1 := by simp [L₁]
  have hL₂_ev : MvPolynomial.eval (Option.elim' (1 : ℂ) ![0, 0]) L₂ = 1 := by simp [L₂]
  have hL₃_ev : MvPolynomial.eval (Option.elim' (1 : ℂ) ![0, 0]) L₃ = 1 := by simp [L₃]
  have hL₄_ev : MvPolynomial.eval (Option.elim' (1 : ℂ) ![0, 0]) L₄ = 1 := by simp [L₄]
  have hQ_irr (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : Irreducible (halmosQuadratic (x : ℂ)) :=
    irreducible_halmosQuadratic (by exact_mod_cast hx.1.ne') (by exact_mod_cast hx.2.ne)
  have hQ_ev (x : ℂ) :
      MvPolynomial.eval (Option.elim' (1 : ℂ) ![0, 0]) (halmosQuadratic x) = 1 := by
    simp [halmosQuadratic_def]
  have hcp_diag {a₁ a₂ a₃ a₄ s : ℕ} {f : Fin s → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) :
      jointCharpoly ![halmosBlockP a₁ a₂ a₃ a₄ s,
        halmosBlockQ a₁ a₂ a₃ a₄ (diagonal fun i : Fin s ↦ (f i : ℂ))] =
        L₁ ^ a₁ * L₂ ^ a₂ * L₃ ^ a₃ * L₄ ^ a₄ *
          ∏ i : Fin s, halmosQuadratic ((1 - f i : ℝ) : ℂ) := by
    have hsplit : ![halmosBlockP a₁ a₂ a₃ a₄ s,
        halmosBlockQ a₁ a₂ a₃ a₄ (diagonal fun i : Fin s ↦ (f i : ℂ))] =
        fun i ↦ fromBlocks (![(0 : Matrix (Fin a₁) (Fin a₁) ℂ), 0] i) 0 0
          (fromBlocks (![(1 : Matrix (Fin a₂) (Fin a₂) ℂ), 0] i) 0 0
            (fromBlocks (![(0 : Matrix (Fin a₃) (Fin a₃) ℂ), 1] i) 0 0
              (fromBlocks (![(1 : Matrix (Fin a₄) (Fin a₄) ℂ), 1] i) 0 0
                (![halmosGenericBlockP s,
                  halmosGenericBlockQ (diagonal fun i : Fin s ↦ (f i : ℂ))] i)))) := by
      funext i; fin_cases i <;> rfl
    rw [hsplit, jointCharpoly_fromBlocks_zero, jointCharpoly_fromBlocks_zero,
      jointCharpoly_fromBlocks_zero, jointCharpoly_fromBlocks_zero]
    have hd00 : ![(0 : Matrix (Fin a₁) (Fin a₁) ℂ), 0] =
        ![(diagonal fun _ : Fin a₁ ↦ (0 : ℂ)), (diagonal fun _ : Fin a₁ ↦ (0 : ℂ))] := by
      funext i; fin_cases i <;> simp
    have hd10 : ![(1 : Matrix (Fin a₂) (Fin a₂) ℂ), 0] =
        ![(diagonal fun _ : Fin a₂ ↦ (1 : ℂ)), (diagonal fun _ : Fin a₂ ↦ (0 : ℂ))] := by
      funext i; fin_cases i <;> simp [diagonal_one]
    have hd01 : ![(0 : Matrix (Fin a₃) (Fin a₃) ℂ), 1] =
        ![(diagonal fun _ : Fin a₃ ↦ (0 : ℂ)), (diagonal fun _ : Fin a₃ ↦ (1 : ℂ))] := by
      funext i; fin_cases i <;> simp [diagonal_one]
    have hd11 : ![(1 : Matrix (Fin a₄) (Fin a₄) ℂ), 1] =
        ![(diagonal fun _ : Fin a₄ ↦ (1 : ℂ)), (diagonal fun _ : Fin a₄ ↦ (1 : ℂ))] := by
      funext i; fin_cases i <;> simp [diagonal_one]
    rw [hd00, hd10, hd01, hd11,
      jointCharpoly_pair_diagonal, jointCharpoly_pair_diagonal,
      jointCharpoly_pair_diagonal, jointCharpoly_pair_diagonal,
      jointCharpoly_halmosGenericBlock_diagonal hf0 hf1]
    simp only [Fintype.card_fin, map_zero, map_one, zero_mul, one_mul, add_zero,
      L₁, L₂, L₃, L₄]; ring
  have hsim1_orig : AreUnitarilySimilarFamily ![P, Q]
      ![(halmosBlockP k₁ k₂ k₃ k₄ r).reindex e e,
        (halmosBlockQ k₁ k₂ k₃ k₄ (diagonal fun i : Fin r ↦ (lam i : ℂ))).reindex e e] := by
    rw [areUnitarilySimilarFamily_def]
    refine ⟨U, hU_mem, fun i ↦ ?_⟩
    fin_cases i
    · simpa using hP_conj
    · simpa using hQ_conj
  have hsim2_orig : AreUnitarilySimilarFamily ![P', Q']
      ![(halmosBlockP k₁' k₂' k₃' k₄' r').reindex e' e',
        (halmosBlockQ k₁' k₂' k₃' k₄' (diagonal fun j : Fin r' ↦ (lam' j : ℂ))).reindex
          e' e'] := by
    rw [areUnitarilySimilarFamily_def]
    refine ⟨U', hU'_mem, fun i ↦ ?_⟩
    fin_cases i
    · simpa using hP'_conj
    · simpa using hQ'_conj
  have hfact_eq :
      L₁ ^ k₁ * L₂ ^ k₂ * L₃ ^ k₃ * L₄ ^ k₄ * ∏ i : Fin r, halmosQuadratic (mu i : ℂ) =
      L₁ ^ k₁' * L₂ ^ k₂' * L₃ ^ k₃' * L₄ ^ k₄' * ∏ j : Fin r', halmosQuadratic (mu' j : ℂ) := by
    have hLHS : jointCharpoly ![P, Q] =
        L₁ ^ k₁ * L₂ ^ k₂ * L₃ ^ k₃ * L₄ ^ k₄ * ∏ i : Fin r, halmosQuadratic (mu i : ℂ) := by
      rw [jointCharpoly_eq_of_areUnitarilySimilarFamily hsim1_orig]
      have hre : ![(halmosBlockP k₁ k₂ k₃ k₄ r).reindex e e,
          (halmosBlockQ k₁ k₂ k₃ k₄ (diagonal fun i : Fin r ↦ (lam i : ℂ))).reindex e e] =
          fun i ↦ (![halmosBlockP k₁ k₂ k₃ k₄ r,
            halmosBlockQ k₁ k₂ k₃ k₄ (diagonal fun i : Fin r ↦ (lam i : ℂ))] i).reindex e e := by
        funext i; fin_cases i <;> rfl
      rw [hre, jointCharpoly_reindex,
        hcp_diag (fun i ↦ (hlam_ioo_r i).1.le) (fun i ↦ (hlam_ioo_r i).2.le)]
    have hRHS : jointCharpoly ![P', Q'] =
        L₁ ^ k₁' * L₂ ^ k₂' * L₃ ^ k₃' * L₄ ^ k₄' *
          ∏ j : Fin r', halmosQuadratic (mu' j : ℂ) := by
      rw [jointCharpoly_eq_of_areUnitarilySimilarFamily hsim2_orig]
      have hre : ![(halmosBlockP k₁' k₂' k₃' k₄' r').reindex e' e',
          (halmosBlockQ k₁' k₂' k₃' k₄' (diagonal fun j : Fin r' ↦ (lam' j : ℂ))).reindex e' e'] =
          fun i ↦ (![halmosBlockP k₁' k₂' k₃' k₄' r',
            halmosBlockQ k₁' k₂' k₃' k₄' (diagonal fun j : Fin r' ↦ (lam' j : ℂ))] i).reindex
          e' e' := by
        funext i; fin_cases i <;> rfl
      rw [hre, jointCharpoly_reindex,
        hcp_diag (fun j ↦ (hlam'_ioo_r' j).1.le) (fun j ↦ (hlam'_ioo_r' j).2.le)]
    rw [← hLHS, ← hRHS, hcp]
  have hL_ne12 : L₁ ≠ L₂ := fun h ↦ by
    have hc := congrArg (MvPolynomial.eval (Option.elim' (0 : ℂ) ![1, 0])) h; simp [L₁, L₂] at hc
  have hL_ne13 : L₁ ≠ L₃ := fun h ↦ by
    have hc := congrArg (MvPolynomial.eval (Option.elim' (0 : ℂ) ![0, 1])) h; simp [L₁, L₃] at hc
  have hL_ne14 : L₁ ≠ L₄ := fun h ↦ by
    have hc := congrArg (MvPolynomial.eval (Option.elim' (0 : ℂ) ![1, 0])) h; simp [L₁, L₄] at hc
  have hL_ne23 : L₂ ≠ L₃ := fun h ↦ by
    have hc := congrArg (MvPolynomial.eval (Option.elim' (0 : ℂ) ![1, 0])) h; simp [L₂, L₃] at hc
  have hL_ne24 : L₂ ≠ L₄ := fun h ↦ by
    have hc := congrArg (MvPolynomial.eval (Option.elim' (0 : ℂ) ![0, 1])) h; simp [L₂, L₄] at hc
  have hL_ne34 : L₃ ≠ L₄ := fun h ↦ by
    have hc := congrArg (MvPolynomial.eval (Option.elim' (0 : ℂ) ![1, 0])) h; simp [L₃, L₄] at hc
  have hnot_L_dvd_prodQ {L : R} (hL : Irreducible L) (hLdeg : L.totalDegree = 1)
      {s : ℕ} {f : Fin s → ℝ} (hf : ∀ j, f j ∈ Set.Ioo (0 : ℝ) 1) :
      ¬ (L ∣ ∏ j : Fin s, halmosQuadratic (f j : ℂ)) := fun hdvd ↦ by
    obtain ⟨j, _, hj⟩ :=
      prime_dvd_finset_prod (UniqueFactorizationMonoid.irreducible_iff_prime.mp hL) _ _ hdvd
    have hdeg := totalDegree_eq_of_irreducible_dvd hL (hQ_irr (f j) (hf j)) hj
    rw [hLdeg, halmosQuadratic_totalDegree] at hdeg; omega
  have hnot_L_dvd_pow {L M : R} (hL : Irreducible L) (hM : Irreducible M)
      (hLev : MvPolynomial.eval (Option.elim' (1 : ℂ) ![0, 0]) L = 1)
      (hMev : MvPolynomial.eval (Option.elim' (1 : ℂ) ![0, 0]) M = 1)
      (hne : L ≠ M) (n : ℕ) : ¬ (L ∣ M ^ n) := fun hdvd ↦
    hne (eq_of_irreducible_dvd_monic_none hL hM hLev hMev
      ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hL).dvd_of_dvd_pow hdvd))
  have cancel_pow {L A B : R} (hL : Irreducible L) (hnotA : ¬ L ∣ A) (hnotB : ¬ L ∣ B) :
      ∀ {a b : ℕ}, L ^ a * A = L ^ b * B → a = b := by
    intro a; induction a with
    | zero =>
      intro b h; cases b with
      | zero => rfl
      | succ b =>
        exfalso; apply hnotA; rw [pow_zero, one_mul] at h; rw [h, pow_succ', mul_assoc]
        exact dvd_mul_right L _
    | succ a ih =>
      intro b h; cases b with
      | zero =>
        exfalso; apply hnotB; rw [pow_zero, one_mul] at h; rw [← h, pow_succ', mul_assoc]
        exact dvd_mul_right L _
      | succ b =>
        rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at h
        exact congrArg Nat.succ (ih (mul_left_cancel₀ hL.ne_zero h))
  have hL₁_deg : L₁.totalDegree = 1 := by simp [L₁]
  have hL₂_deg : L₂.totalDegree = 1 := by simpa [L₂] using totalDegree_linear_none_add (1 : ℂ) 0
  have hL₃_deg : L₃.totalDegree = 1 := by simpa [L₃] using totalDegree_linear_none_add (0 : ℂ) 1
  have hL₄_deg : L₄.totalDegree = 1 := by simpa [L₄] using totalDegree_linear_none_add (1 : ℂ) 1
  have hk₁_eq : k₁ = k₁' := by
    have hP1 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hL₁_irr
    refine cancel_pow hL₁_irr ?_ ?_ (by simpa only [mul_assoc] using hfact_eq)
    · intro hdvd
      rcases hP1.dvd_mul.mp hdvd with h2 | hrest
      · exact hnot_L_dvd_pow hL₁_irr hL₂_irr hL₁_ev hL₂_ev hL_ne12 k₂ h2
      rcases hP1.dvd_mul.mp hrest with h3 | hrest2
      · exact hnot_L_dvd_pow hL₁_irr hL₃_irr hL₁_ev hL₃_ev hL_ne13 k₃ h3
      rcases hP1.dvd_mul.mp hrest2 with h4 | hq
      · exact hnot_L_dvd_pow hL₁_irr hL₄_irr hL₁_ev hL₄_ev hL_ne14 k₄ h4
      exact hnot_L_dvd_prodQ hL₁_irr hL₁_deg hmu_ioo hq
    · intro hdvd
      rcases hP1.dvd_mul.mp hdvd with h2 | hrest
      · exact hnot_L_dvd_pow hL₁_irr hL₂_irr hL₁_ev hL₂_ev hL_ne12 k₂' h2
      rcases hP1.dvd_mul.mp hrest with h3 | hrest2
      · exact hnot_L_dvd_pow hL₁_irr hL₃_irr hL₁_ev hL₃_ev hL_ne13 k₃' h3
      rcases hP1.dvd_mul.mp hrest2 with h4 | hq
      · exact hnot_L_dvd_pow hL₁_irr hL₄_irr hL₁_ev hL₄_ev hL_ne14 k₄' h4
      exact hnot_L_dvd_prodQ hL₁_irr hL₁_deg hmu'_ioo hq
  have hfact₂ : L₂ ^ k₂ * (L₃ ^ k₃ * (L₄ ^ k₄ * ∏ i : Fin r, halmosQuadratic (mu i : ℂ))) =
      L₂ ^ k₂' * (L₃ ^ k₃' * (L₄ ^ k₄' * ∏ j : Fin r', halmosQuadratic (mu' j : ℂ))) := by
    have h' :
        L₁ ^ k₁ * (L₂ ^ k₂ * (L₃ ^ k₃ * (L₄ ^ k₄ * ∏ i : Fin r, halmosQuadratic (mu i : ℂ)))) =
        L₁ ^ k₁ *
          (L₂ ^ k₂' * (L₃ ^ k₃' * (L₄ ^ k₄' * ∏ j : Fin r', halmosQuadratic (mu' j : ℂ)))) := by
      simpa only [mul_assoc, hk₁_eq] using hfact_eq
    exact mul_left_cancel₀ (pow_ne_zero k₁ hL₁_irr.ne_zero) h'
  have hk₂_eq : k₂ = k₂' := by
    have hP2 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hL₂_irr
    refine cancel_pow hL₂_irr ?_ ?_ hfact₂
    · intro hdvd
      rcases hP2.dvd_mul.mp hdvd with h3 | hrest
      · exact hnot_L_dvd_pow hL₂_irr hL₃_irr hL₂_ev hL₃_ev hL_ne23 k₃ h3
      rcases hP2.dvd_mul.mp hrest with h4 | hq
      · exact hnot_L_dvd_pow hL₂_irr hL₄_irr hL₂_ev hL₄_ev hL_ne24 k₄ h4
      exact hnot_L_dvd_prodQ hL₂_irr hL₂_deg hmu_ioo hq
    · intro hdvd
      rcases hP2.dvd_mul.mp hdvd with h3 | hrest
      · exact hnot_L_dvd_pow hL₂_irr hL₃_irr hL₂_ev hL₃_ev hL_ne23 k₃' h3
      rcases hP2.dvd_mul.mp hrest with h4 | hq
      · exact hnot_L_dvd_pow hL₂_irr hL₄_irr hL₂_ev hL₄_ev hL_ne24 k₄' h4
      exact hnot_L_dvd_prodQ hL₂_irr hL₂_deg hmu'_ioo hq
  have hfact₃ : L₃ ^ k₃ * (L₄ ^ k₄ * ∏ i : Fin r, halmosQuadratic (mu i : ℂ)) =
      L₃ ^ k₃' * (L₄ ^ k₄' * ∏ j : Fin r', halmosQuadratic (mu' j : ℂ)) := by
    have h' : L₂ ^ k₂ * (L₃ ^ k₃ * (L₄ ^ k₄ * ∏ i : Fin r, halmosQuadratic (mu i : ℂ))) =
        L₂ ^ k₂ * (L₃ ^ k₃' * (L₄ ^ k₄' * ∏ j : Fin r', halmosQuadratic (mu' j : ℂ))) := by
      simpa only [hk₂_eq] using hfact₂
    exact mul_left_cancel₀ (pow_ne_zero k₂ hL₂_irr.ne_zero) h'
  have hk₃_eq : k₃ = k₃' := by
    have hP3 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hL₃_irr
    refine cancel_pow hL₃_irr ?_ ?_ hfact₃
    · intro hdvd
      rcases hP3.dvd_mul.mp hdvd with h4 | hq
      · exact hnot_L_dvd_pow hL₃_irr hL₄_irr hL₃_ev hL₄_ev hL_ne34 k₄ h4
      exact hnot_L_dvd_prodQ hL₃_irr hL₃_deg hmu_ioo hq
    · intro hdvd
      rcases hP3.dvd_mul.mp hdvd with h4 | hq
      · exact hnot_L_dvd_pow hL₃_irr hL₄_irr hL₃_ev hL₄_ev hL_ne34 k₄' h4
      exact hnot_L_dvd_prodQ hL₃_irr hL₃_deg hmu'_ioo hq
  have hfact₄ : L₄ ^ k₄ * ∏ i : Fin r, halmosQuadratic (mu i : ℂ) =
      L₄ ^ k₄' * ∏ j : Fin r', halmosQuadratic (mu' j : ℂ) := by
    have h' : L₃ ^ k₃ * (L₄ ^ k₄ * ∏ i : Fin r, halmosQuadratic (mu i : ℂ)) =
        L₃ ^ k₃ * (L₄ ^ k₄' * ∏ j : Fin r', halmosQuadratic (mu' j : ℂ)) := by
      simpa only [hk₃_eq] using hfact₃
    exact mul_left_cancel₀ (pow_ne_zero k₃ hL₃_irr.ne_zero) h'
  have hk₄_eq : k₄ = k₄' :=
    cancel_pow hL₄_irr (hnot_L_dvd_prodQ hL₄_irr hL₄_deg hmu_ioo)
      (hnot_L_dvd_prodQ hL₄_irr hL₄_deg hmu'_ioo) hfact₄
  have hprodQ : ∏ i : Fin r, halmosQuadratic (mu i : ℂ) =
      ∏ j : Fin r', halmosQuadratic (mu' j : ℂ) := by
    have h' : L₄ ^ k₄ * ∏ i : Fin r, halmosQuadratic (mu i : ℂ) =
        L₄ ^ k₄ * ∏ j : Fin r', halmosQuadratic (mu' j : ℂ) := by
      simpa only [hk₄_eq] using hfact₄
    exact mul_left_cancel₀ (pow_ne_zero k₄ hL₄_irr.ne_zero) h'
  have hperm_aux : ∀ (n n' : ℕ) (f : Fin n → ℝ) (g : Fin n' → ℝ),
      (∀ i, f i ∈ Set.Ioo (0 : ℝ) 1) → (∀ j, g j ∈ Set.Ioo (0 : ℝ) 1) →
      (∏ i : Fin n, halmosQuadratic (f i : ℂ)) = (∏ j : Fin n', halmosQuadratic (g j : ℂ)) →
      ∃ σ : Fin n ≃ Fin n', ∀ i, g (σ i) = f i := by
    intro n; induction n with
    | zero =>
      intro n' f g _ hg hprod; cases n' with
      | zero => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
      | succ s' =>
        exfalso
        have h0 : (∏ i : Fin 0, halmosQuadratic (f i : ℂ)).totalDegree = 0 := by simp
        rw [hprod, Fin.prod_univ_succ] at h0
        have hne1 : halmosQuadratic (g 0 : ℂ) ≠ 0 := (hQ_irr (g 0) (hg 0)).ne_zero
        have hne2 : (∏ j : Fin s', halmosQuadratic (g j.succ : ℂ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hQ_irr (g j.succ) (hg j.succ)).ne_zero
        rw [MvPolynomial.totalDegree_mul_of_isDomain hne1 hne2, halmosQuadratic_totalDegree] at h0
        omega
    | succ s ih =>
      intro n' f g hf hg hprod
      have hdvd : halmosQuadratic (f 0 : ℂ) ∣ ∏ j : Fin n', halmosQuadratic (g j : ℂ) := by
        rw [← hprod, Fin.prod_univ_succ]; exact dvd_mul_right _ _
      obtain ⟨j₀, _, hj₀⟩ :=
        prime_dvd_finset_prod
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hQ_irr (f 0) (hf 0))) _ _ hdvd
      have hQ0_eq : halmosQuadratic (f 0 : ℂ) = halmosQuadratic (g j₀ : ℂ) :=
        eq_of_irreducible_dvd_monic_none (hQ_irr (f 0) (hf 0)) (hQ_irr (g j₀) (hg j₀))
          (hQ_ev _) (hQ_ev _) hj₀
      have hg0_eq : g j₀ = f 0 := by
        have hc := congrArg (MvPolynomial.eval (Option.elim' (0 : ℂ) ![1, 1])) hQ0_eq
        simp only [halmosQuadratic_def, MvPolynomial.eval_add, MvPolynomial.eval_pow,
          MvPolynomial.eval_mul, MvPolynomial.eval_X, Option.elim'_none, Option.elim'_some,
          Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.eval_C] at hc
        norm_num at hc; exact hc.symm
      cases n' with
      | zero => exact Fin.elim0 j₀
      | succ s' =>
        let sw : Fin (s' + 1) ≃ Fin (s' + 1) := Equiv.swap 0 j₀
        let g' : Fin (s' + 1) → ℝ := g ∘ sw
        have hprod' : (∏ j : Fin (s' + 1), halmosQuadratic (g' j : ℂ)) =
            ∏ j : Fin (s' + 1), halmosQuadratic (g j : ℂ) :=
          Equiv.prod_comp sw (fun j ↦ halmosQuadratic (g j : ℂ))
        rw [← hprod', Fin.prod_univ_succ, Fin.prod_univ_succ] at hprod
        have hg'0 : g' 0 = f 0 := by simp [g', sw, hg0_eq]
        rw [hg'0] at hprod
        obtain ⟨σ₀, hσ₀⟩ := ih s' (fun i ↦ f i.succ) (fun j ↦ g' j.succ)
          (fun i ↦ hf i.succ) (fun j ↦ hg (sw j.succ))
          (mul_left_cancel₀ (hQ_irr (f 0) (hf 0)).ne_zero hprod)
        let σ₁ : Fin (s + 1) ≃ Fin (s' + 1) :=
          { toFun := Fin.cases 0 (fun i ↦ (σ₀ i).succ)
            invFun := Fin.cases 0 (fun j ↦ (σ₀.symm j).succ)
            left_inv := fun i ↦ by refine Fin.cases ?_ ?_ i <;> simp
            right_inv := fun j ↦ by refine Fin.cases ?_ ?_ j <;> simp }
        refine ⟨σ₁.trans sw, fun i ↦ ?_⟩
        refine Fin.cases ?_ ?_ i
        · simp [σ₁, sw, hg0_eq]
        · intro i'; simpa [σ₁, g'] using hσ₀ i'
  obtain ⟨σ, hσ⟩ := hperm_aux r r' mu mu' hmu_ioo hmu'_ioo hprodQ
  have hlam_eq : ∀ i, lam' (σ i) = lam i := fun i ↦ by
    have h := hσ i; dsimp [mu, mu'] at h; linarith
  let e_block : (Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin k₄ ⊕ (Fin r ⊕ Fin r)) ≃
      (Fin k₁' ⊕ Fin k₂' ⊕ Fin k₃' ⊕ Fin k₄' ⊕ (Fin r' ⊕ Fin r')) :=
    (finCongr hk₁_eq).sumCongr ((finCongr hk₂_eq).sumCongr ((finCongr hk₃_eq).sumCongr
      ((finCongr hk₄_eq).sumCongr (σ.sumCongr σ))))
  have hP_re_block : (halmosBlockP k₁ k₂ k₃ k₄ r).reindex e_block e_block =
      halmosBlockP k₁' k₂' k₃' k₄' r' := by
    ext (a | a | a | a | a | a) (b | b | b | b | b | b) : 1 <;>
      simp [e_block, halmosBlockP_def, halmosGenericBlockP_def, Matrix.one_apply]
  have hQ_re_block :
      (halmosBlockQ k₁ k₂ k₃ k₄ (diagonal fun i : Fin r ↦ (lam i : ℂ))).reindex e_block e_block =
        halmosBlockQ k₁' k₂' k₃' k₄' (diagonal fun j : Fin r' ↦ (lam' j : ℂ)) := by
    have hH_re : (diagonal fun i : Fin r ↦ (lam i : ℂ)).reindex σ σ =
        diagonal fun j : Fin r' ↦ (lam' j : ℂ) := by
      ext a b : 1; by_cases hab : a = b
      · subst hab
        rw [reindex_apply, submatrix_apply, diagonal_apply_eq, diagonal_apply_eq]
        exact congrArg Complex.ofReal ((hlam_eq (σ.symm a)).symm.trans (by simp))
      · have hne : σ.symm a ≠ σ.symm b := fun h ↦ hab (σ.symm.injective h)
        simp [reindex_apply, hab, hne]
    have hsqrt_re :
        (CFC.sqrt ((diagonal fun i : Fin r ↦ (lam i : ℂ)) *
          (1 - diagonal fun i : Fin r ↦ (lam i : ℂ)))).reindex σ σ =
        CFC.sqrt ((diagonal fun j : Fin r' ↦ (lam' j : ℂ)) *
          (1 - diagonal fun j : Fin r' ↦ (lam' j : ℂ))) := by
      set H := diagonal fun i : Fin r ↦ (lam i : ℂ)
      set H' := diagonal fun j : Fin r' ↦ (lam' j : ℂ)
      have hprod_nn : (0 : Matrix (Fin r) (Fin r) ℂ) ≤ H * (1 - H) := by
        have hp : H * (1 - H) = diagonal fun i : Fin r ↦ ((lam i * (1 - lam i) : ℝ) : ℂ) := by
          ext a b : 1; by_cases hab : a = b
          · subst hab; simp [H]
          · simp [H, hab]
        rw [hp]; exact (posSemidef_diagonal_iff.mpr fun i ↦
          RCLike.ofReal_nonneg.mpr (mul_nonneg (hlam_ioo_r i).1.le
            (sub_nonneg.mpr (hlam_ioo_r i).2.le))).nonneg
      have hprod'_nn : (0 : Matrix (Fin r') (Fin r') ℂ) ≤ H' * (1 - H') := by
        have hp' : H' * (1 - H') =
            diagonal fun j : Fin r' ↦ ((lam' j * (1 - lam' j) : ℝ) : ℂ) := by
          ext a b : 1; by_cases hab : a = b
          · subst hab; simp [H']
          · simp [H', hab]
        rw [hp']; exact (posSemidef_diagonal_iff.mpr fun j ↦
          RCLike.ofReal_nonneg.mpr (mul_nonneg (hlam'_ioo_r' j).1.le
            (sub_nonneg.mpr (hlam'_ioo_r' j).2.le))).nonneg
      have hS_psd : (CFC.sqrt (H * (1 - H))).PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (H * (1 - H)))
      have hS_re_nn : (0 : Matrix (Fin r') (Fin r') ℂ) ≤ (CFC.sqrt (H * (1 - H))).reindex σ σ :=
        (hS_psd.submatrix σ.symm).nonneg
      have hsq : ((CFC.sqrt (H * (1 - H))).reindex σ σ) * ((CFC.sqrt (H * (1 - H))).reindex σ σ) =
          H' * (1 - H') := by
        have hre_mul : ∀ A B : Matrix (Fin r) (Fin r) ℂ,
            A.reindex σ σ * B.reindex σ σ = (A * B).reindex σ σ := fun A B ↦ by
          ext a b : 1; simp only [reindex_apply, submatrix_apply, Matrix.mul_apply]
          exact Equiv.sum_comp σ.symm (fun k ↦ A (σ.symm a) k * B k (σ.symm b))
        rw [hre_mul, CFC.sqrt_mul_sqrt_self (H * (1 - H)) hprod_nn, ← hH_re, ← hre_mul]
        congr 1; ext a b : 1; simp [reindex_apply, Matrix.one_apply]
      exact ((CFC.sqrt_eq_iff (H' * (1 - H')) ((CFC.sqrt (H * (1 - H))).reindex σ σ)
        hprod'_nn hS_re_nn).mpr hsq).symm
    ext (a | a | a | a | a | a) (b | b | b | b | b | b) : 1 <;>
      simp [e_block, submatrix_apply, halmosBlockQ_def, halmosGenericBlockQ_def, Matrix.one_apply]
    · have h := congr_fun (congr_fun hH_re a) b
      simpa only [reindex_apply, submatrix_apply] using h
    · have h := congr_fun (congr_fun hsqrt_re a) b
      simpa only [reindex_apply, submatrix_apply] using h
    · have h := congr_fun (congr_fun hsqrt_re a) b
      simpa only [reindex_apply, submatrix_apply] using h
    · have h := congr_fun (congr_fun hH_re a) b
      simpa only [reindex_apply, submatrix_apply] using h
  have hsim1 : AreUnitarilySimilarFamily ![P, Q]
      (fun i ↦ (![halmosBlockP k₁ k₂ k₃ k₄ r,
        halmosBlockQ k₁ k₂ k₃ k₄ (diagonal fun i : Fin r ↦ (lam i : ℂ))] i).reindex e e) := by
    convert hsim1_orig using 1; funext i; fin_cases i <;> rfl
  have hsim2 : AreUnitarilySimilarFamily
      (fun i ↦ (![halmosBlockP k₁ k₂ k₃ k₄ r,
        halmosBlockQ k₁ k₂ k₃ k₄ (diagonal fun i : Fin r ↦ (lam i : ℂ))] i).reindex e e)
      (fun i ↦ (![halmosBlockP k₁ k₂ k₃ k₄ r,
        halmosBlockQ k₁ k₂ k₃ k₄ (diagonal fun i : Fin r ↦ (lam i : ℂ))] i).reindex
        (e_block.trans e') (e_block.trans e')) :=
    areUnitarilySimilarFamily_reindex e (e_block.trans e') _
  have hsim3_eq :
      (fun i ↦ (![halmosBlockP k₁ k₂ k₃ k₄ r,
        halmosBlockQ k₁ k₂ k₃ k₄ (diagonal fun i : Fin r ↦ (lam i : ℂ))] i).reindex
        (e_block.trans e') (e_block.trans e')) =
      ![(halmosBlockP k₁' k₂' k₃' k₄' r').reindex e' e',
        (halmosBlockQ k₁' k₂' k₃' k₄' (diagonal fun j : Fin r' ↦ (lam' j : ℂ))).reindex e' e'] := by
    funext i; refine Fin.cases ?_ ?_ i
    · ext a b : 1
      simp only [Matrix.cons_val_zero, reindex_apply, submatrix_apply, Equiv.symm_trans_apply]
      have h := congr_fun (congr_fun hP_re_block (e'.symm a)) (e'.symm b)
      simpa only [reindex_apply, submatrix_apply] using h
    · intro j; obtain rfl := Subsingleton.elim j 0
      ext a b : 1
      simp only [Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero, reindex_apply,
        submatrix_apply, Equiv.symm_trans_apply]
      have h := congr_fun (congr_fun hQ_re_block (e'.symm a)) (e'.symm b)
      simpa only [reindex_apply, submatrix_apply] using h
  have hsim3 : AreUnitarilySimilarFamily
      (fun i ↦ (![halmosBlockP k₁ k₂ k₃ k₄ r,
        halmosBlockQ k₁ k₂ k₃ k₄ (diagonal fun i : Fin r ↦ (lam i : ℂ))] i).reindex
        (e_block.trans e') (e_block.trans e')) ![P', Q'] := by
    rw [hsim3_eq]; exact hsim2_orig.symm
  exact hsim1.trans (hsim2.trans hsim3)

end GenericPositionAndIrreducibility

end Papers.arxiv_2306_12613
