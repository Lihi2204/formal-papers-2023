module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rik Verbiest, Julian Koellermeier,
   "Capturing vertical information in radially symmetric flow using hyperbolic shallow water
   moment equations", arXiv:2302.07952 (v2), https://arxiv.org/abs/2302.07952v2, DOI:
   https://doi.org/10.4208/cicp.OA-2024-0047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07952.HyperbolicNN

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# General `(Nr, Nt)` HASWME Spectral Theory, Resonance Obstructions, and Smooth Setup

Formalizes in Lean under standard Lean axioms the general mixed-order `(Nr, Nt)` HASWME analysis
from the remarks in Sections 3 and 3.1 (`axisymmetric/HASWME.tex`,
`arXiv:2302.07952v2`), the smooth sigmoid initial height profile from Section 4.3
(`axisymmetric/Numerics.tex`), and joint intended-domain
non-vacuity checks:

1. **General `(Nr, Nt)` block structure, characteristic polynomial, and real spectrum (`1 ≤ Nr`)**:
   `haswmeMatrix_general_eq_fromBlocks`, `charpoly_haswmeMatrix_general`,
   `haswmeMatrix_general_charpoly_splits`, and `spectrum_haswmeMatrix_general`.
2. **Global hyperbolicity under Legendre coprimality**:
   `haswmeMatrix_general_isDiagonalizable_of_isCoprime` (`IsCoprime P'_{Nr+1} P_{Nt+1}`).
3. **Resonance obstruction to unconditional `(Nr, Nt)` diagonalizability**:
   `isRoot_zero_legendre_succ_of_even`, `haswmeMatrix_one_two_not_isDiagonalizable`, and
   `erratum_general_Nr_Nt_resonance`, showing that when `Nr` is odd and `Nt ≥ 2` is even, `0` is a
   common root of `P'_{Nr+1}` and `P_{Nt+1}`, and for `(Nr, Nt) = (1, 2)` the coupling block
   `haswmeBBlock 1 2` creates a nontrivial Jordan 2-chain at eigenvalue `vrm` under generic nonzero
   shear (even when `0 < h, 0 < g, α₁ ≠ 0`). Also proves `haswmeMatrix_zero_Nt_botRight_eq_smul_one`
   showing that when `Nr = 0`, the lower-right block is `vrm • 1` rather than `A3Mat Nt vrm α₁` for
   `α₁ ≠ 0`.
4. **Smooth initial height profile and joint intended-domain non-vacuity**:
   `smoothExpitHeight` (with `smoothExpitHeight_apply`, uniform `(1, 3)` bounds
   `smoothExpitHeight_bounds`, strict monotone increase and exact derivative
   `smoothExpitHeight_strictMono`), and `joint_intended_domain_nonvacuity` (including
   `theorem_22OrderCharPol` spectral count verification at `N = 3`, `h = smoothExpitHeight 5 = 2`).

## Main declarations

* `haswmeMatrix_general_eq_fromBlocks`, `charpoly_haswmeMatrix_general`,
  `haswmeMatrix_general_charpoly_splits`, `spectrum_haswmeMatrix_general`.
* `haswmeMatrix_general_isDiagonalizable_of_isCoprime`,
  `isRoot_zero_legendre_succ_of_even`,
  `haswmeMatrix_one_two_not_isDiagonalizable`, `erratum_general_Nr_Nt_resonance`,
  `haswmeMatrix_zero_Nt_botRight_eq_smul_one`.
* `smoothExpitHeight`, `smoothExpitHeight_apply`, `smoothExpitHeight_bounds`,
  `smoothExpitHeight_strictMono`, `joint_intended_domain_nonvacuity`.

## Source correspondence

* `axisymmetric/HASWME.tex`:
  - Section 3 (`HASWME.tex:327-329`): remark on generalizing the hyperbolic regularization to
    general `(Nr, Nθ)` axisymmetric systems.
  - Section 3.1 (`HASWME.tex:450-510, 520-532`): `theorem:eigenvaluesNN_Verbiest`,
    `22OrderCharPol`, and closing remark on general `(Nr, Nθ)` (`N_r ≠ N_θ ≠ 0`) systems.
* `axisymmetric/Numerics.tex`:
  - Section 4.3 (`Numerics.tex:261-292`, Table
    `table:setup_Smooth`, initial height `h(r, θ, 0) = 3 - 2 / (1 + exp(3(r - 5)))` at `276`).

## Formalization Notes

* `HASWME.tex:327-329` (Section 3) and `HASWME.tex:520-532` (Section 3.1): While the block
  lower-triangular structure (`1 ≤ Nr`), characteristic polynomial factorization, and
  real-eigenvalue property extend unconditionally to all `(Nr, Nt)` with `1 ≤ Nr`, global
  diagonalizability (`IsDiagonalizable`) does NOT extend unconditionally to all `Nr ≠ Nt ≠ 0`
  when `α₁ ≠ 0`: for `(Nr, Nt) = (1, 2)`, `P'_2(0) = P_3(0) = 0` so `vrm` is a shared eigenvalue
  of `hswme1DMatrix 1` and `A3Mat 2`, and `haswmeMatrix 1 2` has a nontrivial Jordan 2-block at
  eigenvalue `vrm` under generic nonzero shear (`haswmeMatrix_one_two_not_isDiagonalizable`,
  numerical witness `erratum_general_Nr_Nt_resonance`). Moreover, for `Nr = 0` and `Nt ≥ 1`, the
  lower-right block is `vrm • 1` rather than `A3Mat Nt vrm α₁` when `α₁ ≠ 0`
  (`haswmeMatrix_zero_Nt_botRight_eq_smul_one`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_07952

open Matrix Polynomial
open scoped BigOperators Matrix

/-! ### 1. General `(Nr, Nt)` block form, characteristic polynomial, and real spectrum -/

section GeneralSpectral

/-- Block lower-triangular decomposition of the general `(Nr, Nt)` HASWME system matrix whenever
`1 ≤ Nr` (`HASWME.tex:327-329, 520-532`): the diagonal blocks are `hswme1DMatrix Nr h g vrm α₁`
and `A3Mat Nt vrm α₁`. -/
theorem haswmeMatrix_general_eq_fromBlocks {Nr : ℕ} (hNr : 1 ≤ Nr) (Nt : ℕ)
    (h g vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁).submatrix
        (blockSplitEquiv Nr Nt) (blockSplitEquiv Nr Nt) =
      Matrix.fromBlocks
        (hswme1DMatrix Nr h g vrm α₁)
        0
        (haswmeBBlock Nr Nt vrm α₁ vθm γ₁)
        (A3Mat Nt vrm α₁) := by
  rw [haswmeMatrix_eq_fromBlocks, ite_eq_left hNr]

/-- When `Nr = 0`, the lower-right `(Nt + 1) × (Nt + 1)` angular block of `haswmeMatrix 0 Nt` is
`vrm • 1` (which differs from `A3Mat Nt vrm α₁` whenever `1 ≤ Nt` and `α₁ ≠ 0`, since `α₁` is
absent from the `(0, Nt)` system). -/
theorem haswmeMatrix_zero_Nt_botRight_eq_smul_one (Nt : ℕ) (h g vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix 0 Nt h g vrm α₁ vθm γ₁).submatrix
        (blockSplitEquiv 0 Nt ∘ Sum.inr) (blockSplitEquiv 0 Nt ∘ Sum.inr) =
      vrm • (1 : Matrix (Fin (Nt + 1)) (Fin (Nt + 1)) ℝ) ∧
    (1 ≤ Nt → α₁ ≠ 0 →
      (haswmeMatrix 0 Nt h g vrm α₁ vθm γ₁).submatrix
          (blockSplitEquiv 0 Nt ∘ Sum.inr) (blockSplitEquiv 0 Nt ∘ Sum.inr) ≠
        A3Mat Nt vrm α₁) := by
  have hblk : (haswmeMatrix 0 Nt h g vrm α₁ vθm γ₁).submatrix
      (blockSplitEquiv 0 Nt ∘ Sum.inr) (blockSplitEquiv 0 Nt ∘ Sum.inr) =
      A3Mat Nt vrm 0 := by
    ext i j
    have := congr_fun (congr_fun (haswmeMatrix_eq_fromBlocks 0 Nt h g vrm α₁ vθm γ₁)
      (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.submatrix_apply] using this
  have h0 : A3Mat Nt vrm 0 = vrm • (1 : Matrix (Fin (Nt + 1)) (Fin (Nt + 1)) ℝ) := by
    ext i j
    simp only [A3Mat_apply, mul_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show i.1 ≠ j.1 from fun e ↦ hij (Fin.ext e)]
  refine ⟨hblk.trans h0, fun hNt hα heq ↦ ?_⟩
  rw [hblk, h0] at heq
  have h10 := congr_fun (congr_fun heq ⟨1, by omega⟩) ⟨0, by omega⟩
  have hne10 : (⟨1, by omega⟩ : Fin (Nt + 1)) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne Nat.one_ne_zero
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hne10, ↓reduceIte, mul_zero,
    A3Mat_apply] at h10
  norm_num at h10
  exact hα h10.symm

/-- Exact characteristic polynomial of `haswmeMatrix Nr Nt` for `1 ≤ Nr` and arbitrary `Nt : ℕ`. -/
theorem charpoly_haswmeMatrix_general {Nr : ℕ} (hNr : 1 ≤ Nr) (Nt : ℕ)
    (h g vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁).charpoly =
      ((X - C vrm) ^ 2 - C (g * h + α₁ ^ 2)) *
        (A2Mat Nr α₁).charpoly.comp (X - C vrm) *
        (A3Mat Nt vrm α₁).charpoly := by
  have hre : (haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁).charpoly =
      ((haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁).submatrix
        (blockSplitEquiv Nr Nt) (blockSplitEquiv Nr Nt)).charpoly := by
    change _ = (Matrix.reindex (blockSplitEquiv Nr Nt).symm (blockSplitEquiv Nr Nt).symm
      (haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁)).charpoly
    exact (Matrix.charpoly_reindex _ _).symm
  rw [hre, haswmeMatrix_general_eq_fromBlocks hNr, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_hswme1DMatrix hNr]

/-- Splitting over `ℝ` of `(haswmeMatrix Nr Nt ...).charpoly` for ALL `(Nr, Nt)` with `1 ≤ Nr` and
`0 ≤ g * h + α₁ ^ 2` (all eigenvalues are unconditionally real). -/
theorem haswmeMatrix_general_charpoly_splits {Nr : ℕ} (hNr : 1 ≤ Nr) (Nt : ℕ) {h g α₁ : ℝ}
    (hpos : 0 ≤ g * h + α₁ ^ 2) (vrm vθm γ₁ : ℝ) :
    (haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁).charpoly.Splits := by
  rw [charpoly_haswmeMatrix_general hNr, ← charpoly_hswme1DMatrix hNr]
  exact (hswme1DMatrix_charpoly_splits hNr hpos vrm).mul (A3Mat_charpoly_splits Nt vrm α₁)

private lemma charpoly_sub_sq_eq_prod_gen (vrm c : ℝ) (hc : 0 ≤ c) :
    (X - C vrm) ^ 2 - C c =
      (X - C (vrm + Real.sqrt c)) * (X - C (vrm - Real.sqrt c)) := by
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  calc (X - C vrm) ^ 2 - C c
      = (X - C vrm) ^ 2 - C (Real.sqrt c ^ 2) := by rw [hsq]
    _ = (X - C (vrm + Real.sqrt c)) * (X - C (vrm - Real.sqrt c)) := by
        simp only [map_add, map_sub, map_pow]
        ring

private lemma derivative_legendre_succ_ne_zero_gen (N : ℕ) :
    Polynomial.derivative (Polynomial.legendre (N + 1)) ≠ 0 := by
  intro h0
  have h1 := charpoly_A2Mat_unit N
  rw [h0, mul_zero] at h1
  exact (Matrix.charpoly_monic _).ne_zero h1

private lemma charpoly_haswmeMatrix_general_eq_prod_roots {Nr : ℕ} (hNr : 1 ≤ Nr) (Nt : ℕ)
    {h g : ℝ} (hpos : 0 ≤ g * h) (vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁).charpoly =
      (({vrm + Real.sqrt (g * h + α₁ ^ 2), vrm - Real.sqrt (g * h + α₁ ^ 2)} +
          (Polynomial.derivative (Polynomial.legendre (Nr + 1))).roots.map
            (fun b ↦ vrm + b * α₁) +
          (Polynomial.legendre (Nt + 1)).roots.map (fun s ↦ vrm + s * α₁)).map
            (fun r ↦ X - C r)).prod := by
  have hnonneg : 0 ≤ g * h + α₁ ^ 2 := add_nonneg hpos (sq_nonneg α₁)
  have hcomp :
      (A2Mat Nr α₁).charpoly.comp (X - C vrm) =
        (((Polynomial.derivative (Polynomial.legendre (Nr + 1))).roots.map
          (fun b ↦ vrm + b * α₁)).map (fun r ↦ X - C r)).prod := by
    rw [charpoly_A2Mat_eq_prod_roots Nr α₁, ← Polynomial.coe_compRingHom_apply,
      map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun b _ ↦ ?_
    simp only [Function.comp_apply, Polynomial.coe_compRingHom_apply, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, map_add]
    ring
  have ha3 :
      (A3Mat Nt vrm α₁).charpoly =
        (((Polynomial.legendre (Nt + 1)).roots.map (fun s ↦ vrm + s * α₁)).map
          (fun r ↦ X - C r)).prod := by
    rw [charpoly_A3Mat_eq_prod_roots Nt vrm α₁, Multiset.map_map]
    rfl
  rw [charpoly_haswmeMatrix_general hNr, charpoly_sub_sq_eq_prod_gen vrm (g * h + α₁ ^ 2) hnonneg,
    hcomp, ha3]
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, mul_assoc]

/-- Exact real eigenvalue characterization of `haswmeMatrix Nr Nt` for `1 ≤ Nr`, arbitrary `Nt`,
and `0 ≤ g * h + α₁ ^ 2`: the eigenvalues are `vrm ± √(g h + α₁²)`, `vrm + b * α₁` with
`P'_{Nr+1}(b) = 0`, and `vrm + s * α₁` with `P_{Nt+1}(s) = 0`. -/
theorem spectrum_haswmeMatrix_general {Nr : ℕ} (hNr : 1 ≤ Nr) (Nt : ℕ) {h g α₁ : ℝ}
    (hpos : 0 ≤ g * h + α₁ ^ 2) (vrm vθm γ₁ μ : ℝ) :
    μ ∈ spectrum ℝ (haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁) ↔
      μ = vrm + Real.sqrt (g * h + α₁ ^ 2) ∨
        μ = vrm - Real.sqrt (g * h + α₁ ^ 2) ∨
        (∃ b : ℝ, (Polynomial.derivative (Polynomial.legendre (Nr + 1))).IsRoot b ∧
          |b| < 1 ∧ μ = vrm + b * α₁) ∨
        (∃ s : ℝ, (Polynomial.legendre (Nt + 1)).IsRoot s ∧
          |s| < 1 ∧ μ = vrm + s * α₁) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_haswmeMatrix_general hNr,
    charpoly_sub_sq_eq_prod_gen vrm (g * h + α₁ ^ 2) hpos,
    Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
    mul_eq_zero, mul_eq_zero, mul_eq_zero]
  simp only [or_assoc]
  have hx1 : (X - C (vrm + Real.sqrt (g * h + α₁ ^ 2))).eval μ = 0 ↔
      μ = vrm + Real.sqrt (g * h + α₁ ^ 2) := by simp [sub_eq_zero]
  have hx2 : (X - C (vrm - Real.sqrt (g * h + α₁ ^ 2))).eval μ = 0 ↔
      μ = vrm - Real.sqrt (g * h + α₁ ^ 2) := by simp [sub_eq_zero]
  have hcomp : ((A2Mat Nr α₁).charpoly.comp (X - C vrm)).eval μ = 0 ↔
      ∃ b : ℝ, (Polynomial.derivative (Polynomial.legendre (Nr + 1))).IsRoot b ∧
        |b| < 1 ∧ μ = vrm + b * α₁ := by
    have hr : ((A2Mat Nr α₁).charpoly.comp (X - C vrm)).eval μ = 0 ↔
        μ - vrm ∈ (A2Mat Nr α₁).charpoly.roots := by
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        ← Polynomial.IsRoot,
        ← Polynomial.mem_roots (Matrix.charpoly_monic (A2Mat Nr α₁)).ne_zero]
    rw [hr, roots_charpoly_A2Mat Nr α₁, Multiset.mem_map]
    constructor
    · rintro ⟨b, hb, hba⟩
      have hbr : (Polynomial.derivative (Polynomial.legendre (Nr + 1))).IsRoot b :=
        (Polynomial.mem_roots (derivative_legendre_succ_ne_zero_gen Nr)).mp hb
      exact ⟨b, hbr, abs_lt_one_of_isRoot_derivative_legendre hbr, by linarith⟩
    · rintro ⟨b, hbr, -, hμ⟩
      exact ⟨b, (Polynomial.mem_roots (derivative_legendre_succ_ne_zero_gen Nr)).mpr hbr,
        by linarith⟩
  have ha3 : (A3Mat Nt vrm α₁).charpoly.eval μ = 0 ↔
      ∃ s : ℝ, (Polynomial.legendre (Nt + 1)).IsRoot s ∧ |s| < 1 ∧ μ = vrm + s * α₁ := by
    have hr : (A3Mat Nt vrm α₁).charpoly.eval μ = 0 ↔
        μ ∈ (A3Mat Nt vrm α₁).charpoly.roots := by
      rw [← Polynomial.IsRoot,
        ← Polynomial.mem_roots (Matrix.charpoly_monic (A3Mat Nt vrm α₁)).ne_zero]
    rw [hr, roots_charpoly_A3Mat Nt vrm α₁, Multiset.mem_map]
    constructor
    · rintro ⟨s, hs, hsa⟩
      have hsr : (Polynomial.legendre (Nt + 1)).IsRoot s :=
        (Polynomial.mem_roots (Polynomial.legendre_ne_zero (Nt + 1))).mp hs
      exact ⟨s, hsr, abs_lt_one_of_isRoot_legendre hsr, hsa.symm⟩
    · rintro ⟨s, hsr, -, hμ⟩
      exact ⟨s, (Polynomial.mem_roots (Polynomial.legendre_ne_zero (Nt + 1))).mpr hsr, hμ.symm⟩
  rw [hx1, hx2, hcomp, ha3]

end GeneralSpectral

/-! ### 2. Global hyperbolicity criteria and resonance counterexamples for `(Nr, Nt)` HASWME -/

section GeneralHyperbolicityAndResonance

/-- **Global hyperbolicity of `haswmeMatrix Nr Nt` under Legendre coprimality**: whenever `1 ≤ Nr`,
`0 ≤ g * h`, `α₁ ≠ 0`, and `Polynomial.derivative (Polynomial.legendre (Nr + 1))` is coprime to
`Polynomial.legendre (Nt + 1)`, all `Nr + Nt + 3` eigenvalues of `haswmeMatrix Nr Nt` are distinct
and real, so `haswmeMatrix Nr Nt` is diagonalizable over `ℝ`. -/
theorem haswmeMatrix_general_isDiagonalizable_of_isCoprime {Nr : ℕ} (hNr : 1 ≤ Nr) (Nt : ℕ)
    (hcop : IsCoprime (Polynomial.derivative (Polynomial.legendre (Nr + 1)))
      (Polynomial.legendre (Nt + 1)))
    {h g α₁ : ℝ} (hpos : 0 ≤ g * h) (hα : α₁ ≠ 0) (vrm vθm γ₁ : ℝ) :
    (haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁).IsDiagonalizable := by
  let c : ℝ := Real.sqrt (g * h + α₁ ^ 2)
  let rts2 : Multiset ℝ :=
    (Polynomial.derivative (Polynomial.legendre (Nr + 1))).roots.map (fun b ↦ vrm + b * α₁)
  let rts3 : Multiset ℝ :=
    (Polynomial.legendre (Nt + 1)).roots.map (fun s ↦ vrm + s * α₁)
  let rts : Multiset ℝ := {vrm + c, vrm - c} + rts2 + rts3
  have hcpos : 0 < c := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hpos (sq_pos_of_ne_zero hα))
  have hcp : (haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁).charpoly = (rts.map (fun r ↦ X - C r)).prod :=
    charpoly_haswmeMatrix_general_eq_prod_roots hNr Nt hpos vrm α₁ vθm γ₁
  have hsp : (haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁).charpoly.Splits :=
    haswmeMatrix_general_charpoly_splits hNr Nt (add_nonneg hpos (sq_nonneg α₁)) vrm vθm γ₁
  have hsq_lt : ∀ {x : ℝ}, |x| < 1 → (x * α₁) ^ 2 < c ^ 2 := fun {x} hx ↦ by
    have hxb : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).mpr hx
    rw [Real.sq_sqrt (add_nonneg hpos (sq_nonneg α₁)), mul_pow]
    nlinarith [sq_pos_of_ne_zero hα]
  have hdisj2 : Disjoint ({vrm + c, vrm - c} : Multiset ℝ) rts2 := by
    refine Multiset.disjoint_left.mpr fun {x} hx1 hx2 ↦ ?_
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx2
    have hbr := (Polynomial.mem_roots (derivative_legendre_succ_ne_zero_gen Nr)).mp hb
    have hlt := hsq_lt (abs_lt_one_of_isRoot_derivative_legendre hbr)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx1
    rcases hx1 with h1 | h2
    · have : b * α₁ = c := by linarith
      rw [this] at hlt; exact lt_irrefl _ hlt
    · have : b * α₁ = -c := by linarith
      rw [this, neg_sq] at hlt; exact lt_irrefl _ hlt
  have hdisj3 : Disjoint ({vrm + c, vrm - c} + rts2 : Multiset ℝ) rts3 := by
    refine Multiset.disjoint_left.mpr fun {x} hx12 hx3 ↦ ?_
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hx3
    have hsr := (Polynomial.mem_roots (Polynomial.legendre_ne_zero (Nt + 1))).mp hs
    rcases Multiset.mem_add.mp hx12 with hx1 | hx2
    · have hlt := hsq_lt (abs_lt_one_of_isRoot_legendre hsr)
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx1
      rcases hx1 with h1 | h2
      · have : s * α₁ = c := by linarith
        rw [this] at hlt; exact lt_irrefl _ hlt
      · have : s * α₁ = -c := by linarith
        rw [this, neg_sq] at hlt; exact lt_irrefl _ hlt
    · obtain ⟨b, hb, hba⟩ := Multiset.mem_map.mp hx2
      have hbr := (Polynomial.mem_roots (derivative_legendre_succ_ne_zero_gen Nr)).mp hb
      have hbeq : b = s := mul_right_cancel₀ hα (by linarith)
      subst hbeq
      obtain ⟨u, v, huv⟩ := hcop
      have hev := congr_arg (Polynomial.eval b) huv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        hbr.eq_zero, hsr.eq_zero, mul_zero, add_zero] at hev
      exact zero_ne_one hev
  have hnd1 : ({vrm + c, vrm - c} : Multiset ℝ).Nodup := by
    simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton,
      Multiset.nodup_singleton, and_true]
    linarith
  have hnd2 : rts2.Nodup :=
    (splits_nodup_and_card_roots_derivative_legendre Nr).2.2.1.map
      ((add_right_injective vrm).comp (mul_left_injective₀ hα))
  have hnd3 : rts3.Nodup :=
    (nodup_and_card_roots_legendre Nt).2.1.map
      ((add_right_injective vrm).comp (mul_left_injective₀ hα))
  have hnodup_rts : rts.Nodup :=
    Multiset.nodup_add.mpr ⟨Multiset.nodup_add.mpr ⟨hnd1, hnd2, hdisj2⟩, hnd3, hdisj3⟩
  have hroots : (haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁).charpoly.roots = rts := by
    rw [hcp]
    exact Polynomial.roots_multiset_prod_X_sub_C rts
  have hsep : (haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁).charpoly.Separable :=
    (Polynomial.nodup_roots_iff_of_splits
      (Matrix.charpoly_monic (haswmeMatrix Nr Nt h g vrm α₁ vθm γ₁)).ne_zero hsp).mp
      (hroots ▸ hnodup_rts)
  exact Matrix.isDiagonalizable_of_squarefree_splits_aeval_eq_zero hsep.squarefree hsp
    (Matrix.aeval_self_charpoly _)

/-- For even `Nt`, `0` is a root of `Polynomial.legendre (Nt + 1)`. -/
theorem isRoot_zero_legendre_succ_of_even {Nt : ℕ} (heven : Even Nt) :
    (Polynomial.legendre (Nt + 1)).IsRoot 0 := by
  have hneg := Polynomial.legendre_eval_neg (Nt + 1) 0
  rw [neg_zero, (heven.add_odd odd_one).neg_one_pow, neg_one_mul] at hneg
  rw [Polynomial.IsRoot]
  linarith

/-- **Resonance obstruction for mixed `(Nr, Nt) = (1, 2)` HASWME**: `0` is a common root of `P'_2`
and `P_3`, so `vrm` is a shared eigenvalue of `hswme1DMatrix 1` and `A3Mat 2`, and when `α₁ ≠ 0`,
`γ₁ ≠ 0`, and `3 * (g * h) ≠ α₁ ^ 2` (for example at physical parameters `h = 1 > 0, g = 1 > 0,
vrm = 0, α₁ = 1, vθm = 0, γ₁ = 1`), `haswmeMatrix 1 2` fails to be diagonalizable over `ℝ` due to a
nontrivial Jordan 2-chain. -/
theorem haswmeMatrix_one_two_not_isDiagonalizable {h g α₁ γ₁ : ℝ} (hα : α₁ ≠ 0) (hγ : γ₁ ≠ 0)
    (hres : 3 * (g * h) ≠ α₁ ^ 2) (vrm vθm : ℝ) :
    ¬ (haswmeMatrix 1 2 h g vrm α₁ vθm γ₁).IsDiagonalizable := by
  rw [← Matrix.isDiagonalizable_submatrix_iff (blockSplitEquiv 1 2),
    haswmeMatrix_general_eq_fromBlocks le_rfl]
  let H : Matrix (Fin 3) (Fin 3) ℝ := hswme1DMatrix 1 h g vrm α₁
  let B : Matrix (Fin 3) (Fin 3) ℝ := haswmeBBlock 1 2 vrm α₁ vθm γ₁
  let Cmat : Matrix (Fin 3) (Fin 3) ℝ := A3Mat 2 vrm α₁
  let M := Matrix.fromBlocks H 0 B Cmat
  let J := M - vrm • (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ)
  let I3 : Matrix (Fin 3) (Fin 3) ℝ := 1
  let e0 : Fin 3 := 0
  let e1 : Fin 3 := 1
  let e2 : Fin 3 := 2
  let s0 : Fin 3 → ℝ := Pi.single e0 1
  let s1 : Fin 3 → ℝ := Pi.single e1 1
  let s2 : Fin 3 → ℝ := Pi.single e2 1
  let d : ℝ := g * h - α₁ ^ 2 / 3
  let u : Fin 3 → ℝ :=
    (2 * α₁ / 3) • s0 + (2 * α₁ * vrm / 3) • s1 - d • s2
  let kvec : Fin 3 → ℝ := (-2 / 5 : ℝ) • s0 + s2
  let c : ℝ := 5 * (3 * (g * h) - α₁ ^ 2) * γ₁ / 27
  have hc : c ≠ 0 := by
    dsimp [c]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hres)) hγ)
      (by norm_num)
  let w : Fin 3 → ℝ :=
    (2 * vθm * α₁ / 3) • s0 + ((3 * (g * h) + 5 * α₁ ^ 2) * γ₁ / (9 * α₁)) • s1
  have hHe0 : ∀ i : Fin 3, ((H - vrm • I3) *ᵥ s0) i = H i e0 - (vrm • I3) i e0 := fun i ↦ by
    dsimp [s0]; rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
  have hHe1 : ∀ i : Fin 3, ((H - vrm • I3) *ᵥ s1) i = H i e1 - (vrm • I3) i e1 := fun i ↦ by
    dsimp [s1]; rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
  have hHe2 : ∀ i : Fin 3, ((H - vrm • I3) *ᵥ s2) i = H i e2 - (vrm • I3) i e2 := fun i ↦ by
    dsimp [s2]; rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
  have hHu : (H - vrm • I3) *ᵥ u = 0 := by
    ext i
    change ((H - vrm • I3) *ᵥ u) i = 0
    dsimp [u]
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hHe0, hHe1, hHe2]
    fin_cases i
    · change (2 * α₁ / 3) * (H e0 e0 - (vrm • I3) e0 e0) +
          (2 * α₁ * vrm / 3) * (H e0 e1 - (vrm • I3) e0 e1) -
          d * (H e0 e2 - (vrm • I3) e0 e2) = 0
      simp only [H, I3, e0, e1, e2, d, hswme1DMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num; ring
    · change (2 * α₁ / 3) * (H e1 e0 - (vrm • I3) e1 e0) +
          (2 * α₁ * vrm / 3) * (H e1 e1 - (vrm • I3) e1 e1) -
          d * (H e1 e2 - (vrm • I3) e1 e2) = 0
      simp only [H, I3, e0, e1, e2, d, hswme1DMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num; ring
    · change (2 * α₁ / 3) * (H e2 e0 - (vrm • I3) e2 e0) +
          (2 * α₁ * vrm / 3) * (H e2 e1 - (vrm • I3) e2 e1) -
          d * (H e2 e2 - (vrm • I3) e2 e2) = 0
      simp only [H, I3, e0, e1, e2, d, hswme1DMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num; ring
  have hBe0 : ∀ j : Fin 3, (B *ᵥ s0) j = B j e0 := fun j ↦ by
    dsimp [s0]; rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
  have hBe1 : ∀ j : Fin 3, (B *ᵥ s1) j = B j e1 := fun j ↦ by
    dsimp [s1]; rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
  have hBe2 : ∀ j : Fin 3, (B *ᵥ s2) j = B j e2 := fun j ↦ by
    dsimp [s2]; rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
  have hCe0 : ∀ j : Fin 3, ((Cmat - vrm • I3) *ᵥ s0) j = Cmat j e0 - (vrm • I3) j e0 := fun j ↦ by
    dsimp [s0]; rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
  have hCe1 : ∀ j : Fin 3, ((Cmat - vrm • I3) *ᵥ s1) j = Cmat j e1 - (vrm • I3) j e1 := fun j ↦ by
    dsimp [s1]; rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
  have hCe2 : ∀ j : Fin 3, ((Cmat - vrm • I3) *ᵥ s2) j = Cmat j e2 - (vrm • I3) j e2 := fun j ↦ by
    dsimp [s2]; rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
  have hCw_plus_Bu :
      B *ᵥ u + (Cmat - vrm • I3) *ᵥ w = c • kvec := by
    ext j
    dsimp [u, w, kvec]
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hBe0, hBe1, hBe2,
      hCe0, hCe1]
    fin_cases j
    · change (2 * α₁ / 3) * B e0 e0 + (2 * α₁ * vrm / 3) * B e0 e1 - d * B e0 e2 +
          ((2 * vθm * α₁ / 3) * (Cmat e0 e0 - (vrm • I3) e0 e0) +
            ((3 * (g * h) + 5 * α₁ ^ 2) * γ₁ / (9 * α₁)) *
              (Cmat e0 e1 - (vrm • I3) e0 e1)) =
          c * ((-2 / 5) * s0 e0 + s2 e0)
      simp only [B, Cmat, I3, s0, s2, e0, e1, e2, c, d, haswmeBBlock_apply, A3Mat_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue, Fin.val_zero, Fin.val_one,
        Fin.val_two, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      norm_num
      field_simp [hα]
      ring
    · change (2 * α₁ / 3) * B e1 e0 + (2 * α₁ * vrm / 3) * B e1 e1 - d * B e1 e2 +
          ((2 * vθm * α₁ / 3) * (Cmat e1 e0 - (vrm • I3) e1 e0) +
            ((3 * (g * h) + 5 * α₁ ^ 2) * γ₁ / (9 * α₁)) *
              (Cmat e1 e1 - (vrm • I3) e1 e1)) =
          c * ((-2 / 5) * s0 e1 + s2 e1)
      simp only [B, Cmat, I3, s0, s2, e0, e1, e2, c, d, haswmeBBlock_apply, A3Mat_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue, Fin.val_zero, Fin.val_one,
        Fin.val_two, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      norm_num
      ring
    · change (2 * α₁ / 3) * B e2 e0 + (2 * α₁ * vrm / 3) * B e2 e1 - d * B e2 e2 +
          ((2 * vθm * α₁ / 3) * (Cmat e2 e0 - (vrm • I3) e2 e0) +
            ((3 * (g * h) + 5 * α₁ ^ 2) * γ₁ / (9 * α₁)) *
              (Cmat e2 e1 - (vrm • I3) e2 e1)) =
          c * ((-2 / 5) * s0 e2 + s2 e2)
      simp only [B, Cmat, I3, s0, s2, e0, e1, e2, c, d, haswmeBBlock_apply, A3Mat_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue, Fin.val_zero, Fin.val_one,
        Fin.val_two, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      norm_num
      field_simp [hα]
      ring
  have hCk : (Cmat - vrm • I3) *ᵥ (c • kvec) = 0 := by
    ext j
    change (((Cmat - vrm • I3) *ᵥ (c • kvec)) j) = 0
    dsimp [kvec]
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hCe0, hCe2]
    fin_cases j
    · change c * ((-2 / 5) * (Cmat e0 e0 - (vrm • I3) e0 e0) + (Cmat e0 e2 - (vrm • I3) e0 e2)) = 0
      simp only [Cmat, I3, e0, e2, A3Mat_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.isValue, Fin.val_zero, Fin.val_two]
      norm_num
    · change c * ((-2 / 5) * (Cmat e1 e0 - (vrm • I3) e1 e0) + (Cmat e1 e2 - (vrm • I3) e1 e2)) = 0
      simp only [Cmat, I3, e0, e1, e2, A3Mat_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
    · change c * ((-2 / 5) * (Cmat e2 e0 - (vrm • I3) e2 e0) + (Cmat e2 e2 - (vrm • I3) e2 e2)) = 0
      simp only [Cmat, I3, e0, e2, A3Mat_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.isValue, Fin.val_zero, Fin.val_two]
      norm_num
  have hJ_blocks : J = Matrix.fromBlocks (H - vrm • I3) 0 B (Cmat - vrm • I3) := by
    ext (i | i) (j | j) <;>
      simp [J, M, I3, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq]
  have h1 : J *ᵥ Sum.elim u w = Sum.elim (0 : Fin 3 → ℝ) (c • kvec) := by
    rw [hJ_blocks, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      hHu, Matrix.zero_mulVec, add_zero, hCw_plus_Bu]
  refine not_isDiagonalizable_of_sub_smul_sq_mulVec_zero vrm (Sum.elim u w) ?_ ?_
  · intro hz
    have h0 := congr_fun hz (Sum.inr e0)
    change (J *ᵥ Sum.elim u w) (Sum.inr e0) = 0 at h0
    rw [h1, Sum.elim_inr] at h0
    dsimp [kvec, s0, s2] at h0
    simp only [e0, e2, Fin.isValue, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2)] at h0
    exact hc (by linarith)
  · change J *ᵥ (J *ᵥ Sum.elim u w) = 0
    have h2 : J *ᵥ Sum.elim (0 : Fin 3 → ℝ) (c • kvec) =
        Sum.elim (0 : Fin 3 → ℝ) (0 : Fin 3 → ℝ) := by
      rw [hJ_blocks, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.mulVec_zero, Matrix.zero_mulVec, Matrix.mulVec_zero, hCk, add_zero]
    rw [h1, h2]
    ext (i | j) <;> rfl

/-- Explicit numerical instance of `haswmeMatrix_one_two_not_isDiagonalizable` on strictly positive
physical parameters `h = 1 > 0, g = 1 > 0, vrm = 0, α₁ = 1 ≠ 0, vθm = 0, γ₁ = 1 ≠ 0`
(`HASWME.tex:520-532`, Section 3.1): all 6 eigenvalues are real (`±√2, ±√(3/5), 0, 0`), yet
`haswmeMatrix 1 2` is not diagonalizable over `ℝ`. -/
theorem erratum_general_Nr_Nt_resonance :
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 ∧
      (haswmeMatrix 1 2 1 1 0 1 0 1).charpoly.Splits ∧
      ¬ (haswmeMatrix 1 2 1 1 0 1 0 1).IsDiagonalizable :=
  ⟨one_pos, one_ne_zero,
    haswmeMatrix_general_charpoly_splits le_rfl 2 (by norm_num) 0 0 1,
    haswmeMatrix_one_two_not_isDiagonalizable one_ne_zero one_ne_zero (by norm_num) 0 0⟩

end GeneralHyperbolicityAndResonance

/-! ### 3. Smooth initial height profile and joint intended-domain non-vacuity -/

section SmoothSetupAndNonvacuity

/-- Smooth sigmoid initial water height `h(r, θ, 0) = 3 - 2 / (1 + exp (3 * (r - 5)))`
for the smooth axisymmetric test case (`Numerics.tex:276`, Section 4.3, `table:setup_Smooth`). -/
def smoothExpitHeight (r : ℝ) : ℝ :=
  3 - 2 / (1 + Real.exp (3 * (r - 5)))

/-- Definitional unfolding of `smoothExpitHeight`. -/
@[simp, grind =]
theorem smoothExpitHeight_apply (r : ℝ) :
    smoothExpitHeight r = 3 - 2 / (1 + Real.exp (3 * (r - 5))) := rfl

/-- Everywhere on `ℝ`, the smooth sigmoid initial height satisfies `1 < h(r) < 3` (in particular
`0 < h(r)` everywhere on `[1, 8]`), and at the midpoint `r = 5` equals `2`. -/
theorem smoothExpitHeight_bounds (r : ℝ) :
    1 < smoothExpitHeight r ∧ smoothExpitHeight r < 3 ∧ smoothExpitHeight 5 = 2 := by
  have hexp : 0 < Real.exp (3 * (r - 5)) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (3 * (r - 5)) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [smoothExpitHeight_apply]
    have hdiv : 2 / (1 + Real.exp (3 * (r - 5))) < 2 := by
      rw [div_lt_iff₀ hden]
      linarith
    linarith
  · rw [smoothExpitHeight_apply]
    have hdiv : 0 < 2 / (1 + Real.exp (3 * (r - 5))) := div_pos (by norm_num) hden
    linarith
  · rw [smoothExpitHeight_apply, show (3 : ℝ) * (5 - 5) = 0 by norm_num, Real.exp_zero]
    norm_num

/-- Strict monotone increase and exact derivative of `smoothExpitHeight`. -/
theorem smoothExpitHeight_strictMono :
    StrictMono smoothExpitHeight ∧
      ∀ r : ℝ, HasDerivAt smoothExpitHeight
        (6 * Real.exp (3 * (r - 5)) / (1 + Real.exp (3 * (r - 5))) ^ 2) r := by
  refine ⟨fun r₁ r₂ hr ↦ ?_, fun r ↦ ?_⟩
  · have hexp : Real.exp (3 * (r₁ - 5)) < Real.exp (3 * (r₂ - 5)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hdiv : 2 / (1 + Real.exp (3 * (r₂ - 5))) < 2 / (1 + Real.exp (3 * (r₁ - 5))) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    rw [smoothExpitHeight_apply, smoothExpitHeight_apply]
    linarith
  · have hlin : HasDerivAt (fun x : ℝ ↦ 3 * (x - 5)) 3 r := by
      simpa using ((hasDerivAt_id r).sub_const 5).const_mul 3
    have hexp : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (3 * (x - 5)))
        (Real.exp (3 * (r - 5)) * 3) r := by
      simpa using (Real.hasDerivAt_exp _).comp r hlin |>.const_add 1
    have hden_ne : 1 + Real.exp (3 * (r - 5)) ≠ 0 := by positivity
    have hquot : HasDerivAt (fun x : ℝ ↦ 2 / (1 + Real.exp (3 * (x - 5))))
        (-6 * Real.exp (3 * (r - 5)) / (1 + Real.exp (3 * (r - 5))) ^ 2) r := by
      have h := (hasDerivAt_const r (2 : ℝ)).div hexp hden_ne
      convert h using 1
      ring
    exact (hquot.const_sub (3 : ℝ)).congr_deriv (by ring)

/-- **Joint intended-domain non-vacuity check**: instantiates the main structural, characteristic
polynomial, spectral, and global hyperbolicity theorems simultaneously on a concrete non-degenerate
order-3 axisymmetric flow state (`N = 3`, positive depth `h = smoothExpitHeight 5 = 2 > 0`,
gravity `g = 981 / 100 > 0`, nonzero radial and angular mean velocities `vrm = 3 / 2`,
`vθm = 4 / 5`, and nonzero linear vertical shear moments `α₁ = 1 / 2 ≠ 0`, `γ₁ = -3 / 10 ≠ 0`),
including `theorem_22OrderCharPol`'s distinct-eigenvalue count `2 * N + 3`. -/
theorem joint_intended_domain_nonvacuity :
    let N : ℕ := 3;
    let h : ℝ := smoothExpitHeight 5;
    let g : ℝ := 981 / 100;
    let vrm : ℝ := 3 / 2;
    let α₁ : ℝ := 1 / 2;
    let vθm : ℝ := 4 / 5;
    let γ₁ : ℝ := -3 / 10;
    1 ≤ N ∧ Odd N ∧ 0 < h ∧ 0 < g ∧ α₁ ≠ 0 ∧ γ₁ ≠ 0 ∧
      (haswmeMatrix N 0 h g vrm α₁ vθm γ₁).charpoly.Splits ∧
      (haswmeMatrix N 0 h g vrm α₁ vθm γ₁).IsDiagonalizable ∧
      Module.finrank ℝ
        (Module.End.eigenspace (haswmeMatrix N 0 h g vrm α₁ vθm γ₁).toLin' vrm) = 2 ∧
      (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly.Splits ∧
      (haswmeMatrix N N h g vrm α₁ vθm γ₁).IsDiagonalizable ∧
      (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly.roots.toFinset.card = 2 * N + 3 ∧
      ¬ (haswmeMatrix N N h g vrm 0 vθm γ₁).IsDiagonalizable := by
  intro N h g vrm α₁ vθm γ₁
  have hh : h = 2 := (smoothExpitHeight_bounds 5).2.2
  have hh_pos : 0 < h := by rw [hh]; norm_num
  have hg_pos : 0 < g := by dsimp [g]; norm_num
  have hgh : 0 ≤ g * h := mul_nonneg hg_pos.le hh_pos.le
  have hgh_a : 0 ≤ g * h + α₁ ^ 2 := add_nonneg hgh (sq_nonneg α₁)
  have hα : α₁ ≠ 0 := by dsimp [α₁]; norm_num
  have hγ : γ₁ ≠ 0 := by dsimp [γ₁]; norm_num
  have hN1 : 1 ≤ N := by decide
  have hNodd : Odd N := ⟨1, rfl⟩
  have h22 := theorem_22OrderCharPol hN1 hgh hα vrm vθm γ₁
  exact ⟨hN1, hNodd, hh_pos, hg_pos, hα, hγ,
    haswmeMatrix_N0_charpoly_splits hN1 hgh_a vrm vθm γ₁,
    haswmeMatrix_N0_isDiagonalizable_of_alpha_ne_zero hN1 hgh hα vrm vθm γ₁,
    finrank_eigenspace_vrm_haswmeMatrix_N0_of_odd hN1 hNodd hgh hα vrm vθm γ₁,
    haswmeMatrix_NN_charpoly_splits hN1 hgh_a vrm vθm γ₁,
    h22.1,
    h22.2.2.2.1,
    haswmeMatrix_NN_not_isDiagonalizable_of_alpha_zero_gamma_ne_zero hN1 h g vrm vθm hγ⟩

end SmoothSetupAndNonvacuity

end Papers.arxiv_2302_07952
