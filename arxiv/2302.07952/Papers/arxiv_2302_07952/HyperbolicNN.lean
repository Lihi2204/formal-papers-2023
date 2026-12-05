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

public import Papers.arxiv_2302_07952.HyperbolicBlockForm

import Mathlib.Data.Matrix.Basis
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Global Hyperbolicity and `α₁ = 0` Classification of the `(N, N)` HASWME System

Formalizes in Lean under standard Lean axioms the global hyperbolicity theorem, `α₁ = 0` Jordan
obstruction and multiplicity analysis, and `(1, 1)` ASWME analysis from Section 3 and Section 3.1
of `axisymmetric/HASWME.tex` (`arXiv:2302.07952v2`):

1. **Global hyperbolicity for `1 ≤ N`, `0 ≤ g * h`, and `α₁ ≠ 0`**: Proves
   `haswmeMatrix_NN_isDiagonalizable_of_alpha_ne_zero` and the combined Theorem `22OrderCharPol`
   (`theorem_22OrderCharPol`, `HASWME.tex:490-510`), combining real diagonalizability, the
   Legendre-polynomial characteristic polynomial factorization `charpoly_haswmeMatrix_NN_legendre`
   (`\eqref{NNcharpol_Bauerle}`), pairwise distinctness of all `2 * N + 3` eigenvalues, a strictly
   monotone enumeration of `spectrum ℝ (haswmeMatrix N N ...)`, and the Rolle-interlaced root
   parameterization `spectrum_haswmeMatrix_NN_exists_strictMono`.
2. **Full `α₁ = 0` classification and multiplicity analysis**: Proves
   `rootMultiplicity_vrm_haswmeMatrix_NN_alpha_zero` (algebraic multiplicity `2 * N + 1` of `vrm`
   when `α₁ = 0 ∧ 0 < g * h`), proves `haswmeMatrix_NN_isDiagonalizable_of_alpha_zero_gamma_zero`
   when `α₁ = 0 ∧ γ₁ = 0 ∧ 0 < g * h`, proves
   `haswmeMatrix_NN_not_isDiagonalizable_of_alpha_zero_gamma_ne_zero` for ALL `1 ≤ N` when
   `α₁ = 0 ∧ γ₁ ≠ 0` (even when `0 < g * h`), proves
   `haswmeMatrix_NN_not_isDiagonalizable_of_mul_zero` when `g * h = 0 ∧ α₁ = 0`, and combines these
   into the exact equivalence `haswmeMatrix_NN_isDiagonalizable_iff` (`HASWME.tex:384, 516-518`).
3. **Qualification of `(1, 1)` ASWME global hyperbolicity**: Proves
   `aswmeMatrix_one_one_isDiagonalizable` under `α 1 ≠ 0 ∨ (0 < g * h ∧ γ 1 = 0)` and exhibits the
   counterexample `aswmeMatrix_one_one_not_isDiagonalizable_of_gamma_ne` at `α 1 = 0, γ 1 ≠ 0`
   (`HASWME.tex:300-310`).

## Main declarations

* `haswmeMatrix_NN_isDiagonalizable_of_alpha_ne_zero`, `theorem_22OrderCharPol`.
* `rootMultiplicity_vrm_haswmeMatrix_NN_alpha_zero`,
  `haswmeMatrix_NN_isDiagonalizable_of_alpha_zero_gamma_zero`,
  `not_isDiagonalizable_of_sub_smul_sq_mulVec_zero`,
  `haswmeMatrix_NN_not_isDiagonalizable_of_alpha_zero_gamma_ne_zero`,
  `haswmeMatrix_NN_not_isDiagonalizable_of_mul_zero`, `haswmeMatrix_NN_isDiagonalizable_iff`.
* `aswmeMatrix_one_one_isDiagonalizable`,
  `aswmeMatrix_one_one_not_isDiagonalizable_of_gamma_ne`.

## Source correspondence

* `axisymmetric/HASWME.tex`:
  - Section 3 (`HASWME.tex:300-310`): first-order `(1, 1)` ASWME global hyperbolicity statement.
  - Section 3.1 (`HASWME.tex:384, 488-518`): note on `\cite{Bauerle_Rotational}` requiring `α₁ ≠ 0`
    (`384`), distinctness motivation (`488`), Theorem `22OrderCharPol` (`490-510`,
    `\eqref{NNcharpol_Bauerle}`, `\eqref{eigenvalues1}`–`\eqref{eigenvalues2}`), and Remark
    `remark:multiplicity_NNHASWME` (`516-518`).

## Formalization Notes

* `HASWME.tex:300-310` (Section 3): The claim that the first-order `(1, 1)` ASWME system is
  globally hyperbolic requires `α 1 ≠ 0 ∨ (0 < g * h ∧ γ 1 = 0)` when `0 ≤ g * h`; at `α 1 = 0`
  and `γ 1 ≠ 0` it fails diagonalizability even for `0 < g * h`
  (`aswmeMatrix_one_one_not_isDiagonalizable_of_gamma_ne`). (Furthermore, setting `α₂ = 0` in
  `\eqref{eq:charpol22}` at `HASWME.tex:300-308` yields seven `(2, 2)` roots rather than five
  `(1, 1)` eigenvalues; see `erratum_one_one_alpha2_zero_roots` in `LowOrderAndErrata.lean`.)
* `HASWME.tex:490-510` (Section 3.1, Theorem `22OrderCharPol`): The characteristic polynomial
  factorization `\eqref{NNcharpol_Bauerle}` and real diagonalizability for `α₁ ≠ 0` implicitly
  assume `1 ≤ N` (at `N = 0`, `α₁` does not appear; see `charpoly_haswmeMatrix_NN_zero`) and
  `0 ≤ g * h` (without `0 ≤ g * h`, `g * h + α₁ ^ 2` may be negative or collide with
  `(s_i * α₁) ^ 2`).
* `HASWME.tex:384, 516-518` (Section 3.1, Remark `remark:multiplicity_NNHASWME`): At `α₁ = 0`,
  `haswmeMatrix N N` remains diagonalizable when `0 < g * h` and `γ₁ = 0`
  (`haswmeMatrix_NN_isDiagonalizable_of_alpha_zero_gamma_zero`), and fails diagonalizability for
  `1 ≤ N` precisely when `γ₁ ≠ 0 ∨ g * h = 0` (`haswmeMatrix_NN_isDiagonalizable_iff`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_07952

open Matrix Polynomial
open scoped BigOperators Matrix

/-! ### 1. Global hyperbolicity for `1 ≤ N`, `0 ≤ g * h`, and `α₁ ≠ 0` -/

section HyperbolicityNN

private lemma charpoly_sub_sq_eq_prod_of_nonneg'' (vrm c : ℝ) (hc : 0 ≤ c) :
    (X - C vrm) ^ 2 - C c =
      (X - C (vrm + Real.sqrt c)) * (X - C (vrm - Real.sqrt c)) := by
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  calc (X - C vrm) ^ 2 - C c
      = (X - C vrm) ^ 2 - C (Real.sqrt c ^ 2) := by rw [hsq]
    _ = (X - C (vrm + Real.sqrt c)) * (X - C (vrm - Real.sqrt c)) := by
        simp only [map_add, map_sub, map_pow]
        ring

private lemma derivative_legendre_succ_ne_zero_nn (N : ℕ) :
    Polynomial.derivative (Polynomial.legendre (N + 1)) ≠ 0 := by
  intro h0
  have h1 := charpoly_A2Mat_unit N
  rw [h0, mul_zero] at h1
  exact (Matrix.charpoly_monic _).ne_zero h1

private lemma charpoly_haswmeMatrix_NN_eq_prod_roots {N : ℕ} (hN : 1 ≤ N) {h g : ℝ}
    (hpos : 0 ≤ g * h) (vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly =
      (({vrm + Real.sqrt (g * h + α₁ ^ 2), vrm - Real.sqrt (g * h + α₁ ^ 2)} +
          (Polynomial.derivative (Polynomial.legendre (N + 1))).roots.map
            (fun b ↦ vrm + b * α₁) +
          (Polynomial.legendre (N + 1)).roots.map (fun s ↦ vrm + s * α₁)).map
            (fun r ↦ X - C r)).prod := by
  have hnonneg : 0 ≤ g * h + α₁ ^ 2 := add_nonneg hpos (sq_nonneg α₁)
  have hcomp :
      (A2Mat N α₁).charpoly.comp (X - C vrm) =
        (((Polynomial.derivative (Polynomial.legendre (N + 1))).roots.map
          (fun b ↦ vrm + b * α₁)).map (fun r ↦ X - C r)).prod := by
    rw [charpoly_A2Mat_eq_prod_roots N α₁, ← Polynomial.coe_compRingHom_apply,
      map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun b _ ↦ ?_
    simp only [Function.comp_apply, Polynomial.coe_compRingHom_apply, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, map_add]
    ring
  have ha3 :
      (A3Mat N vrm α₁).charpoly =
        (((Polynomial.legendre (N + 1)).roots.map (fun s ↦ vrm + s * α₁)).map
          (fun r ↦ X - C r)).prod := by
    rw [charpoly_A3Mat_eq_prod_roots N vrm α₁, Multiset.map_map]
    rfl
  rw [charpoly_haswmeMatrix_NN hN, charpoly_sub_sq_eq_prod_of_nonneg'' vrm (g * h + α₁ ^ 2) hnonneg,
    hcomp, ha3]
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, mul_assoc]

private lemma haswmeMatrix_NN_charpoly_splits_nodup_card {N : ℕ} (hN : 1 ≤ N) {h g α₁ : ℝ}
    (hpos : 0 ≤ g * h) (hα : α₁ ≠ 0) (vrm vθm γ₁ : ℝ) :
    (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly.Splits ∧
      (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly.roots.Nodup ∧
      (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly.roots.card = 2 * N + 3 := by
  let c : ℝ := Real.sqrt (g * h + α₁ ^ 2)
  let rts2 : Multiset ℝ :=
    (Polynomial.derivative (Polynomial.legendre (N + 1))).roots.map (fun b ↦ vrm + b * α₁)
  let rts3 : Multiset ℝ :=
    (Polynomial.legendre (N + 1)).roots.map (fun s ↦ vrm + s * α₁)
  let rts : Multiset ℝ := {vrm + c, vrm - c} + rts2 + rts3
  have hcpos : 0 < c := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hpos (sq_pos_of_ne_zero hα))
  have hcp : (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly = (rts.map (fun r ↦ X - C r)).prod :=
    charpoly_haswmeMatrix_NN_eq_prod_roots hN hpos vrm α₁ vθm γ₁
  have hsp : (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly.Splits :=
    haswmeMatrix_NN_charpoly_splits hN (add_nonneg hpos (sq_nonneg α₁)) vrm vθm γ₁
  have hsq_lt : ∀ {x : ℝ}, |x| < 1 → (x * α₁) ^ 2 < c ^ 2 := fun {x} hx ↦ by
    have hxb : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).mpr hx
    rw [Real.sq_sqrt (add_nonneg hpos (sq_nonneg α₁)), mul_pow]
    nlinarith [sq_pos_of_ne_zero hα]
  have hdisj2 : Disjoint ({vrm + c, vrm - c} : Multiset ℝ) rts2 := by
    refine Multiset.disjoint_left.mpr fun {x} hx1 hx2 ↦ ?_
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx2
    have hbr := (Polynomial.mem_roots (derivative_legendre_succ_ne_zero_nn N)).mp hb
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
    have hsr := (Polynomial.mem_roots (Polynomial.legendre_ne_zero (N + 1))).mp hs
    rcases Multiset.mem_add.mp hx12 with hx1 | hx2
    · have hlt := hsq_lt (abs_lt_one_of_isRoot_legendre hsr)
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx1
      rcases hx1 with h1 | h2
      · have : s * α₁ = c := by linarith
        rw [this] at hlt; exact lt_irrefl _ hlt
      · have : s * α₁ = -c := by linarith
        rw [this, neg_sq] at hlt; exact lt_irrefl _ hlt
    · obtain ⟨b, hb, hba⟩ := Multiset.mem_map.mp hx2
      have hbr := (Polynomial.mem_roots (derivative_legendre_succ_ne_zero_nn N)).mp hb
      have hbeq : b = s := mul_right_cancel₀ hα (by linarith)
      exact ne_of_isRoot_derivative_legendre_of_isRoot_legendre hbr hsr hbeq
  have hnd1 : ({vrm + c, vrm - c} : Multiset ℝ).Nodup := by
    simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton,
      Multiset.nodup_singleton, and_true]
    linarith
  have hnd2 : rts2.Nodup :=
    (splits_nodup_and_card_roots_derivative_legendre N).2.2.1.map
      ((add_right_injective vrm).comp (mul_left_injective₀ hα))
  have hnd3 : rts3.Nodup :=
    (nodup_and_card_roots_legendre N).2.1.map
      ((add_right_injective vrm).comp (mul_left_injective₀ hα))
  have hnodup_rts : rts.Nodup :=
    Multiset.nodup_add.mpr ⟨Multiset.nodup_add.mpr ⟨hnd1, hnd2, hdisj2⟩, hnd3, hdisj3⟩
  have hroots : (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly.roots = rts := by
    rw [hcp]
    exact Polynomial.roots_multiset_prod_X_sub_C rts
  have hcard : rts.card = 2 * N + 3 := by
    dsimp [rts, rts2, rts3]
    rw [Multiset.card_add, Multiset.card_add, Multiset.card_cons, Multiset.card_singleton,
      Multiset.card_map, Multiset.card_map,
      (splits_nodup_and_card_roots_derivative_legendre N).2.2.2,
      (nodup_and_card_roots_legendre N).2.2]
    omega
  exact ⟨hsp, hroots ▸ hnodup_rts, hroots ▸ hcard⟩

/-- **Global hyperbolicity for `(N, N)` HASWME (`1 ≤ N`, `0 ≤ g * h`, `α₁ ≠ 0`)**
(`HASWME.tex:490-510`, Theorem `22OrderCharPol`): all `2 * N + 3` eigenvalues are pairwise distinct
and real, so `haswmeMatrix N N` is diagonalizable over `ℝ`. -/
theorem haswmeMatrix_NN_isDiagonalizable_of_alpha_ne_zero {N : ℕ} (hN : 1 ≤ N) {h g α₁ : ℝ}
    (hpos : 0 ≤ g * h) (hα : α₁ ≠ 0) (vrm vθm γ₁ : ℝ) :
    (haswmeMatrix N N h g vrm α₁ vθm γ₁).IsDiagonalizable := by
  obtain ⟨hsp, hnd, -⟩ :=
    haswmeMatrix_NN_charpoly_splits_nodup_card hN hpos hα vrm vθm γ₁
  have hsep : (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly.Separable :=
    (Polynomial.nodup_roots_iff_of_splits
      (Matrix.charpoly_monic (haswmeMatrix N N h g vrm α₁ vθm γ₁)).ne_zero hsp).mp hnd
  exact Matrix.isDiagonalizable_of_squarefree_splits_aeval_eq_zero hsep.squarefree hsp
    (Matrix.aeval_self_charpoly _)

/-- **Theorem `22OrderCharPol` (`HASWME.tex:490-510`, Section 3.1)**: for `1 ≤ N`, `0 ≤ g * h`,
and `α₁ ≠ 0`, the `(N, N)` HASWME matrix `haswmeMatrix N N h g vrm α₁ vθm γ₁` is diagonalizable
over `ℝ` (globally hyperbolic), its characteristic polynomial factors into the Legendre
expression `\eqref{NNcharpol_Bauerle}` (see also `charpoly_haswmeMatrix_NN_legendre_eval` for
pointwise evaluation), all `2 * N + 3` eigenvalues are pairwise distinct and real (enumerated by a
strictly monotone map `Fin (2 * N + 3) → ℝ`), and `spectrum ℝ` is generated by
`vrm ± √(g * h + α₁ ^ 2)` together with strictly monotone interlacing roots `b` of `P'_{N+1}`
and `s` of `P_{N+1}` in `(-1, 1)` (`\eqref{eigenvalues1}`–`\eqref{eigenvalues2}`). -/
theorem theorem_22OrderCharPol {N : ℕ} (hN : 1 ≤ N) {h g α₁ : ℝ} (hpos : 0 ≤ g * h)
    (hα : α₁ ≠ 0) (vrm vθm γ₁ : ℝ) :
    (haswmeMatrix N N h g vrm α₁ vθm γ₁).IsDiagonalizable ∧
    (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly =
      C ((N.factorial : ℝ) * ((N + 1).factorial : ℝ) /
          ((Nat.doubleFactorial (2 * N + 1) : ℝ) ^ 2) * α₁ ^ (2 * N + 1)) *
        (Polynomial.derivative (Polynomial.legendre (N + 1))).comp (C α₁⁻¹ * (X - C vrm)) *
        (Polynomial.legendre (N + 1)).comp (C α₁⁻¹ * (X - C vrm)) *
        ((X - C vrm) ^ 2 - C (g * h + α₁ ^ 2)) ∧
    (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly.roots.Nodup ∧
    (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly.roots.toFinset.card = 2 * N + 3 ∧
    (∃ eig : Fin (2 * N + 3) → ℝ,
      StrictMono eig ∧
      Set.range eig = spectrum ℝ (haswmeMatrix N N h g vrm α₁ vθm γ₁)) ∧
    ∃ (b : Fin N → ℝ) (s : Fin (N + 1) → ℝ),
      StrictMono b ∧ StrictMono s ∧
      (∀ i : Fin N, (Polynomial.derivative (Polynomial.legendre (N + 1))).IsRoot (b i) ∧
        b i ∈ Set.Ioo (-1) 1) ∧
      (∀ j : Fin (N + 1), (Polynomial.legendre (N + 1)).IsRoot (s j) ∧
        s j ∈ Set.Ioo (-1) 1) ∧
      (∀ i : Fin N, s i.castSucc < b i ∧ b i < s i.succ) ∧
      spectrum ℝ (haswmeMatrix N N h g vrm α₁ vθm γ₁) =
        {vrm + Real.sqrt (g * h + α₁ ^ 2), vrm - Real.sqrt (g * h + α₁ ^ 2)} ∪
          Set.range (fun i ↦ vrm + b i * α₁) ∪
          Set.range (fun j ↦ vrm + s j * α₁) := by
  obtain ⟨_, hnd, hcard_roots⟩ :=
    haswmeMatrix_NN_charpoly_splits_nodup_card hN hpos hα vrm vθm γ₁
  have hcard :
      (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly.roots.toFinset.card = 2 * N + 3 := by
    rw [Multiset.toFinset_card_of_nodup hnd, hcard_roots]
  let eigEmb : Fin (2 * N + 3) ↪o ℝ :=
    (haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly.roots.toFinset.orderEmbOfFin hcard
  have heig_range : Set.range eigEmb = spectrum ℝ (haswmeMatrix N N h g vrm α₁ vθm γ₁) := by
    have hrange :
        Set.range eigEmb =
          ((haswmeMatrix N N h g vrm α₁ vθm γ₁).charpoly.roots.toFinset : Set ℝ) :=
      Finset.range_orderEmbOfFin _ hcard
    rw [hrange]
    ext μ
    simp only [Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots (Matrix.charpoly_monic (haswmeMatrix N N h g vrm α₁ vθm γ₁)).ne_zero,
      Matrix.mem_spectrum_iff_isRoot_charpoly]
  exact ⟨haswmeMatrix_NN_isDiagonalizable_of_alpha_ne_zero hN hpos hα vrm vθm γ₁,
    charpoly_haswmeMatrix_NN_legendre hN h g vrm hα vθm γ₁,
    hnd, hcard, ⟨eigEmb, eigEmb.strictMono, heig_range⟩,
    spectrum_haswmeMatrix_NN_exists_strictMono hN (add_nonneg hpos (sq_nonneg α₁)) vrm vθm γ₁⟩

/-! ### 2. Full `α₁ = 0` classification and degeneracy obstructions -/

/-- **Algebraic multiplicity of `vrm` at `α₁ = 0`** (`HASWME.tex:516-518`, Remark
`remark:multiplicity_NNHASWME`): when `1 ≤ N`, `α₁ = 0`, and `0 < g * h`, all `2 * N + 1`
convective eigenvalues of `haswmeMatrix N N` collide at `vrm`, giving `vrm` algebraic multiplicity
`2 * N + 1`. -/
theorem rootMultiplicity_vrm_haswmeMatrix_NN_alpha_zero {N : ℕ} (hN : 1 ≤ N) {h g : ℝ}
    (hpos : 0 < g * h) (vrm vθm γ₁ : ℝ) :
    (haswmeMatrix N N h g vrm 0 vθm γ₁).charpoly.rootMultiplicity vrm = 2 * N + 1 := by
  let c : ℝ := Real.sqrt (g * h + 0 ^ 2)
  have hcpos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  let rts2 : Multiset ℝ :=
    (Polynomial.derivative (Polynomial.legendre (N + 1))).roots.map (fun b ↦ vrm + b * 0)
  let rts3 : Multiset ℝ :=
    (Polynomial.legendre (N + 1)).roots.map (fun s ↦ vrm + s * 0)
  let rts : Multiset ℝ := {vrm + c, vrm - c} + rts2 + rts3
  have hcp : (haswmeMatrix N N h g vrm 0 vθm γ₁).charpoly = (rts.map (fun r ↦ X - C r)).prod :=
    charpoly_haswmeMatrix_NN_eq_prod_roots hN hpos.le vrm 0 vθm γ₁
  have hroots : (haswmeMatrix N N h g vrm 0 vθm γ₁).charpoly.roots = rts := by
    rw [hcp]
    exact Polynomial.roots_multiset_prod_X_sub_C rts
  rw [← Polynomial.count_roots, hroots]
  have hnot1 : vrm ∉ ({vrm + c, vrm - c} : Multiset ℝ) := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro (h1 | h2) <;> linarith
  have hc1 : ({vrm + c, vrm - c} : Multiset ℝ).count vrm = 0 :=
    Multiset.count_eq_zero.mpr hnot1
  have hmap2 : rts2 =
      Multiset.replicate (Polynomial.derivative (Polynomial.legendre (N + 1))).roots.card vrm := by
    dsimp [rts2]
    simp [Multiset.map_const']
  have hmap3 : rts3 =
      Multiset.replicate (Polynomial.legendre (N + 1)).roots.card vrm := by
    dsimp [rts3]
    simp [Multiset.map_const']
  change ({vrm + c, vrm - c} + rts2 + rts3).count vrm = 2 * N + 1
  rw [Multiset.count_add, Multiset.count_add, hc1, hmap2, hmap3, Multiset.count_replicate_self,
    Multiset.count_replicate_self, (splits_nodup_and_card_roots_derivative_legendre N).2.2.2,
    (nodup_and_card_roots_legendre N).2.2]
  omega

/-- When `α₁ = 0`, `γ₁ = 0`, and `0 < g * h`, `haswmeMatrix N N` is diagonalizable over `ℝ` for
every `N : ℕ` (clarifying `HASWME.tex:384` and `remark:multiplicity_NNHASWME` at
`HASWME.tex:516-518`). -/
theorem haswmeMatrix_NN_isDiagonalizable_of_alpha_zero_gamma_zero (N : ℕ) {h g : ℝ}
    (hpos : 0 < g * h) (vrm vθm : ℝ) :
    (haswmeMatrix N N h g vrm 0 vθm 0).IsDiagonalizable := by
  rw [← Matrix.isDiagonalizable_submatrix_iff (blockSplitEquiv N N), haswmeMatrix_eq_fromBlocks]
  have h1d : (hswme1DMatrix N h g vrm 0).IsDiagonalizable :=
    hswme1DMatrix_isDiagonalizable_of_pos_alpha_zero N hpos vrm
  obtain ⟨b, d, hbd⟩ := Matrix.isDiagonalizable_iff_exists_basis.mp h1d
  let H := hswme1DMatrix N h g vrm 0
  let B : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ := haswmeBBlock N N vrm 0 vθm 0
  let Cmat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := A3Mat N vrm (if 1 ≤ N then 0 else 0)
  have hCmat : Cmat = vrm • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by
    ext i j
    simp only [Cmat, A3Mat_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_self,
      mul_zero]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun hv ↦ hij (Fin.ext hv)
      simp [hij, hne]
  have hB_row : ∀ (row : Fin (N + 1)) (v : Fin (N + 2) → ℝ),
      (B *ᵥ v) row = if row.1 = 0 then (-vrm * vθm) * v ⟨0, by omega⟩ + vθm * v ⟨1, by omega⟩
        else 0 := by
    intro row v
    rcases eq_or_ne row.1 0 with hr0 | hr0
    · rw [ite_eq_left hr0, Matrix.mulVec, dotProduct,
        Finset.sum_eq_add (⟨0, by omega⟩ : Fin (N + 2)) (⟨1, by omega⟩ : Fin (N + 2))
          (by simp)
          (fun col _ hne ↦ by
            have hc0 : col.1 ≠ 0 := fun e ↦ hne.1 (Fin.ext e)
            have hc1 : col.1 ≠ 1 := fun e ↦ hne.2 (Fin.ext e)
            simp [B, haswmeBBlock_apply, hr0, hc0, hc1])
          (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [B, haswmeBBlock_apply, hr0]
    · rw [ite_eq_right hr0, Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun col _ ↦ by
        simp [B, haswmeBBlock_apply, hr0]
  have hH_row0 : ∀ k : Fin (N + 2), (H *ᵥ b k) ⟨0, by omega⟩ = b k ⟨1, by omega⟩ := by
    intro k
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨1, by omega⟩
      (fun col _ h1 ↦ by
        have hc1 : col.1 ≠ 1 := fun e ↦ h1 (Fin.ext e)
        simp [H, hswme1DMatrix_apply, hc1])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [H, hswme1DMatrix_apply]
  let coeff : Fin (N + 2) → ℝ := fun k ↦
    if d k = vrm then 0
    else ((-vrm * vθm) * b k ⟨0, by omega⟩ + vθm * b k ⟨1, by omega⟩) / (d k - vrm)
  let cvec : Fin (N + 2) → Fin (N + 1) → ℝ := fun k j ↦
    if j.1 = 0 then coeff k else 0
  let w : Fin (N + 2) ⊕ Fin (N + 1) → (Fin (N + 2) ⊕ Fin (N + 1) → ℝ) := fun x ↦
    match x with
    | Sum.inl k => Sum.elim (b k) (cvec k)
    | Sum.inr j => Sum.elim 0 (Pi.single j 1)
  let ev : Fin (N + 2) ⊕ Fin (N + 1) → ℝ := Sum.elim d (fun _ ↦ vrm)
  have heig : ∀ x, Matrix.fromBlocks H 0 B Cmat *ᵥ w x = ev x • w x := by
    rintro (k | j)
    · rw [Matrix.fromBlocks_mulVec]
      ext (i | r)
      · simp only [w, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero,
          Sum.elim_inl, Pi.smul_apply, smul_eq_mul, ev]
        exact congrFun (hbd k) i
      · simp only [w, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, ev]
        rw [hB_row r (b k), hCmat, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
          smul_eq_mul]
        rcases eq_or_ne r.1 0 with hr0 | hr0
        · simp only [hr0, ↓reduceIte, cvec, Sum.elim_inl]
          by_cases hdk : d k = vrm
          · have hrow0 : b k ⟨1, by omega⟩ = vrm * b k ⟨0, by omega⟩ := by
              have := congrFun (hbd k) ⟨0, by omega⟩
              rw [hH_row0 k] at this
              simpa [hdk] using this
            have hnum0 : (-vrm * vθm) * b k ⟨0, by omega⟩ + vθm * b k ⟨1, by omega⟩ = 0 := by
              rw [hrow0]; ring
            simp only [coeff, hdk, ↓reduceIte, mul_zero, add_zero]
            linear_combination hnum0
          · simp only [coeff, hdk, ↓reduceIte]
            field_simp [sub_ne_zero.mpr hdk]
            ring
        · simp [cvec, hr0, show r ≠ 0 from fun e ↦ hr0 (congrArg Fin.val e)]
    · dsimp only [w, ev]
      rw [Matrix.fromBlocks_mulVec]
      ext (i | r)
      · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, Matrix.zero_mulVec,
          add_zero, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          mul_zero]
      · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, zero_add, hCmat,
          Matrix.smul_mulVec, Matrix.one_mulVec, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    have h_inl_comb : ∑ k : Fin (N + 2), g (Sum.inl k) • b k = 0 := by
      ext i
      have hsum := congrFun hg (Sum.inl i)
      simp only [Finset.sum_apply, Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, w, Sum.elim_inl, mul_zero, Finset.sum_const_zero, add_zero] at hsum
      simpa using hsum
    have hg_inl : ∀ k : Fin (N + 2), g (Sum.inl k) = 0 :=
      (Fintype.linearIndependent_iff.mp b.linearIndependent) _ h_inl_comb
    cases x with
    | inl k => exact hg_inl k
    | inr j =>
      have hsum := congrFun hg (Sum.inr j)
      simp only [Finset.sum_apply, Fintype.sum_sum_type, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, hg_inl, zero_mul, Finset.sum_const_zero, zero_add, w, Sum.elim_inr,
        Pi.single_apply] at hsum
      simpa using hsum
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range w) :=
    (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans (by simp))).ge
  let bw : Module.Basis (Fin (N + 2) ⊕ Fin (N + 1)) ℝ (Fin (N + 2) ⊕ Fin (N + 1) → ℝ) :=
    Module.Basis.mk hli hsp
  refine Matrix.isDiagonalizable_iff_exists_basis.mpr ⟨bw, ev, fun x ↦ ?_⟩
  change Matrix.fromBlocks H 0 B Cmat *ᵥ bw x = ev x • bw x
  rw [Module.Basis.coe_mk]
  exact heig x

/-- A real matrix `A` cannot be diagonalizable if `A - vrm • 1` maps a vector `y` to a nonzero
vector `J *ᵥ y` in the kernel of `A - vrm • 1` (a nontrivial Jordan 2-chain). -/
theorem not_isDiagonalizable_of_sub_smul_sq_mulVec_zero {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (vrm : ℝ) (y : n → ℝ)
    (hne : (A - vrm • (1 : Matrix n n ℝ)) *ᵥ y ≠ 0)
    (hsq : (A - vrm • (1 : Matrix n n ℝ)) *ᵥ ((A - vrm • (1 : Matrix n n ℝ)) *ᵥ y) = 0) :
    ¬ A.IsDiagonalizable := by
  intro hdiag
  let J := A - vrm • (1 : Matrix n n ℝ)
  have hJdiag : J.IsDiagonalizable := hdiag.sub_smul_one vrm
  obtain ⟨u, d, hu⟩ := hJdiag
  let U : Matrix n n ℝ := (u : Matrix n n ℝ)
  let Uinv : Matrix n n ℝ := ((u⁻¹ : GL n ℝ) : Matrix n n ℝ)
  have hUU : U * Uinv = 1 := u.mul_inv
  have hUU' : Uinv * U = 1 := u.inv_mul
  have hhu : Uinv * J * U = Matrix.diagonal d := hu
  have hJ_eq : J = U * Matrix.diagonal d * Uinv := by
    calc J = (U * Uinv) * J * (U * Uinv) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uinv * J * U) * Uinv := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * Uinv := by rw [hhu]
  let z : n → ℝ := Uinv *ᵥ y
  have hJy : J *ᵥ y = U *ᵥ (Matrix.diagonal d *ᵥ z) := by
    rw [hJ_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hJ2y : J *ᵥ (J *ᵥ y) = U *ᵥ (Matrix.diagonal (fun i ↦ d i ^ 2) *ᵥ z) := by
    rw [hJy, hJ_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc _ Uinv U, hUU', Matrix.mul_one]
    have hmul : (U * Matrix.diagonal d) *ᵥ (Matrix.diagonal d *ᵥ z) =
        U *ᵥ (Matrix.diagonal d *ᵥ (Matrix.diagonal d *ᵥ z)) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    have hdiag2 : Matrix.diagonal d *ᵥ (Matrix.diagonal d *ᵥ z) =
        Matrix.diagonal (fun i ↦ d i ^ 2) *ᵥ z := by
      rw [Matrix.mulVec_mulVec, Matrix.diagonal_mul_diagonal]
      congr 2; ext i; ring
    rw [hmul, hdiag2]
  have hz2 : U *ᵥ (Matrix.diagonal (fun i ↦ d i ^ 2) *ᵥ z) = 0 := hJ2y ▸ hsq
  have hdz2 : Matrix.diagonal (fun i ↦ d i ^ 2) *ᵥ z = 0 := by
    have hmul := congrArg (Uinv *ᵥ ·) hz2
    rw [Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hmul
  have hdz : Matrix.diagonal d *ᵥ z = 0 := by
    ext i
    have hi := congr_fun hdz2 i
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hi ⊢
    have hsq0 : (d i * z i) ^ 2 = 0 := by
      calc (d i * z i) ^ 2 = (d i ^ 2 * z i) * z i := by ring
        _ = 0 * z i := by rw [hi]
        _ = 0 := zero_mul _
    exact sq_eq_zero_iff.mp hsq0
  apply hne
  change J *ᵥ y = 0
  rw [hJy, hdz, Matrix.mulVec_zero]

private lemma fromBlocks_sub_smul_one {n m : Type*} [DecidableEq n] [DecidableEq m]
    (H : Matrix n n ℝ) (B : Matrix m n ℝ) (Cmat : Matrix m m ℝ) (vrm : ℝ) :
    Matrix.fromBlocks H 0 B Cmat - vrm • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) =
      Matrix.fromBlocks (H - vrm • (1 : Matrix n n ℝ)) 0 B (Cmat - vrm • (1 : Matrix m m ℝ)) := by
  ext (i | i) (j | j) <;>
    simp [Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq]

/-- **Obstruction at `α₁ = 0` when `γ₁ ≠ 0`** (`HASWME.tex:384` and `516-518`, Remark
`remark:multiplicity_NNHASWME`): for every `1 ≤ N` and ANY physical parameters `(h, g, vrm, vθm)`
(even `0 < g * h`), `haswmeMatrix N N h g vrm 0 vθm γ₁` is NOT diagonalizable. -/
theorem haswmeMatrix_NN_not_isDiagonalizable_of_alpha_zero_gamma_ne_zero {N : ℕ} (hN : 1 ≤ N)
    (h g vrm vθm : ℝ) {γ₁ : ℝ} (hγ : γ₁ ≠ 0) :
    ¬ (haswmeMatrix N N h g vrm 0 vθm γ₁).IsDiagonalizable := by
  rw [← Matrix.isDiagonalizable_submatrix_iff (blockSplitEquiv N N), haswmeMatrix_eq_fromBlocks]
  let H := hswme1DMatrix N h g vrm 0
  let B := haswmeBBlock N N vrm 0 vθm γ₁
  let Cmat := A3Mat N vrm (if 1 ≤ N then 0 else 0)
  let M := Matrix.fromBlocks H 0 B Cmat
  let J := M - vrm • (1 : Matrix (Fin (N + 2) ⊕ Fin (N + 1)) (Fin (N + 2) ⊕ Fin (N + 1)) ℝ)
  let e2 : Fin (N + 2) := ⟨2, by omega⟩
  let z0 : Fin (N + 1) → ℝ := 0
  have hCmat : Cmat = vrm • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by
    ext i j
    simp only [Cmat, A3Mat_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_self,
      mul_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show i.1 ≠ j.1 from fun hv ↦ hij (Fin.ext hv)]
  have hJ_blocks : J = Matrix.fromBlocks
      (H - vrm • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)) 0 B 0 := by
    dsimp [J, M]
    rw [fromBlocks_sub_smul_one, hCmat, sub_self]
  have hHe2 : (H - vrm • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)) *ᵥ Pi.single e2 1 = 0 := by
    ext row
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
    change H row e2 - (vrm • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)) row e2 = 0
    simp only [H, hswme1DMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rcases eq_or_ne row.1 0 with hr0 | hr0
    · have hne : row ≠ e2 := fun e ↦ by have := congrArg Fin.val e; dsimp [e2] at this; omega
      simp [hr0, hne, e2]
    · rcases eq_or_ne row.1 1 with hr1 | hr1
      · have hne : row ≠ e2 := fun e ↦ by have := congrArg Fin.val e; dsimp [e2] at this; omega
        simp [hr1, hne, e2]
      · by_cases hrc : row = e2
        · rw [hrc]; simp [e2]
        · have hne_val : row.1 ≠ 2 := fun hv ↦ hrc (Fin.ext hv)
          simp [hr0, hr1, hrc, hne_val, e2]
  have hBe2_0 : (B *ᵥ Pi.single e2 1) ⟨0, by omega⟩ = γ₁ / 3 := by
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
    change haswmeBBlock N N vrm 0 vθm γ₁ ⟨0, by omega⟩ e2 = γ₁ / 3
    rw [haswmeBBlock_apply]
    simp [e2, hN]
  have h1 : J *ᵥ Sum.elim (Pi.single e2 1) z0 =
      Sum.elim (0 : Fin (N + 2) → ℝ) (B *ᵥ Pi.single e2 1) := by
    rw [hJ_blocks, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      hHe2, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, add_zero]
  refine not_isDiagonalizable_of_sub_smul_sq_mulVec_zero vrm (Sum.elim (Pi.single e2 1) z0) ?_ ?_
  · intro hz
    have h0 := congr_fun hz (Sum.inr ⟨0, by omega⟩)
    change (J *ᵥ Sum.elim (Pi.single e2 1) z0) (Sum.inr ⟨0, by omega⟩) = 0 at h0
    rw [h1, Sum.elim_inr, hBe2_0] at h0
    exact hγ (by linarith)
  · change J *ᵥ (J *ᵥ Sum.elim (Pi.single e2 1) z0) = 0
    rw [h1, hJ_blocks, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.mulVec_zero, Matrix.zero_mulVec, Matrix.mulVec_zero, Matrix.zero_mulVec, add_zero,
      add_zero]
    ext (i | j) <;> rfl

/-- **Degeneracy obstruction at `g * h = 0` and `α₁ = 0`** (`HASWME.tex:516-518`, Remark
`remark:multiplicity_NNHASWME`): when `g * h = 0` and `α₁ = 0`, `haswmeMatrix N N` is not
diagonalizable for any `N : ℕ` and any `γ₁ : ℝ`. -/
theorem haswmeMatrix_NN_not_isDiagonalizable_of_mul_zero (N : ℕ) {h g : ℝ} (hgh : g * h = 0)
    (vrm vθm γ₁ : ℝ) :
    ¬ (haswmeMatrix N N h g vrm 0 vθm γ₁).IsDiagonalizable := by
  by_cases hN : N = 0
  · subst hN
    exact haswmeMatrix_zero_not_isDiagonalizable_of_mul_eq_zero hgh vrm 0 vθm γ₁
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
    by_cases hγ : γ₁ = 0
    · subst hγ
      rw [← Matrix.isDiagonalizable_submatrix_iff (blockSplitEquiv N N), haswmeMatrix_eq_fromBlocks]
      let H := hswme1DMatrix N h g vrm 0
      let B := haswmeBBlock N N vrm 0 vθm 0
      let Cmat := A3Mat N vrm (if 1 ≤ N then 0 else 0)
      let M := Matrix.fromBlocks H 0 B Cmat
      let J := M - vrm • (1 : Matrix (Fin (N + 2) ⊕ Fin (N + 1)) (Fin (N + 2) ⊕ Fin (N + 1)) ℝ)
      let e0 : Fin (N + 2) := ⟨0, by omega⟩
      let e1 : Fin (N + 2) := ⟨1, by omega⟩
      let z0 : Fin (N + 1) → ℝ := 0
      have hne01 : e0 ≠ e1 := Fin.ne_of_val_ne (by dsimp [e0, e1]; exact Nat.zero_ne_one)
      have hne10 : e1 ≠ e0 := hne01.symm
      have hCmat : Cmat = vrm • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by
        ext i j
        simp only [Cmat, A3Mat_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_self,
          mul_zero]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, show i.1 ≠ j.1 from fun hv ↦ hij (Fin.ext hv)]
      have hJ_blocks : J = Matrix.fromBlocks
          (H - vrm • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)) 0 B 0 := by
        dsimp [J, M]
        rw [fromBlocks_sub_smul_one, hCmat, sub_self]
      have hHe1 : (H - vrm • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)) *ᵥ Pi.single e1 1 =
          Pi.single e0 1 + vrm • Pi.single e1 1 := by
        ext row
        rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        change H row e1 - (vrm • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)) row e1 = _
        simp only [H, hswme1DMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rcases eq_or_ne row.1 0 with hr0 | hr0
        · have heq0 : row = e0 := Fin.ext hr0
          rw [heq0, Pi.single_eq_same, Pi.single_eq_of_ne hne01, ite_eq_right hne01]
          dsimp [e0, e1]; norm_num
        · rcases eq_or_ne row.1 1 with hr1 | hr1
          · have heq1 : row = e1 := Fin.ext hr1
            rw [heq1, Pi.single_eq_of_ne hne10, Pi.single_eq_same, ite_eq_left rfl]
            dsimp [e1]; ring
          · have hne0 : row ≠ e0 := fun e ↦ hr0 (congrArg Fin.val e)
            have hne1 : row ≠ e1 := fun e ↦ hr1 (congrArg Fin.val e)
            rw [Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, ite_eq_right hne1,
              ite_eq_right hr0, ite_eq_right hr1]
            dsimp [e1]; norm_num
      have hHe0 : (H - vrm • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)) *ᵥ Pi.single e0 1 =
          (-vrm) • Pi.single e0 1 + (-vrm ^ 2) • Pi.single e1 1 := by
        ext row
        rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.add_apply, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        change H row e0 - (vrm • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)) row e0 = _
        simp only [H, hswme1DMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rcases eq_or_ne row.1 0 with hr0 | hr0
        · have heq0 : row = e0 := Fin.ext hr0
          rw [heq0, Pi.single_eq_same, Pi.single_eq_of_ne hne01, ite_eq_left rfl]
          dsimp [e0]; ring
        · rcases eq_or_ne row.1 1 with hr1 | hr1
          · have heq1 : row = e1 := Fin.ext hr1
            rw [heq1, Pi.single_eq_of_ne hne10, Pi.single_eq_same, ite_eq_right hne10]
            dsimp [e0, e1]; simp [hgh]
          · have hne0 : row ≠ e0 := fun e ↦ hr0 (congrArg Fin.val e)
            have hne1 : row ≠ e1 := fun e ↦ hr1 (congrArg Fin.val e)
            rw [Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, ite_eq_right hne0,
              ite_eq_right hr0, ite_eq_right hr1]
            dsimp [e0]; norm_num
      have hBe0 : ∀ r : Fin (N + 1), (B *ᵥ Pi.single e0 1) r = B r e0 := fun r ↦ by
        rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
      have hBe1 : ∀ r : Fin (N + 1), (B *ᵥ Pi.single e1 1) r = B r e1 := fun r ↦ by
        rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
      have hB_vec : B *ᵥ (Pi.single e0 1 + vrm • Pi.single e1 1) = 0 := by
        ext r
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul, hBe0, hBe1]
        change haswmeBBlock N N vrm 0 vθm 0 r e0 + vrm * haswmeBBlock N N vrm 0 vθm 0 r e1 = 0
        rw [haswmeBBlock_apply, haswmeBBlock_apply]
        rcases eq_or_ne r.1 0 with hr0 | hr0
        · simp only [hr0, e0, e1, ↓reduceIte, zero_mul, zero_div, ite_self, sub_zero,
            show (1 : ℕ) ≠ 0 by decide]
          ring
        · simp [hr0, e0, e1]
      have h1 : J *ᵥ Sum.elim (Pi.single e1 1) z0 =
          Sum.elim (Pi.single e0 1 + vrm • Pi.single e1 1) (B *ᵥ Pi.single e1 1) := by
        rw [hJ_blocks, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
          hHe1, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, add_zero]
      refine not_isDiagonalizable_of_sub_smul_sq_mulVec_zero vrm (Sum.elim (Pi.single e1 1) z0)
        ?_ ?_
      · intro hz
        have h0 := congr_fun hz (Sum.inl e0)
        change (J *ᵥ Sum.elim (Pi.single e1 1) z0) (Sum.inl e0) = 0 at h0
        rw [h1, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne hne01] at h0
        norm_num at h0
      · change J *ᵥ (J *ᵥ Sum.elim (Pi.single e1 1) z0) = 0
        have hH2 : (H - vrm • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ)) *ᵥ
            (Pi.single e0 1 + vrm • Pi.single e1 1) = 0 := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hHe0, hHe1]
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          ring
        rw [h1, hJ_blocks, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
          hH2, hB_vec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, add_zero]
        ext (i | j) <;> rfl
    · exact haswmeMatrix_NN_not_isDiagonalizable_of_alpha_zero_gamma_ne_zero hN1 h g vrm vθm hγ

/-- **Exact necessary and sufficient condition for global hyperbolicity of `haswmeMatrix N N`**
(`1 ≤ N`, `0 ≤ g * h`; refining `HASWME.tex:384` and `490-518`): diagonalizable over `ℝ` if and
only if `α₁ ≠ 0 ∨ (0 < g * h ∧ γ₁ = 0)`. -/
theorem haswmeMatrix_NN_isDiagonalizable_iff {N : ℕ} (hN : 1 ≤ N) {h g : ℝ} (hpos : 0 ≤ g * h)
    (vrm α₁ vθm γ₁ : ℝ) :
    (haswmeMatrix N N h g vrm α₁ vθm γ₁).IsDiagonalizable ↔ α₁ ≠ 0 ∨ (0 < g * h ∧ γ₁ = 0) := by
  refine ⟨fun hdiag ↦ ?_, fun hcond ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨rfl, hrest⟩ := hnot
    by_cases hstrict : 0 < g * h
    · exact haswmeMatrix_NN_not_isDiagonalizable_of_alpha_zero_gamma_ne_zero hN h g vrm vθm
        (hrest hstrict) hdiag
    · have hgh : g * h = 0 := le_antisymm (not_lt.mp hstrict) hpos
      exact haswmeMatrix_NN_not_isDiagonalizable_of_mul_zero N hgh vrm vθm γ₁ hdiag
  · by_cases hα : α₁ = 0
    · subst hα
      rcases hcond with h0 | ⟨hstrict, rfl⟩
      · exact absurd rfl h0
      · exact haswmeMatrix_NN_isDiagonalizable_of_alpha_zero_gamma_zero N hstrict vrm vθm
    · exact haswmeMatrix_NN_isDiagonalizable_of_alpha_ne_zero hN hpos hα vrm vθm γ₁

/-- Global hyperbolicity of the unregularized `(1, 1)` ASWME system matrix (`HASWME.tex:300-310`,
Section 3) whenever `0 ≤ g * h` and either `α 1 ≠ 0` or `0 < g * h ∧ γ 1 = 0`. -/
theorem aswmeMatrix_one_one_isDiagonalizable {h g : ℝ} (hpos : 0 ≤ g * h) (vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) (hnondeg : α 1 ≠ 0 ∨ (0 < g * h ∧ γ 1 = 0)) :
    (aswmeMatrix 1 1 h g vrm α vθm γ).IsDiagonalizable := by
  rw [aswmeMatrix_one_one_eq_haswme]
  exact (haswmeMatrix_NN_isDiagonalizable_iff le_rfl hpos vrm (α 1) vθm (γ 1)).mpr hnondeg

/-- Explicit counterexample showing that the `(1, 1)` ASWME system (`HASWME.tex:300-310`,
Section 3) fails diagonalizability when `α 1 = 0` and `γ 1 ≠ 0` (even when `0 < g * h`). -/
theorem aswmeMatrix_one_one_not_isDiagonalizable_of_gamma_ne (h g vrm vθm : ℝ)
    {α γ : ℕ → ℝ} (hα : α 1 = 0) (hγ : γ 1 ≠ 0) :
    ¬ (aswmeMatrix 1 1 h g vrm α vθm γ).IsDiagonalizable := by
  rw [aswmeMatrix_one_one_eq_haswme, hα]
  exact haswmeMatrix_NN_not_isDiagonalizable_of_alpha_zero_gamma_ne_zero le_rfl h g vrm vθm hγ

end HyperbolicityNN

end Papers.arxiv_2302_07952
