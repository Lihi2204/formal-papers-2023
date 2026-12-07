module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Bhattacharjya, Hermie Monterde,
   Hiranmoy Pal, "Quantum walks on blow-up graphs", arXiv:2308.13887 (v2),
   https://arxiv.org/abs/2308.13887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Papers.arxiv_2308_13887.Basic

import Mathlib.Data.Nat.Prime.Basic

/-!
# Quantum State Transfer on Blow-Ups of Complete Graphs and Cycles

This module formalizes Section 7 of Bikash Bhattacharjya, Hermie Monterde, and Hiranmoy Pal,
*Quantum walks on blow-up graphs* (`arXiv:2308.13887v2`).

## Main declarations

- **Complete graph spectrum & supports**:
  `Papers.arxiv_2308_13887.spectralProj_completeGraph_top`,
  `Papers.arxiv_2308_13887.spectralProj_completeGraph_neg_one`,
  `Papers.arxiv_2308_13887.roots_charpoly_completeGraph`,
  `Papers.arxiv_2308_13887.eigenvalueSupport_completeGraph`,
  `Papers.arxiv_2308_13887.zero_notMem_eigenvalueSupport_completeGraph`.
- **Theorem 6**:
  `Papers.arxiv_2308_13887.hasPerfectStateTransferAt_blowUp_two_completeGraph_iff`,
  `Papers.arxiv_2308_13887.hasPerfectStateTransfer_blowUp_two_completeGraph_iff`,
  `Papers.arxiv_2308_13887.hasPerfectStateTransfer_blowUp_two_completeGraph_fiber_iff`.
- **Cycle graph supports, Theorem 7 & Remark**:
  `Papers.arxiv_2308_13887.eigenvalueSupport_cycleGraph`,
  `Papers.arxiv_2308_13887.cos_mem_eigenvalueSupport_cycleGraph`,
  `Papers.arxiv_2308_13887.not_hasPrettyGoodStateTransfer_blowUp_two_cycleGraph`,
  `Papers.arxiv_2308_13887.not_hasPerfectStateTransfer_blowUp_two_cycleGraph`,
  `Papers.arxiv_2308_13887.hasPerfectStateTransferAt_cycleGraph_four`,
  `Papers.arxiv_2308_13887.hasPerfectStateTransfer_cycleGraph_four`.

## Source correspondence

Corresponds to `arXiv_Version_2.tex` (`arXiv:2308.13887v2`):
- Section 7 (`\label{qstgs}`, Theorem 6 / `\label{cg}`): complete graph spectral projections,
  eigenvalue supports, and characterization of PST at `π / 2` and at arbitrary times on
  `blowUp 2 (⊤ : SimpleGraph (Fin m))`.
- Section 7 (Theorem 7 & Remark): vertex eigenvalue supports of `cycleGraph n`, nonexistence
  of PGST (and PST) on `blowUp 2 (cycleGraph n)` for all `n ≥ 3`, and PST between antipodal
  vertices of `cycleGraph 4` at `π / 2`.

## Formalization Notes

None in Section 7.
-/

public section

open Filter SimpleGraph
open scoped Matrix Topology

namespace Papers.arxiv_2308_13887

/-! ### 1. Complete Graphs (`\label{cg}`, Theorem 6) -/

section CompleteGraph

private noncomputable def completeAllOnes (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun _ _ ↦ 1

private lemma adjMatrix_completeGraph_eq (m : ℕ) :
    (⊤ : SimpleGraph (Fin m)).adjMatrix ℝ = completeAllOnes m - 1 := by
  ext u v; by_cases huv : u = v <;> simp [completeAllOnes, adjMatrix_apply, huv]

private lemma completeAllOnes_mul_self (m : ℕ) :
    completeAllOnes m * completeAllOnes m = (m : ℝ) • completeAllOnes m := by
  ext u v; simp [completeAllOnes, Matrix.mul_apply]

private lemma spectralProj_eq_of_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ} {P : Matrix V V ℝ}
    (hP_symm : P.IsSymm) (hAP : G.adjMatrix ℝ * P = θ • P)
    (hfix : ∀ z : V → ℝ, G.adjMatrix ℝ *ᵥ z = θ • z → P *ᵥ z = z) :
    G.spectralProj θ = P := by
  ext u v
  have hcol := G.spectralProj_mulVec_eq_of_eigenvector
    (θ := θ) (v := Pi.single v 1) (w := P *ᵥ Pi.single v 1)
    (by rw [Matrix.mulVec_mulVec, hAP, Matrix.smul_mulVec])
    (fun z hz ↦ by
      rw [sub_dotProduct, ← hP_symm.eq, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        hfix z hz, sub_self])
  simpa [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hcol u

/-- The spectral projection of the complete graph `K_m` (`2 ≤ m`) onto `m - 1` is `(1 / m) J_m`. -/
theorem spectralProj_completeGraph_top {m : ℕ} (hm : 2 ≤ m) :
    (⊤ : SimpleGraph (Fin m)).spectralProj ((m : ℝ) - 1) =
      ((1 : ℝ) / m) • Matrix.of fun _ _ ↦ 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine spectralProj_eq_of_isSymm (⊤ : SimpleGraph (Fin m)) (by ext u v; rfl) ?_ ?_
  · rw [show (Matrix.of fun _ _ ↦ (1 : ℝ)) = completeAllOnes m from rfl, adjMatrix_completeGraph_eq,
      Matrix.mul_smul, sub_mul, one_mul, completeAllOnes_mul_self]
    ext u v
    simp only [Matrix.sub_apply, Matrix.smul_apply, completeAllOnes, Matrix.of_apply, smul_eq_mul]
    field_simp
  · intro z hz
    have hJz : completeAllOnes m *ᵥ z = (m : ℝ) • z := by
      rw [adjMatrix_completeGraph_eq, Matrix.sub_mulVec, Matrix.one_mulVec] at hz
      ext i; have hi := congrFun hz i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
    rw [show (Matrix.of fun _ _ ↦ (1 : ℝ)) = completeAllOnes m from rfl, Matrix.smul_mulVec, hJz,
      smul_smul, show ((1 : ℝ) / m) * (m : ℝ) = 1 by field_simp, one_smul]

/-- The spectral projection of the complete graph `K_m` (`2 ≤ m`) onto `-1` is
`I_m - (1 / m) J_m`. -/
theorem spectralProj_completeGraph_neg_one {m : ℕ} (hm : 2 ≤ m) :
    (⊤ : SimpleGraph (Fin m)).spectralProj (-1) =
      1 - ((1 : ℝ) / m) • Matrix.of fun _ _ ↦ 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine spectralProj_eq_of_isSymm (⊤ : SimpleGraph (Fin m))
    (by ext u v; by_cases huv : u = v <;> simp [huv, eq_comm]) ?_ ?_
  · rw [show (Matrix.of fun _ _ ↦ (1 : ℝ)) = completeAllOnes m from rfl, adjMatrix_completeGraph_eq,
      mul_sub, mul_one, Matrix.mul_smul, sub_mul, one_mul, completeAllOnes_mul_self]
    ext u v; by_cases huv : u = v <;>
      simp [Matrix.sub_apply, huv, completeAllOnes, smul_eq_mul] <;> field_simp <;> ring
  · intro z hz
    have hJz : completeAllOnes m *ᵥ z = 0 := by
      rw [adjMatrix_completeGraph_eq, Matrix.sub_mulVec, Matrix.one_mulVec] at hz
      ext i; have hi := congrFun hz i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith
    rw [show (Matrix.of fun _ _ ↦ (1 : ℝ)) = completeAllOnes m from rfl, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, hJz, smul_zero, sub_zero]

private lemma spectralProj_completeGraph_eq_zero {m : ℕ} (hm : 2 ≤ m) {θ : ℝ}
    (hne1 : θ ≠ (m : ℝ) - 1) (hne2 : θ ≠ -1) :
    (⊤ : SimpleGraph (Fin m)).spectralProj θ = 0 := by
  have hsum : (⊤ : SimpleGraph (Fin m)).spectralProj ((m : ℝ) - 1) +
      (⊤ : SimpleGraph (Fin m)).spectralProj (-1) = 1 := by
    rw [spectralProj_completeGraph_top hm, spectralProj_completeGraph_neg_one hm, add_sub_cancel]
  calc (⊤ : SimpleGraph (Fin m)).spectralProj θ
      = (⊤ : SimpleGraph (Fin m)).spectralProj θ * 1 := (Matrix.mul_one _).symm
    _ = (⊤ : SimpleGraph (Fin m)).spectralProj θ *
          ((⊤ : SimpleGraph (Fin m)).spectralProj ((m : ℝ) - 1) +
            (⊤ : SimpleGraph (Fin m)).spectralProj (-1)) := by rw [hsum]
    _ = 0 := by
        rw [mul_add, (⊤ : SimpleGraph (Fin m)).spectralProj_mul_spectralProj_of_ne hne1,
          (⊤ : SimpleGraph (Fin m)).spectralProj_mul_spectralProj_of_ne hne2, add_zero]

/-- For `2 ≤ m` and every `u : Fin m`, the eigenvalue support of `u` in `K_m` is `{m - 1, -1}`. -/
theorem eigenvalueSupport_completeGraph {m : ℕ} (hm : 2 ≤ m) (u : Fin m) :
    (⊤ : SimpleGraph (Fin m)).eigenvalueSupport u = {(m : ℝ) - 1, -1} := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  ext θ
  rw [(⊤ : SimpleGraph (Fin m)).mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hdiag ↦ ?_, fun hθ ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    exact hdiag (congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M u u)
      (spectralProj_completeGraph_eq_zero hm hnot.1 hnot.2))
  · rcases hθ with rfl | rfl
    · rw [spectralProj_completeGraph_top hm]
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
      exact one_div_ne_zero hm_ne
    · rw [spectralProj_completeGraph_neg_one hm]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, mul_one]
      have hle : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm2
      linarith

/-- For `2 ≤ m`, the distinct eigenvalues of `⊤ : SimpleGraph (Fin m)` are `m - 1` and `-1`. -/
theorem roots_charpoly_completeGraph {m : ℕ} (hm : 2 ≤ m) :
    (((⊤ : SimpleGraph (Fin m)).adjMatrix ℝ).charpoly).roots.toFinset = {(m : ℝ) - 1, -1} := by
  let u₀ : Fin m := ⟨0, by omega⟩
  refine le_antisymm (fun θ hθ ↦ ?_) ?_
  · by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ((⊤ : SimpleGraph (Fin m)).spectralProj_eq_zero_iff θ).mp
      (spectralProj_completeGraph_eq_zero hm hnot.1 hnot.2) hθ
  · rw [← eigenvalueSupport_completeGraph hm u₀]
    exact (⊤ : SimpleGraph (Fin m)).eigenvalueSupport_subset_roots u₀

/-- For `2 ≤ m` and `u : Fin m`, `0` is not in the eigenvalue support of `u` in `K_m`. -/
theorem zero_notMem_eigenvalueSupport_completeGraph {m : ℕ} (hm : 2 ≤ m) (u : Fin m) :
    (0 : ℝ) ∉ (⊤ : SimpleGraph (Fin m)).eigenvalueSupport u := by
  rw [eigenvalueSupport_completeGraph hm u]
  have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; constructor <;> linarith

private lemma norm_exp_two_mul (θ t : ℝ) :
    ‖Complex.exp (Complex.I * 2 * (θ : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show Complex.I * 2 * (θ : ℂ) * (t : ℂ) = ((2 * θ * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma re_eq_one_sub_norm_sub_one_sq_div_two {z : ℂ} (hz : ‖z‖ = 1) :
    z.re = 1 - ‖z - 1‖ ^ 2 / 2 := by
  have h1 := Complex.normSq_eq_norm_sq z; rw [Complex.normSq_apply, ← sq, ← sq, hz] at h1
  have h2 := Complex.normSq_eq_norm_sq (z - 1)
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    sub_zero, ← sq, ← sq] at h2; linarith

private lemma eq_neg_one_of_norm_eq_one_of_re_eq_neg_one {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re = -1) :
    z = -1 := by
  have h := Complex.normSq_eq_norm_sq z; rw [Complex.normSq_apply, ← sq, ← sq, hz, hre] at h
  exact Complex.ext hre (by simp only [Complex.neg_im, Complex.one_im, neg_zero]; nlinarith)

private lemma quantumWalk_blowUp_two_completeGraph {m : ℕ} (hm : 2 ≤ m) (τ : ℝ)
    {j k : ZMod 2} (hjk : j ≠ k) (u : Fin m) :
    (blowUp 2 (⊤ : SimpleGraph (Fin m))).quantumWalk τ (j, u) (k, u) =
      ((1 : ℂ) / 2) *
        (((1 : ℂ) / m) * Complex.exp (Complex.I * 2 * ((m : ℂ) - 1) * (τ : ℂ)) +
          (1 - (1 : ℂ) / m) * Complex.exp (Complex.I * 2 * (-1 : ℂ) * (τ : ℂ)) - 1) := by
  have hne : (m : ℝ) - 1 ≠ -1 := by
    have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm; linarith
  rw [quantumWalk_blowUp_apply_of_ne (by omega : 2 ≤ 2) (⊤ : SimpleGraph (Fin m)) τ hjk u,
    eigenvalueSupport_completeGraph hm u, Finset.sum_pair hne,
    spectralProj_completeGraph_top hm, spectralProj_completeGraph_neg_one hm]
  simp only [Nat.cast_ofNat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
    Matrix.sub_apply, Matrix.one_apply_eq, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_neg]; ring

private lemma norm_quantumWalk_blowUp_two_completeGraph_eq_one_imp_even {m : ℕ} (hm : 2 ≤ m)
    {j k : ZMod 2} (hjk : j ≠ k) (u : Fin m) (τ : ℝ)
    (hnorm : ‖(blowUp 2 (⊤ : SimpleGraph (Fin m))).quantumWalk τ (j, u) (k, u)‖ = 1) :
    Even m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  let a : ℝ := (1 : ℝ) / m
  have ha_pos : 0 < a := by positivity
  have ha1_pos : 0 < 1 - a := by
    have hle : a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm2; linarith
  let z₁ : ℂ := Complex.exp (Complex.I * 2 * ((m : ℂ) - 1) * (τ : ℂ))
  let z₂ : ℂ := Complex.exp (Complex.I * 2 * (-1 : ℂ) * (τ : ℂ))
  have hz₁_norm : ‖z₁‖ = 1 := by simpa [z₁] using norm_exp_two_mul ((m : ℝ) - 1) τ
  have hz₂_norm : ‖z₂‖ = 1 := by simpa [z₂] using norm_exp_two_mul (-1) τ
  let w : ℂ := (a : ℂ) * z₁ + ((1 - a : ℝ) : ℂ) * z₂
  have hw_walk : (blowUp 2 (⊤ : SimpleGraph (Fin m))).quantumWalk τ (j, u) (k, u) =
      ((1 : ℂ) / 2) * (w - 1) := by
    rw [quantumWalk_blowUp_two_completeGraph hm τ hjk u]; dsimp only [w, a, z₁, z₂]; push_cast; ring
  rw [hw_walk, norm_mul, show ‖(1 : ℂ) / 2‖ = 1 / 2 by norm_num] at hnorm
  have hw_sub : ‖w - 1‖ = 2 := by linarith
  have hw_le : ‖w‖ ≤ 1 := by
    calc ‖w‖ ≤ ‖(a : ℂ) * z₁‖ + ‖((1 - a : ℝ) : ℂ) * z₂‖ := norm_add_le _ _
      _ = |a| * ‖z₁‖ + |1 - a| * ‖z₂‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = 1 := by rw [abs_of_pos ha_pos, abs_of_pos ha1_pos, hz₁_norm, hz₂_norm]; ring
  have hw_re : w.re = -1 := by
    have h1 := Complex.normSq_eq_norm_sq w; rw [Complex.normSq_apply, ← sq, ← sq] at h1
    have h2 := Complex.normSq_eq_norm_sq (w - 1)
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      sub_zero, ← sq, ← sq, hw_sub] at h2; nlinarith [norm_nonneg w]
  have hz₁_re_ge : -1 ≤ z₁.re := by
    have h := Complex.normSq_eq_norm_sq z₁
    rw [Complex.normSq_apply, ← sq, ← sq, hz₁_norm] at h; nlinarith [sq_nonneg z₁.im]
  have hz₂_re_ge : -1 ≤ z₂.re := by
    have h := Complex.normSq_eq_norm_sq z₂
    rw [Complex.normSq_apply, ← sq, ← sq, hz₂_norm] at h; nlinarith [sq_nonneg z₂.im]
  have hw_re_expand : w.re = a * z₁.re + (1 - a) * z₂.re := by
    dsimp only [w]; simp [Complex.add_re, Complex.mul_re]
  have hsum_zero : a * (z₁.re + 1) + (1 - a) * (z₂.re + 1) = 0 := by linarith
  have hz₁_eq : z₁ = -1 := eq_neg_one_of_norm_eq_one_of_re_eq_neg_one hz₁_norm (by nlinarith)
  have hz₂_eq : z₂ = -1 := eq_neg_one_of_norm_eq_one_of_re_eq_neg_one hz₂_norm (by nlinarith)
  have hexp_rel : z₁ = (z₂⁻¹) ^ (m - 1) := by
    dsimp only [z₁, z₂]; rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1
    rw [Nat.cast_sub (show 1 ≤ m by omega)]; push_cast; ring
  rw [hz₁_eq, hz₂_eq, show ((-1 : ℂ)⁻¹) = -1 by norm_num] at hexp_rel
  by_contra hnot_even
  rw [((Nat.not_even_iff_odd.mp hnot_even).tsub_odd odd_one).neg_one_pow] at hexp_rel
  norm_num at hexp_rel

/-- **Theorem 6 (`\label{cg}`, fixed time `π / 2`)**: For `2 ≤ m` and `u : Fin m`,
`blowUp 2 (⊤ : SimpleGraph (Fin m))` exhibits PST between `(0, u)` and `(1, u)` at `π / 2`
if and only if `m` is even. -/
theorem hasPerfectStateTransferAt_blowUp_two_completeGraph_iff {m : ℕ} (hm : 2 ≤ m) (u : Fin m) :
    (blowUp 2 (⊤ : SimpleGraph (Fin m))).HasPerfectStateTransferAt (0, u) (1, u) (Real.pi / 2) ↔
      Even m := by
  rw [hasPerfectStateTransferAt_iff_norm_eq_one]
  have hne : ((0 : ZMod 2), u) ≠ (1, u) :=
    fun h ↦ (by decide : (0 : ZMod 2) ≠ 1) (congrArg Prod.fst h)
  refine ⟨fun ⟨_, _, hnorm⟩ ↦
    norm_quantumWalk_blowUp_two_completeGraph_eq_one_imp_even hm (by decide) u _ hnorm,
    fun heven ↦ ⟨hne, by positivity, ?_⟩⟩
  rw [quantumWalk_blowUp_two_completeGraph hm (Real.pi / 2) (by decide) u]
  obtain ⟨k, rfl⟩ := heven
  have hz₂ : Complex.exp (Complex.I * 2 * (-1 : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
    rw [show Complex.I * 2 * (-1 : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hz₁ : Complex.exp (Complex.I * 2 * (((k + k : ℕ) : ℂ) - 1) * ((Real.pi / 2 : ℝ) : ℂ)) =
      -1 := by
    rw [show Complex.I * 2 * (((k + k : ℕ) : ℂ) - 1) * ((Real.pi / 2 : ℝ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) - Real.pi * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow,
      Complex.exp_pi_mul_I]; norm_num
  rw [hz₁, hz₂, show ((1 : ℂ) / 2) *
    (((1 : ℂ) / ↑(k + k)) * (-1) + (1 - (1 : ℂ) / ↑(k + k)) * (-1) - 1) = -1 by ring,
    norm_neg, norm_one]

/-- **Theorem 6 (`\label{cg}`, arbitrary time)**: For `2 ≤ m` and `u : Fin m`,
`blowUp 2 (⊤ : SimpleGraph (Fin m))` exhibits PST between `(0, u)` and `(1, u)` at some time
`τ > 0` if and only if `m` is even. -/
theorem hasPerfectStateTransfer_blowUp_two_completeGraph_iff {m : ℕ} (hm : 2 ≤ m) (u : Fin m) :
    (blowUp 2 (⊤ : SimpleGraph (Fin m))).HasPerfectStateTransfer (0, u) (1, u) ↔ Even m := by
  rw [hasPerfectStateTransfer_def]
  refine ⟨?_, fun heven ↦ ⟨Real.pi / 2,
    (hasPerfectStateTransferAt_blowUp_two_completeGraph_iff hm u).mpr heven⟩⟩
  rintro ⟨τ, hτ⟩; rw [hasPerfectStateTransferAt_iff_norm_eq_one] at hτ
  exact norm_quantumWalk_blowUp_two_completeGraph_eq_one_imp_even hm (by decide) u τ hτ.2.2

/-- Fiberwise formulation of Theorem 6: for `2 ≤ m` and distinct copies `j ≠ k` in `ZMod 2`,
`blowUp 2 (⊤ : SimpleGraph (Fin m))` has PST between `(j, u)` and `(k, u)` iff `Even m`. -/
theorem hasPerfectStateTransfer_blowUp_two_completeGraph_fiber_iff {m : ℕ} (hm : 2 ≤ m)
    {j k : ZMod 2} (hjk : j ≠ k) (u : Fin m) :
    (blowUp 2 (⊤ : SimpleGraph (Fin m))).HasPerfectStateTransfer (j, u) (k, u) ↔ Even m := by
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · exact hasPerfectStateTransfer_blowUp_two_completeGraph_iff hm u
  · exact ⟨fun h ↦ (hasPerfectStateTransfer_blowUp_two_completeGraph_iff hm u).mp h.symm,
      fun h ↦ ((hasPerfectStateTransfer_blowUp_two_completeGraph_iff hm u).mpr h).symm⟩
  · exact absurd rfl hjk

end CompleteGraph

/-! ### 2. Cycle Graphs (`\label{qstgs}`, Theorem 7 and Remark) -/

section CycleGraph

private def cycleShift (n : ℕ) [NeZero n] (s : Fin n) : cycleGraph n ≃g cycleGraph n where
  toFun v := v + s
  invFun v := v - s
  left_inv v := add_sub_cancel_right v s
  right_inv v := sub_add_cancel v s
  map_rel_iff' := by
    intro a b; simp only [Equiv.coe_fn_mk, cycleGraph_adj', add_sub_add_right_eq_sub]

/-- For `3 ≤ n` and every vertex `u : Fin n`, the eigenvalue support of `u` in `cycleGraph n`
equals the full eigenvalue set `((cycleGraph n).adjMatrix ℝ).charpoly.roots.toFinset`. -/
theorem eigenvalueSupport_cycleGraph {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    (cycleGraph n).eigenvalueSupport u = ((cycleGraph n).adjMatrix ℝ).charpoly.roots.toFinset := by
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine le_antisymm ((cycleGraph n).eigenvalueSupport_subset_roots u) fun θ hθ ↦ ?_
  rw [(cycleGraph n).mem_eigenvalueSupport_iff_spectralProj_diag_pos]
  have hdiag : ∀ v : Fin n,
      (cycleGraph n).spectralProj θ v v = (cycleGraph n).spectralProj θ 0 0 := fun v ↦ by
    have h := (cycleShift n v).spectralProj_apply θ 0 0
    dsimp only [cycleShift, RelIso.coe_fn_mk, Equiv.coe_fn_mk] at h; rwa [zero_add] at h
  have htrace : ((cycleGraph n).spectralProj θ).trace =
      (n : ℝ) * (cycleGraph n).spectralProj θ 0 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hfin_pos : 0 < Module.finrank ℝ ((cycleGraph n).adjEuclideanEigenspace θ) := by
    by_contra h0; push Not at h0
    exact ((cycleGraph n).adjEuclideanEigenspace_eq_bot_iff θ).mp
      (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0)) hθ
  have htrace_pos : 0 < ((cycleGraph n).spectralProj θ).trace := by
    rw [(cycleGraph n).trace_spectralProj_eq_finrank θ]; exact Nat.cast_pos.mpr hfin_pos
  rw [htrace] at htrace_pos; rw [hdiag u]
  exact pos_of_mul_pos_right htrace_pos (le_of_lt hn_pos)

/-- For `3 ≤ n`, `u : Fin n`, and every `l : ℕ`, `2 * cos (2 * π * l / n)` belongs to the
eigenvalue support of `u` in `cycleGraph n`. -/
theorem cos_mem_eigenvalueSupport_cycleGraph {n : ℕ} (hn : 3 ≤ n) (u : Fin n) (l : ℕ) :
    2 * Real.cos (2 * Real.pi * (l : ℝ) / (n : ℝ)) ∈ (cycleGraph n).eigenvalueSupport u := by
  have : NeZero n := ⟨by omega⟩
  rw [eigenvalueSupport_cycleGraph hn u]; by_contra hnot
  rw [← (cycleGraph n).adjEuclideanEigenspace_eq_bot_iff] at hnot
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (cycleCosVec n l)
  have hx_mem : x ∈ (cycleGraph n).adjEuclideanEigenspace
      (2 * Real.cos (2 * Real.pi * (l : ℝ) / (n : ℝ))) := by
    rw [mem_adjEuclideanEigenspace_iff]; exact adjMatrix_mulVec_cycleCosVec hn l
  rw [hnot, Submodule.mem_bot] at hx_mem
  have hx0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) hx_mem
  simp [x, cycleCosVec_apply] at hx0

private def blowUpTwoFiberSwap (n : ℕ) (q : ZMod 2 × Fin n) :
    blowUp 2 (cycleGraph n) ≃g blowUp 2 (cycleGraph n) where
  toEquiv := Equiv.swap q (1 + q.1, q.2)
  map_rel_iff' := by
    intro a b
    have hsnd : ∀ x : ZMod 2 × Fin n, (Equiv.swap q (1 + q.1, q.2) x).2 = x.2 := fun x ↦ by
      by_cases hxq : x = q
      · subst hxq; simp
      · by_cases hxq' : x = (1 + q.1, q.2)
        · subst hxq'; simp
        · simp [Equiv.swap_apply_of_ne_of_ne hxq hxq']
    simp only [blowUp_adj, hsnd]

private lemma exists_odd_prime_dvd {n : ℕ} (hn : 3 ≤ n) (h4 : ¬ (4 ∣ n)) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpn : p ∣ n := Nat.minFac_dvd n
    by_cases hp2 : p = 2
    · rw [hp2] at hpn; obtain ⟨k, rfl⟩ := hpn
      have hk2 : ¬ (2 ∣ k) := fun ⟨m, hm⟩ ↦ h4 ⟨m, by rw [hm]; ring⟩
      have hk_ge : 3 ≤ k := by by_contra hlt; interval_cases k <;> simp_all
      have hk4 : ¬ (4 ∣ k) := fun h4k ↦ hk2 (dvd_trans (by decide : 2 ∣ 4) h4k)
      obtain ⟨q, hq, hq2, hqk⟩ := ih k (by omega) hk_ge hk4
      exact ⟨q, hq, hq2, dvd_trans hqk (dvd_mul_left k 2)⟩
    · exact ⟨p, hp, hp2, hpn⟩

private lemma tendsto_exp_of_hasPGSTWith_blowUp_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {γ : ℂ} {t : ℕ → ℝ}
    (hpgst : (blowUp 2 G).HasPGSTWith (0, u) (1, u) γ t) {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ G.eigenvalueSupport u) :
    Filter.Tendsto (fun k ↦ Complex.exp (Complex.I * 2 * (θ₀ : ℂ) * (t k : ℂ)))
      Filter.atTop (𝓝 (-1)) := by
  rw [hasPGSTWith_def] at hpgst; obtain ⟨_, hγ, htend⟩ := hpgst
  have hnorm_tend :
      Filter.Tendsto (fun k ↦ ‖(blowUp 2 G).quantumWalk (t k) (0, u) (1, u)‖)
        Filter.atTop (𝓝 1) := by simpa [hγ] using htend.norm
  let S := G.eigenvalueSupport u
  let z (k : ℕ) (θ : ℝ) : ℂ := Complex.exp (Complex.I * 2 * (θ : ℂ) * (t k : ℂ))
  have hz_sub_le (k : ℕ) (θ : ℝ) : ‖z k θ - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_exp_two_mul, norm_one]; norm_num)
  let c₀ : ℝ := G.spectralProj θ₀ u u
  have hc₀_pos : 0 < c₀ := (G.mem_eigenvalueSupport_iff_spectralProj_diag_pos u θ₀).mp hθ₀
  have hwalk_le (k : ℕ) :
      ‖(blowUp 2 G).quantumWalk (t k) (0, u) (1, u)‖ ≤
        (1 / 2) * ‖z k θ₀ - 1‖ * c₀ + (1 - c₀) := by
    rw [quantumWalk_blowUp_apply_of_ne (by omega : 2 ≤ 2) G (t k) (by decide) u, norm_mul,
      show ‖(1 : ℂ) / (2 : ℕ)‖ = 1 / 2 by norm_num, ← Finset.add_sum_erase S _ hθ₀]
    have htri :
        ‖(z k θ₀ - 1) * (c₀ : ℂ) +
            ∑ θ ∈ S.erase θ₀, (z k θ - 1) * (G.spectralProj θ u u : ℂ)‖ ≤
          ‖z k θ₀ - 1‖ * c₀ + ∑ θ ∈ S.erase θ₀, 2 * G.spectralProj θ u u := by
      calc ‖(z k θ₀ - 1) * (c₀ : ℂ) +
              ∑ θ ∈ S.erase θ₀, (z k θ - 1) * (G.spectralProj θ u u : ℂ)‖
          ≤ ‖(z k θ₀ - 1) * (c₀ : ℂ)‖ +
              ‖∑ θ ∈ S.erase θ₀, (z k θ - 1) * (G.spectralProj θ u u : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖(z k θ₀ - 1) * (c₀ : ℂ)‖ +
              ∑ θ ∈ S.erase θ₀, ‖(z k θ - 1) * (G.spectralProj θ u u : ℂ)‖ := by
            gcongr; exact norm_sum_le _ _
        _ = ‖z k θ₀ - 1‖ * c₀ + ∑ θ ∈ S.erase θ₀, ‖z k θ - 1‖ * G.spectralProj θ u u := by
            simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc₀_pos),
              Real.norm_of_nonneg (G.spectralProj_diag_nonneg _ u)]
        _ ≤ ‖z k θ₀ - 1‖ * c₀ + ∑ θ ∈ S.erase θ₀, 2 * G.spectralProj θ u u :=
            add_le_add_right (Finset.sum_le_sum fun θ _ ↦
              mul_le_mul_of_nonneg_right (hz_sub_le k θ) (G.spectralProj_diag_nonneg θ u)) _
    have her_sum : ∑ θ ∈ S.erase θ₀, 2 * G.spectralProj θ u u = 2 * (1 - c₀) := by
      rw [← Finset.mul_sum]; have htot := G.sum_spectralProj_eigenvalueSupport_diag u
      rw [← Finset.add_sum_erase S (fun θ ↦ G.spectralProj θ u u) hθ₀] at htot; linarith
    linarith
  have hsub_tend : Filter.Tendsto (fun k ↦ ‖z k θ₀ - 1‖) Filter.atTop (𝓝 2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k ↦ (2 / c₀) * (‖(blowUp 2 G).quantumWalk (t k) (0, u) (1, u)‖ - (1 - c₀)))
      (h := fun _ ↦ 2) ?_ tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ hz_sub_le k θ₀)
    · have hlim := (tendsto_const_nhds (x := 2 / c₀)).mul
        (hnorm_tend.sub (tendsto_const_nhds (x := 1 - c₀)))
      have hc₀_ne : c₀ ≠ 0 := ne_of_gt hc₀_pos
      rwa [show (2 / c₀) * (1 - (1 - c₀)) = 2 by field_simp; ring] at hlim
    · have hk := hwalk_le k
      have hmul : 2 * (‖(blowUp 2 G).quantumWalk (t k) (0, u) (1, u)‖ - (1 - c₀)) ≤
          c₀ * ‖z k θ₀ - 1‖ := by linarith
      calc (2 / c₀) * (‖(blowUp 2 G).quantumWalk (t k) (0, u) (1, u)‖ - (1 - c₀))
          = (2 * (‖(blowUp 2 G).quantumWalk (t k) (0, u) (1, u)‖ - (1 - c₀))) / c₀ := by ring
        _ ≤ (c₀ * ‖z k θ₀ - 1‖) / c₀ := div_le_div_of_nonneg_right hmul (le_of_lt hc₀_pos)
        _ = ‖z k θ₀ - 1‖ := mul_div_cancel_left₀ _ (ne_of_gt hc₀_pos)
  have hre_tend : Filter.Tendsto (fun k ↦ (z k θ₀).re) Filter.atTop (𝓝 (-1)) := by
    have hre_k : ∀ k : ℕ, (z k θ₀).re = 1 - ‖z k θ₀ - 1‖ ^ 2 / 2 := fun k ↦
      re_eq_one_sub_norm_sub_one_sq_div_two (norm_exp_two_mul θ₀ (t k))
    simp_rw [hre_k]
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hsub_tend.pow 2).div_const 2)
    norm_num at hlim; exact hlim
  have him_tend : Filter.Tendsto (fun k ↦ (z k θ₀).im) Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have him_norm (k : ℕ) : ‖(z k θ₀).im‖ = Real.sqrt (1 - (z k θ₀).re ^ 2) := by
      have h1 := Complex.normSq_eq_norm_sq (z k θ₀)
      rw [Complex.normSq_apply, ← sq, ← sq, norm_exp_two_mul] at h1
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, show (z k θ₀).im ^ 2 = 1 - (z k θ₀).re ^ 2 by
        linarith]
    simp_rw [him_norm]
    have hlim := (Real.continuous_sqrt.tendsto _).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hre_tend.pow 2))
    norm_num at hlim; exact hlim
  have hsum_c : Filter.Tendsto (fun k ↦ ((z k θ₀).re : ℂ) + ((z k θ₀).im : ℂ) * Complex.I)
      Filter.atTop (𝓝 (((-1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hre_tend).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him_tend).mul
        (tendsto_const_nhds (x := Complex.I)))
  simpa only [Complex.re_add_im, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero,
    zero_mul, add_zero] using hsum_c

private lemma sum_range_two_mul_symm (d : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range (2 * d), g j = ∑ r ∈ Finset.range d, (g r + g (2 * d - 1 - r)) := by
  induction d generalizing g with
  | zero => simp
  | succ d ih =>
    rw [show 2 * (d + 1) = (2 * d + 1) + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ', Finset.sum_range_succ']
    have hsub : ∀ r ∈ Finset.range d, 2 * d + 1 + 1 - 1 - (r + 1) = (2 * d - 1 - r) + 1 :=
      fun r hr ↦ by rw [Finset.mem_range] at hr; omega
    have hshift : ∑ r ∈ Finset.range d, (g (r + 1) + g (2 * d + 1 + 1 - 1 - (r + 1))) =
        ∑ r ∈ Finset.range d, (g (r + 1) + g ((2 * d - 1 - r) + 1)) :=
      Finset.sum_congr rfl fun r hr ↦ by rw [hsub r hr]
    rw [hshift, ← ih (fun j ↦ g (j + 1))]; simp only [Nat.add_sub_cancel, Nat.sub_zero]; ring

private lemma odd_prime_cos_sum_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    1 + 2 * ∑ r ∈ Finset.range d,
      Real.cos (2 * Real.pi * ((r + 1 : ℕ) : ℝ) / ((2 * d + 1 : ℕ) : ℝ)) = 0 := by
  let p : ℕ := 2 * d + 1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hω_pow : ω ^ p = 1 := by
    dsimp only [ω]; rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hp_ne, Complex.exp_two_pi_mul_I]
  have hω_ne : ω ≠ 1 := by
    intro h1; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have hmul := congrArg (fun z : ℂ ↦ z * (p : ℂ)) hk; rw [div_mul_cancel₀ _ hp_ne] at hmul
    have him := congrArg Complex.im hmul
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, add_zero, zero_mul, mul_one, zero_add] at him
    have hk_real : (k : ℝ) * (p : ℝ) = 1 :=
      mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
    have hk_int : k * (p : ℤ) = 1 := by exact_mod_cast hk_real
    have hle1 : (1 : ℤ) < (p : ℤ) := by dsimp only [p]; omega
    have hk_pos : 0 < k := by
      by_contra hle0; push Not at hle0
      have : k * (p : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle0 (by omega); omega
    nlinarith
  have hgeom : ∑ j ∈ Finset.range p, ω ^ j = 0 := by
    have h := geom_sum_mul ω p; rw [hω_pow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hω_ne)
  have hre_sum : ∑ j ∈ Finset.range p, Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) = 0 := by
    have h := congrArg Complex.re hgeom; rw [Complex.re_sum, Complex.zero_re] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
    dsimp only [ω]; rw [← Complex.exp_nat_mul]
    rw [show (j : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) =
      ((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hsplit : ∑ j ∈ Finset.range p, Real.cos (2 * Real.pi * (j : ℝ) / (p : ℝ)) =
      1 + 2 * ∑ r ∈ Finset.range d, Real.cos (2 * Real.pi * ((r + 1 : ℕ) : ℝ) / (p : ℝ)) := by
    rw [show p = 2 * d + 1 from rfl, Finset.sum_range_succ', sum_range_two_mul_symm d]
    have hsymm : ∀ r ∈ Finset.range d,
        Real.cos (2 * Real.pi * ((2 * d - 1 - r + 1 : ℕ) : ℝ) / (p : ℝ)) =
          Real.cos (2 * Real.pi * ((r + 1 : ℕ) : ℝ) / (p : ℝ)) := fun r hr ↦ by
      rw [Finset.mem_range] at hr
      have hidx : 2 * d - 1 - r + 1 + (r + 1) = p := by dsimp only [p]; omega
      have hcast' : ((2 * d - 1 - r + 1 : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) = (p : ℝ) := by
        exact_mod_cast hidx
      rw [show 2 * Real.pi * ((2 * d - 1 - r + 1 : ℕ) : ℝ) / (p : ℝ) =
        2 * Real.pi - 2 * Real.pi * ((r + 1 : ℕ) : ℝ) / (p : ℝ) by rw [show
          ((2 * d - 1 - r + 1 : ℕ) : ℝ) = (p : ℝ) - ((r + 1 : ℕ) : ℝ) by linarith]; field_simp,
        Real.cos_two_pi_sub]
    have hpair : ∑ r ∈ Finset.range d,
        (Real.cos (2 * Real.pi * ((r + 1 : ℕ) : ℝ) / (p : ℝ)) +
          Real.cos (2 * Real.pi * ((2 * d - 1 - r + 1 : ℕ) : ℝ) / (p : ℝ))) =
        2 * ∑ r ∈ Finset.range d, Real.cos (2 * Real.pi * ((r + 1 : ℕ) : ℝ) / (p : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r hr ↦ by rw [hsymm r hr]; ring
    rw [show Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) / (p : ℝ)) = 1 by simp, hpair]; ring
  linarith

private lemma cycle_cyclotomic_eigenvalue_sum_eq_zero {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    let n := m * (2 * d + 1)
    let lam := fun l : ℕ ↦ 2 * Real.cos (2 * Real.pi * (l : ℝ) / (n : ℝ))
    lam 1 + ∑ r ∈ Finset.range d, (lam (m * (r + 1) + 1) + lam (m * (r + 1) - 1)) = 0 := by
  intro n lam
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : ((2 * d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_cast : (n : ℝ) = (m : ℝ) * ((2 * d + 1 : ℕ) : ℝ) := by dsimp only [n]; push_cast; ring
  have hterm : ∀ r ∈ Finset.range d,
      lam (m * (r + 1) + 1) + lam (m * (r + 1) - 1) =
        (2 * Real.cos (2 * Real.pi * ((r + 1 : ℕ) : ℝ) / ((2 * d + 1 : ℕ) : ℝ))) * lam 1 := by
    intro r _; dsimp only [lam]
    have hms : 1 ≤ m * (r + 1) := Nat.mul_pos hm (Nat.succ_pos r)
    rw [show 2 * Real.pi * ((m * (r + 1) + 1 : ℕ) : ℝ) / (n : ℝ) =
        2 * Real.pi * ((r + 1 : ℕ) : ℝ) / ((2 * d + 1 : ℕ) : ℝ) + 2 * Real.pi / (n : ℝ) by
        rw [hn_cast]; push_cast; field_simp,
      show 2 * Real.pi * ((m * (r + 1) - 1 : ℕ) : ℝ) / (n : ℝ) =
        2 * Real.pi * ((r + 1 : ℕ) : ℝ) / ((2 * d + 1 : ℕ) : ℝ) - 2 * Real.pi / (n : ℝ) by
        rw [Nat.cast_sub hms, hn_cast]; push_cast; field_simp,
      Real.cos_add, Real.cos_sub]
    simp only [Nat.cast_one, mul_one]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    show lam 1 + (∑ r ∈ Finset.range d,
        2 * Real.cos (2 * Real.pi * ((r + 1 : ℕ) : ℝ) / ((2 * d + 1 : ℕ) : ℝ))) * lam 1 =
      (1 + 2 * ∑ r ∈ Finset.range d,
        Real.cos (2 * Real.pi * ((r + 1 : ℕ) : ℝ) / ((2 * d + 1 : ℕ) : ℝ))) * lam 1 by
      rw [Finset.mul_sum]; ring,
    odd_prime_cos_sum_eq_zero hd, zero_mul]

private lemma tendsto_prod_range {α : Type*} [CommMonoidWithZero α] [TopologicalSpace α]
    [ContinuousMul α] (m : ℕ) (f : ℕ → ℕ → α) (c : ℕ → α)
    (hf : ∀ r ∈ Finset.range m, Filter.Tendsto (f r) Filter.atTop (𝓝 (c r))) :
    Filter.Tendsto (fun k ↦ ∏ r ∈ Finset.range m, f r k) Filter.atTop
      (𝓝 (∏ r ∈ Finset.range m, c r)) := by
  induction m with
  | zero => simpa using tendsto_const_nhds
  | succ m ih =>
    simp_rw [Finset.prod_range_succ]
    exact (ih fun r hr ↦ hf r (Finset.mem_range_succ_iff.mpr
      (le_of_lt (Finset.mem_range.mp hr)))).mul (hf m (Finset.self_mem_range_succ m))

/-- **Theorem 7**: For all `n ≥ 3` and all vertices `p, q` of
`blowUp 2 (cycleGraph n)`, `blowUp 2 (cycleGraph n)` does not exhibit pretty good state transfer
between `p` and `q`. -/
theorem not_hasPrettyGoodStateTransfer_blowUp_two_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    (p q : ZMod 2 × Fin n) :
    ¬ (blowUp 2 (cycleGraph n)).HasPrettyGoodStateTransfer p q := by
  have : NeZero n := ⟨by omega⟩
  intro hpgst
  have hpq : p ≠ q := ((hasPrettyGoodStateTransfer_iff_forall_lt_norm _ _ _).mp hpgst).1
  have hp_eq : p = (1 + q.1, q.2) := by
    by_contra hpne
    have hfix := hpgst.aut_eq_of_eq (blowUpTwoFiberSwap n q)
      (Equiv.swap_apply_of_ne_of_ne hpq hpne)
    simp only [blowUpTwoFiberSwap, RelIso.coe_fn_mk, Equiv.swap_apply_left] at hfix
    have h1 : (1 : ZMod 2) + q.1 = 0 + q.1 := by simpa using congrArg Prod.fst hfix
    exact (by decide : (1 : ZMod 2) ≠ 0) (add_right_cancel h1)
  have h01 : (blowUp 2 (cycleGraph n)).HasPrettyGoodStateTransfer (0, q.2) (1, q.2) := by
    have h10 : (1 : ZMod 2) + 0 = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases q with ⟨j, u⟩
    fin_cases j
    · rw [show p = (1, u) by rw [hp_eq]; exact Prod.ext h10 rfl] at hpgst; exact hpgst.symm
    · rw [show p = (0, u) by rw [hp_eq]; exact Prod.ext h11 rfl] at hpgst; exact hpgst
  rw [hasPrettyGoodStateTransfer_def] at h01
  obtain ⟨γ, t, hpgst01⟩ := h01
  by_cases h4 : 4 ∣ n
  · obtain ⟨m, rfl⟩ := h4
    have hzero_supp : (0 : ℝ) ∈ (cycleGraph (4 * m)).eigenvalueSupport q.2 := by
      have hcos := cos_mem_eigenvalueSupport_cycleGraph hn q.2 m
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rwa [show 2 * Real.pi * (m : ℝ) / ((4 * m : ℕ) : ℝ) = Real.pi / 2 by
        push_cast; field_simp; ring, Real.cos_pi_div_two, mul_zero] at hcos
    have hexp0 := tendsto_exp_of_hasPGSTWith_blowUp_two (cycleGraph (4 * m)) q.2 hpgst01 hzero_supp
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero] at hexp0
    have hcontra := tendsto_nhds_unique tendsto_const_nhds hexp0
    norm_num at hcontra
  · obtain ⟨p_odd, hp_prime, hp2, hpn⟩ := exists_odd_prime_dvd hn h4
    obtain ⟨d, rfl⟩ := hp_prime.odd_of_ne_two hp2
    have hd : 1 ≤ d := by have := hp_prime.two_le; omega
    obtain ⟨m, rfl⟩ := hpn
    have hm : 1 ≤ m := by
      by_contra hlt; simp only [not_le, Nat.lt_one_iff] at hlt; subst hlt; omega
    let lam : ℕ → ℝ := fun l ↦ 2 * Real.cos (2 * Real.pi * (l : ℝ) / (((2 * d + 1) * m : ℕ) : ℝ))
    let E : ℕ → ℕ → ℂ := fun l k ↦ Complex.exp (Complex.I * 2 * (lam l : ℂ) * (t k : ℂ))
    have hexp_neg1 (l : ℕ) : Filter.Tendsto (E l) Filter.atTop (𝓝 (-1)) :=
      tendsto_exp_of_hasPGSTWith_blowUp_two (cycleGraph ((2 * d + 1) * m)) q.2
        hpgst01 (cos_mem_eigenvalueSupport_cycleGraph hn q.2 l)
    let L : ℝ :=
      lam 1 + ∑ r ∈ Finset.range d, (lam (m * (r + 1) + 1) + lam (m * (r + 1) - 1))
    have hL_zero : L = 0 := by
      have hcomm : m * (2 * d + 1) = (2 * d + 1) * m := Nat.mul_comm _ _
      simpa only [L, lam, hcomm] using cycle_cyclotomic_eigenvalue_sum_eq_zero hm hd
    have hexp_prod (k : ℕ) :
        Complex.exp (Complex.I * 2 * (L : ℂ) * (t k : ℂ)) =
          E 1 k * ∏ r ∈ Finset.range d, (E (m * (r + 1) + 1) k * E (m * (r + 1) - 1) k) := by
      dsimp only [L, E]; push_cast
      rw [mul_add, add_mul, Complex.exp_add, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
      congr 1; exact Finset.prod_congr rfl fun r _ ↦ by rw [mul_add, add_mul, Complex.exp_add]
    have htend_neg_one :
        Filter.Tendsto (fun k ↦ Complex.exp (Complex.I * 2 * (L : ℂ) * (t k : ℂ)))
          Filter.atTop (𝓝 (-1)) := by
      simp_rw [hexp_prod]
      have hprod := tendsto_prod_range d
        (fun r k ↦ E (m * (r + 1) + 1) k * E (m * (r + 1) - 1) k)
        (fun _ ↦ (-1 : ℂ) * (-1 : ℂ))
        (fun r _ ↦ (hexp_neg1 (m * (r + 1) + 1)).mul (hexp_neg1 (m * (r + 1) - 1)))
      rw [show (∏ _r ∈ Finset.range d, ((-1 : ℂ) * (-1 : ℂ))) = 1 by simp] at hprod
      simpa using (hexp_neg1 1).mul hprod
    have htend_one : Filter.Tendsto (fun k ↦ Complex.exp (Complex.I * 2 * (L : ℂ) * (t k : ℂ)))
        Filter.atTop (𝓝 1) := by simp [hL_zero]
    have hcontra := tendsto_nhds_unique htend_one htend_neg_one
    norm_num at hcontra

/-- Corollary of Theorem 7: `blowUp 2 (cycleGraph n)` admits no PST for any `n ≥ 3`. -/
theorem not_hasPerfectStateTransfer_blowUp_two_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    (p q : ZMod 2 × Fin n) :
    ¬ (blowUp 2 (cycleGraph n)).HasPerfectStateTransfer p q :=
  fun hpst ↦ not_hasPrettyGoodStateTransfer_blowUp_two_cycleGraph hn p q
    hpst.hasPrettyGoodStateTransfer

/-- **Remark (Section 7)**: `cycleGraph 4` exhibits PST between `0` and `2` at `π / 2`. -/
theorem hasPerfectStateTransferAt_cycleGraph_four :
    (cycleGraph 4).HasPerfectStateTransferAt 0 2 (Real.pi / 2) := by
  have ha1 : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
  have ha2 : 2 * Real.pi * ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi := by push_cast; ring
  have hroots : (((cycleGraph 4).adjMatrix ℝ).charpoly).roots.toFinset = {2, 0, -2} := by
    ext θ; rw [Multiset.mem_toFinset, mem_roots_charpoly_cycleGraph_iff (n := 4) (by omega)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl⟩
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj_cases with rfl | rfl | rfl
      · left; simp
      · right; left; rw [ha1, Real.cos_pi_div_two, mul_zero]
      · right; right; rw [ha2, Real.cos_pi]; ring
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨1, by omega, by rw [ha1, Real.cos_pi_div_two, mul_zero]⟩
      · exact ⟨2, by omega, by rw [ha2, Real.cos_pi]; ring⟩
  have hp2 : (cycleGraph 4).spectralProj 2 0 2 = 1 / 4 := by
    rw [(cycleGraph 4).spectralProj_apply_of_finrank_eq_one (v := cycleCosVec 4 0)
      (finrank_adjEuclideanEigenspace_cycleGraph_two (n := 4) (by omega))
      (fun h0 ↦ by have h := congrFun h0 0; simp [cycleCosVec_apply] at h)
      (by simpa using adjMatrix_mulVec_cycleCosVec (by omega : 3 ≤ 4) 0) 0 2]
    simp [dotProduct, cycleCosVec_apply]
  have hpm2 : (cycleGraph 4).spectralProj (-2) 0 2 = 1 / 4 := by
    rw [(cycleGraph 4).spectralProj_apply_of_finrank_eq_one (v := cycleAltVec 4)
      (finrank_adjEuclideanEigenspace_cycleGraph_neg_two_of_even (n := 4) (by omega)
        (by decide : Even 4))
      (fun h0 ↦ by have h := congrFun h0 0; simp [cycleAltVec_apply] at h)
      (adjMatrix_mulVec_cycleAltVec (by omega : 3 ≤ 4) (by decide : Even 4)) 0 2]
    simp [dotProduct, Fin.sum_univ_four, cycleAltVec_apply]; norm_num
  have hp0 : (cycleGraph 4).spectralProj 0 0 2 = -(1 / 2) := by
    have hsum := (cycleGraph 4).sum_spectralProj_eq_one
    rw [hroots, Finset.sum_insert (by norm_num : (2 : ℝ) ∉ ({0, -2} : Finset ℝ)),
      Finset.sum_pair (by norm_num : (0 : ℝ) ≠ -2)] at hsum
    have h02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 2) hsum
    simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 4) ≠ 2),
      hp2, hpm2] at h02
    linarith
  rw [hasPerfectStateTransferAt_iff_norm_eq_one]
  refine ⟨by decide, by positivity, ?_⟩
  rw [(cycleGraph 4).quantumWalk_apply_eq_sum_spectralProj, spectrumMultiset_def, hroots,
    Finset.sum_insert (by norm_num : (2 : ℝ) ∉ ({0, -2} : Finset ℝ)),
    Finset.sum_pair (by norm_num : (0 : ℝ) ≠ -2), hp2, hp0, hpm2,
    show Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (2 : ℝ)) = -1 by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (2 : ℝ) = Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I],
    show Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (-2 : ℝ)) = -1 by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (-2 : ℝ) = -(Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_neg]
  rw [show (-1 : ℂ) * (1 / 4) + (1 * -(1 / 2) + (-1) * (1 / 4)) = -1 by ring, norm_neg, norm_one]

/-- **Remark (Section 7)**: `cycleGraph 4` exhibits PST between `0` and `2`. -/
theorem hasPerfectStateTransfer_cycleGraph_four :
    (cycleGraph 4).HasPerfectStateTransfer 0 2 := by
  rw [hasPerfectStateTransfer_def]
  exact ⟨Real.pi / 2, hasPerfectStateTransferAt_cycleGraph_four⟩

end CycleGraph

end Papers.arxiv_2308_13887
