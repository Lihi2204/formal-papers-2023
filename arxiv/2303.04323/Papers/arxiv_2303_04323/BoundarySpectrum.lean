module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuaifeng Li, Yasuhiro Miyazawa, Koshiro Yamaguchi, Panayotis G. Kevrekidis, and Jinkyu Yang,
"Geometry-informed dynamic mode decomposition in origami dynamics", arXiv:2303.04323 (v1),
https://arxiv.org/abs/2303.04323v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.KrylovBogoliubov
public import Papers.arxiv_2303_04323.BoundaryBulkGap
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Positivity

/-!
# Parity Boundary Modes and `64`-Mode Classification in the Finite Kresling Chain

This module formalizes the parity-resolved topological boundary-mode existence and complete
eigenvalue classification of Section III (, Fig. 2(c)) of Li, Miyazawa, Yamaguchi,
Kevrekidis, and Yang (`arXiv:2303.04323v1`) on top of the bulk-band gap separation and site-slice
helpers from `Papers.arxiv_2303_04323.BoundaryBulkGap`:

1. **Parity Boundary Modes (`2 ≤ L`)**: Construction of the two-site trial state
   `boundaryParityTrial c L`, Krylov–Bogoliubov residual bounds around `μ₀ = 842500` with radius
   `82500` on `evenParityMat paperChain L` and `oddParityMat paperChain L`, and existence of
   orthogonal even- and odd-parity boundary eigenvectors in `[760000, 925000]`.
2. **Complete Eigenvalue Classification (`2 ≤ L` and `L = 16`)**: Exact spectral partition
   `truncatedChainMat_spectrum_classification_paperChain` (`2 L - 1` lower bulk modes `≤ 19000`,
   two boundary modes `λ_{2 L - 1}, λ_{2 L} ∈ [760000, 925000]`, and `2 L - 1` upper bulk modes
   `≥ 1515000`), specialized to the `64`-mode chain (`L = 16`, Fig. 2(c)).

The two-sided bulk-band gap lives in `Papers.arxiv_2303_04323.BoundaryBulkGap`, and spatial
boundary localization on the end separators `{0, 2 L - 1}` lives in
`Papers.arxiv_2303_04323.BoundaryLocalization`.

All results are proved under standard Lean axioms.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_04323

/-! ### Parity Boundary Modes & Complete `64`-Mode Classification (`2 ≤ L`, `L = 16`) -/

section BoundaryParityModes

/-- Two-site trial vector on the half-chain `Fin L × Fin 2` placing `e_-` at site `0` and
`δ e_+` at site `1` (`0` elsewhere). -/
noncomputable def boundaryParityTrial (c : AlternatingChainParams) (L : ℕ) :
    Fin L × Fin 2 → ℝ :=
  fun p ↦
    if p.1.1 = 0 then cellStiffVec c (-1) p.2
    else if p.1.1 = 1 then cellStiffOverlap c * cellStiffVec c 1 p.2
    else 0

private lemma sum_fin_support_three {L : ℕ} (hL : 2 ≤ L) (f : Fin L → ℝ)
    (hf : ∀ k : Fin L, 3 ≤ k.1 → f k = 0) :
    ∑ k : Fin L, f k =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + (if h3 : 3 ≤ L then f ⟨2, by omega⟩ else 0) := by
  by_cases h3 : 3 ≤ L
  · let s : Finset (Fin L) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
    have hsub : ∑ k ∈ s, f k = ∑ k : Fin L, f k :=
      Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ by
        simp only [s, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hk
        exact hf k (by omega)
    rw [← hsub, dite_eq_left h3,
      Finset.sum_insert (by simp [Fin.ext_iff]),
      Finset.sum_pair (Fin.ne_of_val_ne (by dsimp; omega))]
    ring
  · let s : Finset (Fin L) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hsub : ∑ k ∈ s, f k = ∑ k : Fin L, f k :=
      Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ by
        simp only [s, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hk
        exact hf k (by omega)
    rw [← hsub, dite_eq_right h3, Finset.sum_pair (Fin.ne_of_val_ne (by dsimp; omega)), add_zero]

/-- Squared norm identity for `boundaryParityTrial c L` (`2 ≤ L`). -/
theorem boundaryParityTrial_dotProduct_self (c : AlternatingChainParams) (hm : 0 < c.m)
    (hj : 0 < c.j) (hγ : c.γ ≠ 0) {L : ℕ} (hL : 2 ≤ L) :
    boundaryParityTrial c L ⬝ᵥ boundaryParityTrial c L = 1 + cellStiffOverlap c ^ 2 := by
  rw [dotProduct_site_split, sum_fin_support_three hL _ fun k hk ↦ by
    simp [boundaryParityTrial, show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega]]
  have hs0 : (fun α ↦ boundaryParityTrial c L (⟨0, by omega⟩, α)) = cellStiffVec c (-1) := by
    ext α; simp [boundaryParityTrial]
  have hs1 : (fun α ↦ boundaryParityTrial c L (⟨1, by omega⟩, α)) =
      cellStiffOverlap c • cellStiffVec c 1 := by
    ext α; simp [boundaryParityTrial]
  have h2 : (if h3 : 3 ≤ L then (fun α ↦ boundaryParityTrial c L (⟨2, by omega⟩, α)) ⬝ᵥ
      (fun α ↦ boundaryParityTrial c L (⟨2, by omega⟩, α)) else 0) = 0 := by
    split_ifs <;> simp [boundaryParityTrial]
  rw [hs0, hs1, h2, add_zero, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    (cellVec_orthonormal c hm hj hγ (sgn := -1) (by norm_num)).1,
    (cellVec_orthonormal c hm hj hγ (sgn := 1) (by norm_num)).1]
  ring

private noncomputable def parityTrialEmbed (σ : ℝ) (L : ℕ) (x : Fin L × Fin 2 → ℝ) :
    Fin (2 * L) × Fin 2 → ℝ :=
  fun p ↦
    if h : p.1.1 < L then (1 / Real.sqrt 2) * x (⟨p.1.1, h⟩, p.2)
    else σ * (1 / Real.sqrt 2) * x (⟨2 * L - 1 - p.1.1, by omega⟩, p.2)

private lemma parityTrialEmbed_one (L : ℕ) (x : Fin L × Fin 2 → ℝ) :
    parityTrialEmbed 1 L x = evenEmbed L x := by
  ext p; rw [evenEmbed_apply]; dsimp only [parityTrialEmbed]; split_ifs <;> ring

private lemma parityTrialEmbed_neg_one (L : ℕ) (x : Fin L × Fin 2 → ℝ) :
    parityTrialEmbed (-1) L x = oddEmbed L x := by
  ext p; rw [oddEmbed_apply]; dsimp only [parityTrialEmbed]; split_ifs <;> ring

private lemma parityTrialEmbed_parity {σ : ℝ} (hσ : σ ^ 2 = 1) (L : ℕ)
    (x : Fin L × Fin 2 → ℝ) (p : Fin (2 * L) × Fin 2) :
    parityTrialEmbed σ L x (parityEquiv L p) = σ * parityTrialEmbed σ L x p := by
  rw [parityEquiv_apply]
  dsimp [parityTrialEmbed]
  by_cases hp : p.1.1 < L
  · have hnot : ¬(2 * L - (p.1.1 + 1) < L) := by omega
    rw [dite_eq_right hnot, dite_eq_left hp]
    have hx : x (⟨2 * L - 1 - (2 * L - (p.1.1 + 1)), by omega⟩, p.2) = x (⟨p.1.1, hp⟩, p.2) := by
      congr 2; ext; dsimp; omega
    rw [hx]; ring
  · have hlt : 2 * L - (p.1.1 + 1) < L := by omega
    rw [dite_eq_left hlt, dite_eq_right hp]
    have hx : x (⟨2 * L - (p.1.1 + 1), hlt⟩, p.2) = x (⟨2 * L - 1 - p.1.1, by omega⟩, p.2) := by
      congr 2; ext; dsimp; omega
    rw [hx]
    calc (1 / Real.sqrt 2) * x (⟨2 * L - 1 - p.1.1, by omega⟩, p.2)
        = σ ^ 2 * ((1 / Real.sqrt 2) * x (⟨2 * L - 1 - p.1.1, by omega⟩, p.2)) := by
          rw [hσ, one_mul]
      _ = σ * (σ * (1 / Real.sqrt 2) * x (⟨2 * L - 1 - p.1.1, by omega⟩, p.2)) := by ring

private lemma parityTrialEmbed_mulVec_parity (c : AlternatingChainParams) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (L : ℕ) (x : Fin L × Fin 2 → ℝ) (p : Fin (2 * L) × Fin 2) :
    (truncatedChainMat c L *ᵥ parityTrialEmbed σ L x) (parityEquiv L p) =
      σ * (truncatedChainMat c L *ᵥ parityTrialEmbed σ L x) p := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [← Fintype.sum_equiv (parityEquiv L) _ _ fun q ↦ by
    rw [truncatedChainMat_parity_symm, parityTrialEmbed_parity hσ]]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

private lemma dotProduct_self_of_parity {σ : ℝ} (hσ : σ ^ 2 = 1) (L : ℕ)
    (u : Fin (2 * L) × Fin 2 → ℝ) (hu : ∀ p, u (parityEquiv L p) = σ * u p) :
    u ⬝ᵥ u = 2 * ∑ k : Fin L, (fun α ↦ u (⟨k.1, by omega⟩, α)) ⬝ᵥ
      (fun α ↦ u (⟨k.1, by omega⟩, α)) := by
  let e : (Fin L × Fin 2) ⊕ (Fin L × Fin 2) ≃ Fin (2 * L) × Fin 2 :=
    { toFun := Sum.elim (leftIdx L) (rightIdx L)
      invFun := fun p ↦
        if h : p.1.1 < L then Sum.inl (⟨p.1.1, h⟩, p.2)
        else Sum.inr (⟨2 * L - 1 - p.1.1, by omega⟩, p.2)
      left_inv := fun s ↦ by
        rcases s with ⟨i, α⟩ | ⟨i, α⟩
        · simp [leftIdx_apply, i.2]
        · have hge : ¬(2 * L - (i.1 + 1) < L) := by omega
          simp [rightIdx_apply, leftIdx_apply, parityEquiv_apply, Fin.val_rev, hge,
            show 2 * L - 1 - (2 * L - (i.1 + 1)) = i.1 by omega]
      right_inv := fun ⟨i, α⟩ ↦ by
        by_cases h : i.1 < L
        · simp [h, leftIdx_apply]
        · simp only [h, ↓reduceDIte, Sum.elim_inr, rightIdx_apply, leftIdx_apply,
            parityEquiv_apply]
          ext <;> simp [Fin.val_rev]; omega }
  simp only [dotProduct]
  rw [← Fintype.sum_equiv e (fun s ↦ u (e s) * u (e s)) (fun p ↦ u p * u p) (fun _ ↦ rfl),
    Fintype.sum_sum_type, ← Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hR : u (rightIdx L (k, α)) = σ * u (leftIdx L (k, α)) := hu (leftIdx L (k, α))
  change u (leftIdx L (k, α)) * u (leftIdx L (k, α)) +
      u (rightIdx L (k, α)) * u (rightIdx L (k, α)) =
    2 * (u (⟨k.1, by omega⟩, α) * u (⟨k.1, by omega⟩, α))
  rw [hR, leftIdx_apply]
  calc _ = (1 + σ ^ 2) * (u (⟨k.1, by omega⟩, α) * u (⟨k.1, by omega⟩, α)) := by ring
    _ = 2 * (u (⟨k.1, by omega⟩, α) * u (⟨k.1, by omega⟩, α)) := by rw [hσ]; ring

private lemma paperChain_r0_norm_sq_le :
    let c := paperChain
    let s := cellStiffVec c (-1) - cellStiffOverlap c • cellStiffVec c 1
    let r0 := (cellStiffEig c - (842500 : ℝ)) • cellStiffVec c (-1) + cellSoftEig c • s
    r0 ⬝ᵥ r0 ≤ 328420000 := by
  intro c s r0
  have hm := paperChain_m_pos; have hj := paperChain_j_pos; have hγ := paperChain_gamma_ne_zero
  have hsp := paperChain_cell_spectral_bounds
  have he2 : cellStiffVec c (-1) ⬝ᵥ cellStiffVec c (-1) = 1 :=
    (cellVec_orthonormal c hm hj hγ (sgn := -1) (by norm_num)).1
  have hs_eq : s = (cellSoftVec c 1 ⬝ᵥ cellStiffVec c (-1)) • cellSoftVec c 1 :=
    cellStiff_orth_component c hm hj hγ
  have hs_norm : s ⬝ᵥ s = 1 - cellStiffOverlap c ^ 2 := by
    rw [hs_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      (cellVec_orthonormal c hm hj hγ (sgn := 1) (by norm_num)).2.1,
      mul_one, ← sq, cellSoftVec_stiffOverlap_sq c hm hj hγ]
  have hquad : ∀ a b : Fin 2 → ℝ, (a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := fun a b ↦ by
    have h0 : 0 ≤ (a - b) ⬝ᵥ (a - b) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rw [add_dotProduct, dotProduct_add, dotProduct_add]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm b a] at h0
    rw [dotProduct_comm b a]; linarith
  have ha := hquad ((cellStiffEig c - 842500) • cellStiffVec c (-1)) (cellSoftEig c • s)
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, he2, hs_norm] at ha
  have h1 : (cellStiffEig c - 842500) ^ 2 ≤ 9500 ^ 2 := by
    have : |cellStiffEig c - 842500| ≤ 9500 :=
      abs_le.mpr ⟨by linarith [hsp.2.2.1], by linarith [hsp.2.2.2.1]⟩
    nlinarith [sq_abs (cellStiffEig c - 842500), abs_nonneg (cellStiffEig c - 842500)]
  have h2 : cellSoftEig c ^ 2 * (1 - cellStiffOverlap c ^ 2) ≤ 8600 ^ 2 := by
    have : cellSoftEig c ^ 2 ≤ 8600 ^ 2 := by nlinarith [hsp.1, hsp.2.1]
    nlinarith [sq_nonneg (cellStiffOverlap c)]
  dsimp [r0]; nlinarith

private lemma paperChain_De_norm_sq_le :
    (cellDynMat paperChain (-1) *ᵥ cellStiffVec paperChain 1) ⬝ᵥ
      (cellDynMat paperChain (-1) *ᵥ cellStiffVec paperChain 1) ≤ 5776000000 := by
  have hm := paperChain_m_pos; have hj := paperChain_j_pos; have hγ := paperChain_gamma_ne_zero
  have hsp := paperChain_cell_spectral_bounds
  rw [cellDynMat_mulVec_sq paperChain hm hj hγ (sgn := -1) (by norm_num),
    show cellStiffVec paperChain (-1) ⬝ᵥ cellStiffVec paperChain 1 =
      cellStiffOverlap paperChain by rw [dotProduct_comm, cellStiffVec_overlap paperChain hm hj hγ],
    cellSoftVec_neg_stiffOverlap_sq paperChain hm hj hγ]
  have hst : cellStiffEig paperChain ^ 2 ≤ 834000 ^ 2 := by nlinarith [hsp.2.2.1, hsp.2.2.2.1]
  have hso : cellSoftEig paperChain ^ 2 ≤ 8600 ^ 2 := by nlinarith [hsp.1, hsp.2.1]
  have hdd : cellStiffOverlap paperChain ^ 2 ≤ (9 / 100 : ℝ) ^ 2 := by
    nlinarith [sq_abs (cellStiffOverlap paperChain), abs_nonneg (cellStiffOverlap paperChain),
      hsp.2.2.2.2]
  nlinarith [sq_nonneg (cellStiffOverlap paperChain)]

private lemma paperChain_r1_norm_sq_le {cb : ℝ} (hcb_lo : 0 ≤ cb) (hcb_hi : cb ≤ 2) :
    let c := paperChain
    let δ := cellStiffOverlap c
    let s := cellStiffVec c (-1) - δ • cellStiffVec c 1
    let r1 := -cellSoftEig c • s + (cb * δ) • (cellDynMat c (-1) *ᵥ cellStiffVec c 1) -
      ((842500 : ℝ) * δ) • cellStiffVec c 1
    r1 ⬝ᵥ r1 ≤ 5749430625 + 496398400 := by
  intro c δ s r1
  have hm := paperChain_m_pos; have hj := paperChain_j_pos; have hγ := paperChain_gamma_ne_zero
  have hsp := paperChain_cell_spectral_bounds
  rw [← cellVec_parseval c hm hj hγ (sgn := 1) (by norm_num) r1]
  have he1 : cellStiffVec c 1 ⬝ᵥ cellStiffVec c 1 = 1 :=
    (cellVec_orthonormal c hm hj hγ (sgn := 1) (by norm_num)).1
  have hes1 : cellStiffVec c 1 ⬝ᵥ cellSoftVec c 1 = 0 :=
    (cellVec_orthonormal c hm hj hγ (sgn := 1) (by norm_num)).2.2
  have hse1 : cellSoftVec c 1 ⬝ᵥ cellStiffVec c 1 = 0 := by rw [dotProduct_comm, hes1]
  have hs_eq : s = (cellSoftVec c 1 ⬝ᵥ cellStiffVec c (-1)) • cellSoftVec c 1 :=
    cellStiff_orth_component c hm hj hγ
  have he_s : cellStiffVec c 1 ⬝ᵥ s = 0 := by
    rw [hs_eq, dotProduct_smul, hes1, smul_eq_mul, mul_zero]
  have hs_s : cellSoftVec c 1 ⬝ᵥ s = cellSoftVec c 1 ⬝ᵥ cellStiffVec c (-1) := by
    rw [hs_eq, dotProduct_smul, (cellVec_orthonormal c hm hj hγ (sgn := 1) (by norm_num)).2.1,
      smul_eq_mul, mul_one]
  have hDe_e : cellStiffVec c 1 ⬝ᵥ (cellDynMat c (-1) *ᵥ cellStiffVec c 1) ∈
      Set.Icc (0 : ℝ) 15360 := by
    rw [cellDynMat_quadForm_spectral c hm hj hγ (sgn := -1) (by norm_num),
      show cellStiffVec c (-1) ⬝ᵥ cellStiffVec c 1 = δ by
        rw [dotProduct_comm, cellStiffVec_overlap c hm hj hγ],
      cellSoftVec_neg_stiffOverlap_sq c hm hj hγ]
    have hdd : δ ^ 2 ≤ (9 / 100 : ℝ) ^ 2 := by nlinarith [sq_abs δ, abs_nonneg δ, hsp.2.2.2.2]
    refine ⟨by nlinarith [hsp.1, hsp.2.2.1, sq_nonneg δ],
      by nlinarith [hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, sq_nonneg δ]⟩
  have hproj1 : (cellStiffVec c 1 ⬝ᵥ r1) ^ 2 ≤ 5749430625 := by
    have hval : cellStiffVec c 1 ⬝ᵥ r1 =
        δ * (cb * (cellStiffVec c 1 ⬝ᵥ (cellDynMat c (-1) *ᵥ cellStiffVec c 1)) - 842500) := by
      dsimp [r1]
      rw [dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        he_s, he1, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    have h1 : 0 ≤ cb * (cellStiffVec c 1 ⬝ᵥ (cellDynMat c (-1) *ᵥ cellStiffVec c 1)) :=
      mul_nonneg hcb_lo hDe_e.1
    have h2 : cb * (cellStiffVec c 1 ⬝ᵥ (cellDynMat c (-1) *ᵥ cellStiffVec c 1)) ≤ 30720 := by
      nlinarith [hcb_hi, hDe_e.2]
    have hfac : (cb * (cellStiffVec c 1 ⬝ᵥ (cellDynMat c (-1) *ᵥ cellStiffVec c 1)) -
        (842500 : ℝ)) ^ 2 ≤ 842500 ^ 2 := by nlinarith
    have hdd : δ ^ 2 ≤ (9 / 100 : ℝ) ^ 2 := by nlinarith [sq_abs δ, abs_nonneg δ, hsp.2.2.2.2]
    rw [hval, mul_pow]; nlinarith [sq_nonneg δ]
  have hproj2 : (cellSoftVec c 1 ⬝ᵥ r1) ^ 2 ≤ 496398400 := by
    have hval : cellSoftVec c 1 ⬝ᵥ r1 =
        -cellSoftEig c * (cellSoftVec c 1 ⬝ᵥ cellStiffVec c (-1)) +
          cb * δ * (cellSoftVec c 1 ⬝ᵥ (cellDynMat c (-1) *ᵥ cellStiffVec c 1)) := by
      dsimp [r1]
      rw [dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        hs_s, hse1, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    have hse_abs : |cellSoftVec c 1 ⬝ᵥ cellStiffVec c (-1)| ≤ 1 := by
      have hsq : (cellSoftVec c 1 ⬝ᵥ cellStiffVec c (-1)) ^ 2 ≤ 1 := by
        rw [cellSoftVec_stiffOverlap_sq c hm hj hγ]; nlinarith [sq_nonneg δ]
      nlinarith [sq_abs (cellSoftVec c 1 ⬝ᵥ cellStiffVec c (-1)),
        abs_nonneg (cellSoftVec c 1 ⬝ᵥ cellStiffVec c (-1))]
    have hDe_s_sq : (cellSoftVec c 1 ⬝ᵥ (cellDynMat c (-1) *ᵥ cellStiffVec c 1)) ^ 2 ≤
      76000 ^ 2 := by
      have hp := cellVec_parseval c hm hj hγ (sgn := 1) (by norm_num)
        (cellDynMat c (-1) *ᵥ cellStiffVec c 1)
      linarith [paperChain_De_norm_sq_le,
        sq_nonneg (cellStiffVec c 1 ⬝ᵥ (cellDynMat c (-1) *ᵥ cellStiffVec c 1))]
    have hDe_s_abs : |cellSoftVec c 1 ⬝ᵥ (cellDynMat c (-1) *ᵥ cellStiffVec c 1)| ≤ 76000 := by
      nlinarith [sq_abs (cellSoftVec c 1 ⬝ᵥ (cellDynMat c (-1) *ᵥ cellStiffVec c 1)),
        abs_nonneg (cellSoftVec c 1 ⬝ᵥ (cellDynMat c (-1) *ᵥ cellStiffVec c 1))]
    have hterm1 : |cellSoftEig c * (cellSoftVec c 1 ⬝ᵥ cellStiffVec c (-1))| ≤ 8600 := by
      rw [abs_mul, abs_of_pos hsp.1]; nlinarith [hsp.2.1, hse_abs]
    have hterm2 : |cb * δ * (cellSoftVec c 1 ⬝ᵥ (cellDynMat c (-1) *ᵥ cellStiffVec c 1))| ≤
      13680 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hcb_lo]
      have hcbδ : cb * |δ| ≤ 2 * (9 / 100) := by
        nlinarith [hcb_lo, hcb_hi, abs_nonneg δ, hsp.2.2.2.2]
      have hmul := mul_le_mul hcbδ hDe_s_abs (abs_nonneg _) (by norm_num)
      linarith
    have htot : |cellSoftVec c 1 ⬝ᵥ r1| ≤ 22280 := by
      rw [hval]
      calc |-cellSoftEig c * (cellSoftVec c 1 ⬝ᵥ cellStiffVec c (-1)) +
            cb * δ * (cellSoftVec c 1 ⬝ᵥ (cellDynMat c (-1) *ᵥ cellStiffVec c 1))|
          ≤ |-cellSoftEig c * (cellSoftVec c 1 ⬝ᵥ cellStiffVec c (-1))| +
            |cb * δ * (cellSoftVec c 1 ⬝ᵥ (cellDynMat c (-1) *ᵥ cellStiffVec c 1))| :=
              abs_add_le _ _
        _ ≤ 8600 + 13680 := by rw [neg_mul, abs_neg]; exact add_le_add hterm1 hterm2
        _ = 22280 := by norm_num
    nlinarith [sq_abs (cellSoftVec c 1 ⬝ᵥ r1), abs_nonneg (cellSoftVec c 1 ⬝ᵥ r1)]
  linarith

private lemma paperChain_r2_norm_sq_le :
    let c := paperChain
    let δ := cellStiffOverlap c
    let r2 := -(δ • (cellDynMat c (-1) *ᵥ cellStiffVec c 1))
    r2 ⬝ᵥ r2 ≤ 46785600 := by
  intro c δ r2
  have hsp := paperChain_cell_spectral_bounds
  dsimp [r2]
  rw [neg_dotProduct, dotProduct_neg, neg_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  have hdd : δ ^ 2 ≤ (9 / 100 : ℝ) ^ 2 := by nlinarith [sq_abs δ, abs_nonneg δ, hsp.2.2.2.2]
  have hnn : 0 ≤ (cellDynMat c (-1) *ᵥ cellStiffVec c 1) ⬝ᵥ
      (cellDynMat c (-1) *ᵥ cellStiffVec c 1) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  nlinarith [sq_nonneg δ, paperChain_De_norm_sq_le]

private lemma parityTrialEmbed_residual_norm_sq {σ : ℝ} (hσ : σ ^ 2 = 1) {L : ℕ} (hL : 2 ≤ L) :
    let v := boundaryParityTrial paperChain L
    let z := parityTrialEmbed σ L v
    let u := truncatedChainMat paperChain L *ᵥ z - (842500 : ℝ) • z
    u ⬝ᵥ u ≤ 82500 ^ 2 * (v ⬝ᵥ v) := by
  intro v z u
  have hm := paperChain_m_pos; have hj := paperChain_j_pos; have hγ := paperChain_gamma_ne_zero
  have hsp := paperChain_cell_spectral_bounds
  set δ : ℝ := cellStiffOverlap paperChain
  set s : Fin 2 → ℝ := cellStiffVec paperChain (-1) - δ • cellStiffVec paperChain 1
  set cb : ℝ := if L = 2 then 1 - σ else 1
  have hu_par : ∀ p, u (parityEquiv L p) = σ * u p := fun p ↦ by
    change (truncatedChainMat paperChain L *ᵥ z) (parityEquiv L p) -
        (842500 : ℝ) * z (parityEquiv L p) =
      σ * ((truncatedChainMat paperChain L *ᵥ z) p - (842500 : ℝ) * z p)
    dsimp [z]
    rw [parityTrialEmbed_mulVec_parity paperChain hσ L v p, parityTrialEmbed_parity hσ L v p]
    ring
  have hs_dyn : cellDynMat paperChain 1 *ᵥ s = cellSoftEig paperChain • s := by
    dsimp [s, δ]
    rw [cellStiff_orth_component paperChain hm hj hγ, Matrix.mulVec_smul,
      cellDynMat_mulVec_soft paperChain hm hj hγ (sgn := 1) (by norm_num), smul_comm]
  have hz_site : ∀ (j : ℕ) (hj_lt : j < 2 * L),
      (fun α ↦ z (⟨j, hj_lt⟩, α)) =
        if j = 0 then (1 / Real.sqrt 2) • cellStiffVec paperChain (-1)
        else if j = 1 then (1 / Real.sqrt 2) • (δ • cellStiffVec paperChain 1)
        else if j = 2 * L - 2 then (σ * (1 / Real.sqrt 2)) • (δ • cellStiffVec paperChain 1)
        else if j = 2 * L - 1 then (σ * (1 / Real.sqrt 2)) • cellStiffVec paperChain (-1)
        else 0 := fun j hj_lt ↦ by
    ext α
    dsimp [z, parityTrialEmbed, v, boundaryParityTrial]
    by_cases hlt : j < L
    · rw [dite_eq_left hlt]
      simp only [show j ≠ 2 * L - 2 by omega, show j ≠ 2 * L - 1 by omega, ite_false]
      split_ifs <;> simp [smul_eq_mul, δ]
    · rw [dite_eq_right hlt, ite_eq_right (show j ≠ 0 by omega),
        ite_eq_right (show j ≠ 1 by omega)]
      simp only [show (2 * L - 1 - j = 0) ↔ (j = 2 * L - 1) by omega,
        show (2 * L - 1 - j = 1) ↔ (j = 2 * L - 2) by omega]
      by_cases h2 : j = 2 * L - 2
      · rw [ite_eq_left h2, ite_eq_right (show j ≠ 2 * L - 1 by omega), ite_eq_left h2]
        simp [smul_eq_mul, δ]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases hlast : j = 2 * L - 1
        · rw [ite_eq_left hlast, ite_eq_left hlast]
          simp
        · rw [ite_eq_right hlast, ite_eq_right hlast]
          simp
  have hz0 : (fun α ↦ z (⟨0, by omega⟩, α)) =
      (1 / Real.sqrt 2) • cellStiffVec paperChain (-1) := by rw [hz_site 0 (by omega)]; simp
  have hz1 : (fun α ↦ z (⟨1, by omega⟩, α)) =
      (1 / Real.sqrt 2) • (δ • cellStiffVec paperChain 1) := by rw [hz_site 1 (by omega)]; simp
  have hz_ge2 : ∀ (k : ℕ) (_hk : 2 ≤ k) (hkl : k < L),
      (fun α ↦ z (⟨k, by omega⟩, α)) = 0 := fun k hk hkl ↦ by
    rw [hz_site k (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  have hL1 : 1 ≤ L := by omega
  have hDe_m : cellDynMat paperChain (-1) *ᵥ cellStiffVec paperChain (-1) =
      cellStiffEig paperChain • cellStiffVec paperChain (-1) :=
    cellDynMat_mulVec_stiff paperChain hm hj hγ (sgn := -1) (by norm_num)
  have hu_site_0 : (fun α ↦ u (⟨0, by omega⟩, α)) =
      (1 / Real.sqrt 2) • ((cellStiffEig paperChain - 842500) • cellStiffVec paperChain (-1) +
        cellSoftEig paperChain • s) := by
    have hk := truncatedChainMat_mulVec_site_zero paperChain hL1 z
    have hsub : (fun α ↦ u (⟨0, by omega⟩, α)) =
        (fun α ↦ (truncatedChainMat paperChain L *ᵥ z) (⟨0, by omega⟩, α)) -
        (842500 : ℝ) • (fun α ↦ z (⟨0, by omega⟩, α)) := rfl
    have h01 : (fun α ↦ z (⟨0, by omega⟩, α) - z (⟨1, by omega⟩, α)) = (1 / Real.sqrt 2) • s := by
      ext α; have ha := congrFun hz0 α; have hb := congrFun hz1 α
      simp only [Pi.smul_apply, smul_eq_mul] at ha hb ⊢; rw [ha, hb]; dsimp [s]; ring
    rw [hsub, hk, hz0, h01, Matrix.mulVec_smul, Matrix.mulVec_smul, hDe_m, hs_dyn]
    ext α; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hu_site_1 : (fun α ↦ u (⟨1, by omega⟩, α)) =
      (1 / Real.sqrt 2) • (-cellSoftEig paperChain • s +
        (cb * δ) • (cellDynMat paperChain (-1) *ᵥ cellStiffVec paperChain 1) -
        ((842500 : ℝ) * δ) • cellStiffVec paperChain 1) := by
    have hk := truncatedChainMat_mulVec_site_interior paperChain hL1 z (k :=
      1) (by omega) (by omega)
    have hsub : (fun α ↦ u (⟨1, by omega⟩, α)) =
        (fun α ↦ (truncatedChainMat paperChain L *ᵥ z) (⟨1, by omega⟩, α)) -
        (842500 : ℝ) • (fun α ↦ z (⟨1, by omega⟩, α)) := rfl
    have h01 : (fun α ↦ z (⟨1 - 1, by omega⟩, α) - z (⟨1, by omega⟩, α)) =
        (1 / Real.sqrt 2) • s := by
      ext α; have ha := congrFun hz0 α; have hb := congrFun hz1 α
      simp only [Pi.smul_apply, smul_eq_mul] at ha hb ⊢
      change z (⟨0, by omega⟩, α) - z (⟨1, by omega⟩, α) = _; rw [ha, hb]; dsimp [s]; ring
    have h12 : (fun α ↦ z (⟨1, by omega⟩, α) - z (⟨1 + 1, by omega⟩, α)) =
        (cb * (1 / Real.sqrt 2) * δ) • cellStiffVec paperChain 1 := by
      ext α
      have ha := congrFun hz1 α
      simp only [Pi.smul_apply, smul_eq_mul] at ha
      change z (⟨1, by omega⟩, α) - z (⟨2, by omega⟩, α) = _
      by_cases h2 : L = 2
      · have hz_at2 : z (⟨2, by omega⟩, α) =
            (σ * (1 / Real.sqrt 2)) * (δ * cellStiffVec paperChain 1 α) := by
          have h := hz_site 2 (by omega)
          rw [ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)] at h
          simpa [Pi.smul_apply, smul_eq_mul] using congrFun h α
        rw [ha, hz_at2]; dsimp [cb]; rw [ite_eq_left h2]; ring
      · have h3 : 3 ≤ L := by omega
        have hz_at2 : z (⟨2, by omega⟩, α) = 0 := congrFun (hz_ge2 2 (by omega) h3) α
        rw [ha, hz_at2]; dsimp [cb]; rw [ite_eq_right h2]; ring
    rw [hsub, hk, bondSgn_zero, bondSgn_one, h01, h12, hz1, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hs_dyn]
    ext α; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hu_site_2 : ∀ (h3 : 3 ≤ L), (fun α ↦ u (⟨2, by omega⟩, α)) =
      (1 / Real.sqrt 2) • (-(δ • (cellDynMat paperChain (-1) *ᵥ cellStiffVec paperChain 1))) :=
    fun h3 ↦ by
    have hk := truncatedChainMat_mulVec_site_interior paperChain hL1 z (k :=
      2) (by omega) (by omega)
    have hsub : (fun α ↦ u (⟨2, by omega⟩, α)) =
        (fun α ↦ (truncatedChainMat paperChain L *ᵥ z) (⟨2, by omega⟩, α)) -
        (842500 : ℝ) • (fun α ↦ z (⟨2, by omega⟩, α)) := rfl
    have hz2 := hz_ge2 2 (by omega) h3
    have hz3 : (fun α ↦ z (⟨2 + 1, by omega⟩, α)) = 0 := by
      rw [hz_site 3 (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    have h23 : (fun α ↦ z (⟨2, by omega⟩, α) - z (⟨2 + 1, by omega⟩, α)) = 0 := by
      ext α; change z (⟨2, by omega⟩, α) - z (⟨3, by omega⟩, α) = 0
      rw [congrFun hz2 α, congrFun hz3 α]; simp
    have h12 : (fun α ↦ z (⟨2 - 1, by omega⟩, α) - z (⟨2, by omega⟩, α)) =
        (1 / Real.sqrt 2) • (δ • cellStiffVec paperChain 1) := by
      ext α; change z (⟨1, by omega⟩, α) - z (⟨2, by omega⟩, α) = _
      rw [congrFun hz1 α, congrFun hz2 α]; simp
    rw [hsub, hk, bondSgn_one, h23, h12, hz2, Matrix.mulVec_zero, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
    ext α; simp only [Pi.sub_apply, Pi.zero_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hu_site_ge3 : ∀ k : Fin L, 3 ≤ k.1 → (fun α ↦ u (⟨k.1, by omega⟩, α)) = 0 := fun k hk3 ↦ by
    have hk := truncatedChainMat_mulVec_site_interior paperChain hL1 z (k := k.1)
      (by omega) (by omega)
    have hsub : (fun α ↦ u (⟨k.1, by omega⟩, α)) =
        (fun α ↦ (truncatedChainMat paperChain L *ᵥ z) (⟨k.1, by omega⟩, α)) -
        (842500 : ℝ) • (fun α ↦ z (⟨k.1, by omega⟩, α)) := rfl
    have hzk := hz_ge2 k.1 (by omega) k.2
    have hzk_prev := hz_ge2 (k.1 - 1) (by omega) (by omega)
    have hzk_next : (fun α ↦ z (⟨k.1 + 1, by omega⟩, α)) = 0 := by
      rw [hz_site (k.1 + 1) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    have hd1 : (fun α ↦ z (⟨k.1, by omega⟩, α) - z (⟨k.1 + 1, by omega⟩, α)) = 0 := by
      ext α; rw [congrFun hzk α, congrFun hzk_next α]; simp
    have hd2 : (fun α ↦ z (⟨k.1 - 1, by omega⟩, α) - z (⟨k.1, by omega⟩, α)) = 0 := by
      ext α; rw [congrFun hzk_prev α, congrFun hzk α]; simp
    rw [hsub, hk, hd1, hd2, hzk, Matrix.mulVec_zero, Matrix.mulVec_zero]
    ext α; simp
  have hsqrt2_sq : 2 * (1 / Real.sqrt 2) ^ 2 = 1 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith
  let r0 := (cellStiffEig paperChain - (842500 : ℝ)) • cellStiffVec paperChain (-1) +
    cellSoftEig paperChain • s
  let r1 := -cellSoftEig paperChain • s +
    (cb * δ) • (cellDynMat paperChain (-1) *ᵥ cellStiffVec paperChain 1) -
    ((842500 : ℝ) * δ) • cellStiffVec paperChain 1
  let r2 := -(δ • (cellDynMat paperChain (-1) *ᵥ cellStiffVec paperChain 1))
  have hcb_bounds : 0 ≤ cb ∧ cb ≤ 2 := by
    dsimp [cb]; split_ifs
    · have : -1 ≤ σ ∧ σ ≤ 1 := ⟨by nlinarith [hσ, sq_nonneg (σ + 1)],
        by nlinarith [hσ, sq_nonneg (σ - 1)]⟩
      exact ⟨by linarith, by linarith⟩
    · norm_num
  have hu_eq : u ⬝ᵥ u = r0 ⬝ᵥ r0 + r1 ⬝ᵥ r1 + (if 3 ≤ L then r2 ⬝ᵥ r2 else 0) := by
    rw [dotProduct_self_of_parity hσ L u hu_par,
      sum_fin_support_three hL _ fun k hk ↦ by rw [hu_site_ge3 k hk, dotProduct_zero]]
    rw [hu_site_0, hu_site_1, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have h2 : (if h3 : 3 ≤ L then (fun α ↦ u (⟨2, by omega⟩, α)) ⬝ᵥ
          (fun α ↦ u (⟨2, by omega⟩, α)) else 0) =
        (1 / Real.sqrt 2) ^ 2 * (if 3 ≤ L then r2 ⬝ᵥ r2 else 0) := by
      split_ifs with h3
      · rw [hu_site_2 h3, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        dsimp [r2]; ring
      · ring
    rw [h2]
    calc 2 * ((1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (r0 ⬝ᵥ r0))) +
          (1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (r1 ⬝ᵥ r1))) +
          (1 / Real.sqrt 2) ^ 2 * (if 3 ≤ L then r2 ⬝ᵥ r2 else 0))
        = (2 * (1 / Real.sqrt 2) ^ 2) *
            (r0 ⬝ᵥ r0 + r1 ⬝ᵥ r1 + (if 3 ≤ L then r2 ⬝ᵥ r2 else 0)) := by ring
      _ = r0 ⬝ᵥ r0 + r1 ⬝ᵥ r1 + (if 3 ≤ L then r2 ⬝ᵥ r2 else 0) := by rw [hsqrt2_sq, one_mul]
  have hr2_le := paperChain_r2_norm_sq_le
  have hif_le : (if 3 ≤ L then r2 ⬝ᵥ r2 else 0) ≤ 46785600 := by split_ifs <;> linarith
  have hvv_ge : (1 : ℝ) ≤ v ⬝ᵥ v := by
    rw [boundaryParityTrial_dotProduct_self paperChain hm hj hγ hL]; nlinarith [sq_nonneg δ]
  have hnum : r0 ⬝ᵥ r0 + r1 ⬝ᵥ r1 + (if 3 ≤ L then r2 ⬝ᵥ r2 else 0) ≤ 82500 ^ 2 := by
    linarith [paperChain_r0_norm_sq_le, paperChain_r1_norm_sq_le hcb_bounds.1 hcb_bounds.2, hif_le]
  rw [hu_eq]; nlinarith

/-- Krylov–Bogoliubov residual bound for `evenParityMat paperChain L` (`2 ≤ L`) around
`μ₀ = 842500` with radius `82500`. -/
theorem evenParityMat_residual_le_paperChain {L : ℕ} (hL : 2 ≤ L) :
    let v := boundaryParityTrial paperChain L
    ((evenParityMat paperChain L - (842500 : ℝ) • 1) *ᵥ v) ⬝ᵥ
        ((evenParityMat paperChain L - (842500 : ℝ) • 1) *ᵥ v) ≤
      82500 ^ 2 * (v ⬝ᵥ v) := by
  intro v
  have hres := parityTrialEmbed_residual_norm_sq (σ := 1) (by norm_num) hL
  have heq : evenEmbed L ((evenParityMat paperChain L - (842500 : ℝ) • 1) *ᵥ v) =
      truncatedChainMat paperChain L *ᵥ parityTrialEmbed 1 L v -
        (842500 : ℝ) • parityTrialEmbed 1 L v := by
    have hsplit : evenEmbed L ((evenParityMat paperChain L - (842500 : ℝ) • 1) *ᵥ v) =
        evenEmbed L (evenParityMat paperChain L *ᵥ v) - (842500 : ℝ) • evenEmbed L v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext p
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, evenEmbed_apply]
      split_ifs <;> ring
    rw [hsplit, ← truncatedChainMat_mulVec_evenEmbed, parityTrialEmbed_one]
  rw [← evenEmbed_dotProduct L, heq]; exact hres

/-- Krylov–Bogoliubov residual bound for `oddParityMat paperChain L` (`2 ≤ L`) around
`μ₀ = 842500` with radius `82500`. -/
theorem oddParityMat_residual_le_paperChain {L : ℕ} (hL : 2 ≤ L) :
    let v := boundaryParityTrial paperChain L
    ((oddParityMat paperChain L - (842500 : ℝ) • 1) *ᵥ v) ⬝ᵥ
        ((oddParityMat paperChain L - (842500 : ℝ) • 1) *ᵥ v) ≤
      82500 ^ 2 * (v ⬝ᵥ v) := by
  intro v
  have hres := parityTrialEmbed_residual_norm_sq (σ := -1) (by norm_num) hL
  have heq : oddEmbed L ((oddParityMat paperChain L - (842500 : ℝ) • 1) *ᵥ v) =
      truncatedChainMat paperChain L *ᵥ parityTrialEmbed (-1) L v -
        (842500 : ℝ) • parityTrialEmbed (-1) L v := by
    have hsplit : oddEmbed L ((oddParityMat paperChain L - (842500 : ℝ) • 1) *ᵥ v) =
        oddEmbed L (oddParityMat paperChain L *ᵥ v) - (842500 : ℝ) • oddEmbed L v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext p
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, oddEmbed_apply]
      split_ifs <;> ring
    rw [hsplit, ← truncatedChainMat_mulVec_oddEmbed, parityTrialEmbed_neg_one]
  rw [← oddEmbed_dotProduct L, heq]; exact hres

private lemma exists_eigenvector_mem_Icc_of_residual_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {v : n → ℝ} (hv : 0 < v ⬝ᵥ v) (μ₀ ε : ℝ)
    (hε : 0 ≤ ε) (hres : ((A - μ₀ • 1) *ᵥ v) ⬝ᵥ ((A - μ₀ • 1) *ᵥ v) ≤ ε ^ 2 * (v ⬝ᵥ v)) :
    ∃ (w : n → ℝ) (μ : ℝ), w ≠ 0 ∧ μ ∈ Set.Icc (μ₀ - ε) (μ₀ + ε) ∧ A *ᵥ w = μ • w := by
  let vE : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hv_norm_sq : ‖vE‖ ^ 2 = v ⬝ᵥ v := norm_sq_eucl vE
  have hv_pos : 0 < ‖vE‖ := by
    have hsq : 0 < ‖vE‖ ^ 2 := by rw [hv_norm_sq]; exact hv
    exact lt_of_le_of_ne (norm_nonneg vE) fun h ↦ by rw [← h] at hsq; norm_num at hsq
  have hresE : ‖A.toEuclideanLin vE - μ₀ • vE‖ ≤ ε * ‖vE‖ := by
    have heq : (A.toEuclideanLin vE - μ₀ • vE).ofLp = (A - μ₀ • 1) *ᵥ v := by
      ext i; simp [vE, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hsq : ‖A.toEuclideanLin vE - μ₀ • vE‖ ^ 2 ≤ (ε * ‖vE‖) ^ 2 := by
      rw [norm_sq_eucl, heq, mul_pow, hv_norm_sq]; exact hres
    exact le_of_sq_le_sq hsq (mul_nonneg hε (norm_nonneg vE))
  obtain ⟨i, hi⟩ := hA.exists_eigenvalue_mem_Icc_of_residual_le hv_pos μ₀ ε hresE
  let j : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev
  have heig : hA.eigenvalues j = hA.eigenvaluesInc i := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues]
    simp only [j, Equiv.symm_apply_apply]
  have hw0 : (hA.eigenvectorBasis j).ofLp ≠ 0 :=
    fun h ↦ (hA.eigenvectorBasis.orthonormal.ne_zero j) (WithLp.ofLp_injective 2 h)
  refine ⟨(hA.eigenvectorBasis j).ofLp, hA.eigenvaluesInc i, hw0, hi, ?_⟩
  rw [← heig]; exact hA.mulVec_eigenvectorBasis j

/-- Existence of an even-parity topological boundary eigenmode of `evenParityMat paperChain L`
in `[760000, 925000]` for all `2 ≤ L`. -/
theorem exists_evenParity_boundary_eigenvector_paperChain {L : ℕ} (hL : 2 ≤ L) :
    ∃ (v : Fin L × Fin 2 → ℝ) (μ : ℝ),
      v ≠ 0 ∧ μ ∈ Set.Icc (760000 : ℝ) 925000 ∧ evenParityMat paperChain L *ᵥ v = μ • v := by
  have hv_pos : 0 < boundaryParityTrial paperChain L ⬝ᵥ boundaryParityTrial paperChain L := by
    rw [boundaryParityTrial_dotProduct_self paperChain paperChain_m_pos paperChain_j_pos
      paperChain_gamma_ne_zero hL]
    nlinarith [sq_nonneg (cellStiffOverlap paperChain)]
  obtain ⟨w, μ, hw0, hμ, hmul⟩ := exists_eigenvector_mem_Icc_of_residual_sq
    (evenParityMat_isHermitian paperChain L) hv_pos 842500 82500 (by norm_num)
    (evenParityMat_residual_le_paperChain hL)
  refine ⟨w, μ, hw0, ?_, hmul⟩; norm_num at hμ; exact hμ

/-- Existence of an odd-parity topological boundary eigenmode of `oddParityMat paperChain L`
in `[760000, 925000]` for all `2 ≤ L`. -/
theorem exists_oddParity_boundary_eigenvector_paperChain {L : ℕ} (hL : 2 ≤ L) :
    ∃ (w : Fin L × Fin 2 → ℝ) (μ : ℝ),
      w ≠ 0 ∧ μ ∈ Set.Icc (760000 : ℝ) 925000 ∧ oddParityMat paperChain L *ᵥ w = μ • w := by
  have hv_pos : 0 < boundaryParityTrial paperChain L ⬝ᵥ boundaryParityTrial paperChain L := by
    rw [boundaryParityTrial_dotProduct_self paperChain paperChain_m_pos paperChain_j_pos
      paperChain_gamma_ne_zero hL]
    nlinarith [sq_nonneg (cellStiffOverlap paperChain)]
  obtain ⟨w, μ, hw0, hμ, hmul⟩ := exists_eigenvector_mem_Icc_of_residual_sq
    (oddParityMat_isHermitian paperChain L) hv_pos 842500 82500 (by norm_num)
    (oddParityMat_residual_le_paperChain hL)
  refine ⟨w, μ, hw0, ?_, hmul⟩; norm_num at hμ; exact hμ

/-- Existence of two strictly orthogonal nonzero eigenvectors `z_even` and `z_odd` of
`truncatedChainMat paperChain L` (`2 ≤ L`) with eigenvalues in `[760000, 925000]`. -/
theorem exists_orthogonal_boundary_modes_paperChain {L : ℕ} (hL : 2 ≤ L) :
    ∃ (z_even z_odd : Fin (2 * L) × Fin 2 → ℝ) (μ_even μ_odd : ℝ),
      z_even ≠ 0 ∧ z_odd ≠ 0 ∧ z_even ⬝ᵥ z_odd = 0 ∧
      μ_even ∈ Set.Icc (760000 : ℝ) 925000 ∧ μ_odd ∈ Set.Icc (760000 : ℝ) 925000 ∧
      truncatedChainMat paperChain L *ᵥ z_even = μ_even • z_even ∧
      truncatedChainMat paperChain L *ᵥ z_odd = μ_odd • z_odd := by
  obtain ⟨v, μ_even, hv0, hμ_even, hve⟩ := exists_evenParity_boundary_eigenvector_paperChain hL
  obtain ⟨w, μ_odd, hw0, hμ_odd, hwo⟩ := exists_oddParity_boundary_eigenvector_paperChain hL
  have hnz : ∀ {x : Fin L × Fin 2 → ℝ} (_hx : x ≠ 0) (f : Fin (2 * L) × Fin 2 → ℝ),
      f ⬝ᵥ f = x ⬝ᵥ x → f ≠ 0 := fun {x} hx f hf h0 ↦ by
    rw [h0, dotProduct_zero] at hf
    exact hx (funext fun i ↦ mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun j _ ↦ mul_self_nonneg (x j)).mp hf.symm i (Finset.mem_univ i)))
  exact ⟨evenEmbed L v, oddEmbed L w, μ_even, μ_odd,
    hnz hv0 _ (evenEmbed_dotProduct L v v), hnz hw0 _ (oddEmbed_dotProduct L w w),
    evenEmbed_dotProduct_oddEmbed L v w, hμ_even, hμ_odd,
    evenParityMat_lift_eigenvector paperChain L hve,
    oddParityMat_lift_eigenvector paperChain L hwo⟩

/-- Complete eigenvalue classification for the finite truncated alternating-chirality Kresling chain
`truncatedChainMat paperChain L` (`2 ≤ L`): the lower `2 L - 1` modes satisfy `λ_i ≤ 19000`, the
two topological boundary modes `λ_{2 L - 1}, λ_{2 L}` lie in `[760000, 925000]`, and the upper
`2 L - 1` modes satisfy `1515000 ≤ λ_i`. -/
theorem truncatedChainMat_spectrum_classification_paperChain {L : ℕ} (hL : 2 ≤ L) :
    let hK := truncatedChainMat_isHermitian paperChain L
    (∀ i : Fin (Fintype.card (Fin (2 * L) × Fin 2)),
        i.1 < 2 * L - 1 → hK.eigenvaluesInc i ≤ 19000) ∧
      hK.eigenvaluesInc ⟨2 * L - 1, by simp [Fintype.card_prod]; omega⟩ ∈
        Set.Icc (760000 : ℝ) 925000 ∧
      hK.eigenvaluesInc ⟨2 * L, by simp [Fintype.card_prod]; omega⟩ ∈
        Set.Icc (760000 : ℝ) 925000 ∧
      (∀ i : Fin (Fintype.card (Fin (2 * L) × Fin 2)),
        2 * L + 1 ≤ i.1 → 1515000 ≤ hK.eigenvaluesInc i) := by
  have hK := truncatedChainMat_isHermitian paperChain L
  obtain ⟨hlo, hhi, -, -⟩ := truncatedChainMat_bulk_gap_paperChain (L := L) (by omega)
  obtain ⟨z₁, z₂, μ₁, μ₂, hz₁0, hz₂0, hz₁₂, hμ₁, hμ₂, hKz₁, hKz₂⟩ :=
    exists_orthogonal_boundary_modes_paperChain hL
  let T : Finset (Fin (2 * L) × Fin 2) :=
    Finset.univ.filter fun j ↦ hK.eigenvalues j ∈ Set.Icc (760000 : ℝ) 925000
  let S : Finset (Fin (Fintype.card (Fin (2 * L) × Fin 2))) :=
    Finset.univ.filter fun i ↦ hK.eigenvaluesInc i ∈ Set.Icc (760000 : ℝ) 925000
  let e : Fin (Fintype.card (Fin (2 * L) × Fin 2)) ≃ (Fin (2 * L) × Fin 2) :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  have heig : ∀ i, hK.eigenvalues (e i) = hK.eigenvaluesInc i := fun i ↦ by
    rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues]; simp [e]
  have hS_card : T.card = S.card := by
    rw [← Finset.card_map e.toEmbedding]; congr 1; ext j
    simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    refine ⟨fun hj ↦ ⟨e.symm j, ?_, Equiv.apply_symm_apply _ _⟩,
      fun ⟨i, hi, hij⟩ ↦ hij ▸ (heig i).symm ▸ hi⟩
    rw [← heig (e.symm j), Equiv.apply_symm_apply]; exact hj
  have hmem_VS : ∀ {z : Fin (2 * L) × Fin 2 → ℝ} {μ : ℝ},
      μ ∈ Set.Icc (760000 : ℝ) 925000 → truncatedChainMat paperChain L *ᵥ z = μ • z →
      WithLp.toLp 2 z ∈ Submodule.span ℝ (Set.range fun t : T ↦ hK.eigenvectorBasis t.1) := by
    intro z μ hμ hKz
    let zE : EuclideanSpace ℝ (Fin (2 * L) × Fin 2) := WithLp.toLp 2 z
    have hcoord : ∀ j : Fin (2 * L) × Fin 2, j ∉ T →
        (hK.eigenvectorBasis.repr zE).ofLp j = 0 := fun j hj ↦ by
      have hne : hK.eigenvalues j ≠ μ :=
        fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h ▸ hμ⟩)
      have hT : (truncatedChainMat paperChain L)ᵀ = truncatedChainMat paperChain L := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.eq
      have h1 : ⟪(truncatedChainMat paperChain L).toEuclideanLin (hK.eigenvectorBasis j), zE⟫_ℝ =
          ⟪hK.eigenvectorBasis j, (truncatedChainMat paperChain L).toEuclideanLin zE⟫_ℝ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
        rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hT, dotProduct_comm]
      have h2 : (truncatedChainMat paperChain L).toEuclideanLin (hK.eigenvectorBasis j) =
          hK.eigenvalues j • hK.eigenvectorBasis j := by
        ext p; simpa [Matrix.toLpLin_apply] using congrFun (hK.mulVec_eigenvectorBasis j) p
      have h3 : (truncatedChainMat paperChain L).toEuclideanLin zE = μ • zE := by
        ext p; simpa [zE, Matrix.toLpLin_apply] using congrFun hKz p
      rw [h2, h3, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h1
      rw [hK.eigenvectorBasis.repr_apply_apply]
      exact eq_zero_of_ne_zero_of_mul_right_eq_zero (sub_ne_zero.mpr hne) (by linarith)
    change zE ∈ Submodule.span ℝ (Set.range fun t : T ↦ hK.eigenvectorBasis t.1)
    rw [← hK.eigenvectorBasis.sum_repr zE]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : j ∈ T
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · rw [hcoord j hj, zero_smul]; exact Submodule.zero_mem _
  have h2_le_T : 2 ≤ T.card := by
    let z₁E : EuclideanSpace ℝ (Fin (2 * L) × Fin 2) := WithLp.toLp 2 z₁
    let z₂E : EuclideanSpace ℝ (Fin (2 * L) × Fin 2) := WithLp.toLp 2 z₂
    have horth : ⟪z₁E, z₂E⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; exact hz₁₂
    have hli : LinearIndependent ℝ ![z₁E, z₂E] := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      have hi0 := congrArg (fun x ↦ ⟪z₁E, x⟫_ℝ) ha
      have hi1 := congrArg (fun x ↦ ⟪z₂E, x⟫_ℝ) ha
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_right,
        inner_smul_right, inner_zero_right, horth, mul_zero, add_zero, zero_add,
        real_inner_self_eq_norm_sq, real_inner_comm z₁E z₂E] at hi0 hi1
      fin_cases i
      · exact (mul_eq_zero.mp hi0).resolve_right
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h ↦ hz₁0 (congrArg WithLp.ofLp h)))
      · exact (mul_eq_zero.mp hi1).resolve_right
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h ↦ hz₂0 (congrArg WithLp.ofLp h)))
    have hW_le : Submodule.span ℝ (Set.range ![z₁E, z₂E]) ≤
        Submodule.span ℝ (Set.range fun t : T ↦ hK.eigenvectorBasis t.1) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
      · exact hmem_VS hμ₁ hKz₁
      · exact hmem_VS hμ₂ hKz₂
    have hliV : LinearIndependent ℝ (fun t : T ↦ hK.eigenvectorBasis t.1) :=
      hK.eigenvectorBasis.orthonormal.linearIndependent.comp Subtype.val
        fun _ _ h ↦ Subtype.ext h
    have hV_dim : Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun t : T ↦ hK.eigenvectorBasis t.1)) = T.card := by
      rw [finrank_span_eq_card hliV, Fintype.card_coe]
    calc 2 = Module.finrank ℝ (Submodule.span ℝ (Set.range ![z₁E, z₂E])) := by
          rw [finrank_span_eq_card hli, Fintype.card_fin]
      _ ≤ _ := Submodule.finrank_mono hW_le
      _ = T.card := hV_dim
  let i₁ : Fin (Fintype.card (Fin (2 * L) × Fin 2)) :=
    ⟨2 * L - 1, by simp [Fintype.card_prod]; omega⟩
  let i₂ : Fin (Fintype.card (Fin (2 * L) × Fin 2)) :=
    ⟨2 * L, by simp [Fintype.card_prod]; omega⟩
  have hS_sub : S ⊆ ({i₁, i₂} : Finset (Fin (Fintype.card (Fin (2 * L) × Fin 2)))) := by
    intro i hi
    have hmem := (Finset.mem_filter.mp hi).2
    have hge : 2 * L - 1 ≤ i.1 := by by_contra h; linarith [hlo i (lt_of_not_ge h), hmem.1]
    have hlt : i.1 < 2 * L + 1 := by by_contra h; linarith [hhi i (le_of_not_gt h), hmem.2]
    rcases show i.1 = 2 * L - 1 ∨ i.1 = 2 * L by omega with h | h
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h)))
  have hS_eq : S = ({i₁, i₂} : Finset _) :=
    Finset.eq_of_subset_of_card_le hS_sub
      (by have := Finset.card_le_two (a := i₁) (b := i₂); omega)
  have hi₁ : i₁ ∈ S := hS_eq.symm ▸ Finset.mem_insert_self i₁ {i₂}
  have hi₂ : i₂ ∈ S := hS_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
  exact ⟨hlo, (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2, hhi⟩

/-- Concrete `L = 16` (`64`-mode, Fig. 2(c)) spectral classification of
`truncatedChainMat paperChain 16`: the lower `31` modes satisfy `λ_i ≤ 19000`, the two topological
boundary modes `λ_31, λ_32` lie in `[760000, 925000]`, and the upper `31` modes satisfy
`1515000 ≤ λ_i`. -/
theorem truncatedChainMat_spectrum_64_modes_paperChain :
    let hK := truncatedChainMat_isHermitian paperChain 16
    (∀ i : Fin (Fintype.card (Fin (2 * 16) × Fin 2)),
        i.1 < 31 → hK.eigenvaluesInc i ≤ 19000) ∧
      hK.eigenvaluesInc ⟨31, by simp [Fintype.card_prod]⟩ ∈ Set.Icc (760000 : ℝ) 925000 ∧
      hK.eigenvaluesInc ⟨32, by simp [Fintype.card_prod]⟩ ∈ Set.Icc (760000 : ℝ) 925000 ∧
      (∀ i : Fin (Fintype.card (Fin (2 * 16) × Fin 2)),
        33 ≤ i.1 → 1515000 ≤ hK.eigenvaluesInc i) := by
  simpa using truncatedChainMat_spectrum_classification_paperChain (L := 16) (by norm_num)

end BoundaryParityModes

end Papers.arxiv_2303_04323

end
