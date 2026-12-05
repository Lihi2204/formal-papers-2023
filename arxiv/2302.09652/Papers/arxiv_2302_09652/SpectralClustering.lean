module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Jiang Zhu, "Communication-Efficient
   Distributed Graph Clustering and Sparsification under Duplication Models", arXiv:2302.09652,
   https://arxiv.org/abs/2302.09652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09652.Defs
public import Papers.arxiv_2302_09652.SpectralSparsification
public import Papers.arxiv_2302_09652.SpectralSparsificationMP

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Distributed Spectral Graph Clustering (`thm:conductance`, `thm:spectralclustering`, Theorem 4)

This module formalizes Section 4.1 (*Clustering in the Sparsifier*) and Appendix A.3
(`main.tex:383–400`, `690–748`) of Chun Jiang Zhu (`arXiv:2302.09652`):

1. **Lemma 1 (`thm_conductance`, `main.tex:704`, `[CSW+16]`)**: any `(1 + ε)`-spectral sparsifier
   `H` of `G` with `0 ≤ ε ≤ 1 / 3` preserves every vertex degree, volume, cut weight, one-sided
   conductance `φ(S)`, and `k`-way expansion `ρ(k)` within factor `[0.5, 2]`.
2. **Normalized Laplacian eigenvalue preservation (`normLapEigenvalue_sparsifier_bounds`,
   `main.tex:731–746`)**: via Courant–Fischer min-max (`CourantFischer`),
   `0.5 * λ_i(ℒ_G) ≤ λ_i(ℒ_H) ≤ 2 * λ_i(ℒ_G)` for all `i`, hence
   `0.25 * Υ_G(k) ≤ Υ_H(k) ≤ 4 * Υ_G(k)`.
3. **Theorem 8 (`thm_spectralclustering`, `main.tex:711`, `[PSZ15]`)**: self-contained proof (under
   standard Lean axioms) that exact weighted `k`-means on the bottom-`k` normalized-Laplacian
   spectral embedding (`spectralClusterAlg`) recovers any well-clustered `k`-way partition `S`
   up to permutation `σ : Equiv.Perm (Fin k)` with symmetric-difference volume
   `vol_G(A_{σ i} Δ S_i) ≤ 43 * k^3 * Υ_G(k)⁻¹ * vol_G(S_i)` whenever `64 * k^3 ≤ Υ_G(k)`.
4. **Theorem 4 (`thm_clustering_bb`, `thm_clustering_mp`, `main.tex:397, 717`)**: composing
   `thm_distributed_bb` and `thm_distributed_mp` at `ε = 1 / 3` with zero-communication coordinator
   post-processing `spectralClusterAlg` yields distributed clustering protocols using `O~(n + s)`
   bits (blackboard) and `O~(n * s)` bits (message passing) under arbitrary edge duplication.

## Main results

* `Papers.arxiv_2302_09652.thm_conductance`
* `Papers.arxiv_2302_09652.normLapEigenvalue_sparsifier_bounds`
* `Papers.arxiv_2302_09652.clusterGapRatio_sparsifier_bounds`
* `Papers.arxiv_2302_09652.thm_spectralclustering`
* `Papers.arxiv_2302_09652.thm_clustering_bb`
* `Papers.arxiv_2302_09652.thm_clustering_mp`
-/

public section

namespace Papers.arxiv_2302_09652

open Finset Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. Conductance and Expansion Preservation (`thm:conductance`, `main.tex:704`) -/

section ConductancePreservation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A `(1 + ε)`-spectral sparsifier preserves every weighted vertex degree within `1 ± ε`. -/
theorem weightedDegree_sparsifier_bounds {G H : WeightedGraph V} {ε : ℝ}
    (hGH : IsSpectralSparsifier G H ε) (v : V) :
    (1 - ε) * G.weightedDegree v ≤ H.weightedDegree v ∧
      H.weightedDegree v ≤ (1 + ε) * G.weightedDegree v := by
  have h := hGH.2 (Pi.single v 1)
  rwa [G.dotProduct_combLaplacian_single v, H.dotProduct_combLaplacian_single v] at h

/-- A `(1 + ε)`-spectral sparsifier preserves every subset volume within `1 ± ε`. -/
theorem volume_sparsifier_bounds {G H : WeightedGraph V} {ε : ℝ}
    (hGH : IsSpectralSparsifier G H ε) (S : Finset V) :
    (1 - ε) * G.volume S ≤ H.volume S ∧ H.volume S ≤ (1 + ε) * G.volume S := by
  simp only [WeightedGraph.volume_eq_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun v _ ↦ (weightedDegree_sparsifier_bounds hGH v).1,
    Finset.sum_le_sum fun v _ ↦ (weightedDegree_sparsifier_bounds hGH v).2⟩

/-- A `(1 + ε)`-spectral sparsifier preserves every cut weight within `1 ± ε`. -/
theorem cutWeight_sparsifier_bounds {G H : WeightedGraph V} {ε : ℝ}
    (hGH : IsSpectralSparsifier G H ε) (S : Finset V) :
    (1 - ε) * G.cutWeight S Sᶜ ≤ H.cutWeight S Sᶜ ∧
      H.cutWeight S Sᶜ ≤ (1 + ε) * G.cutWeight S Sᶜ := by
  have h := hGH.2 (fun v ↦ if v ∈ S then (1 : ℝ) else 0)
  rwa [G.dotProduct_combLaplacian_indicator S, H.dotProduct_combLaplacian_indicator S] at h

/-- **Lemma (`thm:conductance`, `main.tex:704`, `[CSW+16]`)**: if `H` is a `(1 + ε)`-spectral
sparsifier of `G` with `0 ≤ ε ≤ 1 / 3`, then for every vertex subset `S ⊆ V`,
`0.5 * φ_G(S) ≤ φ_H(S) ≤ 2 * φ_G(S)`. -/
theorem thm_conductance {G H : WeightedGraph V} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (hGH : IsSpectralSparsifier G H ε) (S : Finset V) :
    (1 / 2 : ℝ) * oneSidedConductance G S ≤ oneSidedConductance H S ∧
      oneSidedConductance H S ≤ 2 * oneSidedConductance G S := by
  have h1m : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hvol := volume_sparsifier_bounds hGH S
  have hcut := cutWeight_sparsifier_bounds hGH S
  have hvolG_nn : 0 ≤ G.volume S := G.volume_nonneg S
  have hcutG_nn : 0 ≤ G.cutWeight S Sᶜ := G.cutWeight_nonneg S Sᶜ
  have hcutH_nn : 0 ≤ H.cutWeight S Sᶜ := H.cutWeight_nonneg S Sᶜ
  rcases eq_or_lt_of_le hvolG_nn with hvol0 | hvol_pos
  · have hH0 : H.volume S = 0 := by
      have hnn := H.volume_nonneg S
      have h2 := hvol.2
      rw [← hvol0, mul_zero] at h2
      linarith
    simp [oneSidedConductance_eq_div, ← hvol0, hH0]
  · have hvolH_pos : 0 < H.volume S := lt_of_lt_of_le (mul_pos h1m hvol_pos) hvol.1
    have hratio_lo : (1 / 2 : ℝ) ≤ (1 - ε) / (1 + ε) := by
      rw [le_div_iff₀ h1p]; linarith
    have hratio_hi : (1 + ε) / (1 - ε) ≤ 2 := by
      rw [div_le_iff₀ h1m]; linarith
    rw [oneSidedConductance_eq_div, oneSidedConductance_eq_div]
    constructor
    · calc (1 / 2 : ℝ) * (G.cutWeight S Sᶜ / G.volume S)
          ≤ ((1 - ε) / (1 + ε)) * (G.cutWeight S Sᶜ / G.volume S) :=
            mul_le_mul_of_nonneg_right hratio_lo (div_nonneg hcutG_nn hvol_pos.le)
        _ = ((1 - ε) * G.cutWeight S Sᶜ) / ((1 + ε) * G.volume S) := by
            field_simp [h1p.ne', hvol_pos.ne']
        _ ≤ H.cutWeight S Sᶜ / ((1 + ε) * G.volume S) :=
            div_le_div_of_nonneg_right hcut.1 (mul_pos h1p hvol_pos).le
        _ ≤ H.cutWeight S Sᶜ / H.volume S :=
            div_le_div_of_nonneg_left hcutH_nn hvolH_pos hvol.2
    · calc H.cutWeight S Sᶜ / H.volume S
          ≤ ((1 + ε) * G.cutWeight S Sᶜ) / H.volume S :=
            div_le_div_of_nonneg_right hcut.2 hvolH_pos.le
        _ ≤ ((1 + ε) * G.cutWeight S Sᶜ) / ((1 - ε) * G.volume S) :=
            div_le_div_of_nonneg_left (mul_nonneg h1p.le hcutG_nn) (mul_pos h1m hvol_pos) hvol.1
        _ = ((1 + ε) / (1 - ε)) * (G.cutWeight S Sᶜ / G.volume S) := by
            field_simp [h1m.ne', hvol_pos.ne']
        _ ≤ 2 * (G.cutWeight S Sᶜ / G.volume S) :=
            mul_le_mul_of_nonneg_right hratio_hi (div_nonneg hcutG_nn hvol_pos.le)

/-- `partitionConductance` is preserved within `[0.5, 2]` by a `(1 + ε)`-spectral sparsifier
(`ε ≤ 1 / 3`). -/
theorem partitionConductance_sparsifier_bounds {G H : WeightedGraph V} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (hGH : IsSpectralSparsifier G H ε)
    {k : ℕ} (hk : 0 < k) (A : Fin k → Finset V) :
    (1 / 2 : ℝ) * partitionConductance G hk A ≤ partitionConductance H hk A ∧
      partitionConductance H hk A ≤ 2 * partitionConductance G hk A := by
  constructor
  · have h2 : partitionConductance G hk A ≤ 2 * partitionConductance H hk A := by
      rw [partitionConductance_le_iff]
      intro i
      have h1 : (1 / 2 : ℝ) * oneSidedConductance G (A i) ≤ partitionConductance H hk A :=
        (thm_conductance hε0 hε1 hGH (A i)).1.trans (le_partitionConductance H hk A i)
      linarith
    linarith
  · rw [partitionConductance_le_iff]
    intro i
    calc oneSidedConductance H (A i)
        ≤ 2 * oneSidedConductance G (A i) := (thm_conductance hε0 hε1 hGH (A i)).2
      _ ≤ 2 * partitionConductance G hk A :=
          mul_le_mul_of_nonneg_left (le_partitionConductance G hk A i) (by norm_num)

/-- Every `k`-way expansion `ρ_G(k)` is preserved within `[0.5, 2]` by a `(1 + ε)`-spectral
sparsifier (`ε ≤ 1 / 3`). -/
theorem kWayExpansion_sparsifier_bounds {G H : WeightedGraph V} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (hGH : IsSpectralSparsifier G H ε) (k : ℕ) :
    (1 / 2 : ℝ) * kWayExpansion G k ≤ kWayExpansion H k ∧
      kWayExpansion H k ≤ 2 * kWayExpansion G k := by
  by_cases hk : 0 < k
  · rw [kWayExpansion_eq_sInf G hk, kWayExpansion_eq_sInf H hk]
    set SG := {r : ℝ | ∃ A : Fin k → Finset V, IsKWayPartition k A ∧
      partitionConductance G hk A = r}
    set SH := {r : ℝ | ∃ A : Fin k → Finset V, IsKWayPartition k A ∧
      partitionConductance H hk A = r}
    by_cases hne : ∃ A : Fin k → Finset V, IsKWayPartition k A
    · obtain ⟨A₀, hA₀⟩ := hne
      have hSG_ne : SG.Nonempty := ⟨_, A₀, hA₀, rfl⟩
      have hSH_ne : SH.Nonempty := ⟨_, A₀, hA₀, rfl⟩
      have hSG_bdd : BddBelow SG := ⟨0, by
        rintro _ ⟨A, _, rfl⟩
        exact partitionConductance_nonneg G hk A⟩
      have hSH_bdd : BddBelow SH := ⟨0, by
        rintro _ ⟨A, _, rfl⟩
        exact partitionConductance_nonneg H hk A⟩
      constructor
      · refine le_csInf hSH_ne ?_
        rintro _ ⟨A, hA, rfl⟩
        exact (mul_le_mul_of_nonneg_left (csInf_le hSG_bdd ⟨A, hA, rfl⟩) (by norm_num)).trans
          (partitionConductance_sparsifier_bounds hε0 hε1 hGH hk A).1
      · have hle : sInf SH / 2 ≤ sInf SG := by
          refine le_csInf hSG_ne ?_
          rintro _ ⟨A, hA, rfl⟩
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
          have h1 : sInf SH ≤ partitionConductance H hk A := csInf_le hSH_bdd ⟨A, hA, rfl⟩
          linarith [(partitionConductance_sparsifier_bounds hε0 hε1 hGH hk A).2]
        linarith
    · have hSG_empty : SG = ∅ := by
        ext r; simp only [SG, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨A, hA, _⟩; exact hne ⟨A, hA⟩
      have hSH_empty : SH = ∅ := by
        ext r; simp only [SH, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨A, hA, _⟩; exact hne ⟨A, hA⟩
      simp [hSG_empty, hSH_empty]
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [kWayExpansion_zero]

end ConductancePreservation

/-! ### 2. Normalized Laplacian Eigenvalue Preservation (`main.tex:731–746`) -/

section EigenvaluePreservation

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isSymmetric_toEuclideanLin_real {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (Matrix.toEuclideanLin A).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr hA

private lemma inner_toEuclideanLin_real (A : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    ⟪Matrix.toEuclideanLin A x, x⟫_ℝ = x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hlin : (Matrix.toEuclideanLin A x).ofLp = A *ᵥ x.ofLp := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hlin]
  simp only [star_trivial]

omit [DecidableEq V] in
private lemma norm_sq_euclideanSpace_real (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = ∑ v : V, (x.ofLp v) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun v _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- **Normalized Laplacian eigenvalue preservation (`main.tex:731–746`)**:
if `H` is a `(1 + ε)`-spectral sparsifier of `G` with `0 ≤ ε ≤ 1 / 3` and every vertex has
positive weighted degree in `G`, then for every index `i : Fin (Fintype.card V)`,
`0.5 * λ_i(ℒ_G) ≤ λ_i(ℒ_H) ≤ 2 * λ_i(ℒ_G)`. -/
theorem normLapEigenvalue_sparsifier_bounds {G H : WeightedGraph V} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (hGH : IsSpectralSparsifier G H ε)
    (hdeg : ∀ v : V, 0 < G.weightedDegree v) (i : Fin (Fintype.card V)) :
    (1 / 2 : ℝ) * G.normLapEigenvalue i ≤ H.normLapEigenvalue i ∧
      H.normLapEigenvalue i ≤ 2 * G.normLapEigenvalue i := by
  have h1m : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hdegH : ∀ v : V, 0 < H.weightedDegree v := fun v ↦
    lt_of_lt_of_le (mul_pos h1m (hdeg v)) (weightedDegree_sparsifier_bounds hGH v).1
  set E := EuclideanSpace ℝ V
  have hdim : Module.finrank ℝ E = Fintype.card V := finrank_euclideanSpace
  set TG : E →ₗ[ℝ] E := Matrix.toEuclideanLin G.normLaplacian
  set TH : E →ₗ[ℝ] E := Matrix.toEuclideanLin H.normLaplacian
  have hTG : TG.IsSymmetric := isSymmetric_toEuclideanLin_real G.isHermitian_normLaplacian
  have hTH : TH.IsSymmetric := isSymmetric_toEuclideanLin_real H.isHermitian_normLaplacian
  -- Build the diagonal congruence equivalence `Φ y v = √(d_H(v) / d_G(v)) * y v`.
  let scale : V → ℝ := fun v ↦ Real.sqrt (H.weightedDegree v / G.weightedDegree v)
  have hscale_pos : ∀ v : V, 0 < scale v := fun v ↦
    Real.sqrt_pos.mpr (div_pos (hdegH v) (hdeg v))
  have hscale_sq : ∀ v : V, (scale v) ^ 2 = H.weightedDegree v / G.weightedDegree v := fun v ↦
    Real.sq_sqrt (div_nonneg (hdegH v).le (hdeg v).le)
  let Φ : E ≃ₗ[ℝ] E :=
    { toFun := fun y ↦ WithLp.toLp 2 fun v ↦ scale v * y.ofLp v
      invFun := fun z ↦ WithLp.toLp 2 fun v ↦ (scale v)⁻¹ * z.ofLp v
      map_add' := fun x y ↦ by
        ext v
        change scale v * (x.ofLp v + y.ofLp v) = scale v * x.ofLp v + scale v * y.ofLp v
        ring
      map_smul' := fun c x ↦ by
        ext v
        change scale v * (c * x.ofLp v) = c * (scale v * x.ofLp v)
        ring
      left_inv := fun y ↦ by
        ext v; simp [inv_mul_cancel_left₀ (hscale_pos v).ne']
      right_inv := fun z ↦ by
        ext v; simp [mul_inv_cancel_left₀ (hscale_pos v).ne'] }
  have hinv_eq : ∀ y : E, H.invSqrtDegMatrix *ᵥ (Φ y).ofLp = G.invSqrtDegMatrix *ᵥ y.ofLp := by
    intro y; ext v
    simp only [WeightedGraph.invSqrtDegMatrix_mulVec, Φ, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, scale]
    rw [Real.sqrt_div (hdegH v).le, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hdegH v)).ne', one_mul]
  have hquad_Phi : ∀ y : E,
      (1 - ε) * ⟪TG y, y⟫_ℝ ≤ ⟪TH (Φ y), Φ y⟫_ℝ ∧
        ⟪TH (Φ y), Φ y⟫_ℝ ≤ (1 + ε) * ⟪TG y, y⟫_ℝ := by
    intro y
    rw [inner_toEuclideanLin_real, inner_toEuclideanLin_real,
      G.dotProduct_normLaplacian_mulVec, H.dotProduct_normLaplacian_mulVec, hinv_eq y]
    exact hGH.2 (G.invSqrtDegMatrix *ᵥ y.ofLp)
  have hnorm_Phi : ∀ y : E,
      (1 - ε) * ‖y‖ ^ 2 ≤ ‖Φ y‖ ^ 2 ∧ ‖Φ y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2 := by
    intro y
    rw [norm_sq_euclideanSpace_real y, norm_sq_euclideanSpace_real (Φ y),
      Finset.mul_sum, Finset.mul_sum]
    have hterm : ∀ v : V, ((Φ y).ofLp v) ^ 2 =
        (H.weightedDegree v / G.weightedDegree v) * (y.ofLp v) ^ 2 := fun v ↦ by
      change (scale v * y.ofLp v) ^ 2 = _
      rw [mul_pow, hscale_sq v]
    simp_rw [hterm]
    refine ⟨Finset.sum_le_sum fun v _ ↦ ?_, Finset.sum_le_sum fun v _ ↦ ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [le_div_iff₀ (hdeg v)]
      exact (weightedDegree_sparsifier_bounds hGH v).1
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [div_le_iff₀ (hdeg v)]
      exact (weightedDegree_sparsifier_bounds hGH v).2
  -- Bridge `G.normLapEigenvalue i` to `hTG.eigenvalues hdim i.rev`.
  have heigG : G.normLapEigenvalue i = hTG.eigenvalues hdim i.rev := rfl
  have heigH : H.normLapEigenvalue i = hTH.eigenvalues hdim i.rev := rfl
  have hlamG_nn : 0 ≤ hTG.eigenvalues hdim i.rev := G.normLapEigenvalue_nonneg i
  have hlamH_nn : 0 ≤ hTH.eigenvalues hdim i.rev := H.normLapEigenvalue_nonneg i
  have hratio_lo : (1 / 2 : ℝ) ≤ (1 - ε) / (1 + ε) := by rw [le_div_iff₀ h1p]; linarith
  have hratio_hi : (1 + ε) / (1 - ε) ≤ 2 := by rw [div_le_iff₀ h1m]; linarith
  rw [heigG, heigH]
  set r := i.rev
  constructor
  · obtain ⟨W, hW_dim, hW_ge⟩ := hTG.exists_submodule_forall_unit_eigenvalue_le_re_inner hdim r
    let W' : Submodule ℝ E := W.map Φ.toLinearMap
    have hW'_dim : Module.finrank ℝ W' = r.1 + 1 := by
      rw [LinearEquiv.finrank_map_eq, hW_dim]
    obtain ⟨z, hzW', hz_norm, hz_le⟩ :=
      hTH.exists_unit_vector_re_inner_le_eigenvalue hdim r W' hW'_dim
    obtain ⟨y, hyW, rfl⟩ := hzW'
    have hy_ne : y ≠ 0 := by
      intro hy0; subst hy0; simp at hz_norm
    have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    have hW_all : hTG.eigenvalues hdim r * ‖y‖ ^ 2 ≤ ⟪TG y, y⟫_ℝ := by
      let u : E := (‖y‖⁻¹) • y
      have huW : u ∈ W := W.smul_mem _ hyW
      have hu_norm : ‖u‖ = 1 := by
        simp only [u, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hy_norm_pos.ne'
      have hu_ge := hW_ge u huW hu_norm
      have hinner_u : ⟪TG u, u⟫_ℝ = (‖y‖ ^ 2)⁻¹ * ⟪TG y, y⟫_ℝ := by
        simp only [u, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        ring
      simp only [RCLike.re_to_real] at hu_ge
      rw [hinner_u] at hu_ge
      have hsq_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos hy_norm_pos
      have hmul := mul_le_mul_of_nonneg_left hu_ge hsq_pos.le
      have hcancel : ‖y‖ ^ 2 * ((‖y‖ ^ 2)⁻¹ * ⟪TG y, y⟫_ℝ) = ⟪TG y, y⟫_ℝ := by
        field_simp [hsq_pos.ne']
      linarith
    have hnorm_ge : 1 ≤ (1 + ε) * ‖y‖ ^ 2 := by
      have h1 := (hnorm_Phi y).2
      change ‖Φ y‖ = 1 at hz_norm
      rw [hz_norm, one_pow] at h1
      exact h1
    simp only [RCLike.re_to_real] at hz_le
    have hcomb : (1 - ε) * hTG.eigenvalues hdim r * ‖y‖ ^ 2 ≤ hTH.eigenvalues hdim r := by
      calc (1 - ε) * hTG.eigenvalues hdim r * ‖y‖ ^ 2
          = (1 - ε) * (hTG.eigenvalues hdim r * ‖y‖ ^ 2) := by ring
        _ ≤ (1 - ε) * ⟪TG y, y⟫_ℝ := mul_le_mul_of_nonneg_left hW_all h1m.le
        _ ≤ ⟪TH (Φ y), Φ y⟫_ℝ := (hquad_Phi y).1
        _ ≤ hTH.eigenvalues hdim r := hz_le
    have hy_sq_ge : (1 + ε)⁻¹ ≤ ‖y‖ ^ 2 := by
      rw [inv_le_iff_one_le_mul₀' h1p]
      exact hnorm_ge
    calc (1 / 2 : ℝ) * hTG.eigenvalues hdim r
        ≤ ((1 - ε) / (1 + ε)) * hTG.eigenvalues hdim r :=
          mul_le_mul_of_nonneg_right hratio_lo hlamG_nn
      _ = (1 - ε) * hTG.eigenvalues hdim r * (1 + ε)⁻¹ := by ring
      _ ≤ (1 - ε) * hTG.eigenvalues hdim r * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hy_sq_ge (mul_nonneg h1m.le hlamG_nn)
      _ ≤ hTH.eigenvalues hdim r := hcomb
  · obtain ⟨W, hW_dim, hW_ge⟩ := hTH.exists_submodule_forall_unit_eigenvalue_le_re_inner hdim r
    let W' : Submodule ℝ E := W.map Φ.symm.toLinearMap
    have hW'_dim : Module.finrank ℝ W' = r.1 + 1 := by
      rw [LinearEquiv.finrank_map_eq, hW_dim]
    obtain ⟨y, hyW', hy_norm, hy_le⟩ :=
      hTG.exists_unit_vector_re_inner_le_eigenvalue hdim r W' hW'_dim
    obtain ⟨z, hzW, hzy⟩ := hyW'
    have hz_eq : Φ y = z := by
      have := congrArg Φ hzy
      simpa using this.symm
    have hz_ne : z ≠ 0 := by
      intro hz0; subst hz0; rw [map_zero] at hzy; rw [← hzy] at hy_norm; simp at hy_norm
    have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hW_all : hTH.eigenvalues hdim r * ‖z‖ ^ 2 ≤ ⟪TH z, z⟫_ℝ := by
      let u : E := (‖z‖⁻¹) • z
      have huW : u ∈ W := W.smul_mem _ hzW
      have hu_norm : ‖u‖ = 1 := by
        simp only [u, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hz_norm_pos.ne'
      have hu_ge := hW_ge u huW hu_norm
      have hinner_u : ⟪TH u, u⟫_ℝ = (‖z‖ ^ 2)⁻¹ * ⟪TH z, z⟫_ℝ := by
        simp only [u, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        ring
      simp only [RCLike.re_to_real] at hu_ge
      rw [hinner_u] at hu_ge
      have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hz_norm_pos
      have hmul := mul_le_mul_of_nonneg_left hu_ge hsq_pos.le
      have hcancel : ‖z‖ ^ 2 * ((‖z‖ ^ 2)⁻¹ * ⟪TH z, z⟫_ℝ) = ⟪TH z, z⟫_ℝ := by
        field_simp [hsq_pos.ne']
      linarith
    have hz_sq_ge : 1 - ε ≤ ‖z‖ ^ 2 := by
      have h1 := (hnorm_Phi y).1
      rw [hz_eq, hy_norm, one_pow, mul_one] at h1
      exact h1
    simp only [RCLike.re_to_real] at hy_le
    have hcomb : hTH.eigenvalues hdim r * (1 - ε) ≤ (1 + ε) * hTG.eigenvalues hdim r := by
      calc hTH.eigenvalues hdim r * (1 - ε)
          ≤ hTH.eigenvalues hdim r * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hz_sq_ge hlamH_nn
        _ ≤ ⟪TH z, z⟫_ℝ := hW_all
        _ = ⟪TH (Φ y), Φ y⟫_ℝ := by rw [hz_eq]
        _ ≤ (1 + ε) * ⟪TG y, y⟫_ℝ := (hquad_Phi y).2
        _ ≤ (1 + ε) * hTG.eigenvalues hdim r := mul_le_mul_of_nonneg_left hy_le h1p.le
    calc hTH.eigenvalues hdim r
        ≤ ((1 + ε) / (1 - ε)) * hTG.eigenvalues hdim r := by
          rw [div_mul_eq_mul_div, le_div_iff₀ h1m]; exact hcomb
      _ ≤ 2 * hTG.eigenvalues hdim r := mul_le_mul_of_nonneg_right hratio_hi hlamG_nn

/-- Cluster-gap ratio `Υ_G(k) = λ_{k+1}(ℒ_G) / ρ_G(k)` is preserved within `[0.25, 4]` by any
`(1 + ε)`-spectral sparsifier (`0 ≤ ε ≤ 1 / 3`) on graphs with positive weighted degrees. -/
theorem clusterGapRatio_sparsifier_bounds {G H : WeightedGraph V} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (hGH : IsSpectralSparsifier G H ε)
    (hdeg : ∀ v : V, 0 < G.weightedDegree v) {k : ℕ} (hk : k < Fintype.card V) :
    (1 / 4 : ℝ) * clusterGapRatio G k hk ≤ clusterGapRatio H k hk ∧
      clusterGapRatio H k hk ≤ 4 * clusterGapRatio G k hk := by
  have heig := normLapEigenvalue_sparsifier_bounds hε0 hε1 hGH hdeg ⟨k, hk⟩
  have hexp := kWayExpansion_sparsifier_bounds hε0 hε1 hGH k
  have hlamG_nn : 0 ≤ G.normLapEigenvalue ⟨k, hk⟩ := G.normLapEigenvalue_nonneg ⟨k, hk⟩
  have hlamH_nn : 0 ≤ H.normLapEigenvalue ⟨k, hk⟩ := H.normLapEigenvalue_nonneg ⟨k, hk⟩
  have hρG_nn : 0 ≤ kWayExpansion G k := by
    by_cases hkp : 0 < k
    · rw [kWayExpansion_eq_sInf G hkp]
      by_cases hne : ∃ A : Fin k → Finset V, IsKWayPartition k A
      · refine le_csInf (by obtain ⟨A, hA⟩ := hne; exact ⟨_, A, hA, rfl⟩) ?_
        rintro _ ⟨A, _, rfl⟩
        exact partitionConductance_nonneg G hkp A
      · have hemp : {r : ℝ | ∃ A : Fin k → Finset V, IsKWayPartition k A ∧
            partitionConductance G hkp A = r} = ∅ := by
          ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨A, hA, _⟩; exact hne ⟨A, hA⟩
        simp [hemp]
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [kWayExpansion_zero]
  rw [clusterGapRatio_eq_div, clusterGapRatio_eq_div]
  rcases eq_or_lt_of_le hρG_nn with hρ0 | hρ_pos
  · have hρH0 : kWayExpansion H k = 0 := by
      have hρH_nn : 0 ≤ kWayExpansion H k := by linarith [hexp.1, hρ0]
      linarith [hexp.2, hρ0]
    simp [← hρ0, hρH0]
  · have hρH_pos : 0 < kWayExpansion H k := lt_of_lt_of_le (by linarith) hexp.1
    constructor
    · calc (1 / 4 : ℝ) * (G.normLapEigenvalue ⟨k, hk⟩ / kWayExpansion G k)
          = ((1 / 2 : ℝ) * G.normLapEigenvalue ⟨k, hk⟩) / (2 * kWayExpansion G k) := by ring
        _ ≤ H.normLapEigenvalue ⟨k, hk⟩ / (2 * kWayExpansion G k) :=
            div_le_div_of_nonneg_right heig.1 (by linarith)
        _ ≤ H.normLapEigenvalue ⟨k, hk⟩ / kWayExpansion H k :=
            div_le_div_of_nonneg_left hlamH_nn hρH_pos hexp.2
    · calc H.normLapEigenvalue ⟨k, hk⟩ / kWayExpansion H k
          ≤ (2 * G.normLapEigenvalue ⟨k, hk⟩) / kWayExpansion H k :=
            div_le_div_of_nonneg_right heig.2 hρH_pos.le
        _ ≤ (2 * G.normLapEigenvalue ⟨k, hk⟩) / ((1 / 2 : ℝ) * kWayExpansion G k) :=
            div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hlamG_nn) (by linarith) hexp.1
        _ = 4 * (G.normLapEigenvalue ⟨k, hk⟩ / kWayExpansion G k) := by ring

end EigenvaluePreservation

/-! ### 3. Spectral Clustering Recovery (`thm:spectralclustering`, `[PSZ15]`, `main.tex:711`) -/

section SpectralClusteringPSZ15

/-- Bottom-`k` spectral embedding `F : Fin n → (Fin k → ℝ)` of a weighted graph `G`:
`F(v)_a = d_G(v)^{-1/2} * f_a(v)` where `f_0, …, f_{k-1}` are the orthonormal eigenvectors
corresponding to the `k` smallest eigenvalues `λ_1 ≤ … ≤ λ_k` of `ℒ_G`. -/
noncomputable def spectralEmbedding {n : ℕ} (G : WeightedGraph (Fin n)) (k : ℕ) (hk : k ≤ n) :
    Fin n → Fin k → ℝ :=
  let hsym := isSymmetric_toEuclideanLin_real G.isHermitian_normLaplacian
  let b := hsym.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n))
  fun v a ↦
    let idx : Fin (Fintype.card (Fin n)) := ⟨n - 1 - a.1, by simp; omega⟩
    (Real.sqrt (G.weightedDegree v))⁻¹ * (b idx).ofLp v

/-- Squared Euclidean distance in `ℝ^k`. -/
def sqDistK {k : ℕ} (x y : Fin k → ℝ) : ℝ :=
  ∑ a : Fin k, (x a - y a) ^ 2

private lemma sqDistK_nonneg {k : ℕ} (x y : Fin k → ℝ) : 0 ≤ sqDistK x y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sqDistK_comm {k : ℕ} (x y : Fin k → ℝ) : sqDistK x y = sqDistK y x :=
  Finset.sum_congr rfl fun a _ ↦ by ring

private lemma sqDistK_triangle {k : ℕ} (x y z : Fin k → ℝ) :
    sqDistK x z ≤ 2 * sqDistK x y + 2 * sqDistK y z := by
  unfold sqDistK
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h : (x a - z a) ^ 2 + (x a - 2 * y a + z a) ^ 2 =
      2 * (x a - y a) ^ 2 + 2 * (y a - z a) ^ 2 := by ring
  nlinarith [sq_nonneg (x a - 2 * y a + z a)]

/-- Weighted centroid `μ(X) = vol_G(X)⁻¹ * ∑_{v ∈ X} d_G(v) * F(v)` of a vertex set `X`. -/
noncomputable def weightedCentroid {n k : ℕ} (G : WeightedGraph (Fin n)) (F : Fin n → Fin k → ℝ)
    (X : Finset (Fin n)) : Fin k → ℝ :=
  fun a ↦ (G.volume X)⁻¹ * ∑ v ∈ X, G.weightedDegree v * F v a

/-- Exact weighted `k`-means objective `∑_j ∑_{v ∈ A j} d_G(v) * ‖F(v) - μ(A j)‖²`. -/
noncomputable def kmeansCost {n k : ℕ} (G : WeightedGraph (Fin n)) (F : Fin n → Fin k → ℝ)
    (A : Fin k → Finset (Fin n)) : ℝ :=
  ∑ j : Fin k, ∑ v ∈ A j, G.weightedDegree v * sqDistK (F v) (weightedCentroid G F (A j))

/-- Variance minimization property of the weighted centroid: for any center `c : Fin k → ℝ`,
`∑_{v ∈ X} d_v * ‖F v - μ(X)‖² ≤ ∑_{v ∈ X} d_v * ‖F v - c‖²`. -/
private lemma sum_weighted_sqDistK_centroid_le {n k : ℕ} (G : WeightedGraph (Fin n))
    (F : Fin n → Fin k → ℝ) (X : Finset (Fin n)) (hvol : 0 < G.volume X) (c : Fin k → ℝ) :
    ∑ v ∈ X, G.weightedDegree v * sqDistK (F v) (weightedCentroid G F X) ≤
      ∑ v ∈ X, G.weightedDegree v * sqDistK (F v) c := by
  set μ := weightedCentroid G F X
  have hdiff : ∑ v ∈ X, G.weightedDegree v * sqDistK (F v) c -
      ∑ v ∈ X, G.weightedDegree v * sqDistK (F v) μ =
      G.volume X * sqDistK μ c := by
    simp only [sqDistK, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := X), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    have hexp : ∀ v : Fin n,
        G.weightedDegree v * (F v a - c a) ^ 2 - G.weightedDegree v * (F v a - μ a) ^ 2 =
          G.weightedDegree v * (μ a - c a) ^ 2 +
            2 * (μ a - c a) * (G.weightedDegree v * F v a - G.weightedDegree v * μ a) :=
      fun v ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hmean : ∑ v ∈ X, G.weightedDegree v * F v a = G.volume X * μ a := by
      dsimp only [μ, weightedCentroid]
      field_simp [hvol.ne']
    have hvol_eq : ∑ v ∈ X, G.weightedDegree v = G.volume X := (G.volume_eq_sum X).symm
    rw [hvol_eq, hmean, sub_self, mul_zero, add_zero]
  have hnn : 0 ≤ G.volume X * sqDistK μ c := mul_nonneg hvol.le (sqDistK_nonneg μ c)
  linarith

/-- Default `k`-way partition of `Fin n` when `1 ≤ k ≤ n`: assigns vertex `i < k - 1` to cluster
`i` and all remaining vertices `i ≥ k - 1` to cluster `k - 1`. -/
def canonicalKWayPartition {n k : ℕ} (_hk1 : 1 ≤ k) (_hkn : k ≤ n) : Fin k → Finset (Fin n) :=
  fun j ↦ Finset.univ.filter fun v : Fin n ↦
    if v.1 < k - 1 then v.1 = j.1 else j.1 = k - 1

private lemma isKWayPartition_canonical {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    IsKWayPartition k (canonicalKWayPartition hk1 hkn) := by
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · refine ⟨⟨j.1, by omega⟩, ?_⟩
    simp only [canonicalKWayPartition, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hlt : j.1 < k - 1
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]; omega
  · rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [canonicalKWayPartition, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    split_ifs at hvi hvj with hlt
    · exact hij (Fin.ext (by omega))
    · exact hij (Fin.ext (by omega))
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, canonicalKWayPartition,
      Finset.mem_filter]
    by_cases hlt : v.1 < k - 1
    · exact ⟨⟨v.1, by omega⟩, by simp [hlt]⟩
    · exact ⟨⟨k - 1, by omega⟩, by simp [hlt]⟩

/-- Deterministic spectral clustering algorithm (`[PSZ15]`): computes the bottom-`k` normalized
Laplacian spectral embedding `F` and returns a `k`-way partition minimizing `kmeansCost G F`. -/
noncomputable def spectralClusterAlg {n : ℕ} (k : ℕ) (G : WeightedGraph (Fin n)) :
    Fin k → Finset (Fin n) := by
  classical
  exact if h : 1 ≤ k ∧ k ≤ n then
    let parts : Finset (Fin k → Finset (Fin n)) := Finset.univ.filter (IsKWayPartition k)
    have hne : parts.Nonempty := ⟨canonicalKWayPartition h.1 h.2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, isKWayPartition_canonical h.1 h.2⟩⟩
    (parts.exists_min_image (kmeansCost G (spectralEmbedding G k h.2)) hne).choose
  else fun _ ↦ ∅

private lemma spectralClusterAlg_spec {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (G : WeightedGraph (Fin n)) :
    IsKWayPartition k (spectralClusterAlg k G) ∧
      ∀ A : Fin k → Finset (Fin n), IsKWayPartition k A →
        kmeansCost G (spectralEmbedding G k hkn) (spectralClusterAlg k G) ≤
          kmeansCost G (spectralEmbedding G k hkn) A := by
  classical
  have hcond : 1 ≤ k ∧ k ≤ n := ⟨hk1, hkn⟩
  simp only [spectralClusterAlg, hcond]
  let parts : Finset (Fin k → Finset (Fin n)) := Finset.univ.filter (IsKWayPartition k)
  have hne : parts.Nonempty := ⟨canonicalKWayPartition hk1 hkn,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, isKWayPartition_canonical hk1 hkn⟩⟩
  have hspec := (parts.exists_min_image (kmeansCost G (spectralEmbedding G k hkn)) hne).choose_spec
  refine ⟨(Finset.mem_filter.mp hspec.1).2, fun A hA ↦
    hspec.2 A (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩)⟩

/-- Geometric `k`-means recovery lemma: if `F` embeds vertices near well-separated cluster centers
`p_0, …, p_{k-1}` with total weighted squared error `≤ k * δ ≤ 1 / 64`, then any optimal `k`-means
partition `A` matches `S` up to a permutation `σ` with `vol_G(A (σ i) Δ S i) ≤ 43 k δ vol_G(S i)`.
-/
private lemma kmeans_recovery_of_approx_centers {n k : ℕ}
    (G : WeightedGraph (Fin n)) (hdeg : ∀ v : Fin n, 0 < G.weightedDegree v)
    (F : Fin n → Fin k → ℝ) (p : Fin k → Fin k → ℝ)
    (S : Fin k → Finset (Fin n)) (hS : IsKWayPartition k S)
    {δ : ℝ} (hkδ_le : (k : ℝ) * δ ≤ 1 / 64)
    (hF_cost_le : ∑ i : Fin k, ∑ v ∈ S i, G.weightedDegree v * sqDistK (F v) (p i) ≤ (k : ℝ) * δ)
    (hp_sep : ∀ i j : Fin k, i ≠ j →
      (3 / 4 : ℝ) * ((G.volume (S i))⁻¹ + (G.volume (S j))⁻¹) ≤ sqDistK (p i) (p j))
    (A : Fin k → Finset (Fin n)) (hA_part : IsKWayPartition k A)
    (hA_opt : ∀ B : Fin k → Finset (Fin n), IsKWayPartition k B →
      kmeansCost G F A ≤ kmeansCost G F B) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k,
      G.volume (symmDiffFinset (A (σ i)) (S i)) ≤ 43 * ((k : ℝ) * δ) * G.volume (S i) := by
  classical
  have hvolS_pos : ∀ i : Fin k, 0 < G.volume (S i) := fun i ↦ by
    obtain ⟨v, hv⟩ := hS.1 i
    rw [G.volume_eq_sum]
    exact lt_of_lt_of_le (hdeg v) (Finset.single_le_sum (fun u _ ↦ (hdeg u).le) hv)
  have hA_cost_le : kmeansCost G F A ≤ (k : ℝ) * δ := by
    calc kmeansCost G F A
        ≤ kmeansCost G F S := hA_opt S hS
      _ ≤ ∑ i : Fin k, ∑ v ∈ S i, G.weightedDegree v * sqDistK (F v) (p i) :=
          Finset.sum_le_sum fun i _ ↦
            sum_weighted_sqDistK_centroid_le G F (S i) (hvolS_pos i) (p i)
      _ ≤ (k : ℝ) * δ := hF_cost_le
  let μA : Fin k → Fin k → ℝ := fun j ↦ weightedCentroid G F (A j)
  have hA_cover : ∀ v : Fin n, ∃ j : Fin k, v ∈ A j := fun v ↦ by
    have hv : v ∈ Finset.univ.biUnion A := by rw [hA_part.2.2]; exact Finset.mem_univ v
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
    exact ⟨j, hj⟩
  have hS_cover : ∀ v : Fin n, ∃ i : Fin k, v ∈ S i := fun v ↦ by
    have hv : v ∈ Finset.univ.biUnion S := by rw [hS.2.2]; exact Finset.mem_univ v
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    exact ⟨i, hi⟩
  have hex_match : ∀ i : Fin k, ∃ j : Fin k,
      sqDistK (p i) (μA j) < (1 / 4 : ℝ) / G.volume (S i) := by
    intro i
    by_contra hall
    push Not at hall
    let Bi : Finset (Fin n) :=
      (S i).filter fun v ↦ sqDistK (F v) (p i) < (1 / 16 : ℝ) / G.volume (S i)
    have hbad_vol : G.volume (S i \ Bi) ≤ (1 / 4 : ℝ) * G.volume (S i) := by
      have hmarkov : ((1 / 16 : ℝ) / G.volume (S i)) * G.volume (S i \ Bi) ≤ (k : ℝ) * δ := by
        calc ((1 / 16 : ℝ) / G.volume (S i)) * G.volume (S i \ Bi)
            = ∑ v ∈ S i \ Bi, G.weightedDegree v * ((1 / 16 : ℝ) / G.volume (S i)) := by
              rw [G.volume_eq_sum (S i \ Bi), Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
          _ ≤ ∑ v ∈ S i \ Bi, G.weightedDegree v * sqDistK (F v) (p i) := by
              refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ (hdeg v).le
              have hnot : v ∉ Bi := (Finset.mem_sdiff.mp hv).2
              have hmem : v ∈ S i := (Finset.mem_sdiff.mp hv).1
              by_contra hlt; push Not at hlt
              exact hnot (Finset.mem_filter.mpr ⟨hmem, hlt⟩)
          _ ≤ ∑ v ∈ S i, G.weightedDegree v * sqDistK (F v) (p i) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ ↦
                mul_nonneg (hdeg v).le (sqDistK_nonneg _ _)
          _ ≤ ∑ m : Fin k, ∑ v ∈ S m, G.weightedDegree v * sqDistK (F v) (p m) :=
              Finset.single_le_sum
                (f := fun m ↦ ∑ v ∈ S m, G.weightedDegree v * sqDistK (F v) (p m))
                (fun m _ ↦ Finset.sum_nonneg fun v _ ↦
                  mul_nonneg (hdeg v).le (sqDistK_nonneg _ _)) (Finset.mem_univ i)
          _ ≤ (k : ℝ) * δ := hF_cost_le
      have hvol_pos := hvolS_pos i
      rw [div_mul_eq_mul_div, div_le_iff₀ hvol_pos] at hmarkov
      nlinarith
    have hBi_vol : (3 / 4 : ℝ) * G.volume (S i) ≤ G.volume Bi := by
      have hsum : G.volume Bi + G.volume (S i \ Bi) = G.volume (S i) := by
        rw [G.volume_eq_sum, G.volume_eq_sum, G.volume_eq_sum,
          ← Finset.sum_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      linarith
    have hcost_ge : (3 / 64 : ℝ) ≤ kmeansCost G F A := by
      have hstep : ∑ j : Fin k, ∑ v ∈ A j ∩ Bi,
          G.weightedDegree v * ((1 / 16 : ℝ) / G.volume (S i)) ≤ kmeansCost G F A := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc ∑ v ∈ A j ∩ Bi, G.weightedDegree v * ((1 / 16 : ℝ) / G.volume (S i))
            ≤ ∑ v ∈ A j ∩ Bi, G.weightedDegree v * sqDistK (F v) (μA j) := by
              refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ (hdeg v).le
              have hvBi : v ∈ Bi := (Finset.mem_inter.mp hv).2
              have hlt : sqDistK (F v) (p i) < (1 / 16 : ℝ) / G.volume (S i) :=
                (Finset.mem_filter.mp hvBi).2
              have htri := sqDistK_triangle (p i) (F v) (μA j)
              rw [sqDistK_comm (p i) (F v)] at htri
              have hj := hall j
              rw [div_eq_mul_inv] at hlt hj ⊢
              linarith
          _ ≤ ∑ v ∈ A j, G.weightedDegree v * sqDistK (F v) (μA j) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun v _ _ ↦
                mul_nonneg (hdeg v).le (sqDistK_nonneg _ _)
      have hdisj_inter : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)))
          (fun j ↦ A j ∩ Bi) :=
        fun j₁ _ j₂ _ hne ↦
          Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hA_part.2.1 j₁ j₂ hne)
      have hunion_inter : Finset.univ.biUnion (fun j ↦ A j ∩ Bi) = Bi := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · rintro ⟨_, _, hv⟩; exact hv
        · intro hv; obtain ⟨j, hj⟩ := hA_cover v; exact ⟨j, hj, hv⟩
      have hvol_eq : ∑ j : Fin k, ∑ v ∈ A j ∩ Bi,
            G.weightedDegree v * ((1 / 16 : ℝ) / G.volume (S i)) =
          G.volume Bi * ((1 / 16 : ℝ) / G.volume (S i)) := by
        rw [← Finset.sum_biUnion hdisj_inter, hunion_inter, ← Finset.sum_mul, ← G.volume_eq_sum Bi]
      rw [hvol_eq] at hstep
      have hlow : (3 / 64 : ℝ) ≤ G.volume Bi * ((1 / 16 : ℝ) / G.volume (S i)) := by
        have h1 := mul_le_mul_of_nonneg_right hBi_vol
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16) (hvolS_pos i).le)
        have h2 : (3 / 4 : ℝ) * G.volume (S i) * ((1 / 16 : ℝ) / G.volume (S i)) = 3 / 64 := by
          field_simp [(hvolS_pos i).ne']; ring
        linarith
      exact hlow.trans hstep
    linarith
  choose σ_fun hσ_dist using hex_match
  have hσ_inj : Function.Injective σ_fun := by
    intro i j hij
    by_contra hne
    have htri := sqDistK_triangle (p i) (μA (σ_fun i)) (p j)
    rw [sqDistK_comm (μA (σ_fun i)) (p j), hij] at htri
    have hsep := hp_sep i j hne
    have hi_d := hσ_dist i
    have hj_d := hσ_dist j
    rw [hij] at hi_d
    have hinv_pos : 0 < (G.volume (S i))⁻¹ + (G.volume (S j))⁻¹ :=
      add_pos (inv_pos.mpr (hvolS_pos i)) (inv_pos.mpr (hvolS_pos j))
    have h1 : 2 * ((1 / 4 : ℝ) / G.volume (S i)) + 2 * ((1 / 4 : ℝ) / G.volume (S j)) =
        (1 / 2 : ℝ) * ((G.volume (S i))⁻¹ + (G.volume (S j))⁻¹) := by
      simp only [div_eq_mul_inv]; ring
    linarith
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
  refine ⟨σ, fun i ↦ ?_⟩
  have hdiff1 : G.volume (S i \ A (σ i)) ≤ (32 / 3 : ℝ) * ((k : ℝ) * δ) * G.volume (S i) := by
    have hbound : ((3 / 16 : ℝ) / G.volume (S i)) * G.volume (S i \ A (σ i)) ≤
        2 * ((k : ℝ) * δ) := by
      have hper_v : ∀ v ∈ S i \ A (σ i),
          (3 / 16 : ℝ) / G.volume (S i) ≤
            sqDistK (F v) (p i) +
              ∑ j : Fin k, if v ∈ A (σ j) then sqDistK (F v) (μA (σ j)) else 0 := by
        intro v hv
        obtain ⟨m, hm⟩ := hA_cover v
        let j : Fin k := σ.symm m
        have hvAj : v ∈ A (σ j) := by simpa [j] using hm
        have hji : j ≠ i := fun h ↦ by subst h; exact (Finset.mem_sdiff.mp hv).2 hvAj
        have hsep := hp_sep i j hji.symm
        have htri1 := sqDistK_triangle (p i) (μA (σ j)) (p j)
        rw [sqDistK_comm (μA (σ j)) (p j)] at htri1
        have hμj : sqDistK (p j) (μA (σ j)) < (1 / 4 : ℝ) / G.volume (S j) := hσ_dist j
        have hdist_pμ : (3 / 8 : ℝ) / G.volume (S i) ≤ sqDistK (p i) (μA (σ j)) := by
          have hvj_nn : 0 ≤ (G.volume (S j))⁻¹ := inv_nonneg.mpr (hvolS_pos j).le
          have heq_div : (1 / 4 : ℝ) / G.volume (S j) = (1 / 4 : ℝ) * (G.volume (S j))⁻¹ :=
            div_eq_mul_inv _ _
          have heq_div2 : (3 / 8 : ℝ) / G.volume (S i) = (3 / 8 : ℝ) * (G.volume (S i))⁻¹ :=
            div_eq_mul_inv _ _
          rw [heq_div] at hμj
          rw [heq_div2]
          linarith
        have htri2 := sqDistK_triangle (p i) (F v) (μA (σ j))
        rw [sqDistK_comm (p i) (F v)] at htri2
        have hsum_single : (∑ r : Fin k, if v ∈ A (σ r) then sqDistK (F v) (μA (σ r)) else 0) =
            sqDistK (F v) (μA (σ j)) := by
          rw [Finset.sum_eq_single j]
          · simp [hvAj]
          · intro r _ hrj
            have hnot : v ∉ A (σ r) := Finset.disjoint_left.mp
              (hA_part.2.1 (σ j) (σ r) (fun h ↦ hrj (σ.injective h.symm))) hvAj
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hsum_single]
        rw [div_eq_mul_inv] at hdist_pμ ⊢
        linarith
      calc ((3 / 16 : ℝ) / G.volume (S i)) * G.volume (S i \ A (σ i))
          = ∑ v ∈ S i \ A (σ i), G.weightedDegree v * ((3 / 16 : ℝ) / G.volume (S i)) := by
            rw [G.volume_eq_sum (S i \ A (σ i)), Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
        _ ≤ ∑ v ∈ S i \ A (σ i), G.weightedDegree v *
              (sqDistK (F v) (p i) +
                ∑ j : Fin k, if v ∈ A (σ j) then sqDistK (F v) (μA (σ j)) else 0) :=
            Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hper_v v hv) (hdeg v).le
        _ = (∑ v ∈ S i \ A (σ i), G.weightedDegree v * sqDistK (F v) (p i)) +
              ∑ v ∈ S i \ A (σ i), ∑ j : Fin k,
                if v ∈ A (σ j) then G.weightedDegree v * sqDistK (F v) (μA (σ j)) else 0 := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_zero]
        _ ≤ (∑ v ∈ S i, G.weightedDegree v * sqDistK (F v) (p i)) +
              ∑ v : Fin n, ∑ j : Fin k,
                if v ∈ A (σ j) then G.weightedDegree v * sqDistK (F v) (μA (σ j)) else 0 := by
            refine add_le_add ?_ ?_
            · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ ↦
                mul_nonneg (hdeg v).le (sqDistK_nonneg _ _)
            · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦
                Finset.sum_nonneg fun j _ ↦ by
                  split_ifs
                  · exact mul_nonneg (hdeg v).le (sqDistK_nonneg _ _)
                  · exact le_rfl
        _ ≤ (k : ℝ) * δ + kmeansCost G F A := by
            refine add_le_add ?_ ?_
            · exact (Finset.single_le_sum
                (f := fun m ↦ ∑ v ∈ S m, G.weightedDegree v * sqDistK (F v) (p m))
                (fun m _ ↦ Finset.sum_nonneg fun v _ ↦
                  mul_nonneg (hdeg v).le (sqDistK_nonneg _ _)) (Finset.mem_univ i)).trans hF_cost_le
            · rw [Finset.sum_comm]
              have heq : (∑ j : Fin k, ∑ v : Fin n,
                    if v ∈ A (σ j) then G.weightedDegree v * sqDistK (F v) (μA (σ j)) else 0) =
                  ∑ j : Fin k, ∑ v ∈ A (σ j), G.weightedDegree v * sqDistK (F v) (μA (σ j)) := by
                refine Finset.sum_congr rfl fun j _ ↦ by
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              rw [heq, Equiv.sum_comp σ (fun m ↦ ∑ v ∈ A m,
                G.weightedDegree v * sqDistK (F v) (μA m))]
              exact le_rfl
        _ ≤ 2 * ((k : ℝ) * δ) := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (hvolS_pos i)] at hbound
    linarith
  have hdiff2 : G.volume (A (σ i) \ S i) ≤ 32 * ((k : ℝ) * δ) * G.volume (S i) := by
    have hbound : ((1 / 16 : ℝ) / G.volume (S i)) * G.volume (A (σ i) \ S i) ≤
        2 * ((k : ℝ) * δ) := by
      have hper_v : ∀ v ∈ A (σ i) \ S i,
          (1 / 16 : ℝ) / G.volume (S i) ≤
            (∑ j : Fin k, if v ∈ S j then sqDistK (F v) (p j) else 0) +
              sqDistK (F v) (μA (σ i)) := by
        intro v hv
        obtain ⟨j, hvSj⟩ := hS_cover v
        have hji : j ≠ i := fun h ↦ by subst h; exact (Finset.mem_sdiff.mp hv).2 hvSj
        have hsep := hp_sep i j hji.symm
        have htri1 := sqDistK_triangle (p i) (μA (σ i)) (p j)
        rw [sqDistK_comm (μA (σ i)) (p j)] at htri1
        have hμi : sqDistK (p i) (μA (σ i)) < (1 / 4 : ℝ) / G.volume (S i) := hσ_dist i
        have hdist_pμ : (1 / 8 : ℝ) / G.volume (S i) ≤ sqDistK (p j) (μA (σ i)) := by
          have hvj_nn : 0 ≤ (G.volume (S j))⁻¹ := inv_nonneg.mpr (hvolS_pos j).le
          have heq_div : (1 / 4 : ℝ) / G.volume (S i) = (1 / 4 : ℝ) * (G.volume (S i))⁻¹ :=
            div_eq_mul_inv _ _
          have heq_div2 : (1 / 8 : ℝ) / G.volume (S i) = (1 / 8 : ℝ) * (G.volume (S i))⁻¹ :=
            div_eq_mul_inv _ _
          rw [heq_div] at hμi
          rw [heq_div2]
          linarith
        have htri2 := sqDistK_triangle (p j) (F v) (μA (σ i))
        rw [sqDistK_comm (p j) (F v)] at htri2
        have hsum_single : (∑ r : Fin k, if v ∈ S r then sqDistK (F v) (p r) else 0) =
            sqDistK (F v) (p j) := by
          rw [Finset.sum_eq_single j]
          · simp [hvSj]
          · intro r _ hrj
            have hnot : v ∉ S r := Finset.disjoint_left.mp (hS.2.1 j r hrj.symm) hvSj
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hsum_single]
        rw [div_eq_mul_inv] at hdist_pμ ⊢
        linarith
      calc ((1 / 16 : ℝ) / G.volume (S i)) * G.volume (A (σ i) \ S i)
          = ∑ v ∈ A (σ i) \ S i, G.weightedDegree v * ((1 / 16 : ℝ) / G.volume (S i)) := by
            rw [G.volume_eq_sum (A (σ i) \ S i), Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
        _ ≤ ∑ v ∈ A (σ i) \ S i, G.weightedDegree v *
              ((∑ j : Fin k, if v ∈ S j then sqDistK (F v) (p j) else 0) +
                sqDistK (F v) (μA (σ i))) :=
            Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hper_v v hv) (hdeg v).le
        _ = (∑ v ∈ A (σ i) \ S i, ∑ j : Fin k,
                if v ∈ S j then G.weightedDegree v * sqDistK (F v) (p j) else 0) +
              ∑ v ∈ A (σ i) \ S i, G.weightedDegree v * sqDistK (F v) (μA (σ i)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_zero]
        _ ≤ (∑ v : Fin n, ∑ j : Fin k,
                if v ∈ S j then G.weightedDegree v * sqDistK (F v) (p j) else 0) +
              ∑ v ∈ A (σ i), G.weightedDegree v * sqDistK (F v) (μA (σ i)) := by
            refine add_le_add ?_ ?_
            · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦
                Finset.sum_nonneg fun j _ ↦ by
                  split_ifs
                  · exact mul_nonneg (hdeg v).le (sqDistK_nonneg _ _)
                  · exact le_rfl
            · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ ↦
                mul_nonneg (hdeg v).le (sqDistK_nonneg _ _)
        _ ≤ (k : ℝ) * δ + kmeansCost G F A := by
            refine add_le_add ?_ ?_
            · rw [Finset.sum_comm]
              have heq : (∑ j : Fin k, ∑ v : Fin n,
                    if v ∈ S j then G.weightedDegree v * sqDistK (F v) (p j) else 0) =
                  ∑ j : Fin k, ∑ v ∈ S j, G.weightedDegree v * sqDistK (F v) (p j) := by
                refine Finset.sum_congr rfl fun j _ ↦ by
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              rw [heq]
              exact hF_cost_le
            · exact Finset.single_le_sum
                (f := fun m ↦ ∑ v ∈ A m, G.weightedDegree v * sqDistK (F v) (μA m))
                (fun m _ ↦ Finset.sum_nonneg fun v _ ↦
                  mul_nonneg (hdeg v).le (sqDistK_nonneg _ _)) (Finset.mem_univ (σ i))
        _ ≤ 2 * ((k : ℝ) * δ) := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (hvolS_pos i)] at hbound
    linarith
  have hsymm_vol : G.volume (symmDiffFinset (A (σ i)) (S i)) =
      G.volume (A (σ i) \ S i) + G.volume (S i \ A (σ i)) := by
    rw [symmDiffFinset_eq_union, G.volume_eq_sum, G.volume_eq_sum, G.volume_eq_sum]
    exact Finset.sum_union disjoint_sdiff_sdiff
  rw [hsymm_vol]
  have hpos_rhs : 0 ≤ (k : ℝ) * δ * G.volume (S i) := by
    have hkδ_nn : 0 ≤ (k : ℝ) * δ :=
      (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun v _ ↦
        mul_nonneg (hdeg v).le (sqDistK_nonneg _ _)).trans hF_cost_le
    exact mul_nonneg hkδ_nn (hvolS_pos i).le
  linarith

/-- **Core `[PSZ15]` spectral clustering recovery theorem** (for any `k`-way partition `S` with
sufficiently large spectral gap `λ_{k+1}(ℒ_G) ≥ 64 * k * max_i φ_G(S_i)`):
`spectralClusterAlg k G` outputs a `k`-way partition `A` such that for some permutation
`σ : Equiv.Perm (Fin k)` and every `i : Fin k`,
`vol_G(A (σ i) Δ S i) ≤ 43 * k * (partitionConductance G hk S / λ_{k+1}(ℒ_G)) * vol_G(S i)`. -/
theorem thm_spectralclustering_of_partition {n k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < n)
    (G : WeightedGraph (Fin n)) (hdeg : ∀ v : Fin n, 0 < G.weightedDegree v)
    (S : Fin k → Finset (Fin n)) (hS : IsKWayPartition k S)
    (hlam_pos : 0 < G.normLapEigenvalue ⟨k, by simpa using hk_lt⟩)
    (hgap : 64 * (k : ℝ) * partitionConductance G (by omega) S ≤
      G.normLapEigenvalue ⟨k, by simpa using hk_lt⟩) :
    let A := spectralClusterAlg k G
    IsKWayPartition k A ∧
      ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k,
        G.volume (symmDiffFinset (A (σ i)) (S i)) ≤
          43 * (k : ℝ) *
            (partitionConductance G (by omega) S /
              G.normLapEigenvalue ⟨k, by simpa using hk_lt⟩) * G.volume (S i) := by
  classical
  have hkn : k ≤ n := hk_lt.le
  have hk_pos : 0 < k := by omega
  have hcard_n : Fintype.card (Fin n) = n := Fintype.card_fin n
  set ρ := partitionConductance G hk_pos S
  set lamk1 := G.normLapEigenvalue ⟨k, by simpa using hk_lt⟩
  set δ := ρ / lamk1
  have hρ_nn : 0 ≤ ρ := (oneSidedConductance_nonneg G (S ⟨0, hk_pos⟩)).trans
    (Finset.le_sup' (f := fun i ↦ oneSidedConductance G (S i)) (Finset.mem_univ ⟨0, hk_pos⟩))
  have hδ_nn : 0 ≤ δ := div_nonneg hρ_nn hlam_pos.le
  have hkδ_le : (k : ℝ) * δ ≤ 1 / 64 := by
    dsimp only [δ]
    rw [mul_div_assoc', div_le_iff₀ hlam_pos]
    linarith
  have hkR_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hδ_le : δ ≤ 1 / 64 := by nlinarith
  have hvolS_pos : ∀ i : Fin k, 0 < G.volume (S i) := fun i ↦ by
    obtain ⟨v, hv⟩ := hS.1 i
    rw [G.volume_eq_sum]
    exact lt_of_lt_of_le (hdeg v) (Finset.single_le_sum (fun u _ ↦ (hdeg u).le) hv)
  -- Set up the normalized Laplacian eigenbasis `b` on `EuclideanSpace ℝ (Fin n)`.
  set E := EuclideanSpace ℝ (Fin n)
  set T : E →ₗ[ℝ] E := Matrix.toEuclideanLin G.normLaplacian
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_real G.isHermitian_normLaplacian
  set b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n))
  set μ := hT.eigenvalues (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n))
  have hμ_eq : ∀ r : Fin (Fintype.card (Fin n)), μ r = G.normLapEigenvalue r.rev := fun r ↦ by
    change hT.eigenvalues (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n)) r =
      G.isHermitian_normLaplacian.eigenvalues₀ r.rev.rev
    rw [Fin.rev_rev]
    rfl
  have hμ_nn : ∀ r : Fin (Fintype.card (Fin n)), 0 ≤ μ r := fun r ↦ by
    rw [hμ_eq r]
    exact G.normLapEigenvalue_nonneg r.rev
  -- Normalized cluster indicator vectors `g_i : E`.
  let g : Fin k → E := fun i ↦ WithLp.toLp 2 fun v ↦
    if v ∈ S i then Real.sqrt (G.weightedDegree v / G.volume (S i)) else 0
  have hg_norm_sq : ∀ i : Fin k, ‖g i‖ ^ 2 = 1 := fun i ↦ by
    rw [norm_sq_euclideanSpace_real]
    have hsum : ∑ v : Fin n, ((g i).ofLp v) ^ 2 =
        ∑ v ∈ S i, G.weightedDegree v / G.volume (S i) := by
      rw [← Finset.sum_subset (Finset.subset_univ (S i))]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        change (if v ∈ S i then Real.sqrt (G.weightedDegree v / G.volume (S i)) else 0) ^ 2 = _
        simp only [hv, ↓reduceIte]
        exact Real.sq_sqrt (div_nonneg (hdeg v).le (hvolS_pos i).le)
      · intro v _ hv
        change (if v ∈ S i then Real.sqrt (G.weightedDegree v / G.volume (S i)) else 0) ^ 2 = 0
        simp [hv]
    rw [hsum, ← Finset.sum_div, ← G.volume_eq_sum]
    exact div_self (hvolS_pos i).ne'
  have hg_orth : ∀ i j : Fin k, i ≠ j → ⟪g i, g j⟫_ℝ = 0 := fun i j hij ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    change (if v ∈ S j then Real.sqrt (G.weightedDegree v / G.volume (S j)) else 0) *
      star (if v ∈ S i then Real.sqrt (G.weightedDegree v / G.volume (S i)) else 0) = 0
    by_cases hvi : v ∈ S i
    · have hvj : v ∉ S j := Finset.disjoint_left.mp (hS.2.1 i j hij) hvi
      simp [hvi, hvj]
    · simp [hvi]
  have hg_rayleigh : ∀ i : Fin k, ⟪T (g i), g i⟫_ℝ = oneSidedConductance G (S i) := fun i ↦ by
    rw [inner_toEuclideanLin_real, G.dotProduct_normLaplacian_mulVec]
    have hinv_g : G.invSqrtDegMatrix *ᵥ (g i).ofLp =
        (Real.sqrt (G.volume (S i)))⁻¹ • fun v : Fin n ↦ if v ∈ S i then (1 : ℝ) else 0 := by
      ext v
      simp only [WeightedGraph.invSqrtDegMatrix_mulVec, Pi.smul_apply, smul_eq_mul]
      change (Real.sqrt (G.weightedDegree v))⁻¹ *
          (if v ∈ S i then Real.sqrt (G.weightedDegree v / G.volume (S i)) else 0) = _
      by_cases hv : v ∈ S i
      · simp only [hv, ↓reduceIte, mul_one]
        rw [Real.sqrt_div (hdeg v).le, div_eq_mul_inv, ← mul_assoc,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr (hdeg v)).ne', one_mul]
      · simp [hv]
    rw [hinv_g, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      G.dotProduct_combLaplacian_indicator (S i), ← mul_assoc, ← mul_inv, ← sq,
      Real.sq_sqrt (hvolS_pos i).le, oneSidedConductance_eq_div, div_eq_inv_mul]
  -- Bottom-`k` eigenvector indices `botIdx a := ⟨n - 1 - a.1, _⟩`.
  let botIdx : Fin k → Fin (Fintype.card (Fin n)) := fun a ↦
    ⟨n - 1 - a.1, by rw [hcard_n]; omega⟩
  have hbotIdx_inj : Function.Injective botIdx := fun a b hab ↦ by
    have h1 := congrArg Fin.val hab
    dsimp only [botIdx] at h1
    exact Fin.ext (by omega)
  let Ibot : Finset (Fin (Fintype.card (Fin n))) := Finset.univ.image botIdx
  let c : Fin k → Fin k → ℝ := fun i a ↦ b.repr (g i) (botIdx a)
  have hcomp_le : ∀ i : Fin k,
      ∑ r ∈ Ibotᶜ, (b.repr (g i) r) ^ 2 ≤ δ := by
    intro i
    have hray := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n)) (g i)
    simp only [RCLike.re_to_real, Real.norm_eq_abs, sq_abs] at hray
    have hlam_le_μ : ∀ r ∈ Ibotᶜ, lamk1 ≤ μ r := by
      intro r hr
      have hr_not : r ∉ Ibot := Finset.mem_compl.mp hr
      have hrn : r.1 < n := by have := r.2; omega
      have hr_lt : r.1 < n - k := by
        by_contra hge
        push Not at hge
        have ha_lt : n - 1 - r.1 < k := by omega
        refine hr_not (Finset.mem_image.mpr ⟨⟨n - 1 - r.1, ha_lt⟩, Finset.mem_univ _, ?_⟩)
        apply Fin.ext
        dsimp only [botIdx]; omega
      have hrev_ge : k ≤ r.rev.1 := by
        simp only [Fin.val_rev, hcard_n]; omega
      rw [hμ_eq r]
      exact G.normLapEigenvalue_mono (a := ⟨k, by simpa using hk_lt⟩) (b := r.rev)
        (Fin.mk_le_mk.mpr hrev_ge)
    have hmul_le : lamk1 * ∑ r ∈ Ibotᶜ, (b.repr (g i) r) ^ 2 ≤ ρ := by
      calc lamk1 * ∑ r ∈ Ibotᶜ, (b.repr (g i) r) ^ 2
          = ∑ r ∈ Ibotᶜ, lamk1 * (b.repr (g i) r) ^ 2 := Finset.mul_sum ..
        _ ≤ ∑ r ∈ Ibotᶜ, μ r * (b.repr (g i) r) ^ 2 :=
            Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right (hlam_le_μ r hr) (sq_nonneg _)
        _ ≤ ∑ r : Fin (Fintype.card (Fin n)), μ r * (b.repr (g i) r) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun r ↦ mul_nonneg (hμ_nn r) (sq_nonneg _)
        _ = ⟪T (g i), g i⟫_ℝ := hray.symm
        _ = oneSidedConductance G (S i) := hg_rayleigh i
        _ ≤ ρ := Finset.le_sup' (f := fun j ↦ oneSidedConductance G (S j)) (Finset.mem_univ i)
    dsimp only [δ]
    rwa [le_div_iff₀' hlam_pos]
  have hc_norm_sq : ∀ i : Fin k,
      ∑ a : Fin k, (c i a) ^ 2 = 1 - ∑ r ∈ Ibotᶜ, (b.repr (g i) r) ^ 2 := by
    intro i
    have hparseval : ∑ r : Fin (Fintype.card (Fin n)), (b.repr (g i) r) ^ 2 = 1 := by
      have h1 := b.repr.norm_map (g i)
      have hsq : ‖b.repr (g i)‖ ^ 2 = 1 := by rw [h1, hg_norm_sq i]
      rw [norm_sq_euclideanSpace_real] at hsq
      exact hsq
    have hsplit := Finset.sum_add_sum_compl Ibot (fun r ↦ (b.repr (g i) r) ^ 2)
    have hIbot_sum : ∑ r ∈ Ibot, (b.repr (g i) r) ^ 2 = ∑ a : Fin k, (c i a) ^ 2 := by
      rw [Finset.sum_image (fun a _ a' _ h ↦ hbotIdx_inj h)]
    linarith
  have hc_inner_le : ∀ i j : Fin k, i ≠ j → |∑ a : Fin k, c i a * c j a| ≤ δ := by
    intro i j hij
    have h0 : ∑ r : Fin (Fintype.card (Fin n)), b.repr (g i) r * b.repr (g j) r = 0 := by
      have h1 := b.repr.inner_map_map (g i) (g j)
      rw [hg_orth i j hij, EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa only [dotProduct, star_trivial, mul_comm] using h1
    have hsplit := Finset.sum_add_sum_compl Ibot (fun r ↦ b.repr (g i) r * b.repr (g j) r)
    have hIbot_sum : ∑ r ∈ Ibot, b.repr (g i) r * b.repr (g j) r =
        ∑ a : Fin k, c i a * c j a := by
      rw [Finset.sum_image (fun a _ a' _ h ↦ hbotIdx_inj h)]
    have heq : ∑ a : Fin k, c i a * c j a =
        -(∑ r ∈ Ibotᶜ, b.repr (g i) r * b.repr (g j) r) := by linarith
    rw [heq, abs_neg]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Ibotᶜ
      (fun r ↦ |b.repr (g i) r|) (fun r ↦ |b.repr (g j) r|)
    have habs_le : |∑ r ∈ Ibotᶜ, b.repr (g i) r * b.repr (g j) r| ≤
        ∑ r ∈ Ibotᶜ, |b.repr (g i) r| * |b.repr (g j) r| := by
      calc |∑ r ∈ Ibotᶜ, b.repr (g i) r * b.repr (g j) r|
          ≤ ∑ r ∈ Ibotᶜ, |b.repr (g i) r * b.repr (g j) r| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r ∈ Ibotᶜ, |b.repr (g i) r| * |b.repr (g j) r| :=
            Finset.sum_congr rfl fun r _ ↦ abs_mul _ _
    have hsq_bound : (∑ r ∈ Ibotᶜ, |b.repr (g i) r| * |b.repr (g j) r|) ^ 2 ≤ δ ^ 2 := by
      simp_rw [sq_abs] at hcs
      rw [sq δ]
      exact hcs.trans (mul_le_mul (hcomp_le i) (hcomp_le j)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hδ_nn)
    have hroot : ∑ r ∈ Ibotᶜ, |b.repr (g i) r| * |b.repr (g j) r| ≤ δ := by
      nlinarith [Finset.sum_nonneg (s := Ibotᶜ) fun r _ ↦
        mul_nonneg (abs_nonneg (b.repr (g i) r)) (abs_nonneg (b.repr (g j) r))]
    exact habs_le.trans hroot
  -- Spectral embedding `F` and canonical cluster centers `p_i`.
  set F := spectralEmbedding G k hkn
  let p : Fin k → Fin k → ℝ := fun i a ↦ (Real.sqrt (G.volume (S i)))⁻¹ * c i a
  have hF_cost_le : ∑ i : Fin k, ∑ v ∈ S i, G.weightedDegree v * sqDistK (F v) (p i) ≤
      (k : ℝ) * δ := by
    have hF_eq : ∀ v : Fin n, ∀ a : Fin k,
        F v a = (Real.sqrt (G.weightedDegree v))⁻¹ * (b (botIdx a)).ofLp v := fun v a ↦ by
      simp only [F, spectralEmbedding, b, botIdx, T]
    have hc_eq : ∀ i a : Fin k, c i a = ∑ v ∈ S i, (b (botIdx a)).ofLp v * (g i).ofLp v := by
      intro i a
      dsimp only [c]
      rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      rw [← Finset.sum_subset (Finset.subset_univ (S i))]
      · refine Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
      · intro v _ hv
        change (g i).ofLp v * (b (botIdx a)).ofLp v = 0
        have : (g i).ofLp v = 0 := by simp [g, hv]
        rw [this, zero_mul]
    have hsum_id : ∑ i : Fin k, ∑ v ∈ S i, G.weightedDegree v * sqDistK (F v) (p i) =
        ∑ i : Fin k, ∑ r ∈ Ibotᶜ, (b.repr (g i) r) ^ 2 := by
      have hterm : ∀ i : Fin k, ∀ v ∈ S i,
          G.weightedDegree v * sqDistK (F v) (p i) =
            ∑ a : Fin k, ((b (botIdx a)).ofLp v - (g i).ofLp v * c i a) ^ 2 := by
        intro i v hv
        unfold sqDistK
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hF_eq v a]
        have hgi : (g i).ofLp v =
            Real.sqrt (G.weightedDegree v) * (Real.sqrt (G.volume (S i)))⁻¹ := by
          change (if v ∈ S i then Real.sqrt (G.weightedDegree v / G.volume (S i)) else 0) = _
          simp only [hv, ↓reduceIte]
          rw [Real.sqrt_div (hdeg v).le, div_eq_mul_inv]
        rw [hgi]
        have hsqrt_pos : 0 < Real.sqrt (G.weightedDegree v) := Real.sqrt_pos.mpr (hdeg v)
        have hsq_deg : G.weightedDegree v = (Real.sqrt (G.weightedDegree v)) ^ 2 :=
          (Real.sq_sqrt (hdeg v).le).symm
        calc G.weightedDegree v * ((Real.sqrt (G.weightedDegree v))⁻¹ * (b (botIdx a)).ofLp v -
              (Real.sqrt (G.volume (S i)))⁻¹ * c i a) ^ 2
            = (Real.sqrt (G.weightedDegree v) *
                ((Real.sqrt (G.weightedDegree v))⁻¹ * (b (botIdx a)).ofLp v -
                  (Real.sqrt (G.volume (S i)))⁻¹ * c i a)) ^ 2 := by rw [mul_pow, ← hsq_deg]
          _ = ((b (botIdx a)).ofLp v -
                Real.sqrt (G.weightedDegree v) * (Real.sqrt (G.volume (S i)))⁻¹ * c i a) ^ 2 := by
              congr 1; field_simp [hsqrt_pos.ne']
      calc ∑ i : Fin k, ∑ v ∈ S i, G.weightedDegree v * sqDistK (F v) (p i)
          = ∑ i : Fin k, ∑ v ∈ S i,
              ∑ a : Fin k, ((b (botIdx a)).ofLp v - (g i).ofLp v * c i a) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v hv ↦ hterm i v hv
        _ = ∑ i : Fin k, ∑ a : Fin k,
              ∑ v ∈ S i, ((b (botIdx a)).ofLp v - (g i).ofLp v * c i a) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = (∑ a : Fin k, ∑ i : Fin k, ∑ v ∈ S i, ((b (botIdx a)).ofLp v) ^ 2) -
              ∑ i : Fin k, ∑ a : Fin k, (c i a) ^ 2 := by
            have hexp : ∀ i a : Fin k,
                ∑ v ∈ S i, ((b (botIdx a)).ofLp v - (g i).ofLp v * c i a) ^ 2 =
                  (∑ v ∈ S i, ((b (botIdx a)).ofLp v) ^ 2) - (c i a) ^ 2 := by
              intro i a
              have h1 : ∀ v : Fin n,
                  ((b (botIdx a)).ofLp v - (g i).ofLp v * c i a) ^ 2 =
                    ((b (botIdx a)).ofLp v) ^ 2 -
                      2 * c i a * ((b (botIdx a)).ofLp v * (g i).ofLp v) +
                      (c i a) ^ 2 * ((g i).ofLp v) ^ 2 := fun v ↦ by ring
              simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
              have hgi_sum : ∑ v ∈ S i, ((g i).ofLp v) ^ 2 = 1 := by
                have hfull := hg_norm_sq i
                rw [norm_sq_euclideanSpace_real] at hfull
                rw [← Finset.sum_subset (Finset.subset_univ (S i))] at hfull
                · exact hfull
                · intro v _ hv; simp [g, hv]
              rw [← hc_eq i a, hgi_sum]
              ring
            simp_rw [hexp, Finset.sum_sub_distrib]
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun i a ↦ ∑ v ∈ S i, ((b (botIdx a)).ofLp v) ^ 2)]
        _ = (∑ _a : Fin k, (1 : ℝ)) - ∑ i : Fin k, (1 - ∑ r ∈ Ibotᶜ, (b.repr (g i) r) ^ 2) := by
            congr 1
            · refine Finset.sum_congr rfl fun a _ ↦ ?_
              have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) S :=
                fun i _ j _ hij ↦ hS.2.1 i j hij
              rw [← Finset.sum_biUnion hdisj, hS.2.2, ← norm_sq_euclideanSpace_real,
                b.orthonormal.1 (botIdx a), one_pow]
            · exact Finset.sum_congr rfl fun i _ ↦ hc_norm_sq i
        _ = ∑ i : Fin k, ∑ r ∈ Ibotᶜ, (b.repr (g i) r) ^ 2 := by
            simp [Finset.sum_sub_distrib]
    rw [hsum_id]
    calc ∑ i : Fin k, ∑ r ∈ Ibotᶜ, (b.repr (g i) r) ^ 2
        ≤ ∑ _i : Fin k, δ := Finset.sum_le_sum fun i _ ↦ hcomp_le i
      _ = (k : ℝ) * δ := by simp
  have hp_sep : ∀ i j : Fin k, i ≠ j →
      (3 / 4 : ℝ) * ((G.volume (S i))⁻¹ + (G.volume (S j))⁻¹) ≤ sqDistK (p i) (p j) := by
    intro i j hij
    have hvi : 0 < G.volume (S i) := hvolS_pos i
    have hvj : 0 < G.volume (S j) := hvolS_pos j
    have hexp : sqDistK (p i) (p j) =
        (G.volume (S i))⁻¹ * (∑ a : Fin k, (c i a) ^ 2) +
        (G.volume (S j))⁻¹ * (∑ a : Fin k, (c j a) ^ 2) -
        2 * (Real.sqrt (G.volume (S i)) * Real.sqrt (G.volume (S j)))⁻¹ *
          (∑ a : Fin k, c i a * c j a) := by
      unfold sqDistK
      have hterm : ∀ a : Fin k, (p i a - p j a) ^ 2 =
          (G.volume (S i))⁻¹ * (c i a) ^ 2 + (G.volume (S j))⁻¹ * (c j a) ^ 2 -
          2 * (Real.sqrt (G.volume (S i)) * Real.sqrt (G.volume (S j)))⁻¹ * (c i a * c j a) := by
        intro a; dsimp only [p]
        have hsi : ((Real.sqrt (G.volume (S i)))⁻¹) ^ 2 = (G.volume (S i))⁻¹ := by
          rw [inv_pow, Real.sq_sqrt hvi.le]
        have hsj : ((Real.sqrt (G.volume (S j)))⁻¹) ^ 2 = (G.volume (S j))⁻¹ := by
          rw [inv_pow, Real.sq_sqrt hvj.le]
        rw [sub_sq, mul_pow, mul_pow, hsi, hsj, mul_inv]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hci : 1 - δ ≤ ∑ a : Fin k, (c i a) ^ 2 := by rw [hc_norm_sq i]; linarith [hcomp_le i]
    have hcj : 1 - δ ≤ ∑ a : Fin k, (c j a) ^ 2 := by rw [hc_norm_sq j]; linarith [hcomp_le j]
    have hcij : ∑ a : Fin k, c i a * c j a ≤ δ := (le_abs_self _).trans (hc_inner_le i j hij)
    have hamgm : 2 * (Real.sqrt (G.volume (S i)) * Real.sqrt (G.volume (S j)))⁻¹ ≤
        (G.volume (S i))⁻¹ + (G.volume (S j))⁻¹ := by
      have hsq : 0 ≤ ((Real.sqrt (G.volume (S i)))⁻¹ - (Real.sqrt (G.volume (S j)))⁻¹) ^ 2 :=
        sq_nonneg _
      have hsi : ((Real.sqrt (G.volume (S i)))⁻¹) ^ 2 = (G.volume (S i))⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hvi.le]
      have hsj : ((Real.sqrt (G.volume (S j)))⁻¹) ^ 2 = (G.volume (S j))⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hvj.le]
      rw [mul_inv]
      nlinarith
    rw [hexp]
    have hcross : 2 * (Real.sqrt (G.volume (S i)) * Real.sqrt (G.volume (S j)))⁻¹ *
        (∑ a : Fin k, c i a * c j a) ≤ δ * ((G.volume (S i))⁻¹ + (G.volume (S j))⁻¹) := by
      calc 2 * (Real.sqrt (G.volume (S i)) * Real.sqrt (G.volume (S j)))⁻¹ *
            (∑ a : Fin k, c i a * c j a)
          ≤ 2 * (Real.sqrt (G.volume (S i)) * Real.sqrt (G.volume (S j)))⁻¹ * δ :=
            mul_le_mul_of_nonneg_left hcij (by positivity)
        _ ≤ ((G.volume (S i))⁻¹ + (G.volume (S j))⁻¹) * δ :=
            mul_le_mul_of_nonneg_right hamgm hδ_nn
        _ = δ * ((G.volume (S i))⁻¹ + (G.volume (S j))⁻¹) := mul_comm _ _
    have h1 : (1 - δ) * (G.volume (S i))⁻¹ ≤ (G.volume (S i))⁻¹ * ∑ a : Fin k, (c i a) ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hci (inv_nonneg.mpr hvi.le)
    have h2 : (1 - δ) * (G.volume (S j))⁻¹ ≤ (G.volume (S j))⁻¹ * ∑ a : Fin k, (c j a) ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcj (inv_nonneg.mpr hvj.le)
    have hinv_nn : 0 ≤ (G.volume (S i))⁻¹ + (G.volume (S j))⁻¹ := by positivity
    nlinarith
  obtain ⟨hA_part, hA_opt⟩ := spectralClusterAlg_spec hk1 hkn G
  obtain ⟨σ, hσ⟩ := kmeans_recovery_of_approx_centers G hdeg F p S hS hkδ_le hF_cost_le hp_sep
    (spectralClusterAlg k G) hA_part hA_opt
  refine ⟨hA_part, σ, fun i ↦ ?_⟩
  have h := hσ i
  simpa only [mul_assoc] using h

/-- **Theorem 8 (`thm:spectralclustering`, `main.tex:711`, `[PSZ15]`)**:
given a weighted graph `G` with positive weighted degrees, `1 ≤ k < n`, cluster gap
`Υ_G(k) ≥ 64 * k^3`, and an optimal `k`-way partition `S` achieving `kWayExpansion G k`,
`spectralClusterAlg k G` outputs a `k`-way partition `A` such that for some permutation
`σ : Equiv.Perm (Fin k)` and every `i : Fin k`,
`vol_G(A (σ i) Δ S i) ≤ 43 * k^3 * Υ_G(k)⁻¹ * vol_G(S i)`. -/
theorem thm_spectralclustering {n k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < n)
    (G : WeightedGraph (Fin n)) (hdeg : ∀ v : Fin n, 0 < G.weightedDegree v)
    (S : Fin k → Finset (Fin n)) (hS : IsKWayPartition k S)
    (hS_opt : partitionConductance G (by omega) S = kWayExpansion G k)
    (hgap : 64 * (k : ℝ) ^ 3 ≤ clusterGapRatio G k (by simpa using hk_lt)) :
    let A := spectralClusterAlg k G
    IsKWayPartition k A ∧
      ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k,
        G.volume (symmDiffFinset (A (σ i)) (S i)) ≤
          43 * (k : ℝ) ^ 3 * (clusterGapRatio G k (by simpa using hk_lt))⁻¹ * G.volume (S i) := by
  have hkR1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hΥ_pos : 0 < clusterGapRatio G k (by simpa using hk_lt) := by
    have : (0 : ℝ) < 64 * (k : ℝ) ^ 3 := by positivity
    linarith
  have hρ_ne : kWayExpansion G k ≠ 0 := by
    intro h0; rw [clusterGapRatio_eq_div, h0, div_zero] at hΥ_pos; exact lt_irrefl 0 hΥ_pos
  have hρ_nn : 0 ≤ kWayExpansion G k := by
    rw [← hS_opt]
    exact partitionConductance_nonneg G (by omega) S
  have hρ_pos : 0 < kWayExpansion G k := lt_of_le_of_ne hρ_nn (Ne.symm hρ_ne)
  have hlam_pos : 0 < G.normLapEigenvalue ⟨k, by simpa using hk_lt⟩ := by
    rw [clusterGapRatio_eq_div] at hΥ_pos
    exact (div_pos_iff_of_pos_right hρ_pos).mp hΥ_pos
  have hgap1 : 64 * (k : ℝ) * partitionConductance G (by omega) S ≤
      G.normLapEigenvalue ⟨k, by simpa using hk_lt⟩ := by
    rw [hS_opt]
    rw [clusterGapRatio_eq_div, le_div_iff₀ hρ_pos] at hgap
    have hk_le_k3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
      have : (k : ℝ) ^ 3 = (k : ℝ) * (k : ℝ) * (k : ℝ) := by ring
      nlinarith
    nlinarith
  obtain ⟨hA, σ, hσ⟩ :=
    thm_spectralclustering_of_partition hk1 hk_lt G hdeg S hS hlam_pos hgap1
  refine ⟨hA, σ, fun i ↦ ?_⟩
  have hinv_eq : partitionConductance G (by omega) S /
        G.normLapEigenvalue ⟨k, by simpa using hk_lt⟩ =
      (clusterGapRatio G k (by simpa using hk_lt))⁻¹ := by
    rw [clusterGapRatio_eq_div, hS_opt, inv_div]
  rw [hinv_eq] at hσ
  have hk_le_k3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
    have : (k : ℝ) ^ 3 = (k : ℝ) * (k : ℝ) * (k : ℝ) := by ring
    nlinarith
  have hfac_nn : 0 ≤ (clusterGapRatio G k (by simpa using hk_lt))⁻¹ * G.volume (S i) := by
    exact mul_nonneg (inv_nonneg.mpr hΥ_pos.le) (G.volume_nonneg _)
  calc G.volume (symmDiffFinset (spectralClusterAlg k G (σ i)) (S i))
      ≤ 43 * (k : ℝ) * (clusterGapRatio G k (by simpa using hk_lt))⁻¹ * G.volume (S i) := hσ i
    _ ≤ 43 * (k : ℝ) ^ 3 * (clusterGapRatio G k (by simpa using hk_lt))⁻¹ * G.volume (S i) := by
        have : 43 * (k : ℝ) ≤ 43 * (k : ℝ) ^ 3 := by linarith
        nlinarith

end SpectralClusteringPSZ15

/-! ### 4. Distributed Graph Clustering (`thm:clustering`, Theorem 4, `main.tex:397/717`) -/

section DistributedClustering

/-- Deterministic bridge lemma: applying `spectralClusterAlg k` to any `(4/3)`-spectral sparsifier
`H` of a well-clustered graph `G` (`Υ_G(k) ≥ 256 * k^3`) produces a `k`-way partition `A` such that
for any optimal `k`-way partition `S` of `G`, there exists `σ : Equiv.Perm (Fin k)` with
`vol_G(A (σ i) Δ S i) ≤ 344 * k^3 * Υ_G(k)⁻¹ * vol_G(S i)`. -/
theorem spectralClusterAlg_on_sparsifier {n k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < n)
    {G H : WeightedGraph (Fin n)} (hGH : IsSpectralSparsifier G H (1 / 3))
    (hdeg : ∀ v : Fin n, 0 < G.weightedDegree v)
    (S : Fin k → Finset (Fin n)) (hS : IsKWayPartition k S)
    (hS_opt : partitionConductance G (by omega) S = kWayExpansion G k)
    (hgap : 256 * (k : ℝ) ^ 3 ≤ clusterGapRatio G k (by simpa using hk_lt)) :
    let A := spectralClusterAlg k H
    IsKWayPartition k A ∧
      ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k,
        G.volume (symmDiffFinset (A (σ i)) (S i)) ≤
          344 * (k : ℝ) ^ 3 * (clusterGapRatio G k (by simpa using hk_lt))⁻¹ * G.volume (S i) := by
  have hkR1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hΥG_pos : 0 < clusterGapRatio G k (by simpa using hk_lt) := by
    have : (0 : ℝ) < 256 * (k : ℝ) ^ 3 := by positivity
    linarith
  have hρG_ne : kWayExpansion G k ≠ 0 := by
    intro h0; rw [clusterGapRatio_eq_div, h0, div_zero] at hΥG_pos; exact lt_irrefl 0 hΥG_pos
  have hρG_nn : 0 ≤ kWayExpansion G k := by
    rw [← hS_opt]
    exact partitionConductance_nonneg G (by omega) S
  have hρG_pos : 0 < kWayExpansion G k := lt_of_le_of_ne hρG_nn (Ne.symm hρG_ne)
  have hlamG_pos : 0 < G.normLapEigenvalue ⟨k, by simpa using hk_lt⟩ := by
    rw [clusterGapRatio_eq_div] at hΥG_pos
    exact (div_pos_iff_of_pos_right hρG_pos).mp hΥG_pos
  have hdegH : ∀ v : Fin n, 0 < H.weightedDegree v := fun v ↦
    lt_of_lt_of_le (mul_pos (by norm_num) (hdeg v)) (weightedDegree_sparsifier_bounds hGH v).1
  have hlamH_ge : (1 / 2 : ℝ) * G.normLapEigenvalue ⟨k, by simpa using hk_lt⟩ ≤
      H.normLapEigenvalue ⟨k, by simpa using hk_lt⟩ :=
    (normLapEigenvalue_sparsifier_bounds (by norm_num) le_rfl hGH hdeg ⟨k, by simpa using hk_lt⟩).1
  have hlamH_pos : 0 < H.normLapEigenvalue ⟨k, by simpa using hk_lt⟩ := by linarith
  have hρH_le : partitionConductance H (by omega) S ≤ 2 * kWayExpansion G k := by
    rw [← hS_opt]
    exact (partitionConductance_sparsifier_bounds (by norm_num) le_rfl hGH (by omega) S).2
  have hgapH : 64 * (k : ℝ) * partitionConductance H (by omega) S ≤
      H.normLapEigenvalue ⟨k, by simpa using hk_lt⟩ := by
    rw [clusterGapRatio_eq_div, le_div_iff₀ hρG_pos] at hgap
    have hk_le_k3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
      have : (k : ℝ) ^ 3 = (k : ℝ) * (k : ℝ) * (k : ℝ) := by ring
      nlinarith
    nlinarith
  obtain ⟨hA, σ, hσ⟩ :=
    thm_spectralclustering_of_partition hk1 hk_lt H hdegH S hS hlamH_pos hgapH
  refine ⟨hA, σ, fun i ↦ ?_⟩
  have hvol_symm :=
    volume_sparsifier_bounds hGH (symmDiffFinset (spectralClusterAlg k H (σ i)) (S i))
  have hvol_Si := volume_sparsifier_bounds hGH (S i)
  have hratio_H : partitionConductance H (by omega) S /
        H.normLapEigenvalue ⟨k, by simpa using hk_lt⟩ ≤
      4 * (clusterGapRatio G k (by simpa using hk_lt))⁻¹ := by
    have h1 : partitionConductance H (by omega) S /
          H.normLapEigenvalue ⟨k, by simpa using hk_lt⟩ ≤
        (2 * kWayExpansion G k) / ((1 / 2 : ℝ) * G.normLapEigenvalue ⟨k,
          by simpa using hk_lt⟩) := by
      calc partitionConductance H (by omega) S / H.normLapEigenvalue ⟨k, by simpa using hk_lt⟩
          ≤ (2 * kWayExpansion G k) / H.normLapEigenvalue ⟨k, by simpa using hk_lt⟩ :=
            div_le_div_of_nonneg_right hρH_le hlamH_pos.le
        _ ≤ (2 * kWayExpansion G k) /
              ((1 / 2 : ℝ) * G.normLapEigenvalue ⟨k, by simpa using hk_lt⟩) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlamH_ge
    have h2 : (2 * kWayExpansion G k) /
          ((1 / 2 : ℝ) * G.normLapEigenvalue ⟨k, by simpa using hk_lt⟩) =
        4 * (clusterGapRatio G k (by simpa using hk_lt))⁻¹ := by
      rw [clusterGapRatio_eq_div]
      field_simp [hρG_pos.ne', hlamG_pos.ne']
      ring
    linarith
  have hk_le_k3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
    have : (k : ℝ) ^ 3 = (k : ℝ) * (k : ℝ) * (k : ℝ) := by ring
    nlinarith
  have hSi_nn : 0 ≤ G.volume (S i) := G.volume_nonneg _
  have hH_bound : H.volume (symmDiffFinset (spectralClusterAlg k H (σ i)) (S i)) ≤
      (4 / 3 : ℝ) * (172 * (k : ℝ) ^ 3 *
        (clusterGapRatio G k (by simpa using hk_lt))⁻¹ * G.volume (S i)) := by
    calc H.volume (symmDiffFinset (spectralClusterAlg k H (σ i)) (S i))
        ≤ 43 * (k : ℝ) *
            (partitionConductance H (by omega) S / H.normLapEigenvalue ⟨k, by simpa using hk_lt⟩) *
            H.volume (S i) := hσ i
      _ ≤ 43 * (k : ℝ) * (4 * (clusterGapRatio G k (by simpa using hk_lt))⁻¹) *
            ((1 + 1 / 3 : ℝ) * G.volume (S i)) := by
          have h1 : 43 * (k : ℝ) * (partitionConductance H (by omega) S /
                H.normLapEigenvalue ⟨k, by simpa using hk_lt⟩) ≤
              43 * (k : ℝ) * (4 * (clusterGapRatio G k (by simpa using hk_lt))⁻¹) :=
            mul_le_mul_of_nonneg_left hratio_H (by positivity)
          exact mul_le_mul h1 hvol_Si.2 (H.volume_nonneg _) (by positivity)
      _ ≤ (4 / 3 : ℝ) * (172 * (k : ℝ) ^ 3 *
            (clusterGapRatio G k (by simpa using hk_lt))⁻¹ * G.volume (S i)) := by
          have hfac : 0 ≤ (clusterGapRatio G k (by simpa using hk_lt))⁻¹ * G.volume (S i) :=
            mul_nonneg (inv_nonneg.mpr hΥG_pos.le) hSi_nn
          nlinarith
  linarith [hvol_symm.1]

/-- **Theorem 4 (`thm:clustering`, Blackboard Model, `main.tex:397/717`)**:
there exists a randomized blackboard protocol `P` (under arbitrary edge duplication) with
worst-case communication cost
`T * (t * ((numScales + 2 * T) * s + (mooreEdgeCap n kSpanner + 1) * (1 + edgePairBits n)))`
(`O~(n + s)` bits) such that for every well-clustered distributed graph `D` with weights in
`(W_max / 2^numScales, W_max]`, positive weighted degrees, `1 ≤ k < n`, `Υ_G(k) ≥ 256 * k^3`,
and any optimal `k`-way partition `S`, `P` outputs a `k`-way partition `A` such that for some
permutation `σ : Equiv.Perm (Fin k)` and every `i : Fin k`,
`vol_G(A (σ i) Δ S i) ≤ 344 * k^3 * Υ_G(k)⁻¹ * vol_G(S i)` with probability at least
`1 - (2 * T * n * exp (-(1 / (6 * T))² * t / (12 * (4 * kSpanner - 2))) + |E(G)| * (1/4)^T)`. -/
theorem thm_clustering_bb {n s t kSpanner numScales T k : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hkS : 1 ≤ kSpanner) (hT : 1 ≤ T) (hk1 : 1 ≤ k) (hk_lt : k < n)
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0)
    {W_max : ℝ} (hW_pos : 0 < W_max) :
    ∃ P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (Fin k → Finset (Fin n)),
      P.cost ≤ T * (t * ((numScales + 2 * T) * s +
        (mooreEdgeCap n kSpanner + 1) * (1 + edgePairBits n))) ∧
      (∀ D : DistributedGraph s (Fin n),
        (∀ u v, D.unionGraph.Adj u v → W_max / (2 : ℝ) ^ numScales < w u v ∧ w u v ≤ W_max) →
        let G := DistributedWeightedGraph.toWeightedGraph ⟨D, w, hw_nn, hw_symm, hw_self⟩
        (∀ v : Fin n, 0 < G.weightedDegree v) →
        ∀ S : Fin k → Finset (Fin n), IsKWayPartition k S →
          partitionConductance G (by omega) S = kWayExpansion G k →
          256 * (k : ℝ) ^ 3 ≤ clusterGapRatio G k (by simpa using hk_lt) →
          ∀ [Fintype D.unionGraph.edgeSet],
            1 - (2 * (T : ℝ) * (n : ℝ) *
                  Real.exp (-((1 / 3 : ℝ) / (2 * (T : ℝ))) ^ 2 * (t : ℝ) /
                    (12 * (4 * (kSpanner : ℝ) - 2))) +
                (D.unionGraph.edgeFinset.card : ℝ) * (1 / 4 : ℝ) ^ T) ≤
              P.probSatisfies D (fun A ↦
                IsKWayPartition k A ∧ ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k,
                  G.volume (symmDiffFinset (A (σ i)) (S i)) ≤
                    344 * (k : ℝ) ^ 3 *
                      (clusterGapRatio G k (by simpa using hk_lt))⁻¹ * G.volume (S i))) := by
  obtain ⟨Pss, hcost, _, hprob⟩ :=
    thm_distributed_bb hs ht hkS hT w hw_nn hw_symm hw_self hW_pos
      (ε := 1 / 3) (by norm_num) (by norm_num)
  refine ⟨Pss.map (spectralClusterAlg k), (Pss.cost_map_le _).trans hcost, ?_⟩
  intro D hrange G hdeg S hS hS_opt hgap _
  rw [Pss.probSatisfies_map]
  refine (hprob D hrange).trans (Pss.probSatisfies_mono D fun H hGH ↦ ?_)
  exact spectralClusterAlg_on_sparsifier hk1 hk_lt hGH hdeg S hS hS_opt hgap

/-- **Theorem 4 (`thm:clustering`, Coordinator Message-Passing Model, `main.tex:397/717`)**:
there exists a view-faithful randomized coordinator message-passing protocol `P` (under arbitrary
edge duplication) with worst-case communication cost
`T * (t * ((2 * (numScales + 2 * T) + 1) * s * (mooreEdgeCap n kSpanner * edgeSlotBits n)))`
(`O~(n * s)` bits) achieving the exact same spectral clustering recovery guarantee as
`thm_clustering_bb`. -/
theorem thm_clustering_mp {n s t kSpanner numScales T k : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hkS : 1 ≤ kSpanner) (hT : 1 ≤ T) (hk1 : 1 ≤ k) (hk_lt : k < n)
    (w : Fin n → Fin n → ℝ) (hw_nn : ∀ u v, 0 ≤ w u v)
    (hw_symm : ∀ u v, w u v = w v u) (hw_self : ∀ v, w v v = 0)
    {W_max : ℝ} (hW_pos : 0 < W_max) :
    ∃ P : RandomizedMessagePassingProtocol s (fun _ ↦ SimpleGraph (Fin n))
        (Fin k → Finset (Fin n)),
      P.cost ≤ T * (t * ((2 * (numScales + 2 * T) + 1) * s *
        (mooreEdgeCap n kSpanner * edgeSlotBits n))) ∧
      (∀ D : DistributedGraph s (Fin n),
        (∀ u v, D.unionGraph.Adj u v → W_max / (2 : ℝ) ^ numScales < w u v ∧ w u v ≤ W_max) →
        let G := DistributedWeightedGraph.toWeightedGraph ⟨D, w, hw_nn, hw_symm, hw_self⟩
        (∀ v : Fin n, 0 < G.weightedDegree v) →
        ∀ S : Fin k → Finset (Fin n), IsKWayPartition k S →
          partitionConductance G (by omega) S = kWayExpansion G k →
          256 * (k : ℝ) ^ 3 ≤ clusterGapRatio G k (by simpa using hk_lt) →
          ∀ [Fintype D.unionGraph.edgeSet],
            1 - (2 * (T : ℝ) * (n : ℝ) *
                  Real.exp (-((1 / 3 : ℝ) / (2 * (T : ℝ))) ^ 2 * (t : ℝ) /
                    (12 * (4 * (kSpanner : ℝ) - 2))) +
                (D.unionGraph.edgeFinset.card : ℝ) * (1 / 4 : ℝ) ^ T) ≤
              P.probSatisfies D (fun A ↦
                IsKWayPartition k A ∧ ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k,
                  G.volume (symmDiffFinset (A (σ i)) (S i)) ≤
                    344 * (k : ℝ) ^ 3 *
                      (clusterGapRatio G k (by simpa using hk_lt))⁻¹ * G.volume (S i))) := by
  obtain ⟨Pss, hcost, _, hprob⟩ :=
    thm_distributed_mp hs ht hkS hT w hw_nn hw_symm hw_self hW_pos
      (ε := 1 / 3) (by norm_num) (by norm_num)
  refine ⟨Pss.map (spectralClusterAlg k), (Pss.cost_map_le _).trans hcost, ?_⟩
  intro D hrange G hdeg S hS hS_opt hgap _
  rw [Pss.probSatisfies_map]
  refine (hprob D hrange).trans (Pss.probSatisfies_mono D fun H hGH ↦ ?_)
  exact spectralClusterAlg_on_sparsifier hk1 hk_lt hGH hdeg S hS hS_opt hgap

end DistributedClustering

end Papers.arxiv_2302_09652
