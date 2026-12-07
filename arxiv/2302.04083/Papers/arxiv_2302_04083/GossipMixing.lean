module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Shi, Li Shen, Kang Wei, Yan Sun, Bo
   Yuan, Xueqian Wang, Dacheng Tao, "Improving the Model Consistency of Decentralized Federated
   Learning", arXiv:2302.04083 (v2), https://arxiv.org/abs/2302.04083. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2302_04083.Assumptions

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Gossip Matrix Spectral Contraction, Consensus Preservation, and Perturbation Drift Bounds

Spectral properties of symmetric gossip matrices, operator-norm contraction of `W ^ t - P`,
preservation of client averages across single and multiple gossip steps, one-step and unrolled
multi-gossip consensus recurrences, and repaired perturbed-gradient variance and SAM perturbation
drift bounds for `arXiv:2302.04083v2` (*Improving the Model Consistency of Decentralized Federated
Learning*).

## Main declarations

* `Papers.arxiv_2302_04083.IsGossipMatrix.eigenvalues₀_zero_eq_one`,
  `Papers.arxiv_2302_04083.IsGossipMatrix.eigenvalues₀_lt_one_of_pos`,
  `Papers.arxiv_2302_04083.IsGossipMatrix.neg_one_lt_eigenvalues₀`,
  `Papers.arxiv_2302_04083.IsGossipMatrix.abs_eigenvalues₀_le_spectralParam`,
  `Papers.arxiv_2302_04083.IsGossipMatrix.exists_modulus_ordered_eigenvalues`: eigenvalue
  bounds, strict consensus gap, and modulus-ordered permutation of eigenvalues of `W`.
* `Papers.arxiv_2302_04083.spectralParam_nonneg`,
  `Papers.arxiv_2302_04083.spectralParam_lt_one`,
  `Papers.arxiv_2302_04083.spectralGap_pos`, `Papers.arxiv_2302_04083.spectralGap_le_one`,
  `Papers.arxiv_2302_04083.spectralGap_mem_Ioc`: spectral parameter and spectral gap bounds.
* `Papers.arxiv_2302_04083.norm_gossipMatrix_pow_sub_completeConsensus_le`: `L²` operator-norm
  contraction `‖W ^ t - P‖ ≤ λ ^ t` for `1 ≤ t`.
* `Papers.arxiv_2302_04083.avgModel_gossipStep`,
  `Papers.arxiv_2302_04083.avgModel_multiGossipIter`,
  `Papers.arxiv_2302_04083.avgModel_dfedSAMMGSTraj_succ`,
  `Papers.arxiv_2302_04083.sum_norm_multiGossipIter_sub_avgModel_sq_le`,
  `Papers.arxiv_2302_04083.sum_norm_multiGossipIter_step_sq_le`,
  `Papers.arxiv_2302_04083.consensus_recurrence_unroll`,
  `Papers.arxiv_2302_04083.consensus_recurrence_le_of_bdd`,
  `Papers.arxiv_2302_04083.consensus_recurrence_sum_le`: consensus preservation, multi-gossip
  contraction, and scalar linear consensus recurrence bounds.
* `Papers.arxiv_2302_04083.perturbed_global_variance_avg_le`,
  `Papers.arxiv_2302_04083.perturbed_global_variance_pointwise_le`,
  `Papers.arxiv_2302_04083.samPerturbation_drift_sq_le`,
  `Papers.arxiv_2302_04083.unnormalized_perturbation_drift_le`: repaired perturbed global
  gradient variance and SAM perturbation drift inequalities.

## Source correspondence

From `main.tex` (`arXiv:2302.04083v2`):

* Unlabelled gossip-matrix definition (`main.tex:341-348`):
  `IsGossipMatrix.eigenvalues₀_zero_eq_one`, `IsGossipMatrix.eigenvalues₀_lt_one_of_pos`,
  `IsGossipMatrix.neg_one_lt_eigenvalues₀`, `IsGossipMatrix.abs_eigenvalues₀_le_spectralParam`,
  `spectralParam_nonneg`, `spectralParam_lt_one`, `spectralGap_pos`, `spectralGap_le_one`,
  `spectralGap_mem_Ioc`, `IsGossipMatrix.exists_modulus_ordered_eigenvalues`.
* Lemma `\label{mi}` (`main.tex:775-782`): `norm_gossipMatrix_pow_sub_completeConsensus_le`.
* Equations `\label{trans}` (`main.tex:877-879`), `\label{trans_MG}` (`main.tex:943-945`),
  `\label{th1-pro}` (`main.tex:1001-1016`), `\label{th1-pro-mg}` (`main.tex:1133-1148`), and
  consensus recursion (`main.tex:868-998`): `gossipMatrix_mul_completeConsensus`,
  `completeConsensus_mul_gossipMatrix`, `avgModel_gossipStep`, `avgModel_multiGossipIter`,
  `avgModel_dfedSAMMGSTraj_succ`, `sum_norm_multiGossipIter_sub_avgModel_sq_le`,
  `sum_norm_multiGossipIter_step_sq_le`, `consensus_recurrence_unroll`,
  `consensus_recurrence_le_of_bdd`, `consensus_recurrence_sum_le`.
* Lemma `\label{lemma:sigmag}` (`main.tex:784-789`): `perturbed_global_variance_avg_le`,
  `perturbed_global_variance_pointwise_le`.
* Lemma `\label{lemma:deltadrift}` (`main.tex:790-796`): `samPerturbation_drift_sq_le`,
  `unnormalized_perturbation_drift_le`.

## Formalization notes

In `arXiv:2302.04083v2`, Lemma `\label{lemma:sigmag}` (`main.tex:787`) omits the client average
`(1 / m) ∑_{i=1}^m` on the left-hand side while assuming only global variance `σ_g^2`; we prove
both the repaired client-averaged bound under `HasBoundedGlobalVariance` and the pointwise bound
under `HasHomogeneityBound`. In Lemma `\label{lemma:deltadrift}` (`main.tex:793`), unit-norm
rescaling in `samPerturbation` can jump by `2 ρ` near zero gradients; we prove the sharp `4 ρ^2`
bound for normalized SAM perturbations together with the unnormalized `ρ • ∇f` drift bound. See
`Papers/arxiv_2302_04083/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04083

open Set
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Eigenvalue characterization and spectral gap of a gossip matrix -/

section GossipSpectrum

namespace IsGossipMatrix

variable {m : ℕ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}

private abbrev cardIdx (m : ℕ) : Fin (Fintype.card (Fin m)) ≃ Fin m :=
  Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))

private theorem dotProduct_eigenvectorBasis_self (hW : IsGossipMatrix G W) (j : Fin m) :
    (hW.isHermitian.eigenvectorBasis j).ofLp ⬝ᵥ
      (hW.isHermitian.eigenvectorBasis j).ofLp = 1 := by
  have h1 := hW.isHermitian.eigenvectorBasis.inner_eq_one j
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1

private theorem eigenvectorBasis_ofLp_ne_zero (hW : IsGossipMatrix G W) (j : Fin m) :
    (hW.isHermitian.eigenvectorBasis j).ofLp ≠ 0 := by
  intro h0
  have hdot := hW.dotProduct_eigenvectorBasis_self j
  rw [h0, zero_dotProduct] at hdot
  exact zero_ne_one hdot

private theorem eigenvalues_le_one (hW : IsGossipMatrix G W) (j : Fin m) :
    hW.isHermitian.eigenvalues j ≤ 1 := by
  let v : Fin m → ℝ := (hW.isHermitian.eigenvectorBasis j).ofLp
  have hnonneg := hW.one_sub_posSemidef.re_dotProduct_nonneg v
  have hmul : (1 - W) *ᵥ v = (1 - hW.isHermitian.eigenvalues j) • v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hW.isHermitian.mulVec_eigenvectorBasis j,
      sub_smul, one_smul]
  rw [star_trivial, hmul, dotProduct_smul, smul_eq_mul,
    hW.dotProduct_eigenvectorBasis_self j, mul_one, RCLike.re_to_real] at hnonneg
  linarith

private theorem neg_one_lt_eigenvalues (hW : IsGossipMatrix G W) (j : Fin m) :
    -1 < hW.isHermitian.eigenvalues j := by
  let v : Fin m → ℝ := (hW.isHermitian.eigenvectorBasis j).ofLp
  have hpos := hW.add_one_posDef.re_dotProduct_pos (hW.eigenvectorBasis_ofLp_ne_zero j)
  have hmul : (W + 1) *ᵥ v = (hW.isHermitian.eigenvalues j + 1) • v := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, hW.isHermitian.mulVec_eigenvectorBasis j,
      add_smul, one_smul]
  rw [star_trivial, hmul, dotProduct_smul, smul_eq_mul,
    hW.dotProduct_eigenvectorBasis_self j, mul_one, RCLike.re_to_real] at hpos
  linarith

private theorem eigenvalues₀_le_one (hW : IsGossipMatrix G W)
    (k : Fin (Fintype.card (Fin m))) :
    hW.isHermitian.eigenvalues₀ k ≤ 1 := by
  rw [← hW.isHermitian.eigenvalues_apply_equivOfCardEq k]
  exact hW.eigenvalues_le_one (cardIdx m k)

/-- Every sorted eigenvalue of a gossip matrix strictly exceeds `-1`. -/
theorem neg_one_lt_eigenvalues₀ (hW : IsGossipMatrix G W)
    (k : Fin (Fintype.card (Fin m))) :
    -1 < hW.isHermitian.eigenvalues₀ k := by
  rw [← hW.isHermitian.eigenvalues_apply_equivOfCardEq k]
  exact hW.neg_one_lt_eigenvalues (cardIdx m k)

/-- For `1 ≤ m`, the largest sorted eigenvalue of a gossip matrix equals `1`. -/
theorem eigenvalues₀_zero_eq_one (hW : IsGossipMatrix G W) (hm : 1 ≤ m) :
    hW.isHermitian.eigenvalues₀ ⟨0, by simp; omega⟩ = 1 := by
  let k₀ : Fin (Fintype.card (Fin m)) := ⟨0, by simp; omega⟩
  refine le_antisymm (hW.eigenvalues₀_le_one k₀) ?_
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (1 : Fin m → ℝ)
  have hu_ne : u ≠ 0 := fun h0 ↦ one_ne_zero (congr_fun (congr_arg WithLp.ofLp h0) ⟨0, hm⟩)
  have hex : ∃ j : Fin m, ⟪hW.isHermitian.eigenvectorBasis j, u⟫ ≠ 0 := by
    by_contra! hall
    exact hu_ne (by rw [← hW.isHermitian.eigenvectorBasis.sum_repr' u]; simp [hall])
  obtain ⟨j, hj⟩ := hex
  have hWu : W.toEuclideanLin u = u :=
    PiLp.ext fun i ↦ by simpa [u] using congr_fun hW.mulVec_one i
  have hinner1 : ⟪W.toEuclideanLin u, hW.isHermitian.eigenvectorBasis j⟫ =
      ⟪u, hW.isHermitian.eigenvectorBasis j⟫ := by rw [hWu]
  have hsymm : W.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hW.isHermitian
  have hinner2 : ⟪W.toEuclideanLin u, hW.isHermitian.eigenvectorBasis j⟫ =
      hW.isHermitian.eigenvalues j * ⟪u, hW.isHermitian.eigenvectorBasis j⟫ := by
    rw [hsymm u (hW.isHermitian.eigenvectorBasis j),
      hW.isHermitian.toEuclideanLin_eigenvectorBasis j,
      ← RCLike.real_smul_eq_coe_smul (K := ℝ), real_inner_smul_right]
  have hj' : ⟪u, hW.isHermitian.eigenvectorBasis j⟫ ≠ 0 := by rwa [real_inner_comm]
  have heig : hW.isHermitian.eigenvalues j = 1 := mul_right_cancel₀ hj' (by linarith)
  let kj : Fin (Fintype.card (Fin m)) := (cardIdx m).symm j
  have hkj : hW.isHermitian.eigenvalues₀ kj = 1 := by
    rw [← hW.isHermitian.eigenvalues_apply_equivOfCardEq kj]
    simpa [cardIdx, kj] using heig
  have hle : k₀ ≤ kj := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
  linarith [hW.isHermitian.eigenvalues₀_antitone hle]

private theorem eigenvectorBasis_const_of_eigenvalue_one (hW : IsGossipMatrix G W)
    {j : Fin m} (hj : hW.isHermitian.eigenvalues j = 1) :
    ∃ c : ℝ, c ≠ 0 ∧ (hW.isHermitian.eigenvectorBasis j).ofLp = fun _ ↦ c := by
  let v : Fin m → ℝ := (hW.isHermitian.eigenvectorBasis j).ofLp
  have hker : (1 - W) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hW.isHermitian.mulVec_eigenvectorBasis j,
      hj, one_smul, sub_self]
  obtain ⟨c, hc⟩ := (hW.sub_one_mulVec_eq_zero_iff v).mp hker
  refine ⟨c, fun hc0 ↦ hW.eigenvectorBasis_ofLp_ne_zero j ?_, hc⟩
  change v = 0
  rw [hc, hc0]
  rfl

/-- Every sorted eigenvalue of a gossip matrix after index `0` is strictly less than `1`. -/
theorem eigenvalues₀_lt_one_of_pos (hW : IsGossipMatrix G W)
    (k : Fin (Fintype.card (Fin m))) (hk : 0 < k.val) :
    hW.isHermitian.eigenvalues₀ k < 1 := by
  have hlt := k.isLt
  simp only [Fintype.card_fin] at hlt
  have hm : 1 ≤ m := by omega
  refine lt_of_le_of_ne (hW.eigenvalues₀_le_one k) fun heq ↦ ?_
  let k₀ : Fin (Fintype.card (Fin m)) := ⟨0, by simp; omega⟩
  have hk0_ne : k₀ ≠ k := fun h ↦ hk.ne (congr_arg Fin.val h)
  have hj_ne : cardIdx m k₀ ≠ cardIdx m k := fun h ↦ hk0_ne ((cardIdx m).injective h)
  have heig0 : hW.isHermitian.eigenvalues (cardIdx m k₀) = 1 := by
    rw [hW.isHermitian.eigenvalues_apply_equivOfCardEq k₀]
    exact hW.eigenvalues₀_zero_eq_one hm
  have heig : hW.isHermitian.eigenvalues (cardIdx m k) = 1 := by
    rw [hW.isHermitian.eigenvalues_apply_equivOfCardEq k]
    exact heq
  obtain ⟨c₀, hc₀, hv₀⟩ := hW.eigenvectorBasis_const_of_eigenvalue_one heig0
  obtain ⟨c, hc, hv⟩ := hW.eigenvectorBasis_const_of_eigenvalue_one heig
  have horth := hW.isHermitian.eigenvectorBasis.inner_eq_zero hj_ne
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hv, hv₀] at horth
  simp only [dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at horth
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hm0 (mul_ne_zero hc hc₀) horth

/-- Every non-leading sorted eigenvalue has modulus at most `spectralParam hW`. -/
theorem abs_eigenvalues₀_le_spectralParam (hW : IsGossipMatrix G W)
    (k : Fin (Fintype.card (Fin m))) (hk : 0 < k.val) :
    |hW.isHermitian.eigenvalues₀ k| ≤ spectralParam hW := by
  have hlt := k.isLt
  simp only [Fintype.card_fin] at hlt
  have hm2 : 2 ≤ m := by omega
  rw [spectralParam_def]
  split_ifs
  let k₁ : Fin (Fintype.card (Fin m)) := ⟨1, by simp; omega⟩
  let km : Fin (Fintype.card (Fin m)) := ⟨m - 1, by simp; omega⟩
  have hk1 : k₁ ≤ k := Fin.le_iff_val_le_val.mpr hk
  have hkm : k ≤ km := Fin.le_iff_val_le_val.mpr (by dsimp [km]; omega)
  have hupper := hW.isHermitian.eigenvalues₀_antitone hk1
  have hlower := hW.isHermitian.eigenvalues₀_antitone hkm
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [neg_abs_le (hW.isHermitian.eigenvalues₀ km),
      le_max_right |hW.isHermitian.eigenvalues₀ k₁| |hW.isHermitian.eigenvalues₀ km|]
  · linarith [le_abs_self (hW.isHermitian.eigenvalues₀ k₁),
      le_max_left |hW.isHermitian.eigenvalues₀ k₁| |hW.isHermitian.eigenvalues₀ km|]

end IsGossipMatrix

section SpectralGapBounds

variable {m : ℕ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}

/-- The gossip spectral parameter `spectralParam hW` is nonnegative. -/
theorem spectralParam_nonneg (hW : IsGossipMatrix G W) : 0 ≤ spectralParam hW := by
  rw [spectralParam_def]
  split_ifs
  · exact le_max_of_le_left (abs_nonneg _)
  · exact le_rfl

/-- The gossip spectral parameter `spectralParam hW` is strictly less than `1`. -/
theorem spectralParam_lt_one (hW : IsGossipMatrix G W) : spectralParam hW < 1 := by
  rw [spectralParam_def]
  split_ifs with hm2
  · refine max_lt (abs_lt.mpr ⟨hW.neg_one_lt_eigenvalues₀ _,
        hW.eigenvalues₀_lt_one_of_pos _ (by simp)⟩)
      (abs_lt.mpr ⟨hW.neg_one_lt_eigenvalues₀ _,
        hW.eigenvalues₀_lt_one_of_pos _ (by simp; omega)⟩)
  · exact zero_lt_one

/-- The spectral gap `1 - spectralParam hW` is strictly positive. -/
theorem spectralGap_pos (hW : IsGossipMatrix G W) : 0 < spectralGap hW := by
  rw [spectralGap_def]; linarith [spectralParam_lt_one hW]

/-- The spectral gap `1 - spectralParam hW` is at most `1`. -/
theorem spectralGap_le_one (hW : IsGossipMatrix G W) : spectralGap hW ≤ 1 := by
  rw [spectralGap_def]; linarith [spectralParam_nonneg hW]

/-- The spectral gap belongs to `Set.Ioc 0 1`. -/
theorem spectralGap_mem_Ioc (hW : IsGossipMatrix G W) : spectralGap hW ∈ Ioc 0 1 :=
  ⟨spectralGap_pos hW, spectralGap_le_one hW⟩

end SpectralGapBounds

namespace IsGossipMatrix

/-- For `2 ≤ m`, the eigenvalues of a gossip matrix admit a modulus-decreasing ordering whose
leading modulus is `1` and whose second modulus equals `spectralParam hW < 1`. -/
theorem exists_modulus_ordered_eigenvalues {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) (hm : 2 ≤ m) :
    ∃ σ : Fin m ≃ Fin (Fintype.card (Fin m)),
      1 = |hW.isHermitian.eigenvalues₀ (σ ⟨0, by omega⟩)| ∧
      |hW.isHermitian.eigenvalues₀ (σ ⟨1, by omega⟩)| < 1 ∧
      Antitone (fun j : Fin m ↦ |hW.isHermitian.eigenvalues₀ (σ j)|) ∧
      spectralParam hW = |hW.isHermitian.eigenvalues₀ (σ ⟨1, by omega⟩)| := by
  let eCard : Fin m ≃ Fin (Fintype.card (Fin m)) := finCongr (Fintype.card_fin m).symm
  let g : Fin m → ℝ := fun i ↦ |hW.isHermitian.eigenvalues₀ (eCard i)|
  let π : Equiv.Perm (Fin m) := Tuple.sortDesc g
  let σ : Fin m ≃ Fin (Fintype.card (Fin m)) := π.trans eCard
  have hg0 : g ⟨0, by omega⟩ = 1 := by
    have h0 := hW.eigenvalues₀_zero_eq_one (by omega)
    simp [g, eCard, h0]
  have hg_lt : ∀ i : Fin m, 0 < i.val → g i < 1 := fun i hi ↦
    abs_lt.mpr ⟨hW.neg_one_lt_eigenvalues₀ (eCard i),
      hW.eigenvalues₀_lt_one_of_pos (eCard i) (by simpa [eCard] using hi)⟩
  have hg_le_one : ∀ i : Fin m, g i ≤ 1 := fun i ↦ by
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, hg0]
    · exact (hg_lt i hipos).le
  have hant : Antitone (g ∘ π) := Tuple.antitone_sortDesc g
  have htop : g (π ⟨0, by omega⟩) = 1 := by
    refine le_antisymm (hg_le_one _) ?_
    let j₀ : Fin m := π.symm ⟨0, by omega⟩
    have hj0 : (⟨0, by omega⟩ : Fin m) ≤ j₀ := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
    simpa [j₀, hg0] using hant hj0
  have hπ0 : π ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    by_contra hne
    exact (hg_lt _ (Nat.pos_of_ne_zero fun hv ↦ hne (Fin.ext hv))).ne htop
  have hπ1_pos : 0 < (π ⟨1, by omega⟩).val := by
    refine Nat.pos_of_ne_zero fun hv ↦ ?_
    have h10 := π.injective ((Fin.ext hv).trans hπ0.symm)
    exact absurd (congr_arg Fin.val h10) (by simp)
  have hsec_lt : g (π ⟨1, by omega⟩) < 1 := hg_lt _ hπ1_pos
  have hsec_le_spec : g (π ⟨1, by omega⟩) ≤ spectralParam hW :=
    hW.abs_eigenvalues₀_le_spectralParam (eCard (π ⟨1, by omega⟩))
      (by simpa [eCard] using hπ1_pos)
  have hle_sec : ∀ i : Fin m, 0 < i.val → g i ≤ g (π ⟨1, by omega⟩) := by
    intro i hi
    let j : Fin m := π.symm i
    have hj_ne : j ≠ ⟨0, by omega⟩ := fun hj0 ↦ by
      have hi0 : i = ⟨0, by omega⟩ := by
        calc i = π j := (π.apply_symm_apply i).symm
          _ = ⟨0, by omega⟩ := by rw [hj0, hπ0]
      exact hi.ne' (congr_arg Fin.val hi0)
    have hj1 : (⟨1, by omega⟩ : Fin m) ≤ j :=
      Fin.le_iff_val_le_val.mpr (Nat.pos_of_ne_zero fun hv ↦ hj_ne (Fin.ext hv))
    simpa [j] using hant hj1
  have hspec_le_sec : spectralParam hW ≤ g (π ⟨1, by omega⟩) := by
    rw [spectralParam_def]
    split_ifs
    refine max_le ?_ ?_
    · have h1 := hle_sec ⟨1, by omega⟩ (by simp)
      have he1 : eCard ⟨1, by omega⟩ = ⟨1, by simp; omega⟩ := Fin.ext (by simp [eCard])
      dsimp only [g] at h1
      rw [he1] at h1
      linarith
    · have hm1 := hle_sec ⟨m - 1, by omega⟩ (by simp; omega)
      have hem1 : eCard ⟨m - 1, by omega⟩ = ⟨m - 1, by simp; omega⟩ := Fin.ext (by simp [eCard])
      dsimp only [g] at hm1
      rw [hem1] at hm1
      linarith
  exact ⟨σ, htop.symm, hsec_lt, hant, le_antisymm hspec_le_sec hsec_le_spec⟩

end IsGossipMatrix

end GossipSpectrum

/-! ### 2. Gossip matrix power contraction in `L²` operator norm -/

section PowerContraction

/-- Right-multiplying a gossip matrix by `Matrix.completeConsensus (Fin m)` yields
`Matrix.completeConsensus (Fin m)`. -/
theorem gossipMatrix_mul_completeConsensus {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) :
    W * Matrix.completeConsensus (Fin m) = Matrix.completeConsensus (Fin m) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.completeConsensus_apply, ← Finset.sum_mul]
  have hrow : ∑ k : Fin m, W i k = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun hW.mulVec_one i
  rw [hrow, one_mul]

/-- Left-multiplying a gossip matrix by `Matrix.completeConsensus (Fin m)` yields
`Matrix.completeConsensus (Fin m)`. -/
theorem completeConsensus_mul_gossipMatrix {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) :
    Matrix.completeConsensus (Fin m) * W = Matrix.completeConsensus (Fin m) := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, hW.isSymm.eq,
    Matrix.transpose_completeConsensus]
  exact gossipMatrix_mul_completeConsensus hW

private theorem gossipMatrix_pow_mul_completeConsensus {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) (t : ℕ) :
    W ^ t * Matrix.completeConsensus (Fin m) = Matrix.completeConsensus (Fin m) := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, mul_assoc, gossipMatrix_mul_completeConsensus hW, ih]

private theorem gossipMatrix_sub_completeConsensus_pow {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) {t : ℕ} (ht : 1 ≤ t) :
    (W - Matrix.completeConsensus (Fin m)) ^ t = W ^ t - Matrix.completeConsensus (Fin m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, sub_mul, mul_sub, mul_sub, ← pow_succ,
      gossipMatrix_pow_mul_completeConsensus hW, completeConsensus_mul_gossipMatrix hW,
      Matrix.completeConsensus_mul_self]
    abel

private theorem norm_gossipMatrix_sub_completeConsensus_le {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) :
    ‖W - Matrix.completeConsensus (Fin m)‖ ≤ spectralParam hW := by
  let P : Matrix (Fin m) (Fin m) ℝ := Matrix.completeConsensus (Fin m)
  let T := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (W - P)
  rw [Matrix.cstar_norm_def]
  refine T.opNorm_le_bound (spectralParam_nonneg hW) fun x ↦ ?_
  by_cases hm2 : 2 ≤ m
  · let idx : Fin (Fintype.card (Fin m)) ≃ Fin m :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
    let b : OrthonormalBasis (Fin (Fintype.card (Fin m))) ℝ (EuclideanSpace ℝ (Fin m)) :=
      hW.isHermitian.eigenvectorBasis.reindex idx.symm
    let μ : Fin (Fintype.card (Fin m)) → ℝ :=
      fun k ↦ if k.val = 0 then 0 else hW.isHermitian.eigenvalues₀ k
    let k₀ : Fin (Fintype.card (Fin m)) := ⟨0, by simp; omega⟩
    have heig0 : hW.isHermitian.eigenvalues (idx k₀) = 1 := by
      rw [hW.isHermitian.eigenvalues_apply_equivOfCardEq k₀]
      exact hW.eigenvalues₀_zero_eq_one (by omega)
    obtain ⟨c₀, hc₀, hv₀⟩ := hW.eigenvectorBasis_const_of_eigenvalue_one heig0
    have hbk0 : (b k₀).ofLp = fun _ ↦ c₀ := by simpa [b] using hv₀
    have hTb : ∀ k : Fin (Fintype.card (Fin m)), T (b k) = μ k • b k := by
      intro k
      have hbk : b k = hW.isHermitian.eigenvectorBasis (idx k) := by simp [b]
      have hWb : Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) W (b k) =
          hW.isHermitian.eigenvalues₀ k • b k := by
        rw [hbk]
        change W.toEuclideanLin (hW.isHermitian.eigenvectorBasis (idx k)) = _
        rw [hW.isHermitian.toEuclideanLin_eigenvectorBasis (idx k),
          hW.isHermitian.eigenvalues_apply_equivOfCardEq k,
          ← RCLike.real_smul_eq_coe_smul (K := ℝ)]
      have hT_sub : T (b k) = Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) W (b k) -
          Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) P (b k) := by simp [T, map_sub]
      rw [hT_sub, hWb]
      rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
      · have hk_eq : k = k₀ := Fin.ext hk0
        subst hk_eq
        have hPb : Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) P (b k₀) = b k₀ := by
          apply PiLp.ext fun i ↦ ?_
          have hsmul : (b k₀).ofLp = c₀ • (1 : Fin m → ℝ) := by rw [hbk0]; ext; simp
          have h1 : (P *ᵥ (b k₀).ofLp) i = (b k₀).ofLp i := by
            rw [hsmul, Matrix.mulVec_smul, Matrix.completeConsensus_mulVec_one]
          simpa using h1
        rw [hPb, hW.eigenvalues₀_zero_eq_one (by omega), one_smul, sub_self]
        simp [μ, k₀]
      · have hk_ne : k₀ ≠ k := fun h ↦ hkpos.ne (congr_arg Fin.val h)
        have horth := b.inner_eq_zero hk_ne
        have hsum0 : ∑ i : Fin m, (b k).ofLp i = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hbk0] at horth
          simp only [dotProduct, ← Finset.sum_mul] at horth
          exact (mul_eq_zero.mp horth).resolve_right hc₀
        have hPb : Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) P (b k) = 0 := by
          apply PiLp.ext fun i ↦ ?_
          have h0 := congr_fun ((Matrix.completeConsensus_mulVec_eq_zero_iff (b k).ofLp).mpr
            hsum0) i
          simpa using h0
        rw [hPb, sub_zero]
        simp [μ, hkpos.ne']
    have hμ_le : ∀ k : Fin (Fintype.card (Fin m)), |μ k| ≤ spectralParam hW := fun k ↦ by
      rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
      · simp [μ, hk0, spectralParam_nonneg hW]
      · simpa [μ, hkpos.ne'] using hW.abs_eigenvalues₀_le_spectralParam k hkpos
    let coeff : EuclideanSpace ℝ (Fin (Fintype.card (Fin m))) :=
      WithLp.toLp 2 (fun k ↦ ⟪b k, x⟫ * μ k)
    have hTx : T x = b.repr.symm coeff := by
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum, ← b.sum_repr_symm coeff]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, hTb k, smul_smul]
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (spectralParam_nonneg hW) (norm_nonneg _))).mp ?_
    rw [hTx, b.repr.symm.norm_map, EuclideanSpace.norm_sq_eq]
    calc ∑ k : Fin (Fintype.card (Fin m)), ‖coeff.ofLp k‖ ^ 2
        = ∑ k : Fin (Fintype.card (Fin m)), ⟪b k, x⟫ ^ 2 * |μ k| ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by
            simp only [coeff, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
      _ ≤ ∑ k : Fin (Fintype.card (Fin m)), ⟪b k, x⟫ ^ 2 * spectralParam hW ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (hμ_le k) 2) (sq_nonneg _)
      _ = (spectralParam hW * ‖x‖) ^ 2 := by
          rw [← Finset.sum_mul, b.sum_sq_inner_right x]
          ring
  · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · rw [Subsingleton.elim x 0]
      simp
    · have hWP : W - P = 0 := by
        ext i j
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        subst hi; subst hj
        have h1 := congr_fun hW.mulVec_one 0
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.one_apply, mul_one] at h1
        simp [P, h1]
      have hT0 : T = 0 := by
        change Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) (W - P) = 0
        rw [hWP, map_zero]
      rw [hT0, zero_apply, norm_zero]
      exact mul_nonneg (spectralParam_nonneg hW) (norm_nonneg x)

/-- For every `1 ≤ t`, the `L²` operator norm of `W ^ t - Matrix.completeConsensus (Fin m)` is at
most `spectralParam hW ^ t`. -/
theorem norm_gossipMatrix_pow_sub_completeConsensus_le {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) {t : ℕ} (ht : 1 ≤ t) :
    ‖W ^ t - Matrix.completeConsensus (Fin m)‖ ≤ spectralParam hW ^ t := by
  rw [← gossipMatrix_sub_completeConsensus_pow hW ht]
  calc ‖(W - Matrix.completeConsensus (Fin m)) ^ t‖
      ≤ ‖W - Matrix.completeConsensus (Fin m)‖ ^ t := norm_pow_le' _ (by omega)
    _ ≤ spectralParam hW ^ t :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_gossipMatrix_sub_completeConsensus_le hW) t

end PowerContraction

/-! ### 3. Consensus preservation, multi-gossip contraction, and linear recurrences -/

section ConsensusAndRecurrence

variable {m d : ℕ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}

/-- A single gossip averaging step preserves the client-averaged model vector. -/
theorem avgModel_gossipStep (hW : IsGossipMatrix G W) (z : Fin m → EuclideanSpace ℝ (Fin d)) :
    avgModel (gossipStep W z) = avgModel z := by
  rw [avgModel_def, avgModel_def]
  congr 1
  simp_rw [gossipStep_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_smul]
  have hcol : ∑ i : Fin m, W i l = 1 := by
    simpa [Matrix.mulVec, dotProduct, hW.isSymm.apply] using congr_fun hW.mulVec_one l
  rw [hcol, one_smul]

/-- `Q` gossip averaging steps preserve the client-averaged model vector. -/
theorem avgModel_multiGossipIter (hW : IsGossipMatrix G W)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (Q : ℕ) :
    avgModel (multiGossipIter W z Q) = avgModel z := by
  induction Q with
  | zero => rw [multiGossipIter_zero]
  | succ Q ih => rw [multiGossipIter_succ, avgModel_gossipStep hW, ih]

/-- At each communication round of `DFedSAM-MGS`, the post-gossip client average equals the
pre-gossip client average of `localSAMOut`. -/
theorem avgModel_dfedSAMMGSTraj_succ {Ξ : Type*} (hW : IsGossipMatrix G W)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (s : ℕ → ℕ → Fin m → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    avgModel (dfedSAMMGSTraj W F η ρ K Q s x₀ (t + 1)) =
      avgModel (localSAMOut F η ρ K s (dfedSAMMGSTraj W F η ρ K Q s x₀ t) t) := by
  rw [dfedSAMMGSTraj_succ, avgModel_multiGossipIter hW]

private theorem multiGossipIter_sub_avgModel_eq_sum_sub (hW : IsGossipMatrix G W)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d))
    (Q : ℕ) (i : Fin m) :
    multiGossipIter W z Q i - avgModel z =
      ∑ l : Fin m, (W ^ Q - Matrix.completeConsensus (Fin m)) i l • (z l - v) := by
  have hpow_ds : W ^ Q ∈ doublyStochastic ℝ (Fin m) :=
    (doublyStochastic ℝ (Fin m)).pow_mem hW.mem_doublyStochastic Q
  have hrowW : ∑ l : Fin m, (W ^ Q) i l = 1 := by
    have h1 := (_root_.mem_doublyStochastic.mp hpow_ds).2.1
    simpa [Matrix.mulVec, dotProduct] using congr_fun h1 i
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := i.isLt; omega)
  have hrowP : ∑ l : Fin m, Matrix.completeConsensus (Fin m) i l = 1 := by
    simp [Matrix.completeConsensus_apply, Finset.sum_const, hm_ne]
  have hrow0 : ∑ l : Fin m, (W ^ Q - Matrix.completeConsensus (Fin m)) i l = 0 := by
    simp_rw [Matrix.sub_apply]
    rw [Finset.sum_sub_distrib, hrowW, hrowP, sub_self]
  have havg : avgModel z = ∑ l : Fin m, Matrix.completeConsensus (Fin m) i l • z l := by
    rw [avgModel_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [Matrix.completeConsensus_apply]
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hrow0, zero_smul, sub_zero,
    multiGossipIter_eq_pow_sum, havg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.sub_apply, sub_smul]

private theorem sum_norm_matrix_smul_sq_le (M : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin m, ‖∑ l : Fin m, M i l • u l‖ ^ 2 ≤
      ‖M‖ ^ 2 * ∑ l : Fin m, ‖u l‖ ^ 2 := by
  let uCoord (r : Fin d) : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun l : Fin m ↦ (u l).ofLp r)
  have hlhs : ∑ i : Fin m, ‖∑ l : Fin m, M i l • u l‖ ^ 2 =
      ∑ r : Fin d, ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M (uCoord r)‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp [uCoord, Matrix.mulVec, dotProduct]
  have hrhs : ∑ l : Fin m, ‖u l‖ ^ 2 = ∑ r : Fin d, ‖uCoord r‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm]
  rw [hlhs, hrhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hop : ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M (uCoord r)‖ ≤
      ‖M‖ * ‖uCoord r‖ := by
    simpa [Matrix.cstar_norm_def] using
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M).le_opNorm (uCoord r)
  calc ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M (uCoord r)‖ ^ 2
      ≤ (‖M‖ * ‖uCoord r‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = ‖M‖ ^ 2 * ‖uCoord r‖ ^ 2 := mul_pow _ _ 2

/-- `Q ≥ 1` gossip steps contract the squared consensus error across clients by
`(spectralParam hW ^ Q) ^ 2`. -/
theorem sum_norm_multiGossipIter_sub_avgModel_sq_le (hW : IsGossipMatrix G W) {Q : ℕ}
    (hQ : 1 ≤ Q) (z : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin m, ‖multiGossipIter W z Q i - avgModel z‖ ^ 2 ≤
      (spectralParam hW ^ Q) ^ 2 * ∑ i : Fin m, ‖z i - avgModel z‖ ^ 2 := by
  simp_rw [multiGossipIter_sub_avgModel_eq_sum_sub hW z (avgModel z) Q]
  calc ∑ i : Fin m,
        ‖∑ l : Fin m, (W ^ Q - Matrix.completeConsensus (Fin m)) i l • (z l - avgModel z)‖ ^ 2
      ≤ ‖W ^ Q - Matrix.completeConsensus (Fin m)‖ ^ 2 *
          ∑ i : Fin m, ‖z i - avgModel z‖ ^ 2 :=
        sum_norm_matrix_smul_sq_le _ _
    _ ≤ (spectralParam hW ^ Q) ^ 2 * ∑ i : Fin m, ‖z i - avgModel z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _)
            (norm_gossipMatrix_pow_sub_completeConsensus_le hW hQ) 2)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- One-round multi-gossip consensus contraction decomposing `z = x + (z - x)` with contraction
factor `q = spectralParam hW ^ Q ∈ [0, 1)`. -/
theorem sum_norm_multiGossipIter_step_sq_le (hW : IsGossipMatrix G W) {Q : ℕ} (hQ : 1 ≤ Q)
    (x z : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin m, ‖multiGossipIter W z Q i - avgModel (multiGossipIter W z Q)‖ ^ 2 ≤
      spectralParam hW ^ Q * (∑ i : Fin m, ‖x i - avgModel x‖ ^ 2) +
        (spectralParam hW ^ Q) ^ 2 / (1 - spectralParam hW ^ Q) *
          (∑ i : Fin m, ‖z i - x i‖ ^ 2) := by
  let q : ℝ := spectralParam hW ^ Q
  have hq0 : 0 ≤ q := pow_nonneg (spectralParam_nonneg hW) Q
  have hq1 : q < 1 := pow_lt_one₀ (spectralParam_nonneg hW) (spectralParam_lt_one hW) (by omega)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [avgModel_multiGossipIter hW z Q]
  simp_rw [multiGossipIter_sub_avgModel_eq_sum_sub hW z (avgModel x) Q]
  have hstep1 : ∑ i : Fin m,
        ‖∑ l : Fin m, (W ^ Q - Matrix.completeConsensus (Fin m)) i l • (z l - avgModel x)‖ ^ 2 ≤
      q ^ 2 * ∑ i : Fin m, ‖(x i - avgModel x) + (z i - x i)‖ ^ 2 := by
    simp_rw [show ∀ l : Fin m, z l - avgModel x = (x l - avgModel x) + (z l - x l) from
      fun _ ↦ by abel]
    exact (sum_norm_matrix_smul_sq_le _ _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _)
        (norm_gossipMatrix_pow_sub_completeConsensus_le hW hQ) 2)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hpoint : ∀ i : Fin m,
      q ^ 2 * ‖(x i - avgModel x) + (z i - x i)‖ ^ 2 ≤
        q * ‖x i - avgModel x‖ ^ 2 + q ^ 2 / (1 - q) * ‖z i - x i‖ ^ 2 := by
    intro i
    let u := x i - avgModel x
    let v := z i - x i
    have hsub : ‖(1 - q) • u - q • v‖ ^ 2 =
        (1 - q) ^ 2 * ‖u‖ ^ 2 - 2 * ((1 - q) * q * ⟪u, v⟫) + q ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        real_inner_smul_left, real_inner_smul_right]
      simp only [mul_pow, sq_abs]
      ring
    have hquad : (1 - q) * q * ‖u + v‖ ^ 2 ≤ (1 - q) * ‖u‖ ^ 2 + q * ‖v‖ ^ 2 := by
      nlinarith [sq_nonneg ‖(1 - q) • u - q • v‖, hsub, norm_add_sq_real u v]
    have hmul := mul_le_mul_of_nonneg_left hquad (div_nonneg hq0 h1q.le)
    have h1q_ne : 1 - q ≠ 0 := h1q.ne'
    have hl : q / (1 - q) * ((1 - q) * q * ‖u + v‖ ^ 2) = q ^ 2 * ‖u + v‖ ^ 2 := by
      field_simp [h1q_ne]
    have hr : q / (1 - q) * ((1 - q) * ‖u‖ ^ 2 + q * ‖v‖ ^ 2) =
        q * ‖u‖ ^ 2 + q ^ 2 / (1 - q) * ‖v‖ ^ 2 := by
      field_simp [h1q_ne]
    linarith
  calc ∑ i : Fin m,
        ‖∑ l : Fin m, (W ^ Q - Matrix.completeConsensus (Fin m)) i l • (z l - avgModel x)‖ ^ 2
      ≤ q ^ 2 * ∑ i : Fin m, ‖(x i - avgModel x) + (z i - x i)‖ ^ 2 := hstep1
    _ = ∑ i : Fin m, q ^ 2 * ‖(x i - avgModel x) + (z i - x i)‖ ^ 2 := Finset.mul_sum ..
    _ ≤ ∑ i : Fin m, (q * ‖x i - avgModel x‖ ^ 2 + q ^ 2 / (1 - q) * ‖z i - x i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hpoint i
    _ = q * (∑ i : Fin m, ‖x i - avgModel x‖ ^ 2) +
          q ^ 2 / (1 - q) * (∑ i : Fin m, ‖z i - x i‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Explicit unrolling of the scalar consensus recurrence
`A (t + 1) ≤ q * A t + q ^ 2 / (1 - q) * B t` starting from `A 0 = 0`. -/
theorem consensus_recurrence_unroll {A B : ℕ → ℝ} {q : ℝ} (hq0 : 0 ≤ q)
    (hA0 : A 0 = 0) (hrec : ∀ t : ℕ, A (t + 1) ≤ q * A t + q ^ 2 / (1 - q) * B t)
    (t : ℕ) :
    A t ≤ q ^ 2 / (1 - q) * ∑ j ∈ Finset.range t, q ^ (t - 1 - j) * B j := by
  induction t with
  | zero => simp [hA0]
  | succ t ih =>
    calc A (t + 1)
        ≤ q * A t + q ^ 2 / (1 - q) * B t := hrec t
      _ ≤ q * (q ^ 2 / (1 - q) * ∑ j ∈ Finset.range t, q ^ (t - 1 - j) * B j) +
            q ^ 2 / (1 - q) * B t := by gcongr
      _ = q ^ 2 / (1 - q) *
            ((∑ j ∈ Finset.range t, q * (q ^ (t - 1 - j) * B j)) + q ^ 0 * B t) := by
          rw [← Finset.mul_sum]
          ring
      _ = q ^ 2 / (1 - q) * ∑ j ∈ Finset.range (t + 1), q ^ (t - j) * B j := by
          rw [Finset.sum_range_succ, Nat.sub_self]
          congr 2
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjt : j < t := Finset.mem_range.mp hj
          rw [show t - j = t - 1 - j + 1 by omega, pow_succ']
          ring

/-- Uniform upper bound `A t ≤ q ^ 2 / (1 - q) ^ 2 * C` when `B j ≤ C` for all `j < t`. -/
theorem consensus_recurrence_le_of_bdd {A B : ℕ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hA0 : A 0 = 0) (hrec : ∀ t : ℕ, A (t + 1) ≤ q * A t + q ^ 2 / (1 - q) * B t)
    (t : ℕ) {C : ℝ} (hC : 0 ≤ C) (hB : ∀ j < t, B j ≤ C) :
    A t ≤ q ^ 2 / (1 - q) ^ 2 * C := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hrefl : ∑ j ∈ Finset.range t, q ^ (t - 1 - j) = ∑ j ∈ Finset.range t, q ^ j :=
    Finset.sum_range_reflect (fun k ↦ q ^ k) t
  have hgeom : (1 - q) * ∑ j ∈ Finset.range t, q ^ j = 1 - q ^ t := by
    linarith [geom_sum_mul_neg q t]
  calc A t
      ≤ q ^ 2 / (1 - q) * ∑ j ∈ Finset.range t, q ^ (t - 1 - j) * B j :=
        consensus_recurrence_unroll hq0 hA0 hrec t
    _ ≤ q ^ 2 / (1 - q) * ∑ j ∈ Finset.range t, q ^ (t - 1 - j) * C :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hB j (Finset.mem_range.mp hj)) (pow_nonneg hq0 _))
          (div_nonneg (sq_nonneg q) h1q.le)
    _ = q ^ 2 / (1 - q) * (∑ j ∈ Finset.range t, q ^ j) * C := by
        rw [← Finset.sum_mul, hrefl, mul_assoc]
    _ ≤ q ^ 2 / (1 - q) * (1 / (1 - q)) * C := by
        have hgeom_le : ∑ j ∈ Finset.range t, q ^ j ≤ 1 / (1 - q) := by
          rw [le_div_iff₀ h1q, mul_comm, hgeom]
          linarith [pow_nonneg hq0 t]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgeom_le (div_nonneg (sq_nonneg q) h1q.le)) hC
    _ = q ^ 2 / (1 - q) ^ 2 * C := by rw [div_mul_div_comm, mul_one, ← sq]

/-- Horizon-sum bound `∑_{t < T} A t ≤ q ^ 2 / (1 - q) ^ 2 * ∑_{t < T} B t` for the linear
consensus recurrence. -/
theorem consensus_recurrence_sum_le {A B : ℕ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hA0 : A 0 = 0) (hA : ∀ t : ℕ, 0 ≤ A t) (hB : ∀ t : ℕ, 0 ≤ B t)
    (hrec : ∀ t : ℕ, A (t + 1) ≤ q * A t + q ^ 2 / (1 - q) * B t) (T : ℕ) :
    ∑ t ∈ Finset.range T, A t ≤ q ^ 2 / (1 - q) ^ 2 * ∑ t ∈ Finset.range T, B t := by
  rcases T with _ | n
  · simp
  · have h1q : 0 < 1 - q := sub_pos.mpr hq1
    let SA : ℝ := ∑ t ∈ Finset.range (n + 1), A t
    let SB : ℝ := ∑ t ∈ Finset.range (n + 1), B t
    have hstep : SA ≤ q * (∑ t ∈ Finset.range n, A t) +
        q ^ 2 / (1 - q) * (∑ t ∈ Finset.range n, B t) := by
      calc SA = (∑ t ∈ Finset.range n, A (t + 1)) + A 0 := Finset.sum_range_succ' A n
        _ = ∑ t ∈ Finset.range n, A (t + 1) := by rw [hA0, add_zero]
        _ ≤ ∑ t ∈ Finset.range n, (q * A t + q ^ 2 / (1 - q) * B t) :=
            Finset.sum_le_sum fun t _ ↦ hrec t
        _ = q * (∑ t ∈ Finset.range n, A t) +
              q ^ 2 / (1 - q) * (∑ t ∈ Finset.range n, B t) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hAn : ∑ t ∈ Finset.range n, A t ≤ SA := by
      rw [show SA = (∑ t ∈ Finset.range n, A t) + A n from Finset.sum_range_succ A n]
      linarith [hA n]
    have hBn : ∑ t ∈ Finset.range n, B t ≤ SB := by
      rw [show SB = (∑ t ∈ Finset.range n, B t) + B n from Finset.sum_range_succ B n]
      linarith [hB n]
    have hself : SA ≤ q * SA + q ^ 2 / (1 - q) * SB := by
      linarith [mul_le_mul_of_nonneg_left hAn hq0,
        mul_le_mul_of_nonneg_left hBn (div_nonneg (sq_nonneg q) h1q.le)]
    have hsub : (1 - q) * SA ≤ q ^ 2 / (1 - q) * SB := by linarith
    have hdiv := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr h1q.le)
    have hl : (1 - q)⁻¹ * ((1 - q) * SA) = SA := inv_mul_cancel_left₀ h1q.ne' SA
    have hr : (1 - q)⁻¹ * (q ^ 2 / (1 - q) * SB) = q ^ 2 / (1 - q) ^ 2 * SB := by
      rw [div_eq_mul_inv, div_eq_mul_inv, sq (1 - q), mul_inv_rev]
      ring
    linarith

end ConsensusAndRecurrence

/-! ### 4. Perturbed global gradient variance and SAM perturbation drift bounds -/

section PerturbationDrift

private theorem norm_add_sq_le_two {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  linarith [sq_nonneg ‖a - b‖, norm_add_sq_real a b, norm_sub_sq_real a b]

private theorem norm_add_three_sq_le {d : ℕ} (a b c : EuclideanSpace ℝ (Fin d)) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have habc : ‖a + b + c‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * ⟪a, b⟫ + 2 * ⟪a, c⟫ + 2 * ⟪b, c⟫ := by
    rw [norm_add_sq_real (a + b) c, norm_add_sq_real a b, inner_add_left]
    ring
  linarith [sq_nonneg ‖a - b‖, sq_nonneg ‖b - c‖, sq_nonneg ‖c - a‖,
    norm_sub_sq_real a b, norm_sub_sq_real b c, norm_sub_sq_real c a, habc, real_inner_comm a c]

private theorem norm_grad_shift_sq_le {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ} {L ρ : ℝ}
    (hg : TauCeti.HasLipschitzGrad L g (gradient g)) (hρ : 0 ≤ ρ)
    (x δ : EuclideanSpace ℝ (Fin d)) (hδ : ‖δ‖ ≤ ρ) :
    ‖gradient g (x + δ) - gradient g x‖ ^ 2 ≤ L ^ 2 * ρ ^ 2 := by
  have hlip : ‖gradient g (x + δ) - gradient g x‖ ≤ L * ρ := by
    calc ‖gradient g (x + δ) - gradient g x‖
        ≤ L * ‖(x + δ) - x‖ := hg.lipschitz (x + δ) x
      _ = L * ‖δ‖ := by rw [add_sub_cancel_left]
      _ ≤ L * ρ := mul_le_mul_of_nonneg_left hδ hg.nonneg
  calc ‖gradient g (x + δ) - gradient g x‖ ^ 2
      ≤ (L * ρ) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hg.nonneg hρ)).mpr hlip
    _ = L ^ 2 * ρ ^ 2 := mul_pow L ρ 2

/-- Client-averaged bound on perturbed local-vs-global gradient differences under `L`-smoothness
and bounded global gradient variance `σ_g`. -/
theorem perturbed_global_variance_avg_le {m d : ℕ} (hm : 0 < m)
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L σ_g ρ : ℝ}
    (hf : IsLipschitzSmooth f L) (hg : HasBoundedGlobalVariance f σ_g) (hρ : 0 ≤ ρ)
    (δ_i : Fin m → EuclideanSpace ℝ (Fin d)) (hδ_i : ∀ i : Fin m, ‖δ_i i‖ ≤ ρ)
    (δ : EuclideanSpace ℝ (Fin d)) (hδ : ‖δ‖ ≤ ρ) (x : EuclideanSpace ℝ (Fin d)) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) (x + δ_i i) - gradient (avgFun f) (x + δ)‖ ^ 2 ≤
      3 * σ_g ^ 2 + 6 * L ^ 2 * ρ ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  obtain ⟨_, hg_var⟩ := hasBoundedGlobalVariance_iff.mp hg
  have hc : ‖gradient (avgFun f) x - gradient (avgFun f) (x + δ)‖ ^ 2 ≤ L ^ 2 * ρ ^ 2 := by
    rw [norm_sub_rev]
    exact norm_grad_shift_sq_le hf.avgFun_hasLipschitzGrad hρ x δ hδ
  have hterm : ∀ i : Fin m,
      ‖gradient (f i) (x + δ_i i) - gradient (avgFun f) (x + δ)‖ ^ 2 ≤
        3 * ‖gradient (f i) x - gradient (avgFun f) x‖ ^ 2 + 6 * L ^ 2 * ρ ^ 2 := by
    intro i
    have ha := norm_grad_shift_sq_le (hf.hasLipschitzGrad i) hρ x (δ_i i) (hδ_i i)
    rw [show gradient (f i) (x + δ_i i) - gradient (avgFun f) (x + δ) =
        (gradient (f i) (x + δ_i i) - gradient (f i) x) +
          (gradient (f i) x - gradient (avgFun f) x) +
          (gradient (avgFun f) x - gradient (avgFun f) (x + δ)) by abel]
    linarith [norm_add_three_sq_le
      (gradient (f i) (x + δ_i i) - gradient (f i) x)
      (gradient (f i) x - gradient (avgFun f) x)
      (gradient (avgFun f) x - gradient (avgFun f) (x + δ)), ha, hc]
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) (x + δ_i i) - gradient (avgFun f) (x + δ)‖ ^ 2
      ≤ (m : ℝ)⁻¹ * ∑ i : Fin m,
          (3 * ‖gradient (f i) x - gradient (avgFun f) x‖ ^ 2 + 6 * L ^ 2 * ρ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
          (inv_nonneg.mpr (Nat.cast_nonneg m))
    _ = 3 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (f i) x - gradient (avgFun f) x‖ ^ 2) +
          (m : ℝ)⁻¹ * ∑ _i : Fin m, (6 * L ^ 2 * ρ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    _ ≤ 3 * σ_g ^ 2 + 6 * L ^ 2 * ρ ^ 2 := by
        have hconst : (m : ℝ)⁻¹ * ∑ _i : Fin m, (6 * L ^ 2 * ρ ^ 2) = 6 * L ^ 2 * ρ ^ 2 := by
          simp [Finset.sum_const, hm0]
        linarith [hg_var x, hconst]

/-- Pointwise bound on perturbed local-vs-global gradient differences under `L`-smoothness and
uniform gradient homogeneity bound `β`. -/
theorem perturbed_global_variance_pointwise_le {m d : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L β ρ : ℝ}
    (hf : IsLipschitzSmooth f L) (hβ : HasHomogeneityBound f β) (hρ : 0 ≤ ρ)
    (i : Fin m) (x δ_i δ : EuclideanSpace ℝ (Fin d))
    (hδ_i : ‖δ_i‖ ≤ ρ) (hδ : ‖δ‖ ≤ ρ) :
    ‖gradient (f i) (x + δ_i) - gradient (avgFun f) (x + δ)‖ ^ 2 ≤
      3 * β ^ 2 + 6 * L ^ 2 * ρ ^ 2 := by
  obtain ⟨_, hβ_bound⟩ := hasHomogeneityBound_iff.mp hβ
  have ha := norm_grad_shift_sq_le (hf.hasLipschitzGrad i) hρ x δ_i hδ_i
  have hb : ‖gradient (f i) x - gradient (avgFun f) x‖ ^ 2 ≤ β ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hβ_bound i x) 2
  have hc : ‖gradient (avgFun f) x - gradient (avgFun f) (x + δ)‖ ^ 2 ≤ L ^ 2 * ρ ^ 2 := by
    rw [norm_sub_rev]
    exact norm_grad_shift_sq_le hf.avgFun_hasLipschitzGrad hρ x δ hδ
  rw [show gradient (f i) (x + δ_i) - gradient (avgFun f) (x + δ) =
      (gradient (f i) (x + δ_i) - gradient (f i) x) +
        (gradient (f i) x - gradient (avgFun f) x) +
        (gradient (avgFun f) x - gradient (avgFun f) (x + δ)) by abel]
  linarith [norm_add_three_sq_le
    (gradient (f i) (x + δ_i) - gradient (f i) x)
    (gradient (f i) x - gradient (avgFun f) x)
    (gradient (avgFun f) x - gradient (avgFun f) (x + δ)), ha, hb, hc]

/-- For `0 ≤ ρ`, the squared Euclidean distance between any two normalized SAM perturbations is at
most `4 * ρ ^ 2`. -/
theorem samPerturbation_drift_sq_le {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (g₁ g₂ : EuclideanSpace ℝ (Fin d)) :
    ‖samPerturbation ρ g₁ - samPerturbation ρ g₂‖ ^ 2 ≤ 4 * ρ ^ 2 := by
  have htri : ‖samPerturbation ρ g₁ - samPerturbation ρ g₂‖ ≤ 2 * ρ := by
    calc ‖samPerturbation ρ g₁ - samPerturbation ρ g₂‖
        ≤ ‖samPerturbation ρ g₁‖ + ‖samPerturbation ρ g₂‖ := norm_sub_le _ _
      _ ≤ ρ + ρ := add_le_add (norm_samPerturbation_le hρ g₁) (norm_samPerturbation_le hρ g₂)
      _ = 2 * ρ := by ring
  calc ‖samPerturbation ρ g₁ - samPerturbation ρ g₂‖ ^ 2
      ≤ (2 * ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ = 4 * ρ ^ 2 := by ring

/-- Client-averaged drift bound for unnormalized gradient perturbations `ρ • ∇ f_i(y_i)` relative
to `ρ • ∇ f(x_i)` under `L`-smoothness and homogeneity bound `β`. -/
theorem unnormalized_perturbation_drift_le {m d : ℕ} (hm : 0 < m)
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L β : ℝ}
    (hf : IsLipschitzSmooth f L) (hβ : HasHomogeneityBound f β) (ρ : ℝ)
    (x y : Fin m → EuclideanSpace ℝ (Fin d)) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, ‖ρ • gradient (f i) (y i) - ρ • gradient (avgFun f) (x i)‖ ^ 2 ≤
      2 * ρ ^ 2 * β ^ 2 +
        2 * ρ ^ 2 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖y i - x i‖ ^ 2) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  obtain ⟨_, _, hLip⟩ := isLipschitzSmooth_iff.mp hf
  obtain ⟨_, hβ_bound⟩ := hasHomogeneityBound_iff.mp hβ
  have hpoint : ∀ i : Fin m,
      ‖ρ • gradient (f i) (y i) - ρ • gradient (avgFun f) (x i)‖ ^ 2 ≤
        2 * ρ ^ 2 * β ^ 2 + 2 * ρ ^ 2 * L ^ 2 * ‖y i - x i‖ ^ 2 := by
    intro i
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h1 : ‖gradient (f i) (y i) - gradient (f i) (x i)‖ ^ 2 ≤
        L ^ 2 * ‖y i - x i‖ ^ 2 := by
      calc ‖gradient (f i) (y i) - gradient (f i) (x i)‖ ^ 2
          ≤ (L * ‖y i - x i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hLip i (y i) (x i)) 2
        _ = L ^ 2 * ‖y i - x i‖ ^ 2 := mul_pow _ _ 2
    have h2 : ‖gradient (f i) (x i) - gradient (avgFun f) (x i)‖ ^ 2 ≤ β ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hβ_bound i (x i)) 2
    have hsum : ‖gradient (f i) (y i) - gradient (avgFun f) (x i)‖ ^ 2 ≤
        2 * (L ^ 2 * ‖y i - x i‖ ^ 2) + 2 * β ^ 2 := by
      rw [show gradient (f i) (y i) - gradient (avgFun f) (x i) =
          (gradient (f i) (y i) - gradient (f i) (x i)) +
            (gradient (f i) (x i) - gradient (avgFun f) (x i)) by abel]
      linarith [norm_add_sq_le_two
        (gradient (f i) (y i) - gradient (f i) (x i))
        (gradient (f i) (x i) - gradient (avgFun f) (x i)), h1, h2]
    calc ρ ^ 2 * ‖gradient (f i) (y i) - gradient (avgFun f) (x i)‖ ^ 2
        ≤ ρ ^ 2 * (2 * (L ^ 2 * ‖y i - x i‖ ^ 2) + 2 * β ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg ρ)
      _ = 2 * ρ ^ 2 * β ^ 2 + 2 * ρ ^ 2 * L ^ 2 * ‖y i - x i‖ ^ 2 := by ring
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, ‖ρ • gradient (f i) (y i) - ρ • gradient (avgFun f) (x i)‖ ^ 2
      ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, (2 * ρ ^ 2 * β ^ 2 + 2 * ρ ^ 2 * L ^ 2 * ‖y i - x i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpoint i)
          (inv_nonneg.mpr (Nat.cast_nonneg m))
    _ = (m : ℝ)⁻¹ * (∑ _i : Fin m, (2 * ρ ^ 2 * β ^ 2)) +
          2 * ρ ^ 2 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖y i - x i‖ ^ 2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    _ = 2 * ρ ^ 2 * β ^ 2 +
          2 * ρ ^ 2 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖y i - x i‖ ^ 2) := by
        simp [Finset.sum_const, hm0]

end PerturbationDrift

end Papers.arxiv_2302_04083
