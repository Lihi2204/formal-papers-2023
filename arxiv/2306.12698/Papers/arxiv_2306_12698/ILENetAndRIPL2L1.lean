module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Leblanc, Mathias Hofer, Siddharth
   Sivankutty, Hervé Rigneault, Laurent Jacques, "Interferometric lensless imaging: rank-one
   projections of image frequencies with speckle illuminations", arXiv:2306.12698 (v1),
   https://arxiv.org/abs/2306.12698v1, DOI: https://doi.org/10.1109/TCI.2024.3359178. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12698.ILESensingAndConcentration
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Baraniuk Covering Net and $\mathrm{RIP}_{\ell_2/\ell_1}$ for the ILE Operator

This module formalizes the Baraniuk covering-net construction on $\Sigma_{K_0}^*$ and the proof
of Proposition 2 ($\mathrm{RIP}_{\ell_2/\ell_1}$ for $\boldsymbol{\mathcal{B}}$) under standard
Lean axioms:

1. **Baraniuk $\lambda$-covering nets on sparse Euclidean spheres**:
   `exists_unitSphere_net_card_le`, `exists_sparse_unitSphere_net_card_le`, and the deterministic
   net-to-cone extension `sparse_cone_l1_bounds_of_net`.
2. **Proposition 2 constants and $\lambda_\kappa$ correction**:
   `ileRipLowerFactor`, `ileRipUpperFactor`, `cAlpha_div_three_sqrt_two_lt_ileRipLowerFactor`,
   `ileRipUpperFactor_lt_eight_thirds`, `ileRipProbConst`, `ileRipSampleConst`, and
   `ile_quarter_net_lower_factor_neg`.
3. **High-probability $\mathrm{RIP}_{\ell_2/\ell_1}$ for $\boldsymbol{\mathcal{B}}$**:
   `measureReal_not_hasRIPL2L1_ileOp_explicit_lt`, `measureReal_not_hasRIPL2L1_ileOp_lt`,
   `measureReal_hasRIPL2L1_ileOp_gt`, `measureReal_hasRIPL2L1_ileOp_gt_of_onGrid`, and
   `measureReal_hasRIPL2L1_ileOp_gt_one`.

## Main declarations

- `Papers.arxiv_2306_12698.exists_unitSphere_net_card_le`,
  `Papers.arxiv_2306_12698.exists_sparse_unitSphere_net_card_le`,
  `Papers.arxiv_2306_12698.sparse_cone_l1_bounds_of_net`.
- `Papers.arxiv_2306_12698.ileRipLowerFactor`, `Papers.arxiv_2306_12698.ileRipUpperFactor`,
  `Papers.arxiv_2306_12698.cAlpha_div_three_sqrt_two_lt_ileRipLowerFactor`,
  `Papers.arxiv_2306_12698.ileRipUpperFactor_lt_eight_thirds`,
  `Papers.arxiv_2306_12698.ile_quarter_net_lower_factor_neg`,
  `Papers.arxiv_2306_12698.ileRipProbConst`, `Papers.arxiv_2306_12698.ileRipSampleConst`.
- `Papers.arxiv_2306_12698.measureReal_not_hasRIPL2L1_ileOp_explicit_lt`,
  `Papers.arxiv_2306_12698.measureReal_not_hasRIPL2L1_ileOp_lt`,
  `Papers.arxiv_2306_12698.measureReal_hasRIPL2L1_ileOp_gt`,
  `Papers.arxiv_2306_12698.measureReal_hasRIPL2L1_ileOp_gt_of_onGrid`,
  `Papers.arxiv_2306_12698.measureReal_hasRIPL2L1_ileOp_gt_one`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2306.12698v1`):
- Section IV-D (`\label{sec:rec-anl}`, `paper.tex:751-761`): Proposition 2.
- Appendix C (`\label{app:proof-prop-rip-ileop}`, `paper.tex:1132-1166`): Baraniuk covering-net
  proof of Proposition 2.

## Formalization Notes

- In the proof of Proposition 2 (`paper.tex:1163-1165`, `arXiv:2306.12698v1`), subtracting the
  cone remainder bound $2 S \lambda / (1 - \lambda)$ from $(c_\alpha / (2\sqrt{2})) S$ gives the
  lower-bound factor $c_\alpha / (2\sqrt{2}) - 2 \lambda / (1 - \lambda)$ rather than
  $(c_\alpha / (2\sqrt{2}))(1 - 2\lambda)/(1 - \lambda)$. At the paper's net radius
  $\lambda = 1/4$, this genuine lower-bound factor is strictly negative because $c_\alpha < 1$
  (`ile_quarter_net_lower_factor_neg`). Choosing $\lambda_\kappa = c_\alpha(\kappa) /
  (30\sqrt{2})$ (still depending solely on the distribution of $\alpha$) yields
  `cAlpha_div_three_sqrt_two_lt_ileRipLowerFactor` and establishes Proposition 2 (`eq:QM_vs_K`,
  `eq:rip-l2l1-ilerop`) verbatim.
-/

public section

namespace Papers.arxiv_2306_12698

open PaperLib MeasureTheory ProbabilityTheory Complex Matrix Filter Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Baraniuk Covering Net of $\Sigma_{K_0}^*$ and Cone Extension -/

section BaraniukNet

/-- Finite $\lambda$-covering net of the Euclidean unit sphere supported on $S \subseteq \iota$:
for $\lambda > 0$, there exists a finite subset `net` of unit vectors vanishing outside $S$ of
cardinality at most $(1 + 2 / \lambda)^{|S|}$ that $\lambda$-covers every unit vector vanishing
outside $S$. -/
theorem exists_unitSphere_net_card_le {ι : Type*} [Fintype ι] (S : Finset ι)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ net : Finset (ι → ℝ),
      (∀ u ∈ net, (∀ i ∉ S, u i = 0) ∧ Matrix.vecL2Norm u = 1) ∧
      (net.card : ℝ) ≤ (1 + 2 / lam) ^ S.card ∧
      ∀ v : ι → ℝ, (∀ i ∉ S, v i = 0) → Matrix.vecL2Norm v = 1 →
        ∃ u ∈ net, Matrix.vecL2Norm (v - u) ≤ lam := by
  classical
  let η : ℝ≥0 := ⟨lam, hlam.le⟩
  have hη : η ≠ 0 := fun h0 ↦ hlam.ne' (congrArg NNReal.toReal h0)
  obtain ⟨N, hN_sph, hN_cov, hN_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ S) hη
  rw [finrank_euclideanSpace, Fintype.card_coe] at hN_card
  let extS : EuclideanSpace ℝ S → (ι → ℝ) := fun x i ↦ if hi : i ∈ S then x.ofLp ⟨i, hi⟩ else 0
  have hext_norm (x : EuclideanSpace ℝ S) : Matrix.vecL2Norm (extS x) = ‖x‖ := by
    refine (sq_eq_sq₀ (Matrix.vecL2Norm_nonneg _) (norm_nonneg x)).mp ?_
    rw [Matrix.sq_vecL2Norm, Matrix.vecL2NormSq_def, PiLp.norm_sq_eq_of_L2]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [extS, hi]),
      ← Finset.sum_attach S]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [extS, s.2, Real.norm_eq_abs, sq_abs]
  have hext_sub (x y : EuclideanSpace ℝ S) : extS (x - y) = extS x - extS y := by
    ext i; by_cases hi : i ∈ S <;> simp [extS, hi]
  refine ⟨N.image extS, fun u hu ↦ ?_, (Nat.cast_le.mpr Finset.card_image_le).trans hN_card,
      fun v hv_out hv_norm ↦ ?_⟩
  · rcases Finset.mem_image.mp hu with ⟨x, hxN, rfl⟩
    exact ⟨fun i hi ↦ by simp [extS, hi], by rw [hext_norm]; simpa using hN_sph hxN⟩
  · let vx : EuclideanSpace ℝ S := WithLp.toLp 2 fun s : S ↦ v s.1
    have hv_eq : extS vx = v := by ext i; by_cases hi : i ∈ S <;> simp [extS, hi, vx, hv_out i]
    have hvx_sph : vx ∈ Metric.sphere (0 : EuclideanSpace ℝ S) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, ← hext_norm, hv_eq, hv_norm]
    rcases Set.mem_iUnion₂.mp ((Metric.isCover_iff_subset_iUnion_closedBall.mp hN_cov) hvx_sph)
      with ⟨y, hyN, hy_ball⟩
    refine ⟨extS y, Finset.mem_image_of_mem extS hyN, ?_⟩
    rw [← hv_eq, ← hext_sub, hext_norm]; rwa [Metric.mem_closedBall, dist_eq_norm] at hy_ball

private lemma choose_mul_one_add_two_div_pow_le {N K₀ : ℕ} (hK₀ : 0 < K₀)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (Nat.choose N K₀ : ℝ) * (1 + 2 / lam) ^ K₀ ≤
      (3 * Real.exp 1 * (N : ℝ) / ((K₀ : ℝ) * lam)) ^ K₀ := by
  have hK₀_rpos : (0 : ℝ) < K₀ := Nat.cast_pos.mpr hK₀
  have hfac_pos : (0 : ℝ) < (K₀.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K₀)
  have hdesc : (K₀.factorial : ℝ) * (Nat.choose N K₀ : ℝ) ≤ (N : ℝ) ^ K₀ := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N K₀).symm.trans_le
      (Nat.descFactorial_le_pow N K₀)
  have hexp_fac : (K₀ : ℝ) ^ K₀ / (K₀.factorial : ℝ) ≤ Real.exp 1 ^ K₀ :=
    (Real.pow_div_factorial_le_exp (K₀ : ℝ) hK₀_rpos.le K₀).trans_eq
      (by rw [← Real.exp_nat_mul, mul_one])
  have hinv_fac : ((K₀.factorial : ℝ))⁻¹ ≤ (Real.exp 1 / (K₀ : ℝ)) ^ K₀ := by
    rw [div_pow, inv_eq_one_div, div_le_div_iff₀ hfac_pos (by positivity)]
    linarith [(div_le_iff₀ hfac_pos).mp hexp_fac]
  have hchoose_exp : (Nat.choose N K₀ : ℝ) ≤ ((Real.exp 1 * (N : ℝ)) / (K₀ : ℝ)) ^ K₀ := by
    calc (Nat.choose N K₀ : ℝ) ≤ (N : ℝ) ^ K₀ * ((K₀.factorial : ℝ))⁻¹ :=
          (div_eq_mul_inv ((N : ℝ) ^ K₀) _).symm ▸ (le_div_iff₀' hfac_pos).mpr hdesc
      _ ≤ (N : ℝ) ^ K₀ * (Real.exp 1 / (K₀ : ℝ)) ^ K₀ :=
          mul_le_mul_of_nonneg_left hinv_fac (by positivity)
      _ = ((Real.exp 1 * (N : ℝ)) / (K₀ : ℝ)) ^ K₀ := by rw [← mul_pow]; congr 1; ring
  have hrad_le : (1 + 2 / lam) ^ K₀ ≤ (3 / lam) ^ K₀ :=
    pow_le_pow_left₀ (by positivity) (by
      have : 1 ≤ 1 / lam := (one_le_div hlam0).mpr hlam1.le
      linarith [show 1 + 2 / lam = 1 + 2 * (1 / lam) by ring,
        show 3 / lam = 3 * (1 / lam) by ring]) K₀
  exact (mul_le_mul hchoose_exp hrad_le (by positivity) (by positivity)).trans_eq
    (by rw [← mul_pow]; congr 1; ring)

/-- Support-preserving Baraniuk $\lambda$-net of $\Sigma_{K_0}^* = \Sigma_{K_0} \cap \mathbb{S}_2$:
for $0 < K_0 \le |\iota|$ and $0 < \lambda < 1$, there exists a nonempty finite set $G$ of unit
$K_0$-sparse vectors of size at most $(3 e |\iota| / (K_0 \lambda))^{K_0}$ such that every unit
$K_0$-sparse vector $v$ has a neighbor $u \in G$ with $v - u \in \Sigma_{K_0}$ and
$\|v - u\|_2 \le \lambda$. -/
theorem exists_sparse_unitSphere_net_card_le {ι : Type*} [Fintype ι]
    {K₀ : ℕ} (hK₀ : 0 < K₀) (hKN : K₀ ≤ Fintype.card ι)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ G : Finset (ι → ℝ),
      G.Nonempty ∧
      (∀ u ∈ G, Matrix.IsSparseVec K₀ u ∧ Matrix.vecL2Norm u = 1) ∧
      (G.card : ℝ) ≤ (3 * Real.exp 1 * (Fintype.card ι : ℝ) / ((K₀ : ℝ) * lam)) ^ K₀ ∧
      ∀ v : ι → ℝ, Matrix.IsSparseVec K₀ v → Matrix.vecL2Norm v = 1 →
        ∃ u ∈ G, Matrix.IsSparseVec K₀ (v - u) ∧ Matrix.vecL2Norm (v - u) ≤ lam := by
  classical
  let P : Finset (Finset ι) := (Finset.univ : Finset ι).powersetCard K₀
  have hex (S : Finset ι) : ∃ net : Finset (ι → ℝ), S.card = K₀ →
      (∀ u ∈ net, (∀ i ∉ S, u i = 0) ∧ Matrix.vecL2Norm u = 1) ∧
      (net.card : ℝ) ≤ (1 + 2 / lam) ^ K₀ ∧
      ∀ v : ι → ℝ, (∀ i ∉ S, v i = 0) → Matrix.vecL2Norm v = 1 →
        ∃ u ∈ net, Matrix.vecL2Norm (v - u) ≤ lam := by
    by_cases hSc : S.card = K₀
    · obtain ⟨net, h1, h2, h3⟩ := exists_unitSphere_net_card_le S hlam0
      exact ⟨net, fun _ ↦ ⟨h1, hSc ▸ h2, h3⟩⟩
    · exact ⟨∅, fun hc ↦ (hSc hc).elim⟩
  choose netF hnetF using hex; let G : Finset (ι → ℝ) := P.biUnion netF
  have hcover (v : ι → ℝ) (hv_sp : Matrix.IsSparseVec K₀ v) (hv_norm : Matrix.vecL2Norm v = 1) :
      ∃ u ∈ G, Matrix.IsSparseVec K₀ (v - u) ∧ Matrix.vecL2Norm (v - u) ≤ lam := by
    rcases hv_sp with ⟨S₀, hS₀_card, hv_out₀⟩
    obtain ⟨S, hS₀S, hS_card⟩ := Finset.exists_superset_card_eq hS₀_card hKN
    have hv_out (i : ι) (hi : i ∉ S) : v i = 0 := hv_out₀ i fun hi0 ↦ hi (hS₀S hi0)
    obtain ⟨h1, _, h3⟩ := hnetF S hS_card; obtain ⟨u, hu_net, hvu_le⟩ := h3 v hv_out hv_norm
    exact ⟨u, Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ S, hS_card⟩, hu_net⟩,
      ⟨S, hS_card.le, fun i hi ↦ by simp [hv_out i hi, (h1 u hu_net).1 i hi]⟩, hvu_le⟩
  have hG_ne : G.Nonempty := by
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (hK₀.trans_le hKN); let e₀ : ι → ℝ := Pi.single i₀ 1
    have he₀_norm : Matrix.vecL2Norm e₀ = 1 := by
      rw [Matrix.vecL2Norm_def, Matrix.vecL2NormSq_def, Finset.sum_eq_single i₀
        (fun j _ hj ↦ by simp [e₀, hj]) (fun hm ↦ (hm (Finset.mem_univ i₀)).elim)]; simp [e₀]
    obtain ⟨u, huG, -⟩ := hcover e₀ ⟨{i₀}, by simp; omega, fun j hj ↦ by
      rw [Finset.mem_singleton] at hj; simp [e₀, hj]⟩ he₀_norm
    exact ⟨u, huG⟩
  refine ⟨G, hG_ne, fun u huG ↦ ?_, ?_, hcover⟩
  · rcases Finset.mem_biUnion.mp huG with ⟨S, hSP, huS⟩
    have hSc := (Finset.mem_powersetCard.mp hSP).2
    exact ⟨⟨S, hSc.le, ((hnetF S hSc).1 u huS).1⟩, ((hnetF S hSc).1 u huS).2⟩
  · have hsum_le : ((∑ S ∈ P, (netF S).card : ℕ) : ℝ) ≤
        (Nat.choose (Fintype.card ι) K₀ : ℝ) * (1 + 2 / lam) ^ K₀ := by
      rw [Nat.cast_sum]
      exact (Finset.sum_le_sum fun S hSP ↦
          (hnetF S (Finset.mem_powersetCard.mp hSP).2).2.1).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard])
    exact ((Nat.cast_le (α := ℝ)).mpr Finset.card_biUnion_le |>.trans hsum_le).trans
      (choose_mul_one_add_two_div_pow_le hK₀ hlam0 hlam1)

/-- Deterministic Baraniuk net-to-cone extension: if a finite net $G$ $\lambda$-covers all unit
$K_0$-sparse vectors with $K_0$-sparse residuals ($0 < \lambda < 1$) and satisfies
$L_0 \le M^{-1} \|\mathcal{B}(u)\|_1 \le U$ on $G$, then every $v \in \Sigma_{K_0}$ satisfies
$(L_0 - \frac{\lambda}{1 - \lambda} U) \|v\|_2 \le M^{-1} \|\mathcal{B}(v)\|_1 \le
\frac{U}{1 - \lambda} \|v\|_2$. -/
theorem sparse_cone_l1_bounds_of_net {ι : Type*} [Fintype ι] {M K₀ : ℕ}
    (B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)) {G : Finset (ι → ℝ)} {lam L₀ U : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hcover : ∀ v : ι → ℝ, Matrix.IsSparseVec K₀ v → Matrix.vecL2Norm v = 1 →
      ∃ u ∈ G, Matrix.IsSparseVec K₀ (v - u) ∧ Matrix.vecL2Norm (v - u) ≤ lam)
    (hnet : ∀ u ∈ G, L₀ ≤ (M : ℝ)⁻¹ * Matrix.vecL1Norm (B u) ∧
      (M : ℝ)⁻¹ * Matrix.vecL1Norm (B u) ≤ U)
    {v : ι → ℝ} (hv : Matrix.IsSparseVec K₀ v) :
    (L₀ - lam / (1 - lam) * U) * Matrix.vecL2Norm v ≤ (M : ℝ)⁻¹ * Matrix.vecL1Norm (B v) ∧
      (M : ℝ)⁻¹ * Matrix.vecL1Norm (B v) ≤ (U / (1 - lam)) * Matrix.vecL2Norm v := by
  classical
  have h1mlam : 0 < 1 - lam := by linarith
  have hMinv_nn : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg M)
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hvn_pos : 0 < Matrix.vecL2Norm v := lt_of_le_of_ne (Matrix.vecL2Norm_nonneg v)
      (Ne.symm (mt Matrix.vecL2Norm_eq_zero_iff.mp hv0))
    let A : Set ℝ := {y | ∃ w : ι → ℝ, (Matrix.IsSparseVec K₀ w ∧ Matrix.vecL2Norm w = 1) ∧
      (M : ℝ)⁻¹ * Matrix.vecL1Norm (B w) = y}
    let v₀ : ι → ℝ := (Matrix.vecL2Norm v)⁻¹ • v
    have hv₀_sp : Matrix.IsSparseVec K₀ v₀ := hv.smul _
    have hv₀_norm : Matrix.vecL2Norm v₀ = 1 := by
      rw [Matrix.vecL2Norm_smul, abs_of_pos (inv_pos.mpr hvn_pos), inv_mul_cancel₀ hvn_pos.ne']
    have hA_ne : A.Nonempty := ⟨_, ⟨v₀, ⟨hv₀_sp, hv₀_norm⟩, rfl⟩⟩
    have hA_bdd : BddAbove A := by
      refine ⟨(M : ℝ)⁻¹ * ∑ i : ι, Matrix.vecL1Norm (B (Pi.single i 1)), ?_⟩
      rintro y ⟨w, ⟨-, hw_norm⟩, rfl⟩
      have hw_coord (i : ι) : |w i| ≤ 1 := by
        have := Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)
        have h1 : ∑ j : ι, w j ^ 2 = 1 := by
          rw [← Matrix.vecL2NormSq_def, ← Matrix.sq_vecL2Norm, hw_norm, one_pow]
        nlinarith [sq_abs (w i), abs_nonneg (w i)]
      have htri : ∀ s : Finset ι, Matrix.vecL1Norm (∑ i ∈ s, w i • B (Pi.single i 1)) ≤
          ∑ i ∈ s, Matrix.vecL1Norm (B (Pi.single i 1)) := fun s ↦ by
        refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        refine (Matrix.vecL1Norm_add_le _ _).trans ?_; rw [Matrix.vecL1Norm_smul]
        linarith [mul_le_mul_of_nonneg_right (hw_coord a)
          (Matrix.vecL1Norm_nonneg (B (Pi.single a 1)))]
      have hmap : B w = ∑ i : ι, w i • B (Pi.single i 1) := by
        conv_lhs => rw [show w = ∑ i : ι, w i • Pi.single i 1 by
          ext j; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ B.map_smul _ _
      rw [hmap]; exact mul_le_mul_of_nonneg_left (htri Finset.univ) hMinv_nn
    set R : ℝ := sSup A
    have hres_bound (z : ι → ℝ) (hz_sp : Matrix.IsSparseVec K₀ z)
        (hz_le : Matrix.vecL2Norm z ≤ lam) : (M : ℝ)⁻¹ * Matrix.vecL1Norm (B z) ≤ lam * R := by
      by_cases hz0 : z = 0
      · subst hz0; simp only [map_zero, Matrix.vecL1Norm_zero, mul_zero]
        have hR_nn : 0 ≤ R := (mul_nonneg hMinv_nn (Matrix.vecL1Norm_nonneg _)).trans
          (le_csSup hA_bdd ⟨v₀, ⟨hv₀_sp, hv₀_norm⟩, rfl⟩)
        positivity
      · have hzn_pos : 0 < Matrix.vecL2Norm z := lt_of_le_of_ne (Matrix.vecL2Norm_nonneg z)
          (Ne.symm (mt Matrix.vecL2Norm_eq_zero_iff.mp hz0))
        let r : ι → ℝ := (Matrix.vecL2Norm z)⁻¹ • z
        have hr_le : (M : ℝ)⁻¹ * Matrix.vecL1Norm (B r) ≤ R :=
          le_csSup hA_bdd ⟨r, ⟨hz_sp.smul _, by
            rw [Matrix.vecL2Norm_smul, abs_of_pos (inv_pos.mpr hzn_pos),
              inv_mul_cancel₀ hzn_pos.ne']⟩, rfl⟩
        have hBz : (M : ℝ)⁻¹ * Matrix.vecL1Norm (B z) =
            Matrix.vecL2Norm z * ((M : ℝ)⁻¹ * Matrix.vecL1Norm (B r)) := by
          conv_lhs => rw [show z = Matrix.vecL2Norm z • r by
            dsimp [r]; rw [smul_smul, mul_inv_cancel₀ hzn_pos.ne', one_smul]]
          rw [B.map_smul, Matrix.vecL1Norm_smul, abs_of_pos hzn_pos]; ring
        rw [hBz]; exact mul_le_mul hz_le hr_le
          (mul_nonneg hMinv_nn (Matrix.vecL1Norm_nonneg _)) hlam0.le
    have hR_le : R ≤ U / (1 - lam) := (le_div_iff₀' h1mlam).mpr (by
      have hR_step : R ≤ U + lam * R := csSup_le hA_ne fun y ⟨w, ⟨hw_sp, hw_norm⟩, hy⟩ ↦ by
        subst hy; obtain ⟨u, huG, hwu_sp, hwu_le⟩ := hcover w hw_sp hw_norm
        have htri : Matrix.vecL1Norm (B w) ≤
            Matrix.vecL1Norm (B u) + Matrix.vecL1Norm (B (w - u)) :=
          (congrArg Matrix.vecL1Norm (by rw [← map_add, add_sub_cancel] :
            B w = B u + B (w - u))).trans_le (Matrix.vecL1Norm_add_le _ _)
        have := mul_le_mul_of_nonneg_left htri hMinv_nn
        linarith [(hnet u huG).2, hres_bound (w - u) hwu_sp hwu_le]
      linarith)
    obtain ⟨u, huG, hvu_sp, hvu_le⟩ := hcover v₀ hv₀_sp hv₀_norm
    have hv₀_hi : (M : ℝ)⁻¹ * Matrix.vecL1Norm (B v₀) ≤ U / (1 - lam) :=
      (le_csSup hA_bdd ⟨v₀, ⟨hv₀_sp, hv₀_norm⟩, rfl⟩).trans hR_le
    have hv₀_lo : L₀ - lam / (1 - lam) * U ≤ (M : ℝ)⁻¹ * Matrix.vecL1Norm (B v₀) := by
      have htri : Matrix.vecL1Norm (B u) ≤
          Matrix.vecL1Norm (B v₀) + Matrix.vecL1Norm (B (v₀ - u)) := by
        rw [show B u = B v₀ + -(B (v₀ - u)) by rw [← map_neg, ← map_add]; congr 1; abel]
        exact (Matrix.vecL1Norm_add_le _ _).trans_eq (by rw [Matrix.vecL1Norm_neg])
      have := mul_le_mul_of_nonneg_left htri hMinv_nn
      have := (mul_le_mul_of_nonneg_left hR_le hlam0.le).trans_eq
        (by ring : lam * (U / (1 - lam)) = lam / (1 - lam) * U)
      linarith [(hnet u huG).1, hres_bound (v₀ - u) hvu_sp hvu_le]
    have hv_eq : (M : ℝ)⁻¹ * Matrix.vecL1Norm (B v) =
        ((M : ℝ)⁻¹ * Matrix.vecL1Norm (B v₀)) * Matrix.vecL2Norm v := by
      conv_lhs => rw [show v = Matrix.vecL2Norm v • v₀ by
        dsimp [v₀]; rw [smul_smul, mul_inv_cancel₀ hvn_pos.ne', one_smul]]
      rw [B.map_smul, Matrix.vecL1Norm_smul, abs_of_pos hvn_pos]; ring
    rw [hv_eq]
    exact ⟨mul_le_mul_of_nonneg_right hv₀_lo hvn_pos.le,
      mul_le_mul_of_nonneg_right hv₀_hi hvn_pos.le⟩

end BaraniukNet

/-! ### 2. Proposition 2 Constants and High-Probability $\mathrm{RIP}_{\ell_2/\ell_1}$ -/

section PropositionTwo

/-- Lower-bound factor $c_\alpha(\kappa) / (2\sqrt{2}) - 2 \lambda_\kappa / (1 - \lambda_\kappa)$
at $\lambda_\kappa = c_\alpha(\kappa) / (30\sqrt{2})$ in Proposition 2. -/
noncomputable def ileRipLowerFactor (κ : ℝ) : ℝ :=
  cAlpha κ / (2 * Real.sqrt 2) -
    2 * (cAlpha κ / (30 * Real.sqrt 2)) / (1 - cAlpha κ / (30 * Real.sqrt 2))

lemma ileRipLowerFactor_def (κ : ℝ) : ileRipLowerFactor κ = cAlpha κ / (2 * Real.sqrt 2) -
    2 * (cAlpha κ / (30 * Real.sqrt 2)) / (1 - cAlpha κ / (30 * Real.sqrt 2)) := by rfl

/-- Upper-bound factor $2 / (1 - \lambda_\kappa)$ at
$\lambda_\kappa = c_\alpha(\kappa) / (30\sqrt{2})$ in Proposition 2. -/
noncomputable def ileRipUpperFactor (κ : ℝ) : ℝ := 2 / (1 - cAlpha κ / (30 * Real.sqrt 2))

lemma ileRipUpperFactor_def (κ : ℝ) :
    ileRipUpperFactor κ = 2 / (1 - cAlpha κ / (30 * Real.sqrt 2)) := by rfl

private lemma cAlpha_div_thirty_sqrt_two_bounds {κ : ℝ} (hκ : 1 ≤ κ) :
    0 < cAlpha κ / (30 * Real.sqrt 2) ∧ cAlpha κ / (30 * Real.sqrt 2) < 1 / 42 := by
  have hc_pos := cAlpha_pos (zero_lt_one.trans_le hκ); have hc_lt1 := cAlpha_lt_one hκ
  have hsq2_gt : (7 / 5 : ℝ) < Real.sqrt 2 :=
    (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 2)).mp (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  refine ⟨by positivity, ?_⟩; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- For $\kappa \ge 1$, `ileRipLowerFactor κ` strictly exceeds $c_\alpha(\kappa) / (3\sqrt{2})$. -/
theorem cAlpha_div_three_sqrt_two_lt_ileRipLowerFactor {κ : ℝ} (hκ : 1 ≤ κ) :
    cAlpha κ / (3 * Real.sqrt 2) < ileRipLowerFactor κ := by
  obtain ⟨_, hlam_lt⟩ := cAlpha_div_thirty_sqrt_two_bounds hκ
  have hc_pos := cAlpha_pos (zero_lt_one.trans_le hκ)
  have hsq2_pos := Real.sqrt_pos.mpr zero_lt_two; set lam : ℝ := cAlpha κ / (30 * Real.sqrt 2)
  have hsub_lt : 2 * lam / (1 - lam) < cAlpha κ / (6 * Real.sqrt 2) := by
    rw [div_lt_iff₀ (by linarith),
      show 2 * lam = cAlpha κ / (15 * Real.sqrt 2) by dsimp [lam]; ring]
    have h1 : cAlpha κ / (15 * Real.sqrt 2) < (cAlpha κ / (6 * Real.sqrt 2)) * (41 / 42) :=
      (mul_lt_mul_of_pos_right (by norm_num : (1 / 15 : ℝ) < 41 / 252)
        (div_pos hc_pos hsq2_pos)).trans_eq' (by ring) |>.trans_eq (by ring)
    linarith [mul_lt_mul_of_pos_left (by linarith : (41 / 42 : ℝ) < 1 - lam)
      (by positivity : 0 < cAlpha κ / (6 * Real.sqrt 2))]
  rw [ileRipLowerFactor_def]
  change cAlpha κ / (3 * Real.sqrt 2) < cAlpha κ / (2 * Real.sqrt 2) - 2 * lam / (1 - lam)
  linarith [show cAlpha κ / (2 * Real.sqrt 2) - cAlpha κ / (3 * Real.sqrt 2) =
    cAlpha κ / (6 * Real.sqrt 2) by ring]

/-- Check for the `paper.tex:1163-1165` erratum: at net radius $\lambda = 1/4$, the genuine
Baraniuk cone lower factor $c_\alpha(\kappa)/(2\sqrt{2}) - 2\lambda/(1 - \lambda)$ is strictly
negative for every $\kappa \ge 1$, whereas $\lambda_\kappa = c_\alpha(\kappa)/(30\sqrt{2})$ gives
the positive bound `cAlpha_div_three_sqrt_two_lt_ileRipLowerFactor`. -/
theorem ile_quarter_net_lower_factor_neg {κ : ℝ} (hκ : 1 ≤ κ) :
    cAlpha κ / (2 * Real.sqrt 2) - 2 * ((1 / 4 : ℝ) / (1 - 1 / 4)) < 0 := by
  have hc_lt1 := cAlpha_lt_one hκ
  have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have h1 : cAlpha κ / (2 * Real.sqrt 2) < 1 / 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  linarith

/-- Positivity of `ileRipLowerFactor κ` for $\kappa \ge 1$. -/
theorem ileRipLowerFactor_pos {κ : ℝ} (hκ : 1 ≤ κ) : 0 < ileRipLowerFactor κ :=
  lt_trans (div_pos (cAlpha_pos (zero_lt_one.trans_le hκ)) (by positivity))
    (cAlpha_div_three_sqrt_two_lt_ileRipLowerFactor hκ)

/-- For $\kappa \ge 1$, `ileRipUpperFactor κ` is strictly less than $8 / 3$. -/
theorem ileRipUpperFactor_lt_eight_thirds {κ : ℝ} (hκ : 1 ≤ κ) :
    ileRipUpperFactor κ < 8 / 3 := by
  obtain ⟨_, hlam_lt⟩ := cAlpha_div_thirty_sqrt_two_bounds hκ
  rw [ileRipUpperFactor_def, div_lt_iff₀ (by linarith)]; linarith

/-- Ordering `ileRipLowerFactor κ < ileRipUpperFactor κ` for $\kappa \ge 1$. -/
theorem ileRipLowerFactor_lt_ileRipUpperFactor {κ : ℝ} (hκ : 1 ≤ κ) :
    ileRipLowerFactor κ < ileRipUpperFactor κ := by
  obtain ⟨hlam0, hlam_lt⟩ := cAlpha_div_thirty_sqrt_two_bounds hκ
  have hc_lt1 := cAlpha_lt_one hκ
  have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have h1 : cAlpha κ / (2 * Real.sqrt 2) < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have h2 : 0 ≤ 2 * (cAlpha κ / (30 * Real.sqrt 2)) / (1 - cAlpha κ / (30 * Real.sqrt 2)) :=
    div_nonneg (by linarith) (by linarith)
  have hhi : 2 < ileRipUpperFactor κ := by
    rw [ileRipUpperFactor_def, lt_div_iff₀ (by linarith)]; linarith
  rw [ileRipLowerFactor_def]; linarith

/-- Exponential decay rate constant $c(\kappa) = c'(\kappa) / 2 > 0$ in Proposition 2. -/
noncomputable def ileRipProbConst (κ : ℝ) : ℝ := cor1ConcConst κ / 2

lemma ileRipProbConst_def (κ : ℝ) : ileRipProbConst κ = cor1ConcConst κ / 2 := by rfl

/-- Positivity of `ileRipProbConst κ` for $\kappa \ge 1$. -/
theorem ileRipProbConst_pos {κ : ℝ} (hκ : 1 ≤ κ) : 0 < ileRipProbConst κ := by
  rw [ileRipProbConst_def]; exact half_pos (cor1ConcConst_pos hκ)

/-- Sample-complexity and failure-prefactor constant $C(\kappa) > 0$ in Proposition 2. -/
noncomputable def ileRipSampleConst (κ : ℝ) : ℝ :=
  2 * (1 + Real.log (15 * Real.sqrt 2 / (2 * cAlpha κ))) / cor1ConcConst κ

lemma ileRipSampleConst_def (κ : ℝ) : ileRipSampleConst κ =
    2 * (1 + Real.log (15 * Real.sqrt 2 / (2 * cAlpha κ))) / cor1ConcConst κ := by rfl

private lemma two_lt_ileRipSampleConst {κ : ℝ} (hκ : 1 ≤ κ) : 2 < ileRipSampleConst κ := by
  have hc_pos := cAlpha_pos (zero_lt_one.trans_le hκ); have hc_lt1 := cAlpha_lt_one hκ
  have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hlog_pos : 0 < Real.log (15 * Real.sqrt 2 / (2 * cAlpha κ)) :=
    Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
  rw [ileRipSampleConst_def, lt_div_iff₀ (cor1ConcConst_pos hκ)]; linarith [cor1ConcConst_lt_one hκ]

/-- Positivity of `ileRipSampleConst κ` for $\kappa \ge 1$. -/
theorem ileRipSampleConst_pos {κ : ℝ} (hκ : 1 ≤ κ) : 0 < ileRipSampleConst κ :=
  zero_lt_two.trans (two_lt_ileRipSampleConst hκ)

/-- Finite union bound for `Measure.real`. -/
lemma measureReal_biUnion_finset_le {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset α) (E : α → Set Ω) :
    P.real (⋃ x ∈ s, E x) ≤ ∑ x ∈ s, P.real (E x) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
  rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
  exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

/-- Complement probability lower bound `1 - P.real Eᶜ ≤ P.real E`. -/
lemma one_sub_measureReal_compl_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (E : Set Ω) : 1 - P.real Eᶜ ≤ P.real E := by
  have huniv : (1 : ℝ) = P.real (E ∪ Eᶜ) := by rw [Set.union_compl_self, probReal_univ]
  linarith [measureReal_union_le (μ := P) E Eᶜ]

/-- Positivity of the combined scaling factor $\varpi \sqrt{|V_0|} / \sqrt{N_1^2}$. -/
lemma scaleFactor_pos {N₁ : ℕ} (hN₁ : 0 < N₁) {L : ℝ} (hL : 0 < L)
    {V₀ : Finset (Fin N₁ × Fin N₁)} (hV₀ : 0 < V₀.card) :
    0 < shannonScale L (N₁ * N₁) * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) := by
  have hϖ := shannonScale_pos hL.ne' (Nat.mul_pos hN₁ hN₁)
  have h1 := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hV₀)
  have h2 : 0 < Real.sqrt (N₁ * N₁ : ℝ) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hN₁) (Nat.cast_pos.mpr hN₁))
  positivity

/-- Lower-factor strict comparison on the scaling factor $S$. -/
lemma lowerFactor_mul_scale_gt {N₁ : ℕ} {L : ℝ} {V₀ : Finset (Fin N₁ × Fin N₁)}
    {κ : ℝ} (hκ : 1 ≤ κ)
    (hS : 0 < shannonScale L (N₁ * N₁) * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ))) :
    (shannonScale L (N₁ * N₁) * cAlpha κ / (3 * Real.sqrt 2)) *
        (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) <
      ileRipLowerFactor κ *
        (shannonScale L (N₁ * N₁) * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ))) :=
  (mul_lt_mul_of_pos_right (cAlpha_div_three_sqrt_two_lt_ileRipLowerFactor hκ) hS).trans_eq'
    (by ring)

/-- Upper-factor strict comparison on the scaling factor $S$. -/
lemma upperFactor_mul_scale_lt {N₁ : ℕ} {L : ℝ} {V₀ : Finset (Fin N₁ × Fin N₁)}
    {κ : ℝ} (hκ : 1 ≤ κ)
    (hS : 0 < shannonScale L (N₁ * N₁) * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ))) :
    ileRipUpperFactor κ *
        (shannonScale L (N₁ * N₁) * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ))) <
      (8 * shannonScale L (N₁ * N₁) / 3) *
        (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) :=
  (mul_lt_mul_of_pos_right (ileRipUpperFactor_lt_eight_thirds hκ) hS).trans_eq (by ring)

/-- Explicit-constant high-probability $\mathrm{RIP}_{\ell_2/\ell_1}$ concentration for `ileOp`:
under $M \ge C(\kappa) K_0 \ln(12 e N_1^2 / K_0)$, the operator `ileOp` satisfies
`HasRIPL2L1` at `(ileRipLowerFactor κ * S, ileRipUpperFactor κ * S)` with failure probability
strictly less than $C(\kappa) \exp(-c(\kappa) M)$. -/
theorem measureReal_not_hasRIPL2L1_ileOp_explicit_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q M N₁ K₀ : ℕ}
    (hM_pos : 0 < M) (hN₁ : 0 < N₁) {L : ℝ} (hL : 0 < L)
    {lBar : Fin Q → Fin Q → Fin N₁ × Fin N₁}
    (hvis : HasDistinctOnGridVisibilities (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar)
    (hcs : IsConjSymmVisMap (dftConjIdx2D N₁) lBar) (hK₀ : 0 < K₀)
    (hrip : HasVisibilityRIP (dftMatrix2D N₁) (offDiagVisIndexSet lBar) K₀ (1 / 2))
    {α : Fin M → Fin Q → Ω → ℂ} (hα : IsUnitModulusSketchDist P α)
    {κ : ℝ} (hκ : 1 ≤ κ) (hpsi2 : ∀ m q, psi2ENorm (α m q) P ≤ ENNReal.ofReal κ)
    (hM : ileRipSampleConst κ * (K₀ : ℝ) *
      Real.log (12 * Real.exp 1 * (N₁ * N₁ : ℝ) / (K₀ : ℝ)) ≤ (M : ℝ)) :
    let ϖ := shannonScale L (N₁ * N₁)
    let V₀ := offDiagVisIndexSet lBar
    let S := ϖ * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ))
    P.real {ω | ¬ HasRIPL2L1
        (ileOp ϖ (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω))
        K₀ (ileRipLowerFactor κ * S) (ileRipUpperFactor κ * S)} <
      ileRipSampleConst κ * Real.exp (-ileRipProbConst κ * (M : ℝ)) := by
  let dc : Fin N₁ × Fin N₁ := (⟨0, hN₁⟩, ⟨0, hN₁⟩); let ϖ : ℝ := shannonScale L (N₁ * N₁)
  let V₀ : Finset (Fin N₁ × Fin N₁) := offDiagVisIndexSet lBar
  let S : ℝ := ϖ * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ))
  set lam : ℝ := cAlpha κ / (30 * Real.sqrt 2); have : Nonempty (Fin N₁ × Fin N₁) := ⟨dc⟩
  have hKN_lt : K₀ < N₁ * N₁ :=
    hrip.sparsity_lt_card_of_dc_notMem hN₁ hvis.dc_notMem_offDiagVisIndexSet (by norm_num)
  have hKN : K₀ ≤ Fintype.card (Fin N₁ × Fin N₁) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; exact hKN_lt.le
  obtain ⟨hlam0, hlam42⟩ := cAlpha_div_thirty_sqrt_two_bounds hκ
  have hlam1 : lam < 1 := by linarith
  obtain ⟨G, hG_ne, hG_unit, hG_card, hG_cov⟩ :=
    exists_sparse_unitSphere_net_card_le (ι := Fin N₁ × Fin N₁) (lam := lam) hK₀ hKN hlam0 hlam1
  rw [show (Fintype.card (Fin N₁ × Fin N₁) : ℝ) = (N₁ * N₁ : ℝ) by simp [Fintype.card_prod]]
    at hG_card
  have hS_pos : 0 < S := scaleFactor_pos hN₁ hL (hrip.card_pos hK₀ (by norm_num))
  let L₀ : ℝ := (cAlpha κ / (2 * Real.sqrt 2)) * S; let U : ℝ := 2 * S
  let Bad (u : Fin N₁ × Fin N₁ → ℝ) : Set Ω := {ω | ¬ (L₀ ≤ (M : ℝ)⁻¹ * Matrix.vecL1Norm
        (ileOp ϖ dc lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω) u) ∧
      (M : ℝ)⁻¹ * Matrix.vecL1Norm
        (ileOp ϖ dc lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω) u) ≤ U)}
  have hsub : {ω | ¬ HasRIPL2L1 (ileOp ϖ dc lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω))
        K₀ (ileRipLowerFactor κ * S) (ileRipUpperFactor κ * S)} ⊆ ⋃ u ∈ G, Bad u := by
    intro ω hω; by_contra hgood_all
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hgood_all; apply hω
    refine ⟨mul_pos (ileRipLowerFactor_pos hκ) hS_pos,
      mul_lt_mul_of_pos_right (ileRipLowerFactor_lt_ileRipUpperFactor hκ) hS_pos, fun v hv ↦ ?_⟩
    obtain ⟨h1, h2⟩ := sparse_cone_l1_bounds_of_net
      (ileOp ϖ dc lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω)) hlam0 hlam1 hG_cov
      (fun u hu ↦ not_not.mp (hgood_all u hu)) hv
    exact ⟨(show L₀ - lam / (1 - lam) * U = ileRipLowerFactor κ * S by
        rw [ileRipLowerFactor_def]; dsimp [L₀, U, lam]; ring) ▸ h1,
      (show U / (1 - lam) = ileRipUpperFactor κ * S by
        rw [ileRipUpperFactor_def]; dsimp [U, lam]; ring) ▸ h2⟩
  have hBad_lt (u : Fin N₁ × Fin N₁ → ℝ) (hu : u ∈ G) :
      P.real (Bad u) < 2 * Real.exp (-cor1ConcConst κ * (M : ℝ)) := by
    obtain ⟨hu_sp, hu_norm⟩ := hG_unit u hu
    have hL₀_eq : (ϖ * cAlpha κ / (2 * Real.sqrt 2)) *
        (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) * Matrix.vecL2Norm u = L₀ := by
      rw [hu_norm]; dsimp [L₀, S]; ring
    have hU_eq : 2 * ϖ * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) *
        Matrix.vecL2Norm u = U := by rw [hu_norm]; dsimp [U, S]; ring
    simpa only [Bad, V₀, ϖ, dc, hL₀_eq, hU_eq] using
      measureReal_ileOp_l1_notMem_lt hM_pos hN₁ hL hvis hcs hK₀ hrip hα hκ hpsi2 hu_sp
  have hN_rpos : (0 : ℝ) < N₁ * N₁ := mul_pos (Nat.cast_pos.mpr hN₁) (Nat.cast_pos.mpr hN₁)
  have hK₀_rpos : (0 : ℝ) < K₀ := Nat.cast_pos.mpr hK₀
  have hbase_pos : 0 < 3 * Real.exp 1 * (N₁ * N₁ : ℝ) / ((K₀ : ℝ) * lam) := by positivity
  have hpow_eq : (3 * Real.exp 1 * (N₁ * N₁ : ℝ) / ((K₀ : ℝ) * lam)) ^ K₀ =
      Real.exp ((K₀ : ℝ) * Real.log (3 * Real.exp 1 * (N₁ * N₁ : ℝ) / ((K₀ : ℝ) * lam))) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
  have hlog_bound : (K₀ : ℝ) * Real.log (3 * Real.exp 1 * (N₁ * N₁ : ℝ) / ((K₀ : ℝ) * lam)) ≤
      (cor1ConcConst κ / 2) * (M : ℝ) := by
    have hKN_r : (K₀ : ℝ) ≤ (N₁ * N₁ : ℝ) := by exact_mod_cast hKN_lt.le
    have hc_pos := cAlpha_pos (zero_lt_one.trans_le hκ); have hc_lt1 := cAlpha_lt_one hκ
    have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 :=
      Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hlogA_gt1 : 1 < Real.log (12 * Real.exp 1 * (N₁ * N₁ : ℝ) / (K₀ : ℝ)) := by
      have : Real.exp 1 < 12 * Real.exp 1 * (N₁ * N₁ : ℝ) / (K₀ : ℝ) := by
        rw [lt_div_iff₀ hK₀_rpos]; nlinarith [Real.exp_pos 1]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
    have hB_pos : 0 < 15 * Real.sqrt 2 / (2 * cAlpha κ) := by positivity
    have hlogB_pos : 0 < Real.log (15 * Real.sqrt 2 / (2 * cAlpha κ)) :=
      Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
    have hsplit : 3 * Real.exp 1 * (N₁ * N₁ : ℝ) / ((K₀ : ℝ) * lam) =
        (12 * Real.exp 1 * (N₁ * N₁ : ℝ) / (K₀ : ℝ)) * (15 * Real.sqrt 2 / (2 * cAlpha κ)) := by
      dsimp [lam]; field_simp [hK₀_rpos.ne', hc_pos.ne', (zero_lt_one.trans hsq2_gt1).ne']; ring
    have hA_pos : 0 < 12 * Real.exp 1 * (N₁ * N₁ : ℝ) / (K₀ : ℝ) := by
      have := Real.exp_pos 1; positivity
    have hlog_le : Real.log (3 * Real.exp 1 * (N₁ * N₁ : ℝ) / ((K₀ : ℝ) * lam)) ≤
        (1 + Real.log (15 * Real.sqrt 2 / (2 * cAlpha κ))) *
          Real.log (12 * Real.exp 1 * (N₁ * N₁ : ℝ) / (K₀ : ℝ)) := by
      rw [hsplit, Real.log_mul hA_pos.ne' hB_pos.ne']; nlinarith
    have hcor_pos := cor1ConcConst_pos hκ
    calc (K₀ : ℝ) * Real.log (3 * Real.exp 1 * (N₁ * N₁ : ℝ) / ((K₀ : ℝ) * lam))
        ≤ (K₀ : ℝ) * ((1 + Real.log (15 * Real.sqrt 2 / (2 * cAlpha κ))) *
            Real.log (12 * Real.exp 1 * (N₁ * N₁ : ℝ) / (K₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_le hK₀_rpos.le
      _ = (cor1ConcConst κ / 2) * (ileRipSampleConst κ * (K₀ : ℝ) *
            Real.log (12 * Real.exp 1 * (N₁ * N₁ : ℝ) / (K₀ : ℝ))) := by
          rw [ileRipSampleConst_def]; field_simp [hcor_pos.ne']
      _ ≤ (cor1ConcConst κ / 2) * (M : ℝ) := mul_le_mul_of_nonneg_left hM (by positivity)
  calc P.real {ω | ¬ HasRIPL2L1
          (ileOp ϖ dc lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω))
          K₀ (ileRipLowerFactor κ * S) (ileRipUpperFactor κ * S)}
      ≤ P.real (⋃ u ∈ G, Bad u) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ u ∈ G, P.real (Bad u) := measureReal_biUnion_finset_le P G Bad
    _ < (G.card : ℝ) * (2 * Real.exp (-cor1ConcConst κ * (M : ℝ))) :=
        (Finset.sum_lt_sum_of_nonempty hG_ne hBad_lt).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (3 * Real.exp 1 * (N₁ * N₁ : ℝ) / ((K₀ : ℝ) * lam)) ^ K₀ *
          (2 * Real.exp (-cor1ConcConst κ * (M : ℝ))) :=
        mul_le_mul_of_nonneg_right hG_card (by positivity)
    _ = 2 * Real.exp ((K₀ : ℝ) * Real.log (3 * Real.exp 1 * (N₁ * N₁ : ℝ) / ((K₀ : ℝ) * lam)) -
          cor1ConcConst κ * (M : ℝ)) := by rw [hpow_eq, sub_eq_add_neg, Real.exp_add, neg_mul]; ring
    _ ≤ 2 * Real.exp (-ileRipProbConst κ * (M : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
        rw [ileRipProbConst_def]; linarith
    _ ≤ ileRipSampleConst κ * Real.exp (-ileRipProbConst κ * (M : ℝ)) :=
        mul_le_mul_of_nonneg_right (two_lt_ileRipSampleConst hκ).le (Real.exp_nonneg _)

/-- **$\mathrm{RIP}_{\ell_2/\ell_1}$ for $\boldsymbol{\mathcal{B}}$ (Failure-Probability Form)**:
under $M \ge C(\kappa) K_0 \ln(12 e N_1^2 / K_0)$, there exist $\mathsf{m}_{K_0}$ and
$\mathsf{M}_{K_0}$ satisfying Proposition 2 such that `ileOp` fails `HasRIPL2L1` with probability
strictly less than $C(\kappa) \exp(-c(\kappa) M)$. -/
theorem measureReal_not_hasRIPL2L1_ileOp_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q M N₁ K₀ : ℕ}
    (hM_pos : 0 < M) (hN₁ : 0 < N₁) {L : ℝ} (hL : 0 < L)
    {lBar : Fin Q → Fin Q → Fin N₁ × Fin N₁}
    (hvis : HasDistinctOnGridVisibilities (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar)
    (hcs : IsConjSymmVisMap (dftConjIdx2D N₁) lBar) (hK₀ : 0 < K₀)
    (hrip : HasVisibilityRIP (dftMatrix2D N₁) (offDiagVisIndexSet lBar) K₀ (1 / 2))
    {α : Fin M → Fin Q → Ω → ℂ} (hα : IsUnitModulusSketchDist P α)
    {κ : ℝ} (hκ : 1 ≤ κ) (hpsi2 : ∀ m q, psi2ENorm (α m q) P ≤ ENNReal.ofReal κ)
    (hM : ileRipSampleConst κ * (K₀ : ℝ) *
      Real.log (12 * Real.exp 1 * (N₁ * N₁ : ℝ) / (K₀ : ℝ)) ≤ (M : ℝ)) :
    let ϖ := shannonScale L (N₁ * N₁)
    let V₀ := offDiagVisIndexSet lBar
    ∃ m_K₀ M_K₀ : ℝ,
      (ϖ * cAlpha κ / (3 * Real.sqrt 2)) *
          (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) < m_K₀ ∧
      M_K₀ < (8 * ϖ / 3) * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) ∧
      P.real {ω | ¬ HasRIPL2L1
          (ileOp ϖ (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω))
          K₀ m_K₀ M_K₀} <
        ileRipSampleConst κ * Real.exp (-ileRipProbConst κ * (M : ℝ)) := by
  have : Nonempty (Fin N₁ × Fin N₁) := ⟨(⟨0, hN₁⟩, ⟨0, hN₁⟩)⟩
  have hS := scaleFactor_pos hN₁ hL (hrip.card_pos hK₀ (by norm_num))
  exact ⟨_, _, lowerFactor_mul_scale_gt hκ hS, upperFactor_mul_scale_lt hκ hS,
    measureReal_not_hasRIPL2L1_ileOp_explicit_lt hM_pos hN₁ hL hvis hcs hK₀ hrip hα hκ hpsi2 hM⟩

/-- **$\mathrm{RIP}_{\ell_2/\ell_1}$ for $\boldsymbol{\mathcal{B}}$ (Success-Probability Form)**:
under $M \ge C(\kappa) K_0 \ln(12 e N_1^2 / K_0)$, with probability strictly exceeding
$1 - C(\kappa) \exp(-c(\kappa) M)$, the operator `ileOp` satisfies `HasRIPL2L1` at constants
$\mathsf{m}_{K_0}, \mathsf{M}_{K_0}$ obeying Proposition 2. -/
theorem measureReal_hasRIPL2L1_ileOp_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q M N₁ K₀ : ℕ}
    (hM_pos : 0 < M) (hN₁ : 0 < N₁) {L : ℝ} (hL : 0 < L)
    {lBar : Fin Q → Fin Q → Fin N₁ × Fin N₁}
    (hvis : HasDistinctOnGridVisibilities (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar)
    (hcs : IsConjSymmVisMap (dftConjIdx2D N₁) lBar) (hK₀ : 0 < K₀)
    (hrip : HasVisibilityRIP (dftMatrix2D N₁) (offDiagVisIndexSet lBar) K₀ (1 / 2))
    {α : Fin M → Fin Q → Ω → ℂ} (hα : IsUnitModulusSketchDist P α)
    {κ : ℝ} (hκ : 1 ≤ κ) (hpsi2 : ∀ m q, psi2ENorm (α m q) P ≤ ENNReal.ofReal κ)
    (hM : ileRipSampleConst κ * (K₀ : ℝ) *
      Real.log (12 * Real.exp 1 * (N₁ * N₁ : ℝ) / (K₀ : ℝ)) ≤ (M : ℝ)) :
    let ϖ := shannonScale L (N₁ * N₁)
    let V₀ := offDiagVisIndexSet lBar
    ∃ m_K₀ M_K₀ : ℝ,
      (ϖ * cAlpha κ / (3 * Real.sqrt 2)) *
          (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) < m_K₀ ∧
      M_K₀ < (8 * ϖ / 3) * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) ∧
      1 - ileRipSampleConst κ * Real.exp (-ileRipProbConst κ * (M : ℝ)) <
        P.real {ω | HasRIPL2L1
          (ileOp ϖ (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω))
          K₀ m_K₀ M_K₀} := by
  obtain ⟨m_K₀, M_K₀, hm, hM_hi, hbad⟩ :=
    measureReal_not_hasRIPL2L1_ileOp_lt hM_pos hN₁ hL hvis hcs hK₀ hrip hα hκ hpsi2 hM
  let E : Set Ω := {ω | HasRIPL2L1
    (ileOp (shannonScale L (N₁ * N₁)) (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar (dftMatrix2D N₁)
      (fun m q ↦ α m q ω)) K₀ m_K₀ M_K₀}
  change P.real Eᶜ < ileRipSampleConst κ * Real.exp (-ileRipProbConst κ * (M : ℝ)) at hbad
  refine ⟨m_K₀, M_K₀, hm, hM_hi, ?_⟩
  change 1 - ileRipSampleConst κ * Real.exp (-ileRipProbConst κ * (M : ℝ)) < P.real E
  linarith [one_sub_measureReal_compl_le P E]

/-- Geometric wrapper for Proposition 2: under `h : HasOnGridDistinctVisibilities p lam z L N₁`,
both `HasDistinctOnGridVisibilities` and `IsConjSymmVisMap` are discharged automatically. -/
theorem measureReal_hasRIPL2L1_ileOp_gt_of_onGrid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q M N₁ K₀ : ℕ}
    (hM_pos : 0 < M) {p : Fin Q → Plane2D} {lam z L : ℝ}
    (h : HasOnGridDistinctVisibilities p lam z L N₁) (hK₀ : 0 < K₀)
    (hrip : HasVisibilityRIP (dftMatrix2D N₁) (offDiagVisIndexSet (visGridIndex h)) K₀ (1 / 2))
    {α : Fin M → Fin Q → Ω → ℂ} (hα : IsUnitModulusSketchDist P α)
    {κ : ℝ} (hκ : 1 ≤ κ) (hpsi2 : ∀ m q, psi2ENorm (α m q) P ≤ ENNReal.ofReal κ)
    (hM : ileRipSampleConst κ * (K₀ : ℝ) *
      Real.log (12 * Real.exp 1 * (N₁ * N₁ : ℝ) / (K₀ : ℝ)) ≤ (M : ℝ)) :
    let ϖ := shannonScale L (N₁ * N₁)
    let V₀ := offDiagVisIndexSet (visGridIndex h)
    ∃ m_K₀ M_K₀ : ℝ,
      (ϖ * cAlpha κ / (3 * Real.sqrt 2)) *
          (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) < m_K₀ ∧
      M_K₀ < (8 * ϖ / 3) * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) ∧
      1 - ileRipSampleConst κ * Real.exp (-ileRipProbConst κ * (M : ℝ)) <
        P.real {ω | HasRIPL2L1
          (ileOp ϖ (⟨0, h.gridSize_pos⟩, ⟨0, h.gridSize_pos⟩) (visGridIndex h)
            (dftMatrix2D N₁) (fun m q ↦ α m q ω)) K₀ m_K₀ M_K₀} :=
  measureReal_hasRIPL2L1_ileOp_gt hM_pos h.gridSize_pos h.fovLength_pos
    h.hasDistinctOnGridVisibilities h.isConjSymmVisMap hK₀ hrip hα hκ hpsi2 hM

/-- Unit-modulus $\kappa = 1$ specialization of Proposition 2, discharging `hpsi2` automatically
from `IsUnitModulusSketchDist.psi2ENorm_eq_one`. -/
theorem measureReal_hasRIPL2L1_ileOp_gt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q M N₁ K₀ : ℕ}
    (hM_pos : 0 < M) (hN₁ : 0 < N₁) {L : ℝ} (hL : 0 < L)
    {lBar : Fin Q → Fin Q → Fin N₁ × Fin N₁}
    (hvis : HasDistinctOnGridVisibilities (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar)
    (hcs : IsConjSymmVisMap (dftConjIdx2D N₁) lBar) (hK₀ : 0 < K₀)
    (hrip : HasVisibilityRIP (dftMatrix2D N₁) (offDiagVisIndexSet lBar) K₀ (1 / 2))
    {α : Fin M → Fin Q → Ω → ℂ} (hα : IsUnitModulusSketchDist P α)
    (hM : ileRipSampleConst 1 * (K₀ : ℝ) *
      Real.log (12 * Real.exp 1 * (N₁ * N₁ : ℝ) / (K₀ : ℝ)) ≤ (M : ℝ)) :
    let ϖ := shannonScale L (N₁ * N₁)
    let V₀ := offDiagVisIndexSet lBar
    ∃ m_K₀ M_K₀ : ℝ,
      (ϖ * cAlpha 1 / (3 * Real.sqrt 2)) *
          (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) < m_K₀ ∧
      M_K₀ < (8 * ϖ / 3) * (Real.sqrt (V₀.card : ℝ) / Real.sqrt (N₁ * N₁ : ℝ)) ∧
      1 - ileRipSampleConst 1 * Real.exp (-ileRipProbConst 1 * (M : ℝ)) <
        P.real {ω | HasRIPL2L1
          (ileOp ϖ (⟨0, hN₁⟩, ⟨0, hN₁⟩) lBar (dftMatrix2D N₁) (fun m q ↦ α m q ω))
          K₀ m_K₀ M_K₀} :=
  measureReal_hasRIPL2L1_ileOp_gt hM_pos hN₁ hL hvis hcs hK₀ hrip hα le_rfl
    (fun m q ↦ by rw [hα.psi2ENorm_eq_one m q, ENNReal.ofReal_one]) hM

end PropositionTwo

end Papers.arxiv_2306_12698
