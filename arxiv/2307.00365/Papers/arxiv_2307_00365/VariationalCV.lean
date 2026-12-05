module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, Christof Schütte, "Understanding
   recent deep-learning techniques for identifying collective variables of molecular dynamics",
   arXiv:2307.00365 (v1), https://arxiv.org/abs/2307.00365v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.HilbertKyFan
public import Papers.arxiv_2307_00365.Generator
public import Papers.arxiv_2307_00365.TransferOperator
public import Papers.arxiv_2307_00365.WeightedSobolev

import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Density

/-!
# Variational Principles for Collective Variables and Empirical Loss Functions

Formalization under standard Lean axioms of the spectral and variational theory of collective
variables and empirical neural-network loss functions (`arXiv:2307.00365v1`, Sections 2.2–2.3):

1. **Generator spectral sequence**: infinite-dimensionality of $L^2(\mu)$ in positive dimension
   `not_finiteDimensional_lp_gibbsMeasure` and construction of the orthonormal $L^2(\mu)$
   eigenbasis $(\varphi_n)_{n \in \mathbb{N}}$ with $\varphi_0 = \mathbf{1}$ and eigenvalues
   $0 = \lambda_0 < \lambda_1 \le \lambda_2 \le \cdots \to \infty$
   (`exists_generator_spectral_sequence`).
2. **Variational characterizations of eigenfunctions**: Ky Fan minimum principles for the
   overdamped Langevin generator (`variational_form_generator`,
   `variational_form_generator_exists`, Theorem 1) and the reversible transfer operator
   (`variational_form_transfer`, Theorem 2).
3. **Slow collective-variable variational optimality**: objective `slowCVObjective`, generator
   reformulation `slowCVObjective_reformulation`, spectral-energy representation
   `slowCVObjective_eq_spectralEnergy`, Ky Fan lower bound `slowCVObjective_sum_ge`, and
   `IsLeast` attainment at leading eigenfunctions (`isLeast_slowCVObjective`, Proposition 1).
4. **Empirical loss functions and 1D Ornstein–Uhlenbeck witness**: `empiricalMean`,
   `empiricalCov`, `empiricalVar`, `generatorLoss`, `transferLoss`, and `ou_variational_witness`.

## Main declarations

* `Papers.arxiv_2307_00365.not_finiteDimensional_lp_gibbsMeasure`,
  `Papers.arxiv_2307_00365.exists_generator_spectral_sequence`.
* `Papers.arxiv_2307_00365.variational_form_generator`,
  `Papers.arxiv_2307_00365.variational_form_generator_exists`,
  `Papers.arxiv_2307_00365.variational_form_transfer`.
* `Papers.arxiv_2307_00365.slowCVObjective`,
  `Papers.arxiv_2307_00365.slowCVObjective_reformulation`,
  `Papers.arxiv_2307_00365.slowCVObjective_eq_spectralEnergy`,
  `Papers.arxiv_2307_00365.slowCVObjective_sum_ge`,
  `Papers.arxiv_2307_00365.isLeast_slowCVObjective`.
* `Papers.arxiv_2307_00365.empiricalMean`, `Papers.arxiv_2307_00365.empiricalCov`,
  `Papers.arxiv_2307_00365.empiricalVar`, `Papers.arxiv_2307_00365.generatorLoss`,
  `Papers.arxiv_2307_00365.transferLoss`, `Papers.arxiv_2307_00365.ou_variational_witness`.

## Source correspondence

`draft.tex` (`arXiv:2307.00365v1`):
* Section 2.2:
  * Eqs. (9a)–(9b) and Proposition 1: `slowCVObjective`, `slowCVObjective_reformulation`,
    `slowCVObjective_eq_spectralEnergy`, `slowCVObjective_sum_ge`, `isLeast_slowCVObjective`.
* Section 2.3:
  * Theorem 1 (`\label{thm-variational-form}`, eqs. (14)–(15)):
    `exists_generator_spectral_sequence`, `variational_form_generator`,
    `variational_form_generator_exists`.
  * Eq. (16): `empiricalMean`, `empiricalCov`, `empiricalVar`,
    `generatorLoss`, `generatorLoss_nonneg`, `generatorLoss_eq_of_orthonormal`.
  * Theorem 2 (`\label{thm-variational-form-transfer}`, eq. (17)): `variational_form_transfer`.
  * Eq. (18): `transferLoss`, `transferLoss_nonneg`,
    `transferLoss_eq_of_orthonormal`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff

namespace Papers.arxiv_2307_00365

/-! ### 1. Generator Spectral Sequence on $H^1(\mu) \hookrightarrow L^2(\mu)$ -/

section GeneratorSpectrum

private lemma ac_vol_gibbs {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    volume ≪ gibbsMeasure V β := by
  have hZ : 0 < gibbsPartition V β := gibbsPartition_pos hV h_int
  rw [gibbsMeasure_def, ProbabilityTheory.lebesgueDensityMeasure_def]
  exact MeasureTheory.absolutelyContinuous_withDensity_ofReal
    ((continuous_gibbsDensity hV).const_mul _).aemeasurable
    (ae_of_all volume fun x ↦ mul_pos (inv_pos.mpr hZ) (gibbsDensity_pos V β x))

private lemma hasSum_norm_sq_inner_basis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) (x : H) :
    HasSum (fun n ↦ ⟪b n, x⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
  have h := (innerSL ℝ x).hasSum (b.hasSum_repr x)
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun n ↦ ?_
  rw [innerSL_apply_apply, inner_smul_right, b.repr_apply_apply, real_inner_comm x (b n), sq]

/-- In positive spatial dimension `0 < d`, `Lp ℝ 2 (gibbsMeasure V β)` is infinite-dimensional.
-/
theorem not_finiteDimensional_lp_gibbsMeasure {d : ℕ} (hd : 0 < d)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (gibbsMeasure V β)) := by
  intro hfin
  let μ := gibbsMeasure V β
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure hV h_int
  set m : ℕ := Module.finrank ℝ (Lp ℝ 2 μ)
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let B : Fin (m + 1) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ ball ((3 * (k : ℝ)) • e₀) 1
  have hB_meas : ∀ k, MeasurableSet (B k) := fun _ ↦ measurableSet_ball
  have hB_lt : ∀ k, μ (B k) ≠ ⊤ := fun k ↦ (measure_lt_top μ (B k)).ne
  have hB_pos : ∀ k, 0 < μ (B k) := fun k ↦ by
    by_contra hle
    have h0 : μ (B k) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    exact (Metric.measure_ball_pos volume ((3 * (k : ℝ)) • e₀) zero_lt_one).ne'
      (ac_vol_gibbs hV h_int h0)
  have hB_disj : Pairwise fun j k ↦ Disjoint (B j) (B k) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro x hxj hxk
    rw [mem_ball] at hxj hxk
    have htri := dist_triangle ((3 * (j : ℝ)) • e₀) x ((3 * (k : ℝ)) • e₀)
    have hdist : dist ((3 * (j : ℝ)) • e₀) ((3 * (k : ℝ)) • e₀) = 3 * |(j : ℝ) - (k : ℝ)| := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs,
        show 3 * (j : ℝ) - 3 * (k : ℝ) = 3 * ((j : ℝ) - (k : ℝ)) by ring, abs_mul,
        abs_of_pos (by norm_num)]
    have hne : (j : ℝ) ≠ (k : ℝ) := Nat.cast_injective.ne (Fin.val_injective.ne hjk)
    have habs : 1 ≤ |(j : ℝ) - (k : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hlt)
        rw [abs_of_neg (by linarith)]
        linarith
      · have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hgt)
        rw [abs_of_pos (by linarith)]
        linarith
    have hcomm : dist x ((3 * (k : ℝ)) • e₀) = dist ((3 * (k : ℝ)) • e₀) x := dist_comm _ _
    rw [dist_comm] at hxj
    linarith
  let f : Fin (m + 1) → Lp ℝ 2 μ :=
    fun k ↦ MeasureTheory.indicatorConstLp 2 (hB_meas k) (hB_lt k) (1 : ℝ)
  have hf_ne : ∀ k, f k ≠ 0 := fun k hk ↦ by
    have hnorm : ‖f k‖ = ‖(1 : ℝ)‖ * (μ (B k)).toReal ^ (1 / (2 : ℝ≥0∞).toReal) :=
      MeasureTheory.norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top
    rw [hk, norm_zero, norm_one, one_mul] at hnorm
    have htoReal : 0 < (μ (B k)).toReal :=
      ENNReal.toReal_pos (hB_pos k).ne' (hB_lt k)
    exact (Real.rpow_pos_of_pos htoReal _).ne' hnorm.symm
  have hf_orth : ∀ j k, j ≠ k → ⟪f j, f k⟫_ℝ = 0 := fun j k hjk ↦ by
    rw [MeasureTheory.L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    have hj_coe : (f j : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] (B j).indicator (fun _ ↦ 1) :=
      MeasureTheory.indicatorConstLp_coeFn
    have hk_coe : (f k : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] (B k).indicator (fun _ ↦ 1) :=
      MeasureTheory.indicatorConstLp_coeFn
    filter_upwards [hj_coe, hk_coe] with x hxj hxk
    rw [hxj, hxk, RCLike.inner_apply, RCLike.conj_to_real]
    by_cases hx : x ∈ B j
    · have hxk' : x ∉ B k := Set.disjoint_left.mp (hB_disj hjk) hx
      simp [hx, hxk']
    · simp [hx]
  have hli : LinearIndependent ℝ f := linearIndependent_of_ne_zero_of_inner_eq_zero hf_ne hf_orth
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- Existence of an orthonormal eigenbasis $(\varphi_n)_{n \in \mathbb{N}}$ of $L^2(\mu)$ and
eigenvalues $0 = \lambda_0 < \lambda_1 \le \lambda_2 \le \cdots \to \infty$ for $-\mathcal{L}$
when the Sobolev embedding `WeightedH1.incl V β hV h_int` is compact and `0 < d`, with
$\varphi_0 = \mathbf{1}$ and Parseval spectral-energy identity
$\mathcal{E}(u) = \sum_{n=0}^\infty \lambda_n \langle \varphi_n, u \rangle_\mu^2$. -/
theorem exists_generator_spectral_sequence
    {d : ℕ} (hd : 0 < d) (V : EuclideanSpace ℝ (Fin d) → ℝ) {β : ℝ} (hβ : 0 < β)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (hJ : IsCompactOperator (WeightedH1.incl V β hV h_int)) :
    ∃ (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (gibbsMeasure V β)))
      (lam : ℕ → ℝ) (eigvec : ℕ → WeightedH1 V β hV h_int),
      φ 0 = constOneGibbsLp V β hV h_int ∧
      lam 0 = 0 ∧
      (∀ n, 0 ≤ lam n) ∧
      0 < lam 1 ∧
      Monotone lam ∧
      Tendsto lam atTop atTop ∧
      (∀ n, (eigvec n).val = φ n) ∧
      (∀ (n : ℕ) (v : WeightedH1 V β hV h_int),
        WeightedH1.dirichletForm (eigvec n) v = lam n * ⟪φ n, v.val⟫_ℝ) ∧
      (∀ u : WeightedH1 V β hV h_int,
        HasSum (fun n ↦ lam n * ⟪φ n, u.val⟫_ℝ ^ 2) (WeightedH1.dirichletEnergy u)) ∧
      (∀ u : WeightedH1 V β hV h_int,
        φ.spectralEnergy lam u.val = WeightedH1.dirichletEnergy u) := by
  let μ := gibbsMeasure V β
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure hV h_int
  obtain ⟨b₀, mu, ev₀, _hmu_pos, hmu_mono, hmu_tend, hJeq₀, heig₀, hsum₀, _⟩ :=
    (WeightedH1.isCoercive_shiftedForm V hβ hV h_int).exists_hilbertBasis_nat_spectralEnergy
      hJ (WeightedH1.denseRange_incl V β hV h_int) (WeightedH1.injective_incl V β hV h_int)
      (WeightedH1.shiftedForm_comm hV h_int)
      (not_finiteDimensional_lp_gibbsMeasure hd V β hV h_int)
  let lam : ℕ → ℝ := fun n ↦ mu n - 1
  have hJev₀ : ∀ n, (ev₀ n).val = b₀ n := fun n ↦ by simpa using hJeq₀ n
  have heig_dir : ∀ (n : ℕ) (v : WeightedH1 V β hV h_int),
      WeightedH1.dirichletForm (ev₀ n) v = lam n * ⟪b₀ n, v.val⟫_ℝ := fun n v ↦ by
    have h := heig₀ n v
    rw [WeightedH1.shiftedForm_apply, WeightedH1.incl_apply, WeightedH1.incl_apply, hJev₀ n] at h
    dsimp only [lam]
    linarith
  have hlam_eq_en : ∀ n, lam n = WeightedH1.dirichletEnergy (ev₀ n) := fun n ↦ by
    have h := heig_dir n (ev₀ n)
    rw [WeightedH1.dirichletForm_self, hJev₀ n, real_inner_self_eq_norm_sq,
      b₀.orthonormal.1 n, one_pow, mul_one] at h
    exact h.symm
  have hlam_nn : ∀ n, 0 ≤ lam n := fun n ↦ by
    rw [hlam_eq_en n]
    exact WeightedH1.dirichletEnergy_nonneg hβ.le (ev₀ n)
  have hlam_mono : Monotone lam := fun m n hmn ↦ sub_le_sub_right (hmu_mono hmn) 1
  have hlam_tend : Tendsto lam atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) hmu_tend
  have hsum_dir₀ : ∀ u : WeightedH1 V β hV h_int,
      HasSum (fun n ↦ lam n * ⟪b₀ n, u.val⟫_ℝ ^ 2) (WeightedH1.dirichletEnergy u) := by
    intro u
    have hB_sum := hsum₀ u
    rw [WeightedH1.shiftedForm_apply, WeightedH1.dirichletForm_self, WeightedH1.incl_apply,
      real_inner_self_eq_norm_sq] at hB_sum
    have hP : HasSum (fun n ↦ ⟪b₀ n, u.val⟫_ℝ ^ 2) (‖u.val‖ ^ 2) :=
      hasSum_norm_sq_inner_basis b₀ u.val
    have hsub := hB_sum.sub hP
    have hlim : (WeightedH1.dirichletEnergy u + ‖u.val‖ ^ 2) - ‖u.val‖ ^ 2 =
        WeightedH1.dirichletEnergy u := by ring
    rw [hlim] at hsub
    refine hsub.congr_fun fun n ↦ ?_
    dsimp only [lam]
    ring
  let u₀ : WeightedH1 V β hV h_int := WeightedH1.constOne V β hV h_int
  have hu₀_en : WeightedH1.dirichletEnergy u₀ = 0 := by
    simp [u₀, WeightedH1.dirichletEnergy_def]
  have hu₀_zero_term : ∀ n, lam n * ⟪b₀ n, u₀.val⟫_ℝ ^ 2 = 0 := by
    have h0 : HasSum (fun n ↦ lam n * ⟪b₀ n, u₀.val⟫_ℝ ^ 2) 0 := by
      simpa [hu₀_en] using hsum_dir₀ u₀
    exact congrFun ((hasSum_zero_iff_of_nonneg fun n ↦ mul_nonneg (hlam_nn n) (sq_nonneg _)).mp h0)
  have hkernel_kill : ∀ m n : ℕ, m ≠ n → lam m = 0 → lam n = 0 →
      ⟪b₀ n, u₀.val⟫_ℝ = 0 := by
    intro m n hmn hm hn
    have hgm : (ev₀ m).grad = 0 := by
      have hm_en := hlam_eq_en m
      rw [hm, WeightedH1.dirichletEnergy_def, eq_comm, mul_eq_zero] at hm_en
      rcases hm_en with hinv | hsq
      · exact absurd hinv (inv_pos.mpr hβ).ne'
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hgn : (ev₀ n).grad = 0 := by
      have hn_en := hlam_eq_en n
      rw [hn, WeightedH1.dirichletEnergy_def, eq_comm, mul_eq_zero] at hn_en
      rcases hn_en with hinv | hsq
      · exact absurd hinv (inv_pos.mpr hβ).ne'
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    let w : WeightedH1 V β hV h_int :=
      ⟪b₀ n, u₀.val⟫_ℝ • ev₀ m - ⟪b₀ m, u₀.val⟫_ℝ • ev₀ n
    have hw_grad : w.grad = 0 := by
      have h1 : (⟪b₀ n, u₀.val⟫_ℝ • ev₀ m - ⟪b₀ m, u₀.val⟫_ℝ • ev₀ n).grad =
          ⟪b₀ n, u₀.val⟫_ℝ • (ev₀ m).grad - ⟪b₀ m, u₀.val⟫_ℝ • (ev₀ n).grad := rfl
      rw [show w = _ from rfl, h1, hgm, hgn, smul_zero, smul_zero, sub_zero]
    have hw_en : WeightedH1.dirichletEnergy w = 0 := by
      rw [WeightedH1.dirichletEnergy_def, hw_grad, norm_zero, sq, mul_zero, mul_zero]
    have hwv : (w.val : Lp ℝ 2 μ) = ⟪b₀ n, u₀.val⟫_ℝ • b₀ m - ⟪b₀ m, u₀.val⟫_ℝ • b₀ n := by
      have h1 : (⟪b₀ n, u₀.val⟫_ℝ • ev₀ m - ⟪b₀ m, u₀.val⟫_ℝ • ev₀ n).val =
          ⟪b₀ n, u₀.val⟫_ℝ • (ev₀ m).val - ⟪b₀ m, u₀.val⟫_ℝ • (ev₀ n).val := rfl
      rw [show w = _ from rfl, h1, hJev₀ m, hJev₀ n]
    have hw_orth : ⟪constOneGibbsLp V β hV h_int, w.val⟫_ℝ = 0 := by
      change ⟪u₀.val, w.val⟫_ℝ = 0
      rw [hwv, inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_comm u₀.val (b₀ m), real_inner_comm u₀.val (b₀ n)]
      ring
    have hw_zero := WeightedH1.eq_zero_of_dirichletEnergy_eq_zero hβ hV h_int hw_en hw_orth
    have hval_zero : ⟪b₀ n, u₀.val⟫_ℝ • b₀ m - ⟪b₀ m, u₀.val⟫_ℝ • b₀ n = 0 := by
      have h := congrArg WeightedH1.val hw_zero
      change w.val = 0 at h
      rwa [hwv] at h
    have hin := congrArg (fun z : Lp ℝ 2 μ ↦ ⟪b₀ m, z⟫_ℝ) hval_zero
    rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq, b₀.orthonormal.1 m, one_pow, mul_one,
      orthonormal_iff_ite.mp b₀.orthonormal m n, ite_eq_right_iff.mpr fun h ↦ absurd h hmn,
      mul_zero, sub_zero] at hin
    exact hin
  have hlam1_pos : 0 < lam 1 := by
    by_contra hle
    push Not at hle
    have hlam1_0 : lam 1 = 0 := le_antisymm hle (hlam_nn 1)
    have hlam0_0 : lam 0 = 0 := le_antisymm ((hlam_mono zero_le_one).trans hle) (hlam_nn 0)
    have hcoord_zero : ∀ n, ⟪b₀ n, u₀.val⟫_ℝ = 0 := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact hkernel_kill 1 0 one_ne_zero hlam1_0 hlam0_0
      · rcases eq_or_ne (lam n) 0 with hln | hln
        · exact hkernel_kill 0 n hn0.symm hlam0_0 hln
        · have hsq0 : ⟪b₀ n, u₀.val⟫_ℝ ^ 2 = 0 :=
            (mul_eq_zero.mp (hu₀_zero_term n)).resolve_left hln
          exact sq_eq_zero_iff.mp hsq0
    have hnorm1 : ‖u₀.val‖ ^ 2 = 1 := by
      simp [u₀, norm_constOneGibbsLp]
    have hnorm0 : ‖u₀.val‖ ^ 2 = 0 := by
      have hP := hasSum_norm_sq_inner_basis b₀ u₀.val
      simp_rw [hcoord_zero, sq, mul_zero] at hP
      simpa using hP.unique hasSum_zero
    linarith
  have hlam0_0 : lam 0 = 0 := by
    by_contra hne
    have hlam0_pos : 0 < lam 0 := lt_of_le_of_ne (hlam_nn 0) (Ne.symm hne)
    have hcoord_zero : ∀ n, ⟪b₀ n, u₀.val⟫_ℝ = 0 := fun n ↦ by
      have hln : lam n ≠ 0 := (lt_of_lt_of_le hlam0_pos (hlam_mono (Nat.zero_le n))).ne'
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hu₀_zero_term n)).resolve_left hln)
    have hnorm1 : ‖u₀.val‖ ^ 2 = 1 := by simp [u₀, norm_constOneGibbsLp]
    have hnorm0 : ‖u₀.val‖ ^ 2 = 0 := by
      have hP := hasSum_norm_sq_inner_basis b₀ u₀.val
      simp_rw [hcoord_zero, sq, mul_zero] at hP
      simpa using hP.unique hasSum_zero
    linarith
  have htail_zero : ∀ k : ℕ, ⟪b₀ (k + 1), u₀.val⟫_ℝ = 0 := fun k ↦ by
    have hpos : 0 < lam (k + 1) := lt_of_lt_of_le hlam1_pos (hlam_mono (by omega))
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hu₀_zero_term (k + 1))).resolve_left hpos.ne')
  let s : ℝ := ⟪b₀ 0, u₀.val⟫_ℝ
  have hu₀_repr : u₀.val = s • b₀ 0 := by
    have hr := b₀.hasSum_repr u₀.val
    have hb0 : b₀.repr u₀.val 0 = s := b₀.repr_apply_apply u₀.val 0
    have honly0 : HasSum (fun n ↦ b₀.repr u₀.val n • b₀ n) (s • b₀ 0) := by
      rw [← hb0]
      refine hasSum_single (f := fun n ↦ b₀.repr u₀.val n • b₀ n) 0 fun n hn ↦ ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [b₀.repr_apply_apply, htail_zero k, zero_smul]
    simpa [s, b₀.repr_apply_apply] using hr.unique honly0
  have hs_sq : s ^ 2 = 1 := by
    have h1 : ‖u₀.val‖ ^ 2 = 1 := by simp [u₀, norm_constOneGibbsLp]
    rw [hu₀_repr, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, b₀.orthonormal.1 0, one_pow,
      mul_one] at h1
    exact h1
  have hb₀0_eq : b₀ 0 = s • u₀.val := by
    rw [hu₀_repr, smul_smul, ← sq, hs_sq, one_smul]
  let eigvec : ℕ → WeightedH1 V β hV h_int := fun n ↦ if n = 0 then u₀ else ev₀ n
  let φ_vec : ℕ → Lp ℝ 2 μ := fun n ↦ (eigvec n).val
  have hφ_orth : Orthonormal ℝ φ_vec := by
    rw [orthonormal_iff_ite]
    intro m n
    rcases m with _ | m <;> rcases n with _ | n
    · change ⟪u₀.val, u₀.val⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, WeightedH1.constOne_val, norm_constOneGibbsLp, one_pow]
    · change ⟪u₀.val, (ev₀ (n + 1)).val⟫_ℝ = 0
      rw [hJev₀ (n + 1), real_inner_comm, htail_zero n]
    · change ⟪(ev₀ (m + 1)).val, u₀.val⟫_ℝ = 0
      rw [hJev₀ (m + 1), htail_zero m]
    · change ⟪(ev₀ (m + 1)).val, (ev₀ (n + 1)).val⟫_ℝ = if m + 1 = n + 1 then 1 else 0
      rw [hJev₀ (m + 1), hJev₀ (n + 1)]
      exact orthonormal_iff_ite.mp b₀.orthonormal (m + 1) (n + 1)
  have hφ_span : ⊤ ≤ (Submodule.span ℝ (Set.range φ_vec)).topologicalClosure := by
    have hsub : Submodule.span ℝ (Set.range b₀) ≤ Submodule.span ℝ (Set.range φ_vec) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, rfl⟩
      rcases n with _ | n
      · rw [hb₀0_eq]
        exact Submodule.smul_mem _ s (Submodule.subset_span ⟨0, by simp [φ_vec, eigvec]⟩)
      · exact Submodule.subset_span ⟨n + 1, by simp [φ_vec, eigvec, hJev₀]⟩
    have hcl := Submodule.topologicalClosure_mono hsub
    rwa [b₀.dense_span] at hcl
  let φ : HilbertBasis ℕ ℝ (Lp ℝ 2 μ) := HilbertBasis.mk hφ_orth hφ_span
  have hφ_coe : ∀ n, φ n = φ_vec n := fun n ↦ congrFun (HilbertBasis.coe_mk hφ_orth hφ_span) n
  have hφ0 : φ 0 = constOneGibbsLp V β hV h_int := by
    rw [hφ_coe 0]; simp [φ_vec, eigvec, u₀]
  have heig_val : ∀ n, (eigvec n).val = φ n := fun n ↦ (hφ_coe n).symm
  have heig_dir' : ∀ (n : ℕ) (v : WeightedH1 V β hV h_int),
      WeightedH1.dirichletForm (eigvec n) v = lam n * ⟪φ n, v.val⟫_ℝ := fun n v ↦ by
    rcases n with _ | n
    · simp [eigvec, u₀, WeightedH1.dirichletForm_def, hlam0_0]
    · simp only [eigvec, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        hφ_coe (n + 1), φ_vec, hJev₀ (n + 1)]
      exact heig_dir (n + 1) v
  have hsum_dir : ∀ u : WeightedH1 V β hV h_int,
      HasSum (fun n ↦ lam n * ⟪φ n, u.val⟫_ℝ ^ 2) (WeightedH1.dirichletEnergy u) := fun u ↦ by
    refine (hsum_dir₀ u).congr_fun fun n ↦ ?_
    rcases n with _ | n
    · simp [hlam0_0]
    · simp [hφ_coe (n + 1), φ_vec, eigvec, hJev₀ (n + 1)]
  exact ⟨φ, lam, eigvec, hφ0, hlam0_0, hlam_nn, hlam1_pos, hlam_mono, hlam_tend,
    heig_val, heig_dir', hsum_dir, fun u ↦ (hsum_dir u).tsum_eq⟩

end GeneratorSpectrum

/-! ### 2. Variational Characterizations for Generator and Transfer Operator (Theorems 1 & 2) -/

section VariationalPrinciples

/-- **Variational characterization of the overdamped Langevin generator eigenvalues**
(`arXiv:2307.00365v1`, Theorem 1): for any $k \in \mathbb{N}$ and non-increasing nonnegative
weights $w_0 \ge \dots \ge w_{k-1} \ge 0$, the weighted sum
$\sum_{i=0}^{k-1} w_i \lambda_{i+1}$ is the minimum of
$\sum_{i=0}^{k-1} w_i \mathcal{E}(f_i)$ over mean-zero $L^2(\mu)$-orthonormal families
$f_0, \dots, f_{k-1} \in H^1(\mu)$, attained at $f_i = \varphi_{i+1}$. -/
theorem variational_form_generator
    {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (gibbsMeasure V β)))
    (lam : ℕ → ℝ) (eigvec : ℕ → WeightedH1 V β hV h_int)
    (hφ0 : φ 0 = constOneGibbsLp V β hV h_int)
    (hmono : Monotone lam)
    (heig_val : ∀ n, (eigvec n).val = φ n)
    (heig_en : ∀ u : WeightedH1 V β hV h_int,
      HasSum (fun n ↦ lam n * ⟪φ n, u.val⟫_ℝ ^ 2) (WeightedH1.dirichletEnergy u))
    {k : ℕ} {w : Fin k → ℝ} (hw_anti : Antitone w) (hw_nonneg : ∀ i, 0 ≤ w i) :
    IsLeast
      { s : ℝ | ∃ f : Fin k → WeightedH1 V β hV h_int,
        (∀ i, ∫ x, (f i).val x ∂(gibbsMeasure V β) = 0) ∧
        (∀ i j, ⟪(f i).val, (f j).val⟫_ℝ = if i = j then 1 else 0) ∧
        s = ∑ i : Fin k, w i * WeightedH1.dirichletEnergy (f i) }
      (∑ i : Fin k, w i * lam (i.1 + 1)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun i : Fin k ↦ eigvec (i.1 + 1), fun i ↦ ?_, fun i j ↦ ?_, ?_⟩
    · rw [← inner_constOneGibbsLp_left V β hV h_int, ← hφ0, heig_val (i.1 + 1),
        orthonormal_iff_ite.mp φ.orthonormal 0 (i.1 + 1),
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero i.1).symm]
    · rw [heig_val (i.1 + 1), heig_val (j.1 + 1)]
      classical
      rw [orthonormal_iff_ite.mp φ.orthonormal (i.1 + 1) (j.1 + 1)]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (Fin.ext (Nat.succ.inj h1)) h2
      · subst h2; exact absurd rfl h1
      · rfl
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← (heig_en (eigvec (i.1 + 1))).tsum_eq]
      simp_rw [heig_val (i.1 + 1)]
      exact (congrArg (w i * ·) (φ.spectralEnergy_basis lam (i.1 + 1))).symm
  · rintro _ ⟨f, hf_mean, hf_orth, rfl⟩
    have hu_orth : Orthonormal ℝ (fun i ↦ (f i).val) :=
      orthonormal_iff_ite.mpr hf_orth
    have hu_zero : ∀ i, ⟪φ 0, (f i).val⟫_ℝ = 0 := fun i ↦ by
      rw [hφ0, inner_constOneGibbsLp_left V β hV h_int, hf_mean i]
    have hu_en : ∀ i, φ.HasFiniteSpectralEnergy lam ((f i).val) :=
      fun i ↦ (heig_en (f i)).summable
    have hle := φ.kyFan_sum_le_spectralEnergy_orth_zero hmono hw_anti hw_nonneg
      hu_orth hu_zero hu_en
    refine hle.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [← (heig_en (f i)).tsum_eq]
    rfl

/-- Existential form of Theorem 1 directly from `0 < d`, `0 < β`, and compactness of
`WeightedH1.incl V β hV h_int`. -/
theorem variational_form_generator_exists
    {d : ℕ} (hd : 0 < d) (V : EuclideanSpace ℝ (Fin d) → ℝ) {β : ℝ} (hβ : 0 < β)
    (hV : Continuous V) (h_int : Integrable (gibbsDensity V β) volume)
    (hJ : IsCompactOperator (WeightedH1.incl V β hV h_int)) :
    ∃ (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (gibbsMeasure V β))) (lam : ℕ → ℝ),
      φ 0 = constOneGibbsLp V β hV h_int ∧
      lam 0 = 0 ∧ 0 < lam 1 ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      ∀ (k : ℕ) (w : Fin k → ℝ), Antitone w → (∀ i, 0 ≤ w i) →
        IsLeast
          { s : ℝ | ∃ f : Fin k → WeightedH1 V β hV h_int,
            (∀ i, ∫ x, (f i).val x ∂(gibbsMeasure V β) = 0) ∧
            (∀ i j, ⟪(f i).val, (f j).val⟫_ℝ = if i = j then 1 else 0) ∧
            s = ∑ i : Fin k, w i * WeightedH1.dirichletEnergy (f i) }
          (∑ i : Fin k, w i * lam (i.1 + 1)) := by
  obtain ⟨φ, lam, eigvec, hφ0, hlam0, _, hlam1, hmono, htend, heig_val, _, heig_en, _⟩ :=
    exists_generator_spectral_sequence hd V hβ hV h_int hJ
  exact ⟨φ, lam, hφ0, hlam0, hlam1, hmono, htend, fun k w hw_anti hw_nn ↦
    variational_form_generator hV h_int φ lam eigvec hφ0 hmono heig_val heig_en
      hw_anti hw_nn⟩

/-- **Variational characterization of the reversible transfer operator eigenvalues**
(`arXiv:2307.00365v1`, Theorem 2): for any $k \in \mathbb{N}$ and non-increasing nonnegative
weights $w_0 \ge \dots \ge w_{k-1} \ge 0$, the weighted sum
$\sum_{i=0}^{k-1} w_i (1 - \nu_{i+1})$ is the minimum of
$\sum_{i=0}^{k-1} w_i \mathcal{E}_\tau(f_i)$ over mean-zero $L^2(\mu)$-orthonormal families
$f_0, \dots, f_{k-1} \in L^2(\mu)$, attained at $f_i = \varphi_{i+1}$. -/
theorem variational_form_transfer
    {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsTransitionDensity p) (hdb : IsDetailedBalance p π)
    (hπ_meas : Measurable π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume)
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π)))
    (hφ0 : φ 0 = constOneLp π hπ_pos hπ_int) (nu : ℕ → ℝ)
    (hnu_anti : Antitone nu)
    (heig : ∀ n : ℕ, transferCLM p π hp hdb hπ_meas hπ_pos hπ_int (φ n) = nu n • φ n)
    {k : ℕ} {w : Fin k → ℝ} (hw_anti : Antitone w) (hw_nonneg : ∀ i, 0 ≤ w i) :
    IsLeast
      { s : ℝ | ∃ f : Fin k → Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π),
        (∀ i, ∫ x, f i x ∂(ProbabilityTheory.lebesgueDensityMeasure π) = 0) ∧
        (∀ i j, ⟪f i, f j⟫_ℝ = if i = j then 1 else 0) ∧
        s = ∑ i : Fin k, w i * transferEnergy p π (f i) }
      (∑ i : Fin k, w i * (1 - nu (i.1 + 1))) := by
  let T := transferCLM p π hp hdb hπ_meas hπ_pos hπ_int
  have hT : IsSelfAdjoint T := isSelfAdjoint_transferCLM p π hp hdb hπ_meas hπ_pos hπ_int
  have hky := hT.isLeast_kyFan_one_sub_orth_zero φ nu heig hnu_anti hw_anti hw_nonneg
  have hset :
      { s : ℝ | ∃ f : Fin k → Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π),
        (∀ i, ∫ x, f i x ∂(ProbabilityTheory.lebesgueDensityMeasure π) = 0) ∧
        (∀ i j, ⟪f i, f j⟫_ℝ = if i = j then 1 else 0) ∧
        s = ∑ i : Fin k, w i * transferEnergy p π (f i) } =
      { s : ℝ | ∃ u : Fin k → Lp ℝ 2 (ProbabilityTheory.lebesgueDensityMeasure π),
        Orthonormal ℝ u ∧ (∀ i, ⟪φ 0, u i⟫_ℝ = 0) ∧
        s = ∑ i : Fin k, w i * ⟪(1 - T) (u i), u i⟫_ℝ } := by
    ext s
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, hf_mean, hf_orth, rfl⟩
      refine ⟨f, orthonormal_iff_ite.mpr hf_orth, fun i ↦ ?_, Finset.sum_congr rfl fun i _ ↦ ?_⟩
      · rw [hφ0, inner_constOneLp_left π hπ_pos hπ_int, hf_mean i]
      · rw [transferEnergy_lp_eq_inner_sub p π hp hdb hπ_meas hπ_pos hπ_int (f i)]
        rfl
    · rintro ⟨u, hu_orth, hu_zero, rfl⟩
      refine ⟨u, fun i ↦ ?_, orthonormal_iff_ite.mp hu_orth,
        Finset.sum_congr rfl fun i _ ↦ ?_⟩
      · rw [← inner_constOneLp_left π hπ_pos hπ_int, ← hφ0, hu_zero i]
      · rw [transferEnergy_lp_eq_inner_sub p π hp hdb hπ_meas hπ_pos hπ_int (u i)]
        rfl
  rwa [hset]

end VariationalPrinciples

/-! ### 3. Slow Collective-Variable Variational Optimality (Proposition 1) -/

section SlowCollectiveVariables

/-- Slow collective-variable variational objective
$\sum_{i=0}^{k-1} w_i \int_{\mathbb{R}^d}
\big(|\mathcal{L}\xi_i(x)|^2 + |\nabla\xi_i(x)|^2\big)\,\mathrm{d}\mu(x)$
(`arXiv:2307.00365v1`, Eq. (9a)). -/
def slowCVObjective {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) {k : ℕ}
    (w : Fin k → ℝ) (ξ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : Fin k, w i *
    ∫ x, (langevinGenerator V β (ξ i) x ^ 2 + ‖ProbabilityTheory.eucGrad (ξ i) x‖ ^ 2)
      ∂(gibbsMeasure V β)

/-- Definitional unfolding of `slowCVObjective`. -/
theorem slowCVObjective_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) {k : ℕ}
    (w : Fin k → ℝ) (ξ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    slowCVObjective V β w ξ =
      ∑ i : Fin k, w i *
        ∫ x, (langevinGenerator V β (ξ i) x ^ 2 + ‖ProbabilityTheory.eucGrad (ξ i) x‖ ^ 2)
          ∂(gibbsMeasure V β) :=
  rfl

/-- Pointwise evaluation of `slowCVObjective`. -/
@[simp, grind =]
theorem slowCVObjective_apply {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) {k : ℕ}
    (w : Fin k → ℝ) (ξ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    slowCVObjective V β w ξ =
      ∑ i : Fin k, w i *
        ∫ x, (langevinGenerator V β (ξ i) x ^ 2 + ‖ProbabilityTheory.eucGrad (ξ i) x‖ ^ 2)
          ∂(gibbsMeasure V β) :=
  rfl

/-- Generator reformulation of `slowCVObjective` (`arXiv:2307.00365v1`, Eq. (9b)):
$\int (|\mathcal{L}\xi_i|^2 + |\nabla\xi_i|^2)\,\mathrm{d}\mu =
\int (\mathcal{L}(\mathcal{L}\xi_i) + \beta(-\mathcal{L}\xi_i))\,\xi_i\,\mathrm{d}\mu$. -/
theorem slowCVObjective_reformulation
    {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 3 V)
    {β : ℝ} (hβ : 0 < β) (h_int : Integrable (gibbsDensity V β) volume)
    {k : ℕ} (w : Fin k → ℝ) (ξ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)
    (hξ : ∀ i, ContDiff ℝ 4 (ξ i))
    (hξ_mem : ∀ i, MemLp (ξ i) 2 (gibbsMeasure V β))
    (hξ_grad : ∀ i, MemLp (ProbabilityTheory.eucGrad (ξ i)) 2 (gibbsMeasure V β))
    (hξ_gen : ∀ i, MemLp (langevinGenerator V β (ξ i)) 2 (gibbsMeasure V β))
    (hξ_grad_gen : ∀ i,
      MemLp (ProbabilityTheory.eucGrad (langevinGenerator V β (ξ i))) 2 (gibbsMeasure V β))
    (hξ_gen2 : ∀ i,
      MemLp (langevinGenerator V β (langevinGenerator V β (ξ i))) 2 (gibbsMeasure V β)) :
    slowCVObjective V β w ξ =
      ∑ i : Fin k, w i *
        ∫ x, (langevinGenerator V β (langevinGenerator V β (ξ i)) x +
            β * (-langevinGenerator V β (ξ i) x)) * ξ i x
          ∂(gibbsMeasure V β) := by
  let μ := gibbsMeasure V β
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure hV.continuous h_int
  rw [slowCVObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (w i * ·) ?_
  have h2 : ContDiff ℝ 2 (ξ i) := (hξ i).of_le (by norm_num)
  have hg2 : ContDiff ℝ 2 (langevinGenerator V β (ξ i)) :=
    contDiff_langevinGenerator (n := 2) hV (hξ i)
  have hsymm := integral_neg_langevinGenerator_mul_symm (hV.of_le (by norm_num)) hβ h_int hg2 h2
    (hξ_gen i) (hξ_grad_gen i) (hξ_gen2 i) (hξ_mem i) (hξ_grad i) (hξ_gen i)
  have hsq : ∫ x, langevinGenerator V β (ξ i) x ^ 2 ∂μ =
      ∫ x, langevinGenerator V β (langevinGenerator V β (ξ i)) x * ξ i x ∂μ := by
    have hl : ∫ x, langevinGenerator V β (ξ i) x ^ 2 ∂μ =
        - ∫ x, langevinGenerator V β (ξ i) x * (-langevinGenerator V β (ξ i) x) ∂μ := by
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have hr : ∫ x, langevinGenerator V β (langevinGenerator V β (ξ i)) x * ξ i x ∂μ =
        - ∫ x, (-langevinGenerator V β (langevinGenerator V β (ξ i)) x) * ξ i x ∂μ := by
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    rw [hl, hr, hsymm]
  have hdir := integral_neg_langevinGenerator_mul_self (hV.of_le (by norm_num)) hβ h_int h2
    (hξ_mem i) (hξ_grad i) (hξ_gen i)
  have hgrad_int : ∫ x, ‖ProbabilityTheory.eucGrad (ξ i) x‖ ^ 2 ∂μ =
      ∫ x, (β * (-langevinGenerator V β (ξ i) x)) * ξ i x ∂μ := by
    have hmul := congrArg (β * ·) hdir
    rw [generatorEnergy_def, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at hmul
    rw [← hmul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hi1 : Integrable (fun x ↦ langevinGenerator V β (ξ i) x ^ 2) μ :=
    (hξ_gen i).integrable_sq
  have hi2 : Integrable (fun x ↦ ‖ProbabilityTheory.eucGrad (ξ i) x‖ ^ 2) μ :=
    (hξ_grad i).norm.integrable_sq
  have hj1 : Integrable (fun x ↦ langevinGenerator V β (langevinGenerator V β (ξ i)) x * ξ i x)
      μ :=
    memLp_one_iff_integrable.mp ((hξ_gen2 i).mul (hξ_mem i))
  have hj2 : Integrable (fun x ↦ (β * (-langevinGenerator V β (ξ i) x)) * ξ i x) μ :=
    memLp_one_iff_integrable.mp (((hξ_gen i).neg.const_mul β).mul (hξ_mem i))
  rw [integral_add hi1 hi2, hsq, hgrad_int, ← integral_add hj1 hj2]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

/-- Spectral-energy representation of a single term of `slowCVObjective`
(`arXiv:2307.00365v1`, Proposition 1 proof):
$\int_{\mathbb{R}^d} \big(|\mathcal{L}f|^2 + |\nabla f|^2\big)\,\mathrm{d}\mu =
\sum_{n=0}^\infty (\lambda_n^2 + \beta \lambda_n)\,\langle \varphi_n, f \rangle_\mu^2$. -/
theorem hasSum_slowCV_term
    {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    {β : ℝ} (hβ : 0 < β) (h_int : Integrable (gibbsDensity V β) volume)
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (gibbsMeasure V β)))
    (lam : ℕ → ℝ) (eigvec : ℕ → WeightedH1 V β hV.continuous h_int)
    (heig_val : ∀ n, (eigvec n).val = φ n)
    (heig_dir : ∀ (n : ℕ) (v : WeightedH1 V β hV.continuous h_int),
      WeightedH1.dirichletForm (eigvec n) v = lam n * ⟪φ n, v.val⟫_ℝ)
    (heig_en : ∀ u : WeightedH1 V β hV.continuous h_int,
      HasSum (fun n ↦ lam n * ⟪φ n, u.val⟫_ℝ ^ 2) (WeightedH1.dirichletEnergy u))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_mem : MemLp f 2 (gibbsMeasure V β))
    (hf_grad : MemLp (ProbabilityTheory.eucGrad f) 2 (gibbsMeasure V β))
    (hf_gen : MemLp (langevinGenerator V β f) 2 (gibbsMeasure V β)) :
    HasSum
      (fun n ↦ (lam n ^ 2 + β * lam n) * ⟪φ n, hf_mem.toLp f⟫_ℝ ^ 2)
      (∫ x, (langevinGenerator V β f x ^ 2 + ‖ProbabilityTheory.eucGrad f x‖ ^ 2)
        ∂(gibbsMeasure V β)) := by
  let μ := gibbsMeasure V β
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure hV.continuous h_int
  let u := WeightedH1.ofSmooth hV.continuous h_int f (hf.of_le one_le_two) hf_mem hf_grad
  let gLp := hf_gen.neg.toLp (-langevinGenerator V β f)
  have hinner_gen : ∀ n : ℕ, ⟪φ n, gLp⟫_ℝ = lam n * ⟪φ n, hf_mem.toLp f⟫_ℝ := fun n ↦ by
    have hibp := WeightedH1.dirichletForm_ofSmooth_eq hV hβ h_int f hf hf_mem hf_grad hf_gen
      (eigvec n)
    rw [WeightedH1.dirichletForm_comm, heig_dir n u, heig_val n] at hibp
    rw [real_inner_comm]
    exact hibp.symm
  have hparseval_gen : HasSum (fun n ↦ ⟪φ n, gLp⟫_ℝ ^ 2) (‖gLp‖ ^ 2) :=
    hasSum_norm_sq_inner_basis φ gLp
  have hnorm_gLp : ‖gLp‖ ^ 2 = ∫ x, langevinGenerator V β f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_toLp _ hf_gen.neg]
    refine integral_congr_ae ?_
    filter_upwards [hf_gen.neg.coeFn_toLp] with x hx
    rw [hx, Pi.neg_apply, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  have hsum1 : HasSum (fun n ↦ lam n ^ 2 * ⟪φ n, hf_mem.toLp f⟫_ℝ ^ 2)
      (∫ x, langevinGenerator V β f x ^ 2 ∂μ) := by
    rw [← hnorm_gLp]
    refine hparseval_gen.congr_fun fun n ↦ ?_
    rw [hinner_gen n]
    ring
  have hgrad_en : β * WeightedH1.dirichletEnergy u =
      ∫ x, ‖ProbabilityTheory.eucGrad f x‖ ^ 2 ∂μ := by
    rw [WeightedH1.dirichletEnergy_ofSmooth_eq hV.continuous h_int f (hf.of_le one_le_two)
        hf_mem hf_grad,
      generatorEnergy_def, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  have hsum2 : HasSum (fun n ↦ (β * lam n) * ⟪φ n, hf_mem.toLp f⟫_ℝ ^ 2)
      (∫ x, ‖ProbabilityTheory.eucGrad f x‖ ^ 2 ∂μ) := by
    rw [← hgrad_en]
    refine ((heig_en u).mul_left β).congr_fun fun n ↦ ?_
    dsimp only [u]
    rw [WeightedH1.ofSmooth_val]
    ring
  have hadd := hsum1.add hsum2
  have hi1 : Integrable (fun x ↦ langevinGenerator V β f x ^ 2) μ := hf_gen.integrable_sq
  have hi2 : Integrable (fun x ↦ ‖ProbabilityTheory.eucGrad f x‖ ^ 2) μ :=
    hf_grad.norm.integrable_sq
  rw [← integral_add hi1 hi2] at hadd
  refine hadd.congr_fun fun n ↦ ?_
  ring

/-- Ky Fan lower bound for `slowCVObjective` over mean-zero $L^2(\mu)$-orthonormal smooth CV
families (`arXiv:2307.00365v1`, Proposition 1). -/
theorem slowCVObjective_sum_ge
    {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    {β : ℝ} (hβ : 0 < β) (h_int : Integrable (gibbsDensity V β) volume)
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (gibbsMeasure V β)))
    (lam : ℕ → ℝ) (eigvec : ℕ → WeightedH1 V β hV.continuous h_int)
    (hφ0 : φ 0 = constOneGibbsLp V β hV.continuous h_int)
    (hlam_nn : ∀ n, 0 ≤ lam n) (hmono : Monotone lam)
    (heig_val : ∀ n, (eigvec n).val = φ n)
    (heig_dir : ∀ (n : ℕ) (v : WeightedH1 V β hV.continuous h_int),
      WeightedH1.dirichletForm (eigvec n) v = lam n * ⟪φ n, v.val⟫_ℝ)
    (heig_en : ∀ u : WeightedH1 V β hV.continuous h_int,
      HasSum (fun n ↦ lam n * ⟪φ n, u.val⟫_ℝ ^ 2) (WeightedH1.dirichletEnergy u))
    {k : ℕ} {w : Fin k → ℝ} (hw_anti : Antitone w) (hw_nonneg : ∀ i, 0 ≤ w i)
    (ξ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)
    (hξ : ∀ i, ContDiff ℝ 2 (ξ i))
    (hξ_mem : ∀ i, MemLp (ξ i) 2 (gibbsMeasure V β))
    (hξ_grad : ∀ i, MemLp (ProbabilityTheory.eucGrad (ξ i)) 2 (gibbsMeasure V β))
    (hξ_gen : ∀ i, MemLp (langevinGenerator V β (ξ i)) 2 (gibbsMeasure V β))
    (hξ_mean : ∀ i, ∫ x, ξ i x ∂(gibbsMeasure V β) = 0)
    (hξ_orth : ∀ i j, ∫ x, ξ i x * ξ j x ∂(gibbsMeasure V β) = if i = j then 1 else 0) :
    ∑ i : Fin k, w i * (lam (i.1 + 1) ^ 2 + β * lam (i.1 + 1)) ≤
      slowCVObjective V β w ξ := by
  let μ := gibbsMeasure V β
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure hV.continuous h_int
  let lam' : ℕ → ℝ := fun n ↦ lam n ^ 2 + β * lam n
  have hlam'_mono : Monotone lam' := fun m n hmn ↦ by
    dsimp only [lam']
    have hm_nn := hlam_nn m
    have hn_nn := hlam_nn n
    have hle := hmono hmn
    nlinarith
  let u : Fin k → Lp ℝ 2 μ := fun i ↦ (hξ_mem i).toLp (ξ i)
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [MeasureTheory.L2.inner_def]
    have hcongr : ∫ x, ⟪(u i : Lp ℝ 2 μ) x, (u j : Lp ℝ 2 μ) x⟫ ∂μ =
        ∫ x, ξ i x * ξ j x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(hξ_mem i).coeFn_toLp, (hξ_mem j).coeFn_toLp] with x hxi hxj
      rw [hxi, hxj, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    rw [hcongr, hξ_orth i j]
  have hu_zero : ∀ i, ⟪φ 0, u i⟫_ℝ = 0 := fun i ↦ by
    rw [hφ0, inner_constOneGibbsLp_left V β hV.continuous h_int]
    have hcongr : ∫ x, (u i : Lp ℝ 2 μ) x ∂μ = ∫ x, ξ i x ∂μ :=
      integral_congr_ae (hξ_mem i).coeFn_toLp
    rw [hcongr, hξ_mean i]
  have hsum_i : ∀ i, HasSum (fun n ↦ lam' n * ⟪φ n, u i⟫_ℝ ^ 2)
      (∫ x, (langevinGenerator V β (ξ i) x ^ 2 + ‖ProbabilityTheory.eucGrad (ξ i) x‖ ^ 2) ∂μ) :=
    fun i ↦ hasSum_slowCV_term hV hβ h_int φ lam eigvec heig_val heig_dir heig_en
      (hξ i) (hξ_mem i) (hξ_grad i) (hξ_gen i)
  have hu_en : ∀ i, φ.HasFiniteSpectralEnergy lam' (u i) := fun i ↦ (hsum_i i).summable
  have hky := φ.kyFan_sum_le_spectralEnergy_orth_zero hlam'_mono hw_anti hw_nonneg
    hu_orth hu_zero hu_en
  rw [slowCVObjective_apply]
  refine hky.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  change w i * (∑' n, lam' n * ⟪φ n, u i⟫_ℝ ^ 2) = _
  rw [(hsum_i i).tsum_eq]

/-- **Slow collective-variable variational minimum attainment** (`arXiv:2307.00365v1`,
Proposition 1): when the leading $k$ nontrivial eigenfunctions $\varphi_1, \dots, \varphi_k$ have
smooth $C^2$ representatives $\psi_1, \dots, \psi_k$ with $\psi_i, \nabla\psi_i, \mathcal{L}\psi_i
\in L^2(\mu)$, they attain the `IsLeast` global minimum of `slowCVObjective V β w` over all
smooth mean-zero $\mu$-orthonormal CV families. -/
theorem isLeast_slowCVObjective
    {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    {β : ℝ} (hβ : 0 < β) (h_int : Integrable (gibbsDensity V β) volume)
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (gibbsMeasure V β)))
    (lam : ℕ → ℝ) (eigvec : ℕ → WeightedH1 V β hV.continuous h_int)
    (hφ0 : φ 0 = constOneGibbsLp V β hV.continuous h_int)
    (hlam_nn : ∀ n, 0 ≤ lam n) (hmono : Monotone lam)
    (heig_val : ∀ n, (eigvec n).val = φ n)
    (heig_dir : ∀ (n : ℕ) (v : WeightedH1 V β hV.continuous h_int),
      WeightedH1.dirichletForm (eigvec n) v = lam n * ⟪φ n, v.val⟫_ℝ)
    (heig_en : ∀ u : WeightedH1 V β hV.continuous h_int,
      HasSum (fun n ↦ lam n * ⟪φ n, u.val⟫_ℝ ^ 2) (WeightedH1.dirichletEnergy u))
    {k : ℕ} {w : Fin k → ℝ} (hw_anti : Antitone w) (hw_nonneg : ∀ i, 0 ≤ w i)
    (ψ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ_cd : ∀ i, ContDiff ℝ 2 (ψ i))
    (hψ_mem : ∀ i, MemLp (ψ i) 2 (gibbsMeasure V β))
    (hψ_grad : ∀ i, MemLp (ProbabilityTheory.eucGrad (ψ i)) 2 (gibbsMeasure V β))
    (hψ_gen : ∀ i, MemLp (langevinGenerator V β (ψ i)) 2 (gibbsMeasure V β))
    (hψ_rep : ∀ i, (hψ_mem i).toLp (ψ i) = φ (i.1 + 1)) :
    IsLeast
      { s : ℝ | ∃ ξ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ i, ContDiff ℝ 2 (ξ i)) ∧
        (∀ i, MemLp (ξ i) 2 (gibbsMeasure V β)) ∧
        (∀ i, MemLp (ProbabilityTheory.eucGrad (ξ i)) 2 (gibbsMeasure V β)) ∧
        (∀ i, MemLp (langevinGenerator V β (ξ i)) 2 (gibbsMeasure V β)) ∧
        (∀ i, ∫ x, ξ i x ∂(gibbsMeasure V β) = 0) ∧
        (∀ i j, ∫ x, ξ i x * ξ j x ∂(gibbsMeasure V β) = if i = j then 1 else 0) ∧
        s = slowCVObjective V β w ξ }
      (∑ i : Fin k, w i * (lam (i.1 + 1) ^ 2 + β * lam (i.1 + 1))) := by
  let μ := gibbsMeasure V β
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure hV.continuous h_int
  refine ⟨⟨ψ, hψ_cd, hψ_mem, hψ_grad, hψ_gen, fun i ↦ ?_, fun i j ↦ ?_, ?_⟩, ?_⟩
  · have hcongr : ∫ x, ψ i x ∂μ = ∫ x, ((hψ_mem i).toLp (ψ i) : Lp ℝ 2 μ) x ∂μ :=
      integral_congr_ae (hψ_mem i).coeFn_toLp.symm
    rw [hcongr, hψ_rep i, ← inner_constOneGibbsLp_left V β hV.continuous h_int, ← hφ0,
      orthonormal_iff_ite.mp φ.orthonormal 0 (i.1 + 1),
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero i.1).symm]
  · have hcongr : ∫ x, ψ i x * ψ j x ∂μ =
        ⟪(hψ_mem i).toLp (ψ i), (hψ_mem j).toLp (ψ j)⟫_ℝ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hψ_mem i).coeFn_toLp, (hψ_mem j).coeFn_toLp] with x hxi hxj
      rw [hxi, hxj, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    rw [hcongr, hψ_rep i, hψ_rep j]
    classical
    rw [orthonormal_iff_ite.mp φ.orthonormal (i.1 + 1) (j.1 + 1)]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Fin.ext (Nat.succ.inj h1)) h2
    · subst h2; exact absurd rfl h1
    · rfl
  · rw [slowCVObjective_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (w i * ·) ?_
    have hs := hasSum_slowCV_term hV hβ h_int φ lam eigvec heig_val heig_dir heig_en
      (hψ_cd i) (hψ_mem i) (hψ_grad i) (hψ_gen i)
    rw [hψ_rep i] at hs
    have hnorm_eq : (lam (i.1 + 1) ^ 2 + β * lam (i.1 + 1)) * ⟪φ (i.1 + 1), φ (i.1 + 1)⟫_ℝ ^ 2 =
        lam (i.1 + 1) ^ 2 + β * lam (i.1 + 1) := by
      rw [real_inner_self_eq_norm_sq, φ.orthonormal.1 (i.1 + 1)]
      ring
    have hsingle : HasSum
        (fun n ↦ (lam n ^ 2 + β * lam n) * ⟪φ n, φ (i.1 + 1)⟫_ℝ ^ 2)
        (lam (i.1 + 1) ^ 2 + β * lam (i.1 + 1)) := by
      rw [← hnorm_eq]
      refine hasSum_single
        (f := fun n ↦ (lam n ^ 2 + β * lam n) * ⟪φ n, φ (i.1 + 1)⟫_ℝ ^ 2)
        (i.1 + 1) fun n hn ↦ ?_
      rw [orthonormal_iff_ite.mp φ.orthonormal n (i.1 + 1),
        ite_eq_right_iff.mpr fun h ↦ absurd h hn]
      ring
    exact (hs.unique hsingle).symm
  · rintro _ ⟨ξ, hξ_cd, hξ_mem, hξ_grad, hξ_gen, hξ_mean, hξ_orth, rfl⟩
    exact slowCVObjective_sum_ge hV hβ h_int φ lam eigvec hφ0 hlam_nn hmono heig_val heig_dir
      heig_en hw_anti hw_nonneg ξ hξ_cd hξ_mem hξ_grad hξ_gen hξ_mean hξ_orth

end SlowCollectiveVariables

/-! ### 4. Empirical Loss Functions and 1D Ornstein–Uhlenbeck Witness -/

section EmpiricalLosses

/-- Empirical mean $\mathbf{E}^{\mathrm{data}}(f) = \frac{1}{N} \sum_{n=0}^{N-1} f(x^{(n)})$. -/
def empiricalMean {d N : ℕ} (xs : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, f (xs n)

/-- Definitional unfolding of `empiricalMean`. -/
theorem empiricalMean_def {d N : ℕ} (xs : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalMean xs f = (N : ℝ)⁻¹ * ∑ n : Fin N, f (xs n) :=
  rfl

/-- Pointwise evaluation of `empiricalMean`. -/
@[simp, grind =]
theorem empiricalMean_apply {d N : ℕ} (xs : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalMean xs f = (N : ℝ)⁻¹ * ∑ n : Fin N, f (xs n) :=
  rfl

/-- Empirical covariance $\mathrm{Cov}^{\mathrm{data}}(f, g) =
\frac{1}{N} \sum_{n=0}^{N-1} (f(x^{(n)}) - \mathbf{E}^{\mathrm{data}}(f))
(g(x^{(n)}) - \mathbf{E}^{\mathrm{data}}(g))$. -/
def empiricalCov {d N : ℕ} (xs : Fin N → EuclideanSpace ℝ (Fin d))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, (f (xs n) - empiricalMean xs f) * (g (xs n) - empiricalMean xs g)

/-- Definitional unfolding of `empiricalCov`. -/
theorem empiricalCov_def {d N : ℕ} (xs : Fin N → EuclideanSpace ℝ (Fin d))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalCov xs f g =
      (N : ℝ)⁻¹ * ∑ n : Fin N, (f (xs n) - empiricalMean xs f) * (g (xs n) - empiricalMean xs g) :=
  rfl

/-- Pointwise evaluation of `empiricalCov`. -/
@[simp, grind =]
theorem empiricalCov_apply {d N : ℕ} (xs : Fin N → EuclideanSpace ℝ (Fin d))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalCov xs f g =
      (N : ℝ)⁻¹ * ∑ n : Fin N, (f (xs n) - empiricalMean xs f) * (g (xs n) - empiricalMean xs g) :=
  rfl

/-- Empirical variance $\mathrm{Var}^{\mathrm{data}}(f) = \mathrm{Cov}^{\mathrm{data}}(f, f)$. -/
def empiricalVar {d N : ℕ} (xs : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  empiricalCov xs f f

/-- Definitional unfolding of `empiricalVar`. -/
theorem empiricalVar_def {d N : ℕ} (xs : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalVar xs f = empiricalCov xs f f :=
  rfl

/-- Pointwise evaluation of `empiricalVar`. -/
@[simp, grind =]
theorem empiricalVar_apply {d N : ℕ} (xs : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalVar xs f = empiricalCov xs f f :=
  rfl

/-- Nonnegativity of `empiricalVar`. -/
theorem empiricalVar_nonneg {d N : ℕ} (xs : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ empiricalVar xs f := by
  rw [empiricalVar_apply, empiricalCov_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun n _ ↦ mul_self_nonneg _)

/-- Neural-network training loss for learning leading eigenfunctions of the overdamped Langevin
generator (`arXiv:2307.00365v1`, Eq. (16)):
$\mathrm{Loss}(f_1, \dots, f_k) = \frac{1}{\beta} \sum_{i=1}^k w_i
\frac{\mathbf{E}^{\mathrm{data}}(|\nabla f_i|^2)}{\mathrm{Var}^{\mathrm{data}}(f_i)} +
\alpha \sum_{i_1 \le i_2} \big(\mathrm{Cov}^{\mathrm{data}}(f_{i_1}, f_{i_2}) -
\delta_{i_1 i_2}\big)^2$. -/
def generatorLoss {d N k : ℕ} (β : ℝ) (w : Fin k → ℝ) (α : ℝ)
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  β⁻¹ * ∑ i : Fin k, w i * (empiricalMean xs (fun x ↦ ‖ProbabilityTheory.eucGrad (f i) x‖ ^ 2) /
      empiricalVar xs (f i)) +
    α * ∑ i₁ : Fin k, ∑ i₂ : Fin k,
      if i₁ ≤ i₂ then (empiricalCov xs (f i₁) (f i₂) - if i₁ = i₂ then 1 else 0) ^ 2 else 0

/-- Definitional unfolding of `generatorLoss`. -/
theorem generatorLoss_def {d N k : ℕ} (β : ℝ) (w : Fin k → ℝ) (α : ℝ)
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    generatorLoss β w α xs f =
      β⁻¹ * ∑ i : Fin k,
          w i * (empiricalMean xs (fun x ↦ ‖ProbabilityTheory.eucGrad (f i) x‖ ^ 2) /
            empiricalVar xs (f i)) +
        α * ∑ i₁ : Fin k, ∑ i₂ : Fin k,
          if i₁ ≤ i₂ then (empiricalCov xs (f i₁) (f i₂) - if i₁ = i₂ then 1 else 0) ^ 2 else 0 :=
  rfl

/-- Pointwise evaluation of `generatorLoss`. -/
@[simp, grind =]
theorem generatorLoss_apply {d N k : ℕ} (β : ℝ) (w : Fin k → ℝ) (α : ℝ)
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    generatorLoss β w α xs f =
      β⁻¹ * ∑ i : Fin k,
          w i * (empiricalMean xs (fun x ↦ ‖ProbabilityTheory.eucGrad (f i) x‖ ^ 2) /
            empiricalVar xs (f i)) +
        α * ∑ i₁ : Fin k, ∑ i₂ : Fin k,
          if i₁ ≤ i₂ then (empiricalCov xs (f i₁) (f i₂) - if i₁ = i₂ then 1 else 0) ^ 2 else 0 :=
  rfl

/-- Nonnegativity of `generatorLoss` for `0 ≤ β`, `0 ≤ w i`, and `0 ≤ α`. -/
theorem generatorLoss_nonneg {d N k : ℕ} {β : ℝ} (hβ : 0 ≤ β) {w : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) {α : ℝ} (hα : 0 ≤ α)
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ generatorLoss β w α xs f := by
  rw [generatorLoss_apply]
  refine add_nonneg (mul_nonneg (inv_nonneg.mpr hβ) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw i) (div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (empiricalVar_nonneg xs (f i)))))
    (mul_nonneg hα (Finset.sum_nonneg fun i₁ _ ↦ Finset.sum_nonneg fun i₂ _ ↦ ?_))
  by_cases hle : i₁ ≤ i₂
  · simp only [hle, ↓reduceIte, sq_nonneg]
  · simp only [hle, ↓reduceIte, le_refl]

/-- When the empirical covariance matrix of `f` equals the identity matrix, the penalty term of
`generatorLoss` vanishes and `empiricalVar xs (f i) = 1`. -/
theorem generatorLoss_eq_of_orthonormal {d N k : ℕ} (β : ℝ) (w : Fin k → ℝ) (α : ℝ)
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)
    (horth : ∀ i₁ i₂, empiricalCov xs (f i₁) (f i₂) = if i₁ = i₂ then 1 else 0) :
    generatorLoss β w α xs f =
      β⁻¹ * ∑ i : Fin k, w i *
        empiricalMean xs (fun x ↦ ‖ProbabilityTheory.eucGrad (f i) x‖ ^ 2) := by
  rw [generatorLoss_apply]
  have hpen : (∑ i₁ : Fin k, ∑ i₂ : Fin k,
      if i₁ ≤ i₂ then (empiricalCov xs (f i₁) (f i₂) - if i₁ = i₂ then 1 else 0) ^ 2 else 0) =
      0 := by
    refine Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
    rw [horth i₁ i₂]
    by_cases hle : i₁ ≤ i₂ <;> by_cases heq : i₁ = i₂ <;> simp [hle, heq]
  have hvar : ∀ i : Fin k, empiricalVar xs (f i) = 1 := fun i ↦ by
    simpa [empiricalVar_apply] using horth i i
  simp_rw [hvar, div_one, hpen, mul_zero, add_zero]

/-- Neural-network training loss for learning leading eigenfunctions of the reversible transfer
operator (`arXiv:2307.00365v1`, Eq. (18)):
$\mathrm{Loss}_\tau(f_1, \dots, f_k) = \frac{1}{2\tau} \sum_{i=1}^k w_i
\frac{\mathbf{E}^{\mathrm{data}}_{(x, y)} |f_i(y) - f_i(x)|^2}{\mathrm{Var}^{\mathrm{data}}(f_i)} +
\alpha \sum_{i_1 \le i_2} \big(\mathrm{Cov}^{\mathrm{data}}(f_{i_1}, f_{i_2}) -
\delta_{i_1 i_2}\big)^2$. -/
def transferLoss {d N k : ℕ} (τ : ℝ) (w : Fin k → ℝ) (α : ℝ)
    (pairs : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (2 * τ)⁻¹ * ∑ i : Fin k,
      w i * (((N : ℝ)⁻¹ * ∑ n : Fin N, (f i (pairs n).2 - f i (pairs n).1) ^ 2) /
        empiricalVar (fun n ↦ (pairs n).1) (f i)) +
    α * ∑ i₁ : Fin k, ∑ i₂ : Fin k,
      if i₁ ≤ i₂ then
        (empiricalCov (fun n ↦ (pairs n).1) (f i₁) (f i₂) - if i₁ = i₂ then 1 else 0) ^ 2
      else 0

/-- Definitional unfolding of `transferLoss`. -/
theorem transferLoss_def {d N k : ℕ} (τ : ℝ) (w : Fin k → ℝ) (α : ℝ)
    (pairs : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    transferLoss τ w α pairs f =
      (2 * τ)⁻¹ * ∑ i : Fin k,
          w i * (((N : ℝ)⁻¹ * ∑ n : Fin N, (f i (pairs n).2 - f i (pairs n).1) ^ 2) /
            empiricalVar (fun n ↦ (pairs n).1) (f i)) +
        α * ∑ i₁ : Fin k, ∑ i₂ : Fin k,
          if i₁ ≤ i₂ then
            (empiricalCov (fun n ↦ (pairs n).1) (f i₁) (f i₂) - if i₁ = i₂ then 1 else 0) ^ 2
          else 0 :=
  rfl

/-- Pointwise evaluation of `transferLoss`. -/
@[simp, grind =]
theorem transferLoss_apply {d N k : ℕ} (τ : ℝ) (w : Fin k → ℝ) (α : ℝ)
    (pairs : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    transferLoss τ w α pairs f =
      (2 * τ)⁻¹ * ∑ i : Fin k,
          w i * (((N : ℝ)⁻¹ * ∑ n : Fin N, (f i (pairs n).2 - f i (pairs n).1) ^ 2) /
            empiricalVar (fun n ↦ (pairs n).1) (f i)) +
        α * ∑ i₁ : Fin k, ∑ i₂ : Fin k,
          if i₁ ≤ i₂ then
            (empiricalCov (fun n ↦ (pairs n).1) (f i₁) (f i₂) - if i₁ = i₂ then 1 else 0) ^ 2
          else 0 :=
  rfl

/-- Nonnegativity of `transferLoss` for `0 ≤ τ`, `0 ≤ w i`, and `0 ≤ α`. -/
theorem transferLoss_nonneg {d N k : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {w : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) {α : ℝ} (hα : 0 ≤ α)
    (pairs : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ transferLoss τ w α pairs f := by
  rw [transferLoss_apply]
  refine add_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw i) (div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (empiricalVar_nonneg (fun n ↦ (pairs n).1) (f i)))))
    (mul_nonneg hα (Finset.sum_nonneg fun i₁ _ ↦ Finset.sum_nonneg fun i₂ _ ↦ ?_))
  by_cases hle : i₁ ≤ i₂
  · simp only [hle, ↓reduceIte, sq_nonneg]
  · simp only [hle, ↓reduceIte, le_refl]

/-- Simplification of `transferLoss` when `f` has identity empirical covariance on `pairs`. -/
theorem transferLoss_eq_of_orthonormal {d N k : ℕ} (τ : ℝ) (w : Fin k → ℝ) (α : ℝ)
    (pairs : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (f : Fin k → EuclideanSpace ℝ (Fin d) → ℝ)
    (horth : ∀ i₁ i₂,
      empiricalCov (fun n ↦ (pairs n).1) (f i₁) (f i₂) = if i₁ = i₂ then 1 else 0) :
    transferLoss τ w α pairs f =
      (2 * τ)⁻¹ * ∑ i : Fin k,
        w i * ((N : ℝ)⁻¹ * ∑ n : Fin N, (f i (pairs n).2 - f i (pairs n).1) ^ 2) := by
  rw [transferLoss_apply]
  have hpen : (∑ i₁ : Fin k, ∑ i₂ : Fin k,
      if i₁ ≤ i₂ then
        (empiricalCov (fun n ↦ (pairs n).1) (f i₁) (f i₂) - if i₁ = i₂ then 1 else 0) ^ 2
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
    rw [horth i₁ i₂]
    by_cases hle : i₁ ≤ i₂ <;> by_cases heq : i₁ = i₂ <;> simp [hle, heq]
  have hvar : ∀ i : Fin k, empiricalVar (fun n ↦ (pairs n).1) (f i) = 1 := fun i ↦ by
    simpa [empiricalVar_apply] using horth i i
  simp_rw [hvar, div_one, hpen, mul_zero, add_zero]

/-- Concrete 1D Ornstein–Uhlenbeck variational witness: for $V(x) = \frac{1}{2} x_0^2$,
$\beta = 1$, and $f(x) = x_0$, `slowCVObjective ouPotential 1 ![1] ![ouObservable] = 2`. -/
theorem ou_variational_witness :
    slowCVObjective ouPotential 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ ouObservable) = 2 := by
  rw [slowCVObjective_apply, Fin.sum_univ_one, one_mul]
  have h1 := ou_bochner_hessian_witness.1
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖ProbabilityTheory.eucGrad ouObservable x‖ ^ 2 = 1 := fun x ↦ by
    rw [eucGrad_ouObservable]
    simp
  have : IsProbabilityMeasure (gibbsMeasure ouPotential 1) :=
    isProbabilityMeasure_gibbsMeasure_ou
  have hi1 : Integrable (fun x ↦ langevinGenerator ouPotential 1 ouObservable x ^ 2)
      (gibbsMeasure ouPotential 1) := by
    have heq : (fun x ↦ langevinGenerator ouPotential 1 ouObservable x ^ 2) =
        fun x ↦ x 0 ^ 2 := by
      ext x; rw [langevinGenerator_ouObservable, neg_sq]
    have hdens : gibbsDensity ouPotential 1 = ouGaussianDensity := by
      ext x; simp [gibbsDensity_apply, ouPotential_apply, ouGaussianDensity_apply]; ring
    rw [heq, gibbsMeasure_def, hdens]
    exact memLp_coord_ouGaussianDensity.integrable_sq
  have hi2 : Integrable (fun x ↦ ‖ProbabilityTheory.eucGrad ouObservable x‖ ^ 2)
      (gibbsMeasure ouPotential 1) := by
    simp_rw [hgrad]
    exact integrable_const 1
  rw [integral_add hi1 hi2, h1]
  simp [hgrad]
  norm_num

end EmpiricalLosses

end Papers.arxiv_2307_00365

end

