module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02805.ResolventFunctionals

import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Resolvent Concentration in `WeightedContSpace`

Pointwise and Banach-norm `L²` concentration bounds for the sparse resolvent method in Section 4
of `arXiv:2312.02805v1`, proved under standard Lean axioms:

1. **Pointwise Efron–Stein variance bounds** (`Theorem 2.7` variance half & `Proposition 4.7`
   pointwise step): `integral_norm_sq_linearResolventExp_sub_le`,
   `integral_norm_sq_weightedResolventFunctional_sub_le`,
   `integral_norm_sq_resolventFunctionalG_sub_le`, and `tendsto_variance_resolventFunctionalG`.
2. **`WeightedContSpace` Banach-norm concentration** (`Proposition 4.7`,
   `\label{pap1-Banachconcentration}`): `tendsto_sq_norm_constResolventElem_sub_expectation` and
   `tendsto_sq_norm_weightedResolventElem_sub_expectation`.

## Main declarations

* `Papers.«arxiv-2312.02805».integral_norm_sq_linearResolventExp_sub_le`,
  `integral_norm_sq_weightedResolventFunctional_sub_le`,
  `integral_norm_sq_resolventFunctionalG_sub_le`, `tendsto_variance_resolventFunctionalG`.
* `Papers.«arxiv-2312.02805».tendsto_sq_norm_constResolventElem_sub_expectation`,
  `tendsto_sq_norm_weightedResolventElem_sub_expectation`.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`):
* Section 2.2 (`\label{pap1-Resolventtheorem}`) and Section 4.1
  (`\label{pap1-Banachconcentration}`, `\label{pap1-GNconcentration}`,
  `\label{pap1-gNconcentration}`): Proposition 4.7 concentration in `WeightedContSpace` for `g_N`
  and `G_N`.
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Real

namespace Papers.arxiv_2312_02805

/-! ### Section 1: Pointwise Efron–Stein variance bounds for resolvent functionals -/

/-- `sparseScaledAdj` preserves symmetry of real matrices. -/
theorem isSymm_sparseScaledAdj (lam : ℝ) {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsSymm) : (sparseScaledAdj lam M).IsSymm := by
  ext i j; simp [sparseScaledAdj_def, hM.apply i j]

/-- Symmetry of `sparseScaledAdj lam (M N ω)` for an `IsIERAdjacencyEnsemble`. -/
theorem IsIERAdjacencyEnsemble.isSymm_sparseScaledAdj {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hM : IsIERAdjacencyEnsemble P M ε f w) (lam : ℝ) (N : ℕ) (ω : Ω N) :
    (sparseScaledAdj lam (M N ω)).IsSymm :=
  Papers.arxiv_2312_02805.isSymm_sparseScaledAdj lam ((hM.symmBernoulli N).isSymm ω)

private lemma memLp_two_of_fintype_discrete {α E : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [NormedAddCommGroup E] (μ : Measure α) [IsFiniteMeasure μ]
    (Φ : α → E) : MemLp Φ 2 μ := by
  let _ := Fintype.ofFinite α
  exact MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable (∑ b : α, ‖Φ b‖)
    (Filter.Eventually.of_forall fun a ↦
      Finset.single_le_sum (fun b _ ↦ norm_nonneg (Φ b)) (Finset.mem_univ a))

private lemma evariance_bernoulli_bool_le {q : unitInterval} (g : Bool → ℝ) :
    evariance g (bernoulliMeasure true false q) ≤
      ENNReal.ofReal ((q : ℝ) * (g true - g false) ^ 2) := by
  set μ := bernoulliMeasure true false q
  have hmem : MemLp g 2 μ := memLp_two_of_fintype_discrete μ g
  rw [← ofReal_variance hmem]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [variance_eq_integral hmem.aestronglyMeasurable.aemeasurable,
    bernoulli_integral_bool_real, bernoulli_integral_bool_real]
  have hq0 : 0 ≤ (q : ℝ) := q.2.1
  have hq1 : (q : ℝ) ≤ 1 := q.2.2
  have hident : (1 - (q : ℝ)) *
        (g false - ((1 - (q : ℝ)) * g false + (q : ℝ) * g true)) ^ 2 +
      (q : ℝ) * (g true - ((1 - (q : ℝ)) * g false + (q : ℝ) * g true)) ^ 2 =
      (q : ℝ) * (1 - (q : ℝ)) * (g true - g false) ^ 2 := by ring
  rw [hident]
  nlinarith [sq_nonneg (g true - g false)]

private lemma real_variance_canonicalBernoulli_le {N : ℕ} {p : Fin N → Fin N → ℝ}
    (hp : ∀ i j, p i j = p j i ∧ 0 ≤ p i j ∧ p i j ≤ 1)
    {F : canonicalBernoulliSpace N → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hflip : ∀ (σ : canonicalBernoulliSpace N) (e : UpperTriIndex N),
      |F (Function.update σ e true) - F (Function.update σ e false)| ≤ B) :
    ∫ σ, (F σ - ∫ σ', F σ' ∂(canonicalBernoulliMeasure p)) ^ 2
        ∂(canonicalBernoulliMeasure p) ≤
      B ^ 2 * ∑ e : UpperTriIndex N, p e.1.1 e.1.2 := by
  set μ := canonicalBernoulliMeasure p
  have hF_meas : Measurable F := measurable_of_countable _
  have hF_lp : MemLp F 2 μ := memLp_two_of_fintype_discrete μ F
  have hes : evariance F μ ≤
      ∑ e : UpperTriIndex N, ENNReal.ofReal (p e.1.1 e.1.2 * B ^ 2) := by
    rw [show μ = _ from canonicalBernoulliMeasure_def p]
    refine (TauCeti.Probability.efronStein
      (fun e : UpperTriIndex N ↦ bernoulliMeasure true false (clampUnitInterval (p e.1.1 e.1.2)))
      hF_meas (by rwa [← canonicalBernoulliMeasure_def])).trans ?_
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hpt (σ : canonicalBernoulliSpace N) :
        evariance (fun b ↦ F (Function.update σ e b))
          (bernoulliMeasure true false (clampUnitInterval (p e.1.1 e.1.2))) ≤
          ENNReal.ofReal (p e.1.1 e.1.2 * B ^ 2) := by
      refine (evariance_bernoulli_bool_le _).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [coe_clampUnitInterval_of_mem (hp e.1.1 e.1.2).2.1 (hp e.1.1 e.1.2).2.2]
      have hsq : (F (Function.update σ e true) - F (Function.update σ e false)) ^ 2 ≤ B ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hB]; exact hflip σ e)
      exact mul_le_mul_of_nonneg_left hsq (hp e.1.1 e.1.2).2.1
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hsum_ofReal : (∑ e : UpperTriIndex N, ENNReal.ofReal (p e.1.1 e.1.2 * B ^ 2)) =
      ENNReal.ofReal (B ^ 2 * ∑ e : UpperTriIndex N, p e.1.1 e.1.2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦
      mul_nonneg (hp e.1.1 e.1.2).2.1 (sq_nonneg B)]
    congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [← ofReal_variance hF_lp, hsum_ofReal] at hes
  have hrhs_nn : 0 ≤ B ^ 2 * ∑ e : UpperTriIndex N, p e.1.1 e.1.2 :=
    mul_nonneg (sq_nonneg B) (Finset.sum_nonneg fun e _ ↦ (hp e.1.1 e.1.2).2.1)
  have hvar := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hes
  rwa [variance_eq_integral hF_meas.aemeasurable] at hvar

private lemma complex_variance_canonicalBernoulli_le {N : ℕ} {p : Fin N → Fin N → ℝ}
    (hp : ∀ i j, p i j = p j i ∧ 0 ≤ p i j ∧ p i j ≤ 1)
    {Φ : canonicalBernoulliSpace N → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hflip : ∀ (σ : canonicalBernoulliSpace N) (e : UpperTriIndex N),
      ‖Φ (Function.update σ e true) - Φ (Function.update σ e false)‖ ≤ B) :
    ∫ σ, ‖Φ σ - ∫ σ', Φ σ' ∂(canonicalBernoulliMeasure p)‖ ^ 2
        ∂(canonicalBernoulliMeasure p) ≤
      2 * B ^ 2 * ∑ e : UpperTriIndex N, p e.1.1 e.1.2 := by
  set μ := canonicalBernoulliMeasure p
  have hΦ_int : Integrable Φ μ := integrable_of_fintype_discrete μ Φ
  have hre_int : (∫ σ', Φ σ' ∂μ).re = ∫ σ', (Φ σ').re ∂μ :=
    (Complex.reCLM.integral_comp_comm hΦ_int).symm
  have him_int : (∫ σ', Φ σ' ∂μ).im = ∫ σ', (Φ σ').im ∂μ :=
    (Complex.imCLM.integral_comp_comm hΦ_int).symm
  have hre_var := real_variance_canonicalBernoulli_le hp hB (F := fun σ ↦ (Φ σ).re) fun σ e ↦ by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hflip σ e)
  have him_var := real_variance_canonicalBernoulli_le hp hB (F := fun σ ↦ (Φ σ).im) fun σ e ↦ by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hflip σ e)
  have hpt (σ : canonicalBernoulliSpace N) :
      ‖Φ σ - ∫ σ', Φ σ' ∂μ‖ ^ 2 =
        ((Φ σ).re - ∫ σ', (Φ σ').re ∂μ) ^ 2 + ((Φ σ).im - ∫ σ', (Φ σ').im ∂μ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre_int, him_int]
    ring
  simp_rw [hpt]
  rw [integral_add (integrable_of_fintype_discrete μ _) (integrable_of_fintype_discrete μ _)]
  linarith

private lemma sparseScaledAdj_update_agree {N : ℕ} (lam : ℝ) (σ : canonicalBernoulliSpace N)
    (e : UpperTriIndex N) (i j : Fin N)
    (hij : ¬((i = e.1.1 ∧ j = e.1.2) ∨ (i = e.1.2 ∧ j = e.1.1))) :
    sparseScaledAdj lam (canonicalBernoulliMatrix N (Function.update σ e true)) i j =
      sparseScaledAdj lam (canonicalBernoulliMatrix N (Function.update σ e false)) i j := by
  have hne : upperTriOfPair i j ≠ e := by
    intro heq
    rw [upperTriOfPair_def] at heq
    split_ifs at heq with hji
    · have hpair := congrArg Subtype.val heq
      exact hij (Or.inl ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩)
    · have hpair := congrArg Subtype.val heq
      exact hij (Or.inr ⟨congrArg Prod.snd hpair, congrArg Prod.fst hpair⟩)
  simp [sparseScaledAdj_apply, canonicalBernoulliMatrix_def, hne]

/-- General pointwise `L²` concentration bound via Efron–Stein for normalized linear combinations
of diagonal resolvent exponentials of a sparse-scaled symmetric Bernoulli random matrix. -/
theorem integral_norm_sq_linearResolventExp_sub_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) (lam : ℝ) {z : ℂ} (hz : 0 < z.im)
    {u C : ℝ} (hu : 0 ≤ u) (hC : 0 ≤ C) {h : Fin N → ℝ} (hh : ∀ k, |h k| ≤ C) :
    let Φ : Matrix (Fin N) (Fin N) ℝ → ℂ := fun A ↦ ((N : ℂ))⁻¹ * ∑ k : Fin N,
      (h k : ℂ) * Complex.exp (Complex.I * (u : ℂ) * matResolvent (sparseScaledAdj lam A) z k k)
    ∫ ω, ‖Φ (M ω) - ∫ ω', Φ (M ω') ∂P‖ ^ 2 ∂P ≤
      (128 * C ^ 2 * u ^ 2 / ((N : ℝ) ^ 2 * z.im ^ 2)) * ∑ e : UpperTriIndex N, p e.1.1 e.1.2 := by
  intro Φ
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [Φ]
  · have hp : ∀ i j, p i j = p j i ∧ 0 ≤ p i j ∧ p i j ≤ 1 := by
      have hdef := hM; rw [isSymmetricBernoulliMatrix_def] at hdef; exact hdef.2.1
    have hmean : ∫ ω', Φ (M ω') ∂P =
        ∫ σ', Φ (canonicalBernoulliMatrix N σ') ∂(canonicalBernoulliMeasure p) :=
      integral_eq_canonicalBernoulli hM (fun B ↦ Φ B.1)
    set m : ℂ := ∫ σ', Φ (canonicalBernoulliMatrix N σ') ∂(canonicalBernoulliMeasure p)
    have htrans : ∫ ω, ‖Φ (M ω) - m‖ ^ 2 ∂P =
        ∫ σ, ‖Φ (canonicalBernoulliMatrix N σ) - m‖ ^ 2 ∂(canonicalBernoulliMeasure p) :=
      integral_eq_canonicalBernoulli hM (fun B ↦ ‖Φ B.1 - m‖ ^ 2)
    rw [hmean, htrans]
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    set B : ℝ := 8 * C * u / ((N : ℝ) * z.im)
    have hB_nn : 0 ≤ B := by positivity
    have hcan_symm := (isSymmetricBernoulliMatrix_canonical hp).isSymm
    have hflip (σ : canonicalBernoulliSpace N) (e : UpperTriIndex N) :
        ‖Φ (canonicalBernoulliMatrix N (Function.update σ e true)) -
          Φ (canonicalBernoulliMatrix N (Function.update σ e false))‖ ≤ B := by
      set A₁ := sparseScaledAdj lam (canonicalBernoulliMatrix N (Function.update σ e true))
      set A₂ := sparseScaledAdj lam (canonicalBernoulliMatrix N (Function.update σ e false))
      have hA₁ : A₁.IsSymm := isSymm_sparseScaledAdj lam (hcan_symm _)
      have hA₂ : A₂.IsSymm := isSymm_sparseScaledAdj lam (hcan_symm _)
      dsimp only [Φ]
      rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, ← Finset.sum_sub_distrib]
      have hsum_le : ‖∑ k : Fin N, ((h k : ℂ) * Complex.exp (Complex.I * (u : ℂ) *
            matResolvent A₁ z k k) - (h k : ℂ) * Complex.exp (Complex.I * (u : ℂ) *
            matResolvent A₂ z k k))‖ ≤
          (C * u) * ∑ k : Fin N, ‖matResolvent A₁ z k k - matResolvent A₂ z k k‖ := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
          (Finset.mul_sum _ _ _).symm)
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show Complex.I * (u : ℂ) * matResolvent A₁ z k k =
            (u : ℂ) * Complex.I * matResolvent A₁ z k k by ring,
          show Complex.I * (u : ℂ) * matResolvent A₂ z k k =
            (u : ℂ) * Complex.I * matResolvent A₂ z k k by ring]
        exact (mul_le_mul (hh k)
          (norm_exp_I_mul_sub_le_of_im_nonneg hu (im_matResolvent_self_pos hA₁ hz k).le
            (im_matResolvent_self_pos hA₂ hz k).le)
          (norm_nonneg _) hC).trans_eq (by ring)
      have hmod := sum_norm_matResolvent_sub_of_modify_entry_le hA₁ hA₂ e.1.1 e.1.2
        (sparseScaledAdj_update_agree lam σ e) hz
      calc ((N : ℝ))⁻¹ * ‖∑ k : Fin N, _‖
          ≤ ((N : ℝ))⁻¹ * ((C * u) * (8 / z.im)) :=
            mul_le_mul_of_nonneg_left
              (hsum_le.trans (mul_le_mul_of_nonneg_left hmod (mul_nonneg hC hu)))
              (inv_nonneg.mpr hN_real.le)
        _ = B := by dsimp [B]; field_simp [hN_real.ne', hz.ne']
    refine (complex_variance_canonicalBernoulli_le hp hB_nn hflip).trans_eq ?_
    dsimp [B]; field_simp [hN_real.ne', hz.ne']; ring

private lemma sum_upperTri_ierEdgeProb_le {N : ℕ} {ε_N C_f : ℝ} {f : ℝ → ℝ → ℝ}
    {w_N : ℕ → ℝ} (hε : 0 ≤ ε_N) (hf : IsIERKernel f) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f)
    (hw : ∀ i : Fin N, 0 ≤ w_N i) :
    ∑ e : UpperTriIndex N, ierEdgeProb ε_N f w_N e.1.1 e.1.2 ≤
      (N : ℝ) ^ 2 * (ε_N * C_f) := by
  have hpt (e : UpperTriIndex N) : ierEdgeProb ε_N f w_N e.1.1 e.1.2 ≤ ε_N * C_f :=
    (ierEdgeProb_le_mul hε hf (hw e.1.1) (hw e.1.2)).trans
      (mul_le_mul_of_nonneg_left (hf_bdd (hw e.1.1) (hw e.1.2)) hε)
  have hcard : (Fintype.card (UpperTriIndex N) : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : Fintype.card (UpperTriIndex N) ≤ N * N :=
      (Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin])
    exact (Nat.cast_le.mpr h1).trans_eq (by push_cast; ring)
  calc ∑ e : UpperTriIndex N, ierEdgeProb ε_N f w_N e.1.1 e.1.2
      ≤ ∑ _e : UpperTriIndex N, (ε_N * C_f) := Finset.sum_le_sum fun e _ ↦ hpt e
    _ = (Fintype.card (UpperTriIndex N) : ℝ) * (ε_N * C_f) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ 2 * (ε_N * C_f) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hε hCf)

/-- Pointwise `L²` concentration bound for `weightedResolventFunctional` under an inhomogeneous
Erdős–Rényi adjacency ensemble. -/
theorem integral_norm_sq_weightedResolventFunctional_sub_le {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {C_f : ℝ}
    {w : ℕ → ℕ → ℝ} (hf : IsIERKernel f) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) {N : ℕ}
    (hε : 0 ≤ ε (N + 1)) (hw : ∀ i : Fin (N + 1), 0 ≤ w (N + 1) i)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (lam : ℝ) {z : ℂ} (hz : 0 < z.im)
    {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    ∫ ω, ‖weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω)) z x u -
        ∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω')) z x u
          ∂(P (N + 1))‖ ^ 2 ∂(P (N + 1)) ≤
      128 * ε (N + 1) * C_f ^ 3 * u ^ 2 / z.im ^ 2 := by
  have h1 := integral_norm_sq_linearResolventExp_sub_le (hM.symmBernoulli (N + 1)) lam hz hu hCf
    (h := fun k : Fin (N + 1) ↦ f x (w (N + 1) k)) fun k ↦ by
      rw [abs_of_nonneg (hf.nonneg hx (hw k))]; exact hf_bdd hx (hw k)
  simp_rw [weightedResolventFunctional_apply]
  have hsum := sum_upperTri_ierEdgeProb_le hε hf hCf hf_bdd hw
  have hN0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  refine h1.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
  field_simp [hN0, hz.ne']

/-- Pointwise `L²` concentration bound for `resolventFunctionalG` under an inhomogeneous
Erdős–Rényi adjacency ensemble. -/
theorem integral_norm_sq_resolventFunctionalG_sub_le {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {C_f : ℝ}
    {w : ℕ → ℕ → ℝ} (hf : IsIERKernel f) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) {N : ℕ}
    (hε : 0 ≤ ε (N + 1)) (hw : ∀ i : Fin (N + 1), 0 ≤ w (N + 1) i)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (lam : ℝ) {z : ℂ} (hz : 0 < z.im)
    {u : ℝ} (hu : 0 ≤ u) :
    ∫ ω, ‖resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u z -
        ∫ ω', resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω')) u z
          ∂(P (N + 1))‖ ^ 2 ∂(P (N + 1)) ≤
      128 * ε (N + 1) * C_f * u ^ 2 / z.im ^ 2 := by
  have h1 := integral_norm_sq_linearResolventExp_sub_le (hM.symmBernoulli (N + 1)) lam hz hu
    zero_le_one (h := fun _ : Fin (N + 1) ↦ (1 : ℝ)) fun _ ↦ by simp
  simp only [Complex.ofReal_one, one_mul] at h1
  simp_rw [resolventFunctionalG_apply]
  have hsum := sum_upperTri_ierEdgeProb_le hε hf hCf hf_bdd hw
  have hN0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  refine h1.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
  field_simp [hN0, hz.ne']

/-- Variance of `resolventFunctionalG` vanishes as `N → ∞` in the sparse inhomogeneous Erdős–Rényi
regime (`Var[G_N(u, z)] → 0` in Theorem 2.7). -/
theorem tendsto_variance_resolventFunctionalG {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {lam : ℝ}
    {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hf : IsIERKernel f) (hε : IsSparseScaling ε lam)
    (hw : ∀ N (i : Fin N), 0 ≤ w N i) (hM : IsIERAdjacencyEnsemble P M ε f w)
    {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun N ↦ ∫ ω, ‖resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) u z -
        ∫ ω', resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω')) u z
          ∂(P (N + 1))‖ ^ 2 ∂(P (N + 1))) atTop (𝓝 0) := by
  obtain ⟨C_f, hCf_pos, hf_bdd⟩ := hf.exists_pos_bound
  have hε_nn : ∀ N, 0 ≤ ε N := by
    have hd := hε; rw [isSparseScaling_def] at hd; exact hd.2.1
  have hε_lim : Tendsto (fun N ↦ ε (N + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hε.tendsto_zero
  have hrhs : Tendsto (fun N ↦ 128 * ε (N + 1) * C_f * u ^ 2 / z.im ^ 2) atTop (𝓝 0) := by
    simpa using ((hε_lim.const_mul 128).mul_const C_f |>.mul_const (u ^ 2)).div_const (z.im ^ 2)
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ ?_) hrhs
  exact integral_norm_sq_resolventFunctionalG_sub_le hf hCf_pos.le hf_bdd
    (hε_nn (N + 1)) (hw (N + 1)) hM lam hz hu

/-! ### Section 2: `WeightedContSpace` Banach-norm concentration (Proposition 4.7) -/

private lemma integrable_constResolventElem {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} (hM : IsIERAdjacencyEnsemble P M ε f w)
    (lam : ℝ) (N : ℕ) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun ω ↦ constResolventElem (sparseScaledAdj lam (M N ω))
      (hM.isSymm_sparseScaledAdj lam N ω) hz) (P N) :=
  integrable_of_symmBernoulli (hM.symmBernoulli N) fun B ↦
    constResolventElem (sparseScaledAdj lam B.1) (isSymm_sparseScaledAdj lam B.2) hz

private lemma integrable_weightedResolventElem {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) {w : ℕ → ℕ → ℝ}
    (hw : ∀ N (i : Fin N), 0 ≤ w N i) (hM : IsIERAdjacencyEnsemble P M ε f w)
    (lam : ℝ) (N : ℕ) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun ω ↦ weightedResolventElem f hf w (hw N) (sparseScaledAdj lam (M N ω))
      (hM.isSymm_sparseScaledAdj lam N ω) hz) (P N) :=
  integrable_of_symmBernoulli (hM.symmBernoulli N) fun B ↦
    weightedResolventElem f hf w (hw N) (sparseScaledAdj lam B.1)
      (isSymm_sparseScaledAdj lam B.2) hz

private lemma norm_sub_expectation_constResolventElem_apply_le {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → Matrix (Fin N) (Fin N) ℝ}
    {p : Fin N → Fin N → ℝ} (hM : IsSymmetricBernoulliMatrix P M p) (lam : ℝ) {z : ℂ}
    (hz : 0 < z.im) (ω : Ω) (x u : ℝ≥0) :
    ‖(constResolventElem (sparseScaledAdj lam (M ω))
        (isSymm_sparseScaledAdj lam (hM.isSymm ω)) hz -
      ∫ ω', constResolventElem (sparseScaledAdj lam (M ω'))
        (isSymm_sparseScaledAdj lam (hM.isSymm ω')) hz ∂P) (x, u)‖ ≤ 2 := by
  have hint : Integrable (fun ω' ↦ constResolventElem (sparseScaledAdj lam (M ω'))
      (isSymm_sparseScaledAdj lam (hM.isSymm ω')) hz) P :=
    integrable_of_symmBernoulli hM fun B ↦
      constResolventElem (sparseScaledAdj lam B.1) (isSymm_sparseScaledAdj lam B.2) hz
  rw [WeightedContSpace.sub_apply, integral_weightedContSpace_apply hint (x, u)]
  simp_rw [constResolventElem_apply]
  have h1 : ‖resolventFunctionalG (sparseScaledAdj lam (M ω)) (u : ℝ) z‖ ≤ 1 :=
    norm_resolventFunctionalG_le_one _ (isSymm_sparseScaledAdj lam (hM.isSymm ω)) u.coe_nonneg hz
  have h2 : ‖∫ ω', resolventFunctionalG (sparseScaledAdj lam (M ω')) (u : ℝ) z ∂P‖ ≤ 1 := by
    have hpt : ∀ᵐ ω' ∂P, ‖resolventFunctionalG (sparseScaledAdj lam (M ω')) (u : ℝ) z‖ ≤ 1 :=
      Filter.Eventually.of_forall fun ω' ↦ norm_resolventFunctionalG_le_one _
        (isSymm_sparseScaledAdj lam (hM.isSymm ω')) u.coe_nonneg hz
    exact (norm_integral_le_of_norm_le (integrable_const 1) hpt).trans_eq (by simp)
  change ‖resolventFunctionalG (sparseScaledAdj lam (M ω)) (u : ℝ) z -
      ∫ ω', resolventFunctionalG (sparseScaledAdj lam (M ω')) (u : ℝ) z ∂P‖ ≤ 2
  exact (norm_sub_le _ _).trans (by linarith)

private lemma norm_sub_expectation_weightedResolventElem_apply_le {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → Matrix (Fin N) (Fin N) ℝ}
    {p : Fin N → Fin N → ℝ} (hM : IsSymmetricBernoulliMatrix P M p) (lam : ℝ)
    {f : ℝ → ℝ → ℝ} {C_f : ℝ} (hf : IsIERKernel f) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) {w : ℕ → ℕ → ℝ}
    (hw : ∀ i : Fin N, 0 ≤ w N i) {z : ℂ} (hz : 0 < z.im) (ω : Ω) (x u : ℝ≥0) :
    ‖(weightedResolventElem f hf w hw (sparseScaledAdj lam (M ω))
        (isSymm_sparseScaledAdj lam (hM.isSymm ω)) hz -
      ∫ ω', weightedResolventElem f hf w hw (sparseScaledAdj lam (M ω'))
        (isSymm_sparseScaledAdj lam (hM.isSymm ω')) hz ∂P) (x, u)‖ ≤ 2 * C_f := by
  have hint : Integrable (fun ω' ↦ weightedResolventElem f hf w hw (sparseScaledAdj lam (M ω'))
      (isSymm_sparseScaledAdj lam (hM.isSymm ω')) hz) P :=
    integrable_of_symmBernoulli hM fun B ↦
      weightedResolventElem f hf w hw (sparseScaledAdj lam B.1) (isSymm_sparseScaledAdj lam B.2) hz
  rw [WeightedContSpace.sub_apply, integral_weightedContSpace_apply hint (x, u)]
  simp_rw [weightedResolventElem_apply]
  have h1 : ‖weightedResolventFunctional f w (sparseScaledAdj lam (M ω)) z (x : ℝ) (u : ℝ)‖ ≤
      C_f :=
    norm_weightedResolventFunctional_le hf hCf hf_bdd hw
      (isSymm_sparseScaledAdj lam (hM.isSymm ω)) hz x.coe_nonneg u.coe_nonneg
  have h2 : ‖∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M ω')) z (x : ℝ) (u : ℝ)
      ∂P‖ ≤ C_f := by
    have hpt : ∀ᵐ ω' ∂P,
        ‖weightedResolventFunctional f w (sparseScaledAdj lam (M ω')) z (x : ℝ) (u : ℝ)‖ ≤
          C_f :=
      Filter.Eventually.of_forall fun ω' ↦
        norm_weightedResolventFunctional_le hf hCf hf_bdd hw
          (isSymm_sparseScaledAdj lam (hM.isSymm ω')) hz x.coe_nonneg u.coe_nonneg
    exact (norm_integral_le_of_norm_le (integrable_const C_f) hpt).trans_eq (by simp)
  change ‖weightedResolventFunctional f w (sparseScaledAdj lam (M ω)) z (x : ℝ) (u : ℝ) -
      ∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M ω')) z (x : ℝ) (u : ℝ) ∂P‖ ≤
    2 * C_f
  exact (norm_sub_le _ _).trans (by linarith)

private lemma norm_linearResolventExp_sub_u_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) {z : ℂ} (hz : 0 < z.im) {C : ℝ} (hC : 0 ≤ C) {h : Fin N → ℝ}
    (hh : ∀ k, |h k| ≤ C) {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    ‖((N : ℂ))⁻¹ * ∑ k : Fin N,
          (h k : ℂ) * Complex.exp (Complex.I * (u₁ : ℂ) * matResolvent A z k k) -
        ((N : ℂ))⁻¹ * ∑ k : Fin N,
          (h k : ℂ) * Complex.exp (Complex.I * (u₂ : ℂ) * matResolvent A z k k)‖ ≤
      (C / z.im) * |u₁ - u₂| := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp only [CharP.cast_eq_zero, _root_.inv_zero, Finset.univ_eq_empty, Finset.sum_empty,
      mul_zero, sub_self, norm_zero]
    positivity
  · have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, ← Finset.sum_sub_distrib]
    have hsum : ‖∑ k : Fin N,
          ((h k : ℂ) * Complex.exp (Complex.I * (u₁ : ℂ) * matResolvent A z k k) -
           (h k : ℂ) * Complex.exp (Complex.I * (u₂ : ℂ) * matResolvent A z k k))‖ ≤
        (N : ℝ) * ((C / z.im) * |u₁ - u₂|) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp := norm_exp_I_mul_sub_exp_I_mul_le hu₁ hu₂ (im_matResolvent_self_pos hA hz k).le
      have hres := norm_matResolvent_apply_le hA hz k k
      calc |h k| * ‖Complex.exp (Complex.I * (u₁ : ℂ) * matResolvent A z k k) -
              Complex.exp (Complex.I * (u₂ : ℂ) * matResolvent A z k k)‖
          ≤ C * (‖matResolvent A z k k‖ * |u₁ - u₂|) :=
            mul_le_mul (hh k) hexp (norm_nonneg _) hC
        _ ≤ C * (z.im⁻¹ * |u₁ - u₂|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hres (abs_nonneg _)) hC
        _ = (C / z.im) * |u₁ - u₂| := by rw [div_eq_mul_inv]; ring
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_real.le)).trans_eq
      (by field_simp [hN_real.ne'])

private lemma norm_sub_expectation_linearResolventExp_u_lip {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → Matrix (Fin N) (Fin N) ℝ}
    {p : Fin N → Fin N → ℝ} (hM : IsSymmetricBernoulliMatrix P M p) (lam : ℝ) {z : ℂ}
    (hz : 0 < z.im) {C : ℝ} (hC : 0 ≤ C) {h : Fin N → ℝ} (hh : ∀ k, |h k| ≤ C)
    (ω : Ω) {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    let Φ : Matrix (Fin N) (Fin N) ℝ → ℝ → ℂ := fun A u ↦ ((N : ℂ))⁻¹ * ∑ k : Fin N,
      (h k : ℂ) * Complex.exp (Complex.I * (u : ℂ) * matResolvent (sparseScaledAdj lam A) z k k)
    ‖(Φ (M ω) u₁ - ∫ ω', Φ (M ω') u₁ ∂P) - (Φ (M ω) u₂ - ∫ ω', Φ (M ω') u₂ ∂P)‖ ≤
      (2 * C / z.im) * |u₁ - u₂| := by
  intro Φ
  have h1 : ‖Φ (M ω) u₁ - Φ (M ω) u₂‖ ≤ (C / z.im) * |u₁ - u₂| :=
    norm_linearResolventExp_sub_u_le (isSymm_sparseScaledAdj lam (hM.isSymm ω)) hz hC hh hu₁ hu₂
  have hint (u : ℝ) : Integrable (fun ω' ↦ Φ (M ω') u) P :=
    integrable_of_symmBernoulli hM fun B ↦ Φ B.1 u
  have h2 : ‖∫ ω', Φ (M ω') u₁ ∂P - ∫ ω', Φ (M ω') u₂ ∂P‖ ≤ (C / z.im) * |u₁ - u₂| := by
    rw [← integral_sub (hint u₁) (hint u₂)]
    refine (norm_integral_le_of_norm_le (integrable_const ((C / z.im) * |u₁ - u₂|))
      (Filter.Eventually.of_forall fun ω' ↦
        norm_linearResolventExp_sub_u_le (isSymm_sparseScaledAdj lam (hM.isSymm ω'))
          hz hC hh hu₁ hu₂)).trans_eq (by simp)
  rw [show (Φ (M ω) u₁ - ∫ ω', Φ (M ω') u₁ ∂P) - (Φ (M ω) u₂ - ∫ ω', Φ (M ω') u₂ ∂P) =
    (Φ (M ω) u₁ - Φ (M ω) u₂) - (∫ ω', Φ (M ω') u₁ ∂P - ∫ ω', Φ (M ω') u₂ ∂P) by ring]
  exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private lemma exists_u_grid {U δ : ℝ} (hU : 0 ≤ U) (hδ : 0 < δ) :
    ∃ G : Finset ℝ≥0, (∀ v ∈ G, (v : ℝ) ≤ U) ∧
      ∀ u : ℝ≥0, (u : ℝ) ≤ U → ∃ v ∈ G, |(u : ℝ) - (v : ℝ)| ≤ δ := by
  let M : ℕ := Nat.floor (U / δ) + 1
  refine ⟨(Finset.range M).image fun m : ℕ ↦ Real.toNNReal (min (m * δ) U), ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨m, _, rfl⟩
    rw [Real.coe_toNNReal _ (le_min (mul_nonneg (Nat.cast_nonneg m) hδ.le) hU)]
    exact min_le_right _ _
  · intro u hu
    let m : ℕ := Nat.floor ((u : ℝ) / δ)
    have hm_lt : m < M := by
      rw [Nat.lt_succ_iff]
      exact Nat.floor_mono (div_le_div_of_nonneg_right hu hδ.le)
    refine ⟨Real.toNNReal (min (m * δ) U),
      Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm_lt, rfl⟩, ?_⟩
    have hm_le : (m : ℝ) * δ ≤ (u : ℝ) :=
      (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg u.coe_nonneg hδ.le))
    have hlt_m1 : (u : ℝ) < ((m : ℝ) + 1) * δ :=
      (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
    have hmin_eq : min ((m : ℝ) * δ) U = (m : ℝ) * δ := min_eq_left (hm_le.trans hu)
    rw [Real.coe_toNNReal _ (le_min (mul_nonneg (Nat.cast_nonneg m) hδ.le) hU), hmin_eq,
      abs_of_nonneg (sub_nonneg.mpr hm_le)]
    linarith

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {F : ι → α → ℝ} (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, F i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : Integrable (F a) μ := hF a (Finset.mem_insert_self a t)
    have ht : Integrable (fun x ↦ ∑ i ∈ t, F i x) μ :=
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hcongr : (fun x ↦ ∑ i ∈ insert a t, F i x) = fun x ↦ F a x + ∑ i ∈ t, F i x := by
      ext x; exact Finset.sum_insert hat
    rw [hcongr]; exact ha.add ht

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {F : ι → α → ℝ} (hF : ∀ i ∈ s, Integrable (F i) μ) :
    ∫ x, ∑ i ∈ s, F i x ∂μ = ∑ i ∈ s, ∫ x, F i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : Integrable (F a) μ := hF a (Finset.mem_insert_self a t)
    have ht : Integrable (fun x ↦ ∑ i ∈ t, F i x) μ :=
      integrable_finset_sum_real t fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hcongr : (fun x ↦ ∑ i ∈ insert a t, F i x) = fun x ↦ F a x + ∑ i ∈ t, F i x := by
      ext x; exact Finset.sum_insert hat
    rw [hcongr, integral_add ha ht, Finset.sum_insert hat,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_finset_sum_zero {α ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t hat ih =>
    have ha := hf a (Finset.mem_insert_self a t)
    have ht := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert hat] using ha.add ht

private lemma tail_count_eventually_small {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hw : HasLimitingWeightLaw w μ_w) {η : ℝ} (hη : 0 < η) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ᶠ N in atTop,
      (((N + 1 : ℕ) : ℝ))⁻¹ *
        ((Finset.univ.filter fun k : Fin (N + 1) ↦ W ≤ w (N + 1) k).card : ℝ) < η := by
  have hw_def := hw; rw [hasLimitingWeightLaw_def] at hw_def
  have hconv : Tendsto (fun n : ℕ ↦ (μ_w : Measure ℝ) (Set.Ici (n : ℝ))) atTop (𝓝 0) := by
    have hinter : (⋂ n : ℕ, Set.Ici (n : ℝ)) = ∅ := by
      ext y; simp only [Set.mem_iInter, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_forall,
        not_le]
      exact exists_nat_gt y
    have hlim := MeasureTheory.tendsto_measure_iInter_atTop
      (fun n : ℕ ↦ (measurableSet_Ici : MeasurableSet (Set.Ici (n : ℝ))).nullMeasurableSet)
      (fun n m hnm ↦ Set.Ici_subset_Ici.mpr (Nat.cast_le.mpr hnm))
      ⟨0, measure_ne_top (μ_w : Measure ℝ) _⟩
    simpa [Function.comp_def, hinter] using hlim
  have hlt : ∀ᶠ n : ℕ in atTop, (μ_w : Measure ℝ) (Set.Ici (n : ℝ)) < ENNReal.ofReal (η / 2) :=
    hconv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))
  obtain ⟨n₀, hn₀⟩ := ((eventually_ge_atTop 2).and hlt).exists
  have hn₀_ge : 2 ≤ n₀ := hn₀.1
  have hmeas_lt : ((μ_w : Measure ℝ) (Set.Ici (n₀ : ℝ))).toReal < η / 2 := by
    have := ENNReal.toReal_lt_of_lt_ofReal hn₀.2
    simpa [ENNReal.toReal_ofReal (half_pos hη).le] using this
  let W₀ : ℝ := (n₀ : ℝ) + 1
  have hW₀ : 1 ≤ W₀ := by
    have : (2 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀_ge
    dsimp [W₀]; linarith
  let ψ : ℝ →ᵇ ℝ :=
    ⟨⟨fun y ↦ min 1 (max 0 (y - (n₀ : ℝ))),
      continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))⟩,
      1, fun x y ↦ by
        rw [Real.dist_eq]
        have hx0 : 0 ≤ min 1 (max 0 (x - (n₀ : ℝ))) := le_min zero_le_one (le_max_left _ _)
        have hx1 : min 1 (max 0 (x - (n₀ : ℝ))) ≤ 1 := min_le_left _ _
        have hy0 : 0 ≤ min 1 (max 0 (y - (n₀ : ℝ))) := le_min zero_le_one (le_max_left _ _)
        have hy1 : min 1 (max 0 (y - (n₀ : ℝ))) ≤ 1 := min_le_left _ _
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
  have hψ_nonneg (y : ℝ) : 0 ≤ ψ y := le_min zero_le_one (le_max_left _ _)
  have hψ_le_ind (y : ℝ) : ψ y ≤ (Set.Ici (n₀ : ℝ)).indicator (1 : ℝ → ℝ) y := by
    by_cases hy : (n₀ : ℝ) ≤ y
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hy), Pi.one_apply]
      exact min_le_left _ _
    · push Not at hy
      rw [Set.indicator_of_notMem (Set.mem_Ici.not.mpr hy.not_ge)]
      have hmax : max 0 (y - (n₀ : ℝ)) = 0 := max_eq_left (sub_nonpos.mpr hy.le)
      change min 1 (max 0 (y - (n₀ : ℝ))) ≤ 0
      rw [hmax, min_eq_right zero_le_one]
  have hψ_one {y : ℝ} (hy : W₀ ≤ y) : ψ y = 1 := by
    have hge1 : 1 ≤ y - (n₀ : ℝ) := by dsimp [W₀] at hy; linarith
    change min 1 (max 0 (y - (n₀ : ℝ))) = 1
    rw [max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]
  have hμψ_lt : ∫ y, ψ y ∂(μ_w : Measure ℝ) < η / 2 := by
    have hmono : ∫ y, ψ y ∂(μ_w : Measure ℝ) ≤
        ∫ y, (Set.Ici (n₀ : ℝ)).indicator (1 : ℝ → ℝ) y ∂(μ_w : Measure ℝ) :=
      integral_mono (ψ.integrable (μ := (μ_w : Measure ℝ)))
        ((integrable_const (1 : ℝ)).indicator measurableSet_Ici) hψ_le_ind
    rw [integral_indicator_one measurableSet_Ici, Measure.real] at hmono
    exact hmono.trans_lt hmeas_lt
  have htend : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N + 1), ψ (w (N + 1) i))
      atTop (𝓝 (∫ y, ψ y ∂(μ_w : Measure ℝ))) :=
    (tendsto_add_atTop_iff_nat 1).mpr (hw_def.2.2 ψ)
  have hev_lt : ∀ᶠ N in atTop,
      (((N + 1 : ℕ) : ℝ))⁻¹ * ∑ i : Fin (N + 1), ψ (w (N + 1) i) < η :=
    htend.eventually (gt_mem_nhds (by linarith))
  refine ⟨W₀, hW₀, hev_lt.mono fun N hN ↦ ?_⟩
  have hind_le : ((Finset.univ.filter fun k : Fin (N + 1) ↦ W₀ ≤ w (N + 1) k).card : ℝ) ≤
      ∑ i : Fin (N + 1), ψ (w (N + 1) i) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with hk
    · simpa using (hψ_one hk).symm.le
    · simpa using hψ_nonneg (w (N + 1) k)
  exact (mul_le_mul_of_nonneg_left hind_le (by positivity)).trans_lt hN

private lemma exists_finite_kernel_cover {f : ℝ → ℝ → ℝ} (hf : IsLipschitzIERKernel f)
    {W η : ℝ} (hW : 0 ≤ W) (hη : 0 < η) :
    ∃ s : Finset ℝ≥0, ∀ x : ℝ≥0, ∃ x₀ ∈ s, ∀ y : ℝ, 0 ≤ y → y ≤ W →
      |f (x : ℝ) y - f (x₀ : ℝ) y| ≤ η := by
  obtain ⟨C_f, _, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  obtain ⟨C_L, _, hf_lip_right⟩ := hf.exists_lipschitz_right
  let g : ℝ≥0 → ℝ → ℝ := fun x y ↦ f (x : ℝ) (min (max y 0) W)
  have hunif : UniformEquicontinuous g := by
    rw [Metric.uniformEquicontinuous_iff]
    intro δ hδ
    refine ⟨δ / (C_L + 1), by positivity, fun y₁ y₂ hy x ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hclamp_lip : |min (max y₁ 0) W - min (max y₂ 0) W| ≤ |y₁ - y₂| := by
      have h1 : |max y₁ 0 - max y₂ 0| ≤ |y₁ - y₂| := by
        simpa [Real.dist_eq] using ((LipschitzWith.id).max_const (0 : ℝ)).dist_le_mul y₁ y₂
      have h2 : |min (max y₁ 0) W - min (max y₂ 0) W| ≤ |max y₁ 0 - max y₂ 0| := by
        simpa [Real.dist_eq] using
          ((LipschitzWith.id).min_const W).dist_le_mul (max y₁ 0) (max y₂ 0)
      exact h2.trans h1
    have hy₁_nn : 0 ≤ min (max y₁ 0) W := le_min (le_max_right _ _) hW
    have hy₂_nn : 0 ≤ min (max y₂ 0) W := le_min (le_max_right _ _) hW
    calc |g x y₁ - g x y₂|
        ≤ C_L * |min (max y₁ 0) W - min (max y₂ 0) W| :=
          hf_lip_right x.coe_nonneg hy₁_nn hy₂_nn
      _ ≤ (C_L + 1) * |y₁ - y₂| :=
          mul_le_mul (by linarith) hclamp_lip (abs_nonneg _) (by positivity)
      _ < (C_L + 1) * (δ / (C_L + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have hequi : EquicontinuousOn g (Set.Icc 0 W) :=
    hunif.equicontinuous.equicontinuousOn (Set.Icc 0 W)
  have hpt : ∀ y ∈ Set.Icc (0 : ℝ) W, TotallyBounded (range fun x : ℝ≥0 ↦ g x y) := by
    intro y _
    refine (isCompact_Icc (a := (0 : ℝ)) (b := C_f)).totallyBounded.subset ?_
    rintro _ ⟨x, rfl⟩
    have hy_clamp : 0 ≤ min (max y 0) W := le_min (le_max_right _ _) hW
    exact ⟨hf.isIERKernel.nonneg x.coe_nonneg hy_clamp, hf_bdd x.coe_nonneg hy_clamp⟩
  obtain ⟨t, htfin, htcover⟩ := hequi.exists_finite_approx_of_isCompact isCompact_Icc hpt
    (Metric.dist_mem_uniformity hη)
  refine ⟨htfin.toFinset, fun x ↦ ?_⟩
  obtain ⟨x₀, hx₀, hclose⟩ := htcover x
  refine ⟨x₀, htfin.mem_toFinset.mpr hx₀, fun y hy0 hyW ↦ ?_⟩
  have hdist : dist (g x y) (g x₀ y) < η := by
    simpa using hclose y ⟨hy0, hyW⟩
  rw [Real.dist_eq] at hdist
  simpa [g, max_eq_left hy0, min_eq_left hyW] using hdist.le

/-- Banach-space `L²` concentration for `constResolventElem` (`‖G_N - E[G_N]‖ → 0` in `L²` under
the `WeightedContSpace` norm, Proposition 4.7). -/
theorem tendsto_sq_norm_constResolventElem_sub_expectation {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {lam : ℝ}
    {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ}
    (hf : IsIERKernel f) (hε : IsSparseScaling ε lam)
    (hw : ∀ N (i : Fin N), 0 ≤ w N i) (hM : IsIERAdjacencyEnsemble P M ε f w)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun N ↦ ∫ ω, ‖constResolventElem (sparseScaledAdj lam (M (N + 1) ω))
          (hM.isSymm_sparseScaledAdj lam (N + 1) ω) hz -
        ∫ ω', constResolventElem (sparseScaledAdj lam (M (N + 1) ω'))
          (hM.isSymm_sparseScaledAdj lam (N + 1) ω') hz ∂(P (N + 1))‖ ^ 2 ∂(P (N + 1)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hsq_pos : 0 < η := hη
  set U : ℝ := 16 / η
  have hU_nn : 0 ≤ U := by positivity
  have htail_U : 2 / Real.sqrt (1 + U) ≤ Real.sqrt η / 2 := by
    have h16 : 16 / η ≤ 1 + U := by dsimp [U]; linarith
    have hpos : 0 < Real.sqrt (1 + U) := Real.sqrt_pos.mpr (by linarith)
    rw [div_le_div_iff₀ hpos two_pos]
    have h4 : 4 / Real.sqrt η ≤ Real.sqrt (1 + U) :=
      Real.le_sqrt_of_sq_le (by rw [div_pow, Real.sq_sqrt hsq_pos.le]; norm_num; exact h16)
    have hne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
    calc 2 * 2 = Real.sqrt η * (4 / Real.sqrt η) := by field_simp [hne]; ring
      _ ≤ Real.sqrt η * Real.sqrt (1 + U) :=
          mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg η)
  set δ : ℝ := (z.im / 4) * (Real.sqrt η / 2)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨G, _, hG_cov⟩ := exists_u_grid hU_nn hδ_pos
  have hgrid_bd : (2 / z.im) * δ ≤ Real.sqrt η / 4 := by
    dsimp [δ]; field_simp [hz.ne']; norm_num
  have hG_sum_lim : Tendsto (fun N ↦ ∑ v ∈ G, ∫ ω,
      ‖resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (v : ℝ) z -
        ∫ ω', resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω')) (v : ℝ) z
          ∂(P (N + 1))‖ ^ 2 ∂(P (N + 1))) atTop (𝓝 0) :=
    tendsto_finset_sum_zero G fun v _ ↦
      tendsto_variance_resolventFunctionalG hf hε hw hM v.coe_nonneg hz
  have hev_sum := hG_sum_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 4))
  filter_upwards [hev_sum] with N hN_sum
  have hprob : IsProbabilityMeasure (P (N + 1)) := by
    have hdef := hM.symmBernoulli (N + 1)
    rw [isSymmetricBernoulliMatrix_def] at hdef
    exact hdef.1
  have hint_elem := integrable_constResolventElem hM lam (N + 1) hz
  set Δ : Ω (N + 1) → WeightedContSpace := fun ω ↦
    constResolventElem (sparseScaledAdj lam (M (N + 1) ω))
      (hM.isSymm_sparseScaledAdj lam (N + 1) ω) hz -
    ∫ ω', constResolventElem (sparseScaledAdj lam (M (N + 1) ω'))
      (hM.isSymm_sparseScaledAdj lam (N + 1) ω') hz ∂(P (N + 1))
  have hint_G (v : ℝ≥0) : Integrable (fun ω ↦
      ‖resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (v : ℝ) z -
        ∫ ω', resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω')) (v : ℝ) z
          ∂(P (N + 1))‖ ^ 2) (P (N + 1)) :=
    integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
      ‖resolventFunctionalG (sparseScaledAdj lam B.1) (v : ℝ) z -
        ∫ ω', resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω')) (v : ℝ) z
          ∂(P (N + 1))‖ ^ 2
  have hpt_sq (ω : Ω (N + 1)) : ‖Δ ω‖ ^ 2 ≤ η / 2 +
      2 * ∑ v ∈ G, ‖resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (v : ℝ) z -
        ∫ ω', resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω')) (v : ℝ) z
          ∂(P (N + 1))‖ ^ 2 := by
    let S_ω : ℝ := ∑ v ∈ G, ‖resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (v : ℝ) z -
      ∫ ω', resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω')) (v : ℝ) z
        ∂(P (N + 1))‖ ^ 2
    let R_ω : ℝ := Real.sqrt S_ω
    have hS_nn : 0 ≤ S_ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnorm_le : ‖Δ ω‖ ≤ Real.sqrt η / 2 + R_ω := by
      rw [WeightedContSpace.norm_le_iff (by positivity)]
      rintro ⟨x, u⟩
      by_cases hu : U ≤ (u : ℝ)
      · have hle1 := norm_sub_expectation_constResolventElem_apply_le (hM.symmBernoulli (N + 1))
          lam hz ω x u
        have h1U : Real.sqrt (1 + U) ≤ Real.sqrt (1 + (u : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        have hpos : 0 < Real.sqrt (1 + U) := Real.sqrt_pos.mpr (by linarith)
        have h2 : (2 : ℝ) ≤ (Real.sqrt η / 2) * Real.sqrt (1 + (u : ℝ)) := by
          calc (2 : ℝ) = (2 / Real.sqrt (1 + U)) * Real.sqrt (1 + U) :=
                (div_mul_cancel₀ 2 hpos.ne').symm
            _ ≤ (Real.sqrt η / 2) * Real.sqrt (1 + (u : ℝ)) :=
                mul_le_mul htail_U h1U hpos.le (by positivity)
        have h3 : (Real.sqrt η / 2) * Real.sqrt (1 + (u : ℝ)) ≤
            (Real.sqrt η / 2 + R_ω) * Real.sqrt (1 + (u : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _)
        exact hle1.trans (h2.trans h3)
      · push Not at hu
        obtain ⟨v, hvG, huv⟩ := hG_cov u hu.le
        have hlip := norm_sub_expectation_linearResolventExp_u_lip (hM.symmBernoulli (N + 1))
          lam hz zero_le_one (h := fun _ ↦ (1 : ℝ)) (fun _ ↦ by simp) ω u.coe_nonneg
          v.coe_nonneg
        simp only [Complex.ofReal_one, one_mul, mul_one] at hlip
        have hΔu (w : ℝ≥0) : (Δ ω) (x, w) =
            resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (w : ℝ) z -
              ∫ ω', resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω')) (w : ℝ) z
                ∂(P (N + 1)) := by
          dsimp [Δ]; rw [WeightedContSpace.sub_apply, integral_weightedContSpace_apply hint_elem]
          simp [constResolventElem_apply]
        have hdiff_v : ‖Δ ω (x, v)‖ ≤ R_ω := by
          rw [hΔu v, ← Real.sqrt_sq (norm_nonneg _)]
          refine Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun v : ℝ≥0 ↦
            ‖resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (v : ℝ) z -
              ∫ ω', resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω')) (v : ℝ) z
                ∂(P (N + 1))‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hvG)
        have htri := norm_le_norm_sub_add (Δ ω (x, u)) (Δ ω (x, v))
        have huv_diff : ‖Δ ω (x, u) - Δ ω (x, v)‖ ≤ (2 / z.im) * |(u : ℝ) - (v : ℝ)| := by
          rw [hΔu u, hΔu v]; simp_rw [resolventFunctionalG_apply]; exact hlip
        have h1 : ‖Δ ω (x, u)‖ ≤ (2 / z.im) * |(u : ℝ) - (v : ℝ)| + R_ω :=
          htri.trans (add_le_add huv_diff hdiff_v)
        have h2 : (2 / z.im) * |(u : ℝ) - (v : ℝ)| + R_ω ≤ Real.sqrt η / 2 + R_ω := by
          have hstep := mul_le_mul_of_nonneg_left huv (by positivity : 0 ≤ 2 / z.im)
          linarith [Real.sqrt_nonneg η]
        exact (h1.trans h2).trans (le_mul_of_one_le_right (by positivity)
          (Real.one_le_sqrt.mpr (by linarith [u.coe_nonneg])))
    have hsq : ‖Δ ω‖ ^ 2 ≤ (Real.sqrt η / 2 + R_ω) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hRsq : R_ω ^ 2 = S_ω := Real.sq_sqrt hS_nn
    nlinarith [sq_nonneg (Real.sqrt η / 2 - R_ω), Real.sq_sqrt hsq_pos.le]
  have hint_lhs : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2) (P (N + 1)) :=
    integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
      ‖constResolventElem (sparseScaledAdj lam B.1) (isSymm_sparseScaledAdj lam B.2) hz -
        ∫ ω', constResolventElem (sparseScaledAdj lam (M (N + 1) ω'))
          (hM.isSymm_sparseScaledAdj lam (N + 1) ω') hz ∂(P (N + 1))‖ ^ 2
  have hint_rhs : Integrable (fun ω ↦ η / 2 + 2 * ∑ v ∈ G,
      ‖resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω)) (v : ℝ) z -
        ∫ ω', resolventFunctionalG (sparseScaledAdj lam (M (N + 1) ω')) (v : ℝ) z
          ∂(P (N + 1))‖ ^ 2) (P (N + 1)) :=
    (integrable_const _).add ((integrable_finset_sum_real G fun v _ ↦ hint_G v).const_mul 2)
  have hint_mono := integral_mono hint_lhs hint_rhs hpt_sq
  rw [integral_add (integrable_const _)
      ((integrable_finset_sum_real G fun v _ ↦ hint_G v).const_mul 2),
    integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul,
    integral_finset_sum_real G fun v _ ↦ hint_G v] at hint_mono
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  linarith

private lemma norm_weightedResolventFunctional_x_approx {Ω : Type*}
    {N : ℕ} {M : Ω → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {lam : ℝ}
    (hMs : ∀ ω, (M ω).IsSymm) {f : ℝ → ℝ → ℝ} {C_f : ℝ} (hf : IsIERKernel f) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) {w : ℕ → ℕ → ℝ}
    (hw : ∀ i : Fin (N + 1), 0 ≤ w (N + 1) i) {z : ℂ} (hz : 0 < z.im)
    {W σ : ℝ} (hσ : 0 ≤ σ)
    (htail : (((N + 1 : ℕ) : ℝ))⁻¹ *
      ((Finset.univ.filter fun k : Fin (N + 1) ↦ W ≤ w (N + 1) k).card : ℝ) ≤ σ / (4 * C_f))
    {x x₀ : ℝ≥0} (hx₀ : ∀ y : ℝ, 0 ≤ y → y ≤ W → |f (x : ℝ) y - f (x₀ : ℝ) y| ≤ σ / 4)
    (ω : Ω) (u : ℝ≥0) :
    ‖weightedResolventFunctional f w (sparseScaledAdj lam (M ω)) z (x : ℝ) (u : ℝ) -
      weightedResolventFunctional f w (sparseScaledAdj lam (M ω)) z (x₀ : ℝ) (u : ℝ)‖ ≤ σ / 2 := by
  have hN0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have hN_pos : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  rw [weightedResolventFunctional_apply, weightedResolventFunctional_apply, ← mul_sub, norm_mul,
    norm_inv, Complex.norm_natCast, ← Finset.sum_sub_distrib]
  let big := Finset.univ.filter fun k : Fin (N + 1) ↦ W ≤ w (N + 1) k
  let small := Finset.univ.filter fun k : Fin (N + 1) ↦ ¬ (W ≤ w (N + 1) k)
  have hsplit : ∑ k : Fin (N + 1), ((f (x : ℝ) (w (N + 1) k) : ℂ) *
        Complex.exp (Complex.I * (u : ℂ) * matResolvent (sparseScaledAdj lam (M ω)) z k k) -
      (f (x₀ : ℝ) (w (N + 1) k) : ℂ) *
        Complex.exp (Complex.I * (u : ℂ) * matResolvent (sparseScaledAdj lam (M ω)) z k k)) =
      (∑ k ∈ big, _) + (∑ k ∈ small, _) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hterm_le (k : Fin (N + 1)) :
      ‖(f (x : ℝ) (w (N + 1) k) : ℂ) * Complex.exp (Complex.I * (u : ℂ) *
          matResolvent (sparseScaledAdj lam (M ω)) z k k) -
        (f (x₀ : ℝ) (w (N + 1) k) : ℂ) * Complex.exp (Complex.I * (u : ℂ) *
          matResolvent (sparseScaledAdj lam (M ω)) z k k)‖ ≤
        |f (x : ℝ) (w (N + 1) k) - f (x₀ : ℝ) (w (N + 1) k)| := by
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (norm_exp_I_mul_le_one u.coe_nonneg
        (im_matResolvent_self_pos (isSymm_sparseScaledAdj lam (hMs ω)) hz k).le)
  have hbig : (((N + 1 : ℕ) : ℝ))⁻¹ * ‖∑ k ∈ big,
      ((f (x : ℝ) (w (N + 1) k) : ℂ) * Complex.exp (Complex.I * (u : ℂ) *
          matResolvent (sparseScaledAdj lam (M ω)) z k k) -
        (f (x₀ : ℝ) (w (N + 1) k) : ℂ) * Complex.exp (Complex.I * (u : ℂ) *
          matResolvent (sparseScaledAdj lam (M ω)) z k k))‖ ≤ σ / 4 := by
    have hterm_big (k : Fin (N + 1)) :
        |f (x : ℝ) (w (N + 1) k) - f (x₀ : ℝ) (w (N + 1) k)| ≤ C_f := by
      have h1 := hf.nonneg x.coe_nonneg (hw k)
      have h2 := hf.nonneg x₀.coe_nonneg (hw k)
      have hb1 := hf_bdd x.coe_nonneg (hw k)
      have hb2 := hf_bdd x₀.coe_nonneg (hw k)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hs : ‖∑ k ∈ big, _‖ ≤ (big.card : ℝ) * C_f :=
      (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ (hterm_le k).trans (hterm_big k)).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul]))
    rcases eq_or_lt_of_le hCf with rfl | hCf_pos
    · have hs0 : ‖∑ k ∈ big, _‖ ≤ 0 := hs.trans_eq (mul_zero _)
      have hle0 : (((N + 1 : ℕ) : ℝ))⁻¹ * ‖∑ k ∈ big, _‖ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hN_pos.le) hs0
      linarith
    · calc (((N + 1 : ℕ) : ℝ))⁻¹ * ‖∑ k ∈ big, _‖
          ≤ (((N + 1 : ℕ) : ℝ))⁻¹ * ((big.card : ℝ) * C_f) :=
            mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hN_pos.le)
        _ = C_f * ((((N + 1 : ℕ) : ℝ))⁻¹ * (big.card : ℝ)) := by ring
        _ ≤ C_f * (σ / (4 * C_f)) := mul_le_mul_of_nonneg_left htail hCf_pos.le
        _ = σ / 4 := by field_simp [hCf_pos.ne']
  have hsmall : (((N + 1 : ℕ) : ℝ))⁻¹ * ‖∑ k ∈ small,
      ((f (x : ℝ) (w (N + 1) k) : ℂ) * Complex.exp (Complex.I * (u : ℂ) *
          matResolvent (sparseScaledAdj lam (M ω)) z k k) -
        (f (x₀ : ℝ) (w (N + 1) k) : ℂ) * Complex.exp (Complex.I * (u : ℂ) *
          matResolvent (sparseScaledAdj lam (M ω)) z k k))‖ ≤ σ / 4 := by
    have hterm_small (k : Fin (N + 1)) (hk : k ∈ small) :
        |f (x : ℝ) (w (N + 1) k) - f (x₀ : ℝ) (w (N + 1) k)| ≤ σ / 4 :=
      hx₀ (w (N + 1) k) (hw k) (le_of_not_ge (Finset.mem_filter.mp hk).2)
    have hcard_le : (small.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin (N + 1))
    have hs : ‖∑ k ∈ small, _‖ ≤ ((N + 1 : ℕ) : ℝ) * (σ / 4) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ (hterm_le k).trans
        (hterm_small k hk)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]) |>.trans
        (mul_le_mul_of_nonneg_right hcard_le (by positivity)))
    calc (((N + 1 : ℕ) : ℝ))⁻¹ * ‖∑ k ∈ small, _‖
        ≤ (((N + 1 : ℕ) : ℝ))⁻¹ * (((N + 1 : ℕ) : ℝ) * (σ / 4)) :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hN_pos.le)
      _ = σ / 4 := by field_simp [hN0]
  calc (((N + 1 : ℕ) : ℝ))⁻¹ * ‖∑ k : Fin (N + 1), _‖
      ≤ (((N + 1 : ℕ) : ℝ))⁻¹ * (‖∑ k ∈ big, _‖ + ‖∑ k ∈ small, _‖) := by
        rw [hsplit]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hN_pos.le)
    _ = (((N + 1 : ℕ) : ℝ))⁻¹ * ‖∑ k ∈ big, _‖ +
        (((N + 1 : ℕ) : ℝ))⁻¹ * ‖∑ k ∈ small, _‖ := by ring
    _ ≤ σ / 4 + σ / 4 := add_le_add hbig hsmall
    _ = σ / 2 := by ring

/-- Banach-space `L²` concentration for `weightedResolventElem` (`‖g_N - E[g_N]‖ → 0` in `L²` under
the `WeightedContSpace` norm, Proposition 4.7). -/
theorem tendsto_sq_norm_weightedResolventElem_sub_expectation {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {lam : ℝ}
    {f : ℝ → ℝ → ℝ} {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hε : IsSparseScaling ε lam)
    (hw : HasLimitingWeightLaw w μ_w) (hM : IsIERAdjacencyEnsemble P M ε f w)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun N ↦ ∫ ω, ‖weightedResolventElem f hf.isIERKernel w
          ((hasLimitingWeightLaw_def w μ_w ▸ hw).1 (N + 1))
          (sparseScaledAdj lam (M (N + 1) ω)) (hM.isSymm_sparseScaledAdj lam (N + 1) ω) hz -
        ∫ ω', weightedResolventElem f hf.isIERKernel w
          ((hasLimitingWeightLaw_def w μ_w ▸ hw).1 (N + 1))
          (sparseScaledAdj lam (M (N + 1) ω')) (hM.isSymm_sparseScaledAdj lam (N + 1) ω') hz
          ∂(P (N + 1))‖ ^ 2 ∂(P (N + 1))) atTop (𝓝 0) := by
  have hw_nn : ∀ N (i : Fin N), 0 ≤ w N i := (hasLimitingWeightLaw_def w μ_w ▸ hw).1
  obtain ⟨C_f, hCf_pos, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  rw [Metric.tendsto_nhds]
  intro η hη
  set σ : ℝ := Real.sqrt η / 4
  have hσ_pos : 0 < σ := by positivity
  set U : ℝ := (2 * C_f / σ) ^ 2
  have hU_nn : 0 ≤ U := sq_nonneg _
  have htail_U : 2 * C_f / Real.sqrt (1 + U) ≤ σ := by
    have hsq : (2 * C_f / σ) ^ 2 ≤ 1 + U := by dsimp [U]; linarith
    have hpos : 0 < Real.sqrt (1 + U) := Real.sqrt_pos.mpr (by linarith)
    rw [div_le_iff₀ hpos]
    calc 2 * C_f = σ * (2 * C_f / σ) := (mul_div_cancel₀ _ hσ_pos.ne').symm
      _ ≤ σ * Real.sqrt (1 + U) := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq) hσ_pos.le
  obtain ⟨W, hW_ge1, htail_W⟩ := tail_count_eventually_small hw (η := σ / (4 * C_f)) (by positivity)
  have hW_nn : 0 ≤ W := zero_le_one.trans hW_ge1
  obtain ⟨s, hs_cov⟩ := exists_finite_kernel_cover hf hW_nn (η := σ / 4) (by positivity)
  set δ : ℝ := (z.im / (2 * C_f)) * (σ / 2)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨G, _, hG_cov⟩ := exists_u_grid hU_nn hδ_pos
  have hgrid_bd : (2 * C_f / z.im) * δ ≤ σ / 2 := by
    dsimp [δ]; field_simp [hz.ne', hCf_pos.ne']; exact le_rfl
  have hsum_lim : Tendsto (fun N ↦ ∑ p ∈ s ×ˢ G, ∫ ω,
      ‖weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω)) z (p.1 : ℝ) (p.2 : ℝ) -
        ∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω'))
          z (p.1 : ℝ) (p.2 : ℝ) ∂(P (N + 1))‖ ^ 2 ∂(P (N + 1))) atTop (𝓝 0) := by
    have hε_lim : Tendsto (fun N ↦ ε (N + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hε.tendsto_zero
    have hε_nn : ∀ N, 0 ≤ ε N := (isSparseScaling_def ε lam ▸ hε).2.1
    have hterm (p : ℝ≥0 × ℝ≥0) : Tendsto (fun N ↦ ∫ ω,
        ‖weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω)) z
            (p.1 : ℝ) (p.2 : ℝ) -
          ∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω'))
            z (p.1 : ℝ) (p.2 : ℝ) ∂(P (N + 1))‖ ^ 2 ∂(P (N + 1))) atTop (𝓝 0) := by
      have hrhs : Tendsto (fun N ↦ 128 * ε (N + 1) * C_f ^ 3 * (p.2 : ℝ) ^ 2 / z.im ^ 2)
          atTop (𝓝 0) := by
        simpa using ((hε_lim.const_mul 128).mul_const (C_f ^ 3) |>.mul_const
          ((p.2 : ℝ) ^ 2)).div_const (z.im ^ 2)
      refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ ?_) hrhs
      exact integral_norm_sq_weightedResolventFunctional_sub_le hf.isIERKernel hCf_pos.le hf_bdd
        (hε_nn (N + 1)) (hw_nn (N + 1)) hM lam hz p.1.coe_nonneg p.2.coe_nonneg
    exact tendsto_finset_sum_zero (s ×ˢ G) fun p _ ↦ hterm p
  have hev_sum := hsum_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 4))
  filter_upwards [htail_W, hev_sum] with N hN_tail hN_sum
  have hprob : IsProbabilityMeasure (P (N + 1)) := by
    have hdef := hM.symmBernoulli (N + 1)
    rw [isSymmetricBernoulliMatrix_def] at hdef
    exact hdef.1
  have hint_elem := integrable_weightedResolventElem hf.isIERKernel hw_nn hM lam (N + 1) hz
  set Δ : Ω (N + 1) → WeightedContSpace := fun ω ↦
    weightedResolventElem f hf.isIERKernel w (hw_nn (N + 1)) (sparseScaledAdj lam (M (N + 1) ω))
      (hM.isSymm_sparseScaledAdj lam (N + 1) ω) hz -
    ∫ ω', weightedResolventElem f hf.isIERKernel w (hw_nn (N + 1))
      (sparseScaledAdj lam (M (N + 1) ω')) (hM.isSymm_sparseScaledAdj lam (N + 1) ω') hz
      ∂(P (N + 1))
  have hx_approx (x x₀ : ℝ≥0)
      (hx₀ : ∀ y : ℝ, 0 ≤ y → y ≤ W → |f (x : ℝ) y - f (x₀ : ℝ) y| ≤ σ / 4)
      (ω : Ω (N + 1)) (u : ℝ≥0) :=
    norm_weightedResolventFunctional_x_approx (lam := lam)
      (hM.symmBernoulli (N + 1)).isSymm hf.isIERKernel
      hCf_pos.le hf_bdd (hw_nn (N + 1)) hz hσ_pos.le hN_tail.le hx₀ ω u
  have hΔ_eval (y u : ℝ≥0) (ω : Ω (N + 1)) : Δ ω (y, u) =
      weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω)) z (y : ℝ) (u : ℝ) -
        ∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω')) z
          (y : ℝ) (u : ℝ) ∂(P (N + 1)) := by
    dsimp [Δ]; rw [WeightedContSpace.sub_apply, integral_weightedContSpace_apply hint_elem]
    simp [weightedResolventElem_apply]
  have hΔ_x_approx (x x₀ : ℝ≥0)
      (hx₀ : ∀ y : ℝ, 0 ≤ y → y ≤ W → |f (x : ℝ) y - f (x₀ : ℝ) y| ≤ σ / 4)
      (ω : Ω (N + 1)) (u : ℝ≥0) : ‖Δ ω (x, u) - Δ ω (x₀, u)‖ ≤ σ := by
    rw [hΔ_eval x u ω, hΔ_eval x₀ u ω]
    have hmean_diff : ‖∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω'))
          z (x : ℝ) (u : ℝ) ∂(P (N + 1)) -
        ∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω'))
          z (x₀ : ℝ) (u : ℝ) ∂(P (N + 1))‖ ≤ σ / 2 := by
      rw [← integral_sub
        (integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
          weightedResolventFunctional f w (sparseScaledAdj lam B.1) z (x : ℝ) (u : ℝ))
        (integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
          weightedResolventFunctional f w (sparseScaledAdj lam B.1) z (x₀ : ℝ) (u : ℝ))]
      exact (norm_integral_le_of_norm_le (integrable_const (σ / 2))
        (Filter.Eventually.of_forall fun ω' ↦ hx_approx x x₀ hx₀ ω' u)).trans_eq (by simp)
    rw [show
      (weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω)) z (x : ℝ) (u : ℝ) -
        ∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω')) z
          (x : ℝ) (u : ℝ) ∂(P (N + 1))) -
      (weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω)) z (x₀ : ℝ) (u : ℝ) -
        ∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω')) z
          (x₀ : ℝ) (u : ℝ) ∂(P (N + 1))) =
      (weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω)) z (x : ℝ) (u : ℝ) -
        weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω)) z (x₀ : ℝ) (u : ℝ)) -
      (∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω')) z
          (x : ℝ) (u : ℝ) ∂(P (N + 1)) -
        ∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω')) z
          (x₀ : ℝ) (u : ℝ) ∂(P (N + 1))) by ring]
    exact ((norm_sub_le _ _).trans (add_le_add (hx_approx x x₀ hx₀ ω u) hmean_diff)).trans_eq
      (by ring)
  have hint_pt (p : ℝ≥0 × ℝ≥0) : Integrable (fun ω ↦
      ‖weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω)) z (p.1 : ℝ) (p.2 : ℝ) -
        ∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω')) z
          (p.1 : ℝ) (p.2 : ℝ) ∂(P (N + 1))‖ ^ 2) (P (N + 1)) :=
    integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
      ‖weightedResolventFunctional f w (sparseScaledAdj lam B.1) z (p.1 : ℝ) (p.2 : ℝ) -
        ∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω')) z
          (p.1 : ℝ) (p.2 : ℝ) ∂(P (N + 1))‖ ^ 2
  have hpt_sq (ω : Ω (N + 1)) : ‖Δ ω‖ ^ 2 ≤ η / 2 +
      2 * ∑ p ∈ s ×ˢ G,
        ‖weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω)) z
            (p.1 : ℝ) (p.2 : ℝ) -
          ∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω')) z
            (p.1 : ℝ) (p.2 : ℝ) ∂(P (N + 1))‖ ^ 2 := by
    let S_ω : ℝ := ∑ p ∈ s ×ˢ G,
      ‖weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω)) z (p.1 : ℝ) (p.2 : ℝ) -
        ∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω')) z
          (p.1 : ℝ) (p.2 : ℝ) ∂(P (N + 1))‖ ^ 2
    let R_ω : ℝ := Real.sqrt S_ω
    have hS_nn : 0 ≤ S_ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnorm_le : ‖Δ ω‖ ≤ 2 * σ + R_ω := by
      rw [WeightedContSpace.norm_le_iff (by positivity)]
      rintro ⟨x, u⟩
      by_cases hu : U ≤ (u : ℝ)
      · have hle1 := norm_sub_expectation_weightedResolventElem_apply_le (hM.symmBernoulli (N + 1))
          lam hf.isIERKernel hCf_pos.le hf_bdd (hw_nn (N + 1)) hz ω x u
        have h1U : Real.sqrt (1 + U) ≤ Real.sqrt (1 + (u : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        have hpos : 0 < Real.sqrt (1 + U) := Real.sqrt_pos.mpr (by linarith)
        have h2 : 2 * C_f ≤ σ * Real.sqrt (1 + (u : ℝ)) := by
          calc 2 * C_f = (2 * C_f / Real.sqrt (1 + U)) * Real.sqrt (1 + U) :=
                (div_mul_cancel₀ _ hpos.ne').symm
            _ ≤ σ * Real.sqrt (1 + (u : ℝ)) :=
                mul_le_mul htail_U h1U hpos.le hσ_pos.le
        exact hle1.trans (h2.trans (mul_le_mul_of_nonneg_right
          (by linarith [Real.sqrt_nonneg S_ω]) (Real.sqrt_nonneg _)))
      · push Not at hu
        obtain ⟨x₀, hx₀s, hx₀_cov⟩ := hs_cov x
        obtain ⟨v, hvG, huv⟩ := hG_cov u hu.le
        have hx_err := hΔ_x_approx x x₀ hx₀_cov ω u
        have hlip := norm_sub_expectation_linearResolventExp_u_lip (hM.symmBernoulli (N + 1))
          lam hz hCf_pos.le (h := fun k : Fin (N + 1) ↦ f (x₀ : ℝ) (w (N + 1) k)) (fun k ↦ by
            rw [abs_of_nonneg (hf.isIERKernel.nonneg x₀.coe_nonneg (hw_nn (N + 1) k))]
            exact hf_bdd x₀.coe_nonneg (hw_nn (N + 1) k)) ω u.coe_nonneg v.coe_nonneg
        have hu_v_err : ‖Δ ω (x₀, u) - Δ ω (x₀, v)‖ ≤ σ / 2 := by
          rw [hΔ_eval x₀ u ω, hΔ_eval x₀ v ω]
          simp_rw [weightedResolventFunctional_apply]
          exact hlip.trans ((mul_le_mul_of_nonneg_left huv (by positivity)).trans hgrid_bd)
        have hv_err : ‖Δ ω (x₀, v)‖ ≤ R_ω := by
          rw [hΔ_eval x₀ v ω, ← Real.sqrt_sq (norm_nonneg _)]
          refine Real.sqrt_le_sqrt (show ‖weightedResolventFunctional f w
              (sparseScaledAdj lam (M (N + 1) ω)) z (x₀ : ℝ) (v : ℝ) -
                ∫ ω', weightedResolventFunctional f w
                  (sparseScaledAdj lam (M (N + 1) ω')) z (x₀ : ℝ) (v : ℝ) ∂(P (N + 1))‖ ^ 2 ≤ S_ω
            from Finset.single_le_sum (s := s ×ˢ G) (a := (x₀, v))
              (f := fun p : ℝ≥0 × ℝ≥0 ↦
                ‖weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω)) z
                    (p.1 : ℝ) (p.2 : ℝ) -
                  ∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω')) z
                    (p.1 : ℝ) (p.2 : ℝ) ∂(P (N + 1))‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_product.mpr ⟨hx₀s, hvG⟩))
        have htri : ‖Δ ω (x, u)‖ ≤
            ‖Δ ω (x, u) - Δ ω (x₀, u)‖ + ‖Δ ω (x₀, u) - Δ ω (x₀, v)‖ + ‖Δ ω (x₀, v)‖ := by
          have h1 := norm_le_norm_sub_add (Δ ω (x, u)) (Δ ω (x₀, u))
          have h2 := norm_le_norm_sub_add (Δ ω (x₀, u)) (Δ ω (x₀, v))
          linarith
        have htot : ‖Δ ω (x, u)‖ ≤ 2 * σ + R_ω := by linarith
        exact htot.trans (le_mul_of_one_le_right (by positivity)
          (Real.one_le_sqrt.mpr (by linarith [u.coe_nonneg])))
    have hsq : ‖Δ ω‖ ^ 2 ≤ (2 * σ + R_ω) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hRsq : R_ω ^ 2 = S_ω := Real.sq_sqrt hS_nn
    have hσsq : (2 * σ) ^ 2 = η / 4 := by
      dsimp [σ]; rw [show 2 * (Real.sqrt η / 4) = Real.sqrt η / 2 by ring, div_pow,
        Real.sq_sqrt hη.le]; norm_num
    nlinarith [sq_nonneg (2 * σ - R_ω)]
  have hint_lhs : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2) (P (N + 1)) :=
    integrable_of_symmBernoulli (hM.symmBernoulli (N + 1)) fun B ↦
      ‖weightedResolventElem f hf.isIERKernel w (hw_nn (N + 1)) (sparseScaledAdj lam B.1)
          (isSymm_sparseScaledAdj lam B.2) hz -
        ∫ ω', weightedResolventElem f hf.isIERKernel w (hw_nn (N + 1))
          (sparseScaledAdj lam (M (N + 1) ω')) (hM.isSymm_sparseScaledAdj lam (N + 1) ω') hz
          ∂(P (N + 1))‖ ^ 2
  have hint_rhs : Integrable (fun ω ↦ η / 2 + 2 * ∑ p ∈ s ×ˢ G,
      ‖weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω)) z (p.1 : ℝ) (p.2 : ℝ) -
        ∫ ω', weightedResolventFunctional f w (sparseScaledAdj lam (M (N + 1) ω')) z
          (p.1 : ℝ) (p.2 : ℝ) ∂(P (N + 1))‖ ^ 2) (P (N + 1)) :=
    (integrable_const _).add ((integrable_finset_sum_real (s ×ˢ G) fun p _ ↦ hint_pt p).const_mul 2)
  have hint_mono := integral_mono hint_lhs hint_rhs hpt_sq
  rw [integral_add (integrable_const _)
      ((integrable_finset_sum_real (s ×ˢ G) fun p _ ↦ hint_pt p).const_mul 2),
    integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul,
    integral_finset_sum_real (s ×ˢ G) fun p _ ↦ hint_pt p] at hint_mono
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  linarith

end Papers.arxiv_2312_02805

end
