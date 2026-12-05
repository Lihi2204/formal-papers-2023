module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Wilder Lavington, Sharan Vaswani,
   Reza Babanezhad, Mark Schmidt, Nicolas Le Roux, "Target-based Surrogates for Stochastic
   Optimization", arXiv:2302.02607 (v1), https://arxiv.org/abs/2302.02607v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02607.Convergence
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Target-based Surrogates for Stochastic Optimization: Convergence Counterexamples & Witness

Genuine-carrier counterexamples refuting the two compiled statement discrepancies in
`Sections/Stochastic.tex` (`prop:gd_sc_bnd`, lines 43 and 54; see `README.md#formalization-notes`),
together with an
intended-domain two-sample instantiation of `sso_constant_stepsize_bound` via `ssoAlg1TargetSeq`
for `arXiv:2302.02607v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_02607.sso_exponential_printed_c2_counterexample`: genuine-carrier
  counterexample on `EuclideanSpace ℝ (Fin 1)` refuting the printed `c_2` factor in
  `prop:gd_sc_bnd` part (b) (`Sections/Stochastic.tex:52-54`).
- `Papers.arxiv_2302_02607.sso_general_printed_no_sqrt_counterexample`: genuine-carrier
  counterexample on `EuclideanSpace ℝ (Fin 9)` refuting the un-square-rooted projection-error
  contraction factor in `prop:gd_sc_bnd` (`Sections/Stochastic.tex:43`).
- `Papers.arxiv_2302_02607.twoSampleConstantStep_witness`: two-sample strongly convex linear
  model witness driven by `ssoAlg1TargetSeq` (`m = 1`) with `σ^2 = 1 / 2` and positive bounded
  projection error `ε = 1 / 2`.

## Source correspondence & errata

- `Sections/Stochastic.tex` (`prop:gd_sc_bnd`, lines 42-54): counterexamples for the two compiled
  statement discrepancies and intended-domain constant step-size instantiation. See
  `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2302_02607

open Filter Set Topology TauCeti PaperLib
open scoped BigOperators InnerProductSpace

private lemma expect_snoc_witness {n t : ℕ} (φ : (Fin (t + 1) → Fin n) → ℝ) :
    (𝔼 ω : Fin (t + 1) → Fin n, φ ω) =
      𝔼 ω₀ : Fin t → Fin n, 𝔼 i : Fin n, φ (Fin.snoc ω₀ i) := by
  let e : (Fin n × (Fin t → Fin n)) ≃ (Fin (t + 1) → Fin n) := Fin.snocEquiv fun _ ↦ Fin n
  have hsum : (∑ ω, φ ω) = ∑ ω₀ : Fin t → Fin n, ∑ i : Fin n, φ (Fin.snoc ω₀ i) := by
    rw [← Equiv.sum_comp e φ]; exact Fintype.sum_prod_type_right _
  have hcard : (Fintype.card (Fin (t + 1) → Fin n) : ℝ) =
      (Fintype.card (Fin t → Fin n) : ℝ) * (Fintype.card (Fin n) : ℝ) := by
    rw [← Nat.cast_mul, mul_comm, ← Fintype.card_prod, Fintype.card_congr e]
  simp only [expect_univ_eq_inv_card_mul, ← Finset.mul_sum, hsum, hcard, mul_inv_rev]
  rw [mul_comm ((Fintype.card (Fin n) : ℝ)⁻¹), mul_assoc]

private lemma Icc_succ_right_eq_insert_witness {a b : ℕ} (hab : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma hasFDerivAt_quad1d (a b c d u : ℝ) :
    HasFDerivAt (fun r : ℝ ↦ a + b * (r - c) + (d / 2) * (r - c) ^ 2)
      (innerSL ℝ (b + d * (u - c))) u := by
  have hs := (hasDerivAt_id u).sub_const c
  have hd : HasDerivAt (fun r : ℝ ↦ a + b * (r - c) + (d / 2) * (r - c) ^ 2)
      (b + d * (u - c)) u := by
    convert ((hasFDerivAt_const a u).hasDerivAt.add (hs.const_mul b)).add
      ((hs.mul hs).const_mul (d / 2)) using 1
    · ext r; simp only [Pi.add_apply, Pi.mul_apply, id_eq]; ring
    · simp only [zero_apply, zero_add, mul_one, id_eq]; ring
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ (b + d * (u - c)) =
      innerSL ℝ (b + d * (u - c)) := by ext; simp
  rwa [hasDerivAt_iff_hasFDerivAt, hclm] at hd

private lemma quad_sep_setup {n : ℕ} {L : ℝ} (hL : 0 < L) :
    let ℓCoord : Fin n → ℝ → ℝ := fun _ u ↦ (L / 2) * u ^ 2
    let dℓCoord : Fin n → ℝ → ℝ := fun _ u ↦ L * u
    (∀ i : Fin n, ConvexOn ℝ univ (sepCoordLoss ℓCoord i)) ∧
      (∀ i : Fin n, HasLipschitzGrad L (sepCoordLoss ℓCoord i) (sepCoordGrad dℓCoord i)) ∧
      StrongConvexOn univ (L / (n : ℝ)) (sepTargetLoss ℓCoord) ∧
      IsMinOn (sepTargetLoss ℓCoord) univ 0 ∧
      targetGradNoiseSq (sepTargetGrad dℓCoord) (sepCoordGrad dℓCoord) 0 = 0 := by
  intro ℓCoord dℓCoord
  have hsc0 : StrongConvexOn univ L (fun u : ℝ ↦ (L / 2) * u ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using (strongConvexOn_half_mul_norm_sq (E := ℝ) L)
  have hcvx : ConvexOn ℝ univ (fun u : ℝ ↦ (L / 2) * u ^ 2) := ⟨convex_univ,
    fun _ hx _ hy _ _ ha hb hab ↦ (hsc0.2 hx hy ha hb hab).trans (sub_le_self _ (by positivity))⟩
  have hsm : HasLipschitzGrad L (fun u : ℝ ↦ (L / 2) * u ^ 2) (fun u : ℝ ↦ L * u) :=
    ⟨hL.le, fun u ↦ by simpa using hasFDerivAt_quad1d 0 0 0 L u, fun x y ↦ by
      simp only [Real.norm_eq_abs]; rw [← mul_sub, abs_mul, abs_of_pos hL]⟩
  have hloss : sepTargetLoss ℓCoord = fun z : EuclideanSpace ℝ (Fin n) ↦
      (L / (n : ℝ)) / 2 * ‖z‖ ^ 2 := by
    ext z; rw [sepTargetLoss_def, expect_univ_eq_inv_card_mul, Fintype.card_fin,
      EuclideanSpace.norm_sq_eq]; simp only [ℓCoord, ← Finset.mul_sum, Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨fun _ ↦ convexOn_sepCoordLoss hcvx, fun _ ↦ hasLipschitzGrad_sepCoordLoss hsm,
    hloss ▸ strongConvexOn_half_mul_norm_sq (L / (n : ℝ)), fun z _ ↦ ?_, ?_⟩
  · change (sepTargetLoss ℓCoord) 0 ≤ (sepTargetLoss ℓCoord) z; rw [hloss]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  · rw [targetGradNoiseSq_def]
    have h0 : ∀ i : Fin n, sepCoordGrad dℓCoord i 0 = 0 := fun i ↦ by
      ext j; by_cases hji : j = i; · subst hji; simp [dℓCoord]
      · simp [sepCoordGrad_apply_ne dℓCoord hji]
    simp [h0, sepTargetGrad_def]

private def expC2Val (ηPrime : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 - ηPrime (t + 1)) * expC2Val ηPrime t + 1

/-- Genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 1)` (`n = 1`, `L = 1`, `μ = 1`,
`κ = 1`, `T = 16`, `β = 1`, `z₁ = zStar = 0`, `σ^2 = 0`, `ε = 1`) refuting the printed `c_2`
factor `exp(β ln(T) / (2 κ ln(T / β)))`. -/
theorem sso_exponential_printed_c2_counterexample :
    let ℓCoord : Fin 1 → ℝ → ℝ := fun _ u ↦ (1 / 2) * u ^ 2
    let dℓCoord : Fin 1 → ℝ → ℝ := fun _ u ↦ 1 * u
    let ℓ := sepTargetLoss ℓCoord; let gradL := sepTargetGrad dℓCoord
    let ℓi := sepCoordLoss ℓCoord; let gradLi := sepCoordGrad dℓCoord
    let α := expStepFactor 1 16; let ηPrime : ℕ → ℝ := fun s ↦ α ^ s / (2 * 1)
    let c₁ := Real.exp (1 / (4 * (1 / 1 : ℝ)) * (2 * 1 / Real.log ((16 : ℝ) / 1)))
    let c₂ := Real.exp (1 * Real.log (16 : ℝ) / (2 * (1 / 1 : ℝ) * Real.log ((16 : ℝ) / 1)))
    ∃ approxStep : ∀ t : ℕ, (Fin t → Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 1),
      (∀ i : Fin 1, ConvexOn ℝ univ (ℓi i)) ∧ (∀ i : Fin 1, HasLipschitzGrad 1 (ℓi i) (gradLi i)) ∧
      StrongConvexOn univ 1 ℓ ∧ IsMinOn ℓ univ 0 ∧
      (∀ t : ℕ, t < 16 → ∀ ω : Fin (t + 1) → Fin 1,
        projError (zSeq 0 approxStep (t + 1) ω)
          (zBarSeq univ gradLi ηPrime 0 approxStep t ω) ≤ 1) ∧
      c₁ * Real.exp (-(16 : ℝ) / (4 * (1 / 1 : ℝ)) * (α / Real.log ((16 : ℝ) / 1))) *
          ‖(0 : EuclideanSpace ℝ (Fin 1)) - 0‖ +
        4 * (1 / 1 : ℝ) * c₁ * Real.log ((16 : ℝ) / 1) /
          (1 * Real.exp 1 * α * Real.sqrt (16 : ℝ)) *
          Real.sqrt (targetGradNoiseSq gradL gradLi 0) + 2 * 1 * c₂ <
        𝔼 ω : Fin 16 → Fin 1, ‖zSeq 0 approxStep 16 ω - 0‖ := by
  intro ℓCoord dℓCoord ℓ gradL ℓi gradLi α ηPrime c₁ c₂
  let approxStep : ∀ t : ℕ, (Fin t → Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 1) :=
    fun t _ _ ↦ EuclideanSpace.single 0 (expC2Val ηPrime (t + 1))
  obtain ⟨hconv, hsmooth, hsc, hmin, hσ0⟩ := quad_sep_setup (n := 1) (L := 1) zero_lt_one
  have hzSeq_eq : ∀ t (ω : Fin t → Fin 1),
      zSeq 0 approxStep t ω = EuclideanSpace.single 0 (expC2Val ηPrime t) := fun t _ ↦ by
    cases t with | zero => ext i; simp [expC2Val] | succ t => rw [zSeq_succ]
  have hns : ∀ r : ℝ, ‖EuclideanSpace.single (0 : Fin 1) r‖ = |r| := fun r ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  have herr : ∀ t : ℕ, t < 16 → ∀ ω : Fin (t + 1) → Fin 1,
      projError (zSeq 0 approxStep (t + 1) ω)
        (zBarSeq univ gradLi ηPrime 0 approxStep t ω) ≤ 1 := fun t _ ω ↦ by
    rw [projError_apply, zBarSeq_def,
      Optimization.convexProj_eq_self_of_mem convex_univ (mem_univ _), hzSeq_eq, hzSeq_eq]
    have hdiff : EuclideanSpace.single (0 : Fin 1) (expC2Val ηPrime (t + 1)) -
        (EuclideanSpace.single 0 (expC2Val ηPrime t) - ηPrime (t + 1) • gradLi (ω (Fin.last t))
          (EuclideanSpace.single 0 (expC2Val ηPrime t))) = EuclideanSpace.single 0 1 := by
      rw [Subsingleton.elim (ω (Fin.last t)) 0]; ext j; rw [Subsingleton.elim j 0]
      simp [expC2Val, gradLi, dℓCoord]; ring
    rw [hdiff, hns]; norm_num
  have hα0 : 0 < α := expStepFactor_pos (by decide) zero_lt_one
  have hα1 : α < 1 := expStepFactor_lt_one (by decide) zero_lt_one (by norm_num)
  have hval0 : ∀ t, 0 ≤ expC2Val ηPrime t := by
    intro t; induction t with
    | zero => simp [expC2Val]
    | succ t ih => exact add_nonneg (mul_nonneg
        (by dsimp only [ηPrime]; linarith [pow_le_one₀ hα0.le hα1.le (n := t + 1)]) ih) zero_le_one
  have hα8 : α ^ 8 = 1 / 4 := by
    have hsq : (α ^ 8) ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      rw [← pow_mul, expStepFactor_pow_eq_div (by decide) zero_lt_one]; norm_num
    nlinarith [pow_nonneg hα0.le 8]
  have htail_lb : ∀ k ≤ 8, 8 * (1 - (7 / 8 : ℝ) ^ k) ≤ expC2Val ηPrime (8 + k) := by
    intro k hk; induction k with
    | zero => simp [hval0 8]
    | succ k ih =>
      have hpow_le : α ^ (8 + k + 1) ≤ 1 / 4 := by
        linarith [pow_le_pow_of_le_one hα0.le hα1.le (m := 8) (n := 8 + k + 1) (by omega)]
      have h1_sub : 7 / 8 ≤ 1 - ηPrime (8 + k + 1) := by dsimp only [ηPrime]; linarith
      have step_eq : expC2Val ηPrime (8 + (k + 1)) =
          (1 - ηPrime (8 + k + 1)) * expC2Val ηPrime (8 + k) + 1 := by rw [Nat.add_assoc]; rfl
      have hk_pow : (7 / 8 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [step_eq, pow_succ]; nlinarith [ih (by omega), hval0 (8 + k)]
  have h16_gt : 4 < expC2Val ηPrime 16 := by
    linarith [htail_lb 8 le_rfl, show (7 / 8 : ℝ) ^ 8 < 1 / 2 by norm_num]
  have hc2_eq : c₂ = Real.exp (1 / 2) := by
    dsimp only [c₂]; congr 1; rw [div_one]
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 16)).ne']
  have hexp_lt : Real.exp (1 / 2) < 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  refine ⟨approxStep, hconv, hsmooth, (show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by norm_num) ▸ hsc,
    hmin, herr, ?_⟩
  simp only [hzSeq_eq, sub_zero, hns, abs_of_nonneg (hval0 16),
    Finset.expect_const Finset.univ_nonempty]
  rw [hσ0, hc2_eq]; simp only [norm_zero, mul_zero, Real.sqrt_zero, zero_add]; linarith

private def constVec9 (c : ℝ) : EuclideanSpace ℝ (Fin 9) := ∑ j : Fin 9, EuclideanSpace.single j c

private lemma constVec9_apply (c : ℝ) (j : Fin 9) : constVec9 c j = c := by simp [constVec9]

private def noSqrtTraj (M : ℕ) : ∀ t : ℕ, (Fin t → Fin 9) → EuclideanSpace ℝ (Fin 9)
  | 0, _ => 0
  | t + 1, ω => if t < M then constVec9 (((t + 1 : ℕ) : ℝ) / 4)
      else let zt := noSqrtTraj M t (Fin.init ω)
        zt - (1 / 18 : ℝ) • sepCoordGrad (fun _ u ↦ 9 * u) (ω (Fin.last t)) zt

private lemma sum_le_norm_add_pair_sqrt (v : EuclideanSpace ℝ (Fin 9)) (hv : ∀ j, 0 ≤ v j) :
    (∑ j : Fin 9, v j) ≤
      ‖v‖ + ∑ p : Fin 9 × Fin 9, if p.1 = p.2 then 0 else Real.sqrt (v p.1 * v p.2) := by
  let a : Fin 9 × Fin 9 → ℝ := fun p ↦ if p.1 = p.2 then 0 else Real.sqrt (v p.1 * v p.2)
  have ha0 : ∀ p, 0 ≤ a p := fun p ↦ by dsimp only [a]; split_ifs <;> positivity
  have hsum_sq : (∑ p, (a p) ^ 2) ≤ (∑ p, a p) ^ 2 := by
    rw [sq, Finset.sum_mul]; refine Finset.sum_le_sum fun p _ ↦ ?_; rw [Finset.mul_sum, sq]
    exact Finset.single_le_sum (fun q _ ↦ mul_nonneg (ha0 p) (ha0 q)) (Finset.mem_univ p)
  have hnorm_sq : ‖v‖ ^ 2 = ∑ p : Fin 9 × Fin 9, if p.1 = p.2 then v p.1 * v p.2 else 0 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [Finset.sum_ite_eq, Real.norm_eq_abs, sq]
  have htot_sq : (∑ j : Fin 9, v j) ^ 2 = ‖v‖ ^ 2 + ∑ p, (a p) ^ 2 := by
    rw [hnorm_sq, ← Finset.sum_add_distrib, sq, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_; dsimp only [a]
    by_cases h : j₁ = j₂; · subst h; simp
    · simp only [h, ite_false, zero_add, Real.sq_sqrt (mul_nonneg (hv j₁) (hv j₂))]
  have hS0 : 0 ≤ ∑ p, a p := Finset.sum_nonneg fun p _ ↦ ha0 p
  change (∑ j : Fin 9, v j) ≤ ‖v‖ + ∑ p, a p; nlinarith [norm_nonneg v]

/-- Genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 9)` (`n = 9`, `L = 9`, `μ = 1`,
`ZSet = Set.univ`, `z₁ = zStar = 0`, `σ^2 = 0`, `ε = 1`) with `0 < ηPrime t ≤ 1 / (2 * 9)`
refuting the printed un-square-rooted sum `2 * ε * ∑_{t=1}^T ∏_{i=t+1}^T (1 - μ * ηPrime i)`. -/
theorem sso_general_printed_no_sqrt_counterexample :
    let ℓCoord : Fin 9 → ℝ → ℝ := fun _ u ↦ (9 / 2) * u ^ 2
    let dℓCoord : Fin 9 → ℝ → ℝ := fun _ u ↦ 9 * u
    let ℓ := sepTargetLoss ℓCoord; let gradL := sepTargetGrad dℓCoord
    let ℓi := sepCoordLoss ℓCoord; let gradLi := sepCoordGrad dℓCoord
    ∃ (T : ℕ) (ηPrime : ℕ → ℝ)
      (approxStep : ∀ t : ℕ, (Fin t → Fin 9) → Fin 9 → EuclideanSpace ℝ (Fin 9)),
      1 ≤ T ∧ (∀ t ∈ Finset.Icc 1 T, 0 < ηPrime t ∧ ηPrime t ≤ 1 / (2 * 9)) ∧
      (∀ i : Fin 9, ConvexOn ℝ univ (ℓi i)) ∧
      (∀ i : Fin 9, HasLipschitzGrad 9 (ℓi i) (gradLi i)) ∧
      StrongConvexOn univ 1 ℓ ∧ IsMinOn ℓ univ 0 ∧
      (∀ t : ℕ, t < T → ∀ ω : Fin (t + 1) → Fin 9,
        projError (zSeq 0 approxStep (t + 1) ω)
          (zBarSeq univ gradLi ηPrime 0 approxStep t ω) ≤ 1) ∧
      Real.sqrt ((∏ i ∈ Finset.Icc 1 T, (1 - 1 * ηPrime i)) *
            ‖(0 : EuclideanSpace ℝ (Fin 9)) - 0‖ ^ 2 +
          2 * targetGradNoiseSq gradL gradLi 0 *
            ∑ t ∈ Finset.Icc 1 T, (∏ i ∈ Finset.Icc (t + 1) T, (1 - 1 * ηPrime i)) *
              (ηPrime t) ^ 2) +
        2 * 1 * (∑ t ∈ Finset.Icc 1 T, ∏ i ∈ Finset.Icc (t + 1) T, (1 - 1 * ηPrime i)) <
        𝔼 ω : Fin T → Fin 9, ‖zSeq 0 approxStep T ω - 0‖ := by
  intro ℓCoord dℓCoord ℓ gradL ℓi gradLi
  obtain ⟨K, hK_def⟩ : ∃ K : ℕ, K = 169 * 8 := ⟨169 * 8, rfl⟩
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (300 * (18 / 17 : ℝ) ^ K)
  let M : ℕ := max 1 M₀; have hM1 : 1 ≤ M := le_max_left 1 M₀
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM1)
  have hM_gt : 300 < (M : ℝ) * (17 / 18 : ℝ) ^ K := by
    have hm := mul_lt_mul_of_pos_right (hM₀.trans_le (Nat.cast_le.mpr (le_max_right 1 M₀)))
      (by positivity : (0 : ℝ) < (17 / 18) ^ K)
    rw [mul_assoc, ← mul_pow, (by norm_num : (18 / 17 : ℝ) * (17 / 18) = 1), one_pow, mul_one] at hm
    exact hm
  let T : ℕ := M + K
  let ηPrime : ℕ → ℝ := fun s ↦ if s ≤ M then 1 / (36 * (M : ℝ)) else 1 / 18
  let approxStep : ∀ t : ℕ, (Fin t → Fin 9) → Fin 9 → EuclideanSpace ℝ (Fin 9) :=
    fun t ω₀ i ↦ noSqrtTraj M (t + 1) (Fin.snoc ω₀ i)
  have hzSeq_eq : ∀ t ω, zSeq 0 approxStep t ω = noSqrtTraj M t ω := fun t ω ↦ by
    cases t with | zero => simp [noSqrtTraj] | succ t => simp [approxStep, Fin.snoc_init_self]
  have hphase1 : ∀ t ≤ M, ∀ ω, noSqrtTraj M t ω = constVec9 ((t : ℝ) / 4) := fun t ht ω ↦ by
    cases t with
    | zero => ext j; change (0 : EuclideanSpace ℝ (Fin 9)) j = _; simp [constVec9_apply]
    | succ t => dsimp only [noSqrtTraj]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
  have hη_all : ∀ s, 0 < ηPrime s ∧ ηPrime s ≤ 1 / (2 * 9) := fun s ↦ by
    dsimp only [ηPrime]; split_ifs
    · refine ⟨by positivity, (one_div_le_one_div (by positivity) (by positivity)).mpr ?_⟩
      linarith [show (1 : ℝ) ≤ M from Nat.one_le_cast.mpr hM1]
    · constructor <;> norm_num
  have herr : ∀ t : ℕ, t < T → ∀ ω : Fin (t + 1) → Fin 9,
      projError (zSeq 0 approxStep (t + 1) ω)
        (zBarSeq univ gradLi ηPrime 0 approxStep t ω) ≤ 1 := fun t _ ω ↦ by
    rw [projError_apply, zBarSeq_def,
      Optimization.convexProj_eq_self_of_mem convex_univ (mem_univ _), hzSeq_eq, hzSeq_eq]
    by_cases htM : t < M
    · have hηt : ηPrime (t + 1) = 1 / (36 * (M : ℝ)) :=
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : t + 1 ≤ M) h
      rw [hphase1 (t + 1) (by omega) ω, hphase1 t htM.le (Fin.init ω), hηt]
      set v := constVec9 (((t + 1 : ℕ) : ℝ) / 4) - (constVec9 ((t : ℝ) / 4) -
        (1 / (36 * (M : ℝ))) • gradLi (ω (Fin.last t)) (constVec9 ((t : ℝ) / 4)))
      have hcoord : ∀ j : Fin 9, ‖v j‖ ^ 2 ≤ (5 / 16 : ℝ) ^ 2 := fun j ↦ by
        have hvj :
            v j = 1 / 4 + if j = ω (Fin.last t) then (t : ℝ) / (16 * (M : ℝ)) else 0 := by
          dsimp only [v, gradLi, dℓCoord]; by_cases hji : j = ω (Fin.last t)
          · subst hji; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, constVec9_apply,
              sepCoordGrad_apply_same, Nat.cast_add, Nat.cast_one, ite_true]
            field_simp [hM_pos.ne']; ring
          · simp [hji, PiLp.sub_apply, PiLp.smul_apply, constVec9_apply,
              sepCoordGrad_apply_ne _ hji]; ring
        have hdiv : (t : ℝ) / (16 * (M : ℝ)) ≤ 1 / 16 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [show (t : ℝ) ≤ M from Nat.cast_le.mpr htM.le]
        rw [Real.norm_eq_abs, sq_abs, hvj]
        split_ifs <;> nlinarith [show 0 ≤ (t : ℝ) / (16 * (M : ℝ)) by positivity]
      have hnsq : ‖v‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact (Finset.sum_le_sum fun j _ ↦ hcoord j).trans (by norm_num)
      nlinarith [norm_nonneg v]
    · have hηt : ηPrime (t + 1) = 1 / 18 := ite_eq_right_iff.mpr fun h ↦ absurd (by omega) htM
      have hnx : noSqrtTraj M (t + 1) ω = noSqrtTraj M t (Fin.init ω) -
          (1 / 18 : ℝ) • gradLi (ω (Fin.last t)) (noSqrtTraj M t (Fin.init ω)) := by
        dsimp only [noSqrtTraj]; exact ite_eq_right_iff.mpr fun h ↦ absurd h htM
      rw [hnx, hηt, sub_self, norm_zero]; exact zero_le_one
  have hstep2 : ∀ k ω₀ i j, noSqrtTraj M (M + k + 1) (Fin.snoc ω₀ i) j =
      (if j = i then (1 / 2 : ℝ) else 1) * noSqrtTraj M (M + k) ω₀ j := fun k ω₀ i j ↦ by
    dsimp only [noSqrtTraj]; rw [ite_eq_right_iff.mpr (by omega), Fin.init_snoc, Fin.snoc_last]
    by_cases hji : j = i; · subst hji; simp [PiLp.sub_apply, PiLp.smul_apply]; ring
    · simp [hji, PiLp.sub_apply, PiLp.smul_apply, sepCoordGrad_apply_ne _ hji]
  have hnonneg : ∀ t ω j, 0 ≤ noSqrtTraj M t ω j := by
    intro t; induction t with
    | zero => intro _ _; simp [noSqrtTraj]
    | succ t ih =>
      intro ω j; dsimp only [noSqrtTraj]; split_ifs
      · rw [constVec9_apply]; positivity
      · by_cases hji : j = ω (Fin.last t)
        · rw [hji]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            sepCoordGrad_apply_same]; linarith [ih (Fin.init ω) (ω (Fin.last t))]
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sepCoordGrad_apply_ne _ hji,
            mul_zero, sub_zero]; exact ih (Fin.init ω) j
  have hmom1 : ∀ k j, (𝔼 ω : Fin (M + k) → Fin 9, noSqrtTraj M (M + k) ω j) =
      ((M : ℝ) / 4) * (17 / 18 : ℝ) ^ k := by
    intro k; induction k with
    | zero => intro j; simp [hphase1 M le_rfl, constVec9_apply]
    | succ k ih =>
      intro j; rw [← Nat.add_assoc, expect_snoc_witness]; simp_rw [hstep2]
      have hexp : (𝔼 i : Fin 9, if j = i then (1 / 2 : ℝ) else 1) = 17 / 18 := by
        rw [expect_univ_eq_inv_card_mul, Fintype.card_fin]
        simp_rw [show ∀ i : Fin 9, (if j = i then (1 / 2 : ℝ) else 1) =
          1 - if i = j then (1 / 2 : ℝ) else 0 from fun i ↦ by
            by_cases h : j = i; · simp [h]; norm_num
            · simp [h, Ne.symm h]]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]; norm_num
      simp_rw [← Finset.expect_mul, hexp, ← Finset.mul_expect, ih j, pow_succ]; ring
  have hmom2 : ∀ k {j₁ j₂ : Fin 9}, j₁ ≠ j₂ →
      (𝔼 ω : Fin (M + k) → Fin 9,
        Real.sqrt (noSqrtTraj M (M + k) ω j₁ * noSqrtTraj M (M + k) ω j₂)) ≤
        ((M : ℝ) / 4) * ((169 / 170 : ℝ) * (17 / 18)) ^ k := by
    intro k; induction k with
    | zero =>
      intro j₁ j₂ _; simp only [Nat.add_zero, pow_zero, mul_one]
      have h0 : ∀ ω : Fin M → Fin 9,
          Real.sqrt (noSqrtTraj M M ω j₁ * noSqrtTraj M M ω j₂) = (M : ℝ) / 4 := fun ω ↦ by
        simp only [hphase1 M le_rfl ω, constVec9_apply, ← sq]; exact Real.sqrt_sq (by positivity)
      simp [h0]
    | succ k ih =>
      intro j₁ j₂ hne; rw [← Nat.add_assoc, expect_snoc_witness]; simp_rw [hstep2]
      let g : Fin 9 → ℝ := fun i ↦ 1 - (if i = j₁ then 1 - Real.sqrt (1 / 2) else 0) -
        (if i = j₂ then 1 - Real.sqrt (1 / 2) else 0)
      have hfac : ∀ ω₀ i,
          Real.sqrt (((if j₁ = i then (1 / 2 : ℝ) else 1) * noSqrtTraj M (M + k) ω₀ j₁) *
            ((if j₂ = i then (1 / 2 : ℝ) else 1) * noSqrtTraj M (M + k) ω₀ j₂)) =
          g i * Real.sqrt (noSqrtTraj M (M + k) ω₀ j₁ * noSqrtTraj M (M + k) ω₀ j₂) := fun ω₀ i ↦ by
        rw [mul_mul_mul_comm, Real.sqrt_mul (mul_nonneg (by split_ifs <;> norm_num)
          (by split_ifs <;> norm_num))]; congr 1; dsimp only [g]
        by_cases h1 : i = j₁; · subst h1; simp [hne, Ne.symm hne]
        · by_cases h2 : i = j₂; · subst h2; simp [hne, Ne.symm hne]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
      simp_rw [hfac, ← Finset.expect_mul, ← Finset.mul_expect]
      have hg_ub : (𝔼 i : Fin 9, g i) ≤ (169 / 170 : ℝ) * (17 / 18) := by
        dsimp only [g]; rw [expect_univ_eq_inv_card_mul, Fintype.card_fin]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul]
        have hsq : (2 * Real.sqrt (1 / 2)) ^ 2 = 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have h29 : 2 * Real.sqrt (1 / 2) ≤ 29 / 20 := by nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)]
        norm_num1; linarith
      exact (mul_le_mul hg_ub (ih hne) (expect_univ_nonneg fun _ ↦ Real.sqrt_nonneg _)
        (by positivity)).trans_eq (by rw [pow_succ]; ring)
  have hpowK : (169 / 170 : ℝ) ^ K ≤ 1 / 256 := by
    have h169 : (2 : ℝ) ≤ (170 / 169 : ℝ) ^ 169 := by
      have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 169) 169; norm_num at h ⊢
    have hinv : (169 / 170 : ℝ) ^ 169 ≤ 1 / 2 := by
      have hprod : (169 / 170 : ℝ) ^ 169 * (170 / 169 : ℝ) ^ 169 = 1 := by rw [← mul_pow]; norm_num
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 169 / 170) 169]
    rw [hK_def, pow_mul]; exact (pow_le_pow_left₀ (by positivity) hinv 8).trans_eq (by norm_num)
  have hlhs_lb : (17 / 8 : ℝ) * ((M : ℝ) * (17 / 18 : ℝ) ^ K) ≤
      𝔼 ω : Fin T → Fin 9, ‖noSqrtTraj M T ω‖ := by
    have hexp_pt := expect_univ_le_expect_univ fun ω : Fin T → Fin 9 ↦
      sum_le_norm_add_pair_sqrt _ (hnonneg T ω)
    rw [Finset.expect_add_distrib] at hexp_pt
    have hsum1 : (𝔼 ω : Fin T → Fin 9, ∑ j : Fin 9, noSqrtTraj M T ω j) =
        (9 / 4 : ℝ) * ((M : ℝ) * (17 / 18 : ℝ) ^ K) := by
      rw [expect_univ_eq_inv_card_mul, Finset.sum_comm, Finset.mul_sum]; dsimp only [T]
      simp_rw [← expect_univ_eq_inv_card_mul, hmom1 K]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsum2 : (𝔼 ω : Fin T → Fin 9, ∑ p : Fin 9 × Fin 9,
          if p.1 = p.2 then 0 else Real.sqrt (noSqrtTraj M T ω p.1 * noSqrtTraj M T ω p.2)) ≤
        (81 / 1024 : ℝ) * ((M : ℝ) * (17 / 18 : ℝ) ^ K) := by
      rw [expect_univ_eq_inv_card_mul, Finset.sum_comm, Finset.mul_sum]
      simp_rw [← expect_univ_eq_inv_card_mul]
      refine (Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦
        (show _ ≤ ((M : ℝ) / 4) * ((1 / 256 : ℝ) * (17 / 18) ^ K) from ?_)).trans ?_
      · by_cases hp : p.1 = p.2
        · simp only [hp, ite_true, Finset.expect_const Finset.univ_nonempty]; positivity
        · simp only [hp, ite_false]; refine (hmom2 K hp).trans ?_; rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpowK (by positivity))
            (by positivity)
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]; push_cast; linarith
    linarith
  have hrhs_rec : ∀ k, (∑ t ∈ Finset.Icc 1 (M + k),
      ∏ i ∈ Finset.Icc (t + 1) (M + k), (1 - 1 * ηPrime i)) ≤ (M : ℝ) * (17 / 18 : ℝ) ^ k + 18 := by
    intro k; induction k with
    | zero =>
      simp only [Nat.add_zero, pow_zero, mul_one]
      have h1 : (∑ t ∈ Finset.Icc 1 M, ∏ i ∈ Finset.Icc (t + 1) M, (1 - 1 * ηPrime i)) ≤ M := by
        refine (Finset.sum_le_sum fun t _ ↦ (Finset.prod_le_prod₀
          (fun i _ ↦ by linarith [(hη_all i).2]) (fun i _ ↦ by linarith [(hη_all i).1])).trans_eq
          Finset.prod_const_one).trans_eq ?_
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      linarith
    | succ k ih =>
      set N := M + k; have hni : N + 1 ∉ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
      rw [← Nat.add_assoc, Icc_succ_right_eq_insert_witness (by omega), Finset.sum_insert hni,
        show Finset.Icc (N + 2) (N + 1) = ∅ by ext; simp, Finset.prod_empty]
      have hηN : 1 - 1 * ηPrime (N + 1) = (17 / 18 : ℝ) := by
        dsimp only [ηPrime]; rw [ite_eq_right_iff.mpr (by dsimp [N]; omega)]; norm_num
      have hs : (∑ t ∈ Finset.Icc 1 N, ∏ i ∈ Finset.Icc (t + 1) (N + 1), (1 - 1 * ηPrime i)) =
          (17 / 18 : ℝ) * ∑ t ∈ Finset.Icc 1 N, ∏ i ∈ Finset.Icc (t + 1) N, (1 - 1 * ηPrime i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
        have := (Finset.mem_Icc.mp ht).2; rw [Icc_succ_right_eq_insert_witness (by omega),
          Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), hηN]
      rw [hs, pow_succ]; linarith
  have hrhs_ub := hrhs_rec K
  obtain ⟨hconv, hsmooth, hsc, hmin, hσ0⟩ := quad_sep_setup (n := 9) (L := 9) (by norm_num)
  refine ⟨T, ηPrime, approxStep, by dsimp [T]; omega, fun t _ ↦ hη_all t, hconv, hsmooth,
    (show (9 : ℝ) / ((9 : ℕ) : ℝ) = 1 by norm_num) ▸ hsc, hmin, herr, ?_⟩
  dsimp only [gradL, gradLi]; rw [hσ0]
  simp only [hzSeq_eq, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_mul, add_zero, Real.sqrt_zero, zero_add, mul_one]; linarith

/-- Intended-domain instantiation of `sso_constant_stepsize_bound` on a 2-sample strongly convex
linear model (`Θ = ℝ`, `Z = EuclideanSpace ℝ (Fin 2)`, `n = 2`, `L = 1`, `μ = 1 / 2`, `κ = 2`)
driven by `ssoAlg1TargetSeq` (`m = 1` inner GD step on `stochTargetSurrogate`) with `σ^2 = 1 / 2`
and strictly positive bounded projection error `ε = 1 / 2`. -/
theorem twoSampleConstantStep_witness :
    let f : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun θ ↦ θ • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
    let ZSet : Set (EuclideanSpace ℝ (Fin 2)) := Set.range f
    let ℓCoord : Fin 2 → ℝ → ℝ := fun i u ↦ (1 / 2) * (u - if i = 0 then 1 else -1) ^ 2
    let dℓCoord : Fin 2 → ℝ → ℝ := fun i u ↦ u - if i = 0 then 1 else -1
    let ℓ := sepTargetLoss ℓCoord; let gradL := sepTargetGrad dℓCoord
    let ℓi := sepCoordLoss ℓCoord; let gradLi := sepCoordGrad dℓCoord
    let gradSurr : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ → ℝ :=
      fun η zt i θ ↦ dℓCoord i (zt i) + (1 / η) * (θ - zt i)
    let zTraj := ssoAlg1TargetSeq f gradSurr (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 8) (fun _ ↦ 1) (1 / 2)
    IsClosed ZSet ∧ Convex ℝ ZSet ∧ (∀ i : Fin 2, ConvexOn ℝ univ (ℓi i)) ∧
      (∀ i : Fin 2, HasLipschitzGrad 1 (ℓi i) (gradLi i)) ∧ StrongConvexOn univ (1 / 2) ℓ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ ZSet ∧ IsMinOn ℓ ZSet 0 ∧
      targetGradNoiseSq gradL gradLi 0 = 1 / 2 ∧
      (∀ η zt i θ, HasFDerivAt (stochTargetSurrogate ℓCoord dℓCoord f η zt i)
        (innerSL ℝ (gradSurr η zt i θ)) θ) ∧
      ∃ approxStep : ∀ t : ℕ, (Fin t → Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2),
        (∀ t ω, zTraj t ω = zSeq (f (1 / 2)) approxStep t ω) ∧
        (∀ ω : Fin 1 → Fin 2, 0 < projError (zSeq (f (1 / 2)) approxStep 1 ω)
          (zBarSeq ZSet gradLi (fun _ ↦ 1 / (2 * 1)) (f (1 / 2)) approxStep 0 ω)) ∧
        (∀ T : ℕ, (𝔼 ω : Fin T → Fin 2, ‖zTraj T ω - 0‖) ≤
          ‖f (1 / 2) - 0‖ * (1 - 1 / (2 * (1 / (1 / 2 : ℝ)))) ^ ((T : ℝ) / 2) +
            Real.sqrt (targetGradNoiseSq gradL gradLi 0) / Real.sqrt ((1 / 2) * 1) +
            2 * (1 / 2) / (1 - Real.sqrt (1 - 1 / (2 * (1 / (1 / 2 : ℝ)))))) := by
  intro f ZSet ℓCoord dℓCoord ℓ gradL ℓi gradLi gradSurr zTraj
  have hf_ap : ∀ θ (j : Fin 2), f θ j = θ := fun θ j ↦ by fin_cases j <;> simp [f]
  have hf_sub : ∀ a b : ℝ, f a - f b = f (a - b) := fun a b ↦ by ext j; simp [hf_ap]
  have hf_nsq : ∀ a : ℝ, ‖f a‖ ^ 2 = 2 * a ^ 2 := fun a ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hf_ap, hf_ap, Real.norm_eq_abs, sq_abs]; ring
  have hZ_eq : ZSet = {z : EuclideanSpace ℝ (Fin 2) | z 0 = z 1} := by
    ext z; simp only [ZSet, mem_range, mem_ofPred_eq]
    refine ⟨fun ⟨θ, hθ⟩ ↦ by rw [← hθ, hf_ap, hf_ap], fun hz ↦ ⟨z 0, ?_⟩⟩
    ext j; fin_cases j <;> simp [f, hz]
  have hZcl : IsClosed ZSet := hZ_eq ▸ isClosed_eq
    (EuclideanSpace.proj 0).continuous (EuclideanSpace.proj 1).continuous
  have hZconv : Convex ℝ ZSet := by
    rw [hZ_eq]; intro x hx y hy a b _ _ _
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢; rw [hx, hy]
  have hconv : ∀ i : Fin 2, ConvexOn ℝ univ (ℓi i) := fun i ↦
    convexOn_sepCoordLoss ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      dsimp only [ℓCoord]; simp only [smul_eq_mul]; have hb1 : b = 1 - a := by linarith
      have hid : a * (1 / 2 * (x - if i = 0 then 1 else -1) ^ 2) +
          b * (1 / 2 * (y - if i = 0 then 1 else -1) ^ 2) -
          1 / 2 * (a * x + b * y - if i = 0 then 1 else -1) ^ 2 =
          1 / 2 * (a * b * (x - y) ^ 2) := by rw [hb1]; ring
      have hpos : 0 ≤ 1 / 2 * (a * b * (x - y) ^ 2) := by positivity
      linarith⟩
  have hsmooth : ∀ i : Fin 2, HasLipschitzGrad 1 (ℓi i) (gradLi i) := fun i ↦
    hasLipschitzGrad_sepCoordLoss ⟨zero_le_one, fun u ↦ by
      simpa [ℓCoord, dℓCoord] using hasFDerivAt_quad1d 0 0 (if i = 0 then 1 else -1) 1 u,
      fun x y ↦ by dsimp only [dℓCoord]; simp only [Real.norm_eq_abs, one_mul]; ring_nf; rfl⟩
  have hℓ_ev : ∀ z : EuclideanSpace ℝ (Fin 2), ℓ z = (1 / 4) * ((z 0 - 1) ^ 2 + (z 1 + 1) ^ 2) :=
    fun z ↦ by dsimp only [ℓ]; rw [sepTargetLoss_def, expect_univ_eq_inv_card_mul, Fintype.card_fin,
      Fin.sum_univ_two]; dsimp only [ℓCoord]; norm_num; ring
  have hsc : StrongConvexOn univ (1 / 2) ℓ := ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
    have hb1 : b = 1 - a := by linarith
    simp only [hℓ_ev, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    exact le_of_eq (by rw [hb1]; ring)⟩
  have hz0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ZSet := ⟨0, by ext j; simp [f]⟩
  have hmin : IsMinOn ℓ ZSet 0 := fun z ⟨θ, hθ⟩ ↦ by
    rw [← hθ]; change ℓ 0 ≤ ℓ (f θ); rw [hℓ_ev, hℓ_ev, hf_ap, hf_ap]
    simp only [PiLp.zero_apply]; nlinarith [sq_nonneg θ]
  have hσ : targetGradNoiseSq gradL gradLi 0 = 1 / 2 := by
    dsimp only [gradL, gradLi]
    rw [targetGradNoiseSq_def, expect_univ_eq_inv_card_mul, Fintype.card_fin, Fin.sum_univ_two]
    have hg0 : ∀ i : Fin 2, ‖sepTargetGrad dℓCoord 0 - sepCoordGrad dℓCoord i 0‖ ^ 2 = 1 / 2 := by
      intro i; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sepTargetGrad_def, Fin.sum_univ_two]
      fin_cases i <;> simp [dℓCoord, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        sepCoordGrad_apply_same, sepCoordGrad_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        sepCoordGrad_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)] <;> norm_num
    rw [hg0 0, hg0 1]; norm_num
  have hsurr : ∀ η zt i θ, HasFDerivAt (stochTargetSurrogate ℓCoord dℓCoord f η zt i)
      (innerSL ℝ (gradSurr η zt i θ)) θ := fun η zt i θ ↦ by
    rw [show stochTargetSurrogate ℓCoord dℓCoord f η zt i = fun r : ℝ ↦
      ℓCoord i (zt i) + dℓCoord i (zt i) * (r - zt i) + ((1 / η) / 2) * (r - zt i) ^ 2 by
      ext r; rw [stochTargetSurrogate_def, hf_ap]; ring]
    exact hasFDerivAt_quad1d (ℓCoord i (zt i)) (dℓCoord i (zt i)) (zt i) (1 / η) θ
  have hproj : ∀ w : EuclideanSpace ℝ (Fin 2),
      Optimization.convexProj ZSet w = f ((w 0 + w 1) / 2) := fun w ↦ by
    obtain ⟨c, hc⟩ := Optimization.convexProj_mem ⟨0, hz0⟩ hZcl hZconv w
    have hpyth := Optimization.norm_convexProj_sub_sq_add_norm_sq_le ⟨0, hz0⟩ hZcl hZconv w
      ⟨(w 0 + w 1) / 2, rfl⟩
    rw [norm_sub_rev _ w, ← hc] at hpyth
    have hcmp : ‖w - f ((w 0 + w 1) / 2)‖ ^ 2 ≤ ‖w - f c‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, hf_ap, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (c - (w 0 + w 1) / 2)]
    have hsq : ‖f c - f ((w 0 + w 1) / 2)‖ ^ 2 ≤ 0 := by linarith
    exact hc ▸ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  let θSeq := ssoAlg1ParamSeq f gradSurr (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 8) (fun _ ↦ 1) (1 / 2)
  let approxStep : ∀ t : ℕ, (Fin t → Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun s ω₀ i ↦
    f (innerGDLoop (gradSurr (1 / 4) (f (θSeq s ω₀)) i) (1 / 8) 1 (θSeq s ω₀))
  have hzTraj_eq : ∀ t ω, zTraj t ω = zSeq (f (1 / 2)) approxStep t ω :=
    ssoAlg1TargetSeq_eq_zSeq f gradSurr (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 8) (fun _ ↦ 1) (1 / 2)
  have hθ_step : ∀ s ω₀ i, innerGDLoop (gradSurr (1 / 4) (f (θSeq s ω₀)) i) (1 / 8) 1 (θSeq s ω₀) =
      (7 / 8) * θSeq s ω₀ + (1 / 8) * (if i = 0 then (1 : ℝ) else -1) := fun s ω₀ i ↦ by
    rw [innerGDLoop_one]; dsimp only [gradSurr, dℓCoord]; rw [hf_ap]; ring
  have hθ_bd : ∀ t ω, -1 ≤ θSeq t ω ∧ θSeq t ω ≤ 1 := by
    intro t; induction t with
    | zero => intro _; dsimp only [θSeq]; rw [ssoAlg1ParamSeq_zero]; constructor <;> norm_num
    | succ t ih =>
      intro ω; dsimp only [θSeq]; rw [ssoAlg1ParamSeq_succ, hθ_step]
      obtain ⟨h1, h2⟩ := ih (Fin.init ω)
      by_cases hi : ω (Fin.last t) = 0 <;> simp only [hi, ite_true, ite_false] <;>
        constructor <;> linarith
  have hzBar_eq : ∀ t ω, zBarSeq ZSet gradLi (fun _ ↦ 1 / (2 * 1)) (f (1 / 2)) approxStep t ω =
      f ((3 / 4) * θSeq t (Fin.init ω) + (1 / 4) * (if ω (Fin.last t) = 0 then (1 : ℝ) else -1)) :=
    fun t ω ↦ by
      rw [zBarSeq_def, ← hzTraj_eq t (Fin.init ω), hproj]; congr 1
      dsimp only [zTraj, θSeq, gradLi, dℓCoord]; rw [ssoAlg1TargetSeq_def]
      rcases Fin.exists_fin_two.mp ⟨ω (Fin.last t), rfl⟩ with h0 | h1
      · rw [h0]; simp [hf_ap, sepCoordGrad_apply_same,
          sepCoordGrad_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]; ring
      · rw [h1]; simp [hf_ap, sepCoordGrad_apply_same,
          sepCoordGrad_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]; ring
  have herr_pos : ∀ ω : Fin 1 → Fin 2, 0 < projError (zSeq (f (1 / 2)) approxStep 1 ω)
      (zBarSeq ZSet gradLi (fun _ ↦ 1 / (2 * 1)) (f (1 / 2)) approxStep 0 ω) := fun ω ↦ by
    rw [projError_apply, hzBar_eq 0 ω, zSeq_succ]; dsimp only [approxStep]; rw [hθ_step, hf_sub]
    have hθ0 : θSeq 0 (Fin.init ω) = 1 / 2 := ssoAlg1ParamSeq_zero _ _ _ _ _ _ _
    have hpos_sq : 0 < ‖f ((7 / 8 : ℝ) * (1 / 2) + (1 / 8) * (if ω 0 = 0 then 1 else -1) -
        ((3 / 4) * (1 / 2) + (1 / 4) * (if ω 0 = 0 then 1 else -1)))‖ ^ 2 := by
      rw [hf_nsq]; by_cases hi : ω 0 = 0 <;> simp only [hi, ite_true, ite_false] <;> norm_num
    rw [hθ0, show Fin.last 0 = (0 : Fin 1) from rfl]
    exact norm_pos_iff.mpr fun h0 ↦ by rw [h0] at hpos_sq; norm_num at hpos_sq
  have herr_le : ∀ t ω, projError (zSeq (f (1 / 2)) approxStep (t + 1) ω)
      (zBarSeq ZSet gradLi (fun _ ↦ 1 / (2 * 1)) (f (1 / 2)) approxStep t ω) ≤ 1 / 2 := fun t ω ↦ by
    rw [projError_apply, hzBar_eq t ω, zSeq_succ]; dsimp only [approxStep]; rw [hθ_step, hf_sub]
    set δ := (7 / 8 : ℝ) * θSeq t (Fin.init ω) + (1 / 8) * (if ω (Fin.last t) = 0 then 1 else -1) -
      ((3 / 4) * θSeq t (Fin.init ω) + (1 / 4) * (if ω (Fin.last t) = 0 then 1 else -1))
    obtain ⟨h1, h2⟩ := hθ_bd t (Fin.init ω)
    have hδ : -1 / 4 ≤ δ ∧ δ ≤ 1 / 4 := by
      dsimp only [δ]; by_cases hi : ω (Fin.last t) = 0 <;> simp only [hi, ite_true, ite_false] <;>
        constructor <;> linarith
    have hsq : ‖f δ‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [hf_nsq]; nlinarith
    nlinarith [norm_nonneg (f δ)]
  refine ⟨hZcl, hZconv, hconv, hsmooth, hsc, hz0, hmin, hσ, hsurr, approxStep, hzTraj_eq,
    herr_pos, fun T ↦ ?_⟩
  simp_rw [hzTraj_eq T]
  exact sso_constant_stepsize_bound (ℓ := ℓ) (gradL := gradL) hZcl hZconv
    (fun z ↦ by dsimp only [ℓ, ℓi]; simp_rw [sepCoordLoss_apply]; exact sepTargetLoss_def _ z)
    (fun z ↦ sepTargetGrad_def dℓCoord z) zero_lt_one (by norm_num) hconv hsmooth hsc hz0 hmin
    (f (1 / 2)) approxStep T (by norm_num) (fun t _ ω ↦ herr_le t ω)

end Papers.arxiv_2302_02607
