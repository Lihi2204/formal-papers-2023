module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuting Fang, Stuart T. Johnston, Matt
   Faria, Xinyu Huang, Andrew W. Eckford, Jamie Evans, "Molecular Communication for Quorum
   Sensing Inspired Cooperative Drug Delivery", arXiv:2303.08015 (v1),
   https://arxiv.org/abs/2303.08015. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08015.ActivationProbability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smoothness and Measurability of Expected Quorum-Sensing Activation Probability

Formalization under standard Lean axioms of the radial smoothness (`ContDiffOn ℝ ⊤` on
`(-∞, 0)`) of the Laplace functional `aggObsLaplace` and the Borel measurability of
`expectedActivationProb` as a function of the receiver center `x_i : EuclideanSpace ℝ (Fin 3)`,
supporting the spatial integration in Theorem 4 of Fang et al. (`arXiv:2303.08015v1`).

## Main declarations

* `Papers.arxiv_2303_08015.measurable_expectedActivationProb`: Borel measurability of
  `x_i ↦ expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x_i` on `EuclideanSpace ℝ (Fin 3)`,
  proved via dominated differentiation under the 3D spherical integral sign and radial reduction.

## Source correspondence

* `QS_drugDelivery_Final_arXiv.tex` (Section IV & Appendix D,
  Eqs. (7)–(8) and (D.1)): provides measurability of the expected activation probability in
  Theorem 4 for Bochner integration over the 3D B-NM ball `Metric.ball 0 R₁`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2303_08015

private def aggObsIntegralNorm (R₀ R₁ q_QS D_QS k_QS u ρ : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R₁, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..Real.pi,
    (1 - Real.exp (ρ * (Real.exp (-Real.sqrt (k_QS / D_QS) *
      sphericalDist3D u r φ θ) * q_QS * R₀ ^ 3 /
      (3 * D_QS * sphericalDist3D u r φ θ)))) *
    (r ^ 2 * Real.sin φ)

private def aggObsLaplaceNorm (R₀ R₁ lam q_QS D_QS k_QS u s : ℝ) : ℝ :=
  Real.exp (-s * passiveSelfResponse R₀ q_QS D_QS k_QS -
    effectiveDensity lam R₁ * aggObsIntegralNorm R₀ R₁ q_QS D_QS k_QS u (-s))

private lemma aggObsLaplace_eq_norm (R₀ R₁ lam q_QS D_QS k_QS : ℝ)
    (x_i : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    aggObsLaplace R₀ R₁ lam q_QS D_QS k_QS x_i s =
      aggObsLaplaceNorm R₀ R₁ lam q_QS D_QS k_QS ‖x_i‖ s := by
  simp [aggObsLaplace_def, aggObsLaplaceNorm, aggObsIntegralNorm]

private lemma hasDerivAt_intervalIntegral_of_dominated_loc_of_deriv_le
    {a b ρ₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 ρ₀)
    {F F' : ℝ → ℝ → ℝ} {C : ℝ}
    (hF_meas : ∀ᶠ ρ in 𝓝 ρ₀, AEStronglyMeasurable (F ρ) (volume.restrict (Set.uIoc a b)))
    (hF_int : IntegrableOn (F ρ₀) (Set.uIoc a b) volume)
    (hF'_meas : AEStronglyMeasurable (F' ρ₀) (volume.restrict (Set.uIoc a b)))
    (h_bound : ∀ ρ ∈ s, ∀ x ∈ Set.uIoc a b, ‖F' ρ x‖ ≤ C)
    (h_diff : ∀ ρ ∈ s, ∀ x ∈ Set.uIoc a b, HasDerivAt (F · x) (F' ρ x) ρ) :
    IntegrableOn (F' ρ₀) (Set.uIoc a b) volume ∧
      HasDerivAt (fun ρ ↦ ∫ x in a..b, F ρ x) (∫ x in a..b, F' ρ₀ x) ρ₀ := by
  have hsub1 : Set.Ioc a b ⊆ Set.uIoc a b := Set.Ioc_subset_uIoc
  have hsub2 : Set.Ioc b a ⊆ Set.uIoc a b := Set.Ioc_subset_uIoc'
  have hvol_ne : ∀ u v : ℝ, volume (Set.Ioc u v) ≠ ⊤ := fun u v ↦ by simp [Real.volume_Ioc]
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (hF_meas.mono fun ρ hρ ↦ hρ.mono_set hsub1) (hF_int.mono_set hsub1)
    (hF'_meas.mono_set hsub1)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ρ hρ ↦ h_bound ρ hρ x (hsub1 hx))
    (integrableOn_const (hvol_ne a b))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ρ hρ ↦ h_diff ρ hρ x (hsub1 hx))
  have h2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (hF_meas.mono fun ρ hρ ↦ hρ.mono_set hsub2) (hF_int.mono_set hsub2)
    (hF'_meas.mono_set hsub2)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ρ hρ ↦ h_bound ρ hρ x (hsub2 hx))
    (integrableOn_const (hvol_ne b a))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ρ hρ ↦ h_diff ρ hρ x (hsub2 hx))
  refine ⟨?_, ?_⟩
  · change Integrable (F' ρ₀) (volume.restrict (Set.Ioc (min a b) (max a b)))
    rw [← Set.Ioc_union_Ioc_symm, Measure.restrict_union'
      (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.1, hx2.2]) measurableSet_Ioc]
    exact h1.1.add_measure h2.1
  · rcases le_total a b with hab | hba
    · simp_rw [intervalIntegral.integral_of_le hab]; exact h1.2
    · simp_rw [intervalIntegral.integral_of_ge hba]; exact h2.2.neg

private lemma stronglyMeasurable_intervalIntegral_prod_right {α : Type*} [MeasurableSpace α]
    {f : α → ℝ → ℝ} (hf : StronglyMeasurable (Function.uncurry f)) (a b : ℝ) :
    StronglyMeasurable fun x ↦ ∫ y in a..b, f x y := by
  have h1 : StronglyMeasurable fun x ↦ ∫ y in Set.Ioc a b, f x y := hf.integral_prod_right
  have h2 : StronglyMeasurable fun x ↦ ∫ y in Set.Ioc b a, f x y := hf.integral_prod_right
  rcases le_total a b with hab | hba
  · simp_rw [intervalIntegral.integral_of_le hab]; exact h1
  · simp_rw [intervalIntegral.integral_of_ge hba]; exact h2.neg

private lemma measurable_aggObsLaplaceNorm (R₀ R₁ lam q_QS D_QS k_QS : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ aggObsLaplaceNorm R₀ R₁ lam q_QS D_QS k_QS p.1 p.2 := by
  let F : (((ℝ × ℝ) × ℝ) × ℝ) → ℝ → ℝ := fun q φ ↦
    (1 - Real.exp (-q.1.1.2 * (Real.exp (-Real.sqrt (k_QS / D_QS) *
      sphericalDist3D q.1.1.1 q.1.2 φ q.2) * q_QS * R₀ ^ 3 /
      (3 * D_QS * sphericalDist3D q.1.1.1 q.1.2 φ q.2)))) * (q.1.2 ^ 2 * Real.sin φ)
  have hF : StronglyMeasurable (Function.uncurry F) :=
    (by fun_prop : Measurable (Function.uncurry F)).stronglyMeasurable
  have hG : StronglyMeasurable (Function.uncurry fun q θ ↦ ∫ φ in (0 : ℝ)..Real.pi, F (q, θ) φ) :=
    stronglyMeasurable_intervalIntegral_prod_right hF 0 Real.pi
  have hH : StronglyMeasurable
      (Function.uncurry fun p r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ φ in (0 : ℝ)..Real.pi, F ((p, r), θ) φ) :=
    stronglyMeasurable_intervalIntegral_prod_right hG 0 (2 * Real.pi)
  have hr := (stronglyMeasurable_intervalIntegral_prod_right hH 0 R₁).measurable
  have heq : (fun p : ℝ × ℝ ↦ aggObsLaplaceNorm R₀ R₁ lam q_QS D_QS k_QS p.1 p.2) =
      fun p : ℝ × ℝ ↦ Real.exp (-p.2 * passiveSelfResponse R₀ q_QS D_QS k_QS -
        effectiveDensity lam R₁ * ∫ r in (0 : ℝ)..R₁,
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..Real.pi, F ((p, r), θ) φ) := by
    ext ⟨u, s⟩; simp only [aggObsLaplaceNorm, aggObsIntegralNorm, F]
  rw [heq]
  exact ((measurable_snd.neg.mul measurable_const).sub (measurable_const.mul hr)).exp

private lemma iteratedDeriv_one_sub_exp_mul (A ρ : ℝ) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ ↦ 1 - Real.exp (x * A)) ρ =
      Nat.rec (1 - Real.exp (ρ * A)) (fun m _ ↦ -(A ^ (m + 1) * Real.exp (ρ * A))) n := by
  induction n generalizing ρ with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun x : ℝ ↦ 1 - Real.exp (x * A)) =
        fun x : ℝ ↦ Nat.rec (1 - Real.exp (x * A))
          (fun m _ ↦ -(A ^ (m + 1) * Real.exp (x * A))) n := by ext x; exact ih x
    rw [heq]
    cases n with
    | zero =>
      exact (((hasDerivAt_const ρ (1 : ℝ)).sub
        (((hasDerivAt_id' ρ).mul_const A).exp)).congr_deriv (by ring)).deriv
    | succ m =>
      exact (((((hasDerivAt_id' ρ).mul_const A).exp.const_mul (A ^ (m + 1))).neg).congr_deriv
        (by ring)).deriv

private lemma hasDerivAt_iteratedDeriv_one_sub_exp_mul (A ρ : ℝ) (n : ℕ) :
    HasDerivAt (fun x : ℝ ↦ iteratedDeriv n (fun y : ℝ ↦ 1 - Real.exp (y * A)) x)
      (iteratedDeriv (n + 1) (fun y : ℝ ↦ 1 - Real.exp (y * A)) ρ) ρ := by
  have hc : ContDiff ℝ ⊤ (fun y : ℝ ↦ 1 - Real.exp (y * A)) := by fun_prop
  have hd := ((hc.differentiable_iteratedDeriv n (by simp)).differentiableAt (x := ρ)).hasDerivAt
  rwa [iteratedDeriv_succ]

private lemma pow_mul_exp_neg_le {u δ : ℝ} (hu : 0 ≤ u) (hδ : 0 < δ) (n : ℕ) :
    u ^ n * Real.exp (-δ * u) ≤ (n.factorial : ℝ) / δ ^ n := by
  have hpow := Real.pow_div_factorial_le_exp (δ * u) (mul_nonneg hδ.le hu) n
  have hexp_pos : 0 < Real.exp (δ * u) := Real.exp_pos _
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hδn_pos : 0 < δ ^ n := pow_pos hδ n
  rw [show -δ * u = -(δ * u) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ hexp_pos hδn_pos]
  rw [mul_pow, div_le_iff₀ hfac_pos] at hpow
  nlinarith

private lemma norm_iteratedDeriv_one_sub_exp_mul_le {A ρ δ : ℝ}
    (hA : 0 ≤ A) (hρ : ρ ≤ -δ) (hδ : 0 < δ) (n : ℕ) :
    ‖iteratedDeriv n (fun x : ℝ ↦ 1 - Real.exp (x * A)) ρ‖ ≤
      max 1 ((n.factorial : ℝ) / δ ^ n) := by
  rw [iteratedDeriv_one_sub_exp_mul]
  cases n with
  | zero =>
    change ‖1 - Real.exp (ρ * A)‖ ≤ _
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
    exact le_trans (sub_le_self 1 (Real.exp_pos _).le) (le_max_left _ _)
  | succ m =>
    change ‖-(A ^ (m + 1) * Real.exp (ρ * A))‖ ≤ _
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hA _) (Real.exp_pos _).le)]
    exact ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ hA))
      (pow_nonneg hA _)).trans (pow_mul_exp_neg_le hA hδ (m + 1))).trans (le_max_right _ _)

private lemma r_sq_le_of_mem_uIoc {R₁ r : ℝ} (hr : r ∈ Set.uIoc 0 R₁) :
    r ^ 2 ≤ (max 0 |R₁|) ^ 2 := by
  set Rmax : ℝ := max 0 |R₁|
  have habs : |r| ≤ Rmax := by
    rcases le_total 0 R₁ with hpos | hneg
    · rw [Set.uIoc_of_le hpos] at hr
      exact abs_le.mpr ⟨by linarith [hr.1, le_max_left 0 |R₁|],
        hr.2.trans ((abs_of_nonneg hpos) ▸ le_max_right 0 |R₁|)⟩
    · rw [Set.uIoc_of_ge hneg] at hr
      exact abs_le.mpr ⟨by linarith [hr.1, abs_of_nonpos hneg, le_max_right 0 |R₁|],
        hr.2.trans (le_max_left 0 |R₁|)⟩
  have h1 : |r| ^ 2 ≤ Rmax ^ 2 := by nlinarith [abs_nonneg r]
  rwa [sq_abs] at h1

private lemma iteratedDerivWithin_eq_iteratedDeriv_Iio (f : ℝ → ℝ) (m : ℕ) :
    Set.EqOn (iteratedDerivWithin m f (Set.Iio 0)) (iteratedDeriv m f) (Set.Iio 0) := by
  induction m with
  | zero => intro ρ _; simp
  | succ m ihm =>
    intro ρ (hρ : ρ ∈ Set.Iio (0 : ℝ))
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ,
      derivWithin_congr (fun x hx ↦ ihm hx) (ihm hρ), derivWithin_of_isOpen isOpen_Iio hρ]

private lemma contDiffOn_aggObsIntegralNorm_of_local_bound
    {R₀ R₁ q_QS D_QS k_QS u : ℝ}
    (h_local : ∀ ρ₀ < 0, ∃ s ∈ 𝓝 ρ₀, IsOpen s ∧ ∀ n : ℕ, ∃ K : ℝ,
      ∀ ρ ∈ s, ∀ r ∈ Set.uIoc 0 R₁, ∀ θ ∈ Set.uIoc 0 (2 * Real.pi),
        ∀ φ ∈ Set.uIoc 0 Real.pi,
        ‖iteratedDeriv n (fun x : ℝ ↦ 1 - Real.exp (x *
          (Real.exp (-Real.sqrt (k_QS / D_QS) * sphericalDist3D u r φ θ) *
            q_QS * R₀ ^ 3 / (3 * D_QS * sphericalDist3D u r φ θ)))) ρ‖ ≤ K) :
    ContDiffOn ℝ (⊤ : ℕ∞) (aggObsIntegralNorm R₀ R₁ q_QS D_QS k_QS u) (Set.Iio 0) := by
  let A : ℝ → ℝ → ℝ → ℝ := fun r φ θ ↦
    Real.exp (-Real.sqrt (k_QS / D_QS) * sphericalDist3D u r φ θ) * q_QS * R₀ ^ 3 /
      (3 * D_QS * sphericalDist3D u r φ θ)
  let φ_fn : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ := fun n ρ r θ φ ↦
    iteratedDeriv n (fun x : ℝ ↦ 1 - Real.exp (x * A r φ θ)) ρ * (r ^ 2 * Real.sin φ)
  let θ_fn : ℕ → ℝ → ℝ → ℝ → ℝ := fun n ρ r θ ↦ ∫ φ in (0 : ℝ)..Real.pi, φ_fn n ρ r θ φ
  let r_fn : ℕ → ℝ → ℝ → ℝ := fun n ρ r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), θ_fn n ρ r θ
  let J : ℕ → ℝ → ℝ := fun n ρ ↦ ∫ r in (0 : ℝ)..R₁, r_fn n ρ r
  have hφ_meas : ∀ n ρ r θ, Measurable (φ_fn n ρ r θ) := fun n ρ r θ ↦ by
    cases n <;> simp only [φ_fn, iteratedDeriv_one_sub_exp_mul, Nat.rec_zero] <;> fun_prop
  have hθ_meas : ∀ n ρ r, Measurable (θ_fn n ρ r) := fun n ρ r ↦ by
    let F : ℝ → ℝ → ℝ := fun θ φ ↦ φ_fn n ρ r θ φ
    have hm : Measurable (Function.uncurry F) := by
      cases n <;> simp only [F, φ_fn, iteratedDeriv_one_sub_exp_mul, Nat.rec_zero] <;> fun_prop
    exact (stronglyMeasurable_intervalIntegral_prod_right
      hm.stronglyMeasurable 0 Real.pi).measurable
  have hr_meas : ∀ n ρ, Measurable (r_fn n ρ) := fun n ρ ↦ by
    let F : (ℝ × ℝ) → ℝ → ℝ := fun p φ ↦ φ_fn n ρ p.1 p.2 φ
    have hm : Measurable (Function.uncurry F) := by
      cases n <;> simp only [F, φ_fn, iteratedDeriv_one_sub_exp_mul, Nat.rec_zero] <;> fun_prop
    have h1 := stronglyMeasurable_intervalIntegral_prod_right hm.stronglyMeasurable 0 Real.pi
    exact (stronglyMeasurable_intervalIntegral_prod_right h1 0 (2 * Real.pi)).measurable
  let Rmax : ℝ := max 0 |R₁|
  have hvol_lt : ∀ a b : ℝ, volume (Set.uIoc a b) < ⊤ := fun a b ↦ by
    rw [Set.uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hJ_deriv : ∀ (n : ℕ) {ρ₀ : ℝ}, ρ₀ < 0 → HasDerivAt (J n) (J (n + 1) ρ₀) ρ₀ := by
    intro n ρ₀ hρ₀
    obtain ⟨s, hs, hs_open, hK⟩ := h_local ρ₀ hρ₀
    obtain ⟨Kn, hKn⟩ := hK n
    obtain ⟨Kn1, hKn1⟩ := hK (n + 1)
    have hφ_bd : ∀ (m : ℕ) (Km : ℝ),
        (∀ ρ ∈ s, ∀ r ∈ Set.uIoc 0 R₁, ∀ θ ∈ Set.uIoc 0 (2 * Real.pi),
          ∀ φ ∈ Set.uIoc 0 Real.pi,
          ‖iteratedDeriv m (fun x : ℝ ↦ 1 - Real.exp (x * A r φ θ)) ρ‖ ≤ Km) →
        ∀ ρ ∈ s, ∀ r ∈ Set.uIoc 0 R₁, ∀ θ ∈ Set.uIoc 0 (2 * Real.pi),
          ∀ φ ∈ Set.uIoc 0 Real.pi, ‖φ_fn m ρ r θ φ‖ ≤ Km * Rmax ^ 2 := by
      intro m Km hKm ρ hρ r hr θ hθ φ hφ
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg r)]
      have h1 := hKm ρ hρ r hr θ hθ φ hφ
      have hKm_nn : 0 ≤ Km := (norm_nonneg _).trans h1
      have hr2 : r ^ 2 ≤ Rmax ^ 2 := r_sq_le_of_mem_uIoc hr
      have hsin : ‖Real.sin φ‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one φ
      calc
        ‖iteratedDeriv m (fun x : ℝ ↦ 1 - Real.exp (x * A r φ θ)) ρ‖ *
            (r ^ 2 * ‖Real.sin φ‖)
          ≤ Km * (Rmax ^ 2 * 1) := by gcongr
        _ = Km * Rmax ^ 2 := by ring
    have hφ_int : ∀ ρ ∈ s, ∀ r ∈ Set.uIoc 0 R₁, ∀ θ ∈ Set.uIoc 0 (2 * Real.pi),
        IntegrableOn (φ_fn n ρ r θ) (Set.uIoc 0 Real.pi) volume := fun ρ hρ r hr θ hθ ↦
      IntegrableOn.of_bound (hvol_lt _ _) (hφ_meas n ρ r θ).aestronglyMeasurable
        (Kn * Rmax ^ 2) (ae_restrict_of_forall_mem measurableSet_uIoc fun φ hφ ↦
          hφ_bd n Kn hKn ρ hρ r hr θ hθ φ hφ)
    have hθ_layer : ∀ ρ ∈ s, ∀ r ∈ Set.uIoc 0 R₁, ∀ θ ∈ Set.uIoc 0 (2 * Real.pi),
        HasDerivAt (fun ρ' ↦ θ_fn n ρ' r θ) (θ_fn (n + 1) ρ r θ) ρ ∧
          ‖θ_fn (n + 1) ρ r θ‖ ≤ Real.pi * (Kn1 * Rmax ^ 2) := by
      intro ρ hρ r hr θ hθ
      have hd := (hasDerivAt_intervalIntegral_of_dominated_loc_of_deriv_le (hs_open.mem_nhds hρ)
        (Eventually.of_forall fun ρ' ↦ (hφ_meas n ρ' r θ).aestronglyMeasurable)
        (hφ_int ρ hρ r hr θ hθ) (hφ_meas (n + 1) ρ r θ).aestronglyMeasurable
        (fun ρ' hρ' φ hφ ↦ hφ_bd (n + 1) Kn1 hKn1 ρ' hρ' r hr θ hθ φ hφ)
        (fun ρ' _ φ _ ↦ (hasDerivAt_iteratedDeriv_one_sub_exp_mul (A r φ θ) ρ' n).mul_const _)).2
      have hnb := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun φ hφ ↦ hφ_bd (n + 1) Kn1 hKn1 ρ hρ r hr θ hθ φ hφ)
      rw [sub_zero, abs_of_pos Real.pi_pos, mul_comm] at hnb
      exact ⟨hd, hnb⟩
    have hr_layer : ∀ ρ ∈ s, ∀ r ∈ Set.uIoc 0 R₁,
        HasDerivAt (fun ρ' ↦ r_fn n ρ' r) (r_fn (n + 1) ρ r) ρ ∧
          ‖r_fn (n + 1) ρ r‖ ≤ (2 * Real.pi) * (Real.pi * (Kn1 * Rmax ^ 2)) := by
      intro ρ hρ r hr
      have hr_int : IntegrableOn (θ_fn n ρ r) (Set.uIoc 0 (2 * Real.pi)) volume := by
        refine IntegrableOn.of_bound (hvol_lt _ _) (hθ_meas n ρ r).aestronglyMeasurable
          (Real.pi * (Kn * Rmax ^ 2)) (ae_restrict_of_forall_mem measurableSet_uIoc fun θ hθ ↦ ?_)
        have hnb := intervalIntegral.norm_integral_le_of_norm_le_const
          (fun φ hφ ↦ hφ_bd n Kn hKn ρ hρ r hr θ hθ φ hφ)
        rw [sub_zero, abs_of_pos Real.pi_pos, mul_comm] at hnb
        exact hnb
      have hd := (hasDerivAt_intervalIntegral_of_dominated_loc_of_deriv_le (hs_open.mem_nhds hρ)
        (Eventually.of_forall fun ρ' ↦ (hθ_meas n ρ' r).aestronglyMeasurable)
        hr_int (hθ_meas (n + 1) ρ r).aestronglyMeasurable
        (fun ρ' hρ' θ hθ ↦ (hθ_layer ρ' hρ' r hr θ hθ).2)
        (fun ρ' hρ' θ hθ ↦ (hθ_layer ρ' hρ' r hr θ hθ).1)).2
      have hnb := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun θ hθ ↦ (hθ_layer ρ hρ r hr θ hθ).2)
      rw [sub_zero, abs_of_pos Real.two_pi_pos, mul_comm] at hnb
      refine ⟨hd, calc
        ‖r_fn (n + 1) ρ r‖ = ‖∫ θ in (0 : ℝ)..(Real.pi * 2), θ_fn (n + 1) ρ r θ‖ := by
          dsimp only [r_fn]; rw [mul_comm (2 : ℝ) Real.pi]
        _ ≤ Real.pi * (Kn1 * Rmax ^ 2) * (Real.pi * 2) := hnb
        _ = (2 * Real.pi) * (Real.pi * (Kn1 * Rmax ^ 2)) := by ring⟩
    have hρ₀_s : ρ₀ ∈ s := mem_of_mem_nhds hs
    have hJ_int : IntegrableOn (r_fn n ρ₀) (Set.uIoc 0 R₁) volume := by
      refine IntegrableOn.of_bound (hvol_lt _ _) (hr_meas n ρ₀).aestronglyMeasurable
        ((2 * Real.pi) * (Real.pi * (Kn * Rmax ^ 2)))
        (ae_restrict_of_forall_mem measurableSet_uIoc fun r hr ↦ ?_)
      dsimp only [r_fn]
      have hnb := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := Real.pi * (Kn * Rmax ^ 2)) (fun θ hθ ↦ by
          have hnb2 := intervalIntegral.norm_integral_le_of_norm_le_const
            (fun φ hφ ↦ hφ_bd n Kn hKn ρ₀ hρ₀_s r hr θ hθ φ hφ)
          rw [sub_zero, abs_of_pos Real.pi_pos, mul_comm] at hnb2
          exact hnb2)
      rw [sub_zero, abs_of_pos Real.two_pi_pos, mul_comm] at hnb
      calc
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi), θ_fn n ρ₀ r θ‖
          = ‖∫ θ in (0 : ℝ)..(Real.pi * 2), θ_fn n ρ₀ r θ‖ := by rw [mul_comm (2 : ℝ) Real.pi]
        _ ≤ Real.pi * (Kn * Rmax ^ 2) * (Real.pi * 2) := hnb
        _ = (2 * Real.pi) * (Real.pi * (Kn * Rmax ^ 2)) := by ring
    exact (hasDerivAt_intervalIntegral_of_dominated_loc_of_deriv_le hs
      (Eventually.of_forall fun ρ ↦ (hr_meas n ρ).aestronglyMeasurable)
      hJ_int (hr_meas (n + 1) ρ₀).aestronglyMeasurable
      (fun ρ hρ r hr ↦ (hr_layer ρ hρ r hr).2)
      (fun ρ hρ r hr ↦ (hr_layer ρ hρ r hr).1)).2
  have hJ_iter : ∀ (n : ℕ) {ρ : ℝ}, ρ < 0 → iteratedDeriv n (J 0) ρ = J n ρ := by
    intro n
    induction n with
    | zero => intro ρ _; simp
    | succ n ih =>
      intro ρ (hρ : ρ < 0)
      have hev := eventuallyEq_of_mem (Iio_mem_nhds hρ) fun x hx ↦ ih hx
      rw [iteratedDeriv_succ, hev.deriv_eq]
      exact (hJ_deriv n hρ).deriv
  have hJ0_eq : J 0 = aggObsIntegralNorm R₀ R₁ q_QS D_QS k_QS u := by
    ext ρ; simp [J, r_fn, θ_fn, φ_fn, A, aggObsIntegralNorm]
  rw [← hJ0_eq]
  refine contDiffOn_of_differentiableOn_deriv (n := (⊤ : ℕ∞)) fun m _ ↦ ?_
  exact DifferentiableOn.congr (fun ρ (hρ : ρ < 0) ↦
      (hJ_deriv m hρ).differentiableAt.differentiableWithinAt)
    (fun ρ hρ ↦ (iteratedDerivWithin_eq_iteratedDeriv_Iio (J 0) m hρ).trans (hJ_iter m hρ))

private lemma aggObsIntegralNorm_neg_R₁ (R₀ R₁ q_QS D_QS k_QS u ρ : ℝ) :
    aggObsIntegralNorm R₀ (-R₁) q_QS D_QS k_QS u ρ =
      -aggObsIntegralNorm R₀ R₁ q_QS D_QS k_QS u ρ := by
  let F : ℝ → ℝ → ℝ → ℝ := fun r θ φ ↦
    (1 - Real.exp (ρ * (Real.exp (-Real.sqrt (k_QS / D_QS) *
      sphericalDist3D u r φ θ) * q_QS * R₀ ^ 3 /
      (3 * D_QS * sphericalDist3D u r φ θ)))) * (r ^ 2 * Real.sin φ)
  have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := R₁)
    (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..Real.pi, F r θ φ)
  simp only [neg_zero] at hcomp
  dsimp only [aggObsIntegralNorm]
  change (∫ r in (0 : ℝ)..(-R₁), ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..Real.pi,
      F r θ φ) =
    -(∫ r in (0 : ℝ)..R₁, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..Real.pi, F r θ φ)
  rw [intervalIntegral.integral_symm, ← hcomp]
  congr 1
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  let G : ℝ → ℝ := fun θ ↦ ∫ φ in (0 : ℝ)..Real.pi, F r θ φ
  have hdist_neg (θ φ : ℝ) :
      sphericalDist3D u (-r) φ θ = sphericalDist3D u r φ (θ + Real.pi) := by
    simp only [sphericalDist3D_def, Real.cos_add_pi]; congr 1; ring
  have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..Real.pi, F (-r) θ φ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), G (θ + Real.pi) := by
    refine intervalIntegral.integral_congr fun θ _ ↦
      intervalIntegral.integral_congr fun φ _ ↦ ?_
    dsimp only [F, G]; rw [hdist_neg θ φ]; ring
  have hper : Function.Periodic G (2 * Real.pi) := fun θ ↦ by
    dsimp only [G, F]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    simp only [sphericalDist3D_def, Real.cos_add_two_pi]
  rw [hshift, intervalIntegral.integral_comp_add_right G Real.pi, zero_add,
    add_comm (2 * Real.pi) Real.pi, Function.Periodic.intervalIntegral_add_eq hper Real.pi 0,
    zero_add]

private lemma abs_sin_mul_cos_le_one (φ θ : ℝ) : |Real.sin φ * Real.cos θ| ≤ 1 := by
  rw [abs_mul]
  calc
    |Real.sin φ| * |Real.cos θ| ≤ 1 * |Real.cos θ| :=
      mul_le_mul_of_nonneg_right (Real.abs_sin_le_one φ) (abs_nonneg _)
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) zero_le_one
    _ = 1 := mul_one 1

private lemma sphericalDist3D_ge_abs_sub {u : ℝ} (hu : 0 ≤ u) (r φ θ : ℝ) :
    abs (u - |r|) ≤ sphericalDist3D u r φ θ := by
  rw [sphericalDist3D_def, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
    have h1 : -1 ≤ Real.sin φ * Real.cos θ := (abs_le.mp (abs_sin_mul_cos_le_one φ θ)).1
    have h2 : 0 ≤ 2 * u * r := by nlinarith
    have h3 : (2 * u * r) * (-1) ≤ (2 * u * r) * (Real.sin φ * Real.cos θ) :=
      mul_le_mul_of_nonneg_left h1 h2
    have hid : u ^ 2 + r ^ 2 + (2 * u * r) * (-1) = (u - r) ^ 2 := by ring
    linarith [mul_assoc (2 * u * r) (Real.sin φ) (Real.cos θ)]
  · rw [abs_of_nonpos hr]
    have h1 : Real.sin φ * Real.cos θ ≤ 1 := (abs_le.mp (abs_sin_mul_cos_le_one φ θ)).2
    have h2 : 2 * u * r ≤ 0 := by nlinarith
    have h3 : (2 * u * r) * 1 ≤ (2 * u * r) * (Real.sin φ * Real.cos θ) :=
      mul_le_mul_of_nonpos_left h1 h2
    have hid : u ^ 2 + r ^ 2 + (2 * u * r) * 1 = (u - -r) ^ 2 := by ring
    linarith [mul_assoc (2 * u * r) (Real.sin φ) (Real.cos θ)]

private lemma sphericalDist3D_le_add {u : ℝ} (hu : 0 ≤ u) {r : ℝ} (hr : 0 ≤ r) (φ θ : ℝ) :
    sphericalDist3D u r φ θ ≤ u + r := by
  rw [sphericalDist3D_def, ← Real.sqrt_sq (by linarith : 0 ≤ u + r)]
  refine Real.sqrt_le_sqrt ?_
  have h1 : Real.sin φ * Real.cos θ ≤ 1 := (abs_le.mp (abs_sin_mul_cos_le_one φ θ)).2
  have h2 : 0 ≤ 2 * u * r := by nlinarith
  have h3 : (2 * u * r) * (Real.sin φ * Real.cos θ) ≤ (2 * u * r) * 1 :=
    mul_le_mul_of_nonneg_left h1 h2
  linarith

private lemma one_sub_cos_le_sq_div_two (t : ℝ) : 1 - Real.cos t ≤ t ^ 2 / 2 := by
  have h1 : Real.sin (t / 2) ^ 2 = (1 - Real.cos t) / 2 := by
    have h := congrArg (· ^ 2) (Real.abs_sin_half t)
    rwa [sq_abs, Real.sq_sqrt (by linarith [Real.cos_le_one t])] at h
  have h2 : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (t / 2)), abs_nonneg (t / 2)])
      Real.abs_sin_le_abs
  linarith

private lemma not_integrableOn_Ioo_inv {b : ℝ} (hb : 0 < b) :
    ¬ IntegrableOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Set.Ioo 0 b) volume := by
  intro hint; rw [intervalIntegral.integrableOn_Ioo_rpow_iff hb] at hint; linarith

private lemma not_integrableOn_Ioo_sub_inv {u : ℝ} (hu : 0 < u) :
    ¬ IntegrableOn (fun r : ℝ ↦ (u - r) ^ (-1 : ℝ)) (Set.Ioo (u / 2) u) volume := by
  intro hint
  have hii : IntervalIntegrable (fun r : ℝ ↦ (u - r) ^ (-1 : ℝ)) volume (u / 2) u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint)
  have hcomp := hii.comp_sub_left u
  simp only [sub_sub_cancel, sub_self] at hcomp
  have hioc2 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (0 : ℝ) ≤ u - u / 2)).mp
      hcomp.symm
  exact not_integrableOn_Ioo_inv (by linarith : 0 < u / 2)
    (hioc2.mono_set fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩)

private lemma intervalIntegral_neg_ge_of_box {f : ℝ → ℝ} {a b α β M : ℝ}
    (hab : a ≤ b) (hα : a ≤ α) (hαβ : α ≤ β) (hβ : β ≤ b)
    (hf_int : IntervalIntegrable f volume a b)
    (hf_nonpos : ∀ x ∈ Set.Ioc a b, f x ≤ 0)
    (hf_box : ∀ x ∈ Set.Ioc α β, M ≤ -f x) :
    (β - α) * M ≤ -(∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_neg]
  have hsub : Set.Ioc α β ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc hα hβ
  have hint_neg : IntegrableOn (fun x ↦ -f x) (Set.Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf_int.neg
  have hmono := setIntegral_mono_set hint_neg
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ neg_nonneg.mpr (hf_nonpos x hx))
    hsub.eventuallySubset
  have hconst_le : ∫ _ in Set.Ioc α β, M ≤ ∫ x in Set.Ioc α β, -f x :=
    setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (hint_neg.mono_set hsub) measurableSet_Ioc hf_box
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hαβ), smul_eq_mul] at hconst_le
  exact hconst_le.trans hmono

private lemma aggObsIntegralNorm_eq_zero_of_neg_coeff_zero
    {R₀ R₁ q_QS D_QS k_QS ρ : ℝ}
    (hc : q_QS * R₀ ^ 3 / (3 * D_QS) < 0) (hR₁ : 0 < R₁) (hρ : ρ < 0) :
    aggObsIntegralNorm R₀ R₁ q_QS D_QS k_QS 0 ρ = 0 := by
  let a : ℝ := Real.sqrt (k_QS / D_QS)
  let c : ℝ := q_QS * R₀ ^ 3 / (3 * D_QS)
  let H : ℝ → ℝ := fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..Real.pi,
    (1 - Real.exp (ρ * (Real.exp (-a * sphericalDist3D 0 r φ θ) * c /
      sphericalDist3D 0 r φ θ))) * (r ^ 2 * Real.sin φ)
  have h_eq_H : aggObsIntegralNorm R₀ R₁ q_QS D_QS k_QS 0 ρ = ∫ x in (0 : ℝ)..R₁, H x := by
    dsimp only [aggObsIntegralNorm, H, a, c]
    refine intervalIntegral.integral_congr fun r _ ↦
      intervalIntegral.integral_congr fun θ _ ↦
        intervalIntegral.integral_congr fun φ _ ↦ ?_
    ring_nf
  rw [h_eq_H, intervalIntegral.integral_of_le hR₁.le]
  by_contra hne
  have hH_int : IntegrableOn H (Set.Ioc 0 R₁) volume := by
    by_contra hnint
    exact hne (integral_undef (show ¬Integrable H (volume.restrict (Set.Ioc 0 R₁)) from hnint))
  let m : ℝ := min R₁ 1
  have hm : 0 < m := lt_min hR₁ zero_lt_one
  have hH_int_sub : IntegrableOn H (Set.Ioo 0 m) volume :=
    hH_int.mono_set fun r hr ↦ ⟨hr.1, hr.2.le.trans (min_le_left R₁ 1)⟩
  let κ : ℝ := ρ * c * Real.exp (-|a|)
  have hκ : 0 < κ := mul_pos (mul_pos_of_neg_of_neg hρ hc) (Real.exp_pos _)
  have hlow : ∀ r ∈ Set.Ioo 0 m, (2 * Real.pi * κ ^ 3 / 3) * r ^ (-1 : ℝ) ≤ ‖H r‖ := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hr_lt_one : r < 1 := hr.2.trans_le (min_le_right R₁ 1)
    have hH_eq : H r = 4 * Real.pi * r ^ 2 *
        (1 - Real.exp (ρ * (Real.exp (-a * r) * c / r))) := by
      have hF_eq : ∀ θ φ,
          (1 - Real.exp (ρ * (Real.exp (-a * sphericalDist3D 0 r φ θ) * c /
            sphericalDist3D 0 r φ θ))) * (r ^ 2 * Real.sin φ) =
          ((1 - Real.exp (ρ * (Real.exp (-a * r) * c / r))) * r ^ 2) * Real.sin φ := by
        intro θ φ
        rw [show sphericalDist3D 0 r φ θ = r by simp [sphericalDist3D_def, Real.sqrt_sq hr_pos.le]]
        ring
      dsimp only [H]
      simp_rw [hF_eq, intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero,
        Real.cos_pi, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hexp_a : Real.exp (-|a|) ≤ Real.exp (-a * r) := by
      refine Real.exp_le_exp.mpr ?_
      have ha_le : -|a| ≤ -a := neg_le_neg (le_abs_self a)
      have ha_ge : -|a| ≤ a := neg_abs_le a
      rcases le_total 0 a with ha0 | ha0 <;> nlinarith
    have harg : κ / r ≤ ρ * (Real.exp (-a * r) * c / r) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_a
        (mul_pos_of_neg_of_neg hρ hc).le) hr_pos.le).trans_eq (by ring)
    have hexp_lb : 1 + (κ / r) ^ 3 / 6 ≤ Real.exp (κ / r) := by
      have hsum := Real.sum_le_exp_of_nonneg (div_nonneg hκ.le hr_pos.le) 4
      have hsum' : 1 + κ / r + (κ / r) ^ 2 / 2 + (κ / r) ^ 3 / 6 ≤ Real.exp (κ / r) := by
        simpa [Finset.sum_range_succ, Nat.factorial] using hsum
      have h12 : (0 : ℝ) ≤ κ / r + (κ / r) ^ 2 / 2 := by positivity
      linarith
    have hexp_ge : (κ / r) ^ 3 / 6 ≤ Real.exp (ρ * (Real.exp (-a * r) * c / r)) - 1 := by
      linarith [Real.exp_le_exp.mpr harg]
    have hH_neg : H r ≤ -((2 * Real.pi * κ ^ 3 / 3) * r ^ (-1 : ℝ)) := by
      rw [hH_eq]
      have hmul := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ 4 * Real.pi * r ^ 2)
      have hident : 4 * Real.pi * r ^ 2 * ((κ / r) ^ 3 / 6) =
          (2 * Real.pi * κ ^ 3 / 3) * r ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]; field_simp [hr_pos.ne']; ring
      linarith
    have hpos_rhs : 0 ≤ (2 * Real.pi * κ ^ 3 / 3) * r ^ (-1 : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hr_pos.le _)
    rw [Real.norm_of_nonpos (by linarith)]
    linarith
  have hscaled : IntegrableOn (fun r : ℝ ↦ (2 * Real.pi * κ ^ 3 / 3) * r ^ (-1 : ℝ))
      (Set.Ioo 0 m) volume := by
    refine hH_int_sub.norm.mono' (by fun_prop : Measurable fun r : ℝ ↦
      (2 * Real.pi * κ ^ 3 / 3) * r ^ (-1 : ℝ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hnn : 0 ≤ (2 * Real.pi * κ ^ 3 / 3) * r ^ (-1 : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hr.1.le _)
    rw [Real.norm_of_nonneg hnn]
    exact hlow r hr
  have hconst_ne : (2 * Real.pi * κ ^ 3 / 3) ≠ 0 := by positivity
  exact not_integrableOn_Ioo_inv hm
    (Integrable.congr (hscaled.const_mul (2 * Real.pi * κ ^ 3 / 3)⁻¹)
      (Eventually.of_forall fun r ↦ by field_simp [hconst_ne]))

private lemma aggObsIntegrand_box_le
    {a c u r ρ : ℝ} (hρc : 0 < ρ * c) (hu_pos : 0 < u) (hr_gt : u / 2 < r) (hr_lt : r < u) :
    let δ : ℝ := (u - r) / (4 * u)
    let κ : ℝ := (ρ * c * Real.exp (-|a| * (2 * u))) / Real.sqrt 2
    ∀ θ ∈ Set.Ioc (Real.pi - δ) Real.pi, ∀ φ ∈ Set.Ioc (Real.pi / 2) (Real.pi / 2 + δ),
      (u ^ 2 * κ ^ 3 / 48) * (u - r) ^ (-3 : ℝ) ≤
        -((1 - Real.exp (ρ * (Real.exp (-a * sphericalDist3D u r φ θ) * c /
          sphericalDist3D u r φ θ))) * (r ^ 2 * Real.sin φ)) := by
  intro δ κ θ hθ φ hφ
  have hur_pos : 0 < u - r := sub_pos.mpr hr_lt
  have hr_pos : 0 < r := by linarith
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 8 := by
    dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hκ : 0 < κ :=
    div_pos (mul_pos hρc (Real.exp_pos _)) (Real.sqrt_pos.mpr zero_lt_two)
  have h1_sin : 1 - Real.sin φ ≤ δ ^ 2 / 2 := by
    rw [← Real.cos_sub_pi_div_two]
    have hsq : (φ - Real.pi / 2) ^ 2 ≤ δ ^ 2 := by
      have h0 : 0 ≤ φ - Real.pi / 2 := by linarith [hφ.1]
      have h1 : φ - Real.pi / 2 ≤ δ := by linarith [hφ.2]
      nlinarith
    linarith [one_sub_cos_le_sq_div_two (φ - Real.pi / 2)]
  have h1_cos : 1 + Real.cos θ ≤ δ ^ 2 / 2 := by
    have hcos_eq : -Real.cos θ = Real.cos (Real.pi - θ) := by rw [Real.cos_pi_sub]
    have hsq : (Real.pi - θ) ^ 2 ≤ δ ^ 2 := by
      have h0 : 0 ≤ Real.pi - θ := by linarith [hθ.2]
      have h1 : Real.pi - θ ≤ δ := by linarith [hθ.1]
      nlinarith
    have hle := one_sub_cos_le_sq_div_two (Real.pi - θ)
    rw [← hcos_eq] at hle
    linarith
  have hsc : 1 + Real.sin φ * Real.cos θ ≤ δ ^ 2 := by
    have hid : 1 + Real.sin φ * Real.cos θ =
        (1 - Real.sin φ) + Real.sin φ * (1 + Real.cos θ) := by ring
    have hsin_le : Real.sin φ ≤ 1 := Real.sin_le_one φ
    have h1cos_nn : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
    nlinarith
  have hdist_pos : 0 < sphericalDist3D u r φ θ := by
    have hge := sphericalDist3D_ge_abs_sub hu_pos.le r φ θ
    rw [abs_of_nonneg hr_pos.le, abs_of_pos hur_pos] at hge
    linarith
  have hdist_ub : sphericalDist3D u r φ θ ≤ Real.sqrt 2 * (u - r) := by
    rw [sphericalDist3D_def, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * (u - r)),
      mul_pow, Real.sq_sqrt (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    have hid : u ^ 2 + r ^ 2 + 2 * u * r * Real.sin φ * Real.cos θ =
        (u - r) ^ 2 + 2 * u * r * (1 + Real.sin φ * Real.cos θ) := by ring
    have h2ur : 2 * u * r * (1 + Real.sin φ * Real.cos θ) ≤ 2 * u ^ 2 * δ ^ 2 := by
      have h1 : 2 * u * r ≤ 2 * u ^ 2 := by nlinarith
      have h2 : 0 ≤ 1 + Real.sin φ * Real.cos θ := by
        linarith [(abs_le.mp (abs_sin_mul_cos_le_one φ θ)).1]
      nlinarith
    have hδ2 : 2 * u ^ 2 * δ ^ 2 = (u - r) ^ 2 / 8 := by
      dsimp only [δ]; field_simp [hu_pos.ne']; ring
    linarith [sq_nonneg (u - r)]
  have hdist_2u : sphericalDist3D u r φ θ ≤ 2 * u :=
    (sphericalDist3D_le_add hu_pos.le hr_pos.le φ θ).trans (by linarith)
  have hexp_a : Real.exp (-|a| * (2 * u)) ≤ Real.exp (-a * sphericalDist3D u r φ θ) := by
    refine Real.exp_le_exp.mpr ?_
    have hd_nn : 0 ≤ sphericalDist3D u r φ θ := sphericalDist3D_nonneg u r φ θ
    have h1 : -|a| ≤ -a := neg_le_neg (le_abs_self a)
    have h2 : -|a| * sphericalDist3D u r φ θ ≤ -a * sphericalDist3D u r φ θ :=
      mul_le_mul_of_nonneg_right h1 hd_nn
    have h3 : -|a| * (2 * u) ≤ -|a| * sphericalDist3D u r φ θ :=
      mul_le_mul_of_nonpos_left hdist_2u (neg_nonpos.mpr (abs_nonneg a))
    linarith
  have harg : κ / (u - r) ≤ ρ * (Real.exp (-a * sphericalDist3D u r φ θ) * c /
      sphericalDist3D u r φ θ) := by
    have hnum_nn : 0 ≤ ρ * c * Real.exp (-|a| * (2 * u)) :=
      mul_nonneg hρc.le (Real.exp_pos _).le
    have hnum : ρ * c * Real.exp (-|a| * (2 * u)) ≤
        ρ * c * Real.exp (-a * sphericalDist3D u r φ θ) :=
      mul_le_mul_of_nonneg_left hexp_a hρc.le
    have hdiv1 := div_le_div_of_nonneg_left hnum_nn hdist_pos hdist_ub
    have hdiv2 := div_le_div_of_nonneg_right hnum hdist_pos.le
    calc
      κ / (u - r) = ρ * c * Real.exp (-|a| * (2 * u)) / (Real.sqrt 2 * (u - r)) := by
        simp only [κ, div_div]
      _ ≤ ρ * c * Real.exp (-|a| * (2 * u)) / sphericalDist3D u r φ θ := hdiv1
      _ ≤ ρ * c * Real.exp (-a * sphericalDist3D u r φ θ) / sphericalDist3D u r φ θ := hdiv2
      _ = ρ * (Real.exp (-a * sphericalDist3D u r φ θ) * c / sphericalDist3D u r φ θ) := by ring
  have hexp_lb : (κ / (u - r)) ^ 3 / 6 ≤
      Real.exp (ρ * (Real.exp (-a * sphericalDist3D u r φ θ) * c /
        sphericalDist3D u r φ θ)) - 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (div_nonneg hκ.le hur_pos.le) 4
    have hsum' : 1 + κ / (u - r) + (κ / (u - r)) ^ 2 / 2 + (κ / (u - r)) ^ 3 / 6 ≤
        Real.exp (κ / (u - r)) := by
      simpa [Finset.sum_range_succ, Nat.factorial] using hsum
    have h12 : (0 : ℝ) ≤ κ / (u - r) + (κ / (u - r)) ^ 2 / 2 := by positivity
    have hexp_m := Real.exp_le_exp.mpr harg
    linarith
  have hsin_lb : (1 / 2 : ℝ) ≤ Real.sin φ := by
    have hδ1 : δ ^ 2 / 2 ≤ 1 / 2 := by nlinarith
    linarith
  have hr2sin : u ^ 2 / 8 ≤ r ^ 2 * Real.sin φ := by
    have hr2 : (u / 2) ^ 2 ≤ r ^ 2 := by nlinarith
    nlinarith
  have hpow3 : (u - r) ^ (-3 : ℝ) = (u - r)⁻¹ ^ 3 := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hur_pos.le,
      Real.rpow_natCast, inv_pow]
  have hsplit : (u ^ 2 * κ ^ 3 / 48) * (u - r)⁻¹ ^ 3 = (u ^ 2 / 8) * ((κ / (u - r)) ^ 3 / 6) := by
    rw [div_pow, div_eq_mul_inv]; ring1
  rw [hpow3, hsplit, show -((1 - Real.exp (ρ * (Real.exp (-a * sphericalDist3D u r φ θ) * c /
      sphericalDist3D u r φ θ))) * (r ^ 2 * Real.sin φ)) =
    (r ^ 2 * Real.sin φ) * (Real.exp (ρ * (Real.exp (-a * sphericalDist3D u r φ θ) * c /
      sphericalDist3D u r φ θ)) - 1) by ring]
  gcongr

private lemma aggObsIntegralNorm_eq_zero_of_neg_coeff_pos_u
    {R₀ R₁ q_QS D_QS k_QS u ρ : ℝ}
    (hc : q_QS * R₀ ^ 3 / (3 * D_QS) < 0) (hu_pos : 0 < u) (huR : u ≤ R₁) (hρ : ρ < 0) :
    aggObsIntegralNorm R₀ R₁ q_QS D_QS k_QS u ρ = 0 := by
  have hR₁ : 0 < R₁ := lt_of_lt_of_le hu_pos huR
  let a : ℝ := Real.sqrt (k_QS / D_QS)
  let c : ℝ := q_QS * R₀ ^ 3 / (3 * D_QS)
  let F : ℝ → ℝ → ℝ → ℝ := fun r θ φ ↦
    (1 - Real.exp (ρ * (Real.exp (-a * sphericalDist3D u r φ θ) * c /
      sphericalDist3D u r φ θ))) * (r ^ 2 * Real.sin φ)
  let H : ℝ → ℝ := fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..Real.pi, F r θ φ
  have h_eq_H : aggObsIntegralNorm R₀ R₁ q_QS D_QS k_QS u ρ = ∫ x in (0 : ℝ)..R₁, H x := by
    dsimp only [aggObsIntegralNorm, H, F, a, c]
    refine intervalIntegral.integral_congr fun r _ ↦
      intervalIntegral.integral_congr fun θ _ ↦
        intervalIntegral.integral_congr fun φ _ ↦ ?_
    ring_nf
  rw [h_eq_H, intervalIntegral.integral_of_le hR₁.le]
  by_contra hne
  have hH_int : IntegrableOn H (Set.Ioc 0 R₁) volume := by
    by_contra hnint
    exact hne (integral_undef (show ¬Integrable H (volume.restrict (Set.Ioc 0 R₁)) from hnint))
  have hH_int_sub : IntegrableOn H (Set.Ioo (u / 2) u) volume :=
    hH_int.mono_set fun r hr ↦ ⟨by linarith [hr.1], hr.2.le.trans huR⟩
  let κ : ℝ := (ρ * c * Real.exp (-|a| * (2 * u))) / Real.sqrt 2
  have hκ : 0 < κ :=
    div_pos (mul_pos (mul_pos_of_neg_of_neg hρ hc) (Real.exp_pos _)) (Real.sqrt_pos.mpr zero_lt_two)
  have hlow : ∀ r ∈ Set.Ioo (u / 2) u, (κ ^ 3 / 768) * (u - r) ^ (-1 : ℝ) ≤ ‖H r‖ := by
    intro r hr
    have hr_gt : u / 2 < r := hr.1
    have hr_lt : r < u := hr.2
    have hur_pos : 0 < u - r := sub_pos.mpr hr_lt
    have hdist_pos : ∀ θ φ, 0 < sphericalDist3D u r φ θ := fun θ φ ↦ by
      have hge := sphericalDist3D_ge_abs_sub hu_pos.le r φ θ
      rw [abs_of_nonneg (by linarith : 0 ≤ r), abs_of_pos hur_pos] at hge; linarith
    have hF_cont : Continuous (fun p : ℝ × ℝ ↦ F r p.1 p.2) := by
      refine Continuous.mul (continuous_const.sub (Real.continuous_exp.comp ?_)) (by fun_prop)
      refine continuous_const.mul (Continuous.div ?_ (by fun_prop)
        fun p ↦ (hdist_pos p.1 p.2).ne')
      fun_prop
    have hφ_int : ∀ θ, IntervalIntegrable (F r θ) volume 0 Real.pi := fun θ ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Real.pi
    have hθ_int : IntervalIntegrable (fun θ ↦ ∫ φ in (0 : ℝ)..Real.pi, F r θ φ)
        volume 0 (2 * Real.pi) := by
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 Real.pi) hF_cont.continuousOn
      have hF_uncurry : StronglyMeasurable (Function.uncurry (F r)) := hF_cont.stronglyMeasurable
      have hsm := stronglyMeasurable_intervalIntegral_prod_right hF_uncurry 0 Real.pi
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
        (IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
          hsm.aestronglyMeasurable (M * Real.pi)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ ?_))
      have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi)
        (f := F r θ) (C := M) fun φ hφ ↦ by
          rw [Set.uIoc_of_le Real.pi_pos.le] at hφ
          exact hM (θ, φ) ⟨Set.Ioc_subset_Icc_self hθ, Set.Ioc_subset_Icc_self hφ⟩
      rwa [sub_zero, abs_of_pos Real.pi_pos] at hnb
    have hF_nonpos : ∀ θ, ∀ φ ∈ Set.Ioc 0 Real.pi, F r θ φ ≤ 0 := by
      intro θ φ hφ
      have hsin : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1.le hφ.2
      have hprod : 0 ≤ r ^ 2 * Real.sin φ := mul_nonneg (sq_nonneg r) hsin
      have harg : 0 ≤ ρ * (Real.exp (-a * sphericalDist3D u r φ θ) * c /
          sphericalDist3D u r φ θ) := by
        have h1 : 0 ≤ ρ * c := (mul_pos_of_neg_of_neg hρ hc).le
        have hd_nn : 0 ≤ sphericalDist3D u r φ θ := sphericalDist3D_nonneg u r φ θ
        have h2 : 0 ≤ Real.exp (-a * sphericalDist3D u r φ θ) / sphericalDist3D u r φ θ := by
          positivity
        exact (mul_nonneg h1 h2).trans_eq (by ring)
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.one_le_exp harg)) hprod
    have hφ_nonpos : ∀ θ, (∫ φ in (0 : ℝ)..Real.pi, F r θ φ) ≤ 0 := fun θ ↦ by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le]
      exact setIntegral_nonpos measurableSet_Ioc (fun φ hφ ↦ hF_nonpos θ φ hφ)
    let δ : ℝ := (u - r) / (4 * u)
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < 1 / 8 := by
      dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hbox := aggObsIntegrand_box_le (a := a) (mul_pos_of_neg_of_neg hρ hc) hu_pos hr_gt hr_lt
    have hθ_low : ∀ θ ∈ Set.Ioc (Real.pi - δ) Real.pi,
        δ * ((u ^ 2 * κ ^ 3 / 48) * (u - r) ^ (-3 : ℝ)) ≤
          -(∫ φ in (0 : ℝ)..Real.pi, F r θ φ) := fun θ hθ ↦ by
      have hsub := intervalIntegral_neg_ge_of_box Real.pi_pos.le (by positivity)
        (by linarith) (by linarith [Real.two_le_pi]) (hφ_int θ) (hF_nonpos θ) (hbox θ hθ)
      rwa [show (Real.pi / 2 + δ) - Real.pi / 2 = δ by ring] at hsub
    have hH_low : (κ ^ 3 / 768) * (u - r) ^ (-1 : ℝ) ≤ -H r := by
      have hsub := intervalIntegral_neg_ge_of_box Real.two_pi_pos.le
        (by linarith [Real.two_le_pi]) (by linarith) (by linarith [Real.pi_pos])
        hθ_int (fun θ _ ↦ hφ_nonpos θ) hθ_low
      rw [show Real.pi - (Real.pi - δ) = δ by ring] at hsub
      have hident : δ * (δ * ((u ^ 2 * κ ^ 3 / 48) * (u - r) ^ (-3 : ℝ))) =
          (κ ^ 3 / 768) * (u - r) ^ (-1 : ℝ) := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hur_pos.le,
          Real.rpow_natCast, Real.rpow_neg_one]
        dsimp only [δ]; field_simp [hu_pos.ne', hur_pos.ne']; ring
      linarith
    have hpos_rhs : 0 ≤ (κ ^ 3 / 768) * (u - r) ^ (-1 : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hur_pos.le _)
    rw [Real.norm_of_nonpos (by linarith)]
    exact hH_low
  have hscaled : IntegrableOn (fun r : ℝ ↦ (κ ^ 3 / 768) * (u - r) ^ (-1 : ℝ))
      (Set.Ioo (u / 2) u) volume := by
    refine hH_int_sub.norm.mono' (by fun_prop : Measurable fun r : ℝ ↦
      (κ ^ 3 / 768) * (u - r) ^ (-1 : ℝ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hur_nn : 0 ≤ u - r := by linarith [hr.2]
    have hnn : 0 ≤ (κ ^ 3 / 768) * (u - r) ^ (-1 : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hur_nn _)
    rw [Real.norm_of_nonneg hnn]
    exact hlow r hr
  have hconst_ne : (κ ^ 3 / 768) ≠ 0 := by positivity
  exact not_integrableOn_Ioo_sub_inv hu_pos
    (Integrable.congr (hscaled.const_mul (κ ^ 3 / 768)⁻¹)
      (Eventually.of_forall fun r ↦ by field_simp [hconst_ne]))

private lemma contDiffOn_aggObsLaplaceNorm (R₀ R₁ lam q_QS D_QS k_QS : ℝ)
    {u : ℝ} (hu : 0 ≤ u) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun ρ : ℝ ↦ aggObsLaplaceNorm R₀ R₁ lam q_QS D_QS k_QS u (-ρ))
      (Set.Iio 0) := by
  set a : ℝ := Real.sqrt (k_QS / D_QS)
  set c : ℝ := q_QS * R₀ ^ 3 / (3 * D_QS)
  have hI_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (aggObsIntegralNorm R₀ R₁ q_QS D_QS k_QS u)
      (Set.Iio 0) := by
    rcases le_or_gt 0 c with hc | hc
    · refine contDiffOn_aggObsIntegralNorm_of_local_bound fun ρ₀ hρ₀ ↦ ?_
      refine ⟨Set.Ioo (ρ₀ - 1) (ρ₀ / 2), Ioo_mem_nhds (by linarith) (by linarith),
        isOpen_Ioo, fun n ↦ ?_⟩
      set δ : ℝ := -(ρ₀ / 2)
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      refine ⟨max 1 ((n.factorial : ℝ) / δ ^ n), fun ρ hρ r _ θ _ φ _ ↦ ?_⟩
      have hA : 0 ≤ Real.exp (-a * sphericalDist3D u r φ θ) * c / sphericalDist3D u r φ θ := by
        have hd := sphericalDist3D_nonneg u r φ θ; positivity
      have hbd := norm_iteratedDeriv_one_sub_exp_mul_le hA
        (show ρ ≤ -δ by dsimp only [δ]; linarith [hρ.2]) hδ n
      convert hbd using 4
      dsimp only [a, c]
      ring_nf
    · rcases eq_or_ne R₁ 0 with rfl | hR₁
      · have hzero : aggObsIntegralNorm R₀ 0 q_QS D_QS k_QS u = fun _ ↦ (0 : ℝ) := by
          ext ρ; simp [aggObsIntegralNorm]
        rw [hzero]; exact contDiffOn_const
      · rcases le_or_gt u |R₁| with huR | huR
        · have hzero : Set.EqOn (aggObsIntegralNorm R₀ R₁ q_QS D_QS k_QS u)
              (fun _ ↦ (0 : ℝ)) (Set.Iio 0) := by
            intro ρ (hρ : ρ < 0)
            rcases lt_or_gt_of_ne hR₁ with hR₁_neg | hR₁_pos
            · have hneg := aggObsIntegralNorm_neg_R₁ R₀ (-R₁) q_QS D_QS k_QS u ρ
              rw [neg_neg] at hneg
              have hpos : 0 < -R₁ := neg_pos.mpr hR₁_neg
              have hu_le : u ≤ -R₁ := by simpa [abs_of_neg hR₁_neg] using huR
              have hz : aggObsIntegralNorm R₀ (-R₁) q_QS D_QS k_QS u ρ = 0 := by
                rcases eq_or_lt_of_le hu with rfl | hu_pos
                · exact aggObsIntegralNorm_eq_zero_of_neg_coeff_zero hc hpos hρ
                · exact aggObsIntegralNorm_eq_zero_of_neg_coeff_pos_u hc hu_pos hu_le hρ
              linarith
            · have hu_le : u ≤ R₁ := by simpa [abs_of_pos hR₁_pos] using huR
              rcases eq_or_lt_of_le hu with rfl | hu_pos
              · exact aggObsIntegralNorm_eq_zero_of_neg_coeff_zero hc hR₁_pos hρ
              · exact aggObsIntegralNorm_eq_zero_of_neg_coeff_pos_u hc hu_pos hu_le hρ
          exact contDiffOn_const.congr hzero
        · refine contDiffOn_aggObsIntegralNorm_of_local_bound fun ρ₀ hρ₀ ↦ ?_
          refine ⟨Set.Ioo (ρ₀ - 1) 0, Ioo_mem_nhds (by linarith) hρ₀, isOpen_Ioo, fun n ↦ ?_⟩
          set d₀ : ℝ := u - |R₁|
          have hd₀ : 0 < d₀ := sub_pos.mpr huR
          set B : ℝ := |c| / d₀
          have hB : 0 ≤ B := by positivity
          set Rρ : ℝ := |ρ₀| + 1
          refine ⟨(1 + B ^ n) * Real.exp (Rρ * B), fun ρ hρ r hr θ _ φ _ ↦ ?_⟩
          set A : ℝ := Real.exp (-a * sphericalDist3D u r φ θ) * c / sphericalDist3D u r φ θ
          have hA_eq : Real.exp (-Real.sqrt (k_QS / D_QS) * sphericalDist3D u r φ θ) *
              q_QS * R₀ ^ 3 / (3 * D_QS * sphericalDist3D u r φ θ) = A := by
            dsimp only [A, a, c]; ring
          have hA_abs : |A| ≤ B := by
            have habs_r : |r| ≤ |R₁| := by
              rcases le_total 0 R₁ with hpos | hneg
              · rw [Set.uIoc_of_le hpos] at hr
                rw [abs_of_nonneg hr.1.le, abs_of_nonneg hpos]; exact hr.2
              · rw [Set.uIoc_of_ge hneg] at hr
                rw [abs_of_nonpos hr.2, abs_of_nonpos hneg]; linarith [hr.1]
            have hdist_ge : d₀ ≤ sphericalDist3D u r φ θ := by
              have hge := sphericalDist3D_ge_abs_sub hu r φ θ
              linarith [le_abs_self (u - |r|)]
            have hdist_pos : 0 < sphericalDist3D u r φ θ := lt_of_lt_of_le hd₀ hdist_ge
            have hexp_le : Real.exp (-a * sphericalDist3D u r φ θ) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (k_QS / D_QS)])
            rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hdist_pos]
            calc
              Real.exp (-a * sphericalDist3D u r φ θ) * |c| / sphericalDist3D u r φ θ
                ≤ 1 * |c| / d₀ := by gcongr
              _ = B := by dsimp only [B]; ring
          have hρA : ρ * A ≤ Rρ * B := by
            have h1 : ρ * A ≤ |ρ * A| := le_abs_self _
            rw [abs_mul] at h1
            have hρ_abs : |ρ| ≤ Rρ := by rw [abs_of_neg hρ.2]; linarith [hρ.1, neg_le_abs ρ₀]
            exact h1.trans (mul_le_mul hρ_abs hA_abs (abs_nonneg A) (by positivity))
          simp_rw [hA_eq]
          rw [iteratedDeriv_one_sub_exp_mul]
          cases n with
          | zero =>
            simp only [Nat.rec_zero]
            calc
              ‖1 - Real.exp (ρ * A)‖
                ≤ ‖(1 : ℝ)‖ + ‖Real.exp (ρ * A)‖ := norm_sub_le _ _
              _ = 1 + Real.exp (ρ * A) := by
                  rw [norm_one, Real.norm_of_nonneg (Real.exp_pos _).le]
              _ ≤ 1 + Real.exp (Rρ * B) := by gcongr
              _ ≤ (1 + B ^ 0) * Real.exp (Rρ * B) := by
                  simp only [pow_zero, one_add_one_eq_two]
                  linarith [Real.one_le_exp (mul_nonneg (by positivity : 0 ≤ Rρ) hB)]
          | succ m =>
            rw [norm_neg, norm_mul, norm_pow, Real.norm_of_nonneg (Real.exp_pos _).le]
            have hpow_le : ‖A‖ ^ (m + 1) ≤ B ^ (m + 1) := by
              rw [Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg A) hA_abs (m + 1)
            exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr hρA) (Real.exp_pos _).le
              (by positivity)
  have heq : (fun ρ : ℝ ↦ aggObsLaplaceNorm R₀ R₁ lam q_QS D_QS k_QS u (-ρ)) =
      fun ρ : ℝ ↦ Real.exp (ρ * passiveSelfResponse R₀ q_QS D_QS k_QS -
        effectiveDensity lam R₁ * aggObsIntegralNorm R₀ R₁ q_QS D_QS k_QS u ρ) := by
    ext ρ; simp only [aggObsLaplaceNorm, neg_neg]
  rw [heq]
  exact ((contDiffOn_id.mul contDiffOn_const).sub (contDiffOn_const.mul hI_smooth)).exp

/-- Measurability of `expectedActivationProb` in the receiver position `x_i`. -/
@[fun_prop]
theorem measurable_expectedActivationProb (R₀ R₁ lam q_QS D_QS k_QS : ℝ) (η : ℕ) :
    Measurable fun x_i : EuclideanSpace ℝ (Fin 3) ↦
      expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x_i := by
  let D : ℕ → ℝ → ℝ → ℝ := fun n u ρ ↦
    if 0 ≤ u then
      iteratedDeriv n (fun ρ' : ℝ ↦ aggObsLaplaceNorm R₀ R₁ lam q_QS D_QS k_QS u (-ρ')) ρ
    else 0
  have hD_meas : ∀ (n : ℕ) {ρ : ℝ}, ρ < 0 → Measurable fun u : ℝ ↦ D n u ρ := by
    intro n
    induction n with
    | zero =>
      intro ρ _
      have h0 : (fun u : ℝ ↦ D 0 u ρ) = (Set.Ici (0 : ℝ)).indicator
          (fun u : ℝ ↦ aggObsLaplaceNorm R₀ R₁ lam q_QS D_QS k_QS u (-ρ)) := by
        ext u; simp [D, Set.indicator]
      rw [h0]
      exact ((measurable_aggObsLaplaceNorm R₀ R₁ lam q_QS D_QS k_QS).comp
        (measurable_id.prodMk measurable_const)).indicator measurableSet_Ici
    | succ n ih =>
      intro ρ (hρ : ρ < 0)
      let δ : ℕ → ℝ := fun k ↦ (-ρ) / (2 * ((k : ℝ) + 1))
      have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by
        dsimp only [δ]; have h1 : 0 < -ρ := neg_pos.mpr hρ; positivity
      have hδ_lt : ∀ k : ℕ, ρ + δ k < 0 := fun k ↦ by
        dsimp only [δ]
        have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have h2 : (-ρ) / (2 * ((k : ℝ) + 1)) ≤ (-ρ) / 2 :=
          div_le_div_of_nonneg_left (neg_pos.mpr hρ).le (by norm_num) (by linarith)
        linarith
      have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 : δ = fun k : ℕ ↦ ((-ρ) / 2) * ((k : ℝ) + 1)⁻¹ := by
          ext k; dsimp only [δ]; field_simp
        rw [h2]; simpa using h1.const_mul ((-ρ) / 2)
      have hlim : ∀ u : ℝ, Tendsto (fun k : ℕ ↦ (δ k)⁻¹ * (D n u (ρ + δ k) - D n u ρ))
          atTop (𝓝 (D (n + 1) u ρ)) := by
        intro u
        by_cases hu : 0 ≤ u
        · have hcd := contDiffOn_aggObsLaplaceNorm R₀ R₁ lam q_QS D_QS k_QS hu
          have hdiffOn : DifferentiableOn ℝ
              (iteratedDeriv n (fun ρ' : ℝ ↦ aggObsLaplaceNorm R₀ R₁ lam q_QS D_QS k_QS u (-ρ')))
              (Set.Iio 0) :=
            (hcd.differentiableOn_iteratedDerivWithin (m := n)
              (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) isOpen_Iio.uniqueDiffOn).congr
              (iteratedDerivWithin_eq_iteratedDeriv_Iio _ n).symm
          have hslope := hasDerivAt_iff_tendsto_slope.mp
            (hdiffOn.differentiableAt (isOpen_Iio.mem_nhds hρ)).hasDerivAt
          have hev_nhds : ∀ᶠ k in atTop, ρ + δ k ∈ ({ρ} : Set ℝ)ᶜ :=
            Eventually.of_forall fun k ↦ by
              simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hδ_pos k]
          have hcomp := hslope.comp (tendsto_nhdsWithin_iff.mpr
            ⟨by simpa using hδ_tendsto.const_add ρ, hev_nhds⟩)
          have hlim_eq : D (n + 1) u ρ = deriv (iteratedDeriv n
              (fun ρ' : ℝ ↦ aggObsLaplaceNorm R₀ R₁ lam q_QS D_QS k_QS u (-ρ'))) ρ := by
            simp [D, hu, iteratedDeriv_succ]
          rw [hlim_eq]
          refine hcomp.congr' (Eventually.of_forall fun k ↦ ?_)
          simp only [Function.comp_apply, slope, vsub_eq_sub, smul_eq_mul, add_sub_cancel_left, D,
            hu, ↓reduceIte]
        · simp [D, hu]
      refine measurable_of_tendsto_metrizable (fun k ↦ ?_) (tendsto_pi_nhds.mpr hlim)
      exact ((ih (hδ_lt k)).sub (ih hρ)).const_mul (δ k)⁻¹
  have heq : (fun x_i : EuclideanSpace ℝ (Fin 3) ↦
      expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x_i) =
      fun x_i ↦ 1 - ∑ n ∈ Finset.range η, ((n.factorial : ℝ)⁻¹ * D n ‖x_i‖ (-1)) := by
    ext x_i
    rw [expectedActivationProb_def]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [D, norm_nonneg x_i, ↓reduceIte, aggObsLaplace_eq_norm]
  rw [heq]
  refine measurable_const.sub (Finset.measurable_sum _ fun n _ ↦ ?_)
  exact ((hD_meas n (by norm_num : (-1 : ℝ) < 0)).comp continuous_norm.measurable).const_mul _

end Papers.arxiv_2303_08015

end
