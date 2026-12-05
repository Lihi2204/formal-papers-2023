module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Blanchard, Alexandra Carpentier,
   Oleksandr Zadorozhnyi, "Moment inequalities for sums of weakly dependent random fields",
   arXiv:2306.16403, https://arxiv.org/abs/2306.16403, DOI: https://doi.org/10.3150/23-bej1682.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16403.DyadicOrder
public import Papers.arxiv_2306_16403.WeakDependence
public import Papers.arxiv_2306_16403.FramedEstimate
public import Papers.arxiv_2306_16403.SpecificRates
public import Papers.arxiv_2306_16403.Discussion
public import Papers.arxiv_2306_16403.StationaryWitness
public import Mathlib.Probability.IdentDistrib

import Papers.arxiv_2306_16403.MainResults
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counterexamples for Source-Statement Discrepancies

Provides compiling Lean 4 counterexamples on genuine probability spaces satisfying all standing
assumptions of the source paper for the five statement discrepancies recorded in
`README.md#formalization-notes` (the shift-stationary moving-average lattice witness on
$\mathbb{Z}^d$ jointly instantiating all main theorems and specific-rate corollaries lives in
`Papers.arxiv_2306_16403.StationaryWitness`):

1. **Marginal `r = 0` condition**: Restricting projective weak dependence to `r > 0`
   (`IsWeakDepStrict`) omits the marginal centered $L^p$ bound at `r = 0`; `erratum1Field`
   satisfies `IsWeakDepStrict` with `M = 1` while failing `IsWeakDep` and the bound of
   `thm_mres_rect2_new_lp`.
2. **Stretched-exponential $\sqrt{p}$ factor**: Taking i.i.d. Rademacher variables on a cube of
   size $N = n^d$ with $p = N$ gives $\|N^{-1} S_{\mathcal{D}_n}\|_p \ge 1 / 2$, refuting a
   $p$-independent stretched-exponential $L^p$ constant (`erratum2_stretched_exp_missing_sqrt_p`).
3. **Multiscale telescoping sign**: Reversing the difference order for $k \ge 1$ in
   `paperMartingaleDiffAt` leaves $2 \mathbb{E}[X_t \mid \mathcal{F}^\prec_0(t)]$ uncancelled
   (`erratum3_reversed_sign_sum_ne`).
4. **Causal Bernoulli boundary index**: Leaving $\varepsilon_0$ uncoupled in
   `paperCoupledCausalBernoulliField` makes $\|X_1 - X_{\mathrm{paper}}(1)\|_2 = 0$ for a bounded
   two-tap filter while $\|\mathbb{E}[X_1 \mid \mathcal{M}_{1,1}] - \mathbb{E}[X_1]\|_2 =
   \|\mathbb{E}[X_1 \mid \mathcal{F}_0] - \mathbb{E}[X_1]\|_2 = 1$
   (`erratum4_uncoupled_zero_index_fails`).
5. **Lexicographical shell cardinality in $d \ge 2$**: For $d = 2, n = 1, p = 2$, `erratum5Field`
   satisfies centered `IsWeakDepBall` with `M = 1` and `1`-dependent profile `oneDepPhi`, yet
   $\sqrt{2 p b_{(1,1), p/2}(X)} = 4 > \sqrt{8}$, refuting omission of the shell-cardinality
   factor $((2 r + 1)^d - (2 r - 1)^d) / 2$ vs $r^{d - 1}$ (`erratum5_shell_factor_missing`).

## Main declarations

* `Papers.arxiv_2306_16403.ceMeasure`, `Papers.arxiv_2306_16403.ceRadVar`
* `Papers.arxiv_2306_16403.erratum1Field`,
  `Papers.arxiv_2306_16403.erratum1_isWeakDepStrict`,
  `Papers.arxiv_2306_16403.erratum1_not_isWeakDep`,
  `Papers.arxiv_2306_16403.erratum1_thm1_bound_fails`
* `Papers.arxiv_2306_16403.erratum2_stretched_exp_missing_sqrt_p`
* `Papers.arxiv_2306_16403.paperMartingaleDiffAt`,
  `Papers.arxiv_2306_16403.erratum3Field`,
  `Papers.arxiv_2306_16403.erratum3_reversed_sign_sum_ne`
* `Papers.arxiv_2306_16403.paperCoupledCausalBernoulliField`,
  `Papers.arxiv_2306_16403.erratum4Measure`,
  `Papers.arxiv_2306_16403.erratum4Filter`,
  `Papers.arxiv_2306_16403.erratum4Eps`,
  `Papers.arxiv_2306_16403.erratum4Eps'`,
  `Papers.arxiv_2306_16403.erratum4_uncoupled_zero_index_fails`
* `Papers.arxiv_2306_16403.erratum5Field`,
  `Papers.arxiv_2306_16403.erratum5_isWeakDepBall`,
  `Papers.arxiv_2306_16403.erratum5_shell_factor_missing`

## Source correspondence

Source: `rev_bernoulli_dependentspatialsprocesses.tex`
(`arXiv:2306.16403`):

* `\label{eq:weakdepdistnew}` (L173–187): `erratum1_isWeakDepStrict`, `erratum1_not_isWeakDep`,
  `erratum1_thm1_bound_fails`.
* `\label{cor:specific_rates}` (L453–456): `erratum2_stretched_exp_missing_sqrt_p`.
* `\label{eq:mart_dcmp_01}` / `\label{def:martz2_01}` (L1264–1280): `paperMartingaleDiffAt`,
  `erratum3_reversed_sign_sum_ne`.
* `\label{sec:bern_rand_fields}` (L741–746): `paperCoupledCausalBernoulliField`,
  `erratum4_uncoupled_zero_index_fails`.
* `\label{eq:proj_depen}` (L805–811): `erratum5Field`, `erratum5_isWeakDepBall`,
  `erratum5_shell_factor_missing`.

## Formalization Notes

* Counterexamples for all five statement discrepancies recorded in
  `README.md#formalization-notes` are proved in this module.
-/

public section

namespace Papers.arxiv_2306_16403

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### Fair Rademacher probability space on `Bool` -/

section BaseSpace

/-- Fair uniform probability measure on `Bool` assigning mass `1 / 2` to `true` and `false`. -/
noncomputable def ceMeasure : Measure Bool :=
  Measure.uniformOfFinset (Finset.univ : Finset Bool)

/-- `ceMeasure` assigns measure `2⁻¹` to each singleton in `Bool`. -/
theorem ceMeasure_singleton (b : Bool) : ceMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  dsimp only [ceMeasure]
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ b)]
  simp

/-- `ceMeasure.real` assigns probability `1 / 2` to each singleton in `Bool`. -/
theorem ceMeasure_real_singleton (b : Bool) : ceMeasure.real {b} = 1 / 2 := by
  rw [measureReal_def, ceMeasure_singleton]
  norm_num

/-- `ceMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureCeMeasure : IsProbabilityMeasure ceMeasure := by
  refine ⟨?_⟩
  dsimp only [ceMeasure]
  rw [Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self]

/-- Expectation against `ceMeasure` is the symmetric average of values at `true` and `false`. -/
@[simp]
theorem integral_ceMeasure (f : Bool → ℝ) :
    ∫ ω, f ω ∂ceMeasure = (f true + f false) / 2 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, smul_eq_mul, ceMeasure_real_singleton]
  ring

private lemma eq_of_ae_eq_ceMeasure {f g : Bool → ℝ} (h : f =ᵐ[ceMeasure] g) (ω : Bool) :
    f ω = g ω := by
  by_contra hne
  have h0 : ceMeasure {x | f x ≠ g x} = 0 := ae_iff.mp h
  have hle : ceMeasure {ω} ≤ ceMeasure {x | f x ≠ g x} :=
    measure_mono (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hne)
  rw [h0, ceMeasure_singleton] at hle
  exact absurd (le_antisymm hle bot_le) (by simp)

/-- Symmetric Rademacher variable taking values `1` at `true` and `-1` at `false`. -/
def ceRadVar (ω : Bool) : ℝ := if ω then 1 else -1

theorem ceRadVar_def (ω : Bool) : ceRadVar ω = if ω then 1 else -1 := (rfl)

@[simp, grind =]
theorem ceRadVar_true : ceRadVar true = 1 := (rfl)

@[simp, grind =]
theorem ceRadVar_false : ceRadVar false = -1 := (rfl)

/-- `ceRadVar` has unit absolute value everywhere on `Bool`. -/
theorem abs_ceRadVar (ω : Bool) : |ceRadVar ω| = 1 := by
  cases ω <;> simp

/-- `ceRadVar` is measurable on `Bool`. -/
theorem measurable_ceRadVar : Measurable ceRadVar :=
  Measurable.of_discrete

/-- `ceRadVar` has expectation zero under `ceMeasure`. -/
theorem integral_ceRadVar : ∫ ω, ceRadVar ω ∂ceMeasure = 0 := by
  simp

private lemma antitoneOn_indicator_le_zero :
    AntitoneOn (fun r : ℝ ↦ if r ≤ 0 then (1 : ℝ) else 0) (Set.Ici 0) := by
  intro r₁ _ r₂ _ hle
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 (hle.trans h1)
  · norm_num
  · exact le_rfl

private lemma lpNorm_abs_const_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) {p c : ℝ}
    (hp : 0 < p) (hc : 0 ≤ c) (habs : ∀ ω, |f ω| = c) :
    lpNorm f (ENNReal.ofReal p) P = c := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lpNorm_eq_integral_norm_rpow_toReal hp_ne0 hp_ne_top hf, ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs, habs, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [← Real.rpow_mul hc, mul_inv_cancel₀ hp.ne', Real.rpow_one]

end BaseSpace

/-! ### Erratum 1: `r > 0` omits the `r = 0` marginal condition -/

section Erratum1

/-- One-dimensional field supported at `t = fun _ ↦ 1` with amplitude `100` times `ceRadVar`. -/
def erratum1Field (t : Fin 1 → ℤ) (ω : Bool) : ℝ :=
  if t = (fun _ ↦ 1) then 100 * ceRadVar ω else 0

theorem erratum1Field_def (t : Fin 1 → ℤ) (ω : Bool) :
    erratum1Field t ω = if t = (fun _ ↦ 1) then 100 * ceRadVar ω else 0 := (rfl)

private lemma erratum1Field_measurable (t : Fin 1 → ℤ) : Measurable (erratum1Field t) :=
  Measurable.of_discrete

private lemma erratum1Field_memLp (t : Fin 1 → ℤ) :
    MemLp (erratum1Field t) (ENNReal.ofReal 2) ceMeasure := by
  refine (memLp_top_of_bound (erratum1Field_measurable t).aestronglyMeasurable 100
    (ae_of_all ceMeasure fun ω ↦ ?_)).mono_exponent le_top
  dsimp only [erratum1Field]
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_ceRadVar, mul_one]
    norm_num
  · norm_num

private lemma integral_erratum1Field (t : Fin 1 → ℤ) :
    ∫ ω, erratum1Field t ω ∂ceMeasure = 0 := by
  dsimp only [erratum1Field]
  split_ifs
  · rw [integral_const_mul, integral_ceRadVar, mul_zero]
  · simp

private lemma orthantComplSigma_erratum1Field_eq_bot {r : ℝ} (hr : 0 < r) :
    orthantComplSigma erratum1Field (fun _ ↦ 1) r = ⊥ := by
  rw [orthantComplSigma_def, ← le_bot_iff, ← fieldSigma_empty erratum1Field]
  refine fieldSigma_le_of_eq_zero erratum1Field fun u hu _ ↦ ?_
  rcases hu with ⟨i, hi⟩
  have hne : u ≠ (fun _ ↦ 1) := by
    intro heq
    subst heq
    linarith
  ext ω
  simp [erratum1Field_def, hne]

/-- `erratum1Field` satisfies strict (`r > 0`) projective weak dependence with constant `M = 1`
and decay `φ(r) = 1_{r ≤ 0}`. -/
theorem erratum1_isWeakDepStrict :
    IsWeakDepStrict erratum1Field ceMeasure (ENNReal.ofReal 2) 1
      (fun r ↦ if r ≤ 0 then 1 else 0) where
  measurable := erratum1Field_measurable
  memLp := erratum1Field_memLp
  phi_antitone := antitoneOn_indicator_le_zero
  phi_zero := by simp
  condExp_sub_le := fun t r hr ↦ by
    have hphi : (1 : ℝ) * (if r ≤ 0 then 1 else 0) = 0 := by
      simp [not_le.mpr hr]
    rw [hphi, integral_erratum1Field]
    by_cases ht : t = (fun _ ↦ 1)
    · subst ht
      rw [orthantComplSigma_erratum1Field_eq_bot hr, condExp_bot]
      simp only [integral_erratum1Field, sub_zero]
      have hfn : (fun _ : Bool ↦ (0 : ℝ)) = 0 := rfl
      rw [hfn, lpNorm_zero]
    · have hzero : erratum1Field t = 0 := by
        ext ω; simp [erratum1Field_def, ht]
      have hce :
          ceMeasure[erratum1Field t | orthantComplSigma erratum1Field t r] =ᵐ[ceMeasure] 0 := by
        rw [hzero, condExp_zero]
      have hae : (fun ω ↦ ceMeasure[erratum1Field t | orthantComplSigma erratum1Field t r] ω -
          0) =ᵐ[ceMeasure] 0 := by
        filter_upwards [hce] with ω hω
        simp [hω]
      rw [lpNorm_congr_ae hae, lpNorm_zero]

/-- `erratum1Field` fails the repaired `r ≥ 0` weak dependence condition `IsWeakDep` with `M = 1`
because its marginal centered $L^2$ norm at `t = fun _ ↦ 1` equals `100 > 1`. -/
theorem erratum1_not_isWeakDep :
    ¬ IsWeakDep erratum1Field ceMeasure (ENNReal.ofReal 2) 1
      (fun r ↦ if r ≤ 0 then 1 else 0) := by
  intro hwd
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have h100 := hwd.centered_lpNorm_le hp1 (fun _ ↦ 1)
  have hnorm : lpNorm (fun ω ↦ erratum1Field (fun _ ↦ 1) ω -
      ∫ ω', erratum1Field (fun _ ↦ 1) ω' ∂ceMeasure) (ENNReal.ofReal 2) ceMeasure = 100 := by
    refine lpNorm_abs_const_eq
      ((erratum1Field_measurable _).sub measurable_const).aestronglyMeasurable
      (by norm_num) (by norm_num) fun ω ↦ ?_
    rw [integral_erratum1Field]
    simp only [Pi.sub_apply, sub_zero, erratum1Field_def, ↓reduceIte, abs_mul, abs_ceRadVar,
      mul_one]
    norm_num
  linarith

/-- On the single-point rectangle `rectOne (fun _ : Fin 1 ↦ 1)`, `erratum1Field` violates the
bound of `thm_mres_rect2_new_lp` despite satisfying `IsWeakDepStrict`. -/
theorem erratum1_thm1_bound_fails :
    ¬ (lpNorm (centeredSum (rectOne (fun _ : Fin 1 ↦ 1)) erratum1Field ceMeasure)
        (ENNReal.ofReal 2) ceMeasure ≤
      4 * Real.sqrt 2 * psiFunc 1 (fun r ↦ if r ≤ 0 then 1 else 0)
        (fun _ ↦ 0) (fun _ : Fin 1 ↦ 1)) := by
  intro hle
  have hrect : rectOne (fun _ : Fin 1 ↦ 1) = {fun _ ↦ 1} := by
    ext t
    simp only [mem_rectOne, Finset.mem_singleton, funext_iff]
    refine forall_congr' fun _ ↦ ?_
    simp only [Nat.cast_one]
    omega
  have hcs : centeredSum (rectOne (fun _ : Fin 1 ↦ 1)) erratum1Field ceMeasure =
      fun ω ↦ erratum1Field (fun _ ↦ 1) ω - ∫ ω', erratum1Field (fun _ ↦ 1) ω' ∂ceMeasure := by
    ext ω
    rw [hrect, centeredSum_singleton]
  have hlhs : lpNorm (centeredSum (rectOne (fun _ : Fin 1 ↦ 1)) erratum1Field ceMeasure)
      (ENNReal.ofReal 2) ceMeasure = 100 := by
    rw [hcs]
    refine lpNorm_abs_const_eq
      ((erratum1Field_measurable _).sub measurable_const).aestronglyMeasurable
      (by norm_num) (by norm_num) fun ω ↦ ?_
    rw [integral_erratum1Field]
    simp only [Pi.sub_apply, sub_zero, erratum1Field_def, ↓reduceIte, abs_mul, abs_ceRadVar,
      mul_one]
    norm_num
  have hrhs : psiFunc 1 (fun r ↦ if r ≤ 0 then 1 else 0) (fun _ ↦ 0) (fun _ : Fin 1 ↦ 1) = 4 := by
    rw [psiFunc_def, card_rectZero]
    have hlog : rectMaxLog (fun _ : Fin 1 ↦ 1) = 0 := by
      simp [rectMaxLog_def]
    rw [hlog]
    simp
    norm_num
  rw [hlhs, hrhs] at hle
  have hsq : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

end Erratum1

/-! ### Erratum 2: Stretched-exponential $L^p$ bound omits $\sqrt{p}$ -/

section Erratum2

/-- No constant `C` independent of `p` and `N` can bound the normalized stretched-exponential
$L^p$ cube sum: taking `N = n ^ d` i.i.d. Rademacher variables with `p = N` gives
`‖N⁻¹ S_{D_n}‖_p ≥ 1 / 2`, which exceeds `C * N ^ (-1/2)` once `n > (2 C)^2`. -/
theorem erratum2_stretched_exp_missing_sqrt_p (d : ℕ) [NeZero d] (γ η : ℝ)
    (hγ : 0 < γ) (hη : 0 < η) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (p M c : ℝ) (φ : ℝ → ℝ) (X : (Fin d → ℤ) → Ω → ℝ),
        (2 : ℝ) ≤ p → 1 ≤ c → IsWeakDep X P (ENNReal.ofReal p) M φ →
        (∀ r : ℝ, 1 ≤ r → φ r ≤ c * Real.exp (-γ * r ^ η)) →
        lpNorm (fun ω ↦ (((rectOne (fun _ : Fin d ↦ n)).card : ℝ))⁻¹ *
          centeredSum (rectOne (fun _ : Fin d ↦ n)) X P ω) (ENNReal.ofReal p) P ≤
          c * M * C * (((rectOne (fun _ : Fin d ↦ n)).card : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  rintro ⟨C, hC_pos, hbound⟩
  let n : ℕ := max 2 (Nat.ceil ((2 * C) ^ 2) + 1)
  have hn2 : 2 ≤ n := le_max_left _ _
  let D : Finset (Fin d → ℤ) := rectOne (fun _ : Fin d ↦ n)
  let N : ℕ := D.card
  have hN_eq : N = n ^ d := by
    simp [N, D, card_rectOne]
  have hn_le_N : n ≤ N := by
    rw [hN_eq]
    exact Nat.le_self_pow (NeZero.ne d) n
  have hN2 : 2 ≤ N := hn2.trans hn_le_N
  let Ω := D → Bool
  let P : Measure Ω := Measure.pi (fun _ : D ↦ ceMeasure)
  let X : (Fin d → ℤ) → Ω → ℝ := fun t ω ↦ if ht : t ∈ D then ceRadVar (ω ⟨t, ht⟩) else 0
  let φ : ℝ → ℝ := fun r ↦ Real.exp (-γ * r ^ η)
  have hX_meas : ∀ t, Measurable (X t) := fun t ↦ by
    dsimp only [X]
    split_ifs with ht
    · exact measurable_ceRadVar.comp (measurable_pi_apply (⟨t, ht⟩ : D))
    · exact measurable_const
  have hX_abs_le : ∀ t ω, |X t ω| ≤ 1 := fun t ω ↦ by
    dsimp only [X]
    split_ifs
    · rw [abs_ceRadVar]
    · norm_num
  have hX_memLp : ∀ t, MemLp (X t) (ENNReal.ofReal (N : ℝ)) P := fun t ↦
    (memLp_top_of_bound (hX_meas t).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by simpa only [Real.norm_eq_abs] using hX_abs_le t ω)).mono_exponent
      le_top
  have hX_int : ∀ t, ∫ ω, X t ω ∂P = 0 := fun t ↦ by
    dsimp only [X]
    split_ifs with ht
    · have hmp : MeasurePreserving (Function.eval (⟨t, ht⟩ : D)) P ceMeasure :=
        measurePreserving_eval (fun _ : D ↦ ceMeasure) (⟨t, ht⟩ : D)
      have hint_map : ∫ ω, ceRadVar (ω ⟨t, ht⟩) ∂P =
          ∫ b, ceRadVar b ∂(P.map (Function.eval (⟨t, ht⟩ : D))) :=
        (integral_map (measurable_pi_apply (⟨t, ht⟩ : D)).aemeasurable
          measurable_ceRadVar.aestronglyMeasurable).symm
      rw [hint_map, hmp.map_eq, integral_ceRadVar]
    · simp
  have hi_fun : iIndepFun (fun (v : D) (ω : Ω) ↦ ω v) P :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : D ↦ ceMeasure) (X := fun _ ↦ id)
      fun _ ↦ measurable_id.aemeasurable
  have hi : iIndep (fun v : D ↦ MeasurableSpace.comap (fun ω : Ω ↦ ω v) inferInstance) P :=
    (ProbabilityTheory.iIndepFun_iff_iIndep (fun _ ↦ inferInstance)
      (fun (v : D) (ω : Ω) ↦ ω v) P).mp hi_fun
  have hX_wd : IsWeakDep X P (ENNReal.ofReal (N : ℝ)) 1 φ := by
    refine ⟨hX_meas, hX_memLp, ?_, ?_, ?_⟩
    · intro r₁ hr₁ r₂ hr₂ hle
      dsimp only [φ]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (by linarith : -γ ≤ 0))
      exact Real.rpow_le_rpow hr₁ hle hη.le
    · dsimp only [φ]
      rw [Real.zero_rpow hη.ne', mul_zero, Real.exp_zero]
    · intro t r hr
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hN2
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_trans (by decide) hN2
      have hN_ge1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (N : ℝ) :=
        ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hN_ge1
      rcases hr.eq_or_lt with rfl | hr_pos
      · have hphi0 : (1 : ℝ) * φ 0 = 1 := by
          dsimp only [φ]
          rw [Real.zero_rpow hη.ne', mul_zero, Real.exp_zero, mul_one]
        rw [hphi0]
        refine (lpNorm_condExp_sub_integral_le (orthantComplSigma_le hX_meas t 0)
          hN_ge1_enn (hX_memLp t)).trans ?_
        rw [hX_int t]
        have hle_e : eLpNorm (fun ω ↦ X t ω - 0) (ENNReal.ofReal (N : ℝ)) P ≤
            (P Set.univ) ^ (ENNReal.ofReal (N : ℝ)).toReal⁻¹ * ENNReal.ofReal 1 :=
          eLpNorm_le_of_ae_bound ((hX_meas t).sub measurable_const).aestronglyMeasurable
            (ae_of_all P fun ω ↦ by
              simpa only [sub_zero, Real.norm_eq_abs] using hX_abs_le t ω)
        rw [measure_univ, ENNReal.one_rpow, one_mul, ENNReal.ofReal_one] at hle_e
        exact (ENNReal.toReal_mono ENNReal.one_ne_top hle_e).trans_eq ENNReal.toReal_one
      · by_cases ht : t ∈ D
        · let m_coord : D → MeasurableSpace Ω :=
            fun v ↦ MeasurableSpace.comap (fun ω : Ω ↦ ω v) inferInstance
          have hm_le : ∀ v : D, m_coord v ≤ MeasurableSpace.pi :=
            fun v ↦ (measurable_pi_apply v).comap_le
          have hind_sup := ProbabilityTheory.indep_iSup_of_disjoint hm_le hi
            (disjoint_compl_right : Disjoint ({⟨t, ht⟩} : Set D) ({⟨t, ht⟩}ᶜ : Set D))
          have hleft : m_coord ⟨t, ht⟩ ≤ ⨆ v ∈ ({⟨t, ht⟩} : Set D), m_coord v :=
            le_iSup_of_le ⟨t, ht⟩ (le_iSup_of_le (Set.mem_singleton _) le_rfl)
          have hright : orthantComplSigma X t r ≤ ⨆ v ∈ ({⟨t, ht⟩}ᶜ : Set D), m_coord v := by
            rw [orthantComplSigma_def, fieldSigma_def]
            refine iSup₂_le fun u hu ↦ ?_
            by_cases huD : u ∈ D
            · have hne_u : u ≠ t := by
                intro heq
                subst heq
                rcases hu with ⟨i, hi_r⟩
                linarith
              have hne_sub : (⟨u, huD⟩ : D) ∈ ({⟨t, ht⟩}ᶜ : Set D) := by
                simp [hne_u]
              have hu_le : MeasurableSpace.comap (X u) inferInstance ≤ m_coord ⟨u, huD⟩ := by
                have hX_u : X u = ceRadVar ∘ (fun ω : Ω ↦ ω ⟨u, huD⟩) := by
                  ext ω; simp [X, huD]
                rw [hX_u]
                exact (measurable_ceRadVar.mono le_rfl le_rfl).comp
                  (comap_measurable (fun ω : Ω ↦ ω ⟨u, huD⟩)) |>.comap_le
              exact hu_le.trans (le_iSup_of_le ⟨u, huD⟩ (le_iSup_of_le hne_sub le_rfl))
            · have hzero : X u = fun _ ↦ 0 := by ext ω; simp [X, huD]
              rw [hzero, MeasurableSpace.comap_const]
              exact bot_le
          have hind : Indep (m_coord ⟨t, ht⟩) (orthantComplSigma X t r) P :=
            ProbabilityTheory.indep_of_indep_of_le hind_sup hleft hright
          have hsm : StronglyMeasurable[m_coord ⟨t, ht⟩] (X t) := by
            have hX_t : X t = ceRadVar ∘ (fun ω : Ω ↦ ω ⟨t, ht⟩) := by
              ext ω; simp [X, ht]
            rw [hX_t]
            exact (measurable_ceRadVar.comp
              (comap_measurable (fun ω : Ω ↦ ω ⟨t, ht⟩))).stronglyMeasurable
          have hce := MeasureTheory.condExp_indep_eq (hm_le ⟨t, ht⟩)
            (orthantComplSigma_le hX_meas t r) hsm hind
          have hae :
              (fun ω ↦ P[X t | orthantComplSigma X t r] ω - ∫ ω', X t ω' ∂P) =ᵐ[P] 0 := by
            filter_upwards [hce] with ω hω
            simp [hω]
          rw [lpNorm_congr_ae hae, lpNorm_zero]
          dsimp only [φ]
          positivity
        · have hzero : X t = 0 := by ext ω; simp [X, ht]
          have hae :
              (fun ω ↦ P[X t | orthantComplSigma X t r] ω - ∫ ω', X t ω' ∂P) =ᵐ[P] 0 := by
            have hce : P[X t | orthantComplSigma X t r] =ᵐ[P] 0 := by
              rw [hzero, condExp_zero]
            filter_upwards [hce] with ω hω
            simp [hω, hX_int t]
          rw [lpNorm_congr_ae hae, lpNorm_zero]
          dsimp only [φ]
          positivity
  have hphi_bound : ∀ r : ℝ, 1 ≤ r → φ r ≤ 1 * Real.exp (-γ * r ^ η) := fun r _ ↦ by
    dsimp only [φ]
    rw [one_mul]
  have hN_ge2_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hres := hbound n hn2 Ω P (N : ℝ) 1 1 φ X hN_ge2_real le_rfl hX_wd hphi_bound
  let S : Ω → ℝ := fun ω ↦ (N : ℝ)⁻¹ * centeredSum D X P ω
  have hS_memLp : MemLp S (ENNReal.ofReal (N : ℝ)) P :=
    (memLp_centeredSum D fun t _ ↦ hX_memLp t).const_mul (N : ℝ)⁻¹
  let ω₀ : Ω := fun _ ↦ true
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hS_ω₀ : S ω₀ = 1 := by
    have hcs : centeredSum D X P ω₀ = (N : ℝ) := by
      rw [centeredSum_def]
      calc ∑ t ∈ D, (X t ω₀ - ∫ ω', X t ω' ∂P)
          = ∑ t ∈ D, (1 : ℝ) := Finset.sum_congr rfl fun t ht ↦ by
              rw [hX_int t, sub_zero]
              simp [X, ht, ω₀]
        _ = (N : ℝ) := by simp [N]
    dsimp only [S]
    rw [hcs, inv_mul_cancel₀ hN_pos.ne']
  have hP_ω₀ : P {ω₀} = (2 : ℝ≥0∞)⁻¹ ^ N := by
    have hset : ({ω₀} : Set Ω) = Set.pi Set.univ (fun _ : D ↦ ({true} : Set Bool)) := by
      ext ω
      exact ⟨fun h i _ ↦ by rw [Set.mem_singleton_iff.mp h]; rfl,
        fun h ↦ Set.mem_singleton_iff.mpr (funext fun i ↦ Set.mem_singleton_iff.mp
          (h i (Set.mem_univ i)))⟩
    rw [hset, Measure.pi_pi]
    simp [ceMeasure_singleton, N]
  have hN_ne0 : ENNReal.ofReal (N : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hN_pos).ne'
  have hN_ne_top : ENNReal.ofReal (N : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hS_lower : (1 / 2 : ℝ) ≤ lpNorm S (ENNReal.ofReal (N : ℝ)) P := by
    have hint_all : Integrable (fun ω ↦ |S ω| ^ (N : ℝ)) P := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hN_pos.le] using
        hS_memLp.integrable_norm_rpow hN_ne0 hN_ne_top
    have hset_le : ∫ ω in ({ω₀} : Set Ω), |S ω| ^ (N : ℝ) ∂P ≤ ∫ ω, |S ω| ^ (N : ℝ) ∂P :=
      setIntegral_le_integral hint_all (ae_of_all P fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hset_eq : ∫ ω in ({ω₀} : Set Ω), |S ω| ^ (N : ℝ) ∂P = (1 / 2 : ℝ) ^ N := by
      rw [integral_singleton, hS_ω₀, abs_one, Real.one_rpow, smul_eq_mul, mul_one,
        measureReal_def, hP_ω₀, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    have hpow_le : (1 / 2 : ℝ) ^ (N : ℝ) ≤ ∫ ω, |S ω| ^ (N : ℝ) ∂P := by
      rw [Real.rpow_natCast]
      exact hset_eq ▸ hset_le
    rw [lpNorm_eq_integral_norm_rpow_toReal hN_ne0 hN_ne_top hS_memLp.aestronglyMeasurable,
      ENNReal.toReal_ofReal hN_pos.le]
    simp only [Real.norm_eq_abs]
    have hlhs_eq : (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ (N : ℝ)) ^ (N : ℝ)⁻¹ := by
      rw [← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hN_pos.ne', Real.rpow_one]
    rw [hlhs_eq]
    exact Real.rpow_le_rpow (by positivity) hpow_le (inv_nonneg.mpr hN_pos.le)
  have hupper : 1 * 1 * C * (N : ℝ) ^ (-(1 / 2 : ℝ)) < 1 / 2 := by
    have hsq_lt : (2 * C) ^ 2 < (n : ℝ) := by
      have hceil : (2 * C) ^ 2 ≤ (Nat.ceil ((2 * C) ^ 2) : ℝ) := Nat.le_ceil _
      have hstep : Nat.ceil ((2 * C) ^ 2) + 1 ≤ n := le_max_right _ _
      have hstep_r : (Nat.ceil ((2 * C) ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hstep
      linarith
    have h2C_lt : 2 * C < Real.sqrt (n : ℝ) :=
      Real.lt_sqrt_of_sq_lt hsq_lt
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (N : ℝ) := by
      apply Real.sqrt_le_sqrt
      exact_mod_cast hn_le_N
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hpow_eq : (N : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (N : ℝ))⁻¹ := by
      rw [Real.rpow_neg hN_pos.le, Real.sqrt_eq_rpow]
    rw [one_mul, one_mul, hpow_eq]
    have hmul : C * (Real.sqrt (N : ℝ))⁻¹ < 1 / 2 := by
      rw [← div_eq_mul_inv, div_lt_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact hmul
  change lpNorm S (ENNReal.ofReal (N : ℝ)) P ≤ 1 * 1 * C * (N : ℝ) ^ (-(1 / 2 : ℝ)) at hres
  linarith

end Erratum2

/-! ### Erratum 3: Reversed telescoping sign in the multiscale decomposition -/

section Erratum3

/-- Scale-`k` martingale-difference block with the `k` and `k - 1` conditioning scales reversed
for `k ≥ 1`. -/
noncomputable def paperMartingaleDiffAt {Ω : Type*} {d : ℕ} [MeasurableSpace Ω]
    (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) (A : Finset (Fin d → ℕ))
    (k : ℕ) (b : Fin d → ℕ) (ω : Ω) : ℝ :=
  if k = 0 then
    if b ∈ A then X (natCastVec b) ω - P[X (natCastVec b) | prefixLtSigma X 0 b] ω else 0
  else
    ∑ t ∈ dyadicCell k b ∩ A,
      (P[X (natCastVec t) | prefixLtSigma X k t] ω -
        P[X (natCastVec t) | prefixLtSigma X (k - 1) t] ω)

theorem paperMartingaleDiffAt_def {Ω : Type*} {d : ℕ} [MeasurableSpace Ω]
    (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) (A : Finset (Fin d → ℕ))
    (k : ℕ) (b : Fin d → ℕ) (ω : Ω) :
    paperMartingaleDiffAt X P A k b ω =
      if k = 0 then
        if b ∈ A then X (natCastVec b) ω - P[X (natCastVec b) | prefixLtSigma X 0 b] ω else 0
      else
        ∑ t ∈ dyadicCell k b ∩ A,
          (P[X (natCastVec t) | prefixLtSigma X k t] ω -
            P[X (natCastVec t) | prefixLtSigma X (k - 1) t] ω) := (rfl)

@[simp]
theorem paperMartingaleDiffAt_zero_apply {Ω : Type*} {d : ℕ} [MeasurableSpace Ω]
    (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) (A : Finset (Fin d → ℕ))
    (b : Fin d → ℕ) (ω : Ω) :
    paperMartingaleDiffAt X P A 0 b ω =
      if b ∈ A then X (natCastVec b) ω - P[X (natCastVec b) | prefixLtSigma X 0 b] ω else 0 := by
  simp [paperMartingaleDiffAt_def]

@[simp]
theorem paperMartingaleDiffAt_succ_apply {Ω : Type*} {d : ℕ} [MeasurableSpace Ω]
    (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) (A : Finset (Fin d → ℕ))
    (k : ℕ) (b : Fin d → ℕ) (ω : Ω) :
    paperMartingaleDiffAt X P A (k + 1) b ω =
      ∑ t ∈ dyadicCell (k + 1) b ∩ A,
        (P[X (natCastVec t) | prefixLtSigma X (k + 1) t] ω -
          P[X (natCastVec t) | prefixLtSigma X k t] ω) := by
  simp [paperMartingaleDiffAt_def]

/-- Two-point 1D field taking `ceRadVar` at coordinates `0` and `1` and `0` elsewhere. -/
def erratum3Field (t : Fin 1 → ℤ) (ω : Bool) : ℝ :=
  if t 0 = 0 ∨ t 0 = 1 then ceRadVar ω else 0

theorem erratum3Field_def (t : Fin 1 → ℤ) (ω : Bool) :
    erratum3Field t ω = if t 0 = 0 ∨ t 0 = 1 then ceRadVar ω else 0 := (rfl)

private lemma erratum3Field_measurable (t : Fin 1 → ℤ) : Measurable (erratum3Field t) :=
  Measurable.of_discrete

private lemma integral_erratum3Field (t : Fin 1 → ℤ) :
    ∫ ω, erratum3Field t ω ∂ceMeasure = 0 := by
  dsimp only [erratum3Field]
  split_ifs
  · exact integral_ceRadVar
  · simp

private lemma sum_paperMartingaleDiffAt_eq {Ω : Type*} {d : ℕ} [MeasurableSpace Ω]
    (X : (Fin d → ℤ) → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    {N : Fin d → ℕ} {A : Finset (Fin d → ℕ)} (hA : A ⊆ rectZero N) (ω : Ω) :
    ∑ k ∈ Finset.range (rectMaxLog N + 2), ∑ b ∈ A.image (dyadicProj k),
      paperMartingaleDiffAt X P A k b ω =
    ∑ t ∈ A, (X (natCastVec t) ω + ∫ ω', X (natCastVec t) ω' ∂P -
      2 * P[X (natCastVec t) | prefixLtSigma X 0 t] ω) := by
  let K := rectMaxLog N + 1
  have hzero_img : A.image (dyadicProj 0) = A := by
    have hid : dyadicProj (d := d) 0 = id := funext dyadicProj_zero
    rw [hid, Finset.image_id]
  have hzero : ∑ b ∈ A.image (dyadicProj 0), paperMartingaleDiffAt X P A 0 b ω =
      ∑ t ∈ A, (X (natCastVec t) ω - P[X (natCastVec t) | prefixLtSigma X 0 t] ω) := by
    rw [hzero_img]
    exact Finset.sum_congr rfl fun t ht ↦ by simp [ht]
  have hsucc : ∑ k ∈ Finset.range K,
      ∑ b ∈ A.image (dyadicProj (k + 1)), paperMartingaleDiffAt X P A (k + 1) b ω =
      ∑ t ∈ A, (P[X (natCastVec t) | prefixLtSigma X K t] ω -
        P[X (natCastVec t) | prefixLtSigma X 0 t] ω) := by
    calc ∑ k ∈ Finset.range K,
          ∑ b ∈ A.image (dyadicProj (k + 1)), paperMartingaleDiffAt X P A (k + 1) b ω
        = ∑ k ∈ Finset.range K, ∑ t ∈ A,
            (P[X (natCastVec t) | prefixLtSigma X (k + 1) t] ω -
              P[X (natCastVec t) | prefixLtSigma X k t] ω) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sum_eq_sum_image_dyadicProj A (k + 1)]
          exact Finset.sum_congr rfl fun b _ ↦ by simp only [paperMartingaleDiffAt_succ_apply]
      _ = ∑ t ∈ A, ∑ k ∈ Finset.range K,
            (P[X (natCastVec t) | prefixLtSigma X (k + 1) t] ω -
              P[X (natCastVec t) | prefixLtSigma X k t] ω) := Finset.sum_comm
      _ = ∑ t ∈ A, (P[X (natCastVec t) | prefixLtSigma X K t] ω -
            P[X (natCastVec t) | prefixLtSigma X 0 t] ω) :=
          Finset.sum_congr rfl fun t _ ↦
            Finset.sum_range_sub (fun k ↦ P[X (natCastVec t) | prefixLtSigma X k t] ω) K
  rw [show rectMaxLog N + 2 = K + 1 from rfl, Finset.sum_range_succ', hzero, hsucc,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [prefixLtSigma_eq_bot_of_mem_rectZero X (hA ht) le_rfl, condExp_bot]
  ring

/-- With the reversed difference order in `paperMartingaleDiffAt`, the multiscale sum for
`erratum3Field` on `rectZero (fun _ ↦ 2)` evaluates to `0` at `true`, whereas `centeredSum`
evaluates to `2`, so the two are not a.e. equal under `ceMeasure`. -/
theorem erratum3_reversed_sign_sum_ne :
    let N : Fin 1 → ℕ := fun _ ↦ 2
    (∑ k ∈ Finset.range (rectMaxLog N + 2), ∑ b ∈ (rectZero N).image (dyadicProj k),
      paperMartingaleDiffAt erratum3Field ceMeasure (rectZero N) k b true = 0) ∧
    (centeredSum ((rectZero N).image natCastVec) erratum3Field ceMeasure true = 2) ∧
    ¬ ((fun ω ↦ ∑ k ∈ Finset.range (rectMaxLog N + 2),
        ∑ b ∈ (rectZero N).image (dyadicProj k),
          paperMartingaleDiffAt erratum3Field ceMeasure (rectZero N) k b ω) =ᵐ[ceMeasure]
      centeredSum ((rectZero N).image natCastVec) erratum3Field ceMeasure) := by
  intro N
  let e₀ : Fin 1 → ℕ := fun _ ↦ 0
  let e₁ : Fin 1 → ℕ := fun _ ↦ 1
  have hrect : rectZero N = {e₀, e₁} := by
    ext t
    simp only [mem_rectZero, Finset.mem_insert, Finset.mem_singleton, funext_iff,
      Fin.forall_fin_one, N, e₀, e₁]
    omega
  have hne : e₀ ≠ e₁ := by
    intro h
    have := congrFun h 0
    simp [e₀, e₁] at this
  have hX0 : erratum3Field (natCastVec e₀) = ceRadVar := by
    ext ω; simp [erratum3Field_def, e₀]
  have hX1 : erratum3Field (natCastVec e₁) = ceRadVar := by
    ext ω; simp [erratum3Field_def, e₁]
  have hce0 : ceMeasure[erratum3Field (natCastVec e₀) | prefixLtSigma erratum3Field 0 e₀] =
      fun _ ↦ 0 := by
    have hbot : prefixLtSigma erratum3Field 0 e₀ = ⊥ := by
      rw [prefixLtSigma_def]
      have hemp : dyadicPrefixLt 0 e₀ = ∅ := by
        ext t'
        simp only [mem_dyadicPrefixLt, dyadicProj_zero, Set.mem_empty_iff_false, iff_false]
        exact (not_dyadicLt_iff_dyadicLe _ _).mpr (zero_dyadicLe t')
      rw [hemp, Set.image_empty, fieldSigma_empty]
    rw [hbot, condExp_bot]
    ext ω
    exact integral_erratum3Field (natCastVec e₀)
  have hce1_ae : ceMeasure[erratum3Field (natCastVec e₁) | prefixLtSigma erratum3Field 0 e₁]
      =ᵐ[ceMeasure] ceRadVar := by
    have he₀ : e₀ = 0 := rfl
    have hlt01 : dyadicLt e₀ e₁ := by
      rw [dyadicLt_iff_dyadicLe_not_le, he₀]
      refine ⟨zero_dyadicLe e₁, ?_⟩
      intro hle
      exact hne (he₀ ▸ dyadicLe_antisymm (zero_dyadicLe e₁) hle)
    have hmem : e₀ ∈ dyadicPrefixLt 0 e₁ := by
      simpa [mem_dyadicPrefixLt, dyadicProj_zero] using hlt01
    have hsm : StronglyMeasurable[prefixLtSigma erratum3Field 0 e₁]
        (erratum3Field (natCastVec e₁)) := by
      rw [hX1, ← hX0, prefixLtSigma_def]
      exact stronglyMeasurable_of_mem_fieldSigma erratum3Field
        (Set.mem_image_of_mem natCastVec hmem)
    have hce := condExp_of_stronglyMeasurable
      (prefixLtSigma_le erratum3Field_measurable 0 e₁) hsm
      (Integrable.of_finite (μ := ceMeasure))
    refine EventuallyEq.of_eq ?_
    rw [hce, hX1]
  have hce1 : ceMeasure[erratum3Field (natCastVec e₁) | prefixLtSigma erratum3Field 0 e₁] true =
      1 := by
    rw [eq_of_ae_eq_ceMeasure hce1_ae true, ceRadVar_true]
  have hsum_paper : ∑ k ∈ Finset.range (rectMaxLog N + 2),
      ∑ b ∈ (rectZero N).image (dyadicProj k),
        paperMartingaleDiffAt erratum3Field ceMeasure (rectZero N) k b true = 0 := by
    rw [sum_paperMartingaleDiffAt_eq erratum3Field ceMeasure Finset.Subset.rfl true, hrect,
      Finset.sum_pair hne, integral_erratum3Field, integral_erratum3Field, hce0, hce1, hX0, hX1]
    simp
    norm_num
  have hsum_center : centeredSum ((rectZero N).image natCastVec) erratum3Field ceMeasure true =
      2 := by
    rw [centeredSum_def, Finset.sum_image (fun _ _ _ _ h ↦ natCastVec_injective h), hrect,
      Finset.sum_pair hne, integral_erratum3Field, integral_erratum3Field, hX0, hX1]
    simp
    norm_num
  refine ⟨hsum_paper, hsum_center, fun hae ↦ ?_⟩
  have heq_true := eq_of_ae_eq_ceMeasure hae true
  change (∑ k ∈ Finset.range (rectMaxLog N + 2), ∑ b ∈ (rectZero N).image (dyadicProj k),
    paperMartingaleDiffAt erratum3Field ceMeasure (rectZero N) k b true) =
    centeredSum ((rectZero N).image natCastVec) erratum3Field ceMeasure true at heq_true
  rw [hsum_paper, hsum_center] at heq_true
  norm_num at heq_true

end Erratum3

/-! ### Erratum 4: Uncoupled boundary index in causal 1D Bernoulli fields -/

section Erratum4

/-- Unrepaired causal coupling leaving the boundary innovation `ε_{t_0 - k}` unreplaced (`≤` in
place of `<`). -/
def paperCoupledCausalBernoulliField {Ω E : Type*} (g : (ℕ → E) → ℝ) (ε ε' : ℤ → Ω → E)
    (k : ℤ) (t : Fin 1 → ℤ) (ω : Ω) : ℝ :=
  g (fun s : ℕ ↦ if t 0 - k ≤ t 0 - (s : ℤ) then ε (t 0 - s) ω else ε' (t 0 - s) ω)

theorem paperCoupledCausalBernoulliField_def {Ω E : Type*} (g : (ℕ → E) → ℝ)
    (ε ε' : ℤ → Ω → E) (k : ℤ) (t : Fin 1 → ℤ) (ω : Ω) :
    paperCoupledCausalBernoulliField g ε ε' k t ω =
      g (fun s : ℕ ↦ if t 0 - k ≤ t 0 - (s : ℤ) then ε (t 0 - s) ω else ε' (t 0 - s) ω) := (rfl)

@[simp]
theorem paperCoupledCausalBernoulliField_apply {Ω E : Type*} (g : (ℕ → E) → ℝ)
    (ε ε' : ℤ → Ω → E) (k : ℤ) (t : Fin 1 → ℤ) (ω : Ω) :
    paperCoupledCausalBernoulliField g ε ε' k t ω =
      g (fun s : ℕ ↦ if t 0 - k ≤ t 0 - (s : ℤ) then ε (t 0 - s) ω else ε' (t 0 - s) ω) := (rfl)

/-- Infinite product measure of independent fair coin flips indexed by `Bool × ℤ`. -/
noncomputable def erratum4Measure : Measure ((Bool × ℤ) → Bool) :=
  Measure.infinitePi (fun _ : Bool × ℤ ↦ ceMeasure)

theorem erratum4Measure_def :
    erratum4Measure = Measure.infinitePi (fun _ : Bool × ℤ ↦ ceMeasure) := (rfl)

/-- `erratum4Measure` is a probability measure on `(Bool × ℤ) → Bool`. -/
instance instIsProbabilityMeasureErratum4Measure : IsProbabilityMeasure erratum4Measure := by
  rw [erratum4Measure_def]
  infer_instance

/-- Primary i.i.d. Rademacher innovation sequence `ε_u(ω) = ceRadVar (ω (false, u))`. -/
def erratum4Eps (u : ℤ) (ω : (Bool × ℤ) → Bool) : ℝ := ceRadVar (ω (false, u))

theorem erratum4Eps_def (u : ℤ) (ω : (Bool × ℤ) → Bool) :
    erratum4Eps u ω = ceRadVar (ω (false, u)) := (rfl)

/-- Independent copy Rademacher innovation sequence `ε'_u(ω) = ceRadVar (ω (true, u))`. -/
def erratum4Eps' (u : ℤ) (ω : (Bool × ℤ) → Bool) : ℝ := ceRadVar (ω (true, u))

theorem erratum4Eps'_def (u : ℤ) (ω : (Bool × ℤ) → Bool) :
    erratum4Eps' u ω = ceRadVar (ω (true, u)) := (rfl)

private lemma abs_clamp_le (r : ℝ) : |max (-1) (min 1 r)| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left (-1) (min 1 r), max_le (by norm_num) (min_le_left 1 r)⟩

private lemma clamp_ceRadVar (b : Bool) : max (-1) (min 1 (ceRadVar b)) = ceRadVar b := by
  cases b <;> simp

/-- Bounded measurable two-tap causal filter `g(x) = 2 clamp(x_0) + clamp(x_1)`. -/
def erratum4Filter (x : ℕ → ℝ) : ℝ :=
  2 * max (-1) (min 1 (x 0)) + max (-1) (min 1 (x 1))

theorem erratum4Filter_def (x : ℕ → ℝ) :
    erratum4Filter x = 2 * max (-1) (min 1 (x 0)) + max (-1) (min 1 (x 1)) := (rfl)

private lemma measurable_erratum4Filter : Measurable erratum4Filter :=
  ((measurable_const.mul (measurable_const.max (measurable_const.min (measurable_pi_apply 0)))).add
    (measurable_const.max (measurable_const.min (measurable_pi_apply 1))))

private lemma abs_erratum4Filter_le (x : ℕ → ℝ) : |erratum4Filter x| ≤ 3 := by
  rw [erratum4Filter_def]
  calc |2 * max (-1) (min 1 (x 0)) + max (-1) (min 1 (x 1))|
      ≤ |2 * max (-1) (min 1 (x 0))| + |max (-1) (min 1 (x 1))| := abs_add_le _ _
    _ = 2 * |max (-1) (min 1 (x 0))| + |max (-1) (min 1 (x 1))| := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]
    _ ≤ 2 * 1 + 1 := by linarith [abs_clamp_le (x 0), abs_clamp_le (x 1)]
    _ = 3 := by norm_num

private lemma measurable_erratum4Eps (u : ℤ) : Measurable (erratum4Eps u) :=
  measurable_ceRadVar.comp (measurable_pi_apply (false, u))

private lemma measurable_erratum4Eps' (u : ℤ) : Measurable (erratum4Eps' u) :=
  measurable_ceRadVar.comp (measurable_pi_apply (true, u))

private lemma integral_erratum4Coord (b : Bool × ℤ) :
    ∫ ω, ceRadVar (ω b) ∂erratum4Measure = 0 := by
  have hmap : erratum4Measure.map (fun ω ↦ ω b) = ceMeasure := by
    rw [erratum4Measure_def]
    exact Measure.infinitePi_map_eval (fun _ : Bool × ℤ ↦ ceMeasure) b
  have hint := integral_map (measurable_pi_apply b).aemeasurable
    measurable_ceRadVar.aestronglyMeasurable (μ := erratum4Measure)
  rw [hmap, integral_ceRadVar] at hint
  exact hint.symm

private lemma iIndepFun_erratum4All :
    iIndepFun (fun b : Bool × ℤ ↦ if b.1 then erratum4Eps' b.2 else erratum4Eps b.2)
      erratum4Measure := by
  have heq : (fun b : Bool × ℤ ↦ if b.1 then erratum4Eps' b.2 else erratum4Eps b.2) =
      fun b ω ↦ ceRadVar (ω b) := by
    ext ⟨b1, u⟩ ω
    cases b1 <;> rfl
  rw [heq, erratum4Measure_def]
  exact iIndepFun_infinitePi (P := fun _ : Bool × ℤ ↦ ceMeasure)
    (X := fun _ b ↦ ceRadVar b) (fun _ ↦ measurable_ceRadVar)

private lemma identDistrib_erratum4 (u : ℤ) :
    IdentDistrib (erratum4Eps' u) (erratum4Eps u) erratum4Measure erratum4Measure := by
  refine ⟨(measurable_erratum4Eps' u).aemeasurable, (measurable_erratum4Eps u).aemeasurable, ?_⟩
  have hm1 : erratum4Measure.map (fun ω ↦ ω (true, u)) = ceMeasure := by
    rw [erratum4Measure_def]
    exact Measure.infinitePi_map_eval (fun _ : Bool × ℤ ↦ ceMeasure) (true, u)
  have hm2 : erratum4Measure.map (fun ω ↦ ω (false, u)) = ceMeasure := by
    rw [erratum4Measure_def]
    exact Measure.infinitePi_map_eval (fun _ : Bool × ℤ ↦ ceMeasure) (false, u)
  change erratum4Measure.map (ceRadVar ∘ fun ω ↦ ω (true, u)) =
    erratum4Measure.map (ceRadVar ∘ fun ω ↦ ω (false, u))
  rw [← Measure.map_map measurable_ceRadVar (measurable_pi_apply (true, u)),
    ← Measure.map_map measurable_ceRadVar (measurable_pi_apply (false, u)), hm1, hm2]

private lemma causal_erratum4_eq (t : Fin 1 → ℤ) (ω : (Bool × ℤ) → Bool) :
    causalBernoulliField erratum4Filter erratum4Eps t ω =
      2 * erratum4Eps (t 0) ω + erratum4Eps (t 0 - 1) ω := by
  rw [causalBernoulliField_apply, erratum4Filter_def]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one, erratum4Eps_def, clamp_ceRadVar]

private lemma condExp_erratum4Eps_one_ae_zero (m : MeasurableSpace ((Bool × ℤ) → Bool))
    (hm : m ≤ epsPastSigma erratum4Eps 0) :
    erratum4Measure[erratum4Eps 1 | m] =ᵐ[erratum4Measure] 0 := by
  let η : Bool × ℤ → ((Bool × ℤ) → Bool) → ℝ :=
    fun b ↦ if b.1 then erratum4Eps' b.2 else erratum4Eps b.2
  have hη : ∀ b, @Measurable _ _ MeasurableSpace.pi _ (η b) := fun ⟨b1, u⟩ ↦ by
    cases b1 <;> [exact measurable_erratum4Eps u; exact measurable_erratum4Eps' u]
  let S : Set (Bool × ℤ) := {(false, 1)}
  let T : Set (Bool × ℤ) := {b | b.1 = false ∧ b.2 ≤ 0}
  have hST : Disjoint S T := Set.disjoint_left.mpr fun b hbS ⟨_, hle⟩ ↦ by
    rw [Set.mem_singleton_iff.mp hbS] at hle
    omega
  have hmS_le : fieldSigma η S ≤ MeasurableSpace.pi :=
    fieldSigma_le (mΩ := MeasurableSpace.pi) fun b _ ↦ hη b
  have hm_le : m ≤ MeasurableSpace.pi :=
    hm.trans (epsPastSigma_le (mΩ := MeasurableSpace.pi) measurable_erratum4Eps 0)
  have hm_le_mT : m ≤ fieldSigma η T := hm.trans (by
    rw [epsPastSigma_def, fieldSigma_def]
    refine iSup₂_le fun u hu ↦ ?_
    have hmem : (false, u) ∈ T := ⟨rfl, hu⟩
    exact le_iSup_of_le (false, u) (le_iSup_of_le hmem le_rfl))
  have hfS : StronglyMeasurable[fieldSigma η S] (erratum4Eps 1) := by
    have hmem : (false, (1 : ℤ)) ∈ S := Set.mem_singleton _
    exact stronglyMeasurable_of_mem_fieldSigma η hmem
  have hindST : Indep (_mΩ := MeasurableSpace.pi) (fieldSigma η S) (fieldSigma η T)
      erratum4Measure := by
    rw [fieldSigma_def, fieldSigma_def]
    exact indep_iSup_of_disjoint (_mΩ := MeasurableSpace.pi)
      (fun b ↦ @Measurable.comap_le _ _ MeasurableSpace.pi _ _ (hη b))
      iIndepFun_erratum4All.iIndep hST
  have hind : Indep (_mΩ := MeasurableSpace.pi) (fieldSigma η S) m erratum4Measure :=
    indep_of_indep_of_le_right (_mΩ := MeasurableSpace.pi) hindST hm_le_mT
  have hsf : SigmaFinite (erratum4Measure.trim hm_le) :=
    (@isFiniteMeasure_trim _ m MeasurableSpace.pi erratum4Measure hm_le inferInstance).toSigmaFinite
  have hce := @condExp_indep_eq ((Bool × ℤ) → Bool) ℝ _ _ _ (fieldSigma η S) m MeasurableSpace.pi
    erratum4Measure (erratum4Eps 1) hmS_le hm_le hsf hfS hind
  filter_upwards [hce] with ω hω
  rw [hω, show ∫ ω', erratum4Eps 1 ω' ∂erratum4Measure = 0 from integral_erratum4Coord (false, 1)]
  rfl

/-- Leaving the boundary index `ε_{t_0 - k}` uncoupled in `paperCoupledCausalBernoulliField`
violates both L744–745 and the combined bound of Section 3.2 at `t = 1, k = 1, p = 2` under all
standing causal Bernoulli assumptions. -/
theorem erratum4_uncoupled_zero_index_fails :
    let X := causalBernoulliField erratum4Filter erratum4Eps
    let t₁ : Fin 1 → ℤ := fun _ ↦ 1
    (Measurable erratum4Filter ∧ ∀ x, |erratum4Filter x| ≤ 3) ∧
    ((∀ u, Measurable (erratum4Eps u)) ∧ (∀ u, Measurable (erratum4Eps' u)) ∧
      iIndepFun (fun b : Bool × ℤ ↦ if b.1 then erratum4Eps' b.2 else erratum4Eps b.2)
        erratum4Measure ∧
      ∀ u, IdentDistrib (erratum4Eps' u) (erratum4Eps u) erratum4Measure erratum4Measure) ∧
    (∀ t, MemLp (X t) (ENNReal.ofReal 2) erratum4Measure) ∧
    lpNorm (fun ω ↦ X t₁ ω -
        paperCoupledCausalBernoulliField erratum4Filter erratum4Eps erratum4Eps' 1 t₁ ω)
      (ENNReal.ofReal 2) erratum4Measure = 0 ∧
    lpNorm (fun ω ↦ erratum4Measure[X t₁ | epsPastSigma erratum4Eps 0] ω -
        ∫ ω', X t₁ ω' ∂erratum4Measure) (ENNReal.ofReal 2) erratum4Measure = 1 ∧
    lpNorm (fun ω ↦ erratum4Measure[X t₁ | orthantComplSigma X t₁ 1] ω -
        ∫ ω', X t₁ ω' ∂erratum4Measure) (ENNReal.ofReal 2) erratum4Measure = 1 := by
  intro X t₁
  have hmemX : ∀ t, MemLp (X t) (ENNReal.ofReal 2) erratum4Measure := fun t ↦
    MemLp.of_bound (measurable_causalBernoulliField measurable_erratum4Filter
      measurable_erratum4Eps t).aestronglyMeasurable 3
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        dsimp only [X]
        rw [causalBernoulliField_apply]
        exact abs_erratum4Filter_le (fun s ↦ erratum4Eps (t 0 - s) ω))
  have hint_eps : ∀ u, Integrable (erratum4Eps u) erratum4Measure := fun u ↦
    memLp_one_iff_integrable.mp (MemLp.of_bound (measurable_erratum4Eps u).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, erratum4Eps_def, abs_ceRadVar]))
  have haesm0 : AEStronglyMeasurable (erratum4Eps 0) erratum4Measure :=
    (measurable_erratum4Eps 0).aestronglyMeasurable
  have hintXt₁ : ∫ ω', X t₁ ω' ∂erratum4Measure = 0 := by
    have heq : X t₁ = fun ω ↦ 2 * erratum4Eps 1 ω + erratum4Eps 0 ω :=
      funext fun ω ↦ by simpa [X, t₁] using causal_erratum4_eq t₁ ω
    rw [heq, integral_add ((hint_eps 1).const_mul 2) (hint_eps 0), integral_const_mul,
      show ∫ ω', erratum4Eps 1 ω' ∂erratum4Measure = 0 from integral_erratum4Coord (false, 1),
      show ∫ ω', erratum4Eps 0 ω' ∂erratum4Measure = 0 from integral_erratum4Coord (false, 0)]
    ring
  have hcoupled_eq :
      (fun ω ↦ X t₁ ω -
        paperCoupledCausalBernoulliField erratum4Filter erratum4Eps erratum4Eps' 1 t₁ ω) = 0 := by
    ext ω
    simp [X, t₁, erratum4Filter_def]
  have hXt₁_sum : X t₁ = (2 : ℝ) • erratum4Eps 1 + erratum4Eps 0 :=
    funext fun ω ↦ by simpa [X, t₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      causal_erratum4_eq t₁ ω
  have hce_eval : ∀ (m : MeasurableSpace ((Bool × ℤ) → Bool)),
      m ≤ epsPastSigma erratum4Eps 0 → StronglyMeasurable[m] (erratum4Eps 0) →
      lpNorm (m0 := MeasurableSpace.pi) (fun ω ↦
          erratum4Measure[X t₁ | m] ω - ∫ ω', X t₁ ω' ∂erratum4Measure)
        (ENNReal.ofReal 2) erratum4Measure = 1 := by
    intro m hm hsm0
    have hm_pi : m ≤ MeasurableSpace.pi :=
      hm.trans (epsPastSigma_le (mΩ := MeasurableSpace.pi) measurable_erratum4Eps 0)
    have hce1 := condExp_erratum4Eps_one_ae_zero m hm
    have hce0 : erratum4Measure[erratum4Eps 0 | m] = erratum4Eps 0 :=
      condExp_of_stronglyMeasurable (m₀ := MeasurableSpace.pi) hm_pi hsm0 (hint_eps 0)
    have hadd := condExp_add (m₀ := MeasurableSpace.pi) ((hint_eps 1).smul (2 : ℝ))
      (hint_eps 0) m (μ := erratum4Measure)
    have hsmul := condExp_smul (m₀ := MeasurableSpace.pi) (2 : ℝ) (erratum4Eps 1) m
      (μ := erratum4Measure)
    have hae : (fun ω ↦ erratum4Measure[X t₁ | m] ω - ∫ ω', X t₁ ω' ∂erratum4Measure)
        =ᵐ[erratum4Measure] erratum4Eps 0 := by
      filter_upwards [hadd, hsmul, hce1] with ω h1 h2 h3
      rw [hintXt₁, sub_zero, hXt₁_sum, h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul,
        h3, Pi.zero_apply, mul_zero, zero_add, hce0]
    rw [lpNorm_congr_ae (mΩ := MeasurableSpace.pi) hae]
    exact @lpNorm_abs_const_eq _ MeasurableSpace.pi erratum4Measure inferInstance _ haesm0
      2 1 (by norm_num) (by norm_num) fun ω ↦ abs_ceRadVar (ω (false, 0))
  have horth_le : orthantComplSigma X t₁ (1 : ℝ) ≤ epsPastSigma erratum4Eps 0 := by
    simpa [t₁] using orthantComplSigma_causalBernoulliField_le measurable_erratum4Filter
      erratum4Eps t₁ 1
  have hsm_orth : StronglyMeasurable[orthantComplSigma X t₁ 1] (erratum4Eps 0) := by
    let u₀ : Fin 1 → ℤ := fun _ ↦ 0
    let signRec : ℝ → ℝ := fun r ↦ if 0 < r then 1 else -1
    have hsign_m : Measurable signRec :=
      Measurable.ite measurableSet_Ioi measurable_const measurable_const
    have hu₀_mem : ∃ i : Fin 1, (1 : ℝ) ≤ (t₁ i : ℝ) - (u₀ i : ℝ) := ⟨0, by simp [t₁, u₀]⟩
    have hXu₀_m : Measurable[orthantComplSigma X t₁ 1] (X u₀) := by
      rw [orthantComplSigma_def, fieldSigma_def]
      exact Measurable.of_comap_le (le_iSup_of_le u₀ (le_iSup_of_le hu₀_mem le_rfl))
    have hrec : erratum4Eps 0 = signRec ∘ X u₀ := by
      ext ω
      have hval := causal_erratum4_eq u₀ ω
      simp only [Function.comp_apply]
      change erratum4Eps 0 ω = signRec (causalBernoulliField erratum4Filter erratum4Eps u₀ ω)
      rw [hval]
      dsimp only [u₀, signRec]
      cases h0 : ω (false, 0) <;> cases hm1 : ω (false, -1) <;>
        simp [erratum4Eps_def, h0, hm1] <;> norm_num
    rw [hrec]
    exact (@Measurable.comp _ _ _ (orthantComplSigma X t₁ 1) _ _ signRec (X u₀)
      hsign_m hXu₀_m).stronglyMeasurable
  refine ⟨⟨measurable_erratum4Filter, abs_erratum4Filter_le⟩,
    ⟨measurable_erratum4Eps, measurable_erratum4Eps', iIndepFun_erratum4All, identDistrib_erratum4⟩,
    hmemX, ?_, hce_eval _ le_rfl (measurable_eps_of_le erratum4Eps le_rfl).stronglyMeasurable,
    hce_eval _ horth_le hsm_orth⟩
  rw [hcoupled_eq, lpNorm_zero]

end Erratum4

/-! ### Erratum 5: Omitted shell-cardinality factor in Dedecker comparison for `d ≥ 2` -/

section Erratum5

/-- Two-dimensional `1`-dependent field equal to `ceRadVar` on `{0, 1}^2` and `0` elsewhere. -/
def erratum5Field (t : Fin 2 → ℤ) (ω : Bool) : ℝ :=
  if (t 0 = 0 ∨ t 0 = 1) ∧ (t 1 = 0 ∨ t 1 = 1) then ceRadVar ω else 0

theorem erratum5Field_def (t : Fin 2 → ℤ) (ω : Bool) :
    erratum5Field t ω =
      if (t 0 = 0 ∨ t 0 = 1) ∧ (t 1 = 0 ∨ t 1 = 1) then ceRadVar ω else 0 := (rfl)

private lemma measurable_erratum5Field (t : Fin 2 → ℤ) : Measurable (erratum5Field t) :=
  Measurable.of_discrete

private lemma memLp_erratum5Field (t : Fin 2 → ℤ) (p : ℝ≥0∞) :
    MemLp (erratum5Field t) p ceMeasure :=
  MemLp.of_bound (measurable_erratum5Field t).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, erratum5Field_def]
      split_ifs <;> simp [abs_ceRadVar])

private lemma integral_erratum5Field (t : Fin 2 → ℤ) :
    ∫ ω, erratum5Field t ω ∂ceMeasure = 0 := by
  dsimp only [erratum5Field]
  split_ifs
  · exact integral_ceRadVar
  · simp

/-- `erratum5Field` satisfies centered two-sided weak dependence `IsWeakDepBall` at `p = 2` with
`M = 1` and `1`-dependent profile `oneDepPhi`. -/
theorem erratum5_isWeakDepBall :
    IsWeakDepBall erratum5Field ceMeasure (ENNReal.ofReal 2) 1 oneDepPhi := by
  rw [isWeakDepBall_def]
  refine ⟨measurable_erratum5Field, fun t ↦ memLp_erratum5Field t (ENNReal.ofReal 2),
    antitoneOn_oneDepPhi, oneDepPhi_zero, fun t r _ ↦ ?_⟩
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by norm_num)
  by_cases hr1 : r ≤ 1
  · rw [oneDepPhi_apply, ite_eq_left_iff.mpr fun h ↦ absurd hr1 h, mul_one]
    have hcontr := lpNorm_condExp_sub_integral_le
      (ballComplSigma_le measurable_erratum5Field t r) hp1
      (memLp_erratum5Field t (ENNReal.ofReal 2))
    refine hcontr.trans ?_
    rw [integral_erratum5Field t]
    simp only [sub_zero]
    by_cases ht : (t 0 = 0 ∨ t 0 = 1) ∧ (t 1 = 0 ∨ t 1 = 1)
    · have hX : erratum5Field t = ceRadVar := funext fun ω ↦ by simp [erratum5Field_def, ht]
      rw [hX, lpNorm_abs_const_eq measurable_ceRadVar.aestronglyMeasurable
        (by norm_num) (by norm_num) abs_ceRadVar]
    · have hX : erratum5Field t = 0 := funext fun ω ↦ by simp [erratum5Field_def, ht]
      rw [hX, lpNorm_zero]
      norm_num
  · rw [oneDepPhi_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hr1, mul_zero,
      integral_erratum5Field t]
    simp only [sub_zero]
    have hr_gt1 : 1 < r := lt_of_not_ge hr1
    by_cases ht : (t 0 = 0 ∨ t 0 = 1) ∧ (t 1 = 0 ∨ t 1 = 1)
    · have hbot : ballComplSigma erratum5Field t r = ⊥ := by
        rw [ballComplSigma_def, fieldSigma_def]
        refine eq_bot_iff.mpr (iSup₂_le fun u ⟨i, hi⟩ ↦ ?_)
        have hu_not : ¬ ((u 0 = 0 ∨ u 0 = 1) ∧ (u 1 = 0 ∨ u 1 = 1)) := by
          intro hu
          fin_cases i <;> dsimp at hi
          · rcases ht.1 with ht0 | ht0 <;> rcases hu.1 with hu0 | hu0 <;>
              (rw [ht0, hu0] at hi; norm_num at hi; linarith)
          · rcases ht.2 with ht1 | ht1 <;> rcases hu.2 with hu1 | hu1 <;>
              (rw [ht1, hu1] at hi; norm_num at hi; linarith)
        have hu0 : erratum5Field u = fun _ ↦ 0 := funext fun ω ↦ by simp [erratum5Field_def, hu_not]
        rw [hu0, MeasurableSpace.comap_const]
      rw [hbot, condExp_bot, integral_erratum5Field t,
        show (fun _ : Bool ↦ (0 : ℝ)) = 0 from rfl, lpNorm_zero]
    · have hX : erratum5Field t = 0 := funext fun ω ↦ by simp [erratum5Field_def, ht]
      rw [hX, condExp_zero, lpNorm_zero]

/-- On `d = 2, n = 1, p = 2`, `erratum5Field` satisfies all standing assumptions of Section 3.3
(`IsWeakDepBall`, centering, summability), yet the left-hand side of L805 evaluates to `4` while
L810's right-hand side omitting `lexShellCard 2 r` evaluates to `√8 < 4`. -/
theorem erratum5_shell_factor_missing :
    IsWeakDepBall erratum5Field ceMeasure (ENNReal.ofReal 2) 1 oneDepPhi ∧
    (∀ u, ∫ ω, erratum5Field u ω ∂ceMeasure = 0) ∧
    Summable (fun r : ℕ ↦ if r = 0 then (0 : ℝ) else (r : ℝ) ^ (2 - 1) * oneDepPhi r) ∧
    Real.sqrt (2 * 2 * ∑ t ∈ rectOne (fun _ : Fin 2 ↦ 1),
        dedeckerCoeff erratum5Field ceMeasure (ENNReal.ofReal (2 / 2)) t) = 4 ∧
    1 * Real.sqrt (2 * 2 * (((1 : ℕ) : ℝ) ^ 2 *
        (1 + ∑' r : ℕ, if r = 0 then 0 else (r : ℝ) ^ (2 - 1) * oneDepPhi r))) =
      Real.sqrt 8 ∧
    ¬ (Real.sqrt (2 * 2 * ∑ t ∈ rectOne (fun _ : Fin 2 ↦ 1),
          dedeckerCoeff erratum5Field ceMeasure (ENNReal.ofReal (2 / 2)) t) ≤
        1 * Real.sqrt (2 * 2 * (((1 : ℕ) : ℝ) ^ 2 *
          (1 + ∑' r : ℕ, if r = 0 then 0 else (r : ℝ) ^ (2 - 1) * oneDepPhi r)))) := by
  let fR : ℕ → ℝ := fun r ↦ if r = 0 then 0 else (r : ℝ) ^ (2 - 1) * oneDepPhi r
  have hfR_zero : ∀ r : ℕ, r ≠ 1 → fR r = 0 := fun r hr ↦ by
    dsimp [fR]
    by_cases h0 : r = 0
    · simp [h0]
    · have hr2 : 2 ≤ r := by omega
      have hgt : ¬ ((r : ℝ) ≤ 1) := by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        linarith
      simp [h0, oneDepPhi_apply, hgt]
  have hsumR : Summable fR := summable_of_ne_finset_zero (s := {1}) fun r hr ↦
    hfR_zero r (Finset.mem_singleton.not.mp hr)
  have htsumR : ∑' r : ℕ, fR r = 1 := by
    rw [tsum_eq_single 1 hfR_zero]
    simp [fR, oneDepPhi_apply]
  let t₁ : Fin 2 → ℤ := fun _ ↦ 1
  have hrect : rectOne (fun _ : Fin 2 ↦ 1) = {t₁} := by
    ext t
    simp only [mem_rectOne, Finset.mem_singleton, funext_iff, Fin.forall_fin_two, t₁]
    omega
  let u₀₀ : Fin 2 → ℤ := ![0, 0]
  let u₀₁ : Fin 2 → ℤ := ![0, 1]
  let u₁₀ : Fin 2 → ℤ := ![1, 0]
  have hlex₀₀ : lexLt u₀₀ t₁ :=
    (lexLt_def _ _).mpr ⟨0, fun _ hj ↦ absurd hj (Nat.not_lt_zero _), by simp [u₀₀, t₁]⟩
  have hlex₀₁ : lexLt u₀₁ t₁ :=
    (lexLt_def _ _).mpr ⟨0, fun _ hj ↦ absurd hj (Nat.not_lt_zero _), by simp [u₀₁, t₁]⟩
  have hlex₁₀ : lexLt u₁₀ t₁ :=
    (lexLt_def _ _).mpr ⟨1, fun j hj ↦ by
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0; simp [u₁₀, t₁], by simp [u₁₀, t₁]⟩
  let k₀₀ : {u : Fin 2 → ℤ // lexLt u t₁} := ⟨u₀₀, hlex₀₀⟩
  let k₀₁ : {u : Fin 2 → ℤ // lexLt u t₁} := ⟨u₀₁, hlex₀₁⟩
  let k₁₀ : {u : Fin 2 → ℤ // lexLt u t₁} := ⟨u₁₀, hlex₁₀⟩
  let S : Finset {u : Fin 2 → ℤ // lexLt u t₁} := {k₀₀, k₀₁, k₁₀}
  have hdistS : ∀ k ∈ S, linfDist k.1 t₁ = 1 := by
    intro k hk
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · rw [linfDist_def]
      refine le_antisymm (Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [k₀₀, u₀₀, t₁]) ?_
      simp [k₀₀, u₀₀, t₁]
    · rw [linfDist_def]
      refine le_antisymm (Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [k₀₁, u₀₁, t₁]) ?_
      simp [k₀₁, u₀₁, t₁]
    · rw [linfDist_def]
      refine le_antisymm (Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [k₁₀, u₁₀, t₁]) ?_
      simp [k₁₀, u₁₀, t₁]
  have hce_rad : ceMeasure[erratum5Field t₁ | fieldSigma erratum5Field (lexBallCompl t₁ 1)] =
      ceRadVar := by
    have hXt₁ : erratum5Field t₁ = ceRadVar := funext fun ω ↦ by simp [erratum5Field_def, t₁]
    have hXu₀₀ : erratum5Field u₀₀ = ceRadVar := funext fun ω ↦ by simp [erratum5Field_def, u₀₀]
    have hmem : u₀₀ ∈ lexBallCompl t₁ 1 := mem_lexBallCompl.mpr ⟨hlex₀₀, 0, by simp [u₀₀, t₁]⟩
    have hsm : StronglyMeasurable[fieldSigma erratum5Field (lexBallCompl t₁ 1)]
        (erratum5Field t₁) := by
      rw [hXt₁, ← hXu₀₀]
      exact stronglyMeasurable_of_mem_fieldSigma erratum5Field hmem
    rw [condExp_of_stronglyMeasurable
      (fieldSigma_le (fun u _ ↦ measurable_erratum5Field u)) hsm
      (Integrable.of_finite (μ := ceMeasure)), hXt₁]
  let term : {u : Fin 2 → ℤ // lexLt u t₁} → ℝ := fun k ↦
    lpNorm (fun ω ↦ erratum5Field k.1 ω *
      ceMeasure[erratum5Field t₁ |
        fieldSigma erratum5Field (lexBallCompl t₁ (linfDist k.1 t₁ : ℝ))] ω)
      (ENNReal.ofReal (2 / 2)) ceMeasure
  have hterm_S : ∀ k ∈ S, term k = 1 := by
    intro k hk
    have hd := hdistS k hk
    have hXk : erratum5Field k.1 = ceRadVar := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;>
        (ext ω; simp [erratum5Field_def, k₀₀, k₀₁, k₁₀, u₀₀, u₀₁, u₁₀])
    dsimp [term]
    rw [hd, Nat.cast_one, hce_rad, hXk]
    exact lpNorm_abs_const_eq (measurable_ceRadVar.mul measurable_ceRadVar).aestronglyMeasurable
      (by norm_num) (by norm_num) fun ω ↦ by cases ω <;> simp
  have hterm_out : ∀ k, k ∉ S → term k = 0 := by
    intro k hk
    have hnot : ¬ ((k.1 0 = 0 ∨ k.1 0 = 1) ∧ (k.1 1 = 0 ∨ k.1 1 = 1)) := by
      intro h01
      apply hk
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, funext_iff,
        Fin.forall_fin_two, k₀₀, k₀₁, k₁₀, u₀₀, u₀₁, u₁₀]
      rcases h01.1 with h0 | h0 <;> rcases h01.2 with h1 | h1
      · left; exact ⟨h0, h1⟩
      · right; left; exact ⟨h0, h1⟩
      · right; right; exact ⟨h0, h1⟩
      · exfalso
        have heq : k.1 = t₁ := funext fun i ↦ by fin_cases i <;> [exact h0; exact h1]
        have hklt := k.2
        rw [heq] at hklt
        exact lexLt_irrefl t₁ hklt
    have hXk : erratum5Field k.1 = 0 := funext fun ω ↦ by simp [erratum5Field_def, hnot]
    dsimp [term]
    rw [hXk]
    simp only [Pi.zero_apply, zero_mul]
    rw [show (fun _ : Bool ↦ (0 : ℝ)) = 0 from rfl, lpNorm_zero]
  have hcardS : S.card = 3 := by
    have h01 : k₀₀ ≠ k₀₁ := fun h ↦ by
      have := congrFun (congrArg Subtype.val h) 1
      simp [k₀₀, k₀₁, u₀₀, u₀₁] at this
    have h02 : k₀₀ ≠ k₁₀ := fun h ↦ by
      have := congrFun (congrArg Subtype.val h) 0
      simp [k₀₀, k₁₀, u₀₀, u₁₀] at this
    have h12 : k₀₁ ≠ k₁₀ := fun h ↦ by
      have := congrFun (congrArg Subtype.val h) 0
      simp [k₀₁, k₁₀, u₀₁, u₁₀] at this
    simp [S, h01, h02, h12]
  have hded : dedeckerCoeff erratum5Field ceMeasure (ENNReal.ofReal (2 / 2)) t₁ = 4 := by
    rw [dedeckerCoeff_def]
    have hdiag :
        lpNorm (fun ω ↦ erratum5Field t₁ ω ^ 2) (ENNReal.ofReal (2 / 2)) ceMeasure = 1 := by
      have hXt₁ : (fun ω ↦ erratum5Field t₁ ω ^ 2) = fun ω ↦ ceRadVar ω ^ 2 :=
        funext fun ω ↦ by simp [erratum5Field_def, t₁]
      rw [hXt₁]
      exact lpNorm_abs_const_eq (measurable_ceRadVar.pow_const 2).aestronglyMeasurable
        (by norm_num) (by norm_num) fun ω ↦ by cases ω <;> norm_num
    have htsum : ∑' k : {u : Fin 2 → ℤ // lexLt u t₁}, term k = 3 := by
      rw [tsum_eq_sum hterm_out, Finset.sum_congr rfl hterm_S, Finset.sum_const, hcardS]
      norm_num
    change lpNorm (fun ω ↦ erratum5Field t₁ ω ^ 2) (ENNReal.ofReal (2 / 2)) ceMeasure +
      (∑' k : {u : Fin 2 → ℤ // lexLt u t₁}, term k) = 4
    rw [hdiag, htsum]
    norm_num
  have hlhs : Real.sqrt (2 * 2 * ∑ t ∈ rectOne (fun _ : Fin 2 ↦ 1),
      dedeckerCoeff erratum5Field ceMeasure (ENNReal.ofReal (2 / 2)) t) = 4 := by
    rw [hrect, Finset.sum_singleton, hded, show (2 : ℝ) * 2 * 4 = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hrhs :
      1 * Real.sqrt (2 * 2 * (((1 : ℕ) : ℝ) ^ 2 * (1 + ∑' r : ℕ, fR r))) = Real.sqrt 8 := by
    rw [htsumR, one_mul]
    congr 1
    norm_num
  refine ⟨erratum5_isWeakDepBall, integral_erratum5Field, hsumR, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  intro hle
  have h8 : (4 : ℝ) ^ 2 ≤ (Real.sqrt 8) ^ 2 := pow_le_pow_left₀ (by norm_num) hle 2
  rw [Real.sq_sqrt (by norm_num)] at h8
  norm_num at h8

end Erratum5

end Papers.arxiv_2306_16403
