module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Colombo, I. Sabadini, D. C. Struppa, A.
   Yger, "Analyticity and supershift with irregular sampling", arXiv:2312.05089,
   https://arxiv.org/abs/2312.05089. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05089.EntireSupershift

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Lagrange–Hermite Irregular Sampling and Exponential-Type Convergence

Formalizes Section 2, Theorem 2.6 and Theorem 2.7 of
F. Colombo, I. Sabadini, D. C. Struppa, and A. Yger, *Analyticity and supershift with irregular
sampling* (`arXiv:2312.05089`):

1. **Exponential-type convergence of Lagrange–Hermite interpolants**:
   `lagrangeTrigPoly_tendstoUniformlyInExpC` (Theorem 2.6), proved via Hermite–Walsh circular
   error bounds and power-moment reproduction from `PaperLib.Analysis.Complex.EntireLagrange`.
2. **Supershift for entire restrictions under irregular Lagrange–Hermite sampling**:
   `entire_restriction_lagrange_hasTCSP` (Theorem 2.7).

## Main declarations

* `lagrangeTrigPoly_tendstoUniformlyInExpC`: Theorem 2.6.
* `continuous_lagrangeCoeff`, `lagrangeTrigPoly_isSuperoscillating`: superoscillation of
  Lagrange–Hermite sequences.
* `entire_restriction_lagrange_hasTCSP`: Theorem 2.7.

## Source correspondence

In `main.tex` (`arXiv:2312.05089`):

* Section 2 — `lagrangeTrigPoly_isSuperoscillating`.
* Section 2, Theorem 2.6 — `lagrangeTrigPoly_tendstoUniformlyInExpC`.
* Section 2, Theorem 2.7 — `entire_restriction_lagrange_hasTCSP`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2312_05089

/-- For any frequency array $H$ with $\nu(N) = N$ and distinct nodes in each row, the
Lagrange–Hermite interpolants $z \mapsto T_{H, n+1}^{\mathrm{Lag}}[a](z)$ converge in
$\mathrm{Exp}(\mathbb{C})$ towards $z \mapsto e^{i a z}$, locally uniformly with respect to
$a \in \mathbb{R}$. -/
theorem lagrangeTrigPoly_tendstoUniformlyInExpC {H : FreqArray}
    (hH_deg : ∀ n : ℕ, H.deg n = n + 1) (hH_inj : ∀ n : ℕ, Function.Injective (H.freq n))
    {KR : Set ℝ} (hKR : IsCompact KR) :
    TendstoUniformlyInExpC
      (fun n (a : KR) (z : ℂ) ↦ lagrangeTrigPoly H n a.1 z)
      (fun a z ↦ Complex.exp (Complex.I * (a.1 : ℂ) * z)) := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hKR.isBounded
  let Ma : ℝ := max M₀ 1
  have hMa_ge1 : 1 ≤ Ma := le_max_right M₀ 1
  have ha_le : ∀ a : KR, |a.1| ≤ Ma := fun a ↦ by
    have h := (hM₀ a.1 a.2).trans (le_max_left M₀ 1)
    rwa [Real.norm_eq_abs] at h
  have hwalsh : ∀ n (a : KR) (z : ℂ),
      ‖Complex.exp (Complex.I * (a.1 : ℂ) * z) - lagrangeTrigPoly H n a.1 z‖ ≤
        ((Ma + 2) / 2) * Real.exp ((Ma + 2) * ‖z‖) := by
    intro n a z
    let ζ : Fin (H.deg n + 1) → ℂ := fun ν ↦ (H.freq n ν : ℂ)
    have hζ_inj : Function.Injective ζ := Complex.ofReal_injective.comp (hH_inj n)
    have hζ_bdd : ∀ ν, ‖ζ ν - 0‖ ≤ 1 := fun ν ↦ by
      rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact H.mem_Icc n ν
    have ha_norm : ‖(a.1 : ℂ) - 0‖ ≤ Ma := by
      rw [sub_zero, Complex.norm_real, Real.norm_eq_abs]
      exact ha_le a
    have hR : Ma < Ma + 2 := by linarith
    have h1R : (1 : ℝ) < Ma + 2 := by linarith
    have hM_nn : 0 ≤ Real.exp ((Ma + 2) * ‖z‖) := (Real.exp_pos _).le
    have hsp : ∀ w ∈ sphere (0 : ℂ) (Ma + 2),
        ‖Complex.exp (Complex.I * w * z)‖ ≤ Real.exp ((Ma + 2) * ‖z‖) := by
      intro w hw
      rw [mem_sphere_iff_norm, sub_zero] at hw
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc
        (Complex.I * w * z).re ≤ ‖Complex.I * w * z‖ := Complex.re_le_norm _
        _ = ‖w‖ * ‖z‖ := by rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
        _ = (Ma + 2) * ‖z‖ := by rw [hw]
    have hdiff_f : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp (Complex.I * w * z)) univ := by
      fun_prop
    have herr := Complex.norm_sub_sum_cramerWeight_le_of_sphere_le isOpen_univ hdiff_f
      h1R hR hM_nn (subset_univ _) hζ_inj hζ_bdd ha_norm hsp
    have hlag_eq :
        (∑ ν : Fin (H.deg n + 1),
          Lagrange.cramerWeight ζ (a.1 : ℂ) ν * Complex.exp (Complex.I * ζ ν * z)) =
        lagrangeTrigPoly H n a.1 z := by
      simp_rw [lagrangeTrigPoly_def, lagrangeCoeff_def]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      have hmap := Lagrange.map_cramerWeight Complex.ofRealHom (H.freq n) a.1 ν
      simp [ζ, Complex.ofRealHom_eq_coe] at hmap ⊢
    rw [hlag_eq] at herr
    have hratio : (Ma + 1) / ((Ma + 2) - 1) = 1 := by
      have hne : (Ma + 2) - 1 ≠ 0 := by linarith
      field_simp [hne]
      ring
    have hdenom : (Ma + 2) - Ma = 2 := by ring
    rw [hratio, one_pow, mul_one, hdenom] at herr
    exact herr
  refine ⟨?_, ?_, ?_⟩
  · intro n a
    simp_rw [lagrangeTrigPoly_def]
    refine Differentiable.fun_sum fun ν _ ↦ by fun_prop
  · refine ⟨(Ma + 2) / 2 + 1, by positivity, Ma + 2, by positivity, fun n a z ↦ ?_⟩
    have hw := hwalsh n a z
    have hexp_le : ‖Complex.exp (Complex.I * (a.1 : ℂ) * z)‖ ≤ Real.exp ((Ma + 2) * ‖z‖) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc
        (Complex.I * (a.1 : ℂ) * z).re ≤ ‖Complex.I * (a.1 : ℂ) * z‖ := Complex.re_le_norm _
        _ = |a.1| * ‖z‖ := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (Ma + 2) * ‖z‖ := by
            have := ha_le a
            gcongr
            linarith
    calc
      ‖lagrangeTrigPoly H n a.1 z‖
          ≤ ‖Complex.exp (Complex.I * (a.1 : ℂ) * z)‖ +
              ‖Complex.exp (Complex.I * (a.1 : ℂ) * z) - lagrangeTrigPoly H n a.1 z‖ := by
            simpa [sub_eq_add_neg] using norm_sub_le (Complex.exp (Complex.I * (a.1 : ℂ) * z))
              (Complex.exp (Complex.I * (a.1 : ℂ) * z) - lagrangeTrigPoly H n a.1 z)
      _ ≤ Real.exp ((Ma + 2) * ‖z‖) + ((Ma + 2) / 2) * Real.exp ((Ma + 2) * ‖z‖) :=
            add_le_add hexp_le hw
      _ = ((Ma + 2) / 2 + 1) * Real.exp ((Ma + 2) * ‖z‖) := by ring
  · intro KC hKC
    obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp hKC.isBounded
    let r : ℝ := max M₁ 1
    have hr_ge1 : 1 ≤ r := le_max_right M₁ 1
    have hz_le : ∀ z ∈ KC, ‖z‖ ≤ r := fun z hz ↦ (hM₁ z hz).trans (le_max_left M₁ 1)
    let Mg : ℝ := ((Ma + 2) / 2) * Real.exp ((Ma + 2) * (2 * r))
    have hMg_pos : 0 < Mg := by positivity
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hgeom : Tendsto (fun n : ℕ ↦ 2 * Mg * (1 / 2 : ℝ) ^ (n + 2)) atTop (nhds 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [mul_zero] using ((hpow.comp (tendsto_add_atTop_nat 2)).const_mul (2 * Mg))
    filter_upwards [(tendsto_order.mp hgeom).2 δ hδ] with n hn ⟨a, z⟩ haz
    rw [dist_eq_norm, norm_sub_rev]
    dsimp only
    let g : ℂ → ℂ := fun w ↦ lagrangeTrigPoly H n a.1 w - Complex.exp (Complex.I * (a.1 : ℂ) * w)
    have hg_diff : Differentiable ℂ g := by
      dsimp [g]
      simp_rw [lagrangeTrigPoly_def]
      refine (Differentiable.fun_sum fun ν _ ↦ by fun_prop).sub (by fun_prop)
    have hg_sphere : ∀ w ∈ sphere (0 : ℂ) (2 * r), ‖g w‖ ≤ Mg := by
      intro w hw
      rw [mem_sphere_iff_norm, sub_zero] at hw
      dsimp [g]
      rw [norm_sub_rev]
      exact (hwalsh n a w).trans (by rw [hw])
    have hg_deriv_zero : ∀ κ ≤ H.deg n, iteratedDeriv κ g 0 = 0 := by
      intro κ hκ
      have hg1 : ContDiffAt ℂ ⊤ (fun w : ℂ ↦ lagrangeTrigPoly H n a.1 w) 0 :=
        ((Differentiable.fun_sum fun ν _ ↦ by fun_prop :
          Differentiable ℂ (fun w : ℂ ↦ lagrangeTrigPoly H n a.1 w))).contDiff.contDiffAt
      have hg2 : ContDiffAt ℂ ⊤ (fun w : ℂ ↦ Complex.exp (Complex.I * (a.1 : ℂ) * w)) 0 :=
        (Complex.differentiable_exp.comp
          (differentiable_id.const_mul (Complex.I * (a.1 : ℂ)))).contDiff.contDiffAt
      change iteratedDeriv κ
        ((fun w ↦ lagrangeTrigPoly H n a.1 w) - fun w ↦ Complex.exp (Complex.I * (a.1 : ℂ) * w))
        0 = 0
      rw [iteratedDeriv_sub (hg1.of_le le_top) (hg2.of_le le_top)]
      simp_rw [lagrangeTrigPoly_def, lagrangeCoeff_def]
      rw [iteratedDeriv_fun_sum]
      · simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_mul, mul_zero,
          Complex.exp_zero, mul_one, mul_pow, ← mul_assoc,
          mul_comm _ (Complex.I ^ κ), mul_assoc (Complex.I ^ κ)]
        rw [← Finset.mul_sum, sub_eq_zero]
        congr 1
        have hmom := Lagrange.sum_cramerWeight_mul_pow_eq (hH_inj n) a.1
          ⟨κ, Nat.lt_succ_of_le hκ⟩
        have hmom_c := congrArg (fun x : ℝ ↦ (x : ℂ)) hmom
        push_cast at hmom_c
        exact hmom_c
      · intro ν _
        fun_prop
    have hg_taylor := Complex.taylorSeries_eq_of_entire' hg_diff (c := 0) (z := z)
    rw [sub_zero] at hg_taylor
    have hsumm : Summable (fun κ : ℕ ↦ (κ ! : ℂ)⁻¹ * iteratedDeriv κ g 0 * z ^ κ) := by
      refine Summable.of_norm_bounded (g := fun κ : ℕ ↦ Mg * (1 / 2 : ℝ) ^ κ)
        ((summable_geometric_two).mul_left Mg) fun κ ↦ ?_
      have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le κ
        (by positivity : (0 : ℝ) < 2 * r) hg_diff.diffContOnCl hg_sphere
      rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      have hfac_pos : (0 : ℝ) < (κ ! : ℝ) := by positivity
      calc
        (κ ! : ℝ)⁻¹ * ‖iteratedDeriv κ g 0‖ * ‖z‖ ^ κ
            ≤ (κ ! : ℝ)⁻¹ * ((κ ! : ℝ) * Mg / (2 * r) ^ κ) * r ^ κ := by
              gcongr
              exact hz_le z haz.2
        _ = Mg * (1 / 2 : ℝ) ^ κ := by
              rw [mul_pow, one_div, inv_pow]
              have hr_ne : r ≠ 0 := by positivity
              field_simp [ne_of_gt hfac_pos, hr_ne]
    change ‖g z‖ < δ
    rw [← hg_taylor, ← hsumm.sum_add_tsum_nat_add (H.deg n + 1)]
    have hhead_zero : (∑ κ ∈ Finset.range (H.deg n + 1),
        (κ ! : ℂ)⁻¹ * iteratedDeriv κ g 0 * z ^ κ) = 0 := by
      refine Finset.sum_eq_zero fun κ hκ ↦ ?_
      rw [hg_deriv_zero κ (Nat.le_of_lt_succ (Finset.mem_range.mp hκ))]
      simp
    rw [hhead_zero, zero_add]
    calc
      ‖∑' m : ℕ, ((m + (H.deg n + 1))! : ℂ)⁻¹ *
          iteratedDeriv (m + (H.deg n + 1)) g 0 * z ^ (m + (H.deg n + 1))‖
          ≤ ∑' m : ℕ, ‖((m + (H.deg n + 1))! : ℂ)⁻¹ *
              iteratedDeriv (m + (H.deg n + 1)) g 0 * z ^ (m + (H.deg n + 1))‖ :=
            norm_tsum_le_tsum_norm (hsumm.norm.comp_injective (add_left_injective _))
      _ ≤ ∑' m : ℕ, (Mg * (1 / 2 : ℝ) ^ (H.deg n + 1)) * (1 / 2 : ℝ) ^ m := by
            refine Summable.tsum_le_tsum (fun m ↦ ?_)
              (hsumm.norm.comp_injective (add_left_injective _))
              ((summable_geometric_two).mul_left _)
            have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
              (m + (H.deg n + 1)) (by positivity : (0 : ℝ) < 2 * r) hg_diff.diffContOnCl hg_sphere
            rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
            have hfac_pos : (0 : ℝ) < ((m + (H.deg n + 1))! : ℝ) := by positivity
            calc
              ((m + (H.deg n + 1))! : ℝ)⁻¹ * ‖iteratedDeriv (m + (H.deg n + 1)) g 0‖ *
                  ‖z‖ ^ (m + (H.deg n + 1))
                  ≤ ((m + (H.deg n + 1))! : ℝ)⁻¹ *
                      (((m + (H.deg n + 1))! : ℝ) * Mg / (2 * r) ^ (m + (H.deg n + 1))) *
                      r ^ (m + (H.deg n + 1)) := by
                    gcongr
                    exact hz_le z haz.2
              _ = (Mg * (1 / 2 : ℝ) ^ (H.deg n + 1)) * (1 / 2 : ℝ) ^ m := by
                    rw [mul_pow, pow_add, one_div, inv_pow, inv_pow]
                    have hr_ne : r ≠ 0 := by positivity
                    field_simp [ne_of_gt hfac_pos, hr_ne]
      _ = 2 * Mg * (1 / 2 : ℝ) ^ (n + 2) := by
            rw [tsum_mul_left, tsum_geometric_two, hH_deg n]
            ring
      _ < δ := hn

/-- Continuity of the Lagrange–Hermite interpolation amplitude `lagrangeCoeff H n ν` on
$\mathbb{R}$. -/
@[fun_prop]
theorem continuous_lagrangeCoeff (H : FreqArray) (n : ℕ) (ν : Fin (H.deg n + 1)) :
    Continuous (lagrangeCoeff H n ν) := by
  rw [show lagrangeCoeff H n ν =
      fun a : ℝ ↦ ((∏ k ∈ Finset.univ.erase ν,
        ((H.freq n k - a) / (H.freq n k - H.freq n ν)) : ℝ) : ℂ) by
    ext a
    rw [lagrangeCoeff_def, Lagrange.cramerWeight_apply]]
  refine Complex.continuous_ofReal.comp ?_
  induction Finset.univ.erase ν using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert k s hk ih =>
    simp only [Finset.prod_insert hk]
    exact (by fun_prop : Continuous fun a : ℝ ↦
      (H.freq n k - a) / (H.freq n k - H.freq n ν)).mul ih

/-- For any frequency array $H$ with $\nu(N) = N$ and distinct nodes in each row, the
Lagrange–Hermite sequence $\{T_{H,n+1}^{\mathrm{Lag}}[\lambda]\}$ is superoscillating on
$U = \mathbb{R}$. -/
theorem lagrangeTrigPoly_isSuperoscillating {H : FreqArray}
    (hH_deg : ∀ n : ℕ, H.deg n = n + 1) (hH_inj : ∀ n : ℕ, Function.Injective (H.freq n)) :
    IsSuperoscillating univ univ H (lagrangeCoeff H) :=
  isSuperoscillating_of_tendstoUniformlyInExpC
    ⟨isOpen_univ, fun n ν ↦ (continuous_lagrangeCoeff H n ν).continuousOn⟩
    fun _ hKR ↦ lagrangeTrigPoly_tendstoUniformlyInExpC hH_deg hH_inj hKR

/-- Any restriction $\psi = F|_{\mathbb{R}}$ of an entire function $F : \mathbb{C} \to \mathbb{C}$
satisfies $({\rm TCSP})_{\mathbb{C}}$ on $\mathbb{R}$ with respect to the Lagrange–Hermite
sequence $\{T_{H, n+1}^{\mathrm{Lag}}[\lambda]\}$ whenever $\nu(N) = N$ and the nodes in each
row are distinct. -/
theorem entire_restriction_lagrange_hasTCSP {H : FreqArray}
    (hH_deg : ∀ n : ℕ, H.deg n = n + 1) (hH_inj : ∀ n : ℕ, Function.Injective (H.freq n))
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    HasTranslationCommutingSupershiftProperty univ H (lagrangeCoeff H) (fun a : ℝ ↦ F a) :=
  entire_restriction_hasTCSP
    ⟨isOpen_univ, fun n ν ↦ (continuous_lagrangeCoeff H n ν).continuousOn⟩
    (fun _ hKR ↦ lagrangeTrigPoly_tendstoUniformlyInExpC hH_deg hH_inj hKR) hF

end Papers.arxiv_2312_05089
