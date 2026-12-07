module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayak Datta, "Horizon fluxes of binary
   black holes in eccentric orbits", arXiv:2305.03771 (v2), https://arxiv.org/abs/2305.03771v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Kepler.OrbitalAveraging
public import Papers.arxiv_2305_03771.TidalMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Leading-Order Horizon Fluxes in Eccentric Orbits

Formalizes Section 3 (`\langle \dot{\phi} \rangle` and `\xi(\xi_\phi)`) and Section 4
(leading-order tidal heating fluxes for non-rotating and rotating black holes in eccentric
orbits, enhancement factors, monotonicity, and high-eccentricity bounds) of
`arXiv:2305.03771v2`, using standard Lean axioms.

## Formalization Notes

Repairs the missing spin-alignment sign factor `\epsilon` in the rotating-black-hole mass flux
identity `\dot{m}_1 = \epsilon (d\bar{\phi}/d\bar{t}) \dot{J}_1` (`spinningMassRate` vs.
`spinningMassRateLiteral`) and proves a counterexample (`l230_missing_eps_antialigned`,
`l230_missing_eps_counterexample`) for antialigned spin `\epsilon = -1`.
-/

public section
namespace Papers.arxiv_2305_03771
open Filter Matrix
open scoped Asymptotics InnerProductSpace Matrix.Norms.Frobenius Topology

/-! ### Private algebraic, tensor, and asymptotic helpers -/

private lemma one_sub_ecc_cos_pos {eₜ : ℝ} (he : |eₜ| < 1) (u : ℝ) : 0 < 1 - eₜ * Real.cos u := by
  have h := mul_le_of_le_one_right (abs_nonneg eₜ) (Real.abs_cos_le_one u)
  rw [← abs_mul] at h; linarith [le_abs_self (eₜ * Real.cos u)]

private lemma one_sub_ecc_sq_pos {eₜ : ℝ} (he : |eₜ| < 1) : 0 < 1 - eₜ ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp he; nlinarith

private lemma sqrt_one_sub_ecc_sq_pos {eₜ : ℝ} (he : |eₜ| < 1) :
    0 < Real.sqrt (1 - eₜ ^ 2) :=
  Real.sqrt_pos.mpr (one_sub_ecc_sq_pos he)

private lemma rpow_one_third_cube {ξ : ℝ} (hξ : 0 < ξ) : (ξ ^ (1 / 3 : ℝ)) ^ 3 = ξ := by
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hξ.le]; norm_num

private lemma rpow_one_third_sq {ξ : ℝ} (hξ : 0 < ξ) :
    (ξ ^ (1 / 3 : ℝ)) ^ 2 = ξ ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hξ.le]; norm_num

private lemma rpow_one_mul_rpow {x : ℝ} (hx : 0 < x) (p : ℝ) : x * x ^ p = x ^ (1 + p) := by
  conv_lhs => arg 1; rw [← Real.rpow_one x]
  exact (Real.rpow_add hx 1 p).symm

private lemma tendsto_rpow_pos_nhdsGT {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ξ : ℝ ↦ ξ ^ p) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hp.ne'] using
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds

private lemma isBigO_rpow_mul {f g : ℝ → ℝ} {a b : ℝ} (c : ℝ)
    (hf : f =O[𝓝[>] 0] fun ξ ↦ ξ ^ a) (hg : g =O[𝓝[>] 0] fun ξ ↦ ξ ^ b)
    (hab : a + b = c := by norm_num) : (fun ξ ↦ f ξ * g ξ) =O[𝓝[>] 0] fun ξ ↦ ξ ^ c := by
  subst hab; refine (hf.mul hg).trans_eventuallyEq ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ; exact (Real.rpow_add hξ a b).symm

private lemma isBigO_rpow_sq {f : ℝ → ℝ} {a : ℝ} (b : ℝ) (hf : f =O[𝓝[>] 0] fun ξ ↦ ξ ^ a)
    (hab : a + a = b := by norm_num) : (fun ξ ↦ (f ξ) ^ 2) =O[𝓝[>] 0] fun ξ ↦ ξ ^ b :=
  (isBigO_rpow_mul b hf hf hab).congr_left fun _ ↦ (pow_two _).symm

private lemma isBigO_rpow_le {a b : ℝ} (hab : b ≤ a) :
    (fun ξ : ℝ ↦ ξ ^ a) =O[𝓝[>] 0] fun ξ ↦ ξ ^ b := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ξ hξ
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hξ.1.le _)] using
    Real.rpow_le_rpow_of_exponent_ge hξ.1 hξ.2.le hab

private lemma isBigO_const_mul_rpow (a c : ℝ) :
    (fun ξ : ℝ ↦ c * ξ ^ a) =O[𝓝[>] 0] fun ξ ↦ ξ ^ a :=
  (Asymptotics.isBigO_refl _ _).const_mul_left c

private lemma isBigO_smul_const (M : Matrix (Fin 3) (Fin 3) ℝ) {f g : ℝ → ℝ}
    (hf : f =O[𝓝[>] 0] g) : (fun ξ ↦ f ξ • M) =O[𝓝[>] 0] g :=
  (hf.smul (Asymptotics.isBigO_const_one ℝ M _)).congr_right fun _ ↦ mul_one _

private lemma abs_entry_le_norm (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) : |A a b| ≤ ‖A‖ := by
  have hsq : A a b ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [← tensorContract_self_eq_frobenius_sq, tensorContract_eq_sum]
    have h1 : A a b ^ 2 ≤ ∑ b' : Fin 3, A a b' ^ 2 :=
      Finset.single_le_sum (f := fun b' ↦ A a b' ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)
    have h2 : (∑ b' : Fin 3, A a b' ^ 2) ≤ ∑ a' : Fin 3, ∑ b' : Fin 3, A a' b' ^ 2 :=
      Finset.single_le_sum (f := fun a' ↦ ∑ b' : Fin 3, A a' b' ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    simpa [pow_two] using h1.trans h2
  nlinarith [norm_nonneg A, abs_nonneg (A a b), sq_abs (A a b)]

private lemma entry_isBigO_of_matrix {T : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {g : ℝ → ℝ}
    (hT : T =O[𝓝[>] 0] g) (a b : Fin 3) : (fun ξ ↦ T ξ a b) =O[𝓝[>] 0] g := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hT
  refine Asymptotics.isBigO_iff.mpr ⟨c, ?_⟩
  filter_upwards [hc] with ξ hξ
  simpa [Real.norm_eq_abs] using (abs_entry_le_norm (T ξ) a b).trans hξ

private lemma isBigO_sum_fin3 {f : Fin 3 → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ i : Fin 3, f i =O[𝓝[>] 0] g) :
    (fun ξ ↦ ∑ i : Fin 3, f i ξ) =O[𝓝[>] 0] g := by
  simpa only [Fin.sum_univ_three] using ((hf 0).add (hf 1)).add (hf 2)

private lemma tensorContract_zero_right (A : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorContract A 0 = 0 := by
  simp [tensorContract_apply]

private lemma tensorContract_smul_left (c : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorContract (c • A) B = c * tensorContract A B := by
  simp only [tensorContract_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma tensorContract_smul_right (c : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorContract A (c • B) = c * tensorContract A B := by
  simp only [tensorContract_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma tensorContract_sub_left (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorContract (A - B) C = tensorContract A C - tensorContract B C := by
  simp only [tensorContract_eq_sum, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma tensorContract_sub_right (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorContract A (B - C) = tensorContract A B - tensorContract A C := by
  simp only [tensorContract_eq_sum, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma tensorContract_symm (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    tensorContract A B = tensorContract B A := by
  simp only [tensorContract_eq_sum, mul_comm]

private lemma tensorContract_symProd_self_ortho {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    tensorContract (symProd u v) (symProd u v) = 1 / 2 := by
  have h := tensorContract_two_smul_symProd_self hu hv huv
  rw [tensorContract_smul_left, tensorContract_smul_right] at h; linarith

private lemma intervalIntegrable_inv_pow_cos {eₜ : ℝ} (he : |eₜ| < 1) (k : ℕ) (c : ℝ) :
    IntervalIntegrable (fun u ↦ (1 - eₜ * Real.cos u) * (c * ((1 - eₜ * Real.cos u) ^ k)⁻¹))
      MeasureTheory.volume 0 (2 * Real.pi) :=
  ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).mul
    (continuous_const.mul (((continuous_const.sub
      (continuous_const.mul Real.continuous_cos)).pow k).inv₀ fun u ↦
        pow_ne_zero k (one_sub_ecc_cos_pos he u).ne'))).intervalIntegrable _ _

private lemma div_lt_div_of_pos_lt {n₁ n₂ d₁ d₂ : ℝ} (hn₁ : 0 < n₁) (hn : n₁ < n₂)
    (hd₂ : 0 < d₂) (hd : d₂ < d₁) : n₁ / d₁ < n₂ / d₂ := by
  rw [div_lt_div_iff₀ (hd₂.trans hd) hd₂]; nlinarith

/-! ### Section 3: Orbital average of azimuthal angular velocity and frequency relation -/

/-- Orbital average of the 1.5PN harmonic-gauge azimuthal angular velocity `φ̇`. -/
theorem qkAzimuthalRate_orbitalAvg {M η eₜ ξ : ℝ} (hM : M ≠ 0) (he : |eₜ| < 1) :
    Dynamics.keplerOrbitalAvg eₜ (fun u ↦ qkAzimuthalRate M η eₜ ξ u) =
      ξ / M * (1 + 3 * ξ ^ (2 / 3 : ℝ) / (1 - eₜ ^ 2)) := by
  let s := Real.sqrt (1 - eₜ ^ 2)
  have hs : s ≠ 0 := (sqrt_one_sub_ecc_sq_pos he).ne'
  have h1e : 1 - eₜ ^ 2 ≠ 0 := (one_sub_ecc_sq_pos he).ne'
  let c₂ : ℝ := s * ξ / M * (1 - (1 - η) * ξ ^ (2 / 3 : ℝ) / (1 - eₜ ^ 2))
  let c₃ : ℝ := s * ξ / M * ((4 - η) * ξ ^ (2 / 3 : ℝ))
  have hfn : (fun u ↦ qkAzimuthalRate M η eₜ ξ u) =
      fun u ↦ c₂ * ((1 - eₜ * Real.cos u) ^ 2)⁻¹ + c₃ * ((1 - eₜ * Real.cos u) ^ 3)⁻¹ := by
    ext u
    have hD : 1 - eₜ * Real.cos u ≠ 0 := (one_sub_ecc_cos_pos he u).ne'
    simp only [qkAzimuthalRate_apply, s, c₂, c₃]; field_simp [hM, h1e, hD]; ring
  rw [hfn, Dynamics.keplerOrbitalAvg_add (intervalIntegrable_inv_pow_cos he 2 c₂)
    (intervalIntegrable_inv_pow_cos he 3 c₃), Dynamics.keplerOrbitalAvg_const_mul,
    Dynamics.keplerOrbitalAvg_const_mul, Dynamics.keplerOrbitalAvg_inv_pow (by decide) eₜ,
    Dynamics.keplerOrbitalAvg_inv_pow (by decide) eₜ, Dynamics.keplerInvCosAvg_one he,
    Dynamics.keplerInvCosAvg_two he]
  have hs' : Real.sqrt (1 - eₜ ^ 2) ≠ 0 := hs
  dsimp only [c₂, c₃, s]; field_simp [hM, h1e, hs']; ring

/-- Orbital average of the leading-order Keplerian azimuthal angular velocity `φ̇_LO`. -/
theorem loAzimuthalRate_orbitalAvg {M eₜ ξ : ℝ} (he : |eₜ| < 1) :
    Dynamics.keplerOrbitalAvg eₜ (fun u ↦ loAzimuthalRate M eₜ ξ u) = ξ / M := by
  have hs : Real.sqrt (1 - eₜ ^ 2) ≠ 0 := (sqrt_one_sub_ecc_sq_pos he).ne'
  have hfn : (fun u ↦ loAzimuthalRate M eₜ ξ u) =
      fun u ↦ (Real.sqrt (1 - eₜ ^ 2) * ξ / M) * ((1 - eₜ * Real.cos u) ^ 2)⁻¹ := by
    ext u; simp only [loAzimuthalRate_apply, div_eq_mul_inv, mul_inv]; ring
  rw [hfn, Dynamics.keplerOrbitalAvg_const_mul,
    Dynamics.keplerOrbitalAvg_inv_pow (by decide : 1 ≤ 2) eₜ, Dynamics.keplerInvCosAvg_one he]
  field_simp [hs]

/-- Consistency of the frequency relation `ξ(ξ_ϕ)` when `ξ_ϕ = M ⟨φ̇⟩` along the 1.5PN orbit. -/
theorem radialFreqOfAzimuthal_orbitalAvg_isBigO (M η eₜ : ℝ) (hM : M ≠ 0) (he : |eₜ| < 1) :
    (fun ξ ↦ radialFreqOfAzimuthal η eₜ
      (M * Dynamics.keplerOrbitalAvg eₜ (fun u ↦ qkAzimuthalRate M η eₜ ξ u)) - ξ) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (7 / 3 : ℝ) := by
  let a : ℝ := 3 / (1 - eₜ ^ 2)
  let b : ℝ := (18 - 28 * η + (51 - 26 * η) * eₜ ^ 2) / (4 * (1 - eₜ ^ 2) ^ 2)
  have h1e : 0 < 1 - eₜ ^ 2 := one_sub_ecc_sq_pos he
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : HasDerivAt (fun t : ℝ ↦ (1 + a * t) ^ (5 / 3 : ℝ)) ((5 / 3 : ℝ) * a) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + a * t) a 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id 0).const_mul a)
    convert h1.rpow_const (Or.inl (by norm_num : (1 : ℝ) + a * 0 ≠ 0)) using 1; simp; ring
  have hsub : (fun ξ : ℝ ↦ 1 - (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (5 / 3 : ℝ)) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (2 / 3 : ℝ) := by
    have h0 : (fun t : ℝ ↦ (1 + a * t) ^ (5 / 3 : ℝ) - 1) =O[𝓝 0] fun t ↦ t := by
      simpa using hd.isBigO_sub
    exact (h0.comp_tendsto (tendsto_rpow_pos_nhdsGT (by norm_num : (0 : ℝ) < 2 / 3))).neg_left
      |>.congr_left fun _ ↦ by dsimp only [Function.comp_def]; ring
  have ht1 : Tendsto (fun ξ : ℝ ↦ 1 + a * ξ ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_rpow_pos_nhdsGT (by norm_num : (0 : ℝ) < 2 / 3)).const_mul a)
  have hb1 : (fun ξ : ℝ ↦ (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (7 / 3 : ℝ)) =O[𝓝[>] 0]
      fun _ : ℝ ↦ (1 : ℝ) :=
    Asymptotics.isBigO_const_of_tendsto
      (by simpa using ht1.rpow_const (Or.inl one_ne_zero)) one_ne_zero
  have hxi : (fun ξ : ℝ ↦ ξ) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (1 : ℝ) :=
    (Asymptotics.isBigO_refl _ _).congr_right fun ξ ↦ (Real.rpow_one ξ).symm
  have hterm1 : (fun ξ : ℝ ↦ ξ * (a * ξ ^ (2 / 3 : ℝ) *
      (1 - (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (5 / 3 : ℝ)))) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (7 / 3 : ℝ) :=
    (isBigO_rpow_mul (7 / 3)
      (isBigO_rpow_mul (5 / 3) hxi (isBigO_const_mul_rpow (2 / 3) a)) hsub).congr_left
      fun _ ↦ by ring
  have hterm2 : (fun ξ : ℝ ↦ ξ * (b * ξ ^ (4 / 3 : ℝ) *
      (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (7 / 3 : ℝ))) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (7 / 3 : ℝ) :=
    ((isBigO_rpow_mul (7 / 3) hxi (isBigO_const_mul_rpow (4 / 3) b)).mul hb1).congr
      (fun _ ↦ by ring) (fun _ ↦ by ring)
  refine (hterm1.sub hterm2).congr'
    (Filter.Eventually.mono self_mem_nhdsWithin fun ξ hξ ↦ ?_) .rfl
  have h1a : 0 < 1 + a * ξ ^ (2 / 3 : ℝ) := by
    have := Real.rpow_pos_of_pos hξ (2 / 3 : ℝ); positivity
  have hξϕ_eq : M * Dynamics.keplerOrbitalAvg eₜ (fun u ↦ qkAzimuthalRate M η eₜ ξ u) =
      ξ * (1 + a * ξ ^ (2 / 3 : ℝ)) := by
    rw [qkAzimuthalRate_orbitalAvg hM he]; dsimp only [a]; field_simp [hM]
  have hmul1 : (1 + a * ξ ^ (2 / 3 : ℝ)) * (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (2 / 3 : ℝ) =
      (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (5 / 3 : ℝ) := by
    rw [rpow_one_mul_rpow h1a]; norm_num
  have hmul2 : (1 + a * ξ ^ (2 / 3 : ℝ)) * (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (4 / 3 : ℝ) =
      (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (7 / 3 : ℝ) := by
    rw [rpow_one_mul_rpow h1a]; norm_num
  dsimp only
  rw [hξϕ_eq, radialFreqOfAzimuthal_apply, radialToAzimuthalFreqRatio_apply,
    Real.mul_rpow hξ.le h1a.le, Real.mul_rpow hξ.le h1a.le]
  have h1 : 3 * (ξ ^ (2 / 3 : ℝ) * (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (2 / 3 : ℝ)) / (1 - eₜ ^ 2) =
      a * ξ ^ (2 / 3 : ℝ) * (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (2 / 3 : ℝ) := by dsimp [a]; ring
  have h2 : (18 - 28 * η + (51 - 26 * η) * eₜ ^ 2) *
      (ξ ^ (4 / 3 : ℝ) * (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (4 / 3 : ℝ)) / (4 * (1 - eₜ ^ 2) ^ 2) =
      b * ξ ^ (4 / 3 : ℝ) * (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (4 / 3 : ℝ) := by dsimp [b]; ring
  rw [h1, h2]
  calc ξ * (a * ξ ^ (2 / 3 : ℝ) * (1 - (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (5 / 3 : ℝ))) -
        ξ * (b * ξ ^ (4 / 3 : ℝ) * (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (7 / 3 : ℝ))
      = ξ * ((1 + a * ξ ^ (2 / 3 : ℝ)) - 1) -
          ξ * (a * ξ ^ (2 / 3 : ℝ) * (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (5 / 3 : ℝ)) -
          ξ * (b * ξ ^ (4 / 3 : ℝ) * (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (7 / 3 : ℝ)) := by ring
    _ = ξ * (1 + a * ξ ^ (2 / 3 : ℝ)) * (1 -
          a * ξ ^ (2 / 3 : ℝ) * (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (2 / 3 : ℝ) -
          b * ξ ^ (4 / 3 : ℝ) * (1 + a * ξ ^ (2 / 3 : ℝ)) ^ (4 / 3 : ℝ)) - ξ := by
          rw [← hmul1, ← hmul2]; ring

/-! ### Section 4A: Non-rotating black hole horizon fluxes -/

/-- Instantaneous mass rate of a non-rotating black hole from BH-frame tidal derivatives. -/
noncomputable def nonSpinningMassRateOfDeriv (m₁ : ℝ)
    (EdotBar BdotBar : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  16 * m₁ ^ 6 / 45 * (tensorContract EdotBar EdotBar + tensorContract BdotBar BdotBar)

/-- Definitional formula for `nonSpinningMassRateOfDeriv`. -/
theorem nonSpinningMassRateOfDeriv_def : nonSpinningMassRateOfDeriv = fun m₁ EdotBar BdotBar ↦
    16 * m₁ ^ 6 / 45 * (tensorContract EdotBar EdotBar + tensorContract BdotBar BdotBar) := by rfl

/-- Application formula for `nonSpinningMassRateOfDeriv`. -/
@[simp, grind =]
theorem nonSpinningMassRateOfDeriv_apply (m₁ : ℝ) (EdotBar BdotBar : Matrix (Fin 3) (Fin 3) ℝ) :
    nonSpinningMassRateOfDeriv m₁ EdotBar BdotBar = 16 * m₁ ^ 6 / 45 *
      (tensorContract EdotBar EdotBar + tensorContract BdotBar BdotBar) := by rfl

/-- Time derivative of the leading-order electric tidal tensor along a Keplerian orbit. -/
noncomputable def loElectricTidalTimeDeriv (m₂ M eₜ ξ u φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r := loRadius M eₜ ξ u
  let rdot := loRadialVel eₜ ξ u
  let phidot := loAzimuthalRate M eₜ ξ u
  (9 * m₂ * rdot / r ^ 4) • stfProd (radialUnit φ) (radialUnit φ) -
    (6 * m₂ * phidot / r ^ 3) • symProd (radialUnit φ) (azimuthalUnit φ)

/-- Definitional formula for `loElectricTidalTimeDeriv`. -/
theorem loElectricTidalTimeDeriv_def : loElectricTidalTimeDeriv = fun m₂ M eₜ ξ u φ ↦
    let r := loRadius M eₜ ξ u; let rdot := loRadialVel eₜ ξ u
    let phidot := loAzimuthalRate M eₜ ξ u
    (9 * m₂ * rdot / r ^ 4) • stfProd (radialUnit φ) (radialUnit φ) -
      (6 * m₂ * phidot / r ^ 3) • symProd (radialUnit φ) (azimuthalUnit φ) := by rfl

/-- Application formula for `loElectricTidalTimeDeriv`. -/
@[simp, grind =]
theorem loElectricTidalTimeDeriv_apply (m₂ M eₜ ξ u φ : ℝ) :
    loElectricTidalTimeDeriv m₂ M eₜ ξ u φ =
      let r := loRadius M eₜ ξ u; let rdot := loRadialVel eₜ ξ u
      let phidot := loAzimuthalRate M eₜ ξ u
      (9 * m₂ * rdot / r ^ 4) • stfProd (radialUnit φ) (radialUnit φ) -
        (6 * m₂ * phidot / r ^ 3) • symProd (radialUnit φ) (azimuthalUnit φ) := by rfl

private def basisE00 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
private def basisE11 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 1, 0; 0, 0, 0]
private def basisE01 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
private noncomputable def diagOneThird : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 3, 0, 0; 0, 1 / 3, 0; 0, 0, 1 / 3]

private lemma stfProd_radialUnit_eq (φ : ℝ) :
    stfProd (radialUnit φ) (radialUnit φ) = (Real.cos φ ^ 2) • basisE00 +
      (Real.sin φ ^ 2) • basisE11 + (Real.cos φ * Real.sin φ) • basisE01 - diagOneThird := by
  ext a b; rw [stfProd_self_apply (radialUnit_norm φ) a b]
  (fin_cases a <;> fin_cases b <;>
    simp [basisE00, basisE11, basisE01, diagOneThird, pow_two]); ring

private lemma two_smul_symProd_radial_azimuthal_eq (φ : ℝ) :
    (2 : ℝ) • symProd (radialUnit φ) (azimuthalUnit φ) = (-(2 * Real.cos φ * Real.sin φ)) •
      basisE00 + (2 * Real.cos φ * Real.sin φ) • basisE11 +
      (Real.cos φ ^ 2 - Real.sin φ ^ 2) • basisE01 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [basisE00, basisE11, basisE01, pow_two] <;> ring

/-- Time derivative of `loElectricTidal m₂ (r s) (φ s)` for differentiable `r` and `φ`. -/
theorem hasDerivAt_loElectricTidal {r φ : ℝ → ℝ} {m₂ rdot phidot t : ℝ}
    (hr : HasDerivAt r rdot t) (hφ : HasDerivAt φ phidot t) (hrt : r t ≠ 0) :
    HasDerivAt (fun s ↦ loElectricTidal m₂ (r s) (φ s))
      ((9 * m₂ * rdot / r t ^ 4) • stfProd (radialUnit (φ t)) (radialUnit (φ t)) -
        (6 * m₂ * phidot / r t ^ 3) • symProd (radialUnit (φ t)) (azimuthalUnit (φ t))) t := by
  have hc : HasDerivAt (fun s ↦ Real.cos (φ s)) (-Real.sin (φ t) * phidot) t :=
    (Real.hasDerivAt_cos (φ t)).comp t hφ
  have hs : HasDerivAt (fun s ↦ Real.sin (φ s)) (Real.cos (φ t) * phidot) t :=
    (Real.hasDerivAt_sin (φ t)).comp t hφ
  have hstf : HasDerivAt (fun s ↦ stfProd (radialUnit (φ s)) (radialUnit (φ s)))
      ((2 * phidot) • symProd (radialUnit (φ t)) (azimuthalUnit (φ t))) t := by
    have hfun : (fun s ↦ stfProd (radialUnit (φ s)) (radialUnit (φ s))) =
        fun s ↦ (Real.cos (φ s) ^ 2) • basisE00 + (Real.sin (φ s) ^ 2) • basisE11 +
          (Real.cos (φ s) * Real.sin (φ s)) • basisE01 - diagOneThird :=
      funext fun s ↦ stfProd_radialUnit_eq (φ s)
    rw [hfun]
    refine (((((hc.pow 2).smul_const basisE00).add ((hs.pow 2).smul_const basisE11)).add
      ((hc.mul hs).smul_const basisE01)).sub_const diagOneThird).congr_deriv ?_
    rw [show (2 * phidot) • symProd (radialUnit (φ t)) (azimuthalUnit (φ t)) =
      phidot • ((2 : ℝ) • symProd (radialUnit (φ t)) (azimuthalUnit (φ t))) by
      rw [smul_smul, mul_comm], two_smul_symProd_radial_azimuthal_eq]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [basisE00, basisE11, basisE01, pow_two] <;> ring
  have hcoeff : HasDerivAt (fun s ↦ -(3 * m₂ / r s ^ 3)) (9 * m₂ * rdot / r t ^ 4) t := by
    have hinv := (hr.fun_pow 3).inv (pow_ne_zero 3 hrt)
    convert (hinv.const_mul (-(3 * m₂))).congr_deriv ?_ using 1
    · ext s; simp only [Pi.inv_apply, div_eq_mul_inv]; ring
    · norm_num; field_simp [hrt]; ring
  rw [show (fun s ↦ loElectricTidal m₂ (r s) (φ s)) =
      fun s ↦ (-(3 * m₂ / r s ^ 3)) • stfProd (radialUnit (φ s)) (radialUnit (φ s)) from
    funext fun s ↦ by simp [loElectricTidal_apply]]
  refine (hcoeff.smul hstf).congr_deriv ?_
  rw [smul_smul, show -(3 * m₂ / r t ^ 3) * (2 * phidot) = -(6 * m₂ * phidot / r t ^ 3) by ring,
    neg_smul, add_comm, sub_eq_add_neg]

/-- Orbit specialization of `hasDerivAt_loElectricTidal` to leading-order Keplerian motion. -/
theorem hasDerivAt_loElectricTidal_orbit {u φ : ℝ → ℝ} {m₂ M eₜ ξ t : ℝ} (hM : 0 < M)
    (he : |eₜ| < 1) (hξ : 0 < ξ) (hu : HasDerivAt u (qkEccentricAnomalyRate M eₜ ξ (u t)) t)
    (hφ : HasDerivAt φ (loAzimuthalRate M eₜ ξ (u t)) t) :
    HasDerivAt (fun s ↦ loElectricTidal m₂ (loRadius M eₜ ξ (u s)) (φ s))
      (loElectricTidalTimeDeriv m₂ M eₜ ξ (u t) (φ t)) t := by
  have hmul := loRadius_deriv_mul_udot hM.ne' he hξ (u := u t)
  rw [(hasDerivAt_loRadius M eₜ ξ (u t)).deriv] at hmul
  have hr : HasDerivAt (fun s ↦ loRadius M eₜ ξ (u s)) (loRadialVel eₜ ξ (u t)) t :=
    ((hasDerivAt_loRadius M eₜ ξ (u t)).comp t hu).congr_deriv hmul
  simpa only [loElectricTidalTimeDeriv_apply] using
    hasDerivAt_loElectricTidal (m₂ := m₂) hr hφ (loRadius_pos hM he hξ (u t)).ne'

/-- Leading-order instantaneous mass rate of a non-rotating black hole in an eccentric orbit. -/
noncomputable def loNonSpinningInstMassRate (m₁ m₂ M eₜ ξ u : ℝ) : ℝ :=
  32 * m₁ ^ 6 * m₂ ^ 2 * ξ ^ 6 / (5 * M ^ 8 * (1 - eₜ * Real.cos u) ^ 10) *
    (3 * eₜ ^ 2 * Real.sin u ^ 2 + (1 - eₜ ^ 2))

/-- Definitional formula for `loNonSpinningInstMassRate`. -/
theorem loNonSpinningInstMassRate_def : loNonSpinningInstMassRate = fun m₁ m₂ M eₜ ξ u ↦
    32 * m₁ ^ 6 * m₂ ^ 2 * ξ ^ 6 / (5 * M ^ 8 * (1 - eₜ * Real.cos u) ^ 10) *
      (3 * eₜ ^ 2 * Real.sin u ^ 2 + (1 - eₜ ^ 2)) := by rfl

/-- Application formula for `loNonSpinningInstMassRate`. -/
@[simp, grind =]
theorem loNonSpinningInstMassRate_apply (m₁ m₂ M eₜ ξ u : ℝ) :
    loNonSpinningInstMassRate m₁ m₂ M eₜ ξ u = 32 * m₁ ^ 6 * m₂ ^ 2 * ξ ^ 6 /
      (5 * M ^ 8 * (1 - eₜ * Real.cos u) ^ 10) *
      (3 * eₜ ^ 2 * Real.sin u ^ 2 + (1 - eₜ ^ 2)) := by rfl

/-- Evaluation of `nonSpinningMassRateOfDeriv` on `loElectricTidalTimeDeriv` and zero magnetic
tidal derivative yields `loNonSpinningInstMassRate`. -/
theorem nonSpinningMassRateOfDeriv_loElectricTidalTimeDeriv (m₁ m₂ M eₜ ξ u φ : ℝ)
    (hM : M ≠ 0) (he : |eₜ| < 1) (hξ : 0 < ξ) :
    nonSpinningMassRateOfDeriv m₁ (loElectricTidalTimeDeriv m₂ M eₜ ξ u φ) 0 =
      loNonSpinningInstMassRate m₁ m₂ M eₜ ξ u := by
  let n := radialUnit φ; let Φ := azimuthalUnit φ
  have hcXX : tensorContract (stfProd n n) (stfProd n n) = 2 / 3 :=
    tensorContract_stfProd_self_self (radialUnit_norm φ)
  have hcXY : tensorContract (stfProd n n) (symProd n Φ) = 0 :=
    tensorContract_stfProd_self_symProd_ortho (inner_radialUnit_azimuthalUnit φ)
  have hcYX : tensorContract (symProd n Φ) (stfProd n n) = 0 := by rw [tensorContract_symm, hcXY]
  have hcYY : tensorContract (symProd n Φ) (symProd n Φ) = 1 / 2 :=
    tensorContract_symProd_self_ortho (radialUnit_norm φ) (azimuthalUnit_norm φ)
      (inner_radialUnit_azimuthalUnit φ)
  rw [nonSpinningMassRateOfDeriv_apply, tensorContract_zero_right, add_zero,
    loElectricTidalTimeDeriv_apply]
  dsimp only
  rw [tensorContract_sub_left, tensorContract_sub_right, tensorContract_sub_right,
    tensorContract_smul_left, tensorContract_smul_right, tensorContract_smul_left,
    tensorContract_smul_right, tensorContract_smul_left, tensorContract_smul_right,
    tensorContract_smul_left, tensorContract_smul_right]
  change _ = loNonSpinningInstMassRate m₁ m₂ M eₜ ξ u
  rw [hcXX, hcXY, hcYX, hcYY]
  have hD : 1 - eₜ * Real.cos u ≠ 0 := (one_sub_ecc_cos_pos he u).ne'
  have hsq : Real.sqrt (1 - eₜ ^ 2) ^ 2 = 1 - eₜ ^ 2 := Real.sq_sqrt (one_sub_ecc_sq_pos he).le
  have h23 : ξ ^ (2 / 3 : ℝ) = (ξ ^ (1 / 3 : ℝ)) ^ 2 := (rpow_one_third_sq hξ).symm
  have hcube : (ξ ^ (1 / 3 : ℝ)) ^ 3 = ξ := rpow_one_third_cube hξ
  simp only [loRadius_apply, loRadialVel_apply, loAzimuthalRate_apply,
    loNonSpinningInstMassRate_apply]
  rw [h23]
  have hx0 : ξ ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hξ _).ne'
  generalize hxdef : ξ ^ (1 / 3 : ℝ) = x at hx0 ⊢
  have hξx : ξ = x ^ 3 := by rw [← hxdef, hcube]
  rw [hξx]
  change _ = _
  field_simp [hM, hD, hx0]
  ring_nf; rw [hsq]; ring

/-- Expansion of `loNonSpinningInstMassRate` in inverse powers of `1 - eₜ * Real.cos u`. -/
theorem loNonSpinningInstMassRate_eq_inv_poly (m₁ m₂ M eₜ ξ u : ℝ) (he : |eₜ| < 1) :
    loNonSpinningInstMassRate m₁ m₂ M eₜ ξ u = (m₁ ^ 6 * m₂ ^ 2 * ξ ^ 6 / M ^ 8) *
      (-(64 / 5) * (1 - eₜ ^ 2) / (1 - eₜ * Real.cos u) ^ 10 +
        (192 / 5) / (1 - eₜ * Real.cos u) ^ 9 - (96 / 5) / (1 - eₜ * Real.cos u) ^ 8) := by
  have hD : 1 - eₜ * Real.cos u ≠ 0 := (one_sub_ecc_cos_pos he u).ne'
  have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  rw [loNonSpinningInstMassRate_apply]
  field_simp [hD]
  simp only [div_eq_mul_inv]
  linear_combination 96 * m₁ ^ 6 * m₂ ^ 2 * ξ ^ 6 * M⁻¹ ^ 8 * eₜ ^ 2 * hsc

/-- Asymptotic stability of `nonSpinningMassRateOfDeriv` under 1.5PN frame perturbations. -/
theorem nonSpinningMassRateOfDeriv_isBigO (m₁ m₂ M eₜ u φ : ℝ) (hM : M ≠ 0) (he : |eₜ| < 1)
    (EdotBar BdotBar : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hE : (fun ξ ↦ EdotBar ξ - loElectricTidalTimeDeriv m₂ M eₜ ξ u φ) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (11 / 3 : ℝ))
    (hB : BdotBar =O[𝓝[>] 0] fun ξ ↦ ξ ^ (10 / 3 : ℝ)) :
    (fun ξ ↦ nonSpinningMassRateOfDeriv m₁ (EdotBar ξ) (BdotBar ξ) -
      loNonSpinningInstMassRate m₁ m₂ M eₜ ξ u) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (20 / 3 : ℝ) := by
  let E₀ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun ξ ↦ loElectricTidalTimeDeriv m₂ M eₜ ξ u φ
  have hD : 1 - eₜ * Real.cos u ≠ 0 := (one_sub_ecc_cos_pos he u).ne'
  have hr4 : (fun ξ ↦ 9 * m₂ * loRadialVel eₜ ξ u / (loRadius M eₜ ξ u) ^ 4) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (3 : ℝ) := by
    let c := 9 * m₂ * eₜ * Real.sin u / (M ^ 4 * (1 - eₜ * Real.cos u) ^ 5)
    refine (isBigO_const_mul_rpow 3 c).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun ξ hξ ↦ ?_) .rfl
    simp only [loRadialVel_apply, loRadius_apply, c]
    rw [← rpow_one_third_sq hξ]
    field_simp [hM, hD, (Real.rpow_pos_of_pos hξ (1 / 3 : ℝ)).ne']
    rw [show (ξ ^ (1 / 3 : ℝ)) ^ 9 = ((ξ ^ (1 / 3 : ℝ)) ^ 3) ^ 3 by ring,
      rpow_one_third_cube hξ, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hp3 : (fun ξ ↦ 6 * m₂ * loAzimuthalRate M eₜ ξ u / (loRadius M eₜ ξ u) ^ 3) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (3 : ℝ) := by
    let c := 6 * m₂ * Real.sqrt (1 - eₜ ^ 2) / (M ^ 4 * (1 - eₜ * Real.cos u) ^ 5)
    refine (isBigO_const_mul_rpow 3 c).congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun ξ hξ ↦ ?_) .rfl
    simp only [loAzimuthalRate_apply, loRadius_apply, c]
    rw [← rpow_one_third_sq hξ]
    field_simp [hM, hD, (Real.rpow_pos_of_pos hξ (1 / 3 : ℝ)).ne']
    rw [show (ξ ^ (1 / 3 : ℝ)) ^ 6 = ((ξ ^ (1 / 3 : ℝ)) ^ 3) ^ 2 by ring,
      rpow_one_third_cube hξ, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hE₀ : E₀ =O[𝓝[>] 0] fun ξ ↦ ξ ^ (3 : ℝ) :=
    ((isBigO_smul_const (stfProd (radialUnit φ) (radialUnit φ)) hr4).sub
      (isBigO_smul_const (symProd (radialUnit φ) (azimuthalUnit φ)) hp3)).congr_left
      fun _ ↦ by simp only [E₀, loElectricTidalTimeDeriv_apply]
  have hEdiff : (fun ξ ↦ ‖EdotBar ξ‖ - ‖E₀ ξ‖) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (11 / 3 : ℝ) :=
    (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun ξ ↦ by
      simpa only [Real.norm_eq_abs, abs_norm, one_mul] using
        abs_norm_sub_norm_le (EdotBar ξ) (E₀ ξ))).trans hE.norm_left
  have hEbar : EdotBar =O[𝓝[>] 0] fun ξ ↦ ξ ^ (3 : ℝ) :=
    ((hE.trans (isBigO_rpow_le (by norm_num : (3 : ℝ) ≤ 11 / 3))).add hE₀).congr_left
      fun _ ↦ by abel
  have hEterm : (fun ξ ↦ tensorContract (EdotBar ξ) (EdotBar ξ) -
      tensorContract (E₀ ξ) (E₀ ξ)) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (20 / 3 : ℝ) :=
    (isBigO_rpow_mul (20 / 3) hEdiff (hEbar.norm_left.add hE₀.norm_left)).congr_left fun ξ ↦ by
      rw [tensorContract_self_eq_frobenius_sq, tensorContract_self_eq_frobenius_sq]; ring
  have hBterm : (fun ξ ↦ tensorContract (BdotBar ξ) (BdotBar ξ)) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (20 / 3 : ℝ) :=
    (isBigO_rpow_sq (20 / 3) hB.norm_left).congr_left fun ξ ↦ by
      rw [tensorContract_self_eq_frobenius_sq]
  refine ((hEterm.add hBterm).const_mul_left (16 * m₁ ^ 6 / 45)).congr'
    (Filter.Eventually.mono self_mem_nhdsWithin fun ξ hξ ↦ ?_) .rfl
  dsimp only
  rw [← nonSpinningMassRateOfDeriv_loElectricTidalTimeDeriv m₁ m₂ M eₜ ξ u φ hM he hξ]
  simp only [nonSpinningMassRateOfDeriv_apply, tensorContract_zero_right, add_zero, E₀]; ring

/-- Eccentricity enhancement factor `ℳ(e_t)` for the non-rotating black hole mass flux. -/
noncomputable def nonSpinningEnhancement (eₜ : ℝ) : ℝ :=
  (25 * eₜ ^ 8 + 740 * eₜ ^ 6 + 2040 * eₜ ^ 4 + 992 * eₜ ^ 2 + 64) /
    (64 * (1 - eₜ ^ 2) ^ (15 / 2 : ℝ))

/-- Definitional formula for `nonSpinningEnhancement`. -/
theorem nonSpinningEnhancement_def : nonSpinningEnhancement = fun eₜ ↦
    (25 * eₜ ^ 8 + 740 * eₜ ^ 6 + 2040 * eₜ ^ 4 + 992 * eₜ ^ 2 + 64) /
      (64 * (1 - eₜ ^ 2) ^ (15 / 2 : ℝ)) := by rfl

/-- Application formula for `nonSpinningEnhancement`. -/
@[simp, grind =]
theorem nonSpinningEnhancement_apply (eₜ : ℝ) : nonSpinningEnhancement eₜ =
    (25 * eₜ ^ 8 + 740 * eₜ ^ 6 + 2040 * eₜ ^ 4 + 992 * eₜ ^ 2 + 64) /
      (64 * (1 - eₜ ^ 2) ^ (15 / 2 : ℝ)) := by rfl

/-- Orbit-averaged leading-order mass flux `⟨ṁ₁⟩` for a non-rotating black hole. -/
noncomputable def loNonSpinningAvgMassRate (m₁ m₂ M eₜ ξ : ℝ) : ℝ :=
  nonSpinningEnhancement eₜ * (32 * m₁ ^ 6 * m₂ ^ 2 * ξ ^ 6 / (5 * M ^ 8))

/-- Definitional formula for `loNonSpinningAvgMassRate`. -/
theorem loNonSpinningAvgMassRate_def : loNonSpinningAvgMassRate = fun m₁ m₂ M eₜ ξ ↦
    nonSpinningEnhancement eₜ * (32 * m₁ ^ 6 * m₂ ^ 2 * ξ ^ 6 / (5 * M ^ 8)) := by rfl

/-- Application formula for `loNonSpinningAvgMassRate`. -/
@[simp, grind =]
theorem loNonSpinningAvgMassRate_apply (m₁ m₂ M eₜ ξ : ℝ) :
    loNonSpinningAvgMassRate m₁ m₂ M eₜ ξ =
      nonSpinningEnhancement eₜ * (32 * m₁ ^ 6 * m₂ ^ 2 * ξ ^ 6 / (5 * M ^ 8)) := by rfl

/-- Orbit average of `loNonSpinningInstMassRate` equals `loNonSpinningAvgMassRate`. -/
theorem keplerOrbitalAvg_loNonSpinningInstMassRate (m₁ m₂ M : ℝ) {eₜ : ℝ} (ξ : ℝ)
    (he : |eₜ| < 1) :
    Dynamics.keplerOrbitalAvg eₜ (fun u ↦ loNonSpinningInstMassRate m₁ m₂ M eₜ ξ u) =
      loNonSpinningAvgMassRate m₁ m₂ M eₜ ξ := by
  let c : ℝ := m₁ ^ 6 * m₂ ^ 2 * ξ ^ 6 / M ^ 8
  let a₁₀ : ℝ := -(64 / 5) * (1 - eₜ ^ 2); let a₉ : ℝ := 192 / 5; let a₈ : ℝ := -(96 / 5)
  have hfn : (fun u ↦ loNonSpinningInstMassRate m₁ m₂ M eₜ ξ u) = fun u ↦ c *
      (a₁₀ * ((1 - eₜ * Real.cos u) ^ 10)⁻¹ +
        (a₉ * ((1 - eₜ * Real.cos u) ^ 9)⁻¹ + a₈ * ((1 - eₜ * Real.cos u) ^ 8)⁻¹)) := by
    ext u; rw [loNonSpinningInstMassRate_eq_inv_poly m₁ m₂ M eₜ ξ u he]
    dsimp only [c, a₁₀, a₉, a₈]; ring
  have hi9 := intervalIntegrable_inv_pow_cos he 9 a₉
  have hi8 := intervalIntegrable_inv_pow_cos he 8 a₈
  have hi10 := intervalIntegrable_inv_pow_cos he 10 a₁₀
  have hi98 : IntervalIntegrable (fun u ↦ (1 - eₜ * Real.cos u) *
      (a₉ * ((1 - eₜ * Real.cos u) ^ 9)⁻¹ + a₈ * ((1 - eₜ * Real.cos u) ^ 8)⁻¹))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (hi9.add hi8).congr (fun u _ ↦ by ring)
  rw [hfn, Dynamics.keplerOrbitalAvg_const_mul, Dynamics.keplerOrbitalAvg_add hi10 hi98,
    Dynamics.keplerOrbitalAvg_add hi9 hi8, Dynamics.keplerOrbitalAvg_const_mul,
    Dynamics.keplerOrbitalAvg_const_mul, Dynamics.keplerOrbitalAvg_const_mul,
    Dynamics.keplerOrbitalAvg_inv_pow (by decide) eₜ,
    Dynamics.keplerOrbitalAvg_inv_pow (by decide) eₜ,
    Dynamics.keplerOrbitalAvg_inv_pow (by decide) eₜ,
    Dynamics.keplerInvCosAvg_nine_rpow he, Dynamics.keplerInvCosAvg_eight_rpow he,
    Dynamics.keplerInvCosAvg_seven_rpow he]
  have h1e : 0 < 1 - eₜ ^ 2 := one_sub_ecc_sq_pos he
  have hp13 : (1 - eₜ ^ 2) ^ (-(13 / 2 : ℝ)) =
      (1 - eₜ ^ 2) * ((1 - eₜ ^ 2) ^ (15 / 2 : ℝ))⁻¹ := by
    rw [Real.rpow_neg h1e.le, eq_mul_inv_iff_mul_eq₀ (Real.rpow_pos_of_pos h1e _).ne',
      inv_mul_eq_iff_eq_mul₀ (Real.rpow_pos_of_pos h1e _).ne', mul_comm,
      rpow_one_mul_rpow h1e]
    norm_num
  have hp15 : (1 - eₜ ^ 2) ^ (-(15 / 2 : ℝ)) = ((1 - eₜ ^ 2) ^ (15 / 2 : ℝ))⁻¹ :=
    Real.rpow_neg h1e.le _
  have hp17 : (1 - eₜ ^ 2) ^ (-(17 / 2 : ℝ)) =
      ((1 - eₜ ^ 2) * (1 - eₜ ^ 2) ^ (15 / 2 : ℝ))⁻¹ := by
    rw [Real.rpow_neg h1e.le, rpow_one_mul_rpow h1e]; norm_num
  rw [hp13, hp15, hp17, loNonSpinningAvgMassRate_apply, nonSpinningEnhancement_apply]
  dsimp only [c, a₁₀, a₉, a₈]
  field_simp [h1e.ne', (Real.rpow_pos_of_pos h1e (15 / 2 : ℝ)).ne']; ring

/-- At zero eccentricity, `nonSpinningEnhancement 0 = 1`. -/
theorem nonSpinningEnhancement_zero : nonSpinningEnhancement 0 = 1 := by
  simp [nonSpinningEnhancement_apply]

/-- Circular-orbit limit `nonSpinningEnhancement eₜ → 1` as `eₜ → 0`. -/
theorem tendsto_nonSpinningEnhancement_zero : Tendsto nonSpinningEnhancement (𝓝 0) (𝓝 1) := by
  have hnum : ContinuousAt (fun eₜ : ℝ ↦
      25 * eₜ ^ 8 + 740 * eₜ ^ 6 + 2040 * eₜ ^ 4 + 992 * eₜ ^ 2 + 64) 0 := by fun_prop
  have hden : ContinuousAt (fun eₜ : ℝ ↦ 64 * (1 - eₜ ^ 2) ^ (15 / 2 : ℝ)) 0 :=
    ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const
      (Or.inl (by norm_num))).const_mul 64
  rw [nonSpinningEnhancement_def]
  convert (hnum.div hden (by norm_num)).tendsto using 2; norm_num

/-- Circular-orbit mass flux of a non-rotating black hole (`eₜ = 0`). -/
theorem loNonSpinningAvgMassRate_zero_ecc (m₁ m₂ M ξ : ℝ) :
    loNonSpinningAvgMassRate m₁ m₂ M 0 ξ = 32 * m₁ ^ 6 * m₂ ^ 2 * ξ ^ 6 / (5 * M ^ 8) := by
  simp [loNonSpinningAvgMassRate_apply]

/-! ### Section 4B: Rotating black hole tidal invariants, fluxes, and `L230` erratum -/

/-- First quadratic tidal invariant `T_{ab} T^{ab}`. -/
def tidalInvariant1 (T : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := tensorContract T T

/-- Definitional formula for `tidalInvariant1`. -/
theorem tidalInvariant1_def : tidalInvariant1 = fun T ↦ tensorContract T T := by rfl

/-- Application formula for `tidalInvariant1`. -/
@[simp, grind =] theorem tidalInvariant1_apply (T : Matrix (Fin 3) (Fin 3) ℝ) :
    tidalInvariant1 T = tensorContract T T := by rfl

/-- Second quadratic tidal invariant `T_{ab} s^b T^a{}_c s^c`. -/
def tidalInvariant2 (T : Matrix (Fin 3) (Fin 3) ℝ) (s : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T a b * s b * T a c * s c

/-- Definitional formula for `tidalInvariant2`. -/
theorem tidalInvariant2_def : tidalInvariant2 = fun T s ↦
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T a b * s b * T a c * s c := by rfl

/-- Application formula for `tidalInvariant2`. -/
@[simp, grind =] theorem tidalInvariant2_apply (T : Matrix (Fin 3) (Fin 3) ℝ)
    (s : EuclideanSpace ℝ (Fin 3)) : tidalInvariant2 T s =
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, T a b * s b * T a c * s c := by rfl

/-- Sum-of-squares form of `tidalInvariant2`. -/
theorem tidalInvariant2_eq_sum_sq (T : Matrix (Fin 3) (Fin 3) ℝ) (s : EuclideanSpace ℝ (Fin 3)) :
    tidalInvariant2 T s = ∑ a : Fin 3, (∑ b : Fin 3, T a b * s b) ^ 2 := by
  rw [tidalInvariant2_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [pow_two, Fin.sum_univ_three]; ring

/-- Third quadratic tidal invariant `(T_{ab} s^a s^b)^2`. -/
def tidalInvariant3 (T : Matrix (Fin 3) (Fin 3) ℝ) (s : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑ a : Fin 3, ∑ b : Fin 3, T a b * s a * s b) ^ 2

/-- Definitional formula for `tidalInvariant3`. -/
theorem tidalInvariant3_def : tidalInvariant3 = fun T s ↦
    (∑ a : Fin 3, ∑ b : Fin 3, T a b * s a * s b) ^ 2 := by rfl

/-- Application formula for `tidalInvariant3`. -/
@[simp, grind =] theorem tidalInvariant3_apply (T : Matrix (Fin 3) (Fin 3) ℝ)
    (s : EuclideanSpace ℝ (Fin 3)) :
    tidalInvariant3 T s = (∑ a : Fin 3, ∑ b : Fin 3, T a b * s a * s b) ^ 2 := by rfl

/-- Instantaneous angular momentum rate `J̇₁` of a rotating black hole from tidal fields. -/
noncomputable def spinningAngMomRateOfTidal (m₁ χ : ℝ) (s : EuclideanSpace ℝ (Fin 3))
    (Ebar Bbar : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -(2 * m₁ ^ 5 / 45) * χ *
    (8 * (1 + 3 * χ ^ 2) * (tidalInvariant1 Ebar + tidalInvariant1 Bbar) -
      3 * (4 + 17 * χ ^ 2) * (tidalInvariant2 Ebar s + tidalInvariant2 Bbar s) +
      15 * χ ^ 2 * (tidalInvariant3 Ebar s + tidalInvariant3 Bbar s))

/-- Definitional formula for `spinningAngMomRateOfTidal`. -/
theorem spinningAngMomRateOfTidal_def : spinningAngMomRateOfTidal = fun m₁ χ s Ebar Bbar ↦
    -(2 * m₁ ^ 5 / 45) * χ *
      (8 * (1 + 3 * χ ^ 2) * (tidalInvariant1 Ebar + tidalInvariant1 Bbar) -
        3 * (4 + 17 * χ ^ 2) * (tidalInvariant2 Ebar s + tidalInvariant2 Bbar s) +
        15 * χ ^ 2 * (tidalInvariant3 Ebar s + tidalInvariant3 Bbar s)) := by rfl

/-- Application formula for `spinningAngMomRateOfTidal`. -/
@[simp, grind =] theorem spinningAngMomRateOfTidal_apply (m₁ χ : ℝ)
    (s : EuclideanSpace ℝ (Fin 3)) (Ebar Bbar : Matrix (Fin 3) (Fin 3) ℝ) :
    spinningAngMomRateOfTidal m₁ χ s Ebar Bbar = -(2 * m₁ ^ 5 / 45) * χ *
      (8 * (1 + 3 * χ ^ 2) * (tidalInvariant1 Ebar + tidalInvariant1 Bbar) -
        3 * (4 + 17 * χ ^ 2) * (tidalInvariant2 Ebar s + tidalInvariant2 Bbar s) +
        15 * χ ^ 2 * (tidalInvariant3 Ebar s + tidalInvariant3 Bbar s)) := by rfl

/-- Unrepaired literal formula `(dφ̄/dt̄) J̇₁`, omitting the spin-alignment sign factor `ε`. -/
def spinningMassRateLiteral (phidotBar Jdot₁ : ℝ) : ℝ := phidotBar * Jdot₁

/-- Definitional formula for `spinningMassRateLiteral`. -/
theorem spinningMassRateLiteral_def :
    spinningMassRateLiteral = fun phidotBar Jdot₁ ↦ phidotBar * Jdot₁ := by rfl

/-- Application formula for `spinningMassRateLiteral`. -/
@[simp, grind =] theorem spinningMassRateLiteral_apply (phidotBar Jdot₁ : ℝ) :
    spinningMassRateLiteral phidotBar Jdot₁ = phidotBar * Jdot₁ := by rfl

/-- Repaired instantaneous mass rate `ṁ₁ = ε (dφ̄/dt̄) J̇₁` with spin alignment `ε ∈ {1, -1}`. -/
def spinningMassRate (eps phidotBar Jdot₁ : ℝ) : ℝ := eps * phidotBar * Jdot₁

/-- Definitional formula for `spinningMassRate`. -/
theorem spinningMassRate_def :
    spinningMassRate = fun eps phidotBar Jdot₁ ↦ eps * phidotBar * Jdot₁ := by rfl

/-- Application formula for `spinningMassRate`. -/
@[simp, grind =] theorem spinningMassRate_apply (eps phidotBar Jdot₁ : ℝ) :
    spinningMassRate eps phidotBar Jdot₁ = eps * phidotBar * Jdot₁ := by rfl

/-- Leading-order instantaneous angular momentum flux `J̇₁` of a rotating black hole. -/
noncomputable def loSpinningInstAngMomRate (m₁ m₂ M eₜ ξ χ u : ℝ) : ℝ :=
  -(8 * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 4 * χ * (3 * χ ^ 2 + 1)) /
    (5 * M ^ 6 * (eₜ * Real.cos u - 1) ^ 6)

/-- Definitional formula for `loSpinningInstAngMomRate`. -/
theorem loSpinningInstAngMomRate_def : loSpinningInstAngMomRate = fun m₁ m₂ M eₜ ξ χ u ↦
    -(8 * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 4 * χ * (3 * χ ^ 2 + 1)) /
      (5 * M ^ 6 * (eₜ * Real.cos u - 1) ^ 6) := by rfl

/-- Application formula for `loSpinningInstAngMomRate`. -/
@[simp, grind =] theorem loSpinningInstAngMomRate_apply (m₁ m₂ M eₜ ξ χ u : ℝ) :
    loSpinningInstAngMomRate m₁ m₂ M eₜ ξ χ u =
      -(8 * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 4 * χ * (3 * χ ^ 2 + 1)) /
        (5 * M ^ 6 * (eₜ * Real.cos u - 1) ^ 6) := by rfl

/-- Leading-order instantaneous mass flux `ṁ₁` of a rotating black hole. -/
noncomputable def loSpinningInstMassRate (eps m₁ m₂ M eₜ ξ χ u : ℝ) : ℝ :=
  -(8 * eps * Real.sqrt (1 - eₜ ^ 2) * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 5 * χ * (3 * χ ^ 2 + 1)) /
    (5 * M ^ 7 * (eₜ * Real.cos u - 1) ^ 8)

/-- Definitional formula for `loSpinningInstMassRate`. -/
theorem loSpinningInstMassRate_def : loSpinningInstMassRate = fun eps m₁ m₂ M eₜ ξ χ u ↦
    -(8 * eps * Real.sqrt (1 - eₜ ^ 2) * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 5 * χ * (3 * χ ^ 2 + 1)) /
      (5 * M ^ 7 * (eₜ * Real.cos u - 1) ^ 8) := by rfl

/-- Application formula for `loSpinningInstMassRate`. -/
@[simp, grind =] theorem loSpinningInstMassRate_apply (eps m₁ m₂ M eₜ ξ χ u : ℝ) :
    loSpinningInstMassRate eps m₁ m₂ M eₜ ξ χ u =
      -(8 * eps * Real.sqrt (1 - eₜ ^ 2) * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 5 * χ * (3 * χ ^ 2 + 1)) /
        (5 * M ^ 7 * (eₜ * Real.cos u - 1) ^ 8) := by rfl

private lemma tidalInvariant2_stfProd_radialUnit_orbitalNormal (φ eps : ℝ) :
    tidalInvariant2 (stfProd (radialUnit φ) (radialUnit φ)) (eps • orbitalNormal) =
      eps ^ 2 / 9 := by
  have hn := radialUnit_norm φ
  rw [tidalInvariant2_eq_sum_sq]
  simp only [Fin.sum_univ_three, stfProd_self_apply hn]
  simp [radialUnit_apply, orbitalNormal_apply]; ring

private lemma tidalInvariant3_stfProd_radialUnit_orbitalNormal (φ eps : ℝ) :
    tidalInvariant3 (stfProd (radialUnit φ) (radialUnit φ)) (eps • orbitalNormal) =
      eps ^ 4 / 9 := by
  have hn := radialUnit_norm φ
  rw [tidalInvariant3_apply]
  simp only [Fin.sum_univ_three, stfProd_self_apply hn]
  simp [radialUnit_apply, orbitalNormal_apply]; ring

private lemma tidalInvariant2_smul (c : ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ)
    (s : EuclideanSpace ℝ (Fin 3)) : tidalInvariant2 (c • T) s = c ^ 2 * tidalInvariant2 T s := by
  simp only [tidalInvariant2_eq_sum_sq, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring

private lemma tidalInvariant3_smul (c : ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ)
    (s : EuclideanSpace ℝ (Fin 3)) : tidalInvariant3 (c • T) s = c ^ 2 * tidalInvariant3 T s := by
  simp only [tidalInvariant3_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring

private lemma tidalInvariant1_zero : tidalInvariant1 0 = 0 := by simp [tidalInvariant1_apply]
private lemma tidalInvariant2_zero (s : EuclideanSpace ℝ (Fin 3)) : tidalInvariant2 0 s = 0 := by
  simp [tidalInvariant2_apply]
private lemma tidalInvariant3_zero (s : EuclideanSpace ℝ (Fin 3)) : tidalInvariant3 0 s = 0 := by
  simp [tidalInvariant3_apply]

/-- Evaluation of `spinningAngMomRateOfTidal` on the leading-order electric tidal field and zero
magnetic field yields `loSpinningInstAngMomRate`. -/
theorem spinningAngMomRateOfTidal_loElectricTidal (eps m₁ m₂ M eₜ ξ χ u φ : ℝ)
    (heps : eps = 1 ∨ eps = -1) (hM : M ≠ 0) (he : |eₜ| < 1) (hξ : 0 < ξ) :
    spinningAngMomRateOfTidal m₁ χ (eps • orbitalNormal)
      (loElectricTidal m₂ (loRadius M eₜ ξ u) φ) 0 =
      loSpinningInstAngMomRate m₁ m₂ M eₜ ξ χ u := by
  have heps2 : eps ^ 2 = 1 := by rcases heps with rfl | rfl <;> norm_num
  have heps4 : eps ^ 4 = 1 := by rw [show eps ^ 4 = (eps ^ 2) ^ 2 by ring, heps2, one_pow]
  rw [spinningAngMomRateOfTidal_apply, tidalInvariant1_zero, tidalInvariant2_zero,
    tidalInvariant3_zero, add_zero, add_zero, add_zero, loElectricTidal_apply,
    tidalInvariant1_apply, tensorContract_smul_left, tensorContract_smul_right,
    tensorContract_stfProd_self_self (radialUnit_norm φ), tidalInvariant2_smul,
    tidalInvariant2_stfProd_radialUnit_orbitalNormal, tidalInvariant3_smul,
    tidalInvariant3_stfProd_radialUnit_orbitalNormal, heps2, heps4]
  have hD : 1 - eₜ * Real.cos u ≠ 0 := (one_sub_ecc_cos_pos he u).ne'
  have hDeq : (eₜ * Real.cos u - 1) ^ 6 = (1 - eₜ * Real.cos u) ^ 6 := by ring
  rw [loSpinningInstAngMomRate_apply, loRadius_apply, hDeq, ← rpow_one_third_sq hξ]
  field_simp [hM, hD, (Real.rpow_pos_of_pos hξ (1 / 3 : ℝ)).ne']
  rw [show (ξ ^ (1 / 3 : ℝ)) ^ 12 = ((ξ ^ (1 / 3 : ℝ)) ^ 3) ^ 4 by ring,
    rpow_one_third_cube hξ]; ring

/-- Evaluation of the repaired `spinningMassRate` on `loAzimuthalRate` yields
`loSpinningInstMassRate`. -/
theorem spinningMassRate_loElectricTidal (eps m₁ m₂ M eₜ ξ χ u φ : ℝ)
    (heps : eps = 1 ∨ eps = -1) (hM : M ≠ 0) (he : |eₜ| < 1) (hξ : 0 < ξ) :
    spinningMassRate eps (loAzimuthalRate M eₜ ξ u)
      (spinningAngMomRateOfTidal m₁ χ (eps • orbitalNormal)
        (loElectricTidal m₂ (loRadius M eₜ ξ u) φ) 0) =
      loSpinningInstMassRate eps m₁ m₂ M eₜ ξ χ u := by
  have hD : 1 - eₜ * Real.cos u ≠ 0 := (one_sub_ecc_cos_pos he u).ne'
  rw [spinningAngMomRateOfTidal_loElectricTidal eps m₁ m₂ M eₜ ξ χ u φ heps hM he hξ]
  simp only [spinningMassRate_apply, loAzimuthalRate_apply, loSpinningInstAngMomRate_apply,
    loSpinningInstMassRate_apply,
    show (eₜ * Real.cos u - 1) ^ 6 = (1 - eₜ * Real.cos u) ^ 6 by ring,
    show (eₜ * Real.cos u - 1) ^ 8 = (1 - eₜ * Real.cos u) ^ 8 by ring]
  field_simp [hM, hD]

/-- Asymptotic stability of `spinningAngMomRateOfTidal` under 1.5PN frame perturbations. -/
theorem spinningAngMomRateOfTidal_isBigO (m₁ m₂ M eₜ χ u φ : ℝ) (s : EuclideanSpace ℝ (Fin 3))
    (hM : M ≠ 0) (he : |eₜ| < 1) (Ebar Bbar : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hE : (fun ξ ↦ Ebar ξ - loElectricTidal m₂ (loRadius M eₜ ξ u) φ) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (8 / 3 : ℝ))
    (hB : Bbar =O[𝓝[>] 0] fun ξ ↦ ξ ^ (7 / 3 : ℝ)) :
    (fun ξ ↦ spinningAngMomRateOfTidal m₁ χ s (Ebar ξ) (Bbar ξ) -
      spinningAngMomRateOfTidal m₁ χ s (loElectricTidal m₂ (loRadius M eₜ ξ u) φ) 0) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (14 / 3 : ℝ) := by
  let E₀ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun ξ ↦ loElectricTidal m₂ (loRadius M eₜ ξ u) φ
  have hE₀ : E₀ =O[𝓝[>] 0] fun ξ ↦ ξ ^ (2 : ℝ) := loElectricTidal_isBigO m₂ M eₜ u φ hM he
  have hEbar : Ebar =O[𝓝[>] 0] fun ξ ↦ ξ ^ (2 : ℝ) :=
    ((hE.trans (isBigO_rpow_le (by norm_num : (2 : ℝ) ≤ 8 / 3))).add hE₀).congr_left
      fun _ ↦ by abel
  have hEsum : (fun ξ ↦ Ebar ξ + E₀ ξ) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (2 : ℝ) := hEbar.add hE₀
  have hE1 : (fun ξ ↦ tidalInvariant1 (Ebar ξ) - tidalInvariant1 (E₀ ξ)) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (14 / 3 : ℝ) := by
    have hnd : (fun ξ ↦ ‖Ebar ξ‖ - ‖E₀ ξ‖) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (8 / 3 : ℝ) :=
      (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun ξ ↦ by
        simpa only [Real.norm_eq_abs, abs_norm, one_mul] using
          abs_norm_sub_norm_le (Ebar ξ) (E₀ ξ))).trans hE.norm_left
    exact (isBigO_rpow_mul (14 / 3) hnd (hEbar.norm_left.add hE₀.norm_left)).congr_left fun ξ ↦ by
      simp only [tidalInvariant1_apply, tensorContract_self_eq_frobenius_sq]; ring
  have hE2 : (fun ξ ↦ tidalInvariant2 (Ebar ξ) s - tidalInvariant2 (E₀ ξ) s) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (14 / 3 : ℝ) := by
    have hEd (a : Fin 3) : (fun ξ ↦ ∑ b : Fin 3, s b * (Ebar ξ - E₀ ξ) a b) =O[𝓝[>] 0]
        fun ξ ↦ ξ ^ (8 / 3 : ℝ) :=
      isBigO_sum_fin3 fun b ↦ (entry_isBigO_of_matrix hE a b).const_mul_left (s b)
    have hEs (a : Fin 3) : (fun ξ ↦ ∑ b : Fin 3, s b * (Ebar ξ + E₀ ξ) a b) =O[𝓝[>] 0]
        fun ξ ↦ ξ ^ (2 : ℝ) :=
      isBigO_sum_fin3 fun b ↦ (entry_isBigO_of_matrix hEsum a b).const_mul_left (s b)
    refine (isBigO_sum_fin3 fun a ↦ isBigO_rpow_mul (14 / 3) (hEd a) (hEs a)).congr_left
      fun ξ ↦ ?_
    simp only [tidalInvariant2_eq_sum_sq, ← Finset.sum_sub_distrib, Matrix.sub_apply,
      Matrix.add_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Fin.sum_univ_three]; ring
  have hE3 : (fun ξ ↦ tidalInvariant3 (Ebar ξ) s - tidalInvariant3 (E₀ ξ) s) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (14 / 3 : ℝ) := by
    have h1 : (fun ξ ↦ ∑ a : Fin 3, ∑ b : Fin 3, (s a * s b) * (Ebar ξ - E₀ ξ) a b) =O[𝓝[>] 0]
        fun ξ ↦ ξ ^ (8 / 3 : ℝ) :=
      isBigO_sum_fin3 fun a ↦ isBigO_sum_fin3 fun b ↦
        (entry_isBigO_of_matrix hE a b).const_mul_left (s a * s b)
    have h2 : (fun ξ ↦ ∑ a : Fin 3, ∑ b : Fin 3, (s a * s b) * (Ebar ξ + E₀ ξ) a b) =O[𝓝[>] 0]
        fun ξ ↦ ξ ^ (2 : ℝ) :=
      isBigO_sum_fin3 fun a ↦ isBigO_sum_fin3 fun b ↦
        (entry_isBigO_of_matrix hEsum a b).const_mul_left (s a * s b)
    refine (isBigO_rpow_mul (14 / 3) h1 h2).congr_left fun ξ ↦ ?_
    have hs1 : (∑ a : Fin 3, ∑ b : Fin 3, Ebar ξ a b * s a * s b) -
        (∑ a : Fin 3, ∑ b : Fin 3, E₀ ξ a b * s a * s b) =
        ∑ a : Fin 3, ∑ b : Fin 3, (s a * s b) * (Ebar ξ - E₀ ξ) a b := by
      simp only [Matrix.sub_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hs2 : (∑ a : Fin 3, ∑ b : Fin 3, Ebar ξ a b * s a * s b) +
        (∑ a : Fin 3, ∑ b : Fin 3, E₀ ξ a b * s a * s b) =
        ∑ a : Fin 3, ∑ b : Fin 3, (s a * s b) * (Ebar ξ + E₀ ξ) a b := by
      simp only [Matrix.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [tidalInvariant3_apply, tidalInvariant3_apply, ← hs1, ← hs2]; ring
  have hB1 : (fun ξ ↦ tidalInvariant1 (Bbar ξ)) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (14 / 3 : ℝ) :=
    (isBigO_rpow_sq (14 / 3) hB.norm_left).congr_left fun ξ ↦ by
      simp only [tidalInvariant1_apply, tensorContract_self_eq_frobenius_sq]
  have hB2 : (fun ξ ↦ tidalInvariant2 (Bbar ξ) s) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (14 / 3 : ℝ) := by
    have hBa : ∀ a : Fin 3, (fun ξ ↦ ∑ b : Fin 3, s b * Bbar ξ a b) =O[𝓝[>] 0]
        fun ξ ↦ ξ ^ (7 / 3 : ℝ) := fun a ↦
      isBigO_sum_fin3 fun b ↦ (entry_isBigO_of_matrix hB a b).const_mul_left (s b)
    refine (isBigO_sum_fin3 fun a ↦ isBigO_rpow_sq (14 / 3) (hBa a)).congr_left
      fun ξ ↦ ?_
    rw [tidalInvariant2_eq_sum_sq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1; exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  have hB3 : (fun ξ ↦ tidalInvariant3 (Bbar ξ) s) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (14 / 3 : ℝ) := by
    have hBs : (fun ξ ↦ ∑ a : Fin 3, ∑ b : Fin 3, (s a * s b) * Bbar ξ a b) =O[𝓝[>] 0]
        fun ξ ↦ ξ ^ (7 / 3 : ℝ) :=
      isBigO_sum_fin3 fun a ↦ isBigO_sum_fin3 fun b ↦
        (entry_isBigO_of_matrix hB a b).const_mul_left (s a * s b)
    refine (isBigO_rpow_sq (14 / 3) hBs).congr_left fun ξ ↦ ?_
    rw [tidalInvariant3_apply]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  refine (((((hE1.add hB1).const_mul_left (8 * (1 + 3 * χ ^ 2))).sub
    ((hE2.add hB2).const_mul_left (3 * (4 + 17 * χ ^ 2)))).add
    ((hE3.add hB3).const_mul_left (15 * χ ^ 2))).const_mul_left
      (-(2 * m₁ ^ 5 / 45) * χ)).congr_left fun ξ ↦ ?_
  simp only [spinningAngMomRateOfTidal_apply, tidalInvariant1_zero, tidalInvariant2_zero,
    tidalInvariant3_zero, add_zero, E₀]; ring

/-- Asymptotic difference between the full black-hole-frame angular momentum rate and
`loSpinningInstAngMomRate`. -/
theorem spinningAngMomRateOfTidal_sub_lo_isBigO (eps m₁ m₂ M eₜ χ u φ : ℝ)
    (heps : eps = 1 ∨ eps = -1) (hM : M ≠ 0) (he : |eₜ| < 1)
    (Ebar Bbar : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hE : (fun ξ ↦ Ebar ξ - loElectricTidal m₂ (loRadius M eₜ ξ u) φ) =O[𝓝[>] 0]
      fun ξ ↦ ξ ^ (8 / 3 : ℝ))
    (hB : Bbar =O[𝓝[>] 0] fun ξ ↦ ξ ^ (7 / 3 : ℝ)) :
    (fun ξ ↦ spinningAngMomRateOfTidal m₁ χ (eps • orbitalNormal) (Ebar ξ) (Bbar ξ) -
      loSpinningInstAngMomRate m₁ m₂ M eₜ ξ χ u) =O[𝓝[>] 0] fun ξ ↦ ξ ^ (14 / 3 : ℝ) :=
  (spinningAngMomRateOfTidal_isBigO m₁ m₂ M eₜ χ u φ (eps • orbitalNormal) hM he Ebar Bbar
    hE hB).congr' (Filter.Eventually.mono self_mem_nhdsWithin fun ξ hξ ↦ by
      dsimp only
      rw [spinningAngMomRateOfTidal_loElectricTidal eps m₁ m₂ M eₜ ξ χ u φ heps hM he hξ]) .rfl

/-- Antialigned spin (`ε = -1`) falsifies the literal `dφ̄/dt̄ · J̇₁` mass-rate formula. -/
theorem l230_missing_eps_antialigned (m₁ m₂ M eps eₜ ξ χ u : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hM : M = totalMass m₁ m₂) (heps : eps = -1) (he : |eₜ| < 1) (hξ : 0 < ξ) (hχ : χ ≠ 0) :
    spinningMassRateLiteral (loAzimuthalRate M eₜ ξ u)
        (loSpinningInstAngMomRate m₁ m₂ M eₜ ξ χ u) =
      -loSpinningInstMassRate eps m₁ m₂ M eₜ ξ χ u ∧
    spinningMassRateLiteral (loAzimuthalRate M eₜ ξ u)
        (loSpinningInstAngMomRate m₁ m₂ M eₜ ξ χ u) ≠
      loSpinningInstMassRate eps m₁ m₂ M eₜ ξ χ u := by
  have hMpos : 0 < M := hM ▸ totalMass_pos hm₁ hm₂
  have hDpos : 0 < 1 - eₜ * Real.cos u := one_sub_ecc_cos_pos he u
  have heq : spinningMassRateLiteral (loAzimuthalRate M eₜ ξ u)
      (loSpinningInstAngMomRate m₁ m₂ M eₜ ξ χ u) =
      -loSpinningInstMassRate eps m₁ m₂ M eₜ ξ χ u := by
    subst heps
    simp only [spinningMassRateLiteral_apply, loAzimuthalRate_apply,
      loSpinningInstAngMomRate_apply, loSpinningInstMassRate_apply,
      show (eₜ * Real.cos u - 1) ^ 6 = (1 - eₜ * Real.cos u) ^ 6 by ring,
      show (eₜ * Real.cos u - 1) ^ 8 = (1 - eₜ * Real.cos u) ^ 8 by ring]
    field_simp [hMpos.ne', hDpos.ne']
  have hs : 0 < Real.sqrt (1 - eₜ ^ 2) := sqrt_one_sub_ecc_sq_pos he
  have hD : eₜ * Real.cos u - 1 ≠ 0 := by linarith
  have hχ2 : 0 < 3 * χ ^ 2 + 1 := by positivity
  have hne : loSpinningInstMassRate eps m₁ m₂ M eₜ ξ χ u ≠ 0 := by
    subst heps; rw [loSpinningInstMassRate_apply, ne_eq, div_eq_zero_iff]; push Not
    refine ⟨?_, mul_ne_zero (by positivity) (pow_ne_zero 8 hD)⟩
    simp [hm₁.ne', hm₂.ne', hξ.ne', hs.ne', hχ, hχ2.ne']
  exact ⟨heq, fun h ↦ hne (by linarith)⟩

/-- Concrete counterexample for the literal mass-rate formula at antialigned spin `ε = -1`. -/
theorem l230_missing_eps_counterexample :
    spinningMassRateLiteral (loAzimuthalRate 2 0 (1 / 100) 0)
      (loSpinningInstAngMomRate 1 1 2 0 (1 / 100) (1 / 2) 0) ≠
      loSpinningInstMassRate (-1) 1 1 2 0 (1 / 100) (1 / 2) 0 :=
  (l230_missing_eps_antialigned 1 1 2 (-1) 0 (1 / 100) (1 / 2) 0 (by norm_num) (by norm_num)
    (by simp [totalMass_apply]; norm_num) rfl (by norm_num) (by norm_num) (by norm_num)).2

/-- Disproof of the universal literal mass-rate identity under physical binary parameters. -/
theorem l230_missing_eps_disproof :
    ¬ (∀ m₁ m₂ M eps eₜ ξ χ u : ℝ, 0 < m₁ → 0 < m₂ → M = totalMass m₁ m₂ →
      (eps = 1 ∨ eps = -1) → |eₜ| < 1 → 0 < ξ → χ ≠ 0 →
      spinningMassRateLiteral (loAzimuthalRate M eₜ ξ u)
        (loSpinningInstAngMomRate m₁ m₂ M eₜ ξ χ u) =
        loSpinningInstMassRate eps m₁ m₂ M eₜ ξ χ u) := fun h ↦
  l230_missing_eps_counterexample (h 1 1 2 (-1) 0 (1 / 100) (1 / 2) 0 (by norm_num) (by norm_num)
    (by simp [totalMass_apply]; norm_num) (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num))

/-- Repaired mass-rate identity `ε φ̇ J̇₁ = ṁ₁` holds for all parameters. -/
theorem spinningMassRate_loAzimuthalRate_loSpinningInstAngMomRate (eps m₁ m₂ M eₜ ξ χ u : ℝ) :
    spinningMassRate eps (loAzimuthalRate M eₜ ξ u)
      (loSpinningInstAngMomRate m₁ m₂ M eₜ ξ χ u) =
      loSpinningInstMassRate eps m₁ m₂ M eₜ ξ χ u := by
  simp only [spinningMassRate_apply, loAzimuthalRate_apply, loSpinningInstAngMomRate_apply,
    loSpinningInstMassRate_apply,
    show (eₜ * Real.cos u - 1) ^ 6 = (1 - eₜ * Real.cos u) ^ 6 by ring,
    show (eₜ * Real.cos u - 1) ^ 8 = (1 - eₜ * Real.cos u) ^ 8 by ring]
  generalize 1 - eₜ * Real.cos u = D
  rw [show D ^ 8 = D ^ 2 * D ^ 6 by ring, show M ^ 7 = M * M ^ 6 by ring]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Eccentricity enhancement factor `𝒥_χ(e_t)` for rotating-BH angular momentum flux. -/
noncomputable def spinningAngMomEnhancement (eₜ : ℝ) : ℝ :=
  (3 * eₜ ^ 4 + 24 * eₜ ^ 2 + 8) / (8 * (1 - eₜ ^ 2) ^ (9 / 2 : ℝ))

/-- Definitional formula for `spinningAngMomEnhancement`. -/
theorem spinningAngMomEnhancement_def : spinningAngMomEnhancement = fun eₜ ↦
    (3 * eₜ ^ 4 + 24 * eₜ ^ 2 + 8) / (8 * (1 - eₜ ^ 2) ^ (9 / 2 : ℝ)) := by rfl

/-- Application formula for `spinningAngMomEnhancement`. -/
@[simp, grind =] theorem spinningAngMomEnhancement_apply (eₜ : ℝ) :
    spinningAngMomEnhancement eₜ =
      (3 * eₜ ^ 4 + 24 * eₜ ^ 2 + 8) / (8 * (1 - eₜ ^ 2) ^ (9 / 2 : ℝ)) := by rfl

/-- Eccentricity enhancement factor `ℳ_χ(e_t)` for rotating-BH mass flux. -/
noncomputable def spinningMassEnhancement (eₜ : ℝ) : ℝ :=
  (5 * eₜ ^ 6 + 90 * eₜ ^ 4 + 120 * eₜ ^ 2 + 16) / (16 * (1 - eₜ ^ 2) ^ 6)

/-- Definitional formula for `spinningMassEnhancement`. -/
theorem spinningMassEnhancement_def : spinningMassEnhancement = fun eₜ ↦
    (5 * eₜ ^ 6 + 90 * eₜ ^ 4 + 120 * eₜ ^ 2 + 16) / (16 * (1 - eₜ ^ 2) ^ 6) := by rfl

/-- Application formula for `spinningMassEnhancement`. -/
@[simp, grind =] theorem spinningMassEnhancement_apply (eₜ : ℝ) : spinningMassEnhancement eₜ =
    (5 * eₜ ^ 6 + 90 * eₜ ^ 4 + 120 * eₜ ^ 2 + 16) / (16 * (1 - eₜ ^ 2) ^ 6) := by rfl

/-- Orbit-averaged leading-order angular momentum flux `⟨J̇₁⟩` of a rotating black hole. -/
noncomputable def loSpinningAvgAngMomRate (m₁ m₂ M eₜ ξ χ : ℝ) : ℝ :=
  -(8 * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 4 * χ * (3 * χ ^ 2 + 1)) / (5 * M ^ 6) *
    spinningAngMomEnhancement eₜ

/-- Definitional formula for `loSpinningAvgAngMomRate`. -/
theorem loSpinningAvgAngMomRate_def : loSpinningAvgAngMomRate = fun m₁ m₂ M eₜ ξ χ ↦
    -(8 * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 4 * χ * (3 * χ ^ 2 + 1)) / (5 * M ^ 6) *
      spinningAngMomEnhancement eₜ := by rfl

/-- Application formula for `loSpinningAvgAngMomRate`. -/
@[simp, grind =] theorem loSpinningAvgAngMomRate_apply (m₁ m₂ M eₜ ξ χ : ℝ) :
    loSpinningAvgAngMomRate m₁ m₂ M eₜ ξ χ = -(8 * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 4 * χ *
      (3 * χ ^ 2 + 1)) / (5 * M ^ 6) * spinningAngMomEnhancement eₜ := by rfl

/-- Orbit-averaged leading-order mass flux `⟨ṁ₁⟩` of a rotating black hole. -/
noncomputable def loSpinningAvgMassRate (eps m₁ m₂ M eₜ ξ χ : ℝ) : ℝ :=
  -(8 * eps * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 5 * χ * (3 * χ ^ 2 + 1)) / (5 * M ^ 7) *
    spinningMassEnhancement eₜ

/-- Definitional formula for `loSpinningAvgMassRate`. -/
theorem loSpinningAvgMassRate_def : loSpinningAvgMassRate = fun eps m₁ m₂ M eₜ ξ χ ↦
    -(8 * eps * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 5 * χ * (3 * χ ^ 2 + 1)) / (5 * M ^ 7) *
      spinningMassEnhancement eₜ := by rfl

/-- Application formula for `loSpinningAvgMassRate`. -/
@[simp, grind =] theorem loSpinningAvgMassRate_apply (eps m₁ m₂ M eₜ ξ χ : ℝ) :
    loSpinningAvgMassRate eps m₁ m₂ M eₜ ξ χ = -(8 * eps * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 5 * χ *
      (3 * χ ^ 2 + 1)) / (5 * M ^ 7) * spinningMassEnhancement eₜ := by rfl

/-- Orbit average of `loSpinningInstAngMomRate` equals `loSpinningAvgAngMomRate`. -/
theorem keplerOrbitalAvg_loSpinningInstAngMomRate (m₁ m₂ M : ℝ) {eₜ : ℝ} (ξ χ : ℝ)
    (he : |eₜ| < 1) :
    Dynamics.keplerOrbitalAvg eₜ (fun u ↦ loSpinningInstAngMomRate m₁ m₂ M eₜ ξ χ u) =
      loSpinningAvgAngMomRate m₁ m₂ M eₜ ξ χ := by
  let c : ℝ := -(8 * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 4 * χ * (3 * χ ^ 2 + 1)) / (5 * M ^ 6)
  have hfn : (fun u ↦ loSpinningInstAngMomRate m₁ m₂ M eₜ ξ χ u) =
      fun u ↦ c * ((1 - eₜ * Real.cos u) ^ 6)⁻¹ := by
    ext u
    simp only [loSpinningInstAngMomRate_apply, c,
      show (eₜ * Real.cos u - 1) ^ 6 = (1 - eₜ * Real.cos u) ^ 6 by ring,
      div_eq_mul_inv, mul_inv]; ring
  have h1e : 0 < 1 - eₜ ^ 2 := one_sub_ecc_sq_pos he
  rw [hfn, Dynamics.keplerOrbitalAvg_const_mul, Dynamics.keplerOrbitalAvg_inv_pow (by decide) eₜ,
    Dynamics.keplerInvCosAvg_five_rpow he, Real.rpow_neg h1e.le, loSpinningAvgAngMomRate_apply,
    spinningAngMomEnhancement_apply]
  dsimp only [c]; ring

/-- Orbit average of `loSpinningInstMassRate` equals `loSpinningAvgMassRate`. -/
theorem keplerOrbitalAvg_loSpinningInstMassRate (eps m₁ m₂ M : ℝ) {eₜ : ℝ} (ξ χ : ℝ)
    (he : |eₜ| < 1) :
    Dynamics.keplerOrbitalAvg eₜ (fun u ↦ loSpinningInstMassRate eps m₁ m₂ M eₜ ξ χ u) =
      loSpinningAvgMassRate eps m₁ m₂ M eₜ ξ χ := by
  let s : ℝ := Real.sqrt (1 - eₜ ^ 2)
  let c : ℝ := -(8 * eps * s * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 5 * χ * (3 * χ ^ 2 + 1)) / (5 * M ^ 7)
  have hfn : (fun u ↦ loSpinningInstMassRate eps m₁ m₂ M eₜ ξ χ u) =
      fun u ↦ c * ((1 - eₜ * Real.cos u) ^ 8)⁻¹ := by
    ext u
    simp only [loSpinningInstMassRate_apply, c, s,
      show (eₜ * Real.cos u - 1) ^ 8 = (1 - eₜ * Real.cos u) ^ 8 by ring,
      div_eq_mul_inv, mul_inv]; ring
  have h1e : 0 < 1 - eₜ ^ 2 := one_sub_ecc_sq_pos he
  have hs_ne : s ≠ 0 := (sqrt_one_sub_ecc_sq_pos he).ne'
  rw [hfn, Dynamics.keplerOrbitalAvg_const_mul, Dynamics.keplerOrbitalAvg_inv_pow (by decide) eₜ,
    Dynamics.keplerInvCosAvg_seven he, loSpinningAvgMassRate_apply, spinningMassEnhancement_apply]
  dsimp only [c, s]; field_simp [h1e.ne', hs_ne]; ring

/-- At zero eccentricity, `spinningAngMomEnhancement 0 = 1`. -/
theorem spinningAngMomEnhancement_zero : spinningAngMomEnhancement 0 = 1 := by
  simp [spinningAngMomEnhancement_apply]

/-- At zero eccentricity, `spinningMassEnhancement 0 = 1`. -/
theorem spinningMassEnhancement_zero : spinningMassEnhancement 0 = 1 := by
  simp [spinningMassEnhancement_apply]

/-- Circular-orbit limit `spinningAngMomEnhancement eₜ → 1` as `eₜ → 0`. -/
theorem tendsto_spinningAngMomEnhancement_zero :
    Tendsto spinningAngMomEnhancement (𝓝 0) (𝓝 1) := by
  have hnum : ContinuousAt (fun eₜ : ℝ ↦ 3 * eₜ ^ 4 + 24 * eₜ ^ 2 + 8) 0 := by fun_prop
  have hden : ContinuousAt (fun eₜ : ℝ ↦ 8 * (1 - eₜ ^ 2) ^ (9 / 2 : ℝ)) 0 :=
    ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const
      (Or.inl (by norm_num))).const_mul 8
  rw [spinningAngMomEnhancement_def]
  convert (hnum.div hden (by norm_num)).tendsto using 2; norm_num

/-- Circular-orbit limit `spinningMassEnhancement eₜ → 1` as `eₜ → 0`. -/
theorem tendsto_spinningMassEnhancement_zero :
    Tendsto spinningMassEnhancement (𝓝 0) (𝓝 1) := by
  have hnum : ContinuousAt (fun eₜ : ℝ ↦ 5 * eₜ ^ 6 + 90 * eₜ ^ 4 + 120 * eₜ ^ 2 + 16) 0 := by
    fun_prop
  have hden : ContinuousAt (fun eₜ : ℝ ↦ 16 * (1 - eₜ ^ 2) ^ 6) 0 := by fun_prop
  rw [spinningMassEnhancement_def]
  convert (hnum.div hden (by norm_num)).tendsto using 2; norm_num

/-- Circular-orbit angular momentum flux of a rotating black hole (`eₜ = 0`). -/
theorem loSpinningAvgAngMomRate_zero_ecc (m₁ m₂ M ξ χ : ℝ) :
    loSpinningAvgAngMomRate m₁ m₂ M 0 ξ χ =
      -(8 * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 4 * χ * (3 * χ ^ 2 + 1)) / (5 * M ^ 6) := by
  simp [loSpinningAvgAngMomRate_apply]

/-- Circular-orbit mass flux of a rotating black hole (`eₜ = 0`). -/
theorem loSpinningAvgMassRate_zero_ecc (eps m₁ m₂ M ξ χ : ℝ) :
    loSpinningAvgMassRate eps m₁ m₂ M 0 ξ χ =
      -(8 * eps * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 5 * χ * (3 * χ ^ 2 + 1)) / (5 * M ^ 7) := by
  simp [loSpinningAvgMassRate_apply]

/-! ### Enhancement ordering, monotonicity, high-eccentricity values, and physical signs -/

/-- For nonzero eccentricity `0 < |eₜ| < 1`, `1 < 𝒥_χ(eₜ)`. -/
theorem one_lt_spinningAngMomEnhancement {eₜ : ℝ} (he0 : eₜ ≠ 0) (he : |eₜ| < 1) :
    1 < spinningAngMomEnhancement eₜ := by
  have h1e := one_sub_ecc_sq_pos he
  have hx := sq_pos_of_ne_zero he0
  have hpow : (1 - eₜ ^ 2) ^ (9 / 2 : ℝ) < 1 :=
    Real.rpow_lt_one h1e.le (by linarith) (by norm_num)
  rw [spinningAngMomEnhancement_apply, one_lt_div (by positivity)]; nlinarith

/-- For nonzero eccentricity `0 < |eₜ| < 1`, `𝒥_χ(eₜ) < ℳ_χ(eₜ)`. -/
theorem spinningAngMomEnhancement_lt_spinningMassEnhancement {eₜ : ℝ} (he0 : eₜ ≠ 0)
    (he : |eₜ| < 1) : spinningAngMomEnhancement eₜ < spinningMassEnhancement eₜ := by
  have h1e := one_sub_ecc_sq_pos he; have hx := sq_pos_of_ne_zero he0
  have hp : (1 - eₜ ^ 2) ^ (9 / 2 : ℝ) * (1 - eₜ ^ 2) ^ (3 / 2 : ℝ) = (1 - eₜ ^ 2) ^ 6 := by
    rw [← Real.rpow_add h1e, ← Real.rpow_natCast (1 - eₜ ^ 2) 6]; norm_num
  have hp32 : (1 - eₜ ^ 2) ^ (3 / 2 : ℝ) < 1 :=
    Real.rpow_lt_one h1e.le (by linarith) (by norm_num)
  have hlt : 2 * (3 * eₜ ^ 4 + 24 * eₜ ^ 2 + 8) * (1 - eₜ ^ 2) ^ (3 / 2 : ℝ) <
      5 * eₜ ^ 6 + 90 * eₜ ^ 4 + 120 * eₜ ^ 2 + 16 := by
    have h1 : 2 * (3 * eₜ ^ 4 + 24 * eₜ ^ 2 + 8) * (1 - eₜ ^ 2) ^ (3 / 2 : ℝ) <
        2 * (3 * eₜ ^ 4 + 24 * eₜ ^ 2 + 8) := mul_lt_of_lt_one_right (by positivity) hp32
    have h2 : 0 < 5 * eₜ ^ 6 + 84 * eₜ ^ 4 + 72 * eₜ ^ 2 := by positivity
    linarith
  rw [spinningAngMomEnhancement_apply, spinningMassEnhancement_apply,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  calc (3 * eₜ ^ 4 + 24 * eₜ ^ 2 + 8) * (16 * (1 - eₜ ^ 2) ^ 6)
      = (8 * (1 - eₜ ^ 2) ^ (9 / 2 : ℝ)) * (2 * (3 * eₜ ^ 4 + 24 * eₜ ^ 2 + 8) *
          (1 - eₜ ^ 2) ^ (3 / 2 : ℝ)) := by rw [← hp]; ring
    _ < (8 * (1 - eₜ ^ 2) ^ (9 / 2 : ℝ)) * (5 * eₜ ^ 6 + 90 * eₜ ^ 4 + 120 * eₜ ^ 2 + 16) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
    _ = _ := by ring

/-- For nonzero eccentricity `0 < |eₜ| < 1`, `ℳ_χ(eₜ) < ℳ(eₜ)`. -/
theorem spinningMassEnhancement_lt_nonSpinningEnhancement {eₜ : ℝ} (he0 : eₜ ≠ 0)
    (he : |eₜ| < 1) : spinningMassEnhancement eₜ < nonSpinningEnhancement eₜ := by
  have h1e := one_sub_ecc_sq_pos he; have hx := sq_pos_of_ne_zero he0
  have hp : (1 - eₜ ^ 2) ^ 6 * (1 - eₜ ^ 2) ^ (3 / 2 : ℝ) = (1 - eₜ ^ 2) ^ (15 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (1 - eₜ ^ 2) 6, ← Real.rpow_add h1e]; norm_num
  have hp32 : (1 - eₜ ^ 2) ^ (3 / 2 : ℝ) < 1 :=
    Real.rpow_lt_one h1e.le (by linarith) (by norm_num)
  have hlt : 4 * (5 * eₜ ^ 6 + 90 * eₜ ^ 4 + 120 * eₜ ^ 2 + 16) * (1 - eₜ ^ 2) ^ (3 / 2 : ℝ) <
      25 * eₜ ^ 8 + 740 * eₜ ^ 6 + 2040 * eₜ ^ 4 + 992 * eₜ ^ 2 + 64 := by
    have h1 : 4 * (5 * eₜ ^ 6 + 90 * eₜ ^ 4 + 120 * eₜ ^ 2 + 16) *
        (1 - eₜ ^ 2) ^ (3 / 2 : ℝ) < 4 * (5 * eₜ ^ 6 + 90 * eₜ ^ 4 + 120 * eₜ ^ 2 + 16) :=
      mul_lt_of_lt_one_right (by positivity) hp32
    have h2 : 0 < 25 * eₜ ^ 8 + 720 * eₜ ^ 6 + 1680 * eₜ ^ 4 + 512 * eₜ ^ 2 := by positivity
    linarith
  rw [spinningMassEnhancement_apply, nonSpinningEnhancement_apply,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  calc (5 * eₜ ^ 6 + 90 * eₜ ^ 4 + 120 * eₜ ^ 2 + 16) * (64 * (1 - eₜ ^ 2) ^ (15 / 2 : ℝ))
      = (16 * (1 - eₜ ^ 2) ^ 6) * (4 * (5 * eₜ ^ 6 + 90 * eₜ ^ 4 + 120 * eₜ ^ 2 + 16) *
          (1 - eₜ ^ 2) ^ (3 / 2 : ℝ)) := by rw [← hp]; ring
    _ < (16 * (1 - eₜ ^ 2) ^ 6) *
          (25 * eₜ ^ 8 + 740 * eₜ ^ 6 + 2040 * eₜ ^ 4 + 992 * eₜ ^ 2 + 64) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
    _ = _ := by ring

/-- Positivity of `spinningAngMomEnhancement` for `|eₜ| < 1`. -/
theorem spinningAngMomEnhancement_pos {eₜ : ℝ} (he : |eₜ| < 1) :
    0 < spinningAngMomEnhancement eₜ := by
  have h1e := one_sub_ecc_sq_pos he; rw [spinningAngMomEnhancement_apply]; positivity

/-- Positivity of `spinningMassEnhancement` for `|eₜ| < 1`. -/
theorem spinningMassEnhancement_pos {eₜ : ℝ} (he : |eₜ| < 1) :
    0 < spinningMassEnhancement eₜ := by
  have h1e := one_sub_ecc_sq_pos he; rw [spinningMassEnhancement_apply]; positivity

/-- Positivity of `nonSpinningEnhancement` for `|eₜ| < 1`. -/
theorem nonSpinningEnhancement_pos {eₜ : ℝ} (he : |eₜ| < 1) :
    0 < nonSpinningEnhancement eₜ := by
  have h1e := one_sub_ecc_sq_pos he; rw [nonSpinningEnhancement_apply]; positivity

/-- Strict monotonicity of `spinningAngMomEnhancement` on `[0, 1)`. -/
theorem strictMonoOn_spinningAngMomEnhancement :
    StrictMonoOn spinningAngMomEnhancement (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have hsq : x ^ 2 < y ^ 2 := by nlinarith [hx.1, hy.1]
  have hsq2 : x ^ 4 < y ^ 4 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hden : 8 * (1 - y ^ 2) ^ (9 / 2 : ℝ) < 8 * (1 - x ^ 2) ^ (9 / 2 : ℝ) :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow h1y.le (by linarith) (by norm_num)) (by norm_num)
  rw [spinningAngMomEnhancement_apply, spinningAngMomEnhancement_apply]
  exact div_lt_div_of_pos_lt (by positivity) (by linarith) (by positivity) hden

/-- Strict monotonicity of `spinningMassEnhancement` on `[0, 1)`. -/
theorem strictMonoOn_spinningMassEnhancement :
    StrictMonoOn spinningMassEnhancement (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have hsq : x ^ 2 < y ^ 2 := by nlinarith [hx.1, hy.1]
  have hsq2 : x ^ 4 < y ^ 4 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hsq3 : x ^ 6 < y ^ 6 := by nlinarith [pow_nonneg hx.1 4, pow_nonneg hy.1 4]
  have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hden : 16 * (1 - y ^ 2) ^ 6 < 16 * (1 - x ^ 2) ^ 6 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) h1y.le (by norm_num)) (by norm_num)
  rw [spinningMassEnhancement_apply, spinningMassEnhancement_apply]
  exact div_lt_div_of_pos_lt (by positivity) (by linarith) (by positivity) hden

/-- Strict monotonicity of `nonSpinningEnhancement` on `[0, 1)`. -/
theorem strictMonoOn_nonSpinningEnhancement :
    StrictMonoOn nonSpinningEnhancement (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have hsq : x ^ 2 < y ^ 2 := by nlinarith [hx.1, hy.1]
  have hsq2 : x ^ 4 < y ^ 4 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hsq3 : x ^ 6 < y ^ 6 := by nlinarith [pow_nonneg hx.1 4, pow_nonneg hy.1 4]
  have hsq4 : x ^ 8 < y ^ 8 := by nlinarith [pow_nonneg hx.1 6, pow_nonneg hy.1 6]
  have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hden : 64 * (1 - y ^ 2) ^ (15 / 2 : ℝ) < 64 * (1 - x ^ 2) ^ (15 / 2 : ℝ) :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow h1y.le (by linarith) (by norm_num)) (by norm_num)
  rw [nonSpinningEnhancement_apply, nonSpinningEnhancement_apply]
  exact div_lt_div_of_pos_lt (by positivity) (by linarith) (by positivity) hden

private lemma one_sub_four_fifths_sq_rpow (n : ℕ) :
    (1 - (4 / 5 : ℝ) ^ 2) ^ ((n : ℝ) / 2) = (3 / 5 : ℝ) ^ n := by
  rw [show (1 - (4 / 5 : ℝ) ^ 2) = (3 / 5 : ℝ) ^ 2 by norm_num,
    ← Real.rpow_natCast (3 / 5 : ℝ) 2, ← Real.rpow_mul (by norm_num),
    show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by norm_num; ring, Real.rpow_natCast]

/-- High-eccentricity bound `100 < 𝒥_χ(4/5)`. -/
theorem spinningAngMomEnhancement_four_fifths_gt_hundred :
    100 < spinningAngMomEnhancement (4 / 5) := by
  rw [spinningAngMomEnhancement_apply, show (9 / 2 : ℝ) = ((9 : ℕ) : ℝ) / 2 by norm_num,
    one_sub_four_fifths_sq_rpow 9]
  norm_num

/-- High-eccentricity bound `1000 < ℳ_χ(4/5)`. -/
theorem spinningMassEnhancement_four_fifths_gt_thousand :
    1000 < spinningMassEnhancement (4 / 5) := by
  rw [spinningMassEnhancement_apply]; norm_num

/-- High-eccentricity bound `10000 < ℳ(4/5)`. -/
theorem nonSpinningEnhancement_four_fifths_gt_ten_thousand :
    10000 < nonSpinningEnhancement (4 / 5) := by
  rw [nonSpinningEnhancement_apply, show (15 / 2 : ℝ) = ((15 : ℕ) : ℝ) / 2 by norm_num,
    one_sub_four_fifths_sq_rpow 15]
  norm_num

/-- For `χ > 0`, the rotating black hole loses angular momentum (`⟨J̇₁⟩ < 0`). -/
theorem loSpinningAvgAngMomRate_neg {m₁ m₂ M eₜ ξ χ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hM : 0 < M) (he : |eₜ| < 1) (hξ : 0 < ξ) (hχ : 0 < χ) :
    loSpinningAvgAngMomRate m₁ m₂ M eₜ ξ χ < 0 := by
  have hJ := spinningAngMomEnhancement_pos he
  rw [loSpinningAvgAngMomRate_apply, neg_div]
  have hpos : 0 < (8 * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 4 * χ * (3 * χ ^ 2 + 1)) / (5 * M ^ 6) *
      spinningAngMomEnhancement eₜ := by positivity
  linarith

/-- For `eₜ ≠ 0` and `χ > 0`, eccentric angular-momentum loss strictly exceeds circular loss. -/
theorem loSpinningAvgAngMomRate_lt_circular {m₁ m₂ M eₜ ξ χ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hM : 0 < M) (he0 : eₜ ≠ 0) (he : |eₜ| < 1) (hξ : 0 < ξ) (hχ : 0 < χ) :
    loSpinningAvgAngMomRate m₁ m₂ M eₜ ξ χ < loSpinningAvgAngMomRate m₁ m₂ M 0 ξ χ := by
  have h1 := one_lt_spinningAngMomEnhancement he0 he
  have hc : 0 < (8 * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 4 * χ * (3 * χ ^ 2 + 1)) / (5 * M ^ 6) := by positivity
  rw [loSpinningAvgAngMomRate_zero_ecc, loSpinningAvgAngMomRate_apply, neg_div]
  nlinarith

/-- When `ε χ > 0`, the rotating black hole loses mass (`⟨ṁ₁⟩ < 0`). -/
theorem loSpinningAvgMassRate_neg_of_mul_pos {eps m₁ m₂ M eₜ ξ χ : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hM : 0 < M) (he : |eₜ| < 1) (hξ : 0 < ξ) (hsign : 0 < eps * χ) :
    loSpinningAvgMassRate eps m₁ m₂ M eₜ ξ χ < 0 := by
  have hMχ := spinningMassEnhancement_pos he
  have hfac : 0 < 8 * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 5 * (3 * χ ^ 2 + 1) / (5 * M ^ 7) *
      spinningMassEnhancement eₜ := by positivity
  rw [loSpinningAvgMassRate_apply, show -(8 * eps * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 5 * χ *
    (3 * χ ^ 2 + 1)) / (5 * M ^ 7) * spinningMassEnhancement eₜ = -(eps * χ) *
    (8 * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 5 * (3 * χ ^ 2 + 1) / (5 * M ^ 7) * spinningMassEnhancement eₜ)
    by ring]
  nlinarith

/-- When `ε χ < 0`, the rotating black hole gains mass (`⟨ṁ₁⟩ > 0`). -/
theorem loSpinningAvgMassRate_pos_of_mul_neg {eps m₁ m₂ M eₜ ξ χ : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hM : 0 < M) (he : |eₜ| < 1) (hξ : 0 < ξ) (hsign : eps * χ < 0) :
    0 < loSpinningAvgMassRate eps m₁ m₂ M eₜ ξ χ := by
  have hMχ := spinningMassEnhancement_pos he
  have hfac : 0 < 8 * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 5 * (3 * χ ^ 2 + 1) / (5 * M ^ 7) *
      spinningMassEnhancement eₜ := by positivity
  rw [loSpinningAvgMassRate_apply, show -(8 * eps * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 5 * χ *
    (3 * χ ^ 2 + 1)) / (5 * M ^ 7) * spinningMassEnhancement eₜ = -(eps * χ) *
    (8 * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 5 * (3 * χ ^ 2 + 1) / (5 * M ^ 7) * spinningMassEnhancement eₜ)
    by ring]
  nlinarith

/-- For `eₜ ≠ 0`, `ε ≠ 0`, and `χ ≠ 0`, eccentric rotating-BH mass flux strictly exceeds
circular magnitude. -/
theorem abs_loSpinningAvgMassRate_gt_circular {eps m₁ m₂ M eₜ ξ χ : ℝ} (heps : eps ≠ 0)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hM : 0 < M) (he0 : eₜ ≠ 0) (he : |eₜ| < 1) (hξ : 0 < ξ)
    (hχ : χ ≠ 0) :
    |loSpinningAvgMassRate eps m₁ m₂ M 0 ξ χ| < |loSpinningAvgMassRate eps m₁ m₂ M eₜ ξ χ| := by
  have h1 : 1 < spinningMassEnhancement eₜ :=
    (one_lt_spinningAngMomEnhancement he0 he).trans
      (spinningAngMomEnhancement_lt_spinningMassEnhancement he0 he)
  have hc : 0 < |-(8 * eps * m₁ ^ 5 * m₂ ^ 2 * ξ ^ 5 * χ * (3 * χ ^ 2 + 1)) / (5 * M ^ 7)| := by
    rw [abs_pos, ne_eq, neg_div, neg_eq_zero, div_eq_zero_iff]; push Not
    refine ⟨?_, by positivity⟩
    simp [heps, hm₁.ne', hm₂.ne', hξ.ne', hχ, (by positivity : (0 : ℝ) < 3 * χ ^ 2 + 1).ne']
  rw [loSpinningAvgMassRate_zero_ecc, loSpinningAvgMassRate_apply, abs_mul,
    abs_of_pos (spinningMassEnhancement_pos he)]
  nlinarith

/-- Non-rotating black hole orbit-averaged mass flux is positive for `|eₜ| < 1`. -/
theorem loNonSpinningAvgMassRate_pos {m₁ m₂ M eₜ ξ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hM : 0 < M)
    (he : |eₜ| < 1) (hξ : 0 < ξ) : 0 < loNonSpinningAvgMassRate m₁ m₂ M eₜ ξ := by
  have hM0 := nonSpinningEnhancement_pos he; rw [loNonSpinningAvgMassRate_apply]; positivity

/-- For nonzero eccentricity, non-rotating BH orbit-averaged mass flux exceeds circular flux. -/
theorem loNonSpinningAvgMassRate_gt_circular {m₁ m₂ M eₜ ξ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hM : 0 < M) (he0 : eₜ ≠ 0) (he : |eₜ| < 1) (hξ : 0 < ξ) :
    loNonSpinningAvgMassRate m₁ m₂ M 0 ξ < loNonSpinningAvgMassRate m₁ m₂ M eₜ ξ := by
  have h1 : 1 < nonSpinningEnhancement eₜ :=
    ((one_lt_spinningAngMomEnhancement he0 he).trans
      (spinningAngMomEnhancement_lt_spinningMassEnhancement he0 he)).trans
      (spinningMassEnhancement_lt_nonSpinningEnhancement he0 he)
  have hc : 0 < 32 * m₁ ^ 6 * m₂ ^ 2 * ξ ^ 6 / (5 * M ^ 8) := by positivity
  rw [loNonSpinningAvgMassRate_zero_ecc, loNonSpinningAvgMassRate_apply]; nlinarith

end Papers.arxiv_2305_03771
end
