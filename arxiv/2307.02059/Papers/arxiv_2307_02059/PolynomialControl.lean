module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fattah Sakuldee, Behnam Tonekaboni, "Noise
   Decoupling for State Transfer in Continuous Variable Systems", arXiv:2307.02059 (v1),
   https://arxiv.org/abs/2307.02059v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02059.SqueezeOps
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Quadratic `ℤ₄`, Squeezing-Pair `𝒢_S`, and Non-Gaussian `ℤ₂ₘ` Control Groups

Cyclic phase-rotation decoupling for quadratic Gaussian generators (`𝒢_S = {1, R_{π/2}}` and
`ℤ₄`) and degree-`m` polynomial non-Gaussian generators (`ℤ₂ₘ`) on `𝓢(ℝ, ℂ)` and `CVHilbert` for
`arXiv:2307.02059v1`:

* Combined quadratic displacement-and-squeezing generator `quadNoiseGen` (`main.tex:95, 549`,
  Eq. `(6)` & `(75)`) and degree-`m` polynomial generator `polyNoiseGen` (`main.tex:564`,
  Eq. `(78)`).
* Two-element squeezing control set `𝒢_S = {1, R_{π/2}}` (`main.tex:457–468`,
  Eqs. `(61)–(63)`): `(1/2)(R_0† T R_0 + R_{π/2}† T R_{π/2}) = 0` for `â²`, `(â†)²`, and
  `quadNoiseGen 0 z`.
* Cyclic phase-rotation group homomorphism `phaseRotZMod m : Multiplicative (ZMod (2 * m)) →*
  (CVHilbert ≃ₗᵢ[ℂ] CVHilbert)` (`ℤ₄` for `m = 2`, Eq. `(76)`, and `ℤ₂ₘ` in general, Eq. `(79)`).
* Exact geometric-series root-of-unity vanishing (`sum_exp_zmod_phase_eq_zero`,
  `sum_exp_neg_zmod_phase_eq_zero`) and Fock-basis group-average vanishing
  (`rotConjHermite_polyNoiseGen_average_zero`, `rotConjHermite_quadNoiseGen_average_zero`,
  `rotConjFockSum_polyNoiseGen_average_zero`, `rotConjFockSum_quadNoiseGen_average_zero`).
* Sharpness counterexamples (`rotConjHermite_annihilateOp_pow_two_mul_ne_zero` at `p = 2 * m`,
  and `rotConjHermite_zmod2_quadNoiseGen_ne_zero` showing `ℤ₂` fails on squeezing while `ℤ₄`
  succeeds).

## Main declarations

* `Papers.arxiv_2307_02059.quadNoiseGen`, `polyNoiseGen`, `phaseRotZMod`
* `Papers.arxiv_2307_02059.rotConjHermite`, `rotConjFockSum`
* `Papers.arxiv_2307_02059.rotConjHermite_squeeze_pair_quadNoiseGen_average_zero`
* `Papers.arxiv_2307_02059.rotConjFockSum_squeeze_pair_quadNoiseGen_average_zero`
* `Papers.arxiv_2307_02059.rotConjHermite_polyNoiseGen_average_zero`
* `Papers.arxiv_2307_02059.rotConjHermite_quadNoiseGen_average_zero`
* `Papers.arxiv_2307_02059.rotConjHermite_zmod2_quadNoiseGen_ne_zero`

## Source correspondence

* `sec:squeezing-noise-real` (`\label{eq:G_S-squeeze}`–`\label{eq:squeeze-gen-average}`,
  `main.tex:457–468`, Eqs. `(61)–(63)`):
  `rotConjHermite_squeeze_pair_annihilateOp_sq_average_zero`,
  `rotConjHermite_squeeze_pair_createOp_sq_average_zero`,
  `rotConjHermite_squeeze_pair_quadNoiseGen_average_zero`,
  `rotConjFockSum_squeeze_pair_*`.
* `sec:setup` & `sec:protocol-mix-noise` (`main.tex:95, 549–578`, Eq. `(6)`, Eqs. `(75)–(80)`):
  `quadNoiseGen`, `polyNoiseGen`, `phaseRotZMod`, `rotConjHermite_polyNoiseGen_average_zero`,
  `rotConjHermite_quadNoiseGen_average_zero`.

## Formalization Notes

* Sec. 4.3 (`main.tex:570`) writes `g₁† â g₁ = e^{iπ/m} â` for `g₁ = e^{-iπ â â† / m}`;
  the conjugate phase is `e^{-iπ/m}` (`phaseRotationOp_conj_annihilateOp_pow_hermite`), while
  the geometric-series vanishing `sum_exp_neg_zmod_phase_eq_zero` and `sum_exp_zmod_phase_eq_zero`
  hold for both signs across `1 ≤ p ≤ m`.
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open MeasureTheory Filter Topology ContinuousLinearMap SchwartzMap TauCeti
open scoped ENNReal InnerProductSpace Real

section NonGaussianControl

/-- Combined quadratic displacement-and-squeezing generator on `𝓢(ℝ, ℂ)` (Sec. 2.2
`main.tex:95` Eq. `(6)`, Sec. 4.3 `main.tex:549` Eq. `(75)`):
`G(α, z) = (1/2)(z* â² - z (â†)²) + (α â† - α* â)`. -/
def quadNoiseGen (α z : ℂ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((2 : ℂ)⁻¹) • (star z • annihilateOp.comp annihilateOp - z • createOp.comp createOp) +
    (α • createOp - star α • annihilateOp)

theorem quadNoiseGen_def (α z : ℂ) :
    quadNoiseGen α z =
      ((2 : ℂ)⁻¹) • (star z • annihilateOp.comp annihilateOp - z • createOp.comp createOp) +
        (α • createOp - star α • annihilateOp) :=
  quadNoiseGen.eq_1 α z

@[simp]
theorem quadNoiseGen_apply (α z : ℂ) (ψ : 𝓢(ℝ, ℂ)) :
    quadNoiseGen α z ψ =
      ((2 : ℂ)⁻¹) • (star z • annihilateOp (annihilateOp ψ) - z • createOp (createOp ψ)) +
        (α • createOp ψ - star α • annihilateOp ψ) := by
  rw [quadNoiseGen_def]
  simp

/-- Degree-`m` polynomial non-Gaussian noise generator on `𝓢(ℝ, ℂ)` (Sec. 4.3, `main.tex:564`,
Eq. `(78)`): `G(b) = ∑_{k=1}^m (b_k â^k + b_k* (â†)^k)`. -/
def polyNoiseGen (m : ℕ) (b : Fin m → ℂ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ∑ k : Fin m, (b k • annihilateOp ^ (k.val + 1) + star (b k) • createOp ^ (k.val + 1))

theorem polyNoiseGen_def (m : ℕ) (b : Fin m → ℂ) :
    polyNoiseGen m b =
      ∑ k : Fin m, (b k • annihilateOp ^ (k.val + 1) + star (b k) • createOp ^ (k.val + 1)) :=
  polyNoiseGen.eq_1 m b

@[simp]
theorem polyNoiseGen_apply (m : ℕ) (b : Fin m → ℂ) (ψ : 𝓢(ℝ, ℂ)) :
    polyNoiseGen m b ψ =
      ∑ k : Fin m,
        (b k • (annihilateOp ^ (k.val + 1)) ψ + star (b k) • (createOp ^ (k.val + 1)) ψ) := by
  rw [polyNoiseGen_def]
  simp

/-- Exponentiation by multiplication in `E →L[ℂ] E` agrees with functional iteration `T^[p]`. -/
theorem clm_pow_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (T : E →L[ℂ] E) (p : ℕ) (φ : E) :
    (T ^ p) φ = (T^[p]) φ := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      Function.iterate_succ_apply']

private lemma phaseRotationOp_nat_mul_two_pi (q : ℕ) (ψ : CVHilbert) :
    phaseRotationOp ((q : ℝ) * (2 * Real.pi)) ψ = ψ := by
  induction q with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm, phaseRotationOp_add,
      phaseRotationOp_two_pi]
    exact ih

/-- Cyclic phase-rotation group homomorphism `ℤ₂ₘ →* (CVHilbert ≃ₗᵢ[ℂ] CVHilbert)` sending
`j` to `R_{j π / m}` (Sec. 4.3, `main.tex:553, 568`, Eqs. `(76)` & `(79)`). Uses
`Multiplicative (ZMod (2 * m))` so the group law corresponds to addition modulo `2 * m`. -/
def phaseRotZMod (m : ℕ) [NeZero m] :
    Multiplicative (ZMod (2 * m)) →* (CVHilbert ≃ₗᵢ[ℂ] CVHilbert) where
  toFun j := phaseRotationOp ((j.toAdd.val : ℝ) * Real.pi / m)
  map_one' := by
    change phaseRotationOp (((0 : ZMod (2 * m)).val : ℝ) * Real.pi / m) =
      LinearIsometryEquiv.refl ℂ CVHilbert
    simp
  map_mul' a b := by
    refine LinearIsometryEquiv.ext fun ψ ↦ ?_
    have hdiv : a.toAdd.val + b.toAdd.val =
        (2 * m) * ((a.toAdd.val + b.toAdd.val) / (2 * m)) + (a.toAdd + b.toAdd).val := by
      rw [ZMod.val_add]
      exact (Nat.div_add_mod _ _).symm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hangle : ((a.toAdd.val : ℝ) * Real.pi / m + (b.toAdd.val : ℝ) * Real.pi / m) =
        (((a.toAdd + b.toAdd).val : ℝ) * Real.pi / m) +
          ((((a.toAdd.val + b.toAdd.val) / (2 * m) : ℕ) : ℝ) * (2 * Real.pi)) := by
      have hcast : ((a.toAdd.val : ℝ) + (b.toAdd.val : ℝ)) =
          (2 * (m : ℝ)) * (((a.toAdd.val + b.toAdd.val) / (2 * m) : ℕ) : ℝ) +
            ((a.toAdd + b.toAdd).val : ℝ) := by
        exact_mod_cast hdiv
      field_simp [hm_ne]
      linarith
    change phaseRotationOp (((a * b).toAdd.val : ℝ) * Real.pi / m) ψ =
      phaseRotationOp ((a.toAdd.val : ℝ) * Real.pi / m)
        (phaseRotationOp ((b.toAdd.val : ℝ) * Real.pi / m) ψ)
    rw [toAdd_mul, ← phaseRotationOp_add, hangle, phaseRotationOp_add,
      phaseRotationOp_nat_mul_two_pi]

@[simp]
theorem phaseRotZMod_apply (m : ℕ) [NeZero m] (j : ZMod (2 * m)) :
    phaseRotZMod m (Multiplicative.ofAdd j) = phaseRotationOp ((j.val : ℝ) * Real.pi / m) := by
  rw [phaseRotZMod]
  rfl

theorem phaseRotZMod_card (m : ℕ) [NeZero m] :
    Fintype.card (Multiplicative (ZMod (2 * m))) = 2 * m := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]

theorem phaseRotZMod_two_zero :
    phaseRotZMod 2 (Multiplicative.ofAdd 0) = 1 := by
  simp

theorem phaseRotZMod_two_one :
    phaseRotZMod 2 (Multiplicative.ofAdd 1) = phaseRotationOp (Real.pi / 2) := by
  rw [phaseRotZMod_apply]
  have hv : (1 : ZMod (2 * 2)).val = 1 := by decide
  rw [hv]
  norm_num

theorem phaseRotZMod_two_two :
    phaseRotZMod 2 (Multiplicative.ofAdd 2) = phaseRotationOp Real.pi := by
  rw [phaseRotZMod_apply]
  have hv : (2 : ZMod (2 * 2)).val = 2 := by decide
  rw [hv]
  norm_num

theorem phaseRotZMod_two_three :
    phaseRotZMod 2 (Multiplicative.ofAdd 3) = phaseRotationOp (3 * Real.pi / 2) := by
  rw [phaseRotZMod_apply]
  have hv : (3 : ZMod (2 * 2)).val = 3 := by decide
  rw [hv]
  norm_num

/-- Exact geometric-series vanishing lemma for the `ℤ₂ₘ` phase roots of unity
(Sec. 4.3, `main.tex:557, 577`, Eqs. `(77)` & `(80)`): `∑_{j=0}^{2m-1} e^{i p j π / m} = 0`
for `1 ≤ p ≤ m`. -/
theorem sum_exp_zmod_phase_eq_zero {m p : ℕ} (hm : 0 < m) (hp1 : 1 ≤ p) (hpm : p ≤ m) :
    ∑ j : Fin (2 * m), Complex.exp (Complex.I * (p : ℂ) * ((j : ℕ) : ℂ) * Real.pi / m) = 0 := by
  let ζ : ℂ := Complex.exp (Complex.I * (p : ℂ) * (Real.pi : ℂ) / (m : ℂ))
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hterm : ∀ j : Fin (2 * m),
      Complex.exp (Complex.I * (p : ℂ) * ((j : ℕ) : ℂ) * Real.pi / m) = ζ ^ (j : ℕ) := fun j ↦ by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range]
  have hζ_ne : ζ ≠ 1 := by
    have hθ_pos : 0 < (p : ℝ) * Real.pi / m := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hp1)
      positivity
    have hθ_le : (p : ℝ) * Real.pi / m ≤ Real.pi := by
      rw [div_le_iff₀ hm_real, mul_comm Real.pi (m : ℝ)]
      have hpm' : (p : ℝ) ≤ m := by exact_mod_cast hpm
      exact mul_le_mul_of_nonneg_right hpm' Real.pi_pos.le
    have hcos_lt : Real.cos ((p : ℝ) * Real.pi / m) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_le⟩ hθ_pos
    intro h1
    have hre : ζ.re = 1 := by rw [h1, Complex.one_re]
    have hζ_re : ζ.re = Real.cos ((p : ℝ) * Real.pi / m) := by
      have harg : Complex.I * (p : ℂ) * (Real.pi : ℂ) / (m : ℂ) =
          (((p : ℝ) * Real.pi / m : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [show ζ = Complex.exp (Complex.I * (p : ℂ) * (Real.pi : ℂ) / (m : ℂ)) from rfl, harg,
        Complex.exp_ofReal_mul_I_re]
    linarith
  rw [geom_sum_eq hζ_ne]
  have hpow : ζ ^ (2 * m) = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : ((2 * m : ℕ) : ℂ) * (Complex.I * (p : ℂ) * (Real.pi : ℂ) / (m : ℂ)) =
        (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      field_simp [hm_ne]
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [hpow, sub_self, zero_div]

/-- Conjugate-phase geometric-series vanishing lemma:
`∑_{j=0}^{2m-1} e^{-i p j π / m} = 0` for `1 ≤ p ≤ m`. -/
theorem sum_exp_neg_zmod_phase_eq_zero {m p : ℕ} (hm : 0 < m) (hp1 : 1 ≤ p) (hpm : p ≤ m) :
    ∑ j : Fin (2 * m), Complex.exp (-Complex.I * (p : ℂ) * ((j : ℕ) : ℂ) * Real.pi / m) = 0 := by
  have h := congrArg (starRingEnd ℂ) (sum_exp_zmod_phase_eq_zero hm hp1 hpm)
  rw [map_sum, map_zero] at h
  refine h.symm.trans ?_ |>.symm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal]

/-- Conjugated action `R_ω† T R_ω |n⟩` of a Schwartz-core operator `T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)` on
the `n`-th Hermite basis vector, evaluated in `CVHilbert`. -/
def rotConjHermite (ω : ℝ) (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (n : ℕ) : CVHilbert :=
  (phaseRotationOp ω).symm
    ((T (Complex.exp (-Complex.I * (ω : ℂ) * ((n : ℂ) + 1)) • hermiteSchwartzℂ n)).toLp 2)

theorem rotConjHermite_def (ω : ℝ) (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (n : ℕ) :
    rotConjHermite ω T n = (phaseRotationOp ω).symm
      ((T (Complex.exp (-Complex.I * (ω : ℂ) * ((n : ℂ) + 1)) • hermiteSchwartzℂ n)).toLp 2) :=
  rotConjHermite.eq_1 ω T n

private lemma toLp_zero_schwartz :
    (0 : 𝓢(ℝ, ℂ)).toLp 2 volume = 0 := by
  apply Lp.ext
  filter_upwards [(0 : 𝓢(ℝ, ℂ)).coeFn_toLp 2 volume, Lp.coeFn_zero ℂ 2 volume] with x h1 h2
  rw [h1, h2]
  rfl

private lemma toLp_add_schwartz (φ ψ : 𝓢(ℝ, ℂ)) :
    (φ + ψ).toLp 2 volume = φ.toLp 2 volume + ψ.toLp 2 volume := by
  apply Lp.ext
  filter_upwards [(φ + ψ).coeFn_toLp 2 volume, Lp.coeFn_add (φ.toLp 2 volume) (ψ.toLp 2 volume),
    φ.coeFn_toLp 2 volume, ψ.coeFn_toLp 2 volume] with x h1 h2 h3 h4
  simp only [Pi.add_apply, add_apply] at h1 h2
  rw [h1, h2, h3, h4]

private lemma toLp_sub_schwartz (φ ψ : 𝓢(ℝ, ℂ)) :
    (φ - ψ).toLp 2 volume = φ.toLp 2 volume - ψ.toLp 2 volume := by
  apply Lp.ext
  filter_upwards [(φ - ψ).coeFn_toLp 2 volume, Lp.coeFn_sub (φ.toLp 2 volume) (ψ.toLp 2 volume),
    φ.coeFn_toLp 2 volume, ψ.coeFn_toLp 2 volume] with x h1 h2 h3 h4
  simp only [Pi.sub_apply, sub_apply] at h1 h2
  rw [h1, h2, h3, h4]

private lemma toLp_smul_schwartz (a : ℂ) (φ : 𝓢(ℝ, ℂ)) :
    (a • φ).toLp 2 volume = a • φ.toLp 2 volume := by
  apply Lp.ext
  filter_upwards [(a • φ).coeFn_toLp 2 volume, Lp.coeFn_smul a (φ.toLp 2 volume),
    φ.coeFn_toLp 2 volume] with x h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul, smul_apply] at h1 h2
  rw [h1, h2, h3]

theorem rotConjHermite_add (ω : ℝ) (T₁ T₂ : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (n : ℕ) :
    rotConjHermite ω (T₁ + T₂) n = rotConjHermite ω T₁ n + rotConjHermite ω T₂ n := by
  rw [rotConjHermite_def, rotConjHermite_def, rotConjHermite_def, add_apply, toLp_add_schwartz,
    map_add]

theorem rotConjHermite_sub (ω : ℝ) (T₁ T₂ : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (n : ℕ) :
    rotConjHermite ω (T₁ - T₂) n = rotConjHermite ω T₁ n - rotConjHermite ω T₂ n := by
  rw [rotConjHermite_def, rotConjHermite_def, rotConjHermite_def, sub_apply, toLp_sub_schwartz,
    map_sub]

theorem rotConjHermite_smul (ω : ℝ) (c : ℂ) (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (n : ℕ) :
    rotConjHermite ω (c • T) n = c • rotConjHermite ω T n := by
  rw [rotConjHermite_def, rotConjHermite_def, smul_apply, toLp_smul_schwartz, map_smul]

theorem rotConjHermite_sum {ι : Type*} (s : Finset ι) (ω : ℝ)
    (f : ι → (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))) (n : ℕ) :
    rotConjHermite ω (∑ k ∈ s, f k) n = ∑ k ∈ s, rotConjHermite ω (f k) n := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, rotConjHermite_def, zero_apply, toLp_zero_schwartz,
      map_zero]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, rotConjHermite_add, ih, Finset.sum_insert hk]

theorem rotConjHermite_annihilateOp_pow (ω : ℝ) (p n : ℕ) :
    rotConjHermite ω (annihilateOp ^ p) n =
      Complex.exp (-Complex.I * (p : ℂ) * (ω : ℂ)) •
        ((annihilateOp^[p]) (hermiteSchwartzℂ n)).toLp 2 := by
  rw [rotConjHermite_def, clm_pow_apply]
  exact phaseRotationOp_conj_annihilateOp_pow_hermite ω p n

theorem rotConjHermite_createOp_pow (ω : ℝ) (p n : ℕ) :
    rotConjHermite ω (createOp ^ p) n =
      Complex.exp (Complex.I * (p : ℂ) * (ω : ℂ)) •
        ((createOp^[p]) (hermiteSchwartzℂ n)).toLp 2 := by
  rw [rotConjHermite_def, clm_pow_apply]
  exact phaseRotationOp_conj_createOp_pow_hermite ω p n

/-- `ℤ₂ₘ` phase-rotation average of `â^p` on any Hermite basis vector `|n⟩` vanishes for
`1 ≤ p ≤ m`. -/
theorem phaseRotZMod_annihilateOp_pow_average_zero {m p : ℕ} (hm : 0 < m) (hp1 : 1 ≤ p)
    (hpm : p ≤ m) (n : ℕ) :
    ((2 * m : ℂ)⁻¹) • ∑ j : Fin (2 * m),
      (phaseRotationOp ((j : ℝ) * Real.pi / m)).symm
        (((annihilateOp^[p])
          ((Complex.exp (-Complex.I * ((j : ℝ) * Real.pi / m) * ((n : ℂ) + 1))) •
            hermiteSchwartzℂ n)).toLp 2) = 0 := by
  have heq : ∀ j : Fin (2 * m),
      (phaseRotationOp ((j : ℝ) * Real.pi / m)).symm
        (((annihilateOp^[p])
          ((Complex.exp (-Complex.I * ((j : ℝ) * Real.pi / m) * ((n : ℂ) + 1))) •
            hermiteSchwartzℂ n)).toLp 2) =
        Complex.exp (-Complex.I * (p : ℂ) * ((j : ℕ) : ℂ) * Real.pi / m) •
          ((annihilateOp^[p]) (hermiteSchwartzℂ n)).toLp 2 := fun j ↦ by
    have hpow := phaseRotationOp_conj_annihilateOp_pow_hermite ((j : ℝ) * Real.pi / m) p n
    dsimp only at hpow
    push_cast at hpow ⊢
    rw [hpow]
    congr 2
    ring
  simp_rw [heq, ← Finset.sum_smul, sum_exp_neg_zmod_phase_eq_zero hm hp1 hpm, zero_smul, smul_zero]

/-- `ℤ₂ₘ` phase-rotation average of `(â†)^p` on any Hermite basis vector `|n⟩` vanishes for
`1 ≤ p ≤ m`. -/
theorem phaseRotZMod_createOp_pow_average_zero {m p : ℕ} (hm : 0 < m) (hp1 : 1 ≤ p)
    (hpm : p ≤ m) (n : ℕ) :
    ((2 * m : ℂ)⁻¹) • ∑ j : Fin (2 * m),
      (phaseRotationOp ((j : ℝ) * Real.pi / m)).symm
        (((createOp^[p])
          ((Complex.exp (-Complex.I * ((j : ℝ) * Real.pi / m) * ((n : ℂ) + 1))) •
            hermiteSchwartzℂ n)).toLp 2) = 0 := by
  have heq : ∀ j : Fin (2 * m),
      (phaseRotationOp ((j : ℝ) * Real.pi / m)).symm
        (((createOp^[p])
          ((Complex.exp (-Complex.I * ((j : ℝ) * Real.pi / m) * ((n : ℂ) + 1))) •
            hermiteSchwartzℂ n)).toLp 2) =
        Complex.exp (Complex.I * (p : ℂ) * ((j : ℕ) : ℂ) * Real.pi / m) •
          ((createOp^[p]) (hermiteSchwartzℂ n)).toLp 2 := fun j ↦ by
    have hpow := phaseRotationOp_conj_createOp_pow_hermite ((j : ℝ) * Real.pi / m) p n
    dsimp only at hpow
    push_cast at hpow ⊢
    rw [hpow]
    congr 2
    ring
  simp_rw [heq, ← Finset.sum_smul, sum_exp_zmod_phase_eq_zero hm hp1 hpm, zero_smul, smul_zero]

/-- `ℤ₂ₘ` group-average vanishing for degree-`m` non-Gaussian polynomial noise generators
(Sec. 4.3, `main.tex:577`, Eq. `(80)`) on every Hermite basis state `|n⟩`. -/
theorem rotConjHermite_polyNoiseGen_average_zero {m : ℕ} (hm : 0 < m)
    (b : Fin m → ℂ) (n : ℕ) :
    ((2 * m : ℂ)⁻¹) •
      ∑ j : Fin (2 * m), rotConjHermite ((j : ℝ) * Real.pi / m) (polyNoiseGen m b) n = 0 := by
  have heq : ∀ j : Fin (2 * m),
      rotConjHermite ((j : ℝ) * Real.pi / m) (polyNoiseGen m b) n =
        ∑ k : Fin m, (b k • rotConjHermite ((j : ℝ) * Real.pi / m) (annihilateOp ^ (k.val + 1)) n +
          star (b k) • rotConjHermite ((j : ℝ) * Real.pi / m) (createOp ^ (k.val + 1)) n) := by
    intro j
    rw [polyNoiseGen_def, rotConjHermite_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rotConjHermite_add, rotConjHermite_smul, rotConjHermite_smul]
  simp_rw [heq]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  have hk1 : 1 ≤ k.val + 1 := Nat.succ_le_succ k.val.zero_le
  have hkm : k.val + 1 ≤ m := k.isLt
  have hne : ((2 * (m : ℂ))⁻¹) ≠ 0 :=
    inv_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))
  have ha : ∑ j : Fin (2 * m),
      rotConjHermite ((j : ℝ) * Real.pi / m) (annihilateOp ^ (k.val + 1)) n = 0 := by
    have h0 := phaseRotZMod_annihilateOp_pow_average_zero hm hk1 hkm n
    have hsum := smul_eq_zero.mp h0 |>.resolve_left hne
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
    rw [rotConjHermite_def, clm_pow_apply]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hc : ∑ j : Fin (2 * m),
      rotConjHermite ((j : ℝ) * Real.pi / m) (createOp ^ (k.val + 1)) n = 0 := by
    have h0 := phaseRotZMod_createOp_pow_average_zero hm hk1 hkm n
    have hsum := smul_eq_zero.mp h0 |>.resolve_left hne
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
    rw [rotConjHermite_def, clm_pow_apply]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [ha, hc, smul_zero, smul_zero, add_zero, smul_zero]

/-- `ℤ₄` group-average vanishing for the combined quadratic displacement-and-squeezing generator
(Sec. 4.3, `main.tex:553, 557`, Eqs. `(76)`–`(77)`) on every Hermite basis state `|n⟩`. -/
theorem rotConjHermite_quadNoiseGen_average_zero (α z : ℂ) (n : ℕ) :
    ((4 : ℂ)⁻¹) •
      ∑ j : Fin 4, rotConjHermite ((j : ℝ) * Real.pi / 2) (quadNoiseGen α z) n = 0 := by
  have hm : 0 < (2 : ℕ) := by decide
  have ha_pow : ∀ p, 1 ≤ p → p ≤ 2 →
      ∑ j : Fin 4, rotConjHermite ((j : ℝ) * Real.pi / 2) (annihilateOp ^ p) n = 0 := by
    intro p hp1 hp2
    have h0 := phaseRotZMod_annihilateOp_pow_average_zero hm hp1 hp2 n
    have hne : ((2 * ((2 : ℕ) : ℂ))⁻¹) ≠ 0 := by norm_num
    have hsum := smul_eq_zero.mp h0 |>.resolve_left hne
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
    rw [rotConjHermite_def, clm_pow_apply]
    push_cast
    rfl
  have hc_pow : ∀ p, 1 ≤ p → p ≤ 2 →
      ∑ j : Fin 4, rotConjHermite ((j : ℝ) * Real.pi / 2) (createOp ^ p) n = 0 := by
    intro p hp1 hp2
    have h0 := phaseRotZMod_createOp_pow_average_zero hm hp1 hp2 n
    have hne : ((2 * ((2 : ℕ) : ℂ))⁻¹) ≠ 0 := by norm_num
    have hsum := smul_eq_zero.mp h0 |>.resolve_left hne
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
    rw [rotConjHermite_def, clm_pow_apply]
    push_cast
    rfl
  have h1a := ha_pow 1 le_rfl (by decide)
  have h2a := ha_pow 2 (by decide) le_rfl
  have h1c := hc_pow 1 le_rfl (by decide)
  have h2c := hc_pow 2 (by decide) le_rfl
  have heq : ∀ j : Fin 4,
      rotConjHermite ((j : ℝ) * Real.pi / 2) (quadNoiseGen α z) n =
        (((2 : ℂ)⁻¹ * star z) • rotConjHermite ((j : ℝ) * Real.pi / 2) (annihilateOp ^ 2) n -
          ((2 : ℂ)⁻¹ * z) • rotConjHermite ((j : ℝ) * Real.pi / 2) (createOp ^ 2) n) +
          (α • rotConjHermite ((j : ℝ) * Real.pi / 2) (createOp ^ 1) n -
            star α • rotConjHermite ((j : ℝ) * Real.pi / 2) (annihilateOp ^ 1) n) := by
    intro j
    rw [quadNoiseGen_def, show annihilateOp.comp annihilateOp = annihilateOp ^ 2 by rw [sq]; rfl,
      show createOp.comp createOp = createOp ^ 2 by rw [sq]; rfl,
      rotConjHermite_add, rotConjHermite_smul, rotConjHermite_sub, rotConjHermite_smul,
      rotConjHermite_smul, rotConjHermite_sub, rotConjHermite_smul, rotConjHermite_smul,
      pow_one, pow_one, smul_sub, smul_smul, smul_smul]
  simp_rw [heq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
  simp only [h2a, h2c, h1c, h1a, smul_zero, sub_self, add_zero]

/-- Conjugated action `R_ω† T R_ω` on a finite Fock-basis linear combination
`ψ = ∑ n ∈ c.support, c n • hermiteSchwartzℂ n`. -/
def rotConjFockSum (ω : ℝ) (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (c : ℕ →₀ ℂ) : CVHilbert :=
  (phaseRotationOp ω).symm
    ((T (∑ n ∈ c.support,
      (c n * Complex.exp (-Complex.I * (ω : ℂ) * ((n : ℂ) + 1))) • hermiteSchwartzℂ n)).toLp 2)

theorem rotConjFockSum_eq_sum (ω : ℝ) (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (c : ℕ →₀ ℂ) :
    rotConjFockSum ω T c = ∑ n ∈ c.support, c n • rotConjHermite ω T n := by
  rw [rotConjFockSum, map_sum]
  have htoLp : ∀ s : Finset ℕ, ∀ f : ℕ → 𝓢(ℝ, ℂ),
      (∑ n ∈ s, f n).toLp 2 volume = ∑ n ∈ s, (f n).toLp 2 volume := by
    classical
    intro s f
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, toLp_zero_schwartz]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, toLp_add_schwartz, ih, Finset.sum_insert ha]
  rw [htoLp, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_smul, map_smul, toLp_smul_schwartz, map_smul, rotConjHermite_def]

theorem rotConjFockSum_polyNoiseGen_average_zero {m : ℕ} (hm : 0 < m)
    (b : Fin m → ℂ) (c : ℕ →₀ ℂ) :
    ((2 * m : ℂ)⁻¹) •
      ∑ j : Fin (2 * m), rotConjFockSum ((j : ℝ) * Real.pi / m) (polyNoiseGen m b) c = 0 := by
  simp_rw [rotConjFockSum_eq_sum]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [← Finset.smul_sum]
  have h0 := rotConjHermite_polyNoiseGen_average_zero hm b n
  have hne : ((2 * (m : ℂ))⁻¹) ≠ 0 :=
    inv_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))
  have hsum := smul_eq_zero.mp h0 |>.resolve_left hne
  rw [hsum, smul_zero, smul_zero]

theorem rotConjFockSum_quadNoiseGen_average_zero (α z : ℂ) (c : ℕ →₀ ℂ) :
    ((4 : ℂ)⁻¹) •
      ∑ j : Fin 4, rotConjFockSum ((j : ℝ) * Real.pi / 2) (quadNoiseGen α z) c = 0 := by
  simp_rw [rotConjFockSum_eq_sum]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [← Finset.smul_sum]
  have h0 := rotConjHermite_quadNoiseGen_average_zero α z n
  have hne : ((4 : ℂ)⁻¹) ≠ 0 := by norm_num
  have hsum := smul_eq_zero.mp h0 |>.resolve_left hne
  rw [hsum, smul_zero, smul_zero]

private lemma annihilateOp_pow_hermiteSchwartzℂ_self_pos (p : ℕ) :
    ∃ c : ℝ, 0 < c ∧ (annihilateOp^[p]) (hermiteSchwartzℂ p) = (c : ℂ) • hermiteSchwartzℂ 0 := by
  induction p with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ p ih =>
    obtain ⟨c, hc_pos, hih⟩ := ih
    rw [Function.iterate_succ_apply, annihilateOp_hermiteSchwartzℂ, Nat.add_sub_cancel,
      iterate_clm_smul, hih, smul_smul, ← Complex.ofReal_mul]
    exact ⟨(Real.sqrt ((p : ℝ) + 1)) * c,
      mul_pos (Real.sqrt_pos.mpr (by positivity)) hc_pos, by push_cast; rfl⟩

/-- Sharpness counterexample: the condition `p ≤ m` in `phaseRotZMod_annihilateOp_pow_average_zero`
cannot be relaxed to `p = 2 * m` for any `m ≥ 1`, because `e^{-i (2m) j π / m} = 1` for all `j`
and `â^(2m) |2m⟩` is a nonzero multiple of `|0⟩`. -/
theorem rotConjHermite_annihilateOp_pow_two_mul_ne_zero {m : ℕ} (hm : 0 < m) :
    ((2 * m : ℂ)⁻¹) •
      ∑ j : Fin (2 * m),
        rotConjHermite ((j : ℝ) * Real.pi / m) (annihilateOp ^ (2 * m)) (2 * m) ≠ 0 := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hphase : ∀ j : Fin (2 * m),
      rotConjHermite ((j : ℝ) * Real.pi / m) (annihilateOp ^ (2 * m)) (2 * m) =
        ((annihilateOp^[2 * m]) (hermiteSchwartzℂ (2 * m))).toLp 2 := fun j ↦ by
    rw [rotConjHermite_annihilateOp_pow]
    have hexp :
        Complex.exp (-Complex.I * ((2 * m : ℕ) : ℂ) * (((j : ℝ) * Real.pi / m : ℝ) : ℂ)) =
          1 := by
      have harg :
          -Complex.I * ((2 * m : ℕ) : ℂ) * (((j : ℝ) * Real.pi / m : ℝ) : ℂ) =
            ((j : ℕ) : ℂ) * (-(2 * (Real.pi : ℂ) * Complex.I)) := by
        push_cast
        field_simp [hm_ne]
      rw [harg, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_pow]
    rw [hexp, one_smul]
  simp_rw [hphase, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have h2m : (2 * (m : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hm_ne
  rw [Nat.cast_mul, Nat.cast_ofNat, inv_mul_cancel₀ h2m, one_smul]
  obtain ⟨c, hc_pos, hpow⟩ := annihilateOp_pow_hermiteSchwartzℂ_self_pos (2 * m)
  rw [hpow, toLp_smul_schwartz, toLp_hermiteSchwartzℂ]
  intro hzero
  have hnorm := congrArg norm hzero
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
    TauCeti.norm_hermiteFunctionLp_zero, mul_one, norm_zero] at hnorm
  exact hc_pos.ne' hnorm

/-- Explicit `ℤ₂` vs `ℤ₄` separation witness: `ℤ₂` parity (`m = 1`) fails to decouple the
squeezing generator `quadNoiseGen 0 1` on `|2⟩`, whereas `ℤ₄` (`m = 2`) cancels `quadNoiseGen α z`
on every Fock state (`rotConjHermite_quadNoiseGen_average_zero`). -/
theorem rotConjHermite_zmod2_quadNoiseGen_ne_zero :
    ((2 : ℂ)⁻¹) • ∑ j : Fin 2, rotConjHermite ((j : ℝ) * Real.pi / 1) (quadNoiseGen 0 1) 2 ≠ 0 := by
  have heq : ∀ j : Fin 2,
      rotConjHermite ((j : ℝ) * Real.pi / 1) (quadNoiseGen 0 1) 2 =
        ((2 : ℂ)⁻¹) • ((((annihilateOp^[2]) (hermiteSchwartzℂ 2)).toLp 2 volume) -
          (((createOp^[2]) (hermiteSchwartzℂ 2)).toLp 2 volume)) := fun j ↦ by
    rw [quadNoiseGen_def, show annihilateOp.comp annihilateOp = annihilateOp ^ 2 by rw [sq]; rfl,
      show createOp.comp createOp = createOp ^ 2 by rw [sq]; rfl]
    simp only [star_zero, zero_smul, sub_zero, add_zero, star_one, one_smul]
    rw [rotConjHermite_smul, rotConjHermite_sub, rotConjHermite_annihilateOp_pow,
      rotConjHermite_createOp_pow]
    have hexp_neg :
        Complex.exp (-Complex.I * ((2 : ℕ) : ℂ) * (((j : ℝ) * Real.pi / 1 : ℝ) : ℂ)) = 1 := by
      have harg :
          -Complex.I * ((2 : ℕ) : ℂ) * (((j : ℝ) * Real.pi / 1 : ℝ) : ℂ) =
            ((j : ℕ) : ℂ) * (-(2 * (Real.pi : ℂ) * Complex.I)) := by
        push_cast; ring
      rw [harg, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_pow]
    have hexp_pos :
        Complex.exp (Complex.I * ((2 : ℕ) : ℂ) * (((j : ℝ) * Real.pi / 1 : ℝ) : ℂ)) = 1 := by
      have harg :
          Complex.I * ((2 : ℕ) : ℂ) * (((j : ℝ) * Real.pi / 1 : ℝ) : ℂ) =
            ((j : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [hexp_neg, hexp_pos, one_smul, one_smul]
  simp_rw [heq, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [show ((2 : ℂ)⁻¹ * (((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹)) = (2 : ℂ)⁻¹ by norm_num]
  intro hzero
  obtain ⟨ca, hca_pos, ha⟩ := annihilateOp_pow_hermiteSchwartzℂ_self_pos 2
  obtain ⟨cc, _, hc⟩ := createOp_pow_hermiteSchwartzℂ 2 2
  rw [ha, hc, toLp_smul_schwartz, toLp_smul_schwartz, toLp_hermiteSchwartzℂ,
    toLp_hermiteSchwartzℂ] at hzero
  have hinner := congrArg (fun ψ : CVHilbert ↦ ⟪TauCeti.hermiteFunctionLp ℂ 0, ψ⟫_ℂ) hzero
  rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_zero_right]
    at hinner
  have h00 : ⟪TauCeti.hermiteFunctionLp ℂ 0, TauCeti.hermiteFunctionLp ℂ 0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, TauCeti.norm_hermiteFunctionLp_zero]
    simp
  have h04 : ⟪TauCeti.hermiteFunctionLp ℂ 0, TauCeti.hermiteFunctionLp ℂ 4⟫_ℂ = 0 := by
    have horth := (TauCeti.hermiteHilbertBasis ℂ).orthonormal
    have hne : (0 : ℕ) ≠ 4 := by decide
    simpa [TauCeti.coe_hermiteHilbertBasis] using horth.2 hne
  rw [h00, h04, mul_one, mul_zero, sub_zero] at hinner
  have hca_eq : ((2 : ℂ)⁻¹) * (ca : ℂ) = 0 := hinner
  have hca_c : (ca : ℂ) = 0 := (mul_eq_zero.mp hca_eq).resolve_left (by norm_num)
  exact hca_pos.ne' (Complex.ofReal_eq_zero.mp hca_c)

/-- Two-element squeezing control set `𝒢_S = {1, R_{π/2}}` generator average on `â²`
(`main.tex:457–468`, Eqs. `(61)–(63)`):
`(1/2)(1 â² 1 + R_{π/2}† â² R_{π/2}) |n⟩ = 0`. -/
theorem rotConjHermite_squeeze_pair_annihilateOp_sq_average_zero (n : ℕ) :
    ((2 : ℂ)⁻¹) •
      (rotConjHermite 0 (annihilateOp ^ 2) n +
        rotConjHermite (Real.pi / 2) (annihilateOp ^ 2) n) = 0 := by
  rw [rotConjHermite_annihilateOp_pow, rotConjHermite_annihilateOp_pow]
  have h0 : Complex.exp (-Complex.I * ((2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by simp
  have hpi :
      Complex.exp (-Complex.I * ((2 : ℕ) : ℂ) * (((Real.pi / 2 : ℝ) : ℂ))) = -1 := by
    have harg : -Complex.I * ((2 : ℕ) : ℂ) * (((Real.pi / 2 : ℝ) : ℂ)) =
        -(Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [h0, hpi, one_smul, neg_smul, one_smul, add_neg_cancel, smul_zero]

/-- Two-element squeezing control set `𝒢_S = {1, R_{π/2}}` generator average on `(â†)²`
(`main.tex:457–468`, Eq. `(63)`):
`(1/2)(1 (â†)² 1 + R_{π/2}† (â†)² R_{π/2}) |n⟩ = 0`. -/
theorem rotConjHermite_squeeze_pair_createOp_sq_average_zero (n : ℕ) :
    ((2 : ℂ)⁻¹) •
      (rotConjHermite 0 (createOp ^ 2) n +
        rotConjHermite (Real.pi / 2) (createOp ^ 2) n) = 0 := by
  rw [rotConjHermite_createOp_pow, rotConjHermite_createOp_pow]
  have h0 : Complex.exp (Complex.I * ((2 : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by simp
  have hpi :
      Complex.exp (Complex.I * ((2 : ℕ) : ℂ) * (((Real.pi / 2 : ℝ) : ℂ))) = -1 := by
    have harg : Complex.I * ((2 : ℕ) : ℂ) * (((Real.pi / 2 : ℝ) : ℂ)) =
        Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [h0, hpi, one_smul, neg_smul, one_smul, add_neg_cancel, smul_zero]

/-- Two-element squeezing control set `𝒢_S = {1, R_{π/2}}` annihilates the pure squeezing
generator `quadNoiseGen 0 z = (1/2)(z* â² - z (â†)²)` on every Hermite state `|n⟩`
(`main.tex:457–468`, Eqs. `(61)–(63)`). -/
theorem rotConjHermite_squeeze_pair_quadNoiseGen_average_zero (z : ℂ) (n : ℕ) :
    ((2 : ℂ)⁻¹) •
      (rotConjHermite 0 (quadNoiseGen 0 z) n +
        rotConjHermite (Real.pi / 2) (quadNoiseGen 0 z) n) = 0 := by
  have heq : ∀ ω : ℝ, rotConjHermite ω (quadNoiseGen 0 z) n =
      ((2 : ℂ)⁻¹ * star z) • rotConjHermite ω (annihilateOp ^ 2) n -
        ((2 : ℂ)⁻¹ * z) • rotConjHermite ω (createOp ^ 2) n := fun ω ↦ by
    rw [quadNoiseGen_def, show annihilateOp.comp annihilateOp = annihilateOp ^ 2 by rw [sq]; rfl,
      show createOp.comp createOp = createOp ^ 2 by rw [sq]; rfl]
    simp only [zero_smul, star_zero, sub_self, add_zero,
      rotConjHermite_smul, rotConjHermite_sub, smul_sub, smul_smul]
  have ha := smul_eq_zero.mp
    (rotConjHermite_squeeze_pair_annihilateOp_sq_average_zero n) |>.resolve_left
    (by norm_num : ((2 : ℂ)⁻¹) ≠ 0)
  have hc := smul_eq_zero.mp
    (rotConjHermite_squeeze_pair_createOp_sq_average_zero n) |>.resolve_left
    (by norm_num : ((2 : ℂ)⁻¹) ≠ 0)
  rw [heq 0, heq (Real.pi / 2)]
  have hcomb :
      (((2 : ℂ)⁻¹ * star z) • rotConjHermite 0 (annihilateOp ^ 2) n -
          ((2 : ℂ)⁻¹ * z) • rotConjHermite 0 (createOp ^ 2) n) +
        (((2 : ℂ)⁻¹ * star z) • rotConjHermite (Real.pi / 2) (annihilateOp ^ 2) n -
          ((2 : ℂ)⁻¹ * z) • rotConjHermite (Real.pi / 2) (createOp ^ 2) n) =
        ((2 : ℂ)⁻¹ * star z) •
            (rotConjHermite 0 (annihilateOp ^ 2) n +
              rotConjHermite (Real.pi / 2) (annihilateOp ^ 2) n) -
          ((2 : ℂ)⁻¹ * z) •
            (rotConjHermite 0 (createOp ^ 2) n +
              rotConjHermite (Real.pi / 2) (createOp ^ 2) n) := by
    module
  rw [hcomb, ha, hc, smul_zero, smul_zero, sub_self, smul_zero]

/-- Two-element squeezing control set `𝒢_S = {1, R_{π/2}}` average vanishes on finite Fock
linear combinations for `â²` (`main.tex:467`, Eq. `(63)`). -/
theorem rotConjFockSum_squeeze_pair_annihilateOp_sq_average_zero (c : ℕ →₀ ℂ) :
    ((2 : ℂ)⁻¹) •
      (rotConjFockSum 0 (annihilateOp ^ 2) c +
        rotConjFockSum (Real.pi / 2) (annihilateOp ^ 2) c) = 0 := by
  simp_rw [rotConjFockSum_eq_sum, ← Finset.sum_add_distrib, ← smul_add, Finset.smul_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have ha := smul_eq_zero.mp (rotConjHermite_squeeze_pair_annihilateOp_sq_average_zero n)
    |>.resolve_left (by norm_num : ((2 : ℂ)⁻¹) ≠ 0)
  rw [ha, smul_zero, smul_zero]

/-- Two-element squeezing control set `𝒢_S = {1, R_{π/2}}` average vanishes on finite Fock
linear combinations for `(â†)²` (`main.tex:467`, Eq. `(63)`). -/
theorem rotConjFockSum_squeeze_pair_createOp_sq_average_zero (c : ℕ →₀ ℂ) :
    ((2 : ℂ)⁻¹) •
      (rotConjFockSum 0 (createOp ^ 2) c +
        rotConjFockSum (Real.pi / 2) (createOp ^ 2) c) = 0 := by
  simp_rw [rotConjFockSum_eq_sum, ← Finset.sum_add_distrib, ← smul_add, Finset.smul_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hc := smul_eq_zero.mp (rotConjHermite_squeeze_pair_createOp_sq_average_zero n)
    |>.resolve_left (by norm_num : ((2 : ℂ)⁻¹) ≠ 0)
  rw [hc, smul_zero, smul_zero]

/-- Two-element squeezing control set `𝒢_S = {1, R_{π/2}}` average vanishes on finite Fock
linear combinations for `quadNoiseGen 0 z` (`main.tex:457–468`, Eqs. `(61)–(63)`). -/
theorem rotConjFockSum_squeeze_pair_quadNoiseGen_average_zero (z : ℂ) (c : ℕ →₀ ℂ) :
    ((2 : ℂ)⁻¹) •
      (rotConjFockSum 0 (quadNoiseGen 0 z) c +
        rotConjFockSum (Real.pi / 2) (quadNoiseGen 0 z) c) = 0 := by
  simp_rw [rotConjFockSum_eq_sum, ← Finset.sum_add_distrib, ← smul_add, Finset.smul_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hz := smul_eq_zero.mp (rotConjHermite_squeeze_pair_quadNoiseGen_average_zero z n)
    |>.resolve_left (by norm_num : ((2 : ℂ)⁻¹) ≠ 0)
  rw [hz, smul_zero, smul_zero]

end NonGaussianControl

end Papers.arxiv_2307_02059
